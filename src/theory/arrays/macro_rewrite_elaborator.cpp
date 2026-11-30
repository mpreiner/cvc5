/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Methods for elaborating proofs of rewrites over array values.
 */

#include "theory/arrays/macro_rewrite_elaborator.h"

#include <unordered_set>

#include "expr/sequence.h"
#include "proof/proof_node_algorithm.h"
#include "smt/env.h"
#include "theory/arrays/skolem_cache.h"
#include "theory/arrays/theory_arrays_utils.h"
#include "theory/rewriter.h"
#include "theory/type_enumerator.h"

namespace cvc5::internal {
namespace theory {
namespace arrays {

MacroRewriteElaborator::MacroRewriteElaborator(Env& env) : EnvObj(env) {}

MacroRewriteElaborator::~MacroRewriteElaborator() {}

bool MacroRewriteElaborator::ensureProofForDistinctValues(CDProof* cdp,
                                                          const Node& a,
                                                          const Node& b)
{
  Trace("arrays-elab") << "Distinct array values " << a << " " << b
                       << std::endl;
  Assert(a.isConst() && b.isConst() && a.getType().isArray() && a != b);
  NodeManager* nm = nodeManager();
  Node falseNode = nm->mkConst(false);
  Node eqArrays = a.eqNode(b);
  Node neq = eqArrays.notNode();
  // Two constant arrays differ at every index, so at the extensionality
  // skolem too, which needs no value of the index sort (an uninterpreted sort
  // has none that a proof can mention).
  Node k = a.getKind() == Kind::STORE || b.getKind() == Kind::STORE
               ? findDifference(a, b)
               : SkolemCache::getExtIndexSkolem(nm, neq);
  if (k.isNull())
  {
    Trace("arrays-elab") << "...no index where they differ" << std::endl;
    return false;
  }
  //                     ------------- ... ------------- (proveRead)
  //  (= a b)            (select a k) = ea   (select b k) = eb
  //  ------------------- CONG
  //  (select a k) = (select b k)
  //  -------------------------------------------- TRANS
  //  (= ea eb)                                      (not (= ea eb))
  //  ------------------------------------------------------------- CONTRA
  //  false
  //  ---------- SCOPE {(= a b)}
  //  (not (= a b))
  // It derives false under an assumption, so it gets a CDProof of its own,
  // lest that conclusion clash with one of cdp's.
  CDProof pf(d_env);
  Node ea = proveRead(&pf, a, k);
  Node eb = proveRead(&pf, b, k);
  Assert(ea != eb);
  Node eqElems = ea.eqNode(eb);
  proveDistinctValues(&pf, ea, eb);
  Node selA = nm->mkNode(Kind::SELECT, a, k);
  Node selB = nm->mkNode(Kind::SELECT, b, k);
  Node eqSels = expr::proveCong(d_env, &pf, selA, {eqArrays, Node()});
  Assert(eqSels == selA.eqNode(selB));
  pf.addStep(eqElems,
             ProofRule::TRANS,
             {ea.eqNode(selA), eqSels, selB.eqNode(eb)},
             {});
  pf.addStep(falseNode, ProofRule::CONTRA, {eqElems, eqElems.notNode()}, {});
  pf.addStep(neq, ProofRule::SCOPE, {falseNode}, {eqArrays});
  cdp->addProof(pf.getProofFor(neq));
  return true;
}

bool MacroRewriteElaborator::ensureProofForNormalizeConstant(CDProof* cdp,
                                                             const Node& eq)
{
  Trace("arrays-elab") << "Normalize constant " << eq << std::endl;
  if (eq.getKind() != Kind::EQUAL || eq[0].getKind() != Kind::STORE
      || !eq[0][0].isConst() || !eq[0][1].isConst() || !eq[0][2].isConst()
      || !eq[1].isConst())
  {
    DebugUnhandled() << "not an array normalization: " << eq;
    return false;
  }
  Node l = eq[0];
  Node r = eq[1];
  Assert(l != r);
  // the store indices of both, at which they must read the same elements
  std::vector<Node> indices = getStoreIndices(l, r);
  for (const Node& i : indices)
  {
    if (read(l, i) != read(r, i))
    {
      Trace("arrays-elab") << "...differ at " << i << std::endl;
      DebugUnhandled() << "no proof of the array normalization " << eq;
      return false;
    }
  }
  NodeManager* nm = nodeManager();
  Node defL = read(l, Node::null());
  Node defR = read(r, Node::null());
  // Where the defaults differ, the store indices must cover the index sort,
  // for which QUANT_COVER_CARD gives the cover formula (distinct indices), or
  // true for a sort of one element.
  Node cover;
  Node byCard;
  if (defL != defR)
  {
    // l is a store, so there is an index
    Assert(!indices.empty());
    cover = utils::mkCoverFormula(nm, l.getType().getArrayIndexType(), indices);
    byCard = d_env.getRewriter()->rewriteViaRule(
        ProofRewriteRule::QUANT_COVER_CARD, cover);
    if (byCard.isNull()
        || !(byCard == nm->mkConst(true) || byCard.getKind() == Kind::DISTINCT))
    {
      Trace("arrays-elab") << "...defaults differ, indices do not cover"
                           << std::endl;
      DebugUnhandled() << "no proof of the array normalization " << eq;
      return false;
    }
  }
  Node falseNode = nm->mkConst(false);
  Node eqArrays = l.eqNode(r);
  Node neqArrays = eqArrays.notNode();
  Node k = SkolemCache::getExtIndexSkolem(nm, neqArrays);
  Node selL = nm->mkNode(Kind::SELECT, l, k);
  Node selR = nm->mkNode(Kind::SELECT, r, k);
  Node eqSels = selL.eqNode(selR);
  Node ext = eqSels.notNode();
  // Each part derives false under an assumption, so it gets a CDProof of its
  // own, lest that conclusion clash with another's.
  CDProof pf(d_env);
  pf.addStep(ext, ProofRule::ARRAYS_EXT, {neqArrays}, {});
  for (const Node& i : indices)
  {
    //  (= i k)
    //  ------- SYMM
    //  (= k i)                       (proveRead)          (proveRead)
    //  ------------------------- CONG  ---------------  ---------------
    //  (select l k) = (select l i)    (select l i) = e   (select r i) = e
    //  ... and the same for r
    //  ----------------------------------------------------------- TRANS
    //  (= (select l k) (select r k))       (not (= (select l k) (select r k)))
    //  ---------------------------------------------------------------- CONTRA
    //  false
    //  ---------- SCOPE {(= i k)}
    //  (not (= i k))
    CDProof pi(d_env);
    pi.addStep(ext, ProofRule::ARRAYS_EXT, {neqArrays}, {});
    Node eqIK = i.eqNode(k);
    Node eqKI = k.eqNode(i);
    pi.addStep(eqKI, ProofRule::SYMM, {eqIK}, {});
    Node selLi = nm->mkNode(Kind::SELECT, l, i);
    Node selRi = nm->mkNode(Kind::SELECT, r, i);
    Node congL = expr::proveCong(d_env, &pi, selL, {Node(), eqKI});
    Node congR = expr::proveCong(d_env, &pi, selR, {Node(), eqKI});
    Assert(congL == selL.eqNode(selLi) && congR == selR.eqNode(selRi));
    Node e = proveRead(&pi, l, i);
    Node er = proveRead(&pi, r, i);
    Assert(e == er);
    pi.addStep(eqSels,
               ProofRule::TRANS,
               {congL, selLi.eqNode(e), e.eqNode(selRi), selRi.eqNode(selR)},
               {});
    pi.addStep(falseNode, ProofRule::CONTRA, {eqSels, ext}, {});
    Node neqIK = eqIK.notNode();
    pi.addStep(neqIK, ProofRule::SCOPE, {falseNode}, {eqIK});
    pf.addProof(pi.getProofFor(neqIK));
  }
  // So both read their defaults at k.
  proveRead(&pf, l, k);
  proveRead(&pf, r, k);
  if (cover.isNull())
  {
    //  (select l k) = d   (select r k) = d
    //  ----------------------------------- TRANS
    //  (= (select l k) (select r k))       (not (= (select l k) (select r k)))
    //  ---------------------------------------------------------------- CONTRA
    //  false
    pf.addStep(
        eqSels, ProofRule::TRANS, {selL.eqNode(defL), defR.eqNode(selR)}, {});
    pf.addStep(falseNode, ProofRule::CONTRA, {eqSels, ext}, {});
  }
  else
  {
    // The indices I = i1 ... in cover the index sort, so k is one of them; F
    // is their cover formula (see utils::mkCoverFormula):
    //  ------------------ QUANT_COVER_CARD  --------------------- DISTINCT_TRUE
    //  (= F (distinct I))                   (= (distinct I) true)
    //  ---------------------------------------------------------- TRANS
    //  (= F true)
    //  ---------- TRUE_ELIM
    //  F
    //  -------------------------- INSTANTIATE
    //  (or (= i1 k) ... (= in k))   (not (= i1 k)) ... (not (= in k))
    //  ------------------------------------------------------------ CHAIN_RES
    //  false
    // For a sort of one element, QUANT_COVER_CARD gives (= F true) itself.
    Node eqCover = cover.eqNode(byCard);
    pf.addTheoryRewriteStep(eqCover, ProofRewriteRule::QUANT_COVER_CARD);
    Node coverTrue = cover.eqNode(nm->mkConst(true));
    if (!byCard.isConst())
    {
      Node distinctTrue = byCard.eqNode(nm->mkConst(true));
      pf.addTheoryRewriteStep(distinctTrue, ProofRewriteRule::DISTINCT_TRUE);
      pf.addStep(coverTrue, ProofRule::TRANS, {eqCover, distinctTrue}, {});
    }
    pf.addStep(cover, ProofRule::TRUE_ELIM, {coverTrue}, {});
    Node inst = utils::mkCoverInstance(cover, k);
    pf.addStep(
        inst, ProofRule::INSTANTIATE, {cover}, {nm->mkNode(Kind::SEXPR, k)});
    if (inst.getKind() == Kind::OR)
    {
      std::vector<Node> children{inst};
      std::vector<Node> pols;
      std::vector<Node> lits;
      for (const Node& lit : inst)
      {
        children.push_back(lit.notNode());
        pols.push_back(nm->mkConst(true));
        lits.push_back(lit);
      }
      pf.addStep(
          falseNode,
          ProofRule::CHAIN_RESOLUTION,
          children,
          {nm->mkNode(Kind::SEXPR, pols), nm->mkNode(Kind::SEXPR, lits)});
    }
    else
    {
      pf.addStep(falseNode, ProofRule::CONTRA, {inst, inst.notNode()}, {});
    }
  }
  //  false
  //  ------------------ SCOPE {(not (= l r))}
  //  (not (not (= l r)))
  //  ------------------ NOT_NOT_ELIM
  //  (= l r)
  Node notNeq = neqArrays.notNode();
  pf.addStep(notNeq, ProofRule::SCOPE, {falseNode}, {neqArrays});
  pf.addStep(eqArrays, ProofRule::NOT_NOT_ELIM, {notNeq}, {});
  cdp->addProof(pf.getProofFor(eqArrays));
  return true;
}

void MacroRewriteElaborator::proveDistinctValues(CDProof* cdp,
                                                 const Node& a,
                                                 const Node& b)
{
  if (a.getType().isArray() && ensureProofForDistinctValues(cdp, a, b))
  {
    return;
  }
  cdp->addStep(a.eqNode(b).notNode(), ProofRule::DISTINCT_VALUES, {}, {a, b});
}

Node MacroRewriteElaborator::read(const Node& a, const Node& i)
{
  Node cur = a;
  while (cur.getKind() == Kind::STORE)
  {
    if (!i.isNull() && cur[1] == i)
    {
      return cur[2];
    }
    cur = cur[0];
  }
  return utils::getConstArrayDefault(cur);
}

Node MacroRewriteElaborator::proveRead(CDProof* cdp,
                                       const Node& a,
                                       const Node& i)
{
  // select(a, i) = select(a', i) = ... = element, past the stores of the
  // chain at other indices, to a store at i or the constant array
  NodeManager* nm = nodeManager();
  std::vector<Node> steps;
  Node cur = a;
  Node elem;
  while (elem.isNull())
  {
    Node sel = nm->mkNode(Kind::SELECT, cur, i);
    if (cur.getKind() != Kind::STORE)
    {
      Assert(utils::isConstArray(cur));
      elem = utils::getConstArrayDefault(cur);
      Node eq = sel.eqNode(elem);
      cdp->addTheoryRewriteStep(eq, ProofRewriteRule::ARRAYS_SELECT_CONST);
      steps.push_back(eq);
    }
    else if (cur[1] == i)
    {
      elem = cur[2];
      Node eq = sel.eqNode(elem);
      cdp->addStep(eq, ProofRule::ARRAYS_READ_OVER_WRITE_1, {}, {sel});
      steps.push_back(eq);
    }
    else
    {
      // the store index is on the left, as ARRAYS_READ_OVER_WRITE requires
      if (i.isConst())
      {
        proveDistinctValues(cdp, cur[1], i);
      }
      Node eq = sel.eqNode(nm->mkNode(Kind::SELECT, cur[0], i));
      cdp->addStep(eq,
                   ProofRule::ARRAYS_READ_OVER_WRITE,
                   {cur[1].eqNode(i).notNode()},
                   {sel});
      steps.push_back(eq);
      cur = cur[0];
    }
  }
  if (steps.size() > 1)
  {
    cdp->addStep(nm->mkNode(Kind::SELECT, a, i).eqNode(elem),
                 ProofRule::TRANS,
                 steps,
                 {});
  }
  return elem;
}

std::vector<Node> MacroRewriteElaborator::getStoreIndices(const Node& a,
                                                          const Node& b)
{
  std::vector<Node> indices;
  std::unordered_set<Node> seen;
  for (const Node& arr : {a, b})
  {
    Node cur = arr;
    for (; cur.getKind() == Kind::STORE; cur = cur[0])
    {
      if (seen.insert(cur[1]).second)
      {
        indices.push_back(cur[1]);
      }
    }
    Assert(utils::isConstArray(cur));
  }
  return indices;
}

Node MacroRewriteElaborator::findDifference(const Node& a, const Node& b)
{
  std::vector<Node> indices = getStoreIndices(a, b);
  for (const Node& k : indices)
  {
    if (read(a, k) != read(b, k))
    {
      return k;
    }
  }
  // Otherwise only the defaults can differ, at an index neither stores at:
  // the first value of the index sort that is none of the store indices.
  // There are |indices| of those, so it is among the first |indices| + 1
  // distinct values the enumerator gives, if the sort has that many (the
  // enumerator may repeat a value, as for floating-point NaNs).
  std::unordered_set<Node> seen(indices.begin(), indices.end());
  TypeNode itype = a.getType().getArrayIndexType();
  for (TypeEnumerator te(itype); !te.isFinished(); ++te)
  {
    Node k = *te;
    if (!seen.count(k))
    {
      // A proof cannot mention a value of an uninterpreted sort. Skipping to
      // a later value would not do: those of (Array U Int) after the first
      // are all stores at a value of U. For an index sort of arrays, a
      // constant array that is none of the store indices serves instead. For
      // other index sorts, such as datatypes, sets or sequences over U, there
      // may be no value without one, and the step stays DISTINCT_VALUES.
      if (hasUninterpretedSortValue(k))
      {
        Trace("arrays-elab")
            << "...the index " << k
            << " contains a value of an uninterpreted sort" << std::endl;
        k = itype.isArray() ? findConstArrayIndex(itype, seen) : Node::null();
        if (k.isNull() || hasUninterpretedSortValue(k))
        {
          return Node::null();
        }
        Trace("arrays-elab") << "...the index " << k << " instead" << std::endl;
      }
      if (read(a, k) != read(b, k))
      {
        return k;
      }
      break;
    }
  }
  DebugUnhandled() << "no index where " << a << " and " << b << " differ";
  return Node::null();
}

Node MacroRewriteElaborator::findConstArrayIndex(
    const TypeNode& itype, const std::unordered_set<Node>& seen)
{
  // the array sorts down to the innermost element sort, which is no array
  std::vector<TypeNode> atypes;
  TypeNode etype = itype;
  for (; etype.isArray(); etype = etype.getArrayConstituentType())
  {
    atypes.push_back(etype);
  }
  NodeManager* nm = nodeManager();
  for (TypeEnumerator te(etype); !te.isFinished(); ++te)
  {
    Node k = *te;
    for (auto it = atypes.rbegin(); it != atypes.rend(); ++it)
    {
      k = utils::mkConstArray(nm, *it, k);
    }
    if (!seen.count(k))
    {
      return k;
    }
  }
  return Node::null();
}

bool MacroRewriteElaborator::hasUninterpretedSortValue(const Node& v)
{
  std::vector<Node> visit{v};
  while (!visit.empty())
  {
    Node cur = visit.back();
    visit.pop_back();
    if (cur.getKind() == Kind::UNINTERPRETED_SORT_VALUE)
    {
      return true;
    }
    if (cur.getKind() == Kind::STORE_ALL)
    {
      visit.push_back(utils::getConstArrayDefault(cur));
    }
    else if (cur.getKind() == Kind::CONST_SEQUENCE)
    {
      const std::vector<Node>& elems = cur.getConst<Sequence>().getVec();
      visit.insert(visit.end(), elems.begin(), elems.end());
    }
    else
    {
      visit.insert(visit.end(), cur.begin(), cur.end());
    }
  }
  return false;
}

}  // namespace arrays
}  // namespace theory
}  // namespace cvc5::internal
