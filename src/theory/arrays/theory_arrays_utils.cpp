/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Util functions for theory arrays.
 */

#include "theory/arrays/theory_arrays_utils.h"

#include "expr/array_store_all.h"
#include "expr/bound_var_manager.h"
#include "expr/node_manager.h"
#include "expr/sort_to_term.h"

namespace cvc5::internal {
namespace theory {
namespace arrays {
namespace utils {

bool isConstArray(TNode n) { return n.getKind() == Kind::STORE_ALL; }

Node getConstArrayDefault(TNode n)
{
  Assert(n.getKind() == Kind::STORE_ALL);
  return n.getConst<ArrayStoreAll>().getValue();
}

Node mkConstArray(NodeManager* nm, const TypeNode& arrayType, const Node& t)
{
  Assert(t.isConst());
  return nm->mkConst(ArrayStoreAll(arrayType, t));
}

Node mkCoverFormula(NodeManager* nm,
                    TypeNode t,
                    const std::vector<Node>& indices)
{
  Assert(!indices.empty());
  // A variable for each list of indices, so that equal calls give equal
  // formulas, and so equal lemmas.
  Node i = nm->getBoundVarManager()->mkBoundVar(
      BoundVarId::ARRAYS_COVER, nm->mkNode(Kind::SEXPR, indices), "i", t);
  std::vector<Node> disj;
  for (const Node& k : indices)
  {
    disj.push_back(k.eqNode(i));
  }
  return nm->mkNode(
      Kind::FORALL, nm->mkNode(Kind::BOUND_VAR_LIST, i), nm->mkOr(disj));
}

Node mkCoverInstance(const Node& cover, const Node& t)
{
  Assert(cover.getKind() == Kind::FORALL && cover[0].getNumChildren() == 1);
  return cover[1].substitute(TNode(cover[0][0]), TNode(t));
}

}  // namespace utils
}  // namespace arrays
}  // namespace theory
}  // namespace cvc5::internal
