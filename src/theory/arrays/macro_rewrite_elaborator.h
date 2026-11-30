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

#include "cvc5_private.h"

#ifndef CVC5__THEORY__ARRAYS__MACRO_REWRITE_ELABORATOR_H
#define CVC5__THEORY__ARRAYS__MACRO_REWRITE_ELABORATOR_H

#include <unordered_set>

#include "proof/proof.h"
#include "smt/env_obj.h"

namespace cvc5::internal {
namespace theory {
namespace arrays {

/**
 * Methods for elaborating proofs of rewrites over array values into
 * fine-grained steps, called during RARE proof reconstruction.
 *
 * An array value is a chain of stores over a constant array, all of whose
 * indices and elements are values. Its element at a value index is read off
 * the chain: ARRAYS_READ_OVER_WRITE past each store at another index (whose
 * premise is a disequality of two values), ARRAYS_READ_OVER_WRITE_1 at a
 * store at that index, and ARRAYS_SELECT_CONST at the constant array.
 */
class MacroRewriteElaborator : protected EnvObj
{
 public:
  MacroRewriteElaborator(Env& env);
  ~MacroRewriteElaborator();
  /**
   * Add to cdp a proof of (not (= a b)) for two different array values a and
   * b, instead of the DISTINCT_VALUES step that would otherwise prove it,
   * which the CPC signature does not cover for arrays. The proof reads both
   * at an index where their elements differ, and refutes (= a b) by
   * congruence:
   *   (= a b) => (= (select a k) (select b k)), and
   *   (select a k) = ea, (select b k) = eb, (not (= ea eb)).
   * Two constant arrays differ at every index: k is their extensionality
   * skolem @array_deq_diff(a, b). The disequality of the elements, and
   * those of indices the reads need, are proved the same way if they are
   * arrays, and by DISTINCT_VALUES otherwise.
   *
   * @param cdp The proof to add to.
   * @param a The first array value.
   * @param b The second array value, different from a.
   * @return true if a proof was added; false if findDifference found no index
   * where a and b differ. For normal forms of the rewriter, that is where
   * they differ only at indices that neither stores at, and the one it picks
   * contains a value of an uninterpreted sort U, which a proof cannot
   * mention: for index sorts such as (Set U) or a datatype with a field of
   * sort U, and for (Array U Bool) where both constant arrays are store
   * indices.
   */
  bool ensureProofForDistinctValues(CDProof* cdp, const Node& a, const Node& b);
  /**
   * Add to cdp a proof of eq, (= l r) for l = (store c i v), where c is an
   * array value, i and v are values, and r is the normal form of l: the
   * rewrite that MACRO_ARRAYS_NORMALIZE_CONSTANT proves, a rule the CPC
   * signature does not have. By extensionality: if l and r differ, they
   * differ at k = @array_deq_diff(l, r) (ARRAYS_EXT), and
   *  - k is none of the store indices j of l and r: for k = j, both read the
   *    same element at j;
   *  - so both read their defaults at k, which are the same, or else the
   *    store indices cover the index sort, which QUANT_COVER_CARD gives, and
   *    k is one of them.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven.
   * @return true if a proof was added; false otherwise, which cannot happen
   * for the rewriter's normal forms (an assertion failure where assertions
   * are on).
   */
  bool ensureProofForNormalizeConstant(CDProof* cdp, const Node& eq);

 private:
  /**
   * Add to cdp a proof of (not (= a b)) for two different values a and b: by
   * ensureProofForDistinctValues if they are arrays and that succeeds, and by
   * DISTINCT_VALUES otherwise.
   */
  void proveDistinctValues(CDProof* cdp, const Node& a, const Node& b);
  /**
   * The element of the array value a at the value index i, without a proof;
   * its default if i is null.
   */
  static Node read(const Node& a, const Node& i);
  /**
   * The element of the array value a at the index i, with a proof of
   * (= (select a i) element) added to cdp. If i is a value, the proof proves
   * the disequalities of i and the store indices it reads past; otherwise i
   * is none of the store indices, the element is the default, and cdp must
   * prove (not (= j i)) for each store index j.
   */
  Node proveRead(CDProof* cdp, const Node& a, const Node& i);
  /**
   * The store indices of the array values a and b, without repetitions, in
   * the order they occur in a and then in b.
   */
  static std::vector<Node> getStoreIndices(const Node& a, const Node& b);
  /**
   * An index at which the array values a and b have different elements: one of
   * their store indices, or else a value of the index sort that neither
   * stores at, the first the enumerator gives or, if that contains a value of
   * an uninterpreted sort and the index sort is an array sort,
   * findConstArrayIndex's. Null if there is none, which means that a and b
   * are equal (an assertion failure where assertions are on), or if that
   * value contains a value of an uninterpreted sort, which a proof cannot
   * mention.
   */
  Node findDifference(const Node& a, const Node& b);
  /**
   * The first constant array of the array sort itype that is not in seen, of
   * those whose default is (for arrays of arrays, a constant array of the
   * element sort, down to) a value of the innermost element sort, in the
   * order its enumerator gives them. Null if there is none.
   */
  Node findConstArrayIndex(const TypeNode& itype,
                           const std::unordered_set<Node>& seen);
  /**
   * Whether the value v contains a value of an uninterpreted sort, also as the
   * default of a constant array or as an element of a constant sequence.
   */
  static bool hasUninterpretedSortValue(const Node& v);
};

}  // namespace arrays
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__ARRAYS__MACRO_REWRITE_ELABORATOR_H */
