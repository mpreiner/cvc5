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

#include "cvc5_private.h"

#ifndef CVC5__THEORY__ARRAYS__THEORY_ARRAYS_UTILS_H
#define CVC5__THEORY__ARRAYS__THEORY_ARRAYS_UTILS_H

#include <vector>

#include "expr/node.h"
#include "expr/type_node.h"

namespace cvc5::internal {
namespace theory {
namespace arrays {
namespace utils {

/** Whether n is a constant array, a STORE_ALL. */
bool isConstArray(TNode n);
/** The default of constant array n, the element it stores at every index. */
Node getConstArrayDefault(TNode n);
/**
 * The constant array of sort arrayType storing the value t at every index, a
 * STORE_ALL.
 */
Node mkConstArray(NodeManager* nm, const TypeNode& arrayType, const Node& t);

/**
 * The formula "the indices cover t" as a quantifier,
 *   (forall ((i t)) (or (= k_1 i) ... (= k_m i)))
 * for the indices k_1, ..., k_m in the given order (one index: no OR). Its
 * bound variable is determined by the indices, so equal calls give equal
 * formulas. This is the forall encoding, and the formula the proofs of CongC
 * lemmas skolemize (see ArraysInferProofCons): its equalities have the index
 * on the left, as a disequality between a store index and a read index must
 * for ARRAYS_READ_OVER_WRITE.
 *
 * @param nm the node manager
 * @param t the index sort
 * @param indices the indices, at least one, ground terms of sort t
 */
Node mkCoverFormula(NodeManager* nm,
                    TypeNode t,
                    const std::vector<Node>& indices);

/**
 * The body of the cover formula `cover` (see mkCoverFormula) at the ground
 * term t: (or (= k_1 t) ... (= k_m t)), "t is one of the indices".
 */
Node mkCoverInstance(const Node& cover, const Node& t);

}  // namespace utils
}  // namespace arrays
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__ARRAYS__THEORY_ARRAYS_UTILS_H */
