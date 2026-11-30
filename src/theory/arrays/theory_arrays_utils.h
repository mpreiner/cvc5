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

#include "expr/node.h"

namespace cvc5::internal {
namespace theory {
namespace arrays {
namespace utils {

/** Whether n is a constant array, a STORE_ALL. */
bool isConstArray(TNode n);
/** The default of constant array n, the element it stores at every index. */
Node getConstArrayDefault(TNode n);

}  // namespace utils
}  // namespace arrays
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__ARRAYS__THEORY_ARRAYS_UTILS_H */
