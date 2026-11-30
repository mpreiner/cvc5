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

}  // namespace utils
}  // namespace arrays
}  // namespace theory
}  // namespace cvc5::internal
