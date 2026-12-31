-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.M11FactsCheck2

/-! # No other automorphisms of `M11` (part 1 of 3; the files are chained so that they compile in turn) -/

@[expose] public noncomputable section

namespace HPA

namespace Mathieu11

open M11Data

attribute [local irreducible] comp dig enc elt ds vs reps id0 certs invols sdInv sols cPows sdList

/-! ## The kernel checks -/

theorem chk_sols0 : (((cPows.drop 1).take 4).all fun p => invols.all (solOk p)) = true := by
  decide +kernel

end Mathieu11

end HPA

end
