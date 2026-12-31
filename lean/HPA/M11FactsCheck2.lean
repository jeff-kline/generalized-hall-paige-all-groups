-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.M11FactsCheck

/-! # Kernel checks for `HPA/M11Facts.lean`: the involutions and the solutions -/

@[expose] public noncomputable section

namespace HPA

namespace Mathieu11

open M11Data

attribute [local irreducible] comp dig enc elt ds vs reps id0 certs invols sdInv sols cPows sdList

/-! ## The kernel checks -/

/-- The list of involutions is closed under conjugation by the generators. -/
theorem chk_class : genX ∈ invols ∧ ∀ t ∈ invols, comp genX (comp t genX) ∈ invols ∧
    comp genY (comp t (powC genY 3)) ∈ invols := by
  decide +kernel

theorem chk_cPows : cPows = (List.range 11).map (powC (comp genX genY)) := by
  decide +kernel

theorem chk_orderC : powC (comp genX genY) 11 = id0 ∧ comp genX genY ≠ id0 ∧ powC genY 4 = id0 := by
  decide +kernel

theorem chk_sols_list : sols.all (fun q => pairOk q.2.2 && conjC genX q.2.2 == q.1 &&
    conjC (comp genX genY) q.2.2 == q.2.1) = true := by
  decide +kernel

theorem chk_rels : rels.all (fun r => powC (wordC genX genY r.1) r.2 == id0) = true := by
  decide +kernel

def solOk (p t : Nat) : Bool :=
  let y := comp t p
  let y2 := comp y y
  comp y2 y2 != id0 || !(rels.all fun r => powC (wordC t y r.1) r.2 == id0) ||
    sols.any fun q => q.1 == t && q.2.1 == p

end Mathieu11

end HPA

end
