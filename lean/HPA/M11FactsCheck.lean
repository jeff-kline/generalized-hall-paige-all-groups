-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.M11Check
public import HPA.M11FactsData

/-! # Kernel checks for `HPA/M11Facts.lean`: simplicity -/

@[expose] public noncomputable section

namespace HPA

namespace Mathieu11

open M11Data

attribute [local irreducible] comp dig enc elt ds vs reps id0 certs invols sdInv sols cPows sdList

/-! ## The kernel checks -/

def pairOk (p : Nat × Nat) : Bool :=
  decide (p.1 < 7920) && decide (p.2 < 7920) && comp (elt p.1) (elt p.2) == id0

def conjC (h : Nat) (p : Nat × Nat) : Nat := comp (elt p.1) (comp h (elt p.2))

def prodC (h : Nat) (l : List (Nat × Nat)) : Nat := l.foldl (fun c p => comp c (conjC h p)) id0

def powC (c k : Nat) : Nat := (List.range k).foldl (fun r _ => comp r c) id0

def wordC (a b : Nat) (w : List Bool) : Nat := w.foldl (fun c l => comp c (cond l b a)) id0

theorem chk_certs : certs.all (fun c => decide (Valid c.1) && c.2.1.all pairOk && c.2.2.all pairOk &&
    prodC c.1 c.2.1 == genX && prodC c.1 c.2.2 == genY) = true := by
  decide +kernel

theorem chk_targets : (∀ c ∈ sdList, c = id0 ∨ c ∈ certs.map (·.1)) ∧
    (∀ c ∈ vs, c = id0 ∨ c ∈ certs.map (·.1)) ∧ five ∈ certs.map (·.1) ∧ eleven ∈ certs.map (·.1) := by
  decide +kernel

theorem chk_sd : sdS ∈ ds ∧ sdT ∈ ds ∧ sdList.length = 16 ∧ id0 ∈ sdList ∧
    (∀ c ∈ sdList, comp c sdS ∈ sdList ∧ comp c sdT ∈ sdList) ∧
    powC sdS 8 = id0 ∧ powC sdS 4 ≠ id0 ∧ comp sdT sdT = id0 ∧ sdT ≠ id0 ∧
    comp sdT (comp sdS sdT) = comp sdS (comp sdS sdS) ∧ comp sdT sdS ≠ comp sdS sdT := by
  decide +kernel

theorem chk_five : fiveAt < 7920 ∧ elt fiveAt = five := by
  decide +kernel

theorem chk_eleven : elevenAt < 7920 ∧ elt elevenAt = eleven := by
  decide +kernel

theorem chk_orders : powC five 5 = id0 ∧ five ≠ id0 ∧ powC eleven 11 = id0 ∧ eleven ≠ id0 ∧
    comp genX genX = id0 ∧ genX ≠ id0 := by
  decide +kernel

theorem chk_sdInv : sdInv.all (fun t => pairOk t.2 && conjC genX t.2 == t.1) = true ∧
    ∀ c ∈ sdList, comp c c = id0 → c = id0 ∨ c ∈ sdInv.map (·.1) := by
  decide +kernel

end Mathieu11

end HPA

end
