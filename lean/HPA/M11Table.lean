-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.AddTable
public import HPA.M11Facts
public import HPA.M11Class

/-! # `M11` as an instance of `SimpleTable`, and `M11` added to the class from the published inputs alone

`Mathieu11.table` is the data of `HPA/M11.lean` and `HPA/M11Fill.lean`, so the hypotheses of
`SimpleTable.add` are consistent.  `Mathieu11.add_M11_of_published` removes `hMult` and `hAut` from
`Mathieu11.add_M11`: `M11` is proved simple, with every automorphism inner and trivial `2`-multiplier
(`HPA/M11Facts.lean`). -/

@[expose] public noncomputable section

namespace HPA

namespace Mathieu11

open HPT M11Data FreeExterior

attribute [local irreducible] comp dig enc perm ds vs reps id0

theorem nonabelian : ∃ a b : M11, a * b ≠ b * a := by
  obtain ⟨z, hz⟩ := exists_ne_one
  by_contra h
  exact hz (center_M11 z fun x => by
    by_contra hx
    exact h ⟨z, x, hx⟩)

/-- The tables of `M11`: the same subgroup of order nine for both colourings. -/
def table : SimpleTable M11 where
  V2 := V
  I2 := Fin 96
  rep2 := rep
  col2 := colour col2 2
  inj2 := inj
  out2 := out
  cover2 := cover
  lists2 := lists2
  V6 := V
  I6 := Fin 96
  rep6 := rep
  col6 i := Multiplicative.ofAdd (colour col6 6 i : ZMod 6)
  inj6 := inj
  out6 := out
  cover6 := cover
  lists6 a b := lists6 a.toAdd b.toAdd
  solvable := solvable_D
  six := by
    change 6 ∣ Nat.card D
    rw [card_D]
    decide
  small := by
    change Nat.card D < Nat.card M11
    rw [card_D, card_M11]
    decide
  big := by
    rw [card_M11]
    decide

/-- **Adding `M11`, with no assumption about `M11`.**  The assumptions are the published results used by
`add_type` and the statement for the old class. -/
theorem add_M11_of_published
    (hHP : ∀ (H : Type) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h2gen : ∀ (H : Type) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ∃ a b : H, Subgroup.closure {a, b} = ⊤)
    (h23 : ∀ (H : Type) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h346 : ∀ (H : Type) [Group H] [Finite H], ¬ CyclicSylow2 H → ¬ 3 ∣ Nat.card H →
      F 3 H → F 4 H → F 6 H → Satisfies H)
    (h4568 : ∀ (H : Type) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (Old : ∀ (T : Type) [Group T], Prop)
    (hIso : ∀ (A B : Type) [Group A] [Group B], (A ≃* B) → Old A → Old B)
    (hSuz : ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card T → Old T)
    (hOld : ∀ (H : Type) [Group H] [Finite H], Factors Old H → Satisfies H)
    (G : Type) [Group G] [Finite G] (hG : Factors (fun T _ => Old T ∨ Nonempty (T ≃* M11)) G) :
    Satisfies G :=
  have := isSimple
  SimpleTable.add hHP hFT h2gen h23 h3' h346 h4568 Old hIso hSuz hOld M11 nonabelian table
    (F_D h23 4 (by decide)) (F_D h23 6 (by decide)) inner
    (fun E _ _ p hp hc _ h2 hperf => mult E p hp hc h2 hperf) G hG

end Mathieu11

end HPA

end
