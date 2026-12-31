-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Structure
public import HPT.Classes

/-! # Assembly: all finite groups, from the two remaining inputs

The library `HPT` supplies the reduction to a least failure and its shape. Here the two inputs that are
not formalized enter as explicit hypotheses, `hSimple` and `hRes`, next to the quoted published theorems.
The conclusion is conditional on all of them. -/

@[expose] public section

universe u

namespace HPA

open HPT

/-- **All finite groups, conditionally.**

Quoted published results, as hypotheses, in the forms used by `HPT.exists_least_failure`: `hHP`
(Hall--Paige), `hFT` (odd order), `h2gen` (two generators for finite simple groups), `h23`, `h3'`, `h346`,
`h4568`.

Inputs of the present argument, as hypotheses (not proved in this library):
* `hSimple`: `F 4` and `F 6` for a nonabelian simple group, given the conjecture for all smaller groups;
* `hRes`: `F 5` and `F 8` for a group with the `HPT.Shape` of a least failure, given the conjecture for
  all smaller groups.

Both may use the induction hypothesis on smaller orders; nothing is assumed about it beyond that. The
proof is by strong induction on the order.

**What this does not prove.** `hSimple` and `hRes` contain all the new mathematics of the paper: the
constructions for the simple groups and for the residual groups of five and eight points. This theorem only
checks that these inputs, with the quoted published results, give the statement for all finite groups. -/
theorem all_groups_satisfy
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h2gen : ∀ (H : Type u) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ∃ a b : H, Subgroup.closure {a, b} = ⊤)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h346 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → ¬ 3 ∣ Nat.card H →
      F 3 H → F 4 H → F 6 H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (hSimple : ∀ (H : Type u) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      (∀ (K : Type u) [Group K] [Finite K], Nat.card K < Nat.card H → Satisfies K) → F 4 H ∧ F 6 H)
    (hRes : ∀ (G : Type u) [Group G] [Finite G] (D L : Subgroup G), Shape G D L →
      (∀ (K : Type u) [Group K] [Finite K], Nat.card K < Nat.card G → Satisfies K) → F 5 G ∧ F 8 G)
    (G : Type u) [Group G] [Finite G] : Satisfies G := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hn
  have hsm : ∀ (K : Type u) [Group K] [Finite K], Nat.card K < Nat.card G → Satisfies K :=
    fun K _ _ h => ih _ h K rfl
  by_contra hS
  -- the class of groups of order at most that of `G`
  let C : ∀ (H : Type u) [Group H], Prop := fun H _ => Finite H ∧ Nat.card H ≤ Nat.card G
  have hCn : ∀ (H : Type u) [Group H] (N : Subgroup H) [N.Normal], C H → C N := by
    intro H _ N _ ⟨hf, hle⟩
    exact ⟨inferInstance, (Nat.le_of_dvd Nat.card_pos N.card_subgroup_dvd_card).trans hle⟩
  have hCq : ∀ (H : Type u) [Group H] (N : Subgroup H) [N.Normal], C H → C (H ⧸ N) := by
    intro H _ N _ ⟨hf, hle⟩
    exact ⟨inferInstance,
      (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective N)).trans hle⟩
  have hCs : ∀ (H : Type u) [Group H] [Finite H], C H → IsSimpleGroup H →
      (∃ a b : H, a * b ≠ b * a) → F 4 H ∧ F 6 H := fun H _ _ hC hs hab =>
    hSimple H hs hab fun K _ _ hK => hsm K (lt_of_lt_of_le hK hC.2)
  have hCG : C G := ⟨inferInstance, le_rfl⟩
  have h3 : 3 ∣ Nat.card G := by
    by_contra h
    exact hS (class_prime_to_three hHP hFT h2gen h23 h3' h346 C hCn hCq hCs G hCG h)
  have h46 : FourSix G := joint_reduction hHP (fourSix_of_two_group h23) hFT h2gen C hCn hCq
    (fun K _ _ hK hs hab _ => hCs K hK hs hab) G hCG
  have hq : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ → Satisfies (G ⧸ N) := by
    intro N _ hne
    refine hsm _ ?_
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).2 hne)
  have hN : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊤ → Satisfies N := by
    intro N _ hne
    refine hsm _ (lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos N.card_subgroup_dvd_card) ?_)
    exact fun h => hne (Subgroup.eq_top_of_card_eq N h)
  obtain ⟨D, L, hshape⟩ := shape_of_least_failure hHP hFT h23 h4568 G h3 h46 hq hN hS
  have h58 := (least_failure hHP h23 h4568 G h3 h46
    (fun N _ h => hFT N h) (fun N _ h => hFT _ h) hq hN hS).2.2.1
  exact h58 (hRes G D L hshape hsm)

end HPA

end
