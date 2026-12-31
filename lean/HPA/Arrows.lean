-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Definitions
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Data.ZMod.Basic

/-! # Designs over a groupoid of arrows (`all:arrows`)

The paper enriches the patterns by one object per position; the result is a finite connected groupoid.
Proved here for every such groupoid with object set `Ob` and base object `o`: the group
`R = End o × C_M`, `M = |Ob|`, has as many elements as there are arrows starting at `o`, and a design over
`R` of multiplicity `t` gives rows of composable arrows which cover every arrow exactly `t` times on each
pair of points.

Not formalized here: the construction of the groupoid from patterns, positions and local objects (so the
formula `|R| = |K| ∏ m_a c_a` appears as the number of arrows out of `o`), and the statement that `R` is
admitted (it is `R₀ × C_M` with `R₀ = End o`). -/

@[expose] public section

universe u

namespace HPA

open HPT CategoryTheory

namespace Arrows

variable {Ob : Type u} [Groupoid.{u} Ob]

/-- The order of `R`: the number of arrows starting at the base object, if the groupoid is connected. -/
theorem card_R [Finite Ob] (o : Ob) [NeZero (Nat.card Ob)] [Finite (End o)]
    (hconn : ∀ A : Ob, Nonempty (o ⟶ A)) :
    Nat.card (End o × Multiplicative (ZMod (Nat.card Ob))) = Nat.card (Σ A : Ob, (o ⟶ A)) := by
  choose p hp using fun A => (hconn A).elim fun f => (⟨f, trivial⟩ : ∃ _ : o ⟶ A, True)
  have e : (Σ A : Ob, (o ⟶ A)) ≃ Ob × (o ⟶ o) :=
    (Equiv.sigmaCongrRight fun A =>
      ({ toFun := fun f => f ≫ Groupoid.inv (p A)
         invFun := fun x => x ≫ p A
         left_inv := fun f => by simp
         right_inv := fun x => by simp } : (o ⟶ A) ≃ (o ⟶ o))).trans (Equiv.sigmaEquivProd _ _)
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, mul_comm]
  exact congrArg₂ (· * ·)
    (show Nat.card (Multiplicative (ZMod (Nat.card Ob))) = Nat.card Ob from Nat.card_zmod _)
    (Nat.card_congr End.homEquiv)

/-- **Arrows from a design** (`all:arrows`). From a design over `End o × C_M` of multiplicity `t` there
are rows, each with an object `obj ρ i` at each point and arrows `f ρ i j : obj ρ j ⟶ obj ρ i`, which
compose along the row, have identities on the diagonal (and hence inverses), and on each ordered pair of
distinct points take every arrow of the groupoid exactly `t` times. -/
theorem rows_of_design [Finite Ob] (o : Ob) [NeZero (Nat.card Ob)]
    (hconn : ∀ A : Ob, Nonempty (o ⟶ A)) {P ι : Type u} [Finite ι] (S : ι → Finset P)
    (g : ι → P → End o × Multiplicative (ZMod (Nat.card Ob))) (t : ℕ) (hd : IsDesign S g t) :
    ∃ (obj : ι × ZMod (Nat.card Ob) → P → Ob)
      (f : ∀ (ρ : ι × ZMod (Nat.card Ob)) (i j : P), obj ρ j ⟶ obj ρ i),
      (∀ ρ i, f ρ i i = 𝟙 _) ∧ (∀ ρ i j k, f ρ j k ≫ f ρ i j = f ρ i k) ∧
      ∀ i j : P, i ≠ j → ∀ (A B : Ob) (a : B ⟶ A),
        Nat.card {ρ : ι × ZMod (Nat.card Ob) // i ∈ S ρ.1 ∧ j ∈ S ρ.1 ∧
          (⟨obj ρ j, obj ρ i, f ρ i j⟩ : Σ X Y : Ob, (X ⟶ Y)) = ⟨B, A, a⟩} = t := by
  have : Fintype Ob := Fintype.ofFinite Ob
  let e : ZMod (Nat.card Ob) ≃ Ob := Fintype.equivOfCardEq (by
    rw [ZMod.card, Nat.card_eq_fintype_card])
  choose p hp using fun A => (hconn A).elim fun f => (⟨f, trivial⟩ : ∃ _ : o ⟶ A, True)
  let obj : ι × ZMod (Nat.card Ob) → P → Ob := fun ρ i => e ((g ρ.1 i).2.toAdd + ρ.2)
  let q : ι → P → P → (o ⟶ o) := fun r i j => ((g r i).1 * ((g r j).1)⁻¹).asHom
  let f : ∀ (ρ : ι × ZMod (Nat.card Ob)) (i j : P), obj ρ j ⟶ obj ρ i := fun ρ i j =>
    Groupoid.inv (p (obj ρ j)) ≫ q ρ.1 i j ≫ p (obj ρ i)
  refine ⟨obj, f, fun ρ i => ?_, fun ρ i j k => ?_, fun i j hij A B a => ?_⟩
  · simp only [f, q, mul_inv_cancel, End.one_asHom, Category.id_comp, Groupoid.inv_comp]
  · have h : q ρ.1 i k = q ρ.1 j k ≫ q ρ.1 i j := by
      change _ = (((g ρ.1 i).1 * ((g ρ.1 j).1)⁻¹) * ((g ρ.1 j).1 * ((g ρ.1 k).1)⁻¹)).asHom
      simp only [q, mul_assoc, inv_mul_cancel_left]
    simp only [f, h, Category.assoc,
      reassoc_of% (Groupoid.comp_inv (p (obj ρ j)))]
  · obtain ⟨x, hx⟩ : ∃ x : o ⟶ o, x = p B ≫ a ≫ Groupoid.inv (p A) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : End o × Multiplicative (ZMod (Nat.card Ob)),
        y = (End.of x, Multiplicative.ofAdd (e.symm A - e.symm B)) := ⟨_, rfl⟩
    rw [← hd i j hij y]
    -- the data of a row determine its arrow
    have arrow : ∀ ρ : ι × ZMod (Nat.card Ob),
        (⟨obj ρ j, obj ρ i, f ρ i j⟩ : Σ X Y : Ob, (X ⟶ Y)) = ⟨B, A, a⟩ ↔
          obj ρ j = B ∧ obj ρ i = A ∧ q ρ.1 i j = x := by
      intro ρ
      have key : ∀ (X Y : Ob) (w : o ⟶ o), X = B → Y = A →
          ((⟨X, Y, Groupoid.inv (p X) ≫ w ≫ p Y⟩ : Σ X Y : Ob, (X ⟶ Y)) = ⟨B, A, a⟩ ↔
            w = p B ≫ a ≫ Groupoid.inv (p A)) := by
        rintro X Y w rfl rfl
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
        constructor
        · intro h
          rw [← h]
          simp
        · intro h
          rw [h]
          simp
      constructor
      · intro h
        have h1 : obj ρ j = B := congrArg (fun z : Σ X Y : Ob, (X ⟶ Y) => z.1) h
        have h2 : obj ρ i = A := congrArg (fun z : Σ X Y : Ob, (X ⟶ Y) => z.2.1) h
        exact ⟨h1, h2, ((key _ _ _ h1 h2).1 h).trans hx.symm⟩
      · rintro ⟨h1, h2, h3⟩
        exact (key _ _ _ h1 h2).2 (h3.trans hx)
    have shift : ∀ ρ : ι × ZMod (Nat.card Ob), (obj ρ j = B ∧ obj ρ i = A) ↔
        ρ.2 = e.symm A - (g ρ.1 i).2.toAdd ∧
          (g ρ.1 i).2.toAdd - (g ρ.1 j).2.toAdd = e.symm A - e.symm B := by
      intro ρ
      simp only [obj, ← Equiv.eq_symm_apply]
      constructor
      · rintro ⟨h1, h2⟩
        rw [← h1, ← h2]
        exact ⟨by ring, by ring⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linear_combination h1 - h2, by linear_combination h1⟩
    have quot : ∀ r : ι, g r i * (g r j)⁻¹ = y ↔
        q r i j = x ∧ (g r i).2.toAdd - (g r j).2.toAdd = e.symm A - e.symm B := by
      intro r
      rw [hy, Prod.ext_iff]
      refine and_congr (End.ext_iff) ?_
      change (g r i).2 * ((g r j).2)⁻¹ = _ ↔ _
      rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd,
        ← sub_eq_add_neg]
    refine Nat.card_congr
      { toFun := fun ρ => ⟨ρ.1.1, ρ.2.1, ρ.2.2.1, by
          obtain ⟨h1, h2, h3⟩ := (arrow _).1 ρ.2.2.2
          exact (quot _).2 ⟨h3, ((shift _).1 ⟨h1, h2⟩).2⟩⟩
        invFun := fun r => ⟨(r.1, e.symm A - (g r.1 i).2.toAdd), r.2.1, r.2.2.1, by
          obtain ⟨h3, h4⟩ := (quot _).1 r.2.2.2
          obtain ⟨h1, h2⟩ := (shift (r.1, e.symm A - (g r.1 i).2.toAdd)).2 ⟨rfl, h4⟩
          exact (arrow _).2 ⟨h1, h2, h3⟩⟩
        left_inv := fun ρ => by
          obtain ⟨h1, h2, -⟩ := (arrow _).1 ρ.2.2.2
          exact Subtype.ext (Prod.ext rfl ((shift _).1 ⟨h1, h2⟩).1.symm)
        right_inv := fun _ => rfl }

end Arrows

end HPA

end
