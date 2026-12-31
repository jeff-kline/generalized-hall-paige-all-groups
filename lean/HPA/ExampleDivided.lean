-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Divided

/-! # An instance of `Divided.F_of_divided_lists`

`p = 2`, three points, `Γ = (C₂ × C₂)²`, one object with only the identity, three free cells (one on each
pair), all shift groups `C₂ × C₂`, and a design of multiplicity two over the trivial group. -/

@[expose] public noncomputable section

namespace HPA

namespace ExampleDivided

open HPT CategoryTheory Assemble Division Divided

abbrev V := Multiplicative (ZMod 2 × ZMod 2)

abbrev Γ := V × V

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Ob := Discrete PUnit.{1}

def pr : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (0, 2)]

def S (_ : Fin 3) : Subgroup (V × V) := ⊥

/-- The three labellings: with `α a = (a, 1)`, `β a = (1, a)`, `γ a = (a, a)`, the cells read
`α u₀ β u₁`, `β u₁ γ u₂` and `γ u₂ α u₀`. -/
def lbl (x : Fin 3) (w : V × V) : Γ :=
  ![(w.1, w.2), (w.2, w.1 * w.2), (w.1 * w.2, w.1)] x

theorem lbl_inj : ∀ x : Fin 3, ∀ a b : V × V, lbl x a = lbl x b → a = b := by decide

theorem lbl_surj : ∀ x : Fin 3, ∀ b : Γ, ∃ a : V × V, lbl x a = b := by decide

theorem lbl_bij (x : Fin 3) : Function.Bijective (lbl x) := ⟨fun a b => lbl_inj x a b, lbl_surj x⟩

def el (x : Fin 3) (q : (V × V) ⧸ S x) : Γ := lbl x (QuotientGroup.quotientBot.toEquiv q)

theorem el_mk (x : Fin 3) (w : V × V) : el x (QuotientGroup.mk w) = lbl x w := rfl

theorem el_bij (x : Fin 3) : Function.Bijective (el x) :=
  (lbl_bij x).comp QuotientGroup.quotientBot.toEquiv.bijective

theorem product : ∀ u0 u1 u2 : V, lbl 0 (u0, u1) * lbl 1 (u1, u2) = lbl 2 (u2, u0) := by decide

theorem hfV : ∃ g h : V →* Division.M 2, Division.Indep g h := by
  refine ⟨AddMonoidHom.toMultiplicative (AddMonoidHom.fst (ZMod 2) (ZMod 2)),
    AddMonoidHom.toMultiplicative (AddMonoidHom.snd (ZMod 2) (ZMod 2)), fun x y h => ?_⟩
  have h1 := h (.ofAdd (1, 0))
  have h2 := h (.ofAdd (0, 1))
  change x * 1 + y * 0 = 0 at h1
  change x * 0 + y * 1 = 0 at h2
  rw [mul_one, mul_zero, add_zero] at h1
  rw [mul_one, mul_zero, zero_add] at h2
  exact ⟨h1, h2⟩

/-- **The hypotheses of `F_of_divided_lists` are satisfiable** (with `Division.HallPaige`). -/
theorem instance_ (hHP : HallPaige.{0}) : F 3 Γ := by
  let o : Ob := ⟨⟨⟩⟩
  have hom : ∀ X Y : Ob, Subsingleton (X ⟶ Y) := fun X Y => inferInstance
  have obj : ∀ X : Ob, X = o := fun X => by
    obtain ⟨⟨⟩⟩ := X
    rfl
  refine F_of_divided_lists (Ob := Ob) (v := 3) (p := 2) (S := S) (A := fun _ => V) (B := fun _ => V) el
    hHP o (fun X => ⟨eqToHom (obj X).symm⟩) pr (fun _ => ⟨o, o, 𝟙 o⟩) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j hij γ
    have key : ∀ i j : Fin 3, i < j → ∃ x, pr x = (i, j) := by decide
    have inj : ∀ x y, pr x = pr y → x = y := by decide
    obtain ⟨x, hx⟩ := key i j hij
    obtain ⟨q, hq⟩ := (el_bij x).surjective γ
    refine ⟨⟨x, q⟩, ⟨hx, hq⟩, ?_⟩
    rintro ⟨y, r⟩ ⟨hy, hr⟩
    obtain rfl := inj y x (hy.trans hx.symm)
    obtain rfl := (el_bij y).injective (hr.trans hq.symm)
    rfl
  · intro x q hq _
    rw [Subgroup.mem_bot.1 hq]
    rfl
  · intro x q hq _
    rw [Subgroup.mem_bot.1 hq]
    rfl
  · intro x
    obtain ⟨g, h, ind⟩ := hfV
    refine ⟨g, h, ind, fun q hq => ?_, fun q hq => ?_⟩ <;> rw [Subgroup.mem_bot.1 hq] <;> exact map_one _
  · intro x
    obtain ⟨g, h, ind⟩ := hfV
    refine ⟨g, h, ind, fun q hq => ?_, fun q hq => ?_⟩ <;> rw [Subgroup.mem_bot.1 hq] <;> exact map_one _
  · intro i j k hij hjk X Y Z a b
    have ijk : ∀ i j k : Fin 3, i < j → j < k → i = 0 ∧ j = 1 ∧ k = 2 := by decide
    obtain ⟨rfl, rfl, rfl⟩ := ijk i j k hij hjk
    obtain rfl := obj X
    obtain rfl := obj Y
    obtain rfl := obj Z
    obtain rfl : a = 𝟙 o := Subsingleton.elim _ _
    obtain rfl : b = 𝟙 o := Subsingleton.elim _ _
    have single : ∀ m : Fin 3, Set.BijOn (fun _ : PUnit => m) Set.univ
        {t | pr t = pr m ∧ (⟨o, o, 𝟙 o⟩ : Assemble.Arrow Ob) = ⟨o, o, 𝟙 o⟩} := by
      intro m
      have inj : ∀ x y, pr x = pr y → x = y := by decide
      exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun a _ b _ _ => Subsingleton.elim a b,
        fun w hw => ⟨⟨⟩, Set.mem_univ _, (inj w m hw.1).symm⟩⟩
    have e : (𝟙 o ≫ 𝟙 o : o ⟶ o) = 𝟙 o := Category.comp_id _
    rw [e]
    refine ⟨PUnit, fun _ => id, single 0, single 1, single 2, fun _ => ⟨?_⟩⟩
    refine
      { U := fun _ => V
        a := fun _ => MulEquiv.refl V
        b := fun _ => MulEquiv.refl V
        mul := fun u => ?_
        card := fun _ => rfl
        stab := fun k => by
          change Nat.card (⊥ : Subgroup (V × V)) = Nat.card (⊥ : Subgroup (V × V))
          rfl
        same := fun k f => by
          have h : ∀ (x : Fin 3) (g : V × V → V), g 1 = 1 → ∀ q ∈ S x, f (g q) = 1 := by
            intro x g hg q hq
            rw [Subgroup.mem_bot.1 hq, hg, map_one]
          exact ⟨fun _ => h _ Prod.snd rfl, fun _ => h _ Prod.fst rfl⟩
        complete := Or.inl fun _ => rfl }
    change el 0 (QuotientGroup.mk (u 0, u 1)) * el 1 (QuotientGroup.mk (u 1, u 2)) =
      el 2 (QuotientGroup.mk (u 2, u 0))
    rw [el_mk, el_mk, el_mk]
    exact product _ _ _
  · refine ⟨ULift.{0} (Fin 2), inferInstance, fun _ => Finset.univ, fun _ _ => 1, fun _ => rfl, ?_⟩
    intro i j _ x
    have : Subsingleton (End o × Multiplicative (ZMod (Nat.card Ob))) := by
      have : Nat.card Ob = 1 := by simp
      have : Subsingleton (End o) := (End.homEquiv (X := o)).subsingleton
      rw [‹Nat.card Ob = 1›]
      exact inferInstanceAs (Subsingleton (End o × Multiplicative (ZMod 1)))
    have e : {r : ULift.{0} (Fin 2) // i ∈ Finset.univ ∧ j ∈ Finset.univ ∧
        (1 : End o × Multiplicative (ZMod (Nat.card Ob))) * 1⁻¹ = x} ≃ ULift.{0} (Fin 2) :=
      Equiv.subtypeUnivEquiv fun _ => ⟨Finset.mem_univ _, Finset.mem_univ _, Subsingleton.elim _ _⟩
    rw [Nat.card_congr e]
    simp

end ExampleDivided

end HPA

end
