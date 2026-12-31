-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Centre

/-! # Restoring the centre from one position

`Assemble.F_of_lists_centre` asks that the stripped first and third fibres be invariant under an involution
of `q L`.  Here the stripped fibres are products over positions, `m '' (∏ j, U j)` for an injective
homomorphism `m` from a product of groups into `q L`, and the invariance is asked at one position `j₀` only
("a single outside position at the chosen vertex suffices"). -/

@[expose] public section

universe u

namespace HPA

open HPT CategoryTheory

namespace Assemble

variable {J : Type u} [DecidableEq J] {V : J → Type u} [∀ j, Group (V j)] {Γ : Type u} [Group Γ]

/-- A shift at one position which keeps the local set keeps the image of the product. -/
theorem image_shift_position (m : (∀ j, V j) →* Γ) (U : ∀ j, Set (V j)) (j₀ : J) (a : V j₀)
    (ha : a * a = 1) (inv : (a * ·) '' U j₀ = U j₀) :
    (m (Pi.mulSingle j₀ a) * ·) '' (m '' Set.univ.pi U) = m '' Set.univ.pi U := by
  have mem : ∀ f ∈ Set.univ.pi U, Pi.mulSingle j₀ a * f ∈ Set.univ.pi U := by
    intro f hf j _
    by_cases h : j = j₀
    · subst h
      rw [Pi.mul_apply, Pi.mulSingle_eq_same, ← inv]
      exact ⟨_, hf _ (Set.mem_univ _), rfl⟩
    · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne h, one_mul]
      exact hf j (Set.mem_univ _)
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨_, mem f hf, map_mul _ _ _⟩
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨_, ⟨_, mem f hf, rfl⟩, ?_⟩
    have sq : Pi.mulSingle j₀ a * Pi.mulSingle j₀ a = (1 : ∀ j, V j) := by
      rw [← Pi.mulSingle_mul, ha, Pi.mulSingle_one]
    change m (Pi.mulSingle j₀ a) * m (Pi.mulSingle j₀ a * f) = m f
    rw [← map_mul, ← mul_assoc, sq, one_mul]

/-- **The design over `G`, with the invariance at one position.**  As `F_of_lists_centre`; for every
composable pair the stripped first and third fibres are the images under `m` of products of local sets,
and an involution `a` at one position `j₀` keeps the two local sets there. -/
theorem F_of_lists_centre_position {Ob : Type u} [Groupoid.{u} Ob] [Finite Ob]
    [∀ X Y : Ob, Finite (X ⟶ Y)] (o : Ob) (hconn : ∀ A : Ob, Nonempty (o ⟶ A))
    {G Γ : Type u} [Group G] [Finite G] [Group Γ]
    (q : G →* Γ) (hq : Function.Surjective q) (L : Subgroup G) (hker : q.ker ≤ L)
    (hcen : ∀ z ∈ q.ker, ∀ l ∈ L, l * z = z * l) (hcyc : IsCyclic q.ker) (k : ℕ)
    (hcard : Nat.card q.ker = 2 ^ k) {v : ℕ} (κ : Fin v → Fin v → Γ → Arrow Ob)
    (lists : ∀ p r s : Fin v, p < r → r < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
      ListOn {γ | κ p r γ = ⟨B, A, a⟩} {γ | κ r s γ = ⟨C, B, b⟩} {γ | κ p s γ = ⟨C, A, b ≫ a⟩})
    {J : Type u} [DecidableEq J] {V : J → Type u} [∀ j, Group (V j)] (m : (∀ j, V j) →* Γ)
    (hm : Function.Injective m) (hmL : ∀ f, m f ∈ L.map q)
    (shift : ∀ p r s : Fin v, p < r → r < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
      ∃ (p0 p1 p2 : G) (j₀ : J) (t : V j₀) (UX UW : ∀ j, Set (V j)), t ≠ 1 ∧ t * t = 1 ∧
        strip (q p0) (q p1) {γ | κ p r γ = ⟨B, A, a⟩} = m '' Set.univ.pi UX ∧
        strip (q p1) (q p2) {γ | κ r s γ = ⟨C, B, b⟩} ⊆ L.map q ∧
        strip (q p0) (q p2) {γ | κ p s γ = ⟨C, A, b ≫ a⟩} = m '' Set.univ.pi UW ∧
        (t * ·) '' UX j₀ = UX j₀ ∧ (t * ·) '' UW j₀ = UW j₀)
    (h : F v (End o × Multiplicative (ZMod (Nat.card Ob)))) : F v G := by
  refine F_of_lists_centre o hconn q hq L hker hcen hcyc k hcard κ lists
    (fun p r s hpr hrs A B C a b => ?_) h
  obtain ⟨p0, p1, p2, j₀, t, UX, UW, t1, t2, eX, sY, eW, iX, iW⟩ := shift p r s hpr hrs A B C a b
  have sub : ∀ U : ∀ j, Set (V j), m '' Set.univ.pi U ⊆ L.map q := by
    rintro U _ ⟨f, -, rfl⟩
    exact hmL f
  refine ⟨p0, p1, p2, m (Pi.mulSingle j₀ t), hmL _, fun e => t1 ?_, ?_, eX ▸ sub UX, sY, eW ▸ sub UW,
    ?_, ?_⟩
  · have := congrFun (hm (e.trans (map_one m).symm)) j₀
    rwa [Pi.mulSingle_eq_same] at this
  · rw [← map_mul, ← Pi.mulSingle_mul, t2, Pi.mulSingle_one, map_one]
  · rw [eX]
    exact image_shift_position m UX j₀ t t2 iX
  · rw [eW]
    exact image_shift_position m UW j₀ t t2 iW

end Assemble

end HPA

end
