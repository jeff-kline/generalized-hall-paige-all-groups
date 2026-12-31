-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Definitions
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.GroupTheory.Coset.Card

/-! # One idempotent cell supplies a group table

`X = T x T` is a double coset of a subgroup `T` of a group `A`, and `H` is a finite subgroup of `A`.
The translates `a X b` with `a b ∈ H` are, when `H` normalizes `T`, the `T`-double cosets in `H x H`.
If the two projections `P`, `Q` of the stabilizer of `X` have the same index `m` in `H`, these cells are
parametrized without repetition by `Fin m × Fin m × P ⧸ P0`, and if `x y x*y ∈ X` this parametrization
carries composable pairs to cells that contain a product. The outer-bit extension of the construction
is not formalized here. -/

@[expose] public section

universe u

namespace HPA

open HPT

namespace Orbit

variable {A : Type u} [Group A]

/-- The set `a X b`. -/
def tr (a b : A) (X : Set A) : Set A := (fun z => a * z * b) '' X

theorem tr_tr (a b c d : A) (X : Set A) : tr a b (tr c d X) = tr (a * c) (d * b) X := by
  unfold tr
  rw [Set.image_image]
  congr 1
  funext z
  simp only [mul_assoc]

theorem tr_one (X : Set A) : tr 1 1 X = X := by
  unfold tr
  simp

variable (H : Subgroup A) (X : Set A)

/-- The elements `p` of `H` with `p X = X q` for some `q` in `H`. -/
def leftProj : Subgroup H where
  carrier := {p | ∃ q : H, tr (p : A) 1 X = tr 1 (q : A) X}
  one_mem' := ⟨1, rfl⟩
  mul_mem' := by
    rintro p p' ⟨q, h⟩ ⟨q', h'⟩
    refine ⟨q * q', ?_⟩
    calc tr ((p * p' : H) : A) 1 X = tr (p : A) 1 (tr (p' : A) 1 X) := by simp [tr_tr]
      _ = tr 1 (q' : A) (tr (p : A) 1 X) := by rw [h']; simp [tr_tr]
      _ = tr 1 ((q * q' : H) : A) X := by rw [h]; simp [tr_tr]
  inv_mem' := by
    rintro p ⟨q, h⟩
    refine ⟨q⁻¹, ?_⟩
    have e : tr ((p⁻¹ : H) : A) (q : A) X = X := by
      calc tr ((p⁻¹ : H) : A) (q : A) X = tr ((p⁻¹ : H) : A) 1 (tr 1 (q : A) X) := by simp [tr_tr]
        _ = X := by rw [← h]; simp [tr_tr, tr_one]
    calc tr ((p⁻¹ : H) : A) 1 X = tr 1 ((q⁻¹ : H) : A) (tr ((p⁻¹ : H) : A) (q : A) X) := by
          simp [tr_tr]
      _ = _ := by rw [e]

/-- The elements `q` of `H` with `p X = X q` for some `p` in `H`. -/
def rightProj : Subgroup H where
  carrier := {q | ∃ p : H, tr (p : A) 1 X = tr 1 (q : A) X}
  one_mem' := ⟨1, rfl⟩
  mul_mem' := by
    rintro q q' ⟨p, h⟩ ⟨p', h'⟩
    refine ⟨p * p', ?_⟩
    calc tr ((p * p' : H) : A) 1 X = tr (p : A) 1 (tr (p' : A) 1 X) := by simp [tr_tr]
      _ = tr 1 (q' : A) (tr (p : A) 1 X) := by rw [h']; simp [tr_tr]
      _ = tr 1 ((q * q' : H) : A) X := by rw [h]; simp [tr_tr]
  inv_mem' := by
    rintro q ⟨p, h⟩
    refine ⟨p⁻¹, ?_⟩
    have e : tr ((p⁻¹ : H) : A) (q : A) X = X := by
      calc tr ((p⁻¹ : H) : A) (q : A) X = tr ((p⁻¹ : H) : A) 1 (tr 1 (q : A) X) := by simp [tr_tr]
        _ = X := by rw [← h]; simp [tr_tr, tr_one]
    calc tr ((p⁻¹ : H) : A) 1 X = tr 1 ((q⁻¹ : H) : A) (tr ((p⁻¹ : H) : A) (q : A) X) := by
          simp [tr_tr]
      _ = _ := by rw [e]

/-- The stabilizer `P0 = {a ∈ H | a X = X}`, as a subgroup of `P = leftProj H X`. -/
def leftStab : Subgroup (leftProj H X) where
  carrier := {p | tr ((p : H) : A) 1 X = X}
  one_mem' := tr_one X
  mul_mem' := by
    intro p p' h h'
    change tr ((p : H) : A) 1 X = X at h
    change tr ((p' : H) : A) 1 X = X at h'
    change tr (((p * p' : leftProj H X) : H) : A) 1 X = X
    calc _ = tr ((p : H) : A) 1 (tr ((p' : H) : A) 1 X) := by simp [tr_tr]
      _ = X := by rw [h', h]
  inv_mem' := by
    intro p h
    change tr ((p : H) : A) 1 X = X at h
    change tr (((p⁻¹ : leftProj H X) : H) : A) 1 X = X
    calc _ = tr (((p⁻¹ : leftProj H X) : H) : A) 1 (tr ((p : H) : A) 1 X) := by rw [h]
      _ = X := by simp [tr_tr, tr_one]

instance leftStab_normal : (leftStab H X).Normal := by
  refine ⟨fun a ha g => ?_⟩
  change tr ((a : H) : A) 1 X = X at ha
  obtain ⟨q, hq⟩ := g.2
  change tr (((g : H) : A) * ((a : H) : A) * ((g : H) : A)⁻¹) 1 X = X
  have e : tr (((g : H) : A)⁻¹) 1 X = tr 1 (q : A)⁻¹ X := by
    calc tr (((g : H) : A)⁻¹) 1 X
        = tr (((g : H) : A)⁻¹) (q : A)⁻¹ (tr 1 (q : A) X) := by simp [tr_tr]
      _ = _ := by rw [← hq]; simp [tr_tr]
  calc tr (((g : H) : A) * ((a : H) : A) * ((g : H) : A)⁻¹) 1 X
      = tr ((g : H) : A) 1 (tr ((a : H) : A) 1 (tr (((g : H) : A)⁻¹) 1 X)) := by
        simp [tr_tr, mul_assoc]
    _ = tr ((g : H) : A) (q : A)⁻¹ (tr ((a : H) : A) 1 X) := by rw [e]; simp [tr_tr]
    _ = tr 1 (q : A)⁻¹ (tr ((g : H) : A) 1 X) := by rw [ha]; simp [tr_tr]
    _ = X := by rw [hq]; simp [tr_tr, tr_one]

/-- Two subgroups of the same index in a finite group have a common system of left coset
representatives. -/
theorem exists_common_transversal {G : Type u} [Group G] [Finite G] (P Q : Subgroup G) (m : ℕ)
    (hP : P.index = m) (hQ : Q.index = m) :
    ∃ h : Fin m → G, Function.Bijective (fun i => (h i : G ⧸ P)) ∧
      Function.Bijective (fun i => (h i : G ⧸ Q)) := by
  classical
  have := Fintype.ofFinite (G ⧸ P)
  have := Fintype.ofFinite (G ⧸ Q)
  have hcP : Fintype.card (G ⧸ P) = m := by rw [← Nat.card_eq_fintype_card, ← hP]; rfl
  have hcQ : Fintype.card (G ⧸ Q) = m := by rw [← Nat.card_eq_fintype_card, ← hQ]; rfl
  have hPQ : Nat.card P = Nat.card Q := by
    have h1 := P.index_mul_card
    have h2 := Q.index_mul_card
    rw [hP] at h1
    rw [hQ] at h2
    have hm : 0 < m := by rw [← hP]; exact Nat.pos_of_ne_zero P.index_ne_zero_of_finite
    exact Nat.eq_of_mul_eq_mul_left hm (h1.trans h2.symm)
  let t : G ⧸ P → Finset (G ⧸ Q) := fun c =>
    Finset.univ.filter fun d => ∃ g : G, (g : G ⧸ P) = c ∧ (g : G ⧸ Q) = d
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (by
    intro s
    have hsub : (QuotientGroup.mk (s := P)) ⁻¹' (s : Set (G ⧸ P)) ⊆
        (QuotientGroup.mk (s := Q)) ⁻¹' (s.biUnion t : Set (G ⧸ Q)) := by
      intro g hg
      rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨_, hg, by simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨g, rfl, rfl⟩⟩
    have h := Nat.card_mono (Set.toFinite _) hsub
    rw [QuotientGroup.card_preimage_mk, QuotientGroup.card_preimage_mk, hPQ] at h
    have h' := Nat.le_of_mul_le_mul_left h Nat.card_pos
    rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Set.ncard_coe_finset] at h')
  have hfb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcP.trans hcQ.symm⟩
  have hrep : ∀ c, ∃ g : G, (g : G ⧸ P) = c ∧ (g : G ⧸ Q) = f c := fun c => by
    have := hft c
    simpa only [t, Finset.mem_filter, Finset.mem_univ, true_and] using this
  choose g hg hg' using hrep
  let e : Fin m ≃ G ⧸ P := (Fintype.equivFinOfCardEq hcP).symm
  refine ⟨g ∘ e, ?_, ?_⟩
  · have : (fun i => ((g ∘ e) i : G ⧸ P)) = e := funext fun i => hg _
    rw [this]
    exact e.bijective
  · have : (fun i => ((g ∘ e) i : G ⧸ Q)) = f ∘ e := funext fun i => hg' _
    rw [this]
    exact hfb.comp e.bijective

/-- The cells `a X b` with `a b ∈ H`. -/
def Cells : Type u := {C : Set A // ∃ a b : H, C = tr (a : A) (b : A) X}

/-- The set `h_i a X h_j⁻¹`; it depends only on the class of `a` modulo `P0`. -/
def cellOf {m : ℕ} (h : Fin m → H) (i j : Fin m) (a : leftProj H X ⧸ leftStab H X) : Set A :=
  Quotient.liftOn' a (fun p => tr (((h i : H) : A) * ((p : H) : A)) (((h j : H) : A)⁻¹) X) (by
    intro p p' hpp
    have h1 := QuotientGroup.leftRel_apply.1 hpp
    change tr (((p⁻¹ * p' : leftProj H X) : H) : A) 1 X = X at h1
    have h2 : tr ((p' : H) : A) 1 X = tr ((p : H) : A) 1 X := by
      have h3 := congrArg (tr ((p : H) : A) 1) h1
      simpa [tr_tr] using h3
    calc _ = tr ((h i : H) : A) (((h j : H) : A)⁻¹) (tr ((p : H) : A) 1 X) := by simp [tr_tr]
      _ = tr ((h i : H) : A) (((h j : H) : A)⁻¹) (tr ((p' : H) : A) 1 X) := by rw [h2]
      _ = _ := by simp [tr_tr])

theorem cellOf_mk {m : ℕ} (h : Fin m → H) (i j : Fin m) (p : leftProj H X) :
    cellOf H X h i j p = tr (((h i : H) : A) * ((p : H) : A)) (((h j : H) : A)⁻¹) X := rfl

theorem cellOf_mem {m : ℕ} (h : Fin m → H) (i j : Fin m) (a : leftProj H X ⧸ leftStab H X) :
    ∃ b c : H, cellOf H X h i j a = tr (b : A) (c : A) X := by
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨h i * (p : H), (h j)⁻¹, rfl⟩

/-- **The bijection.** With common coset representatives `h`, every cell `a X b` is `h_i c X h_j⁻¹` for
exactly one triple `(i, j, c)` with `c` in `P ⧸ P0`. -/
theorem cellOf_bijective {m : ℕ} (h : Fin m → H)
    (hP : Function.Bijective (fun i => (h i : H ⧸ leftProj H X)))
    (hQ : Function.Bijective (fun i => (h i : H ⧸ rightProj H X))) :
    Function.Bijective (fun t : Fin m × Fin m × (leftProj H X ⧸ leftStab H X) =>
      (⟨cellOf H X h t.1 t.2.1 t.2.2, cellOf_mem H X h _ _ _⟩ : Cells H X)) := by
  constructor
  · rintro ⟨i, j, a⟩ ⟨k, l, b⟩ e
    have e : cellOf H X h i j a = cellOf H X h k l b := congrArg Subtype.val e
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨p', rfl⟩ := QuotientGroup.mk_surjective b
    rw [cellOf_mk, cellOf_mk] at e
    let w : H := (p' : H)⁻¹ * (h k)⁻¹ * h i * (p : H)
    let q : H := (h l)⁻¹ * h j
    have e' : tr (w : A) 1 X = tr 1 (q : A) X := by
      have := congrArg (tr (((p' : H) : A)⁻¹ * ((h k : H) : A)⁻¹) ((h j : H) : A)) e
      simp only [tr_tr, inv_mul_cancel] at this
      simpa [w, q, tr_tr, mul_assoc] using this
    have hjl : j = l := by
      apply hQ.injective
      refine (QuotientGroup.eq.2 ?_).symm
      exact (show q ∈ rightProj H X from ⟨w, e'⟩)
    subst hjl
    have hw : tr (w : A) 1 X = X := by
      rw [e', show q = 1 from inv_mul_cancel _]
      exact tr_one X
    have hwP : w ∈ leftProj H X := ⟨1, by rw [hw]; exact (tr_one X).symm⟩
    have hik : i = k := by
      apply hP.injective
      refine (QuotientGroup.eq.2 ?_).symm
      have : (h k)⁻¹ * h i = (p' : H) * w * (p : H)⁻¹ := by simp [w, mul_assoc]
      rw [this]
      exact mul_mem (mul_mem p'.2 hwP) (inv_mem p.2)
    subst hik
    have : (QuotientGroup.mk p' : leftProj H X ⧸ leftStab H X) = QuotientGroup.mk p := by
      refine QuotientGroup.eq.2 ?_
      change tr (((p'⁻¹ * p : leftProj H X) : H) : A) 1 X = X
      have : ((p'⁻¹ * p : leftProj H X) : H) = w := by simp [w]
      rw [this, hw]
    rw [this]
  · rintro ⟨C, a, b, rfl⟩
    obtain ⟨i, hi⟩ := hP.surjective (a : H ⧸ leftProj H X)
    obtain ⟨j, hj⟩ := hQ.surjective ((b⁻¹ : H) : H ⧸ rightProj H X)
    have hp : (h i)⁻¹ * a ∈ leftProj H X := QuotientGroup.eq.1 hi
    have hq : (h j)⁻¹ * b⁻¹ ∈ rightProj H X := QuotientGroup.eq.1 hj
    obtain ⟨p1, hp1⟩ := hq
    have hp1P : p1 ∈ leftProj H X := ⟨_, hp1⟩
    let c : leftProj H X := ⟨(h i)⁻¹ * a, hp⟩ * ⟨p1, hp1P⟩⁻¹
    refine ⟨(i, j, (c : leftProj H X ⧸ leftStab H X)), Subtype.ext ?_⟩
    change cellOf H X h i j c = tr (a : A) (b : A) X
    have key : tr ((p1 : A)⁻¹) 1 X = tr 1 (b * h j : A) X := by
      have h2 : (((h j)⁻¹ * b⁻¹ : H) : A)⁻¹ = (b : A) * (h j : A) := by simp
      calc tr ((p1 : A)⁻¹) 1 X
          = tr ((p1 : A)⁻¹) ((b : A) * (h j : A)) (tr 1 (((h j)⁻¹ * b⁻¹ : H) : A) X) := by
            rw [tr_tr, ← h2]; simp
        _ = _ := by rw [← hp1]; simp [tr_tr]
    rw [cellOf_mk]
    have hc : (((c : leftProj H X) : H) : A) = (h i : A)⁻¹ * a * (p1 : A)⁻¹ := by simp [c]
    rw [hc]
    calc _ = tr (a : A) ((h j : A)⁻¹) (tr ((p1 : A)⁻¹) 1 X) := by
          simp [tr_tr, mul_assoc]
      _ = _ := by rw [key]; simp [tr_tr]

/-- **The product rule.** If `x`, `y` and `x * y` lie in `X`, the cells labelled `(i, j, a)` and
`(j, k, b)` contain `u` and `v` whose product lies in the cell labelled `(i, k, a * b)`. -/
theorem cellOf_product {m : ℕ} (h : Fin m → H) {x y : A} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x * y ∈ X) (i j k : Fin m) (a b : leftProj H X ⧸ leftStab H X) :
    ∃ u ∈ cellOf H X h i j a, ∃ v ∈ cellOf H X h j k b, u * v ∈ cellOf H X h i k (a * b) := by
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨p', rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨q, hq⟩ := p'.2
  have hyq : y * (q : A) ∈ tr ((p' : H) : A) 1 X := by
    rw [hq]
    exact ⟨y, hy, by simp⟩
  obtain ⟨z, hz, ez⟩ := hyq
  have ez : ((p' : H) : A) * z = y * q := by simpa using ez
  have hxyq : x * y * (q : A) ∈ tr ((p' : H) : A) 1 X := by
    rw [hq]
    exact ⟨x * y, hxy, by simp⟩
  obtain ⟨z', hz', ez'⟩ := hxyq
  have ez' : ((p' : H) : A) * z' = x * y * q := by simpa using ez'
  refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, hz, rfl⟩, ?_⟩
  rw [← QuotientGroup.mk_mul, cellOf_mk]
  refine ⟨z', hz', ?_⟩
  have e : ((p' : H) : A) * z' = x * ((p' : H) * z) := by rw [ez, ez', mul_assoc]
  simp only [Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc ((p' : H) : A) z', e]
  simp only [mul_assoc]

/-- When `H` normalizes `T`, the set `a (T x T) b` with `a b ∈ H` is the `T`-double coset of
`a * x * b`, so `Cells H (cell T T x)` are `T`-double cosets. -/
theorem tr_cell (T : Subgroup A) (hN : H ≤ Subgroup.normalizer (T : Set A)) (x : A) (a b : H) :
    tr (a : A) (b : A) (cell T T x) = cell T T (a * x * b) := by
  have na := Subgroup.mem_normalizer_iff.1 (hN a.2)
  have nb := Subgroup.mem_normalizer_iff.1 (hN b.2)
  ext w
  constructor
  · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    refine ⟨a * s * (a : A)⁻¹, (na s).1 hs, (b : A)⁻¹ * t * b, ?_, by simp [mul_assoc]⟩
    refine (nb _).2 ?_
    simpa [mul_assoc] using ht
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨(a : A)⁻¹ * s * a * x * (b * t * (b : A)⁻¹), ⟨_, ?_, _, (nb t).1 ht, rfl⟩,
      by simp [mul_assoc]⟩
    refine (na _).2 ?_
    simpa [mul_assoc] using hs

/-- For `T ≤ H` the translates `a (T x T) b`, `a b ∈ H`, cover exactly `H x H`. -/
theorem iUnion_tr_cell (T : Subgroup A) (hT : T ≤ H) (x : A) :
    (⋃ a : H, ⋃ b : H, tr (a : A) (b : A) (cell T T x)) = cell H H x := by
  ext w
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨a, b, _, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨a * s, mul_mem a.2 (hT hs), t * b, mul_mem (hT ht) b.2, by simp [mul_assoc]⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, x, ⟨1, one_mem _, 1, one_mem _, by simp⟩, rfl⟩

/-- **One idempotent cell supplies a group table.** `H` finite, normalizing `T`; `x`, `y`, `x * y` in
`X = T x T`; the two projections `P`, `Q` of the stabilizer of `X` of index `m` in `H`. There are
`h : Fin m → H` such that `(i, j, a) ↦ h_i a X h_j⁻¹` is a bijection from `Fin m × Fin m × P ⧸ P0` onto
the `T`-double cosets `a X b`, `a b ∈ H`, and composable pairs have a product in the composed cell. -/
theorem group_table [Finite H] (T : Subgroup A) (x y : A) (m : ℕ) (hy : y ∈ cell T T x)
    (hxy : x * y ∈ cell T T x) (hP : (leftProj H (cell T T x)).index = m)
    (hQ : (rightProj H (cell T T x)).index = m) :
    ∃ h : Fin m → H,
      Function.Bijective (fun t : Fin m × Fin m ×
          (leftProj H (cell T T x) ⧸ leftStab H (cell T T x)) =>
        (⟨cellOf H _ h t.1 t.2.1 t.2.2, cellOf_mem H _ h _ _ _⟩ : Cells H (cell T T x))) ∧
      ∀ (i j k : Fin m) (a b : leftProj H (cell T T x) ⧸ leftStab H (cell T T x)),
        ∃ u ∈ cellOf H _ h i j a, ∃ v ∈ cellOf H _ h j k b,
          u * v ∈ cellOf H _ h i k (a * b) := by
  obtain ⟨h, h1, h2⟩ := exists_common_transversal _ _ m hP hQ
  have hx : x ∈ cell T T x := ⟨1, one_mem _, 1, one_mem _, by simp⟩
  exact ⟨h, cellOf_bijective H _ h h1 h2,
    fun i j k a b => cellOf_product H _ h hx hy hxy i j k a b⟩

end Orbit

end HPA

end
