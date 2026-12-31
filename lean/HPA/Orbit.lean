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
is `Orbit.group_table_graded`. -/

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

/-! ## The two grades -/

/-- `H` together with its translate by `t`, for `t` normalizing `H` with `t * t ∈ H`. -/
def outerGroup (t : A) (htH : t ∈ Subgroup.normalizer (H : Set A)) (ht2 : t * t ∈ H) :
    Subgroup A where
  carrier := {a | a ∈ H ∨ t⁻¹ * a ∈ H}
  one_mem' := Or.inl H.one_mem
  mul_mem' := by
    have n := Subgroup.mem_normalizer_iff.1 htH
    have conj : ∀ a ∈ H, t⁻¹ * a * t ∈ H := fun a ha => by
      refine (n _).2 ?_
      simpa [mul_assoc] using ha
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (mul_mem ha hb)
    · refine Or.inr ?_
      have : t⁻¹ * (a * b) = t⁻¹ * a * t * (t⁻¹ * b) := by group
      rw [this]
      exact mul_mem (conj a ha) hb
    · refine Or.inr ?_
      rw [← mul_assoc]
      exact mul_mem ha hb
    · refine Or.inl ?_
      have : a * b = (t * t) * (t⁻¹ * (t⁻¹ * a) * t) * (t⁻¹ * b) := by group
      rw [this]
      exact mul_mem (mul_mem ht2 (conj _ ha)) hb
  inv_mem' := by
    have n := Subgroup.mem_normalizer_iff.1 htH
    rintro a (ha | ha)
    · exact Or.inl (inv_mem ha)
    · refine Or.inr ?_
      have h1 : t * (t⁻¹ * a)⁻¹ * t⁻¹ ∈ H := (n _).1 (inv_mem ha)
      have : t⁻¹ * a⁻¹ = (t * t)⁻¹ * (t * (t⁻¹ * a)⁻¹ * t⁻¹) := by group
      rw [this]
      exact mul_mem (inv_mem ht2) h1

/-- **One cell, both grades** (`all:one`, the graded part). Let `T` be normal in `H`, let `t` normalize `T`
and `H` with `t * t ∈ H`, let `deg` be a binary grading with `H` and `x` of grade zero and `t` of grade
one, and let `t x t⁻¹ ∈ H x H`. Put `X = T x T` and `H' = H ∪ t H`, and suppose the two projections of the
stabilizer of `X` in `H` have index `m`. Then the `T`-double cosets `a X b` with `a b ∈ H'` are labelled
without repetition by two of `m` objects and an element of `B' = P' ⧸ P0'`; composable labels have a
product in the composed cell; the grade of a cell is a surjective homomorphism `gr` of `B'`; and its
kernel has the order of the inner label group `P ⧸ P0`. So there are `|P ⧸ P0|` labels for each grade and
pair of objects. -/
theorem group_table_graded [Finite H] (T : Subgroup A) (hT : T ≤ H)
    (hN : H ≤ Subgroup.normalizer (T : Set A)) (t : A) (htT : t ∈ Subgroup.normalizer (T : Set A))
    (htH : t ∈ Subgroup.normalizer (H : Set A)) (ht2 : t * t ∈ H)
    (deg : A →* Multiplicative (ZMod 2)) (degH : ∀ h ∈ H, deg h = 1) (degt : deg t ≠ 1)
    (x y : A) (degx : deg x = 1) (htx : t * x * t⁻¹ ∈ cell H H x) (m : ℕ) (hy : y ∈ cell T T x)
    (hxy : x * y ∈ cell T T x) (hP : (leftProj H (cell T T x)).index = m)
    (hQ : (rightProj H (cell T T x)).index = m) :
    let H' := outerGroup H t htH ht2
    let X := cell T T x
    ∃ (h : Fin m → H') (gr : (leftProj H' X ⧸ leftStab H' X) →* Multiplicative (ZMod 2)),
      (∀ i, (h i : A) ∈ H) ∧
      Function.Bijective (fun s : Fin m × Fin m × (leftProj H' X ⧸ leftStab H' X) =>
        (⟨cellOf H' X h s.1 s.2.1 s.2.2, cellOf_mem H' X h _ _ _⟩ : Cells H' X)) ∧
      (∀ (i j k : Fin m) (a b : leftProj H' X ⧸ leftStab H' X),
        ∃ u ∈ cellOf H' X h i j a, ∃ v ∈ cellOf H' X h j k b, u * v ∈ cellOf H' X h i k (a * b)) ∧
      (∀ i j a, ∀ z ∈ cellOf H' X h i j a, deg z = gr a) ∧
      Function.Surjective gr ∧
      Nat.card gr.ker = Nat.card (leftProj H X ⧸ leftStab H X) := by
  intro H' X
  have hH' : H ≤ H' := fun a ha => Or.inl ha
  have tH' : t ∈ H' := Or.inr (by simp)
  have inner : ∀ a ∈ H', deg a = 1 → a ∈ H := by
    rintro a (ha | ha) d
    · exact ha
    · have := degH _ ha
      rw [map_mul, map_inv, d, mul_one, inv_eq_one] at this
      exact absurd this degt
  have hN' : H' ≤ Subgroup.normalizer (T : Set A) := by
    rintro a (ha | ha)
    · exact hN ha
    · have := mul_mem htT (hN ha)
      rwa [mul_inv_cancel_left] at this
  have xX : x ∈ X := ⟨1, one_mem _, 1, one_mem _, by simp⟩
  have degX : ∀ z ∈ X, deg z = 1 := by
    rintro z ⟨s, hs, s', hs', rfl⟩
    rw [map_mul, map_mul, degH s (hT hs), degH s' (hT hs'), degx, one_mul, one_mul]
  have degtr : ∀ a b : A, ∀ z ∈ tr a b X, deg z = deg a * deg b := by
    rintro a b _ ⟨z, hz, rfl⟩
    change deg (a * z * b) = _
    rw [map_mul, map_mul, degX z hz, mul_one]
  -- a stabilizing pair has equal grades
  have pair : ∀ p q : A, tr p 1 X = tr 1 q X → deg p = deg q := by
    intro p q e
    have : p * x * 1 ∈ tr 1 q X := e ▸ ⟨x, xX, rfl⟩
    have := degtr _ _ _ this
    simpa [degx] using this
  have stab1 : ∀ a : A, tr a 1 X = X → deg a = 1 := by
    intro a e
    have : a * x * 1 ∈ X := by
      have h : a * x * 1 ∈ tr a 1 X := ⟨x, xX, rfl⟩
      rwa [e] at h
    have := degX _ this
    simpa [degx] using this
  -- the outer elements of the two projections
  obtain ⟨h0, mh0, k0, mk0, e0⟩ := htx
  have key : tr t t⁻¹ X = tr h0 k0 X := by
    have a := tr_cell H' T hN' x ⟨t, tH'⟩ ⟨t⁻¹, inv_mem tH'⟩
    have b := tr_cell H' T hN' x ⟨h0, hH' mh0⟩ ⟨k0, hH' mk0⟩
    change tr t t⁻¹ X = cell T T (t * x * t⁻¹) at a
    change tr h0 k0 X = cell T T (h0 * x * k0) at b
    rw [a, b, e0]
  have outerEq : tr (h0⁻¹ * t) 1 X = tr 1 (k0 * t) X := by
    have := congrArg (tr h0⁻¹ t) key
    simpa only [tr_tr, inv_mul_cancel, mul_one] using this
  have p'mem : h0⁻¹ * t ∈ H' := mul_mem (inv_mem (hH' mh0)) tH'
  have q'mem : k0 * t ∈ H' := mul_mem (hH' mk0) tH'
  let p' : H' := ⟨_, p'mem⟩
  let q' : H' := ⟨_, q'mem⟩
  have p'P : p' ∈ leftProj H' X := ⟨q', outerEq⟩
  have q'Q : q' ∈ rightProj H' X := ⟨p', outerEq⟩
  have degp' : deg (h0⁻¹ * t) = deg t := by
    rw [map_mul, map_inv, degH h0 mh0, inv_one, one_mul]
  have degq' : deg (k0 * t) = deg t := by
    rw [map_mul, degH k0 mk0, one_mul]
  -- the grade of an element of `H'`
  have two : ∀ u v : Multiplicative (ZMod 2), u ≠ 1 → v ≠ 1 → u * v⁻¹ = 1 := by decide
  -- the projections inside `H`
  have inP : ∀ a : H, (⟨a, hH' a.2⟩ : H') ∈ leftProj H' X ↔ a ∈ leftProj H X := by
    intro a
    constructor
    · rintro ⟨q, e⟩
      have d : deg (q : A) = 1 := by rw [← pair _ _ e, degH _ a.2]
      exact ⟨⟨q, inner _ q.2 d⟩, e⟩
    · rintro ⟨q, e⟩
      exact ⟨⟨q, hH' q.2⟩, e⟩
  have inQ : ∀ a : H, (⟨a, hH' a.2⟩ : H') ∈ rightProj H' X ↔ a ∈ rightProj H X := by
    intro a
    constructor
    · rintro ⟨q, e⟩
      have d : deg (q : A) = 1 := by rw [pair _ _ e, degH _ a.2]
      exact ⟨⟨q, inner _ q.2 d⟩, e⟩
    · rintro ⟨q, e⟩
      exact ⟨⟨q, hH' q.2⟩, e⟩
  -- a common transversal in `H` is one in `H'`
  obtain ⟨h, h1, h2⟩ := exists_common_transversal _ _ m hP hQ
  let h' : Fin m → H' := fun i => ⟨h i, hH' (h i).2⟩
  have trans : ∀ (R : Subgroup H') (S : Subgroup H),
      (∀ a : H, (⟨a, hH' a.2⟩ : H') ∈ R ↔ a ∈ S) → (∃ r ∈ R, deg (r : A) = deg t) →
      Function.Bijective (fun i => (h i : H ⧸ S)) → Function.Bijective (fun i => (h' i : H' ⧸ R)) := by
    rintro R S hRS ⟨r, rR, dr⟩ hb
    constructor
    · intro i j e
      refine hb.1 (QuotientGroup.eq.2 ?_)
      refine (hRS _).1 ?_
      exact QuotientGroup.eq.1 e
    · intro c
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
      obtain ⟨b, hb', db⟩ : ∃ b : H, (⟨b, hH' b.2⟩ : H')⁻¹ * a ∈ R ∧ True := by
        by_cases d : deg (a : A) = 1
        · refine ⟨⟨a, inner _ a.2 d⟩, ?_, trivial⟩
          have : (⟨(a : A), hH' (inner _ a.2 d)⟩ : H')⁻¹ * a = 1 := inv_mul_cancel a
          rw [this]
          exact one_mem _
        · have m1 : (a : A) * (r : A)⁻¹ ∈ H := by
            refine inner _ (mul_mem a.2 (inv_mem r.2)) ?_
            rw [map_mul, map_inv, dr]
            exact two _ _ d degt
          refine ⟨⟨_, m1⟩, ?_, trivial⟩
          have : (⟨(a : A) * (r : A)⁻¹, hH' m1⟩ : H')⁻¹ * a = r := by
            refine Subtype.ext ?_
            change ((a : A) * (r : A)⁻¹)⁻¹ * a = r
            group
          rw [this]
          exact rR
      obtain ⟨i, hi⟩ := hb.2 (b : H ⧸ S)
      refine ⟨i, ?_⟩
      have h3 : (h' i : H' ⧸ R) = ((⟨b, hH' b.2⟩ : H') : H' ⧸ R) := by
        refine QuotientGroup.eq.2 ?_
        exact (hRS ((h i)⁻¹ * b)).2 (QuotientGroup.eq.1 hi)
      exact h3.trans (QuotientGroup.eq.2 hb')
  have h1' := trans _ _ inP ⟨p', p'P, degp'⟩ h1
  have h2' := trans _ _ inQ ⟨q', q'Q, degq'⟩ h2
  -- the grade on the labels
  let dg : leftProj H' X →* Multiplicative (ZMod 2) :=
    deg.comp (H'.subtype.comp (leftProj H' X).subtype)
  have dgker : leftStab H' X ≤ dg.ker := fun a ha => stab1 _ ha
  let gr := QuotientGroup.lift (leftStab H' X) dg dgker
  have hy' : y ∈ X := hy
  refine ⟨h', gr, fun i => (h i).2, cellOf_bijective H' X h' h1' h2',
    fun i j k a b => cellOf_product H' X h' xX hy' hxy i j k a b, ?_, ?_, ?_⟩
  · intro i j a z hz
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
    rw [cellOf_mk] at hz
    change deg z = deg ((p : H') : A)
    rw [degtr _ _ _ hz, map_mul, map_inv, degH _ (show ((h' i : H') : A) ∈ H from (h i).2),
      degH _ (show ((h' j : H') : A) ∈ H from (h j).2), one_mul, inv_one, mul_one]
  · intro v
    by_cases hv : v = 1
    · exact ⟨1, by rw [map_one, hv]⟩
    · refine ⟨QuotientGroup.mk ⟨p', p'P⟩, ?_⟩
      change deg (h0⁻¹ * t) = v
      rw [degp']
      have : ∀ u w : Multiplicative (ZMod 2), u ≠ 1 → w ≠ 1 → u = w := by decide
      exact this _ _ degt hv
  · have inStab : ∀ p : leftProj H X, (⟨((p : H) : A), hH' (p : H).2⟩ : H') ∈ leftProj H' X :=
      fun p => (inP _).2 p.2
    let inc : leftProj H X →* leftProj H' X :=
      { toFun := fun p => ⟨⟨((p : H) : A), hH' (p : H).2⟩, inStab p⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let f : (leftProj H X ⧸ leftStab H X) →* (leftProj H' X ⧸ leftStab H' X) :=
      QuotientGroup.map _ _ inc fun p hp => hp
    have finj : Function.Injective f := by
      intro a b e
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective b
      have e' : ((inc p : leftProj H' X) : leftProj H' X ⧸ leftStab H' X) = (inc q : leftProj H' X) := e
      have m : (inc p)⁻¹ * inc q ∈ leftStab H' X := QuotientGroup.eq.1 e'
      have m' : p⁻¹ * q ∈ leftStab H X := m
      exact QuotientGroup.eq.2 m'
    have frange : f.range = gr.ker := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨a, rfl⟩
        obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
        exact degH _ (p : H).2
      · intro c hc
        obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective c
        have d : deg (((p : H') : A)) = 1 := hc
        have mH := inner _ (p : H').2 d
        have pP : (⟨_, mH⟩ : H) ∈ leftProj H X := (inP ⟨_, mH⟩).1 p.2
        exact ⟨QuotientGroup.mk ⟨_, pP⟩, rfl⟩
    rw [← frange]
    exact (Nat.card_congr (MonoidHom.ofInjective finj).toEquiv).symm

end Orbit

end HPA

end
