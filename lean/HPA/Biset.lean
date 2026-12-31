-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.CentralQuotient
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.ZMod.Basic

/-! # Matching after dividing the vertex groups (`all:biset`)

Three vertices have shift groups `H₁ H₂ H₃` and subgroups `L₁ L₂ L₃`; a seed `x * y = z` is fixed. The
`L`-cells in `H_i g H_j` are the diagonal orbits of the seed stabilizer `P` on two coset spaces. If on
every edge the point stabilizers at each end are constant of a common order `q` and meet trivially, and
`P ⧸ J J'` (or its product with a cyclic group) on one edge has a complete mapping (`biset`: the edge `23`;
`biset_any_edge`: any edge), then there is a
list of product triples that meets every `L`-cell of each of the three `H`-orbits exactly once. -/

@[expose] public section

universe u

namespace HPA

open HPT MulAction

namespace Biset

/-! ## Two facts on bipartite graphs -/

/-- Two partitions of a finite set into classes of one common size `q > 0` have a common transversal. -/
theorem exists_common_section.{v, w} {Ω : Type w} {α β : Type v} [Finite Ω] [Finite α] [Finite β] (f : Ω → α)
    (g : Ω → β) (q : ℕ) (hq : 0 < q) (hf : ∀ a, Nat.card {x // f x = a} = q)
    (hg : ∀ b, Nat.card {x // g x = b} = q) :
    ∃ σ : α → Ω, (∀ a, f (σ a) = a) ∧ Function.Bijective (g ∘ σ) := by
  classical
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have card_union : ∀ {γ : Type _} (h : Ω → γ), (∀ c, Nat.card {x // h x = c} = q) →
      ∀ s : Finset γ, (Finset.univ.filter fun x => h x ∈ s).card = s.card * q := by
    intro γ h hh s
    rw [Finset.card_eq_sum_card_fiberwise (f := h) (t := s) (fun x hx => by simpa using hx),
      Finset.sum_const_nat]
    intro c hc
    rw [← hh c, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    exact ⟨fun e => e.2, fun e => ⟨e ▸ hc, e⟩⟩
  have hcard : Fintype.card α = Fintype.card β := by
    have h1 := card_union f hf Finset.univ
    have h2 := card_union g hg Finset.univ
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at h1 h2
    exact Nat.eq_of_mul_eq_mul_right hq (h1.symm.trans h2)
  let t : α → Finset β := fun a => (Finset.univ.filter fun x => f x = a).image g
  obtain ⟨φ, hφ, hφt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (by
    intro s
    have hsub : (Finset.univ.filter fun x => f x ∈ s) ⊆
        Finset.univ.filter fun x => g x ∈ s.biUnion t := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact Finset.mem_biUnion.2 ⟨f x, hx, Finset.mem_image.2 ⟨x, by simp, rfl⟩⟩
    have h := Finset.card_le_card hsub
    rw [card_union f hf, card_union g hg] at h
    exact Nat.le_of_mul_le_mul_right h hq)
  have hb : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ, hcard⟩
  have hx : ∀ a, ∃ x, f x = a ∧ g x = φ a := fun a => by
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (hφt a)
    exact ⟨x, (Finset.mem_filter.1 hx).2, e⟩
  choose σ h1 h2 using hx
  refine ⟨σ, h1, ?_⟩
  rw [show g ∘ σ = φ from funext h2]
  exact hb

/-- A regular bipartite multigraph of degree `m`, with edge set `K`, splits into `m` perfect matchings. -/
theorem exists_edge_colouring.{v} {α β : Type v} [Finite α] [Finite β] (m : ℕ) :
    ∀ (K : Type u) [Finite K] (f : K → α) (g : K → β), (∀ a, Nat.card {k // f k = a} = m) →
      (∀ b, Nat.card {k // g k = b} = m) →
      ∃ c : K → Fin m, Function.Bijective (fun k => (f k, c k)) ∧
        Function.Bijective (fun k => (g k, c k)) := by
  induction m with
  | zero =>
    intro K _ f g hf hg
    have : IsEmpty K := ⟨fun k => by
      have : Nonempty {k' // f k' = f k} := ⟨⟨k, rfl⟩⟩
      have h := Nat.card_pos (α := {k' // f k' = f k})
      rw [hf] at h
      omega⟩
    exact ⟨isEmptyElim, ⟨fun a => isEmptyElim a, fun p => p.2.elim0⟩,
      ⟨fun a => isEmptyElim a, fun p => p.2.elim0⟩⟩
  | succ m ih =>
    intro K _ f g hf hg
    classical
    obtain ⟨σ, hσ, hb⟩ := exists_common_section f g (m + 1) (Nat.succ_pos m) hf hg
    let K' := {k : K // k ∉ Set.range σ}
    have drop : ∀ {γ : Type _} (h : K → γ) (τ : γ → K), (∀ c, h (τ c) = c) →
        Set.range τ = Set.range σ → (∀ c, Nat.card {k // h k = c} = m + 1) →
        ∀ c, Nat.card {k : K' // h k.1 = c} = m := by
      intro γ h τ hτ hr hh c
      have e : {k : K' // h k.1 = c} ≃ {k : {k // h k = c} // k ≠ ⟨τ c, hτ c⟩} :=
        { toFun := fun k => ⟨⟨k.1.1, k.2⟩, fun he => k.1.2 (by
            have h1 : k.1.1 = τ c := congrArg Subtype.val he
            rw [h1, ← hr]
            exact ⟨c, rfl⟩)⟩
          invFun := fun k => ⟨⟨k.1.1, fun hk => by
            rw [← hr] at hk
            obtain ⟨c', hc'⟩ := hk
            refine k.2 (Subtype.ext ?_)
            have : c' = c := by
              rw [← hτ c', hc']
              exact k.1.2
            change k.1.1 = τ c
            rw [← hc', this]⟩, k.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e]
      have := Fintype.ofFinite {k // h k = c}
      have h1 := hh c
      rw [Nat.card_eq_fintype_card] at h1 ⊢
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, h1, Nat.add_sub_cancel]
    -- the matching, seen from the other side
    let e : α ≃ β := Equiv.ofBijective _ hb
    let τ : β → K := σ ∘ e.symm
    have hτ : ∀ b, g (τ b) = b := fun b => e.apply_symm_apply b
    have hr : Set.range τ = Set.range σ := e.symm.surjective.range_comp σ
    obtain ⟨c, hc1, hc2⟩ := ih K' (fun k => f k.1) (fun k => g k.1) (drop f σ hσ rfl hf)
      (drop g τ hτ hr hg)
    let col : K → Fin (m + 1) := fun k => if h : k ∈ Set.range σ then Fin.last m else
      (c ⟨k, h⟩).castSucc
    have main : ∀ {γ : Type _} (h : K → γ) (τ : γ → K), (∀ c, h (τ c) = c) →
        Set.range τ = Set.range σ → Function.Bijective (fun k : K' => (h k.1, c k)) →
        Function.Bijective (fun k => (h k, col k)) := by
      intro γ h τ hτ hr hc
      constructor
      · intro k k' hk
        obtain ⟨h1, h2⟩ := Prod.mk.inj hk
        by_cases a : k ∈ Set.range σ <;> by_cases a' : k' ∈ Set.range σ
        · rw [← hr] at a a'
          obtain ⟨u, rfl⟩ := a
          obtain ⟨u', rfl⟩ := a'
          rw [hτ, hτ] at h1
          rw [h1]
        · simp only [col, dite_eq_left a, dite_eq_right a'] at h2
          exact absurd h2.symm (Fin.castSucc_lt_last _).ne
        · simp only [col, dite_eq_right a, dite_eq_left a'] at h2
          exact absurd h2 (Fin.castSucc_lt_last _).ne
        · simp only [col, dite_eq_right a, dite_eq_right a'] at h2
          have := hc.1 (a₁ := ⟨k, a⟩) (a₂ := ⟨k', a'⟩) (Prod.ext h1 (Fin.castSucc_injective _ h2))
          exact congrArg Subtype.val this
      · rintro ⟨u, i⟩
        induction i using Fin.lastCases with
        | last =>
          have a : τ u ∈ Set.range σ := hr ▸ ⟨u, rfl⟩
          exact ⟨τ u, Prod.ext (hτ u) (dite_eq_left a)⟩
        | cast i =>
          obtain ⟨k, hk⟩ := hc.2 (u, i)
          obtain ⟨h1, h2⟩ := Prod.mk.inj hk
          refine ⟨k.1, Prod.ext h1 ?_⟩
          simp only [col, dite_eq_right k.2]
          rw [show (⟨k.1, k.2⟩ : K') = k from rfl, h2]
    exact ⟨col, main f σ hσ rfl hc1, main g τ hτ hr hc2⟩

/-! ## One edge -/

/-- The elements of `P` fixing every point of `X`. -/
abbrev fixer (P X : Type*) [Group P] [MulAction P X] : Subgroup P := (toPermHom P X).ker

theorem mem_fixer {P X : Type*} [Group P] [MulAction P X] {g : P} :
    g ∈ fixer P X ↔ ∀ x : X, g • x = x := by
  rw [MonoidHom.mem_ker, Equiv.ext_iff]
  rfl

/-- The hypotheses on one edge: at each end the point stabilizers are constant (equal to the fixer), of
order `q`, and the two fixers meet trivially. -/
structure Edge (P X Y : Type*) [Group P] [MulAction P X] [MulAction P Y] (q : ℕ) : Prop where
  constX : ∀ (g : P) (x : X), g • x = x → g ∈ fixer P X
  constY : ∀ (g : P) (y : Y), g • y = y → g ∈ fixer P Y
  cardX : Nat.card (fixer P X) = q
  cardY : Nat.card (fixer P Y) = q
  disj : fixer P X ⊓ fixer P Y = ⊥

/-- The classes of `X` under a subgroup `K` of `P`. -/
abbrev Classes {P : Type*} [Group P] (K : Subgroup P) (X : Type*) [MulAction P X] : Type _ :=
  orbitRel.Quotient K X

/-- The cells of an edge: the diagonal orbits. -/
abbrev Cells (P X Y : Type*) [Group P] [MulAction P X] [MulAction P Y] : Type _ :=
  orbitRel.Quotient P (X × Y)

section

variable {P X Y : Type*} [Group P] [MulAction P X] [MulAction P Y] {q : ℕ}

theorem Edge.symm (h : Edge P X Y q) : Edge P Y X q :=
  ⟨h.constY, h.constX, h.cardY, h.cardX, by rw [inf_comm]; exact h.disj⟩

theorem cls_eq {K : Subgroup P} {x x' : X} :
    (Quotient.mk'' x : Classes K X) = Quotient.mk'' x' ↔ ∃ k ∈ K, k • x' = x := by
  rw [Quotient.eq'', orbitRel_apply, mem_orbit_iff]
  exact ⟨fun ⟨k, hk⟩ => ⟨k.1, k.2, hk⟩, fun ⟨k, hk, e⟩ => ⟨⟨k, hk⟩, e⟩⟩

theorem cell_eq {x x' : X} {y y' : Y} :
    (Quotient.mk'' (x, y) : Cells P X Y) = Quotient.mk'' (x', y') ↔
      ∃ g : P, g • x' = x ∧ g • y' = y := by
  rw [Quotient.eq'', orbitRel_apply, mem_orbit_iff]
  simp only [Prod.smul_mk, Prod.mk.injEq]

/-- A class under the fixer of the other end has `q` points. -/
theorem card_class (h : Edge P X Y q) (c : Classes (fixer P Y) X) :
    Nat.card {x : X // Quotient.mk'' x = c} = q := by
  induction c using Quotient.inductionOn' with
  | _ x₀ =>
  rw [← h.cardY]
  have inj : ∀ k k' : P, k ∈ fixer P Y → k' ∈ fixer P Y → k • x₀ = k' • x₀ → k = k' := by
    intro k k' hk hk' e
    have h1 : (k'⁻¹ * k) • x₀ = x₀ := by rw [mul_smul, e, inv_smul_smul]
    have h2 : k'⁻¹ * k ∈ fixer P X ⊓ fixer P Y :=
      Subgroup.mem_inf.2 ⟨h.constX _ _ h1, Subgroup.mul_mem _ (Subgroup.inv_mem _ hk') hk⟩
    rw [h.disj, Subgroup.mem_bot, inv_mul_eq_one] at h2
    exact h2.symm
  refine (Nat.card_congr (Equiv.ofBijective (fun k : fixer P Y =>
    (⟨k.1 • x₀, cls_eq.2 ⟨k.1, k.2, rfl⟩⟩ : {x : X // (Quotient.mk'' x : Classes (fixer P Y) X) =
      Quotient.mk'' x₀})) ⟨fun k k' e => ?_, fun x => ?_⟩)).symm
  · exact Subtype.ext (inj _ _ k.2 k'.2 (congrArg Subtype.val e))
  · obtain ⟨k, hk, e⟩ := cls_eq.1 x.2
    exact ⟨⟨k, hk⟩, Subtype.ext e⟩

/-- A `P`-orbit on `X` has `|P| / q` points. -/
theorem card_orbit_mul (h : Edge P X Y q) (c : orbitRel.Quotient P X) :
    Nat.card {x : X // Quotient.mk'' x = c} * q = Nat.card P := by
  induction c using Quotient.inductionOn' with
  | _ x₀ =>
  have e : {x : X // (Quotient.mk'' x : orbitRel.Quotient P X) = Quotient.mk'' x₀} ≃ orbit P x₀ :=
    Equiv.subtypeEquivRight fun x => by rw [Quotient.eq'', orbitRel_apply]
  have es : stabilizer P x₀ = fixer P X := by
    ext g
    exact ⟨h.constX _ _, fun hg => mem_fixer.1 hg x₀⟩
  rw [Nat.card_congr e, Nat.card_congr (orbitEquivQuotientStabilizer P x₀), es, ← h.cardX,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup]

/-- **Cells through a transversal.** If `τ` picks one point in every `P`-orbit on `X`, the cells are the
pairs of an orbit and a class of `Y` under the fixer of `X`. -/
theorem bijective_cells_of_section (h : Edge P X Y q) {ι : Type*} (τ : ι → X)
    (hτ : Function.Bijective fun i => (Quotient.mk'' (τ i) : orbitRel.Quotient P X)) {R : Type*}
    (c : R → ι) (ω : R → Y)
    (hb : Function.Bijective fun r => ((Quotient.mk'' (ω r) : Classes (fixer P X) Y), c r)) :
    Function.Bijective fun r => (Quotient.mk'' (τ (c r), ω r) : Cells P X Y) := by
  constructor
  · intro r r' e
    obtain ⟨g, h1, h2⟩ := cell_eq.1 e
    have hi : c r = c r' := by
      refine hτ.1 (Quotient.sound' ?_)
      exact ⟨g, h1⟩
    rw [← hi] at h1
    have hg : g ∈ fixer P X := h.constX _ _ h1
    refine hb.1 (Prod.ext (cls_eq.2 ⟨g, hg, h2⟩) hi)
  · intro z
    induction z using Quotient.inductionOn' with
    | _ p =>
    obtain ⟨x, y⟩ := p
    obtain ⟨i, hi⟩ := hτ.2 (Quotient.mk'' x)
    obtain ⟨g, hg⟩ : τ i ∈ orbit P x := by
      rw [← orbitRel_apply]
      exact Quotient.exact' hi
    change g • x = τ i at hg
    obtain ⟨r, hr⟩ := hb.2 (Quotient.mk'' (g • y), i)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hr
    obtain ⟨j, hj, e⟩ := cls_eq.1 h1
    refine ⟨r, cell_eq.2 ⟨j * g, ?_, ?_⟩⟩
    · rw [mul_smul, hg, h2]
      exact mem_fixer.1 hj _
    · rw [mul_smul, e]

end

/-! ## Effective states -/

section

variable {P X Y : Type*} [Group P] [MulAction P X] [MulAction P Y] {q : ℕ}

/-- The class `g • β` under the fixer of `Y`; it depends on `g` only modulo `N = J J'`. -/
def state (N : Subgroup P) (hN : N = fixer P Y ⊔ fixer P X) (x : X)
    (d : P ⧸ N) : Classes (fixer P Y) X :=
  Quotient.liftOn' d (fun g => Quotient.mk'' (g • x)) (by
    intro g g' hg
    have hz := QuotientGroup.leftRel_apply.1 hg
    rw [hN] at hz
    obtain ⟨k, hk, j, hj, e⟩ := Subgroup.mem_sup_of_normal_left.1 hz
    have e' : g' = g * k * j := by rw [mul_assoc, e, mul_inv_cancel_left]
    refine (cls_eq.2 ⟨g * k * g⁻¹, Subgroup.Normal.conj_mem _ hk _, ?_⟩).symm
    rw [e', mul_smul (g * k) j, mem_fixer.1 hj, ← mul_smul, inv_mul_cancel_right])

theorem state_mk (N : Subgroup P) (hN : N = fixer P Y ⊔ fixer P X) (x : X) (g : P) :
    state N hN x (QuotientGroup.mk g) = Quotient.mk'' (g • x) := rfl

/-- The effective states at one end are the pairs of an orbit and an element of `D = P ⧸ J J'`. -/
theorem state_bijective (h : Edge P X Y q) (N : Subgroup P) [N.Normal]
    (hN : N = fixer P Y ⊔ fixer P X) :
    Function.Bijective fun t : orbitRel.Quotient P X × (P ⧸ N) => state N hN t.1.out t.2 := by
  have out : ∀ c : orbitRel.Quotient P X, (Quotient.mk'' c.out : orbitRel.Quotient P X) = c :=
    Quotient.out_eq'
  constructor
  · rintro ⟨c, d⟩ ⟨c', d'⟩ e
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective d
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective d'
    change state N hN c.out (QuotientGroup.mk g) = state N hN c'.out (QuotientGroup.mk g') at e
    rw [state_mk, state_mk] at e
    obtain ⟨k, hk, e⟩ := cls_eq.1 e
    have e1 : (g⁻¹ * k * g') • c'.out = c.out := by
      rw [mul_smul, mul_smul, e, inv_smul_smul]
    have hc : c = c' := by
      rw [← out c, ← out c']
      exact Quotient.sound' ⟨_, e1⟩
    subst hc
    have hj : g⁻¹ * k * g' ∈ fixer P X := h.constX _ _ e1
    have hz : g⁻¹ * g' ∈ N := by
      have : g⁻¹ * g' = (g⁻¹ * k⁻¹ * g) * (g⁻¹ * k * g') := by group
      rw [this, hN]
      refine Subgroup.mul_mem_sup ?_ hj
      have := Subgroup.Normal.conj_mem _
        (Subgroup.inv_mem _ hk) g⁻¹
      rwa [inv_inv] at this
    rw [show (QuotientGroup.mk g : P ⧸ N) = QuotientGroup.mk g' from QuotientGroup.eq.2 hz]
  · intro z
    induction z using Quotient.inductionOn' with
    | _ x =>
    obtain ⟨g, hg⟩ : x ∈ orbit P (Quotient.mk'' x : orbitRel.Quotient P X).out := by
      rw [← orbitRel_apply]
      exact Quotient.exact' (out _).symm
    exact ⟨(Quotient.mk'' x, QuotientGroup.mk g), congrArg Quotient.mk'' hg⟩

/-- The cell of the states `(i, g)` and `(j, g d)` depends on `i`, `j` and `d` only. -/
def cellAt (N : Subgroup P) (hN : N = fixer P X ⊔ fixer P Y) (x : X) (y : Y)
    (d : P ⧸ N) : Cells P X Y :=
  Quotient.liftOn' d (fun g => Quotient.mk'' (x, g • y)) (by
    intro g g' hg
    have hz := QuotientGroup.leftRel_apply.1 hg
    rw [hN] at hz
    obtain ⟨j, hj, k, hk, e⟩ := Subgroup.mem_sup_of_normal_left.1 hz
    have e' : g' = g * j * k := by rw [mul_assoc, e, mul_inv_cancel_left]
    have hj' : g * j * g⁻¹ ∈ fixer P X := Subgroup.Normal.conj_mem _ hj _
    refine (cell_eq.2 ⟨g * j * g⁻¹, mem_fixer.1 hj' _, ?_⟩).symm
    rw [e', mul_smul (g * j) k, mem_fixer.1 hk, ← mul_smul, inv_mul_cancel_right])

theorem cellAt_mk (N : Subgroup P) (hN : N = fixer P X ⊔ fixer P Y) (x : X) (y : Y)
    (g : P) : cellAt N hN x y (QuotientGroup.mk g) = Quotient.mk'' (x, g • y) := rfl

/-- The cells are the triples of two orbits and an element of `D`. -/
theorem cellAt_bijective (h : Edge P X Y q) (N : Subgroup P) [N.Normal]
    (hN : N = fixer P X ⊔ fixer P Y) :
    Function.Bijective fun t : orbitRel.Quotient P X × orbitRel.Quotient P Y × (P ⧸ N) =>
      cellAt N hN t.1.out t.2.1.out t.2.2 := by
  have outX : ∀ c : orbitRel.Quotient P X, (Quotient.mk'' c.out : orbitRel.Quotient P X) = c :=
    Quotient.out_eq'
  have outY : ∀ c : orbitRel.Quotient P Y, (Quotient.mk'' c.out : orbitRel.Quotient P Y) = c :=
    Quotient.out_eq'
  constructor
  · rintro ⟨a, b, d⟩ ⟨a', b', d'⟩ e
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective d
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective d'
    change cellAt N hN a.out b.out (QuotientGroup.mk g) =
      cellAt N hN a'.out b'.out (QuotientGroup.mk g') at e
    rw [cellAt_mk, cellAt_mk] at e
    obtain ⟨w, h1, h2⟩ := cell_eq.1 e
    have ha : a = a' := by
      rw [← outX a, ← outX a']
      exact (Quotient.sound' ⟨w, h1⟩ :
        (Quotient.mk'' a.out : orbitRel.Quotient P X) = Quotient.mk'' a'.out)
    subst ha
    have e2 : (g⁻¹ * w * g') • b'.out = b.out := by
      rw [mul_smul, mul_smul, h2, inv_smul_smul]
    have hb : b = b' := by
      rw [← outY b, ← outY b']
      exact Quotient.sound' ⟨_, e2⟩
    subst hb
    have hk : g⁻¹ * w * g' ∈ fixer P Y := h.constY _ _ e2
    have hw : w ∈ fixer P X := h.constX _ _ h1
    have hz : g⁻¹ * g' ∈ N := by
      have : g⁻¹ * g' = (g⁻¹ * w⁻¹ * g) * (g⁻¹ * w * g') := by group
      rw [this, hN]
      refine Subgroup.mul_mem_sup ?_ hk
      have := Subgroup.Normal.conj_mem _
        (Subgroup.inv_mem _ hw) g⁻¹
      rwa [inv_inv] at this
    rw [show (QuotientGroup.mk g : P ⧸ N) = QuotientGroup.mk g' from QuotientGroup.eq.2 hz]
  · intro z
    induction z using Quotient.inductionOn' with
    | _ t =>
    obtain ⟨x, y⟩ := t
    obtain ⟨g, hg⟩ : x ∈ orbit P (Quotient.mk'' x : orbitRel.Quotient P X).out := by
      rw [← orbitRel_apply]
      exact Quotient.exact' (outX _).symm
    change g • _ = x at hg
    obtain ⟨g', hg'⟩ : y ∈ orbit P (Quotient.mk'' y : orbitRel.Quotient P Y).out := by
      rw [← orbitRel_apply]
      exact Quotient.exact' (outY _).symm
    change g' • _ = y at hg'
    refine ⟨(Quotient.mk'' x, Quotient.mk'' y, QuotientGroup.mk (g⁻¹ * g')), ?_⟩
    change cellAt N hN _ _ (QuotientGroup.mk (g⁻¹ * g')) = _
    rw [cellAt_mk]
    refine (cell_eq.2 ⟨g, hg, ?_⟩).symm
    rw [mul_smul, smul_inv_smul, hg']

/-- The number of `P`-orbits. -/
theorem card_orbits [Finite P] [Finite X] (h : Edge P X Y q) (m n s : ℕ) (hX : Nat.card X = n)
    (hP : Nat.card P = s) (hm : m * s = n * q) : Nat.card (orbitRel.Quotient P X) = m := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite (orbitRel.Quotient P X)
  have hs : 0 < s := hP ▸ Nat.card_pos
  have key : n * q = Nat.card (orbitRel.Quotient P X) * s := by
    have e := Nat.card_congr (Equiv.sigmaFiberEquiv
      (fun x => (Quotient.mk'' x : orbitRel.Quotient P X)))
    rw [Nat.card_sigma, hX] at e
    rw [← e, Finset.sum_mul, Finset.sum_congr rfl (fun c _ => card_orbit_mul h c), hP,
      Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
  exact (Nat.eq_of_mul_eq_mul_right hs (hm.trans key)).symm

end

/-! ## The choice of the states on the edge `23` -/

theorem exists_states {D α β : Type u} [Group D] [Finite D] [Finite α] [Finite β] (m : ℕ) [NeZero m]
    (hα : Nat.card α = m) (hβ : Nat.card β = m)
    (hD : HasCompleteMapping D ∨ HasCompleteMapping (D × Multiplicative (ZMod m))) :
    ∃ (K : Type u) (_ : Finite K) (i : K → α) (j : K → β) (u v : K → D),
      Function.Bijective (fun k => (i k, j k, (u k)⁻¹ * v k)) ∧
      (∀ a d, Nat.card {k // i k = a ∧ u k = d} = m) ∧
      (∀ b d, Nat.card {k // j k = b ∧ v k = d} = m) := by
  rcases hD with ⟨f, hf, hf'⟩ | ⟨F, hF, hF'⟩
  · let ef := Equiv.ofBijective f hf
    refine ⟨α × β × D, inferInstance, fun k => k.1, fun k => k.2.1, fun k => k.2.2,
      fun k => f k.2.2, ?_, fun a d => ?_, fun b d => ?_⟩
    · exact ((Equiv.refl α).prodCongr ((Equiv.refl β).prodCongr (Equiv.ofBijective _ hf'))).bijective
    · rw [← hβ]
      exact Nat.card_congr
        { toFun := fun k => k.1.2.1
          invFun := fun b => ⟨(a, b, d), rfl, rfl⟩
          left_inv := fun ⟨⟨a', b', d'⟩, ha, hd⟩ => by
            subst ha hd
            rfl
          right_inv := fun _ => rfl }
    · rw [← hα]
      exact Nat.card_congr
        { toFun := fun k => k.1.1
          invFun := fun a => ⟨(a, b, ef.symm d), rfl, ef.apply_symm_apply d⟩
          left_inv := fun ⟨⟨a', b', d'⟩, hb, hd⟩ => by
            refine Subtype.ext (Prod.ext rfl (Prod.ext hb.symm ?_))
            exact (ef.symm_apply_eq.2 hd.symm)
          right_inv := fun _ => rfl }
  · have cardZ : Nat.card (ZMod m) = m := Nat.card_zmod m
    have : Finite (ZMod m) := Nat.finite_of_card_ne_zero (cardZ.symm ▸ NeZero.ne m)
    have := Fintype.ofFinite α
    have := Fintype.ofFinite β
    have := Fintype.ofFinite (ZMod m)
    let eα : α ≃ ZMod m := Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hα, cardZ])
    let eβ : β ≃ ZMod m := Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hβ, cardZ])
    let eF := Equiv.ofBijective F hF
    refine ⟨ULift.{u} (ZMod m) × D × Multiplicative (ZMod m), inferInstance,
      fun k => eα.symm (k.2.2.toAdd + k.1.down), fun k => eβ.symm ((F k.2).2.toAdd + k.1.down),
      fun k => k.2.1, fun k => (F k.2).1, ?_, fun a d => ?_, fun b d => ?_⟩
    · refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
      · rintro ⟨t, z⟩ ⟨t', z'⟩ e
        simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
        obtain ⟨h1, h2, h3⟩ := e
        have hz : z = z' := by
          refine hF'.1 (Prod.ext h3 (Multiplicative.toAdd.injective ?_))
          change -z.2.toAdd + (F z).2.toAdd = -z'.2.toAdd + (F z').2.toAdd
          have a : -z.2.toAdd + (F z).2.toAdd =
              ((F z).2.toAdd + t.down) - (z.2.toAdd + t.down) := by abel
          rw [a, h1, h2]
          abel
        subst hz
        have ht : t = t' := ULift.down_injective (add_left_cancel h1)
        rw [ht]
      · simp only [Nat.card_prod, Nat.card_ulift, hα, hβ, cardZ,
          show Nat.card (Multiplicative (ZMod m)) = m from cardZ]
        ring
    · refine (Nat.card_congr (?_ : _ ≃ ZMod m)).trans cardZ
      exact
        { toFun := fun k => k.1.2.2.toAdd
          invFun := fun w => ⟨(ULift.up (eα a - w), d, Multiplicative.ofAdd w), by
            change eα.symm (w + (eα a - w)) = a
            rw [add_sub_cancel, eα.symm_apply_apply], rfl⟩
          left_inv := fun ⟨⟨t, d', w⟩, ha, hd⟩ => by
            subst ha hd
            refine Subtype.ext (Prod.ext (ULift.down_injective ?_) rfl)
            change eα (eα.symm (w.toAdd + t.down)) - w.toAdd = t.down
            rw [eα.apply_symm_apply, add_sub_cancel_left]
          right_inv := fun _ => rfl }
    · refine (Nat.card_congr (?_ : _ ≃ ZMod m)).trans cardZ
      have hz : ∀ w : ZMod m, F (eF.symm (d, Multiplicative.ofAdd w)) =
          (d, Multiplicative.ofAdd w) := fun w => eF.apply_symm_apply _
      exact
        { toFun := fun k => (F k.1.2).2.toAdd
          invFun := fun w => ⟨(ULift.up (eβ b - w), eF.symm (d, Multiplicative.ofAdd w)), by
            change eβ.symm ((F (eF.symm (d, Multiplicative.ofAdd w))).2.toAdd + (eβ b - w)) = b
            rw [hz, toAdd_ofAdd, add_sub_cancel, eβ.symm_apply_apply], by
            change (F (eF.symm (d, Multiplicative.ofAdd w))).1 = d
            rw [hz]⟩
          left_inv := fun ⟨⟨t, z⟩, hb, hd⟩ => by
            have e : eF.symm (d, Multiplicative.ofAdd (F z).2.toAdd) = z := by
              refine eF.symm_apply_eq.2 ?_
              exact Prod.ext hd.symm rfl
            refine Subtype.ext (Prod.ext (ULift.down_injective ?_) e)
            change eβ b - (F z).2.toAdd = t.down
            rw [← hb, eβ.apply_symm_apply, add_sub_cancel_left]
          right_inv := fun w => by
            change (F (eF.symm (d, Multiplicative.ofAdd w))).2.toAdd = w
            rw [hz, toAdd_ofAdd] }

/-! ## The matching, for actions -/

/-- **`all:biset` for actions.** Three finite sets of `n` points; on each edge a group of order `s`
acting on the two ends with the hypotheses `Edge`; `m * s = n * q`; and a complete mapping of
`D = P ⧸ J J'` or of `D × C_m` on the edge `23`. Then there are rows of points meeting every cell of each
edge exactly once. -/
theorem core {P12 P13 P23 X1 X2 X3 : Type u} [Group P12] [Group P13] [Group P23]
    [Finite P12] [Finite P13] [Finite P23] [Finite X1] [Finite X2] [Finite X3]
    [Nonempty X1] [MulAction P12 X1] [MulAction P12 X2] [MulAction P13 X1] [MulAction P13 X3]
    [MulAction P23 X2] [MulAction P23 X3] (q s m n : ℕ)
    (h12 : Edge P12 X1 X2 q) (h13 : Edge P13 X1 X3 q) (h23 : Edge P23 X2 X3 q)
    (s12 : Nat.card P12 = s) (s13 : Nat.card P13 = s) (s23 : Nat.card P23 = s)
    (n1 : Nat.card X1 = n) (n2 : Nat.card X2 = n) (n3 : Nat.card X3 = n) (hm : m * s = n * q)
    (hD : HasCompleteMapping (P23 ⧸ (fixer P23 X2 ⊔ fixer P23 X3)) ∨
      HasCompleteMapping ((P23 ⧸ (fixer P23 X2 ⊔ fixer P23 X3)) × Multiplicative (ZMod m))) :
    ∃ (R : Type u) (_ : Finite R) (ω1 : R → X1) (ω2 : R → X2) (ω3 : R → X3),
      Function.Bijective (fun r => (Quotient.mk'' (ω1 r, ω2 r) : Cells P12 X1 X2)) ∧
      Function.Bijective (fun r => (Quotient.mk'' (ω1 r, ω3 r) : Cells P13 X1 X3)) ∧
      Function.Bijective (fun r => (Quotient.mk'' (ω2 r, ω3 r) : Cells P23 X2 X3)) := by
  have hq : 0 < q := h12.cardX ▸ Nat.card_pos
  have hs : 0 < s := s12 ▸ Nat.card_pos
  have : NeZero m := ⟨fun h => by
    have hn : 0 < n := n1 ▸ Nat.card_pos
    have := Nat.mul_pos hn hq
    rw [← hm, h, zero_mul] at this
    exact lt_irrefl 0 this⟩
  let N := fixer P23 X2 ⊔ fixer P23 X3
  have hN2 : N = fixer P23 X3 ⊔ fixer P23 X2 := sup_comm _ _
  have hN3 : N = fixer P23 X2 ⊔ fixer P23 X3 := rfl
  have c2 : Nat.card (orbitRel.Quotient P23 X2) = m := card_orbits h23 m n s n2 s23 hm
  have c3 : Nat.card (orbitRel.Quotient P23 X3) = m := card_orbits h23.symm m n s n3 s23 hm
  obtain ⟨K, _, i, j, u, v, hb, hu, hv⟩ := exists_states m c2 c3 hD
  -- the states of the rows
  let S2 := fun t : orbitRel.Quotient P23 X2 × (P23 ⧸ N) => state N hN2 t.1.out t.2
  let S3 := fun t : orbitRel.Quotient P23 X3 × (P23 ⧸ N) => state N hN3 t.1.out t.2
  have S2b : Function.Bijective S2 := state_bijective h23 N hN2
  have S3b : Function.Bijective S3 := state_bijective h23.symm N hN3
  -- lift the states to points by common transversals
  obtain ⟨σ2, a2, b2⟩ := exists_common_section
    (fun x : X2 => (Quotient.mk'' x : Classes (fixer P23 X3) X2))
    (fun x : X2 => (Quotient.mk'' x : Classes (fixer P12 X1) X2)) q hq
    (card_class h23) (card_class h12.symm)
  obtain ⟨σ3, a3, b3⟩ := exists_common_section
    (fun x : X3 => (Quotient.mk'' x : Classes (fixer P23 X2) X3))
    (fun x : X3 => (Quotient.mk'' x : Classes (fixer P13 X1) X3)) q hq
    (card_class h23.symm) (card_class h13.symm)
  let ω2 : K → X2 := fun k => σ2 (S2 (i k, u k))
  let ω3 : K → X3 := fun k => σ3 (S3 (j k, v k))
  have degree2 : ∀ {α β γ δ : Type u} (S : α × β → γ), Function.Bijective S →
      ∀ (f : K → α) (g : K → β), (∀ a d, Nat.card {k // f k = a ∧ g k = d} = m) →
      ∀ (τ : γ → δ), Function.Bijective τ → ∀ c, Nat.card {k // τ (S (f k, g k)) = c} = m := by
    intro α β γ δ S hS f g h τ hτ c
    obtain ⟨⟨a, d⟩, rfl⟩ := (hτ.comp hS).2 c
    rw [← h a d]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun k => ?_)
    change (τ ∘ S) (f k, g k) = (τ ∘ S) (a, d) ↔ _
    rw [(hτ.comp hS).1.eq_iff, Prod.mk.injEq]
  have d2 := degree2 S2 S2b i u hu _ b2
  have d3 := degree2 S3 S3b j v hv _ b3
  -- colour the rows by the states at the first vertex
  obtain ⟨c, k2, k3⟩ := exists_edge_colouring m K
    (fun k => (Quotient.mk'' (ω2 k) : Classes (fixer P12 X1) X2))
    (fun k => (Quotient.mk'' (ω3 k) : Classes (fixer P13 X1) X3)) d2 d3
  -- the transversal at the first vertex
  have c12 : Nat.card (orbitRel.Quotient P12 X1) = m := card_orbits h12 m n s n1 s12 hm
  have c13 : Nat.card (orbitRel.Quotient P13 X1) = m := card_orbits h13 m n s n1 s13 hm
  have fib : ∀ {P Y : Type u} [Group P] [MulAction P X1] [MulAction P Y] (_ : Edge P X1 Y q),
      Nat.card P = s → ∀ c : orbitRel.Quotient P X1, Nat.card {x : X1 // Quotient.mk'' x = c} = s / q := by
    intro P Y _ _ _ h hP c
    rw [← hP, ← card_orbit_mul h c, Nat.mul_div_cancel _ hq]
  have hsq : 0 < s / q := by
    obtain ⟨x⟩ := ‹Nonempty X1›
    rw [← fib h12 s12 (Quotient.mk'' x)]
    have : Nonempty {x' : X1 // (Quotient.mk'' x' : orbitRel.Quotient P12 X1) = Quotient.mk'' x} :=
      ⟨⟨x, rfl⟩⟩
    exact Nat.card_pos
  obtain ⟨σ1, a1, b1⟩ := exists_common_section
    (fun x : X1 => (Quotient.mk'' x : orbitRel.Quotient P12 X1))
    (fun x : X1 => (Quotient.mk'' x : orbitRel.Quotient P13 X1)) (s / q) hsq
    (fib h12 s12) (fib h13 s13)
  have : Finite (orbitRel.Quotient P12 X1) := Quotient.finite _
  let e : Fin m ≃ orbitRel.Quotient P12 X1 := (Finite.equivFinOfCardEq c12).symm
  have t12 : Function.Bijective fun a => (Quotient.mk'' (σ1 (e a)) : orbitRel.Quotient P12 X1) := by
    rw [show (fun a => (Quotient.mk'' (σ1 (e a)) : orbitRel.Quotient P12 X1)) = e from
      funext fun a => a1 _]
    exact e.bijective
  have t13 : Function.Bijective fun a => (Quotient.mk'' (σ1 (e a)) : orbitRel.Quotient P13 X1) :=
    b1.comp e.bijective
  refine ⟨K, inferInstance, fun k => σ1 (e (c k)), ω2, ω3,
    bijective_cells_of_section h12 _ t12 c ω2 k2,
    bijective_cells_of_section h13 _ t13 c ω3 k3, ?_⟩
  have cells : (fun k => (Quotient.mk'' (ω2 k, ω3 k) : Cells P23 X2 X3)) =
      fun k => cellAt N hN3 (i k).out (j k).out ((u k)⁻¹ * v k) := by
    funext k
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (u k)
    obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective (v k)
    obtain ⟨z, hz, ez⟩ := cls_eq.1 (a2 (S2 (i k, u k)) |>.trans
      (show S2 (i k, u k) = Quotient.mk'' (g • (i k).out) by simp only [S2, ← hg, state_mk]))
    obtain ⟨w, hw, ew⟩ := cls_eq.1 (a3 (S3 (j k, v k)) |>.trans
      (show S3 (j k, v k) = Quotient.mk'' (g' • (j k).out) by simp only [S3, ← hg', state_mk]))
    change z • (g • (i k).out) = ω2 k at ez
    change w • (g' • (j k).out) = ω3 k at ew
    rw [← hg, ← hg', ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, cellAt_mk, ← ez, ← ew]
    have r1 : ∀ (x : X2) (y : X3), (Quotient.mk'' (z • x, y) : Cells P23 X2 X3) = Quotient.mk'' (x, y) :=
      fun x y => cell_eq.2 ⟨z, rfl, mem_fixer.1 hz y⟩
    have r2 : ∀ (x : X2) (y : X3), (Quotient.mk'' (x, w • y) : Cells P23 X2 X3) = Quotient.mk'' (x, y) :=
      fun x y => cell_eq.2 ⟨w, mem_fixer.1 hw x, rfl⟩
    rw [r1, r2]
    refine cell_eq.2 ⟨g, rfl, ?_⟩
    rw [← mul_smul, mul_inv_cancel_left]
  rw [cells]
  have : Function.Bijective fun t : orbitRel.Quotient P23 X2 × orbitRel.Quotient P23 X3 × (P23 ⧸ N) =>
      cellAt N hN3 t.1.out t.2.1.out t.2.2 := cellAt_bijective h23 N hN3
  exact this.comp hb

/-! ## The statement for groups -/

variable {A : Type u} [Group A]

/-- The stabilizer `P` of the seed label `g` on the edge with end groups `H` and `H'`. -/
def stab (H H' : Subgroup A) (g : A) : Subgroup (H × H') where
  carrier := {p | (p.1 : A) * g * (p.2 : A)⁻¹ = g}
  one_mem' := by simp
  mul_mem' := by
    intro p r hp hr
    change (p.1 : A) * g * (p.2 : A)⁻¹ = g at hp
    change (r.1 : A) * g * (r.2 : A)⁻¹ = g at hr
    change ((p.1 : A) * r.1) * g * ((p.2 : A) * r.2)⁻¹ = g
    calc _ = (p.1 : A) * ((r.1 : A) * g * (r.2 : A)⁻¹) * (p.2 : A)⁻¹ := by group
      _ = g := by rw [hr, hp]
  inv_mem' := by
    intro p hp
    change (p.1 : A) * g * (p.2 : A)⁻¹ = g at hp
    change (p.1 : A)⁻¹ * g * ((p.2 : A)⁻¹)⁻¹ = g
    calc _ = (p.1 : A)⁻¹ * ((p.1 : A) * g * (p.2 : A)⁻¹) * (p.2 : A) := by rw [hp, inv_inv]
      _ = g := by group

/-- The elements of `P` fixing every point of `L \ H` at the first end. -/
def kerFst (H H' : Subgroup A) (g : A) (L : Subgroup H) : Subgroup (stab H H' g) :=
  (toPermHom H (H ⧸ L)).ker.comap ((MonoidHom.fst H H').comp (stab H H' g).subtype)

/-- The elements of `P` fixing every point at the second end. -/
def kerSnd (H H' : Subgroup A) (g : A) (L' : Subgroup H') : Subgroup (stab H H' g) :=
  (toPermHom H' (H' ⧸ L')).ker.comap ((MonoidHom.snd H H').comp (stab H H' g).subtype)

instance (H H' : Subgroup A) (g : A) (L : Subgroup H) : (kerFst H H' g L).Normal :=
  Subgroup.Normal.comap inferInstance _

instance (H H' : Subgroup A) (g : A) (L' : Subgroup H') : (kerSnd H H' g L').Normal :=
  Subgroup.Normal.comap inferInstance _

/-- `D = P ⧸ J J'` on an edge. -/
abbrev DGroup (H H' : Subgroup A) (g : A) (L : Subgroup H) (L' : Subgroup H') : Type u :=
  stab H H' g ⧸ (kerSnd H H' g L' ⊔ kerFst H H' g L)

/-- The hypotheses of `all:biset` on one edge: at each end the point stabilizers in `P` are constant, of
order `q`, and the two common stabilizers meet trivially. -/
structure EdgeHyp (H H' : Subgroup A) (g : A) (L : Subgroup H) (L' : Subgroup H') (q : ℕ) : Prop where
  constFst : ∀ p : stab H H' g, ∀ ξ : H ⧸ L, p.1.1 • ξ = ξ → ∀ ξ' : H ⧸ L, p.1.1 • ξ' = ξ'
  constSnd : ∀ p : stab H H' g, ∀ η : H' ⧸ L', p.1.2 • η = η → ∀ η' : H' ⧸ L', p.1.2 • η' = η'
  cardFst : Nat.card {p : stab H H' g // ∀ ξ : H ⧸ L, p.1.1 • ξ = ξ} = q
  cardSnd : Nat.card {p : stab H H' g // ∀ η : H' ⧸ L', p.1.2 • η = η} = q
  disj : ∀ p : stab H H' g, (∀ ξ : H ⧸ L, p.1.1 • ξ = ξ) → (∀ η : H' ⧸ L', p.1.2 • η = η) → p = 1

/-- The `L`-`L'` double coset of `g`. -/
def lcell {H H' : Subgroup A} (L : Subgroup H) (L' : Subgroup H') (g : A) : Set A :=
  {w | ∃ l ∈ L, ∃ l' ∈ L', w = (l : A) * g * (l' : A)}

/-- The `L`-cells contained in `H g H'`. -/
def lcells {H H' : Subgroup A} (L : Subgroup H) (L' : Subgroup H') (g : A) : Set (Set A) :=
  {C | ∃ (a : H) (b : H'), C = lcell L L' ((a : A) * g * (b : A)⁻¹)}

theorem lcell_eq_iff {H H' : Subgroup A} (L : Subgroup H) (L' : Subgroup H') (g : A) (a a' : H)
    (b b' : H') :
    lcell L L' ((a : A) * g * (b : A)⁻¹) = lcell L L' ((a' : A) * g * (b' : A)⁻¹) ↔
      ∃ p : stab H H' g, p.1.1 • ((a'⁻¹ : H) : H ⧸ L) = ((a⁻¹ : H) : H ⧸ L) ∧
        p.1.2 • ((b'⁻¹ : H') : H' ⧸ L') = ((b⁻¹ : H') : H' ⧸ L') := by
  constructor
  · intro e
    have hm : (a : A) * g * (b : A)⁻¹ ∈ lcell L L' ((a' : A) * g * (b' : A)⁻¹) :=
      e ▸ ⟨1, one_mem _, 1, one_mem _, by simp⟩
    obtain ⟨l, hl, l', hl', e'⟩ := hm
    have hp : (a⁻¹ * l * a', b⁻¹ * l'⁻¹ * b') ∈ stab H H' g := by
      change ((a : A)⁻¹ * l * a') * g * ((b : A)⁻¹ * (l' : A)⁻¹ * b')⁻¹ = g
      calc _ = (a : A)⁻¹ * ((l : A) * ((a' : A) * g * (b' : A)⁻¹) * l') * b := by group
        _ = g := by rw [← e']; group
    refine ⟨⟨_, hp⟩, ?_, ?_⟩
    · change (((a⁻¹ * l * a') * a'⁻¹ : H) : H ⧸ L) = _
      refine QuotientGroup.eq.2 ?_
      have : ((a⁻¹ * l * a') * a'⁻¹)⁻¹ * a⁻¹ = l⁻¹ := by group
      rw [this]
      exact inv_mem hl
    · change (((b⁻¹ * l'⁻¹ * b') * b'⁻¹ : H') : H' ⧸ L') = _
      refine QuotientGroup.eq.2 ?_
      have : ((b⁻¹ * l'⁻¹ * b') * b'⁻¹)⁻¹ * b⁻¹ = l' := by group
      rw [this]
      exact hl'
  · rintro ⟨⟨⟨p, r⟩, hp⟩, h1, h2⟩
    change (p : A) * g * (r : A)⁻¹ = g at hp
    change ((p * a'⁻¹ : H) : H ⧸ L) = _ at h1
    change ((r * b'⁻¹ : H') : H' ⧸ L') = _ at h2
    have l1 := QuotientGroup.eq.1 h1
    have l2 := QuotientGroup.eq.1 h2
    set l : H := (p * a'⁻¹)⁻¹ * a⁻¹ with hl
    set l' : H' := (r * b'⁻¹)⁻¹ * b⁻¹ with hl'
    have key : (a : A) * g * (b : A)⁻¹ =
        ((l⁻¹ : H) : A) * ((a' : A) * g * (b' : A)⁻¹) * ((l' : H') : A) := by
      conv_lhs => rw [← hp]
      simp only [hl, hl', mul_inv_rev, inv_inv, Subgroup.coe_mul, InvMemClass.coe_inv]
      group
    ext w
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨s * l⁻¹, mul_mem hs (inv_mem l1), l' * t, mul_mem l2 ht, ?_⟩
      rw [key]
      simp only [Subgroup.coe_mul, mul_assoc]
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨s * l, mul_mem hs l1, l'⁻¹ * t, mul_mem (inv_mem l2) ht, ?_⟩
      rw [key]
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      group

/-- Under `EdgeHyp` every `L`-cell in `H g H'` is free. -/
theorem lcell_free {H H' : Subgroup A} {g : A} {L : Subgroup H} {L' : Subgroup H'} {q : ℕ}
    (h : EdgeHyp H H' g L L' q) (a : H) (b : H') (l : L) (l' : L')
    (e : ((l : H) : A) * ((a : A) * g * (b : A)⁻¹) * ((l' : H') : A) = (a : A) * g * (b : A)⁻¹) :
    l = 1 ∧ l' = 1 := by
  have hp : (a⁻¹ * (l : H) * a, b⁻¹ * ((l' : H') : H')⁻¹ * b) ∈ stab H H' g := by
    change ((a : A)⁻¹ * ((l : H) : A) * a) * g * ((b : A)⁻¹ * (((l' : H') : A))⁻¹ * b)⁻¹ = g
    calc _ = (a : A)⁻¹ * (((l : H) : A) * ((a : A) * g * (b : A)⁻¹) * ((l' : H') : A)) * b := by group
      _ = g := by rw [e]; group
  have f1 : (a⁻¹ * (l : H) * a) • ((a⁻¹ : H) : H ⧸ L) = ((a⁻¹ : H) : H ⧸ L) := by
    change (((a⁻¹ * (l : H) * a) * a⁻¹ : H) : H ⧸ L) = _
    refine QuotientGroup.eq.2 ?_
    have : ((a⁻¹ * (l : H) * a) * a⁻¹)⁻¹ * a⁻¹ = (l : H)⁻¹ := by group
    rw [this]
    exact inv_mem l.2
  have f2 : (b⁻¹ * ((l' : H') : H')⁻¹ * b) • ((b⁻¹ : H') : H' ⧸ L') = ((b⁻¹ : H') : H' ⧸ L') := by
    change (((b⁻¹ * (l' : H')⁻¹ * b) * b⁻¹ : H') : H' ⧸ L') = _
    refine QuotientGroup.eq.2 ?_
    have : ((b⁻¹ * (l' : H')⁻¹ * b) * b⁻¹)⁻¹ * b⁻¹ = (l' : H') := by group
    rw [this]
    exact l'.2
  -- the element fixes one point at each end, hence everything, hence is trivial
  have := h.disj ⟨_, hp⟩ (h.constFst ⟨_, hp⟩ _ f1) (h.constSnd ⟨_, hp⟩ _ f2)
  have h0 := Prod.mk.inj (congrArg Subtype.val this)
  constructor
  · refine Subtype.ext ?_
    have := congrArg (fun z => a * z * a⁻¹) h0.1
    simpa [mul_assoc] using this
  · refine Subtype.ext ?_
    have := congrArg (fun z => b * z * b⁻¹) h0.2
    simpa [mul_assoc] using this

/-- **Matching after dividing the vertex groups** (`all:biset`). `H₁ H₂ H₃` are finite subgroups of order
`h` of a group `A`, `L_i ≤ H_i` of order `l`, and `x * y = z` is a seed. On each edge the seed stabilizer
has order `s` and satisfies `EdgeHyp` with the common `q`; `m` is given by `m (l s) = h q`. If
`D = P ⧸ J J'` or `D × C_m` on the edge `23` has a complete mapping, then there are vertex changes
`a b c`, one triple per row, such that the `L`-cells of the three labels run once through the `L`-cells of
`H₁ x H₂`, `H₂ y H₃` and `H₁ z H₃`; each row is a product triple. -/
theorem biset (H1 H2 H3 : Subgroup A) [Finite H1] [Finite H2] [Finite H3] (L1 : Subgroup H1)
    (L2 : Subgroup H2) (L3 : Subgroup H3) (x y z : A) (hxyz : x * y = z) (h l s q m : ℕ)
    (h1 : Nat.card H1 = h) (h2 : Nat.card H2 = h) (h3 : Nat.card H3 = h) (l1 : Nat.card L1 = l)
    (l2 : Nat.card L2 = l) (l3 : Nat.card L3 = l) (s12 : Nat.card (stab H1 H2 x) = s)
    (s13 : Nat.card (stab H1 H3 z) = s) (s23 : Nat.card (stab H2 H3 y) = s)
    (e12 : EdgeHyp H1 H2 x L1 L2 q) (e13 : EdgeHyp H1 H3 z L1 L3 q) (e23 : EdgeHyp H2 H3 y L2 L3 q)
    (hm : m * (l * s) = h * q)
    (hD : HasCompleteMapping (DGroup H2 H3 y L2 L3) ∨
      HasCompleteMapping (DGroup H2 H3 y L2 L3 × Multiplicative (ZMod m))) :
    ∃ (R : Type u) (_ : Finite R) (a : R → H1) (b : R → H2) (c : R → H3),
      (∀ r, ((a r : A) * x * (b r : A)⁻¹) * ((b r : A) * y * (c r : A)⁻¹) =
        (a r : A) * z * (c r : A)⁻¹) ∧
      Set.BijOn (fun r => lcell L1 L2 ((a r : A) * x * (b r : A)⁻¹)) Set.univ (lcells L1 L2 x) ∧
      Set.BijOn (fun r => lcell L2 L3 ((b r : A) * y * (c r : A)⁻¹)) Set.univ (lcells L2 L3 y) ∧
      Set.BijOn (fun r => lcell L1 L3 ((a r : A) * z * (c r : A)⁻¹)) Set.univ (lcells L1 L3 z) := by
  -- the actions of the three stabilizers on the two ends
  let : MulAction (stab H1 H2 x) (H1 ⧸ L1) :=
    MulAction.compHom _ ((MonoidHom.fst H1 H2).comp (stab H1 H2 x).subtype)
  let : MulAction (stab H1 H2 x) (H2 ⧸ L2) :=
    MulAction.compHom _ ((MonoidHom.snd H1 H2).comp (stab H1 H2 x).subtype)
  let : MulAction (stab H1 H3 z) (H1 ⧸ L1) :=
    MulAction.compHom _ ((MonoidHom.fst H1 H3).comp (stab H1 H3 z).subtype)
  let : MulAction (stab H1 H3 z) (H3 ⧸ L3) :=
    MulAction.compHom _ ((MonoidHom.snd H1 H3).comp (stab H1 H3 z).subtype)
  let : MulAction (stab H2 H3 y) (H2 ⧸ L2) :=
    MulAction.compHom _ ((MonoidHom.fst H2 H3).comp (stab H2 H3 y).subtype)
  let : MulAction (stab H2 H3 y) (H3 ⧸ L3) :=
    MulAction.compHom _ ((MonoidHom.snd H2 H3).comp (stab H2 H3 y).subtype)
  have edge : ∀ (H H' : Subgroup A) (g : A) (L : Subgroup H) (L' : Subgroup H')
      [MulAction (stab H H' g) (H ⧸ L)] [MulAction (stab H H' g) (H' ⧸ L')],
      (∀ (p : stab H H' g) (ξ : H ⧸ L), p • ξ = p.1.1 • ξ) →
      (∀ (p : stab H H' g) (η : H' ⧸ L'), p • η = p.1.2 • η) → EdgeHyp H H' g L L' q →
      Edge (stab H H' g) (H ⧸ L) (H' ⧸ L') q := by
    intro H H' g L L' _ _ a1 a2 e
    have m1 : ∀ p : stab H H' g, p ∈ fixer (stab H H' g) (H ⧸ L) ↔ ∀ ξ : H ⧸ L, p.1.1 • ξ = ξ :=
      fun p => by simp only [mem_fixer, a1]
    have m2 : ∀ p : stab H H' g, p ∈ fixer (stab H H' g) (H' ⧸ L') ↔ ∀ η : H' ⧸ L', p.1.2 • η = η :=
      fun p => by simp only [mem_fixer, a2]
    refine ⟨fun p ξ hp => (m1 p).2 (e.constFst p ξ (by rwa [a1] at hp)),
      fun p η hp => (m2 p).2 (e.constSnd p η (by rwa [a2] at hp)), ?_, ?_, ?_⟩
    · rw [← e.cardFst]
      exact Nat.card_congr (Equiv.subtypeEquivRight m1)
    · rw [← e.cardSnd]
      exact Nat.card_congr (Equiv.subtypeEquivRight m2)
    · rw [eq_bot_iff]
      intro p hp
      rw [Subgroup.mem_inf] at hp
      exact Subgroup.mem_bot.2 (e.disj p ((m1 p).1 hp.1) ((m2 p).1 hp.2))
  have E12 := edge H1 H2 x L1 L2 (fun _ _ => rfl) (fun _ _ => rfl) e12
  have E13 := edge H1 H3 z L1 L3 (fun _ _ => rfl) (fun _ _ => rfl) e13
  have E23 := edge H2 H3 y L2 L3 (fun _ _ => rfl) (fun _ _ => rfl) e23
  -- the number of points at a vertex
  have hl : 0 < l := l1 ▸ Nat.card_pos
  have hn : ∀ (H : Subgroup A) (L : Subgroup H) [Finite H], Nat.card H = h → Nat.card L = l →
      Nat.card (H ⧸ L) = h / l := by
    intro H L _ a b
    rw [← a, ← b, L.card_eq_card_quotient_mul_card_subgroup, Nat.mul_div_cancel _ Nat.card_pos]
  have hnl : h / l * l = h := by
    rw [← hn H1 L1 h1 l1, ← l1, ← L1.card_eq_card_quotient_mul_card_subgroup, h1]
  have hms : m * s = h / l * q := by
    refine Nat.eq_of_mul_eq_mul_left hl ?_
    calc l * (m * s) = m * (l * s) := by ring
      _ = h * q := hm
      _ = l * (h / l * q) := by
        conv_lhs => rw [← hnl]
        ring
  have hN : (kerSnd H2 H3 y L3 ⊔ kerFst H2 H3 y L2) =
      (fixer (stab H2 H3 y) (H2 ⧸ L2) ⊔ fixer (stab H2 H3 y) (H3 ⧸ L3)) := by
    rw [sup_comm]
    rfl
  have hD' : HasCompleteMapping (stab H2 H3 y ⧸
        (fixer (stab H2 H3 y) (H2 ⧸ L2) ⊔ fixer (stab H2 H3 y) (H3 ⧸ L3))) ∨
      HasCompleteMapping ((stab H2 H3 y ⧸
        (fixer (stab H2 H3 y) (H2 ⧸ L2) ⊔ fixer (stab H2 H3 y) (H3 ⧸ L3))) ×
          Multiplicative (ZMod m)) := by
    let e := QuotientGroup.quotientMulEquivOfEq hN
    rcases hD with h | h
    · exact Or.inl (h.of_mulEquiv e)
    · exact Or.inr (h.of_mulEquiv (e.prodCongr (MulEquiv.refl _)))
  obtain ⟨R, hR, ω1, ω2, ω3, b12, b13, b23⟩ := core (X1 := H1 ⧸ L1) (X2 := H2 ⧸ L2)
    (X3 := H3 ⧸ L3) q s m (h / l) E12 E13 E23 s12 s13 s23 (hn H1 L1 h1 l1) (hn H2 L2 h2 l2)
    (hn H3 L3 h3 l3) hms hD'
  let a : R → H1 := fun r => (ω1 r).out⁻¹
  let b : R → H2 := fun r => (ω2 r).out⁻¹
  let c : R → H3 := fun r => (ω3 r).out⁻¹
  have back : ∀ (H : Subgroup A) (L : Subgroup H) (ω : H ⧸ L), (((ω.out⁻¹)⁻¹ : H) : H ⧸ L) = ω :=
    fun H L ω => by rw [inv_inv]; exact QuotientGroup.out_eq' ω
  have edgeBij : ∀ (H H' : Subgroup A) (g : A) (L : Subgroup H) (L' : Subgroup H')
      [MulAction (stab H H' g) (H ⧸ L)] [MulAction (stab H H' g) (H' ⧸ L')],
      (∀ (p : stab H H' g) (ξ : H ⧸ L), p • ξ = p.1.1 • ξ) →
      (∀ (p : stab H H' g) (η : H' ⧸ L'), p • η = p.1.2 • η) → ∀ (ω : R → H ⧸ L) (ω' : R → H' ⧸ L'),
      Function.Bijective (fun r => (Quotient.mk'' (ω r, ω' r) : Cells (stab H H' g) (H ⧸ L) (H' ⧸ L'))) →
      Set.BijOn (fun r => lcell L L' ((((ω r).out⁻¹ : H) : A) * g * (((ω' r).out⁻¹ : H') : A)⁻¹))
        Set.univ (lcells L L' g) := by
    intro H H' g L L' _ _ a1 a2 ω ω' hb
    have key : ∀ (u u' : H) (v v' : H'), lcell L L' ((u : A) * g * (v : A)⁻¹) =
          lcell L L' ((u' : A) * g * (v' : A)⁻¹) ↔
        (Quotient.mk'' (((u⁻¹ : H) : H ⧸ L), ((v⁻¹ : H') : H' ⧸ L')) :
            Cells (stab H H' g) (H ⧸ L) (H' ⧸ L')) =
          Quotient.mk'' (((u'⁻¹ : H) : H ⧸ L), ((v'⁻¹ : H') : H' ⧸ L')) := by
      intro u u' v v'
      rw [lcell_eq_iff, cell_eq]
      simp only [a1, a2]
    refine ⟨fun r _ => ⟨_, _, rfl⟩, fun r _ r' _ e => hb.1 ?_, ?_⟩
    · have := (key _ _ _ _).1 e
      rwa [back, back, back, back] at this
    · rintro C ⟨u, v, rfl⟩
      obtain ⟨r, hr⟩ := hb.2 (Quotient.mk'' (((u⁻¹ : H) : H ⧸ L), ((v⁻¹ : H') : H' ⧸ L')))
      refine ⟨r, trivial, (key _ _ _ _).2 ?_⟩
      rwa [back, back]
  refine ⟨R, hR, a, b, c, fun r => ?_,
    edgeBij H1 H2 x L1 L2 (fun _ _ => rfl) (fun _ _ => rfl) ω1 ω2 b12,
    edgeBij H2 H3 y L2 L3 (fun _ _ => rfl) (fun _ _ => rfl) ω2 ω3 b23,
    edgeBij H1 H3 z L1 L3 (fun _ _ => rfl) (fun _ _ => rfl) ω1 ω3 b13⟩
  rw [← hxyz]
  group


/-! ## Any edge -/

/-- The stabilizer of the reversed edge with the inverse seed. -/
def stabSwap (H H' : Subgroup A) (g : A) : stab H' H g⁻¹ ≃ stab H H' g := by
  have key : ∀ a b : A, a * g⁻¹ * b⁻¹ = g⁻¹ ↔ b * g * a⁻¹ = g := by
    intro a b
    rw [← inv_inj, inv_inv]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  exact
    { toFun := fun p => ⟨(p.1.2, p.1.1), (key _ _).1 p.2⟩
      invFun := fun p => ⟨(p.1.2, p.1.1), (key _ _).2 p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem EdgeHyp.reverse {H H' : Subgroup A} {g : A} {L : Subgroup H} {L' : Subgroup H'} {q : ℕ}
    (h : EdgeHyp H H' g L L' q) : EdgeHyp H' H g⁻¹ L' L q := by
  refine ⟨fun p => h.constSnd (stabSwap H H' g p), fun p => h.constFst (stabSwap H H' g p), ?_, ?_,
    fun p h1 h2 => ?_⟩
  · rw [← h.cardSnd]
    exact Nat.card_congr ((stabSwap H H' g).subtypeEquiv fun _ => Iff.rfl)
  · rw [← h.cardFst]
    exact Nat.card_congr ((stabSwap H H' g).subtypeEquiv fun _ => Iff.rfl)
  · have := h.disj (stabSwap H H' g p) h2 h1
    have e : stabSwap H H' g p = (stabSwap H H' g) 1 := this
    exact (stabSwap H H' g).injective e

theorem image_inv_lcell {H H' : Subgroup A} (L : Subgroup H) (L' : Subgroup H') (w : A) :
    Inv.inv '' lcell L' L w = lcell L L' w⁻¹ := by
  ext z
  constructor
  · rintro ⟨_, ⟨l, hl, l', hl', rfl⟩, rfl⟩
    exact ⟨l'⁻¹, inv_mem hl', l⁻¹, inv_mem hl, by
      simp only [mul_inv_rev, InvMemClass.coe_inv, mul_assoc]⟩
  · rintro ⟨l, hl, l', hl', rfl⟩
    refine ⟨_, ⟨l'⁻¹, inv_mem hl', l⁻¹, inv_mem hl, rfl⟩, ?_⟩
    simp only [mul_inv_rev, InvMemClass.coe_inv, inv_inv, mul_assoc]

/-- A list of cells of the reversed edge, inverted, is a list of cells of the edge. -/
theorem bijOn_lcells_reverse {H H' : Subgroup A} (L : Subgroup H) (L' : Subgroup H') (g : A)
    {R : Type*} (w : R → A)
    (h : Set.BijOn (fun r => lcell L' L (w r)) Set.univ (lcells L' L g⁻¹)) :
    Set.BijOn (fun r => lcell L L' (w r)⁻¹) Set.univ (lcells L L' g) := by
  have inj : Function.Injective (Set.image (Inv.inv : A → A)) := inv_injective.image_injective
  have val : ∀ r, lcell L L' (w r)⁻¹ = Inv.inv '' lcell L' L (w r) := fun r =>
    (image_inv_lcell L L' _).symm
  have word : ∀ (a : H) (b : H'), ((b : A) * g⁻¹ * (a : A)⁻¹)⁻¹ = (a : A) * g * (b : A)⁻¹ :=
    fun a b => by group
  refine ⟨fun r _ => ?_, fun r _ r' _ e => h.injOn trivial trivial (inj ?_), ?_⟩
  · obtain ⟨b, a, e⟩ := h.mapsTo (Set.mem_univ r)
    refine ⟨a, b, ?_⟩
    change lcell L L' (w r)⁻¹ = _
    change lcell L' L (w r) = _ at e
    rw [val, e, image_inv_lcell, word]
  · simpa only [val] using e
  · rintro C ⟨a, b, rfl⟩
    obtain ⟨r, -, e⟩ := h.surjOn (show lcell L' L ((b : A) * g⁻¹ * (a : A)⁻¹) ∈ lcells L' L g⁻¹ from
      ⟨b, a, rfl⟩)
    refine ⟨r, trivial, ?_⟩
    change lcell L L' (w r)⁻¹ = _
    change lcell L' L (w r) = _ at e
    rw [val, e, image_inv_lcell, word]

/-- **`all:biset` with the complete mapping on any one edge.** As `biset`, with `D` or `D × C_m` of any of
the three edges. -/
theorem biset_any_edge (H1 H2 H3 : Subgroup A) [Finite H1] [Finite H2] [Finite H3] (L1 : Subgroup H1)
    (L2 : Subgroup H2) (L3 : Subgroup H3) (x y z : A) (hxyz : x * y = z) (h l s q m : ℕ)
    (h1 : Nat.card H1 = h) (h2 : Nat.card H2 = h) (h3 : Nat.card H3 = h) (l1 : Nat.card L1 = l)
    (l2 : Nat.card L2 = l) (l3 : Nat.card L3 = l) (s12 : Nat.card (stab H1 H2 x) = s)
    (s13 : Nat.card (stab H1 H3 z) = s) (s23 : Nat.card (stab H2 H3 y) = s)
    (e12 : EdgeHyp H1 H2 x L1 L2 q) (e13 : EdgeHyp H1 H3 z L1 L3 q) (e23 : EdgeHyp H2 H3 y L2 L3 q)
    (hm : m * (l * s) = h * q)
    (hD : (HasCompleteMapping (DGroup H1 H2 x L1 L2) ∨
        HasCompleteMapping (DGroup H1 H2 x L1 L2 × Multiplicative (ZMod m))) ∨
      (HasCompleteMapping (DGroup H1 H3 z L1 L3) ∨
        HasCompleteMapping (DGroup H1 H3 z L1 L3 × Multiplicative (ZMod m))) ∨
      (HasCompleteMapping (DGroup H2 H3 y L2 L3) ∨
        HasCompleteMapping (DGroup H2 H3 y L2 L3 × Multiplicative (ZMod m)))) :
    ∃ (R : Type u) (_ : Finite R) (a : R → H1) (b : R → H2) (c : R → H3),
      (∀ r, ((a r : A) * x * (b r : A)⁻¹) * ((b r : A) * y * (c r : A)⁻¹) =
        (a r : A) * z * (c r : A)⁻¹) ∧
      Set.BijOn (fun r => lcell L1 L2 ((a r : A) * x * (b r : A)⁻¹)) Set.univ (lcells L1 L2 x) ∧
      Set.BijOn (fun r => lcell L2 L3 ((b r : A) * y * (c r : A)⁻¹)) Set.univ (lcells L2 L3 y) ∧
      Set.BijOn (fun r => lcell L1 L3 ((a r : A) * z * (c r : A)⁻¹)) Set.univ (lcells L1 L3 z) := by
  have card : ∀ (H H' : Subgroup A) (g : A), Nat.card (stab H' H g⁻¹) = Nat.card (stab H H' g) :=
    fun H H' g => Nat.card_congr (stabSwap H H' g)
  have word : ∀ u g v : A, (u * g⁻¹ * v⁻¹)⁻¹ = v * g * u⁻¹ := fun u g v => by group
  have prod : ∀ a b c : A, (a * x * b⁻¹) * (b * y * c⁻¹) = a * z * c⁻¹ := fun a b c => by
    rw [← hxyz]
    group
  rcases hD with hD | hD | hD
  · have seed : z⁻¹ * x = y⁻¹ := by
      rw [← hxyz]
      group
    obtain ⟨R, hR, a, b, c, -, b12, b23, b13⟩ := biset H3 H1 H2 L3 L1 L2 z⁻¹ x y⁻¹ seed h l s q m
      h3 h1 h2 l3 l1 l2 ((card H1 H3 z).trans s13) ((card H2 H3 y).trans s23) s12 e13.reverse
      e23.reverse e12 hm hD
    have b13' := bijOn_lcells_reverse L2 L3 y (fun r => (a r : A) * y⁻¹ * (c r : A)⁻¹) b13
    have b12' := bijOn_lcells_reverse L1 L3 z (fun r => (a r : A) * z⁻¹ * (b r : A)⁻¹) b12
    simp only [word] at b13' b12'
    exact ⟨R, hR, b, c, a, fun r => prod _ _ _, b23, b13', b12'⟩
  · have seed : x⁻¹ * z = y := by
      rw [← hxyz, inv_mul_cancel_left]
    obtain ⟨R, hR, a, b, c, -, b12, b23, b13⟩ := biset H2 H1 H3 L2 L1 L3 x⁻¹ z y seed h l s q m
      h2 h1 h3 l2 l1 l3 ((card H1 H2 x).trans s12) s23 s13 e12.reverse e23 e13 hm hD
    have b12' := bijOn_lcells_reverse L1 L2 x (fun r => (a r : A) * x⁻¹ * (b r : A)⁻¹) b12
    simp only [word] at b12'
    exact ⟨R, hR, b, a, c, fun r => prod _ _ _, b12', b13, b23⟩
  · exact biset H1 H2 H3 L1 L2 L3 x y z hxyz h l s q m h1 h2 h3 l1 l2 l3 s12 s13 s23 e12 e13 e23
      hm hD

end Biset

end HPA

end
