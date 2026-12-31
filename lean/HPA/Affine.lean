-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Division
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A common complement for three kernels (the linear algebra of `all:aff`)

Three subspaces of equal dimension `k` of a finite space over `ZMod p` have a common complement if their
pairwise intersections have dimension at most `k - 2`. Hence three surjective linear maps with such
kernels share a subspace `W` whose every translate is mapped bijectively onto each of the three targets:
"an affine translate of the complement covers each prescribed quotient half once".

The dimension count of the paper is `edge_cover`: with readings independent at each vertex and the
parts `{y | (0, y) ∈ D k}` of dimension at most `n - 4`, a subspace of the vertex shifts covers every
prescribed half modulo `D k` exactly once on all three edges.

Not formalized here: the choice of the functionals (they are a hypothesis), the passage to `E = V / P` and
the lifting to `V`, the identification of the remaining labels with cells, and the local matching. -/

@[expose] public section

universe u

namespace HPA

open Module Submodule

namespace Affine

-- one module structure on subspaces: the one of `Submodule`
attribute [-instance] AddSubgroupClass.instZModModule

variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Finite V]

omit [Finite V] in
/-- Two proper subspaces do not cover the space. -/
theorem exists_notMem_two {A B : Submodule (ZMod p) V} (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    ∃ w, w ∉ A ∧ w ∉ B := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ A := by
    by_contra h
    exact hA (eq_top_iff'.2 fun x => not_not.1 fun hx => h ⟨x, hx⟩)
  obtain ⟨b, hb⟩ : ∃ b, b ∉ B := by
    by_contra h
    exact hB (eq_top_iff'.2 fun x => not_not.1 fun hx => h ⟨x, hx⟩)
  by_cases haB : a ∈ B
  · by_cases hbA : b ∈ A
    · refine ⟨a + b, fun h => ha ?_, fun h => hb ?_⟩
      · exact (A.add_mem_iff_left hbA).1 h
      · exact (B.add_mem_iff_right haB).1 h
    · exact ⟨b, hbA, hb⟩
  · exact ⟨a, ha, haB⟩

/-- A common complement, as a subspace of the right dimension meeting each `K i` in zero. -/
def Common (K : Fin 3 → Submodule (ZMod p) V) (k : ℕ) : Prop :=
  ∃ W : Submodule (ZMod p) V, (∀ i, W ⊓ K i = ⊥) ∧ finrank (ZMod p) W + k = finrank (ZMod p) V

/-- Pulling a common complement back from a quotient by a subspace meeting every `K i` in zero. -/
theorem common_of_quotient (K : Fin 3 → Submodule (ZMod p) V) (k : ℕ) (L : Submodule (ZMod p) V)
    (hL : ∀ i, L ⊓ K i = ⊥) (W' : Submodule (ZMod p) (V ⧸ L)) (hW : ∀ i, W' ⊓ (K i).map L.mkQ = ⊥)
    (hdim : finrank (ZMod p) W' + k + finrank (ZMod p) L = finrank (ZMod p) V) : Common K k := by
  refine ⟨W'.comap L.mkQ, fun i => ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := mem_inf.1 hx
    have : L.mkQ x ∈ W' ⊓ (K i).map L.mkQ := mem_inf.2 ⟨h1, mem_map_of_mem h2⟩
    rw [hW i, mem_bot, mkQ_apply, Quotient.mk_eq_zero] at this
    rw [← hL i]
    exact mem_inf.2 ⟨this, h2⟩
  · have h := LinearMap.finrank_range_add_finrank_ker (L.mkQ ∘ₗ (W'.comap L.mkQ).subtype)
    have r : LinearMap.range (L.mkQ ∘ₗ (W'.comap L.mkQ).subtype) = W' := by
      rw [LinearMap.range_comp, range_subtype, map_comap_eq_of_surjective L.mkQ_surjective]
    have n : LinearMap.ker (L.mkQ ∘ₗ (W'.comap L.mkQ).subtype) =
        L.comap (W'.comap L.mkQ).subtype := by
      rw [LinearMap.ker_comp, ker_mkQ]
    have le : L ≤ W'.comap L.mkQ := fun x hx => by
      rw [mem_comap, mkQ_apply, (Quotient.mk_eq_zero L).2 hx]
      exact zero_mem _
    rw [r, n, (comapSubtypeEquivOfLe le).finrank_eq] at h
    omega

/-- Dimensions in a quotient by a subspace of `M` meeting `L` in zero. -/
theorem finrank_map_mkQ (L M : Submodule (ZMod p) V) :
    finrank (ZMod p) (M.map L.mkQ) + finrank (ZMod p) (L ⊓ M : Submodule (ZMod p) V) =
      finrank (ZMod p) M := by
  have h := LinearMap.finrank_range_add_finrank_ker (L.mkQ ∘ₗ M.subtype)
  have e : LinearMap.ker (L.mkQ ∘ₗ M.subtype) = (L ⊓ M).comap M.subtype := by
    rw [LinearMap.ker_comp, ker_mkQ, comap_inf, comap_subtype_self, inf_top_eq]
  rw [LinearMap.range_comp, range_subtype, e, (comapSubtypeEquivOfLe inf_le_right).finrank_eq] at h
  exact h

/-- **The first case.** A vector lies in two of the three subspaces but not in the third: quotient by
lines until the codimension is at most one. -/
theorem common_of_vector (m : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
      (K : Fin 3 → Submodule (ZMod p) V) (k : ℕ), (∀ i, finrank (ZMod p) (K i) = k) →
      finrank (ZMod p) V = m → ∀ (v : V) (i j l : Fin 3), (∀ t, t = i ∨ t = j ∨ t = l) →
      v ∈ K i → v ∈ K j → v ∉ K l → Common K k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ _ _ K k hk hm v i j l hall hi hj hl
    have hle : ∀ t, k ≤ m := fun t => hm ▸ hk t ▸ finrank_le (K t)
    have v0 : v ≠ 0 := fun h => hl (h ▸ zero_mem _)
    have kpos : 0 < k := by
      rw [← hk i]
      exact finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, hi⟩, fun h => v0 (congrArg Subtype.val h)⟩
    have proper : ∀ A : Submodule (ZMod p) V, finrank (ZMod p) A < m → A ≠ ⊤ := by
      intro A h e
      rw [e, finrank_top, hm] at h
      exact lt_irrefl _ h
    have line : ∀ w : V, w ≠ 0 → finrank (ZMod p) (ZMod p ∙ w) = 1 := fun w h =>
      finrank_span_singleton h
    have meet : ∀ (w : V) (A : Submodule (ZMod p) V), w ∉ A → (ZMod p ∙ w) ⊓ A = ⊥ := by
      intro w A hw
      have w0 : w ≠ 0 := fun h => hw (h ▸ zero_mem _)
      exact (disjoint_iff.1 ((disjoint_span_singleton' w0).2 hw).symm)
    rcases Nat.lt_or_ge m (k + 1) with h0 | h1
    · -- codimension zero is impossible
      have : K l = ⊤ := eq_top_of_finrank_eq (by rw [hk, hm]; have := hle l; omega)
      exact absurd (this ▸ mem_top) hl
    rcases Nat.lt_or_ge m (k + 2) with h2 | h2
    · -- codimension one: a line outside all three
      obtain ⟨w, wi, wj⟩ := exists_notMem_two (proper (K i) (by rw [hk]; omega))
        (proper (K j) (by rw [hk]; omega))
      obtain ⟨u, u1, u2, u3⟩ : ∃ u, u ∉ K i ∧ u ∉ K j ∧ u ∉ K l := by
        by_cases wl : w ∈ K l
        · exact ⟨w + v, fun h => wi (((K i).add_mem_iff_left hi).1 h),
            fun h => wj (((K j).add_mem_iff_left hj).1 h),
            fun h => hl (((K l).add_mem_iff_right wl).1 h)⟩
        · exact ⟨w, wi, wj, wl⟩
      have u0 : u ≠ 0 := fun h => u1 (h ▸ zero_mem _)
      refine ⟨ZMod p ∙ u, fun t => meet u _ ?_, by rw [line u u0, hm]; omega⟩
      rcases hall t with rfl | rfl | rfl
      exacts [u1, u2, u3]
    · -- codimension at least two: quotient by a line
      have Cp : K l ⊔ (ZMod p ∙ v) ≠ ⊤ := by
        apply proper
        have := finrank_add_le_finrank_add_finrank (K l) (ZMod p ∙ v)
        rw [hk, line v v0] at this
        omega
      obtain ⟨w, wi, wj, wC⟩ : ∃ w, w ∉ K i ∧ w ∉ K j ∧ w ∉ K l ⊔ (ZMod p ∙ v) := by
        have big : ∀ A : Submodule (ZMod p) V, finrank (ZMod p) A + 2 ≤ m →
            ∀ B : Submodule (ZMod p) V, finrank (ZMod p) B + 2 ≤ m →
            ∀ C : Submodule (ZMod p) V, finrank (ZMod p) C + 1 ≤ m →
            ∃ w, w ∉ A ∧ w ∉ B ∧ w ∉ C := by
          intro A hA B hB C hC
          by_contra h
          have cover : (Set.univ : Set V) = ((A : Set V) ∪ B) ∪ C := by
            refine (Set.eq_univ_of_forall fun x => ?_).symm
            by_contra hx
            simp only [Set.mem_union, SetLike.mem_coe, not_or] at hx
            exact h ⟨x, hx.1.1, hx.1.2, hx.2⟩
          have card : ∀ D : Submodule (ZMod p) V, (D : Set V).ncard = p ^ finrank (ZMod p) D := by
            intro D
            rw [← Nat.card_coe_set_eq]
            exact (natCard_eq_pow_finrank (K := ZMod p) (V := D)).trans (by rw [Nat.card_zmod])
          have total : (Set.univ : Set V).ncard = p ^ m := by
            rw [Set.ncard_univ, natCard_eq_pow_finrank (K := ZMod p) (V := V), Nat.card_zmod, hm]
          have p2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          have p0 : 0 < p := by omega
          have AB := Set.ncard_union_add_ncard_inter (A : Set V) (B : Set V)
          have one : 0 < ((A : Set V) ∩ B).ncard :=
            (Set.ncard_pos (Set.toFinite _)).2 ⟨0, zero_mem A, zero_mem B⟩
          have U := Set.ncard_union_le ((A : Set V) ∪ B) C
          rw [← cover, total] at U
          have a : p ^ finrank (ZMod p) A ≤ p ^ (m - 2) := Nat.pow_le_pow_right p0 (by omega)
          have b : p ^ finrank (ZMod p) B ≤ p ^ (m - 2) := Nat.pow_le_pow_right p0 (by omega)
          have c : p ^ finrank (ZMod p) C ≤ p ^ (m - 1) := Nat.pow_le_pow_right p0 (by omega)
          have d : p ^ (m - 2) + p ^ (m - 2) ≤ p ^ (m - 1) := by
            rw [show m - 1 = m - 2 + 1 by omega, pow_succ, ← Nat.mul_two]
            exact Nat.mul_le_mul_left _ p2
          have e : p ^ (m - 1) + p ^ (m - 1) ≤ p ^ m := by
            rw [show p ^ m = p ^ (m - 1) * p by rw [← pow_succ]; congr 1; omega, ← Nat.mul_two]
            exact Nat.mul_le_mul_left _ p2
          rw [card, card] at AB
          rw [card] at U
          omega
        refine big _ (by rw [hk]; omega) _ (by rw [hk]; omega) _ ?_
        have := finrank_add_le_finrank_add_finrank (K l) (ZMod p ∙ v)
        rw [hk, line v v0] at this
        omega
      have w0 : w ≠ 0 := fun h => wi (h ▸ zero_mem _)
      have wl : w ∉ K l := fun h => wC (mem_sup_left h)
      have hw : ∀ t, (ZMod p ∙ w) ⊓ K t = ⊥ := fun t => meet w _ (by
        rcases hall t with rfl | rfl | rfl
        exacts [wi, wj, wl])
      have q : finrank (ZMod p) (V ⧸ (ZMod p ∙ w)) + 1 = m := by
        have := finrank_quotient_add_finrank (ZMod p ∙ w)
        rwa [line w w0, hm] at this
      have vq : (ZMod p ∙ w).mkQ v ∉ (K l).map (ZMod p ∙ w).mkQ := by
        rintro ⟨x, hx, e⟩
        rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq, mem_span_singleton] at e
        obtain ⟨a, ha⟩ := e
        by_cases a0 : a = 0
        · rw [a0, zero_smul] at ha
          exact hl (sub_eq_zero.1 ha.symm ▸ hx)
        · apply wC
          have : w = a⁻¹ • (x - v) := by rw [← ha, inv_smul_smul₀ a0]
          rw [this]
          exact smul_mem _ _ (sub_mem (mem_sup_left hx) (mem_sup_right (mem_span_singleton_self v)))
      have : Finite (V ⧸ (ZMod p ∙ w)) := Finite.of_surjective _ (mkQ_surjective (ZMod p ∙ w))
      obtain ⟨W', h1, h2⟩ := ih (m - 1) (by omega) (V ⧸ (ZMod p ∙ w))
        (fun t => (K t).map (ZMod p ∙ w).mkQ) k
        (fun t => by
          have := finrank_map_mkQ (ZMod p ∙ w) (K t)
          rw [hw t, finrank_bot, hk] at this
          omega)
        (by omega) ((ZMod p ∙ w).mkQ v) i j l hall (mem_map_of_mem hi) (mem_map_of_mem hj) vq
      exact common_of_quotient K k _ hw W' h1 (by rw [line w w0]; omega)

/-- **The second case.** The three subspaces meet pairwise in zero and have dimension at least two. -/
theorem common_of_disjoint (K : Fin 3 → Submodule (ZMod p) V) (k : ℕ)
    (hk : ∀ i, finrank (ZMod p) (K i) = k) (h2 : 2 ≤ k) (hd : ∀ i j, i ≠ j → K i ⊓ K j = ⊥) :
    Common K k := by
  have zero : ∀ i j, i ≠ j → ∀ x, x ∈ K i → x ∈ K j → x = 0 := fun i j h x hi hj => by
    have : x ∈ K i ⊓ K j := mem_inf.2 ⟨hi, hj⟩
    rwa [hd i j h] at this
  -- the part of the third subspace inside `K 0 + K 1` is the graph of a partial map
  let D : Submodule (ZMod p) (K 0) := (K 1 ⊔ K 2).comap (K 0).subtype
  have ex : ∀ x : D, ∃ y : K 1, ((x : K 0) : V) + (y : V) ∈ K 2 := fun x => by
    obtain ⟨y, hy, z, hz, e⟩ := mem_sup.1 (mem_comap.1 x.2)
    refine ⟨⟨-y, neg_mem hy⟩, ?_⟩
    change ((x : K 0) : V) + -y ∈ K 2
    rw [show ((x : K 0) : V) + -y = z by
      change y + z = ((x : K 0) : V) at e
      rw [← e]; abel]
    exact hz
  choose φ hφ using ex
  have uniq : ∀ (x : D) (y : K 1), ((x : K 0) : V) + (y : V) ∈ K 2 → y = φ x := by
    intro x y h
    have m : (y : V) - (φ x : V) ∈ K 2 := by
      have := sub_mem h (hφ x)
      rwa [add_sub_add_left_eq_sub] at this
    exact Subtype.ext (sub_eq_zero.1 (zero 1 2 (by decide) _ (sub_mem y.2 (φ x).2) m))
  let ψ : D →ₗ[ZMod p] K 1 :=
    { toFun := φ
      map_add' := fun a b => (uniq (a + b) (φ a + φ b) (by
        have := add_mem (hφ a) (hφ b)
        rwa [add_add_add_comm] at this)).symm
      map_smul' := fun c a => (uniq (c • a) (c • φ a) (by
        have := smul_mem (K 2) c (hφ a)
        rwa [smul_add] at this)).symm }
  have ψinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have h0 : φ x = 0 := hx
    have := hφ x
    rw [h0, ZeroMemClass.coe_zero, add_zero] at this
    have := zero 0 2 (by decide) _ (x : K 0).2 this
    exact (mem_bot _).2 (Subtype.ext (Subtype.ext this))
  -- extend it to an isomorphism of `K 0` with `K 1`
  obtain ⟨f, hf⟩ : ∃ f : K 0 ≃ₗ[ZMod p] K 1, ∀ x : D, f x = ψ x := by
    obtain ⟨D', hD⟩ := D.exists_isCompl
    obtain ⟨E', hE⟩ := (LinearMap.range ψ).exists_isCompl
    have e1 := finrank_add_eq_of_isCompl hD
    have e2 := finrank_add_eq_of_isCompl hE
    rw [hk] at e1 e2
    rw [LinearMap.finrank_range_of_inj ψinj] at e2
    let g : D' ≃ₗ[ZMod p] E' := LinearEquiv.ofFinrankEq _ _ (by omega)
    let f := (prodEquivOfIsCompl D D' hD).symm ≪≫ₗ
      (LinearEquiv.prodCongr (LinearEquiv.ofInjective ψ ψinj) g) ≪≫ₗ
      prodEquivOfIsCompl _ _ hE
    refine ⟨f, fun x => ?_⟩
    have s : (prodEquivOfIsCompl D D' hD).symm (x : K 0) = (x, 0) :=
      prodEquivOfIsCompl_symm_apply_left D D' hD x
    simp only [f, LinearEquiv.trans_apply, s]
    change ((ψ x : K 1)) + ((g 0 : E') : K 1) = ψ x
    rw [g.map_zero, ZeroMemClass.coe_zero]
    exact add_zero _
  -- a scalar of the field of `p ^ k` elements other than zero and one
  obtain ⟨T, T1⟩ : ∃ T : K 0 ≃ₗ[ZMod p] K 0, ∀ x, T x = x → x = 0 := by
    have k0 : k ≠ 0 := by omega
    let e : K 0 ≃ₗ[ZMod p] GaloisField p k :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hk, GaloisField.finrank p k0])
    obtain ⟨c, c0, c1⟩ : ∃ c : GaloisField p k, c ≠ 0 ∧ c ≠ 1 := by
      by_contra h
      have sub : (Set.univ : Set (GaloisField p k)) ⊆ {0, 1} := fun c _ => by
        by_contra hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
        exact h ⟨c, hc.1, hc.2⟩
      have := Set.ncard_le_ncard sub (Set.toFinite _)
      rw [Set.ncard_univ, GaloisField.card p k k0, Set.ncard_pair zero_ne_one] at this
      have p2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have : 2 ^ 2 ≤ p ^ k :=
        (Nat.pow_le_pow_left p2 2).trans (Nat.pow_le_pow_right (by omega) h2)
      omega
    refine ⟨e ≪≫ₗ LinearEquiv.ofBijective (LinearMap.mulLeft (ZMod p) c)
      ⟨mul_right_injective₀ c0, mul_left_surjective₀ c0⟩ ≪≫ₗ e.symm, fun x hx => ?_⟩
    have h : c * e x = e x := by
      have := congrArg e hx
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at this
      exact this
    have : (c - 1) * e x = 0 := by rw [sub_mul, one_mul, h, sub_self]
    have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 c1)
    exact e.injective (by rw [this, map_zero])
  -- the graph of `f ∘ T` misses all three
  let γ : K 0 →ₗ[ZMod p] V := (K 0).subtype + (K 1).subtype ∘ₗ (T ≪≫ₗ f).toLinearMap
  have γv : ∀ x, γ x = (x : V) + (f (T x) : V) := fun _ => rfl
  have vanish : ∀ x : K 0, (x : V) = 0 → γ x = 0 := fun x h => by
    have : x = 0 := Subtype.ext h
    rw [this, map_zero]
  have miss : ∀ (i : Fin 3) (x : K 0), γ x ∈ K i → γ x = 0 := by
    intro i x hx
    apply vanish
    rw [γv] at hx
    have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases three i with rfl | rfl | rfl
    · have m := ((K 0).add_mem_iff_right x.2).1 hx
      have : f (T x) = 0 := Subtype.ext (zero 0 1 (by decide) _ m (f (T x)).2)
      have : x = 0 := T.injective (f.injective (by rw [this, map_zero, map_zero]))
      rw [this, ZeroMemClass.coe_zero]
    · have m := ((K 1).add_mem_iff_left (f (T x)).2).1 hx
      exact zero 0 1 (by decide) _ x.2 m
    · have xD : x ∈ D := mem_comap.2 (mem_sup.2 ⟨-(f (T x) : V), neg_mem (f (T x)).2, _, hx, by
        change -(f (T x) : V) + ((x : V) + (f (T x) : V)) = (x : V)
        abel⟩)
      have e : f (T x) = f x := (uniq ⟨x, xD⟩ _ hx).trans (hf ⟨x, xD⟩).symm
      rw [T1 x (f.injective e), ZeroMemClass.coe_zero]
  have γinj : Function.Injective γ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have h : (x : V) + (f (T x) : V) = 0 := hx
    have m : (x : V) ∈ K 1 := by
      rw [eq_neg_of_add_eq_zero_left h]
      exact neg_mem (f (T x)).2
    exact (mem_bot _).2 (Subtype.ext (zero 0 1 (by decide) _ x.2 m))
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.range γ := ⟨_, rfl⟩
  have Gdim : finrank (ZMod p) G = k := by
    rw [hG, LinearMap.finrank_range_of_inj γinj, hk]
  have Gmiss : ∀ i, G ⊓ K i = ⊥ := by
    intro i
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨h1, h2⟩ := mem_inf.1 hy
    rw [hG] at h1
    obtain ⟨x, rfl⟩ := h1
    exact (mem_bot _).2 (miss i x h2)
  have dimq : ∀ i, finrank (ZMod p) ((K i).map G.mkQ) = k := fun i => by
    have := finrank_map_mkQ G (K i)
    rw [Gmiss i, finrank_bot, hk] at this
    omega
  -- modulo the graph the first two coincide
  have same : (K 0).map G.mkQ = (K 1).map G.mkQ := by
    refine eq_of_le_of_finrank_le ?_ (by rw [dimq, dimq])
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨-(f (T ⟨x, hx⟩) : V), neg_mem (f (T ⟨x, hx⟩)).2, ?_⟩
    rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq, hG]
    refine ⟨-⟨x, hx⟩, ?_⟩
    rw [map_neg, γv]
    change -(x + (f (T ⟨x, hx⟩) : V)) = -(f (T ⟨x, hx⟩) : V) - x
    abel
  have : Finite (V ⧸ G) := Finite.of_surjective _ (mkQ_surjective G)
  let K' : Fin 3 → Submodule (ZMod p) (V ⧸ G) := fun i => (K i).map G.mkQ
  have common : Common K' k := by
    by_cases h : K' 0 = K' 2
    · obtain ⟨W, hW⟩ := (K' 0).exists_isCompl
      have dim := finrank_add_eq_of_isCompl hW
      rw [show finrank (ZMod p) (K' 0) = k from dimq 0] at dim
      refine ⟨W, fun i => ?_, by omega⟩
      have e : K' i = K' 0 := by
        have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
        rcases three i with rfl | rfl | rfl
        exacts [rfl, same.symm, h.symm]
      rw [e, inf_comm]
      exact disjoint_iff.1 hW.disjoint
    · obtain ⟨v, v0, v2⟩ : ∃ v, v ∈ K' 0 ∧ v ∉ K' 2 := by
        by_contra hc
        exact h (eq_of_le_of_finrank_le
          (fun v hv => not_not.1 fun hn => hc ⟨v, hv, hn⟩)
          (le_of_eq ((dimq 2).trans (dimq 0).symm)))
      exact common_of_vector _ (V ⧸ G) K' k dimq rfl v 0 1 2 (by decide) v0
        (show v ∈ (K 1).map G.mkQ by rw [← same]; exact v0) v2
  obtain ⟨W', h1, h3⟩ := common
  have q := finrank_quotient_add_finrank G
  exact common_of_quotient K k G Gmiss W' h1 (by omega)

/-- **A common complement** (the core of `all:aff`). Three subspaces of dimension `k` whose pairwise
intersections have dimension at most `k - 2` have a common complement. -/
theorem common_complement (K : Fin 3 → Submodule (ZMod p) V) (k : ℕ)
    (hk : ∀ i, finrank (ZMod p) (K i) = k)
    (he : ∀ i j, i ≠ j → finrank (ZMod p) (K i ⊓ K j : Submodule (ZMod p) V) + 2 ≤ k) :
    ∃ W : Submodule (ZMod p) V, ∀ i, IsCompl W (K i) := by
  have main : Common K k := by
    by_cases h : ∃ (v : V) (i j l : Fin 3), (∀ t, t = i ∨ t = j ∨ t = l) ∧
        v ∈ K i ∧ v ∈ K j ∧ v ∉ K l
    · obtain ⟨v, i, j, l, hall, hi, hj, hl⟩ := h
      exact common_of_vector _ V K k hk rfl v i j l hall hi hj hl
    · -- all pairwise intersections are the triple intersection
      obtain ⟨I, hI⟩ : ∃ I, I = K 0 ⊓ K 1 := ⟨_, rfl⟩
      have third : ∀ i j l : Fin 3, (∀ t, t = i ∨ t = j ∨ t = l) → K i ⊓ K j ≤ K l :=
        fun i j l hall v hv => by
          obtain ⟨hi, hj⟩ := mem_inf.1 hv
          by_contra hl
          exact h ⟨v, i, j, l, hall, hi, hj, hl⟩
      have Ile : ∀ i, I ≤ K i := by
        have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
        intro i
        rcases three i with rfl | rfl | rfl
        · exact hI ▸ inf_le_left
        · exact hI ▸ inf_le_right
        · exact hI ▸ third 0 1 2 (by decide)
      have pair : ∀ i j, i ≠ j → K i ⊓ K j = I := by
        intro i j hij
        refine le_antisymm ?_ (le_inf (Ile i) (Ile j))
        have : ∀ i j : Fin 3, i ≠ j → ∃ l, (∀ t, t = i ∨ t = j ∨ t = l) := by decide
        obtain ⟨l, hl⟩ := this i j hij
        have all : ∀ t, K i ⊓ K j ≤ K t := fun t => by
          rcases hl t with rfl | rfl | rfl
          exacts [inf_le_left, inf_le_right, third i j t hl]
        rw [hI]
        exact le_inf (all 0) (all 1)
      have e2 : finrank (ZMod p) I + 2 ≤ k := hI ▸ he 0 1 (by decide)
      have : Finite (V ⧸ I) := Finite.of_surjective _ (mkQ_surjective I)
      have dimq : ∀ i, finrank (ZMod p) ((K i).map I.mkQ) + finrank (ZMod p) I = k := fun i => by
        have := finrank_map_mkQ I (K i)
        rwa [inf_eq_left.2 (Ile i), hk] at this
      have dq : Common (fun i => (K i).map I.mkQ) (k - finrank (ZMod p) I) := by
        refine common_of_disjoint _ _ (fun i => by have := dimq i; omega) (by omega)
          fun i j hij => ?_
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨⟨a, ha, e1⟩, ⟨b, hb, e3⟩⟩ := mem_inf.1 hy
        have d : a - b ∈ I := by
          rw [← Submodule.Quotient.eq, ← mkQ_apply, ← mkQ_apply, e1, e3]
        have aj : a ∈ K j := by
          have := add_mem (Ile j d) hb
          rwa [sub_add_cancel] at this
        have aI : a ∈ I := pair i j hij ▸ mem_inf.2 ⟨ha, aj⟩
        rw [mem_bot, ← e1, mkQ_apply, Quotient.mk_eq_zero]
        exact aI
      obtain ⟨W', h1, h2⟩ := dq
      -- lift through a linear section of the quotient
      obtain ⟨s, hs⟩ := I.mkQ.exists_rightInverse_of_surjective (range_mkQ I)
      have qs : ∀ y, I.mkQ (s y) = y := fun y => LinearMap.congr_fun hs y
      have sinj : Function.Injective s := Function.LeftInverse.injective qs
      refine ⟨W'.map s, fun i => ?_, ?_⟩
      · rw [eq_bot_iff]
        intro x hx
        obtain ⟨⟨y, hy, rfl⟩, hx2⟩ := mem_inf.1 hx
        have : y ∈ W' ⊓ (K i).map I.mkQ := mem_inf.2 ⟨hy, s y, hx2, qs y⟩
        rw [h1 i, mem_bot] at this
        rw [this, map_zero]
        exact zero_mem _
      · have q := finrank_quotient_add_finrank I
        rw [← (equivMapOfInjective s sinj W').finrank_eq]
        omega
  obtain ⟨W, h1, h2⟩ := main
  refine ⟨W, fun i => ⟨disjoint_iff.2 (h1 i), ?_⟩⟩
  rw [codisjoint_iff]
  apply eq_top_of_finrank_eq
  have := finrank_sup_add_finrank_inf_eq W (K i)
  rw [h1 i, finrank_bot, hk] at this
  omega

/-- **Each target once on every translate.** Let three surjective linear maps have kernels of equal
dimension `k` which meet pairwise in dimension at most `k - 2`. There is one subspace `W` such that every
translate `a + W` is mapped bijectively onto each of the three targets. -/
theorem translate_bijective {T : Fin 3 → Type u} [∀ i, AddCommGroup (T i)]
    [∀ i, Module (ZMod p) (T i)] (φ : ∀ i, V →ₗ[ZMod p] T i) (hφ : ∀ i, Function.Surjective (φ i))
    (k : ℕ) (hk : ∀ i, finrank (ZMod p) (LinearMap.ker (φ i)) = k)
    (he : ∀ i j, i ≠ j →
      finrank (ZMod p) (LinearMap.ker (φ i) ⊓ LinearMap.ker (φ j) : Submodule (ZMod p) V) + 2 ≤ k) :
    ∃ W : Submodule (ZMod p) V, ∀ (a : V) (i : Fin 3),
      Function.Bijective fun w : W => φ i (a + (w : V)) := by
  obtain ⟨W, hW⟩ := common_complement (fun i => LinearMap.ker (φ i)) k hk he
  refine ⟨W, fun a i => ⟨fun x y h => ?_, fun t => ?_⟩⟩
  · simp only [map_add, add_right_inj] at h
    have : (x : V) - y ∈ W ⊓ LinearMap.ker (φ i) :=
      mem_inf.2 ⟨sub_mem x.2 y.2, by rw [LinearMap.mem_ker, map_sub, h, sub_self]⟩
    rw [(hW i).inf_eq_bot, mem_bot, sub_eq_zero] at this
    exact Subtype.ext this
  · obtain ⟨v, hv⟩ := hφ i (t - φ i a)
    have : v ∈ W ⊔ LinearMap.ker (φ i) := (hW i).sup_eq_top ▸ mem_top
    obtain ⟨w, hw, z, hz, e⟩ := mem_sup.1 this
    refine ⟨⟨w, hw⟩, ?_⟩
    have hz' : φ i z = 0 := hz
    have : φ i w = t - φ i a := by rw [← hv, ← e, map_add, hz', add_zero]
    change φ i (a + w) = t
    rw [map_add, this]
    abel

/-- Two independent functionals take every pair of values. -/
theorem surjective_two {Q : Type u} [AddCommGroup Q] [Module (ZMod p) Q] (f g : Q →ₗ[ZMod p] ZMod p)
    (h : ∀ a b : ZMod p, (∀ x, a * f x + b * g x = 0) → a = 0 ∧ b = 0) (c d : ZMod p) :
    ∃ x, f x = c ∧ g x = d := by
  obtain ⟨x, hx⟩ := Division.surjective_pair (p := p) (U := Multiplicative Q)
    f.toAddMonoidHom.toMultiplicative g.toAddMonoidHom.toMultiplicative
    (fun a b hab => h a b fun x => hab (Multiplicative.ofAdd x)) c d
  exact ⟨x.toAdd, hx⟩

/-- **Covering the halves modulo `D`** (`all:aff`, the dimension count). Vertex `v` has a shift space
`Q v` of dimension `n` with independent readings `fst v`, `snd v`; edge `k` reads
`fst k x + snd (k + 1) y` and has a subspace `D k` of dimension `d` of pairs of reading zero, whose
part `{y | (0, y) ∈ D k}` has dimension at most `e`, with `e + 4 ≤ n` (the other
one-sided part is not needed). Then there is a subspace `W` of vertex shifts
of reading zero such that, from any shifts `a`, the `a + w` meet every class modulo `D k` with the reading
of `a` exactly once, on all three edges at once. -/
theorem edge_cover {Q : Fin 3 → Type u} [∀ v, AddCommGroup (Q v)] [∀ v, Module (ZMod p) (Q v)]
    [∀ v, Finite (Q v)] (fst snd : ∀ v, Q v →ₗ[ZMod p] ZMod p)
    (hind : ∀ v, ∀ a b : ZMod p, (∀ x, a * fst v x + b * snd v x = 0) → a = 0 ∧ b = 0)
    (n d e : ℕ) (hn : ∀ v, finrank (ZMod p) (Q v) = n) (hen : e + 4 ≤ n)
    (D : ∀ k : Fin 3, Submodule (ZMod p) (Q k × Q (k + 1)))
    (hD : ∀ k, ∀ q ∈ D k, fst k q.1 + snd (k + 1) q.2 = 0) (hd : ∀ k, finrank (ZMod p) (D k) = d)
    (e2 : ∀ k, finrank (ZMod p) ((D k).comap (LinearMap.inr (ZMod p) (Q k) (Q (k + 1)))) ≤ e) :
    ∃ W : Submodule (ZMod p) (∀ v, Q v),
      (∀ w ∈ W, ∀ k, fst k (w k) + snd (k + 1) (w (k + 1)) = 0) ∧
      ∀ (a : ∀ v, Q v) (k : Fin 3) (q : Q k × Q (k + 1)),
        fst k q.1 + snd (k + 1) q.2 = fst k (a k) + snd (k + 1) (a (k + 1)) →
          ∃! w : W, q - (a k + w.1 k, a (k + 1) + w.1 (k + 1)) ∈ D k := by
  have three : ∀ k v : Fin 3, v = k ∨ v = k + 1 ∨ v = k + 2 := by decide
  have s3 : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k := by decide
  -- the reading of an edge
  obtain ⟨R, hR⟩ : ∃ R : ∀ k : Fin 3, (Q k × Q (k + 1)) →ₗ[ZMod p] ZMod p,
      ∀ k q, R k q = fst k q.1 + snd (k + 1) q.2 :=
    ⟨fun k => (fst k).coprod (snd (k + 1)), fun _ _ => rfl⟩
  let eqs : (∀ v, Q v) →ₗ[ZMod p] (Fin 3 → ZMod p) :=
    LinearMap.pi fun k => fst k ∘ₗ LinearMap.proj k + snd (k + 1) ∘ₗ LinearMap.proj (k + 1)
  have eqs_apply : ∀ s k, eqs s k = fst k (s k) + snd (k + 1) (s (k + 1)) := fun _ _ => rfl
  have eqs_surj : Function.Surjective eqs := by
    intro c
    have : ∀ v : Fin 3, ∃ x : Q v, fst v x = c v ∧ snd v x = 0 := fun v =>
      surjective_two (fst v) (snd v) (hind v) _ _
    choose x h1 h2 using this
    exact ⟨x, funext fun k => by rw [eqs_apply, h1, h2, add_zero]⟩
  obtain ⟨V, hV⟩ : ∃ V, V = LinearMap.ker eqs := ⟨_, rfl⟩
  have memV : ∀ s, s ∈ V ↔ ∀ k, fst k (s k) + snd (k + 1) (s (k + 1)) = 0 := fun s => by
    rw [hV, LinearMap.mem_ker, funext_iff]
    exact Iff.rfl
  have Vdim : finrank (ZMod p) V + 3 = 3 * n := by
    have h := LinearMap.finrank_range_add_finrank_ker eqs
    rw [LinearMap.range_eq_top.2 eqs_surj, finrank_top, finrank_pi, finrank_pi_fintype,
      Fin.sum_univ_three, hn, hn, hn, Fintype.card_fin] at h
    rw [hV]
    omega
  -- the edge halves of reading zero
  have DR : ∀ k, D k ≤ LinearMap.ker (R k) := fun k q hq =>
    LinearMap.mem_ker.2 ((hR k q).trans (hD k q hq))
  have Rdim : ∀ k, finrank (ZMod p) (LinearMap.ker (R k)) + 1 = 2 * n := by
    intro k
    have h := LinearMap.finrank_range_add_finrank_ker (R k)
    have surj : Function.Surjective (R k) := fun c => by
      obtain ⟨x, h1, -⟩ := surjective_two (fst k) (snd k) (hind k) c 0
      exact ⟨(x, 0), by rw [hR, h1, map_zero, add_zero]⟩
    rw [LinearMap.range_eq_top.2 surj, finrank_top, finrank_self, finrank_prod, hn, hn] at h
    omega
  let ends : ∀ k, V →ₗ[ZMod p] LinearMap.ker (R k) := fun k =>
    LinearMap.codRestrict _ ((LinearMap.prod (LinearMap.proj k) (LinearMap.proj (k + 1))) ∘ₗ
      V.subtype) fun s => LinearMap.mem_ker.2 ((hR k _).trans ((memV _).1 s.2 k))
  have ends_val : ∀ k (s : V), ((ends k s : LinearMap.ker (R k)) : Q k × Q (k + 1)) =
      (s.1 k, s.1 (k + 1)) := fun _ _ => rfl
  have ends_surj : ∀ k, Function.Surjective (ends k) := by
    rintro k ⟨⟨x, y⟩, hxy⟩
    rw [LinearMap.mem_ker, hR] at hxy
    change fst k x + snd (k + 1) y = 0 at hxy
    obtain ⟨z, z1, z2⟩ := surjective_two (fst (k + 2)) (snd (k + 2)) (hind (k + 2))
      (-(snd k x)) (-(fst (k + 1) y))
    obtain ⟨s, h0, h1, h2⟩ : ∃ s : ∀ v, Q v, s k = x ∧ s (k + 1) = y ∧ s (k + 2) = z := by
      fin_cases k
      · exact ⟨Fin.cons x (Fin.cons y (Fin.cons z finZeroElim)), rfl, rfl, rfl⟩
      · exact ⟨Fin.cons z (Fin.cons x (Fin.cons y finZeroElim)), rfl, rfl, rfl⟩
      · exact ⟨Fin.cons y (Fin.cons z (Fin.cons x finZeroElim)), rfl, rfl, rfl⟩
    have sV : s ∈ V := by
      rw [memV]
      have at1 : fst (k + 1) (s (k + 1)) + snd (k + 1 + 1) (s (k + 1 + 1)) = 0 := by
        rw [(s3 k).1, h1, h2, z2, add_neg_cancel]
      have at2 : fst (k + 2) (s (k + 2)) + snd (k + 2 + 1) (s (k + 2 + 1)) = 0 := by
        rw [(s3 k).2, h0, h2, z1, neg_add_cancel]
      intro j
      rcases three k j with rfl | rfl | rfl
      · rw [h0, h1]
        exact hxy
      · exact at1
      · exact at2
    refine ⟨⟨s, sV⟩, Subtype.ext ?_⟩
    rw [ends_val]
    exact Prod.ext h0 h1
  -- the shifts whose two ends on the edge `k` lie in `D k`
  obtain ⟨K, kerφ⟩ : ∃ K : Fin 3 → Submodule (ZMod p) V,
      ∀ k (s : V), s ∈ K k ↔ (s.1 k, s.1 (k + 1)) ∈ D k :=
    ⟨fun k => (D k).comap ((LinearMap.ker (R k)).subtype ∘ₗ ends k), fun _ _ => Iff.rfl⟩
  have kerdim : ∀ k, finrank (ZMod p) (K k) + 2 = n + d := by
    intro k
    -- `K k` contains the kernel of the edge map, with quotient `D k`
    have h1 := LinearMap.finrank_range_add_finrank_ker (ends k)
    rw [LinearMap.range_eq_top.2 (ends_surj k), finrank_top] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker (K := ZMod p) (V := K k)
      (V₂ := LinearMap.ker (R k)) ((ends k).domRestrict (K k))
    have r : finrank (ZMod p) (LinearMap.range ((ends k).domRestrict (K k))) = d := by
      have e : (LinearMap.range ((ends k).domRestrict (K k))).map (LinearMap.ker (R k)).subtype
          = D k := by
        apply le_antisymm
        · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
          exact (kerφ k s.1).1 s.2
        · intro q hq
          obtain ⟨s, hs⟩ := ends_surj k ⟨q, DR k hq⟩
          have v : (s.1 k, s.1 (k + 1)) = q := congrArg Subtype.val hs
          exact ⟨_, ⟨⟨s, (kerφ k s).2 (v ▸ hq)⟩, rfl⟩, v⟩
      rw [← hd k, ← e]
      exact (finrank_map_subtype_eq _ _).symm
    have n' : finrank (ZMod p) (LinearMap.ker ((ends k).domRestrict (K k))) =
        finrank (ZMod p) (LinearMap.ker (ends k)) := by
      have le : LinearMap.ker (ends k) ≤ K k := fun s hs => by
        have v : (s.1 k, s.1 (k + 1)) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hs)
        exact (kerφ k s).2 (v ▸ zero_mem _)
      rw [LinearMap.ker_domRestrict]
      exact (comapSubtypeEquivOfLe le).finrank_eq
    rw [r, n'] at h2
    have := Rdim k
    omega
  have adj : ∀ k : Fin 3, finrank (ZMod p)
      (K k ⊓ K (k + 1) : Submodule (ZMod p) V) ≤ d + e := by
    intro k
    obtain ⟨M, hM⟩ : ∃ M, M = K k ⊓ K (k + 1) := ⟨_, rfl⟩
    rw [← hM]
    let ρ : M →ₗ[ZMod p] D k := LinearMap.codRestrict _
      ((LinearMap.prod (LinearMap.proj k) (LinearMap.proj (k + 1))) ∘ₗ V.subtype ∘ₗ M.subtype)
      fun s => (kerφ k s.1).1 (mem_inf.1 (hM.le s.2)).1
    let τ : LinearMap.ker ρ →ₗ[ZMod p]
        (D (k + 1)).comap (LinearMap.inr (ZMod p) (Q (k + 1)) (Q (k + 1 + 1))) :=
      LinearMap.codRestrict _ (LinearMap.proj (k + 1 + 1) ∘ₗ V.subtype ∘ₗ M.subtype ∘ₗ
        (LinearMap.ker ρ).subtype) fun s => by
        have h0 : (s.1.1.1 k, s.1.1.1 (k + 1)) = (0 : Q k × Q (k + 1)) :=
          congrArg Subtype.val (LinearMap.mem_ker.1 s.2)
        have h1 := (kerφ (k + 1) s.1.1).1 (mem_inf.1 (hM.le s.1.2)).2
        rw [(Prod.mk.inj h0).2] at h1
        exact h1
    have τinj : Function.Injective τ := by
      intro x y h
      have zx : ∀ x : LinearMap.ker ρ, x.1.1.1 k = 0 ∧ x.1.1.1 (k + 1) = 0 := fun x =>
        Prod.mk.inj (congrArg Subtype.val (LinearMap.mem_ker.1 x.2) :
          (x.1.1.1 k, x.1.1.1 (k + 1)) = (0 : Q k × Q (k + 1)))
      have h2 : x.1.1.1 (k + 1 + 1) = y.1.1.1 (k + 1 + 1) := congrArg Subtype.val h
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext v
      rcases three k v with rfl | rfl | rfl
      · rw [(zx x).1, (zx y).1]
      · rw [(zx x).2, (zx y).2]
      · rw [(s3 k).1] at h2
        exact h2
    have a := LinearMap.finrank_range_add_finrank_ker (K := ZMod p) (V := M) (V₂ := D k) ρ
    have b := finrank_le (LinearMap.range ρ)
    have c := LinearMap.finrank_le_finrank_of_injective τinj
    have := e2 (k + 1)
    rw [hd] at b
    omega
  obtain ⟨m, hm⟩ : ∃ m, n + d = m + 2 := ⟨n + d - 2, by omega⟩
  obtain ⟨W, hW⟩ := common_complement K m (fun k => by have := kerdim k; omega) fun i j hij => by
    have : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide
    rcases this i j hij with rfl | rfl
    · have := adj i
      omega
    · have := adj j
      rw [inf_comm]
      omega
  refine ⟨W.map V.subtype, ?_, fun a k q hq => ?_⟩
  · rintro _ ⟨w, -, rfl⟩ k
    exact (memV _).1 w.2 k
  · have mem : q - (a k, a (k + 1)) ∈ LinearMap.ker (R k) := by
      rw [LinearMap.mem_ker, hR]
      change fst k (q.1 - a k) + snd (k + 1) (q.2 - a (k + 1)) = 0
      rw [map_sub, map_sub, sub_add_sub_comm, hq, sub_self]
    have split : ∀ w : V, q - (a k + w.1 k, a (k + 1) + w.1 (k + 1)) =
        (q - (a k, a (k + 1))) - (w.1 k, w.1 (k + 1)) := fun w => by
      rw [sub_sub, Prod.mk_add_mk]
    obtain ⟨v, hv⟩ := ends_surj k ⟨_, mem⟩
    have v' : (v.1 k, v.1 (k + 1)) = q - (a k, a (k + 1)) := congrArg Subtype.val hv
    have vm : v ∈ W ⊔ K k := (hW k).sup_eq_top ▸ mem_top
    obtain ⟨w, hw, z, hz, e⟩ := mem_sup.1 vm
    have good : q - (a k + w.1 k, a (k + 1) + w.1 (k + 1)) ∈ D k := by
      have e' : (w.1 k, w.1 (k + 1)) + (z.1 k, z.1 (k + 1)) = (v.1 k, v.1 (k + 1)) := by
        rw [← e]
        rfl
      rw [split, ← v', ← e', add_sub_cancel_left]
      exact (kerφ k z).1 hz
    refine ⟨⟨V.subtype w, mem_map_of_mem hw⟩, good, ?_⟩
    rintro ⟨_, u, hu, rfl⟩ h
    change q - (a k + u.1 k, a (k + 1) + u.1 (k + 1)) ∈ D k at h
    have d0 : u - w ∈ W ⊓ K k := by
      refine mem_inf.2 ⟨sub_mem hu hw, (kerφ k _).2 ?_⟩
      have := sub_mem good h
      rw [split, split, sub_sub_sub_cancel_left] at this
      exact this
    rw [(hW k).inf_eq_bot, mem_bot, sub_eq_zero] at d0
    subst d0
    rfl

end Affine

end HPA

end
