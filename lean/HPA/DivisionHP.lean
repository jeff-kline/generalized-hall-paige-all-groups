-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Division
public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.Sylow

/-! # `all:divide` with the hypothesis of the paper

`Division.divide` asks for a complete mapping on a cell stabilizer `S` or on `S × C_m`. The paper asks
that the common kernels of the readings have complete mappings. Here the second is shown to imply the
first, assuming the sufficiency direction of the Hall–Paige theorem (`HallPaige`), which is a published
theorem that is not formalized here. The necessity of a noncyclic (or trivial) Sylow `2`-subgroup is
proved here. -/

@[expose] public section

universe u

namespace HPA

open HPT

namespace Division

/-- The sufficiency direction of the Hall–Paige theorem (Wilcox, Evans, Bray). -/
def HallPaige : Prop :=
  ∀ (N : Type u) [Group N] [Finite N], (∀ P : Sylow 2 N, IsCyclic P → Nat.card P = 1) →
    HasCompleteMapping N

/-- A finite group of even order with a cyclic Sylow `2`-subgroup has no complete mapping. -/
theorem not_hasCompleteMapping_of_cyclic {K : Type u} [Group K] [Finite K] (P : Sylow 2 K)
    (hP : IsCyclic P) (h2 : 2 ∣ Nat.card K) : ¬ HasCompleteMapping K := by
  classical
  rintro ⟨θ, hθ, hη⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmin : (2 : ℕ) = (Nat.card K).minFac := ((Nat.minFac_eq_two_iff _).2 h2).symm
  let φ : K →* P := MonoidHom.transferSylow (P : Sylow 2 K) (hP.normalizer_le_centralizer hmin.symm)
  have comp : φ.ker.IsComplement' (P : Subgroup K) := hP.isComplement' hmin.symm
  have : IsMulCommutative P := hP.isMulCommutative
  let : CommGroup P := { (inferInstance : Group P) with mul_comm := fun a b => mul_comm' a b }
  have := Fintype.ofFinite K
  have := Fintype.ofFinite P
  -- the product of the images of all elements is trivial
  have prod1 : ∏ x, φ x = 1 := by
    have e : ∏ x, φ (θ x) = ∏ x, φ x := Fintype.prod_bijective θ hθ _ _ fun _ => rfl
    have e' : ∏ x, φ (x⁻¹ * θ x) = ∏ x, φ x :=
      Fintype.prod_bijective _ hη _ _ fun _ => rfl
    have : ∏ x, φ (x⁻¹ * θ x) = (∏ x, φ x)⁻¹ * ∏ x, φ (θ x) := by
      simp only [map_mul, map_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [e', e, inv_mul_cancel] at this
    exact this
  -- `φ` is surjective with fibres of odd size
  have surj : Function.Surjective φ := by
    have card : Nat.card φ.range = Nat.card P := by
      have h1 := φ.ker.card_mul_index
      rw [Subgroup.index_ker] at h1
      have h3 := comp.card_mul_card
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h3.symm)
    exact MonoidHom.range_eq_top.1 (Subgroup.eq_top_of_card_eq _ card)
  have fib : ∏ x, φ x = (∏ y : P, y) ^ Nat.card φ.ker := by
    have same : ∀ y : P, (Finset.univ.filter fun x => φ x = y).card = Nat.card φ.ker := by
      intro y
      obtain ⟨x0, hx0⟩ := surj y
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun x => ⟨x0⁻¹ * x.1, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hx0, x.2, inv_mul_cancel]⟩
          invFun := fun k => ⟨x0 * k.1, by rw [map_mul, hx0, MonoidHom.mem_ker.1 k.2, mul_one]⟩
          left_inv := fun x => Subtype.ext (mul_inv_cancel_left _ _)
          right_inv := fun k => Subtype.ext (inv_mul_cancel_left _ _) }
    rw [← Finset.prod_fiberwise' Finset.univ φ (fun y => y), ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Finset.prod_const, same]
  have odd : ¬ 2 ∣ Nat.card φ.ker := by
    have h3 := comp.card_mul_card
    have : Nat.card φ.ker = (P : Subgroup K).index := by
      have h4 := (P : Subgroup K).card_mul_index
      refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (P : Subgroup K))) ?_
      rw [h3, ← h4, mul_comm]
    rw [this]
    exact P.not_dvd_index
  have evenP : 2 ∣ Nat.card P := P.dvd_card_of_dvd_card h2
  -- the product of all elements of a cyclic group of even order is the element of order two
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := P) 2 evenP
  have prodP : (∏ y : P, y) = t := by
    have inv : (∏ y ∈ Finset.univ.filter (fun y : P => y⁻¹ = y), y) = ∏ y : P, y := by
      have := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun y : P => y⁻¹ = y) (fun y => y)
      have rest : ∏ y ∈ Finset.univ.filter (fun y : P => ¬ y⁻¹ = y), y = 1 := by
        refine Finset.prod_involution (fun y _ => y⁻¹) (fun y _ => mul_inv_cancel y)
          (fun y hy _ => (Finset.mem_filter.1 hy).2) (fun y hy => ?_) (fun y _ => inv_inv y)
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.1 hy).2 ?_⟩
        rw [inv_inv] at h
        exact h.symm
      rw [rest, mul_one] at this
      exact this
    have two : Finset.univ.filter (fun y : P => y⁻¹ = y) = {1, t} := by
      have t1 : t ≠ 1 := fun h => by
        rw [h, orderOf_one] at ht
        omega
      have tinv : t⁻¹ = t := by
        refine inv_eq_of_mul_eq_one_left ?_
        rw [← sq]
        exact (congrArg (fun k => t ^ k) ht).symm.trans (pow_orderOf_eq_one t)
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hy
        by_cases y1 : y = 1
        · exact Or.inl y1
        refine Or.inr ?_
        have oy : orderOf y = 2 := by
          refine orderOf_eq_prime ?_ y1
          rw [sq]
          nth_rw 1 [← hy]
          exact inv_mul_cancel y
        have one := IsCyclic.card_orderOf_eq_totient (α := P) (d := 2)
          (by rw [← Nat.card_eq_fintype_card]; exact evenP)
        rw [Nat.totient_two] at one
        obtain ⟨z, hz⟩ := Finset.card_eq_one.1 one
        have a : y ∈ ({z} : Finset P) := hz ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, oy⟩
        have b : t ∈ ({z} : Finset P) := hz ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩
        rw [Finset.mem_singleton] at a b
        rw [a, b]
      · rintro (rfl | rfl)
        exacts [inv_one, tinv]
    have t1 : (1 : P) ≠ t := fun h => by
      rw [← h, orderOf_one] at ht
      omega
    rw [← inv, two, Finset.prod_pair t1, one_mul]
  have : t ^ Nat.card φ.ker = 1 := by rw [← prodP, ← fib, prod1]
  exact odd (ht.symm.dvd.trans (orderOf_dvd_of_pow_eq_one this))

/-- If `S` embeds in a group `K` with a complete mapping, then `S` or `S × C_{|K|/|S|}` has one. -/
theorem complete_of_embedding (hHP : HallPaige.{u}) {S K : Type u} [Group S] [Group K] [Finite S]
    [Finite K] (ι : S →* K) (hι : Function.Injective ι) (hK : HasCompleteMapping K) :
    HasCompleteMapping S ∨
      HasCompleteMapping (S × Multiplicative (ZMod (Nat.card K / Nat.card S))) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hS : ∀ P : Sylow 2 S, IsCyclic P → Nat.card P = 1
  · exact Or.inl (hHP S hS)
  simp only [not_forall] at hS
  obtain ⟨P, hP, hP1⟩ := hS
  have dS : Nat.card S ∣ Nat.card K := Subgroup.card_dvd_of_injective ι hι
  set m := Nat.card K / Nat.card S with hm
  have mK : m * Nat.card S = Nat.card K := Nat.div_mul_cancel dS
  have m0 : m ≠ 0 := fun h => by
    rw [h, zero_mul] at mK
    exact Nat.card_pos.ne' mK.symm
  have : NeZero m := ⟨m0⟩
  have evenS : 2 ∣ Nat.card S := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 P.isPGroup
    have n0 : n ≠ 0 := fun h => hP1 (by rw [hn, h, pow_zero])
    exact (dvd_pow_self 2 n0).trans (hn ▸ Subgroup.card_subgroup_dvd_card _)
  by_cases hm2 : 2 ∣ m
  · refine Or.inr (hHP _ fun Q hQ => ?_)
    -- two commuting involutions cannot lie in a cyclic group
    exfalso
    obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := S) 2 evenS
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := Multiplicative (ZMod m)) 2 (by
      rw [show Nat.card (Multiplicative (ZMod m)) = m from Nat.card_zmod m]
      exact hm2)
    have s2 : s ^ 2 = 1 := by rw [← hs, pow_orderOf_eq_one]
    have c2 : c ^ 2 = 1 := by rw [← hc, pow_orderOf_eq_one]
    let a : S × Multiplicative (ZMod m) := (s, 1)
    let b : S × Multiplicative (ZMod m) := (1, c)
    have s1 : s ≠ 1 := fun h => by
      rw [h, orderOf_one] at hs
      omega
    have c1 : c ≠ 1 := fun h => by
      rw [h, orderOf_one] at hc
      omega
    have ab : Commute a b := by
      change a * b = b * a
      exact Prod.ext (by simp [a, b]) (by simp [a, b])
    let V : Subgroup (S × Multiplicative (ZMod m)) :=
      (Subgroup.zpowers s).prod (Subgroup.zpowers c)
    have V2 : IsPGroup 2 V := by
      refine IsPGroup.of_card (n := 2) ?_
      rw [show Nat.card V = Nat.card (Subgroup.zpowers s) * Nat.card (Subgroup.zpowers c) from
        (Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv).trans (Nat.card_prod _ _),
        Nat.card_zpowers, Nat.card_zpowers, hs, hc]
      norm_num
    obtain ⟨Q', hQ'⟩ := V2.exists_le_sylow
    have cyc : IsCyclic Q' := by
      obtain ⟨g, hg⟩ := Sylow.isPretransitive_of_finite.exists_smul_eq Q Q'
      exact isCyclic_of_surjective (Sylow.equivSMul Q g |>.trans (MulEquiv.subgroupCongr
        (congrArg Sylow.toSubgroup hg))) (MulEquiv.surjective _)
    have aQ : a ∈ (Q' : Subgroup _) := hQ' ⟨Subgroup.mem_zpowers s, one_mem _⟩
    have bQ : b ∈ (Q' : Subgroup _) := hQ' ⟨one_mem _, Subgroup.mem_zpowers c⟩
    have := Fintype.ofFinite Q'
    have oa : orderOf (⟨a, aQ⟩ : Q') = 2 := by
      rw [Subgroup.orderOf_mk]
      exact orderOf_eq_prime (Prod.ext s2 (one_pow _)) fun h => s1 (congrArg Prod.fst h)
    have ob : orderOf (⟨b, bQ⟩ : Q') = 2 := by
      rw [Subgroup.orderOf_mk]
      exact orderOf_eq_prime (Prod.ext (one_pow _) c2) fun h => c1 (congrArg Prod.snd h)
    have one := IsCyclic.card_orderOf_eq_totient (α := Q') (d := 2)
      (oa.symm.dvd.trans orderOf_dvd_card)
    rw [Nat.totient_two] at one
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 one
    have x : (⟨a, aQ⟩ : Q') ∈ ({z} : Finset Q') := hz ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, oa⟩
    have y : (⟨b, bQ⟩ : Q') ∈ ({z} : Finset Q') := hz ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, ob⟩
    rw [Finset.mem_singleton] at x y
    have := congrArg (fun w : Q' => (w : S × Multiplicative (ZMod m)).1) (x.trans y.symm)
    exact s1 this
  · -- `m` odd: a Sylow subgroup of `S` is one of `K`
    exfalso
    have PK : IsPGroup 2 ((P : Subgroup S).map ι) := P.isPGroup.map ι
    obtain ⟨Q, hQ⟩ := PK.exists_le_sylow
    have card : Nat.card Q = Nat.card P := by
      have : Nat.card K = m * Nat.card S := mK.symm
      rw [Q.card_eq_multiplicity, P.card_eq_multiplicity, this,
        Nat.factorization_mul m0 Nat.card_pos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hm2, zero_add]
    have eq : (P : Subgroup S).map ι = Q :=
      Subgroup.eq_of_le_of_card_ge hQ (le_of_eq (by
        rw [card]
        exact (Nat.card_congr ((P : Subgroup S).equivMapOfInjective ι hι).toEquiv)))
    have cyc : IsCyclic Q :=
      isCyclic_of_surjective (((P : Subgroup S).equivMapOfInjective ι hι).trans
        (MulEquiv.subgroupCongr eq)) (MulEquiv.surjective _)
    exact not_hasCompleteMapping_of_cyclic Q cyc (evenS.trans dS) hK

/-- **`all:divide` with the paper's hypothesis**, assuming Hall–Paige: in every row either all cells are
free or the common kernels of any two independent readings at the vertex `1` have complete mappings.
Otherwise as `Division.divide`. -/
theorem divide_of_hallPaige (hHP : HallPaige.{u}) {p : ℕ} [Fact p.Prime] {Row Cell : Type u}
    [Finite Row] [Finite Cell] (c : Row → Fin 3 → Cell) (A B : Cell → Type u) [∀ x, Group (A x)]
    [∀ x, Group (B x)] [∀ x, Finite (A x)] [∀ x, Finite (B x)] (U : Row → Fin 3 → Type u)
    [∀ r v, Group (U r v)] [∀ r v, Finite (U r v)]
    (a : ∀ r k, U r k ≃* A (c r k)) (b : ∀ r k, U r (k + 1) ≃* B (c r k))
    (S : ∀ x, Subgroup (A x × B x)) (hocc : ∀ x, Nat.card {t : Row × Fin 3 // c t.1 t.2 = x} = p)
    (hS1 : ∀ x, ∀ q ∈ S x, q.1 = 1 → q.2 = 1) (hS2 : ∀ x, ∀ q ∈ S x, q.2 = 1 → q.1 = 1)
    (hU : ∀ r v, Nat.card (U r v) = Nat.card (U r 0))
    (hs : ∀ r k, Nat.card (S (c r k)) = Nat.card (S (c r 0)))
    (hfA : ∀ x, ∃ g h : A x →* M p, Indep g h ∧ (∀ q ∈ S x, g q.1 = 1) ∧ ∀ q ∈ S x, h q.1 = 1)
    (hfB : ∀ x, ∃ g h : B x →* M p, Indep g h ∧ (∀ q ∈ S x, g q.2 = 1) ∧ ∀ q ∈ S x, h q.2 = 1)
    (hsame : ∀ r k (f : U r (k + 1) →* M p),
      (∀ q ∈ S (c r (k + 1)), f ((a r (k + 1)).symm q.1) = 1) ↔
        ∀ q ∈ S (c r k), f ((b r k).symm q.2) = 1)
    (hD : ∀ r, (∀ k, S (c r k) = ⊥) ∨ ∀ f g : U r 1 →* M p, Indep f g →
      HasCompleteMapping (f.ker ⊓ g.ker : Subgroup (U r 1))) :
    ∃ (R : Type u) (_ : Finite R) (row : R → Row) (u : (t : R) → ∀ v, U (row t) v),
      Function.Bijective (fun z : R × Fin 3 => (⟨c (row z.1) z.2,
        QuotientGroup.mk (a (row z.1) z.2 (u z.1 z.2), b (row z.1) z.2 (u z.1 (z.2 + 1)))⟩ :
          Σ x, (A x × B x) ⧸ S x)) := by
  refine divide c A B U a b S hocc hS1 hS2 hU hs hfA hfB hsame fun r => ?_
  rcases hD r with free | hK
  · exact Or.inl free
  refine Or.inr ⟨1, ?_⟩
  obtain ⟨g, h, ind, kg, kh⟩ := hfA (c r 1)
  let f1 : U r 1 →* M p := g.comp (a r 1 : U r 1 →* A (c r 1))
  let f2 : U r 1 →* M p := h.comp (a r 1 : U r 1 →* A (c r 1))
  have ind' : Indep f1 f2 := by
    intro x y hxy
    refine ind x y fun z => ?_
    have := hxy ((a r 1).symm z)
    change x * (g (a r 1 ((a r 1).symm z))).toAdd + y * (h (a r 1 ((a r 1).symm z))).toAdd = 0 at this
    have e : a r 1 ((a r 1).symm z) = z := MulEquiv.apply_symm_apply _ _
    rwa [e] at this
  have mem : ∀ q : S (c r 1), (a r 1).symm (q : A (c r 1) × B (c r 1)).1 ∈
      (f1.ker ⊓ f2.ker : Subgroup (U r 1)) := by
    intro q
    refine ⟨?_, ?_⟩
    · change g (a r 1 ((a r 1).symm _)) = 1
      rw [MulEquiv.apply_symm_apply]
      exact kg _ q.2
    · change h (a r 1 ((a r 1).symm _)) = 1
      rw [MulEquiv.apply_symm_apply]
      exact kh _ q.2
  let ι : S (c r 1) →* (f1.ker ⊓ f2.ker : Subgroup (U r 1)) :=
    ((((a r 1).symm : A (c r 1) →* U r 1).comp (MonoidHom.fst _ _)).comp
      (S (c r 1)).subtype).codRestrict _ mem
  have inj : Function.Injective ι := by
    intro q q' e
    have e1 : (q : A (c r 1) × B (c r 1)).1 = (q' : A (c r 1) × B (c r 1)).1 :=
      (a r 1).symm.injective (congrArg Subtype.val e)
    have m : (q : A (c r 1) × B (c r 1))⁻¹ * q' ∈ S (c r 1) := mul_mem (inv_mem q.2) q'.2
    have := hS1 _ _ m (by
      change (q : A (c r 1) × B (c r 1)).1⁻¹ * (q' : A (c r 1) × B (c r 1)).1 = 1
      rw [e1, inv_mul_cancel])
    exact Subtype.ext (Prod.ext e1 (inv_mul_eq_one.1 this))
  have card : Nat.card (f1.ker ⊓ f2.ker : Subgroup (U r 1)) = Nat.card (U r 0) / p ^ 2 := by
    rw [card_common_kernel _ _ ind', hU r 1]
  have := complete_of_embedding hHP ι inj (hK f1 f2 ind')
  rwa [card, hs r 1] at this

end Division

end HPA

end
