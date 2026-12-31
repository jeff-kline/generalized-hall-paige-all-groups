-- SPDX-License-Identifier: GPL-3.0-only
module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Subgroup.Simple

/-! # Two facts about powers of a nonabelian finite simple group

* `aut_pi`: if every automorphism of `S` is inner, every automorphism of `S ^ d` is a permutation of the
  factors followed by an inner automorphism.
* `mult_pi`: if every perfect central extension of `S` with cyclic `2`-group kernel is trivial, the same
  holds for `S ^ d`. -/

@[expose] public section

namespace HPA

namespace PowerFacts

open Subgroup
open scoped commutatorElement

variable {S : Type} [Group S]

/-- Homomorphisms on a finite product agreeing on every factor are equal. -/
theorem hom_ext {d : Nat} {A : Fin d → Type} [∀ i, Group (A i)] {B : Type} [Group B]
    (f g : (∀ i, A i) →* B) (h : ∀ i x, f (Pi.mulSingle i x) = g (Pi.mulSingle i x)) : f = g :=
  MonoidHom.ext fun x => Subgroup.pi_mem_of_mulSingle_mem (H := f.eqLocus g) x fun i => h i (x i)

theorem center_trivial [IsSimpleGroup S] (hab : ∃ a b : S, a * b ≠ b * a) (z : S)
    (h : ∀ x : S, z * x = x * z) : z = 1 := by
  have hz : z ∈ center S := mem_center_iff.2 fun x => (h x).symm
  rcases (inferInstance : (center S).Normal).eq_bot_or_eq_top with e | e
  · rwa [e, mem_bot] at hz
  · obtain ⟨a, b, hne⟩ := hab
    have : a ∈ center S := e ▸ mem_top a
    exact absurd (mem_center_iff.1 this b).symm hne

theorem perfect [IsSimpleGroup S] (hab : ∃ a b : S, a * b ≠ b * a) :
    ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ = ⊤ := by
  refine (inferInstance : ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆.Normal).eq_bot_or_eq_top.resolve_left
    fun h => ?_
  obtain ⟨a, b, hne⟩ := hab
  have m := commutator_mem_commutator (mem_top a) (mem_top b)
  rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at m
  exact hne m

/-- **Automorphisms of a power.** -/
theorem aut_pi [IsSimpleGroup S] [Finite S] (hab : ∃ a b : S, a * b ≠ b * a)
    (hInn : ∀ f : MulAut S, ∃ g : S, ∀ x, f x = g * x * g⁻¹) (d : Nat) (f : MulAut (Fin d → S)) :
    ∃ (g : Fin d → S) (s : Equiv.Perm (Fin d)), ∀ x, f x = g * (fun j => x (s.symm j)) * g⁻¹ := by
  have : Nontrivial S := by
    obtain ⟨a, b, h⟩ := hab
    exact ⟨⟨a * b, b * a, h⟩⟩
  let m : Fin d → S →* (Fin d → S) := fun i =>
    f.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : Fin d => S) i)
  have m_apply : ∀ i a, m i a = f (Pi.mulSingle i a) := fun _ _ => rfl
  have m_inj : ∀ i, Function.Injective (m i) := fun i a b e =>
    Pi.mulSingle_injective i (f.injective e)
  let pm : Fin d → Fin d → S →* S := fun i j => (Pi.evalMonoidHom (fun _ => S) j).comp (m i)
  have pm_apply : ∀ i j a, pm i j a = m i a j := fun _ _ _ => rfl
  have dich : ∀ i j, (∀ a, m i a j = 1) ∨ Function.Injective (pm i j) := by
    intro i j
    rcases (inferInstance : (pm i j).ker.Normal).eq_bot_or_eq_top with h | h
    · exact Or.inr ((MonoidHom.ker_eq_bot_iff _).1 h)
    · refine Or.inl fun a => ?_
      have : a ∈ (pm i j).ker := h ▸ mem_top a
      exact this
  have exj : ∀ i, ∃ j, Function.Injective (pm i j) := by
    intro i
    by_contra h
    obtain ⟨a, ha⟩ := exists_ne (1 : S)
    refine ha (m_inj i (funext fun j => ?_))
    rw [map_one]
    exact (dich i j).resolve_right (fun inj => h ⟨j, inj⟩) a
  choose t ht using exj
  have others : ∀ i k, k ≠ t i → ∀ a, m i a k = 1 := by
    intro i k hk
    refine (dich i k).resolve_right fun hinj => ?_
    obtain ⟨b, c, hbc⟩ := hab
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective (ht i) c
    obtain ⟨z, hz⟩ := f.surjective (Pi.mulSingle (t i) b)
    have conj : z * Pi.mulSingle i a * z⁻¹ = Pi.mulSingle i (z i * a * (z i)⁻¹) := by
      refine funext fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [Pi.mulSingle_eq_of_ne hj]
    have e : Pi.mulSingle (t i) b * m i a * (Pi.mulSingle (t i) b)⁻¹ = m i (z i * a * (z i)⁻¹) := by
      rw [m_apply, m_apply, ← hz, ← map_inv, ← map_mul, ← map_mul, conj]
    have ek := congrFun e k
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne hk, one_mul, inv_one, mul_one] at ek
    have ea : a = z i * a * (z i)⁻¹ := hinj ek
    have ej := congrFun e (t i)
    rw [← ea] at ej
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same] at ej
    rw [← pm_apply, ha] at ej
    exact hbc (mul_inv_eq_iff_eq_mul.1 ej)
  have single : ∀ i a, m i a = Pi.mulSingle (t i) (pm i (t i) a) := by
    intro i a
    refine funext fun k => ?_
    rcases eq_or_ne k (t i) with rfl | hk
    · rw [Pi.mulSingle_eq_same]
      rfl
    · rw [Pi.mulSingle_eq_of_ne hk, others i k hk]
  have t_inj : Function.Injective t := by
    intro i i' e
    by_contra hne
    obtain ⟨b, c, hbc⟩ := hab
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective (ht i) b
    obtain ⟨a', ha'⟩ := Finite.surjective_of_injective (ht i') c
    have com : Commute (Pi.mulSingle i a : Fin d → S) (Pi.mulSingle i' a') :=
      Pi.mulSingle_commute (f := fun _ : Fin d => S) hne a a'
    have := com.map f
    change Commute (m i a) (m i' a') at this
    rw [single i, single i', ha, ha', ← e] at this
    have h := congrFun this.eq (t i)
    simp only [Pi.mul_apply, Pi.mulSingle_eq_same] at h
    exact hbc h
  let s : Equiv.Perm (Fin d) := Equiv.ofBijective t (Finite.injective_iff_bijective.1 t_inj)
  have inner : ∀ i, ∃ h : S, ∀ a, pm i (t i) a = h * a * h⁻¹ := fun i =>
    hInn (MulEquiv.ofBijective (pm i (t i)) ⟨ht i, Finite.surjective_of_injective (ht i)⟩)
  choose h hh using inner
  let g : Fin d → S := fun j => h (s.symm j)
  refine ⟨g, s, ?_⟩
  let rhs : (Fin d → S) →* (Fin d → S) :=
    (MulAut.conj g).toMonoidHom.comp
      { toFun := fun x j => x (s.symm j)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  have eq : f.toMonoidHom = rhs := by
    refine hom_ext _ _ fun i a => ?_
    change m i a = g * (fun j => (Pi.mulSingle i a : Fin d → S) (s.symm j)) * g⁻¹
    rw [single]
    refine funext fun k => ?_
    have sk : s.symm (t i) = i := s.symm_apply_apply i
    rcases eq_or_ne k (t i) with rfl | hk
    · simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, g, sk]
      exact hh i a
    · have : s.symm k ≠ i := fun e => hk (by rw [← e]; exact (s.apply_symm_apply k).symm)
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne this,
        mul_one, mul_inv_cancel]
  exact fun x => DFunLike.congr_fun eq x

theorem commutator_central {E : Type} [Group E] (a b z w : E) (hz : z ∈ center E) (hw : w ∈ center E) :
    ⁅a * z, b * w⁆ = ⁅a, b⁆ := by
  have cz : ∀ g : E, g * z = z * g := fun g => mem_center_iff.1 hz g
  have cw : ∀ g : E, g * w = w * g := fun g => mem_center_iff.1 hw g
  have h1 : ∀ x y : E, ⁅x * z, y⁆ = ⁅x, y⁆ := by
    intro x y
    simp only [commutatorElement_def, mul_inv_rev]
    rw [mul_assoc x z y, ← cz y]
    group
  have h2 : ∀ x y : E, ⁅x, y * w⁆ = ⁅x, y⁆ := by
    intro x y
    simp only [commutatorElement_def, mul_inv_rev]
    have : x * (y * w) * x⁻¹ = x * y * x⁻¹ * w := by
      rw [← mul_assoc x y w, mul_assoc (x * y) w x⁻¹, ← cw x⁻¹, ← mul_assoc]
    rw [this]
    group
  rw [h1, h2]

/-- A product `H ≤ C · Z` with `Z` central has commutators in `⁅C, C⁆`. -/
theorem commutator_le_of_central {E : Type} [Group E] (H C Z : Subgroup E) (hZ : Z ≤ center E)
    (h : ∀ x ∈ H, ∃ c ∈ C, ∃ z ∈ Z, x = c * z) : ⁅H, H⁆ ≤ ⁅C, C⁆ := by
  refine commutator_le.2 fun x hx y hy => ?_
  obtain ⟨c, hc, z, hz, rfl⟩ := h x hx
  obtain ⟨c', hc', z', hz', rfl⟩ := h y hy
  rw [commutator_central c c' z z' (hZ hz) (hZ hz')]
  exact commutator_mem_commutator hc hc'

/-- **Perfect central extensions of a power.** -/
theorem mult_pi [IsSimpleGroup S] (hab : ∃ a b : S, a * b ≠ b * a)
    (h1 : ∀ (E : Type) [Group E] [Finite E] (p : E →* S), Function.Surjective p → p.ker ≤ center E →
      IsCyclic p.ker → IsPGroup 2 p.ker → ⁅(⊤ : Subgroup E), (⊤ : Subgroup E)⁆ = ⊤ → p.ker = ⊥)
    (d : Nat) (E : Type) [Group E] [Finite E] (p : E →* (Fin d → S)) (hp : Function.Surjective p)
    (hc : p.ker ≤ center E) (hcyc : IsCyclic p.ker) (h2 : IsPGroup 2 p.ker)
    (hperf : ⁅(⊤ : Subgroup E), (⊤ : Subgroup E)⁆ = ⊤) : p.ker = ⊥ := by
  let R : Fin d → Subgroup (Fin d → S) := fun i => (MonoidHom.mulSingle (fun _ : Fin d => S) i).range
  let H : Fin d → Subgroup E := fun i => (R i).comap p
  let C : Fin d → Subgroup E := fun i => ⁅H i, H i⁆
  have RR : ∀ i, ⁅R i, R i⁆ = R i := by
    intro i
    change ⁅(MonoidHom.mulSingle (fun _ : Fin d => S) i).range,
      (MonoidHom.mulSingle (fun _ : Fin d => S) i).range⁆ = _
    rw [MonoidHom.range_eq_map, ← map_commutator, perfect hab]
    exact (MonoidHom.range_eq_map _).symm
  have pC : ∀ i, (C i).map p = R i := by
    intro i
    change (⁅H i, H i⁆).map p = R i
    rw [map_commutator]
    have : (H i).map p = R i := map_comap_eq_self_of_surjective hp _
    rw [this, RR]
  have CH : ∀ i, C i ≤ H i := fun i x hx => by
    change p x ∈ R i
    rw [← pC i]
    exact mem_map_of_mem p hx
  have split : ∀ i, ∀ x ∈ H i, ∃ c ∈ C i, ∃ z ∈ p.ker, x = c * z := by
    intro i x hx
    have : p x ∈ (C i).map p := by
      rw [pC]
      exact hx
    obtain ⟨c, hcC, e⟩ := this
    refine ⟨c, hcC, c⁻¹ * x, ?_, (mul_inv_cancel_left c x).symm⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
  have CC : ∀ i, ⁅C i, C i⁆ = C i := fun i =>
    le_antisymm (commutator_mono (CH i) (CH i)) (commutator_le_of_central _ _ _ hc (split i))
  let q : ∀ i, C i →* S := fun i => (Pi.evalMonoidHom (fun _ => S) i).comp (p.comp (C i).subtype)
  have q_apply : ∀ i (x : C i), q i x = p x.1 i := fun _ _ => rfl
  have pin : ∀ i (x : C i), p x.1 = Pi.mulSingle i (q i x) := by
    intro i x
    obtain ⟨a, ha⟩ := CH i x.2
    change Pi.mulSingle i a = p x.1 at ha
    rw [q_apply, ← ha, Pi.mulSingle_eq_same]
  have q_surj : ∀ i, Function.Surjective (q i) := by
    intro i a
    have : Pi.mulSingle i a ∈ (C i).map p := by
      rw [pC]
      exact ⟨a, rfl⟩
    obtain ⟨x, hx, e⟩ := this
    refine ⟨⟨x, hx⟩, ?_⟩
    rw [q_apply]
    change p x i = a
    rw [e, Pi.mulSingle_eq_same]
  have q_ker : ∀ i, (q i).ker = ⊥ := by
    intro i
    have le : ∀ x ∈ (q i).ker, x.1 ∈ p.ker := by
      intro x hx
      rw [MonoidHom.mem_ker, pin, MonoidHom.mem_ker.1 hx, Pi.mulSingle_one]
    let j : (q i).ker →* p.ker :=
      { toFun := fun x => ⟨x.1.1, le x.1 x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have j_inj : Function.Injective j := fun a b e =>
      Subtype.ext (Subtype.ext (congrArg (fun z : p.ker => (z : E)) e))
    refine h1 (C i) (q i) (q_surj i) (fun x hx => ?_) (isCyclic_of_injective j j_inj)
      (h2.of_injective j j_inj) ?_
    · refine mem_center_iff.2 fun y => Subtype.ext ?_
      exact mem_center_iff.1 (hc (le x hx)) y.1
    · refine map_injective (C i).subtype_injective ?_
      rw [map_commutator, ← MonoidHom.range_eq_map, range_subtype, CC]
  have comm : Pairwise fun i j => ∀ x y : E, x ∈ C i → y ∈ C j → Commute x y := by
    intro i j hij x y hx hy
    have le : ⁅C i, C j⁆ ≤ center E := by
      refine le_trans ?_ hc
      refine commutator_le.2 fun a ha b hb => ?_
      obtain ⟨u, hu⟩ := CH i ha
      obtain ⟨v, hv⟩ := CH j hb
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, ← hu, ← hv]
      exact (Pi.mulSingle_commute (f := fun _ : Fin d => S) hij u v).eq
    have cen : ∀ K L : Subgroup E, K ≤ center E → ⁅K, L⁆ = ⊥ := by
      intro K L hK
      rw [commutator_eq_bot_iff_le_centralizer]
      exact fun k hk => mem_centralizer_iff.2 fun l _ => mem_center_iff.1 (hK hk) l
    have rot : ⁅⁅C i, C i⁆, C j⁆ = ⊥ := by
      refine commutator_commutator_eq_bot_of_rotate (cen _ _ le) (cen _ _ ?_)
      rw [commutator_comm]
      exact le
    rw [CC, commutator_eq_bot_iff_le_centralizer] at rot
    exact (mem_centralizer_iff.1 (rot hx) y hy).symm
  have hcomm : Pairwise fun i j => ∀ (x : C i) (y : C j), Commute ((C i).subtype x) ((C j).subtype y) :=
    fun i j hij x y => comm hij x.1 y.1 x.2 y.2
  let F : (∀ i, C i) →* E := MonoidHom.noncommPiCoprod (fun i => (C i).subtype) hcomm
  let Q : (∀ i, C i) →* (Fin d → S) :=
    MonoidHom.mk' (fun c i => q i (c i)) fun a b => funext fun i => map_mul (q i) (a i) (b i)
  have pF : p.comp F = Q := by
    refine hom_ext _ _ fun i x => ?_
    change p (F (Pi.mulSingle i x)) = fun k => q k ((Pi.mulSingle i x : ∀ i, C i) k)
    rw [MonoidHom.noncommPiCoprod_mulSingle]
    change p x.1 = _
    rw [pin]
    refine funext fun k => ?_
    rcases eq_or_ne k i with rfl | hk
    · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hk, map_one]
  have Q_bij : Function.Bijective Q := by
    refine ⟨fun a b e => funext fun i => ?_, fun y => ?_⟩
    · exact (MonoidHom.ker_eq_bot_iff _).1 (q_ker i) (congrFun e i)
    · choose c hc' using fun i => q_surj i (y i)
      exact ⟨c, funext hc'⟩
  have pFa : ∀ c, p (F c) = Q c := fun c => DFunLike.congr_fun pF c
  have top : F.range = ⊤ := by
    have le : ⁅(⊤ : Subgroup E), (⊤ : Subgroup E)⁆ ≤ ⁅F.range, F.range⁆ := by
      refine commutator_le_of_central _ _ _ hc fun x _ => ?_
      obtain ⟨c, e⟩ := Q_bij.2 (p x)
      refine ⟨F c, ⟨c, rfl⟩, (F c)⁻¹ * x, ?_, (mul_inv_cancel_left _ x).symm⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, pFa, e, inv_mul_cancel]
    rw [hperf] at le
    refine top_le_iff.1 (le.trans ?_)
    exact commutator_le.2 fun a ha b hb =>
      mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  refine (MonoidHom.ker_eq_bot_iff p).2 fun x y e => ?_
  obtain ⟨a, rfl⟩ := MonoidHom.range_eq_top.1 top x
  obtain ⟨b, rfl⟩ := MonoidHom.range_eq_top.1 top y
  rw [pFa, pFa] at e
  rw [Q_bij.1 e]

/-- **A semidihedral Sylow `2`-subgroup kills the `2`-part of the Schur multiplier.**  `S` has elements
`s` of order eight and an involution `t` with `t s t = s ^ 3`, generating a subgroup of odd index.  Then
every perfect central extension of `S` with `2`-group kernel is trivial (by the transfer). -/
theorem mult_of_semidihedral (s t : S) (hs : orderOf s = 8) (ht : t * t = 1) (hts : t * s * t = s ^ 3)
    (hodd : Odd (closure ({s, t} : Set S)).index) (E : Type) [Group E] [Finite E] (p : E →* S)
    (hp : Function.Surjective p) (hc : p.ker ≤ center E) (h2 : IsPGroup 2 p.ker)
    (hperf : ⁅(⊤ : Subgroup E), (⊤ : Subgroup E)⁆ = ⊤) : p.ker = ⊥ := by
  let P := closure ({s, t} : Set S)
  let Q : Subgroup E := P.comap p
  have sP : s ∈ P := subset_closure (Set.mem_insert _ _)
  have tP : t ∈ P := subset_closure (Set.mem_insert_of_mem _ rfl)
  obtain ⟨σ, hσ⟩ := hp s
  obtain ⟨τ, hτ⟩ := hp t
  have σQ : σ ∈ Q := by
    change p σ ∈ P
    rw [hσ]
    exact sP
  have τQ : τ ∈ Q := by
    change p τ ∈ P
    rw [hτ]
    exact tP
  have cen : ∀ z : E, p z = 1 → ∀ g : E, g * z = z * g := fun z hz =>
    mem_center_iff.1 (hc hz)
  have tinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  -- the defect of the relation
  let z : E := (σ ^ 3)⁻¹ * (τ * σ * τ⁻¹)
  have pz : p z = 1 := by
    simp only [z, map_mul, map_inv, map_pow, hσ, hτ]
    rw [tinv, hts, inv_mul_cancel]
  have conj : τ * σ * τ⁻¹ = σ ^ 3 * z := (mul_inv_cancel_left _ _).symm
  have zc := cen z pz
  have cpow : Commute (σ ^ 3) z := zc (σ ^ 3)
  have tt : ∀ g : E, g * (τ * τ) = (τ * τ) * g := by
    refine cen _ ?_
    rw [map_mul, hτ, ht]
  have tz : τ * z * τ⁻¹ = z := by
    rw [zc τ, mul_inv_cancel_right]
  have s8 : σ ^ 8 * z ^ 4 = 1 := by
    have h1 : (τ * τ) * σ * (τ * τ)⁻¹ = σ := by
      rw [← tt σ, mul_inv_cancel_right]
    have h2 : (τ * τ) * σ * (τ * τ)⁻¹ = σ ^ 9 * z ^ 4 := by
      have e : (τ * τ) * σ * (τ * τ)⁻¹ = τ * (τ * σ * τ⁻¹) * τ⁻¹ := by group
      have e3 : τ * σ ^ 3 * τ⁻¹ = (τ * σ * τ⁻¹) ^ 3 := by rw [conj_pow]
      have e4 : τ * (σ ^ 3 * z) * τ⁻¹ = (τ * σ ^ 3 * τ⁻¹) * (τ * z * τ⁻¹) := by group
      rw [e, conj, e4, e3, tz, conj, cpow.mul_pow, mul_assoc, ← pow_succ, ← pow_mul]
    have h3 : σ ^ 9 * z ^ 4 = σ := h2.symm.trans h1
    rw [pow_succ' σ 8, mul_assoc] at h3
    exact mul_left_cancel (h3.trans (mul_one σ).symm)
  -- the commutator subgroup of the preimage is cyclic, generated by `σ² z`
  let u : E := σ ^ 2 * z
  have uQ : u ∈ Q := by
    refine mul_mem (pow_mem σQ 2) ?_
    change p z ∈ P
    rw [pz]
    exact one_mem _
  let q : Q := ⟨u, uQ⟩
  let N : Subgroup Q := zpowers q
  let S' : Q := ⟨σ, σQ⟩
  let T' : Q := ⟨τ, τQ⟩
  have c2 : Commute (σ ^ 2) z := zc (σ ^ 2)
  have SuS : S' * q * S'⁻¹ = q := by
    refine Subtype.ext ?_
    change σ * (σ ^ 2 * z) * σ⁻¹ = σ ^ 2 * z
    have : Commute σ (σ ^ 2 * z) := (Commute.self_pow σ 2).mul_right (zc σ)
    rw [this.eq, mul_inv_cancel_right]
  have TuT : T' * q * T'⁻¹ = q ^ 3 := by
    refine Subtype.ext ?_
    change τ * (σ ^ 2 * z) * τ⁻¹ = (σ ^ 2 * z) ^ 3
    have e : τ * (σ ^ 2 * z) * τ⁻¹ = (τ * σ * τ⁻¹) ^ 2 * (τ * z * τ⁻¹) := by
      rw [conj_pow]
      group
    rw [e, conj, tz, cpow.mul_pow, c2.mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_succ]
  have norm : ∀ g : Q, g * q * g⁻¹ ∈ N → g ∈ normalizer (N : Set Q) := by
    intro g hg
    refine Subgroup.mem_normalizer_fintype fun n hn => ?_
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hn
    rw [← conj_zpow]
    exact zpow_mem hg k
  have Sn : S' ∈ normalizer (N : Set Q) := norm _ (by rw [SuS]; exact mem_zpowers q)
  have Tn : T' ∈ normalizer (N : Set Q) := norm _ (by rw [TuT]; exact pow_mem (mem_zpowers q) 3)
  have Zn : ∀ w : Q, p w.1 = 1 → w ∈ normalizer (N : Set Q) := by
    intro w hw
    refine norm _ ?_
    have : w * q * w⁻¹ = q := by
      refine Subtype.ext ?_
      change w.1 * u * w.1⁻¹ = u
      rw [← cen w.1 hw u, mul_inv_cancel_right]
    rw [this]
    exact mem_zpowers q
  -- `Q` is generated by the two lifts and the kernel
  have split : ∀ x : Q, ∃ c ∈ closure ({S', T'} : Set Q), ∃ w : Q, p w.1 = 1 ∧ x = c * w := by
    intro x
    let f : Q →* S := p.comp Q.subtype
    have le : P ≤ (closure ({S', T'} : Set Q)).map f := by
      rw [MonoidHom.map_closure]
      refine closure_mono ?_
      rintro y (rfl | rfl)
      · exact ⟨S', Set.mem_insert _ _, hσ⟩
      · exact ⟨T', Set.mem_insert_of_mem _ rfl, hτ⟩
    obtain ⟨c, hcc, e⟩ := le (show p x.1 ∈ P from x.2)
    refine ⟨c, hcc, c⁻¹ * x, ?_, (mul_inv_cancel_left c x).symm⟩
    change p (c.1⁻¹ * x.1) = 1
    change p c.1 = p x.1 at e
    rw [map_mul, map_inv, e, inv_mul_cancel]
  have Nn : N.Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff]
    intro x _
    obtain ⟨c, hcc, w, hw, rfl⟩ := split x
    refine mul_mem ((closure_le _).2 ?_ hcc) (Zn w hw)
    rintro y (rfl | rfl)
    exacts [Sn, Tn]
  have comm_le : commutator Q ≤ N := by
    let π := QuotientGroup.mk' N
    have ST : Commute (π S') (π T') := by
      have m : T' * S' * T'⁻¹ * S'⁻¹ = q := by
        refine Subtype.ext ?_
        change τ * σ * τ⁻¹ * σ⁻¹ = σ ^ 2 * z
        rw [conj, mul_assoc, ← cen z pz σ⁻¹, ← mul_assoc, pow_succ σ 2, mul_inv_cancel_right]
      have h1 : π (T' * S' * T'⁻¹ * S'⁻¹) = 1 := by
        rw [m]
        exact (QuotientGroup.eq_one_iff q).2 (mem_zpowers q)
      simp only [map_mul, map_inv] at h1
      exact (mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h1)).symm
    have mc : IsMulCommutative (closure ({π S', π T'} : Set (Q ⧸ N))) := by
      refine isMulCommutative_closure fun a ha b hb _ => ?_
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [rfl, ST.eq, ST.eq.symm, rfl]
    have image : ∀ x : Q, ∃ c ∈ closure ({π S', π T'} : Set (Q ⧸ N)), ∃ w : Q, p w.1 = 1 ∧
        π x = c * π w := by
      intro x
      obtain ⟨c, hcc, w, hw, rfl⟩ := split x
      refine ⟨π c, ?_, w, hw, map_mul _ _ _⟩
      have m : π c ∈ (closure ({S', T'} : Set Q)).map π := mem_map_of_mem π hcc
      rwa [MonoidHom.map_closure, Set.image_pair] at m
    have central : ∀ w : Q, p w.1 = 1 → ∀ y : Q ⧸ N, Commute (π w) y := by
      intro w hw y
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N y
      have : Commute w y := Subtype.ext (cen w.1 hw y.1).symm
      exact this.map π
    rw [_root_.commutator_def]
    refine commutator_le.2 fun x _ y _ => (QuotientGroup.eq_one_iff _).1 ?_
    change π ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    obtain ⟨c, hcc, w, hw, ex⟩ := image x
    obtain ⟨c', hcc', w', hw', ey⟩ := image y
    have cc : Commute c c' := by
      have := mul_comm' (⟨c, hcc⟩ : closure ({π S', π T'} : Set (Q ⧸ N))) ⟨c', hcc'⟩
      exact congrArg Subtype.val this
    have h : Commute (c * π w) (c' * π w') :=
      (cc.mul_right (central w' hw' c).symm).mul_left (central w hw _)
    rw [ex, ey]
    exact h.eq
  have z_one : ∀ w : E, p w = 1 → w = 1 := by
    intro w hw
    have wQ : w ∈ Q := by
      change p w ∈ P
      rw [hw]
      exact one_mem _
    have hw' := cen w hw
    have pow : ∀ (k : Nat) (g₀ : E), g₀⁻¹ * w ^ k * g₀ = w ^ k := by
      intro k g₀
      have : Commute g₀ (w ^ k) := Commute.pow_right (hw' g₀) k
      rw [mul_assoc, ← this.eq, inv_mul_cancel_left]
    have triv : MonoidHom.transfer (Group.Abelianization.of : Q →* Group.Abelianization Q) w = 1 := by
      have : commutator E ≤ (MonoidHom.transfer (Group.Abelianization.of : Q →* Group.Abelianization Q)).ker :=
        Group.Abelianization.commutator_le_ker _
      rw [_root_.commutator_def, hperf] at this
      exact this (mem_top w)
    rw [MonoidHom.transfer_eq_pow _ _ fun k g₀ _ => pow k g₀] at triv
    have mem : (⟨w ^ Q.index, MonoidHom.transfer_eq_pow_aux (H := Q) w fun k g₀ _ => pow k g₀⟩ : Q) ∈
        commutator Q := (QuotientGroup.eq_one_iff _).1 triv
    have inN := comm_le mem
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 inN
    have hk' : u ^ k = w ^ Q.index := by
      have := congrArg (fun x : Q => (x : E)) hk
      rwa [SubgroupClass.coe_zpow] at this
    have puk : (s ^ 2) ^ k = 1 := by
      have := congrArg p hk'
      rw [map_zpow, map_pow, hw, one_pow] at this
      simpa only [u, map_mul, map_pow, hσ, pz, mul_one] using this
    have four : (4 : Int) ∣ k := by
      have : orderOf (s ^ 2) = 4 := by
        rw [orderOf_pow_of_dvd two_ne_zero (hs.symm ▸ by decide), hs]
      have := orderOf_dvd_iff_zpow_eq_one.2 puk
      rwa [‹orderOf (s ^ 2) = 4›] at this
    have u4 : u ^ (4 : Int) = 1 := by
      rw [show (4 : Int) = ((4 : Nat) : Int) from rfl, zpow_natCast]
      change (σ ^ 2 * z) ^ 4 = 1
      rw [c2.mul_pow, ← pow_mul]
      exact s8
    have one : w ^ Q.index = 1 := by
      obtain ⟨m, rfl⟩ := four
      rw [← hk', zpow_mul, u4, one_zpow]
    have : Finite S := Finite.of_surjective p hp
    have idx : Q.index = P.index := index_comap_of_surjective P hp
    obtain ⟨n, hn⟩ := h2 ⟨w, hw⟩
    have h2n : orderOf w ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one
      (by simpa using congrArg (fun x : p.ker => (x : E)) hn)
    have hidx : orderOf w ∣ P.index := idx ▸ orderOf_dvd_of_pow_eq_one one
    have cop : Nat.Coprime (2 ^ n) P.index := Nat.Coprime.pow_left n (Nat.coprime_two_left.2 hodd)
    have : orderOf w ∣ 1 := cop ▸ Nat.dvd_gcd h2n hidx
    exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 this)
  exact (Subgroup.eq_bot_iff_forall _).2 fun w hw => z_one w hw

end PowerFacts

end HPA

end
