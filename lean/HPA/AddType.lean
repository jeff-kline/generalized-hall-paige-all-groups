-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Structure
public import HPT.Classes
public import Mathlib.GroupTheory.IsSubnormal

/-! # Adding one simple type to the class (`all:add`)

A *factor* of `G` is a group that is a quotient of a subnormal subgroup of `G`; for a finite `G` and a
simple group this is a composition factor. `Factors Good G` says that every nonabelian simple factor of
`G` is `Good`. The theorem `add_type` enlarges the class of groups with good factors by one simple type
`S`, given the two simple inputs for `S` and the two residual inputs for groups of least-failure shape with
factor `S`. The reduction is that of the library `HPT`. -/

@[expose] public section

universe u

namespace HPA

open HPT Subgroup

/-- `T` is a quotient of a subnormal subgroup of `G`. -/
def IsFactor (G : Type u) [Group G] (T : Type u) [Group T] : Prop :=
  ∃ N : Subgroup G, N.IsSubnormal ∧ ∃ f : N →* T, Function.Surjective f

/-- Every nonabelian simple factor of `G` satisfies `Good`. -/
def Factors (Good : ∀ (T : Type u) [Group T], Prop) (G : Type u) [Group G] : Prop :=
  ∀ (T : Type u) [Group T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) → IsFactor G T → Good T

theorem isFactor_self (G : Type u) [Group G] : IsFactor G G :=
  ⟨⊤, IsSubnormal.top, (⊤ : Subgroup G).subtype, fun g => ⟨⟨g, mem_top g⟩, rfl⟩⟩

theorem IsFactor.of_surjective {G H T : Type u} [Group G] [Group H] [Group T] (q : G →* H)
    (hq : Function.Surjective q) (h : IsFactor H T) : IsFactor G T := by
  obtain ⟨N, hN, f, hf⟩ := h
  refine ⟨N.comap q, hN.comap q, f.comp (q.subgroupComap N), hf.comp fun n => ?_⟩
  obtain ⟨g, hg⟩ := hq n
  exact ⟨⟨g, show q g ∈ N by rw [hg]; exact n.2⟩, Subtype.ext hg⟩

theorem IsFactor.of_normal {G T : Type u} [Group G] [Group T] (K : Subgroup G) [K.Normal]
    (h : IsFactor K T) : IsFactor G T := by
  obtain ⟨N, hN, f, hf⟩ := h
  let e := N.equivMapOfInjective K.subtype K.subtype_injective
  refine ⟨N.map K.subtype, ?_, f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩
  refine IsSubnormal.trans (map_subtype_le N) ?_ (inferInstance : K.Normal).isSubnormal
  rwa [subgroupOf, comap_map_eq_self_of_injective K.subtype_injective]

/-- A simple factor of `G` is a factor of a normal subgroup `K` or of `G ⧸ K`. -/
theorem IsFactor.normal_or_quotient {G T : Type u} [Group G] [Group T] [IsSimpleGroup T]
    (K : Subgroup G) [K.Normal] (h : IsFactor G T) : IsFactor K T ∨ IsFactor (G ⧸ K) T := by
  obtain ⟨N, hN, f, hf⟩ := h
  let A : Subgroup N := K.subgroupOf N
  have hA : (A.map f).Normal := Subgroup.Normal.map inferInstance f hf
  rcases hA.eq_bot_or_eq_top with h | h
  · right
    let q := (QuotientGroup.mk' K).subgroupMap N
    have hq : Function.Surjective q := (QuotientGroup.mk' K).subgroupMap_surjective N
    have hker : q.ker ≤ f.ker := fun n hn => by
      have hnK : n ∈ A := (QuotientGroup.eq_one_iff (n : G)).1 (congrArg Subtype.val hn)
      have : f n ∈ A.map f := mem_map_of_mem f hnK
      rwa [h, mem_bot] at this
    refine ⟨N.map (QuotientGroup.mk' K), hN.quotient, q.liftOfSurjective hq ⟨f, hker⟩, fun t => ?_⟩
    obtain ⟨n, rfl⟩ := hf t
    exact ⟨q n, q.liftOfRightInverse_comp_apply _ _ ⟨f, hker⟩ n⟩
  · left
    let i : N.subgroupOf K →* N :=
      { toFun := fun x => ⟨((x : K) : G), x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨N.subgroupOf K, hN.subgroupOf, f.comp i, fun t => ?_⟩
    obtain ⟨n, hn, e⟩ : t ∈ A.map f := h ▸ mem_top t
    exact ⟨⟨⟨(n : G), hn⟩, n.2⟩, e⟩

/-- A nontrivial factor of a simple group is that group. -/
theorem IsFactor.equiv_of_simple {G T : Type u} [Group G] [Group T] [IsSimpleGroup G]
    [Nontrivial T] (h : IsFactor G T) : Nonempty (G ≃* T) := by
  obtain ⟨N, hN, f, hf⟩ := h
  rcases IsSubnormal.eq_bot_or_top_of_isSimpleGroup inferInstance hN with rfl | rfl
  · obtain ⟨t, ht⟩ := exists_ne (1 : T)
    obtain ⟨n, hn⟩ := hf t
    rw [Subsingleton.elim n 1, map_one] at hn
    exact absurd hn.symm ht
  · let g : G →* T := f.comp Subgroup.topEquiv.symm.toMonoidHom
    have hg : Function.Surjective g := hf.comp Subgroup.topEquiv.symm.surjective
    refine ⟨MulEquiv.ofBijective g ⟨(MonoidHom.ker_eq_bot_iff g).1 ?_, hg⟩⟩
    refine (inferInstance : g.ker.Normal).eq_bot_or_eq_top.resolve_right fun h => ?_
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    obtain ⟨x, rfl⟩ := hg t
    exact ht (MonoidHom.mem_ker.1 (h ▸ mem_top x))

/-- A commutative group has no nonabelian factor. -/
theorem not_isFactor_of_comm {G T : Type u} [Group G] [Group T] (hG : ∀ a b : G, a * b = b * a)
    (hT : ∃ a b : T, a * b ≠ b * a) : ¬ IsFactor G T := by
  rintro ⟨N, -, f, hf⟩
  obtain ⟨a, b, hab⟩ := hT
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  have e : x * y = y * x := Subtype.ext (hG x y)
  exact hab (by rw [← map_mul, ← map_mul, e])

/-- A nonabelian simple factor of a power of a simple group `S` is `S`. -/
theorem equiv_of_isFactor_pi {S T : Type u} [Group S] [Group T] [IsSimpleGroup S] [IsSimpleGroup T]
    (d : ℕ) (h : IsFactor (Fin d → S) T) : Nonempty (S ≃* T) := by
  induction d with
  | zero =>
    obtain ⟨N, -, f, hf⟩ := h
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    obtain ⟨n, rfl⟩ := hf t
    exact absurd (by rw [Subsingleton.elim n 1, map_one]) ht
  | succ d ih =>
    let ev : (Fin (d + 1) → S) →* S := Pi.evalMonoidHom (fun _ => S) 0
    have hev : Function.Surjective ev := fun s => ⟨fun _ => s, rfl⟩
    rcases h.normal_or_quotient ev.ker with h | h
    · let r : (Fin d → S) →* ev.ker :=
        { toFun := fun x => ⟨Fin.cons 1 x, rfl⟩
          map_one' := Subtype.ext (funext fun i => by cases i using Fin.cases <;> rfl)
          map_mul' := fun x y => Subtype.ext (funext fun i => by
            cases i using Fin.cases
            · exact (one_mul 1).symm
            · rfl) }
      have hr : Function.Surjective r := fun k => by
        refine ⟨Fin.tail k.1, Subtype.ext (funext fun i => ?_)⟩
        cases i using Fin.cases
        · exact (MonoidHom.mem_ker.1 k.2).symm
        · rfl
      exact ih (h.of_surjective r hr)
    · let e := QuotientGroup.quotientKerEquivOfSurjective ev hev
      exact (h.of_surjective e.symm.toMonoidHom e.symm.surjective).equiv_of_simple

/-- Designs transport along an isomorphism of groups. -/
theorem F_of_mulEquiv {A B : Type u} [Group A] [Group B] (e : A ≃* B) {v : ℕ} (h : F v A) :
    F v B := by
  obtain ⟨ι, hι, S, g, hS, hd⟩ := h
  refine ⟨ι, hι, S, fun r i => e (g r i), hS, fun i j hij x => ?_⟩
  rw [← hd i j hij (e.symm x)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
  rw [← map_inv, ← map_mul]
  exact and_congr_right' (and_congr_right' e.toEquiv.eq_symm_apply.symm)

/-- A nonabelian finite simple group satisfying the conjecture has `F 4` and `F 6`. -/
theorem four_six_of_satisfies
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (H : Type u) [Group H] [Finite H] [IsSimpleGroup H] (hab : ∃ a b : H, a * b ≠ b * a)
    (h : Satisfies H) : F 4 H ∧ F 6 H := by
  have hns : ¬ Group.IsSolvable H := fun hs => by
    obtain ⟨a, b, h⟩ := hab
    exact h (IsSimpleGroup.comm_iff_isSolvable.2 hs a b)
  have hc : ¬ CyclicSylow2 H := fun hc => hns (isSolvable_of_cyclicSylow2 hFT hc)
  have he : Even (Nat.card H) := even_of_not_cyclicSylow2 hc
  have h4 : Nat.card H % 4 ≠ 2 := fun h2 => by
    -- a Sylow 2-subgroup of order two is cyclic
    apply hc
    obtain ⟨P⟩ : Nonempty (Sylow 2 H) := inferInstance
    refine ⟨P, ?_⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have hk1 : k ≤ 1 := by
      by_contra hk2
      have h1 : 2 ^ 2 ∣ Nat.card H :=
        (pow_dvd_pow 2 (by omega : 2 ≤ k)).trans (hk ▸ P.toSubgroup.card_subgroup_dvd_card)
      omega
    interval_cases k
    · have : Subsingleton P := (Nat.card_eq_one_iff_unique.1 (by rw [hk, pow_zero])).1
      infer_instance
    · exact isCyclic_of_prime_card (by rw [hk, pow_one])
  exact ⟨h 4 1 le_rfl le_rfl ⟨Or.inl (by rwa [mul_one]), Or.inr (by decide), fun _ => Or.inr (by decide)⟩,
    h 6 1 (by decide) le_rfl ⟨Or.inl (by rwa [mul_one]), Or.inr (by decide), fun e => absurd e h4⟩⟩

/-- **Adding one simple type** (`all:add`).

`Old` is the list of simple types already admitted: it is invariant under isomorphism (`hIso`) and
contains every nonabelian finite simple group of order prime to three (`hSuz`, in the paper a consequence
of the classification: these are Suzuki groups). `hOld` is the induction statement of the paper: the
conjecture holds for every finite group whose nonabelian simple factors are on the list.

`hHP`, `hFT`, `h2gen`, `h23`, `h3'`, `h346`, `h4568` are the published results quoted by `HPT`.

The new mathematics needed for `S` is assumed: `h4`, `h6` are `F 4 S` and `F 6 S`; `hRes` gives `F 5 G` and
`F 8 G` for every `G` in the enlarged class of the least-failure shape `HPT.Shape G D L` whose layer
`L ⧸ D` is a power `S ^ d`, assuming the conjecture for all smaller groups of the enlarged class. -/
theorem add_type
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
    (Old : ∀ (T : Type u) [Group T], Prop)
    (hIso : ∀ (A B : Type u) [Group A] [Group B], (A ≃* B) → Old A → Old B)
    (hSuz : ∀ (T : Type u) [Group T] [Finite T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card T → Old T)
    (hOld : ∀ (H : Type u) [Group H] [Finite H], Factors Old H → Satisfies H)
    (S : Type u) [Group S] [Finite S] (h4 : F 4 S) (h6 : F 6 S)
    (hRes : ∀ (G : Type u) [Group G] [Finite G] (D L : Subgroup G),
      Factors (fun T _ => Old T ∨ Nonempty (T ≃* S)) G → Shape G D L →
      (∃ (d : ℕ) (π : L →* (Fin d → S)), Function.Surjective π ∧ (∀ x, π x = 1 ↔ x.1 ∈ D) ∧
        (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5) ∧ (L = ⊤ → d = 1)) →
      (∀ (K : Type u) [Group K] [Finite K], Factors (fun T _ => Old T ∨ Nonempty (T ≃* S)) K →
        Nat.card K < Nat.card G → Satisfies K) → F 5 G ∧ F 8 G)
    (G : Type u) [Group G] [Finite G] (hG : Factors (fun T _ => Old T ∨ Nonempty (T ≃* S)) G) :
    Satisfies G := by
  let New : ∀ (T : Type u) [Group T], Prop := fun T _ => Old T ∨ Nonempty (T ≃* S)
  let C : ∀ (H : Type u) [Group H], Prop := fun H _ => Finite H ∧ Factors New H
  have hCn : ∀ (H : Type u) [Group H] (N : Subgroup H) [N.Normal], C H → C N := by
    intro H _ N _ ⟨hf, h⟩
    exact ⟨inferInstance, fun T _ hs hab hF => h T hs hab (hF.of_normal N)⟩
  have hCq : ∀ (H : Type u) [Group H] (N : Subgroup H) [N.Normal], C H → C (H ⧸ N) := by
    intro H _ N _ ⟨hf, h⟩
    exact ⟨inferInstance, fun T _ hs hab hF =>
      h T hs hab (hF.of_surjective _ (QuotientGroup.mk'_surjective N))⟩
  have hCs : ∀ (H : Type u) [Group H] [Finite H], C H → IsSimpleGroup H →
      (∃ a b : H, a * b ≠ b * a) → F 4 H ∧ F 6 H := by
    intro H _ _ hC hs hab
    rcases hC.2 H hs hab (isFactor_self H) with h | ⟨⟨e⟩⟩
    · refine four_six_of_satisfies hFT H hab (hOld H fun T _ hT _ hF => ?_)
      obtain ⟨e⟩ := hF.equiv_of_simple
      exact hIso H T e h
    · exact ⟨F_of_mulEquiv e.symm h4, F_of_mulEquiv e.symm h6⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hn
  have hsm : ∀ (K : Type u) [Group K] [Finite K], Factors New K → Nat.card K < Nat.card G →
      Satisfies K := fun K _ _ hK h => ih _ h K hK rfl
  by_contra hS
  have hCG : C G := ⟨inferInstance, hG⟩
  have h3 : 3 ∣ Nat.card G := by
    by_contra h
    exact hS (class_prime_to_three hHP hFT h2gen h23 h3' h346 C hCn hCq hCs G hCG h)
  have h46 : FourSix G := joint_reduction hHP (fourSix_of_two_group h23) hFT h2gen C hCn hCq
    (fun K _ _ hK hs hab _ => hCs K hK hs hab) G hCG
  have hq : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ → Satisfies (G ⧸ N) := by
    intro N _ hne
    refine hsm _ (hCq G N hCG).2 ?_
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).2 hne)
  have hN : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊤ → Satisfies N := by
    intro N _ hne
    refine hsm _ (hCn G N hCG).2
      (lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos N.card_subgroup_dvd_card) ?_)
    exact fun h => hne (Subgroup.eq_top_of_card_eq N h)
  obtain ⟨D, L, hshape⟩ := shape_of_least_failure hHP hFT h23 h4568 G h3 h46 hq hN hS
  have h58 := (least_failure hHP h23 h4568 G h3 h46
    (fun N _ h => hFT N h) (fun N _ h => hFT _ h) hq hN hS).2.2.1
  -- the type of the layer `L ⧸ D`
  obtain ⟨R, _, hRs, hRab, -, d, π, hπ, hker, hd, hdL⟩ := hshape.power
  have := hshape.normal_L
  have := hshape.cyclic
  have hd0 : 0 < d := by omega
  have hRfac : IsFactor G R := by
    have hL : IsFactor L R := by
      let ev : L →* R := (Pi.evalMonoidHom (fun _ : Fin d => R) ⟨0, hd0⟩).comp π
      have hev : Function.Surjective ev := fun r => by
        obtain ⟨x, hx⟩ := hπ (fun _ => r)
        exact ⟨x, congrFun hx _⟩
      exact (isFactor_self R).of_surjective ev hev
    exact hL.of_normal L
  rcases hG R hRs hRab hRfac with hold | ⟨⟨e⟩⟩
  · -- an old type: every factor of `G` is old
    refine hS (hOld G fun T _ hT hab hF => ?_)
    rcases hF.normal_or_quotient L with hF | hF
    · rcases hF.normal_or_quotient π.ker with hF | hF
      · refine absurd hF (not_isFactor_of_comm (fun a b => ?_) hab)
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := D)
        have hc : ∀ x y : D, x * y = y * x := fun x y => by
          obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg y)
          rw [← zpow_add, ← zpow_add, add_comm]
        have ha := (hker a.1).1 a.2
        have hb := (hker b.1).1 b.2
        refine Subtype.ext (Subtype.ext ?_)
        have := congrArg Subtype.val (hc ⟨_, ha⟩ ⟨_, hb⟩)
        exact this
      · let q := QuotientGroup.quotientKerEquivOfSurjective π hπ
        obtain ⟨e⟩ := equiv_of_isFactor_pi d
          (hF.of_surjective q.symm.toMonoidHom q.symm.surjective)
        exact hIso R T e hold
    · obtain ⟨N, -, f, hf⟩ := hF
      have : Finite T := Finite.of_surjective f hf
      refine hSuz T hT hab fun h => hshape.index_three ?_
      rw [Subgroup.index_eq_card]
      exact h.trans ((Subgroup.card_dvd_of_surjective hf).trans N.card_subgroup_dvd_card)
  · -- the new type
    let E : (Fin d → R) ≃* (Fin d → S) := MulEquiv.piCongrRight fun _ => e
    refine h58 (hRes G D L hG hshape ⟨d, E.toMonoidHom.comp π, E.surjective.comp hπ, fun x => ?_,
      hd, hdL⟩ hsm)
    rw [← hker x]
    exact E.map_eq_one_iff

end HPA

end
