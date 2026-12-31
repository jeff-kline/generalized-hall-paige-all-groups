-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.M11Wreath
public import HPA.AddTypeLists

/-! # Adding `M11` to the class

`add_M11`: every finite group whose nonabelian composition factors are of the old types or isomorphic to
`M11` satisfies the conjecture.  The assumptions are the published results used by `add_type`, the statement
for the old class, and two published facts about `M11` alone:

* `hMult` (trivial Schur multiplier): for `d = 1, 2, 4, 5`, a perfect central extension of `M11 ^ d` by a
  cyclic `2`-group is trivial;
* `hAut` (no outer automorphisms): for the same `d`, every automorphism of `M11 ^ d` is a permutation of
  the factors followed by an inner automorphism.

Both residual inputs `F 5 G`, `F 8 G` are proved here (`five_eight_M11`), for every number `d` of positions,
and `F 4 M11`, `F 6 M11` come from the certificate. -/

@[expose] public noncomputable section

namespace HPA

namespace Mathieu11

open HPT CategoryTheory Assemble M11Data

attribute [local irreducible] comp dig enc perm ds vs reps id0

theorem chk_center : ∀ c ∈ ds, comp c genX = comp genX c → comp c genY = comp genY c → c = id0 := by
  decide +kernel

/-- `M11` has trivial center. -/
theorem center_M11 (z : M11) (h : ∀ x : M11, z * x = x * z) : z = 1 := by
  have zD : z ∈ D := by
    refine Subgroup.mem_normalizer_fintype fun n hn => ?_
    rw [h n, mul_inv_cancel_right]
    exact hn
  obtain ⟨c, hc, e⟩ := D_eq z zD
  have vc := valid_d hc
  have comm : ∀ s, Valid s → perm s ∈ M11 → comp c s = comp s c := by
    intro s vs' ms
    refine perm_inj (valid_comp vc vs') (valid_comp vs' vc) ?_
    rw [perm_comp vc vs', perm_comp vs' vc, e]
    exact congrArg Subtype.val (h ⟨_, ms⟩)
  have h0 := chk_center c hc
    (comm _ valid_gen.1 (Subgroup.subset_closure (Set.mem_insert _ _)))
    (comm _ valid_gen.2 (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)))
  refine Subtype.ext ?_
  rw [← e, h0, perm_id]
  rfl

theorem exists_ne_one : ∃ a : M11, a ≠ 1 := by
  have : Nontrivial M11 := Finite.one_lt_card_iff_nontrivial.1 (by rw [card_M11]; decide)
  exact exists_ne 1

/-- Conjugation by `g` is a permutation of the positions only if `g` centralizes, in which case the
permutation is trivial. -/
theorem perm_of_conj {d : Nat} (g : Fin d → M11) (t : Equiv.Perm (Fin d))
    (h : ∀ x : Fin d → M11, g * x * g⁻¹ = fun j => x (t.symm j)) : t = 1 := by
  obtain ⟨a, ha⟩ := exists_ne_one
  refine Equiv.ext fun j => ?_
  by_contra hne
  change t j ≠ j at hne
  have e := congrFun (h (Pi.mulSingle j a)) (t j)
  simp only [Pi.mul_apply, Pi.inv_apply, Equiv.symm_apply_apply, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne hne, mul_one, mul_inv_cancel] at e
  exact ha e.symm

/-- The three facts about the group `R` of a component which the induction needs. -/
theorem R_facts (Old : ∀ (T : Type) [Group T], Prop)
    (hSuz : ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card T → Old T)
    {d : Nat} {N : Type} [Group N] [Finite N] (s : N →* Equiv.Perm (Fin d)) (hd : d ≠ 0)
    (h3N : ¬ 3 ∣ Nat.card N) (o : Pat s) :
    Factors (fun T _ => Old T ∨ Nonempty (T ≃* M11))
        (End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))) ∧
      Nat.card (End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))) < Nat.card (Gam s) ∧
      6 ∣ Nat.card (End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))) := by
  have : Nonempty (Comp o) := ⟨base o⟩
  have : NeZero (Nat.card (Comp o)) := ⟨Nat.card_pos.ne'⟩
  have : Finite (End (base o)) := Finite.of_equiv (base o ⟶ base o) End.homEquiv.symm
  have cardG : Nat.card (Gam s) = 7920 ^ d * Nat.card N := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_fun, card_M11, Nat.card_fin]
  let R := End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))
  have cardR : Nat.card R = Nat.card N * ∏ k, Nat.card (T (o.A k)) := by
    rw [← card_arrows s o]
    exact Arrows.card_R (base o) (fun A => A.conn)
  have six : 6 ∣ Nat.card R := by
    rw [cardR]
    refine Dvd.dvd.mul_left ?_ _
    obtain ⟨k⟩ : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
    rw [card_T]
    cases o.A k <;> decide
  have lt : Nat.card R < Nat.card (Gam s) := by
    rw [cardR, cardG, mul_comm (7920 ^ d)]
    refine Nat.mul_lt_mul_of_pos_left ?_ Nat.card_pos
    calc ∏ k, Nat.card (T (o.A k)) ≤ ∏ _k : Fin d, 144 := by
          refine Finset.prod_le_prod fun k _ => ?_
          rw [card_T]
          cases o.A k <;> decide
      _ = 144 ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ < 7920 ^ d := Nat.pow_lt_pow_left (by decide) hd
  refine ⟨?_, lt, six⟩
  intro T' _ hT hab hF
  have dv := factor_R s o _ T' hT hab hF
  have : Finite T' := (Nat.card_ne_zero.1 (ne_of_gt (Nat.pos_of_dvd_of_pos dv Nat.card_pos))).2
  exact Or.inl (hSuz T' hT hab fun h => h3N (h.trans dv))

/-- **The list data for a group which need not have a connected groupoid**: `HPA.ListData` with trivial
centre, with the arithmetic conditions asked of the group `R` of every component. -/
def ListDataComp (New : ∀ (T : Type) [Group T], Prop) (G : Type) [Group G] : Prop :=
  ∃ (Ob : Type) (_ : Groupoid.{0} Ob) (_ : Finite Ob) (_ : ∀ X Y : Ob, Finite (X ⟶ Y)),
    (∀ o : Ob, Factors New (End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))) ∧
      Nat.card (End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))) < Nat.card G ∧
      6 ∣ Nat.card (End (base o) × Multiplicative (ZMod (Nat.card (Comp o))))) ∧
    ∀ v, v = 5 ∨ v = 8 → ∃ κ : Fin v → Fin v → G → Assemble.Arrow Ob,
      ∀ p r s : Fin v, p < r → r < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
        ListOn {γ | κ p r γ = ⟨B, A, a⟩} {γ | κ r s γ = ⟨C, B, b⟩} {γ | κ p s γ = ⟨C, A, b ≫ a⟩}

/-- **A concrete instance**: the list data of `M11 ^ d` with any group `N` of order prime to three
permuting the factors, `d ≥ 1`. -/
theorem listDataComp_M11 (Old : ∀ (T : Type) [Group T], Prop)
    (hSuz : ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card T → Old T)
    {d : Nat} {N : Type} [Group N] [Finite N] (s : N →* Equiv.Perm (Fin d)) (hd : d ≠ 0)
    (h3N : ¬ 3 ∣ Nat.card N) :
    ListDataComp (fun T _ => Old T ∨ Nonempty (T ≃* M11)) (Gam s) :=
  ⟨Pat s, inferInstance, inferInstance, inferInstance, R_facts Old hSuz s hd h3N,
    fun _ _ => ⟨fun _ _ => kap s, fun _ _ _ _ _ _ _ _ a b => fibre_lists s a b⟩⟩

/-- **The two residual inputs.**  `G` has a normal subgroup `L ≅ M11 ^ d` of index prime to three, every
automorphism of `M11 ^ d` being a permutation of factors followed by an inner one.  Then `G` has designs on
five and eight points, given the conjecture for smaller groups of the class. -/
theorem five_eight_M11 (Old : ∀ (T : Type) [Group T], Prop)
    (hSuz : ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card T → Old T)
    {G : Type} [Group G] [Finite G] (L : Subgroup G) [L.Normal] (d : Nat) (hd : d ≠ 0)
    (e : L ≃* (Fin d → M11)) (hidx : ¬ 3 ∣ L.index)
    (hAut : ∀ f : MulAut (Fin d → M11), ∃ (g : Fin d → M11) (s : Equiv.Perm (Fin d)),
      ∀ x, f x = g * (fun j => x (s.symm j)) * g⁻¹)
    (ind : ∀ (K : Type) [Group K] [Finite K], Factors (fun T _ => Old T ∨ Nonempty (T ≃* M11)) K →
      Nat.card K < Nat.card G → Satisfies K) : F 5 G ∧ F 8 G := by
  let P := Fin d → M11
  let c : G →* MulAut P :=
    (MulAut.congr e).toMonoidHom.comp (MulAut.conjNormal (H := L))
  have c_apply : ∀ (g : G) (x : P), ((e.symm (c g x) : L) : G) = g * (e.symm x : L) * g⁻¹ := by
    intro g x
    change ((e.symm (e (MulAut.conjNormal g (e.symm x))) : L) : G) = _
    rw [e.symm_apply_apply, MulAut.conjNormal_apply]
  have c_L : ∀ (p x : P), c ((e.symm p : L) : G) x = p * x * p⁻¹ := by
    intro p x
    apply e.symm.injective
    refine Subtype.ext ?_
    rw [c_apply, map_mul, map_mul, map_inv]
    rfl
  let ph := permHom d M11
  have phx : ∀ (s : Equiv.Perm (Fin d)) (x : P), ph s x = fun j => x (s.symm j) := fun _ _ => rfl
  have ph_inj : Function.Injective ph := by
    refine (injective_iff_map_eq_one ph).2 fun s hs => perm_of_conj 1 s fun x => ?_
    rw [one_mul, inv_one, mul_one, ← phx, hs]
    rfl
  let N : Subgroup G := ph.range.comap c
  let eP := MonoidHom.ofInjective ph_inj
  let s : N →* Equiv.Perm (Fin d) :=
    eP.symm.toMonoidHom.comp
      { toFun := fun n => (⟨c n.1, n.2⟩ : ph.range)
        map_one' := Subtype.ext (map_one c)
        map_mul' := fun a b => Subtype.ext (map_mul c a.1 b.1) }
  have hs : ∀ n : N, ph (s n) = c n.1 := by
    intro n
    have := eP.apply_symm_apply (⟨c n.1, n.2⟩ : ph.range)
    exact congrArg Subtype.val this
  let f : Gam s →* G := SemidirectProduct.lift (L.subtype.comp e.symm.toMonoidHom) N.subtype
    (fun n => by
      refine MonoidHom.ext fun x => ?_
      change ((e.symm (ph (s n) x) : L) : G) = n.1 * ((e.symm x : L) : G) * n.1⁻¹
      rw [hs, c_apply])
  have f_apply : ∀ t : Gam s, f t = ((e.symm t.left : L) : G) * t.right.1 := fun _ => rfl
  have trivial_of : ∀ n : N, n.1 ∈ L → n.1 = 1 := by
    intro n hn
    let p : P := e ⟨n.1, hn⟩
    have hp : ((e.symm p : L) : G) = n.1 := by rw [e.symm_apply_apply]
    have key : ∀ x, p * x * p⁻¹ = ph (s n) x := fun x => by rw [← c_L, hp, hs]
    have s1 : s n = 1 := perm_of_conj p (s n) fun x => by rw [key, phx]
    have p1 : p = 1 := by
      refine funext fun j => center_M11 _ fun a => ?_
      have h := congrFun (key (Pi.mulSingle j a)) j
      rw [s1, map_one, MulAut.one_apply] at h
      change p j * (Pi.mulSingle j a : Fin d → M11) j * (p j)⁻¹ = (Pi.mulSingle j a : Fin d → M11) j at h
      rw [Pi.mulSingle_eq_same] at h
      exact mul_inv_eq_iff_eq_mul.1 h
    rw [← hp, p1, map_one]
    rfl
  have f_bij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_one f).2 fun t ht => ?_, fun g => ?_⟩
    · rw [f_apply] at ht
      have hn : t.right.1 ∈ L := by
        rw [eq_inv_of_mul_eq_one_right ht]
        exact inv_mem (SetLike.coe_mem _)
      have h1 := trivial_of _ hn
      rw [h1, mul_one] at ht
      have el : t.left = 1 := by
        have : e.symm t.left = 1 := Subtype.ext ht
        exact e.symm.injective (this.trans (map_one e.symm).symm)
      exact SemidirectProduct.ext el (Subtype.ext h1)
    · obtain ⟨h, t, ht⟩ := hAut (c g)
      let n : G := (((e.symm h : L) : G))⁻¹ * g
      have cn : c n = ph t := by
        refine MulEquiv.ext fun x => ?_
        have h1 : c ((e.symm h : L) : G) (ph t x) = c g x := by rw [c_L, ht, phx]
        have h2 : c n = (c ((e.symm h : L) : G))⁻¹ * c g := by rw [← map_inv, ← map_mul]
        rw [h2, MulAut.mul_apply, ← h1]
        exact (c ((e.symm h : L) : G)).symm_apply_apply _
      refine ⟨⟨h, ⟨n, ⟨t, cn.symm⟩⟩⟩, ?_⟩
      rw [f_apply]
      exact mul_inv_cancel_left _ _
  let E : Gam s ≃* G := MulEquiv.ofBijective f f_bij
  -- the order of `N`
  have cardG : Nat.card G = 7920 ^ d * Nat.card N := by
    rw [← Nat.card_congr E.toEquiv, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
      Nat.card_fun, card_M11, Nat.card_fin]
  have cardN : Nat.card N = L.index := by
    have h := L.card_mul_index
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, card_M11, Nat.card_fin, cardG] at h
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) d) h).symm
  have h3N : ¬ 3 ∣ Nat.card N := cardN ▸ hidx
  have main : ∀ v, v = 5 ∨ v = 8 → F v G := by
    intro v hv
    refine F_of_mulEquiv E (F_wreath s v fun o => ?_)
    obtain ⟨fac, lt, six⟩ := R_facts Old hSuz s hd h3N o
    rw [Nat.card_congr E.toEquiv] at lt
    let R := End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))
    have : Nonempty (Comp o) := ⟨base o⟩
    have : NeZero (Nat.card (Comp o)) := ⟨Nat.card_pos.ne'⟩
    have : Finite (End (base o)) := Finite.of_equiv (base o ⟶ base o) End.homEquiv.symm
    refine ind R fac lt v 1 (by omega) le_rfl ?_
    have he : Even (Nat.card R * 1) := by
      rw [mul_one]
      exact even_iff_two_dvd.2 ((by decide : 2 ∣ 6).trans six)
    have h3 : 3 ∣ Nat.card R * 1 := by
      rw [mul_one]
      exact (by decide : 3 ∣ 6).trans six
    exact ⟨Or.inl he, Or.inl h3, fun _ => Or.inr (by omega)⟩
  exact ⟨main 5 (Or.inl rfl), main 8 (Or.inr rfl)⟩

/-- **Adding `M11`** (the paper's `R(M11)` with `all:add`). -/
theorem add_M11
    (hHP : ∀ (H : Type) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h2gen : ∀ (H : Type) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ∃ a b : H, Subgroup.closure {a, b} = ⊤)
    (h23 : ∀ (H : Type) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h346 : ∀ (H : Type) [Group H] [Finite H], ¬ CyclicSylow2 H → ¬ 3 ∣ Nat.card H →
      F 3 H → F 4 H → F 6 H → Satisfies H)
    (h4568 : ∀ (H : Type) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (Old : ∀ (T : Type) [Group T], Prop)
    (hIso : ∀ (A B : Type) [Group A] [Group B], (A ≃* B) → Old A → Old B)
    (hSuz : ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card T → Old T)
    (hOld : ∀ (H : Type) [Group H] [Finite H], Factors Old H → Satisfies H)
    (hMult : ∀ d, (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5) → ∀ (E : Type) [Group E] [Finite E]
      (p : E →* (Fin d → M11)), Function.Surjective p → p.ker ≤ Subgroup.center E → IsCyclic p.ker →
      IsPGroup 2 p.ker → ⁅(⊤ : Subgroup E), (⊤ : Subgroup E)⁆ = ⊤ → p.ker = ⊥)
    (hAut : ∀ d, (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5) → ∀ f : MulAut (Fin d → M11),
      ∃ (g : Fin d → M11) (s : Equiv.Perm (Fin d)), ∀ x, f x = g * (fun j => x (s.symm j)) * g⁻¹)
    (G : Type) [Group G] [Finite G] (hG : Factors (fun T _ => Old T ∨ Nonempty (T ≃* M11)) G) :
    Satisfies G := by
  refine add_type hHP hFT h2gen h23 h3' h346 h4568 Old hIso hSuz hOld M11 (four_six h23).1
    (four_six h23).2 ?_ G hG
  intro G _ _ D' L hfac hshape hd ind
  obtain ⟨d, p, hp, hker, hd, -⟩ := hd
  have := hshape.normal_L
  have := hshape.normal_D
  have := hshape.cyclic
  have kerD : p.ker ≤ D'.subgroupOf L := fun x hx => (hker x).1 hx
  have cyc : IsCyclic p.ker := by
    have : IsCyclic (D'.subgroupOf L) :=
      isCyclic_of_injective (G' := D')
        { toFun := fun x => ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
        fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : D' => (z : G)) h))
    exact Subgroup.isCyclic_of_le kerD
  have two : IsPGroup 2 p.ker := by
    have h2 : IsPGroup 2 (D'.subgroupOf L) := hshape.two_group.comap_of_injective L.subtype
      L.subtype_injective
    exact h2.to_le kerD
  have cen : p.ker ≤ Subgroup.center L := fun x hx => by
    refine Subgroup.mem_center_iff.2 fun y => Subtype.ext ?_
    exact hshape.centralizes y.1 y.2 x.1 ((hker x).1 hx)
  have perf : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ := by
    refine Subgroup.map_injective L.subtype_injective ?_
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact hshape.perfect
  have bot := hMult d hd L p hp cen cyc two perf
  let e : L ≃* (Fin d → M11) := MulEquiv.ofBijective p ⟨(MonoidHom.ker_eq_bot_iff p).1 bot, hp⟩
  exact five_eight_M11 Old hSuz L d (by omega) e hshape.index_three (hAut d hd) ind

end Mathieu11

end HPA

end
