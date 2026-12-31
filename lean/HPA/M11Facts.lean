-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.M11
public import HPA.M11FactsSols2
public import HPA.PowerFacts

/-! # `M11` is simple, its automorphisms are inner, its `2`-multiplier is trivial

Nothing about `M11` is assumed.  Simplicity: a nontrivial normal subgroup meets a Sylow subgroup, and each
element of the four Sylow subgroups has conjugates whose products give both generators (`chk_certs`).  Inner
automorphisms: the image of the involution `genX` is a conjugate of it, and then the image of `genY` is
determined as follows: the image of `c = genX genY`, of order eleven, is conjugate into the powers of `c`
(Sylow), and three relations leave only conjugates (`chk_sols`).  Multiplier: a Sylow `2`-subgroup is
semidihedral (`PowerFacts.mult_of_semidihedral`). -/

@[expose] public noncomputable section

namespace HPA

namespace Mathieu11

open HPT M11Data Subgroup

attribute [local irreducible] comp dig enc elt key cellList ds vs reps perm id0 certs invols sdInv sols cPows sdList

theorem chk_sols : ((cPows.drop 1).all fun p => invols.all (solOk p)) = true := by
  have len : cPows.length = 11 := by rw [chk_cPows, List.length_map, List.length_range]
  have split : cPows.drop 1 =
      (cPows.drop 1).take 4 ++ ((cPows.drop 5).take 3 ++ (cPows.drop 8).take 3) := by
    have h1 : (cPows.drop 8).take 3 = cPows.drop 8 :=
      List.take_of_length_le (by rw [List.length_drop, len])
    have h2 : (cPows.drop 5).drop 3 = cPows.drop 8 := by rw [List.drop_drop]
    have h3 : (cPows.drop 1).drop 4 = cPows.drop 5 := by rw [List.drop_drop]
    rw [h1, ← h2, List.take_append_drop, ← h3, List.take_append_drop]
  refine (congrArg (fun l => l.all fun p => invols.all (solOk p)) split).trans ?_
  rw [List.all_append, List.all_append, chk_sols0, chk_sols1, chk_sols2]
  rfl

/-! ## Elements and codes -/

theorem elt_mem {w : Nat} (hw : w < 7920) : perm (elt w) ∈ M11 := by
  obtain ⟨-, h | ⟨a, ha, r, hr, b, hb, e⟩⟩ := elt_spec hw
  · exact d_mem h
  · rw [e, perm_cell ha hr hb]
    exact mul_mem (mul_mem (v_mem ha) (r_mem hr)) (v_mem hb)

theorem elt_surj (m : M11) : ∃ w < 7920, perm (elt w) = m.1 := by
  have at_ : ∀ c, Valid c → perm c = m.1 → (∃ w < 7920, elt w = c) → ∃ w < 7920, perm (elt w) = m.1 := by
    rintro c - e ⟨w, hw, rfl⟩
    exact ⟨w, hw, e⟩
  rcases place_of_mem m.2 with ⟨d, hd, e⟩ | ⟨a, ha, r, hr, b, hb, e⟩
  · obtain ⟨n, hn, e'⟩ := List.mem_iff_getElem.1 hd
    rw [chk_len.1] at hn
    refine at_ d (valid_d hd) e ⟨n, by omega, ?_⟩
    unfold elt
    rw [ite_eq_left hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [chk_len.1]; exact hn),
      Option.getD_some, e']
  · obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.1 hr
    obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.1 hb
    rw [chk_len.2.2.1] at hi
    rw [chk_len.2.1] at hj hk
    refine at_ (comp a (comp r b)) (valid_comp (valid_v ha) (valid_comp (valid_r hr) (valid_v hb)))
      ((perm_cell ha hr hb).trans e.symm) ⟨144 + 81 * i + 9 * j + k, by omega, ?_⟩
    have h1 : (144 + 81 * i + 9 * j + k - 144) / 9 % 9 = j := by omega
    have h2 : (144 + 81 * i + 9 * j + k - 144) % 9 = k := by omega
    have h3 : (144 + 81 * i + 9 * j + k - 144) / 81 = i := by omega
    have g : ∀ (l : List Nat) (n : Nat) (h : n < l.length), l.getD n id0 = l[n] := fun l n h => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    unfold elt
    rw [ite_eq_right (by omega), h1, h2, h3, g vs j (by rw [chk_len.2.1]; exact hj),
      g vs k (by rw [chk_len.2.1]; exact hk), g reps i (by rw [chk_len.2.2.1]; exact hi), ei, ej, ek]

def el (w : Nat) (hw : w < 7920) : M11 := ⟨perm (elt w), elt_mem hw⟩

/-- `x` is the element with code `c`. -/
def Cd (x : M11) (c : Nat) : Prop := Valid c ∧ x.1 = perm c

theorem cd_el (w : Nat) (hw : w < 7920) : Cd (el w hw) (elt w) := ⟨(elt_spec hw).1, rfl⟩

theorem cd_one : Cd 1 id0 := ⟨valid_id, by rw [perm_id]; rfl⟩

theorem cd_mul {x y : M11} {a b : Nat} (hx : Cd x a) (hy : Cd y b) : Cd (x * y) (comp a b) :=
  ⟨valid_comp hx.1 hy.1, by rw [perm_comp hx.1 hy.1, Subgroup.coe_mul, hx.2, hy.2]⟩

theorem cd_inj {x y : M11} {a : Nat} (hx : Cd x a) (hy : Cd y a) : x = y :=
  Subtype.ext (hx.2.trans hy.2.symm)

theorem cd_code {x y : M11} {a b : Nat} (hx : Cd x a) (hy : Cd y b) (h : x = y) : a = b :=
  perm_inj hx.1 hy.1 (by rw [← hx.2, ← hy.2, h])

theorem cd_pow {x : M11} {c : Nat} (hx : Cd x c) (k : Nat) : Cd (x ^ k) (powC c k) := by
  induction k with
  | zero => exact cd_one
  | succ k ih =>
    have e : powC c (k + 1) = comp (powC c k) c := by
      rw [powC, List.range_succ, List.foldl_append]
      rfl
    rw [e, pow_succ]
    exact cd_mul ih hx

def gX : M11 := ⟨perm genX, Subgroup.subset_closure (Set.mem_insert _ _)⟩

def gY : M11 := ⟨perm genY, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

theorem cd_gX : Cd gX genX := ⟨valid_gen.1, rfl⟩

theorem cd_gY : Cd gY genY := ⟨valid_gen.2, rfl⟩

theorem generate : Subgroup.closure ({gX, gY} : Set M11) = ⊤ := by
  have e : ({gX, gY} : Set M11) = (fun x : M11 => (x : Equiv.Perm (Fin 11))) ⁻¹' gens := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage, gens, Subtype.ext_iff]
    rfl
  rw [e]
  exact Subgroup.closure_closure_coe_preimage

theorem pair_spec {p : Nat × Nat} (h : pairOk p = true) :
    ∃ g : M11, ∀ (x : M11) (c : Nat), Cd x c → Cd (g * x * g⁻¹) (conjC c p) := by
  simp only [pairOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have inv : (el p.1 h1)⁻¹ = el p.2 h2 := by
    refine inv_eq_of_mul_eq_one_right (cd_inj (cd_mul (cd_el _ h1) (cd_el _ h2)) ?_)
    rw [h3]
    exact cd_one
  refine ⟨el p.1 h1, fun x c hx => ?_⟩
  rw [inv, mul_assoc]
  exact cd_mul (cd_el _ h1) (cd_mul hx (cd_el _ h2))

/-! ## Simplicity -/

theorem cert_top (N : Subgroup M11) [N.Normal] (y : M11) (c : Nat) (hy : y ∈ N) (cy : Cd y c)
    (hc : c ∈ certs.map (·.1)) : N = ⊤ := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
  have ok := List.all_eq_true.1 chk_certs t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨-, ha⟩, hb⟩, ex⟩, ey⟩ := ok
  have prod : ∀ (l : List (Nat × Nat)), (∀ p ∈ l, pairOk p = true) →
      ∀ (z : M11) (a : Nat), z ∈ N → Cd z a →
        ∃ w ∈ N, Cd w (l.foldl (fun c p => comp c (conjC t.1 p)) a) := by
    intro l
    induction l with
    | nil => exact fun _ z a hz ha => ⟨z, hz, ha⟩
    | cons p l ih =>
      intro hl z a hz ha
      obtain ⟨g, hg⟩ := pair_spec (hl p (List.mem_cons_self ..))
      exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ _
        (mul_mem hz ((inferInstance : N.Normal).conj_mem y hy g)) (cd_mul ha (hg y _ cy))
  have gen : ∀ (l : List (Nat × Nat)) (x : M11) (a : Nat), l.all pairOk = true → Cd x a →
      prodC t.1 l = a → x ∈ N := by
    intro l x a hl hx e
    obtain ⟨w, hw, cw⟩ := prod l (List.all_eq_true.1 hl) 1 id0 (one_mem _) cd_one
    change Cd w (prodC t.1 l) at cw
    rw [e] at cw
    exact cd_inj cw hx ▸ hw
  have mx := gen _ gX _ ha cd_gX ex
  have my := gen _ gY _ hb cd_gY ey
  rw [eq_top_iff, ← generate, closure_le]
  rintro z (rfl | rfl)
  exacts [mx, my]

/-- An element of order `p` is conjugate into every subgroup of order `p ^ k`, the full `p`-part. -/
theorem exists_conj (p k : Nat) [Fact p.Prime] (y : M11) (ho : orderOf y = p) (P : Subgroup M11)
    (hP : Nat.card P = p ^ k) (hmax : ¬ p ^ (k + 1) ∣ 7920) : ∃ g : M11, g⁻¹ * y * g ∈ P := by
  have pY : IsPGroup p (zpowers y) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ho, pow_one])
  obtain ⟨Q, hQ⟩ := pY.exists_le_sylow
  obtain ⟨R, hR⟩ := (IsPGroup.of_card hP).exists_le_sylow
  have eR : P = R.toSubgroup := by
    refine eq_of_le_of_card_ge hR ?_
    obtain ⟨n, hn⟩ := R.isPGroup.exists_card_eq
    have dv : p ^ n ∣ 7920 := by
      rw [← hn, ← card_M11]
      exact R.toSubgroup.card_subgroup_dvd_card
    rw [hn, hP]
    refine Nat.pow_le_pow_right (Fact.out : p.Prime).pos ?_
    by_contra h
    exact hmax ((pow_dvd_pow p (by omega)).trans dv)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq M11 R Q
  refine ⟨g, ?_⟩
  have m : y ∈ Q.toSubgroup := hQ (mem_zpowers y)
  rw [← hg, Sylow.coe_subgroup_smul, mem_pointwise_smul_iff_inv_smul_mem] at m
  rw [eR]
  rwa [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv] at m

theorem meets (N : Subgroup M11) [N.Normal] (p k : Nat) [Fact p.Prime] (y : M11) (hy : y ∈ N)
    (ho : orderOf y = p) (P : Subgroup M11) (hP : Nat.card P = p ^ k)
    (hmax : ¬ p ^ (k + 1) ∣ 7920) : ∃ z ∈ N, z ∈ P ∧ z ≠ 1 := by
  obtain ⟨g, hg⟩ := exists_conj p k y ho P hP hmax
  refine ⟨g⁻¹ * y * g, (inferInstance : N.Normal).conj_mem' y hy g, hg, fun e => ?_⟩
  have : y = 1 := by
    have := congrArg (fun z => g * z * g⁻¹) e
    simpa [mul_assoc] using this
  rw [this, orderOf_one] at ho
  exact (Fact.out : p.Prime).one_lt.ne ho

def S' : M11 := ⟨perm sdS, d_mem chk_sd.1⟩

def T' : M11 := ⟨perm sdT, d_mem chk_sd.2.1⟩

theorem cd_S : Cd S' sdS := ⟨valid_d chk_sd.1, rfl⟩

theorem cd_T : Cd T' sdT := ⟨valid_d chk_sd.2.1, rfl⟩

theorem order_S : orderOf S' = 8 := by
  obtain ⟨-, -, -, -, -, h8, h4, -⟩ := chk_sd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime_pow (p := 2) (n := 2) (fun h => h4 ?_) ?_
  · exact cd_code (cd_pow cd_S 4) cd_one h
  · refine cd_inj (cd_pow cd_S 8) ?_
    rw [h8]
    exact cd_one

theorem T_sq : T' * T' = 1 := by
  refine cd_inj (cd_mul cd_T cd_T) ?_
  rw [chk_sd.2.2.2.2.2.2.2.1]
  exact cd_one

theorem TST : T' * S' * T' = S' ^ 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := chk_sd
  have c3 : Cd (S' ^ 3) (comp sdS (comp sdS sdS)) := by
    rw [show S' ^ 3 = S' * (S' * S') by rw [pow_succ', pow_two]]
    exact cd_mul cd_S (cd_mul cd_S cd_S)
  rw [mul_assoc]
  refine cd_inj (cd_mul cd_T (cd_mul cd_S cd_T)) ?_
  rw [h]
  exact c3

theorem mem_sd (x : M11) (hx : x ∈ closure ({S', T'} : Set M11)) : ∃ c ∈ sdList, Cd x c := by
  obtain ⟨-, -, -, h1, hcl, -⟩ := chk_sd
  have step : ∀ a, ∀ g ∈ ({S', T'} : Set M11), (∃ c ∈ sdList, Cd a c) → ∃ c ∈ sdList, Cd (a * g) c := by
    rintro a g hg ⟨c, hc, ca⟩
    rcases hg with rfl | rfl
    · exact ⟨_, (hcl c hc).1, cd_mul ca cd_S⟩
    · exact ⟨_, (hcl c hc).2, cd_mul ca cd_T⟩
  induction hx using Subgroup.closure_induction_right with
  | one => exact ⟨id0, h1, cd_one⟩
  | mul_right a _ g hg ih => exact step a g hg ih
  | mul_inv_cancel a _ g hg ih =>
    have pow : ∀ n, ∃ c ∈ sdList, Cd (a * g ^ n) c := by
      intro n
      induction n with
      | zero => simpa using ih
      | succ n ihn =>
        rw [pow_succ, ← mul_assoc]
        exact step _ g hg ihn
    have e : g⁻¹ = g ^ (orderOf g - 1) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
    rw [e]
    exact pow _

theorem card_sd : Nat.card (closure ({S', T'} : Set M11)) = 16 := by
  obtain ⟨-, -, len, h1, hcl, -, -, -, -, -, ncom⟩ := chk_sd
  let P := closure ({S', T'} : Set M11)
  have mem : ∀ x ∈ P, ∃ c ∈ sdList, Cd x c := mem_sd
  have le : Nat.card P ≤ 16 := by
    choose f hf hc using fun x : P => mem x.1 x.2
    have inj : Function.Injective fun x : P => (⟨f x, hf x⟩ : {c // c ∈ sdList}) := by
      intro a b e
      have e' : f a = f b := congrArg Subtype.val e
      exact Subtype.ext (cd_inj (hc a) (e' ▸ hc b))
    classical
    have : Finite {c // c ∈ sdList} := (List.finite_toSet sdList).to_subtype
    refine (Nat.card_le_card_of_injective _ inj).trans ?_
    have e : {c // c ∈ sdList} ≃ sdList.toFinset := Equiv.subtypeEquivRight fun c => by simp
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, ← len]
    exact List.toFinset_card_le _
  have sP : S' ∈ P := subset_closure (Set.mem_insert _ _)
  have tP : T' ∈ P := subset_closure (Set.mem_insert_of_mem _ rfl)
  have lt : zpowers S' < P := by
    refine lt_of_le_of_ne (zpowers_le.2 sP) fun e => ncom ?_
    have : T' ∈ zpowers S' := e ▸ tP
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 this
    have com : T' * S' = S' * T' := by
      rw [← hk]
      exact ((Commute.refl S').zpow_left k).eq
    exact cd_code (cd_mul cd_T cd_S) (cd_mul cd_S cd_T) com
  have c8 : Nat.card (zpowers S') = 8 := by rw [Nat.card_zpowers, order_S]
  have dv : 8 ∣ Nat.card P := c8 ▸ card_dvd_of_le lt.le
  have ne : Nat.card P ≠ 8 := fun h => lt.ne (eq_of_le_of_card_ge lt.le (by rw [h, c8]))
  have : 0 < Nat.card P := Nat.card_pos
  change Nat.card P = 16
  omega

theorem isSimple : IsSimpleGroup M11 := by
  have : Nontrivial M11 := Finite.one_lt_card_iff_nontrivial.1 (by rw [card_M11]; decide)
  refine ⟨fun N nN => ?_⟩
  refine or_iff_not_imp_left.2 fun hN => ?_
  have c1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).2 hN
  obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd (ne_of_gt c1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := N) p hpN
  have ho : orderOf (y : M11) = p := by rw [Subgroup.orderOf_coe, hy]
  have pdv : p ∣ 2 ^ 4 * (3 ^ 2 * (5 * 11)) := by
    have : p ∣ Nat.card M11 := hpN.trans N.card_subgroup_dvd_card
    rwa [card_M11] at this
  have cases_ : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11 := by
    have eq_of : ∀ q, q.Prime → p ∣ q → p = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hp hq).1 h
    rcases (Nat.Prime.dvd_mul hp).1 pdv with h | h
    · exact Or.inl (eq_of 2 Nat.prime_two (hp.dvd_of_dvd_pow h))
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact Or.inr (Or.inl (eq_of 3 Nat.prime_three (hp.dvd_of_dvd_pow h)))
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact Or.inr (Or.inr (Or.inl (eq_of 5 (by norm_num) h)))
    · exact Or.inr (Or.inr (Or.inr (eq_of 11 (by norm_num) h)))
  -- an element of `N` with a certificate
  have fin : ∀ (z : M11) (c : Nat), z ∈ N → z ≠ 1 → Cd z c → (c = id0 ∨ c ∈ certs.map (·.1)) → N = ⊤ := by
    intro z c hz hne cz h
    rcases h with rfl | h
    · exact absurd (cd_inj cz cd_one) hne
    · exact cert_top N z c hz cz h
  have cyc : ∀ (c q : Nat) [Fact q.Prime] (w : Nat) (hw : w < 7920), elt w = c → powC c q = id0 → c ≠ id0 →
      c ∈ certs.map (·.1) → p = q → ¬ q ^ 2 ∣ 7920 → N = ⊤ := by
    intro c q _ w hw e hq hne hc epq hmax
    subst epq
    have cz : Cd (el w hw) c := e ▸ cd_el w hw
    have oz : orderOf (el w hw) = p := by
      refine orderOf_eq_prime (cd_inj (cd_pow cz p) (hq ▸ cd_one)) fun h => hne ?_
      exact cd_code cz cd_one h
    have cP : Nat.card (zpowers (el w hw)) = p ^ 1 := by rw [Nat.card_zpowers, oz, pow_one]
    obtain ⟨z, hz, hzP, hz1⟩ := meets N p 1 y.1 y.2 ho _ cP hmax
    have : zpowers z = zpowers (el w hw) := by
      refine eq_of_le_of_card_ge (zpowers_le.2 hzP) ?_
      have dv : orderOf z ∣ p := by
        rw [← oz, ← Nat.card_zpowers (el w hw), ← Subgroup.orderOf_mk z hzP]
        exact orderOf_dvd_natCard _
      have : orderOf z = p :=
        ((Nat.dvd_prime Fact.out).1 dv).resolve_left fun h => hz1 (orderOf_eq_one_iff.1 h)
      rw [Nat.card_zpowers, Nat.card_zpowers, this, oz]
    have mem : el w hw ∈ N := (zpowers_le.2 hz) (this ▸ mem_zpowers _)
    exact cert_top N _ c mem cz hc
  obtain ⟨o5, n5, o11, n11, -, -⟩ := chk_orders
  rcases cases_ with rfl | rfl | rfl | rfl
  · obtain ⟨z, hz, hzP, hz1⟩ := meets N 2 4 y.1 y.2 ho _ card_sd (by decide)
    obtain ⟨c, hc, cz⟩ := mem_sd z hzP
    exact fin z c hz hz1 cz (chk_targets.1 c hc)
  · have cV : Nat.card V = 3 ^ 2 := card_V
    obtain ⟨z, hz, hzP, hz1⟩ := meets N 3 2 y.1 y.2 ho _ cV (by decide)
    obtain ⟨c, hc, e⟩ := hzP
    exact fin z c hz hz1 ⟨valid_v hc, e.symm⟩ (chk_targets.2.1 c hc)
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact cyc five 5 fiveAt chk_five.1 chk_five.2 o5 n5 chk_targets.2.2.1 rfl (by decide)
  · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    exact cyc eleven 11 elevenAt chk_eleven.1 chk_eleven.2 o11 n11 chk_targets.2.2.2 rfl (by decide)

/-! ## Automorphisms -/

theorem involution_conj (m : M11) (m2 : m * m = 1) (m1 : m ≠ 1) : ∃ g : M11, m = g * gX * g⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have om : orderOf m = 2 := orderOf_eq_prime (by rw [pow_two, m2]) m1
  obtain ⟨g, hg⟩ := exists_conj 2 4 m om _ card_sd (by decide)
  obtain ⟨c, hc, cz⟩ := mem_sd _ hg
  have z2 : (g⁻¹ * m * g) * (g⁻¹ * m * g) = 1 := by
    have : (g⁻¹ * m * g) * (g⁻¹ * m * g) = g⁻¹ * (m * m) * g := by group
    rw [this, m2, mul_one, inv_mul_cancel]
  have cc : comp c c = id0 := cd_code (cd_mul cz cz) cd_one z2
  rcases chk_sdInv.2 c hc cc with h | h
  · refine absurd (cd_inj cz (h ▸ cd_one)) fun e => m1 ?_
    have := congrArg (fun z => g * z * g⁻¹) e
    simpa [mul_assoc] using this
  · obtain ⟨t, ht, et⟩ := List.mem_map.1 h
    have o := List.all_eq_true.1 chk_sdInv.1 t ht
    simp only [Bool.and_eq_true, beq_iff_eq] at o
    obtain ⟨k, hk⟩ := pair_spec o.1
    have e : k * gX * k⁻¹ = g⁻¹ * m * g := by
      refine cd_inj (hk _ _ cd_gX) ?_
      rw [o.2, et]
      exact cz
    refine ⟨g * k, ?_⟩
    have : m = g * (g⁻¹ * m * g) * g⁻¹ := by group
    rw [this, ← e]
    group

/-- Every conjugate of `genX` has its code in `invols`. -/
theorem class_mem (h : M11) : ∃ t ∈ invols, Cd (h * gX * h⁻¹) t := by
  have gen : ∀ g ∈ ({gX, gY} : Set M11), ∀ m : M11, (∃ t ∈ invols, Cd m t) →
      ∃ t ∈ invols, Cd (g * m * g⁻¹) t := by
    rintro g hg m ⟨t, ht, cm⟩
    obtain ⟨-, -, -, -, x2, -⟩ := chk_orders
    rcases hg with rfl | rfl
    · have i : gX⁻¹ = gX := inv_eq_of_mul_eq_one_right (cd_inj (cd_mul cd_gX cd_gX) (x2 ▸ cd_one))
      rw [i, mul_assoc]
      exact ⟨_, (chk_class.2 t ht).1, cd_mul cd_gX (cd_mul cm cd_gX)⟩
    · have i : gY⁻¹ = gY ^ 3 := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_succ']
        exact cd_inj (cd_pow cd_gY 4) (chk_orderC.2.2 ▸ cd_one)
      rw [i, mul_assoc]
      exact ⟨_, (chk_class.2 t ht).2, cd_mul cd_gY (cd_mul cm (cd_pow cd_gY 3))⟩
  have mem : h ∈ Subgroup.closure ({gX, gY} : Set M11) := by rw [generate]; exact mem_top h
  have main : ∀ m : M11, (∃ t ∈ invols, Cd m t) → ∃ t ∈ invols, Cd (h * m * h⁻¹) t := by
    have pow : ∀ g ∈ ({gX, gY} : Set M11), ∀ n : Nat, ∀ m : M11, (∃ t ∈ invols, Cd m t) →
        ∃ t ∈ invols, Cd (g ^ n * m * (g ^ n)⁻¹) t := by
      intro g hg n
      induction n with
      | zero => intro m hm; simpa using hm
      | succ n ih =>
        intro m hm
        have e : g ^ (n + 1) * m * (g ^ (n + 1))⁻¹ = g * (g ^ n * m * (g ^ n)⁻¹) * g⁻¹ := by
          rw [pow_succ']
          group
        rw [e]
        exact gen g hg _ (ih m hm)
    induction mem using Subgroup.closure_induction_right with
    | one => intro m hm; simpa using hm
    | mul_right a _ g hg ih =>
      intro m hm
      have e : a * g * m * (a * g)⁻¹ = a * (g * m * g⁻¹) * a⁻¹ := by group
      rw [e]
      exact ih _ (gen g hg m hm)
    | mul_inv_cancel a _ g hg ih =>
      intro m hm
      have i : g⁻¹ = g ^ (orderOf g - 1) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
      have e : a * g⁻¹ * m * (a * g⁻¹)⁻¹ = a * (g⁻¹ * m * (g⁻¹)⁻¹) * a⁻¹ := by group
      rw [e]
      refine ih _ ?_
      rw [i]
      exact pow g hg _ m hm
  exact main gX ⟨genX, chk_class.1, cd_gX⟩

theorem word_cd (l : List Bool) (x y : M11) (a b : Nat) (hx : Cd x a) (hy : Cd y b) :
    Cd (l.foldl (fun r s => r * cond s y x) 1) (wordC a b l) := by
  have : ∀ (l : List Bool) (r : M11) (c : Nat), Cd r c →
      Cd (l.foldl (fun r s => r * cond s y x) r) (l.foldl (fun c s => comp c (cond s b a)) c) := by
    intro l
    induction l with
    | nil => exact fun r c h => h
    | cons s l ih =>
      intro r c h
      refine ih _ _ (cd_mul h ?_)
      cases s
      exacts [hx, hy]
  exact this l 1 id0 cd_one

theorem word_hom (f : MulAut M11) (l : List Bool) (x y : M11) :
    f (l.foldl (fun r s => r * cond s y x) 1) = l.foldl (fun r s => r * cond s (f y) (f x)) 1 := by
  have : ∀ (l : List Bool) (r : M11), f (l.foldl (fun r s => r * cond s y x) r) =
      l.foldl (fun r s => r * cond s (f y) (f x)) (f r) := by
    intro l
    induction l with
    | nil => exact fun r => rfl
    | cons s l ih =>
      intro r
      simp only [List.foldl_cons]
      rw [ih, map_mul]
      cases s <;> rfl
  rw [this, map_one]

/-- **Every automorphism of `M11` is inner.** -/
theorem inner (f : MulAut M11) : ∃ g : M11, ∀ x, f x = g * x * g⁻¹ := by
  obtain ⟨-, -, -, -, x2, x1⟩ := chk_orders
  have X2 : gX * gX = 1 := cd_inj (cd_mul cd_gX cd_gX) (x2 ▸ cd_one)
  have X1 : gX ≠ 1 := fun h => x1 (cd_code cd_gX cd_one h)
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let c : M11 := gX * gY
  have cc : Cd c (comp genX genY) := cd_mul cd_gX cd_gY
  have oc : orderOf c = 11 := by
    refine orderOf_eq_prime (cd_inj (cd_pow cc 11) (chk_orderC.1 ▸ cd_one)) fun h => ?_
    exact chk_orderC.2.1 (cd_code cc cd_one h)
  -- the image of `c` is conjugate to a power of `c`
  obtain ⟨g, hg⟩ := exists_conj 11 1 (f c) (by rw [MulEquiv.orderOf_eq, oc]) (zpowers c)
    (by rw [Nat.card_zpowers, oc, pow_one]) (by decide)
  obtain ⟨k, hk, ek⟩ : ∃ k < 11, c ^ k = g⁻¹ * f c * g := by
    have m : g⁻¹ * f c * g ∈ Submonoid.powers c := mem_powers_iff_mem_zpowers.2 hg
    obtain ⟨n, hn⟩ := m
    refine ⟨n % 11, Nat.mod_lt _ (by decide), ?_⟩
    have := pow_mod_orderOf c n
    rw [oc] at this
    rw [this]
    exact hn
  let f' : MulAut M11 := (MulAut.conj g)⁻¹ * f
  have f'_apply : ∀ x, f' x = g⁻¹ * f x * g := fun x => by
    change (MulAut.conj g).symm (f x) = _
    rw [MulAut.conj_symm_apply]
  have fc : f' c = c ^ k := by rw [f'_apply, ek]
  -- the image of the involution is an involution
  have a2 : f' gX * f' gX = 1 := by rw [← map_mul, X2, map_one]
  have a1 : f' gX ≠ 1 := fun h => X1 (f'.injective (h.trans (map_one f').symm))
  obtain ⟨h, hh⟩ := involution_conj _ a2 a1
  obtain ⟨t, ht, ct⟩ := class_mem h
  rw [← hh] at ct
  have cp : Cd (c ^ k) (powC (comp genX genY) k) := cd_pow cc k
  have k0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at ek
    have h1 : f c = 1 := by
      have := congrArg (fun z => g * z * g⁻¹) ek
      simpa [mul_assoc] using this.symm
    have : c = 1 := f.injective (h1.trans (map_one f).symm)
    rw [this, orderOf_one] at oc
    exact absurd oc (by decide)
  have mp : powC (comp genX genY) k ∈ cPows.drop 1 := by
    have e : cPows.drop 1 = (List.range' 1 10).map (powC (comp genX genY)) := by
      rw [chk_cPows, ← List.map_drop, List.range_eq_range', List.drop_range']
    rw [e]
    exact List.mem_map.2 ⟨k, List.mem_range'_1.2 ⟨by omega, by omega⟩, rfl⟩
  have ey : f' gY = f' gX * c ^ k := by
    have : gY = gX * c := by
      change gY = gX * (gX * gY)
      rw [← mul_assoc, X2, one_mul]
    rw [this, map_mul, fc]
  have cy : Cd (f' gY) (comp t (powC (comp genX genY) k)) := ey ▸ cd_mul ct cp
  have y4 : gY ^ 4 = 1 := cd_inj (cd_pow cd_gY 4) (chk_orderC.2.2 ▸ cd_one)
  have q4 : comp (comp (comp t (powC (comp genX genY) k)) (comp t (powC (comp genX genY) k)))
      (comp (comp t (powC (comp genX genY) k)) (comp t (powC (comp genX genY) k))) = id0 := by
    refine cd_code (cd_mul (cd_mul cy cy) (cd_mul cy cy)) cd_one ?_
    have : f' gY * f' gY * (f' gY * f' gY) = f' (gY ^ 4) := by
      rw [map_pow, pow_succ, pow_succ, pow_two]
      simp only [mul_assoc]
    rw [this, y4, map_one]
  have holds : (rels.all fun r => powC (wordC t (comp t (powC (comp genX genY) k)) r.1) r.2 == id0) =
      true := by
    refine List.all_eq_true.2 fun r hr => ?_
    have o := List.all_eq_true.1 chk_rels r hr
    rw [beq_iff_eq] at o ⊢
    have h1 : (r.1.foldl (fun r s => r * cond s gY gX) (1 : M11)) ^ r.2 = 1 :=
      cd_inj (cd_pow (word_cd r.1 gX gY _ _ cd_gX cd_gY) r.2) (o ▸ cd_one)
    have h2 := congrArg f' h1
    rw [map_pow, map_one, word_hom] at h2
    exact cd_code (cd_pow (word_cd r.1 (f' gX) (f' gY) _ _ ct cy) r.2) cd_one h2
  have ok := List.all_eq_true.1 (List.all_eq_true.1 chk_sols _ mp) t ht
  simp only [solOk, q4, holds, bne_self_eq_false, Bool.not_true, Bool.false_or, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨q, hq, e1, e2⟩ := ok
  have o := List.all_eq_true.1 chk_sols_list q hq
  simp only [Bool.and_eq_true, beq_iff_eq] at o
  obtain ⟨⟨o1, o2⟩, o3⟩ := o
  obtain ⟨d, hd⟩ := pair_spec o1
  have dx : d * gX * d⁻¹ = f' gX := by
    refine cd_inj (hd _ _ cd_gX) ?_
    rw [o2, e1]
    exact ct
  have dc : d * c * d⁻¹ = f' c := by
    refine cd_inj (hd _ _ cc) ?_
    rw [o3, e2, fc]
    exact cp
  have all : ∀ x, f' x = d * x * d⁻¹ := by
    have : f'.toMonoidHom = (MulAut.conj d).toMonoidHom := by
      refine MonoidHom.eq_of_eqOn_dense generate ?_
      rintro z (rfl | rfl)
      · exact dx.symm
      · change f' gY = d * gY * d⁻¹
        have : gY = gX * c := by
          change gY = gX * (gX * gY)
          rw [← mul_assoc, X2, one_mul]
        rw [this, map_mul, ← dx, ← dc]
        group
    exact fun x => DFunLike.congr_fun this x
  refine ⟨g * d, fun x => ?_⟩
  have h := all x
  rw [f'_apply] at h
  have : f x = g * (d * x * d⁻¹) * g⁻¹ := by
    rw [← h]
    group
  rw [this]
  group

/-! ## The multiplier -/

theorem mult (E : Type) [Group E] [Finite E] (p : E →* M11) (hp : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center E) (h2 : IsPGroup 2 p.ker)
    (hperf : ⁅(⊤ : Subgroup E), (⊤ : Subgroup E)⁆ = ⊤) : p.ker = ⊥ := by
  refine PowerFacts.mult_of_semidihedral S' T' order_S T_sq TST ?_ E p hp hc h2 hperf
  have h := (closure ({S', T'} : Set M11)).card_mul_index
  rw [card_sd, card_M11] at h
  have : (closure ({S', T'} : Set M11)).index = 495 := by omega
  rw [this]
  decide

end Mathieu11

end HPA

end
