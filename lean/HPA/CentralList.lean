-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.DoubleLift
public import HPT.Parity
public import HPA.SixPoint
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Restoring the centre (the shift lemma, `all:shift`)

A list `x i * y i = z i` on three sets of a group, whose first and third sets are invariant under left
multiplication by an involution `a`, lifts to a list on the full preimages in a central extension with
cyclic kernel of order a power of two. -/

@[expose] public section

universe u w

namespace HPA

open HPT

/-- A fixed-point-free involution `f` preserving `S`, with `g i + g (f i) = c` on `S`: the set `S` has
`2 * m` elements and `g` sums to `m • c` on it. -/
theorem sum_involution_pairs {ι : Type w} [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (f : ι → ι) (g : ι → M) (c : M) (hff : ∀ i, f (f i) = i) (hne : ∀ i, f i ≠ i) (S : Finset ι)
    (hS : ∀ i ∈ S, f i ∈ S) (hg : ∀ i ∈ S, g i + g (f i) = c) :
    ∃ m : ℕ, S.card = 2 * m ∧ ∑ i ∈ S, g i = m • c := by
  induction S using Finset.strongInduction with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨0, by simp, by simp⟩
  have hfi : f i ∈ S.erase i := Finset.mem_erase.2 ⟨hne i, hS i hi⟩
  have hsub : (S.erase i).erase (f i) ⊂ S :=
    lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hi)
  obtain ⟨m, hm, hs⟩ := ih _ hsub
    (fun j hj => by
      simp only [Finset.mem_erase] at hj ⊢
      refine ⟨fun e => hj.2.1 ?_, fun e => hj.1 ?_, hS j hj.2.2⟩
      · rw [← hff j, e, hff]
      · rw [← hff j, e])
    (fun j hj => hg j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)))
  refine ⟨m + 1, ?_, ?_⟩
  · have h1 := Finset.card_erase_add_one hfi
    have h2 := Finset.card_erase_add_one hi
    omega
  · rw [← Finset.add_sum_erase S g hi, ← Finset.add_sum_erase _ g hfi, hs, ← add_assoc, hg i hi,
      succ_nsmul']

/-- The parity step: bits on the rows of the two copies, with sum zero in every row, and with sum
`1 + d k i` at the two ends of the edge `(k, i)`, which joins row `p k i` of copy `0` to row `i` of
copy `1`. Here `p 0` and `p 2` are fixed-point-free involutions, `p 1` is the identity, `d 1 = 0` and
`d k i + d k (p k i) = e` for `k = 0, 2`. -/
theorem exists_row_bits {ι : Type w} [Finite ι] (p : Fin 3 → ι → ι) (d : Fin 3 → ι → ZMod 2)
    (e : ZMod 2) (hpp : ∀ k i, p k (p k i) = i) (hp1 : ∀ i, p 1 i = i) (hp0 : ∀ i, p 0 i ≠ i)
    (hp2 : ∀ i, p 2 i ≠ i) (hd1 : ∀ i, d 1 i = 0) (hd0 : ∀ i, d 0 i + d 0 (p 0 i) = e)
    (hd2 : ∀ i, d 2 i + d 2 (p 2 i) = e) :
    ∃ b : Fin 3 → ι × ZMod 2 → ZMod 2, (∀ r, ∑ k, b k r = 0) ∧
      ∀ k i, b k (p k i, 0) + b k (i, 1) = 1 + d k i := by
  classical
  have := Fintype.ofFinite ι
  let src : Fin 3 × ι → ι × ZMod 2 := fun q => (p q.1 q.2, 0)
  let tgt : Fin 3 × ι → ι × ZMod 2 := fun q => (q.2, 1)
  let β : ι × ZMod 2 → ZMod 2 := fun v => ∑ q, if tgt q = v then d q.1 q.2 else 0
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  have sum1 : ∀ (i : ι) (g : Fin 3 × ι → ZMod 2),
      (∑ q, if tgt q = (i, 1) then g q else 0) = ∑ k, g (k, i) := by
    intro i g
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [tgt]
  have sum0 : ∀ (i : ι) (g : Fin 3 × ι → ZMod 2), (∑ q, if tgt q = (i, 0) then g q else 0) = 0 := by
    intro i g
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [tgt, h10]
  have ssum0 : ∀ (j : ι) (g : Fin 3 × ι → ZMod 2),
      (∑ q, if src q = (j, 0) then g q else 0) = ∑ k, g (k, p k j) := by
    intro j g
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∀ i, (p k i = j) ↔ i = p k j := fun i =>
      ⟨fun h => by rw [← h, hpp], fun h => by rw [h, hpp]⟩
    simp [src, this]
  have ssum1 : ∀ (j : ι) (g : Fin 3 × ι → ZMod 2), (∑ q, if src q = (j, 1) then g q else 0) = 0 := by
    intro j g
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [src, h10.symm]
  obtain ⟨x, hx⟩ := (parity_graph src tgt β).2 (by
    intro v₀
    let J : ι × ZMod 2 → Prop := fun v => Joined src tgt v v₀
    have hJe : ∀ q, J (src q) ↔ J (tgt q) := fun q =>
      ⟨fun h => ((Relation.EqvGen.rel _ _ ⟨q, rfl, rfl⟩).symm _ _).trans _ _ _ h,
        fun h => (Relation.EqvGen.rel _ _ ⟨q, rfl, rfl⟩).trans _ _ _ h⟩
    let S : Finset ι := Finset.univ.filter fun i => J (i, 1)
    have hcop : ∀ i, J (i, 0) ↔ J (i, 1) := fun i => by
      have h := hJe (1, i)
      simpa [src, tgt, hp1] using h
    have hinv : ∀ k, ∀ i ∈ S, p k i ∈ S := by
      intro k i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (hcop _).1 ((hJe (k, i)).2 hi)
    obtain ⟨m, hm, h0⟩ := sum_involution_pairs (p 0) (d 0) e (hpp 0) hp0 S (hinv 0)
      fun i _ => hd0 i
    obtain ⟨m', hm', h2⟩ := sum_involution_pairs (p 2) (d 2) e (hpp 2) hp2 S (hinv 2)
      fun i _ => hd2 i
    obtain rfl : m' = m := by omega
    have hL : (∑ v, if J v then β v else 0) = ∑ i ∈ S, ∑ k, d k i := by
      rw [Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0' : β (i, 0) = 0 := sum0 i _
      have h1' : β (i, 1) = ∑ k, d k i := sum1 i _
      change ∑ c : Fin 2, _ = _
      rw [Fin.sum_univ_two]
      change (if J (i, 0) then β (i, 0) else 0) + (if J (i, 1) then β (i, 1) else 0) = _
      rw [h0', h1', ite_self, zero_add]
    have hR : (∑ q, if J (src q) then (1 : ZMod 2) else 0) = ∑ i ∈ S, ∑ _k : Fin 3, 1 := by
      rw [Fintype.sum_prod_type_right, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hJe, tgt]
      split_ifs <;> simp
    change (∑ v, if J v then β v else 0) = ∑ q, if J (src q) then (1 : ZMod 2) else 0
    have three : (∑ _k : Fin 3, (1 : ZMod 2)) = 1 := by decide
    rw [hL, hR, three]
    simp only [Fin.sum_univ_three, hd1, add_zero, Finset.sum_add_distrib]
    have even0 : ((2 * m' : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    rw [h0, h2, Finset.sum_const, hm', ← add_nsmul, ← two_mul, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      even0, zero_mul])
  refine ⟨fun k r => if r.2 = 0 then x (k, p k r.1) else x (k, r.1) + 1 + d k r.1, ?_, ?_⟩
  · rintro ⟨j, c⟩
    rcases h01 c with rfl | rfl
    · have h : (∑ q, if src q = (j, 0) then x q else 0) +
          (∑ q, if tgt q = (j, 0) then x q + 1 else 0) = β (j, 0) := by convert hx (j, 0)
      rw [ssum0, sum0, add_zero, show β (j, 0) = 0 from sum0 j _] at h
      simpa using h
    · have h : (∑ q, if src q = (j, 1) then x q else 0) +
          (∑ q, if tgt q = (j, 1) then x q + 1 else 0) = β (j, 1) := by convert hx (j, 1)
      rw [ssum1, sum1, zero_add, show β (j, 1) = ∑ k, d k j from sum1 j _] at h
      simp only [ite_eq_right h10, Finset.sum_add_distrib] at h ⊢
      rw [h, two]
  · intro k i
    simp only [ite_true, ite_eq_right h10, hpp]
    have : ∀ a b : ZMod 2, a + (a + 1 + b) = 1 + b := by decide
    exact this _ _

/-- One column of the doubled list covers the full preimage of its set. -/
theorem bijOn_column {E G : Type u} [Group E] [Group G] {s : E} {π : E →* G}
    (hπ : CentralQuotient s π) {ι : Type w} (φ : ι → G) (hφ : Function.Injective φ) (p : ι → ι)
    (hpp : ∀ i, p (p i) = i) (v : ι × ZMod 2 → E) (h0 : ∀ i, π (v (i, 0)) = φ i)
    (h1 : ∀ i, π (v (i, 1)) = φ (p i)) (hne : ∀ i, v (p i, 0) ≠ v (i, 1)) :
    Set.BijOn v Set.univ (π ⁻¹' Set.range φ) := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have pinj : Function.Injective p := Function.LeftInverse.injective hpp
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, c⟩ -
    rcases h01 c with rfl | rfl
    · exact ⟨i, (h0 i).symm⟩
    · exact ⟨p i, (h1 i).symm⟩
  · rintro ⟨i, c⟩ - ⟨j, c'⟩ - h
    have hq := congrArg π h
    rcases h01 c with rfl | rfl <;> rcases h01 c' with rfl | rfl
    · rw [h0, h0] at hq
      rw [hφ hq]
    · rw [h0, h1] at hq
      rw [hφ hq] at h
      exact absurd h (hne j)
    · rw [h1, h0] at hq
      rw [← hφ hq] at h
      exact absurd h.symm (hne i)
    · rw [h1, h1] at hq
      rw [pinj (hφ hq)]
  · rintro g ⟨j, hj⟩
    have e : π g = π (v (j, 0)) := by rw [h0, hj]
    rcases (hπ.fib _ _).1 e with h | h
    · exact ⟨(j, 0), trivial, h.symm⟩
    · refine ⟨(p j, 1), trivial, ?_⟩
      have e' : π (v (p j, 1)) = π (v (j, 0)) := by rw [h1, h0, hpp]
      rcases (hπ.fib _ _).1 e' with h' | h'
      · have := hne (p j)
        rw [hpp] at this
        exact absurd h'.symm this
      · rw [h, h']

/-- Left multiplication by an involution `a ≠ 1` that preserves the range of an injective `φ` induces a
fixed-point-free involution of the index set. -/
theorem exists_shift_perm {G : Type u} [Group G] {ι : Type w} (φ : ι → G)
    (hφ : Function.Injective φ) (a : G) (ha1 : a ≠ 1) (ha2 : a * a = 1)
    (hS : (fun g => a * g) '' Set.range φ = Set.range φ) :
    ∃ p : ι → ι, (∀ i, φ (p i) = a * φ i) ∧ (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i := by
  have h : ∀ i, ∃ j, φ j = a * φ i := fun i => by
    have : a * φ i ∈ Set.range φ := by
      rw [← hS]
      exact ⟨φ i, ⟨i, rfl⟩, rfl⟩
    exact this
  choose p hp using h
  refine ⟨p, hp, fun i => hφ ?_, fun i e => ha1 ?_⟩
  · rw [hp, hp, ← mul_assoc, ha2, one_mul]
  · have h := hp i
    rw [e] at h
    exact mul_eq_right.1 h.symm

/-- **The shift lemma for a kernel of order two** (`all:shift`, first step). `π : E →* G` is the quotient
by the central involution `s`. The list `x i * y i = z i` is on the sets `range x`, `range y`, `range z`,
and `a` is an involution with `a * range x = range x` and `a * range z = range z`. Then there is a list in
`E`, indexed by two copies of `ι`, on the full preimages of the three sets. -/
theorem shift_two {E G : Type u} [Group E] [Group G] {s : E} {π : E →* G} (hπ : CentralQuotient s π)
    {ι : Type w} [Finite ι] (x y z : ι → G) (hx : Function.Injective x) (hy : Function.Injective y)
    (hz : Function.Injective z) (hxyz : ∀ i, x i * y i = z i) (a : G) (ha1 : a ≠ 1)
    (ha2 : a * a = 1) (haX : (fun g => a * g) '' Set.range x = Set.range x)
    (haW : (fun g => a * g) '' Set.range z = Set.range z) :
    ∃ x' y' z' : ι × ZMod 2 → E, (∀ r, x' r * y' r = z' r) ∧
      Set.BijOn x' Set.univ (π ⁻¹' Set.range x) ∧ Set.BijOn y' Set.univ (π ⁻¹' Set.range y) ∧
      Set.BijOn z' Set.univ (π ⁻¹' Set.range z) := by
  obtain ⟨σ, hσ, hσσ, hσne⟩ := exists_shift_perm x hx a ha1 ha2 haX
  obtain ⟨τ, hτ, hττ, hτne⟩ := exists_shift_perm z hz a ha1 ha2 haW
  choose α hα using fun i => hπ.surj (x i)
  choose β hβ using fun i => hπ.surj (y i)
  obtain ⟨t, ht⟩ := hπ.surj a
  have htt : π (t * t) = π 1 := by rw [map_mul, ht, ha2, map_one]
  -- the lifts of the rows
  let γ : ι → E := fun i => α i * β i
  have hγ : ∀ i, π (γ i) = z i := fun i => by rw [map_mul, hα, hβ, hxyz]
  -- the discrepancies
  have hdisc : ∀ (φ : ι → G) (f : ι → E) (p : ι → ι), (∀ i, π (f i) = φ i) →
      (∀ i, φ (p i) = a * φ i) → (∀ i, p (p i) = i) →
      ∃ d : ι → ZMod 2, (∀ i, t * f i = sg s (d i) * f (p i)) ∧
        ∀ i, d i + d (p i) = bit (t * t) 1 := by
    intro φ f p hf hp hpp
    have h1 : ∀ i, π (t * f i) = π (f (p i)) := fun i => by rw [map_mul, ht, hf, hf, hp]
    refine ⟨fun i => bit (t * f i) (f (p i)), fun i => hπ.eq_bit (h1 i), fun i => ?_⟩
    have e1 := hπ.eq_bit (h1 i)
    have e2 := hπ.eq_bit (h1 (p i))
    rw [hpp] at e2
    have e3 := hπ.eq_bit htt
    rw [mul_one] at e3
    have key : sg s (bit (t * f i) (f (p i)) + bit (t * f (p i)) (f i)) * f i =
        sg s (bit (t * t) 1) * f i := by
      have e1' : t * f i = sg s (bit (t * f i) (f (p i))) * f (p i) := e1
      calc _ = sg s (bit (t * f i) (f (p i))) * (t * f (p i)) := by
              rw [sg_add hπ.sq, mul_assoc, ← e2]
        _ = t * (sg s (bit (t * f i) (f (p i))) * f (p i)) := by
              rw [← mul_assoc, sg_comm hπ.comm, mul_assoc]
        _ = t * t * f i := by rw [← e1', mul_assoc]
        _ = _ := by rw [← e3]
    simp only [hpp] at key ⊢
    exact sg_inj hπ.ne_one (mul_right_cancel key)
  obtain ⟨d0, hd0, hd0'⟩ := hdisc x α σ hα hσ hσσ
  obtain ⟨d2, hd2, hd2'⟩ := hdisc z γ τ hγ hτ hττ
  obtain ⟨b, hsum, hedge⟩ := exists_row_bits ![σ, id, τ] ![d0, 0, d2] (bit (t * t) 1)
    (fun k i => by fin_cases k <;> simp [hσσ, hττ]) (fun _ => rfl) hσne hτne (fun _ => rfl)
    hd0' hd2'
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  -- the two copies
  let f : ι × ZMod 2 → E := fun r => if r.2 = 0 then α r.1 else t * α r.1
  let g : ι × ZMod 2 → E := fun r => β r.1
  let h : ι × ZMod 2 → E := fun r => if r.2 = 0 then γ r.1 else t * γ r.1
  have hfgh : ∀ r, f r * g r = h r := by
    rintro ⟨i, c⟩
    simp only [f, g, h, γ]
    split_ifs
    · rfl
    · rw [mul_assoc]
  -- the edge condition gives different lifts
  have hdiff : ∀ (k : Fin 3) (v : ι × ZMod 2 → E) (l : ι → E) (p : ι → ι) (d : ι → ZMod 2),
      (∀ i, v (i, 0) = sg s (b k (i, 0)) * l i) →
      (∀ i, v (i, 1) = sg s (b k (i, 1)) * (sg s (d i) * l (p i))) →
      (∀ i, b k (p i, 0) + b k (i, 1) = 1 + d i) → ∀ i, v (p i, 0) ≠ v (i, 1) := by
    intro k v l p d h0 h1 hb i e
    rw [h0, h1, ← mul_assoc, ← sg_add hπ.sq] at e
    have e' := sg_inj hπ.ne_one (mul_right_cancel e)
    have := hb i
    rw [e'] at this
    have two : ∀ u w : ZMod 2, u + w + u ≠ 1 + w := by decide
    exact two _ _ this
  let x' : ι × ZMod 2 → E := fun r => sg s (b 0 r) * f r
  let y' : ι × ZMod 2 → E := fun r => sg s (b 1 r) * g r
  let z' : ι × ZMod 2 → E := fun r => sg s (b 2 r) * h r
  have hb3 : ∀ r, b 0 r + b 1 r = b 2 r := by
    intro r
    have h3 := hsum r
    rw [Fin.sum_univ_three] at h3
    have : ∀ u v w : ZMod 2, u + v + w = 0 → u + v = w := by decide
    exact this _ _ _ h3
  have hprod : ∀ r, x' r * y' r = z' r := by
    intro r
    simp only [x', y', z']
    rw [← hb3, sg_add hπ.sq, ← hfgh]
    simp only [mul_assoc]
    rw [← mul_assoc (f r), ← sg_comm hπ.comm, mul_assoc]
  have hmap : ∀ (c : ZMod 2) (e : E), π (sg s c * e) = π e := fun c e => by
    rw [map_mul, hπ.map_sg, one_mul]
  refine ⟨x', y', z', hprod, ?_, ?_, ?_⟩
  · refine bijOn_column hπ x hx σ hσσ x' (fun i => ?_) (fun i => ?_) ?_
    · simp only [x', f, ite_true]
      rw [hmap, hα]
    · simp only [x', f, ite_eq_right h10]
      rw [hmap, map_mul, ht, hα, hσ]
    · exact hdiff 0 x' α σ d0 (fun i => by simp [x', f])
        (fun i => by simp only [x', f, ite_eq_right h10, hd0]) (hedge 0)
  · refine bijOn_column hπ y hy id (fun _ => rfl) y' (fun i => ?_) (fun i => ?_) ?_
    · simp only [y', g]
      rw [hmap, hβ]
    · simp only [y', g, id]
      rw [hmap, hβ]
    · refine hdiff 1 y' β id 0 (fun i => rfl) (fun i => ?_) (hedge 1)
      simp [y', g, sg]
  · refine bijOn_column hπ z hz τ hττ z' (fun i => ?_) (fun i => ?_) ?_
    · simp only [z', h, ite_true]
      rw [hmap, hγ]
    · simp only [z', h, ite_eq_right h10]
      rw [hmap, map_mul, ht, hγ, hτ]
    · exact hdiff 2 z' γ τ d2 (fun i => by simp [z', h])
        (fun i => by simp only [z', h, ite_eq_right h10, hd2]) (hedge 2)

/-- A surjection with central kernel of order two is the quotient by a central involution. -/
theorem exists_centralQuotient {E G : Type u} [Group E] [Group G] (π : E →* G)
    (hπ : Function.Surjective π) (hcen : π.ker ≤ Subgroup.center E) (hcard : Nat.card π.ker = 2) :
    ∃ s : E, CentralQuotient s π := by
  obtain ⟨⟨s, hsK⟩, hs, hall⟩ := (Nat.card_eq_two_iff' (1 : π.ker)).1 hcard
  have hs1 : s ≠ 1 := fun e => hs (Subtype.ext e)
  have hker : ∀ e, π e = 1 → e = 1 ∨ e = s := fun e he => by
    by_cases h : (⟨e, he⟩ : π.ker) = 1
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val (hall _ h))
  have hsc : s ∈ Subgroup.center E := hcen hsK
  have hs2 : s * s = 1 := by
    have h : π (s * s) = 1 := by rw [map_mul, show π s = 1 from hsK, one_mul]
    rcases hker _ h with h | h
    · exact h
    · exact absurd (mul_eq_left.1 h) hs1
  refine ⟨s, hs1, hs2, fun e => (Subgroup.mem_center_iff.1 hsc e).symm, hπ,
    fun e e' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' : π (e * e'⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    rcases hker _ h' with h1 | h1
    · exact Or.inl (mul_inv_eq_one.1 h1)
    · exact Or.inr (mul_inv_eq_iff_eq_mul.1 h1)
  · rcases h with rfl | rfl
    · rfl
    · rw [map_mul, show π s = 1 from hsK, one_mul]

/-- **The shift lemma** (`all:shift`). Let `π : E →* G` be surjective with central, cyclic kernel of
order `2 ^ k`. Let `x i * y i = z i` be a list on `range x`, `range y`, `range z` in `G`, and `a` an
involution with `a * range x = range x` and `a * range z = range z`. Then there is a list in `E` on the
full preimages of the three sets, indexed by `2 ^ k` copies of `ι`. Neither group is assumed finite. -/
theorem shift_cyclic {G : Type u} [Group G] {ι : Type w} [Finite ι] (x y z : ι → G)
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (hxyz : ∀ i, x i * y i = z i) (a : G) (ha1 : a ≠ 1) (ha2 : a * a = 1)
    (haX : (fun g => a * g) '' Set.range x = Set.range x)
    (haW : (fun g => a * g) '' Set.range z = Set.range z)
    {E : Type u} [Group E] (π : E →* G) (hπ : Function.Surjective π)
    (hcen : π.ker ≤ Subgroup.center E) (hcyc : IsCyclic π.ker) (k : ℕ)
    (hcard : Nat.card π.ker = 2 ^ k) :
    ∃ x' y' z' : ι × Fin (2 ^ k) → E, (∀ r, x' r * y' r = z' r) ∧
      Set.BijOn x' Set.univ (π ⁻¹' Set.range x) ∧ Set.BijOn y' Set.univ (π ⁻¹' Set.range y) ∧
      Set.BijOn z' Set.univ (π ⁻¹' Set.range z) := by
  induction k generalizing E with
  | zero =>
    have hker : π.ker = ⊥ := Subgroup.card_eq_one.1 (by simpa using hcard)
    have inj : Function.Injective π := (MonoidHom.ker_eq_bot_iff π).1 hker
    choose l hl using hπ
    have one : ∀ c : Fin (2 ^ 0), c = 0 := fun c => by
      have : Subsingleton (Fin (2 ^ 0)) := by
        rw [pow_zero]
        infer_instance
      exact Subsingleton.elim _ _
    have col : ∀ φ : ι → G, Function.Injective φ →
        Set.BijOn (fun r : ι × Fin (2 ^ 0) => l (φ r.1)) Set.univ (π ⁻¹' Set.range φ) := by
      intro φ hφ
      refine ⟨fun r _ => ⟨r.1, (hl _).symm⟩, fun r _ r' _ h => ?_, ?_⟩
      · have h' := congrArg π h
        rw [hl, hl] at h'
        exact Prod.ext (hφ h') ((one _).trans (one _).symm)
      · rintro e ⟨i, hi⟩
        exact ⟨(i, 0), trivial, inj (by rw [hl, hi])⟩
    refine ⟨fun r => l (x r.1), fun r => l (y r.1), fun r => l (z r.1), fun r => inj ?_,
      col x hx, col y hy, col z hz⟩
    rw [map_mul, hl, hl, hl, hxyz]
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨s, hs⟩ := exists_centralQuotient π hπ hcen (by simpa using hcard)
      exact shift_two hs x y z hx hy hz hxyz a ha1 ha2 haX haW
    | succ j =>
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hog : orderOf g = 2 ^ (j + 2) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
    have hogE : orderOf (g : E) = 2 ^ (j + 2) := by rw [Subgroup.orderOf_coe, hog]
    let s : E := (g : E) ^ 2 ^ (j + 1)
    have hlt : ∀ n < j + 2, (g : E) ^ 2 ^ n ≠ 1 := fun n hn =>
      pow_ne_one_of_lt_orderOf (pow_pos two_pos n).ne' (by
        rw [hogE]
        exact Nat.pow_lt_pow_right one_lt_two hn)
    have hs1 : s ≠ 1 := hlt _ (Nat.lt_succ_self _)
    have hs2 : s * s = 1 := by
      simp only [s]
      rw [← pow_add, ← two_mul, ← pow_succ', ← hogE, pow_orderOf_eq_one]
    have hsK : s ∈ π.ker := pow_mem g.2 _
    have hsc : s ∈ Subgroup.center E := hcen hsK
    let N : Subgroup E := Subgroup.zpowers s
    have : N.Normal := normal_zpowers_of_central hsc
    have hNK : N ≤ π.ker := Subgroup.zpowers_le.2 hsK
    have hos : orderOf s = 2 := orderOf_eq_prime (by rw [pow_two, hs2]) hs1
    have hNcard : Nat.card N = 2 := by rw [Nat.card_zpowers, hos]
    let m : E →* E ⧸ N := QuotientGroup.mk' N
    obtain ⟨s', hm⟩ := exists_centralQuotient m (QuotientGroup.mk'_surjective N)
      (by rw [QuotientGroup.ker_mk']; exact Subgroup.zpowers_le.2 hsc)
      (by rw [QuotientGroup.ker_mk']; exact hNcard)
    let π₁ : E ⧸ N →* G := QuotientGroup.lift N π hNK
    have hπ₁m : ∀ e, π₁ (m e) = π e := fun _ => rfl
    have hπ₁ : Function.Surjective π₁ := fun q => by
      obtain ⟨e, rfl⟩ := hπ q
      exact ⟨m e, hπ₁m e⟩
    -- the kernel of the induced map
    let ρ : π.ker →* π₁.ker := (m.comp π.ker.subtype).codRestrict π₁.ker fun e => by
      change π₁ (m e) = 1
      rw [hπ₁m]
      exact e.2
    have hρ : Function.Surjective ρ := by
      rintro ⟨q, hq⟩
      obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective N q
      exact ⟨⟨e, hq⟩, rfl⟩
    have hcen₁ : π₁.ker ≤ Subgroup.center (E ⧸ N) := by
      intro q hq
      obtain ⟨⟨e, he⟩, h⟩ := hρ ⟨q, hq⟩
      have h : m e = q := congrArg Subtype.val h
      refine Subgroup.mem_center_iff.2 fun q' => ?_
      obtain ⟨e', rfl⟩ := QuotientGroup.mk'_surjective N q'
      change m e' * q = q * m e'
      rw [← h, ← map_mul, ← map_mul, Subgroup.mem_center_iff.1 (hcen he) e']
    have hcyc₁ : IsCyclic π₁.ker := isCyclic_of_surjective ρ hρ
    have hρker : ρ.ker = N.subgroupOf π.ker := by
      ext e
      rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.mem_subgroupOf]
      exact QuotientGroup.eq_one_iff _
    have hcard₁ : Nat.card π₁.ker = 2 ^ (j + 1) := by
      have h1 := ρ.ker.card_eq_card_quotient_mul_card_subgroup
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ρ hρ).toEquiv, hρker,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK).toEquiv, hNcard, hcard,
        pow_succ 2 (j + 1)] at h1
      omega
    obtain ⟨x₁, y₁, z₁, hprod, hX, hY, hZ⟩ := ih π₁ hπ₁ hcen₁ hcyc₁ hcard₁
    -- the central involution of the quotient preserves full preimages
    let b : E ⧸ N := m ((g : E) ^ 2 ^ j)
    have hb1 : b ≠ 1 := by
      intro h
      have hmem : (g : E) ^ 2 ^ j ∈ N := (QuotientGroup.eq_one_iff _).1 h
      classical
      have hfin : IsOfFinOrder s := orderOf_pos_iff.1 (by omega)
      obtain ⟨n, hn, e⟩ := Finset.mem_image.1 (hfin.mem_zpowers_iff_mem_range_orderOf.1 hmem)
      rw [hos, Finset.mem_range] at hn
      interval_cases n
      · rw [pow_zero] at e
        exact hlt j (by omega) e.symm
      · rw [pow_one] at e
        have h2 : 2 ^ (j + 1) = 2 ^ j := pow_injOn_Iio_orderOf
          (by
            rw [hogE, Set.mem_Iio]
            exact Nat.pow_lt_pow_right one_lt_two (by omega))
          (by
            rw [hogE, Set.mem_Iio]
            exact Nat.pow_lt_pow_right one_lt_two (by omega)) e
        have h3 := Nat.pow_right_injective le_rfl h2
        omega
    have hb2 : b * b = 1 := by
      have e : (g : E) ^ 2 ^ j * (g : E) ^ 2 ^ j = s := by
        simp only [s]
        rw [← pow_add, ← two_mul, ← pow_succ']
      simp only [b]
      rw [← map_mul, e]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers s)
    have hb : π₁ b = 1 := by
      simp only [b]
      rw [hπ₁m, map_pow, show π (g : E) = 1 from g.2, one_pow]
    have inv : ∀ (φ : ι × Fin (2 ^ (j + 1)) → E ⧸ N) (S : Set G),
        Set.BijOn φ Set.univ (π₁ ⁻¹' S) → (fun q => b * q) '' Set.range φ = Set.range φ := by
      intro φ S h
      have hr : Set.range φ = π₁ ⁻¹' S := by rw [← Set.image_univ, h.image_eq]
      rw [hr]
      ext q
      constructor
      · rintro ⟨q', hq', rfl⟩
        rw [Set.mem_preimage, map_mul, hb, one_mul]
        exact hq'
      · intro hq
        refine ⟨b * q, ?_, show b * (b * q) = q by rw [← mul_assoc, hb2, one_mul]⟩
        rw [Set.mem_preimage, map_mul, hb, one_mul]
        exact hq
    have inj : ∀ (φ : ι × Fin (2 ^ (j + 1)) → E ⧸ N) (S : Set (E ⧸ N)),
        Set.BijOn φ Set.univ S → Function.Injective φ := fun φ S h =>
      Set.injOn_univ.1 h.injOn
    obtain ⟨x₂, y₂, z₂, hprod₂, hX₂, hY₂, hZ₂⟩ := shift_two hm x₁ y₁ z₁ (inj _ _ hX) (inj _ _ hY)
      (inj _ _ hZ) hprod b hb1 hb2 (inv _ _ hX) (inv _ _ hZ)
    -- reindex and compose
    let e : ι × Fin (2 ^ (j + 2)) ≃ (ι × Fin (2 ^ (j + 1))) × ZMod 2 :=
      (Equiv.prodCongr (Equiv.refl ι)
        ((finCongr (pow_succ 2 (j + 1))).trans finProdFinEquiv.symm)).trans
        (Equiv.prodAssoc ι (Fin (2 ^ (j + 1))) (Fin 2)).symm
    have col : ∀ (φ : (ι × Fin (2 ^ (j + 1))) × ZMod 2 → E)
        (φ₁ : ι × Fin (2 ^ (j + 1)) → E ⧸ N) (S : Set G),
        Set.BijOn φ₁ Set.univ (π₁ ⁻¹' S) → Set.BijOn φ Set.univ (m ⁻¹' Set.range φ₁) →
        Set.BijOn (φ ∘ e) Set.univ (π ⁻¹' S) := by
      intro φ φ₁ S h1 h2
      have hr : Set.range φ₁ = π₁ ⁻¹' S := by rw [← Set.image_univ, h1.image_eq]
      rw [hr] at h2
      have hs : m ⁻¹' (π₁ ⁻¹' S) = π ⁻¹' S := rfl
      rw [hs] at h2
      exact h2.comp ⟨Set.mapsTo_univ _ _, e.injective.injOn,
        fun q _ => ⟨e.symm q, trivial, e.apply_symm_apply q⟩⟩
    exact ⟨x₂ ∘ e, y₂ ∘ e, z₂ ∘ e, fun r => hprod₂ (e r), col _ _ _ hX hX₂, col _ _ _ hY hY₂,
      col _ _ _ hZ hZ₂⟩

end HPA

end
