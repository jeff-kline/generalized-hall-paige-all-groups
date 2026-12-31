-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.PacketGroup
public import Mathlib.GroupTheory.Transfer

/-! # The design of multiplicity six on eight points (`all:packet`, `ℓ = 1`)

The proof of `all:packet` reserves at eight points and `ℓ = 1` "a uniform design of multiplicity six on
`R`".  `HPA.Packet.exists_six` builds it when `R` has a complete mapping.  Here it is built for every
finite group `R`, assuming the sufficiency direction of Hall–Paige (`Division.HallPaige`).

When `R` has a nontrivial cyclic Sylow 2-subgroup `P`, with normal complement `N` of odd order, no
triangle carries a list of multiplicity one, and the eight points carry no triple system of index three.
The `56` triples of the eight points are therefore taken in `28` pairs with a common side.  On the two
other sides each triangle of a pair carries a list of multiplicity one; on the common side the two lists
together have multiplicity two (`exists_split_list`). -/

@[expose] public section

universe u

namespace HPA

namespace Packet

variable {R : Type u} [Group R]

/-- A list of multiplicity two split in two halves: each half meets every element once on the sides `0`
and `2`, and the two halves together meet every element twice on the side `1`. -/
def SplitList {κ : Type u} (w : Fin 2 → κ → Fin 3 → R) : Prop :=
  (∀ c s, s ≠ 1 → ∀ y, Nat.card {x // qt (w c x) s = y} = 1) ∧
    ∀ y, Nat.card {t : Fin 2 × κ // qt (w t.1 t.2) 1 = y} = 2

theorem card_fiber_one {α β : Type*} (f : α → β) (hf : Function.Bijective f) (y : β) :
    Nat.card {a // f a = y} = 1 := by
  obtain ⟨a, ha⟩ := hf.2 y
  exact Nat.card_eq_one_iff_exists.2 ⟨⟨a, ha⟩, fun b => Subtype.ext (hf.1 (b.2.trans ha.symm))⟩

/-- **The split list** on a group with a cyclic Sylow 2-subgroup of even order. -/
theorem exists_split_list [Finite R] (P : Sylow 2 R) (hP : IsCyclic P) (h2 : 2 ∣ Nat.card R) :
    ∃ (κ : Type u) (_ : Finite κ) (w : Fin 2 → κ → Fin 3 → R), SplitList w := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have mf : (Nat.card R).minFac = 2 := (Nat.minFac_eq_two_iff _).2 h2
  -- the normal complement
  let N : Subgroup R := (MonoidHom.transferSylow (P : Sylow 2 R)
    (hP.normalizer_le_centralizer mf)).ker
  have comp : Subgroup.IsComplement' N (P : Subgroup R) := IsCyclic.isComplement' mf hP
  have nn : N.Normal := MonoidHom.normal_ker _
  let E : N × (P : Subgroup R) ≃ R := Equiv.ofBijective (fun m => (m.1 : R) * (m.2 : R)) comp
  have uniq : ∀ (n n' : N) (p p' : (P : Subgroup R)), (n : R) * p = n' * p' → n = n' ∧ p = p' := by
    intro n n' p p' h
    exact Prod.ext_iff.1 (E.injective (a₁ := (n, p)) (a₂ := (n', p')) h)
  have odd : (Nat.card N).Coprime 2 := by
    have c := comp.card_mul_card
    have i : Nat.card N = (P : Subgroup R).index := by
      have := (P : Subgroup R).card_mul_index
      rw [← c, mul_comm (Nat.card N)] at this
      exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos this).symm
    rw [i, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact P.not_dvd_index
  let sq : N ≃ N := powCoprime odd
  -- the generator of `P`
  obtain ⟨g, hg⟩ := hP.exists_generator
  let m := orderOf g
  have mpos : 0 < m := orderOf_pos g
  let D : Fin m × Fin 2 → (P : Subgroup R) := fun t => g ^ (finProdFinEquiv t).val
  have mp : ∀ q : (P : Subgroup R), ∃ j : Fin m, g ^ j.val = q := by
    intro q
    obtain ⟨k, hk⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.2 (hg q)
    exact ⟨⟨k % m, Nat.mod_lt _ mpos⟩, by rw [← hk]; exact pow_mod_orderOf g k⟩
  have pinj : Function.Injective (fun j : Fin m => g ^ j.val) := fun j j' h =>
    Fin.ext (pow_injOn_Iio_orderOf j.2 j'.2 h)
  let pe : Fin m ≃ (P : Subgroup R) := Equiv.ofBijective _ ⟨pinj, mp⟩
  have pev : ∀ j : Fin m, pe j = g ^ j.val := fun _ => rfl
  -- `p² g ^ c` takes each value twice
  have two : ∀ q : (P : Subgroup R),
      Nat.card {t : Fin m × Fin 2 // g ^ t.2.val * pe t.1 ^ 2 = q} = 2 := by
    intro q
    have val : ∀ t : Fin m × Fin 2, g ^ t.2.val * pe t.1 ^ 2 = D t := by
      intro t
      rw [pev, ← pow_mul, ← pow_add, show D t = g ^ (finProdFinEquiv t).val from rfl,
        finProdFinEquiv_apply_val, mul_comm t.1.val]
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun t => by rw [val])]
    obtain ⟨j, hj⟩ := mp q
    have e : {t : Fin m × Fin 2 // D t = q} ≃ {k : Fin (m * 2) // g ^ k.val = q} :=
      finProdFinEquiv.subtypeEquiv fun _ => Iff.rfl
    have e' : {k : Fin (m * 2) // g ^ k.val = q} ≃ Fin 2 := by
      have val2 : ∀ k : Fin (m * 2), g ^ k.val = q ↔ k.val % m = j.val := by
        intro k
        rw [← pow_mod_orderOf, ← hj]
        exact ⟨fun h => pow_injOn_Iio_orderOf (Nat.mod_lt _ mpos) j.2 h, fun h => by
          rw [show k.val % orderOf g = j.val from h]⟩
      have jm := j.2
      refine
        { toFun := fun k => ⟨k.1.val / m, (Nat.div_lt_iff_lt_mul mpos).2 (by
            have := k.1.2
            omega)⟩
          invFun := fun c => ⟨⟨j.val + m * c.val, by
              have := c.2
              have h1 : m * c.val ≤ m * 1 := Nat.mul_le_mul_left m (by omega)
              omega⟩, (val2 _).2 (by
              change (j.val + m * c.val) % m = j.val
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt jm])⟩
          left_inv := fun k => by
            refine Subtype.ext (Fin.ext ?_)
            change j.val + m * (k.1.val / m) = k.1.val
            rw [← (val2 _).1 k.2]
            exact Nat.mod_add_div _ _
          right_inv := fun c => by
            refine Fin.ext ?_
            change (j.val + m * c.val) / m = c.val
            rw [Nat.add_mul_div_left _ _ mpos, Nat.div_eq_of_lt jm, zero_add] }
    rw [Nat.card_congr (e.trans e'), Nat.card_eq_fintype_card, Fintype.card_fin]
  -- the list
  let Y : Fin 2 → N × (P : Subgroup R) → R := fun c x =>
    (sq x.1 : R) * ((g ^ c.val * x.2 ^ 2 : (P : Subgroup R)) : R)
  let w : Fin 2 → N × (P : Subgroup R) → Fin 3 → R := fun c x => ![1, (E x)⁻¹, (Y c x)⁻¹]
  have q0 : ∀ c x, qt (w c x) 0 = E x := fun c x => by
    change 1 * ((E x)⁻¹)⁻¹ = _
    rw [one_mul, inv_inv]
  have q1 : ∀ c x, qt (w c x) 1 = Y c x := fun c x => by
    change 1 * ((Y c x)⁻¹)⁻¹ = _
    rw [one_mul, inv_inv]
  have q2 : ∀ c x, qt (w c x) 2 = (E x)⁻¹ * Y c x := fun c x => by
    change (E x)⁻¹ * ((Y c x)⁻¹)⁻¹ = _
    rw [inv_inv]
  have b2 : ∀ c : Fin 2, Function.Bijective (fun x => (E x)⁻¹ * Y c x) := by
    intro c
    suffices inj : Function.Injective (fun x => (E x)⁻¹ * Y c x) from
      ⟨inj, (Finite.injective_iff_surjective_of_equiv E).1 inj⟩
    rintro ⟨n, p⟩ ⟨n', p'⟩ h
    have shape : ∀ (n : N) (p : (P : Subgroup R)), (E (n, p))⁻¹ * Y c (n, p) =
        ((p : R)⁻¹ * ((n : R)⁻¹ * (sq n : R)) * p) * ((g ^ c.val * p : (P : Subgroup R)) : R) := by
      intro n p
      have cm : g ^ c.val * p ^ 2 = p * (g ^ c.val * p) := by
        have : IsMulCommutative (P : Subgroup R) := hP.isMulCommutative
        rw [pow_two, ← mul_assoc, ← mul_assoc, mul_comm' (g ^ c.val) p]
      change ((n : R) * p)⁻¹ * ((sq n : R) * ((g ^ c.val * p ^ 2 : (P : Subgroup R)) : R)) = _
      rw [cm, Subgroup.coe_mul (P : Subgroup R) p]
      group
    have mem : ∀ (n : N) (p : (P : Subgroup R)),
        (p : R)⁻¹ * ((n : R)⁻¹ * (sq n : R)) * p ∈ N := by
      intro n p
      have := nn.conj_mem _ (mul_mem (inv_mem n.2) (sq n).2) (p : R)⁻¹
      rwa [inv_inv] at this
    simp only at h
    rw [shape, shape] at h
    obtain ⟨h1, h2⟩ := uniq ⟨_, mem n p⟩ ⟨_, mem n' p'⟩ _ _ h
    have pp : p = p' := mul_left_cancel h2
    subst pp
    have h3 := congrArg Subtype.val h1
    have h4 : (n : R)⁻¹ * (sq n : R) = (n' : R)⁻¹ * (sq n' : R) :=
      mul_left_cancel (mul_right_cancel h3)
    have s : ∀ n : N, (n : R)⁻¹ * (sq n : R) = n := by
      intro n
      change (n : R)⁻¹ * ((n ^ 2 : N) : R) = n
      rw [SubmonoidClass.coe_pow, pow_two, inv_mul_cancel_left]
    rw [s, s] at h4
    rw [Subtype.ext h4]
  refine ⟨N × (P : Subgroup R), inferInstance, w, fun c s hs y => ?_, fun y => ?_⟩
  · have three : ∀ s : Fin 3, s ≠ 1 → s = 0 ∨ s = 2 := by decide
    rcases three s hs with rfl | rfl
    · simp only [q0]
      exact card_fiber_one E E.bijective y
    · simp only [q2]
      exact card_fiber_one _ (b2 c) y
  · obtain ⟨⟨n0, p0⟩, rfl⟩ := E.surjective y
    have key : ∀ t : Fin 2 × (N × (P : Subgroup R)), qt (w t.1 t.2) 1 = E (n0, p0) ↔
        sq t.2.1 = n0 ∧ g ^ t.1.val * t.2.2 ^ 2 = p0 := by
      intro t
      rw [q1]
      constructor
      · intro h
        exact uniq _ _ _ _ h
      · rintro ⟨h1, h2⟩
        change (sq t.2.1 : R) * _ = (n0 : R) * p0
        rw [h1, h2]
    have e : {t : Fin 2 × (N × (P : Subgroup R)) // qt (w t.1 t.2) 1 = E (n0, p0)} ≃
        {t : Fin m × Fin 2 // g ^ t.2.val * pe t.1 ^ 2 = p0} :=
      { toFun := fun t => ⟨(pe.symm t.1.2.2, t.1.1), by
          rw [pe.apply_symm_apply]
          exact ((key _).1 t.2).2⟩
        invFun := fun t => ⟨(t.1.2, (sq.symm n0, pe t.1.1)), (key _).2 ⟨sq.apply_symm_apply _, t.2⟩⟩
        left_inv := by
          rintro ⟨⟨c, n, p⟩, h⟩
          have h1 := ((key _).1 h).1
          refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ (pe.apply_symm_apply p)))
          change sq.symm n0 = n
          rw [← h1, sq.symm_apply_apply]
        right_inv := by
          rintro ⟨⟨j, c⟩, h⟩
          exact Subtype.ext (Prod.ext (pe.symm_apply_apply j) rfl) }
    rw [Nat.card_congr e]
    exact two p0

/-- The `28` pairs of triples of the eight points: `(a, b, m, m')` stands for the triples `a m b` and
`a m' b` with the common side `a b`. -/
def pairs28 : Fin 28 → Fin 4 → Fin 8 :=
  ![![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 6, 7], ![0, 2, 3, 4], ![0, 2, 5, 6], ![0, 7, 2, 3],
    ![0, 3, 4, 5], ![0, 6, 3, 4], ![0, 4, 5, 7], ![0, 5, 6, 7], ![6, 7, 0, 1], ![1, 2, 6, 3],
    ![1, 2, 7, 4], ![1, 5, 2, 3], ![1, 3, 6, 4], ![1, 7, 3, 4], ![1, 4, 6, 5], ![1, 5, 6, 7],
    ![2, 3, 4, 5], ![2, 3, 6, 7], ![2, 4, 5, 6], ![2, 7, 4, 5], ![2, 6, 5, 7], ![3, 4, 5, 6],
    ![3, 7, 4, 5], ![3, 6, 5, 7], ![4, 5, 6, 7], ![6, 7, 4, 5]]

/-- The corners of the triple `c` of the pair `k`. -/
def corner28 (k : Fin 28) (c : Fin 2) : Fin 3 → P8 := fun j =>
  finSuccEquiv 7 (![pairs28 k 0, pairs28 k (![2, 3] c), pairs28 k 1] j)

theorem corner28_injective : ∀ k c, Function.Injective (corner28 k c) := by
  have : ∀ (k : Fin 28) (c : Fin 2),
      Function.Injective ![pairs28 k 0, pairs28 k (![2, 3] c), pairs28 k 1] := by decide
  exact fun k c => (finSuccEquiv 7).injective.comp (this k c)

theorem corner28_common (k : Fin 28) (c : Fin 2) : side (corner28 k c) 1 = side (corner28 k 0) 1 := rfl

theorem corner28_six : ∀ p q : P8, p ≠ q → (Finset.univ.filter fun t : (Fin 28 × Fin 2) × Fin 3 =>
    side (corner28 t.1.1 t.1.2) t.2 = s(p, q)).card = 6 := by
  unfold P8
  decide +kernel

/-- Two halves with a common side give the count `2` on each side. -/
theorem card_pair {κ : Type u} [Finite κ] (w : Fin 2 → κ → Fin 3 → R) (hw : SplitList w)
    (k : Fin 28) (s : Fin 3) (p q : P8) (hpq : p ≠ q) (y : R) :
    Nat.card {t : Fin 2 × κ // Reads (corner28 k t.1) (w t.1 t.2) s p q y} =
      Nat.card {c : Fin 2 // side (corner28 k c) s = s(p, q)} := by
  classical
  have split : Nat.card {t : Fin 2 × κ // Reads (corner28 k t.1) (w t.1 t.2) s p q y} =
      ∑ c : Fin 2, Nat.card {x : κ // Reads (corner28 k c) (w c x) s p q y} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      fun c x => Reads (corner28 k c) (w c x) s p q y)
  have none : ∀ c, side (corner28 k c) s ≠ s(p, q) →
      Nat.card {x : κ // Reads (corner28 k c) (w c x) s p q y} = 0 := by
    intro c h
    have : IsEmpty {x : κ // Reads (corner28 k c) (w c x) s p q y} :=
      ⟨fun x => h (reads_side x.2)⟩
    exact Nat.card_of_isEmpty
  by_cases hs : s = 1
  · subst hs
    by_cases h : side (corner28 k 0) 1 = s(p, q)
    · have all : ∀ c, side (corner28 k c) 1 = s(p, q) := fun c => (corner28_common k c).trans h
      obtain ⟨z, hz⟩ := reads_iff (R := R) hpq h y
      have same : ∀ c (g : Fin 3 → R), Reads (corner28 k c) g 1 p q y ↔ qt g 1 = z := by
        intro c g
        have e : Reads (corner28 k c) g 1 p q y ↔ Reads (corner28 k 0) g 1 p q y := Iff.rfl
        rw [e, hz]
      have l : Nat.card {t : Fin 2 × κ // Reads (corner28 k t.1) (w t.1 t.2) 1 p q y} = 2 := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight fun t : Fin 2 × κ => same t.1 _)]
        exact hw.2 z
      have r : Nat.card {c : Fin 2 // side (corner28 k c) 1 = s(p, q)} = 2 := by
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv all), Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [l, r]
    · have no : ∀ c, side (corner28 k c) 1 ≠ s(p, q) := fun c e => h ((corner28_common k c).symm.trans e)
      have : IsEmpty {c : Fin 2 // side (corner28 k c) 1 = s(p, q)} := ⟨fun c => no c.1 c.2⟩
      rw [split, Finset.sum_eq_zero fun c _ => none c (no c), Nat.card_of_isEmpty]
  · have one : ∀ c, Nat.card {x : κ // Reads (corner28 k c) (w c x) s p q y} =
        if side (corner28 k c) s = s(p, q) then 1 else 0 := by
      intro c
      split
      · rename_i h
        obtain ⟨z, hz⟩ := reads_iff (R := R) hpq h y
        rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => hz (w c x))]
        exact hw.1 c s hs z
      · rename_i h
        exact none c h
    rw [split, Finset.sum_congr rfl fun c _ => one c, Finset.sum_boole, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    rfl

/-- A split list gives the design of multiplicity six. -/
theorem six_of_split {κ : Type u} [Finite κ] (w : Fin 2 → κ → Fin 3 → R) (hw : SplitList w) :
    HasSix R := by
  classical
  refine ⟨ULift.{u} (Fin 28) × (Fin 2 × κ), inferInstance, fun r => corner28 r.1.down r.2.1,
    fun r => w r.2.1 r.2.2, fun r => corner28_injective _ _, fun p q hpq y => ?_⟩
  have e1 : {t : (ULift.{u} (Fin 28) × (Fin 2 × κ)) × Fin 3 //
        Reads (corner28 t.1.1.down t.1.2.1) (w t.1.2.1 t.1.2.2) t.2 p q y} ≃
      Σ m : Fin 28 × Fin 3, {t : Fin 2 × κ // Reads (corner28 m.1 t.1) (w t.1 t.2) m.2 p q y} :=
    { toFun := fun t => ⟨(t.1.1.1.down, t.1.2), t.1.1.2, t.2⟩
      invFun := fun z => ⟨((⟨z.1.1⟩, z.2.1), z.1.2), z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e2 : (Σ m : Fin 28 × Fin 3, {c : Fin 2 // side (corner28 m.1 c) m.2 = s(p, q)}) ≃
      {t : (Fin 28 × Fin 2) × Fin 3 // side (corner28 t.1.1 t.1.2) t.2 = s(p, q)} :=
    { toFun := fun z => ⟨((z.1.1, z.2.1), z.1.2), z.2.2⟩
      invFun := fun t => ⟨(t.1.1.1, t.1.2), t.1.1.2, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e1, Nat.card_sigma,
    Finset.sum_congr rfl fun m _ => card_pair w hw m.1 m.2 p q hpq y, ← Nat.card_sigma,
    Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact corner28_six p q hpq

/-- **The design of multiplicity six over every finite group** on eight points (from Hall–Paige). -/
theorem exists_six_of_hallPaige (hHP : Division.HallPaige.{u}) [Finite R] : HasSix R := by
  by_cases h : ∀ P : Sylow 2 R, IsCyclic P → Nat.card P = 1
  · exact exists_six (hHP R h)
  · push Not at h
    obtain ⟨P, hP, h1⟩ := h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : 2 ∣ Nat.card R := by
      obtain ⟨n, hn⟩ := P.isPGroup.exists_card_eq
      rcases n with _ | n
      · exact absurd (by simpa using hn) h1
      · exact (dvd_pow_self 2 n.succ_ne_zero).trans (hn ▸ Subgroup.card_subgroup_dvd_card _)
    obtain ⟨κ, hκ, w, hw⟩ := exists_split_list P hP h2
    exact six_of_split w hw

/-- **Eight points, with group labels**, for every `1 ≤ ℓ ≤ 5` and every finite group. -/
theorem group_filling_eight_all [Finite R] (hHP : Division.HallPaige.{u}) (l : ℕ)
    (hl : l ∈ Finset.Icc 1 5) : GroupFilling P8 R l :=
  group_filling_eight hHP l hl fun _ => exists_six_of_hallPaige hHP

/-- The filling of `group_filling_eight_all` with its apex. -/
theorem group_filling_eight_all_apex [Finite R] (hHP : Division.HallPaige.{u}) (l : ℕ)
    (hl : l ∈ Finset.Icc 1 5) : GroupFillingApex P8 R l :=
  group_filling_eight_apex hHP l hl fun _ => exists_six_of_hallPaige hHP

end Packet

end HPA
