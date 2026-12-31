-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.M11

/-! # `F 4`, `F 5`, `F 6`, `F 8` for `M11`, and the conjecture for `M11`

The lists of the two certificates on the `96` exterior cells are checked by the kernel, with four explicit
systems of coloured blocks (on four and six points with two colours, on five and eight points with colours in
`ZMod 6` and product one).  The inside is a design over `D`, of order `144`. -/

@[expose] public noncomputable section

namespace HPA

namespace Mathieu11

open HPT M11Data FreeExterior

attribute [local irreducible] comp dig enc perm ds vs reps id0

/-! ## The lists on the cells -/

def cval (col : List Nat) (i : Nat) : Nat := col.getD i 0

def rowOk (col : List Nat) (a b c : Nat) (r : Row) : Bool :=
  match r with
  | (x, y, z, h, p, q) =>
    decide (x < 96) && decide (y < 96) && decide (z < 96) && decide (h < 9) && decide (p < 9) &&
    decide (q < 9) && cval col x == a && cval col y == b && cval col z == c &&
    comp (reps.getD x id0) (comp (vs.getD h id0) (reps.getD y id0)) ==
      comp (vs.getD p id0) (comp (reps.getD z id0) (vs.getD q id0))

def onceOk (col : List Nat) (a : Nat) (l : List Nat) : Bool :=
  decide l.Nodup && (List.range 96).all fun i => cval col i != a || l.contains i

def listOk (col : List Nat) (a b c : Nat) (rows : List Row) : Bool :=
  rows.all (rowOk col a b c) && onceOk col a (rows.map (·.1)) && onceOk col b (rows.map (·.2.1)) &&
    onceOk col c (rows.map (·.2.2.1))

def colour (col : List Nat) (k : Nat) [NeZero k] (i : Fin 96) : Fin k := Fin.ofNat k (cval col i.val)

theorem cellList_of {k : Nat} [NeZero k] (col : List Nat) (hcol : ∀ i < 96, cval col i < k)
    (a b c : Fin k) (rows : List Row) (ok : listOk col a.val b.val c.val rows = true) :
    CellList V rep (colour col k) a b c := by
  simp only [listOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hr, hx⟩, hy⟩, hz⟩ := ok
  have row : ∀ l : Fin rows.length, rowOk col a.val b.val c.val rows[l] = true := fun l =>
    List.all_eq_true.1 hr _ (List.getElem_mem _)
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at row
  let x : Fin rows.length → Fin 96 := fun l => ⟨rows[l].1, (row l).1.1.1.1.1.1.1.1.1⟩
  let y : Fin rows.length → Fin 96 := fun l => ⟨rows[l].2.1, (row l).1.1.1.1.1.1.1.1.2⟩
  let z : Fin rows.length → Fin 96 := fun l => ⟨rows[l].2.2.1, (row l).1.1.1.1.1.1.1.2⟩
  have lv := chk_len.2.1
  have mv : ∀ n, n < 9 → vs.getD n id0 ∈ vs := fun n h => getD_mem (by rw [lv]; exact h)
  let h : Fin rows.length → V := fun l => vEl _ (mv _ (row l).1.1.1.1.1.1.2)
  let p : Fin rows.length → V := fun l => vEl _ (mv _ (row l).1.1.1.1.1.2)
  let q : Fin rows.length → V := fun l => vEl _ (mv _ (row l).1.1.1.1.2)
  have col_eq : ∀ (i : Fin 96) (d : Fin k), cval col i.val = d.val → colour col k i = d := by
    intro i d e
    refine Fin.ext ?_
    change cval col i.val % k = d.val
    rw [e, Nat.mod_eq_of_lt d.2]
  have eq_col : ∀ (i : Fin 96) (d : Fin k), colour col k i = d → cval col i.val = d.val := by
    intro i d e
    have := congrArg Fin.val e
    change cval col i.val % k = d.val at this
    rwa [Nat.mod_eq_of_lt (hcol _ i.2)] at this
  have bij : ∀ (f : Row → Nat) (g : Fin rows.length → Fin 96) (d : Fin k), (∀ l, (g l).val = f rows[l]) →
      (∀ l, cval col (g l).val = d.val) → onceOk col d.val (rows.map f) = true →
      Set.BijOn g Set.univ {i | colour col k i = d} := by
    intro f g d hg hc ok
    simp only [onceOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨fun l _ => col_eq _ _ (hc l), Set.injOn_univ.2 fun l l' e => ?_, fun i hi => ?_⟩
    · have e' : f rows[l] = f rows[l'] := by rw [← hg, ← hg, e]
      have := (ok.1.getElem_inj_iff (i := l.val) (j := l'.val) (hi := by simp) (hj := by simp)).1
        (by simpa using e')
      exact Fin.ext this
    · have m := List.all_eq_true.1 ok.2 i.val (List.mem_range.2 i.2)
      rw [eq_col i d hi] at m
      simp only [bne_self_eq_false, Bool.false_or, List.contains_iff_mem, List.mem_map] at m
      obtain ⟨r, hr, e⟩ := m
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hr
      exact ⟨⟨n, hn⟩, Set.mem_univ _, Fin.ext ((hg ⟨n, hn⟩).trans e)⟩
  refine ⟨Fin rows.length, x, y, z, h, p, q, bij (·.1) x a (fun _ => rfl) (fun l => (row l).1.1.1.2) hx,
    bij (·.2.1) y b (fun _ => rfl) (fun l => (row l).1.1.2) hy,
    bij (·.2.2.1) z c (fun _ => rfl) (fun l => (row l).1.2) hz, fun l => Subtype.ext ?_⟩
  have e := congrArg perm (row l).2
  have rx : reps.getD (rows[l]).1 id0 = rc (x l) := rfl
  have ry : reps.getD (rows[l]).2.1 id0 = rc (y l) := rfl
  have rz : reps.getD (rows[l]).2.2.1 id0 = rc (z l) := rfl
  have vh := valid_v (mv _ (row l).1.1.1.1.1.1.2)
  have vp := valid_v (mv _ (row l).1.1.1.1.1.2)
  have vq := valid_v (mv _ (row l).1.1.1.1.2)
  have va := valid_r (rc_mem (x l))
  have vb := valid_r (rc_mem (y l))
  have vc := valid_r (rc_mem (z l))
  rw [rx, ry, rz, perm_comp va (valid_comp vh vb), perm_comp vh vb, perm_comp vp (valid_comp vc vq),
    perm_comp vc vq] at e
  simp only [← mul_assoc] at e
  exact e

theorem chk_col : (∀ i < 96, cval col2 i < 2) ∧ (∀ i < 96, cval col6 i < 6) := by decide +kernel

theorem chk_l2 : ∀ a b c : Fin 2, listOk col2 a.val b.val c.val (rows2 a.val b.val c.val) = true := by
  decide +kernel

theorem chk_l6 : ∀ a b : Fin 6, listOk col6 a.val b.val ((a.val + b.val) % 6) (rows6 a.val b.val) = true := by
  decide +kernel

theorem lists2 (a b c : Fin 2) : CellList V rep (colour col2 2) a b c :=
  cellList_of col2 chk_col.1 a b c _ (chk_l2 a b c)

theorem lists6 (a b : Fin 6) : CellList V rep (colour col6 6) a b (a + b) :=
  cellList_of col6 chk_col.2 a b (a + b) _ (by rw [Fin.val_add]; exact chk_l6 a b)

/-! ## The coloured blocks -/

abbrev Block := Nat × Nat × Nat × Nat × Nat × Nat

def get (B : List Block) (j : Fin B.length) : Block := B[j]

def pts (v : Nat) [NeZero v] (b : Block) : Finset (Fin v) :=
  {Fin.ofNat v b.1, Fin.ofNat v b.2.1, Fin.ofNat v b.2.2.1}

def bcol (k : Nat) [NeZero k] {v : Nat} (b : Block) (p q : Fin v) : Fin k :=
  Fin.ofNat k (if p.val = b.1 then (if q.val = b.2.1 then b.2.2.2.1 else b.2.2.2.2.2) else b.2.2.2.2.1)

def BlockOk (v k : Nat) (b : Block) : Prop :=
  b.1 < b.2.1 ∧ b.2.1 < b.2.2.1 ∧ b.2.2.1 < v ∧ b.2.2.2.1 < k ∧ b.2.2.2.2.1 < k ∧ b.2.2.2.2.2 < k

instance (v k : Nat) (b : Block) : Decidable (BlockOk v k b) := by unfold BlockOk; infer_instance

def OnceOk (v k : Nat) [NeZero v] [NeZero k] (B : List Block) : Prop :=
  B.Nodup ∧ ∀ p : Fin v, ∀ q : Fin v, ∀ c : Fin k, p < q →
    (B.filter fun b => decide (p ∈ pts v b ∧ q ∈ pts v b ∧ bcol k b p q = c)).length = 1

instance (v k : Nat) [NeZero v] [NeZero k] (B : List Block) : Decidable (OnceOk v k B) := by
  unfold OnceOk
  infer_instance

theorem F_of_blocks (v k : Nat) [NeZero v] [NeZero k] (B : List Block) (ok : ∀ b ∈ B, BlockOk v k b)
    (once : OnceOk v k B) (κ : Fin 96 → Fin k)
    (lists : ∀ b ∈ B, CellList V rep κ (Fin.ofNat k b.2.2.2.1) (Fin.ofNat k b.2.2.2.2.1)
      (Fin.ofNat k b.2.2.2.2.2))
    (hD : F v D) : F v M11 := by
  have facts : ∀ j : Fin B.length, BlockOk v k (get B j) := fun j => ok _ (List.getElem_mem _)
  have val : ∀ n, n < v → (Fin.ofNat v n).val = n := fun n h => Nat.mod_eq_of_lt h
  refine F_of_free_cells V rep κ D inj out cover (n := B.length) (fun j => pts v (get B j)) ?_
    (fun j p q => bcol k (get B j) p q) ?_ ?_ hD
  · intro j
    obtain ⟨h1, h2, h3, -⟩ := facts j
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> intro e <;>
      have := congrArg Fin.val e <;> rw [val _ (by omega), val _ (by omega)] at this <;> omega
  · intro p q hpq c
    have nd := once.1
    have len := once.2 p q c hpq
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 len
    have mb : b ∈ B.filter fun b => decide (p ∈ pts v b ∧ q ∈ pts v b ∧ bcol k b p q = c) := by
      rw [hb]
      exact List.mem_singleton_self _
    rw [List.mem_filter, decide_eq_true_eq] at mb
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.1 mb.1
    have eg : get B ⟨n, hn⟩ = b := e
    refine ⟨⟨n, hn⟩, by simp only [eg]; exact mb.2, fun j hj => ?_⟩
    have mj : get B j ∈ B.filter fun b => decide (p ∈ pts v b ∧ q ∈ pts v b ∧ bcol k b p q = c) :=
      List.mem_filter.2 ⟨List.getElem_mem _, decide_eq_true hj⟩
    rw [hb, List.mem_singleton] at mj
    exact Fin.ext ((nd.getElem_inj_iff (i := j.val) (j := n) (hi := j.2) (hj := hn)).1
      (mj.trans e.symm))
  · intro j p q s hp hq hs hpq hqs
    obtain ⟨h1, h2, h3, -⟩ := facts j
    have mem : ∀ r : Fin v, r ∈ pts v (get B j) →
        r.val = (get B j).1 ∨ r.val = (get B j).2.1 ∨ r.val = (get B j).2.2.1 := by
      intro r hr
      simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact Or.inl (val _ (by omega))
      · exact Or.inr (Or.inl (val _ (by omega)))
      · exact Or.inr (Or.inr (val _ (by omega)))
    have pos : p.val = (get B j).1 ∧ q.val = (get B j).2.1 ∧ s.val = (get B j).2.2.1 := by
      have a := mem p hp
      have b := mem q hq
      have c := mem s hs
      omega
    obtain ⟨ep, eq, es⟩ := pos
    have c1 : bcol k (get B j) p q = Fin.ofNat k (get B j).2.2.2.1 := by
      rw [bcol, ite_eq_left ep, ite_eq_left eq]
    have c2 : bcol k (get B j) q s = Fin.ofNat k (get B j).2.2.2.2.1 := by
      rw [bcol, ite_eq_right (by omega)]
    have c3 : bcol k (get B j) p s = Fin.ofNat k (get B j).2.2.2.2.2 := by
      rw [bcol, ite_eq_left ep, ite_eq_right (by omega)]
    rw [c1, c2, c3]
    exact lists _ (List.getElem_mem _)

theorem chk_b4 : (∀ b ∈ b4, BlockOk 4 2 b) ∧ OnceOk 4 2 b4 := by
  decide +kernel

theorem chk_b6 : (∀ b ∈ b6, BlockOk 6 2 b) ∧ OnceOk 6 2 b6 := by
  decide +kernel

theorem chk_b5 : (∀ b ∈ b5, BlockOk 5 6 b ∧ b.2.2.2.2.2 = (b.2.2.2.1 + b.2.2.2.2.1) % 6) ∧
    OnceOk 5 6 b5 := by
  decide +kernel

theorem chk_b8 : (∀ b ∈ b8, BlockOk 8 6 b ∧ b.2.2.2.2.2 = (b.2.2.2.1 + b.2.2.2.2.1) % 6) ∧
    OnceOk 8 6 b8 := by
  decide +kernel

theorem F_two (v : Nat) [NeZero v] (B : List Block)
    (h : (∀ b ∈ B, BlockOk v 2 b) ∧ OnceOk v 2 B) (hD : F v D) : F v M11 :=
  F_of_blocks v 2 B h.1 h.2 (colour col2 2) (fun _ _ => lists2 _ _ _) hD

theorem F_six (v : Nat) [NeZero v] (B : List Block)
    (h : (∀ b ∈ B, BlockOk v 6 b ∧ b.2.2.2.2.2 = (b.2.2.2.1 + b.2.2.2.2.1) % 6) ∧ OnceOk v 6 B)
    (hD : F v D) : F v M11 := by
  refine F_of_blocks v 6 B (fun b hb => (h.1 b hb).1) h.2 (colour col6 6) (fun b hb => ?_) hD
  have e : (Fin.ofNat 6 b.2.2.2.2.2) = Fin.ofNat 6 b.2.2.2.1 + Fin.ofNat 6 b.2.2.2.2.1 := by
    refine Fin.ext ?_
    rw [Fin.val_add]
    change b.2.2.2.2.2 % 6 = (b.2.2.2.1 % 6 + b.2.2.2.2.1 % 6) % 6
    rw [(h.1 b hb).2]
    omega
  rw [e]
  exact lists6 _ _

/-! ## The statements -/

/-- `D` has order `144`, so the conjecture for groups of order `2^a 3^b` gives its designs. -/
theorem F_D (h23 : ∀ (H : Type) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (v : Nat) (hv : 4 ≤ v) : F v D := by
  refine h23 D ⟨4, 2, by rw [card_D]; rfl⟩ v 1 hv le_rfl ?_
  rw [card_D]
  exact ⟨Or.inl (by decide), Or.inl (by decide), fun e => absurd e (by decide)⟩

/-- **`F 4 M11` and `F 6 M11`**, assuming only the published theorem for groups of order `2^a 3^b`. -/
theorem four_six
    (h23 : ∀ (H : Type) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H) :
    F 4 M11 ∧ F 6 M11 :=
  ⟨F_two 4 b4 chk_b4 (F_D h23 4 (by decide)),
    F_two 6 b6 chk_b6 (F_D h23 6 (by decide))⟩

/-- **`F 5 M11` and `F 8 M11`** (the `C₆` table), with the same assumption. -/
theorem five_eight
    (h23 : ∀ (H : Type) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H) :
    F 5 M11 ∧ F 8 M11 :=
  ⟨F_six 5 b5 chk_b5 (F_D h23 5 (by decide)),
    F_six 8 b8 chk_b8 (F_D h23 8 (by decide))⟩

/-- Two commuting distinct involutions. -/
theorem chk_klein : (3399539401360 : Nat) ∈ ds ∧ (4503061029010 : Nat) ∈ ds ∧
    (3399539401360 : Nat) ≠ 4503061029010 ∧ (3399539401360 : Nat) ≠ id0 ∧ (4503061029010 : Nat) ≠ id0 ∧
    comp 3399539401360 3399539401360 = id0 ∧ comp 4503061029010 4503061029010 = id0 ∧
    comp 3399539401360 4503061029010 = comp 4503061029010 3399539401360 := by
  decide +kernel

/-- The Sylow `2`-subgroups of `M11` are not cyclic. -/
theorem not_cyclicSylow2 : ¬ CyclicSylow2 M11 := by
  intro hc
  obtain ⟨ha, hb, hab, ha1, hb1, ha2, hb2, hcomm⟩ := chk_klein
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have va := valid_d ha
  have vb := valid_d hb
  let a : M11 := ⟨_, d_mem ha⟩
  let b : M11 := ⟨_, d_mem hb⟩
  have sq : ∀ (x : M11) (c : Nat), Valid c → x.1 = perm c → comp c c = id0 → x * x = 1 := by
    intro x c v e h
    refine Subtype.ext ?_
    change x.1 * x.1 = 1
    rw [e, ← perm_comp v v, h, perm_id]
  have a2 : a * a = 1 := sq a _ va rfl ha2
  have b2 : b * b = 1 := sq b _ vb rfl hb2
  have ab : a * b = b * a := Subtype.ext (by
    change perm _ * perm _ = perm _ * perm _
    rw [← perm_comp va vb, ← perm_comp vb va, hcomm])
  have ne1 : ∀ (x : M11) (c : Nat), Valid c → x.1 = perm c → c ≠ id0 → x ≠ 1 := by
    intro x c v e h hx
    refine h (perm_inj v valid_id ?_)
    rw [perm_id, ← e, hx]
    rfl
  have a1 : a ≠ 1 := ne1 a _ va rfl ha1
  have b1 : b ≠ 1 := ne1 b _ vb rfl hb1
  have hne : a ≠ b := fun e => hab (perm_inj va vb (congrArg Subtype.val e))
  let K : Subgroup M11 := Subgroup.closure {a, b}
  have gens : ∀ x ∈ ({a, b} : Set M11), x * x = 1 := by
    rintro x (rfl | rfl)
    exacts [a2, b2]
  have comm : ∀ x ∈ ({a, b} : Set M11), ∀ y ∈ ({a, b} : Set M11), x * y = y * x := by
    rintro x (rfl | rfl) y (rfl | rfl)
    exacts [rfl, ab, ab.symm, rfl]
  have : IsMulCommutative K := Subgroup.isMulCommutative_closure fun x hx y hy _ => comm x hx y hy
  have exp : ∀ x ∈ K, x * x = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact gens x hx
    | one => exact one_mul 1
    | mul x y hx hy ihx ihy =>
      have c : x * y = y * x := by
        have := mul_comm' (⟨x, hx⟩ : K) ⟨y, hy⟩
        exact congrArg Subtype.val this
      calc x * y * (x * y) = x * y * (y * x) := by rw [← c]
        _ = x * (y * y) * x := by group
        _ = 1 := by rw [ihy, mul_one, ihx]
    | inv x _ ih => rw [← mul_inv_rev, ih, inv_one]
  have hK : IsPGroup 2 K := fun x => ⟨1, by
    refine Subtype.ext ?_
    change (x : M11) ^ 2 ^ 1 = 1
    rw [pow_one, pow_two]
    exact exp _ x.2⟩
  have cyc : IsCyclic K := hc.isCyclic hK K.subtype Subtype.val_injective
  obtain ⟨g, hg⟩ := cyc.exists_generator
  have ord : ∀ x : K, x ≠ 1 → orderOf x = 2 := fun x hx => by
    refine orderOf_eq_prime ?_ hx
    rw [pow_two]
    exact Subtype.ext (exp _ x.2)
  let a' : K := ⟨a, Subgroup.subset_closure (Set.mem_insert _ _)⟩
  let b' : K := ⟨b, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩
  have tot : Nat.card K ∣ 2 := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [pow_two]
    exact Subtype.ext (exp _ g.2)
  have three : ({1, a', b'} : Finset K).card = 3 := by
    classical
    refine Finset.card_eq_three.2 ⟨1, a', b', ?_, ?_, ?_, rfl⟩
    · exact fun e => a1 (congrArg Subtype.val e).symm
    · exact fun e => b1 (congrArg Subtype.val e).symm
    · exact fun e => hne (congrArg Subtype.val e)
  have le : 3 ≤ Nat.card K := by
    have := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, ← three]
    exact Finset.card_le_univ _
  have := Nat.le_of_dvd (by decide) tot
  omega

/-- **The conjecture for `M11`.**  Assumed: the published theorem for groups of order `2^a 3^b` (for `D`) and
the published reduction to four, five, six and eight points (`h4568`).  Nothing about `M11` is assumed. -/
theorem satisfies
    (h23 : ∀ (H : Type) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h4568 : ∀ (H : Type) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H) : Satisfies M11 :=
  h4568 M11 not_cyclicSylow2 (by rw [card_M11]; decide) (four_six h23).1 (five_eight h23).1
    (four_six h23).2 (five_eight h23).2

end Mathieu11

end HPA

end
