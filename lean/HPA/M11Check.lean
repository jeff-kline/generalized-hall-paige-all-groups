-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.M11Data
public import HPT.Structure

/-! # Permutation codes and the kernel checks for `M11`

A permutation of eleven points is coded by a number.  The finite checks on the data of `HPA/M11Data.lean`
used in `HPA/M11.lean` are decided here by the kernel. -/

@[expose] public noncomputable section

namespace HPA

namespace Mathieu11

open M11Data

/-! ## Permutations of eleven points as numbers -/

def enc (l : List Nat) : Nat := l.foldr (fun d acc => acc * 16 + d) 0

def dig (c i : Nat) : Nat := c / 16 ^ i % 16

/-- The composite `a ∘ b`. -/
def comp (a b : Nat) : Nat := enc ((List.range 11).map fun i => dig a (dig b i))

def id0 : Nat := enc (List.range 11)

def Valid (c : Nat) : Prop :=
  comp c id0 = c ∧ (∀ i : Fin 11, dig c i < 11) ∧ ∀ i j : Fin 11, dig c i = dig c j → i = j

instance (c : Nat) : Decidable (Valid c) := by unfold Valid; infer_instance

theorem dig_enc : ∀ (l : List Nat), (∀ d ∈ l, d < 16) → ∀ (i : Nat) (h : i < l.length),
    dig (enc l) i = l[i]
  | [], _, i, h => by simp at h
  | a :: t, hl, i, h => by
    have ha : a < 16 := hl a (by simp)
    have e : enc (a :: t) = enc t * 16 + a := rfl
    cases i with
    | zero =>
      simp only [dig, pow_zero, Nat.div_one, List.getElem_cons_zero, e]
      omega
    | succ i =>
      have d : (enc t * 16 + a) / 16 = enc t := by omega
      have := dig_enc t (fun d hd => hl d (List.mem_cons_of_mem _ hd)) i (by simpa using h)
      simp only [dig] at this ⊢
      rw [e, pow_succ', ← Nat.div_div_eq_div_mul, d, List.getElem_cons_succ]
      exact this

theorem dig_lt (c i : Nat) : dig c i < 16 := Nat.mod_lt _ (by decide)

theorem dig_comp (a b i : Nat) (h : i < 11) : dig (comp a b) i = dig a (dig b i) := by
  unfold comp
  rw [dig_enc _ (fun d hd => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
    exact dig_lt _ _) i (by simpa using h)]
  simp

theorem dig_id (i : Nat) (h : i < 11) : dig id0 i = i := by
  unfold id0
  rw [dig_enc _ (fun d hd => by
    have := List.mem_range.1 hd
    omega) i (by simpa using h)]
  simp

theorem comp_congr {a a' b b' : Nat} (h : ∀ i < 11, dig a (dig b i) = dig a' (dig b' i)) :
    comp a b = comp a' b' := by
  unfold comp
  congr 1
  exact List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

theorem valid_comp {a b : Nat} (ha : Valid a) (hb : Valid b) : Valid (comp a b) := by
  have lt : ∀ i < 11, dig b i < 11 := fun i hi => hb.2.1 ⟨i, hi⟩
  refine ⟨comp_congr fun i hi => ?_, fun i => ?_, fun i j e => ?_⟩
  · rw [dig_id i hi, dig_comp _ _ _ hi]
  · rw [dig_comp _ _ _ i.2]
    exact ha.2.1 ⟨_, lt _ i.2⟩
  · rw [dig_comp _ _ _ i.2, dig_comp _ _ _ j.2] at e
    have := ha.2.2 ⟨_, lt _ i.2⟩ ⟨_, lt _ j.2⟩ e
    exact hb.2.2 i j (Fin.mk.inj this)

def act (c : Nat) (i : Fin 11) : Fin 11 := ⟨dig c i % 11, Nat.mod_lt _ (by decide)⟩

/-- The permutation with code `c` (the identity if `c` is not a code). -/
noncomputable def perm (c : Nat) : Equiv.Perm (Fin 11) :=
  open Classical in
  if h : Function.Bijective (act c) then Equiv.ofBijective _ h else 1

theorem perm_val {c : Nat} (h : Valid c) (i : Fin 11) : (perm c i).val = dig c i := by
  have inj : Function.Injective (act c) := fun i j e => by
    have := Fin.mk.inj e
    rw [Nat.mod_eq_of_lt (h.2.1 i), Nat.mod_eq_of_lt (h.2.1 j)] at this
    exact h.2.2 i j this
  rw [perm, dite_eq_left ⟨inj, Finite.surjective_of_injective inj⟩]
  exact Nat.mod_eq_of_lt (h.2.1 i)

theorem perm_comp {a b : Nat} (ha : Valid a) (hb : Valid b) : perm (comp a b) = perm a * perm b := by
  ext i
  rw [Equiv.Perm.mul_apply, perm_val (valid_comp ha hb), perm_val ha, perm_val hb, dig_comp _ _ _ i.2]

theorem valid_id : Valid id0 := by decide +kernel

theorem perm_id : perm id0 = 1 := by
  ext i
  rw [perm_val valid_id, dig_id _ i.2]
  rfl

theorem perm_inj {a b : Nat} (ha : Valid a) (hb : Valid b) (e : perm a = perm b) : a = b := by
  rw [← ha.1, ← hb.1]
  refine comp_congr fun i hi => ?_
  have h := congrArg (fun p => (p ⟨i, hi⟩).val) e
  simp only [perm_val ha, perm_val hb] at h
  rw [dig_id i hi]
  exact h

/-! ## The checks -/

theorem chk_valid : ∀ c ∈ genX :: genY :: (ds ++ vs ++ reps), Valid c := by decide +kernel

theorem chk_len : ds.length = 144 ∧ vs.length = 9 ∧ reps.length = 96 ∧ dWit.length = 144 ∧
    repWit.length = 96 ∧ ds.Nodup ∧ vs.Nodup ∧ id0 ∈ vs ∧ id0 ∈ ds := by decide +kernel

theorem chk_v : (∀ a ∈ vs, ∀ b ∈ vs, comp a b ∈ vs) ∧ (∀ a ∈ vs, ∃ b ∈ vs, comp a b = id0) := by
  decide +kernel

theorem chk_vd : ∀ a ∈ vs, ∀ d ∈ ds, comp a d ∈ ds := by decide +kernel

theorem chk_norm : ∀ d ∈ ds, ∀ a ∈ vs, comp d a ∈ vs.map (comp · d) := by decide +kernel

theorem chk_nonnorm : ∀ r ∈ reps, ∃ a ∈ vs, comp r a ∉ vs.map (comp · r) := by decide +kernel

def word (w : List Bool) : Nat := w.foldl (fun c s => comp c (cond s genY genX)) id0

theorem chk_words : dWords.map word = ds ∧ repWords.map word = reps := by decide +kernel

/-- The element in place `w`: first `D`, then the cells. -/
def elt (w : Nat) : Nat :=
  if w < 144 then ds.getD w id0
  else comp (vs.getD ((w - 144) / 9 % 9) id0)
    (comp (reps.getD ((w - 144) / 81) id0) (vs.getD ((w - 144) % 9) id0))

def stepOk (c : Nat) (w : Nat × Nat) : Bool :=
  comp c genX == elt w.1 && comp c genY == elt w.2 && decide (w.1 < 7920) && decide (w.2 < 7920)

theorem chk_dstep : (ds.zip dWit).all (fun p => stepOk p.1 p.2) = true := by decide +kernel

def repOk (p : Nat × List (Nat × Nat)) : Bool :=
  p.2.length == 9 && (vs.zip p.2).all fun q => stepOk (comp p.1 q.1) q.2

theorem chk_rstep1 : ((reps.zip repWit).take 32).all repOk = true := by decide +kernel
theorem chk_rstep2 : (((reps.zip repWit).drop 32).take 32).all repOk = true := by decide +kernel
theorem chk_rstep3 : ((reps.zip repWit).drop 64).all repOk = true := by decide +kernel

theorem chk_rstep : (reps.zip repWit).all repOk = true := by
  have e : ∀ l : List (Nat × List (Nat × Nat)),
      l = l.take 32 ++ ((l.drop 32).take 32 ++ l.drop 64) := fun l => by
    rw [show l.drop 64 = (l.drop 32).drop 32 by rw [List.drop_drop], List.take_append_drop,
      List.take_append_drop]
  rw [e (reps.zip repWit), List.all_append, List.all_append, chk_rstep1, chk_rstep2, chk_rstep3]
  rfl

end Mathieu11

end HPA

end
