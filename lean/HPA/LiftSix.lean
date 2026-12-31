-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.LiftStates
public import Mathlib.Data.ZMod.QuotientRing

/-! # `all:sixstate`, eight points, for group elements

`SixState.eight_points` carried to elements of the group by `Lift.lift`, with `n = 6`. A class of a label
is an element of `ZMod 6 = ZMod 3 × ZMod 2`: a trit and a bit. On the partnered rows through the apex the
multiplier is `3`: the trit is an apex shift and the bit a difference. -/

@[expose] public section

universe u

namespace HPA

open HPT

namespace Lift

variable {G : Type u} [Group G] {C : Type u} {n : ℕ}

/-- Inversion permutes the cells and exchanges the shifts. -/
theorem exists_inv [Finite C] (τ : Multiplicative (ZMod n) →* G) (ref : C → G) (X : Set G)
    (hX : Sector τ ref X) : ∃ (ι : Equiv.Perm C) (P Q : C → ZMod n),
      ∀ y a b, (el τ ref y a b)⁻¹ = el τ ref (ι y) (P y + b) (Q y + a) := by
  have zero : ∀ y, el τ ref y 0 0 = ref y := fun y => by simp [el]
  have ex : ∀ y, ∃ t : C × ZMod n × ZMod n, el τ ref t.1 t.2.1 t.2.2 = (ref y)⁻¹ := fun y => by
    have : ref y ∈ X := zero y ▸ hX.bij.mapsTo (Set.mem_univ (y, 0, 0))
    obtain ⟨t, -, ht⟩ := hX.bij.surjOn (hX.inv _ this)
    exact ⟨t, ht⟩
  choose t ht using ex
  have main : ∀ y a b, (el τ ref y a b)⁻¹ =
      el τ ref (t y).1 ((t y).2.1 + b) ((t y).2.2 + a) := fun y a b => by
    rw [← translate, ht, el, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  have inj : Function.Injective fun y => (t y).1 := by
    intro y y' h
    dsimp only at h
    have key : el τ ref y' ((t y).2.2 - (t y').2.2) ((t y).2.1 - (t y').2.1) = el τ ref y 0 0 := by
      have h1 : (el τ ref y' ((t y).2.2 - (t y').2.2) ((t y).2.1 - (t y').2.1))⁻¹ =
          (el τ ref y 0 0)⁻¹ := by
        rw [main, main, ← h, add_zero, add_zero, add_sub_cancel, add_sub_cancel]
      exact inv_injective h1
    have := hX.bij.injOn (Set.mem_univ (y', _, _)) (Set.mem_univ (y, _, _)) key
    exact (Prod.mk.inj this).1.symm
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun y => (t y).2.1,
    fun y => (t y).2.2, main⟩

namespace Six

open SixState SixState.Eight

/-- The base of a row is reversed. -/
def flip (p : Fin 3 → Fin 8 × Fin 8) : Bool := decide (p 2 = ((p 1).2, (p 0).2))

/-- The three pairs of a row are those of a triangle with first corner `(p 0).1`. -/
def Shape (p : Fin 3 → Fin 8 × Fin 8) : Prop :=
  (p 1).1 = (p 0).1 ∧ p 2 = if flip p then ((p 1).2, (p 0).2) else ((p 0).2, (p 1).2)

instance (p : Fin 3 → Fin 8 × Fin 8) : Decidable (Shape p) := by
  unfold Shape
  infer_instance

theorem pr_shape : ∀ f, Shape (pr f) := by decide

theorem pr_flip : ∀ f : Fin 26, f.val < 17 ∨ 23 ≤ f.val → flip (pr f) = false := by decide

theorem pr_apex : ∀ f : Fin 26, (pr f 0).1 = 0 ↔ 17 ≤ f.val := by decide

theorem vert_flip : ∀ i, flip (vertPair i) = false := by decide

/-- The sides `tl → hd` of a row, with the base reversed if `f`. -/
def tlS (f : Bool) : Fin 3 → Fin 3 := if f then ![0, 0, 2] else ![0, 0, 1]

/-- The heads. -/
def hdS (f : Bool) : Fin 3 → Fin 3 := if f then ![1, 2, 1] else ![1, 2, 2]

theorem sides_three (f : Bool) : ∀ i j : Fin 3, i ≠ j →
    ∃ s, (tlS f s = i ∧ hdS f s = j) ∨ (tlS f s = j ∧ hdS f s = i) := by
  cases f <;> decide

/-- The three classes of a row from the three equations for its shifts. -/
theorem classes (f : Bool) (A B sh lam : Fin 3 → ZMod 6) (m : ZMod 6)
    (e0 : A 0 + sh 0 - m * (B 0 + sh 1) = lam 0) (e1 : A 1 + sh 0 - m * (B 1 + sh 2) = lam 1)
    (e2 : (if f then A 2 + sh 2 - (B 2 + sh 1) else A 2 + sh 1 - (B 2 + sh 2)) = lam 2) (s : Fin 3) :
    A s + sh (tlS f s) - ![m, 1, 1] (tlS f s) * (B s + sh (hdS f s)) = lam s := by
  cases f <;> fin_cases s
  · exact e0
  · exact e1
  · exact (congrArg (fun t => A 2 + sh 1 - t) (one_mul _)).trans e2
  · exact e0
  · exact e1
  · exact (congrArg (fun t => A 2 + sh 2 - t) (one_mul _)).trans e2

/-- The shifts of a partnered row through the apex, in trits and bits. -/
theorem apex_solve (f : Bool) (A0 B0 A1 B1 A2 B2 l0 l1 l2 : ZMod 3 × ZMod 2)
    (trit : l1.1 = l0.1 + A1.1 - A0.1)
    (bit : l2.2 = l1.2 - l0.2 + (A2.2 - B2.2 + (A1.2 - B1.2) - (A0.2 - B0.2)))
    (s0 s1 s2 : ZMod 3 × ZMod 2) (h0 : s0 = (l0.1 - A0.1, 0))
    (h1 : s1 = (if f then -(l2.1 - (A2.1 - B2.1)) else l2.1 - (A2.1 - B2.1), A0.2 - B0.2 - l0.2))
    (h2 : s2 = (0, A1.2 - B1.2 - l1.2)) :
    A0 + s0 - (0, 1) * (B0 + s1) = l0 ∧ A1 + s0 - (0, 1) * (B1 + s2) = l1 ∧
      (if f then A2 + s2 - (B2 + s1) else A2 + s1 - (B2 + s2)) = l2 := by
  subst h0 h1 h2
  have two : ∀ a b : ZMod 2, a + 0 - 1 * (b + (a - b - (0 : ZMod 2))) = 0 := by decide
  have c0 : ∀ a b l : ZMod 2, a + 0 - 1 * (b + (a - b - l)) = l := by decide
  have c2 : ∀ a0 b0 a1 b1 a2 b2 x y : ZMod 2,
      a2 + (a0 - b0 - x) - (b2 + (a1 - b1 - y)) = y - x + (a2 - b2 + (a1 - b1) - (a0 - b0)) := by
    decide
  have c3 : ∀ a0 b0 a1 b1 a2 b2 x y : ZMod 2,
      a2 + (a1 - b1 - y) - (b2 + (a0 - b0 - x)) = y - x + (a2 - b2 + (a1 - b1) - (a0 - b0)) := by
    decide
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, ?_⟩
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_mul]
    ring
  · exact c0 _ _ _
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_mul, trit]
    ring
  · exact c0 _ _ _
  · cases f <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, Prod.fst_add]
      ring
    · exact (c2 _ _ _ _ _ _ _ _).trans bit.symm
    · simp only [Prod.fst_sub, Prod.fst_add]
      ring
    · exact (c3 _ _ _ _ _ _ _ _).trans bit.symm

theorem cyc_shape : ∀ e, Shape (cycPair e) ∧ (cycPair e 0).1 = 0 := by decide

theorem vert_shape : ∀ i, Shape (vertPair i) ∧ (vertPair i 0).1 = 0 := by decide

variable {X : Type u}

/-- The pairs of the rows. -/
def pairP : Row X ⊕ (Fin 6 × X) ⊕ (Fin 3 × Fin 2 × X) → Fin 3 → Fin 8 × Fin 8
  | .inl (.inl (j, _)) => pr ⟨j.val, by omega⟩
  | .inl (.inr (.inl (f, _, _))) => pr ⟨8 + f.val, by omega⟩
  | .inl (.inr (.inr (.inl (e, _)))) => pr ⟨17 + e.val, by omega⟩
  | .inl (.inr (.inr (.inr (i, _)))) => pr ⟨23 + i.val, by omega⟩
  | .inr (.inl (e, _)) => cycPair e
  | .inr (.inr (i, _, _)) => vertPair i

/-- The input cell of a row. -/
def input : Row X ⊕ (Fin 6 × X) ⊕ (Fin 3 × Fin 2 × X) → X
  | .inl (.inl (_, x)) => x
  | .inl (.inr (.inl (_, _, x))) => x
  | .inl (.inr (.inr (.inl (_, x)))) => x
  | .inl (.inr (.inr (.inr (_, x)))) => x
  | .inr (.inl (_, x)) => x
  | .inr (.inr (_, _, x)) => x

end Six

open SixState SixState.Eight Six in
/-- **Eight points (`all:sixstate`, second half).** A sector of free double cells for a cyclic group of
order `6` with a full list of product seeds has a filling on eight points. -/
theorem eight_points_six [Finite C] (τ : Multiplicative (ZMod 6) →* G) (ref : C → G) (X : Set G)
    (hX : Sector τ ref X) (F D : Equiv.Perm C) (a b : Fin 3 → C → ZMod 6)
    (h : Seeds τ ref F D a b) : Fills (Fin 8) X := by
  classical
  obtain ⟨ι, P, Q, hι⟩ := exists_inv τ ref X hX
  let ψ : ZMod 6 ≃+* ZMod 3 × ZMod 2 := ZMod.chineseRemainder (m := 3) (n := 2) (by decide)
  let κ6 : C → ZMod 6 := fun x => (a 2 x - b 2 x) - (a 1 x - b 1 x) + (a 0 x - b 0 x)
  let DB : (Fin 3 → Fin 8 × Fin 8) → Equiv.Perm C := fun p => if flip p then D.trans ι else D
  let fl : Row C ⊕ (Fin 6 × C) ⊕ (Fin 3 × Fin 2 × C) → Bool := fun r => flip (pairP r)
  let cell : Row C ⊕ (Fin 6 × C) ⊕ (Fin 3 × Fin 2 × C) → Fin 3 → C := fun r => ![input r,
    F (input r), if fl r then ι (D (input r)) else D (input r)]
  let A : Row C ⊕ (Fin 6 × C) ⊕ (Fin 3 × Fin 2 × C) → Fin 3 → ZMod 6 := fun r => ![a 0 (input r),
    a 1 (input r), if fl r then P (D (input r)) + b 2 (input r) else a 2 (input r)]
  let B : Row C ⊕ (Fin 6 × C) ⊕ (Fin 3 × Fin 2 × C) → Fin 3 → ZMod 6 := fun r => ![b 0 (input r),
    b 1 (input r), if fl r then Q (D (input r)) + a 2 (input r) else b 2 (input r)]
  let kb : Row C → ZMod 6 := fun r =>
    A (.inl r) 2 - B (.inl r) 2 + (A (.inl r) 1 - B (.inl r) 1) - (A (.inl r) 0 - B (.inl r) 0)
  obtain ⟨m, hm, hface, hB, hstar, hvs, hbits, hcyc, hvert, hsep⟩ :=
    SixState.eight_points F D (fun e => DB (pr ⟨17 + e.val, by omega⟩)) (fun e => DB (cycPair e))
      (fun i => if i.2 = 2 then DB (pr ⟨23 + i.1.val, by omega⟩) else DB (vertPair i.1))
      (fun x => (ψ (a 1 x - a 0 x)).1) (fun x => (ψ (κ6 x)).1)
      (fun x => (ψ (a 1 x - a 0 x)).2) (fun r => (ψ (kb r)).2)
  let R := Row C ⊕ (Fin 6 × C) ⊕ (Fin 3 × Fin 2 × C)
  have shape : ∀ r : R, Shape (pairP r) := by
    rintro ((⟨j, x⟩ | ⟨f, k, x⟩ | ⟨e, x⟩ | ⟨i, x⟩) | ⟨e, x⟩ | ⟨i, k, x⟩)
    exacts [pr_shape _, pr_shape _, pr_shape _, pr_shape _, (cyc_shape _).1, (vert_shape _).1]
  have flL : ∀ r : Row C, ¬ (pairP (.inl r : R) 0).1 = 0 → fl (.inl r) = false := by
    rintro (⟨j, x⟩ | ⟨f, k, x⟩ | ⟨e, x⟩ | ⟨i, x⟩) hr
    · exact pr_flip _ (Or.inl (show j.val < 17 by omega))
    · exact pr_flip _ (Or.inl (show 8 + f.val < 17 by omega))
    · exact (hr ((pr_apex _).2 (show 17 ≤ 17 + e.val by omega))).elim
    · exact (hr ((pr_apex _).2 (show 17 ≤ 23 + i.val by omega))).elim
  have free0 : ∀ r, (pairP (.inr r : R) 0).1 = 0 := by
    rintro (⟨e, x⟩ | ⟨i, k, x⟩)
    exacts [(cyc_shape _).2, (vert_shape _).2]
  have DBc : ∀ (p : Fin 3 → Fin 8 × Fin 8) (x : C),
      DB p x = if flip p then ι (D x) else D x := by
    intro p x
    simp only [DB]
    split_ifs <;> rfl
  have mpair : ∀ r s, (m (r, s)).1 = pairP r s ∧ (m (r, s)).2.1 = cell r s := by
    rintro ((⟨j, x⟩ | ⟨f, k, x⟩ | ⟨e, x⟩ | ⟨i, x⟩) | ⟨e, x⟩ | ⟨i, k, x⟩) s
    · obtain ⟨u, v, hh⟩ := hface j x
      refine ⟨(hh s).1, (hh s).2.1.trans ?_⟩
      fin_cases s
      · rfl
      · rfl
      · have h : fl (.inl (.inl (j, x))) = false :=
          pr_flip _ (Or.inl (show j.val < 17 by omega))
        change D x = if fl (.inl (.inl (j, x))) then ι (D x) else D x
        rw [h]
        rfl
    · refine ⟨(hB f k x s).1, (hB f k x s).2.1.trans ?_⟩
      fin_cases s
      · rfl
      · rfl
      · have h : fl (.inl (.inr (.inl (f, k, x)))) = false :=
          pr_flip _ (Or.inl (show 8 + f.val < 17 by omega))
        change D x = if fl (.inl (.inr (.inl (f, k, x)))) then ι (D x) else D x
        rw [h]
        rfl
    · obtain ⟨u, v, hh⟩ := hstar e x
      refine ⟨(hh s).1, (hh s).2.1.trans ?_⟩
      fin_cases s
      · rfl
      · rfl
      · exact DBc _ x
    · obtain ⟨u, v, hh⟩ := hvs i x
      refine ⟨(hh s).1, (hh s).2.1.trans ?_⟩
      fin_cases s
      · rfl
      · rfl
      · change (DB (pr ⟨23 + i.val, by omega⟩)) x =
          if flip (pr ⟨23 + i.val, by omega⟩) then ι (D x) else D x
        exact DBc _ x
    · obtain ⟨h1, h2, h3, h4, -⟩ := hcyc e x
      refine ⟨h1 s, ?_⟩
      fin_cases s
      · exact h2
      · exact h3
      · exact h4.trans (DBc _ x)
    · obtain ⟨h1, h2, h3, h4, -⟩ := hvert i k x
      refine ⟨h1 s, ?_⟩
      fin_cases s
      · exact h2
      · exact h3
      · have n2 : ∀ k : Fin 2, k.castSucc ≠ (2 : Fin 3) := by decide
        have e1 : flip (vertPair i) = false := vert_flip i
        refine h4.trans ?_
        change (if k.castSucc = 2 then DB (pr ⟨23 + i.val, by omega⟩) else DB (vertPair i)) x =
          if flip (vertPair i) then ι (D x) else D x
        rw [ite_eq_right (n2 k), DBc]
  have lt : ∀ r s, (pairP r s).1 < (pairP r s).2 := fun r s => by
    rw [← (mpair r s).1]
    exact hm.mapsTo (Set.mem_univ (r, s))
  -- the class of the label on a side
  let lam : R → Fin 3 → ZMod 6 := fun r s => ψ.symm ((m (r, s)).2.2.1, (m (r, s)).2.2.2)
  have lam1 : ∀ r s, (ψ (lam r s)).1 = (m (r, s)).2.2.1 := fun r s => by simp [lam]
  have lam2 : ∀ r s, (ψ (lam r s)).2 = (m (r, s)).2.2.2 := fun r s => by simp [lam]
  have ext : ∀ z w : ZMod 6, (ψ z).1 = (ψ w).1 → (ψ z).2 = (ψ w).2 → z = w :=
    fun z w h1 h2 => ψ.injective (Prod.ext h1 h2)
  have three : (ψ 3).1 = 0 ∧ (ψ 3).2 = 1 := by
    have : ψ 3 = 3 := map_ofNat ψ 3
    rw [this]
    exact ⟨by rfl, by rfl⟩
  -- the shifts
  let apex : R → Prop := fun r => (pairP r 0).1 = 0
  let q : R → ZMod 6 := fun r => lam r 2 - (A r 2 - B r 2)
  let pq : R → ZMod 6 := fun r => if fl r then -q r else q r
  let sh : R → Fin 3 → ZMod 6 := fun r => match r with
    | .inl r => if apex (.inl r) then
        ![ψ.symm ((ψ (lam (.inl r) 0 - A (.inl r) 0)).1, 0),
          ψ.symm ((ψ (pq (.inl r))).1, (ψ (A (.inl r) 0 - B (.inl r) 0 - lam (.inl r) 0)).2),
          ψ.symm (0, (ψ (A (.inl r) 1 - B (.inl r) 1 - lam (.inl r) 1)).2)]
      else ![0, A (.inl r) 0 - B (.inl r) 0 - lam (.inl r) 0,
          A (.inl r) 1 - B (.inl r) 1 - lam (.inl r) 1]
    | .inr r => ![lam (.inr r) 0 - A (.inr r) 0, pq (.inr r), 0]
  let μ : R → Fin 3 → ZMod 6 := fun r =>
    ![if apex r then (if r.isLeft then 3 else 0) else 1, 1, 1]
  let tl : R → Fin 3 → Fin 3 := fun r => tlS (fl r)
  let hd : R → Fin 3 → Fin 3 := fun r => hdS (fl r)
  have tlhd : ∀ r, (∀ i j : Fin 3, i ≠ j → ∃ s, (tl r s = i ∧ hd r s = j) ∨
      (tl r s = j ∧ hd r s = i)) := fun r => sides_three (fl r)
  have μhd : ∀ r s, μ r (hd r s) = 1 := by
    intro r s
    simp only [hd, hdS]
    cases fl r <;> fin_cases s <;> rfl
  let v : R → Fin 3 → Fin 8 := fun r => ![(pairP r 0).1, (pairP r 0).2, (pairP r 1).2]
  have ends : ∀ r s, (pairP r s).1 = v r (tl r s) ∧ (pairP r s).2 = v r (hd r s) := by
    intro r s
    obtain ⟨h1, h2⟩ := shape r
    change pairP r 2 = if fl r then _ else _ at h2
    simp only [tl, hd, tlS, hdS]
    fin_cases s
    · cases fl r <;> exact ⟨rfl, rfl⟩
    · cases fl r <;> exact ⟨h1, rfl⟩
    · change (pairP r 2).1 = _ ∧ (pairP r 2).2 = _
      rw [h2]
      cases fl r <;> exact ⟨rfl, rfl⟩
  have hv : ∀ r, Function.Injective (v r) := by
    intro r i j hij
    have h01 : v r 0 ≠ v r 1 := (lt r 0).ne
    have h02 : v r 0 ≠ v r 2 := ((shape r).1 ▸ lt r 1).ne
    have h12 : v r 1 ≠ v r 2 := by
      have h2 := lt r 2
      rw [(ends r 2).1, (ends r 2).2] at h2
      simp only [tl, hd, tlS, hdS] at h2
      cases hf : fl r <;> simp only [hf] at h2
      · exact h2.ne
      · exact h2.ne'
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (h01 hij).elim
      | exact (h02 hij).elim
      | exact (h12 hij).elim
      | exact (h01 hij.symm).elim
      | exact (h02 hij.symm).elim
      | exact (h12 hij.symm).elim
  -- the model's shape of trits and bits
  have bit3 : ∀ x y z k : ZMod 2, x + y + z = k → z = y - x + k := by decide
  have bits : ∀ r : Row C, (ψ (lam (.inl r) 2)).2 =
      (ψ (lam (.inl r) 1)).2 - (ψ (lam (.inl r) 0)).2 + (ψ (kb r)).2 := by
    intro r
    rw [lam2, lam2, lam2]
    exact bit3 _ _ _ _ (hbits r)
  have partnered : ∀ r : Row C, ¬ apex (.inl r) →
      lam (.inl r) 2 = lam (.inl r) 1 - lam (.inl r) 0 + ((A (.inl r) 2 - B (.inl r) 2) -
        (A (.inl r) 1 - B (.inl r) 1) + (A (.inl r) 0 - B (.inl r) 0)) := by
    intro r hr
    have f := flL r hr
    have k6 : (A (.inl r) 2 - B (.inl r) 2) - (A (.inl r) 1 - B (.inl r) 1) +
        (A (.inl r) 0 - B (.inl r) 0) = κ6 (input (.inl r)) := by
      simp only [A, B, f, Bool.false_eq_true, ite_false]
      rfl
    refine ext _ _ ?_ ?_
    · rw [k6, map_add, map_sub, Prod.fst_add, Prod.fst_sub, lam1, lam1, lam1]
      rcases r with ⟨j, x⟩ | ⟨g, k, x⟩ | ⟨e, x⟩ | ⟨i, x⟩
      · obtain ⟨u, w, hh⟩ := hface j x
        rw [(hh 0).2.2, (hh 1).2.2, (hh 2).2.2]
        rfl
      · rw [(hB g k x 0).2.2, (hB g k x 1).2.2, (hB g k x 2).2.2]
        have : ∀ k c : ZMod 3, k + c = -k - k + c := by decide
        exact this _ _
      · exact (hr ((pr_apex _).2 (show 17 ≤ 17 + e.val by omega))).elim
      · exact (hr ((pr_apex _).2 (show 17 ≤ 23 + i.val by omega))).elim
    · have two : ∀ d e g : ZMod 2, d + e - g = d - e + g := by decide
      have : (ψ (kb r)).2 = (ψ ((A (.inl r) 2 - B (.inl r) 2) -
          (A (.inl r) 1 - B (.inl r) 1) + (A (.inl r) 0 - B (.inl r) 0))).2 := by
        simp only [kb, map_add, map_sub, Prod.snd_add, Prod.snd_sub]
        exact two _ _ _
      rw [bits r, this]
      simp only [map_add, map_sub, Prod.snd_add, Prod.snd_sub]
  have freeshape : ∀ r, lam (.inr r : R) 1 = lam (.inr r) 0 + (A (.inr r) 1 - A (.inr r) 0) := by
    intro r
    change _ = _ + (a 1 (input (.inr r : R)) - a 0 (input (.inr r : R)))
    refine ext _ _ ?_ ?_
    · rw [map_add, Prod.fst_add, lam1, lam1]
      rcases r with ⟨e, x⟩ | ⟨i, k, x⟩
      · exact (hcyc e x).2.2.2.2.1
      · exact (hvert i k x).2.2.2.2.1
    · rw [map_add, Prod.snd_add, lam2, lam2]
      rcases r with ⟨e, x⟩ | ⟨i, k, x⟩
      · exact (hcyc e x).2.2.2.2.2
      · exact (hvert i k x).2.2.2.2.2
  have trits : ∀ r : Row C, apex (.inl r) → (ψ (lam (.inl r) 1)).1 =
      (ψ (lam (.inl r) 0)).1 + (ψ (A (.inl r) 1)).1 - (ψ (A (.inl r) 0)).1 := by
    intro r hr
    have key : (m (.inl r, 1)).2.2.1 = (m (.inl r, 0)).2.2.1 +
        (ψ (A (.inl r) 1 - A (.inl r) 0)).1 := by
      change _ = _ + (ψ (a 1 (input (.inl r : R)) - a 0 (input (.inl r : R)))).1
      rcases r with ⟨j, x⟩ | ⟨g, k, x⟩ | ⟨e, x⟩ | ⟨i, x⟩
      · have h := (pr_apex _).1 hr
        exact absurd (show 17 ≤ j.val from h) (by omega)
      · have h := (pr_apex _).1 hr
        exact absurd (show 17 ≤ 8 + g.val from h) (by omega)
      · obtain ⟨u, w, hh⟩ := hstar e x
        rw [(hh 0).2.2, (hh 1).2.2]
        rfl
      · obtain ⟨u, w, hh⟩ := hvs i x
        rw [(hh 0).2.2, (hh 1).2.2]
        rfl
    rw [lam1, lam1, key, map_sub, Prod.fst_sub, add_sub_assoc]
  -- the classes come out right
  have cls : ∀ r s, A r s + sh r (tl r s) - μ r (tl r s) * (B r s + sh r (hd r s)) = lam r s := by
    intro r s
    have main : (A r 0 + sh r 0 - μ r 0 * (B r 0 + sh r 1) = lam r 0) ∧
        (A r 1 + sh r 0 - μ r 0 * (B r 1 + sh r 2) = lam r 1) ∧
        (if fl r then A r 2 + sh r 2 - (B r 2 + sh r 1) else A r 2 + sh r 1 - (B r 2 + sh r 2)) =
          lam r 2 := by
      rcases r with r | r
      · by_cases hr : apex (.inl r)
        · have m0 : μ (.inl r) 0 = 3 := by
            change (if apex (.inl r) then (3 : ZMod 6) else 1) = 3
            rw [ite_eq_left hr]
          have s0 : ψ (sh (.inl r) 0) =
              ((ψ (lam (.inl r) 0)).1 - (ψ (A (.inl r) 0)).1, 0) := by
            have : sh (.inl r) 0 = ψ.symm ((ψ (lam (.inl r) 0 - A (.inl r) 0)).1, 0) := by
              simp only [sh, ite_eq_left hr]
              rfl
            rw [this, ψ.apply_symm_apply, map_sub, Prod.fst_sub]
          have s1 : ψ (sh (.inl r) 1) =
              (if fl (.inl r) then
                  -((ψ (lam (.inl r) 2)).1 - ((ψ (A (.inl r) 2)).1 - (ψ (B (.inl r) 2)).1))
                else (ψ (lam (.inl r) 2)).1 - ((ψ (A (.inl r) 2)).1 - (ψ (B (.inl r) 2)).1),
                (ψ (A (.inl r) 0)).2 - (ψ (B (.inl r) 0)).2 - (ψ (lam (.inl r) 0)).2) := by
            have : sh (.inl r) 1 = ψ.symm ((ψ (pq (.inl r))).1,
                (ψ (A (.inl r) 0 - B (.inl r) 0 - lam (.inl r) 0)).2) := by
              simp only [sh, ite_eq_left hr]
              rfl
            rw [this, ψ.apply_symm_apply]
            refine Prod.ext ?_ ?_
            · simp only [pq, q]
              cases fl (.inl r) <;>
                simp only [Bool.false_eq_true, ite_true, ite_false, map_neg, map_sub, Prod.fst_neg,
                  Prod.fst_sub]
            · simp only [map_sub, Prod.snd_sub]
          have s2 : ψ (sh (.inl r) 2) =
              (0, (ψ (A (.inl r) 1)).2 - (ψ (B (.inl r) 1)).2 - (ψ (lam (.inl r) 1)).2) := by
            have : sh (.inl r) 2 =
                ψ.symm (0, (ψ (A (.inl r) 1 - B (.inl r) 1 - lam (.inl r) 1)).2) := by
              simp only [sh, ite_eq_left hr]
              rfl
            rw [this, ψ.apply_symm_apply, map_sub, map_sub, Prod.snd_sub, Prod.snd_sub]
          have bit : (ψ (lam (.inl r) 2)).2 = (ψ (lam (.inl r) 1)).2 - (ψ (lam (.inl r) 0)).2 +
              ((ψ (A (.inl r) 2)).2 - (ψ (B (.inl r) 2)).2 +
                ((ψ (A (.inl r) 1)).2 - (ψ (B (.inl r) 1)).2) -
                ((ψ (A (.inl r) 0)).2 - (ψ (B (.inl r) 0)).2)) := by
            rw [bits r]
            simp only [kb, map_add, map_sub, Prod.snd_add, Prod.snd_sub]
          have p3 : ψ 3 = (0, 1) := Prod.ext three.1 three.2
          obtain ⟨g0, g1, g2⟩ := apex_solve (fl (.inl r)) _ _ _ _ _ _ _ _ _ (trits r hr) bit
            _ _ _ s0 s1 s2
          rw [m0]
          refine ⟨ψ.injective ?_, ψ.injective ?_, ψ.injective ?_⟩
          · rw [map_sub, map_add, map_mul, map_add, p3]
            exact g0
          · rw [map_sub, map_add, map_mul, map_add, p3]
            exact g1
          · refine Eq.trans ?_ g2
            cases fl (.inl r) <;>
              simp only [Bool.false_eq_true, ite_true, ite_false, map_sub, map_add]
        · have f := flL r hr
          have m0 : μ (.inl r) 0 = 1 := by
            change (if apex (.inl r) then (3 : ZMod 6) else 1) = 1
            rw [ite_eq_right hr]
          have s0 : sh (.inl r) 0 = 0 := by
            simp only [sh, ite_eq_right hr]
            rfl
          have s1 : sh (.inl r) 1 = A (.inl r) 0 - B (.inl r) 0 - lam (.inl r) 0 := by
            simp only [sh, ite_eq_right hr]
            rfl
          have s2 : sh (.inl r) 2 = A (.inl r) 1 - B (.inl r) 1 - lam (.inl r) 1 := by
            simp only [sh, ite_eq_right hr]
            rfl
          rw [m0, s0, s1, s2, f]
          simp only [Bool.false_eq_true, ite_false]
          rw [partnered r hr]
          refine ⟨by ring, by ring, by ring⟩
      · have m0 : μ (.inr r) 0 = 0 := by
          change (if apex (.inr r) then (0 : ZMod 6) else 1) = 0
          exact ite_eq_left (free0 r)
        have s0 : sh (.inr r) 0 = lam (.inr r) 0 - A (.inr r) 0 := rfl
        have s1 : sh (.inr r) 1 = pq (.inr r) := rfl
        have s2 : sh (.inr r) 2 = 0 := rfl
        rw [m0, s0, s1, s2]
        refine ⟨by ring, ?_, ?_⟩
        · rw [freeshape r]
          ring
        · simp only [pq, q]
          cases fl (.inr r) <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> ring
    exact classes (fl r) (A r) (B r) (sh r) (lam r) _ main.1 main.2.1 main.2.2 s
  -- apply the general lemma
  let E := {p : Fin 8 × Fin 8 // p.1 < p.2}
  let e : R → Fin 3 → E := fun r s => ⟨pairP r s, lt r s⟩
  let part3 : E → C → ZMod 3 → Prop := fun p x t =>
    ∃ r : Row C, ∃ s, pairP (.inl r : R) s = p.1 ∧ cell (.inl r) s = x ∧ (m (.inl r, s)).2.2.1 = t
  let M : E → C → ZMod 6 → ZMod 6 := fun p x c =>
    if p.1.1 = 0 then (if part3 p x (ψ c).1 then 3 else 0) else 1
  refine lift τ ref X hX (E := E) (ι := R) (fun p => p.1.1) (fun p => p.1.2) ?_ ?_ v hv
    (fun r => corners (el τ ref (input r) (a 0 (input r)) (b 0 (input r)))
      (el τ ref (F (input r)) (a 1 (input r)) (b 1 (input r)))) tl hd tlhd e
    (fun r s => (ends r s).1) (fun r s => (ends r s).2) cell A B ?_ sh μ μhd M ?_ ?_ ?_
  · intro p r hpr
    rcases lt_or_gt_of_ne hpr with hlt | hlt
    · exact ⟨⟨(p, r), hlt⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(r, p), hlt⟩, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨p, p'⟩, hp⟩ ⟨⟨r, r'⟩, hr⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Subtype.ext (Prod.ext h1 h2)
    · dsimp only at h1 h2
      subst h1 h2
      exact absurd (lt_trans hp hr) (lt_irrefl _)
  · intro r s
    obtain ⟨h0, h1, h2⟩ := corners_quot _ _ _ (h (input r))
    cases hf : fl r <;> simp only [tl, hd, cell, A, B, hf, Bool.false_eq_true, ite_true,
      ite_false] <;> fin_cases s
    exacts [h0, h1, h2, h0, h1, by
      change _ = el τ ref (ι (D (input r))) (P (D (input r)) + b 2 (input r))
        (Q (D (input r)) + a 2 (input r))
      rw [← hι, ← h2, mul_inv_rev, inv_inv]
      rfl]
  · intro p x y z
    have keep : p.1.1 = 0 → ∀ c, (ψ (y - M p x c * z)).1 = (ψ y).1 := by
      intro hp c
      have : (ψ (M p x c)).1 = 0 := by
        simp only [M, ite_eq_left hp]
        split_ifs
        · exact three.1
        · rw [map_zero]
          rfl
      rw [map_sub, map_mul, Prod.fst_sub, Prod.fst_mul, this, zero_mul, sub_zero]
    have same : ∀ c, (ψ c).1 = (ψ y).1 → M p x c = M p x y := fun c hc => by
      simp only [M, hc]
    by_cases hp : p.1.1 = 0
    · refine ⟨y - M p x y * z, ?_, fun c hc => ?_⟩
      · change y - M p x (y - M p x y * z) * z = y - M p x y * z
        rw [same _ (keep hp y)]
      · have : (ψ c).1 = (ψ y).1 := by
          rw [← hc]
          exact keep hp c
        rw [← same c this, hc]
    · have m1 : ∀ c, M p x c = 1 := fun c => ite_eq_right hp
      refine ⟨y - z, ?_, fun c hc => ?_⟩
      · change y - M p x (y - z) * z = y - z
        rw [m1, one_mul]
      · rw [← hc, m1, one_mul]
  · intro r s
    rw [cls]
    change (if (pairP r s).1 = 0 then (if part3 (e r s) (cell r s) (ψ (lam r s)).1 then (3 : ZMod 6)
      else 0) else 1) = μ r (tl r s)
    rw [lam1]
    have corner : (pairP r s).1 = 0 ↔ apex r ∧ tl r s = 0 := by
      rw [(ends r s).1]
      have h0 : ∀ i, v r i = 0 ↔ apex r ∧ i = 0 := by
        have h01 : v r 0 < v r 1 := lt r 0
        have h02 : v r 0 < v r 2 := by
          have h := lt r 1
          rw [(shape r).1] at h
          exact h
        intro i
        fin_cases i
        · exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩
        · exact ⟨fun h => absurd (show v r 1 = 0 from h ▸ rfl) (Fin.ne_zero_of_lt h01),
            fun h => absurd (show (1 : Fin 3) = 0 from h.2) (by decide)⟩
        · exact ⟨fun h => absurd (show v r 2 = 0 from h ▸ rfl) (Fin.ne_zero_of_lt h02),
            fun h => absurd (show (2 : Fin 3) = 0 from h.2) (by decide)⟩
      exact h0 _
    by_cases hp : (pairP r s).1 = 0
    · obtain ⟨ha, ht⟩ := corner.1 hp
      rw [ite_eq_left hp, ht]
      change _ = (if apex r then (if r.isLeft then (3 : ZMod 6) else 0) else 1)
      rw [ite_eq_left ha]
      rcases r with r | r
      · exact ite_eq_left ⟨r, s, rfl, rfl, rfl⟩
      · refine ite_eq_right ?_
        rintro ⟨r', s', h1, h2, h3⟩
        have h1' : (m (.inl r', s')).1 = pairP (.inr r : R) s := (mpair _ _).1.trans h1
        have := hsep (.inl r', s') (.inr r, s) (by rw [h1']; exact hp)
          (h1'.trans (mpair _ _).1.symm) ((mpair _ _).2.trans (h2.trans (mpair _ _).2.symm)) h3
        exact Bool.noConfusion this
    · rw [ite_eq_right hp]
      have : μ r (tl r s) = 1 := by
        have key : ∀ i, (apex r ∧ i = 0 → False) → μ r i = 1 := by
          intro i hi
          fin_cases i
          · exact ite_eq_right fun ha => hi ⟨ha, rfl⟩
          · rfl
          · rfl
        exact key _ fun h => hp (corner.2 h)
      exact this.symm
  · simp only [cls]
    constructor
    · rintro ⟨r, s⟩ ⟨r', s'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      have h1' : pairP r s = pairP r' s' := congrArg Subtype.val h1
      have h3' := ψ.symm.injective h3
      refine hm.injOn (Set.mem_univ _) (Set.mem_univ _) (Prod.ext ?_ (Prod.ext ?_ h3'))
      · rw [(mpair r s).1, (mpair r' s').1, h1']
      · rw [(mpair r s).2, (mpair r' s').2, h2]
    · rintro ⟨p, x, c⟩
      obtain ⟨⟨r, s⟩, -, hh⟩ := hm.surjOn (show (p.1, x, ψ c) ∈ {l | l.1.1 < l.1.2} from p.2)
      refine ⟨(r, s), Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)⟩
      · exact (mpair r s).1.symm.trans (congrArg Prod.fst hh)
      · exact (mpair r s).2.symm.trans (congrArg (fun t => t.2.1) hh)
      · change ψ.symm ((m (r, s)).2.2.1, (m (r, s)).2.2.2) = c
        rw [hh]
        exact ψ.symm_apply_apply c

end Lift

end HPA
