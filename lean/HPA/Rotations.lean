-- SPDX-License-Identifier: GPL-3.0-only
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Ring

/-! # The rotational starter for eight points (`all:circle`, first alternative)

The eight points are `ZMod 7` and a point at infinity. The finite triangle with apex `j` has leaves `j + 1`
and `j - 2`. Its edges are the two spokes (roles `0` and `1`) and the base from `j + 1` to `j - 2`
(role `2`); `tail r j` and `head r j` are the ends of the edge of role `r` in the translate `j`, and every
pair of finite points is such an edge exactly once (`bijective_pairs`).

The cells are abstract: a finite set `X`, the permutations `F` (the cell on the second spoke) and `D` (the
cell on the base). Labels are classes: on a finite pair a cell and a trit difference `d`, on a pair
`(∞, p)` a cell and a trit shift `a` at `∞`. On a finite triangle with input cell `x` the differences are
`d₁`, `d₂` and `d₂ - d₁ + κ x`; on a triangle through `∞` the second spoke has shift `a + c x` and the base
difference is free. The passage from these classes to group elements (common translation of the shifts) is
in `HPA/LiftStates.lean`.

`eight_points` is the first alternative of the lemma, `eight_points_split` the second (red and blue). -/

@[expose] public section

universe u

namespace HPA

namespace Rotations

/-- The first end of the edge of role `r` of the triangle `j`. -/
def tail (r : Fin 3) (j : ZMod 7) : ZMod 7 := ![j, j, j + 1] r

/-- The second end. -/
def head (r : Fin 3) (j : ZMod 7) : ZMod 7 := ![j + 1, j - 2, j - 2] r

theorem tail_ne_head : ∀ r j, tail r j ≠ head r j := by decide

/-- **The starter.** The translates of the triangle `(0, 1, -2)` contain every unordered pair of distinct
residues exactly once. -/
theorem bijective_pairs : Function.Bijective fun t : Fin 3 × ZMod 7 =>
    (⟨s(tail t.1 t.2, head t.1 t.2), by
      rw [Sym2.mk_isDiag_iff]
      exact tail_ne_head _ _⟩ : {z : Sym2 (ZMod 7) // ¬ z.IsDiag}) := by
  have inj : ∀ t t' : Fin 3 × ZMod 7,
      (tail t.1 t.2 = tail t'.1 t'.2 ∧ head t.1 t.2 = head t'.1 t'.2) ∨
        (tail t.1 t.2 = head t'.1 t'.2 ∧ head t.1 t.2 = tail t'.1 t'.2) → t = t' := by decide
  have sur : ∀ a b : ZMod 7, a ≠ b → ∃ r j, (tail r j = a ∧ head r j = b) ∨
      (tail r j = b ∧ head r j = a) := by decide
  constructor
  · intro t t' h
    exact inj t t' (Sym2.eq_iff.1 (congrArg Subtype.val h))
  · rintro ⟨z, hz⟩
    induction z using Sym2.inductionOn with
    | _ a b =>
    obtain ⟨r, j, h⟩ := sur a b fun e => hz (Sym2.mk_isDiag_iff.2 e)
    exact ⟨(r, j), Subtype.ext (Sym2.eq_iff.2 h)⟩

/-- Each residue is the first end of exactly one edge of a given role, and the second end of one. -/
theorem bijective_ends (r : Fin 3) : Function.Bijective (tail r) ∧ Function.Bijective (head r) := by
  revert r
  decide

/-- **Eight points.** Let the cells carry permutations `F` and `D`, a two-colouring `red` that `F`
reverses (`F` has even cycles) and a distinguished trit `τ` transported by `F` (`τ (F x) = τ x + c x`:
the trit transport around each cycle is trivial). Then there are finite triangles `R` (translate, input
cell, `d₁`, `d₂`) and triangles through `∞` `S` (the role and translate of the base edge, input cell, shift
`a`, base difference `d`) such that

* the finite pairs receive every (role, translate, cell, difference) exactly once, from the three edges of
  the rows of `R` and the bases of the rows of `S`;
* the pairs `(∞, p)` receive every (point, cell, shift) exactly once, from the two spokes of the rows
  of `S`. -/
theorem eight_points {X : Type u} [Finite X] (F D : Equiv.Perm X) (red : X → Bool)
    (hred : ∀ x, red (F x) = !red x) (c κ τ : X → ZMod 3) (hτ : ∀ x, τ (F x) = τ x + c x) :
    ∃ (R : Set (ZMod 7 × X × ZMod 3 × ZMod 3)) (S : Set (Fin 3 × ZMod 7 × X × ZMod 3 × ZMod 3)),
      Function.Bijective (Sum.elim
        (fun t : R × Fin 3 => (t.2, t.1.1.1,
          ![t.1.1.2.1, F t.1.1.2.1, D t.1.1.2.1] t.2,
          ![t.1.1.2.2.1, t.1.1.2.2.2,
            t.1.1.2.2.2 - t.1.1.2.2.1 + κ t.1.1.2.1] t.2))
        (fun s : S => (s.1.1, s.1.2.1, D s.1.2.2.1, s.1.2.2.2.2))) ∧
      Function.Bijective (fun t : S × Bool =>
        if t.2 then (head t.1.1.1 t.1.1.2.1, F t.1.1.2.2.1, t.1.1.2.2.2.1 + c t.1.1.2.2.1)
        else (tail t.1.1.1 t.1.1.2.1, t.1.1.2.2.1, t.1.1.2.2.2.1)) := by
  have := Fintype.ofFinite X
  have three : ∀ d t : ZMod 3, d = t ∨ d = t + 1 ∨ d = t + 2 := by decide
  have n1 : ∀ t : ZMod 3, t + 1 ≠ t := by decide
  have n2 : ∀ t : ZMod 3, t + 2 ≠ t := by decide
  have n12 : ∀ t : ZMod 3, t + 1 ≠ t + 2 := by decide
  have neg : ∀ k : ZMod 3, -k - k = k := by decide
  have one2 : ∀ d : ZMod 3, d ≠ 0 → -(-d) = d ∧ (-d ≠ 0) := by decide
  -- red inputs take two difference copies, blue inputs three
  let R : Set (ZMod 7 × X × ZMod 3 × ZMod 3) :=
    {t | t.2.2.2 = -t.2.2.1 ∧ (red t.2.1 = true → t.2.2.1 ≠ 0)}
  -- the role of the difference that every base cell misses among the two spokes
  let ρ : X → Fin 3 := fun y => if red y then 0 else 1
  let S : Set (Fin 3 × ZMod 7 × X × ZMod 3 × ZMod 3) :=
    {s | (s.1 = ρ (D s.2.2.1) ∧ s.2.2.2.2 = 0 ∧
        s.2.2.2.1 = if red s.2.2.1 then τ s.2.2.1 + 1 else τ s.2.2.1) ∨
      (red s.2.2.1 = true ∧ s.1 = 2 ∧ s.2.2.2.2 = κ s.2.2.1 ∧ s.2.2.2.1 = τ s.2.2.1 + 2)}
  have ρ2 : ∀ y, ρ y ≠ 2 := fun y => by
    simp only [ρ]
    split_ifs <;> decide
  refine ⟨R, S, ?_, ?_⟩
  · constructor
    · rintro (⟨⟨⟨j, x, d1, d2⟩, h⟩, r⟩ | ⟨⟨r, j, x, a, d⟩, h⟩)
        (⟨⟨⟨j', x', d1', d2'⟩, h'⟩, r'⟩ | ⟨⟨r', j', x', a', d'⟩, h'⟩) e
      · obtain ⟨e2, e1⟩ := h
        obtain ⟨e2', e1'⟩ := h'
        simp only [Sum.elim_inl, Prod.mk.injEq] at e e2 e2'
        obtain ⟨rfl, rfl, ex, ed⟩ := e
        subst e2 e2'
        fin_cases r
        · change x = x' at ex
          change d1 = d1' at ed
          subst ex ed
          rfl
        · change F x = F x' at ex
          change -d1 = -d1' at ed
          obtain rfl := F.injective ex
          obtain rfl := neg_injective ed
          rfl
        · change D x = D x' at ex
          change -d1 - d1 + κ x = -d1' - d1' + κ x' at ed
          obtain rfl := D.injective ex
          rw [neg, neg] at ed
          obtain rfl := add_right_cancel ed
          rfl
      · -- a finite edge is never a difference missed at infinity
        exfalso
        obtain ⟨e2, e1⟩ := h
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at e e2
        obtain ⟨rfl, rfl, ex, ed⟩ := e
        subst e2
        rcases h' with ⟨hr, hd, -⟩ | ⟨hx, hr, hd, -⟩
        · change r = ρ (D x') at hr
          change _ = d' at ed
          change d' = 0 at hd
          subst hd
          subst hr
          cases hy : red (D x')
          · simp only [ρ, hy, Bool.false_eq_true, ite_false] at ex ed
            change F x = D x' at ex
            change -d1 = 0 at ed
            refine e1 ?_ (neg_eq_zero.1 ed)
            rw [← ex, hred] at hy
            simpa using hy
          · simp only [ρ, hy, ite_true] at ex ed
            change x = D x' at ex
            change d1 = 0 at ed
            exact e1 (ex ▸ hy) ed
        · change r = 2 at hr
          change d' = κ x' at hd
          subst hr
          change D x = D x' at ex
          change -d1 - d1 + κ x = d' at ed
          obtain rfl := D.injective ex
          rw [neg, hd] at ed
          exact e1 hx (by simpa using ed)
      · exfalso
        obtain ⟨e2, e1⟩ := h'
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at e e2
        obtain ⟨rfl, rfl, ex, ed⟩ := e
        subst e2
        rcases h with ⟨hr, hd, -⟩ | ⟨hx, hr, hd, -⟩
        · change r = ρ (D x) at hr
          change d = 0 at hd
          subst hd
          subst hr
          cases hy : red (D x)
          · simp only [ρ, hy, Bool.false_eq_true, ite_false] at ex ed
            change D x = F x' at ex
            change 0 = -d1' at ed
            refine e1 ?_ (neg_eq_zero.1 ed.symm)
            rw [ex, hred] at hy
            simpa using hy
          · simp only [ρ, hy, ite_true] at ex ed
            change D x = x' at ex
            change 0 = d1' at ed
            exact e1 (ex ▸ hy) ed.symm
        · change r = 2 at hr
          change d = κ x at hd
          subst hr
          change D x = D x' at ex
          change d = -d1' - d1' + κ x' at ed
          obtain rfl := D.injective ex
          rw [neg, hd] at ed
          exact e1 hx (by simpa using ed.symm)
      · simp only [Sum.elim_inr, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, ex, rfl⟩ := e
        obtain rfl := D.injective ex
        have : a = a' := by
          rcases h with ⟨hr, -, ha⟩ | ⟨-, hr, -, ha⟩ <;>
            rcases h' with ⟨hr', -, ha'⟩ | ⟨-, hr', -, ha'⟩
          · exact ha.trans ha'.symm
          · exact absurd (hr.symm.trans hr') (ρ2 _)
          · exact absurd (hr'.symm.trans hr) (ρ2 _)
          · exact ha.trans ha'.symm
        subst this
        rfl
    · rintro ⟨r, j, y, d⟩
      have finite : ∀ (x : X) (d1 : ZMod 3), (red x = true → d1 ≠ 0) →
          ![x, F x, D x] r = y → ![d1, -d1, -d1 - d1 + κ x] r = d →
          ∃ z, Sum.elim
            (fun t : R × Fin 3 => (t.2, t.1.1.1,
              ![t.1.1.2.1, F t.1.1.2.1, D t.1.1.2.1] t.2,
              ![t.1.1.2.2.1, t.1.1.2.2.2,
                t.1.1.2.2.2 - t.1.1.2.2.1 + κ t.1.1.2.1] t.2))
            (fun s : S => (s.1.1, s.1.2.1, D s.1.2.2.1, s.1.2.2.2.2)) z = (r, j, y, d) := by
        intro x d1 h1 hx hd
        refine ⟨Sum.inl (⟨(j, x, d1, -d1), rfl, h1⟩, r), ?_⟩
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext hx hd))
      have inf : ∀ (x : X) (a : ZMod 3), (r, j, x, a, d) ∈ S → D x = y →
          ∃ z, Sum.elim
            (fun t : R × Fin 3 => (t.2, t.1.1.1,
              ![t.1.1.2.1, F t.1.1.2.1, D t.1.1.2.1] t.2,
              ![t.1.1.2.2.1, t.1.1.2.2.2,
                t.1.1.2.2.2 - t.1.1.2.2.1 + κ t.1.1.2.1] t.2))
            (fun s : S => (s.1.1, s.1.2.1, D s.1.2.2.1, s.1.2.2.2.2)) z = (r, j, y, d) := by
        intro x a hs hx
        exact ⟨Sum.inr ⟨_, hs⟩, Prod.ext rfl (Prod.ext rfl (Prod.ext hx rfl))⟩
      fin_cases r
      · by_cases h : red y = true ∧ d = 0
        · obtain ⟨hy, rfl⟩ := h
          refine inf (D.symm y)
            (if red (D.symm y) then τ (D.symm y) + 1 else τ (D.symm y))
            (Or.inl ⟨?_, rfl, rfl⟩) (D.apply_symm_apply y)
          simp [ρ, hy]
        · exact finite y d (fun hy e => h ⟨hy, e⟩) rfl rfl
      · by_cases h : red y = false ∧ d = 0
        · obtain ⟨hy, rfl⟩ := h
          refine inf (D.symm y)
            (if red (D.symm y) then τ (D.symm y) + 1 else τ (D.symm y))
            (Or.inl ⟨?_, rfl, rfl⟩) (D.apply_symm_apply y)
          simp [ρ, hy]
        · refine finite (F.symm y) (-d) (fun hx e => h ⟨?_, by simpa using e⟩)
            (F.apply_symm_apply y) (neg_neg d)
          have := hred (F.symm y)
          rw [F.apply_symm_apply, hx] at this
          exact this
      · by_cases h : red (D.symm y) = true ∧ d = κ (D.symm y)
        · obtain ⟨hx, rfl⟩ := h
          exact inf (D.symm y) (τ (D.symm y) + 2) (Or.inr ⟨hx, rfl, rfl, rfl⟩)
            (D.apply_symm_apply y)
        · refine finite (D.symm y) (d - κ (D.symm y)) (fun hx e => h ⟨hx, sub_eq_zero.1 e⟩)
            (D.apply_symm_apply y) ?_
          change -(d - κ (D.symm y)) - (d - κ (D.symm y)) + κ (D.symm y) = d
          rw [neg, sub_add_cancel]
  · -- the spokes at infinity
    have trits : ∀ (x : X) (a : ZMod 3) (r r' : Fin 3) (j j' : ZMod 7) (d d' : ZMod 3),
        (r, j, x, a, d) ∈ S → (r', j', x, a, d') ∈ S → r = r' ∧ d = d' := by
      intro x a r r' j j' d d' h h'
      rcases h with ⟨hr, hd, ha⟩ | ⟨hx, hr, hd, ha⟩ <;>
        rcases h' with ⟨hr', hd', ha'⟩ | ⟨hx', hr', hd', ha'⟩
      · exact ⟨hr.trans hr'.symm, hd.trans hd'.symm⟩
      · change a = _ at ha
        change a = _ at ha'
        rw [hx', ite_eq_left rfl] at ha
        exact absurd (ha.symm.trans ha') (n12 _)
      · change a = _ at ha
        change a = _ at ha'
        rw [hx, ite_eq_left rfl] at ha'
        exact absurd (ha'.symm.trans ha) (n12 _)
      · exact ⟨hr.trans hr'.symm, hd.trans hd'.symm⟩
    -- an incoming and an outgoing spoke have different shifts
    have mixed : ∀ (x x' : X) (a a' : ZMod 3) (r r' : Fin 3) (j j' : ZMod 7) (d d' : ZMod 3),
        (r, j, x, a, d) ∈ S → (r', j', x', a', d') ∈ S → F x = x' → a + c x = a' → False := by
      intro x x' a a' r r' j j' d d' h h' hx ha
      subst hx
      have ha1 : (red x = true → a = τ x + 1 ∨ a = τ x + 2) ∧ (red x = false → a = τ x) := by
        rcases h with ⟨-, -, e⟩ | ⟨hx, -, -, e⟩
        · change a = _ at e
          exact ⟨fun hx => Or.inl (by rw [e, ite_eq_left hx]), fun hx => by rw [e, hx]; rfl⟩
        · exact ⟨fun _ => Or.inr e, fun hf => by simp_all⟩
      have ha2 : (red (F x) = true → a' = τ (F x) + 1 ∨ a' = τ (F x) + 2) ∧
          (red (F x) = false → a' = τ (F x)) := by
        rcases h' with ⟨-, -, e⟩ | ⟨hx, -, -, e⟩
        · change a' = _ at e
          exact ⟨fun hx => Or.inl (by rw [e, ite_eq_left hx]), fun hx => by rw [e, hx]; rfl⟩
        · exact ⟨fun _ => Or.inr e, fun hf => by simp_all⟩
      have shift : ∀ k : ZMod 3, τ (F x) + k = τ x + k + c x := fun k => by rw [hτ]; ring
      cases hc : red x
      · have h1 := ha1.2 hc
        have h2 := ha2.1 (by rw [hred, hc]; rfl)
        rw [← ha, h1, hτ] at h2
        rcases h2 with h2 | h2
        · exact n1 _ h2.symm
        · exact n2 _ h2.symm
      · have h2 := ha2.2 (by rw [hred, hc]; rfl)
        rw [← ha, hτ] at h2
        have h3 := add_right_cancel h2
        rcases ha1.1 hc with h1 | h1
        · exact n1 _ (h1.symm.trans h3)
        · exact n2 _ (h1.symm.trans h3)
    constructor
    · rintro ⟨⟨⟨r, j, x, a, d⟩, h⟩, b⟩ ⟨⟨⟨r', j', x', a', d'⟩, h'⟩, b'⟩ e
      cases b <;> cases b' <;>
        simp only [Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq] at e <;>
        obtain ⟨ep, ex, ea⟩ := e
      · subst ex ea
        obtain ⟨rfl, rfl⟩ := trits x a r r' j j' d d' h h'
        obtain rfl := (bijective_ends r).1.1 ep
        rfl
      · exact (mixed x' x a' a r' r j' j d' d h' h ex.symm ea.symm).elim
      · exact (mixed x x' a a' r r' j j' d d' h h' ex ea).elim
      · obtain rfl := F.injective ex
        obtain rfl := add_right_cancel ea
        obtain ⟨rfl, rfl⟩ := trits x a r r' j j' d d' h h'
        obtain rfl := (bijective_ends r).2.1 ep
        rfl
    · rintro ⟨p, y, a⟩
      have out : ∀ (r : Fin 3) (x : X) (a d : ZMod 3), (∀ j, (r, j, x, a, d) ∈ S) →
          ∃ t : S × Bool, (if t.2 then (head t.1.1.1 t.1.1.2.1, F t.1.1.2.2.1,
              t.1.1.2.2.2.1 + c t.1.1.2.2.1)
            else (tail t.1.1.1 t.1.1.2.1, t.1.1.2.2.1, t.1.1.2.2.2.1)) = (p, x, a) := by
        intro r x a d hs
        obtain ⟨j, hj⟩ := (bijective_ends r).1.2 p
        exact ⟨(⟨_, hs j⟩, false), Prod.ext hj rfl⟩
      have inc : ∀ (r : Fin 3) (x : X) (a' d : ZMod 3), (∀ j, (r, j, x, a', d) ∈ S) →
          ∃ t : S × Bool, (if t.2 then (head t.1.1.1 t.1.1.2.1, F t.1.1.2.2.1,
              t.1.1.2.2.2.1 + c t.1.1.2.2.1)
            else (tail t.1.1.1 t.1.1.2.1, t.1.1.2.2.1, t.1.1.2.2.2.1)) = (p, F x, a' + c x) := by
        intro r x a' d hs
        obtain ⟨j, hj⟩ := (bijective_ends r).2.2 p
        exact ⟨(⟨_, hs j⟩, true), Prod.ext hj rfl⟩
      obtain ⟨x, rfl⟩ := F.surjective y
      have base : ∀ (z : X) (j : ZMod 7),
          (ρ (D z), j, z, (if red z then τ z + 1 else τ z), (0 : ZMod 3)) ∈ S :=
        fun z j => Or.inl ⟨rfl, rfl, rfl⟩
      have second : ∀ (z : X), red z = true → ∀ j : ZMod 7, ((2 : Fin 3), j, z, τ z + 2, κ z) ∈ S :=
        fun z hz j => Or.inr ⟨hz, rfl, rfl, rfl⟩
      cases hc : red x
      · -- `F x` is red: shifts `+1`, `+2` go out, the distinguished one comes in from `x`
        have hF : red (F x) = true := by rw [hred, hc]; rfl
        rcases three a (τ (F x)) with rfl | rfl | rfl
        · have e : τ x + c x = τ (F x) := (hτ x).symm
          rw [← e]
          exact inc _ x (τ x) 0 fun j => by simpa [hc] using base x j
        · exact out _ (F x) _ 0 fun j => by simpa [hF] using base (F x) j
        · exact out 2 (F x) _ _ (second (F x) hF)
      · -- `F x` is blue: the distinguished shift goes out, `+1`, `+2` come in from `x`
        have hF : red (F x) = false := by rw [hred, hc]; rfl
        have e : ∀ k : ZMod 3, τ (F x) + k = τ x + k + c x := fun k => by rw [hτ]; ring
        rcases three a (τ (F x)) with rfl | rfl | rfl
        · exact out _ (F x) _ 0 fun j => by simpa [hF] using base (F x) j
        · rw [e]
          exact inc _ x (τ x + 1) 0 fun j => by simpa [hc] using base x j
        · rw [e]
          exact inc 2 x (τ x + 2) _ (second x hc)

/-- **Eight points, red and blue.** The cells split into red cells `R` and blue cells `B`. There are full
lists of types red-red-red (`Fr`, `Dr`), blue-blue-blue (`Fb`, `Db`) and red-blue-red (input `x : R`,
spokes `x` and `G x`, base `E x`; `c x` is the trit transport between its spokes). Then there are
* red finite triangles with two difference copies (`d₁ ≠ 0`, `d₂ = -d₁`),
* blue finite triangles with three (`d₂ = -d₁`),
* triangles through `∞` from the mixed list, one for each role, translate and input cell, with apex shift
  equal to the role and base difference `d r x`,

such that the finite pairs receive every (role, translate, cell, difference) exactly once, and the pairs
`(∞, p)` receive every (point, cell, shift) exactly once.

This is the second alternative of `all:circle` at eight points. That red and blue are inverse-closed is
not used by this label model. At five points the split case is `SixState.five_points` applied to the cells
`R ⊕ B`. -/
theorem eight_points_split {R B : Type u} [Finite R] [Finite B] (Fr Dr : Equiv.Perm R)
    (Fb Db : Equiv.Perm B) (G : R ≃ B) (E : Equiv.Perm R) (κr : R → ZMod 3) (κb : B → ZMod 3)
    (c : R → ZMod 3) :
    ∃ d : Fin 3 → R → ZMod 3,
      Function.Bijective (Sum.elim
        (fun t : (ZMod 7 × R × {e : ZMod 3 // e ≠ 0}) × Fin 3 =>
          (t.2, t.1.1, (Sum.inl (![t.1.2.1, Fr t.1.2.1, Dr t.1.2.1] t.2) : R ⊕ B),
            ![t.1.2.2.1, -t.1.2.2.1, -t.1.2.2.1 - t.1.2.2.1 + κr t.1.2.1] t.2))
        (Sum.elim
          (fun t : (ZMod 7 × B × ZMod 3) × Fin 3 =>
            (t.2, t.1.1, Sum.inr (![t.1.2.1, Fb t.1.2.1, Db t.1.2.1] t.2),
              ![t.1.2.2, -t.1.2.2, -t.1.2.2 - t.1.2.2 + κb t.1.2.1] t.2))
          (fun s : Fin 3 × ZMod 7 × R => (s.1, s.2.1, Sum.inl (E s.2.2), d s.1 s.2.2)))) ∧
      Function.Bijective (fun t : (Fin 3 × ZMod 7 × R) × Bool =>
        if t.2 then (head t.1.1 t.1.2.1, (Sum.inr (G t.1.2.2) : R ⊕ B),
          ZMod.finEquiv 3 t.1.1 + c t.1.2.2)
        else (tail t.1.1 t.1.2.1, Sum.inl t.1.2.2, ZMod.finEquiv 3 t.1.1)) := by
  have := Fintype.ofFinite R
  have := Fintype.ofFinite B
  -- the difference that the red copies miss
  let m : Fin 3 → R → ZMod 3 := fun r y => ![0, 0, κr (Dr.symm y)] r
  refine ⟨fun r x => m r (E x), ?_, ?_⟩
  · rw [Nat.bijective_iff_surjective_and_card]
    have neg : ∀ k : ZMod 3, -k - k = k := by decide
    refine ⟨?_, ?_⟩
    · rintro ⟨r, j, y | y, t⟩
      · have inf : t = m r y → ∃ z, Sum.elim
            (fun t : (ZMod 7 × R × {e : ZMod 3 // e ≠ 0}) × Fin 3 =>
              (t.2, t.1.1, (Sum.inl (![t.1.2.1, Fr t.1.2.1, Dr t.1.2.1] t.2) : R ⊕ B),
                ![t.1.2.2.1, -t.1.2.2.1, -t.1.2.2.1 - t.1.2.2.1 + κr t.1.2.1] t.2))
            (Sum.elim
              (fun t : (ZMod 7 × B × ZMod 3) × Fin 3 =>
                (t.2, t.1.1, Sum.inr (![t.1.2.1, Fb t.1.2.1, Db t.1.2.1] t.2),
                  ![t.1.2.2, -t.1.2.2, -t.1.2.2 - t.1.2.2 + κb t.1.2.1] t.2))
              (fun s : Fin 3 × ZMod 7 × R => (s.1, s.2.1, Sum.inl (E s.2.2), m s.1 (E s.2.2)))) z =
              (r, j, Sum.inl y, t) := by
          rintro rfl
          refine ⟨Sum.inr (Sum.inr (r, j, E.symm y)), ?_⟩
          simp only [Sum.elim_inr, E.apply_symm_apply]
        fin_cases r
        · by_cases h : t = 0
          · exact inf h
          · exact ⟨Sum.inl ((j, y, ⟨t, h⟩), 0), rfl⟩
        · by_cases h : t = 0
          · exact inf h
          · refine ⟨Sum.inl ((j, Fr.symm y, ⟨-t, neg_ne_zero.2 h⟩), 1), ?_⟩
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext
              (congrArg Sum.inl (Fr.apply_symm_apply y)) (neg_neg t)))
        · by_cases h : t = κr (Dr.symm y)
          · exact inf h
          · refine ⟨Sum.inl ((j, Dr.symm y, ⟨t - κr (Dr.symm y), sub_ne_zero.2 h⟩), 2), ?_⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext
              (congrArg Sum.inl (Dr.apply_symm_apply y)) ?_))
            change -(t - κr (Dr.symm y)) - (t - κr (Dr.symm y)) + κr (Dr.symm y) = t
            rw [neg, sub_add_cancel]
      · fin_cases r
        · exact ⟨Sum.inr (Sum.inl ((j, y, t), 0)), rfl⟩
        · refine ⟨Sum.inr (Sum.inl ((j, Fb.symm y, -t), 1)), ?_⟩
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext
            (congrArg Sum.inr (Fb.apply_symm_apply y)) (neg_neg t)))
        · refine ⟨Sum.inr (Sum.inl ((j, Db.symm y, t - κb (Db.symm y)), 2)), ?_⟩
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext
            (congrArg Sum.inr (Db.apply_symm_apply y)) ?_))
          change -(t - κb (Db.symm y)) - (t - κb (Db.symm y)) + κb (Db.symm y) = t
          rw [neg, sub_add_cancel]
    · have two : Nat.card {e : ZMod 3 // e ≠ 0} = 2 := by
        rw [Nat.card_eq_fintype_card]
        rfl
      have hRB : Nat.card B = Nat.card R := Nat.card_congr G.symm
      simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_zmod, two, hRB]
      ring
  · rw [Nat.bijective_iff_surjective_and_card]
    have cast : ∀ t : ZMod 3, ZMod.finEquiv 3 ((ZMod.finEquiv 3).symm t) = t :=
      (ZMod.finEquiv 3).apply_symm_apply
    refine ⟨?_, ?_⟩
    · rintro ⟨p, y | y, t⟩
      · obtain ⟨j, hj⟩ := (bijective_ends ((ZMod.finEquiv 3).symm t)).1.2 p
        exact ⟨(((ZMod.finEquiv 3).symm t, j, y), false), Prod.ext hj (Prod.ext rfl (cast t))⟩
      · obtain ⟨j, hj⟩ := (bijective_ends ((ZMod.finEquiv 3).symm (t - c (G.symm y)))).2.2 p
        refine ⟨(((ZMod.finEquiv 3).symm (t - c (G.symm y)), j, G.symm y), true), Prod.ext hj
          (Prod.ext (congrArg Sum.inr (G.apply_symm_apply y)) ?_)⟩
        change ZMod.finEquiv 3 ((ZMod.finEquiv 3).symm (t - c (G.symm y))) + c (G.symm y) = t
        rw [cast, sub_add_cancel]
    · have two : Nat.card Bool = 2 := by simp
      have hRB : Nat.card B = Nat.card R := Nat.card_congr G.symm
      simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_zmod, two, hRB]
      ring

end Rotations

end HPA

end
