-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Packet
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # The allocation of parts in `all:packet`

There are `l` positions with `18` parts each; the part `17` is the exceptional one. A side of a row
carries an assignment `Fin l → Fin 18`. A row is admissible if in every position either all three sides
are ordinary, or the two spokes at corner `0` are exceptional and the base is ordinary: these are the
two kinds of triples for which `all:packet` supposes lists. Here rows on five and on eight points are
constructed so that every pair of points receives every assignment exactly once.

Not formalized here: the lists on `R` and the central lift for one row, and `all:arrows`; so no group
labels appear. -/

@[expose] public section

namespace HPA

namespace Packet

/-- The assignments of parts. -/
abbrev Assign (l : ℕ) := Fin l → Fin 18

/-- The three sides of a row: `0` and `1` are the spokes at corner `0`, `2` is the base. -/
def tl : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The other ends. -/
def hd : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The pair of points on a side. -/
def side {P : Type} (v : Fin 3 → P) (s : Fin 3) : Sym2 P := s(v (tl s), v (hd s))

/-- In each position: three ordinary parts, or two exceptional spokes and an ordinary base. -/
def Admissible {l : ℕ} (lab : Fin 3 → Assign l) : Prop :=
  ∀ j, (∀ s, lab s j ≠ 17) ∨ (lab 0 j = 17 ∧ lab 1 j = 17 ∧ lab 2 j ≠ 17)

/-- A filling of the points `P` by assignments. -/
def PartFilling (P : Type) (l : ℕ) : Prop :=
  ∃ (ρ : Type) (_ : Finite ρ) (v : ρ → Fin 3 → P) (lab : ρ → Fin 3 → Assign l),
    (∀ r, Function.Injective (v r)) ∧ (∀ r, Admissible (lab r)) ∧
    ∀ d : Sym2 P, ¬ d.IsDiag → ∀ a : Assign l,
      ∃! t : ρ × Fin 3, side (v t.1) t.2 = d ∧ lab t.1 t.2 = a

/-- The allocation: designated triangles `Δ` (every pair a spoke exactly once, a base at most once) and
other triangles `U`, which meet the pair `d` `17 ^ l - 1` times, less `D` if `d` is a base. -/
theorem allocate {P : Type} {Δ U : Type} [Finite Δ] [Finite U] (l : ℕ) (hDC : D l ≤ 17 ^ l - 1)
    (δ : Δ → Fin 3 → P) (υ : U → Fin 3 → P) (hδ : ∀ x, Function.Injective (δ x))
    (hυ : ∀ x, Function.Injective (υ x))
    (spoke : ∀ d : Sym2 P, ¬ d.IsDiag → ∃! t : Δ × Fin 3, t.2 ≠ 2 ∧ side (δ t.1) t.2 = d)
    (base : ∀ x y, side (δ x) 2 = side (δ y) 2 → x = y)
    (count : ∀ d : Sym2 P, ¬ d.IsDiag → ∀ [Decidable (∃ x, side (δ x) 2 = d)],
      Nat.card {t : U × Fin 3 // side (υ t.1) t.2 = d} +
        (if ∃ x, side (δ x) 2 = d then D l else 0) = 17 ^ l - 1) :
    PartFilling P l := by
  classical
  let one : Assign l := fun _ => 0
  let E : Assign l → Prop := fun a => (∃ j, a j = 17) ∨ a = one
  have ordE : ∀ a, ¬ E a → ∀ j, a j ≠ 17 := fun a h j hj => h (Or.inl ⟨j, hj⟩)
  have cOrd : Nat.card {a : Assign l // ∀ j, a j ≠ 17} = 17 ^ l := by
    rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun _ (x : Fin 18) => x ≠ 17)),
      Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show Nat.card {x : Fin 18 // x ≠ 17} = 17 by
        rw [Nat.card_eq_fintype_card]; decide]
  have cnE : Nat.card {a : Assign l // ¬ E a} = 17 ^ l - 1 := by
    have h1 : one ∈ {a : Assign l | ∀ j, a j ≠ 17} := fun j => by simp [one]
    have e : {a : Assign l | ¬ E a} = {a : Assign l | ∀ j, a j ≠ 17} \ {one} := by
      ext a
      simp only [E, not_or, not_exists, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    change Nat.card ({a : Assign l | ¬ E a} : Set _) = _
    rw [Nat.card_coe_set_eq, e, Set.ncard_sdiff_singleton_of_mem h1, ← Nat.card_coe_set_eq]
    exact congrArg (· - 1) cOrd
  have cE : Nat.card {a : Assign l // E a} = D l := by
    have h := Nat.card_congr (Equiv.sumCompl E)
    rw [Nat.card_sum, cnE, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 18),
      Nat.card_eq_fintype_card (α := Fin l), Fintype.card_fin, Fintype.card_fin] at h
    have a : 17 ^ l ≤ 18 ^ l := Nat.pow_le_pow_left (by omega) l
    have b : 0 < 17 ^ l := Nat.pow_pos (by omega)
    unfold D
    omega
  -- the bases of the designated rows
  obtain ⟨b⟩ : Nonempty ({a : Assign l // E a} ↪ {a : Assign l // ¬ E a}) := by
    have := Fintype.ofFinite {a : Assign l // E a}
    have := Fintype.ofFinite {a : Assign l // ¬ E a}
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, cE, cnE]
    exact hDC
  let Rem : Sym2 P → {a : Assign l // ¬ E a} → Prop := fun d a =>
    ∀ x e, side (δ x) 2 = d → b e ≠ a
  have rem : ∀ d : Sym2 P, ¬ d.IsDiag →
      Nonempty ({t : U × Fin 3 // side (υ t.1) t.2 = d} ≃ {a // Rem d a}) := by
    intro d hd'
    have := Fintype.ofFinite {t : U × Fin 3 // side (υ t.1) t.2 = d}
    have := Fintype.ofFinite {a // Rem d a}
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have c := count d hd'
    have split := Nat.card_congr (Equiv.sumCompl (Rem d))
    rw [Nat.card_sum, cnE] at split
    have used : Nat.card {a // ¬ Rem d a} = if ∃ x, side (δ x) 2 = d then D l else 0 := by
      split_ifs with hx
      · obtain ⟨x, hx⟩ := hx
        have e : ∀ a, ¬ Rem d a ↔ a ∈ Set.range b := by
          intro a
          constructor
          · intro h
            by_contra hc
            exact h fun _ e _ he => hc ⟨e, he⟩
          · rintro ⟨e, rfl⟩ h
            exact h x e hx rfl
        rw [Nat.card_congr (Equiv.subtypeEquivRight e),
          ← Nat.card_congr (Equiv.ofInjective b b.injective), cE]
      · have : IsEmpty {a // ¬ Rem d a} :=
          ⟨fun a => a.2 fun x _ h => (hx ⟨x, h⟩).elim⟩
        exact Nat.card_of_isEmpty
    omega
  have diagU : ∀ x s, ¬ (side (υ x) s).IsDiag := by
    intro x s h
    have := hυ x (Sym2.mk_isDiag_iff.1 h)
    revert this
    fin_cases s <;> decide
  have diagΔ : ∀ x s, ¬ (side (δ x) s).IsDiag := by
    intro x s h
    have := hδ x (Sym2.mk_isDiag_iff.1 h)
    revert this
    fin_cases s <;> decide
  let g : ∀ d : Sym2 P, ¬ d.IsDiag →
      {t : U × Fin 3 // side (υ t.1) t.2 = d} ≃ {a // Rem d a} := fun d h =>
    Classical.choice (rem d h)
  let ul : U → Fin 3 → Assign l := fun x s => (g _ (diagU x s) ⟨(x, s), rfl⟩).1.1
  have ulE : ∀ x s, ¬ E (ul x s) := fun x s => (g _ (diagU x s) ⟨(x, s), rfl⟩).1.2
  have ulg : ∀ x s d (h : side (υ x) s = d) (hd' : ¬ d.IsDiag),
      ul x s = (g d hd' ⟨(x, s), h⟩).1.1 := by
    intro x s d h hd'
    subst h
    rfl
  let dl : Δ × {a : Assign l // E a} → Fin 3 → Assign l := fun x => ![x.2.1, x.2.1, (b x.2).1]
  let v : (Δ × {a : Assign l // E a}) ⊕ U → Fin 3 → P := Sum.elim (fun x => δ x.1) υ
  let lab : (Δ × {a : Assign l // E a}) ⊕ U → Fin 3 → Assign l := Sum.elim dl ul
  have two : ∀ s : Fin 3, s ≠ 2 → ∀ x, dl x s = x.2.1 := by
    intro s hs x
    fin_cases s
    · rfl
    · rfl
    · exact absurd rfl hs
  refine ⟨_, inferInstance, v, lab, ?_, ?_, fun d hd' a => ?_⟩
  · rintro (x | x)
    · exact hδ _
    · exact hυ _
  · rintro (x | x) j
    · by_cases h : x.2.1 j = 17
      · exact Or.inr ⟨h, h, ordE _ (b x.2).2 j⟩
      · refine Or.inl fun s => ?_
        fin_cases s
        exacts [h, h, ordE _ (b x.2).2 j]
    · exact Or.inl fun s => ordE _ (ulE x s) j
  · refine existsUnique_of_exists_of_unique ?_ ?_
    · by_cases ha : E a
      · obtain ⟨⟨x, s⟩, ⟨hs, h⟩, -⟩ := spoke d hd'
        exact ⟨(.inl (x, ⟨a, ha⟩), s), h, two s hs _⟩
      · by_cases hr : Rem d ⟨a, ha⟩
        · obtain ⟨⟨⟨x, s⟩, h⟩, e⟩ := (g d hd').surjective ⟨⟨a, ha⟩, hr⟩
          exact ⟨(.inr x, s), h, (ulg x s d h hd').trans (by rw [e])⟩
        · simp only [Rem, not_forall, not_not] at hr
          obtain ⟨x, e, h, he⟩ := hr
          exact ⟨(.inl (x, e), 2), h, congrArg Subtype.val he⟩
    · -- the three kinds of sides
      have key : ∀ t : ((Δ × {a : Assign l // E a}) ⊕ U) × Fin 3,
          side (v t.1) t.2 = d → lab t.1 t.2 = a →
          (∃ x s, s ≠ 2 ∧ side (δ x) s = d ∧ ∃ ha : E a, t = (.inl (x, ⟨a, ha⟩), s)) ∨
          (∃ x e, side (δ x) 2 = d ∧ (b e).1 = a ∧ ¬ E a ∧ t = (.inl (x, e), 2)) ∨
          (∃ (x : U) (s : Fin 3) (h : side (υ x) s = d) (ha : ¬ E a),
            (g d hd' ⟨(x, s), h⟩).1 = ⟨a, ha⟩ ∧ t = (.inr x, s)) := by
        rintro ⟨x | x, s⟩ h e
        · by_cases hs : s = 2
          · subst hs
            refine Or.inr (Or.inl ⟨x.1, x.2, h, e, ?_, rfl⟩)
            rw [← show (b x.2).1 = a from e]
            exact (b x.2).2
          · have ea : x.2.1 = a := (two s hs x).symm.trans e
            subst ea
            exact Or.inl ⟨x.1, s, hs, h, x.2.2, rfl⟩
        · have ha : ¬ E a := e ▸ ulE x s
          exact Or.inr (Or.inr ⟨x, s, h, ha, Subtype.ext ((ulg x s d h hd').symm.trans e), rfl⟩)
      rintro t t' ⟨h, e⟩ ⟨h', e'⟩
      rcases key t h e with ⟨x, s, hs, hx, ha, rfl⟩ | ⟨x, c, hx, hc, ha, rfl⟩ | ⟨x, s, hx, ha, hg, rfl⟩ <;>
        rcases key t' h' e' with ⟨x', s', hs', hx', ha', rfl⟩ | ⟨x', c', hx', hc', ha', rfl⟩ |
          ⟨x', s', hx', ha', hg', rfl⟩
      · have := (spoke d hd').unique (y₁ := (x, s)) (y₂ := (x', s')) ⟨hs, hx⟩ ⟨hs', hx'⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
        rfl
      · exact absurd ha ha'
      · exact absurd ha ha'
      · exact absurd ha' ha
      · obtain rfl := base x x' (hx.trans hx'.symm)
        obtain rfl := b.injective (Subtype.ext (hc.trans hc'.symm))
        rfl
      · have r := (g d hd' ⟨(x', s'), hx'⟩).2
        rw [hg'] at r
        exact absurd (Subtype.ext hc) (r x c hx)
      · exact absurd ha' ha
      · have r := (g d hd' ⟨(x, s), hx⟩).2
        rw [hg] at r
        exact absurd (Subtype.ext hc') (r x' c' hx')
      · have := (g d hd').injective (a₁ := ⟨(x, s), hx⟩) (a₂ := ⟨(x', s'), hx'⟩)
          (Subtype.ext (hg.trans hg'.symm))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val this)
        rfl

/-- Sides of `m` copies of a family on a pair. -/
theorem card_copies {P A : Type} [Finite A] (m : ℕ) (v : A → Fin 3 → P) (d : Sym2 P)
    [DecidablePred fun t : A × Fin 3 => side (v t.1) t.2 = d] [Fintype A] :
    Nat.card {t : (A × Fin m) × Fin 3 // side (v t.1.1) t.2 = d} =
      m * (Finset.univ.filter fun t : A × Fin 3 => side (v t.1) t.2 = d).card := by
  have e : {t : (A × Fin m) × Fin 3 // side (v t.1.1) t.2 = d} ≃
      Fin m × {t : A × Fin 3 // side (v t.1) t.2 = d} :=
    { toFun := fun t => (t.1.1.2, ⟨(t.1.1.1, t.1.2), t.2⟩)
      invFun := fun t => ⟨((t.2.1.1, t.1), t.2.1.2), t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The sides of a disjoint union of families. -/
theorem card_sum_sides {P A B : Type} [Finite A] [Finite B] (v : A → Fin 3 → P) (w : B → Fin 3 → P)
    (d : Sym2 P) :
    Nat.card {t : (A ⊕ B) × Fin 3 // side (Sum.elim v w t.1) t.2 = d} =
      Nat.card {t : A × Fin 3 // side (v t.1) t.2 = d} +
        Nat.card {t : B × Fin 3 // side (w t.1) t.2 = d} := by
  rw [← Nat.card_sum]
  exact Nat.card_congr
    { toFun := fun t => match t with
        | ⟨(.inl a, s), h⟩ => .inl ⟨(a, s), h⟩
        | ⟨(.inr b, s), h⟩ => .inr ⟨(b, s), h⟩
      invFun := Sum.elim (fun t => ⟨(.inl t.1.1, t.1.2), t.2⟩) (fun t => ⟨(.inr t.1.1, t.1.2), t.2⟩)
      left_inv := by rintro ⟨⟨a | b, s⟩, h⟩ <;> rfl
      right_inv := by rintro (⟨⟨a, s⟩, h⟩ | ⟨⟨b, s⟩, h⟩) <;> rfl }

theorem small : ∀ l ∈ Finset.Icc 1 5, D l ≤ 17 ^ l - 1 := by decide

/-- The developed triangle `(0, 1, 2)`. -/
def tri5a (a : ZMod 5) : Fin 3 → ZMod 5 := ![a, a + 1, a + 2]

/-- The developed triangle `(0, 1, 3)`. -/
def tri5b (a : ZMod 5) : Fin 3 → ZMod 5 := ![a, a + 1, a + 3]

/-- **Five points.** -/
theorem part_filling_five (l : ℕ) (hl : l ∈ Finset.Icc 1 5) : PartFilling (ZMod 5) l := by
  let δ := tri5a
  let υ1 := tri5a
  let υ2 := tri5b
  let υ : (ZMod 5 × Fin (2 * m1 l)) ⊕ (ZMod 5 × Fin (2 * m2 l)) → Fin 3 → ZMod 5 :=
    Sum.elim (fun x => υ1 x.1) (fun x => υ2 x.1)
  have inj : ∀ a : ZMod 5, Function.Injective (tri5a a) ∧ Function.Injective (tri5b a) := by
    decide
  have spoke : ∀ p q : ZMod 5, p ≠ q →
      ∃! t : ZMod 5 × Fin 3, t.2 ≠ 2 ∧ side (tri5a t.1) t.2 = s(p, q) := by
    unfold ExistsUnique
    decide
  have base : ∀ x y : ZMod 5, side (tri5a x) 2 = side (tri5a y) 2 → x = y := by
    decide
  have counts : ∀ p q : ZMod 5, p ≠ q →
      ((Finset.univ.filter fun t : ZMod 5 × Fin 3 => side (tri5a t.1) t.2 = s(p, q)).card = 2 ∧
        (Finset.univ.filter fun t : ZMod 5 × Fin 3 => side (tri5b t.1) t.2 = s(p, q)).card = 1 ∧
        ∃ x, side (tri5a x) 2 = s(p, q)) ∨
      ((Finset.univ.filter fun t : ZMod 5 × Fin 3 => side (tri5a t.1) t.2 = s(p, q)).card = 1 ∧
        (Finset.univ.filter fun t : ZMod 5 × Fin 3 => side (tri5b t.1) t.2 = s(p, q)).card = 2 ∧
        ¬ ∃ x, side (tri5a x) 2 = s(p, q)) := by
    decide
  have arith : ∀ l ∈ Finset.Icc 1 5,
      2 * m1 l * 2 + 2 * m2 l * 1 + D l = 17 ^ l - 1 ∧
        2 * m1 l * 1 + 2 * m2 l * 2 + 0 = 17 ^ l - 1 := by decide
  refine allocate l (small l hl) δ υ (fun a => (inj a).1) ?_ (fun d => ?_) base fun d => ?_
  · rintro (x | x)
    · exact (inj x.1).1
    · exact (inj x.1).2
  · induction d using Sym2.ind with
    | h p q => exact fun h => spoke p q fun e => h (Sym2.mk_isDiag_iff.2 e)
  · induction d using Sym2.ind with
    | h p q =>
      intro h _
      have hpq : p ≠ q := fun e => h (Sym2.mk_isDiag_iff.2 e)
      rw [show Nat.card {t : _ × Fin 3 // side (υ t.1) t.2 = s(p, q)} = _ from
        card_sum_sides _ _ _, card_copies, card_copies]
      rcases counts p q hpq with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · rw [a, b, ite_eq_left c]
        exact (arith l hl).1
      · rw [a, b, ite_eq_right c]
        exact (arith l hl).2

/-- The points at eight: `ZMod 7` and `none` at infinity. -/
abbrev P8 := Option (ZMod 7)

/-- The four developed triangles. -/
def tri8 : Fin 4 → ZMod 7 → Fin 3 → P8 :=
  ![fun a => ![none, some a, some (a + 1)], fun a => ![some a, some (a + 2), some (a + 4)],
    fun a => ![some a, some (a + 3), some (a + 6)], fun a => ![some a, some (a + 1), some (a + 3)]]

/-- All `3`-sets of the eight points, each pair six times. -/
def sixfold : List (Fin 3 → Fin 8) :=
  (List.finRange 8).flatMap fun a => (List.finRange 8).flatMap fun b =>
    (List.finRange 8).filterMap fun c => if a < b ∧ b < c then some ![a, b, c] else none

/-- The designated triangles at eight points, apex at corner `0`. -/
def des8 (x : ZMod 7 × Fin 2) : Fin 3 → P8 :=
  ![![some x.1, some (x.1 + 1), some (x.1 + 2)], ![some x.1, some (x.1 + 3), none]] x.2

/-- The reserved triples on the named points. -/
def extra8 (i : Fin sixfold.length) (j : Fin 3) : P8 := finSuccEquiv 7 (sixfold.get i j)

theorem des8_injective : ∀ x, Function.Injective (des8 x) := by
  unfold P8
  decide

theorem tri8_injective : ∀ i a, Function.Injective (tri8 i a) := by
  unfold P8
  decide

theorem extra8_injective : ∀ i, Function.Injective (extra8 i) := by
  have : ∀ i : Fin sixfold.length, Function.Injective (sixfold.get i) := by decide
  exact fun i => (finSuccEquiv 7).injective.comp (this i)

theorem des8_spoke : ∀ p q : P8, p ≠ q →
    ∃! t : (ZMod 7 × Fin 2) × Fin 3, t.2 ≠ 2 ∧ side (des8 t.1) t.2 = s(p, q) := by
  unfold ExistsUnique P8
  decide

theorem des8_base : ∀ x y, side (des8 x) 2 = side (des8 y) 2 → x = y := by
  unfold P8
  decide

theorem tri8_counts : ∀ p q : P8, p ≠ q →
    let n := fun i => (Finset.univ.filter fun t : ZMod 7 × Fin 3 =>
      side (tri8 i t.1) t.2 = s(p, q)).card
    (n 0 = 2 ∧ n 1 = 0 ∧ n 2 = 0 ∧ n 3 = 0 ∧ ∃ x, side (des8 x) 2 = s(p, q)) ∨
    (n 0 = 1 ∧ n 1 = 0 ∧ n 2 = 1 ∧ n 3 = 1 ∧ ∃ x, side (des8 x) 2 = s(p, q)) ∨
    (n 0 = 0 ∧ n 1 = 2 ∧ n 2 = 0 ∧ n 3 = 1 ∧ ¬ ∃ x, side (des8 x) 2 = s(p, q)) ∨
    (n 0 = 0 ∧ n 1 = 1 ∧ n 2 = 2 ∧ n 3 = 1 ∧ ¬ ∃ x, side (des8 x) 2 = s(p, q)) := by
  unfold P8
  decide

theorem extra8_six : ∀ p q : P8, p ≠ q → (Finset.univ.filter fun t : Fin sixfold.length × Fin 3 =>
    side (extra8 t.1) t.2 = s(p, q)).card = 6 := by
  unfold P8
  decide +kernel

/-- **Eight points.** -/
theorem part_filling_eight (l : ℕ) (hl : l ∈ Finset.Icc 1 5) : PartFilling P8 l := by
  let δ := des8
  let mult : Fin 4 → ℕ := ![2 * h l, 2 * (2 * z l), 2 * z l, 2 * (h l - z l)]
  -- the reserved six at `l = 1`
  let k := if l = 1 then 1 else 0
  let extra := extra8
  let U0 := (ZMod 7 × Fin (mult 0)) ⊕ (ZMod 7 × Fin (mult 1))
  let U1 := (ZMod 7 × Fin (mult 2)) ⊕ (ZMod 7 × Fin (mult 3))
  let υ : (U0 ⊕ U1) ⊕ (Fin sixfold.length × Fin k) → Fin 3 → P8 :=
    Sum.elim (Sum.elim (Sum.elim (fun x => tri8 0 x.1) (fun x => tri8 1 x.1))
      (Sum.elim (fun x => tri8 2 x.1) (fun x => tri8 3 x.1))) (fun x => extra x.1)
  have injδ := des8_injective
  have injt := tri8_injective
  have inje := extra8_injective
  have spoke := des8_spoke
  have base := des8_base
  have counts := tri8_counts
  have six := extra8_six
  have arith : ∀ l ∈ Finset.Icc 1 5,
      let total := fun a b c d : ℕ => 2 * h l * a + 2 * (2 * z l) * b + (2 * z l * c +
        2 * (h l - z l) * d) + (if l = 1 then 1 else 0) * 6
      total 2 0 0 0 + D l = 17 ^ l - 1 ∧ total 1 0 1 1 + D l = 17 ^ l - 1 ∧
        total 0 2 0 1 + 0 = 17 ^ l - 1 ∧ total 0 1 2 1 + 0 = 17 ^ l - 1 := by decide
  refine allocate l (small l hl) δ υ injδ ?_ (fun d => ?_) base fun d => ?_
  · rintro (((x | x) | (x | x)) | x)
    exacts [injt 0 x.1, injt 1 x.1, injt 2 x.1, injt 3 x.1, inje x.1]
  · induction d using Sym2.ind with
    | h p q => exact fun h => spoke p q fun e => h (Sym2.mk_isDiag_iff.2 e)
  · induction d using Sym2.ind with
    | h p q =>
      intro hd' _
      have hpq : p ≠ q := fun e => hd' (Sym2.mk_isDiag_iff.2 e)
      rw [show Nat.card {t : _ × Fin 3 // side (υ t.1) t.2 = s(p, q)} = _ from
        card_sum_sides _ _ _, card_sum_sides, card_sum_sides, card_sum_sides, card_copies,
        card_copies, card_copies, card_copies, card_copies, six p q hpq]
      obtain ⟨e1, e2, e3, e4⟩ := arith l hl
      have cn := counts p q hpq
      dsimp only at cn
      rcases cn with ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ |
        ⟨a, b, c, d, e⟩ <;> rw [a, b, c, d]
      · rw [ite_eq_left e]; exact e1
      · rw [ite_eq_left e]; exact e2
      · rw [ite_eq_right e]; exact e3
      · rw [ite_eq_right e]; exact e4

end Packet

end HPA
