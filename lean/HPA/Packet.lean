-- SPDX-License-Identifier: GPL-3.0-only
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Sym.Sym2

/-! # The counting part of `all:packet`

`l` is the number of positions, `D = 18 ^ l - 17 ^ l + 1` the number of assignments placed on the
designated triangles, and `C = 17 ^ l - 1` the number of copies left on a pair that is not a base (at
eight points with `l = 1` six further copies are reserved, so `C = 10`). This file proves only the
arithmetic: the multiplicities of the lemma are natural numbers, every designated pair is a spoke exactly
once and a base at most once, and every pair receives `18 ^ l` in total. It does not construct any list,
matching or translation. The allocation of parts to rows is in `HPA/PacketFill.lean`. -/

@[expose] public section

namespace HPA

namespace Packet

/-- The number of assignments on the designated spokes. -/
def D (l : ℕ) : ℕ := 18 ^ l - 17 ^ l + 1

/-- `c = C / 2` at five points. -/
def c5 (l : ℕ) : ℕ := (17 ^ l - 1) / 2

/-- `c = C / 2` at eight points. -/
def c8 (l : ℕ) : ℕ := (17 ^ l - 1 - if l = 1 then 6 else 0) / 2

/-- `t = D / 2`. -/
def t (l : ℕ) : ℕ := D l / 2

/-- Copies of each triangle of five points with two cycle edges. -/
def m1 (l : ℕ) : ℕ := (c5 l - 2 * t l) / 3

/-- Copies of each other triangle of five points. -/
def m2 (l : ℕ) : ℕ := (c5 l + t l) / 3

/-- `h = (c - t) / 2` at eight points. -/
def h (l : ℕ) : ℕ := (c8 l - t l) / 2

/-- `z = (c - h) / 3` at eight points. -/
def z (l : ℕ) : ℕ := (c8 l - h l) / 3

/-- All the divisions above are exact and no subtraction is truncated. -/
theorem exact_divisions : ∀ l ∈ Finset.Icc 1 5,
    2 * t l = D l ∧ 2 * c5 l = 17 ^ l - 1 ∧ 2 * c8 l + (if l = 1 then 6 else 0) = 17 ^ l - 1 ∧
      3 * m1 l + 2 * t l = c5 l ∧ 3 * m2 l = c5 l + t l ∧ 2 * h l + t l = c8 l ∧
      3 * z l + h l = c8 l ∧ z l ≤ h l := by decide

/-- The table of the lemma: the two counts at five points and `h`, `z` at eight. -/
theorem table : (List.range' 1 5).map (fun l => (m1 l, m2 l, h l, z l)) =
    [(2, 3, 2, 1), (36, 54, 63, 27), (512, 972, 998, 486), (6768, 17496, 15516, 8748),
      (80072, 314928, 237536, 157464)] := by decide

/-! ## Five points -/

/-- The number of designated spokes on the pair `{p, q}`: apex `a`, leaves `a + 1` and `a + 2`. -/
def spoke5 (p q : ZMod 5) : ℕ :=
  (Finset.univ.filter fun s : ZMod 5 × Fin 2 =>
    s(s.1, s.1 + ![1, 2] s.2) = s(p, q)).card

/-- The number of designated bases on `{p, q}`. -/
def base5 (p q : ZMod 5) : ℕ :=
  (Finset.univ.filter fun a : ZMod 5 => s(a + 1, a + 2) = s(p, q)).card

/-- The number of translates of the triangle `{0, x, y}` containing `p` and `q`. -/
def hits5 (x y p q : ZMod 5) : ℕ :=
  (Finset.univ.filter fun a : ZMod 5 => p ∈ ({a, a + x, a + y} : Finset (ZMod 5)) ∧
    q ∈ ({a, a + x, a + y} : Finset (ZMod 5))).card

theorem spokes_bases_five : ∀ p q : ZMod 5, p ≠ q → spoke5 p q = 1 ∧ base5 p q ≤ 1 := by decide

/-- **Five points.** Every pair receives `18 ^ l`: twice the triangle multiplicities (each triangle
carries a list of multiplicity two), `D` on its designated spoke and `D` if it is a designated base.
The triangles with two cycle edges are the translates of `{0, 1, 2}`, the others those of `{0, 1, 3}`. -/
theorem total_five : ∀ l ∈ Finset.Icc 1 5, ∀ p q : ZMod 5, p ≠ q →
    2 * (m1 l * hits5 1 2 p q + m2 l * hits5 1 3 p q) + D l * spoke5 p q + D l * base5 p q =
      18 ^ l := by
  have counts : ∀ p q : ZMod 5, p ≠ q →
      (hits5 1 2 p q = 2 ∧ hits5 1 3 p q = 1 ∧ spoke5 p q = 1 ∧ base5 p q = 1) ∨
      (hits5 1 2 p q = 1 ∧ hits5 1 3 p q = 2 ∧ spoke5 p q = 1 ∧ base5 p q = 0) := by decide
  have arith : ∀ l ∈ Finset.Icc 1 5,
      2 * (m1 l * 2 + m2 l * 1) + D l * 1 + D l * 1 = 18 ^ l ∧
      2 * (m1 l * 1 + m2 l * 2) + D l * 1 + D l * 0 = 18 ^ l := by decide
  intro l hl p q hpq
  rcases counts p q hpq with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> rw [a, b, c, d]
  exacts [(arith l hl).1, (arith l hl).2]

/-! ## Eight points: `ZMod 7` and `none` at infinity -/

/-- The designated spokes of apex `a`: to `a + 1`, `a + 2` (first triangle), to `a + 3` and infinity
(second triangle). -/
def leaf (a : ZMod 7) : Fin 4 → Option (ZMod 7) := ![some (a + 1), some (a + 2), some (a + 3), none]

def spoke8 (p q : Option (ZMod 7)) : ℕ :=
  (Finset.univ.filter fun s : ZMod 7 × Fin 4 => s(some s.1, leaf s.1 s.2) = s(p, q)).card

/-- The designated bases: `{a + 1, a + 2}` and `{a + 3, ∞}`. -/
def base8 (p q : Option (ZMod 7)) : ℕ :=
  (Finset.univ.filter fun a : ZMod 7 => s(some (a + 1), some (a + 2)) = s(p, q)).card +
    (Finset.univ.filter fun a : ZMod 7 => s(some (a + 3), none) = s(p, q)).card

/-- The number of translates of a triangle containing `p` and `q`. -/
def hits8 (T : ZMod 7 → Finset (Option (ZMod 7))) (p q : Option (ZMod 7)) : ℕ :=
  (Finset.univ.filter fun a => p ∈ T a ∧ q ∈ T a).card

/-- `(∞, 0, 1)`. -/
def T1 (a : ZMod 7) : Finset (Option (ZMod 7)) := {none, some a, some (a + 1)}

/-- `(0, 2, 4)`. -/
def T2 (a : ZMod 7) : Finset (Option (ZMod 7)) := {some a, some (a + 2), some (a + 4)}

/-- `(0, 3, 6)`. -/
def T3 (a : ZMod 7) : Finset (Option (ZMod 7)) := {some a, some (a + 3), some (a + 6)}

/-- `(0, 1, 3)`. -/
def T4 (a : ZMod 7) : Finset (Option (ZMod 7)) := {some a, some (a + 1), some (a + 3)}

theorem spokes_bases_eight : ∀ p q : Option (ZMod 7), p ≠ q → spoke8 p q = 1 ∧ base8 p q ≤ 1 := by
  decide

/-- **Eight points.** Every pair receives `18 ^ l`: twice the multiplicities `h, 2 z, z, h - z` of the four
developed triangles, `D` on its designated spoke, `D` if it is a designated base, and the reserved six at
`l = 1`. -/
theorem total_eight : ∀ l ∈ Finset.Icc 1 5, ∀ p q : Option (ZMod 7), p ≠ q →
    2 * (h l * hits8 T1 p q + 2 * z l * hits8 T2 p q + z l * hits8 T3 p q +
        (h l - z l) * hits8 T4 p q) + D l * spoke8 p q + D l * base8 p q +
      (if l = 1 then 6 else 0) = 18 ^ l := by
  -- the incidence numbers of a pair: at infinity, distance one, two, three
  have counts : ∀ p q : Option (ZMod 7), p ≠ q → spoke8 p q = 1 ∧
      ((hits8 T1 p q = 2 ∧ hits8 T2 p q = 0 ∧ hits8 T3 p q = 0 ∧ hits8 T4 p q = 0 ∧ base8 p q = 1) ∨
      (hits8 T1 p q = 1 ∧ hits8 T2 p q = 0 ∧ hits8 T3 p q = 1 ∧ hits8 T4 p q = 1 ∧ base8 p q = 1) ∨
      (hits8 T1 p q = 0 ∧ hits8 T2 p q = 2 ∧ hits8 T3 p q = 0 ∧ hits8 T4 p q = 1 ∧ base8 p q = 0) ∨
      (hits8 T1 p q = 0 ∧ hits8 T2 p q = 1 ∧ hits8 T3 p q = 2 ∧ hits8 T4 p q = 1 ∧
        base8 p q = 0)) := by
    decide
  have arith : ∀ l ∈ Finset.Icc 1 5,
      let total := fun (a b c d e : ℕ) =>
        2 * (h l * a + 2 * z l * b + z l * c + (h l - z l) * d) + D l * 1 + D l * e +
          (if l = 1 then 6 else 0)
      total 2 0 0 0 1 = 18 ^ l ∧ total 1 0 1 1 1 = 18 ^ l ∧ total 0 2 0 1 0 = 18 ^ l ∧
        total 0 1 2 1 0 = 18 ^ l := by decide
  intro l hl p q hpq
  obtain ⟨hs, hc⟩ := counts p q hpq
  obtain ⟨e1, e2, e3, e4⟩ := arith l hl
  rw [hs]
  rcases hc with ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ <;>
    rw [a, b, c, d, e]
  exacts [e1, e2, e3, e4]

end Packet

end HPA

end
