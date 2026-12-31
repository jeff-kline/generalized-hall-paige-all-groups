-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.FreeCells
public import Mathlib.Data.ZMod.Basic

/-! # From labels to group elements

A cyclic group `T = ZMod n` of `G` acts on both sides of an inverse-closed set `X` whose double cells
`T x T` are free. An element of `X` is then a cell `x` and two shifts `a`, `b`:
`el τ ref x a b = τ a * ref x * (τ b)⁻¹` (`Sector`). A row is a triple of group labels on three points. Its
`n` translates multiply the label at corner `i` on the left by `τ (s i + μ i * k)`, `k ∈ T`. On a side from
the corner `tl` (multiplier `m`) to the corner `hd` (multiplier `1`) the translates run once through the
class `a - m * b = const` of one cell. So a list of rows whose classes partition the labels of every pair
of points is a filling in the sense of `HPT.Fills` (`lift`).

`m = 1` is a difference of the two shifts, `m = 0` an apex shift. For `n = 6`, `m = 3` is an apex trit
together with a bit difference. -/

@[expose] public section

universe u

namespace HPA

open HPT

namespace Lift

variable {G : Type u} [Group G] {C : Type u} {n : ℕ}

/-- The element of the cell `x` with shifts `a`, `b`. -/
def el (τ : Multiplicative (ZMod n) →* G) (ref : C → G) (x : C) (a b : ZMod n) : G :=
  τ (.ofAdd a) * ref x * (τ (.ofAdd b))⁻¹

/-- `X` is an inverse-closed set split into free double cells of the cyclic group `τ`, with one reference
element `ref x` in each cell: every element of `X` is `el τ ref x a b` for exactly one `(x, a, b)`. -/
structure Sector (τ : Multiplicative (ZMod n) →* G) (ref : C → G) (X : Set G) : Prop where
  bij : Set.BijOn (fun t : C × ZMod n × ZMod n => el τ ref t.1 t.2.1 t.2.2) Set.univ X
  inv : ∀ x ∈ X, x⁻¹ ∈ X

theorem translate (τ : Multiplicative (ZMod n) →* G) (ref : C → G) (x : C) (a b s t : ZMod n) :
    τ (.ofAdd s) * el τ ref x a b * (τ (.ofAdd t))⁻¹ = el τ ref x (a + s) (b + t) := by
  simp only [el, add_comm a s, add_comm b t, ofAdd_add, map_mul, mul_inv_rev, mul_assoc]

/-- **From labels to fillings.** `E` indexes the unordered pairs of points, oriented from `lo` to `hi`.
Row `r` has the points `v r i` with group labels `base r i`; its side `s` goes from the corner `tl r s` to
the corner `hd r s`, lies on the pair `e r s`, and has quotient `el (cell r s) (A r s) (B r s)`. Its
translate `k` has the label `τ (sh r i + μ r i * k) * base r i` at corner `i`, with `μ = 1` at every head.
The label of a side is (pair, cell, class), the class being `A + sh tl - μ tl * (B + sh hd)`. If `M` gives
the multiplier of each label, the classes `a - M * b = c` partition the shift pairs, and every label occurs
on exactly one side, then `X` has a filling on the points. -/
theorem lift [NeZero n] (τ : Multiplicative (ZMod n) →* G) (ref : C → G) (X : Set G)
    (hX : Sector τ ref X) {P : Type} {E : Type*} {ι : Type u} [Finite ι] (lo hi : E → P)
    (pairs : ∀ p q : P, p ≠ q → ∃ e, (lo e = p ∧ hi e = q) ∨ (lo e = q ∧ hi e = p))
    (pairs_inj : ∀ e e', (lo e = lo e' ∧ hi e = hi e') ∨ (lo e = hi e' ∧ hi e = lo e') → e = e')
    (v : ι → Fin 3 → P) (hv : ∀ r, Function.Injective (v r)) (base : ι → Fin 3 → G)
    (tl hd : ι → Fin 3 → Fin 3)
    (sides : ∀ r i j, i ≠ j → ∃ s, (tl r s = i ∧ hd r s = j) ∨ (tl r s = j ∧ hd r s = i))
    (e : ι → Fin 3 → E) (elo : ∀ r s, lo (e r s) = v r (tl r s))
    (ehi : ∀ r s, hi (e r s) = v r (hd r s)) (cell : ι → Fin 3 → C) (A B : ι → Fin 3 → ZMod n)
    (quot : ∀ r s, base r (tl r s) * (base r (hd r s))⁻¹ = el τ ref (cell r s) (A r s) (B r s))
    (sh μ : ι → Fin 3 → ZMod n) (μhd : ∀ r s, μ r (hd r s) = 1) (M : E → C → ZMod n → ZMod n)
    (part : ∀ p x (a b : ZMod n), ∃! c, a - M p x c * b = c)
    (type : ∀ r s, M (e r s) (cell r s)
      (A r s + sh r (tl r s) - μ r (tl r s) * (B r s + sh r (hd r s))) = μ r (tl r s))
    (once : Function.Bijective fun t : ι × Fin 3 => (e t.1 t.2, cell t.1 t.2,
      A t.1 t.2 + sh t.1 (tl t.1 t.2) - μ t.1 (tl t.1 t.2) * (B t.1 t.2 + sh t.1 (hd t.1 t.2)))) :
    Fills P X := by
  classical
  have vne : ∀ r s, v r (tl r s) ≠ v r (hd r s) := by
    intro r s h
    have key : ∀ t h' : Fin 3 → Fin 3, (∀ i j, i ≠ j → ∃ s, (t s = i ∧ h' s = j) ∨
        (t s = j ∧ h' s = i)) → ∀ s, t s ≠ h' s := by decide
    exact key _ _ (sides r) s (hv r h)
  have lab : ∀ (t : ι × Fin 3) (k : ZMod n),
      (τ (.ofAdd (sh t.1 (tl t.1 t.2) + μ t.1 (tl t.1 t.2) * k)) * base t.1 (tl t.1 t.2)) *
        (τ (.ofAdd (sh t.1 (hd t.1 t.2) + μ t.1 (hd t.1 t.2) * k)) * base t.1 (hd t.1 t.2))⁻¹ =
      el τ ref (cell t.1 t.2) (A t.1 t.2 + (sh t.1 (tl t.1 t.2) + μ t.1 (tl t.1 t.2) * k))
        (B t.1 t.2 + (sh t.1 (hd t.1 t.2) + k)) := by
    intro t k
    rw [← translate, ← quot, μhd, one_mul, mul_inv_rev]
    simp only [mul_assoc]
  -- the labels at the points of a row
  let g : ι × ZMod n → P → G := fun rk p =>
    if h : ∃ i, v rk.1 i = p then
      τ (.ofAdd (sh rk.1 h.choose + μ rk.1 h.choose * rk.2)) * base rk.1 h.choose
    else 1
  have gv : ∀ r k i, g (r, k) (v r i) = τ (.ofAdd (sh r i + μ r i * k)) * base r i := by
    intro r k i
    have h : ∃ j, v r j = v r i := ⟨i, rfl⟩
    simp only [g, dite_eq_left h]
    rw [hv r h.choose_spec]
  let S : ι × ZMod n → Finset P := fun rk => Finset.univ.image (v rk.1)
  have memS : ∀ rk p, p ∈ S rk ↔ ∃ i, v rk.1 i = p := by simp [S]
  -- two points of a row are the ends of one of its sides
  have side : ∀ r p q, p ≠ q → (∃ i, v r i = p) → (∃ j, v r j = q) →
      ∃ s, (v r (tl r s) = p ∧ v r (hd r s) = q) ∨ (v r (tl r s) = q ∧ v r (hd r s) = p) := by
    rintro r p q hpq ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨s, h | h⟩ := sides r i j fun h => hpq (h ▸ rfl)
    · exact ⟨s, Or.inl ⟨by rw [h.1], by rw [h.2]⟩⟩
    · exact ⟨s, Or.inr ⟨by rw [h.1], by rw [h.2]⟩⟩
  have mem : ∀ x a b, el τ ref x a b ∈ X := fun x a b =>
    hX.bij.mapsTo (Set.mem_univ (x, a, b))
  have inj : ∀ x a b x' a' b', el τ ref x a b = el τ ref x' a' b' → x = x' ∧ a = a' ∧ b = b' := by
    intro x a b x' a' b' h
    have := hX.bij.injOn (Set.mem_univ (x, a, b)) (Set.mem_univ (x', a', b')) h
    simpa using this
  have oriented : ∀ (ed : E), ∀ z ∈ X, ∃ rk : ι × ZMod n, lo ed ≠ hi ed ∧ lo ed ∈ S rk ∧
      hi ed ∈ S rk ∧ g rk (lo ed) * (g rk (hi ed))⁻¹ = z ∧ ∀ rk', lo ed ∈ S rk' → hi ed ∈ S rk' →
        g rk' (lo ed) * (g rk' (hi ed))⁻¹ = z → rk' = rk := by
    intro ed z hz
    obtain ⟨⟨x, a, b⟩, -, rfl⟩ := hX.bij.surjOn hz
    obtain ⟨c, hc, cu⟩ := part ed x a b
    obtain ⟨t, ht⟩ := once.2 (ed, x, c)
    simp only [Prod.mk.injEq] at ht
    obtain ⟨te, tc, tcl⟩ := ht
    have hm : μ t.1 (tl t.1 t.2) = M ed x c := by
      rw [← type t.1 t.2, te, tc, tcl]
    let k := b - (B t.1 t.2 + sh t.1 (hd t.1 t.2))
    have pl : lo ed = v t.1 (tl t.1 t.2) := by rw [← te, elo]
    have ph : hi ed = v t.1 (hd t.1 t.2) := by rw [← te, ehi]
    have hne : lo ed ≠ hi ed := by
      rw [pl, ph]
      exact vne _ _
    have val : g (t.1, k) (lo ed) * (g (t.1, k) (hi ed))⁻¹ = el τ ref x a b := by
      rw [pl, ph, gv, gv, lab t k, tc]
      congr 1
      · rw [hm] at tcl ⊢
        simp only [k]
        linear_combination tcl - hc
      · simp only [k]
        abel
    refine ⟨(t.1, k), hne, (memS _ _).2 ⟨_, pl.symm⟩, (memS _ _).2 ⟨_, ph.symm⟩, val, ?_⟩
    rintro ⟨r, k'⟩ h1 h2 h3
    obtain ⟨s, hs⟩ := side r _ _ hne ((memS _ _).1 h1) ((memS _ _).1 h2)
    have es : e r s = ed := by
      refine pairs_inj _ _ ?_
      rw [elo, ehi]
      exact hs
    have sl : v r (tl r s) = lo ed := by rw [← es, elo]
    have sh' : v r (hd r s) = hi ed := by rw [← es, ehi]
    rw [← sl, ← sh', gv, gv, lab (r, s) k'] at h3
    obtain ⟨hx, ha, hb⟩ := inj _ _ _ _ _ _ h3
    dsimp only at hx ha hb
    have cl : A r s + sh r (tl r s) - μ r (tl r s) * (B r s + sh r (hd r s)) =
        a - μ r (tl r s) * b := by
      rw [← ha, ← hb]
      ring
    have hcl : A r s + sh r (tl r s) - μ r (tl r s) * (B r s + sh r (hd r s)) = c := by
      refine cu _ ?_
      have ty := type r s
      rw [es, hx] at ty
      change a - M ed x _ * b = _
      rw [ty, cl]
    have : (r, s) = t := by
      refine once.1 ?_
      change (e r s, cell r s, _) = (e t.1 t.2, cell t.1 t.2, _)
      rw [es, hx, hcl, te, tc, tcl]
    subst this
    refine Prod.ext rfl ?_
    change k' = b - _
    rw [← hb]
    abel
  refine ⟨ι × ZMod n, inferInstance, S, g, fun rk => ?_, fun p q hpq rk hp hq => ?_,
    fun p q hpq z hz => ?_⟩
  · simp only [S]
    rw [Finset.card_image_of_injective _ (hv _), Finset.card_univ, Fintype.card_fin]
  · obtain ⟨r, k⟩ := rk
    obtain ⟨s, h | h⟩ := side r p q hpq ((memS _ _).1 hp) ((memS _ _).1 hq)
    · rw [← h.1, ← h.2, gv, gv, lab (r, s) k]
      exact mem _ _ _
    · have : g (r, k) p * (g (r, k) q)⁻¹ = (g (r, k) q * (g (r, k) p)⁻¹)⁻¹ := by group
      rw [this, ← h.1, ← h.2, gv, gv, lab (r, s) k]
      exact hX.inv _ (mem _ _ _)
  · rw [Nat.card_eq_one_iff_exists]
    obtain ⟨ed, h | h⟩ := pairs p q hpq
    · obtain ⟨rk, -, a, b, c, u⟩ := oriented ed z hz
      rw [h.1] at a c u
      rw [h.2] at b c u
      exact ⟨⟨rk, a, b, c⟩, fun y => Subtype.ext (u y.1 y.2.1 y.2.2.1 y.2.2.2)⟩
    · obtain ⟨rk, -, a, b, c, u⟩ := oriented ed z⁻¹ (hX.inv z hz)
      rw [h.1] at a c u
      rw [h.2] at b c u
      have flip : ∀ rk : ι × ZMod n, g rk p * (g rk q)⁻¹ = z ↔ g rk q * (g rk p)⁻¹ = z⁻¹ := by
        intro rk
        rw [← inv_inj, mul_inv_rev, inv_inv]
      exact ⟨⟨rk, b, a, (flip _).2 c⟩,
        fun y => Subtype.ext (u y.1 y.2.2.1 y.2.1 ((flip _).1 y.2.2.2))⟩

end Lift

end HPA
