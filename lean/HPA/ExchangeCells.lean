-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.AffineCells
public import HPA.Exchange
public import HPA.LiftStates

/-! # Exchanging two orbits (`all:exchange`), for group elements

`A = τ (ZMod 3)` is a subgroup of order three, normal in the finite group `H`.  `X = H x H` and
`Y = H y H` are inverse closed, `z = x y`.

* **The targets of `X`** (the left cosets of `H` in `X`) are `α (i, j) x H` and `α (i, j) z H`, `i < a`,
  `j < 3`: the matched pairs of the single ordered orbital, in groups of three.  The second axis of each
  target lies in `H`, commutes with `A` and is distinct from it (`Axis`).
* **The targets of `Y`** form `n` free `A`-orbits, with representatives `η o H`.
* **Matchings** (`Matching g σ`): perfect matchings `σ i` of `A \ H` such that the elements
  `b g (σ i b)⁻¹` run once through the `A`-cells of `H g H`.  `n` of them for `y` (from the complete
  mapping of its stabilizer, `step_matchings`) and `2 a` for `x` (from a complete mapping of the effective
  group, `state_matchings`); `exchange_list_of_matchings` takes them as data and `exchange_list` derives them.
* `μ` is the perfect matching of the `Y` target orbits, changing the colour `κ`, and for each matched
  pair `{o, μ o}` both relative types are realized, on representatives which may differ: relative type `x`
  between `η o H` and `t p η (μ o) H` for some `p`, and type `y` for some other `p` (the paper's "possibly
  on different representatives"; with one fixed representative for both, `H x H ≠ H y H` would make the
  two conditions contradict each other).

`exchange_list` is the conclusion of the lemma: a full list on the free `A`-cells of `X ∪ Y` with the cycle
condition of `all:circle` (`CircleList`).  `exchange_five` and `exchange` are the fillings of five and
eight points which it gives.  `exchange_list_of_matchings` takes the matchings as data. -/

@[expose] public section

universe u

namespace HPA

open HPT

namespace ExchangeCells

open Lift

variable {G : Type u} [Group G] (τ : Multiplicative (ZMod 3) →* G)

/-- The elements `τ p`. -/
def t (p : ZMod 3) : G := τ (.ofAdd p)

theorem t_zero : t τ 0 = 1 := by simp [t]

theorem t_add (p q : ZMod 3) : t τ (p + q) = t τ p * t τ q := by simp [t, ofAdd_add]

theorem t_neg (p : ZMod 3) : t τ (-p) = (t τ p)⁻¹ := by simp [t, ofAdd_neg]

theorem t_injective (hτ : Function.Injective τ) : Function.Injective (t τ) := fun _ _ h =>
  Multiplicative.ofAdd.injective (hτ h)

theorem mem_A {g : G} : g ∈ τ.range ↔ ∃ p, t τ p = g :=
  ⟨fun ⟨p, h⟩ => ⟨p.toAdd, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

/-- `u` and `w` lie in the same `A`-cell. -/
def Same (u w : G) : Prop := ∃ p q, w = t τ p * u * (t τ q)⁻¹

theorem Same.symm {u w : G} (h : Same τ u w) : Same τ w u := by
  obtain ⟨p, q, h⟩ := h
  exact ⟨-p, -q, by rw [h, t_neg, t_neg]; group⟩

theorem Same.trans {u v w : G} (h : Same τ u v) (h' : Same τ v w) : Same τ u w := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨p', q', h'⟩ := h'
  exact ⟨p' + p, q' + q, by rw [h', h, t_add, t_add]; group⟩

theorem Same.inv {u w : G} (h : Same τ u w) : Same τ u⁻¹ w⁻¹ := by
  obtain ⟨p, q, h⟩ := h
  exact ⟨q, p, by rw [h]; group⟩

/-- The double coset `H g H`. -/
def dc (H : Subgroup G) (g : G) : Set G := {w | ∃ h ∈ H, ∃ k ∈ H, w = h * g * k}

/-- The second axis of the target `g H` lies in `H`, commutes with `A` and is distinct from it. -/
structure Axis (H : Subgroup G) (g : G) : Prop where
  mem : ∀ p, g⁻¹ * t τ p * g ∈ H
  comm : ∀ p q, Commute (g⁻¹ * t τ p * g) (t τ q)
  dist : ∀ p q, g⁻¹ * t τ p * g = t τ q → p = 0

/-- Matchings of `A \ H` covering each `A`-cell of `H g H` once. -/
def Matching (H : Subgroup G) [(τ.range.subgroupOf H).Normal] {I : Type*} (g : G)
    (σ : I → Equiv.Perm (H ⧸ τ.range.subgroupOf H)) : Prop :=
  ∀ w ∈ dc H g, ∃! m : I × (H ⧸ τ.range.subgroupOf H),
    Same τ ((m.2.out : G) * g * ((σ m.1 m.2).out : G)⁻¹) w

/-- **A full list with the cycle condition of `all:circle`** on the free `A`-cells of `X`: the cells `C`
with one reference element each split `X` (`Sector`); permutations `F`, `D` and trits `a`, `b` give a
full list of product seeds (`Seeds`: in the row of the cell `x`, the elements of the cells `x`, `D x`,
`F x` multiply); `F` changes a two-colouring, so its cycles are even, and the apex shifts `a 1 - a 0` sum
to zero around each cycle of `F`. -/
def CircleList (X : Set G) : Prop :=
  ∃ (C : Type u) (_ : Finite C) (ref : C → G) (F D : Equiv.Perm C) (a b : Fin 3 → C → ZMod 3)
    (red : C → Bool), Sector τ ref X ∧ Seeds τ ref F D a b ∧ (∀ x, red (F x) = !red x) ∧
    ∀ x (m : ℕ), (F ^ m) x = x →
      Even m ∧ ∑ i ∈ Finset.range m, (a 1 ((F ^ i) x) - a 0 ((F ^ i) x)) = 0

/-- A full list gives a filling of five points (no cycle condition is needed). -/
theorem CircleList.fills_five {X : Set G} (h : CircleList τ X) : Fills (Fin 5) X := by
  obtain ⟨C, _, ref, F, D, a, b, -, hX, seeds, -, -⟩ := h
  exact five_points τ ref X hX F D a b seeds

/-- A full list with the cycle condition gives a filling of eight points. -/
theorem CircleList.fills_eight {X : Set G} (h : CircleList τ X) : Fills (Fin 8) X := by
  obtain ⟨C, _, ref, F, D, a, b, -, hX, seeds, -, cyc⟩ := h
  exact eight_points_cycles τ ref X hX F D a b seeds cyc

/-- **Rows with an apex condition give a list with the cycle condition.** Rows `u v = w` of elements which use every `A`-cell
of the sector once in each place; the colour of the cell changes from `u` to `w`; and for every row there
is a row whose first element is in the cell of `w`, with the same left shift. -/
theorem list_of_rows {C R : Type u} [Finite C] (ref : C → G) (X : Set G) (hX : Sector τ ref X)
    (u v w : R → G) (cu cv cw : R → C) (hu : Function.Bijective cu) (hv : Function.Bijective cv)
    (hw : Function.Bijective cw) (a0 a1 a2 b0 b1 b2 : R → ZMod 3)
    (eu : ∀ r, u r = el τ ref (cu r) (a0 r) (b0 r))
    (ev : ∀ r, v r = el τ ref (cv r) (a2 r) (b2 r))
    (ew : ∀ r, w r = el τ ref (cw r) (a1 r) (b1 r)) (mul : ∀ r, u r * v r = w r)
    (red : C → Bool) (colour : ∀ r, red (cw r) = !red (cu r))
    (apex : ∀ r, ∃ r', cu r' = cw r ∧ a0 r' = a1 r) : CircleList τ X := by
  let e : R ≃ C := Equiv.ofBijective cu hu
  have eq : ∀ x, cu (e.symm x) = x := fun x => e.apply_symm_apply x
  let F : Equiv.Perm C := e.symm.trans (Equiv.ofBijective cw hw)
  let D : Equiv.Perm C := e.symm.trans (Equiv.ofBijective cv hv)
  let a : Fin 3 → C → ZMod 3 := ![fun x => a0 (e.symm x), fun x => a1 (e.symm x),
    fun x => a2 (e.symm x)]
  let b : Fin 3 → C → ZMod 3 := ![fun x => b0 (e.symm x), fun x => b1 (e.symm x),
    fun x => b2 (e.symm x)]
  have seeds : Seeds τ ref F D a b := by
    intro x
    change el τ ref x (a0 (e.symm x)) (b0 (e.symm x)) *
        el τ ref (cv (e.symm x)) (a2 (e.symm x)) (b2 (e.symm x)) =
      el τ ref (cw (e.symm x)) (a1 (e.symm x)) (b1 (e.symm x))
    rw [← ev, ← ew, ← mul, eu, eq]
  have flip : ∀ x, red (F x) = !red x := fun x => by
    change red (cw (e.symm x)) = !red x
    rw [colour, eq]
  have shift : ∀ x, a 1 x = a 0 (F x) := by
    intro x
    obtain ⟨r', h1, h2⟩ := apex (e.symm x)
    have : e.symm (cw (e.symm x)) = r' := by
      rw [← h1]
      exact e.symm_apply_apply r'
    change a1 (e.symm x) = a0 (e.symm (cw (e.symm x)))
    rw [this, h2]
  refine ⟨C, inferInstance, ref, F, D, a, b, red, hX, seeds, flip, fun x m hm => ⟨?_, ?_⟩⟩
  · have key : ∀ k, red ((F ^ k) x) = Bool.xor (red x) (decide (Odd k)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, flip, ih]
        by_cases hk : Odd k
        · have : ¬ Odd (k + 1) := by simpa [Nat.odd_add_one] using hk
          simp [hk, this]
        · have : Odd (k + 1) := Nat.odd_add_one.2 hk
          simp [hk, this]
    rcases Nat.even_or_odd m with h | h
    · exact h
    · have := key m
      rw [hm] at this
      simp [h] at this
  · have h : ∀ i, a 1 ((F ^ i) x) = a 0 ((F ^ (i + 1)) x) := fun i => by
      rw [shift, pow_succ', Equiv.Perm.mul_apply]
    simp only [Finset.sum_sub_distrib, h]
    rw [sub_eq_zero]
    have s1 := Finset.sum_range_succ (fun i => a 0 ((F ^ i) x)) m
    have s2 := Finset.sum_range_succ' (fun i => a 0 ((F ^ i) x)) m
    rw [s1, hm] at s2
    simp only [pow_zero, Equiv.Perm.one_apply] at s2
    exact (add_right_cancel s2).symm

/-- The eight-point filling from such rows. -/
theorem fills_of_rows {C R : Type u} [Finite C] (ref : C → G) (X : Set G) (hX : Sector τ ref X)
    (u v w : R → G) (cu cv cw : R → C) (hu : Function.Bijective cu) (hv : Function.Bijective cv)
    (hw : Function.Bijective cw) (a0 a1 a2 b0 b1 b2 : R → ZMod 3)
    (eu : ∀ r, u r = el τ ref (cu r) (a0 r) (b0 r))
    (ev : ∀ r, v r = el τ ref (cv r) (a2 r) (b2 r))
    (ew : ∀ r, w r = el τ ref (cw r) (a1 r) (b1 r)) (mul : ∀ r, u r * v r = w r)
    (red : C → Bool) (colour : ∀ r, red (cw r) = !red (cu r))
    (apex : ∀ r, ∃ r', cu r' = cw r ∧ a0 r' = a1 r) : Fills (Fin 8) X :=
  (list_of_rows τ ref X hX u v w cu cv cw hu hv hw a0 a1 a2 b0 b1 b2 eu ev ew mul red colour apex).fills_eight τ

/-- **The step matchings from a complete mapping** (`all:exchange`: "number both sets of constituents by
the same cyclic numbering of the target orbits, using inverse targets at the other end").  A complete
mapping of the stabilizer `Q = H ∩ y H y⁻¹` gives the `n` matchings of `A \ H` for the base `y`, and the
inverse of a base element of step `d` lies in a cell of step `-d`. -/
theorem step_matchings (H : Subgroup G) [Finite H] [(τ.range.subgroupOf H).Normal]
    (hA : τ.range ≤ H) (y : G) (hy : y⁻¹ ∈ dc H y) (n : ℕ) (η : ZMod n → G)
    (memY : ∀ o, η o ∈ dc H y)
    (targY : ∀ g ∈ dc H y, ∃! m : ZMod 3 × ZMod n, g⁻¹ * (t τ m.1 * η m.2) ∈ H)
    (Q : Subgroup H) (hQ : ∀ h : H, h ∈ Q ↔ y⁻¹ * (h : G) * y ∈ H) (hcm : HasCompleteMapping Q) :
    ∃ π : ZMod n → Equiv.Perm (H ⧸ τ.range.subgroupOf H), Matching τ H y π ∧
      ∀ (d : ZMod n) (b : H ⧸ τ.range.subgroupOf H), ∃ b' : H ⧸ τ.range.subgroupOf H,
        Same τ ((b'.out : G) * y * ((π (-d) b').out : G)⁻¹)
          ((b.out : G) * y * ((π d b).out : G)⁻¹)⁻¹ := by
  classical
  let N := τ.range.subgroupOf H
  let S := H ⧸ N
  have tH : ∀ p, t τ p ∈ H := fun p => hA ⟨_, rfl⟩
  have memN : ∀ h : H, h ∈ N ↔ ∃ p, t τ p = (h : G) := fun h => mem_A τ
  let ta : ZMod 3 → H := fun p => ⟨t τ p, tH p⟩
  have taN : ∀ p, ta p ∈ N := fun p => (memN _).2 ⟨p, rfl⟩
  have conjA : ∀ (h : H) (p : ZMod 3), ∃ q, (h : G) * t τ p * (h : G)⁻¹ = t τ q := by
    intro h p
    have := (inferInstance : N.Normal).conj_mem _ (taN p) h
    obtain ⟨q, hq⟩ := (memN _).1 this
    exact ⟨q, hq.symm⟩
  have yy : y ∈ dc H y := ⟨1, one_mem _, 1, one_mem _, by group⟩
  have dcH : ∀ (w : G) (h k : H), w ∈ dc H y → (h : G) * w * k ∈ dc H y := by
    rintro w h k ⟨h', hh, k', kk, rfl⟩
    exact ⟨h * h', mul_mem h.2 hh, k' * k, mul_mem kk k.2, by group⟩
  -- `A` acts freely on the targets
  have free : ∀ g ∈ dc H y, ∀ p, g⁻¹ * t τ p * g ∈ H → p = 0 := by
    intro g hg p hp
    obtain ⟨c, hc, uniq⟩ := targY g hg
    have h1 : g⁻¹ * (t τ (p + c.1) * η c.2) ∈ H := by
      have e : g⁻¹ * (t τ (p + c.1) * η c.2) = (g⁻¹ * t τ p * g) * (g⁻¹ * (t τ c.1 * η c.2)) := by
        rw [t_add]
        group
      rw [e]
      exact mul_mem hp hc
    have h2 : p + c.1 = c.1 := congrArg Prod.fst (uniq (p + c.1, c.2) h1)
    linear_combination h2
  -- the orbit of the target `g H`
  have orb : ∀ g ∈ dc H y, ∃! o, ∃ p, g⁻¹ * (t τ p * η o) ∈ H := by
    intro g hg
    obtain ⟨c, hc, uniq⟩ := targY g hg
    exact ⟨c.2, ⟨c.1, hc⟩, fun o ⟨p, h⟩ => congrArg Prod.snd (uniq (p, o) h)⟩
  have orb_congr : ∀ (g g' : G) (o : ZMod n) (q : ZMod 3), g⁻¹ * (t τ q * g') ∈ H →
      (∃ p, g'⁻¹ * (t τ p * η o) ∈ H) → ∃ p, g⁻¹ * (t τ p * η o) ∈ H := by
    rintro g g' o q h ⟨p, hp⟩
    refine ⟨q + p, ?_⟩
    have e : g⁻¹ * (t τ (q + p) * η o) = (g⁻¹ * (t τ q * g')) * (g'⁻¹ * (t τ p * η o)) := by
      rw [t_add]
      group
    rw [e]
    exact mul_mem h hp
  -- representatives `h o y H` of the orbits
  have rep : ∀ o, ∃ h : H, ∃ k : H, η o = h * y * k := by
    intro o
    obtain ⟨h, hh, k, hk, e⟩ := memY o
    exact ⟨⟨h, hh⟩, ⟨k, hk⟩, e⟩
  choose ho ko eη using rep
  have hoOrb : ∀ o, ∃ p, ((ho o : G) * y)⁻¹ * (t τ p * η o) ∈ H := by
    intro o
    refine ⟨0, ?_⟩
    have e : ((ho o : G) * y)⁻¹ * (t τ 0 * η o) = ko o := by
      rw [t_zero, eη o]
      group
    rw [e]
    exact (ko o).2
  obtain ⟨uu, hu, vv, hv, eyi⟩ := hy
  let u : H := ⟨uu, hu⟩
  let hi : ZMod n → H := fun o => ho o * u⁻¹
  -- `hi o y⁻¹ H = ho o y H`
  have hiy : ∀ o, (hi o : G) * y⁻¹ = (ho o : G) * y * vv := by
    intro o
    change (ho o : G) * uu⁻¹ * y⁻¹ = _
    rw [eyi]
    group
  have ofQ : ∀ g : Q, y⁻¹ * ((g : H) : G) * y ∈ H := fun g => (hQ _).1 g.2
  let yc : Q → H := fun g => ⟨_, ofQ g⟩
  have memL : ∀ (h : H), (h : G) * y ∈ dc H y := fun h => by
    have := dcH y h 1 yy
    rwa [OneMemClass.coe_one, mul_one] at this
  have memR : ∀ (h : H), (h : G) * y⁻¹ ∈ dc H y := fun h => by
    have := dcH y⁻¹ h 1 ⟨uu, hu, vv, hv, eyi⟩
    rwa [OneMemClass.coe_one, mul_one] at this
  -- the two parametrizations of `A \ H`
  let e1 : ZMod n × Q → S := fun m => QuotientGroup.mk (ho m.1 * (m.2 : H)⁻¹)
  let e2 : ZMod n × Q → S := fun m => QuotientGroup.mk (hi m.1 * (yc m.2)⁻¹)
  -- classes of `A \ H` differ by a factor on the left
  have left : ∀ h k : H, (QuotientGroup.mk h : S) = QuotientGroup.mk k →
      ∃ p, (h : G) = t τ p * k := by
    intro h k e
    obtain ⟨p, hp⟩ := (memN _).1 (QuotientGroup.eq.1 e)
    obtain ⟨q, hq⟩ := conjA k (-p)
    refine ⟨q, ?_⟩
    rw [← hq, t_neg, hp]
    change (h : G) = k * ((h : G)⁻¹ * k)⁻¹ * (k : G)⁻¹ * k
    group
  have right : ∀ (h k : H) (p : ZMod 3), (h : G) = t τ p * k →
      (QuotientGroup.mk k : S) = QuotientGroup.mk h := by
    intro h k p e
    refine QuotientGroup.eq.2 ((memN _).2 ?_)
    obtain ⟨q, hq⟩ := conjA k⁻¹ p
    rw [InvMemClass.coe_inv, inv_inv] at hq
    refine ⟨q, ?_⟩
    change _ = (k : G)⁻¹ * h
    rw [e, ← hq, mul_assoc]
  have e1b : Function.Bijective e1 := by
    constructor
    · rintro ⟨o, g⟩ ⟨o', g'⟩ e
      obtain ⟨p, hp⟩ := left _ _ e
      change (ho o : G) * ((g : H) : G)⁻¹ = t τ p * ((ho o' : G) * ((g' : H) : G)⁻¹) at hp
      have oo : o = o' := by
        refine (orb _ (memL (ho o))).unique (hoOrb o) ?_
        refine orb_congr _ _ o' p ?_ (hoOrb o')
        have : ((ho o : G) * y)⁻¹ * (t τ p * ((ho o' : G) * y)) =
            (y⁻¹ * ((g : H) : G)⁻¹ * y) * (y⁻¹ * ((g' : H) : G) * y) := by
          have h2 : t τ p * (ho o' : G) = (ho o : G) * ((g : H) : G)⁻¹ * ((g' : H) : G) := by
            rw [hp]
            group
          rw [← mul_assoc (t τ p), h2]
          group
        rw [this]
        refine mul_mem ?_ (ofQ g')
        have := ofQ g⁻¹
        simpa only [InvMemClass.coe_inv] using this
      subst oo
      have gg : p = 0 := by
        refine free _ (memL (ho o)) p ?_
        have : ((ho o : G) * y)⁻¹ * t τ p * ((ho o : G) * y) =
            (y⁻¹ * ((g : H) : G)⁻¹ * y) * (y⁻¹ * ((g' : H) : G) * y) := by
          have h2 : t τ p * (ho o : G) = (ho o : G) * ((g : H) : G)⁻¹ * ((g' : H) : G) := by
            rw [hp]
            group
          rw [mul_assoc _ (t τ p), ← mul_assoc (t τ p), h2]
          group
        rw [this]
        refine mul_mem ?_ (ofQ g')
        have := ofQ g⁻¹
        simpa only [InvMemClass.coe_inv] using this
      rw [gg, t_zero, one_mul] at hp
      have : (g : H) = g' := Subtype.ext (inv_injective (mul_left_cancel hp))
      rw [Subtype.ext this]
    · intro b
      let h : H := b.out
      obtain ⟨o, ⟨p, hp⟩, -⟩ := orb _ (memL h)
      -- `g = h⁻¹ t ho` stabilizes
      obtain ⟨p', hp'⟩ := hoOrb o
      have gmem : y⁻¹ * ((h : G)⁻¹ * t τ (p - p') * ho o) * y ∈ H := by
        have e : y⁻¹ * ((h : G)⁻¹ * t τ (p - p') * ho o) * y =
            (((h : G) * y)⁻¹ * (t τ p * η o)) * ((((ho o : G) * y)⁻¹ * (t τ p' * η o)))⁻¹ := by
          rw [sub_eq_add_neg, t_add, t_neg]
          group
        rw [e]
        exact mul_mem hp (inv_mem hp')
      let g : H := h⁻¹ * ta (p - p') * ho o
      have gQ : g ∈ Q := (hQ g).2 gmem
      refine ⟨(o, ⟨g, gQ⟩), ?_⟩
      have : (ho o * g⁻¹ : H) = ta (-(p - p')) * h := by
        refine Subtype.ext ?_
        change (ho o : G) * ((h : G)⁻¹ * t τ (p - p') * ho o)⁻¹ = t τ (-(p - p')) * h
        rw [t_neg]
        group
      change (QuotientGroup.mk (ho o * g⁻¹) : S) = b
      rw [← b.out_eq']
      exact (right _ h _ (by rw [this]; rfl)).symm
  have e2b : Function.Bijective e2 := by
    have tar : ∀ (o : ZMod n) (g : Q), ∃ p,
        (((hi o * (yc g)⁻¹ : H) : G) * y⁻¹)⁻¹ * (t τ p * η o) ∈ H := by
      intro o g
      refine orb_congr _ ((ho o : G) * y) o 0 ?_ (hoOrb o)
      have : (((hi o * (yc g)⁻¹ : H) : G) * y⁻¹)⁻¹ * (t τ 0 * ((ho o : G) * y)) =
          ((g : H) : G) * vv⁻¹ := by
        have h1 : ((hi o * (yc g)⁻¹ : H) : G) * y⁻¹ = (hi o : G) * y⁻¹ * ((g : H) : G)⁻¹ := by
          change (hi o : G) * (y⁻¹ * ((g : H) : G) * y)⁻¹ * y⁻¹ = _
          group
        rw [t_zero, h1, hiy]
        group
      rw [this]
      exact mul_mem (g : H).2 (inv_mem hv)
    constructor
    · rintro ⟨o, g⟩ ⟨o', g'⟩ e
      obtain ⟨p, hp⟩ := left _ _ e
      have oo : o = o' := by
        refine (orb _ (memR _)).unique (tar o g) ?_
        refine orb_congr _ _ o' p ?_ (tar o' g')
        rw [← mul_assoc (t τ p), ← hp, inv_mul_cancel]
        exact one_mem _
      subst oo
      change (hi o : G) * (y⁻¹ * ((g : H) : G) * y)⁻¹ =
        t τ p * ((hi o : G) * (y⁻¹ * ((g' : H) : G) * y)⁻¹) at hp
      have pp : p = 0 := by
        refine free _ (memR (hi o)) p ?_
        have : ((hi o : G) * y⁻¹)⁻¹ * t τ p * ((hi o : G) * y⁻¹) =
            ((g : H) : G)⁻¹ * ((g' : H) : G) := by
          have h2 : t τ p * (hi o : G) = (hi o : G) * (y⁻¹ * ((g : H) : G) * y)⁻¹ *
              (y⁻¹ * ((g' : H) : G) * y) := by
            rw [hp]
            group
          rw [mul_assoc _ (t τ p), ← mul_assoc (t τ p), h2]
          group
        rw [this]
        exact mul_mem (inv_mem (g : H).2) (g' : H).2
      rw [pp, t_zero, one_mul] at hp
      have h3 := inv_injective (mul_left_cancel hp)
      have : ((g : H) : G) = ((g' : H) : G) := mul_left_cancel (mul_right_cancel h3)
      rw [Subtype.ext (Subtype.ext this)]
    · intro b
      let h : H := b.out
      obtain ⟨o, ⟨p, hp⟩, -⟩ := orb _ (memR h)
      obtain ⟨p', hp'⟩ := hoOrb o
      have key : y * ((hi o : G)⁻¹ * t τ (p' - p) * h) * y⁻¹ ∈ H := by
        have e : y * ((hi o : G)⁻¹ * t τ (p' - p) * h) * y⁻¹ =
            ((hi o : G) * y⁻¹)⁻¹ * t τ (p' - p) * ((h : G) * y⁻¹) := by group
        have e' : ((hi o : G) * y⁻¹)⁻¹ * t τ (p' - p) * ((h : G) * y⁻¹) =
            vv⁻¹ * ((((ho o : G) * y)⁻¹ * (t τ p' * η o)) *
              (((h : G) * y⁻¹)⁻¹ * (t τ p * η o))⁻¹) := by
          rw [hiy, sub_eq_add_neg, t_add, t_neg]
          group
        rw [e, e']
        exact mul_mem (inv_mem hv) (mul_mem hp' (inv_mem hp))
      let w : H := (hi o)⁻¹ * ta (p' - p) * h
      let g : H := ⟨y * (w : G)⁻¹ * y⁻¹, by
        have := inv_mem key
        have e : (y * ((hi o : G)⁻¹ * t τ (p' - p) * h) * y⁻¹)⁻¹ = y * (w : G)⁻¹ * y⁻¹ := by
          change _ = y * ((hi o : G)⁻¹ * t τ (p' - p) * h)⁻¹ * y⁻¹
          group
        rwa [e] at this⟩
      have gQ : g ∈ Q := by
        refine (hQ g).2 ?_
        have e : y⁻¹ * (g : G) * y = (w : G)⁻¹ := by
          change y⁻¹ * (y * (w : G)⁻¹ * y⁻¹) * y = _
          group
        rw [e]
        exact inv_mem w.2
      refine ⟨(o, ⟨g, gQ⟩), ?_⟩
      have : (hi o * (yc ⟨g, gQ⟩)⁻¹ : H) = ta (p' - p) * h := by
        refine Subtype.ext ?_
        change (hi o : G) * (y⁻¹ * (y * ((hi o : G)⁻¹ * t τ (p' - p) * h)⁻¹ * y⁻¹) * y)⁻¹ =
          t τ (p' - p) * h
        group
      change (QuotientGroup.mk (hi o * (yc ⟨g, gQ⟩)⁻¹) : S) = b
      rw [← b.out_eq']
      exact (right _ h _ (by rw [this]; rfl)).symm
  -- the matchings
  obtain ⟨f, hf, hf'⟩ := hcm
  let E1 := Equiv.ofBijective e1 e1b
  let E2 := Equiv.ofBijective e2 e2b
  let fe := Equiv.ofBijective f hf
  let π : ZMod n → Equiv.Perm S := fun d =>
    E1.symm.trans (((Equiv.addRight d).prodCongr fe).trans E2)
  have πe : ∀ d o g, π d (e1 (o, g)) = e2 (o + d, f g) := by
    intro d o g
    have : E1.symm (e1 (o, g)) = (o, g) := E1.symm_apply_apply (o, g)
    simp only [π, Equiv.trans_apply, this]
    rfl
  -- the element of step `d` at `b`
  let el' : ZMod n → S → G := fun d b => (b.out : G) * y * ((π d b).out : G)⁻¹
  have outA : ∀ h : H, ∃ p, ((QuotientGroup.mk h : S).out : G) = t τ p * h := by
    intro h
    exact left _ h (Quotient.out_eq' _)
  have shape : ∀ (d o : ZMod n) (g : Q), Same τ
      ((ho o : G) * (((g : H) : G)⁻¹ * ((f g : H) : G)) * y * (hi (o + d) : G)⁻¹)
      (el' d (e1 (o, g))) := by
    intro d o g
    obtain ⟨p, hp⟩ := outA (ho o * (g : H)⁻¹)
    obtain ⟨q, hq⟩ := outA (hi (o + d) * (yc (f g))⁻¹)
    refine ⟨p, q, ?_⟩
    have h1 : ((e1 (o, g)).out : G) = t τ p * ((ho o : G) * ((g : H) : G)⁻¹) := hp
    have h2 : ((π d (e1 (o, g))).out : G) =
        t τ q * ((hi (o + d) : G) * (y⁻¹ * ((f g : H) : G) * y)⁻¹) := by
      rw [πe]
      exact hq
    simp only [el', h1, h2]
    group
  -- the two orbits of an element of step `d`
  have ends : ∀ (d o : ZMod n) (g : Q),
      el' d (e1 (o, g)) ∈ dc H y ∧ (el' d (e1 (o, g)))⁻¹ ∈ dc H y ∧
      (∃ p, (el' d (e1 (o, g)))⁻¹ * (t τ p * η o) ∈ H) ∧
      ∃ p, ((el' d (e1 (o, g)))⁻¹)⁻¹ * (t τ p * η (o + d)) ∈ H := by
    intro d o g
    let z : H := (g : H)⁻¹ * (f g : H)
    have zQ : z ∈ Q := mul_mem (inv_mem g.2) (f g).2
    have zy : y⁻¹ * (z : G) * y ∈ H := (hQ z).1 zQ
    obtain ⟨p, q, e⟩ := shape d o g
    have e0 : el' d (e1 (o, g)) = t τ p * ((ho o : G) * z * y * (hi (o + d) : G)⁻¹) * (t τ q)⁻¹ := e
    have m1 : (ho o : G) * z * y * (hi (o + d) : G)⁻¹ ∈ dc H y := by
      have := dcH y (ho o * z) (hi (o + d))⁻¹ yy
      simpa only [Subgroup.coe_mul, InvMemClass.coe_inv] using this
    have m2 : ((ho o : G) * z * y * (hi (o + d) : G)⁻¹)⁻¹ ∈ dc H y := by
      have := dcH y⁻¹ (hi (o + d)) (ho o * z)⁻¹ ⟨uu, hu, vv, hv, eyi⟩
      simpa only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_inv_rev, inv_inv, mul_assoc] using this
    have m3 : el' d (e1 (o, g)) ∈ dc H y := by
      rw [e0]
      exact dcH _ ⟨_, tH p⟩ ⟨_, inv_mem (tH q)⟩ m1
    have m4 : (el' d (e1 (o, g)))⁻¹ ∈ dc H y := by
      have := dcH _ ⟨_, tH q⟩ ⟨_, inv_mem (tH p)⟩ m2
      have e' : (el' d (e1 (o, g)))⁻¹ =
          t τ q * ((ho o : G) * z * y * (hi (o + d) : G)⁻¹)⁻¹ * (t τ p)⁻¹ := by
        rw [e0]
        group
      rw [e']
      exact this
    refine ⟨m3, m4, ?_, ?_⟩
    · refine orb_congr _ ((ho o : G) * y) o p ?_ (hoOrb o)
      have : (el' d (e1 (o, g)))⁻¹ * (t τ p * ((ho o : G) * y)) =
          t τ q * (hi (o + d) : G) * (y⁻¹ * (z : G)⁻¹ * y) := by
        rw [e0]
        group
      rw [this]
      refine mul_mem (mul_mem (tH q) (hi (o + d)).2) ?_
      have := inv_mem zy
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using this
    · have t2 : ∃ p, ((hi (o + d) : G) * y⁻¹)⁻¹ * (t τ p * η (o + d)) ∈ H := by
        refine orb_congr _ ((ho (o + d) : G) * y) (o + d) 0 ?_ (hoOrb (o + d))
        have : ((hi (o + d) : G) * y⁻¹)⁻¹ * (t τ 0 * ((ho (o + d) : G) * y)) = vv⁻¹ := by
          rw [t_zero, hiy]
          group
        rw [this]
        exact inv_mem hv
      refine orb_congr _ ((hi (o + d) : G) * y⁻¹) (o + d) q ?_ t2
      have : ((el' d (e1 (o, g)))⁻¹)⁻¹ * (t τ q * ((hi (o + d) : G) * y⁻¹)) =
          t τ p * (ho o : G) * z := by
        rw [inv_inv, e0]
        group
      rw [this]
      exact mul_mem (mul_mem (tH p) (ho o).2) z.2
  -- orbits are unchanged along a cell
  have orbSame : ∀ (w w' : G) (o : ZMod n), Same τ w w' → (∃ p, w⁻¹ * (t τ p * η o) ∈ H) →
      ∃ p, w'⁻¹ * (t τ p * η o) ∈ H := by
    rintro w w' o ⟨p, q, e⟩ h
    refine orb_congr _ w o p ?_ h
    have : w'⁻¹ * (t τ p * w) = t τ q := by
      rw [e]
      group
    rw [this]
    exact tH q
  have dcSame : ∀ w w' : G, Same τ w w' → w ∈ dc H y → w' ∈ dc H y := by
    rintro w w' ⟨p, q, e⟩ h
    rw [e]
    exact dcH _ ⟨_, tH p⟩ ⟨_, inv_mem (tH q)⟩ h
  have cover : ∀ w ∈ dc H y, ∃ m : ZMod n × S, Same τ (el' m.1 m.2) w := by
    rintro w ⟨α, hα, β, hβ, rfl⟩
    let αα : H := ⟨α, hα⟩
    let ββ : H := ⟨β⁻¹, inv_mem hβ⟩
    obtain ⟨⟨o', g'⟩, e'⟩ := e2b.2 (QuotientGroup.mk ββ)
    obtain ⟨p', hp'⟩ := left _ _ e'.symm
    obtain ⟨⟨o, k⟩, e⟩ := e1b.2 (QuotientGroup.mk (αα * (g' : H)))
    obtain ⟨p, hp⟩ := left _ _ e.symm
    obtain ⟨g, hg⟩ := hf'.2 (k⁻¹)
    refine ⟨(o' - o, e1 (o, g)), ?_⟩
    refine Same.trans τ (Same.symm τ (shape (o' - o) o g)) ?_
    rw [add_sub_cancel]
    refine ⟨p, p', ?_⟩
    have hz : (((g : H) : G)⁻¹ * ((f g : H) : G)) = ((k : H) : G)⁻¹ :=
      congrArg (fun z : Q => ((z : H) : G)) hg
    have a1 : α * ((g' : H) : G) = t τ p * ((ho o : G) * ((k : H) : G)⁻¹) := hp
    have b1 : β⁻¹ = t τ p' * ((hi o' : G) * (y⁻¹ * ((g' : H) : G) * y)⁻¹) := hp'
    have a2 : α = t τ p * ((ho o : G) * ((k : H) : G)⁻¹) * ((g' : H) : G)⁻¹ := by
      rw [← a1, mul_inv_cancel_right]
    have b2 : β = (t τ p' * ((hi o' : G) * (y⁻¹ * ((g' : H) : G) * y)⁻¹))⁻¹ := by
      rw [← b1, inv_inv]
    rw [hz, a2, b2]
    group
  -- uniqueness
  have inj : ∀ m m' : ZMod n × S, Same τ (el' m.1 m.2) (el' m'.1 m'.2) → m = m' := by
    rintro ⟨d, b⟩ ⟨d', b'⟩ h
    obtain ⟨⟨o, g⟩, rfl⟩ := e1b.2 b
    obtain ⟨⟨o', g'⟩, rfl⟩ := e1b.2 b'
    obtain ⟨m1, m2, e1o, e1d⟩ := ends d o g
    obtain ⟨m1', m2', e2o, e2d⟩ := ends d' o' g'
    have oo : o = o' := (orb _ m1').unique (orbSame _ _ o h e1o) e2o
    have dd : o + d = o' + d' := by
      have s := orbSame _ _ (o + d) (Same.inv τ h) e1d
      refine (orb _ m2').unique s e2d
    subst oo
    obtain rfl := add_left_cancel dd
    have s : Same τ ((ho o : G) * (((g : H) : G)⁻¹ * ((f g : H) : G)) * y * (hi (o + d) : G)⁻¹)
        ((ho o : G) * (((g' : H) : G)⁻¹ * ((f g' : H) : G)) * y * (hi (o + d) : G)⁻¹) :=
      ((shape d o g).trans τ h).trans τ (Same.symm τ (shape d o g'))
    obtain ⟨p, q, e⟩ := s
    let z : H := (g : H)⁻¹ * (f g : H)
    let z' : H := (g' : H)⁻¹ * (f g' : H)
    have zQ : z ∈ Q := mul_mem (inv_mem g.2) (f g).2
    have zQ' : z' ∈ Q := mul_mem (inv_mem g'.2) (f g').2
    change (ho o : G) * z' * y * (hi (o + d) : G)⁻¹ =
      t τ p * ((ho o : G) * z * y * (hi (o + d) : G)⁻¹) * (t τ q)⁻¹ at e
    obtain ⟨q', hq'⟩ := conjA (hi (o + d))⁻¹ q
    rw [InvMemClass.coe_inv, inv_inv] at hq'
    obtain ⟨p1, hp1⟩ := conjA ((ho o * z : H))⁻¹ p
    rw [InvMemClass.coe_inv, inv_inv, Subgroup.coe_mul] at hp1
    -- `t = a⁻¹ z⁻¹ z'` lies in `Q` and is carried into `A`
    let c : H := (ta p1)⁻¹ * z⁻¹ * z'
    have cy : y⁻¹ * (c : G) * y = (t τ q')⁻¹ := by
      have e' : (ho o : G) * z' * y = t τ p * ((ho o : G) * z * y) * (t τ q')⁻¹ := by
        have := congrArg (· * (hi (o + d) : G)) e
        simp only [inv_mul_cancel_right] at this
        rw [this, ← hq']
        group
      change y⁻¹ * ((t τ p1)⁻¹ * (z : G)⁻¹ * z') * y = _
      have e'' : (z' : G) = (ho o : G)⁻¹ * (t τ p * ((ho o : G) * z * y) * (t τ q')⁻¹) * y⁻¹ := by
        rw [← e']
        group
      rw [e'', ← hp1]
      group
    have cQ : c ∈ Q := by
      refine (hQ c).2 ?_
      rw [cy]
      exact inv_mem (tH _)
    have q0 : -q' = 0 := by
      refine free (y⁻¹) ⟨uu, hu, vv, hv, eyi⟩ (-q') ?_
      rw [t_neg, ← cy, inv_inv]
      have : y * (y⁻¹ * (c : G) * y) * y⁻¹ = c := by group
      rw [this]
      exact c.2
    have c1 : (c : G) = 1 := by
      have : y⁻¹ * (c : G) * y = 1 := by rw [cy, ← t_neg, q0, t_zero]
      have := congrArg (fun w => y * w * y⁻¹) this
      simpa [mul_assoc] using this
    have zz : (z' : G) = z * t τ p1 := by
      change (t τ p1)⁻¹ * (z : G)⁻¹ * z' = 1 at c1
      have := congrArg (fun w => (z : G) * t τ p1 * w) c1
      simpa [mul_assoc] using this
    have p10 : p1 = 0 := by
      refine free _ (memL 1) p1 ?_
      have m : z⁻¹ * z' ∈ Q := mul_mem (inv_mem zQ) zQ'
      have := (hQ _).1 m
      rw [OneMemClass.coe_one, one_mul]
      rwa [Subgroup.coe_mul, InvMemClass.coe_inv, zz, inv_mul_cancel_left] at this
    rw [p10, t_zero, mul_one] at zz
    have gg : g = g' := hf'.1 (Subtype.ext (Subtype.ext zz.symm))
    rw [gg]
  refine ⟨π, fun w hw => ?_, fun d b => ?_⟩
  · obtain ⟨m, hm⟩ := cover w hw
    exact ⟨m, hm, fun m' hm' => inj m' m (hm'.trans τ (Same.symm τ hm))⟩
  · obtain ⟨⟨o, g⟩, rfl⟩ := e1b.2 b
    obtain ⟨m1, m2, eo, ed⟩ := ends d o g
    obtain ⟨⟨d2, b2⟩, h2⟩ := cover _ m2
    obtain ⟨⟨o2, g2⟩, rfl⟩ := e1b.2 b2
    obtain ⟨n1, n2, fo, fd⟩ := ends d2 o2 g2
    have o2e : o2 = o + d := (orb _ (dcSame _ _ h2 n1)).unique (orbSame _ _ o2 h2 fo) ed
    have d2e : o2 + d2 = o := by
      have s := orbSame _ _ (o2 + d2) (Same.inv τ h2) fd
      simp only [inv_inv] at s
      exact (orb _ m1).unique s eo
    have : d2 = -d := by
      rw [o2e] at d2e
      linear_combination d2e
    subst this
    exact ⟨_, h2⟩

/-- **Matchings on the effective states** (the case distinction of `all:biset`).  A complete mapping of
`D`, or of `D × C_n`, gives `n` perfect matchings between the states `(constituent, element of D)` of the
two ends, such that each pair of constituents and each quotient in `D` occurs exactly once. -/
theorem orbital_matchings (D : Type u) [Group D] [Finite D] (n : ℕ) [NeZero n]
    (hcm : HasCompleteMapping D ∨ HasCompleteMapping (D × Multiplicative (ZMod n))) :
    ∃ ρ : Fin n → Equiv.Perm (Fin n × D), Function.Bijective
      (fun p : Fin n × (Fin n × D) => (p.2.1, (ρ p.1 p.2).1, p.2.2⁻¹ * (ρ p.1 p.2).2)) := by
  classical
  rcases hcm with ⟨f, hf, hf'⟩ | ⟨f, hf, hf'⟩
  · let fe := Equiv.ofBijective f hf
    let ρ : Fin n → Equiv.Perm (Fin n × D) := fun k => (Equiv.addRight k).prodCongr fe
    refine ⟨ρ, ?_, ?_⟩
    · rintro ⟨k, o, d⟩ ⟨k', o', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1
      have h2' : o + k = o + k' := h2
      have h3' : d⁻¹ * f d = d'⁻¹ * f d' := h3
      rw [add_left_cancel h2', hf'.1 h3']
    · rintro ⟨o, o', e⟩
      obtain ⟨d, hd⟩ := hf'.2 e
      refine ⟨(o' - o, o, d), ?_⟩
      refine Prod.ext rfl (Prod.ext ?_ hd)
      change o + (o' - o) = o'
      abel
  · let ι : ZMod n ≃ Fin n := Fintype.equivFinOfCardEq (ZMod.card n)
    let C := Multiplicative (ZMod n)
    let fe := Equiv.ofBijective f hf
    let L : (D × C) × ZMod n → Fin n × D := fun p => (ι (p.1.2.toAdd + p.2), p.1.1)
    let R : (D × C) × ZMod n → Fin n × D := fun p => (ι ((f p.1).2.toAdd + p.2), (f p.1).1)
    have hL : ∀ a : Fin n × D, Nat.card {e // L e = a} = n := by
      intro a
      have : {e // L e = a} ≃ ZMod n :=
        { toFun := fun e => e.1.2
          invFun := fun t => ⟨((a.2, .ofAdd (ι.symm a.1 - t)), t), by
            simp [L]⟩
          left_inv := by
            rintro ⟨⟨⟨g, c⟩, t⟩, h⟩
            simp only [L] at h
            obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
            dsimp only at h1 h2
            refine Subtype.ext ?_
            refine Prod.ext (Prod.ext h2.symm ?_) rfl
            change Multiplicative.ofAdd (ι.symm a.1 - t) = c
            rw [← h1, ι.symm_apply_apply, add_sub_cancel_right]
            rfl
          right_inv := fun t => rfl }
      rw [Nat.card_congr this, Nat.card_zmod]
    have hR : ∀ b : Fin n × D, Nat.card {e // R e = b} = n := by
      intro b
      have : {e // R e = b} ≃ C :=
        { toFun := fun e => (f e.1.1).2
          invFun := fun c => ⟨(fe.symm (b.2, c), ι.symm b.1 - c.toAdd), by
            have h : f (fe.symm (b.2, c)) = (b.2, c) := fe.apply_symm_apply _
            simp [R, h]⟩
          left_inv := by
            rintro ⟨⟨z, t⟩, h⟩
            simp only [R] at h
            obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
            dsimp only at h1 h2
            refine Subtype.ext (Prod.ext ?_ ?_)
            · change fe.symm (b.2, (f z).2) = z
              rw [← h2]
              exact fe.symm_apply_apply z
            · change ι.symm b.1 - (f z).2.toAdd = t
              rw [← h1, ι.symm_apply_apply, add_sub_cancel_left]
          right_inv := fun c => by
            have h : f (fe.symm (b.2, c)) = (b.2, c) := fe.apply_symm_apply _
            simp only [h] }
      rw [Nat.card_congr this]
      exact Nat.card_zmod n
    obtain ⟨c, cl, cr⟩ := Biset.exists_edge_colouring n ((D × C) × ZMod n) L R hL hR
    have bl : ∀ k, Function.Bijective (fun e : {e // c e = k} => L e.1) := by
      intro k
      refine ⟨fun e e' h => Subtype.ext ?_, fun a => ?_⟩
      · exact cl.1 (Prod.ext h (e.2.trans e'.2.symm))
      · obtain ⟨e, he⟩ := cl.2 (a, k)
        exact ⟨⟨e, congrArg Prod.snd he⟩, congrArg Prod.fst he⟩
    have br : ∀ k, Function.Bijective (fun e : {e // c e = k} => R e.1) := by
      intro k
      refine ⟨fun e e' h => Subtype.ext ?_, fun b => ?_⟩
      · exact cr.1 (Prod.ext h (e.2.trans e'.2.symm))
      · obtain ⟨e, he⟩ := cr.2 (b, k)
        exact ⟨⟨e, congrArg Prod.snd he⟩, congrArg Prod.fst he⟩
    let ρ : Fin n → Equiv.Perm (Fin n × D) := fun k =>
      (Equiv.ofBijective _ (bl k)).symm.trans (Equiv.ofBijective _ (br k))
    have ρe : ∀ e, ρ (c e) (L e) = R e := by
      intro e
      have : (Equiv.ofBijective _ (bl (c e))).symm (L e) = ⟨e, rfl⟩ :=
        (Equiv.ofBijective _ (bl (c e))).symm_apply_apply ⟨e, rfl⟩
      simp only [ρ, Equiv.trans_apply, this]
      rfl
    refine ⟨ρ, ?_⟩
    have surj : Function.Surjective
        (fun p : Fin n × (Fin n × D) => (p.2.1, (ρ p.1 p.2).1, p.2.2⁻¹ * (ρ p.1 p.2).2)) := by
      rintro ⟨o, o', x⟩
      obtain ⟨z, hz⟩ := hf'.2 (x, .ofAdd (ι.symm o' - ι.symm o))
      have z1 : z.1⁻¹ * (f z).1 = x := congrArg Prod.fst hz
      have z2 : -z.2.toAdd + (f z).2.toAdd = ι.symm o' - ι.symm o :=
        congrArg (fun w : D × C => w.2.toAdd) hz
      let e : (D × C) × ZMod n := (z, ι.symm o - z.2.toAdd)
      have le : L e = (o, z.1) := by simp [L, e]
      have re : R e = (o', (f z).1) := by
        refine Prod.ext ?_ rfl
        change ι ((f z).2.toAdd + (ι.symm o - z.2.toAdd)) = o'
        have : (f z).2.toAdd + (ι.symm o - z.2.toAdd) = ι.symm o' := by
          linear_combination z2
        rw [this, ι.apply_symm_apply]
      refine ⟨(c e, (o, z.1)), ?_⟩
      dsimp only
      have h : ρ (c e) (o, z.1) = (o', (f z).1) := by rw [← le, ρe, re]
      rw [h]
      exact Prod.ext rfl (Prod.ext rfl z1)
    exact ⟨(Finite.injective_iff_surjective_of_equiv (Equiv.refl _)).2 surj, surj⟩

/-- **The matchings for a base of type `X`** (`all:exchange`: the matchings on effective states, each
state a triple).  `Q = H ∩ x H x⁻¹` contains `A` and `x A x⁻¹`; a complete mapping of
`D = Q ⧸ A (x A x⁻¹)`, or of `D × C_{6a}`, gives `6 a` matchings of the states, which are grouped in threes and distributed to
the three members of each state.  The result is `2 a` matchings of `A \ H` covering every `A`-cell of
`H x H` once. -/
theorem state_matchings (H : Subgroup G) [Finite H] [(τ.range.subgroupOf H).Normal]
    (hA : τ.range ≤ H) (x : G) (hx : x⁻¹ ∈ dc H x) (ax : Axis τ H x) (ax' : Axis τ H x⁻¹) (a : ℕ)
    (ha : 0 < a) (tg : Fin (6 * a) → G) (tg_mem : ∀ o, tg o ∈ dc H x)
    (targ : ∀ g ∈ dc H x, ∃! o, g⁻¹ * tg o ∈ H)
    (Q : Subgroup H) (hQ : ∀ h : H, h ∈ Q ↔ x⁻¹ * (h : G) * x ∈ H)
    (M : Subgroup Q) [M.Normal]
    (hM : ∀ g : Q, g ∈ M ↔ ∃ p q, ((g : H) : G) = t τ p * (x * t τ q * x⁻¹))
    (hcm : HasCompleteMapping (Q ⧸ M) ∨
      HasCompleteMapping ((Q ⧸ M) × Multiplicative (ZMod (6 * a)))) :
    ∃ σ : Fin (2 * a) → Equiv.Perm (H ⧸ τ.range.subgroupOf H), Matching τ H x σ := by
  classical
  let N := τ.range.subgroupOf H
  let S := H ⧸ N
  have : NeZero (6 * a) := ⟨by omega⟩
  have tH : ∀ p, t τ p ∈ H := fun p => hA ⟨_, rfl⟩
  have memN : ∀ h : H, h ∈ N ↔ ∃ p, t τ p = (h : G) := fun h => mem_A τ
  have conjA : ∀ (h : H) (p : ZMod 3), ∃ q, (h : G) * t τ p * (h : G)⁻¹ = t τ q := by
    intro h p
    have m : (⟨t τ p, tH p⟩ : H) ∈ N := (memN _).2 ⟨p, rfl⟩
    have := (inferInstance : N.Normal).conj_mem _ m h
    obtain ⟨q, hq⟩ := (memN _).1 this
    exact ⟨q, hq.symm⟩
  have xx : x ∈ dc H x := ⟨1, one_mem _, 1, one_mem _, by group⟩
  have dcH : ∀ (g w : G) (h k : H), w ∈ dc H g → (h : G) * w * k ∈ dc H g := by
    rintro g w h k ⟨h', hh, k', kk, rfl⟩
    exact ⟨h * h', mul_mem h.2 hh, k' * k, mul_mem kk k.2, by group⟩
  -- the second axes
  have xa : ∀ q, x * t τ q * x⁻¹ ∈ H := fun q => by
    have := ax'.mem q
    rwa [inv_inv] at this
  have xc : ∀ p q, Commute (x * t τ p * x⁻¹) (t τ q) := fun p q => by
    have := ax'.comm p q
    rwa [inv_inv] at this
  have xd : ∀ p q, x * t τ p * x⁻¹ = t τ q → p = 0 := fun p q h => by
    refine ax'.dist p q ?_
    rwa [inv_inv]
  -- the subgroup `K = (x⁻¹ A x) A` of the states at the second end
  let K : Subgroup H :=
    { carrier := {k | ∃ p q, (k : G) = x⁻¹ * t τ p * x * t τ q}
      one_mem' := ⟨0, 0, by simp [t_zero]⟩
      mul_mem' := by
        rintro k l ⟨p, q, hk⟩ ⟨p', q', hl⟩
        refine ⟨p + p', q + q', ?_⟩
        have c := ax.comm p' q
        rw [Subgroup.coe_mul, hk, hl, mul_assoc, ← mul_assoc (t τ q), ← c.eq, t_add, t_add]
        simp only [mul_assoc, mul_inv_cancel_left]
      inv_mem' := by
        rintro k ⟨p, q, hk⟩
        refine ⟨-p, -q, ?_⟩
        rw [(ax.comm (-p) (-q)).eq, InvMemClass.coe_inv, hk, t_neg, t_neg]
        group }
  -- the subgroup `K' = A (x A x⁻¹)` of the states at the first end
  let K' : Subgroup H :=
    { carrier := {k | ∃ p q, (k : G) = t τ p * (x * t τ q * x⁻¹)}
      one_mem' := ⟨0, 0, by simp [t_zero]⟩
      mul_mem' := by
        rintro k l ⟨p, q, hk⟩ ⟨p', q', hl⟩
        refine ⟨p + p', q + q', ?_⟩
        have c := xc q p'
        rw [Subgroup.coe_mul, hk, hl, mul_assoc, ← mul_assoc (x * t τ q * x⁻¹), c.eq, t_add, t_add]
        simp only [mul_assoc, inv_mul_cancel_left]
      inv_mem' := by
        rintro k ⟨p, q, hk⟩
        refine ⟨-p, -q, ?_⟩
        rw [← (xc (-q) (-p)).eq, InvMemClass.coe_inv, hk, t_neg, t_neg]
        group }
  have NK : N ≤ K := by
    intro k hk
    obtain ⟨q, hq⟩ := (memN _).1 hk
    exact ⟨0, q, by rw [← hq, t_zero, mul_one, inv_mul_cancel, one_mul]⟩
  have NK' : N ≤ K' := by
    intro k hk
    obtain ⟨q, hq⟩ := (memN _).1 hk
    exact ⟨q, 0, by rw [← hq, t_zero, mul_one, mul_inv_cancel, mul_one]⟩
  -- representatives of the targets
  have rep : ∀ o, ∃ h : H, ∃ k : H, tg o = h * x * k := by
    intro o
    obtain ⟨h, hh, k, hk, e⟩ := tg_mem o
    exact ⟨⟨h, hh⟩, ⟨k, hk⟩, e⟩
  choose ho ko tge using rep
  have hoT : ∀ o, ((ho o : G) * x)⁻¹ * tg o ∈ H := fun o => by
    have e : ((ho o : G) * x)⁻¹ * tg o = ko o := by
      rw [tge o]
      group
    rw [e]
    exact (ko o).2
  have orb : ∀ g ∈ dc H x, ∃! o, g⁻¹ * ((ho o : G) * x) ∈ H := by
    intro g hg
    obtain ⟨o, h, uniq⟩ := targ g hg
    have key : ∀ o, g⁻¹ * ((ho o : G) * x) ∈ H ↔ g⁻¹ * tg o ∈ H := by
      intro o
      have e : g⁻¹ * tg o = (g⁻¹ * ((ho o : G) * x)) * (((ho o : G) * x)⁻¹ * tg o) := by group
      rw [e]
      exact (Subgroup.mul_mem_cancel_right H (hoT o)).symm
    exact ⟨o, (key o).2 h, fun o' h' => uniq o' ((key o').1 h')⟩
  obtain ⟨uu, hu, vv, hv, exi⟩ := hx
  let u : H := ⟨uu, hu⟩
  let hi : Fin (6 * a) → H := fun o => ho o * u⁻¹
  have hiy : ∀ o, (hi o : G) * x⁻¹ = (ho o : G) * x * vv := by
    intro o
    change (ho o : G) * uu⁻¹ * x⁻¹ = _
    rw [exi]
    group
  have ofQ : ∀ g : Q, x⁻¹ * ((g : H) : G) * x ∈ H := fun g => (hQ _).1 g.2
  let xq : Q → H := fun g => ⟨_, ofQ g⟩
  have memL : ∀ (h : H), (h : G) * x ∈ dc H x := fun h => by
    have := dcH x x h 1 xx
    rwa [OneMemClass.coe_one, mul_one] at this
  have memR : ∀ (h : H), (h : G) * x⁻¹ ∈ dc H x := fun h => by
    have := dcH x x⁻¹ h 1 ⟨uu, hu, vv, hv, exi⟩
    rwa [OneMemClass.coe_one, mul_one] at this
  have K'Q : ∀ k ∈ K', k ∈ Q := by
    rintro k ⟨p, q, hk⟩
    refine (hQ k).2 ?_
    have e : x⁻¹ * (k : G) * x = (x⁻¹ * t τ p * x) * t τ q := by
      rw [hk]
      group
    rw [e]
    exact mul_mem (ax.mem p) (tH q)
  -- representatives in `Q` of the elements of `D`
  let dr : Q ⧸ M → Q := fun d => d.out
  have dr_mk : ∀ d, (QuotientGroup.mk (dr d) : Q ⧸ M) = d := fun d => d.out_eq'
  have inM : ∀ g g' : Q, (g : H)⁻¹ * (g' : H) ∈ K' →
      (QuotientGroup.mk g : Q ⧸ M) = QuotientGroup.mk g' := by
    intro g g' h
    refine QuotientGroup.eq.2 ((hM _).2 ?_)
    exact h
  have inK' : ∀ g g' : Q, (QuotientGroup.mk g : Q ⧸ M) = QuotientGroup.mk g' →
      (g : H)⁻¹ * (g' : H) ∈ K' := fun g g' h => (hM _).1 (QuotientGroup.eq.1 h)
  have Qnorm : ∀ (g : Q) (k : H), k ∈ K' → (g : H) * k * (g : H)⁻¹ ∈ K' := by
    intro g k hk
    have : (g : H) * k * (g : H)⁻¹ ∈ Q := mul_mem (mul_mem g.2 (K'Q k hk)) (inv_mem g.2)
    let kq : Q := ⟨k, K'Q k hk⟩
    have m : kq ∈ M := (hM _).2 hk
    exact (hM _).1 ((inferInstance : M.Normal).conj_mem _ m g)
  -- the two parametrizations of the states
  let e1 : Fin (6 * a) × (Q ⧸ M) → H ⧸ K' := fun m => QuotientGroup.mk (ho m.1 * (dr m.2 : H)⁻¹)
  let e2 : Fin (6 * a) × (Q ⧸ M) → H ⧸ K := fun m =>
    QuotientGroup.mk (hi m.1 * (xq (dr m.2))⁻¹)
  have Kconj : ∀ k : H, k ∈ K → ∃ k' ∈ K', (k' : G) = x * k * x⁻¹ := by
    rintro k ⟨p, q, hk⟩
    have m : t τ p * (x * t τ q * x⁻¹) ∈ H := mul_mem (tH p) (xa q)
    refine ⟨⟨_, m⟩, ⟨p, q, rfl⟩, ?_⟩
    rw [hk]
    change t τ p * (x * t τ q * x⁻¹) = _
    group
  have toK : ∀ (k k' : H), k' ∈ K' → (k : G) = x⁻¹ * k' * x → k ∈ K := by
    rintro k k' ⟨p, q, h⟩ e
    refine ⟨p, q, ?_⟩
    rw [e, h]
    group
  -- conjugates inside `Q` of elements representing the same class of `D`
  have conjK : ∀ g g' : Q, (QuotientGroup.mk g : Q ⧸ M) = QuotientGroup.mk g' →
      (g' : H) * (g : H)⁻¹ ∈ K' := by
    intro g g' h
    have := Qnorm g _ (inK' g g' h)
    have e : (g : H) * ((g : H)⁻¹ * (g' : H)) * (g : H)⁻¹ = (g' : H) * (g : H)⁻¹ := by group
    rwa [e] at this
  have uncon : ∀ g g' : Q, (g : H) * (g' : H)⁻¹ ∈ K' →
      (QuotientGroup.mk g : Q ⧸ M) = QuotientGroup.mk g' := by
    intro g g' h
    refine inM _ _ ?_
    have := Qnorm g⁻¹ _ (inv_mem h)
    have e : ((g⁻¹ : Q) : H) * ((g : H) * (g' : H)⁻¹)⁻¹ * ((g⁻¹ : Q) : H)⁻¹ =
        (g : H)⁻¹ * (g' : H) := by
      change (g : H)⁻¹ * _ * ((g : H)⁻¹)⁻¹ = _
      group
    rwa [e] at this
  have e1b : Function.Bijective e1 := by
    constructor
    · rintro ⟨o, d⟩ ⟨o', d'⟩ e
      have k := QuotientGroup.eq.1 e
      change (ho o * (dr d : H)⁻¹)⁻¹ * (ho o' * (dr d' : H)⁻¹) ∈ K' at k
      have oo : o = o' := by
        refine (orb _ (memL (ho o))).unique (by
          rw [inv_mul_cancel]
          exact one_mem _) ?_
        have m : (ho o)⁻¹ * ho o' ∈ Q := by
          have e' : (ho o)⁻¹ * ho o' = (dr d : H)⁻¹ *
              ((ho o * (dr d : H)⁻¹)⁻¹ * (ho o' * (dr d' : H)⁻¹)) * (dr d' : H) := by group
          rw [e']
          exact mul_mem (mul_mem (inv_mem (dr d).2) (K'Q _ k)) (dr d').2
        have e' : ((ho o : G) * x)⁻¹ * ((ho o' : G) * x) = x⁻¹ * (((ho o)⁻¹ * ho o' : H) : G) * x := by
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
          group
        rw [e']
        exact (hQ _).1 m
      subst oo
      have dd : d = d' := by
        rw [← dr_mk d, ← dr_mk d']
        refine uncon _ _ ?_
        have e' : (ho o * (dr d : H)⁻¹)⁻¹ * (ho o * (dr d' : H)⁻¹) =
            (dr d : H) * (dr d' : H)⁻¹ := by group
        rwa [e'] at k
      rw [dd]
    · intro b
      induction b using QuotientGroup.induction_on with
      | _ h =>
        obtain ⟨o, hp, -⟩ := orb _ (memL h)
        have gQ : h⁻¹ * ho o ∈ Q := by
          refine (hQ _).2 ?_
          have e' : x⁻¹ * ((h⁻¹ * ho o : H) : G) * x = ((h : G) * x)⁻¹ * ((ho o : G) * x) := by
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
            group
          rw [e']
          exact hp
        let g : Q := ⟨_, gQ⟩
        refine ⟨(o, QuotientGroup.mk g), QuotientGroup.eq.2 ?_⟩
        change (ho o * (dr (QuotientGroup.mk g) : H)⁻¹)⁻¹ * h ∈ K'
        have k := conjK g (dr (QuotientGroup.mk g)) (dr_mk _).symm
        have e' : (ho o * (dr (QuotientGroup.mk g) : H)⁻¹)⁻¹ * h =
            (dr (QuotientGroup.mk g) : H) * (g : H)⁻¹ := by
          change _ = (dr (QuotientGroup.mk g) : H) * (h⁻¹ * ho o)⁻¹
          group
        rw [e']
        exact k
  have e2val : ∀ (o : Fin (6 * a)) (d : Q ⧸ M),
      ((hi o * (xq (dr d))⁻¹ : H) : G) = (hi o : G) * (x⁻¹ * ((dr d : H) : G)⁻¹ * x) := by
    intro o d
    change (hi o : G) * (x⁻¹ * ((dr d : H) : G) * x)⁻¹ = _
    group
  have tar2 : ∀ (o : Fin (6 * a)) (g : H), g ∈ Q →
      (((hi o : G) * (x⁻¹ * (g : G)⁻¹ * x)) * x⁻¹)⁻¹ * ((ho o : G) * x) ∈ H := by
    intro o g _
    have h1 : (hi o : G) * (x⁻¹ * (g : G)⁻¹ * x) * x⁻¹ = (hi o : G) * x⁻¹ * (g : G)⁻¹ := by group
    have e : (((hi o : G) * (x⁻¹ * (g : G)⁻¹ * x)) * x⁻¹)⁻¹ * ((ho o : G) * x) =
        (g : G) * vv⁻¹ := by
      rw [h1, hiy]
      group
    rw [e]
    exact mul_mem g.2 (inv_mem hv)
  have e2b : Function.Bijective e2 := by
    constructor
    · rintro ⟨o, d⟩ ⟨o', d'⟩ e
      have k := QuotientGroup.eq.1 e
      change (hi o * (xq (dr d))⁻¹)⁻¹ * (hi o' * (xq (dr d'))⁻¹) ∈ K at k
      obtain ⟨k', hk', ek⟩ := Kconj _ k
      have oo : o = o' := by
        refine (orb _ (memR (hi o * (xq (dr d))⁻¹))).unique ?_ ?_
        · rw [e2val]
          exact tar2 o _ (dr d).2
        · have t2 := tar2 o' _ (dr d').2
          rw [← e2val] at t2
          have e' : (((hi o * (xq (dr d))⁻¹ : H) : G) * x⁻¹)⁻¹ * ((ho o' : G) * x) =
              (k' : G) * ((((hi o' * (xq (dr d'))⁻¹ : H) : G) * x⁻¹)⁻¹ * ((ho o' : G) * x)) := by
            rw [ek]
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
            group
          rw [e']
          exact mul_mem k'.2 t2
      subst oo
      have dd : d = d' := by
        rw [← dr_mk d, ← dr_mk d']
        refine uncon _ _ ?_
        have e' : k' = (dr d : H) * (dr d' : H)⁻¹ := by
          refine Subtype.ext ?_
          rw [ek, Subgroup.coe_mul, InvMemClass.coe_inv, e2val, e2val]
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
          group
        rwa [e'] at hk'
      rw [dd]
    · intro b
      induction b using QuotientGroup.induction_on with
      | _ c =>
        obtain ⟨o, hp, -⟩ := orb _ (memR c)
        have gH : x * ((hi o : G)⁻¹ * c)⁻¹ * x⁻¹ ∈ H := by
          have e : x * ((hi o : G)⁻¹ * c)⁻¹ * x⁻¹ =
              (((c : G) * x⁻¹)⁻¹ * ((ho o : G) * x)) * vv := by
            have h1 : (hi o : G) = (ho o : G) * x * vv * x := by
              rw [← hiy, inv_mul_cancel_right]
            rw [h1]
            group
          rw [e]
          exact mul_mem hp hv
        let g : H := ⟨_, gH⟩
        have gQ : g ∈ Q := by
          refine (hQ g).2 ?_
          have e : x⁻¹ * (g : G) * x = (((hi o)⁻¹ * c : H) : G)⁻¹ := by
            change x⁻¹ * (x * ((hi o : G)⁻¹ * c)⁻¹ * x⁻¹) * x = _
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
            group
          rw [e]
          exact inv_mem ((hi o)⁻¹ * c).2
        let gq : Q := ⟨g, gQ⟩
        refine ⟨(o, QuotientGroup.mk gq), QuotientGroup.eq.2 ?_⟩
        change (hi o * (xq (dr (QuotientGroup.mk gq)))⁻¹)⁻¹ * c ∈ K
        refine toK _ _ (conjK gq (dr (QuotientGroup.mk gq)) (dr_mk _).symm) ?_
        rw [Subgroup.coe_mul, InvMemClass.coe_inv, e2val]
        change _ = x⁻¹ * (((dr (QuotientGroup.mk gq) : H) : G) *
          (x * ((hi o : G)⁻¹ * c)⁻¹ * x⁻¹)⁻¹) * x
        group
  -- the cell depends only on the two states
  have absorb : ∀ (b c k : H), k ∈ K' →
      Same τ ((b : G) * x * (c : G)⁻¹) ((b : G) * k * x * (c : G)⁻¹) := by
    rintro b c k ⟨p, q, hk⟩
    obtain ⟨p', hp'⟩ := conjA b p
    obtain ⟨q', hq'⟩ := conjA c q
    refine ⟨p', -q', ?_⟩
    rw [t_neg, inv_inv, ← hp', ← hq', hk]
    group
  have states : ∀ (b b' c c' : H), (QuotientGroup.mk b : H ⧸ K') = QuotientGroup.mk b' →
      (QuotientGroup.mk c : H ⧸ K) = QuotientGroup.mk c' →
      Same τ ((b : G) * x * (c : G)⁻¹) ((b' : G) * x * (c' : G)⁻¹) := by
    intro b b' c c' hb hc
    have k1 := QuotientGroup.eq.1 hb
    have k2 := QuotientGroup.eq.1 hc
    have s1 := absorb b c _ k1
    have e1' : (b : G) * ((b⁻¹ * b' : H) : G) = b' := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_inv_cancel_left]
    rw [e1'] at s1
    obtain ⟨k', hk', ek⟩ := Kconj _ (inv_mem k2)
    have s2 := absorb b' c k' hk'
    have e2' : (b' : G) * k' * x * (c : G)⁻¹ = (b' : G) * x * (c' : G)⁻¹ := by
      rw [ek]
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      group
    rw [e2'] at s2
    exact s1.trans τ s2
  -- the three members of the states
  have members : ∀ (L : Subgroup H), N ≤ L → ∀ κ : ZMod 3 → H, (∀ p, κ p ∈ L) →
      (∀ k ∈ L, ∃ p, (κ p)⁻¹ * k ∈ N) → (∀ p p', (κ p)⁻¹ * κ p' ∈ N → p = p') →
      ∃ E : Fin 3 × (H ⧸ L) ≃ S, ∀ j θ, (QuotientGroup.mk (E (j, θ)).out : H ⧸ L) = θ := by
    intro L NL κ κL κs κi
    let pr : S → H ⧸ L := fun b => QuotientGroup.mk b.out
    have prmk : ∀ h : H, pr (QuotientGroup.mk h) = QuotientGroup.mk h := by
      intro h
      obtain ⟨n', hn'⟩ := QuotientGroup.mk_out_eq_mul N h
      refine (QuotientGroup.eq.2 ?_).symm
      rw [hn', inv_mul_cancel_left]
      exact NL n'.2
    have fib : ∀ θ : H ⧸ L, Nonempty (Fin 3 ≃ {b : S // pr b = θ}) := by
      intro θ
      let f : ZMod 3 → {b : S // pr b = θ} := fun p => ⟨QuotientGroup.mk (θ.out * κ p), by
        rw [prmk]
        refine Eq.trans ?_ θ.out_eq'
        refine (QuotientGroup.eq.2 ?_).symm
        rw [inv_mul_cancel_left]
        exact κL p⟩
      have hf : Function.Bijective f := by
        constructor
        · intro p p' e
          have := QuotientGroup.eq.1 (congrArg Subtype.val e)
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
          exact κi _ _ this
        · rintro ⟨b, hb⟩
          have : (QuotientGroup.mk θ.out : H ⧸ L) = QuotientGroup.mk b.out :=
            (θ.out_eq').trans hb.symm
          obtain ⟨p, hp⟩ := κs _ (QuotientGroup.eq.1 this)
          refine ⟨p, Subtype.ext ?_⟩
          change (QuotientGroup.mk (θ.out * κ p) : S) = b
          refine Eq.trans ?_ b.out_eq'
          refine QuotientGroup.eq.2 ?_
          rwa [mul_inv_rev, mul_assoc]
      exact ⟨Equiv.ofBijective f hf⟩
    let φ : ∀ θ, Fin 3 ≃ {b : S // pr b = θ} := fun θ => Classical.choice (fib θ)
    let E : Fin 3 × (H ⧸ L) ≃ S := (Equiv.prodComm _ _).trans
      ((Equiv.sigmaEquivProd _ _).symm.trans
        ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv pr)))
    exact ⟨E, fun j θ => (φ θ j).2⟩
  have inN : ∀ (k : H) (q : ZMod 3), t τ q = (k : G) → k ∈ N := fun k q h => (memN k).2 ⟨q, h⟩
  obtain ⟨E1, hE1⟩ := members K' NK' (fun p => ⟨_, xa p⟩) (fun p => ⟨0, p, by simp [t_zero]⟩)
    (by
      rintro k ⟨p, q, hk⟩
      refine ⟨q, inN _ p ?_⟩
      change t τ p = (x * t τ q * x⁻¹)⁻¹ * (k : G)
      rw [hk, ← (xc q p).eq, inv_mul_cancel_left])
    (by
      intro p p' h
      obtain ⟨q, hq⟩ := (memN _).1 h
      have : x * t τ (-p + p') * x⁻¹ = t τ q := by
        rw [hq]
        change _ = (x * t τ p * x⁻¹)⁻¹ * (x * t τ p' * x⁻¹)
        rw [t_add, t_neg]
        group
      have := xd _ _ this
      linear_combination -this)
  obtain ⟨E2, hE2⟩ := members K NK (fun p => ⟨_, ax.mem p⟩) (fun p => ⟨p, 0, by simp [t_zero]⟩)
    (by
      rintro k ⟨p, q, hk⟩
      refine ⟨p, inN _ q ?_⟩
      change t τ q = (x⁻¹ * t τ p * x)⁻¹ * (k : G)
      rw [hk, inv_mul_cancel_left])
    (by
      intro p p' h
      obtain ⟨q, hq⟩ := (memN _).1 h
      have : x⁻¹ * t τ (-p + p') * x = t τ q := by
        rw [hq]
        change _ = (x⁻¹ * t τ p * x)⁻¹ * (x⁻¹ * t τ p' * x)
        rw [t_add, t_neg]
        group
      have := ax.dist _ _ this
      linear_combination -this)
  -- the matchings
  obtain ⟨ρ, hρ⟩ := orbital_matchings (Q ⧸ M) (6 * a) hcm
  let F1 := Equiv.ofBijective e1 e1b
  let F2 := Equiv.ofBijective e2 e2b
  let idx : Fin (2 * a) × Fin 3 ≃ Fin (6 * a) :=
    finProdFinEquiv.trans (finCongr (by omega))
  let τs : Fin (2 * a) → Fin 3 × (H ⧸ K') ≃ Fin 3 × (H ⧸ K) := fun m =>
    { toFun := fun z => (z.1, F2 (ρ (idx (m, z.1)) (F1.symm z.2)))
      invFun := fun z => (z.1, F1 ((ρ (idx (m, z.1))).symm (F2.symm z.2)))
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  let σ : Fin (2 * a) → Equiv.Perm S := fun m => E1.symm.trans ((τs m).trans E2)
  have σe : ∀ m j o d, σ m (E1 (j, e1 (o, d))) = E2 (j, e2 (ρ (idx (m, j)) (o, d))) := by
    intro m j o d
    have h1 : F1.symm (e1 (o, d)) = (o, d) := F1.symm_apply_apply (o, d)
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
    change E2 (j, F2 (ρ (idx (m, j)) (F1.symm (e1 (o, d))))) = _
    rw [h1]
    rfl
  -- the element of a pair of states
  let z : Q ⧸ M → Q ⧸ M → H := fun d d' => (dr d : H)⁻¹ * (dr d' : H)
  have zQ : ∀ d d', z d d' ∈ Q := fun d d' => mul_mem (inv_mem (dr d).2) (dr d').2
  let w0 : Fin (6 * a) → Q ⧸ M → Fin (6 * a) → Q ⧸ M → G := fun o d o' d' =>
    (ho o : G) * z d d' * x * (hi o' : G)⁻¹
  have shape : ∀ (m : Fin (2 * a)) (j : Fin 3) (o : Fin (6 * a)) (d : Q ⧸ M),
      Same τ (w0 o d (ρ (idx (m, j)) (o, d)).1 (ρ (idx (m, j)) (o, d)).2)
        (((E1 (j, e1 (o, d))).out : G) * x * ((σ m (E1 (j, e1 (o, d)))).out : G)⁻¹) := by
    intro m j o d
    have b1 := hE1 j (e1 (o, d))
    have c1 := hE2 j (e2 (ρ (idx (m, j)) (o, d)))
    rw [σe]
    generalize ρ (idx (m, j)) (o, d) = q at c1 ⊢
    obtain ⟨o', d'⟩ := q
    have := states (ho o * (dr d : H)⁻¹) (E1 (j, e1 (o, d))).out
      (hi o' * (xq (dr d'))⁻¹) (E2 (j, e2 (o', d'))).out b1.symm c1.symm
    have e : ((ho o * (dr d : H)⁻¹ : H) : G) * x * (((hi o' * (xq (dr d'))⁻¹ : H)) : G)⁻¹ =
        w0 o d o' d' := by
      rw [e2val]
      simp only [w0, z, Subgroup.coe_mul, InvMemClass.coe_inv]
      group
    rwa [e] at this
  -- the two targets of such an element
  have ends : ∀ o d o' d', w0 o d o' d' ∈ dc H x ∧ (w0 o d o' d')⁻¹ ∈ dc H x ∧
      (w0 o d o' d')⁻¹ * ((ho o : G) * x) ∈ H ∧ ((w0 o d o' d')⁻¹)⁻¹ * ((ho o' : G) * x) ∈ H := by
    intro o d o' d'
    have zx : x⁻¹ * (z d d' : G) * x ∈ H := (hQ _).1 (zQ d d')
    have m1 : w0 o d o' d' ∈ dc H x := by
      have := dcH x x (ho o * z d d') (hi o')⁻¹ xx
      simpa only [Subgroup.coe_mul, InvMemClass.coe_inv] using this
    have m2 : (w0 o d o' d')⁻¹ ∈ dc H x := by
      have := dcH x x⁻¹ (hi o') (ho o * z d d')⁻¹ ⟨uu, hu, vv, hv, exi⟩
      simpa only [w0, Subgroup.coe_mul, InvMemClass.coe_inv, mul_inv_rev, inv_inv,
        mul_assoc] using this
    refine ⟨m1, m2, ?_, ?_⟩
    · have e : (w0 o d o' d')⁻¹ * ((ho o : G) * x) =
          (hi o' : G) * (x⁻¹ * (z d d' : G)⁻¹ * x) := by
        simp only [w0]
        group
      rw [e]
      refine mul_mem (hi o').2 ?_
      have := inv_mem zx
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using this
    · have e : ((w0 o d o' d')⁻¹)⁻¹ * ((ho o' : G) * x) = (ho o : G) * z d d' * vv⁻¹ := by
        have h1 : (hi o' : G)⁻¹ * (ho o' : G) * x = x⁻¹ * vv⁻¹ := by
          have h2 : (hi o' : G) = (ho o' : G) * x * vv * x := by
            rw [← hiy, inv_mul_cancel_right]
          rw [h2]
          group
        have h3 : ((w0 o d o' d')⁻¹)⁻¹ * ((ho o' : G) * x) =
            (ho o : G) * z d d' * x * ((hi o' : G)⁻¹ * (ho o' : G) * x) := by
          simp only [w0, inv_inv, mul_assoc]
        rw [h3, h1]
        group
      rw [e]
      exact mul_mem (mul_mem (ho o).2 (z d d').2) (inv_mem hv)
  have fixedT : ∀ (w w' : G) (o : Fin (6 * a)), Same τ w w' → w⁻¹ * ((ho o : G) * x) ∈ H →
      w'⁻¹ * ((ho o : G) * x) ∈ H := by
    rintro w w' o ⟨p, q, e⟩ h
    have e' : w'⁻¹ * ((ho o : G) * x) = t τ q * (w⁻¹ * ((ho o : G) * x)) *
        (((ho o : G) * x)⁻¹ * t τ (-p) * ((ho o : G) * x)) := by
      rw [e, t_neg]
      group
    have fix : ((ho o : G) * x)⁻¹ * t τ (-p) * ((ho o : G) * x) ∈ H := by
      obtain ⟨p', hp'⟩ := conjA (ho o)⁻¹ (-p)
      rw [InvMemClass.coe_inv, inv_inv] at hp'
      have : ((ho o : G) * x)⁻¹ * t τ (-p) * ((ho o : G) * x) = x⁻¹ * t τ p' * x := by
        rw [← hp']
        group
      rw [this]
      exact ax.mem p'
    rw [e']
    exact mul_mem (mul_mem (tH q) h) fix
  -- every cell
  have cover : ∀ w ∈ dc H x, ∃ o o' e, ∀ d d', d⁻¹ * d' = e → Same τ (w0 o d o' d') w := by
    rintro w ⟨α, hα, β, hβ, rfl⟩
    let αα : H := ⟨α, hα⟩
    let ββ : H := ⟨β⁻¹, inv_mem hβ⟩
    obtain ⟨⟨o', d₂⟩, e'⟩ := e2b.2 (QuotientGroup.mk ββ)
    have k := QuotientGroup.eq.1 e'
    change (hi o' * (xq (dr d₂))⁻¹)⁻¹ * ββ ∈ K at k
    obtain ⟨k', hk', ek⟩ := Kconj _ (inv_mem k)
    obtain ⟨⟨o, dk⟩, e⟩ := e1b.2 (QuotientGroup.mk (αα * k' * (dr d₂ : H)))
    have k1 := QuotientGroup.eq.1 e
    change (ho o * (dr dk : H)⁻¹)⁻¹ * (αα * k' * (dr d₂ : H)) ∈ K' at k1
    refine ⟨o, o', dk⁻¹, fun d d' hd => ?_⟩
    have rz : (QuotientGroup.mk (⟨z d d', zQ d d'⟩ : Q) : Q ⧸ M) = QuotientGroup.mk (dr dk)⁻¹ := by
      have h1 : (⟨z d d', zQ d d'⟩ : Q) = (dr d)⁻¹ * dr d' := rfl
      rw [h1, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv, dr_mk, dr_mk, dr_mk]
      exact hd
    have kz := conjK _ _ rz
    change ((dr dk : H))⁻¹ * (z d d')⁻¹ ∈ K' at kz
    have s1 := absorb (ho o * z d d') (hi o') (((z d d')⁻¹ * (dr dk : H)⁻¹)) (by
      have := Qnorm ⟨_, inv_mem (zQ d d')⟩ _ (Qnorm (dr dk) _ kz)
      have e3 : (z d d')⁻¹ * ((dr dk : H) * ((dr dk : H)⁻¹ * (z d d')⁻¹) * (dr dk : H)⁻¹) *
          ((z d d')⁻¹)⁻¹ = (z d d')⁻¹ * ((z d d')⁻¹ * (dr dk : H)⁻¹) * z d d' := by group
      have := Qnorm ⟨_, zQ d d'⟩ _ this
      have e4 : z d d' * ((z d d')⁻¹ * ((dr dk : H) * ((dr dk : H)⁻¹ * (z d d')⁻¹) * (dr dk : H)⁻¹) *
          ((z d d')⁻¹)⁻¹) * (z d d')⁻¹ = (z d d')⁻¹ * (dr dk : H)⁻¹ := by group
      exact e4 ▸ this)
    have s2 := absorb (ho o * (dr dk : H)⁻¹) (hi o') _ k1
    have s3 := s1.trans τ (by
      have e5 : ((ho o * z d d' : H) : G) * (((z d d')⁻¹ * (dr dk : H)⁻¹ : H) : G) * x * (hi o' : G)⁻¹ =
          ((ho o * (dr dk : H)⁻¹ : H) : G) * x * (hi o' : G)⁻¹ := by
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
        group
      rw [e5]
      exact s2)
    have e6 : ((ho o * (dr dk : H)⁻¹ : H) : G) *
        (((ho o * (dr dk : H)⁻¹)⁻¹ * (αα * k' * (dr d₂ : H)) : H) : G) * x * (hi o' : G)⁻¹ =
          α * x * β := by
      have hb : β = (((hi o' * (xq (dr d₂))⁻¹)⁻¹ * ββ : H) : G)⁻¹ *
          (((hi o' * (xq (dr d₂))⁻¹ : H)) : G)⁻¹ := by
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_inv_rev, inv_inv, ββ]
        group
      have ek' : (((hi o' * (xq (dr d₂))⁻¹)⁻¹ * ββ : H) : G)⁻¹ = x⁻¹ * (k' : G) * x := by
        rw [ek, InvMemClass.coe_inv]
        group
      conv_rhs => rw [hb, ek', e2val]
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, αα]
      group
    rw [e6] at s3
    have e7 : w0 o d o' d' = ((ho o * z d d' : H) : G) * x * (hi o' : G)⁻¹ := by
      simp only [w0, Subgroup.coe_mul]
    rw [e7]
    exact s3
  have inj : ∀ o d o' d' o₁ d₁ o₁' d₁', Same τ (w0 o d o' d') (w0 o₁ d₁ o₁' d₁') →
      o = o₁ ∧ o' = o₁' ∧ d⁻¹ * d' = d₁⁻¹ * d₁' := by
    intro o d o' d' o₁ d₁ o₁' d₁' h
    obtain ⟨n1, n2, t1, t2⟩ := ends o d o' d'
    obtain ⟨n1', n2', t1', t2'⟩ := ends o₁ d₁ o₁' d₁'
    have oo : o = o₁ := (orb _ n1').unique (fixedT _ _ o h t1) t1'
    have oo' : o' = o₁' := by
      have := fixedT _ _ o' (Same.inv τ h) t2
      exact (orb _ n2').unique this t2'
    subst oo oo'
    refine ⟨rfl, rfl, ?_⟩
    obtain ⟨p, q, e⟩ := h
    obtain ⟨q1, hq1⟩ := conjA (hi o')⁻¹ q
    rw [InvMemClass.coe_inv, inv_inv] at hq1
    obtain ⟨p1, hp1⟩ := conjA (ho o)⁻¹ p
    rw [InvMemClass.coe_inv, inv_inv] at hp1
    have e' : (z d₁ d₁' : G) = t τ p1 * z d d' * (x * t τ (-q1) * x⁻¹) := by
      have h1 : (ho o : G) * z d₁ d₁' * x = t τ p * ((ho o : G) * z d d' * x) * (t τ q1)⁻¹ := by
        have h2 := congrArg (· * (hi o' : G)) e
        simp only [w0, inv_mul_cancel_right] at h2
        rw [h2, ← hq1]
        group
      have h3 : (z d₁ d₁' : G) =
          (ho o : G)⁻¹ * (t τ p * ((ho o : G) * z d d' * x) * (t τ q1)⁻¹) * x⁻¹ := by
        rw [← h1]
        group
      rw [h3, ← hp1, t_neg]
      group
    have zz : (QuotientGroup.mk (⟨z d d', zQ d d'⟩ : Q) : Q ⧸ M) =
        QuotientGroup.mk ⟨z d₁ d₁', zQ d₁ d₁'⟩ := by
      refine inM _ _ ?_
      obtain ⟨p2, hp2⟩ := conjA (z d d')⁻¹ p1
      rw [InvMemClass.coe_inv, inv_inv] at hp2
      refine ⟨p2, -q1, ?_⟩
      change (z d d' : G)⁻¹ * (z d₁ d₁' : G) = _
      rw [e', ← hp2]
      group
    have val : ∀ d d', (QuotientGroup.mk (⟨z d d', zQ d d'⟩ : Q) : Q ⧸ M) = d⁻¹ * d' := by
      intro d d'
      have h1 : (⟨z d d', zQ d d'⟩ : Q) = (dr d)⁻¹ * dr d' := rfl
      rw [h1, QuotientGroup.mk_mul, QuotientGroup.mk_inv, dr_mk, dr_mk]
    rwa [val, val] at zz
  refine ⟨σ, fun w hw => ?_⟩
  obtain ⟨o, o', e, h⟩ := cover w hw
  obtain ⟨⟨n, o₀, d⟩, hn⟩ := hρ.2 (o, o', e)
  simp only [Prod.mk.injEq] at hn
  obtain ⟨rfl, h2, h3⟩ := hn
  obtain ⟨⟨m, j⟩, rfl⟩ := idx.surjective n
  have hh := h d (ρ (idx (m, j)) (o₀, d)).2 h3
  rw [← h2] at hh
  refine ⟨(m, E1 (j, e1 (o₀, d))), ?_, ?_⟩
  · have s1 := Same.symm τ (shape m j o₀ d)
    exact Same.trans τ s1 hh
  rintro ⟨m', b'⟩ h'
  obtain ⟨⟨j', θ⟩, rfl⟩ := E1.surjective b'
  obtain ⟨⟨o₁, d₁⟩, rfl⟩ := e1b.2 θ
  obtain ⟨ho', hoo, hd⟩ := inj _ _ _ _ _ _ _ _
    (((shape m' j' o₁ d₁).trans τ h').trans τ (Same.symm τ hh))
  have key : (idx (m', j'), o₁, d₁) = (idx (m, j), o₀, d) := by
    refine hρ.1 ?_
    exact Prod.ext ho' (Prod.ext hoo hd)
  simp only [Prod.mk.injEq] at key
  obtain ⟨hm, rfl, rfl⟩ := key
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (idx.injective hm)
  rfl

/-- The two directions of a matched pair may be taken on the same chosen targets: for a self-paired
`H g H`, relations of type `g` which hold from every `o` can be chosen with opposite `A`-shifts. -/
theorem symmetric_relation (H : Subgroup G) (g : G) (hg : g⁻¹ ∈ dc H g) {n : ℕ} (η : ZMod n → G)
    (μ : Equiv.Perm (ZMod n)) (hμ : ∀ o, μ (μ o) = o) (κ : ZMod n → Bool) (hκ : ∀ o, κ (μ o) = !κ o)
    (rel : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * g = t τ p * η (μ o) * k) :
    ∃ (P : ZMod n → ZMod 3) (h k : ZMod n → H),
      (∀ o, η o * h o * g = t τ (P o) * η (μ o) * k o) ∧ ∀ o, P (μ o) = -P o := by
  classical
  choose p h k e using rel
  obtain ⟨h1, m1, k1, m2, eg⟩ := hg
  let a : H := ⟨h1, m1⟩
  let b : H := ⟨k1, m2⟩
  refine ⟨fun o => if κ o then p o else -p (μ o),
    fun o => if κ o then h o else k (μ o) * a,
    fun o => if κ o then k o else h (μ o) * b⁻¹, fun o => ?_, fun o => ?_⟩
  · dsimp only
    split
    · exact e o
    · have e' := e (μ o)
      rw [hμ] at e'
      have key : t τ (-p (μ o)) * η (μ o) * (h (μ o) : G) = η o * (k (μ o) : G) * g⁻¹ := by
        have e2 : η (μ o) * (h (μ o) : G) = t τ (p (μ o)) * η o * (k (μ o) : G) * g⁻¹ := by
          rw [← e', mul_inv_cancel_right]
        rw [mul_assoc, e2, t_neg]
        group
      rw [Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv, ← mul_assoc (t τ _ * _), key, eg]
      change η o * ((k (μ o) : G) * h1) * g = η o * (k (μ o) : G) * (h1 * g * k1) * k1⁻¹
      group
  · dsimp only
    rw [hκ, hμ]
    cases κ o <;> simp

/-- **The list of `all:exchange`**, from the matchings given as data. -/
theorem exchange_list_of_matchings (hτ : Function.Injective τ) (H : Subgroup G) [Finite H]
    [(τ.range.subgroupOf H).Normal] (hA : τ.range ≤ H) (x y : G) (a n : ℕ) (han : 2 * a + 2 ≤ n)
    (hx : x⁻¹ ∈ dc H x) (hy : y⁻¹ ∈ dc H y) (axx : Axis τ H x) (axz : Axis τ H (x * y))
    (α : Fin a × Fin 3 → H)
    (memX : ∀ i, (α i : G) * x ∈ dc H x) (memZ : ∀ i, (α i : G) * (x * y) ∈ dc H x)
    (targX : ∀ g ∈ dc H x, ∃! m : (Fin a × Fin 3) × Bool,
      g⁻¹ * ((α m.1 : G) * cond m.2 (x * y) x) ∈ H)
    (η : ZMod n → G) (memY : ∀ o, η o ∈ dc H y)
    (targY : ∀ g ∈ dc H y, ∃! m : ZMod 3 × ZMod n, g⁻¹ * (t τ m.1 * η m.2) ∈ H)
    (π : ZMod n → Equiv.Perm (H ⧸ τ.range.subgroupOf H)) (hπ : Matching τ H y π)
    (rev : ∀ (i : Fin a) (b : H ⧸ τ.range.subgroupOf H), ∃ b' : H ⧸ τ.range.subgroupOf H,
      Same τ ((b'.out : G) * y * ((π (Exchange.step n i true) b').out : G)⁻¹)
        ((b.out : G) * y * ((π (Exchange.step n i false) b).out : G)⁻¹)⁻¹)
    (σ : Fin (2 * a) → Equiv.Perm (H ⧸ τ.range.subgroupOf H)) (hσ : Matching τ H x σ)
    (μ : Equiv.Perm (ZMod n)) (hμ : ∀ o, μ (μ o) = o) (κ : ZMod n → Bool) (hκ : ∀ o, κ (μ o) = !κ o)
    (relX : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * x = t τ p * η (μ o) * k)
    (relY : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * y = t τ p * η (μ o) * k) :
    CircleList τ (dc H x ∪ dc H y) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let N := τ.range.subgroupOf H
  let S := H ⧸ N
  have tH : ∀ p, t τ p ∈ H := fun p => hA ⟨_, rfl⟩
  have conjA : ∀ (h : H) (p : ZMod 3), ∃ q, (h : G)⁻¹ * t τ p * h = t τ q := by
    intro h p
    have m : (⟨t τ p, tH p⟩ : H) ∈ N := ⟨_, rfl⟩
    have := (inferInstance : N.Normal).conj_mem _ m h⁻¹
    rw [inv_inv] at this
    obtain ⟨q, hq⟩ := (mem_A τ).1 this
    exact ⟨q, hq.symm⟩
  have out_mk : ∀ h : H, ∃ p, ((QuotientGroup.mk h : S).out : G) = h * t τ p := by
    intro h
    obtain ⟨n', hn'⟩ := QuotientGroup.mk_out_eq_mul N h
    obtain ⟨p, hp⟩ := (mem_A τ).1 n'.2
    exact ⟨p, by rw [hn', Subgroup.coe_mul, hp]; rfl⟩
  have mk_eq : ∀ (b b' : H) (p : ZMod 3), (b' : G) = b * t τ p →
      (QuotientGroup.mk b : S) = QuotientGroup.mk b' := by
    intro b b' p h
    refine QuotientGroup.eq.2 ((mem_A τ).2 ⟨p, ?_⟩)
    change t τ p = (b : G)⁻¹ * b'
    rw [h, inv_mul_cancel_left]
  -- the second axes
  let base : Bool → G := fun s => cond s (x * y) x
  have ax : ∀ s, Axis τ H (base s) := fun s => by
    cases s
    exacts [axx, axz]
  let K : Bool → Subgroup H := fun s =>
    { carrier := {k | ∃ p q, (k : G) = (base s)⁻¹ * t τ p * base s * t τ q}
      one_mem' := ⟨0, 0, by simp [t_zero]⟩
      mul_mem' := by
        rintro k l ⟨p, q, hk⟩ ⟨p', q', hl⟩
        refine ⟨p + p', q + q', ?_⟩
        have c := (ax s).comm p' q
        rw [Subgroup.coe_mul, hk, hl, mul_assoc, ← mul_assoc (t τ q), ← c.eq, t_add, t_add]
        simp only [mul_assoc, mul_inv_cancel_left]
      inv_mem' := by
        rintro k ⟨p, q, hk⟩
        refine ⟨-p, -q, ?_⟩
        have c := (ax s).comm (-p) (-q)
        rw [c.eq, InvMemClass.coe_inv, hk, t_neg, t_neg]
        group }
  have axisK : ∀ (s : Bool) (p : ZMod 3), (⟨_, (ax s).mem p⟩ : H) ∈ K s := fun s p =>
    ⟨p, 0, by simp [t_zero]⟩
  have AK : ∀ s, N ≤ K s := by
    intro s k hk
    obtain ⟨q, hq⟩ := (mem_A τ).1 hk
    exact ⟨0, q, by
      change t τ q = (k : G) at hq
      rw [← hq, t_zero, mul_one, inv_mul_cancel, one_mul]⟩
  -- targets
  let tg : (Fin a × Fin 3) × Bool → G := fun m => (α m.1 : G) * base m.2
  have tg_mem : ∀ m, tg m ∈ dc H x := by
    rintro ⟨i, s⟩
    cases s
    exacts [memX i, memZ i]
  have tg_axis : ∀ m p, ∃ q, (tg m)⁻¹ * t τ p * tg m = (base m.2)⁻¹ * t τ q * base m.2 := by
    intro m p
    obtain ⟨q, hq⟩ := conjA (α m.1) p
    refine ⟨q, ?_⟩
    rw [← hq]
    simp only [tg, mul_inv_rev, mul_assoc]
  have tg_in : ∀ m p, (tg m)⁻¹ * t τ p * tg m ∈ H := by
    intro m p
    obtain ⟨q, hq⟩ := tg_axis m p
    rw [hq]
    exact (ax _).mem q
  -- the cells
  let C := ((m : (Fin a × Fin 3) × Bool) × (H ⧸ K m.2)) ⊕ (ZMod n × S)
  let ref : C → G := Sum.elim (fun c => tg c.1 * (c.2.out : G)⁻¹)
    (fun c => η c.1 * (c.2.out : G)⁻¹)
  -- an element `target * s⁻¹` lies in the cell of `s`
  have cellX : ∀ (m : (Fin a × Fin 3) × Bool) (s : H), ∃ p q,
      tg m * (s : G)⁻¹ = el τ ref (.inl ⟨m, QuotientGroup.mk s⟩) p q := by
    intro m s
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K m.2) s
    obtain ⟨p, q, hpq⟩ := k.2
    -- `s = out * k⁻¹`
    obtain ⟨p', hp'⟩ : ∃ p', (tg m)⁻¹ * t τ p' * tg m = (base m.2)⁻¹ * t τ p * base m.2 := by
      obtain ⟨p', h'⟩ : ∃ p', (α m.1 : G)⁻¹ * t τ p' * α m.1 = t τ p := by
        obtain ⟨p', h'⟩ := conjA (α m.1)⁻¹ p
        rw [InvMemClass.coe_inv, inv_inv] at h'
        exact ⟨p', by rw [← h']; group⟩
      refine ⟨p', ?_⟩
      rw [← h']
      simp only [tg, mul_inv_rev, mul_assoc]
    let o : H := (QuotientGroup.mk s : H ⧸ K m.2).out
    obtain ⟨q', hq'⟩ := conjA o⁻¹ q
    rw [InvMemClass.coe_inv, inv_inv] at hq'
    refine ⟨p', -q', ?_⟩
    have es : (s : G)⁻¹ = (k : H) * ((o : H) : G)⁻¹ := by
      have : (o : G) = s * (k : H) := congrArg Subtype.val hk
      rw [this]
      group
    change tg m * (s : G)⁻¹ = t τ p' * (tg m * (o : G)⁻¹) * (t τ (-q'))⁻¹
    rw [es, t_neg, inv_inv, ← hq', hpq, ← hp']
    group
  -- an element `η o * h` lies in the cell of `h⁻¹`, with left shift zero
  have cellY : ∀ (o : ZMod n) (h : H), ∃ q,
      η o * (h : G) = el τ ref (.inr (o, QuotientGroup.mk h⁻¹)) 0 q := by
    intro o h
    obtain ⟨p, hp⟩ := out_mk h⁻¹
    obtain ⟨q, hq⟩ := conjA h p
    refine ⟨-q, ?_⟩
    change η o * (h : G) = t τ 0 * (η o * (((QuotientGroup.mk h⁻¹ : S).out : H) : G)⁻¹) * (t τ (-q))⁻¹
    rw [hp, InvMemClass.coe_inv, t_zero, t_neg, inv_inv, ← hq]
    group
  have dcH : ∀ (g w : G) (h k : H), w ∈ dc H g → (h : G) * w * k ∈ dc H g := by
    rintro g w h k ⟨h', hh, k', kk, rfl⟩
    exact ⟨h * h', mul_mem h.2 hh, k' * k, mul_mem kk k.2, by group⟩
  -- the two double cosets are disjoint
  have disj : ∀ g ∈ dc H x, g ∉ dc H y := by
    intro g gx gy
    obtain ⟨m, hm, -⟩ := targX g gx
    have fx : ∀ p, g⁻¹ * t τ p * g ∈ H := by
      intro p
      have e : g⁻¹ * t τ p * g = (g⁻¹ * tg m) * ((tg m)⁻¹ * t τ p * tg m) * (g⁻¹ * tg m)⁻¹ := by
        group
      rw [e]
      exact mul_mem (mul_mem hm (tg_in m p)) (inv_mem hm)
    obtain ⟨c, hc, uniq⟩ := targY g gy
    have h1 : g⁻¹ * (t τ (1 + c.1) * η c.2) ∈ H := by
      have e : g⁻¹ * (t τ (1 + c.1) * η c.2) = (g⁻¹ * t τ 1 * g) * (g⁻¹ * (t τ c.1 * η c.2)) := by
        rw [t_add]
        group
      rw [e]
      exact mul_mem (fx 1) hc
    have := congrArg Prod.fst (uniq (1 + c.1, c.2) h1)
    exact one_ne_zero (show (1 : ZMod 3) = 0 by
      have h2 : 1 + c.1 = c.1 := this
      linear_combination h2)
  have tmem : ∀ (g : G) (p q : ZMod 3) (w : G), w ∈ dc H g → t τ p * w * (t τ q)⁻¹ ∈ dc H g := by
    intro g p q w hw
    exact dcH g w ⟨_, tH p⟩ ⟨_, inv_mem (tH q)⟩ hw
  have refX : ∀ c : (m : (Fin a × Fin 3) × Bool) × (H ⧸ K m.2), ref (.inl c) ∈ dc H x := fun c => by
    have := dcH x (tg c.1) 1 c.2.out⁻¹ (tg_mem c.1)
    rwa [OneMemClass.coe_one, one_mul] at this
  have refY : ∀ c : ZMod n × S, ref (.inr c) ∈ dc H y := fun c => by
    have := dcH y (η c.1) 1 c.2.out⁻¹ (memY c.1)
    rwa [OneMemClass.coe_one, one_mul] at this
  have sector : Sector τ ref (dc H x ∪ dc H y) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨c | c, p, q⟩ -
      · exact Or.inl (tmem x p q _ (refX c))
      · exact Or.inr (tmem y p q _ (refY c))
    · rintro ⟨c, p, q⟩ - ⟨c', p', q'⟩ - h
      change t τ p * ref c * (t τ q)⁻¹ = t τ p' * ref c' * (t τ q')⁻¹ at h
      rcases c with ⟨m, θ⟩ | ⟨o, b⟩ <;> rcases c' with ⟨m', θ'⟩ | ⟨o', b'⟩
      · -- two cells of `X`
        have target : ∀ (m : (Fin a × Fin 3) × Bool) (θ : H ⧸ K m.2) (p q : ZMod 3),
            (t τ p * ref (.inl ⟨m, θ⟩) * (t τ q)⁻¹)⁻¹ * tg m ∈ H := by
          intro m θ p q
          have e : (t τ p * ref (.inl ⟨m, θ⟩) * (t τ q)⁻¹)⁻¹ * tg m =
              t τ q * (θ.out : G) * ((tg m)⁻¹ * t τ (-p) * tg m) := by
            change (t τ p * (tg m * (θ.out : G)⁻¹) * (t τ q)⁻¹)⁻¹ * tg m = _
            rw [t_neg]
            group
          rw [e]
          exact mul_mem (mul_mem (tH q) θ.out.2) (tg_in m _)
        have mm : m = m' := by
          have g1 := tmem x p q _ (refX ⟨m, θ⟩)
          refine (targX _ g1).unique (target m θ p q) ?_
          rw [h]
          exact target m' θ' p' q'
        subst mm
        obtain ⟨p1, hp1⟩ := tg_axis m p
        obtain ⟨p2, hp2⟩ := tg_axis m p'
        obtain ⟨q1, hq1⟩ := conjA θ.out q
        obtain ⟨q2, hq2⟩ := conjA θ'.out q'
        have norm : ∀ (p p1 q q1 : ZMod 3) (s : H),
            (tg m)⁻¹ * t τ p * tg m = (base m.2)⁻¹ * t τ p1 * base m.2 →
            (s : G)⁻¹ * t τ q * s = t τ q1 →
            (tg m)⁻¹ * (t τ p * (tg m * (s : G)⁻¹) * (t τ q)⁻¹) =
              (base m.2)⁻¹ * t τ p1 * base m.2 * t τ (-q1) * (s : G)⁻¹ := by
          intro p p1 q q1 s e1 e2
          rw [← e1, t_neg, ← e2]
          group
        have key : (base m.2)⁻¹ * t τ p1 * base m.2 * t τ (-q1) * (θ.out : G)⁻¹ =
            (base m.2)⁻¹ * t τ p2 * base m.2 * t τ (-q2) * (θ'.out : G)⁻¹ := by
          rw [← norm p p1 q q1 θ.out hp1 hq1, ← norm p' p2 q' q2 θ'.out hp2 hq2]
          exact congrArg ((tg m)⁻¹ * ·) h
        have inK : ∀ p1 q1, (base m.2)⁻¹ * t τ p1 * base m.2 * t τ q1 ∈ H := fun p1 q1 =>
          mul_mem ((ax _).mem _) (tH _)
        let k1 : H := ⟨_, inK p1 (-q1)⟩
        let k2 : H := ⟨_, inK p2 (-q2)⟩
        have k1K : k1 ∈ K m.2 := ⟨_, _, rfl⟩
        have k2K : k2 ∈ K m.2 := ⟨_, _, rfl⟩
        have key' : k1 * θ.out⁻¹ = k2 * θ'.out⁻¹ := Subtype.ext key
        have θθ : θ = θ' := by
          rw [← θ.out_eq', ← θ'.out_eq']
          refine QuotientGroup.eq.2 ?_
          have e : (θ.out)⁻¹ * θ'.out = k1⁻¹ * k2 := by
            have : θ.out⁻¹ = k1⁻¹ * (k2 * θ'.out⁻¹) := by rw [← key', inv_mul_cancel_left]
            rw [this]
            group
          change θ.out⁻¹ * θ'.out ∈ K m.2
          rw [e]
          exact mul_mem (inv_mem k1K) k2K
        subst θθ
        have kk : (base m.2)⁻¹ * t τ p1 * base m.2 * t τ (-q1) =
            (base m.2)⁻¹ * t τ p2 * base m.2 * t τ (-q2) := mul_right_cancel key
        have dd : (base m.2)⁻¹ * t τ (-p2 + p1) * base m.2 = t τ (-q2 + q1) := by
          have e : (base m.2)⁻¹ * t τ (-p2 + p1) * base m.2 =
              ((base m.2)⁻¹ * t τ p2 * base m.2)⁻¹ * ((base m.2)⁻¹ * t τ p1 * base m.2) := by
            rw [t_add, t_neg]
            group
          have e' : (base m.2)⁻¹ * t τ p1 * base m.2 =
              (base m.2)⁻¹ * t τ p2 * base m.2 * t τ (-q2) * t τ q1 := by
            rw [← kk, t_neg, inv_mul_cancel_right]
          rw [e, e', t_add, t_neg]
          group
        have pp : p1 = p2 := by
          have := (ax m.2).dist _ _ dd
          linear_combination this
        subst pp
        have qq : q1 = q2 := by
          have := t_injective τ hτ (mul_left_cancel kk)
          exact neg_inj.1 this
        subst qq
        have eqp : p = p' := by
          have e : (tg m)⁻¹ * t τ p * tg m = (tg m)⁻¹ * t τ p' * tg m := by rw [hp1, hp2]
          exact t_injective τ hτ (mul_left_cancel (mul_right_cancel e))
        have eqq : q = q' := by
          have e : (θ.out : G)⁻¹ * t τ q * θ.out = (θ.out : G)⁻¹ * t τ q' * θ.out := by
            rw [hq1, hq2]
          exact t_injective τ hτ (mul_left_cancel (mul_right_cancel e))
        rw [eqp, eqq]
      · exact absurd (h ▸ tmem y p' q' _ (refY (o', b'))) (disj _ (tmem x p q _ (refX ⟨m, θ⟩)))
      · exact absurd (tmem y p q _ (refY (o, b))) (disj _ (h ▸ tmem x p' q' _ (refX ⟨m', θ'⟩)))
      · -- two cells of `Y`
        have target : ∀ (o : ZMod n) (b : S) (p q : ZMod 3),
            (t τ p * ref (.inr (o, b)) * (t τ q)⁻¹)⁻¹ * (t τ p * η o) ∈ H := by
          intro o b p q
          have e : (t τ p * ref (.inr (o, b)) * (t τ q)⁻¹)⁻¹ * (t τ p * η o) =
              t τ q * (b.out : G) := by
            change (t τ p * (η o * (b.out : G)⁻¹) * (t τ q)⁻¹)⁻¹ * (t τ p * η o) = _
            group
          rw [e]
          exact mul_mem (tH q) b.out.2
        have mm : (p, o) = (p', o') := by
          refine (targY _ (tmem y p q _ (refY (o, b)))).unique (target o b p q) ?_
          rw [h]
          exact target o' b' p' q'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj mm
        have e : (b.out : G)⁻¹ * (t τ q)⁻¹ = (b'.out : G)⁻¹ * (t τ q')⁻¹ := by
          change t τ p * (η o * (b.out : G)⁻¹) * (t τ q)⁻¹ =
            t τ p * (η o * (b'.out : G)⁻¹) * (t τ q')⁻¹ at h
          simp only [mul_assoc] at h
          exact mul_left_cancel (mul_left_cancel h)
        have e' : t τ q * (b.out : G) = t τ q' * (b'.out : G) := by
          have := congrArg (·⁻¹) e
          simpa only [mul_inv_rev, inv_inv] using this
        have bb : b = b' := by
          obtain ⟨d, hd⟩ := conjA b.out (-q' + q)
          have : (b'.out : G) = b.out * t τ d := by
            have h1 : (b'.out : G) = t τ (-q' + q) * b.out := by
              rw [t_add, t_neg, mul_assoc, e', inv_mul_cancel_left]
            rw [h1, ← hd]
            group
          have := mk_eq b.out b'.out d this
          rwa [show (QuotientGroup.mk b.out : S) = b from b.out_eq',
            show (QuotientGroup.mk b'.out : S) = b' from b'.out_eq'] at this
        subst bb
        have : q = q' := t_injective τ hτ (mul_right_cancel e')
        rw [this]
    · rintro w (hw | hw)
      · obtain ⟨m, hm, -⟩ := targX w hw
        let h : H := ⟨(tg m)⁻¹ * w, by
          have := inv_mem hm
          rwa [mul_inv_rev, inv_inv] at this⟩
        obtain ⟨p, q, e⟩ := cellX m h⁻¹
        refine ⟨(.inl ⟨m, QuotientGroup.mk h⁻¹⟩, p, q), Set.mem_univ _, e.symm.trans ?_⟩
        change tg m * ((tg m)⁻¹ * w)⁻¹⁻¹ = w
        rw [inv_inv, mul_inv_cancel_left]
      · obtain ⟨⟨p, o⟩, hm, -⟩ := targY w hw
        let h : H := ⟨(t τ p * η o)⁻¹ * w, by
          have := inv_mem hm
          rwa [mul_inv_rev, inv_inv] at this⟩
        obtain ⟨q, e⟩ := cellY o h
        refine ⟨(.inr (o, QuotientGroup.mk h⁻¹), p, q), Set.mem_univ _, ?_⟩
        change t τ p * ref (.inr (o, QuotientGroup.mk h⁻¹)) * (t τ q)⁻¹ = w
        have e' : ref (.inr (o, QuotientGroup.mk h⁻¹)) * (t τ q)⁻¹ = η o * h := by
          rw [e]
          change _ = t τ 0 * ref _ * (t τ q)⁻¹
          rw [t_zero, one_mul]
        rw [mul_assoc, e']
        change t τ p * (η o * ((t τ p * η o)⁻¹ * w)) = w
        group
    · rintro w (hw | hw)
      · left
        obtain ⟨h, hh, k, kk, rfl⟩ := hw
        have := dcH x x⁻¹ ⟨k⁻¹, inv_mem kk⟩ ⟨h⁻¹, inv_mem hh⟩ hx
        simpa only [mul_inv_rev, mul_assoc] using this
      · right
        obtain ⟨h, hh, k, kk, rfl⟩ := hw
        have := dcH y y⁻¹ ⟨k⁻¹, inv_mem kk⟩ ⟨h⁻¹, inv_mem hh⟩ hy
        simpa only [mul_inv_rev, mul_assoc] using this
  have : Finite C := by
    have : ∀ m : (Fin a × Fin 3) × Bool, Finite (H ⧸ K m.2) := fun _ => inferInstance
    infer_instance
  -- the cell of an element of the sector
  have co : ∀ g ∈ dc H x ∪ dc H y, ∃ c : C × ZMod 3 × ZMod 3, g = el τ ref c.1 c.2.1 c.2.2 := by
    intro g hg
    obtain ⟨c, -, hc⟩ := sector.bij.surjOn hg
    exact ⟨c, hc.symm⟩
  have el_inj : ∀ c p q c' p' q', el τ ref c p q = el τ ref c' p' q' → c = c' := by
    intro c p q c' p' q' h
    exact congrArg Prod.fst (sector.bij.injOn (Set.mem_univ (c, p, q)) (Set.mem_univ (c', p', q')) h)
  have same_cell : ∀ g g' c p q c' p' q', g = el τ ref c p q → g' = el τ ref c' p' q' →
      (Same τ g g' ↔ c = c') := by
    intro g g' c p q c' p' q' e e'
    have tr : ∀ (s r : ZMod 3), t τ s * el τ ref c p q * (t τ r)⁻¹ = el τ ref c (p + s) (q + r) :=
      fun s r => translate τ ref c p q s r
    constructor
    · rintro ⟨s, r, h⟩
      rw [e', e, tr] at h
      exact (el_inj _ _ _ _ _ _ h).symm
    · rintro rfl
      refine ⟨p' - p, q' - q, ?_⟩
      rw [e', e, tr, add_sub_cancel, add_sub_cancel]
  -- the matchings on the cells
  have cover : ∀ (I : Type) (g : G) (ρ : I → Equiv.Perm S), Matching τ H g ρ →
      (dc H g = dc H x ∨ dc H g = dc H y) → ∀ (val : I × S → G),
      (∀ m, val m = (m.2.out : G) * g * ((ρ m.1 m.2).out : G)⁻¹) → ∀ (c : I × S → C)
      (p q : I × S → ZMod 3), (∀ m, val m = el τ ref (c m) (p m) (q m)) →
      Function.Injective c ∧ (∀ m, val m ∈ dc H g) ∧
        ∀ z p' q', el τ ref z p' q' ∈ dc H g → ∃ m, c m = z := by
    intro I g ρ hρ hg val hval c p q hc
    have gg : g ∈ dc H g := ⟨1, one_mem _, 1, one_mem _, by group⟩
    have vm : ∀ m, val m ∈ dc H g := fun m => by
      rw [hval]
      exact dcH g g m.2.out (ρ m.1 m.2).out⁻¹ gg
    refine ⟨fun m m' h => ?_, vm, fun z p' q' hz => ?_⟩
    · have s : Same τ (val m') (val m) := (same_cell _ _ _ _ _ _ _ _ (hc m') (hc m)).2 h.symm
      have s0 : Same τ (val m) (val m) := (same_cell _ _ _ _ _ _ _ _ (hc m) (hc m)).2 rfl
      rw [hval m'] at s
      nth_rw 1 [hval m] at s0
      exact (hρ (val m) (vm m)).unique s0 s
    · obtain ⟨m, hm, -⟩ := hρ _ hz
      rw [← hval] at hm
      exact ⟨m, (same_cell _ _ _ _ _ _ _ _ (hc m) rfl).1 hm⟩
  -- the pairs of target orbits with a base of type `X`
  obtain ⟨Ks, Kcard, Kμ⟩ := Exchange.exists_pairs han μ hμ κ hκ
  let st : Fin a × Bool → ZMod n := fun m => Exchange.step n m.1 m.2
  have st_inj : Function.Injective st := Exchange.step_injective han
  let used := Set.range st
  have usedc : Nat.card used = 2 * a := by
    rw [Nat.card_range_of_injective st_inj, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have compl : ∀ s : Set (ZMod n), Nat.card s = 2 * a → Nat.card ↥sᶜ = n - 2 * a := fun s hs => by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, ← Nat.card_coe_set_eq, hs, Nat.card_zmod]
  let dY : ↥Ksᶜ ≃ ↥usedᶜ :=
    Classical.choice (Finite.card_eq.1 (by rw [compl Ks Kcard, compl used usedc]))
  let mX : Ks ≃ Fin (2 * a) := Finite.equivFinOfCardEq Kcard
  obtain ⟨PX, hX, kX, eX, aX⟩ := symmetric_relation τ H x hx η μ hμ κ hκ relX
  obtain ⟨PY, hY, kY, eY, aY⟩ := symmetric_relation τ H y hy η μ hμ κ hκ relY
  -- the `A`-shift of each orbit: both apex readings refer to the same chosen targets
  let PP : ZMod n → ZMod 3 := fun o => if o ∈ Ks then PX o else PY o
  have PPa : ∀ o, PP (μ o) = -PP o := by
    intro o
    have mem : μ o ∈ Ks ↔ o ∈ Ks := ⟨fun h => hμ o ▸ Kμ _ h, Kμ o⟩
    simp only [PP, mem]
    split
    · exact aX o
    · exact aY o
  let sh : ZMod n → ZMod 3 := fun o => if κ o then 0 else PP (μ o)
  have shμ : ∀ o, sh (μ o) = sh o + PP o := by
    intro o
    simp only [sh, hκ, hμ]
    cases h : κ o
    · simp [PPa]
    · simp
  have tel : ∀ (z : C) (p q : ZMod 3), t τ p * el τ ref z 0 q = el τ ref z p q := by
    intro z p q
    simp [el, t, mul_assoc]
  -- the three spoke groups of one step split the indices
  let pr : ∀ s : Bool, S → H ⧸ K s := fun s b => QuotientGroup.mk b.out
  have pr_fib : ∀ (s : Bool) (θ : H ⧸ K s), Nat.card {b : S // pr s b = θ} = 3 := by
    intro s θ
    let h := θ.out
    let f : ZMod 3 → {b : S // pr s b = θ} := fun p =>
      ⟨QuotientGroup.mk (h * ⟨_, (ax s).mem p⟩), by
        have m1 : (QuotientGroup.mk (h * ⟨_, (ax s).mem p⟩) : H ⧸ K s) = θ := by
          have : (QuotientGroup.mk (h * ⟨_, (ax s).mem p⟩) : H ⧸ K s) = QuotientGroup.mk h := by
            refine (QuotientGroup.eq.2 ?_).symm
            rw [inv_mul_cancel_left]
            exact axisK s p
          rw [this]
          exact θ.out_eq'
        refine Eq.trans ?_ m1
        obtain ⟨r, hr⟩ := out_mk (h * ⟨_, (ax s).mem p⟩)
        refine (QuotientGroup.eq.2 (AK s ?_)).symm
        refine (mem_A τ).2 ⟨r, ?_⟩
        change t τ r = (((h * ⟨_, (ax s).mem p⟩ : H)) : G)⁻¹ *
          ((QuotientGroup.mk (h * ⟨_, (ax s).mem p⟩) : S).out : G)
        rw [hr, inv_mul_cancel_left]⟩
    have hf : Function.Bijective f := by
      constructor
      · intro p p' e
        have e1 := QuotientGroup.eq.1 (congrArg Subtype.val e)
        obtain ⟨r, hr⟩ := (mem_A τ).1 e1
        have e2 : (base s)⁻¹ * t τ (-p + p') * base s = t τ r := by
          rw [hr]
          change _ = ((h : G) * ((base s)⁻¹ * t τ p * base s))⁻¹ *
            ((h : G) * ((base s)⁻¹ * t τ p' * base s))
          rw [t_add, t_neg]
          group
        have := (ax s).dist _ _ e2
        linear_combination -this
      · rintro ⟨b, hb⟩
        have : (QuotientGroup.mk h : H ⧸ K s) = QuotientGroup.mk b.out :=
          (θ.out_eq').trans hb.symm
        obtain ⟨p, q, hpq⟩ := QuotientGroup.eq.1 this
        refine ⟨p, Subtype.ext ?_⟩
        have : (b.out : G) = ((h * ⟨_, (ax s).mem p⟩ : H) : G) * t τ q := by
          change _ = (h : G) * ((base s)⁻¹ * t τ p * base s) * t τ q
          change (h : G)⁻¹ * (b.out : G) = _ at hpq
          rw [mul_assoc, ← hpq, mul_inv_cancel_left]
        exact (mk_eq _ _ _ this).trans b.out_eq'
    rw [← Nat.card_eq_of_bijective f hf, Nat.card_zmod]
  let πs : Fin a → Equiv.Perm S := fun i => π (Exchange.step n i false)
  have col : ∀ i : Fin a, ∃ c : S → Fin 3,
      Function.Bijective (fun b => (pr false b, c b)) ∧
      Function.Bijective (fun b => (pr true (πs i b), c b)) := by
    intro i
    refine Biset.exists_edge_colouring 3 S (α := H ⧸ K false) (β := H ⧸ K true) (pr false)
      (fun b => pr true (πs i b)) (pr_fib false) fun θ => ?_
    rw [← pr_fib true θ]
    exact Nat.card_congr ((πs i).subtypeEquiv fun _ => Iff.rfl)
  choose c c1 c2 using col
  -- the rows
  let Xrow := Fin a × Bool × S
  let R := Xrow ⊕ (ZMod n × S)
  -- the two spoke elements of the rows with `X` spokes
  let sx : Xrow → G := fun m => tg ((m.1, c m.1 m.2.2), false) * (m.2.2.out : G)⁻¹
  let sz : Xrow → G := fun m => tg ((m.1, c m.1 m.2.2), true) * ((πs m.1 m.2.2).out : G)⁻¹
  let us : R → G := Sum.elim (fun m => cond m.2.1 (sz m) (sx m))
    (fun m => η m.1 * (hX m.1 : G) * (m.2.out : G)⁻¹)
  let usY : ZMod n × S → G := fun m => t τ (sh m.1) * if m.1 ∈ Ks then
    η m.1 * (hX m.1 : G) * (m.2.out : G)⁻¹ else η m.1 * (hY m.1 : G) * (m.2.out : G)⁻¹
  let u : R → G := Sum.elim (fun m => cond m.2.1 (sz m) (sx m)) usY
  let wsY : ZMod n × S → G := fun m => t τ (sh (μ m.1)) * if h : m.1 ∈ Ks then
    η (μ m.1) * (kX m.1 : G) * ((σ (mX ⟨m.1, h⟩) m.2).out : G)⁻¹
    else η (μ m.1) * (kY m.1 : G) * ((π (dY ⟨m.1, h⟩).1 m.2).out : G)⁻¹
  let w : R → G := Sum.elim (fun m => cond m.2.1 (sx m) (sz m)) wsY
  let vX : Xrow → G := fun m => cond m.2.1
    (((m.2.2.out : G) * y * ((πs m.1 m.2.2).out : G)⁻¹)⁻¹)
    ((m.2.2.out : G) * y * ((πs m.1 m.2.2).out : G)⁻¹)
  let vY : ZMod n × S → G := fun m => if h : m.1 ∈ Ks then
    (m.2.out : G) * x * ((σ (mX ⟨m.1, h⟩) m.2).out : G)⁻¹
    else (m.2.out : G) * y * ((π (dY ⟨m.1, h⟩).1 m.2).out : G)⁻¹
  let v : R → G := Sum.elim vX vY
  have mul : ∀ r, u r * v r = w r := by
    rintro (⟨i, s, b⟩ | ⟨o, b⟩)
    · cases s
      · change tg ((i, c i b), false) * (b.out : G)⁻¹ *
          ((b.out : G) * y * ((πs i b).out : G)⁻¹) =
          tg ((i, c i b), true) * ((πs i b).out : G)⁻¹
        simp only [tg, base, Bool.cond_true, Bool.cond_false]
        group
      · change tg ((i, c i b), true) * ((πs i b).out : G)⁻¹ *
          ((b.out : G) * y * ((πs i b).out : G)⁻¹)⁻¹ =
          tg ((i, c i b), false) * (b.out : G)⁻¹
        simp only [tg, base, Bool.cond_true, Bool.cond_false]
        group
    · change usY (o, b) * vY (o, b) = wsY (o, b)
      by_cases ho : o ∈ Ks
      · have P : PP o = PX o := ite_eq_left ho
        simp only [usY, vY, wsY, ho, ite_true, dite_true, shμ, P, t_add]
        have E : η (μ o) = (t τ (PX o))⁻¹ * (η o * hX o * x) * (kX o : G)⁻¹ := by
          rw [eX o]
          group
        rw [E]
        group
      · have P : PP o = PY o := ite_eq_right ho
        simp only [usY, vY, wsY, ho, ite_false, dite_false, shμ, P, t_add]
        have E : η (μ o) = (t τ (PY o))⁻¹ * (η o * hY o * y) * (kY o : G)⁻¹ := by
          rw [eY o]
          group
        rw [E]
        group
  -- the cells of the elements
  let hs : ZMod n → H := fun o => if o ∈ Ks then hX o else hY o
  let ks : ZMod n → H := fun o => if o ∈ Ks then kX o else kY o
  let ρ : ZMod n → Equiv.Perm S := fun o =>
    if h : o ∈ Ks then σ (mX ⟨o, h⟩) else π (dY ⟨o, h⟩).1
  have usY_eq : ∀ m : ZMod n × S,
      usY m = t τ (sh m.1) * (η m.1 * ((hs m.1 * m.2.out⁻¹ : H) : G)) := by
    intro m
    simp only [usY, hs, Subgroup.coe_mul, InvMemClass.coe_inv]
    split <;> rw [mul_assoc (η m.1)]
  have wsY_eq : ∀ m : ZMod n × S,
      wsY m = t τ (sh (μ m.1)) * (η (μ m.1) * ((ks m.1 * (ρ m.1 m.2).out⁻¹ : H) : G)) := by
    intro m
    simp only [wsY, ks, ρ, Subgroup.coe_mul, InvMemClass.coe_inv]
    split <;> rw [mul_assoc (η (μ m.1))]
  let cX : Xrow → Bool → C := fun m s => cond s
    (.inl ⟨((m.1, c m.1 m.2.2), true), pr true (πs m.1 m.2.2)⟩)
    (.inl ⟨((m.1, c m.1 m.2.2), false), pr false m.2.2⟩)
  let cuY : ZMod n × S → C := fun m => .inr (m.1, QuotientGroup.mk (hs m.1 * m.2.out⁻¹)⁻¹)
  let cwY : ZMod n × S → C := fun m => .inr (μ m.1, QuotientGroup.mk (ks m.1 * (ρ m.1 m.2).out⁻¹)⁻¹)
  let cu : R → C := Sum.elim (fun m => cX m m.2.1) cuY
  let cw : R → C := Sum.elim (fun m => cX m (!m.2.1)) cwY
  have sxz : ∀ (m : Xrow) (s : Bool), ∃ p q, cond s (sz m) (sx m) = el τ ref (cX m s) p q := by
    intro m s
    cases s
    · exact cellX ((m.1, c m.1 m.2.2), false) m.2.2.out
    · exact cellX ((m.1, c m.1 m.2.2), true) (πs m.1 m.2.2).out
  have eu : ∀ r, ∃ m : ZMod 3 × ZMod 3, u r = el τ ref (cu r) m.1 m.2 := by
    rintro (m | m)
    · obtain ⟨p, q, e⟩ := sxz m m.2.1
      exact ⟨(p, q), e⟩
    · obtain ⟨q, e⟩ := cellY m.1 (hs m.1 * m.2.out⁻¹)
      refine ⟨(sh m.1, q), ?_⟩
      change usY m = el τ ref (cuY m) (sh m.1) q
      rw [usY_eq m, e, tel]
  -- the left shift of a spoke in `Y` is that of its target orbit
  have ew : ∀ r, ∃ m : ZMod 3 × ZMod 3, w r = el τ ref (cw r) m.1 m.2 ∧
      ∃ r', cu r' = cw r ∧ ∀ q' p', u r' = el τ ref (cu r') p' q' → p' = m.1 := by
    have coords : ∀ z p q p' q', el τ ref z p q = el τ ref z p' q' → p = p' := by
      intro z p q p' q' h
      have := sector.bij.injOn (Set.mem_univ (z, p, q)) (Set.mem_univ (z, p', q')) h
      exact congrArg (fun t => t.2.1) this
    rintro (⟨i, s, b⟩ | m)
    · obtain ⟨p, q, e⟩ := sxz (i, s, b) (!s)
      refine ⟨(p, q), ?_, .inl (i, !s, b), rfl, fun q' p' h => ?_⟩
      · cases s <;> exact e
      · have h' : u (.inl (i, !s, b)) = el τ ref (cX (i, s, b) (!s)) p q := by
          cases s <;> exact e
        exact coords _ _ _ _ _ (h.symm.trans h')
    · obtain ⟨q, e⟩ := cellY (μ m.1) (ks m.1 * (ρ m.1 m.2).out⁻¹)
      have ws : wsY m = el τ ref (cwY m) (sh (μ m.1)) q := by rw [wsY_eq m, e, tel]
      refine ⟨(sh (μ m.1), q), ws, ?_⟩
      -- the row whose first element lies in this cell
      let o := μ m.1
      let b : S := QuotientGroup.mk ((ks m.1 * (ρ m.1 m.2).out⁻¹)⁻¹)
      let m' : ZMod n × S := (o, b * QuotientGroup.mk (hs o))
      have cell : cuY m' = cwY m := by
        have key : (QuotientGroup.mk (hs o * m'.2.out⁻¹)⁻¹ : S) = b := by
          rw [mul_inv_rev, inv_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            show (QuotientGroup.mk m'.2.out : S) = m'.2 from m'.2.out_eq']
          exact mul_inv_cancel_right _ _
        change (Sum.inr (o, QuotientGroup.mk (hs o * m'.2.out⁻¹)⁻¹) : C) = .inr (o, b)
        rw [key]
      refine ⟨.inr m', cell, fun q' p' h => ?_⟩
      obtain ⟨q'', e'⟩ := cellY o (hs o * m'.2.out⁻¹)
      have h' : u (.inr m') = el τ ref (cuY m') (sh o) q'' := by
        change usY m' = _
        rw [usY_eq m', e', tel]
      exact coords _ _ _ _ _ (h.symm.trans h')
  choose qu hqu using eu
  choose qw hqw apex using ew
  have vmem : ∀ r, v r ∈ dc H x ∪ dc H y := by
    have yy : y ∈ dc H y := ⟨1, one_mem _, 1, one_mem _, by group⟩
    have xx : x ∈ dc H x := ⟨1, one_mem _, 1, one_mem _, by group⟩
    have ym : ∀ b d : H, (b : G) * y * (d : G)⁻¹ ∈ dc H y := fun b d => dcH y y b d⁻¹ yy
    have xm : ∀ b d : H, (b : G) * x * (d : G)⁻¹ ∈ dc H x := fun b d => dcH x x b d⁻¹ xx
    have yinv : ∀ b d : H, ((b : G) * y * (d : G)⁻¹)⁻¹ ∈ dc H y := by
      intro b d
      have := dcH y y⁻¹ d b⁻¹ hy
      simpa only [mul_inv_rev, inv_inv, InvMemClass.coe_inv, mul_assoc] using this
    rintro (⟨i, s, b⟩ | ⟨o, b⟩)
    · cases s
      exacts [Or.inr (ym _ _), Or.inr (yinv _ _)]
    · change vY (o, b) ∈ _
      by_cases ho : o ∈ Ks
      · simp only [vY, ho, dite_true]
        exact Or.inl (xm _ _)
      · simp only [vY, ho, dite_false]
        exact Or.inr (ym _ _)
  have ev : ∀ r, ∃ m : C × ZMod 3 × ZMod 3, v r = el τ ref m.1 m.2.1 m.2.2 := fun r =>
    co _ (vmem r)
  choose qv hqv using ev
  -- every cell once as first element
  have ubij : Function.Bijective cu := by
    constructor
    · rintro (⟨i, s, b⟩ | m) (⟨i', s', b'⟩ | m') h
      · change cX (i, s, b) s = cX (i', s', b') s' at h
        cases s <;> cases s'
        · have h' := Sum.inl.inj (show (Sum.inl ⟨((i, c i b), false), pr false b⟩ : C) =
              .inl ⟨((i', c i' b'), false), pr false b'⟩ from h)
          have h1 := congrArg Sigma.fst h'
          have hi : i = i' := congrArg (fun z => z.1.1) h1
          have hc : c i b = c i' b' := congrArg (fun z => z.1.2) h1
          subst hi
          have h2 := eq_of_heq (Sigma.mk.inj h').2
          have := (c1 i).1 (Prod.ext h2 hc : (pr false b, c i b) = (pr false b', c i b'))
          rw [this]
        · have h' := congrArg (fun z : C => Sum.elim (fun z => some z.1.2) (fun _ => none) z) h
          exact Bool.noConfusion (Option.some.inj h')
        · have h' := congrArg (fun z : C => Sum.elim (fun z => some z.1.2) (fun _ => none) z) h
          exact Bool.noConfusion (Option.some.inj h')
        · have h' := Sum.inl.inj (show (Sum.inl ⟨((i, c i b), true), pr true (πs i b)⟩ : C) =
              .inl ⟨((i', c i' b'), true), pr true (πs i' b')⟩ from h)
          have h1 := congrArg Sigma.fst h'
          have hi : i = i' := congrArg (fun z => z.1.1) h1
          have hc : c i b = c i' b' := congrArg (fun z => z.1.2) h1
          subst hi
          have h2 := eq_of_heq (Sigma.mk.inj h').2
          have := (c2 i).1 (Prod.ext h2 hc : (pr true (πs i b), c i b) = (pr true (πs i b'), c i b'))
          rw [this]
      · change cX (i, s, b) s = cuY m' at h
        cases s <;> simp [cX, cuY] at h
      · change cuY m = cX (i', s', b') s' at h
        cases s' <;> simp [cX, cuY] at h
      · change cuY m = cuY m' at h
        obtain ⟨o, b⟩ := m
        obtain ⟨o', b'⟩ := m'
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj h)
        change o = o' at h1
        subst h1
        rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          show (QuotientGroup.mk b.out : S) = b from b.out_eq',
          show (QuotientGroup.mk b'.out : S) = b' from b'.out_eq'] at h2
        rw [mul_right_cancel h2]
    · rintro (⟨⟨⟨i, j⟩, s⟩, θ⟩ | ⟨o, b⟩)
      · cases s
        · obtain ⟨b, hb⟩ := (c1 i).2 (θ, j)
          obtain ⟨h1, h2⟩ := Prod.mk.inj hb
          refine ⟨.inl (i, false, b), ?_⟩
          change (Sum.inl ⟨((i, c i b), false), pr false b⟩ : C) = .inl ⟨((i, j), false), θ⟩
          rw [h2, h1]
        · obtain ⟨b, hb⟩ := (c2 i).2 (θ, j)
          obtain ⟨h1, h2⟩ := Prod.mk.inj hb
          refine ⟨.inl (i, true, b), ?_⟩
          change (Sum.inl ⟨((i, c i b), true), pr true (πs i b)⟩ : C) = .inl ⟨((i, j), true), θ⟩
          rw [h2, h1]
      · refine ⟨.inr (o, b * QuotientGroup.mk (hs o)), ?_⟩
        change (Sum.inr (o, QuotientGroup.mk (hs o * (b * QuotientGroup.mk (hs o) : S).out⁻¹)⁻¹) : C) =
          .inr (o, b)
        rw [mul_inv_rev, inv_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          show ∀ z : S, (QuotientGroup.mk z.out : S) = z from fun z => z.out_eq']
        rw [mul_inv_cancel_right]
  have wbij : Function.Bijective cw := by
    have : Finite R := inferInstance
    refine (Nat.bijective_iff_surjective_and_card _).2 ⟨?_, Nat.card_eq_of_bijective cu ubij⟩
    rintro (⟨⟨⟨i, j⟩, s⟩, θ⟩ | ⟨o, b⟩)
    · obtain ⟨r, hr⟩ := ubij.2 (.inl ⟨((i, j), s), θ⟩)
      rcases r with ⟨i', s', b'⟩ | m
      · refine ⟨.inl (i', !s', b'), ?_⟩
        change cX (i', !s', b') (!(!s')) = _
        rw [Bool.not_not]
        exact hr
      · exact absurd hr (by simp [cu, cuY])
    · let o' := μ o
      obtain ⟨b', hb'⟩ : ∃ b' : S, (QuotientGroup.mk (ks o' * (ρ o' b').out⁻¹)⁻¹ : S) = b := by
        refine ⟨(ρ o').symm (b * QuotientGroup.mk (ks o')), ?_⟩
        rw [Equiv.apply_symm_apply, mul_inv_rev, inv_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          show ∀ z : S, (QuotientGroup.mk z.out : S) = z from fun z => z.out_eq']
        rw [mul_inv_cancel_right]
      refine ⟨.inr (o', b'), ?_⟩
      change (Sum.inr (μ o', QuotientGroup.mk (ks o' * (ρ o' b').out⁻¹)⁻¹) : C) = .inr (o, b)
      rw [hb', hμ]
  -- every cell once as base
  have vbij : Function.Bijective fun r => (qv r).1 := by
    refine (Nat.bijective_iff_surjective_and_card _).2 ⟨?_, Nat.card_eq_of_bijective cu ubij⟩
    have mem_of : ∀ (g : G) (z : C) (p q : ZMod 3), el τ ref z p q ∈ dc H g →
        ∀ p' q', el τ ref z p' q' ∈ dc H g := by
      intro g z p q h p' q'
      have := tmem g (p' - p) (q' - q) _ h
      have e : t τ (p' - p) * el τ ref z p q * (t τ (q' - q))⁻¹ = el τ ref z p' q' := by
        refine (translate τ ref z p q (p' - p) (q' - q)).trans ?_
        rw [add_sub_cancel, add_sub_cancel]
      rwa [e] at this
    have hit : ∀ (r : R) (z : C) (p q : ZMod 3), v r = el τ ref z p q → (qv r).1 = z := by
      intro r z p q h
      exact el_inj _ _ _ _ _ _ ((hqv r).symm.trans h)
    intro z
    have zm : el τ ref z 0 0 ∈ dc H x ∪ dc H y := sector.bij.mapsTo (Set.mem_univ (z, 0, 0))
    rcases zm with zx | zy
    · obtain ⟨⟨m, b⟩, hm, -⟩ := hσ _ zx
      let o := mX.symm m
      refine ⟨.inr (o.1, b), ?_⟩
      have ev' : v (.inr (o.1, b)) = (b.out : G) * x * ((σ m b).out : G)⁻¹ := by
        have : mX ⟨o.1, o.2⟩ = m := mX.apply_symm_apply m
        change vY (o.1, b) = _
        simp only [vY, o.2, dite_true, this]
      rw [← ev'] at hm
      exact (same_cell _ _ _ _ _ _ _ _ (hqv _) rfl).1 hm
    · obtain ⟨⟨d, b⟩, hm, -⟩ := hπ _ zy
      -- the base element of step `d` at `b`
      have direct : ∀ (r : R), v r = (b.out : G) * y * ((π d b).out : G)⁻¹ → ∃ r, (qv r).1 = z := by
        intro r h
        rw [← h] at hm
        exact ⟨r, (same_cell _ _ _ _ _ _ _ _ (hqv _) rfl).1 hm⟩
      by_cases hd : d ∈ used
      · obtain ⟨⟨i, s⟩, rfl⟩ := hd
        cases s
        · exact direct (.inl (i, false, b)) rfl
        · -- a negative step: the literal reversal
          have inv_step : ∀ b₀ : S, ∃ p q b₁, ((b₀.out : G) * y * ((πs i b₀).out : G)⁻¹)⁻¹ =
              t τ p * ((b₁.out : G) * y * ((π (Exchange.step n i true) b₁).out : G)⁻¹) * (t τ q)⁻¹ ∧
              (∀ b₂ : S, Same τ ((b₂.out : G) * y * ((π (Exchange.step n i true) b₂).out : G)⁻¹)
                (((b₀.out : G) * y * ((πs i b₀).out : G)⁻¹)⁻¹) → b₂ = b₁) := by
            intro b₀
            obtain ⟨b₁, p, q, h⟩ := rev i b₀
            refine ⟨p, q, b₁, h, fun b₂ h2 => ?_⟩
            have m1 : (((b₀.out : G) * y * ((πs i b₀).out : G)⁻¹)⁻¹) ∈ dc H y := by
              have := dcH y y⁻¹ (πs i b₀).out b₀.out⁻¹ hy
              simpa only [mul_inv_rev, inv_inv, InvMemClass.coe_inv, mul_assoc] using this
            have := (hπ _ m1).unique (y₁ := (Exchange.step n i true, b₂))
              (y₂ := (Exchange.step n i true, b₁)) h2 ⟨p, q, h⟩
            exact congrArg Prod.snd this
          choose ip iq f hf uf using inv_step
          -- the map of the reversal is onto
          have finj : Function.Injective f := by
            intro b₀ b₀' h
            have s2 : Same τ ((b₀.out : G) * y * ((πs i b₀).out : G)⁻¹)⁻¹
                ((b₀'.out : G) * y * ((πs i b₀').out : G)⁻¹)⁻¹ := by
              have s1 : Same τ (((b₀.out : G) * y * ((πs i b₀).out : G)⁻¹)⁻¹)
                  (((f b₀).out : G) * y * ((π (Exchange.step n i true) (f b₀)).out : G)⁻¹) :=
                Same.symm τ ⟨ip b₀, iq b₀, hf b₀⟩
              have s3 : Same τ (((f b₀).out : G) * y * ((π (Exchange.step n i true) (f b₀)).out : G)⁻¹)
                  (((b₀'.out : G) * y * ((πs i b₀').out : G)⁻¹)⁻¹) := by
                rw [h]
                exact ⟨ip b₀', iq b₀', hf b₀'⟩
              exact s1.trans τ s3
            have this : Same τ ((b₀'.out : G) * y * ((πs i b₀').out : G)⁻¹)
                ((b₀.out : G) * y * ((πs i b₀).out : G)⁻¹) := by
              have := (Same.inv τ s2).symm τ
              rwa [inv_inv, inv_inv] at this
            have m0 : (b₀.out : G) * y * ((πs i b₀).out : G)⁻¹ ∈ dc H y :=
              dcH y y b₀.out (πs i b₀).out⁻¹ ⟨1, one_mem _, 1, one_mem _, by group⟩
            have s0 : Same τ ((b₀.out : G) * y * ((πs i b₀).out : G)⁻¹)
                ((b₀.out : G) * y * ((πs i b₀).out : G)⁻¹) :=
              ⟨0, 0, by simp [t_zero]⟩
            have := (hπ _ m0).unique (y₁ := (Exchange.step n i false, b₀))
              (y₂ := (Exchange.step n i false, b₀')) s0 this
            exact congrArg Prod.snd this
          have : Finite S := inferInstance
          obtain ⟨b₀, hb₀⟩ := Finite.surjective_of_injective finj b
          have h1 := hf b₀
          rw [hb₀] at h1
          refine ⟨.inl (i, true, b₀), ?_⟩
          have s : Same τ (v (.inl (i, true, b₀))) (el τ ref z 0 0) := by
            obtain ⟨p, q, hm⟩ := hm
            have ev' : v (.inl (i, true, b₀)) =
                ((b₀.out : G) * y * ((πs i b₀).out : G)⁻¹)⁻¹ := rfl
            have mm : (qv (.inl (i, true, b₀))).1 = z := by
              have a1 : Same τ ((b.out : G) * y * ((π (Exchange.step n i true) b).out : G)⁻¹)
                  (v (.inl (i, true, b₀))) := ⟨ip b₀, iq b₀, ev'.trans h1⟩
              obtain ⟨z₁, p₁, q₁, e₁⟩ : ∃ z₁ p₁ q₁,
                  (b.out : G) * y * ((π (Exchange.step n i true) b).out : G)⁻¹ =
                    el τ ref z₁ p₁ q₁ := by
                have := co ((b.out : G) * y * ((π (Exchange.step n i true) b).out : G)⁻¹)
                  (Or.inr (dcH y y b.out (π (Exchange.step n i true) b).out⁻¹
                    ⟨1, one_mem _, 1, one_mem _, by group⟩))
                obtain ⟨⟨z₁, p₁, q₁⟩, e₁⟩ := this
                exact ⟨z₁, p₁, q₁, e₁⟩
              have k1 := (same_cell _ _ _ _ _ _ _ _ e₁ (hqv _)).1 a1
              have k2 := (same_cell _ _ _ _ _ _ _ _ e₁ (show el τ ref z 0 0 = el τ ref z 0 0 from rfl)).1
                ⟨p, q, hm⟩
              exact k1.symm.trans k2
            exact (same_cell _ _ _ _ _ _ _ _ (hqv _) rfl).2 mm
          exact (same_cell _ _ _ _ _ _ _ _ (hqv _) rfl).1 s
      · obtain ⟨o, ho⟩ := dY.surjective ⟨d, hd⟩
        refine direct (.inr (o.1, b)) ?_
        have : o.1 ∉ Ks := o.2
        change vY (o.1, b) = _
        simp only [vY, this, dite_false, Subtype.coe_eta, ho]
  -- assemble
  let red : C → Bool := Sum.elim (fun z => z.1.2) (fun z => κ z.1)
  refine list_of_rows τ ref _ sector u v w cu (fun r => (qv r).1) cw ubij vbij wbij
    (fun r => (qu r).1) (fun r => (qw r).1) (fun r => (qv r).2.1) (fun r => (qu r).2)
    (fun r => (qw r).2) (fun r => (qv r).2.2) hqu hqv hqw mul red ?_ ?_
  · rintro (⟨i, s, b⟩ | ⟨o, b⟩)
    · cases s <;> rfl
    · exact hκ o
  · intro r
    obtain ⟨r', h1, h2⟩ := apex r
    exact ⟨r', h1, h2 _ _ (hqu r')⟩

/-- **Exchanging two orbits** (`all:exchange`, with the eight-point filling of `all:circle`). Here
`r = 6 a` and `s = 3 n`, so `s ≥ r + 6` is `2 a + 2 ≤ n`. -/
theorem exchange_fills (hτ : Function.Injective τ) (H : Subgroup G) [Finite H]
    [(τ.range.subgroupOf H).Normal] (hA : τ.range ≤ H) (x y : G) (a n : ℕ) (han : 2 * a + 2 ≤ n)
    (hx : x⁻¹ ∈ dc H x) (hy : y⁻¹ ∈ dc H y) (axx : Axis τ H x) (axz : Axis τ H (x * y))
    (α : Fin a × Fin 3 → H)
    (memX : ∀ i, (α i : G) * x ∈ dc H x) (memZ : ∀ i, (α i : G) * (x * y) ∈ dc H x)
    (targX : ∀ g ∈ dc H x, ∃! m : (Fin a × Fin 3) × Bool,
      g⁻¹ * ((α m.1 : G) * cond m.2 (x * y) x) ∈ H)
    (η : ZMod n → G) (memY : ∀ o, η o ∈ dc H y)
    (targY : ∀ g ∈ dc H y, ∃! m : ZMod 3 × ZMod n, g⁻¹ * (t τ m.1 * η m.2) ∈ H)
    (π : ZMod n → Equiv.Perm (H ⧸ τ.range.subgroupOf H)) (hπ : Matching τ H y π)
    (rev : ∀ (i : Fin a) (b : H ⧸ τ.range.subgroupOf H), ∃ b' : H ⧸ τ.range.subgroupOf H,
      Same τ ((b'.out : G) * y * ((π (Exchange.step n i true) b').out : G)⁻¹)
        ((b.out : G) * y * ((π (Exchange.step n i false) b).out : G)⁻¹)⁻¹)
    (σ : Fin (2 * a) → Equiv.Perm (H ⧸ τ.range.subgroupOf H)) (hσ : Matching τ H x σ)
    (μ : Equiv.Perm (ZMod n)) (hμ : ∀ o, μ (μ o) = o) (κ : ZMod n → Bool) (hκ : ∀ o, κ (μ o) = !κ o)
    (relX : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * x = t τ p * η (μ o) * k)
    (relY : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * y = t τ p * η (μ o) * k) :
    Fills (Fin 8) (dc H x ∪ dc H y) :=
  (exchange_list_of_matchings τ hτ H hA x y a n han hx hy axx axz α memX memZ targX η memY targY π hπ rev σ hσ μ hμ κ hκ relX relY).fills_eight τ

/-- The condition on the second axis passes to the whole double coset. -/
theorem Axis.double (H : Subgroup G) [(τ.range.subgroupOf H).Normal] (hA : τ.range ≤ H) {g g' : G}
    (ax : Axis τ H g) (hg : g' ∈ dc H g) : Axis τ H g' := by
  obtain ⟨h, hh, k, hk, rfl⟩ := hg
  have tH : ∀ p, t τ p ∈ H := fun p => hA ⟨_, rfl⟩
  have conj : ∀ (c : G), c ∈ H → ∀ p, ∃ q, c⁻¹ * t τ p * c = t τ q := by
    intro c hc p
    have m : (⟨t τ p, tH p⟩ : H) ∈ τ.range.subgroupOf H := ⟨_, rfl⟩
    have := (inferInstance : (τ.range.subgroupOf H).Normal).conj_mem _ m ⟨c, hc⟩⁻¹
    rw [inv_inv] at this
    obtain ⟨q, hq⟩ := (mem_A τ).1 this
    exact ⟨q, hq.symm⟩
  have shape : ∀ p, ∃ p', (h * g * k)⁻¹ * t τ p * (h * g * k) =
      k⁻¹ * (g⁻¹ * t τ p' * g) * k ∧ (p' = 0 → p = 0) := by
    intro p
    obtain ⟨p', hp'⟩ := conj h hh p
    refine ⟨p', by rw [← hp']; group, fun h0 => ?_⟩
    rw [h0, t_zero] at hp'
    have e : t τ p = 1 := by
      have := congrArg (fun z => h * z * h⁻¹) hp'
      simpa [mul_assoc] using this
    by_contra hne
    have : ∀ q : ZMod 3, q ≠ 0 → t τ q = 1 → ∀ r, t τ r = 1 := by
      intro q hq e r
      have key : ∀ q r : ZMod 3, q ≠ 0 → r = 0 ∨ r = q ∨ r = q + q := by decide
      rcases key q r hq with rfl | rfl | rfl
      exacts [t_zero τ, e, by rw [t_add, e, one_mul]]
    have all := this p hne e
    have d := ax.dist 1 0 (by
      rw [all 1, mul_one, inv_mul_cancel, t_zero])
    exact one_ne_zero d
  refine ⟨fun p => ?_, fun p q => ?_, fun p q e => ?_⟩
  · obtain ⟨p', e, -⟩ := shape p
    rw [e]
    exact mul_mem (mul_mem (inv_mem hk) (ax.mem p')) hk
  · obtain ⟨p', e, -⟩ := shape p
    obtain ⟨q', hq'⟩ := conj k⁻¹ (inv_mem hk) q
    rw [inv_inv] at hq'
    have eq : t τ q = k⁻¹ * t τ q' * k := by
      rw [← hq']
      group
    rw [e, eq]
    have c := ax.comm p' q'
    change _ * _ = _ * _
    calc k⁻¹ * (g⁻¹ * t τ p' * g) * k * (k⁻¹ * t τ q' * k)
        = k⁻¹ * ((g⁻¹ * t τ p' * g) * t τ q') * k := by group
      _ = k⁻¹ * (t τ q' * (g⁻¹ * t τ p' * g)) * k := by rw [c.eq]
      _ = _ := by group
  · obtain ⟨p', e', h0⟩ := shape p
    obtain ⟨q', hq'⟩ := conj k⁻¹ (inv_mem hk) q
    rw [inv_inv] at hq'
    refine h0 (ax.dist p' q' ?_)
    rw [← hq', ← e, e']
    group

/-- **The list of `all:exchange`**: under the hypotheses of the lemma (see `exchange`), `X ∪ Y` has a
full list on its free `A`-cells with the cycle condition of `all:circle`. -/
theorem exchange_list (hτ : Function.Injective τ) (H : Subgroup G) [Finite H]
    [(τ.range.subgroupOf H).Normal] (hA : τ.range ≤ H) (x y : G) (a n : ℕ) (han : 2 * a + 2 ≤ n)
    (hx : x⁻¹ ∈ dc H x) (hy : y⁻¹ ∈ dc H y) (hz : x * y ∈ dc H x) (ax : Axis τ H x)
    (α : Fin a × Fin 3 → H)
    (targX : ∀ g ∈ dc H x, ∃! m : (Fin a × Fin 3) × Bool,
      g⁻¹ * ((α m.1 : G) * cond m.2 (x * y) x) ∈ H)
    (η : ZMod n → G) (memY : ∀ o, η o ∈ dc H y)
    (targY : ∀ g ∈ dc H y, ∃! m : ZMod 3 × ZMod n, g⁻¹ * (t τ m.1 * η m.2) ∈ H)
    (Q : Subgroup H) (hQ : ∀ h : H, h ∈ Q ↔ y⁻¹ * (h : G) * y ∈ H) (hcm : HasCompleteMapping Q)
    (Qx : Subgroup H) (hQx : ∀ h : H, h ∈ Qx ↔ x⁻¹ * (h : G) * x ∈ H)
    (M : Subgroup Qx) [M.Normal]
    (hM : ∀ g : Qx, g ∈ M ↔ ∃ p q, ((g : H) : G) = t τ p * (x * t τ q * x⁻¹))
    (hcmD : HasCompleteMapping (Qx ⧸ M) ∨
      HasCompleteMapping ((Qx ⧸ M) × Multiplicative (ZMod (6 * a))))
    (μ : Equiv.Perm (ZMod n)) (hμ : ∀ o, μ (μ o) = o) (hμ0 : ∀ o, μ o ≠ o)
    (relX : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * x = t τ p * η (μ o) * k)
    (relY : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * y = t τ p * η (μ o) * k) :
    CircleList τ (dc H x ∪ dc H y) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have xx : x ∈ dc H x := ⟨1, one_mem _, 1, one_mem _, by group⟩
  have dcH : ∀ (w : G) (h k : H), w ∈ dc H x → (h : G) * w * k ∈ dc H x := by
    rintro w h k ⟨h', hh, k', kk, rfl⟩
    exact ⟨h * h', mul_mem h.2 hh, k' * k, mul_mem kk k.2, by group⟩
  have apos : 0 < a := by
    obtain ⟨m, -⟩ := targX x xx
    exact Fin.pos m.1.1
  have memX : ∀ i, (α i : G) * x ∈ dc H x := fun i => by
    have := dcH x (α i) 1 xx
    rwa [OneMemClass.coe_one, mul_one] at this
  have memZ : ∀ i, (α i : G) * (x * y) ∈ dc H x := fun i => by
    have := dcH (x * y) (α i) 1 hz
    rwa [OneMemClass.coe_one, mul_one] at this
  have axz : Axis τ H (x * y) := ax.double τ H hA hz
  have ax' : Axis τ H x⁻¹ := ax.double τ H hA hx
  -- the colouring of the orbits of targets
  obtain ⟨κ, hκ⟩ : ∃ κ : ZMod n → Bool, ∀ o, κ (μ o) = !κ o := by
    let e : ZMod n ≃ Fin n := Finite.equivFinOfCardEq (Nat.card_zmod n)
    refine ⟨fun o => decide (e o < e (μ o)), fun o => ?_⟩
    change decide (e (μ o) < e (μ (μ o))) = !decide (e o < e (μ o))
    rw [hμ]
    have ne : e o ≠ e (μ o) := fun h => hμ0 o (e.injective h).symm
    rcases lt_or_gt_of_ne ne with h | h
    · simp [h, not_lt.2 h.le]
    · simp [h, not_lt.2 h.le]
  -- the matchings
  let ix : Fin (6 * a) ≃ (Fin a × Fin 3) × Bool :=
    Fintype.equivOfCardEq (by simp; omega)
  let tg : Fin (6 * a) → G := fun o => (α (ix o).1 : G) * cond (ix o).2 (x * y) x
  have tg_mem : ∀ o, tg o ∈ dc H x := by
    intro o
    simp only [tg]
    cases (ix o).2
    exacts [memX _, memZ _]
  have targ : ∀ g ∈ dc H x, ∃! o, g⁻¹ * tg o ∈ H := by
    intro g hg
    obtain ⟨m, hm, uniq⟩ := targX g hg
    refine ⟨ix.symm m, ?_, fun o ho => ?_⟩
    · simpa only [tg, ix.apply_symm_apply] using hm
    · rw [← uniq (ix o) ho, ix.symm_apply_apply]
  obtain ⟨σ, hσ⟩ := state_matchings τ H hA x hx ax ax' a apos tg tg_mem targ Qx hQx M hM hcmD
  obtain ⟨π, hπ, rev⟩ := step_matchings τ H hA y hy n η memY targY Q hQ hcm
  refine exchange_list_of_matchings τ hτ H hA x y a n han hx hy ax axz α memX memZ targX η memY targY π hπ
    (fun i b => ?_) σ hσ μ hμ κ hκ relX relY
  exact rev (Exchange.step n i false) b

/-- **Exchanging two orbits** (`all:exchange` with the filling of `all:circle`), with the matchings
derived.  The data are those of the paper's hypotheses: the axes of the targets of `X`; the matching of
the targets of `X` by one ordered orbital (`α`); free `A`-orbits of targets of `Y`, matched by `μ` with
both relative types; a complete mapping of the stabilizer `Q` of the `Y` seed and, as in `all:biset`,
of the effective group `D = Qx ⧸ A (x A x⁻¹)` of the `X` seed or of `D × C_{6a}`.  `exchange_of_even`
replaces the last hypothesis by the paper's "`p/9` even", assuming Hall–Paige. -/
theorem exchange (hτ : Function.Injective τ) (H : Subgroup G) [Finite H]
    [(τ.range.subgroupOf H).Normal] (hA : τ.range ≤ H) (x y : G) (a n : ℕ) (han : 2 * a + 2 ≤ n)
    (hx : x⁻¹ ∈ dc H x) (hy : y⁻¹ ∈ dc H y) (hz : x * y ∈ dc H x) (ax : Axis τ H x)
    (α : Fin a × Fin 3 → H)
    (targX : ∀ g ∈ dc H x, ∃! m : (Fin a × Fin 3) × Bool,
      g⁻¹ * ((α m.1 : G) * cond m.2 (x * y) x) ∈ H)
    (η : ZMod n → G) (memY : ∀ o, η o ∈ dc H y)
    (targY : ∀ g ∈ dc H y, ∃! m : ZMod 3 × ZMod n, g⁻¹ * (t τ m.1 * η m.2) ∈ H)
    (Q : Subgroup H) (hQ : ∀ h : H, h ∈ Q ↔ y⁻¹ * (h : G) * y ∈ H) (hcm : HasCompleteMapping Q)
    (Qx : Subgroup H) (hQx : ∀ h : H, h ∈ Qx ↔ x⁻¹ * (h : G) * x ∈ H)
    (M : Subgroup Qx) [M.Normal]
    (hM : ∀ g : Qx, g ∈ M ↔ ∃ p q, ((g : H) : G) = t τ p * (x * t τ q * x⁻¹))
    (hcmD : HasCompleteMapping (Qx ⧸ M) ∨
      HasCompleteMapping ((Qx ⧸ M) × Multiplicative (ZMod (6 * a))))
    (μ : Equiv.Perm (ZMod n)) (hμ : ∀ o, μ (μ o) = o) (hμ0 : ∀ o, μ o ≠ o)
    (relX : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * x = t τ p * η (μ o) * k)
    (relY : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * y = t τ p * η (μ o) * k) :
    Fills (Fin 8) (dc H x ∪ dc H y) :=
  (exchange_list τ hτ H hA x y a n han hx hy hz ax α targX η memY targY Q hQ hcm Qx hQx M hM hcmD μ hμ hμ0 relX relY).fills_eight τ

/-- The five-point filling of `all:circle` from the same list. -/
theorem exchange_five (hτ : Function.Injective τ) (H : Subgroup G) [Finite H]
    [(τ.range.subgroupOf H).Normal] (hA : τ.range ≤ H) (x y : G) (a n : ℕ) (han : 2 * a + 2 ≤ n)
    (hx : x⁻¹ ∈ dc H x) (hy : y⁻¹ ∈ dc H y) (hz : x * y ∈ dc H x) (ax : Axis τ H x)
    (α : Fin a × Fin 3 → H)
    (targX : ∀ g ∈ dc H x, ∃! m : (Fin a × Fin 3) × Bool,
      g⁻¹ * ((α m.1 : G) * cond m.2 (x * y) x) ∈ H)
    (η : ZMod n → G) (memY : ∀ o, η o ∈ dc H y)
    (targY : ∀ g ∈ dc H y, ∃! m : ZMod 3 × ZMod n, g⁻¹ * (t τ m.1 * η m.2) ∈ H)
    (Q : Subgroup H) (hQ : ∀ h : H, h ∈ Q ↔ y⁻¹ * (h : G) * y ∈ H) (hcm : HasCompleteMapping Q)
    (Qx : Subgroup H) (hQx : ∀ h : H, h ∈ Qx ↔ x⁻¹ * (h : G) * x ∈ H)
    (M : Subgroup Qx) [M.Normal]
    (hM : ∀ g : Qx, g ∈ M ↔ ∃ p q, ((g : H) : G) = t τ p * (x * t τ q * x⁻¹))
    (hcmD : HasCompleteMapping (Qx ⧸ M) ∨
      HasCompleteMapping ((Qx ⧸ M) × Multiplicative (ZMod (6 * a))))
    (μ : Equiv.Perm (ZMod n)) (hμ : ∀ o, μ (μ o) = o) (hμ0 : ∀ o, μ o ≠ o)
    (relX : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * x = t τ p * η (μ o) * k)
    (relY : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * y = t τ p * η (μ o) * k) :
    Fills (Fin 5) (dc H x ∪ dc H y) :=
  (exchange_list τ hτ H hA x y a n han hx hy hz ax α targX η memY targY Q hQ hcm Qx hQx M hM hcmD μ hμ hμ0 relX relY).fills_five τ

/-- **The list of `all:exchange`** with the paper's parity hypothesis (see `exchange_of_even`). -/
theorem exchange_list_of_even (hHP : Division.HallPaige.{u}) (hτ : Function.Injective τ) (H : Subgroup G) [Finite H]
    [(τ.range.subgroupOf H).Normal] (hA : τ.range ≤ H) (x y : G) (a n : ℕ) (han : 2 * a + 2 ≤ n)
    (hx : x⁻¹ ∈ dc H x) (hy : y⁻¹ ∈ dc H y) (hz : x * y ∈ dc H x) (ax : Axis τ H x)
    (α : Fin a × Fin 3 → H)
    (targX : ∀ g ∈ dc H x, ∃! m : (Fin a × Fin 3) × Bool,
      g⁻¹ * ((α m.1 : G) * cond m.2 (x * y) x) ∈ H)
    (η : ZMod n → G) (memY : ∀ o, η o ∈ dc H y)
    (targY : ∀ g ∈ dc H y, ∃! m : ZMod 3 × ZMod n, g⁻¹ * (t τ m.1 * η m.2) ∈ H)
    (Q : Subgroup H) (hQ : ∀ h : H, h ∈ Q ↔ y⁻¹ * (h : G) * y ∈ H) (hcm : HasCompleteMapping Q)
    (Qx : Subgroup H) (hQx : ∀ h : H, h ∈ Qx ↔ x⁻¹ * (h : G) * x ∈ H)
    (M : Subgroup Qx) [M.Normal]
    (hM : ∀ g : Qx, g ∈ M ↔ ∃ p q, ((g : H) : G) = t τ p * (x * t τ q * x⁻¹))
    (heven : Even (Nat.card (Qx ⧸ M)))
    (μ : Equiv.Perm (ZMod n)) (hμ : ∀ o, μ (μ o) = o) (hμ0 : ∀ o, μ o ≠ o)
    (relX : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * x = t τ p * η (μ o) * k)
    (relY : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * y = t τ p * η (μ o) * k) :
    CircleList τ (dc H x ∪ dc H y) := by
  have xx : x ∈ dc H x := ⟨1, one_mem _, 1, one_mem _, by group⟩
  have apos : 0 < a := by
    obtain ⟨m, -⟩ := targX x xx
    exact Fin.pos m.1.1
  have : NeZero (6 * a) := ⟨by omega⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨d, hd⟩ := exists_prime_orderOf_dvd_card' (G := Qx ⧸ M) 2 (even_iff_two_dvd.1 heven)
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := Multiplicative (ZMod (6 * a))) 2 (by
    change 2 ∣ Nat.card (ZMod (6 * a))
    rw [Nat.card_zmod]
    omega)
  let V : Subgroup ((Qx ⧸ M) × Multiplicative (ZMod (6 * a))) :=
    (Subgroup.zpowers d).prod (Subgroup.zpowers c)
  have sq : ∀ v : V, v ^ 2 = 1 := by
    rintro ⟨⟨u, w⟩, hu, hw⟩
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hu
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hw
    have d2 : d ^ 2 = 1 := by rw [← hd]; exact pow_orderOf_eq_one d
    have c2 : c ^ 2 = 1 := by rw [← hc]; exact pow_orderOf_eq_one c
    change d ^ i = u at hi
    change c ^ j = w at hj
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change u ^ 2 = 1
      rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm i, zpow_mul, zpow_natCast, d2, one_zpow]
    · change w ^ 2 = 1
      rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast, c2, one_zpow]
  have V2 : IsPGroup 2 V := fun v => ⟨1, by rw [pow_one]; exact sq v⟩
  have cardV : Nat.card V = 4 := by
    have e : V ≃ Subgroup.zpowers d × Subgroup.zpowers c :=
      (Subgroup.prodEquiv _ _).toEquiv
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, hd, hc]
  have Vc : ¬ IsCyclic V := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_generator
    have h1 : orderOf g = 4 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, cardV]
    have h2 := orderOf_dvd_of_pow_eq_one (sq g)
    rw [h1] at h2
    omega
  exact exchange_list τ hτ H hA x y a n han hx hy hz ax α targX η memY targY Q hQ hcm Qx hQx M hM
    (Or.inr (AffineCells.complete_of_noncyclic hHP V V2 Vc)) μ hμ hμ0 relX relY

/-- **`all:exchange` with the paper's parity hypothesis.**  "`p/9` even" is `Even (Nat.card (Qx ⧸ M))`;
the group `D × C_{6a}` then contains a Klein four-group, so Hall–Paige gives its complete mapping. -/
theorem exchange_of_even (hHP : Division.HallPaige.{u}) (hτ : Function.Injective τ) (H : Subgroup G) [Finite H]
    [(τ.range.subgroupOf H).Normal] (hA : τ.range ≤ H) (x y : G) (a n : ℕ) (han : 2 * a + 2 ≤ n)
    (hx : x⁻¹ ∈ dc H x) (hy : y⁻¹ ∈ dc H y) (hz : x * y ∈ dc H x) (ax : Axis τ H x)
    (α : Fin a × Fin 3 → H)
    (targX : ∀ g ∈ dc H x, ∃! m : (Fin a × Fin 3) × Bool,
      g⁻¹ * ((α m.1 : G) * cond m.2 (x * y) x) ∈ H)
    (η : ZMod n → G) (memY : ∀ o, η o ∈ dc H y)
    (targY : ∀ g ∈ dc H y, ∃! m : ZMod 3 × ZMod n, g⁻¹ * (t τ m.1 * η m.2) ∈ H)
    (Q : Subgroup H) (hQ : ∀ h : H, h ∈ Q ↔ y⁻¹ * (h : G) * y ∈ H) (hcm : HasCompleteMapping Q)
    (Qx : Subgroup H) (hQx : ∀ h : H, h ∈ Qx ↔ x⁻¹ * (h : G) * x ∈ H)
    (M : Subgroup Qx) [M.Normal]
    (hM : ∀ g : Qx, g ∈ M ↔ ∃ p q, ((g : H) : G) = t τ p * (x * t τ q * x⁻¹))
    (heven : Even (Nat.card (Qx ⧸ M)))
    (μ : Equiv.Perm (ZMod n)) (hμ : ∀ o, μ (μ o) = o) (hμ0 : ∀ o, μ o ≠ o)
    (relX : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * x = t τ p * η (μ o) * k)
    (relY : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * y = t τ p * η (μ o) * k) :
    Fills (Fin 8) (dc H x ∪ dc H y) :=
  (exchange_list_of_even τ hHP hτ H hA x y a n han hx hy hz ax α targX η memY targY Q hQ hcm Qx hQx M hM heven μ hμ hμ0 relX relY).fills_eight τ

/-- The five-point filling of `all:circle` from the same list. -/
theorem exchange_five_of_even (hHP : Division.HallPaige.{u}) (hτ : Function.Injective τ) (H : Subgroup G) [Finite H]
    [(τ.range.subgroupOf H).Normal] (hA : τ.range ≤ H) (x y : G) (a n : ℕ) (han : 2 * a + 2 ≤ n)
    (hx : x⁻¹ ∈ dc H x) (hy : y⁻¹ ∈ dc H y) (hz : x * y ∈ dc H x) (ax : Axis τ H x)
    (α : Fin a × Fin 3 → H)
    (targX : ∀ g ∈ dc H x, ∃! m : (Fin a × Fin 3) × Bool,
      g⁻¹ * ((α m.1 : G) * cond m.2 (x * y) x) ∈ H)
    (η : ZMod n → G) (memY : ∀ o, η o ∈ dc H y)
    (targY : ∀ g ∈ dc H y, ∃! m : ZMod 3 × ZMod n, g⁻¹ * (t τ m.1 * η m.2) ∈ H)
    (Q : Subgroup H) (hQ : ∀ h : H, h ∈ Q ↔ y⁻¹ * (h : G) * y ∈ H) (hcm : HasCompleteMapping Q)
    (Qx : Subgroup H) (hQx : ∀ h : H, h ∈ Qx ↔ x⁻¹ * (h : G) * x ∈ H)
    (M : Subgroup Qx) [M.Normal]
    (hM : ∀ g : Qx, g ∈ M ↔ ∃ p q, ((g : H) : G) = t τ p * (x * t τ q * x⁻¹))
    (heven : Even (Nat.card (Qx ⧸ M)))
    (μ : Equiv.Perm (ZMod n)) (hμ : ∀ o, μ (μ o) = o) (hμ0 : ∀ o, μ o ≠ o)
    (relX : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * x = t τ p * η (μ o) * k)
    (relY : ∀ o, ∃ p : ZMod 3, ∃ h k : H, η o * h * y = t τ p * η (μ o) * k) :
    Fills (Fin 5) (dc H x ∪ dc H y) :=
  (exchange_list_of_even τ hHP hτ H hA x y a n han hx hy hz ax α targX η memY targY Q hQ hcm Qx hQx M hM heven μ hμ hμ0 relX relY).fills_five τ

end ExchangeCells

end HPA

end
