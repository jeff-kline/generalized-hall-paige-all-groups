-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.PatternsMoving

/-! # From formal arrows to a design over the group (the paragraph after `all:arrows`)

`F_of_rows` is the common last step: rows of three points, a set of labels on each pair of points of each
row, the sets on a pair running once through the group, and a list on the three sets of each row.
`F_of_lists` combines it with `all:arrows`: on each increasing pair `p < q` the elements of `Γ` are sorted
by the map `κ p q` into the arrows of a finite connected groupoid, the three fibres of every composable
pair of arrows carry a list, and there is a design over `R = End o × C_M` on `v` points; then `F v Γ`.
The partition needs no compatibility with products beyond the existence of the lists.

`listOn_of_positions` gives the list on a fibre which is a product over positions, from a list along each
component path; the middle step may permute the positions.  `F_of_position_lists` puts the two together,
and `F_of_moving_patterns` is the case of the groupoid built from patterns. -/

@[expose] public section

universe u

namespace HPA

open HPT CategoryTheory

namespace Assemble

/-- A list on three sets: rows `x * y = z` which run once through `X`, `Y` and `Z`. -/
def ListOn {Γ : Type u} [Mul Γ] (X Y Z : Set Γ) : Prop :=
  ∃ (Λ : Type u) (x y z : Λ → Γ), Set.BijOn x Set.univ X ∧ Set.BijOn y Set.univ Y ∧
    Set.BijOn z Set.univ Z ∧ ∀ l, x l * y l = z l

/-- **Rows with lists give a design.**  Row `r` has the three points `S r` and on each increasing pair of
them a set `Ω r p q`.  If on each increasing pair of points these sets partition `Γ`, and every row has a
list on its three sets, then `F v Γ`. -/
theorem F_of_rows {Γ : Type u} [Group Γ] [Finite Γ] {v : ℕ} {ρ : Type u} [Finite ρ]
    (S : ρ → Finset (Fin v)) (hS : ∀ r, (S r).card = 3) (Ω : ρ → Fin v → Fin v → Set Γ)
    (cover : ∀ p q, p < q → ∀ γ : Γ, ∃! r, p ∈ S r ∧ q ∈ S r ∧ γ ∈ Ω r p q)
    (lists : ∀ r p q s, p ∈ S r → q ∈ S r → s ∈ S r → p < q → q < s →
      ListOn (Ω r p q) (Ω r q s) (Ω r p s)) : F v Γ := by
  classical
  let e : ∀ r, Fin 3 → Fin v := fun r => (S r).orderEmbOfFin (hS r)
  have mono : ∀ r, StrictMono (e r) := fun r => ((S r).orderEmbOfFin (hS r)).strictMono
  have mem : ∀ r i, e r i ∈ S r := fun r i => (S r).orderEmbOfFin_mem (hS r) i
  have onto : ∀ r p, p ∈ S r → ∃ i, e r i = p := by
    intro r p hp
    have : p ∈ Set.range ((S r).orderEmbOfFin (hS r)) := by
      rw [Finset.range_orderEmbOfFin]
      exact hp
    exact this
  have L : ∀ r, ListOn (Ω r (e r 0) (e r 1)) (Ω r (e r 1) (e r 2)) (Ω r (e r 0) (e r 2)) := fun r =>
    lists r _ _ _ (mem r 0) (mem r 1) (mem r 2) (mono r (by decide)) (mono r (by decide))
  choose Λ x y z hx hy hz hm using L
  have : ∀ r, Finite (Λ r) := fun r =>
    Finite.of_injective (x r) fun a b h => (hx r).injOn trivial trivial h
  let g : (Σ r, Λ r) → Fin v → Γ := fun t p =>
    if p = e t.1 1 then (x t.1 t.2)⁻¹ else if p = e t.1 2 then (z t.1 t.2)⁻¹ else 1
  have g0 : ∀ t : Σ r, Λ r, g t (e t.1 0) = 1 := fun t => by
    have a : e t.1 0 ≠ e t.1 1 := (mono t.1 (by decide : (0 : Fin 3) < 1)).ne
    have b : e t.1 0 ≠ e t.1 2 := (mono t.1 (by decide : (0 : Fin 3) < 2)).ne
    simp only [g, ite_eq_right a, ite_eq_right b]
  have g1 : ∀ t : Σ r, Λ r, g t (e t.1 1) = (x t.1 t.2)⁻¹ := fun t => by
    simp only [g, ite_true]
  have g2 : ∀ t : Σ r, Λ r, g t (e t.1 2) = (z t.1 t.2)⁻¹ := fun t => by
    have a : e t.1 2 ≠ e t.1 1 := (mono t.1 (by decide : (1 : Fin 3) < 2)).ne'
    simp only [g, ite_eq_right a, ite_true]
  -- on each increasing pair of a row the quotient runs once through the set of the pair
  have key : ∀ r p q, p ∈ S r → q ∈ S r → p < q → ∃ w : Λ r → Γ,
      Set.BijOn w Set.univ (Ω r p q) ∧ ∀ l, g ⟨r, l⟩ p * (g ⟨r, l⟩ q)⁻¹ = w l := by
    intro r p q hp hq hpq
    obtain ⟨i, rfl⟩ := onto r p hp
    obtain ⟨j, rfl⟩ := onto r q hq
    have hij : i < j := (mono r).lt_iff_lt.1 hpq
    have cases : ∀ i j : Fin 3, i < j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 2 := by decide
    rcases cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨x r, hx r, fun l => ?_⟩
      rw [g0 ⟨r, l⟩, g1 ⟨r, l⟩, inv_inv, one_mul]
    · refine ⟨y r, hy r, fun l => ?_⟩
      rw [g1 ⟨r, l⟩, g2 ⟨r, l⟩, inv_inv, ← hm r l, inv_mul_cancel_left]
    · refine ⟨z r, hz r, fun l => ?_⟩
      rw [g0 ⟨r, l⟩, g2 ⟨r, l⟩, inv_inv, one_mul]
  have up : ∀ p q, p < q → ∀ γ : Γ,
      Nat.card {t : Σ r, Λ r // p ∈ S t.1 ∧ q ∈ S t.1 ∧ g t p * (g t q)⁻¹ = γ} = 1 := by
    intro p q hpq γ
    obtain ⟨r, ⟨hp, hq, hγ⟩, uniq⟩ := cover p q hpq γ
    obtain ⟨w, hw, hg⟩ := key r p q hp hq hpq
    obtain ⟨l, -, hl⟩ := hw.surjOn hγ
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨⟨r, l⟩, hp, hq, (hg l).trans hl⟩, ?_⟩
    rintro ⟨⟨r', l'⟩, hp', hq', h'⟩
    obtain ⟨w', hw', hg'⟩ := key r' p q hp' hq' hpq
    have hr : r' = r := uniq r' ⟨hp', hq', (h'.symm.trans (hg' l')) ▸ hw'.mapsTo trivial⟩
    subst hr
    have : l' = l := hw.injOn trivial trivial (((hg l').symm.trans h').trans hl.symm)
    subst this
    rfl
  refine ⟨Σ r, Λ r, inferInstance, fun t => S t.1, g, fun t => by rw [hS]; rfl, fun p q hpq γ => ?_⟩
  rcases lt_or_gt_of_ne hpq with h | h
  · exact up p q h γ
  · rw [← up q p h γ⁻¹]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)
    have e1 : g t p * (g t q)⁻¹ = γ ↔ g t q * (g t p)⁻¹ = γ⁻¹ := by
      rw [← inv_inj, mul_inv_rev, inv_inv]
    rw [e1]
    exact and_left_comm

section Groupoid

variable {Ob : Type u} [Groupoid.{u} Ob]

/-- An arrow with its two ends. -/
abbrev Arrow (Ob : Type u) [Groupoid.{u} Ob] := Σ X Y : Ob, (X ⟶ Y)

/-- **From formal arrows to a design** (the paragraph after `all:arrows`).  On each increasing pair
`p < q` the map `κ p q` sorts the elements of `Γ` into arrows `B ⟶ A`, `A` being the object at `p` and `B`
the object at `q`.  `lists` asks for a list on the three fibres of every composable pair; `h` is a design
over `R = End o × C_M`, `M = |Ob|`, on `v` points. -/
theorem F_of_lists [Finite Ob] [∀ X Y : Ob, Finite (X ⟶ Y)] (o : Ob)
    (hconn : ∀ A : Ob, Nonempty (o ⟶ A)) {Γ : Type u} [Group Γ] [Finite Γ] {v : ℕ}
    (κ : Fin v → Fin v → Γ → Arrow Ob)
    (lists : ∀ p q s : Fin v, p < q → q < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
      ListOn {γ | κ p q γ = ⟨B, A, a⟩} {γ | κ q s γ = ⟨C, B, b⟩} {γ | κ p s γ = ⟨C, A, b ≫ a⟩})
    (h : F v (End o × Multiplicative (ZMod (Nat.card Ob)))) : F v Γ := by
  classical
  have : Nonempty Ob := ⟨o⟩
  have : NeZero (Nat.card Ob) := ⟨Nat.card_pos.ne'⟩
  have : Finite (End o) := Finite.of_equiv (o ⟶ o) End.homEquiv.symm
  obtain ⟨ι, hι, S, g, hS, hd⟩ := h
  -- the points in the universe of `Ob`
  have hd' : IsDesign (P := ULift.{u} (Fin v)) (fun r => (S r).map Equiv.ulift.symm.toEmbedding)
      (fun r p => g r p.down) 1 := fun p q hpq x => by
    rw [← hd p.down q.down (fun h => hpq (congrArg ULift.up h)) x]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv]
    rfl
  obtain ⟨obj, f, -, comp, once⟩ := Arrows.rows_of_design o hconn _ _ 1 hd'
  refine F_of_rows (ρ := ι × ZMod (Nat.card Ob)) (fun r => S r.1) (fun r => hS r.1)
    (fun r p q => {γ | κ p q γ = ⟨obj r ⟨q⟩, obj r ⟨p⟩, f r ⟨p⟩ ⟨q⟩⟩}) (fun p q hpq γ => ?_)
    (fun r p q s _ _ _ hpq hqs => ?_)
  · obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.1
      (once ⟨p⟩ ⟨q⟩ (fun h => hpq.ne (congrArg ULift.down h)) (κ p q γ).2.1 (κ p q γ).1
        (κ p q γ).2.2)
    have m : ∀ (r : ι) (p : Fin v),
        (⟨p⟩ : ULift.{u} (Fin v)) ∈ (S r).map Equiv.ulift.symm.toEmbedding ↔ p ∈ S r := fun r p => by
      rw [Finset.mem_map_equiv]
      rfl
    refine ⟨x.1, ⟨(m _ _).1 x.2.1, (m _ _).1 x.2.2.1, x.2.2.2.symm⟩, fun r hr => ?_⟩
    exact congrArg Subtype.val (hx ⟨r, (m _ _).2 hr.1, (m _ _).2 hr.2.1, hr.2.2.symm⟩)
  · rw [← comp r ⟨p⟩ ⟨q⟩ ⟨s⟩]
    exact lists p q s hpq hqs _ _ _ _ _

end Groupoid

/-- **Lists position by position.**  `X`, `Y`, `Z` are the images of products over the positions `J` of
local sets `Ux`, `Uy`, `Uz`, assembled so that a locally multiplicative triple multiplies; `σ` is the
permutation by which the second factor moves the positions, so that the path through position `j` of `Y`
uses position `σ j` of `X`.  A local list along every path gives a list on `X`, `Y`, `Z`. -/
theorem listOn_of_positions {Γ : Type u} [Mul Γ] {J : Type u} (σ : Equiv.Perm J) {Ux Uy Uz : J → Type u}
    {X Y Z : Set Γ} (mX : (∀ j, Ux j) → Γ) (mY : (∀ j, Uy j) → Γ) (mZ : (∀ j, Uz j) → Γ)
    (bX : Set.BijOn mX Set.univ X) (bY : Set.BijOn mY Set.univ Y) (bZ : Set.BijOn mZ Set.univ Z)
    (R : ∀ j, Ux (σ j) → Uy j → Uz j → Prop)
    (mul : ∀ (x : ∀ j, Ux j) (y : ∀ j, Uy j) (z : ∀ j, Uz j),
      (∀ j, R j (x (σ j)) (y j) (z j)) → mX x * mY y = mZ z)
    (Λ : J → Type u) (x : ∀ j, Λ j → Ux (σ j)) (y : ∀ j, Λ j → Uy j) (z : ∀ j, Λ j → Uz j)
    (hx : ∀ j, Function.Bijective (x j)) (hy : ∀ j, Function.Bijective (y j))
    (hz : ∀ j, Function.Bijective (z j)) (hR : ∀ j l, R j (x j l) (y j l) (z j l)) :
    ListOn X Y Z := by
  classical
  let ex : (∀ j, Λ j) ≃ ∀ j, Ux j :=
    (Equiv.piCongrRight fun j => Equiv.ofBijective _ (hx j)).trans (Equiv.piCongrLeft Ux σ)
  let ey : (∀ j, Λ j) ≃ ∀ j, Uy j := Equiv.piCongrRight fun j => Equiv.ofBijective _ (hy j)
  let ez : (∀ j, Λ j) ≃ ∀ j, Uz j := Equiv.piCongrRight fun j => Equiv.ofBijective _ (hz j)
  have bij : ∀ {U : J → Type u} (e : (∀ j, Λ j) ≃ ∀ j, U j) (m : (∀ j, U j) → Γ) (W : Set Γ),
      Set.BijOn m Set.univ W → Set.BijOn (fun l => m (e l)) Set.univ W := by
    intro U e m W h
    exact h.comp (Set.bijOn_univ.2 e.bijective)
  refine ⟨∀ j, Λ j, fun l => mX (ex l), fun l => mY (ey l), fun l => mZ (ez l), bij ex mX X bX,
    bij ey mY Y bY, bij ez mZ Z bZ, fun l => mul _ _ _ fun j => ?_⟩
  have e : ex l (σ j) = x j (l j) := Equiv.piCongrLeft_apply_apply Ux σ _ j
  rw [e]
  exact hR j (l j)

/-- **Position by position, over a groupoid.**  The fibre of the arrow `a` on the pair `p < q` is the
product over the positions `J` of the local sets `U p q ⟨B, A, a⟩ j`, through `asm`.  `perm b` is the
permutation of the positions belonging to the second arrow of a composable pair, so positions may be
permuted.  `mul` says that locally multiplicative triples multiply, and `local_list` gives a list along
every component path. -/
theorem F_of_position_lists {Ob : Type u} [Groupoid.{u} Ob] [Finite Ob] [∀ X Y : Ob, Finite (X ⟶ Y)]
    (o : Ob) (hconn : ∀ A : Ob, Nonempty (o ⟶ A)) {Γ : Type u} [Group Γ] [Finite Γ] {v : ℕ}
    (κ : Fin v → Fin v → Γ → Arrow Ob) {J : Type u} (perm : Arrow Ob → Equiv.Perm J)
    (U : Fin v → Fin v → Arrow Ob → J → Type u)
    (asm : ∀ p q a, (∀ j, U p q a j) → Γ)
    (basm : ∀ p q, p < q → ∀ a, Set.BijOn (asm p q a) Set.univ {γ | κ p q γ = a})
    (R : ∀ (p q s : Fin v) (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B) (j : J),
      U p q ⟨B, A, a⟩ (perm ⟨C, B, b⟩ j) → U q s ⟨C, B, b⟩ j → U p s ⟨C, A, b ≫ a⟩ j → Prop)
    (mul : ∀ p q s : Fin v, p < q → q < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B)
      (x : ∀ j, U p q ⟨B, A, a⟩ j) (y : ∀ j, U q s ⟨C, B, b⟩ j) (z : ∀ j, U p s ⟨C, A, b ≫ a⟩ j),
      (∀ j, R p q s A B C a b j (x (perm ⟨C, B, b⟩ j)) (y j) (z j)) →
        asm p q _ x * asm q s _ y = asm p s _ z)
    (local_list : ∀ p q s : Fin v, p < q → q < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B) (j : J),
      ∃ (Λ : Type u) (x : Λ → U p q ⟨B, A, a⟩ (perm ⟨C, B, b⟩ j)) (y : Λ → U q s ⟨C, B, b⟩ j)
        (z : Λ → U p s ⟨C, A, b ≫ a⟩ j), Function.Bijective x ∧ Function.Bijective y ∧
        Function.Bijective z ∧ ∀ l, R p q s A B C a b j (x l) (y l) (z l))
    (h : F v (End o × Multiplicative (ZMod (Nat.card Ob)))) : F v Γ := by
  refine F_of_lists o hconn κ (fun p q s hpq hqs A B C a b => ?_) h
  choose Λ x y z hx hy hz hR using local_list p q s hpq hqs A B C a b
  exact listOn_of_positions (perm ⟨C, B, b⟩) (asm p q ⟨B, A, a⟩) (asm q s ⟨C, B, b⟩)
    (asm p s ⟨C, A, b ≫ a⟩) (basm p q hpq _) (basm q s hqs _) (basm p s (hpq.trans hqs) _)
    (R p q s A B C a b) (mul p q s hpq hqs A B C a b) Λ x y z hx hy hz hR

/-- **The groupoid built from patterns** (`all:arrows` with its following paragraph): `K` may permute the
positions.  The hypotheses on `D`, `c` and `m` are those of `rows_of_moving_patterns`. -/
theorem F_of_moving_patterns {K Pat J L : Type u} [Group K] [MulAction K Pat] [MulAction K J]
    [Groupoid.{u} L] (D : Patterns.Moving.Data K Pat J L) [Finite K] [Finite Pat] [Nonempty Pat]
    [MulAction.IsPretransitive K Pat] [Finite J] [Finite L] [∀ X Y : L, Finite (X ⟶ Y)]
    (c m : Pat → J → ℕ) (hc : ∀ P j, 0 < c P j) (hm : ∀ P j, 0 < m P j)
    (cinv : ∀ (k : K) P j, c (k • P) (k • j) = c P j)
    (minv : ∀ (k : K) P j, m (k • P) (k • j) = m P j)
    (avail : ∀ (X Y : L) (k : K), k • D.pos X = D.pos Y → k • D.pat X = D.pat Y →
      Nat.card {f : X ⟶ Y // D.deg f = k} = c (D.pat X) (D.pos X))
    (objects : ∀ P j, Nat.card {X : L // D.pat X = P ∧ D.pos X = j} = m P j) (o : Patterns.Moving.Obj D)
    {Γ : Type u} [Group Γ] [Finite Γ] {v : ℕ} (κ : Fin v → Fin v → Γ → Arrow (Patterns.Moving.Obj D))
    (lists : ∀ p q s : Fin v, p < q → q < s →
      ∀ (A B C : Patterns.Moving.Obj D) (a : B ⟶ A) (b : C ⟶ B),
      ListOn {γ | κ p q γ = ⟨B, A, a⟩} {γ | κ q s γ = ⟨C, B, b⟩} {γ | κ p s γ = ⟨C, A, b ≫ a⟩})
    (h : F v (End o × Multiplicative (ZMod (Nat.card (Patterns.Moving.Obj D))))) : F v Γ := by
  have conn := (Patterns.rows_of_moving_patterns D c m hc hm cinv minv avail objects o).1
  have : Finite (Patterns.Moving.Obj D) :=
    Finite.of_injective (fun A => (A.P, A.x)) fun A B e => by
      obtain ⟨P, x, _, _⟩ := A
      obtain ⟨Q, y, _, _⟩ := B
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl
  have : ∀ X Y : Patterns.Moving.Obj D, Finite (X ⟶ Y) := fun X Y => by
    refine Finite.of_injective (β := K × (∀ j j' : J, Option (Σ A B : L, (A ⟶ B))))
      (fun a : Patterns.Moving.Arr X Y =>
        (a.k, fun j j' => by
          classical
          exact if h : a.k • j = j' then some ⟨_, _, a.f j j' h⟩ else none)) fun a b e => ?_
    have hk : a.k = b.k := (Prod.mk.inj e).1
    refine Patterns.Moving.Arr.ext' (a := a) (b := b) hk fun j j' h h' => ?_
    have := congrFun (congrFun (Prod.mk.inj e).2 j) j'
    rw [dite_eq_left h, dite_eq_left h'] at this
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj this)).2)).2
  exact F_of_lists o (conn o) κ lists h

end Assemble

end HPA

end
