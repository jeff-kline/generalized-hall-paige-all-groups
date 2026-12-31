-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Arrows
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # The groupoid of patterns (`all:arrows`)

**This file treats only the case in which `K` fixes the positions.**  In the paper `K` also permutes
them; see `HPA.PatternsMoving`.

The paper fixes a `K`-orbit of patterns; a pattern names a type at each position, and a type carries
objects and graded arrows.  Here the patterns are a finite set `Pat` with a transitive action of a finite
group `K`.  At a position `j` there is a finite groupoid `H j` of *local objects*; `pat j X` is the
pattern of the local object `X`, and `deg j f : K` is the grade of an arrow `f`, which carries the pattern
of its source to the pattern of its target.  Every ordered pair of local objects has exactly `c j > 0`
arrows of every grade carrying the first pattern to the second.  (At an inside position there is one
local object over each pattern.)

An object of the total groupoid is a pattern with a local object over it at every position, and an arrow
is a grade `k` with an arrow of grade `k` at every position.  `rows_of_patterns` proves that it is finite
and connected, that it has `M = e · m` objects (`e = |Pat|`, `m = ∏_j m_j`, `m_j` the number of local
objects at `j` over one pattern; `m_j` may depend on the pattern, the product `m` is assumed not to),
that the loop
group at the base object maps onto the stabilizer of its pattern with kernel the product of the local
grade-zero loop groups, that `R = loops × C_M` has `|K| ∏_j (m_j c_j)` elements, and that a design over
`R` gives rows of composable arrows covering every arrow equally often.

Outside: the statement that `R` is admitted (to be read off the kernel and the image). -/

@[expose] public section

universe u

namespace HPA

open HPT CategoryTheory

namespace Patterns

variable {K Pat J : Type u} [Group K] [MulAction K Pat] {H : J → Type u} [∀ j, Groupoid.{u} (H j)]

/-- The local data at all positions. -/
structure Data (K Pat : Type u) [Group K] [MulAction K Pat] {J : Type u} (H : J → Type u)
    [∀ j, Groupoid.{u} (H j)] where
  /-- The pattern of a local object. -/
  pat : ∀ j, H j → Pat
  /-- The grade of a local arrow. -/
  deg : ∀ j {X Y : H j}, (X ⟶ Y) → K
  /-- Grades multiply (composition is written in diagrammatic order). -/
  deg_comp : ∀ j {X Y Z : H j} (f : X ⟶ Y) (g : Y ⟶ Z), deg j (f ≫ g) = deg j g * deg j f
  /-- An arrow of grade `k` carries the pattern of its source to the pattern of its target. -/
  deg_smul : ∀ j {X Y : H j} (f : X ⟶ Y), deg j f • pat j X = pat j Y

variable (D : Data K Pat H)

theorem deg_id (j : J) (X : H j) : D.deg j (𝟙 X) = 1 := by
  have h := D.deg_comp j (𝟙 X) (𝟙 X)
  rw [Category.id_comp] at h
  exact left_eq_mul.1 h

theorem deg_inv (j : J) {X Y : H j} (f : X ⟶ Y) : D.deg j (Groupoid.inv f) = (D.deg j f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← D.deg_comp, Groupoid.comp_inv, deg_id]

/-- An object of the total groupoid. -/
structure Obj (D : Data K Pat H) where
  /-- The pattern. -/
  P : Pat
  /-- The local object at each position. -/
  x : ∀ j, H j
  /-- It lies over the pattern. -/
  lies : ∀ j, D.pat j (x j) = P

/-- An arrow of the total groupoid. -/
@[ext]
structure Arr {D : Data K Pat H} (A B : Obj D) where
  /-- The grade. -/
  k : K
  /-- It carries the pattern of the source to that of the target. -/
  smul : k • A.P = B.P
  /-- The local arrows. -/
  f : ∀ j, A.x j ⟶ B.x j
  /-- They all have the grade `k`. -/
  grade : ∀ j, D.deg j (f j) = k

instance : Groupoid.{u} (Obj D) where
  Hom A B := Arr A B
  id A := ⟨1, one_smul _ _, fun _ => 𝟙 _, fun j => deg_id D j _⟩
  comp {A B C} a b := ⟨b.k * a.k, by rw [mul_smul, a.smul, b.smul], fun j => a.f j ≫ b.f j,
    fun j => by rw [D.deg_comp, a.grade, b.grade]⟩
  id_comp a := Arr.ext (mul_one _) (funext fun _ => Category.id_comp _)
  comp_id a := Arr.ext (one_mul _) (funext fun _ => Category.comp_id _)
  assoc a b c := Arr.ext (mul_assoc _ _ _).symm (funext fun _ => Category.assoc _ _ _)
  inv {A B} a := ⟨a.k⁻¹, by rw [← a.smul, inv_smul_smul], fun j => Groupoid.inv (a.f j),
    fun j => by rw [deg_inv, a.grade]⟩
  inv_comp a := Arr.ext (mul_inv_cancel _) (funext fun _ => Groupoid.inv_comp _)
  comp_inv a := Arr.ext (inv_mul_cancel _) (funext fun _ => Groupoid.comp_inv _)

/-- The grade as a homomorphism on the local loop group. -/
def locDeg (j : J) (X : H j) : End X →* K where
  toFun f := D.deg j f.asHom
  map_one' := deg_id D j X
  map_mul' x y := by
    change D.deg j (y.asHom ≫ x.asHom) = _
    rw [D.deg_comp]

/-- The grade as a homomorphism on the loop group of an object. -/
def loopDeg (o : Obj D) : End o →* K where
  toFun a := a.asHom.k
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The grades of the loops are the stabilizer of the pattern. -/
theorem range_loopDeg {c : J → ℕ} (hc : ∀ j, 0 < c j)
    (avail : ∀ j (X Y : H j) (k : K), k • D.pat j X = D.pat j Y →
      Nat.card {f : X ⟶ Y // D.deg j f = k} = c j) (o : Obj D) :
    (loopDeg D o).range = MulAction.stabilizer K o.P := by
  ext k
  constructor
  · rintro ⟨a, rfl⟩
    exact a.asHom.smul
  · intro hk
    have hk' : k • o.P = o.P := hk
    have : ∀ j, ∃ f : o.x j ⟶ o.x j, D.deg j f = k := by
      intro j
      have h := avail j (o.x j) (o.x j) k (by rw [o.lies]; exact hk')
      have : Nat.card {f : o.x j ⟶ o.x j // D.deg j f = k} ≠ 0 := by
        have := hc j
        omega
      obtain ⟨⟨f, hf⟩⟩ := (Nat.card_ne_zero.1 this).1
      exact ⟨f, hf⟩
    choose f hf using this
    exact ⟨End.of (⟨k, hk', f, hf⟩ : Arr o o), rfl⟩

/-- The kernel of the grade is the product of the local grade-zero loop groups. -/
def kerEquiv (o : Obj D) : (loopDeg D o).ker ≃* ∀ j, (locDeg D j (o.x j)).ker where
  toFun a j := ⟨End.of (a.1.asHom.f j), MonoidHom.mem_ker.2 (by
    change D.deg j (a.1.asHom.f j) = 1
    rw [a.1.asHom.grade]
    exact a.2)⟩
  invFun g := ⟨End.of (⟨1, one_smul _ _, fun j => (g j).1.asHom, fun j => (g j).2⟩ : Arr o o), rfl⟩
  left_inv a := by
    have h : a.1.asHom.k = 1 := MonoidHom.mem_ker.1 a.2
    refine Subtype.ext (End.ext_iff.2 ?_)
    exact show @Eq (Arr o o)
        ⟨1, one_smul _ _, a.1.asHom.f, fun j => (a.1.asHom.grade j).trans h⟩ a.1.asHom from
      Arr.ext h.symm rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- **Rows from patterns, fixed positions** (`all:arrows` when `K` fixes every position).  The paper's
`K` permutes the positions; that case is `rows_of_moving_patterns` in `HPA.PatternsMoving`. -/
theorem rows_of_patterns [Finite K] [Finite Pat] [Nonempty Pat] [MulAction.IsPretransitive K Pat]
    [Finite J] [∀ j, Finite (H j)] [∀ j (X Y : H j), Finite (X ⟶ Y)]
    (c : J → ℕ) (m : Pat → J → ℕ) (hc : ∀ j, 0 < c j) (hm : ∀ P j, 0 < m P j)
    (avail : ∀ j (X Y : H j) (k : K), k • D.pat j X = D.pat j Y →
      Nat.card {f : X ⟶ Y // D.deg j f = k} = c j)
    (objects : ∀ j P, Nat.card {X : H j // D.pat j X = P} = m P j)
    (same : ∀ P Q : Pat, ∏ᶠ j, m P j = ∏ᶠ j, m Q j) (o : Obj D) :
    (∀ A B : Obj D, Nonempty (A ⟶ B)) ∧
    Nat.card (Obj D) = Nat.card Pat * ∏ᶠ j, m o.P j ∧
    Nat.card (End o) * Nat.card Pat = Nat.card K * ∏ᶠ j, c j ∧
    Nat.card (End o × Multiplicative (ZMod (Nat.card (Obj D)))) = Nat.card K * ∏ᶠ j, m o.P j * c j ∧
    ∀ {P ι : Type u} [Finite ι] (S : ι → Finset P)
      (g : ι → P → End o × Multiplicative (ZMod (Nat.card (Obj D)))) (t : ℕ), IsDesign S g t →
      ∃ (obj : ι × ZMod (Nat.card (Obj D)) → P → Obj D)
        (f : ∀ (ρ : ι × ZMod (Nat.card (Obj D))) (i j : P), obj ρ j ⟶ obj ρ i),
        (∀ ρ i, f ρ i i = 𝟙 _) ∧ (∀ ρ i j k, f ρ j k ≫ f ρ i j = f ρ i k) ∧
        ∀ i j : P, i ≠ j → ∀ (A B : Obj D) (a : B ⟶ A),
          Nat.card {ρ : ι × ZMod (Nat.card (Obj D)) // i ∈ S ρ.1 ∧ j ∈ S ρ.1 ∧
            (⟨obj ρ j, obj ρ i, f ρ i j⟩ : Σ X Y : Obj D, (X ⟶ Y)) = ⟨B, A, a⟩} = t := by
  cases nonempty_fintype J
  have conn : ∀ A B : Obj D, Nonempty (A ⟶ B) := by
    intro A B
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K A.P B.P
    have : ∀ j, ∃ f : A.x j ⟶ B.x j, D.deg j f = k := by
      intro j
      have h := avail j (A.x j) (B.x j) k (by rw [A.lies, B.lies]; exact hk)
      have : Nat.card {f : A.x j ⟶ B.x j // D.deg j f = k} ≠ 0 := by
        have := hc j
        omega
      obtain ⟨⟨f, hf⟩⟩ := (Nat.card_ne_zero.1 this).1
      exact ⟨f, hf⟩
    choose f hf using this
    exact ⟨⟨k, hk, f, hf⟩⟩
  have eObj : Obj D ≃ Σ P : Pat, ∀ j, {X : H j // D.pat j X = P} :=
    { toFun := fun A => ⟨A.P, fun j => ⟨A.x j, A.lies j⟩⟩
      invFun := fun z => ⟨z.1, fun j => (z.2 j).1, fun j => (z.2 j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite (Obj D) := Finite.of_equiv _ eObj.symm
  cases nonempty_fintype Pat
  have same' : ∀ P : Pat, ∏ j, m P j = ∏ j, m o.P j := fun P => by
    simpa only [finprod_eq_prod_of_fintype] using same P o.P
  have hObj : Nat.card (Obj D) = Nat.card Pat * ∏ j, m o.P j := by
    rw [Nat.card_congr eObj, Nat.card_sigma]
    simp only [Nat.card_pi, objects, same', Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card]
  have : NeZero (Nat.card (Obj D)) := ⟨by
    rw [hObj]
    exact Nat.mul_ne_zero Nat.card_pos.ne' (Finset.prod_ne_zero_iff.2 fun j _ => (hm o.P j).ne')⟩
  have eEnd : End o ≃ Σ k : MulAction.stabilizer K o.P,
      ∀ j, {f : o.x j ⟶ o.x j // D.deg j f = (k : K)} :=
    { toFun := fun a => ⟨⟨a.asHom.k, a.asHom.smul⟩, fun j => ⟨a.asHom.f j, a.asHom.grade j⟩⟩
      invFun := fun z => End.of (⟨z.1.1, z.1.2, fun j => (z.2 j).1, fun j => (z.2 j).2⟩ : Arr o o)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite (End o) := Finite.of_equiv _ eEnd.symm
  cases nonempty_fintype (MulAction.stabilizer K o.P)
  have hEnd : Nat.card (End o) = Nat.card (MulAction.stabilizer K o.P) * ∏ j, c j := by
    have h : ∀ (k : MulAction.stabilizer K o.P) (j : J),
        Nat.card {f : o.x j ⟶ o.x j // D.deg j f = (k : K)} = c j := fun k j =>
      avail j _ _ _ (by rw [o.lies]; exact k.2)
    rw [Nat.card_congr eEnd, Nat.card_sigma]
    simp only [Nat.card_pi, h, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card]
  have orbit : Nat.card (MulAction.stabilizer K o.P) * Nat.card Pat = Nat.card K := by
    have h := MulAction.index_stabilizer_of_transitive K o.P
    rw [← h]
    exact Subgroup.card_mul_index _
  have hloop : Nat.card (End o) * Nat.card Pat = Nat.card K * ∏ j, c j := by
    rw [hEnd, ← orbit]
    ring
  simp only [finprod_eq_prod_of_fintype]
  refine ⟨conn, hObj, hloop, ?_, fun S g t hd => Arrows.rows_of_design o (conn o) S g t hd⟩
  have h2 : Nat.card (Multiplicative (ZMod (Nat.card (Obj D)))) = Nat.card (Obj D) :=
    Nat.card_zmod _
  rw [Nat.card_prod, h2, hObj, Finset.prod_mul_distrib, ← mul_assoc, hloop]
  ring

end Patterns

end HPA

end
