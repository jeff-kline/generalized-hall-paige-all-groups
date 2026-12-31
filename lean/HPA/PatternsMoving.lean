-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Patterns

/-! # Patterns with moving positions (`all:arrows`)

In the paper `K` permutes the positions: over a fixed `k` the permutation of the components is
prescribed, and along a product the permutations compose.  Here `K` acts on the set `J` of positions and
on the set `Pat` of patterns.  The local objects form one finite groupoid `L`; `pos X : J` and
`pat X : Pat` are the position and the pattern of `X`, and an arrow `f : X ⟶ Y` of grade `k` has
`k • pos X = pos Y` and `k • pat X = pat Y`.  There are `m P j > 0` local objects over the pattern `P` at
the position `j`, and `c P j > 0` arrows of each compatible grade between two local objects, the first one
over `(P, j)`; both counts are invariant under `K`.

An object of the total groupoid is a pattern with a local object over it at every position, and an arrow is
a grade `k` with an arrow of grade `k` from the object at `j` to the object at `k • j`, for every `j`.
`rows_of_moving_patterns` gives the conclusions of `all:arrows`; the independence of `∏ j, m P j` from the
pattern is proved.  `HPA.Patterns.rows_of_patterns` is the case where `K` fixes the positions.

Outside: the statement that `R` is admitted (to be read off the image of the grade, the stabilizer of the
pattern, and its kernel, the product of the local grade-one loop groups). -/

@[expose] public section

universe u

namespace HPA

open HPT CategoryTheory

namespace Patterns

namespace Moving

variable {K Pat J L : Type u} [Group K] [MulAction K Pat] [MulAction K J] [Groupoid.{u} L]

/-- The local data: positions, patterns and grades. -/
structure Data (K Pat J L : Type u) [Group K] [MulAction K Pat] [MulAction K J] [Groupoid.{u} L] where
  /-- The position of a local object. -/
  pos : L → J
  /-- The pattern of a local object. -/
  pat : L → Pat
  /-- The grade of a local arrow. -/
  deg : ∀ {X Y : L}, (X ⟶ Y) → K
  /-- Grades multiply (composition is written in diagrammatic order). -/
  deg_comp : ∀ {X Y Z : L} (f : X ⟶ Y) (g : Y ⟶ Z), deg (f ≫ g) = deg g * deg f
  /-- An arrow of grade `k` moves the position by `k`. -/
  deg_pos : ∀ {X Y : L} (f : X ⟶ Y), deg f • pos X = pos Y
  /-- An arrow of grade `k` moves the pattern by `k`. -/
  deg_pat : ∀ {X Y : L} (f : X ⟶ Y), deg f • pat X = pat Y

variable (D : Data K Pat J L)

theorem deg_id (X : L) : D.deg (𝟙 X) = 1 := by
  have h := D.deg_comp (𝟙 X) (𝟙 X)
  rw [Category.id_comp] at h
  exact left_eq_mul.1 h

theorem deg_inv {X Y : L} (f : X ⟶ Y) : D.deg (Groupoid.inv f) = (D.deg f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← D.deg_comp, Groupoid.comp_inv, deg_id]

theorem deg_eqToHom {X Y : L} (h : X = Y) : D.deg (eqToHom h) = 1 := by
  subst h
  exact deg_id D X

/-- An object of the total groupoid. -/
structure Obj (D : Data K Pat J L) where
  /-- The pattern. -/
  P : Pat
  /-- The local object at each position. -/
  x : J → L
  /-- It sits at that position. -/
  at_pos : ∀ j, D.pos (x j) = j
  /-- It lies over the pattern. -/
  lies : ∀ j, D.pat (x j) = P

/-- An arrow of the total groupoid.  The local arrow from position `j` goes to position `k • j`; it is
indexed by the target position `j'` with a proof of `k • j = j'`. -/
structure Arr {D : Data K Pat J L} (A B : Obj D) where
  /-- The grade. -/
  k : K
  /-- It carries the pattern of the source to that of the target. -/
  smul : k • A.P = B.P
  /-- The local arrows. -/
  f : ∀ j j' : J, k • j = j' → (A.x j ⟶ B.x j')
  /-- They all have the grade `k`. -/
  grade : ∀ j j' h, D.deg (f j j' h) = k

variable {D}

theorem Arr.f_congr {A B : Obj D} (a : Moving.Arr A B) {j₁ j₂ j' : J} (e : j₁ = j₂) (h₁ : a.k • j₁ = j')
    (h₂ : a.k • j₂ = j') : a.f j₁ j' h₁ = eqToHom (congrArg A.x e) ≫ a.f j₂ j' h₂ := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

theorem Arr.f_congr' {A B : Obj D} (a : Moving.Arr A B) {j j₁ j₂ : J} (e : j₁ = j₂) (h₁ : a.k • j = j₁)
    (h₂ : a.k • j = j₂) : a.f j j₁ h₁ ≫ eqToHom (congrArg B.x e) = a.f j j₂ h₂ := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

theorem Arr.ext' {A B : Obj D} {a b : Arr A B} (hk : a.k = b.k)
    (hf : ∀ j j' (h : a.k • j = j') (h' : b.k • j = j'), a.f j j' h = b.f j j' h') : a = b := by
  obtain ⟨k, s, f, g⟩ := a
  obtain ⟨k', s', f', g'⟩ := b
  dsimp only at hk hf
  subst hk
  have : f = f' := funext fun j => funext fun j' => funext fun h => hf j j' h h
  subst this
  rfl

/-- The identity arrow. -/
def Arr.one (A : Obj D) : Arr A A where
  k := 1
  smul := one_smul _ _
  f j _ h := eqToHom (congrArg A.x ((one_smul K j).symm.trans h))
  grade _ _ _ := deg_eqToHom D _

/-- Composition, in diagrammatic order. -/
def Arr.mul {A B C : Obj D} (a : Moving.Arr A B) (b : Arr B C) : Arr A C where
  k := b.k * a.k
  smul := by rw [mul_smul, a.smul, b.smul]
  f j j' h := a.f j (a.k • j) rfl ≫ b.f (a.k • j) j' ((mul_smul _ _ _).symm.trans h)
  grade j j' h := by rw [D.deg_comp, a.grade, b.grade]

/-- The inverse arrow. -/
def Arr.inverse {A B : Obj D} (a : Moving.Arr A B) : Arr B A where
  k := a.k⁻¹
  smul := by rw [← a.smul, inv_smul_smul]
  f j j' h := Groupoid.inv (a.f j' j (by rw [← h, smul_inv_smul]))
  grade j j' h := by rw [deg_inv, a.grade]

instance : Groupoid.{u} (Obj D) where
  Hom A B := Arr A B
  id A := Arr.one A
  comp a b := Arr.mul a b
  id_comp {A B} a := by
    refine Arr.ext' (mul_one _) fun j j' h h' => ?_
    exact (a.f_congr (one_smul K j).symm h' (by rw [one_smul]; exact h')).symm
  comp_id {A B} a := by
    refine Arr.ext' (one_mul _) fun j j' h h' => ?_
    exact a.f_congr' (j₁ := a.k • j) h' rfl h'
  assoc {A B C E} a b d := by
    refine Arr.ext' (mul_assoc _ _ _).symm fun j j' h h' => ?_
    have key : ∀ (j₁ j₂ : J) (e : j₁ = j₂) (h₁ : d.k • j₁ = j') (h₂ : d.k • j₂ = j')
        (h₃ : b.k • a.k • j = j₁) (h₄ : b.k • a.k • j = j₂),
        b.f (a.k • j) j₁ h₃ ≫ d.f j₁ j' h₁ = b.f (a.k • j) j₂ h₄ ≫ d.f j₂ j' h₂ := by
      intro j₁ j₂ e h₁ h₂ h₃ h₄
      subst e
      rfl
    change (a.f j (a.k • j) rfl ≫ b.f (a.k • j) ((b.k * a.k) • j) _) ≫ d.f ((b.k * a.k) • j) j' _ =
      a.f j (a.k • j) rfl ≫ (b.f (a.k • j) (b.k • a.k • j) rfl ≫ d.f (b.k • a.k • j) j' _)
    rw [Category.assoc]
    exact congrArg (a.f j (a.k • j) rfl ≫ ·) (key _ _ (mul_smul _ _ _) _ _ _ _)
  inv a := Arr.inverse a
  inv_comp {A B} a := by
    refine Arr.ext' (mul_inv_cancel _) fun j j' h h' => ?_
    have e : j = j' := (one_smul K j).symm.trans h'
    subst e
    have key : ∀ (i : J) (h₁ : a.k • i = j) (h₂ : a.k • i = j),
        Groupoid.inv (a.f i j h₁) ≫ a.f i j h₂ = 𝟙 (B.x j) := fun i _ _ => Groupoid.inv_comp _
    exact key (a.k⁻¹ • j) (smul_inv_smul _ _) _
  comp_inv {A B} a := by
    refine Arr.ext' (inv_mul_cancel _) fun j j' h h' => ?_
    have e : j = j' := (one_smul K j).symm.trans h'
    subst e
    have key : ∀ (i : J) (h₁ : a.k • j = i) (h₂ : a.k • j = i),
        a.f j i h₁ ≫ Groupoid.inv (a.f j i h₂) = 𝟙 (A.x j) := fun i h₁ _ => by
      exact Groupoid.comp_inv _
    exact key (a.k • j) rfl _

/-- The grade on the local loop group. -/
def locDeg (X : L) : End X →* K where
  toFun f := D.deg f.asHom
  map_one' := deg_id D X
  map_mul' x y := by
    change D.deg (y.asHom ≫ x.asHom) = _
    rw [D.deg_comp]

/-- The grade on the loop group of an object. -/
def loopDeg (o : Obj D) : End o →* K where
  toFun a := a.asHom.k
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A loop from a grade fixing the pattern and local arrows of that grade. -/
def ofLocal (o : Obj D) (k : K) (hk : k • o.P = o.P) (g : ∀ j, o.x j ⟶ o.x (k • j))
    (hg : ∀ j, D.deg (g j) = k) : Arr o o :=
  ⟨k, hk, fun j _ h => g j ≫ eqToHom (congrArg o.x h), fun j _ h => by
    rw [D.deg_comp, Moving.deg_eqToHom, one_mul, hg]⟩

theorem ofLocal_f (o : Obj D) (a : Arr o o) :
    ofLocal o a.k a.smul (fun j => a.f j (a.k • j) rfl) (fun _ => a.grade _ _ _) = a :=
  Arr.ext' rfl fun j _ _ h' => a.f_congr' (j₁ := a.k • j) h' rfl h'

/-- The kernel of the grade is the product of the local grade-one loop groups. -/
def kerEquiv (o : Obj D) : (loopDeg o).ker ≃* ∀ j, (locDeg (D := D) (o.x j)).ker where
  toFun a j := ⟨End.of (a.1.asHom.f j j (by
      have h : a.1.asHom.k = 1 := a.2
      rw [h, one_smul])), MonoidHom.mem_ker.2 ((a.1.asHom.grade _ _ _).trans a.2)⟩
  invFun g := ⟨End.of (⟨1, one_smul _ _,
      fun j _ h => (g j).1.asHom ≫ eqToHom (congrArg o.x ((one_smul K j).symm.trans h)),
      fun j _ h => by
        rw [D.deg_comp, Moving.deg_eqToHom, one_mul]
        exact (g j).2⟩ : Arr o o), rfl⟩
  left_inv a := by
    have h : a.1.asHom.k = 1 := a.2
    refine Subtype.ext (End.ext_iff.2 ?_)
    refine Arr.ext' h.symm fun j j' h₁ h₂ => ?_
    exact a.1.asHom.f_congr' ((one_smul K j).symm.trans h₁) _ h₂
  right_inv g := by
    funext j
    refine Subtype.ext (End.ext_iff.2 ?_)
    exact Category.comp_id _
  map_mul' a b := by
    funext j
    refine Subtype.ext (End.ext_iff.2 ?_)
    have hb : b.1.asHom.k = 1 := b.2
    have key : ∀ (j₁ : J) (e : j₁ = j) (h₁ : a.1.asHom.k • j₁ = j) (h₂ : b.1.asHom.k • j = j₁),
        b.1.asHom.f j j₁ h₂ ≫ a.1.asHom.f j₁ j h₁ =
          b.1.asHom.f j j (by rw [hb, one_smul]) ≫ a.1.asHom.f j j (by
            have ha : a.1.asHom.k = 1 := a.2
            rw [ha, one_smul]) := by
      intro j₁ e h₁ h₂
      subst e
      rfl
    exact key (b.1.asHom.k • j) (by rw [hb, one_smul]) _ rfl

variable (D) in
/-- The grades of the loops are the stabilizer of the pattern. -/
theorem range_loopDeg {c : Pat → J → ℕ} (hc : ∀ P j, 0 < c P j)
    (avail : ∀ (X Y : L) (k : K), k • D.pos X = D.pos Y → k • D.pat X = D.pat Y →
      Nat.card {f : X ⟶ Y // D.deg f = k} = c (D.pat X) (D.pos X)) (o : Obj D) :
    (loopDeg o).range = MulAction.stabilizer K o.P := by
  ext k
  constructor
  · rintro ⟨a, rfl⟩
    exact a.asHom.smul
  · intro hk
    have hk' : k • o.P = o.P := hk
    have : ∀ j, ∃ f : o.x j ⟶ o.x (k • j), D.deg f = k := by
      intro j
      have h := avail (o.x j) (o.x (k • j)) k (by rw [o.at_pos, o.at_pos])
        (by rw [o.lies, o.lies]; exact hk')
      have : Nat.card {f : o.x j ⟶ o.x (k • j) // D.deg f = k} ≠ 0 := by
        have := hc (D.pat (o.x j)) (D.pos (o.x j))
        omega
      obtain ⟨⟨f, hf⟩⟩ := (Nat.card_ne_zero.1 this).1
      exact ⟨f, hf⟩
    choose f hf using this
    exact ⟨End.of (ofLocal o k hk' f hf), rfl⟩

end Moving


/-- **Rows from patterns, with `K` permuting the positions** (`all:arrows`). -/
theorem rows_of_moving_patterns {K Pat J L : Type u} [Group K] [MulAction K Pat] [MulAction K J]
    [Groupoid.{u} L] (D : Moving.Data K Pat J L) [Finite K] [Finite Pat] [Nonempty Pat]
    [MulAction.IsPretransitive K Pat] [Finite J] [Finite L] [∀ X Y : L, Finite (X ⟶ Y)]
    (c m : Pat → J → ℕ) (hc : ∀ P j, 0 < c P j) (hm : ∀ P j, 0 < m P j)
    (cinv : ∀ (k : K) P j, c (k • P) (k • j) = c P j)
    (minv : ∀ (k : K) P j, m (k • P) (k • j) = m P j)
    (avail : ∀ (X Y : L) (k : K), k • D.pos X = D.pos Y → k • D.pat X = D.pat Y →
      Nat.card {f : X ⟶ Y // D.deg f = k} = c (D.pat X) (D.pos X))
    (objects : ∀ P j, Nat.card {X : L // D.pat X = P ∧ D.pos X = j} = m P j) (o : Moving.Obj D) :
    (∀ A B : Moving.Obj D, Nonempty (A ⟶ B)) ∧
    (∀ P Q : Pat, ∏ᶠ j, m P j = ∏ᶠ j, m Q j) ∧
    (∀ P Q : Pat, ∏ᶠ j, c P j = ∏ᶠ j, c Q j) ∧
    Nat.card (Moving.Obj D) = Nat.card Pat * ∏ᶠ j, m o.P j ∧
    (Moving.loopDeg o).range = MulAction.stabilizer K o.P ∧
    Nonempty ((Moving.loopDeg o).ker ≃* ∀ j, (Moving.locDeg (D := D) (o.x j)).ker) ∧
    Nat.card (End o) * Nat.card Pat = Nat.card K * ∏ᶠ j, c o.P j ∧
    Nat.card (End o × Multiplicative (ZMod (Nat.card (Moving.Obj D)))) =
      Nat.card K * ∏ᶠ j, m o.P j * c o.P j ∧
    ∀ {P ι : Type u} [Finite ι] (S : ι → Finset P)
      (g : ι → P → End o × Multiplicative (ZMod (Nat.card (Moving.Obj D)))) (t : ℕ), IsDesign S g t →
      ∃ (obj : ι × ZMod (Nat.card (Moving.Obj D)) → P → Moving.Obj D)
        (f : ∀ (ρ : ι × ZMod (Nat.card (Moving.Obj D))) (i j : P), obj ρ j ⟶ obj ρ i),
        (∀ ρ i, f ρ i i = 𝟙 _) ∧ (∀ ρ i j k, f ρ j k ≫ f ρ i j = f ρ i k) ∧
        ∀ i j : P, i ≠ j → ∀ (A B : Moving.Obj D) (a : B ⟶ A),
          Nat.card {ρ : ι × ZMod (Nat.card (Moving.Obj D)) // i ∈ S ρ.1 ∧ j ∈ S ρ.1 ∧
            (⟨obj ρ j, obj ρ i, f ρ i j⟩ : Σ X Y : Moving.Obj D, (X ⟶ Y)) = ⟨B, A, a⟩} = t := by
  cases nonempty_fintype J
  cases nonempty_fintype Pat
  -- products over the positions do not depend on the pattern
  have indep : ∀ w : Pat → J → ℕ, (∀ (k : K) P j, w (k • P) (k • j) = w P j) →
      ∀ P Q : Pat, ∏ j, w P j = ∏ j, w Q j := by
    intro w winv P Q
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K P Q
    refine Fintype.prod_equiv (MulAction.toPerm k) _ _ fun j => ?_
    rw [← hk]
    exact (winv k P j).symm
  have conn : ∀ A B : Moving.Obj D, Nonempty (A ⟶ B) := by
    intro A B
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K A.P B.P
    have : ∀ j, ∃ f : A.x j ⟶ B.x (k • j), D.deg f = k := by
      intro j
      have h := avail (A.x j) (B.x (k • j)) k (by rw [A.at_pos, B.at_pos])
        (by rw [A.lies, B.lies]; exact hk)
      have : Nat.card {f : A.x j ⟶ B.x (k • j) // D.deg f = k} ≠ 0 := by
        have := hc (D.pat (A.x j)) (D.pos (A.x j))
        omega
      obtain ⟨⟨f, hf⟩⟩ := (Nat.card_ne_zero.1 this).1
      exact ⟨f, hf⟩
    choose f hf using this
    exact ⟨(⟨k, hk, fun j j' h => f j ≫ eqToHom (congrArg B.x h), fun j j' h => by
      rw [D.deg_comp, Moving.deg_eqToHom, one_mul, hf]⟩ : Moving.Arr A B)⟩
  have eObj : Moving.Obj D ≃ Σ P : Pat, ∀ j, {X : L // D.pat X = P ∧ D.pos X = j} :=
    { toFun := fun A => ⟨A.P, fun j => ⟨A.x j, A.lies j, A.at_pos j⟩⟩
      invFun := fun z => ⟨z.1, fun j => (z.2 j).1, fun j => (z.2 j).2.2, fun j => (z.2 j).2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite (Moving.Obj D) := Finite.of_equiv _ eObj.symm
  have hObj : Nat.card (Moving.Obj D) = Nat.card Pat * ∏ j, m o.P j := by
    rw [Nat.card_congr eObj, Nat.card_sigma]
    simp only [Nat.card_pi, objects, fun P => indep m minv P o.P, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have : NeZero (Nat.card (Moving.Obj D)) := ⟨by
    rw [hObj]
    exact Nat.mul_ne_zero Nat.card_pos.ne' (Finset.prod_ne_zero_iff.2 fun j _ => (hm o.P j).ne')⟩
  have eEnd : End o ≃ Σ k : MulAction.stabilizer K o.P,
      ∀ j, {f : o.x j ⟶ o.x ((k : K) • j) // D.deg f = (k : K)} :=
    { toFun := fun a => ⟨⟨a.asHom.k, a.asHom.smul⟩,
        fun j => ⟨a.asHom.f j (a.asHom.k • j) rfl, a.asHom.grade _ _ _⟩⟩
      invFun := fun z => End.of (Moving.ofLocal o z.1.1 z.1.2 (fun j => (z.2 j).1) (fun j => (z.2 j).2))
      left_inv := fun a => End.ext_iff.2 (Moving.ofLocal_f o a.asHom)
      right_inv := fun z => by
        obtain ⟨k, g⟩ := z
        refine Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_))
        exact Category.comp_id _ }
  have : Finite (End o) := Finite.of_equiv _ eEnd.symm
  cases nonempty_fintype (MulAction.stabilizer K o.P)
  have hEnd : Nat.card (End o) = Nat.card (MulAction.stabilizer K o.P) * ∏ j, c o.P j := by
    have h : ∀ (k : MulAction.stabilizer K o.P) (j : J),
        Nat.card {f : o.x j ⟶ o.x ((k : K) • j) // D.deg f = (k : K)} = c o.P j := fun k j => by
      rw [avail _ _ _ (by rw [o.at_pos, o.at_pos]) (by rw [o.lies, o.lies]; exact k.2), o.lies,
        o.at_pos]
    rw [Nat.card_congr eEnd, Nat.card_sigma]
    simp only [Nat.card_pi, h, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card]
  have orbit : Nat.card (MulAction.stabilizer K o.P) * Nat.card Pat = Nat.card K := by
    have h := MulAction.index_stabilizer_of_transitive K o.P
    rw [← h]
    exact Subgroup.card_mul_index _
  have hloop : Nat.card (End o) * Nat.card Pat = Nat.card K * ∏ j, c o.P j := by
    rw [hEnd, ← orbit]
    ring
  simp only [finprod_eq_prod_of_fintype]
  refine ⟨conn, indep m minv, indep c cinv, hObj, Moving.range_loopDeg D hc avail o, ⟨Moving.kerEquiv o⟩, hloop, ?_,
    fun S g t hd => Arrows.rows_of_design o (conn o) S g t hd⟩
  have h2 : Nat.card (Multiplicative (ZMod (Nat.card (Moving.Obj D)))) = Nat.card (Moving.Obj D) :=
    Nat.card_zmod _
  rw [Nat.card_prod, h2, hObj, Finset.prod_mul_distrib, ← mul_assoc, hloop]
  ring

end Patterns

end HPA
