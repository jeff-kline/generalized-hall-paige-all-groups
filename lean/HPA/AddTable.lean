-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.M11Fill
public import HPA.Components
public import HPA.AddTypeLists
public import HPA.PowerFacts
public import Mathlib.GroupTheory.Nilpotent

/-! # Adding a finite simple group given by two tables of free cells

`SimpleTable S` is the finite data which `M11Fill`, `M11Wreath` and `M11Class` use about `M11`, for any
group `S`: a subgroup `V2` whose normalizer has free cells outside, coloured by two colours with a list for
every colour triple; a subgroup `V6` (not necessarily the same) with free cells coloured by `ZMod 6` with a
list for every triple `(a, b, a b)`; and `N(V6)` solvable, proper, of order divisible by six.  The blocks on
four, five, six and eight points are those of `M11Data` and do not depend on `S`.

* `SimpleTable.four_six`: `F 4 S` and `F 6 S` from designs over `N(V2)`.
* `SimpleTable.five_eight_ext`: `F 5 G` and `F 8 G` for `G` with a normal subgroup `S ^ d`.
* `SimpleTable.add`: `S` can be added to the class.  Assumed about `S` besides the table: it is nonabelian
  simple, its automorphisms are inner, and its perfect central extensions by cyclic `2`-groups are
  trivial. -/

@[expose] public noncomputable section

namespace HPA

open HPT CategoryTheory FreeExterior Assemble M11Data

/-- The finite data of two tables of free cells. -/
structure SimpleTable (S : Type) [Group S] where
  V2 : Subgroup S
  I2 : Type
  rep2 : I2 → S
  col2 : I2 → Fin 2
  inj2 : ∀ (a b a' b' : V2) i j, (a : S) * rep2 i * b = a' * rep2 j * b' → a = a' ∧ i = j ∧ b = b'
  out2 : ∀ (a b : V2) i, (a : S) * rep2 i * b ∉ Subgroup.normalizer (V2 : Set S)
  cover2 : ∀ γ : S, γ ∈ Subgroup.normalizer (V2 : Set S) ∨ ∃ a b : V2, ∃ i, γ = a * rep2 i * b
  lists2 : ∀ a b c : Fin 2, CellList V2 rep2 col2 a b c
  V6 : Subgroup S
  I6 : Type
  rep6 : I6 → S
  col6 : I6 → Multiplicative (ZMod 6)
  inj6 : ∀ (a b a' b' : V6) i j, (a : S) * rep6 i * b = a' * rep6 j * b' → a = a' ∧ i = j ∧ b = b'
  out6 : ∀ (a b : V6) i, (a : S) * rep6 i * b ∉ Subgroup.normalizer (V6 : Set S)
  cover6 : ∀ γ : S, γ ∈ Subgroup.normalizer (V6 : Set S) ∨ ∃ a b : V6, ∃ i, γ = a * rep6 i * b
  lists6 : ∀ a b : Multiplicative (ZMod 6), CellList V6 rep6 col6 a b (a * b)
  solvable : Group.IsSolvable (Subgroup.normalizer (V6 : Set S))
  six : 6 ∣ Nat.card (Subgroup.normalizer (V6 : Set S))
  small : Nat.card (Subgroup.normalizer (V6 : Set S)) < Nat.card S
  big : 6 < Nat.card S

namespace SimpleTable

open Mathieu11 (Block get pts bcol BlockOk OnceOk chk_b4 chk_b6 chk_b5 chk_b8)

theorem F_of_blocks {S : Type} [Group S] [Finite S] (V : Subgroup S) {I : Type} (rep : I → S)
    (D : Subgroup S)
    (inj : ∀ (a b a' b' : V) i j, (a : S) * rep i * b = a' * rep j * b' → a = a' ∧ i = j ∧ b = b')
    (out : ∀ (a b : V) i, (a : S) * rep i * b ∉ D)
    (cover : ∀ γ : S, γ ∈ D ∨ ∃ a b : V, ∃ i, γ = a * rep i * b)
    (v k : Nat) [NeZero v] [NeZero k] (B : List Block) (ok : ∀ b ∈ B, BlockOk v k b)
    (once : OnceOk v k B) (κ : I → Fin k)
    (lists : ∀ b ∈ B, CellList V rep κ (Fin.ofNat k b.2.2.2.1) (Fin.ofNat k b.2.2.2.2.1)
      (Fin.ofNat k b.2.2.2.2.2))
    (hD : F v D) : F v S := by
  have facts : ∀ j : Fin B.length, BlockOk v k (get B j) := fun j => ok _ (List.getElem_mem _)
  have val : ∀ n, n < v → (Fin.ofNat v n).val = n := fun n h => Nat.mod_eq_of_lt h
  refine F_of_free_cells V rep κ D inj out cover (n := B.length) (fun j => pts v (get B j)) ?_
    (fun j p q => bcol k (get B j) p q) ?_ ?_ hD
  · intro j
    obtain ⟨h1, h2, h3, -⟩ := facts j
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> intro e <;>
      have := congrArg Fin.val e <;> rw [val _ (by omega), val _ (by omega)] at this <;> omega
  · intro p q hpq c
    have nd := once.1
    have len := once.2 p q c hpq
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 len
    have mb : b ∈ B.filter fun b => decide (p ∈ pts v b ∧ q ∈ pts v b ∧ bcol k b p q = c) := by
      rw [hb]
      exact List.mem_singleton_self _
    rw [List.mem_filter, decide_eq_true_eq] at mb
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.1 mb.1
    have eg : get B ⟨n, hn⟩ = b := e
    refine ⟨⟨n, hn⟩, by simp only [eg]; exact mb.2, fun j hj => ?_⟩
    have mj : get B j ∈ B.filter fun b => decide (p ∈ pts v b ∧ q ∈ pts v b ∧ bcol k b p q = c) :=
      List.mem_filter.2 ⟨List.getElem_mem _, decide_eq_true hj⟩
    rw [hb, List.mem_singleton] at mj
    exact Fin.ext ((nd.getElem_inj_iff (i := j.val) (j := n) (hi := j.2) (hj := hn)).1
      (mj.trans e.symm))
  · intro j p q s hp hq hs hpq hqs
    obtain ⟨h1, h2, h3, -⟩ := facts j
    have mem : ∀ r : Fin v, r ∈ pts v (get B j) →
        r.val = (get B j).1 ∨ r.val = (get B j).2.1 ∨ r.val = (get B j).2.2.1 := by
      intro r hr
      simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact Or.inl (val _ (by omega))
      · exact Or.inr (Or.inl (val _ (by omega)))
      · exact Or.inr (Or.inr (val _ (by omega)))
    have pos : p.val = (get B j).1 ∧ q.val = (get B j).2.1 ∧ s.val = (get B j).2.2.1 := by
      have a := mem p hp
      have b := mem q hq
      have c := mem s hs
      omega
    obtain ⟨ep, eq, es⟩ := pos
    have c1 : bcol k (get B j) p q = Fin.ofNat k (get B j).2.2.2.1 := by
      rw [bcol, ite_eq_left ep, ite_eq_left eq]
    have c2 : bcol k (get B j) q s = Fin.ofNat k (get B j).2.2.2.2.1 := by
      rw [bcol, ite_eq_right (by omega)]
    have c3 : bcol k (get B j) p s = Fin.ofNat k (get B j).2.2.2.2.2 := by
      rw [bcol, ite_eq_left ep, ite_eq_right (by omega)]
    rw [c1, c2, c3]
    exact lists _ (List.getElem_mem _)

/-- The inside subgroups. -/
abbrev D2 {S : Type} [Group S] (τ : SimpleTable S) : Subgroup S := Subgroup.normalizer (τ.V2 : Set S)

abbrev D6 {S : Type} [Group S] (τ : SimpleTable S) : Subgroup S := Subgroup.normalizer (τ.V6 : Set S)

/-- **`F 4 S` and `F 6 S`** from the two-colour table and designs over `N(V2)`. -/
theorem four_six {S : Type} [Group S] [Finite S] (τ : SimpleTable S) (h4 : F 4 τ.D2) (h6 : F 6 τ.D2) :
    F 4 S ∧ F 6 S :=
  ⟨F_of_blocks τ.V2 τ.rep2 τ.D2 τ.inj2 τ.out2 τ.cover2 4 2 b4 chk_b4.1 chk_b4.2 τ.col2
      (fun _ _ => τ.lists2 _ _ _) h4,
    F_of_blocks τ.V2 τ.rep2 τ.D2 τ.inj2 τ.out2 τ.cover2 6 2 b6 chk_b6.1 chk_b6.2 τ.col2
      (fun _ _ => τ.lists2 _ _ _) h6⟩

section Wreath

variable {S : Type} [Group S] [Finite S] (τ : SimpleTable S)

/-! ## One position -/

/-- The colours: an inside element, or a class modulo six. -/
abbrev Col (τ : SimpleTable S) := τ.D6 × Multiplicative (ZMod 6)

/-- The `C₆` colour of an exterior element. -/
def colM (g : S) : Multiplicative (ZMod 6) :=
  open Classical in
  if h : ∃ i, ∃ a b : τ.V6, g = a * τ.rep6 i * b then τ.col6 h.choose else 1

omit [Finite S] in
theorem colM_eq (i : τ.I6) (a b : τ.V6) : colM τ ((a : S) * τ.rep6 i * b) = τ.col6 i := by
  have h : ∃ j, ∃ a' b' : τ.V6, (a : S) * τ.rep6 i * b = a' * τ.rep6 j * b' := ⟨i, a, b, rfl⟩
  rw [colM, dite_eq_left h]
  obtain ⟨a', b', e⟩ := h.choose_spec
  rw [← (τ.inj6 _ _ _ _ _ _ e).2.1]

/-- The colours allowed at an inside (`true`) or outside position. -/
def Tc : Bool → Subgroup (Col τ)
  | true => Subgroup.prod ⊤ ⊥
  | false => Subgroup.prod ⊥ ⊤

open Classical in
def colOf (g : S) : Col τ := if h : g ∈ τ.D6 then (⟨g, h⟩, 1) else (1, colM τ g)

/-- The elements of one position with a given kind and colour. -/
def U (b : Bool) (c : Col τ) : Set S := {g | (open Classical in decide (g ∈ τ.D6)) = b ∧ colOf τ g = c}

omit [Finite S] in
theorem colOf_mem (g : S) : colOf τ g ∈ Tc τ (open Classical in decide (g ∈ τ.D6)) := by
  classical
  unfold colOf
  split
  · rename_i h
    rw [decide_eq_true h]
    exact ⟨Subgroup.mem_top _, Subgroup.mem_bot.2 rfl⟩
  · rename_i h
    rw [decide_eq_false h]
    exact ⟨Subgroup.mem_bot.2 rfl, Subgroup.mem_top _⟩

omit [Finite S] in
theorem U_true (c : Col τ) (hc : c ∈ Tc τ true) : U τ true c = {(c.1 : S)} := by
  classical
  have h2 : c.2 = 1 := Subgroup.mem_bot.1 hc.2
  ext g
  constructor
  · rintro ⟨h, e⟩
    have hg : g ∈ τ.D6 := of_decide_eq_true h
    rw [colOf, dite_eq_left hg] at e
    exact congrArg (fun z : Col τ => (z.1 : S)) e
  · intro e
    rw [Set.mem_singleton_iff] at e
    subst e
    refine ⟨decide_eq_true c.1.2, ?_⟩
    rw [colOf, dite_eq_left c.1.2]
    exact Prod.ext rfl h2.symm

omit [Finite S] in
theorem U_false (c : Col τ) (hc : c ∈ Tc τ false) :
    U τ false c = cellsOf τ.V6 τ.rep6 τ.col6 c.2 := by
  classical
  have h1 : c.1 = 1 := Subgroup.mem_bot.1 hc.1
  ext g
  constructor
  · rintro ⟨h, e⟩
    have hg : g ∉ τ.D6 := of_decide_eq_false h
    obtain hg' | ⟨a, b, i, ei⟩ := τ.cover6 g
    · exact absurd hg' hg
    refine ⟨a, b, i, ?_, ei⟩
    rw [colOf, dite_eq_right hg, ei, colM_eq τ] at e
    exact congrArg (fun z : Col τ => z.2) e
  · rintro ⟨a, b, i, hi, rfl⟩
    have hg := τ.out6 a b i
    refine ⟨decide_eq_false hg, ?_⟩
    rw [colOf, dite_eq_right hg, colM_eq τ, hi]
    exact Prod.ext h1.symm rfl

omit [Finite S] in
/-- **The lists at one position.** -/
theorem listU (b : Bool) (c c' : Col τ) (h : c ∈ Tc τ b) (h' : c' ∈ Tc τ b) :
    ListOn (U τ b c) (U τ b c') (U τ b (c * c')) := by
  cases b
  · rw [U_false τ c h, U_false τ c' h', U_false τ _ (mul_mem h h')]
    exact listOn_cells τ.V6 τ.rep6 τ.col6 τ.inj6 (τ.lists6 _ _)
  · rw [U_true τ c h, U_true τ c' h', U_true τ _ (mul_mem h h')]
    refine ⟨PUnit, fun _ => (c.1 : S), fun _ => (c'.1 : S), fun _ => ((c * c').1 : S), ?_, ?_, ?_,
      fun _ => rfl⟩
    all_goals
      exact ⟨fun _ _ => rfl, fun a _ b _ _ => Subsingleton.elim a b,
        fun w hw => ⟨⟨⟩, Set.mem_univ _, hw.symm⟩⟩

/-! ## The positions -/

/-- Permutations of the positions, acting on functions. -/
def permHom (d : Nat) (A : Type) [Group A] : Equiv.Perm (Fin d) →* MulAut (Fin d → A) where
  toFun s :=
    { toFun := fun x j => x (s.symm j)
      invFun := fun x j => x (s j)
      left_inv := fun x => funext fun j => congrArg x (s.symm_apply_apply j)
      right_inv := fun x => funext fun j => congrArg x (s.apply_symm_apply j)
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

variable {d : Nat} {N : Type} [Group N] (σ : N →* Equiv.Perm (Fin d))

abbrev Gam := (Fin d → S) ⋊[(permHom d S).comp σ] N

abbrev Wr := (Fin d → Col τ) ⋊[(permHom d (Col τ)).comp σ] N

/-- The patterns of inside and outside positions. -/
structure Pat (τ : SimpleTable S) (σ : N →* Equiv.Perm (Fin d)) where
  A : Fin d → Bool

theorem symm_mul (n m : N) (j : Fin d) : (σ (n * m)).symm j = (σ m).symm ((σ n).symm j) := by
  rw [map_mul]
  rfl

theorem symm_inv (n : N) (j : Fin d) : (σ n⁻¹).symm j = σ n j := by
  rw [map_inv]
  rfl

/-- The arrows `X ⟶ Y`. -/
def Arr (X Y : Pat τ σ) : Type :=
  {w : Wr τ σ // (∀ j, Y.A j = X.A ((σ w.right).symm j)) ∧ ∀ j, w.left j ∈ Tc τ (Y.A j)}

instance : Groupoid.{0} (Pat τ σ) where
  Hom := Arr τ σ
  id X := ⟨1, fun j => by
    change X.A j = X.A ((σ (1 : N)).symm j)
    rw [map_one]
    rfl, fun _ => one_mem _⟩
  comp {X Y Z} f g := ⟨g.1 * f.1, fun j => by
    change Z.A j = X.A ((σ (g.1.right * f.1.right)).symm j)
    rw [symm_mul, g.2.1 j, f.2.1], fun j => by
    change g.1.left j * f.1.left ((σ g.1.right).symm j) ∈ Tc τ (Z.A j)
    refine mul_mem (g.2.2 j) ?_
    rw [g.2.1 j]
    exact f.2.2 _⟩
  inv {X Y} f := ⟨f.1⁻¹, fun j => by
    change X.A j = Y.A ((σ f.1.right⁻¹).symm j)
    rw [symm_inv, f.2.1, Equiv.symm_apply_apply], fun j => by
    change (f.1.left ((σ f.1.right⁻¹).symm j))⁻¹ ∈ Tc τ (X.A j)
    rw [symm_inv]
    refine inv_mem ?_
    have e : X.A j = Y.A (σ f.1.right j) := by rw [f.2.1, Equiv.symm_apply_apply]
    rw [e]
    exact f.2.2 _⟩
  id_comp f := Subtype.ext (mul_one _)
  comp_id f := Subtype.ext (one_mul _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _).symm
  inv_comp f := Subtype.ext (mul_inv_cancel _)
  comp_inv f := Subtype.ext (inv_mul_cancel _)

instance : Finite (Pat τ σ) := Finite.of_injective Pat.A fun ⟨_⟩ ⟨_⟩ e => by cases e; rfl

instance [Finite N] : Finite (Wr τ σ) := Finite.of_equiv _ SemidirectProduct.equivProd.symm

instance [Finite N] : Finite (Gam (S := S) σ) := Finite.of_equiv _ SemidirectProduct.equivProd.symm

instance [Finite N] (X Y : Pat τ σ) : Finite (X ⟶ Y) :=
  inferInstanceAs (Finite (Subtype fun _ : Wr τ σ => _))

open Classical in
/-- The arrow of an element. -/
def kap (γ : Gam (S := S) σ) : Assemble.Arrow (Pat τ σ) :=
  ⟨⟨fun j => decide (γ.left (σ γ.right j) ∈ τ.D6)⟩, ⟨fun j => decide (γ.left j ∈ τ.D6)⟩,
    ⟨⟨fun j => colOf τ (γ.left j), γ.right⟩, fun j => by
      change decide (γ.left j ∈ τ.D6) = decide (γ.left (σ γ.right ((σ γ.right).symm j)) ∈ τ.D6)
      rw [Equiv.apply_symm_apply], fun j => colOf_mem τ _⟩⟩

omit [Finite S] in
theorem arrow_ext {X Y X' : Pat τ σ} (a : X ⟶ Y) (a' : X' ⟶ Y) (h : a.1 = a'.1) :
    (⟨X, Y, a⟩ : Assemble.Arrow (Pat τ σ)) = ⟨X', Y, a'⟩ := by
  have e : X = X' := by
    obtain ⟨x⟩ := X
    obtain ⟨x'⟩ := X'
    refine congrArg Pat.mk (funext fun j => ?_)
    have h1 := a.2.1 (σ a.1.right j)
    have h2 := a'.2.1 (σ a'.1.right j)
    rw [Equiv.symm_apply_apply] at h1 h2
    rw [← h] at h2
    exact h1.symm.trans h2
  subst e
  rw [show a = a' from Subtype.ext h]

omit [Finite S] in
/-- The fibre of an arrow is a product over positions. -/
theorem fibre {X Y : Pat τ σ} (a : X ⟶ Y) (γ : Gam (S := S) σ) :
    kap τ σ γ = ⟨X, Y, a⟩ ↔ γ.right = a.1.right ∧ ∀ j, γ.left j ∈ U τ (Y.A j) (a.1.left j) := by
  classical
  constructor
  · intro h
    have hY := congrArg (fun z : Assemble.Arrow (Pat τ σ) => z.2.1.A) h
    have hw := congrArg (fun z : Assemble.Arrow (Pat τ σ) => z.2.2.1) h
    refine ⟨congrArg SemidirectProduct.right hw, fun j => ⟨congrFun hY j, ?_⟩⟩
    exact congrFun (congrArg SemidirectProduct.left hw) j
  · rintro ⟨hr, hl⟩
    have hY : (kap τ σ γ).2.1 = Y := by
      obtain ⟨y⟩ := Y
      exact congrArg Pat.mk (funext fun j => (hl j).1)
    have hw : (kap τ σ γ).2.2.1 = a.1 := SemidirectProduct.ext (funext fun j => (hl j).2) hr
    revert hY hw
    generalize kap τ σ γ = k
    obtain ⟨X', Y', a'⟩ := k
    intro hY hw
    dsimp only at hY hw
    subst hY
    exact arrow_ext τ σ a' a hw

omit [Finite S] in
/-- **The lists on composable fibres.** -/
theorem fibre_lists {X Y Z : Pat τ σ} (a : Y ⟶ X) (b : Z ⟶ Y) :
    ListOn {γ | kap τ σ γ = ⟨Y, X, a⟩} {γ | kap τ σ γ = ⟨Z, Y, b⟩} {γ | kap τ σ γ = ⟨Z, X, b ≫ a⟩} := by
  classical
  let s := σ a.1.right
  have hb : ∀ j, b.1.left (s.symm j) ∈ Tc τ (X.A j) := fun j => by
    rw [a.2.1 j]
    exact b.2.2 _
  choose Λ x y z bx by' bz mul using fun j => listU τ (X.A j) _ _ (a.2.2 j) (hb j)
  have mx : ∀ j l, x j l ∈ U τ (X.A j) (a.1.left j) := fun j l => (bx j).mapsTo (Set.mem_univ l)
  have mz : ∀ j l, z j l ∈ U τ (X.A j) (a.1.left j * b.1.left (s.symm j)) := fun j l =>
    (bz j).mapsTo (Set.mem_univ l)
  -- the second factor, at its own positions
  have eY : ∀ k, X.A (s k) = Y.A k := fun k => by
    rw [a.2.1 (s k)]
    exact congrArg Y.A (s.symm_apply_apply k)
  have ec : ∀ k, b.1.left (s.symm (s k)) = b.1.left k := fun k => by rw [s.symm_apply_apply]
  have uy : ∀ k, U τ (X.A (s k)) (b.1.left (s.symm (s k))) = U τ (Y.A k) (b.1.left k) := fun k => by
    rw [eY, ec]
  have my : ∀ k l, y (s k) l ∈ U τ (Y.A k) (b.1.left k) := fun k l =>
    uy k ▸ (by' (s k)).mapsTo (Set.mem_univ l)
  refine ⟨∀ j, Λ j, fun l => ⟨fun j => x j (l j), a.1.right⟩,
    fun l => ⟨fun k => y (s k) (l (s k)), b.1.right⟩,
    fun l => ⟨fun j => z j (l j), a.1.right * b.1.right⟩, ?_, ?_, ?_, fun l => ?_⟩
  · refine ⟨fun l _ => (fibre τ σ a _).2 ⟨rfl, fun j => mx j _⟩, Set.injOn_univ.2 fun l l' e => ?_,
      fun γ hγ => ?_⟩
    · exact funext fun j => (bx j).injOn (Set.mem_univ _) (Set.mem_univ _)
        (congrFun (congrArg SemidirectProduct.left e) j)
    · obtain ⟨hr, hl⟩ := (fibre τ σ a γ).1 hγ
      choose l _ el using fun j => (bx j).surjOn (hl j)
      exact ⟨l, Set.mem_univ _, SemidirectProduct.ext (funext el) hr.symm⟩
  · refine ⟨fun l _ => (fibre τ σ b _).2 ⟨rfl, fun k => my k _⟩, Set.injOn_univ.2 fun l l' e => ?_,
      fun γ hγ => ?_⟩
    · refine funext fun j => ?_
      obtain ⟨k, rfl⟩ := s.surjective j
      exact (by' (s k)).injOn (Set.mem_univ _) (Set.mem_univ _)
        (congrFun (congrArg SemidirectProduct.left e) k)
    · obtain ⟨hr, hl⟩ := (fibre τ σ b γ).1 hγ
      have : ∀ j, ∃ l, y j l = γ.left (s.symm j) := fun j => by
        obtain ⟨k, rfl⟩ := s.surjective j
        rw [s.symm_apply_apply]
        obtain ⟨l, -, el⟩ := (by' (s k)).surjOn (show γ.left k ∈ _ from (uy k).symm ▸ hl k)
        exact ⟨l, el⟩
      choose l el using this
      refine ⟨l, Set.mem_univ _, SemidirectProduct.ext (funext fun k => ?_) hr.symm⟩
      change y (s k) (l (s k)) = γ.left k
      rw [el, s.symm_apply_apply]
  · refine ⟨fun l _ => (fibre τ σ (b ≫ a) _).2 ⟨rfl, fun j => mz j _⟩, Set.injOn_univ.2 fun l l' e => ?_,
      fun γ hγ => ?_⟩
    · exact funext fun j => (bz j).injOn (Set.mem_univ _) (Set.mem_univ _)
        (congrFun (congrArg SemidirectProduct.left e) j)
    · obtain ⟨hr, hl⟩ := (fibre τ σ (b ≫ a) γ).1 hγ
      choose l _ el using fun j => (bz j).surjOn (show γ.left j ∈ U τ (X.A j)
        (a.1.left j * b.1.left (s.symm j)) from hl j)
      exact ⟨l, Set.mem_univ _, SemidirectProduct.ext (funext el) hr.symm⟩
  · refine SemidirectProduct.ext (funext fun j => ?_) rfl
    change x j (l j) * y (s (s.symm j)) (l (s (s.symm j))) = z j (l j)
    have key : ∀ i, i = j → x j (l j) * y i (l i) = z j (l j) := by
      rintro i rfl
      exact mul i (l i)
    exact key _ (s.apply_symm_apply j)

/-- **The residual design for `S`** from designs over the groups `R` of the components. -/
theorem F_wreath [Finite N] (v : Nat)
    (h : ∀ o : Pat τ σ, F v (End (base o) × Multiplicative (ZMod (Nat.card (Comp o))))) :
    F v (Gam (S := S) σ) :=
  F_of_lists_components (fun _ _ => kap τ σ)
    (fun _ _ _ _ _ _ _ _ a b => fibre_lists τ σ a b) h

/-! ## The group `R` of a component -/

theorem solvable_pi (ι A : Type) [Group A] [Group.IsSolvable A] : Group.IsSolvable (ι → A) := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := A)
  refine ⟨⟨n, (Subgroup.eq_bot_iff_forall _).2 fun x hx => funext fun j => ?_⟩⟩
  have := Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom (fun _ : ι => A) j) n
    (Subgroup.mem_map_of_mem _ hx)
  rw [hn] at this
  exact Subgroup.mem_bot.1 this

/-- The number of arrows from `o`. -/
theorem card_arrows [Finite N] (o : Pat τ σ) :
    Nat.card (Σ A : Comp o, (base o ⟶ A)) =
      Nat.card N * ∏ k, Nat.card (Tc τ (o.A k)) := by
  classical
  have := Fintype.ofFinite N
  let tgt : N → Pat τ σ := fun n => ⟨fun j => o.A ((σ n).symm j)⟩
  let mk : (Σ n : N, ∀ j, Tc τ (o.A ((σ n).symm j))) → Σ A : Comp o, (base o ⟶ A) := fun t =>
    let a : o ⟶ tgt t.1 := ⟨⟨fun j => (t.2 j).1, t.1⟩, fun _ => rfl, fun j => (t.2 j).2⟩
    ⟨⟨tgt t.1, ⟨a⟩⟩, a⟩
  have bij : Function.Bijective mk := by
    refine ⟨?_, ?_⟩
    · rintro ⟨n, f⟩ ⟨n', f'⟩ e
      have ew := congrArg (fun z : Σ A : Comp o, (base o ⟶ A) => z.2.1) e
      have en : n = n' := congrArg SemidirectProduct.right ew
      subst en
      have ef : f = f' := funext fun j => Subtype.ext
        (congrFun (congrArg SemidirectProduct.left ew) j)
      rw [ef]
    · rintro ⟨⟨⟨y⟩, hY⟩, a⟩
      change Arr τ σ o ⟨y⟩ at a
      obtain ⟨w, h1, h2⟩ := a
      have ey : y = fun j => o.A ((σ w.right).symm j) := funext h1
      subst ey
      exact ⟨⟨w.right, fun j => ⟨w.left j, h2 j⟩⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective mk bij, Nat.card_sigma]
  have : ∀ n : N, Nat.card (∀ j, Tc τ (o.A ((σ n).symm j))) = ∏ k, Nat.card (Tc τ (o.A k)) := by
    intro n
    rw [Nat.card_pi]
    exact Equiv.prod_comp (σ n).symm (fun k => Nat.card (Tc τ (o.A k)))
  rw [Finset.sum_congr rfl fun n _ => this n, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, smul_eq_mul]

omit [Finite S] in
theorem card_T (b : Bool) : Nat.card (Tc τ b) = cond b (Nat.card τ.D6) 6 := by
  have h6 : Nat.card (Multiplicative (ZMod 6)) = 6 := Nat.card_zmod 6
  cases b
  · have e : Tc τ false ≃ Multiplicative (ZMod 6) :=
      { toFun := fun c => c.1.2
        invFun := fun x => ⟨(1, x), Subgroup.mem_bot.2 rfl, Subgroup.mem_top _⟩
        left_inv := fun c => Subtype.ext (Prod.ext (Subgroup.mem_bot.1 c.2.1).symm rfl)
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans h6
  · have e : Tc τ true ≃ τ.D6 :=
      { toFun := fun c => c.1.1
        invFun := fun x => ⟨(x, 1), Subgroup.mem_top _, Subgroup.mem_bot.2 rfl⟩
        left_inv := fun c => Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.1 c.2.2).symm)
        right_inv := fun _ => rfl }
    exact Nat.card_congr e

def arrVal {X Y : Pat τ σ} (a : X ⟶ Y) : Wr τ σ := a.1

def wr {o : Pat τ σ} (e : End (base o)) : Wr τ σ := arrVal τ σ (X := o) (Y := o) e.asHom

omit [Finite S] in
/-- `R` maps to `N` with solvable kernel; so its nonabelian simple factors have order dividing `|N|`. -/
theorem factor_R [Finite N] (o : Pat τ σ) (M : Nat) (T' : Type) [Group T'] (hs : IsSimpleGroup T')
    (hab : ∃ a b : T', a * b ≠ b * a)
    (hF : IsFactor (End (base o) × Multiplicative (ZMod M)) T') : Nat.card T' ∣ Nat.card N := by
  have := τ.solvable
  let f : End (base o) × Multiplicative (ZMod M) →* N :=
    { toFun := fun r => (wr τ σ r.1).right
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have ker : Group.IsSolvable f.ker := by
    have : Group.IsSolvable (Col τ) := inferInstance
    have := solvable_pi (Fin d) (Col τ)
    let g : f.ker →* (Fin d → Col τ) × Multiplicative (ZMod M) :=
      { toFun := fun r => ((wr τ σ r.1.1).left, r.1.2)
        map_one' := rfl
        map_mul' := fun r r' => by
          have h1 : (wr τ σ r.1.1).right = 1 := r.2
          refine Prod.ext (funext fun j => ?_) rfl
          change (wr τ σ r.1.1).left j *
            (wr τ σ r'.1.1).left ((σ (wr τ σ r.1.1).right).symm j) = _
          rw [h1, map_one]
          rfl }
    refine Group.isSolvable_of_isSolvable_injective (f := g) fun r r' e => ?_
    have h1 : (wr τ σ r.1.1).right = 1 := r.2
    have h2 : (wr τ σ r'.1.1).right = 1 := r'.2
    have el := congrArg Prod.fst e
    have em := congrArg Prod.snd e
    have ew : (wr τ σ r.1.1) = (wr τ σ r'.1.1) := SemidirectProduct.ext el (h1.trans h2.symm)
    exact Subtype.ext (Prod.ext (End.homEquiv.injective (Subtype.ext ew)) em)
  rcases hF.normal_or_quotient f.ker with h | h
  · obtain ⟨K, -, g, hg⟩ := h
    have : Group.IsSolvable T' := Group.isSolvable_of_surjective hg
    obtain ⟨a, b, h⟩ := hab
    exact absurd (IsSimpleGroup.comm_iff_isSolvable.2 this a b) h
  · have e := QuotientGroup.quotientKerEquivRange f
    obtain ⟨K, -, g, hg⟩ := h.of_surjective e.symm.toMonoidHom e.symm.surjective
    exact (Subgroup.card_dvd_of_surjective hg).trans
      (K.card_subgroup_dvd_card.trans f.range.card_subgroup_dvd_card)

theorem exists_ne_one (τ : SimpleTable S) : ∃ a : S, a ≠ 1 := by
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.1 (by have := τ.big; omega)
  exact exists_ne 1

/-- Conjugation by `g` is a permutation of the positions only if `g` centralizes, in which case the
permutation is trivial. -/
theorem perm_of_conj (τ : SimpleTable S) {d : Nat} (g : Fin d → S) (t : Equiv.Perm (Fin d))
    (h : ∀ x : Fin d → S, g * x * g⁻¹ = fun j => x (t.symm j)) : t = 1 := by
  obtain ⟨a, ha⟩ := exists_ne_one τ
  refine Equiv.ext fun j => ?_
  by_contra hne
  change t j ≠ j at hne
  have e := congrFun (h (Pi.mulSingle j a)) (t j)
  simp only [Pi.mul_apply, Pi.inv_apply, Equiv.symm_apply_apply, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne hne, mul_one, mul_inv_cancel] at e
  exact ha e.symm

/-- The three facts about the group `R` of a component which the induction needs. -/
theorem R_facts (Old : ∀ (T : Type) [Group T], Prop)
    (hSuz : ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card T → Old T)
    {d : Nat} {N : Type} [Group N] [Finite N] (s : N →* Equiv.Perm (Fin d)) (hd : d ≠ 0)
    (h3N : ¬ 3 ∣ Nat.card N) (o : Pat τ s) :
    Factors (fun T _ => Old T ∨ Nonempty (T ≃* S))
        (End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))) ∧
      Nat.card (End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))) < Nat.card (Gam (S := S) s) ∧
      6 ∣ Nat.card (End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))) := by
  have : Nonempty (Comp o) := ⟨base o⟩
  have : NeZero (Nat.card (Comp o)) := ⟨Nat.card_pos.ne'⟩
  have : Finite (End (base o)) := Finite.of_equiv (base o ⟶ base o) End.homEquiv.symm
  have cardG : Nat.card (Gam (S := S) s) = Nat.card S ^ d * Nat.card N := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_fun, Nat.card_fin]
  let R := End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))
  have cardR : Nat.card R = Nat.card N * ∏ k, Nat.card (Tc τ (o.A k)) := by
    rw [← card_arrows τ s o]
    exact Arrows.card_R (base o) (fun A => A.conn)
  have six : 6 ∣ Nat.card R := by
    rw [cardR]
    refine Dvd.dvd.mul_left ?_ _
    obtain ⟨k⟩ : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
    rw [card_T τ]
    cases o.A k
    exacts [dvd_refl 6, τ.six]
  have lt : Nat.card R < Nat.card (Gam (S := S) s) := by
    rw [cardR, cardG, mul_comm (Nat.card S ^ d)]
    refine Nat.mul_lt_mul_of_pos_left ?_ Nat.card_pos
    calc ∏ k, Nat.card (Tc τ (o.A k)) ≤ ∏ _k : Fin d, max (Nat.card τ.D6) 6 := by
          refine Finset.prod_le_prod fun k _ => ?_
          rw [card_T τ]
          cases o.A k
          exacts [le_max_right _ _, le_max_left _ _]
      _ = max (Nat.card τ.D6) 6 ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ < Nat.card S ^ d := Nat.pow_lt_pow_left (max_lt τ.small τ.big) hd
  refine ⟨?_, lt, six⟩
  intro T' _ hT hab hF
  have dv := factor_R τ s o _ T' hT hab hF
  have : Finite T' := (Nat.card_ne_zero.1 (ne_of_gt (Nat.pos_of_dvd_of_pos dv Nat.card_pos))).2
  exact Or.inl (hSuz T' hT hab fun h => h3N (h.trans dv))

/-- **The list data for a group which need not have a connected groupoid**: `HPA.ListData` with trivial
centre, with the arithmetic conditions asked of the group `R` of every component. -/
def ListDataComp (New : ∀ (T : Type) [Group T], Prop) (G : Type) [Group G] : Prop :=
  ∃ (Ob : Type) (_ : Groupoid.{0} Ob) (_ : Finite Ob) (_ : ∀ X Y : Ob, Finite (X ⟶ Y)),
    (∀ o : Ob, Factors New (End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))) ∧
      Nat.card (End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))) < Nat.card G ∧
      6 ∣ Nat.card (End (base o) × Multiplicative (ZMod (Nat.card (Comp o))))) ∧
    ∀ v, v = 5 ∨ v = 8 → ∃ κ : Fin v → Fin v → G → Assemble.Arrow Ob,
      ∀ p r s : Fin v, p < r → r < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
        ListOn {γ | κ p r γ = ⟨B, A, a⟩} {γ | κ r s γ = ⟨C, B, b⟩} {γ | κ p s γ = ⟨C, A, b ≫ a⟩}

include τ in
/-- **A concrete instance**: the list data of `S ^ d` with any group `N` of order prime to three
permuting the factors, `d ≥ 1`. -/
theorem listDataComp_table (Old : ∀ (T : Type) [Group T], Prop)
    (hSuz : ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card T → Old T)
    {d : Nat} {N : Type} [Group N] [Finite N] (s : N →* Equiv.Perm (Fin d)) (hd : d ≠ 0)
    (h3N : ¬ 3 ∣ Nat.card N) :
    ListDataComp (fun T _ => Old T ∨ Nonempty (T ≃* S)) (Gam (S := S) s) :=
  ⟨Pat τ s, inferInstance, inferInstance, inferInstance, R_facts τ Old hSuz s hd h3N,
    fun _ _ => ⟨fun _ _ => kap τ s, fun _ _ _ _ _ _ _ _ a b => fibre_lists τ s a b⟩⟩

include τ in
/-- **The two residual inputs.**  `G` has a normal subgroup `L ≅ S ^ d` of index prime to three, every
automorphism of `S ^ d` being a permutation of factors followed by an inner one.  Then `G` has designs on
five and eight points, given the conjecture for smaller groups of the class. -/
theorem five_eight_ext [IsSimpleGroup S] (Old : ∀ (T : Type) [Group T], Prop)
    (hSuz : ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card T → Old T)
    (hab : ∃ a b : S, a * b ≠ b * a) {G : Type} [Group G] [Finite G] (L : Subgroup G) [L.Normal] (d : Nat) (hd : d ≠ 0)
    (e : L ≃* (Fin d → S)) (hidx : ¬ 3 ∣ L.index)
    (hAut : ∀ f : MulAut (Fin d → S), ∃ (g : Fin d → S) (s : Equiv.Perm (Fin d)),
      ∀ x, f x = g * (fun j => x (s.symm j)) * g⁻¹)
    (ind : ∀ (K : Type) [Group K] [Finite K], Factors (fun T _ => Old T ∨ Nonempty (T ≃* S)) K →
      Nat.card K < Nat.card G → Satisfies K) : F 5 G ∧ F 8 G := by
  let P := Fin d → S
  let c : G →* MulAut P :=
    (MulAut.congr e).toMonoidHom.comp (MulAut.conjNormal (H := L))
  have c_apply : ∀ (g : G) (x : P), ((e.symm (c g x) : L) : G) = g * (e.symm x : L) * g⁻¹ := by
    intro g x
    change ((e.symm (e (MulAut.conjNormal g (e.symm x))) : L) : G) = _
    rw [e.symm_apply_apply, MulAut.conjNormal_apply]
  have c_L : ∀ (p x : P), c ((e.symm p : L) : G) x = p * x * p⁻¹ := by
    intro p x
    apply e.symm.injective
    refine Subtype.ext ?_
    rw [c_apply, map_mul, map_mul, map_inv]
    rfl
  let ph := permHom d S
  have phx : ∀ (s : Equiv.Perm (Fin d)) (x : P), ph s x = fun j => x (s.symm j) := fun _ _ => rfl
  have ph_inj : Function.Injective ph := by
    refine (injective_iff_map_eq_one ph).2 fun s hs => perm_of_conj τ 1 s fun x => ?_
    rw [one_mul, inv_one, mul_one, ← phx, hs]
    rfl
  let N : Subgroup G := ph.range.comap c
  let eP := MonoidHom.ofInjective ph_inj
  let s : N →* Equiv.Perm (Fin d) :=
    eP.symm.toMonoidHom.comp
      { toFun := fun n => (⟨c n.1, n.2⟩ : ph.range)
        map_one' := Subtype.ext (map_one c)
        map_mul' := fun a b => Subtype.ext (map_mul c a.1 b.1) }
  have hs : ∀ n : N, ph (s n) = c n.1 := by
    intro n
    have := eP.apply_symm_apply (⟨c n.1, n.2⟩ : ph.range)
    exact congrArg Subtype.val this
  let f : Gam (S := S) s →* G := SemidirectProduct.lift (L.subtype.comp e.symm.toMonoidHom) N.subtype
    (fun n => by
      refine MonoidHom.ext fun x => ?_
      change ((e.symm (ph (s n) x) : L) : G) = n.1 * ((e.symm x : L) : G) * n.1⁻¹
      rw [hs, c_apply])
  have f_apply : ∀ t : Gam (S := S) s, f t = ((e.symm t.left : L) : G) * t.right.1 := fun _ => rfl
  have trivial_of : ∀ n : N, n.1 ∈ L → n.1 = 1 := by
    intro n hn
    let p : P := e ⟨n.1, hn⟩
    have hp : ((e.symm p : L) : G) = n.1 := by rw [e.symm_apply_apply]
    have key : ∀ x, p * x * p⁻¹ = ph (s n) x := fun x => by rw [← c_L, hp, hs]
    have s1 : s n = 1 := perm_of_conj τ p (s n) fun x => by rw [key, phx]
    have p1 : p = 1 := by
      refine funext fun j => PowerFacts.center_trivial hab _ fun a => ?_
      have h := congrFun (key (Pi.mulSingle j a)) j
      rw [s1, map_one, MulAut.one_apply] at h
      change p j * (Pi.mulSingle j a : Fin d → S) j * (p j)⁻¹ = (Pi.mulSingle j a : Fin d → S) j at h
      rw [Pi.mulSingle_eq_same] at h
      exact mul_inv_eq_iff_eq_mul.1 h
    rw [← hp, p1, map_one]
    rfl
  have f_bij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_one f).2 fun t ht => ?_, fun g => ?_⟩
    · rw [f_apply] at ht
      have hn : t.right.1 ∈ L := by
        rw [eq_inv_of_mul_eq_one_right ht]
        exact inv_mem (SetLike.coe_mem _)
      have h1 := trivial_of _ hn
      rw [h1, mul_one] at ht
      have el : t.left = 1 := by
        have : e.symm t.left = 1 := Subtype.ext ht
        exact e.symm.injective (this.trans (map_one e.symm).symm)
      exact SemidirectProduct.ext el (Subtype.ext h1)
    · obtain ⟨h, t, ht⟩ := hAut (c g)
      let n : G := (((e.symm h : L) : G))⁻¹ * g
      have cn : c n = ph t := by
        refine MulEquiv.ext fun x => ?_
        have h1 : c ((e.symm h : L) : G) (ph t x) = c g x := by rw [c_L, ht, phx]
        have h2 : c n = (c ((e.symm h : L) : G))⁻¹ * c g := by rw [← map_inv, ← map_mul]
        rw [h2, MulAut.mul_apply, ← h1]
        exact (c ((e.symm h : L) : G)).symm_apply_apply _
      refine ⟨⟨h, ⟨n, ⟨t, cn.symm⟩⟩⟩, ?_⟩
      rw [f_apply]
      exact mul_inv_cancel_left _ _
  let E : Gam (S := S) s ≃* G := MulEquiv.ofBijective f f_bij
  -- the order of `N`
  have cardG : Nat.card G = Nat.card S ^ d * Nat.card N := by
    rw [← Nat.card_congr E.toEquiv, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
      Nat.card_fun, Nat.card_fin]
  have cardN : Nat.card N = L.index := by
    have h := L.card_mul_index
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin, cardG] at h
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos (by have := τ.big; omega) d) h).symm
  have h3N : ¬ 3 ∣ Nat.card N := cardN ▸ hidx
  have main : ∀ v, v = 5 ∨ v = 8 → F v G := by
    intro v hv
    refine F_of_mulEquiv E (F_wreath τ s v fun o => ?_)
    obtain ⟨fac, lt, six⟩ := R_facts τ Old hSuz s hd h3N o
    rw [Nat.card_congr E.toEquiv] at lt
    let R := End (base o) × Multiplicative (ZMod (Nat.card (Comp o)))
    have : Nonempty (Comp o) := ⟨base o⟩
    have : NeZero (Nat.card (Comp o)) := ⟨Nat.card_pos.ne'⟩
    have : Finite (End (base o)) := Finite.of_equiv (base o ⟶ base o) End.homEquiv.symm
    refine ind R fac lt v 1 (by omega) le_rfl ?_
    have he : Even (Nat.card R * 1) := by
      rw [mul_one]
      exact even_iff_two_dvd.2 ((by decide : 2 ∣ 6).trans six)
    have h3 : 3 ∣ Nat.card R * 1 := by
      rw [mul_one]
      exact (by decide : 3 ∣ 6).trans six
    exact ⟨Or.inl he, Or.inl h3, fun _ => Or.inr (by omega)⟩
  exact ⟨main 5 (Or.inl rfl), main 8 (Or.inr rfl)⟩

end Wreath

/-- **Adding a simple group with a table.**  `hInn` and `hMult` are facts about one copy of `S`; the
facts about `S ^ d` follow (`PowerFacts.aut_pi`, `PowerFacts.mult_pi`).  `h4`, `h6` are designs over
`N(V2)`; the rest is as in `add_type`. -/
theorem add
    (hHP : ∀ (H : Type) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h2gen : ∀ (H : Type) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ∃ a b : H, Subgroup.closure {a, b} = ⊤)
    (h23 : ∀ (H : Type) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h346 : ∀ (H : Type) [Group H] [Finite H], ¬ CyclicSylow2 H → ¬ 3 ∣ Nat.card H →
      F 3 H → F 4 H → F 6 H → Satisfies H)
    (h4568 : ∀ (H : Type) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (Old : ∀ (T : Type) [Group T], Prop)
    (hIso : ∀ (A B : Type) [Group A] [Group B], (A ≃* B) → Old A → Old B)
    (hSuz : ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card T → Old T)
    (hOld : ∀ (H : Type) [Group H] [Finite H], Factors Old H → Satisfies H)
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (hab : ∃ a b : S, a * b ≠ b * a)
    (τ : SimpleTable S) (h4 : F 4 τ.D2) (h6 : F 6 τ.D2)
    (hInn : ∀ f : MulAut S, ∃ g : S, ∀ x, f x = g * x * g⁻¹)
    (hMult : ∀ (E : Type) [Group E] [Finite E] (p : E →* S), Function.Surjective p →
      p.ker ≤ Subgroup.center E → IsCyclic p.ker → IsPGroup 2 p.ker →
      ⁅(⊤ : Subgroup E), (⊤ : Subgroup E)⁆ = ⊤ → p.ker = ⊥)
    (G : Type) [Group G] [Finite G] (hG : Factors (fun T _ => Old T ∨ Nonempty (T ≃* S)) G) :
    Satisfies G := by
  refine add_type hHP hFT h2gen h23 h3' h346 h4568 Old hIso hSuz hOld S (four_six τ h4 h6).1
    (four_six τ h4 h6).2 ?_ G hG
  intro G _ _ D' L hfac hshape hd ind
  obtain ⟨d, p, hp, hker, hd, -⟩ := hd
  have := hshape.normal_L
  have := hshape.normal_D
  have := hshape.cyclic
  have kerD : p.ker ≤ D'.subgroupOf L := fun x hx => (hker x).1 hx
  have cyc : IsCyclic p.ker := by
    have : IsCyclic (D'.subgroupOf L) :=
      isCyclic_of_injective (G' := D')
        { toFun := fun x => ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
        fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : D' => (z : G)) h))
    exact Subgroup.isCyclic_of_le kerD
  have two : IsPGroup 2 p.ker := by
    have h2 : IsPGroup 2 (D'.subgroupOf L) := hshape.two_group.comap_of_injective L.subtype
      L.subtype_injective
    exact h2.to_le kerD
  have cen : p.ker ≤ Subgroup.center L := fun x hx => by
    refine Subgroup.mem_center_iff.2 fun y => Subtype.ext ?_
    exact hshape.centralizes y.1 y.2 x.1 ((hker x).1 hx)
  have perf : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ := by
    refine Subgroup.map_injective L.subtype_injective ?_
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact hshape.perfect
  have bot := PowerFacts.mult_pi hab hMult d L p hp cen cyc two perf
  let e : L ≃* (Fin d → S) := MulEquiv.ofBijective p ⟨(MonoidHom.ker_eq_bot_iff p).1 bot, hp⟩
  exact five_eight_ext τ Old hSuz hab L d (by omega) e hshape.index_three
    (PowerFacts.aut_pi hab hInn d) ind

end SimpleTable

end HPA

end
