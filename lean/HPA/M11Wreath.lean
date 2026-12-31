-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.M11Fill
public import HPA.Components
public import HPA.AddType
public import Mathlib.GroupTheory.Nilpotent

/-! # The two residual inputs for `M11`, at every number of positions

`Γ = (Fin d → M11) ⋊ N`, `N` permuting the `d` positions.  A position of an element is *inside* if its
entry lies in `D = N(V)` and *outside* otherwise.  The formal arrows are: between patterns of positions
`Fin d → Bool`, an element of `N` with a colour at each position, the colour being the entry itself at an
inside position and the `C₆` colour of its cell at an outside one.  The fibre of an arrow is a product over
positions, and composable fibres carry a list, position by position (`listU`).  So `F v Γ` follows from a
design over `R = End o × C_M` for each component (`F_wreath`).  `R` is an extension of a subgroup of `N` by
a solvable group. -/

@[expose] public noncomputable section

namespace HPA

namespace Mathieu11

open HPT CategoryTheory FreeExterior Assemble M11Data

attribute [local irreducible] comp dig enc perm ds vs reps id0

/-! ## One position -/

/-- The colours: an inside element, or a class modulo six. -/
abbrev Col := D × Multiplicative (ZMod 6)

/-- The `C₆` colour of an exterior element. -/
def colM (g : M11) : Multiplicative (ZMod 6) :=
  open Classical in
  if h : ∃ i, ∃ a b : V, g = a * rep i * b then .ofAdd (colour col6 6 h.choose) else 1

theorem colM_eq (i : Fin 96) (a b : V) :
    colM ((a : M11) * rep i * b) = .ofAdd (colour col6 6 i) := by
  have h : ∃ j, ∃ a' b' : V, (a : M11) * rep i * b = a' * rep j * b' := ⟨i, a, b, rfl⟩
  rw [colM, dite_eq_left h]
  obtain ⟨a', b', e⟩ := h.choose_spec
  rw [← (inj _ _ _ _ _ _ e).2.1]

/-- The colours allowed at an inside (`true`) or outside position. -/
def T : Bool → Subgroup Col
  | true => Subgroup.prod ⊤ ⊥
  | false => Subgroup.prod ⊥ ⊤

open Classical in
def colOf (g : M11) : Col := if h : g ∈ D then (⟨g, h⟩, 1) else (1, colM g)

/-- The elements of one position with a given kind and colour. -/
def U (b : Bool) (c : Col) : Set M11 := {g | (open Classical in decide (g ∈ D)) = b ∧ colOf g = c}

theorem colOf_mem (g : M11) : colOf g ∈ T (open Classical in decide (g ∈ D)) := by
  classical
  unfold colOf
  split
  · rename_i h
    rw [decide_eq_true h]
    exact ⟨Subgroup.mem_top _, Subgroup.mem_bot.2 rfl⟩
  · rename_i h
    rw [decide_eq_false h]
    exact ⟨Subgroup.mem_bot.2 rfl, Subgroup.mem_top _⟩

theorem U_true (c : Col) (hc : c ∈ T true) : U true c = {(c.1 : M11)} := by
  classical
  have h2 : c.2 = 1 := Subgroup.mem_bot.1 hc.2
  ext g
  constructor
  · rintro ⟨h, e⟩
    have hg : g ∈ D := of_decide_eq_true h
    rw [colOf, dite_eq_left hg] at e
    exact congrArg (fun z : Col => (z.1 : M11)) e
  · intro e
    rw [Set.mem_singleton_iff] at e
    subst e
    refine ⟨decide_eq_true c.1.2, ?_⟩
    rw [colOf, dite_eq_left c.1.2]
    exact Prod.ext rfl h2.symm

theorem U_false (c : Col) (hc : c ∈ T false) :
    U false c = cellsOf V rep (colour col6 6) c.2.toAdd := by
  classical
  have h1 : c.1 = 1 := Subgroup.mem_bot.1 hc.1
  ext g
  constructor
  · rintro ⟨h, e⟩
    have hg : g ∉ D := of_decide_eq_false h
    obtain hg' | ⟨a, b, i, ei⟩ := cover g
    · exact absurd hg' hg
    refine ⟨a, b, i, ?_, ei⟩
    rw [colOf, dite_eq_right hg, ei, colM_eq] at e
    exact congrArg (fun z : Col => z.2.toAdd) e
  · rintro ⟨a, b, i, hi, rfl⟩
    have hg := out a b i
    refine ⟨decide_eq_false hg, ?_⟩
    rw [colOf, dite_eq_right hg, colM_eq, hi]
    exact Prod.ext h1.symm rfl

/-- **The lists at one position.** -/
theorem listU (b : Bool) (c c' : Col) (h : c ∈ T b) (h' : c' ∈ T b) :
    ListOn (U b c) (U b c') (U b (c * c')) := by
  cases b
  · rw [U_false c h, U_false c' h', U_false _ (mul_mem h h')]
    exact listOn_cells V rep (colour col6 6) inj (lists6 _ _)
  · rw [U_true c h, U_true c' h', U_true _ (mul_mem h h')]
    refine ⟨PUnit, fun _ => (c.1 : M11), fun _ => (c'.1 : M11), fun _ => ((c * c').1 : M11), ?_, ?_, ?_,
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

abbrev Gam := (Fin d → M11) ⋊[(permHom d M11).comp σ] N

abbrev Wr := (Fin d → Col) ⋊[(permHom d Col).comp σ] N

/-- The patterns of inside and outside positions. -/
structure Pat (σ : N →* Equiv.Perm (Fin d)) where
  A : Fin d → Bool

theorem symm_mul (n m : N) (j : Fin d) : (σ (n * m)).symm j = (σ m).symm ((σ n).symm j) := by
  rw [map_mul]
  rfl

theorem symm_inv (n : N) (j : Fin d) : (σ n⁻¹).symm j = σ n j := by
  rw [map_inv]
  rfl

/-- The arrows `X ⟶ Y`. -/
def Arr (X Y : Pat σ) : Type :=
  {w : Wr σ // (∀ j, Y.A j = X.A ((σ w.right).symm j)) ∧ ∀ j, w.left j ∈ T (Y.A j)}

instance : Groupoid.{0} (Pat σ) where
  Hom := Arr σ
  id X := ⟨1, fun j => by
    change X.A j = X.A ((σ (1 : N)).symm j)
    rw [map_one]
    rfl, fun _ => one_mem _⟩
  comp {X Y Z} f g := ⟨g.1 * f.1, fun j => by
    change Z.A j = X.A ((σ (g.1.right * f.1.right)).symm j)
    rw [symm_mul, g.2.1 j, f.2.1], fun j => by
    change g.1.left j * f.1.left ((σ g.1.right).symm j) ∈ T (Z.A j)
    refine mul_mem (g.2.2 j) ?_
    rw [g.2.1 j]
    exact f.2.2 _⟩
  inv {X Y} f := ⟨f.1⁻¹, fun j => by
    change X.A j = Y.A ((σ f.1.right⁻¹).symm j)
    rw [symm_inv, f.2.1, Equiv.symm_apply_apply], fun j => by
    change (f.1.left ((σ f.1.right⁻¹).symm j))⁻¹ ∈ T (X.A j)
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

instance : Finite (Pat σ) := Finite.of_injective Pat.A fun ⟨_⟩ ⟨_⟩ e => by cases e; rfl

instance [Finite N] : Finite (Wr σ) := Finite.of_equiv _ SemidirectProduct.equivProd.symm

instance [Finite N] : Finite (Gam σ) := Finite.of_equiv _ SemidirectProduct.equivProd.symm

instance [Finite N] (X Y : Pat σ) : Finite (X ⟶ Y) :=
  inferInstanceAs (Finite (Subtype fun _ : Wr σ => _))

open Classical in
/-- The arrow of an element. -/
def kap (γ : Gam σ) : Assemble.Arrow (Pat σ) :=
  ⟨⟨fun j => decide (γ.left (σ γ.right j) ∈ D)⟩, ⟨fun j => decide (γ.left j ∈ D)⟩,
    ⟨⟨fun j => colOf (γ.left j), γ.right⟩, fun j => by
      change decide (γ.left j ∈ D) = decide (γ.left (σ γ.right ((σ γ.right).symm j)) ∈ D)
      rw [Equiv.apply_symm_apply], fun j => colOf_mem _⟩⟩

theorem arrow_ext {X Y X' : Pat σ} (a : X ⟶ Y) (a' : X' ⟶ Y) (h : a.1 = a'.1) :
    (⟨X, Y, a⟩ : Assemble.Arrow (Pat σ)) = ⟨X', Y, a'⟩ := by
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

/-- The fibre of an arrow is a product over positions. -/
theorem fibre {X Y : Pat σ} (a : X ⟶ Y) (γ : Gam σ) :
    kap σ γ = ⟨X, Y, a⟩ ↔ γ.right = a.1.right ∧ ∀ j, γ.left j ∈ U (Y.A j) (a.1.left j) := by
  classical
  constructor
  · intro h
    have hY := congrArg (fun z : Assemble.Arrow (Pat σ) => z.2.1.A) h
    have hw := congrArg (fun z : Assemble.Arrow (Pat σ) => z.2.2.1) h
    refine ⟨congrArg SemidirectProduct.right hw, fun j => ⟨congrFun hY j, ?_⟩⟩
    exact congrFun (congrArg SemidirectProduct.left hw) j
  · rintro ⟨hr, hl⟩
    have hY : (kap σ γ).2.1 = Y := by
      obtain ⟨y⟩ := Y
      exact congrArg Pat.mk (funext fun j => (hl j).1)
    have hw : (kap σ γ).2.2.1 = a.1 := SemidirectProduct.ext (funext fun j => (hl j).2) hr
    revert hY hw
    generalize kap σ γ = k
    obtain ⟨X', Y', a'⟩ := k
    intro hY hw
    dsimp only at hY hw
    subst hY
    exact arrow_ext σ a' a hw

/-- **The lists on composable fibres.** -/
theorem fibre_lists {X Y Z : Pat σ} (a : Y ⟶ X) (b : Z ⟶ Y) :
    ListOn {γ | kap σ γ = ⟨Y, X, a⟩} {γ | kap σ γ = ⟨Z, Y, b⟩} {γ | kap σ γ = ⟨Z, X, b ≫ a⟩} := by
  classical
  let s := σ a.1.right
  have hb : ∀ j, b.1.left (s.symm j) ∈ T (X.A j) := fun j => by
    rw [a.2.1 j]
    exact b.2.2 _
  choose Λ x y z bx by' bz mul using fun j => listU (X.A j) _ _ (a.2.2 j) (hb j)
  have mx : ∀ j l, x j l ∈ U (X.A j) (a.1.left j) := fun j l => (bx j).mapsTo (Set.mem_univ l)
  have mz : ∀ j l, z j l ∈ U (X.A j) (a.1.left j * b.1.left (s.symm j)) := fun j l =>
    (bz j).mapsTo (Set.mem_univ l)
  -- the second factor, at its own positions
  have eY : ∀ k, X.A (s k) = Y.A k := fun k => by
    rw [a.2.1 (s k)]
    exact congrArg Y.A (s.symm_apply_apply k)
  have ec : ∀ k, b.1.left (s.symm (s k)) = b.1.left k := fun k => by rw [s.symm_apply_apply]
  have uy : ∀ k, U (X.A (s k)) (b.1.left (s.symm (s k))) = U (Y.A k) (b.1.left k) := fun k => by
    rw [eY, ec]
  have my : ∀ k l, y (s k) l ∈ U (Y.A k) (b.1.left k) := fun k l =>
    uy k ▸ (by' (s k)).mapsTo (Set.mem_univ l)
  refine ⟨∀ j, Λ j, fun l => ⟨fun j => x j (l j), a.1.right⟩,
    fun l => ⟨fun k => y (s k) (l (s k)), b.1.right⟩,
    fun l => ⟨fun j => z j (l j), a.1.right * b.1.right⟩, ?_, ?_, ?_, fun l => ?_⟩
  · refine ⟨fun l _ => (fibre σ a _).2 ⟨rfl, fun j => mx j _⟩, Set.injOn_univ.2 fun l l' e => ?_,
      fun γ hγ => ?_⟩
    · exact funext fun j => (bx j).injOn (Set.mem_univ _) (Set.mem_univ _)
        (congrFun (congrArg SemidirectProduct.left e) j)
    · obtain ⟨hr, hl⟩ := (fibre σ a γ).1 hγ
      choose l _ el using fun j => (bx j).surjOn (hl j)
      exact ⟨l, Set.mem_univ _, SemidirectProduct.ext (funext el) hr.symm⟩
  · refine ⟨fun l _ => (fibre σ b _).2 ⟨rfl, fun k => my k _⟩, Set.injOn_univ.2 fun l l' e => ?_,
      fun γ hγ => ?_⟩
    · refine funext fun j => ?_
      obtain ⟨k, rfl⟩ := s.surjective j
      exact (by' (s k)).injOn (Set.mem_univ _) (Set.mem_univ _)
        (congrFun (congrArg SemidirectProduct.left e) k)
    · obtain ⟨hr, hl⟩ := (fibre σ b γ).1 hγ
      have : ∀ j, ∃ l, y j l = γ.left (s.symm j) := fun j => by
        obtain ⟨k, rfl⟩ := s.surjective j
        rw [s.symm_apply_apply]
        obtain ⟨l, -, el⟩ := (by' (s k)).surjOn (show γ.left k ∈ _ from (uy k).symm ▸ hl k)
        exact ⟨l, el⟩
      choose l el using this
      refine ⟨l, Set.mem_univ _, SemidirectProduct.ext (funext fun k => ?_) hr.symm⟩
      change y (s k) (l (s k)) = γ.left k
      rw [el, s.symm_apply_apply]
  · refine ⟨fun l _ => (fibre σ (b ≫ a) _).2 ⟨rfl, fun j => mz j _⟩, Set.injOn_univ.2 fun l l' e => ?_,
      fun γ hγ => ?_⟩
    · exact funext fun j => (bz j).injOn (Set.mem_univ _) (Set.mem_univ _)
        (congrFun (congrArg SemidirectProduct.left e) j)
    · obtain ⟨hr, hl⟩ := (fibre σ (b ≫ a) γ).1 hγ
      choose l _ el using fun j => (bz j).surjOn (show γ.left j ∈ U (X.A j)
        (a.1.left j * b.1.left (s.symm j)) from hl j)
      exact ⟨l, Set.mem_univ _, SemidirectProduct.ext (funext el) hr.symm⟩
  · refine SemidirectProduct.ext (funext fun j => ?_) rfl
    change x j (l j) * y (s (s.symm j)) (l (s (s.symm j))) = z j (l j)
    have key : ∀ i, i = j → x j (l j) * y i (l i) = z j (l j) := by
      rintro i rfl
      exact mul i (l i)
    exact key _ (s.apply_symm_apply j)

/-- **The residual design for `M11`** from designs over the groups `R` of the components. -/
theorem F_wreath [Finite N] (v : Nat)
    (h : ∀ o : Pat σ, F v (End (base o) × Multiplicative (ZMod (Nat.card (Comp o))))) :
    F v (Gam σ) :=
  F_of_lists_components (fun _ _ => kap σ)
    (fun _ _ _ _ _ _ _ _ a b => fibre_lists σ a b) h

/-! ## The group `R` of a component -/

theorem solvable_D : Group.IsSolvable D := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let W : Subgroup D := V.subgroupOf D
  have : W.Normal := Subgroup.normal_in_normalizer
  have cw : Nat.card W = 9 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe v_le_D).toEquiv, card_V]
  have hW : IsPGroup 3 W := IsPGroup.of_card (n := 2) (by rw [cw]; rfl)
  have hQ : IsPGroup 2 (D ⧸ W) := by
    refine IsPGroup.of_card (n := 4) ?_
    have e := W.card_eq_card_quotient_mul_card_subgroup
    rw [card_D, cw] at e
    omega
  have : Group.IsNilpotent W := hW.isNilpotent
  have : Group.IsNilpotent (D ⧸ W) := hQ.isNilpotent
  exact Group.isSolvable_of_ker_le_range W.subtype (QuotientGroup.mk' W)
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

theorem solvable_pi (ι A : Type) [Group A] [Group.IsSolvable A] : Group.IsSolvable (ι → A) := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := A)
  refine ⟨⟨n, (Subgroup.eq_bot_iff_forall _).2 fun x hx => funext fun j => ?_⟩⟩
  have := Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom (fun _ : ι => A) j) n
    (Subgroup.mem_map_of_mem _ hx)
  rw [hn] at this
  exact Subgroup.mem_bot.1 this

/-- The number of arrows from `o`. -/
theorem card_arrows [Finite N] (o : Pat σ) :
    Nat.card (Σ A : Comp o, (base o ⟶ A)) =
      Nat.card N * ∏ k, Nat.card (T (o.A k)) := by
  classical
  have := Fintype.ofFinite N
  let tgt : N → Pat σ := fun n => ⟨fun j => o.A ((σ n).symm j)⟩
  let mk : (Σ n : N, ∀ j, T (o.A ((σ n).symm j))) → Σ A : Comp o, (base o ⟶ A) := fun t =>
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
      change Arr σ o ⟨y⟩ at a
      obtain ⟨w, h1, h2⟩ := a
      have ey : y = fun j => o.A ((σ w.right).symm j) := funext h1
      subst ey
      exact ⟨⟨w.right, fun j => ⟨w.left j, h2 j⟩⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective mk bij, Nat.card_sigma]
  have : ∀ n : N, Nat.card (∀ j, T (o.A ((σ n).symm j))) = ∏ k, Nat.card (T (o.A k)) := by
    intro n
    rw [Nat.card_pi]
    exact Equiv.prod_comp (σ n).symm (fun k => Nat.card (T (o.A k)))
  rw [Finset.sum_congr rfl fun n _ => this n, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, smul_eq_mul]

theorem card_T (b : Bool) : Nat.card (T b) = cond b 144 6 := by
  have h6 : Nat.card (Multiplicative (ZMod 6)) = 6 := Nat.card_zmod 6
  cases b
  · have e : T false ≃ Multiplicative (ZMod 6) :=
      { toFun := fun c => c.1.2
        invFun := fun x => ⟨(1, x), Subgroup.mem_bot.2 rfl, Subgroup.mem_top _⟩
        left_inv := fun c => Subtype.ext (Prod.ext (Subgroup.mem_bot.1 c.2.1).symm rfl)
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans h6
  · have e : T true ≃ D :=
      { toFun := fun c => c.1.1
        invFun := fun x => ⟨(x, 1), Subgroup.mem_top _, Subgroup.mem_bot.2 rfl⟩
        left_inv := fun c => Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.1 c.2.2).symm)
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans card_D

def arrVal {X Y : Pat σ} (a : X ⟶ Y) : Wr σ := a.1

def wr {o : Pat σ} (e : End (base o)) : Wr σ := arrVal σ (X := o) (Y := o) e.asHom

/-- `R` maps to `N` with solvable kernel; so its nonabelian simple factors have order dividing `|N|`. -/
theorem factor_R [Finite N] (o : Pat σ) (M : Nat) (T' : Type) [Group T'] (hs : IsSimpleGroup T')
    (hab : ∃ a b : T', a * b ≠ b * a)
    (hF : IsFactor (End (base o) × Multiplicative (ZMod M)) T') : Nat.card T' ∣ Nat.card N := by
  have := solvable_D
  let f : End (base o) × Multiplicative (ZMod M) →* N :=
    { toFun := fun r => (wr σ r.1).right
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have ker : Group.IsSolvable f.ker := by
    have : Group.IsSolvable Col := inferInstance
    have := solvable_pi (Fin d) Col
    let g : f.ker →* (Fin d → Col) × Multiplicative (ZMod M) :=
      { toFun := fun r => ((wr σ r.1.1).left, r.1.2)
        map_one' := rfl
        map_mul' := fun r r' => by
          have h1 : (wr σ r.1.1).right = 1 := r.2
          refine Prod.ext (funext fun j => ?_) rfl
          change (wr σ r.1.1).left j *
            (wr σ r'.1.1).left ((σ (wr σ r.1.1).right).symm j) = _
          rw [h1, map_one]
          rfl }
    refine Group.isSolvable_of_isSolvable_injective (f := g) fun r r' e => ?_
    have h1 : (wr σ r.1.1).right = 1 := r.2
    have h2 : (wr σ r'.1.1).right = 1 := r'.2
    have el := congrArg Prod.fst e
    have em := congrArg Prod.snd e
    have ew : (wr σ r.1.1) = (wr σ r'.1.1) := SemidirectProduct.ext el (h1.trans h2.symm)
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

end Mathieu11

end HPA

end
