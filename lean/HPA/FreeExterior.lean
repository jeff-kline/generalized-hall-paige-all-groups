-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Assemble

/-! # A design over the group from an inside subgroup and free exterior cells

`D` is a subgroup, `V ≤ D` in the applications, and the complement of `D` is the union of the free two-sided
cells `V (rep i) V`.  Each cell has a colour.  Given a design over `D`, a system of coloured blocks in which
every increasing pair of points receives every colour exactly once, and for every block a list on the cells
(`CellList`), there is a design over the whole group (`F_of_free_cells`).  The lists on the elements come from
the list on the cells by one Latin square on the three vertex shifts (the text after `all:arrows`). -/

@[expose] public section

universe u

namespace HPA

namespace FreeExterior

open HPT

variable {Γ : Type u} [Group Γ] (V : Subgroup Γ) {I C : Type*} (rep : I → Γ) (κ : I → C)

/-- A list on the cells of colours `a`, `b`, `c`: rows `rep x * h * rep y = α * rep z * β` running once
through the cells of each colour. -/
def CellList (a b c : C) : Prop :=
  ∃ (Λ : Type) (x y z : Λ → I) (h α β : Λ → V), Set.BijOn x Set.univ {i | κ i = a} ∧
    Set.BijOn y Set.univ {i | κ i = b} ∧ Set.BijOn z Set.univ {i | κ i = c} ∧
    ∀ l, rep (x l) * h l * rep (y l) = α l * rep (z l) * β l

/-- The elements of the cells of colour `c`. -/
def cellsOf (c : C) : Set Γ := {γ | ∃ a b : V, ∃ i, κ i = c ∧ γ = a * rep i * b}

/-- **The lists on the elements.**  With free and distinct cells, a list on the cells gives a list on the
elements: the three vertex shifts are `(a, b, a b)`. -/
theorem listOn_cells
    (inj : ∀ (a b a' b' : V) i j, (a : Γ) * rep i * b = a' * rep j * b' → a = a' ∧ i = j ∧ b = b')
    {a b c : C} (h : CellList V rep κ a b c) :
    Assemble.ListOn (cellsOf V rep κ a) (cellsOf V rep κ b) (cellsOf V rep κ c) := by
  obtain ⟨Λ, x, y, z, h, α, β, bx, by', bz, e⟩ := h
  have mx : ∀ l, κ (x l) = a := fun l => bx.mapsTo (Set.mem_univ l)
  have my : ∀ l, κ (y l) = b := fun l => by'.mapsTo (Set.mem_univ l)
  have mz : ∀ l, κ (z l) = c := fun l => bz.mapsTo (Set.mem_univ l)
  have ix : Function.Injective x := Set.injOn_univ.1 bx.injOn
  have iy : Function.Injective y := Set.injOn_univ.1 by'.injOn
  have iz : Function.Injective z := Set.injOn_univ.1 bz.injOn
  have sx : ∀ i, κ i = a → ∃ l, x l = i := fun i hi => by
    obtain ⟨l, -, e⟩ := bx.surjOn hi
    exact ⟨l, e⟩
  have sy : ∀ i, κ i = b → ∃ l, y l = i := fun i hi => by
    obtain ⟨l, -, e⟩ := by'.surjOn hi
    exact ⟨l, e⟩
  have sz : ∀ i, κ i = c → ∃ l, z l = i := fun i hi => by
    obtain ⟨l, -, e⟩ := bz.surjOn hi
    exact ⟨l, e⟩
  refine ⟨ULift.{u} (Λ × V × V),
    fun t => (t.down.2.1 : Γ) * rep (x t.down.1) * ((h t.down.1 * t.down.2.2⁻¹ : V) : Γ),
    fun t => (t.down.2.2 : Γ) * rep (y t.down.1) * (((t.down.2.1 * t.down.2.2)⁻¹ : V) : Γ),
    fun t => ((t.down.2.1 * α t.down.1 : V) : Γ) * rep (z t.down.1) *
      ((β t.down.1 * (t.down.2.1 * t.down.2.2)⁻¹ : V) : Γ), ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t _ => ⟨_, _, _, mx _, rfl⟩, Set.injOn_univ.2 ?_, ?_⟩
    · rintro ⟨l, p, q⟩ ⟨l', p', q'⟩ eq
      obtain ⟨e1, e2, e3⟩ := inj _ _ _ _ _ _ eq
      obtain rfl := ix e2
      obtain rfl := e1
      obtain rfl := inv_injective (mul_left_cancel e3)
      rfl
    · rintro _ ⟨p, q, i, hi, rfl⟩
      obtain ⟨l, rfl⟩ := sx i hi
      refine ⟨⟨l, p, q⁻¹ * h l⟩, Set.mem_univ _, ?_⟩
      change (p : Γ) * rep (x l) * ((h l * (q⁻¹ * h l)⁻¹ : V) : Γ) = _
      rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  · refine ⟨fun t _ => ⟨_, _, _, my _, rfl⟩, Set.injOn_univ.2 ?_, ?_⟩
    · rintro ⟨l, p, q⟩ ⟨l', p', q'⟩ eq
      obtain ⟨e1, e2, e3⟩ := inj _ _ _ _ _ _ eq
      obtain rfl := iy e2
      obtain rfl := e1
      obtain rfl := mul_right_cancel (inv_injective e3)
      rfl
    · rintro _ ⟨p, q, i, hi, rfl⟩
      obtain ⟨l, rfl⟩ := sy i hi
      refine ⟨⟨l, q⁻¹ * p⁻¹, p⟩, Set.mem_univ _, ?_⟩
      change (p : Γ) * rep (y l) * (((q⁻¹ * p⁻¹ * p)⁻¹ : V) : Γ) = _
      rw [inv_mul_cancel_right, inv_inv]
  · refine ⟨fun t _ => ⟨_, _, _, mz _, rfl⟩, Set.injOn_univ.2 ?_, ?_⟩
    · rintro ⟨l, p, q⟩ ⟨l', p', q'⟩ eq
      obtain ⟨e1, e2, e3⟩ := inj _ _ _ _ _ _ eq
      obtain rfl := iz e2
      obtain rfl := mul_right_cancel e1
      obtain rfl := mul_left_cancel (inv_injective (mul_left_cancel e3))
      rfl
    · rintro _ ⟨p, q, i, hi, rfl⟩
      obtain ⟨l, rfl⟩ := sz i hi
      refine ⟨⟨l, p * (α l)⁻¹, (p * (α l)⁻¹)⁻¹ * (q⁻¹ * β l)⟩, Set.mem_univ _, ?_⟩
      change ((p * (α l)⁻¹ * α l : V) : Γ) * rep (z l) *
        ((β l * (p * (α l)⁻¹ * ((p * (α l)⁻¹)⁻¹ * (q⁻¹ * β l)))⁻¹ : V) : Γ) = _
      rw [inv_mul_cancel_right, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  · rintro ⟨⟨l, p, q⟩⟩
    change (p : Γ) * rep (x l) * ((h l * q⁻¹ : V) : Γ) * ((q : Γ) * rep (y l) * (((p * q)⁻¹ : V) : Γ)) =
      ((p * α l : V) : Γ) * rep (z l) * ((β l * (p * q)⁻¹ : V) : Γ)
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
    calc (p : Γ) * rep (x l) * ((h l : Γ) * (q : Γ)⁻¹) * ((q : Γ) * rep (y l) * ((p : Γ) * q)⁻¹)
        = (p : Γ) * (rep (x l) * h l * rep (y l)) * ((p : Γ) * q)⁻¹ := by group
      _ = _ := by
          rw [e l]
          group

/-- **A design over the group** from a design over `D` and free exterior cells. -/
theorem F_of_free_cells [Finite Γ] (D : Subgroup Γ)
    (inj : ∀ (a b a' b' : V) i j, (a : Γ) * rep i * b = a' * rep j * b' → a = a' ∧ i = j ∧ b = b')
    (out : ∀ (a b : V) i, (a : Γ) * rep i * b ∉ D)
    (cover : ∀ γ : Γ, γ ∈ D ∨ ∃ a b : V, ∃ i, γ = a * rep i * b)
    {v n : ℕ} (T : Fin n → Finset (Fin v)) (hT : ∀ j, (T j).card = 3) (col : Fin n → Fin v → Fin v → C)
    (once : ∀ p q, p < q → ∀ c : C, ∃! j, p ∈ T j ∧ q ∈ T j ∧ col j p q = c)
    (lists : ∀ j p q s, p ∈ T j → q ∈ T j → s ∈ T j → p < q → q < s →
      CellList V rep κ (col j p q) (col j q s) (col j p s))
    (hD : F v D) : F v Γ := by
  obtain ⟨ι, hι, S, g, hS, hd⟩ := hD
  refine Assemble.F_of_rows (ρ := ι ⊕ ULift.{u} (Fin n)) (Sum.elim S fun j => T j.down) ?_
    (Sum.elim (fun r p q => {((g r p * (g r q)⁻¹ : D) : Γ)}) fun j p q => cellsOf V rep κ (col j.down p q))
    ?_ ?_
  · rintro (r | j)
    · simpa using hS r
    · exact hT _
  · intro p q hpq γ
    rcases cover γ with hγ | ⟨a, b, i, hγ⟩
    · obtain ⟨⟨r, hr⟩, uniq⟩ := Nat.card_eq_one_iff_exists.1 (hd p q hpq.ne ⟨γ, hγ⟩)
      refine ⟨.inl r, ⟨hr.1, hr.2.1, ?_⟩, ?_⟩
      · exact (congrArg Subtype.val hr.2.2).symm
      · rintro (r' | j) ⟨h1, h2, h3⟩
        · have e : g r' p * (g r' q)⁻¹ = ⟨γ, hγ⟩ := Subtype.ext h3.symm
          exact congrArg (fun z => Sum.inl z.1) (uniq ⟨r', h1, h2, e⟩)
        · obtain ⟨a, b, i, -, e⟩ := h3
          exact absurd (e ▸ hγ) (out a b i)
    · obtain ⟨j, hj, uniq⟩ := once p q hpq (κ i)
      refine ⟨.inr ⟨j⟩, ⟨hj.1, hj.2.1, a, b, i, hj.2.2.symm, hγ⟩, ?_⟩
      rintro (r' | j') ⟨h1, h2, h3⟩
      · have e : γ = ((g r' p * (g r' q)⁻¹ : D) : Γ) := h3
        have mem : γ ∈ D := e ▸ SetLike.coe_mem _
        rw [hγ] at mem
        exact absurd mem (out a b i)
      · obtain ⟨a', b', i', hi', e⟩ := h3
        obtain ⟨-, rfl, -⟩ := inj _ _ _ _ _ _ (hγ.symm.trans e)
        have := uniq j'.down ⟨h1, h2, hi'.symm⟩
        exact congrArg Sum.inr (ULift.down_injective this)
  · rintro (r | j) p q s hp hq hs hpq hqs
    · refine ⟨PUnit, fun _ => ((g r p * (g r q)⁻¹ : D) : Γ), fun _ => ((g r q * (g r s)⁻¹ : D) : Γ),
        fun _ => ((g r p * (g r s)⁻¹ : D) : Γ), ?_, ?_, ?_, fun _ => ?_⟩
      iterate 3
        exact ⟨fun _ _ => rfl, fun a _ b _ _ => Subsingleton.elim a b,
          fun w hw => ⟨⟨⟩, Set.mem_univ _, hw.symm⟩⟩
      rw [← Subgroup.coe_mul]
      congr 1
      group
    · exact listOn_cells V rep κ inj (lists _ _ _ _ hp hq hs hpq hqs)

end FreeExterior

end HPA

end
