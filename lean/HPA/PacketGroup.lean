-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.PacketFill
public import HPA.AffineCells
public import HPA.Arrows

/-! # Group labels in the allocation of `all:packet`

A *list of multiplicity two* on the group `R` is a family of triples of corner labels in which every
element of `R` is the quotient on each side exactly twice (`IsList`).  Such a list exists for every finite
group, by the Hall–Paige theorem (`exists_list`, with `Division.HallPaige` as a hypothesis).

`group_filling_five` and `group_filling_eight` give, for `1 ≤ ℓ ≤ 5`, rows on five and on eight points
with a label in `R` at each corner and an assignment of parts on each side, such that every ordered pair
of points receives every element of `R` with every assignment exactly once.  As in the paper, the
designated triangles carry the list repeated `D / 2` times with one assignment on both spokes, the base
assignments are distinct per element, and the other triangles carry the list.  At eight points and
`ℓ = 1` a design over `R` of multiplicity six is used in addition; it is a hypothesis there
(`exists_six` supplies it when `R` has a complete mapping; `HPA.PacketSix` builds it for every finite
group, so that `group_filling_eight_all` has no such hypothesis).

`isDesign_of_filling` reads a filling as a design over `R` of multiplicity `18 ^ l`, and
`arrows_of_filling` performs the translation of `all:arrows`: with `R` the loop group times `C_M`, every
arrow of the groupoid occurs exactly once with every assignment on each ordered pair.

Not formalized here: the lists inside the parts (three ordinary parts, or two exceptional spokes and an
ordinary base), and the central lift. -/

@[expose] public section

universe u

namespace HPA

open HPT

namespace Packet

variable {R : Type u} [Group R] {P : Type}

/-- The quotient of the corner labels on a side. -/
def qt (g : Fin 3 → R) (s : Fin 3) : R := g (tl s) * (g (hd s))⁻¹

/-- A list of multiplicity `m` on `R`. -/
def IsList {κ : Type u} (w : κ → Fin 3 → R) (m : ℕ) : Prop :=
  ∀ s y, Nat.card {k // qt (w k) s = y} = m

/-- The side `s` of the row goes between `p` and `q`, and the label quotient from `p` to `q` is `y`. -/
def Reads (v : Fin 3 → P) (g : Fin 3 → R) (s : Fin 3) (p q : P) (y : R) : Prop :=
  (v (tl s) = p ∧ v (hd s) = q ∧ qt g s = y) ∨ (v (tl s) = q ∧ v (hd s) = p ∧ (qt g s)⁻¹ = y)

/-- A filling of the points `P` by elements of `R` with assignments. -/
def GroupFilling (P : Type) (R : Type u) [Group R] (l : ℕ) : Prop :=
  ∃ (ρ : Type u) (_ : Finite ρ) (v : ρ → Fin 3 → P) (g : ρ → Fin 3 → R)
    (lab : ρ → Fin 3 → Assign l),
    (∀ r, Function.Injective (v r)) ∧ (∀ r, Admissible (lab r)) ∧
    ∀ p q : P, p ≠ q → ∀ (y : R) (a : Assign l),
      ∃! t : ρ × Fin 3, Reads (v t.1) (g t.1) t.2 p q y ∧ lab t.1 t.2 = a

theorem reads_side {v : Fin 3 → P} {g : Fin 3 → R} {s : Fin 3} {p q : P} {y : R}
    (h : Reads v g s p q y) : side v s = s(p, q) := by
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · rw [side, h1, h2]
  · rw [side, h1, h2, Sym2.eq_swap]

/-- On a side between `p` and `q` the condition fixes one value of the quotient. -/
theorem reads_iff {v : Fin 3 → P} {s : Fin 3} {p q : P}
    (hpq : p ≠ q) (h : side v s = s(p, q)) (y : R) :
    ∃ z : R, ∀ g : Fin 3 → R, Reads v g s p q y ↔ qt g s = z := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨y, fun g => ⟨?_, fun e => Or.inl ⟨h1, h2, e⟩⟩⟩
    rintro (⟨-, -, e⟩ | ⟨a, -, -⟩)
    · exact e
    · exact absurd (h1.symm.trans a) hpq
  · refine ⟨y⁻¹, fun g => ⟨?_, fun e => Or.inr ⟨h1, h2, by rw [e, inv_inv]⟩⟩⟩
    rintro (⟨a, -, -⟩ | ⟨-, -, e⟩)
    · exact absurd (a.symm.trans h1) hpq
    · rw [← e, inv_inv]

/-- A family of triangles each carrying a list of multiplicity `m`. -/
theorem card_list {A κ : Type u} [Finite A] [Finite κ] (v : A → Fin 3 → P)
    (w : κ → Fin 3 → R) {m : ℕ} (hw : IsList w m) (p q : P)
    (hpq : p ≠ q) (y : R) :
    Nat.card {t : (A × κ) × Fin 3 // Reads (v t.1.1) (w t.1.2) t.2 p q y} =
      m * Nat.card {t : A × Fin 3 // side (v t.1) t.2 = s(p, q)} := by
  classical
  have e : {t : (A × κ) × Fin 3 // Reads (v t.1.1) (w t.1.2) t.2 p q y} ≃
      Σ t : {t : A × Fin 3 // side (v t.1) t.2 = s(p, q)},
        {k : κ // Reads (v t.1.1) (w k) t.1.2 p q y} :=
    { toFun := fun t => ⟨⟨(t.1.1.1, t.1.2), reads_side t.2⟩, ⟨t.1.1.2, t.2⟩⟩
      invFun := fun t => ⟨((t.1.1.1, t.2.1), t.1.1.2), t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have fib : ∀ t : {t : A × Fin 3 // side (v t.1) t.2 = s(p, q)},
      Nat.card {k : κ // Reads (v t.1.1) (w k) t.1.2 p q y} = m := by
    intro t
    obtain ⟨z, hz⟩ := reads_iff hpq t.2 y
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun k => hz (w k))]
    exact hw _ _
  have := Fintype.ofFinite {t : A × Fin 3 // side (v t.1) t.2 = s(p, q)}
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [fib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  exact mul_comm _ _

theorem card_sum_reads {A B : Type u} [Finite A] [Finite B] (v : A → Fin 3 → P)
    (v' : B → Fin 3 → P) (g : A → Fin 3 → R) (g' : B → Fin 3 → R) (p q : P) (y : R) :
    Nat.card {t : (A ⊕ B) × Fin 3 //
        Reads (Sum.elim v v' t.1) (Sum.elim g g' t.1) t.2 p q y} =
      Nat.card {t : A × Fin 3 // Reads (v t.1) (g t.1) t.2 p q y} +
        Nat.card {t : B × Fin 3 // Reads (v' t.1) (g' t.1) t.2 p q y} := by
  rw [← Nat.card_sum]
  exact Nat.card_congr
    { toFun := fun t => match t with
        | ⟨(.inl a, s), h⟩ => .inl ⟨(a, s), h⟩
        | ⟨(.inr b, s), h⟩ => .inr ⟨(b, s), h⟩
      invFun := Sum.elim (fun t => ⟨(.inl t.1.1, t.1.2), t.2⟩) (fun t => ⟨(.inr t.1.1, t.1.2), t.2⟩)
      left_inv := by rintro ⟨⟨a | b, s⟩, h⟩ <;> rfl
      right_inv := by rintro (⟨⟨a, s⟩, h⟩ | ⟨⟨b, s⟩, h⟩) <;> rfl }

/-- The rows given by a complete mapping: each element once on each side. -/
theorem list_of_completeMapping [Finite R] (h : HasCompleteMapping R) :
    ∃ w : R → Fin 3 → R, IsList w 1 := by
  obtain ⟨f, hf, hg⟩ := h
  refine ⟨fun x => ![1, x⁻¹, (f x)⁻¹], fun s y => ?_⟩
  have one : ∀ φ : R → R, Function.Bijective φ → Nat.card {k // φ k = y} = 1 := by
    intro φ hφ
    obtain ⟨k, hk⟩ := hφ.2 y
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨k, hk⟩, fun z => Subtype.ext (hφ.1 (z.2.trans hk.symm))⟩
  have three : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
  rcases three s with rfl | rfl | rfl
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)).trans (one id Function.bijective_id)
    change 1 * (x⁻¹)⁻¹ = y ↔ x = y
    rw [one_mul, inv_inv]
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)).trans (one f hf)
    change 1 * ((f x)⁻¹)⁻¹ = y ↔ f x = y
    rw [one_mul, inv_inv]
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)).trans (one _ hg)
    change x⁻¹ * ((f x)⁻¹)⁻¹ = y ↔ x⁻¹ * f x = y
    rw [inv_inv]

/-- **A list of multiplicity two on every finite group** (from Hall–Paige). -/
theorem exists_list (hHP : Division.HallPaige.{u}) [Finite R] :
    ∃ (κ : Type u) (_ : Finite κ) (w : κ → Fin 3 → R), IsList w 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h2 : 2 ∣ Nat.card R
  · -- a complete mapping of `R × C₂`, projected
    have cm : HasCompleteMapping (R × Multiplicative (ZMod 2)) := by
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := R) 2 h2
      let c : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
      let H : Subgroup (R × Multiplicative (ZMod 2)) := (Subgroup.zpowers x).prod ⊤
      have hH : IsPGroup 2 H := by
        refine IsPGroup.of_card (n := 2) ?_
        rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_zpowers, hx,
          Subgroup.card_top]
        exact congrArg (2 * ·) (Nat.card_zmod 2)
      refine AffineCells.complete_of_noncyclic hHP H hH fun hcyc => ?_
      have card : Nat.card H = 4 := by
        rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_zpowers, hx,
          Subgroup.card_top]
        exact congrArg (2 * ·) (Nat.card_zmod 2)
      obtain ⟨g, hg⟩ := hcyc.exists_ofOrder_eq_natCard
      have sq : g ^ 2 = 1 := by
        obtain ⟨⟨a, b⟩, ha, -⟩ := g
        have a2 : a ^ 2 = 1 := by
          have ha' : a ∈ Subgroup.zpowers x := ha
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 ha'
          rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hx,
            pow_orderOf_eq_one, one_zpow]
        have b2 : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := fun z => by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, two_nsmul]
          exact CharTwo.add_self_eq_zero _
        exact Subtype.ext (Prod.ext a2 (b2 b))
      have := orderOf_dvd_of_pow_eq_one sq
      rw [hg, card] at this
      omega
    obtain ⟨w, hw⟩ := list_of_completeMapping cm
    refine ⟨R × Multiplicative (ZMod 2), inferInstance, fun k i => (w k i).1, fun s y => ?_⟩
    have e : {k // qt (fun i => (w k i).1) s = y} ≃ Σ c : Multiplicative (ZMod 2), {k // qt (w k) s = (y, c)} :=
      { toFun := fun k => ⟨(qt (w k.1) s).2, k.1, Prod.ext k.2 rfl⟩
        invFun := fun z => ⟨z.2.1, congrArg Prod.fst z.2.2⟩
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨c, k, hk⟩
          have : (qt (w k) s).2 = c := congrArg Prod.snd hk
          subst this
          rfl }
    have : Fintype (Multiplicative (ZMod 2)) := Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [hw s, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_zmod 2
  · -- odd order: a complete mapping, taken twice
    have cm : HasCompleteMapping R := by
      refine hHP R fun Q _ => ?_
      obtain ⟨n, hn⟩ := Q.isPGroup.exists_card_eq
      rcases n with _ | n
      · simpa using hn
      · exact absurd ((dvd_pow_self 2 n.succ_ne_zero).trans (hn ▸ Subgroup.card_subgroup_dvd_card _))
          h2
    obtain ⟨w, hw⟩ := list_of_completeMapping cm
    refine ⟨R × Fin 2, inferInstance, fun k => w k.1, fun s y => ?_⟩
    have e : {k : R × Fin 2 // qt (w k.1) s = y} ≃ {k // qt (w k) s = y} × Fin 2 :=
      { toFun := fun k => (⟨k.1.1, k.2⟩, k.1.2)
        invFun := fun z => ⟨(z.1.1, z.2), z.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, hw, Nat.card_eq_fintype_card (α := Fin 2),
      Fintype.card_fin]

/-- A group filling in which the corner `0` of every row with an exceptional assignment is determined by
the pair of points of the side: `apex` names it. -/
def GroupFillingApex (P : Type) (R : Type u) [Group R] (l : ℕ) : Prop :=
  ∃ (ρ : Type u) (_ : Finite ρ) (v : ρ → Fin 3 → P) (g : ρ → Fin 3 → R)
    (lab : ρ → Fin 3 → Assign l),
    (∀ r, Function.Injective (v r)) ∧ (∀ r, Admissible (lab r)) ∧
    (∀ p q : P, p ≠ q → ∀ (y : R) (a : Assign l),
      ∃! t : ρ × Fin 3, Reads (v t.1) (g t.1) t.2 p q y ∧ lab t.1 t.2 = a) ∧
    ∃ apex : Sym2 P → P, ∀ r s, (∃ j, lab r s j = 17) → v r 0 = apex (side (v r) s)

theorem GroupFillingApex.filling {P : Type} {R : Type u} [Group R] {l : ℕ}
    (h : GroupFillingApex P R l) : GroupFilling P R l := by
  obtain ⟨ρ, hρ, v, g, lab, a, b, c, -⟩ := h
  exact ⟨ρ, hρ, v, g, lab, a, b, c⟩

/-- The allocation with group labels.  Designated triangles `Δ` carry the list `w`, repeated `D / 2`
times; the other rows `W` (with their own labels) meet each ordered pair and element `17 ^ l - 1` times,
less `D` if the pair is a base. -/
theorem allocate_apex [Finite R] {Δ : Type} {W κ : Type u} [Finite Δ] [Finite W] [Finite κ] (l : ℕ)
    (hDC : D l ≤ 17 ^ l - 1) (hD : 2 ∣ D l)
    (δ : Δ → Fin 3 → P) (υ : W → Fin 3 → P) (gU : W → Fin 3 → R) (hδ : ∀ x, Function.Injective (δ x))
    (hυ : ∀ x, Function.Injective (υ x)) (w : κ → Fin 3 → R) (hw : IsList w 2)
    (spoke : ∀ d : Sym2 P, ¬ d.IsDiag → ∃! t : Δ × Fin 3, t.2 ≠ 2 ∧ side (δ t.1) t.2 = d)
    (base : ∀ x y, side (δ x) 2 = side (δ y) 2 → x = y)
    (count : ∀ p q : P, p ≠ q → ∀ y : R, ∀ [Decidable (∃ x, side (δ x) 2 = s(p, q))],
      Nat.card {t : W × Fin 3 // Reads (υ t.1) (gU t.1) t.2 p q y} +
        (if ∃ x, side (δ x) 2 = s(p, q) then D l else 0) = 17 ^ l - 1) :
    GroupFillingApex P R l := by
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
  obtain ⟨b⟩ : Nonempty ({a : Assign l // E a} ↪ {a : Assign l // ¬ E a}) := by
    have := Fintype.ofFinite {a : Assign l // E a}
    have := Fintype.ofFinite {a : Assign l // ¬ E a}
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, cE, cnE]
    exact hDC
  -- the rows of one designated triangle: the list repeated `D / 2` times
  let K := κ × Fin (D l / 2)
  have cK : ∀ (s : Fin 3) (y : R), Nat.card {k : K // qt (w k.1) s = y} = D l := by
    intro s y
    have e : {k : K // qt (w k.1) s = y} ≃ {k // qt (w k) s = y} × Fin (D l / 2) :=
      { toFun := fun k => (⟨k.1.1, k.2⟩, k.1.2)
        invFun := fun z => ⟨(z.1.1, z.2), z.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, hw, Nat.card_eq_fintype_card (α := Fin _),
      Fintype.card_fin, Nat.mul_div_cancel' hD]
  -- the exceptional tuple of each row, the same on both spokes
  obtain ⟨col, col0, col1⟩ : ∃ col : K → {a : Assign l // E a},
      Function.Bijective (fun k => (qt (w k.1) 0, col k)) ∧
      Function.Bijective (fun k => (qt (w k.1) 1, col k)) := by
    have := Fintype.ofFinite {a : Assign l // E a}
    have ce : Fintype.card {a : Assign l // E a} = D l := by
      rw [← Nat.card_eq_fintype_card, cE]
    obtain ⟨c, c0, c1⟩ := Biset.exists_edge_colouring (D l) K (fun k => qt (w k.1) 0)
      (fun k => qt (w k.1) 1) (cK 0) (cK 1)
    let e := (Fintype.equivFinOfCardEq ce).symm
    exact ⟨fun k => e (c k), ((Equiv.refl R).prodCongr e).bijective.comp c0,
      ((Equiv.refl R).prodCongr e).bijective.comp c1⟩
  -- the base tuples: distinct per element
  have bk : ∀ y : R, Nonempty ({k : K // qt (w k.1) 2 = y} ≃ {a : Assign l // E a}) := by
    intro y
    have := Fintype.ofFinite {k : K // qt (w k.1) 2 = y}
    have := Fintype.ofFinite {a : Assign l // E a}
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, cK, cE]
  let ε : ∀ y : R, {k : K // qt (w k.1) 2 = y} ≃ {a : Assign l // E a} := fun y =>
    Classical.choice (bk y)
  let bs : K → {a : Assign l // E a} := fun k => ε (qt (w k.1) 2) ⟨k, rfl⟩
  have bsε : ∀ (y : R) (k : K) (h : qt (w k.1) 2 = y), bs k = ε y ⟨k, h⟩ := by
    intro y k h
    subst h
    rfl
  have col2 : Function.Bijective (fun k => (qt (w k.1) 2, bs k)) := by
    constructor
    · intro k k' h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [bsε _ k' h1.symm] at h2
      exact congrArg Subtype.val ((ε _).injective h2)
    · rintro ⟨y, e⟩
      obtain ⟨⟨k, hk⟩, he⟩ := (ε y).surjective e
      exact ⟨k, Prod.ext hk ((bsε y k hk).trans he)⟩
  -- the assignment on each side of a designated row
  let dl : Δ × K → Fin 3 → Assign l := fun x => ![(col x.2).1, (col x.2).1, (b (bs x.2)).1]
  have two : ∀ s : Fin 3, s ≠ 2 → ∀ x, dl x s = (col x.2).1 := by
    intro s hs x
    fin_cases s
    · rfl
    · rfl
    · exact absurd rfl hs
  have colS : ∀ s : Fin 3, s ≠ 2 → Function.Bijective (fun k => (qt (w k.1) s, col k)) := by
    intro s hs
    fin_cases s
    · exact col0
    · exact col1
    · exact absurd rfl hs
  -- what remains for the other rows
  let Rem : Sym2 P → {a : Assign l // ¬ E a} → Prop := fun d a =>
    ∀ x e, side (δ x) 2 = d → b e ≠ a
  have diag : ∀ (v : Fin 3 → P), Function.Injective v → ∀ s, ¬ (side v s).IsDiag := by
    intro v hv s h
    have := hv (Sym2.mk_isDiag_iff.1 h)
    revert this
    fin_cases s <;> decide
  have rem : ∀ p q : P, p ≠ q → ∀ y : R,
      Nonempty ({t : W × Fin 3 // Reads (υ t.1) (gU t.1) t.2 p q y} ≃ {a // Rem s(p, q) a}) := by
    intro p q hpq y
    have := Fintype.ofFinite {t : W × Fin 3 // Reads (υ t.1) (gU t.1) t.2 p q y}
    have := Fintype.ofFinite {a // Rem s(p, q) a}
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have c := count p q hpq y
    have split := Nat.card_congr (Equiv.sumCompl (Rem s(p, q)))
    rw [Nat.card_sum, cnE] at split
    have used : Nat.card {a // ¬ Rem s(p, q) a} =
        if ∃ x, side (δ x) 2 = s(p, q) then D l else 0 := by
      split_ifs with hx
      · obtain ⟨x, hx⟩ := hx
        have e : ∀ a, ¬ Rem s(p, q) a ↔ a ∈ Set.range b := by
          intro a
          constructor
          · intro h
            by_contra hc
            exact h fun _ e _ he => hc ⟨e, he⟩
          · rintro ⟨e, rfl⟩ h
            exact h x e hx rfl
        rw [Nat.card_congr (Equiv.subtypeEquivRight e),
          ← Nat.card_congr (Equiv.ofInjective b b.injective), cE]
      · have : IsEmpty {a // ¬ Rem s(p, q) a} :=
          ⟨fun a => a.2 fun x _ h => (hx ⟨x, h⟩).elim⟩
        exact Nat.card_of_isEmpty
    omega
  -- an order on the two ends of each pair, to name the element of a side
  let lo : Sym2 P → P := fun d => d.out.1
  let hi : Sym2 P → P := fun d => d.out.2
  have ends : ∀ d : Sym2 P, s(lo d, hi d) = d := fun d => d.out_eq
  have ne : ∀ d : Sym2 P, ¬ d.IsDiag → lo d ≠ hi d := fun d hd' h =>
    hd' (by rw [← ends d]; exact Sym2.mk_isDiag_iff.2 h)
  let el : W × Fin 3 → R := fun t =>
    if υ t.1 (tl t.2) = lo (side (υ t.1) t.2) then qt (gU t.1) t.2 else (qt (gU t.1) t.2)⁻¹
  have reads_el : ∀ t : W × Fin 3, ∀ y, side (υ t.1) t.2 = side (υ t.1) t.2 → el t = y →
      Reads (υ t.1) (gU t.1) t.2 (lo (side (υ t.1) t.2)) (hi (side (υ t.1) t.2)) y := by
    intro t y _ h
    have e : side (υ t.1) t.2 = s(lo (side (υ t.1) t.2), hi (side (υ t.1) t.2)) := (ends _).symm
    have hne := ne _ (diag _ (hυ t.1) t.2)
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, h2, ?_⟩
      rw [← h]
      exact (ite_eq_left h1).symm
    · refine Or.inr ⟨h1, h2, ?_⟩
      rw [← h]
      exact (ite_eq_right fun a => hne (a.symm.trans h1)).symm
  have el_reads : ∀ (t : W × Fin 3) (p q : P) (y : R), p ≠ q → lo s(p, q) = p → hi s(p, q) = q →
      Reads (υ t.1) (gU t.1) t.2 p q y → el t = y := by
    intro t p q y hpq hl hh h
    have e := reads_side h
    simp only [el, e, hl]
    rcases h with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
    · rw [ite_eq_left h1, h3]
    · rw [ite_eq_right fun a => hpq (a.symm.trans h1), h3]
  let G : ∀ (d : Sym2 P), ¬ d.IsDiag → ∀ y : R,
      {t : W × Fin 3 // Reads (υ t.1) (gU t.1) t.2 (lo d) (hi d) y} ≃ {a // Rem d a} :=
    fun d h y => (Classical.choice (rem (lo d) (hi d) (ne d h) y)).trans
      (Equiv.subtypeEquivRight fun a => by rw [ends])
  have own : ∀ t : W × Fin 3,
      Reads (υ t.1) (gU t.1) t.2 (lo (side (υ t.1) t.2)) (hi (side (υ t.1) t.2)) (el t) :=
    fun t => reads_el t _ rfl rfl
  let ul : W → Fin 3 → Assign l := fun x s =>
    (G _ (diag _ (hυ x) s) (el (x, s)) ⟨(x, s), own (x, s)⟩).1.1
  have ulE : ∀ x s, ¬ E (ul x s) := fun x s =>
    (G _ (diag _ (hυ x) s) (el (x, s)) ⟨(x, s), own (x, s)⟩).1.2
  have ulg : ∀ (x : W) (s : Fin 3) (d : Sym2 P) (hd' : ¬ d.IsDiag) (y : R)
      (h : Reads (υ x) (gU x) s (lo d) (hi d) y), ul x s = (G d hd' y ⟨(x, s), h⟩).1.1 := by
    intro x s d hd' y h
    have e : side (υ x) s = d := (reads_side h).trans (ends d)
    subst e
    have : el (x, s) = y := el_reads (x, s) _ _ y (ne _ hd') (by rw [ends]) (by rw [ends]) h
    subst this
    rfl
  -- the filling
  let v : (Δ × K) ⊕ W → Fin 3 → P := Sum.elim (fun x => δ x.1) υ
  let g : (Δ × K) ⊕ W → Fin 3 → R := Sum.elim (fun x => w x.2.1) gU
  let lab : (Δ × K) ⊕ W → Fin 3 → Assign l := Sum.elim dl ul
  refine ⟨_, inferInstance, v, g, lab, ?_, ?_, fun p q hpq y a => ?_, ?_⟩
  · rintro (x | x)
    · exact hδ _
    · exact hυ _
  · rintro (x | x) j
    · by_cases h : (col x.2).1 j = 17
      · exact Or.inr ⟨h, h, ordE _ (b (bs x.2)).2 j⟩
      · refine Or.inl fun s => ?_
        fin_cases s
        exacts [h, h, ordE _ (b (bs x.2)).2 j]
    · exact Or.inl fun s => ordE _ (ulE x s) j
  -- first for the chosen order of the two ends
  have main : ∀ d : Sym2 P, ¬ d.IsDiag → ∀ (y : R) (a : Assign l),
      ∃! t : ((Δ × K) ⊕ W) × Fin 3,
        Reads (v t.1) (g t.1) t.2 (lo d) (hi d) y ∧ lab t.1 t.2 = a := by
    intro d hd' y a
    have hne := ne d hd'
    have sd : ∀ (x : Δ) (s : Fin 3), side (δ x) s = d → ∃ z : R, ∀ g' : Fin 3 → R,
        Reads (δ x) g' s (lo d) (hi d) y ↔ qt g' s = z := fun x s h =>
      reads_iff hne (h.trans (ends d).symm) y
    refine existsUnique_of_exists_of_unique ?_ ?_
    · by_cases ha : E a
      · obtain ⟨⟨x, s⟩, ⟨hs, h⟩, -⟩ := spoke d hd'
        obtain ⟨z, hz⟩ := sd x s h
        obtain ⟨k, hk⟩ := (colS s hs).2 (z, ⟨a, ha⟩)
        obtain ⟨k1, k2⟩ := Prod.mk.inj hk
        exact ⟨(.inl (x, k), s), (hz _).2 k1, (two s hs _).trans (congrArg Subtype.val k2)⟩
      · by_cases hr : Rem d ⟨a, ha⟩
        · obtain ⟨⟨⟨x, s⟩, h⟩, e⟩ := (G d hd' y).surjective ⟨⟨a, ha⟩, hr⟩
          exact ⟨(.inr x, s), h, (ulg x s d hd' y h).trans (by rw [e])⟩
        · simp only [Rem, not_forall, not_not] at hr
          obtain ⟨x, e, h, he⟩ := hr
          obtain ⟨z, hz⟩ := sd x 2 h
          obtain ⟨k, hk⟩ := col2.2 (z, e)
          obtain ⟨k1, k2⟩ := Prod.mk.inj hk
          refine ⟨(.inl (x, k), 2), (hz _).2 k1, ?_⟩
          change (b (bs k)).1 = a
          rw [k2]
          exact congrArg Subtype.val he
    · have key : ∀ t : ((Δ × K) ⊕ W) × Fin 3,
          Reads (v t.1) (g t.1) t.2 (lo d) (hi d) y → lab t.1 t.2 = a →
          (∃ x k s, s ≠ 2 ∧ side (δ x) s = d ∧ Reads (δ x) (w k.1) s (lo d) (hi d) y ∧
            (col k).1 = a ∧ E a ∧ t = (.inl (x, k), s)) ∨
          (∃ x k, side (δ x) 2 = d ∧ Reads (δ x) (w k.1) 2 (lo d) (hi d) y ∧
            (b (bs k)).1 = a ∧ ¬ E a ∧ t = (.inl (x, k), 2)) ∨
          (∃ (x : W) (s : Fin 3) (h : Reads (υ x) (gU x) s (lo d) (hi d) y) (ha : ¬ E a),
            (G d hd' y ⟨(x, s), h⟩).1 = ⟨a, ha⟩ ∧ t = (.inr x, s)) := by
        rintro ⟨x | x, s⟩ h e
        · have hx : side (δ x.1) s = d := (reads_side h).trans (ends d)
          by_cases hs : s = 2
          · subst hs
            refine Or.inr (Or.inl ⟨x.1, x.2, hx, h, e, ?_, rfl⟩)
            rw [← show (b (bs x.2)).1 = a from e]
            exact (b (bs x.2)).2
          · have ea : (col x.2).1 = a := (two s hs x).symm.trans e
            exact Or.inl ⟨x.1, x.2, s, hs, hx, h, ea, ea ▸ (col x.2).2, rfl⟩
        · have ha : ¬ E a := e ▸ ulE x s
          exact Or.inr (Or.inr ⟨x, s, h, ha, Subtype.ext ((ulg x s d hd' y h).symm.trans e), rfl⟩)
      rintro t t' ⟨h, e⟩ ⟨h', e'⟩
      rcases key t h e with ⟨x, k, s, hs, hx, hr, hc, ha, rfl⟩ | ⟨x, k, hx, hr, hc, ha, rfl⟩ |
          ⟨x, s, hx, ha, hg, rfl⟩ <;>
        rcases key t' h' e' with ⟨x', k', s', hs', hx', hr', hc', ha', rfl⟩ |
          ⟨x', k', hx', hr', hc', ha', rfl⟩ | ⟨x', s', hx', ha', hg', rfl⟩
      · have := (spoke d hd').unique (y₁ := (x, s)) (y₂ := (x', s')) ⟨hs, hx⟩ ⟨hs', hx'⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
        obtain ⟨z, hz⟩ := sd x s hx
        have : k = k' := (colS s hs).1 (Prod.ext (((hz _).1 hr).trans ((hz _).1 hr').symm)
          (Subtype.ext (hc.trans hc'.symm)))
        rw [this]
      · exact absurd ha ha'
      · exact absurd ha ha'
      · exact absurd ha' ha
      · obtain rfl := base x x' (hx.trans hx'.symm)
        obtain ⟨z, hz⟩ := sd x 2 hx
        have : k = k' := col2.1 (Prod.ext (((hz _).1 hr).trans ((hz _).1 hr').symm)
          (b.injective (Subtype.ext (hc.trans hc'.symm))))
        rw [this]
      · have r := (G d hd' y ⟨(x', s'), hx'⟩).2
        rw [hg'] at r
        exact absurd (Subtype.ext hc) (r x (bs k) hx)
      · exact absurd ha' ha
      · have r := (G d hd' y ⟨(x, s), hx⟩).2
        rw [hg] at r
        exact absurd (Subtype.ext hc') (r x' (bs k') hx')
      · have := (G d hd' y).injective (a₁ := ⟨(x, s), hx⟩) (a₂ := ⟨(x', s'), hx'⟩)
          (Subtype.ext (hg.trans hg'.symm))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val this)
        rfl
  -- then for both orders
  have flip : ∀ (v' : Fin 3 → P) (g' : Fin 3 → R) (s : Fin 3) (p q : P) (z : R),
      Reads v' g' s p q z ↔ Reads v' g' s q p z⁻¹ := by
    intro v' g' s p q z
    have e1 : (qt g' s)⁻¹ = z⁻¹ ↔ qt g' s = z := inv_inj
    have e2 : qt g' s = z⁻¹ ↔ (qt g' s)⁻¹ = z := inv_eq_iff_eq_inv.symm
    unfold Reads
    rw [e1, e2]
    exact or_comm
  have hd' : ¬ (s(p, q) : Sym2 P).IsDiag := fun h => hpq (Sym2.mk_isDiag_iff.1 h)
  rcases Sym2.eq_iff.1 (ends s(p, q)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := main _ hd' y a
    rwa [h1, h2] at this
  · have := main _ hd' y⁻¹ a
    rw [h1, h2] at this
    simpa only [← flip _ _ _ p q y] using this
  -- the exceptional assignments sit on spokes of designated triangles, whose apex the pair determines
  · refine ⟨fun d => if h : ∃ t : Δ × Fin 3, t.2 ≠ 2 ∧ side (δ t.1) t.2 = d then δ h.choose.1 0
      else d.out.1, ?_⟩
    rintro (x | x) s ⟨j, hj⟩
    · have hs : s ≠ 2 := by
        rintro rfl
        exact ordE _ (b (bs x.2)).2 j hj
      have ex : ∃ t : Δ × Fin 3, t.2 ≠ 2 ∧ side (δ t.1) t.2 = side (δ x.1) s := ⟨(x.1, s), hs, rfl⟩
      change δ x.1 0 = dite (∃ t : Δ × Fin 3, t.2 ≠ 2 ∧ side (δ t.1) t.2 = side (δ x.1) s)
        (fun h => δ h.choose.1 0) (fun _ => (side (δ x.1) s).out.1)
      rw [dite_eq_left ex]
      have := (spoke _ (diag _ (hδ x.1) s)).unique ex.choose_spec (y₂ := (x.1, s)) ⟨hs, rfl⟩
      rw [this]
    · exact absurd hj (ordE _ (ulE x s) j)

/-- The allocation of `allocate_apex`, without the apex. -/
theorem allocate_group [Finite R] {Δ : Type} {W κ : Type u} [Finite Δ] [Finite W] [Finite κ] (l : ℕ)
    (hDC : D l ≤ 17 ^ l - 1) (hD : 2 ∣ D l)
    (δ : Δ → Fin 3 → P) (υ : W → Fin 3 → P) (gU : W → Fin 3 → R) (hδ : ∀ x, Function.Injective (δ x))
    (hυ : ∀ x, Function.Injective (υ x)) (w : κ → Fin 3 → R) (hw : IsList w 2)
    (spoke : ∀ d : Sym2 P, ¬ d.IsDiag → ∃! t : Δ × Fin 3, t.2 ≠ 2 ∧ side (δ t.1) t.2 = d)
    (base : ∀ x y, side (δ x) 2 = side (δ y) 2 → x = y)
    (count : ∀ p q : P, p ≠ q → ∀ y : R, ∀ [Decidable (∃ x, side (δ x) 2 = s(p, q))],
      Nat.card {t : W × Fin 3 // Reads (υ t.1) (gU t.1) t.2 p q y} +
        (if ∃ x, side (δ x) 2 = s(p, q) then D l else 0) = 17 ^ l - 1) :
    GroupFilling P R l :=
  (allocate_apex l hDC hD δ υ gU hδ hυ w hw spoke base count).filling

/-- **Five points, with group labels.** -/
theorem group_filling_five_apex [Finite R] (hHP : Division.HallPaige.{u}) (l : ℕ)
    (hl : l ∈ Finset.Icc 1 5) : GroupFillingApex (ZMod 5) R l := by
  obtain ⟨κ, hκ, w, hw⟩ := exists_list (R := R) hHP
  let υ : ULift.{u} ((ZMod 5 × Fin (m1 l)) ⊕ (ZMod 5 × Fin (m2 l))) × κ → Fin 3 → ZMod 5 :=
    fun x => Sum.elim (fun y => tri5a y.1) (fun y => tri5b y.1) x.1.down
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
      2 * (m1 l * 2 + m2 l * 1) + D l = 17 ^ l - 1 ∧
        2 * (m1 l * 1 + m2 l * 2) + 0 = 17 ^ l - 1 := by decide
  have even : ∀ l ∈ Finset.Icc 1 5, 2 ∣ D l := by decide
  refine allocate_apex l (small l hl) (even l hl) tri5a υ (fun x => w x.2) (fun a => (inj a).1)
    ?_ w hw (fun d => ?_) base fun p q hpq y _ => ?_
  · rintro ⟨⟨x | x⟩, k⟩
    · exact (inj x.1).1
    · exact (inj x.1).2
  · induction d using Sym2.ind with
    | h p q => exact fun h => spoke p q fun e => h (Sym2.mk_isDiag_iff.2 e)
  · have e : Nat.card {t : (ULift.{u} ((ZMod 5 × Fin (m1 l)) ⊕ (ZMod 5 × Fin (m2 l))) × κ) × Fin 3 //
        Reads (υ t.1) (w t.1.2) t.2 p q y} =
        2 * Nat.card {t : ULift.{u} ((ZMod 5 × Fin (m1 l)) ⊕ (ZMod 5 × Fin (m2 l))) × Fin 3 //
          side (Sum.elim (fun y => tri5a y.1) (fun y => tri5b y.1) t.1.down) t.2 = s(p, q)} :=
      card_list (fun x : ULift.{u} ((ZMod 5 × Fin (m1 l)) ⊕ (ZMod 5 × Fin (m2 l))) =>
        Sum.elim (fun y => tri5a y.1) (fun y => tri5b y.1) x.down) w hw p q hpq y
    have e' : Nat.card {t : ULift.{u} ((ZMod 5 × Fin (m1 l)) ⊕ (ZMod 5 × Fin (m2 l))) × Fin 3 //
        side (Sum.elim (fun y => tri5a y.1) (fun y => tri5b y.1) t.1.down) t.2 = s(p, q)} =
        Nat.card {t : ((ZMod 5 × Fin (m1 l)) ⊕ (ZMod 5 × Fin (m2 l))) × Fin 3 //
          side (Sum.elim (fun y => tri5a y.1) (fun y => tri5b y.1) t.1) t.2 = s(p, q)} :=
      Nat.card_congr ((Equiv.ulift.prodCongr (Equiv.refl _)).subtypeEquiv fun _ => Iff.rfl)
    rw [e, e', card_sum_sides, card_copies, card_copies]
    rcases counts p q hpq with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [a, b, ite_eq_left c]
      exact (arith l hl).1
    · rw [a, b, ite_eq_right c]
      exact (arith l hl).2

/-- The same filling, without the apex. -/
theorem group_filling_five [Finite R] (hHP : Division.HallPaige.{u}) (l : ℕ)
    (hl : l ∈ Finset.Icc 1 5) : GroupFilling (ZMod 5) R l :=
  (group_filling_five_apex hHP l hl).filling

/-- A design over `R` on eight points of multiplicity six, in the form used here. -/
def HasSix (R : Type u) [Group R] : Prop :=
  ∃ (ρ : Type u) (_ : Finite ρ) (v : ρ → Fin 3 → P8) (g : ρ → Fin 3 → R),
    (∀ r, Function.Injective (v r)) ∧ ∀ p q : P8, p ≠ q → ∀ y : R,
      Nat.card {t : ρ × Fin 3 // Reads (v t.1) (g t.1) t.2 p q y} = 6

/-- With a complete mapping: all triples of the eight points, each with the list. -/
theorem exists_six [Finite R] (h : HasCompleteMapping R) : HasSix R := by
  obtain ⟨w, hw⟩ := list_of_completeMapping h
  refine ⟨ULift.{u} (Fin sixfold.length) × R, inferInstance, fun x => extra8 x.1.down,
    fun x => w x.2, fun x => extra8_injective _, fun p q hpq y => ?_⟩
  rw [card_list (fun x : ULift.{u} (Fin sixfold.length) => extra8 x.down) w hw p q hpq y,
    one_mul]
  have e : Nat.card {t : ULift.{u} (Fin sixfold.length) × Fin 3 // side (extra8 t.1.down) t.2 = s(p, q)} =
      Nat.card {t : Fin sixfold.length × Fin 3 // side (extra8 t.1) t.2 = s(p, q)} :=
    Nat.card_congr ((Equiv.ulift.prodCongr (Equiv.refl _)).subtypeEquiv fun _ => Iff.rfl)
  rw [e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact extra8_six p q hpq

/-- **Eight points, with group labels.** -/
theorem group_filling_eight_apex [Finite R] (hHP : Division.HallPaige.{u}) (l : ℕ)
    (hl : l ∈ Finset.Icc 1 5) (hsix : l = 1 → HasSix R) : GroupFillingApex P8 R l := by
  obtain ⟨κ, hκ, w, hw⟩ := exists_list (R := R) hHP
  -- the design used at `l = 1`
  obtain ⟨X, hX, vX, gX, injX, cX⟩ : ∃ (X : Type u) (_ : Finite X) (v : X → Fin 3 → P8)
      (g : X → Fin 3 → R), (∀ r, Function.Injective (v r)) ∧ ∀ p q : P8, p ≠ q → ∀ y : R,
        Nat.card {t : X × Fin 3 // Reads (v t.1) (g t.1) t.2 p q y} =
          (if l = 1 then 1 else 0) * 6 := by
    by_cases h1 : l = 1
    · obtain ⟨X, hX, v, g, a, b⟩ := hsix h1
      exact ⟨X, hX, v, g, a, fun p q hpq y => by rw [b p q hpq y, ite_eq_left h1, one_mul]⟩
    · refine ⟨PEmpty, inferInstance, fun x => x.elim, fun x => x.elim, fun x => x.elim,
        fun p q _ y => ?_⟩
      rw [ite_eq_right h1, zero_mul]
      have : IsEmpty {t : PEmpty.{u + 1} × Fin 3 //
          Reads (PEmpty.elim t.1 : Fin 3 → P8) (PEmpty.elim t.1 : Fin 3 → R) t.2 p q y} :=
        ⟨fun t => t.1.1.elim⟩
      exact Nat.card_of_isEmpty
  let mult : Fin 4 → ℕ := ![h l, 2 * z l, z l, h l - z l]
  let A := (ZMod 7 × Fin (mult 0)) ⊕ (ZMod 7 × Fin (mult 1))
  let B := (ZMod 7 × Fin (mult 2)) ⊕ (ZMod 7 × Fin (mult 3))
  let τ : A ⊕ B → Fin 3 → P8 :=
    Sum.elim (Sum.elim (fun x => tri8 0 x.1) (fun x => tri8 1 x.1))
      (Sum.elim (fun x => tri8 2 x.1) (fun x => tri8 3 x.1))
  let U := ULift.{u} (A ⊕ B)
  let υ : (U × κ) ⊕ X → Fin 3 → P8 := Sum.elim (fun x => τ x.1.down) vX
  let gU : (U × κ) ⊕ X → Fin 3 → R := Sum.elim (fun x => w x.2) gX
  have injτ : ∀ x, Function.Injective (τ x) := by
    rintro ((x | x) | (x | x))
    exacts [tri8_injective 0 x.1, tri8_injective 1 x.1, tri8_injective 2 x.1, tri8_injective 3 x.1]
  have arith : ∀ l ∈ Finset.Icc 1 5,
      let total := fun a b c d : ℕ => 2 * (h l * a + 2 * z l * b + (z l * c +
        (h l - z l) * d)) + (if l = 1 then 1 else 0) * 6
      total 2 0 0 0 + D l = 17 ^ l - 1 ∧ total 1 0 1 1 + D l = 17 ^ l - 1 ∧
        total 0 2 0 1 + 0 = 17 ^ l - 1 ∧ total 0 1 2 1 + 0 = 17 ^ l - 1 := by decide
  have even : ∀ l ∈ Finset.Icc 1 5, 2 ∣ D l := by decide
  refine allocate_apex l (small l hl) (even l hl) des8 υ gU des8_injective ?_ w hw
    (fun d => ?_) des8_base fun p q hpq y _ => ?_
  · rintro (x | x)
    · exact injτ _
    · exact injX _
  · induction d using Sym2.ind with
    | h p q => exact fun h => des8_spoke p q fun e => h (Sym2.mk_isDiag_iff.2 e)
  · have e1 : Nat.card {t : ((U × κ) ⊕ X) × Fin 3 // Reads (υ t.1) (gU t.1) t.2 p q y} =
        Nat.card {t : (U × κ) × Fin 3 // Reads (τ t.1.1.down) (w t.1.2) t.2 p q y} +
          Nat.card {t : X × Fin 3 // Reads (vX t.1) (gX t.1) t.2 p q y} :=
      card_sum_reads (fun x : U × κ => τ x.1.down) vX (fun x => w x.2) gX p q y
    have e2 : Nat.card {t : (U × κ) × Fin 3 // Reads (τ t.1.1.down) (w t.1.2) t.2 p q y} =
        2 * Nat.card {t : U × Fin 3 // side (τ t.1.down) t.2 = s(p, q)} :=
      card_list (fun x : U => τ x.down) w hw p q hpq y
    have e3 : Nat.card {t : U × Fin 3 // side (τ t.1.down) t.2 = s(p, q)} =
        Nat.card {t : (A ⊕ B) × Fin 3 // side (τ t.1) t.2 = s(p, q)} :=
      Nat.card_congr ((Equiv.ulift.prodCongr (Equiv.refl _)).subtypeEquiv fun _ => Iff.rfl)
    rw [e1, e2, e3, cX p q hpq y, card_sum_sides, card_sum_sides, card_sum_sides, card_copies,
      card_copies, card_copies, card_copies]
    obtain ⟨a1, a2, a3, a4⟩ := arith l hl
    have cn := tri8_counts p q hpq
    dsimp only at cn
    rcases cn with ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ |
      ⟨a, b, c, d, e⟩ <;> rw [a, b, c, d]
    · rw [ite_eq_left e]; exact a1
    · rw [ite_eq_left e]; exact a2
    · rw [ite_eq_right e]; exact a3
    · rw [ite_eq_right e]; exact a4

/-- The same filling, without the apex. -/
theorem group_filling_eight [Finite R] (hHP : Division.HallPaige.{u}) (l : ℕ)
    (hl : l ∈ Finset.Icc 1 5) (hsix : l = 1 → HasSix R) : GroupFilling P8 R l :=
  (group_filling_eight_apex hHP l hl hsix).filling

/-- A group filling is a design over `R` of multiplicity `18 ^ l` with blocks of size three, so
`all:arrows` (`Patterns.rows_of_patterns`) applies to it. -/
theorem isDesign_of_filling {P : Type} {R : Type u} [Group R] [Finite R] (l : ℕ)
    (h : GroupFilling P R l) :
    ∃ (ρ : Type u) (_ : Finite ρ) (S : ρ → Finset P) (g : ρ → P → R),
      (∀ r, (S r).card = 3) ∧ IsDesign S g (18 ^ l) := by
  classical
  obtain ⟨ρ, hρ, v, gc, lab, hv, -, H⟩ := h
  let g : ρ → P → R := fun r p => if h : ∃ i, v r i = p then gc r h.choose else 1
  have gv : ∀ r i, g r (v r i) = gc r i := by
    intro r i
    have h : ∃ j, v r j = v r i := ⟨i, rfl⟩
    simp only [g, dite_eq_left h]
    rw [hv r h.choose_spec]
  let S : ρ → Finset P := fun r => Finset.univ.image (v r)
  have memS : ∀ r p, p ∈ S r ↔ ∃ i, v r i = p := by simp [S]
  refine ⟨ρ, hρ, S, g, fun r => ?_, fun p q hpq y => ?_⟩
  · simp only [S]
    rw [Finset.card_image_of_injective _ (hv r), Finset.card_univ, Fintype.card_fin]
  have pick : ∀ a : Assign l, ∃ t : ρ × Fin 3, Reads (v t.1) (gc t.1) t.2 p q y ∧ lab t.1 t.2 = a :=
    fun a => (H p q hpq y a).exists
  choose f f1 f2 using pick
  have mem : ∀ a, p ∈ S (f a).1 ∧ q ∈ S (f a).1 ∧ g (f a).1 p * (g (f a).1 q)⁻¹ = y := by
    intro a
    rcases f1 a with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨(memS _ _).2 ⟨_, h1⟩, (memS _ _).2 ⟨_, h2⟩, ?_⟩
      rw [← h1, ← h2, gv, gv]
      exact h3
    · refine ⟨(memS _ _).2 ⟨_, h2⟩, (memS _ _).2 ⟨_, h1⟩, ?_⟩
      rw [← h1, ← h2, gv, gv, ← h3, qt, mul_inv_rev, inv_inv]
  have bij : Function.Bijective fun a : Assign l =>
      (⟨(f a).1, mem a⟩ : {r : ρ // p ∈ S r ∧ q ∈ S r ∧ g r p * (g r q)⁻¹ = y}) := by
    constructor
    · intro a a' h
      have h1 : (f a).1 = (f a').1 := congrArg Subtype.val h
      have sides : ∀ (r : ρ) (s s' : Fin 3), side (v r) s = side (v r) s' → s = s' := by
        intro r s s' h
        have key : ∀ s s' : Fin 3, ((tl s = tl s' ∧ hd s = hd s') ∨
            (tl s = hd s' ∧ hd s = tl s')) → s = s' := by decide
        rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
        · exact key _ _ (Or.inl ⟨hv r a, hv r b⟩)
        · exact key _ _ (Or.inr ⟨hv r a, hv r b⟩)
      have h2 : (f a).2 = (f a').2 := by
        refine sides (f a).1 _ _ ((reads_side (f1 a)).trans ?_)
        rw [h1]
        exact (reads_side (f1 a')).symm
      rw [← f2 a, ← f2 a', h1, h2]
    · rintro ⟨r, hp, hq, he⟩
      obtain ⟨i, rfl⟩ := (memS _ _).1 hp
      obtain ⟨j, rfl⟩ := (memS _ _).1 hq
      rw [gv, gv] at he
      have ij : i ≠ j := fun h => hpq (h ▸ rfl)
      obtain ⟨s, hs⟩ : ∃ s, (tl s = i ∧ hd s = j) ∨ (tl s = j ∧ hd s = i) := by
        have key : ∀ i j : Fin 3, i ≠ j → ∃ s, (tl s = i ∧ hd s = j) ∨ (tl s = j ∧ hd s = i) := by
          decide
        exact key i j ij
      have rd : Reads (v r) (gc r) s (v r i) (v r j) y := by
        rcases hs with ⟨a, b⟩ | ⟨a, b⟩
        · refine Or.inl ⟨by rw [a], by rw [b], ?_⟩
          rw [qt, a, b]
          exact he
        · refine Or.inr ⟨by rw [a], by rw [b], ?_⟩
          rw [qt, a, b, mul_inv_rev, inv_inv]
          exact he
      refine ⟨lab r s, Subtype.ext ?_⟩
      have := (H _ _ hpq y (lab r s)).unique ⟨f1 (lab r s), f2 (lab r s)⟩ (y₂ := (r, s)) ⟨rd, rfl⟩
      exact congrArg Prod.fst this
  rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 18),
    Nat.card_eq_fintype_card (α := Fin l), Fintype.card_fin, Fintype.card_fin]

/-- **Translating the objects** (`all:arrows` with assignments). A filling by the group
`End o × C_M` of a connected groupoid gives rows of composable arrows, with assignments on the sides, in
which every arrow with every assignment occurs exactly once on each ordered pair of points. -/
theorem arrows_of_filling {Ob : Type u} [CategoryTheory.Groupoid.{u} Ob] [Finite Ob] (o : Ob)
    [NeZero (Nat.card Ob)] [Finite (CategoryTheory.End o)] (hconn : ∀ A : Ob, Nonempty (o ⟶ A))
    {P : Type} (l : ℕ)
    (h : GroupFilling P (CategoryTheory.End o × Multiplicative (ZMod (Nat.card Ob))) l) :
    ∃ (ρ : Type u) (_ : Finite ρ) (v : ρ → Fin 3 → P) (obj : ρ → Fin 3 → Ob)
      (f : ∀ (r : ρ) (i j : Fin 3), obj r j ⟶ obj r i) (lab : ρ → Fin 3 → Assign l),
      (∀ r, Function.Injective (v r)) ∧ (∀ r, Admissible (lab r)) ∧
      (∀ r i, f r i i = CategoryTheory.CategoryStruct.id _) ∧
      (∀ r i j k, CategoryTheory.CategoryStruct.comp (f r j k) (f r i j) = f r i k) ∧
      ∀ p q : P, p ≠ q → ∀ (A B : Ob) (a : B ⟶ A) (α : Assign l),
        ∃! t : ρ × Fin 3, (∃ i j : Fin 3, ((i = tl t.2 ∧ j = hd t.2) ∨ (i = hd t.2 ∧ j = tl t.2)) ∧
          v t.1 i = p ∧ v t.1 j = q ∧
          (⟨obj t.1 j, obj t.1 i, f t.1 i j⟩ : Σ X Y : Ob, (X ⟶ Y)) = ⟨B, A, a⟩) ∧
          lab t.1 t.2 = α := by
  classical
  obtain ⟨ρ, hρ, v, g, lab, hv, hadm, H⟩ := h
  have : Fintype Ob := Fintype.ofFinite Ob
  let e : ZMod (Nat.card Ob) ≃ Ob := Fintype.equivOfCardEq (by
    rw [ZMod.card, Nat.card_eq_fintype_card])
  choose pth _ using fun A => (hconn A).elim fun f => (⟨f, trivial⟩ : ∃ _ : o ⟶ A, True)
  let obj : ρ × ZMod (Nat.card Ob) → Fin 3 → Ob := fun r i => e ((g r.1 i).2.toAdd + r.2)
  let q' : ρ → Fin 3 → Fin 3 → (o ⟶ o) := fun r i j =>
    CategoryTheory.End.asHom ((g r i).1 * ((g r j).1)⁻¹)
  let f : ∀ (r : ρ × ZMod (Nat.card Ob)) (i j : Fin 3), obj r j ⟶ obj r i := fun r i j =>
    CategoryTheory.CategoryStruct.comp (CategoryTheory.Groupoid.inv (pth (obj r j)))
      (CategoryTheory.CategoryStruct.comp (q' r.1 i j) (pth (obj r i)))
  refine ⟨ρ × ZMod (Nat.card Ob), inferInstance, fun r => v r.1, obj, f, fun r => lab r.1,
    fun r => hv _, fun r => hadm _, fun r i => ?_, fun r i j k => ?_, fun p q hpq A B a α => ?_⟩
  · simp only [f, q', mul_inv_cancel, CategoryTheory.End.one_asHom, CategoryTheory.Category.id_comp,
      CategoryTheory.Groupoid.inv_comp]
  · have h : q' r.1 i k = CategoryTheory.CategoryStruct.comp (q' r.1 j k) (q' r.1 i j) := by
      change _ = CategoryTheory.End.asHom
        (((g r.1 i).1 * ((g r.1 j).1)⁻¹) * ((g r.1 j).1 * ((g r.1 k).1)⁻¹))
      simp only [q', mul_assoc, inv_mul_cancel_left]
    simp only [f, h, CategoryTheory.Category.assoc]
    rw [← CategoryTheory.Category.assoc (pth (obj r j)), CategoryTheory.Groupoid.comp_inv,
      CategoryTheory.Category.id_comp]
  obtain ⟨x, hx⟩ : ∃ x : o ⟶ o, x = CategoryTheory.CategoryStruct.comp (pth B)
      (CategoryTheory.CategoryStruct.comp a (CategoryTheory.Groupoid.inv (pth A))) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : CategoryTheory.End o × Multiplicative (ZMod (Nat.card Ob)),
      y = (CategoryTheory.End.of x, Multiplicative.ofAdd (e.symm A - e.symm B)) := ⟨_, rfl⟩
  -- the arrow between two corners of a translate is determined by the labels and the translation
  have key : ∀ (r : ρ) (s : ZMod (Nat.card Ob)) (i j : Fin 3),
      (⟨obj (r, s) j, obj (r, s) i, f (r, s) i j⟩ : Σ X Y : Ob, (X ⟶ Y)) = ⟨B, A, a⟩ ↔
        s = e.symm A - (g r i).2.toAdd ∧ g r i * (g r j)⁻¹ = y := by
    intro r s i j
    have arrow : (⟨obj (r, s) j, obj (r, s) i, f (r, s) i j⟩ : Σ X Y : Ob, (X ⟶ Y)) = ⟨B, A, a⟩ ↔
        obj (r, s) j = B ∧ obj (r, s) i = A ∧ q' r i j = x := by
      have k : ∀ (X Y : Ob) (w : o ⟶ o), X = B → Y = A →
          ((⟨X, Y, CategoryTheory.CategoryStruct.comp (CategoryTheory.Groupoid.inv (pth X))
              (CategoryTheory.CategoryStruct.comp w (pth Y))⟩ : Σ X Y : Ob, (X ⟶ Y)) =
              ⟨B, A, a⟩ ↔ w = CategoryTheory.CategoryStruct.comp (pth B)
                (CategoryTheory.CategoryStruct.comp a (CategoryTheory.Groupoid.inv (pth A)))) := by
        rintro X Y w rfl rfl
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
        constructor
        · intro h
          rw [← h]
          simp
        · intro h
          rw [h]
          simp
      constructor
      · intro h
        have h1 : obj (r, s) j = B := congrArg (fun z : Σ X Y : Ob, (X ⟶ Y) => z.1) h
        have h2 : obj (r, s) i = A := congrArg (fun z : Σ X Y : Ob, (X ⟶ Y) => z.2.1) h
        exact ⟨h1, h2, ((k _ _ _ h1 h2).1 h).trans hx.symm⟩
      · rintro ⟨h1, h2, h3⟩
        exact (k _ _ _ h1 h2).2 (h3.trans hx)
    have shift : (obj (r, s) j = B ∧ obj (r, s) i = A) ↔
        s = e.symm A - (g r i).2.toAdd ∧
          (g r i).2.toAdd - (g r j).2.toAdd = e.symm A - e.symm B := by
      simp only [obj, ← Equiv.eq_symm_apply]
      constructor
      · rintro ⟨h1, h2⟩
        rw [← h1, ← h2]
        exact ⟨by ring, by ring⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linear_combination h1 - h2, by linear_combination h1⟩
    have quot : g r i * (g r j)⁻¹ = y ↔
        q' r i j = x ∧ (g r i).2.toAdd - (g r j).2.toAdd = e.symm A - e.symm B := by
      rw [hy, Prod.ext_iff]
      refine and_congr (CategoryTheory.End.ext_iff) ?_
      change (g r i).2 * ((g r j).2)⁻¹ = _ ↔ _
      rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd,
        ← sub_eq_add_neg]
    rw [arrow, quot, ← and_assoc, shift, and_assoc, and_congr_right_iff]
    exact fun _ => and_comm
  -- a side read between `p` and `q`
  have reads : ∀ (r : ρ) (s : Fin 3), Reads (v r) (g r) s p q y ↔
      ∃ i j : Fin 3, ((i = tl s ∧ j = hd s) ∨ (i = hd s ∧ j = tl s)) ∧ v r i = p ∧ v r j = q ∧
        g r i * (g r j)⁻¹ = y := by
    intro r s
    have inv : (qt (g r) s)⁻¹ = g r (hd s) * (g r (tl s))⁻¹ := by
      rw [qt, mul_inv_rev, inv_inv]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h1, h2, h3⟩
      · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, h2, h1, inv ▸ h3⟩
    · rintro ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h2, h1, inv.trans h3⟩
  obtain ⟨⟨r, s⟩, ⟨h1, h2⟩, uniq⟩ := H p q hpq y α
  obtain ⟨i, j, hij, vi, vj, gq⟩ := (reads r s).1 h1
  refine ⟨((r, e.symm A - (g r i).2.toAdd), s),
    ⟨⟨i, j, hij, vi, vj, (key _ _ _ _).2 ⟨rfl, gq⟩⟩, h2⟩, ?_⟩
  rintro ⟨⟨r', s'⟩, k⟩ ⟨⟨i', j', hij', vi', vj', ha⟩, hl⟩
  obtain ⟨hs, gq'⟩ := (key _ _ _ _).1 ha
  have := uniq (r', k) ⟨(reads r' k).2 ⟨i', j', hij', vi', vj', gq'⟩, hl⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  obtain rfl : i' = i := hv r' (vi'.trans vi.symm)
  rw [hs]

end Packet

end HPA

end
