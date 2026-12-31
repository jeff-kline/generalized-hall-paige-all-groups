-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Centre
public import HPA.PacketSix

/-! # `all:packet` joined with `all:arrows` and the lists

`F_of_apex_filling`: the labelled fibre of an element of `Γ` on a pair `p < q` is a formal arrow together
with an assignment `Fin l → Fin 18` of parts, written in the coordinates of the object at the lower point
`p`.  `perm` carries the coordinates along arrows, so the positions may be permuted.  If the fibres of
every composable pair carry a list whenever the three assignments, carried to the same object, are
admissible (in each position three ordinary parts, or two exceptional ones and an ordinary one), then a
filling by `R = End o × C_M` gives `F n Γ`.  `F_five_eight_of_packet` inserts the fillings of
`all:packet` on five and eight points (from `Division.HallPaige`, a published theorem);
`F_five_eight_of_packet_centre` restores the centre.

Each admissible assignment of parts has its own list here; `listOn_of_positions` builds such a list on a
product from lists along the component paths. -/

@[expose] public section

universe u

namespace HPA

open HPT CategoryTheory Packet

namespace Assemble

/-- The assignment has an exceptional part. -/
def Exc {l : ℕ} (a : Assign l) : Prop := ∃ j, a j = 17

/-- In each position: three ordinary parts, or two exceptional ones and an ordinary one (on any of the
three sides). -/
def Adm3 {l : ℕ} (a b c : Assign l) : Prop :=
  ∀ j, (a j ≠ 17 ∧ b j ≠ 17 ∧ c j ≠ 17) ∨ (a j = 17 ∧ b j = 17 ∧ c j ≠ 17) ∨
    (a j = 17 ∧ b j ≠ 17 ∧ c j = 17) ∨ (a j ≠ 17 ∧ b j = 17 ∧ c j = 17)

theorem exc_comp {l : ℕ} (a : Assign l) (e : Equiv.Perm (Fin l)) : Exc (a ∘ e) ↔ Exc a :=
  ⟨fun ⟨j, h⟩ => ⟨e j, h⟩, fun ⟨j, h⟩ => ⟨e.symm j, by rwa [Function.comp_apply, e.apply_symm_apply]⟩⟩

/-- Carry an exceptional assignment by `T`; leave an ordinary one. -/
noncomputable def carry {l : ℕ} (T : Equiv.Perm (Fin l)) (a : Assign l) : Assign l :=
  open Classical in if Exc a then a ∘ T.symm else a

theorem carry_bijective {l : ℕ} (T : Equiv.Perm (Fin l)) : Function.Bijective (carry T) := by
  classical
  refine Function.bijective_iff_has_inverse.2 ⟨carry T.symm, fun a => ?_, fun a => ?_⟩
  · by_cases h : Exc a
    · have h' : Exc (a ∘ T.symm) := (exc_comp a T.symm).2 h
      simp only [carry, ite_eq_left h, ite_eq_left h']
      funext j
      simp
    · simp only [carry, ite_eq_right h]
  · by_cases h : Exc a
    · have h' : Exc (a ∘ T.symm.symm) := (exc_comp a _).2 h
      simp only [carry, ite_eq_left h, ite_eq_left h']
      funext j
      simp
    · simp only [carry, ite_eq_right h]

section

variable {Ob : Type u} [Groupoid.{u} Ob] {Γ : Type u} [Group Γ]

/-- The hypothesis on the lists: every composable pair of arrows and every admissible triple of
assignments.  `a : B ⟶ A` lies on `p < q`, `b : C ⟶ B` on `q < s`, `b ≫ a` on `p < s`; the assignment
`β` of the middle side is written at `B` and carried to `A` by `perm ⟨B, A, a⟩`. -/
def PacketLists {n l : ℕ} (κ : Fin n → Fin n → Γ → Arrow Ob × Assign l)
    (perm : Arrow Ob → Equiv.Perm (Fin l)) : Prop :=
  ∀ p q s : Fin n, p < q → q < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B) (α β δ : Assign l),
    Adm3 α (β ∘ (perm ⟨B, A, a⟩).symm) δ →
      ListOn {γ | κ p q γ = (⟨B, A, a⟩, α)} {γ | κ q s γ = (⟨C, B, b⟩, β)}
        {γ | κ p s γ = (⟨C, A, b ≫ a⟩, δ)}

/-- The invariance asked for restoring the centre, on every composable pair and admissible triple of
assignments: potentials and an involution of `q L` which keeps the stripped first and third fibres. -/
def PacketShift {G : Type u} [Group G] {n l : ℕ} (q : G →* Γ) (L : Subgroup G)
    (κ : Fin n → Fin n → Γ → Arrow Ob × Assign l) (perm : Arrow Ob → Equiv.Perm (Fin l)) : Prop :=
  ∀ p r s : Fin n, p < r → r < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B) (α β δ : Assign l),
    Adm3 α (β ∘ (perm ⟨B, A, a⟩).symm) δ →
    ∃ (p0 p1 p2 : G) (t : Γ), t ∈ L.map q ∧ t ≠ 1 ∧ t * t = 1 ∧
      strip (q p0) (q p1) {γ | κ p r γ = (⟨B, A, a⟩, α)} ⊆ L.map q ∧
      strip (q p1) (q p2) {γ | κ r s γ = (⟨C, B, b⟩, β)} ⊆ L.map q ∧
      strip (q p0) (q p2) {γ | κ p s γ = (⟨C, A, b ≫ a⟩, δ)} ⊆ L.map q ∧
      (t * ·) '' strip (q p0) (q p1) {γ | κ p r γ = (⟨B, A, a⟩, α)} =
        strip (q p0) (q p1) {γ | κ p r γ = (⟨B, A, a⟩, α)} ∧
      (t * ·) '' strip (q p0) (q p2) {γ | κ p s γ = (⟨C, A, b ≫ a⟩, δ)} =
        strip (q p0) (q p2) {γ | κ p s γ = (⟨C, A, b ≫ a⟩, δ)}

/-- **A filling with apex, formal arrows and lists give a design over `Γ`.**  `perm` is compatible with
composition: `perm (b ≫ a)` is `perm b` followed by `perm a`. -/
theorem F_of_apex_filling [Finite Ob] [∀ X Y : Ob, Finite (X ⟶ Y)] (o : Ob)
    (hconn : ∀ A : Ob, Nonempty (o ⟶ A)) [Finite Γ] {n l : ℕ} {P : Type} (e : P ≃ Fin n)
    (hf : GroupFillingApex P (End o × Multiplicative (ZMod (Nat.card Ob))) l)
    (κ : Fin n → Fin n → Γ → Arrow Ob × Assign l) (perm : Arrow Ob → Equiv.Perm (Fin l))
    (perm_comp : ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
      perm ⟨C, A, b ≫ a⟩ = (perm ⟨C, B, b⟩).trans (perm ⟨B, A, a⟩))
    (lists : PacketLists κ perm) : F n Γ := by
  classical
  have : Nonempty Ob := ⟨o⟩
  have : NeZero (Nat.card Ob) := ⟨Nat.card_pos.ne'⟩
  have : Finite (End o) := Finite.of_equiv (o ⟶ o) End.homEquiv.symm
  obtain ⟨ρ, hρ, v, g, lab, hv, hadm, H, apex, hap⟩ := hf
  have : Fintype Ob := Fintype.ofFinite Ob
  let eo : ZMod (Nat.card Ob) ≃ Ob := Fintype.equivOfCardEq (by
    rw [ZMod.card, Nat.card_eq_fintype_card])
  choose pth _ using fun A => (hconn A).elim fun f => (⟨f, trivial⟩ : ∃ _ : o ⟶ A, True)
  -- the translates of the rows
  let obj : ρ × ZMod (Nat.card Ob) → Fin 3 → Ob := fun r i => eo ((g r.1 i).2.toAdd + r.2)
  let q' : ρ → Fin 3 → Fin 3 → (o ⟶ o) := fun r i j => End.asHom ((g r i).1 * ((g r j).1)⁻¹)
  let f : ∀ (r : ρ × ZMod (Nat.card Ob)) (i j : Fin 3), obj r j ⟶ obj r i := fun r i j =>
    Groupoid.inv (pth (obj r j)) ≫ q' r.1 i j ≫ pth (obj r i)
  have comp : ∀ r i j k, f r j k ≫ f r i j = f r i k := by
    intro r i j k
    have h : q' r.1 i k = q' r.1 j k ≫ q' r.1 i j := by
      change _ = End.asHom (((g r.1 i).1 * ((g r.1 j).1)⁻¹) * ((g r.1 j).1 * ((g r.1 k).1)⁻¹))
      simp only [q', mul_assoc, inv_mul_cancel_left]
    simp only [f, h, Category.assoc]
    rw [← Category.assoc (pth (obj r j)), Groupoid.comp_inv, Category.id_comp]
  have self : ∀ r i, f r i i = 𝟙 _ := fun r i => by
    simp only [f, q', mul_inv_cancel, End.one_asHom, Category.id_comp, Groupoid.inv_comp]
  -- every arrow comes from exactly one translate
  have translate : ∀ (A B : Ob) (a : B ⟶ A), ∃ y : End o × Multiplicative (ZMod (Nat.card Ob)),
      ∀ (r : ρ) (s : ZMod (Nat.card Ob)) (i j : Fin 3),
        (⟨obj (r, s) j, obj (r, s) i, f (r, s) i j⟩ : Arrow Ob) = ⟨B, A, a⟩ ↔
          s = eo.symm A - (g r i).2.toAdd ∧ g r i * (g r j)⁻¹ = y := by
    intro A B a
    obtain ⟨x, hx⟩ : ∃ x : o ⟶ o, x = pth B ≫ a ≫ Groupoid.inv (pth A) := ⟨_, rfl⟩
    refine ⟨(End.of x, Multiplicative.ofAdd (eo.symm A - eo.symm B)), fun r s i j => ?_⟩
    have arrow : (⟨obj (r, s) j, obj (r, s) i, f (r, s) i j⟩ : Arrow Ob) = ⟨B, A, a⟩ ↔
        obj (r, s) j = B ∧ obj (r, s) i = A ∧ q' r i j = x := by
      have k : ∀ (X Y : Ob) (w : o ⟶ o), X = B → Y = A →
          ((⟨X, Y, Groupoid.inv (pth X) ≫ w ≫ pth Y⟩ : Arrow Ob) = ⟨B, A, a⟩ ↔
            w = pth B ≫ a ≫ Groupoid.inv (pth A)) := by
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
        have h1 : obj (r, s) j = B := congrArg (fun z : Arrow Ob => z.1) h
        have h2 : obj (r, s) i = A := congrArg (fun z : Arrow Ob => z.2.1) h
        exact ⟨h1, h2, ((k _ _ _ h1 h2).1 h).trans hx.symm⟩
      · rintro ⟨h1, h2, h3⟩
        exact (k _ _ _ h1 h2).2 (h3.trans hx)
    have shift : (obj (r, s) j = B ∧ obj (r, s) i = A) ↔
        s = eo.symm A - (g r i).2.toAdd ∧
          (g r i).2.toAdd - (g r j).2.toAdd = eo.symm A - eo.symm B := by
      simp only [obj, ← Equiv.eq_symm_apply]
      constructor
      · rintro ⟨h1, h2⟩
        rw [← h1, ← h2]
        exact ⟨by ring, by ring⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linear_combination h1 - h2, by linear_combination h1⟩
    have quot : g r i * (g r j)⁻¹ = (End.of x, Multiplicative.ofAdd (eo.symm A - eo.symm B)) ↔
        q' r i j = x ∧ (g r i).2.toAdd - (g r j).2.toAdd = eo.symm A - eo.symm B := by
      rw [Prod.ext_iff]
      refine and_congr (End.ext_iff) ?_
      change (g r i).2 * ((g r j).2)⁻¹ = _ ↔ _
      rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd,
        ← sub_eq_add_neg]
    rw [arrow, quot, ← and_assoc, shift, and_assoc, and_congr_right_iff]
    exact fun _ => and_comm
  -- the permutations: from the corner `0` to the corner `i`
  let Pm : ρ × ZMod (Nat.card Ob) → Fin 3 → Equiv.Perm (Fin l) := fun r i =>
    perm ⟨obj r 0, obj r i, f r i 0⟩
  have Pcomp : ∀ r i j, Pm r i = (Pm r j).trans (perm ⟨obj r j, obj r i, f r i j⟩) := by
    intro r i j
    have := perm_comp _ _ _ (f r i j) (f r j 0)
    rw [comp] at this
    exact this
  have P0 : ∀ r, Pm r 0 = Equiv.refl _ := by
    intro r
    have h := Pcomp r 0 0
    have e' : perm ⟨obj r 0, obj r 0, f r 0 0⟩ = Pm r 0 := rfl
    rw [e'] at h
    refine Equiv.ext fun j => (Pm r 0).injective ?_
    exact (congrFun (congrArg DFunLike.coe h) j).symm
  -- the pairs of points of a row
  let S : ρ × ZMod (Nat.card Ob) → Finset (Fin n) := fun r => Finset.univ.image (e ∘ v r.1)
  have inj : ∀ r : ρ, Function.Injective (e ∘ v r) := fun r => e.injective.comp (hv r)
  have memS : ∀ r p, p ∈ S r ↔ ∃ i, e (v r.1 i) = p := by simp [S]
  let pos : ρ → Fin n → Fin 3 := fun r p => if h : ∃ i, e (v r i) = p then h.choose else 0
  have pose : ∀ r i, pos r (e (v r i)) = i := by
    intro r i
    have h : ∃ j, e (v r j) = e (v r i) := ⟨i, rfl⟩
    simp only [pos, dite_eq_left h]
    exact inj r h.choose_spec
  have sideof : ∀ i j : Fin 3, i ≠ j → ∃ s, (i = tl s ∧ j = hd s) ∨ (i = hd s ∧ j = tl s) := by
    decide
  let sd : Fin 3 → Fin 3 → Fin 3 := fun i j =>
    if h : ∃ s, (i = tl s ∧ j = hd s) ∨ (i = hd s ∧ j = tl s) then h.choose else 0
  have sdeq : ∀ (i j s : Fin 3), ((i = tl s ∧ j = hd s) ∨ (i = hd s ∧ j = tl s)) → sd i j = s := by
    intro i j s h
    have h' : ∃ s, (i = tl s ∧ j = hd s) ∨ (i = hd s ∧ j = tl s) := ⟨s, h⟩
    simp only [sd, dite_eq_left h']
    have key : ∀ i j s t : Fin 3, ((i = tl s ∧ j = hd s) ∨ (i = hd s ∧ j = tl s)) →
        ((i = tl t ∧ j = hd t) ∨ (i = hd t ∧ j = tl t)) → s = t := by decide
    exact key i j _ _ h'.choose_spec h
  -- the carrying permutation depends only on the pair and the arrow
  let T : Fin n → Fin n → Arrow Ob → Equiv.Perm (Fin l) := fun p q a =>
    if apex s(e.symm p, e.symm q) = e.symm p then Equiv.refl _ else perm a
  let phys : ρ × ZMod (Nat.card Ob) → Fin n → Fin n → Assign l := fun r p q =>
    carry (T p q ⟨obj r (pos r.1 q), obj r (pos r.1 p), f r (pos r.1 p) (pos r.1 q)⟩)
      (lab r.1 (sd (pos r.1 p) (pos r.1 q)))
  let Ω : ρ × ZMod (Nat.card Ob) → Fin n → Fin n → Set Γ := fun r p q =>
    {γ | κ p q γ = (⟨obj r (pos r.1 q), obj r (pos r.1 p), f r (pos r.1 p) (pos r.1 q)⟩, phys r p q)}
  refine F_of_rows S (fun r => ?_) Ω (fun p q hpq γ => ?_) (fun r p q s hp hq hs hpq hqs => ?_)
  · rw [Finset.card_image_of_injective _ (inj r.1), Finset.card_univ, Fintype.card_fin]
  · obtain ⟨⟨⟨B, A, a⟩, α⟩, hκ⟩ : ∃ t, κ p q γ = t := ⟨_, rfl⟩
    obtain ⟨α0, hα0⟩ := (carry_bijective (T p q ⟨B, A, a⟩)).2 α
    obtain ⟨y, hy⟩ := translate A B a
    have hpq' : e.symm p ≠ e.symm q := fun h => hpq.ne (e.symm.injective h)
    obtain ⟨⟨r, k⟩, ⟨h1, h2⟩, uniq⟩ := H _ _ hpq' y α0
    -- a side read between the two points
    have reads : ∀ (r : ρ) (k : Fin 3), Reads (v r) (g r) k (e.symm p) (e.symm q) y ↔
        ∃ i j : Fin 3, ((i = tl k ∧ j = hd k) ∨ (i = hd k ∧ j = tl k)) ∧ v r i = e.symm p ∧
          v r j = e.symm q ∧ g r i * (g r j)⁻¹ = y := by
      intro r k
      have inv : (qt (g r) k)⁻¹ = g r (hd k) * (g r (tl k))⁻¹ := by
        rw [qt, mul_inv_rev, inv_inv]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h1, h2, h3⟩
        · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, h2, h1, inv ▸ h3⟩
      · rintro ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1, h2, h3⟩
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h2, h1, inv.trans h3⟩
    have pv : ∀ (r : ρ) (i : Fin 3) (p : Fin n), v r i = e.symm p → pos r p = i := by
      intro r i p h
      have : e (v r i) = p := by rw [h, e.apply_symm_apply]
      rw [← this, pose]
    obtain ⟨i, j, hij, vi, vj, gq⟩ := (reads r k).1 h1
    let c := eo.symm A - (g r i).2.toAdd
    have arr : (⟨obj (r, c) (pos r q), obj (r, c) (pos r p), f (r, c) (pos r p) (pos r q)⟩ : Arrow Ob) =
        ⟨B, A, a⟩ := by
      rw [pv r i p vi, pv r j q vj]
      exact (hy r c i j).2 ⟨rfl, gq⟩
    refine ⟨(r, c), ⟨(memS _ _).2 ⟨i, by rw [vi, e.apply_symm_apply]⟩,
      (memS _ _).2 ⟨j, by rw [vj, e.apply_symm_apply]⟩, ?_⟩, ?_⟩
    · have ph : phys (r, c) p q = α := by
        simp only [phys]
        rw [arr, pv r i p vi, pv r j q vj, sdeq i j k hij, h2]
        exact hα0
      change κ p q γ = _
      rw [hκ, arr, ph]
    · rintro ⟨r', c'⟩ ⟨hp', hq', hγ⟩
      obtain ⟨i', hi'⟩ := (memS _ _).1 hp'
      obtain ⟨j', hj'⟩ := (memS _ _).1 hq'
      have vi' : v r' i' = e.symm p := by rw [← hi', e.symm_apply_apply]
      have vj' : v r' j' = e.symm q := by rw [← hj', e.symm_apply_apply]
      change κ p q γ = _ at hγ
      rw [hκ] at hγ
      have h1' := (Prod.mk.inj hγ).1.symm
      have h2' := (Prod.mk.inj hγ).2.symm
      simp only [phys] at h2'
      rw [h1'] at h2'
      rw [pv r' i' p vi', pv r' j' q vj'] at h1' h2'
      have ij : i' ≠ j' := fun h => hpq' (by rw [← vi', ← vj', h])
      obtain ⟨k', hk'⟩ := sideof i' j' ij
      rw [sdeq i' j' k' hk', ← hα0] at h2'
      have hl : lab r' k' = α0 := (carry_bijective _).1 h2'
      obtain ⟨hc, gq'⟩ := (hy r' c' i' j').1 h1'
      have := uniq (r', k') ⟨(reads r' k').2 ⟨i', j', hk', vi', vj', gq'⟩, hl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
      obtain rfl : i' = i := hv r' (vi'.trans vi.symm)
      exact Prod.ext rfl hc
  · -- the list of a row
    obtain ⟨i, rfl⟩ := (memS _ _).1 hp
    obtain ⟨j, rfl⟩ := (memS _ _).1 hq
    obtain ⟨k, rfl⟩ := (memS _ _).1 hs
    have ij : i ≠ j := fun h => hpq.ne (by rw [h])
    have jk : j ≠ k := fun h => hqs.ne (by rw [h])
    have ik : i ≠ k := fun h => (hpq.trans hqs).ne (by rw [h])
    have sig : ∀ a b a' b' : Fin 3, a' = a → b' = b →
        (⟨obj r b', obj r a', f r a' b'⟩ : Arrow Ob) = ⟨obj r b, obj r a, f r a b⟩ := by
      rintro a b _ _ rfl rfl
      rfl
    have ph : ∀ (a b : Fin 3), phys r (e (v r.1 a)) (e (v r.1 b)) =
        carry (T (e (v r.1 a)) (e (v r.1 b)) ⟨obj r b, obj r a, f r a b⟩) (lab r.1 (sd a b)) := by
      intro a b
      change carry (T _ _ _) (lab r.1 (sd (pos r.1 (e (v r.1 a))) (pos r.1 (e (v r.1 b))))) = _
      rw [sig _ _ _ _ (pose r.1 a) (pose r.1 b), pose, pose]
    have Om : ∀ a b : Fin 3, Ω r (e (v r.1 a)) (e (v r.1 b)) =
        {γ | κ (e (v r.1 a)) (e (v r.1 b)) γ =
          (⟨obj r b, obj r a, f r a b⟩, phys r (e (v r.1 a)) (e (v r.1 b)))} := by
      intro a b
      change {γ | _ = (_, _)} = _
      rw [sig _ _ _ _ (pose r.1 a) (pose r.1 b)]
    rw [Om, Om, Om, ← comp r i j k]
    refine lists _ _ _ hpq hqs _ _ _ (f r i j) (f r j k) _ _ _ ?_
    obtain ⟨k0, hk0⟩ := sideof i j ij
    obtain ⟨k1, hk1⟩ := sideof j k jk
    obtain ⟨k2, hk2⟩ := sideof i k ik
    rw [ph, ph, ph, sdeq i j k0 hk0, sdeq j k k1 hk1, sdeq i k k2 hk2]
    -- the three sides of the row are different
    have two : ∀ a b m : Fin 3, ((a = tl m ∧ b = hd m) ∨ (a = hd m ∧ b = tl m)) →
        a ≠ 0 → b ≠ 0 → m = 2 := by decide
    have d : (k0 = 2 ∧ i ≠ 0 ∧ j ≠ 0 ∧ k = 0) ∨ (k1 = 2 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i = 0) ∨
        (k2 = 2 ∧ i ≠ 0 ∧ k ≠ 0 ∧ j = 0) := by
      have one : i = 0 ∨ j = 0 ∨ k = 0 := by omega
      rcases one with h | h | h
      · have a : j ≠ 0 := h ▸ ij.symm
        have b : k ≠ 0 := h ▸ ik.symm
        exact Or.inr (Or.inl ⟨two _ _ _ hk1 a b, a, b, h⟩)
      · have a : i ≠ 0 := h ▸ ij
        have b : k ≠ 0 := h ▸ jk.symm
        exact Or.inr (Or.inr ⟨two _ _ _ hk2 a b, a, b, h⟩)
      · have a : i ≠ 0 := h ▸ ik
        have b : j ≠ 0 := h ▸ jk
        exact Or.inl ⟨two _ _ _ hk0 a b, a, b, h⟩
    have spoke0 : ∀ a b m : Fin 3, ((a = tl m ∧ b = hd m) ∨ (a = hd m ∧ b = tl m)) →
        m ≠ 2 → a = 0 ∨ b = 0 := by decide
    have three : ∀ m m' : Fin 3, m ≠ 2 → m' ≠ 2 → ∀ x : Fin 3, x = m ∨ x = m' ∨ x = 2 ∨ m = m' := by
      decide
    -- on a spoke the carried assignment is the label seen from the lower corner
    have spokeval : ∀ (a b m : Fin 3), ((a = tl m ∧ b = hd m) ∨ (a = hd m ∧ b = tl m)) → m ≠ 2 →
        Exc (lab r.1 m) →
        carry (T (e (v r.1 a)) (e (v r.1 b)) ⟨obj r b, obj r a, f r a b⟩) (lab r.1 m) =
          lab r.1 m ∘ (Pm r a).symm := by
      intro a b m hm hm2 hex
      have hside : side (v r.1) m = s(v r.1 a, v r.1 b) := by
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      have ap : v r.1 0 = apex s(v r.1 a, v r.1 b) := hside ▸ hap r.1 m hex
      have hT : T (e (v r.1 a)) (e (v r.1 b)) ⟨obj r b, obj r a, f r a b⟩ = Pm r a := by
        simp only [T, e.symm_apply_apply, ← ap]
        rcases spoke0 a b m hm hm2 with rfl | rfl
        · rw [ite_eq_left rfl, P0]
        · by_cases h : a = 0
          · subst h
            rw [ite_eq_left rfl, P0]
          · rw [ite_eq_right (fun h' => h (hv r.1 h').symm)]
      rw [hT]
      simp only [carry, ite_eq_left hex]
    have sp : ∀ m : Fin 3, m ≠ 2 → (Exc (lab r.1 m) ↔ Exc (lab r.1 0)) := by
      intro m hm
      refine exists_congr fun j => ?_
      rcases hadm r.1 j with h | ⟨h0, h1, -⟩
      · exact iff_of_false (h m) (h 0)
      · have t : ∀ m : Fin 3, m ≠ 2 → m = 0 ∨ m = 1 := by decide
        rcases t m hm with rfl | rfl
        · exact Iff.rfl
        · exact iff_of_true h1 h0
    have base : ∀ j, lab r.1 2 j ≠ 17 := fun j => by
      rcases hadm r.1 j with h | ⟨-, -, h⟩
      · exact h 2
      · exact h
    have nobase : ¬ Exc (lab r.1 2) := fun ⟨j, h⟩ => base j h
    have ordcarry : ∀ (U : Equiv.Perm (Fin l)) (m : Fin 3), ¬ Exc (lab r.1 m) →
        carry U (lab r.1 m) = lab r.1 m := fun U m h => by
      simp only [carry, ite_eq_right h]
    by_cases hex : Exc (lab r.1 0)
    · -- exceptional spokes: all three seen from the corner `i`
      intro x
      have val : ∀ (a b m : Fin 3), ((a = tl m ∧ b = hd m) ∨ (a = hd m ∧ b = tl m)) → m ≠ 2 →
          carry (T (e (v r.1 a)) (e (v r.1 b)) ⟨obj r b, obj r a, f r a b⟩) (lab r.1 m) =
            lab r.1 m ∘ (Pm r a).symm := fun a b m hm h2 =>
        spokeval a b m hm h2 ((sp m h2).2 hex)
      have mid : ∀ z : Fin l, (perm ⟨obj r j, obj r i, f r i j⟩).symm z =
          Pm r j ((Pm r i).symm z) := by
        intro z
        apply (perm ⟨obj r j, obj r i, f r i j⟩).injective
        rw [Equiv.apply_symm_apply]
        have h := congrFun (congrArg DFunLike.coe (Pcomp r i j)) ((Pm r i).symm z)
        rw [Equiv.apply_symm_apply] at h
        exact h
      have spokes : ∀ m : Fin 3, m ≠ 2 → ∀ y, lab r.1 m y = 17 ↔ lab r.1 0 y = 17 := by
        intro m hm y
        rcases hadm r.1 y with h | ⟨h0, h1, -⟩
        · simp [h]
        · have t : ∀ m : Fin 3, m ≠ 2 → m = 0 ∨ m = 1 := by decide
          rcases t m hm with rfl | rfl
          · exact Iff.rfl
          · simp [h0, h1]
      have ne2 : ∀ a b m : Fin 3, ((a = tl m ∧ b = hd m) ∨ (a = hd m ∧ b = tl m)) → a = 0 ∨ b = 0 →
          m ≠ 2 := by decide
      let y := (Pm r i).symm x
      rcases d with ⟨rfl, hi, hj, rfl⟩ | ⟨rfl, hj, hk, rfl⟩ |
        ⟨rfl, hi, hk, rfl⟩
      · have n1 : k1 ≠ 2 := ne2 _ _ _ hk1 (Or.inr rfl)
        have n2 : k2 ≠ 2 := ne2 _ _ _ hk2 (Or.inr rfl)
        rw [ordcarry _ 2 nobase, val _ _ _ hk1 n1, val _ _ _ hk2 n2]
        change (lab r.1 2 x ≠ 17 ∧ lab r.1 k1 ((Pm r j).symm ((perm ⟨obj r j, obj r i, f r i j⟩).symm x)) ≠ 17 ∧
          lab r.1 k2 y ≠ 17) ∨ (lab r.1 2 x = 17 ∧ lab r.1 k1 ((Pm r j).symm ((perm ⟨obj r j, obj r i, f r i j⟩).symm x)) = 17 ∧
          lab r.1 k2 y ≠ 17) ∨ (lab r.1 2 x = 17 ∧ lab r.1 k1 ((Pm r j).symm ((perm ⟨obj r j, obj r i, f r i j⟩).symm x)) ≠ 17 ∧
          lab r.1 k2 y = 17) ∨ (lab r.1 2 x ≠ 17 ∧ lab r.1 k1 ((Pm r j).symm ((perm ⟨obj r j, obj r i, f r i j⟩).symm x)) = 17 ∧
          lab r.1 k2 y = 17)
        rw [mid, Equiv.symm_apply_apply]
        have b := base x
        change lab r.1 2 x ≠ 17 at b
        by_cases h : lab r.1 0 y = 17
        · exact Or.inr (Or.inr (Or.inr ⟨b, (spokes k1 n1 y).2 h, (spokes k2 n2 y).2 h⟩))
        · exact Or.inl ⟨b, mt (spokes k1 n1 y).1 h, mt (spokes k2 n2 y).1 h⟩
      · have n0 : k0 ≠ 2 := ne2 _ _ _ hk0 (Or.inl rfl)
        have n2 : k2 ≠ 2 := ne2 _ _ _ hk2 (Or.inl rfl)
        rw [val _ _ _ hk0 n0, ordcarry _ 2 nobase, val _ _ _ hk2 n2]
        have b := base ((perm ⟨obj r j, obj r 0, f r 0 j⟩).symm x)
        change (lab r.1 k0 y ≠ 17 ∧ lab r.1 2 ((perm ⟨obj r j, obj r 0, f r 0 j⟩).symm x) ≠ 17 ∧
          lab r.1 k2 y ≠ 17) ∨ (lab r.1 k0 y = 17 ∧ lab r.1 2 ((perm ⟨obj r j, obj r 0, f r 0 j⟩).symm x) = 17 ∧
          lab r.1 k2 y ≠ 17) ∨ (lab r.1 k0 y = 17 ∧ lab r.1 2 ((perm ⟨obj r j, obj r 0, f r 0 j⟩).symm x) ≠ 17 ∧
          lab r.1 k2 y = 17) ∨ (lab r.1 k0 y ≠ 17 ∧ lab r.1 2 ((perm ⟨obj r j, obj r 0, f r 0 j⟩).symm x) = 17 ∧
          lab r.1 k2 y = 17)
        by_cases h : lab r.1 0 y = 17
        · exact Or.inr (Or.inr (Or.inl ⟨(spokes k0 n0 y).2 h, b, (spokes k2 n2 y).2 h⟩))
        · exact Or.inl ⟨mt (spokes k0 n0 y).1 h, b, mt (spokes k2 n2 y).1 h⟩
      · have n0 : k0 ≠ 2 := ne2 _ _ _ hk0 (Or.inr rfl)
        have n1 : k1 ≠ 2 := ne2 _ _ _ hk1 (Or.inl rfl)
        rw [val _ _ _ hk0 n0, val _ _ _ hk1 n1, ordcarry _ 2 nobase]
        have b := base x
        change (lab r.1 k0 y ≠ 17 ∧ lab r.1 k1 ((Pm r 0).symm ((perm ⟨obj r 0, obj r i, f r i 0⟩).symm x)) ≠ 17 ∧
          lab r.1 2 x ≠ 17) ∨ (lab r.1 k0 y = 17 ∧ lab r.1 k1 ((Pm r 0).symm ((perm ⟨obj r 0, obj r i, f r i 0⟩).symm x)) = 17 ∧
          lab r.1 2 x ≠ 17) ∨ (lab r.1 k0 y = 17 ∧ lab r.1 k1 ((Pm r 0).symm ((perm ⟨obj r 0, obj r i, f r i 0⟩).symm x)) ≠ 17 ∧
          lab r.1 2 x = 17) ∨ (lab r.1 k0 y ≠ 17 ∧ lab r.1 k1 ((Pm r 0).symm ((perm ⟨obj r 0, obj r i, f r i 0⟩).symm x)) = 17 ∧
          lab r.1 2 x = 17)
        rw [mid, Equiv.symm_apply_apply]
        by_cases h : lab r.1 0 y = 17
        · exact Or.inr (Or.inl ⟨(spokes k0 n0 y).2 h, (spokes k1 n1 y).2 h, b⟩)
        · exact Or.inl ⟨mt (spokes k0 n0 y).1 h, mt (spokes k1 n1 y).1 h, b⟩
    · -- every side ordinary
      have ord : ∀ (m : Fin 3) (y : Fin l), lab r.1 m y ≠ 17 := by
        intro m y
        rcases hadm r.1 y with h | ⟨h0, -, -⟩
        · exact h m
        · exact absurd ⟨y, h0⟩ hex
      have no : ∀ m, ¬ Exc (lab r.1 m) := fun m ⟨y, h⟩ => ord m y h
      rw [ordcarry _ k0 (no _), ordcarry _ k1 (no _), ordcarry _ k2 (no _)]
      exact fun x => Or.inl ⟨ord _ _, ord _ _, ord _ _⟩

end

/-- **`all:packet` joined with the formal arrows and the lists**: `F 5 Γ` and `F 8 Γ`, for
`1 ≤ ℓ ≤ 5`, from `Division.HallPaige` (published) and the lists on the labelled fibres for the five
and for the eight points.  `R = End o × C_M` is any connected finite groupoid's group; no condition on
`R` is needed. -/
theorem F_five_eight_of_packet (hHP : Division.HallPaige.{u}) {Ob : Type u} [Groupoid.{u} Ob]
    [Finite Ob] [∀ X Y : Ob, Finite (X ⟶ Y)] (o : Ob) (hconn : ∀ A : Ob, Nonempty (o ⟶ A))
    {Γ : Type u} [Group Γ] [Finite Γ] {l : ℕ} (hl : l ∈ Finset.Icc 1 5)
    (perm : Arrow Ob → Equiv.Perm (Fin l))
    (perm_comp : ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
      perm ⟨C, A, b ≫ a⟩ = (perm ⟨C, B, b⟩).trans (perm ⟨B, A, a⟩))
    (κ5 : Fin 5 → Fin 5 → Γ → Arrow Ob × Assign l) (lists5 : PacketLists κ5 perm)
    (κ8 : Fin 8 → Fin 8 → Γ → Arrow Ob × Assign l) (lists8 : PacketLists κ8 perm) :
    F 5 Γ ∧ F 8 Γ := by
  have : Nonempty Ob := ⟨o⟩
  have : Finite (End o) := Finite.of_equiv (o ⟶ o) End.homEquiv.symm
  have : NeZero (Nat.card Ob) := ⟨Nat.card_pos.ne'⟩
  exact ⟨F_of_apex_filling (P := ZMod 5) o hconn (Equiv.refl (Fin 5))
      (group_filling_five_apex hHP l hl) κ5 perm perm_comp lists5,
    F_of_apex_filling (P := P8) o hconn (finSuccEquiv 7).symm
      (group_filling_eight_all_apex hHP l hl) κ8 perm perm_comp lists8⟩

/-- **With the centre restored**: the same over `G`, from lists over `Γ = G ⧸ Z` and, on every
composable pair and admissible triple of assignments, potentials and an involution as in
`listOn_centre`. -/
theorem F_five_eight_of_packet_centre (hHP : Division.HallPaige.{u}) {Ob : Type u} [Groupoid.{u} Ob]
    [Finite Ob] [∀ X Y : Ob, Finite (X ⟶ Y)] (o : Ob) (hconn : ∀ A : Ob, Nonempty (o ⟶ A))
    {G Γ : Type u} [Group G] [Finite G] [Group Γ] (q : G →* Γ) (hq : Function.Surjective q)
    (L : Subgroup G) (hker : q.ker ≤ L) (hcen : ∀ z ∈ q.ker, ∀ x ∈ L, x * z = z * x)
    (hcyc : IsCyclic q.ker) (k : ℕ) (hcard : Nat.card q.ker = 2 ^ k) {l : ℕ}
    (hl : l ∈ Finset.Icc 1 5) (perm : Arrow Ob → Equiv.Perm (Fin l))
    (perm_comp : ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
      perm ⟨C, A, b ≫ a⟩ = (perm ⟨C, B, b⟩).trans (perm ⟨B, A, a⟩))
    (κ5 : Fin 5 → Fin 5 → Γ → Arrow Ob × Assign l) (κ8 : Fin 8 → Fin 8 → Γ → Arrow Ob × Assign l)
    (lists5 : PacketLists κ5 perm) (lists8 : PacketLists κ8 perm)
    (shift5 : PacketShift q L κ5 perm) (shift8 : PacketShift q L κ8 perm) :
    F 5 G ∧ F 8 G := by
  have : Finite Γ := Finite.of_surjective q hq
  have up : ∀ {n : ℕ} (κ : Fin n → Fin n → Γ → Arrow Ob × Assign l), PacketLists κ perm →
      PacketShift q L κ perm → PacketLists (fun p r g => κ p r (q g)) perm := by
    intro n κ lists shift p r s hpr hrs A B C a b α β δ adm
    obtain ⟨p0, p1, p2, t, ht, ht1, ht2, sX, sY, sW, iX, iW⟩ :=
      shift p r s hpr hrs A B C a b α β δ adm
    exact listOn_centre q L hker hcen hcyc k hcard (lists p r s hpr hrs A B C a b α β δ adm)
      p0 p1 p2 sX sY sW t ht ht1 ht2 iX iW
  exact F_five_eight_of_packet hHP o hconn hl perm perm_comp _ (up κ5 lists5 shift5) _
    (up κ8 lists8 shift8)

end Assemble

end HPA

end
