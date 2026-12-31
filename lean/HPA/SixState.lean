-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Rotations
public import HPT.Parity

/-! # `all:sixstate`, five and eight points

The model is that of `HPA/Rotations.lean`. The cells are a finite set `X` with the permutations `F` (cell on
the second spoke) and `D` (cell on the base). On a finite pair a label is a cell and a trit difference, on a
pair `(0, p)` a cell and a trit shift at the apex `0`. A triangle with input cell `x` and no apex has
differences `u`, `v`, `v - u + κ x`; a triangle with apex `0` has apex shifts `a`, `a + c x` and a free base
difference. The passage from these classes to group elements (common translation of the shifts) is in
`HPA/LiftStates.lean` and `HPA/LiftSix.lean`.

The points other than the apex are `0, 1, 2, 3` (`1, 2, 3, 4` in the paper). The six pairs are numbered
`12, 34, 13, 14, 23, 24`; each is oriented upwards, by the faces and by the star alike. -/

@[expose] public section

universe u

namespace HPA

namespace SixState

/-- The pair on the side `k` (first spoke, second spoke, base) of the face `f` of the tetrahedron. -/
def edge (f : Fin 4) (k : Fin 3) : Fin 6 := ![![0, 2, 4], ![0, 3, 5], ![2, 3, 1], ![4, 5, 1]] f k

/-- The two sides of faces on the pair `e`. -/
def occ (e : Fin 6) : Fin 2 → Fin 4 × Fin 3 :=
  ![![(0, 0), (1, 0)], ![(2, 2), (3, 2)], ![(0, 1), (2, 0)], ![(1, 1), (2, 1)],
    ![(0, 2), (3, 0)], ![(1, 2), (3, 1)]] e

/-- The first end of the pair `e`. -/
def lo (e : Fin 6) : Fin 4 := ![0, 2, 0, 0, 1, 1] e

/-- The second end. -/
def hi (e : Fin 6) : Fin 4 := ![1, 3, 2, 3, 2, 3] e

variable {X : Type u}

/-- The cell on side `k` of the triangle with input cell `x`. -/
def side (F D : Equiv.Perm X) (k : Fin 3) : Equiv.Perm X := ![Equiv.refl X, F, D] k

/-- **The faces.** The rows on the four faces can be chosen so that the two uses of every pair and cell
have different trit differences. -/
theorem exists_face_trits [Finite X] (F D : Equiv.Perm X) (κ : X → ZMod 3) :
    ∃ w : Fin 4 × X → ZMod 3 × ZMod 3, ∀ r r' : Fin 4 × X, ∀ k k' : Fin 3,
      edge r.1 k = edge r'.1 k' → side F D k r.2 = side F D k' r'.2 → (r, k) ≠ (r', k') →
      ![(w r).1, (w r).2, (w r).2 - (w r).1 + κ r.2] k ≠
        ![(w r').1, (w r').2, (w r').2 - (w r').1 + κ r'.2] k' := by
  classical
  have := Fintype.ofFinite X
  let val : (Fin 4 × X → ZMod 3 × ZMod 3) → Fin 4 × X → Fin 3 → ZMod 3 :=
    fun w r k => ![(w r).1, (w r).2, (w r).2 - (w r).1 + κ r.2] k
  change ∃ w : Fin 4 × X → ZMod 3 × ZMod 3, ∀ r r' : Fin 4 × X, ∀ k k' : Fin 3,
      edge r.1 k = edge r'.1 k' → side F D k r.2 = side F D k' r'.2 → (r, k) ≠ (r', k') →
      val w r k ≠ val w r' k'
  have partner : ∀ (f f₁ f₂ : Fin 4) (k k₁ k₂ : Fin 3), edge f k = edge f₁ k₁ →
      edge f k = edge f₂ k₂ → (f₁, k₁) ≠ (f, k) → (f₂, k₂) ≠ (f, k) → f₁ = f₂ ∧ k₁ = k₂ := by decide
  have alone : ∀ (f : Fin 4) (k k' : Fin 3), edge f k = edge f k' → k = k' := by decide
  have choice : ∀ c₀ c₁ c₂ t : ZMod 3, ∃ p q : ZMod 3, p ≠ c₀ ∧ q ≠ c₁ ∧ q - p + t ≠ c₂ := by
    decide
  suffices h : ∀ s : Finset (Fin 4 × X), ∃ w, ∀ r ∈ s, ∀ r' ∈ s, ∀ k k' : Fin 3,
      edge r.1 k = edge r'.1 k' → side F D k r.2 = side F D k' r'.2 → (r, k) ≠ (r', k') →
      val w r k ≠ val w r' k' by
    obtain ⟨w, hw⟩ := h Finset.univ
    exact ⟨w, fun r r' => hw r (Finset.mem_univ _) r' (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert r s hr ih =>
    obtain ⟨w, hw⟩ := ih
    have forb : ∀ k : Fin 3, ∃ c : ZMod 3, ∀ r' ∈ s, ∀ k' : Fin 3, edge r.1 k = edge r'.1 k' →
        side F D k r.2 = side F D k' r'.2 → val w r' k' = c := by
      intro k
      by_cases h : ∃ r' ∈ s, ∃ k' : Fin 3, edge r.1 k = edge r'.1 k' ∧
          side F D k r.2 = side F D k' r'.2
      · obtain ⟨r₁, h₁, k₁, e₁, c₁⟩ := h
        refine ⟨val w r₁ k₁, fun r₂ h₂ k₂ e₂ c₂ => ?_⟩
        have ne : ∀ r' ∈ s, ∀ k' : Fin 3, (r'.1, k') ≠ (r.1, k) ∨ side F D k r.2 ≠
            side F D k' r'.2 := by
          intro r' hr' k'
          by_contra h
          rw [not_or, not_not, not_not, Prod.mk.injEq] at h
          obtain ⟨⟨hf, rfl⟩, hc⟩ := h
          exact hr (Prod.ext hf ((side F D k').injective hc).symm ▸ hr')
        obtain ⟨hf, rfl⟩ := partner r.1 r₁.1 r₂.1 k k₁ k₂ e₁ e₂
          ((ne r₁ h₁ k₁).resolve_right (not_not_intro c₁))
          ((ne r₂ h₂ k₂).resolve_right (not_not_intro c₂))
        have : r₁ = r₂ := Prod.ext hf ((side F D k₁).injective (c₁.symm.trans c₂))
        rw [this]
      · exact ⟨0, fun r' hr' k' e c => (h ⟨r', hr', k', e, c⟩).elim⟩
    choose C hC using forb
    obtain ⟨p, q, h0, h1, h2⟩ := choice (C 0) (C 1) (C 2) (κ r.2)
    let w' := Function.update w r (p, q)
    have new : ∀ k, val w' r k ≠ C k := by
      intro k
      have e : w' r = (p, q) := Function.update_self _ _ _
      simp only [val, e]
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    have old : ∀ r' ∈ s, ∀ k, val w' r' k = val w r' k := by
      intro r' hr' k
      have e : w' r' = w r' := Function.update_of_ne (fun (h : r' = r) => hr (h ▸ hr')) _ _
      simp only [val, e]
    refine ⟨w', fun r₁ h₁ r₂ h₂ k₁ k₂ e c ne => ?_⟩
    rcases Finset.mem_insert.1 h₁ with rfl | h₁' <;> rcases Finset.mem_insert.1 h₂ with rfl | h₂'
    · obtain rfl := alone _ _ _ e
      exact absurd rfl ne
    · rw [old r₂ h₂', hC k₁ r₂ h₂' k₂ e c]
      exact new k₁
    · rw [old r₁ h₁', hC k₂ r₁ h₁' k₁ e.symm c.symm]
      exact (new k₂).symm
    · rw [old r₁ h₁', old r₂ h₂']
      exact hw r₁ h₁' r₂ h₂' k₁ k₂ e c ne

/-- **Five points.** There are face rows (one for each face and input cell, with differences `w`) and star
rows (one for each base pair and input cell, with apex shift `a` and base difference `d`) such that every
finite pair receives every (cell, difference) exactly once and every pair `(0, p)` receives every (cell,
shift) exactly once. -/
theorem five_points [Finite X] (F D : Equiv.Perm X) (c κ : X → ZMod 3) :
    ∃ (w : Fin 4 × X → ZMod 3 × ZMod 3) (a d : Fin 6 → X → ZMod 3),
      Function.Bijective (Sum.elim
        (fun t : (Fin 4 × X) × Fin 3 => (edge t.1.1 t.2, side F D t.2 t.1.2,
          ![(w t.1).1, (w t.1).2, (w t.1).2 - (w t.1).1 + κ t.1.2] t.2))
        (fun s : Fin 6 × X => (s.1, D s.2, d s.1 s.2))) ∧
      Function.Bijective (fun t : (Fin 6 × X) × Bool =>
        if t.2 then (hi t.1.1, F t.1.2, a t.1.1 t.1.2 + c t.1.2)
        else (lo t.1.1, t.1.2, a t.1.1 t.1.2)) := by
  have := Fintype.ofFinite X
  obtain ⟨w, hw⟩ := exists_face_trits F D κ
  let val : Fin 4 × X → Fin 3 → ZMod 3 :=
    fun r k => ![(w r).1, (w r).2, (w r).2 - (w r).1 + κ r.2] k
  -- the two face rows on a pair and cell
  let row : Fin 6 → X → Fin 2 → Fin 4 × X := fun e y i =>
    ((occ e i).1, (side F D (occ e i).2).symm y)
  let used : Fin 6 → X → Fin 2 → ZMod 3 := fun e y i => val (row e y i) (occ e i).2
  have hocc : ∀ e i, edge (occ e i).1 (occ e i).2 = e := by decide
  have hne : ∀ e, occ e 0 ≠ occ e 1 := by decide
  have used_ne : ∀ e y, used e y 0 ≠ used e y 1 := by
    intro e y
    refine hw _ _ _ _ ((hocc e 0).trans (hocc e 1).symm)
      (((side F D _).apply_symm_apply y).trans ((side F D _).apply_symm_apply y).symm) fun h => ?_
    rw [Prod.mk.injEq] at h
    exact hne e (Prod.ext (congrArg Prod.fst h.1 :) h.2)
  -- the star shifts: the omissions are `0` and `β`
  let β : X → ZMod 3 := fun x => c (F.symm x)
  let a : Fin 6 → X → ZMod 3 := fun e x =>
    ![0, β x, if β x = 0 then 1 else β x, if β x = 0 then 2 else -β x,
      if β x = 0 then 2 else -β x, if β x = 0 then 1 else 0] e
  let d : Fin 6 → X → ZMod 3 := fun e x => -(used e (D x) 0 + used e (D x) 1)
  have third : ∀ p q t : ZMod 3, p ≠ q → t = p ∨ t = q ∨ t = -(p + q) := by decide
  refine ⟨w, a, d, ?_, ?_⟩
  · rw [Nat.bijective_iff_surjective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, y, t⟩
      have face : ∀ i, t = used e y i → ∃ z, Sum.elim
          (fun t : (Fin 4 × X) × Fin 3 => (edge t.1.1 t.2, side F D t.2 t.1.2,
            ![(w t.1).1, (w t.1).2, (w t.1).2 - (w t.1).1 + κ t.1.2] t.2))
          (fun s : Fin 6 × X => (s.1, D s.2, d s.1 s.2)) z = (e, y, t) := by
        intro i h
        exact ⟨Sum.inl (row e y i, (occ e i).2),
          Prod.ext (hocc e i) (Prod.ext ((side F D _).apply_symm_apply y) h.symm)⟩
      rcases third _ _ t (used_ne e y) with h | h | h
      · exact face 0 h
      · exact face 1 h
      · refine ⟨Sum.inr (e, D.symm y), Prod.ext rfl (Prod.ext (D.apply_symm_apply y) ?_)⟩
        change -(used e (D (D.symm y)) 0 + used e (D (D.symm y)) 1) = t
        rw [D.apply_symm_apply, h]
    · simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_zmod]
      omega
  · rw [Nat.bijective_iff_surjective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, z, t⟩
      have out : ∀ e, lo e = p → a e z = t → ∃ s : (Fin 6 × X) × Bool,
          (if s.2 then (hi s.1.1, F s.1.2, a s.1.1 s.1.2 + c s.1.2)
            else (lo s.1.1, s.1.2, a s.1.1 s.1.2)) = (p, z, t) :=
        fun e h h' => ⟨((e, z), false), Prod.ext h (Prod.ext rfl h')⟩
      have inc : ∀ e, hi e = p → a e (F.symm z) + β z = t → ∃ s : (Fin 6 × X) × Bool,
          (if s.2 then (hi s.1.1, F s.1.2, a s.1.1 s.1.2 + c s.1.2)
            else (lo s.1.1, s.1.2, a s.1.1 s.1.2)) = (p, z, t) :=
        fun e h h' => ⟨((e, F.symm z), true), Prod.ext h (Prod.ext (F.apply_symm_apply z) h')⟩
      have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
        have : ∀ p : Fin 4, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by decide
        exact this p
      rcases hp with rfl | rfl | rfl | rfl
      · have key : ∀ b t : ZMod 3, t = 0 ∨ t = (if b = 0 then 1 else b) ∨
            t = (if b = 0 then 2 else -b) := by decide
        rcases key (β z) t with h | h | h
        · exact out 0 rfl h.symm
        · exact out 2 rfl h.symm
        · exact out 3 rfl h.symm
      · have key : ∀ b t : ZMod 3, t = 0 + b ∨ t = (if b = 0 then 2 else -b) ∨
            t = (if b = 0 then 1 else 0) := by decide
        rcases key (β z) t with h | h | h
        · exact inc 0 rfl h.symm
        · exact out 4 rfl h.symm
        · exact out 5 rfl h.symm
      · have key : ∀ b b' t : ZMod 3, t = b ∨ t = (if b' = 0 then 1 else b') + b ∨
            t = (if b' = 0 then 2 else -b') + b := by decide
        rcases key (β z) (β (F.symm z)) t with h | h | h
        · exact out 1 rfl h.symm
        · exact inc 2 rfl h.symm
        · exact inc 4 rfl h.symm
      · have key : ∀ b b' t : ZMod 3, t = b' + b ∨ t = (if b' = 0 then 2 else -b') + b ∨
            t = (if b' = 0 then 1 else 0) + b := by decide
        rcases key (β z) (β (F.symm z)) t with h | h | h
        · exact inc 1 rfl h.symm
        · exact inc 3 rfl h.symm
        · exact inc 5 rfl h.symm
    · have two : Nat.card Bool = 2 := by simp
      simp only [Nat.card_prod, Nat.card_fin, Nat.card_zmod, two]
      omega

/-! ## The eight-point half

The points are `0` (apex), `1` (`B`), `2, 3, 4` (`U`) and `5, 6, 7` (`V`). A label on a pair `(p, q)`,
`p < q`, is a cell, a trit and a bit: the difference for a finite pair, the shift at the apex for `p = 0`
(on the spokes of the partnered rows the bit is a difference). -/

/-- **The partnership lemma.** Rows have three slots, at most two slots share a key, and every set of rows in
which each slot has its partner inside the set is empty. Then the slots carry bits with prescribed row sums
and opposite bits on partners. -/
theorem exists_bits {V K : Type u} [Finite V] (key : V × Fin 3 → K) (κ : V → ZMod 2)
    (two : ∀ a b c, key a = key c → key b = key c → a ≠ c → b ≠ c → a = b)
    (loose : ∀ S : Set V, (∀ v ∈ S, ∀ i, ∃ w ∈ S, ∃ j, (w, j) ≠ (v, i) ∧ key (w, j) = key (v, i)) →
      S = ∅) :
    ∃ y : V × Fin 3 → ZMod 2, (∀ v, y (v, 0) + y (v, 1) + y (v, 2) = κ v) ∧
      ∀ a b, key a = key b → a ≠ b → y b = y a + 1 := by
  classical
  have := Fintype.ofFinite V
  let E : Type u := Set.range key
  have : Fintype E := Fintype.ofFinite E
  have hfst : ∀ e : E, ∃ a, key a = e.1 := fun e => e.2
  choose fst hfst using hfst
  let P : E → Prop := fun e => ∃ b, b ≠ fst e ∧ key b = e.1
  let snd : ∀ e : E, P e → V × Fin 3 := fun e h => h.choose
  let src : E → Option V := fun e => some (fst e).1
  let tgt : E → Option V := fun e => if h : P e then some (snd e h).1 else none
  let mk : V × Fin 3 → E := fun s => ⟨key s, s, rfl⟩
  have hsnd : ∀ e (h : P e) s, key s = e.1 → s ≠ fst e → s = snd e h := fun e h s hs hne =>
    two s (snd e h) (fst e) (hs.trans (hfst e).symm) (h.choose_spec.2.trans (hfst e).symm) hne
      h.choose_spec.1
  -- every row is joined to the loose end
  have joined : ∀ v, HPT.Joined src tgt (some v) none := by
    have h := loose {v | ¬ HPT.Joined src tgt (some v) none} fun v hv i => by
      let e := mk (v, i)
      by_cases hP : P e
      · have edge : HPT.Joined src tgt (some (fst e).1) (some (snd e hP).1) :=
          Relation.EqvGen.rel _ _ ⟨e, rfl, dite_eq_left hP⟩
        have hk : key (snd e hP) = key (v, i) := hP.choose_spec.2
        by_cases hf : (v, i) = fst e
        · refine ⟨(snd e hP).1, fun h => hv ?_, (snd e hP).2, ?_, hk⟩
          · rw [show v = (fst e).1 from congrArg Prod.fst hf]
            exact edge.trans _ _ _ h
          · rw [hf]
            exact hP.choose_spec.1
        · have hs : (v, i) = snd e hP := hsnd e hP _ rfl hf
          refine ⟨(fst e).1, fun h => hv ?_, (fst e).2, Ne.symm hf, hfst e⟩
          rw [show v = (snd e hP).1 from congrArg Prod.fst hs]
          exact (edge.symm _ _).trans _ _ _ h
      · have hf : (v, i) = fst e := by
          by_contra h
          exact hP ⟨(v, i), h, rfl⟩
        refine (hv ?_).elim
        rw [show v = (fst e).1 from congrArg Prod.fst hf]
        exact Relation.EqvGen.rel _ _ ⟨e, rfl, dite_eq_right hP⟩
    intro v
    by_contra hv
    exact Set.eq_empty_iff_forall_notMem.1 h v hv
  have all : ∀ o o' : Option V, HPT.Joined src tgt o o' := by
    have h : ∀ o : Option V, HPT.Joined src tgt o none := by
      rintro (_ | v)
      · exact Relation.EqvGen.refl _
      · exact joined v
    exact fun o o' => (h o).trans _ _ _ ((h o').symm _ _)
  let β : Option V → ZMod 2 := fun o => o.elim (Fintype.card E - ∑ v, κ v) κ
  have par : ∀ v₀, (∑ v, if HPT.Joined src tgt v v₀ then β v else 0) =
      ∑ e, if HPT.Joined src tgt (src e) v₀ then (1 : ZMod 2) else 0 := by
    intro v₀
    simp only [all, ite_true, Fintype.sum_option, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    change (Fintype.card E - ∑ v, κ v) + ∑ v, κ v = _
    rw [sub_add_cancel]
  obtain ⟨x, hx⟩ := (HPT.parity_graph src tgt β).2 par
  let y : V × Fin 3 → ZMod 2 := fun s => if s = fst (mk s) then x (mk s) else x (mk s) + 1
  refine ⟨y, fun v => ?_, fun a b hab hne => ?_⟩
  · have h := hx (some v)
    change _ = κ v at h
    rw [← h, ← Finset.sum_add_distrib]
    have fib : ∀ e : E, ((if src e = some v then x e else 0) +
        if tgt e = some v then x e + 1 else 0) =
        ∑ s with mk s = e, if s.1 = v then y s else 0 := by
      intro e
      have hmk : ∀ s, mk s = e ↔ key s = e.1 := fun s => Subtype.ext_iff
      have h1 : mk (fst e) = e := (hmk _).2 (hfst e)
      have y1 : y (fst e) = x e := by simp only [y, h1, ite_true]
      have e1 : (if src e = some v then x e else 0) =
          if (fst e).1 = v then y (fst e) else 0 := by
        simp only [src, Option.some.injEq, y1]
      by_cases hP : P e
      · have h2 : mk (snd e hP) = e := (hmk _).2 hP.choose_spec.2
        have hne : snd e hP ≠ fst e := hP.choose_spec.1
        have y2 : y (snd e hP) = x e + 1 := by simp only [y, h2, hne, ite_false]
        have set : ({s | mk s = e} : Finset (V × Fin 3)) = {fst e, snd e hP} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hs
            by_cases h : s = fst e
            · exact Or.inl h
            · exact Or.inr (hsnd e hP s ((hmk s).1 hs) h)
          · rintro (rfl | rfl)
            exacts [h1, h2]
        have t : tgt e = some (snd e hP).1 := dite_eq_left hP
        rw [set, Finset.sum_pair hne.symm, e1, t]
        simp only [Option.some.injEq, y2]
      · have set : ({s | mk s = e} : Finset (V × Fin 3)) = {fst e} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hs
            by_contra h
            exact hP ⟨s, h, (hmk s).1 hs⟩
          · rintro rfl
            exact h1
        have t : tgt e = none := dite_eq_right hP
        rw [set, Finset.sum_singleton, e1, t]
        simp
    refine Eq.symm ((Finset.sum_congr rfl fun e _ => show _ =
      ∑ s with mk s = e, (if s.1 = v then y s else 0) by convert fib e).trans ?_)
    rw [Finset.sum_fiberwise Finset.univ mk fun s => if s.1 = v then y s else 0,
      Fintype.sum_prod_type_right]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.sum_univ_three]
  · have hm : mk b = mk a := Subtype.ext hab.symm
    have two' : ∀ t : ZMod 2, t + 1 + 1 = t := by decide
    by_cases ha : a = fst (mk a)
    · have hb : b ≠ fst (mk a) := fun h => hne (ha.trans h.symm)
      simp only [y, hm, ← ha, hne.symm, ite_false, ite_true]
    · have hb : b = fst (mk a) := by
        by_contra hb
        exact hne (two a b (fst (mk a)) (hfst (mk a)).symm (hab.symm.trans (hfst (mk a)).symm)
          ha hb)
      simp only [y, hm, ← hb, hne, ite_false, ite_true, two']

namespace Eight

/-- The partnered rows: the eight faces of the two tetrahedra, three copies of the nine tripled faces
without the apex, the six stars through `B`, and the third copy of each vertical. -/
abbrev Row (X : Type u) : Type u :=
  (Fin 8 × X) ⊕ (Fin 9 × ZMod 3 × X) ⊕ (Fin 6 × X) ⊕ (Fin 3 × X)

/-- The families: faces `123, 124, 134, 234, 156, 157, 167, 567` (0–7), tripled faces
`126, 135, 147, 237, 245, 267, 346, 357, 456` (8–16), stars on `12, 13, 14, 15, 16, 17` (17–22),
verticals on `25, 36, 47` (23–25). -/
def pr (f : Fin 26) (s : Fin 3) : Fin 8 × Fin 8 :=
  ![![(1, 2), (1, 3), (2, 3)], ![(1, 2), (1, 4), (2, 4)], ![(1, 3), (1, 4), (3, 4)],
    ![(2, 3), (2, 4), (3, 4)], ![(1, 5), (1, 6), (5, 6)], ![(1, 5), (1, 7), (5, 7)],
    ![(1, 6), (1, 7), (6, 7)], ![(5, 6), (5, 7), (6, 7)],
    ![(1, 2), (1, 6), (2, 6)], ![(1, 3), (1, 5), (3, 5)], ![(1, 4), (1, 7), (4, 7)],
    ![(2, 3), (2, 7), (3, 7)], ![(2, 4), (2, 5), (4, 5)], ![(2, 6), (2, 7), (6, 7)],
    ![(3, 4), (3, 6), (4, 6)], ![(3, 5), (3, 7), (5, 7)], ![(4, 5), (4, 6), (5, 6)],
    ![(0, 2), (0, 1), (1, 2)], ![(0, 3), (0, 1), (1, 3)], ![(0, 4), (0, 1), (1, 4)],
    ![(0, 1), (0, 5), (1, 5)], ![(0, 1), (0, 6), (1, 6)], ![(0, 1), (0, 7), (1, 7)],
    ![(0, 2), (0, 5), (2, 5)], ![(0, 3), (0, 6), (3, 6)], ![(0, 4), (0, 7), (4, 7)]] f s

/-- The pairs of the cycle stars: apex `0`, base edges `23, 34, 42` (the cycle on `U`) and
`56, 67, 75` (the cycle on `V`); the first two sides are the spokes, the third is the base. -/
def cycPair (e : Fin 6) (s : Fin 3) : Fin 8 × Fin 8 :=
  ![![(0, 2), (0, 3), (2, 3)], ![(0, 3), (0, 4), (3, 4)], ![(0, 4), (0, 2), (2, 4)],
    ![(0, 5), (0, 6), (5, 6)], ![(0, 6), (0, 7), (6, 7)], ![(0, 7), (0, 5), (5, 7)]] e s

/-- The pairs of the verticals `025, 036, 047`. -/
def vertPair (i : Fin 3) (s : Fin 3) : Fin 8 × Fin 8 :=
  ![![(0, 2), (0, 5), (2, 5)], ![(0, 3), (0, 6), (3, 6)], ![(0, 4), (0, 7), (4, 7)]] i s

/-- A two-colouring of the slots: partners have different colours. -/
def col (f : Fin 26) (s : Fin 3) : Bool :=
  ![![true, true, true], ![true, true, true], ![true, true, true], ![true, true, true],
    ![true, true, true], ![true, true, true], ![true, true, true], ![true, true, true],
    ![false, false, false], ![false, false, false], ![false, false, false],
    ![false, false, false], ![false, false, false], ![true, true, false],
    ![false, false, false], ![true, true, false], ![true, true, false],
    ![true, true, true], ![true, true, true], ![true, true, true],
    ![false, true, true], ![false, true, true], ![false, true, true],
    ![false, false, true], ![false, false, true], ![false, false, true]] f s

/-- The family of a row. -/
def fam {X : Type u} : Row X → Fin 26
  | .inl (j, _) => ⟨j.val, by omega⟩
  | .inr (.inl (f, _, _)) => ⟨8 + f.val, by omega⟩
  | .inr (.inr (.inl (e, _))) => ⟨17 + e.val, by omega⟩
  | .inr (.inr (.inr (i, _))) => ⟨23 + i.val, by omega⟩

/-- The pair of the edge `e` of the tetrahedron `t` (`1234` or `1567`). -/
def tp (t : Fin 2) (e : Fin 6) : Fin 8 × Fin 8 :=
  ![![(1, 2), (3, 4), (1, 3), (1, 4), (2, 3), (2, 4)],
    ![(1, 5), (6, 7), (1, 6), (1, 7), (5, 6), (5, 7)]] t e

/-- The tripled face, and its side, on the edge `e` of the tetrahedron `t`. -/
def tslot (t : Fin 2) (e : Fin 6) : Fin 9 × Fin 3 :=
  ![![(0, 0), (6, 0), (1, 0), (2, 0), (3, 0), (4, 0)],
    ![(1, 1), (5, 2), (0, 1), (2, 1), (8, 2), (7, 2)]] t e

/-- The tripled face and side on the vertical `i`. -/
def vslot (i : Fin 3) : Fin 9 × Fin 3 := ![(4, 1), (6, 1), (2, 2)] i

/-- The finite pairs with two tripled faces. -/
def both (n : Fin 6) : (Fin 9 × Fin 3) × (Fin 9 × Fin 3) :=
  ![((0, 2), (5, 0)), ((3, 1), (5, 1)), ((1, 2), (7, 0)), ((3, 2), (7, 1)), ((4, 2), (8, 0)),
    ((6, 2), (8, 1))] n

theorem tslot_pr : ∀ t e, pr ⟨8 + (tslot t e).1.val, by omega⟩ (tslot t e).2 = tp t e := by decide

theorem vslot_pr : ∀ i, pr ⟨8 + (vslot i).1.val, by omega⟩ (vslot i).2 =
    (![(2, 5), (3, 6), (4, 7)] i : Fin 8 × Fin 8) := by decide

theorem finite_pairs : ∀ p q : Fin 8, p < q → p ≠ 0 →
    (∃ t e, tp t e = (p, q)) ∨ (∃ i : Fin 3, (![(2, 5), (3, 6), (4, 7)] i : Fin 8 × Fin 8) = (p, q)) ∨
      ∃ n, pr ⟨8 + (both n).1.1.val, by omega⟩ (both n).1.2 = (p, q) ∧
        pr ⟨8 + (both n).2.1.val, by omega⟩ (both n).2.2 = (p, q) ∧ (both n).1 ≠ (both n).2 := by
  decide

theorem spoke_pairs : ∀ p q : Fin 8, p < q → p = 0 →
    q = 1 ∨ (∃ i : Fin 3, q = ⟨2 + i.val, by omega⟩) ∨ ∃ i : Fin 3, q = ⟨5 + i.val, by omega⟩ := by
  decide

theorem pr_lt : ∀ f s, (pr f s).1 < (pr f s).2 := by decide

/-- The only slots on one pair with one colour are in two faces, a face and a star base, or two stars on
the same side of the pair `01`. -/
theorem col_cases : ∀ f g : Fin 26, ∀ s t : Fin 3, pr f s = pr g t → col f s = col g t →
    (f = g ∧ s = t) ∨ (f.val < 8 ∧ g.val < 8 ∧ f ≠ g) ∨
    (f.val < 8 ∧ 17 ≤ g.val ∧ g.val < 23 ∧ t = 2) ∨ (g.val < 8 ∧ 17 ≤ f.val ∧ f.val < 23 ∧ s = 2) ∨
    (17 ≤ f.val ∧ f.val < 20 ∧ 17 ≤ g.val ∧ g.val < 20 ∧ s = 1 ∧ t = 1) ∨
    (20 ≤ f.val ∧ f.val < 23 ∧ 20 ≤ g.val ∧ g.val < 23 ∧ s = 0 ∧ t = 0) := by
  intro f
  fin_cases f <;> decide

/-- Slots whose partners lie in `B` are at most as many as the slots of `B`. -/
theorem ncard_le_of_partner {S K : Type u} [Finite S] (key : S → K)
    (two : ∀ a b c, key a = key c → key b = key c → a ≠ c → b ≠ c → a = b) (A B : Set S)
    (h : ∀ a ∈ A, ∃ b ∈ B, b ≠ a ∧ key b = key a) : A.ncard ≤ B.ncard := by
  choose! g hg hne hk using h
  refine Set.ncard_le_ncard_of_injOn g hg (fun a ha a' ha' e => ?_) B.toFinite
  have h1 := hk a ha
  have h2 := hk a' ha'
  rw [← e] at h2
  exact two a a' (g a) h1.symm h2.symm (hne a ha).symm (e ▸ (hne a' ha').symm)

/-- **The count.** A set of partnered rows that is closed under partnership is empty, given the two
inequalities that the chosen vertical orders provide. -/
theorem closed_eq_empty {X K : Type u} [Finite X] (key : Row X × Fin 3 → K) (S : Set (Row X))
    (two : ∀ a b c, key a = key c → key b = key c → a ≠ c → b ≠ c → a = b)
    (partner : ∀ r ∈ S, ∀ s, ∃ u ∈ S, ∃ j, (u, j) ≠ (r, s) ∧ key (u, j) = key (r, s) ∧
      pr (fam u) j = pr (fam r) s ∧ col (fam u) j ≠ col (fam r) s)
    (q25 : {r | r ∈ S ∧ fam r = 12}.ncard ≤ {r | r ∈ S ∧ fam r = 1}.ncard)
    (q47 : {r | r ∈ S ∧ fam r = 10}.ncard ≤ {r | r ∈ S ∧ fam r = 1}.ncard) : S = ∅ := by
  classical
  let N : Fin 26 → ℕ := fun f => {r | r ∈ S ∧ fam r = f}.ncard
  let sl : Fin 26 → Fin 3 → Set (Row X × Fin 3) := fun f s =>
    (fun r => (r, s)) '' {r | r ∈ S ∧ fam r = f}
  have card : ∀ f s, (sl f s).ncard = N f := fun f s =>
    Set.ncard_image_of_injective _ fun a b h => congrArg Prod.fst h
  have le := ncard_le_of_partner key two
  change N 12 ≤ N 1 at q25
  change N 10 ≤ N 1 at q47
  have mono : ∀ f s g j, (∀ g' j', pr g' j' = pr f s → col g' j' ≠ col f s → g' = g ∧ j' = j) →
      N f ≤ N g := by
    intro f s g j h
    rw [← card f s, ← card g j]
    refine le _ _ ?_
    rintro _ ⟨r, ⟨hr, rfl⟩, rfl⟩
    obtain ⟨u, hu, j', hne, hk, hp, hc⟩ := partner r hr s
    obtain ⟨e1, rfl⟩ := h _ _ hp hc
    exact ⟨(u, j'), ⟨u, ⟨hu, e1⟩, rfl⟩, hne, hk⟩
  have union : ∀ (f g : Fin 26) (s j : Fin 3), f ≠ g → (sl f s ∪ sl g j).ncard = N f + N g := by
    intro f g s j hfg
    rw [Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), card, card]
    rw [Set.disjoint_left]
    rintro _ ⟨r, ⟨-, h1⟩, rfl⟩ ⟨r', ⟨-, h2⟩, e⟩
    obtain rfl : r' = r := congrArg Prod.fst e
    exact hfg (h1.symm.trans h2)
  have into : ∀ (A : Set (Row X × Fin 3)) (g : Fin 26) (j : Fin 3),
      (∀ a ∈ A, a.1 ∈ S ∧ ∀ g' j', pr g' j' = pr (fam a.1) a.2 → col g' j' ≠ col (fam a.1) a.2 →
        g' = g ∧ j' = j) → A.ncard ≤ N g := by
    intro A g j h
    rw [← card g j]
    refine le _ _ fun a ha => ?_
    obtain ⟨hr, h'⟩ := h a ha
    obtain ⟨u, hu, j', hne, hk, hp, hc⟩ := partner a.1 hr a.2
    obtain ⟨e1, rfl⟩ := h' _ _ hp hc
    exact ⟨(u, j'), ⟨u, ⟨hu, e1⟩, rfl⟩, hne, hk⟩
  have mem : ∀ f s, ∀ a ∈ sl f s, a.1 ∈ S ∧ fam a.1 = f ∧ a.2 = s := by
    rintro f s _ ⟨r, ⟨hr, h⟩, rfl⟩
    exact ⟨hr, h, rfl⟩
  have into2 : ∀ (f f' g : Fin 26) (s s' j : Fin 3), f ≠ f' →
      (∀ g' j', pr g' j' = pr f s → col g' j' ≠ col f s → g' = g ∧ j' = j) →
      (∀ g' j', pr g' j' = pr f' s' → col g' j' ≠ col f' s' → g' = g ∧ j' = j) →
      N f + N f' ≤ N g := by
    intro f f' g s s' j hne h h'
    rw [← union f f' s s' hne]
    refine into _ g j fun a ha => ?_
    rcases ha with ha | ha
    · obtain ⟨hr, e1, e2⟩ := mem _ _ a ha
      refine ⟨hr, ?_⟩
      rw [e1, e2]
      exact h
    · obtain ⟨hr, e1, e2⟩ := mem _ _ a ha
      refine ⟨hr, ?_⟩
      rw [e1, e2]
      exact h'
  -- two tripled faces
  have a1 : N 12 ≤ N 16 := mono 12 2 16 0 (by decide)
  have a2 : N 16 ≤ N 12 := mono 16 0 12 2 (by decide)
  have a3 : N 14 ≤ N 16 := mono 14 2 16 1 (by decide)
  have a4 : N 16 ≤ N 14 := mono 16 1 14 2 (by decide)
  have b1 : N 8 ≤ N 13 := mono 8 2 13 0 (by decide)
  have b2 : N 13 ≤ N 8 := mono 13 0 8 2 (by decide)
  have b3 : N 11 ≤ N 13 := mono 11 1 13 1 (by decide)
  have b4 : N 13 ≤ N 11 := mono 13 1 11 1 (by decide)
  have b5 : N 11 ≤ N 15 := mono 11 2 15 1 (by decide)
  have b6 : N 15 ≤ N 11 := mono 15 1 11 2 (by decide)
  have b7 : N 9 ≤ N 15 := mono 9 2 15 0 (by decide)
  have b8 : N 15 ≤ N 9 := mono 15 0 9 2 (by decide)
  -- the verticals and their stars
  have v1 : N 12 ≤ N 23 := mono 12 1 23 2 (by decide)
  have v2 : N 23 ≤ N 12 := mono 23 2 12 1 (by decide)
  have v3 : N 14 ≤ N 24 := mono 14 1 24 2 (by decide)
  have v4 : N 24 ≤ N 14 := mono 24 2 14 1 (by decide)
  have v5 : N 10 ≤ N 25 := mono 10 2 25 2 (by decide)
  have v6 : N 25 ≤ N 10 := mono 25 2 10 2 (by decide)
  have s1 : N 23 ≤ N 17 := mono 23 0 17 0 (by decide)
  have s2 : N 17 ≤ N 23 := mono 17 0 23 0 (by decide)
  have s3 : N 23 ≤ N 20 := mono 23 1 20 1 (by decide)
  have s4 : N 20 ≤ N 23 := mono 20 1 23 1 (by decide)
  have s5 : N 24 ≤ N 18 := mono 24 0 18 0 (by decide)
  have s6 : N 18 ≤ N 24 := mono 18 0 24 0 (by decide)
  have s7 : N 24 ≤ N 21 := mono 24 1 21 1 (by decide)
  have s8 : N 21 ≤ N 24 := mono 21 1 24 1 (by decide)
  have s9 : N 25 ≤ N 19 := mono 25 0 19 0 (by decide)
  have s10 : N 19 ≤ N 25 := mono 19 0 25 0 (by decide)
  have s11 : N 25 ≤ N 22 := mono 25 1 22 1 (by decide)
  have s12 : N 22 ≤ N 25 := mono 22 1 25 1 (by decide)
  -- the pairs `14` and `17`
  have p14 : N 1 + N 2 + N 19 ≤ N 10 := by
    have h : (sl 1 1 ∪ sl 2 1 ∪ sl 19 2).ncard = N 1 + N 2 + N 19 := by
      rw [Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), union 1 2 1 1 (by decide), card]
      rw [Set.disjoint_left]
      rintro a (ha | ha) ha'
      all_goals
        have e1 := (mem _ _ a ha).2.1
        have e2 := (mem _ _ a ha').2.1
        exact absurd (e1.symm.trans e2) (by decide)
    rw [← h]
    refine into _ 10 0 fun a ha => ?_
    rcases ha with (ha | ha) | ha <;>
    · obtain ⟨hr, e1, e2⟩ := mem _ _ a ha
      refine ⟨hr, ?_⟩
      rw [e1, e2]
      decide
  have p17 : N 5 + N 6 + N 22 ≤ N 10 := by
    have h : (sl 5 1 ∪ sl 6 1 ∪ sl 22 2).ncard = N 5 + N 6 + N 22 := by
      rw [Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), union 5 6 1 1 (by decide), card]
      rw [Set.disjoint_left]
      rintro a (ha | ha) ha'
      all_goals
        have e1 := (mem _ _ a ha).2.1
        have e2 := (mem _ _ a ha').2.1
        exact absurd (e1.symm.trans e2) (by decide)
    rw [← h]
    refine into _ 10 1 fun a ha => ?_
    rcases ha with (ha | ha) | ha <;>
    · obtain ⟨hr, e1, e2⟩ := mem _ _ a ha
      refine ⟨hr, ?_⟩
      rw [e1, e2]
      decide
  have r1 : N 3 ≤ N 12 := mono 3 1 12 0 (by decide)
  have r2 : N 4 + N 7 ≤ N 16 := into2 4 7 16 2 0 2 (by decide) (by decide) (by decide)
  have r3 : N 15 ≤ N 5 + N 7 := by
    rw [← card 15 2, ← union 5 7 2 1 (by decide)]
    refine le _ _ ?_
    rintro _ ⟨r, ⟨hr, hf⟩, rfl⟩
    obtain ⟨u, hu, j, hne, hk, hp, hc⟩ := partner r hr 2
    rw [hf] at hp hc
    have only : ∀ g' j', pr g' j' = pr 15 2 → col g' j' ≠ col 15 2 →
        (g' = 5 ∧ j' = 2) ∨ (g' = 7 ∧ j' = 1) := by decide
    rcases only _ _ hp hc with ⟨hg, rfl⟩ | ⟨hg, rfl⟩
    · exact ⟨_, Or.inl ⟨u, ⟨hu, hg⟩, rfl⟩, hne, hk⟩
    · exact ⟨_, Or.inr ⟨u, ⟨hu, hg⟩, rfl⟩, hne, hk⟩
  have r4 : N 0 ≤ N 11 := mono 0 2 11 0 (by decide)
  have z {f : Fin 26} {k : ℕ} (h : N f ≤ k) (hk : k = 0) : N f = 0 :=
    Nat.le_zero.1 (hk ▸ h)
  have n19 : N 19 = N 10 := le_antisymm (s10.trans v6) (v5.trans s9)
  have n22 : N 22 = N 10 := le_antisymm (s12.trans v6) (v5.trans s11)
  have n1 : N 1 = 0 := by clear z; omega
  have n2 : N 2 = 0 := by clear z; omega
  have n5 : N 5 = 0 := by clear z; omega
  have n6 : N 6 = 0 := by clear z; omega
  have n12 : N 12 = 0 := z q25 n1
  have n10 : N 10 = 0 := z q47 n1
  have n16 : N 16 = 0 := z a2 n12
  have n14 : N 14 = 0 := z a3 n16
  have n3 : N 3 = 0 := z r1 n12
  have r2' : N 4 + N 7 = 0 := Nat.le_zero.1 (n16 ▸ r2)
  have n4 : N 4 = 0 := (Nat.add_eq_zero_iff.1 r2').1
  have n7 : N 7 = 0 := (Nat.add_eq_zero_iff.1 r2').2
  have n15 : N 15 = 0 := z r3 (by rw [n5, n7])
  have n11 : N 11 = 0 := z b5 n15
  have n13 : N 13 = 0 := z b4 n11
  have n8 : N 8 = 0 := z b1 n13
  have n9 : N 9 = 0 := z b7 n15
  have n0 : N 0 = 0 := z r4 n11
  have n23 : N 23 = 0 := z v2 n12
  have n24 : N 24 = 0 := z v4 n14
  have n25 : N 25 = 0 := z v6 n10
  have n17 : N 17 = 0 := z s2 n23
  have n20 : N 20 = 0 := z s4 n23
  have n18 : N 18 = 0 := z s6 n24
  have n21 : N 21 = 0 := z s8 n24
  have zero : ∀ f, N f = 0 := by
    intro f
    fin_cases f
    exacts [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18,
      n19.trans n10, n20, n21, n22.trans n10, n23, n24, n25]
  rw [Set.eq_empty_iff_forall_notMem]
  intro r hr
  have h : {r' | r' ∈ S ∧ fam r' = fam r} = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 (zero _)
  exact Set.eq_empty_iff_forall_notMem.1 h r ⟨hr, rfl⟩

end Eight

open Eight in
/-- **Eight points.** `X` are the cells, with the permutations `F` and `D` of the list; `Db`, `Dc`, `Dv` are
the permutations on the bases of the stars through `B`, the cycle stars and the verticals (any
permutations, which allows either orientation of the base). `c`, `c₂` are the trit and bit transports
between the spokes, `κ` the trit constant of a triangle, and `κ₂` the bit constants of the partnered rows
(any values). Then there are 56 rows per cell, with a cell, a trit and a bit on each side, such that every
pair `p < q` of the eight points receives every (cell, trit, bit) exactly once; on the partnered rows the
three trits and bits are of the stated shape: faces have trit differences `(u, v, v - u + κ x)`, the stars
have apex trits `(a, a + c x)`, and the bits of each row sum to `κ₂`. The free rows (cycle stars and the
first two copies of each vertical) lie on the pairs `cycPair`, `vertPair` and have apex shifts
`(a, a + c x)` and `(b, b + c₂ x)`. On the spokes, two rows with the same pair, cell and trit are both
partnered (bits are differences) or both free (bits are apex shifts), so the two kinds of class never mix.
The passage from these classes to group elements is not formalized. -/
theorem eight_points {X : Type u} [Finite X] (F D : Equiv.Perm X) (Db : Fin 6 → Equiv.Perm X)
    (Dc : Fin 6 → Equiv.Perm X) (Dv : Fin 3 × Fin 3 → Equiv.Perm X) (c κ : X → ZMod 3)
    (c₂ : X → ZMod 2) (κ₂ : Row X → ZMod 2) :
    ∃ (cell : (Row X ⊕ (Fin 6 × X) ⊕ (Fin 3 × Fin 2 × X)) × Fin 3 →
        (Fin 8 × Fin 8) × X × ZMod 3 × ZMod 2),
      Set.BijOn cell Set.univ {l | l.1.1 < l.1.2} ∧
      (∀ j x, ∃ u v : ZMod 3, ∀ s, (cell (.inl (.inl (j, x)), s)).1 = pr ⟨j.val, by omega⟩ s ∧
        (cell (.inl (.inl (j, x)), s)).2.1 = side F D s x ∧
        (cell (.inl (.inl (j, x)), s)).2.2.1 = ![u, v, v - u + κ x] s) ∧
      (∀ f k x s, (cell (.inl (.inr (.inl (f, k, x))), s)).1 = pr ⟨8 + f.val, by omega⟩ s ∧
        (cell (.inl (.inr (.inl (f, k, x))), s)).2.1 = side F D s x ∧
        (cell (.inl (.inr (.inl (f, k, x))), s)).2.2.1 = ![k, -k, k + κ x] s) ∧
      (∀ e x, ∃ a t : ZMod 3, ∀ s, (cell (.inl (.inr (.inr (.inl (e, x)))), s)).1 =
          pr ⟨17 + e.val, by omega⟩ s ∧
        (cell (.inl (.inr (.inr (.inl (e, x)))), s)).2.1 = ![x, F x, Db e x] s ∧
        (cell (.inl (.inr (.inr (.inl (e, x)))), s)).2.2.1 = ![a, a + c x, t] s) ∧
      (∀ i x, ∃ a t : ZMod 3, ∀ s, (cell (.inl (.inr (.inr (.inr (i, x)))), s)).1 =
          pr ⟨23 + i.val, by omega⟩ s ∧
        (cell (.inl (.inr (.inr (.inr (i, x)))), s)).2.1 = ![x, F x, Dv (i, 2) x] s ∧
        (cell (.inl (.inr (.inr (.inr (i, x)))), s)).2.2.1 = ![a, a + c x, t] s) ∧
      (∀ r : Row X, (cell (.inl r, 0)).2.2.2 + (cell (.inl r, 1)).2.2.2 + (cell (.inl r, 2)).2.2.2 =
        κ₂ r) ∧
      (∀ e x, (∀ s, (cell (.inr (.inl (e, x)), s)).1 = cycPair e s) ∧
        (cell (.inr (.inl (e, x)), 0)).2.1 = x ∧ (cell (.inr (.inl (e, x)), 1)).2.1 = F x ∧
        (cell (.inr (.inl (e, x)), 2)).2.1 = Dc e x ∧
        (cell (.inr (.inl (e, x)), 1)).2.2.1 = (cell (.inr (.inl (e, x)), 0)).2.2.1 + c x ∧
        (cell (.inr (.inl (e, x)), 1)).2.2.2 = (cell (.inr (.inl (e, x)), 0)).2.2.2 + c₂ x) ∧
      (∀ i n x, (∀ s, (cell (.inr (.inr (i, n, x)), s)).1 = vertPair i s) ∧
        (cell (.inr (.inr (i, n, x)), 0)).2.1 = x ∧
        (cell (.inr (.inr (i, n, x)), 1)).2.1 = F x ∧
        (cell (.inr (.inr (i, n, x)), 2)).2.1 = Dv (i, Fin.castSucc n) x ∧
        (cell (.inr (.inr (i, n, x)), 1)).2.2.1 = (cell (.inr (.inr (i, n, x)), 0)).2.2.1 + c x ∧
        (cell (.inr (.inr (i, n, x)), 1)).2.2.2 = (cell (.inr (.inr (i, n, x)), 0)).2.2.2 + c₂ x) ∧
      (∀ a b, (cell a).1.1 = 0 → (cell a).1 = (cell b).1 → (cell a).2.1 = (cell b).2.1 →
        (cell a).2.2.1 = (cell b).2.2.1 → a.1.isLeft = b.1.isLeft) := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨w, hw⟩ := exists_face_trits F D κ
  let used : Fin 6 → X → Fin 2 → ZMod 3 := fun e y i =>
    ![(w ((occ e i).1, (side F D (occ e i).2).symm y)).1,
      (w ((occ e i).1, (side F D (occ e i).2).symm y)).2,
      (w ((occ e i).1, (side F D (occ e i).2).symm y)).2 -
        (w ((occ e i).1, (side F D (occ e i).2).symm y)).1 +
        κ ((side F D (occ e i).2).symm y)] (occ e i).2
  let m : Fin 6 → X → ZMod 3 := fun e y => -(used e y 0 + used e y 1)
  -- the two spoke trits on the `U` cycle and their third value
  let ε : X → ZMod 3 := fun x => if F x = x then (if c x = 1 then 2 else 1) else 1
  have εF : ∀ x, ε (F x) = ε x := by
    intro x
    by_cases h : F x = x
    · rw [h]
    · have h' : F (F x) ≠ F x := fun e => h (F.injective e)
      simp only [ε, h, h', ite_false]
  have ε0 : ∀ x, ε x ≠ 0 := by
    intro x
    have h1 : (2 : ZMod 3) ≠ 0 := by decide
    have h2 : (1 : ZMod 3) ≠ 0 := by decide
    simp only [ε]
    split_ifs <;> assumption
  obtain ⟨d, hd⟩ : ∃ d : X → ZMod 3, ∀ y, d (F y) ≠ d y + c y - ε y := by
    have loop : ∀ y, F y = y → ∀ t : ZMod 3, t ≠ t + c y - ε y := by
      intro y hy t
      have key : ∀ t k : ZMod 3, t ≠ t + k - (if k = 1 then 2 else 1) := by decide
      simp only [ε, hy, ite_true]
      exact key t (c y)
    suffices h : ∀ s : Finset X, ∃ d : X → ZMod 3, ∀ y ∈ s, F y ∈ s → d (F y) ≠ d y + c y - ε y by
      obtain ⟨d, hd⟩ := h Finset.univ
      exact ⟨d, fun y => hd y (Finset.mem_univ _) (Finset.mem_univ _)⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert z s hz ih =>
      obtain ⟨d, hd⟩ := ih
      have avoid : ∀ p q : ZMod 3, ∃ t, t ≠ p ∧ t ≠ q := by decide
      obtain ⟨t, h1, h2⟩ := avoid (d (F.symm z) + c (F.symm z) - ε (F.symm z))
        (d (F z) - c z + ε z)
      refine ⟨Function.update d z t, fun y hy hFy => ?_⟩
      by_cases hyz : y = z
      · subst y
        by_cases hFz : F z = z
        · rw [hFz, Function.update_self]
          exact loop z hFz t
        · rw [Function.update_self, Function.update_of_ne hFz]
          intro e
          apply h2
          rw [e]
          ring
      · have hys : y ∈ s := (Finset.mem_insert.1 hy).resolve_left hyz
        rw [Function.update_of_ne hyz]
        by_cases hFy' : F y = z
        · rw [hFy', Function.update_self]
          have : y = F.symm z := by rw [← hFy', F.symm_apply_apply]
          rw [this]
          exact h1
        · rw [Function.update_of_ne hFy']
          exact hd y hys ((Finset.mem_insert.1 hFy).resolve_left hFy')
  let nat : Fin 3 → ZMod 3 := ![0, 1, 2]
  let σ : ZMod 3 → X → ZMod 3 := fun i x => d x + ε x * i
  let Fs : ZMod 3 → X → ZMod 3 := fun i x => σ i (F.symm x) + c (F.symm x)
  let t : ZMod 3 → X → ZMod 3 := fun i x => -(σ i x + Fs (i - 1) x)
  have distinct : ∀ i x, σ i x ≠ Fs (i - 1) x := by
    intro i x h
    have e : ε (F.symm x) = ε x := by
      conv_rhs => rw [← F.apply_symm_apply x, εF]
    apply hd (F.symm x)
    rw [F.apply_symm_apply, e]
    simp only [Fs, σ, e] at h
    linear_combination h
  have three : ∀ i x τ, τ = σ i x ∨ τ = Fs (i - 1) x ∨ τ = t i x := by
    intro i x τ
    have key : ∀ p q τ : ZMod 3, p ≠ q → τ = p ∨ τ = q ∨ τ = -(p + q) := by decide
    exact key _ _ τ (distinct i x)
  -- the third values run through all trits
  have tform : ∀ i x, t i x = -(d x + (d (F.symm x) + c (F.symm x)) - ε x) + ε x * i := by
    intro i x
    have e : ε (F.symm x) = ε x := by
      conv_rhs => rw [← F.apply_symm_apply x, εF]
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp only [t, Fs, σ, e]
    linear_combination (-(ε x * i)) * h3
  have tinj : ∀ x, Function.Injective fun i => t i x := by
    intro x i j h
    simp only [tform] at h
    have key : ∀ a e i j : ZMod 3, e ≠ 0 → a + e * i = a + e * j → i = j := by decide
    exact key _ _ _ _ (ε0 x) h
  have nat_surj : ∀ i : ZMod 3, ∃ k : Fin 3, nat k = i := by decide
  have nat_inj : ∀ i j : Fin 3, nat i = nat j → i = j := by decide
  have tsurj : ∀ x τ, ∃ k : Fin 3, t (nat k) x = τ := by
    intro x τ
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective (tinj x) τ
    obtain ⟨k, rfl⟩ := nat_surj i
    exact ⟨k, hi⟩
  -- the trit on the vertical base of the partnered copy
  let v24 : X → ZMod 3 := fun x =>
    (w (1, D.symm x)).2 - (w (1, D.symm x)).1 + κ (D.symm x)
  let v14 : X → ZMod 3 := fun x => (w (1, F.symm x)).2
  let w3 : Fin 3 → X → ZMod 3 := fun i y =>
    ![-v24 (F.symm y), 0, v14 (D.symm y) + κ (D.symm y)] i
  -- the partnered slots
  let ce : Row X → Fin 3 → X := fun r s => match r with
    | .inl (_, x) => side F D s x
    | .inr (.inl (_, _, x)) => side F D s x
    | .inr (.inr (.inl (e, x))) => ![x, F x, Db e x] s
    | .inr (.inr (.inr (i, x))) => ![x, F x, Dv (i, 2) x] s
  let tr : Row X → Fin 3 → ZMod 3 := fun r s => match r with
    | .inl (j, x) =>
      ![(w (⟨j.val % 4, by omega⟩, x)).1, (w (⟨j.val % 4, by omega⟩, x)).2,
        (w (⟨j.val % 4, by omega⟩, x)).2 - (w (⟨j.val % 4, by omega⟩, x)).1 + κ x] s
    | .inr (.inl (_, k, x)) => ![k, -k, k + κ x] s
    | .inr (.inr (.inl (e, x))) =>
      ![t (nat ⟨e.val % 3, by omega⟩) x, t (nat ⟨e.val % 3, by omega⟩) x + c x,
        m (![0, 2, 3] ⟨e.val % 3, by omega⟩) (Db e x)] s
    | .inr (.inr (.inr (i, x))) => ![t (nat i) x, t (nat i) x + c x, w3 i (Dv (i, 2) x)] s
  let key : Row X × Fin 3 → (Fin 8 × Fin 8) × X × ZMod 3 :=
    fun a => (pr (fam a.1) a.2, ce a.1 a.2, tr a.1 a.2)
  -- one slot of a family determines its row
  have same : ∀ (r r' : Row X) (s : Fin 3), fam r = fam r' → ce r s = ce r' s →
      tr r s = tr r' s → r = r' := by
    have inj : ∀ (s : Fin 3) (x y : X), ![x, F x, D x] s = ![y, F y, D y] s → x = y := by
      intro s x y h
      fin_cases s
      exacts [h, F.injective h, D.injective h]
    have injs : ∀ (s : Fin 3) (x y : X), side F D s x = side F D s y → x = y :=
      fun s x y h => (side F D s).injective h
    have injd : ∀ (G : Equiv.Perm X) (s : Fin 3) (x y : X),
        ![x, F x, G x] s = ![y, F y, G y] s → x = y := by
      intro G s x y h
      fin_cases s
      exacts [h, F.injective h, G.injective h]
    rintro (⟨j, x⟩ | ⟨f, k, x⟩ | ⟨e, x⟩ | ⟨i, x⟩) (⟨j', x'⟩ | ⟨f', k', x'⟩ | ⟨e', x'⟩ | ⟨i', x'⟩) s hf
      hc ht <;> simp only [fam, Fin.mk.injEq] at hf <;> try omega
    · obtain rfl : j = j' := Fin.ext hf
      rw [injs s x x' hc]
    · obtain rfl : f = f' := Fin.ext (by omega)
      obtain rfl := injs s x x' hc
      have : k = k' := by
        fin_cases s
        exacts [ht, neg_injective ht, add_right_cancel ht]
      rw [this]
    · obtain rfl : e = e' := Fin.ext (by omega)
      rw [injd (Db e) s x x' hc]
    · obtain rfl : i = i' := Fin.ext (by omega)
      rw [injd (Dv (i, 2)) s x x' hc]
  have hocc : ∀ (j : Fin 4) (s : Fin 3), ∃ i, occ (edge j s) i = (j, s) := by decide
  have face_pr : ∀ (j : Fin 8) (s : Fin 3), pr ⟨j.val, by omega⟩ s =
      tp ⟨j.val / 4, by omega⟩ (edge ⟨j.val % 4, by omega⟩ s) := by decide
  have tp_inj : ∀ a e a' e', tp a e = tp a' e' → a = a' ∧ e = e' := by decide
  have star_pr : ∀ e : Fin 6, pr ⟨17 + e.val, by omega⟩ 2 =
      tp ⟨e.val / 3, by omega⟩ (![0, 2, 3] ⟨e.val % 3, by omega⟩) := by decide
  have m_ne : ∀ e y i, m e y ≠ used e y i := by
    intro e y i
    have hne : used e y 0 ≠ used e y 1 := by
      have h1 : ∀ e i, edge (occ e i).1 (occ e i).2 = e := by decide
      have h2 : ∀ e, occ e 0 ≠ occ e 1 := by decide
      refine hw _ _ _ _ ((h1 e 0).trans (h1 e 1).symm)
        (((side F D _).apply_symm_apply y).trans ((side F D _).apply_symm_apply y).symm) fun h => ?_
      rw [Prod.mk.injEq] at h
      exact h2 e (Prod.ext (congrArg Prod.fst h.1 :) h.2)
    have key : ∀ p q : ZMod 3, p ≠ q → -(p + q) ≠ p ∧ -(p + q) ≠ q := by decide
    fin_cases i
    exacts [(key _ _ hne).1, (key _ _ hne).2]
  have face_used : ∀ (j : Fin 8) (s : Fin 3) (x : X), ∃ i,
      tr (.inl (j, x)) s = used (edge ⟨j.val % 4, by omega⟩ s) (side F D s x) i := by
    intro j s x
    obtain ⟨i, hi⟩ := hocc ⟨j.val % 4, by omega⟩ s
    refine ⟨i, ?_⟩
    simp only [tr, used, hi, Equiv.symm_apply_apply]
  have face_star : ∀ (j : Fin 8) (s : Fin 3) (x : X) (e : Fin 6) (x' : X),
      pr ⟨j.val, by omega⟩ s = pr ⟨17 + e.val, by omega⟩ 2 → side F D s x = Db e x' →
      tr (.inl (j, x)) s ≠ m (![0, 2, 3] ⟨e.val % 3, by omega⟩) (Db e x') := by
    intro j s x e x' hp hc h
    rw [face_pr, star_pr] at hp
    obtain ⟨i, hi⟩ := face_used j s x
    rw [(tp_inj _ _ _ _ hp).2, hc] at hi
    exact m_ne _ _ i (h.symm.trans hi)
  -- partners have different colours
  have colour : ∀ a b : Row X × Fin 3, key a = key b → col (fam a.1) a.2 = col (fam b.1) b.2 →
      a = b := by
    rintro ⟨r, s⟩ ⟨r', s'⟩ hk hcol
    simp only [key, Prod.mk.injEq] at hk
    obtain ⟨hp, hc, ht⟩ := hk
    rcases col_cases _ _ _ _ hp hcol with ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, rfl⟩ |
      ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, h4, rfl, rfl⟩ | ⟨h1, h2, h3, h4, rfl, rfl⟩
    · rw [same r r' s h1 hc ht]
    all_goals
      rcases r with ⟨j, x⟩ | ⟨f, k, x⟩ | ⟨e, x⟩ | ⟨i, x⟩ <;> simp only [fam] at h1 h2 <;>
        try omega
    all_goals
      rcases r' with ⟨j', x'⟩ | ⟨f', k', x'⟩ | ⟨e', x'⟩ | ⟨i', x'⟩ <;>
        (try simp only [fam] at h4) <;> simp only [fam] at h1 h2 h3 <;> try omega
    · -- two faces
      exfalso
      change pr ⟨j.val, by omega⟩ s = pr ⟨j'.val, by omega⟩ s' at hp
      rw [face_pr, face_pr] at hp
      obtain ⟨ha, he⟩ := tp_inj _ _ _ _ hp
      have ha' : j.val / 4 = j'.val / 4 := congrArg Fin.val ha
      refine hw (⟨j.val % 4, by omega⟩, x) (⟨j'.val % 4, by omega⟩, x') s s' he hc (fun h => h3 ?_) ht
      rw [Prod.mk.injEq, Prod.mk.injEq] at h
      have : j.val % 4 = j'.val % 4 := congrArg Fin.val h.1.1
      exact Fin.ext (show j.val = j'.val by omega)
    · exact (face_star j s x e' x' hp hc ht).elim
    · exact (face_star j' s' x' e x hp.symm hc.symm ht.symm).elim
    · change F x = F x' at hc
      obtain rfl := F.injective hc
      change t (nat ⟨e.val % 3, _⟩) x + c x = t (nat ⟨e'.val % 3, _⟩) x + c x at ht
      have := nat_inj _ _ (tinj x (add_right_cancel ht))
      simp only [Fin.mk.injEq] at this
      obtain rfl : e = e' := Fin.ext (by omega)
      rfl
    · change x = x' at hc
      subst hc
      change t (nat ⟨e.val % 3, _⟩) x = t (nat ⟨e'.val % 3, _⟩) x at ht
      have := nat_inj _ _ (tinj x ht)
      simp only [Fin.mk.injEq] at this
      obtain rfl : e = e' := Fin.ext (by omega)
      rfl
  have two : ∀ a b z, key a = key z → key b = key z → a ≠ z → b ≠ z → a = b := by
    intro a b z ha hb haz hbz
    have h1 : col (fam a.1) a.2 ≠ col (fam z.1) z.2 := fun h => haz (colour a z ha h)
    have h2 : col (fam b.1) b.2 ≠ col (fam z.1) z.2 := fun h => hbz (colour b z hb h)
    refine colour a b (ha.trans hb.symm) ?_
    revert h1 h2
    generalize col (fam a.1) a.2 = p
    generalize col (fam b.1) b.2 = q
    generalize col (fam z.1) z.2 = o
    revert p q o
    decide
  -- every partnered row is joined to a free one
  have loose : ∀ S : Set (Row X), (∀ v ∈ S, ∀ i, ∃ u ∈ S, ∃ j, (u, j) ≠ (v, i) ∧
      key (u, j) = key (v, i)) → S = ∅ := by
    intro S hS
    have le := ncard_le_of_partner key two
    have partner : ∀ r ∈ S, ∀ s, ∃ u ∈ S, ∃ j, (u, j) ≠ (r, s) ∧ key (u, j) = key (r, s) ∧
        pr (fam u) j = pr (fam r) s ∧ col (fam u) j ≠ col (fam r) s := by
      intro r hr s
      obtain ⟨u, hu, j, hne, hk⟩ := hS r hr s
      exact ⟨u, hu, j, hne, hk, congrArg Prod.fst hk, fun h => hne (colour _ _ hk h)⟩
    have card : ∀ (f : Fin 26) (s : Fin 3),
        ((fun r => (r, s)) '' {r | r ∈ S ∧ fam r = f}).ncard = {r | r ∈ S ∧ fam r = f}.ncard :=
      fun f s => Set.ncard_image_of_injective _ fun a b h => congrArg Prod.fst h
    -- the two chosen orders
    have force : ∀ (f : Fin 26) (s j : Fin 3) (g : Row X → X),
        (∀ r ∈ S, fam r = f → tr r s = tr (.inl (1, g r)) j ∧
          ce r s = ce (.inl (1, g r)) j ∧ pr (fam r) s = pr 1 j ∧ col (fam r) s ≠ col 1 j) →
        {r | r ∈ S ∧ fam r = f}.ncard ≤ {r | r ∈ S ∧ fam r = 1}.ncard := by
      intro f s j g h
      rw [← card f s, ← card 1 j]
      refine le _ _ ?_
      rintro _ ⟨r, ⟨hr, hf⟩, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := h r hr hf
      obtain ⟨u, hu, j', hne, hk, hp, hc⟩ := partner r hr s
      have hk' : key (.inl (1, g r), j) = key (r, s) := Prod.ext h3.symm (Prod.ext h2.symm h1.symm)
      have hne' : ((.inl (1, g r), j) : Row X × Fin 3) ≠ (r, s) := by
        intro e
        rw [Prod.mk.injEq] at e
        exact h4 (by rw [← e.1, e.2]; rfl)
      have e := two (u, j') (.inl (1, g r), j) (r, s) hk hk' hne hne'
      rw [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      exact ⟨_, ⟨_, ⟨e1 ▸ hu, rfl⟩, rfl⟩, hne', hk'⟩
    have q25 : {r | r ∈ S ∧ fam r = 12}.ncard ≤ {r | r ∈ S ∧ fam r = 1}.ncard := by
      refine force 12 0 2 (fun r => D.symm (ce r 0)) fun r hr hf => ?_
      rcases r with ⟨j, x⟩ | ⟨f, k, x⟩ | ⟨e, x⟩ | ⟨i, x⟩
      · have := congrArg Fin.val hf
        change j.val = 12 at this
        omega
      · obtain rfl : f = 4 := by
          have := congrArg Fin.val hf
          change 8 + f.val = 12 at this
          exact Fin.ext (show f.val = 4 by omega)
        have hk : k = v24 x := by
          obtain ⟨u, hu, j, -, hk, hp, hc⟩ := partner _ hr 1
          have only : ∀ g' j', pr g' j' = pr 12 1 → col g' j' ≠ col 12 1 → g' = 23 ∧ j' = 2 := by
            decide
          obtain ⟨hg, rfl⟩ := only _ _ hp hc
          rcases u with ⟨j', x'⟩ | ⟨f', k', x'⟩ | ⟨e', x'⟩ | ⟨i', x'⟩ <;>
            have hg' := congrArg Fin.val hg <;> simp only [fam] at hg' <;> try omega
          obtain rfl : i' = 0 := Fin.ext (show i'.val = 0 by
            change 23 + i'.val = 23 at hg'
            omega)
          have hce : Dv (0, 2) x' = F x := congrArg (fun z => z.2.1) hk
          have htr : w3 0 (Dv (0, 2) x') = -k := congrArg (fun z => z.2.2) hk
          rw [hce] at htr
          change -v24 (F.symm (F x)) = -k at htr
          rw [F.symm_apply_apply] at htr
          exact (neg_injective htr).symm
        refine ⟨hk, (D.apply_symm_apply _).symm, ?_, ?_⟩
        · change pr 12 0 = pr 1 2
          decide
        · change col 12 0 ≠ col 1 2
          decide
      · have := congrArg Fin.val hf
        change 17 + e.val = 12 at this
        omega
      · have := congrArg Fin.val hf
        change 23 + i.val = 12 at this
        omega
    have q47 : {r | r ∈ S ∧ fam r = 10}.ncard ≤ {r | r ∈ S ∧ fam r = 1}.ncard := by
      refine force 10 0 1 (fun r => F.symm (ce r 0)) fun r hr hf => ?_
      rcases r with ⟨j, x⟩ | ⟨f, k, x⟩ | ⟨e, x⟩ | ⟨i, x⟩
      · have := congrArg Fin.val hf
        change j.val = 10 at this
        omega
      · obtain rfl : f = 2 := by
          have := congrArg Fin.val hf
          change 8 + f.val = 10 at this
          exact Fin.ext (show f.val = 2 by omega)
        have hk : k = v14 x := by
          obtain ⟨u, hu, j, -, hk, hp, hc⟩ := partner _ hr 2
          have only : ∀ g' j', pr g' j' = pr 10 2 → col g' j' ≠ col 10 2 → g' = 25 ∧ j' = 2 := by
            decide
          obtain ⟨hg, rfl⟩ := only _ _ hp hc
          rcases u with ⟨j', x'⟩ | ⟨f', k', x'⟩ | ⟨e', x'⟩ | ⟨i', x'⟩ <;>
            have hg' := congrArg Fin.val hg <;> simp only [fam] at hg' <;> try omega
          obtain rfl : i' = 2 := Fin.ext (show i'.val = 2 by
            change 23 + i'.val = 25 at hg'
            omega)
          have hce : Dv (2, 2) x' = D x := congrArg (fun z => z.2.1) hk
          have htr : w3 2 (Dv (2, 2) x') = k + κ x := congrArg (fun z => z.2.2) hk
          rw [hce] at htr
          change v14 (D.symm (D x)) + κ (D.symm (D x)) = k + κ x at htr
          rw [D.symm_apply_apply] at htr
          exact (add_right_cancel htr).symm
        refine ⟨hk, (F.apply_symm_apply _).symm, ?_, ?_⟩
        · change pr 10 0 = pr 1 1
          decide
        · change col 10 0 ≠ col 1 1
          decide
      · have := congrArg Fin.val hf
        change 17 + e.val = 10 at this
        omega
      · have := congrArg Fin.val hf
        change 23 + i.val = 10 at this
        omega
    exact closed_eq_empty key S two partner q25 q47
  obtain ⟨y, hy, hopp⟩ := exists_bits key κ₂ two loose
  -- the tripled slot with a prescribed cell and trit
  let tk : Fin 3 → X → ZMod 3 → ZMod 3 := fun s z τ => ![τ, -τ, τ - κ ((side F D s).symm z)] s
  let T : Fin 9 × Fin 3 → X → ZMod 3 → Row X × Fin 3 := fun a z τ =>
    (.inr (.inl (a.1, tk a.2 z τ, (side F D a.2).symm z)), a.2)
  have hT : ∀ a z τ, key (T a z τ) = (pr ⟨8 + a.1.val, by omega⟩ a.2, z, τ) := by
    intro a z τ
    refine Prod.ext rfl (Prod.ext ((side F D a.2).apply_symm_apply z) ?_)
    obtain ⟨f, s⟩ := a
    change ![tk s z τ, -tk s z τ, tk s z τ + κ ((side F D s).symm z)] s = τ
    fin_cases s
    · rfl
    · exact neg_neg τ
    · exact sub_add_cancel τ _
  -- the free rows
  let ct : Fin 6 → Fin 2 := fun e => ![0, 0, 0, 1, 1, 1] e
  let cedge : Fin 6 → Fin 6 := fun e => ![4, 1, 5, 4, 1, 5] e
  let cpr : Fin 6 → Fin 3 → Fin 8 × Fin 8 := cycPair
  let ca : Fin 6 → X → ZMod 3 := fun e x =>
    ![σ 0 x, σ 1 x, σ 2 x, Fs 0 x, Fs 1 x, Fs 2 x] e
  let cb : Fin 6 → X → ZMod 2 := fun e x =>
    ![0, 0, 0, c₂ (F.symm x), c₂ (F.symm x), c₂ (F.symm x)] e
  let cyc : Fin 6 → X → Fin 3 → (Fin 8 × Fin 8) × X × ZMod 3 × ZMod 2 := fun e x s =>
    (cpr e s, ![x, F x, Dc e x] s, ![ca e x, ca e x + c x, m (cedge e) (Dc e x)] s,
      ![cb e x, cb e x + c₂ x,
        y (T (tslot (ct e) (cedge e)) (Dc e x) (m (cedge e) (Dc e x))) + 1] s)
  let va : Fin 3 → Fin 2 → X → ZMod 3 := fun i n x => ![σ (nat i) x, Fs (nat i - 1) x] n
  let vb : Fin 2 → X → ZMod 2 := fun n x => ![1, c₂ (F.symm x) + 1] n
  let vt : Fin 3 → Fin 2 → X → ZMod 3 := fun i n z => w3 i z + ![1, 2] n
  let vpr : Fin 3 → Fin 3 → Fin 8 × Fin 8 := vertPair
  let ver : Fin 3 → Fin 2 → X → Fin 3 → (Fin 8 × Fin 8) × X × ZMod 3 × ZMod 2 := fun i n x s =>
    (vpr i s, ![x, F x, Dv (i, Fin.castSucc n) x] s,
      ![va i n x, va i n x + c x, vt i n (Dv (i, Fin.castSucc n) x)] s,
      ![vb n x, vb n x + c₂ x,
        y (T (vslot i) (Dv (i, Fin.castSucc n) x) (vt i n (Dv (i, Fin.castSucc n) x))) + 1] s)
  let cl : (Row X ⊕ (Fin 6 × X) ⊕ (Fin 3 × Fin 2 × X)) × Fin 3 →
      (Fin 8 × Fin 8) × X × ZMod 3 × ZMod 2 := fun a => match a.1 with
    | .inl r => ((key (r, a.2)).1, (key (r, a.2)).2.1, (key (r, a.2)).2.2, y (r, a.2))
    | .inr (.inl (e, x)) => cyc e x a.2
    | .inr (.inr (i, n, x)) => ver i n x a.2
  have ordinary : ∀ (r : Row X) (s : Fin 3) (p : Fin 8 × Fin 8) (z : X) (τ : ZMod 3) (β : ZMod 2),
      key (r, s) = (p, z, τ) → y (r, s) = β → ∃ a, cl a = (p, z, τ, β) := by
    intro r s p z τ β hk hb
    refine ⟨(.inl r, s), ?_⟩
    change ((key (r, s)).1, (key (r, s)).2.1, (key (r, s)).2.2, y (r, s)) = _
    rw [hk, hb]
  have bits : ∀ p q : ZMod 2, q ≠ p → q = p + 1 := by decide
  have pairup : ∀ (a b : Row X × Fin 3) (p : Fin 8 × Fin 8) (z : X) (τ : ZMod 3) (β : ZMod 2),
      key a = (p, z, τ) → key b = (p, z, τ) → a ≠ b → ∃ l, cl l = (p, z, τ, β) := by
    intro a b p z τ β ha hb hne
    by_cases h : y a = β
    · exact ordinary a.1 a.2 p z τ β ha h
    · refine ordinary b.1 b.2 p z τ β hb ?_
      change y b = β
      rw [hopp a b (ha.trans hb.symm) hne]
      exact (bits _ _ fun e => h e.symm).symm
  have surj : ∀ (p q : Fin 8), p < q → ∀ (z : X) (τ : ZMod 3) (β : ZMod 2),
      ∃ a, cl a = ((p, q), z, τ, β) := by
    intro p q hpq z τ β
    -- a tripled slot and a free row with the same cell and trit
    have free : ∀ (a : Fin 9 × Fin 3) (pq : Fin 8 × Fin 8),
        pr ⟨8 + a.1.val, by omega⟩ a.2 = pq →
        (∃ l, cl l = (pq, z, τ, y (T a z τ) + 1)) → ∃ l, cl l = (pq, z, τ, β) := by
      intro a pq ha h
      by_cases hb : y (T a z τ) = β
      · exact ordinary _ _ pq z τ β ((hT a z τ).trans (by rw [ha])) hb
      · rw [← show y (T a z τ) + 1 = β from (bits _ _ fun e => hb e.symm).symm]
        exact h
    by_cases hp : p = 0
    · subst hp
      rcases spoke_pairs 0 q hpq rfl with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · obtain ⟨k, hk⟩ := tsurj z τ
        obtain ⟨k', hk'⟩ := tsurj (F.symm z) (τ - c (F.symm z))
        have hm : ∀ k : Fin 3, (⟨(3 + k.val) % 3, by omega⟩ : Fin 3) = k ∧
            (⟨k.val % 3, by omega⟩ : Fin 3) = k := by decide
        have hp1 : ∀ k : Fin 3, pr ⟨17 + (3 + k.val), by omega⟩ 0 = (0, 1) ∧
            pr ⟨17 + k.val, by omega⟩ 1 = (0, 1) := by decide
        refine pairup (.inr (.inr (.inl (⟨3 + k.val, by omega⟩, z))), 0)
          (.inr (.inr (.inl (⟨k'.val, by omega⟩, F.symm z))), 1) (0, 1) z τ β ?_ ?_ (by simp)
        · refine Prod.ext (hp1 k).1 (Prod.ext rfl ?_)
          change t (nat ⟨(3 + k.val) % 3, _⟩) z = τ
          rw [(hm k).1, hk]
        · refine Prod.ext (hp1 k').2 (Prod.ext (F.apply_symm_apply z) ?_)
          change t (nat ⟨k'.val % 3, _⟩) (F.symm z) + c (F.symm z) = τ
          rw [(hm k').2, hk', sub_add_cancel]
      · -- the spokes to `U`
        have next : ∀ i : Fin 3, ∃ j : Fin 3, nat j = nat i - 1 := by decide
        rcases three (nat i) z τ with rfl | rfl | rfl
        · have h0 : (β = 0) ∨ β = 1 := by
            have : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
            exact this β
          rcases h0 with rfl | rfl
          · refine ⟨(.inr (.inl (⟨i.val, by omega⟩, z)), 0), ?_⟩
            fin_cases i <;> rfl
          · refine ⟨(.inr (.inr (i, 0, z)), 0), ?_⟩
            fin_cases i <;> rfl
        · obtain ⟨j, hj⟩ := next i
          have h0 : β = c₂ (F.symm z) ∨ β = c₂ (F.symm z) + 1 := by
            have : ∀ a b : ZMod 2, b = a ∨ b = a + 1 := by decide
            exact this _ β
          rcases h0 with rfl | rfl
          · have hc : ∀ i j : Fin 3, nat j = nat i - 1 →
                cpr ⟨j.val, by omega⟩ 1 = (0, ⟨2 + i.val, by omega⟩) := by
              intro i j hj
              fin_cases i <;> fin_cases j <;>
                first | rfl | (revert hj; simp [nat]; done) |
                  (revert hj; simp [nat]; decide)
            have ha : ∀ j : Fin 3, ∀ x, ca ⟨j.val, by omega⟩ x = σ (nat j) x ∧
                cb ⟨j.val, by omega⟩ x = 0 := by
              intro j x
              fin_cases j <;> exact ⟨rfl, rfl⟩
            refine ⟨(.inr (.inl (⟨j.val, by omega⟩, F.symm z)), 1), ?_⟩
            refine Prod.ext (hc i j hj) (Prod.ext (F.apply_symm_apply z) (Prod.ext ?_ ?_))
            · change ca ⟨j.val, _⟩ (F.symm z) + c (F.symm z) = Fs (nat i - 1) z
              rw [(ha j _).1, hj]
            · change cb ⟨j.val, _⟩ (F.symm z) + c₂ (F.symm z) = c₂ (F.symm z)
              rw [(ha j _).2, zero_add]
          · refine ⟨(.inr (.inr (i, 1, z)), 0), ?_⟩
            fin_cases i <;> rfl
        · have hp1 : ∀ i : Fin 3, pr ⟨17 + i.val, by omega⟩ 0 = (0, ⟨2 + i.val, by omega⟩) ∧
              pr ⟨23 + i.val, by omega⟩ 0 = (0, ⟨2 + i.val, by omega⟩) := by
            intro i
            fin_cases i <;> exact ⟨rfl, rfl⟩
          have hm : ∀ k : Fin 3, (⟨k.val % 3, by omega⟩ : Fin 3) = k := fun k =>
            Fin.ext (Nat.mod_eq_of_lt k.isLt)
          refine pairup (.inr (.inr (.inl (⟨i.val, by omega⟩, z))), 0)
            (.inr (.inr (.inr (i, z))), 0) (0, ⟨2 + i.val, by omega⟩) z _ β ?_ ?_ (by simp)
          · refine Prod.ext (hp1 i).1 (Prod.ext rfl ?_)
            change t (nat ⟨i.val % 3, _⟩) z = _
            rw [hm]
          · exact Prod.ext (hp1 i).2 rfl
      · -- the spokes to `V`
        have next : ∀ i : Fin 3, ∃ j : Fin 3, nat j = nat i - 1 := by decide
        obtain ⟨x, rfl⟩ := F.surjective z
        have shift : ∀ τ, τ = σ (nat i) x + c x ∨ τ = Fs (nat i - 1) x + c x ∨
            τ = t (nat i) x + c x := by
          intro τ
          rcases three (nat i) x (τ - c x) with h | h | h <;> rw [← h, sub_add_cancel]
          exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
        rcases shift τ with rfl | rfl | rfl
        · have h0 : β = c₂ x ∨ β = c₂ x + 1 := by
            have : ∀ a b : ZMod 2, b = a ∨ b = a + 1 := by decide
            exact this _ β
          rcases h0 with rfl | rfl
          · have hc : ∀ i : Fin 3, cpr ⟨3 + i.val, by omega⟩ 0 = (0, ⟨5 + i.val, by omega⟩) := by
              intro i
              fin_cases i <;> rfl
            have ha : ∀ x, ca ⟨3 + i.val, by omega⟩ x = Fs (nat i) x ∧
                cb ⟨3 + i.val, by omega⟩ x = c₂ (F.symm x) := by
              intro x
              fin_cases i <;> exact ⟨rfl, rfl⟩
            refine ⟨(.inr (.inl (⟨3 + i.val, by omega⟩, F x)), 0), ?_⟩
            refine Prod.ext (hc i) (Prod.ext rfl (Prod.ext ?_ ?_))
            · change ca ⟨3 + i.val, _⟩ (F x) = _
              rw [(ha _).1]
              simp only [Fs, F.symm_apply_apply]
            · change cb ⟨3 + i.val, _⟩ (F x) = _
              rw [(ha _).2, F.symm_apply_apply]
          · refine ⟨(.inr (.inr (i, 0, x)), 1), ?_⟩
            have e : ∀ b : ZMod 2, 1 + b = b + 1 := fun b => add_comm _ _
            refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (e _)))
            fin_cases i <;> rfl
        · obtain ⟨j, hj⟩ := next i
          have h0 : β = c₂ (F.symm x) + c₂ x ∨ β = c₂ (F.symm x) + 1 + c₂ x := by
            have : ∀ a b d : ZMod 2, d = a + b ∨ d = a + 1 + b := by decide
            exact this _ _ β
          rcases h0 with rfl | rfl
          · have hc : ∀ i j : Fin 3, nat j = nat i - 1 →
                cpr ⟨3 + j.val, by omega⟩ 1 = (0, ⟨5 + i.val, by omega⟩) := by
              intro i j hj
              fin_cases i <;> fin_cases j <;>
                first | rfl | (revert hj; simp [nat]; done) |
                  (revert hj; simp [nat]; decide)
            have ha : ∀ j : Fin 3, ∀ x, ca ⟨3 + j.val, by omega⟩ x = Fs (nat j) x ∧
                cb ⟨3 + j.val, by omega⟩ x = c₂ (F.symm x) := by
              intro j x
              fin_cases j <;> exact ⟨rfl, rfl⟩
            refine ⟨(.inr (.inl (⟨3 + j.val, by omega⟩, x)), 1), ?_⟩
            refine Prod.ext (hc i j hj) (Prod.ext rfl (Prod.ext ?_ ?_))
            · change ca ⟨3 + j.val, _⟩ x + c x = _
              rw [(ha j _).1, hj]
            · change cb ⟨3 + j.val, _⟩ x + c₂ x = _
              rw [(ha j _).2]
          · refine ⟨(.inr (.inr (i, 1, x)), 1), ?_⟩
            refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl rfl))
            fin_cases i <;> rfl
        · have hp1 : ∀ i : Fin 3, pr ⟨17 + (3 + i.val), by omega⟩ 1 = (0, ⟨5 + i.val, by omega⟩) ∧
              pr ⟨23 + i.val, by omega⟩ 1 = (0, ⟨5 + i.val, by omega⟩) := by
            intro i
            fin_cases i <;> exact ⟨rfl, rfl⟩
          have hm : ∀ k : Fin 3, (⟨(3 + k.val) % 3, by omega⟩ : Fin 3) = k := fun k =>
            Fin.ext (show (3 + k.val) % 3 = k.val by omega)
          refine pairup (.inr (.inr (.inl (⟨3 + i.val, by omega⟩, x))), 1)
            (.inr (.inr (.inr (i, x))), 1) (0, ⟨5 + i.val, by omega⟩) (F x) _ β ?_ ?_ (by simp)
          · refine Prod.ext (hp1 i).1 (Prod.ext rfl ?_)
            change t (nat ⟨(3 + i.val) % 3, _⟩) x + c x = _
            rw [hm]
          · exact Prod.ext (hp1 i).2 rfl
    · rcases finite_pairs p q hpq hp with ⟨a, e, h⟩ | ⟨i, h⟩ | ⟨n, h1, h2, h3⟩
      · have hsl : pr ⟨8 + (tslot a e).1.val, by omega⟩ (tslot a e).2 = (p, q) :=
          (tslot_pr a e).trans h
        have tri := (hT (tslot a e) z τ).trans (by rw [hsl])
        have key3 : ∀ u v τ : ZMod 3, u ≠ v → τ = u ∨ τ = v ∨ τ = -(u + v) := by decide
        have hne : used e z 0 ≠ used e z 1 := by
          have h1 : ∀ e i, edge (occ e i).1 (occ e i).2 = e := by decide
          have h2 : ∀ e, occ e 0 ≠ occ e 1 := by decide
          refine hw _ _ _ _ ((h1 e 0).trans (h1 e 1).symm)
            (((side F D _).apply_symm_apply z).trans ((side F D _).apply_symm_apply z).symm)
            fun h => ?_
          rw [Prod.mk.injEq] at h
          exact h2 e (Prod.ext (congrArg Prod.fst h.1 :) h.2)
        have face : ∀ i, τ = used e z i → ∃ l, cl l = ((p, q), z, τ, β) := by
          intro i hτ
          have hj : ∀ (a : Fin 2) (e : Fin 6) (i : Fin 2),
              pr ⟨4 * a.val + (occ e i).1.val, by omega⟩ (occ e i).2 = tp a e ∧
              (4 * a.val + (occ e i).1.val) % 4 = (occ e i).1.val ∧
              4 * a.val + (occ e i).1.val < 8 := by
            intro a e i
            fin_cases a <;> fin_cases e <;> fin_cases i <;>
              exact ⟨rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
          let j : Fin 8 := ⟨4 * a.val + (occ e i).1.val, (hj a e i).2.2⟩
          have hj4 : (⟨j.val % 4, by omega⟩ : Fin 4) = (occ e i).1 := Fin.ext (hj a e i).2.1
          let x := (side F D (occ e i).2).symm z
          refine pairup (.inl (j, x), (occ e i).2) (T (tslot a e) z τ) (p, q) z τ β ?_ tri
            (by simp [T])
          refine Prod.ext ((hj a e i).1.trans h) (Prod.ext
            ((side F D _).apply_symm_apply z) ?_)
          rw [hτ]
          simp only [key, tr, used, hj4, x]
        rcases key3 _ _ τ hne with h' | h' | h'
        · exact face 0 h'
        · exact face 1 h'
        · have hm : τ = m e z := h'
          -- the missing trit: a star base
          have cyc_or : ∀ (a : Fin 2) (e : Fin 6),
              (∃ k : Fin 6, ct k = a ∧ cedge k = e ∧ cpr k 2 = tp a e) ∨
              ∃ k : Fin 6, k.val / 3 = a.val ∧
                (![0, 2, 3] ⟨k.val % 3, by omega⟩ : Fin 6) = e ∧
                pr ⟨17 + k.val, by omega⟩ 2 = tp a e := by
            intro a e
            fin_cases a <;> fin_cases e
            exacts [Or.inr ⟨0, rfl, rfl, rfl⟩, Or.inl ⟨1, rfl, rfl, rfl⟩, Or.inr ⟨1, rfl, rfl, rfl⟩,
              Or.inr ⟨2, rfl, rfl, rfl⟩, Or.inl ⟨0, rfl, rfl, rfl⟩, Or.inl ⟨2, rfl, rfl, rfl⟩,
              Or.inr ⟨3, rfl, rfl, rfl⟩, Or.inl ⟨4, rfl, rfl, rfl⟩, Or.inr ⟨4, rfl, rfl, rfl⟩,
              Or.inr ⟨5, rfl, rfl, rfl⟩, Or.inl ⟨3, rfl, rfl, rfl⟩, Or.inl ⟨5, rfl, rfl, rfl⟩]
          rcases cyc_or a e with ⟨k, hk1, hk2, hk3⟩ | ⟨k, -, hk2, hk3⟩
          · refine free (tslot a e) (p, q) hsl ⟨(.inr (.inl (k, (Dc k).symm z)), 2), ?_⟩
            refine Prod.ext (hk3.trans h) (Prod.ext ((Dc k).apply_symm_apply z) (Prod.ext ?_ ?_))
            · change m (cedge k) (Dc k ((Dc k).symm z)) = τ
              rw [(Dc k).apply_symm_apply, hk2, hm]
            · change y (T (tslot (ct k) (cedge k)) (Dc k ((Dc k).symm z))
                (m (cedge k) (Dc k ((Dc k).symm z)))) + 1 = _
              rw [(Dc k).apply_symm_apply, hk1, hk2, hm]
          · refine pairup (.inr (.inr (.inl (k, (Db k).symm z))), 2) (T (tslot a e) z τ)
              (p, q) z τ β ?_ tri (by simp [T])
            refine Prod.ext (hk3.trans h) (Prod.ext ((Db k).apply_symm_apply z) ?_)
            change m (![0, 2, 3] ⟨k.val % 3, _⟩) (Db k ((Db k).symm z)) = τ
            rw [(Db k).apply_symm_apply, hk2, hm]
      · have hsl : pr ⟨8 + (vslot i).1.val, by omega⟩ (vslot i).2 = (p, q) :=
          (vslot_pr i).trans h
        have tri := (hT (vslot i) z τ).trans (by rw [hsl])
        have key3 : ∀ u τ : ZMod 3, τ = u ∨ τ = u + 1 ∨ τ = u + 2 := by decide
        have vp : ∀ i : Fin 3, vpr i 2 = (![(2, 5), (3, 6), (4, 7)] i : Fin 8 × Fin 8) ∧
            pr ⟨23 + i.val, by omega⟩ 2 = (![(2, 5), (3, 6), (4, 7)] i : Fin 8 × Fin 8) := by
          intro i
          fin_cases i <;> exact ⟨rfl, rfl⟩
        have vfree : ∀ n : Fin 2, τ = vt i n z → ∃ l, cl l = ((p, q), z, τ, β) := by
          intro n hτ
          refine free (vslot i) (p, q) hsl
            ⟨(.inr (.inr (i, n, (Dv (i, Fin.castSucc n)).symm z)), 2), ?_⟩
          refine Prod.ext ((vp i).1.trans h) (Prod.ext ((Dv _).apply_symm_apply z)
            (Prod.ext ?_ ?_))
          · change vt i n (Dv (i, Fin.castSucc n) ((Dv (i, Fin.castSucc n)).symm z)) = τ
            rw [(Dv _).apply_symm_apply, hτ]
          · change y (T (vslot i) (Dv (i, Fin.castSucc n) ((Dv (i, Fin.castSucc n)).symm z))
              (vt i n (Dv (i, Fin.castSucc n) ((Dv (i, Fin.castSucc n)).symm z)))) + 1 = _
            rw [(Dv _).apply_symm_apply, ← hτ]
        rcases key3 (w3 i z) τ with h' | h' | h'
        · refine pairup (.inr (.inr (.inr (i, (Dv (i, 2)).symm z))), 2) (T (vslot i) z τ)
            (p, q) z τ β ?_ tri (by simp [T])
          refine Prod.ext ((vp i).2.trans h) (Prod.ext ((Dv _).apply_symm_apply z) ?_)
          change w3 i (Dv (i, 2) ((Dv (i, 2)).symm z)) = τ
          rw [(Dv _).apply_symm_apply, h']
        · exact vfree 0 h'
        · exact vfree 1 h'
      · refine pairup (T (both n).1 z τ) (T (both n).2 z τ) (p, q) z τ β
          ((hT _ z τ).trans (by rw [h1])) ((hT _ z τ).trans (by rw [h2])) fun e => h3 ?_
        have e2 : (both n).1.2 = (both n).2.2 := (congrArg Prod.snd e :)
        have e1 : (Sum.inr (Sum.inl ((both n).1.1, tk (both n).1.2 z τ,
            (side F D (both n).1.2).symm z)) : Row X) =
            .inr (.inl ((both n).2.1, tk (both n).2.2 z τ, (side F D (both n).2.2).symm z)) :=
          (congrArg Prod.fst e :)
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e1
        exact Prod.ext e1.1 e2
  -- the free rows have the right pairs
  have hcpr : ∀ e s, (cpr e s).1 < (cpr e s).2 := by decide
  have hvpr : ∀ i s, (vpr i s).1 < (vpr i s).2 := by decide
  have maps : ∀ a, (cl a).1.1 < (cl a).1.2 := by
    rintro ⟨r | ⟨e, x⟩ | ⟨i, n, x⟩, s⟩
    exacts [pr_lt _ _, hcpr _ _, hvpr _ _]
  let g : (Row X ⊕ (Fin 6 × X) ⊕ (Fin 3 × Fin 2 × X)) × Fin 3 →
      {pq : Fin 8 × Fin 8 // pq.1 < pq.2} × X × ZMod 3 × ZMod 2 :=
    fun a => (⟨(cl a).1, maps a⟩, (cl a).2)
  have gsurj : Function.Surjective g := by
    rintro ⟨⟨⟨p, q⟩, hpq⟩, z, τ, β⟩
    obtain ⟨a, ha⟩ := surj p q hpq z τ β
    refine ⟨a, Prod.ext (Subtype.ext ?_) ?_⟩
    · change (cl a).1 = (p, q)
      rw [ha]
    · change (cl a).2 = (z, τ, β)
      rw [ha]
  have gbij : Function.Bijective g := by
    rw [Nat.bijective_iff_surjective_and_card]
    refine ⟨gsurj, ?_⟩
    have h28 : Nat.card {pq : Fin 8 × Fin 8 // pq.1 < pq.2} = 28 := by
      rw [Nat.card_eq_fintype_card]
      rfl
    simp only [Nat.card_prod, Nat.card_sum, Nat.card_fin, Nat.card_zmod, h28]
    ring
  -- on the spokes, the two rows with one cell and trit are of the same kind
  have mate : ∀ a : Row X × Fin 3, (key a).1.1 = 0 → ∃ b, b ≠ a ∧ key b = key a := by
    have hm : ∀ k : Fin 3, (⟨k.val % 3, by omega⟩ : Fin 3) = k ∧
        (⟨(3 + k.val) % 3, by omega⟩ : Fin 3) = k := fun k =>
      ⟨Fin.ext (Nat.mod_eq_of_lt k.isLt), Fin.ext (show (3 + k.val) % 3 = k.val by omega)⟩
    have U0 : ∀ (k : Fin 3) (x : X), key (.inr (.inr (.inl (⟨k.val, by omega⟩, x))), 0) =
        key (.inr (.inr (.inr (k, x))), 0) := by
      intro k x
      have hp : pr ⟨17 + k.val, by omega⟩ 0 = pr ⟨23 + k.val, by omega⟩ 0 := by
        fin_cases k <;> rfl
      refine Prod.ext hp (Prod.ext rfl ?_)
      change t (nat ⟨k.val % 3, _⟩) x = t (nat k) x
      rw [(hm k).1]
    have V1 : ∀ (k : Fin 3) (x : X), key (.inr (.inr (.inl (⟨3 + k.val, by omega⟩, x))), 1) =
        key (.inr (.inr (.inr (k, x))), 1) := by
      intro k x
      have hp : pr ⟨17 + (3 + k.val), by omega⟩ 1 = pr ⟨23 + k.val, by omega⟩ 1 := by
        fin_cases k <;> rfl
      refine Prod.ext hp (Prod.ext rfl ?_)
      change t (nat ⟨(3 + k.val) % 3, _⟩) x + c x = t (nat k) x + c x
      rw [(hm k).2]
    have B : ∀ (k j : Fin 3) (x : X), t (nat j) (F x) = t (nat k) x + c x →
        key (.inr (.inr (.inl (⟨3 + j.val, by omega⟩, F x))), 0) =
          key (.inr (.inr (.inl (⟨k.val, by omega⟩, x))), 1) := by
      intro k j x h
      have hp : ∀ k j : Fin 3, pr ⟨17 + (3 + j.val), by omega⟩ 0 = pr ⟨17 + k.val, by omega⟩ 1 := by
        intro k j
        fin_cases k <;> fin_cases j <;> rfl
      refine Prod.ext (hp k j) (Prod.ext rfl ?_)
      change t (nat ⟨(3 + j.val) % 3, _⟩) (F x) = t (nat ⟨k.val % 3, _⟩) x + c x
      rw [(hm j).2, (hm k).1, h]
    have ne : ∀ (r r' : Row X) (s s' : Fin 3), s ≠ s' → ((r, s) : Row X × Fin 3) ≠ (r', s') :=
      fun _ _ _ _ h e => h (congrArg Prod.snd e)
    have ne' : ∀ (e : Fin 6) (i : Fin 3) (x x' : X) (s : Fin 3),
        ((.inr (.inr (.inl (e, x))), s) : Row X × Fin 3) ≠ (.inr (.inr (.inr (i, x'))), s) := by
      intro e i x x' s h
      simp at h
    have zero : ∀ (f : Fin 26) (s : Fin 3), (pr f s).1 = 0 → 17 ≤ f.val ∧ (s = 0 ∨ s = 1) := by
      decide
    rintro ⟨r, s⟩ h0
    obtain ⟨hf, hs⟩ := zero (fam r) s h0
    rcases r with ⟨j, x⟩ | ⟨f, k, x⟩ | ⟨e, x⟩ | ⟨i, x⟩
    · change 17 ≤ j.val at hf
      omega
    · change 17 ≤ 8 + f.val at hf
      omega
    · obtain ⟨k, rfl | rfl⟩ : ∃ k : Fin 3, e = Fin.castLE (show 3 ≤ 6 by decide) k ∨
          e = Fin.natAdd 3 k := by
        by_cases h : e.val < 3
        · exact ⟨⟨e.val, h⟩, Or.inl rfl⟩
        · exact ⟨⟨e.val - 3, by omega⟩, Or.inr (Fin.ext (show e.val = 3 + (e.val - 3) by omega))⟩
      · rcases hs with rfl | rfl
        · exact ⟨_, (ne' _ _ _ _ _).symm, (U0 k x).symm⟩
        · obtain ⟨j, hj⟩ := tsurj (F x) (t (nat k) x + c x)
          exact ⟨_, ne _ _ _ _ (by decide), B k j x hj⟩
      · rcases hs with rfl | rfl
        · obtain ⟨y', rfl⟩ := F.surjective x
          obtain ⟨j, hj⟩ := tsurj y' (t (nat k) (F y') - c y')
          exact ⟨_, ne _ _ _ _ (by decide), (B j k y' (by rw [hj, sub_add_cancel])).symm⟩
        · exact ⟨_, (ne' _ _ _ _ _).symm, (V1 k x).symm⟩
    · rcases hs with rfl | rfl
      · exact ⟨_, ne' _ _ _ _ _, U0 i x⟩
      · exact ⟨_, ne' _ _ _ _ _, V1 i x⟩
  have kind : ∀ a b, (cl a).1.1 = 0 → (cl a).1 = (cl b).1 → (cl a).2.1 = (cl b).2.1 →
      (cl a).2.2.1 = (cl b).2.2.1 → a.1.isLeft = true → b.1.isLeft = true := by
    rintro ⟨r | r, s⟩ b h0 h1 h2 h3 hl
    · obtain ⟨a', hne, hk⟩ := mate (r, s) h0
      have two' : ∀ p q v : ZMod 2, q = p + 1 → v = p ∨ v = q := by decide
      have eq : ∀ a'' : Row X × Fin 3, key a'' = key (r, s) → y a'' = (cl b).2.2.2 →
          b.1.isLeft = true := by
        intro a'' hk' hy'
        have e : cl (.inl a''.1, a''.2) = cl b := by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ hy'))
          · exact (congrArg Prod.fst hk' :).trans h1
          · exact (congrArg (fun k => k.2.1) hk' :).trans h2
          · exact (congrArg (fun k => k.2.2) hk' :).trans h3
        have heq : g (.inl a''.1, a''.2) = g b :=
          Prod.ext (Subtype.ext (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
        have : ((.inl a''.1, a''.2) : (Row X ⊕ (Fin 6 × X) ⊕ (Fin 3 × Fin 2 × X)) × Fin 3) = b :=
          gbij.injective heq
        rw [← this]
        rfl
      rcases two' (y (r, s)) (y a') (cl b).2.2.2 (hopp _ _ hk.symm hne.symm) with h | h
      · exact eq (r, s) rfl h.symm
      · exact eq a' hk h.symm
    · exact absurd hl (by simp)
  refine ⟨cl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a b h0 h1 h2 h3 => ?_⟩
  · refine ⟨fun a _ => maps a, fun a _ b _ h => ?_, ?_⟩
    · exact gbij.1 (Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
    · rintro ⟨⟨p, q⟩, z, τ, β⟩ hl
      obtain ⟨a, ha⟩ := surj p q hl z τ β
      exact ⟨a, Set.mem_univ _, ha⟩
  · intro j x
    refine ⟨(w (⟨j.val % 4, by omega⟩, x)).1, (w (⟨j.val % 4, by omega⟩, x)).2, fun s => ?_⟩
    exact ⟨rfl, rfl, rfl⟩
  · intro f k x s
    exact ⟨rfl, rfl, rfl⟩
  · intro e x
    exact ⟨_, _, fun s => ⟨rfl, rfl, rfl⟩⟩
  · intro i x
    exact ⟨_, _, fun s => ⟨rfl, rfl, rfl⟩⟩
  · exact fun r => hy r
  · intro e x
    exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i n x
    exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Bool.eq_iff_iff.2 ⟨kind a b h0 h1 h2 h3,
      kind b a (h1 ▸ h0) h1.symm h2.symm h3.symm⟩

end SixState

end HPA

end
