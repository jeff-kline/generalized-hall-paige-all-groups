-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Biset

/-! # Exchanging two orbits (`all:exchange`), in a label model

The free `A`-cells of the two orbits are named as in the paper's proof, with `r = 6 a` and `s = 3 n`:

* `X`: a target `(i, j, side)` (`i : Fin a`, `j : Fin 3`: the `r / 2` matched target pairs in groups of
  three) and a triple `θ : T` of the indices `S = A \ H`;
* `Y`: a target orbit `o : ZMod n` and an index `b : S`.

The data are those the proof takes from earlier results:

* `g false`, `g true : S → T`, the projections of `S` onto the triples for `x` and for `z`;
* `π d : S ≃ S`, the matching of the cyclic step `d`. A base of type `Y` with step `d` at `b` is the cell
  `(d, b)`, and its literal reversal is the cell `(-d, π d b)`;
* `μ`, the matching of the `Y` target orbits, and a colour `κ` which `μ` changes;
* `τ (m, j) : T ≃ T`, the `r` matchings of states of `all:biset` for a base of type `X`, the matching
  `(m, j)` naming the `X` cells `(e.symm (m, j), θ)`;
* `split : S ≃ T × Fin 3`, the three members of each state.

Proved: the rows of the proof exist and use every cell of `X ∪ Y` exactly once in each of the three places,
and the second spoke always has the colour opposite to the first (the cycle condition of `all:circle`).

Not formalized here: that group elements realize these labels (the `A`-cells, the actions of `H`, the
application of `all:biset`, the use of `p / 9` even and of the complete mapping), and the apex trits. -/

@[expose] public section

universe u

namespace HPA

namespace Exchange

variable {a n : ℕ} {S T : Type u}

/-- The cells of `X` and of `Y`. -/
abbrev Cell (a n : ℕ) (S T : Type u) : Type u := ((Fin a × Fin 3 × Bool) × T) ⊕ (ZMod n × S)

/-- The step used by the `i`-th group of three target pairs, and its negative. -/
def step (n : ℕ) (i : Fin a) (side : Bool) : ZMod n :=
  if side then -((i : ℕ) + 1 : ℕ) else ((i : ℕ) + 1 : ℕ)

/-- The rows of the proof: first spoke, second spoke, base. `K` is the set of target orbits whose rows
have a base of type `X`. -/
inductive Row (g : Bool → S → T) (π : ZMod n → S ≃ S) (μ : Equiv.Perm (ZMod n))
    (τ : Fin (2 * a) × Fin 3 → T ≃ T) (split : S ≃ T × Fin 3)
    (e : Fin a × Fin 3 × Bool ≃ Fin (2 * a) × Fin 3) (K : Set (ZMod n)) :
    Cell a n S T → Cell a n S T → Cell a n S T → Prop
  /-- spokes in `X`, base of step `step i false` -/
  | spoke (i : Fin a) (j : Fin 3) (b : S) :
      Row g π μ τ split e K (.inl ((i, j, false), g false b))
        (.inl ((i, j, true), g true (π (step n i false) b))) (.inr (step n i false, b))
  /-- the literal reversal -/
  | reversed (i : Fin a) (j : Fin 3) (b : S) :
      Row g π μ τ split e K (.inl ((i, j, true), g true (π (step n i false) b)))
        (.inl ((i, j, false), g false b)) (.inr (step n i true, π (step n i false) b))
  /-- spokes in `Y`, base of type `Y` with a step not used above -/
  | typeY (o d : ZMod n) (b : S) (ho : o ∉ K) (hd : ∀ i : Fin a, ∀ side, d ≠ step n i side) :
      Row g π μ τ split e K (.inr (o, b)) (.inr (μ o, π d b)) (.inr (d, b))
  /-- spokes in `Y`, base of type `X` -/
  | typeX (o : ZMod n) (m : Fin (2 * a)) (j : Fin 3) (θ : T) (ho : o ∈ K) :
      Row g π μ τ split e K (.inr (o, split.symm (θ, j)))
        (.inr (μ o, split.symm (τ (m, j) θ, j))) (.inl (e.symm (m, j), θ))

/-- The colour of a cell: the side of its target in `X`, the colour of its target orbit in `Y`. -/
def red (κ : ZMod n → Bool) : Cell a n S T → Bool
  | .inl c => c.1.2.2
  | .inr c => κ c.1

/-- The steps and their negatives are all distinct when `2 a + 2 ≤ n`. -/
theorem step_injective (h : 2 * a + 2 ≤ n) :
    Function.Injective fun t : Fin a × Bool => step n t.1 t.2 := by
  have : NeZero n := ⟨by omega⟩
  have val : ∀ i : Fin a, (((i : ℕ) + 1 : ℕ) : ZMod n).val = (i : ℕ) + 1 := fun i =>
    ZMod.val_natCast_of_lt (by have := i.2; omega)
  have nz : ∀ i : Fin a, (((i : ℕ) + 1 : ℕ) : ZMod n) ≠ 0 := fun i h => by
    have := val i
    rw [h, ZMod.val_zero] at this
    omega
  have mixed : ∀ i j : Fin a, (((i : ℕ) + 1 : ℕ) : ZMod n) ≠ -(((j : ℕ) + 1 : ℕ) : ZMod n) := by
    intro i j h'
    have v := congrArg ZMod.val h'
    have : NeZero (((j : ℕ) + 1 : ℕ) : ZMod n) := ⟨nz j⟩
    rw [val, ZMod.val_neg_of_ne_zero, val] at v
    have := i.2
    have := j.2
    omega
  have same : ∀ i j : Fin a, (((i : ℕ) + 1 : ℕ) : ZMod n) = (((j : ℕ) + 1 : ℕ) : ZMod n) → i = j := by
    intro i j h'
    have v := congrArg ZMod.val h'
    rw [val, val] at v
    exact Fin.ext (by omega)
  rintro ⟨i, s⟩ ⟨j, t⟩ h'
  cases s <;> cases t <;> simp only [step, Bool.false_eq_true, ite_false, ite_true] at h'
  · rw [same i j h']
  · exact absurd h' (mixed i j)
  · exact absurd h'.symm (mixed j i)
  · rw [same i j (neg_inj.1 h')]

/-- There are `a` matched pairs of target orbits. -/
theorem exists_pairs [NeZero n] (h : 2 * a + 2 ≤ n) (μ : Equiv.Perm (ZMod n))
    (hμ : ∀ o, μ (μ o) = o) (κ : ZMod n → Bool) (hκ : ∀ o, κ (μ o) = !κ o) :
    ∃ K : Set (ZMod n), Nat.card K = 2 * a ∧ ∀ o ∈ K, μ o ∈ K := by
  have flip : Nat.card {o // κ o = true} = Nat.card {o // κ o = false} :=
    Nat.card_congr (μ.subtypeEquiv fun o => by rw [hκ]; cases κ o <;> simp)
  have total : Nat.card {o // κ o = true} + Nat.card {o // κ o = false} = n := by
    rw [← Nat.card_sum]
    refine Eq.trans ?_ (Nat.card_zmod n)
    exact Nat.card_congr ((Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun o => by
      rw [Bool.not_eq_true])).trans (Equiv.sumCompl fun o => κ o = true))
  obtain ⟨A, hA, hAc⟩ := Set.exists_subset_card_eq (s := {o | κ o = true}) (n := a) (by
    rw [← Nat.card_coe_set_eq]
    change a ≤ Nat.card {o // κ o = true}
    omega)
  refine ⟨A ∪ μ '' A, ?_, ?_⟩
  · have dis : Disjoint A (μ '' A) := by
      rw [Set.disjoint_left]
      rintro _ h1 ⟨o, ho, rfl⟩
      have t1 : κ (μ o) = true := hA h1
      have t2 : κ o = true := hA ho
      rw [hκ, t2] at t1
      exact Bool.false_ne_true t1
    rw [Nat.card_coe_set_eq, Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ μ.injective, hAc, two_mul]
  · rintro o (ho | ⟨o', ho', rfl⟩)
    · exact Or.inr ⟨o, ho, rfl⟩
    · exact Or.inl (by rwa [hμ])

/-- **Exchanging two orbits** (`all:exchange`, label model). Here `r = 6 a`, `s = 3 n`, so `s ≥ r + 6` is
`2 a + 2 ≤ n`. There are rows of the listed kinds which use every cell of `X ∪ Y` exactly once as first
spoke, once as second spoke and once as base, and in which the two spokes have opposite colours. The rows
with a base of type `X` belong to `a` matched pairs of target orbits. -/
theorem exchange [Finite S] [Finite T] (h : 2 * a + 2 ≤ n) (g : Bool → S → T)
    (hg : ∀ side θ, Nat.card {b // g side b = θ} = 3) (π : ZMod n → S ≃ S) (μ : Equiv.Perm (ZMod n))
    (hμ : ∀ o, μ (μ o) = o) (κ : ZMod n → Bool) (hκ : ∀ o, κ (μ o) = !κ o)
    (τ : Fin (2 * a) × Fin 3 → T ≃ T) (split : S ≃ T × Fin 3)
    (e : Fin a × Fin 3 × Bool ≃ Fin (2 * a) × Fin 3) :
    ∃ (K : Set (ZMod n)) (R : Type u) (u v w : R → Cell a n S T),
      Nat.card K = 2 * a ∧ (∀ o ∈ K, μ o ∈ K) ∧
      Function.Bijective u ∧ Function.Bijective v ∧ Function.Bijective w ∧
      (∀ t, Row g π μ τ split e K (u t) (v t) (w t)) ∧ ∀ t, red κ (v t) = !red κ (u t) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨K, Kcard, Kμ⟩ := exists_pairs h μ hμ κ hκ
  -- the three spoke groups of one step split the indices
  have col : ∀ i : Fin a, ∃ c : S → Fin 3,
      Function.Bijective (fun b => (g false b, c b)) ∧
      Function.Bijective (fun b => (g true (π (step n i false) b), c b)) := by
    intro i
    refine Biset.exists_edge_colouring 3 S (g false) (fun b => g true (π (step n i false) b)) (hg _)
      fun θ => ?_
    rw [← hg true θ]
    exact Nat.card_congr ((π (step n i false)).subtypeEquiv fun _ => Iff.rfl)
  choose c c1 c2 using col
  -- the used steps and the free steps
  let st : Fin a × Bool → ZMod n := fun t => step n t.1 t.2
  have st_inj : Function.Injective st := step_injective h
  let used := Set.range st
  have usedc : Nat.card used = 2 * a := by
    rw [Nat.card_range_of_injective st_inj, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have compl : ∀ s : Set (ZMod n), Nat.card s = 2 * a → Nat.card ↥sᶜ = n - 2 * a := fun s hs => by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, ← Nat.card_coe_set_eq, hs, Nat.card_zmod]
  let dY : ↥Kᶜ ≃ ↥usedᶜ := Classical.choice (Finite.card_eq.1 (by rw [compl K Kcard, compl used usedc]))
  let mX : K ≃ Fin (2 * a) := Finite.equivFinOfCardEq Kcard
  -- the matching of the indices along the spokes from the orbit `o`
  let σ : ZMod n → S ≃ S := fun o =>
    if ho : o ∈ K then
      split.trans <| Equiv.trans
        { toFun := fun q => (τ (mX ⟨o, ho⟩, q.2) q.1, q.2)
          invFun := fun q => ((τ (mX ⟨o, ho⟩, q.2)).symm q.1, q.2)
          left_inv := fun q => by simp
          right_inv := fun q => by simp } split.symm
    else π (dY ⟨o, ho⟩).1
  let Xrow := Fin a × Bool × S
  let u : Xrow ⊕ (ZMod n × S) → Cell a n S T := Sum.elim
    (fun t => .inl ((t.1, c t.1 t.2.2, t.2.1),
      if t.2.1 then g true (π (step n t.1 false) t.2.2) else g false t.2.2))
    Sum.inr
  let v : Xrow ⊕ (ZMod n × S) → Cell a n S T := Sum.elim
    (fun t => .inl ((t.1, c t.1 t.2.2, !t.2.1),
      if t.2.1 then g false t.2.2 else g true (π (step n t.1 false) t.2.2)))
    (fun t => .inr (μ t.1, σ t.1 t.2))
  let w : Xrow ⊕ (ZMod n × S) → Cell a n S T := Sum.elim
    (fun t => .inr (step n t.1 t.2.1,
      if t.2.1 then π (step n t.1 false) t.2.2 else t.2.2))
    (fun t => if ho : t.1 ∈ K then
        .inl (e.symm (mX ⟨t.1, ho⟩, (split t.2).2), (split t.2).1)
      else .inr ((dY ⟨t.1, ho⟩).1, t.2))
  have ubij : Function.Bijective u := by
    constructor
    · rintro (⟨i, s, b⟩ | p) (⟨i', s', b'⟩ | p') h'
      · simp only [u, Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq] at h'
        obtain ⟨⟨rfl, hc, rfl⟩, hθ⟩ := h'
        cases s
        · simp only [Bool.false_eq_true, ite_false] at hθ
          rw [(c1 i).1 (Prod.ext hθ hc : (g false b, c i b) = (g false b', c i b'))]
        · simp only [ite_true] at hθ
          rw [(c2 i).1 (Prod.ext hθ hc : (g true (π (step n i false) b), c i b) =
            (g true (π (step n i false) b'), c i b'))]
      · exact absurd h' (by simp [u])
      · exact absurd h' (by simp [u])
      · exact congrArg Sum.inr (Sum.inr.inj h')
    · rintro (⟨⟨i, j, s⟩, θ⟩ | p)
      · cases s
        · obtain ⟨b, hb⟩ := (c1 i).2 (θ, j)
          obtain ⟨h1, h2⟩ := Prod.mk.inj hb
          exact ⟨.inl (i, false, b), by simp [u, h1, h2]⟩
        · obtain ⟨b, hb⟩ := (c2 i).2 (θ, j)
          obtain ⟨h1, h2⟩ := Prod.mk.inj hb
          exact ⟨.inl (i, true, b), by simp [u, h1, h2]⟩
      · exact ⟨.inr p, rfl⟩
  have vbij : Function.Bijective v := by
    have : v = Sum.map (id : (Fin a × Fin 3 × Bool) × T → _)
        ((Equiv.prodShear μ σ : ZMod n × S ≃ ZMod n × S)) ∘
        u ∘ Sum.map (fun t => (t.1, !t.2.1, t.2.2)) id := by
      funext t
      rcases t with ⟨i, s, b⟩ | p
      · cases s <;> rfl
      · rfl
    rw [this]
    have flip : Function.Involutive fun t : Xrow => (t.1, !t.2.1, t.2.2) := fun t => by simp
    exact (Function.Bijective.sumMap Function.bijective_id (Equiv.bijective _)).comp
      (ubij.comp (Function.Bijective.sumMap flip.bijective Function.bijective_id))
  have wX : ∀ (i : Fin a) (s : Bool) (b : S), w (.inl (i, s, b)) =
      .inr (st (i, s), if s then π (step n i false) b else b) := fun _ _ _ => rfl
  have wbij : Function.Bijective w := by
    constructor
    · rintro (⟨i, s, b⟩ | ⟨o, b⟩) (⟨i', s', b'⟩ | ⟨o', b'⟩) h'
      · rw [wX, wX] at h'
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj h')
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (st_inj h1)
        cases s
        · simp only [Bool.false_eq_true, ite_false] at h2
          rw [h2]
        · simp only [ite_true] at h2
          rw [(π _).injective h2]
      · rw [wX] at h'
        by_cases ho : o' ∈ K
        · simp [w, ho] at h'
        · simp only [w, Sum.elim_inr, ho, dite_false, Sum.inr.injEq, Prod.mk.injEq] at h'
          exact absurd (show (dY ⟨o', ho⟩).1 ∈ used from ⟨(i, s), h'.1⟩) (dY ⟨o', ho⟩).2
      · rw [wX] at h'
        by_cases ho : o ∈ K
        · simp [w, ho] at h'
        · simp only [w, Sum.elim_inr, ho, dite_false, Sum.inr.injEq, Prod.mk.injEq] at h'
          exact absurd (show (dY ⟨o, ho⟩).1 ∈ used from ⟨(i', s'), h'.1.symm⟩) (dY ⟨o, ho⟩).2
      · by_cases ho : o ∈ K <;> by_cases ho' : o' ∈ K
        · simp only [w, Sum.elim_inr, ho, ho', dite_true, Sum.inl.injEq, Prod.mk.injEq,
            EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at h'
          obtain ⟨⟨rfl, h2⟩, h1⟩ := h'
          rw [split.injective (Prod.ext h1 h2)]
        · simp [w, ho, ho'] at h'
        · simp [w, ho, ho'] at h'
        · simp only [w, Sum.elim_inr, ho, ho', dite_false, Sum.inr.injEq, Prod.mk.injEq] at h'
          obtain ⟨h1, rfl⟩ := h'
          have := dY.injective (Subtype.ext h1)
          rw [Subtype.mk.inj this]
    · rintro (⟨x, θ⟩ | ⟨d, b⟩)
      · obtain ⟨o, ho⟩ := mX.surjective (e x).1
        refine ⟨.inr (o.1, split.symm (θ, (e x).2)), ?_⟩
        simp only [w, Sum.elim_inr, o.2, dite_true, Subtype.coe_eta, ho, Equiv.apply_symm_apply,
          Prod.mk.eta, Equiv.symm_apply_apply]
      · by_cases hd : d ∈ used
        · obtain ⟨⟨i, s⟩, rfl⟩ := hd
          cases s
          · exact ⟨.inl (i, false, b), rfl⟩
          · exact ⟨.inl (i, true, (π (step n i false)).symm b), by
              simp only [wX, ite_true, Equiv.apply_symm_apply, st]⟩
        · obtain ⟨o, ho⟩ := dY.surjective ⟨d, hd⟩
          refine ⟨.inr (o.1, b), ?_⟩
          have : o.1 ∉ K := o.2
          simp only [w, Sum.elim_inr, this, dite_false, Subtype.coe_eta, ho]
  have rows : ∀ t, Row g π μ τ split e K (u t) (v t) (w t) := by
    rintro (⟨i, s, b⟩ | ⟨o, b⟩)
    · cases s
      · exact Row.spoke i (c i b) b
      · exact Row.reversed i (c i b) b
    · by_cases ho : o ∈ K
      · have h1 : v (.inr (o, b)) =
            .inr (μ o, split.symm (τ (mX ⟨o, ho⟩, (split b).2) (split b).1, (split b).2)) := by
          simp only [v, σ, Sum.elim_inr, ho, dite_true]
          rfl
        have h2 : w (.inr (o, b)) =
            .inl (e.symm (mX ⟨o, ho⟩, (split b).2), (split b).1) := by
          simp only [w, Sum.elim_inr, ho, dite_true]
        have h3 : u (.inr (o, b)) = .inr (o, split.symm ((split b).1, (split b).2)) := by
          rw [Prod.mk.eta, Equiv.symm_apply_apply]
          rfl
        rw [h1, h2, h3]
        exact Row.typeX o _ _ _ ho
      · have h1 : v (.inr (o, b)) = .inr (μ o, π (dY ⟨o, ho⟩).1 b) := by
          simp only [v, σ, Sum.elim_inr, ho, dite_false]
        have h2 : w (.inr (o, b)) = .inr ((dY ⟨o, ho⟩).1, b) := by
          simp only [w, Sum.elim_inr, ho, dite_false]
        rw [h1, h2]
        exact Row.typeY o _ b ho fun i side h' => (dY ⟨o, ho⟩).2 ⟨(i, side), h'.symm⟩
  refine ⟨K, _, u, v, w, Kcard, Kμ, ubij, vbij, wbij, rows, ?_⟩
  rintro (⟨i, s, b⟩ | p)
  · rfl
  · exact hκ p.1

end Exchange

end HPA

end
