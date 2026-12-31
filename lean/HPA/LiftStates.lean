-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Lift
public import HPA.SixState
public import Mathlib.Data.ZMod.QuotientRing

/-! # `all:sixstate` and `all:circle` for group elements

The fillings at five and eight points of `HPA/SixState.lean` and `HPA/Rotations.lean`, carried from labels
to elements of the group by `Lift.lift`. The hypotheses are those of the paper: an inverse-closed set of
free double cells of a cyclic group of order `3` or `6` (`Lift.Sector`), a full list of product seeds
(`Lift.Seeds`: outgoing cells `x`, `F x` and base `D x`), and at eight points the stated condition on
cycles or colours. -/

@[expose] public section

universe u

namespace HPA

open HPT

namespace Lift

variable {G : Type u} [Group G] {C : Type u} {n : ℕ}

/-- A full list of product seeds: for each cell `x` the elements in the cells `x`, `F x` and `D x`, with
shifts `(a k x, b k x)`, `k = 0, 1, 2`, satisfy `first * base = second`. -/
def Seeds (τ : Multiplicative (ZMod n) →* G) (ref : C → G) (F D : Equiv.Perm C)
    (a b : Fin 3 → C → ZMod n) : Prop :=
  ∀ x, el τ ref x (a 0 x) (b 0 x) * el τ ref (D x) (a 2 x) (b 2 x) = el τ ref (F x) (a 1 x) (b 1 x)

/-- The three corner labels of a seed with the two spoke elements `p` and `q`. -/
def corners (p q : G) : Fin 3 → G := ![1, p⁻¹, q⁻¹]

theorem corners_quot (p q w : G) (h : p * w = q) :
    corners p q 0 * (corners p q 1)⁻¹ = p ∧ corners p q 0 * (corners p q 2)⁻¹ = q ∧
      corners p q 1 * (corners p q 2)⁻¹ = w := by
  subst h
  simp [corners]

/-- A filling on a set of points gives one on any set of the same size. -/
theorem fills_congr {P Q : Type} (f : P ≃ Q) {X : Set G} (h : Fills P X) : Fills Q X := by
  classical
  obtain ⟨ι, hι, S, g, h3, hm, h1⟩ := h
  have mem : ∀ r i, i ∈ (S r).map f.toEmbedding ↔ f.symm i ∈ S r := fun r i => by
    rw [Finset.mem_map_equiv]
  refine ⟨ι, hι, fun r => (S r).map f.toEmbedding, fun r q => g r (f.symm q), fun r => ?_,
    fun i j hij r hi hj => ?_, fun i j hij x hx => ?_⟩
  · rw [Finset.card_map, h3]
  · exact hm _ _ (f.symm.injective.ne hij) r ((mem r i).1 hi) ((mem r j).1 hj)
  · rw [← h1 _ _ (f.symm.injective.ne hij) x hx]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun r => by rw [mem, mem])

/-- The side from corner `0` to corner `1`, from `0` to `2`, from `1` to `2`. -/
def sideTl : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The heads of the three sides. -/
def sideHd : Fin 3 → Fin 3 := ![1, 2, 2]

theorem sides_cover : ∀ i j : Fin 3, i ≠ j → ∃ s, (sideTl s = i ∧ sideHd s = j) ∨
    (sideTl s = j ∧ sideHd s = i) := by decide

/-- **Faces and stars.** The points are a finite set `V`, with its pairs indexed by `E`, and an apex.
Face rows carry differences `δ` with `δ₂ = δ₁ - δ₀ + κ`; star rows carry the apex shift `p` on the first
spoke, `p + c` on the second, and any base difference `d`. If these labels run once through (pair, cell,
class) on every pair of points, the sector has a filling on `V` and the apex. -/
theorem faces_stars [NeZero n] (τ : Multiplicative (ZMod n) →* G) (ref : C → G) (X : Set G)
    (hX : Sector τ ref X) {V : Type} {E : Type*} {R S : Type u} [Finite R] [Finite S] (lo hi : E → V)
    (ne : ∀ e, lo e ≠ hi e)
    (pairs : ∀ p q : V, p ≠ q → ∃ e, (lo e = p ∧ hi e = q) ∨ (lo e = q ∧ hi e = p))
    (pairs_inj : ∀ e e', (lo e = lo e' ∧ hi e = hi e') ∨ (lo e = hi e' ∧ hi e = lo e') → e = e')
    (vR : R → Fin 3 → V) (hvR : ∀ r, Function.Injective (vR r)) (eR : R → Fin 3 → E)
    (loR : ∀ r s, lo (eR r s) = vR r (sideTl s)) (hiR : ∀ r s, hi (eR r s) = vR r (sideHd s))
    (cR : R → Fin 3 → C) (aR bR : R → Fin 3 → ZMod n)
    (prodR : ∀ r, el τ ref (cR r 0) (aR r 0) (bR r 0) * el τ ref (cR r 2) (aR r 2) (bR r 2) =
      el τ ref (cR r 1) (aR r 1) (bR r 1))
    (δ : R → Fin 3 → ZMod n)
    (hδ : ∀ r, δ r 2 = δ r 1 - δ r 0 +
      ((aR r 2 - bR r 2) - (aR r 1 - bR r 1) + (aR r 0 - bR r 0)))
    (eS : S → E) (cS : S → Fin 3 → C) (aS bS : S → Fin 3 → ZMod n)
    (prodS : ∀ t, el τ ref (cS t 0) (aS t 0) (bS t 0) * el τ ref (cS t 2) (aS t 2) (bS t 2) =
      el τ ref (cS t 1) (aS t 1) (bS t 1))
    (p d : S → ZMod n)
    (hfin : Function.Bijective (Sum.elim
      (fun t : R × Fin 3 => (eR t.1 t.2, cR t.1 t.2, δ t.1 t.2))
      (fun t : S => (eS t, cS t 2, d t))))
    (hinf : Function.Bijective fun t : S × Bool =>
      if t.2 then (hi (eS t.1), cS t.1 1, p t.1 + (aS t.1 1 - aS t.1 0))
      else (lo (eS t.1), cS t.1 0, p t.1)) :
    Fills (Option V) X := by
  classical
  let lo' : E ⊕ V → Option V := Sum.elim (fun e => some (lo e)) (fun _ => none)
  let hi' : E ⊕ V → Option V := Sum.elim (fun e => some (hi e)) (fun q => some q)
  let v : R ⊕ S → Fin 3 → Option V := Sum.elim (fun r i => some (vR r i))
    (fun t => ![none, some (lo (eS t)), some (hi (eS t))])
  let cell : R ⊕ S → Fin 3 → C := Sum.elim cR cS
  let A : R ⊕ S → Fin 3 → ZMod n := Sum.elim aR aS
  let B : R ⊕ S → Fin 3 → ZMod n := Sum.elim bR bS
  let base : R ⊕ S → Fin 3 → G := fun r => corners (el τ ref (cell r 0) (A r 0) (B r 0))
    (el τ ref (cell r 1) (A r 1) (B r 1))
  let e : R ⊕ S → Fin 3 → E ⊕ V := Sum.elim (fun r s => .inl (eR r s))
    (fun t => ![.inr (lo (eS t)), .inr (hi (eS t)), .inl (eS t)])
  let sh : R ⊕ S → Fin 3 → ZMod n := Sum.elim
    (fun r => ![0, aR r 0 - bR r 0 - δ r 0, aR r 1 - bR r 1 - δ r 1])
    (fun t => ![p t - aS t 0, d t - (aS t 2 - bS t 2), 0])
  let μ : R ⊕ S → Fin 3 → ZMod n := Sum.elim (fun _ _ => 1) (fun _ => ![0, 1, 1])
  let M : E ⊕ V → C → ZMod n → ZMod n := fun q _ _ => Sum.elim (fun _ => 1) (fun _ => 0) q
  refine lift τ ref X hX (E := E ⊕ V) (ι := R ⊕ S) lo' hi' ?_ ?_ v ?_ base
    (fun _ => sideTl) (fun _ => sideHd) (fun _ => sides_cover) e ?_ ?_ cell A B ?_ sh μ ?_ M ?_ ?_ ?_
  · rintro (_ | i) (_ | j) h
    · exact absurd rfl h
    · exact ⟨.inr j, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.inr i, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨q, hq⟩ := pairs i j fun hij => h (congrArg some hij)
      refine ⟨.inl q, ?_⟩
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg some h1, congrArg some h2⟩
      · exact Or.inr ⟨congrArg some h1, congrArg some h2⟩
  · rintro (q | q) (q' | q') h
    · refine congrArg _ (pairs_inj q q' ?_)
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Option.some.inj h1, Option.some.inj h2⟩
      · exact Or.inr ⟨Option.some.inj h1, Option.some.inj h2⟩
    · rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact (Option.some_ne_none _ h1).elim
      · exact (Option.some_ne_none _ h2).elim
    · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact (Option.some_ne_none _ h1.symm).elim
      · exact (Option.some_ne_none _ h1.symm).elim
    · rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact congrArg _ (Option.some.inj h2)
      · exact (Option.some_ne_none _ h1.symm).elim
  · rintro (r | t)
    · exact (Option.some_injective _).comp (hvR r)
    · have inj : Function.Injective
          ![(none : Option V), some (lo (eS t)), some (hi (eS t))] := by
        intro i j h
        have h1 := ne (eS t)
        have h2 := Ne.symm h1
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact (Option.some_ne_none _ h.symm).elim
          | exact (Option.some_ne_none _ h).elim
          | exact (h1 (Option.some.inj h)).elim
          | exact (h2 (Option.some.inj h)).elim
      exact inj
  · rintro (r | t) s
    · exact congrArg some (loR r s)
    · fin_cases s <;> rfl
  · rintro (r | t) s
    · exact congrArg some (hiR r s)
    · fin_cases s <;> rfl
  · intro r s
    have prod : el τ ref (cell r 0) (A r 0) (B r 0) * el τ ref (cell r 2) (A r 2) (B r 2) =
        el τ ref (cell r 1) (A r 1) (B r 1) := by
      cases r
      · exact prodR _
      · exact prodS _
    obtain ⟨h0, h1, h2⟩ := corners_quot _ _ _ prod
    fin_cases s
    exacts [h0, h1, h2]
  · rintro (r | t) s
    · rfl
    · fin_cases s <;> rfl
  · intro q x a b
    exact ⟨a - M q x 0 * b, rfl, fun c h => h.symm⟩
  · rintro (r | t) s
    · rfl
    · fin_cases s <;> rfl
  · let e1 : ((R × Fin 3) ⊕ S) ⊕ (S × Bool) → (R ⊕ S) × Fin 3 :=
      Sum.elim (Sum.elim (fun t => (.inl t.1, t.2)) (fun t => (.inr t, 2)))
        (fun t => (.inr t.1, if t.2 then 1 else 0))
    let e1' : (R ⊕ S) × Fin 3 → ((R × Fin 3) ⊕ S) ⊕ (S × Bool) := fun t =>
      Sum.elim (fun r => .inl (.inl (r, t.2)))
        (fun s => ![.inr (s, false), .inr (s, true), .inl (.inr s)] t.2) t.1
    have he1 : Function.Bijective e1 := by
      refine Function.bijective_iff_has_inverse.2 ⟨e1', ?_, ?_⟩
      · rintro ((⟨r, k⟩ | t) | ⟨t, _ | _⟩) <;> rfl
      · rintro ⟨r | t, k⟩
        · rfl
        · fin_cases k <;> rfl
    let e2 : (E × C × ZMod n) ⊕ (V × C × ZMod n) ≃ (E ⊕ V) × C × ZMod n :=
      (Equiv.sumProdDistrib E V (C × ZMod n)).symm
    refine (Function.Bijective.of_comp_iff _ he1).1 ?_
    have key := e2.bijective.comp (Function.Bijective.sumMap hfin hinf)
    convert key using 1
    funext t
    rcases t with (⟨r, k⟩ | t) | ⟨t, _ | _⟩
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      change aR r k + sh (.inl r) (sideTl k) - 1 * (bR r k + sh (.inl r) (sideHd k)) = δ r k
      fin_cases k
      · change aR r 0 + 0 - 1 * (bR r 0 + (aR r 0 - bR r 0 - δ r 0)) = δ r 0
        ring
      · change aR r 1 + 0 - 1 * (bR r 1 + (aR r 1 - bR r 1 - δ r 1)) = δ r 1
        ring
      · change aR r 2 + (aR r 0 - bR r 0 - δ r 0) -
          1 * (bR r 2 + (aR r 1 - bR r 1 - δ r 1)) = δ r 2
        rw [hδ]
        ring
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      change aS t 2 + (d t - (aS t 2 - bS t 2)) - 1 * (bS t 2 + 0) = d t
      ring
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      change aS t 0 + (p t - aS t 0) - 0 * (bS t 0 + (d t - (aS t 2 - bS t 2))) = p t
      ring
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      change aS t 1 + (p t - aS t 0) - 0 * (bS t 1 + 0) = p t + (aS t 1 - aS t 0)
      ring

/-- **Five points (`all:sixstate`, first half).** A sector of free double cells for a cyclic group of
order `3` with a full list of product seeds has a filling on five points. -/
theorem five_points [Finite C] (τ : Multiplicative (ZMod 3) →* G) (ref : C → G) (X : Set G)
    (hX : Sector τ ref X) (F D : Equiv.Perm C) (a b : Fin 3 → C → ZMod 3)
    (h : Seeds τ ref F D a b) : Fills (Fin 5) X := by
  obtain ⟨w, p, d, hfin, hinf⟩ := SixState.five_points F D (fun x => a 1 x - a 0 x)
    (fun x => (a 2 x - b 2 x) - (a 1 x - b 1 x) + (a 0 x - b 0 x))
  refine fills_congr (finSuccEquiv 4).symm ?_
  let verts : Fin 4 → Fin 3 → Fin 4 := ![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]]
  have hv : ∀ f, Function.Injective (verts f) := by decide
  have hlo : ∀ f s, SixState.lo (SixState.edge f s) = verts f (sideTl s) := by decide
  have hhi : ∀ f s, SixState.hi (SixState.edge f s) = verts f (sideHd s) := by decide
  have ne : ∀ e, SixState.lo e ≠ SixState.hi e := by decide
  have pairs : ∀ p q : Fin 4, p ≠ q → ∃ e, (SixState.lo e = p ∧ SixState.hi e = q) ∨
      (SixState.lo e = q ∧ SixState.hi e = p) := by decide
  have inj : ∀ e e', (SixState.lo e = SixState.lo e' ∧ SixState.hi e = SixState.hi e') ∨
      (SixState.lo e = SixState.hi e' ∧ SixState.hi e = SixState.lo e') → e = e' := by decide
  let col : Fin 3 → C → C := fun s x => SixState.side F D s x
  refine faces_stars τ ref X hX (V := Fin 4) (E := Fin 6) (R := Fin 4 × C)
    (S := Fin 6 × C) SixState.lo SixState.hi
    ne (fun p q hpq => ?_) inj
    (fun r => verts r.1) (fun r => hv _) (fun r s => SixState.edge r.1 s)
    (fun r s => hlo _ s) (fun r s => hhi _ s) (fun r s => col s r.2) (fun r s => a s r.2)
    (fun r s => b s r.2) (fun r => h r.2)
    (fun r => ![(w (r.1, r.2)).1, (w (r.1, r.2)).2,
      (w (r.1, r.2)).2 - (w (r.1, r.2)).1 +
        ((a 2 r.2 - b 2 r.2) - (a 1 r.2 - b 1 r.2) + (a 0 r.2 - b 0 r.2))])
    (fun _ => rfl) (fun t => t.1) (fun t s => col s t.2) (fun t s => a s t.2) (fun t s => b s t.2)
    (fun t => h t.2) (fun t => p t.1 t.2) (fun t => d t.1 t.2) ?_ ?_
  · exact pairs p q hpq
  · convert hfin using 1
    funext t
    rcases t with (t | t) <;> rfl
  · convert hinf using 1
    funext t
    rcases t with ⟨t, _ | _⟩ <;> rfl

/-- **Five points, split case (`all:circle`).** Red and blue cells, each with its own full list of product
seeds (the two homogeneous lists), give a filling on five points. -/
theorem five_points_split {R B : Type u} [Finite R] [Finite B] (τ : Multiplicative (ZMod 3) →* G)
    (ref : R ⊕ B → G) (X : Set G) (hX : Sector τ ref X) (Fr Dr : Equiv.Perm R)
    (Fb Db : Equiv.Perm B) (ar br : Fin 3 → R → ZMod 3) (ab bb : Fin 3 → B → ZMod 3)
    (hr : ∀ x, el τ ref (.inl x) (ar 0 x) (br 0 x) * el τ ref (.inl (Dr x)) (ar 2 x) (br 2 x) =
      el τ ref (.inl (Fr x)) (ar 1 x) (br 1 x))
    (hb : ∀ x, el τ ref (.inr x) (ab 0 x) (bb 0 x) * el τ ref (.inr (Db x)) (ab 2 x) (bb 2 x) =
      el τ ref (.inr (Fb x)) (ab 1 x) (bb 1 x)) : Fills (Fin 5) X :=
  five_points τ ref X hX (Equiv.sumCongr Fr Fb) (Equiv.sumCongr Dr Db)
    (fun k => Sum.elim (ar k) (ab k)) (fun k => Sum.elim (br k) (bb k)) fun x => by
      cases x
      · exact hr _
      · exact hb _

/-- **Eight points (`all:circle`, first alternative).** A sector of free double cells for a cyclic group
of order `3` with a full list of product seeds, whose permutation `F` alternates a two-colouring `red` and
carries a distinguished trit `t` (the trit transport around each cycle is trivial), has a filling on eight
points. -/
theorem eight_points [Finite C] (τ : Multiplicative (ZMod 3) →* G) (ref : C → G) (X : Set G)
    (hX : Sector τ ref X) (F D : Equiv.Perm C) (a b : Fin 3 → C → ZMod 3)
    (h : Seeds τ ref F D a b) (red : C → Bool) (hred : ∀ x, red (F x) = !red x) (t : C → ZMod 3)
    (ht : ∀ x, t (F x) = t x + (a 1 x - a 0 x)) : Fills (Fin 8) X := by
  obtain ⟨R, S, hfin, hinf⟩ := Rotations.eight_points F D red hred (fun x => a 1 x - a 0 x)
    (fun x => (a 2 x - b 2 x) - (a 1 x - b 1 x) + (a 0 x - b 0 x)) t ht
  refine fills_congr ((Equiv.optionCongr (ZMod.finEquiv 7).toEquiv.symm).trans
    (finSuccEquiv 7).symm) ?_
  let tl := Rotations.tail
  let hd := Rotations.head
  have ends := Rotations.bijective_pairs
  have ne : ∀ e : Fin 3 × ZMod 7, tl e.1 e.2 ≠ hd e.1 e.2 :=
    fun e => Rotations.tail_ne_head _ _
  let col : Fin 3 → C → C := fun s x => ![x, F x, D x] s
  refine faces_stars τ ref X hX (V := ZMod 7) (E := Fin 3 × ZMod 7)
    (R := R) (S := S) (fun e => tl e.1 e.2) (fun e => hd e.1 e.2)
    ne (fun p q hpq => ?_) (fun e e' h => ?_)
    (fun r => ![r.1.1, r.1.1 + 1, r.1.1 - 2]) (fun r => ?_)
    (fun r s => (s, r.1.1)) (fun r s => ?_) (fun r s => ?_)
    (fun r s => col s r.1.2.1) (fun r s => a s r.1.2.1) (fun r s => b s r.1.2.1)
    (fun r => h _)
    (fun r => ![r.1.2.2.1, r.1.2.2.2, r.1.2.2.2 - r.1.2.2.1 +
      ((a 2 r.1.2.1 - b 2 r.1.2.1) - (a 1 r.1.2.1 - b 1 r.1.2.1) +
        (a 0 r.1.2.1 - b 0 r.1.2.1))])
    (fun _ => rfl) (fun s => (s.1.1, s.1.2.1)) (fun s k => col k s.1.2.2.1)
    (fun s k => a k s.1.2.2.1) (fun s k => b k s.1.2.2.1) (fun s => h _)
    (fun s => s.1.2.2.2.1) (fun s => s.1.2.2.2.2) ?_ ?_
  · have sur : ∀ p q : ZMod 7, p ≠ q → ∃ r j, (tl r j = p ∧ hd r j = q) ∨
        (tl r j = q ∧ hd r j = p) := by decide
    obtain ⟨r, j, hh⟩ := sur p q hpq
    exact ⟨(r, j), hh⟩
  · refine ends.1 (Subtype.ext (Sym2.eq_iff.2 ?_))
    exact h
  · have : ∀ j : ZMod 7, Function.Injective ![j, j + 1, j - 2] := by decide
    exact this _
  · have : ∀ s j, tl s j = ![j, j + 1, j - 2] (sideTl s) := by decide
    exact this _ _
  · have : ∀ s j, hd s j = ![j, j + 1, j - 2] (sideHd s) := by decide
    exact this _ _
  · convert (Equiv.prodAssoc (Fin 3) (ZMod 7) (C × ZMod 3)).symm.bijective.comp hfin using 1
    funext t
    rcases t with (⟨r, k⟩ | t) <;> rfl
  · convert hinf using 1
    funext t
    rcases t with ⟨t, _ | _⟩ <;> rfl

/-- Even cycles with trivial transport give a two-colouring and a distinguished trit. -/
theorem exists_colour_section [Finite C] {A : Type*} [AddCommGroup A] (F : Equiv.Perm C) (c : C → A)
    (h : ∀ x m, (F ^ m) x = x → Even m ∧ ∑ i ∈ Finset.range m, c ((F ^ i) x) = 0) :
    ∃ (red : C → Bool) (t : C → A), (∀ x, red (F x) = !red x) ∧ ∀ x, t (F x) = t x + c x := by
  classical
  let rep : C → C := fun x => (Quotient.mk (Equiv.Perm.SameCycle.setoid F) x).out
  have same : ∀ x, F.SameCycle (rep x) x := fun x =>
    Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid F) x
  have repF : ∀ x, rep (F x) = rep x := fun x => by
    refine congrArg Quotient.out (Quotient.sound ?_)
    exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl F x)
  have ex : ∀ x, ∃ m : ℕ, (F ^ m) (rep x) = x := fun x => (same x).exists_nat_pow_eq
  choose m hm using ex
  have add : ∀ (y : C) (k l : ℕ), (F ^ (k + l)) y = (F ^ l) ((F ^ k) y) := fun y k l => by
    rw [add_comm, pow_add, Equiv.Perm.mul_apply]
  -- two ways to reach one point agree in parity and in transport
  have wd : ∀ (y : C) (k l : ℕ), (F ^ k) y = (F ^ l) y →
      (Even k ↔ Even l) ∧ ∑ i ∈ Finset.range k, c ((F ^ i) y) =
        ∑ i ∈ Finset.range l, c ((F ^ i) y) := by
    intro y k l e
    wlog hkl : k ≤ l generalizing k l
    · obtain ⟨p, q⟩ := this l k e.symm (le_of_not_ge hkl)
      exact ⟨p.symm, q.symm⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    obtain ⟨ev, zero⟩ := h ((F ^ k) y) d (by rw [← add]; exact e.symm)
    refine ⟨by rw [Nat.even_add]; simp [ev], ?_⟩
    rw [Finset.sum_range_add]
    simp only [add y k]
    rw [zero, add_zero]
  have step : ∀ x, (F ^ m (F x)) (rep x) = (F ^ (m x + 1)) (rep x) := fun x => by
    rw [add, pow_one, hm x, ← repF x]
    exact hm (F x)
  refine ⟨fun x => decide (Even (m x)), fun x => ∑ i ∈ Finset.range (m x), c ((F ^ i) (rep x)),
    fun x => ?_, fun x => ?_⟩
  · change decide (Even (m (F x))) = !decide (Even (m x))
    have par := (wd _ _ _ (step x)).1
    rw [Nat.even_add_one] at par
    by_cases hx : Even (m x) <;> simp only [hx, par, not_true_eq_false, not_false_eq_true,
      decide_true, decide_false, Bool.not_true, Bool.not_false]
  · change ∑ i ∈ Finset.range (m (F x)), c ((F ^ i) (rep (F x))) = _
    rw [repF, (wd _ _ _ (step x)).2, Finset.sum_range_succ, hm x]

/-- **Eight points (`all:circle`, first alternative), cycle form.** As `eight_points`, with the hypothesis
that every cycle of `F` has even length and total trit transport zero. -/
theorem eight_points_cycles [Finite C] (τ : Multiplicative (ZMod 3) →* G) (ref : C → G) (X : Set G)
    (hX : Sector τ ref X) (F D : Equiv.Perm C) (a b : Fin 3 → C → ZMod 3)
    (h : Seeds τ ref F D a b)
    (hc : ∀ x m, (F ^ m) x = x →
      Even m ∧ ∑ i ∈ Finset.range m, (a 1 ((F ^ i) x) - a 0 ((F ^ i) x)) = 0) :
    Fills (Fin 8) X := by
  obtain ⟨red, t, hred, ht⟩ := exists_colour_section F (fun x => a 1 x - a 0 x) hc
  exact eight_points τ ref X hX F D a b h red hred t ht

/-- **Eight points, red and blue (`all:circle`, second alternative).** The cells split into red and blue,
with full lists of types red-red-red, blue-blue-blue and red-blue-red (spoke, spoke, base). -/
theorem eight_points_split {R B : Type u} [Finite R] [Finite B] (τ : Multiplicative (ZMod 3) →* G)
    (ref : R ⊕ B → G) (X : Set G) (hX : Sector τ ref X) (Fr Dr : Equiv.Perm R)
    (Fb Db : Equiv.Perm B) (g : R ≃ B) (E : Equiv.Perm R)
    (ar br : Fin 3 → R → ZMod 3) (ab bb : Fin 3 → B → ZMod 3) (am bm : Fin 3 → R → ZMod 3)
    (hr : ∀ x, el τ ref (.inl x) (ar 0 x) (br 0 x) * el τ ref (.inl (Dr x)) (ar 2 x) (br 2 x) =
      el τ ref (.inl (Fr x)) (ar 1 x) (br 1 x))
    (hb : ∀ x, el τ ref (.inr x) (ab 0 x) (bb 0 x) * el τ ref (.inr (Db x)) (ab 2 x) (bb 2 x) =
      el τ ref (.inr (Fb x)) (ab 1 x) (bb 1 x))
    (hm : ∀ x, el τ ref (.inl x) (am 0 x) (bm 0 x) * el τ ref (.inl (E x)) (am 2 x) (bm 2 x) =
      el τ ref (.inr (g x)) (am 1 x) (bm 1 x)) : Fills (Fin 8) X := by
  classical
  obtain ⟨d, hfin, hinf⟩ := Rotations.eight_points_split Fr Dr Fb Db g E
    (fun x => (ar 2 x - br 2 x) - (ar 1 x - br 1 x) + (ar 0 x - br 0 x))
    (fun x => (ab 2 x - bb 2 x) - (ab 1 x - bb 1 x) + (ab 0 x - bb 0 x))
    (fun x => am 1 x - am 0 x)
  refine fills_congr ((Equiv.optionCongr (ZMod.finEquiv 7).toEquiv.symm).trans
    (finSuccEquiv 7).symm) ?_
  let tl := Rotations.tail
  let hd := Rotations.head
  have ends := Rotations.bijective_pairs
  have ne : ∀ e : Fin 3 × ZMod 7, tl e.1 e.2 ≠ hd e.1 e.2 :=
    fun e => Rotations.tail_ne_head _ _
  let Red := ZMod 7 × R × {e : ZMod 3 // e ≠ 0}
  let Blue := ZMod 7 × B × ZMod 3
  let j : Red ⊕ Blue → ZMod 7 :=
    Sum.elim (fun r => r.1) (fun r => r.1)
  let cl : Red ⊕ Blue → Fin 3 → R ⊕ B :=
    Sum.elim (fun r s => .inl (![r.2.1, Fr r.2.1, Dr r.2.1] s))
      (fun r s => .inr (![r.2.1, Fb r.2.1, Db r.2.1] s))
  let aR : Red ⊕ Blue → Fin 3 → ZMod 3 :=
    Sum.elim (fun r s => ar s r.2.1) (fun r s => ab s r.2.1)
  let bR : Red ⊕ Blue → Fin 3 → ZMod 3 :=
    Sum.elim (fun r s => br s r.2.1) (fun r s => bb s r.2.1)
  let δ : Red ⊕ Blue → Fin 3 → ZMod 3 :=
    Sum.elim (fun r => ![r.2.2.1, -r.2.2.1, -r.2.2.1 - r.2.2.1 +
        ((ar 2 r.2.1 - br 2 r.2.1) - (ar 1 r.2.1 - br 1 r.2.1) +
          (ar 0 r.2.1 - br 0 r.2.1))])
      (fun r => ![r.2.2, -r.2.2, -r.2.2 - r.2.2 +
        ((ab 2 r.2.1 - bb 2 r.2.1) - (ab 1 r.2.1 - bb 1 r.2.1) +
          (ab 0 r.2.1 - bb 0 r.2.1))])
  let st : Fin 3 → R → R ⊕ B := fun s x => ![.inl x, .inr (g x), .inl (E x)] s
  refine faces_stars τ ref X hX (V := ZMod 7) (E := Fin 3 × ZMod 7)
    (R := Red ⊕ Blue) (S := Fin 3 × ZMod 7 × R)
    (fun e => tl e.1 e.2) (fun e => hd e.1 e.2)
    ne (fun p q hpq => ?_) (fun e e' h => ?_)
    (fun r => ![j r, j r + 1, j r - 2]) (fun r => ?_)
    (fun r s => (s, j r)) (fun r s => ?_) (fun r s => ?_) cl aR bR (fun r => ?_) δ (fun r => ?_)
    (fun s => (s.1, s.2.1)) (fun s k => st k s.2.2)
    (fun s k => am k s.2.2) (fun s k => bm k s.2.2) (fun s => hm _)
    (fun s => ZMod.finEquiv 3 s.1) (fun s => d s.1 s.2.2) ?_ ?_
  · have sur : ∀ p q : ZMod 7, p ≠ q → ∃ r j, (tl r j = p ∧ hd r j = q) ∨
        (tl r j = q ∧ hd r j = p) := by decide
    obtain ⟨r, j, hh⟩ := sur p q hpq
    exact ⟨(r, j), hh⟩
  · refine ends.1 (Subtype.ext (Sym2.eq_iff.2 ?_))
    exact h
  · have : ∀ j : ZMod 7, Function.Injective ![j, j + 1, j - 2] := by decide
    exact this _
  · have : ∀ s j, tl s j = ![j, j + 1, j - 2] (sideTl s) := by decide
    exact this _ _
  · have : ∀ s j, hd s j = ![j, j + 1, j - 2] (sideHd s) := by decide
    exact this _ _
  · cases r
    · exact hr _
    · exact hb _
  · cases r <;> rfl
  · let e1 : (Red ⊕ Blue) × Fin 3 ⊕ Fin 3 × ZMod 7 × R ≃
        Red × Fin 3 ⊕ (Blue × Fin 3 ⊕ Fin 3 × ZMod 7 × R) :=
      (Equiv.sumCongr (Equiv.sumProdDistrib _ _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)
    convert (Equiv.prodAssoc (Fin 3) (ZMod 7) ((R ⊕ B) × ZMod 3)).symm.bijective.comp
      (hfin.comp e1.bijective) using 1
    funext t
    rcases t with (⟨r | r, k⟩ | t) <;> rfl
  · convert hinf using 1
    funext t
    rcases t with ⟨t, _ | _⟩ <;> rfl

end Lift

end HPA
