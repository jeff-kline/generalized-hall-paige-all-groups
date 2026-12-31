-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Biset

/-! # Lists from flexible halves (`all:halves`), the list part

Proved here: the full list of `all:halves` at group level (`full_list`), the rows of one flexible half over
an oriented matching (`half_list`), and the combinatorial step that prescribes one colour half on each spoke
and leaves a regular remainder (`prescribed_halves`).

The colouring of the targets by the cycles of `g` and the fillings on four and six points are in
`HPA/HalvesFill.lean`. -/

@[expose] public section

universe u

namespace HPA

open HPT

namespace Halves

variable {G : Type u} [Group G]

/-- The base of `all:halves` in coordinates: with `ψ` from the complete mapping of `P`, the elements
`(bj j * p) y (ck k * θ (ψ p))⁻¹` run once through `H y H`. -/
theorem exists_base_formula {J K : Type u} [Finite J] [Finite K] (H : Subgroup G) [Finite H] (y : G)
    (P : Subgroup H) (hP : ∀ p : H, p ∈ P ↔ y⁻¹ * (p : G) * y ∈ H) (θ : P → H)
    (hθ : ∀ p : P, ((θ p : H) : G) = y⁻¹ * ((p : H) : G) * y) (hD : HasCompleteMapping P)
    (bj : J → H) (ck : K → H) (hb : Function.Bijective fun t : J × P => bj t.1 * (t.2 : H))
    (hc : Function.Bijective fun t : K × P => ck t.1 * θ t.2) :
    ∃ ψ : P → P, Function.Bijective ψ ∧
      (∀ b : H, Nat.card {e : J × K × P // bj e.1 * (e.2.2 : H) = b} = Nat.card K) ∧
      (∀ c : H, Nat.card {e : J × K × P // ck e.2.1 * θ (ψ e.2.2) = c} = Nat.card J) ∧
      Set.BijOn (fun e : J × K × P =>
        ((bj e.1 * (e.2.2 : H) : H) : G) * y * ((ck e.2.1 * θ (ψ e.2.2) : H) : G)⁻¹) Set.univ
        (cell H H y) := by
  obtain ⟨f, hf, hfm⟩ := hD
  let ψ : P → P := fun p => (f p⁻¹)⁻¹
  have hψ : Function.Bijective ψ := (Equiv.inv P).bijective.comp (hf.comp (Equiv.inv P).bijective)
  have hπ : Function.Bijective fun p : P => p * (ψ p)⁻¹ := by
    have e : (fun p : P => p * (ψ p)⁻¹) = (fun x => x⁻¹ * f x) ∘ (Equiv.inv P) := by
      funext p
      simp [ψ]
    rw [e]
    exact hfm.comp (Equiv.inv P).bijective
  let β : J × K × P → H := fun e => bj e.1 * (e.2.2 : H)
  let γ : J × K × P → H := fun e => ck e.2.1 * θ (ψ e.2.2)
  have val : ∀ e : J × K × P, (β e : G) * y * (γ e : G)⁻¹ =
      (bj e.1 : G) * ((((e.2.2 * (ψ e.2.2)⁻¹ : P) : H)) : G) * y * (ck e.2.1 : G)⁻¹ := by
    intro e
    simp only [β, γ, Subgroup.coe_mul, InvMemClass.coe_inv, hθ]
    group
  have θmul : ∀ p q : P, θ (p * q) = θ p * θ q := by
    intro p q
    apply Subtype.ext
    rw [Subgroup.coe_mul, hθ, hθ, hθ, Subgroup.coe_mul, Subgroup.coe_mul]
    group
  refine ⟨ψ, hψ, ?_⟩
  change (∀ b : H, Nat.card {e // β e = b} = Nat.card K) ∧ (∀ c : H, Nat.card {e // γ e = c} = Nat.card J) ∧
    Set.BijOn (fun e => (β e : G) * y * (γ e : G)⁻¹) Set.univ (cell H H y)
  refine ⟨fun b => ?_, fun c => ?_, fun e _ => ?_, ?_, ?_⟩
  · obtain ⟨⟨j, p⟩, h⟩ := hb.2 b
    have : ∀ e : J × K × P, β e = b ↔ e.1 = j ∧ e.2.2 = p := fun e => by
      constructor
      · intro he
        have := hb.1 (a₁ := (e.1, e.2.2)) (a₂ := (j, p)) (he.trans h.symm)
        exact Prod.mk.inj this
      · rintro ⟨h1, h2⟩
        simp only [β, h1, h2]
        exact h
    exact Nat.card_congr
      { toFun := fun e => e.1.2.1
        invFun := fun k => ⟨(j, k, p), (this _).2 ⟨rfl, rfl⟩⟩
        left_inv := fun e => by
          obtain ⟨h1, h2⟩ := (this e.1).1 e.2
          exact Subtype.ext (Prod.ext h1.symm (Prod.ext rfl h2.symm))
        right_inv := fun _ => rfl }
  · obtain ⟨⟨k, q⟩, h⟩ := hc.2 c
    obtain ⟨p, hp⟩ := hψ.2 q
    have : ∀ e : J × K × P, γ e = c ↔ e.2.1 = k ∧ e.2.2 = p := fun e => by
      constructor
      · intro he
        have := hc.1 (a₁ := (e.2.1, ψ e.2.2)) (a₂ := (k, q)) (he.trans h.symm)
        obtain ⟨h1, h2⟩ := Prod.mk.inj this
        exact ⟨h1, hψ.1 (h2.trans hp.symm)⟩
      · rintro ⟨h1, h2⟩
        simp only [γ, h1, h2, hp]
        exact h
    exact Nat.card_congr
      { toFun := fun e => e.1.1
        invFun := fun j => ⟨(j, k, p), (this _).2 ⟨rfl, rfl⟩⟩
        left_inv := fun e => by
          obtain ⟨h1, h2⟩ := (this e.1).1 e.2
          exact Subtype.ext (Prod.ext rfl (Prod.ext h1.symm h2.symm))
        right_inv := fun _ => rfl }
  · exact ⟨(β e : G), (β e).2, (γ e : G)⁻¹, inv_mem (γ e).2, rfl⟩
  · rintro ⟨j, k, p⟩ _ ⟨j', k', p'⟩ _ h
    simp only [val] at h
    obtain ⟨q, hq⟩ : ∃ q, q = p * (ψ p)⁻¹ := ⟨_, rfl⟩
    obtain ⟨q', hq'⟩ : ∃ q', q' = p' * (ψ p')⁻¹ := ⟨_, rfl⟩
    rw [← hq, ← hq'] at h
    -- `m = q'⁻¹ … q` lies in `P`
    obtain ⟨m, hm⟩ : ∃ m : H, m = (q' : H)⁻¹ * (bj j')⁻¹ * bj j * (q : H) := ⟨_, rfl⟩
    have key : y⁻¹ * (m : G) * y = (ck k' : G)⁻¹ * (ck k : G) := by
      have h' := congrArg (fun t => y⁻¹ * ((q' : H) : G)⁻¹ * (bj j' : G)⁻¹ * t * (ck k : G)) h
      simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at h'
      simp only [hm, Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc]
      exact h'
    have mP : m ∈ P := (hP m).2 (key ▸ mul_mem (inv_mem (ck k').2) (ck k).2)
    have e1 : bj j * ((1 : P) : H) = bj j' * ((q' * ⟨m, mP⟩ * q⁻¹ : P) : H) := by
      simp only [OneMemClass.coe_one, mul_one, Subgroup.coe_mul, InvMemClass.coe_inv, hm]
      group
    obtain ⟨rfl, e2⟩ := Prod.mk.inj (hb.1 (a₁ := (j, 1)) (a₂ := (j', q' * ⟨m, mP⟩ * q⁻¹)) e1)
    have mq : (⟨m, mP⟩ : P) = q'⁻¹ * q := by
      have := congrArg (fun t => q'⁻¹ * t * q) e2
      simpa [mul_assoc] using this.symm
    have e3 : ck k * θ 1 = ck k' * θ ⟨m, mP⟩ := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, hθ, hθ]
      change (ck k : G) * (y⁻¹ * 1 * y) = (ck k' : G) * (y⁻¹ * (m : G) * y)
      rw [key]
      group
    obtain ⟨rfl, e4⟩ := Prod.mk.inj (hc.1 (a₁ := (k, 1)) (a₂ := (k', ⟨m, mP⟩)) e3)
    have : q = q' := by
      rw [← e4] at mq
      exact (inv_mul_eq_one.1 mq.symm).symm
    have : p = p' := hπ.1 (show p * (ψ p)⁻¹ = p' * (ψ p')⁻¹ by rw [← hq, ← hq', this])
    subst this
    rfl
  · rintro g ⟨h, hh, h', hh', rfl⟩
    obtain ⟨⟨j, p1⟩, e1⟩ := hb.2 ⟨h, hh⟩
    obtain ⟨⟨k, p2⟩, e2⟩ := hc.2 (θ p1 * ⟨h', hh'⟩)⁻¹
    obtain ⟨p, hp⟩ := hπ.2 p2⁻¹
    refine ⟨(j, k, p), Set.mem_univ _, ?_⟩
    have a := congrArg (fun t : H => (t : G)) e1
    have b := congrArg (fun t : H => (t : G)) e2
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, hθ] at a b
    have b' : (ck k : G)⁻¹ = (y⁻¹ * ((p2 : H) : G) * y) * ((y⁻¹ * ((p1 : H) : G) * y) * h') := by
      have := congrArg Inv.inv b
      rw [mul_inv_rev, inv_inv] at this
      exact inv_mul_eq_iff_eq_mul.1 this
    change (β (j, k, p) : G) * y * (γ (j, k, p) : G)⁻¹ = h * y * h'
    change p * (ψ p)⁻¹ = p2⁻¹ at hp
    rw [val]
    change (bj j : G) * (((p * (ψ p)⁻¹ : P) : H) : G) * y * (ck k : G)⁻¹ = h * y * h'
    rw [hp, b', ← a]
    simp only [InvMemClass.coe_inv]
    group

/-- The base of `all:halves`: representatives `b y c⁻¹` of the double coset `H y H`, each element once,
in which every `b` of `H` occurs `|K|` times and every `c` occurs `|J|` times. Here `P = H ∩ y H y⁻¹`,
`θ p = y⁻¹ p y`, and `bj`, `ck` are representatives of `H / P` and of `H / θ(P)`. -/
theorem exists_base {J K : Type u} [Finite J] [Finite K] (H : Subgroup G) [Finite H] (y : G)
    (P : Subgroup H) (hP : ∀ p : H, p ∈ P ↔ y⁻¹ * (p : G) * y ∈ H) (θ : P → H)
    (hθ : ∀ p : P, ((θ p : H) : G) = y⁻¹ * ((p : H) : G) * y) (hD : HasCompleteMapping P)
    (bj : J → H) (ck : K → H) (hb : Function.Bijective fun t : J × P => bj t.1 * (t.2 : H))
    (hc : Function.Bijective fun t : K × P => ck t.1 * θ t.2) :
    ∃ β γ : J × K × P → H,
      (∀ b : H, Nat.card {e // β e = b} = Nat.card K) ∧
      (∀ c : H, Nat.card {e // γ e = c} = Nat.card J) ∧
      Set.BijOn (fun e => (β e : G) * y * (γ e : G)⁻¹) Set.univ (cell H H y) := by
  obtain ⟨ψ, -, h1, h2, h3⟩ := exists_base_formula H y P hP θ hθ hD bj ck hb hc
  exact ⟨_, _, h1, h2, h3⟩

/-- **The full list of `all:halves`.** Let `x y = z`. Let `a i ∈ H` be such that the `a i x H` run once
through the cosets in `H x H`, and likewise the `a i z H` in `H z H` (a simultaneous transversal; the
oriented matching of the lemma is not needed here), with `|I| = |H : P|`. If `P = H ∩ y H y⁻¹` has a complete mapping then there are `|I| |H|`
product triples exhausting `H x H`, `H y H` and `H z H`, each element once. -/
theorem full_list {I J K : Type u} [Finite I] [Finite J] [Finite K] (H : Subgroup G) [Finite H]
    (x y z : G) (hxyz : x * y = z) (a : I → H)
    (hx : Set.BijOn (fun t : I × H => (a t.1 : G) * x * (t.2 : G)⁻¹) Set.univ (cell H H x))
    (hz : Set.BijOn (fun t : I × H => (a t.1 : G) * z * (t.2 : G)⁻¹) Set.univ (cell H H z))
    (P : Subgroup H) (hP : ∀ p : H, p ∈ P ↔ y⁻¹ * (p : G) * y ∈ H) (θ : P → H)
    (hθ : ∀ p : P, ((θ p : H) : G) = y⁻¹ * ((p : H) : G) * y) (hD : HasCompleteMapping P)
    (bj : J → H) (ck : K → H) (hb : Function.Bijective fun t : J × P => bj t.1 * (t.2 : H))
    (hc : Function.Bijective fun t : K × P => ck t.1 * θ t.2)
    (hJ : Nat.card J = Nat.card I) (hK : Nat.card K = Nat.card I) :
    ∃ c : I × H → H,
      (∀ r : I × H, ((a r.1 : G) * x * (r.2 : G)⁻¹) * ((r.2 : G) * y * (c r : G)⁻¹) =
        (a r.1 : G) * z * (c r : G)⁻¹) ∧
      Set.BijOn (fun r : I × H => (a r.1 : G) * x * (r.2 : G)⁻¹) Set.univ (cell H H x) ∧
      Set.BijOn (fun r : I × H => (r.2 : G) * y * (c r : G)⁻¹) Set.univ (cell H H y) ∧
      Set.BijOn (fun r : I × H => (a r.1 : G) * z * (c r : G)⁻¹) Set.univ (cell H H z) := by
  obtain ⟨β, γ, hβ, hγ, hbase⟩ := exists_base H y P hP θ hθ hD bj ck hb hc
  obtain ⟨col, h1, h2⟩ := Biset.exists_edge_colouring (Nat.card I) (J × K × P) β γ
    (fun b => (hβ b).trans hK) (fun c => (hγ c).trans hJ)
  let e := Finite.equivFin I
  -- the edge with first end `b` and colour `i`
  have ex : ∀ r : I × H, ∃ d, β d = r.2 ∧ col d = e r.1 := fun r => by
    obtain ⟨d, hd⟩ := h1.2 (r.2, e r.1)
    exact ⟨d, (Prod.mk.inj hd).1, (Prod.mk.inj hd).2⟩
  choose d d1 d2 using ex
  have hd : Function.Bijective d := by
    refine ⟨fun r r' h => ?_, fun w => ?_⟩
    · have a1 : r.2 = r'.2 := by rw [← d1 r, ← d1 r', h]
      have a2 : r.1 = r'.1 := e.injective (by rw [← d2 r, ← d2 r', h])
      exact Prod.ext a2 a1
    · refine ⟨(e.symm (col w), β w), h1.1 (Prod.ext (d1 _) ?_)⟩
      change col (d (e.symm (col w), β w)) = col w
      rw [d2, Equiv.apply_symm_apply]
  have hac : Function.Bijective fun r : I × H => (r.1, γ (d r)) := by
    refine ⟨fun r r' h => ?_, fun w => ?_⟩
    · obtain ⟨h3, h4⟩ := Prod.mk.inj h
      have : d r = d r' := h2.1 (Prod.ext h4 (by
        change col (d r) = col (d r')
        rw [d2, d2, h3]))
      exact hd.1 this
    · obtain ⟨v, hv⟩ := h2.2 (w.2, e w.1)
      obtain ⟨v1, v2⟩ := Prod.mk.inj hv
      obtain ⟨r, rfl⟩ := hd.2 v
      rw [d2] at v2
      exact ⟨r, Prod.ext (e.injective v2) v1⟩
  have hy : Set.BijOn (fun r : I × H => (r.2 : G) * y * (γ (d r) : G)⁻¹) Set.univ (cell H H y) := by
    have : (fun r : I × H => (r.2 : G) * y * (γ (d r) : G)⁻¹) =
        (fun w => (β w : G) * y * (γ w : G)⁻¹) ∘ d := by
      funext r
      simp only [Function.comp_apply, d1]
    rw [this]
    exact hbase.comp (Set.bijOn_univ.2 hd)
  refine ⟨fun r => γ (d r), fun r => ?_, hx, hy, ?_⟩
  · rw [← hxyz]
    group
  · exact hz.comp (Set.bijOn_univ.2 hac)

/-- **A flexible half.** Let `a i x H`, `a i z H` (`i ∈ I`) be an oriented matching: together they run once
through the targets of `X`. Let `E` be representatives of base elements `b y c⁻¹` in which every `b` and
every `c` of `H` occurs `|I|` times. Then there are product rows, one for each element of `E`, whose base
runs through `E` and whose two spokes together run once through `X`. -/
theorem half_list {I E : Type u} [Finite I] [Finite E] (H : Subgroup G) [Finite H] (x y z : G)
    (hxyz : x * y = z) (a : I → H) (X : Set G)
    (hX : Set.BijOn (Sum.elim (fun t : I × H => (a t.1 : G) * x * (t.2 : G)⁻¹)
      (fun t : I × H => (a t.1 : G) * z * (t.2 : G)⁻¹)) Set.univ X)
    (β γ : E → H) (hβ : ∀ b : H, Nat.card {d // β d = b} = Nat.card I)
    (hγ : ∀ c : H, Nat.card {d // γ d = c} = Nat.card I) :
    ∃ (i : E → I),
      (∀ d, ((a (i d) : G) * x * (β d : G)⁻¹) * ((β d : G) * y * (γ d : G)⁻¹) =
        (a (i d) : G) * z * (γ d : G)⁻¹) ∧
      Set.BijOn (Sum.elim (fun d => (a (i d) : G) * x * (β d : G)⁻¹)
        (fun d => (a (i d) : G) * z * (γ d : G)⁻¹)) Set.univ X := by
  obtain ⟨col, h1, h2⟩ := Biset.exists_edge_colouring (Nat.card I) E β γ hβ hγ
  let e := Finite.equivFin I
  refine ⟨fun d => e.symm (col d), fun d => by rw [← hxyz]; group, ?_⟩
  have left : Function.Bijective fun d => (e.symm (col d), β d) :=
    by
      have s : Function.Bijective fun d => (col d, β d) :=
        (Equiv.prodComm _ _).bijective.comp h1
      exact (Equiv.prodCongr e.symm (Equiv.refl _)).bijective.comp s
  have right : Function.Bijective fun d => (e.symm (col d), γ d) := by
    have s : Function.Bijective fun d => (col d, γ d) := (Equiv.prodComm _ _).bijective.comp h2
    exact (Equiv.prodCongr e.symm (Equiv.refl _)).bijective.comp s
  have comp := hX.comp (Set.bijOn_univ.2 (Function.Bijective.sumMap left right))
  refine comp.congr fun d _ => ?_
  cases d <;> rfl

/-- **Prescribing the halves.** `E` is a graph between `B` and `C` in which every vertex has `n`
neighbours of each colour, and `u, v` are requests for `2 n` spokes, each colour requested `n` times. Then
there are disjoint perfect matchings `M i` from the colour class `u i` of `B` to the colour class `v i` of
`C`, and every vertex is left with exactly `n` unused edges. -/
theorem prescribed_halves {B C E I : Type u} [Finite B] [Finite C] [Finite E] [Finite I] (n : ℕ)
    (s : E → B) (t : E → C) (β : B → Bool) (γ : C → Bool)
    (hB : ∀ b δ, Nat.card {e // s e = b ∧ γ (t e) = δ} = n)
    (hC : ∀ c α, Nat.card {e // t e = c ∧ β (s e) = α} = n)
    (u v : I → Bool) (hu : ∀ α, Nat.card {i // u i = α} = n) (hv : ∀ α, Nat.card {i // v i = α} = n) :
    ∃ M : I → Set E,
      (∀ i, Set.BijOn s (M i) {b | β b = u i}) ∧ (∀ i, Set.BijOn t (M i) {c | γ c = v i}) ∧
      (∀ i j e, e ∈ M i → e ∈ M j → i = j) ∧
      (∀ b, Nat.card {e // s e = b ∧ ∀ i, e ∉ M i} = n) ∧
      (∀ c, Nat.card {e // t e = c ∧ ∀ i, e ∉ M i} = n) := by
  classical
  -- one edge colouring for each of the four blocks
  have block : ∀ α δ, ∃ col : {e : E // β (s e) = α ∧ γ (t e) = δ} → Fin n,
      Function.Bijective (fun k => ((⟨s k.1, k.2.1⟩ : {b // β b = α}), col k)) ∧
      Function.Bijective (fun k => ((⟨t k.1, k.2.2⟩ : {c // γ c = δ}), col k)) := by
    intro α δ
    refine Biset.exists_edge_colouring n _ _ _ (fun b => ?_) fun c => ?_
    · rw [← hB b.1 δ]
      exact Nat.card_congr
        { toFun := fun k => ⟨k.1.1, Subtype.mk.inj k.2, k.1.2.2⟩
          invFun := fun e => ⟨⟨e.1, (by rw [e.2.1]; exact b.2), e.2.2⟩, Subtype.ext e.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · rw [← hC c.1 α]
      exact Nat.card_congr
        { toFun := fun k => ⟨k.1.1, Subtype.mk.inj k.2, k.1.2.1⟩
          invFun := fun e => ⟨⟨e.1, e.2.2, (by rw [e.2.1]; exact c.2)⟩, Subtype.ext e.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  choose col h1 h2 using block
  -- the requests of one block receive different colours
  have slot : ∃ σ : I → Fin n, ∀ i j, u i = u j → σ i = σ j → i = j := by
    have : ∀ α, Nonempty ({i // u i = α} ≃ Fin n) := fun α =>
      ⟨(Finite.equivFin _).trans (finCongr (hu α))⟩
    let f := fun α => Classical.choice (this α)
    refine ⟨fun i => f (u i) ⟨i, rfl⟩, fun i j h hs => ?_⟩
    have key : ∀ α (h : u j = α), f (u j) ⟨j, rfl⟩ = f α ⟨j, h⟩ := by
      intro α h
      subst h
      rfl
    change f (u i) ⟨i, rfl⟩ = f (u j) ⟨j, rfl⟩ at hs
    rw [key (u i) h.symm] at hs
    exact Subtype.mk.inj ((f (u i)).injective hs)
  obtain ⟨σ, hσ⟩ := slot
  let M : I → Set E := fun i =>
    {e | ∃ h : β (s e) = u i ∧ γ (t e) = v i, col (u i) (v i) ⟨e, h⟩ = σ i}
  have sM : ∀ i, Set.BijOn s (M i) {b | β b = u i} := by
    intro i
    refine ⟨fun e he => he.1.1, fun e ⟨h, hc⟩ e' ⟨h', hc'⟩ he => ?_, fun b hb => ?_⟩
    · have := (h1 (u i) (v i)).1 (a₁ := ⟨e, h⟩) (a₂ := ⟨e', h'⟩)
        (Prod.ext (Subtype.ext he) (hc.trans hc'.symm))
      exact Subtype.mk.inj this
    · obtain ⟨k, hk⟩ := (h1 (u i) (v i)).2 (⟨b, hb⟩, σ i)
      obtain ⟨k1, k2⟩ := Prod.mk.inj hk
      exact ⟨k.1, ⟨k.2, k2⟩, Subtype.mk.inj k1⟩
  have tM : ∀ i, Set.BijOn t (M i) {c | γ c = v i} := by
    intro i
    refine ⟨fun e he => he.1.2, fun e ⟨h, hc⟩ e' ⟨h', hc'⟩ he => ?_, fun c hc => ?_⟩
    · have := (h2 (u i) (v i)).1 (a₁ := ⟨e, h⟩) (a₂ := ⟨e', h'⟩)
        (Prod.ext (Subtype.ext he) (hc.trans hc'.symm))
      exact Subtype.mk.inj this
    · obtain ⟨k, hk⟩ := (h2 (u i) (v i)).2 (⟨c, hc⟩, σ i)
      obtain ⟨k1, k2⟩ := Prod.mk.inj hk
      exact ⟨k.1, ⟨k.2, k2⟩, Subtype.mk.inj k1⟩
  have disj : ∀ i j e, e ∈ M i → e ∈ M j → i = j := by
    rintro i j e ⟨hi, ci⟩ ⟨hj, cj⟩
    have a : u i = u j := hi.1.symm.trans hj.1
    have b : v i = v j := hi.2.symm.trans hj.2
    have key : ∀ α δ (h : β (s e) = α ∧ γ (t e) = δ) α' δ' (h' : β (s e) = α' ∧ γ (t e) = δ'),
        α = α' → δ = δ' → col α δ ⟨e, h⟩ = col α' δ' ⟨e, h'⟩ := by
      rintro α δ h α' δ' h' rfl rfl
      rfl
    exact hσ i j a (ci.symm.trans ((key _ _ hi _ _ hj a b).trans cj))
  have split : ∀ (w q : E → Prop),
      Nat.card {e // w e ∧ q e} + Nat.card {e // w e ∧ ¬ q e} = Nat.card {e // w e} := by
    intro w q
    rw [← Nat.card_sum]
    exact Nat.card_congr ((Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter w q).symm
      (Equiv.subtypeSubtypeEquivSubtypeInter w fun e => ¬ q e).symm).trans
      (Equiv.sumCompl fun e : {e // w e} => q e.1))
  have two : ∀ (w : E → Prop) (κ : E → Bool), (∀ δ, Nat.card {e // w e ∧ κ e = δ} = n) →
      Nat.card {e // w e} = n + n := by
    intro w κ h
    have e : Nat.card {e // w e ∧ ¬ κ e = true} = n := by
      rw [← h false]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun e => by rw [Bool.not_eq_true])
    rw [← split w fun e => κ e = true, h true, e]
  have rest : ∀ (w : E → Prop), Nat.card {e // w e} = n + n →
      Nat.card {e // w e ∧ ∃ i, e ∈ M i} = n → Nat.card {e // w e ∧ ∀ i, e ∉ M i} = n := by
    intro w h1 h2
    have h := split w fun e => ∃ i, e ∈ M i
    have e : Nat.card {e // w e ∧ ¬ ∃ i, e ∈ M i} = Nat.card {e // w e ∧ ∀ i, e ∉ M i} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun e => and_congr_right' not_exists)
    omega
  have used : ∀ (w : E → Prop) (q : I → Bool) (α : Bool), Nat.card {i // q i = α} = n →
      (∀ i, q i = α → ∃! e, w e ∧ e ∈ M i) → (∀ i e, w e → e ∈ M i → q i = α) →
      Nat.card {e // w e ∧ ∃ i, e ∈ M i} = n := by
    intro w q α hq ex back
    rw [← hq]
    choose f hf uniq using fun i : {i // q i = α} => ex i.1 i.2
    refine (Nat.card_congr (Equiv.ofBijective
      (fun i => (⟨f i, (hf i).1, i.1, (hf i).2⟩ : {e // w e ∧ ∃ i, e ∈ M i})) ⟨?_, ?_⟩)).symm
    · intro i j h
      have h' : f i = f j := Subtype.mk.inj h
      exact Subtype.ext (disj _ _ _ (hf i).2 (h' ▸ (hf j).2))
    · rintro ⟨e, he, i, hi⟩
      exact ⟨⟨i, back i e he hi⟩, Subtype.ext (uniq _ e ⟨he, hi⟩).symm⟩
  refine ⟨M, sM, tM, disj, fun b => ?_, fun c => ?_⟩
  · refine rest _ (two (fun e => s e = b) (fun e => γ (t e)) (hB b))
      (used _ u (β b) (hu _) (fun i hi => ?_) ?_)
    · obtain ⟨e, he, hs⟩ := (sM i).surjOn (show β b = u i from hi.symm)
      exact ⟨e, ⟨hs, he⟩, fun e' h => (sM i).injOn h.2 he (h.1.trans hs.symm)⟩
    · intro i e hs he
      rw [← hs]
      exact ((sM i).mapsTo he).symm
  · refine rest _ (two (fun e => t e = c) (fun e => β (s e)) (hC c))
      (used _ v (γ c) (hv _) (fun i hi => ?_) ?_)
    · obtain ⟨e, he, ht⟩ := (tM i).surjOn (show γ c = v i from hi.symm)
      exact ⟨e, ⟨ht, he⟩, fun e' h => (tM i).injOn h.2 he (h.1.trans ht.symm)⟩
    · intro i e ht he
      rw [← ht]
      exact ((tM i).mapsTo he).symm

end Halves

end HPA

end
