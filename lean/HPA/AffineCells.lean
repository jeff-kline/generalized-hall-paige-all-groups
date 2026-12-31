-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Affine
public import HPA.DivisionHP

/-! # Dividing and filling cells with a common complement (`all:aff`)

Rows, cells and stabilizers are as in `Division.divide`.  At the row vertex `v` the quotient
`π r v : U r v → Q r v` is the paper's "further quotient of `E = V / P`", a space over `ZMod p`
(the paper has `p = 2`); its kernel contains the preimage of `P`.  `exists_readings` chooses one form at each end of each cell,
distinct on incident edges; `aff_filling` takes such forms, killing the projections of the stabilizer and
factoring through the quotients.

`D r k` is the image of the edge stabilizer in `Q r k × Q r (k + 1)`.  The hypotheses on dimensions are
those of the paper, with only one of the two one-sided parts of `D r k` bounded.

The conclusion is an exact covering: there are rows of shifts whose edge labels run once through every
element of every cell, each occurrence of a cell staying in one level set of a reading which is trivial
on the kernels of the quotients.

The local matchings are those of `Division.residual_matching`; the complete mappings they need come from
the Hall–Paige theorem, which is a hypothesis (`Division.HallPaige`), applied to the kernel of `π r 0`,
assumed to contain a noncyclic `2`-subgroup. -/

@[expose] public section

universe u

namespace HPA

open Module Submodule HPT

namespace AffineCells

-- one module structure on subspaces: the one of `Submodule`
attribute [-instance] AddSubgroupClass.instZModModule

open Division

/-- A group containing a noncyclic `2`-subgroup has no nontrivial cyclic Sylow `2`-subgroup, so it has a
complete mapping by Hall–Paige. -/
theorem complete_of_noncyclic (hHP : HallPaige.{u}) {K : Type u} [Group K] [Finite K] (H : Subgroup K)
    (h2 : IsPGroup 2 H) (hc : ¬ IsCyclic H) : HasCompleteMapping K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine hHP K fun P hP => absurd ?_ hc
  obtain ⟨Q, hQ⟩ := h2.exists_le_sylow
  have : IsCyclic Q := by
    have e := Sylow.equiv P Q
    exact isCyclic_of_surjective (e : (P : Subgroup K) →* (Q : Subgroup K)) e.surjective
  exact isCyclic_of_injective (Subgroup.inclusion hQ) (Subgroup.inclusion_injective hQ)

/-- **The rows of one row of the collection.**  `F k` and `G k` are the two readings of edge `k`, which
factor through `fst` and `snd`; the sums `σ k` are prescribed. -/
theorem one_row {p : ℕ} [Fact p.Prime] (hHP : HallPaige.{u}) {U : Fin 3 → Type u} [∀ v, Group (U v)]
    [∀ v, Finite (U v)] {Q : Fin 3 → Type u} [∀ v, AddCommGroup (Q v)] [∀ v, Module (ZMod p) (Q v)]
    (π : ∀ v, U v →* Multiplicative (Q v)) (hπ : ∀ v, Function.Surjective (π v))
    (fst snd : ∀ v, Q v →ₗ[ZMod p] ZMod p)
    (hind : ∀ v, ∀ a b : ZMod p, (∀ x, a * fst v x + b * snd v x = 0) → a = 0 ∧ b = 0)
    (S : ∀ k : Fin 3, Subgroup (U k × U (k + 1)))
    (S1 : ∀ k, ∀ q ∈ S k, q.1 = 1 → q.2 = 1) (S2 : ∀ k, ∀ q ∈ S k, q.2 = 1 → q.1 = 1)
    (ownF : ∀ k, ∀ q ∈ S k, fst k (π k q.1).toAdd = 0)
    (ownG : ∀ k, ∀ q ∈ S k, snd (k + 1) (π (k + 1) q.2).toAdd = 0)
    (hU : ∀ v, Nat.card (U v) = Nat.card (U 0)) (hs : ∀ k, Nat.card (S k) = Nat.card (S 0))
    (D : ∀ k : Fin 3, Submodule (ZMod p) (Q k × Q (k + 1)))
    (hD : ∀ k z, z ∈ D k ↔ ∃ q ∈ S k, ((π k q.1).toAdd, (π (k + 1) q.2).toAdd) = z)
    (n d e : ℕ) (hn : ∀ v, finrank (ZMod p) (Q v) = n) (hen : e + 4 ≤ n)
    (hd : ∀ k, finrank (ZMod p) (D k) = d)
    (he : ∀ k, finrank (ZMod p) ((D k).comap (LinearMap.inr (ZMod p) (Q k) (Q (k + 1)))) ≤ e)
    (H : Subgroup (U 0)) (hH : H ≤ (π 0).ker) (h2 : IsPGroup 2 H) (hc : ¬ IsCyclic H)
    (σ : Fin 3 → ZMod p) :
    ∃ (T : Type u) (_ : Finite T) (u : T → ∀ v, U v), ∀ k,
      Function.Injective (fun t => (QuotientGroup.mk (u t k, u t (k + 1)) : (U k × U (k + 1)) ⧸ S k)) ∧
      (∀ t, fst k (π k (u t k)).toAdd + snd (k + 1) (π (k + 1) (u t (k + 1))).toAdd = σ k) ∧
      ∀ y : U k × U (k + 1), fst k (π k y.1).toAdd + snd (k + 1) (π (k + 1) y.2).toAdd = σ k →
        ∃ t, (QuotientGroup.mk (u t k, u t (k + 1)) : (U k × U (k + 1)) ⧸ S k) =
          QuotientGroup.mk y := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : ∀ v, Finite (Q v) := fun v =>
    have := Finite.of_surjective _ (hπ v)
    Finite.of_equiv _ Multiplicative.toAdd
  -- the kernels and the residual stabilizers
  let K : ∀ v, Subgroup (U v) := fun v => (π v).ker
  let T : ∀ k : Fin 3, Subgroup (K k × K (k + 1)) := fun k =>
    (S k).comap ((K k).subtype.prodMap (K (k + 1)).subtype)
  have cardQ : ∀ v, Nat.card (Q v) = p ^ n := fun v => by
    rw [natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hn]
  have cardK : ∀ v, Nat.card (K v) * p ^ n = Nat.card (U 0) := fun v => by
    have h := (π v).ker.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (π v) (hπ v)).toEquiv,
      Nat.card_congr Multiplicative.toAdd, cardQ, hU] at h
    rw [mul_comm]
    exact h.symm
  have pn : 0 < p ^ n := pow_pos (NeZero.pos p) n
  have eqK : ∀ v, Nat.card (K v) = Nat.card (K 0) := fun v =>
    Nat.eq_of_mul_eq_mul_right pn ((cardK v).trans (cardK 0).symm)
  have cardT : ∀ k, Nat.card (T k) * p ^ d = Nat.card (S 0) := by
    intro k
    let f : S k →* Multiplicative (D k) :=
      { toFun := fun q => Multiplicative.ofAdd ⟨((π k q.1.1).toAdd, (π (k + 1) q.1.2).toAdd),
          (hD k _).2 ⟨q.1, q.2, rfl⟩⟩
        map_one' := by
          apply Multiplicative.toAdd.injective
          exact Subtype.ext (Prod.ext (by simp) (by simp))
        map_mul' := fun x y => by
          apply Multiplicative.toAdd.injective
          exact Subtype.ext (Prod.ext (by simp) (by simp)) }
    have hf : Function.Surjective f := by
      intro z
      obtain ⟨q, hq, h⟩ := (hD k _).1 z.toAdd.2
      exact ⟨⟨q, hq⟩, Multiplicative.toAdd.injective (Subtype.ext h)⟩
    have ker : f.ker ≃ T k :=
      { toFun := fun q => by
          have h : f q.1 = 1 := q.2
          have h' := congrArg (fun z : Multiplicative (D k) => (z.toAdd : Q k × Q (k + 1))) h
          have a1 : π k q.1.1.1 = 1 := Multiplicative.toAdd.injective (congrArg Prod.fst h')
          have a2 : π (k + 1) q.1.1.2 = 1 := Multiplicative.toAdd.injective (congrArg Prod.snd h')
          exact ⟨(⟨q.1.1.1, a1⟩, ⟨q.1.1.2, a2⟩), q.1.2⟩
        invFun := fun t => ⟨⟨((t.1.1 : U k), (t.1.2 : U (k + 1))), t.2⟩, by
          have a1 : π k (t.1.1 : U k) = 1 := t.1.1.2
          have a2 : π (k + 1) (t.1.2 : U (k + 1)) = 1 := t.1.2.2
          apply Multiplicative.toAdd.injective
          refine Subtype.ext (Prod.ext ?_ ?_)
          · exact congrArg Multiplicative.toAdd a1
          · exact congrArg Multiplicative.toAdd a2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := f.ker.card_eq_card_quotient_mul_card_subgroup
    have cD : Nat.card (Multiplicative (D k)) = p ^ d := by
      rw [Nat.card_congr Multiplicative.toAdd, natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
        hd]
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv, cD,
      Nat.card_congr ker, hs] at h
    rw [mul_comm]
    exact h.symm
  have pd : 0 < p ^ d := pow_pos (NeZero.pos p) d
  have eqT : ∀ k, Nat.card (T k) = Nat.card (T 0) := fun k =>
    Nat.eq_of_mul_eq_mul_right pd ((cardT k).trans (cardT 0).symm)
  have g1 : ∀ k, ∀ q ∈ T k, q.1 = 1 → q.2 = 1 := fun k q hq h =>
    Subtype.ext (S1 k _ hq (congrArg Subtype.val h))
  have g2 : ∀ k, ∀ q ∈ T k, q.2 = 1 → q.1 = 1 := fun k q hq h =>
    Subtype.ext (S2 k _ hq (congrArg Subtype.val h))
  -- the local matching
  have hK : HasCompleteMapping (K 0) := by
    refine complete_of_noncyclic hHP (H.subgroupOf (K 0))
      (h2.of_equiv (Subgroup.subgroupOfEquivOfLe hH).symm) fun hcyc => hc ?_
    exact isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hH)
      (Subgroup.subgroupOfEquivOfLe hH).surjective
  have hT := complete_of_embedding hHP (S := T 0) (K := K 0)
    ((MonoidHom.fst (K 0) (K 1)).comp (T 0).subtype) (by
      rw [injective_iff_map_eq_one]
      intro q hq
      exact Subtype.ext (Prod.ext hq (g1 0 _ q.2 hq))) hK
  obtain ⟨R, hR, w2, w0, w1, m2, m0, m1⟩ := residual_matching (K0 := K 2) (K1 := K 0) (K2 := K 1)
    (T 2) (T 0) (T 1) (Nat.card (K 0)) (Nat.card (T 0)) (eqK 2) rfl (eqK 1) (eqT 2) rfl (eqT 1)
    (g1 2) (g2 2) (g1 0) (g2 0) (g1 1) (g2 1) hT
  let w : R → ∀ v, K v := fun t v => match v with
    | 0 => w0 t
    | 1 => w1 t
    | 2 => w2 t
  have mw : ∀ k, Function.Bijective (fun t =>
      (QuotientGroup.mk (w t k, w t (k + 1)) : (K k × K (k + 1)) ⧸ T k)) := by
    have three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    intro k
    rcases three k with rfl | rfl | rfl
    · exact m0
    · exact m1
    · exact m2
  -- the shifts
  choose q0 hq0 using fun v => Affine.surjective_two (fst v) (snd v) (hind v) (σ v) 0
  obtain ⟨W, W0, Wc⟩ := Affine.edge_cover fst snd hind n d e hn hen D (by
    intro k q hq
    obtain ⟨s, hs', rfl⟩ := (hD k q).1 hq
    change fst k (π k s.1).toAdd + snd (k + 1) (π (k + 1) s.2).toAdd = 0
    rw [ownF k s hs', ownG k s hs', add_zero]) hd he
  have base : ∀ k, fst k (q0 k) + snd (k + 1) (q0 (k + 1)) = σ k := fun k => by
    rw [(hq0 k).1, (hq0 (k + 1)).2, add_zero]
  choose lift hlift using fun v => hπ v
  let z : W → ∀ v, U v := fun x v => lift v (Multiplicative.ofAdd (q0 v + x.1 v))
  have πz : ∀ x v (t : K v), (π v (z x v * (t : U v))).toAdd = q0 v + x.1 v := fun x v t => by
    have h : π v (t : U v) = 1 := t.2
    simp only [z, map_mul, h, mul_one, hlift, toAdd_ofAdd]
  have val : ∀ (x : W) (k : Fin 3), fst k (q0 k + x.1 k) + snd (k + 1) (q0 (k + 1) + x.1 (k + 1)) =
      σ k := fun x k => by
    rw [map_add, map_add, add_add_add_comm, base, W0 x.1 x.2 k, add_zero]
  have : Finite W := inferInstance
  refine ⟨W × R, inferInstance, fun t v => z t.1 v * (w t.2 v : U v), fun k => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨x, t⟩ ⟨x', t'⟩ h
    have h' := QuotientGroup.eq.1 h
    have m : ((q0 k + x'.1 k, q0 (k + 1) + x'.1 (k + 1)) -
        (q0 k + x.1 k, q0 (k + 1) + x.1 (k + 1))) ∈ D k := by
      refine (hD k _).2 ⟨_, h', Prod.ext ?_ ?_⟩
      · change (π k ((z x k * (w t k : U k))⁻¹ * (z x' k * (w t' k : U k)))).toAdd = _
        rw [map_mul, map_inv, toAdd_mul, toAdd_inv, πz, πz, neg_add_eq_sub]
        rfl
      · change (π (k + 1) ((z x (k + 1) * (w t (k + 1) : U (k + 1)))⁻¹ *
          (z x' (k + 1) * (w t' (k + 1) : U (k + 1))))).toAdd = _
        rw [map_mul, map_inv, toAdd_mul, toAdd_inv, πz, πz, neg_add_eq_sub]
        rfl
    have xx : x = x' := by
      obtain ⟨y, -, uniq⟩ := Wc q0 k (q0 k + x'.1 k, q0 (k + 1) + x'.1 (k + 1))
        ((val x' k).trans (base k).symm)
      exact (uniq x m).trans (uniq x' (by simp)).symm
    subst xx
    refine Prod.ext rfl ((mw k).1 (QuotientGroup.eq.2 ?_))
    change ((((w t k)⁻¹ * w t' k : K k) : U k),
      (((w t (k + 1))⁻¹ * w t' (k + 1) : K (k + 1)) : U (k + 1))) ∈ S k
    have e : ((((w t k)⁻¹ * w t' k : K k) : U k),
        (((w t (k + 1))⁻¹ * w t' (k + 1) : K (k + 1)) : U (k + 1))) =
        (z x k * (w t k : U k), z x (k + 1) * (w t (k + 1) : U (k + 1)))⁻¹ *
          (z x k * (w t' k : U k), z x (k + 1) * (w t' (k + 1) : U (k + 1))) := by
      refine Prod.ext ?_ ?_ <;> simp [mul_assoc]
    rw [e]
    exact h'
  · rintro ⟨x, t⟩
    change fst k (π k (z x k * (w t k : U k))).toAdd +
      snd (k + 1) (π (k + 1) (z x (k + 1) * (w t (k + 1) : U (k + 1)))).toAdd = σ k
    rw [πz, πz]
    exact val x k
  · intro y hy
    obtain ⟨x, hx, -⟩ := Wc q0 k ((π k y.1).toAdd, (π (k + 1) y.2).toAdd) (hy.trans (base k).symm)
    obtain ⟨s, hsS, es⟩ := (hD k _).1 hx
    have e1 : (π k s.1).toAdd = (π k y.1).toAdd - (q0 k + x.1 k) := congrArg Prod.fst es
    have e2 : (π (k + 1) s.2).toAdd = (π (k + 1) y.2).toAdd - (q0 (k + 1) + x.1 (k + 1)) :=
      congrArg Prod.snd es
    have mem : ∀ v (y s : U v), (π v s).toAdd = (π v y).toAdd - (q0 v + x.1 v) →
        (z x v)⁻¹ * (y * s⁻¹) ∈ K v := by
      intro v y s h
      apply Multiplicative.toAdd.injective
      change (π v ((z x v)⁻¹ * (y * s⁻¹))).toAdd = 0
      have hz : (π v (z x v)).toAdd = q0 v + x.1 v := by simpa using πz x v 1
      rw [map_mul (π v), map_mul (π v), map_inv (π v), map_inv (π v), toAdd_mul, toAdd_mul, toAdd_inv, toAdd_inv, hz, h]
      abel
    let κ1 : K k := ⟨_, mem k y.1 s.1 e1⟩
    let κ2 : K (k + 1) := ⟨_, mem (k + 1) y.2 s.2 e2⟩
    obtain ⟨t, ht⟩ := (mw k).2 (QuotientGroup.mk (κ1, κ2))
    refine ⟨(x, t), QuotientGroup.eq.2 ?_⟩
    have m := QuotientGroup.eq.1 ht
    change ((((w t k)⁻¹ * κ1 : K k) : U k), (((w t (k + 1))⁻¹ * κ2 : K (k + 1)) : U (k + 1)))
      ∈ S k at m
    have e : (z x k * (w t k : U k), z x (k + 1) * (w t (k + 1) : U (k + 1)))⁻¹ * y =
        ((((w t k)⁻¹ * κ1 : K k) : U k), (((w t (k + 1))⁻¹ * κ2 : K (k + 1)) : U (k + 1))) * s := by
      refine Prod.ext ?_ ?_
      · change (z x k * (w t k : U k))⁻¹ * y.1 =
          (w t k : U k)⁻¹ * ((z x k)⁻¹ * (y.1 * s.1⁻¹)) * s.1
        group
      · change (z x (k + 1) * (w t (k + 1) : U (k + 1)))⁻¹ * y.2 =
          (w t (k + 1) : U (k + 1))⁻¹ * ((z x (k + 1))⁻¹ * (y.2 * s.2⁻¹)) * s.2
        group
    rw [e]
    exact mul_mem m hsS

/-- The image of an edge stabilizer in the two quotients. -/
def stabImage (p : ℕ) {V W Q Q' : Type u} [Group V] [Group W] [AddCommGroup Q] [AddCommGroup Q']
    [Module (ZMod p) Q] [Module (ZMod p) Q'] (π : V →* Multiplicative Q) (π' : W →* Multiplicative Q')
    (S : Subgroup (V × W)) : Submodule (ZMod p) (Q × Q') :=
  AddSubgroup.toZModSubmodule p
    { carrier := {z | ∃ q ∈ S, ((π q.1).toAdd, (π' q.2).toAdd) = z}
      zero_mem' := ⟨1, one_mem _, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, mul_mem hx hy, by simp⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x⁻¹, inv_mem hx, by simp⟩ }

/-- A form on `U` trivial on the kernel of `π` is a linear form on the quotient. -/
theorem descend {p : ℕ} [Fact p.Prime] {U Q : Type u} [Group U] [AddCommGroup Q] [Module (ZMod p) Q]
    (π : U →* Multiplicative Q) (hπ : Function.Surjective π) (F : U →* M p)
    (h : ∀ u, π u = 1 → F u = 1) :
    ∃ f : Q →ₗ[ZMod p] ZMod p, ∀ u, f (π u).toAdd = (F u).toAdd := by
  choose lift hlift using hπ
  have spec : ∀ u v : U, π u = π v → F u = F v := by
    intro u v e
    have := h (u⁻¹ * v) (by rw [map_mul, map_inv, e, inv_mul_cancel])
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  let f : Q →+ ZMod p := AddMonoidHom.mk' (fun q => (F (lift (Multiplicative.ofAdd q))).toAdd) (by
    intro x y
    have e : F (lift (Multiplicative.ofAdd (x + y))) =
        F (lift (Multiplicative.ofAdd x) * lift (Multiplicative.ofAdd y)) :=
      spec _ _ (by rw [map_mul, hlift, hlift, hlift, ofAdd_add])
    rw [e, map_mul, toAdd_mul])
  refine ⟨f.toZModLinearMap p, fun u => ?_⟩
  exact congrArg Multiplicative.toAdd (spec _ _ (hlift _))

/-- **The choice of the forms** (`all:aff`). If at each end of each cell two independent forms kill the
projection of the stabilizer, one form can be chosen at each end so that the two forms at every row vertex
are independent; the chosen form is trivial wherever the two given ones are. -/
theorem exists_readings {p : ℕ} [Fact p.Prime] {Row Cell : Type u} [Finite Row] [Finite Cell]
    (c : Row → Fin 3 → Cell) (A B : Cell → Type u) [∀ x, Group (A x)] [∀ x, Group (B x)]
    (U : Row → Fin 3 → Type u) [∀ r v, Group (U r v)]
    (a : ∀ r k, U r k ≃* A (c r k)) (b : ∀ r k, U r (k + 1) ≃* B (c r k))
    (hocc : ∀ x, Nat.card {t : Row × Fin 3 // c t.1 t.2 = x} = p)
    (gA hA : ∀ x, A x →* M p) (indA : ∀ x, Indep (gA x) (hA x))
    (gB hB : ∀ x, B x →* M p) (indB : ∀ x, Indep (gB x) (hB x)) :
    ∃ (fA : ∀ x, A x →* M p) (fB : ∀ x, B x →* M p),
      (∀ x y, gA x y = 1 → hA x y = 1 → fA x y = 1) ∧
      (∀ x y, gB x y = 1 → hB x y = 1 → fB x y = 1) ∧
      ∀ r k, Indep ((fA (c r (k + 1))).comp (a r (k + 1) : U r (k + 1) →* A (c r (k + 1))))
        ((fB (c r k)).comp (b r k : U r (k + 1) →* B (c r k))) := by
  classical
  let : ∀ i : Cell ⊕ Cell, Group (Sum.elim A B i) :=
    Sum.rec (fun x => inferInstanceAs (Group (A x))) (fun x => inferInstanceAs (Group (B x)))
  obtain ⟨φ, φk, -, φind⟩ := exists_forms (p := p) (Slot := Cell ⊕ Cell) (I := Row × Fin 3)
    (U := Sum.elim A B) (Sum.rec gA gB) (Sum.rec hA hB) (Sum.rec indA indB)
    (fun t => .inr (c t.1 t.2)) (fun t => .inl (c t.1 (t.2 + 1))) (fun _ => Sum.inr_ne_inl)
    (fun t => (b t.1 t.2).symm.trans (a t.1 (t.2 + 1))) (by
      rintro (x | x)
      · refine le_of_eq (Eq.trans (Nat.card_congr ?_) (hocc x))
        refine (Equiv.subtypeEquiv ((Equiv.refl Row).prodCongr (Equiv.addRight (1 : Fin 3)))
          fun t => ?_)
        simp
      · refine le_of_eq (Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)) (hocc x))
        simp)
  refine ⟨fun x => φ (.inl x), fun x => φ (.inr x), fun x => φk (.inl x), fun x => φk (.inr x),
    fun r k x y hxy => ?_⟩
  have := φind (r, k) y x fun z => by
    have h := hxy ((b r k).symm z)
    change x * (φ (.inl (c r (k + 1))) (a r (k + 1) ((b r k).symm z))).toAdd +
      y * (φ (.inr (c r k)) (b r k ((b r k).symm z))).toAdd = 0 at h
    have e : (b r k) ((b r k).symm z) = z := MulEquiv.apply_symm_apply _ _
    have h2 : x * (φ (.inl (c r (k + 1))) (a r (k + 1) ((b r k).symm z))).toAdd +
        y * (φ (.inr (c r k)) z).toAdd = 0 := by
      refine Eq.trans ?_ h
      rw [e]
    exact (add_comm _ _).trans h2
  exact this.symm

/-- **Dividing and filling cells** (`all:aff`).  The forms `fA`, `fB` are those of `exists_readings`, and
the quotients `π` are any further quotients on which they are still defined. -/
theorem aff_filling {p : ℕ} [Fact p.Prime] (hHP : HallPaige.{u}) {Row Cell : Type u} [Finite Row]
    [Finite Cell] (c : Row → Fin 3 → Cell) (A B : Cell → Type u) [∀ x, Group (A x)]
    [∀ x, Group (B x)] [∀ x, Finite (A x)] [∀ x, Finite (B x)] (U : Row → Fin 3 → Type u)
    [∀ r v, Group (U r v)] [∀ r v, Finite (U r v)]
    (a : ∀ r k, U r k ≃* A (c r k)) (b : ∀ r k, U r (k + 1) ≃* B (c r k))
    (S : ∀ x, Subgroup (A x × B x)) (hocc : ∀ x, Nat.card {t : Row × Fin 3 // c t.1 t.2 = x} = p)
    (hS1 : ∀ x, ∀ q ∈ S x, q.1 = 1 → q.2 = 1) (hS2 : ∀ x, ∀ q ∈ S x, q.2 = 1 → q.1 = 1)
    (hU : ∀ r v, Nat.card (U r v) = Nat.card (U r 0))
    (hs : ∀ r k, Nat.card (S (c r k)) = Nat.card (S (c r 0)))
    (Q : Row → Fin 3 → Type u) [∀ r v, AddCommGroup (Q r v)] [∀ r v, Module (ZMod p) (Q r v)]
    (π : ∀ r v, U r v →* Multiplicative (Q r v)) (hπ : ∀ r v, Function.Surjective (π r v))
    (fA : ∀ x, A x →* M p) (fB : ∀ x, B x →* M p)
    (kA : ∀ x, ∀ q ∈ S x, fA x q.1 = 1) (kB : ∀ x, ∀ q ∈ S x, fB x q.2 = 1)
    (ind0 : ∀ r k, Indep ((fA (c r (k + 1))).comp (a r (k + 1) : U r (k + 1) →* A (c r (k + 1))))
      ((fB (c r k)).comp (b r k : U r (k + 1) →* B (c r k))))
    (zA : ∀ r k u, π r k u = 1 → fA (c r k) (a r k u) = 1)
    (zB : ∀ r k u, π r (k + 1) u = 1 → fB (c r k) (b r k u) = 1)
    (n d e : Row → ℕ) (hn : ∀ r v, finrank (ZMod p) (Q r v) = n r) (hen : ∀ r, e r + 4 ≤ n r)
    (hd : ∀ r k, finrank (ZMod p) (stabImage p (π r k) (π r (k + 1)) ((S (c r k)).comap
      ((a r k : U r k →* A (c r k)).prodMap (b r k : U r (k + 1) →* B (c r k))))) = d r)
    (he : ∀ r k, finrank (ZMod p) ((stabImage p (π r k) (π r (k + 1)) ((S (c r k)).comap
      ((a r k : U r k →* A (c r k)).prodMap (b r k : U r (k + 1) →* B (c r k))))).comap
        (LinearMap.inr (ZMod p) (Q r k) (Q r (k + 1)))) ≤ e r)
    (hP : ∀ r, ∃ H : Subgroup (U r 0), H ≤ (π r 0).ker ∧ IsPGroup 2 H ∧ ¬ IsCyclic H) :
    ∃ (σ : Row → Fin 3 → ZMod p)
      (R : Type u) (_ : Finite R) (row : R → Row) (u : (t : R) → ∀ v, U (row t) v),
      (∀ r k r' k', c r k = c r' k' → σ r k = σ r' k' → r = r' ∧ k = k') ∧
      (∀ t k, (fA (c (row t) k) (a (row t) k (u t k))).toAdd +
        (fB (c (row t) k) (b (row t) k (u t (k + 1)))).toAdd = σ (row t) k) ∧
      Function.Bijective (fun z : R × Fin 3 => (⟨c (row z.1) z.2,
        QuotientGroup.mk (a (row z.1) z.2 (u z.1 z.2), b (row z.1) z.2 (u z.1 (z.2 + 1)))⟩ :
          Σ x, (A x × B x) ⧸ S x)) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have fib : ∀ x, Nonempty ({t : Row × Fin 3 // c t.1 t.2 = x} ≃ ZMod p) := by
    intro x
    have := Fintype.ofFinite {t : Row × Fin 3 // c t.1 t.2 = x}
    exact ⟨Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, hocc, ZMod.card])⟩
  let σf : ∀ x, {t : Row × Fin 3 // c t.1 t.2 = x} ≃ ZMod p := fun x => Classical.choice (fib x)
  let σ : Row → Fin 3 → ZMod p := fun r k => σf (c r k) ⟨(r, k), rfl⟩
  have σeq : ∀ x (t : Row × Fin 3) (h : c t.1 t.2 = x), σ t.1 t.2 = σf x ⟨t, h⟩ := by
    intro x t h
    subst h
    rfl
  have σinj : ∀ r k r' k', c r k = c r' k' → σ r k = σ r' k' → r = r' ∧ k = k' := by
    intro r k r' k' hc hσ
    have := (σeq (c r k) (r, k) rfl).symm.trans (hσ.trans (σeq (c r k) (r', k') hc.symm))
    exact Prod.mk.inj (congrArg Subtype.val ((σf (c r k)).injective this))
  have kill : ∀ x (y y' : A x × B x), y⁻¹ * y' ∈ S x →
      (fA x y.1).toAdd + (fB x y.2).toAdd = (fA x y'.1).toAdd + (fB x y'.2).toAdd := by
    intro x y y' h
    have h1 := kA x _ h
    have h2 := kB x _ h
    change fA x (y.1⁻¹ * y'.1) = 1 at h1
    change fB x (y.2⁻¹ * y'.2) = 1 at h2
    rw [map_mul, map_inv, inv_mul_eq_one] at h1 h2
    rw [h1, h2]
  let rd : ∀ x, (A x × B x) ⧸ S x → ZMod p := fun x q =>
    Quotient.liftOn' q (fun y => (fA x y.1).toAdd + (fB x y.2).toAdd) fun y y' h =>
      kill x y y' (QuotientGroup.leftRel_apply.1 h)
  have one : ∀ r, ∃ (T : Type u) (_ : Finite T) (u : T → ∀ v, U r v), ∀ k,
      Function.Injective (fun t => (QuotientGroup.mk (a r k (u t k), b r k (u t (k + 1))) :
        (A (c r k) × B (c r k)) ⧸ S (c r k))) ∧
      (∀ t, (fA (c r k) (a r k (u t k))).toAdd + (fB (c r k) (b r k (u t (k + 1)))).toAdd = σ r k) ∧
      ∀ q : (A (c r k) × B (c r k)) ⧸ S (c r k), rd _ q = σ r k →
        ∃ t, (QuotientGroup.mk (a r k (u t k), b r k (u t (k + 1))) :
          (A (c r k) × B (c r k)) ⧸ S (c r k)) = q := by
    intro r
    let F : ∀ k, U r k →* M p := fun k => (fA (c r k)).comp (a r k : U r k →* A (c r k))
    let G : ∀ k, U r (k + 1) →* M p := fun k =>
      (fB (c r k)).comp (b r k : U r (k + 1) →* B (c r k))
    choose fst hfst using fun k => descend (π r k) (hπ r k) (F k) (zA r k)
    choose snd' hsnd using fun k => descend (π r (k + 1)) (hπ r (k + 1)) (G k) (zB r k)
    have ind : ∀ k, ∀ x y : ZMod p, (∀ q, x * fst (k + 1) q + y * snd' k q = 0) → x = 0 ∧ y = 0 := by
      intro k x y hxy
      refine ind0 r k x y fun z => ?_
      have h := hxy (π r (k + 1) z).toAdd
      rwa [hfst, hsnd] at h
    let snd : ∀ v, Q r v →ₗ[ZMod p] ZMod p := fun v => match v with
      | 0 => snd' 2
      | 1 => snd' 0
      | 2 => snd' 1
    have three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    have esnd : ∀ k, snd (k + 1) = snd' k := by
      intro k
      rcases three k with rfl | rfl | rfl <;> rfl
    have hind : ∀ v, ∀ x y : ZMod p, (∀ q, x * fst v q + y * snd v q = 0) → x = 0 ∧ y = 0 := by
      intro v
      obtain ⟨k, rfl⟩ : ∃ k : Fin 3, v = k + 1 :=
        ⟨v - 1, (sub_add_cancel v 1).symm⟩
      rw [esnd]
      exact ind k
    let S' : ∀ k, Subgroup (U r k × U r (k + 1)) := fun k =>
      (S (c r k)).comap ((a r k : U r k →* A (c r k)).prodMap (b r k : U r (k + 1) →* B (c r k)))
    have S'1 : ∀ k, ∀ q ∈ S' k, q.1 = 1 → q.2 = 1 := fun k q hq h =>
      (b r k).injective ((hS1 _ _ hq (show a r k q.1 = 1 by rw [h, map_one])).trans
        (map_one (b r k)).symm)
    have S'2 : ∀ k, ∀ q ∈ S' k, q.2 = 1 → q.1 = 1 := fun k q hq h =>
      (a r k).injective ((hS2 _ _ hq (show b r k q.2 = 1 by rw [h, map_one])).trans
        (map_one (a r k)).symm)
    have cS : ∀ k, Nat.card (S' k) = Nat.card (S (c r k)) := by
      intro k
      let α : U r k × U r (k + 1) ≃* A (c r k) × B (c r k) := (a r k).prodCongr (b r k)
      have e : S' k = (S (c r k)).comap (α : U r k × U r (k + 1) →* A (c r k) × B (c r k)) := rfl
      rw [e, Subgroup.comap_equiv_eq_map_symm]
      exact (Nat.card_congr (α.symm.subgroupMap (S (c r k))).toEquiv).symm
    obtain ⟨H, hH, h2, hc⟩ := hP r
    obtain ⟨T, hT, u, hu⟩ := one_row hHP (U := U r) (Q := Q r) (π r) (hπ r) fst snd hind S' S'1 S'2
      (fun k q hq => by
        rw [hfst]
        exact congrArg Multiplicative.toAdd (kA _ _ hq))
      (fun k q hq => by
        rw [esnd, hsnd]
        exact congrArg Multiplicative.toAdd (kB _ _ hq))
      (hU r) (fun k => by rw [cS, cS]; exact hs r k)
      (fun k => stabImage p (π r k) (π r (k + 1)) (S' k)) (fun _ _ => Iff.rfl)
      (n r) (d r) (e r) (hn r) (hen r) (hd r) (he r) H hH h2 hc (σ r)
    have rdg : ∀ k (y : U r k × U r (k + 1)),
        (fst k (π r k y.1).toAdd + snd (k + 1) (π r (k + 1) y.2).toAdd) =
          (fA (c r k) (a r k y.1)).toAdd + (fB (c r k) (b r k y.2)).toAdd := by
      intro k y
      rw [esnd, hfst, hsnd]
      rfl
    refine ⟨T, hT, u, fun k => ?_⟩
    obtain ⟨inj, sm, sur⟩ := hu k
    refine ⟨fun t t' h => inj (QuotientGroup.eq.2 ?_), fun t => ?_, fun q hq => ?_⟩
    · have := QuotientGroup.eq.1 h
      change (a r k ((u t k)⁻¹ * u t' k), b r k ((u t (k + 1))⁻¹ * u t' (k + 1))) ∈ S (c r k)
      rwa [map_mul, map_mul, map_inv, map_inv]
    · exact (rdg k (u t k, u t (k + 1))).symm.trans (sm t)
    · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      change (fA (c r k) y.1).toAdd + (fB (c r k) y.2).toAdd = σ r k at hq
      obtain ⟨t, ht⟩ := sur ((a r k).symm y.1, (b r k).symm y.2) (by
        rw [rdg]
        dsimp only
        rwa [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])
      refine ⟨t, QuotientGroup.eq.2 ?_⟩
      have := QuotientGroup.eq.1 ht
      change (a r k ((u t k)⁻¹ * (a r k).symm y.1),
        b r k ((u t (k + 1))⁻¹ * (b r k).symm y.2)) ∈ S (c r k) at this
      rw [map_mul, map_mul, map_inv, map_inv, MulEquiv.apply_symm_apply,
        MulEquiv.apply_symm_apply] at this
      exact this
  choose T hT u hu using one
  refine ⟨σ, Σ r, T r, inferInstance, Sigma.fst, fun t => u t.1 t.2, σinj,
    fun t k => (hu t.1 k).2.1 t.2, ?_, ?_⟩
  · rintro ⟨⟨r, t⟩, k⟩ ⟨⟨r', t'⟩, k'⟩ h
    have hc : c r k = c r' k' := congrArg Sigma.fst h
    have hσ : σ r k = σ r' k' := by
      have := congrArg (fun q : Σ x, (A x × B x) ⧸ S x => rd q.1 q.2) h
      exact ((hu r k).2.1 t).symm.trans (this.trans ((hu r' k').2.1 t'))
    obtain ⟨rfl, rfl⟩ := σinj r k r' k' hc hσ
    have := (hu r k).1 (eq_of_heq (Sigma.mk.inj h).2)
    exact congrArg (fun t => ((⟨r, t⟩ : Σ r, T r), k)) this
  · rintro ⟨x, q⟩
    let t := (σf x).symm (rd x q)
    obtain ⟨⟨⟨r, k⟩, hx⟩, ht⟩ : ∃ t' : {t : Row × Fin 3 // c t.1 t.2 = x}, t' = t := ⟨t, rfl⟩
    subst hx
    have : rd (c r k) q = σ r k := by
      rw [σeq (c r k) (r, k) rfl, ht]
      exact ((σf _).apply_symm_apply _).symm
    obtain ⟨t', ht'⟩ := (hu r k).2.2 q this
    exact ⟨(⟨r, t'⟩, k), Sigma.ext rfl (heq_of_eq ht')⟩

end AffineCells

end HPA

end
