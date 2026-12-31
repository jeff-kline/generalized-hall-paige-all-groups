-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Definitions
public import Mathlib.Data.ZMod.Basic
public import HPA.Biset

/-! # Dividing the occurrences of cells (`all:divide`)

A row is a triangle with vertices `v : Fin 3`; edge `k` joins the vertices `k` and `k + 1`. Vertex `v`
has a finite shift group `U v` with two linearly independent homomorphisms to `ZMod p`: `fst v`, the
reading of the edge `v`, and `snd v`, the reading of the edge `v + 2 = v - 1`. A free cell on edge `k`
is `U k × U (k + 1)`, and its part `s` consists of the pairs whose two readings sum to `s`.

Proved here, for every prime `p`: a list of rows fills the chosen part on all three edges at once, and if
`p` rows carry each sum once on each edge then every pair of shifts is used exactly once.

The first part of the file (`divide_free`) takes the readings as data. The theorem `divide`, further down,
allows cells with stabilizers and chooses the readings; `HPA/DivisionHP.lean` states it with the
hypothesis of the paper, assuming the Hall–Paige theorem. -/

@[expose] public section

universe u

namespace HPA

namespace Division

variable {p : ℕ} [Fact p.Prime]

/-- Two linearly independent homomorphisms to `ZMod p` take every pair of values. -/
theorem surjective_pair {U : Type u} [Group U] (f g : U →* Multiplicative (ZMod p))
    (hind : ∀ a b : ZMod p, (∀ u, a * (f u).toAdd + b * (g u).toAdd = 0) → a = 0 ∧ b = 0)
    (c d : ZMod p) : ∃ u, (f u).toAdd = c ∧ (g u).toAdd = d := by
  let R : AddSubgroup (ZMod p × ZMod p) :=
    { carrier := Set.range fun u => ((f u).toAdd, (g u).toAdd)
      zero_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨w, rfl⟩
        exact ⟨u * w, by simp⟩
      neg_mem' := by
        rintro _ ⟨u, rfl⟩
        exact ⟨u⁻¹, by simp⟩ }
  let M : Submodule (ZMod p) (ZMod p × ZMod p) := AddSubgroup.toZModSubmodule p R
  suffices h : (c, d) ∈ M by
    obtain ⟨u, hu⟩ := (show (c, d) ∈ R from h)
    exact ⟨u, congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  by_contra hne
  obtain ⟨F, hF, hle⟩ := Submodule.exists_le_ker_of_notMem hne
  have hFv : ∀ x y : ZMod p, F (x, y) = F (1, 0) * x + F (0, 1) * y := by
    intro x y
    have e : ((x, y) : ZMod p × ZMod p) = x • (1, 0) + y • (0, 1) := by simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm x, mul_comm y]
  obtain ⟨h1, h2⟩ := hind (F (1, 0)) (F (0, 1)) fun u => by
    rw [← hFv]
    exact hle (show _ ∈ R from ⟨u, rfl⟩)
  exact hF (by rw [hFv, h1, h2, zero_mul, zero_mul, add_zero])

/-- Coordinates on a shift group: the two readings and a third coordinate in `ZMod n`, where
`n = |U| / p ^ 2` is the order of the common kernel. -/
theorem exists_coordinates {U : Type u} [Group U] [Finite U] (f g : U →* Multiplicative (ZMod p))
    (hind : ∀ a b : ZMod p, (∀ u, a * (f u).toAdd + b * (g u).toAdd = 0) → a = 0 ∧ b = 0)
    (n : ℕ) [NeZero n] (hn : Nat.card U = p * p * n) :
    ∃ κ : U → ZMod n, Function.Bijective fun u => ((f u).toAdd, (g u).toAdd, κ u) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let Φ := f.prod g
  have hΦ : Function.Surjective Φ := by
    rintro ⟨c, d⟩
    obtain ⟨u, h1, h2⟩ := surjective_pair f g hind c.toAdd d.toAdd
    exact ⟨u, Prod.ext (Multiplicative.toAdd.injective h1) (Multiplicative.toAdd.injective h2)⟩
  have hker : Nat.card Φ.ker = n := by
    have h := Φ.ker.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective Φ hΦ).toEquiv, Nat.card_prod,
      show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p, hn] at h
    exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (NeZero.pos p) (NeZero.pos p)) h).symm
  have := Fintype.ofFinite Φ.ker
  let e : Φ.ker ≃ ZMod n := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, hker, ZMod.card])
  choose σ hσ using hΦ
  have hmem : ∀ u, (σ (Φ u))⁻¹ * u ∈ Φ.ker := fun u => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hσ, inv_mul_cancel]
  have hbij : Function.Bijective fun u => ((f u).toAdd, (g u).toAdd, e ⟨_, hmem u⟩) := by
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun u w h => ?_, ?_⟩
    · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hu : Φ u = Φ w :=
        Prod.ext (Multiplicative.toAdd.injective h1) (Multiplicative.toAdd.injective h2)
      rw [hu] at h3
      exact mul_left_cancel h3
    · rw [hn, Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, mul_assoc]
  exact ⟨fun u => e ⟨_, hmem u⟩, hbij⟩

/-- **The rows of one occurrence.** For every choice `s` of a sum on each edge there is a set of rows
`u`, one shift at each vertex, whose projection to each edge `k` is a bijection onto the part `s k` of the
free cell `U k × U (k + 1)`. -/
theorem exists_part_rows {U : Fin 3 → Type u} [∀ v, Group (U v)] [∀ v, Finite (U v)]
    (fst snd : ∀ v, U v →* Multiplicative (ZMod p))
    (hind : ∀ v, ∀ a b : ZMod p, (∀ u, a * (fst v u).toAdd + b * (snd v u).toAdd = 0) →
      a = 0 ∧ b = 0)
    (n : ℕ) [NeZero n] (hn : ∀ v, Nat.card (U v) = p * p * n) :
    ∃ rows : (Fin 3 → ZMod p) → Set (∀ v, U v), ∀ s k,
      Set.BijOn (fun u => (u k, u (k + 1))) (rows s)
        {q | (fst k q.1).toAdd + (snd (k + 1) q.2).toAdd = s k} := by
  choose κ hκ using fun v => exists_coordinates (fst v) (snd v) (hind v) n (hn v)
  refine ⟨fun s => {u | (∀ k, (fst k (u k)).toAdd + (snd (k + 1) (u (k + 1))).toAdd = s k) ∧
    κ 0 (u 0) + κ 1 (u 1) + κ 2 (u 2) = 0}, fun s k => ⟨fun u hu => hu.1 k, ?_, ?_⟩⟩
  · rintro u ⟨hu, hu0⟩ w ⟨hw, hw0⟩ h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h
    have key : u (k + 2) = w (k + 2) := by
      refine (hκ (k + 2)).1 (Prod.ext ?_ (Prod.ext ?_ ?_))
      · have a := hu (k + 2)
        have b := hw (k + 2)
        rw [(by decide : ∀ k : Fin 3, k + 2 + 1 = k) k] at a b
        rw [h0] at a
        exact add_right_cancel (a.trans b.symm)
      · have a := hu (k + 1)
        have b := hw (k + 1)
        rw [(by decide : ∀ k : Fin 3, k + 1 + 1 = k + 2) k] at a b
        rw [h1] at a
        exact add_left_cancel (a.trans b.symm)
      · change κ (k + 2) (u (k + 2)) = κ (k + 2) (w (k + 2))
        have e := hu0.trans hw0.symm
        fin_cases k
        · change u 0 = w 0 at h0
          change u 1 = w 1 at h1
          rw [h0, h1] at e
          exact add_left_cancel e
        · change u 1 = w 1 at h0
          change u 2 = w 2 at h1
          rw [h0, h1] at e
          exact add_right_cancel (add_right_cancel e)
        · change u 2 = w 2 at h0
          change u 0 = w 0 at h1
          rw [h0, h1] at e
          exact add_left_cancel (add_right_cancel e)
    funext v
    have three : ∀ k v : Fin 3, v = k ∨ v = k + 1 ∨ v = k + 2 := by decide
    rcases three k v with rfl | rfl | rfl
    exacts [h0, h1, key]
  · rintro ⟨a, b⟩ hab
    change (fst k a).toAdd + (snd (k + 1) b).toAdd = s k at hab
    obtain ⟨c, hc⟩ := (hκ (k + 2)).2
      (s (k + 2) - (snd k a).toAdd, s (k + 1) - (fst (k + 1) b).toAdd, -(κ k a) - κ (k + 1) b)
    simp only [Prod.mk.injEq] at hc
    obtain ⟨c1, c2, c3⟩ := hc
    fin_cases k
    · let u : ∀ v, U v := Fin.cons a (Fin.cons b (Fin.cons c finZeroElim))
      refine ⟨u, ⟨fun j => ?_, ?_⟩, rfl⟩
      · fin_cases j
        · exact hab
        · exact eq_sub_iff_add_eq'.1 c2
        · exact eq_sub_iff_add_eq.1 c1
      · change κ 0 a + κ 1 b + κ 2 c = 0
        change κ 2 c = -(κ 0 a) - κ 1 b at c3
        rw [c3]
        abel
    · let u : ∀ v, U v := Fin.cons c (Fin.cons a (Fin.cons b finZeroElim))
      refine ⟨u, ⟨fun j => ?_, ?_⟩, rfl⟩
      · fin_cases j
        · exact eq_sub_iff_add_eq.1 c1
        · exact hab
        · exact eq_sub_iff_add_eq'.1 c2
      · change κ 0 c + κ 1 a + κ 2 b = 0
        change κ 0 c = -(κ 1 a) - κ 2 b at c3
        rw [c3]
        abel
    · let u : ∀ v, U v := Fin.cons b (Fin.cons c (Fin.cons a finZeroElim))
      refine ⟨u, ⟨fun j => ?_, ?_⟩, rfl⟩
      · fin_cases j
        · exact eq_sub_iff_add_eq'.1 c2
        · exact eq_sub_iff_add_eq.1 c1
        · exact hab
      · change κ 0 b + κ 1 c + κ 2 a = 0
        change κ 1 c = -(κ 2 a) - κ 0 b at c3
        rw [c3]
        abel

/-- **Dividing `p` occurrences of free cells.** Let the occurrence `t` carry the sum `σ k t` on the edge
`k`, where each `σ k` is a bijection (each sum once). There are rows for all occurrences such that on every
edge `k`: occurrence `t` fills exactly its part, and all occurrences together use every element of the free
cell `U k × U (k + 1)` exactly once. -/
theorem divide_free {U : Fin 3 → Type u} [∀ v, Group (U v)] [∀ v, Finite (U v)]
    (fst snd : ∀ v, U v →* Multiplicative (ZMod p))
    (hind : ∀ v, ∀ a b : ZMod p, (∀ u, a * (fst v u).toAdd + b * (snd v u).toAdd = 0) →
      a = 0 ∧ b = 0)
    (n : ℕ) [NeZero n] (hn : ∀ v, Nat.card (U v) = p * p * n)
    (σ : Fin 3 → ZMod p ≃ ZMod p) :
    ∃ rows : ZMod p → Set (∀ v, U v),
      (∀ t k, Set.BijOn (fun u => (u k, u (k + 1))) (rows t)
        {q | (fst k q.1).toAdd + (snd (k + 1) q.2).toAdd = σ k t}) ∧
      ∀ k, Set.BijOn (fun r : ZMod p × (∀ v, U v) => (r.2 k, r.2 (k + 1)))
        {r | r.2 ∈ rows r.1} Set.univ := by
  obtain ⟨R, hR⟩ := exists_part_rows fst snd hind n hn
  refine ⟨fun t => R fun k => σ k t, fun t k => hR _ k, fun k => ⟨Set.mapsTo_univ _ _, ?_, ?_⟩⟩
  · rintro ⟨t, u⟩ hu ⟨t', u'⟩ hu' h
    change (u k, u (k + 1)) = (u' k, u' (k + 1)) at h
    have a := (hR _ k).mapsTo hu
    have b := (hR _ k).mapsTo hu'
    change (fst k (u k)).toAdd + (snd (k + 1) (u (k + 1))).toAdd = σ k t at a
    change (fst k (u' k)).toAdd + (snd (k + 1) (u' (k + 1))).toAdd = σ k t' at b
    obtain ⟨h0, h1⟩ := Prod.mk.inj h
    rw [h0, h1, b] at a
    obtain rfl := (σ k).injective a
    have e : u' = u := (hR (fun j => σ j t') k).injOn (x₁ := u') (x₂ := u) hu' hu h.symm
    rw [e]
  · rintro q -
    obtain ⟨u, hu, e⟩ := (hR (fun j => σ j ((σ k).symm
      ((fst k q.1).toAdd + (snd (k + 1) q.2).toAdd))) k).surjOn
      (show q ∈ {q : U k × U (k + 1) | _} from ((σ k).apply_symm_apply _).symm)
    exact ⟨(_, u), hu, e⟩

/-! ## Cells with stabilizers, and the readings derived (`all:divide`)

A cell has its own two coordinate groups `A x` and `B x` and a stabilizer `S x ≤ A x × B x`; its
elements are the left cosets. A row `r` uses the cells `c r k`, `k : Fin 3`; its edge `k` joins the
vertices `k` and `k + 1`, whose shift groups are identified with the coordinate groups by `a r k` and
`b r k`. -/

open HPT

/-- `M` is the group of order `p` in which the readings take values. -/
abbrev M (p : ℕ) := Multiplicative (ZMod p)

/-- Two homomorphisms to `ZMod p` that are linearly independent. -/
def Indep {U : Type u} [Group U] (f g : U →* M p) : Prop :=
  ∀ a b : ZMod p, (∀ u, a * (f u).toAdd + b * (g u).toAdd = 0) → a = 0 ∧ b = 0

/-- Among `p + 1` pairwise independent forms spanned by `g` and `h`, at most one is dependent on a given
nonzero form, so `p` constraints can be avoided. -/
theorem exists_form {U : Type u} [Group U] (g h : U →* M p) (hgh : Indep g h) {ι : Type*}
    (N : Finset ι) (hN : N.card ≤ p) (F : ι → U →* M p) (hF : ∀ i ∈ N, ∃ u, F i u ≠ 1) :
    ∃ f : U →* M p, (∀ u, g u = 1 → h u = 1 → f u = 1) ∧ (∃ u, f u ≠ 1) ∧ ∀ i ∈ N, Indep f (F i) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- coefficients of the candidates
  let co : Option (ZMod p) → ZMod p × ZMod p := fun o => o.elim (1, 0) fun i => (i, 1)
  let f : Option (ZMod p) → U →* M p := fun o =>
    { toFun := fun u => .ofAdd ((co o).1 * (g u).toAdd + (co o).2 * (h u).toAdd)
      map_one' := by simp
      map_mul' := fun x y => by
        rw [← ofAdd_add]
        congr 1
        simp only [map_mul, toAdd_mul]
        ring }
  have fa : ∀ o u, (f o u).toAdd = (co o).1 * (g u).toAdd + (co o).2 * (h u).toAdd :=
    fun _ _ => rfl
  have nz : ∀ o, ∃ u, (f o u).toAdd ≠ 0 := by
    intro o
    by_contra hc
    have z : ∀ u, (co o).1 * (g u).toAdd + (co o).2 * (h u).toAdd = 0 := fun u => by
      rw [← fa]
      exact not_not.1 fun hu => hc ⟨u, hu⟩
    obtain ⟨h1, h2⟩ := hgh _ _ z
    cases o
    · exact one_ne_zero h1
    · exact one_ne_zero h2
  have pick : ∃ o, ∀ i ∈ N, Indep (f o) (F i) := by
    by_contra hc
    have bad : ∀ o : Option (ZMod p), ∃ i ∈ N, ¬ Indep (f o) (F i) := by
      intro o
      by_contra ho
      exact hc ⟨o, fun i hi => not_not.1 fun hni => ho ⟨i, hi, hni⟩⟩
    choose i hi hdep using bad
    have inj : Function.Injective fun o => (⟨i o, hi o⟩ : N) := by
      intro o o' e
      have e : i o = i o' := congrArg Subtype.val e
      -- both candidates are multiples of the same form
      have prop : ∀ o, ¬ Indep (f o) (F (i o)) → (∃ u, F (i o) u ≠ 1) →
          ∃ l : ZMod p, ∀ u, (F (i o) u).toAdd = l * (f o u).toAdd := by
        intro o hd hne
        simp only [Indep, not_forall] at hd
        obtain ⟨x, y, hxy, hne0⟩ := hd
        have hy : y ≠ 0 := by
          intro hy
          obtain ⟨u, hu⟩ := nz o
          have := hxy u
          rw [hy, zero_mul, add_zero] at this
          exact hne0 ⟨(mul_eq_zero.1 this).resolve_right hu, hy⟩
        refine ⟨-x * y⁻¹, fun u => ?_⟩
        have := hxy u
        have e : y * (F (i o) u).toAdd = -(x * (f o u).toAdd) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]
          exact this
        calc (F (i o) u).toAdd = y⁻¹ * (y * (F (i o) u).toAdd) := by rw [inv_mul_cancel_left₀ hy]
          _ = -x * y⁻¹ * (f o u).toAdd := by rw [e]; ring
      obtain ⟨l, hl⟩ := prop o (hdep o) (hF _ (hi o))
      obtain ⟨l', hl'⟩ := prop o' (hdep o') (hF _ (hi o'))
      have l0 : l ≠ 0 := by
        intro h0
        obtain ⟨u, hu⟩ := hF _ (hi o)
        refine hu (Multiplicative.toAdd.injective ?_)
        rw [hl, h0, zero_mul, toAdd_one]
      have z : ∀ u, (l * (co o).1 - l' * (co o').1) * (g u).toAdd +
          (l * (co o).2 - l' * (co o').2) * (h u).toAdd = 0 := by
        intro u
        have := (hl u).symm.trans (e ▸ hl' u)
        rw [fa, fa] at this
        linear_combination this
      obtain ⟨z1, z2⟩ := hgh _ _ z
      rw [sub_eq_zero] at z1 z2
      cases o with
      | none =>
        cases o' with
        | none => rfl
        | some j =>
          change l * 0 = l' * 1 at z2
          change l * 1 = l' * j at z1
          rw [mul_zero, mul_one] at z2
          rw [← z2, zero_mul, mul_one] at z1
          exact absurd z1 l0
      | some j =>
        cases o' with
        | none =>
          change l * 1 = l' * 0 at z2
          rw [mul_one, mul_zero] at z2
          exact absurd z2 l0
        | some j' =>
          change l * 1 = l' * 1 at z2
          change l * j = l' * j' at z1
          rw [mul_one, mul_one] at z2
          rw [← z2] at z1
          rw [mul_left_cancel₀ l0 z1]
    have := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_option, ZMod.card, Fintype.card_coe] at this
    omega
  obtain ⟨o, ho⟩ := pick
  obtain ⟨u0, hu0⟩ := nz o
  refine ⟨f o, fun u hg hh => Multiplicative.toAdd.injective ?_,
    ⟨u0, fun h1 => hu0 (by rw [h1, toAdd_one])⟩, ho⟩
  rw [fa, hg, hh, toAdd_one, mul_zero, mul_zero, add_zero]

/-- Greedy choice of one form on every slot: the incidences `t` join the slots `s1 t` and `s2 t` with
identified groups, every slot is on at most `p` incidences and has two independent forms. -/
theorem exists_forms {Slot I : Type*} [Finite Slot] [Finite I] (U : Slot → Type u) [∀ i, Group (U i)]
    (g h : ∀ i, U i →* M p) (hgh : ∀ i, Indep (g i) (h i)) (s1 s2 : I → Slot) (hne : ∀ t, s1 t ≠ s2 t)
    (e : ∀ t, U (s1 t) ≃* U (s2 t)) (deg : ∀ i, Nat.card {t // s1 t = i ∨ s2 t = i} ≤ p) :
    ∃ f : ∀ i, U i →* M p, (∀ i u, g i u = 1 → h i u = 1 → f i u = 1) ∧
      (∀ i, ∃ u, f i u ≠ 1) ∧ ∀ t, Indep (f (s1 t)) ((f (s2 t)).comp (e t : U (s1 t) →* U (s2 t))) := by
  classical
  have := Fintype.ofFinite Slot
  have := Fintype.ofFinite I
  have flip : ∀ t (f : U (s1 t) →* M p) (f' : U (s2 t) →* M p),
      Indep f' (f.comp ((e t).symm : U (s2 t) →* U (s1 t))) →
      Indep f (f'.comp (e t : U (s1 t) →* U (s2 t))) := by
    intro t f f' hi a b hab
    have := hi b a fun u => by
      have := hab ((e t).symm u)
      simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulEquiv.apply_symm_apply] at this ⊢
      rw [add_comm]
      exact this
    exact this.symm
  have key : ∀ s : Finset Slot, ∃ f : ∀ i, U i →* M p,
      (∀ i ∈ s, (∀ u, g i u = 1 → h i u = 1 → f i u = 1) ∧ ∃ u, f i u ≠ 1) ∧
      ∀ t, s1 t ∈ s → s2 t ∈ s →
        Indep (f (s1 t)) ((f (s2 t)).comp (e t : U (s1 t) →* U (s2 t))) := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨g, by simp, by simp⟩
    | insert i s his ih =>
      obtain ⟨f, f1, f2⟩ := ih
      let F : I → U i →* M p := fun t =>
        if h : s1 t = i then h ▸ (f (s2 t)).comp (e t : U (s1 t) →* U (s2 t))
        else if h' : s2 t = i then h' ▸ (f (s1 t)).comp ((e t).symm : U (s2 t) →* U (s1 t))
        else 1
      have F1 : ∀ t (h : s1 t = i) (fi : U i →* M p), Indep fi (F t) →
          Indep (h ▸ fi : U (s1 t) →* M p) ((f (s2 t)).comp (e t : U (s1 t) →* U (s2 t))) := by
        intro t h fi hi
        subst h
        have e1 : F t = (f (s2 t)).comp (e t : U (s1 t) →* U (s2 t)) := dite_eq_left rfl
        rwa [e1] at hi
      have F2 : ∀ t (h : s2 t = i) (fi : U i →* M p), Indep fi (F t) →
          Indep (h ▸ fi : U (s2 t) →* M p) ((f (s1 t)).comp ((e t).symm : U (s2 t) →* U (s1 t))) := by
        intro t h fi hi
        subst h
        have e2 : F t = (f (s1 t)).comp ((e t).symm : U (s2 t) →* U (s1 t)) :=
          (dite_eq_right (hne t)).trans (dite_eq_left rfl)
        rwa [e2] at hi
      let N := Finset.univ.filter fun t => (s1 t = i ∧ s2 t ∈ s) ∨ (s2 t = i ∧ s1 t ∈ s)
      have Ncard : N.card ≤ p := by
        refine le_trans ?_ (deg i)
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Finset.card_le_card fun t ht => ?_
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht.imp And.left And.left
      have hF : ∀ t ∈ N, ∃ u, F t u ≠ 1 := by
        intro t ht
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases ht with ⟨h, hs⟩ | ⟨h, hs⟩
        · obtain ⟨u, hu⟩ := (f1 _ hs).2
          subst h
          refine ⟨(e t).symm u, ?_⟩
          have e1 : F t = (f (s2 t)).comp (e t : U (s1 t) →* U (s2 t)) := dite_eq_left rfl
          rw [e1]
          change f (s2 t) (e t ((e t).symm u)) ≠ 1
          rwa [MulEquiv.apply_symm_apply]
        · obtain ⟨u, hu⟩ := (f1 _ hs).2
          subst h
          refine ⟨e t u, ?_⟩
          have e2 : F t = (f (s1 t)).comp ((e t).symm : U (s2 t) →* U (s1 t)) :=
            (dite_eq_right (hne t)).trans (dite_eq_left rfl)
          rw [e2]
          change f (s1 t) ((e t).symm (e t u)) ≠ 1
          rwa [MulEquiv.symm_apply_apply]
      obtain ⟨fi, k1, fine, k2⟩ := exists_form (g i) (h i) (hgh i) N Ncard F hF
      refine ⟨Function.update f i fi, fun j hj => ?_, fun t h1 h2 => ?_⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [Function.update_self]
          exact ⟨k1, fine⟩
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj his)]
          exact f1 j hj
      · rcases Finset.mem_insert.1 h1 with e1 | h1' <;> rcases Finset.mem_insert.1 h2 with e2 | h2'
        · exact absurd (e1.trans e2.symm) (hne t)
        · have hN : t ∈ N := by
            simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl ⟨e1, h2'⟩
          have u1 : Function.update f i fi (s1 t) = (e1 ▸ fi : U (s1 t) →* M p) := by
            subst e1
            exact Function.update_self ..
          rw [u1, Function.update_of_ne (ne_of_mem_of_not_mem h2' his)]
          exact F1 t e1 fi (k2 t hN)
        · have hN : t ∈ N := by
            simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr ⟨e2, h1'⟩
          have u2 : Function.update f i fi (s2 t) = (e2 ▸ fi : U (s2 t) →* M p) := by
            subst e2
            exact Function.update_self ..
          rw [u2, Function.update_of_ne (ne_of_mem_of_not_mem h1' his)]
          exact flip t _ _ (F2 t e2 fi (k2 t hN))
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem h1' his),
            Function.update_of_ne (ne_of_mem_of_not_mem h2' his)]
          exact f2 t h1' h2'
  obtain ⟨f, f1, f2⟩ := key Finset.univ
  exact ⟨f, fun i => (f1 i (Finset.mem_univ _)).1, fun i => (f1 i (Finset.mem_univ _)).2,
    fun t => f2 t (Finset.mem_univ _) (Finset.mem_univ _)⟩

/-- Rows for three subgroups of `K × K` which are graphs: each edge projection runs once through the
cosets, given a complete mapping on the stabilizer of the edge `1` (or its product with a cyclic group). -/
theorem residual_matching {K0 K1 K2 : Type u} [Group K0] [Group K1] [Group K2] [Finite K0]
    [Finite K1] [Finite K2] (S0 : Subgroup (K0 × K1)) (S1 : Subgroup (K1 × K2))
    (S2 : Subgroup (K2 × K0)) (n s : ℕ) (n0 : Nat.card K0 = n) (n1 : Nat.card K1 = n)
    (n2 : Nat.card K2 = n) (c0 : Nat.card S0 = s) (c1 : Nat.card S1 = s) (c2 : Nat.card S2 = s)
    (g0 : ∀ q ∈ S0, q.1 = 1 → q.2 = 1) (g0' : ∀ q ∈ S0, q.2 = 1 → q.1 = 1)
    (g1 : ∀ q ∈ S1, q.1 = 1 → q.2 = 1) (g1' : ∀ q ∈ S1, q.2 = 1 → q.1 = 1)
    (g2 : ∀ q ∈ S2, q.1 = 1 → q.2 = 1) (g2' : ∀ q ∈ S2, q.2 = 1 → q.1 = 1)
    (hD : HasCompleteMapping S1 ∨ HasCompleteMapping (S1 × Multiplicative (ZMod (n / s)))) :
    ∃ (R : Type u) (_ : Finite R) (w0 : R → K0) (w1 : R → K1) (w2 : R → K2),
      Function.Bijective (fun r => (QuotientGroup.mk (w0 r, w1 r) : (K0 × K1) ⧸ S0)) ∧
      Function.Bijective (fun r => (QuotientGroup.mk (w1 r, w2 r) : (K1 × K2) ⧸ S1)) ∧
      Function.Bijective (fun r => (QuotientGroup.mk (w2 r, w0 r) : (K2 × K0) ⧸ S2)) := by
  have : NeZero (n / s) := by
    refine ⟨fun h => ?_⟩
    have hs : s ∣ n := by
      rw [← c0, ← n0]
      have inj : Function.Injective ((MonoidHom.fst K0 K1).comp S0.subtype) := by
        rw [injective_iff_map_eq_one]
        intro q hq
        exact Subtype.ext (Prod.ext hq (g0 _ q.2 hq))
      exact Subgroup.card_dvd_of_injective _ inj
    have np : 0 < n := n0 ▸ Nat.card_pos
    have := Nat.div_mul_cancel hs
    rw [h, zero_mul] at this
    omega
  -- right translation actions of the stabilizers on the ends
  have act : ∀ (S K : Type u) [Group S] [Group K] (f : S →* K), ∃ a : MulAction S K,
      ∀ (p : S) (x : K), a.smul p x = x * (f p)⁻¹ := by
    intro S K _ _ f
    exact ⟨{ smul := fun p x => x * (f p)⁻¹
             one_smul := fun x => by change x * (f 1)⁻¹ = x; rw [map_one, inv_one, mul_one]
             mul_smul := fun p q x => by
              change x * (f (p * q))⁻¹ = x * (f q)⁻¹ * (f p)⁻¹
              rw [map_mul, mul_inv_rev, mul_assoc] }, fun _ _ => rfl⟩
  obtain ⟨a00, e00⟩ := act S0 K0 ((MonoidHom.fst K0 K1).comp S0.subtype)
  obtain ⟨a01, e01⟩ := act S0 K1 ((MonoidHom.snd K0 K1).comp S0.subtype)
  obtain ⟨a11, e11⟩ := act S1 K1 ((MonoidHom.fst K1 K2).comp S1.subtype)
  obtain ⟨a12, e12⟩ := act S1 K2 ((MonoidHom.snd K1 K2).comp S1.subtype)
  -- the edge `2` is read from vertex `0` to vertex `2`
  obtain ⟨a20, e20⟩ := act S2 K0 ((MonoidHom.snd K2 K0).comp S2.subtype)
  obtain ⟨a22, e22⟩ := act S2 K2 ((MonoidHom.fst K2 K0).comp S2.subtype)
  have edge : ∀ (S X Y : Type u) [Group S] [MulAction S X] [MulAction S Y] [Group X] [Group Y]
      [Finite S] (f : S →* X) (f' : S →* Y), (∀ (p : S) (x : X), p • x = x * (f p)⁻¹) →
      (∀ (p : S) (y : Y), p • y = y * (f' p)⁻¹) → Function.Injective f → Function.Injective f' →
      Biset.Edge S X Y 1 := by
    intro S X Y _ _ _ _ _ _ f f' hx hy fi fi'
    have fx : ∀ (p : S) (x : X), p • x = x → p = 1 := by
      intro p x h
      rw [hx, mul_eq_left, inv_eq_one] at h
      exact fi (h.trans (map_one f).symm)
    have fy : ∀ (p : S) (y : Y), p • y = y → p = 1 := by
      intro p y h
      rw [hy, mul_eq_left, inv_eq_one] at h
      exact fi' (h.trans (map_one f').symm)
    have fixX : Biset.fixer S X = ⊥ := by
      rw [eq_bot_iff]
      intro p hp
      exact Subgroup.mem_bot.2 (fx p 1 (Biset.mem_fixer.1 hp 1))
    have fixY : Biset.fixer S Y = ⊥ := by
      rw [eq_bot_iff]
      intro p hp
      exact Subgroup.mem_bot.2 (fy p 1 (Biset.mem_fixer.1 hp 1))
    refine ⟨fun p x h => ?_, fun p y h => ?_, ?_, ?_, ?_⟩
    · rw [fx p x h]
      exact one_mem _
    · rw [fy p y h]
      exact one_mem _
    · rw [fixX]
      exact Subgroup.card_bot
    · rw [fixY]
      exact Subgroup.card_bot
    · rw [fixX, bot_inf_eq]
  have inj1 : ∀ (K K' : Type u) [Group K] [Group K'] (S : Subgroup (K × K')),
      (∀ q ∈ S, q.1 = 1 → q.2 = 1) → Function.Injective ((MonoidHom.fst K K').comp S.subtype) := by
    intro K K' _ _ S h
    rw [injective_iff_map_eq_one]
    intro q hq
    exact Subtype.ext (Prod.ext hq (h _ q.2 hq))
  have inj2 : ∀ (K K' : Type u) [Group K] [Group K'] (S : Subgroup (K × K')),
      (∀ q ∈ S, q.2 = 1 → q.1 = 1) → Function.Injective ((MonoidHom.snd K K').comp S.subtype) := by
    intro K K' _ _ S h
    rw [injective_iff_map_eq_one]
    intro q hq
    exact Subtype.ext (Prod.ext (h _ q.2 hq) hq)
  have E01 := edge S0 K0 K1 _ _ e00 e01 (inj1 _ _ _ g0) (inj2 _ _ _ g0')
  have E12 := edge S1 K1 K2 _ _ e11 e12 (inj1 _ _ _ g1) (inj2 _ _ _ g1')
  have E02 := edge S2 K0 K2 _ _ e20 e22 (inj2 _ _ _ g2') (inj1 _ _ _ g2)
  have hN : Biset.fixer S1 K1 ⊔ Biset.fixer S1 K2 = ⊥ := by
    rw [eq_bot_iff]
    refine sup_le (fun p hp => ?_) (fun p hp => ?_)
    · have := Biset.mem_fixer.1 hp 1
      rw [show p • (1 : K1) = 1 * (p.1.1)⁻¹ from e11 p 1, one_mul, inv_eq_one] at this
      exact Subgroup.mem_bot.2 (Subtype.ext (Prod.ext this (g1 _ p.2 this)))
    · have := Biset.mem_fixer.1 hp 1
      rw [show p • (1 : K2) = 1 * (p.1.2)⁻¹ from e12 p 1, one_mul, inv_eq_one] at this
      exact Subgroup.mem_bot.2 (Subtype.ext (Prod.ext (g1' _ p.2 this) this))
  have eD : S1 ⧸ (Biset.fixer S1 K1 ⊔ Biset.fixer S1 K2) ≃* S1 :=
    (QuotientGroup.quotientMulEquivOfEq hN).trans QuotientGroup.quotientBot
  have hD' : HasCompleteMapping (S1 ⧸ (Biset.fixer S1 K1 ⊔ Biset.fixer S1 K2)) ∨
      HasCompleteMapping ((S1 ⧸ (Biset.fixer S1 K1 ⊔ Biset.fixer S1 K2)) ×
        Multiplicative (ZMod (n / s))) := by
    rcases hD with h | h
    · exact Or.inl (h.of_mulEquiv eD.symm)
    · exact Or.inr (h.of_mulEquiv (eD.symm.prodCongr (MulEquiv.refl _)))
  have hms : n / s * s = n * 1 := by
    have hs : s ∣ n := by
      rw [← c0, ← n0]
      exact Subgroup.card_dvd_of_injective _ (inj1 _ _ _ g0)
    rw [mul_one, Nat.div_mul_cancel hs]
  obtain ⟨R, hR, w0, w1, w2, b0, b2, b1⟩ := Biset.core (X1 := K0) (X2 := K1) (X3 := K2) 1 s (n / s) n
    E01 E02 E12 c0 c2 c1 n0 n1 n2 hms hD'
  -- orbits are cosets
  have tr : ∀ (S K K' : Type u) [Group K] [Group K'] [Group S] [MulAction S K] [MulAction S K']
      (T : Subgroup (K × K')) (i : S ≃ T) (v : R → K) (v' : R → K'),
      (∀ (p : S) (x : K), p • x = x * ((i p).1.1)⁻¹) →
      (∀ (p : S) (y : K'), p • y = y * ((i p).1.2)⁻¹) →
      Function.Bijective (fun r => (Quotient.mk'' (v r, v' r) : Biset.Cells S K K')) →
      Function.Bijective (fun r => (QuotientGroup.mk (v r, v' r) : (K × K') ⧸ T)) := by
    intro S K K' _ _ _ _ _ T i v v' h1 h2 hb
    have key : ∀ z z' : K × K', (Quotient.mk'' z : Biset.Cells S K K') = Quotient.mk'' z' ↔
        (QuotientGroup.mk z : (K × K') ⧸ T) = QuotientGroup.mk z' := by
      intro z z'
      rw [Quotient.eq'', MulAction.orbitRel_apply, QuotientGroup.eq]
      constructor
      · rintro ⟨p, hp⟩
        have a1 : z'.1 * ((i p).1.1)⁻¹ = z.1 := (h1 p z'.1).symm.trans (congrArg Prod.fst hp)
        have a2 : z'.2 * ((i p).1.2)⁻¹ = z.2 := (h2 p z'.2).symm.trans (congrArg Prod.snd hp)
        have : z⁻¹ * z' = (i p).1 := by
          refine Prod.ext ?_ ?_
          · change z.1⁻¹ * z'.1 = (i p).1.1
            rw [← a1]
            group
          · change z.2⁻¹ * z'.2 = (i p).1.2
            rw [← a2]
            group
        rw [this]
        exact (i p).2
      · intro hm
        refine ⟨i.symm ⟨_, hm⟩, Prod.ext ?_ ?_⟩
        · change i.symm ⟨_, hm⟩ • z'.1 = z.1
          rw [h1, Equiv.apply_symm_apply]
          change z'.1 * (z.1⁻¹ * z'.1)⁻¹ = z.1
          group
        · change i.symm ⟨_, hm⟩ • z'.2 = z.2
          rw [h2, Equiv.apply_symm_apply]
          change z'.2 * (z.2⁻¹ * z'.2)⁻¹ = z.2
          group
    refine ⟨fun r r' h => hb.1 ((key _ _).2 h), fun q => ?_⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨r, hr⟩ := hb.2 (Quotient.mk'' z)
    exact ⟨r, (key _ _).1 hr⟩
  refine ⟨R, hR, w0, w1, w2, tr S0 K0 K1 S0 (Equiv.refl _) w0 w1 e00 e01 b0,
    tr S1 K1 K2 S1 (Equiv.refl _) w1 w2 e11 e12 b1, ?_⟩
  -- the edge `2`, turned round
  have h2 := tr S2 K0 K2 (S2.map (MulEquiv.prodComm : K2 × K0 ≃* K0 × K2).toMonoidHom)
    ((MulEquiv.prodComm : K2 × K0 ≃* K0 × K2).subgroupMap S2).toEquiv w0 w2 e20 e22 b2
  have key : ∀ x x' : R, (QuotientGroup.mk (w2 x, w0 x) : (K2 × K0) ⧸ S2) =
      QuotientGroup.mk (w2 x', w0 x') ↔
      (QuotientGroup.mk (w0 x, w2 x) : (K0 × K2) ⧸
        S2.map (MulEquiv.prodComm : K2 × K0 ≃* K0 × K2).toMonoidHom) =
      QuotientGroup.mk (w0 x', w2 x') := by
    intro x x'
    rw [QuotientGroup.eq, QuotientGroup.eq]
    exact (Subgroup.mem_map_iff_mem (f := (MulEquiv.prodComm : K2 × K0 ≃* K0 × K2).toMonoidHom)
      (MulEquiv.injective _)).symm
  refine ⟨fun x x' h => h2.1 ((key _ _).1 h), fun q => ?_⟩
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨r, hr⟩ := h2.2 (QuotientGroup.mk (z.2, z.1))
  refine ⟨r, ?_⟩
  change (QuotientGroup.mk (w2 r, w0 r) : (K2 × K0) ⧸ S2) = QuotientGroup.mk z
  rw [QuotientGroup.eq]
  have := QuotientGroup.eq.1 hr
  exact (Subgroup.mem_map_iff_mem (f := (MulEquiv.prodComm : K2 × K0 ≃* K0 × K2).toMonoidHom)
    (MulEquiv.injective _)).1 this

/-- The free residual cells: a Latin square. -/
theorem residual_free {K0 K1 K2 : Type u} [Group K0] [Group K1] [Group K2] [Finite K0] [Finite K1]
    [Finite K2] (n : ℕ) (n0 : Nat.card K0 = n) (n1 : Nat.card K1 = n) (n2 : Nat.card K2 = n) :
    ∃ (R : Type u) (_ : Finite R) (w0 : R → K0) (w1 : R → K1) (w2 : R → K2),
      Function.Bijective (fun r => (w0 r, w1 r)) ∧ Function.Bijective (fun r => (w1 r, w2 r)) ∧
      Function.Bijective (fun r => (w2 r, w0 r)) := by
  have : NeZero n := ⟨by
    have : 0 < n := n0 ▸ Nat.card_pos
    omega⟩
  have z : ∀ (K : Type u) [Finite K], Nat.card K = n → Nonempty (K ≃ ZMod n) := by
    intro K _ h
    have := Fintype.ofFinite K
    exact ⟨Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, h, ZMod.card])⟩
  obtain ⟨e0⟩ := z K0 n0
  obtain ⟨e1⟩ := z K1 n1
  obtain ⟨e2⟩ := z K2 n2
  let w2 : K0 × K1 → K2 := fun r => e2.symm (-(e0 r.1) - e1 r.2)
  refine ⟨K0 × K1, inferInstance, Prod.fst, Prod.snd, w2, Function.bijective_id, ?_, ?_⟩
  · refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, by rw [Nat.card_prod, Nat.card_prod, n0, n1, n2]⟩
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    change y = y' at h1
    subst h1
    change e2.symm (-(e0 x) - e1 y) = e2.symm (-(e0 x') - e1 y) at h2
    have := e2.symm.injective h2
    rw [sub_left_inj, neg_inj] at this
    rw [e0.injective this]
  · refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, by rw [Nat.card_prod, Nat.card_prod, n0, n1, n2]⟩
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    change x = x' at h2
    subst h2
    change e2.symm (-(e0 x) - e1 y) = e2.symm (-(e0 x) - e1 y') at h1
    have := e2.symm.injective h1
    rw [sub_right_inj] at this
    rw [e1.injective this]

/-- One edge of the configurations: the labels `(g i α κ, g j α κ')` with `κ, κ'` residual run once
through the cosets of the cell with the prescribed sum. -/
theorem edge_bij {V W R : Type u} [Group V] [Group W] (S : Subgroup (V × W))
    (fV gV : V →* M p) (fW gW : W →* M p)
    (kV1 : ∀ q ∈ S, fV q.1 = 1) (kV2 : ∀ q ∈ S, gV q.1 = 1) (kW1 : ∀ q ∈ S, fW q.2 = 1)
    (_kW2 : ∀ q ∈ S, gW q.2 = 1) (_indV : Indep fV gV) (_indW : Indep fW gW)
    (i j h : Fin 3) (hij : i ≠ j) (hih : i ≠ h) (hjh : j ≠ h) (sg : Fin 3 → ZMod p)
    (baseV : (Fin 3 → ZMod p) → V) (baseW : (Fin 3 → ZMod p) → W)
    (bV1 : ∀ α, (fV (baseV α)).toAdd = α i) (bV2 : ∀ α, (gV (baseV α)).toAdd = sg h - α h)
    (bW1 : ∀ α, (fW (baseW α)).toAdd = α j) (bW2 : ∀ α, (gW (baseW α)).toAdd = sg i - α i)
    (w : R → (fV.ker ⊓ gV.ker : Subgroup V)) (w' : R → (fW.ker ⊓ gW.ker : Subgroup W))
    (hw : Function.Bijective fun r => (QuotientGroup.mk (w r, w' r) :
      (_ × _) ⧸ S.comap ((fV.ker ⊓ gV.ker).subtype.prodMap (fW.ker ⊓ gW.ker).subtype))) :
    Function.Injective (fun t : (Fin 3 → ZMod p) × R =>
      (QuotientGroup.mk (baseV t.1 * w t.2, baseW t.1 * w' t.2) : (V × W) ⧸ S)) ∧
    ∀ v : V × W, (fV v.1).toAdd + (gW v.2).toAdd = sg i →
      ∃ t : (Fin 3 → ZMod p) × R,
        (QuotientGroup.mk (baseV t.1 * w t.2, baseW t.1 * w' t.2) : (V × W) ⧸ S) =
          QuotientGroup.mk v := by
  have three : ∀ k : Fin 3, k = i ∨ k = j ∨ k = h := by omega
  have kf : ∀ k : (fV.ker ⊓ gV.ker : Subgroup V), fV k = 1 ∧ gV k = 1 := fun k => k.2
  have kf' : ∀ k : (fW.ker ⊓ gW.ker : Subgroup W), fW k = 1 ∧ gW k = 1 := fun k => k.2
  constructor
  · rintro ⟨α, r⟩ ⟨α', r'⟩ e
    have m := QuotientGroup.eq.1 e
    have m1 : (baseV α * w r)⁻¹ * (baseV α' * w r') =
        ((baseV α * w r, baseW α * w' r)⁻¹ * (baseV α' * w r', baseW α' * w' r')).1 := rfl
    have m2 : (baseW α * w' r)⁻¹ * (baseW α' * w' r') =
        ((baseV α * w r, baseW α * w' r)⁻¹ * (baseV α' * w r', baseW α' * w' r')).2 := rfl
    have same : ∀ (f : V →* M p), f (w r) = 1 → f (w r') = 1 →
        f ((baseV α * w r)⁻¹ * (baseV α' * w r')) = 1 → f (baseV α) = f (baseV α') := by
      intro f a b c
      rw [map_mul, map_inv, map_mul, map_mul, a, b, mul_one, mul_one, inv_mul_eq_one] at c
      exact c
    have same' : ∀ (f : W →* M p), f (w' r) = 1 → f (w' r') = 1 →
        f ((baseW α * w' r)⁻¹ * (baseW α' * w' r')) = 1 → f (baseW α) = f (baseW α') := by
      intro f a b c
      rw [map_mul, map_inv, map_mul, map_mul, a, b, mul_one, mul_one, inv_mul_eq_one] at c
      exact c
    have h1 := same fV (kf _).1 (kf _).1 (m1 ▸ kV1 _ m)
    have h2 := same gV (kf _).2 (kf _).2 (m1 ▸ kV2 _ m)
    have h3 := same' fW (kf' _).1 (kf' _).1 (m2 ▸ kW1 _ m)
    have ei : α i = α' i := by rw [← bV1 α, ← bV1 α', h1]
    have ej : α j = α' j := by rw [← bW1 α, ← bW1 α', h3]
    have eh : α h = α' h := by
      have := congrArg Multiplicative.toAdd h2
      rw [bV2, bV2, sub_right_inj] at this
      exact this
    have eα : α = α' := by
      funext k
      rcases three k with rfl | rfl | rfl <;> assumption
    subst eα
    have : (QuotientGroup.mk (w r, w' r) : (_ × _) ⧸
        S.comap ((fV.ker ⊓ gV.ker).subtype.prodMap (fW.ker ⊓ gW.ker).subtype)) =
        QuotientGroup.mk (w r', w' r') := by
      refine QuotientGroup.eq.2 ?_
      change (((w r : V))⁻¹ * (w r' : V), ((w' r : W))⁻¹ * (w' r' : W)) ∈ S
      have e' : (((w r : V))⁻¹ * (w r' : V), ((w' r : W))⁻¹ * (w' r' : W)) =
          (baseV α * w r, baseW α * w' r)⁻¹ * (baseV α * w r', baseW α * w' r') := by
        refine Prod.ext ?_ ?_
        · change _ = (baseV α * w r)⁻¹ * (baseV α * w r')
          group
        · change _ = (baseW α * w' r)⁻¹ * (baseW α * w' r')
          group
      rw [e']
      exact m
    rw [hw.1 this]
  · intro v hv
    let α : Fin 3 → ZMod p := fun k =>
      if k = i then (fV v.1).toAdd else if k = j then (fW v.2).toAdd else sg h - (gV v.1).toAdd
    have ai : α i = (fV v.1).toAdd := ite_eq_left rfl
    have aj : α j = (fW v.2).toAdd := (ite_eq_right hij.symm).trans (ite_eq_left rfl)
    have ah : α h = sg h - (gV v.1).toAdd := (ite_eq_right hih.symm).trans (ite_eq_right hjh.symm)
    have m1 : (baseV α)⁻¹ * v.1 ∈ (fV.ker ⊓ gV.ker : Subgroup V) := by
      refine ⟨?_, ?_⟩
      · change fV _ = 1
        rw [map_mul, map_inv, inv_mul_eq_one]
        exact Multiplicative.toAdd.injective ((bV1 α).trans ai)
      · change gV _ = 1
        rw [map_mul, map_inv, inv_mul_eq_one]
        refine Multiplicative.toAdd.injective ?_
        rw [bV2, ah, sub_sub_cancel]
    have m2 : (baseW α)⁻¹ * v.2 ∈ (fW.ker ⊓ gW.ker : Subgroup W) := by
      refine ⟨?_, ?_⟩
      · change fW _ = 1
        rw [map_mul, map_inv, inv_mul_eq_one]
        exact Multiplicative.toAdd.injective ((bW1 α).trans aj)
      · change gW _ = 1
        rw [map_mul, map_inv, inv_mul_eq_one]
        refine Multiplicative.toAdd.injective ?_
        rw [bW2, ai, ← hv, add_sub_cancel_left]
    obtain ⟨r, hr⟩ := hw.2 (QuotientGroup.mk (⟨_, m1⟩, ⟨_, m2⟩))
    refine ⟨(α, r), QuotientGroup.eq.2 ?_⟩
    have m := QuotientGroup.eq.1 hr
    change (((w r : V))⁻¹ * ((baseV α)⁻¹ * v.1), ((w' r : W))⁻¹ * ((baseW α)⁻¹ * v.2)) ∈ S at m
    have e' : (baseV α * w r, baseW α * w' r)⁻¹ * v =
        (((w r : V))⁻¹ * ((baseV α)⁻¹ * v.1), ((w' r : W))⁻¹ * ((baseW α)⁻¹ * v.2)) := by
      refine Prod.ext ?_ ?_
      · change (baseV α * w r)⁻¹ * v.1 = _
        group
      · change (baseW α * w' r)⁻¹ * v.2 = _
        group
    change (baseV α * w r, baseW α * w' r)⁻¹ * v ∈ S
    rw [e']
    exact m

/-- The order of the common kernel of two independent readings. -/
theorem card_common_kernel {U : Type u} [Group U] [Finite U] (f g : U →* M p) (hind : Indep f g) :
    Nat.card (f.ker ⊓ g.ker : Subgroup U) = Nat.card U / p ^ 2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let Φ := f.prod g
  have hΦ : Function.Surjective Φ := by
    rintro ⟨c, d⟩
    obtain ⟨u, h1, h2⟩ := surjective_pair f g hind c.toAdd d.toAdd
    exact ⟨u, Prod.ext (Multiplicative.toAdd.injective h1) (Multiplicative.toAdd.injective h2)⟩
  have hk : Φ.ker = f.ker ⊓ g.ker := by
    ext u
    exact Prod.mk_eq_one
  have h := Φ.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective Φ hΦ).toEquiv, Nat.card_prod,
    show Nat.card (M p) = p from Nat.card_zmod p, hk] at h
  rw [h, ← sq, Nat.mul_div_cancel_left _ (pow_pos (NeZero.pos p) 2)]

/-- **Dividing `p` occurrences of cells** (`all:divide`). Every cell `x` occurs `p` times among the edges
of the rows. The readings are chosen here: the hypotheses are that at each end two independent
homomorphisms to `ZMod p` kill the projection of the stabilizer, and that at each row vertex the same
homomorphisms kill the two incident projections. If every row has a free set of cells, or a complete
mapping on one of its edge stabilizers `S` (or on `S × C_{n/|S|}`, `n = |U| / p^2`), then there are rows
of shifts, each with a row `row t` of the collection and a shift `u t v` at each vertex, whose edge labels
run exactly once through every element of every cell. -/
theorem divide {Row Cell : Type u} [Finite Row] [Finite Cell] (c : Row → Fin 3 → Cell)
    (A B : Cell → Type u) [∀ x, Group (A x)] [∀ x, Group (B x)] [∀ x, Finite (A x)]
    [∀ x, Finite (B x)] (U : Row → Fin 3 → Type u) [∀ r v, Group (U r v)] [∀ r v, Finite (U r v)]
    (a : ∀ r k, U r k ≃* A (c r k)) (b : ∀ r k, U r (k + 1) ≃* B (c r k))
    (S : ∀ x, Subgroup (A x × B x)) (hocc : ∀ x, Nat.card {t : Row × Fin 3 // c t.1 t.2 = x} = p)
    (hS1 : ∀ x, ∀ q ∈ S x, q.1 = 1 → q.2 = 1) (hS2 : ∀ x, ∀ q ∈ S x, q.2 = 1 → q.1 = 1)
    (hU : ∀ r v, Nat.card (U r v) = Nat.card (U r 0))
    (hs : ∀ r k, Nat.card (S (c r k)) = Nat.card (S (c r 0)))
    (hfA : ∀ x, ∃ g h : A x →* M p, Indep g h ∧ (∀ q ∈ S x, g q.1 = 1) ∧ ∀ q ∈ S x, h q.1 = 1)
    (hfB : ∀ x, ∃ g h : B x →* M p, Indep g h ∧ (∀ q ∈ S x, g q.2 = 1) ∧ ∀ q ∈ S x, h q.2 = 1)
    (hsame : ∀ r k (f : U r (k + 1) →* M p),
      (∀ q ∈ S (c r (k + 1)), f ((a r (k + 1)).symm q.1) = 1) ↔
        ∀ q ∈ S (c r k), f ((b r k).symm q.2) = 1)
    (hD : ∀ r, (∀ k, S (c r k) = ⊥) ∨ ∃ k, HasCompleteMapping (S (c r k)) ∨
      HasCompleteMapping (S (c r k) ×
        Multiplicative (ZMod (Nat.card (U r 0) / p ^ 2 / Nat.card (S (c r 0)))))) :
    ∃ (R : Type u) (_ : Finite R) (row : R → Row) (u : (t : R) → ∀ v, U (row t) v),
      Function.Bijective (fun z : R × Fin 3 => (⟨c (row z.1) z.2,
        QuotientGroup.mk (a (row z.1) z.2 (u z.1 z.2), b (row z.1) z.2 (u z.1 (z.2 + 1)))⟩ :
          Σ x, (A x × B x) ⧸ S x)) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  choose gA hA indA kgA khA using hfA
  choose gB hB indB kgB khB using hfB
  -- choose the readings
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
  let fA : ∀ x, A x →* M p := fun x => φ (.inl x)
  let fB : ∀ x, B x →* M p := fun x => φ (.inr x)
  have kA : ∀ x, ∀ q ∈ S x, fA x q.1 = 1 := fun x q hq => φk (.inl x) q.1 (kgA x q hq) (khA x q hq)
  have kB : ∀ x, ∀ q ∈ S x, fB x q.2 = 1 := fun x q hq => φk (.inr x) q.2 (kgB x q hq) (khB x q hq)
  -- the sums: each once on every cell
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
  -- the reading on a cell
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
  -- the rows of one row of the collection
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
    let G0 : U r 0 →* M p := G 2
    let G1 : U r 1 →* M p := G 0
    let G2 : U r 2 →* M p := G 1
    have ind : ∀ k, Indep (F (k + 1)) (G k) := by
      intro k x y hxy
      have := φind (r, k) y x fun z => by
        have := hxy ((b r k).symm z)
        change x * (fA (c r (k + 1)) (a r (k + 1) ((b r k).symm z))).toAdd +
          y * (fB (c r k) (b r k ((b r k).symm z))).toAdd = 0 at this
        have e : (b r k) ((b r k).symm z) = z := MulEquiv.apply_symm_apply _ _
        have h2 : x * (fA (c r (k + 1)) (a r (k + 1) ((b r k).symm z))).toAdd +
            y * (fB (c r k) z).toAdd = 0 := by
          refine Eq.trans ?_ this
          rw [e]
        exact (add_comm _ _).trans h2
      exact this.symm
    have ind0 : Indep (F 0) G0 := ind 2
    have ind1 : Indep (F 1) G1 := ind 0
    have ind2 : Indep (F 2) G2 := ind 1
    let S' : ∀ k, Subgroup (U r k × U r (k + 1)) := fun k =>
      (S (c r k)).comap ((a r k : U r k →* A (c r k)).prodMap (b r k : U r (k + 1) →* B (c r k)))
    have ownF : ∀ k, ∀ q ∈ S' k, F k q.1 = 1 := fun k q hq => kA _ _ hq
    have ownG : ∀ k, ∀ q ∈ S' k, G k q.2 = 1 := fun k q hq => kB _ _ hq
    have othG : ∀ k, ∀ q ∈ S' (k + 1), G k q.1 = 1 := by
      intro k q hq
      have := (hsame r k (G k)).2 (fun z hz => by
        change fB (c r k) (b r k ((b r k).symm z.2)) = 1
        rw [MulEquiv.apply_symm_apply]
        exact kB _ _ hz) _ hq
      change G k ((a r (k + 1)).symm (a r (k + 1) q.1)) = 1 at this
      rwa [MulEquiv.symm_apply_apply] at this
    have othF : ∀ k, ∀ q ∈ S' k, F (k + 1) q.2 = 1 := by
      intro k q hq
      have := (hsame r k (F (k + 1))).1 (fun z hz => by
        change fA (c r (k + 1)) (a r (k + 1) ((a r (k + 1)).symm z.1)) = 1
        rw [MulEquiv.apply_symm_apply]
        exact kA _ _ hz) _ hq
      change F (k + 1) ((b r k).symm (b r k q.2)) = 1 at this
      rwa [MulEquiv.symm_apply_apply] at this
    let T0 : Subgroup (U r 0 × U r 1) := S' 0
    let T1 : Subgroup (U r 1 × U r 2) := S' 1
    let T2 : Subgroup (U r 2 × U r 0) := S' 2
    let K0 : Subgroup (U r 0) := (F 0).ker ⊓ G0.ker
    let K1 : Subgroup (U r 1) := (F 1).ker ⊓ G1.ker
    let K2 : Subgroup (U r 2) := (F 2).ker ⊓ G2.ker
    have in0 : ∀ q ∈ T0, q.1 ∈ K0 ∧ q.2 ∈ K1 := fun q hq =>
      ⟨⟨ownF 0 q hq, othG 2 q hq⟩, ⟨othF 0 q hq, ownG 0 q hq⟩⟩
    have in1 : ∀ q ∈ T1, q.1 ∈ K1 ∧ q.2 ∈ K2 := fun q hq =>
      ⟨⟨ownF 1 q hq, othG 0 q hq⟩, ⟨othF 1 q hq, ownG 1 q hq⟩⟩
    have in2 : ∀ q ∈ T2, q.1 ∈ K2 ∧ q.2 ∈ K0 := fun q hq =>
      ⟨⟨ownF 2 q hq, othG 1 q hq⟩, ⟨othF 2 q hq, ownG 2 q hq⟩⟩
    let n := Nat.card (U r 0) / p ^ 2
    let s := Nat.card (S (c r 0))
    have n0 : Nat.card K0 = n := card_common_kernel _ _ ind0
    have n1 : Nat.card K1 = n := by
      rw [card_common_kernel _ _ ind1, hU r 1]
    have n2 : Nat.card K2 = n := by
      rw [card_common_kernel _ _ ind2, hU r 2]
    -- the residual stabilizers
    have res : ∀ (k : Fin 3) (V W : Type u) [Group V] [Group W] (α : V ≃* A (c r k))
        (β : W ≃* B (c r k)) (K : Subgroup V) (K' : Subgroup W),
        (∀ q : V × W, (α q.1, β q.2) ∈ S (c r k) → q.1 ∈ K ∧ q.2 ∈ K') →
        ∃ Q : Subgroup (K × K'),
          Q = (S (c r k)).comap (((α : V →* A (c r k)).comp K.subtype).prodMap
            ((β : W →* B (c r k)).comp K'.subtype)) ∧
          Nat.card Q = s ∧ (∀ q ∈ Q, q.1 = 1 → q.2 = 1) ∧ (∀ q ∈ Q, q.2 = 1 → q.1 = 1) ∧
          Nonempty (Q ≃* S (c r k)) := by
      intro k V W _ _ α β K K' hin
      refine ⟨_, rfl, ?_⟩
      let f := (((α : V →* A (c r k)).comp K.subtype).prodMap
        ((β : W →* B (c r k)).comp K'.subtype))
      let h : (S (c r k)).comap f →* S (c r k) :=
        (f.comp ((S (c r k)).comap f).subtype).codRestrict (S (c r k)) fun q => q.2
      have hb : Function.Bijective h := by
        constructor
        · intro q q' e
          have e' := Prod.mk.inj (congrArg Subtype.val e)
          exact Subtype.ext (Prod.ext (Subtype.ext (α.injective e'.1))
            (Subtype.ext (β.injective e'.2)))
        · rintro ⟨y, hy⟩
          have m : (α (α.symm y.1), β (β.symm y.2)) ∈ S (c r k) := by
            rwa [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
          have := hin (α.symm y.1, β.symm y.2) m
          refine ⟨⟨(⟨_, this.1⟩, ⟨_, this.2⟩), m⟩, Subtype.ext ?_⟩
          exact Prod.ext (α.apply_symm_apply _) (β.apply_symm_apply _)
      let e := MulEquiv.ofBijective h hb
      refine ⟨(Nat.card_congr e.toEquiv).trans (hs r k), fun q hq h1 => ?_, fun q hq h2 => ?_,
        ⟨e⟩⟩
      · have := hS1 _ _ hq (show α (q.1 : V) = 1 by rw [h1, OneMemClass.coe_one, map_one])
        exact Subtype.ext (β.injective (this.trans (map_one β).symm))
      · have := hS2 _ _ hq (show β (q.2 : W) = 1 by rw [h2, OneMemClass.coe_one, map_one])
        exact Subtype.ext (α.injective (this.trans (map_one α).symm))
    obtain ⟨Q0, eQ0, c0, g0, g0', ⟨m0⟩⟩ := res 0 (U r 0) (U r 1) (a r 0) (b r 0) K0 K1 in0
    obtain ⟨Q1, eQ1, c1, g1, g1', ⟨m1⟩⟩ := res 1 (U r 1) (U r 2) (a r 1) (b r 1) K1 K2 in1
    obtain ⟨Q2, eQ2, c2, g2, g2', ⟨m2⟩⟩ := res 2 (U r 2) (U r 0) (a r 2) (b r 2) K2 K0 in2
    have residual : ∃ (R : Type u) (_ : Finite R) (w0 : R → K0) (w1 : R → K1) (w2 : R → K2),
        Function.Bijective (fun t => (QuotientGroup.mk (w0 t, w1 t) : (K0 × K1) ⧸ Q0)) ∧
        Function.Bijective (fun t => (QuotientGroup.mk (w1 t, w2 t) : (K1 × K2) ⧸ Q1)) ∧
        Function.Bijective (fun t => (QuotientGroup.mk (w2 t, w0 t) : (K2 × K0) ⧸ Q2)) := by
      rcases hD r with free | ⟨k, hk⟩
      · obtain ⟨R, hR, w0, w1, w2, h0, h1, h2⟩ := residual_free (K0 := K0) (K1 := K1) (K2 := K2)
          n n0 n1 n2
        have triv : ∀ (X Y : Type u) [Group X] [Group Y] (Q : Subgroup (X × Y)), Nat.card Q = s →
            Function.Bijective (QuotientGroup.mk : X × Y → (X × Y) ⧸ Q) := by
          intro X Y _ _ Q hQ
          have s1 : s = 1 := by
            change Nat.card (S (c r 0)) = 1
            rw [free 0]
            exact Subgroup.card_bot
          have : Q = ⊥ := Subgroup.eq_bot_of_card_eq Q (hQ.trans s1)
          refine ⟨fun y y' h => ?_, QuotientGroup.mk_surjective⟩
          have := this ▸ QuotientGroup.eq.1 h
          exact inv_mul_eq_one.1 (Subgroup.mem_bot.1 this)
        exact ⟨R, hR, w0, w1, w2, (triv _ _ Q0 c0).comp h0, (triv _ _ Q1 c1).comp h1,
          (triv _ _ Q2 c2).comp h2⟩
      · have tr : ∀ (Q : Type u) [Group Q], Nonempty (Q ≃* S (c r k)) →
            HasCompleteMapping Q ∨ HasCompleteMapping (Q × Multiplicative (ZMod (n / s))) := by
          intro Q _ ⟨e⟩
          rcases hk with h | h
          · exact Or.inl (h.of_mulEquiv e.symm)
          · exact Or.inr (h.of_mulEquiv (e.symm.prodCongr (MulEquiv.refl _)))
        have three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
        rcases three k with rfl | rfl | rfl
        · obtain ⟨R, hR, w2, w0, w1, h2, h0, h1⟩ := residual_matching Q2 Q0 Q1 n s n2 n0 n1 c2 c0
            c1 g2 g2' g0 g0' g1 g1' (tr Q0 ⟨m0⟩)
          exact ⟨R, hR, w0, w1, w2, h0, h1, h2⟩
        · exact residual_matching Q0 Q1 Q2 n s n0 n1 n2 c0 c1 c2 g0 g0' g1 g1' g2 g2' (tr Q1 ⟨m1⟩)
        · obtain ⟨R, hR, w1, w2, w0, h1, h2, h0⟩ := residual_matching Q1 Q2 Q0 n s n1 n2 n0 c1 c2
            c0 g1 g1' g2 g2' g0 g0' (tr Q2 ⟨m2⟩)
          exact ⟨R, hR, w0, w1, w2, h0, h1, h2⟩
    obtain ⟨R, hR, w0, w1, w2, h0, h1, h2⟩ := residual
    have base : ∀ (V : Type u) [Group V] (f g : V →* M p), Indep f g → ∀ x y : ZMod p,
        ∃ v, (f v).toAdd = x ∧ (g v).toAdd = y := fun V _ f g h x y => surjective_pair f g h x y
    choose z0 z0f z0g using fun α : Fin 3 → ZMod p => base _ _ _ ind0 (α 0) (σ r 2 - α 2)
    choose z1 z1f z1g using fun α : Fin 3 → ZMod p => base _ _ _ ind1 (α 1) (σ r 0 - α 0)
    choose z2 z2f z2g using fun α : Fin 3 → ZMod p => base _ _ _ ind2 (α 2) (σ r 1 - α 1)
    let ω0 : (Fin 3 → ZMod p) × R → U r 0 := fun t => z0 t.1 * w0 t.2
    let ω1 : (Fin 3 → ZMod p) × R → U r 1 := fun t => z1 t.1 * w1 t.2
    let ω2 : (Fin 3 → ZMod p) × R → U r 2 := fun t => z2 t.1 * w2 t.2
    let u : (Fin 3 → ZMod p) × R → ∀ v, U r v := fun t v => match v with
      | 0 => ω0 t
      | 1 => ω1 t
      | 2 => ω2 t
    have val : ∀ (V : Type u) [Group V] (f g : V →* M p) (z : V) (w : (f.ker ⊓ g.ker : Subgroup V)),
        (f (z * w)).toAdd = (f z).toAdd ∧ (g (z * w)).toAdd = (g z).toAdd := by
      intro V _ f g z w
      have a1 : f w = 1 := w.2.1
      have a2 : g w = 1 := w.2.2
      exact ⟨congrArg Multiplicative.toAdd (by rw [map_mul, a1, mul_one]),
        congrArg Multiplicative.toAdd (by rw [map_mul, a2, mul_one])⟩
    -- from the shift groups to the cell
    have move : ∀ (k : Fin 3) (V W T : Type u) [Group V] [Group W] (α : V ≃* A (c r k))
        (β : W ≃* B (c r k)) (v : T → V) (w : T → W),
        Function.Injective (fun t => (QuotientGroup.mk (v t, w t) : (V × W) ⧸
          (S (c r k)).comap ((α : V →* A (c r k)).prodMap (β : W →* B (c r k))))) →
        (∀ y : V × W, (fA (c r k) (α y.1)).toAdd + (fB (c r k) (β y.2)).toAdd = σ r k →
          ∃ t, (QuotientGroup.mk (v t, w t) : (V × W) ⧸
            (S (c r k)).comap ((α : V →* A (c r k)).prodMap (β : W →* B (c r k)))) =
              QuotientGroup.mk y) →
        (∀ t, (fA (c r k) (α (v t))).toAdd + (fB (c r k) (β (w t))).toAdd = σ r k) →
        Function.Injective (fun t => (QuotientGroup.mk (α (v t), β (w t)) :
          (A (c r k) × B (c r k)) ⧸ S (c r k))) ∧
        (∀ t, (fA (c r k) (α (v t))).toAdd + (fB (c r k) (β (w t))).toAdd = σ r k) ∧
        ∀ q : (A (c r k) × B (c r k)) ⧸ S (c r k), rd _ q = σ r k →
          ∃ t, (QuotientGroup.mk (α (v t), β (w t)) : (A (c r k) × B (c r k)) ⧸ S (c r k)) = q := by
      intro k V W T _ _ α β v w inj sur rdg
      refine ⟨fun t t' h => inj (QuotientGroup.eq.2 ?_), rdg, fun q hq => ?_⟩
      · have := QuotientGroup.eq.1 h
        change (α ((v t)⁻¹ * v t'), β ((w t)⁻¹ * w t')) ∈ S (c r k)
        rwa [map_mul, map_mul, map_inv, map_inv]
      · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
        change (fA (c r k) y.1).toAdd + (fB (c r k) y.2).toAdd = σ r k at hq
        obtain ⟨t, ht⟩ := sur (α.symm y.1, β.symm y.2) (by
          rwa [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])
        refine ⟨t, QuotientGroup.eq.2 ?_⟩
        have := QuotientGroup.eq.1 ht
        change (α ((v t)⁻¹ * α.symm y.1), β ((w t)⁻¹ * β.symm y.2)) ∈ S (c r k) at this
        rw [map_mul, map_mul, map_inv, map_inv, MulEquiv.apply_symm_apply,
          MulEquiv.apply_symm_apply] at this
        exact this
    have E0 := edge_bij (R := R) (p := p) T0 (F 0) G0 (F 1) G1 (fun q hq => (in0 q hq).1.1)
      (fun q hq => (in0 q hq).1.2) (fun q hq => (in0 q hq).2.1) (fun q hq => (in0 q hq).2.2) ind0 ind1
      0 1 2 (by decide) (by decide) (by decide) (σ r) z0 z1 z0f z0g z1f z1g w0 w1 (by
        rw [eQ0] at h0
        exact h0)
    have E1 := edge_bij (R := R) (p := p) T1 (F 1) G1 (F 2) G2 (fun q hq => (in1 q hq).1.1)
      (fun q hq => (in1 q hq).1.2) (fun q hq => (in1 q hq).2.1) (fun q hq => (in1 q hq).2.2) ind1 ind2
      1 2 0 (by decide) (by decide) (by decide) (σ r) z1 z2 z1f z1g z2f z2g w1 w2 (by
        rw [eQ1] at h1
        exact h1)
    have E2 := edge_bij (R := R) (p := p) T2 (F 2) G2 (F 0) G0 (fun q hq => (in2 q hq).1.1)
      (fun q hq => (in2 q hq).1.2) (fun q hq => (in2 q hq).2.1) (fun q hq => (in2 q hq).2.2) ind2 ind0
      2 0 1 (by decide) (by decide) (by decide) (σ r) z2 z0 z2f z2g z0f z0g w2 w0 (by
        rw [eQ2] at h2
        exact h2)
    refine ⟨(Fin 3 → ZMod p) × R, inferInstance, u, fun k => ?_⟩
    have three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases three k with rfl | rfl | rfl
    · refine move 0 (U r 0) (U r 1) _ (a r 0) (b r 0) ω0 ω1 E0.1 E0.2 fun t => ?_
      change (F 0 (ω0 t)).toAdd + (G1 (ω1 t)).toAdd = σ r 0
      rw [(val _ _ _ (z0 t.1) (w0 t.2)).1, (val _ _ _ (z1 t.1) (w1 t.2)).2, z0f, z1g,
        add_sub_cancel]
    · refine move 1 (U r 1) (U r 2) _ (a r 1) (b r 1) ω1 ω2 E1.1 E1.2 fun t => ?_
      change (F 1 (ω1 t)).toAdd + (G2 (ω2 t)).toAdd = σ r 1
      rw [(val _ _ _ (z1 t.1) (w1 t.2)).1, (val _ _ _ (z2 t.1) (w2 t.2)).2, z1f, z2g,
        add_sub_cancel]
    · refine move 2 (U r 2) (U r 0) _ (a r 2) (b r 2) ω2 ω0 E2.1 E2.2 fun t => ?_
      change (F 2 (ω2 t)).toAdd + (G0 (ω0 t)).toAdd = σ r 2
      rw [(val _ _ _ (z2 t.1) (w2 t.2)).1, (val _ _ _ (z0 t.1) (w0 t.2)).2, z2f, z0g,
        add_sub_cancel]
  choose T hT u hu using one
  refine ⟨Σ r, T r, inferInstance, Sigma.fst, fun t => u t.1 t.2, ?_, ?_⟩
  · rintro ⟨⟨r, t⟩, k⟩ ⟨⟨r', t'⟩, k'⟩ h
    have hc : c r k = c r' k' := congrArg Sigma.fst h
    have hσ : σ r k = σ r' k' := by
      have := congrArg (fun q : Σ x, (A x × B x) ⧸ S x => rd q.1 q.2) h
      exact ((hu r k).2.1 t).symm.trans (this.trans ((hu r' k').2.1 t'))
    have e : ((r, k) : Row × Fin 3) = (r', k') := by
      have := (σeq (c r k) (r, k) rfl).symm.trans (hσ.trans (σeq (c r k) (r', k') hc.symm))
      exact congrArg Subtype.val ((σf (c r k)).injective this)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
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


end Division

end HPA

end
