-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Definitions
public import Mathlib.Data.ZMod.Basic

/-! # Dividing the occurrences of free cells (`all:divide`, free case)

A row is a triangle with vertices `v : Fin 3`; edge `k` joins the vertices `k` and `k + 1`. Vertex `v`
has a finite shift group `U v` with two linearly independent homomorphisms to `ZMod p`: `fst v`, the
reading of the edge `v`, and `snd v`, the reading of the edge `v + 2 = v - 1`. A free cell on edge `k`
is `U k × U (k + 1)`, and its part `s` consists of the pairs whose two readings sum to `s`.

Proved here, for every prime `p`: a list of rows fills the chosen part on all three edges at once, and if
`p` rows carry each sum once on each edge then every pair of shifts is used exactly once.

Not formalized here: cells with stabilizers (the complete-mapping case), and the choice of the forms
(that is, a system of readings which is independent at every row vertex is a hypothesis). -/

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

end Division

end HPA

end
