-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Assemble
public import HPA.DivisionHP

/-! # Larger multiplicity and division (the paragraphs after `all:arrows` and `all:divide`)

The elements of `Γ` on an increasing pair of points are split into cells `(A x × B x) ⧸ S x`, every cell
with a formal arrow.  For every composable pair of arrows the cells on the three sides carry a list
(`Triple`, with the shift groups of the three vertices and the product identity).  A design over
`R = End o × C_M` of multiplicity `p` then puts every cell into exactly `p` rows, and `all:divide`
(`Division.divide_of_hallPaige`) divides the `p` occurrences: `F v Γ` (`F_of_divided_lists`). -/

@[expose] public section

namespace HPA

open HPT CategoryTheory

namespace Divided

open Assemble Division

variable {Ob : Type} [Groupoid.{0} Ob] {Γ : Type} [Group Γ] {v : ℕ}
  {Cell : Type} {A B : Cell → Type} [∀ x, Group (A x)] [∀ x, Group (B x)]
  {S : ∀ x, Subgroup (A x × B x)} (el : ∀ x, (A x × B x) ⧸ S x → Γ)

/-- The shifts of one row of three cells: a group at each vertex, its identification with the two ends of
the incident cells, the product identity, and the hypotheses of `all:divide` on the row. -/
structure Triple (p : ℕ) [Fact p.Prime] (c : Fin 3 → Cell) where
  U : Fin 3 → Type
  [grp : ∀ i, Group (U i)]
  [fin : ∀ i, Finite (U i)]
  a : ∀ k, U k ≃* A (c k)
  b : ∀ k, U (k + 1) ≃* B (c k)
  mul : ∀ u : ∀ i, U i, el (c 0) (QuotientGroup.mk (a 0 (u 0), b 0 (u 1))) *
    el (c 1) (QuotientGroup.mk (a 1 (u 1), b 1 (u 2))) =
    el (c 2) (QuotientGroup.mk (a 2 (u 2), b 2 (u 0)))
  card : ∀ i, Nat.card (U i) = Nat.card (U 0)
  stab : ∀ k, Nat.card (S (c k)) = Nat.card (S (c 0))
  same : ∀ k (f : U (k + 1) →* Division.M p),
    (∀ q ∈ S (c (k + 1)), f ((a (k + 1)).symm q.1) = 1) ↔ ∀ q ∈ S (c k), f ((b k).symm q.2) = 1
  complete : (∀ k, S (c k) = ⊥) ∨ ∀ f g : U 1 →* Division.M p, Division.Indep f g →
    HasCompleteMapping (f.ker ⊓ g.ker : Subgroup (U 1))

attribute [instance] Triple.grp Triple.fin

/-- A list on the cells of a composable pair of arrows on three points. -/
def CellRows (p : ℕ) [Fact p.Prime] (pr : Cell → Fin v × Fin v) (ar : Cell → Assemble.Arrow Ob) (i j k : Fin v)
    (x y z : Assemble.Arrow Ob) : Prop :=
  ∃ (Λ : Type) (c : Λ → Fin 3 → Cell),
    Set.BijOn (fun l => c l 0) Set.univ {t | pr t = (i, j) ∧ ar t = x} ∧
    Set.BijOn (fun l => c l 1) Set.univ {t | pr t = (j, k) ∧ ar t = y} ∧
    Set.BijOn (fun l => c l 2) Set.univ {t | pr t = (i, k) ∧ ar t = z} ∧
    ∀ l, Nonempty (Triple el p (c l))

/-- **From lists on cells and a design of multiplicity `p` to a design of multiplicity one.** -/
theorem F_of_divided_lists {p : ℕ} [Fact p.Prime] (hHP : HallPaige.{0}) [Finite Ob] [∀ X Y : Ob, Finite (X ⟶ Y)] (o : Ob)
    (hconn : ∀ X : Ob, Nonempty (o ⟶ X)) [Finite Γ] [Finite Cell] [∀ x, Finite (A x)]
    [∀ x, Finite (B x)] (pr : Cell → Fin v × Fin v) (ar : Cell → Assemble.Arrow Ob)
    (lt : ∀ x, (pr x).1 < (pr x).2)
    (part : ∀ i j : Fin v, i < j → ∀ γ : Γ,
      ∃! z : Σ x, (A x × B x) ⧸ S x, pr z.1 = (i, j) ∧ el z.1 z.2 = γ)
    (hS1 : ∀ x, ∀ q ∈ S x, q.1 = 1 → q.2 = 1) (hS2 : ∀ x, ∀ q ∈ S x, q.2 = 1 → q.1 = 1)
    (hfA : ∀ x, ∃ g h : A x →* Division.M p, Division.Indep g h ∧ (∀ q ∈ S x, g q.1 = 1) ∧
      ∀ q ∈ S x, h q.1 = 1)
    (hfB : ∀ x, ∃ g h : B x →* Division.M p, Division.Indep g h ∧ (∀ q ∈ S x, g q.2 = 1) ∧
      ∀ q ∈ S x, h q.2 = 1)
    (lists : ∀ i j k : Fin v, i < j → j < k → ∀ (X Y Z : Ob) (a : Y ⟶ X) (b : Z ⟶ Y),
      CellRows el p pr ar i j k ⟨Y, X, a⟩ ⟨Z, Y, b⟩ ⟨Z, X, b ≫ a⟩)
    (h : HasDesign (Fin v) (End o × Multiplicative (ZMod (Nat.card Ob))) {3} p) : F v Γ := by
  classical
  have : Nonempty Ob := ⟨o⟩
  have : NeZero (Nat.card Ob) := ⟨Nat.card_pos.ne'⟩
  have : Finite (End o) := Finite.of_equiv (o ⟶ o) End.homEquiv.symm
  obtain ⟨ι, hι, T, g, hT, hd⟩ := h
  obtain ⟨obj, f, -, comp, once⟩ := Arrows.rows_of_design o hconn T g p hd
  let ρ := ι × ZMod (Nat.card Ob)
  have h3 : ∀ r : ρ, (T r.1).card = 3 := fun r => hT r.1
  let e : ρ → Fin 3 → Fin v := fun r => (T r.1).orderEmbOfFin (h3 r)
  have mono : ∀ r, StrictMono (e r) := fun r => ((T r.1).orderEmbOfFin (h3 r)).strictMono
  have mem : ∀ r i, e r i ∈ T r.1 := fun r i => (T r.1).orderEmbOfFin_mem (h3 r) i
  have onto : ∀ r q, q ∈ T r.1 → ∃ i, e r i = q := by
    intro r q hq
    have : q ∈ Set.range ((T r.1).orderEmbOfFin (h3 r)) := by
      rw [Finset.range_orderEmbOfFin]
      exact hq
    exact this
  -- the two vertices of edge `k`, in increasing order
  let lo : Fin 3 → Fin 3 := ![0, 1, 0]
  let hi : Fin 3 → Fin 3 := ![1, 2, 2]
  have lh : ∀ k, lo k < hi k := by decide
  let arr : ρ → Fin 3 → Assemble.Arrow Ob := fun r k =>
    ⟨obj r (e r (hi k)), obj r (e r (lo k)), f r (e r (lo k)) (e r (hi k))⟩
  have cl : ∀ r : ρ, CellRows el p pr ar (e r 0) (e r 1) (e r 2) (arr r 0) (arr r 1) (arr r 2) := by
    intro r
    have := lists (e r 0) (e r 1) (e r 2) (mono r (by decide)) (mono r (by decide)) _ _ _
      (f r (e r 0) (e r 1)) (f r (e r 1) (e r 2))
    rwa [comp] at this
  choose Λ c b0 b1 b2 R using cl
  have bij : ∀ r k, Set.BijOn (fun l => c r l k) Set.univ
      {t | pr t = (e r (lo k), e r (hi k)) ∧ ar t = arr r k} := by
    intro r k
    have : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases this k with rfl | rfl | rfl
    exacts [b0 r, b1 r, b2 r]
  have : ∀ r, Finite (Λ r) := fun r => Finite.of_injective (fun l => c r l 0)
    fun a b h => (bij r 0).injOn trivial trivial h
  let Rw := Σ r, Λ r
  let cc : Rw → Fin 3 → Cell := fun t => c t.1 t.2
  let row : ∀ t : Rw, Triple el p (cc t) := fun t => (R t.1 t.2).some
  -- every cell occurs `p` times
  have edge : ∀ (r : ρ) (i j : Fin v), i ∈ T r.1 → j ∈ T r.1 → i < j →
      ∃ k, e r (lo k) = i ∧ e r (hi k) = j := by
    intro r i j hi' hj hij
    obtain ⟨i', rfl⟩ := onto r i hi'
    obtain ⟨j', rfl⟩ := onto r j hj
    have h' : i' < j' := (mono r).lt_iff_lt.1 hij
    have key : ∀ i j : Fin 3, i < j → ∃ k, lo k = i ∧ hi k = j := by decide
    obtain ⟨k, h1, h2⟩ := key i' j' h'
    exact ⟨k, by rw [h1], by rw [h2]⟩
  have edge_inj : ∀ (r : ρ) k k', e r (lo k) = e r (lo k') → e r (hi k) = e r (hi k') → k = k' := by
    intro r k k' h1 h2
    have key : ∀ k k' : Fin 3, lo k = lo k' → hi k = hi k' → k = k' := by decide
    exact key k k' ((mono r).injective h1) ((mono r).injective h2)
  have at_cell : ∀ (t : Rw) (k : Fin 3), pr (cc t k) = (e t.1 (lo k), e t.1 (hi k)) ∧
      ar (cc t k) = arr t.1 k := fun t k => (bij t.1 k).mapsTo (Set.mem_univ t.2)
  -- every cell occurs `p` times
  have occ : ∀ x, Nat.card {t : Rw × Fin 3 // cc t.1 t.2 = x} = p := by
    intro x
    obtain ⟨B₀, A₀, a₀, ex⟩ : ∃ (B₀ A₀ : Ob) (a₀ : B₀ ⟶ A₀), ar x = ⟨B₀, A₀, a₀⟩ :=
      ⟨_, _, _, rfl⟩
    refine Eq.trans ?_ (once (pr x).1 (pr x).2 (lt x).ne A₀ B₀ a₀)
    have good : ∀ t : {t : Rw × Fin 3 // cc t.1 t.2 = x}, (pr x).1 ∈ T t.1.1.1.1 ∧
        (pr x).2 ∈ T t.1.1.1.1 ∧ (⟨obj t.1.1.1 (pr x).2, obj t.1.1.1 (pr x).1,
          f t.1.1.1 (pr x).1 (pr x).2⟩ : Σ X Y : Ob, (X ⟶ Y)) = ⟨B₀, A₀, a₀⟩ := by
      rintro ⟨⟨t, k⟩, ht⟩
      obtain ⟨h1, h2⟩ := at_cell t k
      rw [ht] at h1 h2
      have e1 : (pr x).1 = e t.1 (lo k) := congrArg Prod.fst h1
      have e2 : (pr x).2 = e t.1 (hi k) := congrArg Prod.snd h1
      dsimp only
      rw [e1, e2]
      exact ⟨mem _ _, mem _ _, h2.symm.trans ex⟩
    refine Nat.card_eq_of_bijective (fun t => ⟨t.1.1.1, good t⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨⟨r, l⟩, k⟩, ht⟩ ⟨⟨⟨r', l'⟩, k'⟩, ht'⟩ h
      obtain rfl : r = r' := congrArg Subtype.val h
      have h1 := (at_cell ⟨r, l⟩ k).1
      have h2 := (at_cell ⟨r, l'⟩ k').1
      rw [ht] at h1
      rw [ht'] at h2
      have h3 := h1.symm.trans h2
      obtain rfl := edge_inj r k k' (congrArg Prod.fst h3) (congrArg Prod.snd h3)
      obtain rfl : l = l' := (bij r k).injOn (Set.mem_univ _) (Set.mem_univ _) (ht.trans ht'.symm)
      rfl
    · rintro ⟨r, hi', hj, ha⟩
      obtain ⟨k, k1, k2⟩ := edge r _ _ hi' hj (lt x)
      have mx : x ∈ {t | pr t = (e r (lo k), e r (hi k)) ∧ ar t = arr r k} := by
        refine ⟨by rw [k1, k2], ?_⟩
        refine ex.trans (ha.symm.trans ?_)
        change _ = (⟨obj r (e r (hi k)), obj r (e r (lo k)), f r (e r (lo k)) (e r (hi k))⟩ : Assemble.Arrow Ob)
        rw [k1, k2]
      obtain ⟨l, -, el'⟩ := (bij r k).surjOn mx
      exact ⟨⟨(⟨r, l⟩, k), el'⟩, rfl⟩
  obtain ⟨R', hR', rr, u, hu⟩ := divide_of_hallPaige hHP (p := p) cc A B (fun t => (row t).U)
    (fun t => (row t).a) (fun t => (row t).b) S occ hS1 hS2 (fun t => (row t).card)
    (fun t => (row t).stab) hfA hfB (fun t => (row t).same) (fun t => (row t).complete)
  let sig : R' × Fin 3 → Σ x, (A x × B x) ⧸ S x := fun z => ⟨cc (rr z.1) z.2,
    QuotientGroup.mk ((row (rr z.1)).a z.2 (u z.1 z.2), (row (rr z.1)).b z.2 (u z.1 (z.2 + 1)))⟩
  let lab : R' × Fin 3 → Γ := fun z => el (sig z).1 (sig z).2
  have hsig : Function.Bijective sig := hu
  refine F_of_rows (ρ := R') (fun r => T (rr r).1.1) (fun r => h3 _)
    (fun r i j => {γ | ∃ k, e (rr r).1 (lo k) = i ∧ e (rr r).1 (hi k) = j ∧ γ = lab (r, k)})
    (fun i j hij γ => ?_) (fun r i j k hi' hj hk hij hjk => ?_)
  · obtain ⟨⟨x, q⟩, ⟨hz1, hz2⟩, uniq⟩ := part i j hij γ
    obtain ⟨⟨r, k⟩, hz⟩ := hsig.surjective ⟨x, q⟩
    have h1 := (at_cell (rr r) k).1
    have hx : cc (rr r) k = x := congrArg Sigma.fst hz
    rw [hx, hz1] at h1
    have e1 : e (rr r).1 (lo k) = i := (congrArg Prod.fst h1).symm
    have e2 : e (rr r).1 (hi k) = j := (congrArg Prod.snd h1).symm
    have hl : γ = lab (r, k) := by
      change γ = el (sig (r, k)).1 (sig (r, k)).2
      rw [hz]
      exact hz2.symm
    refine ⟨r, ⟨e1 ▸ mem _ _, e2 ▸ mem _ _, k, e1, e2, hl⟩, ?_⟩
    rintro r' ⟨-, -, k', f1, f2, hl'⟩
    have h' : pr (sig (r', k')).1 = (i, j) := by
      change pr (cc (rr r') k') = (i, j)
      rw [(at_cell (rr r') k').1, f1, f2]
    have := uniq (sig (r', k')) ⟨h', hl'.symm⟩
    exact congrArg Prod.fst (hsig.injective (this.trans hz.symm))
  · obtain ⟨i0, rfl⟩ := onto (rr r).1 i hi'
    obtain ⟨j0, rfl⟩ := onto (rr r).1 j hj
    obtain ⟨k0, rfl⟩ := onto (rr r).1 k hk
    have h1 : i0 < j0 := (mono _).lt_iff_lt.1 hij
    have h2 : j0 < k0 := (mono _).lt_iff_lt.1 hjk
    have : ∀ i j k : Fin 3, i < j → j < k → i = 0 ∧ j = 1 ∧ k = 2 := by decide
    obtain ⟨rfl, rfl, rfl⟩ := this _ _ _ h1 h2
    have single : ∀ (m : Fin 3), {γ | ∃ k, e (rr r).1 (lo k) = e (rr r).1 (lo m) ∧
        e (rr r).1 (hi k) = e (rr r).1 (hi m) ∧ γ = lab (r, k)} = {lab (r, m)} := by
      intro m
      ext γ
      constructor
      · rintro ⟨k, k1, k2, rfl⟩
        rw [edge_inj _ k m k1 k2]
        rfl
      · rintro rfl
        exact ⟨m, rfl, rfl, rfl⟩
    have s0 := single 0
    have s1 := single 1
    have s2 := single 2
    refine ⟨PUnit, fun _ => lab (r, 0), fun _ => lab (r, 1), fun _ => lab (r, 2), ?_, ?_, ?_,
      fun _ => (row (rr r)).mul (u r)⟩
    · refine s0 ▸ ?_
      exact ⟨fun _ _ => rfl, fun a _ b _ _ => Subsingleton.elim a b,
        fun w hw => ⟨⟨⟩, Set.mem_univ _, hw.symm⟩⟩
    · refine s1 ▸ ?_
      exact ⟨fun _ _ => rfl, fun a _ b _ _ => Subsingleton.elim a b,
        fun w hw => ⟨⟨⟩, Set.mem_univ _, hw.symm⟩⟩
    · refine s2 ▸ ?_
      exact ⟨fun _ _ => rfl, fun a _ b _ _ => Subsingleton.elim a b,
        fun w hw => ⟨⟨⟩, Set.mem_univ _, hw.symm⟩⟩

end Divided

end HPA

end
