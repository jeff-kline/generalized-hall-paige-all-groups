-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Assemble
public import HPA.CentralList

/-! # Restoring the centre (the paragraph after `all:shift`)

`q : G →* Γ` is the quotient by `Z = q.ker`, and `L ≤ G` contains `Z` and centralizes it; `Z` need not be
central in `G`.  A list on three fibres `X`, `Y`, `W` in `Γ` is stripped by lifts `p₀`, `p₁`, `p₂` of
vertex potentials, so that it lies in `q L`; if an involution of `q L` keeps the stripped first and third
sets, `shift_cyclic` lifts the stripped list to `L`, and the potentials restore a list on the full
preimages of `X`, `Y`, `W`.  `F_of_lists_centre` is the resulting design over `G`. -/

@[expose] public section

universe u

namespace HPA

open HPT CategoryTheory

namespace Assemble

/-- The set with the potentials `s` and `t` stripped off. -/
def strip {Γ : Type u} [Group Γ] (s t : Γ) (X : Set Γ) : Set Γ := (fun x => s⁻¹ * x * t) '' X

/-- **Lifting one list** (restoring the centre).  `X`, `Y`, `W` carry a list in `Γ = G ⧸ Z`; after the
potentials `q p₀`, `q p₁`, `q p₂` are stripped they lie in `q L`; `a ≠ 1` is an involution of `q L` with
`a * X' = X'` and `a * W' = W'` for the stripped sets.  `Z = q.ker` lies in `L`, is central in `L`, cyclic
of order `2 ^ k`.  Then the full preimages carry a list. -/
theorem listOn_centre {G Γ : Type u} [Group G] [Group Γ] [Finite Γ] (q : G →* Γ) (L : Subgroup G)
    (hker : q.ker ≤ L) (hcen : ∀ z ∈ q.ker, ∀ l ∈ L, l * z = z * l) (hcyc : IsCyclic q.ker) (k : ℕ)
    (hcard : Nat.card q.ker = 2 ^ k) {X Y W : Set Γ} (h : ListOn X Y W) (p0 p1 p2 : G)
    (hX : strip (q p0) (q p1) X ⊆ L.map q) (hY : strip (q p1) (q p2) Y ⊆ L.map q)
    (hW : strip (q p0) (q p2) W ⊆ L.map q) (a : Γ) (ha : a ∈ L.map q) (ha1 : a ≠ 1) (ha2 : a * a = 1)
    (haX : (a * ·) '' strip (q p0) (q p1) X = strip (q p0) (q p1) X)
    (haW : (a * ·) '' strip (q p0) (q p2) W = strip (q p0) (q p2) W) :
    ListOn (q ⁻¹' X) (q ⁻¹' Y) (q ⁻¹' W) := by
  classical
  obtain ⟨Λ, x, y, z, bx, by', bz, hm⟩ := h
  have : Finite Λ := Finite.of_injective x fun a b h => bx.injOn trivial trivial h
  -- one stripped column, as elements of `q L`
  have col : ∀ (s t : G) (V : Set Γ) (w : Λ → Γ), Set.BijOn w Set.univ V →
      strip (q s) (q t) V ⊆ L.map q → ∃ w' : Λ → L.map q, Function.Injective w' ∧
      (∀ l, (w' l : Γ) = (q s)⁻¹ * w l * q t) ∧
      (∀ c : L.map q, c ∈ Set.range w' ↔ (c : Γ) ∈ strip (q s) (q t) V) := by
    intro s t V w bw hV
    refine ⟨fun l => ⟨(q s)⁻¹ * w l * q t, hV ⟨w l, bw.mapsTo trivial, rfl⟩⟩, fun l m e => ?_,
      fun _ => rfl, fun c => ⟨?_, ?_⟩⟩
    · have e' := mul_right_cancel (congrArg Subtype.val e)
      exact bw.injOn trivial trivial (mul_left_cancel e')
    · rintro ⟨l, rfl⟩
      exact ⟨w l, bw.mapsTo trivial, rfl⟩
    · rintro ⟨v, hv, e⟩
      obtain ⟨l, -, rfl⟩ := bw.surjOn hv
      exact ⟨l, Subtype.ext e⟩
  obtain ⟨x', ix, ex, rx⟩ := col p0 p1 X x bx hX
  obtain ⟨y', iy, ey, -⟩ := col p1 p2 Y y by' hY
  obtain ⟨z', iz, ez, rz⟩ := col p0 p2 W z bz hW
  have inv : ∀ (V : Set Γ) (w' : Λ → L.map q), (∀ c : L.map q, c ∈ Set.range w' ↔ (c : Γ) ∈ V) →
      (a * ·) '' V = V → ((⟨a, ha⟩ : L.map q) * ·) '' Set.range w' = Set.range w' := by
    intro V w' hr hV
    ext c
    constructor
    · rintro ⟨d, hd, rfl⟩
      rw [hr, ← hV]
      exact ⟨d, (hr d).1 hd, rfl⟩
    · intro hc
      rw [hr, ← hV] at hc
      obtain ⟨v, hv, e⟩ := hc
      change a * v = c at e
      have hva : v = a * c := by rw [← e, ← mul_assoc, ha2, one_mul]
      have hvL : v ∈ L.map q := hva ▸ mul_mem ha c.2
      exact ⟨⟨v, hvL⟩, (hr _).2 hv, Subtype.ext e⟩
  let π : L →* L.map q := q.subgroupMap L
  have hker' : π.ker = q.ker.subgroupOf L := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact Subtype.ext_iff
  have eK : π.ker ≃* q.ker :=
    (MulEquiv.subgroupCongr hker').trans (Subgroup.subgroupOfEquivOfLe hker)
  obtain ⟨x'', y'', z'', hm'', bx'', by'', bz''⟩ := shift_cyclic x' y' z' ix iy iz
    (fun l => Subtype.ext (by
      change (x' l : Γ) * (y' l : Γ) = (z' l : Γ)
      rw [ex, ey, ez, ← hm l]
      group))
    ⟨a, ha⟩ (fun e => ha1 (congrArg Subtype.val e)) (Subtype.ext ha2) (inv _ x' rx haX)
    (inv _ z' rz haW) π (q.subgroupMap_surjective L)
    (fun g hg => by
      rw [hker', Subgroup.mem_subgroupOf] at hg
      exact Subgroup.mem_center_iff.2 fun l => Subtype.ext (hcen _ hg _ l.2))
    ((MulEquiv.isCyclic eK).2 hcyc) k ((Nat.card_congr eK.toEquiv).trans hcard)
  -- restore the potentials
  have back : ∀ (s t : G) (V : Set Γ) (w : Λ → Γ) (w' : Λ → L.map q), Set.BijOn w Set.univ V →
      (∀ l, (w' l : Γ) = (q s)⁻¹ * w l * q t) →
      (∀ l, (w' l : Γ) ∈ L.map q) → ∀ W'' : Λ × Fin (2 ^ k) → L,
      Set.BijOn W'' Set.univ (π ⁻¹' Set.range w') →
      Set.BijOn (fun r => s * (W'' r : G) * t⁻¹) Set.univ (q ⁻¹' V) := by
    intro s t V w w' bw ew _ W'' bW
    refine ⟨fun r _ => ?_, fun r _ r' _ e => ?_, fun g hg => ?_⟩
    · obtain ⟨l, hl⟩ := bW.mapsTo (Set.mem_univ r)
      have e : q (W'' r) = (q s)⁻¹ * w l * q t := by
        rw [← ew, hl]
        rfl
      have : q (s * (W'' r : G) * t⁻¹) = w l := by
        rw [map_mul, map_mul, map_inv, e]
        group
      change q _ ∈ V
      rw [this]
      exact bw.mapsTo trivial
    · exact bW.injOn trivial trivial (Subtype.ext (mul_left_cancel (mul_right_cancel e)))
    · obtain ⟨l, -, hl⟩ := bw.surjOn (show q g ∈ V from hg)
      have eq : q (s⁻¹ * g * t) = (w' l : Γ) := by
        rw [ew, hl, map_mul, map_mul, map_inv]
      have mem : s⁻¹ * g * t ∈ L := by
        obtain ⟨m, hm, e⟩ := (w' l).2
        have hk : m⁻¹ * (s⁻¹ * g * t) ∈ q.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, eq, e, inv_mul_cancel]
        have := mul_mem hm (hker hk)
        rwa [mul_inv_cancel_left] at this
      obtain ⟨r, -, hr⟩ := bW.surjOn (show π ⟨_, mem⟩ ∈ Set.range w' from
        ⟨l, Subtype.ext eq.symm⟩)
      refine ⟨r, trivial, ?_⟩
      change s * (W'' r : G) * t⁻¹ = g
      rw [hr]
      group
  refine ⟨Λ × Fin (2 ^ k), fun r => p0 * (x'' r : G) * p1⁻¹, fun r => p1 * (y'' r : G) * p2⁻¹,
    fun r => p0 * (z'' r : G) * p2⁻¹, back p0 p1 X x x' bx ex (fun l => (x' l).2) x'' bx'',
    back p1 p2 Y y y' by' ey (fun l => (y' l).2) y'' by'',
    back p0 p2 W z z' bz ez (fun l => (z' l).2) z'' bz'', fun r => ?_⟩
  change p0 * (x'' r : G) * p1⁻¹ * (p1 * (y'' r : G) * p2⁻¹) = p0 * (z'' r : G) * p2⁻¹
  rw [← hm'' r, Subgroup.coe_mul]
  group

/-- **The design over `G` from lists over `G ⧸ Z`.**  The hypotheses of `F_of_lists` over
`Γ = G ⧸ Z`, and for every composable pair on every triple of points: potentials and an involution of
`q L` under which the stripped first and third fibres are invariant. -/
theorem F_of_lists_centre {Ob : Type u} [Groupoid.{u} Ob] [Finite Ob] [∀ X Y : Ob, Finite (X ⟶ Y)]
    (o : Ob) (hconn : ∀ A : Ob, Nonempty (o ⟶ A)) {G Γ : Type u} [Group G] [Finite G] [Group Γ]
    (q : G →* Γ) (hq : Function.Surjective q) (L : Subgroup G) (hker : q.ker ≤ L)
    (hcen : ∀ z ∈ q.ker, ∀ l ∈ L, l * z = z * l) (hcyc : IsCyclic q.ker) (k : ℕ)
    (hcard : Nat.card q.ker = 2 ^ k) {v : ℕ} (κ : Fin v → Fin v → Γ → Arrow Ob)
    (lists : ∀ p r s : Fin v, p < r → r < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
      ListOn {γ | κ p r γ = ⟨B, A, a⟩} {γ | κ r s γ = ⟨C, B, b⟩} {γ | κ p s γ = ⟨C, A, b ≫ a⟩})
    (shift : ∀ p r s : Fin v, p < r → r < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
      ∃ (p0 p1 p2 : G) (t : Γ), t ∈ L.map q ∧ t ≠ 1 ∧ t * t = 1 ∧
        strip (q p0) (q p1) {γ | κ p r γ = ⟨B, A, a⟩} ⊆ L.map q ∧
        strip (q p1) (q p2) {γ | κ r s γ = ⟨C, B, b⟩} ⊆ L.map q ∧
        strip (q p0) (q p2) {γ | κ p s γ = ⟨C, A, b ≫ a⟩} ⊆ L.map q ∧
        (t * ·) '' strip (q p0) (q p1) {γ | κ p r γ = ⟨B, A, a⟩} =
          strip (q p0) (q p1) {γ | κ p r γ = ⟨B, A, a⟩} ∧
        (t * ·) '' strip (q p0) (q p2) {γ | κ p s γ = ⟨C, A, b ≫ a⟩} =
          strip (q p0) (q p2) {γ | κ p s γ = ⟨C, A, b ≫ a⟩})
    (h : F v (End o × Multiplicative (ZMod (Nat.card Ob)))) : F v G := by
  have : Finite Γ := Finite.of_surjective q hq
  refine F_of_lists o hconn (fun p r g => κ p r (q g)) (fun p r s hpr hrs A B C a b => ?_) h
  obtain ⟨p0, p1, p2, t, ht, ht1, ht2, sX, sY, sW, iX, iW⟩ := shift p r s hpr hrs A B C a b
  exact listOn_centre q L hker hcen hcyc k hcard (lists p r s hpr hrs A B C a b) p0 p1 p2 sX sY sW
    t ht ht1 ht2 iX iW

end Assemble

end HPA

end
