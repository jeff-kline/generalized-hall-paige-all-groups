-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.FreeFour
public import HPT.FreeSix
public import HPA.SixPoint

/-! # Fillings at four and six points from one list of free cells (`all:four`)

The two constructions of Lemma 17 of the earlier paper are in `HPT` (`free_four`, `free_six`). What is
added here is the group-theoretic step for six points: if `J` centralizes the involution `c`, contains
it and has `4 ∣ |J : ⟨c⟩|`, then `J` contains two elements all of whose orbits on the cells have even
size. -/

@[expose] public section

universe u

namespace HPA

open HPT

variable {G : Type u} [Group G]

/-- Right multiplication by an element commuting with `c` maps cells to cells. -/
theorem image_mul_cls {c w : G} (h : Commute w c) (x : G) :
    (fun y => y * w) '' cls c x = cls c (x * w) := by
  have hsg : ∀ j : ZMod 2, sg c j * w = w * sg c j := fun j => by
    unfold sg
    split_ifs
    · rw [one_mul, mul_one]
    · exact h.eq.symm
  have e : ∀ i j, sg c i * x * sg c j * w = sg c i * (x * w) * sg c j := fun i j => by
    rw [mul_assoc, hsg]
    group
  ext z
  constructor
  · rintro ⟨_, ⟨i, j, rfl⟩, rfl⟩
    exact ⟨i, j, e i j⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨_, ⟨i, j, rfl⟩, e i j⟩

/-- **Even orbits.** Let `J` be a finite subgroup of the centralizer of the involution `c` that contains
`c`, with `4 ∣ |J : ⟨c⟩|`. Then there are `α, β ∈ J` such that every orbit of `⟨α, β⟩` on the cells
`⟨c⟩ x ⟨c⟩` (for any `x`) has even size. -/
theorem exists_even_orbits [Finite G] {c : G} (hc1 : c ≠ 1) (hc : c * c = 1) (J : Subgroup G)
    (hcJ : c ∈ J) (hJc : ∀ w ∈ J, Commute w c) (h4 : 4 ∣ (Subgroup.zpowers c).relIndex J) :
    ∃ α ∈ J, ∃ β ∈ J, ∀ x : G,
      Even (Nat.card {Y : Set G // ∃ w ∈ Subgroup.closure {α, β}, Y = cls c (x * w)}) := by
  classical
  let cJ : J := ⟨c, hcJ⟩
  have hord : orderOf cJ = 2 := by
    rw [orderOf_eq_prime_iff]
    refine ⟨Subtype.ext ?_, fun h => hc1 (congrArg Subtype.val h)⟩
    rw [SubmonoidClass.coe_pow, pow_two]
    exact hc
  let V : Subgroup J := Subgroup.zpowers cJ
  have hV : Nat.card V = 2 := by rw [Nat.card_zpowers, hord]
  have hVidx : V.index = (Subgroup.zpowers c).relIndex J := by
    have : V = (Subgroup.zpowers c).subgroupOf J := by
      ext w
      simp only [V, Subgroup.mem_zpowers_iff, Subgroup.mem_subgroupOf]
      refine exists_congr fun k => ?_
      rw [Subtype.ext_iff, SubgroupClass.coe_zpow]
    rw [this]
    rfl
  have h8 : 2 ^ 3 ∣ Nat.card J := by
    rw [← V.card_mul_index, hV, hVidx]
    exact Nat.mul_dvd_mul_left 2 h4
  obtain ⟨D, hD, hVD, -⟩ := Sylow.exists_subgroup_card_pow_prime_le_le (G := J) Nat.prime_two (n := 3)
    (H := V) (L := ⊤) (by rw [hV]; decide) (by rwa [Subgroup.card_top]) le_top
  have : V.Normal := ⟨fun w hw g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
    have h : Commute g cJ := Subtype.ext (hJc g g.2).eq
    rw [(h.zpow_right k).eq, mul_inv_cancel_right]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _⟩
  -- two generators of the quotient of order four
  let W : Subgroup D := V.subgroupOf D
  have hW : Nat.card W = 2 := by
    rw [← hV]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVD).toEquiv
  have h4D : Nat.card (D ⧸ W) = 4 := by
    have h := W.card_mul_index
    rw [hW, hD] at h
    change W.index = 4
    omega
  obtain ⟨a, b, hab⟩ := exists_two_generators_of_card_four (⊤ : Subgroup (D ⧸ W))
    (by rw [Subgroup.card_top]; exact h4D)
  obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨β, rfl⟩ := QuotientGroup.mk_surjective b
  refine ⟨(α : J), (α : J).2, (β : J), (β : J).2, fun x => ?_⟩
  -- the action of `D` on sets by right multiplication
  let : MulAction D (Set G) :=
    { smul := fun d Y => (fun y => y * ((d : J) : G)⁻¹) '' Y
      one_smul := fun Y => by
        change (fun y => y * (((1 : D) : J) : G)⁻¹) '' Y = Y
        simp
      mul_smul := fun d e Y => by
        change (fun y => y * (((d * e : D) : J) : G)⁻¹) '' Y =
          (fun y => y * ((d : J) : G)⁻¹) '' ((fun y => y * ((e : J) : G)⁻¹) '' Y)
        rw [Set.image_image]
        simp [mul_assoc] }
  have hsmul : ∀ d : D, d • cls c x = cls c (x * ((d : J) : G)⁻¹) := fun d =>
    image_mul_cls ((hJc _ (d : J).2).inv_left) x
  have htriv : ∀ (y : G), ∀ w ∈ Subgroup.zpowers c, cls c (y * w) = cls c y := by
    intro y w hw
    have h1 : w = 1 ∨ w = c := by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
      have h2 : c ^ (2 : ℤ) = 1 := by rw [zpow_two, hc]
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
      · exact Or.inl (by rw [zpow_mul, h2, one_zpow])
      · exact Or.inr (by rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one])
    rcases h1 with rfl | rfl
    · rw [mul_one]
    · exact ((cls_eq_iff hc).2 ⟨0, 1, by rw [sg_zero, sg_one, one_mul]⟩).symm
  -- the orbit of the two generators is the orbit of `D`
  let gen : Subgroup G := Subgroup.closure {((α : J) : G), ((β : J) : G)}
  have hdec : ∀ d : D, ∃ w ∈ gen, ∃ v ∈ Subgroup.zpowers c, ((d : J) : G) = w * v := by
    intro d
    let E : Subgroup D := Subgroup.closure {α, β}
    have hmap : E.map (QuotientGroup.mk' W) = ⊤ := by
      rw [MonoidHom.map_closure, Set.image_pair]
      exact hab
    have : d ∈ E ⊔ W := by
      have h := congrArg (Subgroup.comap (QuotientGroup.mk' W)) hmap
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at h
      rw [h]
      trivial
    obtain ⟨e, he, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 this
    refine ⟨((e : J) : G), ?_, ((v : J) : G), ?_, rfl⟩
    · have : E.map (J.subtype.comp D.subtype) = gen := by
        rw [MonoidHom.map_closure, Set.image_pair]
        rfl
      rw [← this]
      exact ⟨e, he, rfl⟩
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_subgroupOf.1 hv)
      exact Subgroup.mem_zpowers_iff.2 ⟨k, by rw [← hk, SubgroupClass.coe_zpow]⟩
  have hgen : ∀ w ∈ gen, ∃ d : D, ((d : J) : G) = w := by
    intro w hw
    have : gen ≤ D.map J.subtype := by
      rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨⟨α, α.2, rfl⟩, ⟨β, β.2, rfl⟩⟩
    obtain ⟨d, hd, h⟩ := this hw
    exact ⟨⟨d, hd⟩, h⟩
  have horb : {Y : Set G | ∃ w ∈ gen, Y = cls c (x * w)} = MulAction.orbit D (cls c x) := by
    ext Y
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨d, rfl⟩ := hgen w hw
      refine ⟨d⁻¹, ?_⟩
      change d⁻¹ • cls c x = _
      rw [hsmul]
      simp
    · rintro ⟨d, rfl⟩
      obtain ⟨w, hw, v, hv, h⟩ := hdec d⁻¹
      refine ⟨w, hw, ?_⟩
      change d • cls c x = _
      have h' : ((d : J) : G)⁻¹ = w * v := by simpa using h
      rw [hsmul, h', ← mul_assoc, htriv _ v hv]
  change Even (Nat.card ({Y : Set G | ∃ w ∈ gen, Y = cls c (x * w)} : Set (Set G)))
  rw [horb, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer D (cls c x))]
  change Even (MulAction.stabilizer D (cls c x)).index
  -- the stabilizer contains `⟨c⟩` and has at most four elements
  let St := MulAction.stabilizer D (cls c x)
  have hWS : W ≤ St := by
    intro d hd
    have hd' : ((d : J) : G) ∈ Subgroup.zpowers c := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_subgroupOf.1 hd)
      exact Subgroup.mem_zpowers_iff.2 ⟨k, by rw [← hk, SubgroupClass.coe_zpow]⟩
    change d • cls c x = cls c x
    rw [hsmul, htriv _ _ (Subgroup.inv_mem _ hd')]
  have hle : Nat.card St ≤ 4 := by
    let f : ZMod 2 × ZMod 2 → G := fun p => x⁻¹ * sg c p.1 * x * sg c p.2
    have hf : ∀ d : St, ∃ p, f p = (((d : D) : J) : G)⁻¹ := by
      intro d
      have h : cls c x = cls c (x * (((d : D) : J) : G)⁻¹) := by
        rw [← hsmul]
        exact d.2.symm
      obtain ⟨i, j, h⟩ := (cls_eq_iff hc).1 h
      refine ⟨(i, j), ?_⟩
      simp only [f]
      rw [mul_assoc x⁻¹, mul_assoc x⁻¹, ← h, inv_mul_cancel_left]
    choose p hp using hf
    have : Function.Injective p := by
      intro d e h
      have := (hp d).symm.trans ((congrArg f h).trans (hp e))
      exact Subtype.ext (Subtype.ext (Subtype.ext (inv_injective this)))
    have := Nat.card_le_card_of_injective p this
    simpa using this
  have h2S : 2 ∣ Nat.card St := hW ▸ Subgroup.card_dvd_of_le hWS
  have hmul := St.card_mul_index
  rw [hD] at hmul
  have hS : Nat.card St = 2 ∨ Nat.card St = 4 := by
    have : 0 < Nat.card St := Nat.card_pos
    omega
  change Even St.index
  rcases hS with h | h <;> rw [h] at hmul
  · exact ⟨2, by omega⟩
  · exact ⟨1, by omega⟩

/-- **`all:four`.** Let `X` be an inverse-closed union of four-element cells for `⟨c⟩` (`FourCells`) with
one list of seeds that exhausts the cells once in each role (`SeedList`). Then `X` has a filling on four
points. If moreover `J` is a subgroup centralizing `c`, containing `c`, preserving `X` by right
multiplication, with `4 ∣ |J : ⟨c⟩|`, then `X` has a filling on six points. -/
theorem four_cells [Finite G] {c : G} {X : Set G} (hX : FourCells c X) {L : Type u} {a b d : L → G}
    (hL : SeedList c X a b d) :
    Fills (Fin 4) X ∧ ∀ J : Subgroup G, c ∈ J → (∀ w ∈ J, Commute w c) →
      (∀ x ∈ X, ∀ w ∈ J, x * w ∈ X) → 4 ∣ (Subgroup.zpowers c).relIndex J → Fills (Fin 6) X := by
  refine ⟨free_four hX hL, fun J hcJ hJc hJX h4 => ?_⟩
  obtain ⟨α, hα, β, hβ, heven⟩ := exists_even_orbits hX.ne_one hX.sq J hcJ hJc h4
  exact free_six hX hL (hJc α hα).eq (hJc β hβ).eq (fun x hx => hJX x hx α hα)
    (fun x hx => hJX x hx β hβ) fun x _ => heven x

end HPA

end
