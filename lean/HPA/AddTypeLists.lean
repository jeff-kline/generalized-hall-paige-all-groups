-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.AddType
public import HPA.Centre

/-! # Adding a simple type from lists, in the case of one position (`d = 1`)

`add_type` assumes `F 5 G` and `F 8 G` for every least failure with layer `S ^ d`.  `add_type_lists`
replaces this for `d = 1` by hypotheses on lists: for `Γ = G ⧸ (D ⊓ L)`, a finite connected groupoid of
formal arrows, on five and on eight points a sorting of `Γ` into the arrows whose composable fibres carry
lists, the invariance needed to restore the centre `D ⊓ L` (only if it is not trivial), and that
`R = End o × C_M` is a smaller group of the enlarged class with `6 ∣ |R|`, so that the induction gives
`F 5 R` and `F 8 R`.  That `D ⊓ L` is a cyclic 2-group in `L`, central in `L`, is derived from
`HPT.Shape`.  The cases `d = 2, 4, 5` are still assumed as before. -/

@[expose] public section

universe u

namespace HPA

open HPT CategoryTheory Assemble

/-- The lists and the arithmetic condition which give `F 5 G` and `F 8 G`.  `New` is the property of the
simple factors of the enlarged class, and `q` the quotient by `D ⊓ L`. -/
def ListData (New : ∀ (T : Type u) [Group T], Prop) {G Γ : Type u} [Group G] [Group Γ] (q : G →* Γ)
    (L : Subgroup G) : Prop :=
  ∃ (Ob : Type u) (_ : Groupoid.{u} Ob) (_ : Finite Ob) (_ : ∀ X Y : Ob, Finite (X ⟶ Y)) (o : Ob),
    (∀ A : Ob, Nonempty (o ⟶ A)) ∧
    (Factors New (End o × Multiplicative (ZMod (Nat.card Ob))) ∧
      Nat.card (End o × Multiplicative (ZMod (Nat.card Ob))) < Nat.card G ∧
      6 ∣ Nat.card (End o × Multiplicative (ZMod (Nat.card Ob)))) ∧
    ∀ v, v = 5 ∨ v = 8 → ∃ κ : Fin v → Fin v → Γ → Assemble.Arrow Ob,
      (∀ p r s : Fin v, p < r → r < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
        ListOn {γ | κ p r γ = ⟨B, A, a⟩} {γ | κ r s γ = ⟨C, B, b⟩}
          {γ | κ p s γ = ⟨C, A, b ≫ a⟩}) ∧
      (q.ker ≠ ⊥ → ∀ p r s : Fin v, p < r → r < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
        ∃ (p0 p1 p2 : G) (t : Γ), t ∈ L.map q ∧ t ≠ 1 ∧ t * t = 1 ∧
          strip (q p0) (q p1) {γ | κ p r γ = ⟨B, A, a⟩} ⊆ L.map q ∧
          strip (q p1) (q p2) {γ | κ r s γ = ⟨C, B, b⟩} ⊆ L.map q ∧
          strip (q p0) (q p2) {γ | κ p s γ = ⟨C, A, b ≫ a⟩} ⊆ L.map q ∧
          (t * ·) '' strip (q p0) (q p1) {γ | κ p r γ = ⟨B, A, a⟩} =
            strip (q p0) (q p1) {γ | κ p r γ = ⟨B, A, a⟩} ∧
          (t * ·) '' strip (q p0) (q p2) {γ | κ p s γ = ⟨C, A, b ≫ a⟩} =
            strip (q p0) (q p2) {γ | κ p s γ = ⟨C, A, b ≫ a⟩})

/-- **Five and eight points from the lists.**  `Z ≤ L` is normal in `G`, centralized by `L`, a cyclic
2-group; `ind` is the induction hypothesis. -/
theorem five_eight_of_listData (New : ∀ (T : Type u) [Group T], Prop) {G : Type u} [Group G] [Finite G]
    (L Z : Subgroup G) [Z.Normal] (hZL : Z ≤ L) (hcen : ∀ z ∈ Z, ∀ l ∈ L, l * z = z * l)
    (hcyc : IsCyclic Z) (h2 : IsPGroup 2 Z)
    (ind : ∀ (K : Type u) [Group K] [Finite K], Factors New K → Nat.card K < Nat.card G → Satisfies K)
    (data : ListData New (QuotientGroup.mk' Z) L) : F 5 G ∧ F 8 G := by
  obtain ⟨Ob, _, _, _, o, hconn, ⟨hfac, hlt, h6⟩, lists⟩ := data
  have : Finite (End o) := Finite.of_equiv (o ⟶ o) End.homEquiv.symm
  have : Nonempty Ob := ⟨o⟩
  have : NeZero (Nat.card Ob) := ⟨Nat.card_pos.ne'⟩
  have hR := ind _ hfac hlt
  have h3 : 3 ∣ Nat.card (End o × Multiplicative (ZMod (Nat.card Ob))) :=
    (by decide : 3 ∣ 6).trans h6
  have he : Even (Nat.card (End o × Multiplicative (ZMod (Nat.card Ob)))) :=
    even_iff_two_dvd.2 ((by decide : 2 ∣ 6).trans h6)
  have hk : (QuotientGroup.mk' Z).ker = Z := QuotientGroup.ker_mk' Z
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hcard⟩ := h2.exists_card_eq
  have go : ∀ v, v = 5 ∨ v = 8 → F v (End o × Multiplicative (ZMod (Nat.card Ob))) → F v G := by
    intro v hv hF
    obtain ⟨κ, hl, hs⟩ := lists v hv
    by_cases hb : (QuotientGroup.mk' Z).ker = ⊥
    · have inj : Function.Injective (QuotientGroup.mk' Z) := (MonoidHom.ker_eq_bot_iff _).1 hb
      have e : G ≃* G ⧸ Z := MulEquiv.ofBijective (QuotientGroup.mk' Z)
        ⟨inj, QuotientGroup.mk'_surjective Z⟩
      have : Finite (G ⧸ Z) := inferInstance
      exact F_of_mulEquiv e.symm (F_of_lists o hconn κ hl hF)
    · exact F_of_lists_centre o hconn (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z) L
        (hk.symm ▸ hZL) (hk.symm ▸ hcen) (hk.symm ▸ hcyc) k (hk.symm ▸ hcard) κ hl (hs hb) hF
  constructor
  · exact go 5 (Or.inl rfl) (hR 5 1 (by decide) le_rfl
      ⟨Or.inr (by decide), Or.inl (by rwa [mul_one]), fun _ => Or.inr (by decide)⟩)
  · exact go 8 (Or.inr rfl) (hR 8 1 (by decide) le_rfl
      ⟨Or.inl (by rwa [mul_one]), Or.inl (by rwa [mul_one]), fun _ => Or.inr (by decide)⟩)

/-- **Adding one simple type, with lists for one position.**  As `add_type`, but for `d = 1` the
assumption `F 5 G ∧ F 8 G` is replaced by `ListData` for `G ⧸ (D ⊓ L)`; `hResMany` is the old assumption
for `d = 2, 4, 5` only. -/
theorem add_type_lists
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h2gen : ∀ (H : Type u) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ∃ a b : H, Subgroup.closure {a, b} = ⊤)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h346 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → ¬ 3 ∣ Nat.card H →
      F 3 H → F 4 H → F 6 H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (Old : ∀ (T : Type u) [Group T], Prop)
    (hIso : ∀ (A B : Type u) [Group A] [Group B], (A ≃* B) → Old A → Old B)
    (hSuz : ∀ (T : Type u) [Group T] [Finite T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card T → Old T)
    (hOld : ∀ (H : Type u) [Group H] [Finite H], Factors Old H → Satisfies H)
    (S : Type u) [Group S] [Finite S] (h4 : F 4 S) (h6 : F 6 S)
    (hOne : ∀ (G : Type u) [Group G] [Finite G] (D L : Subgroup G) [(D ⊓ L).Normal],
      Factors (fun T _ => Old T ∨ Nonempty (T ≃* S)) G → Shape G D L →
      (∃ π : L →* (Fin 1 → S), Function.Surjective π ∧ ∀ x, π x = 1 ↔ x.1 ∈ D) →
      ListData (fun T _ => Old T ∨ Nonempty (T ≃* S)) (QuotientGroup.mk' (D ⊓ L)) L)
    (hResMany : ∀ (G : Type u) [Group G] [Finite G] (D L : Subgroup G),
      Factors (fun T _ => Old T ∨ Nonempty (T ≃* S)) G → Shape G D L →
      (∃ (d : ℕ) (π : L →* (Fin d → S)), Function.Surjective π ∧ (∀ x, π x = 1 ↔ x.1 ∈ D) ∧
        (d = 2 ∨ d = 4 ∨ d = 5) ∧ L ≠ ⊤) →
      (∀ (K : Type u) [Group K] [Finite K], Factors (fun T _ => Old T ∨ Nonempty (T ≃* S)) K →
        Nat.card K < Nat.card G → Satisfies K) → F 5 G ∧ F 8 G)
    (G : Type u) [Group G] [Finite G] (hG : Factors (fun T _ => Old T ∨ Nonempty (T ≃* S)) G) :
    Satisfies G := by
  refine add_type hHP hFT h2gen h23 h3' h346 h4568 Old hIso hSuz hOld S h4 h6 ?_ G hG
  intro G _ _ D L hfac hshape hd ind
  obtain ⟨d, π, hπ, hker, hd, hdL⟩ := hd
  by_cases h1 : d = 1
  · subst h1
    have := hshape.normal_D
    have := hshape.normal_L
    have := hshape.cyclic
    exact five_eight_of_listData (fun T _ => Old T ∨ Nonempty (T ≃* S)) L (D ⊓ L) inf_le_right
      (fun z hz l hl => hshape.centralizes l hl z hz.1) (Subgroup.isCyclic_of_le inf_le_left)
      (hshape.two_group.to_le inf_le_left) ind (hOne G D L hfac hshape ⟨π, hπ, hker⟩)
  · refine hResMany G D L hfac hshape ⟨d, π, hπ, hker, ?_, fun h => h1 (hdL h)⟩ ind
    rcases hd with h | h
    · exact absurd h h1
    · exact h

/-- **A list in `S` gives a list on a fibre.**  `e : S →* Γ` is injective (the layer `L ⧸ Z`) and `p₀`,
`p₁`, `p₂` are potentials: a list on `X`, `Y`, `W` in `S` gives one on the sets `p₀ (e X) p₁⁻¹`,
`p₁ (e Y) p₂⁻¹`, `p₀ (e W) p₂⁻¹`. -/
theorem listOn_of_layer {S Γ : Type u} [Group S] [Group Γ] (e : S →* Γ) (he : Function.Injective e)
    (p0 p1 p2 : Γ) {X Y W : Set S} (h : ListOn X Y W) :
    ListOn ((fun x => p0 * e x * p1⁻¹) '' X) ((fun y => p1 * e y * p2⁻¹) '' Y)
      ((fun w => p0 * e w * p2⁻¹) '' W) := by
  obtain ⟨Λ, x, y, z, bx, by', bz, hm⟩ := h
  have move : ∀ (s t : Γ) (V : Set S) (w : Λ → S), Set.BijOn w Set.univ V →
      Set.BijOn (fun l => s * e (w l) * t⁻¹) Set.univ ((fun v => s * e v * t⁻¹) '' V) := by
    intro s t V w bw
    have inj : Function.Injective fun v : S => s * e v * t⁻¹ := fun a b h =>
      he (mul_left_cancel (mul_right_cancel h))
    exact (inj.injOn.bijOn_image (s := V)).comp bw
  refine ⟨Λ, _, _, _, move p0 p1 X x bx, move p1 p2 Y y by', move p0 p2 W z bz, fun l => ?_⟩
  rw [← hm l, map_mul]
  group

/-- **Adding one simple type, with lists for every `d`.**  `add_type` with its assumption on `F 5 G` and
`F 8 G` replaced throughout by `ListData` for `G ⧸ (D ⊓ L)`.  The lists for a product of `d` copies of
`S` can be built position by position with `Assemble.listOn_of_positions` and `listOn_of_layer`; that
is not done here. -/
theorem add_type_all_lists
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h2gen : ∀ (H : Type u) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ∃ a b : H, Subgroup.closure {a, b} = ⊤)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h346 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → ¬ 3 ∣ Nat.card H →
      F 3 H → F 4 H → F 6 H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (Old : ∀ (T : Type u) [Group T], Prop)
    (hIso : ∀ (A B : Type u) [Group A] [Group B], (A ≃* B) → Old A → Old B)
    (hSuz : ∀ (T : Type u) [Group T] [Finite T], IsSimpleGroup T → (∃ a b : T, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card T → Old T)
    (hOld : ∀ (H : Type u) [Group H] [Finite H], Factors Old H → Satisfies H)
    (S : Type u) [Group S] [Finite S] (h4 : F 4 S) (h6 : F 6 S)
    (hList : ∀ (G : Type u) [Group G] [Finite G] (D L : Subgroup G) [(D ⊓ L).Normal],
      Factors (fun T _ => Old T ∨ Nonempty (T ≃* S)) G → Shape G D L →
      (∃ (d : ℕ) (π : L →* (Fin d → S)), Function.Surjective π ∧ (∀ x, π x = 1 ↔ x.1 ∈ D) ∧
        (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5) ∧ (L = ⊤ → d = 1)) →
      ListData (fun T _ => Old T ∨ Nonempty (T ≃* S)) (QuotientGroup.mk' (D ⊓ L)) L)
    (G : Type u) [Group G] [Finite G] (hG : Factors (fun T _ => Old T ∨ Nonempty (T ≃* S)) G) :
    Satisfies G := by
  refine add_type hHP hFT h2gen h23 h3' h346 h4568 Old hIso hSuz hOld S h4 h6 ?_ G hG
  intro G _ _ D L hfac hshape hd ind
  have := hshape.normal_D
  have := hshape.normal_L
  have := hshape.cyclic
  exact five_eight_of_listData (fun T _ => Old T ∨ Nonempty (T ≃* S)) L (D ⊓ L) inf_le_right
    (fun z hz l hl => hshape.centralizes l hl z hz.1) (Subgroup.isCyclic_of_le inf_le_left)
    (hshape.two_group.to_le inf_le_left) ind (hList G D L hfac hshape hd)

end HPA

end
