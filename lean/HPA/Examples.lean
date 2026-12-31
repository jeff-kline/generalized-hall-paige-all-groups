-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.LiftStates
public import HPA.PatternsMoving
public import HPA.AffineCells
public import HPA.Biset
public import HPA.HalvesFill
public import HPA.Centre

/-! # Small instances of hypothesis sets

A theorem with contradictory hypotheses passes the build and the axiom audit.  Each example here applies
one theorem to a small concrete instance, so that its hypotheses hold together.  Instances are given for
`Lift.five_points`, `rows_of_moving_patterns`, `Division.divide`, `AffineCells.aff_filling` (with
`Division.HallPaige`, a published theorem, still assumed), `Biset.biset_any_edge` and
`Halves.fills_four_six`, and for `Assemble.F_of_lists_centre` (hence also for `F_of_lists`).  An instance
of `ExchangeCells.exchange_list` is in `HPA/ExampleExchange.lean`.  None is built for
`Assemble.F_five_eight_of_packet` or `add_type_lists`. -/

@[expose] public section

namespace HPA

open HPT CategoryTheory

namespace Examples

/-! ## Five points: the free cell of `C_3` in `A_4` -/

/-- A `3`-cycle of `A_4`. -/
def c3 : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

/-- A double transposition. -/
def r4 : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

def tau4 : Multiplicative (ZMod 3) →* alternatingGroup (Fin 4) where
  toFun x := c3 ^ (x.toAdd : ZMod 3).val
  map_one' := by decide
  map_mul' := by decide

def cellX : Set (alternatingGroup (Fin 4)) := {g | ∀ a : ZMod 3, g ≠ tau4 (.ofAdd a)}

theorem sector4 : Lift.Sector tau4 (fun _ : Unit => r4) cellX := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have h : ∀ (a b c : ZMod 3), Lift.el tau4 (fun _ : Unit => r4) () a b ≠ tau4 (.ofAdd c) := by
      decide
    rintro ⟨⟨⟩, a, b⟩ - c
    exact h a b c
  · have h : ∀ a b a' b' : ZMod 3, Lift.el tau4 (fun _ : Unit => r4) () a b =
        Lift.el tau4 (fun _ : Unit => r4) () a' b' → a = a' ∧ b = b' := by
      decide
    rintro ⟨⟨⟩, a, b⟩ - ⟨⟨⟩, a', b'⟩ - e
    obtain ⟨rfl, rfl⟩ := h a b a' b' e
    rfl
  · have h : ∀ g : alternatingGroup (Fin 4), (∀ a : ZMod 3, g ≠ tau4 (.ofAdd a)) →
        ∃ a b : ZMod 3, Lift.el tau4 (fun _ : Unit => r4) () a b = g := by
      unfold Lift.el
      decide
    intro g hg
    obtain ⟨a, b, e⟩ := h g hg
    exact ⟨((), a, b), trivial, e⟩
  · have h : ∀ g : alternatingGroup (Fin 4), (∀ a : ZMod 3, g ≠ tau4 (.ofAdd a)) →
        ∀ a : ZMod 3, g⁻¹ ≠ tau4 (.ofAdd a) := by
      decide
    exact h

/-- The hypotheses of `Lift.five_points` hold together. -/
theorem five_points_instance : Fills (Fin 5) cellX := by
  have h : ∃ a b : ZMod 3, Lift.el tau4 (fun _ : Unit => r4) () 0 0 *
      Lift.el tau4 (fun _ : Unit => r4) () 1 0 = Lift.el tau4 (fun _ : Unit => r4) () a b := by
    unfold Lift.el
    decide
  obtain ⟨a, b, h⟩ := h
  refine Lift.five_points tau4 (fun _ : Unit => r4) cellX sector4 (Equiv.refl _) (Equiv.refl _)
    (fun k _ => ![0, a, 1] k) (fun k _ => ![0, b, 0] k) fun x => ?_
  exact h

/-! ## Patterns whose two positions are exchanged -/

abbrev C2 := Multiplicative (ZMod 2)

instance : MulAction.IsPretransitive C2 PUnit := ⟨fun _ _ => ⟨1, rfl⟩⟩

/-- One local object at each of two positions, exchanged by `C_2`. -/
noncomputable def movingData : Patterns.Moving.Data C2 PUnit C2 (ActionCategory C2 C2) where
  pos X := X.back
  pat _ := PUnit.unit
  deg f := f.hom
  deg_comp _ _ := rfl
  deg_pos f := f.map_val
  deg_pat _ := rfl

noncomputable def movingObj : Patterns.Moving.Obj movingData :=
  ⟨PUnit.unit, fun j => (j : ActionCategory C2 C2), fun _ => rfl, fun _ => rfl⟩

/-- The hypotheses of `rows_of_moving_patterns` hold together: the loop group has order `1 * 2`
divided by the one pattern. -/
theorem moving_instance :
    (Patterns.Moving.loopDeg movingObj).range = MulAction.stabilizer C2 (PUnit.unit : PUnit.{1}) := by
  have : ∀ X Y : ActionCategory C2 C2, Finite (X ⟶ Y) := fun X Y =>
    Finite.of_injective (fun f => f.hom) fun f g h => Functor.Elements.Hom.ext h
  have : Finite (ActionCategory C2 C2) := Finite.of_equiv _ (ActionCategory.objEquiv C2 C2)
  refine (Patterns.rows_of_moving_patterns movingData (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ => one_pos) (fun _ _ => one_pos) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ ?_
    movingObj).2.2.2.2.1
  · intro X Y k h _
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨⟨k, h⟩, rfl⟩, fun f => ?_⟩
    exact Subtype.ext (Functor.Elements.Hom.ext f.2)
  · intro P j
    refine Nat.card_eq_one_iff_exists.2
      ⟨⟨(j : ActionCategory C2 C2), rfl, rfl⟩, fun X => Subtype.ext ?_⟩
    show X.1 = (j : ActionCategory C2 C2)
    exact (ActionCategory.back_coe X.1).symm.trans (congrArg (fun k : C2 => (k : ActionCategory C2 C2)) X.2.2)

/-! ## Division: one row and one cell at `p = 3` -/

abbrev V2 := Multiplicative (ZMod 3 × ZMod 3)

def pr1 : V2 →* Division.M 3 := (AddMonoidHom.fst (ZMod 3) (ZMod 3)).toMultiplicative
def pr2 : V2 →* Division.M 3 := (AddMonoidHom.snd (ZMod 3) (ZMod 3)).toMultiplicative

theorem indep12 : Division.Indep pr1 pr2 := by
  intro a b h
  have h1 := h (.ofAdd (1, 0))
  have h2 := h (.ofAdd (0, 1))
  change a * 1 + b * 0 = 0 at h1
  change a * 0 + b * 1 = 0 at h2
  exact ⟨by simpa using h1, by simpa using h2⟩

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The hypotheses of `Division.divide` hold together (free cells). -/
theorem divide_instance : ∃ (R : Type) (_ : Finite R) (_row : R → Unit) (u : R → Fin 3 → V2),
    Function.Bijective (fun z : R × Fin 3 => (⟨(),
      QuotientGroup.mk (u z.1 z.2, u z.1 (z.2 + 1))⟩ :
        Σ _ : Unit, (V2 × V2) ⧸ (⊥ : Subgroup (V2 × V2)))) := by
  have bot : ∀ q ∈ (⊥ : Subgroup (V2 × V2)), q = 1 := fun q h => Subgroup.mem_bot.1 h
  refine Division.divide (p := 3) (Row := Unit) (Cell := Unit) (fun _ _ => ()) (fun _ => V2)
    (fun _ => V2) (fun _ _ => V2) (fun _ _ => MulEquiv.refl V2) (fun _ _ => MulEquiv.refl V2)
    (fun _ => ⊥) (fun _ => ?_) (fun _ q h _ => by rw [bot q h]; rfl)
    (fun _ q h _ => by rw [bot q h]; rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => ⟨pr1, pr2, indep12, fun q h => by rw [bot q h]; rfl, fun q h => by rw [bot q h]; rfl⟩)
    (fun _ => ⟨pr1, pr2, indep12, fun q h => by rw [bot q h]; rfl, fun q h => by rw [bot q h]; rfl⟩)
    (fun _ _ f => ⟨fun _ q h => by rw [bot q h]; exact map_one f,
      fun _ q h => by rw [bot q h]; exact map_one f⟩)
    (fun _ => Or.inl fun _ => rfl)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _), Nat.card_prod,
    Nat.card_unique, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ## Affine cells -/

abbrev Q4 := Fin 4 → ZMod 3
abbrev U4 := Multiplicative Q4 × (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))

def co (i : Fin 4) : U4 →* Division.M 3 :=
  (Pi.evalAddMonoidHom (fun _ : Fin 4 => ZMod 3) i).toMultiplicative.comp (MonoidHom.fst _ _)

theorem indep_co : Division.Indep (co 0) (co 1) := by
  intro a b h
  have h1 := h (.ofAdd (Pi.single 0 1), 1)
  have h2 := h (.ofAdd (Pi.single 1 1), 1)
  have e00 : (Pi.single 0 1 : Q4) 0 = 1 := by decide
  have e01 : (Pi.single 0 1 : Q4) 1 = 0 := by decide
  have e10 : (Pi.single 1 1 : Q4) 0 = 0 := by decide
  have e11 : (Pi.single 1 1 : Q4) 1 = 1 := by decide
  change a * (Pi.single 0 1 : Q4) 0 + b * (Pi.single 0 1 : Q4) 1 = 0 at h1
  change a * (Pi.single 1 1 : Q4) 0 + b * (Pi.single 1 1 : Q4) 1 = 0 at h2
  rw [e00, e01] at h1
  rw [e10, e11] at h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- The hypotheses of `AffineCells.aff_filling` other than `Division.HallPaige` hold together. -/
theorem aff_instance (hHP : Division.HallPaige.{0}) :
    ∃ (R : Type) (_ : Finite R) (u : R → Fin 3 → U4),
      Function.Surjective (fun z : R × Fin 3 =>
        (QuotientGroup.mk (u z.1 z.2, u z.1 (z.2 + 1)) : (U4 × U4) ⧸ (⊥ : Subgroup (U4 × U4)))) := by
  have bot : ∀ q ∈ (⊥ : Subgroup (U4 × U4)), q = 1 := fun q h => Subgroup.mem_bot.1 h
  have comapBot : (⊥ : Subgroup (U4 × U4)).comap
      (((MulEquiv.refl U4 : U4 →* U4)).prodMap (MulEquiv.refl U4 : U4 →* U4)) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun q h => ?_
    exact Subgroup.mem_bot.1 h
  have stab : AffineCells.stabImage 3 (MonoidHom.fst (Multiplicative Q4) _ : U4 →* _)
      (MonoidHom.fst (Multiplicative Q4) _ : U4 →* _) ⊥ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    obtain ⟨q, hq, rfl⟩ := hz
    rw [Subgroup.mem_bot.1 hq]
    rfl
  have rank : Module.finrank (ZMod 3) Q4 = 4 := by
    rw [Module.finrank_fin_fun]
  obtain ⟨σ, R, hR, row, u, hu⟩ := AffineCells.aff_filling (p := 3) hHP (Row := Unit)
    (Cell := Unit) (fun _ _ => ()) (fun _ => U4) (fun _ => U4) (fun _ _ => U4)
    (fun _ _ => MulEquiv.refl U4) (fun _ _ => MulEquiv.refl U4) (fun _ => ⊥)
    (fun _ => by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _), Nat.card_prod,
        Nat.card_unique, Nat.card_eq_fintype_card, Fintype.card_fin])
    (fun _ q h _ => by rw [bot q h]; rfl) (fun _ q h _ => by rw [bot q h]; rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Q4) (fun _ _ => MonoidHom.fst _ _)
    (fun _ _ x => ⟨(x, 1), rfl⟩) (fun _ => co 0) (fun _ => co 1)
    (fun _ q h => by rw [bot q h]; rfl) (fun _ q h => by rw [bot q h]; rfl)
    (fun _ _ => indep_co)
    (fun _ _ u h => by
      change u.1 = 1 at h
      change Multiplicative.ofAdd (u.1.toAdd 0) = 1
      rw [h]; rfl)
    (fun _ _ u h => by
      change u.1 = 1 at h
      change Multiplicative.ofAdd (u.1.toAdd 1) = 1
      rw [h]; rfl)
    (fun _ => 4) (fun _ => 0) (fun _ => 0) (fun _ _ => rank) (fun _ => le_rfl)
    (fun _ _ => by rw [comapBot, stab, finrank_bot])
    (fun _ _ => by
      rw [comapBot, stab, Submodule.comap_bot,
        LinearMap.ker_eq_bot.2 LinearMap.inr_injective, finrank_bot])
    (fun _ => by
      refine ⟨(⊥ : Subgroup (Multiplicative Q4)).prod ⊤, ?_, ?_, ?_⟩
      · rintro x ⟨h, -⟩
        exact MonoidHom.mem_ker.2 (Subgroup.mem_bot.1 h)
      · refine IsPGroup.of_card (n := 2) ?_
        rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_bot,
          Subgroup.card_top, one_mul, Nat.card_prod]
        exact congrArg₂ (· * ·) (Nat.card_zmod 2) (Nat.card_zmod 2)
      · intro hc
        obtain ⟨g, hg⟩ := hc.exists_ofOrder_eq_natCard
        have card : Nat.card ((⊥ : Subgroup (Multiplicative Q4)).prod
            (⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))) = 4 := by
          rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_bot,
            Subgroup.card_top, one_mul, Nat.card_prod]
          exact congrArg₂ (· * ·) (Nat.card_zmod 2) (Nat.card_zmod 2)
        have sq : g ^ 2 = 1 := by
          obtain ⟨⟨a, b⟩, h⟩ := g
          refine Subtype.ext (Prod.ext ?_ ?_)
          · change a ^ 2 = 1
            rw [Subgroup.mem_bot.1 (show a ∈ (⊥ : Subgroup (Multiplicative Q4)) from h.1), one_pow]
          · change b ^ 2 = 1
            have : ∀ b : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), b ^ 2 = 1 := by decide
            exact this b
        have := orderOf_dvd_of_pow_eq_one sq
        rw [hg, card] at this
        omega)
  refine ⟨R, hR, u, fun w => ?_⟩
  obtain ⟨z, hz⟩ := hu.2.2.surjective ⟨(), w⟩
  exact ⟨z, eq_of_heq (Sigma.mk.inj hz).2⟩

/-! ## Matching after division: three copies of `C_3` -/

abbrev C3 := Multiplicative (ZMod 3)

theorem complete_of_cube {D : Type} [Group D] (h : ∀ d : D, d ^ 3 = 1) : HasCompleteMapping D := by
  have e : ∀ d : D, d * d = d⁻¹ := fun d =>
    eq_inv_of_mul_eq_one_left (by rw [← h d, pow_succ, sq])
  refine ⟨fun d => d * d, ?_, ?_⟩
  · simp only [e]
    exact inv_involutive.bijective
  · simp only [inv_mul_cancel_left]
    exact Function.bijective_id

/-- The hypotheses of `Biset.biset_any_edge` hold together. -/
theorem biset_instance : ∃ (R : Type) (_ : Finite R) (a b c : R → (⊤ : Subgroup C3)),
    ∀ r, ((a r : C3) * 1 * (b r : C3)⁻¹) * ((b r : C3) * 1 * (c r : C3)⁻¹) =
      (a r : C3) * 1 * (c r : C3)⁻¹ := by
  have card : Nat.card (⊤ : Subgroup C3) = 3 := by
    rw [Subgroup.card_top]
    exact Nat.card_zmod 3
  have mem : ∀ p : Biset.stab (⊤ : Subgroup C3) ⊤ 1, (p.1.1 : C3) = (p.1.2 : C3) := fun p => by
    have h : (p.1.1 : C3) * 1 * (p.1.2 : C3)⁻¹ = 1 := p.2
    rwa [mul_one, mul_inv_eq_one] at h
  have st : Nat.card (Biset.stab (⊤ : Subgroup C3) ⊤ 1) = 3 := by
    refine (Nat.card_congr (β := (⊤ : Subgroup C3))
      { toFun := fun p => p.1.1
        invFun := fun a => ⟨(a, a), by
          change (a : C3) * 1 * (a : C3)⁻¹ = 1
          rw [mul_one, mul_inv_cancel]⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (mem p)))
        right_inv := fun _ => rfl }).trans card
  have fix : ∀ (a : (⊤ : Subgroup C3)) (ξ : (⊤ : Subgroup C3) ⧸ (⊥ : Subgroup _)),
      a • ξ = ξ → a = 1 := by
    intro a ξ h
    induction ξ using QuotientGroup.induction_on with
    | H g =>
      have h' := QuotientGroup.eq.1 h
      rw [Subgroup.mem_bot, inv_mul_eq_one] at h'
      exact mul_eq_right.1 (show a * g = g from h')
  have E : Biset.EdgeHyp (⊤ : Subgroup C3) ⊤ 1 ⊥ ⊥ 1 := by
    have one : ∀ p : Biset.stab (⊤ : Subgroup C3) ⊤ 1, p.1.1 = 1 → p = 1 := fun p h => by
      have h2 : p.1.2 = 1 := Subtype.ext (by rw [← mem p, h])
      exact Subtype.ext (Prod.ext h h2)
    have one' : ∀ p : Biset.stab (⊤ : Subgroup C3) ⊤ 1, p.1.2 = 1 → p = 1 := fun p h =>
      one p (Subtype.ext (by rw [mem p, h]))
    refine ⟨fun p ξ h ξ' => ?_, fun p η h η' => ?_, ?_, ?_, fun p h _ => ?_⟩
    · rw [fix _ _ h, one_smul]
    · rw [fix _ _ h, one_smul]
    · refine Nat.card_eq_one_iff_exists.2 ⟨⟨1, fun ξ => one_smul _ ξ⟩, fun p => Subtype.ext ?_⟩
      exact one _ (fix _ _ (p.2 (QuotientGroup.mk 1)))
    · refine Nat.card_eq_one_iff_exists.2 ⟨⟨1, fun ξ => one_smul _ ξ⟩, fun p => Subtype.ext ?_⟩
      exact one' _ (fix _ _ (p.2 (QuotientGroup.mk 1)))
    · exact one p (fix _ _ (h (QuotientGroup.mk 1)))
  have cube : ∀ d : Biset.DGroup (⊤ : Subgroup C3) ⊤ 1 ⊥ ⊥, d ^ 3 = 1 := by
    intro d
    induction d using QuotientGroup.induction_on with
    | H p =>
      have : p ^ 3 = 1 := (congrArg (p ^ ·) st.symm).trans pow_card_eq_one'
      rw [← QuotientGroup.mk_pow, this, QuotientGroup.mk_one]
  have bot : Nat.card (⊥ : Subgroup (⊤ : Subgroup C3)) = 1 := Subgroup.card_bot
  obtain ⟨R, hR, a, b, c, h, -⟩ := Biset.biset_any_edge (A := C3) ⊤ ⊤ ⊤ ⊥ ⊥ ⊥ 1 1 1 (mul_one _)
    3 1 3 1 1 card card card bot bot bot st st st E E E rfl
    (Or.inl (Or.inl (complete_of_cube cube)))
  exact ⟨R, hR, a, b, c, h⟩

/-! ## Fillings at four and six points: `S_3` over a subgroup of order two -/

abbrev S3 := Equiv.Perm (Fin 3)

def sw : S3 := Equiv.swap 0 1
def rot : S3 := Equiv.swap 0 1 * Equiv.swap 1 2

def H2 : Subgroup S3 where
  carrier := {g | g = 1 ∨ g = sw}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    exacts [Or.inl (one_mul _), Or.inr (one_mul _), Or.inr (mul_one _), Or.inl (by decide)]
  inv_mem' := by
    rintro a (rfl | rfl)
    exacts [Or.inl inv_one, Or.inr (by decide)]

theorem mem_H2 (g : S3) : g ∈ H2 ↔ g = 1 ∨ g = sw := Iff.rfl

theorem cell_H2 (w : S3) : w ∈ cell H2 H2 rot ↔ ¬ (w = 1 ∨ w = sw) := by
  have h : ∀ w : S3, (∃ h ∈ [1, sw], ∃ k ∈ [1, sw], w = h * rot * k) ↔ ¬ (w = 1 ∨ w = sw) := by
    decide
  have l : ∀ g : S3, g ∈ H2 ↔ g ∈ [1, sw] := fun g => by
    rw [mem_H2, List.mem_cons, List.mem_singleton]
  rw [← h w]
  simp only [cell, Set.mem_ofPred_eq, l]

/-- The hypotheses of `Halves.fills_four_six` hold together. -/
theorem halves_instance : Fills (Fin 4) (cell H2 H2 rot) ∧ Fills (Fin 6) (cell H2 H2 rot) := by
  have : Fintype H2 := Fintype.ofFinite _
  have q : ∀ a b : S3, (a : S3 ⧸ H2) = b ↔ a⁻¹ * b = 1 ∨ a⁻¹ * b = sw := fun a b =>
    QuotientGroup.eq
  refine Halves.fills_four_six (I := Unit) H2 rot rot (rot * rot) rfl ?_ ?_ ?_ (fun _ => 1) ?_
    ⟨sw, Or.inr rfl⟩ ?_ ⊥ ?_ 1 ?_ ?_
  · rw [cell_H2]; decide
  · rw [cell_H2]; decide
  · have h : ∀ w : S3, ¬ (w = 1 ∨ w = sw) → ¬ (w⁻¹ = 1 ∨ w⁻¹ = sw) := by decide
    intro w hw
    rw [cell_H2] at hw ⊢
    exact h w hw
  · refine ⟨?_, ?_, ?_⟩
    · rintro (i | i) -
      · exact ⟨1, one_mem _, rfl⟩
      · have h : (((1 : H2) : S3) * (rot * rot) : S3 ⧸ H2) = ((sw * rot : S3) : S3 ⧸ H2) := by
          rw [q]; decide
        exact ⟨sw, Or.inr rfl, h⟩
    · have ne : (((1 : H2) : S3) * rot : S3 ⧸ H2) ≠ (((1 : H2) : S3) * (rot * rot) : S3 ⧸ H2) := by
        rw [Ne, q]; decide
      rintro (i | i) - (j | j) - e
      · rfl
      · exact absurd e ne
      · exact absurd e.symm ne
      · rfl
    · rintro t ⟨h, hh, rfl⟩
      rcases (mem_H2 h).1 hh with rfl | rfl
      · exact ⟨Sum.inl (), trivial, rfl⟩
      · have e : (((1 : H2) : S3) * (rot * rot) : S3 ⧸ H2) = ((sw * rot : S3) : S3 ⧸ H2) := by
          rw [q]; decide
        exact ⟨Sum.inr (), trivial, e⟩
  · intro w hw m h
    rw [cell_H2] at hw
    rcases Nat.even_or_odd m with he | ⟨k, rfl⟩
    · exact he
    have s2 : sw ^ 2 = 1 := by decide
    have e : sw ^ (2 * k + 1) = sw := by rw [pow_succ, pow_mul, s2, one_pow, one_mul]
    change (((sw ^ (2 * k + 1) * w : S3)) : S3 ⧸ H2) = (w : S3 ⧸ H2) at h
    rw [e, q] at h
    have key : ∀ w : S3, ¬ (w = 1 ∨ w = sw) → ¬ ((sw * w)⁻¹ * w = 1 ∨ (sw * w)⁻¹ * w = sw) := by
      decide
    exact absurd h (key w hw)
  · intro p
    have h : ∀ p : S3, p = 1 ∨ p = sw → (rot⁻¹ * p * rot = 1 ∨ rot⁻¹ * p * rot = sw → p = 1) := by
      decide
    rw [Subgroup.mem_bot, mem_H2]
    constructor
    · rintro rfl
      exact Or.inl (by simp)
    · intro hp
      exact Subtype.ext (h p p.2 hp)
  · intro p
    have e : p = 1 := Subsingleton.elim _ _
    subst e
    change ((1 : H2) : S3) = rot⁻¹ * 1 * rot
    simp
  · refine ⟨id, Function.bijective_id, ?_⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨1, Subsingleton.elim _ _⟩⟩

/-! ## Lists over `G ⧸ Z`: `G = C_2^3`, `Z = C_2` -/

abbrev K4 := Multiplicative (ZMod 2 × ZMod 2)
abbrev E8 := Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2)

/-- The hypotheses of `Assemble.F_of_lists_centre` hold together (one object, `Z` of order two). -/
theorem centre_instance : F 3 E8 := by
  let o : Discrete PUnit.{1} := ⟨PUnit.unit⟩
  let q : E8 →* K4 := MonoidHom.fst _ _
  let e2 : Multiplicative (ZMod 2) ≃* q.ker :=
    { toFun := fun z => ⟨(1, z), rfl⟩
      invFun := fun g => g.1.2
      left_inv := fun _ => rfl
      right_inv := fun g => Subtype.ext (Prod.ext (MonoidHom.mem_ker.1 g.2).symm rfl)
      map_mul' := fun a b => Subtype.ext (Prod.ext (one_mul 1).symm rfl) }
  have all : ∀ (A B : Discrete PUnit.{1}) (a : B ⟶ A),
      {_γ : K4 | (⟨o, o, 𝟙 o⟩ : Assemble.Arrow (Discrete PUnit.{1})) = ⟨B, A, a⟩} = Set.univ := by
    intro A B a
    have h : (⟨o, o, 𝟙 o⟩ : Assemble.Arrow (Discrete PUnit.{1})) = ⟨B, A, a⟩ := by
      obtain ⟨⟨⟩⟩ := A
      obtain ⟨⟨⟩⟩ := B
      have : a = 𝟙 _ := Subsingleton.elim _ _
      rw [this]
    exact Set.eq_univ_of_forall fun _ => h
  have list : Assemble.ListOn (Set.univ : Set K4) Set.univ Set.univ := by
    let th : K4 → K4 := fun g => .ofAdd (g.toAdd.2, g.toAdd.1 + g.toAdd.2)
    have b1 : Function.Bijective th := by
      refine Finite.injective_iff_bijective.1 ?_
      unfold Function.Injective
      decide
    have b2 : Function.Bijective fun g => g * th g := by
      refine Finite.injective_iff_bijective.1 ?_
      unfold Function.Injective
      decide
    exact ⟨K4, id, th, fun g => g * th g, Set.bijOn_univ.2 Function.bijective_id,
      Set.bijOn_univ.2 b1, Set.bijOn_univ.2 b2, fun _ => rfl⟩
  have sub : ∀ X : Set K4, X ⊆ (⊤ : Subgroup E8).map q := fun X g _ =>
    ⟨(g, 1), Subgroup.mem_top _, rfl⟩
  have inv : ∀ t : K4, (t * ·) '' Assemble.strip (q 1) (q 1) Set.univ =
      Assemble.strip (q 1) (q 1) Set.univ := by
    intro t
    have h : Assemble.strip (q 1) (q 1) Set.univ = Set.univ := by
      simp [Assemble.strip]
    rw [h]
    exact Set.image_univ_of_surjective (Group.mulLeft_bijective t).surjective
  refine Assemble.F_of_lists_centre (Ob := Discrete PUnit.{1}) o (fun A => ?_) q
    (fun g => ⟨(g, 1), rfl⟩) ⊤ le_top (fun z _ l _ => mul_comm l z)
    ((MulEquiv.isCyclic e2).1 inferInstance) 1
    ((Nat.card_congr e2.toEquiv).symm.trans (Nat.card_zmod 2)) (fun _ _ _ => ⟨o, o, 𝟙 o⟩)
    (fun _ _ _ _ _ A B C a b => ?_) (fun _ _ _ _ _ A B C a b => ?_) ?_
  · obtain ⟨⟨⟩⟩ := A
    exact ⟨𝟙 o⟩
  · rw [all, all, all]
    exact list
  · refine ⟨1, 1, 1, .ofAdd (1, 0), sub _ (Set.mem_univ (.ofAdd (1, 0) : K4)), by decide,
      by decide, sub _, sub _, sub _, ?_, ?_⟩
    · rw [all]
      exact inv _
    · rw [all]
      exact inv _
  · -- one block of three points over the trivial group
    have triv : ∀ x : End o × Multiplicative
        (ZMod (Nat.card (Discrete PUnit.{1}))), x = 1 := by
      have : Nat.card (Discrete PUnit.{1}) = 1 := by
        rw [Nat.card_congr (discreteEquiv), Nat.card_unique]
      have : Subsingleton (End o) := (End.homEquiv (X := o)).subsingleton
      have : Subsingleton (ZMod (Nat.card (Discrete PUnit.{1}))) := by
        rw [‹Nat.card (Discrete PUnit.{1}) = 1›]
        exact inferInstanceAs (Subsingleton (Fin 1))
      have : Subsingleton (Multiplicative (ZMod (Nat.card (Discrete PUnit.{1})))) := this
      exact fun x => Subsingleton.elim _ _
    refine ⟨PUnit, inferInstance, fun _ => Finset.univ, fun _ _ => 1,
      fun _ => by rfl, fun i j _ x => ?_⟩
    rw [triv x]
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨PUnit.unit, Finset.mem_univ _, Finset.mem_univ _,
      mul_inv_cancel _⟩, fun _ => Subtype.ext rfl⟩

end Examples

end HPA

end
