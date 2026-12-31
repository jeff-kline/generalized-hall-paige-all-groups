-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Halves
public import HPA.LiftStates

/-! # The fillings at four and six points (`all:halves`)

The colouring of the lemma is built from the cycles of `g`, and both fillings are assembled from the
flexible halves of `HPA/Halves.lean`. No colouring is assumed. -/

@[expose] public section

universe u

namespace HPA

open HPT

namespace Halves

variable {G : Type u} [Group G]

/-- Rows of three labels whose sides run once through `X` on every pair of points form a filling. -/
theorem fills_of_sides {P : Type} {E : Type*} {ρ : Type u} [Finite ρ] (lo hi : E → P)
    (pairs : ∀ p q : P, p ≠ q → ∃ e, (lo e = p ∧ hi e = q) ∨ (lo e = q ∧ hi e = p))
    (pairs_inj : ∀ e e', (lo e = lo e' ∧ hi e = hi e') ∨ (lo e = hi e' ∧ hi e = lo e') → e = e')
    (X : Set G) (hX : ∀ w ∈ X, w⁻¹ ∈ X) (v : ρ → Fin 3 → P) (hv : ∀ r, Function.Injective (v r))
    (lab : ρ → Fin 3 → G) (tl hd : ρ → Fin 3 → Fin 3)
    (sides : ∀ r i j, i ≠ j → ∃ s, (tl r s = i ∧ hd r s = j) ∨ (tl r s = j ∧ hd r s = i))
    (e : ρ → Fin 3 → E) (elo : ∀ r s, lo (e r s) = v r (tl r s))
    (ehi : ∀ r s, hi (e r s) = v r (hd r s)) (w : ρ → Fin 3 → G)
    (hw : ∀ r s, lab r (tl r s) * (lab r (hd r s))⁻¹ = w r s) (mem : ∀ r s, w r s ∈ X)
    (inj : ∀ r s r' s', e r s = e r' s' → w r s = w r' s' → (r, s) = (r', s'))
    (sur : ∀ d, ∀ x ∈ X, ∃ r s, e r s = d ∧ w r s = x) : Fills P X := by
  let τ : Multiplicative (ZMod 1) →* G := 1
  have el1 : ∀ (x : X) (a b : ZMod 1), Lift.el τ (fun x : X => (x : G)) x a b = x := by
    intro x a b
    simp [Lift.el, τ]
  have sec : Lift.Sector τ (fun x : X => (x : G)) X := by
    refine ⟨⟨fun t _ => ?_, fun t _ t' _ h => ?_, fun x hx => ?_⟩, hX⟩
    · simp only [el1]
      exact t.1.2
    · simp only [el1] at h
      exact Prod.ext (Subtype.ext h) (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    · exact ⟨(⟨x, hx⟩, 0, 0), trivial, el1 _ _ _⟩
  refine Lift.lift τ (fun x : X => (x : G)) X sec (E := E) (ι := ρ) lo hi pairs pairs_inj v hv lab
    tl hd sides e elo ehi (fun r s => ⟨w r s, mem r s⟩) (fun _ _ => 0) (fun _ _ => 0)
    (fun r s => (hw r s).trans (el1 ⟨w r s, mem r s⟩ 0 0).symm) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => rfl)
    (fun _ _ _ => 1) (fun _ x a b => ⟨a - 1 * b, rfl, fun c h => h.symm⟩) (fun _ _ => rfl) ?_
  constructor
  · rintro ⟨r, s⟩ ⟨r', s'⟩ h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact inj r s r' s' h.1 h.2.1
  · rintro ⟨d, x, c⟩
    obtain ⟨r, s, h1, h2⟩ := sur d x x.2
    exact ⟨(r, s), Prod.ext h1 (Prod.ext (Subtype.ext h2) (Subsingleton.elim _ _))⟩

/-- `fills_of_sides` when the sides on each pair `d` are listed by two index types `M d` and `M' d`. -/
theorem fills_of_pairs {P : Type} {E : Type*} {ρ : Type u} [Finite ρ] (lo hi : E → P)
    (pairs : ∀ p q : P, p ≠ q → ∃ e, (lo e = p ∧ hi e = q) ∨ (lo e = q ∧ hi e = p))
    (pairs_inj : ∀ e e', (lo e = lo e' ∧ hi e = hi e') ∨ (lo e = hi e' ∧ hi e = lo e') → e = e')
    (X : Set G) (hX : ∀ w ∈ X, w⁻¹ ∈ X) (v : ρ → Fin 3 → P) (hv : ∀ r, Function.Injective (v r))
    (lab : ρ → Fin 3 → G) (tl hd : ρ → Fin 3 → Fin 3)
    (sides : ∀ r i j, i ≠ j → ∃ s, (tl r s = i ∧ hd r s = j) ∨ (tl r s = j ∧ hd r s = i))
    (e : ρ → Fin 3 → E) (elo : ∀ r s, lo (e r s) = v r (tl r s))
    (ehi : ∀ r s, hi (e r s) = v r (hd r s)) (w : ρ → Fin 3 → G)
    (hw : ∀ r s, lab r (tl r s) * (lab r (hd r s))⁻¹ = w r s)
    {M M' : E → Type*} (φ : (d : E) → M d ⊕ M' d → ρ × Fin 3)
    (φe : ∀ d m, e (φ d m).1 (φ d m).2 = d)
    (φsur : ∀ t : ρ × Fin 3, ∃ d m, φ d m = t)
    (hφ : ∀ d, Set.BijOn (fun m => w (φ d m).1 (φ d m).2) Set.univ X) : Fills P X := by
  refine fills_of_sides lo hi pairs pairs_inj X hX v hv lab tl hd sides e elo ehi w hw
    (fun r s => ?_) (fun r s r' s' h1 h2 => ?_) (fun d x hx => ?_)
  · obtain ⟨d, m, h⟩ := φsur (r, s)
    have := (hφ d).mapsTo (Set.mem_univ m)
    rwa [show w r s = w (φ d m).1 (φ d m).2 by rw [h]]
  · obtain ⟨d, m, h⟩ := φsur (r, s)
    obtain ⟨d', m', h'⟩ := φsur (r', s')
    have a := φe d m
    have a' := φe d' m'
    rw [h] at a
    rw [h'] at a'
    have hd' : d = d' := a.symm.trans (h1.trans a')
    subst hd'
    have : m = m' := (hφ d).injOn trivial trivial (by
      rw [h, h']
      exact h2)
    rw [← h, ← h', this]
  · obtain ⟨m, -, hm⟩ := (hφ d).surjOn hx
    exact ⟨_, _, φe d m, hm⟩

/-- A set of base representatives in which every `b` and every `c` occurs `n` times. -/
def Half {E B : Type*} (β γ : E → B) (n : ℕ) (Z : Set E) : Prop :=
  (∀ b, Nat.card {e // e ∈ Z ∧ β e = b} = n) ∧ (∀ c, Nat.card {e // e ∈ Z ∧ γ e = c} = n)

/-- The outer rows of one half over the oriented matching: `half_list` for a set of representatives. -/
theorem outer {I E : Type u} [Finite I] [Finite E] (H : Subgroup G) [Finite H] (x y z : G)
    (hxyz : x * y = z) (a : I → H) (X : Set G)
    (hX : Set.BijOn (Sum.elim (fun t : I × H => (a t.1 : G) * x * (t.2 : G)⁻¹)
      (fun t : I × H => (a t.1 : G) * z * (t.2 : G)⁻¹)) Set.univ X)
    (β γ : E → H) (Z : Set E) (hZ : Half β γ (Nat.card I) Z) :
    ∃ i : Z → I,
      (∀ d : Z, ((a (i d) : G) * x * (β d : G)⁻¹) * ((β d : G) * y * (γ d : G)⁻¹) =
        (a (i d) : G) * z * (γ d : G)⁻¹) ∧
      Set.BijOn (Sum.elim (fun d : Z => (a (i d) : G) * x * (β d : G)⁻¹)
        (fun d : Z => (a (i d) : G) * z * (γ d : G)⁻¹)) Set.univ X :=
  half_list H x y z hxyz a X hX (fun d : Z => β d) (fun d : Z => γ d)
    (fun b => (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ Z) (β · = b))).trans
      (hZ.1 b))
    (fun c => (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ Z) (γ · = c))).trans
      (hZ.2 c))

/-- The colouring, the base representatives and the inner rows of `all:halves`. The inner rows have
spokes running once through the two prescribed colour classes, base rows `U`, and leave the half
`(range u)ᶜ` unused. -/
theorem inner_data {I : Type u} [Finite I] (H : Subgroup G) [Finite H] (x y z : G) (hxyz : x * y = z)
    (hy : y ∈ cell H H x) (hz : z ∈ cell H H x) (hinv : ∀ w ∈ cell H H x, w⁻¹ ∈ cell H H x)
    (a : I → H)
    (hm : Set.BijOn (Sum.elim (fun i => (((a i : G) * x : G) : G ⧸ H))
      (fun i => (((a i : G) * z : G) : G ⧸ H))) Set.univ
      {t | ∃ h ∈ H, t = ((h * x : G) : G ⧸ H)})
    (g : H) (heven : ∀ w ∈ cell H H x, ∀ m : ℕ, ((((g : G) ^ m * w : G)) : G ⧸ H) = (w : G ⧸ H) →
      Even m)
    (P : Subgroup H) (hP : ∀ p : H, p ∈ P ↔ y⁻¹ * (p : G) * y ∈ H) (θ : P → H)
    (hθ : ∀ p : P, ((θ p : H) : G) = y⁻¹ * ((p : H) : G) * y) (hD : HasCompleteMapping P) :
    ∃ (E : Type u) (_ : Finite E) (β γ : E → H) (χ : G → Bool),
      Set.BijOn (fun e => (β e : G) * y * (γ e : G)⁻¹) Set.univ (cell H H x) ∧
      (∀ w, χ w⁻¹ = χ w) ∧
      (∀ δ, Half β γ (Nat.card I) {e | χ ((β e : G) * y * (γ e : G)⁻¹) = δ}) ∧
      ∀ α1 α2 : Bool, ∃ (N : Type u) (_ : Finite N) (lab : N → Fin 3 → G) (u : N → E),
        Function.Injective u ∧ Half β γ (Nat.card I) (Set.range u)ᶜ ∧
        Set.BijOn (fun n => lab n 0 * (lab n 1)⁻¹) Set.univ {w | w ∈ cell H H x ∧ χ w = α1} ∧
        Set.BijOn (fun n => lab n 0 * (lab n 2)⁻¹) Set.univ {w | w ∈ cell H H x ∧ χ w = α2} ∧
        ∀ n, lab n 1 * (lab n 2)⁻¹ = (β (u n) : G) * y * (γ (u n) : G)⁻¹ := by
  classical
  -- the cell and its targets
  have hcell : ∀ w ∈ cell H H x, ∀ h ∈ H, ∀ k ∈ H, h * w * k ∈ cell H H x := by
    rintro w ⟨h1, m1, k1, m2, rfl⟩ h m3 k m4
    exact ⟨h * h1, mul_mem m3 m1, k1 * k, mul_mem m2 m4, by group⟩
  have hL : ∀ h : H, ∀ w ∈ cell H H x, (h : G) * w ∈ cell H H x := fun h w hw => by
    simpa using hcell w hw h h.2 1 (one_mem _)
  have hR : ∀ h : H, ∀ w ∈ cell H H x, w * (h : G) ∈ cell H H x := fun h w hw => by
    simpa using hcell w hw 1 (one_mem _) h h.2
  have hxX : x ∈ cell H H x := ⟨1, one_mem _, 1, one_mem _, by group⟩
  have mk_mul : ∀ (w : G) (h : H), ((w * (h : G) : G) : G ⧸ H) = (w : G ⧸ H) := fun w h =>
    (QuotientGroup.eq.2 (by simp))
  let T : Type u := {t : G ⧸ H // ∃ h ∈ H, t = ((h * x : G) : G ⧸ H)}
  have tmem : ∀ w ∈ cell H H x, ∃ h ∈ H, ((w : G) : G ⧸ H) = ((h * x : G) : G ⧸ H) := by
    rintro w ⟨h, mh, k, mk, rfl⟩
    exact ⟨h, mh, mk_mul (h * x) ⟨k, mk⟩⟩
  let tg : ∀ w ∈ cell H H x, T := fun w hw => ⟨(w : G ⧸ H), tmem w hw⟩
  have : Finite T := by
    refine Finite.of_surjective (fun h : H => tg _ (hL h x hxX)) fun t => ?_
    obtain ⟨t, h, mh, rfl⟩ := t
    exact ⟨⟨h, mh⟩, rfl⟩
  -- the matching
  have bijT : Function.Bijective (Sum.elim (fun i => tg _ (hL (a i) x hxX))
      (fun i => tg _ (hL (a i) z hz))) := by
    have val : ∀ s, (Sum.elim (fun i => tg _ (hL (a i) x hxX)) (fun i => tg _ (hL (a i) z hz)) s).1 =
        Sum.elim (fun i => (((a i : G) * x : G) : G ⧸ H)) (fun i => (((a i : G) * z : G) : G ⧸ H))
          s := by
      rintro (i | i) <;> rfl
    refine ⟨fun s s' h => hm.injOn trivial trivial ?_, fun t => ?_⟩
    · rw [← val, ← val, h]
    · obtain ⟨s, -, hs⟩ := hm.surjOn t.2
      exact ⟨s, Subtype.ext ((val s).trans hs)⟩
  have cardT : Nat.card T = Nat.card I + Nat.card I := by
    rw [← Nat.card_congr (Equiv.ofBijective _ bijT), Nat.card_sum]
  -- the colouring of the targets
  let F : Equiv.Perm T := (MulAction.toPerm (g : G)).subtypeEquiv fun t => by
    constructor
    · rintro ⟨h, mh, rfl⟩
      exact ⟨g * h, mul_mem g.2 mh, by
        change (((g : G) * (h * x) : G) : G ⧸ H) = _
        rw [mul_assoc]⟩
    · rintro ⟨h, mh, e⟩
      refine ⟨(g : G)⁻¹ * h, mul_mem (inv_mem g.2) mh, ?_⟩
      have := congrArg (fun s : G ⧸ H => (g : G)⁻¹ • s) e
      change (g : G)⁻¹ • ((g : G) • t) = (((g : G)⁻¹ * (h * x) : G) : G ⧸ H) at this
      rwa [inv_smul_smul, ← mul_assoc] at this
  have Fpow : ∀ (m : ℕ) (t : T), ((F ^ m) t).1 = ((g : G) ^ m) • t.1 := by
    intro m
    induction m with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
      rfl
  obtain ⟨red, -, hred, -⟩ := Lift.exists_colour_section F (fun _ => (0 : ZMod 2)) fun t m ht => by
    refine ⟨?_, Finset.sum_const_zero⟩
    obtain ⟨w, hw, ew⟩ : ∃ w ∈ cell H H x, t.1 = (w : G ⧸ H) := by
      obtain ⟨h, mh, e⟩ := t.2
      exact ⟨h * x, hL ⟨h, mh⟩ x hxX, e⟩
    refine heven w hw m ?_
    have := (Fpow m t).symm.trans (congrArg Subtype.val ht)
    rw [ew] at this
    exact this
  let κ : G → Bool := fun w =>
    if h : ∃ k ∈ H, ((w : G) : G ⧸ H) = ((k * x : G) : G ⧸ H) then red ⟨_, h⟩ else false
  have κt : ∀ w (hw : w ∈ cell H H x), κ w = red (tg w hw) := fun w hw => dite_eq_left (tmem w hw)
  have κr : ∀ (w : G) (h : H), κ (w * h) = κ w := fun w h => by
    simp only [κ, mk_mul]
  have κg : ∀ w ∈ cell H H x, κ (g * w) = !κ w := fun w hw => by
    rw [κt w hw, κt _ (hL g w hw), ← hred]
    rfl
  -- half of the targets have each colour
  let Tp : Type u := {t : T // red t = true}
  let emb : Tp × Bool → T := fun j => if j.2 then F j.1.1 else j.1.1
  have embcol : ∀ j, red (emb j) = !j.2 := by
    rintro ⟨⟨t, ht⟩, s⟩
    cases s
    · simpa [emb] using ht
    · simp [emb, hred, ht]
  have embbij : Function.Bijective emb := by
    refine ⟨fun j j' h => ?_, fun t => ?_⟩
    · have hs : j.2 = j'.2 := by
        have := congrArg red h
        rw [embcol, embcol] at this
        exact Bool.not_inj this
      obtain ⟨t, s⟩ := j
      obtain ⟨t', s'⟩ := j'
      dsimp only at hs
      subst hs
      cases s
      · exact Prod.ext (Subtype.ext h) rfl
      · exact Prod.ext (Subtype.ext (F.injective h)) rfl
    · cases ht : red t
      · have : red (F.symm t) = true := by
          have := hred (F.symm t)
          rw [F.apply_symm_apply, ht] at this
          simpa using this
        exact ⟨(⟨F.symm t, this⟩, true), F.apply_symm_apply t⟩
      · exact ⟨(⟨t, ht⟩, false), rfl⟩
  have cardTp : Nat.card Tp = Nat.card I := by
    have := Nat.card_congr (Equiv.ofBijective _ embbij)
    rw [Nat.card_prod, show Nat.card Bool = 2 by simp, cardT] at this
    omega
  -- a balanced family over `Tp × Bool`
  have balanced : ∀ (col : Tp × Bool → Bool), (∀ t, col (t, true) = !col (t, false)) →
      ∀ α, Nat.card {j // col j = α} = Nat.card I := by
    intro col h α
    rw [← cardTp]
    have key : ∀ (t : Tp) (s : Bool), col (t, s) = α ↔ s = (col (t, false) != α) := by
      intro t s
      cases s
      · cases col (t, false) <;> cases α <;> simp
      · rw [h]
        cases col (t, false) <;> cases α <;> simp
    exact Nat.card_congr
      { toFun := fun j => j.1.1
        invFun := fun t => ⟨(t, col (t, false) != α), (key _ _).2 rfl⟩
        left_inv := fun j => Subtype.ext (Prod.ext rfl ((key _ _).1 j.2).symm)
        right_inv := fun _ => rfl }
  have balT : ∀ α, Nat.card {t : T // red t = α} = Nat.card I := by
    intro α
    rw [← balanced (fun j => red (emb j)) (fun t => by rw [embcol, embcol]; rfl) α]
    exact (Nat.card_congr ((Equiv.ofBijective _ embbij).subtypeEquiv fun _ => Iff.rfl)).symm
  -- representatives
  have reps : ∀ w0 ∈ cell H H x, ∃ rp : Tp × Bool → H,
      (∀ j, (((rp j : G) * w0 : G) : G ⧸ H) = (emb j).1) ∧
      (∀ t, rp (t, true) = g * rp (t, false)) ∧
      ∀ {Q : Type u} (ι : Q → H), Function.Injective ι →
        (∀ h : H, (∃ q, ι q = h) ↔ w0⁻¹ * (h : G) * w0 ∈ H) →
        Function.Bijective fun t : (Tp × Bool) × Q => rp t.1 * ι t.2 := by
    intro w0 hw0
    have ex : ∀ t : Tp, ∃ c : H, (((c : G) * w0 : G) : G ⧸ H) = t.1.1 := by
      intro t
      obtain ⟨h, mh, e⟩ := t.1.2
      obtain ⟨h1, m1, k1, m2, ew⟩ := hw0
      refine ⟨⟨h * h1⁻¹, mul_mem mh (inv_mem m1)⟩, ?_⟩
      have : h * h1⁻¹ * w0 = h * x * k1 := by
        rw [ew]
        group
      rw [this, e]
      exact mk_mul (h * x) ⟨k1, m2⟩
    choose c hc using ex
    let rp : Tp × Bool → H := fun j => if j.2 then g * c j.1 else c j.1
    have hrp : ∀ j, (((rp j : G) * w0 : G) : G ⧸ H) = (emb j).1 := by
      rintro ⟨t, s⟩
      cases s
      · exact hc t
      · change ((((g : G) * (c t : G)) * w0 : G) : G ⧸ H) = (g : G) • t.1.1
        rw [mul_assoc, ← hc t]
        rfl
    refine ⟨rp, hrp, fun t => rfl, fun {Q} ι hι hrange => ?_⟩
    have stab : ∀ (j : Tp × Bool) (q : Q),
        ((((rp j * ι q : H) : G) * w0 : G) : G ⧸ H) = (emb j).1 := by
      intro j q
      rw [← hrp j]
      refine (QuotientGroup.eq.2 ?_).symm
      have : ((rp j : G) * w0)⁻¹ * (((rp j * ι q : H) : G) * w0) = w0⁻¹ * (ι q : G) * w0 := by
        rw [Subgroup.coe_mul]
        group
      rw [this]
      exact (hrange _).1 ⟨q, rfl⟩
    refine ⟨fun t t' h => ?_, fun h => ?_⟩
    · dsimp only at h
      have h1 : t.1 = t'.1 := by
        refine embbij.1 (Subtype.ext ?_)
        rw [← stab t.1 t.2, ← stab t'.1 t'.2, h]
      rw [← h1] at h
      exact Prod.ext h1 (hι (mul_left_cancel h))
    · obtain ⟨j, hj⟩ := embbij.2 (tg _ (hL h w0 hw0))
      have : (rp j)⁻¹ * h ∈ {k : H | ∃ q, ι q = k} := by
        refine (hrange _).2 ?_
        have e : (((rp j : G) * w0 : G) : G ⧸ H) = (((h : G) * w0 : G) : G ⧸ H) := by
          rw [hrp, hj]
        have := QuotientGroup.eq.1 e
        simpa [mul_assoc] using this
      obtain ⟨q, hq⟩ := this
      exact ⟨(j, q), by
        change rp j * ι q = h
        rw [hq, mul_inv_cancel_left]⟩
  have hyi : y⁻¹ ∈ cell H H x := hinv y hy
  obtain ⟨bj, hbj, hbg, hbb⟩ := reps y hy
  obtain ⟨ck, hck, hcg, hcb⟩ := reps y⁻¹ hyi
  have θinj : Function.Injective θ := fun p q h => by
    have := congrArg (fun t : H => y * (t : G) * y⁻¹) h
    simp only [hθ] at this
    exact Subtype.ext (Subtype.ext (by simpa [mul_assoc] using this))
  have hb : Function.Bijective fun t : (Tp × Bool) × P => bj t.1 * (t.2 : H) :=
    hbb (fun p : P => (p : H)) Subtype.val_injective fun h =>
      ⟨fun ⟨q, hq⟩ => hq ▸ (hP _).1 q.2, fun hh => ⟨⟨h, (hP _).2 hh⟩, rfl⟩⟩
  have hc : Function.Bijective fun t : (Tp × Bool) × P => ck t.1 * θ t.2 := by
    refine hcb θ θinj fun h => ?_
    rw [inv_inv]
    constructor
    · rintro ⟨q, rfl⟩
      have : y * (θ q : G) * y⁻¹ = ((q : H) : G) := by
        rw [hθ]
        group
      rw [this]
      exact (q : H).2
    · intro hh
      have : (⟨_, hh⟩ : H) ∈ P := by
        refine (hP _).2 ?_
        have : y⁻¹ * (y * (h : G) * y⁻¹) * y = h := by group
        change y⁻¹ * (y * (h : G) * y⁻¹) * y ∈ H
        rw [this]
        exact h.2
      refine ⟨⟨_, this⟩, Subtype.ext ?_⟩
      rw [hθ]
      change y⁻¹ * (y * (h : G) * y⁻¹) * y = h
      group
  obtain ⟨ψ, hψ, -, -, hbase⟩ := exists_base_formula H y P hP θ hθ hD bj ck hb hc
  let J := Tp × Bool
  let E := J × J × P
  let β : E → H := fun e => bj e.1 * (e.2.2 : H)
  let γ : E → H := fun e => ck e.2.1 * θ (ψ e.2.2)
  let χ : G → Bool := fun w => (κ w != κ w⁻¹)
  have χinv : ∀ w, χ w⁻¹ = χ w := fun w => by
    simp only [χ, inv_inv]
    cases κ w <;> cases κ w⁻¹ <;> rfl
  have cycell : cell H H y = cell H H x := by
    obtain ⟨h1, m1, k1, m2, ew⟩ := hy
    ext w
    constructor
    · rintro ⟨h, mh, k, mk, rfl⟩
      exact ⟨h * h1, mul_mem mh m1, k1 * k, mul_mem m2 mk, by rw [ew]; group⟩
    · rintro ⟨h, mh, k, mk, rfl⟩
      refine ⟨h * h1⁻¹, mul_mem mh (inv_mem m1), k1⁻¹ * k, mul_mem (inv_mem m2) mk, ?_⟩
      rw [ew]
      group
  -- the colour of a base element
  have χval : ∀ e : E, χ ((β e : G) * y * (γ e : G)⁻¹) =
      (κ ((bj e.1 : G) * y) != κ ((ck e.2.1 : G) * y⁻¹)) := by
    intro e
    have h1 : κ ((β e : G) * y * (γ e : G)⁻¹) = κ ((bj e.1 : G) * y) := by
      have q : y⁻¹ * ((e.2.2 : H) : G) * y ∈ H := (hP _).1 e.2.2.2
      have : (β e : G) * y * (γ e : G)⁻¹ =
          (bj e.1 : G) * y * ((⟨_, q⟩ * (γ e)⁻¹ : H) : G) := by
        simp only [β, Subgroup.coe_mul, InvMemClass.coe_inv]
        group
      rw [this, κr]
    have h2 : κ ((β e : G) * y * (γ e : G)⁻¹)⁻¹ = κ ((ck e.2.1 : G) * y⁻¹) := by
      have : ((β e : G) * y * (γ e : G)⁻¹)⁻¹ =
          (ck e.2.1 : G) * y⁻¹ * (((ψ e.2.2 : H) * (β e)⁻¹ : H) : G) := by
        simp only [γ, Subgroup.coe_mul, InvMemClass.coe_inv, hθ]
        group
      rw [this, κr]
    simp only [χ, h1, h2]
  have flipb : ∀ (w : G), w ∈ cell H H x → ∀ (q : H) (t : Tp),
      κ ((bj (t, true) : G) * q * w) = !κ ((bj (t, false) : G) * q * w) := by
    intro w hw q t
    rw [hbg, Subgroup.coe_mul, mul_assoc (g : G) _ (q : G), mul_assoc (g : G),
      κg _ (by rw [← Subgroup.coe_mul]; exact hL _ w hw)]
  have flipc : ∀ (w : G), w ∈ cell H H x → ∀ (q : H) (t : Tp),
      κ ((ck (t, true) : G) * q * w) = !κ ((ck (t, false) : G) * q * w) := by
    intro w hw q t
    rw [hcg, Subgroup.coe_mul, mul_assoc (g : G) _ (q : G), mul_assoc (g : G),
      κg _ (by rw [← Subgroup.coe_mul]; exact hL _ w hw)]
  have xor : ∀ p q δ : Bool, (p != q) = δ ↔ q = (p != δ) := by decide
  have xor' : ∀ p q δ : Bool, (p != q) = δ ↔ p = (q != δ) := by decide
  have balb : ∀ (w : G), w ∈ cell H H x → ∀ (q : H) (α : Bool),
      Nat.card {j : J // κ ((bj j : G) * q * w) = α} = Nat.card I := fun w hw q α =>
    balanced _ (flipb w hw q) α
  have balc : ∀ (w : G), w ∈ cell H H x → ∀ (q : H) (α : Bool),
      Nat.card {j : J // κ ((ck j : G) * q * w) = α} = Nat.card I := fun w hw q α =>
    balanced _ (flipc w hw q) α
  have bijbase : Set.BijOn (fun e => (β e : G) * y * (γ e : G)⁻¹) Set.univ (cell H H x) :=
    cycell ▸ hbase
  refine ⟨E, inferInstance, β, γ, χ, bijbase, χinv, fun δ => ⟨fun b => ?_, fun c => ?_⟩,
    fun α1 α2 => ?_⟩
  · obtain ⟨⟨j, p⟩, h⟩ := hb.2 b
    have one : ∀ e : E, β e = b ↔ e.1 = j ∧ e.2.2 = p := fun e => by
      constructor
      · intro he
        exact Prod.mk.inj (hb.1 (a₁ := (e.1, e.2.2)) (a₂ := (j, p)) (he.trans h.symm))
      · rintro ⟨h1, h2⟩
        simp only [β, h1, h2]
        exact h
    have bal := balc y⁻¹ hyi 1 (κ ((bj j : G) * y) != δ)
    simp only [OneMemClass.coe_one, mul_one] at bal
    rw [← bal]
    exact Nat.card_congr
      { toFun := fun e => ⟨e.1.2.1, by
          have h1 := e.2.1
          change χ _ = δ at h1
          rw [χval, ((one _).1 e.2.2).1] at h1
          exact (xor _ _ _).1 h1⟩
        invFun := fun k => ⟨(j, k.1, p), by
          change χ _ = δ
          rw [χval]
          exact (xor _ _ _).2 k.2, (one _).2 ⟨rfl, rfl⟩⟩
        left_inv := fun e => by
          obtain ⟨h1, h2⟩ := (one e.1).1 e.2.2
          exact Subtype.ext (Prod.ext h1.symm (Prod.ext rfl h2.symm))
        right_inv := fun _ => rfl }
  · obtain ⟨⟨k, q⟩, h⟩ := hc.2 c
    obtain ⟨p, hp⟩ := hψ.2 q
    have one : ∀ e : E, γ e = c ↔ e.2.1 = k ∧ e.2.2 = p := fun e => by
      constructor
      · intro he
        obtain ⟨h1, h2⟩ := Prod.mk.inj
          (hc.1 (a₁ := (e.2.1, ψ e.2.2)) (a₂ := (k, q)) (he.trans h.symm))
        exact ⟨h1, hψ.1 (h2.trans hp.symm)⟩
      · rintro ⟨h1, h2⟩
        simp only [γ, h1, h2, hp]
        exact h
    have bal := balb y hy 1 (κ ((ck k : G) * y⁻¹) != δ)
    simp only [OneMemClass.coe_one, mul_one] at bal
    rw [← bal]
    exact Nat.card_congr
      { toFun := fun e => ⟨e.1.1, by
          have h1 := e.2.1
          change χ _ = δ at h1
          rw [χval, ((one _).1 e.2.2).1] at h1
          exact (xor' _ _ _).1 h1⟩
        invFun := fun j => ⟨(j.1, k, p), by
          change χ _ = δ
          rw [χval]
          exact (xor' _ _ _).2 j.2, (one _).2 ⟨rfl, rfl⟩⟩
        left_inv := fun e => by
          obtain ⟨h1, h2⟩ := (one e.1).1 e.2.2
          exact Subtype.ext (Prod.ext rfl (Prod.ext h1.symm h2.symm))
        right_inv := fun _ => rfl }
  · -- representatives of all targets, simultaneous for `x` and for `z`
    have mem1 : ∀ (h : H), (h : G) * x ∈ cell H H x := fun h => hL h x hxX
    have mem2 : ∀ (h : H), (h : G) * z ∈ cell H H x := fun h => hL h z hz
    have : Nonempty H := ⟨1⟩
    have fib : ∀ (w : G) (hw : w ∈ cell H H x) (t : T),
        Nat.card {h : H // tg _ (hL h w hw) = t} = Nat.card H / Nat.card T := by
      intro w hw
      have sur : ∀ t : T, ∃ h : H, tg _ (hL h w hw) = t := by
        intro t
        obtain ⟨h, mh, e⟩ := t.2
        obtain ⟨h1, m1, k1, m2, ew⟩ := hw
        refine ⟨⟨h * h1⁻¹, mul_mem mh (inv_mem m1)⟩, Subtype.ext ?_⟩
        change ((h * h1⁻¹ * w : G) : G ⧸ H) = t.1
        have : h * h1⁻¹ * w = h * x * k1 := by
          rw [ew]
          group
        rw [this, e]
        exact mk_mul (h * x) ⟨k1, m2⟩
      have same : ∀ t t' : T, Nat.card {h : H // tg _ (hL h w hw) = t} =
          Nat.card {h : H // tg _ (hL h w hw) = t'} := by
        intro t t'
        obtain ⟨h, rfl⟩ := sur t
        obtain ⟨h', rfl⟩ := sur t'
        have move : ∀ (k k' : H) (l : H), tg _ (hL l w hw) = tg _ (hL k w hw) →
            tg _ (hL (k' * k⁻¹ * l) w hw) = tg _ (hL k' w hw) := by
          intro k k' l e
          have e1 : (((l : G) * w : G) : G ⧸ H) = (((k : G) * w : G) : G ⧸ H) :=
            congrArg Subtype.val e
          have e2 := congrArg (fun s : G ⧸ H => ((k' : G) * (k : G)⁻¹) • s) e1
          refine Subtype.ext ?_
          change ((((k' * k⁻¹ * l : H) : G) * w : G) : G ⧸ H) = (((k' : G) * w : G) : G ⧸ H)
          change ((((k' : G) * (k : G)⁻¹) * ((l : G) * w) : G) : G ⧸ H) =
            ((((k' : G) * (k : G)⁻¹) * ((k : G) * w) : G) : G ⧸ H) at e2
          have a1 : ((k' * k⁻¹ * l : H) : G) * w = ((k' : G) * (k : G)⁻¹) * ((l : G) * w) := by
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc]
          have a2 : ((k' : G) * (k : G)⁻¹) * ((k : G) * w) = (k' : G) * w := by group
          rw [a1, e2, a2]
        exact Nat.card_congr
          { toFun := fun l => ⟨h' * h⁻¹ * l.1, move h h' l.1 l.2⟩
            invFun := fun l => ⟨h * h'⁻¹ * l.1, move h' h l.1 l.2⟩
            left_inv := fun l => Subtype.ext (by
              change h * h'⁻¹ * (h' * h⁻¹ * l.1) = l.1
              group)
            right_inv := fun l => Subtype.ext (by
              change h' * h⁻¹ * (h * h'⁻¹ * l.1) = l.1
              group) }
      intro t
      have := Fintype.ofFinite T
      have total : Nat.card H = Nat.card T * Nat.card {h : H // tg _ (hL h w hw) = t} := by
        rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun h : H => tg _ (hL h w hw))),
          Nat.card_sigma, Finset.sum_congr rfl (fun t' _ => same t' t), Finset.sum_const,
          Finset.card_univ, Nat.card_eq_fintype_card (α := T), smul_eq_mul]
      have : Nonempty T := ⟨t⟩
      rw [total, Nat.mul_div_cancel_left _ Nat.card_pos]
    have q0 : 0 < Nat.card H / Nat.card T := by
      rw [← fib x hxX (tg _ (mem1 1))]
      have : Nonempty {h : H // tg _ (hL h x hxX) = tg _ (mem1 1)} := ⟨⟨1, rfl⟩⟩
      exact Nat.card_pos
    obtain ⟨A, hA, hAz⟩ := Biset.exists_common_section (fun h : H => tg _ (mem1 h))
      (fun h : H => tg _ (mem2 h)) _ q0 (fib x hxX) (fib z hz)
    let u0 : T → Bool := fun t => (α1 != red t)
    let zt : T → T := fun t => tg _ (mem2 (A t))
    let v0 : T → Bool := fun t => (α2 != red (zt t))
    have flipcard : ∀ (f : T → Bool) (α : Bool) (e : T → T), Function.Bijective e →
        (∀ t, f t = (α != red (e t))) → ∀ δ, Nat.card {t // f t = δ} = Nat.card I := by
      intro f α e he hf δ
      have : ∀ t, f t = δ ↔ red (e t) = (α != δ) := fun t => by
        rw [hf]
        exact xor _ _ _
      rw [← balT (α != δ)]
      exact Nat.card_congr ((Equiv.ofBijective e he).subtypeEquiv this)
    have hu0 := flipcard u0 α1 id Function.bijective_id (fun _ => rfl)
    have hv0 := flipcard v0 α2 zt hAz (fun _ => rfl)
    -- the two spoke colours of a base representative
    let Bc : P → J → Bool := fun p j => κ (((bj j * p : H) : G) * x⁻¹)
    let Cc : P → J → Bool := fun p k => κ (((ck k * θ (ψ p) : H) : G) * z⁻¹)
    have hBc : ∀ p δ, Nat.card {j // Bc p j = δ} = Nat.card I := fun p δ => by
      simp only [Bc, Subgroup.coe_mul]
      exact balb x⁻¹ (hinv x hxX) p δ
    have hCc : ∀ p δ, Nat.card {k // Cc p k = δ} = Nat.card I := fun p δ => by
      simp only [Cc, Subgroup.coe_mul]
      exact balc z⁻¹ (hinv z hz) _ δ
    have match_ : ∀ p : P, ∃ M : T → Set (J × J),
        (∀ t, Set.BijOn Prod.fst (M t) {j | Bc p j = u0 t}) ∧
        (∀ t, Set.BijOn Prod.snd (M t) {k | Cc p k = v0 t}) ∧
        (∀ t t' m, m ∈ M t → m ∈ M t' → t = t') ∧
        (∀ j, Nat.card {m : J × J // m.1 = j ∧ ∀ t, m ∉ M t} = Nat.card I) ∧
        (∀ k, Nat.card {m : J × J // m.2 = k ∧ ∀ t, m ∉ M t} = Nat.card I) := by
      intro p
      refine prescribed_halves (B := J) (C := J) (E := J × J) (I := T) (Nat.card I) Prod.fst Prod.snd (Bc p) (Cc p) (fun j δ => ?_)
        (fun k δ => ?_) u0 v0 hu0 hv0
      · rw [← hCc p δ]
        exact Nat.card_congr
          { toFun := fun m => ⟨m.1.2, m.2.2⟩
            invFun := fun k => ⟨(j, k.1), rfl, k.2⟩
            left_inv := fun m => Subtype.ext (Prod.ext m.2.1.symm rfl)
            right_inv := fun _ => rfl }
      · rw [← hBc p δ]
        exact Nat.card_congr
          { toFun := fun m => ⟨m.1.1, m.2.2⟩
            invFun := fun j => ⟨(j.1, k), rfl, j.2⟩
            left_inv := fun m => Subtype.ext (Prod.ext rfl m.2.1.symm)
            right_inv := fun _ => rfl }
    choose M mb mc md mr ms using match_
    let N : Type u := {n : T × E // (n.2.1, n.2.2.1) ∈ M n.2.2.2 n.1}
    let lab : N → Fin 3 → G := fun n =>
      ![(A n.1.1 : G), (β n.1.2 : G) * x⁻¹, (γ n.1.2 : G) * z⁻¹]
    have q01 : ∀ n : N, lab n 0 * (lab n 1)⁻¹ = (A n.1.1 : G) * x * (β n.1.2 : G)⁻¹ := fun n => by
      change (A n.1.1 : G) * ((β n.1.2 : G) * x⁻¹)⁻¹ = _
      group
    have q02 : ∀ n : N, lab n 0 * (lab n 2)⁻¹ = (A n.1.1 : G) * z * (γ n.1.2 : G)⁻¹ := fun n => by
      change (A n.1.1 : G) * ((γ n.1.2 : G) * z⁻¹)⁻¹ = _
      group
    have χspoke : ∀ (w : G), w ∈ cell H H x → ∀ (h k : H) (t : T),
        (((h : G) * w : G) : G ⧸ H) = t.1 → χ ((h : G) * w * (k : G)⁻¹) =
          (red t != κ ((k : G) * w⁻¹)) := by
      intro w hw h k t ht
      have h1 : κ ((h : G) * w * (k : G)⁻¹) = red t := by
        rw [← InvMemClass.coe_inv, κr, κt _ (hL h w hw)]
        exact congrArg red (Subtype.ext ht)
      have h2 : κ ((h : G) * w * (k : G)⁻¹)⁻¹ = κ ((k : G) * w⁻¹) := by
        have : ((h : G) * w * (k : G)⁻¹)⁻¹ = (k : G) * w⁻¹ * ((h⁻¹ : H) : G) := by
          rw [InvMemClass.coe_inv]
          group
        rw [this, κr]
      simp only [χ, h1, h2]
    have xorv : ∀ s α : Bool, (s != (α != s)) = α := by decide
    have inN : ∀ n : N, Bc n.1.2.2.2 n.1.2.1 = u0 n.1.1 ∧ Cc n.1.2.2.2 n.1.2.2.1 = v0 n.1.1 :=
      fun n => ⟨(mb _ _).mapsTo n.2, (mc _ _).mapsTo n.2⟩
    have tx : ∀ t : T, (((A t : G) * x : G) : G ⧸ H) = t.1 := fun t => congrArg Subtype.val (hA t)
    have tz : ∀ t : T, (((A t : G) * z : G) : G ⧸ H) = (zt t).1 := fun t => rfl
    refine ⟨N, inferInstance, lab, fun n => n.1.2, ?_, ?_, ?_, ?_, fun n => ?_⟩
    · rintro ⟨⟨t, j, k, p⟩, h⟩ ⟨⟨t', j', k', p'⟩, h'⟩ e
      have e' : (j, k, p) = (j', k', p') := e
      obtain ⟨rfl, e2⟩ := Prod.mk.inj e'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
      obtain rfl := md p _ _ _ h h'
      rfl
    · have range : ∀ e : E, e ∈ (Set.range fun n : N => n.1.2)ᶜ ↔
          ∀ t, (e.1, e.2.1) ∉ M e.2.2 t := by
        intro e
        constructor
        · intro h t ht
          exact h ⟨⟨(t, e), ht⟩, rfl⟩
        · rintro h ⟨n, rfl⟩
          exact h n.1.1 n.2
      refine ⟨fun b => ?_, fun c => ?_⟩
      · obtain ⟨⟨j, p⟩, h⟩ := hb.2 b
        have one : ∀ e : E, β e = b ↔ e.1 = j ∧ e.2.2 = p := fun e => by
          constructor
          · intro he
            exact Prod.mk.inj (hb.1 (a₁ := (e.1, e.2.2)) (a₂ := (j, p)) (he.trans h.symm))
          · rintro ⟨h1, h2⟩
            simp only [β, h1, h2]
            exact h
        rw [← mr p j]
        exact Nat.card_congr
          { toFun := fun e => ⟨(e.1.1, e.1.2.1), ((one _).1 e.2.2).1,
              ((one _).1 e.2.2).2 ▸ (range _).1 e.2.1⟩
            invFun := fun m => ⟨(m.1.1, m.1.2, p), (range _).2 m.2.2, (one _).2 ⟨m.2.1, rfl⟩⟩
            left_inv := fun e => Subtype.ext
              (Prod.ext rfl (Prod.ext rfl ((one _).1 e.2.2).2.symm))
            right_inv := fun _ => rfl }
      · obtain ⟨⟨k, q⟩, h⟩ := hc.2 c
        obtain ⟨p, hp⟩ := hψ.2 q
        have one : ∀ e : E, γ e = c ↔ e.2.1 = k ∧ e.2.2 = p := fun e => by
          constructor
          · intro he
            obtain ⟨h1, h2⟩ := Prod.mk.inj
              (hc.1 (a₁ := (e.2.1, ψ e.2.2)) (a₂ := (k, q)) (he.trans h.symm))
            exact ⟨h1, hψ.1 (h2.trans hp.symm)⟩
          · rintro ⟨h1, h2⟩
            simp only [γ, h1, h2, hp]
            exact h
        rw [← ms p k]
        exact Nat.card_congr
          { toFun := fun e => ⟨(e.1.1, e.1.2.1), ((one _).1 e.2.2).1,
              ((one _).1 e.2.2).2 ▸ (range _).1 e.2.1⟩
            invFun := fun m => ⟨(m.1.1, m.1.2, p), (range _).2 m.2.2, (one _).2 ⟨m.2.1, rfl⟩⟩
            left_inv := fun e => Subtype.ext
              (Prod.ext rfl (Prod.ext rfl ((one _).1 e.2.2).2.symm))
            right_inv := fun _ => rfl }
    · simp only [q01]
      refine ⟨fun n _ => ⟨?_, ?_⟩, ?_, ?_⟩
      · simpa using hR (β n.1.2)⁻¹ _ (mem1 (A n.1.1))
      · rw [χspoke x hxX _ _ n.1.1 (tx _)]
        change (red n.1.1 != Bc n.1.2.2.2 n.1.2.1) = α1
        rw [(inN n).1]
        exact xorv _ _
      · rintro ⟨⟨t, j, k, p⟩, h⟩ _ ⟨⟨t', j', k', p'⟩, h'⟩ _ e
        dsimp only at e
        have et : t = t' := by
          refine Subtype.ext ?_
          rw [← tx t, ← tx t']
          have := congrArg (fun w : G => (w : G ⧸ H)) e
          rwa [← InvMemClass.coe_inv, ← InvMemClass.coe_inv, mk_mul, mk_mul] at this
        subst et
        have eb : β (j, k, p) = β (j', k', p') := Subtype.ext (inv_injective (mul_left_cancel e))
        obtain ⟨rfl, ep⟩ := Prod.mk.inj (hb.1 (a₁ := (j, p)) (a₂ := (j', p')) eb)
        subst ep
        have := (mb p t).injOn h h' rfl
        obtain rfl := (Prod.mk.inj this).2
        rfl
      · rintro w ⟨hw, hχ⟩
        let t := tg w hw
        have hbH : w⁻¹ * ((A t : G) * x) ∈ H := by
          refine QuotientGroup.eq.1 ?_
          rw [tx t]
        obtain ⟨⟨j, p⟩, e⟩ := hb.2 ⟨_, hbH⟩
        have eb : (bj j * (p : H) : H) = ⟨_, hbH⟩ := e
        have ew : (A t : G) * x * ((bj j * (p : H) : H) : G)⁻¹ = w := by
          rw [eb]
          change (A t : G) * x * (w⁻¹ * ((A t : G) * x))⁻¹ = w
          group
        have hj : Bc p j = u0 t := by
          rw [← ew, χspoke x hxX _ _ t (tx _)] at hχ
          have bnec : ∀ a b : Bool, (a != b) = (b != a) := by decide
          exact ((xor _ _ _).1 hχ).trans (bnec _ _)
        obtain ⟨m, hm', em⟩ := (mb p t).surjOn hj
        obtain ⟨j', k⟩ := m
        dsimp only at em
        subst em
        exact ⟨⟨(t, j', k, p), hm'⟩, trivial, ew⟩
    · simp only [q02]
      refine ⟨fun n _ => ⟨?_, ?_⟩, ?_, ?_⟩
      · simpa using hR (γ n.1.2)⁻¹ _ (mem2 (A n.1.1))
      · rw [χspoke z hz _ _ (zt n.1.1) (tz _)]
        change (red (zt n.1.1) != Cc n.1.2.2.2 n.1.2.2.1) = α2
        rw [(inN n).2]
        exact xorv _ _
      · rintro ⟨⟨t, j, k, p⟩, h⟩ _ ⟨⟨t', j', k', p'⟩, h'⟩ _ e
        dsimp only at e
        have et : t = t' := by
          refine hAz.1 (Subtype.ext ?_)
          change (((A t : G) * z : G) : G ⧸ H) = (((A t' : G) * z : G) : G ⧸ H)
          have := congrArg (fun w : G => (w : G ⧸ H)) e
          rwa [← InvMemClass.coe_inv, ← InvMemClass.coe_inv, mk_mul, mk_mul] at this
        subst et
        have eg : γ (j, k, p) = γ (j', k', p') := Subtype.ext (inv_injective (mul_left_cancel e))
        obtain ⟨rfl, ep⟩ := Prod.mk.inj (hc.1 (a₁ := (k, ψ p)) (a₂ := (k', ψ p')) eg)
        obtain rfl := hψ.1 ep
        have := (mc p t).injOn h h' rfl
        obtain rfl := (Prod.mk.inj this).1
        rfl
      · rintro w ⟨hw, hχ⟩
        obtain ⟨t, ht⟩ := hAz.2 (tg w hw)
        have hcH : w⁻¹ * ((A t : G) * z) ∈ H := by
          refine QuotientGroup.eq.1 ?_
          exact (congrArg Subtype.val ht).symm
        obtain ⟨⟨k, q⟩, e⟩ := hc.2 ⟨_, hcH⟩
        obtain ⟨p, hp⟩ := hψ.2 q
        have ec : (ck k * θ (ψ p) : H) = ⟨_, hcH⟩ := by
          rw [hp]
          exact e
        have ew : (A t : G) * z * ((ck k * θ (ψ p) : H) : G)⁻¹ = w := by
          rw [ec]
          change (A t : G) * z * (w⁻¹ * ((A t : G) * z))⁻¹ = w
          group
        have hk : Cc p k = v0 t := by
          rw [← ew, χspoke z hz _ _ (zt t) (tz _)] at hχ
          have bnec : ∀ a b : Bool, (a != b) = (b != a) := by decide
          exact ((xor _ _ _).1 hχ).trans (bnec _ _)
        obtain ⟨m, hm', em⟩ := (mc p t).surjOn hk
        obtain ⟨j, k'⟩ := m
        dsimp only at em
        subst em
        exact ⟨⟨(t, j, k', p), hm'⟩, trivial, ew⟩
    · change ((β n.1.2 : G) * x⁻¹) * ((γ n.1.2 : G) * z⁻¹)⁻¹ = _
      rw [← hxyz]
      group

/-- The sides of an inner triangle, oriented along the pairs. -/
def innerTl : Fin 3 → Fin 3 := ![0, 2, 1]

/-- The heads. -/
def innerHd : Fin 3 → Fin 3 := ![1, 0, 2]

theorem inner_sides : ∀ i j : Fin 3, i ≠ j → ∃ s, (innerTl s = i ∧ innerHd s = j) ∨
    (innerTl s = j ∧ innerHd s = i) := by decide

omit [Group G] in
/-- Two injective lists with complementary ranges in `X` make up `X`. -/
theorem complement_bij {α β : Type*} (X : Set G) (p : G → Prop) (f : α → G) (f' : β → G)
    (h : Set.BijOn f Set.univ {w | w ∈ X ∧ p w}) (h' : Set.BijOn f' Set.univ {w | w ∈ X ∧ ¬ p w}) :
    Set.BijOn (Sum.elim f f') Set.univ X := by
  refine ⟨fun s _ => ?_, fun s _ s' _ e => ?_, fun w hw => ?_⟩
  · rcases s with s | s
    · exact (h.mapsTo (Set.mem_univ s)).1
    · exact (h'.mapsTo (Set.mem_univ s)).1
  · rcases s with s | s <;> rcases s' with s' | s'
    · exact congrArg Sum.inl (h.injOn trivial trivial e)
    · exact absurd ((show f s = f' s' from e) ▸ (h.mapsTo (Set.mem_univ s)).2)
        (h'.mapsTo (Set.mem_univ s')).2
    · exact absurd ((show f' s = f s' from e) ▸ (h.mapsTo (Set.mem_univ s')).2)
        (h'.mapsTo (Set.mem_univ s)).2
    · exact congrArg Sum.inr (h'.injOn trivial trivial e)
  · by_cases hp : p w
    · obtain ⟨s, -, e⟩ := h.surjOn ⟨hw, hp⟩
      exact ⟨.inl s, trivial, e⟩
    · obtain ⟨s, -, e⟩ := h'.surjOn ⟨hw, hp⟩
      exact ⟨.inr s, trivial, e⟩

omit [Group G] in
/-- The base elements of a set of representatives. -/
theorem base_restrict {E : Type*} (X : Set G) (f : E → G) (h : Set.BijOn f Set.univ X) (Z : Set E)
    (p : G → Prop) (hp : ∀ e, e ∈ Z ↔ p (f e)) :
    Set.BijOn (fun d : Z => f d) Set.univ {w | w ∈ X ∧ p w} := by
  refine ⟨fun d _ => ⟨h.mapsTo (Set.mem_univ _), (hp _).1 d.2⟩,
    fun d _ d' _ e => Subtype.ext (h.injOn trivial trivial e), fun w hw => ?_⟩
  obtain ⟨e, -, he⟩ := h.surjOn hw.1
  exact ⟨⟨e, (hp e).2 (he ▸ hw.2)⟩, trivial, he⟩

/-- **`all:halves`, the fillings at four and six points.** Let `X = H x H` be inverse closed, `x y = z`
with `y, z ∈ X`, let `a i x H`, `a i z H` (`i ∈ I`) be an oriented matching of the targets, let `g ∈ H`
have only even cycles on the targets, and let `P = H ∩ y H y⁻¹` have a complete mapping. Then `X` has a
filling on four and on six points. -/
theorem fills_four_six {I : Type u} [Finite I] (H : Subgroup G) [Finite H] (x y z : G)
    (hxyz : x * y = z) (hy : y ∈ cell H H x) (hz : z ∈ cell H H x)
    (hinv : ∀ w ∈ cell H H x, w⁻¹ ∈ cell H H x) (a : I → H)
    (hm : Set.BijOn (Sum.elim (fun i => (((a i : G) * x : G) : G ⧸ H))
      (fun i => (((a i : G) * z : G) : G ⧸ H))) Set.univ
      {t | ∃ h ∈ H, t = ((h * x : G) : G ⧸ H)})
    (g : H) (heven : ∀ w ∈ cell H H x, ∀ m : ℕ, ((((g : G) ^ m * w : G)) : G ⧸ H) = (w : G ⧸ H) →
      Even m)
    (P : Subgroup H) (hP : ∀ p : H, p ∈ P ↔ y⁻¹ * (p : G) * y ∈ H) (θ : P → H)
    (hθ : ∀ p : P, ((θ p : H) : G) = y⁻¹ * ((p : H) : G) * y) (hD : HasCompleteMapping P) :
    Fills (Fin 4) (cell H H x) ∧ Fills (Fin 6) (cell H H x) := by
  classical
  obtain ⟨E, _, β, γ, χ, hbase, χinv, hhalf, inner⟩ :=
    inner_data H x y z hxyz hy hz hinv a hm g heven P hP θ hθ hD
  let X := cell H H x
  let val : E → G := fun e => (β e : G) * y * (γ e : G)⁻¹
  -- the two spokes of an outer face together run once through `X`
  have hX : Set.BijOn (Sum.elim (fun t : I × H => (a t.1 : G) * x * (t.2 : G)⁻¹)
      (fun t : I × H => (a t.1 : G) * z * (t.2 : G)⁻¹)) Set.univ X := by
    have hxX : x ∈ X := ⟨1, one_mem _, 1, one_mem _, by group⟩
    have mk : ∀ (w : G) (k : H), ((w * (k : G)⁻¹ : G) : G ⧸ H) = (w : G ⧸ H) := fun w k =>
      QuotientGroup.eq.2 (by simp)
    have mem : ∀ (w : G), w ∈ X → ∀ (h k : H), (h : G) * w * (k : G)⁻¹ ∈ X := by
      rintro w ⟨h1, m1, k1, m2, rfl⟩ h k
      exact ⟨h * h1, mul_mem h.2 m1, k1 * (k : G)⁻¹, mul_mem m2 (inv_mem k.2), by group⟩
    have coset : ∀ s : (I × H) ⊕ (I × H), ((Sum.elim (fun t : I × H => (a t.1 : G) * x * (t.2 : G)⁻¹)
        (fun t : I × H => (a t.1 : G) * z * (t.2 : G)⁻¹) s : G) : G ⧸ H) =
        Sum.elim (fun i => (((a i : G) * x : G) : G ⧸ H)) (fun i => (((a i : G) * z : G) : G ⧸ H))
          (Sum.map Prod.fst Prod.fst s) := by
      rintro (t | t) <;> exact mk _ _
    refine ⟨fun s _ => ?_, fun s _ s' _ e => ?_, fun w hw => ?_⟩
    · rcases s with s | s
      · exact mem x hxX _ _
      · exact mem z hz _ _
    · have h1 : Sum.map Prod.fst Prod.fst s = Sum.map (Prod.fst : I × H → I) Prod.fst s' := by
        refine hm.injOn trivial trivial ?_
        rw [← coset, ← coset, e]
      rcases s with ⟨i, k⟩ | ⟨i, k⟩ <;> rcases s' with ⟨i', k'⟩ | ⟨i', k'⟩ <;>
        simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h1
      · subst h1
        have : k = k' := Subtype.ext (inv_injective (mul_left_cancel e))
        rw [this]
      · subst h1
        have : k = k' := Subtype.ext (inv_injective (mul_left_cancel e))
        rw [this]
    · have : ((w : G) : G ⧸ H) ∈ {t | ∃ h ∈ H, t = ((h * x : G) : G ⧸ H)} := by
        obtain ⟨h1, m1, k1, m2, rfl⟩ := hw
        exact ⟨h1, m1, QuotientGroup.eq.2 (by
          have : (h1 * x * k1)⁻¹ * (h1 * x) = k1⁻¹ := by group
          rw [this]
          exact inv_mem m2)⟩
      obtain ⟨s, -, hs⟩ := hm.surjOn this
      rcases s with i | i
      · have hk : w⁻¹ * ((a i : G) * x) ∈ H := QuotientGroup.eq.1 hs.symm
        refine ⟨.inl (i, ⟨_, hk⟩), trivial, ?_⟩
        change (a i : G) * x * (w⁻¹ * ((a i : G) * x))⁻¹ = w
        group
      · have hk : w⁻¹ * ((a i : G) * z) ∈ H := QuotientGroup.eq.1 hs.symm
        refine ⟨.inr (i, ⟨_, hk⟩), trivial, ?_⟩
        change (a i : G) * z * (w⁻¹ * ((a i : G) * z))⁻¹ = w
        group
  obtain ⟨N, _, lab, u, uinj, hrest, h01, h02, h12⟩ := inner true true
  obtain ⟨N', _, lab', u', uinj', hrest', h01', h02', h12'⟩ := inner true false
  -- outer rows on a half: the first spokes fill `S`, the second its complement
  let S : G → Prop := fun w => ∃ t : I × H, (a t.1 : G) * x * (t.2 : G)⁻¹ = w
  have rows : ∀ Z : Set E, Half β γ (Nat.card I) Z → ∃ olab : Z → Fin 3 → G,
      (∀ d : Z, olab d 1 * (olab d 2)⁻¹ = val d) ∧
      Set.BijOn (fun d => olab d 0 * (olab d 1)⁻¹) Set.univ {w | w ∈ X ∧ S w} ∧
      Set.BijOn (fun d => olab d 0 * (olab d 2)⁻¹) Set.univ {w | w ∈ X ∧ ¬ S w} := by
    intro Z hZ
    obtain ⟨i, -, hi⟩ := outer H x y z hxyz a X hX β γ Z hZ
    have disj : ∀ (t t' : I × H), (a t.1 : G) * x * (t.2 : G)⁻¹ ≠ (a t'.1 : G) * z * (t'.2 : G)⁻¹ := by
      intro t t' h
      have := hX.injOn (Set.mem_univ (Sum.inl t)) (Set.mem_univ (Sum.inr t')) h
      exact Sum.inl_ne_inr this
    refine ⟨fun d => ![(a (i d) : G), (β d : G) * x⁻¹, (γ d : G) * z⁻¹], fun d => ?_, ?_⟩
    · change ((β d : G) * x⁻¹) * ((γ d : G) * z⁻¹)⁻¹ = _
      simp only [val, ← hxyz]
      group
    have e1 : ∀ d : Z, (a (i d) : G) * ((β d : G) * x⁻¹)⁻¹ = (a (i d) : G) * x * (β d : G)⁻¹ :=
      fun d => by group
    have e2 : ∀ d : Z, (a (i d) : G) * ((γ d : G) * z⁻¹)⁻¹ = (a (i d) : G) * z * (γ d : G)⁻¹ :=
      fun d => by group
    change Set.BijOn (fun d : Z => (a (i d) : G) * ((β d : G) * x⁻¹)⁻¹) Set.univ _ ∧
      Set.BijOn (fun d : Z => (a (i d) : G) * ((γ d : G) * z⁻¹)⁻¹) Set.univ _
    simp only [e1, e2]
    refine ⟨⟨fun d _ => ⟨hi.mapsTo (Set.mem_univ (Sum.inl d)), (i d, β d), rfl⟩,
        fun d _ d' _ h => ?_, fun w hw => ?_⟩,
      ⟨fun d _ => ⟨hi.mapsTo (Set.mem_univ (Sum.inr d)), ?_⟩, fun d _ d' _ h => ?_,
        fun w hw => ?_⟩⟩
    · exact Sum.inl_injective (hi.injOn (Set.mem_univ (Sum.inl d)) (Set.mem_univ (Sum.inl d')) h)
    · obtain ⟨d | d, -, hd⟩ := hi.surjOn hw.1
      · exact ⟨d, trivial, hd⟩
      · obtain ⟨t, ht⟩ := hw.2
        exact (disj t (i d, γ d) (ht.trans hd.symm)).elim
    · rintro ⟨t, ht⟩
      exact disj t (i d, γ d) ht
    · exact Sum.inr_injective (hi.injOn (Set.mem_univ (Sum.inr d)) (Set.mem_univ (Sum.inr d')) h)
    · obtain ⟨d | d, -, hd⟩ := hi.surjOn hw.1
      · exact (hw.2 ⟨(i d, β d), hd⟩).elim
      · exact ⟨d, trivial, hd⟩
  -- the inverted second spoke
  have invbij : ∀ {M : Type u} (f : M → G) (c : Bool),
      Set.BijOn f Set.univ {w | w ∈ X ∧ χ w = c} →
      Set.BijOn (fun m => (f m)⁻¹) Set.univ {w | w ∈ X ∧ χ w = c} := by
    intro M f c h
    have stable : ∀ w, w ∈ X ∧ χ w = c → w⁻¹ ∈ X ∧ χ w⁻¹ = c := fun w hw =>
      ⟨hinv w hw.1, (χinv w).trans hw.2⟩
    refine ⟨fun m _ => stable _ (h.mapsTo (Set.mem_univ m)),
      fun m _ m' _ e => h.injOn trivial trivial (inv_injective e), fun w hw => ?_⟩
    obtain ⟨m, -, e⟩ := h.surjOn (stable w hw)
    exact ⟨m, trivial, by simp only [e, inv_inv]⟩
  have notb : ∀ (M : Type u) (f : M → G) (c : Bool),
      Set.BijOn f Set.univ {w | w ∈ X ∧ χ w = !c} →
      Set.BijOn f Set.univ {w | w ∈ X ∧ ¬ χ w = c} := by
    intro M f c h
    have e : {w | w ∈ X ∧ χ w = !c} = {w | w ∈ X ∧ ¬ χ w = c} := by
      ext w
      cases hw : χ w <;> cases c <;> simp [hw]
    exact e ▸ h
  have split : ∀ (M : Type u) (f : M → G) (v : M → E), Function.Injective v → (∀ m, f m = val (v m)) →
      ∀ (Z : Set E), Z = (Set.range v)ᶜ →
      Set.BijOn (Sum.elim (fun d : Z => val d) f) Set.univ X := by
    intro M f v vinj hf Z hZ
    have hr : Set.BijOn f Set.univ {w | w ∈ X ∧ ¬ (∀ e, val e = w → e ∈ Z)} := by
      refine ⟨fun m _ => ⟨?_, fun h => ?_⟩, fun m _ m' _ e => vinj (hbase.injOn trivial trivial ?_),
        fun w hw => ?_⟩
      · rw [hf]
        exact hbase.mapsTo (Set.mem_univ _)
      · have := h (v m) (hf m).symm
        rw [hZ] at this
        exact this ⟨m, rfl⟩
      · change val (v m) = val (v m')
        rw [← hf, ← hf, e]
      · obtain ⟨e, -, he⟩ := hbase.surjOn hw.1
        have : e ∈ Set.range v := by
          by_contra h
          refine hw.2 fun e' he' => ?_
          have : e' = e := hbase.injOn trivial trivial (he'.trans he.symm)
          rw [this, hZ]
          exact h
        obtain ⟨m, rfl⟩ := this
        exact ⟨m, trivial, (hf m).trans he⟩
    refine complement_bij X (fun w => ∀ e, val e = w → e ∈ Z) _ f ?_ hr
    refine base_restrict X val hbase Z _ fun e => ⟨fun h e' he' => ?_, fun h => h e rfl⟩
    have : e' = e := hbase.injOn trivial trivial he'
    rwa [this]
  have colhalf : ∀ Z : Set E, Z = {e | χ (val e) = false} →
      Set.BijOn (fun d : Z => val d) Set.univ {w | w ∈ X ∧ ¬ χ w = true} := by
    intro Z hZ
    refine base_restrict X val hbase Z _ fun e => ?_
    rw [hZ]
    exact Bool.not_eq_true _ ▸ Iff.rfl
  constructor
  · -- four points
    let Z : ZMod 3 → Set E := ![{e | χ (val e) = false}, (Set.range u)ᶜ, {e | χ (val e) = false}]
    have hZ : ∀ i, Half β γ (Nat.card I) (Z i) := by
      intro i
      fin_cases i
      · exact hhalf false
      · exact hrest
      · exact hhalf false
    choose olab o12 obx obz using fun i => rows (Z i) (hZ i)
    have side : ∀ i : ZMod 3, ∃ f : (Z i) ⊕ N → G,
        Set.BijOn f Set.univ X ∧ (∀ d, f (.inl d) = val d) ∧
        (∀ n, f (.inr n) = ![lab n 0 * (lab n 1)⁻¹, lab n 1 * (lab n 2)⁻¹,
          (lab n 0 * (lab n 2)⁻¹)⁻¹] i) := by
      intro i
      fin_cases i
      · exact ⟨Sum.elim (fun d => val d) (fun n => lab n 0 * (lab n 1)⁻¹),
          complement_bij X (fun w => ¬ χ w = true) _ _ (colhalf _ rfl) (by
            simpa only [Classical.not_not] using h01), fun _ => rfl, fun _ => rfl⟩
      · exact ⟨Sum.elim (fun d => val d) (fun n => lab n 1 * (lab n 2)⁻¹),
          split N _ u uinj h12 _ rfl, fun _ => rfl, fun _ => rfl⟩
      · exact ⟨Sum.elim (fun d => val d) (fun n => (lab n 0 * (lab n 2)⁻¹)⁻¹),
          complement_bij X (fun w => ¬ χ w = true) _ _ (colhalf _ rfl) (by
            simpa only [Classical.not_not] using invbij _ true h02), fun _ => rfl, fun _ => rfl⟩
    choose f fbij finl finr using side
    let ρ := N ⊕ (Σ i : ZMod 3, Z i)
    let lo : ZMod 3 ⊕ ZMod 3 → Option (ZMod 3) := Sum.elim (fun _ => none) (fun i => some i)
    let hi : ZMod 3 ⊕ ZMod 3 → Option (ZMod 3) := Sum.elim (fun i => some i) (fun i => some (i + 1))
    let v : ρ → Fin 3 → Option (ZMod 3) := Sum.elim (fun _ => ![some 0, some 1, some 2])
      (fun d => ![none, some d.1, some (d.1 + 1)])
    let lb : ρ → Fin 3 → G := Sum.elim lab (fun d => olab d.1 d.2)
    let tl : ρ → Fin 3 → Fin 3 := Sum.elim (fun _ => innerTl) (fun _ => Lift.sideTl)
    let hd : ρ → Fin 3 → Fin 3 := Sum.elim (fun _ => innerHd) (fun _ => Lift.sideHd)
    let e : ρ → Fin 3 → ZMod 3 ⊕ ZMod 3 := Sum.elim (fun _ => ![.inr 0, .inr 2, .inr 1])
      (fun d => ![.inl d.1, .inl (d.1 + 1), .inr d.1])
    let w : ρ → Fin 3 → G := fun r s => lb r (tl r s) * (lb r (hd r s))⁻¹
    have fill : Fills (Option (ZMod 3)) X := by
      let A : ZMod 3 ⊕ ZMod 3 → Type u := Sum.elim (fun i => Z i) (fun i => Z i)
      let A' : ZMod 3 ⊕ ZMod 3 → Type u := Sum.elim (fun i => Z (i - 1)) (fun _ => N)
      let slot : Fin 3 → Fin 3 := ![0, 2, 1]
      let φ : (d : ZMod 3 ⊕ ZMod 3) → A d ⊕ A' d → ρ × Fin 3 := fun d => match d with
        | .inl i => Sum.elim (fun t => (.inr ⟨i, t⟩, 0)) (fun t => (.inr ⟨i - 1, t⟩, 1))
        | .inr i => Sum.elim (fun t => (.inr ⟨i, t⟩, 2)) (fun n => (.inl n, slot i))
      have back : ∀ i : ZMod 3, i + 1 - 1 = i := fun i => add_sub_cancel_right i 1
      refine fills_of_pairs lo hi ?_ ?_ X hinv v ?_ lb tl hd ?_ e ?_ ?_ w (fun _ _ => rfl)
        (M := A) (M' := A') φ ?_ ?_ ?_
      · have key : ∀ p q : Option (ZMod 3), p ≠ q → ∃ d : Fin 3 ⊕ Fin 3,
            (Sum.elim (fun _ => none) (fun i : Fin 3 => some i) d = p ∧
              Sum.elim (fun i : Fin 3 => some i) (fun i => some (i + 1)) d = q) ∨
            (Sum.elim (fun _ => none) (fun i : Fin 3 => some i) d = q ∧
              Sum.elim (fun i : Fin 3 => some i) (fun i => some (i + 1)) d = p) := by
          unfold ZMod
          decide
        exact key
      · have key : ∀ d d' : Fin 3 ⊕ Fin 3,
            (Sum.elim (fun _ => none) (fun i : Fin 3 => some i) d =
                Sum.elim (fun _ => none) (fun i : Fin 3 => some i) d' ∧
              Sum.elim (fun i : Fin 3 => some i) (fun i => some (i + 1)) d =
                Sum.elim (fun i : Fin 3 => some i) (fun i => some (i + 1)) d') ∨
            (Sum.elim (fun _ => none) (fun i : Fin 3 => some i) d =
                Sum.elim (fun i : Fin 3 => some i) (fun i => some (i + 1)) d' ∧
              Sum.elim (fun i : Fin 3 => some i) (fun i => some (i + 1)) d =
                Sum.elim (fun _ => none) (fun i : Fin 3 => some i) d') → d = d' := by decide
        exact key
      · rintro (n | ⟨i, t⟩)
        · have : Function.Injective (![some 0, some 1, some 2] : Fin 3 → Option (ZMod 3)) := by
            unfold ZMod
            decide
          exact this
        · have : ∀ i : ZMod 3, Function.Injective
              (![none, some i, some (i + 1)] : Fin 3 → Option (ZMod 3)) := by
            unfold ZMod
            decide
          exact this i
      · rintro (n | d)
        · exact inner_sides
        · exact Lift.sides_cover
      · rintro (n | ⟨i, t⟩) s <;> fin_cases s <;> rfl
      · rintro (n | ⟨i, t⟩) s <;> fin_cases s <;> rfl
      · rintro (i | i) (t | t)
        · rfl
        · change Sum.inl (i - 1 + 1) = Sum.inl i
          rw [sub_add_cancel]
        · rfl
        · change e (.inl t) (slot i) = .inr i
          fin_cases i <;> rfl
      · rintro ⟨n | ⟨i, t⟩, s⟩
        · have : ∀ s : Fin 3, ∃ i : ZMod 3, slot i = s := by
            unfold ZMod
            decide
          obtain ⟨i, hi⟩ := this s
          exact ⟨.inr i, .inr n, by rw [← hi]; rfl⟩
        · fin_cases s
          · exact ⟨.inl i, .inl t, rfl⟩
          · have key : ∀ (j : ZMod 3) (h : j = i), ∃ t' : Z j,
                (⟨j, t'⟩ : Σ i, Z i) = ⟨i, t⟩ := by
              rintro j rfl
              exact ⟨t, rfl⟩
            obtain ⟨t', ht⟩ := key _ (back i)
            refine ⟨.inl (i + 1), .inr t', ?_⟩
            change ((.inr ⟨i + 1 - 1, t'⟩ : ρ), (1 : Fin 3)) = (.inr ⟨i, t⟩, 1)
            rw [ht]
          · exact ⟨.inr i, .inl t, rfl⟩
      · rintro (i | i)
        · refine (complement_bij X S _ _ (obx i) (obz (i - 1))).congr ?_
          rintro (t | t) - <;> rfl
        · refine (fbij i).congr ?_
          rintro (t | n) -
          · rw [finl]
            exact (o12 i t).symm
          · rw [finr]
            fin_cases i
            · rfl
            · rfl
            · change (lab n 0 * (lab n 2)⁻¹)⁻¹ = lab n 2 * (lab n 0)⁻¹
              rw [mul_inv_rev, inv_inv]
    exact Lift.fills_congr (finSuccEquiv 3).symm fill
  · -- six points
    let Z : Set E := (Set.range u')ᶜ
    obtain ⟨olab, o12, obx, obz⟩ := rows Z hrest'
    have side : Set.BijOn (Sum.elim (fun d : Z => val d) (fun n => lab' n 1 * (lab' n 2)⁻¹))
        Set.univ X := split N' _ u' uinj' h12' _ rfl
    have diag : Set.BijOn (Sum.elim (fun n => lab' n 0 * (lab' n 1)⁻¹)
        (fun n => (lab' n 0 * (lab' n 2)⁻¹)⁻¹)) Set.univ X :=
      complement_bij X (fun w => χ w = true) _ _ h01' (notb _ _ true (invbij _ false h02'))
    let ρ := (ZMod 5 × N') ⊕ (ZMod 5 × Z)
    let E6 := ZMod 5 ⊕ ZMod 5 ⊕ ZMod 5
    let lo : E6 → Option (ZMod 5) := Sum.elim (fun _ => none)
      (Sum.elim (fun i => some i) (fun i => some (i + 3)))
    let hi : E6 → Option (ZMod 5) := Sum.elim (fun i => some i)
      (Sum.elim (fun i => some (i + 1)) (fun i => some i))
    let v : ρ → Fin 3 → Option (ZMod 5) := Sum.elim
      (fun d => ![some (d.1 + 3), some d.1, some (d.1 + 1)])
      (fun d => ![none, some d.1, some (d.1 + 1)])
    let lb : ρ → Fin 3 → G := Sum.elim (fun d => lab' d.2) (fun d => olab d.2)
    let tl : ρ → Fin 3 → Fin 3 := Sum.elim (fun _ => innerTl) (fun _ => Lift.sideTl)
    let hd : ρ → Fin 3 → Fin 3 := Sum.elim (fun _ => innerHd) (fun _ => Lift.sideHd)
    let e : ρ → Fin 3 → E6 := Sum.elim
      (fun d => ![.inr (.inr d.1), .inr (.inr (d.1 + 3)), .inr (.inl d.1)])
      (fun d => ![.inl d.1, .inl (d.1 + 1), .inr (.inl d.1)])
    let w : ρ → Fin 3 → G := fun r s => lb r (tl r s) * (lb r (hd r s))⁻¹
    have fill : Fills (Option (ZMod 5)) X := by
      let A : E6 → Type u := Sum.elim (fun _ => Z) (Sum.elim (fun _ => Z) (fun _ => N'))
      let A' : E6 → Type u := Sum.elim (fun _ => Z) (Sum.elim (fun _ => N') (fun _ => N'))
      let φ : (d : E6) → A d ⊕ A' d → ρ × Fin 3 := fun d => match d with
        | .inl i => Sum.elim (fun t => (.inr (i, t), 0)) (fun t => (.inr (i - 1, t), 1))
        | .inr (.inl i) => Sum.elim (fun t => (.inr (i, t), 2)) (fun n => (.inl (i, n), 2))
        | .inr (.inr i) => Sum.elim (fun n => (.inl (i, n), 0)) (fun n => (.inl (i - 3, n), 1))
      refine fills_of_pairs lo hi ?_ ?_ X hinv v ?_ lb tl hd ?_ e ?_ ?_ w (fun _ _ => rfl)
        (M := A) (M' := A') φ ?_ ?_ ?_
      · have c0 : ∀ p : ZMod 5, ∃ i : ZMod 5, i = p := fun p => ⟨p, rfl⟩
        have c : ∀ p q : ZMod 5, p ≠ q → ∃ i : ZMod 5, (i = p ∧ i + 1 = q) ∨ (i = q ∧ i + 1 = p) ∨
            (i + 3 = p ∧ i = q) ∨ (i + 3 = q ∧ i = p) := by
          unfold ZMod
          decide
        rintro (_ | p) (_ | q) hpq
        · exact absurd rfl hpq
        · exact ⟨.inl q, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨.inl p, Or.inr ⟨rfl, rfl⟩⟩
        · obtain ⟨i, h | h | h | h⟩ := c p q fun h => hpq (congrArg some h)
          · exact ⟨.inr (.inl i), Or.inl ⟨congrArg some h.1, congrArg some h.2⟩⟩
          · exact ⟨.inr (.inl i), Or.inr ⟨congrArg some h.1, congrArg some h.2⟩⟩
          · exact ⟨.inr (.inr i), Or.inl ⟨congrArg some h.1, congrArg some h.2⟩⟩
          · exact ⟨.inr (.inr i), Or.inr ⟨congrArg some h.1, congrArg some h.2⟩⟩
      · have key : ∀ d d' : Fin 5 ⊕ Fin 5 ⊕ Fin 5,
            let l : Fin 5 ⊕ Fin 5 ⊕ Fin 5 → Option (Fin 5) := Sum.elim (fun _ => none)
              (Sum.elim (fun i => some i) (fun i => some (i + 3)))
            let h : Fin 5 ⊕ Fin 5 ⊕ Fin 5 → Option (Fin 5) := Sum.elim (fun i => some i)
              (Sum.elim (fun i => some (i + 1)) (fun i => some i))
            (l d = l d' ∧ h d = h d') ∨ (l d = h d' ∧ h d = l d') → d = d' := by decide
        exact key
      · have inner5 : ∀ i : ZMod 5, Function.Injective
            (![some (i + 3), some i, some (i + 1)] : Fin 3 → Option (ZMod 5)) := by
          unfold ZMod
          decide
        have outer5 : ∀ i : ZMod 5, Function.Injective
            (![none, some i, some (i + 1)] : Fin 3 → Option (ZMod 5)) := by
          unfold ZMod
          decide
        rintro (⟨i, n⟩ | ⟨i, t⟩)
        · exact inner5 i
        · exact outer5 i
      · rintro (d | d)
        · exact inner_sides
        · exact Lift.sides_cover
      · have wrap : ∀ i : ZMod 5, i + 3 + 3 = i + 1 := by
          unfold ZMod
          decide
        rintro (⟨i, n⟩ | ⟨i, t⟩) s <;> fin_cases s <;> first
          | rfl
          | exact congrArg some (wrap i)
      · rintro (⟨i, n⟩ | ⟨i, t⟩) s <;> fin_cases s <;> rfl
      · rintro (i | i | i) (t | t)
        · rfl
        · change Sum.inl (i - 1 + 1) = (Sum.inl i : E6)
          rw [sub_add_cancel]
        · rfl
        · rfl
        · rfl
        · change (Sum.inr (Sum.inr (i - 3 + 3)) : E6) = .inr (.inr i)
          rw [sub_add_cancel]
      · rintro ⟨⟨i, n⟩ | ⟨i, t⟩, s⟩ <;> fin_cases s
        · exact ⟨.inr (.inr i), .inl n, rfl⟩
        · refine ⟨.inr (.inr (i + 3)), .inr n, ?_⟩
          change ((.inl (i + 3 - 3, n) : ρ), (1 : Fin 3)) = (.inl (i, n), 1)
          rw [add_sub_cancel_right]
        · exact ⟨.inr (.inl i), .inr n, rfl⟩
        · exact ⟨.inl i, .inl t, rfl⟩
        · refine ⟨.inl (i + 1), .inr t, ?_⟩
          change ((.inr (i + 1 - 1, t) : ρ), (1 : Fin 3)) = (.inr (i, t), 1)
          rw [add_sub_cancel_right]
        · exact ⟨.inr (.inl i), .inl t, rfl⟩
      · have inv02 : ∀ n : N', (lab' n 0 * (lab' n 2)⁻¹)⁻¹ = lab' n 2 * (lab' n 0)⁻¹ := fun n => by
          rw [mul_inv_rev, inv_inv]
        rintro (i | i | i)
        · refine (complement_bij X S _ _ obx obz).congr ?_
          rintro (t | t) - <;> rfl
        · refine side.congr ?_
          rintro (t | n) -
          · exact (o12 t).symm
          · rfl
        · refine diag.congr ?_
          rintro (t | n) -
          · rfl
          · exact inv02 n
    exact Lift.fills_congr (finSuccEquiv 5).symm fill

end Halves

end HPA
