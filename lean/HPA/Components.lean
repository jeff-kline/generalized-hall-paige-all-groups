-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.Assemble

/-! # `F_of_lists` for a groupoid which need not be connected

One design over `R = End o × C_M` is asked for each connected component, `M` being the number of objects of
the component. -/

@[expose] public section

universe u

namespace HPA

open HPT CategoryTheory

namespace Assemble

variable {Ob : Type u} [Groupoid.{u} Ob]

/-- The objects of the component of `o`. -/
structure Comp (o : Ob) where
  obj : Ob
  conn : Nonempty (o ⟶ obj)

instance (o : Ob) : Groupoid.{u} (Comp o) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := f ≫ g
  inv f := Groupoid.inv f
  id_comp f := Category.id_comp (obj := Ob) f
  comp_id f := Category.comp_id (obj := Ob) f
  assoc f g h := Category.assoc (obj := Ob) f g h
  inv_comp f := Groupoid.inv_comp f
  comp_inv f := Groupoid.comp_inv f

instance [Finite Ob] (o : Ob) : Finite (Comp o) :=
  Finite.of_injective Comp.obj fun ⟨_, _⟩ ⟨_, _⟩ e => by cases e; rfl

instance [∀ X Y : Ob, Finite (X ⟶ Y)] (o : Ob) (X Y : Comp o) : Finite (X ⟶ Y) :=
  inferInstanceAs (Finite (X.obj ⟶ Y.obj))

/-- The base object of its component. -/
def base (o : Ob) : Comp o := ⟨o, ⟨𝟙 o⟩⟩

/-- **From formal arrows to a design, component by component.** -/
theorem F_of_lists_components [Finite Ob] [∀ X Y : Ob, Finite (X ⟶ Y)]
    {Γ : Type u} [Group Γ] [Finite Γ] {v : ℕ}
    (κ : Fin v → Fin v → Γ → Arrow Ob)
    (lists : ∀ p q s : Fin v, p < q → q < s → ∀ (A B C : Ob) (a : B ⟶ A) (b : C ⟶ B),
      ListOn {γ | κ p q γ = ⟨B, A, a⟩} {γ | κ q s γ = ⟨C, B, b⟩} {γ | κ p s γ = ⟨C, A, b ≫ a⟩})
    (h : ∀ o : Ob, F v (End (base o) × Multiplicative (ZMod (Nat.card (Comp o))))) : F v Γ := by
  classical
  let r : Setoid Ob := ⟨fun A B => Nonempty (A ⟶ B), ⟨fun A => ⟨𝟙 A⟩,
    fun ⟨f⟩ => ⟨Groupoid.inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩⟩
  let Q := Quotient r
  let o : Q → Ob := Quotient.out
  have : ∀ c, Nonempty (Comp (o c)) := fun c => ⟨base (o c)⟩
  have : ∀ c, NeZero (Nat.card (Comp (o c))) := fun c => ⟨Nat.card_pos.ne'⟩
  have : ∀ c, Finite (End (base (o c))) := fun c =>
    Finite.of_equiv (base (o c) ⟶ base (o c)) End.homEquiv.symm
  have hconn : ∀ c (A : Comp (o c)), Nonempty (base (o c) ⟶ A) := fun c A => A.conn
  choose ι hι S g hS hd using fun c => h (o c)
  have hd' : ∀ c, IsDesign (P := ULift.{u} (Fin v)) (fun r => (S c r).map Equiv.ulift.symm.toEmbedding)
      (fun r p => g c r p.down) 1 := fun c p q hpq x => by
    rw [← hd c p.down q.down (fun h => hpq (congrArg ULift.up h)) x]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv]
    rfl
  have rows := fun c => Arrows.rows_of_design (base (o c)) (hconn c) _ _ 1 (hd' c)
  choose obj f _ comp once using rows
  refine F_of_rows (ρ := Σ c, ι c × ZMod (Nat.card (Comp (o c)))) (fun r => S r.1 r.2.1)
    (fun r => hS r.1 r.2.1)
    (fun r p q => {γ | κ p q γ = ⟨(obj r.1 r.2 ⟨q⟩).obj, (obj r.1 r.2 ⟨p⟩).obj, f r.1 r.2 ⟨p⟩ ⟨q⟩⟩})
    (fun p q hpq γ => ?_) (fun r p q s _ _ _ hpq hqs => ?_)
  · have m : ∀ (c : Q) (r : ι c) (p : Fin v),
        (⟨p⟩ : ULift.{u} (Fin v)) ∈ (S c r).map Equiv.ulift.symm.toEmbedding ↔ p ∈ S c r :=
      fun c r p => by
        rw [Finset.mem_map_equiv]
        rfl
    -- the component of the arrow of `γ`
    have key : ∀ (c : Q) (A B : Ob) (a : B ⟶ A), Nonempty (o c ⟶ A) → c = Quotient.mk r A := by
      intro c A B a hA
      rw [← Quotient.out_eq c]
      exact Quotient.sound hA
    obtain ⟨B, A, a, e⟩ : ∃ (B A : Ob) (a : B ⟶ A), κ p q γ = ⟨B, A, a⟩ := ⟨_, _, _, rfl⟩
    let c : Q := Quotient.mk r A
    have hA : Nonempty (o c ⟶ A) := Quotient.exact (Quotient.out_eq c)
    have hB : Nonempty (o c ⟶ B) := ⟨hA.some ≫ Groupoid.inv a⟩
    obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.1
      (once c ⟨p⟩ ⟨q⟩ (fun h => hpq.ne (congrArg ULift.down h)) ⟨A, hA⟩ ⟨B, hB⟩ a)
    refine ⟨⟨c, x.1⟩, ⟨(m _ _ _).1 x.2.1, (m _ _ _).1 x.2.2.1, ?_⟩, fun t ht => ?_⟩
    · have := congrArg (fun z : Σ X Y : Comp (o c), (X ⟶ Y) =>
        (⟨z.1.obj, z.2.1.obj, z.2.2⟩ : Arrow Ob)) x.2.2.2
      exact e.trans this.symm
    · obtain ⟨c', t⟩ := t
      obtain ⟨h1, h2, h3⟩ := ht
      have h4 := e.symm.trans h3
      have hc : c' = c := by
        have ha : A = (obj c' t ⟨p⟩).obj := congrArg (fun z : Arrow Ob => z.2.1) h4
        have hn : Nonempty (o c' ⟶ (obj c' t ⟨p⟩).obj) := (obj c' t ⟨p⟩).conn
        rw [← ha] at hn
        exact key c' A B a hn
      subst hc
      have lift : ∀ (X Y X' Y' : Comp (o c)) (u : X ⟶ Y) (u' : X' ⟶ Y'),
          (⟨X.obj, Y.obj, u⟩ : Arrow Ob) = ⟨X'.obj, Y'.obj, u'⟩ →
          (⟨X, Y, u⟩ : Σ X Y : Comp (o c), (X ⟶ Y)) = ⟨X', Y', u'⟩ := by
        rintro ⟨X, _⟩ ⟨Y, _⟩ ⟨X', _⟩ ⟨Y', _⟩ u u' h
        cases h
        rfl
      have := lift (obj c t ⟨q⟩) (obj c t ⟨p⟩) ⟨B, hB⟩ ⟨A, hA⟩ (f c t ⟨p⟩ ⟨q⟩) a h4.symm
      exact congrArg (fun z => (⟨c, z⟩ : Σ c, ι c × ZMod (Nat.card (Comp (o c)))))
        (congrArg Subtype.val (hx ⟨t, (m _ _ _).2 h1, (m _ _ _).2 h2, this⟩))
  · have e : f r.1 r.2 ⟨p⟩ ⟨s⟩ = (f r.1 r.2 ⟨q⟩ ⟨s⟩ ≫ f r.1 r.2 ⟨p⟩ ⟨q⟩ :
        (obj r.1 r.2 ⟨s⟩).obj ⟶ (obj r.1 r.2 ⟨p⟩).obj) := (comp r.1 r.2 ⟨p⟩ ⟨q⟩ ⟨s⟩).symm
    rw [e]
    exact lists p q s hpq hqs _ _ _ _ _

end Assemble

end HPA

end
