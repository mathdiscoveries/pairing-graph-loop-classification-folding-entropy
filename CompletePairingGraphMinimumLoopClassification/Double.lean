/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Linear

/-! # The decompositions with two skips on one strand -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {B : ℕ} {u v : List α} {x y z w : α}

/-- The two extra letters occur on the first strand. -/
def TwoExtra (R : α → α → Prop) (B : ℕ) (u v : List α) :=
  u.length = B+2 ∧ v.length = B ∧ Align R u v B ∧ ¬ Align R u.tail v B

theorem two_iff (hl : u.length = B+2) (hr : v.length = B) (hb : 0 < B) :
    TwoExtra R B u v ↔ MinimalBlock R B u v := by
  constructor
  · rintro ⟨_,_,h,e⟩
    have g : Longest R u v B := ⟨h,fun _ f => f.lengths.2.trans hr.le⟩
    refine (forced_end g hb e (fun f => ?_)).1
    have := f.lengths.2
    rw [List.length_tail,hr] at this
    omega
  · intro h
    exact ⟨hl,hr,h.1.1,fun f => by have := h.2.1.2 _ f; omega⟩

theorem no_more (r : v.length = B) (f : ¬ Align R u.tail v B) (y : α) :
    ¬ Align R u (y::v) (B+1) := by
  intro h
  cases h with
  | left _ g =>
    apply f
    clear f
    have H : ∀ {a : List α}, Align R a (y::v) (B+1) → Align R a v B := by
      intro a
      induction a with
      | nil => intro q; have := q.lengths.1; simp at this
      | cons x a ih =>
        intro q
        cases q with
        | left _ h => exact .left x (ih h)
        | right _ h => have := h.lengths.2; omega
        | step _ h => exact .left x h
    exact H g
  | right _ g => have := g.lengths.2; omega
  | step _ g => exact f g

theorem skip_rejected (r : v.length = B) (e : ¬ R z y)
    (h : ¬ Align R u (y::v) (B+1)) : ¬ Align R (z::u) (y::v) (B+1) := by
  intro f
  cases f with
  | left _ g => exact h g
  | right _ g => have := g.lengths.2; omega
  | step f _ => exact e f

theorem TwoExtra.extend (h : TwoExtra R B u v) (e : R x y) :
    TwoExtra R (B+1) (x::u) (y::v) := by
  obtain ⟨l,r,g,f⟩ := h
  exact ⟨by simp [l],by simp [r],.step e g,no_more r f y⟩

theorem Extra.add_mark (h : Extra R B u v) (e : R x y) (f : ¬ R z y) :
    TwoExtra R (B+1) (x::z::u) (y::v) := by
  obtain ⟨l,r,g,a⟩ := h
  exact ⟨by simp [l],by simp [r],.step e (.left z g),skip_rejected r f (no_more r a y)⟩

theorem add_double (l : u.length = B) (r : v.length = B) (g : Align R u v B)
    (e : R x y) (f : ¬ R z y) (a : ¬ R w y) :
    TwoExtra R (B+1) (x::z::w::u) (y::v) := by
  exact ⟨by simp [l],by simp [r],.step e (.left z (.left w g)),
    skip_rejected r f (skip_rejected r a (fun h => by have := h.lengths.1; omega))⟩

/-- At the last match, strip zero, one, or two rejected letters. -/
theorem TwoExtra.split (h : TwoExtra R (B+1) u v) :
    ∃ x y p t, u = x::p ∧ v = y::t ∧ R x y ∧
      (TwoExtra R B p t ∨ ∃ z a, p = z::a ∧ ¬ R z y ∧
        (Extra R B a t ∨ ∃ w b, a = w::b ∧ ¬ R w y ∧ b.length = B ∧
          t.length = B ∧ Align R b t B)) := by
  have H := (two_iff h.1 h.2.1 (Nat.succ_pos B)).mp h
  have hc : ¬ Align R u v.tail (B+1) := fun g => by have := H.2.2.2 _ g; omega
  obtain ⟨x,y,p,t,rfl,rfl,e,g⟩ := (forced_end H.1 (Nat.succ_pos B) h.2.2.2 hc).2
  obtain ⟨l,r,_,f⟩ := h
  simp only [List.length_cons,Nat.succ.injEq] at l r
  refine ⟨x,y,p,t,rfl,rfl,e,?_⟩
  by_cases h : Align R p.tail t B
  · right
    cases p with
    | nil => simp at l
    | cons z a =>
      refine ⟨z,a,rfl,fun hz => f (.step hz h),?_⟩
      simp only [List.length_cons,Nat.succ.injEq] at l
      by_cases ha : Align R a.tail t B
      · right
        cases a with
        | nil => simp at l
        | cons w b =>
          exact ⟨w,b,rfl,fun hw => f (.left z (.step hw ha)),by simpa using l,r,ha⟩
      · exact Or.inl ⟨l,r,h,ha⟩
  · exact Or.inl ⟨l,r,g.1,h⟩

end PolymerFolding
