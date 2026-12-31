/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Balanced

/-! # Local recursions for an equal-length pair of strands -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

namespace Shift

variable {α : Type*} {R : α → α → Prop} {x y a b : α} {u v : List α} {B : ℕ}

/-- One terminal letter on the left may be deleted while retaining B matches.
The full diagonal must fail. -/
def left (R : α → α → Prop) (B : ℕ) (x y : α) (u v : List α) :=
  ¬ Align R (x::u) (y::v) (B+1) ∧ Align R u (y::v) B

/-- A nonfull alignment with a single skip on each side. -/
def loose (R : α → α → Prop) (B : ℕ) (x y : α) (u v : List α) :=
  ¬ Align R (x::u) (y::v) (B+1) ∧ Align R (x::u) (y::v) B

theorem left.loose_of (h : left R B x y u v) : loose R B x y u v :=
  ⟨h.1,.left x h.2⟩

theorem loose.flip (hs : ∀ i j, R i j → R j i) (h : loose R B x y u v) :
    loose R B y x v u := ⟨fun g => h.1 (g.flip hs),h.2.flip hs⟩

theorem left_step (l : u.length = B) (r : v.length = B) :
    left R (B+1) x y (a::u) (b::v) ↔
      (¬ R x y ∧ Align R (a::u) (b::v) (B+1)) ∨ (R a y ∧ left R B a b u v) := by
  rw [left,full_step (by simp [l] : (a::u).length = B+1)
    (by simp [r] : (b::v).length = B+1)]
  constructor
  · rintro ⟨f,h⟩
    by_cases g : Align R (a::u) (b::v) (B+1)
    · exact Or.inl ⟨fun e => f ⟨e,g⟩,g⟩
    right
    cases h with
    | left _ h => have := h.lengths.1; omega
    | right _ h => exact (g h).elim
    | step e h => exact ⟨e,g,h⟩
  · rintro (⟨f,g⟩|⟨e,g,h⟩)
    · exact ⟨fun j => f j.1,.right y g⟩
    · exact ⟨fun j => g j.2,.step e h⟩

theorem loose_step (hs : ∀ i j, R i j → R j i) (l : u.length = B) (r : v.length = B) :
    loose R (B+1) x y (a::u) (b::v) ↔
      (R x y ∧ loose R B a b u v) ∨ left R (B+1) x y (a::u) (b::v) ∨
        left R (B+1) y x (b::v) (a::u) := by
  constructor
  · rintro ⟨f,h⟩
    cases h with
    | left _ g => exact Or.inr (Or.inl ⟨f,g⟩)
    | right _ g => exact Or.inr (Or.inr ⟨fun h => f (h.flip hs),g.flip hs⟩)
    | step e g => exact Or.inl ⟨e,fun h => f (.step e h),g⟩
  · rintro (⟨e,f,g⟩|h|h)
    · exact ⟨fun h => f ((full_step (by simp [l] : (a::u).length = B+1)
        (by simp [r] : (b::v).length = B+1)).mp h).2,.step e g⟩
    · exact h.loose_of
    · exact h.loose_of.flip hs

/-- Real indicator used for finite sums. -/
def bit (p : Prop) : ℝ := if p then 1 else 0

/-- Joint occurrence of the two terminal shifts. -/
def joint (R : α → α → Prop) (B : ℕ) (x y : α) (u v : List α) :=
  bit (left R B x y u v) * bit (left R B y x v u)

/-- Signed contribution before the intersection is restored. -/
def net (R : α → α → Prop) (B : ℕ) (x y : α) (u v : List α) :=
  bit (loose R B x y u v) - bit (left R B x y u v) - bit (left R B y x v u)

theorem left_bit (l : u.length = B) (r : v.length = B) :
    bit (left R (B+1) x y (a::u) (b::v)) =
    bit (¬ R x y) * bit (Align R (a::u) (b::v) (B+1)) +
    bit (R a y) * bit (left R B a b u v) := by
  rw [left_step l r]
  by_cases h : Align R (a::u) (b::v) (B+1)
  · have f : ¬ left R B a b u v := fun g => g.1 h
    simp [bit,h,f]
  · by_cases e : R a y <;> simp [bit,h,e]

theorem joint_bit (hs : ∀ i j, R i j → R j i) (l : u.length = B) (r : v.length = B) :
    joint R (B+1) x y (a::u) (b::v) =
    bit (¬ R x y) * bit (Align R (a::u) (b::v) (B+1)) +
    bit (R x b) * bit (R a y) * joint R B a b u v := by
  have e : R y x ↔ R x y := ⟨hs _ _,hs _ _⟩
  have e' : R b x ↔ R x b := ⟨hs _ _,hs _ _⟩
  have f : Align R (b::v) (a::u) (B+1) ↔ Align R (a::u) (b::v) (B+1) :=
    ⟨Align.flip hs,Align.flip hs⟩
  rw [joint,joint,left_bit l r,left_bit r l,e,e',f]
  by_cases h : Align R (a::u) (b::v) (B+1)
  · have g : ¬ left R B a b u v := fun p => p.1 h
    have g' : ¬ left R B b a v u := fun p => p.1 (h.flip hs)
    by_cases p : R x y <;> simp [bit,h,g,g',p]
  · simp only [bit,if_neg h]
    ring

theorem net_bit (hs : ∀ i j, R i j → R j i) (l : u.length = B) (r : v.length = B) :
    net R (B+1) x y (a::u) (b::v) + bit (¬ R x y)*joint R (B+1) x y (a::u) (b::v) =
      bit (R x y) * (net R B a b u v +
        bit (¬ R a y) * bit (left R B a b u v) +
        bit (¬ R x b) * bit (left R B b a v u)) := by
  have e : R y x ↔ R x y := ⟨hs _ _,hs _ _⟩
  have e' : R b x ↔ R x b := ⟨hs _ _,hs _ _⟩
  by_cases p : R x y
  · have g : loose R (B+1) x y (a::u) (b::v) ↔ loose R B a b u v := by
      rw [loose_step hs l r,left_step l r,left_step r l,e]
      refine ⟨?_,fun h => Or.inl ⟨p,h⟩⟩
      rintro (⟨_,h⟩ | (⟨h,_⟩|⟨_,h⟩) | (⟨h,_⟩|⟨_,h⟩))
      · exact h
      · contradiction
      · exact h.loose_of
      · contradiction
      · exact h.loose_of.flip hs
    rw [net,g,left_bit l r,left_bit r l,e,e']
    by_cases h : R a y <;> by_cases k : R x b <;> simp [net,bit,p,h,k] <;> ring
  · rw [net,loose_step hs l r,joint]
    by_cases h : left R (B+1) x y (a::u) (b::v) <;>
      by_cases k : left R (B+1) y x (b::v) (a::u) <;> norm_num [bit,p,h,k]

end Shift
end PolymerFolding
