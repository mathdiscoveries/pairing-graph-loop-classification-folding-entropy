/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Blocks

/-! # The position of the skip in a one-defect minimal block -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {B : ℕ}
  {x y z : α} {u v : List α}

/-- An extra letter on the left, requiring a match at the terminal position. -/
def Extra (R : α → α → Prop) (B : ℕ) (u v : List α) :=
  u.length = B+1 ∧ v.length = B ∧ Align R u v B ∧ ¬ Align R u.tail v B

theorem extra_iff (hl : u.length = B+1) (hr : v.length = B) (hb : 0 < B) :
    Extra R B u v ↔ MinimalBlock R B u v := by
  constructor
  · rintro ⟨_,_,h,e⟩
    have g : Longest R u v B := ⟨h,fun _ f => f.lengths.2.trans hr.le⟩
    refine (forced_end g hb e (fun f => ?_)).1
    have := f.lengths.2
    rw [List.length_tail,hr] at this
    omega
  · intro h
    exact ⟨hl,hr,h.1.1,fun f => by have := h.2.1.2 _ f; omega⟩

/-- A full alignment has no choice of indices. -/
theorem full_step (hl : u.length = B) (hr : v.length = B) :
    Align R (x::u) (y::v) (B+1) ↔ R x y ∧ Align R u v B := by
  refine ⟨fun h => ?_,fun ⟨e,g⟩ => .step e g⟩
  cases h with
  | left _ g => have := g.lengths.1; omega
  | right _ g => have := g.lengths.2; omega
  | step e g => exact ⟨e,g⟩

theorem Extra.extend (h : Extra R B u v) (e : R x y) :
    Extra R (B+1) (x::u) (y::v) := by
  obtain ⟨l,r,g,f⟩ := h
  refine ⟨by simp [l],by simp [r],.step e g,fun h => ?_⟩
  cases u with
  | nil => simp at l
  | cons z w => exact f ((full_step (by simpa using l) r).mp h).2

theorem extra_mark (hl : u.length = B) (hr : v.length = B)
    (g : Align R u v B) (e : R x y) (f : ¬ R z y) :
    Extra R (B+1) (x::z::u) (y::v) := by
  refine ⟨by simp [hl],by simp [hr],.step e (.left z g),fun h => ?_⟩
  exact f ((full_step hl hr).mp h).1

/-- Either an earlier block was already minimal, or the skip is forced
by a nonedge immediately before this match. -/
theorem Extra.split (h : Extra R (B+1) u v) :
    ∃ x y w t, u = x::w ∧ v = y::t ∧ R x y ∧
      (Extra R B w t ∨ ∃ z a, w = z::a ∧ ¬ R z y ∧ a.length = B ∧
        t.length = B ∧ Align R a t B) := by
  have H := (extra_iff h.1 h.2.1 (Nat.succ_pos B)).mp h
  have hc : ¬ Align R u v.tail (B+1) := fun g => by have := H.2.2.2 _ g; omega
  obtain ⟨x,y,w,t,rfl,rfl,e,g⟩ := (forced_end H.1 (Nat.succ_pos B) h.2.2.2 hc).2
  obtain ⟨l,r,_,f⟩ := h
  simp only [List.length_cons,Nat.succ.injEq] at l r
  refine ⟨x,y,w,t,rfl,rfl,e,?_⟩
  by_cases h : Align R w.tail t B
  · right
    cases w with
    | nil => simp at l
    | cons z a =>
      exact ⟨z,a,rfl,fun hz => f (.step hz h),by simpa using l,r,h⟩
  · exact Or.inl ⟨l,r,g.1,h⟩

theorem Align.flip (hs : ∀ x y, R x y → R y x) (g : Align R u v B) :
    Align R v u B := by
  induction g with
  | nil => exact .nil
  | left x _ ih => exact .right x ih
  | right y _ ih => exact .left y ih
  | step e _ ih => exact .step (hs _ _ e) ih

theorem Longest.flip (hs : ∀ x y, R x y → R y x) (h : Longest R u v B) :
    Longest R v u B := ⟨h.1.flip hs,fun i g => h.2 i (g.flip hs)⟩

theorem MinimalBlock.flip (hs : ∀ x y, R x y → R y x) (h : MinimalBlock R B u v) :
    MinimalBlock R B v u := ⟨h.1.flip hs,h.2.2.flip hs,h.2.1.flip hs⟩

end PolymerFolding
