/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Counting

/-! # Geometry of binary folds with straight end stacks -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

/-- Positions are cuts between letters. An arc (x,y) pairs letters x and y−1.
The four implications record the straight portions of a chain near its ends. -/
def InChain (k a b i j x y : ℕ) : Prop :=
  a ≤ x ∧ x < i ∧ j < y ∧ y ≤ b ∧
  (x < a+2*k ∨ b < y+2*k → x+y = a+b) ∧
  (i ≤ x+2*k ∨ y ≤ j+2*k → x+y = i+j)

/-- A frame stores absolute cuts at loops and binary junctions.
The width bounds allow at least 2k pairs on every edge. -/
inductive Frame (l k : ℕ) : ℕ → ℕ → Type
  | tip {a b : ℕ} (i j : ℕ) (hi : a+2*k ≤ i) (hj : j+2*k ≤ b)
      (hl : i+l = j) : Frame l k a b
  | fork {a b : ℕ} (i h j : ℕ) (hi : a+2*k ≤ i) (hj : j+2*k ≤ b)
      (left : Frame l k i h) (right : Frame l k h j) : Frame l k a b

namespace Frame

variable {l k a b i h j x y : ℕ}

/-- The input to detection is the relation of compatible outer intervals
of runs of length k. -/
def Runs (P : ℕ → ℕ → Prop) (k a b : ℕ) : Prop :=
  a+2*k ≤ b ∧ ∀ r < k, P (a+r) (b-r)

/-- Arcs that the frame leaves possible. This is an overestimate in
the middle of each chain. -/
def arc : {a b : ℕ} → Frame l k a b → ℕ → ℕ → Prop
  | a,b,.tip i j _ _ _,x,y => InChain k a b i j x y
  | a,b,.fork i _ j _ _ L R,x,y =>
    InChain k a b i j x y ∨ L.arc x y ∨ R.arc x y

/-- The middle coordinate repeats the first for a loop. -/
def site : {a b : ℕ} → Frame l k a b → ℕ → ℕ → ℕ → Prop
  | _,_,.tip i j _ _ _,u,v,w => u = i ∧ v = i ∧ w = j
  | _,_,.fork i h j _ _ L R,u,v,w =>
    (u = i ∧ v = h ∧ w = j) ∨ L.site u v w ∨ R.site u v w

/-- Required runs at the incident ends of every edge. -/
def fits (P : ℕ → ℕ → Prop) : {a b : ℕ} → Frame l k a b → Prop
  | a,b,.tip i j _ _ _ => Runs P k a b ∧ Runs P k (i-k) (j+k)
  | a,b,.fork i _ j _ _ L R =>
    Runs P k a b ∧ Runs P k (i-k) (j+k) ∧ fits P L ∧ fits P R

theorem width (F : Frame l k a b) : a+4*k+l ≤ b := by
  induction F <;> omega

theorem arc_bounds {F : Frame l k a b} (H : F.arc x y) :
    a ≤ x ∧ x+l < y ∧ y ≤ b ∧ (x < a+2*k ∨ b < y+2*k → x+y = a+b) := by
  induction F with
  | tip =>
    simp only [arc,InChain] at H
    omega
  | fork i h j hi hj L R il ir =>
    have hl := L.width
    have hr := R.width
    rw [arc] at H
    rcases H with H|H|H
    · unfold InChain at H
      omega
    · specialize il H
      omega
    · specialize ir H
      omega

theorem site_bounds {F : Frame l k a b} (H : F.site i h j) :
    a+2*k ≤ i ∧ i ≤ h ∧ h ≤ j ∧ j+2*k ≤ b := by
  induction F with
  | tip =>
    simp only [site] at H
    omega
  | fork _ _ _ _ _ L R il ir =>
    have hl := L.width
    have hr := R.width
    rw [site] at H
    rcases H with H|H|H
    · omega
    · specialize il H
      omega
    · specialize ir H
      omega

/-- Short arcs locate loop midpoints without an alignment of the middle pieces. -/
theorem loop_hit {F : Frame l k a b} (H : F.arc x y)
    (hi : x < i) (hj : j < y) (hd : i+l = j) (he : i-x = y-j)
    (hu : i ≤ x+k) : F.site i i j := by
  induction F with
  | tip =>
    simp only [arc,InChain] at H
    rw [site]
    omega
  | fork _ _ _ _ _ L R il ir =>
    have hl := L.width
    have hr := R.width
    rw [site]
    rw [arc] at H
    rcases H with H|H|H
    · unfold InChain at H
      omega
    · exact .inr (.inl (il H))
    · exact .inr (.inr (ir H))

end Frame
end PolymerFolding
