/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Span

/-! # Reading the two strands in absolute coordinates -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop}
  {a i j b m n : ℕ} {w : ℕ → α} {E F : Arcs}

def front (w : ℕ → α) (a : ℕ) : ℕ → List α
  | 0 => []
  | n+1 => w a :: front w (a+1) n

def rear (w : ℕ → α) (b : ℕ) : ℕ → List α
  | 0 => []
  | n+1 => w (b-1) :: rear w (b-1) n

@[simp] theorem front_len (w : ℕ → α) (a n : ℕ) : (front w a n).length = n := by
  induction n generalizing a <;> simp_all [front]

@[simp] theorem rear_len (w : ℕ → α) (b n : ℕ) : (rear w b n).length = n := by
  induction n generalizing b <;> simp_all [rear]

theorem front_add (w : ℕ → α) (a m n : ℕ) :
    front w a (m+n) = front w a m ++ front w (a+m) n := by
  induction m generalizing a with
  | zero => simp [front]
  | succ m ih =>
    rw [Nat.succ_add,front,front,ih,show a+1+m=a+(m+1) by omega,List.cons_append]

theorem rear_add (w : ℕ → α) (b m n : ℕ) :
    rear w b (m+n) = rear w b m ++ rear w (b-m) n := by
  induction m generalizing b with
  | zero => simp [rear]
  | succ m ih =>
    rw [Nat.succ_add,rear,rear,ih,show b-1-m=b-(m+1) by omega,List.cons_append]

def Labels (R : α → α → Prop) (w : ℕ → α) (E : Arcs) :=
  ∀ x y, E x y → R (w x) (w y)

theorem labels_merge : Labels R w (Merge E F) ↔ Labels R w E ∧ Labels R w F := by
  unfold Labels Merge
  grind

def singletonArc (a b : ℕ) : Arcs := fun i j => a=i ∧ b=j

theorem singletonSpan (p : a < b) : Span (singletonArc a b) a (a+1) b (b+1) := by
  constructor
  · intro x y z
    unfold Touch singletonArc
    omega
  · rintro _ _ ⟨rfl,rfl⟩; omega

theorem labels_single : Labels R w (singletonArc a b) ↔ R (w a) (w b) := by
  simp [Labels,singletonArc]

theorem front_split {u v : List α} (h : u++v = front w a (u++v).length) :
    u = front w a u.length ∧ v = front w (a+u.length) v.length := by
  rw [List.length_append,front_add] at h
  have e := congrArg (List.take u.length) h
  rw [List.take_left] at e
  conv_rhs at e => arg 1; rw [← front_len w a u.length]
  rw [List.take_left] at e
  exact ⟨e,List.append_cancel_left ((congrArg (fun l => l ++ v) e.symm).trans h)⟩

theorem rear_split {u v : List α} (h : u++v = rear w b (u++v).length) :
    u = rear w b u.length ∧ v = rear w (b-u.length) v.length := by
  rw [List.length_append,rear_add] at h
  have e := congrArg (List.take u.length) h
  rw [List.take_left] at e
  conv_rhs at e => arg 1; rw [← rear_len w b u.length]
  rw [List.take_left] at e
  exact ⟨e,List.append_cancel_left ((congrArg (fun l => l ++ v) e.symm).trans h)⟩

end PolymerFolding
