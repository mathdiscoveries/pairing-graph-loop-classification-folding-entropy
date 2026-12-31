/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Linear

/-! # Comparing two possible cuts of the same pair of strands -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {B n : ℕ} {u v a c s t : List α}

/-- A full embedding has no freedom to skip on its shorter strand. -/
theorem Align.locate (h : Align R u v n) (e : u.length = n) (i : ℕ) (hi : i < n) :
    ∃ j, i ≤ j ∧ j+n ≤ i+v.length ∧ ∃ hj : j < v.length, R (u.get ⟨i,hi.trans_eq e.symm⟩) (v.get ⟨j,hj⟩) := by
  induction h generalizing i with
  | nil => omega
  | left x g =>
    have := g.lengths
    rw [List.length_cons] at e
    omega
  | right y g ih =>
    obtain ⟨j,hj,hle,hj',r⟩ := ih e i hi
    simp only [List.length_cons]
    exact ⟨j+1,by omega,by omega,by omega,by simpa using r⟩
  | step f g ih =>
    have := g.lengths
    rw [List.length_cons] at e
    simp only [List.length_cons]
    cases i with
    | zero => exact ⟨0,le_rfl,by omega,by omega,f⟩
    | succ i =>
      obtain ⟨j,hj,hle,hj',r⟩ := ih (by omega) i (by omega)
      exact ⟨j+1,by omega,by omega,by omega,by simpa using r⟩

theorem Align.prepend (h : Align R u v n) (s t : List α) : Align R (s++u) (t++v) n := by
  have g : Align R s t 0 := by
    induction s with
    | nil =>
      induction t with
      | nil => exact .nil
      | cons x _ ih => exact .right x ih
    | cons x _ ih => exact .left x ih
  simpa using g.join h

theorem compare_ends (e : s++u = t++a) (h : u.length ≤ a.length) :
    ∃ w, a = w++u := by
  have d := congrArg List.length e
  simp only [List.length_append] at d
  refine ⟨a.take (a.length-u.length),?_⟩
  have he := congrArg (List.drop s.length) e
  rw [List.drop_left, List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,
    show s.length-t.length = a.length-u.length by omega] at he
  exact (by conv => rhs; rhs; rw [he]
            simp)

/-- The shorter candidate cannot end earlier on both strands. -/
theorem cut_antichain (hb : 0 < B) (H : MinimalBlock R B a c) (g : Align R u v B)
    (eu : s++u = t++a) {p q : List α} (ev : p++v = q++c)
    (hu : u.length ≤ a.length) (hv : v.length ≤ c.length) : u = a ∧ v = c := by
  obtain ⟨w,rfl⟩ := compare_ends eu hu
  obtain ⟨z,rfl⟩ := compare_ends ev hv
  cases w with
  | cons x w => have := H.2.1.2 _ (g.prepend w z); omega
  | nil =>
    cases z with
    | cons x z => have := H.2.2.2 _ (g.prepend [] z); omega
    | nil => simp

/-- Potential ambiguity on the side with the extra letter, even allowing
up to two arbitrary letters to arrive on the opposite strand. -/
def Risk (R : α → α → Prop) (B : ℕ) (u v : List α) :=
  ∃ w : List α, w.length ≤ 2 ∧ Align R u.tail (w++v) B

theorem risk_of_shift (hu : u.length = B+1) (hv : v.length = B)
    (H : MinimalBlock R B a c) (hd : defect a c B ≤ 2)
    (eu : s++u = t++a) {p q : List α} (ev : p++v = q++c)
    (ha : a.length < u.length) : Risk R B u v := by
  have g := H.1.1.lengths
  obtain ⟨w,rfl⟩ := compare_ends eu.symm ha.le
  obtain ⟨z,rfl⟩ := compare_ends ev (by omega)
  simp only [defect,List.length_append] at hd hu ha
  have e : w.length = 1 := by omega
  have he : (w++a).tail = a := by
    cases w with
    | nil => simp at e
    | cons x w =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      simp [List.eq_nil_of_length_eq_zero e]
  exact ⟨z,by omega,by rw [he]; exact H.1.1⟩

end PolymerFolding
