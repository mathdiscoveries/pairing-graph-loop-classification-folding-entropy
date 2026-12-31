/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Definitions
public import Mathlib.Data.Nat.Choose.Sum

/-! # Elementary binomial coefficient bounds at the mode -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

/-- Bound a binomial sum by its number of terms times its central term
at the requested success fraction. This avoids a Stirling remainder. -/
theorem mode_bound (j d : ℕ) (hj : 0 < j) (hd : 0 < d) :
    (j+d)^(j+d) ≤ (j+d+1) * (j^(j:ℕ) * d^d * (j+d).choose j) := by
  let n := j+d
  let a (i : ℕ) := j^i * d^(n-i) * n.choose i
  have step (i : ℕ) (hi : i < n) :
      a (i+1) * (d * (i+1)) = a i * (j * (n-i)) := by
    unfold a
    have e : d^(n-i) = d^(n-(i+1)) * d := by
      rw [← pow_succ, show n-(i+1)+1 = n-i by omega]
    rw [e, pow_succ]
    calc
      _ = j^i * d^(n-(i+1)) * j * d * (n.choose (i+1) * (i+1)) := by ring
      _ = _ := by rw [Nat.choose_succ_right_eq]; ring
  have ha (i : ℕ) (hi : i ≤ n) : a i ≤ a j := by
    by_cases h : i ≤ j
    · clear hi
      induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i hij ih =>
        have hu : d * (i+1) ≤ j * (n-i) := by
          rw [mul_comm d]
          exact Nat.mul_le_mul hij (by unfold n; omega)
        apply le_trans _ ih
        apply le_of_mul_le_mul_right _ (show 0 < d * (i+1) by positivity)
        rw [step i (by unfold n; omega)]
        exact Nat.mul_le_mul_left _ hu
    · have h' : j ≤ i := by omega
      clear h
      induction i, h' using Nat.le_induction with
      | base => exact le_rfl
      | succ i h ih =>
        have hu : j * (n-i) ≤ d * (i+1) := by
          rw [mul_comm d]
          exact Nat.mul_le_mul (by omega) (by unfold n; omega)
        apply le_trans _ (ih (by omega))
        apply le_of_mul_le_mul_right _ (show 0 < d * (i+1) by positivity)
        rw [step i hi]
        exact Nat.mul_le_mul_left _ hu
  calc
    _ = ∑ i ∈ Finset.range (n+1), a i := add_pow _ _ _
    _ ≤ ∑ _i ∈ Finset.range (n+1), a j :=
      Finset.sum_le_sum fun i hi => ha i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = _ := by simp [n,a]

end PolymerFolding
