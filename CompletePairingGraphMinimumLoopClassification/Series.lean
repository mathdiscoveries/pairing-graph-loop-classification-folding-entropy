/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.CutCount
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Generating functions of strings and minimal blocks -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {B : ℕ} {x : ℝ}
  (R : α → α → Prop) [DecidableRel R]

/-- Total weight by defect for a family of finite sets. -/
def series (A : ℕ → Finset (Strings α)) (x : ℝ) : ℝ :=
  ∑' j, ((A j).card : ℝ) * x^j

theorem remainder_bound (m : ℕ) (hx : 0 < x) (hq : Fintype.card α * x < 1) :
    Summable (fun j => ((optimal R m j).card : ℝ)*x^j) ∧
    series (optimal R m) x ≤ (pairingD R : ℝ)^m / (1-Fintype.card α*x)^(2*m+2) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (2*m+1)
    (show ‖(Fintype.card α : ℝ)*x‖ < 1 by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact hq)
    ).mul_right ((pairingD R : ℝ)^m)
  have hb (j : ℕ) : ((optimal R m j).card : ℝ)*x^j ≤
      ((j+(2*m+1)).choose (2*m+1) : ℝ) * (Fintype.card α*x)^j * (pairingD R : ℝ)^m := by
    have hle := Nat.cast_le (α := ℝ) |>.mpr (optimal_bound R m j)
    rw [slots,show 2*m+2+j-1 = j+(2*m+1) by omega,Nat.choose_symm_add] at hle
    push_cast at hle
    refine (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ x^j)).trans ?_
    rw [mul_pow]
    exact le_of_eq (by ring)
  have hs := Summable.of_nonneg_of_le (fun j => by positivity) hb h.summable
  refine ⟨hs,?_⟩
  have hle := hs.tsum_le_tsum hb h.summable
  rw [h.tsum_eq] at hle
  simpa only [series,one_div,div_eq_mul_inv,one_mul,mul_one,mul_comm] using hle

theorem block_summable (hb : 0 < B) (hx : 0 < x) (hq : Fintype.card α*x < 1) :
    Summable (fun j => ((blocks R B j).card : ℝ)*x^j) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (remainder_bound R B hx hq).1
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (blocks_sub R hb j))
    (by positivity)

/-- One Cauchy product for the first minimal cut. -/
theorem series_cut (hb : 0 < B) (m : ℕ) (hx : 0 < x) (hq : Fintype.card α*x < 1) :
    series (optimal R (m+B)) x ≤ series (blocks R B) x * series (optimal R m) x := by
  have hn (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (g : Summable f) : Summable (fun j => ‖f j‖) := by
    convert g using 1
    funext j
    exact (Real.norm_eq_abs _).trans (abs_of_nonneg (hf j))
  have h := hasSum_sum_range_mul_of_summable_norm (hn _ (fun j => by positivity) (block_summable R hb hx hq))
    (hn _ (fun j => by positivity) (remainder_bound R m hx hq).1)
  unfold series
  rw [← h.tsum_eq]
  refine Summable.tsum_le_tsum (fun j => ?_) (remainder_bound R (m+B) hx hq).1 h.summable
  have g := Nat.cast_le (α := ℝ) |>.mpr (cut_bound R hb m j)
  push_cast at g
  refine (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ x^j)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have e : x^j = x^i * x^(j-i) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [e]
  exact le_of_eq (by ring)

/-- Lemma 2, weighted inequality for k blocks of size B and a remainder of size r. -/
theorem minimal_cut_series (k r : ℕ) (hr : r < B) (hx : 0 < x) (hq : Fintype.card α*x < 1) :
    series (optimal R (k*B+r)) x ≤
      series (blocks R B) x ^ k * ((pairingD R : ℝ)^r / (1-Fintype.card α*x)^(2*r+2)) := by
  induction k with
  | zero => simpa using (remainder_bound R r hx hq).2
  | succ k ih =>
    rw [show (k+1)*B+r = k*B+r+B by ring,pow_succ',mul_assoc]
    refine (series_cut R (by omega : 0 < B) (k*B+r) hx hq).trans ?_
    exact mul_le_mul_of_nonneg_left ih (tsum_nonneg fun _ => by positivity)

end PolymerFolding
