/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Series

/-! # A uniform estimate for the discarded coefficients -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {B : ℕ} {x : ℝ}

theorem slots_pow {n : ℕ} (hn : 0 < n) (j : ℕ) :
    slots n j ≤ n^j := by
  induction j with
  | zero => simp [slots]
  | succ j ih =>
    have e := Nat.add_one_mul_choose_eq (n+j-1) j
    rw [show n+j-1+1 = n+j by omega] at e
    rw [slots,show n+(j+1)-1 = n+j by omega]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [← e,pow_succ]
    have h : n+j ≤ n*(j+1) := by nlinarith
    exact (Nat.mul_le_mul h ih).trans (le_of_eq (by simp only [Nat.succ_eq_add_one]; ring))

/-- Corollary 4 before the logarithm. The bound works for any truncation
order n, in particular for the cubic tail starting at n = 3. -/
theorem block_tail (R : α → α → Prop) [DecidableRel R] (hb : 0 < B)
    (hx : 0 < x) (hs : (Fintype.card α : ℝ)*B*x ≤ 1/4) (n : ℕ) :
    let e := series (blocks R B) x - ∑ j ∈ Finset.range n, ((blocks R B j).card : ℝ)*x^j
    0 ≤ e ∧ e ≤ 2 * (pairingD R : ℝ)^B * (2 * B * Fintype.card α * x)^n := by
  let t : ℝ := 2 * B * Fintype.card α * x
  let d : ℝ := (pairingD R : ℝ)^B
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ 1/2 := by unfold t; linarith
  have hq : Fintype.card α*x < 1 := by
    have hB : (1:ℝ) ≤ B := by exact_mod_cast hb
    nlinarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ (Fintype.card α:ℝ)*x by positivity)]
  have h := block_summable R hb hx hq
  have hg := (hasSum_geometric_of_lt_one ht (by linarith)).mul_right (t^n*d)
  have hd : 0 ≤ d := by unfold d; positivity
  dsimp only [series]
  rw [← h.sum_add_tsum_nat_add n,add_sub_cancel_left]
  refine ⟨tsum_nonneg fun _ => by positivity,?_⟩
  have hbnd (j : ℕ) : ((blocks R B (j+n)).card : ℝ) * x^(j+n) ≤ t^j * (t^n*d) := by
    have hh := (blocks_bound R B (j+n)).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (slots_pow (by omega : 0 < 2*B) (j+n))))
    have h' := Nat.cast_le (α := ℝ) |>.mpr hh
    push_cast at h'
    refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ x^(j+n))).trans ?_
    rw [← mul_assoc (t^j),← pow_add]
    unfold t d
    simp only [mul_pow]
    exact le_of_eq (by ring)
  have H := Summable.of_nonneg_of_le (fun j => by positivity) hbnd hg.summable
  refine (H.tsum_le_tsum hbnd hg.summable).trans ?_
  rw [hg.tsum_eq]
  have hi : (1-t)⁻¹ ≤ 2 := by rw [inv_eq_one_div,div_le_iff₀ (by linarith)]; linarith
  exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ t^n*d)).trans
    (le_of_eq (by change 2*(t^n*d) = 2*d*t^n; ring))

end PolymerFolding
