/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Terminal
public import CompletePairingGraphMinimumLoopClassification.Net

/-! # The exact quadratic asymptotic of the two-defect count -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

namespace Shift

open Finset

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem F_zero (hs : ∀ i j, R i j → R j i) :
    F R 0 + cost R 0 = 0 := by
  have e (x y : α) : Align R [x] [y] 1 ↔ R x y := by
    simpa [Align.nil] using (full_step (R := R) (x := x) (y := y) (u := []) (v := [])
      (B := 0) rfl rfl)
  rw [F,cost,J_zero hs,pow_zero,div_one,← sum_add_distrib]
  refine sum_eq_zero fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun y _ => ?_
  have f : R y x ↔ R x y := ⟨hs _ _,hs _ _⟩
  have h : Align R [x] [y] 0 := .left x (.right y .nil)
  have g (z : α) : Align R [] [z] 0 := .right z .nil
  rw [levels,sum_singleton,N_apply]
  by_cases p : R x y <;> norm_num [net,bit,left,loose,e,f,h,g,p]

theorem net_formula (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y) (B : ℕ) :
    F R B / (pairingD R : ℝ)^B + (∑ c ∈ range (B+1), cost R c) =
      4*pairingB R^2*B*(B-1 : ℝ) + 2*B*r₂ R := by
  induction B with
  | zero => simpa using F_zero hs
  | succ B ih =>
    have hD : 0 < (pairingD R : ℝ) := by exact_mod_cast edges_pos hne
    have e : F R (B+1) / (pairingD R : ℝ)^(B+1) + cost R (B+1) =
        F R B / (pairingD R : ℝ)^B + 2*(r₂ R + B*4*pairingB R^2) := by
      rw [cost,← add_div,F_step hs hne,add_div,mul_div_cancel_right₀ _ (by positivity),pow_succ]
      field_simp
    rw [sum_range_succ]
    push_cast
    linarith

end Shift

open Shift
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

/-- Exact identity separating the triangular and terminal corrections. -/
theorem defect_formula (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    {B : ℕ} (hb : 0 < B) :
    ((blocks R B 2).card : ℝ) / (pairingD R : ℝ)^B -
      (8*pairingB R^2*B^2 + kappa R*B) =
      (∑ x, ∑ y, J R B x y) / (pairingD R : ℝ)^B -
      ((∑ c ∈ Finset.range (B+1), cost R c) - B*pairingS R) := by
  have hD : 0 < (pairingD R : ℝ)^B := by have := edges_pos hne; positivity
  rw [two_defect hs hne hb,balanced_sum hs hb,add_div,mul_div_cancel_right₀ _ hD.ne',
    add_div,kappa]
  linarith [net_formula hs hne B]

/-- Lemma 3(2) with a uniform constant for all positive integer B. -/
theorem quadratic_count (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) :
    ∃ C : ℝ, ∀ B : ℕ, 0 < B →
      |((blocks R B 2).card : ℝ) / (pairingD R : ℝ)^B -
        (8*pairingB R^2*B^2 + kappa R*B)| ≤ C := by
  obtain ⟨a,ha⟩ := terminal_bound hs hne hrank
  obtain ⟨b,hb⟩ := cost_bound hs hne hrank
  refine ⟨a+b,fun B h => ?_⟩
  rw [defect_formula hs hne h]
  have h₁ := ha B
  have h₂ := hb B
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end PolymerFolding
