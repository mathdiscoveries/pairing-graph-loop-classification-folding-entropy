/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.BranchSum
public import CompletePairingGraphMinimumLoopClassification.Cutoff
public import CompletePairingGraphMinimumLoopClassification.StackCost
public import CompletePairingGraphMinimumLoopClassification.TrialGrowth

/-! # A lower bound with explicit dependence on block length -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

set_option maxHeartbeats 1000000 in
theorem branch_lower (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hpos : 0 < pairingB R) :
    ∃ K C P : ℝ, 0 < K ∧ 0 ≤ C ∧ 1 ≤ P ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
    ∀ B : ℕ, P*log (1/x) ≤ B → (B:ℝ)^2*x ≤ 4 → (Fintype.card α : ℝ)*B*x ≤ 1/4 →
    ∀ l : ℕ, l ≤ 4 → ∀ a : ℝ, 2*x^2 ≤ a → a^2=(Fintype.card α*x)^l →
    x+5*B*(K*x+2*a) ≤ 1/2 → ∀ L : ℝ,
    (∀ m s : ℕ, 0 < m → l ≤ s → (N_fold R l m s : ℝ)*x^s ≤ exp (m*L)) →
    log (pairingD R) + 4*pairingB R*x + kappa R*x^2 + 2*a ≤ L +
      (C*x^2/B + 176*(Fintype.card α : ℝ)^3*B^2*x^3 +
       (2*a*(2*x+5*B*(K*x+2*a))+x^4)) := by
  let D : ℝ := pairingD R
  let q : ℝ := Fintype.card α
  have hd1 : 1 ≤ D := by unfold D;exact_mod_cast (show 1 ≤ pairingD R from edges_pos hne)
  have hd : 0 < D := by linarith
  obtain ⟨p,t,_⟩ := stable_contraction (ι := Fin 1) hs hne hr
  obtain ⟨P,hp,hP⟩ := cutoff_exists p t (show 0 ≤ 1-1/D^9 by
    rw [sub_nonneg,div_le_one (by positivity)];exact one_le_pow₀ hd1)
    (by linarith [show 0 < 1/D^9 by positivity])
  obtain ⟨K,C,hk,hc,hC⟩ := trial_growth hs hne hr hpos
  refine ⟨K,C,P,hk,hc,hp,?_⟩
  have id0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h1 := (id0.const_mul (9*K)).eventually (gt_mem_nhds (show 9*K*0 < 1 by simp))
  let J := |kappa R|+C+704*q^3
  have h2 := (id0.const_mul J).eventually
    (gt_mem_nhds (show J*0 < 4*pairingB R by simp;positivity))
  filter_upwards [self_mem_nhdsWithin,h1,h2,
    id0.eventually (gt_mem_nhds (show (0:ℝ) < 1/1000 by norm_num)),
    id0.eventually (gt_mem_nhds (exp_pos (-(log D+1)))),
    id0.eventually (gt_mem_nhds (exp_pos (-1)))] with x hx v w x1 x2 x3
  change 0 < x at hx
  change x < 1/1000 at x1
  change x < exp (-(log D+1)) at x2
  change x < exp (-1) at x3
  have hlog : 1 ≤ log (1/x) := by
    rw [one_div,log_inv];linarith [(log_lt_iff_lt_exp hx).mpr x3]
  intro B hB hb' hq l hl a ha he u L cap
  obtain ⟨r,N,hr',br,bn,g,k,θ⟩ := hP x hx x1.le hlog B hB hb'
  have hb : 0 < B := by omega
  obtain ⟨d,dd,du,y,e⟩ := hC B hb x hx (by linarith) (le_of_lt v) hb' hq (le_of_lt w)
  change D ≤ d at dd
  change log d ≤ log D+K*x at du
  have ha0 : 0 < a := by nlinarith
  let U := K*x+2*a
  have hu : log d ≤ log D+U := by unfold U;linarith
  have result : log d+2*a - (2*a*(2*x+5*B*U)+x^4) ≤ L := by
    by_cases h : L ≤ log D+U
    · have b : 1 ≤ (B:ℝ) := by exact_mod_cast hb
      have hU : 0 ≤ U := by unfold U;positivity
      have u' : U ≤ 1 := by change x+5*B*U ≤ 1/2 at u;nlinarith
      have hz : x ≤ exp (-L) := x2.le.trans (exp_le_exp.mpr (by linarith))
      have hz' : x^2 ≤ exp (-L) := le_trans (by nlinarith : x^2 ≤ x) hz
      have c (m s : ℕ) (h : 0 < m) (j : l ≤ s) :
          (N_fold R l m s : ℝ)*x^s*exp (-L)^m ≤ 1 := by
        apply le_trans (mul_le_mul_of_nonneg_right (cap m s h j) (by positivity))
        rw [← exp_nat_mul,← exp_add,show (m:ℝ)*L+m*(-L)=0 by ring,exp_zero]
      have z := branch_sum hs hne hr hr' hl br bn g hx (by linarith) hz'
        (by linarith only [ha, sq_nonneg x]) he k c (show (pairingD R : ℝ)=D from rfl) dd θ e
      have q := stack_cost hx (by linarith) hd (hd.trans_le dd) hz ha hU
        (by rw [log_inv,log_exp];linarith) hu u k z
      simpa using q
    · have : log d+2*a ≤ log D+U := by unfold U;linarith
      exact (sub_le_self _ (by unfold U;positivity)).trans (by linarith)
  unfold U at result
  linarith

end PolymerFolding
