/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Tilt
public import CompletePairingGraphMinimumLoopClassification.BranchPressure
public import CompletePairingGraphMinimumLoopClassification.StemPressure
public import CompletePairingGraphMinimumLoopClassification.Sharp

/-! # Adding the quartic contribution -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {l : ℕ}

theorem four_lower (hq : 2 ≤ Fintype.card α) (hs : ∀ i j, R i j → R j i)
    (hne : ∃ x y, R x y) (hr : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
    log (pairingD R) + t*log (4*pairingB R*exp 1/t) + c4Const R*t^2 ≤
      G_fold R 4 t + K*t^(9/4:ℝ) := by
  obtain ⟨x,hx,h⟩ := vanishing_weight hq hs hne hb (by decide : 0 < 4)
  obtain ⟨C,hc,hC⟩ := branch_pressure hq hs hne hr hb
  obtain ⟨M,hm,hM⟩ := weight_scale hne hb (by decide : 2 ≤ 4)
  let b := 4*pairingB R
  have hb' : 0 < b := by unfold b; positivity
  let Z := |(kappa R+2*(Fintype.card α : ℝ)^2)| *(M+1/b)/b
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz := (h0.const_mul Z).eventually (gt_mem_nhds (show Z*0 < 1/2 by norm_num))
  refine ⟨C*M^(9/4:ℝ) + 2*Z^2,?_⟩
  filter_upwards [hx.eventually hC,hz,self_mem_nhdsWithin,
    h0.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with t p z ht hu
  change 0 < t at ht
  change t < 1/2 at hu
  obtain ⟨htx,_,g,hf⟩ := h t ht
  have f := p 4 (by decide) le_rfl _ hf
  have a := hM t _ ht hu htx (g (2*t) (by positivity))
  have s : |(kappa R+2*(Fintype.card α : ℝ)^2)*(x t+t/b)/b| ≤ Z*t := by
    rw [abs_div,abs_mul,abs_of_pos hb',abs_of_pos (show 0 < x t + t/b by positivity)]
    calc
      _ ≤ |(kappa R+2*(Fintype.card α : ℝ)^2)| *(M*t+t/b)/b := by gcongr
      _ = _ := by unfold Z;ring
  have r := tilt_lower ht htx hb' s (le_of_lt z)
  have u := mul_le_mul_of_nonneg_left (rpow_le_rpow htx.le a (by norm_num : (0:ℝ) ≤ 9/4)) hc
  rw [mul_rpow hm.le ht.le] at u
  have e : t^3 ≤ t^(9/4:ℝ) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge ht (by linarith) (by norm_num)
  rw [show c4Const R = (kappa R+2*(Fintype.card α : ℝ)^2)/b^2 by unfold c4Const cStemConst b;ring]
  rw [show (4:ℕ)=2*2 from rfl, pow_mul (√(Fintype.card α*x t)),sq_sqrt (by positivity)] at f
  unfold b at r ⊢
  linarith [mul_le_mul_of_nonneg_left e (sq_nonneg Z)]

end PolymerFolding
