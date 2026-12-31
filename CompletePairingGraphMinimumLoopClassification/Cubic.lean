/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.BranchPressure
public import CompletePairingGraphMinimumLoopClassification.CubicTilt
public import CompletePairingGraphMinimumLoopClassification.Sharp

/-! # The lower estimate at minimum loop three -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

set_option maxHeartbeats 600000 in
theorem three_lower (hq : 2 ≤ Fintype.card α) (hs : ∀ i j, R i j → R j i)
    (hne : ∃ x y, R x y) (hr : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
    log (pairingD R) + t*log (4*pairingB R*exp 1/t) +
      2*(Fintype.card α/(4*pairingB R))^(3/2:ℝ)*t^(3/2:ℝ) +
      c3Const R*t^2 ≤ G_fold R 3 t + K*t^(9/4:ℝ) := by
  obtain ⟨x,hx,h⟩ := vanishing_weight hq hs hne hb (by decide : 0 < 3)
  obtain ⟨C,hc,hC⟩ := branch_pressure hq hs hne hr hb
  obtain ⟨M,hm,hM⟩ := weight_scale hne hb (by decide : 2 ≤ 3)
  let b := 4*pairingB R
  let q : ℝ := Fintype.card α
  let a := √(q/b)
  have hq0 : 0 < q := by unfold q;exact_mod_cast (show 0 < Fintype.card α by omega)
  have hb' : 0 < b := by unfold b;positivity
  have ha : 0 < a := by unfold a;positivity
  let Z := |kappa R| *(M+1/b)/b
  have hz0 : 0 ≤ Z := by unfold Z;positivity
  let H := 3*a^3*Z+Z^2+2*(3*a^3+Z)^3
  have hh : 0 ≤ H := by unfold H;positivity
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz := (h0.sqrt.const_mul (3*a^3+Z)).eventually
    (gt_mem_nhds (show (3*a^3+Z)*√0 < 1/2 by norm_num))
  refine ⟨C*M^(9/4:ℝ)+H,?_⟩
  filter_upwards [hx.eventually hC,hz,self_mem_nhdsWithin,
    h0.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with t p z ht hu
  change 0 < t at ht
  change t < 1/2 at hu
  obtain ⟨htx,_,g,hf⟩ := h t ht
  have f := p 3 le_rfl (by decide) _ hf
  have m := hM t _ ht hu htx (g (2*t) (by positivity))
  have s : |kappa R*(x t+(√t)^2/b)/b| ≤ Z*(√t)^2 := by
    rw [sq_sqrt ht.le,abs_div,abs_mul,abs_of_pos hb',abs_of_pos (show 0 < x t + t/b by positivity)]
    calc
      _ ≤ |kappa R| *(M*t+t/b)/b := by gcongr
      _ = _ := by unfold Z;ring
  have r := cubic_tilt (sqrt_pos_of_pos ht) (by nlinarith [sq_sqrt ht.le]) ha hq0 htx hb'
    (by unfold a;rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hb'.ne']) hz0 s (le_of_lt z)
  rw [sq_sqrt ht.le] at r
  have u := mul_le_mul_of_nonneg_left (rpow_le_rpow htx.le m (by norm_num : (0:ℝ) ≤ 9/4)) hc
  rw [mul_rpow hm.le ht.le] at u
  have e := mul_le_mul_of_nonneg_left (fifth_error ht (by linarith)) hh
  have he : c3Const R = kappa R/b^2-9/2*a^6 := by
    unfold c3Const cStemConst a q b
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,sq_sqrt (by positivity)];ring
  rw [he,show (3/2:ℝ) = (↑(3:ℕ):ℝ)/2 by norm_num,rpow_div_two_eq_sqrt _ (by positivity),
    rpow_div_two_eq_sqrt _ ht.le,rpow_natCast,rpow_natCast]
  dsimp only [H,a,q,b] at r e ⊢
  linarith only [f,r,u,e]

end PolymerFolding
