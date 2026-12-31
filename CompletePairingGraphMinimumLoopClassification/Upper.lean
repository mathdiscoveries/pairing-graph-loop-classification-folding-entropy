/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Weighted
public import CompletePairingGraphMinimumLoopClassification.Positive

/-! # Loop-one upper estimate with explicit quadratic error -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R] {l : ℕ}

theorem weighted_log (hne : ∃ x y, R x y) (hl : 0 < l) (m s : ℕ) (hs : l ≤ s)
    {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    log (N_fold R l m s) ≤ m * (log (pairingD R) - 2*log x) +
      s * (log (Fintype.card α) - 2*log (1-x)) := by
  have hn := count_pos (m := m) hne hs
  have hd := edges_pos hne
  have hq : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  have hp := sub_pos.mpr hu
  have h := log_le_log (by positivity) (weighted_count R hl m s hx hu)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast at h
  linarith

theorem weighted_rate (hne : ∃ x y, R x y) (hl : 0 < l)
    {x t : ℝ} (hx : 0 < x) (hu : x < 1) (ht : 0 < t) :
    G_fold R l t ≤ log (pairingD R) - 2*log x +
      t * (log (Fintype.card α) - 2*log (1-x)) := by
  have hf : Tendsto (fun m : ℕ => (⌊t*m⌋₊ : ℝ) / m) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto (limit_sup hne l ht).1 ((hf.mul_const _).const_add _)
  filter_upwards [eventually_ge_atTop (max 1 ⌈(l:ℝ)/t⌉₊)] with m hm
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine (mul_le_mul_of_nonneg_left (weighted_log hne hl m _ (floor_room ht hm) hx hu)
    (inv_nonneg.mpr hm0.le)).trans_eq ?_
  field_simp
  <;> ring

/-- The loop-one upper estimate holds also for longer loops by the same encoding. -/
theorem loop_one_upper (hne : ∃ x y, R x y) (hl : 0 < l) {t : ℝ} (ht : 0 < t) :
    G_fold R l t ≤ log (pairingD R) +
      2*t*log (Real.sqrt (Fintype.card α) * exp 1 / t) + 2*t^2 := by
  have hq : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  have hu : 1/(1+t) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  refine (weighted_rate hne hl (by positivity) hu ht).trans ?_
  rw [show 1-1/(1+t) = t/(1+t) by field_simp <;> ring,
    log_div (by positivity) (by positivity),log_one,log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp,
    log_sqrt (by positivity)]
  have hb := Real.log_le_sub_one_of_pos (show 0 < 1+t by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hb ht.le]

end PolymerFolding
