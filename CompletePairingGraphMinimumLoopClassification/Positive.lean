/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Sparse
public import CompletePairingGraphMinimumLoopClassification.BlowUp
public import CompletePairingGraphMinimumLoopClassification.Rate

/-! # The right limit at every positive minimum loop -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R] {l : ℕ}

theorem sparse_log (hne : ∃ x y, R x y) (hl : 0 < l) (m s : ℕ) (hs : l ≤ s)
    {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    log (N_fold R l m s) ≤ m * log (pairingD R) +
      s * (log (Fintype.card α) - 2*log x) + (↑(2*m+s:ℕ):ℝ) * (2*log (1+x)) := by
  have hn := count_pos (m := m) hne hs
  have hd := edges_pos hne
  have hq : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  have hb : (N_fold R l m s:ℝ) * (x^s)^2 ≤
      (((1+x)^(2*m+s))^2) * ((pairingD R:ℝ)^m * (Fintype.card α:ℝ)^s) := by
    have h : (N_fold R l m s:ℝ) ≤ ((choices (2*m+s) s).card:ℝ)^2 *
        ((pairingD R:ℝ)^m * (Fintype.card α:ℝ)^s) := by exact_mod_cast sparse_bound R hl m s
    apply (mul_le_mul_of_nonneg_right h (sq_nonneg (x^s))).trans
    rw [mul_right_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (choices_bound _ _ hx hu) 2) (by positivity)
  have h := log_le_log (by positivity) hb
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast at h ⊢
  linarith

theorem sparse_rate (hne : ∃ x y, R x y) (hl : 0 < l)
    {x t : ℝ} (hx : 0 < x) (hu : x ≤ 1) (ht : 0 < t) :
    G_fold R l t ≤ log (pairingD R) + t * (log (Fintype.card α) - 2*log x) +
      (2+t) * (2*log (1+x)) := by
  have hf : Tendsto (fun m : ℕ => (⌊t*m⌋₊ : ℝ) / m) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto (limit_sup hne l ht).1
    (((hf.mul_const _).const_add _).add ((normalized_length ht).mul_const _))
  filter_upwards [eventually_ge_atTop (max 1 ⌈(l:ℝ)/t⌉₊)] with m hm
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine (mul_le_mul_of_nonneg_left (sparse_log hne hl m _ (floor_room ht hm) hx hu)
    (inv_nonneg.mpr hm0.le)).trans_eq ?_
  field_simp
  <;> ring

/-- The upper bound holds for every fixed marker weight in (0,1].
We send the gap density to zero first, then the weight. -/
theorem positive_loop_limit (hq : 2 ≤ Fintype.card α)
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (hl : 0 < l) :
    Tendsto (G_fold R l) (𝓝[>] 0) (𝓝 (log (pairingD R))) := by
  obtain ⟨g,hg,ht⟩ := (rate_properties hq R hsym hne l).2.2.2.2.2
  suffices g ≤ log (pairingD R) by rwa [← le_antisymm this hg.1]
  have h (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) :
      g ≤ log (pairingD R) + 2 * (2 * log (1+x)) := by
    have h' : Tendsto (fun t : ℝ => log (pairingD R) +
        t * (log (Fintype.card α) - 2*log x) + (2+t)*(2*log (1+x)))
        (𝓝[>] 0) (𝓝 (log (pairingD R) + 2*(2*log (1+x)))) := by
      simpa using (show Continuous (fun t : ℝ => log (pairingD R) +
        t * (log (Fintype.card α) - 2*log x) + (2+t)*(2*log (1+x))) by
        fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    exact le_of_tendsto_of_tendsto ht h' (eventually_mem_nhdsWithin.mono fun t ht' =>
      sparse_rate hne hl hx hu ht')
  have he : Tendsto (fun x : ℝ => log (pairingD R) + 2*(2*log (1+x)))
      (𝓝[>] 0) (𝓝 (log (pairingD R))) := by
    have he' : ContinuousAt (fun x : ℝ => log (pairingD R) + 2*(2*log (1+x))) 0 := by
      fun_prop (disch := norm_num)
    simpa using he'.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hu
  exact h x hx (le_of_lt hu)

end PolymerFolding
