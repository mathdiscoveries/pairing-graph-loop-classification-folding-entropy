/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Cover
public import CompletePairingGraphMinimumLoopClassification.Limit

/-! # The entropy bound from a tree supersolution -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {x z d t X o H W : ℝ} {l B : ℕ}

/-- Pass from a uniform weighted count to the entropy per pair. -/
theorem weighted_limit (hne : ∃ x y, R x y) (ht : 0 < t)
    (hx : 0 < x) (hz : 0 < z)
    (hb : ∀ m s, (N_fold R l m s : ℝ) * (z^m*x^s) ≤ W) :
    G_fold R l t ≤ -log z - t * log x := by
  have hf : Tendsto (fun m : ℕ => (⌊t*m⌋₊ : ℝ) / m) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
  have g := ((tendsto_const_div_atTop_nhds_zero_nat (log W)).sub_const (log z)).sub
    (hf.mul_const (log x))
  rw [zero_sub] at g
  apply le_of_tendsto_of_tendsto (limit_sup hne l ht).1 g
  filter_upwards [eventually_ge_atTop (max 1 ⌈(l:ℝ)/t⌉₊)] with m hm
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn := count_pos (m := m) hne (floor_room ht hm)
  have le := log_le_log (by positivity) (hb m ⌊t*m⌋₊)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at le
  field_simp
  rw [mul_comm t] at le
  linarith

/-- Lemma 5 and the weight inequality in the range used for entropy.
Only finite stages are needed for a fixed number of pairs. -/
theorem tree_rate (hne : ∃ x y, R x y) (ht : 0 < t)
    (hx : 0 < x) (hq : Fintype.card α*x < 1) (hz : x^2 ≤ z)
    (ho : (1-Fintype.card α*x)⁻¹ ≤ o)
    (hc : Budget (chainWords R z x) X)
    (hu : X*((Fintype.card α*x)^l * o + o*(H*(o*(H*W)))) ≤ H)
    (hw : o + o*(H*W) ≤ W) (hh : 0 ≤ H) (hw0 : 0 ≤ W) :
    G_fold R l t ≤ -log z - t * log x := by
  have hg : Budget (gapWords α x 0) o := (gap_budget _ hx hq).mono (by simpa using ho)
  have hl := (gap_budget l hx hq).mono (mul_le_mul_of_nonneg_left ho (by positivity))
  exact weighted_limit hne ht hx ((sq_pos_of_pos hx).trans_le hz) (fun m s =>
    tree_count hx hz s (level_budget hg hl hc hu hw hh hw0 m).2)

end PolymerFolding
