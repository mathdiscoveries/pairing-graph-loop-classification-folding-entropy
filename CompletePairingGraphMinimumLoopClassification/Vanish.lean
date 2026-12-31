/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Support
public import CompletePairingGraphMinimumLoopClassification.Stem
public import CompletePairingGraphMinimumLoopClassification.Positive

/-! # Vanishing of the supporting fugacity at small gap density -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R] {l : ℕ}

/-- The one-sided bulge estimate forces the right slope at zero to be infinite. -/
theorem steep (hne : ∃ x y, R x y) (hb : 0 < pairingB R) (l : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ u : ℝ, 0 < u ∧ log (pairingD R) < G_fold R l u + u * log d := by
  let u := min (1/2) (pairingB R*d)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hi : 1 < 2 * pairingB R / u * d := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hu]
    linarith [show u ≤ pairingB R*d from min_le_right _ _]
  have h := Real.log_pos hi
  rw [log_mul (by positivity) hd.ne'] at h
  have he := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu'.le)
    (log_nonpos (by linarith : 0 ≤ 1-u) (by linarith))
  refine ⟨u,hu,?_⟩
  linarith [mul_pos hu h,stem_rate hne hb l hu hu']

/-- A choice of weights tending to zero, with simultaneous finite-size
inequalities for every feasible pair and gap count. -/
theorem vanishing_weight (hq : 2 ≤ Fintype.card α) (hsym : ∀ i j, R i j → R j i)
    (hne : ∃ x y, R x y) (hb : 0 < pairingB R) (hl : 0 < l) :
    ∃ x : ℝ → ℝ, Tendsto x (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ t : ℝ, 0 < t → 0 < x t ∧ x t ≤ 1 ∧
      (∀ u : ℝ, 0 < u → G_fold R l u + u * log (x t) ≤ G_fold R l t + t * log (x t)) ∧
      ∀ m s : ℕ, 0 < m → l ≤ s →
        (N_fold R l m s : ℝ) * (x t)^s ≤ exp (m * (G_fold R l t + t * log (x t))) := by
  choose! x hx using fun t (ht : 0 < t) => supporting_weight hq hsym hne hl ht
  refine ⟨x,tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,?_⟩,hx⟩
  · intro d hd
    filter_upwards [self_mem_nhdsWithin] with t ht using hd.trans (hx t ht).1
  · intro d hd
    obtain ⟨u,hu,hu'⟩ := steep hne hb l hd
    filter_upwards [(positive_loop_limit hq hsym hne hl).eventually (Iio_mem_nhds hu'),
      self_mem_nhdsWithin] with t h ht
    obtain ⟨hp,h1,h2,_⟩ := hx t ht
    by_contra! he
    have hn := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (show 0 < t from ht))
      (log_nonpos hp.le h1)
    change G_fold R l t < G_fold R l u + u * log d at h
    linarith [h2 u hu,mul_le_mul_of_nonneg_left (log_le_log hd he) hu.le]
  · filter_upwards [self_mem_nhdsWithin] with t ht using (hx t ht).1

end PolymerFolding
