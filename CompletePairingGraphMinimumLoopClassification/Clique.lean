/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.CliqueRate
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Threshold and third-order expansion for a proper clique -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

theorem clique_data {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
    {S : Finset α} (hS : S.Nonempty) (hR : ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S) :
    pairingD R = S.card ^ 2 ∧ 2 * pairingB R = (Fintype.card α:ℝ) - S.card := by
  have hd (x : α) : degree R x = if x ∈ S then S.card else 0 := by
    by_cases hx : x ∈ S <;> simp [degree,hR,hx]
  have hD : pairingD R = S.card ^ 2 := by
    simp [pairingD, hd, ← Finset.sum_filter, sq]
  refine ⟨hD,?_⟩
  have he (x : α) : (degree R x:ℝ) * (Fintype.card α - (degree R x:ℝ)) =
      if x ∈ S then (S.card:ℝ) * (Fintype.card α - (S.card:ℝ)) else 0 := by
    by_cases hx : x ∈ S <;> simp [hd,hx]
  have hk : 0 < S.card := Finset.card_pos.mpr hS
  unfold pairingB
  simp only [he,hD,← Finset.sum_filter,Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_pow]
  field_simp

theorem tilt_identity {k c t : ℝ} (hk : 0 < k) (hc : 0 < c) (ht : 0 < t) :
    (2+t) * log (k*(2*c/(k*t))+c) - 2*log (2*c/(k*t)) = binRate k c 2 t := by
  rw [show k*(2*c/(k*t))+c = (2+t)*c/t by field_simp, binRate,
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  ring

theorem clique_formula {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
    (hne : ∃ x y, R x y) {S : Finset α} (hS : S.Nonempty) (hproper : S ≠ Finset.univ)
    (hR : ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S) (l : ℕ) {t : ℝ} (ht : 0 < t) :
    let k := (S.card:ℝ)
    let q := (Fintype.card α:ℝ)
    G_fold R l t = if t < 2*(q-k)/k then binRate k (q-k) 2 t else (2+t)*log q := by
  intro k q
  have hk : 0 < k := by unfold k; exact_mod_cast Finset.card_pos.mpr hS
  have hc : 0 < q-k := sub_pos.mpr (by unfold q k; exact_mod_cast
    (lt_of_le_of_ne S.card_le_univ fun e => hproper (Finset.eq_univ_of_card S e)))
  let x := 2*(q-k)/k
  have hx : 0 < x := by unfold x; positivity
  split
  · rename_i h
    have hz : 1 ≤ 2*(q-k)/(k*t) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [(lt_div_iff₀ hk).mp h]
    exact le_antisymm ((clique_rate_upper hne hS hR l ht hz).trans_eq
      (tilt_identity hk hc ht)) (clique_rate_lower hne hS hproper hR l ht)
  rename_i h
  have he : binRate k (q-k) 2 x = (2+x)*log q := by
    rw [← tilt_identity hk hc hx, show 2*(q-k)/(k*x) = 1 by
      rw [div_eq_iff (by positivity)]
      unfold x
      field_simp]
    simp
  have hb : binRate k (q-k) 2 x ≤ G_fold R l x := clique_rate_lower hne hS hproper hR l hx
  rw [he] at hb
  have hu : G_fold R l x + (t-x)*log q ≤ G_fold R l t := free_suffix hne l hx (le_of_not_gt h)
  exact le_antisymm (limit_sup hne l ht).2.2.2 (by linarith)

theorem log_remainder {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    |(2+t)*log (1+t/2) - t - t^2/4 + t^3/24| ≤ t^4 := by
  have hh : |-(t/2)| < 1 := by rw [abs_neg,abs_of_pos (by positivity)]; linarith
  have h := abs_log_sub_add_sum_range_le hh 3
  rw [abs_neg,abs_of_pos (show 0 < t/2 by positivity),sub_neg_eq_add] at h
  norm_num [Finset.sum_range_succ] at h
  have h' := h.trans (show (t/2)^4/(1-t/2) ≤ t^4/8 by
    rw [div_le_iff₀ (by linarith : 0 < 1-t/2)]
    nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ t^4 by positivity)])
  rw [abs_le] at h' ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h'.1 (show 0 ≤ 2+t by linarith),
    mul_le_mul_of_nonneg_left h'.2 (show 0 ≤ 2+t by linarith),
    mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ t^4 by positivity)]

/-- Part 2, Class II. The proper clique size fixes D and b, the exact rate
on both sides of the threshold, the right limit and the cubic expansion. -/
theorem clique_rate.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (S : Finset α) (hS : S.Nonempty) (hproper : S ≠ Finset.univ)
    (hR : ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S) :
    let k : ℝ := S.card
    let q : ℝ := Fintype.card α
    1 ≤ S.card ∧ S.card < Fintype.card α ∧ pairingD R = S.card ^ 2 ∧
    Real.sqrt (pairingD R) = k ∧ 2 * pairingB R = q - k ∧
    ∀ l, (∀ t : ℝ, 0 < t → G_fold R l t =
      if t < 2 * (q - k) / k then
        2 * Real.log k + t * Real.log (q - k) + (2 + t) * Real.log (2 + t) -
          2 * Real.log 2 - t * Real.log t
      else (2 + t) * Real.log q) ∧
      Tendsto (G_fold R l) (𝓝[>] 0) (𝓝 (Real.log (pairingD R))) ∧
      (fun t => G_fold R l t - (Real.log (pairingD R) +
        t * Real.log (4 * pairingB R * Real.exp 1 / t) + t ^ 2 / 4 - t ^ 3 / 24))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 4) := by
  clear hq hsym
  intro k q
  have hk₀ := Finset.card_pos.mpr hS
  have hk₁ := lt_of_le_of_ne S.card_le_univ fun e => hproper (Finset.eq_univ_of_card S e)
  have hk : 0 < k := by unfold k; exact_mod_cast hk₀
  have hc : 0 < q-k := sub_pos.mpr (by unfold q k; exact_mod_cast hk₁)
  obtain ⟨hd,hb⟩ := clique_data hS hR
  refine ⟨hk₀,hk₁,hd,by rw [hd, Nat.cast_pow,sqrt_sq hk.le],hb,?_⟩
  intro l
  have hf : G_fold R l =ᶠ[𝓝[>] (0:ℝ)] fun t => binRate k (q-k) 2 t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show 0 < 2*(q-k)/k by positivity))] with t ht hu
    exact (clique_formula hne hS hproper hR l ht).trans (if_pos hu)
  refine ⟨fun t ht => clique_formula hne hS hproper hR l ht,?_,?_⟩
  · have h : Tendsto (fun t : ℝ => binRate k (q-k) 2 t) (𝓝[>] 0) (𝓝 (binRate k (q-k) 2 0)) :=
      ((bin_cont k (q-k)).continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)))
    rw [hd,Nat.cast_pow,log_pow]
    simpa [binRate,k] using h.congr' hf.symm
  refine Asymptotics.isBigO_iff.mpr ⟨1,?_⟩
  filter_upwards [hf,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t he ht hu
  change 0 < t at ht
  have e : 4 * pairingB R = 2*(q-k) := by unfold q k; linarith
  have ha : log (pairingD R) = 2*log k := by rw [hd,Nat.cast_pow,log_pow]; norm_num [k]
  rw [he, ha, e, one_mul, norm_of_nonneg (show 0 ≤ t^4 by positivity),Real.norm_eq_abs]
  convert log_remainder ht hu using 2
  rw [binRate,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,show 1+t/2 = (2+t)/2 by ring,
    log_div (by positivity) (by positivity)]
  ring

end PolymerFolding
