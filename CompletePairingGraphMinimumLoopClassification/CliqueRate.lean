/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.CliqueCount
public import CompletePairingGraphMinimumLoopClassification.Binomial
public import CompletePairingGraphMinimumLoopClassification.BlowUp

/-! # Exponential bounds for complete and clique relations -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R] {S : Finset α}

/-- Complete pairing saturates the alphabet bound as soon as the loop fits. -/
theorem complete_rate (hne : ∃ x y, R x y) (h : ∀ x y, R x y) (l : ℕ) {t : ℝ} (ht : 0 < t) :
    G_fold R l t = (2+t) * log (Fintype.card α) := by
  have he : pairingD R = Fintype.card α ^ 2 := by simp [pairingD, degree, h, sq]
  apply tendsto_nhds_unique (limit_sup hne l ht).1
  apply ((normalized_length ht).mul_const (log (Fintype.card α))).congr'
  filter_upwards [eventually_ge_atTop (max 1 ⌈(l : ℝ)/t⌉₊)] with m hm
  have hc := nested_count (R := R) (floor_room ht hm) m
  rw [he, ← pow_mul, ← pow_add] at hc
  rw [le_antisymm (count_top R _ _ _) hc, Nat.cast_pow,log_pow]
  ring

theorem clique_rate_lower (hne : ∃ x y, R x y) (hS : S.Nonempty)
    (hproper : S ≠ Finset.univ) (hR : ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S)
    (l : ℕ) {t : ℝ} (ht : 0 < t) :
    binRate S.card ((Fintype.card α:ℝ)-S.card) 2 t ≤ G_fold R l t := by
  let j (m : ℕ) := 2*m+l
  let d (m : ℕ) := ⌊t*m⌋₊-l
  let c := Fintype.card α - S.card
  have hc : 0 < c := Nat.sub_pos_of_lt (lt_of_le_of_ne S.card_le_univ fun e =>
    hproper (Finset.eq_univ_of_card S e))
  have hroom := (tendsto_nat_floor_mul_atTop t ht).eventually (eventually_gt_atTop l)
  have hj : Tendsto (fun m : ℕ => (j m : ℝ) / m) atTop (𝓝 2) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (l : ℝ)).const_add 2
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    unfold j
    push_cast
    field_simp
  have hn : Tendsto (fun m : ℕ => ((j m+d m : ℕ):ℝ) / m) atTop (𝓝 (2+t)) := by
    apply (normalized_length ht).congr'
    filter_upwards [hroom] with m hm
    change l < ⌊t*m⌋₊ at hm
    rw [show j m+d m = 2*m+⌊t*m⌋₊ by unfold j d; omega]
  have hd : Tendsto (fun m : ℕ => (d m : ℝ) / m) atTop (𝓝 t) := by
    simpa only [Nat.cast_add,add_div,add_sub_cancel_left] using hn.sub hj
  have h := ((bin_cont S.card c).continuousAt.tendsto.comp (hj.prodMk_nhds hd)).sub
    (bin_error (by positivity) hn)
  unfold c at h
  rw [sub_zero,Nat.cast_sub S.card_le_univ] at h
  apply le_of_tendsto_of_tendsto h (limit_sup hne l ht).1
  filter_upwards [hroom, eventually_gt_atTop 0] with m hm hm0
  change l < ⌊t*m⌋₊ at hm
  have hl := clique_lower (m := m) hR hm.le
  rw [show 2*m+⌊t*m⌋₊ = j m + d m by unfold j d; omega] at hl
  have hb := bin_lower (j := j m) (d := d m) (by unfold j; omega) (by unfold d; omega)
    hm0 (Finset.card_pos.mpr hS) hc hl
  unfold c at hb
  rw [Nat.cast_sub S.card_le_univ, ← Nat.cast_add] at hb
  exact hb

theorem clique_rate_upper (hne : ∃ x y, R x y) (hS : S.Nonempty)
    (hR : ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S) (l : ℕ) {t : ℝ} (ht : 0 < t)
    {z : ℝ} (hz : 1 ≤ z) :
    G_fold R l t ≤ (2+t) * log (S.card*z + ((Fintype.card α:ℝ)-S.card)) - 2*log z := by
  apply le_of_tendsto_of_tendsto (limit_sup hne l ht).1
    (((normalized_length ht).mul_const _).sub_const _)
  filter_upwards [eventually_ge_atTop (max 1 ⌈(l : ℝ)/t⌉₊)] with m hm
  have hN := count_pos (m := m) hne (floor_room ht hm)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hz0 : 0 < z := by linarith
  have h := log_le_log (by positivity) (clique_upper hR l m ⌊t*m⌋₊ hz)
  rw [log_mul (by positivity) (by positivity),log_pow, log_pow] at h
  push_cast at h ⊢
  field_simp
  rw [mul_comm t (m:ℝ)] at h
  linarith

/-- Beyond the saturation threshold we can spend the extra gap budget on
arbitrary suffixes. -/
theorem free_suffix (hne : ∃ x y, R x y) (l : ℕ) {x t : ℝ} (hx : 0 < x) (ht : x ≤ t) :
    G_fold R l x + (t-x)*log (Fintype.card α) ≤ G_fold R l t := by
  have h := hx.trans_le ht
  have hx' : Tendsto (fun m : ℕ => (⌊x*m⌋₊:ℝ)/m) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop hx.le).comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun m : ℕ => (⌊t*m⌋₊:ℝ)/m) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop h.le).comp tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto ((limit_sup hne l hx).1.add ((ht'.sub hx').mul_const _))
    (limit_sup hne l h).1
  filter_upwards [eventually_ge_atTop (max 1 ⌈(l:ℝ)/x⌉₊)] with m hm
  let s := ⌊t*m⌋₊-⌊x*m⌋₊
  have hs : ⌊x*m⌋₊ ≤ ⌊t*m⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right ht (by positivity))
  have hq : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  have he : Fintype.card α ^ s ≤ N_fold R l 0 s := by
    change _ ≤ Nat.card (Accepted R l 0 (2*0+s))
    rw [Nat.mul_zero,Nat.zero_add]
    let F (w : Fin s → α) : Accepted R l 0 s := ⟨w,∅, by simp [IsFold]⟩
    have hi : Function.Injective F := fun _ _ e => congrArg Subtype.val e
    have e := Nat.card_le_card_of_injective F hi
    rw [Nat.card_eq_fintype_card (α := Fin s → α), Fintype.card_fun,Fintype.card_fin] at e
    exact e
  have hn := (Nat.mul_le_mul_left (N_fold R l m ⌊x*m⌋₊) he).trans (append_count R l m _ 0 s)
  rw [Nat.add_zero, Nat.add_sub_of_le hs] at hn
  have hN := count_pos (m := m) hne (floor_room hx hm)
  have he' := log_le_log (show 0 < (N_fold R l m ⌊x*m⌋₊:ℝ) * (Fintype.card α:ℝ)^s by positivity)
    (show (N_fold R l m ⌊x*m⌋₊:ℝ) * (Fintype.card α:ℝ)^s ≤ N_fold R l m ⌊t*m⌋₊
      by exact_mod_cast hn)
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_sub hs] at he'
  convert mul_le_mul_of_nonneg_left he' (inv_nonneg.mpr (Nat.cast_nonneg m)) using 1
  ring

end PolymerFolding
