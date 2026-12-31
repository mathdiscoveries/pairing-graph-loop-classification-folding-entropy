/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Outer
public import CompletePairingGraphMinimumLoopClassification.Rate
public import CompletePairingGraphMinimumLoopClassification.Binomial

/-! # A greedy one-sided stem lower bound -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

/-- The alphabet factor of the one-sided skip. -/
theorem marked_eq (R : α → α → Prop) [DecidableRel R] (hne : ∃ x y, R x y) :
    (markedCount R : ℝ) = 2 * pairingB R * pairingD R := by
  have he : markedCount R = ∑ x, degree R x * (Fintype.card α - degree R x) := by
    unfold markedCount marked
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [show (Finset.univ.filter (fun p : α × α × α =>
        R p.1 p.2.1 ∧ ¬ R p.1 p.2.2)).card =
        ∑ p : α × α × α, if R p.1 p.2.1 ∧ ¬ R p.1 p.2.2 then (1:ℕ) else 0 by simp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hh : (Finset.univ.filter (fun y => ¬ R x y)).card =
        Fintype.card α - degree R x := by
      rw [degree_card,← Finset.card_compl]
      congr 1
      ext i
      simp
    rw [← hh,Fintype.sum_prod_type,degree,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : R x y <;> simp [hy]
    rw [show (Finset.univ.filter (fun z => ¬ R x z)).card =
        ∑ z, if ¬ R x z then (1:ℕ) else 0 by
      simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) (fun z => ¬ R x z) Finset.univ).symm]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : R x z <;> simp [hz]
  have hd (x : α) : degree R x ≤ Fintype.card α := by
    rw [degree_card]
    exact Finset.card_le_univ _
  have hD : 0 < pairingD R := edges_pos hne
  rw [he,pairingB]
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_sub (hd _)]
  field_simp

/-- Use the two branches of the outer-arc recurrence as Pascal's identity. -/
theorem stem_count (R : α → α → Prop) [DecidableRel R] (hne : ∃ x y, R x y)
    (l m j : ℕ) :
    m.choose j * (markedCount R ^ j * pairingD R ^ (m-j)) ≤ N_fold R l m (l+j) := by
  haveI : Nonempty α := ⟨hne.choose⟩
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simpa using (show 1 ≤ N_fold R l 0 l from count_pos hne (le_refl l))
    | succ j => simp
  | succ m ih =>
    cases j with
    | zero =>
      simpa using (le_trans (Nat.le_mul_of_pos_right (pairingD R ^ (m+1))
        (pow_pos (Fintype.card_pos (α := α)) l)) (nested_count (R := R) (le_refl l) (m+1)))
    | succ j =>
      by_cases hj : m < j
      · rw [Nat.choose_eq_zero_of_lt (by omega : m+1 < j+1)]
        simp
      have h : pairingD R * N_fold R l m (l+(j+1)) + markedCount R * N_fold R l m (l+j) ≤
          N_fold R l (m+1) (l+(j+1)) := by
        unfold N_fold
        rw [show 2*(m+1)+(l+(j+1)) = 2*m+(l+j)+3 by omega,
          show 2*m+(l+(j+1)) = 2*m+(l+j)+1 by omega]
        exact outer_sum (by omega)
      refine le_trans ?_ ((Nat.add_le_add (Nat.mul_le_mul_left _ (ih (j+1)))
        (Nat.mul_le_mul_left _ (ih j))).trans h)
      rw [Nat.choose_succ_succ,Nat.succ_sub_succ_eq_sub]
      rcases (le_of_not_gt hj).eq_or_lt with rfl|hlt
      · simp [pow_succ,mul_comm]
      · rw [show m-j = (m-(j+1))+1 by omega,pow_succ,pow_succ]
        exact le_of_eq (by ring)

/-- One-sided skipped letters already give the entropy of a choice of
positions for the bulges. The constant lacks the other orientation. -/
theorem stem_rate (hne : ∃ x y, R x y) (hb : 0 < pairingB R) (l : ℕ)
    {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    log (pairingD R) + t * log (2 * pairingB R / t) - (1-t)*log (1-t) ≤ G_fold R l t := by
  have hp := edges_pos hne
  have hc : 0 < markedCount R := by
    have : 0 < (markedCount R : ℝ) := by rw [marked_eq R hne]; positivity
    exact_mod_cast this
  let j (m : ℕ) := ⌊t*m⌋₊-l
  let d (m : ℕ) := m-j m
  have hroom := (tendsto_nat_floor_mul_atTop t ht).eventually (eventually_gt_atTop l)
  have hsmall (m : ℕ) (hm : 0 < m) : j m < m := by
    have h : ⌊t*m⌋₊ < m := (Nat.floor_lt (by positivity : 0 ≤ t*m)).mpr
      (by nlinarith [show 0 < (m : ℝ) by exact_mod_cast hm])
    exact lt_of_le_of_lt (Nat.sub_le _ _) h
  have hj : Tendsto (fun m : ℕ => (j m : ℝ) / m) atTop (𝓝 t) := by
    have hf : Tendsto (fun m : ℕ => (⌊t*m⌋₊ : ℝ) / m) atTop (𝓝 t) :=
      (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
    have h := hf.sub (tendsto_const_div_atTop_nhds_zero_nat (l:ℝ))
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hroom] with m hm
    change l < ⌊t*m⌋₊ at hm
    unfold j; rw [← sub_div,Nat.cast_sub hm.le]
  have hn : Tendsto (fun m : ℕ => ((j m + d m : ℕ):ℝ) / m) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [show j m + d m = m from Nat.add_sub_of_le (hsmall m hm).le,div_self (by positivity)]
  have hd : Tendsto (fun m : ℕ => (d m : ℝ) / m) atTop (𝓝 (1-t)) := by
    simpa only [Nat.cast_add,add_div,add_sub_cancel_left] using hn.sub hj
  have h := ((bin_cont (markedCount R) (pairingD R)).continuousAt.tendsto.comp
    (hj.prodMk_nhds hd)).sub (bin_error (by norm_num) hn)
  rw [sub_zero] at h
  have he : binRate (markedCount R) (pairingD R) t (1-t) =
      log (pairingD R) + t * log (2 * pairingB R / t) - (1-t)*log (1-t) := by
    rw [binRate,marked_eq R hne,log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),show t + (1-t) = 1 by ring,log_one]
    ring
  rw [← he]
  apply le_of_tendsto_of_tendsto h (limit_sup hne l ht).1
  filter_upwards [hroom,eventually_gt_atTop 0] with m hm hm0
  change l < ⌊t*m⌋₊ at hm
  have hl := stem_count R hne l m (j m)
  rw [show l + j m = ⌊t*m⌋₊ from Nat.add_sub_of_le hm.le] at hl
  have hh := bin_lower (j := j m) (d := d m) (by unfold j; omega)
    (Nat.sub_pos_of_lt (hsmall m hm0)) hm0 hc hp (N := N_fold R l m ⌊t*m⌋₊)
    (by rw [show j m + d m = m from Nat.add_sub_of_le (hsmall m hm0).le]; exact hl)
  rw [← Nat.cast_add] at hh
  exact hh

end PolymerFolding
