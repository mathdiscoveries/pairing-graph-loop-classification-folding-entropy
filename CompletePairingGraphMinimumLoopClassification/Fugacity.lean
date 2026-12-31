/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.TreeRate
public import CompletePairingGraphMinimumLoopClassification.Small
public import CompletePairingGraphMinimumLoopClassification.Pressure

/-! # An explicit entropy inequality at finite block size -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {x a d t : ℝ} {l B : ℕ}

theorem root_bound (hne : ∃ x y, R x y) (hb : 0 < B) (hx : 0 < x)
    (hu : (B:ℝ)*(Fintype.card α*x) ≤ 1/64) :
    ∃ d : ℝ, d^B = series (blocks R B) x ∧ (pairingD R : ℝ) ≤ d ∧
      d ≤ 2*pairingD R := by
  have hd := edges_pos hne
  have h := block_tail R hb hx (by linarith) 1
  norm_num [Finset.sum_range_succ,zero_defect R hb] at h
  let Y := series (blocks R B) x
  have hy : (pairingD R : ℝ)^B ≤ Y := h.1
  have hp : 0 < Y := lt_of_lt_of_le (by positivity) hy
  let d := exp (log Y / B)
  have he : d^B = Y := by
    unfold d
    rw [← exp_nat_mul,mul_div_cancel₀ _ (by positivity),exp_log hp]
  refine ⟨d,he,le_of_pow_le_pow_left₀ hb.ne' (exp_pos _).le (he.symm ▸ hy),
    le_of_pow_le_pow_left₀ hb.ne' (by positivity) ?_⟩
  rw [he,mul_pow]
  have hi := le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hb.ne'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (by positivity))
  unfold Y
  linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (pairingD R : ℝ)^B by positivity),
    show 0 ≤ (pairingD R : ℝ)^B by positivity]

theorem loss_log {r : ℝ} (ha : 0 < a) (har : a ≤ r) (hu : r ≤ 1/64)
    (he : a*(2+60*r) ≤ 3*a) :
    -log (1-a*(2+60*r)) ≤ 2*a + 78*a*r := by
  let e := a*(2+60*r)
  have hr := ha.trans_le har
  have he0 : 0 < e := by unfold e;positivity
  have he1 : e ≤ 3*a := he
  have h := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1-e by linarith))
  rw [log_inv] at h
  refine h.trans (le_trans (b := e+2*e^2) ?_ ?_)
  · rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (show e ≤ 1/2 by linarith) (sq_nonneg e)]
  · nlinarith [mul_self_le_mul_self he0.le he1,show e = a*(2+60*r) from rfl]

/-- The pressure of the full block series and an explicit branching allowance. -/
theorem fugacity_rate (hne : ∃ x y, R x y) (ht : 0 < t) (hb : 0 < B)
    (hx : 0 < x) (hxD : x^2*pairingD R ≤ 1/4) (ha : 0 < a)
    (ha2 : (Fintype.card α*x)^l = a^2) (har : a ≤ B*(Fintype.card α*x))
    (hu : (B:ℝ)*(Fintype.card α*x) ≤ 1/64) :
    G_fold R l t ≤ log (series (blocks R B) x)/B +
      2*a + 78*a*(B*(Fintype.card α*x)) - t*log x := by
  obtain ⟨d,hd,hd1,hd2⟩ := root_bound hne hb hx hu
  have hd0 : 0 < d := lt_of_lt_of_le (by have := edges_pos hne; positivity) hd1
  have hq : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  let r := B*(Fintype.card α*x)
  let e := a*(2+60*r)
  have hr : 0 < r := ha.trans_le har
  have hy : Fintype.card α*x < 1 :=
    lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hb : (1:ℝ) ≤ B))
      (by linarith)
  obtain ⟨hs,hw,he0,he⟩ := small_tree ha har hu
  have he1 : 0 < 1-e := by unfold e r; linarith
  let z := (1-e)/d
  have hz : x^2 ≤ z := (le_div_iff₀ hd0).mpr (by
    unfold e r
    nlinarith [mul_le_mul_of_nonneg_left hd2 (sq_nonneg x)])
  have hzd : z*d = 1-e := div_mul_cancel₀ _ hd0.ne'
  have hg := gap_power (by positivity : 0 < (Fintype.card α:ℝ)*x) hb rfl hu
  have hc := chain_budget R hb hx hy (lt_of_lt_of_le (sq_pos_of_pos hx) hz) hd1 hd.ge
    (show z*d < 1 by rw [hzd];exact sub_lt_self _ he0)
  rw [hzd,sub_sub_cancel] at hc
  have hc' := hc.mono (mul_le_mul_of_nonneg_right hg.2 (inv_nonneg.mpr he0.le))
  rw [← ha2] at hs
  refine (tree_rate hne ht hx hy hz hg.1 hc' hs hw (by positivity) (sq_nonneg _)).trans ?_
  have le := loss_log ha har hu he
  rw [← hd,log_pow,mul_div_cancel_left₀ _ (by positivity)]
  unfold z
  rw [log_div he1.ne' hd0.ne']
  unfold e r
  linarith

end PolymerFolding
