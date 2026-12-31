/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Sync

/-! # A finite trial growth rate for chains at branching sites -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {L D Y W K J x : ℝ} {B : ℕ}

theorem ribbon_loss (hd : 0 < D) (hy : 0 < Y) (hx : 0 < x) (hk : 0 < K)
    (hs : 9*K*x ≤ 1) (hu : L ≤ log D + K*x)
    (h : D ≤ exp L) (e : Y - W * ((exp L)^9-D^9+x) ≤ (exp L)^B)
    (hw : W ≤ D^B * (J*x)) (hj : 0 ≤ J) :
    log (Y / D^B) ≤ B*(L-log D) + (18*K*D^9+1)*J*x^2 := by
  have hl := (log_le_iff_le_exp hd).mpr h
  have g := abs_exp_sub_one_le (x := 9*(L-log D))
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [abs_of_nonneg (show 0 ≤ 9*(L-log D) by linarith),
    show (9:ℝ) = ((9:ℕ):ℝ) by norm_num,exp_nat_mul,exp_sub,exp_log hd,div_pow] at g
  norm_num at g
  have f : (exp L)^9-D^9 ≤ 18*K*x*D^9 := by
    have z : (exp L)^9/D^9 ≤ 1+18*K*x := by linarith [(le_abs_self _).trans g]
    linarith [(div_le_iff₀ (by positivity)).mp z]
  have b := pow_le_pow_left₀ hd.le h B
  have c := mul_le_mul (hw.trans (mul_le_mul_of_nonneg_right b (by positivity))) (add_le_add_left f x)
    (add_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hd.le h 9)) hx.le) (by positivity)
  have w := log_le_sub_one_of_pos (show 0 < Y/(exp L)^B by positivity)
  have z : Y/(exp L)^B ≤ 1+(18*K*D^9+1)*J*x^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [log_div hy.ne' (by positivity),log_pow,log_exp] at w
  rw [log_div hy.ne' (by positivity),log_pow]
  linarith

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem trial_growth (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hpos : 0 < pairingB R) :
    ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧ ∀ (B : ℕ), 0 < B → ∀ x : ℝ, 0 < x → x ≤ 1 →
    9*K*x ≤ 1 → (B:ℝ)^2*x ≤ 4 → (Fintype.card α : ℝ)*B*x ≤ 1/4 →
    (|kappa R|+C+704*(Fintype.card α : ℝ)^3)*x ≤ 4*pairingB R →
    ∃ d : ℝ, (pairingD R : ℝ) ≤ d ∧ log d ≤ log (pairingD R)+K*x ∧
      log (pairingD R) + 4*pairingB R*x + kappa R*x^2 ≤ log d +
        (C*x^2/B + 176*(Fintype.card α : ℝ)^3*B^2*x^3) ∧
      d^B ≤ pairMass x B (shortCuts R B) - charge R B x * (d^9-(pairingD R : ℝ)^9+x) := by
  letI : Inhabited α := ⟨hne.choose⟩
  let D : ℝ := pairingD R
  let q : ℝ := Fintype.card α
  let K := 4*pairingB R+|kappa R|
  let J := 16*pairingB R*D^4 + 16*q^2
  have hd : 0 < D := by unfold D;exact_mod_cast edges_pos hne
  have hk : 0 < K := by unfold K;positivity
  have hj : 0 ≤ J := by unfold J;positivity
  obtain ⟨C,hC⟩ := block_pressure hs hne hr
  let A := |C|+(18*K*D^9+1)*J
  have ha : 0 ≤ A := by unfold A;positivity
  refine ⟨K,A+1,hk,by positivity,fun B hb x hx hx1 hK hB hq ht => ?_⟩
  let L := log D + 4*pairingB R*x + kappa R*x^2 -
    ((A+1)*x^2/B + 176*q^3*B^2*x^3)
  have hb' : 0 < (B:ℝ) := by positivity
  have hu : L ≤ log D+K*x := by
    have p := mul_le_mul_of_nonneg_right (le_abs_self (kappa R)) (sq_nonneg x)
    have r := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hx.le hx1) (abs_nonneg (kappa R))
    unfold L K
    linarith [show 0 ≤ (A+1)*x^2/B + 176*q^3*B^2*x^3 by positivity]
  have h : D ≤ exp L := by
    apply (log_le_iff_le_exp hd).mp
    have p := mul_le_mul_of_nonneg_right (neg_le_abs (kappa R)) (sq_nonneg x)
    have r := mul_le_mul_of_nonneg_right hB (show 0 ≤ q^3*x^2 by positivity)
    have s := div_le_self (show 0 ≤ (A+1)*x^2 by positivity)
      (show 1 ≤ (B:ℝ) by exact_mod_cast hb)
    change (|kappa R|+(A+1)+704*q^3)*x ≤ _ at ht
    unfold L
    linarith [mul_le_mul_of_nonneg_right ht hx.le]
  refine ⟨exp L,h,by rw [log_exp];exact hu,?_,?_⟩
  · rw [log_exp]
    unfold L D q;linarith
  · by_contra! g
    let Y := pairMass x B (shortCuts R B)
    have e : 0 < Y := by
      unfold Y
      rw [total_short hb]
      apply lt_of_lt_of_le _ (Finset.single_le_sum
        (f := fun j => ((blocks R B j).card : ℝ)*x^j) (fun _ _ => by positivity)
        (show 0 ∈ Finset.range 3 by decide))
      rw [zero_defect R hb,Nat.cast_pow]
      exact mul_pos (pow_pos hd _) (pow_pos hx _)
    have hw : charge R B x ≤ D^B*(J*x) := by
      refine (charge_bound hs hne hr hpos hx hb).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      unfold J D q
      linarith [mul_le_mul_of_nonneg_right hB
        (show 0 ≤ (Fintype.card α : ℝ)^2*x by positivity)]
    have u := ribbon_loss hd e hx hk hK hu h g.le hw hj
    have p := total_short hb R x
    have r := (abs_le.mp (hC B hb x hx hq Y p.ge
      (p.le.trans (sub_nonneg.mp (block_tail R hb hx hq 3).1)))).1
    have z := div_le_div_of_nonneg_right u hb'.le
    rw [add_div,mul_div_cancel_left₀ _ hb'.ne'] at z
    have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
      (sq_nonneg x)) hb'.le
    have pos : 0 < x^2/B := by positivity
    unfold L A D q at z
    simp only [div_eq_mul_inv] at z r h' pos
    linarith

end PolymerFolding
