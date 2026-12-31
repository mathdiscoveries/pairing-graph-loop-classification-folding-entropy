/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Rate
public import Mathlib.Analysis.Convex.Slope

/-! # Supporting lines and weighted word counts -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

/-- Taking the supremum on one side avoids any differentiability requirement. -/
theorem supporting_line {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hm : MonotoneOn f (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ u : ℝ, 0 < u → f u ≤ f t + p * (u - t) := by
  let A := (fun u => (f u - f t) / (u - t)) '' Set.Ioi t
  have hu (v : ℝ) (hv : 0 < v) (h : v < t) :
      ∀ r ∈ A, r ≤ (f t - f v) / (t - v) := by
    rintro _ ⟨u,htu,rfl⟩
    exact hc.slope_anti_adjacent hv (ht.trans htu) h htu
  have hb : BddAbove A := ⟨_,hu (t/2) (by linarith) (by linarith)⟩
  have h₂ : t < 2*t := by linarith
  have hA : (f (2*t) - f t) / (2*t - t) ∈ A := ⟨2*t,h₂,rfl⟩
  refine ⟨sSup A,le_trans (div_nonneg (sub_nonneg.mpr (hm ht (ht.trans h₂) h₂.le))
    (sub_nonneg.mpr h₂.le)) (le_csSup hb hA),?_⟩
  intro u h
  rcases lt_trichotomy u t with h'|rfl|h'
  · have z := (le_div_iff₀ (sub_pos.mpr h')).mp (csSup_le ⟨_,hA⟩ (hu u h h'))
    linarith
  · simp
  · have z := (div_le_iff₀ (sub_pos.mpr h')).mp
      (le_csSup hb (show (f u - f t) / (u - t) ∈ A from ⟨u,h',rfl⟩))
    linarith

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

/-- Evaluate the superadditive supremum at the exact finite gap density. -/
theorem finite_rate (hne : ∃ x y, R x y) {l m s : ℕ} (hm : 0 < m)
    (hs : 0 < s) (hl : l ≤ s) :
    log (N_fold R l m s) ≤ m * G_fold R l ((s:ℝ)/m) := by
  have ht : 0 < (s:ℝ)/m := by positivity
  have hmp : 0 < (m:ℝ) := by positivity
  rw [← div_le_iff₀' hmp, (limit_sup hne l ht).2.1]
  refine le_trans ?_ (le_csSup ?_ ⟨m,?_,rfl⟩)
  · dsimp only
    rw [div_mul_cancel₀ _ hmp.ne', Nat.floor_natCast,div_eq_inv_mul]
  · refine ⟨(2+(s:ℝ)/m)*log (Fintype.card α),?_⟩
    rintro _ ⟨n,hn,rfl⟩
    exact (rate_bounds hne l ht n hn).2
  · refine max_le hm (Nat.ceil_le.mpr ((div_le_iff₀ ht).mpr ?_))
    rw [mul_div_cancel₀ _ hmp.ne']
    exact_mod_cast hl

/-- A single fugacity bounds all finite counts, so a lower construction
can use a mixture of gap budgets at a fixed number of pairs. -/
theorem supporting_weight (hq : 2 ≤ Fintype.card α) (hsym : ∀ i j, R i j → R j i)
    (hne : ∃ x y, R x y) {l : ℕ} (hl : 0 < l) {t : ℝ} (ht : 0 < t) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧
      (∀ u : ℝ, 0 < u → G_fold R l u + u * log x ≤ G_fold R l t + t * log x) ∧
      ∀ m s : ℕ, 0 < m → l ≤ s →
        (N_fold R l m s : ℝ) * x^s ≤ exp (m * (G_fold R l t + t * log x)) := by
  obtain ⟨_,_,hm,hc,_⟩ := rate_properties hq R hsym hne l
  obtain ⟨p,hp,h⟩ := supporting_line hc hm ht
  refine ⟨exp (-p),exp_pos _,exp_le_one_iff.mpr (by linarith),?_⟩
  rw [log_exp]
  constructor
  · intro u hu
    linarith [h u hu]
  · intro m s hm' hs
    have hmp : 0 < (m:ℝ) := by positivity
    have hsp := hl.trans_le hs
    have hn : 0 < (N_fold R l m s : ℝ) := by exact_mod_cast count_pos hne hs
    rw [← log_le_iff_le_exp (by positivity),log_mul hn.ne' (by positivity), log_pow,log_exp]
    have z := mul_le_mul_of_nonneg_left (h ((s:ℝ)/m) (by positivity)) hmp.le
    rw [mul_add,← mul_assoc, mul_sub] at z
    have eq : (m:ℝ)*p*(s/m) = p*s := by field_simp
    rw [eq] at z
    linarith [finite_rate hne hm' hsp hs]

end PolymerFolding
