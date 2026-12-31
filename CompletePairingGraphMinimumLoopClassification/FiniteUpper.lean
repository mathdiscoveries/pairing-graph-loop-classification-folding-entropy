/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Fugacity

/-! # Pressure and branching at a common block size -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem finite_upper (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l B : ℕ), 0 < B → ∀ t x a : ℝ, 0 < t → 0 < x →
    x^2*pairingD R ≤ 1/4 → 0 < a → (Fintype.card α*x)^l = a^2 →
    a ≤ B*(Fintype.card α*x) → (B:ℝ)*(Fintype.card α*x) ≤ 1/64 →
    G_fold R l t ≤ log (pairingD R) + (4*pairingB R*x + kappa R*x^2 + 2*a - t*log x) +
      (C*x^2/B + 176*(Fintype.card α : ℝ)^3*B^2*x^3 + 78*a*(B*(Fintype.card α*x))) := by
  obtain ⟨C,hC⟩ := block_pressure hs hne hrank
  refine ⟨|C|,abs_nonneg _,fun l B hb t x a ht hx hxD ha ha2 har hu => ?_⟩
  have g := fugacity_rate hne ht hb hx hxD ha ha2 har hu
  have hh : (Fintype.card α : ℝ)*B*x ≤ 1/4 := by linarith
  have e := hC B hb x hx hh _ (sub_nonneg.mp (block_tail R hb hx hh 3).1) le_rfl
  have hd := edges_pos hne
  obtain ⟨d,hd',hd1,_⟩ := root_bound hne hb hx hu
  have hpos : 0 < d := lt_of_lt_of_le (by positivity) hd1
  have hy : 0 < series (blocks R B) x := hd' ▸ pow_pos hpos _
  rw [log_div hy.ne' (by positivity),log_pow,sub_div,mul_div_cancel_left₀ _ (by positivity)] at e
  linarith [le_abs_self (log (series (blocks R B) x)/B - log (pairingD R) -
      (4*pairingB R*x + kappa R*x^2)),
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
      (sq_nonneg x)) (by positivity : 0 ≤ (B:ℝ))]

/-- The loop-two estimate in Proposition U1 with an eventual one-sided quadratic error. -/
theorem loop_two_upper (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
    G_fold R 2 t ≤ log (pairingD R) +
      t*log ((4*pairingB R + 2*Fintype.card α)*exp 1/t) + C*t^2 := by
  obtain ⟨C,hc,hC⟩ := finite_upper hs hne hrank
  let q : ℝ := Fintype.card α
  let d := 4*pairingB R+2*q
  have hq : 0 < q := by unfold q;exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty α from ⟨hne.choose⟩)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨(kappa R+C+176*q^3+78*q^2)/d^2,?_⟩
  have h : Tendsto (fun t : ℝ => t/d) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const d
  have h1 := (h.const_mul q).eventually (gt_mem_nhds (show q*0 < 1/64 by norm_num))
  have h2 := ((h.pow 2).mul_const (pairingD R : ℝ)).eventually
    (gt_mem_nhds (show (0:ℝ)^2*pairingD R < 1/4 by norm_num))
  filter_upwards [self_mem_nhdsWithin,h1,h2,h.eventually (gt_mem_nhds zero_lt_one)]
    with t ht hq' hD ht'
  change 0 < t at ht
  have hx := div_pos ht hd
  have g := hC 2 1 (by decide) t (t/d) (q*(t/d)) ht hx (le_of_lt hD) (by positivity) rfl
    (by simp [q]) (by simpa using (le_of_lt hq'))
  change t/d < 1 at ht'
  have hi := mul_le_mul_of_nonneg_left
    (show (t/d)^3 ≤ (t/d)^2 by nlinarith [mul_le_mul_of_nonneg_right ht'.le (sq_nonneg (t/d))])
    (show 0 ≤ 176*q^3 by positivity)
  norm_num only [Nat.cast_one,one_pow,mul_one,one_mul,div_one] at g
  change G_fold R 2 t ≤ log (pairingD R) + t*log (d*exp 1/t) + _
  rw [log_div (by positivity) ht.ne',log_mul hd.ne' (exp_pos _).ne',log_exp]
  rw [log_div ht.ne' hd.ne'] at g
  have eq : 4*pairingB R*(t/d)+2*(q*(t/d)) = t := by
    rw [show 4*pairingB R*(t/d)+2*(q*(t/d)) = d*(t/d) by unfold d; ring,
      mul_div_cancel₀ _ hd.ne']
  rw [show (kappa R+C+176*q^3+78*q^2)/d^2*t^2 =
    (kappa R+C+176*q^3+78*q^2)*(t/d)^2 by ring]
  change _ ≤ _ + (_ + _ + 2*(q*(t/d)) - _) + (_ + 176*q^3*(t/d)^3 + _) at g
  simp only [div_eq_mul_inv] at g eq hi ⊢
  unfold q at *
  linarith

end PolymerFolding
