/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Fourth
public import CompletePairingGraphMinimumLoopClassification.FiniteUpper

/-! # The long-loop upper bound -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

/-- Proposition U2. Both the constant and the neighbourhood work for all loops ≥ 3. -/
theorem long_upper (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ l : ℕ, 3 ≤ l → ∀ t : ℝ, 0 < t →
    G_fold R l t ≤ log (pairingD R) +
      (4*pairingB R*x + kappa R*x^2 + 2*(Fintype.card α*x)^((l:ℝ)/2) - t*log x) +
      K*x^((9:ℝ)/4) := by
  obtain ⟨C,hc,hC⟩ := finite_upper hs hne hrank
  let q : ℝ := Fintype.card α
  have hq : 0 < q := by
    unfold q
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty α from ⟨hne.choose⟩)
  refine ⟨C+704*q^3+156*q*(√q)^3,by positivity,?_⟩
  have id0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun x : ℝ => √(√x)) (𝓝[>] 0) (𝓝 0) := by simpa using id0.sqrt.sqrt
  have h1 := ((hu.pow 3).const_mul (2*q)).eventually
    (gt_mem_nhds (show 2*q*0^3 < 1/64 by norm_num))
  have h2 := ((id0.pow 2).mul_const (pairingD R : ℝ)).eventually
    (gt_mem_nhds (show (0:ℝ)^2*pairingD R < 1/4 by norm_num))
  filter_upwards [self_mem_nhdsWithin,h1,h2,hu.eventually (gt_mem_nhds zero_lt_one)]
    with x hx hy hD hu1
  change 0 < x at hx
  let u := √(√x)
  have hu0 : 0 < u := by unfold u; positivity
  have he : u^4 = x := by
    unfold u
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt (by positivity),sq_sqrt hx.le]
  change 2*q*u^3 < 1/64 at hy
  change u < 1 at hu1
  let B := ⌈1/u⌉₊
  obtain ⟨hb,hb1,hb2⟩ := ceil_scale hu0 hu1.le
  have hbu : (B:ℝ)*(q*x) ≤ 1/64 := by
    rw [← he]
    change (B:ℝ)*u ≤ 2 at hb2
    linarith [mul_le_mul_of_nonneg_right hb2 (show 0 ≤ q*u^3 by positivity)]
  have hby := le_mul_of_one_le_left (show 0 ≤ q*x by positivity)
    (show (1:ℝ) ≤ B by exact_mod_cast hb)
  intro l hl t ht
  let b := √q * u^2
  have hbp : 0 < b := by unfold b;positivity
  have hbq : b^2 = q*x := by
    unfold b
    rw [mul_pow,sq_sqrt hq.le,← pow_mul,show 2*2 = (4:ℕ) by decide,he]
  have hb0 : b ≤ 1 := by nlinarith
  have ha := pow_pos hbp l
  have ha2 : (q*x)^l = (b^l)^2 := by rw [← hbq,← pow_mul,← pow_mul,mul_comm]
  have ha3 := pow_le_pow_of_le_one hbp.le hb0 hl
  have ha' := pow_le_pow_of_le_one hbp.le hb0 (by omega : 2 ≤ l)
  rw [hbq] at ha'
  have g := hC l B hb t x (b^l) ht hx (le_of_lt hD) ha ha2 (ha'.trans hby) hbu
  have e := fourth_errors hq hu0 hu1.le hc ha ha3 hb1 hb2
  rw [← fourth_id hu0,he] at e
  have eq : (q*x)^((l:ℝ)/2) = b^l := by
    rw [rpow_div_two_eq_sqrt _ (by positivity),rpow_natCast,← hbq,sqrt_sq hbp.le]
  rw [show (Fintype.card α : ℝ) = q by rfl,eq]
  exact g.trans (add_le_add_right e _)

end PolymerFolding
