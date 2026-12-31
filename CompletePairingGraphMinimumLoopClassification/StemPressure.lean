/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Sync
public import CompletePairingGraphMinimumLoopClassification.Fourth

/-! # A lower bound at any supporting weight -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem stem_pressure (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hpos : 0 < pairingB R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ l : ℕ, ∀ L : ℝ,
    (∀ m s : ℕ, 0 < m → l ≤ s → (N_fold R l m s : ℝ) * x^s ≤ exp (m*L)) →
    log (pairingD R) + 4*pairingB R*x + kappa R*x^2 ≤ L + C*x^(9/4:ℝ) := by
  obtain ⟨K,C,hk,hc,hC⟩ := finite_lower hs hne hr hpos
  let q : ℝ := Fintype.card α
  have hq : 0 < q := by
    unfold q
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty α from ⟨hne.choose⟩)
  refine ⟨C+704*q^3+156*q*(√q)^3,by positivity,?_⟩
  have id0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun x : ℝ => √(√x)) (𝓝[>] 0) (𝓝 0) := by simpa using id0.sqrt.sqrt
  have h1 := ((hu.pow 3).const_mul (2*q)).eventually
    (gt_mem_nhds (show 2*q*0^3 < 1/64 by norm_num))
  have h2 := (id0.const_mul (9*K)).eventually
    (gt_mem_nhds (show 9*K*0 < 1 by simp))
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
  have hx1 : x ≤ 1 := by rw [← he];exact pow_le_one₀ hu0.le hu1.le
  have hB : (B:ℝ)^2*x ≤ 4 := by
    change (B:ℝ)*u ≤ 2 at hb2
    have e := pow_le_pow_left₀ (by positivity) hb2 2
    rw [← he]
    linarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hu0.le hu1.le (n := 2))
      (show 0 ≤ ((B:ℝ)*u)^2 by positivity)]
  intro l L h
  have g := hC B hb x hx hx1 (le_of_lt hD) hB (by unfold q at hbu; linarith) l L h
  have e := fourth_errors hq hu0 hu1.le hc
    (show 0 < (√q * u^2)^3 by positivity) le_rfl hb1 hb2
  have y := (le_add_of_nonneg_right (by positivity)).trans e
  rw [← fourth_id hu0,he] at y
  exact g.trans (add_le_add_right y _)

end PolymerFolding
