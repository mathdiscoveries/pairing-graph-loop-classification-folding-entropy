/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Evaluate

/-! # The three upper expansions through quadratic order -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem loop_three_upper (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
    G_fold R 3 t ≤ log (pairingD R) + t*log (4*pairingB R*exp 1/t) +
      2*(Fintype.card α/(4*pairingB R))^(3/2:ℝ)*t^(3/2:ℝ) +
      c3Const R*t^2 + K*t^(9/4:ℝ) := by
  let a := √(Fintype.card α/(4*pairingB R))
  let c := cStemConst R
  have hq : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  have ha : 0 < a := by unfold a;positivity
  let M := 3*a^3
  let L := 2*M^3+3*|c| *M+6*a^3*M^2
  have hM : 0 < M := by unfold M;positivity
  have hL : 0 ≤ L := by unfold L;positivity
  obtain ⟨K,hK⟩ := trial_upper hs hne hrank hb (-M)
  refine ⟨K+L,?_⟩
  filter_upwards [hK,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t h ht hu
  change 0 < t at ht
  have hm : |-M*√t| ≤ M*√t := by rw [abs_mul,abs_neg,abs_of_pos hM,abs_of_nonneg (sqrt_nonneg _)]
  have e := (abs_le.mp (three_square (sqrt_pos_of_pos ht) ha h.1 hm c)).2
  have eq : -M*√t+3*a^3*√t = 0 := by unfold M;ring
  rw [eq,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at e
  have g := h.2 3 le_rfl
  have hc : c3Const R = c-9/2*a^6 := by
    unfold c3Const c a
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,sq_sqrt (by positivity)]
  rw [hc,show (3/2:ℝ) = (↑(3:ℕ):ℝ)/2 by norm_num,rpow_div_two_eq_sqrt _ (by positivity),
    rpow_div_two_eq_sqrt _ ht.le,rpow_natCast,rpow_natCast]
  rw [show (√t)^4 = t^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt ht.le]] at e
  have ee := mul_le_mul_of_nonneg_left (fifth_error ht (le_of_lt hu)) hL
  unfold L at *
  dsimp only [c,a] at *
  linarith

theorem loop_four_upper (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
    G_fold R 4 t ≤ log (pairingD R) + t*log (4*pairingB R*exp 1/t) +
      c4Const R*t^2 + K*t^(9/4:ℝ) := by
  obtain ⟨K,hK⟩ := trial_upper hs hne hrank hb 0
  refine ⟨K,?_⟩
  filter_upwards [hK,self_mem_nhdsWithin] with t h ht
  change 0 < t at ht
  have g := h.2 4 (by decide)
  have e := four_square (sqrt_pos_of_pos ht) h.1
    (show |0*√t| ≤ 0*√t by simp) (√(Fintype.card α/(4*pairingB R))) (cStemConst R)
  have sq (x : ℝ) (hx : 0 ≤ x) : (√x)^4 = x^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt hx]
  rw [sq _ ht.le,sq _ (by positivity)] at e
  unfold c4Const
  have ee := (abs_le.mp e).2
  norm_num at ee g
  linarith

theorem loop_long_upper (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l : ℕ, 5 ≤ l →
    G_fold R l t ≤ log (pairingD R) + t*log (4*pairingB R*exp 1/t) +
      cStemConst R*t^2 + K*t^(9/4:ℝ) := by
  obtain ⟨K,hK⟩ := trial_upper hs hne hrank hb 0
  let a := √(Fintype.card α/(4*pairingB R))
  have hq : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  have ha : 0 < a := by unfold a;positivity
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hi := (h0.sqrt.const_mul a).eventually (ge_mem_nhds (show a*√0 < 1 by simp))
  refine ⟨K+2*a^5,?_⟩
  filter_upwards [hK,hi,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t h he ht hu
  change 0 < t at ht
  intro l hl
  have g := h.2 l (by omega)
  rw [zero_mul] at g
  have e := (long_trial hl (sqrt_pos_of_pos ht) ha he h.1 (show |0*√t| ≤ 0*√t by simp)
    (cStemConst R)).2
  rw [show (√t)^4 = t^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt ht.le]] at e
  have ee := mul_le_mul_of_nonneg_left (fifth_error ht (le_of_lt hu))
    (show 0 ≤ 2*a^5 by positivity)
  dsimp only [a] at *
  linarith

end PolymerFolding
