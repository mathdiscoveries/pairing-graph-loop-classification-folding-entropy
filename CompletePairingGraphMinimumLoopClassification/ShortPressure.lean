/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.BranchLower
public import CompletePairingGraphMinimumLoopClassification.ShortLoss

/-! # Pressure with a logarithmic block length -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem short_pressure (hq : 2 ≤ Fintype.card α) (hs : ∀ i j, R i j → R j i)
    (hne : ∃ x y, R x y) (hr : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ l : ℕ, 1 ≤ l → l ≤ 4 → ∀ y : ℝ, x ≤ y →
    (√(Fintype.card α*x))^l ≤ Fintype.card α*y → ∀ L : ℝ,
    (∀ m s : ℕ, 0 < m → l ≤ s → (N_fold R l m s : ℝ)*x^s ≤ exp (m*L)) →
    log (pairingD R) + 4*pairingB R*x + 2*(√(Fintype.card α*x))^l ≤
      L + J*y^2*log (1/x) := by
  obtain ⟨K,C,P,hk,hc,hp,h⟩ := branch_lower hs hne hr hb
  let q : ℝ := Fintype.card α
  have hq2 : 2 ≤ q := by unfold q;exact_mod_cast hq
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < P := by linarith
  refine ⟨C+704*q^3+2*q*(2+10*P*(K+2*q))+1+|kappa R|,by positivity,?_⟩
  filter_upwards [h,block_scales hp hq2 hk,self_mem_nhdsWithin] with x f g hx
  change 0 < x at hx
  obtain ⟨hlg,hx1,u,hu,_,he,hp',_,hB⟩ := g
  let B := ⌈P*log (1/x)⌉₊
  have h0 : 1 ≤ P*log (1/x) := one_le_mul_of_one_le_of_one_le hp hlg
  have h1 : P*log (1/x) ≤ B := Nat.le_ceil _
  have h2 : (B:ℝ) ≤ 2*P*log (1/x) := by
    unfold B
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans h0)]
  have huB : (B:ℝ)*u ≤ 2 := by linarith [mul_le_mul_of_nonneg_right h2 hu.le]
  obtain ⟨w,v,k⟩ := hB _ huB
  intro l hl hl' y hxy ha L cap
  obtain ⟨a,b,c⟩ := k l hl hl'
  have s := f B h1 w v l hl' _ a b c L cap
  rw [show √(Fintype.card α*x)=√q*u^2 by
    rw [← he,sqrt_mul hq0.le,show (4:ℕ)=2*2 from rfl,pow_mul,sqrt_sq (sq_nonneg u)]] at ha ⊢
  have z := short_loss (k := kappa R) hx hx1 hxy hq0 hk hc hp hlg (h0.trans h1) h2 w
    (by positivity) ha
  unfold q at *
  linarith

end PolymerFolding
