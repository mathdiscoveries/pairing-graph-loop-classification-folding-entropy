/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.BranchLower
public import CompletePairingGraphMinimumLoopClassification.Choose

/-! # Pressure for three and four unpaired letters -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

theorem long_loss {q K C u a : ℝ} {B : ℕ} (hq : 0 < q) (hk : 0 < K) (hc : 0 ≤ C)
    (hu : 0 < u) (hu1 : u ≤ 1) (ha : 0 < a) (ha3 : a ≤ (√q*u^2)^3)
    (hb : 1 ≤ (B:ℝ)*u) (hb' : (B:ℝ)*u ≤ 2) :
    C*(u^4)^2/B + 176*q^3*B^2*(u^4)^3 + (2*a*(2*u^4+5*B*(K*u^4+2*a))+(u^4)^4) ≤
      (C+704*q^3+156*q*(√q)^3 + 2*(√q)^3*(2+10*(K+2*(√q)^3))+1)*u^9 := by
  have e := fourth_errors hq hu hu1 hc ha ha3 hb hb'
  have f : a ≤ (√q)^3*u^4 := by
    apply ha3.trans
    rw [mul_pow,← pow_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_of_le_one hu.le hu1 (by decide)
  have g : 2*u^4+5*B*(K*u^4+2*a) ≤ (2+10*(K+2*(√q)^3))*u^3 := by
    linarith [mul_le_mul_of_nonneg_right hb' (show 0 ≤ (K+2*(√q)^3)*u^3 by positivity),
      mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) B),
      mul_le_mul_of_nonneg_right hu1 (show 0 ≤ u^3 by positivity)]
  have v := mul_le_mul ha3 g (by positivity) (by positivity)
  have w : (u^4)^4 ≤ u^9 := by
    rw [← pow_mul];exact pow_le_pow_of_le_one hu.le hu1 (by decide)
  linarith [show 0 ≤ 78*a*(B*(q*u^4)) by positivity]

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem branch_pressure (hq : 2 ≤ Fintype.card α) (hs : ∀ i j, R i j → R j i)
    (hne : ∃ x y, R x y) (hr : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ l : ℕ, 3 ≤ l → l ≤ 4 → ∀ L : ℝ,
    (∀ m s : ℕ, 0 < m → l ≤ s → (N_fold R l m s : ℝ)*x^s ≤ exp (m*L)) →
    log (pairingD R) + 4*pairingB R*x + kappa R*x^2 + 2*(√(Fintype.card α*x))^l ≤
      L + J*x^(9/4:ℝ) := by
  obtain ⟨K,C,P,hk,hc,hp,h⟩ := branch_lower hs hne hr hb
  let q : ℝ := Fintype.card α
  have hq2 : 2 ≤ q := by unfold q;exact_mod_cast hq
  have hq0 : 0 < q := by linarith
  refine ⟨C+704*q^3+156*q*(√q)^3 + 2*(√q)^3*(2+10*(K+2*(√q)^3))+1,by positivity,?_⟩
  filter_upwards [h,block_scales hp hq2 hk] with x f g
  obtain ⟨_,_,u,hu,hu1,he,hp',hsq,hB⟩ := g
  obtain ⟨_,h1,h2⟩ := ceil_scale hu hu1
  obtain ⟨w,v,k⟩ := hB _ h2
  intro l hl hl' L cap
  obtain ⟨a,b,c⟩ := k l (by omega) hl'
  have s := f _ (le_of_mul_le_mul_right (hp'.trans h1) hu) w v l hl' _ a b c L cap
  have z := long_loss hq0 hk hc hu hu1 (show 0 < (√q*u^2)^l by positivity)
    (pow_le_pow_of_le_one (by positivity) hsq hl) h1 h2
  rw [← fourth_id hu,he] at z
  rw [show √(Fintype.card α*x)=√q*u^2 by
    rw [← he,sqrt_mul hq0.le,show (4:ℕ)=2*2 from rfl,pow_mul,sqrt_sq (sq_nonneg u)]]
  exact s.trans (add_le_add_right z _)

end PolymerFolding
