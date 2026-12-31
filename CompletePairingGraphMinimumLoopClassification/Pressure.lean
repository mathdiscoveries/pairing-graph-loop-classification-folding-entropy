/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Quadratic
public import CompletePairingGraphMinimumLoopClassification.LogSeries

/-! # The block pressure through quadratic order -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

/-- Corollary 4. The same estimate holds for every intermediate weight
between the quadratic truncation and the full generating function. -/
theorem block_pressure (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) :
    ∃ C : ℝ, ∀ B : ℕ, 0 < B → ∀ x : ℝ, 0 < x → (Fintype.card α : ℝ)*B*x ≤ 1/4 →
      ∀ Y : ℝ, (∑ j ∈ Finset.range 3, ((blocks R B j).card : ℝ)*x^j) ≤ Y →
      Y ≤ series (blocks R B) x →
      |log (Y / (pairingD R : ℝ)^B) / B - (4*pairingB R*x + kappa R*x^2)| ≤
        C*x^2/B + 176*(Fintype.card α : ℝ)^3*B^2*x^3 := by
  obtain ⟨C,hC⟩ := quadratic_count hs hne hrank
  refine ⟨C,fun B hb x hx hq Y hlo hhi => ?_⟩
  have g := block_log hs hne hb hx hq Y hlo hhi
  have e := hC B hb
  have hB : 0 < (B:ℝ) := by exact_mod_cast hb
  rw [abs_le] at g e ⊢
  have hi := mul_le_mul_of_nonneg_right e.2 (sq_nonneg x)
  have hl := mul_le_mul_of_nonneg_right e.1 (sq_nonneg x)
  simp only [div_eq_mul_inv] at g hi hl
  constructor <;> apply le_of_mul_le_mul_right _ hB <;>
    simp only [neg_mul,add_mul,sub_mul,div_mul_cancel₀ _ hB.ne'] <;>
    rw [div_eq_mul_inv Y] <;> linarith

end PolymerFolding
