/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Switch

/-! # A two-matching estimate by deletion of local constraints -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem local_loss {q u v : ℝ} (hq : 1 ≤ q) (hu : 0 ≤ u)
    (h : u ≤ (u-v)*q) :
    v ≤ (1 + -(1/(8*q)))^8 * u := by
  have hp : 0 < q := by linarith
  have hc : 1/(8*q) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hi := one_add_mul_le_pow (show -2 ≤ -(1/(8*q)) by linarith) 8
  push_cast at hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi hu)
  field_simp
  <;> linarith

/-- An alternative to the component decomposition in Lemma 1. For fixed
`R` and `ι`, the theorem gives some θ in (0, 1). The proof chooses
θ = 1 − 1/(8|α|⁴). Each tested endpoint must belong to a
nontrivial second edge different from its edge in the first matching. -/
theorem contraction (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ M Q : ι → ι,
    Function.Involutive M → Function.Involutive Q →
    ∀ s : Finset ι, (∀ i ∈ s, i ≠ Q i ∧ M i ≠ Q i) →
    ((compatible R M Q s).card : ℝ) ≤ θ^s.card * (compatible R M Q ∅).card := by
  let q := (Fintype.card α : ℝ)^4
  have hq : 1 ≤ q := one_le_pow₀ (by
    exact_mod_cast (show 1 ≤ Fintype.card α from Fintype.card_pos_iff.mpr ⟨hne.choose⟩))
  let θ := 1 + -(1/(8*q))
  have hp : 0 < q := by linarith
  have hθ : 0 < θ := by
    have : 1/(8*q) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    unfold θ
    linarith
  have ht : θ < 1 := by
    have : 0 < 1/(8*q) := by positivity
    unfold θ
    linarith
  obtain ⟨a,b,c,d,hab,hcd,hac⟩ := forbidden_pair hs hne hr
  refine ⟨θ,hθ,ht,?_⟩
  intro M Q hm hQ s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro H
    rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    let B : Finset ι := {i,M i,Q i,M (Q i)}
    let C := B ∪ B.image Q
    let v := s \ C
    have hb : B.card ≤ 4 := by
      have h₁ := Finset.card_insert_le i ({M i,Q i,M (Q i)} : Finset ι)
      have h₂ := Finset.card_insert_le (M i) ({Q i,M (Q i)} : Finset ι)
      have h₃ := Finset.card_insert_le (Q i) ({M (Q i)} : Finset ι)
      unfold B
      rw [Finset.card_singleton] at h₃
      omega
    have hc : C.card ≤ 8 := (Finset.card_union_le _ _).trans
      (Nat.add_le_add hb (Finset.card_image_le.trans hb))
    have hv : v ⊂ s := by
      refine ⟨Finset.sdiff_subset,fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h hi)).2 (Finset.mem_union_left _ (by simp [B]))
    have hn : s.card ≤ 8 + v.card := by
      have h : s.card ≤ v.card + C.card := Finset.card_le_card_sdiff_add_card
      omega
    have hsub : compatible R M Q s ⊆ compatible R M Q v := by
      intro w hw
      obtain ⟨e,f⟩ := mem_compatible.mp hw
      exact mem_compatible.mpr ⟨e,fun j hj => f j (hv.1 hj)⟩
    have h := switch_bound hm hQ (H i hi).1 (H i hi).2 hs hab hcd hac hi B rfl
    change (compatible R M Q v).card ≤
      (compatible R M Q v \ compatible R M Q s).card * Fintype.card α ^ 4 at h
    rw [Finset.card_sdiff_of_subset hsub] at h
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    rw [Nat.cast_mul, Nat.cast_sub (Finset.card_le_card hsub), Nat.cast_pow] at h'
    refine (local_loss hq (by positivity) h').trans ?_
    refine (mul_le_mul_of_nonneg_left (ih v hv (fun j hj => H j (hv.1 hj)))
      (pow_nonneg hθ.le 8)).trans ?_
    rw [← mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ.le ht.le hn) (by positivity)

end PolymerFolding
