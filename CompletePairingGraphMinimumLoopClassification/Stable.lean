/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Contraction

/-! # Contraction inside a union of families closed under a common edit -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]


def screened (R : α → α → Prop) [DecidableRel R] (A : Finset (ι → α)) (Q : ι → ι)
    (s : Finset ι) := A.filter fun w => ∀ i ∈ s, R (w i) (w (Q i))

theorem mem_screened {Q : ι → ι} {s : Finset ι} {w : ι → α} {A : Finset (ι → α)} :
    w ∈ screened R A Q s ↔ w ∈ A ∧ ∀ i ∈ s, R (w i) (w (Q i)) := Finset.mem_filter

/-- A family can admit several matchings. It suffices to know a common
edit at the positions tested by the second matching. -/
def Stable (R : α → α → Prop) (A : Finset (ι → α)) (M Q : ι → ι) (s : Finset ι) :=
  ∀ i ∈ s, ∀ w ∈ A, ∀ a b c d, R a b → R c d →
    rewritePair M i (Q i) a b c d w ∈ A

/-- Store the original four letters to make the modification reversible. -/
theorem stable_switch {A : Finset (ι → α)} {M Q : ι → ι}
    (hq : Function.Involutive Q) {i : ι} (hij : i ≠ Q i) (hd : M i ≠ Q i)
    {a b c d : α} (hab : R a b) (hcd : R c d) (hac : ¬ R a c)
    {s : Finset ι} (hm : Stable R A M Q s) (hi : i ∈ s) (B : Finset ι) (hB : B = {i,M i,Q i,M (Q i)}) :
    let U := screened R A Q (s \ (B ∪ B.image Q))
    U.card ≤ (U \ screened R A Q s).card * Fintype.card α ^ 4 := by
  intro U
  let edit := rewritePair M i (Q i) a b c d
  have outside (w : ι → α) (k : ι) (hk : k ∉ B) : edit w k = w k := by
    simp only [hB,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp [edit,rewritePair,hk]
  have h (w : U) : edit w.val ∈ U \ screened R A Q s := by
    obtain ⟨hw,hw'⟩ := mem_screened.mp w.property
    refine Finset.mem_sdiff.mpr ⟨mem_screened.mpr ⟨hm i hi _ hw _ _ _ _ hab hcd,?_⟩,?_⟩
    · intro k hk
      have e := (Finset.mem_sdiff.mp hk).2
      have e₁ : k ∉ B := fun z => e (Finset.mem_union_left _ z)
      have e₂ : Q k ∉ B := fun z =>
        e (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Q k,z,hq k⟩))
      rw [outside _ _ e₁,outside _ _ e₂]
      exact hw' k hk
    · intro h'
      have hh := (mem_screened.mp h').2 i hi
      exact hac (by simpa [edit,rewritePair,hij.symm,hd.symm] using hh)
  let f : U → ↥(U \ screened R A Q s) × α × α × α × α :=
    fun w => (⟨_,h w⟩,w.val i,w.val (M i),w.val (Q i),w.val (M (Q i)))
  have hf : Function.Injective f := by
    intro w v e
    simp only [f,Prod.mk.injEq,Subtype.mk.injEq] at e
    apply Subtype.ext
    funext k
    by_cases hk : k ∈ B
    · simp only [hB,Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact e.2.1
      · exact e.2.2.1
      · exact e.2.2.2.1
      · exact e.2.2.2.2
    · rw [← outside w.val k hk,← outside v.val k hk,e.1]
  simpa only [Fintype.card_prod,Fintype.card_coe,pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using Fintype.card_le_of_injective f hf

def decay (α : Type*) [Fintype α] : ℝ := 1 + -(1/(8*(Fintype.card α : ℝ)^4))

/-- An alternative to the component decomposition in Lemma 1. The statement
uses the explicit factor `decay α` = 1 − 1/(8|α|⁴). Each tested endpoint must belong to a
nontrivial second edge different from its edge in the first matching. -/
theorem stable_contraction (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) :
    0 < decay α ∧ decay α < 1 ∧ ∀ (A : Finset (ι → α)) (M Q : ι → ι),
    Function.Involutive Q →
    ∀ s : Finset ι, Stable R A M Q s → (∀ i ∈ s, i ≠ Q i ∧ M i ≠ Q i) →
    ((screened R A Q s).card : ℝ) ≤ decay α^s.card * (screened R A Q ∅).card := by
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
  refine ⟨hθ,ht,?_⟩
  intro A M Q hQ s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hm H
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
    have hsub : screened R A Q s ⊆ screened R A Q v := by
      intro w hw
      obtain ⟨e,f⟩ := mem_screened.mp hw
      exact mem_screened.mpr ⟨e,fun j hj => f j (hv.1 hj)⟩
    have h := stable_switch hQ (H i hi).1 (H i hi).2 hab hcd hac hm hi B rfl
    change (screened R A Q v).card ≤
      (screened R A Q v \ screened R A Q s).card * Fintype.card α ^ 4 at h
    rw [Finset.card_sdiff_of_subset hsub] at h
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    rw [Nat.cast_mul, Nat.cast_sub (Finset.card_le_card hsub), Nat.cast_pow] at h'
    refine (local_loss hq (by positivity) h').trans ?_
    refine (mul_le_mul_of_nonneg_left (ih v hv (fun j hj => hm j (hv.1 hj)) (fun j hj => H j (hv.1 hj)))
      (pow_nonneg hθ.le 8)).trans ?_
    change θ^8 * (θ^v.card * _) ≤ θ^s.card * _
    rw [← mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ.le ht.le hn) (by positivity)

end PolymerFolding
