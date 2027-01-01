/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Graph
public import Mathlib.Algebra.Order.Ring.Pow

/-! # One step of the contraction: changing at most four letters -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The obstruction used to break a false edge without breaking either true edge. -/
theorem forbidden_pair (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) : ∃ a b c d, R a b ∧ R c d ∧ ¬ R a c := by
  by_contra! h
  obtain ⟨x,y,hxy⟩ := hne
  apply (show ¬ (adjacency R).rank ≤ 1 by omega)
  apply (support_test hs ⟨x,y,hxy⟩).mpr
  refine ⟨Finset.univ.filter fun z => ∃ w, R z w,
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hxy⟩⟩,?_⟩
  intro a c
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun e => ⟨⟨c,e⟩,⟨a,hs a c e⟩⟩,fun ⟨⟨b,e⟩,⟨d,f⟩⟩ => h a b c d e f⟩

/-- Matchings are involutions with fixed points for unused positions.
The second matching is tested only on the indicated starting positions. -/
def compatible (R : α → α → Prop) [DecidableRel R] (M Q : ι → ι) (s : Finset ι) :
    Finset (ι → α) :=
  Finset.univ.filter fun w =>
    (∀ i, i ≠ M i → R (w i) (w (M i))) ∧ ∀ i ∈ s, R (w i) (w (Q i))

theorem mem_compatible {M Q : ι → ι} {s : Finset ι} {w : ι → α} :
    w ∈ compatible R M Q s ↔
    (∀ i, i ≠ M i → R (w i) (w (M i))) ∧ ∀ i ∈ s, R (w i) (w (Q i)) := by
  simp [compatible]

/-- Overwrite two disjoint orbits of a matching. -/
def rewritePair (M : ι → ι) (i j : ι) (a b c d : α) (w : ι → α) (k : ι) : α :=
  if k = i then a else if k = M i then b else if k = j then c else if k = M j then d else w k

theorem rewrite_ok {M : ι → ι} (hm : Function.Involutive M)
    {i j : ι} (hij : i ≠ j) (hd : M i ≠ j)
    (hs : ∀ x y, R x y → R y x) {a b c d : α} (hab : R a b) (hcd : R c d)
    {w : ι → α} (hw : ∀ k, k ≠ M k → R (w k) (w (M k))) :
    ∀ k, k ≠ M k → R (rewritePair M i j a b c d w k) (rewritePair M i j a b c d w (M k)) := by
  intro k hk
  have hi := hm i
  have hj := hm j
  have h := hm k
  have hw' := hw k hk
  have hba := hs _ _ hab
  have hdc := hs _ _ hcd
  unfold rewritePair
  split_ifs <;> grind

/-- Store the original four letters to make the modification reversible. -/
theorem switch_bound {M Q : ι → ι} (hm : Function.Involutive M)
    (hq : Function.Involutive Q) {i : ι} (hij : i ≠ Q i) (hd : M i ≠ Q i)
    (hs : ∀ x y, R x y → R y x) {a b c d : α} (hab : R a b) (hcd : R c d) (hac : ¬ R a c)
    {s : Finset ι} (hi : i ∈ s) (B : Finset ι) (hB : B = {i,M i,Q i,M (Q i)}) :
    let U := compatible R M Q (s \ (B ∪ B.image Q))
    U.card ≤ (U \ compatible R M Q s).card * Fintype.card α ^ 4 := by
  intro U
  let edit := rewritePair M i (Q i) a b c d
  have outside (w : ι → α) (k : ι) (hk : k ∉ B) : edit w k = w k := by
    simp only [hB,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp [edit,rewritePair,hk]
  have h (w : U) : edit w.val ∈ U \ compatible R M Q s := by
    obtain ⟨hw,hw'⟩ := mem_compatible.mp w.property
    refine Finset.mem_sdiff.mpr ⟨mem_compatible.mpr ⟨rewrite_ok hm hij hd hs hab hcd hw,?_⟩,?_⟩
    · intro k hk
      have e := (Finset.mem_sdiff.mp hk).2
      have e₁ : k ∉ B := fun z => e (Finset.mem_union_left _ z)
      have e₂ : Q k ∉ B := fun z =>
        e (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Q k,z,hq k⟩))
      rw [outside _ _ e₁,outside _ _ e₂]
      exact hw' k hk
    · intro h'
      have hh := (mem_compatible.mp h').2 i hi
      exact hac (by simpa [edit,rewritePair,hij.symm,hd.symm] using hh)
  let f : U → ↥(U \ compatible R M Q s) × α × α × α × α :=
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

end PolymerFolding
