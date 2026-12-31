/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Chain

/-! # Finite stages of the chain and forest construction -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*}
abbrev Words (α : Type*) := Language (List α)

/-- Add an initial gap and the next child in a plane forest. -/
def extendForest (x : ℝ) (T F : Words α) :=
  combine List.append (gapWords α x 0) (combine List.append T F)

/-- A hairpin gap or at least two children. -/
def interior (l : ℕ) (x : ℝ) (T F : Words α) :=
  gapWords α x l ∪ extendForest x T (extendForest x T F)

def surroundWord (p : Strings α) (w : List α) := p.1 ++ w ++ p.2.reverse

/-- The two coordinates store tree and forest outputs respectively. -/
def levels (C : Language (Strings α)) (l : ℕ) (x : ℝ) : ℕ → Words α × Words α
  | 0 => (∅,gapWords α x 0)
  | n+1 =>
    let prev := levels C l x n
    let T := combine surroundWord C (interior l x prev.1 prev.2)
    (T,gapWords α x 0 ∪ extendForest x T prev.2)

variable {C : Language (Strings α)} {l : ℕ} {x X o h H W : ℝ} {T F T' F' : Words α}

theorem extend_mono (ht : T ⊆ T') (hf : F ⊆ F') :
    extendForest x T F ⊆ extendForest x T' F' :=
  Set.image_mono (Set.prod_mono Set.Subset.rfl (Set.image_mono (Set.prod_mono ht hf)))

theorem interior_mono (ht : T ⊆ T') (hf : F ⊆ F') :
    interior l x T F ⊆ interior l x T' F' :=
  Set.union_subset_union Set.Subset.rfl (extend_mono ht (extend_mono ht hf))

theorem level_mono (C : Language (Strings α)) (l : ℕ) (x : ℝ) (n : ℕ) :
    (levels C l x n).1 ⊆ (levels C l x (n+1)).1 ∧
    (levels C l x n).2 ⊆ (levels C l x (n+1)).2 := by
  induction n with
  | zero => exact ⟨Set.empty_subset _,Set.subset_union_left⟩
  | succ n ih =>
    have hi := interior_mono (l := l) (x := x) ih.1 ih.2
    have ht : (levels C l x (n+1)).1 ⊆ (levels C l x (n+2)).1 :=
      Set.image_mono (Set.prod_mono Set.Subset.rfl hi)
    exact ⟨ht,Set.union_subset_union Set.Subset.rfl (extend_mono ht ih.2)⟩

theorem extend_budget (hg : Budget (gapWords α x 0) o)
    (ht : Budget T H) (hf : Budget F W) : Budget (extendForest x T F) (o*(H*W)) :=
  Budget.product _ hg (Budget.product _ ht hf)

/-- Supersolutions bound every finite stage, independently of its depth. -/
theorem level_budget (hg : Budget (gapWords α x 0) o) (hl : Budget (gapWords α x l) h)
    (hc : Budget C X) (hu : X*(h + o*(H*(o*(H*W)))) ≤ H) (hw : o + o*(H*W) ≤ W)
    (hh : 0 ≤ H) (hw0 : 0 ≤ W) (n : ℕ) :
    Budget (levels C l x n).1 H ∧ Budget (levels C l x n).2 W := by
  induction n with
  | zero =>
    exact ⟨Budget.zero hh,hg.mono ((le_add_of_nonneg_right
      (mul_nonneg hg.nonneg (mul_nonneg hh hw0))).trans hw)⟩
  | succ n ih =>
    have ht : Budget (levels C l x (n+1)).1 H :=
      (Budget.product surroundWord hc
        (hl.union (extend_budget hg ih.1 (extend_budget hg ih.1 ih.2)))).mono hu
    exact ⟨ht,(hg.union (extend_budget hg ht ih.2)).mono hw⟩

end PolymerFolding
