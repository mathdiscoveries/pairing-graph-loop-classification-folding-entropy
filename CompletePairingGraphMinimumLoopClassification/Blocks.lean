/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Slots
public import CompletePairingGraphMinimumLoopClassification.Factor

/-! # Finite sets of minimal blocks by defect -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {u v : List α} {B j : ℕ}

theorem insert_pair {x y : α} (e : R x y) (h : (u,v) ∈ slack (strands R B) j) :
    (x::u,y::v) ∈ strands R (B+1) j := by
  rw [strands]
  exact Finset.mem_image.mpr ⟨(⟨(x,y),e⟩,(u,v)),
    Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

/-- Record an arbitrary alignment by the strings in its gap slots. -/
theorem Align.encoded (h : Align R u v B) :
    (u,v) ∈ slack (strands R B) (defect u v B) := by
  induction h with
  | nil => simp [slack,pad,strands,defect]
  | @left u v n x g ih =>
    have := g.lengths
    rw [show defect (x::u) v n = defect u v n + 1 by simp only [defect,List.length_cons]; omega]
    exact pad_add (f := pushL) ih x
  | @right u v n y g ih =>
    have := g.lengths
    rw [show defect u (y::v) n = defect u v n + 1 by simp only [defect,List.length_cons]; omega]
    exact slack_right ih y
  | @step u v n x y e g ih =>
    rw [show defect (x::u) (y::v) (n+1) = defect u v n by
      simp only [defect,List.length_cons]; omega]
    exact pad_self _ _ _ (pad_self _ _ _ (insert_pair e ih))

theorem MinimalBlock.encoded (h : MinimalBlock R B u v) (hb : 0 < B) :
    (u,v) ∈ strands R B (defect u v B) := by
  have ha : ¬ Align R u.tail v B := fun e => by have := h.2.1.2 _ e; omega
  have hc : ¬ Align R u v.tail B := fun e => by have := h.2.2.2 _ e; omega
  obtain ⟨x,y,w,z,rfl,rfl,e,g⟩ := (forced_end h.1 hb ha hc).2
  cases B with
  | zero => omega
  | succ n =>
    rw [show defect (x::w) (y::z) (n+1) = defect w z n by
      simp only [defect,List.length_cons]; omega]
    exact insert_pair e g.1.encoded

/-- Distinct pairs in C_B having defect j, for positive B. -/
def blocks (R : α → α → Prop) [DecidableRel R] (B j : ℕ) :=
  (strands R B j).filter fun p => MinimalBlock R B p.1 p.2 ∧ defect p.1 p.2 B = j

theorem mem_blocks (hb : 0 < B) :
    (u,v) ∈ blocks R B j ↔ MinimalBlock R B u v ∧ defect u v B = j := by
  refine ⟨fun e => (Finset.mem_filter.mp e).2,?_⟩
  rintro ⟨h,rfl⟩
  exact Finset.mem_filter.mpr ⟨h.encoded hb,h,rfl⟩

/-- Lemma 3(3), counting distinct pairs even when an alignment is ambiguous. -/
theorem blocks_bound (R : α → α → Prop) [DecidableRel R] (B j : ℕ) :
    (blocks R B j).card ≤ (2*B+j-1).choose j * Fintype.card α ^ j * pairingD R ^ B :=
  (Finset.card_filter_le _ _).trans (strands_bound R B j)

/-- No slots contain letters in a zero-defect encoding. -/
theorem strands_full (h : (u,v) ∈ strands R B 0) :
    Align R u v B ∧ u.length = B ∧ v.length = B := by
  induction B generalizing u v with
  | zero =>
    simp [strands] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨.nil,rfl,rfl⟩
  | succ n ih =>
    rw [strands] at h
    obtain ⟨⟨⟨⟨x,y⟩,e⟩,w,z⟩,hm,he⟩ := Finset.mem_image.mp h
    change (x::w,y::z) = (u,v) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hg : (w,z) ∈ strands R n 0 := by
      simpa [slack,pad] using (Finset.mem_product.mp hm).2
    obtain ⟨g,l,r⟩ := ih hg
    exact ⟨.step e g,by simp [l],by simp [r]⟩

/-- Lemma 3(1) at defect zero. -/
theorem zero_defect (R : α → α → Prop) [DecidableRel R] (hb : 0 < B) :
    (blocks R B 0).card = pairingD R ^ B := by
  have eq : blocks R B 0 = strands R B 0 := by
    apply Finset.filter_true_of_mem
    rintro ⟨u,v⟩ h
    obtain ⟨g,l,r⟩ := strands_full h
    have hmax : Longest R u v B := ⟨g,fun i hi => hi.lengths.1.trans l.le⟩
    have ha : ¬ Align R u.tail v B := fun e => by
      have := e.lengths.1
      rw [List.length_tail,l] at this
      omega
    have hc : ¬ Align R u v.tail B := fun e => by
      have := e.lengths.2
      rw [List.length_tail,r] at this
      omega
    exact ⟨(forced_end hmax hb ha hc).1,by simp [defect,l,r,two_mul]⟩
  rw [eq]
  clear hb eq
  induction B with
  | zero => simp [strands]
  | succ n ih => rw [strands_succ,pow_succ']; simpa [slack,pad] using congrArg (pairingD R * ·) ih

end PolymerFolding
