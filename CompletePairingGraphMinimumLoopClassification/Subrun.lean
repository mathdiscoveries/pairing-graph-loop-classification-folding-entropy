/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Patch
public import CompletePairingGraphMinimumLoopClassification.Detection

/-! # Subruns between two straight stretches of a matching -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {n k r a b c d : ℕ} {A : Finset (Fin n → α)} {w : Fin n → α}

/-- Reflection in the portion of the word where the partner exists. -/
def mirror (n c : ℕ) (i : Fin n) : Fin n :=
  if h : i.val ≤ c ∧ c-i.val < n then ⟨c-i.val,h.2⟩ else i

theorem mirror_eq {i j : Fin n} (h : i.val+j.val = c) : mirror n c i = j := by
  unfold mirror
  split
  · ext; simp; omega
  · omega

theorem mirror_inv (n c : ℕ) : Function.Involutive (mirror n c) := by
  intro i
  by_cases h : i.val ≤ c ∧ c-i.val < n
  · apply mirror_eq
    simp only [mirror,dif_pos h]
    omega
  · simp [mirror,h]

def slice (n a r : ℕ) := univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < a+r

theorem mem_slice {i : Fin n} : i ∈ slice n a r ↔ a ≤ i.val ∧ i.val < a+r := by
  simp [slice]

theorem slice_card (h : a+r ≤ n) : (slice n a r).card = r := by
  conv_rhs => rw [← card_range r]
  apply card_bij (fun i _ => i.val-a)
  · intro i hi
    have := mem_slice.mp hi
    exact mem_range.mpr (by omega)
  · intro i hi j hj e
    have := mem_slice.mp hi
    have := mem_slice.mp hj
    exact Fin.ext (by omega)
  · intro j hj
    have := mem_range.mp hj
    refine ⟨⟨a+j,by omega⟩,mem_slice.mpr ?_,?_⟩ <;> simp_all

/-- The two sums c,d encode true partners on the left and right stretches.
The tested pairing uses sum b. -/
def partners (n a r c d : ℕ) (i : Fin n) :=
  if i ∈ slice n a r then mirror n c i else mirror n d i

def subrun (R : α → α → Prop) [DecidableRel R] (A : Finset (Fin n → α))
    (r a b c d : ℕ) :=
  let Q := mirror n b
  let M := partners n a r c d
  let s := slice n a r
  if a+r ≤ n ∧ ∀ i ∈ s, i ≠ Q i ∧ M i ≠ Q i
    then screened R (patch R A M Q s) Q s else ∅

theorem subrun_bound (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (A : Finset (Fin n → α)) (r a b c d : ℕ) :
    ((subrun R A r a b c d).card : ℝ) ≤ decay α^r * A.card := by
  have := (stable_contraction (ι := Fin n) hs hne hr).1
  unfold subrun
  dsimp only
  split
  · rename_i h
    simpa only [slice_card h.1] using screened_patch (A := A) hs hne hr (mirror_inv n b) h.2
  · rw [card_empty,Nat.cast_zero]; positivity

def links (R : α → α → Prop) (w : Fin n → α) (x y : ℕ) :=
  ∃ i j : Fin n, i.val = x ∧ j.val+1 = y ∧ R (w i) (w j)

/-- Every window of width 16r contains a straight stretch of width r. -/
def Lined (F : Fin n → Fin n) (r : ℕ) :=
  ∀ x : ℕ, x+16*r ≤ n → ∃ a c : ℕ, x ≤ a ∧ a+r ≤ x+16*r ∧ c ≤ 2*n ∧
    ∀ i ∈ slice n a r, i.val+(F i).val = c

theorem parallel {F : Fin n → Fin n} {x y : ℕ} (h : Lined F r) (g : Lined F (16*r))
    (hx : x+2*(256*r) ≤ y) (hy : y ≤ n) :
    ∃ a c d : ℕ, x ≤ a ∧ a+r ≤ x+256*r ∧ c ≤ 2*n ∧ d ≤ 2*n ∧
      ∀ i ∈ slice n a r, i.val+(F i).val = c ∧
      ∀ j : Fin n, i.val+j.val+1=x+y → j.val+(F j).val = d := by
  obtain ⟨u,d,hu,hu',hd,hf⟩ := g (y-256*r) (by omega)
  obtain ⟨a,c,ha,ha',hc,hg⟩ := h (x+y-u-16*r) (by omega)
  refine ⟨a,c,d,by omega,by omega,hc,hd,fun i hi => ⟨hg i hi,?_⟩⟩
  intro j hj
  have := mem_slice.mp hi
  exact hf j (mem_slice.mpr (by omega))

end PolymerFolding
