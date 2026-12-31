/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Definitions

/-! # Minimal cuts of ordered alignments -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {U V u v a c : List α} {B m r : ℕ}

/-- Strings in this section are stored in reverse order. An alignment
uses exactly m ordered pairs and may skip letters on either side. -/
inductive Align (R : α → α → Prop) : List α → List α → ℕ → Prop
  | nil : Align R [] [] 0
  | left {u v n} (x) : Align R u v n → Align R (x::u) v n
  | right {u v n} (y) : Align R u v n → Align R u (y::v) n
  | step {u v n x y} : R x y → Align R u v n → Align R (x::u) (y::v) (n+1)

/-- The longest R-compatible common subsequence has length m. -/
def Longest (R : α → α → Prop) (u v : List α) (m : ℕ) :=
  Align R u v m ∧ ∀ n, Align R u v n → n ≤ m

/-- The class C_B of pairs whose maximum decreases upon either terminal deletion. -/
def MinimalBlock (R : α → α → Prop) (B : ℕ) (u v : List α) :=
  Longest R u v B ∧ Longest R u.tail v (B-1) ∧ Longest R u v.tail (B-1)

theorem Align.lengths (h : Align R u v m) : m ≤ u.length ∧ m ≤ v.length := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem Align.join (h : Align R u v m) (g : Align R a c B) :
    Align R (u ++ a) (v ++ c) (m+B) := by
  induction h with
  | nil => simpa using g
  | left x _ ih => exact .left x ih
  | right y _ ih => exact .right y ih
  | step e _ ih =>
    rw [Nat.succ_add]
    exact .step e ih

/-- Separate the first B pairs of a given alignment. -/
theorem Align.cut (h : Align R U V m) (e : m = r+B) :
    ∃ u v a c, U = u ++ a ∧ V = v ++ c ∧ Align R u v r ∧ Align R a c B := by
  induction h generalizing r with
  | nil =>
    obtain ⟨rfl,rfl⟩ : r = 0 ∧ B = 0 := by omega
    exact ⟨[],[],[],[],rfl,rfl,.nil,.nil⟩
  | left x _ ih =>
    obtain ⟨u,v,a,c,rfl,rfl,h,g⟩ := ih e
    exact ⟨x::u,v,a,c,rfl,rfl,.left x h,g⟩
  | right y _ ih =>
    obtain ⟨u,v,a,c,rfl,rfl,h,g⟩ := ih e
    exact ⟨u,y::v,a,c,rfl,rfl,.right y h,g⟩
  | @step U V n x y f h ih =>
    cases r with
    | zero =>
      rw [Nat.zero_add] at e
      subst B
      exact ⟨[],[],x::U,y::V,rfl,rfl,.nil,.step f h⟩
    | succ r =>
      obtain ⟨u,v,a,c,rfl,rfl,h',g⟩ := ih (show n = r+B by omega)
      exact ⟨x::u,y::v,a,c,rfl,rfl,.step f h',g⟩

/-- Superadditivity forces both parts of a tight cut to be optimal. -/
theorem tight_cut (H : Longest R (u ++ a) (v ++ c) (r+B))
    (h : Align R u v r) (g : Align R a c B) :
    Longest R u v r ∧ Longest R a c B := by
  refine ⟨⟨h,fun n hn => ?_⟩,g,fun n hn => ?_⟩
  · exact Nat.le_of_add_le_add_right (H.2 _ (hn.join g))
  · exact Nat.le_of_add_le_add_left (H.2 _ (h.join hn))

/-- At a minimal cut the last two letters must be matched together. -/
theorem forced_end (h : Longest R a c B) (hb : 0 < B)
    (ha : ¬ Align R a.tail c B) (hc : ¬ Align R a c.tail B) :
    MinimalBlock R B a c ∧ ∃ x y u v, a = x::u ∧ c = y::v ∧ R x y ∧ Longest R u v (B-1) := by
  have g := h.1
  cases g with
  | nil => omega
  | left _ g => exact (ha g).elim
  | right _ g => exact (hc g).elim
  | @step u v n x y e g =>
    refine ⟨⟨h,⟨.right y g,fun i hi => ?_⟩,.left x g,fun i hi => ?_⟩,
      x,y,u,v,rfl,rfl,e,g,fun i hi => ?_⟩
    · have le := h.2 _ (.left x hi)
      have ne : i ≠ n+1 := by rintro rfl; exact ha hi
      omega
    · have le := h.2 _ (.right y hi)
      have ne : i ≠ n+1 := by rintro rfl; exact hc hi
      omega
    · have le := h.2 _ (.step e hi)
      omega

end PolymerFolding
