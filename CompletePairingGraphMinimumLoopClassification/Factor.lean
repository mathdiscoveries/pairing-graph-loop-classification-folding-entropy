/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Alignment

/-! # Factorization into minimal blocks and a remainder -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {U V : List α} {B k r : ℕ}

/-- Minimize the sum of prefix lengths over cuts of an optimal alignment. -/
theorem minimal_cut (H : Longest R U V (r+B)) (hb : 0 < B) :
    ∃ u v a c, U = u ++ a ∧ V = v ++ c ∧ Longest R u v r ∧ MinimalBlock R B a c := by
  let P (n : ℕ) := ∃ u v a c, U = u ++ a ∧ V = v ++ c ∧
    Align R u v r ∧ Align R a c B ∧ a.length + c.length = n
  have h : ∃ n, P n := by
    obtain ⟨u,v,a,c,e,f,g,j⟩ := H.1.cut (r := r) (B := B) rfl
    exact ⟨_,u,v,a,c,e,f,g,j,rfl⟩
  obtain ⟨u,v,a,c,e,f,g,j,t⟩ := Nat.find_spec h
  have L := tight_cut (show Longest R (u ++ a) (v ++ c) (r+B) by rw [← e,← f]; exact H) g j
  refine ⟨u,v,a,c,e,f,L.1,And.left (forced_end L.2 hb ?_ ?_)⟩
  · intro ha
    cases a with
    | nil => have := j.lengths.1; simp at this; omega
    | cons x a =>
      have z : Align R (u ++ [x]) v r := by simpa using g.join (Align.left x .nil)
      have p : P (a.length+c.length) :=
        ⟨u ++ [x],v,a,c,by simpa using e,f,z,ha,rfl⟩
      have := Nat.find_min' h p
      rw [List.length_cons] at t
      omega
  · intro hc
    cases c with
    | nil => have := j.lengths.2; simp at this; omega
    | cons y c =>
      have z : Align R u (v ++ [y]) r := by simpa using g.join (Align.right y .nil)
      have p : P (a.length+c.length) :=
        ⟨u,v ++ [y],a,c,e,by simpa using f,z,hc,rfl⟩
      have := Nat.find_min' h p
      rw [List.length_cons] at t
      omega

/-- Number of letters left over after matching n pairs. -/
def defect (u v : List α) (n : ℕ) := u.length + v.length - 2*n

/-- Append blocks to a remainder in the reverse storage convention. -/
def assemble (u : List α) (f : List α × List α → List α) :
    List (List α × List α) → List α
  | [] => u
  | p :: ps => assemble u f ps ++ f p

/-- The combinatorial factorization of Lemma 2, with additive defect. -/
theorem factorization (H : Longest R U V (k*B+r)) (hr : r < B) :
    ∃ (ps : List (List α × List α)) (u v : List α),
      ps.length = k ∧ (∀ p ∈ ps, MinimalBlock R B p.1 p.2) ∧ Longest R u v r ∧
      U = assemble u Prod.fst ps ∧ V = assemble v Prod.snd ps ∧
      defect U V (k*B+r) = (ps.map (fun p => defect p.1 p.2 B)).sum + defect u v r := by
  induction k generalizing U V with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add] at H ⊢
    exact ⟨[],U,V,rfl,by simp,H,rfl,rfl,by simp⟩
  | succ k ih =>
    rw [show (k+1)*B+r = k*B+r+B by ring] at H ⊢
    obtain ⟨w,z,a,c,rfl,rfl,g,h⟩ := minimal_cut H (by omega)
    obtain ⟨ps,u,v,hl,hp,hv,ew,ez,hd⟩ := ih g
    refine ⟨(a,c)::ps,u,v,by simp [hl],?_,hv,by simp [assemble,← ew],
      by simp [assemble,← ez],?_⟩
    · intro p e
      rcases List.mem_cons.mp e with rfl | e
      · exact h
      · exact hp p e
    · have := g.1.lengths
      have := h.1.1.lengths
      simp only [List.map_cons,List.sum_cons,defect,List.length_append] at hd ⊢
      omega

end PolymerFolding
