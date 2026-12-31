/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Chain

/-! # Maximizing a chain and absorbing adjacent gaps -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {u v g f : List α} {m : ℕ} {x z : ℝ}

theorem Align.skip (h : Align R u v m) (g f : List α) : Align R (g++u) (f++v) m := by
  induction g with
  | cons a g ih => exact .left a ih
  | nil =>
    induction f with
    | nil => exact h
    | cons b f ih => exact .right b ih

variable [Fintype α] [DecidableRel R]

theorem optimal_weight (hx : 0 < x) (hz : x^2 ≤ z) (h : Align R u v (m+1)) :
    ∃ r, ((u,v),r) ∈ chainWords R z x ∧ z^(m+1)*x^(defect u v (m+1)) ≤ r := by
  let a := Nat.findGreatest (Align R u v) u.length
  have ha : m+1 ≤ a := Nat.le_findGreatest h.lengths.1 h
  have e : Align R u v a := Nat.findGreatest_of_ne_zero (P := Align R u v) (n := u.length) rfl (by omega)
  have hl : Longest R u v a := ⟨e,fun _ he => Nat.le_findGreatest he.lengths.1 he⟩
  refine ⟨_,Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨defect u v a,
    (u,v),mem_optimal.mpr ⟨hl,rfl⟩,rfl⟩⟩,?_⟩
  let d := a-(m+1)
  have eq : defect u v (m+1) = 2*d + defect u v a := by
    have hh := e.lengths
    unfold defect
    omega
  have hz0 := lt_of_lt_of_le (sq_pos_of_pos hx) hz
  rw [eq,pow_add x,pow_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg x) hz d) (pow_nonneg hx.le _)) (by positivity)).trans_eq ?_
  rw [← mul_assoc,← pow_add,show m+1+d = a by omega]

theorem chain_step (hx : 0 < x) (hz : x^2 ≤ z) {a b : α} (hab : R a b)
    {r : ℝ} (h : ((u,v),r) ∈ chainWords R z x) (g f : List α) :
    ∃ s, ((a::(g++u), b::(f++v)),s) ∈ chainWords R z x ∧
      z*x^g.length*r*x^f.length ≤ s := by
  obtain ⟨m,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨j,p,hp,e⟩ := Set.mem_iUnion.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl',rfl⟩ := e
  subst p
  obtain ⟨hl,rfl⟩ := mem_optimal.mp hp
  obtain ⟨s,hs,le⟩ := optimal_weight hx hz (.step hab (hl.1.skip g f))
  refine ⟨s,hs,le_of_eq_of_le ?_ le⟩
  have eq : defect (a::(g++u)) (b::(f++v)) (m+1) = g.length + defect u v m + f.length := by
    have hlen := hl.1.lengths
    simp only [defect,List.length_append,List.length_cons]
    omega
  rw [eq,pow_add x,pow_add x,pow_succ z]
  ring

theorem empty_chain (R : α → α → Prop) [DecidableRel R] (x z : ℝ) :
    (([],[]),1) ∈ chainWords R z x := by
  refine Set.mem_iUnion.mpr ⟨0,Set.mem_iUnion.mpr ⟨0,([],[]),
    mem_optimal.mpr ⟨⟨.nil,fun _ e => e.lengths.1⟩,rfl⟩,by simp⟩⟩

end PolymerFolding
