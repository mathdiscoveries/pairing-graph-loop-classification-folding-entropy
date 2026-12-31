/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Shrub
public import CompletePairingGraphMinimumLoopClassification.Protect
public import CompletePairingGraphMinimumLoopClassification.SleeveMass

/-! # Controlling multiple admissible pair counts on one edge -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {x z : ℝ} {B N : ℕ}

def pool (R : α → α → Prop) [DecidableRel R] (B N : ℕ) :=
  (range (N+1)).biUnion (sleeves R B)

def heights (R : α → α → Prop) [DecidableRel R] (B N : ℕ) (p : Strings α) :=
  (range (N+1)).filter fun m => p ∈ sleeves R B m

def best (R : α → α → Prop) [DecidableRel R] (B N : ℕ) (p : Strings α) :=
  3*B+(heights R B N p).sup id

theorem best_mem {p : Strings α} (h : p ∈ pool R B N) :
    ∃ m, p ∈ sleeves R B m ∧ best R B N p=3*B+m ∧ m ≤ N := by
  obtain ⟨m,e,g⟩ := mem_biUnion.mp h
  have s : (heights R B N p).Nonempty := ⟨m,mem_filter.mpr ⟨e,g⟩⟩
  obtain ⟨i,u,v⟩ := exists_mem_eq_sup (heights R B N p) s id
  exact ⟨i,(mem_filter.mp u).2,congrArg (3*B+·) v,by simpa using (mem_filter.mp u).1⟩

theorem discount (hx : 0 < x) (hz : 0 < z) (h : x^2 ≤ z) (S : Finset ℕ) (M n : ℕ)
    (hm : ∀ m ∈ S, m ≤ M) (hn : 2*M ≤ n) :
    (1-x^2/z)*(∑ m ∈ S, z^m*x^(n-2*m)) ≤ z^M*x^(n-2*M) := by
  let r := x^2/z
  have hr : 0 < r := by unfold r;positivity
  have hr1 : r ≤ 1 := (div_le_one hz).mpr h
  let w := z^M*x^(n-2*M)
  have hw : 0 < w := by unfold w;positivity
  have e (m) (t : m ∈ S) : z^m*x^(n-2*m) = r^(M-m)*w := by
    have := hm m t
    unfold r w
    rw [div_pow,← pow_mul,show n-2*m=2*(M-m)+(n-2*M) by omega,pow_add,
      show z^M=z^m*z^(M-m) by rw [← pow_add];congr 1;omega]
    field_simp
  rw [sum_congr rfl e,← sum_mul]
  have g : (∑ m ∈ S, r^(M-m)) ≤ ∑ i ∈ range (M+1),r^i := by
    have u : Set.InjOn (fun m => M-m) ↑S := by
      intro i hi j hj e
      have := hm i hi
      have := hm j hj
      dsimp at e
      omega
    rw [← sum_image u (f := fun i => r^i)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i v
      obtain ⟨j,_,rfl⟩ := mem_image.mp v
      rw [mem_range];omega
    · intros;positivity
  change (1-r)*(_*w) ≤ w
  rw [← mul_assoc]
  apply mul_le_of_le_one_left hw.le
  exact (mul_le_mul_of_nonneg_left g (by linarith : 0 ≤ 1-r)).trans
    (by rw [mul_neg_geom_sum];exact sub_le_self _ (by positivity))

theorem best_sum (hb : 0 < B) (hx : 0 < x) (hz : 0 < z) (h : x^2 ≤ z) (N : ℕ) :
    (1-x^2/z)*(∑ m ∈ range (N+1), z^(3*B+m)*pairMass x (3*B+m) (sleeves R B m)) ≤
      ∑ p ∈ pool R B N, edgeWeight (best R B N) z x p := by
  let F (m : ℕ) (p : Strings α) := z^(3*B+m)*x^defect p.1 p.2 (3*B+m)
  have e (m) (u : m ∈ range (N+1)) :
      z^(3*B+m)*pairMass x (3*B+m) (sleeves R B m) =
        ∑ p ∈ pool R B N, if p ∈ sleeves R B m then F m p else 0 := by
    rw [← sum_filter,show (pool R B N).filter (fun p => p ∈ sleeves R B m) = sleeves R B m by
      ext p;rw [mem_filter];exact and_iff_right_of_imp (fun y => mem_biUnion.mpr ⟨m,u,y⟩)]
    exact mul_sum _ _ _
  rw [sum_congr rfl e,sum_comm,mul_sum]
  refine sum_le_sum fun p t => ?_
  rw [← sum_filter]
  obtain ⟨u,d,y,_⟩ := best_mem t
  have q := (sleeve_info hb d).1.lengths
  let S := heights R B N p
  have a : ∀ m ∈ S.image (3*B+·), m ≤ best R B N p := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact Nat.add_le_add_left (le_sup (f := id) hi) _
  have b := discount hx hz h _ _ (p.1.length+p.2.length) a (by omega)
  rw [sum_image (by intro i _ j _ e;dsimp at e;omega)] at b
  exact b

end PolymerFolding
