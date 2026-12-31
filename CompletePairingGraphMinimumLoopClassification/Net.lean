/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Stop

/-! # Signed inclusion-exclusion with both terminal shifts -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

namespace Shift

open Finset

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {B : ℕ} {x y : α} {u v : List α}

theorem balanced_bit (hs : ∀ x y, R x y → R y x) (hb : 0 < B)
    (l : u.length = B) (r : v.length = B) :
    bit (MinimalBlock R B (x::u) (y::v)) =
      net R B x y u v + joint R B x y u v := by
  have e : MinimalBlock R B (x::u) (y::v) ↔
      loose R B x y u v ∧ ¬ left R B x y u v ∧ ¬ left R B y x v u := by
    constructor
    · intro h
      refine ⟨⟨fun f => by have := h.1.2 _ f; omega,h.1.1⟩,fun g => ?_,fun g => ?_⟩
      · have := h.2.1.2 _ g.2; omega
      · have := h.2.2.2 _ (g.2.flip hs); omega
    · rintro ⟨⟨f,g⟩,i,j⟩
      have H : Longest R (x::u) (y::v) B := by
        refine ⟨g,fun n a => ?_⟩
        have le := a.lengths.1
        rw [List.length_cons,l] at le
        by_contra! h
        exact f (by rwa [← show n = B+1 by omega])
      exact (forced_end H hb (fun a => i ⟨f,a⟩)
        (fun a => j ⟨fun q => f (q.flip hs),a.flip hs⟩)).1
  rw [e,net,joint]
  by_cases a : left R B x y u v
  · by_cases b : left R B y x v u <;> norm_num [bit,a,b,a.loose_of]
  · by_cases b : left R B y x v u
    · norm_num [bit,a,b,b.loose_of.flip hs]
    · simp [bit,a,b]

theorem balanced_sum (hs : ∀ x y, R x y → R y x) (hb : 0 < B) :
    ((balanced R B).card : ℝ) = F R B + ∑ x, ∑ y, J R B x y := by
  have e : balanced R B =
      (levels α (B+1)).filter fun p => MinimalBlock R B p.1 p.2 := by
    ext ⟨u,v⟩
    rw [mem_balanced hb,mem_filter,mem_levels]
    exact and_comm
  rw [e,← sum_boole (R := ℝ)]
  change ∑ p ∈ levels α (B+1), bit (MinimalBlock R B p.1 p.2) = _
  rw [expand]
  simp only [F,J,Matrix.of_apply,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  apply sum_congr rfl
  rintro ⟨u,v⟩ h
  exact balanced_bit hs hb (mem_levels.mp h).1 (mem_levels.mp h).2

theorem net_sum (hs : ∀ x y, R x y → R y x) (B : ℕ) (x y : α) :
    (∑ p ∈ levels α (B+1), net R (B+1) x y p.1 p.2) + bit (¬ R x y)*J R (B+1) x y =
      bit (R x y) * (F R B + stopped R B y + stopped R B x) := by
  have e : stopped R B x =
      ∑ a, ∑ b, bit (¬ R x b) * ∑ p ∈ levels α B, bit (left R B b a p.2 p.1) := by
    symm
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    simp only [stopped,S,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum,← mul_sum]
    exact congrArg (bit (¬ R x b) * ·) (swapped (fun p => bit (left R B b a p.1 p.2)) B) |>.trans
      (by rw [show R x b = R b x from propext ⟨hs _ _,hs _ _⟩])
  rw [e,J,Matrix.of_apply,expand,expand]
  simp only [F,stopped,S,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  apply sum_congr rfl
  rintro ⟨u,v⟩ h
  exact net_bit hs (mem_levels.mp h).1 (mem_levels.mp h).2

/-- One extra diagonal position either extends the signed count or stops
a shift. The cost for a mismatch is the joint shift term on the left. -/
theorem F_step (hs : ∀ x y, R x y → R y x) (hne : ∃ a b, R a b) (B : ℕ) :
    F R (B+1) + (∑ x, ∑ y, bit (¬ R x y)*J R (B+1) x y) =
      pairingD R * F R B + 2*(r₂ R + B*4*pairingB R^2) * (pairingD R : ℝ)^(B+1) := by
  have e : (∑ x, ∑ y, bit (R x y)*stopped R B x) =
      (r₂ R + B*4*pairingB R^2) * (pairingD R : ℝ)^(B+1) := by
    simp_rw [← sum_mul,row_bit]
    exact stop_sum hs hne B
  have e' : (∑ x, ∑ y, bit (R x y)*stopped R B y) =
      (r₂ R + B*4*pairingB R^2) * (pairingD R : ℝ)^(B+1) := by
    rw [sum_comm,← e]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show R y x = R x y from propext ⟨hs _ _,hs _ _⟩]
  have g : F R (B+1) + (∑ x, ∑ y, bit (¬ R x y)*J R (B+1) x y) =
      ∑ x, ∑ y, bit (R x y)*(F R B + stopped R B y + stopped R B x) := by
    rw [F]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => net_sum hs B x y
  rw [g]
  simp only [mul_add,sum_add_distrib,e,e']
  rw [← sum_mul_all R B]
  ring
where
  sum_mul_all (R : α → α → Prop) [DecidableRel R] (B : ℕ) :
      pairingD R * F R B = ∑ x, ∑ y, bit (R x y) * F R B := by
    rw [← bits]
    simp only [sum_mul]

end Shift
end PolymerFolding
