/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Enclose
public import CompletePairingGraphMinimumLoopClassification.Parse

/-! # From a matching to a weighted forest -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {l m n : ℕ} {x z W : ℝ}

theorem Forest.output (hx : 0 < x) (hz : x^2 ≤ z) {w : List α} (h : Forest R l w m)
    (hn : m ≤ n) : ∃ c, (w,c) ∈ (levels (chainWords R z x) l x n).2 ∧
      z^m*x^(w.length-2*m) ≤ c := by
  have hz0 := lt_of_lt_of_le (sq_pos_of_pos hx) hz
  induction h generalizing n with
  | empty w =>
    refine ⟨x^w.length,?_,by simp⟩
    cases n with
    | zero => exact ⟨Nat.zero_le _,rfl⟩
    | succ n => exact .inl ⟨Nat.zero_le _,rfl⟩
  | @next u v a b i j g hab hl hu hv iu iv =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨r,hr,le⟩ := iu (n := n) (by omega)
      obtain ⟨s,hs,ls⟩ := iv (n := n) (by omega)
      obtain ⟨d,hd,ld⟩ := enclose hx hz hab hl (lt_of_lt_of_le (by positivity) le) hr
      refine ⟨x^g.length*(d*s),.inr ⟨((g,x^g.length),((a::(u++[b]))++v,d*s)),
        ⟨⟨Nat.zero_le _,rfl⟩,((a::(u++[b]),d),(v,s)),⟨hd,hs⟩,rfl⟩,?_⟩,?_⟩
      · simp
      · have he : (g ++ a :: (u ++ b :: v)).length - 2*(i+j+1) =
            g.length + (u.length - 2*i) + (v.length - 2*j) := by
          have fu := hu.length
          have fv := hv.length
          simp only [List.length_append,List.length_cons]
          omega
        have dd := (mul_le_mul_of_nonneg_left le hz0.le).trans ld
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
          (mul_le_mul dd ls (by positivity) (le_trans (by positivity) dd)) (by positivity))
        rw [he,pow_add x,pow_add x,pow_add z,pow_add z]
        ring

/-- Each word contributes at least its original weight, with no multiplicity
from the number of matchings witnessing membership. -/
theorem tree_count (hx : 0 < x) (hz : x^2 ≤ z) (s : ℕ)
    (hb : Budget (levels (chainWords R z x) l x m).2 W) :
    (N_fold R l m s : ℝ) * (z^m*x^s) ≤ W := by
  let A := Accepted R l m (2*m+s)
  letI : Fintype A := Fintype.ofFinite _
  have cover (w : A) : ∃ c, (List.ofFn w.val,c) ∈ (levels (chainWords R z x) l x m).2 ∧
      z^m*x^s ≤ c := by
    obtain ⟨M,h,hm⟩ := w.property
    have he := parse_fold h
    rw [hm] at he
    simpa using he.output hx hz (n := m) le_rfl
  choose c hc he using cover
  let f (w : A) := (List.ofFn w.val,c w)
  have hf : Function.Injective f :=
    fun _ _ e => Subtype.ext (List.ofFn_injective (congrArg Prod.fst e))
  have H := hb (Finset.univ.image f) (by
    intro p hp
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hp
    exact hc w)
  rw [Finset.sum_image hf.injOn] at H
  refine le_trans ?_ H
  change (Nat.card A : ℝ) * _ ≤ _
  rw [Nat.card_eq_fintype_card,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => (he i).trans (le_abs_self _)

end PolymerFolding
