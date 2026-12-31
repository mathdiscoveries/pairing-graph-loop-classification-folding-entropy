/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Trees
public import CompletePairingGraphMinimumLoopClassification.Maximize

/-! # Enclosing a forest by one more arc -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {w : List α} {x z c : ℝ} {l n : ℕ} {T F : Words α}

/-- Expose the leading gap, first tree and residual forest. -/
theorem extend_cases (h : (w,c) ∈ extendForest x T F) :
    ∃ g u v r s, (u,r) ∈ T ∧ (v,s) ∈ F ∧ w = g ++ (u ++ v) ∧ c = x^g.length*(r*s) := by
  obtain ⟨⟨⟨g,d⟩,p⟩,⟨hg,hp⟩,e⟩ := h
  obtain ⟨⟨⟨u,r⟩,⟨v,s⟩⟩,⟨ht,hf⟩,rfl⟩ := hp
  have eq : d = x^g.length := hg.2
  subst d
  exact ⟨g,u,v,r,s,ht,hf,(Prod.mk.inj e).1.symm,(Prod.mk.inj e).2.symm⟩

theorem level_cases {C : Language (Strings α)} (h : (w,c) ∈ (levels C l x n).2) :
    (w,c) ∈ gapWords α x 0 ∨
    (w,c) ∈ extendForest x (levels C l x n).1 (levels C l x n).2 := by
  cases n with
  | zero => exact .inl h
  | succ n =>
    rcases h with h|h
    · exact .inl h
    · exact .inr (extend_mono Set.Subset.rfl (level_mono C l x n).2 h)

variable [Fintype α] {R : α → α → Prop} [DecidableRel R]

/-- A unary child can be absorbed into the enclosing chain. In the other
cases the chain starts empty and the whole forest supplies the interior. -/
theorem chain_form (hw : l ≤ w.length)
    (h : (w,c) ∈ (levels (chainWords R z x) l x n).2) :
    ∃ g f u v t r s, ((u,v),r) ∈ chainWords R z x ∧
      (t,s) ∈ interior l x (levels (chainWords R z x) l x n).1
        (levels (chainWords R z x) l x n).2 ∧
      w = g ++ ((u ++ t ++ v.reverse) ++ f) ∧ c = x^g.length*(r*s*x^f.length) := by
  let C := chainWords R z x
  let A := levels C l x n
  by_cases hi : (w,c) ∈ interior l x A.1 A.2
  · exact ⟨[],[],[],[],w,1,c,empty_chain R x z,hi,by simp,by simp⟩
  rcases level_cases h with hg|he
  · exact False.elim (hi (.inl ⟨hw,hg.2⟩))
  obtain ⟨g,u,f,r,s,ht,hf,eq,ec⟩ := extend_cases he
  rcases level_cases hf with hgap|hmore
  · have es : s = x^f.length := hgap.2
    cases n with
    | zero => exact False.elim ht
    | succ n =>
      obtain ⟨⟨⟨⟨a,b⟩,p⟩,⟨t,d⟩⟩,⟨hp,hd⟩,e⟩ := ht
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have hm := level_mono C l x n
      exact ⟨g,f,a,b,t,p,d,hp,interior_mono hm.1 hm.2 hd,eq,by rw [ec,es]⟩
  · apply False.elim
    apply hi
    right
    rw [eq,ec]
    exact ⟨((g,x^g.length),(u++f,r*s)),⟨⟨Nat.zero_le _,rfl⟩,
      ((u,r),(f,s)),⟨ht,hmore⟩,rfl⟩,rfl⟩

theorem enclose (hx : 0 < x) (hz : x^2 ≤ z) {a b : α} (hab : R a b)
    (hw : l ≤ w.length) (hc : 0 < c) (h : (w,c) ∈ (levels (chainWords R z x) l x n).2) :
    ∃ d, (a::(w++[b]),d) ∈ (levels (chainWords R z x) l x (n+1)).1 ∧ z*c ≤ d := by
  obtain ⟨g,f,u,v,t,r,s,hp,hi,rfl,rfl⟩ := chain_form hw h
  have hz0 := lt_of_lt_of_le (sq_pos_of_pos hx) hz
  have hr : 0 ≤ r := by
    obtain ⟨m,h⟩ := Set.mem_iUnion.mp hp
    obtain ⟨j,p,_,e⟩ := Set.mem_iUnion.mp h
    rw [← (Prod.mk.inj e).2]
    positivity
  have hs : 0 ≤ s := by
    by_contra! hneg
    exact hc.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr hneg.le) (by positivity)))
  obtain ⟨d,hd,le⟩ := chain_step hx hz hab hp g f.reverse
  refine ⟨d*s,⟨(((a::(g++u),b::(f.reverse++v)),d),(t,s)),⟨hd,hi⟩,?_⟩,?_⟩
  · simp [surroundWord,List.append_assoc]
  · simp only [List.length_reverse] at le
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right le hs)

end PolymerFolding
