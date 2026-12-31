/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Subrun

/-! # Bounding spurious runs by four integer coordinates -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {n l r : ℕ} {A : Finset (Fin n → α)} {w : Fin n → α}

def Regular (R : α → α → Prop) [DecidableRel R] (A : Finset (Fin n → α))
    (T : Frame l (256*r) 0 n) :=
  ∀ w ∈ A, ∃ F, Fibre R A w F ∧ Lined F r ∧ Lined F (16*r) ∧
    ∀ i j : Fin n, i.val < j.val → F i = j → T.arc i.val (j.val+1)

theorem bad_subrun {T : Frame l (256*r) 0 n} (hr : 0 < r)
    (h : Regular R A T) (hw : w ∈ A) (g : ¬ T.covers (links R w)) :
    ∃ a b c d : ℕ, a ≤ 2*n ∧ b ≤ 2*n ∧ c ≤ 2*n ∧ d ≤ 2*n ∧
      w ∈ subrun R A r a b c d := by
  obtain ⟨F,hf,f₁,f₂,H⟩ := h w hw
  unfold Frame.covers at g
  push Not at g
  obtain ⟨x,y,⟨hxy,hg⟩,e⟩ := g
  have yn : y ≤ n := by
    obtain ⟨i,j,_,p,_⟩ := hg 0 (by omega)
    omega
  obtain ⟨a,c,d,ha,ha',hc,hd,k⟩ := parallel f₁ f₂ hxy yn
  let Q := mirror n (x+y-1)
  let M := partners n a r c d
  have p (i : Fin n) (hi : i ∈ slice n a r) :
      i ≠ Q i ∧ M i ≠ Q i ∧ F i = M i ∧ F (Q i) = M (Q i) ∧ R (w i) (w (Q i)) := by
    have hi' := mem_slice.mp hi
    obtain ⟨u,j,hu,hj,he⟩ := hg (i.val-x) (by omega)
    obtain rfl : u = i := Fin.ext (by omega)
    have q : Q u = j := mirror_eq (by omega)
    have nt : j ∉ slice n a r := by rw [mem_slice]; omega
    have ku := (k u hi).1
    have kj := (k u hi).2 j (by omega)
    have mu : M u = F u := by simp only [M,partners,if_pos hi,mirror_eq ku]
    have mj : M j = F j := by simp only [M,partners,if_neg nt,mirror_eq kj]
    rw [q,mu,mj]
    refine ⟨by omega,?_,rfl,rfl,he⟩
    intro z
    have t := H u j (by omega) z
    rw [show u.val = x+(u.val-x) by omega,show j.val+1 = y-(u.val-x) by omega] at t
    exact e _ (by omega) t
  refine ⟨a,x+y-1,c,d,by omega,by omega,hc,hd,?_⟩
  have v : a+r ≤ n ∧ ∀ i ∈ slice n a r, i ≠ Q i ∧ M i ≠ Q i :=
    ⟨by omega,fun i hi => ⟨(p _ hi).1,(p _ hi).2.1⟩⟩
  unfold subrun
  dsimp only
  rw [if_pos v]
  exact mem_screened.mpr ⟨mem_patch.mpr ⟨hw,F,hf,
    fun i hi => ⟨(p _ hi).2.2.1,(p _ hi).2.2.2.1⟩⟩,fun i hi => (p _ hi).2.2.2.2⟩

end PolymerFolding
