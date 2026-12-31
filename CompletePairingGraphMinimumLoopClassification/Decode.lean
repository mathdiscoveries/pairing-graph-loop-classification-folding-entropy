/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.FrameFold
public import CompletePairingGraphMinimumLoopClassification.Shrub
public import CompletePairingGraphMinimumLoopClassification.SleeveMass

/-! # Reading labeled trees from a frame and a word -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

namespace Shrub
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {A : Finset (Strings α)} {l k B a b i j : ℕ} {z : ℕ → α} {L : Shrub α}

/-- Read every edge and loop at the cuts specified by the frame. -/
def decode (z : ℕ → α) : {a b : ℕ} → Frame l k a b → Shrub α
  | a,b,.tip i j _ _ _ => tip (front z a (i-a),rear z b (b-j)) (front z i (j-i))
  | a,b,.fork i _ j _ _ L H =>
    fork (front z a (i-a),rear z b (b-j)) (decode z L) (decode z H)

theorem read_edge {p : Strings α} {w : List α}
    (h : p.1 ++ w ++ p.2.reverse = front z a (b-a))
    (u : a+p.1.length=i) (v : i+w.length=j) (t : j+p.2.length=b) :
    p = (front z a (i-a),rear z b (b-j)) ∧ w = front z i (j-i) := by
  rw [front_decomp z (show a ≤ i by omega) (by omega : i ≤ j) (by omega : j ≤ b)] at h
  obtain ⟨g,d,r⟩ := triple_split h (by simp;omega) (by simp;omega)
  exact ⟨Prod.ext g (List.reverse_injective r),d⟩

theorem encode {f : Strings α → ℕ} (hb : 0 < B) (hk : 2*k ≤ B)
    (e : ∀ p ∈ A, ∃ m, p ∈ sleeves R B m ∧ f p=3*B+m)
    (g : L.good A l) (h : L.word = front z a (b-a)) (p : a ≤ b) :
    ∃ T : Frame l k a b, Built R B z T (L.pairs f) ∧ decode z T = L := by
  induction L generalizing a b with
  | tip u w =>
    rw [good] at g
    obtain ⟨m,r,t⟩ := e _ g.1
    have d := (sleeve_info hb r).1.lengths
    rw [word] at h
    have q := congrArg List.length h
    simp only [List.length_append,List.length_reverse,front_len] at q
    let i := a+u.1.length
    let j := i+w.length
    obtain ⟨s,y⟩ := read_edge h (rfl : a+u.1.length=i) (show i+w.length=j by rfl) (by dsimp [j,i];omega)
    refine ⟨.tip i j (by unfold i;omega) (by unfold j i;omega) (by unfold j;omega),?_,?_⟩
    · rw [Built,pairs,← s]
      exact ⟨m,r,t⟩
    · rw [decode,← s,← y]
  | fork u L H il ir =>
    rw [good] at g
    obtain ⟨m,r,t⟩ := e _ g.1
    have d := (sleeve_info hb r).1.lengths
    rw [word] at h
    have q := congrArg List.length h
    simp only [List.length_append,List.length_reverse,front_len] at q
    let i := a+u.1.length
    let c := i+L.word.length
    let j := c+H.word.length
    obtain ⟨s,y⟩ := read_edge h (rfl : a+u.1.length=i)
      (show i+(L.word++H.word).length=j by simp [j,c,Nat.add_assoc]) (by unfold j c i;omega)
    have v : L.word = front z i (c-i) ∧ H.word = front z c (j-c) := by
      have yy := front_split (y.trans (congrArg (front z i)
        (show j-i=(L.word++H.word).length by simp [j,c];omega)))
      simpa only [j,c,Nat.add_sub_cancel_left] using yy
    obtain ⟨P,hp,ep⟩ := il g.2.1 v.1 (by unfold c;omega)
    obtain ⟨Q,hq,eq⟩ := ir g.2.2 v.2 (by unfold j;omega)
    refine ⟨.fork i c j (by unfold i;omega) (by unfold j c i;omega) P Q,?_,?_⟩
    · rw [Built,pairs,← s]
      exact ⟨m,_,_,r,hp,hq,by rw [t]⟩
    · rw [decode,← s,ep,eq]

end Shrub
end PolymerFolding
