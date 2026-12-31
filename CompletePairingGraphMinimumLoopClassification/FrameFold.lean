/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Mates
public import CompletePairingGraphMinimumLoopClassification.Concat

/-! # Every word in a protected frame admits the required fold and runs -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  [Inhabited α] {a i j b k m n r B l : ℕ} {w : Fin n → α} {E : Arcs}

theorem stack_runs (g : Stack E a b B) (h : Labels R (extendWord w) E) (u : b ≤ n)
    (p : a ≤ i) (q : i+k ≤ a+B) (e : i+j=a+b) :
    Frame.Runs (links R w) k i j := by
  have := g.1
  refine ⟨by omega,fun t ht => ?_⟩
  have z := h _ _ (g.2 (i+t) (by omega) (by omega))
  rw [show a+b-1-(i+t)=j-t-1 by omega] at z
  refine ⟨⟨i+t,by omega⟩,⟨j-t-1,by omega⟩,rfl,by simp;omega,?_⟩
  simpa only [extendWord,dif_pos (show i+t < n by omega),dif_pos (show j-t-1 < n by omega)] using z

theorem sleeve_runs (hb : 0 < B) (hk : 2*k ≤ B) (p : a ≤ i) (q : j ≤ b) (s : i ≤ j)
    (u : b ≤ n) (g : (front (extendWord w) a (i-a),rear (extendWord w) b (b-j)) ∈ sleeves R B m) :
    Frame.Runs (links R w) k a b ∧ Frame.Runs (links R w) k (i-k) (j+k) := by
  have := sleeve_width hb p q g
  obtain ⟨E,f,e,_⟩ := sleeve_shape hb p q s g
  exact ⟨stack_runs f.2.2.1 e u le_rfl (by omega) rfl,
    stack_runs f.2.2.2 e (by omega) (by omega) (by omega) (by omega)⟩

theorem Built.fits {T : Frame l k a b} (g : Built R B (extendWord w) T m) (hb : 0 < B)
    (hk : 2*k ≤ B) (u : b ≤ n) : Frame.fits (links R w) T := by
  induction T generalizing m with
  | tip =>
    rw [Built] at g
    obtain ⟨_,e,_⟩ := g
    rw [Frame.fits]
    exact sleeve_runs hb hk (by omega) (by omega) (by omega) u e
  | fork i h j hi hj L H il ir =>
    rw [Built] at g
    obtain ⟨_,_,_,e,f,d,_⟩ := g
    have := L.width
    have := H.width
    obtain ⟨a,b⟩ := sleeve_runs hb hk (by omega) (by omega) (by omega) u e
    rw [Frame.fits]
    exact ⟨a,b,il f (by omega),ir d (by omega)⟩

omit [Inhabited α] in
theorem Built.fold {T : Frame l k a b} {z : ℕ → α} (g : Built R B z T m) (hb : 0 < B) :
    Realized R l m (front z a (b-a)) := by
  induction T generalizing m with
  | @tip a b i j hi hj e =>
    rw [Built] at g
    obtain ⟨_,f,rfl⟩ := g
    rw [front_decomp z (show a ≤ i by omega) (show i ≤ j by omega) (show j ≤ b by omega)]
    have q := (sleeve_info hb f).1.realize (front z i (j-i))
    simpa only [front_len,show j-i=l by omega] using q
  | @fork a b i h j hi hj L H il ir =>
    rw [Built] at g
    obtain ⟨_,_,_,e,f,d,rfl⟩ := g
    have := L.width
    have := H.width
    rw [front_decomp z (show a ≤ i by omega) (show i ≤ j by omega) (show j ≤ b by omega)]
    apply (sleeve_info hb e).1.around
    · rw [show j-i=h-i+(j-h) by omega,front_add,show i+(h-i)=h by omega]
      exact (il f).concat (ir d)
    · rw [front_len];omega

theorem get_front (z : ℕ → α) (i : Fin (front z a n).length) :
    (front z a n).get i = z (a+i.val) := by
  induction n generalizing a with
  | zero => simp [front] at i;exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨x,hx⟩ := i
    cases x with
    | zero => simp [front]
    | succ x =>
      simp only [front,List.length_cons,Nat.succ_lt_succ_iff] at hx
      simpa [front,Nat.add_assoc,Nat.add_comm 1] using ih (a := a+1) ⟨x,hx⟩

theorem frame_accepts {T : Frame l k 0 n} (hw : w ∈ frameWords R B m T)
    (hb : 0 < B) : ∃ M, IsFold R l w M ∧ M.card=m := by
  obtain ⟨M,h,g⟩ := (Finset.mem_filter.mp hw).2.fold hb
  let f (i : Fin (front (extendWord w) 0 (n-0)).length) : Fin n := ⟨i.val,by simpa using i.isLt⟩
  obtain ⟨s,t⟩ := translate_fold (w' := w) h 0 f (by simp [f])
    (fun i => by rw [get_front,Nat.zero_add];exact (extendWord_eq w (f i)).symm)
  exact ⟨_,s,t.trans g⟩

end PolymerFolding
