/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Built
public import CompletePairingGraphMinimumLoopClassification.Recovery

/-! # Passing from absolute arcs to a finite involution -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  [Inhabited α] {a i j b k m n r B l : ℕ} {w : Fin n → α} {E : Arcs}

def extendWord (w : Fin n → α) (x : ℕ) := if p : x < n then w ⟨x,p⟩ else default

@[simp] theorem extendWord_eq (w : Fin n → α) (i : Fin n) : extendWord w i.val = w i :=
  by simp [extendWord]

def mates (E : Arcs) (n : ℕ) (x : Fin n) :=
  if h : ∃ y : Fin n, Touch E x.val y.val then h.choose else x

theorem mate_eq (f : UniqueArcs E) {x y : Fin n} (h : Touch E x.val y.val) :
    mates E n x = y := by
  have u : ∃ z : Fin n, Touch E x.val z.val := ⟨y,h⟩
  rw [mates,dif_pos u]
  exact Fin.ext (f _ _ _ u.choose_spec h)

theorem mate_touch (x : Fin n) (h : x ≠ mates E n x) : Touch E x.val (mates E n x).val := by
  unfold mates at *
  split at *
  · rename_i u;rw [dif_pos u];exact u.choose_spec
  · contradiction

theorem mate_inv (f : UniqueArcs E) (n : ℕ) : Function.Involutive (mates E n) := by
  intro x
  by_cases h : x = mates E n x
  · exact (congrArg _ h.symm).trans h.symm
  exact mate_eq f (Or.symm (mate_touch x h))

theorem mate_lined (f : Within E 0 n) (hr : 0 < r) (d : Broad E 0 n r) :
    Lined (mates E n) r := by
  intro x hx
  obtain ⟨a,c,p,q,g⟩ := d.2 x (x+16*r) (by omega) hx (by omega)
  refine ⟨a,c,p,q,?_,?_⟩
  · obtain ⟨j,h,t⟩ := g a le_rfl (by omega)
    have := f.point (Or.symm h)
    omega
  · intro i hi
    have := mem_slice.mp hi
    obtain ⟨j,h,t⟩ := g i.val (by omega) (by omega)
    have := f.point (Or.symm h)
    rw [mate_eq f.1 (y := ⟨j,by omega⟩) h]
    exact t

def frameWords (R : α → α → Prop) [DecidableRel R] (B m : ℕ) (T : Frame l k 0 n) :=
  Finset.univ.filter fun w : Fin n → α => Built R B (extendWord w) T m

theorem regular_frame (hs : ∀ x y, R x y → R y x) (hr : 0 < r) (hl : l ≤ 4)
    (hk : 2*(256*r) ≤ B) (T : Frame l (256*r) 0 n) :
    Regular R (frameWords R B m T) T := by
  intro w hw
  obtain ⟨E,f,t,p,e,g⟩ := (Finset.mem_filter.mp hw).2.shape (by omega) hk hl
  refine ⟨mates E n,⟨mate_inv f.1 n,?_,?_⟩,mate_lined f hr (t _ hr (by omega)),
    mate_lined f (by omega) (t _ (by omega) (by omega)),?_⟩
  · apply mem_compatible.mpr
    refine ⟨fun i h => ?_,fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    rcases mate_touch i h with d|d
    · simpa using e _ _ d
    · apply hs;simpa using e _ _ d
  · intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,g _ ?_⟩
    intro x y u
    have := f.2 _ _ u
    let a : Fin n := ⟨x,by omega⟩
    let b : Fin n := ⟨y,by omega⟩
    have h : mates E n a = b := mate_eq f.1 (Or.inl u)
    have q := (mem_compatible.mp hz).1 a (by rw [h];intro d;have q := congrArg Fin.val d;change x=y at q;omega)
    rw [h] at q
    exact
      (show R (extendWord z a.val) (extendWord z b.val) by simpa using q)
  · rintro i j h rfl
    rcases mate_touch i (by omega : i ≠ mates E n i) with u|u
    · exact p _ _ u
    · have := f.2 _ _ u;omega

end PolymerFolding
