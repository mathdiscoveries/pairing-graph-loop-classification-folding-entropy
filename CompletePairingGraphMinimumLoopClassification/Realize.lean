/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Mass
public import CompletePairingGraphMinimumLoopClassification.Outer

/-! # Realizing alignments as noncrossing matchings around a loop -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {m n l : ℕ} {u v w : List α}

def Realized (R : α → α → Prop) (l m : ℕ) (w : List α) :=
  ∃ M, IsFold R l w.get M ∧ M.card = m

theorem Realized.pad (h : Realized R l m w) (s t : List α) :
    Realized R l m (s ++ w ++ t) := by
  obtain ⟨M,h,g⟩ := h
  let f (i : Fin w.length) : Fin (s++w++t).length :=
    ⟨s.length+i.val,by simp; omega⟩
  obtain ⟨a,c⟩ := translate_fold (w' := (s++w++t).get) h s.length f (fun _ => rfl)
    (fun i => by simp only [f,List.get_eq_getElem,List.getElem_append_left
      (show s.length+i.val < (s++w).length by simp),List.getElem_append_right
      (show s.length ≤ s.length+i.val by omega),Nat.add_sub_cancel_left])
  exact ⟨_,a,c.trans g⟩

theorem Realized.wrap (h : Realized R l m w) (hw : l ≤ w.length)
    {a b : α} (e : R a b) : Realized R l (m+1) (a::(w++[b])) := by
  apply surround (R := R) (m := m) ⟨w.get,h⟩ hw (by simp) (a::(w++[b])).get
  · intro i
    simp [Nat.add_comm 1,List.getElem_append_left]
  · simpa using e

theorem Align.realize (h : Align R u v m) (w : List α) :
    Realized R w.length m (u++w++v.reverse) := by
  induction h with
  | nil => exact ⟨∅,⟨fun _ h => False.elim (Finset.notMem_empty _ h),fun _ h => False.elim (Finset.notMem_empty _ h)⟩,rfl⟩
  | left x _ ih => simpa using ih.pad [x] []
  | right y _ ih => simpa using ih.pad [] [y]
  | step e _ ih => simpa using ih.wrap (by simp; omega) e

theorem Realized.accepted (h : Realized R l m w) (e : w.length = n) :
    ∃ a : Accepted R l m n, List.ofFn a.val = w := by
  subst n
  exact ⟨⟨w.get,h⟩,List.ofFn_get _⟩

variable [Fintype α] [Inhabited α] [DecidableRel R]

theorem chain_card (l m j : ℕ) (R : α → α → Prop) [DecidableRel R] :
    ((chains R m).filter fun p => defect p.1 p.2 m = j).card ≤
      (4*m+1)*N_fold R l m (j+l) := by
  let w := List.replicate l (default : α)
  have hw : w.length = l := List.length_replicate
  let A := (chains R m).filter fun p => defect p.1 p.2 m = j
  have f (p : A) : ∃ a : Fin (4*m+1) × Accepted R l m (2*m+(j+l)),
      a.1.val = p.val.1.length ∧ List.ofFn a.2.val = p.val.1++w++p.val.2.reverse := by
    obtain ⟨⟨u,v⟩,hp⟩ := p
    obtain ⟨g,e⟩ := Finset.mem_filter.mp hp
    obtain ⟨h,d⟩ := mem_chains.mp g
    change defect u v m = j at e
    have := h.lengths
    unfold defect at d e
    have b := h.realize w
    rw [hw] at b
    obtain ⟨a,ha⟩ := b.accepted (n := 2*m+(j+l)) (by simp [hw]; omega)
    exact ⟨(⟨u.length,by omega⟩,a),rfl,ha⟩
  choose F hF using f
  have fi : Function.Injective F := by
    intro p q e
    obtain ⟨l₁,a⟩ := hF p
    obtain ⟨l₂,b⟩ := hF q
    rw [e,l₂] at l₁
    rw [e,b] at a
    have h := congrArg (List.take q.val.1.length) a
    rw [List.append_assoc,List.append_assoc,List.take_left,l₁,List.take_left] at h
    rw [h] at a
    exact Subtype.ext (Prod.ext h.symm (List.reverse_injective
      (List.append_cancel_left a).symm))
  have y := Nat.card_le_card_of_injective F fi
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe,Nat.card_eq_fintype_card,
    Fintype.card_fin] at y
  exact y

end PolymerFolding
