/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Realize
public import CompletePairingGraphMinimumLoopClassification.Read

/-! # Concatenating and surrounding realized words -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {a b i j l m n : ℕ}
  {u v w : List α}

theorem Realized.concat (hu' : Realized R l m u) (hv' : Realized R l n v) :
    Realized R l (m+n) (u++v) := by
    obtain ⟨P,hP,hp⟩ := hu'
    obtain ⟨Q,hQ,hq⟩ := hv'
    let f (i : Fin u.length) : Fin (u++v).length := ⟨i.val,by simp;omega⟩
    let g (i : Fin v.length) : Fin (u++v).length := ⟨u.length+i.val,by simp⟩
    let U := P.image (Prod.map f f)
    let V := Q.image (Prod.map g g)
    obtain ⟨hu,hcu⟩ := translate_fold (w' := (u++v).get)
      hP 0 f (by simp [f]) (fun i => by simp [f,List.getElem_append_left])
    obtain ⟨hv,hcv⟩ := translate_fold (w' := (u++v).get)
      hQ u.length g (by simp [g]) (fun i => by simp [g,List.getElem_append_right])
    have sep (x) (hx : x ∈ U) (y) (hy : y ∈ V) :
        x.1 < y.1 ∧ x.1 < y.2 ∧ x.2 < y.1 ∧ x.2 < y.2 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      simp only [Prod.map_fst, Prod.map_snd, Fin.lt_def, f,g,Fin.val_castAdd,Fin.val_natAdd]
      omega
    have hd : Disjoint U V := Finset.disjoint_left.mpr fun x hx hy =>
      lt_irrefl _ (sep x hx x hy).1
    refine ⟨U ∪ V, ⟨?_,?_⟩, by rw [Finset.card_union_of_disjoint hd, hcu,hcv,hp,hq]⟩
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (hu.1 x) (hv.1 x)
    · intro x hx y hy hn
      rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
      · exact hu.2 x hx y hy hn
      · obtain ⟨h1,h2,h3,h4⟩ := sep x hx y hy
        exact ⟨h1.ne,h2.ne,h3.ne,h4.ne,fun e => h3.not_ge e.2.1.le⟩
      · obtain ⟨h1,h2,h3,h4⟩ := sep y hy x hx
        exact ⟨h1.ne',h3.ne',h2.ne',h4.ne',fun e => h1.not_ge e.1.le⟩
      exact hv.2 x hx y hy hn

theorem Align.around (h : Align R u v m) (g : Realized R l n w) (hw : l ≤ w.length) :
    Realized R l (m+n) (u++w++v.reverse) := by
  induction h with
  | nil => simpa using g
  | left x _ ih => simpa using ih.pad [x] []
  | right y _ ih => simpa using ih.pad [] [y]
  | step e _ ih => simpa [Nat.succ_add] using ih.wrap (by simp;omega) e

theorem front_rear (z : ℕ → α) (p : a ≤ b) : front z a (b-a) = (rear z b (b-a)).reverse := by
  generalize he : b-a=n
  induction n generalizing b with
  | zero => simp [front,rear]
  | succ n ih =>
    rw [front_add,rear,List.reverse_cons,ih (b := b-1) (by omega) (by omega),
      show a+n=b-1 by omega,front,front]

theorem front_decomp (z : ℕ → α) (p : a ≤ i) (q : i ≤ j) (s : j ≤ b) :
    front z a (b-a) = front z a (i-a) ++ front z i (j-i) ++ (rear z b (b-j)).reverse := by
  rw [show b-a=i-a+(j-i)+(b-j) by omega,front_add,front_add,
    show a+(i-a+(j-i))=j by omega,show a+(i-a)=i by omega,front_rear z s]

end PolymerFolding
