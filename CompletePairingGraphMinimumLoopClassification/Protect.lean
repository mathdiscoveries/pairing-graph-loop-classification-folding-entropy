/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Sleeve

/-! # Realizing protected edges and changing the labels -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {a i j b k m B : ℕ} {w : ℕ → α} {u v : List α}

theorem sleeve_info (hb : 0 < B) (h : (u,v) ∈ sleeves R B m) :
    Align R u v (3*B+m) ∧ u.length+v.length ≤ 8*B+4*m := by
  obtain ⟨⟨⟨s,t⟩,⟨p,q⟩,⟨x,y⟩⟩,g,e⟩ := mem_image.mp h
  simp only [dress,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  simp only [mem_product] at g
  obtain ⟨a,l,r⟩ := strands_full g.1
  obtain ⟨b,_,d⟩ := ((mem_filter.mp g.2.1).2).info hb
  obtain ⟨c,i,j⟩ := strands_full g.2.2
  simp only [defect,List.length_append] at *
  exact ⟨by rw [show 3*B+m=B+(B+m)+B by omega];exact (a.join b).join c,by omega⟩

set_option maxHeartbeats 800000 in
theorem sleeve_shape (hb : 0 < B) (hu : a ≤ i) (hv : j ≤ b) (s : i ≤ j)
    (h : (front w a (i-a),rear w b (b-j)) ∈ sleeves R B m) :
    ∃ E, EdgeShape E B a i j b ∧ Labels R w E ∧
      ∀ z : ℕ → α, Labels R z E → (front z a (i-a),rear z b (b-j)) ∈ sleeves R B m := by
  obtain ⟨⟨⟨u,v⟩,⟨p,q⟩,⟨x,y⟩⟩,g,e⟩ := mem_image.mp h
  simp only [dress,Prod.mk.injEq] at e
  simp only [mem_product] at g
  obtain ⟨_,l,r⟩ := strands_full g.1
  obtain ⟨_,f,t⟩ := strands_full g.2.2
  change u.length=B at l
  change v.length=B at r
  change x.length=B at f
  change y.length=B at t
  have ha := congrArg List.length e.1
  have hz := congrArg List.length e.2
  simp only [List.length_append,front_len,rear_len] at ha hz
  obtain ⟨U,X⟩ := front_split (e.1.trans (congrArg (front w a)
    (show i-a=(u++p++x).length by simpa only [List.length_append] using ha.symm)))
  obtain ⟨V,Y⟩ := rear_split (e.2.trans (congrArg (rear w b)
    (show b-j=(v++q++y).length by simpa only [List.length_append] using hz.symm)))
  obtain ⟨U,P⟩ := front_split U
  obtain ⟨V,Q⟩ := rear_split V
  rw [l] at P
  rw [r] at Q
  rw [List.length_append,show a+(u.length+p.length)=i-B by omega] at X
  rw [List.length_append,show b-(v.length+q.length)=j+B by omega] at Y
  obtain ⟨E,hE,bE,sE,lE,eE⟩ := straight_tiles g.1 U V rfl
    (show b-B+B=b by omega) (by omega)
  obtain ⟨F,hF,bF,lF,eF⟩ := ((mem_filter.mp g.2.1).2).tiles P Q
    (show a+B+p.length=i-B by omega) (show j+B+q.length=b-B by omega) (by omega)
  obtain ⟨G,hG,bG,sG,lG,eG⟩ := straight_tiles g.2.2 X Y
    (show i-B+B=i by omega) rfl s
  refine ⟨Merge (Merge E F) G,⟨?_,(bE.join bF).join bG,
    sE.weaken (fun _ _ e => Or.inl (Or.inl e)),sG.weaken (fun _ _ => Or.inr)⟩,
    labels_merge.mpr ⟨labels_merge.mpr ⟨lE,lF⟩,lG⟩,?_⟩
  · exact (hE.join hF (by omega) (by omega) (by omega) (by omega)).join hG
      (by omega) (by omega) s (by omega)
  · intro z w'
    letI : Inhabited α := ⟨w 0⟩
    obtain ⟨ef,gg⟩ := labels_merge.mp w'
    obtain ⟨ee,ff⟩ := labels_merge.mp ef
    refine mem_image.mpr ⟨((front z a B,rear z b B),(front z (a+B) p.length,rear z (b-B) q.length),
      (front z (i-B) B,rear z (j+B) B)),mem_product.mpr ⟨eE z ee,mem_product.mpr
      ⟨(mem_ribbons hb).mpr (eF z ff),eG z gg⟩⟩,?_⟩
    rw [show i-a=B+p.length+B by omega,show b-j=B+q.length+B by omega,
      front_add,rear_add,front_add,rear_add,show a+(B+p.length)=i-B by omega,
      show b-(B+q.length)=j+B by omega]
    rfl

end PolymerFolding
