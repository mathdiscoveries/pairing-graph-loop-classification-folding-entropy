/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Mass

/-! # Lower recurrences for all chains and for chains exposing a guard -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset

variable {α : Type*} [Fintype α] [Inhabited α] {R : α → α → Prop} [DecidableRel R]
  {m B : ℕ} {x : ℝ} {u v : List α}

def guarded (R : α → α → Prop) [DecidableRel R] (m : ℕ) :=
  (chains R m).filter fun p => Reveal R p.1 p.2

def shortCuts (R : α → α → Prop) [DecidableRel R] (B : ℕ) :=
  (range 3).biUnion (blocks R B)

theorem mem_short (hb : 0 < B) : (u,v) ∈ shortCuts R B ↔
    MinimalBlock R B u v ∧ defect u v B ≤ 2 := by
  simp only [shortCuts,mem_biUnion,mem_blocks hb,mem_range]
  exact ⟨fun ⟨_,h,g,e⟩ => ⟨g,by omega⟩,fun ⟨g,d⟩ => ⟨_,Nat.lt_succ_of_le d,g,rfl⟩⟩

theorem join_defect {p r : Strings α} (h : p ∈ chains R m) (g : Align R r.1 r.2 B) :
    defect (p.1++r.1) (p.2++r.2) (m+B) = defect p.1 p.2 m + defect r.1 r.2 B := by
  have := (mem_chains.mp h).1.lengths
  have := g.lengths
  simp only [defect,List.length_append]
  omega

theorem append_chain {p r : Strings α} (h : p ∈ chains R m) (g : Align R r.1 r.2 B)
    (d : defect r.1 r.2 B ≤ 2*B) : joinStrands (p,r) ∈ chains R (m+B) := by
  obtain ⟨f,e⟩ := mem_chains.mp h
  refine mem_chains.mpr ⟨f.join g,?_⟩
  rw [join_defect (r := r) h g]
  omega

def charge (R : α → α → Prop) [DecidableRel R] (B : ℕ) (x : ℝ) :=
  pairMass x B ((shortCuts R B).filter fun p => Needs R B p.1 p.2)

theorem chain_step_lower (hs : ∀ x y, R x y → R y x) (hx : 0 < x) (hb : 0 < B) (m : ℕ) :
    pairMass x m (chains R m) * (pairMass x B (shortCuts R B) - charge R B x) +
      pairMass x m (guarded R m) * charge R B x ≤ pairMass x (m+B) (chains R (m+B)) := by
  apply mass_join hx _ _ _ (fun p => Needs R B p.1 p.2) (fun p => Reveal R p.1 p.2)
  · intro p hp r hr _
    obtain ⟨h,d⟩ := (mem_short hb).mp hr
    exact append_chain hp h.1.1 (by omega)
  · intro p hp r hr
    exact join_defect (r := r) hp ((mem_short hb).mp hr).1.1.1
  · rintro ⟨u,v⟩ _ ⟨s,t⟩ hr f ⟨a,c⟩ _ ⟨p,q⟩ hg g e
    obtain ⟨h,d⟩ := (mem_short hb).mp hr
    obtain ⟨k,y⟩ := (mem_short hb).mp hg
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (u++s,v++t) = (a++p,c++q) from e)
    obtain ⟨rfl,rfl⟩ := guarded_cut hs hb h k d y f g e₁ e₂
    rw [List.append_cancel_right e₁,List.append_cancel_right e₂]

theorem marker (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) :
    ∃ p ∈ strands R 9 0, ∀ s t, Reveal R (s++p.1) (t++p.2) := by
  obtain ⟨a,b,c,d,hab,hcd,hac⟩ := forbidden_pair hs hne hr
  have h := hs _ _ hcd
  refine ⟨([d,d,d,d,a,d,d,d,d],[c,c,c,c,b,c,c,c,c]),straight_mem
    (.step h (.step h (.step h (.step h (.step hab (.step h (.step h (.step h (.step h .nil)))))))))
      rfl rfl,fun s t => ⟨0,by simp,by simp,?_,?_⟩⟩
  · intro i hi
    rw [back_end _ _ hi,back_end _ _ hi]
    interval_cases i <;> first | exact h | exact hab
  · intro i _ hi
    rw [back_end _ _ (by simp),back_end _ _ hi]
    interval_cases i <;> first | exact fun _ => rfl | exact fun g => (hac g).elim

theorem straight_mass (hx : 0 < x) {A : Finset (Strings α)} (h : A ⊆ strands R B 0) :
    pairMass x B A = A.card := by
  unfold pairMass
  rw [sum_congr rfl (g := fun _ => (1:ℝ)),sum_const,nsmul_eq_mul,mul_one]
  intro p hp
  obtain ⟨_,l,r⟩ := strands_full (h hp)
  simp [defect,l,r,two_mul]

theorem guard_lower (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hx : 0 < x) (m : ℕ) :
    pairMass x m (chains R m) + pairMass x m (guarded R m) * ((pairingD R : ℝ)^9-1) ≤
      pairMass x (m+9) (guarded R (m+9)) := by
  obtain ⟨w,hw,hw'⟩ := marker hs hne hr
  let C := strands R 9 0
  let P : Strings α → Prop := fun r => r ≠ w
  have g : pairMass x 9 (@Finset.filter _ P (fun r => Classical.propDecidable (P r)) C) = (pairingD R : ℝ)^9-1 := by
    rw [show @Finset.filter _ P (fun r => Classical.propDecidable (P r)) C = C.erase w by ext; simp [P,and_comm],
      straight_mass hx (show C.erase w ⊆ C from erase_subset _ _),card_erase_of_mem hw,Nat.cast_sub (card_pos.mpr ⟨w,hw⟩),
      straight_card,Nat.cast_pow,Nat.cast_one]
  have h := mass_join hx (chains R m) C (guarded R (m+9)) P
    (fun p => Reveal R p.1 p.2) (m := m) (B := 9)
  simp only [g,straight_mass hx (show C ⊆ strands R 9 0 from Subset.rfl),show C.card = _ from straight_card R 9,Nat.cast_pow,
    sub_sub_cancel,mul_one] at h
  apply h
  · intro p hp r hr' f
    obtain ⟨e,l,y⟩ := strands_full hr'
    refine mem_filter.mpr ⟨append_chain hp e (by simp [defect,l,y]),?_⟩
    by_cases z : r = w
    · subst r; exact hw' _ _
    exact (f z).extend e l y
  · intro p hp r hr'
    exact join_defect (r := r) hp (strands_full hr').1
  · rintro ⟨u,v⟩ _ ⟨a,b⟩ h₁ _ ⟨s,t⟩ _ ⟨c,d⟩ h₂ _ he
    obtain ⟨_,la,lb⟩ := strands_full h₁
    obtain ⟨_,lc,ld⟩ := strands_full h₂
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (u++a,v++b) = (s++c,t++d) from he)
    have eq {p q i j : List α} (e : p++i = q++j) (l : i.length = j.length) :
        p = q ∧ i = j := by
      have y := congrArg List.length e
      simp only [List.length_append] at y
      have z := congrArg (List.take p.length) e
      rw [List.take_left,show p.length = q.length by omega,List.take_left] at z
      subst q
      exact ⟨rfl,List.append_cancel_left e⟩
    obtain ⟨rfl,rfl⟩ := eq e₁ (by omega)
    obtain ⟨rfl,rfl⟩ := eq e₂ (by omega)
    rfl

end PolymerFolding
