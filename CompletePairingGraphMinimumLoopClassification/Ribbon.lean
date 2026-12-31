/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Guards

/-! # Chains made up of pieces of bounded defect -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
variable {α : Type*} {R : α → α → Prop} {m n B : ℕ} {u v a b : List α}

/-- Each piece of a ribbon has at least B pairs and at most two skips. -/
inductive Ribbon (R : α → α → Prop) (B : ℕ) : List α → List α → ℕ → Prop
  | single {u v : List α} {m : ℕ} : Align R u v m → B ≤ m → u.length + v.length ≤ 2*m+2 → Ribbon R B u v m
  | more {u v a b : List α} {m n : ℕ} : Ribbon R B u v m → Align R a b n → B ≤ n →
      a.length + b.length ≤ 2*n+2 → Ribbon R B (u++a) (v++b) (m+n)

theorem Ribbon.info (h : Ribbon R B u v m) (hb : 0 < B) :
    Align R u v m ∧ B ≤ m ∧ defect u v m ≤ 2*m := by
  induction h with
  | single g => exact ⟨g,by omega,by unfold defect;omega⟩
  | more _ g _ _ ih =>
    refine ⟨ih.1.join g,by omega,?_⟩
    simp only [defect,List.length_append] at *
    omega

theorem Ribbon.extend (h : Ribbon R B u v m) (g : Align R a b n)
    (la : a.length = n) (lb : b.length = n) :
    Ribbon R B (u++a) (v++b) (m+n) := by
  cases h with
  | single e => exact .single (e.join g) (by omega) (by simp only [List.length_append]; omega)
  | more p e =>
    rw [List.append_assoc,List.append_assoc,Nat.add_assoc]
    exact .more p (e.join g) (by omega) (by simp only [List.length_append];omega)

variable [Fintype α] [DecidableRel R] [Inhabited α]
def ribbons (R : α → α → Prop) [DecidableRel R] (B m : ℕ) :=
  (chains R (B+m)).filter fun p => Ribbon R B p.1 p.2 (B+m)

def ready (R : α → α → Prop) [DecidableRel R] (B m : ℕ) :=
  (ribbons R B m).filter fun p => Reveal R p.1 p.2

theorem mem_ribbons (hb : 0 < B) :
    (u,v) ∈ ribbons R B m ↔ Ribbon R B u v (B+m) := by
  refine ⟨fun h => (mem_filter.mp h).2,fun g => mem_filter.mpr ⟨?_,g⟩⟩
  obtain ⟨e,_,d⟩ := g.info hb
  exact mem_chains.mpr ⟨e,d⟩

theorem ribbon_step (hs : ∀ x y, R x y → R y x) {x : ℝ} (hx : 0 < x)
    (hb : 0 < B) (m : ℕ) :
    pairMass x (B+m) (ribbons R B m) * (pairMass x B (shortCuts R B) - charge R B x) +
      pairMass x (B+m) (ready R B m) * charge R B x ≤
        pairMass x (B+(m+B)) (ribbons R B (m+B)) := by
  rw [← Nat.add_assoc]
  apply mass_join hx _ _ _ (fun p => Needs R B p.1 p.2) (fun p => Reveal R p.1 p.2)
  · intro p hp r hr _
    obtain ⟨h,d⟩ := (mem_short hb).mp hr
    apply (mem_ribbons hb).mpr
    rw [← Nat.add_assoc]
    exact .more ((mem_ribbons hb).mp hp) h.1.1 le_rfl (by unfold defect at d; dsimp; omega)
  · intro p hp r hr
    exact join_defect (r := r) (mem_filter.mp hp).1 ((mem_short hb).mp hr).1.1.1
  · rintro ⟨u,v⟩ _ ⟨s,t⟩ hr f ⟨a,c⟩ _ ⟨p,q⟩ hg g e
    obtain ⟨h,d⟩ := (mem_short hb).mp hr
    obtain ⟨k,y⟩ := (mem_short hb).mp hg
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (u++s,v++t) = (a++p,c++q) from e)
    obtain ⟨rfl,rfl⟩ := guarded_cut hs hb h k d y f g e₁ e₂
    rw [List.append_cancel_right e₁,List.append_cancel_right e₂]

theorem ready_step (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) {x : ℝ} (hx : 0 < x) (hb : 0 < B) (m : ℕ) :
    pairMass x (B+m) (ribbons R B m) + pairMass x (B+m) (ready R B m) * ((pairingD R : ℝ)^9-1) ≤
      pairMass x ((B+m)+9) (ready R B (m+9)) := by
  obtain ⟨w,hw,hw'⟩ := marker hs hne hr
  let C := strands R 9 0
  let P : Strings α → Prop := fun r => r ≠ w
  have g : pairMass x 9 (@Finset.filter _ P (fun r => Classical.propDecidable (P r)) C) = (pairingD R : ℝ)^9-1 := by
    rw [show @Finset.filter _ P (fun r => Classical.propDecidable (P r)) C = C.erase w by ext; simp [P,and_comm],
      straight_mass hx (show C.erase w ⊆ C from erase_subset _ _),card_erase_of_mem hw,Nat.cast_sub (card_pos.mpr ⟨w,hw⟩),
      straight_card,Nat.cast_pow,Nat.cast_one]
  have h := mass_join hx (ribbons R B m) C (ready R B (m+9)) P
    (fun p => Reveal R p.1 p.2) (m := B+m) (B := 9)
  simp only [g,straight_mass hx (show C ⊆ strands R 9 0 from Subset.rfl),show C.card = _ from straight_card R 9,Nat.cast_pow,
    sub_sub_cancel,mul_one] at h
  apply h
  · intro p hp r hr' f
    obtain ⟨e,l,y⟩ := strands_full hr'
    refine mem_filter.mpr ⟨(mem_ribbons hb).mpr ?_,?_⟩
    · rw [← Nat.add_assoc]
      exact ((mem_ribbons hb).mp hp).extend e l y
    by_cases z : r = w
    · subst r; exact hw' _ _
    exact (f z).extend e l y
  · intro p hp r hr'
    exact join_defect (r := r) (mem_filter.mp hp).1 (strands_full hr').1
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
