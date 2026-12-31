/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Exposed

/-! # Synchronizing adjacent blocks with a run of aligned pairs -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Inhabited α] {R : α → α → Prop} {B : ℕ}
  {u v a c s t p q : List α}

def back (s : List α) (i : ℕ) := s.reverse[i]?.getD default

theorem back_append (s u : List α) (i : ℕ) :
    back (s++u) (u.length+i) = back s i := by
  simp [back,List.getElem?_append_right]

theorem back_end (s u : List α) {i : ℕ} (h : i < u.length) :
    back (s++u) i = back u i := by
  simp [back,List.getElem?_append_left (show i < u.reverse.length by simpa)]

/-- Count offsets from zero at the end of each strand. For some `n`, the strands pair
at matching offsets from 0 through `n + 8`. Within that window's final nine offsets
(`n` through `n + 8`), the letter of `s` at `n + 4` pairs only with the letter of `t`
at the same offset. -/
def Reveal (R : α → α → Prop) (s t : List α) :=
  ∃ n : ℕ, n+9 ≤ s.length ∧ n+9 ≤ t.length ∧
    (∀ i < n+9, R (back s i) (back t i)) ∧
    ∀ i, n ≤ i → i < n+9 → R (back s (n+4)) (back t i) → i = n+4

theorem Reveal.extend (h : Reveal R s t) (g : Align R u v B)
    (l : u.length = B) (r : v.length = B) : Reveal R (s++u) (t++v) := by
  obtain ⟨n,hs,ht,f,k⟩ := h
  simp only [Reveal,List.length_append]
  refine ⟨B+n,by omega,by omega,?_,?_⟩
  · intro i hi
    by_cases m : i < B
    · rw [back_end _ _ (m.trans_eq l.symm),back_end _ _ (m.trans_eq r.symm)]
      obtain ⟨j,hj,hj',lt,hp⟩ := g.locate l (B-1-i) (by omega)
      subst_vars
      have e : j = u.length-1-i := by omega
      subst j
      simp only [back,List.getElem?_eq_getElem (show i < u.reverse.length by simpa),
        List.getElem?_eq_getElem (show i < v.reverse.length by simp;omega),Option.getD_some,
        List.getElem_reverse]
      simpa only [List.get_eq_getElem,r] using hp
    · rw [show i = u.length+(i-B) by omega,back_append,show u.length = v.length by omega,back_append]
      exact f _ (by omega)
  · intro i hi hi' hp
    rw [show B+n+4 = u.length+(n+4) by omega,back_append,
      show i = v.length+(i-B) by omega,back_append] at hp
    have := k _ (by omega) (by omega) hp
    omega

theorem Reveal.unique (h : Reveal R s t) (g : Reveal R p q)
    (eu : s++u = p++a) (ev : t++v = q++c)
    (l : u.length ≤ a.length+2) (l' : a.length ≤ u.length+2)
    (r : v.length ≤ c.length+2) (r' : c.length ≤ v.length+2) :
    u.length + c.length = a.length + v.length := by
  obtain ⟨n,_,_,f,k⟩ := h
  obtain ⟨m,_,_,f',k'⟩ := g
  rcases le_total n m with hn|hn
  · have z := f' (u.length+n+4-a.length) (by omega)
    rw [← back_append p a,← back_append q c,← eu,← ev,
      show a.length+(u.length+n+4-a.length) = u.length+(n+4) by omega,back_append,
      show c.length+(u.length+n+4-a.length) = v.length+(c.length+u.length+n+4-a.length-v.length)
        by omega,back_append] at z
    have := k _ (by omega) (by omega) z
    omega
  · have z := f (a.length+m+4-u.length) (by omega)
    rw [← back_append s u,← back_append t v,eu,ev,
      show u.length+(a.length+m+4-u.length) = a.length+(m+4) by omega,back_append,
      show v.length+(a.length+m+4-u.length) = c.length+(v.length+a.length+m+4-u.length-c.length)
        by omega,back_append] at z
    have := k' _ (by omega) (by omega) z
    omega

/-- Charge a guard to a double skip or to an exposed single skip. -/
def Needs (R : α → α → Prop) (B : ℕ) (u v : List α) :=
  defect u v B = 2 ∨ (u.length = B+1 ∧ v.length = B ∧ ¬ Barrier R u v) ∨
    (v.length = B+1 ∧ u.length = B ∧ ¬ Barrier R v u)

theorem shifted_need (hs : ∀ x y, R x y → R y x)
    (h : MinimalBlock R B u v) (g : MinimalBlock R B a c)
    (d : defect u v B ≤ 2) (e : defect a c B ≤ 2)
    (eu : s++u = p++a) (ev : t++v = q++c)
    (hl : a.length < u.length ∨ c.length < v.length) : Needs R B u v := by
  have := h.1.1.lengths
  have := g.1.1.lengths
  unfold Needs; unfold defect at d e ⊢
  by_cases y : u.length+v.length-2*B = 2
  · exact .inl y
  right
  rcases hl with hl|hl
  · exact .inl ⟨by omega,by omega,fun b => b.safe (B := B) (by omega) (by omega)
      (risk_of_shift (by omega) (by omega) g e eu ev hl)⟩
  · exact .inr ⟨by omega,by omega,fun b => b.safe (B := B) (by omega) (by omega)
      (risk_of_shift (by omega) (by omega) (g.flip hs) (by unfold defect; omega) ev eu hl)⟩

theorem guarded_cut (hs : ∀ x y, R x y → R y x) (hb : 0 < B)
    (h : MinimalBlock R B u v) (g : MinimalBlock R B a c)
    (d : defect u v B ≤ 2) (e : defect a c B ≤ 2)
    (f : Needs R B u v → Reveal R s t) (k : Needs R B a c → Reveal R p q)
    (eu : s++u = p++a) (ev : t++v = q++c) : u = a ∧ v = c := by
  by_cases y : u.length ≤ a.length ∧ v.length ≤ c.length
  · exact cut_antichain hb g h.1.1 eu ev y.1 y.2
  by_cases z : a.length ≤ u.length ∧ c.length ≤ v.length
  · obtain ⟨rfl,rfl⟩ := cut_antichain hb h g.1.1 eu.symm ev.symm z.1 z.2
    exact ⟨rfl,rfl⟩
  have r := f (shifted_need hs h g d e eu ev (by omega))
  have w := k (shifted_need hs g h e d eu.symm ev.symm (by omega))
  have := h.1.1.lengths
  have := g.1.1.lengths
  unfold defect at d e
  have := r.unique w eu ev (by omega) (by omega) (by omega) (by omega)
  omega

end PolymerFolding
