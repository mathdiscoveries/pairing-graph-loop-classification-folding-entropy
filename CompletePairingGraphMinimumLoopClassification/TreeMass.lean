/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Fixed
public import CompletePairingGraphMinimumLoopClassification.Population

/-! # Tree mass under a supporting exponential bound -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
namespace Shrub
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  [Inhabited α] {A : Finset (Strings α)} {l k B m n r s N : ℕ} {x z : ℝ}

theorem mass_bound {f : Strings α → ℕ}
    (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (hr : 2 ≤ (adjacency R).rank)
    (hp : 0 < r) (hl : l ≤ 4) (hk : 2*(256*r) ≤ B)
    (hn : (2*(N:ℝ)+1)^4 * decay α^r ≤ 1/2)
    (e : ∀ p ∈ A, ∃ u, p ∈ sleeves R B u ∧ f p=3*B+u)
    (hx : 0 < x) (hz : 0 < z)
    (cap : ∀ m s : ℕ, 0 < m → l ≤ s → (N_fold R l m s : ℝ)*x^s*z^m ≤ 1)
    (S : Finset (Shrub α)) (g : ∀ L ∈ S, L.good A l ∧ L.word.length ≤ N) :
    ∑ L ∈ S, L.mass f z x ≤ 2*((N:ℝ)+1)^2 := by
  have info (p) (h : p ∈ A) : 0 < f p ∧ 2*f p ≤ p.1.length+p.2.length := by
    obtain ⟨u,t,d⟩ := e _ h
    have := (sleeve_info (by omega) t).1.lengths
    omega
  let F (L : Shrub α) := (L.pairs f,L.word.length-2*L.pairs f)
  let I := range (N+1) ×ˢ range (N+1)
  have hm (L : Shrub α) (h : L ∈ S) : F L ∈ I := by
    have := (g _ h).2
    have := (mass_eq z x (g _ h).1 info).2.1
    simp only [F,I,mem_product,mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to (t := I) (g := F) hm]
  apply le_trans (b := ∑ _i ∈ I, (2 : ℝ))
  · apply sum_le_sum
    rintro ⟨m,s⟩ _
    let U := S.filter fun L => F L=(m,s)
    change ∑ L ∈ U, L.mass f z x ≤ 2
    have H (L) (h : L ∈ U) : L.good A l ∧ L.pairs f=m ∧ L.word.length=2*m+s ∧
        L.mass f z x = x^s*z^m ∧ 0 < m ∧ l ≤ s ∧ 2*m+s ≤ N := by
      obtain ⟨a,b⟩ := mem_filter.mp h
      obtain ⟨q,t⟩ := g L a
      obtain ⟨d,u,y⟩ := mass_eq z x q info
      simp only [F,Prod.mk.injEq] at b
      rw [b.2,b.1,mul_comm] at y
      exact ⟨q,b.1,by omega,y,by omega,by omega,by omega⟩
    rcases U.eq_empty_or_nonempty with p|⟨L,p⟩
    · simp [p]
    obtain ⟨_,_,_,_,d,u,y⟩ := H L p
    have h0 := (stable_contraction (ι := Fin 1) hs hne hr).1
    have hh : (2*((2*m+s:ℕ):ℝ)+1)^4 * decay α^r ≤ 1/2 := by
      have : ((2*m+s:ℕ):ℝ) ≤ N := by exact_mod_cast y
      apply le_trans _ hn
      gcongr
    have c := fixed_size hs hne hr hp hl hk hh e U (fun L t =>
      ⟨(H L t).1,(H L t).2.1,(H L t).2.2.1⟩)
    rw [sum_congr rfl (g := fun _ => x^s*z^m) (fun L t => (H L t).2.2.2.1),
      sum_const,nsmul_eq_mul]
    calc
      _ ≤ 2*(N_fold R l m s : ℝ)*(x^s*z^m) := by gcongr
      _ = 2*((N_fold R l m s : ℝ)*x^s*z^m) := by ring
      _ ≤ 2 := by linarith [cap m s d u]
  · simp only [sum_const,I,card_product,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

end Shrub
end PolymerFolding
