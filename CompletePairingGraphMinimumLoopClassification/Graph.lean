/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Algebra
public import Mathlib.Analysis.Matrix.Spectrum

/-! # Structural and spectral tests for the three pairing classes -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem degree_card (R : α → α → Prop) [DecidableRel R] (x : α) :
    degree R x = (Finset.univ.filter (R x)).card := by simp [degree]

theorem edge_degree {x y : α} (h : R x y) : 0 < degree R x := by
  rw [degree_card]
  exact Finset.card_pos.mpr ⟨y, by simp [h]⟩

theorem edges_pos (hne : ∃ x y, R x y) : 0 < pairingD R := by
  obtain ⟨x,y,h⟩ := hne
  exact (edge_degree h).trans_le (Finset.single_le_sum (f := degree R)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))

theorem bulge_test (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) :
    0 ≤ pairingB R ∧ ((∀ x y, R x y) ↔ pairingB R = 0) := by
  have hd (x : α) : degree R x ≤ Fintype.card α := by
    rw [degree_card]
    exact Finset.card_le_univ _
  have hn (x : α) (_ : x ∈ Finset.univ) :
      0 ≤ (degree R x : ℝ) * (Fintype.card α - (degree R x : ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hd x))
  refine ⟨div_nonneg (Finset.sum_nonneg hn) (by positivity), ?_⟩
  constructor
  · intro h
    simp [pairingB, degree, h]
  intro h
  have hp := edges_pos hne
  have hsum := (div_eq_zero_iff.mp h).resolve_right (by positivity)
  have fill (x y : α) (hxy : R x y) (z : α) : R x z := by
    have e := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsum x (Finset.mem_univ x)
    have hx := edge_degree hxy
    have ec : Fintype.card α = degree R x := by
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))
    rw [degree_card] at ec
    have hu := Finset.eq_univ_of_card (s := Finset.univ.filter (R x)) ec.symm
    exact (Finset.mem_filter.mp (hu.symm ▸ Finset.mem_univ z : z ∈ Finset.univ.filter (R x))).2
  obtain ⟨x,y,hxy⟩ := hne
  exact fun a b => fill a x (hs x a (fill x y hxy a)) b

/-- A missing cross-edge on the support gives a triangular minor of order two. -/
theorem support_test (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) :
    (adjacency R).rank ≤ 1 ↔
      ∃ S : Finset α, S.Nonempty ∧ ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S := by
  constructor
  · intro h
    let S := Finset.univ.filter fun x => ∃ y, R x y
    have hS (x : α) : x ∈ S ↔ ∃ y, R x y := by simp [S]
    obtain ⟨a,b,hab⟩ := hne
    refine ⟨S, ⟨a, (hS a).mpr ⟨b,hab⟩⟩, fun x y =>
      ⟨fun e => ⟨(hS x).mpr ⟨y,e⟩, (hS y).mpr ⟨x,hs x y e⟩⟩, ?_⟩⟩
    rintro ⟨hx,hy⟩
    obtain ⟨z,hz⟩ := (hS x).mp hx
    obtain ⟨w,hw⟩ := (hS y).mp hy
    by_contra hn
    have hd : ((adjacency R).submatrix ![x,w] ![z,y]).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [adjacency, hz, hn, hs y w hw]
    have hh := (Matrix.rank_submatrix_le (adjacency R) ![x,w] ![z,y]).trans h
    rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hh
    omega
  · rintro ⟨S,_,h⟩
    let f (x : α) : ℝ := if x ∈ S then 1 else 0
    have eq : adjacency R = Matrix.vecMulVec f f := by
      ext x y
      by_cases hx : x ∈ S <;> simp [Matrix.vecMulVec, adjacency, h, f, hx]
    rw [eq]
    exact Matrix.rank_vecMulVec_le _ _

omit [Fintype α] in
theorem hermitian_adj (hs : ∀ x y, R x y → R y x) : (adjacency R).IsHermitian := by
  simpa [Matrix.IsHermitian] using adj_symm hs

theorem trace_powers {A : Matrix α α ℝ} (h : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, h.eigenvalues i ^ k := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_comm, ← mul_assoc]
  simp [Matrix.diagonal_pow, Matrix.trace_diagonal]

theorem spectral_test (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) :
    0 < spectralRadiusSq R ∧ spectralRadiusSq R ≤ pairingD R ∧
    0 < (adjacency R).rank ∧
    ((adjacency R).rank = 1 ↔ spectralRadiusSq R = pairingD R) := by
  let h := hermitian_adj hs
  let f := h.eigenvalues
  let s := Finset.univ.filter fun i => f i ≠ 0
  have hc : (adjacency R).rank = s.card := by
    simp [h.rank_eq_card_non_zero_eigs, Fintype.card_subtype, s, f]
  have hsum : ∑ i ∈ s, f i ^ 2 = (pairingD R : ℝ) := by
    have e : (adjacency R ^ 2).trace = (pairingD R : ℝ) := by
      simp [Matrix.trace, adj_diag hs, pairingD]
    rw [trace_powers h] at e
    unfold s
    rw [Finset.sum_filter]
    rw [← e]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : f i = 0
    · change (if f i ≠ 0 then f i ^ 2 else 0) = f i ^ 2
      simp [hi]
    simp [hi]; rfl
  have hD : 0 < (pairingD R : ℝ) := by exact_mod_cast edges_pos hne
  have hsne : s.Nonempty := by
    by_contra! he
    rw [he, Finset.sum_empty] at hsum
    exact hD.ne hsum
  obtain ⟨i,hi,hi'⟩ := Finset.exists_max_image s (fun j => f j ^ 2) hsne
  have hip : 0 < f i ^ 2 := sq_pos_of_ne_zero (Finset.mem_filter.mp hi).2
  have he : spectralRadiusSq R = f i ^ 2 := by
    rw [spectralRadiusSq, h.spectrum_real_eq_range_eigenvalues]
    apply IsGreatest.csSup_eq
    refine ⟨⟨f i, ⟨i,rfl⟩,rfl⟩, ?_⟩
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    by_cases hj : f j = 0
    · change f j ^ 2 ≤ _
      simpa [hj] using hip.le
    exact hi' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  rw [he, hc, ← hsum]
  refine ⟨hip, Finset.single_le_sum (f := fun j => f j ^ 2)
    (fun j _ => sq_nonneg _) hi, Finset.card_pos.mpr hsne, ?_⟩
  rw [← Finset.add_sum_erase s (fun j => f j ^ 2) hi]
  constructor
  · intro hcard
    have hz : s.erase i = ∅ := Finset.card_eq_zero.mp (by
      rw [Finset.card_erase_of_mem hi, hcard])
    simp [hz]
  · intro e
    by_contra hc'
    have hh : (s.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr hsne
      omega)
    have hp := Finset.sum_pos (s := s.erase i) (f := fun j => f j ^ 2)
      (fun _ hj => sq_pos_of_ne_zero (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2) hh
    linarith

/-- Part 2. Exhaustion and pairwise exclusion of the graph classes, with
their degree, rank and spectral characterizations and the irreflexive case. -/
theorem graph_classes.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) :
    let full := ∀ x y, R x y
    let clique := ∃ S : Finset α, S.Nonempty ∧ S ≠ Finset.univ ∧
      ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S
    let gap := 2 ≤ (adjacency R).rank
    1 ≤ pairingD R ∧ 0 ≤ pairingB R ∧ 0 < spectralRadiusSq R ∧
    ((adjacency R).rank = 1 ↔ spectralRadiusSq R = pairingD R) ∧
    (full ∨ clique ∨ gap) ∧ ¬ (full ∧ clique) ∧ ¬ (full ∧ gap) ∧ ¬ (clique ∧ gap) ∧
    (full ↔ pairingB R = 0) ∧
    (clique ↔ 0 < pairingB R ∧ spectralRadiusSq R = pairingD R) ∧
    ((adjacency R).rank = 1 ↔ full ∨ clique) ∧
    (gap ↔ 0 < spectralRadiusSq R ∧ spectralRadiusSq R < pairingD R) ∧
    (gap → 0 < pairingB R) ∧ ((∀ x, ¬ R x x) → gap) := by
  clear hq
  intro full clique gap
  obtain ⟨hb,hfull⟩ := bulge_test hsym hne
  obtain ⟨hp,hle,hr,he⟩ := spectral_test hsym hne
  have ex : ¬ (full ∧ clique) := by
    rintro ⟨hf,S,_,hs,h⟩
    exact hs (Finset.eq_univ_of_forall fun x => ((h x x).mp (hf x x)).1)
  have hc : (adjacency R).rank = 1 ↔ full ∨ clique := by
    rw [show (adjacency R).rank = 1 ↔ (adjacency R).rank ≤ 1 by omega, support_test hsym hne]
    constructor
    · rintro ⟨S,hn,h⟩
      by_cases hu : S = Finset.univ
      · subst S
        exact Or.inl fun x y => (h x y).mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩
      exact Or.inr ⟨S,hn,hu,h⟩
    · rintro (hf|⟨S,hn,_,h⟩)
      · obtain ⟨x,_⟩ := hne
        exact ⟨Finset.univ, ⟨x,Finset.mem_univ _⟩, fun i j => by simp [hf i j]⟩
      exact ⟨S,hn,h⟩
  have hg : gap ↔ (adjacency R).rank ≠ 1 := by unfold gap; omega
  have hn (h : gap) : ¬ full ∧ ¬ clique := not_or.mp (mt hc.mpr (hg.mp h))
  have hpos (n : ¬ full) : 0 < pairingB R := lt_of_le_of_ne hb (Ne.symm (mt hfull.mpr n))
  refine ⟨edges_pos hne, hb, hp, he, ?_, ex, fun h => (hn h.2).1 h.1,
    fun h => (hn h.2).2 h.1, hfull, ?_, hc, ?_, fun h => hpos (hn h).1, ?_⟩
  · by_cases h : gap
    · exact Or.inr (Or.inr h)
    exact (hc.mp (not_not.mp (mt hg.mpr h))).imp_right Or.inl
  · constructor
    · intro c
      exact ⟨hpos (fun f => ex ⟨f,c⟩), he.mp (hc.mpr (.inr c))⟩
    rintro ⟨h,e⟩
    exact (hc.mp (he.mpr e)).resolve_left fun f => h.ne' (hfull.mp f)
  · rw [hg, ne_eq, he]
    exact ⟨fun h => ⟨hp, lt_of_le_of_ne hle h⟩, fun h => h.2.ne⟩
  · intro hi
    rw [hg]
    intro h
    obtain ⟨S,⟨x,hx⟩,hS⟩ := (support_test hsym hne).mp h.le
    exact hi x ((hS x x).mpr ⟨hx,hx⟩)

end PolymerFolding
