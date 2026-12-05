module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Extremal Planar
   Matchings of Inhomogenous Random Bipartite Graphs", arXiv:2504.06999v1,
   https://arxiv.org/abs/2504.06999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06999.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Combinatorial Bounds for Extremal Planar Matchings

This module develops the deterministic combinatorial estimates used throughout the paper:
exact formulas and bounds for the constrained edge count `ζ_L`, diagonal-shift planar matchings
and pigeonhole partitions, the intersection graph `H_L` with Alon–Spencer's independent-set bound
and conflict-degree bound `6 L^2`, block-sum superadditivity for `M_n(τ)`, single-edge
perturbation bounds for `U_n(L)` and `M_n(τ)`, and the exact count `(n.choose t)^2` of planar
matchings of size `t` with its Stirling-type upper bound.

## Main declarations

* `Papers.arxiv_2504_06999.constrainedEdgeCount_formula`,
  `Papers.arxiv_2504_06999.constrainedEdgeCount_bounds`: exact formula (Eq. (2.11)) and
  linear bounds `n L ≤ ζ_L ≤ 3 n L`.
* `Papers.arxiv_2504_06999.diagShiftEdges`,
  `Papers.arxiv_2504_06999.exists_diagShiftEdges_card_ge`: diagonal-shift planar matchings and
  pigeonhole extraction of size at least `|S| / (3 L)`.
* `Papers.arxiv_2504_06999.planarConflict`, `Papers.arxiv_2504_06999.intersectGraph`,
  `Papers.arxiv_2504_06999.turan_indepNum_bound`,
  `Papers.arxiv_2504_06999.turan_maxPlanarMatchingSize_ge`: intersection graph `H_L` and
  Turán / Alon–Spencer independent set lower bound (Eq. (2.9)).
* `Papers.arxiv_2504_06999.card_planarConflict_constrainedEdges_le`,
  `Papers.arxiv_2504_06999.twice_card_edges_intersectGraph_le`: exact conflict degree bound
  `2 ⌊L⌋^2 + 3 ⌊L⌋ ≤ 6 L^2` and edge-sum bound `2 m ≤ 6 Q L^2`.
* `Papers.arxiv_2504_06999.shiftUnionPlanarMatching`,
  `Papers.arxiv_2504_06999.minWeightPlanarMatching_add_le`: block-sum subadditivity of
  `M_n(τ)` (Eq. (3.25)).
* `Papers.arxiv_2504_06999.abs_maxConstrainedPlanarMatchingSize_update_sub_le`,
  `Papers.arxiv_2504_06999.abs_minWeightPlanarMatching_sub_update_le`: single-edge resampling
  differences for `U_n(L)` and `M_n(τ)` (Eq. (2.7) and Proof of Theorem 2(c)).
* `Papers.arxiv_2504_06999.card_planarMatchingsOfCard`,
  `Papers.arxiv_2504_06999.choose_le_mul_exp_div_pow`: exact cardinality `(n.choose t)^2` of
  size-`t` planar matchings and `(n * e / k)^k` binomial estimate (Eq. (A.1)).

## Source correspondence

* Section 2, proof of Theorem 1: Eqs. (2.7), (2.9), (2.11), and the conflict-degree estimate
  following Figure 2 in `arXiv:2504.06999v1`.
* Section 3, proofs of Theorems 2 and 3 (Eq. (3.25)), and Appendix Eq. (A.1) in
  `arXiv:2504.06999v1`.
-/

public section

namespace Papers.arxiv_2504_06999

/-! ### 1. Constrained Edge Count `ζ_L` -/

section EdgeCount

/-- When `L < 0`, the set `constrainedEdges n L` is empty. -/
theorem constrainedEdges_eq_empty_of_lt_zero {n : ℕ} {L : ℝ} (hL : L < 0) :
    constrainedEdges n L = ∅ := by
  ext e
  simp only [mem_constrainedEdges, Finset.notMem_empty, iff_false, not_le]
  exact lt_of_lt_of_le hL (Nat.cast_nonneg _)

/-- When `L < 0`, the edge count `constrainedEdgeCount n L` is zero. -/
theorem constrainedEdgeCount_eq_zero_of_lt_zero {n : ℕ} {L : ℝ} (hL : L < 0) :
    constrainedEdgeCount n L = 0 := by
  rw [constrainedEdgeCount_def, constrainedEdges_eq_empty_of_lt_zero hL, Finset.card_empty]

/-- There are exactly `n` edges of length `0` in `K_{n,n}` (the diagonal edges `(i, i)`). -/
theorem card_edges_length_eq_zero (n : ℕ) :
    (Finset.univ.filter (fun e : Fin n × Fin n ↦ edgeLength e = 0)).card = n := by
  have hset : Finset.univ.filter (fun e : Fin n × Fin n ↦ edgeLength e = 0) =
      Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, edgeLength_def,
      Int.natAbs_eq_zero, sub_eq_zero, Int.natCast_inj]
    constructor
    · intro hij; exact ⟨i, Prod.ext rfl (Fin.ext hij)⟩
    · rintro ⟨k, hk⟩
      have hk1 := congrArg Fin.val (Prod.ext_iff.mp hk).1
      have hk2 := congrArg Fin.val (Prod.ext_iff.mp hk).2
      exact hk1.symm.trans hk2
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1), Finset.card_fin]

/-- For `1 ≤ l`, there are exactly `2 * (n - l)` edges of length `l` in `K_{n,n}`. -/
theorem card_edges_length_eq (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    (Finset.univ.filter (fun e : Fin n × Fin n ↦ edgeLength e = l)).card = 2 * (n - l) := by
  let Spos := Finset.univ.filter (fun e : Fin n × Fin n ↦ e.1.1 = e.2.1 + l)
  let Sneg := Finset.univ.filter (fun e : Fin n × Fin n ↦ e.2.1 = e.1.1 + l)
  have hunion : Finset.univ.filter (fun e : Fin n × Fin n ↦ edgeLength e = l) = Spos ∪ Sneg := by
    ext ⟨i, j⟩
    simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      edgeLength_def]
    omega
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hcard1 : Spos.card = n - l := by
    rw [← Finset.card_range (n - l)]
    refine Finset.card_bij (fun (e : Fin n × Fin n) _ ↦ e.2.1) ?_ ?_ ?_
    · intro e he
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_range.mpr (by have := e.1.isLt; omega)
    · intro e₁ h₁ e₂ h₂ heq
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext heq)
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨(⟨j + l, by omega⟩, ⟨j, by omega⟩), by simp [Spos], rfl⟩
  have hcard2 : Sneg.card = n - l := by
    rw [← Finset.card_range (n - l)]
    refine Finset.card_bij (fun (e : Fin n × Fin n) _ ↦ e.1.1) ?_ ?_ ?_
    · intro e he
      simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_range.mpr (by have := e.2.isLt; omega)
    · intro e₁ h₁ e₂ h₂ heq
      simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨(⟨i, by omega⟩, ⟨i + l, by omega⟩), by simp [Sneg], rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2, two_mul]

/-- Layer decomposition of `constrainedEdgeCount n L` for `0 ≤ L`. -/
theorem constrainedEdgeCount_eq_sum {n : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    constrainedEdgeCount n L =
      n + ∑ i ∈ Finset.Icc 1 (min n (Nat.floor L)), 2 * (n - i) := by
  let k := min n (Nat.floor L)
  have hmaps : ∀ e ∈ constrainedEdges n L, edgeLength e ∈ Finset.Icc 0 k := by
    intro e he
    rw [mem_constrainedEdges] at he
    have hfl : edgeLength e ≤ Nat.floor L := (Nat.le_floor_iff hL).mpr he
    have hn : edgeLength e ≤ n := by
      rw [edgeLength_def]; have := e.1.isLt; have := e.2.isLt; omega
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_min hn hfl⟩
  rw [constrainedEdgeCount_def, Finset.card_eq_sum_card_fiberwise hmaps]
  have hIcc : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hfib : ∀ l ∈ Finset.Icc 0 k,
      ((constrainedEdges n L).filter (fun e ↦ edgeLength e = l)).card =
        (Finset.univ.filter (fun e : Fin n × Fin n ↦ edgeLength e = l)).card := by
    intro l hl
    congr 1; ext e
    simp only [Finset.mem_filter, mem_constrainedEdges, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨?_, he⟩⟩
    rw [he]
    exact (Nat.le_floor_iff hL).mp ((Finset.mem_Icc.mp hl).2.trans (min_le_right _ _))
  rw [hfib 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩), card_edges_length_eq_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hfib i (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hi).2⟩),
    card_edges_length_eq n (Finset.mem_Icc.mp hi).1]

/-- Exact formula for the count `ζ_k` of edges of length at most `k` in `K_{n,n}` when
`k ≤ n`: `constrainedEdgeCount n k = n * k + (n - k) * (k + 1)`. -/
theorem constrainedEdgeCount_formula {n k : ℕ} (hk : k ≤ n) :
    constrainedEdgeCount n (k : ℝ) = n * k + (n - k) * (k + 1) := by
  rw [constrainedEdgeCount_eq_sum (Nat.cast_nonneg k), Nat.floor_natCast, min_eq_right hk]
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hih := ih hk'
    rw [hIcc, Finset.sum_insert (by simp)]
    zify [hk', hk] at hih ⊢
    linarith

/-- Integer-floor invariance of `constrainedEdgeCount n L` for `0 ≤ L`. -/
theorem constrainedEdgeCount_eq_floor {n : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    constrainedEdgeCount n L = constrainedEdgeCount n (Nat.floor L : ℝ) := by
  rw [constrainedEdgeCount_eq_sum hL,
    constrainedEdgeCount_eq_sum (Nat.cast_nonneg (Nat.floor L)), Nat.floor_natCast]

/-- Linear bounds `n * L ≤ ζ_L ≤ 3 * n * L` for `1 ≤ L ≤ n`. -/
theorem constrainedEdgeCount_bounds {n : ℕ} {L : ℝ} (hL1 : 1 ≤ L) (hLn : L ≤ (n : ℝ)) :
    (n : ℝ) * L ≤ (constrainedEdgeCount n L : ℝ) ∧
      (constrainedEdgeCount n L : ℝ) ≤ 3 * (n : ℝ) * L := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  set k := Nat.floor L
  have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hL1)
  have hkn : k ≤ n := Nat.floor_le_of_le hLn
  have hk_le_L : (k : ℝ) ≤ L := Nat.floor_le hL0
  have hL_lt : L < (k : ℝ) + 1 := Nat.lt_floor_add_one L
  have hzeta : (constrainedEdgeCount n L : ℝ) =
      (n : ℝ) * (k : ℝ) + ((n : ℝ) - (k : ℝ)) * ((k : ℝ) + 1) := by
    rw [constrainedEdgeCount_eq_floor hL0, constrainedEdgeCount_formula hkn]
    push_cast [hkn]
    ring
  rw [hzeta]
  constructor
  · by_cases hkn_eq : k = n
    · have hLn_eq : L = (n : ℝ) := le_antisymm hLn (hkn_eq ▸ hk_le_L)
      rw [hkn_eq, hLn_eq]; nlinarith
    · have hk1n : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast lt_of_le_of_ne hkn hkn_eq
      have h1 : (n : ℝ) * L ≤ (n : ℝ) * ((k : ℝ) + 1) := by gcongr
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
  · have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by positivity
    have h3 : 3 * (n : ℝ) * (k : ℝ) ≤ 3 * (n : ℝ) * L := by gcongr
    nlinarith

end EdgeCount

/-! ### 2. Diagonal-Shift Planar Matchings -/

section DiagShift

/-- The diagonal-shift edge set `{ (i, j) | (i : ℤ) - (j : ℤ) = d }` in `K_{n,n}`. -/
def diagShiftEdges (n : ℕ) (d : ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e : Fin n × Fin n ↦ (e.1 : ℤ) - (e.2 : ℤ) = d)

/-- Membership criterion for `diagShiftEdges`. -/
@[simp]
theorem mem_diagShiftEdges {n : ℕ} {d : ℤ} {e : Fin n × Fin n} :
    e ∈ diagShiftEdges n d ↔ (e.1 : ℤ) - (e.2 : ℤ) = d := by
  simp [diagShiftEdges]

/-- Every diagonal-shift edge set `diagShiftEdges n d` is a planar matching. -/
theorem isPlanarMatching_diagShiftEdges (n : ℕ) (d : ℤ) :
    IsPlanarMatching (diagShiftEdges n d) := by
  rw [isPlanarMatching_iff]
  intro e₁ h₁ e₂ h₂ hne
  rw [mem_diagShiftEdges] at h₁ h₂
  rw [planarCompatible_iff]
  rcases lt_trichotomy e₁.1 e₂.1 with hlt | heq | hgt
  · exact Or.inl ⟨hlt, Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; omega)⟩
  · exact absurd (Prod.ext heq (Fin.ext (by have := congrArg Fin.val heq; omega))) hne
  · exact Or.inr ⟨hgt, Fin.lt_def.mpr (by have := Fin.lt_def.mp hgt; omega)⟩

/-- When `|d| ≤ L`, `diagShiftEdges n d` is an `L`-constrained planar matching. -/
theorem isLengthConstrainedPlanarMatching_diagShiftEdges {n : ℕ} {d : ℤ} {L : ℝ}
    (hd : |(d : ℝ)| ≤ L) :
    IsLengthConstrainedPlanarMatching L (diagShiftEdges n d) := by
  rw [isLengthConstrainedPlanarMatching_iff]
  refine ⟨isPlanarMatching_diagShiftEdges n d, fun e he ↦ ?_⟩
  rw [mem_diagShiftEdges] at he
  rw [edgeLength_cast_le_iff]
  have hcast : (e.1 : ℝ) - (e.2 : ℝ) = (d : ℝ) := by exact_mod_cast he
  rwa [hcast]

/-- Partition of `constrainedEdges n L` into diagonal shifts `d ∈ [-⌊L⌋, ⌊L⌋]`. -/
theorem constrainedEdges_eq_biUnion_diagShiftEdges (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    constrainedEdges n L =
      (Finset.Icc (-(Nat.floor L : ℤ)) (Nat.floor L : ℤ)).biUnion (diagShiftEdges n) := by
  ext e
  simp only [mem_constrainedEdges, Finset.mem_biUnion, Finset.mem_Icc, mem_diagShiftEdges]
  constructor
  · intro he
    have hfl : edgeLength e ≤ Nat.floor L := (Nat.le_floor_iff hL).mpr he
    rw [edgeLength_def] at hfl
    exact ⟨(e.1 : ℤ) - (e.2 : ℤ), by omega, rfl⟩
  · rintro ⟨d, ⟨hd1, hd2⟩, rfl⟩
    exact (Nat.le_floor_iff hL).mp (by rw [edgeLength_def]; omega)

/-- Cardinality of the integer interval `Icc (-⌊L⌋) ⌊L⌋`. -/
theorem card_Icc_neg_floor_self (L : ℝ) :
    (Finset.Icc (-(Nat.floor L : ℤ)) (Nat.floor L : ℤ)).card = 2 * Nat.floor L + 1 := by
  rw [Int.card_Icc]
  omega

/-- Pigeonhole extraction: for `1 ≤ L` and any `S ⊆ constrainedEdges n L`, some diagonal shift
`d ∈ [-⌊L⌋, ⌊L⌋]` yields an `L`-constrained planar matching `S ∩ diagShiftEdges n d` of size at
least `S.card / (3 * L)`. -/
theorem exists_diagShiftEdges_card_ge {n : ℕ} {L : ℝ} (hL : 1 ≤ L)
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ constrainedEdges n L) :
    ∃ d ∈ Finset.Icc (-(Nat.floor L : ℤ)) (Nat.floor L : ℤ),
      IsLengthConstrainedPlanarMatching L (S ∩ diagShiftEdges n d) ∧
        (S.card : ℝ) / (3 * L) ≤ ((S ∩ diagShiftEdges n d).card : ℝ) := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  set D := Finset.Icc (-(Nat.floor L : ℤ)) (Nat.floor L : ℤ)
  have hD_ne : D.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hpart : S = D.biUnion (fun d ↦ S ∩ diagShiftEdges n d) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_inter, mem_diagShiftEdges]
    constructor
    · intro heS
      have heT := hS heS
      rw [constrainedEdges_eq_biUnion_diagShiftEdges n hL0, Finset.mem_biUnion] at heT
      rcases heT with ⟨d, hdD, hed⟩
      exact ⟨d, hdD, heS, mem_diagShiftEdges.mp hed⟩
    · rintro ⟨d, _, heS, _⟩; exact heS
  have hdisj : (D : Set ℤ).PairwiseDisjoint (fun d ↦ S ∩ diagShiftEdges n d) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e h₁ h₂
    simp only [Finset.mem_inter, mem_diagShiftEdges] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hsum : S.card = ∑ d ∈ D, (S ∩ diagShiftEdges n d).card := by
    nth_rw 1 [hpart]; exact Finset.card_biUnion hdisj
  obtain ⟨d, hdD, hdmax⟩ : ∃ d ∈ D, S.card ≤ D.card * (S ∩ diagShiftEdges n d).card := by
    by_contra! hlt
    have hlt' := Finset.sum_lt_sum_of_nonempty hD_ne hlt
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, ← hsum] at hlt'
    exact lt_irrefl _ hlt'
  have hd_abs : |(d : ℝ)| ≤ L := by
    have hd_bounds := Finset.mem_Icc.mp hdD
    have hd_abs_real : |(d : ℝ)| ≤ (Nat.floor L : ℝ) := by exact_mod_cast abs_le.mpr hd_bounds
    exact hd_abs_real.trans (Nat.floor_le hL0)
  refine ⟨d, hdD,
    (isLengthConstrainedPlanarMatching_diagShiftEdges hd_abs).subset Finset.inter_subset_right, ?_⟩
  have hD_le_3L : (D.card : ℝ) ≤ 3 * L := by
    have hk1 : (1 : ℝ) ≤ (Nat.floor L : ℝ) := by
      exact_mod_cast Nat.le_floor (by exact_mod_cast hL)
    have hk_le_L : (Nat.floor L : ℝ) ≤ L := Nat.floor_le hL0
    rw [card_Icc_neg_floor_self L]
    push_cast
    linarith
  have hdmaxR : (S.card : ℝ) ≤ (D.card : ℝ) * ((S ∩ diagShiftEdges n d).card : ℝ) := by
    exact_mod_cast hdmax
  refine (div_le_iff₀ (by linarith : 0 < 3 * L)).mpr ?_
  calc (S.card : ℝ)
      ≤ (D.card : ℝ) * ((S ∩ diagShiftEdges n d).card : ℝ) := hdmaxR
    _ ≤ (3 * L) * ((S ∩ diagShiftEdges n d).card : ℝ) :=
        mul_le_mul_of_nonneg_right hD_le_3L (Nat.cast_nonneg _)
    _ = ((S ∩ diagShiftEdges n d).card : ℝ) * (3 * L) := mul_comm _ _

/-- Any `S ⊆ constrainedEdges n L` with `1 ≤ L` contains an `L`-constrained planar matching of
size at least `S.card / (3 * L)`. -/
theorem exists_constrainedPlanarMatching_card_ge {n : ℕ} {L : ℝ} (hL : 1 ≤ L)
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ constrainedEdges n L) :
    ∃ M ⊆ S, IsLengthConstrainedPlanarMatching L M ∧ (S.card : ℝ) / (3 * L) ≤ (M.card : ℝ) := by
  obtain ⟨d, _, hM, hcard⟩ := exists_diagShiftEdges_card_ge hL hS
  exact ⟨S ∩ diagShiftEdges n d, Finset.inter_subset_left, hM, hcard⟩

end DiagShift

/-! ### 3. Intersection Graph `H_L` and Alon–Spencer Theorem 3.2.1 -/

section IntersectionGraph

/-- Two edges `e₁, e₂` in `K_{n,n}` are in *planar conflict* if they are distinct and not
planar-compatible (`e₁ ≠ e₂ ∧ ¬ PlanarCompatible e₁ e₂`). -/
def planarConflict {n : ℕ} (e₁ e₂ : Fin n × Fin n) : Prop :=
  e₁ ≠ e₂ ∧ ¬ PlanarCompatible e₁ e₂

/-- Definitional expansion of `planarConflict`. -/
theorem planarConflict_def {n : ℕ} (e₁ e₂ : Fin n × Fin n) :
    planarConflict e₁ e₂ = (e₁ ≠ e₂ ∧ ¬ PlanarCompatible e₁ e₂) := by
  rfl

/-- Unfolding lemma for `planarConflict`. -/
@[simp, grind =]
theorem planarConflict_iff {n : ℕ} (e₁ e₂ : Fin n × Fin n) :
    planarConflict e₁ e₂ ↔ e₁ ≠ e₂ ∧ ¬ PlanarCompatible e₁ e₂ := by
  rw [planarConflict_def]

/-- Decidability of `planarConflict`. -/
instance instDecidableRelPlanarConflict {n : ℕ} :
    DecidableRel (planarConflict (n := n)) :=
  fun e₁ e₂ ↦ decidable_of_iff' _ (planarConflict_iff e₁ e₂)

/-- Symmetry of `planarConflict`. -/
theorem planarConflict_comm {n : ℕ} (e₁ e₂ : Fin n × Fin n) :
    planarConflict e₁ e₂ ↔ planarConflict e₂ e₁ := by
  simp only [planarConflict_iff, ne_comm, planarCompatible_comm]

/-- Irreflexivity of `planarConflict`. -/
theorem planarConflict_irrefl {n : ℕ} (e : Fin n × Fin n) : ¬ planarConflict e e := by
  simp [planarConflict_iff]

/-- The intersection graph `H_S` on a finite edge set `S ⊆ K_{n,n}`, joining two edges iff
they are in planar conflict. -/
def intersectGraph {n : ℕ} (S : Finset (Fin n × Fin n)) : SimpleGraph S where
  Adj a b := planarConflict a.1 b.1
  symm := ⟨fun _ _ h ↦ (planarConflict_comm _ _).mp h⟩
  loopless := ⟨fun a h ↦ planarConflict_irrefl a.1 h⟩

/-- Adjacency characterization in `intersectGraph S`. -/
@[simp]
theorem intersectGraph_adj {n : ℕ} (S : Finset (Fin n × Fin n)) (a b : S) :
    (intersectGraph S).Adj a b ↔ planarConflict a.1 b.1 :=
  Iff.rfl

/-- Decidability of adjacency in `intersectGraph S`. -/
instance instDecidableRelIntersectGraphAdj {n : ℕ} (S : Finset (Fin n × Fin n)) :
    DecidableRel (intersectGraph S).Adj :=
  fun a b ↦ decidable_of_iff' _ (intersectGraph_adj S a b)

/-- Any independent set `I` in `intersectGraph S` maps injectively to a planar matching
`I.image Subtype.val ⊆ S` of cardinality `I.card`. -/
theorem isPlanarMatching_of_isIndepSet_intersectGraph {n : ℕ} {S : Finset (Fin n × Fin n)}
    {I : Finset S} (hI : (intersectGraph S).IsIndepSet (I : Set S)) :
    I.image Subtype.val ⊆ S ∧ IsPlanarMatching (I.image Subtype.val) ∧
      (I.image Subtype.val).card = I.card := by
  refine ⟨?_, ?_, Finset.card_image_of_injective I Subtype.val_injective⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
    exact a.2
  · rw [isPlanarMatching_iff]
    intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp he₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨a₂, ha₂, rfl⟩
    have hnadj : ¬ (intersectGraph S).Adj a₁ a₂ :=
      hI ha₁ ha₂ (fun h ↦ hne (congrArg Subtype.val h))
    rw [intersectGraph_adj, planarConflict_iff, not_and, not_not] at hnadj
    exact hnadj hne

/-- Any independent set `I` in `intersectGraph S` satisfies `I.card ≤ maxPlanarMatchingSize S`. -/
theorem card_le_maxPlanarMatchingSize_of_isIndepSet {n : ℕ} {S : Finset (Fin n × Fin n)}
    {I : Finset S} (hI : (intersectGraph S).IsIndepSet (I : Set S)) :
    I.card ≤ maxPlanarMatchingSize S := by
  obtain ⟨hsub, hPM, hcard⟩ := isPlanarMatching_of_isIndepSet_intersectGraph hI
  rw [← hcard]
  exact card_le_maxPlanarMatchingSize hsub hPM

/-- Exact equality `(intersectGraph S).indepNum = maxPlanarMatchingSize S`. -/
theorem indepNum_intersectGraph_eq {n : ℕ} (S : Finset (Fin n × Fin n)) :
    (intersectGraph S).indepNum = maxPlanarMatchingSize S := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := (intersectGraph S).exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    exact card_le_maxPlanarMatchingSize_of_isIndepSet hI.isIndepSet
  · obtain ⟨M, hMS, hM, hcard⟩ := exists_isPlanarMatching_card_eq_maxPlanarMatchingSize S
    let emb : M ↪ S := ⟨fun e ↦ ⟨e.1, hMS e.2⟩, fun a b h ↦ by
      cases a; cases b; simp only [Subtype.mk.injEq] at h; subst h; rfl⟩
    let I : Finset S := M.attach.map emb
    have hI : (intersectGraph S).IsIndepSet (I : Set S) := by
      intro a ha b hb _
      simp only [Finset.mem_coe, I, Finset.mem_map, Finset.mem_attach, true_and,
        Subtype.exists] at ha hb
      rcases ha with ⟨e₁, he₁, rfl⟩
      rcases hb with ⟨e₂, he₂, rfl⟩
      rw [intersectGraph_adj, planarConflict_iff]
      intro ⟨hne_val, hnpc⟩
      exact hnpc ((isPlanarMatching_iff M).mp hM e₁ he₁ e₂ he₂ hne_val)
    have hIcard : I.card = M.card := by simp [I]
    rw [← hcard, ← hIcard]
    exact hI.card_le_indepNum

/-- Integer form of the Alon–Spencer / Turán independent-set bound:
`Q^2 ≤ α(G) * (2 m + Q)` for any finite simple graph `G` on `Q` vertices with `m` edges. -/
theorem turan_indepNum_nat {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V) ^ 2 ≤ G.indepNum * (2 * G.edgeFinset.card + Fintype.card V) := by
  classical
  set Q := Fintype.card V
  set m := G.edgeFinset.card
  set α := G.indepNum
  rcases Nat.eq_zero_or_pos Q with hQ0 | hQpos
  · simp [Q, hQ0]
  have hα_pos : 1 ≤ α := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hQpos
    have hsing : G.IsIndepSet (({v} : Finset V) : Set V) := by simp [SimpleGraph.IsIndepSet]
    simpa [α] using hsing.card_le_indepNum
  have hcf : Gᶜ.CliqueFree (α + 1) := by
    rw [SimpleGraph.cliqueFree_compl]
    intro t ht
    have hle := ht.isIndepSet.card_le_indepNum
    have hcard := ht.card_eq
    omega
  have hturan := hcf.card_edgeFinset_le
  have hmul := SimpleGraph.mul_turanNumber_le (n := Q) (r := α)
  have hpart : Gᶜ.edgeFinset.card + G.edgeFinset.card = Q.choose 2 := by
    have hunion : Gᶜ.edgeFinset ∪ G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
      ext e
      induction e using Sym2.ind with | _ u v
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.compl_adj, SimpleGraph.top_adj]
      constructor
      · rintro (⟨hne, _⟩ | hadj); exacts [hne, G.ne_of_adj hadj]
      · intro hne
        by_cases hadj : G.Adj u v
        · exact Or.inr hadj
        · exact Or.inl ⟨hne, hadj⟩
    have hdisj : Disjoint Gᶜ.edgeFinset G.edgeFinset := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with | _ u v
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.compl_adj] at h1 h2
      exact h1.2 h2
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have hchoose : 2 * Q.choose 2 = Q * (Q - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self Q).two_dvd]
  have hcompl_le : 2 * α * Gᶜ.edgeFinset.card ≤ (α - 1) * Q ^ 2 :=
    (Nat.mul_le_mul_left (2 * α) hturan).trans hmul
  have h2m : 2 * Gᶜ.edgeFinset.card + 2 * m = Q * (Q - 1) := by
    have heq : 2 * Gᶜ.edgeFinset.card + 2 * m = 2 * (Gᶜ.edgeFinset.card + G.edgeFinset.card) := by
      ring
    rw [heq, hpart, hchoose]
  zify [hQpos, hα_pos] at hcompl_le h2m
  nlinarith

/-- Sharp Turán / Alon–Spencer independent set bound:
`Q^2 / (2 m + Q) ≤ α(G)` for any finite simple graph `G` with `1 ≤ Q`. -/
theorem turan_indepNum_bound_sharp {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hQ : 1 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) ≤
      (G.indepNum : ℝ) := by
  have hQpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hQ
  refine (div_le_iff₀ (by positivity)).mpr ?_
  exact_mod_cast turan_indepNum_nat G

/-- Independent-set lower bound `Q^2 / (2 (2 m + Q)) ≤ α(G)` for any finite simple graph `G`
with `Q ≥ 1` vertices and `m` edges. -/
theorem turan_indepNum_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hQ : 1 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) ^ 2 / (2 * (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ))) ≤
      (G.indepNum : ℝ) := by
  have hQpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hQ
  have hden1 : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) := by positivity
  have hle : (Fintype.card V : ℝ) ^ 2 /
      (2 * (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ))) ≤
      (Fintype.card V : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) := by
    gcongr; linarith
  exact hle.trans (turan_indepNum_bound_sharp G hQ)

/-- Lower bound on `maxPlanarMatchingSize S` via the Turán independent-set bound on
`intersectGraph S` for any nonempty edge set `S`. -/
theorem turan_maxPlanarMatchingSize_ge {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : S.Nonempty) :
    (S.card : ℝ) ^ 2 / (2 * (2 * ((intersectGraph S).edgeFinset.card : ℝ) + (S.card : ℝ))) ≤
      (maxPlanarMatchingSize S : ℝ) := by
  have hQ : 1 ≤ Fintype.card S := by rw [Fintype.card_coe]; exact Finset.card_pos.mpr hS
  have hbound := turan_indepNum_bound (intersectGraph S) hQ
  rwa [Fintype.card_coe, indepNum_intersectGraph_eq] at hbound

end IntersectionGraph

/-! ### 4. Conflict Degree Bound in `H_L` -/

section ConflictDegree

private def triSet (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ m)

private lemma mem_triSet {m : ℕ} {p : ℕ × ℕ} : p ∈ triSet m ↔ p.1 + p.2 ≤ m := by
  simp only [triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

private lemma card_triSet (m : ℕ) : (triSet m).card = (m + 1) * (m + 2) / 2 := by
  induction m with
  | zero =>
    have h0 : triSet 0 = {(0, 0)} := by
      ext ⟨a, b⟩; simp only [mem_triSet, Finset.mem_singleton, Prod.ext_iff]; omega
    rw [h0, Finset.card_singleton]
  | succ m ih =>
    let eqLayer := (Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter
      (fun p : ℕ × ℕ ↦ p.1 + p.2 = m + 1)
    have hunion : triSet (m + 1) = triSet m ∪ eqLayer := by
      ext p; simp only [mem_triSet, Finset.mem_union, eqLayer, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range]; omega
    have hdisj : Disjoint (triSet m) eqLayer := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rw [mem_triSet] at h1
      simp only [eqLayer, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h2; omega
    have hlayer : eqLayer.card = m + 2 := by
      rw [← Finset.card_range (m + 2)]
      refine Finset.card_bij (fun (p : ℕ × ℕ) _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        simp only [eqLayer, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact Finset.mem_range.mpr hp.1.1
      · intro p₁ h₁ p₂ h₂ heq
        simp only [eqLayer, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₁ h₂
        exact Prod.ext heq (by omega)
      · intro a ha
        rw [Finset.mem_range] at ha
        refine ⟨(a, m + 1 - a), ?_, rfl⟩
        simp only [eqLayer, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hlayer]
    have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 2)).two_dvd
    rw [show (m + 1 + 1) = m + 2 from rfl] at h1
    rw [show (m + 2 + 1) = m + 3 from rfl] at h2
    have hmul2 : 2 * ((m + 1) * (m + 2) / 2 + (m + 2)) =
        2 * ((m + 1 + 1) * (m + 1 + 2) / 2) := by
      rw [show (m + 1 + 1) = m + 2 from rfl, show (m + 1 + 2) = m + 3 from rfl, mul_add, h1, h2]
      ring
    exact Nat.mul_left_cancel (by decide : 0 < 2) hmul2

/-- Exact conflict degree bound in `constrainedEdges n L`: every edge `e` of length at most `L`
conflicts with at most `2 * ⌊L⌋^2 + 3 * ⌊L⌋` edges in `constrainedEdges n L`. -/
theorem card_planarConflict_constrainedEdges_le {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {e : Fin n × Fin n} (he : (edgeLength e : ℝ) ≤ L) :
    ((constrainedEdges n L).filter (fun e' ↦ planarConflict e e')).card ≤
      2 * (Nat.floor L) ^ 2 + 3 * Nat.floor L := by
  set k := Nat.floor L
  have hek : edgeLength e ≤ k := (Nat.le_floor_iff hL).mpr he
  let S₁ := (constrainedEdges n L).filter
    (fun e' ↦ planarConflict e e' ∧ e'.1 ≤ e.1 ∧ e.2 ≤ e'.2)
  let S₂ := (constrainedEdges n L).filter
    (fun e' ↦ planarConflict e e' ∧ e.1 ≤ e'.1 ∧ e'.2 ≤ e.2)
  have hunion : (constrainedEdges n L).filter (fun e' ↦ planarConflict e e') = S₁ ∪ S₂ := by
    ext e'
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_union, planarConflict_iff,
      planarCompatible_iff]
    constructor
    · rintro ⟨heT, hne, hnpc⟩
      have hquad : (e'.1.1 ≤ e.1.1 ∧ e.2.1 ≤ e'.2.1) ∨
          (e.1.1 ≤ e'.1.1 ∧ e'.2.1 ≤ e.2.1) := by
        change ¬ ((e.1.1 < e'.1.1 ∧ e.2.1 < e'.2.1) ∨
          (e'.1.1 < e.1.1 ∧ e'.2.1 < e.2.1)) at hnpc
        omega
      rcases hquad with h | h
      · exact Or.inl ⟨heT, ⟨hne, hnpc⟩, h.1, h.2⟩
      · exact Or.inr ⟨heT, ⟨hne, hnpc⟩, h.1, h.2⟩
    · rintro (⟨heT, ⟨hne, hnpc⟩, _⟩ | ⟨heT, ⟨hne, hnpc⟩, _⟩) <;> exact ⟨heT, hne, hnpc⟩
  set δ : ℤ := (e.1.1 : ℤ) - (e.2.1 : ℤ)
  have hδ : -(k : ℤ) ≤ δ ∧ δ ≤ (k : ℤ) := by
    rw [edgeLength_def] at hek; change Int.natAbs δ ≤ k at hek; omega
  set A : ℕ := ((k : ℤ) + δ).toNat
  set B : ℕ := ((k : ℤ) - δ).toNat
  have hAB : A + B = 2 * k := by omega
  have hS₁ : S₁.card ≤ (A + 1) * (A + 2) / 2 - 1 := by
    have hcard : S₁.card ≤ ((triSet A).erase (0, 0)).card := by
      refine Finset.card_le_card_of_injOn (fun e' ↦ (e.1.1 - e'.1.1, e'.2.1 - e.2.1)) ?_ ?_
      · intro e' he'
        simp only [S₁, Finset.mem_coe, Finset.mem_filter, mem_constrainedEdges,
          planarConflict_iff] at he'
        rcases he' with ⟨he'L, ⟨hne, _⟩, h1, h2⟩
        have he'k : edgeLength e' ≤ k := (Nat.le_floor_iff hL).mpr he'L
        rw [edgeLength_def] at he'k
        have h1' : e'.1.1 ≤ e.1.1 := h1
        have h2' : e.2.1 ≤ e'.2.1 := h2
        refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, mem_triSet.mpr ?_⟩)
        · intro heq
          apply hne
          have hf := (Prod.ext_iff.mp heq).1; have hs := (Prod.ext_iff.mp heq).2
          dsimp only at hf hs
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · dsimp only; omega
      · intro e₁ h₁ e₂ h₂ heq
        simp only [S₁, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
        have hf := (Prod.ext_iff.mp heq).1; have hs := (Prod.ext_iff.mp heq).2
        dsimp only at hf hs
        have := h₁.2.2.1; have := h₂.2.2.1; have := h₁.2.2.2; have := h₂.2.2.2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [Finset.card_erase_of_mem (mem_triSet.mpr (Nat.zero_le A)), card_triSet] at hcard
    exact hcard
  have hS₂ : S₂.card ≤ (B + 1) * (B + 2) / 2 - 1 := by
    have hcard : S₂.card ≤ ((triSet B).erase (0, 0)).card := by
      refine Finset.card_le_card_of_injOn (fun e' ↦ (e'.1.1 - e.1.1, e.2.1 - e'.2.1)) ?_ ?_
      · intro e' he'
        simp only [S₂, Finset.mem_coe, Finset.mem_filter, mem_constrainedEdges,
          planarConflict_iff] at he'
        rcases he' with ⟨he'L, ⟨hne, _⟩, h1, h2⟩
        have he'k : edgeLength e' ≤ k := (Nat.le_floor_iff hL).mpr he'L
        rw [edgeLength_def] at he'k
        have h1' : e.1.1 ≤ e'.1.1 := h1
        have h2' : e'.2.1 ≤ e.2.1 := h2
        refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, mem_triSet.mpr ?_⟩)
        · intro heq
          apply hne
          have hf := (Prod.ext_iff.mp heq).1; have hs := (Prod.ext_iff.mp heq).2
          dsimp only at hf hs
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · dsimp only; omega
      · intro e₁ h₁ e₂ h₂ heq
        simp only [S₂, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
        have hf := (Prod.ext_iff.mp heq).1; have hs := (Prod.ext_iff.mp heq).2
        dsimp only at hf hs
        have := h₁.2.2.1; have := h₂.2.2.1; have := h₁.2.2.2; have := h₂.2.2.2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [Finset.card_erase_of_mem (mem_triSet.mpr (Nat.zero_le B)), card_triSet] at hcard
    exact hcard
  have hA_div := Nat.mul_div_cancel' (Nat.even_mul_succ_self (A + 1)).two_dvd
  have hB_div := Nat.mul_div_cancel' (Nat.even_mul_succ_self (B + 1)).two_dvd
  change 2 * ((A + 1) * (A + 2) / 2) = (A + 1) * (A + 2) at hA_div
  change 2 * ((B + 1) * (B + 2) / 2) = (B + 1) * (B + 2) at hB_div
  have hA1 : 1 ≤ (A + 1) * (A + 2) / 2 := by nlinarith
  have hB1 : 1 ≤ (B + 1) * (B + 2) / 2 := by nlinarith
  have hsum_bound : ((A + 1) * (A + 2) / 2 - 1) + ((B + 1) * (B + 2) / 2 - 1) ≤
      2 * k ^ 2 + 3 * k := by
    zify [hA1, hB1] at hA_div hB_div ⊢
    nlinarith
  calc ((constrainedEdges n L).filter (fun e' ↦ planarConflict e e')).card
      = (S₁ ∪ S₂).card := by rw [hunion]
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ ((A + 1) * (A + 2) / 2 - 1) + ((B + 1) * (B + 2) / 2 - 1) := Nat.add_le_add hS₁ hS₂
    _ ≤ 2 * k ^ 2 + 3 * k := hsum_bound

/-- Coarse quadratic conflict degree bound `≤ 6 * L^2` in `constrainedEdges n L` for all
`0 ≤ L`. -/
theorem card_planarConflict_constrainedEdges_le_six_sq {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {e : Fin n × Fin n} (he : (edgeLength e : ℝ) ≤ L) :
    (((constrainedEdges n L).filter (fun e' ↦ planarConflict e e')).card : ℝ) ≤ 6 * L ^ 2 := by
  have hreal : (((constrainedEdges n L).filter (fun e' ↦ planarConflict e e')).card : ℝ) ≤
      2 * (Nat.floor L : ℝ) ^ 2 + 3 * (Nat.floor L : ℝ) := by
    exact_mod_cast card_planarConflict_constrainedEdges_le hL he
  have hk_le : (Nat.floor L : ℝ) ≤ L := Nat.floor_le hL
  rcases Nat.eq_zero_or_pos (Nat.floor L) with hk0 | hkpos
  · rw [hk0] at hreal; simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at hreal
    exact hreal.trans (by positivity)
  · have hk1 : (1 : ℝ) ≤ (Nat.floor L : ℝ) := by exact_mod_cast hkpos
    have hL_sq : 6 * (Nat.floor L : ℝ) ^ 2 ≤ 6 * L ^ 2 := by gcongr
    nlinarith

/-- Twice the number of edges in `intersectGraph S` satisfies `2 m ≤ 6 Q L^2` whenever
`S ⊆ constrainedEdges n L` and `0 ≤ L`. -/
theorem twice_card_edges_intersectGraph_le {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ constrainedEdges n L) :
    2 * ((intersectGraph S).edgeFinset.card : ℝ) ≤ (S.card : ℝ) * (6 * L ^ 2) := by
  have hdeg : ∀ v : S, ((intersectGraph S).degree v : ℝ) ≤ 6 * L ^ 2 := by
    intro v
    have hsub : ((intersectGraph S).neighborFinset v).map
        ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        (constrainedEdges n L).filter (fun e' ↦ planarConflict v.1 e') := by
      intro e' he'
      rcases Finset.mem_map.mp he' with ⟨w, hw, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, intersectGraph_adj] at hw
      exact Finset.mem_filter.mpr ⟨hS w.2, hw⟩
    have hcard : (intersectGraph S).degree v ≤
        ((constrainedEdges n L).filter (fun e' ↦ planarConflict v.1 e')).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      exact Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hcard).trans
      (card_planarConflict_constrainedEdges_le_six_sq hL (mem_constrainedEdges.mp (hS v.2)))
  have hsum : (∑ v : S, ((intersectGraph S).degree v : ℝ)) =
      2 * ((intersectGraph S).edgeFinset.card : ℝ) := by
    exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges (intersectGraph S)
  calc 2 * ((intersectGraph S).edgeFinset.card : ℝ)
      = ∑ v : S, ((intersectGraph S).degree v : ℝ) := hsum.symm
    _ ≤ ∑ _v : S, (6 * L ^ 2) := Finset.sum_le_sum fun v _ ↦ hdeg v
    _ = (S.card : ℝ) * (6 * L ^ 2) := by simp

end ConflictDegree

/-! ### 5. Block Superadditivity, Perturbation Bounds, and Size-`t` Matching Count -/

section PerturbationsAndCounting

/-- Disjoint block embedding of planar matchings `M₁` in `K_{n₁,n₁}` and `M₂` in `K_{n₂,n₂}`
into `K_{n₁+n₂, n₁+n₂}`. -/
def shiftUnionPlanarMatching {n₁ n₂ : ℕ} (M₁ : Finset (Fin n₁ × Fin n₁))
    (M₂ : Finset (Fin n₂ × Fin n₂)) : Finset (Fin (n₁ + n₂) × Fin (n₁ + n₂)) :=
  M₁.image (fun e ↦ (Fin.castAdd n₂ e.1, Fin.castAdd n₂ e.2)) ∪
    M₂.image (fun e ↦ (Fin.natAdd n₁ e.1, Fin.natAdd n₁ e.2))

/-- Definitional expansion of `shiftUnionPlanarMatching`. -/
theorem shiftUnionPlanarMatching_def {n₁ n₂ : ℕ} (M₁ : Finset (Fin n₁ × Fin n₁))
    (M₂ : Finset (Fin n₂ × Fin n₂)) :
    shiftUnionPlanarMatching M₁ M₂ =
      M₁.image (fun e ↦ (Fin.castAdd n₂ e.1, Fin.castAdd n₂ e.2)) ∪
        M₂.image (fun e ↦ (Fin.natAdd n₁ e.1, Fin.natAdd n₁ e.2)) := by
  rfl

private lemma castAdd_edge_injective (n₁ n₂ : ℕ) :
    Function.Injective (fun e : Fin n₁ × Fin n₁ ↦ (Fin.castAdd n₂ e.1, Fin.castAdd n₂ e.2)) := by
  intro a b h
  simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_castAdd] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private lemma natAdd_edge_injective (n₁ n₂ : ℕ) :
    Function.Injective (fun e : Fin n₂ × Fin n₂ ↦ (Fin.natAdd n₁ e.1, Fin.natAdd n₁ e.2)) := by
  intro a b h
  simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_natAdd] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma shiftUnion_disjoint {n₁ n₂ : ℕ} (M₁ : Finset (Fin n₁ × Fin n₁))
    (M₂ : Finset (Fin n₂ × Fin n₂)) :
    Disjoint (M₁.image (fun e ↦ (Fin.castAdd n₂ e.1, Fin.castAdd n₂ e.2)))
      (M₂.image (fun e ↦ (Fin.natAdd n₁ e.1, Fin.natAdd n₁ e.2))) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨b, _, hab⟩
  have hfst := congrArg Fin.val (Prod.ext_iff.mp hab).1
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hfst
  have := a.1.isLt
  omega

/-- `shiftUnionPlanarMatching M₁ M₂` is a planar matching whenever `M₁` and `M₂` are. -/
theorem isPlanarMatching_shiftUnionPlanarMatching {n₁ n₂ : ℕ}
    {M₁ : Finset (Fin n₁ × Fin n₁)} {M₂ : Finset (Fin n₂ × Fin n₂)}
    (hM₁ : IsPlanarMatching M₁) (hM₂ : IsPlanarMatching M₂) :
    IsPlanarMatching (shiftUnionPlanarMatching M₁ M₂) := by
  rw [isPlanarMatching_iff] at hM₁ hM₂ ⊢
  intro e₁ he₁ e₂ he₂ hne
  rw [shiftUnionPlanarMatching_def, Finset.mem_union] at he₁ he₂
  rw [planarCompatible_iff]
  rcases he₁ with h1a | h1b <;> rcases he₂ with h2a | h2b
  · rcases Finset.mem_image.mp h1a with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp h2a with ⟨a₂, ha₂, rfl⟩
    rcases (planarCompatible_iff a₁ a₂).mp (hM₁ a₁ ha₁ a₂ ha₂ (fun h ↦ hne (by rw [h]))) with
        ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨Fin.lt_def.mpr (Fin.lt_def.mp h₁), Fin.lt_def.mpr (Fin.lt_def.mp h₂)⟩
    · exact Or.inr ⟨Fin.lt_def.mpr (Fin.lt_def.mp h₁), Fin.lt_def.mpr (Fin.lt_def.mp h₂)⟩
  · rcases Finset.mem_image.mp h1a with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp h2b with ⟨b₂, _, rfl⟩
    exact Or.inl ⟨Fin.lt_def.mpr (by simp; have := a₁.1.isLt; omega),
      Fin.lt_def.mpr (by simp; have := a₁.2.isLt; omega)⟩
  · rcases Finset.mem_image.mp h1b with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp h2a with ⟨a₂, _, rfl⟩
    exact Or.inr ⟨Fin.lt_def.mpr (by simp; have := a₂.1.isLt; omega),
      Fin.lt_def.mpr (by simp; have := a₂.2.isLt; omega)⟩
  · rcases Finset.mem_image.mp h1b with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp h2b with ⟨b₂, hb₂, rfl⟩
    rcases (planarCompatible_iff b₁ b₂).mp (hM₂ b₁ hb₁ b₂ hb₂ (fun h ↦ hne (by rw [h]))) with
        ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨Fin.lt_def.mpr (by simpa using Fin.lt_def.mp h₁),
        Fin.lt_def.mpr (by simpa using Fin.lt_def.mp h₂)⟩
    · exact Or.inr ⟨Fin.lt_def.mpr (by simpa using Fin.lt_def.mp h₁),
        Fin.lt_def.mpr (by simpa using Fin.lt_def.mp h₂)⟩

/-- Cardinality of `shiftUnionPlanarMatching M₁ M₂` equals `M₁.card + M₂.card`. -/
theorem card_shiftUnionPlanarMatching {n₁ n₂ : ℕ}
    (M₁ : Finset (Fin n₁ × Fin n₁)) (M₂ : Finset (Fin n₂ × Fin n₂)) :
    (shiftUnionPlanarMatching M₁ M₂).card = M₁.card + M₂.card := by
  rw [shiftUnionPlanarMatching_def, Finset.card_union_of_disjoint (shiftUnion_disjoint M₁ M₂),
    Finset.card_image_of_injective _ (castAdd_edge_injective n₁ n₂),
    Finset.card_image_of_injective _ (natAdd_edge_injective n₁ n₂)]

/-- Additivity of `matchingWeight` under `shiftUnionPlanarMatching`. -/
theorem matchingWeight_shiftUnionPlanarMatching {n₁ n₂ : ℕ}
    (w : Fin (n₁ + n₂) × Fin (n₁ + n₂) → ℝ)
    (M₁ : Finset (Fin n₁ × Fin n₁)) (M₂ : Finset (Fin n₂ × Fin n₂)) :
    matchingWeight w (shiftUnionPlanarMatching M₁ M₂) =
      matchingWeight (fun e ↦ w (Fin.castAdd n₂ e.1, Fin.castAdd n₂ e.2)) M₁ +
        matchingWeight (fun e ↦ w (Fin.natAdd n₁ e.1, Fin.natAdd n₁ e.2)) M₂ := by
  rw [matchingWeight_def, shiftUnionPlanarMatching_def,
    Finset.sum_union (shiftUnion_disjoint M₁ M₂),
    Finset.sum_image (fun a _ b _ hab ↦ castAdd_edge_injective n₁ n₂ hab),
    Finset.sum_image (fun a _ b _ hab ↦ natAdd_edge_injective n₁ n₂ hab),
    matchingWeight_def, matchingWeight_def]

/-- Block-sum subadditivity of `minWeightPlanarMatching`:
`M_{n₁+n₂}(τ₁ + τ₂) ≤ M_{n₁}(τ₁) + M_{n₂}(τ₂)` when `τ₁ ≤ n₁` and `τ₂ ≤ n₂`. -/
theorem minWeightPlanarMatching_add_le {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    (hτ₁ : τ₁ ≤ (n₁ : ℝ)) (hτ₂ : τ₂ ≤ (n₂ : ℝ))
    (w : Fin (n₁ + n₂) × Fin (n₁ + n₂) → ℝ) :
    minWeightPlanarMatching (n₁ + n₂) (τ₁ + τ₂) w ≤
      minWeightPlanarMatching n₁ τ₁ (fun e ↦ w (Fin.castAdd n₂ e.1, Fin.castAdd n₂ e.2)) +
        minWeightPlanarMatching n₂ τ₂ (fun e ↦ w (Fin.natAdd n₁ e.1, Fin.natAdd n₁ e.2)) := by
  let w₁ : Fin n₁ × Fin n₁ → ℝ := fun e ↦ w (Fin.castAdd n₂ e.1, Fin.castAdd n₂ e.2)
  let w₂ : Fin n₂ × Fin n₂ → ℝ := fun e ↦ w (Fin.natAdd n₁ e.1, Fin.natAdd n₁ e.2)
  let M₁ := optPlanarMatching n₁ τ₁ w₁
  let M₂ := optPlanarMatching n₂ τ₂ w₂
  have h1 := optPlanarMatching_spec hτ₁ w₁
  have h2 := optPlanarMatching_spec hτ₂ w₂
  have hM := isPlanarMatching_shiftUnionPlanarMatching h1.1 h2.1
  have hcard : τ₁ + τ₂ ≤ ((shiftUnionPlanarMatching M₁ M₂).card : ℝ) := by
    rw [card_shiftUnionPlanarMatching, Nat.cast_add]
    exact add_le_add h1.2.1 h2.2.1
  calc minWeightPlanarMatching (n₁ + n₂) (τ₁ + τ₂) w
      ≤ matchingWeight w (shiftUnionPlanarMatching M₁ M₂) :=
        minWeightPlanarMatching_le w hM hcard
    _ = matchingWeight w₁ M₁ + matchingWeight w₂ M₂ :=
        matchingWeight_shiftUnionPlanarMatching w M₁ M₂
    _ = minWeightPlanarMatching n₁ τ₁ w₁ + minWeightPlanarMatching n₂ τ₂ w₂ := by
        rw [h1.2.2.1, h2.2.2.1]

private lemma maxConstrainedPlanarMatchingSize_sub_le_of_eq_off {n : ℕ} (L : ℝ)
    {y₁ y₂ : Fin n × Fin n → Bool} {e : Fin n × Fin n}
    (hoff : ∀ f, f ≠ e → y₁ f = y₂ f) :
    (maxConstrainedPlanarMatchingSize n L y₁ : ℝ) -
      (maxConstrainedPlanarMatchingSize n L y₂ : ℝ) ≤
      if e ∈ optConstrainedPlanarMatching n L y₁ then 1 else 0 := by
  let W₁ := optConstrainedPlanarMatching n L y₁
  have hspec := optConstrainedPlanarMatching_spec n L y₁
  have hW₀_sub : W₁.erase e ⊆ (constrainedEdges n L).filter (fun f ↦ y₂ f = true) := by
    intro f hf
    rw [Finset.mem_erase] at hf
    refine Finset.mem_filter.mpr ⟨mem_constrainedEdges.mpr ?_, ?_⟩
    · exact ((isLengthConstrainedPlanarMatching_iff L W₁).mp hspec.1).2 f hf.2
    · rw [← hoff f hf.1]; exact hspec.2.1 f hf.2
  have hW₀_PM : IsPlanarMatching (W₁.erase e) :=
    ((isLengthConstrainedPlanarMatching_iff L W₁).mp hspec.1).1.subset (Finset.erase_subset e W₁)
  have hle : (W₁.erase e).card ≤ maxConstrainedPlanarMatchingSize n L y₂ := by
    rw [maxConstrainedPlanarMatchingSize_def]; exact card_le_maxPlanarMatchingSize hW₀_sub hW₀_PM
  have hcard_W₁ : W₁.card = (W₁.erase e).card + (if e ∈ W₁ then 1 else 0) := by
    split_ifs with he
    · exact (Finset.card_erase_add_one he).symm
    · rw [Finset.erase_eq_of_notMem he, add_zero]
  have hnat : maxConstrainedPlanarMatchingSize n L y₁ ≤
      maxConstrainedPlanarMatchingSize n L y₂ + (if e ∈ W₁ then 1 else 0) := by
    rw [← hspec.2.2, hcard_W₁]; exact Nat.add_le_add_right hle _
  have hreal : (maxConstrainedPlanarMatchingSize n L y₁ : ℝ) ≤
      (maxConstrainedPlanarMatchingSize n L y₂ : ℝ) + (if e ∈ W₁ then (1 : ℝ) else 0) := by
    split_ifs with he
    · simp only [he, ↓reduceIte] at hnat; exact_mod_cast hnat
    · simp only [he, ↓reduceIte, add_zero] at hnat; exact_mod_cast hnat
  linarith

/-- Single-edge resampling difference for `U_n(L)`: changing one edge state `y e` shifts
`maxConstrainedPlanarMatchingSize` by at most `1_{e ∈ W} + 1_{e ∈ W'}`. -/
theorem abs_maxConstrainedPlanarMatchingSize_update_sub_le {n : ℕ} (L : ℝ)
    (y : Fin n × Fin n → Bool) (e : Fin n × Fin n) (b : Bool) :
    |(maxConstrainedPlanarMatchingSize n L y : ℝ) -
        (maxConstrainedPlanarMatchingSize n L (Function.update y e b) : ℝ)| ≤
      (if e ∈ optConstrainedPlanarMatching n L y then 1 else 0) +
        (if e ∈ optConstrainedPlanarMatching n L (Function.update y e b) then 1 else 0) := by
  have h1 := maxConstrainedPlanarMatchingSize_sub_le_of_eq_off L
    (y₁ := y) (y₂ := Function.update y e b) (e := e)
    (fun f hf ↦ (Function.update_of_ne hf b y).symm)
  have h2 := maxConstrainedPlanarMatchingSize_sub_le_of_eq_off L
    (y₁ := Function.update y e b) (y₂ := y) (e := e)
    (fun f hf ↦ Function.update_of_ne hf b y)
  have hi1 : (0 : ℝ) ≤ if e ∈ optConstrainedPlanarMatching n L y then 1 else 0 := by
    split_ifs <;> norm_num
  have hi2 : (0 : ℝ) ≤
      if e ∈ optConstrainedPlanarMatching n L (Function.update y e b) then 1 else 0 := by
    split_ifs <;> norm_num
  rw [abs_le]
  constructor <;> linarith

private lemma matchingWeight_update_sub {n : ℕ} (w : Fin n × Fin n → ℝ) (e : Fin n × Fin n)
    (v : ℝ) (M : Finset (Fin n × Fin n)) :
    matchingWeight (Function.update w e v) M - matchingWeight w M =
      if e ∈ M then v - w e else 0 := by
  rw [matchingWeight_def, matchingWeight_def]
  split_ifs with he
  · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
    · simp
    · intro f _ hfe; simp [Function.update_of_ne hfe]
    · intro hne; exact absurd he hne
  · rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hne : f ≠ e := fun h ↦ he (h ▸ hf)
    exact Function.update_of_ne hne v w

/-- Upper difference bound for `minWeightPlanarMatching` under single-edge weight replacement. -/
theorem minWeightPlanarMatching_update_sub_le {n : ℕ} {τ : ℝ} (hτ : τ ≤ (n : ℝ))
    {w : Fin n × Fin n → ℝ} {e : Fin n × Fin n} (hwe : 0 ≤ w e) (v : ℝ) :
    minWeightPlanarMatching n τ (Function.update w e v) - minWeightPlanarMatching n τ w ≤
      v * (if e ∈ optPlanarMatching n τ w then 1 else 0) := by
  let M := optPlanarMatching n τ w
  have hspec := optPlanarMatching_spec hτ w
  have hle := minWeightPlanarMatching_le (Function.update w e v) hspec.1 hspec.2.1
  have hdiff := matchingWeight_update_sub w e v M
  rw [← hspec.2.2.1]
  have hsub : minWeightPlanarMatching n τ (Function.update w e v) - matchingWeight w M ≤
      if e ∈ M then v - w e else 0 := by linarith
  refine hsub.trans ?_
  split_ifs
  · simp only [mul_one]; linarith
  · simp

/-- Lower difference bound for `minWeightPlanarMatching` under single-edge weight replacement. -/
theorem minWeightPlanarMatching_sub_update_le {n : ℕ} {τ : ℝ} (hτ : τ ≤ (n : ℝ))
    (w : Fin n × Fin n → ℝ) (e : Fin n × Fin n) {v : ℝ} (hv : 0 ≤ v) :
    minWeightPlanarMatching n τ w - minWeightPlanarMatching n τ (Function.update w e v) ≤
      w e * (if e ∈ optPlanarMatching n τ (Function.update w e v) then 1 else 0) := by
  let w' := Function.update w e v
  let M' := optPlanarMatching n τ w'
  have hspec := optPlanarMatching_spec hτ w'
  have hle := minWeightPlanarMatching_le w hspec.1 hspec.2.1
  have hdiff := matchingWeight_update_sub w e v M'
  rw [← hspec.2.2.1]
  have hneg : matchingWeight w M' - matchingWeight w' M' =
      if e ∈ M' then w e - v else 0 := by
    change matchingWeight w M' - matchingWeight (Function.update w e v) M' = _
    rw [← neg_sub (matchingWeight (Function.update w e v) M'), hdiff]
    split_ifs <;> ring
  have hsub : minWeightPlanarMatching n τ w - matchingWeight w' M' ≤
      if e ∈ M' then w e - v else 0 := by linarith
  refine hsub.trans ?_
  split_ifs
  · simp only [mul_one]; linarith
  · simp

/-- Symmetric absolute single-edge resampling bound for `M_n(τ)`:
`|M_n(w) - M_n(w')| ≤ w(e) * 1_{e ∈ M'} + v * 1_{e ∈ M}` when `w(e) ≥ 0` and `v ≥ 0`. -/
theorem abs_minWeightPlanarMatching_sub_update_le {n : ℕ} {τ : ℝ} (hτ : τ ≤ (n : ℝ))
    {w : Fin n × Fin n → ℝ} {e : Fin n × Fin n} (hwe : 0 ≤ w e) {v : ℝ} (hv : 0 ≤ v) :
    |minWeightPlanarMatching n τ w - minWeightPlanarMatching n τ (Function.update w e v)| ≤
      w e * (if e ∈ optPlanarMatching n τ (Function.update w e v) then 1 else 0) +
        v * (if e ∈ optPlanarMatching n τ w then 1 else 0) := by
  have h1 := minWeightPlanarMatching_sub_update_le hτ w e hv
  have h2 := minWeightPlanarMatching_update_sub_le hτ hwe v
  have hnn1 : 0 ≤ w e * (if e ∈ optPlanarMatching n τ (Function.update w e v) then 1 else 0) := by
    split_ifs <;> linarith
  have hnn2 : 0 ≤ v * (if e ∈ optPlanarMatching n τ w then 1 else 0) := by
    split_ifs <;> linarith
  rw [abs_le]
  constructor <;> linarith

/-- The finite set of all planar matchings in `K_{n,n}` of exact cardinality `t`. -/
def planarMatchingsOfCard (n t : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  Finset.univ.filter (fun M ↦ IsPlanarMatching M ∧ M.card = t)

/-- Membership criterion for `planarMatchingsOfCard`. -/
@[simp]
theorem mem_planarMatchingsOfCard {n t : ℕ} {M : Finset (Fin n × Fin n)} :
    M ∈ planarMatchingsOfCard n t ↔ IsPlanarMatching M ∧ M.card = t := by
  simp [planarMatchingsOfCard]

private lemma isPlanarMatching_injOn_fst {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsPlanarMatching M) :
    Set.InjOn (Prod.fst : Fin n × Fin n → Fin n) (M : Set (Fin n × Fin n)) := by
  intro e₁ he₁ e₂ he₂ heq
  by_contra hne
  rcases (planarCompatible_iff e₁ e₂).mp ((isPlanarMatching_iff M).mp hM e₁ he₁ e₂ he₂ hne) with
      ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ (heq ▸ hlt)

private lemma isPlanarMatching_injOn_snd {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsPlanarMatching M) :
    Set.InjOn (Prod.snd : Fin n × Fin n → Fin n) (M : Set (Fin n × Fin n)) := by
  intro e₁ he₁ e₂ he₂ heq
  by_contra hne
  rcases (planarCompatible_iff e₁ e₂).mp ((isPlanarMatching_iff M).mp hM e₁ he₁ e₂ he₂ hne) with
      ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> exact lt_irrefl _ (heq ▸ hlt)

/-- Exact count of planar matchings of size `t` in `K_{n,n}`:
`#{M | IsPlanarMatching M ∧ M.card = t} = (n.choose t)^2`. -/
theorem card_planarMatchingsOfCard (n t : ℕ) :
    (planarMatchingsOfCard n t).card = (n.choose t) ^ 2 := by
  let target :=
    ((Finset.univ : Finset (Fin n)).powersetCard t) ×ˢ
      ((Finset.univ : Finset (Fin n)).powersetCard t)
  have hbij : (planarMatchingsOfCard n t).card = target.card := by
    refine Finset.card_bij (fun M _ ↦ (M.image Prod.fst, M.image Prod.snd)) ?_ ?_ ?_
    · intro M hM
      rw [mem_planarMatchingsOfCard] at hM
      simp only [target, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
        Finset.card_image_of_injOn (isPlanarMatching_injOn_fst hM.1),
        Finset.card_image_of_injOn (isPlanarMatching_injOn_snd hM.1), hM.2, and_self]
    · intro M₁ h₁ M₂ h₂ heq
      rw [mem_planarMatchingsOfCard] at h₁ h₂
      obtain ⟨t₁, u₁, v₁, ht₁, hM₁⟩ := (isPlanarMatching_iff_exists_orderEmbedding M₁).mp h₁.1
      obtain ⟨t₂, u₂, v₂, ht₂, hM₂⟩ := (isPlanarMatching_iff_exists_orderEmbedding M₂).mp h₂.1
      have hcard1 : t₁ = t := ht₁.symm.trans h₁.2
      have hcard2 : t₂ = t := ht₂.symm.trans h₂.2
      clear ht₁ ht₂
      subst t₁
      subst t₂
      have hfst : M₁.image Prod.fst = M₂.image Prod.fst := (Prod.ext_iff.mp heq).1
      have hsnd : M₁.image Prod.snd = M₂.image Prod.snd := (Prod.ext_iff.mp heq).2
      have hA_card : (M₁.image Prod.fst).card = t := by
        rw [hM₁, Finset.image_image]
        change (Finset.univ.image (fun k ↦ u₁ k)).card = t
        rw [Finset.card_image_of_injective _ u₁.injective, Finset.card_fin]
      have hB_card : (M₁.image Prod.snd).card = t := by
        rw [hM₁, Finset.image_image]
        change (Finset.univ.image (fun k ↦ v₁ k)).card = t
        rw [Finset.card_image_of_injective _ v₁.injective, Finset.card_fin]
      have hu₁ : u₁ = (M₁.image Prod.fst).orderEmbOfFin hA_card :=
        Finset.orderEmbOfFin_unique' hA_card fun k ↦ by
          rw [hM₁, Finset.mem_image]
          exact ⟨(u₁ k, v₁ k), Finset.mem_image_of_mem _ (Finset.mem_univ k), rfl⟩
      have hu₂ : u₂ = (M₁.image Prod.fst).orderEmbOfFin hA_card :=
        Finset.orderEmbOfFin_unique' hA_card fun k ↦ by
          rw [hfst, hM₂, Finset.mem_image]
          exact ⟨(u₂ k, v₂ k), Finset.mem_image_of_mem _ (Finset.mem_univ k), rfl⟩
      have hv₁ : v₁ = (M₁.image Prod.snd).orderEmbOfFin hB_card :=
        Finset.orderEmbOfFin_unique' hB_card fun k ↦ by
          rw [hM₁, Finset.mem_image]
          exact ⟨(u₁ k, v₁ k), Finset.mem_image_of_mem _ (Finset.mem_univ k), rfl⟩
      have hv₂ : v₂ = (M₁.image Prod.snd).orderEmbOfFin hB_card :=
        Finset.orderEmbOfFin_unique' hB_card fun k ↦ by
          rw [hsnd, hM₂, Finset.mem_image]
          exact ⟨(u₂ k, v₂ k), Finset.mem_image_of_mem _ (Finset.mem_univ k), rfl⟩
      rw [hM₁, hM₂, hu₁, hu₂, hv₁, hv₂]
    · rintro ⟨A, B⟩ hAB
      simp only [target, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hAB
      let u := A.orderEmbOfFin hAB.1
      let v := B.orderEmbOfFin hAB.2
      let M : Finset (Fin n × Fin n) := Finset.univ.image (fun k ↦ (u k, v k))
      have hinj : Function.Injective (fun k : Fin t ↦ (u k, v k)) :=
        fun _ _ h ↦ u.injective (Prod.ext_iff.mp h).1
      have hcard : M.card = t := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hPM : IsPlanarMatching M :=
        (isPlanarMatching_iff_exists_orderEmbedding M).mpr ⟨t, u, v, hcard, rfl⟩
      refine ⟨M, mem_planarMatchingsOfCard.mpr ⟨hPM, hcard⟩, Prod.ext ?_ ?_⟩
      · change M.image Prod.fst = A
        rw [Finset.image_image]
        exact Finset.image_orderEmbOfFin_univ A hAB.1
      · change M.image Prod.snd = B
        rw [Finset.image_image]
        exact Finset.image_orderEmbOfFin_univ B hAB.2
  rw [hbij]
  simp [target, sq]

/-- Exponential upper bound on binomial coefficients:
`(n.choose k : ℝ) ≤ (n * exp 1 / k)^k` for `1 ≤ k`. -/
theorem choose_le_mul_exp_div_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have h3 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
  calc (n.choose k : ℝ)
      ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := h1
    _ = ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        rw [div_pow]; field_simp
    _ ≤ ((n : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k := by gcongr; exact h2.trans_eq h3
    _ = ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by rw [← mul_pow, div_mul_eq_mul_div]

end PerturbationsAndCounting

end Papers.arxiv_2504_06999
