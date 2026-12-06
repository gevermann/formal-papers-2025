module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Bo Ning, "A new spectral Turán
   theorem for weighted graphs and consequences", arXiv:2510.26410,
   https://arxiv.org/abs/2510.26410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalClique
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Shared Definitions and Helper API for Weighted Spectral Turán Theory (`arXiv:2510.26410`)

Shared definitions, canonical carrier bridges, Frobenius norm identities, symmetric spectral radius
bounds, local clique ratio factors/matrices, and complete multipartite partition predicates used
throughout the formalization of Liu and Ning, *A new spectral Turán theorem for weighted graphs and
consequences* (`arXiv:2510.26410`).

## Main declarations

- **Weighted spectral radius & symmetric Rayleigh/Frobenius tools**:
  `Papers.arxiv_2510_26410.weightedSpectralRadius`,
  `Papers.arxiv_2510_26410.exists_unit_eigenvector_weightedSpectralRadius`,
  `Papers.arxiv_2510_26410.abs_dotProduct_mulVec_le_weightedSpectralRadius`,
  `Papers.arxiv_2510_26410.frobeniusNorm_sq_edgeWeightedAdjMatrix`,
  `Papers.arxiv_2510_26410.weightedSpectralRadius_sq_lt_frobeniusNorm_sq_of_ne_zero`,
  `Papers.arxiv_2510_26410.sum_edgeFinset_lift_add`.
- **Local clique factors, weight matrices & Turán bound**:
  `Papers.arxiv_2510_26410.edgeCliqueFactor`, `Papers.arxiv_2510_26410.vertexCliqueFactor`,
  `Papers.arxiv_2510_26410.weightedTuranBound`,
  `Papers.arxiv_2510_26410.vertexCliqueWeightMatrix`,
  `Papers.arxiv_2510_26410.edgeCliqueWeightMatrix`.
- **Simplex vectors & multipartite extremal predicates**:
  `Papers.arxiv_2510_26410.IsSimplexVec`,
  `Papers.arxiv_2510_26410.IsCompleteMultipartiteOn`,
  `Papers.arxiv_2510_26410.IsRegularCompleteMultipartite`,
  `Papers.arxiv_2510_26410.partVec`, `Papers.arxiv_2510_26410.complPartVec`,
  `Papers.arxiv_2510_26410.IsWeightedTuranExtremal`.

## Source correspondence

Corresponds to notation and preliminaries in Section 1 and Section 3 of `arXiv:2510.26410`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_26410

open scoped Finset Matrix Matrix.Norms.Frobenius

/-! ### 1. Frobenius Norm and Symmetric Matrix Spectral Helpers -/

section MatrixHelpers

variable {V : Type*} [Fintype V]

/-- For a real matrix `A`, the square of its Frobenius norm equals `∑ i, ∑ j, (A i j) ^ 2`. -/
theorem frobeniusNorm_sq_eq_sum_sq (A : Matrix V V ℝ) :
    ‖A‖ ^ 2 = ∑ i : V, ∑ j : V, (A i j) ^ 2 := by
  have h0 : 0 ≤ ∑ i : V, ∑ j : V, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Matrix.frobenius_norm_def]
  have hnorm : ∀ i j, ‖A i j‖ ^ (2 : ℝ) = (A i j) ^ 2 := fun i j ↦ by
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  simp_rw [hnorm, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt h0

/-- For any real symmetric matrix `A` on a nonempty finite index type, there exists a unit
eigenvector `x` with eigenvalue `μ` satisfying `|μ| = A.realSpectralRadius`. -/
theorem isSymm_exists_unit_eigenvector_realSpectralRadius [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) :
    ∃ (μ : ℝ) (x : V → ℝ), |μ| = A.realSpectralRadius ∧ x ⬝ᵥ x = 1 ∧ A *ᵥ x = μ • x := by
  rw [hA.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue]
  rcases le_total hA.maxEigenvalue (-hA.minEigenvalue) with hle | hle
  · obtain ⟨x, hx_unit, hx_eig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have hneg_nonneg : 0 ≤ -hA.minEigenvalue := by
      have h0 : (0 : ℝ) ≤ A.realSpectralRadius := A.realSpectralRadius_nonneg
      rw [hA.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue, max_eq_right hle] at h0
      exact h0
    refine ⟨hA.minEigenvalue, x, ?_, hx_unit, hx_eig⟩
    rw [max_eq_right hle, abs_of_nonpos (neg_nonneg.mp hneg_nonneg)]
  · obtain ⟨x, hx_unit, hx_eig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    have hmax_nonneg : 0 ≤ hA.maxEigenvalue := by
      have h0 : (0 : ℝ) ≤ A.realSpectralRadius := A.realSpectralRadius_nonneg
      rw [hA.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue, max_eq_left hle] at h0
      exact h0
    refine ⟨hA.maxEigenvalue, x, ?_, hx_unit, hx_eig⟩
    rw [max_eq_left hle, abs_of_nonneg hmax_nonneg]

/-- Rayleigh inequality for real symmetric matrices:
`|x ⬝ᵥ (A *ᵥ x)| ≤ A.realSpectralRadius * (x ⬝ᵥ x)`. -/
theorem abs_dotProduct_mulVec_le_realSpectralRadius {A : Matrix V V ℝ} (hA : A.IsSymm)
    (x : V → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ A.realSpectralRadius * (x ⬝ᵥ x) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hmax : x ⬝ᵥ (A *ᵥ x) ≤ hA.maxEigenvalue * (x ⬝ᵥ x) :=
      hA.dotProduct_mulVec_le_maxEigenvalue_mul x
    have hmin : hA.minEigenvalue * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) :=
      hA.minEigenvalue_mul_dotProduct_le x
    have hxx : 0 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (x v)
    have h1 : hA.maxEigenvalue ≤ A.realSpectralRadius := hA.maxEigenvalue_le_realSpectralRadius
    have h2 : -A.realSpectralRadius ≤ hA.minEigenvalue := hA.neg_realSpectralRadius_le_minEigenvalue
    refine abs_le.mpr ⟨?_, ?_⟩
    · calc
        -(A.realSpectralRadius * (x ⬝ᵥ x)) = (-A.realSpectralRadius) * (x ⬝ᵥ x) := by ring
        _ ≤ hA.minEigenvalue * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right h2 hxx
        _ ≤ x ⬝ᵥ (A *ᵥ x) := hmin
    · exact hmax.trans (mul_le_mul_of_nonneg_right h1 hxx)

/-- For any nonzero real symmetric matrix `A` with zero trace,
`A.realSpectralRadius ^ 2 < ‖A‖ ^ 2`. -/
theorem realSpectralRadius_sq_lt_frobeniusNorm_sq_of_trace_zero {A : Matrix V V ℝ} (hA : A.IsSymm)
    (htr : A.trace = 0) (hne : A ≠ 0) :
    A.realSpectralRadius ^ 2 < ‖A‖ ^ 2 := by
  classical
  have hne_V : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hne (Subsingleton.elim A 0)
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have htr1 : ∑ i : V, hH.eigenvalues i = 0 := by
    have h1 := hH.trace_pow_eq_sum_eigenvalues_pow 1
    simpa [pow_one, htr] using h1.symm
  have hA_sq_tr : (A ^ 2).trace = ‖A‖ ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum_sq, Matrix.trace]
    simp only [Matrix.diag, sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = A i j := by
      simpa [Matrix.transpose_apply] using (congrFun (congrFun hA.eq j) i).symm
    rw [hij]
  have hsum_sq : ∑ i : V, (hH.eigenvalues i) ^ 2 = ‖A‖ ^ 2 := by
    have h2 := hH.trace_pow_eq_sum_eigenvalues_pow 2
    simpa [hA_sq_tr] using h2.symm
  have hnorm_pos : 0 < ‖A‖ ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum_sq]
    obtain ⟨i₀, j₀, hij⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hne (Matrix.ext fun i j ↦ h0 i j)
    have hle : (A i₀ j₀) ^ 2 ≤ ∑ i : V, ∑ j : V, (A i j) ^ 2 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (A i₀ j)) (Finset.mem_univ j₀)).trans
        (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j))
          (Finset.mem_univ i₀))
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hij) hle
  rw [hA.realSpectralRadius_eq_max_abs_eigenvalues]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : V ↦ |hH.eigenvalues i|)
  rw [hi₀, sq_abs]
  have hrest_pos : 0 < ∑ j ∈ Finset.univ.erase i₀, (hH.eigenvalues j) ^ 2 := by
    by_contra hle
    have hzero : ∀ j ∈ Finset.univ.erase i₀, hH.eigenvalues j = 0 := by
      have h0 : ∑ j ∈ Finset.univ.erase i₀, (hH.eigenvalues j) ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      intro j hj
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp h0 j hj)
    have hi₀_zero : hH.eigenvalues i₀ = 0 := by
      have hsplit :=
        Finset.add_sum_erase Finset.univ (fun j ↦ hH.eigenvalues j) (Finset.mem_univ i₀)
      have hsum_erase : ∑ j ∈ Finset.univ.erase i₀, hH.eigenvalues j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hzero j hj
      linarith
    have hall : ∑ j : V, (hH.eigenvalues j) ^ 2 = 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (hH.eigenvalues j) ^ 2)
        (Finset.mem_univ i₀), hi₀_zero, zero_pow two_ne_zero, zero_add]
      exact Finset.sum_eq_zero fun j hj ↦ by simp [hzero j hj]
    linarith
  have hsplit_sq := Finset.add_sum_erase Finset.univ (fun j ↦ (hH.eigenvalues j) ^ 2)
    (Finset.mem_univ i₀)
  linarith

end MatrixHelpers

/-! ### 2. Weighted Spectral Radius and Edge-Sum Identities -/

section WeightedSpectralRadius

variable {V : Type*} [Fintype V]

/-- The spectral radius `λ(G)` of a weighted graph `(G, w)`, defined as the real spectral radius
of `G.edgeWeightedAdjMatrix w`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) : ℝ :=
  (G.edgeWeightedAdjMatrix w).realSpectralRadius

theorem weightedSpectralRadius_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) :
    weightedSpectralRadius G w = (G.edgeWeightedAdjMatrix w).realSpectralRadius :=
  rfl

@[simp]
theorem weightedSpectralRadius_const_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedSpectralRadius G (fun _ _ ↦ 1) = G.adjSpectralRadius := by
  rw [weightedSpectralRadius_def, G.edgeWeightedAdjMatrix_const_one_eq_adjMatrix,
    SimpleGraph.adjSpectralRadius_def]

theorem weightedSpectralRadius_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) :
    0 ≤ weightedSpectralRadius G w :=
  Matrix.realSpectralRadius_nonneg _

@[simp]
theorem weightedSpectralRadius_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (w : V → V → ℝ) :
    weightedSpectralRadius (⊥ : SimpleGraph V) w = 0 := by
  rw [weightedSpectralRadius_def, SimpleGraph.edgeWeightedAdjMatrix_bot,
    Matrix.realSpectralRadius_zero]

theorem weightedSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) :
    weightedSpectralRadius G w = 0 := by
  rw [weightedSpectralRadius_def, Matrix.realSpectralRadius_isEmpty]

theorem abs_le_weightedSpectralRadius_of_mulVec_eq_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) {μ : ℝ} {x : V → ℝ} (hx : x ≠ 0)
    (heig : G.edgeWeightedAdjMatrix w *ᵥ x = μ • x) :
    |μ| ≤ weightedSpectralRadius G w :=
  Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hx heig

theorem exists_unit_eigenvector_weightedSpectralRadius [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) :
    ∃ (μ : ℝ) (x : V → ℝ),
      |μ| = weightedSpectralRadius G w ∧ x ⬝ᵥ x = 1 ∧
      G.edgeWeightedAdjMatrix w *ᵥ x = μ • x :=
  isSymm_exists_unit_eigenvector_realSpectralRadius (G.isSymm_edgeWeightedAdjMatrix w hw)

theorem abs_dotProduct_mulVec_le_weightedSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (x : V → ℝ) :
    |x ⬝ᵥ (G.edgeWeightedAdjMatrix w *ᵥ x)| ≤ weightedSpectralRadius G w * (x ⬝ᵥ x) :=
  abs_dotProduct_mulVec_le_realSpectralRadius (G.isSymm_edgeWeightedAdjMatrix w hw) x

private lemma sum_adj_eq_two_mul_sum_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) :
    ∑ u : V, ∑ v : V, (if G.Adj u v then f u v else 0) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
  classical
  let g : Sym2 V → ℝ := Sym2.lift ⟨f, hf⟩
  have hdouble :
      ∑ u : V, ∑ v : V, (if G.Adj u v then f u v else 0) = ∑ d : G.Dart, g d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : G.Dart))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg SimpleGraph.Dart.toProd h)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩)
      fun _ _ ↦ rfl
  have hfiber : ∑ d : G.Dart, g d.edge = 2 * ∑ e ∈ G.edgeFinset, g e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge) (t := G.edgeFinset)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hconst :
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g d.edge =
          ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g e :=
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hconst, Finset.sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he),
      nsmul_eq_mul, Nat.cast_ofNat]
  exact hdouble.trans hfiber

/-- Undirected edge-sum formula for the quadratic form of `G.edgeWeightedAdjMatrix w`. -/
theorem dotProduct_edgeWeightedAdjMatrix_mulVec_eq_two_mul_sum (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) (x : V → ℝ) :
    x ⬝ᵥ (G.edgeWeightedAdjMatrix w *ᵥ x) =
      2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ w u v * x u * x v,
          fun u v ↦ by simp only [hw u v]; ring⟩ e := by
  have hquad :
      x ⬝ᵥ (G.edgeWeightedAdjMatrix w *ᵥ x) =
        ∑ u : V, ∑ v : V, if G.Adj u v then w u v * x u * x v else 0 := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.edgeWeightedAdjMatrix_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  rw [hquad, sum_adj_eq_two_mul_sum_edgeFinset]

/-- Frobenius norm squared of `G.edgeWeightedAdjMatrix w` equals `2 * ∑_{e ∈ E(G)} w(e)^2`. -/
theorem frobeniusNorm_sq_edgeWeightedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    ‖G.edgeWeightedAdjMatrix w‖ ^ 2 =
      2 * ∑ e ∈ G.edgeFinset, (Sym2.lift ⟨w, hw⟩ e) ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum_sq]
  have hite :
      ∑ u : V, ∑ v : V, (G.edgeWeightedAdjMatrix w u v) ^ 2 =
        ∑ u : V, ∑ v : V, if G.Adj u v then (w u v) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [SimpleGraph.edgeWeightedAdjMatrix_apply]
    split_ifs <;> simp
  rw [hite, sum_adj_eq_two_mul_sum_edgeFinset G (fun u v ↦ (w u v) ^ 2)
    (fun u v ↦ by rw [hw u v])]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp

/-- For any symmetric edge weight with `G.edgeWeightedAdjMatrix w ≠ 0`,
`weightedSpectralRadius G w ^ 2 < ‖G.edgeWeightedAdjMatrix w‖ ^ 2`. -/
theorem weightedSpectralRadius_sq_lt_frobeniusNorm_sq_of_ne_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    (hne : G.edgeWeightedAdjMatrix w ≠ 0) :
    weightedSpectralRadius G w ^ 2 < ‖G.edgeWeightedAdjMatrix w‖ ^ 2 :=
  realSpectralRadius_sq_lt_frobeniusNorm_sq_of_trace_zero
    (G.isSymm_edgeWeightedAdjMatrix w hw) (G.trace_edgeWeightedAdjMatrix w) hne

/-- Rayleigh bound on the all-ones vector:
`2 * ∑ e ∈ G.edgeFinset, w(e) ≤ n * λ(G)`. -/
theorem two_mul_sum_edgeWeight_le_card_mul_weightedSpectralRadius (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e ≤
      (Fintype.card V : ℝ) * weightedSpectralRadius G w := by
  let ones : V → ℝ := fun _ ↦ 1
  have hdot :
      ones ⬝ᵥ (G.edgeWeightedAdjMatrix w *ᵥ ones) =
        2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e := by
    rw [dotProduct_edgeWeightedAdjMatrix_mulVec_eq_two_mul_sum G w hw ones]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => simp [ones]
  have hones : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by
    simp [ones, dotProduct]
  have hray := abs_dotProduct_mulVec_le_weightedSpectralRadius G hw ones
  rw [hdot, hones] at hray
  exact (le_abs_self _).trans hray |>.trans (le_of_eq (mul_comm _ _))

/-- Edge-incidence sum identity: summing `f u + f v` over edges `s(u, v) ∈ G.edgeFinset`
equals `∑ v, G.degree v * f v`. -/
theorem sum_edgeFinset_lift_add (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ f u + f v, fun _ _ ↦ add_comm _ _⟩ e =
      ∑ v : V, (G.degree v : ℝ) * f v := by
  have h1 : ∀ u : V, ∑ v : V, (if G.Adj u v then f u else 0) = (G.degree u : ℝ) * f u := fun u ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← G.neighborFinset_eq_filter,
      G.card_neighborFinset_eq_degree]
  have h2 : ∑ u : V, ∑ v : V, (if G.Adj u v then f v else 0) =
      ∑ v : V, (G.degree v : ℝ) * f v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcomm : ∑ u : V, (if G.Adj u v then f v else 0) =
        ∑ u : V, (if G.Adj v u then f v else 0) :=
      Finset.sum_congr rfl fun u _ ↦ by rw [if_congr (G.adj_comm u v) rfl rfl]
    rw [hcomm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  have hsplit : ∑ u : V, ∑ v : V, (if G.Adj u v then f u + f v else 0) =
      2 * ∑ v : V, (G.degree v : ℝ) * f v := by
    have hsep : ∑ u : V, ∑ v : V, (if G.Adj u v then f u + f v else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then f u else 0) +
          (∑ u : V, ∑ v : V, if G.Adj u v then f v else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    rw [hsep, Finset.sum_congr rfl fun u _ ↦ h1 u, h2, two_mul]
  have hdouble := sum_adj_eq_two_mul_sum_edgeFinset G (fun u v ↦ f u + f v)
    (fun _ _ ↦ add_comm _ _)
  linarith

end WeightedSpectralRadius

/-! ### 3. Local Clique Ratios, Weight Matrices, and Simplex Vectors -/

section LocalCliqueMatrices

variable {V : Type*}

/-- Edge clique factor `(cl(e) - 1) / cl(e)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def edgeCliqueFactor (G : SimpleGraph V) (e : Sym2 V) : ℝ :=
  ((G.edgeCliqueNum e : ℝ) - 1) / (G.edgeCliqueNum e : ℝ)

theorem edgeCliqueFactor_def (G : SimpleGraph V) (e : Sym2 V) :
    edgeCliqueFactor G e = ((G.edgeCliqueNum e : ℝ) - 1) / (G.edgeCliqueNum e : ℝ) :=
  rfl

theorem edgeCliqueFactor_eq_one_sub_inv {G : SimpleGraph V} {e : Sym2 V}
    (hne : G.edgeCliqueNum e ≠ 0) :
    edgeCliqueFactor G e = 1 - 1 / (G.edgeCliqueNum e : ℝ) := by
  have hpos : (0 : ℝ) < G.edgeCliqueNum e := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  rw [edgeCliqueFactor_def]
  field_simp [hpos.ne']

theorem edgeCliqueFactor_nonneg [Finite V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    0 ≤ edgeCliqueFactor G s(u, v) := by
  have h2 : (2 : ℝ) ≤ G.edgeCliqueNum s(u, v) := by
    exact_mod_cast G.two_le_edgeCliqueNum_of_adj h
  rw [edgeCliqueFactor_def]
  exact div_nonneg (by linarith) (by linarith)

theorem edgeCliqueFactor_le_of_le [Finite V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v)
    {r : ℕ} (hle : G.edgeCliqueNum s(u, v) ≤ r) :
    edgeCliqueFactor G s(u, v) ≤ ((r : ℝ) - 1) / (r : ℝ) := by
  have h2 : (2 : ℝ) ≤ G.edgeCliqueNum s(u, v) := by
    exact_mod_cast G.two_le_edgeCliqueNum_of_adj h
  have hr : (G.edgeCliqueNum s(u, v) : ℝ) ≤ r := by exact_mod_cast hle
  rw [edgeCliqueFactor_eq_one_sub_inv (by
    have := G.two_le_edgeCliqueNum_of_adj h; omega)]
  have hinv : 1 / (r : ℝ) ≤ 1 / (G.edgeCliqueNum s(u, v) : ℝ) :=
    one_div_le_one_div_of_le (by linarith) hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have heq : 1 - 1 / (r : ℝ) = ((r : ℝ) - 1) / (r : ℝ) := by field_simp [hr_pos.ne']
  linarith

/-- Vertex clique factor `(cl(v) - 1) / cl(v)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vertexCliqueFactor (G : SimpleGraph V) (v : V) : ℝ :=
  ((G.vertexCliqueNum v : ℝ) - 1) / (G.vertexCliqueNum v : ℝ)

theorem vertexCliqueFactor_def (G : SimpleGraph V) (v : V) :
    vertexCliqueFactor G v = ((G.vertexCliqueNum v : ℝ) - 1) / (G.vertexCliqueNum v : ℝ) :=
  rfl

theorem vertexCliqueFactor_nonneg [Finite V] (G : SimpleGraph V) (v : V) :
    0 ≤ vertexCliqueFactor G v := by
  have h1 : (1 : ℝ) ≤ G.vertexCliqueNum v := by exact_mod_cast G.one_le_vertexCliqueNum v
  rw [vertexCliqueFactor_def]
  exact div_nonneg (by linarith) (by linarith)

theorem vertexCliqueFactor_pos_of_adj [Finite V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    0 < vertexCliqueFactor G u := by
  have h2 : (2 : ℝ) ≤ G.vertexCliqueNum u := by
    exact_mod_cast G.two_le_vertexCliqueNum_of_adj h
  rw [vertexCliqueFactor_def]
  exact div_pos (by linarith) (by linarith)

theorem vertexCliqueFactor_eq_zero_iff_degree_eq_zero [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    vertexCliqueFactor G v = 0 ↔ G.degree v = 0 := by
  rw [vertexCliqueFactor_def]
  have h1 : (1 : ℝ) ≤ G.vertexCliqueNum v := by exact_mod_cast G.one_le_vertexCliqueNum v
  have hpos : (0 : ℝ) < G.vertexCliqueNum v := by linarith
  rw [div_eq_zero_iff, or_iff_left hpos.ne', sub_eq_zero]
  constructor
  · intro hcl
    have hcl_nat : G.vertexCliqueNum v = 1 := by exact_mod_cast hcl
    by_contra hdeg
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero hdeg)
    have h2 := G.two_le_vertexCliqueNum_of_adj hw
    omega
  · intro hdeg
    have hle := G.vertexCliqueNum_le_degree_add_one v
    have hge := G.one_le_vertexCliqueNum v
    have : G.vertexCliqueNum v = 1 := by omega
    exact_mod_cast this

theorem edgeCliqueFactor_le_vertexCliqueFactor [Finite V] {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) :
    edgeCliqueFactor G s(u, v) ≤ vertexCliqueFactor G u := by
  have hcl : G.edgeCliqueNum s(u, v) ≤ G.vertexCliqueNum u :=
    G.edgeCliqueNum_le_vertexCliqueNum_left h
  have h2 : (2 : ℝ) ≤ G.edgeCliqueNum s(u, v) := by
    exact_mod_cast G.two_le_edgeCliqueNum_of_adj h
  have h1 : (1 : ℝ) ≤ G.vertexCliqueNum u := by exact_mod_cast G.one_le_vertexCliqueNum u
  rw [edgeCliqueFactor_def, vertexCliqueFactor_def]
  have hle : (G.edgeCliqueNum s(u, v) : ℝ) ≤ G.vertexCliqueNum u := by exact_mod_cast hcl
  have hr1 : 1 - 1 / (G.edgeCliqueNum s(u, v) : ℝ) =
      ((G.edgeCliqueNum s(u, v) : ℝ) - 1) / (G.edgeCliqueNum s(u, v) : ℝ) := by
    field_simp [show (G.edgeCliqueNum s(u, v) : ℝ) ≠ 0 by linarith]
  have hr2 : 1 - 1 / (G.vertexCliqueNum u : ℝ) =
      ((G.vertexCliqueNum u : ℝ) - 1) / (G.vertexCliqueNum u : ℝ) := by
    field_simp [show (G.vertexCliqueNum u : ℝ) ≠ 0 by linarith]
  rw [← hr1, ← hr2]
  have hinv := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < G.edgeCliqueNum s(u, v)) hle
  linarith

/-- The weighted Turán upper bound `√(2 ∑_{e ∈ E(G)} ((cl(e)-1)/cl(e)) w(e)^2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedTuranBound [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) : ℝ :=
  Real.sqrt (2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e * (Sym2.lift ⟨w, hw⟩ e) ^ 2)

theorem weightedTuranBound_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    weightedTuranBound G w hw =
      Real.sqrt (2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e * (Sym2.lift ⟨w, hw⟩ e) ^ 2) :=
  rfl

theorem weightedTuranBound_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    0 ≤ weightedTuranBound G w hw :=
  Real.sqrt_nonneg _

/-- The vertex-clique weight matrix `W(G)` with `(u, v)`-entry
`(cl(u)/(cl(u)-1) + cl(v)/(cl(v)-1)) / 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vertexCliqueWeightMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    (1 / 2 : ℝ) *
      ((G.vertexCliqueNum u : ℝ) / ((G.vertexCliqueNum u : ℝ) - 1) +
        (G.vertexCliqueNum v : ℝ) / ((G.vertexCliqueNum v : ℝ) - 1))

theorem vertexCliqueWeightMatrix_def (G : SimpleGraph V) :
    vertexCliqueWeightMatrix G = Matrix.of fun u v ↦
      (1 / 2 : ℝ) *
        ((G.vertexCliqueNum u : ℝ) / ((G.vertexCliqueNum u : ℝ) - 1) +
          (G.vertexCliqueNum v : ℝ) / ((G.vertexCliqueNum v : ℝ) - 1)) :=
  rfl

@[simp]
theorem vertexCliqueWeightMatrix_apply (G : SimpleGraph V) (u v : V) :
    vertexCliqueWeightMatrix G u v =
      (1 / 2 : ℝ) *
        ((G.vertexCliqueNum u : ℝ) / ((G.vertexCliqueNum u : ℝ) - 1) +
          (G.vertexCliqueNum v : ℝ) / ((G.vertexCliqueNum v : ℝ) - 1)) :=
  rfl

theorem isSymm_vertexCliqueWeightMatrix (G : SimpleGraph V) :
    (vertexCliqueWeightMatrix G).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, vertexCliqueWeightMatrix_apply, add_comm]

theorem vertexCliqueWeightMatrix_nonneg (G : SimpleGraph V) (u v : V) :
    0 ≤ vertexCliqueWeightMatrix G u v := by
  have hterm : ∀ k : ℕ, 0 ≤ (k : ℝ) / ((k : ℝ) - 1) := fun k ↦ by
    rcases le_or_gt k 1 with hk | hk
    · interval_cases k <;> simp
    · have hk' : (1 : ℝ) < k := by exact_mod_cast hk
      exact div_nonneg (by linarith) (by linarith)
  simp only [vertexCliqueWeightMatrix_apply]
  exact mul_nonneg (by norm_num) (add_nonneg (hterm _) (hterm _))

/-- The edge-clique weight matrix with `(u, v)`-entry `cl(uv) / (cl(uv) - 1)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def edgeCliqueWeightMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    (G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1)

theorem edgeCliqueWeightMatrix_def (G : SimpleGraph V) :
    edgeCliqueWeightMatrix G = Matrix.of fun u v ↦
      (G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1) :=
  rfl

@[simp]
theorem edgeCliqueWeightMatrix_apply (G : SimpleGraph V) (u v : V) :
    edgeCliqueWeightMatrix G u v =
      (G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1) :=
  rfl

theorem isSymm_edgeCliqueWeightMatrix (G : SimpleGraph V) :
    (edgeCliqueWeightMatrix G).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, edgeCliqueWeightMatrix_apply, Sym2.eq_swap]

theorem edgeCliqueWeightMatrix_nonneg (G : SimpleGraph V) (u v : V) :
    0 ≤ edgeCliqueWeightMatrix G u v := by
  simp only [edgeCliqueWeightMatrix_apply]
  rcases le_or_gt (G.edgeCliqueNum s(u, v)) 1 with hk | hk
  · cases h0 : G.edgeCliqueNum s(u, v) with
    | zero => simp
    | succ m =>
      have : m = 0 := by omega
      subst this; simp
  · have hk' : (1 : ℝ) < G.edgeCliqueNum s(u, v) := by exact_mod_cast hk
    exact div_nonneg (by linarith) (by linarith)

/-- Quadratic form of `W ⊙ G.adjMatrix ℝ` as twice the sum over edges. -/
theorem dotProduct_hadamard_adjMatrix_mulVec [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x) =
      2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ W u v * x u * x v,
          fun u v ↦ by
            have hij : W u v = W v u := by
              simpa [Matrix.transpose_apply] using congrFun (congrFun hW.eq v) u
            dsimp only
            rw [hij]; ring⟩ e := by
  have hhad : W ⊙ G.adjMatrix ℝ = G.edgeWeightedAdjMatrix (fun u v ↦ W u v) := by
    ext u v
    simp only [Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.edgeWeightedAdjMatrix_apply]
    split_ifs <;> simp
  rw [hhad]
  exact dotProduct_edgeWeightedAdjMatrix_mulVec_eq_two_mul_sum G (fun u v ↦ W u v)
    (fun u v ↦ congrFun (congrFun hW.eq v) u) x

/-- Standard probability simplex `Δ^{n-1}` on `V → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsSimplexVec [Fintype V] (x : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ x v) ∧ ∑ v : V, x v = 1

@[simp]
theorem isSimplexVec_iff [Fintype V] (x : V → ℝ) :
    IsSimplexVec x ↔ (∀ v : V, 0 ≤ x v) ∧ ∑ v : V, x v = 1 :=
  Iff.rfl

end LocalCliqueMatrices

end Papers.arxiv_2510_26410
