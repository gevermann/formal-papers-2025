/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Christian Kroer,
   "Strongly Convex Maximization via the Frank-Wolfe Algorithm with the Kurdyka-Łojasiewicz
   Inequality", arXiv:2505.00221, https://arxiv.org/abs/2505.00221. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00221.Basic
public import Papers.arxiv_2505_00221.GradientLikeKL
public import Papers.arxiv_2505_00221.RWL1Split
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Applications 4.2 and 4.3: Sparse PCA and Max-Cut Burer–Monteiro SDP

This module formalizes Sections 4.2 and 4.3 of Aktaş and Kroer (`arXiv:2505.00221`):

1. **Sparse PCA Lower Bound Approach (`Section 4.2`)**:
   - Quadratic objective `spcaObj` (`\eqref{eq:sparse_pca}`) and diagonally shifted strongly convex
     reformulation `spcaShiftedObj` (`\eqref{eq:sparse_pca_strongly_convex}`), with identical
     maximizers (`spca_shifted_isMaxOn_iff`) on any subset of the unit sphere.
   - Equivalence of the shifted GPower update (`\eqref{eq:gpower_algorithm}`) with GFW
     (`gpower_shifted_gfw_step_iff`), global strong convexity and smoothness for
     `σ > ∑ i, ∑ j, |A i j|`, and semialgebraic KL global convergence plus convergence rate
     trichotomy for both the $\ell_0$-constrained (`spcaFeasible`) and $\ell_1$-relaxed
     (`spcaL1Feasible`) problems.
2. **Simple Parallel Algorithm for the Max-Cut SDP Formulation (`Section 4.3`)**:
   - Burer–Monteiro objective `maxCutBMObj` (`\eqref{eq:max_cut_bm}`) and shifted objective
     `maxCutBMShiftedObj` (`\eqref{eq:max_cut_bm_shifted}`) on `obliqueManifold n r`, with
     identical maximizers (`maxCutBM_shifted_isMaxOn_iff`).
   - Equivalence of the parallel row-normalization algorithm with
     GFW (`maxCutBM_alg3_iff_gfw` and `maxCutBM_row_norm_step_isMaxOn`), semialgebraic KL global
     convergence and rate trichotomy (`maxCutBM_gfw_global_convergence_and_rate`), and strict
     first-order stationarity (`\eqref{eq:max_cut_bm_stationary}`,
     `maxCutBM_isStrictlyStationaryOn_of_rows_ne_zero`).

## Main declarations

- `Papers.arxiv_2505_00221.spcaObj`,
  `Papers.arxiv_2505_00221.spcaShiftedObj`,
  `Papers.arxiv_2505_00221.spcaFeasible`,
  `Papers.arxiv_2505_00221.spcaL1Feasible`,
  `Papers.arxiv_2505_00221.spca_shifted_isMaxOn_iff`,
  `Papers.arxiv_2505_00221.gpower_shifted_gfw_step_iff`,
  `Papers.arxiv_2505_00221.spca_gfw_global_convergence_and_rate`,
  `Papers.arxiv_2505_00221.spca_l1_gfw_global_convergence_and_rate`.
- `Papers.arxiv_2505_00221.maxCutBMObj`,
  `Papers.arxiv_2505_00221.maxCutBMShiftedObj`,
  `Papers.arxiv_2505_00221.obliqueManifold`,
  `Papers.arxiv_2505_00221.maxCutBM_shifted_isMaxOn_iff`,
  `Papers.arxiv_2505_00221.maxCutBM_alg3_iff_gfw`,
  `Papers.arxiv_2505_00221.maxCutBM_row_norm_step_isMaxOn`,
  `Papers.arxiv_2505_00221.maxCutBM_gfw_global_convergence_and_rate`,
  `Papers.arxiv_2505_00221.maxCutBM_isStrictlyStationaryOn_of_rows_ne_zero`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.00221`, Sections 4.2–4.3):
- `\eqref{eq:sparse_pca}`, `\eqref{eq:gpower_algorithm}`, `\eqref{eq:sparse_pca_strongly_convex}`:
  Section `SparsePCA`.
- `\eqref{eq:max_cut_bm}`, `\eqref{eq:max_cut_bm_shifted}`,
  `\eqref{eq:max_cut_bm_stationary}`: Section `MaxCutBM`.

## Formalization Notes

- Section 4.3, Equation `(33)` (`\label{eq:max_cut_bm_stationary}`, `main.tex:818-827`): using the
  shorthand $A$ for the shifted matrix $A + \sigma I_n$, the paper writes
  $\langle A B^*, B - B^* \rangle < 0$ for all $B \in \mathcal{X} \setminus \{B^*\}$ at a
  limit point $B^*$ of Algorithm 3. For the unshifted matrix $A$, strict stationarity of the
  shifted model gives $\langle (A + \sigma I_n) B^*, B - B^* \rangle < 0$ (assuming
  $((A + \sigma I_n) B^*)_i \neq 0$ for every row $i$), which rearranges to
  $\langle A B^*, B - B^* \rangle < \frac{\sigma}{2}\sum_{i=1}^n \|b_i - b^*_i\|_2^2$.
  `maxCutBM_isStrictlyStationaryOn_of_rows_ne_zero` proves the sharp shifted statement, and
  `maxCutBM_unshifted_strict_stationarity_counterexample` constructs a concrete $2 \times 2$
  instance where $\langle A B^*, B - B^* \rangle > 0$. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Topology MvPolynomial VariationalAnalysis
open scoped InnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2505_00221

/-! ### Shared Euclidean, Bilinear, and Semialgebraic KL Helpers -/

section Helpers

private noncomputable def coordCLM₂ {ι : Type*} [Fintype ι] (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    (EuclideanSpace.equiv ι ℝ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
private lemma coordCLM₂_apply {ι : Type*} [Fintype ι] (i : ι) (x : EuclideanSpace ℝ ι) :
    coordCLM₂ i x = x i := rfl

private lemma hasFDerivAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (u : ι → E → ℝ) (u' : ι → E →L[ℝ] ℝ) (x : E)
    (h : ∀ i ∈ s, HasFDerivAt (u i) (u' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, u i y) (∑ i ∈ s, u' i) x := by
  convert HasFDerivAt.sum h using 1
  ext y
  simp

private lemma continuous_finset_sum_local₂ {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasGradientAt_of_sum_coord₂ {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} {g : ι → ℝ}
    (hf : HasFDerivAt f (∑ i : ι, g i • coordCLM₂ i) x) :
    HasGradientAt f (WithLp.toLp 2 g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf using 1
  ext v
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma abs_coord_le_norm₂ {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma strongConvexOn_of_bilinear_diff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {B : E → E → ℝ} {m : ℝ}
    (hB_bilin : ∀ a b : ℝ, ∀ x y : E,
      B (a • x + b • y) (a • x + b • y) =
        a ^ 2 * B x x + a * b * (B x y + B y x) + b ^ 2 * B y y)
    (hB_diff : ∀ x y : E, B (x - y) (x - y) = B x x - (B x y + B y x) + B y y)
    (hB_nonneg : ∀ z : E, 0 ≤ B z z)
    (hf_eq : ∀ x : E, f x - m / 2 * ‖x‖ ^ 2 = B x x) :
    StrongConvexOn univ m f := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, hf_eq]
  have h1 : a * B x x + b * B y y - B (a • x + b • y) (a • x + b • y) =
      a * b * B (x - y) (x - y) := by
    rw [hB_bilin, hB_diff]
    have ha1 : a - a ^ 2 = a * b := by
      calc a - a ^ 2 = a * (1 - (a + b)) + a * b := by ring
        _ = a * b := by rw [hab]; ring
    have hb1 : b - b ^ 2 = a * b := by
      calc b - b ^ 2 = b * (1 - (a + b)) + a * b := by ring
        _ = a * b := by rw [hab]; ring
    calc a * B x x + b * B y y -
          (a ^ 2 * B x x + a * b * (B x y + B y x) + b ^ 2 * B y y)
        = (a - a ^ 2) * B x x - a * b * (B x y + B y x) + (b - b ^ 2) * B y y := by ring
      _ = a * b * B x x - a * b * (B x y + B y x) + a * b * B y y := by rw [ha1, hb1]
      _ = a * b * (B x x - (B x y + B y x) + B y y) := by ring
  have hnn : 0 ≤ a * b * B (x - y) (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (hB_nonneg (x - y))
  linarith

/-- Entrywise $\ell_1$ norm `∑_{i, j} |A_{i j}|` of a real matrix `A`, bounding its spectral
radius and operator norm in Sections 4.2–4.3. -/
noncomputable def matrixAbsSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |A i j|

private lemma matrixAbsSum_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixAbsSum A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_quadForm_le_matrixAbsSum {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    |dotProduct v (A.mulVec v)| ≤ matrixAbsSum A * ‖v‖ ^ 2 := by
  have hsum : dotProduct v (A.mulVec v) =
      ∑ i : Fin n, ∑ j : Fin n, A i j * (v i * v j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  calc |∑ i : Fin n, ∑ j : Fin n, A i j * (v i * v j)|
      ≤ ∑ i : Fin n, |∑ j : Fin n, A i j * (v i * v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j * (v i * v j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| * ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (abs_coord_le_norm₂ v i) (abs_coord_le_norm₂ v j)
            (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = matrixAbsSum A * ‖v‖ ^ 2 := by
        simp [matrixAbsSum, Finset.sum_mul]

private lemma norm_toLp_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (A.mulVec v)‖ ≤ matrixAbsSum A * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (matrixAbsSum_nonneg A) (norm_nonneg _)),
    mul_pow, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : Fin n, ‖A.mulVec v i‖ ^ 2 ≤ (∑ j : Fin n, |A i j|) ^ 2 * ‖v‖ ^ 2 := by
    intro i
    rw [Real.norm_eq_abs, sq_abs]
    have h1 : |A.mulVec v i| ≤ (∑ j : Fin n, |A i j|) * ‖v‖ := by
      calc |∑ j : Fin n, A i j * v j|
          ≤ ∑ j : Fin n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, |A i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_coord_le_norm₂ v j) (abs_nonneg _)
        _ = (∑ j : Fin n, |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    calc (A.mulVec v i) ^ 2 = |A.mulVec v i| ^ 2 := (sq_abs _).symm
      _ ≤ ((∑ j : Fin n, |A i j|) * ‖v‖) ^ 2 :=
          (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h1
      _ = (∑ j : Fin n, |A i j|) ^ 2 * ‖v‖ ^ 2 := by ring
  calc ∑ i : Fin n, ‖A.mulVec v i‖ ^ 2
      ≤ ∑ i : Fin n, (∑ j : Fin n, |A i j|) ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : Fin n, (∑ j : Fin n, |A i j|) ^ 2) * ‖v‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ (matrixAbsSum A) ^ 2 * ‖v‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma semialgebraic_kl_of_poly_and_set {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin d → ℝ) ≃L[ℝ] E) {S : Set E} {f : E → ℝ}
    {S_coord : Set (Fin d → ℝ)} (hS_sa : TauCeti.IsSemialgebraic S_coord)
    (hS_eq : S = e '' S_coord) (P : MvPolynomial (Fin d) ℝ)
    (hf_eq : ∀ u : Fin d → ℝ, -f (e u) = MvPolynomial.eval u P) :
    let F : E → EReal := fun y ↦ charIndicator S y + (-f y : EReal)
    IsSubdiffKLFun F ∧
      ∀ xBar : E, ∃ U ∈ 𝓝 xBar, ∃ η c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
        SatisfiesSubdiffKLOn F U (F xBar).toReal η (TauCeti.lojasiewiczProfile c θ) := by
  intro F
  let φ_coord : (Fin d → ℝ) → EReal :=
    fun u ↦ charIndicator S_coord u + (MvPolynomial.eval u P : EReal)
  have hφ_sa : IsSemialgebraicEReal φ_coord :=
    isSemialgebraicEReal_add (isSemialgebraicEReal_charIndicator hS_sa)
      (isSemialgebraicEReal_mvPolynomial P)
  have hFe_eq : F ∘ e = φ_coord := by
    ext u
    simp only [Function.comp_apply, F, φ_coord]
    by_cases hu : u ∈ S_coord
    · have heu : e u ∈ S := hS_eq ▸ mem_image_of_mem e hu
      rw [charIndicator_of_mem heu, charIndicator_of_mem hu, zero_add, zero_add,
        ← EReal.coe_neg, hf_eq]
    · have heu : e u ∉ S := fun h ↦ hu (by
        rcases hS_eq ▸ h with ⟨v, hv, hev⟩
        exact e.injective hev ▸ hv)
      rw [charIndicator_of_notMem heu, charIndicator_of_notMem hu, ← EReal.coe_neg,
        EReal.top_add_coe, EReal.top_add_coe]
  rw [← hFe_eq] at hφ_sa
  exact ⟨isSubdiffKLFun_of_isSemialgebraicEReal_comp e hφ_sa, fun xBar ↦ by
    obtain ⟨U', hU', η, c, θ, hc, hθ, hdes, hkl⟩ :=
      exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal hφ_sa (e.symm xBar)
    let C : ℝ := ‖(e : (Fin d → ℝ) →L[ℝ] E)‖ + 1
    have hC : 0 < C := by positivity
    refine ⟨e.symm ⁻¹' U', e.symm.continuous.continuousAt.preimage_mem_nhds hU', η, C * c, θ,
      mul_pos hC hc, hθ,
      TauCeti.isDesingularizingOn_lojasiewiczProfile hdes.eta_pos (mul_pos hC hc) hθ,
      fun y hy hybot hytop hyval ξ hξ ↦ ?_⟩
    have hlim : ξ.comp (e : (Fin d → ℝ) →L[ℝ] E) ∈ limitingSubdiff (F ∘ e) (e.symm y) :=
      (mem_limitingSubdiff_comp_continuousLinearEquiv e).2 (by simpa using hξ)
    have hx₀' : (F (e (e.symm xBar))).toReal = (F xBar).toReal := by simp
    have hbase := hkl (e.symm y) hy (by simpa using hybot) (by simpa using hytop)
      (by simpa [Function.comp_apply, hx₀'] using hyval) (ξ.comp (e : (Fin d → ℝ) →L[ℝ] E)) hlim
    have hnorm : ‖ξ.comp (e : (Fin d → ℝ) →L[ℝ] E)‖ ≤ C * ‖ξ‖ := by
      calc ‖ξ.comp (e : (Fin d → ℝ) →L[ℝ] E)‖
          ≤ ‖ξ‖ * ‖(e : (Fin d → ℝ) →L[ℝ] E)‖ := ξ.opNorm_comp_le (e : (Fin d → ℝ) →L[ℝ] E)
        _ = ‖(e : (Fin d → ℝ) →L[ℝ] E)‖ * ‖ξ‖ := mul_comm _ _
        _ ≤ C * ‖ξ‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
    have ht_pos : 0 < (F y).toReal - (F xBar).toReal := sub_pos.2 hyval.1
    dsimp only [Function.comp_apply] at hbase
    rw [hx₀', ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.deriv_lojasiewiczProfile hθ.2 ht_pos] at hbase
    rw [TauCeti.deriv_lojasiewiczProfile hθ.2 ht_pos]
    calc (1 : ℝ) ≤ c * ((F y).toReal - (F xBar).toReal) ^ (-θ) *
            ‖ξ.comp (e : (Fin d → ℝ) →L[ℝ] E)‖ := hbase
      _ ≤ c * ((F y).toReal - (F xBar).toReal) ^ (-θ) * (C * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left hnorm (mul_pos hc (Real.rpow_pos_of_pos ht_pos (-θ))).le
      _ = C * c * ((F y).toReal - (F xBar).toReal) ^ (-θ) * ‖ξ‖ := by ring⟩

end Helpers

/-! ### Section 4.2: Sparse PCA Lower Bound Approach -/

section SparsePCA

/-- Quadratic Sparse PCA objective (`\eqref{eq:sparse_pca}`): `g(x) = xᵀ A x`. -/
def spcaObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct x (A.mulVec x)

/-- Diagonally shifted Sparse PCA objective (`\eqref{eq:sparse_pca_strongly_convex}`):
`g_σ(x) = xᵀ (A + σ I_n) x`. -/
def spcaShiftedObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  spcaObj (A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) x

/-- Feasible set for $\ell_0$-constrained Sparse PCA (`\eqref{eq:sparse_pca}`):
`{x ∈ ℝⁿ | ‖x‖₂ = 1 ∧ ‖x‖₀ ≤ k}`. -/
noncomputable def spcaFeasible (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ l0Norm x ≤ k}

/-- Feasible set for $\ell_1$-relaxed Sparse PCA (Section 4.2):
`{x ∈ ℝⁿ | ‖x‖₂ = 1 ∧ ‖x‖₁ ≤ s}`. -/
def spcaL1Feasible (n : ℕ) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ ∑ i : Fin n, |x i| ≤ s}

lemma spcaShiftedObj_eq_add_norm_sq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spcaShiftedObj A σ x = spcaObj A x + σ * ‖x‖ ^ 2 := by
  simp only [spcaShiftedObj, spcaObj, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, dotProduct, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Equivalence of `\eqref{eq:sparse_pca}` and `\eqref{eq:sparse_pca_strongly_convex}`**: on any
subset `S` of the unit sphere `{x | ‖x‖ = 1}`, a feasible point `x ∈ S` maximizes `spcaObj A` if
and only if it maximizes `spcaShiftedObj A σ`. -/
theorem spca_shifted_isMaxOn_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : ∀ x ∈ S, ‖x‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    IsMaxOn (spcaObj A) S x ↔ IsMaxOn (spcaShiftedObj A σ) S x := by
  constructor
  · intro hmax y hy
    have h1 := hmax hy
    dsimp only [IsMaxOn, IsMaxFilter, eventually_principal, mem_ofPred_eq] at h1 ⊢
    rw [spcaShiftedObj_eq_add_norm_sq, spcaShiftedObj_eq_add_norm_sq, hS y hy, hS x hx]
    linarith
  · intro hmax y hy
    have h1 := hmax hy
    dsimp only [IsMaxOn, IsMaxFilter, eventually_principal, mem_ofPred_eq] at h1 ⊢
    rw [spcaShiftedObj_eq_add_norm_sq, spcaShiftedObj_eq_add_norm_sq, hS y hy, hS x hx] at h1
    linarith

lemma hasGradientAt_spcaObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (spcaObj A) (WithLp.toLp 2 ((2 : ℝ) • A.mulVec x)) x := by
  refine hasGradientAt_of_sum_coord₂ ?_
  have heq : spcaObj A = fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, ∑ j : Fin n, A i j * (y i * y j) := by
    ext y
    simp only [spcaObj, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  have hd_term : ∀ (i j : Fin n), HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ A i j * (y i * y j))
      ((A i j * x j) • coordCLM₂ i + (A i j * x i) • coordCLM₂ j) x := by
    intro i j
    have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i * y j)
        (x j • coordCLM₂ i + x i • coordCLM₂ j) x := by
      convert (coordCLM₂ i).hasFDerivAt.mul (coordCLM₂ j).hasFDerivAt using 1
      · ext v; rfl
      · ext v
        simp only [add_apply, smul_apply, coordCLM₂_apply, smul_eq_mul]
        ring
    convert hprod.const_mul (A i j) using 1
    ext v
    simp [smul_add, mul_assoc]
  have hd_i : ∀ i : Fin n, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, A i j * (y i * y j))
      (∑ j : Fin n, ((A i j * x j) • coordCLM₂ i + (A i j * x i) • coordCLM₂ j)) x :=
    fun i ↦ hasFDerivAt_finset_sum Finset.univ _ _ x fun j _ ↦ hd_term i j
  have hd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, ∑ j : Fin n, A i j * (y i * y j))
      (∑ i : Fin n, ∑ j : Fin n,
        ((A i j * x j) • coordCLM₂ i + (A i j * x i) • coordCLM₂ j)) x :=
    hasFDerivAt_finset_sum Finset.univ _ _ x fun i _ ↦ hd_i i
  convert hd using 1
  ext v
  simp only [sum_apply, add_apply, smul_apply, coordCLM₂_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, A i j * x i * v j) =
      ∑ i : Fin n, ∑ j : Fin n, A i j * x j * v i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : A j i = A i j := congrFun (congrFun hA i) j
    rw [hsymm]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, (A i j * x j * v i + A i j * x i * v j)) =
      (∑ i : Fin n, ∑ j : Fin n, A i j * x j * v i) +
      (∑ i : Fin n, ∑ j : Fin n, A i j * x i * v j) := by
    simp only [Finset.sum_add_distrib]
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma hasGradientAt_spcaShiftedObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (spcaShiftedObj A σ)
      (WithLp.toLp 2 ((2 : ℝ) • (A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x)) x :=
  hasGradientAt_spcaObj (hA.add (Matrix.isSymm_one.smul σ)) x

/-- **Equivalence of Shifted GPower (`\eqref{eq:gpower_algorithm}`) with GFW**: for symmetric `A`,
a sequence `x` in `S` obeys `x_{k+1} ∈ argmax_{y ∈ S} x_kᵀ (A + σ I_n) y` if and only if
`IsGFWSequence (spcaShiftedObj A σ) S x`. -/
theorem gpower_shifted_gfw_step_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (σ : ℝ) {S : Set (EuclideanSpace ℝ (Fin n))} {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    ((∀ k : ℕ, x k ∈ S) ∧
      ∀ k : ℕ, IsMaxOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        dotProduct (x k) ((A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec y))
        S (x (k + 1))) ↔
      IsGFWSequence (spcaShiftedObj A σ) S x := by
  have hinner : ∀ (u y : EuclideanSpace ℝ (Fin n)),
      ⟪gradient (spcaShiftedObj A σ) u, y⟫_ℝ =
        2 * dotProduct u ((A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec y) := by
    intro u y
    rw [(hasGradientAt_spcaShiftedObj hA σ u).gradient]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : A j i = A i j := congrFun (congrFun hA i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hsymm, eq_comm]
    ring
  constructor
  · rintro ⟨hx_mem, hx_max⟩
    refine ⟨hx_mem 0, fun k ↦ ⟨fun y hy ↦ ?_, hx_mem (k + 1)⟩⟩
    have hmax := hx_max k hy
    dsimp only [IsMaxOn, IsMaxFilter, eventually_principal, mem_ofPred_eq] at hmax ⊢
    rw [hinner (x k) y, hinner (x k) (x (k + 1))]
    linarith
  · intro hgfw
    refine ⟨hgfw.mem, fun k y hy ↦ ?_⟩
    have h1 := hgfw.inner_grad_le k hy
    dsimp only [IsMaxOn, IsMaxFilter, eventually_principal, mem_ofPred_eq] at h1 ⊢
    rw [hinner (x k) y, hinner (x k) (x (k + 1))] at h1
    linarith

lemma strongConvexOn_spcaShiftedObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    StrongConvexOn univ (2 * (σ - matrixAbsSum A)) (spcaShiftedObj A σ) := by
  let B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u v ↦ dotProduct u (A.mulVec v) + matrixAbsSum A * ⟪u, v⟫_ℝ
  refine strongConvexOn_of_bilinear_diff (B := B) ?_ ?_ ?_ ?_
  · intro a b x y
    dsimp only [B]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
      PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [add_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    ring_nf
  · intro x y
    dsimp only [B]
    simp only [PiLp.sub_apply, dotProduct, Matrix.mulVec, PiLp.inner_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring_nf
  · intro z
    dsimp only [B]
    rw [real_inner_self_eq_norm_sq]
    have h1 := (abs_le.1 (abs_quadForm_le_matrixAbsSum A z)).1
    linarith
  · intro x
    rw [spcaShiftedObj_eq_add_norm_sq]
    dsimp only [B, spcaObj]
    rw [real_inner_self_eq_norm_sq]
    ring

lemma lipschitzWith_gradient_spcaShiftedObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (σ : ℝ) :
    LipschitzWith (⟨2 * (matrixAbsSum A + |σ|), by
      have := matrixAbsSum_nonneg A; positivity⟩ : ℝ≥0) (gradient (spcaShiftedObj A σ)) := by
  let K : ℝ≥0 := ⟨2 * (matrixAbsSum A + |σ|), by have := matrixAbsSum_nonneg A; positivity⟩
  change LipschitzWith K (gradient (spcaShiftedObj A σ))
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [(hasGradientAt_spcaShiftedObj hA σ x).gradient,
    (hasGradientAt_spcaShiftedObj hA σ y).gradient]
  have hvec : (WithLp.toLp 2 ((2 : ℝ) • (A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x)) -
      (WithLp.toLp 2 ((2 : ℝ) • (A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec y)) =
      (2 : ℝ) • (WithLp.toLp 2 (A.mulVec (x - y)) + σ • (x - y)) := by
    ext i
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
    ring
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
  have htri : ‖WithLp.toLp 2 (A.mulVec (x - y)) + σ • (x - y)‖ ≤
      ‖WithLp.toLp 2 (A.mulVec (x - y))‖ + |σ| * ‖x - y‖ := by
    calc ‖WithLp.toLp 2 (A.mulVec (x - y)) + σ • (x - y)‖
        ≤ ‖WithLp.toLp 2 (A.mulVec (x - y))‖ + ‖σ • (x - y)‖ := norm_add_le _ _
      _ = ‖WithLp.toLp 2 (A.mulVec (x - y))‖ + |σ| * ‖x - y‖ := by
          rw [norm_smul, Real.norm_eq_abs]
  have hmul : ‖WithLp.toLp 2 (A.mulVec (x.ofLp - y.ofLp))‖ ≤ matrixAbsSum A * ‖x - y‖ :=
    norm_toLp_mulVec_le A (x - y)
  change 2 * ‖WithLp.toLp 2 (A.mulVec (x.ofLp - y.ofLp)) + σ • (x - y)‖ ≤
    2 * (matrixAbsSum A + |σ|) * ‖x - y‖
  nlinarith

private lemma l0Norm_le_iff_forall_subset {n k : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l0Norm x ≤ k ↔ ∀ I : Finset (Fin n), I.card = k + 1 → ∃ i ∈ I, x i = 0 := by
  classical
  let supp : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
  change supp.card ≤ k ↔ ∀ I : Finset (Fin n), I.card = k + 1 → ∃ i ∈ I, x i = 0
  constructor
  · intro hcard I hI
    by_contra! hne
    have hsub : I ⊆ supp := fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, hne i hi⟩
    have hle := Finset.card_le_card hsub
    omega
  · intro hall
    by_contra! hgt
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    obtain ⟨i, hiI, hxi0⟩ := hall I hIcard
    exact (Finset.mem_filter.1 (hIsub hiI)).2 hxi0

lemma isCompact_spcaFeasible (n k : ℕ) : IsCompact (spcaFeasible n k) := by
  have heq : spcaFeasible n k = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
      ⋂ (I : Finset (Fin n)) (_ : I.card = k + 1), ⋃ i ∈ I, {x | x i = 0} := by
    ext x
    simp [spcaFeasible, l0Norm_le_iff_forall_subset]
  rw [heq]
  refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_right ?_
  refine isClosed_iInter fun I ↦ isClosed_iInter fun _ ↦ ?_
  exact I.finite_toSet.isClosed_biUnion fun i _ ↦
    isClosed_eq (coordCLM₂ i).continuous continuous_const

lemma isCompact_spcaL1Feasible (n : ℕ) (s : ℝ) : IsCompact (spcaL1Feasible n s) := by
  have heq : spcaL1Feasible n s = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
      {x | ∑ i : Fin n, |x i| ≤ s} := by
    ext x; simp [spcaL1Feasible]
  rw [heq]
  refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_right ?_
  refine isClosed_le ?_ continuous_const
  exact continuous_finset_sum_local₂ Finset.univ fun i _ ↦
    continuous_abs.comp (coordCLM₂ i).continuous

private lemma isSemialgebraic_spcaFeasible (n k : ℕ) :
    TauCeti.IsSemialgebraic ((EuclideanSpace.equiv (Fin n) ℝ) '' spcaFeasible n k) := by
  let S_sph : Set (Fin n → ℝ) :=
    {u | MvPolynomial.eval u ((∑ i : Fin n, X i ^ 2) - C 1) = 0}
  let S_l0 : Set (Fin n → ℝ) :=
    ⋂ I ∈ (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = k + 1),
      ⋃ i ∈ I, {u : Fin n → ℝ | MvPolynomial.eval u (X i) = 0}
  have h1 : TauCeti.IsSemialgebraic S_sph := TauCeti.isSemialgebraic_eval_eq_zero _
  have h2 : TauCeti.IsSemialgebraic S_l0 :=
    TauCeti.isSetAlgebra_setOf_isSemialgebraic.biInter_mem _ fun I _ ↦
      TauCeti.isSetAlgebra_setOf_isSemialgebraic.biUnion_mem I fun i _ ↦
        TauCeti.isSemialgebraic_eval_eq_zero (X i)
  convert h1.inter h2 using 1
  ext u
  simp only [S_sph, S_l0, mem_image, mem_inter_iff, mem_ofPred_eq, map_sub, map_sum, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero, mem_iInter, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_iUnion, exists_prop, spcaFeasible, l0Norm_le_iff_forall_subset]
  constructor
  · rintro ⟨x, ⟨hx1, hxk⟩, rfl⟩
    refine ⟨?_, hxk⟩
    have hsq : ‖x‖ ^ 2 = 1 := by rw [hx1, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  · rintro ⟨hu1, huk⟩
    refine ⟨WithLp.toLp 2 u, ⟨?_, huk⟩, rfl⟩
    have hsq : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using hu1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

private lemma isSemialgebraic_spcaL1Feasible (n : ℕ) (s : ℝ) :
    TauCeti.IsSemialgebraic ((EuclideanSpace.equiv (Fin n) ℝ) '' spcaL1Feasible n s) := by
  let S_sph : Set (Fin n → ℝ) :=
    {u | MvPolynomial.eval u ((∑ i : Fin n, X i ^ 2) - C 1) = 0}
  let S_l1 : Set (Fin n → ℝ) :=
    ⋂ ε ∈ (Finset.univ : Finset (Fin n → Bool)),
      {u : Fin n → ℝ | MvPolynomial.eval u
        ((∑ i : Fin n, if ε i then X i else -X i) - C s) ≤ 0}
  have h1 : TauCeti.IsSemialgebraic S_sph := TauCeti.isSemialgebraic_eval_eq_zero _
  have h2 : TauCeti.IsSemialgebraic S_l1 :=
    TauCeti.isSetAlgebra_setOf_isSemialgebraic.biInter_mem Finset.univ fun ε _ ↦
      TauCeti.isSemialgebraic_eval_nonpos _
  convert h1.inter h2 using 1
  ext u
  have hl1_iff : ∑ i : Fin n, |u i| ≤ s ↔
      ∀ ε : Fin n → Bool, ∑ i : Fin n, (if ε i then u i else -u i) ≤ s := by
    constructor
    · intro hle ε
      calc ∑ i : Fin n, (if ε i then u i else -u i)
          ≤ ∑ i : Fin n, |u i| := Finset.sum_le_sum fun i _ ↦ by
            split_ifs
            · exact le_abs_self _
            · exact neg_le_abs _
        _ ≤ s := hle
    · intro hall
      have hspec := hall fun i ↦ decide (0 ≤ u i)
      convert hspec using 2 with i
      by_cases hi : 0 ≤ u i
      · simp [hi, abs_of_nonneg hi]
      · push Not at hi
        simp [not_le.2 hi, abs_of_neg hi]
  simp only [S_sph, S_l1, mem_image, mem_inter_iff, mem_ofPred_eq, map_sub, map_sum, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero, sub_nonpos, mem_iInter,
    Finset.mem_univ, forall_true_left, spcaL1Feasible]
  constructor
  · rintro ⟨x, ⟨hx1, hxs⟩, rfl⟩
    refine ⟨?_, fun ε ↦ ?_⟩
    · have hsq : ‖x‖ ^ 2 = 1 := by rw [hx1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    · have h := (hl1_iff.1 hxs) ε
      convert h using 1
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  · rintro ⟨hu1, hus⟩
    refine ⟨WithLp.toLp 2 u, ⟨?_, hl1_iff.2 fun ε ↦ ?_⟩, rfl⟩
    · have hsq : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs, sq_abs] using hu1
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
    · convert hus ε using 1
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private noncomputable def spcaPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    MvPolynomial (Fin n) ℝ :=
  -(∑ i : Fin n, ∑ j : Fin n, C ((A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) * (X i * X j))

private lemma spcaPoly_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (u : Fin n → ℝ) :
    -spcaShiftedObj A σ (WithLp.toLp 2 u) = MvPolynomial.eval u (spcaPoly A σ) := by
  simp only [spcaShiftedObj, spcaObj, spcaPoly, dotProduct, Matrix.mulVec, map_neg,
    map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Sparse PCA (`\eqref{eq:sparse_pca}`, Section 4.2) Global Convergence & Rate**: for symmetric
`A`, `σ > ∑ i, ∑ j, |A i j|`, and any GFW sequence `x` for `spcaShiftedObj A σ` on
`spcaFeasible n k`, `{x k}` has finite length, converges to a critical point `xStar` in
`spcaFeasible n k`, and obeys the power-KL convergence rate trichotomy. -/
theorem spca_gfw_global_convergence_and_rate {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {σ : ℝ} (hσ : matrixAbsSum A < σ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : IsGFWSequence (spcaShiftedObj A σ) (spcaFeasible n k) x) :
    Summable (fun t : ℕ ↦ ‖x (t + 1) - x t‖) ∧
      ∃ xStar ∈ spcaFeasible n k, Tendsto x atTop (𝓝 xStar) ∧
        xStar ∈ critSet
          (fun y ↦ charIndicator (spcaFeasible n k) y + (-spcaShiftedObj A σ y : EReal)) ∧
        ∃ c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
          (θ = 0 → ∃ k₀ : ℕ, ∀ t ≥ k₀, x t = xStar) ∧
          (θ ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo x xStar) ∧
          (θ ∈ Set.Ioo (1 / 2) 1 →
            ∃ ω > (0 : ℝ), ∃ k₀ : ℕ, ∀ t ≥ k₀,
              ‖x t - xStar‖ ≤ ω * (t : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv.symm
  have hS_eq : spcaFeasible n k = e '' ((EuclideanSpace.equiv (Fin n) ℝ) '' spcaFeasible n k) := by
    ext y; simp [e]
  obtain ⟨hkl_fun, hkl_prof⟩ := semialgebraic_kl_of_poly_and_set e
    (isSemialgebraic_spcaFeasible n k) hS_eq (spcaPoly A σ) (spcaPoly_eval A σ)
  have hm : 0 < 2 * (σ - matrixAbsSum A) := by linarith
  have hsc := strongConvexOn_spcaShiftedObj A σ
  have hdiff : ∀ y, DifferentiableAt ℝ (spcaShiftedObj A σ) y :=
    fun y ↦ (hasGradientAt_spcaShiftedObj hA σ y).differentiableAt
  have hlip := lipschitzWith_gradient_spcaShiftedObj hA σ
  obtain ⟨hsumm, xStar, hxStar, hx_lim, hcrit, _⟩ :=
    gfw_global_convergence (isCompact_spcaFeasible n k) hm hsc hdiff hlip hkl_fun hx
  obtain ⟨U, hU, η, c, θ, hc, hθ, hkl_x⟩ := hkl_prof xStar
  have hc' : 0 < c / (1 - θ) := div_pos hc (sub_pos.2 hθ.2)
  have hkl_x' := satisfiesSubdiffKLOn_pow_of_lojasiewiczProfile hc hθ hkl_x
  have hrate := gfw_convergence_rate (isCompact_spcaFeasible n k) hm hsc hdiff hlip hx
    hc' hθ hx_lim ⟨U, hU, η, hkl_x.1.eta_pos, hkl_x'⟩
  exact ⟨hsumm, xStar, hxStar, hx_lim, hcrit, c / (1 - θ), θ, hc', hθ, hrate⟩

/-- **`ℓ₁`-Relaxed Sparse PCA (Section 4.2) Global Convergence & Rate**: for symmetric `A`,
`σ > ∑ i, ∑ j, |A i j|`, and any GFW sequence `x` for `spcaShiftedObj A σ` on
`spcaL1Feasible n s`, `{x k}` has finite length, converges to a critical point `xStar` in
`spcaL1Feasible n s`, and obeys the power-KL convergence rate trichotomy. -/
theorem spca_l1_gfw_global_convergence_and_rate {n : ℕ} {s : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {σ : ℝ} (hσ : matrixAbsSum A < σ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : IsGFWSequence (spcaShiftedObj A σ) (spcaL1Feasible n s) x) :
    Summable (fun t : ℕ ↦ ‖x (t + 1) - x t‖) ∧
      ∃ xStar ∈ spcaL1Feasible n s, Tendsto x atTop (𝓝 xStar) ∧
        xStar ∈ critSet
          (fun y ↦ charIndicator (spcaL1Feasible n s) y + (-spcaShiftedObj A σ y : EReal)) ∧
        ∃ c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
          (θ = 0 → ∃ k₀ : ℕ, ∀ t ≥ k₀, x t = xStar) ∧
          (θ ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo x xStar) ∧
          (θ ∈ Set.Ioo (1 / 2) 1 →
            ∃ ω > (0 : ℝ), ∃ k₀ : ℕ, ∀ t ≥ k₀,
              ‖x t - xStar‖ ≤ ω * (t : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv.symm
  have hS_eq : spcaL1Feasible n s =
      e '' ((EuclideanSpace.equiv (Fin n) ℝ) '' spcaL1Feasible n s) := by
    ext y; simp [e]
  obtain ⟨hkl_fun, hkl_prof⟩ := semialgebraic_kl_of_poly_and_set e
    (isSemialgebraic_spcaL1Feasible n s) hS_eq (spcaPoly A σ) (spcaPoly_eval A σ)
  have hm : 0 < 2 * (σ - matrixAbsSum A) := by linarith
  have hsc := strongConvexOn_spcaShiftedObj A σ
  have hdiff : ∀ y, DifferentiableAt ℝ (spcaShiftedObj A σ) y :=
    fun y ↦ (hasGradientAt_spcaShiftedObj hA σ y).differentiableAt
  have hlip := lipschitzWith_gradient_spcaShiftedObj hA σ
  obtain ⟨hsumm, xStar, hxStar, hx_lim, hcrit, _⟩ :=
    gfw_global_convergence (isCompact_spcaL1Feasible n s) hm hsc hdiff hlip hkl_fun hx
  obtain ⟨U, hU, η, c, θ, hc, hθ, hkl_x⟩ := hkl_prof xStar
  have hc' : 0 < c / (1 - θ) := div_pos hc (sub_pos.2 hθ.2)
  have hkl_x' := satisfiesSubdiffKLOn_pow_of_lojasiewiczProfile hc hθ hkl_x
  have hrate := gfw_convergence_rate (isCompact_spcaL1Feasible n s) hm hsc hdiff hlip hx
    hc' hθ hx_lim ⟨U, hU, η, hkl_x.1.eta_pos, hkl_x'⟩
  exact ⟨hsumm, xStar, hxStar, hx_lim, hcrit, c / (1 - θ), θ, hc', hθ, hrate⟩

end SparsePCA

/-! ### Section 4.3: Parallel Algorithm for the Max-Cut Burer–Monteiro SDP -/

section MaxCutBM

/-- Extract the `i`-th row `b_i ∈ ℝ^r` of `B ∈ ℝ^{n × r}` (`EuclideanSpace ℝ (Fin n × Fin r)`). -/
def bmRow {n r : ℕ} (B : EuclideanSpace ℝ (Fin n × Fin r)) (i : Fin n) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun l : Fin r ↦ B (i, l)

/-- Max-Cut Burer–Monteiro objective (`\eqref{eq:max_cut_bm}`):
`⟨A, B Bᵀ⟩ = ∑_{i, j} A_{ij} ⟨b_i, b_j⟩`. -/
def maxCutBMObj {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin n × Fin r)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * ∑ l : Fin r, B (i, l) * B (j, l)

/-- Diagonally shifted Max-Cut Burer–Monteiro objective (`\eqref{eq:max_cut_bm_shifted}`):
`⟨A + σ I_n, B Bᵀ⟩`. -/
def maxCutBMShiftedObj {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (B : EuclideanSpace ℝ (Fin n × Fin r)) : ℝ :=
  maxCutBMObj (A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) B

/-- Oblique manifold (`\eqref{eq:max_cut_bm}`): Cartesian product of `n` unit spheres in `ℝ^r`,
`{B ∈ ℝ^{n × r} | ∀ i, ‖b_i‖₂ = 1}`. -/
def obliqueManifold (n r : ℕ) : Set (EuclideanSpace ℝ (Fin n × Fin r)) :=
  {B | ∀ i : Fin n, ‖bmRow B i‖ = 1}

lemma maxCutBMShiftedObj_eq_add_row_norms {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (B : EuclideanSpace ℝ (Fin n × Fin r)) :
    maxCutBMShiftedObj A σ B = maxCutBMObj A B + σ * ∑ i : Fin n, ‖bmRow B i‖ ^ 2 := by
  simp only [maxCutBMShiftedObj, maxCutBMObj, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  have hsum_ite : ∀ (i : Fin n) (f : Fin n → ℝ), (∑ j : Fin n, if i = j then f j else 0) = f i :=
    fun i f ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp_rw [hsum_ite]
  simp only [bmRow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp only [sq, Finset.mul_sum]

/-- **Diagonal shift equivalence (`\eqref{eq:max_cut_bm}` ↔ `\eqref{eq:max_cut_bm_shifted}`)**:
on `obliqueManifold n r`, `maxCutBMObj A` and `maxCutBMShiftedObj A σ` share the exact same
global maximizers. -/
theorem maxCutBM_shifted_isMaxOn_iff {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    {B : EuclideanSpace ℝ (Fin n × Fin r)} (hB : B ∈ obliqueManifold n r) :
    IsMaxOn (maxCutBMObj A) (obliqueManifold n r) B ↔
      IsMaxOn (maxCutBMShiftedObj A σ) (obliqueManifold n r) B := by
  constructor
  · intro hmax Y hY
    have h1 := hmax hY
    dsimp only [IsMaxOn, IsMaxFilter, eventually_principal, mem_ofPred_eq] at h1 ⊢
    rw [maxCutBMShiftedObj_eq_add_row_norms, maxCutBMShiftedObj_eq_add_row_norms]
    have hsumY : ∑ i : Fin n, ‖bmRow Y i‖ ^ 2 = n := by simp [hY _]
    have hsumB : ∑ i : Fin n, ‖bmRow B i‖ ^ 2 = n := by simp [hB _]
    rw [hsumY, hsumB]
    linarith
  · intro hmax Y hY
    have h1 := hmax hY
    dsimp only [IsMaxOn, IsMaxFilter, eventually_principal, mem_ofPred_eq] at h1 ⊢
    rw [maxCutBMShiftedObj_eq_add_row_norms, maxCutBMShiftedObj_eq_add_row_norms] at h1
    have hsumY : ∑ i : Fin n, ‖bmRow Y i‖ ^ 2 = n := by simp [hY _]
    have hsumB : ∑ i : Fin n, ‖bmRow B i‖ ^ 2 = n := by simp [hB _]
    rw [hsumY, hsumB] at h1
    linarith

lemma hasGradientAt_maxCutBMObj {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (B : EuclideanSpace ℝ (Fin n × Fin r)) :
    HasGradientAt (maxCutBMObj A)
      (WithLp.toLp 2 fun p : Fin n × Fin r ↦ 2 * ∑ j : Fin n, A p.1 j * B (j, p.2)) B := by
  refine hasGradientAt_of_sum_coord₂ ?_
  have heq : maxCutBMObj A = fun Y : EuclideanSpace ℝ (Fin n × Fin r) ↦
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin r, A i j * (Y (i, l) * Y (j, l)) := by
    ext Y
    simp only [maxCutBMObj, Finset.mul_sum]
  rw [heq]
  have hd_term : ∀ (i j : Fin n) (l : Fin r), HasFDerivAt
      (fun Y : EuclideanSpace ℝ (Fin n × Fin r) ↦ A i j * (Y (i, l) * Y (j, l)))
      ((A i j * B (j, l)) • coordCLM₂ (i, l) + (A i j * B (i, l)) • coordCLM₂ (j, l)) B := by
    intro i j l
    have hprod : HasFDerivAt (fun Y : EuclideanSpace ℝ (Fin n × Fin r) ↦ Y (i, l) * Y (j, l))
        (B (j, l) • coordCLM₂ (i, l) + B (i, l) • coordCLM₂ (j, l)) B := by
      convert (coordCLM₂ (i, l)).hasFDerivAt.mul (coordCLM₂ (j, l)).hasFDerivAt using 1
      · ext V; rfl
      · ext V
        simp only [add_apply, smul_apply, coordCLM₂_apply, smul_eq_mul]
        ring
    convert hprod.const_mul (A i j) using 1
    ext V
    simp [smul_add, mul_assoc]
  have hd_ij : ∀ (i j : Fin n), HasFDerivAt
      (fun Y : EuclideanSpace ℝ (Fin n × Fin r) ↦ ∑ l : Fin r, A i j * (Y (i, l) * Y (j, l)))
      (∑ l : Fin r, ((A i j * B (j, l)) • coordCLM₂ (i, l) +
        (A i j * B (i, l)) • coordCLM₂ (j, l))) B :=
    fun i j ↦ hasFDerivAt_finset_sum Finset.univ _ _ B fun l _ ↦ hd_term i j l
  have hd_i : ∀ i : Fin n, HasFDerivAt
      (fun Y : EuclideanSpace ℝ (Fin n × Fin r) ↦
        ∑ j : Fin n, ∑ l : Fin r, A i j * (Y (i, l) * Y (j, l)))
      (∑ j : Fin n, ∑ l : Fin r,
        ((A i j * B (j, l)) • coordCLM₂ (i, l) + (A i j * B (i, l)) • coordCLM₂ (j, l))) B :=
    fun i ↦ hasFDerivAt_finset_sum Finset.univ _ _ B fun j _ ↦ hd_ij i j
  have hd : HasFDerivAt
      (fun Y : EuclideanSpace ℝ (Fin n × Fin r) ↦
        ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin r, A i j * (Y (i, l) * Y (j, l)))
      (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin r,
        ((A i j * B (j, l)) • coordCLM₂ (i, l) + (A i j * B (i, l)) • coordCLM₂ (j, l))) B :=
    hasFDerivAt_finset_sum Finset.univ _ _ B fun i _ ↦ hd_i i
  convert hd using 1
  ext V
  simp only [sum_apply, add_apply, smul_apply, coordCLM₂_apply, smul_eq_mul, Fintype.sum_prod_type]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin r, A i j * B (i, l) * V (j, l)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin r, A i j * B (j, l) * V (i, l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    have hsymm : A j i = A i j := congrFun (congrFun hA i) j
    rw [hsymm]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin r,
      (A i j * B (j, l) * V (i, l) + A i j * B (i, l) * V (j, l))) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin r, A i j * B (j, l) * V (i, l)) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin r, A i j * B (i, l) * V (j, l)) := by
    simp only [Finset.sum_add_distrib]
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma hasGradientAt_maxCutBMShiftedObj {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (σ : ℝ) (B : EuclideanSpace ℝ (Fin n × Fin r)) :
    HasGradientAt (maxCutBMShiftedObj A σ)
      (WithLp.toLp 2 fun p : Fin n × Fin r ↦
        2 * ∑ j : Fin n, (A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) p.1 j * B (j, p.2)) B :=
  hasGradientAt_maxCutBMObj (hA.add (Matrix.isSymm_one.smul σ)) B

/-- **Equivalence of Algorithm 3 with GFW**: for symmetric `A`, a
sequence `B` in `obliqueManifold n r` satisfies the parallel linear maximization step
`B_{k+1} ∈ argmax_{Y ∈ obliqueManifold n r} ⟨(A + σ I_n) B_k, Y⟩` if and only if
`IsGFWSequence (maxCutBMShiftedObj A σ) (obliqueManifold n r) B`. -/
theorem maxCutBM_alg3_iff_gfw {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (σ : ℝ) {B : ℕ → EuclideanSpace ℝ (Fin n × Fin r)} :
    ((∀ k : ℕ, B k ∈ obliqueManifold n r) ∧
      ∀ k : ℕ, IsMaxOn (fun Y : EuclideanSpace ℝ (Fin n × Fin r) ↦
        ∑ i : Fin n, ∑ l : Fin r,
          (∑ j : Fin n, (A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * B k (j, l)) * Y (i, l))
        (obliqueManifold n r) (B (k + 1))) ↔
      IsGFWSequence (maxCutBMShiftedObj A σ) (obliqueManifold n r) B := by
  have hinner : ∀ (U Y : EuclideanSpace ℝ (Fin n × Fin r)),
      ⟪gradient (maxCutBMShiftedObj A σ) U, Y⟫_ℝ =
        2 * ∑ i : Fin n, ∑ l : Fin r,
          (∑ j : Fin n, (A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * U (j, l)) * Y (i, l) := by
    intro U Y
    rw [(hasGradientAt_maxCutBMShiftedObj hA σ U).gradient]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  constructor
  · rintro ⟨hB_mem, hB_max⟩
    refine ⟨hB_mem 0, fun k ↦ ⟨fun Y hY ↦ ?_, hB_mem (k + 1)⟩⟩
    have hmax := hB_max k hY
    dsimp only [IsMaxOn, IsMaxFilter, eventually_principal, mem_ofPred_eq] at hmax ⊢
    rw [hinner (B k) Y, hinner (B k) (B (k + 1))]
    linarith
  · intro hgfw
    refine ⟨hgfw.mem, fun k Y hY ↦ ?_⟩
    have h1 := hgfw.inner_grad_le k hY
    dsimp only [IsMaxOn, IsMaxFilter, eventually_principal, mem_ofPred_eq] at h1 ⊢
    rw [hinner (B k) Y, hinner (B k) (B (k + 1))] at h1
    linarith

/-- **Explicit Parallel Row-Normalization Step (Algorithm 3)**:
if row `i` of `G = (A + σ I_n) B` is nonzero (`g_i ≠ 0`), then setting `B'_{i} = g_i / ‖g_i‖₂`
for every `i` places `B'` on `obliqueManifold n r` and maximizes `⟨G, Y⟩` over
`obliqueManifold n r`.
-/
theorem maxCutBM_row_norm_step_isMaxOn {n r : ℕ}
    (G : Fin n → EuclideanSpace ℝ (Fin r)) (hG : ∀ i : Fin n, G i ≠ 0) :
    let B' : EuclideanSpace ℝ (Fin n × Fin r) :=
      WithLp.toLp 2 fun p : Fin n × Fin r ↦ (‖G p.1‖)⁻¹ * G p.1 p.2
    B' ∈ obliqueManifold n r ∧
      IsMaxOn (fun Y : EuclideanSpace ℝ (Fin n × Fin r) ↦
        ∑ i : Fin n, ⟪G i, bmRow Y i⟫_ℝ) (obliqueManifold n r) B' := by
  intro B'
  have hB'_mem : B' ∈ obliqueManifold n r := fun i ↦ by
    have hrow : bmRow B' i = (‖G i‖)⁻¹ • G i := by
      ext l; rfl
    rw [hrow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hG i))]
  refine ⟨hB'_mem, fun Y hY ↦ ?_⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : bmRow B' i = (‖G i‖)⁻¹ • G i := by ext l; rfl
  rw [hrow, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (hG i)), one_mul]
  calc ⟪G i, bmRow Y i⟫_ℝ ≤ ‖G i‖ * ‖bmRow Y i‖ := real_inner_le_norm _ _
    _ = ‖G i‖ := by rw [hY i, mul_one]

lemma strongConvexOn_maxCutBMShiftedObj (n r : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    StrongConvexOn univ (2 * (σ - matrixAbsSum A)) (maxCutBMShiftedObj (r := r) A σ) := by
  let colVec (U : EuclideanSpace ℝ (Fin n × Fin r)) (l : Fin r) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ U (i, l)
  let B : EuclideanSpace ℝ (Fin n × Fin r) → EuclideanSpace ℝ (Fin n × Fin r) → ℝ :=
    fun U V ↦ ∑ l : Fin r, (dotProduct (colVec U l) (A.mulVec (colVec V l)) +
      matrixAbsSum A * ⟪colVec U l, colVec V l⟫_ℝ)
  refine strongConvexOn_of_bilinear_diff (B := B) ?_ ?_ ?_ ?_
  · intro a b X Y
    dsimp only [B]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [colVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
      PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    ring_nf
  · intro X Y
    dsimp only [B]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [colVec, PiLp.sub_apply, dotProduct, Matrix.mulVec, PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring_nf
  · intro Z
    dsimp only [B]
    refine Finset.sum_nonneg fun l _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]
    have h1 := (abs_le.1 (abs_quadForm_le_matrixAbsSum A (colVec Z l))).1
    linarith
  · intro X
    rw [maxCutBMShiftedObj_eq_add_row_norms, EuclideanSpace.norm_sq_eq]
    dsimp only [B, colVec, maxCutBMObj, bmRow]
    simp only [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      real_inner_self_eq_norm_sq, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_add_distrib]
    have hswap1 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin r, A i j * (X (i, l) * X (j, l))) =
        ∑ l : Fin r, ∑ i : Fin n, ∑ j : Fin n, X (i, l) * (A i j * X (j, l)) := by
      have hs1 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin r, A i j * (X (i, l) * X (j, l))) =
          ∑ i : Fin n, ∑ l : Fin r, ∑ j : Fin n, A i j * (X (i, l) * X (j, l)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [hs1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap2 : (∑ i : Fin n, ∑ l : Fin r, σ * X (i, l) ^ 2) =
        ∑ l : Fin r, ∑ i : Fin n, σ * X (i, l) ^ 2 := Finset.sum_comm
    have hswap3 : (∑ i : Fin n, ∑ l : Fin r, 2 * (σ - matrixAbsSum A) / 2 * X (i, l) ^ 2) =
        ∑ l : Fin r, ∑ i : Fin n, 2 * (σ - matrixAbsSum A) / 2 * X (i, l) ^ 2 := Finset.sum_comm
    rw [hswap1, hswap2, hswap3]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

lemma lipschitzWith_gradient_maxCutBMShiftedObj (n r : ℕ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (σ : ℝ) :
    LipschitzWith (⟨2 * (matrixAbsSum A + |σ|), by
      have := matrixAbsSum_nonneg A; positivity⟩ : ℝ≥0)
      (gradient (maxCutBMShiftedObj (r := r) A σ)) := by
  let L : ℝ := 2 * (matrixAbsSum A + |σ|)
  have hL_nn : 0 ≤ L := by have := matrixAbsSum_nonneg A; positivity
  let K : ℝ≥0 := ⟨2 * (matrixAbsSum A + |σ|), by have := matrixAbsSum_nonneg A; positivity⟩
  change LipschitzWith K (gradient (maxCutBMShiftedObj (r := r) A σ))
  rw [lipschitzWith_iff_norm_sub_le]
  intro X Y
  rw [(hasGradientAt_maxCutBMShiftedObj hA σ X).gradient,
    (hasGradientAt_maxCutBMShiftedObj hA σ Y).gradient]
  let colVec (U : EuclideanSpace ℝ (Fin n × Fin r)) (l : Fin r) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ U (i, l)
  let Z : EuclideanSpace ℝ (Fin n × Fin r) :=
    WithLp.toLp 2 fun p : Fin n × Fin r ↦ A.mulVec (colVec (X - Y) p.2) p.1
  have hvec : (WithLp.toLp 2 fun p : Fin n × Fin r ↦
        2 * ∑ j : Fin n, (A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) p.1 j * X (j, p.2)) -
      (WithLp.toLp 2 fun p : Fin n × Fin r ↦
        2 * ∑ j : Fin n, (A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) p.1 j * Y (j, p.2)) =
      (2 : ℝ) • (Z + σ • (X - Y)) := by
    ext p
    simp only [Z, colVec, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mulVec, dotProduct,
      add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  have hZ_norm : ‖Z‖ ≤ matrixAbsSum A * ‖X - Y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (matrixAbsSum_nonneg A) (norm_nonneg _)),
      mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Z, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hcol := norm_toLp_mulVec_le A (colVec (X - Y) l)
    have hcol_sq := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (matrixAbsSum_nonneg A) (norm_nonneg _))).2 hcol
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hcol_sq
    simpa [colVec, Real.norm_eq_abs, sq_abs] using hcol_sq
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
  have htri : ‖Z + σ • (X - Y)‖ ≤ ‖Z‖ + |σ| * ‖X - Y‖ := by
    calc ‖Z + σ • (X - Y)‖ ≤ ‖Z‖ + ‖σ • (X - Y)‖ := norm_add_le _ _
      _ = ‖Z‖ + |σ| * ‖X - Y‖ := by rw [norm_smul, Real.norm_eq_abs]
  change 2 * ‖Z + σ • (X - Y)‖ ≤ 2 * (matrixAbsSum A + |σ|) * ‖X - Y‖
  nlinarith

lemma isCompact_obliqueManifold (n r : ℕ) : IsCompact (obliqueManifold n r) := by
  have hclosed : IsClosed (obliqueManifold n r) := by
    rw [show obliqueManifold n r = ⋂ i : Fin n, {B | ‖bmRow B i‖ = 1} by
      ext B; simp [obliqueManifold]]
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    refine Continuous.norm ((EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.comp ?_)
    rw [continuous_pi_iff]
    intro l
    exact (coordCLM₂ (i, l)).continuous
  have hbdd : Bornology.IsBounded (obliqueManifold n r) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨n + 1, fun B hB ↦ ?_⟩
    have hsq : ‖B‖ ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
      have hrow : ∀ i : Fin n, ∑ l : Fin r, B (i, l) ^ 2 = 1 := fun i ↦ by
        have hi := congrArg (fun t : ℝ ↦ t ^ 2) (hB i)
        rw [EuclideanSpace.norm_sq_eq] at hi
        simpa [bmRow, Real.norm_eq_abs, sq_abs] using hi
      simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma isSemialgebraic_obliqueManifold (n r : ℕ) :
    TauCeti.IsSemialgebraic
      ((EuclideanSpace.equiv (Fin n × Fin r) ℝ) '' obliqueManifold n r) := by
  let S_obl : Set (Fin n × Fin r → ℝ) :=
    ⋂ i ∈ (Finset.univ : Finset (Fin n)),
      {u | MvPolynomial.eval u ((∑ l : Fin r, X (i, l) ^ 2) - C 1) = 0}
  have h1 : TauCeti.IsSemialgebraic S_obl :=
    TauCeti.isSetAlgebra_setOf_isSemialgebraic.biInter_mem Finset.univ fun i _ ↦
      TauCeti.isSemialgebraic_eval_eq_zero _
  convert h1 using 1
  ext u
  simp only [S_obl, mem_image, mem_iInter, Finset.mem_univ, forall_true_left, mem_ofPred_eq,
    map_sub, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    sub_eq_zero, obliqueManifold]
  constructor
  · rintro ⟨B, hB, rfl⟩ i
    have hi := congrArg (fun t : ℝ ↦ t ^ 2) (hB i)
    rw [EuclideanSpace.norm_sq_eq] at hi
    simpa [bmRow, Real.norm_eq_abs, sq_abs] using hi
  · intro hu
    refine ⟨WithLp.toLp 2 u, fun i ↦ ?_, rfl⟩
    have h1 : ∑ l : Fin r, u (i, l) ^ 2 = 1 := hu i
    have hsq : ‖bmRow (WithLp.toLp 2 u) i‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [bmRow, Real.norm_eq_abs, sq_abs] using h1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

private noncomputable def maxCutBMPoly {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    MvPolynomial (Fin n × Fin r) ℝ :=
  -(∑ i : Fin n, ∑ j : Fin n,
    C ((A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) *
      ∑ l : Fin r, X (i, l) * X (j, l))

private lemma maxCutBMPoly_eval {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (u : Fin n × Fin r → ℝ) :
    -maxCutBMShiftedObj A σ (WithLp.toLp 2 u) = MvPolynomial.eval u (maxCutBMPoly A σ) := by
  simp only [maxCutBMShiftedObj, maxCutBMObj, maxCutBMPoly, map_neg, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- **Max-Cut Burer–Monteiro (`\eqref{eq:max_cut_bm_shifted}`, Section 4.3) Global Convergence &
Rate**:
for symmetric `A`, `σ > ∑ i, ∑ j, |A i j|`, and any GFW sequence `B` for `maxCutBMShiftedObj A σ`
on `obliqueManifold n r`, `{B k}` has finite length, converges to a critical point `BStar` on
`obliqueManifold n r`, and obeys the power-KL convergence rate trichotomy. -/
theorem maxCutBM_gfw_global_convergence_and_rate {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {σ : ℝ} (hσ : matrixAbsSum A < σ)
    {B : ℕ → EuclideanSpace ℝ (Fin n × Fin r)}
    (hB : IsGFWSequence (maxCutBMShiftedObj A σ) (obliqueManifold n r) B) :
    Summable (fun k : ℕ ↦ ‖B (k + 1) - B k‖) ∧
      ∃ BStar ∈ obliqueManifold n r, Tendsto B atTop (𝓝 BStar) ∧
        BStar ∈ critSet
          (fun Y ↦ charIndicator (obliqueManifold n r) Y + (-maxCutBMShiftedObj A σ Y : EReal)) ∧
        ∃ c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
          (θ = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, B k = BStar) ∧
          (θ ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo B BStar) ∧
          (θ ∈ Set.Ioo (1 / 2) 1 →
            ∃ ω > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
              ‖B k - BStar‖ ≤ ω * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  let e_idx : (Fin n × Fin r) ≃ Fin (n * r) := finProdFinEquiv
  let e : (Fin (n * r) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin r) :=
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (n * r) ↦ ℝ) e_idx).symm.trans
      (EuclideanSpace.equiv (Fin n × Fin r) ℝ).toContinuousLinearEquiv.symm
  have he_apply : ∀ (u : Fin (n * r) → ℝ) (p : Fin n × Fin r), e u p = u (e_idx p) :=
    fun _ _ ↦ rfl
  let S_coord : Set (Fin (n * r) → ℝ) :=
    (fun u : Fin (n * r) → ℝ ↦ fun p : Fin n × Fin r ↦ u (e_idx p)) ⁻¹'
      ((EuclideanSpace.equiv (Fin n × Fin r) ℝ) '' obliqueManifold n r)
  have hS_sa : TauCeti.IsSemialgebraic S_coord :=
    (isSemialgebraic_obliqueManifold n r).preimage_comp e_idx
  have hS_eq : obliqueManifold n r = e '' S_coord := by
    ext Y
    simp only [mem_image, S_coord, mem_preimage, obliqueManifold, mem_ofPred_eq]
    constructor
    · intro hY
      refine ⟨fun k ↦ Y (e_idx.symm k), ?_, ?_⟩
      · refine ⟨Y, hY, ?_⟩
        ext p
        simp
      · ext p
        simp [he_apply]
    · rintro ⟨u, ⟨Y', hY', hu⟩, rfl⟩
      have hYY' : e u = Y' := by
        ext p
        rw [he_apply]
        exact (congrFun hu p).symm
      rwa [hYY']
  let P : MvPolynomial (Fin (n * r)) ℝ := MvPolynomial.rename e_idx (maxCutBMPoly A σ)
  have hf_eq : ∀ u : Fin (n * r) → ℝ, -maxCutBMShiftedObj A σ (e u) = MvPolynomial.eval u P := by
    intro u
    have heu : e u = WithLp.toLp 2 (fun p : Fin n × Fin r ↦ u (e_idx p)) := by
      ext p; exact he_apply u p
    rw [heu, maxCutBMPoly_eval]
    simp [P, MvPolynomial.eval_rename, Function.comp_def]
  obtain ⟨hkl_fun, hkl_prof⟩ := semialgebraic_kl_of_poly_and_set e hS_sa hS_eq P hf_eq
  have hm : 0 < 2 * (σ - matrixAbsSum A) := by linarith
  have hsc := strongConvexOn_maxCutBMShiftedObj n r A σ
  have hdiff : ∀ Y : EuclideanSpace ℝ (Fin n × Fin r),
      DifferentiableAt ℝ (maxCutBMShiftedObj A σ) Y :=
    fun Y ↦ (hasGradientAt_maxCutBMShiftedObj hA σ Y).differentiableAt
  have hlip := lipschitzWith_gradient_maxCutBMShiftedObj n r hA σ
  obtain ⟨hsumm, BStar, hBStar, hB_lim, hcrit, _⟩ :=
    gfw_global_convergence (isCompact_obliqueManifold n r) hm hsc hdiff hlip hkl_fun hB
  obtain ⟨U, hU, η, c, θ, hc, hθ, hkl_B⟩ := hkl_prof BStar
  have hc' : 0 < c / (1 - θ) := div_pos hc (sub_pos.2 hθ.2)
  have hkl_B' := satisfiesSubdiffKLOn_pow_of_lojasiewiczProfile hc hθ hkl_B
  have hrate := gfw_convergence_rate (isCompact_obliqueManifold n r) hm hsc hdiff hlip hB
    hc' hθ hB_lim ⟨U, hU, η, hkl_B.1.eta_pos, hkl_B'⟩
  exact ⟨hsumm, BStar, hBStar, hB_lim, hcrit, c / (1 - θ), θ, hc', hθ, hrate⟩

/-- **Strict First-Order Stationarity for Max-Cut Burer–Monteiro
(`\eqref{eq:max_cut_bm_stationary}`)**:
if `BStar ∈ obliqueManifold n r` is stationary for the shifted Burer–Monteiro model
`maxCutBMShiftedObj A σ` (`\eqref{eq:max_cut_bm_shifted}`) and every row `g*_i` of
`(A + σ I_n) BStar` is nonzero, then `BStar` is strictly stationary for
`maxCutBMShiftedObj A σ` (`⟪gradient (maxCutBMShiftedObj A σ) BStar, B - BStar⟫_ℝ < 0` for all
`B ∈ obliqueManifold n r` with `B ≠ BStar`), and consequently
`⟪gradient (maxCutBMObj A) BStar, B - BStar⟫_ℝ < σ * ∑ i, ‖bmRow B i - bmRow BStar i‖ ^ 2`. -/
theorem maxCutBM_isStrictlyStationaryOn_of_rows_ne_zero {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (σ : ℝ)
    {BStar : EuclideanSpace ℝ (Fin n × Fin r)}
    (hstat : IsStationaryOn (maxCutBMShiftedObj A σ) (obliqueManifold n r) BStar)
    (hG : ∀ i : Fin n,
      (WithLp.toLp 2 fun l : Fin r ↦
        ∑ j : Fin n, (A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * BStar (j, l)) ≠ 0) :
    IsStrictlyStationaryOn (maxCutBMShiftedObj A σ) (obliqueManifold n r) BStar ∧
      ∀ B ∈ obliqueManifold n r, B ≠ BStar →
        ⟪gradient (maxCutBMObj A) BStar, B - BStar⟫_ℝ <
          σ * ∑ i : Fin n, ‖bmRow B i - bmRow BStar i‖ ^ 2 := by
  let G : Fin n → EuclideanSpace ℝ (Fin r) := fun i ↦
    WithLp.toLp 2 fun l : Fin r ↦
      ∑ j : Fin n, (A + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * BStar (j, l)
  have hinner_shift : ∀ Y : EuclideanSpace ℝ (Fin n × Fin r),
      ⟪gradient (maxCutBMShiftedObj A σ) BStar, Y - BStar⟫_ℝ =
        2 * ∑ i : Fin n, ⟪G i, bmRow Y i - bmRow BStar i⟫_ℝ := by
    intro Y
    rw [(hasGradientAt_maxCutBMShiftedObj hA σ BStar).gradient]
    simp only [G, bmRow, PiLp.inner_apply, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring_nf
  have hrow_eq : ∀ i : Fin n, bmRow BStar i = (‖G i‖)⁻¹ • G i := by
    intro i
    let Y_i : EuclideanSpace ℝ (Fin n × Fin r) :=
      WithLp.toLp 2 fun p : Fin n × Fin r ↦
        if p.1 = i then (‖G i‖)⁻¹ * G i p.2 else BStar p
    have hYi_mem : Y_i ∈ obliqueManifold n r := by
      intro k
      by_cases hki : k = i
      · subst hki
        have hrow : bmRow Y_i k = (‖G k‖)⁻¹ • G k := by
          ext l; simp [bmRow, Y_i]
        rw [hrow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hG k))]
      · have hrow : bmRow Y_i k = bmRow BStar k := by
          ext l; simp [bmRow, Y_i, hki]
        rw [hrow, hstat.1 k]
    have hle0 := hstat.2 Y_i hYi_mem
    rw [hinner_shift Y_i] at hle0
    have hsum_eq : ∑ k : Fin n, ⟪G k, bmRow Y_i k - bmRow BStar k⟫_ℝ =
        ⟪G i, (‖G i‖)⁻¹ • G i - bmRow BStar i⟫_ℝ := by
      rw [Finset.sum_eq_single i]
      · have hrow : bmRow Y_i i = (‖G i‖)⁻¹ • G i := by ext l; simp [bmRow, Y_i]
        rw [hrow]
      · intro k _ hki
        have hrow : bmRow Y_i k = bmRow BStar k := by ext l; simp [bmRow, Y_i, hki]
        rw [hrow, sub_self, inner_zero_right]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hsum_eq, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hG i)), one_mul] at hle0
    have hcs : ⟪G i, bmRow BStar i⟫_ℝ ≤ ‖G i‖ := by
      calc ⟪G i, bmRow BStar i⟫_ℝ ≤ ‖G i‖ * ‖bmRow BStar i‖ := real_inner_le_norm _ _
        _ = ‖G i‖ := by rw [hstat.1 i, mul_one]
    have hinner_eq : ⟪G i, bmRow BStar i⟫_ℝ = ‖G i‖ := by linarith
    have hdiff_sq : ‖bmRow BStar i - (‖G i‖)⁻¹ • G i‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), hstat.1 i, hinner_eq]
      have hgn : ‖G i‖ ≠ 0 := norm_ne_zero_iff.2 (hG i)
      field_simp [hgn]
      ring
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_sq))
  have hstrict : IsStrictlyStationaryOn (maxCutBMShiftedObj A σ) (obliqueManifold n r) BStar := by
    refine ⟨hstat.1, fun B hB hne ↦ ?_⟩
    rw [hinner_shift B]
    have hrow_le : ∀ i : Fin n, ⟪G i, bmRow B i - bmRow BStar i⟫_ℝ ≤ 0 := fun i ↦ by
      rw [inner_sub_right, hrow_eq i, inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hG i)), one_mul]
      have hcs : ⟪G i, bmRow B i⟫_ℝ ≤ ‖G i‖ := by
        calc ⟪G i, bmRow B i⟫_ℝ ≤ ‖G i‖ * ‖bmRow B i‖ := real_inner_le_norm _ _
          _ = ‖G i‖ := by rw [hB i, mul_one]
      linarith
    have hex_row : ∃ i₀ : Fin n, bmRow B i₀ ≠ bmRow BStar i₀ := by
      by_contra! hall
      apply hne
      ext p
      exact congrFun (congrArg WithLp.ofLp (hall p.1)) p.2
    obtain ⟨i₀, hi₀⟩ := hex_row
    have hstrict_i₀ : ⟪G i₀, bmRow B i₀ - bmRow BStar i₀⟫_ℝ < 0 := by
      refine lt_of_le_of_ne (hrow_le i₀) fun heq0 ↦ hi₀ ?_
      rw [inner_sub_right, hrow_eq i₀, inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hG i₀)), one_mul, sub_eq_zero] at heq0
      have hdiff_sq : ‖bmRow B i₀ - (‖G i₀‖)⁻¹ • G i₀‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), hB i₀, heq0]
        have hgn : ‖G i₀‖ ≠ 0 := norm_ne_zero_iff.2 (hG i₀)
        field_simp [hgn]
        ring
      rw [hrow_eq i₀]
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_sq))
    have hsum_lt : ∑ i : Fin n, ⟪G i, bmRow B i - bmRow BStar i⟫_ℝ < 0 := by
      simpa using Finset.sum_lt_sum (fun i _ ↦ hrow_le i) ⟨i₀, Finset.mem_univ i₀, hstrict_i₀⟩
    linarith
  refine ⟨hstrict, fun B hB hne ↦ ?_⟩
  have hshift_lt := hstrict.2 B hB hne
  have hrel : ⟪gradient (maxCutBMShiftedObj A σ) BStar, B - BStar⟫_ℝ =
      ⟪gradient (maxCutBMObj A) BStar, B - BStar⟫_ℝ -
        σ * ∑ i : Fin n, ‖bmRow B i - bmRow BStar i‖ ^ 2 := by
    rw [(hasGradientAt_maxCutBMShiftedObj hA σ BStar).gradient,
      (hasGradientAt_maxCutBMObj hA BStar).gradient]
    simp only [bmRow, PiLp.inner_apply, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, Fintype.sum_prod_type, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Finset.mul_sum, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs, ← Finset.sum_sub_distrib]
    have hnormB : ∀ i : Fin n, ∑ l : Fin r, B (i, l) ^ 2 = 1 := fun i ↦ by
      have hi := congrArg (fun t : ℝ ↦ t ^ 2) (hB i)
      rw [EuclideanSpace.norm_sq_eq] at hi
      simpa [bmRow, Real.norm_eq_abs, sq_abs] using hi
    have hnormBStar : ∀ i : Fin n, ∑ l : Fin r, BStar (i, l) ^ 2 = 1 := fun i ↦ by
      have hi := congrArg (fun t : ℝ ↦ t ^ 2) (hstat.1 i)
      rw [EuclideanSpace.norm_sq_eq] at hi
      simpa [bmRow, Real.norm_eq_abs, sq_abs] using hi
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_ite : ∀ (f : Fin n → ℝ), (∑ j : Fin n, if i = j then f j else 0) = f i := fun f ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [add_mul, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sub_sq]
    simp_rw [hsum_ite]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ l : Fin r, B.ofLp (i, l) * (2 * (σ * BStar.ofLp (i, l)))) =
        σ * ∑ l : Fin r, 2 * B.ofLp (i, l) * BStar.ofLp (i, l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have h2 : (∑ l : Fin r, BStar.ofLp (i, l) * (2 * (σ * BStar.ofLp (i, l)))) = 2 * σ := by
      calc
        (∑ l : Fin r, BStar.ofLp (i, l) * (2 * (σ * BStar.ofLp (i, l)))) =
            (2 * σ) * ∑ l : Fin r, BStar.ofLp (i, l) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = 2 * σ := by rw [hnormBStar i, mul_one]
    rw [hnormB i, hnormBStar i, h1, h2]
    ring
  linarith [hshift_lt, hrel]

/-- Concrete $2 \times 2$ counterexample to the unshifted inequality
`\eqref{eq:max_cut_bm_stationary}` (`main.tex:818-827`) when $\sigma > 0$: for
$A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $\sigma = 3 > \sum_{i,j}|A_{ij}| = 2$,
$B^* = (1, -1)^T \in \mathcal{X}$, and $B = (1, 1)^T \in \mathcal{X} \setminus \{B^*\}$,
$B^*$ is stationary for `maxCutBMShiftedObj A 3` with nonzero shifted rows
$((A + 3 I_2) B^*)_0 = (2)$ and $((A + 3 I_2) B^*)_1 = (-2)$, yet
`⟪gradient (maxCutBMObj A) BStar, B - BStar⟫_ℝ = 4 > 0`. -/
theorem maxCutBM_unshifted_strict_stationarity_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) (BStar B : EuclideanSpace ℝ (Fin 2 × Fin 1)),
      A.IsSymm ∧ matrixAbsSum A < σ ∧
      BStar ∈ obliqueManifold 2 1 ∧ B ∈ obliqueManifold 2 1 ∧ B ≠ BStar ∧
      IsStationaryOn (maxCutBMShiftedObj A σ) (obliqueManifold 2 1) BStar ∧
      (∀ i : Fin 2,
        (WithLp.toLp 2 fun l : Fin 1 ↦ ∑ j : Fin 2, (A + σ • 1) i j * BStar (j, l)) ≠ 0) ∧
      ⟪gradient (maxCutBMShiftedObj A σ) BStar, B - BStar⟫_ℝ < 0 ∧
      0 < ⟪gradient (maxCutBMObj A) BStar, B - BStar⟫_ℝ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let BStar : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
    WithLp.toLp 2 fun p ↦ if p.1 = 0 then (1 : ℝ) else -1
  let B : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
    WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hA : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hσ : matrixAbsSum A < (3 : ℝ) := by
    simp only [matrixAbsSum, A, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hBStar : BStar ∈ obliqueManifold 2 1 := by
    intro i
    fin_cases i <;> simp [bmRow, BStar, EuclideanSpace.norm_eq]
  have hB : B ∈ obliqueManifold 2 1 := by
    intro i
    fin_cases i <;> simp [bmRow, B, EuclideanSpace.norm_eq]
  have hne : B ≠ BStar := by
    intro heq
    have h1 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ x ((1 : Fin 2), (0 : Fin 1))) heq
    simp [B, BStar] at h1
    norm_num at h1
  have hgrad_shift : ∀ Y : EuclideanSpace ℝ (Fin 2 × Fin 1),
      ⟪gradient (maxCutBMShiftedObj A 3) BStar, Y - BStar⟫_ℝ =
        4 * (Y ((0 : Fin 2), (0 : Fin 1)) - 1) - 4 * (Y ((1 : Fin 2), (0 : Fin 1)) + 1) := by
    intro Y
    rw [(hasGradientAt_maxCutBMShiftedObj hA 3 BStar).gradient]
    simp only [PiLp.inner_apply, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, A, BStar]
    norm_num
    ring
  have hstat : IsStationaryOn (maxCutBMShiftedObj A 3) (obliqueManifold 2 1) BStar := by
    refine ⟨hBStar, fun Y hY ↦ ?_⟩
    rw [hgrad_shift Y]
    have hY0 : Y ((0 : Fin 2), (0 : Fin 1)) = 1 ∨ Y ((0 : Fin 2), (0 : Fin 1)) = -1 := by
      simpa [bmRow, EuclideanSpace.norm_eq, Real.norm_eq_abs] using hY 0
    have hY1 : Y ((1 : Fin 2), (0 : Fin 1)) = 1 ∨ Y ((1 : Fin 2), (0 : Fin 1)) = -1 := by
      simpa [bmRow, EuclideanSpace.norm_eq, Real.norm_eq_abs] using hY 1
    rcases hY0 with h0 | h0 <;> rcases hY1 with h1 | h1 <;> linarith
  have hG : ∀ i : Fin 2,
      (WithLp.toLp 2 fun l : Fin 1 ↦ ∑ j : Fin 2, (A + (3 : ℝ) • 1) i j * BStar (j, l)) ≠ 0 := by
    intro i
    fin_cases i
    · intro h0
      have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v (0 : Fin 1)) h0
      simp [A, BStar, Fin.sum_univ_two] at hv
      norm_num at hv
    · intro h1
      have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v (0 : Fin 1)) h1
      simp [A, BStar, Fin.sum_univ_two] at hv
      norm_num at hv
  have hshift_lt : ⟪gradient (maxCutBMShiftedObj A 3) BStar, B - BStar⟫_ℝ < 0 := by
    rw [hgrad_shift B]
    simp [B]
  have hunshift_pos : 0 < ⟪gradient (maxCutBMObj A) BStar, B - BStar⟫_ℝ := by
    rw [(hasGradientAt_maxCutBMObj hA BStar).gradient]
    simp only [PiLp.inner_apply, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      A, BStar, B]
    norm_num
  exact ⟨A, 3, BStar, B, hA, hσ, hBStar, hB, hne, hstat, hG, hshift_lt, hunshift_pos⟩

end MaxCutBM

end Papers.arxiv_2505_00221
