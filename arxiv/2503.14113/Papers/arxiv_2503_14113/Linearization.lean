module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Harms, Michael Herty, Chiara
   Segala, Eva Zerz, "Sparse control in microscopic and mean-field leader-follower models",
   arXiv:2503.14113, https://arxiv.org/abs/2503.14113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2503_14113.Defs

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linearized Spectral and Stabilizability Analysis

Formalization of Section 2.1 of `arXiv:2503.14113`: Fréchet
linearization of the microscopic interaction field around a consensus state, spectral
decomposition of the uncontrolled consensus Laplacian `A` and closed-loop matrix `A + B F`,
non-controllability for `N ≥ 3`, Hurwitz stabilizability characterization `∑ j, b j ≠ 0`,
uniqueness of mean-state linear feedback laws, and the single-agent vs. uniform-control
benchmark regimes.

## Main declarations

- **Equilibrium & Fréchet linearization**:
  - `Papers.arxiv_2503_14113.consensusLaplacian_mulVec_sub_consensusState`
  - `Papers.arxiv_2503_14113.hasFDerivAt_interactionField_consensusState`
- **Eigenvectors & linear independence**:
  - `Papers.arxiv_2503_14113.consensusLaplacian_mulVec_one`
  - `Papers.arxiv_2503_14113.basisDiff`
  - `Papers.arxiv_2503_14113.basisDiff_ne_zero`
  - `Papers.arxiv_2503_14113.consensusLaplacian_mulVec_basisDiff`
  - `Papers.arxiv_2503_14113.linearIndependent_basisDiff`
  - `Papers.arxiv_2503_14113.controlledMatrix_mulVec_eigenvector`
  - `Papers.arxiv_2503_14113.controlledMatrix_mulVec_basisDiff`
- **Characteristic polynomials & Hurwitz stability**:
  - `Papers.arxiv_2503_14113.charpoly_controlledMatrix`
  - `Papers.arxiv_2503_14113.charpoly_consensusLaplacian`
  - `Papers.arxiv_2503_14113.not_isHurwitzMatrix_consensusLaplacian`
  - `Papers.arxiv_2503_14113.isHurwitzMatrix_controlledMatrix_iff`
  - `Papers.arxiv_2503_14113.exists_hurwitz_controlledMatrix`
- **Non-controllability & stabilizability**:
  - `Papers.arxiv_2503_14113.not_controllable_consensusLaplacian`
  - `Papers.arxiv_2503_14113.rank_consensusLaplacian_augmented_iff`
  - `Papers.arxiv_2503_14113.isStabilizablePair_consensusLaplacian_iff`
- **Linear state feedback & benchmark cases**:
  - `Papers.arxiv_2503_14113.mean_linear_feedback_eq`
  - `Papers.arxiv_2503_14113.linear_closed_loop_eq`
  - `Papers.arxiv_2503_14113.charpoly_controlledMatrix_single`
  - `Papers.arxiv_2503_14113.inputMatrix_single_mulVec_feedback`
  - `Papers.arxiv_2503_14113.tendsto_single_eigenvalue_zero`
  - `Papers.arxiv_2503_14113.charpoly_controlledMatrix_ones`
  - `Papers.arxiv_2503_14113.inputMatrix_ones_mulVec_feedback`

## Source correspondence

Formalizes Section 2.1 (`\label{sec:linearization}`, lines 119–232) of
`main.tex` (`arXiv:2503.14113`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2503_14113

/-! ### 1. Equilibrium and Fréchet linearization around a consensus state -/

section FrechetLinearization

/-- Subtracting a consensus state does not change the action of `consensusLaplacian`. -/
theorem consensusLaplacian_mulVec_sub_consensusState (pBar : ℝ) (N : ℕ) (c : ℝ)
    (x : Fin N → ℝ) :
    consensusLaplacian pBar N *ᵥ (x - consensusState N c) =
      consensusLaplacian pBar N *ᵥ x := by
  rw [Matrix.mulVec_sub, consensusLaplacian_mulVec_consensusState, sub_zero]

/-- At a consensus state `consensusState N c`, if `P` is continuous at `(c, c)`, the nonlinear
interaction field `interactionField P N` is Fréchet differentiable with derivative
`consensusLaplacian (P c c) N`. -/
theorem hasFDerivAt_interactionField_consensusState (P : ℝ → ℝ → ℝ) (N : ℕ) (c : ℝ)
    (hP : ContinuousAt (Function.uncurry P) (c, c)) :
    HasFDerivAt (interactionField P N)
      (consensusLaplacian (P c c) N).mulVecLin.toContinuousLinearMap
      (consensusState N c) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have h_pair : ∀ i j : Fin N,
      ∀ᶠ h : Fin N → ℝ in 𝓝 0, ‖P (c + h i) (c + h j) - P c c‖ ≤ ε / 2 := by
    intro i j
    have h1 : ContinuousAt (fun h : Fin N → ℝ ↦ (c + h i, c + h j)) 0 :=
      (continuousAt_const.add (continuous_apply i).continuousAt).prodMk
        (continuousAt_const.add (continuous_apply j).continuousAt)
    have h0_pair : (c + (0 : Fin N → ℝ) i, c + (0 : Fin N → ℝ) j) = (c, c) := by
      simp only [Pi.zero_apply, add_zero]
    have h_cont : ContinuousAt (fun h : Fin N → ℝ ↦ P (c + h i) (c + h j)) 0 :=
      ContinuousAt.comp (g := Function.uncurry P)
        (f := fun h : Fin N → ℝ ↦ (c + h i, c + h j)) (h0_pair ▸ hP) h1
    have h0_val : P (c + (0 : Fin N → ℝ) i) (c + (0 : Fin N → ℝ) j) - P c c = 0 := by
      simp only [Pi.zero_apply, add_zero, sub_self]
    have h_tend : Filter.Tendsto (fun h : Fin N → ℝ ↦ P (c + h i) (c + h j) - P c c) (𝓝 0)
        (𝓝 0) :=
      h0_val ▸ (h_cont.tendsto.sub (tendsto_const_nhds (x := P c c)))
    exact (Metric.tendsto_nhds.mp h_tend (ε / 2) hε2).mono fun h hh ↦ by
      simpa [Real.dist_eq] using hh.le
  have h_all : ∀ᶠ h : Fin N → ℝ in 𝓝 0,
      ∀ i j : Fin N, ‖P (c + h i) (c + h j) - P c c‖ ≤ ε / 2 :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ h_pair i j
  refine h_all.mono fun h hh ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (norm_nonneg h))]
  intro i
  have h0 : interactionField P N (consensusState N c) i = 0 :=
    interactionField_consensusState P N c i
  have hlin : ((consensusLaplacian (P c c) N).mulVecLin.toContinuousLinearMap h) i =
      (1 / (N : ℝ)) * ∑ j : Fin N, P c c * (h j - h i) := by
    change (consensusLaplacian (P c c) N *ᵥ h) i = _
    rw [← interactionField_const_kernel_eq_mulVec, interactionField_apply]
  have hdiff :
      (interactionField P N (consensusState N c + h) -
        interactionField P N (consensusState N c) -
        (consensusLaplacian (P c c) N).mulVecLin.toContinuousLinearMap h) i =
      (1 / (N : ℝ)) * ∑ j : Fin N, (P (c + h i) (c + h j) - P c c) * (h j - h i) := by
    simp only [Pi.sub_apply, h0, sub_zero, hlin, interactionField_apply, Pi.add_apply,
      consensusState_apply, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib,
      ← sub_mul]
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hsum :
      |∑ j : Fin N, (P (c + h i) (c + h j) - P c c) * (h j - h i)| ≤
        ∑ j : Fin N, (ε / 2) * (2 * ‖h‖) := by
    calc
      |∑ j : Fin N, (P (c + h i) (c + h j) - P c c) * (h j - h i)|
        ≤ ∑ j : Fin N, |(P (c + h i) (c + h j) - P c c) * (h j - h i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, (ε / 2) * (2 * ‖h‖) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have h1 : |P (c + h i) (c + h j) - P c c| ≤ ε / 2 := hh i j
            have h2 : |h j - h i| ≤ 2 * ‖h‖ := by
              calc
                |h j - h i| ≤ |h j| + |h i| := abs_sub _ _
                _ ≤ ‖h‖ + ‖h‖ := add_le_add (norm_le_pi_norm h j) (norm_le_pi_norm h i)
                _ = 2 * ‖h‖ := by ring
            exact mul_le_mul h1 h2 (abs_nonneg _) hε2.le
  calc
    (1 / (N : ℝ)) * |∑ j : Fin N, (P (c + h i) (c + h j) - P c c) * (h j - h i)|
      ≤ (1 / (N : ℝ)) * ∑ j : Fin N, (ε / 2) * (2 * ‖h‖) := by gcongr
    _ = ((N : ℝ) / (N : ℝ)) * (ε * ‖h‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ ≤ 1 * (ε * ‖h‖) := by
          gcongr
          exact div_self_le_one (N : ℝ)
    _ = ε * ‖h‖ := one_mul _

end FrechetLinearization

/-! ### 2. Eigenvectors of the consensus Laplacian and closed-loop matrix -/

section Eigenvectors

/-- The all-ones vector is an eigenvector of `consensusLaplacian pBar N` with eigenvalue `0`. -/
theorem consensusLaplacian_mulVec_one (pBar : ℝ) (N : ℕ) :
    consensusLaplacian pBar N *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = 0 :=
  consensusLaplacian_mulVec_consensusState pBar N 1

/-- The standard difference vector `e₀ - eᵢ` in `Fin N → ℝ` for `0 < N`. -/
@[expose]
def basisDiff {N : ℕ} (hN : 0 < N) (i : Fin N) : Fin N → ℝ :=
  fun j ↦ (if j = ⟨0, hN⟩ then 1 else 0) - (if j = i then 1 else 0)

/-- Definitional equality for `basisDiff`. -/
theorem basisDiff_def {N : ℕ} (hN : 0 < N) (i : Fin N) :
    basisDiff hN i = fun j ↦ (if j = ⟨0, hN⟩ then 1 else 0) - (if j = i then 1 else 0) :=
  rfl

/-- Coordinate evaluation of `basisDiff`. -/
@[simp]
theorem basisDiff_apply {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    basisDiff hN i j = (if j = ⟨0, hN⟩ then 1 else 0) - (if j = i then 1 else 0) :=
  rfl

/-- The sum of entries of `basisDiff hN i` is zero. -/
private theorem sum_basisDiff {N : ℕ} (hN : 0 < N) (i : Fin N) :
    ∑ j : Fin N, basisDiff hN i j = 0 := by
  simp [Finset.sum_sub_distrib]

/-- For `i ≠ 0`, `basisDiff hN i` is nonzero. -/
theorem basisDiff_ne_zero {N : ℕ} (hN : 0 < N) {i : Fin N} (hi : i ≠ ⟨0, hN⟩) :
    basisDiff hN i ≠ 0 := by
  intro h
  have hi0 : basisDiff hN i i = 0 := congrFun h i
  simp [basisDiff_apply, hi] at hi0

/-- For `i ≠ 0`, `basisDiff hN i` is an eigenvector of `consensusLaplacian pBar N` with
eigenvalue `-pBar`. -/
theorem consensusLaplacian_mulVec_basisDiff (pBar : ℝ) {N : ℕ} (hN : 0 < N)
    {i : Fin N} (_hi : i ≠ ⟨0, hN⟩) :
    consensusLaplacian pBar N *ᵥ basisDiff hN i = (-pBar) • basisDiff hN i := by
  ext j
  rw [consensusLaplacian_mulVec_apply, sum_basisDiff]
  simp

/-- The family `{e₀ - eᵢ | i ≠ 0}` of `N - 1` eigenvectors is linearly independent over `ℝ`. -/
theorem linearIndependent_basisDiff {N : ℕ} (hN : 0 < N) :
    LinearIndependent ℝ (fun i : {i : Fin N // i ≠ ⟨0, hN⟩} ↦ basisDiff hN i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hk := congrFun hg k.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
  have hterm :
      ∑ i : {i : Fin N // i ≠ ⟨0, hN⟩}, g i * basisDiff hN i.1 k.1 = g k * (-1) := by
    rw [Finset.sum_eq_single k]
    · simp [basisDiff_apply, k.2]
    · intro i _ hik
      have hki : k.1 ≠ i.1 := fun h ↦ hik (Subtype.ext h.symm)
      simp [basisDiff_apply, k.2, hki]
    · intro hkmem
      exact absurd (Finset.mem_univ k) hkmem
  rw [hterm] at hk
  linarith

/-- For `0 < N`, the vector `(pBar + k * b i)_{i}` is an eigenvector of
`controlledMatrix pBar N b k` with eigenvalue `(k / N) * ∑ j, b j`. -/
theorem controlledMatrix_mulVec_eigenvector (pBar : ℝ) {N : ℕ} (hN : 0 < N)
    (b : Fin N → ℝ) (k : ℝ) :
    controlledMatrix pBar N b k *ᵥ (fun i ↦ pBar + k * b i) =
      ((k / (N : ℝ)) * ∑ j : Fin N, b j) • (fun i ↦ pBar + k * b i) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i
  rw [controlledMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hsum :
      ∑ j : Fin N, (pBar + k * b j) = (N : ℝ) * pBar + k * ∑ j : Fin N, b j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum]
  field_simp
  ring

/-- For `i ≠ 0`, `basisDiff hN i` remains an eigenvector of `controlledMatrix pBar N b k` with
eigenvalue `-pBar`. -/
theorem controlledMatrix_mulVec_basisDiff (pBar : ℝ) {N : ℕ} (hN : 0 < N)
    (b : Fin N → ℝ) (k : ℝ) {i : Fin N} (_hi : i ≠ ⟨0, hN⟩) :
    controlledMatrix pBar N b k *ᵥ basisDiff hN i = (-pBar) • basisDiff hN i := by
  ext j
  rw [controlledMatrix_mulVec_apply, sum_basisDiff]
  simp

end Eigenvectors

/-! ### 3. Characteristic polynomials and Hurwitz stability -/

section SpectrumAndHurwitz

/-- Rank-one plus scalar decomposition of `controlledMatrix`. -/
private theorem controlledMatrix_eq_vecMulVec_sub_scalar (pBar : ℝ) (N : ℕ) (b : Fin N → ℝ)
    (k : ℝ) :
    controlledMatrix pBar N b k =
      Matrix.vecMulVec (fun i : Fin N ↦ (pBar + b i * k) / (N : ℝ)) (fun _ : Fin N ↦ (1 : ℝ)) -
        Matrix.scalar (Fin N) pBar := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [controlledMatrix_apply_diag, Matrix.sub_apply, Matrix.vecMulVec_apply, mul_one,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    ring
  · simp only [controlledMatrix_apply_ne pBar b k hij, Matrix.sub_apply, Matrix.vecMulVec_apply,
      mul_one, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, sub_zero]
    ring

/-- Characteristic polynomial of the closed-loop state matrix `controlledMatrix pBar N b k`. -/
theorem charpoly_controlledMatrix (pBar : ℝ) {N : ℕ} (hN : 0 < N) (b : Fin N → ℝ) (k : ℝ) :
    (controlledMatrix pBar N b k).charpoly =
      (Polynomial.X - Polynomial.C ((k / (N : ℝ)) * ∑ j : Fin N, b j)) *
        (Polynomial.X + Polynomial.C pBar) ^ (N - 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set u : Fin N → ℝ := fun i ↦ (pBar + b i * k) / (N : ℝ)
  set v : Fin N → ℝ := fun _ ↦ (1 : ℝ)
  have hdecomp : controlledMatrix pBar N b k = Matrix.vecMulVec u v - Matrix.scalar (Fin N) pBar :=
    controlledMatrix_eq_vecMulVec_sub_scalar pBar N b k
  have hdot : u ⬝ᵥ v = pBar + (k / (N : ℝ)) * ∑ j : Fin N, b j := by
    simp only [dotProduct, u, v, mul_one, add_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hN0]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrank1 : (Matrix.vecMulVec u v).charpoly =
      Polynomial.X ^ (N - 1) *
        (Polynomial.X - Polynomial.C (pBar + (k / (N : ℝ)) * ∑ j : Fin N, b j)) := by
    rw [Matrix.charpoly_vecMulVec, Fintype.card_fin, hdot, Polynomial.smul_eq_C_mul]
    have hpow : (Polynomial.X : Polynomial ℝ) ^ N = Polynomial.X ^ (N - 1) * Polynomial.X := by
      conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
    rw [hpow]
    ring
  rw [hdecomp, Matrix.charpoly_sub_scalar, hrank1]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sub_comp,
    Polynomial.add_comp, Polynomial.C_comp, map_add]
  ring

/-- Characteristic polynomial of the uncontrolled consensus Laplacian `consensusLaplacian pBar N`.
-/
theorem charpoly_consensusLaplacian (pBar : ℝ) {N : ℕ} (hN : 0 < N) :
    (consensusLaplacian pBar N).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C pBar) ^ (N - 1) := by
  have h0 : controlledMatrix pBar N 0 0 = consensusLaplacian pBar N := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [← h0, charpoly_controlledMatrix pBar hN]
  simp

/-- Because `0` is an eigenvalue of `consensusLaplacian pBar N` for `0 < N`, the uncontrolled
consensus Laplacian is never Hurwitz. -/
theorem not_isHurwitzMatrix_consensusLaplacian (pBar : ℝ) {N : ℕ} (hN : 0 < N) :
    ¬ IsHurwitzMatrix (consensusLaplacian pBar N) := by
  intro hHurwitz
  have hroot : ((consensusLaplacian pBar N).map (algebraMap ℝ ℂ)).charpoly.IsRoot 0 := by
    rw [Polynomial.IsRoot, Matrix.charpoly_map, charpoly_consensusLaplacian pBar hN]
    simp
  have hlt := hHurwitz 0 hroot
  simp at hlt

/-- For `0 < N` and `0 < pBar`, the closed-loop matrix `controlledMatrix pBar N b k` is Hurwitz
if and only if `k * ∑ j, b j < 0`. -/
theorem isHurwitzMatrix_controlledMatrix_iff {pBar : ℝ} (hp : 0 < pBar) {N : ℕ} (hN : 0 < N)
    (b : Fin N → ℝ) (k : ℝ) :
    IsHurwitzMatrix (controlledMatrix pBar N b k) ↔ k * ∑ j : Fin N, b j < 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [isHurwitzMatrix_iff]
  change (∀ μ : ℂ,
    ((controlledMatrix pBar N b k).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re < 0) ↔
    k * ∑ j : Fin N, b j < 0
  have hcp :
      ((controlledMatrix pBar N b k).map (algebraMap ℝ ℂ)).charpoly =
        (Polynomial.X - Polynomial.C (((k / (N : ℝ)) * ∑ j : Fin N, b j : ℝ) : ℂ)) *
          (Polynomial.X + Polynomial.C (pBar : ℂ)) ^ (N - 1) := by
    rw [Matrix.charpoly_map, charpoly_controlledMatrix pBar hN]
    simp [Polynomial.map_sum]
  simp only [Polynomial.IsRoot, hcp, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, mul_eq_zero, pow_eq_zero_iff']
  constructor
  · intro h
    have h1 := h (((k / (N : ℝ)) * ∑ j : Fin N, b j : ℝ) : ℂ) (Or.inl (sub_self _))
    rw [Complex.ofReal_re] at h1
    have h2 : (N : ℝ) * ((k / (N : ℝ)) * ∑ j : Fin N, b j) < 0 :=
      mul_neg_of_pos_of_neg hNpos h1
    have h3 : (N : ℝ) * ((k / (N : ℝ)) * ∑ j : Fin N, b j) = k * ∑ j : Fin N, b j := by
      rw [← mul_assoc, mul_div_cancel₀ _ hNpos.ne']
    linarith
  · intro hk μ hμ
    rcases hμ with hμ1 | ⟨hμ2, _⟩
    · have hμeq : μ = (((k / (N : ℝ)) * ∑ j : Fin N, b j : ℝ) : ℂ) := sub_eq_zero.mp hμ1
      rw [hμeq, Complex.ofReal_re, div_mul_eq_mul_div]
      exact div_neg_of_neg_of_pos hk hNpos
    · have hμeq : μ = -(pBar : ℂ) := eq_neg_of_add_eq_zero_left hμ2
      rw [hμeq, Complex.neg_re, Complex.ofReal_re]
      linarith

/-- Whenever `0 < N`, `0 < pBar`, and `∑ j, b j ≠ 0`, there exists a scalar feedback gain `k`
making `controlledMatrix pBar N b k` Hurwitz. -/
theorem exists_hurwitz_controlledMatrix {pBar : ℝ} (hp : 0 < pBar) {N : ℕ} (hN : 0 < N)
    {b : Fin N → ℝ} (hb : ∑ j : Fin N, b j ≠ 0) :
    ∃ k : ℝ, IsHurwitzMatrix (controlledMatrix pBar N b k) := by
  refine ⟨-(∑ j : Fin N, b j), (isHurwitzMatrix_controlledMatrix_iff hp hN b _).mpr ?_⟩
  have hsq : 0 < (∑ j : Fin N, b j) ^ 2 := sq_pos_of_ne_zero hb
  nlinarith

end SpectrumAndHurwitz

/-! ### 4. Non-controllability and stabilizability of `(A, B)` -/

section ControllabilityAndStabilizability

/-- Every power `consensusLaplacian pBar N ^ m *ᵥ b` lies in the two-dimensional subspace spanned
by `b` and the all-ones vector. -/
theorem consensusLaplacian_pow_mulVec_mem_span (pBar : ℝ) (N : ℕ) (b : Fin N → ℝ) (m : ℕ) :
    consensusLaplacian pBar N ^ m *ᵥ b ∈
      Submodule.span ℝ ({b, fun _ : Fin N ↦ (1 : ℝ)} : Set (Fin N → ℝ)) := by
  set S := Submodule.span ℝ ({b, fun _ : Fin N ↦ (1 : ℝ)} : Set (Fin N → ℝ))
  have hb_mem : b ∈ S := Submodule.subset_span (by simp)
  have h1_mem : (fun _ : Fin N ↦ (1 : ℝ)) ∈ S := Submodule.subset_span (by simp)
  have hAb_mem : consensusLaplacian pBar N *ᵥ b ∈ S := by
    have hAb : consensusLaplacian pBar N *ᵥ b =
        (-pBar) • b + ((pBar / (N : ℝ)) * ∑ j : Fin N, b j) • (fun _ : Fin N ↦ (1 : ℝ)) := by
      ext i
      rw [consensusLaplacian_mulVec_apply]
      simp
    rw [hAb]
    exact S.add_mem (S.smul_mem _ hb_mem) (S.smul_mem _ h1_mem)
  induction m with
  | zero =>
    simpa using hb_mem
  | succ m ihm =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rcases Submodule.mem_span_pair.mp ihm with ⟨c₁, c₂, hc⟩
    rw [← hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      consensusLaplacian_mulVec_one, smul_zero, add_zero]
    exact S.smul_mem _ hAb_mem

/-- For `3 ≤ N`, the controllable subspace spanned by `{A ^ m *ᵥ b | m : ℕ}` has dimension
strictly less than `N` (at most `2`), so `(A, B)` is never Kalman controllable. -/
theorem not_controllable_consensusLaplacian (pBar : ℝ) {N : ℕ} (hN : 3 ≤ N) (b : Fin N → ℝ) :
    Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun m : ℕ ↦ consensusLaplacian pBar N ^ m *ᵥ b)) < N := by
  let φ : (ℝ × ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun p ↦ p.1 • b + p.2 • (fun _ : Fin N ↦ (1 : ℝ))
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul, smul_add,
          smul_smul] }
  have hle :
      Submodule.span ℝ (Set.range fun m : ℕ ↦ consensusLaplacian pBar N ^ m *ᵥ b) ≤
        LinearMap.range φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    rcases Submodule.mem_span_pair.mp (consensusLaplacian_pow_mulVec_mem_span pBar N b m) with
      ⟨c₁, c₂, hc⟩
    exact ⟨(c₁, c₂), hc⟩
  have hfin : Module.finrank ℝ (LinearMap.range φ) ≤ 2 := by
    calc
      Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ (ℝ × ℝ) :=
        LinearMap.finrank_range_le φ
      _ = 2 := by simp
  exact lt_of_le_of_lt ((Submodule.finrank_mono hle).trans hfin) (by omega)

/-- For `0 < N` and `pBar ≠ 0`, the `(N + 1) × N` stacked matrix `Matrix.vecCons b A` has full
column rank `N` if and only if `∑ j, b j ≠ 0`. -/
theorem rank_consensusLaplacian_augmented_iff {pBar : ℝ} (hp : pBar ≠ 0) {N : ℕ} (hN : 0 < N)
    (b : Fin N → ℝ) :
    (Matrix.of (Matrix.vecCons b (consensusLaplacian pBar N))).rank = N ↔ ∑ j : Fin N, b j ≠ 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set M : Matrix (Fin N.succ) (Fin N) ℝ := Matrix.of (Matrix.vecCons b (consensusLaplacian pBar N))
  have hrk : M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = N := by
    simpa [Matrix.rank, Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hker_iff : LinearMap.ker M.mulVecLin = ⊥ ↔ ∑ j : Fin N, b j ≠ 0 := by
    constructor
    · intro hker hsum
      have hmem : (fun _ : Fin N ↦ (1 : ℝ)) ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker]
        ext k
        refine Fin.cases ?_ ?_ k
        · have htop0 : (M *ᵥ (fun _ : Fin N ↦ (1 : ℝ))) 0 = ∑ j : Fin N, b j * 1 := rfl
          rw [Matrix.mulVecLin_apply, htop0, Pi.zero_apply]
          simpa using hsum
        · intro i
          have hrow : (M *ᵥ (fun _ : Fin N ↦ (1 : ℝ))) i.succ =
              (consensusLaplacian pBar N *ᵥ (fun _ : Fin N ↦ (1 : ℝ))) i := rfl
          rw [Matrix.mulVecLin_apply, hrow, consensusLaplacian_mulVec_one, Pi.zero_apply,
            Pi.zero_apply]
      rw [hker, Submodule.mem_bot] at hmem
      have h0 := congrFun hmem ⟨0, hN⟩
      simp at h0
    · intro hsum
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      set c : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, x j
      have hx_const : ∀ i : Fin N, x i = c := by
        intro i
        have hi := congrFun hx i.succ
        have hrow : (M *ᵥ x) i.succ = (consensusLaplacian pBar N *ᵥ x) i := rfl
        rw [Matrix.mulVecLin_apply, hrow, consensusLaplacian_mulVec_apply, Pi.zero_apply] at hi
        have h1 : pBar * (x i - c) = 0 := by
          dsimp only [c]
          linear_combination -hi
        rcases mul_eq_zero.mp h1 with hp0 | hsub
        · exact absurd hp0 hp
        · exact sub_eq_zero.mp hsub
      have htop := congrFun hx 0
      have htop_row : (M *ᵥ x) 0 = ∑ j : Fin N, b j * x j := rfl
      rw [Matrix.mulVecLin_apply, htop_row, Pi.zero_apply] at htop
      have htop_c : c * ∑ j : Fin N, b j = 0 := by
        calc
          c * ∑ j : Fin N, b j = ∑ j : Fin N, b j * c := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin N, b j * x j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hx_const j]
          _ = 0 := htop
      have hc0 : c = 0 := (mul_eq_zero.mp htop_c).resolve_right hsum
      ext i
      rw [hx_const i, hc0, Pi.zero_apply]
  constructor
  · intro h
    have hker0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by omega
    exact hker_iff.mp (Submodule.finrank_eq_zero.mp hker0)
  · intro h
    have hker0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by
      rw [hker_iff.mpr h, finrank_bot]
    omega

/-- For `0 < N` and `0 < pBar`, the pair `(consensusLaplacian pBar N, inputMatrix N b)` is
stabilizable if and only if `∑ j, b j ≠ 0`. -/
theorem isStabilizablePair_consensusLaplacian_iff {pBar : ℝ} (hp : 0 < pBar) {N : ℕ}
    (hN : 0 < N) (b : Fin N → ℝ) :
    IsStabilizablePair (consensusLaplacian pBar N) (inputMatrix N b) ↔ ∑ j : Fin N, b j ≠ 0 := by
  constructor
  · rintro ⟨K, hK⟩ hsum
    set M : Matrix (Fin N) (Fin N) ℝ := consensusLaplacian pBar N + inputMatrix N b * K
    have hMT : Mᵀ *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
      have hB : (inputMatrix N b)ᵀ *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
        ext l
        simp [Matrix.mulVec_apply_eq_sum, hsum]
      ext j
      simp only [M, Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mulVec, Pi.add_apply,
        Pi.zero_apply, (isSymm_consensusLaplacian pBar N).eq, consensusLaplacian_mulVec_one,
        zero_add, ← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero]
    set Mℂ : Matrix (Fin N) (Fin N) ℂ := M.map Complex.ofReal
    have hMTℂ : (Matrix.scalar (Fin N) (0 : ℂ) - Mℂᵀ) *ᵥ (fun _ : Fin N ↦ (1 : ℂ)) = 0 := by
      ext j
      have hj : ∑ i : Fin N, M i j = 0 := by
        simpa [Matrix.mulVec_apply_eq_sum] using congrFun hMT j
      simp only [Mℂ, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, Matrix.map_apply, Matrix.mulVec_apply_eq_sum, ite_self,
        zero_sub, mul_one, Finset.sum_neg_distrib, Pi.zero_apply, neg_eq_zero]
      exact_mod_cast hj
    have hv_ne : (fun _ : Fin N ↦ (1 : ℂ)) ≠ 0 := by
      intro hv
      have h0 := congrFun hv ⟨0, hN⟩
      simp at h0
    have hdet : (Matrix.scalar (Fin N) (0 : ℂ) - Mℂᵀ).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv_ne, hMTℂ⟩
    have hroot : (Mℂ.charpoly).IsRoot 0 := by
      rw [Polynomial.IsRoot, ← Matrix.charpoly_transpose, Matrix.eval_charpoly, hdet]
    have hlt := hK 0 hroot
    simp at hlt
  · intro hsum
    rcases exists_hurwitz_controlledMatrix hp hN hsum with ⟨k, hk⟩
    exact ⟨feedbackMatrix N k, hk⟩

end ControllabilityAndStabilizability

/-! ### 5. Linear state feedback law and benchmark control regimes -/

section FeedbackAndBenchmarks

/-- For `0 < N`, any ℝ-linear feedback law `L` that depends on `x` solely through the mean state
`(1 / N) * ∑ j, x j` agrees on `x - consensusState N c` with `feedbackMatrix N (φ 1)`. -/
theorem mean_linear_feedback_eq {N : ℕ} (hN : 0 < N) (L : (Fin N → ℝ) →ₗ[ℝ] ℝ) (φ : ℝ → ℝ)
    (hL : ∀ x : Fin N → ℝ, L x = φ ((1 / (N : ℝ)) * ∑ j : Fin N, x j)) (c : ℝ)
    (x : Fin N → ℝ) :
    L (x - consensusState N c) =
      (feedbackMatrix N (φ 1) *ᵥ (x - consensusState N c)) 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hphi1 : φ 1 = L (fun _ : Fin N ↦ (1 : ℝ)) := by
    rw [hL]
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact (one_div_mul_cancel hN0).symm
  set m : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, (x j - c)
  have hm : (1 / (N : ℝ)) * ∑ j : Fin N, (x - consensusState N c) j = m := rfl
  have hm_const : (1 / (N : ℝ)) * ∑ _ : Fin N, m = m := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, one_div_mul_cancel hN0, one_mul]
  rw [hL, hm, ← hm_const, ← hL]
  have hconst_vec : (fun _ : Fin N ↦ m) = m • (fun _ : Fin N ↦ (1 : ℝ)) := by
    ext i
    simp
  rw [hconst_vec, map_smul, smul_eq_mul, ← hphi1, mul_comm,
    feedbackMatrix_mulVec_sub_consensusState hN, meanFeedback_eq_sum_sub hN]

/-- Algebraic closed-loop identity around `consensusState N c` under `feedbackMatrix N k`. -/
theorem linear_closed_loop_eq (pBar : ℝ) (N : ℕ) (b : Fin N → ℝ) (k c : ℝ) (x : Fin N → ℝ) :
    consensusLaplacian pBar N *ᵥ x +
      inputMatrix N b *ᵥ (feedbackMatrix N k *ᵥ (x - consensusState N c)) =
    consensusLaplacian pBar N *ᵥ consensusState N c +
      controlledMatrix pBar N b k *ᵥ (x - consensusState N c) := by
  rw [← consensusLaplacian_mulVec_sub_consensusState pBar N c x,
    consensusLaplacian_mulVec_consensusState, zero_add, controlledMatrix_def,
    Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- In the single-agent control case `b = Pi.single j 1`, the closed-loop characteristic polynomial
has simple eigenvalue `k / N` alongside `-pBar` of multiplicity `N - 1`. -/
theorem charpoly_controlledMatrix_single (pBar : ℝ) {N : ℕ} (hN : 0 < N) (j : Fin N) (k : ℝ) :
    (controlledMatrix pBar N (Pi.single j 1) k).charpoly =
      (Polynomial.X - Polynomial.C (k / (N : ℝ))) *
        (Polynomial.X + Polynomial.C pBar) ^ (N - 1) := by
  rw [charpoly_controlledMatrix pBar hN]
  simp

/-- In the single-agent control case `b = Pi.single j 1`, the feedback actuation affects only
agent `j`. -/
theorem inputMatrix_single_mulVec_feedback {N : ℕ} (hN : 0 < N) (j i : Fin N) (k c : ℝ)
    (x : Fin N → ℝ) :
    (inputMatrix N (Pi.single j 1) *ᵥ (feedbackMatrix N k *ᵥ (x - consensusState N c))) i =
      if i = j then meanFeedback N k c x else 0 := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    inputMatrix_apply, feedbackMatrix_mulVec_sub_consensusState hN, Pi.single_apply, ite_mul,
    one_mul, zero_mul]

/-- As `N → ∞`, the single-agent controlled eigenvalue `k / N` converges to `0`. -/
theorem tendsto_single_eigenvalue_zero (k : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ k / (N : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- In the uniform control case `b = fun _ ↦ 1`, the closed-loop characteristic polynomial has
simple eigenvalue `k` alongside `-pBar` of multiplicity `N - 1`. -/
theorem charpoly_controlledMatrix_ones (pBar : ℝ) {N : ℕ} (hN : 0 < N) (k : ℝ) :
    (controlledMatrix pBar N (fun _ ↦ 1) k).charpoly =
      (Polynomial.X - Polynomial.C k) * (Polynomial.X + Polynomial.C pBar) ^ (N - 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [charpoly_controlledMatrix pBar hN]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_mul_cancel₀ _ hN0]

/-- In the uniform control case `b = fun _ ↦ 1`, every agent receives `meanFeedback N k c x`. -/
theorem inputMatrix_ones_mulVec_feedback {N : ℕ} (hN : 0 < N) (i : Fin N) (k c : ℝ)
    (x : Fin N → ℝ) :
    (inputMatrix N (fun _ ↦ 1) *ᵥ (feedbackMatrix N k *ᵥ (x - consensusState N c))) i =
      meanFeedback N k c x := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    inputMatrix_apply, feedbackMatrix_mulVec_sub_consensusState hN, one_mul]

end FeedbackAndBenchmarks

end Papers.arxiv_2503_14113
