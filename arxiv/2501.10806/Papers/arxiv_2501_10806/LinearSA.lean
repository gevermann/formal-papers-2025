module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Nonexpansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806,
   https://arxiv.org/abs/2501.10806, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10806.MatrixBounds
public import Papers.arxiv_2501_10806.MainIter

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear Two-Time-Scale Stochastic Approximation

Finite-time `L²` convergence rates and almost-sure convergence for two-time-scale linear
stochastic approximation solving coupled linear
systems `A₁₁ x + A₁₂ y = b₁`, `A₂₁ x + A₂₂ y = b₂` with both multiplicative matrix noise and
additive vector noise.

## Main declarations

* `Papers.arxiv_2501_10806.schurComplement`, `Papers.arxiv_2501_10806.schurComplement_def`
* `Papers.arxiv_2501_10806.linearFastFixedPoint` (`linearFastFixedPoint_def`)
* `Papers.arxiv_2501_10806.IsLinearSASolution`
  (`isLinearSASolution_def`, `isLinearSASolution_iff`)
* `Papers.arxiv_2501_10806.isLinearSASolution_iff_schurComplement`
* `Papers.arxiv_2501_10806.IsLinearSANoise` (`isLinearSANoise_def`, `isLinearSANoise_iff`)
* `Papers.arxiv_2501_10806.linearSA_convergence`, `Papers.arxiv_2501_10806.corollary_linear`
* `Papers.arxiv_2501_10806.exists_nontrivial_linearSA_convergent`

## Source correspondence

All references are to `article_arXiv.tex`:

* `\label{system-linear}` (`lines 354–356`): `IsLinearSASolution`.
* `\label{iter-linear}` (`lines 358–363`): iteration recurrences in `linearSA_convergence` and
  `corollary_linear`.
* `\label{assu:linear}` (`lines 367–374`): `IsLinearSANoise` and hypotheses of
  `linearSA_convergence`, `corollary_linear`.
* `\label{coro:linear}` (`lines 376–379`) and Appendix D.2 (`lines 1159–1174`):
  `isLinearSASolution_iff_schurComplement`, `linearSA_convergence`, `corollary_linear`.

## Formalization Notes

* In `\label{assu:linear}` (part a, line 370), the source states that `-A₁₁` is negative definite
  and `-Δ` is nonzero negative semidefinite without requiring symmetry; as shown in
  `erratum_linear_nonsymmetric_psd_not_cocoercive` (`Errata.lean`), nonsymmetric matrices with
  `⟪Δ y, y⟫ ≥ 0` need not be cocoercive. We require `A₁₁.PosDef` and
  `(schurComplement A₁₁ A₁₂ A₂₁ A₂₂).PosSemidef` (which include Hermitian symmetry in Mathlib).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2501_10806

/-! ### 1. Canonical Linear System Definitions and Algebraic Equivalences -/

section LinearSystem

/-- Schur complement `Δ = A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂` of the `(1, 1)` block `A₁₁` in a `2 × 2`
block matrix `[[A₁₁, A₁₂], [A₂₁, A₂₂]]`. -/
@[expose] def schurComplement {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (A₁₁ : Matrix ι₁ ι₁ ℝ) (A₁₂ : Matrix ι₁ ι₂ ℝ) (A₂₁ : Matrix ι₂ ι₁ ℝ)
    (A₂₂ : Matrix ι₂ ι₂ ℝ) : Matrix ι₂ ι₂ ℝ :=
  A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂

/-- Definitional equality for `schurComplement`. -/
lemma schurComplement_def {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (A₁₁ : Matrix ι₁ ι₁ ℝ) (A₁₂ : Matrix ι₁ ι₂ ℝ) (A₂₁ : Matrix ι₂ ι₁ ℝ)
    (A₂₂ : Matrix ι₂ ι₂ ℝ) :
    schurComplement A₁₁ A₁₂ A₂₁ A₂₂ = A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂ := rfl

/-- Fast-time-scale equilibrium map `x*(y) = A₁₁⁻¹ (b₁ - A₁₂ y)` solving `A₁₁ x + A₁₂ y = b₁`. -/
@[expose] def linearFastFixedPoint {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (A₁₁ : Matrix ι₁ ι₁ ℝ) (A₁₂ : Matrix ι₁ ι₂ ℝ)
    (b₁ : EuclideanSpace ℝ ι₁) (y : EuclideanSpace ℝ ι₂) : EuclideanSpace ℝ ι₁ :=
  (Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap
    (b₁ - (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap y)

/-- Definitional equality for `linearFastFixedPoint`. -/
lemma linearFastFixedPoint_def {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (A₁₁ : Matrix ι₁ ι₁ ℝ) (A₁₂ : Matrix ι₁ ι₂ ℝ)
    (b₁ : EuclideanSpace ℝ ι₁) (y : EuclideanSpace ℝ ι₂) :
    linearFastFixedPoint A₁₁ A₁₂ b₁ y =
      (Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap
        (b₁ - (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap y) := rfl

/-- Solution predicate for the coupled linear system `A₁₁ x + A₁₂ y = b₁` and
`A₂₁ x + A₂₂ y = b₂`. -/
@[expose] def IsLinearSASolution {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (A₁₁ : Matrix ι₁ ι₁ ℝ) (A₁₂ : Matrix ι₁ ι₂ ℝ)
    (A₂₁ : Matrix ι₂ ι₁ ℝ) (A₂₂ : Matrix ι₂ ι₂ ℝ) (b₁ : EuclideanSpace ℝ ι₁)
    (b₂ : EuclideanSpace ℝ ι₂) (x : EuclideanSpace ℝ ι₁) (y : EuclideanSpace ℝ ι₂) : Prop :=
  (Matrix.toEuclideanLin A₁₁).toContinuousLinearMap x +
      (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap y = b₁ ∧
    (Matrix.toEuclideanLin A₂₁).toContinuousLinearMap x +
      (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap y = b₂

/-- Definitional equality for `IsLinearSASolution`. -/
lemma isLinearSASolution_def {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (A₁₁ : Matrix ι₁ ι₁ ℝ) (A₁₂ : Matrix ι₁ ι₂ ℝ)
    (A₂₁ : Matrix ι₂ ι₁ ℝ) (A₂₂ : Matrix ι₂ ι₂ ℝ) (b₁ : EuclideanSpace ℝ ι₁)
    (b₂ : EuclideanSpace ℝ ι₂) (x : EuclideanSpace ℝ ι₁) (y : EuclideanSpace ℝ ι₂) :
    IsLinearSASolution A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ x y =
      ((Matrix.toEuclideanLin A₁₁).toContinuousLinearMap x +
          (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap y = b₁ ∧
        (Matrix.toEuclideanLin A₂₁).toContinuousLinearMap x +
          (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap y = b₂) := rfl

/-- Characterization of `IsLinearSASolution`. -/
@[simp, grind =]
lemma isLinearSASolution_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A₁₁ : Matrix ι₁ ι₁ ℝ} {A₁₂ : Matrix ι₁ ι₂ ℝ}
    {A₂₁ : Matrix ι₂ ι₁ ℝ} {A₂₂ : Matrix ι₂ ι₂ ℝ} {b₁ : EuclideanSpace ℝ ι₁}
    {b₂ : EuclideanSpace ℝ ι₂} {x : EuclideanSpace ℝ ι₁} {y : EuclideanSpace ℝ ι₂} :
    IsLinearSASolution A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ x y ↔
      (Matrix.toEuclideanLin A₁₁).toContinuousLinearMap x +
          (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap y = b₁ ∧
        (Matrix.toEuclideanLin A₂₁).toContinuousLinearMap x +
          (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap y = b₂ := Iff.rfl

private lemma toEuclideanCLM_eq_toContinuousLinearMap {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A = (Matrix.toEuclideanLin A).toContinuousLinearMap := by
  ext x; rw [Matrix.toEuclideanCLM_apply]; rfl

private lemma toEuclideanLin_mul_apply {ι κ μ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (A : Matrix κ ι ℝ) (B : Matrix ι μ ℝ) (x : EuclideanSpace ℝ μ) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i; change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i; rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_sub_apply {ι κ : Type*}
    [Fintype ι] [DecidableEq ι]
    (A B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (A - B) x = Matrix.toEuclideanLin A x - Matrix.toEuclideanLin B x := by
  ext i; change ((A - B) *ᵥ x.ofLp) i = (A *ᵥ x.ofLp - B *ᵥ x.ofLp) i; rw [Matrix.sub_mulVec]

private lemma schurComplement_residual_eq {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A₁₁ : Matrix ι₁ ι₁ ℝ) (A₁₂ : Matrix ι₁ ι₂ ℝ)
    (A₂₁ : Matrix ι₂ ι₁ ℝ) (A₂₂ : Matrix ι₂ ι₂ ℝ)
    (b₁ : EuclideanSpace ℝ ι₁) (b₂ : EuclideanSpace ℝ ι₂) (y : EuclideanSpace ℝ ι₂) :
    (Matrix.toEuclideanLin A₂₁).toContinuousLinearMap (linearFastFixedPoint A₁₁ A₁₂ b₁ y) +
        (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap y - b₂ =
      (Matrix.toEuclideanLin (schurComplement A₁₁ A₁₂ A₂₁ A₂₂)).toContinuousLinearMap y +
        ((Matrix.toEuclideanLin A₂₁).toContinuousLinearMap
          ((Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap b₁) - b₂) := by
  rw [linearFastFixedPoint_def, schurComplement_def, map_sub, map_sub]
  simp only [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_sub_apply,
    toEuclideanLin_mul_apply]
  abel

/-- Under `hA₁₁ : A₁₁.PosDef`, `(x, y)` solves `A₁₁ x + A₁₂ y = b₁`, `A₂₁ x + A₂₂ y = b₂` if and
only if `x = linearFastFixedPoint A₁₁ A₁₂ b₁ y` and
`Δ y + (A₂₁ (A₁₁⁻¹ b₁) - b₂) = 0`, where `Δ = schurComplement A₁₁ A₁₂ A₂₁ A₂₂`. -/
theorem isLinearSASolution_iff_schurComplement {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A₁₁ : Matrix ι₁ ι₁ ℝ} (hA₁₁ : A₁₁.PosDef)
    (A₁₂ : Matrix ι₁ ι₂ ℝ) (A₂₁ : Matrix ι₂ ι₁ ℝ) (A₂₂ : Matrix ι₂ ι₂ ℝ)
    (b₁ : EuclideanSpace ℝ ι₁) (b₂ : EuclideanSpace ℝ ι₂)
    (x : EuclideanSpace ℝ ι₁) (y : EuclideanSpace ℝ ι₂) :
    IsLinearSASolution A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ x y ↔
      x = linearFastFixedPoint A₁₁ A₁₂ b₁ y ∧
        (Matrix.toEuclideanLin (schurComplement A₁₁ A₁₂ A₂₁ A₂₂)).toContinuousLinearMap y +
          ((Matrix.toEuclideanLin A₂₁).toContinuousLinearMap
             ((Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap b₁) - b₂) = 0 := by
  obtain ⟨_, _, _, _, _, _, _, hinv_mul, _, hCLM_inv⟩ := exists_spectral_bounds_of_posDef hA₁₁
  have hCLM_right : ∀ v : EuclideanSpace ℝ ι₁,
      (Matrix.toEuclideanLin A₁₁).toContinuousLinearMap
        ((Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap v) = v := fun v ↦ by
    simpa only [toEuclideanCLM_eq_toContinuousLinearMap] using hCLM_inv v
  have hCLM_left : ∀ u : EuclideanSpace ℝ ι₁,
      (Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap
        ((Matrix.toEuclideanLin A₁₁).toContinuousLinearMap u) = u := fun u ↦ by
    simp only [LinearMap.coe_toContinuousLinearMap', ← toEuclideanLin_mul_apply, hinv_mul]
    ext i; simp [Matrix.toEuclideanLin]
  rw [isLinearSASolution_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hx_eq, hΔ⟩ ↦ ?_⟩
  · have hx_eq : x = linearFastFixedPoint A₁₁ A₁₂ b₁ y := by
      rw [linearFastFixedPoint_def, ← h1, add_sub_cancel_right, hCLM_left]
    refine ⟨hx_eq, ?_⟩
    rw [← schurComplement_residual_eq, ← hx_eq, h2, sub_self]
  · refine ⟨by rw [hx_eq, linearFastFixedPoint_def, hCLM_right, sub_add_cancel], ?_⟩
    have hres := schurComplement_residual_eq A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ y
    rw [← hx_eq, hΔ] at hres; exact sub_eq_zero.mp hres

end LinearSystem

/-! ### 2. Multiplicative and Additive Martingale-Difference Noise Propagation -/

section NoisePropagation

/-- Unbiasedness and bounded conditional operator-norm variance (`\label{assu:linear}` part c)
for the noisy matrix/vector estimates around `(A₁₁, A₁₂, A₂₁, A₂₂, b₁, b₂)`. -/
@[expose] def IsLinearSANoise {Ω ι₁ ι₂ : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A₁₁ : Matrix ι₁ ι₁ ℝ) (A₁₂ : Matrix ι₁ ι₂ ℝ)
    (A₂₁ : Matrix ι₂ ι₁ ℝ) (A₂₂ : Matrix ι₂ ι₂ ℝ)
    (b₁ : EuclideanSpace ℝ ι₁) (b₂ : EuclideanSpace ℝ ι₂)
    (Ã₁₁ : ℕ → Ω → Matrix ι₁ ι₁ ℝ) (Ã₁₂ : ℕ → Ω → Matrix ι₁ ι₂ ℝ)
    (Ã₂₁ : ℕ → Ω → Matrix ι₂ ι₁ ℝ) (Ã₂₂ : ℕ → Ω → Matrix ι₂ ι₂ ℝ)
    (bNoisy₁ : ℕ → Ω → EuclideanSpace ℝ ι₁) (bNoisy₂ : ℕ → Ω → EuclideanSpace ℝ ι₂)
    (c₃ : ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop :=
  IsMartingaleDifference
      (fun k ω ↦ (Matrix.toEuclideanLin (Ã₁₁ k ω - A₁₁)).toContinuousLinearMap) ℱ P ∧
    IsMartingaleDifference
      (fun k ω ↦ (Matrix.toEuclideanLin (Ã₁₂ k ω - A₁₂)).toContinuousLinearMap) ℱ P ∧
    IsMartingaleDifference
      (fun k ω ↦ (Matrix.toEuclideanLin (Ã₂₁ k ω - A₂₁)).toContinuousLinearMap) ℱ P ∧
    IsMartingaleDifference
      (fun k ω ↦ (Matrix.toEuclideanLin (Ã₂₂ k ω - A₂₂)).toContinuousLinearMap) ℱ P ∧
    IsMartingaleDifference (fun k ω ↦ bNoisy₁ k ω - b₁) ℱ P ∧
    IsMartingaleDifference (fun k ω ↦ bNoisy₂ k ω - b₂) ℱ P ∧
    (∀ k, MemLp (fun ω ↦ (Matrix.toEuclideanLin (Ã₁₁ k ω - A₁₁)).toContinuousLinearMap) 2 P) ∧
    (∀ k, MemLp (fun ω ↦ (Matrix.toEuclideanLin (Ã₁₂ k ω - A₁₂)).toContinuousLinearMap) 2 P) ∧
    (∀ k, MemLp (fun ω ↦ (Matrix.toEuclideanLin (Ã₂₁ k ω - A₂₁)).toContinuousLinearMap) 2 P) ∧
    (∀ k, MemLp (fun ω ↦ (Matrix.toEuclideanLin (Ã₂₂ k ω - A₂₂)).toContinuousLinearMap) 2 P) ∧
    (∀ k, MemLp (fun ω ↦ bNoisy₁ k ω - b₁) 2 P) ∧
    (∀ k, MemLp (fun ω ↦ bNoisy₂ k ω - b₂) 2 P) ∧
    (∀ k, P[fun ω ↦
      ‖(Matrix.toEuclideanLin (Ã₁₁ k ω - A₁₁)).toContinuousLinearMap‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃) ∧
    (∀ k, P[fun ω ↦
      ‖(Matrix.toEuclideanLin (Ã₁₂ k ω - A₁₂)).toContinuousLinearMap‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃) ∧
    (∀ k, P[fun ω ↦
      ‖(Matrix.toEuclideanLin (Ã₂₁ k ω - A₂₁)).toContinuousLinearMap‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃) ∧
    (∀ k, P[fun ω ↦
      ‖(Matrix.toEuclideanLin (Ã₂₂ k ω - A₂₂)).toContinuousLinearMap‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃) ∧
    (∀ k, P[fun ω ↦ ‖bNoisy₁ k ω - b₁‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃) ∧
    (∀ k, P[fun ω ↦ ‖bNoisy₂ k ω - b₂‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃)

/-- Definitional equality for `IsLinearSANoise`. -/
lemma isLinearSANoise_def {Ω ι₁ ι₂ : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A₁₁ : Matrix ι₁ ι₁ ℝ) (A₁₂ : Matrix ι₁ ι₂ ℝ)
    (A₂₁ : Matrix ι₂ ι₁ ℝ) (A₂₂ : Matrix ι₂ ι₂ ℝ)
    (b₁ : EuclideanSpace ℝ ι₁) (b₂ : EuclideanSpace ℝ ι₂)
    (Ã₁₁ : ℕ → Ω → Matrix ι₁ ι₁ ℝ) (Ã₁₂ : ℕ → Ω → Matrix ι₁ ι₂ ℝ)
    (Ã₂₁ : ℕ → Ω → Matrix ι₂ ι₁ ℝ) (Ã₂₂ : ℕ → Ω → Matrix ι₂ ι₂ ℝ)
    (bNoisy₁ : ℕ → Ω → EuclideanSpace ℝ ι₁) (bNoisy₂ : ℕ → Ω → EuclideanSpace ℝ ι₂)
    (c₃ : ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    IsLinearSANoise A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ Ã₁₁ Ã₁₂ Ã₂₁ Ã₂₂ bNoisy₁ bNoisy₂ c₃ ℱ P =
      (IsMartingaleDifference
          (fun k ω ↦ (Matrix.toEuclideanLin (Ã₁₁ k ω - A₁₁)).toContinuousLinearMap) ℱ P ∧
        IsMartingaleDifference
          (fun k ω ↦ (Matrix.toEuclideanLin (Ã₁₂ k ω - A₁₂)).toContinuousLinearMap) ℱ P ∧
        IsMartingaleDifference
          (fun k ω ↦ (Matrix.toEuclideanLin (Ã₂₁ k ω - A₂₁)).toContinuousLinearMap) ℱ P ∧
        IsMartingaleDifference
          (fun k ω ↦ (Matrix.toEuclideanLin (Ã₂₂ k ω - A₂₂)).toContinuousLinearMap) ℱ P ∧
        IsMartingaleDifference (fun k ω ↦ bNoisy₁ k ω - b₁) ℱ P ∧
        IsMartingaleDifference (fun k ω ↦ bNoisy₂ k ω - b₂) ℱ P ∧
        (∀ k, MemLp (fun ω ↦ (Matrix.toEuclideanLin (Ã₁₁ k ω - A₁₁)).toContinuousLinearMap) 2 P) ∧
        (∀ k, MemLp (fun ω ↦ (Matrix.toEuclideanLin (Ã₁₂ k ω - A₁₂)).toContinuousLinearMap) 2 P) ∧
        (∀ k, MemLp (fun ω ↦ (Matrix.toEuclideanLin (Ã₂₁ k ω - A₂₁)).toContinuousLinearMap) 2 P) ∧
        (∀ k, MemLp (fun ω ↦ (Matrix.toEuclideanLin (Ã₂₂ k ω - A₂₂)).toContinuousLinearMap) 2 P) ∧
        (∀ k, MemLp (fun ω ↦ bNoisy₁ k ω - b₁) 2 P) ∧
        (∀ k, MemLp (fun ω ↦ bNoisy₂ k ω - b₂) 2 P) ∧
        (∀ k, P[fun ω ↦
          ‖(Matrix.toEuclideanLin (Ã₁₁ k ω - A₁₁)).toContinuousLinearMap‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ c₃) ∧
        (∀ k, P[fun ω ↦
          ‖(Matrix.toEuclideanLin (Ã₁₂ k ω - A₁₂)).toContinuousLinearMap‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ c₃) ∧
        (∀ k, P[fun ω ↦
          ‖(Matrix.toEuclideanLin (Ã₂₁ k ω - A₂₁)).toContinuousLinearMap‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ c₃) ∧
        (∀ k, P[fun ω ↦
          ‖(Matrix.toEuclideanLin (Ã₂₂ k ω - A₂₂)).toContinuousLinearMap‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ c₃) ∧
        (∀ k, P[fun ω ↦ ‖bNoisy₁ k ω - b₁‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃) ∧
        (∀ k, P[fun ω ↦ ‖bNoisy₂ k ω - b₂‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃)) := rfl

/-- Characterization of `IsLinearSANoise`. -/
@[simp, grind =]
lemma isLinearSANoise_iff {Ω ι₁ ι₂ : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A₁₁ : Matrix ι₁ ι₁ ℝ} {A₁₂ : Matrix ι₁ ι₂ ℝ}
    {A₂₁ : Matrix ι₂ ι₁ ℝ} {A₂₂ : Matrix ι₂ ι₂ ℝ}
    {b₁ : EuclideanSpace ℝ ι₁} {b₂ : EuclideanSpace ℝ ι₂}
    {Ã₁₁ : ℕ → Ω → Matrix ι₁ ι₁ ℝ} {Ã₁₂ : ℕ → Ω → Matrix ι₁ ι₂ ℝ}
    {Ã₂₁ : ℕ → Ω → Matrix ι₂ ι₁ ℝ} {Ã₂₂ : ℕ → Ω → Matrix ι₂ ι₂ ℝ}
    {bNoisy₁ : ℕ → Ω → EuclideanSpace ℝ ι₁} {bNoisy₂ : ℕ → Ω → EuclideanSpace ℝ ι₂}
    {c₃ : ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} :
    IsLinearSANoise A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ Ã₁₁ Ã₁₂ Ã₂₁ Ã₂₂ bNoisy₁ bNoisy₂ c₃ ℱ P ↔
      IsMartingaleDifference
          (fun k ω ↦ (Matrix.toEuclideanLin (Ã₁₁ k ω - A₁₁)).toContinuousLinearMap) ℱ P ∧
        IsMartingaleDifference
          (fun k ω ↦ (Matrix.toEuclideanLin (Ã₁₂ k ω - A₁₂)).toContinuousLinearMap) ℱ P ∧
        IsMartingaleDifference
          (fun k ω ↦ (Matrix.toEuclideanLin (Ã₂₁ k ω - A₂₁)).toContinuousLinearMap) ℱ P ∧
        IsMartingaleDifference
          (fun k ω ↦ (Matrix.toEuclideanLin (Ã₂₂ k ω - A₂₂)).toContinuousLinearMap) ℱ P ∧
        IsMartingaleDifference (fun k ω ↦ bNoisy₁ k ω - b₁) ℱ P ∧
        IsMartingaleDifference (fun k ω ↦ bNoisy₂ k ω - b₂) ℱ P ∧
        (∀ k, MemLp (fun ω ↦ (Matrix.toEuclideanLin (Ã₁₁ k ω - A₁₁)).toContinuousLinearMap) 2 P) ∧
        (∀ k, MemLp (fun ω ↦ (Matrix.toEuclideanLin (Ã₁₂ k ω - A₁₂)).toContinuousLinearMap) 2 P) ∧
        (∀ k, MemLp (fun ω ↦ (Matrix.toEuclideanLin (Ã₂₁ k ω - A₂₁)).toContinuousLinearMap) 2 P) ∧
        (∀ k, MemLp (fun ω ↦ (Matrix.toEuclideanLin (Ã₂₂ k ω - A₂₂)).toContinuousLinearMap) 2 P) ∧
        (∀ k, MemLp (fun ω ↦ bNoisy₁ k ω - b₁) 2 P) ∧
        (∀ k, MemLp (fun ω ↦ bNoisy₂ k ω - b₂) 2 P) ∧
        (∀ k, P[fun ω ↦
          ‖(Matrix.toEuclideanLin (Ã₁₁ k ω - A₁₁)).toContinuousLinearMap‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ c₃) ∧
        (∀ k, P[fun ω ↦
          ‖(Matrix.toEuclideanLin (Ã₁₂ k ω - A₁₂)).toContinuousLinearMap‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ c₃) ∧
        (∀ k, P[fun ω ↦
          ‖(Matrix.toEuclideanLin (Ã₂₁ k ω - A₂₁)).toContinuousLinearMap‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ c₃) ∧
        (∀ k, P[fun ω ↦
          ‖(Matrix.toEuclideanLin (Ã₂₂ k ω - A₂₂)).toContinuousLinearMap‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ c₃) ∧
        (∀ k, P[fun ω ↦ ‖bNoisy₁ k ω - b₁‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃) ∧
        (∀ k, P[fun ω ↦ ‖bNoisy₂ k ω - b₂‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃) := Iff.rfl

private lemma continuous_ofLp_apply {ι : Type*} (j : ι) :
    Continuous (fun v : EuclideanSpace ℝ ι ↦ v.ofLp j) :=
  PiLp.continuous_apply 2 (fun _ ↦ ℝ) j

private lemma clm_apply_eq_sum_single {ι_a ι_b : Type*} [Fintype ι_a] [DecidableEq ι_a]
    (T : EuclideanSpace ℝ ι_a →L[ℝ] EuclideanSpace ℝ ι_b) (v : EuclideanSpace ℝ ι_a) :
    T v = ∑ j : ι_a, v.ofLp j • (T (PiLp.single 2 j (1 : ℝ)) : EuclideanSpace ℝ ι_b) := by
  have hv : v = ∑ j : ι_a, v.ofLp j • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ ι_a) := by
    ext i; change v.ofLp i = (∑ j : ι_a, v.ofLp j • PiLp.single 2 j (1 : ℝ)).ofLp i
    rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
  conv_lhs => rw [hv, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul T (v.ofLp j) _

private lemma memLp_and_condExp_clm_apply {Ω ι_a ι_b : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι_a] [Fintype ι_b]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {D : Ω → (EuclideanSpace ℝ ι_a →L[ℝ] EuclideanSpace ℝ ι_b)} {k : ℕ} {c₃ : ℝ}
    (hD_meas : StronglyMeasurable[ℱ (k + 1)] D) (hD_L2 : MemLp D 2 P)
    (hD_ce : P[D | ℱ k] =ᵐ[P] 0) (hD_var : P[fun ω ↦ ‖D ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃)
    {X : Ω → EuclideanSpace ℝ ι_a}
    (hX_meas : StronglyMeasurable[ℱ k] X) (hX_L2 : MemLp X 2 P) :
    StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ D ω (X ω)) ∧ MemLp (fun ω ↦ D ω (X ω)) 2 P ∧
      P[fun ω ↦ D ω (X ω) | ℱ k] =ᵐ[P] 0 ∧
      P[fun ω ↦ ‖D ω (X ω)‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ c₃ * ‖X ω‖ ^ 2 := by
  classical
  obtain ⟨_, hc₃_nn0⟩ := ((condExp_nonneg (ae_of_all P fun _ ↦ sq_nonneg _)).trans hD_var).exists
  have hc₃_nn : 0 ≤ c₃ := by simpa using hc₃_nn0
  have hX_meas1 : StronglyMeasurable[ℱ (k + 1)] X := hX_meas.mono (ℱ.mono (Nat.le_succ k))
  let ev : ι_a → (EuclideanSpace ℝ ι_a →L[ℝ] EuclideanSpace ℝ ι_b) →L[ℝ] EuclideanSpace ℝ ι_b :=
    fun j ↦ ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι_b) (PiLp.single 2 j (1 : ℝ))
  have hsum_eq : (fun ω ↦ D ω (X ω)) = fun ω ↦ ∑ j : ι_a, (X ω).ofLp j • ev j (D ω) :=
    funext fun ω ↦ clm_apply_eq_sum_single (D ω) (X ω)
  have hDX_meas : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ D ω (X ω)) := by
    rw [hsum_eq]; exact stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((continuous_ofLp_apply j).comp_stronglyMeasurable hX_meas1).smul
        ((ev j).continuous.comp_stronglyMeasurable hD_meas)
  have hDX_aesm : AEStronglyMeasurable (fun ω ↦ D ω (X ω)) P :=
    (hDX_meas.mono (ℱ.le (k + 1))).aestronglyMeasurable
  have hD_sq_int : Integrable (fun ω ↦ ‖D ω‖ ^ 2) P := hD_L2.integrable_norm_pow (by norm_num)
  have hX_sq_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := hX_L2.integrable_norm_pow (by norm_num)
  have hX_sq_meas : StronglyMeasurable[ℱ k] (fun ω ↦ ‖X ω‖ ^ 2) :=
    (continuous_norm.pow 2).comp_stronglyMeasurable hX_meas
  let v : ℕ → Ω → ℝ := fun n ω ↦ min (‖X ω‖ ^ 2) (n : ℝ)
  have hv_meas : ∀ n : ℕ, StronglyMeasurable[ℱ k] (v n) := fun n ↦
    (continuous_id.min continuous_const).comp_stronglyMeasurable hX_sq_meas
  have hv_nn : ∀ n ω, 0 ≤ v n ω := fun n ω ↦ le_min (sq_nonneg _) (Nat.cast_nonneg n)
  have hvD_int : ∀ n : ℕ, Integrable (fun ω ↦ v n ω * ‖D ω‖ ^ 2) P := fun n ↦ by
    simpa only [mul_comm] using hD_sq_int.bdd_mul ((hv_meas n).mono (ℱ.le k)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (hv_nn n ω)]; exact min_le_right _ _)
  have hvD_ce : ∀ n : ℕ,
      P[fun ω ↦ v n ω * ‖D ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ c₃ * ‖X ω‖ ^ 2 := fun n ↦ by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hv_meas n) (hvD_int n) hD_sq_int,
      hD_var] with ω hpull hvar_ω
    have hpull' : P[fun ω' ↦ v n ω' * ‖D ω'‖ ^ 2 | ℱ k] ω =
        v n ω * P[fun ω' ↦ ‖D ω'‖ ^ 2 | ℱ k] ω := hpull
    rw [hpull']; exact (mul_le_mul_of_nonneg_left hvar_ω (hv_nn n ω)).trans
      (by nlinarith [hc₃_nn, min_le_left (‖X ω‖ ^ 2) (n : ℝ)])
  have hv_lim : ∀ ω, Tendsto (fun n : ℕ ↦ v n ω * ‖D ω‖ ^ 2) atTop
      (𝓝 (‖X ω‖ ^ 2 * ‖D ω‖ ^ 2)) := fun ω ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (‖X ω‖ ^ 2)
    exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
      simp only [v, min_eq_left (hN.trans (Nat.cast_le.mpr hn))]
  have hXD_sq_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2 * ‖D ω‖ ^ 2) P := by
    refine ⟨(hX_sq_meas.mono (ℱ.le k)).aestronglyMeasurable.mul
      ((continuous_norm.pow 2).comp_aestronglyMeasurable hD_L2.aestronglyMeasurable), ?_⟩
    rw [HasFiniteIntegral]
    let f_sup : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (v n ω * ‖D ω‖ ^ 2)
    have hf_meas : ∀ n : ℕ, Measurable (f_sup n) := fun n ↦
      (((hv_meas n).mono (ℱ.le k)).measurable.mul
        (((hD_meas.mono (ℱ.le (k + 1))).norm.measurable).pow_const 2)).ennreal_ofReal
    have hf_mono : Monotone f_sup := fun _ _ hmn ω ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min_left _ (Nat.cast_le.mpr hmn)) (sq_nonneg _))
    have hcongr : ∀ ω, ‖‖X ω‖ ^ 2 * ‖D ω‖ ^ 2‖ₑ = ⨆ n : ℕ, f_sup n ω := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      obtain ⟨N, hN⟩ := exists_nat_ge (‖X ω‖ ^ 2)
      have hev : f_sup N ω = ENNReal.ofReal (‖X ω‖ ^ 2 * ‖D ω‖ ^ 2) := by
        simp only [f_sup, v, min_eq_left hN]
      exact le_antisymm (hev ▸ le_iSup (fun n ↦ f_sup n ω) N)
        (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    rw [lintegral_congr hcongr, lintegral_iSup hf_meas hf_mono]
    refine iSup_lt_iff.mpr
      ⟨ENNReal.ofReal (c₃ * ∫ ω, ‖X ω‖ ^ 2 ∂P), ENNReal.ofReal_lt_top, fun n ↦ ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal (hvD_int n)
      (ae_of_all P fun ω ↦ mul_nonneg (hv_nn n ω) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_; rw [← integral_condExp (ℱ.le k)]
    exact (integral_mono_ae integrable_condExp (hX_sq_int.const_mul c₃) (hvD_ce n)).trans_eq
      (integral_const_mul c₃ _)
  have hDX_sq_le : ∀ ω, ‖D ω (X ω)‖ ^ 2 ≤ ‖X ω‖ ^ 2 * ‖D ω‖ ^ 2 := fun ω ↦ by
    nlinarith [(D ω).le_opNorm (X ω), norm_nonneg (D ω (X ω)), norm_nonneg (D ω), norm_nonneg (X ω)]
  have hDX_L2 : MemLp (fun ω ↦ D ω (X ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm hDX_aesm).mpr <| hXD_sq_int.mono' (hDX_aesm.norm.pow 2)
      (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hDX_sq_le ω)
  have hterm_int : ∀ j : ι_a, Integrable (fun ω ↦ (X ω).ofLp j • ev j (D ω)) P := fun j ↦ by
    refine (hX_sq_int.add hD_sq_int).mono'
      (((continuous_ofLp_apply j).comp_aestronglyMeasurable hX_L2.aestronglyMeasurable).smul
        ((ev j).continuous.comp_aestronglyMeasurable hD_L2.aestronglyMeasurable))
      (ae_of_all P fun ω ↦ ?_)
    have hev_le : ‖ev j (D ω)‖ ≤ ‖D ω‖ := ((D ω).le_opNorm _).trans_eq
      (by rw [PiLp.norm_single, norm_one, mul_one])
    have hle : ‖(X ω).ofLp j • ev j (D ω)‖ ≤ ‖X ω‖ * ‖D ω‖ := by
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le (X ω) j) hev_le (norm_nonneg _) (norm_nonneg _)
    simp only [Pi.add_apply]
    nlinarith [hle, sq_nonneg (‖X ω‖ - ‖D ω‖), mul_nonneg (norm_nonneg (X ω)) (norm_nonneg (D ω))]
  have hDX_ce : P[fun ω ↦ D ω (X ω) | ℱ k] =ᵐ[P] 0 := by
    rw [hsum_eq]
    suffices hsum_ic : ∀ s : Finset ι_a,
        Integrable (fun ω ↦ ∑ j ∈ s, (X ω).ofLp j • ev j (D ω)) P ∧
          P[fun ω ↦ ∑ j ∈ s, (X ω).ofLp j • ev j (D ω) | ℱ k] =ᵐ[P] 0 from
      (hsum_ic Finset.univ).2
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]; exact ⟨integrable_zero _ _ _, by
        change P[(0 : Ω → EuclideanSpace ℝ ι_b) | ℱ k] =ᵐ[P] 0; rw [condExp_zero]⟩
    | insert a s ha ih =>
      have happly_ce : P[fun ω ↦ ev a (D ω) | ℱ k] =ᵐ[P] 0 := by
        filter_upwards [(ev a).comp_condExp_comm (hD_L2.integrable one_le_two), hD_ce] with ω h1 h2
        have h1' : ev a (P[D | ℱ k] ω) = P[fun ω' ↦ ev a (D ω') | ℱ k] ω := h1
        simp only [← h1', h2, Pi.zero_apply, map_zero]
      rw [show (fun ω ↦ ∑ j ∈ insert a s, (X ω).ofLp j • ev j (D ω)) =
          (fun ω ↦ (X ω).ofLp a • ev a (D ω)) + fun ω ↦ ∑ j ∈ s, (X ω).ofLp j • ev j (D ω) from
        funext fun _ ↦ Finset.sum_insert ha]
      refine ⟨(hterm_int a).add ih.1, ?_⟩
      filter_upwards [condExp_add (hterm_int a) ih.1 (ℱ k), ih.2,
        condExp_smul_of_aestronglyMeasurable_left
          ((continuous_ofLp_apply a).comp_stronglyMeasurable hX_meas).aestronglyMeasurable
          (hterm_int a) ((ev a).integrable_comp (hD_L2.integrable one_le_two)), happly_ce]
        with ω hadd hih hsmul h0
      have hsmul' : P[fun ω' ↦ (X ω').ofLp a • ev a (D ω') | ℱ k] ω =
          (X ω).ofLp a • P[fun ω' ↦ ev a (D ω') | ℱ k] ω := hsmul
      rw [hadd, Pi.add_apply, hsmul', hih, h0]; simp
  have hXD_ce : P[fun ω ↦ ‖X ω‖ ^ 2 * ‖D ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ c₃ * ‖X ω‖ ^ 2 := by
    let g : Ω → ℝ := fun ω ↦ P[fun ω' ↦ ‖X ω'‖ ^ 2 * ‖D ω'‖ ^ 2 | ℱ k] ω - c₃ * ‖X ω‖ ^ 2
    let s : Set Ω := {ω | 0 < g ω}
    have hs : MeasurableSet[ℱ k] s :=
      (stronglyMeasurable_condExp.sub (hX_sq_meas.const_mul c₃)).measurable measurableSet_Ioi
    have hset_le : ∫ ω in s, g ω ∂P ≤ 0 := by
      rw [integral_sub integrable_condExp.integrableOn (hX_sq_int.const_mul c₃).integrableOn,
        setIntegral_condExp (ℱ.le k) hXD_sq_int hs]
      have hlim : Tendsto (fun n : ℕ ↦ ∫ ω in s, v n ω * ‖D ω‖ ^ 2 ∂P) atTop
          (𝓝 (∫ ω in s, ‖X ω‖ ^ 2 * ‖D ω‖ ^ 2 ∂P)) :=
        tendsto_integral_of_dominated_convergence (fun ω ↦ ‖X ω‖ ^ 2 * ‖D ω‖ ^ 2)
          (fun n ↦ (((hv_meas n).mono (ℱ.le k)).aestronglyMeasurable.mul
            ((continuous_norm.pow 2).comp_aestronglyMeasurable
              hD_L2.aestronglyMeasurable)).restrict)
          hXD_sq_int.integrableOn
          (fun n ↦ ae_of_all (P.restrict s) fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hv_nn n ω) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (ae_of_all (P.restrict s) hv_lim)
      have hlim_le : ∫ ω in s, ‖X ω‖ ^ 2 * ‖D ω‖ ^ 2 ∂P ≤ ∫ ω in s, c₃ * ‖X ω‖ ^ 2 ∂P :=
        le_of_tendsto' hlim fun n ↦ by
          rw [← setIntegral_condExp (ℱ.le k) (hvD_int n) hs]
          exact setIntegral_mono_ae_restrict integrable_condExp.integrableOn
            (hX_sq_int.const_mul c₃).integrableOn (ae_restrict_of_ae (hvD_ce n))
      linarith
    have hg_int : Integrable g P := integrable_condExp.sub (hX_sq_int.const_mul c₃)
    have hind_nn : 0 ≤ s.indicator g := fun ω ↦ by
      rw [Pi.zero_apply]; by_cases hω : ω ∈ s
      · rw [Set.indicator_of_mem hω]; exact le_of_lt hω
      · rw [Set.indicator_of_notMem hω]
    have hind0 : s.indicator g =ᵐ[P] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg hind_nn (hg_int.indicator (ℱ.le k s hs)),
        integral_indicator (ℱ.le k s hs)]
      exact le_antisymm hset_le (setIntegral_nonneg (ℱ.le k s hs) fun ω hω ↦ le_of_lt hω)
    filter_upwards [hind0] with ω hω
    by_contra hlt; push Not at hlt
    have hmem : ω ∈ s := sub_pos.mpr hlt
    rw [Pi.zero_apply, Set.indicator_of_mem hmem] at hω; linarith [show 0 < g ω from hmem]
  exact ⟨hDX_meas, hDX_L2, hDX_ce,
    (condExp_mono (m := ℱ k) (hDX_L2.integrable_norm_pow (by norm_num)) hXD_sq_int
      (ae_of_all P hDX_sq_le)).trans hXD_ce⟩

private lemma linear_noise_block_properties {Ω ι_a ι_b ι_c : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι_a] [Fintype ι_b] [Fintype ι_c]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {D₁ : Ω → (EuclideanSpace ℝ ι_a →L[ℝ] EuclideanSpace ℝ ι_c)}
    {D₂ : Ω → (EuclideanSpace ℝ ι_b →L[ℝ] EuclideanSpace ℝ ι_c)}
    {e : Ω → EuclideanSpace ℝ ι_c} {k : ℕ} {c₃ : ℝ}
    (hD₁_meas : StronglyMeasurable[ℱ (k + 1)] D₁) (hD₁_L2 : MemLp D₁ 2 P)
    (hD₁_ce : P[D₁ | ℱ k] =ᵐ[P] 0)
    (hD₁_var : P[fun ω ↦ ‖D₁ ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃)
    (hD₂_meas : StronglyMeasurable[ℱ (k + 1)] D₂) (hD₂_L2 : MemLp D₂ 2 P)
    (hD₂_ce : P[D₂ | ℱ k] =ᵐ[P] 0)
    (hD₂_var : P[fun ω ↦ ‖D₂ ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃)
    (he_meas : StronglyMeasurable[ℱ (k + 1)] e) (he_L2 : MemLp e 2 P)
    (he_ce : P[e | ℱ k] =ᵐ[P] 0)
    (he_var : P[fun ω ↦ ‖e ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₃)
    {X : Ω → EuclideanSpace ℝ ι_a} {Y : Ω → EuclideanSpace ℝ ι_b}
    (hX_meas : StronglyMeasurable[ℱ k] X) (hX_L2 : MemLp X 2 P)
    (hY_meas : StronglyMeasurable[ℱ k] Y) (hY_L2 : MemLp Y 2 P) :
    let R : Ω → EuclideanSpace ℝ ι_c := fun ω ↦ e ω - D₁ ω (X ω) - D₂ ω (Y ω)
    StronglyMeasurable[ℱ (k + 1)] R ∧ MemLp R 2 P ∧ P[R | ℱ k] =ᵐ[P] 0 ∧
      P[fun ω ↦ ‖R ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ 3 * c₃ * (1 + ‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2) := by
  intro R
  obtain ⟨h1_m, h1_L2, h1_ce, h1_var⟩ :=
    memLp_and_condExp_clm_apply hD₁_meas hD₁_L2 hD₁_ce hD₁_var hX_meas hX_L2
  obtain ⟨h2_m, h2_L2, h2_ce, h2_var⟩ :=
    memLp_and_condExp_clm_apply hD₂_meas hD₂_L2 hD₂_ce hD₂_var hY_meas hY_L2
  have hR_L2 : MemLp R 2 P := (he_L2.sub h1_L2).sub h2_L2
  have hR_ce : P[R | ℱ k] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub ((he_L2.sub h1_L2).integrable one_le_two)
        (h2_L2.integrable one_le_two) (ℱ k),
      condExp_sub (he_L2.integrable one_le_two) (h1_L2.integrable one_le_two) (ℱ k),
      he_ce, h1_ce, h2_ce] with ω hsub12 hsub01 he0 h10 h20
    change P[(e - fun ω' ↦ D₁ ω' (X ω')) - fun ω' ↦ D₂ ω' (Y ω') | ℱ k] ω = 0
    rw [hsub12, Pi.sub_apply, hsub01, Pi.sub_apply, he0, h10, h20]; simp
  have he_sq : Integrable (fun ω ↦ ‖e ω‖ ^ 2) P := he_L2.integrable_norm_pow (by norm_num)
  have h1_sq : Integrable (fun ω ↦ ‖D₁ ω (X ω)‖ ^ 2) P := h1_L2.integrable_norm_pow (by norm_num)
  have h2_sq : Integrable (fun ω ↦ ‖D₂ ω (Y ω)‖ ^ 2) P := h2_L2.integrable_norm_pow (by norm_num)
  let S : Ω → ℝ := ((fun ω ↦ ‖e ω‖ ^ 2) + fun ω ↦ ‖D₁ ω (X ω)‖ ^ 2) + fun ω ↦ ‖D₂ ω (Y ω)‖ ^ 2
  have hmono := condExp_mono (m := ℱ k) (hR_L2.integrable_norm_pow (by norm_num))
    (((he_sq.add h1_sq).add h2_sq).smul (3 : ℝ)) (ae_of_all P fun ω ↦ by
      have htri : ‖R ω‖ ≤ ‖e ω‖ + ‖D₁ ω (X ω)‖ + ‖D₂ ω (Y ω)‖ := by
        dsimp only [R]; linarith [norm_sub_le (e ω - D₁ ω (X ω)) (D₂ ω (Y ω)),
          norm_sub_le (e ω) (D₁ ω (X ω))]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      nlinarith [norm_nonneg (R ω), sq_nonneg (‖e ω‖ - ‖D₁ ω (X ω)‖),
        sq_nonneg (‖D₁ ω (X ω)‖ - ‖D₂ ω (Y ω)‖), sq_nonneg (‖D₂ ω (Y ω)‖ - ‖e ω‖)])
  have hR_var : P[fun ω ↦ ‖R ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ 3 * c₃ * (1 + ‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2) := by
    filter_upwards [hmono, condExp_smul (3 : ℝ) S (ℱ k),
      condExp_add (he_sq.add h1_sq) h2_sq (ℱ k), condExp_add he_sq h1_sq (ℱ k),
      he_var, h1_var, h2_var] with ω hm hcmul hadd12 hadd01 hev h1v h2v
    dsimp only [S] at hcmul
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hcmul hadd12 hadd01; linarith
  exact ⟨(he_meas.sub h1_m).sub h2_m, hR_L2, hR_ce, hR_var⟩

end NoisePropagation

/-! ### 3. Main Convergence Theorems for Linear Two-Time-Scale SA -/

section MainLinearSA

private def linearFastStepOp {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A₁₁ : Matrix ι₁ ι₁ ℝ) (A₁₂ : Matrix ι₁ ι₂ ℝ)
    (b₁ : EuclideanSpace ℝ ι₁) (s : ℝ)
    (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) : EuclideanSpace ℝ ι₁ :=
  u - s • ((Matrix.toEuclideanLin A₁₁).toContinuousLinearMap u +
    (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap v - b₁)

private def linearSlowStepOp {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A₂₁ : Matrix ι₂ ι₁ ℝ) (A₂₂ : Matrix ι₂ ι₂ ℝ)
    (b₂ : EuclideanSpace ℝ ι₂) (s : ℝ)
    (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) : EuclideanSpace ℝ ι₂ :=
  v - s • ((Matrix.toEuclideanLin A₂₁).toContinuousLinearMap u +
    (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap v - b₂)

private lemma sq_le_two_mul_sq_add {a b c : ℝ} (ha : 0 ≤ a) (h : a ≤ b + c) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (b - c)]

private lemma norm_sub_smul_sub_smul_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s C₁ C₂ : ℝ} (hs : 0 ≤ s) (T₁ : E →L[ℝ] E) (T₂ : F →L[ℝ] E)
    (hT₁ : ∀ u, ‖T₁ u‖ ≤ C₁ * ‖u‖) (hT₂ : ∀ v, ‖T₂ v‖ ≤ C₂ * ‖v‖) (u : E) (v : F) :
    ‖u - s • T₁ u - s • T₂ v‖ ≤ (1 + s * C₁) * ‖u‖ + (s * C₂) * ‖v‖ := by
  have htri : ‖u - s • T₁ u - s • T₂ v‖ ≤ ‖u‖ + ‖s • T₁ u‖ + ‖s • T₂ v‖ := by
    linarith [norm_sub_le (u - s • T₁ u) (s • T₂ v), norm_sub_le u (s • T₁ u)]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs] at htri
  nlinarith [hT₁ u, hT₂ v]

private lemma linear_operators_bounds {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A₁₁ : Matrix ι₁ ι₁ ℝ} {A₁₂ : Matrix ι₁ ι₂ ℝ}
    {A₂₁ : Matrix ι₂ ι₁ ℝ} {A₂₂ : Matrix ι₂ ι₂ ℝ}
    {b₁ : EuclideanSpace ℝ ι₁} {b₂ : EuclideanSpace ℝ ι₂}
    (hA₁₁ : A₁₁.PosDef)
    {lmin lmax lΔ : ℝ} (hlmin_pos : 0 < lmin) (hlmin_le_lmax : lmin ≤ lmax)
    (hA₁₁_coerc : ∀ u : EuclideanSpace ℝ ι₁,
      lmin * ‖u‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A₁₁ u, u⟫_ℝ)
    (hA₁₁_lip : ∀ u : EuclideanSpace ℝ ι₁,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A₁₁ u‖ ≤ lmax * ‖u‖)
    (hlΔ_pos : 0 < lΔ) :
    let f_lin := linearFastStepOp A₁₁ A₁₂ b₁ (lmin / lmax ^ 2)
    let g_lin := linearSlowStepOp A₂₁ A₂₂ b₂ (2 / lΔ)
    let μ := Real.sqrt (1 - lmin ^ 2 / lmax ^ 2)
    let L := 1 + (lmin / lmax ^ 2) * (lmax +
        ‖(Matrix.toEuclideanLin A₁₂).toContinuousLinearMap‖) +
      (2 / lΔ) * (‖(Matrix.toEuclideanLin A₂₁).toContinuousLinearMap‖ +
        ‖(Matrix.toEuclideanLin A₂₂).toContinuousLinearMap‖)
    let c₁ := L + (lmin / lmax ^ 2) * ‖b₁‖ + (2 / lΔ) * ‖b₂‖
    0 ≤ μ ∧ μ < 1 ∧ (∀ u₁ u₂ v, ‖f_lin u₁ v - f_lin u₂ v‖ ≤ μ * ‖u₁ - u₂‖) ∧
      (∀ u₁ u₂ v₁ v₂, ‖f_lin u₁ v₁ - f_lin u₂ v₂‖ + ‖g_lin u₁ v₁ - g_lin u₂ v₂‖ ≤
        L * (‖u₁ - u₂‖ + ‖v₁ - v₂‖)) ∧
      (∀ u v, ‖f_lin u v‖ + ‖g_lin u v‖ ≤ c₁ * (1 + ‖u‖ + ‖v‖)) ∧
      ∀ v, f_lin (linearFastFixedPoint A₁₁ A₁₂ b₁ v) v = linearFastFixedPoint A₁₁ A₁₂ b₁ v := by
  intro f_lin g_lin μ L c₁
  have hlmax_pos : 0 < lmax := hlmin_pos.trans_le hlmin_le_lmax
  have hT₁₁_op : ∀ u : EuclideanSpace ℝ ι₁,
      ‖(Matrix.toEuclideanLin A₁₁).toContinuousLinearMap u‖ ≤ lmax * ‖u‖ := fun u ↦ by
    simpa only [toEuclideanCLM_eq_toContinuousLinearMap] using hA₁₁_lip u
  obtain ⟨hμ0, hμ1, hcontr_raw⟩ :=
    contraction_of_isStronglyMonotoneOperator_of_lipschitz
      (h := (Matrix.toEuclideanLin A₁₁).toContinuousLinearMap) hlmin_pos hlmax_pos hlmin_le_lmax
      (fun u₁ u₂ ↦ by
        rw [← map_sub]; simpa only [toEuclideanCLM_eq_toContinuousLinearMap] using hA₁₁_coerc _)
      (fun u₁ u₂ ↦ by rw [← map_sub]; exact hT₁₁_op _)
  have hL : ∀ u₁ u₂ v₁ v₂, ‖f_lin u₁ v₁ - f_lin u₂ v₂‖ + ‖g_lin u₁ v₁ - g_lin u₂ v₂‖ ≤
      L * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := fun u₁ u₂ v₁ v₂ ↦ by
    have hf_sp : f_lin u₁ v₁ - f_lin u₂ v₂ = (u₁ - u₂) -
        (lmin / lmax ^ 2) • (Matrix.toEuclideanLin A₁₁).toContinuousLinearMap (u₁ - u₂) -
        (lmin / lmax ^ 2) • (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap (v₁ - v₂) := by
      dsimp only [f_lin, linearFastStepOp]; rw [map_sub, map_sub]; module
    have hg_sp : g_lin u₁ v₁ - g_lin u₂ v₂ = (v₁ - v₂) -
        (2 / lΔ) • (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap (v₁ - v₂) -
        (2 / lΔ) • (Matrix.toEuclideanLin A₂₁).toContinuousLinearMap (u₁ - u₂) := by
      dsimp only [g_lin, linearSlowStepOp]; rw [map_sub, map_sub]; module
    have hf_le := hf_sp ▸ norm_sub_smul_sub_smul_le (by positivity)
      (Matrix.toEuclideanLin A₁₁).toContinuousLinearMap
      (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap hT₁₁_op
      (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap.le_opNorm (u₁ - u₂) (v₁ - v₂)
    have hg_le := hg_sp ▸ norm_sub_smul_sub_smul_le (by positivity)
      (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap
      (Matrix.toEuclideanLin A₂₁).toContinuousLinearMap
      (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanLin A₂₁).toContinuousLinearMap.le_opNorm (v₁ - v₂) (u₁ - u₂)
    have hcu : 1 + lmin / lmax ^ 2 * lmax +
        2 / lΔ * ‖(Matrix.toEuclideanLin A₂₁).toContinuousLinearMap‖ ≤ L := by
      have hnn : 0 ≤ lmin / lmax ^ 2 * ‖(Matrix.toEuclideanLin A₁₂).toContinuousLinearMap‖ +
          2 / lΔ * ‖(Matrix.toEuclideanLin A₂₂).toContinuousLinearMap‖ := by positivity
      dsimp only [L]; linarith
    have hcv : 1 + lmin / lmax ^ 2 * ‖(Matrix.toEuclideanLin A₁₂).toContinuousLinearMap‖ +
        2 / lΔ * ‖(Matrix.toEuclideanLin A₂₂).toContinuousLinearMap‖ ≤ L := by
      have hnn : 0 ≤ lmin / lmax ^ 2 * lmax +
          2 / lΔ * ‖(Matrix.toEuclideanLin A₂₁).toContinuousLinearMap‖ := by positivity
      dsimp only [L]; linarith
    have hu_mul := mul_le_mul_of_nonneg_right hcu (norm_nonneg (u₁ - u₂))
    have hv_mul := mul_le_mul_of_nonneg_right hcv (norm_nonneg (v₁ - v₂))
    linarith
  obtain ⟨_, _, _, _, _, _, _, _, _, hCLM_inv⟩ := exists_spectral_bounds_of_posDef hA₁₁
  refine ⟨hμ0, hμ1, fun u₁ u₂ v ↦ ?_, hL, fun u v ↦ ?_, fun v ↦ ?_⟩
  · have heq : f_lin u₁ v - f_lin u₂ v =
        (u₁ - (lmin / lmax ^ 2) • (Matrix.toEuclideanLin A₁₁).toContinuousLinearMap u₁) -
        (u₂ - (lmin / lmax ^ 2) • (Matrix.toEuclideanLin A₁₁).toContinuousLinearMap u₂) := by
      dsimp only [f_lin, linearFastStepOp]; module
    rw [heq]; exact hcontr_raw u₁ u₂
  · have h0 := hL u 0 v 0; simp only [sub_zero] at h0
    have hf0 : ‖f_lin 0 0‖ = (lmin / lmax ^ 2) * ‖b₁‖ := by
      simp [f_lin, linearFastStepOp, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ lmin / lmax ^ 2)]
    have hg0 : ‖g_lin 0 0‖ = (2 / lΔ) * ‖b₂‖ := by
      simp [g_lin, linearSlowStepOp, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / lΔ)]
    have hL_mul : L * (‖u‖ + ‖v‖) ≤ L * (1 + ‖u‖ + ‖v‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [L]; positivity)
    have hb1_mul : (lmin / lmax ^ 2) * ‖b₁‖ ≤ ((lmin / lmax ^ 2) * ‖b₁‖) * (1 + ‖u‖ + ‖v‖) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show (1 : ℝ) ≤ 1 + ‖u‖ + ‖v‖ by linarith [norm_nonneg u, norm_nonneg v])
        (by positivity : 0 ≤ (lmin / lmax ^ 2) * ‖b₁‖)
    have hb2_mul : (2 / lΔ) * ‖b₂‖ ≤ ((2 / lΔ) * ‖b₂‖) * (1 + ‖u‖ + ‖v‖) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show (1 : ℝ) ≤ 1 + ‖u‖ + ‖v‖ by linarith [norm_nonneg u, norm_nonneg v])
        (by positivity : 0 ≤ (2 / lΔ) * ‖b₂‖)
    dsimp only [c₁]
    linarith [norm_le_insert' (f_lin u v) (f_lin 0 0), norm_le_insert' (g_lin u v) (g_lin 0 0)]
  · have hinv : (Matrix.toEuclideanLin A₁₁).toContinuousLinearMap
        ((Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap
          (b₁ - (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap v)) =
        b₁ - (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap v := by
      simpa only [toEuclideanCLM_eq_toContinuousLinearMap] using
        hCLM_inv (b₁ - (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap v)
    dsimp only [f_lin, linearFastStepOp]
    rw [linearFastFixedPoint_def, hinv, sub_add_cancel, sub_self, smul_zero, sub_zero]

private lemma condExp_smul_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {m : MeasurableSpace Ω}
    {R : Ω → E} {B : Ω → ℝ} (c : ℝ)
    (hvar : P[fun ω ↦ ‖R ω‖ ^ 2 | m] ≤ᵐ[P] B) :
    P[fun ω ↦ ‖c • R ω‖ ^ 2 | m] ≤ᵐ[P] fun ω ↦ c ^ 2 * B ω := by
  rw [show (fun ω ↦ ‖c • R ω‖ ^ 2) = (c ^ 2) • fun ω ↦ ‖R ω‖ ^ 2 from funext fun ω ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]
  filter_upwards [condExp_smul (c ^ 2) (fun ω ↦ ‖R ω‖ ^ 2) m, hvar] with ω hcm hv
  rw [hcm, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg c)

private lemma linear_iterates_martingale {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A₁₁ : Matrix ι₁ ι₁ ℝ} {A₁₂ : Matrix ι₁ ι₂ ℝ}
    {A₂₁ : Matrix ι₂ ι₁ ℝ} {A₂₂ : Matrix ι₂ ι₂ ℝ}
    {b₁ : EuclideanSpace ℝ ι₁} {b₂ : EuclideanSpace ℝ ι₂}
    {lmin lmax lΔ : ℝ} (hlmin_pos : 0 < lmin) (hlmax_pos : 0 < lmax) (hlΔ_pos : 0 < lΔ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {Ã₁₁ : ℕ → Ω → Matrix ι₁ ι₁ ℝ} {Ã₁₂ : ℕ → Ω → Matrix ι₁ ι₂ ℝ}
    {Ã₂₁ : ℕ → Ω → Matrix ι₂ ι₁ ℝ} {Ã₂₂ : ℕ → Ω → Matrix ι₂ ι₂ ℝ}
    {bNoisy₁ : ℕ → Ω → EuclideanSpace ℝ ι₁} {bNoisy₂ : ℕ → Ω → EuclideanSpace ℝ ι₂} {c₃ : ℝ}
    (hnoise : IsLinearSANoise A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ Ã₁₁ Ã₁₂ Ã₂₁ Ã₂₂ bNoisy₁ bNoisy₂ c₃ ℱ P)
    {x : ℕ → Ω → EuclideanSpace ℝ ι₁} {y : ℕ → Ω → EuclideanSpace ℝ ι₂}
    {α β a b K₁ : ℝ} (hK₁_pos : 0 < K₁)
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = x k ω + polyStepSize α K₁ a k •
      (bNoisy₁ k ω - (Matrix.toEuclideanLin (Ã₁₁ k ω)).toContinuousLinearMap (x k ω) -
        (Matrix.toEuclideanLin (Ã₁₂ k ω)).toContinuousLinearMap (y k ω)))
    (hy_rec : ∀ k ω, y (k + 1) ω = y k ω + polyStepSize β K₁ b k •
      (bNoisy₂ k ω - (Matrix.toEuclideanLin (Ã₂₁ k ω)).toContinuousLinearMap (x k ω) -
        (Matrix.toEuclideanLin (Ã₂₂ k ω)).toContinuousLinearMap (y k ω))) :
    let f_lin := linearFastStepOp A₁₁ A₁₂ b₁ (lmin / lmax ^ 2)
    let g_lin := linearSlowStepOp A₂₁ A₂₂ b₂ (2 / lΔ)
    let M_lin : ℕ → Ω → EuclideanSpace ℝ ι₁ := fun k ω ↦ (lmin / lmax ^ 2) • ((bNoisy₁ k ω - b₁) -
      (Matrix.toEuclideanLin (Ã₁₁ k ω - A₁₁)).toContinuousLinearMap (x k ω) -
      (Matrix.toEuclideanLin (Ã₁₂ k ω - A₁₂)).toContinuousLinearMap (y k ω))
    let M'_lin : ℕ → Ω → EuclideanSpace ℝ ι₂ := fun k ω ↦ (2 / lΔ) • ((bNoisy₂ k ω - b₂) -
      (Matrix.toEuclideanLin (Ã₂₁ k ω - A₂₁)).toContinuousLinearMap (x k ω) -
      (Matrix.toEuclideanLin (Ã₂₂ k ω - A₂₂)).toContinuousLinearMap (y k ω))
    let c₂ : ℝ := (3 * (lmin / lmax ^ 2) ^ 2 + 3 * (2 / lΔ) ^ 2) * c₃
    (∀ k ω, x (k + 1) ω = x k ω + polyStepSize (α * (lmax ^ 2 / lmin)) K₁ a k •
      (f_lin (x k ω) (y k ω) - x k ω + M_lin k ω)) ∧
    (∀ k ω, y (k + 1) ω = y k ω + polyStepSize (β * (lΔ / 2)) K₁ b k •
      (g_lin (x k ω) (y k ω) - y k ω + M'_lin k ω)) ∧
    (∀ k, MemLp (x k) 2 P ∧ MemLp (y k) 2 P) ∧
    IsMartingaleDifference M_lin ℱ P ∧ IsMartingaleDifference M'_lin ℱ P ∧
    (∀ k, MemLp (M_lin k) 2 P) ∧ (∀ k, MemLp (M'_lin k) 2 P) ∧
    ∀ k, P[fun ω ↦ ‖M_lin k ω‖ ^ 2 + ‖M'_lin k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := by
  intro f_lin g_lin M_lin M'_lin c₂
  obtain ⟨hÃ₁₁_md, hÃ₁₂_md, hÃ₂₁_md, hÃ₂₂_md, hb₁_md, hb₂_md,
    hÃ₁₁_L2, hÃ₁₂_L2, hÃ₂₁_L2, hÃ₂₂_L2, hb₁_L2, hb₂_L2,
    hÃ₁₁_var, hÃ₁₂_var, hÃ₂₁_var, hÃ₂₂_var, hb₁_var, hb₂_var⟩ := hnoise
  set T₁₁ := (Matrix.toEuclideanLin A₁₁).toContinuousLinearMap
  set T₁₂ := (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap
  set T₂₁ := (Matrix.toEuclideanLin A₂₁).toContinuousLinearMap
  set T₂₂ := (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap
  have hx_id : ∀ k ω, x (k + 1) ω = x k ω + polyStepSize (α * (lmax ^ 2 / lmin)) K₁ a k •
      (f_lin (x k ω) (y k ω) - x k ω + M_lin k ω) := by
    intro k ω; rw [hx_rec k ω]; congr 1
    have hstep_eq : polyStepSize α K₁ a k =
        polyStepSize (α * (lmax ^ 2 / lmin)) K₁ a k * (lmin / lmax ^ 2) := by
      rw [polyStepSize_apply, polyStepSize_apply]
      have hpos : ((k : ℝ) + K₁) ^ a ≠ 0 :=
        (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) a).ne'
      field_simp [hlmin_pos.ne', hlmax_pos.ne', hpos]
    rw [hstep_eq, mul_smul]; congr 1; dsimp only [f_lin, linearFastStepOp, M_lin]
    simp only [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_sub_apply]; module
  have hy_id : ∀ k ω, y (k + 1) ω = y k ω +
      polyStepSize (β * (lΔ / 2)) K₁ b k • (g_lin (x k ω) (y k ω) - y k ω + M'_lin k ω) := by
    intro k ω; rw [hy_rec k ω]; congr 1
    have hstep_eq : polyStepSize β K₁ b k =
        polyStepSize (β * (lΔ / 2)) K₁ b k * (2 / lΔ) := by
      rw [polyStepSize_apply, polyStepSize_apply]
      have hpos : ((k : ℝ) + K₁) ^ b ≠ 0 :=
        (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) b).ne'
      field_simp [hlΔ_pos.ne', hpos]
    rw [hstep_eq, mul_smul]; congr 1; dsimp only [g_lin, linearSlowStepOp, M'_lin]
    simp only [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_sub_apply]; module
  have hind : ∀ k : ℕ,
      (StronglyMeasurable[ℱ k] (x k) ∧ MemLp (x k) 2 P ∧
        StronglyMeasurable[ℱ k] (y k) ∧ MemLp (y k) 2 P) ∧
      (StronglyMeasurable[ℱ (k + 1)] (M_lin k) ∧ MemLp (M_lin k) 2 P ∧
        P[M_lin k | ℱ k] =ᵐ[P] 0) ∧
      (StronglyMeasurable[ℱ (k + 1)] (M'_lin k) ∧ MemLp (M'_lin k) 2 P ∧
        P[M'_lin k | ℱ k] =ᵐ[P] 0) ∧
      P[fun ω ↦ ‖M_lin k ω‖ ^ 2 + ‖M'_lin k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
        fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := by
    suffices hstep_ind : ∀ k : ℕ,
        (StronglyMeasurable[ℱ k] (x k) ∧ MemLp (x k) 2 P ∧
          StronglyMeasurable[ℱ k] (y k) ∧ MemLp (y k) 2 P) →
        ((StronglyMeasurable[ℱ (k + 1)] (M_lin k) ∧ MemLp (M_lin k) 2 P ∧
            P[M_lin k | ℱ k] =ᵐ[P] 0) ∧
          (StronglyMeasurable[ℱ (k + 1)] (M'_lin k) ∧ MemLp (M'_lin k) 2 P ∧
            P[M'_lin k | ℱ k] =ᵐ[P] 0) ∧
          P[fun ω ↦ ‖M_lin k ω‖ ^ 2 + ‖M'_lin k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
            fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) ∧
        (StronglyMeasurable[ℱ (k + 1)] (x (k + 1)) ∧ MemLp (x (k + 1)) 2 P ∧
          StronglyMeasurable[ℱ (k + 1)] (y (k + 1)) ∧ MemLp (y (k + 1)) 2 P) by
      intro k
      have hadp : ∀ n : ℕ, StronglyMeasurable[ℱ n] (x n) ∧ MemLp (x n) 2 P ∧
          StronglyMeasurable[ℱ n] (y n) ∧ MemLp (y n) 2 P := fun n ↦ by
        induction n with
        | zero => exact ⟨hx_meas0, hx_L2_0, hy_meas0, hy_L2_0⟩
        | succ m ihm => exact (hstep_ind m ihm).2
      exact ⟨hadp k, (hstep_ind k (hadp k)).1⟩
    intro k ⟨hxk_m, hxk_L2, hyk_m, hyk_L2⟩
    let R₁ : Ω → EuclideanSpace ℝ ι₁ := fun ω ↦ (bNoisy₁ k ω - b₁) -
      (Matrix.toEuclideanLin (Ã₁₁ k ω - A₁₁)).toContinuousLinearMap (x k ω) -
      (Matrix.toEuclideanLin (Ã₁₂ k ω - A₁₂)).toContinuousLinearMap (y k ω)
    let R₂ : Ω → EuclideanSpace ℝ ι₂ := fun ω ↦ (bNoisy₂ k ω - b₂) -
      (Matrix.toEuclideanLin (Ã₂₁ k ω - A₂₁)).toContinuousLinearMap (x k ω) -
      (Matrix.toEuclideanLin (Ã₂₂ k ω - A₂₂)).toContinuousLinearMap (y k ω)
    obtain ⟨hR1_m, hR1_L2, hR1_ce, hR1_var⟩ := linear_noise_block_properties
      (hÃ₁₁_md.stronglyMeasurable_succ k) (hÃ₁₁_L2 k) (hÃ₁₁_md.condExp_ae_eq_zero k) (hÃ₁₁_var k)
      (hÃ₁₂_md.stronglyMeasurable_succ k) (hÃ₁₂_L2 k) (hÃ₁₂_md.condExp_ae_eq_zero k) (hÃ₁₂_var k)
      (hb₁_md.stronglyMeasurable_succ k) (hb₁_L2 k) (hb₁_md.condExp_ae_eq_zero k) (hb₁_var k)
      hxk_m hxk_L2 hyk_m hyk_L2
    obtain ⟨hR2_m, hR2_L2, hR2_ce, hR2_var⟩ := linear_noise_block_properties
      (hÃ₂₁_md.stronglyMeasurable_succ k) (hÃ₂₁_L2 k) (hÃ₂₁_md.condExp_ae_eq_zero k) (hÃ₂₁_var k)
      (hÃ₂₂_md.stronglyMeasurable_succ k) (hÃ₂₂_L2 k) (hÃ₂₂_md.condExp_ae_eq_zero k) (hÃ₂₂_var k)
      (hb₂_md.stronglyMeasurable_succ k) (hb₂_L2 k) (hb₂_md.condExp_ae_eq_zero k) (hb₂_var k)
      hxk_m hxk_L2 hyk_m hyk_L2
    have hM_L2 : MemLp (M_lin k) 2 P := hR1_L2.const_smul (lmin / lmax ^ 2)
    have hM'_L2 : MemLp (M'_lin k) 2 P := hR2_L2.const_smul (2 / lΔ)
    have hM_ce : P[M_lin k | ℱ k] =ᵐ[P] 0 := by
      filter_upwards [condExp_smul (lmin / lmax ^ 2) R₁ (ℱ k), hR1_ce] with ω hsm h0
      change P[(lmin / lmax ^ 2) • R₁ | ℱ k] ω = 0
      rw [hsm, Pi.smul_apply, h0, Pi.zero_apply, smul_zero]
    have hM'_ce : P[M'_lin k | ℱ k] =ᵐ[P] 0 := by
      filter_upwards [condExp_smul (2 / lΔ) R₂ (ℱ k), hR2_ce] with ω hsm h0
      change P[(2 / lΔ) • R₂ | ℱ k] ω = 0
      rw [hsm, Pi.smul_apply, h0, Pi.zero_apply, smul_zero]
    have htot_var : P[fun ω ↦ ‖M_lin k ω‖ ^ 2 + ‖M'_lin k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
        fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := by
      filter_upwards [condExp_add (hM_L2.integrable_norm_pow (by norm_num))
          (hM'_L2.integrable_norm_pow (by norm_num)) (ℱ k),
        condExp_smul_sq_le (lmin / lmax ^ 2) hR1_var,
        condExp_smul_sq_le (2 / lΔ) hR2_var] with ω hadd h1 h2
      change P[fun ω' ↦ ‖M_lin k ω'‖ ^ 2 + ‖M'_lin k ω'‖ ^ 2 | ℱ k] ω =
        P[fun ω' ↦ ‖M_lin k ω'‖ ^ 2 | ℱ k] ω + P[fun ω' ↦ ‖M'_lin k ω'‖ ^ 2 | ℱ k] ω at hadd
      dsimp only [M_lin, M'_lin, c₂] at hadd ⊢; linarith
    have hxk_m1 : StronglyMeasurable[ℱ (k + 1)] (x k) := hxk_m.mono (ℱ.mono (Nat.le_succ k))
    have hyk_m1 : StronglyMeasurable[ℱ (k + 1)] (y k) := hyk_m.mono (ℱ.mono (Nat.le_succ k))
    refine ⟨⟨⟨hR1_m.const_smul (lmin / lmax ^ 2), hM_L2, hM_ce⟩,
        ⟨hR2_m.const_smul (2 / lΔ), hM'_L2, hM'_ce⟩, htot_var⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [funext (hx_id k)]
      exact hxk_m1.add (StronglyMeasurable.const_smul (((hxk_m1.sub (StronglyMeasurable.const_smul
        (((T₁₁.continuous.comp_stronglyMeasurable hxk_m1).add
          (T₁₂.continuous.comp_stronglyMeasurable hyk_m1)).sub stronglyMeasurable_const)
          (lmin / lmax ^ 2))).sub hxk_m1).add (hR1_m.const_smul (lmin / lmax ^ 2)))
          (polyStepSize (α * (lmax ^ 2 / lmin)) K₁ a k))
    · rw [funext (hx_id k)]
      exact hxk_L2.add (((hxk_L2.sub ((((T₁₁.comp_memLp' hxk_L2).add
        (T₁₂.comp_memLp' hyk_L2)).sub (memLp_const b₁)).const_smul (lmin / lmax ^ 2))).sub
        hxk_L2).add hM_L2 |>.const_smul (polyStepSize (α * (lmax ^ 2 / lmin)) K₁ a k))
    · rw [funext (hy_id k)]
      exact hyk_m1.add (StronglyMeasurable.const_smul (((hyk_m1.sub (StronglyMeasurable.const_smul
        (((T₂₁.continuous.comp_stronglyMeasurable hxk_m1).add
          (T₂₂.continuous.comp_stronglyMeasurable hyk_m1)).sub stronglyMeasurable_const)
          (2 / lΔ))).sub hyk_m1).add (hR2_m.const_smul (2 / lΔ)))
          (polyStepSize (β * (lΔ / 2)) K₁ b k))
    · rw [funext (hy_id k)]
      exact hyk_L2.add (((hyk_L2.sub ((((T₂₁.comp_memLp' hxk_L2).add
        (T₂₂.comp_memLp' hyk_L2)).sub (memLp_const b₂)).const_smul (2 / lΔ))).sub
        hyk_L2).add hM'_L2 |>.const_smul (polyStepSize (β * (lΔ / 2)) K₁ b k))
  exact ⟨hx_id, hy_id, fun k ↦ ⟨(hind k).1.2.1, (hind k).1.2.2.2⟩,
    isMartingaleDifference_iff.mpr ⟨fun k ↦ (hind k).2.1.1,
      fun k ↦ (hind k).2.1.2.1.integrable one_le_two, fun k ↦ (hind k).2.1.2.2⟩,
    isMartingaleDifference_iff.mpr ⟨fun k ↦ (hind k).2.2.1.1,
      fun k ↦ (hind k).2.2.1.2.1.integrable one_le_two, fun k ↦ (hind k).2.2.1.2.2⟩,
    fun k ↦ (hind k).2.1.2.1, fun k ↦ (hind k).2.2.1.2.1, fun k ↦ (hind k).2.2.2⟩

private lemma slow_residual_sq_integral_le {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] (T₂₁ : E →L[ℝ] F) (T₂₂ : F →L[ℝ] F) (b₂ : F)
    {lΔ : ℝ} (hlΔ_pos : 0 < lΔ) {X XStar : Ω → E} {Y : Ω → F}
    (hX : MemLp X 2 P) (hXS : MemLp XStar 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, ‖T₂₁ (X ω) + T₂₂ (Y ω) - b₂‖ ^ 2 ∂P ≤
      2 * ‖T₂₁‖ ^ 2 * ∫ ω, ‖X ω - XStar ω‖ ^ 2 ∂P +
        2 * (lΔ / 2) ^ 2 *
          ∫ ω, ‖(Y ω - (2 / lΔ) • (T₂₁ (XStar ω) + T₂₂ (Y ω) - b₂)) - Y ω‖ ^ 2 ∂P := by
  let g_res : Ω → F := fun ω ↦ (Y ω - (2 / lΔ) • (T₂₁ (XStar ω) + T₂₂ (Y ω) - b₂)) - Y ω
  have hres_eq : ∀ ω, T₂₁ (X ω) + T₂₂ (Y ω) - b₂ =
      T₂₁ (X ω - XStar ω) - (lΔ / 2) • g_res ω := fun ω ↦ by
    dsimp only [g_res]
    rw [map_sub, sub_sub_cancel_left, smul_neg, smul_smul,
      show lΔ / 2 * (2 / lΔ) = 1 by field_simp [hlΔ_pos.ne'], one_smul]; abel
  have hpt_le : ∀ ω, ‖T₂₁ (X ω) + T₂₂ (Y ω) - b₂‖ ^ 2 ≤
      2 * ‖T₂₁‖ ^ 2 * ‖X ω - XStar ω‖ ^ 2 + 2 * (lΔ / 2) ^ 2 * ‖g_res ω‖ ^ 2 := fun ω ↦ by
    rw [hres_eq ω]
    have h1 := norm_sub_le (T₂₁ (X ω - XStar ω)) ((lΔ / 2) • g_res ω)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    have htri := h1.trans (add_le_add_left (T₂₁.le_opNorm _) _)
    simpa only [mul_pow, ← mul_assoc] using sq_le_two_mul_sq_add (norm_nonneg _) htri
  have hint1 : Integrable (fun ω ↦ ‖X ω - XStar ω‖ ^ 2) P :=
    (hX.sub hXS).integrable_norm_pow two_ne_zero
  have hint2 : Integrable (fun ω ↦ ‖g_res ω‖ ^ 2) P :=
    ((hY.sub ((((T₂₁.comp_memLp' hXS).add (T₂₂.comp_memLp' hY)).sub
      (memLp_const b₂)).const_smul (2 / lΔ))).sub hY).integrable_norm_pow two_ne_zero
  have hint_lhs : Integrable (fun ω ↦ ‖T₂₁ (X ω) + T₂₂ (Y ω) - b₂‖ ^ 2) P :=
    (((T₂₁.comp_memLp' hX).add (T₂₂.comp_memLp' hY)).sub
      (memLp_const b₂)).integrable_norm_pow two_ne_zero
  refine (integral_mono hint_lhs
    ((hint1.const_mul (2 * ‖T₂₁‖ ^ 2)).add (hint2.const_mul (2 * (lΔ / 2) ^ 2)))
    hpt_le).trans_eq ?_
  change ∫ ω, 2 * ‖T₂₁‖ ^ 2 * ‖X ω - XStar ω‖ ^ 2 + 2 * (lΔ / 2) ^ 2 * ‖g_res ω‖ ^ 2 ∂P = _
  rw [integral_add (hint1.const_mul (2 * ‖T₂₁‖ ^ 2)) (hint2.const_mul (2 * (lΔ / 2) ^ 2)),
    integral_const_mul, integral_const_mul]

/-- **Explicit-parameter convergence theorem for linear two-time-scale SA**:
under Assumption `\ref{assu:linear}` (`A₁₁.PosDef`, nonzero positive semidefinite Schur complement
`Δ = A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂`, solvability of `\ref{system-linear}`, and `IsLinearSANoise`),
for any polynomial step sizes `α_k = α / (k + K₁)^a` and `β_k = β / (k + K₁)^b` whose rescaled
counterparts satisfy `IsMainStepSize` and the coupling/threshold bounds:
* `𝔼[‖x_k - x*(y_k)‖^2] ≤ C₁ / (k + 1)^a` and
  `𝔼[‖A₂₁ x_k + A₂₂ y_k - b₂‖^2] ≤ C₂ / (k + 1)^(1 - b)`;
* `(x_k, y_k)` converges almost surely to a solution `(x*(y*), y*)` of `\ref{system-linear}` and
  its distance to the solution set converges to `0` almost surely. -/
theorem linearSA_convergence {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A₁₁ : Matrix ι₁ ι₁ ℝ} {A₁₂ : Matrix ι₁ ι₂ ℝ} {A₂₁ : Matrix ι₂ ι₁ ℝ} {A₂₂ : Matrix ι₂ ι₂ ℝ}
    {b₁ : EuclideanSpace ℝ ι₁} {b₂ : EuclideanSpace ℝ ι₂} (hA₁₁ : A₁₁.PosDef)
    (hsol : ∃ x₀ y₀, IsLinearSASolution A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ x₀ y₀)
    {lmin lmax lΔ : ℝ} (hlmin_pos : 0 < lmin) (hlmin_le_lmax : lmin ≤ lmax)
    (hA₁₁_coerc : ∀ u : EuclideanSpace ℝ ι₁,
      lmin * ‖u‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A₁₁ u, u⟫_ℝ)
    (hA₁₁_lip : ∀ u : EuclideanSpace ℝ ι₁, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A₁₁ u‖ ≤ lmax * ‖u‖)
    (hlΔ_pos : 0 < lΔ)
    (hΔ_coc : IsCocoercive (1 / lΔ) (fun v : EuclideanSpace ℝ ι₂ ↦
      (Matrix.toEuclideanLin (schurComplement A₁₁ A₁₂ A₂₁ A₂₂)).toContinuousLinearMap v +
        ((Matrix.toEuclideanLin A₂₁).toContinuousLinearMap
          ((Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap b₁) - b₂)))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {Ã₁₁ : ℕ → Ω → Matrix ι₁ ι₁ ℝ} {Ã₁₂ : ℕ → Ω → Matrix ι₁ ι₂ ℝ}
    {Ã₂₁ : ℕ → Ω → Matrix ι₂ ι₁ ℝ} {Ã₂₂ : ℕ → Ω → Matrix ι₂ ι₂ ℝ}
    {bNoisy₁ : ℕ → Ω → EuclideanSpace ℝ ι₁} {bNoisy₂ : ℕ → Ω → EuclideanSpace ℝ ι₂} {c₃ : ℝ}
    (hnoise : IsLinearSANoise A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ Ã₁₁ Ã₁₂ Ã₂₁ Ã₂₂ bNoisy₁ bNoisy₂ c₃ ℱ P)
    {x : ℕ → Ω → EuclideanSpace ℝ ι₁} {y : ℕ → Ω → EuclideanSpace ℝ ι₂} {α β a b K₁ : ℝ}
    (hstep : IsMainStepSize (α * (lmax ^ 2 / lmin)) (β * (lΔ / 2)) a b K₁)
    (hβα : 2 * (1 + (lmin / lmax ^ 2) * (lmax +
        ‖(Matrix.toEuclideanLin A₁₂).toContinuousLinearMap‖) +
      (2 / lΔ) * (‖(Matrix.toEuclideanLin A₂₁).toContinuousLinearMap‖ +
        ‖(Matrix.toEuclideanLin A₂₂).toContinuousLinearMap‖)) ^ 2 * (β * (lΔ / 2)) ≤
      (1 - Real.sqrt (1 - lmin ^ 2 / lmax ^ 2)) * (α * (lmax ^ 2 / lmin)))
    (hK₁_ge : max ((2 * a / ((1 - Real.sqrt (1 - lmin ^ 2 / lmax ^ 2)) *
        (α * (lmax ^ 2 / lmin)))) ^ (1 / (1 - a)))
      ((2 * b / (β * (lΔ / 2))) ^ (1 / (1 - b))) ≤ K₁)
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = x k ω + polyStepSize α K₁ a k •
      (bNoisy₁ k ω - (Matrix.toEuclideanLin (Ã₁₁ k ω)).toContinuousLinearMap (x k ω) -
        (Matrix.toEuclideanLin (Ã₁₂ k ω)).toContinuousLinearMap (y k ω)))
    (hy_rec : ∀ k ω, y (k + 1) ω = y k ω + polyStepSize β K₁ b k •
      (bNoisy₂ k ω - (Matrix.toEuclideanLin (Ã₂₁ k ω)).toContinuousLinearMap (x k ω) -
        (Matrix.toEuclideanLin (Ã₂₂ k ω)).toContinuousLinearMap (y k ω))) :
    let xStar := linearFastFixedPoint A₁₁ A₁₂ b₁
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xStar (y k ω)‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ a ∧
      ∫ ω, ‖(Matrix.toEuclideanLin A₂₁).toContinuousLinearMap (x k ω) +
        (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap (y k ω) - b₂‖ ^ 2 ∂P ≤
        C₂ / ((k : ℝ) + 1) ^ (1 - b)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xStar (y k ω)‖) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∃ yStar : EuclideanSpace ℝ ι₂,
      IsLinearSASolution A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ (xStar yStar) yStar ∧
      Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar yStar)) ∧
      Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (x k ω, y k ω)
      {p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ |
        IsLinearSASolution A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ p.1 p.2}) atTop (𝓝 0) := by
  intro xStar
  obtain ⟨hμ0, hμ1, hμ, hL, hc₁, hfix⟩ :=
    linear_operators_bounds (A₁₂ := A₁₂) (A₂₁ := A₂₁) (A₂₂ := A₂₂) (b₁ := b₁) (b₂ := b₂)
      hA₁₁ hlmin_pos hlmin_le_lmax hA₁₁_coerc hA₁₁_lip hlΔ_pos
  obtain ⟨hx_id, hy_id, hxy_L2, hM_md, hM'_md, hM_L2, hM'_L2, hM_var⟩ :=
    linear_iterates_martingale hlmin_pos (hlmin_pos.trans_le hlmin_le_lmax) hlΔ_pos hnoise
      hstep.K₁_pos hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec
  set T₁₂ := (Matrix.toEuclideanLin A₁₂).toContinuousLinearMap
  set T₂₁ := (Matrix.toEuclideanLin A₂₁).toContinuousLinearMap
  set T₂₂ := (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap
  let g_lin := linearSlowStepOp A₂₁ A₂₂ b₂ (2 / lΔ)
  have hxStar_eq : ∀ v : EuclideanSpace ℝ ι₂,
      fixedPointMap (linearFastStepOp A₁₁ A₁₂ b₁ (lmin / lmax ^ 2)) hμ0 hμ1 hμ v = xStar v :=
    fun v ↦ (fixedPointMap_unique _ hμ0 hμ1 hμ (hfix v)).symm
  have hh : ∀ v₁ v₂ : EuclideanSpace ℝ ι₂,
      ‖g_lin (fixedPointMap (linearFastStepOp A₁₁ A₁₂ b₁ (lmin / lmax ^ 2)) hμ0 hμ1 hμ v₁) v₁ -
        g_lin (fixedPointMap (linearFastStepOp A₁₁ A₁₂ b₁ (lmin / lmax ^ 2)) hμ0 hμ1 hμ v₂) v₂‖ ≤
        ‖v₁ - v₂‖ := fun v₁ v₂ ↦ by
    simp only [hxStar_eq]
    have hg_eq : ∀ v : EuclideanSpace ℝ ι₂, g_lin (xStar v) v = v - (2 * (1 / lΔ)) •
        ((Matrix.toEuclideanLin (schurComplement A₁₁ A₁₂ A₂₁ A₂₂)).toContinuousLinearMap v +
          ((Matrix.toEuclideanLin A₂₁).toContinuousLinearMap
            ((Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap b₁) - b₂)) := fun v ↦ by
      dsimp only [g_lin, linearSlowStepOp, xStar]
      rw [schurComplement_residual_eq, div_eq_mul_one_div]
    rw [hg_eq v₁, hg_eq v₂]; exact nonexpansive_of_isCocoercive (by positivity) hΔ_coc v₁ v₂
  have hY_ne : ∃ yStar : EuclideanSpace ℝ ι₂,
      g_lin (fixedPointMap (linearFastStepOp A₁₁ A₁₂ b₁ (lmin / lmax ^ 2)) hμ0 hμ1 hμ yStar)
        yStar = yStar := by
    obtain ⟨x₀, y₀, hsol₀⟩ := hsol
    obtain ⟨_, hΔ0⟩ :=
      (isLinearSASolution_iff_schurComplement hA₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ x₀ y₀).mp hsol₀
    refine ⟨y₀, ?_⟩; rw [hxStar_eq]; dsimp only [g_lin, linearSlowStepOp, xStar]
    rw [schurComplement_residual_eq, hΔ0, smul_zero, sub_zero]
  obtain ⟨⟨C₁', C₂', hC₁', hC₂', hbd⟩, hfast_ae, hy_ae, _⟩ :=
    theorem_main hμ0 hμ1 hμ hL hc₁ hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_id hy_id
      hM_md hM'_md hM_L2 hM'_L2 hM_var hY_ne hK₁_ge
  simp only [hxStar_eq] at hbd hfast_ae hy_ae
  have hxStar_cont : Continuous xStar :=
    (Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap.continuous.comp
      (continuous_const.sub T₁₂.continuous)
  have hsol_ae : ∀ᵐ ω ∂P, ∃ yStar : EuclideanSpace ℝ ι₂,
      IsLinearSASolution A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ (xStar yStar) yStar ∧
      Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar yStar)) ∧
      Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar) := by
    filter_upwards [hfast_ae, hy_ae] with ω hfast ⟨yStar, hyStar, hy_lim⟩
    have hsol_star : IsLinearSASolution A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ (xStar yStar) yStar := by
      rw [isLinearSASolution_iff_schurComplement hA₁₁]; refine ⟨rfl, ?_⟩
      have h0 : g_lin (xStar yStar) yStar - yStar = 0 := sub_eq_zero.mpr hyStar
      dsimp only [g_lin, linearSlowStepOp, xStar, T₂₁, T₂₂] at h0
      rw [schurComplement_residual_eq, sub_sub_cancel_left, neg_eq_zero, smul_eq_zero] at h0
      exact h0.resolve_left (div_ne_zero two_ne_zero hlΔ_pos.ne')
    exact ⟨yStar, hsol_star, by
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
        (tendsto_zero_iff_norm_tendsto_zero.mpr hfast).add
          ((hxStar_cont.tendsto yStar).comp hy_lim), hy_lim⟩
  refine ⟨⟨C₁', 2 * ‖T₂₁‖ ^ 2 * C₁' + 2 * (lΔ / 2) ^ 2 * C₂', hC₁', by positivity, fun k ↦ ?_⟩,
    hfast_ae, hsol_ae,
    hsol_ae.mono fun ω ⟨yStar, hsol_star, hx_lim, hy_lim⟩ ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_iff_dist_tendsto_zero.mp (hx_lim.prodMk_nhds hy_lim))
        (fun _ ↦ Metric.infDist_nonneg) fun _ ↦ Metric.infDist_le_dist_of_mem hsol_star⟩
  refine ⟨(hbd k).1, ?_⟩
  have hxStar_L2 : MemLp (fun ω ↦ xStar (y k ω)) 2 P :=
    (Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap.comp_memLp'
      ((memLp_const b₁).sub (T₁₂.comp_memLp' (hxy_L2 k).2))
  have hint_le :=
    slow_residual_sq_integral_le T₂₁ T₂₂ b₂ hlΔ_pos (hxy_L2 k).1 hxStar_L2 (hxy_L2 k).2
  have hdiv_le : C₁' / ((k : ℝ) + 1) ^ a ≤ C₁' / ((k : ℝ) + 1) ^ (1 - b) :=
    div_le_div_of_nonneg_left hC₁'.le (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith [hstep.half_lt_a, hstep.a_lt_b]))
  have hsq1 : 0 ≤ 2 * ‖T₂₁‖ ^ 2 := by positivity
  have hsq2 : 0 ≤ 2 * (lΔ / 2) ^ 2 := by positivity
  exact hint_le.trans <| (add_le_add (mul_le_mul_of_nonneg_left ((hbd k).1.trans hdiv_le) hsq1)
    (mul_le_mul_of_nonneg_left (hbd k).2 hsq2)).trans_eq (by ring)

/-- **Corollary**: for any coupled linear system `A₁₁ x + A₁₂ y = b₁`,
`A₂₁ x + A₂₂ y = b₂` satisfying Assumption `\ref{assu:linear}` (`A₁₁.PosDef`, nonzero positive
semidefinite Schur complement `Δ = A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂`, and solvability) and any
`0 < ε < 1 / 4`, there exist step-size parameters `α > 0`, `β > 0`, `K₁ ≥ 1` (depending only on
the system matrices and `ε`) such that for every probability space, `L²` initialization, and
`IsLinearSANoise` estimates, the linear two-time-scale iteration with
`α_k = α / (k + K₁)^{1/2 + 0.66 ε}` and `β_k = β / (k + K₁)^{3/4 + ε}` satisfies
`𝔼[‖x_k - x*(y_k)‖^2] ≤ C₁ / (k + 1)^{1/2}`,
`𝔼[‖A₂₁ x_k + A₂₂ y_k - b₂‖^2] ≤ C₂ / (k + 1)^{1/4 - ε}`, and almost-sure convergence to the
solution set of `\ref{system-linear}`. -/
theorem corollary_linear {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A₁₁ : Matrix ι₁ ι₁ ℝ} {A₁₂ : Matrix ι₁ ι₂ ℝ}
    {A₂₁ : Matrix ι₂ ι₁ ℝ} {A₂₂ : Matrix ι₂ ι₂ ℝ}
    {b₁ : EuclideanSpace ℝ ι₁} {b₂ : EuclideanSpace ℝ ι₂}
    (hA₁₁ : A₁₁.PosDef)
    (hΔ_psd : (schurComplement A₁₁ A₁₂ A₂₁ A₂₂).PosSemidef)
    (hΔ_ne : schurComplement A₁₁ A₁₂ A₂₁ A₂₂ ≠ 0)
    (hsol : ∃ x₀ y₀, IsLinearSASolution A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ x₀ y₀)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ α β K₁ : ℝ, 0 < α ∧ 0 < β ∧ 1 ≤ K₁ ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℕ mΩ)
        (Ã₁₁ : ℕ → Ω → Matrix ι₁ ι₁ ℝ) (Ã₁₂ : ℕ → Ω → Matrix ι₁ ι₂ ℝ)
        (Ã₂₁ : ℕ → Ω → Matrix ι₂ ι₁ ℝ) (Ã₂₂ : ℕ → Ω → Matrix ι₂ ι₂ ℝ)
        (bNoisy₁ : ℕ → Ω → EuclideanSpace ℝ ι₁) (bNoisy₂ : ℕ → Ω → EuclideanSpace ℝ ι₂)
        (x : ℕ → Ω → EuclideanSpace ℝ ι₁) (y : ℕ → Ω → EuclideanSpace ℝ ι₂) (c₃ : ℝ),
        IsLinearSANoise A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ Ã₁₁ Ã₁₂ Ã₂₁ Ã₂₂ bNoisy₁ bNoisy₂ c₃ ℱ P →
        StronglyMeasurable[ℱ 0] (x 0) → MemLp (x 0) 2 P →
        StronglyMeasurable[ℱ 0] (y 0) → MemLp (y 0) 2 P →
        (∀ k ω, x (k + 1) ω = x k ω + polyStepSize α K₁ (1 / 2 + (66 / 100) * ε) k •
          (bNoisy₁ k ω - (Matrix.toEuclideanLin (Ã₁₁ k ω)).toContinuousLinearMap (x k ω) -
            (Matrix.toEuclideanLin (Ã₁₂ k ω)).toContinuousLinearMap (y k ω))) →
        (∀ k ω, y (k + 1) ω = y k ω + polyStepSize β K₁ (3 / 4 + ε) k •
          (bNoisy₂ k ω - (Matrix.toEuclideanLin (Ã₂₁ k ω)).toContinuousLinearMap (x k ω) -
            (Matrix.toEuclideanLin (Ã₂₂ k ω)).toContinuousLinearMap (y k ω))) →
        let xStar := linearFastFixedPoint A₁₁ A₁₂ b₁
        (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
          ∫ ω, ‖x k ω - xStar (y k ω)‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
          ∫ ω, ‖(Matrix.toEuclideanLin A₂₁).toContinuousLinearMap (x k ω) +
            (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap (y k ω) - b₂‖ ^ 2 ∂P ≤
            C₂ / ((k : ℝ) + 1) ^ (1 / 4 - ε)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xStar (y k ω)‖) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂P, ∃ yStar : EuclideanSpace ℝ ι₂,
          IsLinearSASolution A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ (xStar yStar) yStar ∧
          Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar yStar)) ∧
          Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
        ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (x k ω, y k ω)
          {p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ |
            IsLinearSASolution A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ p.1 p.2}) atTop (𝓝 0) := by
  obtain ⟨lmin, lmax, hlmin_pos, hlmin_le_lmax, hA₁₁_coerc, hA₁₁_lip, _, _, _, _⟩ :=
    exists_spectral_bounds_of_posDef hA₁₁
  obtain ⟨lΔ, hlΔ_pos, _, hΔ_coc_clm⟩ :=
    exists_cocoercive_add_const_of_posSemidef hΔ_psd hΔ_ne
      ((Matrix.toEuclideanLin A₂₁).toContinuousLinearMap
        ((Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap b₁) - b₂)
  have hΔ_coc : IsCocoercive (1 / lΔ) (fun v : EuclideanSpace ℝ ι₂ ↦
      (Matrix.toEuclideanLin (schurComplement A₁₁ A₁₂ A₂₁ A₂₂)).toContinuousLinearMap v +
        ((Matrix.toEuclideanLin A₂₁).toContinuousLinearMap
          ((Matrix.toEuclideanLin A₁₁⁻¹).toContinuousLinearMap b₁) - b₂)) := by
    simpa only [toEuclideanCLM_eq_toContinuousLinearMap] using hΔ_coc_clm
  set μ : ℝ := Real.sqrt (1 - lmin ^ 2 / lmax ^ 2)
  set L : ℝ := 1 + (lmin / lmax ^ 2) * (lmax +
      ‖(Matrix.toEuclideanLin A₁₂).toContinuousLinearMap‖) +
    (2 / lΔ) * (‖(Matrix.toEuclideanLin A₂₁).toContinuousLinearMap‖ +
      ‖(Matrix.toEuclideanLin A₂₂).toContinuousLinearMap‖)
  have hlmax_pos : 0 < lmax := hlmin_pos.trans_le hlmin_le_lmax
  have hμ1 : μ < 1 := by
    dsimp only [μ]; rw [Real.sqrt_lt' zero_lt_one]
    have hfrac : 0 < lmin ^ 2 / lmax ^ 2 :=
      div_pos (sq_pos_of_pos hlmin_pos) (sq_pos_of_pos hlmax_pos)
    linarith
  set α' : ℝ := 1 / 2
  set β' : ℝ := min (1 / 4) ((1 - μ) * α' / (2 * L ^ 2 + 1))
  have hβ'_pos : 0 < β' := lt_min (by norm_num) (div_pos (mul_pos (sub_pos.mpr hμ1) (by norm_num))
    (by positivity))
  have hβ'_le_q : β' ≤ 1 / 4 := min_le_left _ _
  have hβ'2α'3 : β' ^ 2 ≤ α' ^ 3 :=
    (pow_le_pow_left₀ hβ'_pos.le hβ'_le_q 2).trans (by dsimp only [α']; norm_num)
  have hβα' : 2 * L ^ 2 * β' ≤ (1 - μ) * α' := by
    have hmul : β' * (2 * L ^ 2 + 1) ≤ (1 - μ) * α' :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [sq_nonneg L]
  set a : ℝ := 1 / 2 + (66 / 100) * ε
  set b : ℝ := 3 / 4 + ε
  set K₁ : ℝ := max 1
    (max ((2 * a / ((1 - μ) * α')) ^ (1 / (1 - a))) ((2 * b / β') ^ (1 / (1 - b))))
  set α : ℝ := α' * (lmin / lmax ^ 2); set β : ℝ := β' * (2 / lΔ)
  have hα_eq : α * (lmax ^ 2 / lmin) = α' := by
    dsimp only [α]; field_simp [hlmin_pos.ne', hlmax_pos.ne']
  have hβ_eq : β * (lΔ / 2) = β' := by dsimp only [β]; field_simp [hlΔ_pos.ne']
  have hstep : IsMainStepSize (α * (lmax ^ 2 / lmin)) (β * (lΔ / 2)) a b K₁ := by
    rw [hα_eq, hβ_eq]
    exact isMainStepSize_optimal_66 hε0 hε1 (by norm_num) le_rfl hβ'_pos
      (hβ'_le_q.trans (by norm_num)) hβ'2α'3 (le_max_left _ _)
  refine ⟨α, β, K₁, mul_pos (by norm_num) (div_pos hlmin_pos (sq_pos_of_pos hlmax_pos)),
    mul_pos hβ'_pos (div_pos two_pos hlΔ_pos), le_max_left _ _,
    fun P _ ℱ Ã₁₁ Ã₁₂ Ã₂₁ Ã₂₂ bNoisy₁ bNoisy₂ x y c₃
      hnoise hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec ↦ ?_⟩
  obtain ⟨⟨C₁, C₂, hC₁, hC₂, hbd⟩, hfast_ae, hy_ae, hdist_ae⟩ :=
    linearSA_convergence hA₁₁ hsol hlmin_pos hlmin_le_lmax hA₁₁_coerc hA₁₁_lip hlΔ_pos hΔ_coc
      hnoise hstep (by rw [hα_eq, hβ_eq]; exact hβα')
      (by rw [hα_eq, hβ_eq]; exact le_max_right _ _)
      hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec
  refine ⟨⟨C₁, C₂, hC₁, hC₂, fun k ↦ ⟨rate_half_le_of_le hC₁.le (by dsimp only [a]; linarith)
    (fun j ↦ (hbd j).1) k, ?_⟩⟩, hfast_ae, hy_ae, hdist_ae⟩
  simpa only [show 1 - b = 1 / 4 - ε by dsimp only [b]; ring] using (hbd k).2

end MainLinearSA

/-! ### 4. Nontrivial Non-Vacuity Witness -/

section Witness

private noncomputable def linearFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def linearFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_linearFairCoinMeasure :
    IsProbabilityMeasure linearFairCoinMeasure where
  measure_univ := by simp [linearFairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_linearFairCoinMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (φ : Bool → E) :
    ∫ b, φ b ∂linearFairCoinMeasure = (1 / 2 : ℝ) • φ true + (1 / 2 : ℝ) • φ false := by
  rw [linearFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    show (2⁻¹ : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num [ENNReal.toReal_inv]]

private def linearRademacherSign : ℕ → Bool → ℝ
  | 0, false => -1 | 0, true => 1 | _ + 1, _ => 0

private lemma stronglyMeasurable_bool_top {E : Type*} [NormedAddCommGroup E] (f : Bool → E) :
    StronglyMeasurable[⊤] f := by
  have heq : f = Set.piecewise {true} (fun _ ↦ f true) (fun _ ↦ f false) := by
    ext b; cases b <;> simp [Set.piecewise]
  rw [heq]; exact stronglyMeasurable_const.piecewise trivial stronglyMeasurable_const

private lemma isMartingaleDifference_rademacher_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (v : E) :
    IsMartingaleDifference (fun k ω ↦ linearRademacherSign k ω • v)
      linearFairCoinFiltration linearFairCoinMeasure := by
  let : IsProbabilityMeasure linearFairCoinMeasure := isProbabilityMeasure_linearFairCoinMeasure
  rw [isMartingaleDifference_iff]
  refine ⟨fun _ ↦ stronglyMeasurable_bool_top _, fun n ↦ Integrable.of_bound
      (stronglyMeasurable_bool_top _).aestronglyMeasurable
      (max ‖linearRademacherSign n true • v‖ ‖linearRademacherSign n false • v‖)
      (ae_of_all _ fun b ↦ by cases b <;> simp), fun n ↦ ?_⟩
  cases n with
  | zero =>
    change linearFairCoinMeasure[fun ω ↦ linearRademacherSign 0 ω • v | ⊥] =ᵐ[linearFairCoinMeasure]
      0
    rw [condExp_bot]; refine ae_of_all _ fun _ ↦ ?_
    dsimp only; rw [Pi.zero_apply, integral_linearFairCoinMeasure]
    simp only [linearRademacherSign]; module
  | succ k =>
    rw [show (fun ω ↦ linearRademacherSign (k + 1) ω • v) = 0 from
      by ext; simp [linearRademacherSign], condExp_zero]

private lemma memLp_bool_two {E : Type*} [NormedAddCommGroup E] (f : Bool → E) :
    MemLp f 2 linearFairCoinMeasure := by
  let : IsProbabilityMeasure linearFairCoinMeasure := isProbabilityMeasure_linearFairCoinMeasure
  exact MemLp.of_bound (stronglyMeasurable_bool_top f).aestronglyMeasurable
    (max ‖f true‖ ‖f false‖) (ae_of_all _ fun b ↦ by cases b <;> simp)

private lemma condExp_rademacher_smul_var {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (hv : ‖v‖ ≤ 1) (k : ℕ) :
    linearFairCoinMeasure[fun ω ↦ ‖linearRademacherSign k ω • v‖ ^ 2 |
      linearFairCoinFiltration k] ≤ᵐ[linearFairCoinMeasure] fun _ ↦ (1 : ℝ) := by
  let : IsProbabilityMeasure linearFairCoinMeasure := isProbabilityMeasure_linearFairCoinMeasure
  have hpt : (fun ω ↦ ‖linearRademacherSign k ω • v‖ ^ 2) ≤ fun _ ↦ (1 : ℝ) := fun ω ↦ by
    dsimp only; rw [norm_smul, mul_pow]
    have hs : ‖linearRademacherSign k ω‖ ^ 2 ≤ 1 := by
      cases k with
      | zero => cases ω <;> norm_num [linearRademacherSign]
      | succ _ => norm_num [linearRademacherSign]
    nlinarith [norm_nonneg v, sq_nonneg ‖linearRademacherSign k ω‖, sq_nonneg ‖v‖]
  filter_upwards [condExp_mono Integrable.of_finite Integrable.of_finite (ae_of_all _ hpt)]
    with ω hω
  rwa [condExp_const (linearFairCoinFiltration.le k) (1 : ℝ)] at hω

private lemma opNorm_toEuclideanLin_one_le (n : ℕ) :
    ‖(Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)).toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [show (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)).toContinuousLinearMap u = u
      from by ext i; simp [Matrix.toEuclideanLin], one_mul]

private def witnessA₂₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0

private noncomputable def linearWitnessIter (α β K₁ : ℝ) :
    ℕ → Bool → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)
  | 0, _ => (PiLp.single 2 (0 : Fin 1) (1 : ℝ),
      PiLp.single 2 (0 : Fin 2) (1 : ℝ) + PiLp.single 2 (1 : Fin 2) (1 : ℝ))
  | k + 1, ω =>
    let xy := linearWitnessIter α β K₁ k ω; let r := linearRademacherSign k ω
    let αk := polyStepSize α K₁ (1 / 2 + (66 / 100) * (1 / 8 : ℝ)) k
    let βk := polyStepSize β K₁ (3 / 4 + (1 / 8 : ℝ)) k
    let bNoisy₁ := r • PiLp.single 2 (0 : Fin 1) (1 : ℝ)
    let bNoisy₂ := r • PiLp.single 2 (0 : Fin 2) (1 : ℝ)
    let Ã₁₁ := (1 : Matrix (Fin 1) (Fin 1) ℝ) + r • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Ã₂₂ := witnessA₂₂ + r • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (xy.1 + αk • (bNoisy₁ - (Matrix.toEuclideanLin Ã₁₁).toContinuousLinearMap xy.1),
     xy.2 + βk • (bNoisy₂ - (Matrix.toEuclideanLin Ã₂₂).toContinuousLinearMap xy.2))

/-- Non-vacuity witness for `corollary_linear` on `ι₁ = Fin 1`, `ι₂ = Fin 2` with
`A₁₁ = I₁`, `A₁₂ = 0`, `A₂₁ = 0`, and rank-deficient nonzero positive semidefinite
`Δ = A₂₂ = diag(1, 0)` (not positive definite; non-unique solution space `{0} × ({0} × ℝ)`),
subject to both nonzero multiplicative matrix noise and nonzero additive vector noise on `Bool`
with `ε = 1 / 8`. -/
theorem exists_nontrivial_linearSA_convergent :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (A₁₁ : Matrix (Fin 1) (Fin 1) ℝ) (A₁₂ : Matrix (Fin 1) (Fin 2) ℝ)
      (A₂₁ : Matrix (Fin 2) (Fin 1) ℝ) (A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
      (Ã₁₁ : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ) (Ã₂₂ : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ)
      (bNoisy₁ : ℕ → Bool → EuclideanSpace ℝ (Fin 1))
      (bNoisy₂ : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (x : ℕ → Bool → EuclideanSpace ℝ (Fin 1)) (y : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (C₁ C₂ : ℝ),
      IsProbabilityMeasure P ∧ A₁₁.PosDef ∧
      (schurComplement A₁₁ A₁₂ A₂₁ A₂₂).PosSemidef ∧
      schurComplement A₁₁ A₁₂ A₂₁ A₂₂ ≠ 0 ∧ ¬ (schurComplement A₁₁ A₁₂ A₂₁ A₂₂).PosDef ∧
      IsLinearSANoise A₁₁ A₁₂ A₂₁ A₂₂ 0 0 Ã₁₁ (fun _ _ ↦ 0) (fun _ _ ↦ 0) Ã₂₂
        bNoisy₁ bNoisy₂ 1 ℱ P ∧
      Ã₁₁ 0 ≠ (fun _ ↦ A₁₁) ∧ Ã₂₂ 0 ≠ (fun _ ↦ A₂₂) ∧
      bNoisy₁ 0 ≠ 0 ∧ bNoisy₂ 0 ≠ 0 ∧ 0 < C₁ ∧ 0 < C₂ ∧
      (∀ k : ℕ,
        ∫ ω, ‖x k ω - linearFastFixedPoint A₁₁ A₁₂ 0 (y k ω)‖ ^ 2 ∂P ≤
          C₁ / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
        ∫ ω, ‖(Matrix.toEuclideanLin A₂₁).toContinuousLinearMap (x k ω) +
          (Matrix.toEuclideanLin A₂₂).toContinuousLinearMap (y k ω) - 0‖ ^ 2 ∂P ≤
          C₂ / ((k : ℝ) + 1) ^ (1 / 8 : ℝ)) ∧
      (∀ᵐ ω ∂P, ∃ yStar : EuclideanSpace ℝ (Fin 2),
        IsLinearSASolution A₁₁ A₁₂ A₂₁ A₂₂ 0 0
          (linearFastFixedPoint A₁₁ A₁₂ 0 yStar) yStar ∧
        Tendsto (fun k ↦ x k ω) atTop (𝓝 (linearFastFixedPoint A₁₁ A₁₂ 0 yStar)) ∧
        Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) := by
  let : IsProbabilityMeasure linearFairCoinMeasure := isProbabilityMeasure_linearFairCoinMeasure
  let A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let A₁₂ : Matrix (Fin 1) (Fin 2) ℝ := 0
  let A₂₁ : Matrix (Fin 2) (Fin 1) ℝ := 0; let A₂₂ : Matrix (Fin 2) (Fin 2) ℝ := witnessA₂₂
  have hA₁₁ : A₁₁.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_one, fun {v} hv ↦ by
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i; exact h0)
      simp only [A₁₁, Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, star_trivial]; exact mul_self_pos.mpr hv0⟩
  have hΔ_eq : schurComplement A₁₁ A₁₂ A₂₁ A₂₂ = A₂₂ := by simp [schurComplement_def, A₁₂, A₂₁]
  have hA₂₂_psd : A₂₂.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂₂, witnessA₂₂], fun v ↦ by
      simpa [A₂₂, witnessA₂₂, dotProduct, Fin.sum_univ_two, Matrix.mulVec] using
        mul_self_nonneg (v 0)⟩
  have hA₂₂_ne : A₂₂ ≠ 0 := fun h0 ↦ by
    have h00 : A₂₂ 0 0 = 0 := by rw [h0]; rfl
    simp [A₂₂, witnessA₂₂] at h00
  have hA₂₂_not_pd : ¬ A₂₂.PosDef := fun hpd ↦ by
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 (x := Pi.single 1 (1 : ℝ))
      (fun h0 ↦ by have h1 := congr_fun h0 1; simp at h1)
    simp [A₂₂, witnessA₂₂, dotProduct, Fin.sum_univ_two, Matrix.mulVec] at hpos
  have hΔ_psd : (schurComplement A₁₁ A₁₂ A₂₁ A₂₂).PosSemidef := by rwa [hΔ_eq]
  have hΔ_ne : schurComplement A₁₁ A₁₂ A₂₁ A₂₂ ≠ 0 := by rwa [hΔ_eq]
  have hΔ_not_pd : ¬ (schurComplement A₁₁ A₁₂ A₂₁ A₂₂).PosDef := by rwa [hΔ_eq]
  obtain ⟨α, β, K₁, _, _, _, hcor⟩ := corollary_linear (b₁ := 0) (b₂ := 0) hA₁₁ hΔ_psd hΔ_ne
    ⟨0, 0, by simp [isLinearSASolution_iff]⟩ (ε := 1 / 8) (by norm_num) (by norm_num)
  let e₁ : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (1 : ℝ)
  let e₂ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  have he₁_le : ‖e₁‖ ≤ 1 := by simp [e₁, PiLp.norm_single]
  have he₂_le : ‖e₂‖ ≤ 1 := by simp [e₂, PiLp.norm_single]
  let Ã₁₁ : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ :=
    fun k ω ↦ A₁₁ + linearRademacherSign k ω • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let Ã₂₂ : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ω ↦ A₂₂ + linearRademacherSign k ω • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let bNoisy₁ : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ linearRademacherSign k ω • e₁
  let bNoisy₂ : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ linearRademacherSign k ω • e₂
  let x : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ (linearWitnessIter α β K₁ k ω).1
  let y : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ (linearWitnessIter α β K₁ k ω).2
  have hÃ₁₁_pt (k : ℕ) (ω : Bool) : (Matrix.toEuclideanLin (Ã₁₁ k ω - A₁₁)).toContinuousLinearMap =
      linearRademacherSign k ω •
        (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)).toContinuousLinearMap := by
    ext u i; simp [Ã₁₁, add_sub_cancel_left, Matrix.toEuclideanLin]
  have hÃ₂₂_pt (k : ℕ) (ω : Bool) : (Matrix.toEuclideanLin (Ã₂₂ k ω - A₂₂)).toContinuousLinearMap =
      linearRademacherSign k ω •
        (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)).toContinuousLinearMap := by
    ext u i; simp [Ã₂₂, add_sub_cancel_left, Matrix.toEuclideanLin]
  have hzero_ce (k : ℕ) : linearFairCoinMeasure[fun _ : Bool ↦ (0 : ℝ) |
      linearFairCoinFiltration k] ≤ᵐ[linearFairCoinMeasure] fun _ ↦ (1 : ℝ) := by
    change linearFairCoinMeasure[(0 : Bool → ℝ) |
      linearFairCoinFiltration k] ≤ᵐ[linearFairCoinMeasure] _
    rw [condExp_zero]; exact ae_of_all _ fun _ ↦ zero_le_one
  have h012_pt : (Matrix.toEuclideanLin ((0 : Matrix (Fin 1) (Fin 2) ℝ) - A₁₂)
      |>.toContinuousLinearMap) = 0 := by simp [A₁₂]
  have h021_pt : (Matrix.toEuclideanLin ((0 : Matrix (Fin 2) (Fin 1) ℝ) - A₂₁)
      |>.toContinuousLinearMap) = 0 := by simp [A₂₁]
  have hnoise : IsLinearSANoise A₁₁ A₁₂ A₂₁ A₂₂ 0 0 Ã₁₁ (fun _ _ ↦ 0) (fun _ _ ↦ 0) Ã₂₂
      bNoisy₁ bNoisy₂ 1 linearFairCoinFiltration linearFairCoinMeasure :=
    ⟨(funext₂ hÃ₁₁_pt) ▸ isMartingaleDifference_rademacher_smul _,
     (funext₂ fun _ _ ↦ h012_pt) ▸ isMartingaleDifference_zero _ _,
     (funext₂ fun _ _ ↦ h021_pt) ▸ isMartingaleDifference_zero _ _,
     (funext₂ hÃ₂₂_pt) ▸ isMartingaleDifference_rademacher_smul _,
     by simpa only [sub_zero] using isMartingaleDifference_rademacher_smul e₁,
     by simpa only [sub_zero] using isMartingaleDifference_rademacher_smul e₂,
     fun _ ↦ memLp_bool_two _, fun _ ↦ memLp_bool_two _, fun _ ↦ memLp_bool_two _,
     fun _ ↦ memLp_bool_two _, fun _ ↦ memLp_bool_two _, fun _ ↦ memLp_bool_two _,
     fun k ↦ by simp_rw [hÃ₁₁_pt k]; exact
       condExp_rademacher_smul_var _ (opNorm_toEuclideanLin_one_le 1) k,
     fun k ↦ by simp_rw [h012_pt, norm_zero, zero_pow two_ne_zero]; exact hzero_ce k,
     fun k ↦ by simp_rw [h021_pt, norm_zero, zero_pow two_ne_zero]; exact hzero_ce k,
     fun k ↦ by simp_rw [hÃ₂₂_pt k]; exact
       condExp_rademacher_smul_var _ (opNorm_toEuclideanLin_one_le 2) k,
     fun k ↦ by simpa only [sub_zero] using condExp_rademacher_smul_var e₁ he₁_le k,
     fun k ↦ by simpa only [sub_zero] using condExp_rademacher_smul_var e₂ he₂_le k⟩
  obtain ⟨⟨C₁, C₂, hC₁, hC₂, hbd⟩, _, hy_ae, _⟩ :=
    hcor linearFairCoinMeasure linearFairCoinFiltration Ã₁₁ (fun _ _ ↦ 0) (fun _ _ ↦ 0) Ã₂₂
      bNoisy₁ bNoisy₂ x y 1 hnoise
      (stronglyMeasurable_const : StronglyMeasurable[linearFairCoinFiltration 0] (x 0))
      (memLp_const _)
      (stronglyMeasurable_const : StronglyMeasurable[linearFairCoinFiltration 0] (y 0))
      (memLp_const _)
      (fun k ω ↦ by dsimp only [x, y, linearWitnessIter, Ã₁₁, bNoisy₁, A₁₁, A₁₂, e₁]; simp)
      (fun k ω ↦ by dsimp only [x, y, linearWitnessIter, Ã₂₂, bNoisy₂, A₂₁, A₂₂, e₂]; simp)
  simp_rw [show (1 / 4 : ℝ) - (1 / 8 : ℝ) = 1 / 8 by norm_num] at hbd
  refine ⟨linearFairCoinMeasure, linearFairCoinFiltration, A₁₁, A₁₂, A₂₁, A₂₂,
    Ã₁₁, Ã₂₂, bNoisy₁, bNoisy₂, x, y, C₁, C₂,
    isProbabilityMeasure_linearFairCoinMeasure, hA₁₁, hΔ_psd, hΔ_ne, hΔ_not_pd, hnoise,
    fun h0 ↦ by
      have h := congr_fun (congr_fun (congr_fun h0 true) 0) 0
      rw [show Ã₁₁ 0 true 0 0 = 2 by simp [Ã₁₁, A₁₁, linearRademacherSign]; norm_num,
        show A₁₁ 0 0 = 1 by simp [A₁₁]] at h; norm_num at h,
    fun h0 ↦ by
      have h := congr_fun (congr_fun (congr_fun h0 true) 0) 0
      rw [show Ã₂₂ 0 true 0 0 = 2 by simp [Ã₂₂, A₂₂, witnessA₂₂, linearRademacherSign]; norm_num,
        show A₂₂ 0 0 = 1 by simp [A₂₂, witnessA₂₂]] at h; norm_num at h,
    fun h0 ↦ by
      have h := congr_arg (fun f ↦ (f true).ofLp 0) h0
      simp [bNoisy₁, e₁, linearRademacherSign] at h,
    fun h0 ↦ by
      have h := congr_arg (fun f ↦ (f true).ofLp 0) h0
      simp [bNoisy₂, e₂, linearRademacherSign] at h,
    hC₁, hC₂, hbd, hy_ae⟩

end Witness

end Papers.arxiv_2501_10806
