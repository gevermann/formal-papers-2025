module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malena Sabaté Landman, Yuji Nakatsukasa,
   "Randomized flexible Krylov methods for $\ell_p$ regularization", arXiv:2510.11237v1,
   https://arxiv.org/abs/2510.11237v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2510_11237.Defs
public import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quadratic Tangent Majorization, MM Monotonicity, and Sketch-to-Precondition for IRN

Mathematical results for Sections 2, 2.1, 3, and 4 of Malena Sabaté Landman and Yuji
Nakatsukasa, *Randomized flexible Krylov methods for $\ell_p$ regularization*
(`arXiv:2510.11237`):

- **Quadratic tangent majorization (Section 2)**: scalar concavity tangent inequality for
  $u \mapsto \frac{2}{p}(u + \tau^2)^{p/2}$ when $p \in (0, 2]$, global majorization
  $f^{p,\tau}(\mathbf{x}) \le Q_k^{p,\tau}(\mathbf{x})$, and matching Fréchet derivatives at
  $\mathbf{x}_0$.
- **Unique minimizer & MM descent (`alg:MM`)**: equivalence of minimizing $Q_k^{p,\tau}$ to a
  shifted standard-form Tikhonov problem, existence and uniqueness of the global minimizer, and
  monotone descent of $f^{p,\tau}$ at any majorant minimizer.
- **Reweighted standard form & GCV residual identity (`eq:reweighted_std`, Section 2.1)**:
  iff characterization of majorant minimizers and residual identity for generalized
  cross-validation.
- **Leverage-score sampling unbiasedness (Section 3)**: exact unbiasedness
  $\mathbb{E}[\mathbf{S}^T \mathbf{S}] = \mathbf{I}_m$ of multinomial leverage-score row
  sampling.
- **Augmented least-squares & sketch-to-precondition (`sec:precIRN`, `alg:sketch-prec`)**:
  augmented Tikhonov least-squares equivalence, partly exact sketching, Cholesky existence and
  Gram matrix reuse across IRN weights, $(1 \pm \varepsilon)^{-1}$ spectral conditioning of
  the right-preconditioned augmented system, and Algorithm 3 (`sketchPrecIrnStep`,
  `sketchPrecIrnIter`).

## Main declarations

- `Papers.«arxiv-2510.11237».scalar_rpow_half_le_tangent`,
  `Papers.«arxiv-2510.11237».smoothedObjective_le_quadraticMajorant`,
  `Papers.«arxiv-2510.11237».fderiv_quadraticMajorant_eq`, and
  `Papers.«arxiv-2510.11237».isQuadraticTangentMajorant_quadraticMajorant`: quadratic tangent
  majorization of $f^{p,\tau}$ by $Q_k^{p,\tau}$.
- `Papers.«arxiv-2510.11237».quadraticMajorant_eq_tikhonov_shift`,
  `Papers.«arxiv-2510.11237».existsUnique_isMin_quadraticMajorant`,
  `Papers.«arxiv-2510.11237».smoothedObjective_le_of_isMin_quadraticMajorant`,
  `Papers.«arxiv-2510.11237».isMin_quadraticMajorant_iff_isLeast_tikhonovObjective`, and
  `Papers.«arxiv-2510.11237».gcv_residual_eq`: reweighted standard-form equivalence, unique
  majorant minimizer, MM objective descent, and GCV residual identity.
- `Papers.«arxiv-2510.11237».leverageSampling_unbiased`: unbiasedness of multinomial
  leverage-score row sampling.
- `Papers.«arxiv-2510.11237».augmentedMatrix`, `Papers.«arxiv-2510.11237».augmentedRhs`,
  `Papers.«arxiv-2510.11237».norm_augmentedMatrix_sub_sq`,
  `Papers.«arxiv-2510.11237».partly_exact_sketch_mul`,
  `Papers.«arxiv-2510.11237».posDef_sketchedGram_add_smul_one`,
  `Papers.«arxiv-2510.11237».exists_cholesky_sketchedGram`,
  `Papers.«arxiv-2510.11237».sketchedGram_reuse_eq`,
  `Papers.«arxiv-2510.11237».sketchPrec_preconditioned_conditioning`,
  `Papers.«arxiv-2510.11237».sketchPrecIrnStep`, and
  `Papers.«arxiv-2510.11237».sketchPrecIrnIter`: sketch-to-precondition (`alg:sketch-prec`).

## Source correspondence

- `main_arxiv.tex` (`arXiv:2510.11237`), Section 2 (`eq:smooth_weights`, `eq:majorant`,
  `eq:smoothed`, `alg:MM`, `eq:reweighted_std`).
- `main_arxiv.tex` (`arXiv:2510.11237`), Section 2.1 (`eq:rep_param_optim`, `G(λ)`).
- `main_arxiv.tex` (`arXiv:2510.11237`), Section 3 (`eq:subspace_embedding`, leverage scores).
- `main_arxiv.tex` (`arXiv:2510.11237`), Section 4 (`sec:precIRN`, `eq:reweighted_std_LS`,
  `eq:chol`, `alg:sketch-prec`).
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2510_11237

/-! ### Quadratic Tangent Majorization (Section 2) -/

section Majorization

/-- Scalar tangent upper bound for the concave function `t ↦ (2 / p) * (t + τ ^ 2) ^ (p / 2)` on
`[0, ∞)` when `p ∈ (0, 2]` and `τ ≠ 0`. -/
theorem scalar_rpow_half_le_tangent {p τ u u₀ : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) (hτ : τ ≠ 0) (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀) :
    (2 / p) * (u + τ ^ 2) ^ (p / 2) ≤
      (u₀ + τ ^ 2) ^ ((p - 2) / 2) * u +
        ((2 / p) * (u₀ + τ ^ 2) ^ (p / 2) - (u₀ + τ ^ 2) ^ ((p - 2) / 2) * u₀) := by
  obtain ⟨hp0, hp2⟩ := hp
  let g : ℝ → ℝ := fun t ↦ (2 / p) * (t + τ ^ 2) ^ (p / 2)
  let g' : ℝ → ℝ := fun t ↦ (t + τ ^ 2) ^ ((p - 2) / 2)
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < t + τ ^ 2 := fun t ht ↦
    add_pos_of_nonneg_of_pos ht (sq_pos_of_ne_zero hτ)
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (g' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ s + τ ^ 2) 1 t := (hasDerivAt_id t).add_const (τ ^ 2)
    have h2 : HasDerivAt (fun s ↦ (s + τ ^ 2) ^ (p / 2))
        (1 * (p / 2) * (t + τ ^ 2) ^ (p / 2 - 1)) t :=
      h1.rpow_const (Or.inl (hpos t ht).ne')
    convert h2.const_mul (2 / p) using 1
    dsimp only [g']
    have hexp : p / 2 - 1 = (p - 2) / 2 := by ring
    rw [hexp]; field_simp [hp0.ne']
  have hantitone : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → g' t₂ ≤ g' t₁ := fun ht₁ hle ↦
    Real.rpow_le_rpow_of_nonpos (hpos _ ht₁) (by linarith) (by linarith)
  rcases lt_trichotomy u u₀ with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun t ht ↦ (hderiv t (hu.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (hu.trans ht.1.le))
    have hc_le : g' u₀ ≤ g' c := hantitone (hu.trans hc.1.le) hc.2.le
    rw [hslope] at hc_le
    have hmul : g' u₀ * (u₀ - u) ≤ g u₀ - g u := (le_div_iff₀ (sub_pos.mpr hlt)).mp hc_le
    change (u₀ + τ ^ 2) ^ ((p - 2) / 2) * (u₀ - u) ≤
      (2 / p) * (u₀ + τ ^ 2) ^ (p / 2) - (2 / p) * (u + τ ^ 2) ^ (p / 2) at hmul
    linarith
  · change (2 / p) * (u + τ ^ 2) ^ (p / 2) ≤
      (u + τ ^ 2) ^ ((p - 2) / 2) * u +
        ((2 / p) * (u + τ ^ 2) ^ (p / 2) - (u + τ ^ 2) ^ ((p - 2) / 2) * u)
    linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (fun t ht ↦ (hderiv t (hu₀.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (hu₀.trans ht.1.le))
    have hc_le : g' c ≤ g' u₀ := hantitone hu₀ hc.1.le
    rw [hslope] at hc_le
    have hmul : g u - g u₀ ≤ g' u₀ * (u - u₀) := (div_le_iff₀ (sub_pos.mpr hgt)).mp hc_le
    change (2 / p) * (u + τ ^ 2) ^ (p / 2) - (2 / p) * (u₀ + τ ^ 2) ^ (p / 2) ≤
      (u₀ + τ ^ 2) ^ ((p - 2) / 2) * (u - u₀) at hmul
    linarith

variable {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- Global majorization property (Section 2): for `p ∈ (0, 2]`, `τ ≠ 0`, and `0 ≤ lam`,
`smoothedObjective p τ A b Ψ lam x ≤ quadraticMajorant p τ A b Ψ lam x₀ x` for all `x₀, x`. -/
theorem smoothedObjective_le_quadraticMajorant {p τ lam : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) (hτ : τ ≠ 0) (hlam : 0 ≤ lam)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ)
    (x₀ x : EuclideanSpace ℝ n) :
    smoothedObjective p τ A b Ψ lam x ≤ quadraticMajorant p τ A b Ψ lam x₀ x := by
  rw [smoothedObjective_def, quadraticMajorant_def, quadraticMajorantConst_def,
    norm_smoothWeights_toEuclideanLin_sq, norm_smoothWeights_toEuclideanLin_sq]
  have h1 : (2 * lam / p) * ∑ i : k, (((Ψ.toEuclideanLin x).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) =
      lam * ∑ i : k, (2 / p) * (((Ψ.toEuclideanLin x).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) := by
    rw [← Finset.mul_sum]; ring
  have h2 : lam * ∑ i : k,
        (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
          ((Ψ.toEuclideanLin x).ofLp i) ^ 2 +
      ((2 * lam / p) * ∑ i : k, (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) -
        lam * ∑ i : k,
          (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
            ((Ψ.toEuclideanLin x₀).ofLp i) ^ 2) =
      lam * ∑ i : k,
        ((((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
            ((Ψ.toEuclideanLin x).ofLp i) ^ 2 +
          ((2 / p) * (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) -
            (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
              ((Ψ.toEuclideanLin x₀).ofLp i) ^ 2)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [h1, add_assoc, h2]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hlam) _
  exact scalar_rpow_half_le_tangent hp hτ (sq_nonneg _) (sq_nonneg _)

/-- Fréchet derivative of `quadraticMajorant` at the expansion point `x₀` matches that of
`smoothedObjective` at `x₀`. -/
theorem fderiv_quadraticMajorant_eq {p τ : ℝ} (hp : p ≠ 0) (hτ : τ ≠ 0)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ)
    (lam : ℝ) (x₀ : EuclideanSpace ℝ n) :
    fderiv ℝ (quadraticMajorant p τ A b Ψ lam x₀) x₀ =
      fderiv ℝ (smoothedObjective p τ A b Ψ lam) x₀ := by
  let LA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m := A.toEuclideanLin.toContinuousLinearMap
  let LΨ : k → (EuclideanSpace ℝ n →L[ℝ] ℝ) := fun i ↦
    (EuclideanSpace.proj i).comp Ψ.toEuclideanLin.toContinuousLinearMap
  have hfid : HasFDerivAt (fun x : EuclideanSpace ℝ n ↦ ‖A.toEuclideanLin x - b‖ ^ 2)
      (2 • (innerSL ℝ (LA x₀ - b)).comp LA) x₀ :=
    (LA.hasFDerivAt.sub_const b).norm_sq
  have hcoordSq : ∀ i : k,
      HasFDerivAt (fun x : EuclideanSpace ℝ n ↦ ((Ψ.toEuclideanLin x).ofLp i) ^ 2)
        ((2 * (Ψ.toEuclideanLin x₀).ofLp i) • LΨ i) x₀ := by
    intro i
    convert (LΨ i).hasFDerivAt.mul (LΨ i).hasFDerivAt using 1
    · ext x; simp [LΨ, sq]
    · simp [LΨ, two_mul, add_smul]
  let w : k → ℝ := fun i ↦ (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2)
  let Dpen : EuclideanSpace ℝ n →L[ℝ] ℝ :=
    lam • ∑ i : k, w i • ((2 * (Ψ.toEuclideanLin x₀).ofLp i) • LΨ i)
  have hQpen : HasFDerivAt
      (fun x : EuclideanSpace ℝ n ↦ lam * ∑ i : k, w i * ((Ψ.toEuclideanLin x).ofLp i) ^ 2)
      Dpen x₀ := by
    convert (HasFDerivAt.sum fun i _ ↦ (hcoordSq i).const_mul (w i)).const_mul lam using 1
    ext x; simp [Finset.sum_apply]
  have hQ : HasFDerivAt (quadraticMajorant p τ A b Ψ lam x₀)
      (2 • (innerSL ℝ (LA x₀ - b)).comp LA + Dpen) x₀ := by
    have hfun : quadraticMajorant p τ A b Ψ lam x₀ = fun x ↦
        ‖A.toEuclideanLin x - b‖ ^ 2 +
          (lam * ∑ i : k, w i * ((Ψ.toEuclideanLin x).ofLp i) ^ 2 +
            quadraticMajorantConst p τ Ψ lam x₀) := by
      ext x; rw [quadraticMajorant_def, norm_smoothWeights_toEuclideanLin_sq]; ring
    rw [hfun]; exact hfid.add (hQpen.add_const _)
  have hF : HasFDerivAt (smoothedObjective p τ A b Ψ lam)
      (2 • (innerSL ℝ (LA x₀ - b)).comp LA + Dpen) x₀ := by
    have hfun : smoothedObjective p τ A b Ψ lam = fun x ↦
        ‖A.toEuclideanLin x - b‖ ^ 2 +
          lam * ∑ i : k, (2 / p) * (((Ψ.toEuclideanLin x).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) := by
      ext x; rw [smoothedObjective_def, ← Finset.mul_sum]; ring
    rw [hfun]; refine hfid.add ?_
    have h1 : ∀ i : k, HasDerivAt (fun t : ℝ ↦ (2 / p) * t ^ (p / 2)) (w i)
        (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) := by
      intro i
      have hpos : 0 < ((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hτ)
      have hr : HasDerivAt (fun t : ℝ ↦ t ^ (p / 2))
          ((p / 2) * (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2 - 1))
          (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) :=
        Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
      convert hr.const_mul (2 / p) using 1
      dsimp only [w]; have hexp : p / 2 - 1 = (p - 2) / 2 := by ring
      rw [hexp]; field_simp [hp]
    have hterm : ∀ i : k,
        HasFDerivAt (fun x : EuclideanSpace ℝ n ↦
            (2 / p) * (((Ψ.toEuclideanLin x).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2))
          (w i • ((2 * (Ψ.toEuclideanLin x₀).ofLp i) • LΨ i)) x₀ := fun i ↦ by
      simpa only [Function.comp_def] using
        (h1 i).comp_hasFDerivAt x₀ ((hcoordSq i).add_const (τ ^ 2))
    convert (HasFDerivAt.sum fun i _ ↦ hterm i).const_mul lam using 1
    ext x; simp [Finset.sum_apply]
  rw [hQ.fderiv, hF.fderiv]

/-- `quadraticMajorant p τ A b Ψ lam x₀` is a genuine quadratic tangent majorant of
`smoothedObjective p τ A b Ψ lam` at `x₀` (Section 2, line 87). -/
theorem isQuadraticTangentMajorant_quadraticMajorant {p τ lam : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) (hτ : τ ≠ 0) (hlam : 0 ≤ lam)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    IsQuadraticTangentMajorant (smoothedObjective p τ A b Ψ lam)
      (quadraticMajorant p τ A b Ψ lam x₀) x₀ := by
  rw [isQuadraticTangentMajorant_def, isQuadraticMajorant_def]
  exact ⟨⟨smoothedObjective_le_quadraticMajorant hp hτ hlam A b Ψ x₀,
    quadraticMajorant_self p τ A b Ψ lam x₀⟩,
    fderiv_quadraticMajorant_eq hp.1.ne' hτ A b Ψ lam x₀⟩

end Majorization

/-! ### Unique Minimizer of `quadraticMajorant` & Reweighted Standard Form -/

section ReweightedTikhonov

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Left-inverse relation `(Ψ⁻¹ * W⁻¹) * (W * Ψ) = 1` for invertible `Ψ` and `τ ≠ 0`. -/
theorem changeOfVars_mul_inv (p : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    {Ψ : Matrix n n ℝ} (hΨ : IsUnit Ψ) (x₀ : EuclideanSpace ℝ n) :
    (Ψ⁻¹ * smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)) *
      (smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ) = 1 := by
  have hdet : IsUnit Ψ.det := (Matrix.isUnit_iff_isUnit_det Ψ).mp hΨ
  calc (Ψ⁻¹ * smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)) *
        (smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ)
    _ = Ψ⁻¹ * (smoothWeightsInv p τ (Ψ.toEuclideanLin x₀) *
          smoothWeights p τ (Ψ.toEuclideanLin x₀)) * Ψ := by simp only [Matrix.mul_assoc]
    _ = Ψ⁻¹ * Ψ := by rw [smoothWeightsInv_mul_smoothWeights p hτ, Matrix.mul_one]
    _ = 1 := Matrix.nonsing_inv_mul Ψ hdet

/-- Right-inverse relation `(W * Ψ) * (Ψ⁻¹ * W⁻¹) = 1` for invertible `Ψ` and `τ ≠ 0`. -/
theorem inv_mul_changeOfVars (p : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    {Ψ : Matrix n n ℝ} (hΨ : IsUnit Ψ) (x₀ : EuclideanSpace ℝ n) :
    (smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ) *
      (Ψ⁻¹ * smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)) = 1 := by
  have hdet : IsUnit Ψ.det := (Matrix.isUnit_iff_isUnit_det Ψ).mp hΨ
  calc (smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ) *
        (Ψ⁻¹ * smoothWeightsInv p τ (Ψ.toEuclideanLin x₀))
    _ = smoothWeights p τ (Ψ.toEuclideanLin x₀) * (Ψ * Ψ⁻¹) *
          smoothWeightsInv p τ (Ψ.toEuclideanLin x₀) := by simp only [Matrix.mul_assoc]
    _ = smoothWeights p τ (Ψ.toEuclideanLin x₀) *
          smoothWeightsInv p τ (Ψ.toEuclideanLin x₀) := by
        rw [Matrix.mul_nonsing_inv Ψ hdet, Matrix.mul_one]
    _ = 1 := smoothWeights_mul_smoothWeightsInv p hτ _

/-- Change-of-variables identity (`eq:reweighted_std`, lines 127–131): under `x = Ψ⁻¹ W_k⁻¹ s`,
`quadraticMajorant` equals the standard-form Tikhonov objective for `M = A * Ψ⁻¹ * W_k⁻¹` plus
the constant `quadraticMajorantConst`. -/
theorem quadraticMajorant_eq_tikhonov_shift (p : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {Ψ : Matrix n n ℝ} (hΨ : IsUnit Ψ)
    (lam : ℝ) (x₀ s : EuclideanSpace ℝ n) :
    let Winv := smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)
    let M := A * Ψ⁻¹ * Winv
    let x := (Ψ⁻¹ * Winv).toEuclideanLin s
    quadraticMajorant p τ A b Ψ lam x₀ x =
      M.tikhonovObjective b lam s + quadraticMajorantConst p τ Ψ lam x₀ := by
  intro Winv M x
  rw [quadraticMajorant_def, M.tikhonovObjective_def]
  have hAx : A.toEuclideanLin x = M.toEuclideanLin s := by
    dsimp only [x, M]; rw [← Matrix.mul_toEuclideanLin_apply, Matrix.mul_assoc]
  have hWx :
      (smoothWeights p τ (Ψ.toEuclideanLin x₀)).toEuclideanLin (Ψ.toEuclideanLin x) = s := by
    dsimp only [x, Winv]
    rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply,
      inv_mul_changeOfVars p hτ hΨ x₀]
    simp [Matrix.toEuclideanLin]
  rw [hAx, hWx]

/-- Equivalent form of `quadraticMajorant_eq_tikhonov_shift` expressed directly in `x` with
`s = (W_k * Ψ) x`. -/
theorem quadraticMajorant_eq_tikhonov_shift_of_x (p : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {Ψ : Matrix n n ℝ} (hΨ : IsUnit Ψ)
    (lam : ℝ) (x₀ x : EuclideanSpace ℝ n) :
    let W := smoothWeights p τ (Ψ.toEuclideanLin x₀)
    let Winv := smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)
    let M := A * Ψ⁻¹ * Winv
    quadraticMajorant p τ A b Ψ lam x₀ x =
      M.tikhonovObjective b lam ((W * Ψ).toEuclideanLin x) +
        quadraticMajorantConst p τ Ψ lam x₀ := by
  intro W Winv M
  have hx : x = (Ψ⁻¹ * Winv).toEuclideanLin ((W * Ψ).toEuclideanLin x) := by
    rw [← Matrix.mul_toEuclideanLin_apply, changeOfVars_mul_inv p hτ hΨ x₀]
    simp [Matrix.toEuclideanLin]
  conv_lhs => rw [hx]
  exact quadraticMajorant_eq_tikhonov_shift p hτ A b hΨ lam x₀ ((W * Ψ).toEuclideanLin x)

/-- Reweighted standard-form equivalence (`eq:reweighted_std`, lines 127–131): `x` is a global
minimizer of `quadraticMajorant p τ A b Ψ lam x₀` if and only if `s = (W_k * Ψ) x` is a global
minimizer of `M.tikhonovObjective b lam` for `M = A * Ψ⁻¹ * W_k⁻¹`. -/
theorem isMin_quadraticMajorant_iff_isLeast_tikhonovObjective (p : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {Ψ : Matrix n n ℝ} (hΨ : IsUnit Ψ)
    (lam : ℝ) (x₀ x : EuclideanSpace ℝ n) :
    (∀ y : EuclideanSpace ℝ n,
      quadraticMajorant p τ A b Ψ lam x₀ x ≤ quadraticMajorant p τ A b Ψ lam x₀ y) ↔
      let W := smoothWeights p τ (Ψ.toEuclideanLin x₀)
      let Winv := smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)
      let M := A * Ψ⁻¹ * Winv
      ∀ t : EuclideanSpace ℝ n,
        M.tikhonovObjective b lam ((W * Ψ).toEuclideanLin x) ≤ M.tikhonovObjective b lam t := by
  dsimp only
  set W := smoothWeights p τ (Ψ.toEuclideanLin x₀)
  set Winv := smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)
  set M := A * Ψ⁻¹ * Winv
  constructor
  · intro hmin t
    have h1 := hmin ((Ψ⁻¹ * Winv).toEuclideanLin t)
    have hx := quadraticMajorant_eq_tikhonov_shift_of_x p hτ A b hΨ lam x₀ x
    have ht := quadraticMajorant_eq_tikhonov_shift p hτ A b hΨ lam x₀ t
    dsimp only at hx ht; linarith
  · intro hmin y
    have h1 := hmin ((W * Ψ).toEuclideanLin y)
    have hx := quadraticMajorant_eq_tikhonov_shift_of_x p hτ A b hΨ lam x₀ x
    have hy := quadraticMajorant_eq_tikhonov_shift_of_x p hτ A b hΨ lam x₀ y
    dsimp only at hx hy; linarith

/-- Explicit global minimizer of `quadraticMajorant p τ A b Ψ lam x₀` when `IsUnit Ψ`, `τ ≠ 0`,
and `0 < lam`. -/
theorem quadraticMajorant_minimizer_isMin [DecidableEq m] (p : ℝ) {τ lam : ℝ}
    (hτ : τ ≠ 0) (hlam : 0 < lam)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {Ψ : Matrix n n ℝ} (hΨ : IsUnit Ψ)
    (x₀ : EuclideanSpace ℝ n) :
    let Winv := smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)
    let M := A * Ψ⁻¹ * Winv
    let xStar := (Ψ⁻¹ * Winv).toEuclideanLin ((M.tikhonovMatrix lam).toEuclideanLin b)
    ∀ x : EuclideanSpace ℝ n,
      quadraticMajorant p τ A b Ψ lam x₀ xStar ≤ quadraticMajorant p τ A b Ψ lam x₀ x := by
  intro Winv M xStar
  rw [isMin_quadraticMajorant_iff_isLeast_tikhonovObjective p hτ A b hΨ lam x₀ xStar]
  dsimp only; intro t
  have hs : (smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ).toEuclideanLin xStar =
      (M.tikhonovMatrix lam).toEuclideanLin b := by
    dsimp only [xStar, Winv]
    rw [← Matrix.mul_toEuclideanLin_apply, inv_mul_changeOfVars p hτ hΨ x₀]
    simp [Matrix.toEuclideanLin]
  rw [hs]; exact (M.isLeast_tikhonovObjective b hlam).2 ⟨t, rfl⟩

/-- Existence and uniqueness of the global minimizer of `quadraticMajorant p τ A b Ψ lam x₀`
when `IsUnit Ψ`, `τ ≠ 0`, and `0 < lam`. -/
theorem existsUnique_isMin_quadraticMajorant (p : ℝ) {τ lam : ℝ}
    (hτ : τ ≠ 0) (hlam : 0 < lam)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {Ψ : Matrix n n ℝ} (hΨ : IsUnit Ψ)
    (x₀ : EuclideanSpace ℝ n) :
    ∃! xStar : EuclideanSpace ℝ n, ∀ x : EuclideanSpace ℝ n,
      quadraticMajorant p τ A b Ψ lam x₀ xStar ≤ quadraticMajorant p τ A b Ψ lam x₀ x := by
  classical
  set W := smoothWeights p τ (Ψ.toEuclideanLin x₀)
  set Winv := smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)
  set M := A * Ψ⁻¹ * Winv
  let xStar := (Ψ⁻¹ * Winv).toEuclideanLin ((M.tikhonovMatrix lam).toEuclideanLin b)
  refine ⟨xStar, quadraticMajorant_minimizer_isMin p hτ hlam A b hΨ x₀, ?_⟩
  intro x' hx'
  have hminS :=
    (isMin_quadraticMajorant_iff_isLeast_tikhonovObjective p hτ A b hΨ lam x₀ x').mp hx'
  have heq_val : M.tikhonovObjective b lam ((W * Ψ).toEuclideanLin x') =
      M.tikhonovObjective b lam ((M.tikhonovMatrix lam).toEuclideanLin b) :=
    le_antisymm (hminS ((M.tikhonovMatrix lam).toEuclideanLin b))
      ((M.isLeast_tikhonovObjective b hlam).2 (Set.mem_range_self _))
  have hs' : (W * Ψ).toEuclideanLin x' = (M.tikhonovMatrix lam).toEuclideanLin b :=
    (M.tikhonovObjective_eq_iff b hlam ((W * Ψ).toEuclideanLin x')).mp heq_val
  calc
    x' = (Ψ⁻¹ * Winv).toEuclideanLin ((W * Ψ).toEuclideanLin x') := by
      rw [← Matrix.mul_toEuclideanLin_apply, changeOfVars_mul_inv p hτ hΨ x₀]
      simp [Matrix.toEuclideanLin]
    _ = xStar := by rw [hs']

/-- Monotone descent property of Majorization–Minimization (Section 2, `alg:MM`): if `xStar`
minimizes `quadraticMajorant p τ A b Ψ lam x₀`, then
`smoothedObjective p τ A b Ψ lam xStar ≤ smoothedObjective p τ A b Ψ lam x₀`. -/
theorem smoothedObjective_le_of_isMin_quadraticMajorant {p τ lam : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) (hτ : τ ≠ 0) (hlam : 0 ≤ lam)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix n n ℝ)
    {x₀ xStar : EuclideanSpace ℝ n}
    (hmin : ∀ x : EuclideanSpace ℝ n,
      quadraticMajorant p τ A b Ψ lam x₀ xStar ≤ quadraticMajorant p τ A b Ψ lam x₀ x) :
    smoothedObjective p τ A b Ψ lam xStar ≤ smoothedObjective p τ A b Ψ lam x₀ := by
  calc
    smoothedObjective p τ A b Ψ lam xStar ≤ quadraticMajorant p τ A b Ψ lam x₀ xStar :=
      smoothedObjective_le_quadraticMajorant hp hτ hlam A b Ψ x₀ xStar
    _ ≤ quadraticMajorant p τ A b Ψ lam x₀ x₀ := hmin x₀
    _ = smoothedObjective p τ A b Ψ lam x₀ := quadraticMajorant_self p τ A b Ψ lam x₀

/-- Each step `mmStep` of Algorithm 1 (`alg:MM`) minimizes `quadraticMajorant p τ A b Ψ lam x₀`
when `τ ≠ 0`, `0 < lam`, and `IsUnit Ψ`. -/
theorem mmStep_isMin {p τ lam : ℝ} (hτ : τ ≠ 0) (hlam : 0 < lam)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {Ψ : Matrix n n ℝ} (hΨ : IsUnit Ψ)
    (x₀ : EuclideanSpace ℝ n) :
    ∀ x : EuclideanSpace ℝ n,
      quadraticMajorant p τ A b Ψ lam x₀ (mmStep p τ A b Ψ lam x₀) ≤
        quadraticMajorant p τ A b Ψ lam x₀ x :=
  mmStep_isMin_of_exists p τ A b Ψ lam x₀
    (existsUnique_isMin_quadraticMajorant p hτ hlam A b hΨ x₀).exists

/-- One step of Algorithm 1 (`alg:MM`) decreases `smoothedObjective`. -/
theorem smoothedObjective_mmStep_le {p τ lam : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) (hτ : τ ≠ 0) (hlam : 0 < lam)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {Ψ : Matrix n n ℝ} (hΨ : IsUnit Ψ)
    (x₀ : EuclideanSpace ℝ n) :
    smoothedObjective p τ A b Ψ lam (mmStep p τ A b Ψ lam x₀) ≤
      smoothedObjective p τ A b Ψ lam x₀ :=
  smoothedObjective_le_of_isMin_quadraticMajorant hp hτ hlam.le A b Ψ
    (mmStep_isMin hτ hlam A b hΨ x₀)

/-- Monotonicity of Algorithm 1 (`alg:MM`): the sequence of iterates
`mmIter p τ A b Ψ lam iter x₀` has monotonically nonincreasing `smoothedObjective` values. -/
theorem smoothedObjective_mmIter_antitone {p τ lam : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) (hτ : τ ≠ 0) (hlam : 0 < lam)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {Ψ : Matrix n n ℝ} (hΨ : IsUnit Ψ)
    (x₀ : EuclideanSpace ℝ n) :
    Antitone (fun iter : ℕ ↦ smoothedObjective p τ A b Ψ lam (mmIter p τ A b Ψ lam iter x₀)) := by
  refine antitone_nat_of_succ_le fun iter ↦ ?_
  rw [mmIter_succ]
  exact smoothedObjective_mmStep_le hp hτ hlam A b hΨ _

/-- GCV residual identity (Section 2.1, lines 157–164): for `xLam = Ak.tikhonovMatrix lam * b`,
`Ak * xLam - b = -(I_m - Ak * Ak.tikhonovMatrix lam) * b`. -/
theorem gcv_residual_eq [DecidableEq m] (Ak : Matrix m n ℝ) (lam : ℝ)
    (b : EuclideanSpace ℝ m) :
    let xLam := (Ak.tikhonovMatrix lam).toEuclideanLin b
    Ak.toEuclideanLin xLam - b =
      -((1 : Matrix m m ℝ) - Ak * Ak.tikhonovMatrix lam).toEuclideanLin b := by
  intro xLam
  have h1 : ((1 : Matrix m m ℝ) - Ak * Ak.tikhonovMatrix lam).toEuclideanLin b =
      b - Ak.toEuclideanLin xLam := by
    rw [map_sub, LinearMap.sub_apply, Matrix.mul_toEuclideanLin_apply]
    simp [xLam, Matrix.toEuclideanLin]
  rw [h1, neg_sub]

end ReweightedTikhonov

/-! ### Leverage-Score Sampling Unbiasedness (Section 3) -/

section LeverageSampling

/-- Exact unbiasedness of multinomial leverage-score row sampling (Section 3, lines 189–196):
when `s` is nonempty and all row weights `weights j` are strictly positive,
`∑ ξ : s → m, (∏ i : s, prob (ξ i)) • ((leverageSamplingMatrix weights ξ)ᵀ *
  leverageSamplingMatrix weights ξ) = 1`. -/
theorem leverageSampling_unbiased {s m : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    [Fintype m] [DecidableEq m] (weights : m → ℝ) (hpos : ∀ j : m, 0 < weights j) :
    let prob : m → ℝ := fun j ↦ weights j / ∑ r : m, weights r
    ∑ ξ : s → m, (∏ i : s, prob (ξ i)) •
      ((leverageSamplingMatrix weights ξ)ᵀ * leverageSamplingMatrix weights ξ) =
      (1 : Matrix m m ℝ) := by
  intro prob
  rcases isEmpty_or_nonempty m with hm | hm
  · ext j₁ j₂
    exact IsEmpty.elim hm j₁
  have hWsum : 0 < ∑ r : m, weights r :=
    Finset.sum_pos (fun r _ ↦ hpos r) Finset.univ_nonempty
  have hsCard : 0 < (Fintype.card s : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hprobSum : ∑ r : m, prob r = 1 := by
    dsimp only [prob]
    rw [← Finset.sum_div, div_self hWsum.ne']
  let c : m → ℝ := fun j ↦ (∑ r : m, weights r) / ((Fintype.card s : ℝ) * weights j)
  ext j₁ j₂
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, leverageSamplingMatrix_apply, Matrix.one_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte]
    have hdiag : ∀ ξ : s → m,
        ∑ i : s, (if j₁ = ξ i then Real.sqrt (c j₁) else 0) *
          (if j₁ = ξ i then Real.sqrt (c j₁) else 0) =
        ∑ i : s, if j₁ = ξ i then c j₁ else 0 := by
      intro ξ
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · exact Real.mul_self_sqrt (div_nonneg hWsum.le (mul_nonneg hsCard.le (hpos j₁).le))
      · ring
    dsimp only [c] at hdiag
    simp_rw [hdiag, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : s,
        ∑ ξ : s → m, (∏ i' : s, prob (ξ i')) * (if j₁ = ξ i then c j₁ else 0) =
        (1 : ℝ) / (Fintype.card s : ℝ) := by
      intro i
      let f : s → m → ℝ := fun i' r ↦
        if i' = i then (if r = j₁ then prob j₁ else 0) else prob r
      have hprod : ∀ ξ : s → m,
          ∏ i' : s, f i' (ξ i') = if j₁ = ξ i then ∏ i' : s, prob (ξ i') else 0 := by
        intro ξ
        by_cases hξ : j₁ = ξ i
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hξ).elim]
          refine Finset.prod_congr rfl fun i' _ ↦ ?_
          dsimp only [f]
          by_cases hi' : i' = i
          · simp [hi', hξ]
          · simp [hi']
        · rw [ite_eq_right_iff.mpr fun h ↦ (hξ h).elim]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          dsimp only [f]; simp [Ne.symm hξ]
      have hmarg : ∑ ξ : s → m, (if j₁ = ξ i then ∏ i' : s, prob (ξ i') else 0) = prob j₁ := by
        simp_rw [← hprod]
        have hpi : ∏ i' : s, ∑ r : m, f i' r = ∑ ξ : s → m, ∏ i' : s, f i' (ξ i') := by
          rw [Finset.prod_univ_sum (fun _ : s ↦ (Finset.univ : Finset m)) f,
            Fintype.piFinset_univ]
        rw [← hpi]
        calc ∏ i' : s, ∑ r : m, f i' r
          _ = ∏ i' : s, if i' = i then prob j₁ else 1 := by
              refine Finset.prod_congr rfl fun i' _ ↦ ?_
              dsimp only [f]
              split_ifs with hi'
              · simp
              · exact hprobSum
          _ = prob j₁ := by simp
      calc ∑ ξ : s → m, (∏ i' : s, prob (ξ i')) * (if j₁ = ξ i then c j₁ else 0)
        _ = c j₁ * ∑ ξ : s → m, (if j₁ = ξ i then ∏ i' : s, prob (ξ i') else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_; split_ifs <;> ring
        _ = c j₁ * prob j₁ := by rw [hmarg]
        _ = 1 / (Fintype.card s : ℝ) := by
            dsimp only [c, prob]; field_simp [hWsum.ne', (hpos j₁).ne', hsCard.ne']
    dsimp only [c] at hinner
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hsCard.ne']
  · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
    refine Finset.sum_eq_zero fun ξ _ ↦ ?_
    have hzero : ∑ i : s,
        (if j₁ = ξ i then Real.sqrt (c j₁) else 0) *
        (if j₂ = ξ i then Real.sqrt (c j₂) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with h1 h2
      · exact (hj (h1.trans h2.symm)).elim
      all_goals ring
    rw [hzero, mul_zero]

end LeverageSampling

/-! ### Augmented Least-Squares & Sketch-to-Precondition for IRN (`sec:precIRN`) -/

section AugmentedDefs

/-- Augmented system matrix `[M; √λ I_n]` from equation (4.1) (`eq:reweighted_std_LS`). -/
noncomputable def augmentedMatrix {m n : Type*} [DecidableEq n]
    (M : Matrix m n ℝ) (lam : ℝ) : Matrix (m ⊕ n) n ℝ :=
  Sum.elim M (Real.sqrt lam • (1 : Matrix n n ℝ))

/-- Definitional unfolding of `augmentedMatrix`. -/
theorem augmentedMatrix_def {m n : Type*} [DecidableEq n] (M : Matrix m n ℝ) (lam : ℝ) :
    augmentedMatrix M lam = Sum.elim M (Real.sqrt lam • (1 : Matrix n n ℝ)) := by rfl

/-- Top block evaluation of `augmentedMatrix`. -/
@[simp] theorem augmentedMatrix_apply_inl {m n : Type*} [DecidableEq n]
    (M : Matrix m n ℝ) (lam : ℝ) (i : m) (j : n) :
    augmentedMatrix M lam (Sum.inl i) j = M i j := by rfl

/-- Bottom block evaluation of `augmentedMatrix`. -/
@[simp] theorem augmentedMatrix_apply_inr {m n : Type*} [DecidableEq n]
    (M : Matrix m n ℝ) (lam : ℝ) (i j : n) :
    augmentedMatrix M lam (Sum.inr i) j = (Real.sqrt lam • (1 : Matrix n n ℝ)) i j := by rfl

/-- Augmented right-hand side `[b; 0]` from equation (4.1) (`eq:reweighted_std_LS`). -/
noncomputable def augmentedRhs {m : Type*} (n : Type*)
    (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ (m ⊕ n) :=
  WithLp.toLp 2 (Sum.elim b.ofLp 0)

/-- Definitional unfolding of `augmentedRhs`. -/
theorem augmentedRhs_def {m : Type*} (n : Type*) (b : EuclideanSpace ℝ m) :
    augmentedRhs n b = WithLp.toLp 2 (Sum.elim b.ofLp 0) := by rfl

/-- Top block coordinate of `augmentedRhs`. -/
@[simp] theorem augmentedRhs_ofLp_inl {m : Type*} (n : Type*) (b : EuclideanSpace ℝ m) (i : m) :
    (augmentedRhs n b).ofLp (Sum.inl i) = b.ofLp i := by rfl

/-- Bottom block coordinate of `augmentedRhs`. -/
@[simp] theorem augmentedRhs_ofLp_inr {m : Type*} (n : Type*) (b : EuclideanSpace ℝ m) (j : n) :
    (augmentedRhs n b).ofLp (Sum.inr j) = 0 := by rfl

end AugmentedDefs

section SketchToPrecondition

/-- Augmented least-squares equivalence (`eq:reweighted_std_LS`, lines 202–212): for `0 ≤ lam`,
`‖[M; √λ I_n] s - [b; 0]‖₂^2 = M.tikhonovObjective b lam s`. -/
theorem norm_augmentedMatrix_sub_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 ≤ lam)
    (s : EuclideanSpace ℝ n) :
    ‖(augmentedMatrix M lam).toEuclideanLin s - augmentedRhs n b‖ ^ 2 =
      M.tikhonovObjective b lam s := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, M.tikhonovObjective_def,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ((augmentedMatrix M lam).toEuclideanLin s - augmentedRhs n b).ofLp (Sum.inl i) =
        (M.toEuclideanLin s - b).ofLp i := by
      change (augmentedMatrix M lam *ᵥ s.ofLp) (Sum.inl i) - b.ofLp i =
        (M *ᵥ s.ofLp) i - b.ofLp i
      simp [Matrix.mulVec, dotProduct]
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : ((augmentedMatrix M lam).toEuclideanLin s - augmentedRhs n b).ofLp (Sum.inr j) =
        Real.sqrt lam * s.ofLp j := by
      change (augmentedMatrix M lam *ᵥ s.ofLp) (Sum.inr j) - 0 = Real.sqrt lam * s.ofLp j
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hlam]
    simp [Real.norm_eq_abs, sq_abs]

/-- Gram matrix identity `(augmentedMatrix M lam)ᵀ * augmentedMatrix M lam = Mᵀ * M + lam • 1`
for `0 ≤ lam`. -/
theorem augmentedMatrix_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (augmentedMatrix M lam)ᵀ * augmentedMatrix M lam = Mᵀ * M + lam • (1 : Matrix n n ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    augmentedMatrix_apply_inl, augmentedMatrix_apply_inr, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  congr 1
  by_cases hij : i = j
  · subst hij; simp [Real.mul_self_sqrt hlam]
  · simp [hij, Ne.symm hij]

/-- Partly exact sketch multiplication (Section 4, lines 215–228):
`diag(S, I_n) * [M; √λ I_n] = [S * M; √λ I_n]`. -/
theorem partly_exact_sketch_mul {s m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (S : Matrix s m ℝ) (M : Matrix m n ℝ) (lam : ℝ) :
    Matrix.fromBlocks S 0 0 (1 : Matrix n n ℝ) * augmentedMatrix M lam =
      augmentedMatrix (S * M) lam := by
  ext (i | j) k <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]

/-- Positive definiteness of the sketched regularized Gram matrix
`(S * M)ᵀ * (S * M) + lam • 1` for `0 < lam` (`eq:chol`, lines 231–234). -/
theorem posDef_sketchedGram_add_smul_one {s m n : Type*} [Fintype s] [Fintype m]
    [Finite n] [DecidableEq n] (S : Matrix s m ℝ) (M : Matrix m n ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ((S * M)ᵀ * (S * M) + lam • (1 : Matrix n n ℝ)).PosDef := by
  simpa using Matrix.posDef_conjTranspose_mul_self_add_smul_one (S * M) hlam

/-- Existence of an invertible upper-triangular Cholesky factor `R` with positive diagonal
satisfying `Rᵀ * R = (S * M)ᵀ * (S * M) + lam • 1` when `0 < lam` (`eq:chol`, lines 231–234). -/
theorem exists_cholesky_sketchedGram {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (S : Matrix s m ℝ) (M : Matrix m n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ R : Matrix n n ℝ,
      R.IsUpperTriangular ∧ (∀ i : n, 0 < R i i) ∧
        Rᵀ * R = (S * M)ᵀ * (S * M) + lam • (1 : Matrix n n ℝ) ∧ IsUnit R := by
  have hpd := posDef_sketchedGram_add_smul_one S M hlam
  obtain ⟨R, hRtri, hRnonneg, hReq⟩ := hpd.posSemidef.exists_isUpperTriangular_transpose_mul_self
  have hdet_pos : 0 < (Rᵀ * R).det := by rw [← hReq]; exact hpd.det_pos
  have hdet_sq : 0 < R.det ^ 2 := by
    simpa [Matrix.det_mul, Matrix.det_transpose, sq] using hdet_pos
  have hdet_ne : R.det ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hdet_sq; exact lt_irrefl 0 hdet_sq
  have hRunit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr (Ne.isUnit hdet_ne)
  have hRpos : ∀ i : n, 0 < R i i := by
    intro i
    refine lt_of_le_of_ne (hRnonneg i) fun h0 ↦ hdet_ne ?_
    rw [Matrix.det_of_isUpperTriangular hRtri]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
  exact ⟨R, hRtri, hRpos, hReq.symm, hRunit⟩

/-- Sketch reuse across IRN weights (Section 4, lines 236–246): with `Y₀ = S * A * Ψ⁻¹` and
`C₀ = Y₀ᵀ * Y₀`, the sketched regularized Gram matrix satisfies
`(S * (A * Ψ⁻¹ * W_k⁻¹))ᵀ * (S * (A * Ψ⁻¹ * W_k⁻¹)) + lam • 1 = W_k⁻¹ * C₀ * W_k⁻¹ + lam • 1`. -/
theorem sketchedGram_reuse_eq {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] (p τ : ℝ) (S : Matrix s m ℝ) (A : Matrix m n ℝ)
    (Ψ : Matrix n n ℝ) (lam : ℝ) (x₀ : EuclideanSpace ℝ n) :
    let Y₀ := S * A * Ψ⁻¹
    let C₀ := Y₀ᵀ * Y₀
    let Winv := smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)
    (S * (A * Ψ⁻¹ * Winv))ᵀ * (S * (A * Ψ⁻¹ * Winv)) + lam • (1 : Matrix n n ℝ) =
      Winv * C₀ * Winv + lam • (1 : Matrix n n ℝ) := by
  intro Y₀ C₀ Winv
  congr 1
  have hY : S * (A * Ψ⁻¹ * Winv) = Y₀ * Winv := by dsimp only [Y₀]; simp only [Matrix.mul_assoc]
  rw [hY, Matrix.transpose_mul, smoothWeightsInv_transpose]
  dsimp only [Y₀, C₀, Winv]; simp only [Matrix.mul_assoc]

/-- Spectral conditioning of the right-preconditioned augmented system (`sec:precIRN`, lines
230–248): when `S` is an `ε`-subspace embedding for `range M`, `0 < lam`, and
`Rᵀ * R = (S * M)ᵀ * (S * M) + lam • 1` with `IsUnit R`, for every `u : EuclideanSpace ℝ n`,
`(1 + ε)⁻¹ * ‖u‖ ^ 2 ≤ ‖([M; √λ I_n] * R⁻¹) u‖₂^2 ≤ (1 - ε)⁻¹ * ‖u‖ ^ 2`. -/
theorem sketchPrec_preconditioned_conditioning {s m n : Type*} [Fintype s] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n]
    {S : Matrix s m ℝ} {M : Matrix m n ℝ} {ε lam : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range M.toEuclideanLin) ε)
    (hlam : 0 < lam) {R : Matrix n n ℝ}
    (hR : Rᵀ * R = (S * M)ᵀ * (S * M) + lam • (1 : Matrix n n ℝ))
    (hRunit : IsUnit R) (u : EuclideanSpace ℝ n) :
    (1 + ε)⁻¹ * ‖u‖ ^ 2 ≤ ‖(augmentedMatrix M lam * R⁻¹).toEuclideanLin u‖ ^ 2 ∧
      ‖(augmentedMatrix M lam * R⁻¹).toEuclideanLin u‖ ^ 2 ≤ (1 - ε)⁻¹ * ‖u‖ ^ 2 := by
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ n, v = R⁻¹.toEuclideanLin u := ⟨_, rfl⟩
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hRunit
  have hRv : R.toEuclideanLin v = u := by
    rw [hv, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv R hdet]
    simp [Matrix.toEuclideanLin]
  have hu_sq : ‖u‖ ^ 2 = ‖(S * M).toEuclideanLin v‖ ^ 2 + lam * ‖v‖ ^ 2 := by
    calc
      ‖u‖ ^ 2 = ‖R.toEuclideanLin v‖ ^ 2 := by rw [hRv]
      _ = ⟪v, (Rᵀ * R).toEuclideanLin v⟫_ℝ :=
        (Matrix.inner_transpose_mul_self_toEuclideanLin R v).symm
      _ = ⟪v, ((S * M)ᵀ * (S * M)).toEuclideanLin v⟫_ℝ +
          ⟪v, (lam • (1 : Matrix n n ℝ)).toEuclideanLin v⟫_ℝ := by
        rw [hR, map_add, LinearMap.add_apply, inner_add_right]
      _ = ‖(S * M).toEuclideanLin v‖ ^ 2 + lam * ‖v‖ ^ 2 := by
        rw [Matrix.inner_transpose_mul_self_toEuclideanLin]
        congr 1
        have h1 : (lam • (1 : Matrix n n ℝ)).toEuclideanLin v = lam • v := by
          simp [Matrix.toEuclideanLin]
        rw [h1, inner_smul_right, real_inner_self_eq_norm_sq]
  have haug_sq : ‖(augmentedMatrix M lam * R⁻¹).toEuclideanLin u‖ ^ 2 =
      ‖M.toEuclideanLin v‖ ^ 2 + lam * ‖v‖ ^ 2 := by
    have hmul : (augmentedMatrix M lam * R⁻¹).toEuclideanLin u =
        (augmentedMatrix M lam).toEuclideanLin v := by
      rw [Matrix.mul_toEuclideanLin_apply, ← hv]
    rw [hmul]
    have h0 := norm_augmentedMatrix_sub_sq M 0 hlam.le v
    rw [augmentedRhs_def] at h0
    have hzero : WithLp.toLp 2 (Sum.elim (0 : EuclideanSpace ℝ m).ofLp (0 : n → ℝ)) =
        (0 : EuclideanSpace ℝ (m ⊕ n)) := by ext (i | j) <;> rfl
    rw [hzero, sub_zero, M.tikhonovObjective_def, sub_zero] at h0
    exact h0
  have hMv_mem : M.toEuclideanLin v ∈ LinearMap.range M.toEuclideanLin := ⟨v, rfl⟩
  have hlo : (1 - ε) * ‖M.toEuclideanLin v‖ ^ 2 ≤ ‖(S * M).toEuclideanLin v‖ ^ 2 := by
    rw [Matrix.mul_toEuclideanLin_apply]; exact hS.le_norm_sq hMv_mem
  have hhi : ‖(S * M).toEuclideanLin v‖ ^ 2 ≤ (1 + ε) * ‖M.toEuclideanLin v‖ ^ 2 := by
    rw [Matrix.mul_toEuclideanLin_apply]; exact hS.norm_sq_le hMv_mem
  have hlamv : 0 ≤ lam * ‖v‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  rw [hu_sq, haug_sq]
  refine ⟨?_, ?_⟩
  · rw [inv_mul_le_iff₀ (by linarith [hS.nonneg])]
    calc ‖(S * M).toEuclideanLin v‖ ^ 2 + lam * ‖v‖ ^ 2
      _ ≤ (1 + ε) * ‖M.toEuclideanLin v‖ ^ 2 + (1 + ε) * (lam * ‖v‖ ^ 2) :=
          add_le_add hhi (le_mul_of_one_le_left hlamv (by linarith [hS.nonneg]))
      _ = (1 + ε) * (‖M.toEuclideanLin v‖ ^ 2 + lam * ‖v‖ ^ 2) := by ring
  · rw [le_inv_mul_iff₀ hS.one_sub_pos]
    calc (1 - ε) * (‖M.toEuclideanLin v‖ ^ 2 + lam * ‖v‖ ^ 2)
      _ = (1 - ε) * ‖M.toEuclideanLin v‖ ^ 2 + (1 - ε) * (lam * ‖v‖ ^ 2) := by ring
      _ ≤ ‖(S * M).toEuclideanLin v‖ ^ 2 + lam * ‖v‖ ^ 2 :=
          add_le_add hlo (mul_le_of_le_one_left hlamv (by linarith [hS.nonneg]))

/-- One outer step of Sketch-to-Precondition for IRN (Algorithm 3, `alg:sketch-prec`):
forms `W_k = W^{p,τ}(Ψ x₀)`, constructs the Cholesky factor `R` of `W_k⁻¹ C₀ W_k⁻¹ + λ I_n`,
solves the right-preconditioned augmented least-squares system via normal equations, and maps back
via `x = Ψ⁻¹ W_k⁻¹ R⁻¹ y`. -/
noncomputable def sketchPrecIrnStep {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] [LinearOrder n] (p τ : ℝ) (S : Matrix s m ℝ)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix n n ℝ) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n := by
  classical
  let Winv := smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)
  let M := A * Ψ⁻¹ * Winv
  exact if h : 0 < lam then
    let R := (exists_cholesky_sketchedGram S M h).choose
    let B := augmentedMatrix M lam * R⁻¹
    let y := ((Bᵀ * B)⁻¹ * Bᵀ).toEuclideanLin (augmentedRhs n b)
    (Ψ⁻¹ * Winv * R⁻¹).toEuclideanLin y
  else x₀

/-- Definitional unfolding of `sketchPrecIrnStep`. -/
theorem sketchPrecIrnStep_def {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] [LinearOrder n] (p τ : ℝ) (S : Matrix s m ℝ)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix n n ℝ) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    sketchPrecIrnStep p τ S A b Ψ lam x₀ = by
      classical
      let Winv := smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)
      let M := A * Ψ⁻¹ * Winv
      exact if h : 0 < lam then
        let R := (exists_cholesky_sketchedGram S M h).choose
        let B := augmentedMatrix M lam * R⁻¹
        let y := ((Bᵀ * B)⁻¹ * Bᵀ).toEuclideanLin (augmentedRhs n b)
        (Ψ⁻¹ * Winv * R⁻¹).toEuclideanLin y
      else x₀ := by rfl

/-- `kMax` iterations of Algorithm 3 (`alg:sketch-prec`) with a regularization-parameter
schedule `lamSeq : ℕ → EuclideanSpace ℝ n → ℝ` starting from `x₀`. -/
noncomputable def sketchPrecIrnIter {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] [LinearOrder n] (p τ : ℝ) (S : Matrix s m ℝ)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix n n ℝ)
    (lamSeq : ℕ → EuclideanSpace ℝ n → ℝ) :
    ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n
  | 0, x₀ => x₀
  | iter + 1, x₀ =>
      let prev := sketchPrecIrnIter p τ S A b Ψ lamSeq iter x₀
      sketchPrecIrnStep p τ S A b Ψ (lamSeq iter prev) prev

/-- Zero iterations of `sketchPrecIrnIter` returns `x₀`. -/
@[simp] theorem sketchPrecIrnIter_zero {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] [LinearOrder n] (p τ : ℝ) (S : Matrix s m ℝ)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix n n ℝ)
    (lamSeq : ℕ → EuclideanSpace ℝ n → ℝ) (x₀ : EuclideanSpace ℝ n) :
    sketchPrecIrnIter p τ S A b Ψ lamSeq 0 x₀ = x₀ := by rfl

/-- Successor step of `sketchPrecIrnIter`. -/
@[simp] theorem sketchPrecIrnIter_succ {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] [LinearOrder n] (p τ : ℝ) (S : Matrix s m ℝ)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix n n ℝ)
    (lamSeq : ℕ → EuclideanSpace ℝ n → ℝ) (iter : ℕ) (x₀ : EuclideanSpace ℝ n) :
    sketchPrecIrnIter p τ S A b Ψ lamSeq (iter + 1) x₀ =
      sketchPrecIrnStep p τ S A b Ψ
        (lamSeq iter (sketchPrecIrnIter p τ S A b Ψ lamSeq iter x₀))
        (sketchPrecIrnIter p τ S A b Ψ lamSeq iter x₀) := by rfl

/-- In exact arithmetic, when `IsUnit Ψ`, `τ ≠ 0`, and `0 < lam`, `sketchPrecIrnStep` produces a
global minimizer of `quadraticMajorant p τ A b Ψ lam x₀` (Algorithm 3, `alg:sketch-prec`). -/
theorem sketchPrecIrnStep_isMin_quadraticMajorant {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (p : ℝ) {τ lam : ℝ} (hτ : τ ≠ 0) (hlam : 0 < lam)
    (S : Matrix s m ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {Ψ : Matrix n n ℝ} (hΨ : IsUnit Ψ) (x₀ : EuclideanSpace ℝ n) :
    ∀ x : EuclideanSpace ℝ n,
      quadraticMajorant p τ A b Ψ lam x₀ (sketchPrecIrnStep p τ S A b Ψ lam x₀) ≤
        quadraticMajorant p τ A b Ψ lam x₀ x := by
  classical
  set W := smoothWeights p τ (Ψ.toEuclideanLin x₀)
  set Winv := smoothWeightsInv p τ (Ψ.toEuclideanLin x₀)
  set M := A * Ψ⁻¹ * Winv
  set R := (exists_cholesky_sketchedGram S M hlam).choose
  have hRspec := (exists_cholesky_sketchedGram S M hlam).choose_spec
  have hRunit : IsUnit R := hRspec.2.2.2
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hRunit
  let B := augmentedMatrix M lam * R⁻¹
  let y := ((Bᵀ * B)⁻¹ * Bᵀ).toEuclideanLin (augmentedRhs n b)
  let sStep := R⁻¹.toEuclideanLin y
  have hstep : sketchPrecIrnStep p τ S A b Ψ lam x₀ = (Ψ⁻¹ * Winv).toEuclideanLin sStep := by
    dsimp only [sketchPrecIrnStep]
    split_ifs
    dsimp only [sStep, y, B, M, Winv, R]
    rw [Matrix.mul_toEuclideanLin_apply]
  have hBtB_unit : IsUnit (Bᵀ * B) := by
    refine Matrix.mulVec_injective_iff_isUnit.mp
      ((injective_iff_map_eq_zero (Bᵀ * B).mulVecLin).mpr fun u hu ↦ ?_)
    let d : EuclideanSpace ℝ n := WithLp.toLp 2 u
    let z : EuclideanSpace ℝ n := R⁻¹.toEuclideanLin d
    have hdot : u ⬝ᵥ ((Bᵀ * B) *ᵥ u) = 0 := by
      rw [show (Bᵀ * B) *ᵥ u = 0 from hu, dotProduct_zero]
    have hBnorm : ‖B.toEuclideanLin d‖ ^ 2 = 0 := by
      rw [← Matrix.inner_transpose_mul_self_toEuclideanLin B]
      have hinner : ⟪d, (Bᵀ * B).toEuclideanLin d⟫_ℝ = u ⬝ᵥ ((Bᵀ * B) *ᵥ u) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, d]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hinner, hdot]
    have hBv0 : B.toEuclideanLin d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hBnorm)
    have hMv0 : (augmentedMatrix M lam).toEuclideanLin z = 0 := by
      simpa [B, z, Matrix.mul_toEuclideanLin_apply] using hBv0
    have hnorm0 := norm_augmentedMatrix_sub_sq M 0 hlam.le z
    rw [hMv0, augmentedRhs_def] at hnorm0
    have hzero : WithLp.toLp 2 (Sum.elim (0 : EuclideanSpace ℝ m).ofLp (0 : n → ℝ)) =
        (0 : EuclideanSpace ℝ (m ⊕ n)) := by ext (i | j) <;> rfl
    rw [hzero, sub_zero, norm_zero, zero_pow two_ne_zero,
      M.tikhonovObjective_def, sub_zero] at hnorm0
    have hz0 : z = 0 := by
      have hsq0 : ‖z‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith [sq_nonneg ‖M.toEuclideanLin z‖]) hlam
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    have hd0 : d = 0 := by
      calc d = (R * R⁻¹).toEuclideanLin d := by
            rw [Matrix.mul_nonsing_inv R hRdet]; simp [Matrix.toEuclideanLin]
        _ = R.toEuclideanLin z := Matrix.mul_toEuclideanLin_apply R R⁻¹ d
        _ = 0 := by rw [hz0, map_zero]
    exact congrArg WithLp.ofLp hd0
  have hy_ls : B.IsLeastSquaresSol (augmentedRhs n b) y := by
    rw [Matrix.isLeastSquaresSol_iff_normal_eq, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [y]
    rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (Bᵀ * B) ((Matrix.isUnit_iff_isUnit_det _).mp hBtB_unit),
      Matrix.one_mul]
  have hsStep_ls : ∀ t : EuclideanSpace ℝ n,
      ‖(augmentedMatrix M lam).toEuclideanLin sStep - augmentedRhs n b‖ ≤
        ‖(augmentedMatrix M lam).toEuclideanLin t - augmentedRhs n b‖ := by
    intro t
    have h1 : (augmentedMatrix M lam).toEuclideanLin sStep = B.toEuclideanLin y := by
      dsimp only [sStep, B]; rw [← Matrix.mul_toEuclideanLin_apply]
    have h2 : (augmentedMatrix M lam).toEuclideanLin t =
        B.toEuclideanLin (R.toEuclideanLin t) := by
      dsimp only [B]
      rw [← Matrix.mul_toEuclideanLin_apply,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul R hRdet, Matrix.mul_one]
    rw [h1, h2]
    exact (Matrix.isLeastSquaresSol_iff.mp hy_ls) (R.toEuclideanLin t)
  have hsStep_tikh : ∀ t : EuclideanSpace ℝ n,
      M.tikhonovObjective b lam sStep ≤ M.tikhonovObjective b lam t := by
    intro t
    rw [← norm_augmentedMatrix_sub_sq M b hlam.le sStep,
      ← norm_augmentedMatrix_sub_sq M b hlam.le t]
    exact pow_le_pow_left₀ (norm_nonneg _) (hsStep_ls t) 2
  rw [hstep]
  intro x
  have h1 := quadraticMajorant_eq_tikhonov_shift p hτ A b hΨ lam x₀ sStep
  have h2 := quadraticMajorant_eq_tikhonov_shift_of_x p hτ A b hΨ lam x₀ x
  dsimp only at h1 h2
  have h3 := hsStep_tikh ((W * Ψ).toEuclideanLin x)
  linarith

end SketchToPrecondition

end Papers.arxiv_2510_11237
