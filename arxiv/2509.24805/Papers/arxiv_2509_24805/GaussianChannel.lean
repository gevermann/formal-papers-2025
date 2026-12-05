module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriy Enttsel, Alex Marchioni, Andrea
   Zanellini, Mauro Mangia, Gianluca Setti, Riccardo Rovatti, "RDD: Pareto Analysis of the
   Rate-Distortion-Distinguishability Trade-off", arXiv:2509.24805 (v1),
   https://arxiv.org/abs/2509.24805. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2509_24805.Defs

import PaperLib.Analysis.Matrix.Fischer
import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Gaussian-Additive Channels, Converse Rate Lower Bound, and Distinguishability Convexity

This module formalizes Section IV (`\label{sec:gaussian-framework}`) of `arXiv:2509.24805v1`,
establishing:

1. **Gaussian-additive encoder properties (`\eqref{eq:gaussian-additive-encoding}`,
   `arxiv.tex:405-421, 495-502`)**: symmetry, positive semidefiniteness, and positive definiteness
   of `gaussianAdditiveTriadCov` and `gaussianAdditiveJointCov`; normal input and output marginal
   laws of `gaussianAdditiveLaw`; componentwise triad covariance laws; and the output distribution
   and variance ratio `1 - r_j ξ_j > 0` when a Gaussian-additive encoder acts on an anomalous
   Gaussian source.
2. **Lemma 1 (`\label{lem:Gaussadd}`, `arxiv.tex:425-462`)**: exact mean-squared distortion
   `∑ j, θ j` and bit-valued mutual information rate `(2 ln 2)⁻¹ ∑ j, ln(lamOk j / θ j)` of the
   Gaussian-additive channel, together with the information-theoretic converse lower bound among all
   square-integrable encoders achieving componentwise MSE `θ j`, proved via Gaussian smoothing,
   Gaussian moment projection, Fischer's block determinant inequality, and Hadamard's inequality.
3. **Lemma 2 (`\label{lem:GDzk}`, `arxiv.tex:464-517`) and white-anomaly Jensen bounds
   (`arxiv.tex:400`)**: closed-form expressions for `D`, `Z`, and `J` in normalized parameters
   `ξ_j = 1 - θ_j / lamOk_j`, convexity of `Z` and `J`, and Jensen inequalities bounding
   white-anomaly distinguishability by ensemble averages.

## Main declarations

* `gaussianAdditiveTriadCov_posSemidef`, `gaussianAdditiveJointCov_posSemidef`,
  `gaussianAdditiveJointCov_posDef`: covariance positivity.
* `gaussianAdditiveLaw_fst`, `gaussianAdditiveLaw_snd`, `gaussianAdditiveLaw_map_triad`,
  `gaussianAdditiveChannel_map_anomalous`: marginals, triad law, and anomalous output law.
* `gaussianAdditiveLaw_mseDistortion`, `gaussianAdditiveLaw_rateBits_of_lt`,
  `gaussianAdditiveLaw_rateBits`, `le_mutualInfo_of_mse`, `le_rateBitsENN_of_mse`,
  `rateBits_ge_of_mse`: Lemma 1 achievability and converse.
* `distortionOfXi_eq_sub`, `distinguishabilityZDensity_gaussian_eq`,
  `distinguishabilityJMeasure_gaussian_eq`, `distinguishabilityJDensity_gaussian_eq`,
  `convexOn_distinguishabilityZ`, `convexOn_distinguishabilityJ`, `white_anomaly_le_average_Z`,
  `white_anomaly_le_average_J`: Lemma 2 and white-anomaly Jensen bounds.

## Source correspondence

* Section IV (`\label{sec:gaussian-framework}`), equations `\eqref{eq:gaussian-additive-encoding}`,
  `\eqref{eq:GD}`, `\eqref{eq:Gz}`, `\eqref{eq:Gk}`, Lemma 1 (`\label{lem:Gaussadd}`), Lemma 2
  (`\label{lem:GDzk}`), and white-anomaly Jensen bounds (`arxiv.tex:400`) in
  `arxiv.tex` (`arXiv:2509.24805v1`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2509_24805

/-! ### 1. Gaussian-additive encoder covariance, marginals, and channel action -/

section GaussianAdditiveEncoder

/-- The triad covariance matrix `gaussianAdditiveTriadCov lamOk θ` is Hermitian (symmetric). -/
theorem gaussianAdditiveTriadCov_isHermitian (lamOk θ : ℝ) :
    (gaussianAdditiveTriadCov lamOk θ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gaussianAdditiveTriadCov_apply]

/-- For `0 ≤ θ ≤ lamOk`, the `3 × 3` triad covariance matrix is positive semidefinite. -/
theorem gaussianAdditiveTriadCov_posSemidef {lamOk θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ lamOk) :
    (gaussianAdditiveTriadCov lamOk θ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨gaussianAdditiveTriadCov_isHermitian lamOk θ, fun v ↦ ?_⟩
  have hquad : star v ⬝ᵥ (gaussianAdditiveTriadCov lamOk θ *ᵥ v) =
      (lamOk - θ) * (v 0 + v 1) ^ 2 + θ * (v 1 - v 2) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, gaussianAdditiveTriadCov_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, star_trivial]; ring
  rw [hquad]; have hdiff : 0 ≤ lamOk - θ := sub_nonneg.mpr h1; positivity

/-- The joint covariance matrix `gaussianAdditiveJointCov lamOk θ` is Hermitian (symmetric). -/
theorem gaussianAdditiveJointCov_isHermitian {n : ℕ} (lamOk θ : Fin n → ℝ) :
    (gaussianAdditiveJointCov lamOk θ).IsHermitian := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    (simp only [gaussianAdditiveJointCov_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      diagCov_apply]; by_cases hij : i = j <;> simp [hij, Ne.symm])

private lemma gaussianAdditiveJointCov_quad {n : ℕ} (lamOk θ : Fin n → ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    star v ⬝ᵥ (gaussianAdditiveJointCov lamOk θ *ᵥ v) =
      ∑ j : Fin n, ((lamOk j - θ j) * (v (Sum.inl j) + v (Sum.inr j)) ^ 2 +
        θ j * (v (Sum.inl j)) ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, gaussianAdditiveJointCov_def,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, diagCov_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, star_trivial]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- For `0 ≤ θ j ≤ lamOk j`, `gaussianAdditiveJointCov lamOk θ` is positive semidefinite. -/
theorem gaussianAdditiveJointCov_posSemidef {n : ℕ} {lamOk θ : Fin n → ℝ}
    (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ lamOk j) :
    (gaussianAdditiveJointCov lamOk θ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨gaussianAdditiveJointCov_isHermitian lamOk θ, fun v ↦ ?_⟩
  rw [gaussianAdditiveJointCov_quad]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hdiff : 0 ≤ lamOk j - θ j := sub_nonneg.mpr (h1 j); have hθj : 0 ≤ θ j := h0 j; positivity

/-- For `0 < θ j < lamOk j`, `gaussianAdditiveJointCov lamOk θ` is strictly positive definite. -/
theorem gaussianAdditiveJointCov_posDef {n : ℕ} {lamOk θ : Fin n → ℝ}
    (h0 : ∀ j, 0 < θ j) (h1 : ∀ j, θ j < lamOk j) :
    (gaussianAdditiveJointCov lamOk θ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨gaussianAdditiveJointCov_isHermitian lamOk θ, fun v hv ↦ ?_⟩
  rw [gaussianAdditiveJointCov_quad]
  have hex : ∃ j : Fin n, v (Sum.inl j) ≠ 0 ∨ v (Sum.inr j) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv (funext fun k ↦ by rcases k with j | j <;> simp [hall j])
  obtain ⟨j₀, hj₀⟩ := hex
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · have hdiff := sub_nonneg.mpr (h1 j).le; have hθj := (h0 j).le; positivity
  · have hdiff := sub_pos.mpr (h1 j₀); have hθj := h0 j₀
    by_cases hinl : v (Sum.inl j₀) = 0
    · have hsum : v (Sum.inl j₀) + v (Sum.inr j₀) ≠ 0 := by
        simpa [hinl] using Or.resolve_left hj₀ (not_not.mpr hinl)
      positivity
    · positivity

/-- `gaussianAdditiveLaw lamOk θ` is a Borel probability measure. -/
instance isProbabilityMeasure_gaussianAdditiveLaw {n : ℕ} (lamOk θ : Fin n → ℝ) :
    IsProbabilityMeasure (gaussianAdditiveLaw lamOk θ) where
  measure_univ := by
    rw [gaussianAdditiveLaw_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- The first marginal of `gaussianAdditiveLaw lamOk θ` is the normal source law
`multivariateGaussian 0 (diagCov lamOk)`. -/
theorem gaussianAdditiveLaw_fst {n : ℕ} {lamOk θ : Fin n → ℝ}
    (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ lamOk j) :
    (gaussianAdditiveLaw lamOk θ).fst = multivariateGaussian 0 (diagCov lamOk) := by
  rw [gaussianAdditiveLaw_def, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
  change (multivariateGaussian 0 (gaussianAdditiveJointCov lamOk θ)).map
    (fun v ↦ WithLp.toLp 2 fun j ↦ v (Sum.inl j)) = _
  rw [map_comp_multivariateGaussian 0 (gaussianAdditiveJointCov_posSemidef h0 h1) Sum.inl]
  congr 1; ext i j; simp [gaussianAdditiveJointCov_def]

/-- The second marginal of `gaussianAdditiveLaw lamOk θ` is the compressed normal output law
`multivariateGaussian 0 (diagCov fun j ↦ lamOk j - θ j)`. -/
theorem gaussianAdditiveLaw_snd {n : ℕ} {lamOk θ : Fin n → ℝ}
    (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ lamOk j) :
    (gaussianAdditiveLaw lamOk θ).snd =
      multivariateGaussian 0 (diagCov fun j ↦ lamOk j - θ j) := by
  rw [gaussianAdditiveLaw_def, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
  change (multivariateGaussian 0 (gaussianAdditiveJointCov lamOk θ)).map
    (fun v ↦ WithLp.toLp 2 fun j ↦ v (Sum.inr j)) = _
  rw [map_comp_multivariateGaussian 0 (gaussianAdditiveJointCov_posSemidef h0 h1) Sum.inr]
  congr 1; ext i j; simp [gaussianAdditiveJointCov_def]

private noncomputable def triadSelectMat {n : ℕ} (j : Fin n) :
    Matrix (Fin 3) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun r k ↦ match r with
    | 0 => if k = Sum.inr j then 1 else 0
    | 1 => if k = Sum.inl j then 1 else 0
    | 2 => (if k = Sum.inr j then 1 else 0) - (if k = Sum.inl j then 1 else 0)

private lemma triadSelectMat_toEuclideanLin {n : ℕ} (j : Fin n)
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (triadSelectMat j).toEuclideanLin v =
      WithLp.toLp 2 ![v (Sum.inr j), v (Sum.inl j), v (Sum.inr j) - v (Sum.inl j)] := by
  ext r
  have hmul : ((triadSelectMat j).toEuclideanLin v).ofLp = (triadSelectMat j).mulVec v.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (triadSelectMat j) v
  change ((triadSelectMat j).toEuclideanLin v).ofLp r = _
  rw [hmul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  fin_cases r <;> simp [triadSelectMat, Finset.mem_univ]; ring

private lemma triadSelectMat_mul_jointCov_mul_transpose {n : ℕ} (lamOk θ : Fin n → ℝ) (j : Fin n) :
    triadSelectMat j * gaussianAdditiveJointCov lamOk θ * (triadSelectMat j)ᵀ =
      gaussianAdditiveTriadCov (lamOk j) (θ j) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, triadSelectMat,
    Matrix.of_apply, gaussianAdditiveJointCov_def, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    diagCov_apply, mul_ite, mul_zero, mul_sub, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    gaussianAdditiveTriadCov_apply]
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- For each coordinate `j : Fin n`, the triad `(\hat{x}^{\mathrm{ok}}_j, x^{\mathrm{ok}}_j,
\Delta_j)` under `gaussianAdditiveLaw lamOk θ` has distribution
`multivariateGaussian 0 (gaussianAdditiveTriadCov (lamOk j) (θ j))`
(`\\eqref{eq:gaussian-additive-encoding}`). -/
theorem gaussianAdditiveLaw_map_triad {n : ℕ} {lamOk θ : Fin n → ℝ}
    (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ lamOk j) (j : Fin n) :
    (gaussianAdditiveLaw lamOk θ).map
        (fun p ↦ WithLp.toLp 2 ![p.2 j, p.1 j, p.2 j - p.1 j]) =
      multivariateGaussian 0 (gaussianAdditiveTriadCov (lamOk j) (θ j)) := by
  rw [gaussianAdditiveLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 ![p.2 j, p.1 j, p.2 j - p.1 j]) ∘
      fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
        (WithLp.toLp 2 fun k ↦ v (Sum.inl k), WithLp.toLp 2 fun k ↦ v (Sum.inr k))) =
      fun v ↦ (triadSelectMat j).toEuclideanLin v + 0 := by
    funext v; rw [add_zero, triadSelectMat_toEuclideanLin]; rfl
  rw [hcomp,
    map_affine_multivariateGaussian 0 (gaussianAdditiveJointCov_posSemidef h0 h1)
      (triadSelectMat j) 0,
    map_zero, add_zero, triadSelectMat_mul_jointCov_mul_transpose]

private lemma fromBlocks_diagCov_eq {n m : ℕ} (v₁ : Fin n → ℝ) (v₂ : Fin m → ℝ) :
    Matrix.fromBlocks (diagCov v₁) 0 0 (diagCov v₂) = Matrix.diagonal (Sum.elim v₁ v₂) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [diagCov_apply, Matrix.diagonal_apply]

private lemma fromBlocks_diagCov_posSemidef {n m : ℕ} {v₁ : Fin n → ℝ} {v₂ : Fin m → ℝ}
    (hv₁ : ∀ i, 0 ≤ v₁ i) (hv₂ : ∀ k, 0 ≤ v₂ k) :
    (Matrix.fromBlocks (diagCov v₁) 0 0 (diagCov v₂)).PosSemidef := by
  rw [fromBlocks_diagCov_eq]; exact Matrix.PosSemidef.diagonal fun x ↦ Sum.casesOn x hv₁ hv₂

private lemma fromBlocks_diagCov_posDef {n m : ℕ} {v₁ : Fin n → ℝ} {v₂ : Fin m → ℝ}
    (hv₁ : ∀ i, 0 < v₁ i) (hv₂ : ∀ k, 0 < v₂ k) :
    (Matrix.fromBlocks (diagCov v₁) 0 0 (diagCov v₂)).PosDef := by
  rw [fromBlocks_diagCov_eq]; exact Matrix.PosDef.diagonal fun x ↦ Sum.casesOn x hv₁ hv₂

private lemma multivariateGaussian_prod_multivariateGaussian_zero {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S₁).prod
        (multivariateGaussian (0 : EuclideanSpace ℝ κ) S₂) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ κ))
        (Matrix.fromBlocks S₁ 0 0 S₂)).map
        (fun z ↦ ((EuclideanSpace.sumEquivProd z).1, (EuclideanSpace.sumEquivProd z).2)) := by
  have hindep : IndepFun
      (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).1)
      (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)) :=
    (indepFun_sumEquivProd_multivariateGaussian_iff 0 hS).mpr (by ext i j; simp)
  have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ κ))
      (Matrix.fromBlocks S₁ 0 0 S₂)).map
      (fun z ↦ (EuclideanSpace.sumEquivProd z).1) = multivariateGaussian 0 S₁ := by
    change (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)).map
      (fun z ↦ WithLp.toLp 2 fun i ↦ z (Sum.inl i)) = _
    rw [map_comp_multivariateGaussian 0 hS Sum.inl]; congr 1
  have h2 : (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ κ))
      (Matrix.fromBlocks S₁ 0 0 S₂)).map
      (fun z ↦ (EuclideanSpace.sumEquivProd z).2) = multivariateGaussian 0 S₂ := by
    change (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)).map
      (fun z ↦ WithLp.toLp 2 fun k ↦ z (Sum.inr k)) = _
    rw [map_comp_multivariateGaussian 0 hS Sum.inr]; congr 1
  rw [← h1, ← h2]
  exact ((indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hindep).symm

private noncomputable def channelActionMat {n : ℕ} (ξ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun j k ↦ match k with
    | Sum.inl i => if j = i then ξ j else 0
    | Sum.inr i => if j = i then 1 else 0

private lemma channelActionMat_toEuclideanLin {n : ℕ} (ξ : Fin n → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (channelActionMat ξ).toEuclideanLin z =
      WithLp.toLp 2 fun j ↦ ξ j * z (Sum.inl j) + z (Sum.inr j) := by
  ext j
  have hmul :
      ((channelActionMat ξ).toEuclideanLin z).ofLp = (channelActionMat ξ).mulVec z.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (channelActionMat ξ) z
  change ((channelActionMat ξ).toEuclideanLin z).ofLp j = _
  rw [hmul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [channelActionMat, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]

private lemma channelActionMat_mul_fromBlocks_mul_transpose {n : ℕ} (ξ v₁ v₂ : Fin n → ℝ) :
    channelActionMat ξ * Matrix.fromBlocks (diagCov v₁) 0 0 (diagCov v₂) *
      (channelActionMat ξ)ᵀ = diagCov fun j ↦ ξ j * (v₁ j * ξ j) + v₂ j := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, channelActionMat,
    Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, diagCov_apply, Matrix.zero_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, add_zero, zero_add]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

/-- Action of a Gaussian-additive encoder `\hat{x}_j = \xi_j x_j + w_j` with
`w_j \sim \mathcal{N}(0, \theta_j (1 - \theta_j / \lambda^{\mathrm{ok}}_j))` on an anomalous
Gaussian source `x^{\mathrm{ko}} \sim \mathcal{N}(0, \mathrm{diag}(\lambda^{\mathrm{ko}}))`
(`arxiv.tex:495-496`). -/
theorem gaussianAdditiveChannel_map_anomalous {n : ℕ} {lamOk lamKo θ : Fin n → ℝ}
    (hlamKo : ∀ j, 0 ≤ lamKo j) (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ lamOk j) :
    ((multivariateGaussian 0 (diagCov lamKo)).prod
        (multivariateGaussian 0 (diagCov fun j ↦ θ j * (1 - θ j / lamOk j)))).map
        (fun p ↦ WithLp.toLp 2 fun j ↦ (1 - θ j / lamOk j) * p.1 j + p.2 j) =
      multivariateGaussian 0
        (diagCov fun j ↦ (1 - θ j / lamOk j) * (lamKo j * (1 - θ j / lamOk j) + θ j)) := by
  have hw_nonneg : ∀ j, 0 ≤ θ j * (1 - θ j / lamOk j) := fun j ↦ by
    have hθj : 0 ≤ θ j := h0 j
    have hξj : 0 ≤ 1 - θ j / lamOk j := by
      by_cases hlam : lamOk j = 0
      · simp [hlam]
      · have hpos : 0 < lamOk j := lt_of_le_of_ne ((h0 j).trans (h1 j)) (Ne.symm hlam)
        rw [sub_nonneg, div_le_one hpos]; exact h1 j
    positivity
  have hS_blk := fromBlocks_diagCov_posSemidef hlamKo hw_nonneg
  rw [multivariateGaussian_prod_multivariateGaussian_zero hS_blk,
    Measure.map_map (by fun_prop) (by fun_prop)]
  let ξ : Fin n → ℝ := fun j ↦ 1 - θ j / lamOk j
  have hcomp : ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 fun j ↦ ξ j * p.1 j + p.2 j) ∘
      fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
        ((EuclideanSpace.sumEquivProd z).1, (EuclideanSpace.sumEquivProd z).2)) =
      fun z ↦ (channelActionMat ξ).toEuclideanLin z + 0 := by
    funext z; rw [add_zero, channelActionMat_toEuclideanLin]; rfl
  rw [hcomp, map_affine_multivariateGaussian 0 hS_blk (channelActionMat ξ) 0,
    map_zero, add_zero, channelActionMat_mul_fromBlocks_mul_transpose]
  congr 1; ext i j; simp only [diagCov_apply, ξ]; split_ifs <;> [ring; rfl]

/-- Variance ratio `u_j = \sigma^2_{\hat{x}^{\mathrm{ko}}_j} / \sigma^2_{\hat{x}^{\mathrm{ok}}_j}
= 1 - r_j \xi_j` between compressed anomalous and normal components (`arxiv.tex:502`). -/
theorem anomalousOutputVar_div_normalOutputVar {lamOk lamKo θ : ℝ}
    (hlamOk : 0 < lamOk) (h1 : θ < lamOk) :
    ((1 - θ / lamOk) * (lamKo * (1 - θ / lamOk) + θ)) / (lamOk - θ) =
      1 - (1 - lamKo / lamOk) * (1 - θ / lamOk) := by
  field_simp [hlamOk.ne', (sub_pos.mpr h1).ne']; ring

/-- Positivity `1 - r_j \xi_j > 0` of the variance ratio for strictly positive source variances
and `0 \le \theta_j < \lambda^{\mathrm{ok}}_j`. -/
theorem zero_lt_one_sub_r_mul_xi {lamOk lamKo θ : ℝ}
    (hlamOk : 0 < lamOk) (hlamKo : 0 < lamKo) (h0 : 0 ≤ θ) (h1 : θ < lamOk) :
    0 < 1 - (1 - lamKo / lamOk) * (1 - θ / lamOk) := by
  have hξ : 0 < 1 - θ / lamOk := sub_pos.mpr ((div_lt_one hlamOk).mpr h1)
  have hid : 1 - (1 - lamKo / lamOk) * (1 - θ / lamOk) =
      (lamKo * (1 - θ / lamOk) + θ) / lamOk := by field_simp [hlamOk.ne']; ring
  rw [hid]; positivity

end GaussianAdditiveEncoder

/-! ### 2. Lemma 1 (`\label{lem:Gaussadd}`): achievability and converse rate bound -/

section Lemma1

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma inv_fromBlocks_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD.det_pos.ne')]
  simp [Matrix.fromBlocks_one]

private lemma integral_coord_mul_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a b : ι) :
    ∫ z : EuclideanSpace ℝ ι, z a * z b ∂multivariateGaussian 0 S = S a b := by
  let B : Matrix ι ι ℝ := Matrix.of fun i j ↦
    (if i = a ∧ j = b then (2 : ℝ)⁻¹ else 0) + (if i = b ∧ j = a then 2⁻¹ else 0)
  have hB : B.IsHermitian := by
    ext i j
    simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, and_comm, add_comm]
  have h := integral_inner_toEuclideanLin_sub_eq_trace_add
    (P := multivariateGaussian 0 S) IsGaussian.memLp_two_id hB 0
  simp only [sub_zero, integral_id_multivariateGaussian, map_zero, inner_zero_right, add_zero,
    covMatrix_multivariateGaussian 0 hS] at h
  have hpt : ∀ z : EuclideanSpace ℝ ι, ⟪z, B.toEuclideanLin z⟫ = z.ofLp a * z.ofLp b := fun z ↦ by
    have hmul : (B.toEuclideanLin z).ofLp = B.mulVec z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) B z
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change ∑ i, (B.toEuclideanLin z).ofLp i * z.ofLp i = z.ofLp a * z.ofLp b
    rw [hmul]
    simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, ite_and]
    rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx]) (by simp),
      Finset.sum_eq_single b (fun x _ hx ↦ by simp [hx]) (by simp),
      Finset.sum_eq_single b (fun x _ hx ↦ by simp [hx]) (by simp),
      Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp only [↓reduceIte]; ring
  change ∫ z, z.ofLp a * z.ofLp b ∂multivariateGaussian 0 S = S a b
  rw [← integral_congr_ae (.of_forall hpt), h]
  simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, ite_and]
  rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx]) (by simp),
    Finset.sum_eq_single b (fun x _ hx ↦ by simp [hx]) (by simp),
    Finset.sum_eq_single b (fun x _ hx ↦ by simp [hx]) (by simp),
    Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp only [↓reduceIte]
  have hsymm : S b a = S a b := by simpa using hS.isHermitian.apply a b
  linarith

/-- Under `gaussianAdditiveLaw lamOk θ` (`0 ≤ θ j ≤ lamOk j`), the expected squared Euclidean
distortion equals `∑ j, θ j` (`arxiv.tex:460`). -/
theorem gaussianAdditiveLaw_mseDistortion {n : ℕ} {lamOk θ : Fin n → ℝ}
    (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ lamOk j) :
    mseDistortion (gaussianAdditiveLaw lamOk θ) = ∑ j : Fin n, θ j := by
  have hS := gaussianAdditiveJointCov_posSemidef h0 h1
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (gaussianAdditiveJointCov lamOk θ)
  rw [mseDistortion_def, gaussianAdditiveLaw_def, integral_map (by fun_prop) (by fun_prop)]
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      ‖(WithLp.toLp 2 fun j ↦ v (Sum.inl j)) - (WithLp.toLp 2 fun j ↦ v (Sum.inr j))‖ ^ 2 =
      ∑ j : Fin n, (v (Sum.inl j) - v (Sum.inr j)) ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  have hproj : ∀ k : Fin n ⊕ Fin n,
      MemLp (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ v k) 2 μ := fun k ↦ by
    simpa using (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] ℝ)
  have hint : ∀ j : Fin n, Integrable (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
      (v (Sum.inl j) - v (Sum.inr j)) ^ 2) μ := fun j ↦
    ((hproj (Sum.inl j)).sub (hproj (Sum.inr j))).integrable_sq
  have hsum_int : ∀ s : Finset (Fin n),
      Integrable (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
        ∑ j ∈ s, (v (Sum.inl j) - v (Sum.inr j)) ^ 2) μ ∧
      ∫ v : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        (∑ j ∈ s, (v (Sum.inl j) - v (Sum.inr j)) ^ 2) ∂μ =
      ∑ j ∈ s, ∫ v : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        (v (Sum.inl j) - v (Sum.inr j)) ^ 2 ∂μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint a).add ih.1, by rw [integral_add (hint a) ih.1, ih.2]⟩
  rw [(hsum_int Finset.univ).2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint_prod : ∀ a b : Fin n ⊕ Fin n,
      Integrable (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ v a * v b) μ := fun a b ↦
    (hproj a).integrable_mul (hproj b)
  have hsq : ∀ v : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      (v (Sum.inl j) - v (Sum.inr j)) ^ 2 =
        (v (Sum.inl j) * v (Sum.inl j) - 2 * (v (Sum.inl j) * v (Sum.inr j))) +
          v (Sum.inr j) * v (Sum.inr j) := fun v ↦ by ring
  rw [integral_congr_ae (.of_forall hsq),
    integral_add (f := fun v ↦ v (Sum.inl j) * v (Sum.inl j) - 2 * (v (Sum.inl j) * v (Sum.inr j)))
      ((hint_prod _ _).sub ((hint_prod _ _).const_mul 2)) (hint_prod _ _),
    integral_sub (hint_prod _ _) ((hint_prod _ _).const_mul 2), integral_const_mul,
    integral_coord_mul_multivariateGaussian hS (Sum.inl j) (Sum.inl j),
    integral_coord_mul_multivariateGaussian hS (Sum.inl j) (Sum.inr j),
    integral_coord_mul_multivariateGaussian hS (Sum.inr j) (Sum.inr j)]
  simp only [gaussianAdditiveJointCov_def, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, diagCov_apply, ↓reduceIte]; ring

private lemma gaussianAdditiveChannelMat_mul_mul_transpose {n : ℕ} {lamOk θ : Fin n → ℝ}
    (hlamOk : ∀ j, 0 < lamOk j) :
    gaussianAdditiveChannelMat lamOk θ *
        Matrix.fromBlocks (diagCov lamOk) 0 0 (diagCov fun j ↦ θ j * (1 - θ j / lamOk j)) *
        (gaussianAdditiveChannelMat lamOk θ)ᵀ = gaussianAdditiveJointCov lamOk θ := by
  simp only [gaussianAdditiveChannelMat_def, gaussianAdditiveJointCov_def, diagCov_def,
    Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.diagonal_transpose]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply]
  all_goals by_cases hij : i = j <;> simp only [hij, ↓reduceIte, add_zero]
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ (hlamOk j).ne']
  · rw [sub_mul, one_mul, div_mul_cancel₀ _ (hlamOk j).ne']
  · field_simp [(hlamOk j).ne']; ring

private lemma inv_diagCov {n : ℕ} {v : Fin n → ℝ} (hv : ∀ j, 0 < v j) :
    (diagCov v)⁻¹ = diagCov (fun j ↦ (v j)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagCov_def, diagCov_def, Matrix.diagonal_mul_diagonal]
  ext a b; by_cases hab : a = b
  · subst hab; simp [mul_inv_cancel₀ (hv a).ne']
  · simp [hab]

private lemma mutualInfo_gaussianAdditiveLaw_of_lt {n : ℕ} {lamOk θ : Fin n → ℝ}
    (h0 : ∀ j, 0 < θ j) (h1 : ∀ j, θ j < lamOk j) :
    mutualInfo (gaussianAdditiveLaw lamOk θ) =
      ENNReal.ofReal (2⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j)) := by
  have hlamOk : ∀ j, 0 < lamOk j := fun j ↦ (h0 j).trans (h1 j)
  have hdiff : ∀ j, 0 < lamOk j - θ j := fun j ↦ sub_pos.mpr (h1 j)
  let S_joint := gaussianAdditiveJointCov lamOk θ
  let S_prod := Matrix.fromBlocks (diagCov lamOk) 0 0 (diagCov fun j ↦ lamOk j - θ j)
  have hS_joint : S_joint.PosDef := gaussianAdditiveJointCov_posDef h0 h1
  have hS_prod : S_prod.PosDef := fromBlocks_diagCov_posDef hlamOk hdiff
  let e : EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ᵐ
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.sumEquivProd.toHomeomorph.toMeasurableEquiv
  have hlaw : gaussianAdditiveLaw lamOk θ = (multivariateGaussian 0 S_joint).map e := by
    rw [gaussianAdditiveLaw_def]; rfl
  have hmarg : (gaussianAdditiveLaw lamOk θ).fst.prod (gaussianAdditiveLaw lamOk θ).snd =
      (multivariateGaussian 0 S_prod).map e := by
    rw [gaussianAdditiveLaw_fst (fun j ↦ (h0 j).le) (fun j ↦ (h1 j).le),
      gaussianAdditiveLaw_snd (fun j ↦ (h0 j).le) (fun j ↦ (h1 j).le),
      multivariateGaussian_prod_multivariateGaussian_zero hS_prod.posSemidef]; rfl
  rw [mutualInfo_def, hmarg, hlaw, klDiv_map_measurableEquiv _ _ e,
    klDiv_multivariateGaussian_same_mean 0 hS_joint hS_prod]
  congr 1
  have hdet_joint : S_joint.det = ∏ j : Fin n, θ j * (lamOk j - θ j) := by
    have hfac : S_joint = gaussianAdditiveChannelMat lamOk θ *
        Matrix.fromBlocks (diagCov lamOk) 0 0 (diagCov fun j ↦ θ j * (1 - θ j / lamOk j)) *
        (gaussianAdditiveChannelMat lamOk θ)ᵀ :=
      (gaussianAdditiveChannelMat_mul_mul_transpose hlamOk).symm
    have hC_det : (gaussianAdditiveChannelMat lamOk θ).det = 1 := by
      rw [gaussianAdditiveChannelMat_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hC_det, one_mul, mul_one,
      Matrix.det_fromBlocks_zero₁₂, diagCov_det, diagCov_det, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; field_simp [(hlamOk j).ne']
  have hdet_prod : S_prod.det = ∏ j : Fin n, lamOk j * (lamOk j - θ j) := by
    rw [Matrix.det_fromBlocks_zero₁₂, diagCov_det, diagCov_det, ← Finset.prod_mul_distrib]
  have hdet_div : S_prod.det / S_joint.det = ∏ j : Fin n, (lamOk j / θ j) := by
    rw [hdet_prod, hdet_joint, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; field_simp [(h0 j).ne', (hdiff j).ne']
  have htrace : (S_prod⁻¹ * S_joint).trace = (Fintype.card (Fin n ⊕ Fin n) : ℝ) := by
    rw [inv_fromBlocks_zero (diagCov_posDef hlamOk) (diagCov_posDef hdiff),
      inv_diagCov hlamOk, inv_diagCov hdiff]
    simp only [S_joint, gaussianAdditiveJointCov_def, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, add_zero, zero_add, Matrix.trace, Matrix.diag_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, diagCov_def,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ↓reduceIte,
      Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    congr 1 <;>
      simp only [inv_mul_cancel₀ (hlamOk _).ne', inv_mul_cancel₀ (hdiff _).ne',
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hdet_div, Real.log_prod (fun j _ ↦ div_ne_zero (hlamOk j).ne' (h0 j).ne'), htrace]; ring

/-- Bit-valued mutual information rate of `gaussianAdditiveLaw lamOk θ` when `0 < θ j < lamOk j`
(`arxiv.tex:430`). -/
theorem gaussianAdditiveLaw_rateBits_of_lt {n : ℕ} {lamOk θ : Fin n → ℝ}
    (h0 : ∀ j, 0 < θ j) (h1 : ∀ j, θ j < lamOk j) :
    rateBits (gaussianAdditiveLaw lamOk θ) =
      (2 * Real.log 2)⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j) := by
  have hnonneg : 0 ≤ 2⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
      Real.log_nonneg ((one_le_div (h0 j)).mpr (h1 j).le))
  rw [rateBits_def, mutualInfo_gaussianAdditiveLaw_of_lt h0 h1,
    ENNReal.toReal_ofReal hnonneg, div_eq_mul_inv, mul_inv]; ring

/-- Bit-valued mutual information rate of `gaussianAdditiveLaw lamOk θ` for all `0 < θ j ≤ lamOk j`,
including boundary coordinates `θ j = lamOk j` where the rate contribution vanishes
(`arxiv.tex:430`). -/
theorem gaussianAdditiveLaw_rateBits {n : ℕ} {lamOk θ : Fin n → ℝ}
    (h0 : ∀ j, 0 < θ j) (h1 : ∀ j, θ j ≤ lamOk j) :
    rateBits (gaussianAdditiveLaw lamOk θ) =
      (2 * Real.log 2)⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j) := by
  classical
  let ι := {j : Fin n // θ j < lamOk j}
  let κ := {j : Fin n // ¬ θ j < lamOk j}
  let m := Fintype.card ι
  let eι : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let lamOk' : Fin m → ℝ := fun k ↦ lamOk (eι k).1
  let θ' : Fin m → ℝ := fun k ↦ θ (eι k).1
  have h0' : ∀ k, 0 < θ' k := fun k ↦ h0 (eι k).1
  have h1' : ∀ k, θ' k < lamOk' k := fun k ↦ (eι k).2
  have hκ_eq : ∀ k : κ, θ k.1 = lamOk k.1 := fun k ↦ le_antisymm (h1 k.1) (not_lt.mp k.2)
  have hdisj : ∀ (a : Fin m) (b : κ), (eι a).1 ≠ b.1 := fun a b heq ↦ b.2 (heq ▸ (eι a).2)
  let σ : Fin n ≃ Fin m ⊕ κ :=
    (Equiv.sumCompl (fun j : Fin n ↦ θ j < lamOk j)).symm.trans
      (Equiv.sumCongr eι.symm (Equiv.refl κ))
  let φFun : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) := fun p ↦
    ((WithLp.toLp 2 fun k ↦ p.1 (σ.symm (Sum.inl k)),
      WithLp.toLp 2 fun k ↦ p.2 (σ.symm (Sum.inl k))),
     (WithLp.toLp 2 fun k ↦ p.1 (σ.symm (Sum.inr k)),
      WithLp.toLp 2 fun k ↦ p.2 (σ.symm (Sum.inr k))))
  let φInv : ((EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ)) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun q ↦
    (WithLp.toLp 2 fun j ↦ match σ j with | Sum.inl k => q.1.1 k | Sum.inr k => q.2.1 k,
     WithLp.toLp 2 fun j ↦ match σ j with | Sum.inl k => q.1.2 k | Sum.inr k => q.2.2 k)
  have htoLp_meas : ∀ {α β : Type} [Fintype α] [MeasurableSpace β] (f : α → β → ℝ),
      (∀ a, Measurable (f a)) →
      Measurable fun x ↦ (WithLp.toLp 2 fun a ↦ f a x : EuclideanSpace ℝ α) := fun _ hf ↦
    (PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hf)
  let φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ᵐ
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) :=
    { toFun := φFun, invFun := φInv
      left_inv := fun p ↦ by
        ext j <;> (dsimp only [φFun, φInv]; rcases h : σ j with k | k <;>
          simp [(Equiv.eq_symm_apply σ).mpr h])
      right_inv := fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by ext k <;> simp [φFun, φInv]
      measurable_toFun :=
        ((htoLp_meas _ fun _ ↦ by fun_prop).prodMk (htoLp_meas _ fun _ ↦ by fun_prop)).prodMk
          ((htoLp_meas _ fun _ ↦ by fun_prop).prodMk (htoLp_meas _ fun _ ↦ by fun_prop))
      measurable_invFun :=
        (htoLp_meas _ fun j ↦ by cases σ j <;> dsimp only <;> fun_prop).prodMk
          (htoLp_meas _ fun j ↦ by cases σ j <;> dsimp only <;> fun_prop) }
  let νκ : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) :=
    (multivariateGaussian (0 : EuclideanSpace ℝ κ) (Matrix.diagonal fun k : κ ↦ lamOk k.1)).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ κ) (0 : Matrix κ κ ℝ))
  have hνκ_prob : IsProbabilityMeasure νκ := inferInstance
  let τ : ((Fin m ⊕ Fin m) ⊕ (κ ⊕ κ)) ≃ (Fin n ⊕ Fin n) :=
    ((σ.sumCongr σ).trans (Equiv.sumSumSumComm _ _ _ _)).symm
  let ψ : EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ᵐ
      EuclideanSpace ℝ ((Fin m ⊕ Fin m) ⊕ (κ ⊕ κ)) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ x (τ k)
      invFun := fun y ↦ WithLp.toLp 2 fun j ↦ y (τ.symm j)
      left_inv := fun x ↦ by ext j; simp
      right_inv := fun y ↦ by ext k; simp
      measurable_toFun := htoLp_meas _ fun _ ↦ by fun_prop
      measurable_invFun := htoLp_meas _ fun _ ↦ by fun_prop }
  let pack : EuclideanSpace ℝ ((Fin m ⊕ Fin m) ⊕ (κ ⊕ κ)) →
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) := fun z ↦
    ((WithLp.toLp 2 fun k ↦ z (Sum.inl (Sum.inl k)),
      WithLp.toLp 2 fun k ↦ z (Sum.inl (Sum.inr k))),
     (WithLp.toLp 2 fun k ↦ z (Sum.inr (Sum.inl k)),
      WithLp.toLp 2 fun k ↦ z (Sum.inr (Sum.inr k))))
  have hS_prod_κ : (Matrix.fromBlocks (Matrix.diagonal fun k : κ ↦ lamOk k.1) 0 0
      (0 : Matrix κ κ ℝ)).PosSemidef := by
    have hblk : Matrix.fromBlocks (Matrix.diagonal fun k : κ ↦ lamOk k.1) 0 0
        (0 : Matrix κ κ ℝ) =
        Matrix.diagonal (Sum.elim (fun k : κ ↦ lamOk k.1) (fun _ : κ ↦ (0 : ℝ))) := by
      ext a b; rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.diagonal_apply]
    rw [hblk]
    exact Matrix.PosSemidef.diagonal fun x ↦
      Sum.casesOn x (fun k ↦ (h0 k.1).le.trans (h1 k.1)) (fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0))
  have hpush_block : ∀ (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
      (B₁ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (B₂ : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ),
      A.PosSemidef → B₁.PosSemidef → B₂.PosSemidef →
      A.submatrix τ τ = Matrix.fromBlocks B₁ 0 0 B₂ →
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) A).map
        (fun v ↦ (WithLp.toLp 2 fun j ↦ v (Sum.inl j),
          WithLp.toLp 2 fun j ↦ v (Sum.inr j)))).map φ =
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin m ⊕ Fin m)) B₁).map
        (fun w ↦ (WithLp.toLp 2 fun k ↦ w (Sum.inl k),
          WithLp.toLp 2 fun k ↦ w (Sum.inr k)))).prod
      ((multivariateGaussian (0 : EuclideanSpace ℝ (κ ⊕ κ)) B₂).map
        (fun w ↦ (WithLp.toLp 2 fun k ↦ w (Sum.inl k),
          WithLp.toLp 2 fun k ↦ w (Sum.inr k)))) := by
    intro A B₁ B₂ hA hB₁ hB₂ hsub
    have hB_full : (Matrix.fromBlocks B₁ 0 0 B₂).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
      · ext i j; rcases i with i | i <;> rcases j with j | j <;>
          simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.zero_apply, star_trivial]
        · exact congr_fun (congr_fun hB₁.1 i) j
        · exact congr_fun (congr_fun hB₂.1 i) j
      · have hquad : star v ⬝ᵥ (Matrix.fromBlocks B₁ 0 0 B₂ *ᵥ v) =
            star (v ∘ Sum.inl) ⬝ᵥ (B₁ *ᵥ (v ∘ Sum.inl)) +
              star (v ∘ Sum.inr) ⬝ᵥ (B₂ *ᵥ (v ∘ Sum.inr)) := by
          simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
        rw [hquad]
        exact add_nonneg (hB₁.dotProduct_mulVec_nonneg _) (hB₂.dotProduct_mulVec_nonneg _)
    have hcomp1 : (φ ∘ fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
        (WithLp.toLp 2 fun j ↦ v (Sum.inl j), WithLp.toLp 2 fun j ↦ v (Sum.inr j))) =
        pack ∘ ψ := by funext v; ext k <;> rfl
    have hpush_ψ : (multivariateGaussian 0 A).map ψ =
        multivariateGaussian 0 (Matrix.fromBlocks B₁ 0 0 B₂) := by
      change (multivariateGaussian 0 A).map (fun x ↦ WithLp.toLp 2 fun k ↦ x (τ k)) = _
      rw [map_comp_multivariateGaussian 0 hA τ, hsub]; congr 1
    have hsplit : pack =
        (Prod.map
          (fun w : EuclideanSpace ℝ (Fin m ⊕ Fin m) ↦
            (WithLp.toLp 2 fun k ↦ w (Sum.inl k), WithLp.toLp 2 fun k ↦ w (Sum.inr k)))
          (fun w : EuclideanSpace ℝ (κ ⊕ κ) ↦
            (WithLp.toLp 2 fun k ↦ w (Sum.inl k), WithLp.toLp 2 fun k ↦ w (Sum.inr k)))) ∘
        fun z : EuclideanSpace ℝ ((Fin m ⊕ Fin m) ⊕ (κ ⊕ κ)) ↦
          ((EuclideanSpace.sumEquivProd z).1, (EuclideanSpace.sumEquivProd z).2) := rfl
    rw [Measure.map_map φ.measurable (by fun_prop), hcomp1,
      ← Measure.map_map (by fun_prop) ψ.measurable, hpush_ψ, hsplit,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← multivariateGaussian_prod_multivariateGaussian_zero hB_full,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have hφ_law : (gaussianAdditiveLaw lamOk θ).map φ =
      (gaussianAdditiveLaw lamOk' θ').prod νκ := by
    rw [gaussianAdditiveLaw_def, gaussianAdditiveLaw_def]
    have hsub : (gaussianAdditiveJointCov lamOk θ).submatrix τ τ =
        Matrix.fromBlocks (gaussianAdditiveJointCov lamOk' θ') 0 0
          (Matrix.fromBlocks (Matrix.diagonal fun k : κ ↦ lamOk k.1) 0 0 (0 : Matrix κ κ ℝ)) := by
      ext a b; rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
        simp [gaussianAdditiveJointCov_def, diagCov_apply, Matrix.diagonal_apply,
          lamOk', θ', hκ_eq, τ, σ, hdisj, fun x y ↦ (hdisj x y).symm,
          Subtype.coe_inj, eι.injective.eq_iff]
      rfl
    rw [hpush_block _ _ _
      (gaussianAdditiveJointCov_posSemidef (fun j ↦ (h0 j).le) h1)
      (gaussianAdditiveJointCov_posSemidef (fun k ↦ (h0' k).le) (fun k ↦ (h1' k).le))
      hS_prod_κ hsub]
    congr 1; exact (multivariateGaussian_prod_multivariateGaussian_zero hS_prod_κ).symm
  have hφ_marg : ((gaussianAdditiveLaw lamOk θ).fst.prod (gaussianAdditiveLaw lamOk θ).snd).map φ =
      ((gaussianAdditiveLaw lamOk' θ').fst.prod (gaussianAdditiveLaw lamOk' θ').snd).prod νκ := by
    have hS_orig_prod := fromBlocks_diagCov_posSemidef
      (fun j ↦ (h0 j).le.trans (h1 j)) (fun j ↦ sub_nonneg.mpr (h1 j))
    have hS_m_prod := fromBlocks_diagCov_posSemidef
      (fun k ↦ (h0' k).le.trans (h1' k).le) (fun k ↦ sub_nonneg.mpr (h1' k).le)
    rw [gaussianAdditiveLaw_fst (fun j ↦ (h0 j).le) h1,
      gaussianAdditiveLaw_snd (fun j ↦ (h0 j).le) h1,
      gaussianAdditiveLaw_fst (fun k ↦ (h0' k).le) (fun k ↦ (h1' k).le),
      gaussianAdditiveLaw_snd (fun k ↦ (h0' k).le) (fun k ↦ (h1' k).le),
      multivariateGaussian_prod_multivariateGaussian_zero hS_orig_prod,
      multivariateGaussian_prod_multivariateGaussian_zero hS_m_prod]
    have hsub : (Matrix.fromBlocks (diagCov lamOk) 0 0
          (diagCov fun j ↦ lamOk j - θ j)).submatrix τ τ =
        Matrix.fromBlocks
          (Matrix.fromBlocks (diagCov lamOk') 0 0 (diagCov fun k ↦ lamOk' k - θ' k)) 0 0
          (Matrix.fromBlocks (Matrix.diagonal fun k : κ ↦ lamOk k.1) 0 0 (0 : Matrix κ κ ℝ)) := by
      ext a b; rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
        simp [diagCov_apply, Matrix.diagonal_apply, lamOk', θ', hκ_eq, τ, σ,
          hdisj, fun x y ↦ (hdisj x y).symm, Subtype.coe_inj, eι.injective.eq_iff]
      rfl
    exact (hpush_block _ _ _ hS_orig_prod hS_m_prod hS_prod_κ hsub).trans
      (by congr 1; exact (multivariateGaussian_prod_multivariateGaussian_zero hS_prod_κ).symm)
  have hmi : mutualInfo (gaussianAdditiveLaw lamOk θ) =
      mutualInfo (gaussianAdditiveLaw lamOk' θ') := by
    rw [mutualInfo_def, ← klDiv_map_measurableEquiv _ _ φ, hφ_law, hφ_marg,
      klDiv_prod_eq_mutualInfo_add, Measure.fst_prod, Measure.snd_prod,
      klDiv_self, mutualInfo_prod, zero_add, add_zero, ← mutualInfo_def]
  have hsum_eq : ∑ j : Fin n, Real.log (lamOk j / θ j) =
      ∑ k : Fin m, Real.log (lamOk' k / θ' k) := by
    rw [← Equiv.sum_comp σ.symm (fun j ↦ Real.log (lamOk j / θ j)), Fintype.sum_sum_type]
    have hκ_zero : ∑ k : κ, Real.log (lamOk (σ.symm (Sum.inr k)) / θ (σ.symm (Sum.inr k))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have heq : σ.symm (Sum.inr k) = k.1 := rfl
      rw [heq, ← hκ_eq k, div_self (h0 k.1).ne', Real.log_one]
    rw [hκ_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : σ.symm (Sum.inl k) = (eι k).1 := rfl; rw [heq]
  have hbits : rateBits (gaussianAdditiveLaw lamOk θ) =
      rateBits (gaussianAdditiveLaw lamOk' θ') := by rw [rateBits_def, hmi, ← rateBits_def]
  rw [hbits, gaussianAdditiveLaw_rateBits_of_lt h0' h1', hsum_eq]

private noncomputable def shearEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ᵐ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toFun p := (p.1 - p.2, p.2)
  invFun q := (q.1 + q.2, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

private lemma map_shearEquiv_volume_prod {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν] :
    (((volume : Measure (EuclideanSpace ℝ (Fin n))).prod ν).map (shearEquiv n)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).prod ν := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (shearEquiv n).measurable (hs.prod ht),
    Measure.prod_apply_symm ((shearEquiv n).measurable (hs.prod ht)),
    ← Measure.prod_prod, Measure.prod_apply_symm (hs.prod ht)]
  refine lintegral_congr fun y ↦ ?_
  change volume {x : EuclideanSpace ℝ (Fin n) | (x, y) ∈ shearEquiv n ⁻¹' (s ×ˢ t)} =
    volume {x : EuclideanSpace ℝ (Fin n) | (x, y) ∈ s ×ˢ t}
  by_cases hy : y ∈ t
  · have hpre : {x : EuclideanSpace ℝ (Fin n) | (x, y) ∈ shearEquiv n ⁻¹' (s ×ˢ t)} =
        (fun x ↦ x + (-y)) ⁻¹' s := by ext x; simp [shearEquiv, sub_eq_add_neg, hy]
    have hpre2 : {x : EuclideanSpace ℝ (Fin n) | (x, y) ∈ s ×ˢ t} = s := by ext x; simp [hy]
    rw [hpre, hpre2, measure_preimage_add_right]
  · have hpre : {x : EuclideanSpace ℝ (Fin n) | (x, y) ∈ shearEquiv n ⁻¹' (s ×ˢ t)} = ∅ := by
      ext x; simp [shearEquiv, hy]
    have hpre2 : {x : EuclideanSpace ℝ (Fin n) | (x, y) ∈ s ×ˢ t} = ∅ := by ext x; simp [hy]
    rw [hpre, hpre2]

private lemma log_div_multivariateGaussianPDFReal {n : ℕ}
    {m₁ : EuclideanSpace ℝ (Fin n)} {S₁ S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosDef) (hS₀ : S₀.PosDef) (x y : EuclideanSpace ℝ (Fin n)) :
    Real.log (multivariateGaussianPDFReal m₁ S₁ x / multivariateGaussianPDFReal 0 S₀ y) =
      2⁻¹ * (Real.log (S₀.det / S₁.det) -
        ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ + ⟪y - 0, S₀⁻¹.toEuclideanLin (y - 0)⟫) := by
  have hdet₁ : 0 < S₁.det := hS₁.det_pos; have hdet₀ : 0 < S₀.det := hS₀.det_pos
  rw [Real.log_div (multivariateGaussianPDFReal_pos hdet₁ m₁ x).ne'
    (multivariateGaussianPDFReal_pos hdet₀ 0 y).ne',
    multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]; dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₁ _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₀ _).ne',
    Real.log_exp, Real.log_exp, Real.log_rpow hdet₁, Real.log_rpow hdet₀,
    Real.log_div hdet₀.ne' hdet₁.ne']; ring

private lemma llr_withDensity_eq {α : Type*} [MeasurableSpace α]
    (M₀ : Measure α) [SigmaFinite M₀] {f g : α → ℝ≥0∞}
    [SigmaFinite (M₀.withDensity f)] [SigmaFinite (M₀.withDensity g)]
    (hf : Measurable f) (hg : Measurable g)
    (hf_pos : ∀ x, 0 < f x) (hf_top : ∀ x, f x ≠ ⊤)
    (hg_pos : ∀ x, 0 < g x) (hg_top : ∀ x, g x ≠ ⊤) :
    (M₀.withDensity f) ≪ (M₀.withDensity g) ∧ (M₀.withDensity g) ≪ (M₀.withDensity f) ∧
      (M₀.withDensity g) ≪ M₀ ∧
      llr (M₀.withDensity f) (M₀.withDensity g) =ᵐ[M₀]
        fun x ↦ Real.log ((f x).toReal / (g x).toReal) := by
  have hM₀_ac : ∀ {h : α → ℝ≥0∞},
      (∀ x, 0 < h x) → (∀ x, h x ≠ ⊤) → Measurable h → M₀ ≪ M₀.withDensity h := by
    intro h hh_pos hh_top hh
    have hof : (fun x ↦ ENNReal.ofReal (h x).toReal) = h :=
      funext fun x ↦ ENNReal.ofReal_toReal (hh_top x)
    rw [← hof]
    exact absolutelyContinuous_withDensity_ofReal hh.ennreal_toReal.aemeasurable
      (.of_forall fun x ↦ ENNReal.toReal_pos (hh_pos x).ne' (hh_top x))
  have hM₀_f : M₀ ≪ M₀.withDensity f := hM₀_ac hf_pos hf_top hf
  have hM₀_g : M₀ ≪ M₀.withDensity g := hM₀_ac hg_pos hg_top hg
  have hf_M₀ : M₀.withDensity f ≪ M₀ := withDensity_absolutelyContinuous _ _
  have hg_M₀ : M₀.withDensity g ≪ M₀ := withDensity_absolutelyContinuous _ _
  refine ⟨hf_M₀.trans hM₀_g, hg_M₀.trans hM₀_f, hg_M₀, ?_⟩
  have h1 := Measure.rnDeriv_withDensity M₀ hf
  have h2 := Measure.rnDeriv_withDensity M₀ hg
  have hadd1 := hM₀_f.ae_le (TauCeti.llr_add_llr hf_M₀ (hf_M₀.trans hM₀_g))
  have hadd2 := hM₀_g.ae_le (TauCeti.llr_add_llr hg_M₀ Measure.AbsolutelyContinuous.rfl)
  have hself : llr (M₀.withDensity g) (M₀.withDensity g) =ᵐ[M₀] 0 := hM₀_g.ae_le <| by
    filter_upwards [Measure.rnDeriv_self (M₀.withDensity g)] with x hx; simp [llr, hx]
  filter_upwards [h1, h2, hadd1, hadd2, hself] with x hx1 hx2 ha1 ha2 hs
  have hsub : llr (M₀.withDensity f) (M₀.withDensity g) x =
      llr (M₀.withDensity f) M₀ x - llr (M₀.withDensity g) M₀ x := by
    have ha1' : llr (M₀.withDensity f) M₀ x + llr M₀ (M₀.withDensity g) x =
        llr (M₀.withDensity f) (M₀.withDensity g) x := ha1
    have ha2' : llr (M₀.withDensity g) M₀ x + llr M₀ (M₀.withDensity g) x = 0 := by
      simpa [hs] using ha2
    linarith
  rw [hsub, llr, llr, hx1, hx2,
    ← Real.log_div (ENNReal.toReal_pos (hf_pos x).ne' (hf_top x)).ne'
      (ENNReal.toReal_pos (hg_pos x).ne' (hg_top x)).ne']

private lemma shear_gaussian_prod_ac_and_llr {n : ℕ}
    {m₁ : EuclideanSpace ℝ (Fin n)} {S₁ S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosDef) (hS₀ : S₀.PosDef)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν] :
    ((multivariateGaussian m₁ S₁).prod ν) ≪
        (((multivariateGaussian 0 S₀).prod ν).map (shearEquiv n)) ∧
      (((multivariateGaussian 0 S₀).prod ν).map (shearEquiv n)) ≪
        ((multivariateGaussian m₁ S₁).prod ν) ∧
      (((multivariateGaussian 0 S₀).prod ν).map (shearEquiv n)) ≪
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod ν) ∧
      llr ((multivariateGaussian m₁ S₁).prod ν)
          (((multivariateGaussian 0 S₀).prod ν).map (shearEquiv n)) =ᵐ[
          (volume : Measure (EuclideanSpace ℝ (Fin n))).prod ν]
        fun q ↦ 2⁻¹ * (Real.log (S₀.det / S₁.det) -
          ⟪q.1 - m₁, S₁⁻¹.toEuclideanLin (q.1 - m₁)⟫ +
          ⟪(q.1 + q.2) - 0, S₀⁻¹.toEuclideanLin ((q.1 + q.2) - 0)⟫) := by
  have hπ_eq : (multivariateGaussian m₁ S₁).prod ν =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod ν).withDensity
        ((multivariateGaussianPDF m₁ S₁).comp Prod.fst) := by
    rw [multivariateGaussian_eq_withDensity hS₁ m₁,
      prod_withDensity_left (measurable_multivariateGaussianPDF m₁ S₁)]; rfl
  have hR_eq : ((multivariateGaussian 0 S₀).prod ν).map (shearEquiv n) =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod ν).withDensity
        ((multivariateGaussianPDF 0 S₀).comp (Prod.fst + Prod.snd)) := by
    rw [multivariateGaussian_eq_withDensity hS₀ 0,
      prod_withDensity_left (measurable_multivariateGaussianPDF 0 S₀),
      MeasurableEquiv.map_withDensity, map_shearEquiv_volume_prod]; rfl
  have : SigmaFinite (((volume : Measure (EuclideanSpace ℝ (Fin n))).prod ν).withDensity
      ((multivariateGaussianPDF m₁ S₁).comp Prod.fst)) := by rw [← hπ_eq]; infer_instance
  have : SigmaFinite (((volume : Measure (EuclideanSpace ℝ (Fin n))).prod ν).withDensity
      ((multivariateGaussianPDF 0 S₀).comp (Prod.fst + Prod.snd))) := by
    rw [← hR_eq]; infer_instance
  obtain ⟨h1, h2, h3, hllr⟩ := llr_withDensity_eq
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod ν)
    ((measurable_multivariateGaussianPDF m₁ S₁).comp measurable_fst)
    ((measurable_multivariateGaussianPDF 0 S₀).comp (measurable_fst.add measurable_snd))
    (fun q ↦ multivariateGaussianPDF_pos hS₁.det_pos m₁ q.1)
    (fun q ↦ multivariateGaussianPDF_ne_top m₁ S₁ q.1)
    (fun q ↦ multivariateGaussianPDF_pos hS₀.det_pos 0 (q.1 + q.2))
    (fun q ↦ multivariateGaussianPDF_ne_top 0 S₀ (q.1 + q.2))
  rw [hπ_eq, hR_eq]
  refine ⟨h1, h2, h3, hllr.trans (.of_forall fun q ↦ ?_)⟩
  simp only [Function.comp_apply, Pi.add_apply, toReal_multivariateGaussianPDF]
  exact log_div_multivariateGaussianPDFReal hS₁ hS₀ q.1 (q.1 + q.2)

private lemma ofReal_integral_llr_le_klDiv {α : Type*} [MeasurableSpace α]
    {γ π R : Measure α} [IsProbabilityMeasure γ] [IsProbabilityMeasure π] [IsProbabilityMeasure R]
    (hγπ : γ ≪ π) (hπR : π ≪ R) (hπR_int : Integrable (llr π R) γ) :
    ENNReal.ofReal (∫ x, llr π R x ∂γ) ≤ klDiv γ R := by
  have hγR : γ ≪ R := hγπ.trans hπR
  have hchain := TauCeti.llr_add_llr hγπ hγR
  by_cases hγπ_int : Integrable (llr γ π) γ
  · have hγR_int : Integrable (llr γ R) γ := (integrable_congr hchain).1 (hγπ_int.add hπR_int)
    have hnonneg : 0 ≤ ∫ x, llr γ π x ∂γ := by
      have h0 := integral_llr_add_sub_measure_univ_nonneg hγπ hγπ_int
      simp only [probReal_univ, add_sub_cancel_right] at h0; exact h0
    rw [klDiv_of_ac_of_integrable hγR hγR_int, ← integral_congr_ae hchain, Pi.add_def,
      integral_add hγπ_int hπR_int]
    simp only [probReal_univ, add_sub_cancel_right]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hnonneg)
  · have hγR_not_int : ¬ Integrable (llr γ R) γ := fun h ↦
      hγπ_int <| (integrable_add_iff_integrable_left' hπR_int).1 <| (integrable_congr hchain).2 h
    rw [klDiv_of_not_integrable hγR_not_int]; exact le_top

private lemma inv_mul_sub_smul_one_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 < ε) (hS : (C + ε • (1 : Matrix ι ι ℝ)).PosDef) :
    ((C + ε • (1 : Matrix ι ι ℝ))⁻¹ * C).trace ≤ (Fintype.card ι : ℝ) := by
  have hmul : (C + ε • (1 : Matrix ι ι ℝ))⁻¹ * C = 1 - ε • (C + ε • (1 : Matrix ι ι ℝ))⁻¹ := by
    calc (C + ε • (1 : Matrix ι ι ℝ))⁻¹ * C
        = (C + ε • (1 : Matrix ι ι ℝ))⁻¹ * ((C + ε • 1) - ε • 1) := by simp
      _ = (C + ε • (1 : Matrix ι ι ℝ))⁻¹ * (C + ε • 1) -
            (C + ε • (1 : Matrix ι ι ℝ))⁻¹ * (ε • 1) := Matrix.mul_sub _ _ _
      _ = 1 - ε • (C + ε • (1 : Matrix ι ι ℝ))⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
              Matrix.mul_smul, Matrix.mul_one]
  rw [hmul, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul]
  linarith [mul_nonneg hε.le hS.inv.posSemidef.trace_nonneg]

private lemma det_add_smul_one_le_prod {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.PosSemidef) {ε : ℝ} (hε : 0 < ε) {θ : Fin n → ℝ} (hdiag : ∀ j, C j j ≤ θ j) :
    (C + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≤ ∏ j : Fin n, (θ j + ε) := by
  have hpsd : (C + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    simpa only [add_comm] using ((Matrix.PosDef.one.smul hε).add_posSemidef hC).posSemidef
  suffices h : ∀ s : Finset (Fin n), ∏ j ∈ s, (C + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) j j ≤
      ∏ j ∈ s, (θ j + ε) from (Matrix.PosSemidef.det_le_prod_diag_of_fischer hpsd).trans (h _)
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha1 : 0 ≤ (C + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) a a := by
      have := hC.diag_nonneg (i := a); simp; linarith
    have ha2 : (C + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) a a ≤ θ a + ε := by simp; linarith [hdiag a]
    exact mul_le_mul ha2 ih (Finset.prod_nonneg fun j _ ↦ by
      have := hC.diag_nonneg (i := j); simp; linarith) (ha1.trans ha2)

private lemma integral_quad_combo {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (c : ℝ) (m : EuclideanSpace ℝ (Fin n))
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (h1 : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪q.1 - m, A.toEuclideanLin (q.1 - m)⟫) μ)
    (h2 : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪(q.1 + q.2) - 0, B.toEuclideanLin ((q.1 + q.2) - 0)⟫) μ) :
    ∫ q, 2⁻¹ * (c - ⟪q.1 - m, A.toEuclideanLin (q.1 - m)⟫ +
        ⟪(q.1 + q.2) - 0, B.toEuclideanLin ((q.1 + q.2) - 0)⟫) ∂μ =
      2⁻¹ * (c - (∫ q, ⟪q.1 - m, A.toEuclideanLin (q.1 - m)⟫ ∂μ) +
        (∫ q, ⟪(q.1 + q.2) - 0, B.toEuclideanLin ((q.1 + q.2) - 0)⟫ ∂μ)) := by
  have hsub : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      c - ⟪q.1 - m, A.toEuclideanLin (q.1 - m)⟫) μ := (integrable_const c).sub h1
  rw [integral_const_mul, integral_add hsub h2, integral_sub (integrable_const c) h1,
    integral_const, probReal_univ, one_smul]

private lemma le_mutualInfo_of_mse_eps {n : ℕ} {lamOk θ : Fin n → ℝ}
    (hlam : ∀ j, 0 < lamOk j) (hθ : ∀ j, 0 < θ j)
    {μ₁ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ₁]
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (hμ₁_R : μ₁ ≪ ((multivariateGaussian 0 (diagCov lamOk)).prod ν).map (shearEquiv n))
    (hP_W_mem : MemLp id 2 μ₁.fst)
    (hμ₁_sum : μ₁.map (fun q ↦ q.1 + q.2) = multivariateGaussian 0 (diagCov lamOk))
    (hC_W_diag : ∀ j : Fin n, (TauCeti.covMatrix μ₁.fst) j j ≤ θ j)
    {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (2⁻¹ * ∑ j : Fin n, Real.log (lamOk j / (θ j + ε))) ≤
      klDiv μ₁ (((multivariateGaussian 0 (diagCov lamOk)).prod ν).map (shearEquiv n)) := by
  obtain ⟨P_W, hP_W⟩ : ∃ P_W : Measure (EuclideanSpace ℝ (Fin n)), P_W = μ₁.fst := ⟨_, rfl⟩
  have hP_W_prob : IsProbabilityMeasure P_W := by rw [hP_W]; infer_instance
  have hP_W_mem' : MemLp id 2 P_W := by rw [hP_W]; exact hP_W_mem
  obtain ⟨m_W, hm_W⟩ : ∃ m_W : EuclideanSpace ℝ (Fin n), m_W = ∫ w, w ∂P_W := ⟨_, rfl⟩
  obtain ⟨C_W, hC_W⟩ : ∃ C_W : Matrix (Fin n) (Fin n) ℝ, C_W = TauCeti.covMatrix P_W := ⟨_, rfl⟩
  have hC_W_psd : C_W.PosSemidef := by rw [hC_W]; exact TauCeti.posSemidef_covMatrix P_W hP_W_mem'
  obtain ⟨S_ε, hS_ε⟩ : ∃ S_ε : Matrix (Fin n) (Fin n) ℝ,
      S_ε = C_W + ε • (1 : Matrix (Fin n) (Fin n) ℝ) := ⟨_, rfl⟩
  have hSε : S_ε.PosDef := by
    rw [hS_ε, add_comm]; exact (Matrix.PosDef.one.smul hε).add_posSemidef hC_W_psd
  obtain ⟨π, hπ⟩ : ∃ π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      π = (multivariateGaussian m_W S_ε).prod ν := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      R = ((multivariateGaussian 0 (diagCov lamOk)).prod ν).map (shearEquiv n) := ⟨_, rfl⟩
  have : IsProbabilityMeasure π := by rw [hπ]; infer_instance
  have : IsProbabilityMeasure R := by rw [hR]; infer_instance
  have hπR : π ≪ R ∧ R ≪ π ∧
      R ≪ ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod ν) ∧
      llr π R =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).prod ν]
        fun q ↦ 2⁻¹ * (Real.log ((diagCov lamOk).det / S_ε.det) -
          ⟪q.1 - m_W, S_ε⁻¹.toEuclideanLin (q.1 - m_W)⟫ +
          ⟪(q.1 + q.2) - 0, (diagCov lamOk)⁻¹.toEuclideanLin ((q.1 + q.2) - 0)⟫) := by
    rw [hπ, hR]; exact shear_gaussian_prod_ac_and_llr hSε (diagCov_posDef hlam) ν
  have hllr_μ₁ := ((show μ₁ ≪ R by rw [hR]; exact hμ₁_R).trans hπR.2.2.1).ae_le hπR.2.2.2
  have hadd_meas : Measurable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ q.1 + q.2) :=
    measurable_fst.add measurable_snd
  have hq1_base := integrable_inner_toEuclideanLin_sub_of_memLp_two hP_W_mem' S_ε⁻¹ m_W
  have hq2_base := integrable_inner_toEuclideanLin_sub_of_memLp_two
    (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (diagCov lamOk))
    IsGaussian.memLp_two_id (diagCov lamOk)⁻¹ 0
  have hint_q1 : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪q.1 - m_W, S_ε⁻¹.toEuclideanLin (q.1 - m_W)⟫) μ₁ := by
    have h := hq1_base; rw [hP_W] at h
    exact (integrable_map_measure h.aestronglyMeasurable measurable_fst.aemeasurable).mp h
  have hint_q2 : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪(q.1 + q.2) - 0, (diagCov lamOk)⁻¹.toEuclideanLin ((q.1 + q.2) - 0)⟫) μ₁ := by
    have h := hq2_base; rw [← hμ₁_sum] at h
    exact (integrable_map_measure h.aestronglyMeasurable hadd_meas.aemeasurable).mp h
  have hint_llr : Integrable (llr π R) μ₁ :=
    (integrable_congr hllr_μ₁).mpr ((((integrable_const _).sub hint_q1).add hint_q2).const_mul _)
  have hint_q1_val : ∫ q, ⟪q.1 - m_W, S_ε⁻¹.toEuclideanLin (q.1 - m_W)⟫ ∂μ₁ =
      (S_ε⁻¹ * C_W).trace := by
    have hmeas : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin n) ↦
        ⟪w - m_W, S_ε⁻¹.toEuclideanLin (w - m_W)⟫) μ₁.fst := by
      rw [← hP_W]; exact hq1_base.aestronglyMeasurable
    rw [← integral_map measurable_fst.aemeasurable hmeas, ← Measure.fst, ← hP_W,
      integral_inner_toEuclideanLin_sub_eq_trace_add hP_W_mem' hSε.inv.isHermitian m_W,
      ← hm_W, ← hC_W]
    simp only [sub_self, map_zero, inner_zero_right, add_zero]
  have hint_q2_val : ∫ q,
      ⟪(q.1 + q.2) - 0, (diagCov lamOk)⁻¹.toEuclideanLin ((q.1 + q.2) - 0)⟫ ∂μ₁ = (n : ℝ) := by
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ⟪x - 0, (diagCov lamOk)⁻¹.toEuclideanLin (x - 0)⟫) (μ₁.map (fun q ↦ q.1 + q.2)) := by
      rw [hμ₁_sum]; exact hq2_base.aestronglyMeasurable
    rw [← integral_map hadd_meas.aemeasurable hmeas, hμ₁_sum,
      integral_inner_toEuclideanLin_sub_eq_trace_add
        (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (diagCov lamOk))
        IsGaussian.memLp_two_id (diagCov_posDef hlam).inv.isHermitian 0]
    simp only [sub_zero, integral_id_multivariateGaussian, map_zero, inner_zero_right, add_zero,
      covMatrix_multivariateGaussian 0 (diagCov_posSemidef fun j ↦ (hlam j).le),
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (diagCov_posDef hlam).det_pos.ne'),
      Matrix.trace_one, Fintype.card_fin]
  have hint_llr_val : ∫ q, llr π R q ∂μ₁ =
      2⁻¹ * (Real.log ((diagCov lamOk).det / S_ε.det) - (S_ε⁻¹ * C_W).trace + (n : ℝ)) := by
    rw [integral_congr_ae hllr_μ₁,
      integral_quad_combo _ m_W S_ε⁻¹ (diagCov lamOk)⁻¹ hint_q1 hint_q2, hint_q1_val, hint_q2_val]
  have htr_le : (S_ε⁻¹ * C_W).trace ≤ (n : ℝ) := by
    simpa only [hS_ε, Fintype.card_fin] using
      inv_mul_sub_smul_one_trace C_W hε (by rwa [← hS_ε])
  have hdet_le : S_ε.det ≤ ∏ j : Fin n, (θ j + ε) := by
    rw [hS_ε]; exact det_add_smul_one_le_prod C_W hC_W_psd hε fun j ↦ by
      rw [hC_W, hP_W]; exact hC_W_diag j
  have hlog_le : 2⁻¹ * ∑ j : Fin n, Real.log (lamOk j / (θ j + ε)) ≤
      2⁻¹ * (Real.log ((diagCov lamOk).det / S_ε.det) - (S_ε⁻¹ * C_W).trace + (n : ℝ)) := by
    have hprod_pos : ∀ j : Fin n, 0 < lamOk j / (θ j + ε) := fun j ↦
      div_pos (hlam j) (add_pos (hθ j) hε)
    have hdiv_le : ∏ j : Fin n, (lamOk j / (θ j + ε)) ≤ (diagCov lamOk).det / S_ε.det := by
      rw [Finset.prod_div_distrib, diagCov_det]
      exact div_le_div_of_nonneg_left (a := ∏ j : Fin n, lamOk j)
        (b := ∏ j : Fin n, (θ j + ε)) (c := S_ε.det)
        (Finset.prod_nonneg fun j _ ↦ (hlam j).le) hSε.det_pos hdet_le
    rw [← Real.log_prod (fun j _ ↦ (hprod_pos j).ne')]
    linarith [Real.log_le_log (Finset.prod_pos fun j _ ↦ hprod_pos j) hdiv_le]
  rw [← hR]
  exact (ENNReal.ofReal_le_ofReal (hlog_le.trans_eq hint_llr_val.symm)).trans
    (ofReal_integral_llr_le_klDiv ((show μ₁ ≪ R by rw [hR]; exact hμ₁_R).trans hπR.2.1)
      hπR.1 hint_llr)

/-- **Information-theoretic converse lower bound (Lemma 1, `arxiv.tex:432`)**: for any Borel
probability measure `ρ` on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` with
`MemLp id 2 ρ`, normal first marginal `ρ.fst = multivariateGaussian 0 (diagCov lamOk)`
(`0 < lamOk j`), and componentwise mean-squared error `∫ p, (p.2 j - p.1 j) ^ 2 ∂ρ = θ j`
(`0 < θ j`), the mutual information is bounded below by
`ENNReal.ofReal (2⁻¹ * ∑ j, Real.log (lamOk j / θ j))`. -/
theorem le_mutualInfo_of_mse {n : ℕ} {lamOk θ : Fin n → ℝ}
    (hlam : ∀ j, 0 < lamOk j) (hθ : ∀ j, 0 < θ j)
    {ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ)
    (hfst : ρ.fst = multivariateGaussian 0 (diagCov lamOk))
    (hmse : ∀ j : Fin n, ∫ p, (p.2 j - p.1 j) ^ 2 ∂ρ = θ j) :
    ENNReal.ofReal (2⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j)) ≤ mutualInfo ρ := by
  by_cases htop : mutualInfo ρ = ⊤
  · rw [htop]; exact le_top
  let G_X := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (diagCov lamOk)
  let ν := ρ.snd
  have hmi_eq : mutualInfo ρ = klDiv ρ (G_X.prod ν) := by
    have h := klDiv_prod_snd_eq_mutualInfo_add ρ G_X
    rw [hfst, klDiv_self, add_zero] at h; exact h.symm
  have hρ_ac : ρ ≪ G_X.prod ν := (klDiv_ne_top_iff.mp (hmi_eq ▸ htop)).1
  let μ₁ := ρ.map (shearEquiv n)
  have hmi_shear : mutualInfo ρ = klDiv μ₁ ((G_X.prod ν).map (shearEquiv n)) := by
    rw [hmi_eq, ← klDiv_map_measurableEquiv ρ (G_X.prod ν) (shearEquiv n)]
  have hμ₁_R : μ₁ ≪ ((G_X.prod ν).map (shearEquiv n)) := hρ_ac.map (shearEquiv n).measurable
  have hadd_meas : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      q.1 + q.2) := measurable_fst.add measurable_snd
  have hsub_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      p.1 - p.2) := measurable_fst.sub measurable_snd
  have hP_W_eq : μ₁.fst = ρ.map (fun p ↦ p.1 - p.2) := by
    rw [Measure.fst, Measure.map_map measurable_fst (shearEquiv n).measurable]; rfl
  have hμ₁_sum : μ₁.map (fun q ↦ q.1 + q.2) = G_X := by
    rw [Measure.map_map hadd_meas (shearEquiv n).measurable]
    have hcomp : ((fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ q.1 + q.2) ∘
        shearEquiv n) = Prod.fst := by funext p; simp [shearEquiv]
    rw [hcomp, ← Measure.fst, hfst]
  have hP_W_mem : MemLp id 2 μ₁.fst := by
    rw [hP_W_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hsub_meas.aemeasurable).mpr
      ((hρ.continuousLinearMap_comp (ContinuousLinearMap.fst ℝ _ _)).sub
        (hρ.continuousLinearMap_comp (ContinuousLinearMap.snd ℝ _ _)))
  have hC_W_diag : ∀ j : Fin n, (TauCeti.covMatrix μ₁.fst) j j ≤ θ j := fun j ↦ by
    rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance_self (by fun_prop)]
    refine (ProbabilityTheory.variance_le_expectation_sq (by fun_prop)).trans_eq ?_
    rw [hP_W_eq, integral_map hsub_meas.aemeasurable (by fun_prop)]
    exact (integral_congr_ae (.of_forall fun p ↦ by
      change (p.1 j - p.2 j) ^ 2 = (p.2 j - p.1 j) ^ 2; ring)).trans (hmse j)
  let g : ℝ → ℝ := fun ε ↦ 2⁻¹ * ∑ j : Fin n, Real.log (lamOk j / (θ j + ε))
  have hg_cont : ContinuousAt g 0 := by
    refine continuousAt_const.mul ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((Real.continuousAt_log (by simpa using div_ne_zero (hlam a).ne' (hθ a).ne')).comp
        (continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by simpa using (hθ a).ne'))).add ih
  have htend : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (g ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (ENNReal.ofReal (g 0))) :=
    (ENNReal.continuous_ofReal.tendsto (g 0)).comp (hg_cont.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [g] using isClosed_Iic.mem_of_tendsto htend
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      hmi_shear.symm ▸ le_mutualInfo_of_mse_eps hlam hθ hμ₁_R hP_W_mem hμ₁_sum hC_W_diag hε)

private lemma inv_two_mul_log_two_mul (x : ℝ) :
    (2 * Real.log 2)⁻¹ * x = (2⁻¹ * x) / Real.log 2 := by rw [mul_inv, div_eq_mul_inv]; ring

/-- **Bit-valued extended-nonnegative rate converse lower bound (Lemma 1, `arxiv.tex:432`)**:
`ENNReal.ofReal ((2 * Real.log 2)⁻¹ * ∑ j, Real.log (lamOk j / θ j)) ≤ rateBitsENN ρ`. -/
theorem le_rateBitsENN_of_mse {n : ℕ} {lamOk θ : Fin n → ℝ}
    (hlam : ∀ j, 0 < lamOk j) (hθ : ∀ j, 0 < θ j)
    {ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ)
    (hfst : ρ.fst = multivariateGaussian 0 (diagCov lamOk))
    (hmse : ∀ j : Fin n, ∫ p, (p.2 j - p.1 j) ^ 2 ∂ρ = θ j) :
    ENNReal.ofReal ((2 * Real.log 2)⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j)) ≤
      rateBitsENN ρ := by
  rw [rateBitsENN_def, inv_two_mul_log_two_mul, ENNReal.ofReal_div_of_pos (Real.log_pos one_lt_two)]
  exact ENNReal.div_le_div_right (le_mutualInfo_of_mse hlam hθ hρ hfst hmse) _

/-- **Real-valued bit rate converse lower bound (Lemma 1, `arxiv.tex:432`)**: when
`mutualInfo ρ ≠ ⊤`, any square-integrable joint law `ρ` with normal first marginal
`diagCov lamOk` and componentwise MSE `θ j` satisfies
`(2 * Real.log 2)⁻¹ * ∑ j, Real.log (lamOk j / θ j) ≤ rateBits ρ`. -/
theorem rateBits_ge_of_mse {n : ℕ} {lamOk θ : Fin n → ℝ}
    (hlam : ∀ j, 0 < lamOk j) (hθ : ∀ j, 0 < θ j)
    {ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ)
    (hfst : ρ.fst = multivariateGaussian 0 (diagCov lamOk))
    (hmse : ∀ j : Fin n, ∫ p, (p.2 j - p.1 j) ^ 2 ∂ρ = θ j)
    (hfin : mutualInfo ρ ≠ ⊤) :
    (2 * Real.log 2)⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j) ≤ rateBits ρ := by
  have hmi := (ENNReal.ofReal_le_iff_le_toReal hfin).mp (le_mutualInfo_of_mse hlam hθ hρ hfst hmse)
  rw [rateBits_def, inv_two_mul_log_two_mul]
  exact div_le_div_of_nonneg_right hmi (Real.log_pos one_lt_two).le

end Lemma1

/-! ### 3. Lemma 2 (`\label{lem:GDzk}`) and white-anomaly Jensen bounds -/

section Lemma2AndJensen

/-- Distortion identity `D(\xi) = n - \sum_{j=0}^{n-1} \lambda^{\mathrm{ok}}_j \xi_j` when
`\mathrm{tr}(\Sigma^{\mathrm{ok}}) = n` (`\eqref{eq:GD}`). -/
theorem distortionOfXi_eq_sub {n : ℕ} {lamOk : Fin n → ℝ}
    (hsum : ∑ j : Fin n, lamOk j = (n : ℝ)) (ξ : Fin n → ℝ) :
    distortionOfXi lamOk ξ = (n : ℝ) - ∑ j : Fin n, lamOk j * ξ j := by
  rw [distortionOfXi_def]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]

private lemma log_multivariateGaussianPDFReal_diag_eq {n : ℕ} {vOk : Fin n → ℝ}
    (hvOk : ∀ j, 0 < vOk j) (α : EuclideanSpace ℝ (Fin n)) :
    Real.log (multivariateGaussianPDFReal 0 (diagCov vOk) α) =
      2⁻¹ * (-(n : ℝ) * Real.log (2 * Real.pi) - Real.log (∏ j : Fin n, vOk j)) -
        2⁻¹ * ⟪α, (diagCov vOk)⁻¹.toEuclideanLin α⟫ := by
  have hdetOk : 0 < (diagCov vOk).det := (diagCov_posDef hvOk).det_pos
  rw [multivariateGaussianPDFReal_def]; dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdetOk _).ne',
    Real.log_exp, Real.log_rpow (by positivity), Real.log_rpow hdetOk,
    diagCov_det, Fintype.card_fin, sub_zero]; ring

private lemma integral_log_multivariateGaussianPDFReal_diag {n : ℕ} {vOk v : Fin n → ℝ}
    (hvOk : ∀ j, 0 < vOk j) (hv : ∀ j, 0 < v j) :
    ∫ α : EuclideanSpace ℝ (Fin n), Real.log (multivariateGaussianPDFReal 0 (diagCov vOk) α)
        ∂multivariateGaussian 0 (diagCov v) =
      2⁻¹ * (-(n : ℝ) * Real.log (2 * Real.pi) - Real.log (∏ j : Fin n, vOk j) -
        ∑ j : Fin n, v j / vOk j) := by
  have hint_quad : Integrable
      (fun α : EuclideanSpace ℝ (Fin n) ↦ ⟪α, (diagCov vOk)⁻¹.toEuclideanLin α⟫)
      (multivariateGaussian 0 (diagCov v)) := by
    simpa only [sub_zero] using integrable_inner_toEuclideanLin_sub_of_memLp_two
      (P := multivariateGaussian 0 (diagCov v)) IsGaussian.memLp_two_id (diagCov vOk)⁻¹ 0
  have hquad_val : ∫ α : EuclideanSpace ℝ (Fin n),
      ⟪α, (diagCov vOk)⁻¹.toEuclideanLin α⟫ ∂multivariateGaussian 0 (diagCov v) =
      ∑ j : Fin n, v j / vOk j := by
    have h := integral_inner_toEuclideanLin_sub_eq_trace_add
      (P := multivariateGaussian 0 (diagCov v)) IsGaussian.memLp_two_id
      (diagCov_posDef hvOk).inv.isHermitian 0
    simp only [sub_zero, integral_id_multivariateGaussian, map_zero, inner_zero_right, add_zero,
      covMatrix_multivariateGaussian 0 (diagCov_posSemidef fun j ↦ (hv j).le)] at h
    rw [h, inv_diagCov hvOk, diagCov_def, diagCov_def, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_comm]
  rw [integral_congr_ae (.of_forall (log_multivariateGaussianPDFReal_diag_eq hvOk)),
    integral_sub (integrable_const _) (hint_quad.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hquad_val]; ring

private lemma integral_sub_multivariateGaussianPDFReal {n : ℕ} {vOk vKo : Fin n → ℝ}
    (hvOk : ∀ j, 0 < vOk j) (hvKo : ∀ j, 0 < vKo j)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgOk : Integrable g (multivariateGaussian 0 (diagCov vOk)))
    (hgKo : Integrable g (multivariateGaussian 0 (diagCov vKo))) :
    ∫ α : EuclideanSpace ℝ (Fin n),
        (multivariateGaussianPDFReal 0 (diagCov vOk) α -
          multivariateGaussianPDFReal 0 (diagCov vKo) α) * g α =
      ∫ α, g α ∂multivariateGaussian 0 (diagCov vOk) -
        ∫ α, g α ∂multivariateGaussian 0 (diagCov vKo) := by
  have haux : ∀ (w : Fin n → ℝ) (hw : ∀ j, 0 < w j),
      Integrable g (multivariateGaussian 0 (diagCov w)) →
      Integrable (fun α ↦ multivariateGaussianPDFReal 0 (diagCov w) α * g α) ∧
        ∫ α, g α ∂multivariateGaussian 0 (diagCov w) =
          ∫ α, multivariateGaussianPDFReal 0 (diagCov w) α * g α := by
    intro w hw hgw
    have hpdf : multivariateGaussianPDF 0 (diagCov w) =
        fun α ↦ (Real.toNNReal (multivariateGaussianPDFReal 0 (diagCov w) α) : ℝ≥0∞) :=
      funext fun α ↦ by
        rw [multivariateGaussianPDF_def]; dsimp only
        rw [ENNReal.ofReal_eq_coe_nnreal (multivariateGaussianPDFReal_nonneg 0 (diagCov w) α)]
        congr 1; ext
        simp [Real.coe_toNNReal _ (multivariateGaussianPDFReal_nonneg 0 (diagCov w) α)]
    have hmeas : Measurable fun α ↦ Real.toNNReal (multivariateGaussianPDFReal 0 (diagCov w) α) :=
      (measurable_multivariateGaussianPDFReal 0 (diagCov w)).real_toNNReal
    have hsmul : ∀ α, (Real.toNNReal (multivariateGaussianPDFReal 0 (diagCov w) α)) • g α =
        multivariateGaussianPDFReal 0 (diagCov w) α * g α := fun α ↦ by
      rw [NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal _ (multivariateGaussianPDFReal_nonneg 0 (diagCov w) α)]
    rw [multivariateGaussian_eq_withDensity (diagCov_posDef hw), hpdf,
      integrable_withDensity_iff_integrable_smul hmeas] at hgw
    rw [multivariateGaussian_eq_withDensity (diagCov_posDef hw), hpdf,
      integral_withDensity_eq_integral_smul hmeas]
    exact ⟨hgw.congr (.of_forall hsmul), integral_congr_ae (.of_forall hsmul)⟩
  obtain ⟨hintOk, hOk⟩ := haux vOk hvOk hgOk; obtain ⟨hintKo, hKo⟩ := haux vKo hvKo hgKo
  simp_rw [sub_mul]; rw [integral_sub hintOk hintKo, hOk, hKo]

private lemma integrable_log_multivariateGaussianPDFReal_diag {n : ℕ} {vOk v : Fin n → ℝ}
    (hvOk : ∀ j, 0 < vOk j) :
    Integrable (fun α : EuclideanSpace ℝ (Fin n) ↦
        Real.log (multivariateGaussianPDFReal 0 (diagCov vOk) α))
      (multivariateGaussian 0 (diagCov v)) := by
  simp_rw [log_multivariateGaussianPDFReal_diag_eq hvOk]
  have hint_quad : Integrable
      (fun α : EuclideanSpace ℝ (Fin n) ↦ ⟪α, (diagCov vOk)⁻¹.toEuclideanLin α⟫)
      (multivariateGaussian 0 (diagCov v)) := by
    simpa only [sub_zero] using integrable_inner_toEuclideanLin_sub_of_memLp_two
      (P := multivariateGaussian 0 (diagCov v)) IsGaussian.memLp_two_id (diagCov vOk)⁻¹ 0
  exact (integrable_const _).sub (hint_quad.const_mul _)

/-- Closed-form anomaly-agnostic distinguishability `Z(\xi) = (2 \ln 2)^{-1} |\sum_j r_j \xi_j|`
for diagonal zero-mean Gaussian compressed outputs (`\eqref{eq:Gz}`). -/
theorem distinguishabilityZDensity_gaussian_eq {n : ℕ} {lamOk r ξ : Fin n → ℝ}
    (hvOk : ∀ j, 0 < lamOk j * ξ j)
    (hvKo : ∀ j, 0 < (lamOk j * ξ j) * (1 - r j * ξ j)) :
    distinguishabilityZDensity
        (multivariateGaussianPDFReal 0 (diagCov fun j ↦ lamOk j * ξ j))
        (multivariateGaussianPDFReal 0 (diagCov fun j ↦ (lamOk j * ξ j) * (1 - r j * ξ j))) =
      distinguishabilityZ r ξ := by
  let vOk : Fin n → ℝ := fun j ↦ lamOk j * ξ j
  let vKo : Fin n → ℝ := fun j ↦ (lamOk j * ξ j) * (1 - r j * ξ j)
  rw [distinguishabilityZDensity_def, distinguishabilityZ_def,
    show (fun α : EuclideanSpace ℝ (Fin n) ↦
      (multivariateGaussianPDFReal 0 (diagCov vOk) α -
        multivariateGaussianPDFReal 0 (diagCov vKo) α) *
        (Real.log (multivariateGaussianPDFReal 0 (diagCov vOk) α) / Real.log 2)) =
      fun α ↦ ((multivariateGaussianPDFReal 0 (diagCov vOk) α -
        multivariateGaussianPDFReal 0 (diagCov vKo) α) *
        Real.log (multivariateGaussianPDFReal 0 (diagCov vOk) α)) * (Real.log 2)⁻¹ from
      funext fun α ↦ by rw [div_eq_mul_inv, mul_assoc],
    integral_mul_const,
    integral_sub_multivariateGaussianPDFReal hvOk hvKo
      (integrable_log_multivariateGaussianPDFReal_diag hvOk)
      (integrable_log_multivariateGaussianPDFReal_diag hvOk),
    integral_log_multivariateGaussianPDFReal_diag hvOk hvOk,
    integral_log_multivariateGaussianPDFReal_diag hvOk hvKo,
    show (2⁻¹ * (-(n : ℝ) * Real.log (2 * Real.pi) - Real.log (∏ j : Fin n, vOk j) -
          ∑ j : Fin n, vOk j / vOk j) -
        2⁻¹ * (-(n : ℝ) * Real.log (2 * Real.pi) - Real.log (∏ j : Fin n, vOk j) -
          ∑ j : Fin n, vKo j / vOk j)) * (Real.log 2)⁻¹ =
      -((2 * Real.log 2)⁻¹ * ∑ j : Fin n, r j * ξ j) by
        have hsum_diff : (∑ j : Fin n, vOk j / vOk j) - ∑ j : Fin n, vKo j / vOk j =
            ∑ j : Fin n, r j * ξ j := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [vOk, vKo]
          field_simp [(left_ne_zero_of_mul (hvOk j).ne'), (right_ne_zero_of_mul (hvOk j).ne')]; ring
        calc _ = -(2⁻¹ * ((∑ j : Fin n, vOk j / vOk j) - ∑ j : Fin n, vKo j / vOk j)) *
                (Real.log 2)⁻¹ := by ring
          _ = -((2 * Real.log 2)⁻¹ * ∑ j : Fin n, r j * ξ j) := by rw [hsum_diff, mul_inv]; ring,
    abs_neg, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos two_pos (Real.log_pos one_lt_two)))]

private lemma ratio_term_J {lamOk r ξ : ℝ} (hvOk : 0 < lamOk * ξ)
    (hvKo : 0 < (lamOk * ξ) * (1 - r * ξ)) :
    (lamOk * ξ) / ((lamOk * ξ) * (1 - r * ξ)) +
      ((lamOk * ξ) * (1 - r * ξ)) / (lamOk * ξ) - 2 = (r * ξ) ^ 2 / (1 - r * ξ) := by
  have h1r_ne' : 1 - ξ * r ≠ 0 := by rw [mul_comm]; exact right_ne_zero_of_mul hvKo.ne'
  have hsub_ne : lamOk * ξ - lamOk * ξ ^ 2 * r ≠ 0 := by
    have heq : lamOk * ξ - lamOk * ξ ^ 2 * r = (lamOk * ξ) * (1 - r * ξ) := by ring
    rw [heq]; exact hvKo.ne'
  field_simp [left_ne_zero_of_mul hvOk.ne', right_ne_zero_of_mul hvOk.ne',
    right_ne_zero_of_mul hvKo.ne', h1r_ne', hsub_ne]; ring

/-- Closed-form measure-theoretic anomaly-aware distinguishability `J(\xi)` for diagonal zero-mean
Gaussian compressed outputs (`\eqref{eq:Gk}`). -/
theorem distinguishabilityJMeasure_gaussian_eq {n : ℕ} {lamOk r ξ : Fin n → ℝ}
    (hvOk : ∀ j, 0 < lamOk j * ξ j)
    (hvKo : ∀ j, 0 < (lamOk j * ξ j) * (1 - r j * ξ j)) :
    distinguishabilityJMeasure
        (multivariateGaussian 0 (diagCov fun j ↦ lamOk j * ξ j))
        (multivariateGaussian 0 (diagCov fun j ↦ (lamOk j * ξ j) * (1 - r j * ξ j))) =
      distinguishabilityJ r ξ := by
  let vOk : Fin n → ℝ := fun j ↦ lamOk j * ξ j
  let vKo : Fin n → ℝ := fun j ↦ (lamOk j * ξ j) * (1 - r j * ξ j)
  rw [distinguishabilityJMeasure_def, ← jeffreysDiv_def,
    toReal_jeffreysDiv_multivariateGaussian 0 0 (diagCov_posDef hvOk) (diagCov_posDef hvKo),
    distinguishabilityJ_def]
  simp only [sub_self, map_zero, inner_zero_right, add_zero, Fintype.card_fin]
  have htr : ((diagCov vKo)⁻¹ * diagCov vOk).trace + ((diagCov vOk)⁻¹ * diagCov vKo).trace -
      2 * (n : ℝ) = ∑ j : Fin n, (r j * ξ j) ^ 2 / (1 - r j * ξ j) := by
    rw [inv_diagCov hvOk, inv_diagCov hvKo, diagCov_def, diagCov_def, diagCov_def, diagCov_def,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Matrix.trace_diagonal,
      show (2 * (n : ℝ)) = ∑ _j : Fin n, (2 : ℝ) by simp [Finset.sum_const, mul_comm],
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [vOk, vKo, inv_mul_eq_div]; exact ratio_term_J (hvOk j) (hvKo j)
  rw [htr, div_eq_mul_inv, mul_inv]; ring

/-- Closed-form density-level anomaly-aware distinguishability `J(\xi)` for diagonal zero-mean
Gaussian compressed outputs (`\eqref{eq:Gk}`). -/
theorem distinguishabilityJDensity_gaussian_eq {n : ℕ} {lamOk r ξ : Fin n → ℝ}
    (hvOk : ∀ j, 0 < lamOk j * ξ j)
    (hvKo : ∀ j, 0 < (lamOk j * ξ j) * (1 - r j * ξ j)) :
    distinguishabilityJDensity
        (multivariateGaussianPDFReal 0 (diagCov fun j ↦ lamOk j * ξ j))
        (multivariateGaussianPDFReal 0 (diagCov fun j ↦ (lamOk j * ξ j) * (1 - r j * ξ j))) =
      distinguishabilityJ r ξ := by
  let vOk : Fin n → ℝ := fun j ↦ lamOk j * ξ j
  let vKo : Fin n → ℝ := fun j ↦ (lamOk j * ξ j) * (1 - r j * ξ j)
  have hint_diff : ∀ {w : Fin n → ℝ},
      Integrable (fun α : EuclideanSpace ℝ (Fin n) ↦
        Real.log (multivariateGaussianPDFReal 0 (diagCov vOk) α) -
          Real.log (multivariateGaussianPDFReal 0 (diagCov vKo) α))
        (multivariateGaussian 0 (diagCov w)) :=
    (integrable_log_multivariateGaussianPDFReal_diag hvOk).sub
      (integrable_log_multivariateGaussianPDFReal_diag hvKo)
  rw [distinguishabilityJDensity_def, distinguishabilityJ_def,
    integral_congr_ae (.of_forall fun α ↦ by
      rw [Real.log_div (multivariateGaussianPDFReal_pos (diagCov_posDef hvOk).det_pos 0 α).ne'
        (multivariateGaussianPDFReal_pos (diagCov_posDef hvKo).det_pos 0 α).ne',
        div_eq_mul_inv, ← mul_assoc]),
    integral_mul_const,
    integral_sub_multivariateGaussianPDFReal hvOk hvKo hint_diff hint_diff,
    integral_sub (integrable_log_multivariateGaussianPDFReal_diag hvOk)
      (integrable_log_multivariateGaussianPDFReal_diag hvKo),
    integral_sub (integrable_log_multivariateGaussianPDFReal_diag hvOk)
      (integrable_log_multivariateGaussianPDFReal_diag hvKo),
    integral_log_multivariateGaussianPDFReal_diag hvOk hvOk,
    integral_log_multivariateGaussianPDFReal_diag hvKo hvOk,
    integral_log_multivariateGaussianPDFReal_diag hvOk hvKo,
    integral_log_multivariateGaussianPDFReal_diag hvKo hvKo]
  have hsum : (∑ j : Fin n, vOk j / vKo j) + (∑ j : Fin n, vKo j / vOk j) -
      (∑ j : Fin n, vOk j / vOk j) - (∑ j : Fin n, vKo j / vKo j) =
      ∑ j : Fin n, (r j * ξ j) ^ 2 / (1 - r j * ξ j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_self (hvOk j).ne', div_self (hvKo j).ne']
    have h1 := ratio_term_J (hvOk j) (hvKo j); simp only [vOk, vKo] at h1 ⊢; linarith
  rw [show (2⁻¹ * (-(n : ℝ) * Real.log (2 * Real.pi) - Real.log (∏ j : Fin n, vOk j) -
          ∑ j : Fin n, vOk j / vOk j) -
        2⁻¹ * (-(n : ℝ) * Real.log (2 * Real.pi) - Real.log (∏ j : Fin n, vKo j) -
          ∑ j : Fin n, vOk j / vKo j) -
        (2⁻¹ * (-(n : ℝ) * Real.log (2 * Real.pi) - Real.log (∏ j : Fin n, vOk j) -
          ∑ j : Fin n, vKo j / vOk j) -
        2⁻¹ * (-(n : ℝ) * Real.log (2 * Real.pi) - Real.log (∏ j : Fin n, vKo j) -
          ∑ j : Fin n, vKo j / vKo j))) * (Real.log 2)⁻¹ =
      2⁻¹ * ((∑ j : Fin n, vOk j / vKo j) + (∑ j : Fin n, vKo j / vOk j) -
        (∑ j : Fin n, vOk j / vOk j) - (∑ j : Fin n, vKo j / vKo j)) * (Real.log 2)⁻¹ by ring,
    hsum, mul_inv]; ring

/-- For positive normal and anomalous variances `lamOk > 0`, `lamKo > 0` and normalized encoder
parameter `ξ ∈ [0, 1]`, we strictly have `(1 - lamKo / lamOk) * ξ < 1` (`arxiv.tex:507`). -/
theorem mul_lt_one_of_pos {lamOk lamKo ξ : ℝ} (hlamOk : 0 < lamOk) (hlamKo : 0 < lamKo)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) : (1 - lamKo / lamOk) * ξ < 1 := by
  have hr : 1 - lamKo / lamOk < 1 := sub_lt_self 1 (div_pos hlamKo hlamOk)
  rcases eq_or_lt_of_le hξ.1 with rfl | hξpos
  · simp
  · exact (mul_lt_mul_of_pos_right hr hξpos).trans_le (by simpa using hξ.2)

private lemma inv_two_mul_log_two_nonneg : 0 ≤ (2 * Real.log 2)⁻¹ :=
  inv_nonneg.mpr (mul_nonneg two_pos.le (Real.log_nonneg one_le_two))

private lemma convexOn_bilin_abs {n : ℕ} (c : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ |∑ j : Fin n, c j * x j|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ j : Fin n, c j * (a * x j + b * y j) =
      a * (∑ j : Fin n, c j * x j) + b * (∑ j : Fin n, c j * y j) by
    simp_rw [mul_add, ← mul_assoc, mul_comm _ a, mul_comm _ b, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- Anomaly-agnostic distinguishability `Z(\xi)` is convex in `\xi` on all of `\mathbb{R}^n`
(`arxiv.tex:486, 507`). -/
theorem convexOn_distinguishabilityZ {n : ℕ} (r : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (distinguishabilityZ r) := by
  rw [show distinguishabilityZ r = fun x : Fin n → ℝ ↦
      (2 * Real.log 2)⁻¹ * |∑ j : Fin n, r j * x j| from funext (distinguishabilityZ_def r)]
  exact (convexOn_bilin_abs r).smul inv_two_mul_log_two_nonneg

private lemma convex_combination_lt_one {x y a b : ℝ}
    (hx : x < 1) (hy : y < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * x + b * y < 1 := by
  have hx1 : 0 < 1 - x := sub_pos.mpr hx; have hy1 : 0 < 1 - y := sub_pos.mpr hy
  have ha_eq : a = 1 - b := eq_sub_of_add_eq hab; subst ha_eq
  rcases eq_or_lt_of_le ha with ha0 | hapos <;> nlinarith

private lemma convexOn_sq_div_one_sub :
    ConvexOn ℝ (Set.Iio (1 : ℝ)) (fun t : ℝ ↦ t ^ 2 / (1 - t)) := by
  refine ⟨convex_Iio 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx1 : 0 < 1 - x := sub_pos.mpr hx; have hy1 : 0 < 1 - y := sub_pos.mpr hy
  have hxy1 : 0 < 1 - (a * x + b * y) := sub_pos.mpr (convex_combination_lt_one hx hy ha hb hab)
  have hdiff : a * (x ^ 2 / (1 - x)) + b * (y ^ 2 / (1 - y)) -
      (a * x + b * y) ^ 2 / (1 - (a * x + b * y)) =
      a * b * (x - y) ^ 2 / ((1 - x) * (1 - y) * (1 - (a * x + b * y))) := by
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab; subst ha_eq
    field_simp [hx1.ne', hy1.ne', hxy1.ne']; ring
  simp only [smul_eq_mul]; linarith [show 0 ≤ a * b * (x - y) ^ 2 /
    ((1 - x) * (1 - y) * (1 - (a * x + b * y))) by positivity]

private lemma convexOn_bilin_J {n : ℕ} (c : Fin n → ℝ) :
    ConvexOn ℝ {x : Fin n → ℝ | ∀ j, c j * x j < 1}
      (fun x : Fin n → ℝ ↦ ∑ j : Fin n, (c j * x j) ^ 2 / (1 - c j * x j)) := by
  refine ⟨fun x hx y hy a b ha hb hab j ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    exact (show c j * (a * x j + b * y j) = a * (c j * x j) + b * (c j * y j) by ring) ▸
      convex_combination_lt_one (hx j) (hy j) ha hb hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib (M := ℝ)]
    refine Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ ?_
    exact (show c j * (a * x j + b * y j) = a * (c j * x j) + b * (c j * y j) by ring) ▸
      convexOn_sq_div_one_sub.2 (hx j) (hy j) ha hb hab

/-- Anomaly-aware distinguishability `J(\xi)` is convex on `\{\xi \mid \forall j, r_j \xi_j < 1\}`
(`arxiv.tex:486, 507-508`). -/
theorem convexOn_distinguishabilityJ {n : ℕ} (r : Fin n → ℝ) :
    ConvexOn ℝ {ξ : Fin n → ℝ | ∀ j, r j * ξ j < 1} (distinguishabilityJ r) := by
  rw [show distinguishabilityJ r = fun x : Fin n → ℝ ↦
      (2 * Real.log 2)⁻¹ * ∑ j : Fin n, (r j * x j) ^ 2 / (1 - r j * x j) from
    funext (distinguishabilityJ_def r)]
  exact (convexOn_bilin_J r).smul inv_two_mul_log_two_nonneg

private lemma weighted_sum_one_sub_div {n : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw1 : ∑ k : ι, w k = 1) (lamOk : Fin n → ℝ) {lamKo : ι → Fin n → ℝ} {α : ℝ}
    (havg : ∀ j, ∑ k : ι, w k * lamKo k j = α) :
    (∑ k : ι, w k • fun j : Fin n ↦ 1 - lamKo k j / lamOk j) =
      fun j : Fin n ↦ 1 - α / lamOk j := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, mul_one,
    Finset.sum_sub_distrib, hw1, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, havg j]

/-- Jensen inequality for anomaly-agnostic distinguishability: for any finite ensemble of anomalies
with average covariance `\sum_k w_k \lambda^{\mathrm{ko}}_{k,j} = \alpha`,
`Z_{\mathrm{white}}(\xi) \le \sum_k w_k Z_k(\xi)` (`arxiv.tex:400`). -/
theorem white_anomaly_le_average_Z {n : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k : ι, w k = 1) (lamOk : Fin n → ℝ)
    {lamKo : ι → Fin n → ℝ} {α : ℝ}
    (havg : ∀ j, ∑ k : ι, w k * lamKo k j = α) (ξ : Fin n → ℝ) :
    distinguishabilityZ (fun j ↦ 1 - α / lamOk j) ξ ≤
      ∑ k : ι, w k * distinguishabilityZ (fun j ↦ 1 - lamKo k j / lamOk j) ξ := by
  simp_rw [show ∀ r, distinguishabilityZ r ξ = distinguishabilityZ ξ r from
    fun r ↦ by simp only [distinguishabilityZ_def, mul_comm]]
  simpa only [weighted_sum_one_sub_div hw1 lamOk havg, smul_eq_mul] using
    (convexOn_distinguishabilityZ ξ).map_sum_le (t := Finset.univ) (w := w)
      (p := fun k j ↦ 1 - lamKo k j / lamOk j) (fun k _ ↦ hw0 k) hw1 (fun k _ ↦ Set.mem_univ _)

/-- Jensen inequality for anomaly-aware distinguishability: for any finite ensemble of strictly
positive anomalies with average covariance `\sum_k w_k \lambda^{\mathrm{ko}}_{k,j} = \alpha` and
`\xi_j \in [0, 1]`, `J_{\mathrm{white}}(\xi) \le \sum_k w_k J_k(\xi)` (`arxiv.tex:400`). -/
theorem white_anomaly_le_average_J {n : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k : ι, w k = 1) {lamOk : Fin n → ℝ}
    (hlamOk : ∀ j, 0 < lamOk j) {lamKo : ι → Fin n → ℝ}
    (hlamKo : ∀ k j, 0 < lamKo k j) {α : ℝ}
    (havg : ∀ j, ∑ k : ι, w k * lamKo k j = α) {ξ : Fin n → ℝ}
    (hξ : ∀ j, ξ j ∈ Set.Icc (0 : ℝ) 1) :
    distinguishabilityJ (fun j ↦ 1 - α / lamOk j) ξ ≤
      ∑ k : ι, w k * distinguishabilityJ (fun j ↦ 1 - lamKo k j / lamOk j) ξ := by
  simp_rw [show ∀ r, distinguishabilityJ r ξ = distinguishabilityJ ξ r from
    fun r ↦ by simp only [distinguishabilityJ_def, mul_comm]]
  simpa only [weighted_sum_one_sub_div hw1 lamOk havg, smul_eq_mul] using
    (convexOn_distinguishabilityJ ξ).map_sum_le (t := Finset.univ) (w := w)
      (p := fun k j ↦ 1 - lamKo k j / lamOk j) (fun k _ ↦ hw0 k) hw1 (fun k _ j ↦ by
        rw [mul_comm (ξ j)]; exact mul_lt_one_of_pos (hlamOk j) (hlamKo k j) (hξ j))

end Lemma2AndJensen

end Papers.arxiv_2509_24805
