module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, and Urbashi Mitra, "Bayesian causal
discovery: Posterior concentration and optimal detection", arXiv:2507.16529,
https://arxiv.org/abs/2507.16529. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_16529/README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2507_16529.Model
public import Papers.arxiv_2507_16529.Posterior

import PaperLib.Probability.Concentration.SubGammaLil
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Posterior Concentration for the Binary Linear Causal Model

Formalization of the binary linear causal model (`w_{ji} = 1` on all arcs of `S`), exact Gaussian
KL divergence formulas, minimum KL divergence `1 / 2` across distinct DAGs, and almost-sure
exponential posterior concentration `1 - exp(-n / 2 + O(√(n log log n)))` from Section 3 and
Appendix A of Lungu, Shaska, Kontoyiannis, and Mitra (`arXiv:2507.16529`), proved under standard
Lean axioms.

## Main declarations

- **Binary posterior & likelihood ratios**: `diffMat`, `binaryPosterior`,
  `binaryPosterior_pos`, `sum_binaryPosterior_eq_one`, `binaryPosterior_lt_one`,
  `binaryPosterior_eq_inv_one_add_sum`.
- **Frobenius norm & SEM KL divergence**: `frobeniusSq`,
  `frobeniusSq_eq_trace_transpose_mul`, `toReal_klDiv_semLaw`, `klDiv_semLaw`,
  `toReal_klDiv_semLaw_adjMatrix`, `klDiv_semLaw_adjMatrix`.
- **Minimum KL divergence across distinct DAGs**: `exists_adjMatrix_frobeniusSq_eq_add_one`,
  `one_add_le_frobeniusSq_of_ne`, `sInf_frobeniusSq_adjMatrix_eq`,
  `sInf_klDiv_semLaw_adjMatrix_eq`.
- **Posterior concentration**: `binaryPosterior_concentrates_ae`,
  `binaryPosterior_concentrates_ae_of_hasLaw`.

## Source correspondence

- `\label{sec:binarycase}` (Section 3): `binaryPosterior`,
  `binaryPosterior_concentrates_ae`, `binaryPosterior_concentrates_ae_of_hasLaw`,
  `toReal_klDiv_semLaw_adjMatrix`, `sInf_frobeniusSq_adjMatrix_eq`,
  `sInf_klDiv_semLaw_adjMatrix_eq`.
- `\label{appendix:BSC}` (Appendix A): `toReal_klDiv_semLaw`, `klDiv_semLaw`,
  `exists_adjMatrix_frobeniusSq_eq_add_one`,
  `one_add_le_frobeniusSq_of_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_16529

noncomputable section

open Digraph Filter InformationTheory MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators CausalDAG Matrix RealInnerProductSpace Topology

/-! ### 1. Binary Posterior and Exact Likelihood Ratio Expansion -/

section BinaryPosterior

variable {d n : ℕ}

/-- The transition matrix `D(S) = (1 - S)(1 - S^*)⁻¹` comparing candidate DAG `D` against `D_star`.
-/
@[expose] def diffMat (D D_star : CausalDAG d) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - D.adjMatrix) * (1 - D_star.adjMatrix)⁻¹

/-- Definitional equality for `diffMat`. -/
lemma diffMat_def (D D_star : CausalDAG d) :
    diffMat D D_star = (1 - D.adjMatrix) * (1 - D_star.adjMatrix)⁻¹ := rfl

private lemma diffMat_self (D_star : CausalDAG d) : diffMat D_star D_star = 1 := by
  have hdet : IsUnit (1 - D_star.adjMatrix).det := by
    rw [D_star.det_one_sub_adjMatrix]; exact isUnit_one
  exact Matrix.mul_nonsing_inv _ hdet

/-- The posterior probability `\pi(S \mid \mathbf{X}^n)` on `CausalDAG d` in the binary linear
causal model (`w_{ji} = 1` on all arcs of `D`) under the uniform prior on DAGs. -/
@[expose] def binaryPosterior (D : CausalDAG d) (σ : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  semLikelihood D.adjMatrix σ xs / ∑ D' : CausalDAG d, semLikelihood D'.adjMatrix σ xs

/-- Definitional equality for `binaryPosterior`. -/
lemma binaryPosterior_def (D : CausalDAG d) (σ : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    binaryPosterior D σ xs =
      semLikelihood D.adjMatrix σ xs / ∑ D' : CausalDAG d, semLikelihood D'.adjMatrix σ xs :=
  rfl

/-- Every DAG receives strictly positive posterior probability in the binary model when `0 < σ`. -/
theorem binaryPosterior_pos (D : CausalDAG d) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : 0 < binaryPosterior D σ xs := by
  rw [binaryPosterior_def]
  have hden : 0 < ∑ D' : CausalDAG d, semLikelihood D'.adjMatrix σ xs :=
    Finset.sum_pos (fun D' _ ↦ semLikelihood_pos D'.adjMatrix hσ xs) (CausalDAG.univ_nonempty d)
  exact div_pos (semLikelihood_pos D.adjMatrix hσ xs) hden

/-- The binary posterior probabilities over all DAGs in `CausalDAG d` sum to `1`. -/
theorem sum_binaryPosterior_eq_one {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ D : CausalDAG d, binaryPosterior D σ xs = 1 := by
  simp only [binaryPosterior_def, ← Finset.sum_div]
  have hden : ∑ D' : CausalDAG d, semLikelihood D'.adjMatrix σ xs ≠ 0 :=
    (Finset.sum_pos (fun D' _ ↦ semLikelihood_pos D'.adjMatrix hσ xs)
      (CausalDAG.univ_nonempty d)).ne'
  exact div_self hden

/-- Whenever `2 ≤ d` and `0 < σ`, every DAG receives binary posterior probability strictly less
than `1`. -/
theorem binaryPosterior_lt_one {D : CausalDAG d} (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : binaryPosterior D σ xs < 1 := by
  let _ : Nontrivial (CausalDAG d) :=
    Fintype.one_lt_card_iff_nontrivial.mp (CausalDAG.two_le_card_of_two_le hd)
  obtain ⟨D', hne⟩ := exists_ne D
  have hsum : ∑ D'' : CausalDAG d, binaryPosterior D'' σ xs = 1 :=
    sum_binaryPosterior_eq_one hσ xs
  have hle : binaryPosterior D σ xs + binaryPosterior D' σ xs ≤
      ∑ D'' : CausalDAG d, binaryPosterior D'' σ xs := by
    have hsub : ({D, D'} : Finset (CausalDAG d)) ⊆ Finset.univ := Finset.subset_univ _
    have hle' := Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun x _ _ ↦ (binaryPosterior_pos x hσ xs).le
    rwa [Finset.sum_pair hne.symm] at hle'
  linarith [binaryPosterior_pos D' hσ xs]

private lemma semLikelihood_adjMatrix_eq_exp_diffMat (D D_star : CausalDAG d) {σ : ℝ} (hσ : 0 < σ)
    (εs : Fin n → EuclideanSpace ℝ (Fin d)) :
    semLikelihood D.adjMatrix σ
        (fun i ↦ ((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (εs i)) =
      (2 * π * σ ^ 2) ^ (-((n * d : ℕ) : ℝ) / 2) *
        Real.exp (-(1 / (2 * σ ^ 2)) * ∑ i : Fin n,
          ⟪εs i, ((diffMat D D_star)ᵀ * diffMat D D_star).toEuclideanLin (εs i)⟫) := by
  have hπσ : 0 < 2 * π * σ ^ 2 := by positivity
  have hdet : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = σ ^ (2 * d) := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul]
  have hinv : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hσ.ne'), one_smul, Matrix.mul_one]
  have hfac : (2 * π) ^ (-(d : ℝ) / 2) *
      (((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ^ (-(1 : ℝ) / 2) =
      (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [hdet, ← Real.rpow_natCast σ (2 * d), ← Real.rpow_mul hσ.le]
    have h2 : σ ^ (-(d : ℝ)) = (σ ^ 2) ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
      congr 1; ring
    rw [show ((2 * d : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) by push_cast; ring, h2,
      ← Real.mul_rpow (by positivity) (sq_nonneg σ)]
  have hprod_fac : ((2 * π * σ ^ 2) ^ (-(d : ℝ) / 2)) ^ n =
      (2 * π * σ ^ 2) ^ (-((n * d : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hπσ.le]
    congr 1; push_cast; ring
  have hvec : ∀ i : Fin n,
      ((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (εs i) -
        D.adjMatrix.toEuclideanLin (((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (εs i)) =
      (diffMat D D_star).toEuclideanLin (εs i) := fun i ↦ by
    have hsub : ((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (εs i) -
        D.adjMatrix.toEuclideanLin (((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (εs i)) =
        (1 - D.adjMatrix).toEuclideanLin (((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (εs i)) := by
      rw [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply]
    have hcomp := congrFun (congrArg DFunLike.coe
      (Matrix.toLpLin_mul_same (p := 2) (1 - D.adjMatrix) (1 - D_star.adjMatrix)⁻¹)) (εs i)
    rw [hsub, diffMat_def]
    exact hcomp.symm
  have hquad : ∀ i : Fin n,
      ⟪(diffMat D D_star).toEuclideanLin (εs i),
        (((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin
          ((diffMat D D_star).toEuclideanLin (εs i))⟫ =
      (σ ^ 2)⁻¹ * ⟪εs i, ((diffMat D D_star)ᵀ * diffMat D D_star).toEuclideanLin (εs i)⟫ :=
    fun i ↦ by
      rw [hinv, map_smul, LinearMap.smul_apply, inner_smul_right,
        Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mul_one]
  rw [semLikelihood_def]
  simp only [multivariateGaussianPDFReal_def, Fintype.card_fin, sub_zero, hfac, hvec, hquad,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hprod_fac, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp only [one_div, mul_inv_rev]
  ring

private lemma semLikelihood_ratio_eq_exp_diffMat (D D_star : CausalDAG d) {σ : ℝ} (hσ : 0 < σ)
    (εs : Fin n → EuclideanSpace ℝ (Fin d)) :
    semLikelihood D.adjMatrix σ
        (fun i ↦ ((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (εs i)) /
      semLikelihood D_star.adjMatrix σ
        (fun i ↦ ((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (εs i)) =
      Real.exp (-(∑ i : Fin n, (1 / (2 * σ ^ 2)) *
        ⟪εs i, ((diffMat D D_star)ᵀ * diffMat D D_star - 1).toEuclideanLin (εs i)⟫)) := by
  have hπσ : 0 < 2 * π * σ ^ 2 := by positivity
  have hc_ne : ((2 * π * σ ^ 2) ^ (-((n * d : ℕ) : ℝ) / 2)) ≠ 0 :=
    (Real.rpow_pos_of_pos hπσ _).ne'
  rw [semLikelihood_adjMatrix_eq_exp_diffMat D D_star hσ εs,
    semLikelihood_adjMatrix_eq_exp_diffMat D_star D_star hσ εs,
    mul_div_mul_left _ _ hc_ne, ← Real.exp_sub, diffMat_self, Matrix.transpose_one, Matrix.mul_one]
  congr 1
  have hterm : ∀ i : Fin n,
      (1 / (2 * σ ^ 2)) *
        ⟪εs i, ((diffMat D D_star)ᵀ * diffMat D D_star - 1).toEuclideanLin (εs i)⟫ =
      (1 / (2 * σ ^ 2)) * ⟪εs i, ((diffMat D D_star)ᵀ * diffMat D D_star).toEuclideanLin (εs i)⟫ -
        (1 / (2 * σ ^ 2)) * ⟪εs i, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (εs i)⟫ :=
    fun i ↦ by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, mul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Exact log-likelihood ratio expansion of `binaryPosterior D_star σ xs` under observations
`xs i = (1 - D_star.adjMatrix)⁻¹ ε_i`. -/
theorem binaryPosterior_eq_inv_one_add_sum (D_star : CausalDAG d) {σ : ℝ} (hσ : 0 < σ)
    (εs : Fin n → EuclideanSpace ℝ (Fin d)) :
    binaryPosterior D_star σ (fun i ↦ ((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (εs i)) =
      (1 + ∑ D ∈ Finset.univ.erase D_star, Real.exp (-(∑ i : Fin n, (1 / (2 * σ ^ 2)) *
        ⟪εs i, ((diffMat D D_star)ᵀ * diffMat D D_star - 1).toEuclideanLin (εs i)⟫)))⁻¹ := by
  let xs : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ ((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (εs i)
  have hstar_ne : semLikelihood D_star.adjMatrix σ xs ≠ 0 :=
    (semLikelihood_pos D_star.adjMatrix hσ xs).ne'
  rw [binaryPosterior_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ D_star),
    ← inv_div, add_div, div_self hstar_ne, Finset.sum_div]
  congr 2
  exact Finset.sum_congr rfl fun D _ ↦ semLikelihood_ratio_eq_exp_diffMat D D_star hσ εs

end BinaryPosterior

/-! ### 2. Frobenius Norm and Exact Gaussian SEM KL Divergence -/

section FrobeniusAndKL

/-- The squared Frobenius norm `‖B‖_F^2 = ∑ j, ∑ i, (B j i) ^ 2` of a real matrix `B`. -/
@[expose] def frobeniusSq {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) : ℝ :=
  ∑ j, ∑ i, B j i ^ 2

/-- Definitional equality for `frobeniusSq`. -/
lemma frobeniusSq_def {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    frobeniusSq B = ∑ j, ∑ i, B j i ^ 2 := rfl

/-- The squared Frobenius norm is nonnegative. -/
theorem frobeniusSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    0 ≤ frobeniusSq B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Trace identity `frobeniusSq B = (Bᵀ * B).trace`. -/
theorem frobeniusSq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) : frobeniusSq B = (Bᵀ * B).trace := by
  rw [frobeniusSq_def, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Trace identity `frobeniusSq B = (B * Bᵀ).trace`. -/
theorem frobeniusSq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) : frobeniusSq B = (B * Bᵀ).trace := by
  rw [frobeniusSq_eq_trace_transpose_mul, Matrix.trace_mul_comm]

/-- **Lemma 3, real-valued form**: for DAG-supported matrices `A₁, A₂` and
`0 < σ`, `(klDiv (semLaw A₂ σ) (semLaw A₁ σ)).toReal = (1 / 2) * (‖(1 - A₁)(1 - A₂)⁻¹‖_F^2 - d)`. -/
theorem toReal_klDiv_semLaw {d : ℕ} {D₁ D₂ : CausalDAG d} {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ}
    (hA₁ : ∀ j i, A₁ j i ≠ 0 → D₁.1.Adj i j) (hA₂ : ∀ j i, A₂ j i ≠ 0 → D₂.1.Adj i j)
    {σ : ℝ} (hσ : 0 < σ) :
    (klDiv (semLaw A₂ σ) (semLaw A₁ σ)).toReal =
      (1 / 2 : ℝ) * (frobeniusSq ((1 - A₁) * (1 - A₂)⁻¹) - (d : ℝ)) := by
  have hS₁ : (semCov A₁ σ).PosDef := posDef_semCov hA₁ hσ
  have hS₂ : (semCov A₂ σ).PosDef := posDef_semCov hA₂ hσ
  have hdet : (semCov A₁ σ).det / (semCov A₂ σ).det = 1 := by
    rw [det_semCov hA₁ σ, det_semCov hA₂ σ, div_self (pow_ne_zero (2 * d) hσ.ne')]
  have htr : ((semCov A₁ σ)⁻¹ * semCov A₂ σ).trace =
      frobeniusSq ((1 - A₁) * (1 - A₂)⁻¹) := by
    have hmul : (semCov A₁ σ)⁻¹ * semCov A₂ σ =
        ((1 - A₁)ᵀ * (1 - A₁)) * ((1 - A₂)⁻¹ * ((1 - A₂)⁻¹)ᵀ) := by
      rw [inv_semCov hA₁ hσ.ne', semCov_def, smul_mul_assoc, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne'), one_smul]
    rw [hmul, Matrix.mul_assoc (1 - A₁)ᵀ, Matrix.trace_mul_comm (1 - A₁)ᵀ,
      ← Matrix.mul_assoc (1 - A₁), Matrix.mul_assoc ((1 - A₁) * (1 - A₂)⁻¹),
      ← Matrix.transpose_mul, ← frobeniusSq_eq_trace_mul_transpose]
  rw [semLaw_def, semLaw_def, toReal_klDiv_multivariateGaussian_same_mean 0 hS₂ hS₁,
    Fintype.card_fin, hdet, Real.log_one, htr]
  ring

/-- **Lemma 3, extended-nonnegative form**: for DAG-supported matrices
`A₁, A₂` and `0 < σ`, `klDiv (semLaw A₂ σ) (semLaw A₁ σ)` equals
`ENNReal.ofReal ((1 / 2) * (‖(1 - A₁)(1 - A₂)⁻¹‖_F^2 - d))`. -/
theorem klDiv_semLaw {d : ℕ} {D₁ D₂ : CausalDAG d} {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ}
    (hA₁ : ∀ j i, A₁ j i ≠ 0 → D₁.1.Adj i j) (hA₂ : ∀ j i, A₂ j i ≠ 0 → D₂.1.Adj i j)
    {σ : ℝ} (hσ : 0 < σ) :
    klDiv (semLaw A₂ σ) (semLaw A₁ σ) =
      ENNReal.ofReal ((1 / 2 : ℝ) * (frobeniusSq ((1 - A₁) * (1 - A₂)⁻¹) - (d : ℝ))) := by
  have hS₁ : (semCov A₁ σ).PosDef := posDef_semCov hA₁ hσ
  have hS₂ : (semCov A₂ σ).PosDef := posDef_semCov hA₂ hσ
  have hne_top : klDiv (semLaw A₂ σ) (semLaw A₁ σ) ≠ ⊤ := by
    rw [semLaw_def, semLaw_def]
    exact klDiv_multivariateGaussian_ne_top hS₂ hS₁
  rw [← ENNReal.ofReal_toReal hne_top, toReal_klDiv_semLaw hA₁ hA₂ hσ]

/-- **Lemma 1, real-valued form**: for binary DAG models `D₁, D₂` and
`0 < σ`, `(klDiv (semLaw D₂.adjMatrix σ) (semLaw D₁.adjMatrix σ)).toReal =
(1 / 2) * (‖(1 - D₁.adjMatrix)(1 - D₂.adjMatrix)⁻¹‖_F^2 - d)`. -/
theorem toReal_klDiv_semLaw_adjMatrix {d : ℕ} (D₁ D₂ : CausalDAG d) {σ : ℝ} (hσ : 0 < σ) :
    (klDiv (semLaw D₂.adjMatrix σ) (semLaw D₁.adjMatrix σ)).toReal =
      (1 / 2 : ℝ) * (frobeniusSq ((1 - D₁.adjMatrix) * (1 - D₂.adjMatrix)⁻¹) - (d : ℝ)) :=
  toReal_klDiv_semLaw (fun _ _ h ↦ D₁.adjMatrix_ne_zero_iff.mp h)
    (fun _ _ h ↦ D₂.adjMatrix_ne_zero_iff.mp h) hσ

/-- **Lemma 1, extended-nonnegative form** for binary DAG models. -/
theorem klDiv_semLaw_adjMatrix {d : ℕ} (D₁ D₂ : CausalDAG d) {σ : ℝ} (hσ : 0 < σ) :
    klDiv (semLaw D₂.adjMatrix σ) (semLaw D₁.adjMatrix σ) =
      ENNReal.ofReal ((1 / 2 : ℝ) *
        (frobeniusSq ((1 - D₁.adjMatrix) * (1 - D₂.adjMatrix)⁻¹) - (d : ℝ))) :=
  klDiv_semLaw (fun _ _ h ↦ D₁.adjMatrix_ne_zero_iff.mp h)
    (fun _ _ h ↦ D₂.adjMatrix_ne_zero_iff.mp h) hσ

end FrobeniusAndKL

/-! ### 3. Minimum KL Divergence Across Distinct Binary DAGs -/

section MinKLBinary

private lemma frobeniusSq_one_add_single {d : ℕ} {t s : Fin d} (hts : t ≠ s) :
    frobeniusSq ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.single t s 1) = (d : ℝ) + 1 := by
  classical
  let M : Matrix (Fin d) (Fin d) ℝ := 1 + Matrix.single t s 1
  change frobeniusSq M = (d : ℝ) + 1
  rw [frobeniusSq_def]
  have hrow : ∀ j : Fin d, (∑ i : Fin d, M j i ^ 2) = 1 + if j = t then 1 else 0 := fun j ↦ by
    by_cases hjt : j = t
    · subst hjt
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) _
          (Finset.mem_erase.mpr ⟨hts.symm, Finset.mem_univ s⟩)]
      have hother : ∑ x ∈ (Finset.univ.erase j).erase s, M j x ^ 2 = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hxs : x ≠ s := (Finset.mem_erase.mp hx).1
          have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [M, Matrix.one_apply_ne hxj.symm, Matrix.single, hxs.symm]
      rw [hother]
      simp [M, Matrix.single, hts, hts.symm]
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hother : ∑ x ∈ Finset.univ.erase j, M j x ^ 2 = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
          simp [M, Matrix.one_apply_ne hxj.symm, Matrix.single, Ne.symm hjt]
      rw [hother]
      simp [M, Matrix.single, hjt, Ne.symm hjt]
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]

private lemma frobeniusSq_one_sub_single {d : ℕ} {t s : Fin d} (hts : t ≠ s) :
    frobeniusSq ((1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.single t s 1) = (d : ℝ) + 1 := by
  have heq : frobeniusSq ((1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.single t s 1) =
      frobeniusSq ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.single t s 1) := by
    classical
    rw [frobeniusSq_def, frobeniusSq_def]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply]
    split_ifs with h1 h2
    · rcases h2 with ⟨rfl, rfl⟩; exact (hts h1).elim
    · ring
    · ring
    · ring
  rw [heq, frobeniusSq_one_add_single hts]

/-- **Attainment of minimum Frobenius distance (`\label{lem:minD}`, Appendix A)**: whenever `2 ≤ d`,
for every `G : CausalDAG d` there exists `S ≠ G` such that
`‖(1 - S.adjMatrix)(1 - G.adjMatrix)⁻¹‖_F^2 = d + 1`. -/
theorem exists_adjMatrix_frobeniusSq_eq_add_one {d : ℕ} (hd : 2 ≤ d) (G : CausalDAG d) :
    ∃ S : CausalDAG d, S ≠ G ∧
      frobeniusSq ((1 - S.adjMatrix) * (1 - G.adjMatrix)⁻¹) = (d : ℝ) + 1 := by
  classical
  by_cases hG : G = ⊥
  · subst hG
    let v0 : Fin d := ⟨0, by omega⟩
    let v1 : Fin d := ⟨1, by omega⟩
    have hv01 : v0 ≠ v1 := by simp [Fin.ext_iff, v0, v1]
    have hacyc : (⟨fun a b : Fin d ↦ a = v0 ∧ b = v1⟩ : Digraph (Fin d)).IsAcyclic :=
      isAcyclic_iff_exists_equiv_fin.mpr
        ⟨(Fin.castOrderIso (Fintype.card_fin d)).symm, by
          rintro a b ⟨rfl, rfl⟩
          exact Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩
    let S : CausalDAG d := ⟨⟨fun a b ↦ a = v0 ∧ b = v1⟩, hacyc⟩
    refine ⟨S, ?_, ?_⟩
    · intro heq
      have hadj : S.1.Adj v0 v1 := ⟨rfl, rfl⟩
      rw [heq] at hadj
      exact hadj
    · have hbot_adj : (⊥ : CausalDAG d).adjMatrix = 0 := by
        ext j i
        rw [CausalDAG.adjMatrix_apply_of_not_adj (fun h : False ↦ h), Matrix.zero_apply]
      have hinv : (1 - (⊥ : CausalDAG d).adjMatrix)⁻¹ = 1 := by
        rw [hbot_adj, sub_zero, inv_one]
      have hS_mat : 1 - S.adjMatrix = 1 - Matrix.single v1 v0 1 := by
        ext j i
        simp only [Matrix.sub_apply, CausalDAG.adjMatrix_apply, Matrix.single, Matrix.of_apply, S]
        by_cases h : j = v1 ∧ i = v0
        · rcases h with ⟨rfl, rfl⟩; simp
        · have h' : ¬ (i = v0 ∧ j = v1) := fun ⟨hi, hj⟩ ↦ h ⟨hj, hi⟩
          simp [h', show ¬ (v1 = j ∧ v0 = i) from fun ⟨hj, hi⟩ ↦ h ⟨hj.symm, hi.symm⟩]
      rw [hinv, Matrix.mul_one, hS_mat, frobeniusSq_one_sub_single hv01.symm]
  · have hex_edge : ∃ u v : Fin d, G.1.Adj u v := by
      by_contra hnone
      push Not at hnone
      exact hG (CausalDAG.ext fun u v ↦ ⟨fun h ↦ (hnone u v h).elim, fun h ↦ False.elim h⟩)
    obtain ⟨u₀, v₀, huv₀⟩ := hex_edge
    obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp G.2
    let outSet : Finset (Fin d) := Finset.univ.filter fun u : Fin d ↦ ∃ v : Fin d, G.1.Adj u v
    have hout_ne : outSet.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀, huv₀⟩⟩
    obtain ⟨s, hs_mem, hs_min⟩ := Finset.exists_min_image outSet σ hout_ne
    obtain ⟨t, hst⟩ := (Finset.mem_filter.mp hs_mem).2
    have hts : t ≠ s := (G.2.isLoopless.ne_of_adj hst).symm
    have hno_parent : ∀ p : Fin d, ¬ G.1.Adj p s := fun p hp ↦ by
      have hp_mem : p ∈ outSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hp⟩
      exact lt_irrefl _ (lt_of_lt_of_le (hσ hp) (hs_min p hp_mem))
    let S : CausalDAG d :=
      ⟨⟨fun a b ↦ G.1.Adj a b ∧ ¬ (a = s ∧ b = t)⟩, G.2.anti fun _ _ hab ↦ hab.1⟩
    refine ⟨S, ?_, ?_⟩
    · intro heq
      have hadj : G.1.Adj s t := hst
      rw [← heq] at hadj
      exact hadj.2 ⟨rfl, rfl⟩
    · let Δ : Matrix (Fin d) (Fin d) ℝ := Matrix.single t s 1
      have hdecomp : 1 - S.adjMatrix = (1 - G.adjMatrix) + Δ := by
        ext j i
        simp only [Matrix.sub_apply, Matrix.add_apply, CausalDAG.adjMatrix_apply, Δ, Matrix.single,
          Matrix.of_apply, S]
        by_cases h : i = s ∧ j = t
        · rcases h with ⟨rfl, rfl⟩
          simp [hst]
        · simp [h, show ¬ (t = j ∧ s = i) from fun ⟨hj, hi⟩ ↦ h ⟨hi.symm, hj.symm⟩]
      have hdetG : IsUnit (1 - G.adjMatrix).det := by
        rw [G.det_one_sub_adjMatrix]; exact isUnit_one
      have hΔG : Δ * G.adjMatrix = 0 := by
        ext j i
        rw [Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hrs : r = s
        · subst hrs
          rw [CausalDAG.adjMatrix_apply_of_not_adj (hno_parent i), mul_zero]
        · simp [Δ, Matrix.single, Ne.symm hrs]
      have hΔG_pow : ∀ k ∈ Finset.range d, Δ * G.adjMatrix ^ k = if k = 0 then Δ else 0 := by
        intro k _
        cases k with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, reduceIte, pow_succ', ← Matrix.mul_assoc, hΔG,
            Matrix.zero_mul]
      have hsum_Δ : Δ * (1 - G.adjMatrix)⁻¹ = Δ := by
        rw [G.inv_one_sub_adjMatrix, Finset.mul_sum, Finset.sum_congr rfl hΔG_pow]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk0; simp [hk0]
        · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
      rw [hdecomp, add_mul, Matrix.mul_nonsing_inv _ hdetG, hsum_Δ, frobeniusSq_one_add_single hts]

/-- **Strict gap `d + 1` for distinct binary DAGs (`\label{lem:minD}`, Appendix A)**: for any
`S ≠ G` in `CausalDAG d`, `d + 1 ≤ ‖(1 - S.adjMatrix)(1 - G.adjMatrix)⁻¹‖_F^2`. -/
theorem one_add_le_frobeniusSq_of_ne {d : ℕ} {G S : CausalDAG d} (hne : S ≠ G) :
    (d : ℝ) + 1 ≤ frobeniusSq ((1 - S.adjMatrix) * (1 - G.adjMatrix)⁻¹) := by
  let B : Matrix (Fin d) (Fin d) ℝ := (1 - S.adjMatrix) * (1 - G.adjMatrix)⁻¹
  have hent_int : ∀ j i : Fin d, ∃ z : ℤ, B j i = (z : ℝ) := fun j i ↦ by
    dsimp only [B]
    rw [Matrix.mul_apply]
    choose m hm using fun r ↦ G.inv_one_sub_adjMatrix_apply_eq_natCast r i
    have hterm : ∀ r : Fin d, ∃ z : ℤ, (1 - S.adjMatrix) j r * (1 - G.adjMatrix)⁻¹ r i = (z : ℝ) :=
      fun r ↦ by
        rw [hm r, Matrix.sub_apply]
        by_cases hjr : j = r
        · subst hjr
          rw [Matrix.one_apply_eq,
            CausalDAG.adjMatrix_apply_of_not_adj (S.2.isLoopless.not_adj_self j)]
          exact ⟨(m j : ℤ), by push_cast; ring⟩
        · rw [Matrix.one_apply_ne hjr]
          by_cases hrj : S.1.Adj r j
          · rw [CausalDAG.adjMatrix_apply_of_adj hrj]
            exact ⟨-(m r : ℤ), by push_cast; ring⟩
          · rw [CausalDAG.adjMatrix_apply_of_not_adj hrj]
            exact ⟨0, by simp⟩
    choose z hz using hterm
    exact ⟨∑ r : Fin d, z r, by simp only [Int.cast_sum, hz]⟩
  have hfro_nat : ∃ m : ℕ, frobeniusSq B = (m : ℝ) := by
    choose z hz using fun p : Fin d × Fin d ↦ hent_int p.1 p.2
    refine ⟨∑ j : Fin d, ∑ i : Fin d, (z (j, i)).natAbs ^ 2, ?_⟩
    rw [frobeniusSq_def]
    simp only [Nat.cast_sum, Nat.cast_pow]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have habs : ((z (j, i)).natAbs : ℝ) = |(z (j, i) : ℝ)| := by
      rw [← Int.cast_abs]
      exact congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs (z (j, i)))
    rw [hz (j, i), habs, sq_abs]
  obtain ⟨m, hm⟩ := hfro_nat
  have hkl_nonneg : 0 ≤ (klDiv (semLaw G.adjMatrix 1) (semLaw S.adjMatrix 1)).toReal :=
    ENNReal.toReal_nonneg
  rw [toReal_klDiv_semLaw_adjMatrix S G zero_lt_one] at hkl_nonneg
  have hdm_real : (d : ℝ) ≤ (m : ℝ) := by
    change 0 ≤ (1 / 2 : ℝ) * (frobeniusSq B - (d : ℝ)) at hkl_nonneg
    rw [hm] at hkl_nonneg
    linarith
  have hdm : d ≤ m := Nat.cast_le.mp hdm_real
  have hne_md : m ≠ d := by
    intro hmd
    have hkl_zero_real : (klDiv (semLaw G.adjMatrix 1) (semLaw S.adjMatrix 1)).toReal = 0 := by
      rw [toReal_klDiv_semLaw_adjMatrix S G zero_lt_one]
      change (1 / 2 : ℝ) * (frobeniusSq B - (d : ℝ)) = 0
      rw [hm, hmd]
      ring
    have hne_top : klDiv (semLaw G.adjMatrix 1) (semLaw S.adjMatrix 1) ≠ ⊤ := by
      rw [semLaw_def, semLaw_def]
      exact klDiv_multivariateGaussian_ne_top
        (posDef_semCov (fun _ _ h ↦ G.adjMatrix_ne_zero_iff.mp h) zero_lt_one)
        (posDef_semCov (fun _ _ h ↦ S.adjMatrix_ne_zero_iff.mp h) zero_lt_one)
    have hkl_zero : klDiv (semLaw G.adjMatrix 1) (semLaw S.adjMatrix 1) = 0 := by
      rw [← ENNReal.ofReal_toReal hne_top, hkl_zero_real, ENNReal.ofReal_zero]
    rw [semLaw_def, semLaw_def, klDiv_eq_zero_iff, ← semLaw_def, ← semLaw_def] at hkl_zero
    have hadj_eq : G.adjMatrix = S.adjMatrix :=
      eq_of_semLaw_eq (fun _ _ h ↦ G.adjMatrix_ne_zero_iff.mp h)
        (fun _ _ h ↦ S.adjMatrix_ne_zero_iff.mp h) zero_lt_one hkl_zero
    apply hne
    ext i j
    rw [← CausalDAG.adjMatrix_ne_zero_iff, ← CausalDAG.adjMatrix_ne_zero_iff, hadj_eq]
  have hd1m : d + 1 ≤ m := by omega
  have hd1m_real : ((d + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hd1m
  push_cast at hd1m_real
  linarith

/-- **Lemma 2, Frobenius form**: for `2 ≤ d` and any `G : CausalDAG d`,
`\min_{S \neq G} \|(1 - S)(1 - G)^{-1}\|_F^2 = d + 1`. -/
theorem sInf_frobeniusSq_adjMatrix_eq {d : ℕ} (hd : 2 ≤ d) (G : CausalDAG d) :
    sInf {r : ℝ | ∃ S : CausalDAG d, S ≠ G ∧
      r = frobeniusSq ((1 - S.adjMatrix) * (1 - G.adjMatrix)⁻¹)} = (d : ℝ) + 1 := by
  apply le_antisymm
  · obtain ⟨S, hne, heq⟩ := exists_adjMatrix_frobeniusSq_eq_add_one hd G
    refine csInf_le ⟨(d : ℝ) + 1, ?_⟩ ⟨S, hne, heq.symm⟩
    rintro r ⟨S', hne', rfl⟩
    exact one_add_le_frobeniusSq_of_ne hne'
  · obtain ⟨S, hne, _⟩ := exists_adjMatrix_frobeniusSq_eq_add_one hd G
    refine le_csInf ⟨_, ⟨S, hne, rfl⟩⟩ ?_
    rintro r ⟨S', hne', rfl⟩
    exact one_add_le_frobeniusSq_of_ne hne'

/-- **Lemma 2, KL divergence form**: for `2 ≤ d`, `0 < σ`, and any
`G : CausalDAG d`, `\min_{S \neq G} D(P_G \| P_S) = 1 / 2`. -/
theorem sInf_klDiv_semLaw_adjMatrix_eq {d : ℕ} (hd : 2 ≤ d) (G : CausalDAG d)
    {σ : ℝ} (hσ : 0 < σ) :
    sInf {r : ℝ | ∃ S : CausalDAG d, S ≠ G ∧
      r = (klDiv (semLaw G.adjMatrix σ) (semLaw S.adjMatrix σ)).toReal} = 1 / 2 := by
  apply le_antisymm
  · obtain ⟨S, hne, heq⟩ := exists_adjMatrix_frobeniusSq_eq_add_one hd G
    have hkl : (klDiv (semLaw G.adjMatrix σ) (semLaw S.adjMatrix σ)).toReal = 1 / 2 := by
      rw [toReal_klDiv_semLaw_adjMatrix S G hσ, heq]
      ring
    refine csInf_le ⟨1 / 2, ?_⟩ ⟨S, hne, hkl.symm⟩
    rintro r ⟨S', hne', rfl⟩
    rw [toReal_klDiv_semLaw_adjMatrix S' G hσ]
    linarith [one_add_le_frobeniusSq_of_ne hne']
  · obtain ⟨S, hne, _⟩ := exists_adjMatrix_frobeniusSq_eq_add_one hd G
    refine le_csInf ⟨_, ⟨S, hne, rfl⟩⟩ ?_
    rintro r ⟨S', hne', rfl⟩
    rw [toReal_klDiv_semLaw_adjMatrix S' G hσ]
    linarith [one_add_le_frobeniusSq_of_ne hne']

end MinKLBinary

/-! ### 4. Almost-Sure Posterior Concentration in the Binary Case -/

section BinaryConcentration

private lemma inv_one_add_ge_one_sub {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ (1 + x)⁻¹ := by
  by_cases hx1 : 1 ≤ x
  · have hpos : 0 ≤ (1 + x)⁻¹ := inv_nonneg.mpr (by linarith)
    linarith
  · rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg x]

private lemma inv_one_add_le_one_sub_add_sq {x : ℝ} (hx : 0 ≤ x) :
    (1 + x)⁻¹ ≤ 1 - x + x ^ 2 := by
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg x]

private lemma tendsto_sqrt_mul_log_log :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop atTop := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn
  have hlog2 : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog1
  exact Real.tendsto_sqrt_atTop.comp (hn.atTop_mul_atTop₀ hlog2)

private lemma tendsto_exp_neg_half :
    Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) / 2)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun n : ℕ ↦ -(n : ℝ) / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const zero_lt_two
  exact Real.tendsto_exp_atBot.comp hneg

private lemma trace_quadDiff_mul_sq_smul_one {d : ℕ} (D D_star : CausalDAG d)
    {σ : ℝ} (hσ : 0 < σ) :
    (((1 / (2 * σ ^ 2)) • ((diffMat D D_star)ᵀ * diffMat D D_star - 1)) *
      ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).trace =
      (1 / 2 : ℝ) * (frobeniusSq (diffMat D D_star) - (d : ℝ)) := by
  have hsmul : ((1 / (2 * σ ^ 2)) • ((diffMat D D_star)ᵀ * diffMat D D_star - 1)) *
      ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (1 / 2 : ℝ) • ((diffMat D D_star)ᵀ * diffMat D D_star - 1) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_one]
    congr 1
    field_simp [hσ.ne']
  rw [hsmul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, frobeniusSq_eq_trace_transpose_mul]

/-- **Posterior concentration in the binary causal model**: for `2 ≤ d`, true
DAG `D_star`, noise scale `0 < σ`, and i.i.d. observations `X_i = (I - D_star)^{-1} ε_i` with
`ε_i ~ N(0, σ^2 I)`, there exists `C > 0` such that almost surely eventually as `n → ∞`,
`1 - exp(-n/2 + C √(n log log n)) ≤ π(D_star | X^n) ≤ 1 - exp(-n/2 - C √(n log log n))`. -/
theorem binaryPosterior_concentrates_ae {d : ℕ} (hd : 2 ≤ d) (D_star : CausalDAG d)
    {σ : ℝ} (hσ : 0 < σ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      1 - Real.exp (-(n : ℝ) / 2 + C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) ≤
        binaryPosterior D_star σ (fun i : Fin n ↦
          ((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (ε i ω)) ∧
      binaryPosterior D_star σ (fun i : Fin n ↦
        ((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (ε i ω)) ≤
        1 - Real.exp (-(n : ℝ) / 2 - C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  let S_ε : Matrix (Fin d) (Fin d) ℝ := (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS_ε : S_ε.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  let B : CausalDAG d → Matrix (Fin d) (Fin d) ℝ := fun D ↦
    (1 / (2 * σ ^ 2)) • ((diffMat D D_star)ᵀ * diffMat D D_star - 1)
  let ν : CausalDAG d → ℝ := fun D ↦
    (1 / 2 : ℝ) * (frobeniusSq (diffMat D D_star) - (d : ℝ))
  let L : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hL_nonneg : ∀ n : ℕ, 0 ≤ L n := fun n ↦ Real.sqrt_nonneg _
  have hlil_each : ∀ D : CausalDAG d, ∃ C_D > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, (⟪ε i ω, (B D).toEuclideanLin (ε i ω)⟫ - (B D * S_ε).trace)| ≤
        C_D * L n := fun D ↦
    hind.exists_ae_eventually_abs_sum_inner_sub_trace_le_multivariateGaussian hε hS_ε (B D)
  choose C_D hC_D_pos hC_D_ae using hlil_each
  let C₀ : ℝ := 1 + ∑ D ∈ Finset.univ.erase D_star, C_D D
  have hC₀_pos : 0 < C₀ := by
    have hsum_nonneg : 0 ≤ ∑ D ∈ Finset.univ.erase D_star, C_D D :=
      Finset.sum_nonneg fun D _ ↦ (hC_D_pos D).le
    linarith
  have hC_le : ∀ D ∈ Finset.univ.erase D_star, C_D D ≤ C₀ := fun D hD ↦ by
    have hle_sum : C_D D ≤ ∑ D' ∈ Finset.univ.erase D_star, C_D D' :=
      Finset.single_le_sum (fun D' _ ↦ (hC_D_pos D').le) hD
    linarith
  obtain ⟨D_min, hD_min_ne, hD_min_fro⟩ := exists_adjMatrix_frobeniusSq_eq_add_one hd D_star
  have hD_min_mem : D_min ∈ Finset.univ.erase D_star :=
    Finset.mem_erase.mpr ⟨hD_min_ne, Finset.mem_univ D_min⟩
  have hν_min : ν D_min = 1 / 2 := by
    dsimp only [ν, diffMat]
    rw [hD_min_fro]
    ring
  have hν_ge : ∀ D ∈ Finset.univ.erase D_star, 1 / 2 ≤ ν D := fun D hD ↦ by
    have hne : D ≠ D_star := (Finset.mem_erase.mp hD).1
    have hfro := one_add_le_frobeniusSq_of_ne (G := D_star) (S := D) hne
    dsimp only [ν, diffMat]
    linarith
  let M : ℝ := (Fintype.card (CausalDAG d) : ℝ)
  have hM_ge : 2 ≤ M := by
    simpa [M] using (Nat.cast_le (α := ℝ)).mpr (CausalDAG.two_le_card_of_two_le hd)
  have hM_pos : 0 < M := by linarith
  let C : ℝ := C₀ + Real.log M + Real.log 2 + 1
  have hC_pos : 0 < C := by
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  refine ⟨C, hC_pos, ?_⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ D ∈ Finset.univ.erase D_star, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, (⟪ε i ω, (B D).toEuclideanLin (ε i ω)⟫ - (B D * S_ε).trace)| ≤
        C₀ * L n := by
    rw [eventually_all_finset]
    intro D hD
    filter_upwards [hC_D_ae D] with ω hω
    refine hω.mono fun n hn ↦ hn.trans ?_
    exact mul_le_mul_of_nonneg_right (hC_le D hD) (hL_nonneg n)
  have hL_ge_one : ∀ᶠ n in atTop, 1 ≤ L n :=
    tendsto_sqrt_mul_log_log.eventually (eventually_ge_atTop 1)
  have hexp_le_half : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) / 2) ≤ 1 / 2 :=
    tendsto_exp_neg_half.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hae_all] with ω hω
  rw [← eventually_all_finset] at hω
  filter_upwards [hω, hL_ge_one, hexp_le_half] with n hn hL1 hexp_half
  let U_bar : CausalDAG d → ℝ := fun D ↦
    ∑ i ∈ Finset.range n, (⟪ε i ω, (B D).toEuclideanLin (ε i ω)⟫ - (B D * S_ε).trace)
  have hsum_ident : ∀ D : CausalDAG d,
      (∑ i : Fin n, (1 / (2 * σ ^ 2)) *
        ⟪ε i ω, ((diffMat D D_star)ᵀ * diffMat D D_star - 1).toEuclideanLin (ε i ω)⟫) =
      (n : ℝ) * ν D + U_bar D := fun D ↦ by
    have hterm : ∀ i : ℕ,
        (1 / (2 * σ ^ 2)) *
          ⟪ε i ω, ((diffMat D D_star)ᵀ * diffMat D D_star - 1).toEuclideanLin (ε i ω)⟫ =
        ⟪ε i ω, (B D).toEuclideanLin (ε i ω)⟫ := fun i ↦ by
      dsimp only [B]
      rw [map_smul, LinearMap.smul_apply, inner_smul_right]
    have htr_D : (B D * S_ε).trace = ν D := trace_quadDiff_mul_sq_smul_one D D_star hσ
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (1 / (2 * σ ^ 2)) *
      ⟪ε i ω, ((diffMat D D_star)ᵀ * diffMat D D_star - 1).toEuclideanLin (ε i ω)⟫)]
    simp_rw [hterm]
    dsimp only [U_bar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, htr_D]
    ring
  let X : ℝ := ∑ D ∈ Finset.univ.erase D_star, Real.exp (-(n : ℝ) * ν D - U_bar D)
  have hX_nonneg : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
  have hpost_eq : binaryPosterior D_star σ
      (fun i : Fin n ↦ ((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (ε i ω)) = (1 + X)⁻¹ := by
    rw [binaryPosterior_eq_inv_one_add_sum D_star hσ]
    congr 2
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [hsum_ident D]
    congr 1
    ring
  rw [hpost_eq]
  have hdiff_C : Real.log M ≤ C - C₀ ∧ Real.log 2 ≤ C - C₀ := by
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [C]
    constructor <;> linarith
  constructor
  · have hX_le : X ≤ Real.exp (-(n : ℝ) / 2 + C * L n) := by
      have hterm_le : ∀ D ∈ Finset.univ.erase D_star,
          Real.exp (-(n : ℝ) * ν D - U_bar D) ≤ Real.exp (-(n : ℝ) / 2 + C₀ * L n) :=
        fun D hD ↦ by
          apply Real.exp_le_exp.mpr
          have hνD := hν_ge D hD
          have hUD : -U_bar D ≤ C₀ * L n := (neg_le_abs (U_bar D)).trans (hn D hD)
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hcard_le : ((Finset.univ.erase D_star).card : ℝ) ≤ M :=
        (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (Finset.univ.erase D_star))
      have hsum_le : X ≤ M * Real.exp (-(n : ℝ) / 2 + C₀ * L n) := by
        calc X ≤ ∑ _D ∈ Finset.univ.erase D_star, Real.exp (-(n : ℝ) / 2 + C₀ * L n) :=
              Finset.sum_le_sum hterm_le
          _ = ((Finset.univ.erase D_star).card : ℝ) * Real.exp (-(n : ℝ) / 2 + C₀ * L n) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ M * Real.exp (-(n : ℝ) / 2 + C₀ * L n) :=
              mul_le_mul_of_nonneg_right hcard_le (Real.exp_nonneg _)
      have hM_exp : M ≤ Real.exp ((C - C₀) * L n) := by
        rw [← Real.exp_log hM_pos]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.log_nonneg (by linarith : 1 ≤ M)]
      calc X ≤ M * Real.exp (-(n : ℝ) / 2 + C₀ * L n) := hsum_le
        _ ≤ Real.exp ((C - C₀) * L n) * Real.exp (-(n : ℝ) / 2 + C₀ * L n) :=
            mul_le_mul_of_nonneg_right hM_exp (Real.exp_nonneg _)
        _ = Real.exp (-(n : ℝ) / 2 + C * L n) := by
            rw [← Real.exp_add]
            congr 1
            ring
    linarith [inv_one_add_ge_one_sub hX_nonneg]
  · let a : ℝ := Real.exp (-(n : ℝ) / 2 - C₀ * L n)
    have ha_pos : 0 < a := Real.exp_pos _
    have ha_le_X : a ≤ X := by
      have hsingle : Real.exp (-(n : ℝ) * ν D_min - U_bar D_min) ≤ X :=
        Finset.single_le_sum (f := fun D ↦ Real.exp (-(n : ℝ) * ν D - U_bar D))
          (fun _ _ ↦ Real.exp_nonneg _) hD_min_mem
      have ha_eq : a = Real.exp (-(n : ℝ) / 2 - C₀ * L n) := rfl
      have hexp_le : a ≤ Real.exp (-(n : ℝ) * ν D_min - U_bar D_min) := by
        apply Real.exp_le_exp.mpr
        have hU_min : U_bar D_min ≤ C₀ * L n :=
          (le_abs_self (U_bar D_min)).trans (hn D_min hD_min_mem)
        rw [hν_min]
        linarith
      exact hexp_le.trans hsingle
    have hinv_le : (1 + X)⁻¹ ≤ (1 + a)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    have ha_le_half : a ≤ 1 / 2 := by
      have h1 : a ≤ Real.exp (-(n : ℝ) / 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hL_nonneg n]
      exact h1.trans hexp_half
    have hquad_ge : Real.exp (-(n : ℝ) / 2 - C * L n) ≤ a - a ^ 2 := by
      have hhalf_a : a * (1 / 2) ≤ a - a ^ 2 := by nlinarith
      have hlog2_exp : Real.exp (-(n : ℝ) / 2 - C * L n) ≤ a * (1 / 2) := by
        have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]
          norm_num
        rw [h12]
        dsimp only [a]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      exact hlog2_exp.trans hhalf_a
    linarith [inv_one_add_le_one_sub_add_sq ha_pos.le]

/-- **Posterior concentration in the binary causal model, observation-law
form**: for `2 ≤ d`, true DAG `D_star`, noise scale `0 < σ`, and i.i.d. observations
`X_i ~ semLaw D_star.adjMatrix σ`, there exists `C > 0` such that almost surely eventually as
`n → ∞`, `1 - exp(-n/2 + C √(n log log n)) ≤ π(D_star | X^n) ≤ 1 - exp(-n/2 - C √(n log log n))`.
-/
theorem binaryPosterior_concentrates_ae_of_hasLaw {d : ℕ} (hd : 2 ≤ d) (D_star : CausalDAG d)
    {σ : ℝ} (hσ : 0 < σ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw D_star.adjMatrix σ) P) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      1 - Real.exp (-(n : ℝ) / 2 + C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) ≤
        binaryPosterior D_star σ (fun i : Fin n ↦ X i ω) ∧
      binaryPosterior D_star σ (fun i : Fin n ↦ X i ω) ≤
        1 - Real.exp (-(n : ℝ) / 2 - C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  let S : Matrix (Fin d) (Fin d) ℝ := D_star.adjMatrix
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := (1 - S).toEuclideanLin
  let ε : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ T (X i ω)
  have hT : Measurable T := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hind_ε : iIndepFun ε P := hind.comp (fun _ ↦ T) (fun _ ↦ hT)
  have hdet : IsUnit (1 - S).det := by
    rw [D_star.det_one_sub_adjMatrix]; exact isUnit_one
  have hmul_right : (1 - S) * (1 - S)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hmul_left : (1 - S)⁻¹ * (1 - S) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hmul_T : ((1 - S)⁻¹)ᵀ * (1 - S)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hmul_right, Matrix.transpose_one]
  have hcov : (1 - S) * semCov S σ * (1 - S)ᵀ = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [semCov_def, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc (1 - S) * ((1 - S)⁻¹ * ((1 - S)⁻¹)ᵀ) * (1 - S)ᵀ
        = ((1 - S) * (1 - S)⁻¹) * (((1 - S)⁻¹)ᵀ * (1 - S)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [hmul_right, hmul_T]
      _ = 1 := Matrix.mul_one 1
  have hS_psd : (semCov S σ).PosSemidef :=
    (posDef_semCov (fun _ _ h ↦ D_star.adjMatrix_ne_zero_iff.mp h) hσ).posSemidef
  have hmap_eq : (semLaw S σ).map T =
      multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) hS_psd (1 - S) 0
    simpa only [add_zero, map_zero, semLaw_def, hcov] using haff
  have hε : ∀ i, HasLaw (ε i)
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := fun i ↦ by
    have hmap : HasLaw T (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (semLaw S σ) := by
      rw [← hmap_eq]
      exact hasLaw_map hT.aemeasurable
    exact hmap.fun_comp (hX i)
  have hinv_eq : ∀ i ω, ((1 - D_star.adjMatrix)⁻¹).toEuclideanLin (ε i ω) = X i ω := fun i ω ↦ by
    have hcomp := congrFun (congrArg DFunLike.coe
      (Matrix.toLpLin_mul_same (p := 2) (1 - S)⁻¹ (1 - S))) (X i ω)
    simpa [hmul_left, ε, T, S] using hcomp.symm
  simpa only [hinv_eq] using binaryPosterior_concentrates_ae hd D_star hσ hind_ε hε

end BinaryConcentration

end

end Papers.arxiv_2507_16529
