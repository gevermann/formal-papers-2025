module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Ketz, Adam McCloskey, Jan Scherer,
   "Numerical Analysis of Test Optimality", arXiv:2512.19843 (v1),
   https://arxiv.org/abs/2512.19843v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2512_19843.Algorithms
public import Papers.arxiv_2512_19843.LinearIVApp
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Projection
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Application 1 (Distributional Theory & Size Control): Linear IV (`arXiv:2512.19843v1`)

This module formalizes the stochastic distributional theory, conditional similarity, exact
null size control, and switching-test integration for the Section 6.1 homoskedastic linear IV
application of Ketz, McCloskey, and Scherer (2025), *"Numerical Analysis of Test Optimality"*:

1. **Joint Gaussianity and independence of $(S, T)$ (AMS06 Lemma 2)**: when the error rows
   $V_i \stackrel{\text{iid}}{\sim} \mathcal{N}(0, \Omega)$ with $(Z'Z) \succ 0$ and
   $\Omega \succ 0$, $(S, T)$ is jointly multivariate Gaussian with covariance $I_{2k}$
   (`hasLaw_ivStats_joint`), hence $S$ and $T$ are independent (`indepFun_ivStatS_ivStatT`);
   under $H_0 : \beta = \beta_0$, $S \sim \mathcal{N}(0, I_k)$ (`hasLaw_ivStatS_null`),
   $T \sim \mathcal{N}(\mu_T, I_k)$ with $\lVert \mu_T \rVert^2 = (a_0' \Omega^{-1} a_0)\lambda$
   (`hasLaw_ivStatT_null`), and $(S, T)$ has product law (`hasLaw_ivStats_prod_null`).
2. **$\chi^2$, noncentral $\chi^2$, and Wishart laws (AMS06 Theorem 1)**: under $H_0$,
   $Q_S \sim \chi^2(k)$ (`hasLaw_ivQS_null`), $Q_T \sim \chi^2(k, \lVert \mu_T \rVert^2)$
   (`hasLaw_ivQT_null`), and at $\pi = 0$, `wishartGram` of the $(S_r, T_r)$ rows follows
   `TauCeti.Probability.wishartGramMeasure k 1` (`hasLaw_wishartGram_ivStats_null_zero`).
3. **Kleibergen LM critical value and size $\alpha$**:
   `lmCritVal α = (stdNormalUpperQuantile (α / 2)) ^ 2` (`lmCritVal_eq_stdNormalUpperQuantile_sq`)
   and exact conditional and unconditional null rejection probability $\alpha$
   (`lmTest_conditional_size_of_ne_zero`, `lmTest_null_size`).
4. **Moreira CLR conditional distribution, conditional similarity, and size $\alpha$**:
   algebraic atomlessness `nullSingletonClass_clrCondLaw`, quantile equality
   `cdf_clrCondLaw_clrCritVal`, conditional $\mathrm{LR} \mid (T = t)$ representation
   `hasLaw_clrStat_of_stdGaussian`, Moreira's (2003) conditional similarity
   $P_{\beta_0}(\mathrm{LR} > \mathrm{cv}_{1-\alpha}(Q_T) \mid T = t) = \alpha$
   (`clrTest_conditional_similarity`), and exact unconditional null size $\alpha$
   (`clrTest_null_size`).
5. **Switching test integration (`TestOpt.tex:812, 847`)**: wiring the Section 6.1 switching rule
   with `D(S, T) = Q_T` and standard test `lmTest` into `Algorithms.switchingTest`.

## Main declarations

- `Papers.arxiv_2512_19843.hasLaw_ivStats_joint`,
  `Papers.arxiv_2512_19843.indepFun_ivStatS_ivStatT`,
  `Papers.arxiv_2512_19843.hasLaw_ivStatS_null`,
  `Papers.arxiv_2512_19843.hasLaw_ivStatT_null`,
  `Papers.arxiv_2512_19843.hasLaw_ivStats_prod_null`.
- `Papers.arxiv_2512_19843.hasLaw_ivQS_null`,
  `Papers.arxiv_2512_19843.hasLaw_ivQT_null`,
  `Papers.arxiv_2512_19843.hasLaw_wishartGram_ivStats_null_zero`.
- `Papers.arxiv_2512_19843.lmCritVal_eq_stdNormalUpperQuantile_sq`,
  `Papers.arxiv_2512_19843.lmTest_conditional_size_of_ne_zero`,
  `Papers.arxiv_2512_19843.lmTest_null_size`.
- `Papers.arxiv_2512_19843.nullSingletonClass_clrCondLaw`,
  `Papers.arxiv_2512_19843.cdf_clrCondLaw_clrCritVal`,
  `Papers.arxiv_2512_19843.hasLaw_clrStat_of_stdGaussian`,
  `Papers.arxiv_2512_19843.clrTest_conditional_similarity`,
  `Papers.arxiv_2512_19843.clrTest_null_size`.
- `Papers.arxiv_2512_19843.ivSwitchingTest`,
  `Papers.arxiv_2512_19843.ivSwitchingTest_mem_testSet`.

## Source correspondence

- Section 6.1 (`\label{sec:linearIV:app}`, lines 750–855):
  `hasLaw_ivStats_joint`, `indepFun_ivStatS_ivStatT`, `hasLaw_ivStatS_null`,
  `hasLaw_ivStatT_null`, `hasLaw_ivStats_prod_null`, `hasLaw_ivQS_null`, `hasLaw_ivQT_null`,
  `hasLaw_wishartGram_ivStats_null_zero`, `lmCritVal_eq_stdNormalUpperQuantile_sq`,
  `lmTest_conditional_size_of_ne_zero`, `lmTest_null_size`, `nullSingletonClass_clrCondLaw`,
  `cdf_clrCondLaw_clrCritVal`, `hasLaw_clrStat_of_stdGaussian`,
  `clrTest_conditional_similarity`, `clrTest_null_size`, `ivSwitchingTest`,
  `ivSwitchingTest_mem_testSet`.

## Formalization Notes

- Depends on the repaired normalization $(a_0'\Omega^{-1} a_0)^{-1/2}$ in `ivStatT`; see
  `README.md#formalization-notes` and `Counterexamples.lean`.
-/

public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2512_19843

/-! ### Matrix Normalization Helper & Row-wise Linear Representation of $(S, T)$ -/

private lemma whitened_matrix_mul_transpose {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ}
    (hZZ : (Z.transpose * Z).PosDef) :
    let M : Matrix (Fin k) (Fin n) ℝ := (CFC.sqrt (Z.transpose * Z))⁻¹ * Z.transpose
    M * M.transpose = 1 := by
  intro M
  have hmul := hZZ.posSemidef.sqrt_mul_transpose_sqrt
  have hsym : (CFC.sqrt (Z.transpose * Z)).transpose = CFC.sqrt (Z.transpose * Z) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt_of_posDef hZZ)
  have hinv_sym : ((CFC.sqrt (Z.transpose * Z))⁻¹).transpose =
      (CFC.sqrt (Z.transpose * Z))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsym]
  have hL : (CFC.sqrt (Z.transpose * Z))⁻¹ * CFC.sqrt (Z.transpose * Z) = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  have hR : CFC.sqrt (Z.transpose * Z) * (CFC.sqrt (Z.transpose * Z))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  rw [hsym] at hmul
  have hMt : M.transpose = Z * (CFC.sqrt (Z.transpose * Z))⁻¹ := by
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_sym]
  calc
    M * M.transpose
        = ((CFC.sqrt (Z.transpose * Z))⁻¹ * Z.transpose) *
            (Z * (CFC.sqrt (Z.transpose * Z))⁻¹) := by rw [hMt]
    _ = (CFC.sqrt (Z.transpose * Z))⁻¹ * ((Z.transpose * Z) *
            (CFC.sqrt (Z.transpose * Z))⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt (Z.transpose * Z))⁻¹ *
            ((CFC.sqrt (Z.transpose * Z) * CFC.sqrt (Z.transpose * Z)) *
              (CFC.sqrt (Z.transpose * Z))⁻¹) := by rw [hmul]
    _ = ((CFC.sqrt (Z.transpose * Z))⁻¹ * CFC.sqrt (Z.transpose * Z)) *
            (CFC.sqrt (Z.transpose * Z) * (CFC.sqrt (Z.transpose * Z))⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hL, hR, Matrix.mul_one]

private def ivRowLinMap {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : ℝ) (r : Fin n) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  let M : Matrix (Fin k) (Fin n) ℝ := (CFC.sqrt (Z.transpose * Z))⁻¹ * Z.transpose
  let b₀ := ivVecB β₀
  let a₀ := ivVecA β₀
  let cS := (Real.sqrt (dotProduct b₀ (Ω.mulVec b₀)))⁻¹
  let cT := (Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀)))⁻¹
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (Sum.elim
        (fun j ↦ cS * M j r * dotProduct b₀ v.ofLp)
        (fun j ↦ cT * M j r * dotProduct (Ω⁻¹.mulVec a₀) v.ofLp))
      map_add' := fun u v ↦ by
        ext x
        rcases x with j | j <;> simp [dotProduct_add, mul_add]
      map_smul' := fun c u ↦ by
        ext x
        rcases x with j | j <;> simp [dotProduct_smul, smul_eq_mul, mul_assoc, mul_left_comm] }

private lemma ivRowLinMap_apply {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : ℝ) (r : Fin n) (v : EuclideanSpace ℝ (Fin 2)) :
    ivRowLinMap Z Ω β₀ r v =
      let M : Matrix (Fin k) (Fin n) ℝ := (CFC.sqrt (Z.transpose * Z))⁻¹ * Z.transpose
      let b₀ := ivVecB β₀
      let a₀ := ivVecA β₀
      let cS := (Real.sqrt (dotProduct b₀ (Ω.mulVec b₀)))⁻¹
      let cT := (Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀)))⁻¹
      WithLp.toLp 2 (Sum.elim
        (fun j ↦ cS * M j r * dotProduct b₀ v.ofLp)
        (fun j ↦ cT * M j r * dotProduct (Ω⁻¹.mulVec a₀) v.ofLp)) := rfl

private lemma ivStats_eq_add_sum_ivRowLinMap {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β β₀ : ℝ) (π : Fin k → ℝ)
    (V : Matrix (Fin n) (Fin 2) ℝ) :
    let Y := ivSignalMatrix Z π (ivVecA β) + V
    WithLp.toLp 2 (Sum.elim (ivStatS Z Y Ω β₀) (ivStatT Z Y Ω β₀)) =
      WithLp.toLp 2 (Sum.elim
        (ivStatS Z (ivSignalMatrix Z π (ivVecA β)) Ω β₀)
        (ivStatT Z (ivSignalMatrix Z π (ivVecA β)) Ω β₀)) +
        ∑ r : Fin n, ivRowLinMap Z Ω β₀ r (WithLp.toLp 2 (V r)) := by
  intro Y
  let M : Matrix (Fin k) (Fin n) ℝ := (CFC.sqrt (Z.transpose * Z))⁻¹ * Z.transpose
  have hS_lin : ∀ A B : Matrix (Fin n) (Fin 2) ℝ,
      ivStatS Z (A + B) Ω β₀ = ivStatS Z A Ω β₀ + ivStatS Z B Ω β₀ := fun A B ↦ by
    rw [ivStatS_def, ivStatS_def, ivStatS_def, Matrix.add_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_add, smul_add]
  have hT_lin : ∀ A B : Matrix (Fin n) (Fin 2) ℝ,
      ivStatT Z (A + B) Ω β₀ = ivStatT Z A Ω β₀ + ivStatT Z B Ω β₀ := fun A B ↦ by
    rw [ivStatT_def, ivStatT_def, ivStatT_def, Matrix.add_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_add, smul_add]
  have hMmul : ∀ w : Fin n → ℝ,
      (CFC.sqrt (Z.transpose * Z))⁻¹.mulVec (Z.transpose.mulVec w) = M.mulVec w := fun w ↦ by
    rw [Matrix.mulVec_mulVec]
  ext x
  rcases x with j | j
  · simp only [Y, hS_lin, WithLp.ofLp_add, Pi.add_apply, Sum.elim_inl,
      WithLp.ofLp_sum, Finset.sum_apply, ivRowLinMap_apply]
    congr 1
    rw [ivStatS_def, hMmul]
    simp only [M, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  · simp only [Y, hT_lin, WithLp.ofLp_add, Pi.add_apply, Sum.elim_inr,
      WithLp.ofLp_sum, Finset.sum_apply, ivRowLinMap_apply]
    congr 1
    rw [ivStatT_def, hMmul]
    simp only [M, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

private def ivRowVec {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : ℝ) (r : Fin n)
    (x : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : EuclideanSpace ℝ (Fin 2) :=
  let M : Matrix (Fin k) (Fin n) ℝ := (CFC.sqrt (Z.transpose * Z))⁻¹ * Z.transpose
  let b₀ := ivVecB β₀
  let a₀ := ivVecA β₀
  let cS := (Real.sqrt (dotProduct b₀ (Ω.mulVec b₀)))⁻¹
  let cT := (Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀)))⁻¹
  let αS : ℝ := ∑ j : Fin k, x (Sum.inl j) * M j r
  let αT : ℝ := ∑ j : Fin k, x (Sum.inr j) * M j r
  WithLp.toLp 2 ((cS * αS) • b₀ + (cT * αT) • Ω⁻¹.mulVec a₀)

private lemma inner_ivRowLinMap_eq {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : ℝ) (r : Fin n)
    (x : EuclideanSpace ℝ (Fin k ⊕ Fin k)) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, ivRowLinMap Z Ω β₀ r v⟫ = ⟪ivRowVec Z Ω β₀ r x, v⟫ := by
  let M : Matrix (Fin k) (Fin n) ℝ := (CFC.sqrt (Z.transpose * Z))⁻¹ * Z.transpose
  let b₀ := ivVecB β₀
  let a₀ := ivVecA β₀
  let cS := (Real.sqrt (dotProduct b₀ (Ω.mulVec b₀)))⁻¹
  let cT := (Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀)))⁻¹
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [ivRowLinMap_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp,
    Sum.elim_inl, Sum.elim_inr]
  have h1 : ∑ j : Fin k, (cS * M j r * dotProduct b₀ v.ofLp) * x (Sum.inl j) =
      (cS * ∑ j : Fin k, x (Sum.inl j) * M j r) * dotProduct b₀ v.ofLp := by
    calc
      ∑ j : Fin k, (cS * M j r * dotProduct b₀ v.ofLp) * x (Sum.inl j)
          = ∑ j : Fin k, cS * (x (Sum.inl j) * M j r) * dotProduct b₀ v.ofLp :=
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (cS * ∑ j : Fin k, x (Sum.inl j) * M j r) * dotProduct b₀ v.ofLp := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h2 : ∑ j : Fin k, (cT * M j r * dotProduct (Ω⁻¹.mulVec a₀) v.ofLp) * x (Sum.inr j) =
      (cT * ∑ j : Fin k, x (Sum.inr j) * M j r) * dotProduct (Ω⁻¹.mulVec a₀) v.ofLp := by
    calc
      ∑ j : Fin k, (cT * M j r * dotProduct (Ω⁻¹.mulVec a₀) v.ofLp) * x (Sum.inr j)
          = ∑ j : Fin k, cT * (x (Sum.inr j) * M j r) * dotProduct (Ω⁻¹.mulVec a₀) v.ofLp :=
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (cT * ∑ j : Fin k, x (Sum.inr j) * M j r) * dotProduct (Ω⁻¹.mulVec a₀) v.ofLp := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [h1, h2]
  rw [PiLp.inner_apply, ivRowVec]
  simp only [RCLike.inner_apply, conj_trivial, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only [M, b₀, a₀, cS, cT]
  ring

private lemma ivRowVec_dotProduct_sum {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ}
    {Ω : Matrix (Fin 2) (Fin 2) ℝ} (β₀ : ℝ) (hZZ : (Z.transpose * Z).PosDef)
    (hΩ : Ω.PosDef) (x y : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    ∑ r : Fin n, (ivRowVec Z Ω β₀ r x).ofLp ⬝ᵥ Ω.mulVec (ivRowVec Z Ω β₀ r y).ofLp =
      x.ofLp ⬝ᵥ (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ).mulVec y.ofLp := by
  let M : Matrix (Fin k) (Fin n) ℝ := (CFC.sqrt (Z.transpose * Z))⁻¹ * Z.transpose
  let b₀ := ivVecB β₀
  let a₀ := ivVecA β₀
  let cS := (Real.sqrt (dotProduct b₀ (Ω.mulVec b₀)))⁻¹
  let cT := (Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀)))⁻¹
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 0
    simp [b₀, ivVecB_zero] at this
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 1
    simp [a₀, ivVecA_one] at this
  have hbΩ_pos : 0 < dotProduct b₀ (Ω.mulVec b₀) := by
    simpa only [star_trivial] using hΩ.dotProduct_mulVec_pos hb₀_ne
  have haΩ_pos : 0 < dotProduct a₀ (Ω⁻¹.mulVec a₀) := by
    simpa only [star_trivial] using hΩ.inv.dotProduct_mulVec_pos ha₀_ne
  have hcS_sq : cS * cS * dotProduct b₀ (Ω.mulVec b₀) = 1 := by
    have hne : Real.sqrt (dotProduct b₀ (Ω.mulVec b₀)) ≠ 0 :=
      (Real.sqrt_pos.mpr hbΩ_pos).ne'
    have hsq : Real.sqrt (dotProduct b₀ (Ω.mulVec b₀)) *
        Real.sqrt (dotProduct b₀ (Ω.mulVec b₀)) = dotProduct b₀ (Ω.mulVec b₀) :=
      Real.mul_self_sqrt hbΩ_pos.le
    calc
      cS * cS * dotProduct b₀ (Ω.mulVec b₀)
          = cS * cS * (Real.sqrt (dotProduct b₀ (Ω.mulVec b₀)) *
              Real.sqrt (dotProduct b₀ (Ω.mulVec b₀))) := by rw [hsq]
      _ = (cS * Real.sqrt (dotProduct b₀ (Ω.mulVec b₀))) *
              (cS * Real.sqrt (dotProduct b₀ (Ω.mulVec b₀))) := by ring
      _ = 1 * 1 := by simp only [cS, inv_mul_cancel₀ hne]
      _ = 1 := one_mul 1
  have hcT_sq : cT * cT * dotProduct a₀ (Ω⁻¹.mulVec a₀) = 1 := by
    have hne : Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀)) ≠ 0 :=
      (Real.sqrt_pos.mpr haΩ_pos).ne'
    have hsq : Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀)) *
        Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀)) = dotProduct a₀ (Ω⁻¹.mulVec a₀) :=
      Real.mul_self_sqrt haΩ_pos.le
    calc
      cT * cT * dotProduct a₀ (Ω⁻¹.mulVec a₀)
          = cT * cT * (Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀)) *
              Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀))) := by rw [hsq]
      _ = (cT * Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀))) *
              (cT * Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀))) := by ring
      _ = 1 * 1 := by simp only [cT, inv_mul_cancel₀ hne]
      _ = 1 := one_mul 1
  have hΩ_unit : IsUnit Ω.det := hΩ.det_pos.ne'.isUnit
  have hΩ_mul : Ω * Ω⁻¹ = 1 := Matrix.mul_nonsing_inv Ω hΩ_unit
  have hΩ_symm : Ω.transpose = Ω := hΩ.isHermitian.eq
  have hΩ_a₀ : Ω.mulVec (Ω⁻¹.mulVec a₀) = a₀ := by
    rw [Matrix.mulVec_mulVec, hΩ_mul, Matrix.one_mulVec]
  have hcross₁ : dotProduct b₀ (Ω.mulVec (Ω⁻¹.mulVec a₀)) = 0 := by
    rw [hΩ_a₀]
    exact ivVecB_dotProduct_ivVecA β₀
  have hcross₂ : dotProduct (Ω⁻¹.mulVec a₀) (Ω.mulVec b₀) = 0 := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩ_symm, hΩ_a₀, dotProduct_comm]
    exact ivVecB_dotProduct_ivVecA β₀
  have hTT : dotProduct (Ω⁻¹.mulVec a₀) (Ω.mulVec (Ω⁻¹.mulVec a₀)) =
      dotProduct a₀ (Ω⁻¹.mulVec a₀) := by
    rw [hΩ_a₀, dotProduct_comm]
  have hterm : ∀ r : Fin n,
      (ivRowVec Z Ω β₀ r x).ofLp ⬝ᵥ Ω.mulVec (ivRowVec Z Ω β₀ r y).ofLp =
        (∑ j : Fin k, x (Sum.inl j) * M j r) * (∑ j : Fin k, y (Sum.inl j) * M j r) +
        (∑ j : Fin k, x (Sum.inr j) * M j r) * (∑ j : Fin k, y (Sum.inr j) * M j r) := by
    intro r
    let αSx := ∑ j : Fin k, x (Sum.inl j) * M j r
    let αSy := ∑ j : Fin k, y (Sum.inl j) * M j r
    let αTx := ∑ j : Fin k, x (Sum.inr j) * M j r
    let αTy := ∑ j : Fin k, y (Sum.inr j) * M j r
    have hx_eq : (ivRowVec Z Ω β₀ r x).ofLp = (cS * αSx) • b₀ + (cT * αTx) • Ω⁻¹.mulVec a₀ :=
      rfl
    have hy_eq : (ivRowVec Z Ω β₀ r y).ofLp = (cS * αSy) • b₀ + (cT * αTy) • Ω⁻¹.mulVec a₀ :=
      rfl
    rw [hx_eq, hy_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_add, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, hcross₁, hcross₂, hTT, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    calc
      (cS * αSx * (cS * αSy * dotProduct b₀ (Ω.mulVec b₀)) +
          cT * αTx * (cS * αSy * 0)) +
          (cS * αSx * (cT * αTy * 0) + cT * αTx * (cT * αTy * dotProduct a₀ (Ω⁻¹.mulVec a₀)))
          = (cS * cS * dotProduct b₀ (Ω.mulVec b₀)) * (αSx * αSy) +
              (cT * cT * dotProduct a₀ (Ω⁻¹.mulVec a₀)) * (αTx * αTy) := by ring
      _ = αSx * αSy + αTx * αTy := by rw [hcS_sq, hcT_sq, one_mul, one_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hMM : M * M.transpose = 1 := whitened_matrix_mul_transpose hZZ
  have hsum_blk : ∀ (u v : Fin k → ℝ),
      ∑ r : Fin n, (∑ j : Fin k, u j * M j r) * (∑ j' : Fin k, v j' * M j' r) =
        ∑ j : Fin k, u j * v j := by
    intro u v
    calc
      ∑ r : Fin n, (∑ j : Fin k, u j * M j r) * (∑ j' : Fin k, v j' * M j' r)
          = ∑ r : Fin n, ∑ j : Fin k, ∑ j' : Fin k, u j * v j' * (M j r * M j' r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j' _ ↦ by ring
      _ = ∑ j : Fin k, ∑ j' : Fin k, u j * v j' * (∑ r : Fin n, M j r * M j' r) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = ∑ j : Fin k, ∑ j' : Fin k, u j * v j' * (1 : Matrix (Fin k) (Fin k) ℝ) j j' := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
            have hent : (∑ r : Fin n, M j r * M j' r) = (M * M.transpose) j j' := by
              simp [Matrix.mul_apply]
            rw [hent, hMM]
      _ = ∑ j : Fin k, u j * v j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Matrix.one_apply]
  rw [hsum_blk (fun j ↦ x (Sum.inl j)) (fun j ↦ y (Sum.inl j)),
    hsum_blk (fun j ↦ x (Sum.inr j)) (fun j ↦ y (Sum.inr j)),
    Matrix.one_mulVec, dotProduct, Fintype.sum_sum_type]

/-! ### AMS06 Lemma 2: Joint Gaussianity and Independence of $(S, T)$ -/

/-- Canonical mean vector of $(S, T)$ under the reduced-form signal $Z\pi a(\beta)'$. -/
def ivStatsMean {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℝ)
    (β β₀ : ℝ) (π : Fin k → ℝ) : EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  WithLp.toLp 2 (Sum.elim
    (ivStatS Z (ivSignalMatrix Z π (ivVecA β)) Ω β₀)
    (ivStatT Z (ivSignalMatrix Z π (ivVecA β)) Ω β₀))

theorem ivStatsMean_def {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℝ)
    (β β₀ : ℝ) (π : Fin k → ℝ) :
    ivStatsMean Z Ω β β₀ π = WithLp.toLp 2 (Sum.elim
      (ivStatS Z (ivSignalMatrix Z π (ivVecA β)) Ω β₀)
      (ivStatT Z (ivSignalMatrix Z π (ivVecA β)) Ω β₀)) := by rfl

/-- Null mean vector of $T$ when $\beta = \beta_0$:
$\mu_T = \sqrt{a_0' \Omega^{-1} a_0}\, (Z'Z)^{1/2} \pi$. -/
def ivStatTNullMean {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℝ)
    (β₀ : ℝ) (π : Fin k → ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (Real.sqrt (dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀))) •
    (CFC.sqrt (Z.transpose * Z)).mulVec π)

theorem ivStatTNullMean_def {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : ℝ) (π : Fin k → ℝ) :
    ivStatTNullMean Z Ω β₀ π = WithLp.toLp 2
      (Real.sqrt (dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀))) •
        (CFC.sqrt (Z.transpose * Z)).mulVec π) := by rfl

/-- Squared norm of the null mean vector $\mu_T$ equals $(a_0' \Omega^{-1} a_0) \lambda$. -/
theorem norm_sq_ivStatTNullMean {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ}
    {Ω : Matrix (Fin 2) (Fin 2) ℝ} (β₀ : ℝ) (π : Fin k → ℝ) (hΩ : Ω.PosDef) :
    ‖ivStatTNullMean Z Ω β₀ π‖ ^ 2 =
      dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀)) * ivConcentrationParam Z π := by
  have ha0 : ivVecA β₀ ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 1
    simp [ivVecA_one] at this
  have hpos : (0 : ℝ) ≤ dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀)) :=
    (by simpa only [star_trivial] using hΩ.inv.dotProduct_mulVec_pos ha0 : (0 : ℝ) < _).le
  rw [ivStatTNullMean_def, EuclideanSpace.norm_sq_eq, ivConcentrationParam_eq_norm_sq_sqrt]
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hsum : ∑ i : Fin k, (Real.sqrt (dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀))) *
        (CFC.sqrt (Z.transpose * Z)).mulVec π i) ^ 2 =
      Real.sqrt (dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀))) ^ 2 *
        dotProduct ((CFC.sqrt (Z.transpose * Z)).mulVec π)
          ((CFC.sqrt (Z.transpose * Z)).mulVec π) := by
    conv_rhs => arg 2; rw [dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, Real.sq_sqrt hpos]

/-- Under $H_0 : \beta = \beta_0$, the joint mean `ivStatsMean Z Ω β₀ β₀ π` vanishes on the
$S$-block and equals `ivStatTNullMean` on the $T$-block. -/
theorem ivStatsMean_null {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ}
    {Ω : Matrix (Fin 2) (Fin 2) ℝ} (β₀ : ℝ) (π : Fin k → ℝ)
    (hZZ : (Z.transpose * Z).PosDef) (hΩ : Ω.PosDef) :
    ivStatsMean Z Ω β₀ β₀ π =
      WithLp.toLp 2 (Sum.elim (0 : Fin k → ℝ) (ivStatTNullMean Z Ω β₀ π).ofLp) := by
  have hS0 : ivStatS Z 0 Ω β₀ = 0 := by
    ext i
    simp [ivStatS_def]
  have hS : ivStatS Z (ivSignalMatrix Z π (ivVecA β₀)) Ω β₀ = 0 := by
    simpa only [add_zero, hS0] using ivStatS_reducedForm_null Z 0 Ω β₀ π
  have hT : ivStatT Z (ivSignalMatrix Z π (ivVecA β₀)) Ω β₀ =
      (ivStatTNullMean Z Ω β₀ π).ofLp := by
    have h := ivStatT_reducedForm_null (0 : Matrix (Fin n) (Fin 2) ℝ) β₀ π hZZ hΩ
    have h0 : ivStatT Z 0 Ω β₀ = 0 := by
      ext i
      simp [ivStatT_def]
    simpa only [add_zero, h0, ivStatTNullMean_def, WithLp.ofLp_toLp] using h
  rw [ivStatsMean_def, hS, hT]

/-- **AMS06 Lemma 2 (Joint Gaussianity)**: when the rows of $V$ are independent
$\mathcal{N}(0, \Omega)$ with $(Z'Z) \succ 0$ and $\Omega \succ 0$, $(S, T)$ has multivariate
Gaussian law $\mathcal{N}(\mu_{ST}, I_{2k})$. -/
theorem hasLaw_ivStats_joint {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} {Ω : Matrix (Fin 2) (Fin 2) ℝ}
    {β β₀ : ℝ} {π : Fin k → ℝ} {V : Ωp → Matrix (Fin n) (Fin 2) ℝ}
    (hZZ : (Z.transpose * Z).PosDef) (hΩ : Ω.PosDef)
    (hV_indep : iIndepFun (fun r ω ↦ WithLp.toLp 2 (V ω r)) P)
    (hV_law : ∀ r : Fin n, HasLaw (fun ω ↦ WithLp.toLp 2 (V ω r))
      (ProbabilityTheory.multivariateGaussian 0 Ω) P) :
    let Y : Ωp → Matrix (Fin n) (Fin 2) ℝ := fun ω ↦ ivSignalMatrix Z π (ivVecA β) + V ω
    HasLaw (fun ω ↦ WithLp.toLp 2 (Sum.elim (ivStatS Z (Y ω) Ω β₀) (ivStatT Z (Y ω) Ω β₀)))
      (ProbabilityTheory.multivariateGaussian (ivStatsMean Z Ω β β₀ π) 1) P := by
  intro Y
  let Vfn : Ωp → Fin n → EuclideanSpace ℝ (Fin 2) := fun ω r ↦ WithLp.toLp 2 (V ω r)
  let ST₀ : Ωp → EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
    fun ω ↦ ∑ r : Fin n, ivRowLinMap Z Ω β₀ r (Vfn ω r)
  let μ_ST : EuclideanSpace ℝ (Fin k ⊕ Fin k) := ivStatsMean Z Ω β β₀ π
  let ST : Ωp → EuclideanSpace ℝ (Fin k ⊕ Fin k) := fun ω ↦ μ_ST + ST₀ ω
  have hST_eq : (fun ω ↦ WithLp.toLp 2 (Sum.elim (ivStatS Z (Y ω) Ω β₀)
      (ivStatT Z (Y ω) Ω β₀))) = ST := by
    ext ω x
    exact congr_fun (congrArg WithLp.ofLp (ivStats_eq_add_sum_ivRowLinMap Z Ω β β₀ π (V ω))) x
  have hV_gauss : ∀ r : Fin n, HasGaussianLaw (fun ω ↦ Vfn ω r) P :=
    fun r ↦ (hV_law r).hasGaussianLaw
  have hVfn_gauss : HasGaussianLaw Vfn P := hV_indep.hasGaussianLaw hV_gauss
  have hterm_gauss : ∀ r : Fin n, HasGaussianLaw (fun ω ↦ ivRowLinMap Z Ω β₀ r (Vfn ω r)) P :=
    fun r ↦ (hV_gauss r).map_fun (ivRowLinMap Z Ω β₀ r)
  have hL_tot : HasGaussianLaw (fun ω ↦ fun r : Fin n ↦ ivRowLinMap Z Ω β₀ r (Vfn ω r)) P :=
    hVfn_gauss.map_fun (ContinuousLinearMap.pi fun r ↦
      (ivRowLinMap Z Ω β₀ r).comp (ContinuousLinearMap.proj r))
  have hST₀_gauss : HasGaussianLaw ST₀ P := HasGaussianLaw.fun_sum hL_tot
  have hST₀_isG : IsGaussian (P.map ST₀) := hST₀_gauss.isGaussian_map
  have hST₀_meas : AEMeasurable ST₀ P := hST₀_gauss.aemeasurable
  have hST_meas : AEMeasurable ST P :=
    (continuous_const_add μ_ST).measurable.aemeasurable.comp_aemeasurable hST₀_meas
  have hmap_ST : P.map ST = (P.map ST₀).map (fun x ↦ μ_ST + x) :=
    (AEMeasurable.map_map_of_aemeasurable
      (continuous_const_add μ_ST).measurable.aemeasurable hST₀_meas).symm
  have hST_isG : IsGaussian (P.map ST) := by
    rw [hmap_ST]
    infer_instance
  have hP_prob : IsProbabilityMeasure P := hVfn_gauss.isProbabilityMeasure
  have hV_zero : ∀ r : Fin n, ∫ ω, Vfn ω r ∂P = 0 := fun r ↦
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian (hV_law r)
  have hV_int : ∀ r : Fin n, Integrable (fun ω ↦ Vfn ω r) P :=
    fun r ↦ (hV_gauss r).integrable
  have hterm_int : ∀ r ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ ivRowLinMap Z Ω β₀ r (Vfn ω r)) P :=
    fun r _ ↦ (hterm_gauss r).integrable
  have hST₀_int_zero : ∫ ω, ST₀ ω ∂P = 0 := by
    calc
      ∫ ω, ST₀ ω ∂P = ∑ r : Fin n, ∫ ω, ivRowLinMap Z Ω β₀ r (Vfn ω r) ∂P :=
        integral_finsetSum Finset.univ hterm_int
      _ = ∑ r : Fin n, ivRowLinMap Z Ω β₀ r (∫ ω, Vfn ω r ∂P) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact (ivRowLinMap Z Ω β₀ r).integral_comp_comm (hV_int r)
      _ = 0 := by simp [hV_zero]
  have hST_mean : (P.map ST)[id] = (ProbabilityTheory.multivariateGaussian μ_ST 1)[id] := by
    rw [ProbabilityTheory.integral_id_multivariateGaussian']
    have hid : (P.map ST)[id] = ∫ ω, ST ω ∂P := by
      rw [integral_map hST_meas aestronglyMeasurable_id]
      rfl
    have hST₀_int : Integrable ST₀ P := hST₀_gauss.integrable
    calc
      (P.map ST)[id] = ∫ ω, (μ_ST + ST₀ ω) ∂P := hid
      _ = ∫ ω, μ_ST ∂P + ∫ ω, ST₀ ω ∂P := integral_add (integrable_const μ_ST) hST₀_int
      _ = μ_ST + 0 := by simp [hST₀_int_zero]
      _ = μ_ST := add_zero μ_ST
  have hST_cov : covarianceBilin (P.map ST) =
      covarianceBilin (ProbabilityTheory.multivariateGaussian μ_ST 1) := by
    rw [hmap_ST, covarianceBilin_map_const_add]
    ext x y
    have hST₀_law : HasLaw ST₀ (P.map ST₀) P := { aemeasurable := hST₀_meas, map_eq := rfl }
    have hmem_ST₀ : MemLp id 2 (P.map ST₀) := IsGaussian.memLp_id _ 2 (by norm_num)
    have hcomp_cov :
        covarianceBilin (P.map ST₀) x y =
          cov[fun ω ↦ ⟪x, ST₀ ω⟫, fun ω ↦ ⟪y, ST₀ ω⟫; P] := by
      rw [covarianceBilin_apply_eq_cov hmem_ST₀]
      exact (hST₀_law.covariance_fun_comp
        (continuous_inner.comp (continuous_const.prodMk continuous_id)).aemeasurable
        (continuous_inner.comp (continuous_const.prodMk continuous_id)).aemeasurable).symm
    rw [hcomp_cov]
    have hx_sum : (fun ω ↦ ⟪x, ST₀ ω⟫) =
        fun ω ↦ ∑ r : Fin n, ⟪ivRowVec Z Ω β₀ r x, Vfn ω r⟫ := by
      ext ω
      simp only [ST₀, inner_sum, inner_ivRowLinMap_eq]
    have hy_sum : (fun ω ↦ ⟪y, ST₀ ω⟫) =
        fun ω ↦ ∑ r : Fin n, ⟪ivRowVec Z Ω β₀ r y, Vfn ω r⟫ := by
      ext ω
      simp only [ST₀, inner_sum, inner_ivRowLinMap_eq]
    have hmem_x : ∀ r : Fin n, MemLp (fun ω ↦ ⟪ivRowVec Z Ω β₀ r x, Vfn ω r⟫) 2 P := fun r ↦
      ((hV_gauss r).map_fun (innerSL ℝ (ivRowVec Z Ω β₀ r x))).memLp_two
    have hmem_y : ∀ r : Fin n, MemLp (fun ω ↦ ⟪ivRowVec Z Ω β₀ r y, Vfn ω r⟫) 2 P := fun r ↦
      ((hV_gauss r).map_fun (innerSL ℝ (ivRowVec Z Ω β₀ r y))).memLp_two
    rw [hx_sum, hy_sum, covariance_fun_sum_fun_sum hmem_x hmem_y]
    have hdiag : ∀ r s : Fin n, r ≠ s →
        cov[fun ω ↦ ⟪ivRowVec Z Ω β₀ r x, Vfn ω r⟫,
            fun ω ↦ ⟪ivRowVec Z Ω β₀ s y, Vfn ω s⟫; P] = 0 := fun r s hrs ↦ by
      have hind : IndepFun (fun ω ↦ ⟪ivRowVec Z Ω β₀ r x, Vfn ω r⟫)
          (fun ω ↦ ⟪ivRowVec Z Ω β₀ s y, Vfn ω s⟫) P :=
        (hV_indep.indepFun hrs).comp
          (continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable
          (continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable
      exact hind.covariance_eq_zero (hmem_x r) (hmem_y s)
    have hcollapse :
        ∑ r : Fin n, ∑ s : Fin n,
            cov[fun ω ↦ ⟪ivRowVec Z Ω β₀ r x, Vfn ω r⟫,
                fun ω ↦ ⟪ivRowVec Z Ω β₀ s y, Vfn ω s⟫; P] =
          ∑ r : Fin n,
            cov[fun ω ↦ ⟪ivRowVec Z Ω β₀ r x, Vfn ω r⟫,
                fun ω ↦ ⟪ivRowVec Z Ω β₀ r y, Vfn ω r⟫; P] := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single r (fun s _ hsr ↦ hdiag r s hsr.symm)
        (fun hmem ↦ (hmem (Finset.mem_univ r)).elim)]
    rw [hcollapse]
    have heach : ∀ r : Fin n,
        cov[fun ω ↦ ⟪ivRowVec Z Ω β₀ r x, Vfn ω r⟫,
            fun ω ↦ ⟪ivRowVec Z Ω β₀ r y, Vfn ω r⟫; P] =
          (ivRowVec Z Ω β₀ r x).ofLp ⬝ᵥ Ω.mulVec (ivRowVec Z Ω β₀ r y).ofLp := fun r ↦ by
      rw [(hV_law r).covariance_fun_comp
        (f := fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪ivRowVec Z Ω β₀ r x, v⟫)
        (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪ivRowVec Z Ω β₀ r y, v⟫)
        (continuous_inner.comp (continuous_const.prodMk continuous_id)).aemeasurable
        (continuous_inner.comp (continuous_const.prodMk continuous_id)).aemeasurable,
        ← covarianceBilin_apply_eq_cov (IsGaussian.memLp_id _ 2 (by norm_num)),
        covarianceBilin_multivariateGaussian hΩ.posSemidef]
    simp_rw [heach]
    rw [ivRowVec_dotProduct_sum β₀ hZZ hΩ x y,
      covarianceBilin_multivariateGaussian (Matrix.PosSemidef.one)]
  have hlaw_ST : HasLaw ST (ProbabilityTheory.multivariateGaussian μ_ST 1) P :=
    { aemeasurable := hST_meas
      map_eq := IsGaussian.ext hST_mean hST_cov }
  simpa only [hST_eq] using hlaw_ST

/-- **AMS06 Lemma 2 (Independence)**: under the Gaussian error assumptions with $(Z'Z) \succ 0$
and $\Omega \succ 0$, $S$ and $T$ are independent for all $(\beta, \pi)$. -/
theorem indepFun_ivStatS_ivStatT {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} {Ω : Matrix (Fin 2) (Fin 2) ℝ}
    {β β₀ : ℝ} {π : Fin k → ℝ} {V : Ωp → Matrix (Fin n) (Fin 2) ℝ}
    (hZZ : (Z.transpose * Z).PosDef) (hΩ : Ω.PosDef)
    (hV_indep : iIndepFun (fun r ω ↦ WithLp.toLp 2 (V ω r)) P)
    (hV_law : ∀ r : Fin n, HasLaw (fun ω ↦ WithLp.toLp 2 (V ω r))
      (ProbabilityTheory.multivariateGaussian 0 Ω) P) :
    let Y : Ωp → Matrix (Fin n) (Fin 2) ℝ := fun ω ↦ ivSignalMatrix Z π (ivVecA β) + V ω
    IndepFun (fun ω ↦ ivStatS Z (Y ω) Ω β₀) (fun ω ↦ ivStatT Z (Y ω) Ω β₀) P := by
  intro Y
  have hjoint := hasLaw_ivStats_joint (β := β) (β₀ := β₀) (π := π) hZZ hΩ hV_indep hV_law
  have hblk : (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ).submatrix Sum.inl Sum.inr = 0 := by
    ext i j
    simp
  have hind := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
    (ivStatsMean Z Ω β β₀ π) (S := (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ))
    Matrix.PosSemidef.one).mpr hblk
  let μ := ProbabilityTheory.multivariateGaussian (ivStatsMean Z Ω β β₀ π) 1
  let fst : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ (EuclideanSpace.sumEquivProd x).1
  let snd : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ (EuclideanSpace.sumEquivProd x).2
  have hfst : Measurable fst :=
    continuous_fst.measurable.comp EuclideanSpace.sumEquivProd.continuous.measurable
  have hsnd : Measurable snd :=
    continuous_snd.measurable.comp EuclideanSpace.sumEquivProd.continuous.measurable
  have hprod_law : HasLaw (fun x ↦ (fst x, snd x)) ((μ.map fst).prod (μ.map snd)) μ :=
    (indepFun_iff_hasLaw_prodMk_prod ⟨hfst.aemeasurable, rfl⟩ ⟨hsnd.aemeasurable, rfl⟩).mp hind
  let ST : Ωp → EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
    fun ω ↦ WithLp.toLp 2 (Sum.elim (ivStatS Z (Y ω) Ω β₀) (ivStatT Z (Y ω) Ω β₀))
  have hST_prod : HasLaw (fun ω ↦ (fst (ST ω), snd (ST ω))) ((μ.map fst).prod (μ.map snd)) P :=
    HasLaw.fun_comp hprod_law hjoint
  have hST_fst : HasLaw (fun ω ↦ fst (ST ω)) (μ.map fst) P :=
    HasLaw.fun_comp ⟨hfst.aemeasurable, rfl⟩ hjoint
  have hST_snd : HasLaw (fun ω ↦ snd (ST ω)) (μ.map snd) P :=
    HasLaw.fun_comp ⟨hsnd.aemeasurable, rfl⟩ hjoint
  have hP_prob : IsProbabilityMeasure P := hjoint.hasGaussianLaw.isProbabilityMeasure
  have hST_ind : IndepFun (fun ω ↦ fst (ST ω)) (fun ω ↦ snd (ST ω)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hST_fst hST_snd).mpr hST_prod
  have hS_eq : (fun ω ↦ ivStatS Z (Y ω) Ω β₀) = fun ω ↦ (fst (ST ω)).ofLp := by
    ext ω j; rfl
  have hT_eq : (fun ω ↦ ivStatT Z (Y ω) Ω β₀) = fun ω ↦ (snd (ST ω)).ofLp := by
    ext ω j; rfl
  rw [hS_eq, hT_eq]
  exact hST_ind.comp (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable
    (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable

/-- Under $H_0 : \beta = \beta_0$, $S$ has standard multivariate Gaussian distribution
$\mathcal{N}(0, I_k)$. -/
theorem hasLaw_ivStatS_null {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} {Ω : Matrix (Fin 2) (Fin 2) ℝ}
    {β₀ : ℝ} {π : Fin k → ℝ} {V : Ωp → Matrix (Fin n) (Fin 2) ℝ}
    (hZZ : (Z.transpose * Z).PosDef) (hΩ : Ω.PosDef)
    (hV_indep : iIndepFun (fun r ω ↦ WithLp.toLp 2 (V ω r)) P)
    (hV_law : ∀ r : Fin n, HasLaw (fun ω ↦ WithLp.toLp 2 (V ω r))
      (ProbabilityTheory.multivariateGaussian 0 Ω) P) :
    let Y : Ωp → Matrix (Fin n) (Fin 2) ℝ := fun ω ↦ ivSignalMatrix Z π (ivVecA β₀) + V ω
    HasLaw (fun ω ↦ WithLp.toLp 2 (ivStatS Z (Y ω) Ω β₀))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))) P := by
  intro Y
  have hjoint := hasLaw_ivStats_joint (β := β₀) (β₀ := β₀) (π := π) hZZ hΩ hV_indep hV_law
  have hmap := TauCeti.Probability.map_comp_multivariateGaussian
    (ivStatsMean Z Ω β₀ β₀ π) (S := (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ))
    Matrix.PosSemidef.one (Sum.inl : Fin k → Fin k ⊕ Fin k)
  have hmean : (WithLp.toLp 2 fun j : Fin k ↦ (ivStatsMean Z Ω β₀ β₀ π) (Sum.inl j)) = 0 := by
    ext j
    rw [ivStatsMean_null β₀ π hZZ hΩ]
    simp
  have hsub : (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ).submatrix Sum.inl Sum.inl = 1 := by
    ext i j
    simp [Matrix.one_apply]
  rw [hmean, hsub, ProbabilityTheory.multivariateGaussian_zero_one] at hmap
  let fproj : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ WithLp.toLp 2 fun j : Fin k ↦ x (Sum.inl j)
  have hf_meas : Measurable fproj :=
    (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ (PiLp.continuous_apply 2 _ (Sum.inl j)).measurable)
  have hcomp : HasLaw (fun ω ↦ fproj (WithLp.toLp 2
      (Sum.elim (ivStatS Z (Y ω) Ω β₀) (ivStatT Z (Y ω) Ω β₀))))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))) P :=
    HasLaw.fun_comp ⟨hf_meas.aemeasurable, hmap⟩ hjoint
  have hfun : (fun ω ↦ WithLp.toLp 2 (ivStatS Z (Y ω) Ω β₀)) = fun ω ↦
      fproj (WithLp.toLp 2
        (Sum.elim (ivStatS Z (Y ω) Ω β₀) (ivStatT Z (Y ω) Ω β₀))) := by
    ext ω j; rfl
  rwa [hfun]

/-- Under $H_0 : \beta = \beta_0$, $T$ has multivariate Gaussian distribution
$\mathcal{N}(\mu_T, I_k)$ where $\mu_T = \sqrt{a_0' \Omega^{-1} a_0}\, (Z'Z)^{1/2} \pi$. -/
theorem hasLaw_ivStatT_null {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} {Ω : Matrix (Fin 2) (Fin 2) ℝ}
    {β₀ : ℝ} {π : Fin k → ℝ} {V : Ωp → Matrix (Fin n) (Fin 2) ℝ}
    (hZZ : (Z.transpose * Z).PosDef) (hΩ : Ω.PosDef)
    (hV_indep : iIndepFun (fun r ω ↦ WithLp.toLp 2 (V ω r)) P)
    (hV_law : ∀ r : Fin n, HasLaw (fun ω ↦ WithLp.toLp 2 (V ω r))
      (ProbabilityTheory.multivariateGaussian 0 Ω) P) :
    let Y : Ωp → Matrix (Fin n) (Fin 2) ℝ := fun ω ↦ ivSignalMatrix Z π (ivVecA β₀) + V ω
    HasLaw (fun ω ↦ WithLp.toLp 2 (ivStatT Z (Y ω) Ω β₀))
      (ProbabilityTheory.multivariateGaussian (ivStatTNullMean Z Ω β₀ π) 1) P := by
  intro Y
  have hjoint := hasLaw_ivStats_joint (β := β₀) (β₀ := β₀) (π := π) hZZ hΩ hV_indep hV_law
  have hmap := TauCeti.Probability.map_comp_multivariateGaussian
    (ivStatsMean Z Ω β₀ β₀ π) (S := (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ))
    Matrix.PosSemidef.one (Sum.inr : Fin k → Fin k ⊕ Fin k)
  have hmean : (WithLp.toLp 2 fun j : Fin k ↦ (ivStatsMean Z Ω β₀ β₀ π) (Sum.inr j)) =
      ivStatTNullMean Z Ω β₀ π := by
    ext j
    rw [ivStatsMean_null β₀ π hZZ hΩ]
    rfl
  have hsub : (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ).submatrix Sum.inr Sum.inr = 1 := by
    ext i j
    simp [Matrix.one_apply]
  rw [hmean, hsub] at hmap
  let fproj : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ WithLp.toLp 2 fun j : Fin k ↦ x (Sum.inr j)
  have hf_meas : Measurable fproj :=
    (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ (PiLp.continuous_apply 2 _ (Sum.inr j)).measurable)
  have hcomp := HasLaw.fun_comp ⟨hf_meas.aemeasurable, hmap⟩ hjoint
  have hfun : (fun ω ↦ WithLp.toLp 2 (ivStatT Z (Y ω) Ω β₀)) = fun ω ↦
      fproj (WithLp.toLp 2
        (Sum.elim (ivStatS Z (Y ω) Ω β₀) (ivStatT Z (Y ω) Ω β₀))) := by
    ext ω j; rfl
  rwa [hfun]

/-- Under $H_0 : \beta = \beta_0$, the pair $(S, T)$ has the product law
$\mathcal{N}(0, I_k) \otimes \mathcal{N}(\mu_T, I_k)$. -/
theorem hasLaw_ivStats_prod_null {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} {Ω : Matrix (Fin 2) (Fin 2) ℝ}
    {β₀ : ℝ} {π : Fin k → ℝ} {V : Ωp → Matrix (Fin n) (Fin 2) ℝ}
    (hZZ : (Z.transpose * Z).PosDef) (hΩ : Ω.PosDef)
    (hV_indep : iIndepFun (fun r ω ↦ WithLp.toLp 2 (V ω r)) P)
    (hV_law : ∀ r : Fin n, HasLaw (fun ω ↦ WithLp.toLp 2 (V ω r))
      (ProbabilityTheory.multivariateGaussian 0 Ω) P) :
    let Y : Ωp → Matrix (Fin n) (Fin 2) ℝ := fun ω ↦ ivSignalMatrix Z π (ivVecA β₀) + V ω
    HasLaw (fun ω ↦ (WithLp.toLp 2 (ivStatS Z (Y ω) Ω β₀), WithLp.toLp 2 (ivStatT Z (Y ω) Ω β₀)))
      ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))).prod
        (ProbabilityTheory.multivariateGaussian (ivStatTNullMean Z Ω β₀ π) 1)) P := by
  intro Y
  have hS := hasLaw_ivStatS_null (β₀ := β₀) (π := π) hZZ hΩ hV_indep hV_law
  have hT := hasLaw_ivStatT_null (β₀ := β₀) (π := π) hZZ hΩ hV_indep hV_law
  have hind := indepFun_ivStatS_ivStatT (β := β₀) (β₀ := β₀) (π := π) hZZ hΩ hV_indep hV_law
  have hind_lp : IndepFun (fun ω ↦ WithLp.toLp 2 (ivStatS Z (Y ω) Ω β₀))
      (fun ω ↦ WithLp.toLp 2 (ivStatT Z (Y ω) Ω β₀)) P :=
    hind.comp (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable
      (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable
  have hP_prob : IsProbabilityMeasure P := hS.hasGaussianLaw.isProbabilityMeasure
  exact (indepFun_iff_hasLaw_prodMk_prod hS hT).mp hind_lp

/-! ### AMS06 Theorem 1: $\chi^2$, Noncentral $\chi^2$, and Wishart Laws -/

/-- Under $H_0 : \beta = \beta_0$, $Q_S = S'S \sim \chi^2(k)$. -/
theorem hasLaw_ivQS_null {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} {Ω : Matrix (Fin 2) (Fin 2) ℝ}
    {β₀ : ℝ} {π : Fin k → ℝ} {V : Ωp → Matrix (Fin n) (Fin 2) ℝ}
    (hZZ : (Z.transpose * Z).PosDef) (hΩ : Ω.PosDef)
    (hV_indep : iIndepFun (fun r ω ↦ WithLp.toLp 2 (V ω r)) P)
    (hV_law : ∀ r : Fin n, HasLaw (fun ω ↦ WithLp.toLp 2 (V ω r))
      (ProbabilityTheory.multivariateGaussian 0 Ω) P) :
    let Y : Ωp → Matrix (Fin n) (Fin 2) ℝ := fun ω ↦ ivSignalMatrix Z π (ivVecA β₀) + V ω
    HasLaw (fun ω ↦ ivQS (ivStatS Z (Y ω) Ω β₀))
      (TauCeti.Probability.chiSquaredMeasure k) P := by
  intro Y
  have hS := hasLaw_ivStatS_null (β₀ := β₀) (π := π) hZZ hΩ hV_indep hV_law
  rw [← ProbabilityTheory.multivariateGaussian_zero_one] at hS
  have hnc := hS.norm_sq_multivariateGaussian
  have hnorm : (fun ω ↦ ‖WithLp.toLp 2 (ivStatS Z (Y ω) Ω β₀)‖ ^ 2) =
      fun ω ↦ ivQS (ivStatS Z (Y ω) Ω β₀) := by
    ext ω
    rw [EuclideanSpace.norm_sq_eq, ivQS_def, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  rw [hnorm, Fintype.card_fin, nnNorm_zero, zero_pow two_ne_zero,
    TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality] at hnc
  exact hnc

/-- Under $H_0 : \beta = \beta_0$, $Q_T = T'T \sim \chi^2(k, \lVert \mu_T \rVert^2)$. -/
theorem hasLaw_ivQT_null {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} {Ω : Matrix (Fin 2) (Fin 2) ℝ}
    {β₀ : ℝ} {π : Fin k → ℝ} {V : Ωp → Matrix (Fin n) (Fin 2) ℝ}
    (hZZ : (Z.transpose * Z).PosDef) (hΩ : Ω.PosDef)
    (hV_indep : iIndepFun (fun r ω ↦ WithLp.toLp 2 (V ω r)) P)
    (hV_law : ∀ r : Fin n, HasLaw (fun ω ↦ WithLp.toLp 2 (V ω r))
      (ProbabilityTheory.multivariateGaussian 0 Ω) P) :
    let Y : Ωp → Matrix (Fin n) (Fin 2) ℝ := fun ω ↦ ivSignalMatrix Z π (ivVecA β₀) + V ω
    HasLaw (fun ω ↦ ivQT (ivStatT Z (Y ω) Ω β₀))
      (TauCeti.Probability.noncentralChiSquaredMeasure k
        (‖ivStatTNullMean Z Ω β₀ π‖₊ ^ 2)) P := by
  intro Y
  have hT := hasLaw_ivStatT_null (β₀ := β₀) (π := π) hZZ hΩ hV_indep hV_law
  have hnc := hT.norm_sq_multivariateGaussian
  have hnorm : (fun ω ↦ ‖WithLp.toLp 2 (ivStatT Z (Y ω) Ω β₀)‖ ^ 2) =
      fun ω ↦ ivQT (ivStatT Z (Y ω) Ω β₀) := by
    ext ω
    rw [EuclideanSpace.norm_sq_eq, ivQT_def, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  rw [hnorm, Fintype.card_fin] at hnc
  exact hnc

/-- **AMS06 Theorem 1 (Central Wishart case $\pi = 0$)**: under $H_0 : \beta = \beta_0$ and
$\pi = 0$, the Gram matrix `wishartGram` of the $(S_r, T_r)$ rows (whose matrix entries are
`ivMatrixQ S T` by `coe_wishartGram_ivMatrixQ`) has central Wishart distribution
`TauCeti.Probability.wishartGramMeasure k 1`. -/
theorem hasLaw_wishartGram_ivStats_null_zero {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} {Ω : Matrix (Fin 2) (Fin 2) ℝ}
    {β₀ : ℝ} {V : Ωp → Matrix (Fin n) (Fin 2) ℝ}
    (hZZ : (Z.transpose * Z).PosDef) (hΩ : Ω.PosDef)
    (hV_indep : iIndepFun (fun r ω ↦ WithLp.toLp 2 (V ω r)) P)
    (hV_law : ∀ r : Fin n, HasLaw (fun ω ↦ WithLp.toLp 2 (V ω r))
      (ProbabilityTheory.multivariateGaussian 0 Ω) P) :
    let Y : Ωp → Matrix (Fin n) (Fin 2) ℝ := fun ω ↦ ivSignalMatrix Z 0 (ivVecA β₀) + V ω
    HasLaw (fun ω ↦ TauCeti.Probability.wishartGram
        (fun r : Fin k ↦ WithLp.toLp 2 ![ivStatS Z (Y ω) Ω β₀ r, ivStatT Z (Y ω) Ω β₀ r]))
      (TauCeti.Probability.wishartGramMeasure k 1) P := by
  intro Y
  have hjoint := hasLaw_ivStats_joint (β := β₀) (β₀ := β₀) (π := 0) hZZ hΩ hV_indep hV_law
  let ST : Ωp → EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
    fun ω ↦ WithLp.toLp 2 (Sum.elim (ivStatS Z (Y ω) Ω β₀) (ivStatT Z (Y ω) Ω β₀))
  let X : Fin k → Ωp → EuclideanSpace ℝ (Fin 2) :=
    fun r ω ↦ WithLp.toLp 2 ![ivStatS Z (Y ω) Ω β₀ r, ivStatT Z (Y ω) Ω β₀ r]
  have hmean0 : ivStatsMean Z Ω β₀ β₀ 0 = 0 := by
    rw [ivStatsMean_null β₀ 0 hZZ hΩ]
    ext x
    rcases x with j | j <;> simp [ivStatTNullMean_def]
  have hjoint0 : HasLaw ST (ProbabilityTheory.multivariateGaussian 0 1) P := by
    simpa only [hmean0] using hjoint
  have hX_law : ∀ r : Fin k, HasLaw (X r) (ProbabilityTheory.multivariateGaussian 0 1) P := by
    intro r
    let f : Fin 2 → Fin k ⊕ Fin k := fun i ↦ if i = 0 then Sum.inl r else Sum.inr r
    have hmap := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin k ⊕ Fin k))
      (S := (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)) Matrix.PosSemidef.one f
    have hsub : (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ).submatrix f f = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f]
    have h0 : (WithLp.toLp 2 fun i : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin k ⊕ Fin k)) (f i)) = 0 := by
      ext i; simp
    rw [h0, hsub] at hmap
    have hf_meas : Measurable (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
        WithLp.toLp 2 fun i : Fin 2 ↦ x (f i)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ (PiLp.continuous_apply 2 _ (f i)).measurable)
    have hcomp := HasLaw.fun_comp ⟨hf_meas.aemeasurable, hmap⟩ hjoint0
    have hfun : (fun ω ↦ WithLp.toLp 2 fun i : Fin 2 ↦ ST ω (f i)) = X r := by
      ext ω i
      fin_cases i <;> rfl
    simpa only [hfun] using hcomp
  let Lrow : EuclideanSpace ℝ (Fin k ⊕ Fin k) →L[ℝ] Fin k → EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.pi fun r ↦ LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![x (Sum.inl r), x (Sum.inr r)]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  have hX_gauss : HasGaussianLaw (fun ω r ↦ X r ω) P := by
    have hL : (fun ω r ↦ X r ω) = fun ω ↦ Lrow (ST ω) := by
      ext ω r i
      fin_cases i <;> rfl
    rw [hL]
    exact hjoint0.hasGaussianLaw.map_fun Lrow
  have hX_indep : iIndepFun X P := by
    refine hX_gauss.iIndepFun_of_covariance_inner fun r₁ r₂ hr x y ↦ ?_
    let ux : EuclideanSpace ℝ (Fin k ⊕ Fin k) := WithLp.toLp 2 (Sum.elim
      (fun j ↦ if j = r₁ then x 0 else 0) (fun j ↦ if j = r₁ then x 1 else 0))
    let uy : EuclideanSpace ℝ (Fin k ⊕ Fin k) := WithLp.toLp 2 (Sum.elim
      (fun j ↦ if j = r₂ then y 0 else 0) (fun j ↦ if j = r₂ then y 1 else 0))
    have hix : (fun ω ↦ ⟪x, X r₁ ω⟫) = fun ω ↦ ⟪ux, ST ω⟫ := by
      ext ω
      simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, X, ST, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, ux]
      have hsum1 : (∑ j : Fin k, ivStatS Z (Y ω) Ω β₀ j * (if j = r₁ then x 0 else 0)) =
          ivStatS Z (Y ω) Ω β₀ r₁ * x 0 := by
        rw [Finset.sum_eq_single r₁ (fun j _ hj ↦ by simp [hj])
          (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
        simp
      have hsum2 : (∑ j : Fin k, ivStatT Z (Y ω) Ω β₀ j * (if j = r₁ then x 1 else 0)) =
          ivStatT Z (Y ω) Ω β₀ r₁ * x 1 := by
        rw [Finset.sum_eq_single r₁ (fun j _ hj ↦ by simp [hj])
          (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
        simp
      simp only [hsum1, hsum2]
    have hiy : (fun ω ↦ ⟪y, X r₂ ω⟫) = fun ω ↦ ⟪uy, ST ω⟫ := by
      ext ω
      simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, X, ST, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, uy]
      have hsum1 : (∑ j : Fin k, ivStatS Z (Y ω) Ω β₀ j * (if j = r₂ then y 0 else 0)) =
          ivStatS Z (Y ω) Ω β₀ r₂ * y 0 := by
        rw [Finset.sum_eq_single r₂ (fun j _ hj ↦ by simp [hj])
          (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
        simp
      have hsum2 : (∑ j : Fin k, ivStatT Z (Y ω) Ω β₀ j * (if j = r₂ then y 1 else 0)) =
          ivStatT Z (Y ω) Ω β₀ r₂ * y 1 := by
        rw [Finset.sum_eq_single r₂ (fun j _ hj ↦ by simp [hj])
          (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
        simp
      simp only [hsum1, hsum2]
    rw [hix, hiy, hjoint0.covariance_fun_comp
      (f := fun z : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ ⟪ux, z⟫)
      (g := fun z : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ ⟪uy, z⟫)
      (continuous_inner.comp (continuous_const.prodMk continuous_id)).aemeasurable
      (continuous_inner.comp (continuous_const.prodMk continuous_id)).aemeasurable,
      ← covarianceBilin_apply_eq_cov (IsGaussian.memLp_id _ 2 (by norm_num)),
      covarianceBilin_multivariateGaussian Matrix.PosSemidef.one]
    simp only [Matrix.one_mulVec, dotProduct, Fintype.sum_sum_type, ux, uy,
      Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ j : Fin k, (if j = r₁ then x 0 else 0) * (if j = r₂ then y 0 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj1 : j = r₁
        · subst hj1; simp [hr]
        · simp [hj1]
    have h2 : ∑ j : Fin k, (if j = r₁ then x 1 else 0) * (if j = r₂ then y 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj1 : j = r₁
        · subst hj1; simp [hr]
        · simp [hj1]
    rw [h1, h2, add_zero]
  exact TauCeti.Probability.hasLaw_wishartGram_gaussian hX_law hX_indep

/-! ### Kleibergen LM Critical Value and Exact Null Size $\alpha$ -/

private lemma strictMonoOn_cdf_chiSquaredOne :
    StrictMonoOn (ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure 1)) (Set.Ici 0) := by
  intro a ha b hb hab
  have h1 : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hsdiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le, and_comm]
  have hdiff : ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure 1) b -
      ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure 1) a =
      (TauCeti.Probability.chiSquaredMeasure 1).real (Set.Ioc a b) := by
    rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
      ← measureReal_sdiff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic, hsdiff]
  have hlt : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha hab
  have hsub : Real.toEReal ⁻¹' Set.Ioo (Real.sqrt a : EReal) (Real.sqrt b : EReal) ⊆
      (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Ioc a b := by
    intro u hu
    simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff] at hu
    have ha_sq : a < u ^ 2 := by
      have : Real.sqrt a ^ 2 < u ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg a]) hu.1
      rwa [Real.sq_sqrt ha] at this
    have hb_sq : u ^ 2 ≤ b := by
      have : u ^ 2 < Real.sqrt b ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg a]) hu.2
      rw [Real.sq_sqrt (ha.trans hab.le)] at this
      exact this.le
    exact ⟨ha_sq, hb_sq⟩
  have hpos : 0 < (ProbabilityTheory.gaussianReal 0 1).real ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Ioc a b) :=
    TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (EReal.coe_lt_coe_iff.mpr hlt) hsub
  have hchi : (TauCeti.Probability.chiSquaredMeasure 1).real (Set.Ioc a b) =
      (ProbabilityTheory.gaussianReal 0 1).real ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Ioc a b) := by
    rw [← TauCeti.Probability.gaussianReal_map_sq, Measure.real_def, Measure.real_def,
      Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2) measurableSet_Ioc]
  linarith [hdiff, hchi, hpos]

/-- For $\alpha \in (0, 1)$, Kleibergen's $\chi^2_{1-\alpha}(1)$ critical value `lmCritVal α`
equals $(z_{1 - \alpha/2})^2$. -/
theorem lmCritVal_eq_stdNormalUpperQuantile_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    lmCritVal α = (ProbabilityTheory.stdNormalUpperQuantile (α / 2)) ^ 2 := by
  set z := ProbabilityTheory.stdNormalUpperQuantile (α / 2)
  have hz : 0 < z := stdNormalUpperQuantile_half_pos hα0 hα1
  have h1 : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hns : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure one_pos
  have hcdf_cv : ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure 1) (lmCritVal α) =
      1 - α := by
    rw [lmCritVal_def]
    exact Measure.cdf_quantile_of_noAtoms _ (by linarith) (by linarith)
  have hcv_nn : 0 ≤ lmCritVal α := by
    by_contra hlt
    push Not at hlt
    have hsub : Set.Iic (lmCritVal α) ⊆ (Set.Ioi (0 : ℝ))ᶜ := fun x hx ↦
      not_lt.mpr (hx.trans_lt hlt).le
    have hae : (TauCeti.Probability.chiSquaredMeasure 1) (Set.Ioi (0 : ℝ))ᶜ = 0 :=
      ae_iff.mp (TauCeti.Probability.ae_pos_chiSquaredMeasure one_pos)
    have hm0 : (TauCeti.Probability.chiSquaredMeasure 1) (Set.Iic (lmCritVal α)) = 0 :=
      measure_mono_null hsub hae
    have hcdf0 : ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure 1) (lmCritVal α) =
        0 := by
      rw [ProbabilityTheory.cdf_eq_real, Measure.real_def, hm0, ENNReal.toReal_zero]
    linarith
  have hcdf_sq : ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure 1) (z ^ 2) =
      1 - α := by
    rw [ProbabilityTheory.cdf_eq_real, ← TauCeti.Probability.gaussianReal_map_sq, Measure.real_def,
      Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2) measurableSet_Iic]
    have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic (z ^ 2) = Set.Icc (-z) z := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
      rw [sq_le_sq, abs_of_pos hz, abs_le]
    rw [hpre]
    have hmeq := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 (v := 1) one_ne_zero
      (l := -z) (r := z) (s := Set.Icc (-z) z) (by linarith) Set.Ioo_subset_Icc_self Subset.rfl
    have hrz : (z - 0) / Real.sqrt ((1 : NNReal) : ℝ) = z := by simp
    have hlz : (-z - 0) / Real.sqrt ((1 : NNReal) : ℝ) = -z := by simp
    rw [← Measure.real_def, hmeq, hrz, hlz,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg z,
      ProbabilityTheory.cdf_gaussianReal_stdNormalUpperQuantile (half_pos hα0) (by linarith)]
    ring
  exact strictMonoOn_cdf_chiSquaredOne.injOn hcv_nn (sq_nonneg z) (hcdf_cv.trans hcdf_sq.symm)

/-- Conditional size $\alpha$ of Kleibergen's LM test given $T = t \neq 0$ when
$S \sim \mathcal{N}(0, I_k)$. -/
theorem lmTest_conditional_size_of_ne_zero {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {k : ℕ} {S : Ωp → EuclideanSpace ℝ (Fin k)}
    (hS : HasLaw S (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))) P)
    {t : Fin k → ℝ} (ht : t ≠ 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ ω, lmTest α (ivQST (S ω).ofLp t) (ivQT t) ∂P = α := by
  let tv : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 t
  have htv_ne : tv ≠ 0 := fun h0 ↦ ht (congrArg WithLp.ofLp h0)
  let e : EuclideanSpace ℝ (Fin k) := (‖tv‖⁻¹) • tv
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm htv_ne
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) := innerSL ℝ e
  have hL_norm : ‖L‖ = 1 := by
    rw [innerSL_apply_norm, he_norm]
  have hL_std : HasLaw (L : EuclideanSpace ℝ (Fin k) → ℝ) (ProbabilityTheory.gaussianReal 0 1)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    have hG : IsGaussian ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))).map L) :=
      inferInstance
    have hmap : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))).map L =
        ProbabilityTheory.gaussianReal 0 1 := by
      have heq := hG.eq_gaussianReal
      have hm : ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))).map L)[id] = 0 := by
        rw [integral_map L.continuous.measurable.aemeasurable aestronglyMeasurable_id]
        exact ProbabilityTheory.integral_strongDual_stdGaussian L
      have hv : Var[id; (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))).map L] = 1 := by
        have hcomp :
            Var[id; (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))).map L] =
              Var[L; ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))] := by
          have hl : HasLaw L ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))).map L)
              (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))) :=
            { aemeasurable := L.continuous.measurable.aemeasurable, map_eq := rfl }
          exact hl.variance_eq.symm
        rw [hcomp, ProbabilityTheory.variance_dual_stdGaussian L, hL_norm, one_pow]
      simpa only [hm, hv, Real.toNNReal_one] using heq
    exact { aemeasurable := L.continuous.measurable.aemeasurable, map_eq := hmap }
  have hL_law : HasLaw (fun ω ↦ L (S ω)) (ProbabilityTheory.gaussianReal 0 1) P :=
    hL_std.comp hS
  have hsq_law : HasLaw (fun ω ↦ (L (S ω)) ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P :=
    HasLaw.fun_comp
      { aemeasurable := (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable
        map_eq := TauCeti.Probability.gaussianReal_map_sq } hL_law
  have hlm_eq : (fun ω ↦ lmStat (ivQST (S ω).ofLp t) (ivQT t)) = fun ω ↦ (L (S ω)) ^ 2 := by
    ext ω
    have htv_sq : ‖tv‖ ^ 2 = ivQT t := by
      rw [EuclideanSpace.norm_sq_eq, ivQT_def, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [tv, Real.norm_eq_abs, sq]
    have hinn : ⟪tv, S ω⟫ = ivQST (S ω).ofLp t := by
      rw [PiLp.inner_apply, ivQST_def, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [tv, RCLike.inner_apply, conj_trivial]
    have hLval : L (S ω) = ivQST (S ω).ofLp t / ‖tv‖ := by
      change ⟪e, S ω⟫ = _
      simp only [e, real_inner_smul_left, hinn, inv_mul_eq_div]
    rw [lmStat_def, hLval, div_pow, htv_sq]
  have h1 : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hns : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure one_pos
  let F : ℝ → ℝ := fun x ↦ if lmCritVal α < x then 1 else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  have hind : (fun ω ↦ lmTest α (ivQST (S ω).ofLp t) (ivQT t)) =
      fun ω ↦ F ((L (S ω)) ^ 2) := by
    ext ω
    have hpt := congr_fun hlm_eq ω
    rw [lmTest_def, hpt]
  rw [hind, ← integral_map hsq_law.aemeasurable hF_meas.aestronglyMeasurable, hsq_law.map_eq]
  have hF_ind : F = (Set.Ioi (lmCritVal α)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp [F, Set.indicator_apply]
  rw [hF_ind, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
  have hcompl : (Set.Ioi (lmCritVal α))ᶜ = Set.Iic (lmCritVal α) := by
    ext x; simp
  have hadd := measureReal_add_measureReal_compl (μ := TauCeti.Probability.chiSquaredMeasure 1)
    (s := Set.Ioi (lmCritVal α)) measurableSet_Ioi
  rw [Measure.real_def (TauCeti.Probability.chiSquaredMeasure 1) Set.univ, measure_univ,
    ENNReal.toReal_one, hcompl, ← ProbabilityTheory.cdf_eq_real] at hadd
  have hcdf : ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure 1) (lmCritVal α) =
      1 - α := by
    rw [lmCritVal_def]
    exact Measure.cdf_quantile_of_noAtoms _ (by linarith) (by linarith)
  change (TauCeti.Probability.chiSquaredMeasure 1).real (Set.Ioi (lmCritVal α)) = α
  linarith

private lemma ae_ne_zero_multivariateGaussian {k : ℕ} [NeZero k]
    (m : EuclideanSpace ℝ (Fin k)) :
    ∀ᵐ t : EuclideanSpace ℝ (Fin k) ∂ProbabilityTheory.multivariateGaussian m 1,
      t.ofLp ≠ 0 := by
  let μ := ProbabilityTheory.multivariateGaussian m 1
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin k) ↦ x 0) μ
      (ProbabilityTheory.gaussianReal (m 0) 1) := by
    simpa only [Matrix.one_apply_eq, Real.toNNReal_one] using
      ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (ι := Fin k) Matrix.PosSemidef.one (i := (0 : Fin k))
  have h0 : μ {0} = 0 := by
    have hsub : ({0} : Set (EuclideanSpace ℝ (Fin k))) ⊆ {x | x 0 = 0} := fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx
      simp [hx]
    have hpre : μ {x : EuclideanSpace ℝ (Fin k) | x 0 = 0} =
        (ProbabilityTheory.gaussianReal (m 0) 1) {0} := by
      rw [← hmp.map_eq, Measure.map_apply (PiLp.continuous_apply 2 _ 0).measurable
        (measurableSet_singleton 0)]
      rfl
    have hns : (ProbabilityTheory.gaussianReal (m 0) 1) {0} = 0 :=
      (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton 0
    exact measure_mono_null hsub (hpre ▸ hns)
  rw [ae_iff]
  simpa only [not_not, show {t : EuclideanSpace ℝ (Fin k) | t.ofLp = 0} = {0} from by
    ext t; simp [WithLp.ofLp_eq_zero]] using h0

/-- Exact unconditional null size $\alpha$ of Kleibergen's LM test under $H_0 : \beta = \beta_0$
for any $[NeZero k]$, $\alpha \in (0, 1)$, and any instrument strength $\pi \in \mathbb{R}^k$. -/
theorem lmTest_null_size {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {n k : ℕ} [NeZero k] {Z : Matrix (Fin n) (Fin k) ℝ} {Ω : Matrix (Fin 2) (Fin 2) ℝ}
    {β₀ : ℝ} {π : Fin k → ℝ} {V : Ωp → Matrix (Fin n) (Fin 2) ℝ}
    (hZZ : (Z.transpose * Z).PosDef) (hΩ : Ω.PosDef)
    (hV_indep : iIndepFun (fun r ω ↦ WithLp.toLp 2 (V ω r)) P)
    (hV_law : ∀ r : Fin n, HasLaw (fun ω ↦ WithLp.toLp 2 (V ω r))
      (ProbabilityTheory.multivariateGaussian 0 Ω) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let Y : Ωp → Matrix (Fin n) (Fin 2) ℝ := fun ω ↦ ivSignalMatrix Z π (ivVecA β₀) + V ω
    ∫ ω, lmTest α (ivQST (ivStatS Z (Y ω) Ω β₀) (ivStatT Z (Y ω) Ω β₀))
      (ivQT (ivStatT Z (Y ω) Ω β₀)) ∂P = α := by
  intro Y
  have hprod := hasLaw_ivStats_prod_null (β₀ := β₀) (π := π) hZZ hΩ hV_indep hV_law
  let φ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ℝ :=
    fun p ↦ lmTest α (ivQST p.1.ofLp p.2.ofLp) (ivQT p.2.ofLp)
  have hmem : (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      lmTest α (ivQST p.1 p.2) (ivQT p.2)) ∈ testSet ((Fin k → ℝ) × (Fin k → ℝ)) :=
    lmTest_mem_testSet α
  have hφ_meas : Measurable φ :=
    (measurable_of_mem_testSet hmem).comp (Measurable.prodMk
      ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable.comp measurable_fst)
      ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable.comp measurable_snd))
  have hφ_bdd : ∀ p, ‖φ p‖ ≤ 1 := fun p ↦ by
    have hp := mem_Icc_of_mem_testSet hmem (p.1.ofLp, p.2.ofLp)
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  have hP_prob : IsProbabilityMeasure P := hprod.hasGaussianLaw.isProbabilityMeasure
  let μS := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))
  let μT := ProbabilityTheory.multivariateGaussian (ivStatTNullMean Z Ω β₀ π) 1
  have hφ_int : Integrable φ (μS.prod μT) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hφ_bdd)
  have heq : (fun ω ↦ lmTest α (ivQST (ivStatS Z (Y ω) Ω β₀) (ivStatT Z (Y ω) Ω β₀))
      (ivQT (ivStatT Z (Y ω) Ω β₀))) =
      fun ω ↦ φ (WithLp.toLp 2 (ivStatS Z (Y ω) Ω β₀), WithLp.toLp 2 (ivStatT Z (Y ω) Ω β₀)) :=
    funext fun _ ↦ rfl
  rw [heq, ← integral_map hprod.aemeasurable hφ_meas.aestronglyMeasurable, hprod.map_eq,
    integral_prod_symm φ hφ_int]
  have haeT : ∀ᵐ t : EuclideanSpace ℝ (Fin k) ∂μT, t.ofLp ≠ 0 :=
    ae_ne_zero_multivariateGaussian (ivStatTNullMean Z Ω β₀ π)
  have hint_ae : ∀ᵐ t : EuclideanSpace ℝ (Fin k) ∂μT,
      ∫ s : EuclideanSpace ℝ (Fin k), φ (s, t) ∂μS = α := by
    filter_upwards [haeT] with t ht
    exact lmTest_conditional_size_of_ne_zero
      { aemeasurable := aemeasurable_id, map_eq := Measure.map_id } ht hα0 hα1
  rw [integral_congr_ae hint_ae, integral_const]
  simp

/-! ### Moreira's CLR Conditional Distribution, Conditional Similarity, and Null Size $\alpha$ -/

private lemma clrStatFromU_eq_solve {qT u₁ u₂ x : ℝ} (hqT : 0 ≤ qT) (hu₁ : 0 < u₁) (hu₂ : 0 ≤ u₂)
    (hx : clrStatFromU qT u₁ u₂ = x) :
    0 < x + qT ∧ u₁ = x * (x - u₂ + qT) / (x + qT) := by
  have hrad_nn : 0 ≤ (u₁ + u₂ - qT) ^ 2 + 4 * qT * u₁ := by positivity
  have hrad_ge2 : u₁ + u₂ - qT ≤ Real.sqrt ((u₁ + u₂ - qT) ^ 2 + 4 * qT * u₁) := by
    have h1 : |u₁ + u₂ - qT| ≤ Real.sqrt ((u₁ + u₂ - qT) ^ 2 + 4 * qT * u₁) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [mul_nonneg hqT hu₁.le])
    exact (le_abs_self _).trans h1
  have hxpos : 0 < x + qT := by
    rw [← hx, clrStatFromU_def]
    linarith
  have hquad : 2 * x - (u₁ + u₂ - qT) = Real.sqrt ((u₁ + u₂ - qT) ^ 2 + 4 * qT * u₁) := by
    rw [← hx, clrStatFromU_def]
    ring
  have hsq : (2 * x - (u₁ + u₂ - qT)) ^ 2 = (u₁ + u₂ - qT) ^ 2 + 4 * qT * u₁ := by
    rw [hquad, Real.sq_sqrt hrad_nn]
  have hlin : (x + qT) * u₁ = x * (x - u₂ + qT) := by linarith
  exact ⟨hxpos, eq_div_of_mul_eq hxpos.ne' (by rw [mul_comm]; exact hlin)⟩

/-- For every $k \in \mathbb{N}$ and $q_T \ge 0$, `clrCondLaw k qT` has no point masses. -/
theorem nullSingletonClass_clrCondLaw (k : ℕ) {qT : ℝ} (hqT : 0 ≤ qT) :
    NullSingletonClass (clrCondLaw k qT) := by
  refine ⟨fun x ↦ ?_⟩
  have h1 : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have h2 : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((k - 1 : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hcont : Continuous (fun u : ℝ × ℝ ↦ clrStatFromU qT u.1 u.2) := by
    have hfun : (fun u : ℝ × ℝ ↦ clrStatFromU qT u.1 u.2) =
        fun u ↦ ((u.1 + u.2 - qT) + Real.sqrt ((u.1 + u.2 - qT) ^ 2 + 4 * qT * u.1)) / 2 :=
      funext fun u ↦ clrStatFromU_def qT u.1 u.2
    rw [hfun]
    fun_prop
  rw [clrCondLaw_def, Measure.map_apply hcont.measurable (measurableSet_singleton x),
    Measure.prod_apply_symm ((measurableSet_singleton x).preimage hcont.measurable)]
  have hae2 : ∀ᵐ u₂ ∂TauCeti.Probability.chiSquaredMeasure ((k - 1 : ℕ) : ℝ),
      TauCeti.Probability.chiSquaredMeasure 1
        ((fun u₁ ↦ (u₁, u₂)) ⁻¹' ((fun u : ℝ × ℝ ↦ clrStatFromU qT u.1 u.2) ⁻¹' {x})) = 0 := by
    filter_upwards [TauCeti.Probability.ae_nonneg_chiSquaredMeasure ((k - 1 : ℕ) : ℝ)]
      with u₂ hu₂
    have hae1 : ∀ᵐ u₁ ∂TauCeti.Probability.chiSquaredMeasure 1,
        u₁ ∉ (fun u₁ ↦ (u₁, u₂)) ⁻¹'
          ((fun u : ℝ × ℝ ↦ clrStatFromU qT u.1 u.2) ⁻¹' {x}) := by
      have hpos1 := TauCeti.Probability.ae_pos_chiSquaredMeasure one_pos
      have hne_pt : ∀ᵐ u₁ ∂TauCeti.Probability.chiSquaredMeasure 1,
          u₁ ≠ x * (x - u₂ + qT) / (x + qT) := by
        simpa only [ae_iff, not_not, Set.ofPred_eq_eq_singleton] using
          TauCeti.Probability.chiSquaredMeasure_singleton one_pos (x * (x - u₂ + qT) / (x + qT))
      filter_upwards [hpos1, hne_pt] with u₁ hu₁ hne hmem
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
      exact hne (clrStatFromU_eq_solve hqT hu₁ hu₂ hmem).2
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae1
  exact lintegral_eq_zero_of_ae_eq_zero hae2

/-- For every $k \in \mathbb{N}$, $q_T \ge 0$, and $\alpha \in (0, 1)$, the conditional CDF of
`clrCondLaw k qT` at `clrCritVal k α qT` equals $1 - \alpha$. -/
theorem cdf_clrCondLaw_clrCritVal (k : ℕ) {qT α : ℝ} (hqT : 0 ≤ qT)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ProbabilityTheory.cdf (clrCondLaw k qT) (clrCritVal k α qT) = 1 - α := by
  have hp : IsProbabilityMeasure (clrCondLaw k qT) := isProbabilityMeasure_clrCondLaw k qT
  have hns : NullSingletonClass (clrCondLaw k qT) := nullSingletonClass_clrCondLaw k hqT
  rw [clrCritVal_def]
  exact Measure.cdf_quantile_of_noAtoms _ (by linarith) (by linarith)

private lemma clr_proj_add_orth_eq_ivQS {k : ℕ} (t : Fin k → ℝ)
    (s : EuclideanSpace ℝ (Fin k)) :
    let K₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℝ {WithLp.toLp 2 t}
    ‖K₁.orthogonalProjectionOnto s‖ ^ 2 + ‖K₁ᗮ.orthogonalProjectionOnto s‖ ^ 2 =
      ivQS s.ofLp := by
  intro K₁
  rw [← Submodule.norm_sq_eq_add_norm_sq_projection s K₁,
    EuclideanSpace.norm_sq_eq, ivQS_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq]

private lemma clr_proj_span_eq_div {k : ℕ} {t : Fin k → ℝ} (ht : t ≠ 0)
    (s : EuclideanSpace ℝ (Fin k)) :
    let K₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℝ {WithLp.toLp 2 t}
    ‖K₁.orthogonalProjectionOnto s‖ ^ 2 = (ivQST s.ofLp t) ^ 2 / ivQT t := by
  intro K₁
  have htv_ne : WithLp.toLp 2 t ≠ 0 := fun h0 ↦ ht (congrArg WithLp.ofLp h0)
  have htv_sq : ‖WithLp.toLp 2 t‖ ^ 2 = ivQT t := by
    rw [EuclideanSpace.norm_sq_eq, ivQT_def, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  have hqT_pos : 0 < ivQT t := by
    rw [← htv_sq]
    exact pow_pos (norm_pos_iff.mpr htv_ne) 2
  have hinn : ⟪WithLp.toLp 2 t, s⟫ = ivQST s.ofLp t := by
    rw [PiLp.inner_apply, ivQST_def, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, conj_trivial]
  rw [← Submodule.norm_coe (K₁.orthogonalProjectionOnto s),
    Submodule.coe_orthogonalProjectionOnto_apply K₁ s]
  dsimp only [K₁]
  rw [Submodule.starProjection_singleton, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    div_pow, hinn]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [htv_sq]
  field_simp [hqT_pos.ne']

private lemma clrStatFromU_proj_eq {k : ℕ} {t : Fin k → ℝ} (ht : t ≠ 0)
    (s : EuclideanSpace ℝ (Fin k)) :
    let K₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℝ {WithLp.toLp 2 t}
    clrStatFromU (ivQT t) (‖K₁.orthogonalProjectionOnto s‖ ^ 2)
        (‖K₁ᗮ.orthogonalProjectionOnto s‖ ^ 2) =
      clrStat (ivQS s.ofLp) (ivQST s.ofLp t) (ivQT t) := by
  intro K₁
  have htv_ne : WithLp.toLp 2 t ≠ 0 := fun h0 ↦ ht (congrArg WithLp.ofLp h0)
  have htv_sq : ‖WithLp.toLp 2 t‖ ^ 2 = ivQT t := by
    rw [EuclideanSpace.norm_sq_eq, ivQT_def, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  have hqT_pos : 0 < ivQT t := by
    rw [← htv_sq]
    exact pow_pos (norm_pos_iff.mpr htv_ne) 2
  rw [clrStatFromU_def, clrStat_def, clr_proj_add_orth_eq_ivQS t s,
    clr_proj_span_eq_div ht s]
  have hmul4 : 4 * ivQT t * ((ivQST s.ofLp t) ^ 2 / ivQT t) =
      4 * (ivQST s.ofLp t) ^ 2 := by
    field_simp [hqT_pos.ne']
  rw [hmul4]

private lemma norm_orthogonalProjectionOnto_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A B : Submodule ℝ E} (h : A = B) (x : E) :
    ‖A.orthogonalProjectionOnto x‖ = ‖B.orthogonalProjectionOnto x‖ := by
  subst h; rfl

/-- Given $T = t \neq 0$ and $S \sim \mathcal{N}(0, I_k)$, Moreira's $\mathrm{LR}$ statistic has
distribution `clrCondLaw k (ivQT t)` ($k \ge 1$). -/
theorem hasLaw_clrStat_of_stdGaussian {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {k : ℕ} (hk : 1 ≤ k) {S : Ωp → EuclideanSpace ℝ (Fin k)}
    (hS : HasLaw S (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))) P)
    {t : Fin k → ℝ} (ht : t ≠ 0) :
    HasLaw (fun ω ↦ clrStat (ivQS (S ω).ofLp) (ivQST (S ω).ofLp t) (ivQT t))
      (clrCondLaw k (ivQT t)) P := by
  let tv : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 t
  have htv_ne : tv ≠ 0 := fun h0 ↦ ht (congrArg WithLp.ofLp h0)
  let K₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℝ {tv}
  have hfin1 : Module.finrank ℝ K₁ = 1 := finrank_span_singleton htv_ne
  have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hfin2 : Module.finrank ℝ K₁ᗮ = k - 1 := by
    have hsum : Module.finrank ℝ K₁ + Module.finrank ℝ K₁ᗮ =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) :=
      Submodule.finrank_add_finrank_orthogonal K₁
    omega
  let K : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin k)) := ![K₁, K₁ᗮ]
  have hK0 : K 0 = K₁ := rfl
  have hK1 : K 1 = K₁ᗮ := rfl
  have hK : Pairwise fun i j ↦ K i ⟂ K j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact (hij rfl).elim
    · change K₁ ⟂ K₁ᗮ; exact K₁.isOrtho_orthogonal_right
    · change K₁ᗮ ⟂ K₁; exact K₁.isOrtho_orthogonal_left
    · exact (hij rfl).elim
  have hind_pair := hS.iIndepFun_norm_sq_orthogonalProjectionOnto_stdGaussian K hK
  have hind12 : IndepFun (fun ω ↦ ‖(K 0).orthogonalProjectionOnto (S ω)‖ ^ 2)
      (fun ω ↦ ‖(K 1).orthogonalProjectionOnto (S ω)‖ ^ 2) P :=
    hind_pair.indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hu1 : HasLaw (fun ω ↦ ‖(K 0).orthogonalProjectionOnto (S ω)‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure 1) P := by
    have hfinK0 : Module.finrank ℝ (K 0) = 1 := hK0 ▸ hfin1
    simpa only [hfinK0, Nat.cast_one] using hS.norm_sq_orthogonalProjectionOnto_stdGaussian (K 0)
  have hu2 : HasLaw (fun ω ↦ ‖(K 1).orthogonalProjectionOnto (S ω)‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((k - 1 : ℕ) : ℝ)) P := by
    have hfinK1 : Module.finrank ℝ (K 1) = k - 1 := hK1 ▸ hfin2
    simpa only [hfinK1] using hS.norm_sq_orthogonalProjectionOnto_stdGaussian (K 1)
  have hP_prob : IsProbabilityMeasure P := hS.hasGaussianLaw.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦
      (‖(K 0).orthogonalProjectionOnto (S ω)‖ ^ 2, ‖(K 1).orthogonalProjectionOnto (S ω)‖ ^ 2))
      ((TauCeti.Probability.chiSquaredMeasure 1).prod
        (TauCeti.Probability.chiSquaredMeasure ((k - 1 : ℕ) : ℝ))) P :=
    (indepFun_iff_hasLaw_prodMk_prod hu1 hu2).mp hind12
  have hcont : Continuous (fun u : ℝ × ℝ ↦ clrStatFromU (ivQT t) u.1 u.2) := by
    have hfun : (fun u : ℝ × ℝ ↦ clrStatFromU (ivQT t) u.1 u.2) =
        fun u ↦ ((u.1 + u.2 - ivQT t) +
          Real.sqrt ((u.1 + u.2 - ivQT t) ^ 2 + 4 * ivQT t * u.1)) / 2 :=
      funext fun u ↦ clrStatFromU_def (ivQT t) u.1 u.2
    rw [hfun]
    fun_prop
  have hpair_eq : (fun ω ↦ clrStat (ivQS (S ω).ofLp) (ivQST (S ω).ofLp t) (ivQT t)) =
      (fun u : ℝ × ℝ ↦ clrStatFromU (ivQT t) u.1 u.2) ∘
        (fun ω ↦ (‖(K 0).orthogonalProjectionOnto (S ω)‖ ^ 2,
          ‖(K 1).orthogonalProjectionOnto (S ω)‖ ^ 2)) := by
    ext ω
    simp only [Function.comp_apply, norm_orthogonalProjectionOnto_congr hK0 (S ω),
      norm_orthogonalProjectionOnto_congr hK1 (S ω)]
    exact (clrStatFromU_proj_eq ht (S ω)).symm
  have hclr_law := HasLaw.fun_comp (Y := fun u : ℝ × ℝ ↦ clrStatFromU (ivQT t) u.1 u.2)
    { aemeasurable := hcont.measurable.aemeasurable, map_eq := rfl } hprod
  rw [hpair_eq, clrCondLaw_def]
  exact hclr_law

/-- **Moreira (2003) conditional similarity**: given $T = t \neq 0$ and
$S \sim \mathcal{N}(0, I_k)$, the CLR test rejects with exact conditional probability $\alpha$
($k \ge 1$, $\alpha \in (0, 1)$). -/
theorem clrTest_conditional_similarity {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {k : ℕ} (hk : 1 ≤ k) {S : Ωp → EuclideanSpace ℝ (Fin k)}
    (hS : HasLaw S (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))) P)
    {t : Fin k → ℝ} (ht : t ≠ 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ ω, clrTest k α (ivQS (S ω).ofLp) (ivQST (S ω).ofLp t) (ivQT t) ∂P = α := by
  have hclr := hasLaw_clrStat_of_stdGaussian hk hS ht
  have hp : IsProbabilityMeasure (clrCondLaw k (ivQT t)) := isProbabilityMeasure_clrCondLaw k _
  set L : ℝ → ℝ := fun x ↦ if clrCritVal k α (ivQT t) < x then 1 else 0
  have hind : (fun ω ↦ clrTest k α (ivQS (S ω).ofLp) (ivQST (S ω).ofLp t) (ivQT t)) =
      fun ω ↦ L (clrStat (ivQS (S ω).ofLp) (ivQST (S ω).ofLp t) (ivQT t)) := by
    ext ω
    rw [clrTest_def]
  have hL_meas : Measurable L :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  rw [hind, ← integral_map hclr.aemeasurable hL_meas.aestronglyMeasurable, hclr.map_eq]
  have hL_ind : L = (Set.Ioi (clrCritVal k α (ivQT t))).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp [L, Set.indicator_apply]
  rw [hL_ind, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
  have hcompl : (Set.Ioi (clrCritVal k α (ivQT t)))ᶜ = Set.Iic (clrCritVal k α (ivQT t)) := by
    ext x; simp
  have hadd := measureReal_add_measureReal_compl (μ := clrCondLaw k (ivQT t))
    (s := Set.Ioi (clrCritVal k α (ivQT t))) measurableSet_Ioi
  rw [Measure.real_def (clrCondLaw k (ivQT t)) Set.univ, measure_univ,
    ENNReal.toReal_one, hcompl, ← ProbabilityTheory.cdf_eq_real] at hadd
  have hcdf := cdf_clrCondLaw_clrCritVal k (ivQT_nonneg t) hα0 hα1
  change (clrCondLaw k (ivQT t)).real (Set.Ioi (clrCritVal k α (ivQT t))) = α
  linarith

/-- **Exact unconditional null size $\alpha$ of Moreira's CLR test**: under $H_0 : \beta = \beta_0$,
the CLR test has rejection probability $\alpha$ for all $[NeZero k]$, $\alpha \in (0, 1)$, and
all $\pi \in \mathbb{R}^k$. -/
theorem clrTest_null_size {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp}
    {n k : ℕ} [NeZero k] {Z : Matrix (Fin n) (Fin k) ℝ} {Ω : Matrix (Fin 2) (Fin 2) ℝ}
    {β₀ : ℝ} {π : Fin k → ℝ} {V : Ωp → Matrix (Fin n) (Fin 2) ℝ}
    (hZZ : (Z.transpose * Z).PosDef) (hΩ : Ω.PosDef)
    (hV_indep : iIndepFun (fun r ω ↦ WithLp.toLp 2 (V ω r)) P)
    (hV_law : ∀ r : Fin n, HasLaw (fun ω ↦ WithLp.toLp 2 (V ω r))
      (ProbabilityTheory.multivariateGaussian 0 Ω) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let Y : Ωp → Matrix (Fin n) (Fin 2) ℝ := fun ω ↦ ivSignalMatrix Z π (ivVecA β₀) + V ω
    ∫ ω, clrTest k α (ivQS (ivStatS Z (Y ω) Ω β₀))
      (ivQST (ivStatS Z (Y ω) Ω β₀) (ivStatT Z (Y ω) Ω β₀))
      (ivQT (ivStatT Z (Y ω) Ω β₀)) ∂P = α := by
  intro Y
  have hprod := hasLaw_ivStats_prod_null (β₀ := β₀) (π := π) hZZ hΩ hV_indep hV_law
  let φ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ℝ :=
    fun p ↦ clrTest k α (ivQS p.1.ofLp) (ivQST p.1.ofLp p.2.ofLp) (ivQT p.2.ofLp)
  have hmem : (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      clrTest k α (ivQS p.1) (ivQST p.1 p.2) (ivQT p.2)) ∈
      testSet ((Fin k → ℝ) × (Fin k → ℝ)) :=
    clrTest_mem_testSet ⟨hα0, hα1⟩
  have hφ_meas : Measurable φ :=
    (measurable_of_mem_testSet hmem).comp (Measurable.prodMk
      ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable.comp measurable_fst)
      ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable.comp measurable_snd))
  have hφ_bdd : ∀ p, ‖φ p‖ ≤ 1 := fun p ↦ by
    have hp := mem_Icc_of_mem_testSet hmem (p.1.ofLp, p.2.ofLp)
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  have hP_prob : IsProbabilityMeasure P := hprod.hasGaussianLaw.isProbabilityMeasure
  let μS := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))
  let μT := ProbabilityTheory.multivariateGaussian (ivStatTNullMean Z Ω β₀ π) 1
  have hφ_int : Integrable φ (μS.prod μT) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hφ_bdd)
  have heq : (fun ω ↦ clrTest k α (ivQS (ivStatS Z (Y ω) Ω β₀))
      (ivQST (ivStatS Z (Y ω) Ω β₀) (ivStatT Z (Y ω) Ω β₀))
      (ivQT (ivStatT Z (Y ω) Ω β₀))) =
      fun ω ↦ φ (WithLp.toLp 2 (ivStatS Z (Y ω) Ω β₀), WithLp.toLp 2 (ivStatT Z (Y ω) Ω β₀)) :=
    funext fun _ ↦ rfl
  rw [heq, ← integral_map hprod.aemeasurable hφ_meas.aestronglyMeasurable, hprod.map_eq,
    integral_prod_symm φ hφ_int]
  have haeT : ∀ᵐ t : EuclideanSpace ℝ (Fin k) ∂μT, t.ofLp ≠ 0 :=
    ae_ne_zero_multivariateGaussian (ivStatTNullMean Z Ω β₀ π)
  have hint_ae : ∀ᵐ t : EuclideanSpace ℝ (Fin k) ∂μT,
      ∫ s : EuclideanSpace ℝ (Fin k), φ (s, t) ∂μS = α := by
    filter_upwards [haeT] with t ht
    exact clrTest_conditional_similarity (NeZero.pos k)
      { aemeasurable := aemeasurable_id, map_eq := Measure.map_id } ht hα0 hα1
  rw [integral_congr_ae hint_ae, integral_const]
  simp

/-! ### Section 6.1 Switching Test Integration (`TestOpt.tex:812, 847`) -/

/-- Section 6.1 switching test (`TestOpt.tex:812, 847`) combining `lmTest` for $Q_T > \lambda_{SP}$
and `kktInnerTest` for $Q_T \le \lambda_{SP}$ via `Algorithms.switchingTest`. -/
def ivSwitchingTest {Θ : Type*} {k M₀ : ℕ} (lambdaSP α : ℝ)
    (f : Θ → (Fin k → ℝ) × (Fin k → ℝ) → ℝ) (θ₀ : Fin M₀ → Θ)
    (g : (Fin k → ℝ) × (Fin k → ℝ) → ℝ) (lam : Fin M₀ → ℝ)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) : ℝ :=
  switchingTest (fun q ↦ ivQT q.2) lambdaSP
    (fun q ↦ lmTest α (ivQST q.1 q.2) (ivQT q.2)) f θ₀ g lam p

theorem ivSwitchingTest_def {Θ : Type*} {k M₀ : ℕ} (lambdaSP α : ℝ)
    (f : Θ → (Fin k → ℝ) × (Fin k → ℝ) → ℝ) (θ₀ : Fin M₀ → Θ)
    (g : (Fin k → ℝ) × (Fin k → ℝ) → ℝ) (lam : Fin M₀ → ℝ)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ivSwitchingTest lambdaSP α f θ₀ g lam p =
      switchingTest (fun q ↦ ivQT q.2) lambdaSP
        (fun q ↦ lmTest α (ivQST q.1 q.2) (ivQT q.2)) f θ₀ g lam p := by rfl

theorem ivSwitchingTest_mem_testSet {Θ : Type*} {k M₀ : ℕ} (lambdaSP α : ℝ)
    {f : Θ → (Fin k → ℝ) × (Fin k → ℝ) → ℝ} {θ₀ : Fin M₀ → Θ}
    {g : (Fin k → ℝ) × (Fin k → ℝ) → ℝ} (lam : Fin M₀ → ℝ)
    (hg : Measurable g) (hf : ∀ i, Measurable (f (θ₀ i))) :
    ivSwitchingTest lambdaSP α f θ₀ g lam ∈ testSet ((Fin k → ℝ) × (Fin k → ℝ)) := by
  have hqT : Measurable (fun q : (Fin k → ℝ) × (Fin k → ℝ) ↦ ivQT q.2) := by
    simp_rw [ivQT_def, dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_apply i |>.comp continuous_snd).measurable.mul
        (continuous_apply i |>.comp continuous_snd).measurable
  exact switchingTest_mem_testSet lambdaSP lam hqT (lmTest_mem_testSet α) hg hf

theorem ivSwitchingTest_eq_lmTest_of_gt {Θ : Type*} {k M₀ : ℕ} {lambdaSP α : ℝ}
    {f : Θ → (Fin k → ℝ) × (Fin k → ℝ) → ℝ} {θ₀ : Fin M₀ → Θ}
    {g : (Fin k → ℝ) × (Fin k → ℝ) → ℝ} {lam : Fin M₀ → ℝ} {p : (Fin k → ℝ) × (Fin k → ℝ)}
    (hp : lambdaSP < ivQT p.2) :
    ivSwitchingTest lambdaSP α f θ₀ g lam p = lmTest α (ivQST p.1 p.2) (ivQT p.2) :=
  switchingTest_eq_phiS_of_gt hp

theorem ivSwitchingTest_eq_kktInnerTest_of_le {Θ : Type*} {k M₀ : ℕ} {lambdaSP α : ℝ}
    {f : Θ → (Fin k → ℝ) × (Fin k → ℝ) → ℝ} {θ₀ : Fin M₀ → Θ}
    {g : (Fin k → ℝ) × (Fin k → ℝ) → ℝ} {lam : Fin M₀ → ℝ} {p : (Fin k → ℝ) × (Fin k → ℝ)}
    (hp : ivQT p.2 ≤ lambdaSP) :
    ivSwitchingTest lambdaSP α f θ₀ g lam p = kktInnerTest f θ₀ g lam p :=
  switchingTest_eq_kktInnerTest_of_le hp

end Papers.arxiv_2512_19843
