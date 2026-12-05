module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian
   Processes: Convergence Theory and Applications", arXiv:2511.02053 (v1),
   https://arxiv.org/abs/2511.02053. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02053.GaussianProcess
public import Papers.arxiv_2511_02053.PopulationOperators
public import Mathlib.Analysis.InnerProductSpace.Positive

import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Empirical Sampling Operators, Representer Theorem, and GP–KRR Equivalence

This module formalizes Appendix A Part 2 (`\label{appendix:operator}`, lines 1436–1576) and
Section 4.3 (`\label{kernelridgeregression}`, Theorem 4 `\label{maingp}`, lines 826–865) of
Jinchao Feng, Charles Kulick, and Sui Tang, *Data-driven Learning of Interaction Laws in
Multispecies Particle Systems with Gaussian Processes: Convergence Theory and Applications*
(`arXiv:2511.02053v1`), under standard Lean axioms.

## Main declarations

* `empVecInner`, `empVecNormSq`: normalized empirical inner product `\eqref{winnerp}` on
  $\mathbb{R}^{dNML}$.
* `empSamplingOp`, `empSamplingOpAdjoint`, `empVecInner_empSamplingOp_eq_inner_adjoint`,
  `empNormalOp`, `empNormalOp_apply`: empirical forward sampling operator $A_M$
  (`\eqref{finiterank}`), explicit adjoint $A_M^*$, adjoint identity, and normal operator
  $B_M = A_M^* A_M$.
* `empDiagPenaltyOp`, `empiricalRisk`, `isMin_empiricalRisk_pos_iff`, `krrEstimator`,
  `krrEstimator_add`, `existsUnique_isMin_empiricalRisk_pos`: regularized empirical risk
  `\eqref{regularizedrisk1}`, normal-equation characterization, and unique KRR minimizer
  $(B_M + \Lambda)^{-1} A_M^* \mathbb{Z}_{\sigma^2, M}$ (`\eqref{em}`).
* `pairForceCov`, `posSemidef_pairForceCov`, `sum_pairForceCov_eq_datasetForceCov`,
  `representerElement`, `heteroRegForceCov`, `posDef_heteroRegForceCov`, `heteroKRRDualCoeffs`,
  `representerElement_hetero_eq_krrEstimator`, `krrDualCoeffs`,
  `representerElement_eq_krrEstimator`: per-pair covariance blocks, covariance factorization
  `\eqref{id}`, and finite-dimensional RKHS representer theorems for heterogeneous
  $\lambda^{pq} > 0$ and homogeneous $\lambda > 0$ (`\eqref{solution1}`).
* `heteroScaledPriorKernel`, `scaledPriorKernel`, `kernelTargetZdata`,
  `kernelTargetZdata_eq_forceKernelCrossCov`, `gpPosteriorMean_hetero_eq_krrEstimator`,
  `gpPosteriorVar_hetero_eq_krrKernelBias`, `gpPosteriorMean_eq_krrEstimator`,
  `gpPosteriorVar_eq_krrKernelBias`: equivalence of the GP posterior mean and marginal variance with
  the KRR estimator and noise-free kernel regression bias under prior scaling
  $\tilde K^{pq} = \frac{\sigma^2 K^{pq}}{M N L \lambda^{pq}}$.

## Source correspondence

* Section 1 (`\eqref{winnerp}`): `empVecInner`, `empVecNormSq`.
* Appendix A, Proposition A.7:
  `empSamplingOp`, `empSamplingOpAdjoint`, `empVecInner_empSamplingOp_eq_inner_adjoint`,
  `empNormalOp`, `empNormalOp_apply`, `empiricalRisk`, `isMin_empiricalRisk_pos_iff`,
  `krrEstimator`, `existsUnique_isMin_empiricalRisk_pos`.
* Appendix A, Theorem A.8:
  `pairForceCov`, `sum_dispDesignMatrix_mul_pairKernelMatrix_eq_nsq_datasetForceCov`,
  `sum_pairForceCov_eq_datasetForceCov`, `representerElement`, `heteroRegForceCov`,
  `heteroKRRDualCoeffs`, `representerElement_hetero_normalEq`,
  `representerElement_hetero_eq_krrEstimator`, `krrDualCoeffs`, `representerElement_normalEq`,
  `representerElement_eq_krrEstimator`.
* Section 4.3, Theorem 4:
  `heteroScaledPriorKernel`, `scaledPriorKernel`, `kernelTargetZdata`,
  `gpPosteriorMean_hetero_eq_krrEstimator`, `gpPosteriorVar_hetero_eq_krrKernelBias`,
  `gpPosteriorMean_eq_krrEstimator`, `gpPosteriorVar_eq_krrKernelBias`.

## Formalization Notes

* In `arXiv:2511.02053v1`, Theorem A.8 (`\eqref{solution1}`) writes a scalar penalty parameter
  $\lambda$ in the closed-form dual coefficients while Proposition A.7 uses species-dependent
  weights $\lambda^{pq} > 0$; both the general heterogeneous formula (`heteroKRRDualCoeffs`,
  `representerElement_hetero_eq_krrEstimator`) and the homogeneous specialization (`krrDualCoeffs`,
  `representerElement_eq_krrEstimator`) are formalized here.
* In Theorem 4 (`\eqref{kr}`), the auxiliary noise-free target vector is written with a sum over all
  four blocks $(p, q)$ rather than the single $(p, q)$ component matching
  $K_{\boldsymbol{\phi}, \phi^{pq}}(\mathbb{X}_M, r^*)$; `kernelTargetZdata` formalizes the
  single-block target (`kernelTargetZdata_eq_forceKernelCrossCov`).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_02053

/-! ### Normalized empirical observation inner product (`\eqref{winnerp}`) -/

/-- Normalized empirical inner product on $\mathbb{R}^{dNML}$ (`\eqref{winnerp}`):
$\langle \mathbf{w}, \mathbf{z} \rangle =
\frac{1}{MLN} \sum_{m,l,i,\alpha} w_{m,l,i,\alpha} z_{m,l,i,\alpha}$. -/
noncomputable def empVecInner {d N₁ N₂ M L : ℕ} (w z : ObsIdx d N₁ N₂ M L → ℝ) : ℝ :=
  ((M * L * totalAgents N₁ N₂ : ℝ)⁻¹) * ∑ idx : ObsIdx d N₁ N₂ M L, w idx * z idx

/-- Unfolding equation for `empVecInner`. -/
theorem empVecInner_def {d N₁ N₂ M L : ℕ} (w z : ObsIdx d N₁ N₂ M L → ℝ) :
    empVecInner w z =
      ((M * L * totalAgents N₁ N₂ : ℝ)⁻¹) * ∑ idx : ObsIdx d N₁ N₂ M L, w idx * z idx := by
  unfold empVecInner; rfl

/-- Squared empirical norm $\|\mathbf{w}\|^2 = \langle \mathbf{w}, \mathbf{w} \rangle$. -/
noncomputable def empVecNormSq {d N₁ N₂ M L : ℕ} (w : ObsIdx d N₁ N₂ M L → ℝ) : ℝ :=
  empVecInner w w

/-- Unfolding equation for `empVecNormSq`. -/
theorem empVecNormSq_def {d N₁ N₂ M L : ℕ} (w : ObsIdx d N₁ N₂ M L → ℝ) :
    empVecNormSq w = empVecInner w w := by unfold empVecNormSq; rfl

/-- Symmetry of `empVecInner`. -/
theorem empVecInner_comm {d N₁ N₂ M L : ℕ} (w z : ObsIdx d N₁ N₂ M L → ℝ) :
    empVecInner w z = empVecInner z w := by simp only [empVecInner, mul_comm]

/-- Nonnegativity of `empVecNormSq`. -/
theorem empVecNormSq_nonneg {d N₁ N₂ M L : ℕ} (w : ObsIdx d N₁ N₂ M L → ℝ) :
    0 ≤ empVecNormSq w := by
  unfold empVecNormSq empVecInner
  exact mul_nonneg (inv_nonneg.2 (by positivity))
    (Finset.sum_nonneg fun idx _ ↦ mul_self_nonneg (w idx))

/-- Expansion of `empVecNormSq (w - z)`. -/
theorem empVecNormSq_sub {d N₁ N₂ M L : ℕ} (w z : ObsIdx d N₁ N₂ M L → ℝ) :
    empVecNormSq (w - z) = empVecNormSq w - 2 * empVecInner w z + empVecNormSq z := by
  simp only [empVecNormSq, empVecInner, Pi.sub_apply]
  have hsum : (∑ idx : ObsIdx d N₁ N₂ M L, (w idx - z idx) * (w idx - z idx)) =
      (∑ idx, w idx * w idx) - 2 * (∑ idx, w idx * z idx) + ∑ idx, z idx * z idx := by
    calc (∑ idx : ObsIdx d N₁ N₂ M L, (w idx - z idx) * (w idx - z idx))
        = ∑ idx : ObsIdx d N₁ N₂ M L, (w idx * w idx - 2 * (w idx * z idx) + z idx * z idx) :=
          Finset.sum_congr rfl fun idx _ ↦ by ring
      _ = (∑ idx, w idx * w idx) - 2 * (∑ idx, w idx * z idx) + ∑ idx, z idx * z idx := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum]; ring

/-- Additivity of `empVecInner` in its first argument. -/
theorem empVecInner_add_left {d N₁ N₂ M L : ℕ} (w₁ w₂ z : ObsIdx d N₁ N₂ M L → ℝ) :
    empVecInner (w₁ + w₂) z = empVecInner w₁ z + empVecInner w₂ z := by
  simp only [empVecInner, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `empVecInner` in its first argument. -/
theorem empVecInner_smul_left {d N₁ N₂ M L : ℕ} (c : ℝ) (w z : ObsIdx d N₁ N₂ M L → ℝ) :
    empVecInner (c • w) z = c * empVecInner w z := by
  simp only [empVecInner, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

/-- Diagonal regularization operator $(\Lambda \boldsymbol{\varphi})_{pq} =
\lambda^{pq} \varphi^{pq}$ on $\prod_{p,q} \mathcal{H}_{K^{pq}}$. -/
noncomputable def empDiagPenaltyOp {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    (lam : SpeciesPair → ℝ) : ProdRKHS H →L[ℝ] ProdRKHS H :=
  let L_lin : ProdRKHS H →ₗ[ℝ] ProdRKHS H :=
    { toFun := fun φ ↦ WithLp.toLp 2 fun pq ↦ lam pq • φ pq
      map_add' := fun φ₁ φ₂ ↦ WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq ↦ by simp [smul_add])
      map_smul' := fun c φ ↦ WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq ↦ by
        simp [PiLp.smul_apply, smul_comm c (lam pq)]) }
  let C : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun pq ↦ |lam pq|)
  LinearMap.mkContinuous L_lin C fun φ ↦ by
    have hC : 0 ≤ C := (abs_nonneg (lam (0, 0))).trans
      (Finset.le_sup' (fun pq ↦ |lam pq|) (Finset.mem_univ (0, 0)))
    rw [PiLp.norm_eq_of_L2]
    calc Real.sqrt (∑ pq : SpeciesPair, ‖L_lin φ pq‖ ^ 2)
        ≤ Real.sqrt (∑ pq : SpeciesPair, (C * ‖φ pq‖) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun pq _ ↦ ?_)
          have h1 : ‖L_lin φ pq‖ ≤ C * ‖φ pq‖ := by
            have heq : L_lin φ pq = lam pq • φ pq := rfl
            rw [heq, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              (Finset.le_sup' (fun pq' ↦ |lam pq'|) (Finset.mem_univ pq)) (norm_nonneg _)
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C * ‖φ‖ := by
          simp_rw [mul_pow, ← Finset.mul_sum]
          rw [PiLp.norm_eq_of_L2, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

@[simp]
theorem empDiagPenaltyOp_apply {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    (lam : SpeciesPair → ℝ) (φ : ProdRKHS H) (pq : SpeciesPair) :
    (empDiagPenaltyOp lam φ) pq = lam pq • φ pq := by unfold empDiagPenaltyOp; rfl

/-! ### Empirical sampling operator $A_M$, adjoint $A_M^*$, and normal operator $B_M$ -/

section EmpiricalOperators

variable {d N₁ N₂ M L : ℕ} {R : ℝ} {H : SpeciesPair → Type*}
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

private lemma abs_extendZero_le_norm_ker (pq : SpeciesPair) (f : H pq) (r : ℝ) :
    |extendZero f r| ≤
      (if hr : r ∈ Set.Icc (0 : ℝ) R then ‖rkhsKer H pq ⟨r, hr⟩‖ else 0) * ‖f‖ := by
  by_cases hr : r ∈ Set.Icc (0 : ℝ) R
  · simp only [extendZero_of_mem f hr, hr, ↓reduceDIte, ← inner_rkhsKer_right pq f ⟨r, hr⟩]
    exact (abs_real_inner_le_norm f (rkhsKer H pq ⟨r, hr⟩)).trans (by rw [mul_comm])
  · simp [hr]

/-- Empirical forward sampling operator
$A_M : \prod_{p,q} \mathcal{H}_{K^{pq}} \toL[\mathbb{R}] (\mathrm{ObsIdx}\ d\ N_1\ N_2\ M\ L \to
\mathbb{R})$ mapping $\boldsymbol{\varphi}$ to
$(\mathcal{F}_{\boldsymbol{\varphi}}(\mathbf{X}^{(m,l)})_{i,\alpha})$ (`\eqref{finiterank}`). -/
noncomputable def empSamplingOp (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    ProdRKHS H →L[ℝ] (ObsIdx d N₁ N₂ M L → ℝ) :=
  let A_lin : ProdRKHS H →ₗ[ℝ] (ObsIdx d N₁ N₂ M L → ℝ) :=
    { toFun := fun φ idx ↦
        interactionForce (prodRKHSExtendZero φ) (Xdata idx.1.1 idx.1.2) idx.2.1 idx.2.2
      map_add' := fun φ₁ φ₂ ↦ funext fun idx ↦ by
        have hsum : prodRKHSExtendZero (φ₁ + φ₂) =
            prodRKHSExtendZero φ₁ + prodRKHSExtendZero φ₂ := by
          ext pq r; by_cases hr : r ∈ Set.Icc (0 : ℝ) R <;> simp [hr]
        simp [hsum, interactionForce_add]
      map_smul' := fun c φ ↦ funext fun idx ↦ by
        have hsmul : prodRKHSExtendZero (c • φ) = c • prodRKHSExtendZero φ := by
          ext pq r; by_cases hr : r ∈ Set.Icc (0 : ℝ) R <;> simp [hr]
        simp [hsmul, interactionForce_smul] }
  let kerWeight (j : ObsIdx d N₁ N₂ M L) (i' : AgentIdx N₁ N₂) : ℝ :=
    (if hr : pairDist (Xdata j.1.1 j.1.2) j.2.1 i' ∈ Set.Icc (0 : ℝ) R then
      ‖rkhsKer H (agentSpecies j.2.1, agentSpecies i') ⟨pairDist (Xdata j.1.1 j.1.2) j.2.1 i', hr⟩‖
    else 0) * |dispVec (Xdata j.1.1 j.1.2) j.2.1 i' j.2.2|
  let C : ℝ := ((totalAgents N₁ N₂ : ℝ)⁻¹) * ∑ j : ObsIdx d N₁ N₂ M L, ∑ i', kerWeight j i'
  have hkerWeight_nn (j : ObsIdx d N₁ N₂ M L) (i' : AgentIdx N₁ N₂) : 0 ≤ kerWeight j i' := by
    simp only [kerWeight]; split_ifs <;> positivity
  have hC : 0 ≤ C := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i' _ ↦ hkerWeight_nn j i')
  LinearMap.mkContinuous A_lin C fun φ ↦ by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg φ))]
    intro idx
    simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk, interactionForce_apply, PiLp.smul_apply,
      WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      Nat.abs_cast]
    have hidx_le :
        |∑ i' : AgentIdx N₁ N₂,
          prodRKHSExtendZero φ (agentSpecies idx.2.1, agentSpecies i')
            (pairDist (Xdata idx.1.1 idx.1.2) idx.2.1 i') *
          (dispVec (Xdata idx.1.1 idx.1.2) idx.2.1 i').ofLp idx.2.2| ≤
        (∑ j : ObsIdx d N₁ N₂ M L, ∑ i' : AgentIdx N₁ N₂, kerWeight j i') * ‖φ‖ := by
      calc _ ≤ ∑ i' : AgentIdx N₁ N₂,
            |prodRKHSExtendZero φ (agentSpecies idx.2.1, agentSpecies i')
              (pairDist (Xdata idx.1.1 idx.1.2) idx.2.1 i') *
            (dispVec (Xdata idx.1.1 idx.1.2) idx.2.1 i').ofLp idx.2.2| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i' : AgentIdx N₁ N₂, kerWeight idx i' * ‖φ‖ := by
              refine Finset.sum_le_sum fun i' _ ↦ ?_
              rw [abs_mul, prodRKHSExtendZero_apply]
              have h1 := (abs_extendZero_le_norm_ker
                  (agentSpecies idx.2.1, agentSpecies i')
                  (φ (agentSpecies idx.2.1, agentSpecies i'))
                  (pairDist (Xdata idx.1.1 idx.1.2) idx.2.1 i')).trans
                (mul_le_mul_of_nonneg_left
                  (PiLp.norm_apply_le φ (agentSpecies idx.2.1, agentSpecies i'))
                  (by split_ifs <;> positivity))
              calc _ ≤ ((if hr : pairDist (Xdata idx.1.1 idx.1.2) idx.2.1 i' ∈ Set.Icc (0 : ℝ) R
                    then ‖rkhsKer H (agentSpecies idx.2.1, agentSpecies i')
                      ⟨pairDist (Xdata idx.1.1 idx.1.2) idx.2.1 i', hr⟩‖
                    else 0) * ‖φ‖) *
                    |(dispVec (Xdata idx.1.1 idx.1.2) idx.2.1 i').ofLp idx.2.2| :=
                  mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
                _ = kerWeight idx i' * ‖φ‖ := by simp only [kerWeight]; ring
        _ = (∑ i' : AgentIdx N₁ N₂, kerWeight idx i') * ‖φ‖ := by rw [← Finset.sum_mul]
        _ ≤ (∑ j : ObsIdx d N₁ N₂ M L, ∑ i' : AgentIdx N₁ N₂, kerWeight j i') * ‖φ‖ :=
              mul_le_mul_of_nonneg_right
                (Finset.single_le_sum (f := fun j : ObsIdx d N₁ N₂ M L ↦ ∑ i', kerWeight j i')
                  (fun j _ ↦ Finset.sum_nonneg fun i' _ ↦ hkerWeight_nn j i')
                  (Finset.mem_univ idx)) (norm_nonneg φ)
    calc ((totalAgents N₁ N₂ : ℝ)⁻¹) * _
        ≤ ((totalAgents N₁ N₂ : ℝ)⁻¹) *
            ((∑ j : ObsIdx d N₁ N₂ M L, ∑ i' : AgentIdx N₁ N₂, kerWeight j i') * ‖φ‖) :=
          mul_le_mul_of_nonneg_left hidx_le (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = C * ‖φ‖ := by simp only [C]; ring

@[simp]
theorem empSamplingOp_apply (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (φ : ProdRKHS H) (m : Fin M) (l : Fin L) (i : AgentIdx N₁ N₂) (α : Fin d) :
    (empSamplingOp Xdata φ) ⟨⟨m, l⟩, ⟨i, α⟩⟩ =
      interactionForce (prodRKHSExtendZero φ) (Xdata m l) i α := by unfold empSamplingOp; rfl

/-- Explicit empirical adjoint operator
$A_M^* : (\mathrm{ObsIdx}\ d\ N_1\ N_2\ M\ L \to \mathbb{R}) \toL[\mathbb{R}]
\prod_{p,q} \mathcal{H}_{K^{pq}}$. -/
noncomputable def empSamplingOpAdjoint (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    (ObsIdx d N₁ N₂ M L → ℝ) →L[ℝ] ProdRKHS H :=
  let term (w : ObsIdx d N₁ N₂ M L → ℝ) (pq : SpeciesPair) (m : Fin M) (l : Fin L)
      (i i' : AgentIdx N₁ N₂) : H pq :=
    if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
      (∑ α : Fin d, dispVec (Xdata m l) i i' α * w ⟨⟨m, l⟩, ⟨i, α⟩⟩) •
        extendZeroKer H pq (pairDist (Xdata m l) i i')
    else 0
  let Adj_lin : (ObsIdx d N₁ N₂ M L → ℝ) →ₗ[ℝ] ProdRKHS H :=
    { toFun := fun w ↦ WithLp.toLp 2 fun pq ↦ ((L * M * totalAgents N₁ N₂ ^ 2 : ℝ)⁻¹) •
        ∑ m : Fin M, ∑ l : Fin L, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂, term w pq m l i i'
      map_add' := fun w₁ w₂ ↦ WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply, ← smul_add, ← Finset.sum_add_distrib]; congr 1
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
        simp only [term]; split_ifs
        · rw [← add_smul]; congr 1; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        · simp only [add_zero])
      map_smul' := fun c w ↦ WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq ↦ by
        have hterm_smul (m : Fin M) (l : Fin L) (i i' : AgentIdx N₁ N₂) :
            term (c • w) pq m l i i' = c • term w pq m l i i' := by
          simp only [term, Pi.smul_apply, smul_eq_mul]; split_ifs
          · rw [smul_smul]; congr 1; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ ↦ by ring
          · simp only [smul_zero]
        simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, hterm_smul,
          ← Finset.smul_sum, smul_comm c]) }
  let subKmax (pq : SpeciesPair) : ℝ := ∑ m : Fin M, ∑ l : Fin L,
    ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
      (∑ α : Fin d, |dispVec (Xdata m l) i i' α|) * ‖extendZeroKer H pq (pairDist (Xdata m l) i i')‖
  let Kmax : ℝ := ∑ pq : SpeciesPair, subKmax pq
  let C : ℝ := 2 * ((L * M * totalAgents N₁ N₂ ^ 2 : ℝ)⁻¹) * Kmax
  LinearMap.mkContinuous Adj_lin C fun w ↦ by
    have hsub_nn (pq' : SpeciesPair) : 0 ≤ subKmax pq' :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _)
    have hKmax : 0 ≤ Kmax := Finset.sum_nonneg fun pq' _ ↦ hsub_nn pq'
    have hcomp (pq : SpeciesPair) :
        ‖Adj_lin w pq‖ ≤ ((L * M * totalAgents N₁ N₂ ^ 2 : ℝ)⁻¹) * Kmax * ‖w‖ := by
      have heq : Adj_lin w pq = ((L * M * totalAgents N₁ N₂ ^ 2 : ℝ)⁻¹) •
          ∑ m : Fin M, ∑ l : Fin L, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
            term w pq m l i i' := rfl
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsum_le :
          ‖∑ m : Fin M, ∑ l : Fin L, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
            term w pq m l i i'‖ ≤ subKmax pq * ‖w‖ := by
        dsimp only [subKmax]; rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ ↦ ?_)
        simp only [term]; split_ifs
        · rw [norm_smul, Real.norm_eq_abs]
          have hα : |∑ α : Fin d, dispVec (Xdata m l) i i' α * w ⟨⟨m, l⟩, ⟨i, α⟩⟩| ≤
              (∑ α : Fin d, |dispVec (Xdata m l) i i' α|) * ‖w‖ := by
            rw [Finset.sum_mul]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w ⟨⟨m, l⟩, ⟨i, α⟩⟩) (abs_nonneg _)
          calc _ * ‖extendZeroKer H pq (pairDist (Xdata m l) i i')‖
              ≤ ((∑ α : Fin d, |dispVec (Xdata m l) i i' α|) * ‖w‖) *
                  ‖extendZeroKer H pq (pairDist (Xdata m l) i i')‖ :=
                mul_le_mul_of_nonneg_right hα (norm_nonneg _)
            _ = _ := by ring
        · rw [norm_zero]; positivity
      have hsub : subKmax pq ≤ Kmax :=
        Finset.single_le_sum (fun pq' _ ↦ hsub_nn pq') (Finset.mem_univ pq)
      rw [mul_assoc ((L * M * totalAgents N₁ N₂ ^ 2 : ℝ)⁻¹) Kmax ‖w‖]
      exact mul_le_mul_of_nonneg_left
        (hsum_le.trans (mul_le_mul_of_nonneg_right hsub (norm_nonneg w))) (by positivity)
    rw [PiLp.norm_eq_of_L2]
    have hcard :
        (∑ _pq : SpeciesPair, (((L * M * totalAgents N₁ N₂ ^ 2 : ℝ)⁻¹) * Kmax * ‖w‖) ^ 2) =
          (C * ‖w‖) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      simp only [C]; norm_num; ring
    calc Real.sqrt (∑ pq : SpeciesPair, ‖Adj_lin w pq‖ ^ 2)
        ≤ Real.sqrt (∑ _pq : SpeciesPair,
            (((L * M * totalAgents N₁ N₂ ^ 2 : ℝ)⁻¹) * Kmax * ‖w‖) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun pq _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hcomp pq) 2)
      _ = C * ‖w‖ := by rw [hcard, Real.sqrt_sq (by positivity)]

/-- Component evaluation of `empSamplingOpAdjoint`. -/
theorem empSamplingOpAdjoint_apply (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (w : ObsIdx d N₁ N₂ M L → ℝ) (pq : SpeciesPair) :
    (empSamplingOpAdjoint Xdata w) pq =
      ((L * M * totalAgents N₁ N₂ ^ 2 : ℝ)⁻¹) •
        ∑ m : Fin M, ∑ l : Fin L, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
            (∑ α : Fin d, dispVec (Xdata m l) i i' α * w ⟨⟨m, l⟩, ⟨i, α⟩⟩) •
              extendZeroKer H pq (pairDist (Xdata m l) i i')
          else 0 := by unfold empSamplingOpAdjoint; rfl

/-- Empirical adjoint identity: $\langle A_M \boldsymbol{\varphi}, \mathbf{w} \rangle =
\langle \boldsymbol{\varphi}, A_M^* \mathbf{w} \rangle_{\prod_{p,q} \mathcal{H}_{K^{pq}}}$. -/
theorem empVecInner_empSamplingOp_eq_inner_adjoint
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (φ : ProdRKHS H) (w : ObsIdx d N₁ N₂ M L → ℝ) :
    empVecInner (empSamplingOp Xdata φ) w = ⟪φ, empSamplingOpAdjoint Xdata w⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [empVecInner, empSamplingOp_apply, empSamplingOpAdjoint_apply, inner_smul_right,
    inner_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
  have hterm (m : Fin M) (l : Fin L) (i : AgentIdx N₁ N₂) :
      (∑ α : Fin d, interactionForce (prodRKHSExtendZero φ) (Xdata m l) i α * w ⟨⟨m, l⟩, ⟨i, α⟩⟩) =
      ((totalAgents N₁ N₂ : ℝ)⁻¹) * ∑ i' : AgentIdx N₁ N₂,
        (∑ α : Fin d, dispVec (Xdata m l) i i' α * w ⟨⟨m, l⟩, ⟨i, α⟩⟩) *
          prodRKHSExtendZero φ (agentSpecies i, agentSpecies i') (pairDist (Xdata m l) i i') := by
    simp only [interactionForce_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul, prodRKHSExtendZero_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
  have hrhs_swap :
      (∑ pq : SpeciesPair, ∑ m : Fin M, ∑ l : Fin L, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
        ⟪φ pq, if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
          (∑ α : Fin d, dispVec (Xdata m l) i i' α * w ⟨⟨m, l⟩, ⟨i, α⟩⟩) •
            extendZeroKer H pq (pairDist (Xdata m l) i i') else 0⟫_ℝ) =
      ∑ m : Fin M, ∑ l : Fin L, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
        (∑ α : Fin d, dispVec (Xdata m l) i i' α * w ⟨⟨m, l⟩, ⟨i, α⟩⟩) *
          prodRKHSExtendZero φ (agentSpecies i, agentSpecies i') (pairDist (Xdata m l) i i') := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Fintype.sum_prod_type]
    rcases i with i | i <;> rcases i' with i' | i' <;> simp [Fin.sum_univ_two, inner_smul_right]
  conv_rhs =>
    arg 2
    rw [← Fintype.sum_prod_type (f := fun pq : SpeciesPair ↦
      ∑ m, ∑ l, ∑ i, ∑ i', ⟪φ.ofLp pq,
        if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
          (∑ α, (dispVec (Xdata m l) i i').ofLp α * w ((m, l), i, α)) •
            extendZeroKer H pq (pairDist (Xdata m l) i i') else 0⟫)]
    rw [hrhs_swap]
  simp_rw [hterm, ← Finset.mul_sum]
  have hscale : ((M * L * totalAgents N₁ N₂ : ℝ)⁻¹) * ((totalAgents N₁ N₂ : ℝ)⁻¹) =
      ((L * M * totalAgents N₁ N₂ ^ 2 : ℝ)⁻¹) := by rw [← mul_inv]; congr 1; ring
  rw [← mul_assoc, hscale]

/-- Empirical normal operator $B_M = A_M^* A_M : \prod_{p,q} \mathcal{H}_{K^{pq}} \toL[\mathbb{R}]
\prod_{p,q} \mathcal{H}_{K^{pq}}$. -/
noncomputable def empNormalOp (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    ProdRKHS H →L[ℝ] ProdRKHS H :=
  (empSamplingOpAdjoint Xdata).comp (empSamplingOp Xdata)

/-- Unfolding equation for `empNormalOp` as `A_M^* ∘ A_M`. -/
theorem empNormalOp_def (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    empNormalOp (H := H) Xdata = (empSamplingOpAdjoint Xdata).comp (empSamplingOp Xdata) := by
  unfold empNormalOp; rfl

/-- Explicit component formula for `empNormalOp`. -/
theorem empNormalOp_apply (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (φ : ProdRKHS H) (pq : SpeciesPair) :
    (empNormalOp Xdata φ) pq =
      ((L * M * totalAgents N₁ N₂ ^ 3 : ℝ)⁻¹) •
        ∑ m : Fin M, ∑ l : Fin L, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
            (∑ i'' : AgentIdx N₁ N₂,
              prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'')
                (pairDist (Xdata m l) i i'') *
                inner ℝ (dispVec (Xdata m l) i i') (dispVec (Xdata m l) i i'')) •
              extendZeroKer H pq (pairDist (Xdata m l) i i')
          else 0 := by
  simp only [empNormalOp, ContinuousLinearMap.comp_apply, empSamplingOpAdjoint_apply,
    empSamplingOp_apply, interactionForce_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul]
  have hterm (m : Fin M) (l : Fin L) (i i' : AgentIdx N₁ N₂) :
      (if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
        (∑ α : Fin d, (dispVec (Xdata m l) i i').ofLp α *
          (((totalAgents N₁ N₂ : ℝ)⁻¹) *
            ∑ i'' : AgentIdx N₁ N₂,
              prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'')
                (pairDist (Xdata m l) i i'') *
              (dispVec (Xdata m l) i i'').ofLp α)) •
          extendZeroKer H pq (pairDist (Xdata m l) i i')
      else 0) =
      ((totalAgents N₁ N₂ : ℝ)⁻¹) •
        (if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
          (∑ i'' : AgentIdx N₁ N₂,
            prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'')
              (pairDist (Xdata m l) i i'') *
              inner ℝ (dispVec (Xdata m l) i i') (dispVec (Xdata m l) i i'')) •
            extendZeroKer H pq (pairDist (Xdata m l) i i')
        else 0) := by
    split_ifs
    · rw [smul_smul]; congr 1
      simp_rw [← mul_assoc, mul_comm _ ((totalAgents N₁ N₂ : ℝ)⁻¹), mul_assoc, ← Finset.mul_sum]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i'' _ ↦ ?_
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]; ring
    · simp only [smul_zero]
  simp_rw [hterm, ← Finset.smul_sum]; rw [smul_smul]; congr 1; rw [← mul_inv]; congr 1; ring

/-- Inner-product identity $\langle \boldsymbol{\psi}, B_M \boldsymbol{\varphi} \rangle =
\langle A_M \boldsymbol{\psi}, A_M \boldsymbol{\varphi} \rangle$. -/
theorem inner_empNormalOp_right (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (ψ φ : ProdRKHS H) :
    ⟪ψ, empNormalOp Xdata φ⟫_ℝ =
      empVecInner (empSamplingOp Xdata ψ) (empSamplingOp Xdata φ) := by
  rw [empNormalOp, ContinuousLinearMap.comp_apply, ← empVecInner_empSamplingOp_eq_inner_adjoint]

/-- Quadratic-form identity $\langle \boldsymbol{\varphi}, B_M \boldsymbol{\varphi} \rangle =
\|A_M \boldsymbol{\varphi}\|^2$. -/
theorem inner_empNormalOp_self (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (φ : ProdRKHS H) :
    ⟪φ, empNormalOp Xdata φ⟫_ℝ = empVecNormSq (empSamplingOp Xdata φ) :=
  inner_empNormalOp_right Xdata φ φ

/-- Self-adjointness of `empNormalOp`. -/
theorem empNormalOp_isSymmetric (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    IsSelfAdjoint (empNormalOp (H := H) Xdata) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro ψ φ
  change ⟪empNormalOp Xdata ψ, φ⟫_ℝ = ⟪ψ, empNormalOp Xdata φ⟫_ℝ
  rw [real_inner_comm, inner_empNormalOp_right, inner_empNormalOp_right, empVecInner_comm]

/-- Positivity of `empNormalOp` on $\prod_{p,q} \mathcal{H}_{K^{pq}}$. -/
theorem empNormalOp_isPositive (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    (empNormalOp (H := H) Xdata).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
    (empNormalOp_isSymmetric (H := H) Xdata), fun φ ↦ ?_⟩
  change 0 ≤ ⟪empNormalOp Xdata φ, φ⟫_ℝ
  rw [real_inner_comm, inner_empNormalOp_self]; exact empVecNormSq_nonneg _

/-! ### Empirical regularized risk (`\eqref{regularizedrisk1}`) & KRR minimizer (`\eqref{em}`) -/

/-- Regularized empirical least-squares risk functional (`\eqref{regularizedrisk1}`):
$\mathcal{E}^{\lambda, M}(\boldsymbol{\varphi}) = \|A_M \boldsymbol{\varphi} - \mathbb{Z}\|^2 +
\sum_{p,q} \lambda^{pq} \|\varphi^{pq}\|_{\mathcal{H}_{K^{pq}}}^2$. -/
noncomputable def empiricalRisk (lam : SpeciesPair → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) (φ : ProdRKHS H) : ℝ :=
  empVecNormSq (empSamplingOp Xdata φ - Zdata) + ∑ pq : SpeciesPair, lam pq * ‖φ pq‖ ^ 2

/-- Unfolding equation for `empiricalRisk`. -/
theorem empiricalRisk_def (lam : SpeciesPair → ℝ) (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) (φ : ProdRKHS H) :
    empiricalRisk lam Xdata Zdata φ =
      empVecNormSq (empSamplingOp Xdata φ - Zdata) + ∑ pq : SpeciesPair, lam pq * ‖φ pq‖ ^ 2 := by
  unfold empiricalRisk; rfl

private lemma empiricalRisk_add_sub (lam : SpeciesPair → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) (φ ψ : ProdRKHS H) :
    empiricalRisk lam Xdata Zdata (φ + ψ) - empiricalRisk lam Xdata Zdata φ =
      2 * ⟪(empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) φ -
        empSamplingOpAdjoint (H := H) Xdata Zdata, ψ⟫_ℝ +
        (empVecNormSq (empSamplingOp Xdata ψ) + ∑ pq : SpeciesPair, lam pq * ‖ψ pq‖ ^ 2) := by
  have hdiff : empSamplingOp Xdata (φ + ψ) - Zdata =
      (empSamplingOp Xdata φ - Zdata) - (-(empSamplingOp Xdata ψ)) := by
    rw [map_add, sub_neg_eq_add]; abel
  have hneg_sq :
      empVecNormSq (-(empSamplingOp Xdata ψ)) = empVecNormSq (empSamplingOp Xdata ψ) := by
    simp [empVecNormSq, empVecInner]
  have hneg_in : empVecInner (empSamplingOp Xdata φ - Zdata) (-(empSamplingOp Xdata ψ)) =
      -empVecInner (empSamplingOp Xdata φ - Zdata) (empSamplingOp Xdata ψ) := by
    rw [empVecInner_comm, ← neg_one_smul ℝ (empSamplingOp Xdata ψ), empVecInner_smul_left,
      empVecInner_comm]; ring
  have hlin_in : empVecInner (empSamplingOp Xdata φ - Zdata) (empSamplingOp Xdata ψ) =
      ⟪empNormalOp Xdata φ - empSamplingOpAdjoint Xdata Zdata, ψ⟫_ℝ := by
    have hsub : empVecInner (empSamplingOp Xdata φ - Zdata) (empSamplingOp Xdata ψ) =
        empVecInner (empSamplingOp Xdata ψ) (empSamplingOp Xdata φ) -
          empVecInner (empSamplingOp Xdata ψ) Zdata := by
      rw [sub_eq_add_neg, empVecInner_add_left, ← neg_one_smul ℝ Zdata, empVecInner_smul_left,
        empVecInner_comm (empSamplingOp Xdata φ), empVecInner_comm Zdata]; ring
    rw [hsub, ← inner_empNormalOp_right Xdata ψ φ,
      empVecInner_empSamplingOp_eq_inner_adjoint Xdata ψ Zdata]
    rw [← inner_sub_right, real_inner_comm]
  have hpen : (∑ pq : SpeciesPair, lam pq * ‖(φ + ψ) pq‖ ^ 2) -
      (∑ pq : SpeciesPair, lam pq * ‖φ pq‖ ^ 2) =
      2 * ⟪empDiagPenaltyOp lam φ, ψ⟫_ℝ + ∑ pq : SpeciesPair, lam pq * ‖ψ pq‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    simp only [PiLp.add_apply, norm_add_sq_real, empDiagPenaltyOp_apply, inner_smul_left,
      RCLike.conj_to_real]; ring
  have hsub_inner :
      ⟪(empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) φ -
        empSamplingOpAdjoint (H := H) Xdata Zdata, ψ⟫_ℝ =
      ⟪empNormalOp Xdata φ - empSamplingOpAdjoint Xdata Zdata, ψ⟫_ℝ +
        ⟪empDiagPenaltyOp lam φ, ψ⟫_ℝ := by
    have heq : (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) φ -
        empSamplingOpAdjoint (H := H) Xdata Zdata =
        (empNormalOp Xdata φ - empSamplingOpAdjoint Xdata Zdata) +
          empDiagPenaltyOp lam φ := by simp only [add_apply]; abel
    rw [heq, inner_add_left]
  simp only [empiricalRisk]
  rw [hdiff, empVecNormSq_sub, hneg_sq, hneg_in, hlin_in]; linarith [hpen, hsub_inner]

/-- Coercivity and invertibility (`IsUnit`) of $B_M + \Lambda$ when $\lambda^{pq} > 0$ for all
$(p, q)$. -/
theorem isUnit_empNormalOp_add_empDiagPenaltyOp
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq) :
    IsUnit (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) := by
  let c : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty lam
  have hc : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun pq _ ↦ hlam pq
  refine ContinuousLinearMap.isUnit_of_coercive _ hc fun φ ↦ ?_
  rw [RCLike.re_to_real, add_apply, inner_add_left]
  have h1 : 0 ≤ ⟪empNormalOp Xdata φ, φ⟫_ℝ :=
    (empNormalOp_isPositive (H := H) Xdata).inner_nonneg_left φ
  have h2 : c * ‖φ‖ ^ 2 ≤ ⟪empDiagPenaltyOp lam φ, φ⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun pq _ ↦ ?_
    simp only [empDiagPenaltyOp_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ pq)) (sq_nonneg _)
  linarith

/-- Normal-equation characterization of global minimizers of $\mathcal{E}^{\lambda, M}$:
for $\lambda^{pq} > 0$, $\boldsymbol{\varphi}$ minimizes $\mathcal{E}^{\lambda, M}$ iff
$(B_M + \Lambda)\boldsymbol{\varphi} = A_M^* \mathbb{Z}$. -/
theorem isMin_empiricalRisk_pos_iff (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) (φ : ProdRKHS H) :
    (∀ ψ : ProdRKHS H, empiricalRisk lam Xdata Zdata φ ≤ empiricalRisk lam Xdata Zdata ψ) ↔
      (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) φ =
        empSamplingOpAdjoint (H := H) Xdata Zdata := by
  constructor
  · intro hmin; by_contra hr
    set r := (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) φ -
      empSamplingOpAdjoint (H := H) Xdata Zdata
    have hr_pos : 0 < ‖r‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hr)) 2
    set Q := empVecNormSq (empSamplingOp Xdata r) + ∑ pq : SpeciesPair, lam pq * ‖r pq‖ ^ 2
    have hQ : 0 ≤ Q := add_nonneg (empVecNormSq_nonneg _)
      (Finset.sum_nonneg fun pq _ ↦ mul_nonneg (hlam pq).le (sq_nonneg _))
    set t := ‖r‖ ^ 2 / (Q + 1)
    have hstep := empiricalRisk_add_sub lam Xdata Zdata φ ((-t) • r)
    have hmin_t : 0 ≤ empiricalRisk lam Xdata Zdata (φ + (-t) • r) -
        empiricalRisk lam Xdata Zdata φ := sub_nonneg.2 (hmin _)
    have hin_t : ⟪r, (-t) • r⟫_ℝ = -t * ‖r‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hQ_t : empVecNormSq (empSamplingOp Xdata ((-t) • r)) +
        ∑ pq : SpeciesPair, lam pq * ‖((-t) • r) pq‖ ^ 2 = t ^ 2 * Q := by
      simp only [Q, map_smul, empVecNormSq, empVecInner_smul_left, PiLp.smul_apply, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [mul_left_comm (lam _)]
      rw [empVecInner_comm (empSamplingOp Xdata r), empVecInner_smul_left, ← Finset.mul_sum]; ring
    rw [hin_t, hQ_t] at hstep
    have hmul := mul_le_mul_of_nonneg_left (hstep ▸ hmin_t) (by linarith : 0 ≤ Q + 1)
    have hcancel : (Q + 1) * (2 * (-t * ‖r‖ ^ 2) + t ^ 2 * Q) =
        -((‖r‖ ^ 2) ^ 2 * (Q + 2) / (Q + 1)) := by simp only [t]; field_simp; ring
    rw [hcancel, mul_zero] at hmul
    have hnum_pos : 0 < (‖r‖ ^ 2) ^ 2 * (Q + 2) / (Q + 1) := by positivity
    linarith
  · intro heq ψ
    have hstep := empiricalRisk_add_sub lam Xdata Zdata φ (ψ - φ)
    rw [add_sub_cancel, heq, sub_self, inner_zero_left, mul_zero, zero_add] at hstep
    have hquad : 0 ≤ empVecNormSq (empSamplingOp Xdata (ψ - φ)) +
        ∑ pq : SpeciesPair, lam pq * ‖(ψ - φ) pq‖ ^ 2 :=
      add_nonneg (empVecNormSq_nonneg _)
        (Finset.sum_nonneg fun pq _ ↦ mul_nonneg (hlam pq).le (sq_nonneg _))
    linarith

/-- Regularized Kernel Ridge Regression (KRR) estimator
$\boldsymbol{\varphi}_{\prod_{p,q} \mathcal{H}_{K^{pq}}}^{\lambda, M} =
(B_M + \Lambda)^{-1} A_M^* \mathbb{Z}_{\sigma^2, M}$ (`\eqref{em}`). -/
noncomputable def krrEstimator (lam : SpeciesPair → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) : ProdRKHS H :=
  Ring.inverse (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam)
    (empSamplingOpAdjoint (H := H) Xdata Zdata)

/-- Unfolding equation for `krrEstimator`. -/
theorem krrEstimator_def (lam : SpeciesPair → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    krrEstimator (H := H) lam Xdata Zdata =
      Ring.inverse (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam)
        (empSamplingOpAdjoint (H := H) Xdata Zdata) := by unfold krrEstimator; rfl

/-- Additivity of `krrEstimator` in the observation vector `Zdata`. -/
theorem krrEstimator_add (lam : SpeciesPair → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (Z₁ Z₂ : ObsIdx d N₁ N₂ M L → ℝ) :
    krrEstimator (H := H) lam Xdata (Z₁ + Z₂) =
      krrEstimator (H := H) lam Xdata Z₁ + krrEstimator (H := H) lam Xdata Z₂ := by
  simp only [krrEstimator_def, map_add]

/-- `krrEstimator` satisfies the normal equation $(B_M + \Lambda)\boldsymbol{\varphi} =
A_M^* \mathbb{Z}$ when $\lambda^{pq} > 0$. -/
theorem krrEstimator_normalEq (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam)
        (krrEstimator lam Xdata Zdata) = empSamplingOpAdjoint (H := H) Xdata Zdata := by
  have hunit := isUnit_empNormalOp_add_empDiagPenaltyOp (H := H) Xdata hlam
  change ((empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) *
    Ring.inverse (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam))
    (empSamplingOpAdjoint (H := H) Xdata Zdata) = empSamplingOpAdjoint (H := H) Xdata Zdata
  rw [Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]

/-- Uniqueness of solutions to the regularized KRR normal equation. -/
theorem eq_krrEstimator_of_normalEq (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq) (Zdata : ObsIdx d N₁ N₂ M L → ℝ)
    {φ : ProdRKHS H} (hφ : (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) φ =
      empSamplingOpAdjoint (H := H) Xdata Zdata) : φ = krrEstimator lam Xdata Zdata := by
  have hunit := isUnit_empNormalOp_add_empDiagPenaltyOp (H := H) Xdata hlam
  calc φ = (1 : ProdRKHS H →L[ℝ] ProdRKHS H) φ := rfl
    _ = (Ring.inverse (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) *
          (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam)) φ := by
        rw [Ring.inverse_mul_cancel _ hunit]
    _ = Ring.inverse (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam)
          ((empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) φ) := rfl
    _ = krrEstimator lam Xdata Zdata := by rw [hφ, krrEstimator]

/-- Existence and uniqueness of the global KRR minimizer (`\eqref{em}`) for $\lambda^{pq} > 0$. -/
theorem existsUnique_isMin_empiricalRisk_pos
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    ∃! φ : ProdRKHS H,
      ∀ ψ : ProdRKHS H, empiricalRisk lam Xdata Zdata φ ≤ empiricalRisk lam Xdata Zdata ψ := by
  refine ⟨krrEstimator lam Xdata Zdata,
    (isMin_empiricalRisk_pos_iff Xdata hlam Zdata _).2
      (krrEstimator_normalEq Xdata hlam Zdata),
    fun φ hφ ↦ eq_krrEstimator_of_normalEq Xdata hlam Zdata
      ((isMin_empiricalRisk_pos_iff Xdata hlam Zdata φ).1 hφ)⟩

end EmpiricalOperators

/-! ### Representer theorem & covariance factorization (`\eqref{id}`) -/

/-- Flattened pair-observation index $((m, \ell), (i, i'))$ of cardinality $M L N^2$. -/
abbrev PairIdx (N₁ N₂ M L : ℕ) : Type := (Fin M × Fin L) × (AgentIdx N₁ N₂ × AgentIdx N₁ N₂)

/-- Block-diagonal displacement design matrix $\mathbf{r}_{\mathbb{X}_M}^{pq} \in
\mathbb{R}^{dNML \times MLN^2}$ keeping only pairs in $\mathcal{N}_{pq}$. -/
noncomputable def dispDesignMatrix {d N₁ N₂ M L : ℕ}
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) :
    Matrix (ObsIdx d N₁ N₂ M L) (PairIdx N₁ N₂ M L) ℝ :=
  Matrix.of fun ⟨⟨m, l⟩, ⟨i, α⟩⟩ ⟨⟨m', l'⟩, ⟨j, j'⟩⟩ ↦
    if (m, l) = (m', l') ∧ i = j ∧ agentSpecies i = pq.1 ∧ agentSpecies j' = pq.2 then
      dispVec (Xdata m l) i j' α else 0

/-- Unfolding equation for `dispDesignMatrix`. -/
theorem dispDesignMatrix_def {d N₁ N₂ M L : ℕ}
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) :
    dispDesignMatrix Xdata pq = Matrix.of fun ⟨⟨m, l⟩, ⟨i, α⟩⟩ ⟨⟨m', l'⟩, ⟨j, j'⟩⟩ ↦
      if (m, l) = (m', l') ∧ i = j ∧ agentSpecies i = pq.1 ∧ agentSpecies j' = pq.2 then
        dispVec (Xdata m l) i j' α else 0 := by unfold dispDesignMatrix; rfl

/-- Pairwise kernel Gram matrix $K^{pq}(r_{\mathbb{X}_M}^{pq}, r_{\mathbb{X}_M}^{pq})$
restricted to pairs in $\mathcal{N}_{pq}$. -/
noncomputable def pairKernelMatrix {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) :
    Matrix (PairIdx N₁ N₂ M L) (PairIdx N₁ N₂ M L) ℝ :=
  Matrix.of fun ⟨⟨m, l⟩, ⟨i, i'⟩⟩ ⟨⟨m', l'⟩, ⟨j, j'⟩⟩ ↦
    if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 ∧
        agentSpecies j = pq.1 ∧ agentSpecies j' = pq.2 then
      K pq (pairDist (Xdata m l) i i') (pairDist (Xdata m' l') j j') else 0

/-- Unfolding equation for `pairKernelMatrix`. -/
theorem pairKernelMatrix_def {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) :
    pairKernelMatrix K Xdata pq = Matrix.of fun ⟨⟨m, l⟩, ⟨i, i'⟩⟩ ⟨⟨m', l'⟩, ⟨j, j'⟩⟩ ↦
      if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 ∧
          agentSpecies j = pq.1 ∧ agentSpecies j' = pq.2 then
        K pq (pairDist (Xdata m l) i i') (pairDist (Xdata m' l') j j') else 0 := by
  unfold pairKernelMatrix; rfl

section Representer

variable {d N₁ N₂ M L : ℕ} {R : ℝ} (H : SpeciesPair → Type*)
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

private lemma rkhsFeature_eq_extendZeroKer (pq : SpeciesPair) (r : ℝ) :
    rkhsFeature H pq r = extendZeroKer H pq r := by
  by_cases hr : r ∈ Set.Icc (0 : ℝ) R <;> simp [hr]

private lemma rkhsKernelExtendZero_eq_inner (pq : SpeciesPair) (r' r : ℝ) :
    rkhsKernelExtendZero H pq r' r = ⟪extendZeroKer H pq r', extendZeroKer H pq r⟫_ℝ := by
  rw [rkhsKernelExtendZero_def, rkhsFeature_eq_extendZeroKer, rkhsFeature_eq_extendZeroKer]

private lemma dispDesign_pairKernel_dispDesign_entry
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair)
    (m m' : Fin M) (l l' : Fin L) (i j : AgentIdx N₁ N₂) (α β : Fin d) :
    (dispDesignMatrix Xdata pq * pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq *
        (dispDesignMatrix Xdata pq)ᵀ) ⟨⟨m, l⟩, ⟨i, α⟩⟩ ⟨⟨m', l'⟩, ⟨j, β⟩⟩ =
      if agentSpecies i = pq.1 ∧ agentSpecies j = pq.1 then
        ∑ i' : AgentIdx N₁ N₂, ∑ j' : AgentIdx N₁ N₂,
          if agentSpecies i' = pq.2 ∧ agentSpecies j' = pq.2 then
            dispVec (Xdata m l) i i' α *
              rkhsKernelExtendZero H pq (pairDist (Xdata m l) i i')
                (pairDist (Xdata m' l') j j') * dispVec (Xdata m' l') j j' β
          else 0
      else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dispDesignMatrix, pairKernelMatrix,
    Matrix.of_apply]
  have hy_eq (x : PairIdx N₁ N₂ M L) :
      (∑ y : PairIdx N₁ N₂ M L,
        (if (m, l) = y.1 ∧ i = y.2.1 ∧ agentSpecies i = pq.1 ∧ agentSpecies y.2.2 = pq.2 then
          dispVec (Xdata m l) i y.2.2 α else 0) *
        (if agentSpecies y.2.1 = pq.1 ∧ agentSpecies y.2.2 = pq.2 ∧
            agentSpecies x.2.1 = pq.1 ∧ agentSpecies x.2.2 = pq.2 then
          rkhsKernelExtendZero H pq (pairDist (Xdata y.1.1 y.1.2) y.2.1 y.2.2)
            (pairDist (Xdata x.1.1 x.1.2) x.2.1 x.2.2) else 0)) =
      ∑ i' : AgentIdx N₁ N₂,
        if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 ∧
            agentSpecies x.2.1 = pq.1 ∧ agentSpecies x.2.2 = pq.2 then
          dispVec (Xdata m l) i i' α * rkhsKernelExtendZero H pq (pairDist (Xdata m l) i i')
            (pairDist (Xdata x.1.1 x.1.2) x.2.1 x.2.2) else 0 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun i' _ ↦ ?_
          simp only [true_and]
          by_cases hi : agentSpecies i = pq.1 <;> by_cases hi' : agentSpecies i' = pq.2 <;>
            by_cases hx1 : agentSpecies x.2.1 = pq.1 <;>
            by_cases hx2 : agentSpecies x.2.2 = pq.2 <;> simp [hi, hi', hx1, hx2]
        · intro b _ hb; simp [Ne.symm hb]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro b _ hb; simp [Ne.symm hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hy_eq, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m']
  · rw [Finset.sum_eq_single l']
    · rw [Finset.sum_eq_single j]
      · split_ifs with hij
        · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
          simp only [hij.1, hij.2, true_and]
          by_cases hi' : agentSpecies i' = pq.2 <;> by_cases hj' : agentSpecies j' = pq.2 <;>
            simp only [hi', hj', and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
        · simp only [not_and] at hij
          by_cases hi : agentSpecies i = pq.1
          · have hj := hij hi; simp [hj]
          · simp [hi]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Covariance factorization identity (`\eqref{id}`):
$\sum_{p,q} \mathbf{r}_{\mathbb{X}_M}^{pq} K^{pq}(r_{\mathbb{X}_M}^{pq}, r_{\mathbb{X}_M}^{pq})
(\mathbf{r}_{\mathbb{X}_M}^{pq})^T = N^2 K_{\mathcal{F}_{\boldsymbol{\phi}}}(\mathbb{X}_M,
\mathbb{X}_M)$. -/
theorem sum_dispDesignMatrix_mul_pairKernelMatrix_eq_nsq_datasetForceCov
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    ∑ pq : SpeciesPair, dispDesignMatrix Xdata pq *
        pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq * (dispDesignMatrix Xdata pq)ᵀ =
      ((totalAgents N₁ N₂ : ℝ) ^ 2) • datasetForceCov (rkhsKernelExtendZero H) Xdata := by
  ext ⟨⟨m, l⟩, ⟨i, α⟩⟩ ⟨⟨m', l'⟩, ⟨j, β⟩⟩
  simp only [Matrix.sum_apply, dispDesign_pairKernel_dispDesign_entry, Matrix.smul_apply,
    datasetForceCov_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
  rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
  · have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := by
      simp only [totalAgents_def, Nat.cast_add]
      linarith [show (0 : ℝ) < N₁ from Nat.cast_pos.2 i₁.pos]
    simp only [agentSpecies_inl, ↓reduceIte, zero_ne_one, and_false, and_true, add_zero, zero_add,
      Fintype.sum_sum_type, agentSpecies_inr, one_ne_zero, sum_const_zero, forceCovBlock_inl_inl,
      speciesForceCov_def, one_div]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hN_pos.ne'), one_mul]
    congr 1 <;> (refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)
  · simp [forceCovBlock_inl_inr]
  · simp [forceCovBlock_inr_inl]
  · have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := by
      simp only [totalAgents_def, Nat.cast_add]
      linarith [show (0 : ℝ) < N₂ from Nat.cast_pos.2 i₂.pos]
    simp only [agentSpecies_inr, ↓reduceIte, one_ne_zero, and_false, and_true, zero_add, add_zero,
      Fintype.sum_sum_type, agentSpecies_inl, zero_ne_one, sum_const_zero, forceCovBlock_inr_inr,
      speciesForceCov_def, one_div]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hN_pos.ne'), one_mul]
    congr 1 <;> (refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)

/-- Single-species-pair empirical force covariance matrix
$\frac{1}{N^2} \mathbf{r}_{\mathbb{X}_M}^{pq}
K^{pq}(r_{\mathbb{X}_M}^{pq}, r_{\mathbb{X}_M}^{pq}) (\mathbf{r}_{\mathbb{X}_M}^{pq})^T$
(`\eqref{id}`). -/
noncomputable def pairForceCov (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) :
    Matrix (ObsIdx d N₁ N₂ M L) (ObsIdx d N₁ N₂ M L) ℝ :=
  ((totalAgents N₁ N₂ : ℝ)⁻¹ ^ 2) • (dispDesignMatrix Xdata pq *
    pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq * (dispDesignMatrix Xdata pq)ᵀ)

/-- Unfolding equation for `pairForceCov`. -/
theorem pairForceCov_def (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) :
    pairForceCov H Xdata pq = ((totalAgents N₁ N₂ : ℝ)⁻¹ ^ 2) • (dispDesignMatrix Xdata pq *
      pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq * (dispDesignMatrix Xdata pq)ᵀ) := by
  unfold pairForceCov; rfl

/-- Positive semidefiniteness of `pairForceCov H Xdata pq`. -/
theorem posSemidef_pairForceCov (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) :
    (pairForceCov H Xdata pq).PosSemidef := by
  let feat (p : PairIdx N₁ N₂ M L) : H pq :=
    if agentSpecies p.2.1 = pq.1 ∧ agentSpecies p.2.2 = pq.2 then
      extendZeroKer H pq (pairDist (Xdata p.1.1 p.1.2) p.2.1 p.2.2) else 0
  have hentry (p q : PairIdx N₁ N₂ M L) :
      pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq p q = ⟪feat p, feat q⟫_ℝ := by
    rcases p with ⟨⟨m, l⟩, ⟨i, i'⟩⟩; rcases q with ⟨⟨m', l'⟩, ⟨j, j'⟩⟩
    simp only [pairKernelMatrix, Matrix.of_apply, feat, rkhsKernelExtendZero_eq_inner]
    by_cases h1 : agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2
    · by_cases h2 : agentSpecies j = pq.1 ∧ agentSpecies j' = pq.2
      · simp [h1.1, h1.2, h2.1, h2.2]
      · simp [h1.1, h1.2, h2]
    · have hn : ¬(agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 ∧
          agentSpecies j = pq.1 ∧ agentSpecies j' = pq.2) := fun h ↦ h1 ⟨h.1, h.2.1⟩
      simp [h1, hn]
  have hK : (pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun u ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext p q; simp only [Matrix.transpose_apply, hentry]; exact real_inner_comm _ _
    · have hquad : star u ⬝ᵥ (pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq *ᵥ u) =
          ‖∑ p : PairIdx N₁ N₂ M L, u p • feat p‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [dotProduct, Matrix.mulVec, hentry, star_trivial, sum_inner, inner_sum,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [real_inner_comm (feat p) (feat q)]; ring
      rw [hquad]; exact sq_nonneg _
  have hDKD : (dispDesignMatrix Xdata pq * pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq *
      (dispDesignMatrix Xdata pq)ᵀ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun w ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have hKT : (pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq)ᵀ =
          pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq := by
        simpa [Matrix.IsHermitian] using hK.1
      rw [hKT]
    · rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simpa using hK.dotProduct_mulVec_nonneg ((dispDesignMatrix Xdata pq)ᵀ *ᵥ w)
  rw [pairForceCov_def]; exact hDKD.smul (by positivity)

/-- Decomposition of `datasetForceCov` as the sum of the four `pairForceCov` blocks
(`\eqref{id}`). -/
theorem sum_pairForceCov_eq_datasetForceCov (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    ∑ pq : SpeciesPair, pairForceCov H Xdata pq =
      datasetForceCov (rkhsKernelExtendZero H) Xdata := by
  by_cases hN : totalAgents N₁ N₂ = 0
  · rw [totalAgents_def] at hN
    have hN₁ : N₁ = 0 := by omega
    have hN₂ : N₂ = 0 := by omega
    subst hN₁ hN₂; ext ⟨_, ⟨i, _⟩⟩ _; exact i.elim Fin.elim0 Fin.elim0
  · have hN_ne : (totalAgents N₁ N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    simp only [pairForceCov_def, ← Finset.smul_sum,
      sum_dispDesignMatrix_mul_pairKernelMatrix_eq_nsq_datasetForceCov, smul_smul, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hN_ne), one_smul]

/-- Finite-dimensional RKHS representer element $\boldsymbol{\varphi}_{\hat c} \in
\prod_{p,q} \mathcal{H}_{K^{pq}}$ spanned by $\{K_{r_{ii'}^{(m,l)}}^{pq} :
(i, i') \in \mathcal{N}_{pq}\}$. -/
noncomputable def representerElement (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (c : SpeciesPair → PairIdx N₁ N₂ M L → ℝ) : ProdRKHS H :=
  WithLp.toLp 2 fun pq ↦
    ∑ m : Fin M, ∑ l : Fin L, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
      if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
        c pq ⟨⟨m, l⟩, ⟨i, i'⟩⟩ • extendZeroKer H pq (pairDist (Xdata m l) i i') else 0

/-- Unfolding equation for `representerElement`. -/
theorem representerElement_def (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (c : SpeciesPair → PairIdx N₁ N₂ M L → ℝ) :
    representerElement H Xdata c = WithLp.toLp 2 fun pq ↦
      ∑ m : Fin M, ∑ l : Fin L, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
        if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
          c pq ⟨⟨m, l⟩, ⟨i, i'⟩⟩ • extendZeroKer H pq (pairDist (Xdata m l) i i') else 0 := by
  unfold representerElement; rfl

/-- Heterogeneous regularized empirical force covariance matrix
$\sum_{p,q} (\lambda^{pq})^{-1} C_{\mathcal{F}}^{pq} + N M L I_{dNML}$. -/
noncomputable def heteroRegForceCov (lam : SpeciesPair → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    Matrix (ObsIdx d N₁ N₂ M L) (ObsIdx d N₁ N₂ M L) ℝ :=
  (∑ pq : SpeciesPair, (lam pq)⁻¹ • pairForceCov H Xdata pq) +
    ((totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) • 1

/-- Unfolding equation for `heteroRegForceCov`. -/
theorem heteroRegForceCov_def (lam : SpeciesPair → ℝ) (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    heteroRegForceCov H lam Xdata =
      (∑ pq : SpeciesPair, (lam pq)⁻¹ • pairForceCov H Xdata pq) +
        ((totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) • 1 := by unfold heteroRegForceCov; rfl

/-- Strict positive definiteness of `heteroRegForceCov` when $M, L, N \ge 1$ and
$\lambda^{pq} > 0$. -/
theorem posDef_heteroRegForceCov (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) : (heteroRegForceCov H lam Xdata).PosDef := by
  have hterm (pq : SpeciesPair) : ((lam pq)⁻¹ • pairForceCov H Xdata pq).PosSemidef :=
    (posSemidef_pairForceCov H Xdata pq).smul (inv_nonneg.2 (hlam pq).le)
  have hsum : (∑ pq : SpeciesPair, (lam pq)⁻¹ • pairForceCov H Xdata pq).PosSemidef := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    exact ((hterm (0, 0)).add (hterm (0, 1))).add ((hterm (1, 0)).add (hterm (1, 1)))
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 hN
  exact Matrix.PosDef.posSemidef_add hsum (Matrix.PosDef.one.smul (by positivity))

/-- Heterogeneous dual representer coefficients $\hat c_{m,l,i,i'}^{pq}$ for general
species-dependent regularization weights $\lambda^{pq} > 0$. -/
noncomputable def heteroKRRDualCoeffs (lam : SpeciesPair → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) (pq : SpeciesPair) (idx : PairIdx N₁ N₂ M L) : ℝ :=
  let v := (heteroRegForceCov H lam Xdata)⁻¹ *ᵥ Zdata
  if agentSpecies idx.2.1 = pq.1 ∧ agentSpecies idx.2.2 = pq.2 then
    (lam pq * (totalAgents N₁ N₂ : ℝ))⁻¹ *
      ∑ α : Fin d, dispVec (Xdata idx.1.1 idx.1.2) idx.2.1 idx.2.2 α * v ⟨idx.1, ⟨idx.2.1, α⟩⟩
  else 0

/-- Unfolding equation for `heteroKRRDualCoeffs`. -/
theorem heteroKRRDualCoeffs_def (lam : SpeciesPair → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) (pq : SpeciesPair) (idx : PairIdx N₁ N₂ M L) :
    heteroKRRDualCoeffs H lam Xdata Zdata pq idx =
      let v := (heteroRegForceCov H lam Xdata)⁻¹ *ᵥ Zdata
      if agentSpecies idx.2.1 = pq.1 ∧ agentSpecies idx.2.2 = pq.2 then
        (lam pq * (totalAgents N₁ N₂ : ℝ))⁻¹ *
          ∑ α : Fin d, dispVec (Xdata idx.1.1 idx.1.2) idx.2.1 idx.2.2 α * v ⟨idx.1, ⟨idx.2.1, α⟩⟩
      else 0 := by unfold heteroKRRDualCoeffs; rfl

private lemma empSamplingOp_representerElement_hetero (lam : SpeciesPair → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    empSamplingOp Xdata (representerElement H Xdata (heteroKRRDualCoeffs H lam Xdata Zdata)) =
      (∑ pq : SpeciesPair, (lam pq)⁻¹ • pairForceCov H Xdata pq) *ᵥ
        ((heteroRegForceCov H lam Xdata)⁻¹ *ᵥ Zdata) := by
  let v := (heteroRegForceCov H lam Xdata)⁻¹ *ᵥ Zdata
  ext ⟨⟨m, l⟩, ⟨i, α⟩⟩
  have hmulvec :
      (((∑ pq : SpeciesPair, (lam pq)⁻¹ • pairForceCov H Xdata pq) *ᵥ v) ⟨⟨m, l⟩, ⟨i, α⟩⟩) =
      ((totalAgents N₁ N₂ : ℝ)⁻¹ ^ 2) * ∑ pq : SpeciesPair, (lam pq)⁻¹ *
        ∑ i' : AgentIdx N₁ N₂, ∑ m' : Fin M, ∑ l' : Fin L, ∑ j : AgentIdx N₁ N₂,
          ∑ j' : AgentIdx N₁ N₂,
            if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 ∧
                agentSpecies j = pq.1 ∧ agentSpecies j' = pq.2 then
              dispVec (Xdata m l) i i' α *
                rkhsKernelExtendZero H pq (pairDist (Xdata m l) i i')
                  (pairDist (Xdata m' l') j j') *
                (∑ β : Fin d, dispVec (Xdata m' l') j j' β * v ⟨⟨m', l'⟩, ⟨j, β⟩⟩)
            else 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, pairForceCov_def,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    simp only [dispDesign_pairKernel_dispDesign_entry, Fintype.sum_prod_type]
    have hsplit (m' : Fin M) (l' : Fin L) (j : AgentIdx N₁ N₂) (β : Fin d) :
        (if agentSpecies i = pq.1 ∧ agentSpecies j = pq.1 then
          ∑ i' : AgentIdx N₁ N₂, ∑ j' : AgentIdx N₁ N₂,
            if agentSpecies i' = pq.2 ∧ agentSpecies j' = pq.2 then
              dispVec (Xdata m l) i i' α *
                rkhsKernelExtendZero H pq (pairDist (Xdata m l) i i')
                  (pairDist (Xdata m' l') j j') * dispVec (Xdata m' l') j j' β
            else 0 else 0) =
        ∑ i' : AgentIdx N₁ N₂, ∑ j' : AgentIdx N₁ N₂,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 ∧
              agentSpecies j = pq.1 ∧ agentSpecies j' = pq.2 then
            dispVec (Xdata m l) i i' α *
              rkhsKernelExtendZero H pq (pairDist (Xdata m l) i i')
                (pairDist (Xdata m' l') j j') * dispVec (Xdata m' l') j j' β
          else 0 := by
      split_ifs with hij
      · refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        split_ifs <;> simp_all
      · symm; refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
        split_ifs with h4
        · exact (hij ⟨h4.1, h4.2.2.1⟩).elim
        · rfl
    simp_rw [hsplit, Finset.mul_sum, Finset.sum_mul]
    calc (∑ m' : Fin M, ∑ l' : Fin L, ∑ j : AgentIdx N₁ N₂, ∑ β : Fin d,
            ∑ i' : AgentIdx N₁ N₂, ∑ j' : AgentIdx N₁ N₂, _)
        = ∑ m' : Fin M, ∑ l' : Fin L, ∑ j : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
            ∑ β : Fin d, ∑ j' : AgentIdx N₁ N₂, _ :=
          Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun l' _ ↦
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ m' : Fin M, ∑ l' : Fin L, ∑ i' : AgentIdx N₁ N₂, ∑ j : AgentIdx N₁ N₂,
            ∑ β : Fin d, ∑ j' : AgentIdx N₁ N₂, _ :=
          Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun l' _ ↦ Finset.sum_comm
      _ = ∑ m' : Fin M, ∑ i' : AgentIdx N₁ N₂, ∑ l' : Fin L, ∑ j : AgentIdx N₁ N₂,
            ∑ β : Fin d, ∑ j' : AgentIdx N₁ N₂, _ :=
          Finset.sum_congr rfl fun m' _ ↦ Finset.sum_comm
      _ = ∑ i' : AgentIdx N₁ N₂, ∑ m' : Fin M, ∑ l' : Fin L, ∑ j : AgentIdx N₁ N₂,
            ∑ β : Fin d, ∑ j' : AgentIdx N₁ N₂, _ := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun m' _ ↦
            Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
          split_ifs
          · simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ by ring
          · simp
  rw [hmulvec]
  simp only [empSamplingOp_apply, interactionForce_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, prodRKHSExtendZero_apply, ← inner_extendZeroKer_right,
    representerElement, sum_inner, sq, mul_assoc]
  congr 1
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  set pq₀ : SpeciesPair := (agentSpecies i, agentSpecies i')
  conv_rhs =>
    rw [Finset.sum_eq_single pq₀
      (fun pq _ hpq ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          split_ifs with h
          · exact (hpq (Prod.ext h.1.symm h.2.1.symm)).elim
          · simp)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun l' _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  by_cases hj : agentSpecies j = pq₀.1 ∧ agentSpecies j' = pq₀.2
  · simp only [hj.1, hj.2, pq₀, and_self, ↓reduceIte, inner_smul_left, RCLike.conj_to_real,
      heteroKRRDualCoeffs_def, rkhsKernelExtendZero_eq_inner, mul_inv_rev]
    rw [real_inner_comm
      (extendZeroKer H (agentSpecies i, agentSpecies i') (pairDist (Xdata m l) i i'))]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by dsimp only [v]; ring
  · simp [pq₀, hj]

/-- Normal-equation identity (`\eqref{mtxid}`) for general heterogeneous weights $\lambda^{pq} > 0$:
`representerElement H Xdata (heteroKRRDualCoeffs H lam Xdata Zdata)` solves
$(B_M + \Lambda)\boldsymbol{\varphi}_{\hat c} = A_M^* \mathbb{Z}$. -/
theorem representerElement_hetero_normalEq
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam)
        (representerElement H Xdata (heteroKRRDualCoeffs H lam Xdata Zdata)) =
      empSamplingOpAdjoint (H := H) Xdata Zdata := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN_ne : (totalAgents N₁ N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let C := heteroRegForceCov H lam Xdata
  let v := C⁻¹ *ᵥ Zdata
  have hC_pos : C.PosDef := posDef_heteroRegForceCov H hM hL hN hlam Xdata
  have hCv : C *ᵥ v = Zdata := by
    simp only [v, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hC_pos.det_pos.ne'), Matrix.one_mulVec]
  have hpen : empDiagPenaltyOp (H := H) lam
        (representerElement H Xdata (heteroKRRDualCoeffs H lam Xdata Zdata)) =
      empSamplingOpAdjoint (H := H) Xdata
        (((totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) • v) := by
    refine WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq ↦ ?_)
    have hlpq : lam pq ≠ 0 := (hlam pq).ne'
    have hcoeff : lam pq * (lam pq * (totalAgents N₁ N₂ : ℝ))⁻¹ =
        ((L * M * totalAgents N₁ N₂ ^ 2 : ℝ)⁻¹) *
          ((totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) := by field_simp
    simp only [empDiagPenaltyOp_apply, empSamplingOpAdjoint_apply, representerElement,
      heteroKRRDualCoeffs, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    split_ifs with h
    · rw [smul_smul, smul_smul, ← mul_assoc, hcoeff, mul_assoc]; congr 1
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ by dsimp only [v, C]; ring
    · simp only [smul_zero]
  have hsum_v : (∑ pq : SpeciesPair, (lam pq)⁻¹ • pairForceCov H Xdata pq) *ᵥ v +
      ((totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) • v = Zdata := by
    simpa only [C, heteroRegForceCov_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] using hCv
  rw [add_apply, empNormalOp_def, ContinuousLinearMap.comp_apply,
    empSamplingOp_representerElement_hetero H lam Xdata Zdata, hpen, ← map_add, hsum_v]

/-- Heterogeneous RKHS representer theorem: for $\lambda^{pq} > 0$,
`krrEstimator lam Xdata Zdata` equals the finite-dimensional representer expansion with dual
coefficients `heteroKRRDualCoeffs H lam Xdata Zdata`. -/
theorem representerElement_hetero_eq_krrEstimator
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    representerElement H Xdata (heteroKRRDualCoeffs H lam Xdata Zdata) =
      krrEstimator (H := H) lam Xdata Zdata :=
  eq_krrEstimator_of_normalEq Xdata hlam Zdata
    (representerElement_hetero_normalEq H hM hL hN hlam Xdata Zdata)

/-- Homogeneous dual representer coefficients $\hat c_{m,l,i,i'}^{pq}$ (`\eqref{solution1}`). -/
noncomputable def krrDualCoeffs (lam : ℝ) (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) (pq : SpeciesPair) (idx : PairIdx N₁ N₂ M L) : ℝ :=
  let v := (datasetForceCov (rkhsKernelExtendZero H) Xdata +
      (lam * (totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ Zdata
  if agentSpecies idx.2.1 = pq.1 ∧ agentSpecies idx.2.2 = pq.2 then
    ((totalAgents N₁ N₂ : ℝ)⁻¹) *
      ∑ α : Fin d, dispVec (Xdata idx.1.1 idx.1.2) idx.2.1 idx.2.2 α * v ⟨idx.1, ⟨idx.2.1, α⟩⟩
  else 0

/-- Unfolding equation for `krrDualCoeffs`. -/
theorem krrDualCoeffs_def (lam : ℝ) (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) (pq : SpeciesPair) (idx : PairIdx N₁ N₂ M L) :
    krrDualCoeffs H lam Xdata Zdata pq idx =
      let v := (datasetForceCov (rkhsKernelExtendZero H) Xdata +
          (lam * (totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ Zdata
      if agentSpecies idx.2.1 = pq.1 ∧ agentSpecies idx.2.2 = pq.2 then
        ((totalAgents N₁ N₂ : ℝ)⁻¹) *
          ∑ α : Fin d, dispVec (Xdata idx.1.1 idx.1.2) idx.2.1 idx.2.2 α * v ⟨idx.1, ⟨idx.2.1, α⟩⟩
      else 0 := by unfold krrDualCoeffs; rfl

private lemma krrDualCoeffs_eq_heteroKRRDualCoeffs
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂) {lam : ℝ} (hlam : 0 < lam)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    krrDualCoeffs H lam Xdata Zdata = heteroKRRDualCoeffs H (fun _ ↦ lam) Xdata Zdata := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 hN
  let C₀ := datasetForceCov (rkhsKernelExtendZero H) Xdata +
    (lam * (totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) • 1
  have hC₀ : C₀.PosDef := Matrix.PosDef.posSemidef_add
    (posSemidef_datasetForceCov_rkhsKernel H Xdata) (Matrix.PosDef.one.smul (by positivity))
  have hrel : heteroRegForceCov H (fun _ ↦ lam) Xdata = lam⁻¹ • C₀ := by
    rw [heteroRegForceCov_def, ← Finset.smul_sum, sum_pairForceCov_eq_datasetForceCov,
      smul_add, smul_smul]
    congr 2; field_simp [hlam.ne']
  have hinv : (heteroRegForceCov H (fun _ ↦ lam) Xdata)⁻¹ = lam • C₀⁻¹ := by
    rw [hrel]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
      Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hC₀.det_pos.ne')]
  ext pq idx
  simp only [krrDualCoeffs_def, heteroKRRDualCoeffs_def, hinv, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul]
  split_ifs
  · rw [mul_inv_rev, mul_assoc ((totalAgents N₁ N₂ : ℝ)⁻¹) lam⁻¹]
    refine congrArg ((totalAgents N₁ N₂ : ℝ)⁻¹ * ·) ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    change dispVec (Xdata idx.1.1 idx.1.2) idx.2.1 idx.2.2 α *
        (C₀⁻¹ *ᵥ Zdata) (idx.1, idx.2.1, α) = _
    calc _ = (lam⁻¹ * lam) * (dispVec (Xdata idx.1.1 idx.1.2) idx.2.1 idx.2.2 α *
          (C₀⁻¹ *ᵥ Zdata) (idx.1, idx.2.1, α)) := by rw [inv_mul_cancel₀ hlam.ne', one_mul]
      _ = _ := by ring
  · rfl

/-- Homogeneous normal-equation identity (`\eqref{mtxid}`): for $\lambda > 0$,
`representerElement H Xdata (krrDualCoeffs H lam Xdata Zdata)` solves
$(B_M + \lambda I)\boldsymbol{\varphi}_{\hat c} = A_M^* \mathbb{Z}$. -/
theorem representerElement_normalEq
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂) {lam : ℝ} (hlam : 0 < lam)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) (fun _ ↦ lam))
        (representerElement H Xdata (krrDualCoeffs H lam Xdata Zdata)) =
      empSamplingOpAdjoint (H := H) Xdata Zdata := by
  rw [krrDualCoeffs_eq_heteroKRRDualCoeffs H hM hL hN hlam Xdata Zdata]
  exact representerElement_hetero_normalEq H hM hL hN (fun _ ↦ hlam) Xdata Zdata

/-- Homogeneous RKHS representer theorem (`\label{representerthm}`, `\eqref{solution1}`):
for $\lambda > 0$, `krrEstimator (fun _ ↦ lam) Xdata Zdata` equals
`representerElement H Xdata (krrDualCoeffs H lam Xdata Zdata)`. -/
theorem representerElement_eq_krrEstimator
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂) {lam : ℝ} (hlam : 0 < lam)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    representerElement H Xdata (krrDualCoeffs H lam Xdata Zdata) =
      krrEstimator (H := H) (fun _ ↦ lam) Xdata Zdata := by
  rw [krrDualCoeffs_eq_heteroKRRDualCoeffs H hM hL hN hlam Xdata Zdata]
  exact representerElement_hetero_eq_krrEstimator H hM hL hN (fun _ ↦ hlam) Xdata Zdata

end Representer

/-! ### Equivalence between GP posterior and KRR -/

section MainGP

variable {d N₁ N₂ M L : ℕ} {R : ℝ} (H : SpeciesPair → Type*)
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

/-- Heterogeneous rescaled prior Mercer kernel
$\tilde K^{pq} = \frac{\sigma^2 K^{pq}}{M N L \lambda^{pq}}$. -/
noncomputable def heteroScaledPriorKernel (σ : ℝ) (lam : SpeciesPair → ℝ)
    (pq : SpeciesPair) (r r' : ℝ) : ℝ :=
  (σ ^ 2 / ((M : ℝ) * (totalAgents N₁ N₂ : ℝ) * (L : ℝ) * lam pq)) *
    rkhsKernelExtendZero H pq r r'

/-- Unfolding equation for `heteroScaledPriorKernel`. -/
theorem heteroScaledPriorKernel_def (σ : ℝ) (lam : SpeciesPair → ℝ) (pq : SpeciesPair) (r r' : ℝ) :
    heteroScaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam pq r r' =
      (σ ^ 2 / ((M : ℝ) * (totalAgents N₁ N₂ : ℝ) * (L : ℝ) * lam pq)) *
        rkhsKernelExtendZero H pq r r' := by unfold heteroScaledPriorKernel; rfl

/-- Homogeneous rescaled prior Mercer kernel $\tilde K^{pq} = \frac{\sigma^2}{M N L \lambda}
K^{pq}$. -/
noncomputable def scaledPriorKernel (σ lam : ℝ) (pq : SpeciesPair) (r r' : ℝ) : ℝ :=
  (σ ^ 2 / ((M : ℝ) * (totalAgents N₁ N₂ : ℝ) * (L : ℝ) * lam)) * rkhsKernelExtendZero H pq r r'

/-- Unfolding equation for `scaledPriorKernel`. -/
theorem scaledPriorKernel_def (σ lam : ℝ) (pq : SpeciesPair) (r r' : ℝ) :
    scaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam pq r r' =
      (σ ^ 2 / ((M : ℝ) * (totalAgents N₁ N₂ : ℝ) * (L : ℝ) * lam)) *
        rkhsKernelExtendZero H pq r r' := by unfold scaledPriorKernel; rfl

private lemma scaledPriorKernel_eq_heteroScaledPriorKernel (σ lam : ℝ) :
    scaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam =
      heteroScaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ (fun _ ↦ lam) := by
  unfold scaledPriorKernel heteroScaledPriorKernel; rfl

/-- Noise-free single-block kernel regression target vector
$\mathbb{Z}_{r_*, pq} = \mathcal{F}_{K_{r_*}^{pq} \delta_{pq}}(\mathbb{X}_M)$ (`\eqref{kr}`). -/
noncomputable def kernelTargetZdata (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (pq : SpeciesPair) (rStar : ℝ) : ObsIdx d N₁ N₂ M L → ℝ :=
  fun ⟨⟨m, l⟩, ⟨i, α⟩⟩ ↦
    speciesComponentForce pq (fun r' ↦ rkhsKernelExtendZero H pq r' rStar) (Xdata m l) i α

/-- Unfolding equation for `kernelTargetZdata`. -/
theorem kernelTargetZdata_def (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (pq : SpeciesPair) (rStar : ℝ) (m : Fin M) (l : Fin L) (i : AgentIdx N₁ N₂) (α : Fin d) :
    kernelTargetZdata H Xdata pq rStar ⟨⟨m, l⟩, ⟨i, α⟩⟩ =
      speciesComponentForce pq (fun r' ↦ rkhsKernelExtendZero H pq r' rStar) (Xdata m l) i α := by
  unfold kernelTargetZdata; rfl

/-- Identification of the noise-free single-block target `kernelTargetZdata` with the GP
cross-covariance vector `forceKernelCrossCov (rkhsKernelExtendZero H)`. -/
theorem kernelTargetZdata_eq_forceKernelCrossCov (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (pq : SpeciesPair) (rStar : ℝ) :
    kernelTargetZdata H Xdata pq rStar =
      forceKernelCrossCov (rkhsKernelExtendZero H) Xdata pq rStar := by
  ext ⟨⟨m, l⟩, ⟨i, α⟩⟩
  rw [kernelTargetZdata_def, speciesComponentForce_apply, forceKernelCrossCov_apply]
  simp only [one_div]; split_ifs with hi
  · simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
  · rfl

private lemma forceKernelCrossCov_heteroScaledPriorKernel
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) (lam : SpeciesPair → ℝ)
    (pq : SpeciesPair) (rStar : ℝ) :
    forceKernelCrossCov
        (heteroScaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam) Xdata pq rStar =
      (σ ^ 2 / ((M : ℝ) * (totalAgents N₁ N₂ : ℝ) * (L : ℝ) * lam pq)) •
        forceKernelCrossCov (rkhsKernelExtendZero H) Xdata pq rStar := by
  ext ⟨⟨m, l⟩, ⟨i, α⟩⟩
  simp only [forceKernelCrossCov_apply, heteroScaledPriorKernel_def, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
  · ring

private lemma datasetNoisyCov_heteroScaledPriorKernel_inv
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {σ : ℝ} (hσ : 0 < σ) {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    (datasetNoisyCov
        (heteroScaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam) Xdata σ)⁻¹ =
      (σ ^ 2 / ((M : ℝ) * (totalAgents N₁ N₂ : ℝ) * (L : ℝ)))⁻¹ •
        (heteroRegForceCov H lam Xdata)⁻¹ := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN_ne : (totalAgents N₁ N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let s := σ ^ 2 / ((M : ℝ) * (totalAgents N₁ N₂ : ℝ) * (L : ℝ))
  have hs_ne : s ≠ 0 := by simp only [s]; positivity
  have hC_pos := posDef_heteroRegForceCov H hM hL hN hlam Xdata
  have hfcov : datasetForceCov
        (heteroScaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam) Xdata =
      s • ∑ pq : SpeciesPair, (lam pq)⁻¹ • pairForceCov H Xdata pq := by
    ext ⟨⟨m, l⟩, ⟨i, α⟩⟩ ⟨⟨m', l'⟩, ⟨j, β⟩⟩
    rw [Matrix.smul_apply, Matrix.sum_apply]
    simp only [datasetForceCov_apply, Matrix.smul_apply, pairForceCov_def,
      dispDesign_pairKernel_dispDesign_entry, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
    rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
    · simp only [forceCovBlock_inl_inl, speciesForceCov_def, heteroScaledPriorKernel_def,
        agentSpecies_inl, ↓reduceIte, zero_ne_one, and_false, and_true, mul_zero, add_zero,
        zero_add, Fintype.sum_sum_type, agentSpecies_inr, one_ne_zero, sum_const_zero, mul_add,
        Finset.mul_sum, s, div_eq_mul_inv, mul_inv_rev, inv_pow]
      congr 1 <;> (refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)
    · simp [forceCovBlock_inl_inr]
    · simp [forceCovBlock_inr_inl]
    · simp only [forceCovBlock_inr_inr, speciesForceCov_def, heteroScaledPriorKernel_def,
        agentSpecies_inr, ↓reduceIte, one_ne_zero, and_false, and_true, mul_zero, zero_add,
        add_zero, Fintype.sum_sum_type, agentSpecies_inl, zero_ne_one, sum_const_zero, mul_add,
        Finset.mul_sum, s, div_eq_mul_inv, mul_inv_rev, inv_pow]
      congr 1 <;> (refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)
  have hfactor : datasetNoisyCov
        (heteroScaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam) Xdata σ =
      s • heteroRegForceCov H lam Xdata := by
    rw [datasetNoisyCov_def, hfcov, heteroRegForceCov_def, smul_add, smul_smul]
    congr 2; simp only [s]; field_simp
  rw [hfactor]; refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul,
    Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hC_pos.det_pos.ne')]

private lemma crossCov_dot_inv_eq_heteroRepresenter
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (lam : SpeciesPair → ℝ)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) (pq : SpeciesPair) {rStar : ℝ}
    (hrStar : rStar ∈ Set.Icc (0 : ℝ) R) :
    (lam pq)⁻¹ * (forceKernelCrossCov (rkhsKernelExtendZero H) Xdata pq rStar ⬝ᵥ
        ((heteroRegForceCov H lam Xdata)⁻¹ *ᵥ Zdata)) =
      (representerElement H Xdata (heteroKRRDualCoeffs H lam Xdata Zdata) pq) ⟨rStar, hrStar⟩ := by
  rw [← inner_rkhsKer_right pq _ ⟨rStar, hrStar⟩]
  simp only [dotProduct, forceKernelCrossCov_apply, Fintype.sum_prod_type, representerElement_def,
    heteroKRRDualCoeffs_def, WithLp.ofLp_toLp, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : agentSpecies i = pq.1
  · simp only [hi, ↓reduceIte, one_div, Finset.mul_sum, Finset.sum_mul, true_and]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    by_cases hi' : agentSpecies i' = pq.2
    · simp only [hi', ↓reduceIte, inner_smul_left, RCLike.conj_to_real, mul_inv_rev,
        Finset.sum_mul]
      have hker : ⟪extendZeroKer H pq (pairDist (Xdata m l) i i'),
          rkhsKer H pq ⟨rStar, hrStar⟩⟫_ℝ =
          rkhsKernelExtendZero H pq (pairDist (Xdata m l) i i') rStar := by
        rw [rkhsKernelExtendZero_eq_inner, extendZeroKer_of_mem H pq hrStar]
      rw [hker]; refine Finset.sum_congr rfl fun α _ ↦ by ring
    · simp [hi']
  · simp [hi]

/-- Pointwise identity between the GP posterior mean $\bar\phi_M^{pq}(r^*)$ under the heterogeneous
rescaled prior $\tilde K^{pq} = \frac{\sigma^2 K^{pq}}{M N L \lambda^{pq}}$ and the KRR estimator
$\phi_{\mathcal{H}_{K^{pq}}}^{pq, \boldsymbol{\lambda}, M}(r^*)$ on $[0, R]$. -/
theorem gpPosteriorMean_hetero_eq_krrEstimator
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {σ : ℝ} (hσ : 0 < σ) {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (Zdata : ObsIdx d N₁ N₂ M L → ℝ)
    (pq : SpeciesPair) {rStar : ℝ} (hrStar : rStar ∈ Set.Icc (0 : ℝ) R) :
    gpPosteriorMean (heteroScaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam)
        Xdata σ Zdata pq rStar =
      (krrEstimator (H := H) lam Xdata Zdata pq) ⟨rStar, hrStar⟩ := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN_ne : (totalAgents N₁ N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hlpq : lam pq ≠ 0 := (hlam pq).ne'
  rw [gpPosteriorMean_def, forceKernelCrossCov_heteroScaledPriorKernel,
    datasetNoisyCov_heteroScaledPriorKernel_inv H hM hL hN hσ hlam Xdata,
    ← representerElement_hetero_eq_krrEstimator H hM hL hN hlam Xdata Zdata,
    ← crossCov_dot_inv_eq_heteroRepresenter H Xdata lam Zdata pq hrStar]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]; field_simp

/-- Marginal GP posterior variance identity under the heterogeneous rescaled prior
$\tilde K^{pq} = \frac{\sigma^2 K^{pq}}{M N L \lambda^{pq}}$ in terms of the KRR kernel-regression
bias $K^{pq}(r^*, r^*) - K_{r_*}^{pq, \boldsymbol{\lambda}, M}(r^*)$. -/
theorem gpPosteriorVar_hetero_eq_krrKernelBias
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {σ : ℝ} (hσ : 0 < σ) {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) {rStar : ℝ}
    (hrStar : rStar ∈ Set.Icc (0 : ℝ) R) :
    gpPosteriorVar (heteroScaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam)
        Xdata σ pq rStar =
      (σ ^ 2 / ((M : ℝ) * (L : ℝ) * lam pq * (totalAgents N₁ N₂ : ℝ))) *
        (rkhsKernelExtendZero H pq rStar rStar -
          (krrEstimator (H := H) lam Xdata (kernelTargetZdata H Xdata pq rStar) pq)
            ⟨rStar, hrStar⟩) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN_ne : (totalAgents N₁ N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hlpq : lam pq ≠ 0 := (hlam pq).ne'
  rw [gpPosteriorVar_def, heteroScaledPriorKernel_def, forceKernelCrossCov_heteroScaledPriorKernel,
    datasetNoisyCov_heteroScaledPriorKernel_inv H hM hL hN hσ hlam Xdata,
    kernelTargetZdata_eq_forceKernelCrossCov H Xdata pq rStar,
    ← representerElement_hetero_eq_krrEstimator H hM hL hN hlam Xdata _,
    ← crossCov_dot_inv_eq_heteroRepresenter H Xdata lam _ pq hrStar]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp

/-- Pointwise identity between the GP posterior mean $\bar\phi_M^{pq}(r^*)$ under the homogeneous
rescaled prior $\tilde K^{pq} = \frac{\sigma^2}{M N L \lambda} K^{pq}$ and the KRR estimator
$\phi_{\mathcal{H}_{K^{pq}}}^{pq, \lambda, M}(r^*)$ on $[0, R]$. -/
theorem gpPosteriorMean_eq_krrEstimator
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (Zdata : ObsIdx d N₁ N₂ M L → ℝ)
    (pq : SpeciesPair) {rStar : ℝ} (hrStar : rStar ∈ Set.Icc (0 : ℝ) R) :
    gpPosteriorMean (scaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam)
        Xdata σ Zdata pq rStar =
      (krrEstimator (H := H) (fun _ ↦ lam) Xdata Zdata pq) ⟨rStar, hrStar⟩ := by
  rw [scaledPriorKernel_eq_heteroScaledPriorKernel]
  exact gpPosteriorMean_hetero_eq_krrEstimator H hM hL hN hσ (fun _ ↦ hlam) Xdata Zdata pq hrStar

/-- Marginal GP posterior variance identity under the homogeneous rescaled prior
$\tilde K^{pq} = \frac{\sigma^2}{M N L \lambda} K^{pq}$ in terms of the KRR kernel-regression
bias $K^{pq}(r^*, r^*) - K_{r_*}^{pq, \lambda, M}(r^*)$. -/
theorem gpPosteriorVar_eq_krrKernelBias
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) {rStar : ℝ}
    (hrStar : rStar ∈ Set.Icc (0 : ℝ) R) :
    gpPosteriorVar (scaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam)
        Xdata σ pq rStar =
      (σ ^ 2 / ((M : ℝ) * (L : ℝ) * lam * (totalAgents N₁ N₂ : ℝ))) *
        (rkhsKernelExtendZero H pq rStar rStar -
          (krrEstimator (H := H) (fun _ ↦ lam) Xdata (kernelTargetZdata H Xdata pq rStar) pq)
            ⟨rStar, hrStar⟩) := by
  rw [scaledPriorKernel_eq_heteroScaledPriorKernel]
  exact gpPosteriorVar_hetero_eq_krrKernelBias H hM hL hN hσ (fun _ ↦ hlam) Xdata pq hrStar

end MainGP

end Papers.arxiv_2511_02053
