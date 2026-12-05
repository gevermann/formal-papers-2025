module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2503_14447.RaoCompositeMatrix
public import Papers.arxiv_2503_14447.ScoreEquicontinuity

import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Restricted MDPDE Constrained Optimality, Consistency, and Bahadur Bounds

This module establishes the first-order optimality, consistency in probability, and Bahadur
residual infrastructure for the composite-null restricted minimum density power divergence estimator
(RMDPDE) $\tilde{\theta}_{n,\tau}$ maximizing $H_{n,\tau}(\theta)$ over
$K \cap \{\theta : m(\theta) = 0\}$:

1. **Constrained Fermat optimality & Lagrange multipliers**: at any interior point $\theta$ of $K$
   maximizing $H_{n,\tau}$ on $K \cap \{p : m(p) = 0\}$, the restricted-information projection
   $P_\tau(\theta)$ annihilates the sample DPD score $U_{n,\tau}(\theta)$, which admits a Lagrange
   multiplier representation $U_{n,\tau}(\theta) = M(\theta)\lambda$.
2. **Consistency in probability (Section 4.2, Property 1)**: $\tilde{\theta}_{n,\tau} \to \theta_0$
   in probability under $m(\theta_0) = 0$.
3. **Bahadur master identities & norm residual bounds**: algebraic decomposition of
   $\sqrt{n}(\theta - \theta_0) - P_\tau(\theta_0) \sqrt{n} U_{n,\tau}(\theta_0)$ and deterministic
   bounds used to prove $\sqrt{n}$-tightness and Bahadur representations.

## Main declarations

- **Linear-algebraic & continuity helpers**: `toEuclideanLin_add`, `toEuclideanLin_sub`,
  `toEuclideanLin_one`, `continuous_toEuclideanLin_apply`, `continuousAt_PMat_vec`,
  `hasStrictFDerivAt_of_fderiv_paramSpace`, `hasFDerivAt_llEmpiricalDPDObjective`.
- **Constrained Fermat optimality**:
  `PMat_toEuclideanLin_dpdScoreAvgVec_eq_zero_of_interior_rmdpde`.
- **Consistency in probability**: `tendsto_measureReal_rmdpde_cons`,
  `tendsto_measureReal_rmdpdeOn_cons`.
- **Bahadur residual bounds**: `rmdpde_master_identities`, `norm_bahadur_residual_le`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 4.2,
  lines 895–930, Property 1): consistency and first-order constrained optimality of the
  composite-null restricted MDPDE $\tilde{\theta}_\tau$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix NNReal RealInnerProductSpace

/-! ### 1. Matrix Rank, Differentiability, and Constrained Fermat First-Order Optimality -/

/-- Matrix addition distributes over `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Matrix subtraction distributes over `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The identity matrix acts as the identity on `EuclideanSpace ℝ (Fin m)`. -/
theorem toEuclideanLin_one {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

/-- Joint continuity of matrix-vector evaluation `(A, x) ↦ A.toEuclideanLin x`. -/
theorem continuous_toEuclideanLin_apply {m n : ℕ} :
    Continuous (fun q : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      q.1.toEuclideanLin q.2) := by
  have heq : (fun q : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      q.1.toEuclideanLin q.2) =
      fun q ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin n, q.1 i j * q.2 j) := by
    ext q i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  have hent : ∀ i : Fin m, Continuous (fun q : Matrix (Fin m) (Fin n) ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, q.1 i j * q.2 j) := fun i ↦ by
    have hcomp : ∀ j : Fin n, Continuous (fun q : Matrix (Fin m) (Fin n) ℝ ×
        EuclideanSpace ℝ (Fin n) ↦ q.1 i j * q.2 j) := fun j ↦
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
    fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi hent)

private lemma range_toContinuousLinearMap_transpose_eq_top {r : ℕ}
    {M : Matrix (Fin 2) (Fin r) ℝ} (hM : Function.Injective M.mulVec) :
    (LinearMap.toContinuousLinearMap M.transpose.toEuclideanLin).range = ⊤ := by
  have hA : (M.transpose * M).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      Matrix.PosDef.one.conjTranspose_mul_mul_same hM
  have hu : IsUnit (M.transpose * M).det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  rw [Submodule.eq_top_iff']
  intro y
  refine ⟨(M * (M.transpose * M)⁻¹).toEuclideanLin y, ?_⟩
  simp only [LinearMap.coe_toContinuousLinearMap, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec,
    WithLp.toLp_ofLp]

private lemma injective_mulVec_of_det_transpose_mul_ne_zero {r : ℕ}
    {M : Matrix (Fin 2) (Fin r) ℝ} (hdet : (M.transpose * M).det ≠ 0) :
    Function.Injective M.mulVec := by
  have hu : IsUnit (M.transpose * M).det := isUnit_iff_ne_zero.mpr hdet
  intro x y hxy
  have h1 : (M.transpose * M) *ᵥ x = (M.transpose * M) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using
    congrArg ((M.transpose * M)⁻¹).mulVec h1

/-- Continuity of `p ↦ PMat τ (p 0) (p 1) (M (p 0) (p 1))` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuousAt_PMat_vec {τ : ℝ} (hτ : 0 ≤ τ) {r : ℕ}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1)
    (hmom : dpdMomentCondition (θ 1) τ) (hMinj : Function.Injective (M (θ 0) (θ 1)).mulVec) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ PMat τ (p 0) (p 1) (M (p 0) (p 1))) θ := by
  have hpair : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) :=
    (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  have hM_at : ContinuousAt (fun q : ℝ × ℝ ↦ M q.1 q.2) (θ 0, θ 1) :=
    hM_cont.continuousAt (isOpen_logLogisticParamSpace.mem_nhds
      ((mem_logLogisticParamSpace_iff _).mpr ⟨hθ0, hθ1⟩))
  exact ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ PMat τ q.1 q.2 (M q.1 q.2))
    (f := fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1))
    (continuousAt_PMat hθ0 hθ1 hτ hmom hM_at hMinj) hpair.continuousAt

/-- Local preservation of full column rank `Function.Injective (M (θ 0) (θ 1)).mulVec` near
`(α₀, β₀)`. -/
theorem eventually_injective_mulVec_of_continuousAt {r : ℕ}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ} {α₀ β₀ : ℝ}
    (hM_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (α₀, β₀))
    (hM_inj : Function.Injective (M α₀ β₀).mulVec) :
    ∀ᶠ θ : EuclideanSpace ℝ (Fin 2) in 𝓝 !₂[α₀, β₀],
      Function.Injective (M (θ 0) (θ 1)).mulVec := by
  have hA : ((M α₀ β₀).transpose * M α₀ β₀).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      Matrix.PosDef.one.conjTranspose_mul_mul_same hM_inj
  have hpair : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (θ 0, θ 1)) :=
    (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  have hM_at' : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (!₂[α₀, β₀] 0, !₂[α₀, β₀] 1) := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hM_cont
  have hM_θ : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ M (θ 0) (θ 1)) !₂[α₀, β₀] :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ M p.1 p.2)
      (f := fun θ : EuclideanSpace ℝ (Fin 2) ↦ (θ 0, θ 1)) hM_at' hpair.continuousAt
  have hMt_θ : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (M (θ 0) (θ 1)).transpose)
      !₂[α₀, β₀] :=
    continuous_id.matrix_transpose.continuousAt.comp hM_θ
  have hGram : ContinuousAt
      (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (M (θ 0) (θ 1)).transpose * M (θ 0) (θ 1))
      !₂[α₀, β₀] :=
    (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hMt_θ.prodMk hM_θ)
  have hdet_cont : ContinuousAt
      (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ((M (θ 0) (θ 1)).transpose * M (θ 0) (θ 1)).det)
      !₂[α₀, β₀] :=
    continuous_id.matrix_det.continuousAt.comp hGram
  have hne : ((M (!₂[α₀, β₀] 0) (!₂[α₀, β₀] 1)).transpose *
      M (!₂[α₀, β₀] 0) (!₂[α₀, β₀] 1)).det ≠ 0 := by
    simpa using hA.det_pos.ne'
  exact (hdet_cont.eventually_ne hne).mono fun θ hθ ↦
    injective_mulVec_of_det_transpose_mul_ne_zero hθ

/-- Strict Fréchet differentiability of `m` at `(θ 0, θ 1)` from continuous Jacobian `M` on
`logLogisticParamSpace`. -/
theorem hasStrictFDerivAt_of_fderiv_paramSpace {r : ℕ}
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) :
    HasStrictFDerivAt m
      (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ := by
  have hnhds : logLogisticParamSpaceE ∈ 𝓝 θ :=
    isOpen_logLogisticParamSpaceE.mem_nhds ((mem_logLogisticParamSpaceE_iff _).mpr ⟨hθ0, hθ1⟩)
  have hder : ∀ᶠ p in 𝓝 θ,
      HasFDerivAt m
        (LinearMap.toContinuousLinearMap (M (p 0) (p 1)).transpose.toEuclideanLin) p := by
    filter_upwards [hnhds] with p hp
    obtain ⟨hp0, hp1⟩ := (mem_logLogisticParamSpaceE_iff p).mp hp
    exact hm_fderiv p hp0 hp1
  let toCLM : (Fin 2 × Fin r → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    { toFun := fun f ↦
        LinearMap.toContinuousLinearMap (Matrix.of fun i j ↦ f (i, j)).transpose.toEuclideanLin
      map_add' := fun f g ↦ by
        ext v i
        simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext v i
        simp [Matrix.mulVec, dotProduct, mul_assoc]
        ring }
  have htoCLM_cont : Continuous toCLM := toCLM.continuous_of_finiteDimensional
  have hM_at : ContinuousAt (fun q : ℝ × ℝ ↦ M q.1 q.2) (θ 0, θ 1) :=
    hM_cont.continuousAt (isOpen_logLogisticParamSpace.mem_nhds
      ((mem_logLogisticParamSpace_iff _).mpr ⟨hθ0, hθ1⟩))
  have hpair : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) :=
    (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  have hM_θ : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ M (p 0) (p 1)) θ :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ M q.1 q.2)
      (f := fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) hM_at hpair.continuousAt
  have hflat : Continuous (fun A : Matrix (Fin 2) (Fin r) ℝ ↦ fun q : Fin 2 × Fin r ↦ A q.1 q.2) :=
    continuous_pi fun q ↦ (continuous_apply q.2).comp (continuous_apply q.1)
  have hcont : ContinuousAt
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        LinearMap.toContinuousLinearMap (M (p 0) (p 1)).transpose.toEuclideanLin) θ := by
    have hcomp := htoCLM_cont.continuousAt.comp (hflat.continuousAt.comp hM_θ)
    refine hcomp.congr (Eventually.of_forall fun p ↦ ?_)
    ext v i
    simp [toCLM, Matrix.mulVec, dotProduct]
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hder hcont

private lemma differentiableAt_llEmpiricalDPDObjective {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} (hn : 0 < n)
    {X : Fin n → ℝ} (hX : ∀ i, 0 < X i) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hmom : dpdMomentCondition (θ 1) τ) :
    DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ llEmpiricalDPDObjective τ (p 0) (p 1) X) θ := by
  have hnhds : logLogisticParamSpaceE ∈ 𝓝 θ :=
    isOpen_logLogisticParamSpaceE.mem_nhds ((mem_logLogisticParamSpaceE_iff _).mpr ⟨hθ0, hθ1⟩)
  rcases hτ.eq_or_lt with rfl | hτpos
  · have hev : (fun p : EuclideanSpace ℝ (Fin 2) ↦ llEmpiricalDPDObjective 0 (p 0) (p 1) X) =ᶠ[𝓝 θ]
        fun p ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
          Real.log (TauCeti.Probability.logLogisticPDFReal (p 0) (p 1) (X i)) := by
      filter_upwards [hnhds] with p hp
      obtain ⟨hp0, hp1⟩ := (mem_logLogisticParamSpaceE_iff p).mp hp
      rw [llEmpiricalDPDObjective_zero_eq_empiricalDPDObjective hp0 hp1 hX,
        empiricalDPDObjective_zero]
    have hsum := HasFDerivAt.fun_sum
      fun (i : Fin n) (_ : i ∈ Finset.univ) ↦ hasFDerivAt_log_logLogisticPDFReal hθ0 hθ1 (hX i)
    exact (hsum.const_mul (1 / (n : ℝ))).differentiableAt.congr_of_eventuallyEq hev
  · have hmom_cont : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ 1 + τ - τ / p 1) θ :=
      continuousAt_const.sub (continuousAt_const.div (llEProj 1).continuous.continuousAt hθ1.ne')
    have hmom_ev : ∀ᶠ p in 𝓝 θ, dpdMomentCondition (p 1) τ :=
      (hmom_cont.eventually (Ioi_mem_nhds ((dpdMomentCondition_iff (θ 1) τ).mp hmom))).mono
        fun p hp ↦ (dpdMomentCondition_iff (p 1) τ).mpr hp
    have hev : (fun p : EuclideanSpace ℝ (Fin 2) ↦ llEmpiricalDPDObjective τ (p 0) (p 1) X) =ᶠ[𝓝 θ]
        fun p ↦ (1 + 1 / τ) * ((1 / (n : ℝ)) *
            ∑ i : Fin n, (TauCeti.Probability.logLogisticPDFReal (p 0) (p 1) (X i)) ^ τ) -
          (p 1 / p 0) ^ τ *
            (Real.Gamma (llBetaP (p 1) τ) * Real.Gamma (llBetaQ (p 1) τ) /
              Real.Gamma (llBetaP (p 1) τ + llBetaQ (p 1) τ)) - 1 / τ := by
      filter_upwards [hnhds, hmom_ev] with p hp hpm
      obtain ⟨hp0, hp1⟩ := (mem_logLogisticParamSpaceE_iff p).mp hp
      rw [llEmpiricalDPDObjective_eq_empiricalDPDObjective hn hp0 hp1 hτpos hpm hX,
        empiricalDPDObjective_pos _ _ hτpos,
        integral_logLogisticPDFReal_rpow_one_add hp0 hp1 hτpos.le hpm,
        ProbabilityTheory.beta]
    have hsum := HasFDerivAt.fun_sum
      fun (i : Fin n) (_ : i ∈ Finset.univ) ↦
        hasFDerivAt_logLogisticPDFReal_rpow (τ := τ) (θ := θ) hθ0 hθ1 (hX i)
    have hp1 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) θ :=
      (llEProj 1).differentiableAt (x := θ)
    have hP_real : DifferentiableAt ℝ (fun x : ℝ ↦ (x * τ + τ + x) / x) (θ 1) := by
      fun_prop (disch := exact hθ1.ne')
    have hQ_real : DifferentiableAt ℝ (fun x : ℝ ↦ (x * τ - τ + x) / x) (θ 1) := by
      fun_prop (disch := exact hθ1.ne')
    have hP : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ llBetaP (p 1) τ) θ := by
      have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ llBetaP (p 1) τ) =
          fun p ↦ (p 1 * τ + τ + p 1) / p 1 := by
        ext p; simp [llBetaP_def]
      rw [heq]; exact hP_real.comp θ hp1
    have hQ : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ llBetaQ (p 1) τ) θ := by
      have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ llBetaQ (p 1) τ) =
          fun p ↦ (p 1 * τ - τ + p 1) / p 1 := by
        ext p; simp [llBetaQ_def]
      rw [heq]; exact hQ_real.comp θ hp1
    have hPpos := llBetaP_pos hθ1 hτpos.le
    have hQpos := llBetaQ_pos hθ1 hmom
    have hΓ : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ},
        DifferentiableAt ℝ f θ → 0 < f θ →
        DifferentiableAt ℝ (fun p ↦ Real.Gamma (f p)) θ :=
      fun hf hpos ↦ (Real.differentiableAt_Gamma fun m ↦ by
        linarith [hpos, Nat.cast_nonneg (α := ℝ) m]).comp θ hf
    have hbeta : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        Real.Gamma (llBetaP (p 1) τ) * Real.Gamma (llBetaQ (p 1) τ) /
          Real.Gamma (llBetaP (p 1) τ + llBetaQ (p 1) τ)) θ := by
      simp_rw [div_eq_mul_inv]
      exact ((hΓ hP hPpos).fun_mul (hΓ hQ hQpos)).fun_mul
        ((hΓ (hP.fun_add hQ) (add_pos hPpos hQpos)).fun_inv
          (Real.Gamma_pos_of_pos (add_pos hPpos hQpos)).ne')
    have hpow : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 1 / p 0) ^ τ) θ := by
      have hdiv : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 / p 0) θ := by
        simp_rw [div_eq_mul_inv]
        exact (llEProj 1).differentiableAt (x := θ) |>.fun_mul
          ((llEProj 0).differentiableAt (x := θ) |>.fun_inv hθ0.ne')
      exact hdiv.rpow_const (Or.inl (div_pos hθ1 hθ0).ne')
    exact ((((hsum.differentiableAt.const_mul (1 / (n : ℝ))).const_mul (1 + 1 / τ)).fun_sub
      (hpow.fun_mul hbeta)).sub_const (1 / τ)).congr_of_eventuallyEq hev

/-- Joint Fréchet derivative of `p ↦ llEmpiricalDPDObjective τ (p 0) (p 1) X` at an interior
point `θ` satisfying `dpdMomentCondition (θ 1) τ`. -/
theorem hasFDerivAt_llEmpiricalDPDObjective {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} (hn : 0 < n)
    {X : Fin n → ℝ} (hX : ∀ i, 0 < X i) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hmom : dpdMomentCondition (θ 1) τ) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ llEmpiricalDPDObjective τ (p 0) (p 1) X)
      (((1 + τ) * dpdScoreAvgAlpha τ (θ 0) (θ 1) X) • llEProj 0 +
        ((1 + τ) * dpdScoreAvgBeta τ (θ 0) (θ 1) X) • llEProj 1) θ := by
  let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ llEmpiricalDPDObjective τ (p 0) (p 1) X
  have hD : HasFDerivAt H (fderiv ℝ H θ) θ :=
    (differentiableAt_llEmpiricalDPDObjective hτ hn hX hθ0 hθ1 hmom).hasFDerivAt
  let emb0 : ℝ → EuclideanSpace ℝ (Fin 2) := fun a ↦ !₂[a, θ 1]
  have hemb0 : HasDerivAt emb0 (!₂[(1 : ℝ), 0]) (θ 0) := by
    have hpi : HasFDerivAt (fun a (i : Fin 2) ↦ ![a, θ 1] i)
        (ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℝ, 0]) (θ 0) :=
      hasFDerivAt_pi.mpr fun i ↦ by
        fin_cases i; exacts [hasFDerivAt_id (θ 0), hasFDerivAt_const _ _]
    have hclm := (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv :
      (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp (θ 0) hpi).hasDerivAt
    refine hclm.congr_deriv ?_
    ext i; fin_cases i <;> simp
  let emb1 : ℝ → EuclideanSpace ℝ (Fin 2) := fun b ↦ !₂[θ 0, b]
  have hemb1 : HasDerivAt emb1 (!₂[(0 : ℝ), 1]) (θ 1) := by
    have hpi : HasFDerivAt (fun b (i : Fin 2) ↦ ![θ 0, b] i)
        (ContinuousLinearMap.pi ![0, ContinuousLinearMap.id ℝ ℝ]) (θ 1) :=
      hasFDerivAt_pi.mpr fun i ↦ by
        fin_cases i; exacts [hasFDerivAt_const _ _, hasFDerivAt_id (θ 1)]
    have hclm := (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv :
      (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp (θ 1) hpi).hasDerivAt
    refine hclm.congr_deriv ?_
    ext i; fin_cases i <;> simp
  have h0_eq : (H ∘ emb0) = fun a ↦ llEmpiricalDPDObjective τ a (θ 1) X := by
    funext a; simp [H, emb0]
  have h1_eq : (H ∘ emb1) = fun b ↦ llEmpiricalDPDObjective τ (θ 0) b X := by
    funext b; simp [H, emb1]
  have hemb0_at : emb0 (θ 0) = θ := by ext i; fin_cases i <;> rfl
  have hemb1_at : emb1 (θ 1) = θ := by ext i; fin_cases i <;> rfl
  have hD0 : HasFDerivAt H (fderiv ℝ H θ) (emb0 (θ 0)) := hemb0_at.symm ▸ hD
  have hd0 := hD0.comp_hasDerivAt (θ 0) hemb0
  rw [h0_eq] at hd0
  have hD1 : HasFDerivAt H (fderiv ℝ H θ) (emb1 (θ 1)) := hemb1_at.symm ▸ hD
  have hd1 := hD1.comp_hasDerivAt (θ 1) hemb1
  rw [h1_eq] at hd1
  have hval0 : fderiv ℝ H θ (!₂[(1 : ℝ), 0]) = (1 + τ) * dpdScoreAvgAlpha τ (θ 0) (θ 1) X := by
    have h := hd0.unique (hasDerivAt_llEmpiricalDPDObjective_alpha hn hθ0 hθ1 hτ hmom hX)
    simpa only [dpdScoreAvgAlpha_def, dpdScoreAlpha_def, llRawScoreAlpha_def,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
  have hval1 : fderiv ℝ H θ (!₂[(0 : ℝ), 1]) = (1 + τ) * dpdScoreAvgBeta τ (θ 0) (θ 1) X := by
    have h := hd1.unique (hasDerivAt_llEmpiricalDPDObjective_beta hn hθ0 hθ1 hτ hmom hX)
    simpa only [dpdScoreAvgBeta_def, dpdScoreBeta_def, llRawScoreBeta_def,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
  refine hD.congr_fderiv ?_
  ext v
  have hv : v = v 0 • !₂[(1 : ℝ), 0] + v 1 • !₂[(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, hval0, hval1]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change (v 0 * ((1 + τ) * dpdScoreAvgAlpha τ (θ 0) (θ 1) X) +
      v 1 * ((1 + τ) * dpdScoreAvgBeta τ (θ 0) (θ 1) X)) =
    (1 + τ) * dpdScoreAvgAlpha τ (θ 0) (θ 1) X * v 0 +
      (1 + τ) * dpdScoreAvgBeta τ (θ 0) (θ 1) X * v 1
  ring

/-- **Constrained Fermat First-Order Optimality for Interior RMDPDEs**: at any interior point `θ`
of `K` maximizing `llEmpiricalDPDObjective τ (p 0) (p 1) X` over `K ∩ {p | m p = 0}`, the
restricted-information projection `PMat τ (θ 0) (θ 1) M` annihilates the sample score
`dpdScoreAvgVec τ (θ 0) (θ 1) X`, and `dpdScoreAvgVec τ (θ 0) (θ 1) X` admits a Lagrange multiplier
representation `M.toEuclideanLin lam`. -/
theorem PMat_toEuclideanLin_dpdScoreAvgVec_eq_zero_of_interior_rmdpde {τ : ℝ} (hτ : 0 ≤ τ)
    {n : ℕ} (hn : 0 < n) {r : ℕ} {K : Set (EuclideanSpace ℝ (Fin 2))}
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : Matrix (Fin 2) (Fin r) ℝ} {X : Fin n → ℝ} (hX : ∀ i, 0 < X i)
    {θ : EuclideanSpace ℝ (Fin 2)} (hKint : K ∈ 𝓝 θ)
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hmom : dpdMomentCondition (θ 1) τ)
    (hm_fderiv : HasStrictFDerivAt m (LinearMap.toContinuousLinearMap M.transpose.toEuclideanLin) θ)
    (hM : Function.Injective M.mulVec)
    (hmax : IsEmpiricalMaximizerOn (K ∩ {p | m p = 0})
      (fun p ↦ llEmpiricalDPDObjective τ (p 0) (p 1) X) θ) :
    (PMat τ (θ 0) (θ 1) M).toEuclideanLin (dpdScoreAvgVec τ (θ 0) (θ 1) X) = 0 ∧
      ∃ lam : EuclideanSpace ℝ (Fin r), dpdScoreAvgVec τ (θ 0) (θ 1) X = M.toEuclideanLin lam := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.toContinuousLinearMap M.transpose.toEuclideanLin
  have hrange : L.range = ⊤ := range_toContinuousLinearMap_transpose_eq_top hM
  let φ : L.ker → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ hm_fderiv.implicitFunction m L hrange (m θ) z
  have hφ0 : φ 0 = θ := hm_fderiv.implicitFunction_apply_image (f := m) (f' := L) hrange
  have hφ_deriv : HasFDerivAt φ L.ker.subtypeL 0 :=
    (hm_fderiv.to_implicitFunction (f := m) (f' := L) hrange).hasFDerivAt
  have hm_eq : ∀ᶠ z : L.ker in 𝓝 0, m (φ z) = 0 := by
    have hmap := hm_fderiv.map_implicitFunction_eq (f := m) (f' := L) hrange
    have hcont : Continuous (fun z : L.ker ↦ (m θ, z)) := continuous_const.prodMk continuous_id
    have hev := (hcont.continuousAt (x := 0)).eventually (by simpa using hmap)
    exact hev.mono fun z hz ↦ hz.trans hmax.1.2
  have hH_deriv := hasFDerivAt_llEmpiricalDPDObjective hτ hn hX hθ0 hθ1 hmom
  have horth : ∀ z : L.ker, ⟪dpdScoreAvgVec τ (θ 0) (θ 1) X, z.1⟫ = 0 := by
    intro z
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ φ (t • z)
    have hγ_line : HasDerivAt (fun t : ℝ ↦ t • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
    have hγ_deriv : HasDerivAt γ z.1 0 := by
      have hφ' : HasFDerivAt φ L.ker.subtypeL ((0 : ℝ) • z) := by
        simpa only [zero_smul] using hφ_deriv
      exact hφ'.comp_hasDerivAt 0 hγ_line
    have hγ0 : γ 0 = θ := by simp [γ, hφ0]
    have hγK : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ K := by
      have hlim := hγ_deriv.continuousAt.tendsto
      rw [hγ0] at hlim
      exact hlim.eventually hKint
    have hγm : ∀ᶠ t : ℝ in 𝓝 0, m (γ t) = 0 := by
      have hcont : Continuous (fun t : ℝ ↦ t • z) := continuous_id.smul continuous_const
      simpa [γ] using (hcont.continuousAt (x := 0)).eventually (by simpa using hm_eq)
    have hloc : IsLocalMax ((fun p ↦ llEmpiricalDPDObjective τ (p 0) (p 1) X) ∘ γ) 0 := by
      filter_upwards [hγK, hγm] with t htK htm
      simpa [Function.comp_apply, hγ0] using hmax.2 (γ t) ⟨htK, htm⟩
    have hcomp := (hγ0.symm ▸ hH_deriv).comp_hasDerivAt 0 hγ_deriv
    have hzero := hloc.hasDerivAt_eq_zero hcomp
    rw [hγ0] at hzero
    have hinner : (((1 + τ) * dpdScoreAvgAlpha τ (θ 0) (θ 1) X) • llEProj 0 +
        ((1 + τ) * dpdScoreAvgBeta τ (θ 0) (θ 1) X) • llEProj 1) z.1 =
        (1 + τ) * ⟪dpdScoreAvgVec τ (θ 0) (θ 1) X, z.1⟫ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [dpdScoreAvgVec_def]
      ring
    rw [hinner] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by linarith)
  have hres := PMat_mul_JMat_add_QMat_mul_M_transpose hθ0 hθ1 hτ hmom M
  have hres_t : JMat τ (θ 0) (θ 1) * PMat τ (θ 0) (θ 1) M +
      M * (QMat τ (θ 0) (θ 1) M).transpose = 1 := by
    have ht := congrArg Matrix.transpose hres
    simpa only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one, (isSymm_JMat τ (θ 0) (θ 1)).eq,
      (isSymm_PMat τ (θ 0) (θ 1) M).eq] using ht
  have hid_vec : dpdScoreAvgVec τ (θ 0) (θ 1) X =
      (JMat τ (θ 0) (θ 1) * PMat τ (θ 0) (θ 1) M +
        M * (QMat τ (θ 0) (θ 1) M).transpose).toEuclideanLin (dpdScoreAvgVec τ (θ 0) (θ 1) X) := by
    rw [hres_t, toEuclideanLin_one]
  let U := dpdScoreAvgVec τ (θ 0) (θ 1) X
  let u := (PMat τ (θ 0) (θ 1) M).toEuclideanLin U
  have hu_mem : u ∈ L.ker := by
    rw [LinearMap.mem_ker]
    have hPM : M.transpose * PMat τ (θ 0) (θ 1) M = 0 := by
      rw [← (isSymm_PMat τ (θ 0) (θ 1) M).eq, ← Matrix.transpose_mul,
        PMat_mul_M_eq_zero hθ0 hθ1 hτ hmom hM, Matrix.transpose_zero]
    simp only [u, U, L, LinearMap.coe_toContinuousLinearMap, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hPM, Matrix.zero_mulVec, WithLp.toLp_zero]
  have hP_zero : u = 0 := by
    have hu0 : ⟪U, u⟫ = 0 := horth ⟨u, hu_mem⟩
    have hsplit : U = (JMat τ (θ 0) (θ 1)).toEuclideanLin u +
        M.toEuclideanLin ((QMat τ (θ 0) (θ 1) M).transpose.toEuclideanLin U) := by
      change dpdScoreAvgVec τ (θ 0) (θ 1) X = _
      conv_lhs => rw [hid_vec]
      rw [toEuclideanLin_add]
      simp only [u, U, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hM_orth :
        ⟪M.toEuclideanLin ((QMat τ (θ 0) (θ 1) M).transpose.toEuclideanLin U), u⟫ = 0 := by
      have hadj : ⟪M.toEuclideanLin ((QMat τ (θ 0) (θ 1) M).transpose.toEuclideanLin U), u⟫ =
          ⟪(QMat τ (θ 0) (θ 1) M).transpose.toEuclideanLin U, M.transpose.toEuclideanLin u⟫ := by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      have hLu : M.transpose.toEuclideanLin u = 0 := by
        simpa [L, LinearMap.mem_ker] using hu_mem
      rw [hadj, hLu, inner_zero_right]
    have hJu : ⟪(JMat τ (θ 0) (θ 1)).toEuclideanLin u, u⟫ = 0 := by
      rw [hsplit, inner_add_left, hM_orth, add_zero] at hu0
      exact hu0
    have hJu' : ⟪u, (JMat τ (θ 0) (θ 1)).toEuclideanLin u⟫ = 0 := by
      rwa [real_inner_comm] at hJu
    have hJpos := posDef_JMat hθ0 hθ1 hτ hmom
    by_contra hune
    have hu_lp : u.ofLp ≠ 0 := fun h ↦ hune (WithLp.ofLp_injective 2 h)
    have hpos := hJpos.re_dotProduct_pos hu_lp
    have hdot : (star u.ofLp ⬝ᵥ (JMat τ (θ 0) (θ 1)).mulVec u.ofLp) =
        ⟪u, (JMat τ (θ 0) (θ 1)).toEuclideanLin u⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [RCLike.re_to_real, hdot, hJu'] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hP_zero, (QMat τ (θ 0) (θ 1) M).transpose.toEuclideanLin U, ?_⟩
  conv_lhs => rw [hid_vec]
  rw [toEuclideanLin_add, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, LinearMap.comp_apply]
  have h1 : (JMat τ (θ 0) (θ 1)).toLpLin 2 2 ((PMat τ (θ 0) (θ 1) M).toLpLin 2 2 U) = 0 := by
    change (JMat τ (θ 0) (θ 1)).toEuclideanLin u = 0
    rw [hP_zero, map_zero]
  rw [h1, zero_add]

/-! ### 2. Consistency in Probability of Composite-Null RMDPDEs (Section 4.2, Property 1) -/

/-- **Consistency in Probability of Composite-Null RMDPDEs (Section 4.2, Property 1)**:
for an i.i.d. log-logistic sample under `m !₂[α₀, β₀] = 0`, any a.e.-measurable compact-domain
restricted empirical maximizer `θ_tilde n` on `K ∩ {θ | m θ = 0}` converges in `P.real`-probability
to `!₂[α₀, β₀]`. -/
theorem tendsto_measureReal_rmdpde_cons {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)} (hm_cont : ContinuousOn m K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K) (hnull : m !₂[α₀, β₀] = 0)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖θ_tilde n ω - !₂[α₀, β₀]‖}) atTop (𝓝 0) :=
  tendsto_measureReal_norm_sub_ge_of_ae_tendsto hθ_meas
    (ae_tendsto_rmdpde_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hK hm_cont hKdom hmem₀ hnull
      hindep hX hmax) hε

/-- **Consistency in Probability of the Concrete Borel-Measurable RMDPDE `rmdpdeOn`** under
`m !₂[α₀, β₀] = 0`. -/
theorem tendsto_measureReal_rmdpdeOn_cons {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)} (hm_cont : ContinuousOn m K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K) (hnull : m !₂[α₀, β₀] = 0)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖rmdpdeOn τ K m (fun i : Fin n ↦ X (i : ℕ) ω) -
      !₂[α₀, β₀]‖}) atTop (𝓝 0) :=
  tendsto_measureReal_norm_sub_ge_of_ae_tendsto
    (fun _ ↦ (measurable_rmdpdeOn hτ ⟨_, hmem₀, hnull⟩ hK hm_cont
      (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩)
      (fun i ↦ hX_meas (i : ℕ))).aemeasurable)
    (ae_tendsto_rmdpdeOn hα₀ hβ₀ hτ hK hm_cont hKdom hmem₀ hnull hindep hX) hε

/-! ### 3. Bahadur Master Identities and Deterministic Residual Bounds -/

/-- Exact algebraic decomposition of the RMDPDE Bahadur residual and scaled sample score. -/
theorem rmdpde_master_identities {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom1 : dpdMomentCondition β₀ τ)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ} (hnull : m !₂[α₀, β₀] = 0)
    (s : ℝ) (θ U_θ U₀ : EuclideanSpace ℝ (Fin 2)) :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
    let M₀ := M α₀ β₀
    let P₀ := PMat τ α₀ β₀ M₀
    let Q₀ := QMat τ α₀ β₀ M₀
    let J₀ := JMat τ α₀ β₀
    let P_θ := PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1))
    let Ψ := llPopScore τ α₀ β₀
    let R_Ψ := Ψ θ - (-J₀.toEuclideanLin (θ - θ₀))
    let ΔΨ := (U_θ - Ψ θ) - (U₀ - Ψ θ₀)
    let R_m := m θ - m θ₀ - LinearMap.toContinuousLinearMap M₀.transpose.toEuclideanLin (θ - θ₀)
    s • (θ - θ₀) - P₀.toEuclideanLin (s • U₀) =
      P₀.toEuclideanLin (s • R_Ψ) + P₀.toEuclideanLin (s • ΔΨ) -
        P_θ.toEuclideanLin (s • U_θ) - (P₀ - P_θ).toEuclideanLin (s • U_θ) +
        Q₀.toEuclideanLin (s • m θ) - Q₀.toEuclideanLin (s • R_m) ∧
    s • U_θ = s • U₀ - J₀.toEuclideanLin (s • (θ - θ₀)) + s • R_Ψ + s • ΔΨ := by
  intro θ₀ M₀ P₀ Q₀ J₀ P_θ Ψ R_Ψ ΔΨ R_m
  have hΨ0 : Ψ θ₀ = 0 := llPopScore_self hα₀ hβ₀ hτ hmom1
  have hm0 : m θ₀ = 0 := hnull
  have hU_id : U_θ = U₀ - J₀.toEuclideanLin (θ - θ₀) + R_Ψ + ΔΨ := by
    dsimp only [R_Ψ, ΔΨ]; rw [hΨ0, sub_zero]; abel
  have hU_scaled : s • U_θ = s • U₀ - J₀.toEuclideanLin (s • (θ - θ₀)) + s • R_Ψ + s • ΔΨ := by
    conv_lhs => rw [hU_id]
    rw [smul_add, smul_add, smul_sub, map_smul]
  refine ⟨?_, hU_scaled⟩
  have hres := PMat_mul_JMat_add_QMat_mul_M_transpose hα₀ hβ₀ hτ hmom1 M₀
  have hdecomp : s • (θ - θ₀) =
      P₀.toEuclideanLin (J₀.toEuclideanLin (s • (θ - θ₀))) +
        Q₀.toEuclideanLin (LinearMap.toContinuousLinearMap M₀.transpose.toEuclideanLin
          (s • (θ - θ₀))) := by
    have h1 : (P₀ * J₀).toEuclideanLin (s • (θ - θ₀)) =
        P₀.toEuclideanLin (J₀.toEuclideanLin (s • (θ - θ₀))) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have h2 : (Q₀ * M₀.transpose).toEuclideanLin (s • (θ - θ₀)) =
        Q₀.toEuclideanLin (LinearMap.toContinuousLinearMap M₀.transpose.toEuclideanLin
          (s • (θ - θ₀))) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [← h1, ← h2, ← toEuclideanLin_add, hres, toEuclideanLin_one]
  have hJ_s : J₀.toEuclideanLin (s • (θ - θ₀)) =
      s • U₀ - s • U_θ + s • R_Ψ + s • ΔΨ := by
    rw [hU_scaled]; abel
  have hP_split : P₀.toEuclideanLin (s • U_θ) =
      P_θ.toEuclideanLin (s • U_θ) + (P₀ - P_θ).toEuclideanLin (s • U_θ) := by
    rw [toEuclideanLin_sub]; abel
  have hm_s : LinearMap.toContinuousLinearMap M₀.transpose.toEuclideanLin (s • (θ - θ₀)) =
      s • m θ - s • R_m := by
    rw [map_smul]; dsimp only [R_m]; rw [hm0, sub_zero, smul_sub]; abel
  rw [hdecomp, hJ_s, map_add, map_add, map_sub, hP_split, hm_s]
  simp only [map_sub]
  abel_nf

/-- Deterministic norm bound for the composite-null Bahadur residual. -/
theorem norm_bahadur_residual_le {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom1 : dpdMomentCondition β₀ τ)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ} (hnull : m !₂[α₀, β₀] = 0)
    {s : ℝ} (hs_pos : 0 < s) (θ U_θ U₀ : EuclideanSpace ℝ (Fin 2))
    {α ηP Ku cP cQ cJ bP bm : ℝ} (hηP_nn : 0 ≤ ηP)
    (hcP_nn : 0 ≤ cP) (hcQ_nn : 0 ≤ cQ)
    (hcP : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (PMat τ α₀ β₀ (M α₀ β₀))‖ ≤ cP)
    (hcQ : ‖LinearMap.toContinuousLinearMap (QMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin‖ ≤ cQ)
    (hcJ : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (JMat τ α₀ β₀)‖ ≤ cJ)
    (hRΨ : ‖llPopScore τ α₀ β₀ θ - (-(JMat τ α₀ β₀).toEuclideanLin (θ - !₂[α₀, β₀]))‖ ≤
      α * ‖θ - !₂[α₀, β₀]‖)
    (hRm : ‖m θ - m !₂[α₀, β₀] -
      LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin (θ - !₂[α₀, β₀])‖ ≤
      α * ‖θ - !₂[α₀, β₀]‖)
    (hPdiff : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (PMat τ α₀ β₀ (M α₀ β₀) - PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1)))‖ ≤ ηP)
    (hΔ : s * ‖(U_θ - llPopScore τ α₀ β₀ θ) - (U₀ - llPopScore τ α₀ β₀ !₂[α₀, β₀])‖ ≤
      α * (1 + s * ‖θ - !₂[α₀, β₀]‖))
    (hU₀ : ‖s • U₀‖ ≤ Ku)
    (hPθ :
      ‖(PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1))).toEuclideanLin (s • U_θ)‖ ≤ bP)
    (hmθ : ‖s • m θ‖ ≤ bm) :
    ‖s • (θ - !₂[α₀, β₀]) - (PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • U₀)‖ ≤
      cP * (α * (s * ‖θ - !₂[α₀, β₀]‖)) + cP * (α * (1 + s * ‖θ - !₂[α₀, β₀]‖)) + bP +
        ηP * (Ku + α + (cJ + 2 * α) * (s * ‖θ - !₂[α₀, β₀]‖)) +
        cQ * bm + cQ * (α * (s * ‖θ - !₂[α₀, β₀]‖)) := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
  let x := s * ‖θ - θ₀‖
  have hx_nn : 0 ≤ x := mul_nonneg hs_pos.le (norm_nonneg _)
  let P₀_op := Matrix.toEuclideanCLM (𝕜 := ℝ) (PMat τ α₀ β₀ (M α₀ β₀))
  let Q₀_op := LinearMap.toContinuousLinearMap (QMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin
  let J₀_op := Matrix.toEuclideanCLM (𝕜 := ℝ) (JMat τ α₀ β₀)
  let R_Ψ := llPopScore τ α₀ β₀ θ - (-(JMat τ α₀ β₀).toEuclideanLin (θ - θ₀))
  let ΔΨ := (U_θ - llPopScore τ α₀ β₀ θ) - (U₀ - llPopScore τ α₀ β₀ θ₀)
  let R_m :=
    m θ - m θ₀ - LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin (θ - θ₀)
  obtain ⟨hid, hU_sc⟩ := rmdpde_master_identities hα₀ hβ₀ hτ hmom1 hnull s θ U_θ U₀
  have hR_bd : s * ‖R_Ψ‖ ≤ α * x := by
    calc s * ‖R_Ψ‖ ≤ s * (α * ‖θ - θ₀‖) := mul_le_mul_of_nonneg_left hRΨ hs_pos.le
      _ = α * x := by dsimp [x]; ring
  have hRm_bd : s * ‖R_m‖ ≤ α * x := by
    calc s * ‖R_m‖ ≤ s * (α * ‖θ - θ₀‖) := mul_le_mul_of_nonneg_left hRm hs_pos.le
      _ = α * x := by dsimp [x]; ring
  have hUθ_norm : ‖s • U_θ‖ ≤ Ku + α + (cJ + 2 * α) * x := by
    rw [hU_sc]
    have hJ_bd : ‖(JMat τ α₀ β₀).toEuclideanLin (s • (θ - θ₀))‖ ≤ cJ * x := by
      rw [← Matrix.toEuclideanCLM_apply]
      calc ‖J₀_op (s • (θ - θ₀))‖ ≤ ‖J₀_op‖ * ‖s • (θ - θ₀)‖ := J₀_op.le_opNorm _
        _ ≤ cJ * x := by
            rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
            exact mul_le_mul_of_nonneg_right hcJ hx_nn
    have htri : ‖s • U₀ - (JMat τ α₀ β₀).toEuclideanLin (s • (θ - θ₀)) + s • R_Ψ + s • ΔΨ‖ ≤
        ‖s • U₀‖ + ‖(JMat τ α₀ β₀).toEuclideanLin (s • (θ - θ₀))‖ + ‖s • R_Ψ‖ + ‖s • ΔΨ‖ := by
      linarith [norm_add_le (s • U₀ - (JMat τ α₀ β₀).toEuclideanLin (s • (θ - θ₀)) + s • R_Ψ)
          (s • ΔΨ),
        norm_add_le (s • U₀ - (JMat τ α₀ β₀).toEuclideanLin (s • (θ - θ₀))) (s • R_Ψ),
        norm_sub_le (s • U₀) ((JMat τ α₀ β₀).toEuclideanLin (s • (θ - θ₀)))]
    have hns1 : ‖s • R_Ψ‖ = s * ‖R_Ψ‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hns2 : ‖s • ΔΨ‖ = s * ‖ΔΨ‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    rw [hns1, hns2] at htri
    linarith
  have hopP : ∀ v : EuclideanSpace ℝ (Fin 2),
      ‖(PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin v‖ ≤ cP * ‖v‖ := fun v ↦ by
    rw [← Matrix.toEuclideanCLM_apply]
    exact (P₀_op.le_opNorm v).trans (mul_le_mul_of_nonneg_right hcP (norm_nonneg v))
  have hopQ : ∀ v : EuclideanSpace ℝ (Fin r),
      ‖(QMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin v‖ ≤ cQ * ‖v‖ := fun v ↦ by
    change ‖Q₀_op v‖ ≤ cQ * ‖v‖
    exact (Q₀_op.le_opNorm v).trans (mul_le_mul_of_nonneg_right hcQ (norm_nonneg v))
  have h1 : ‖(PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • R_Ψ)‖ ≤ cP * (α * x) :=
    (hopP _).trans (by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      exact mul_le_mul_of_nonneg_left hR_bd hcP_nn)
  have h2 : ‖(PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • ΔΨ)‖ ≤ cP * (α * (1 + x)) :=
    (hopP _).trans (by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      exact mul_le_mul_of_nonneg_left hΔ hcP_nn)
  have h4 : ‖(PMat τ α₀ β₀ (M α₀ β₀) - PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1))).toEuclideanLin
      (s • U_θ)‖ ≤ ηP * (Ku + α + (cJ + 2 * α) * x) := by
    let Pdiff_op := Matrix.toEuclideanCLM (𝕜 := ℝ)
      (PMat τ α₀ β₀ (M α₀ β₀) - PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1)))
    change ‖Pdiff_op (s • U_θ)‖ ≤ _
    exact (Pdiff_op.le_opNorm _).trans (mul_le_mul hPdiff hUθ_norm (norm_nonneg _) hηP_nn)
  have h5 : ‖(QMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • m θ)‖ ≤ cQ * bm :=
    (hopQ _).trans (mul_le_mul_of_nonneg_left hmθ hcQ_nn)
  have h6 : ‖(QMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • R_m)‖ ≤ cQ * (α * x) :=
    (hopQ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      exact mul_le_mul_of_nonneg_left hRm_bd hcQ_nn)
  have htri5 : ∀ a b c d e f : EuclideanSpace ℝ (Fin 2),
      ‖a + b - c - d + e - f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := fun a b c d e f ↦ by
    linarith [norm_sub_le (a + b - c - d + e) f, norm_add_le (a + b - c - d) e,
      norm_sub_le (a + b - c) d, norm_sub_le (a + b) c, norm_add_le a b]
  change ‖s • (θ - θ₀) - (PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • U₀)‖ ≤ _
  rw [hid]
  have hbd := htri5
    ((PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • R_Ψ))
    ((PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • ΔΨ))
    ((PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1))).toEuclideanLin (s • U_θ))
    ((PMat τ α₀ β₀ (M α₀ β₀) - PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1))).toEuclideanLin (s • U_θ))
    ((QMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • m θ))
    ((QMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • R_m))
  linarith

end Papers.arxiv_2503_14447

end
