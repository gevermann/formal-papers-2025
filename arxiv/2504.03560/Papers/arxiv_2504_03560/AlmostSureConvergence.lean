module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.MoreauConjugateBounds

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.Calculus.Gradient

/-!
# Joint Almost-Sure Convergence of Coupled Dual Averaging

Repaired Cauchy–Schwarz variance-gradient bound and dimensional-inhomogeneity counterexample,
coupled martingale noise SLLN (Lemma B.2), joint Robbins–Siegmund Lyapunov convergence, cumulative
gradient error growth bound (Lemma B.3), no-timescale-separation inequality (Remark 5.3), and
almost-sure convergence of the coupled single-loop NDA iterates and Cesàro averages
(`arXiv:2504.03560`, Section 5.1, Theorem 5.2, Remark 5.3, and Appendix B.2–B.3) under standard
Lean axioms.
-/

public section

open Bornology Filter InnerProductSpace MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2504_03560
attribute [local simp] activeMatrix_apply toEuclideanLin_activeMatrix_apply activeRhs_apply
  inactiveMatrix_apply inactiveRhs_apply mem_polyhedron_iff mem_activeFinset_iff
  mem_inactiveFinset_iff mem_activeNullspace_iff activeProjector_comp_self
  activeProjector_apply_idem activeProjector_comp_adjoint_activeMatrix
  toEuclideanLin_activeProjectorMatrix expectedObj_apply stochGrad_apply hessianLin_apply
  toEuclideanLin_hessianMatrix rmSAIter_zero rmSAIter_succ prSAIter_zero prSAIter_succ
  ndaAvg_apply ndaProxObj_apply ndaStep_univ ndaIter_zero ndaIter_succ projHessian_apply
  toEuclideanLin_projHessianPseudoInvMatrix rnISStochGrad_apply paramISStochGrad_apply
  expTiltCgf_apply expTiltRatio_apply expTiltMeasure_apply_eq nqeObj_apply isVarLoss_apply
  isVarObj_apply isVarStochGrad_apply ofLp_jointVec jointFst_apply jointSnd_apply
  jointFst_jointVec jointSnd_jointVec jointVec_jointFst_jointSnd jointVec_zero jointVec_add
  jointVec_neg jointVec_sub jointVec_smul inner_jointVec norm_jointVec_sq jointEquiv_apply
  jointEquiv_symm_apply mem_jointSet_iff jointVec_mem_jointSet_iff coupledGSeq_apply
  coupledHSeq_apply coupledNDATheta_zero coupledNDAMu_zero coupledNDATheta_succ
  coupledNDAMu_succ ndaStepSize_zero ndaStepSize_succ ndaStepClock_zero ndaStepClock_succ
  ndaConj_apply ndaLyapunov_apply

local notation:1024 "EucV " n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat " m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ
local notation:1024 "toLin " M:1024 => Matrix.toEuclideanLin M

variable {p s r q m : ℕ}

/-! ### 1. Repaired Variance-Gradient Norm Bound and Unrooted-Hölder Counterexample -/

/-- Repaired Cauchy–Schwarz bound `‖∇_μ v(θ, μ)‖ ≤ H_M` and uniform difference bound
`‖∇_μ v(θ, μ) - ∇_μ v(θ*, μ)‖ ≤ 2 * H_M` on `polyhedron A b × polyhedron C d` (replacing the
dimensionally inhomogeneous `2 * H_M ^ 2` bound in `arXiv:2504.03560`, Section 5.1). -/
theorem norm_gradient_isVarObj_le_of_assumptionIS {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m}
    {d : Fin q → ℝ} {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m}
    {G_M H_M : ℝ} (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    {θ : EucV s} (hθ : θ ∈ polyhedron A b) {μ : EucV m} (hμ : μ ∈ polyhedron C d) :
    ‖gradient (isVarObj A b ℙ₀ G ℓ θ) μ‖ ≤ H_M ∧
      (θStar ∈ polyhedron A b →
        ‖gradient (isVarObj A b ℙ₀ G ℓ θ) μ - gradient (isVarObj A b ℙ₀ G ℓ θStar) μ‖ ≤
          2 * H_M) := by
  have hsingle {θ' : EucV s} (hθ' : θ' ∈ polyhedron A b) :
      ‖gradient (isVarObj A b ℙ₀ G ℓ θ') μ‖ ≤ H_M := by
    have hGθ_m : AEStronglyMeasurable (G θ') ℙ₀ :=
      (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hℓ_m : ∀ μ' ∈ U_ℳ, AEStronglyMeasurable (fun x ↦ ℓ x μ') ℙ₀ := fun _ _ ↦
      (hℓ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hV_int (μ' : EucV m) (hμ' : μ' ∈ U_ℳ) := hIS.integrable_isVarLoss hθ' hGθ_m hℓ_m hμ'
    obtain ⟨hint1, hgrad⟩ := (convexOn_and_hasGradientAt_isVarObj A b G θ' hIS.isOpen_domain
      hIS.isClass hV_int).2 μ (hIS.polyhedron_subset_domain hμ)
    let Y := isVarStochGrad A b G ℓ θ' μ
    have hpt_sq (x : EucV r) : ‖Y x‖ ^ 2 =
        ‖activeProjector A b θ' (G θ' x)‖ ^ 4 * ‖gradient (fun μ' ↦ ℓ x μ') μ‖ ^ 2 := by
      dsimp only [Y]; rw [isVarStochGrad_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]; ring
    have hsq_int : Integrable (fun x ↦ ‖Y x‖ ^ 2) ℙ₀ := by
      simp_rw [hpt_sq]; exact hIS.integrable_H_sq θ' hθ' μ hμ
    have hsq_le : ∫ x, ‖Y x‖ ^ 2 ∂ℙ₀ ≤ H_M ^ 2 := by
      simp_rw [hpt_sq]; exact hIS.bound_H_sq θ' hθ' μ hμ
    have h1_int : Integrable (fun x ↦ ‖Y x‖) ℙ₀ := hint1.norm
    let c : ℝ := ∫ x, ‖Y x‖ ∂ℙ₀
    have hvar : c ^ 2 ≤ ∫ x, ‖Y x‖ ^ 2 ∂ℙ₀ := by
      have h2c : Integrable (fun x ↦ 2 * c * ‖Y x‖) ℙ₀ := h1_int.const_mul (2 * c)
      have h0 : 0 ≤ ∫ x, (‖Y x‖ ^ 2 - 2 * c * ‖Y x‖ + c ^ 2) ∂ℙ₀ :=
        integral_nonneg fun x ↦ by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (‖Y x‖ - c)]
      rw [integral_add (f := fun x ↦ ‖Y x‖ ^ 2 - 2 * c * ‖Y x‖) (g := fun _ ↦ c ^ 2)
          (hsq_int.sub h2c) (integrable_const _),
        integral_sub (f := fun x ↦ ‖Y x‖ ^ 2) (g := fun x ↦ 2 * c * ‖Y x‖) hsq_int h2c,
        integral_const_mul, integral_const] at h0
      simp only [smul_eq_mul, probReal_univ, one_mul, c] at h0; linarith
    have hnorm_le : ‖gradient (isVarObj A b ℙ₀ G ℓ θ') μ‖ ≤ c := by
      rw [hgrad.gradient]; exact norm_integral_le_integral_norm Y
    nlinarith [sq_nonneg (‖gradient (isVarObj A b ℙ₀ G ℓ θ') μ‖ - H_M), hIS.nonneg_H_M,
      norm_nonneg (gradient (isVarObj A b ℙ₀ G ℓ θ') μ)]
  refine ⟨hsingle hθ, fun hθStar ↦ ?_⟩
  exact (norm_sub_le _ _).trans (by linarith [hsingle hθ, hsingle hθStar])

private lemma euc1_norm_eq_abs (u : EucV 1) : ‖u‖ = |u 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
    Real.norm_eq_abs]

private lemma rad1_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (e₀ : EucV 1) (g : EucV 1 → E) :
    let ℙ₀ : Measure (EucV 1) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e₀) + (2⁻¹ : ℝ≥0∞) • Measure.dirac e₀
    Integrable g ℙ₀ ∧ ∫ x, g x ∂ℙ₀ = (1 / 2 : ℝ) • g (-e₀) + (1 / 2 : ℝ) • g e₀ := by
  dsimp only
  have hi_d (a : EucV 1) : Integrable g (Measure.dirac a) :=
    (integrable_const (g a)).congr (ae_eq_dirac g).symm
  have hi_s (a : EucV 1) : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac a) :=
    (hi_d a).smul_measure (by simp)
  refine ⟨(hi_s (-e₀)).add_measure (hi_s e₀), ?_⟩
  rw [integral_add_measure (hi_s (-e₀)) (hi_s e₀), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have hhalf : ((2⁻¹ : ℝ≥0∞).toReal : ℝ) = 1 / 2 := by
    rw [ENNReal.toReal_inv]; norm_num
  rw [hhalf]

private lemma subgradient_le_of_convexOn {k : ℕ} {S : Set (EucV k)} {ψ : EucV k → ℝ}
    (hcv : ConvexOn ℝ S ψ) {x y : EucV k} (hx : x ∈ S) (hy : y ∈ S)
    (hg : HasGradientAt ψ (gradient ψ x) x) : ψ x - ψ y ≤ ⟪gradient ψ x, x - y⟫ := by
  set dir := y - x
  have hray : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (x + t • dir) - ψ x)) (𝓝[>] 0)
      (𝓝 ⟪gradient ψ x, dir⟫) := by
    simpa [Function.comp_def, sub_zero] using
      (hasDerivAt_ray_of_hasGradientAt hg (v := dir)).tendsto_slope_zero_right
  have hbd : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (ψ (x + t • dir) - ψ x) ≤ ψ y - ψ x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hle := hcv.2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    rw [show (1 - t) • x + t • y = x + t • dir by simp [dir]; module] at hle
    simp only [smul_eq_mul] at hle
    exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht0.le)).trans_eq
      (inv_mul_cancel_left₀ ht0.ne' _)
  have hres := le_of_tendsto hray hbd
  rw [show dir = -(x - y) from (neg_sub x y).symm, inner_neg_right] at hres; linarith

/-- Shared-carrier counterexample refuting the unrooted Hölder step in `arXiv:2504.03560`
(Section 5.1, proof of Theorem 5.2): under `AssumptionSO`, `IsParametricISFamily`, and
`AssumptionIS`, `‖∇_μ v(θ, μ) - ∇_μ v(θ*, μ)‖` can strictly exceed `2 * H_M ^ 2`. -/
theorem exists_unrooted_holder_bound_counterexample :
    ∃ (A : Mat 2 1) (b : Fin 2 → ℝ) (C : Mat 2 1) (d : Fin 2 → ℝ)
      (ℙ₀ : Measure (EucV 1)) (_ : IsProbabilityMeasure ℙ₀)
      (ℙ_IS : EucV 1 → Measure (EucV 1)) (f : EucV 1 → ℝ)
      (G : EucV 1 → EucV 1 → EucV 1) (ℓ : EucV 1 → EucV 1 → ℝ)
      (θStar μStar : EucV 1) (G_M H_M : ℝ) (θ μ : EucV 1),
      AssumptionSO A b f θStar ∧
      IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ ∧
      AssumptionIS A b C d Set.univ ℙ₀ G ℓ θStar μStar G_M H_M ∧
      θ ∈ polyhedron A b ∧ μ ∈ polyhedron C d ∧
      2 * H_M ^ 2 <
        ‖gradient (isVarObj A b ℙ₀ G ℓ θ) μ - gradient (isVarObj A b ℙ₀ G ℓ θStar) μ‖ := by
  let e₀ : EucV 1 := EuclideanSpace.single 0 1
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let A : Mat 2 1 := ![![1], ![-1]]
  let b : Fin 2 → ℝ := ![1, 1]
  let ℙ₀ : Measure (EucV 1) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e₀) + (2⁻¹ : ℝ≥0∞) • Measure.dirac e₀
  have hprob : IsProbabilityMeasure ℙ₀ := ⟨by
    simp [ℙ₀, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]⟩
  let ℙ_IS := expTiltMeasure ℙ₀
  let ℓ := expTiltRatio ℙ₀
  let c₀ : ℝ := 1 / 1000
  have hc₀_pos : 0 < c₀ := by norm_num [c₀]
  let f (θ : EucV 1) : ℝ := (c₀ / 2) * ‖θ‖ ^ 2
  let G (θ x : EucV 1) : EucV 1 := c₀ • θ + c₀ • x
  have hint_exp (μ : EucV 1) : Integrable (fun x ↦ Real.exp ⟪μ, x⟫) ℙ₀ :=
    (rad1_integrable e₀ (fun x ↦ Real.exp ⟪μ, x⟫)).1
  have hmem_box {u : EucV 1} : u ∈ polyhedron A b ↔ |u 0| ≤ 1 := by
    rw [mem_polyhedron_iff, Fin.forall_fin_two]
    simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, neg_mul]
    exact ⟨fun ⟨h1, h2⟩ ↦ abs_le.mpr ⟨by linarith, h1⟩,
      fun h ↦ ⟨(abs_le.mp h).2, by linarith [(abs_le.mp h).1]⟩⟩
  have hproj_id {u : EucV 1} (hu : |u 0| < 1) (v : EucV 1) : activeProjector A b u v = v := by
    have hempty : activeFinset A b u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      rw [mem_activeFinset_iff] at hj
      fin_cases j <;> simp [A, b, Matrix.mulVec, dotProduct] at hj <;> linarith [abs_lt.mp hu]
    rw [activeProjector_eq_starProjection]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (mem_activeNullspace_iff.mpr fun j hj ↦ False.elim (by simp [hempty] at hj))
      (fun _ _ ↦ by simp)
  have hf_grad (u : EucV 1) : HasGradientAt f (c₀ • u) u := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hc2 : 0 < c₀ / 2 := half_pos hc₀_pos
    filter_upwards [Metric.ball_mem_nhds (0 : EucV 1) (div_pos hε hc2)] with h hh
    rw [mem_ball_zero_iff] at hh
    have hid : f (u + h) - f u - ⟪c₀ • u, h⟫ = (c₀ / 2) * ‖h‖ ^ 2 := by
      dsimp only [f]; rw [norm_add_sq_real, real_inner_smul_left]; ring
    have hlt : (c₀ / 2) * ‖h‖ ≤ ε :=
      (mul_lt_mul_of_pos_left hh hc2).le.trans_eq (mul_div_cancel₀ ε hc2.ne')
    rw [hid, Real.norm_of_nonneg (mul_nonneg hc2.le (sq_nonneg _)), sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlt (norm_nonneg h)
  have hf_cd : ContDiff ℝ 2 f := by
    have heq : f = fun u : EucV 1 ↦ (c₀ / 2) * (EuclideanSpace.proj (0 : Fin 1) u) ^ 2 := by
      ext u; simp [f, euc1_norm_eq_abs]
    rw [heq]; fun_prop
  have hf_hess : (hessianMatrix f 0).PosDef := by
    have hfg : gradient f = fun u : EucV 1 ↦ c₀ • u := funext fun u ↦ (hf_grad u).gradient
    have hfd : fderiv ℝ (gradient f) 0 = c₀ • ContinuousLinearMap.id ℝ (EucV 1) := by
      rw [hfg]; exact ((c₀ • ContinuousLinearMap.id ℝ (EucV 1)).hasFDerivAt (x := 0)).fderiv
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_hessianMatrix_of_contDiffAt_two hf_cd.contDiffAt), fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hlin := congr_arg (fun L ↦ ⟪toLp 2 x, L (toLp 2 x)⟫)
      (toEuclideanLin_hessianMatrix (f := f) (θ := 0))
    simp only [hessianLin_apply, hfd, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_right, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Fin.sum_univ_one] at hlin
    rw [star_trivial, dotProduct, Fin.sum_univ_one, mul_comm (x 0), hlin]
    exact mul_pos hc₀_pos (mul_self_pos.mpr hx0)
  have hSO : AssumptionSO A b f 0 := ⟨
    ⟨convex_polyhedron A b, fun u _ v _ a₁ a₂ ha₁ ha₂ hsum ↦ by
      simp only [f, euc1_norm_eq_abs, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, sq_abs]
      have hsq : (a₁ * u 0 + a₂ * v 0) ^ 2 ≤ a₁ * u 0 ^ 2 + a₂ * v 0 ^ 2 := by
        have hnn : 0 ≤ a₁ * a₂ * (u 0 - v 0) ^ 2 :=
          mul_nonneg (mul_nonneg ha₁ ha₂) (sq_nonneg _)
        have hid : a₁ * u 0 ^ 2 + a₂ * v 0 ^ 2 - (a₁ * u 0 + a₂ * v 0) ^ 2 =
            a₁ * a₂ * (u 0 - v 0) ^ 2 + (1 - (a₁ + a₂)) * (a₁ * u 0 ^ 2 + a₂ * v 0 ^ 2) := by ring
        rw [hsum, sub_self, zero_mul, add_zero] at hid
        linarith
      exact (mul_le_mul_of_nonneg_left hsq (half_pos hc₀_pos).le).trans_eq (by ring)⟩,
    ⟨Set.univ, isOpen_univ, subset_univ _, hf_cd.contDiffOn.of_le (by norm_num)⟩,
    ⟨Set.univ, isOpen_univ, mem_univ _, hf_cd.contDiffOn⟩,
    by rw [hmem_box]; simp,
    fun u _ hu ↦ by
      have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by ext i; fin_cases i; simpa using h0)
      dsimp only [f]; rw [norm_zero, euc1_norm_eq_abs, sq_abs]
      nlinarith [mul_self_pos.mpr hu0],
    hf_hess,
    Metric.isBounded_iff_subset_closedBall (0 : EucV 1) |>.mpr ⟨1, fun u hu ↦ by
      rw [mem_closedBall_zero_iff, euc1_norm_eq_abs]; exact hmem_box.mp hu⟩⟩
  have hF : IsParametricISFamily (polyhedron A b) ℙ₀ ℙ_IS ℓ :=
    isParametricISFamily_expTilt (polyhedron A b) hint_exp
  have hIS_cls : AssumptionISClass Set.univ ℓ := expTilt_assumptionISClass hint_exp
  have hmgf (μ : EucV 1) : ∫ x, Real.exp ⟪μ, x⟫ ∂ℙ₀ =
      (Real.exp (-μ 0) + Real.exp (μ 0)) / 2 := by
    rw [(rad1_integrable e₀ (fun x ↦ Real.exp ⟪μ, x⟫)).2]
    have hin_p : ⟪μ, e₀⟫ = μ 0 := by simp [PiLp.inner_apply, he₀0]
    have hin_m : ⟪μ, -e₀⟫ = -μ 0 := by rw [inner_neg_right, hin_p]
    rw [hin_m, hin_p]; simp only [smul_eq_mul]; ring
  have hℓ_m1 (μ : EucV 1) : ℓ (-e₀) μ = (1 + Real.exp (2 * μ 0)) / 2 := by
    have hpos : 0 < (Real.exp (-μ 0) + Real.exp (μ 0)) / 2 := by positivity
    dsimp only [ℓ]; rw [expTiltRatio_apply, expTiltCgf_apply, hmgf μ, Real.exp_add,
      Real.exp_log hpos]
    have hin : ⟪μ, -e₀⟫ = -μ 0 := by simp [PiLp.inner_apply, he₀0]
    rw [hin, neg_neg]
    calc Real.exp (μ 0) * ((Real.exp (-μ 0) + Real.exp (μ 0)) / 2)
      _ = (Real.exp (μ 0 + -μ 0) + Real.exp (μ 0 + μ 0)) / 2 := by simp_rw [Real.exp_add]; ring
      _ = (1 + Real.exp (2 * μ 0)) / 2 := by rw [add_neg_cancel, Real.exp_zero]; ring_nf
  have hℓ_p1 (μ : EucV 1) : ℓ e₀ μ = (1 + Real.exp (-2 * μ 0)) / 2 := by
    have hpos : 0 < (Real.exp (-μ 0) + Real.exp (μ 0)) / 2 := by positivity
    dsimp only [ℓ]; rw [expTiltRatio_apply, expTiltCgf_apply, hmgf μ, Real.exp_add,
      Real.exp_log hpos]
    have hin : ⟪μ, e₀⟫ = μ 0 := by simp [PiLp.inner_apply, he₀0]
    rw [hin]
    calc Real.exp (-μ 0) * ((Real.exp (-μ 0) + Real.exp (μ 0)) / 2)
      _ = (Real.exp (-μ 0 + -μ 0) + Real.exp (-μ 0 + μ 0)) / 2 := by simp_rw [Real.exp_add]; ring
      _ = (1 + Real.exp (-2 * μ 0)) / 2 := by rw [neg_add_cancel, Real.exp_zero]; ring_nf
  have hlin_grad (k_sc : ℝ) (μ : EucV 1) :
      HasGradientAt (fun μ' : EucV 1 ↦ k_sc * μ' 0) (k_sc • e₀) μ := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun _ hε ↦ Eventually.of_forall fun h ↦ ?_
    have h0 : k_sc * (μ + h) 0 - k_sc * μ 0 - ⟪k_sc • e₀, h⟫ = 0 := by
      simp only [PiLp.add_apply, PiLp.inner_apply, Fin.sum_univ_one, PiLp.smul_apply, he₀0,
        smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial]; ring
    rw [h0, norm_zero]; exact mul_nonneg hε.le (norm_nonneg h)
  have hgl_m1 (μ : EucV 1) :
      gradient (fun μ' ↦ ℓ (-e₀) μ') μ = Real.exp (2 * μ 0) • e₀ := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp t) / 2) (Real.exp (2 * μ 0) / 2) (2 * μ 0) :=
      (((hasDerivAt_const _ (1 : ℝ)).add (Real.hasDerivAt_exp _)).div_const 2).congr_deriv
        (by ring)
    have hc := HasDerivAt.comp_hasGradientAt (x := μ) hd (hlin_grad 2 μ)
    rw [show (fun μ' ↦ ℓ (-e₀) μ') = fun μ' : EucV 1 ↦ (1 + Real.exp (2 * μ' 0)) / 2 from
      funext hℓ_m1]
    exact (hc.gradient).trans (by rw [smul_smul]; congr 1; ring)
  have hgl_p1 (μ : EucV 1) :
      gradient (fun μ' ↦ ℓ e₀ μ') μ = (-Real.exp (-2 * μ 0)) • e₀ := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp t) / 2) (Real.exp (-2 * μ 0) / 2) (-2 * μ 0) :=
      (((hasDerivAt_const _ (1 : ℝ)).add (Real.hasDerivAt_exp _)).div_const 2).congr_deriv
        (by ring)
    have hc := HasDerivAt.comp_hasGradientAt (x := μ) hd (hlin_grad (-2) μ)
    rw [show (fun μ' ↦ ℓ e₀ μ') = fun μ' : EucV 1 ↦ (1 + Real.exp (-2 * μ' 0)) / 2 from
      funext hℓ_p1]
    exact (hc.gradient).trans (by rw [smul_smul]; congr 1; ring)
  have hv0_eq (μ : EucV 1) :
      isVarObj A b ℙ₀ G ℓ 0 μ =
        (c₀ ^ 2 / 4) * (Real.exp (2 * μ 0) + 2 + Real.exp (-2 * μ 0)) := by
    rw [isVarObj_apply, (rad1_integrable e₀ (isVarLoss A b G ℓ 0 μ)).2]
    simp only [isVarLoss_apply, hproj_id (by simp : |(0 : EucV 1) 0| < 1), G, smul_zero, zero_add,
      hℓ_m1 μ, hℓ_p1 μ, norm_smul, norm_neg, he₀_norm, mul_one, Real.norm_of_nonneg hc₀_pos.le,
      smul_eq_mul]
    ring
  have hv0_cd : ContDiff ℝ 2 (isVarObj A b ℙ₀ G ℓ 0) := by
    have heq : isVarObj A b ℙ₀ G ℓ 0 = fun μ : EucV 1 ↦
        (c₀ ^ 2 / 4) * (Real.exp (2 * EuclideanSpace.proj (0 : Fin 1) μ) + 2 +
          Real.exp (-2 * EuclideanSpace.proj (0 : Fin 1) μ)) := funext hv0_eq
    rw [heq]; fun_prop
  have hv0_grad (μ : EucV 1) : HasGradientAt (isVarObj A b ℙ₀ G ℓ 0)
      (((c₀ ^ 2 / 2) * (Real.exp (2 * μ 0) - Real.exp (-2 * μ 0))) • e₀) μ := by
    have hV_i : ∀ μ' ∈ (Set.univ : Set (EucV 1)), Integrable (isVarLoss A b G ℓ 0 μ') ℙ₀ :=
      fun _ _ ↦ (rad1_integrable e₀ _).1
    have hg := ((convexOn_and_hasGradientAt_isVarObj A b G 0 isOpen_univ hIS_cls hV_i).2 μ
      (mem_univ μ)).2
    have hint_val : ∫ x, isVarStochGrad A b G ℓ 0 μ x ∂ℙ₀ =
        ((c₀ ^ 2 / 2) * (Real.exp (2 * μ 0) - Real.exp (-2 * μ 0))) • e₀ := by
      rw [(rad1_integrable e₀ (isVarStochGrad A b G ℓ 0 μ)).2]
      simp only [isVarStochGrad_apply, hproj_id (by simp : |(0 : EucV 1) 0| < 1), G, smul_zero,
        zero_add, hgl_m1 μ, hgl_p1 μ, norm_smul, norm_neg, he₀_norm, mul_one,
        Real.norm_of_nonneg hc₀_pos.le, smul_smul, ← add_smul]
      congr 1; ring
    rwa [hint_val] at hg
  have hv0_hess : (hessianMatrix (isVarObj A b ℙ₀ G ℓ 0) 0).PosDef := by
    have hvg : gradient (isVarObj A b ℙ₀ G ℓ 0) = fun μ : EucV 1 ↦
        ((c₀ ^ 2 / 2) * (Real.exp (2 * μ 0) - Real.exp (-2 * μ 0))) • e₀ :=
      funext fun μ ↦ (hv0_grad μ).gradient
    have hd_s : HasDerivAt (fun t : ℝ ↦ (c₀ ^ 2 / 2) * (Real.exp (2 * t) - Real.exp (-2 * t)))
        (2 * c₀ ^ 2) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).exp
      have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).exp
      simpa using ((h1.sub h2).const_mul (c₀ ^ 2 / 2)).congr_deriv
        (by simp [mul_zero, Real.exp_zero]; ring)
    have hfd : HasFDerivAt (gradient (isVarObj A b ℙ₀ G ℓ 0))
        ((2 * c₀ ^ 2) • ContinuousLinearMap.id ℝ (EucV 1)) 0 := by
      rw [hvg]
      have hcomp := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀).hasFDerivAt.comp
        (0 : EucV 1) (hd_s.hasFDerivAt.comp (0 : EucV 1)
          (EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt)
      refine hcomp.congr_fderiv ?_
      ext v i; fin_cases i
      simp [he₀0, mul_comm]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_hessianMatrix_of_contDiffAt_two hv0_cd.contDiffAt), fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hlin := congr_arg (fun L ↦ ⟪toLp 2 x, L (toLp 2 x)⟫)
      (toEuclideanLin_hessianMatrix (f := isVarObj A b ℙ₀ G ℓ 0) (θ := 0))
    simp only [hessianLin_apply, hfd.fderiv, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_right, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.toLpLin_apply, Fin.sum_univ_one] at hlin
    rw [star_trivial, dotProduct, Fin.sum_univ_one, mul_comm (x 0), hlin]
    exact mul_pos (by positivity) (mul_self_pos.mpr hx0)
  have hexp2_le : Real.exp 2 ≤ 16 := by
    have h1 := Real.add_one_le_exp (-1 / 2 : ℝ)
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (1 / 2 : ℝ))
      rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at hm
      linarith
    have h4 : Real.exp 1 ≤ 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]
      nlinarith [Real.exp_nonneg (1 / 2 : ℝ)]
    rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
    nlinarith [Real.exp_nonneg (1 : ℝ)]
  let G_M : ℝ := 1 / 50
  let H_M : ℝ := 1 / 15000
  have hIS : AssumptionIS A b A b Set.univ ℙ₀ G ℓ 0 0 G_M H_M := ⟨
    isOpen_univ, subset_univ _, hIS_cls,
    by rw [hmem_box]; simp,
    fun μ _ hμ_ne ↦ by
      have hμ0 : μ 0 ≠ 0 := fun h0 ↦ hμ_ne (by ext i; fin_cases i; simpa using h0)
      have hne_exp : Real.exp (μ 0) - Real.exp (-μ 0) ≠ 0 := sub_ne_zero.mpr fun heq ↦
        hμ0 (by linarith [Real.exp_injective heq])
      have hpos_sq : 0 < (Real.exp (μ 0) - Real.exp (-μ 0)) ^ 2 := sq_pos_of_ne_zero hne_exp
      have hid : (Real.exp (μ 0) - Real.exp (-μ 0)) ^ 2 =
          Real.exp (2 * μ 0) - 2 + Real.exp (-2 * μ 0) := by
        calc (Real.exp (μ 0) - Real.exp (-μ 0)) ^ 2
          _ = Real.exp (μ 0 + μ 0) - 2 * Real.exp (μ 0 + -μ 0) + Real.exp (-μ 0 + -μ 0) := by
              simp_rw [Real.exp_add]; ring
          _ = Real.exp (2 * μ 0) - 2 + Real.exp (-2 * μ 0) := by
              rw [add_neg_cancel, Real.exp_zero]; ring_nf
      rw [hv0_eq 0, hv0_eq μ]
      have hz0 : (0 : EucV 1) 0 = 0 := rfl
      rw [hz0, mul_zero, mul_zero, Real.exp_zero]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity),
    ⟨Set.univ, isOpen_univ, mem_univ _, hv0_cd.contDiffOn⟩,
    hv0_hess, hSO.isBounded, by positivity, by positivity,
    fun θ _ μ _ ↦ (rad1_integrable e₀ _).1,
    fun θ hθ μ hμ ↦ by
      rw [(rad1_integrable e₀ (fun x ↦ ‖G θ x‖ ^ 2 * ℓ x μ)).2]
      have hθb := hmem_box.mp hθ; have hμb := hmem_box.mp hμ
      have hGN (x : EucV 1) (hx : ‖x‖ = 1) : ‖G θ x‖ ^ 2 ≤ (2 * c₀) ^ 2 := by
        have hle : ‖G θ x‖ ≤ 2 * c₀ := (norm_add_le _ _).trans <| by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₀_pos.le, euc1_norm_eq_abs θ, hx]
          nlinarith
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hl1 : ℓ (-e₀) μ ≤ 9 := by
        rw [hℓ_m1 μ]
        linarith [Real.exp_le_exp.mpr (by linarith [(abs_le.mp hμb).2] : 2 * μ 0 ≤ 2), hexp2_le]
      have hl2 : ℓ e₀ μ ≤ 9 := by
        rw [hℓ_p1 μ]
        linarith [Real.exp_le_exp.mpr (by linarith [(abs_le.mp hμb).1] : -2 * μ 0 ≤ 2), hexp2_le]
      have hg1 := hGN (-e₀) (by rw [norm_neg, he₀_norm])
      have hg2 := hGN e₀ he₀_norm
      have hm_1 := mul_le_mul hg1 hl1 (hIS_cls.pos_ℓ (-e₀) μ (mem_univ μ)).le (by positivity)
      have hm_2 := mul_le_mul hg2 hl2 (hIS_cls.pos_ℓ e₀ μ (mem_univ μ)).le (by positivity)
      dsimp only [c₀, G_M] at hm_1 hm_2 ⊢; simp only [smul_eq_mul]; linarith,
    fun θ _ μ _ ↦ (rad1_integrable e₀ _).1,
    fun θ hθ μ hμ ↦ by
      rw [(rad1_integrable e₀ _).2]
      have hθb := hmem_box.mp hθ; have hμb := hmem_box.mp hμ
      have hPG (x : EucV 1) (hx : ‖x‖ = 1) : ‖activeProjector A b θ (G θ x)‖ ^ 4 ≤
          (2 * c₀) ^ 4 := by
        have hle : ‖activeProjector A b θ (G θ x)‖ ≤ 2 * c₀ :=
          (norm_activeProjector_apply_le A b θ (G θ x)).trans <| (norm_add_le _ _).trans <| by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₀_pos.le, euc1_norm_eq_abs θ, hx]
            nlinarith
        exact pow_le_pow_left₀ (norm_nonneg _) hle 4
      have hgl1 : ‖gradient (fun μ' ↦ ℓ (-e₀) μ') μ‖ ^ 2 ≤ 16 ^ 2 := by
        rw [hgl_m1 μ, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact pow_le_pow_left₀ (Real.exp_nonneg _)
          ((Real.exp_le_exp.mpr (by linarith [(abs_le.mp hμb).2])).trans hexp2_le) 2
      have hgl2 : ‖gradient (fun μ' ↦ ℓ e₀ μ') μ‖ ^ 2 ≤ 16 ^ 2 := by
        rw [hgl_p1 μ, norm_smul, he₀_norm, mul_one, norm_neg,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact pow_le_pow_left₀ (Real.exp_nonneg _)
          ((Real.exp_le_exp.mpr (by linarith [(abs_le.mp hμb).1])).trans hexp2_le) 2
      have hp_m1 := hPG (-e₀) (by rw [norm_neg, he₀_norm])
      have hp_p1 := hPG e₀ he₀_norm
      have hm_1 := mul_le_mul hp_m1 hgl1 (sq_nonneg _) (by positivity)
      have hm_2 := mul_le_mul hp_p1 hgl2 (sq_nonneg _) (by positivity)
      dsimp only [c₀, H_M] at hm_1 hm_2 ⊢; simp only [smul_eq_mul]; linarith⟩
  let θ₁ : EucV 1 := (1 / 2 : ℝ) • e₀
  let μ₁ : EucV 1 := (1 / 2 : ℝ) • e₀
  have hθ₁0 : θ₁ 0 = 1 / 2 := by simp [θ₁, he₀0]
  have hμ₁0 : μ₁ 0 = 1 / 2 := by simp [μ₁, he₀0]
  have hθ₁_mem : θ₁ ∈ polyhedron A b := by rw [hmem_box, hθ₁0]; norm_num
  have hμ₁_mem : μ₁ ∈ polyhedron A b := by rw [hmem_box, hμ₁0]; norm_num
  refine ⟨A, b, A, b, ℙ₀, hprob, ℙ_IS, f, G, ℓ, 0, 0, G_M, H_M, θ₁, μ₁,
    hSO, hF, hIS, hθ₁_mem, hμ₁_mem, ?_⟩
  have hgrad_θ₁ : gradient (isVarObj A b ℙ₀ G ℓ θ₁) μ₁ =
      ((c₀ ^ 2 / 8) * (Real.exp 1 - 9 * Real.exp (-1))) • e₀ := by
    have hV_i : ∀ μ' ∈ (Set.univ : Set (EucV 1)), Integrable (isVarLoss A b G ℓ θ₁ μ') ℙ₀ :=
      fun _ _ ↦ (rad1_integrable e₀ _).1
    rw [gradient_isVarObj A b G θ₁ isOpen_univ hIS_cls hV_i (mem_univ μ₁),
      (rad1_integrable e₀ (isVarStochGrad A b G ℓ θ₁ μ₁)).2]
    have hθ₁_lt : |θ₁ 0| < 1 := by rw [hθ₁0]; norm_num
    simp only [isVarStochGrad_apply, hproj_id hθ₁_lt, hgl_m1 μ₁, hgl_p1 μ₁]
    have hG_m1 : ‖G θ₁ (-e₀)‖ ^ 2 = c₀ ^ 2 / 4 := by
      dsimp only [G, θ₁]
      rw [show c₀ • ((1 / 2 : ℝ) • e₀) + c₀ • (-e₀) = (-(c₀ / 2)) • e₀ by module,
        norm_smul, he₀_norm, mul_one, norm_neg, Real.norm_of_nonneg (half_pos hc₀_pos).le]
      ring
    have hG_p1 : ‖G θ₁ e₀‖ ^ 2 = (9 / 4) * c₀ ^ 2 := by
      dsimp only [G, θ₁]
      rw [show c₀ • ((1 / 2 : ℝ) • e₀) + c₀ • e₀ = ((3 / 2 : ℝ) * c₀) • e₀ by module,
        norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      ring
    rw [hG_m1, hG_p1, hμ₁0]
    simp only [smul_smul, ← add_smul]
    congr 1; ring_nf
  rw [hgrad_θ₁, (hv0_grad μ₁).gradient, ← sub_smul, norm_smul, he₀_norm, mul_one,
    Real.norm_eq_abs, hμ₁0, show (2 : ℝ) * (1 / 2) = 1 by ring,
    show (-2 : ℝ) * (1 / 2) = -1 by ring]
  have hsub : (c₀ ^ 2 / 8) * (Real.exp 1 - 9 * Real.exp (-1)) -
      (c₀ ^ 2 / 2) * (Real.exp 1 - Real.exp (-1)) =
      -(c₀ ^ 2 / 8) * (3 * Real.exp 1 + 5 * Real.exp (-1)) := by ring
  rw [hsub, neg_mul, abs_neg, abs_of_pos (mul_pos (by positivity)
    (by linarith [Real.exp_pos 1, Real.exp_pos (-1)]))]
  dsimp only [c₀, H_M]
  linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (-1 : ℝ)]

/-! ### 2. Remark 5.3: No Time-Scale Separation Lower Bound -/

/-- **Remark 5.3 (`arXiv:2504.03560`)**: for any `(θ, μ) ∈ Θ × ℳ`, step size `α_step ≥ 0`, and
diameter bound `‖μ - μStar‖ ≤ diam_ℳ`, the coupled inner product is lower bounded by a
nonnegative decoupled variational term minus `diam_ℳ * α_step * ‖∇_μ v(θ, μ) - ∇_μ v(θ*, μ)‖`. -/
theorem remark_no_timescale_separation {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m}
    {d : Fin q → ℝ} {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)} {f : EucV s → ℝ}
    {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m}
    {G_M H_M : ℝ} (hSO : AssumptionSO A b f θStar)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    {θ : EucV s} (hθ : θ ∈ polyhedron A b) {μ : EucV m} (hμ : μ ∈ polyhedron C d)
    (hG_meas : AEStronglyMeasurable (G θStar) ℙ₀)
    (hℓ_meas : ∀ μ' ∈ U_ℳ, AEStronglyMeasurable (fun x ↦ ℓ x μ') ℙ₀)
    {α_step diam_ℳ : ℝ} (hα : 0 ≤ α_step) (hdiam : ‖μ - μStar‖ ≤ diam_ℳ) :
    0 ≤ α_step * (⟪gradient f θ, θ - θStar⟫ +
        ⟪gradient (isVarObj A b ℙ₀ G ℓ θStar) μ, μ - μStar⟫) ∧
      α_step * (⟪gradient f θ, θ - θStar⟫ +
          ⟪gradient (isVarObj A b ℙ₀ G ℓ θStar) μ, μ - μStar⟫) -
        diam_ℳ * α_step *
          ‖gradient (isVarObj A b ℙ₀ G ℓ θ) μ - gradient (isVarObj A b ℙ₀ G ℓ θStar) μ‖ ≤
        α_step * (⟪gradient f θ, θ - θStar⟫ +
          ⟪gradient (isVarObj A b ℙ₀ G ℓ θ) μ, μ - μStar⟫) := by
  have hf_nn : 0 ≤ ⟪gradient f θ, θ - θStar⟫ :=
    (sub_nonneg.mpr (hSO.isMinOn hθ)).trans (subgradient_le_of_convexOn hSO.convexOn hθ
      hSO.mem_polyhedron (hSO.differentiableAt_of_mem hθ).hasGradientAt)
  have hV_int (μ' : EucV m) (hμ' : μ' ∈ U_ℳ) :=
    hIS.integrable_isVarLoss hSO.mem_polyhedron hG_meas hℓ_meas hμ'
  obtain ⟨hv_cv, hv_gr⟩ := convexOn_and_hasGradientAt_isVarObj A b G θStar hIS.isOpen_domain
    hIS.isClass hV_int
  have hμ_min : isVarObj A b ℙ₀ G ℓ θStar μStar ≤ isVarObj A b ℙ₀ G ℓ θStar μ :=
    if hne : μ = μStar then hne ▸ le_rfl else (hIS.unique_minimizer μ hμ hne).le
  have hv_hg := (hv_gr μ (hIS.polyhedron_subset_domain hμ)).2
  have hv_nn : 0 ≤ ⟪gradient (isVarObj A b ℙ₀ G ℓ θStar) μ, μ - μStar⟫ :=
    (sub_nonneg.mpr hμ_min).trans (subgradient_le_of_convexOn (hv_cv.subset
      hIS.polyhedron_subset_domain (convex_polyhedron C d)) hμ hIS.mem_polyhedron
      (hv_hg.gradient ▸ hv_hg))
  refine ⟨mul_nonneg hα (add_nonneg hf_nn hv_nn), ?_⟩
  have hdiff : ⟪gradient (isVarObj A b ℙ₀ G ℓ θStar) μ - gradient (isVarObj A b ℙ₀ G ℓ θ) μ,
      μ - μStar⟫ ≤ ‖gradient (isVarObj A b ℙ₀ G ℓ θ) μ - gradient (isVarObj A b ℙ₀ G ℓ θStar) μ‖ *
        diam_ℳ :=
    (real_inner_le_norm _ _).trans (by
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hdiam (norm_nonneg _))
  rw [inner_sub_left] at hdiff
  nlinarith

/-! ### 3. Supporting Lemmas B.2 and B.3 and Theorem 5.2 -/

/-- **Lemma B.2 (`arXiv:2504.03560`)**: almost-sure convergence to zero of the clock-normalized
coupled martingale gradient noise sum. -/
theorem lemma_noise_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M α γ : ℝ}
    (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ ≤ 1)
    {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) {μ₀ : EucV m} (hμ₀ : μ₀ ∈ polyhedron C d)
    {X_IS X_nom : ℕ → Ω → EucV r}
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ (fun k ↦ ndaStepSize α γ (k + 1)) X_IS X_nom θ₀ μ₀)
      X_IS X_nom) :
    let α_seq := fun k ↦ ndaStepSize α γ (k + 1)
    let θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let G_seq := coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let H_seq := coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ (√(ndaStepClock α γ (n + 1)))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
        jointVec (G_seq k ω - gradient f (θ_seq k ω))
          (H_seq k ω - gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω)))
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ (√(ndaStepClock α γ (n + 1)))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
        (G_seq k ω - gradient f (θ_seq k ω))) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ (√(ndaStepClock α γ (n + 1)))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
        (H_seq k ω - gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω))) atTop (𝓝 0)) := by
  dsimp only
  let α_seq : ℕ → ℝ := fun k ↦ ndaStepSize α γ (k + 1)
  set θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set G_seq := coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set H_seq := coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  have hsm (k : ℕ) := stronglyMeasurable_coupledNDA ℱ A b C d hIS.isOpen_domain
    hIS.polyhedron_subset_domain hG_meas hℓ_meas hIS.isClass.differentiableAt α_seq
    hAdapt.stronglyMeasurable_X_IS hAdapt.stronglyMeasurable_X_nom θ₀ hμ₀ k
  have hθ_mem (k : ℕ) := coupledNDATheta_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hθ₀ k
  have hμ_mem (k : ℕ) := coupledNDAMu_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hμ₀ k
  have hG_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (√(ndaStepClock α γ (n + 1)))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
        (G_seq k ω - gradient f (θ_seq k ω))) atTop (𝓝 0) := by
    let dG (k : ℕ) (ω : Ω) := G_seq k ω - gradient f (θ_seq k ω)
    have hg_sm (k : ℕ) : StronglyMeasurable[ℱ k] (fun ω ↦ gradient f (θ_seq k ω)) :=
      ((TauCeti.measurable_gradient f).comp (hsm k).1.measurable).stronglyMeasurable
    have hg_bd (k : ℕ) (ω : Ω) : ‖gradient f (θ_seq k ω)‖ ≤ G_M :=
      norm_gradient_le_of_assumptionIS hF hIS hG_meas hmean (hθ_mem k ω)
    have hg_L2 (k : ℕ) : MemLp (fun ω ↦ gradient f (θ_seq k ω)) 2 P :=
      MemLp.of_bound ((hg_sm k).mono (ℱ.le k)).aestronglyMeasurable G_M
        (Eventually.of_forall (hg_bd k))
    have hc1 (k : ℕ) := condExp_coupledGSeq hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt k
    have hc2 (k : ℕ) := condExp_norm_coupledGSeq_sq_le hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt k
    have hd_L2 (k : ℕ) : MemLp (dG k) 2 P :=
      ((memLp_two_iff_integrable_sq_norm
        ((hsm k).2.2.1.mono (ℱ.le (k + 1))).aestronglyMeasurable).mpr (hc2 k).1).sub (hg_L2 k)
    have hd_md : MeasureTheory.IsMartingaleDifference dG ℱ P := by
      refine MeasureTheory.isMartingaleDifference_iff.mpr ⟨fun k ↦ (hsm k).2.2.1.sub
        ((hg_sm k).mono (ℱ.mono k.le_succ)), fun k ↦ (hd_L2 k).integrable one_le_two, fun k ↦ ?_⟩
      change P[G_seq k - fun ω ↦ gradient f (θ_seq k ω) | ℱ k] =ᵐ[P] 0
      filter_upwards [condExp_sub (hc1 k).1 ((hg_L2 k).integrable one_le_two) (ℱ k), (hc1 k).2,
        (condExp_of_stronglyMeasurable (ℱ.le k) (hg_sm k)
          ((hg_L2 k).integrable one_le_two)).eventuallyEq] with ω hs h1 h2
      simp only [Pi.sub_apply, Pi.zero_apply] at hs h1 h2 ⊢; rw [hs, h1, h2, sub_self]
    have hd_bd (k : ℕ) : P[fun ω ↦ ‖dG k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ 4 * G_M ^ 2 := by
      have hpt (ω : Ω) :
          ‖dG k ω‖ ^ 2 ≤ ((2 : ℝ) • fun ω' ↦ ‖G_seq k ω'‖ ^ 2) ω + 2 * G_M ^ 2 := by
        have hgb := hg_bd k ω
        have htri := norm_sub_le (G_seq k ω) (gradient f (θ_seq k ω))
        simp only [Pi.smul_apply, smul_eq_mul]
        nlinarith [norm_nonneg (dG k ω), norm_nonneg (G_seq k ω),
          norm_nonneg (gradient f (θ_seq k ω)),
          sq_nonneg (‖G_seq k ω‖ - ‖gradient f (θ_seq k ω)‖), hIS.nonneg_G_M]
      have h2_int : Integrable ((2 : ℝ) • fun ω ↦ ‖G_seq k ω‖ ^ 2) P := (hc2 k).1.smul _
      filter_upwards [condExp_mono (m := ℱ k) (hd_L2 k).norm.integrable_sq
          (h2_int.add (integrable_const _)) (Eventually.of_forall hpt),
        condExp_add h2_int (integrable_const (2 * G_M ^ 2)) (ℱ k),
        condExp_smul (2 : ℝ) (fun ω ↦ ‖G_seq k ω‖ ^ 2) (ℱ k), (hc2 k).2]
        with ω hl ha hs h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, condExp_const (ℱ.le k)] at hl ha hs
      linarith
    exact ae_tendsto_inv_sqrt_ndaStepClock_martingale_zero hd_md hd_L2 hd_bd hα hγ₁ hγ₂
  have hH_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (√(ndaStepClock α γ (n + 1)))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
        (H_seq k ω - gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω))) atTop (𝓝 0) := by
    let dH (k : ℕ) (ω : Ω) := H_seq k ω - gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω)
    have hc1 (k : ℕ) := condExp_coupledHSeq hF hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k
    have hc2 (k : ℕ) := condExp_norm_coupledHSeq_sq_le hF hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k
    have hg_bd (k : ℕ) (ω : Ω) :
        ‖gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω)‖ ≤ H_M :=
      (norm_gradient_isVarObj_le_of_assumptionIS hIS hG_meas hℓ_meas (hθ_mem k ω) (hμ_mem k ω)).1
    have hg_L2 (k : ℕ) :
        MemLp (fun ω ↦ gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω)) 2 P :=
      MemLp.of_bound ((hc1 k).2.1.mono (ℱ.le k)).aestronglyMeasurable H_M
        (Eventually.of_forall (hg_bd k))
    have hd_L2 (k : ℕ) : MemLp (dH k) 2 P :=
      ((memLp_two_iff_integrable_sq_norm
        ((hsm k).2.2.2.mono (ℱ.le (k + 1))).aestronglyMeasurable).mpr (hc2 k).1).sub (hg_L2 k)
    have hd_md : MeasureTheory.IsMartingaleDifference dH ℱ P := by
      refine MeasureTheory.isMartingaleDifference_iff.mpr ⟨fun k ↦ (hsm k).2.2.2.sub
        ((hc1 k).2.1.mono (ℱ.mono k.le_succ)), fun k ↦ (hd_L2 k).integrable one_le_two, fun k ↦ ?_⟩
      change P[H_seq k - fun ω ↦ gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) | ℱ k]
        =ᵐ[P] 0
      filter_upwards [condExp_sub (hc1 k).1 ((hg_L2 k).integrable one_le_two) (ℱ k), (hc1 k).2.2,
        (condExp_of_stronglyMeasurable (ℱ.le k) (hc1 k).2.1
          ((hg_L2 k).integrable one_le_two)).eventuallyEq] with ω hs h1 h2
      simp only [Pi.sub_apply, Pi.zero_apply] at hs h1 h2 ⊢; rw [hs, h1, h2, sub_self]
    have hd_bd (k : ℕ) : P[fun ω ↦ ‖dH k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ 4 * H_M ^ 2 := by
      have hpt (ω : Ω) :
          ‖dH k ω‖ ^ 2 ≤ ((2 : ℝ) • fun ω' ↦ ‖H_seq k ω'‖ ^ 2) ω + 2 * H_M ^ 2 := by
        have hgb := hg_bd k ω
        have htri := norm_sub_le (H_seq k ω)
          (gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω))
        simp only [Pi.smul_apply, smul_eq_mul]
        nlinarith [norm_nonneg (dH k ω), norm_nonneg (H_seq k ω),
          norm_nonneg (gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω)),
          sq_nonneg (‖H_seq k ω‖ - ‖gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω)‖),
          hIS.nonneg_H_M]
      have h2_int : Integrable ((2 : ℝ) • fun ω ↦ ‖H_seq k ω‖ ^ 2) P := (hc2 k).1.smul _
      filter_upwards [condExp_mono (m := ℱ k) (hd_L2 k).norm.integrable_sq
          (h2_int.add (integrable_const _)) (Eventually.of_forall hpt),
        condExp_add h2_int (integrable_const (2 * H_M ^ 2)) (ℱ k),
        condExp_smul (2 : ℝ) (fun ω ↦ ‖H_seq k ω‖ ^ 2) (ℱ k), (hc2 k).2]
        with ω hl ha hs h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, condExp_const (ℱ.le k)] at hl ha hs
      linarith
    exact ae_tendsto_inv_sqrt_ndaStepClock_martingale_zero hd_md hd_L2 hd_bd hα hγ₁ hγ₂
  refine ⟨?_, hG_lim, hH_lim⟩
  filter_upwards [hG_lim, hH_lim] with ω hG hH
  have hjc := (continuous_jointVec.tendsto (0 : EucV s × EucV m)).comp (hG.prodMk_nhds hH)
  simp only [Prod.fst_zero, Prod.snd_zero, jointVec_zero] at hjc
  refine hjc.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  simp_rw [← jointVec_smul]; rw [← jointVec_sum, ← jointVec_smul]

/-- Joint Robbins–Siegmund Lyapunov convergence and `α_{n+1}`-weighted iterate error summability
for the coupled single-loop NDA process. -/
private lemma coupled_lyapunov_conv_and_summable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M α γ : ℝ}
    (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ ≤ 1)
    {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) {μ₀ : EucV m} (hμ₀ : μ₀ ∈ polyhedron C d)
    {X_IS X_nom : ℕ → Ω → EucV r}
    (hSO : AssumptionSO A b f θStar)
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hReg : AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ (fun k ↦ ndaStepSize α γ (k + 1)) X_IS X_nom θ₀ μ₀)
      X_IS X_nom) :
    let α_seq := fun k ↦ ndaStepSize α γ (k + 1)
    let θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let G_seq := coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let H_seq := coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let z_seq := fun n ω ↦ jointVec (θ_seq n ω) (μ_seq n ω)
    let S_seq := fun n ω ↦
      ∑ k ∈ Finset.range n, ndaStepSize α γ (k + 1) • jointVec (G_seq k ω) (H_seq k ω)
    (∀ᵐ ω ∂P, Summable fun n ↦ ndaStepSize α γ (n + 1) *
      (‖θ_seq n ω - θStar‖ ^ 2 + ‖μ_seq n ω - μStar‖ ^ 2)) ∧
    (∀ᵐ ω ∂P, ∃ r₀ ≥ 0, Tendsto
      (fun n ↦ ndaLyapunov (jointVec θ₀ μ₀) (jointVec θStar μStar) (S_seq n ω) (z_seq n ω))
      atTop (𝓝 r₀)) := by
  classical
  dsimp only
  let α_seq : ℕ → ℝ := fun k ↦ ndaStepSize α γ (k + 1)
  set θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set G_seq := coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set H_seq := coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  let J := jointSet (polyhedron A b) (polyhedron C d)
  let z₀ := jointVec θ₀ μ₀
  let zStar := jointVec θStar μStar
  let z_seq (n : ℕ) (ω : Ω) := jointVec (θ_seq n ω) (μ_seq n ω)
  let Z_grad (k : ℕ) (ω : Ω) := jointVec (G_seq k ω) (H_seq k ω)
  let S_seq (n : ℕ) (ω : Ω) := ∑ k ∈ Finset.range n, ndaStepSize α γ (k + 1) • Z_grad k ω
  have hJ_ne : J.Nonempty := ⟨z₀, jointVec_mem_jointSet_iff.mpr ⟨hθ₀, hμ₀⟩⟩
  have hJ_cl : IsClosed J := by
    rw [show J = jointFst ⁻¹' (polyhedron A b) ∩ jointSnd ⁻¹' (polyhedron C d) by
      ext w; simp [J]]
    exact ((isClosed_polyhedron A b).preimage continuous_jointFst).inter
      ((isClosed_polyhedron C d).preimage continuous_jointSnd)
  have hJ_cv : Convex ℝ J := fun u hu v hv a₁ a₂ ha₁ ha₂ hab ↦ by
    obtain ⟨hu₁, hu₂⟩ := mem_jointSet_iff.mp hu
    obtain ⟨hv₁, hv₂⟩ := mem_jointSet_iff.mp hv
    rw [← jointVec_jointFst_jointSnd u, ← jointVec_jointFst_jointSnd v, ← jointVec_smul,
      ← jointVec_smul, ← jointVec_add]
    exact jointVec_mem_jointSet_iff.mpr
      ⟨(convex_polyhedron A b) hu₁ hv₁ ha₁ ha₂ hab, (convex_polyhedron C d) hu₂ hv₂ ha₁ ha₂ hab⟩
  have hzStar_mem : zStar ∈ J :=
    jointVec_mem_jointSet_iff.mpr ⟨hSO.mem_polyhedron, hIS.mem_polyhedron⟩
  have hz_eq (n : ℕ) (ω : Ω) : z_seq n ω = ndaStep J z₀ (S_seq n ω) := by
    cases n with
    | zero =>
      dsimp only [z_seq, z₀, S_seq, θ_seq, μ_seq]
      rw [Finset.range_zero, Finset.sum_empty, coupledNDATheta_zero, coupledNDAMu_zero,
        ndaStep_zero_of_mem hJ_cl hJ_cv (jointVec_mem_jointSet_iff.mpr ⟨hθ₀, hμ₀⟩)]
    | succ k => exact jointVec_coupledNDA_succ A b C d G ℓ α_seq X_IS X_nom hθ₀ hμ₀ k ω
  have hsm (k : ℕ) := stronglyMeasurable_coupledNDA ℱ A b C d hIS.isOpen_domain
    hIS.polyhedron_subset_domain hG_meas hℓ_meas hIS.isClass.differentiableAt α_seq
    hAdapt.stronglyMeasurable_X_IS hAdapt.stronglyMeasurable_X_nom θ₀ hμ₀ k
  have hθ_mem (k : ℕ) := coupledNDATheta_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hθ₀ k
  have hμ_mem (k : ℕ) := coupledNDAMu_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hμ₀ k
  have hcG (k : ℕ) := condExp_coupledGSeq hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt k
  have hcG2 (k : ℕ) := condExp_norm_coupledGSeq_sq_le hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt k
  have hcH (k : ℕ) := condExp_coupledHSeq hF hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k
  have hcH2 (k : ℕ) := condExp_norm_coupledHSeq_sq_le hF hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k
  have hb1 := coupledNDATheta_lemma_as_conv_theta hα hγ₁ hγ₂ hθ₀ hμ₀ hF hIS hReg hSO.convexOn
    (fun θ hθ ↦ (hSO.differentiableAt_of_mem hθ).hasGradientAt) hSO.mem_polyhedron hSO.isBounded
    hG_meas hℓ_meas hmean hAdapt
  obtain ⟨D_θ0, hD_θ0⟩ := hSO.isBounded.exists_norm_le
  obtain ⟨D_μ0, hD_μ0⟩ := hIS.isBounded.exists_norm_le
  let D_θ : ℝ := max D_θ0 0
  let D_μ : ℝ := max D_μ0 0
  let diam_ℳ : ℝ := 2 * D_μ
  have hdiam_μ (k : ℕ) (ω : Ω) : ‖μ_seq k ω - μStar‖ ≤ diam_ℳ :=
    (norm_sub_le _ _).trans (by
      dsimp only [diam_ℳ, D_μ]
      linarith [(hD_μ0 _ (hμ_mem k ω)).trans (le_max_left D_μ0 0),
        (hD_μ0 _ hIS.mem_polyhedron).trans (le_max_left D_μ0 0)])
  have hdiam_z {w₁ w₂ : EucV (s + m)} (hw₁ : w₁ ∈ J) (hw₂ : w₂ ∈ J) :
      ‖w₁ - w₂‖ ≤ 2 * (D_θ + D_μ) := by
    obtain ⟨hw₁_a, hw₁_b⟩ := mem_jointSet_iff.mp hw₁
    obtain ⟨hw₂_a, hw₂_b⟩ := mem_jointSet_iff.mp hw₂
    rw [← jointVec_jointFst_jointSnd w₁, ← jointVec_jointFst_jointSnd w₂, ← jointVec_sub]
    have h1 : ‖jointFst w₁ - jointFst w₂‖ ≤ 2 * D_θ :=
      (norm_sub_le _ _).trans (by
        linarith [(hD_θ0 _ hw₁_a).trans (le_max_left D_θ0 0),
          (hD_θ0 _ hw₂_a).trans (le_max_left D_θ0 0)])
    have h2 : ‖jointSnd w₁ - jointSnd w₂‖ ≤ 2 * D_μ :=
      (norm_sub_le _ _).trans (by
        linarith [(hD_μ0 _ hw₁_b).trans (le_max_left D_μ0 0),
          (hD_μ0 _ hw₂_b).trans (le_max_left D_μ0 0)])
    have hsq := norm_jointVec_sq (jointFst w₁ - jointFst w₂) (jointSnd w₁ - jointSnd w₂)
    nlinarith [norm_nonneg (jointVec (jointFst w₁ - jointFst w₂) (jointSnd w₁ - jointSnd w₂)),
      norm_nonneg (jointFst w₁ - jointFst w₂), norm_nonneg (jointSnd w₁ - jointSnd w₂),
      le_max_right D_θ0 0, le_max_right D_μ0 0]
  obtain ⟨c₁, hc₁_pos, hc₁_f, hc₁_v⟩ := hReg.strong_convex
  obtain ⟨c₃_raw, hc₃⟩ := hReg.var_grad_theta_lip
  let c₃ : ℝ := max c₃_raw 0
  let ActSet : Set (EucV s) :=
    {θ | (∀ j ∈ activeFinset A b θStar, (A *ᵥ θ.ofLp) j = b j) ∧
      (∀ j ∈ inactiveFinset A b θStar, (A *ᵥ θ.ofLp) j < b j)}
  have hAct_meas : MeasurableSet ActSet := by
    have hrow (j : Fin p) : Measurable (fun θ : EucV s ↦ (A *ᵥ θ.ofLp) j) := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    have h1 : MeasurableSet {θ : EucV s | ∀ j ∈ activeFinset A b θStar, (A *ᵥ θ.ofLp) j = b j} := by
      rw [show {θ : EucV s | ∀ j ∈ activeFinset A b θStar, (A *ᵥ θ.ofLp) j = b j} =
        ⋂ j ∈ activeFinset A b θStar, {θ | (A *ᵥ θ.ofLp) j = b j} by ext; simp]
      exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_eq_fun (hrow j) measurable_const
    have h2 : MeasurableSet
        {θ : EucV s | ∀ j ∈ inactiveFinset A b θStar, (A *ᵥ θ.ofLp) j < b j} := by
      rw [show {θ : EucV s | ∀ j ∈ inactiveFinset A b θStar, (A *ᵥ θ.ofLp) j < b j} =
        ⋂ j ∈ inactiveFinset A b θStar, {θ | (A *ᵥ θ.ofLp) j < b j} by ext; simp]
      exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt (hrow j) measurable_const
    exact h1.inter h2
  let R (n : ℕ) (ω : Ω) := ndaLyapunov z₀ zStar (S_seq n ω) (z_seq n ω)
  let B_proc (n : ℕ) (ω : Ω) :=
    (1 / 2 : ℝ) * (ndaStepSize α γ (n + 1) ^ 2 * (G_M ^ 2 + H_M ^ 2)) +
      diam_ℳ * ndaStepSize α γ (n + 1) *
        (ActSetᶜ.indicator (fun _ ↦ 2 * H_M) (θ_seq n ω) + c₃ * ‖θ_seq n ω - θStar‖ ^ 2)
  let C_proc (n : ℕ) (ω : Ω) := ndaStepSize α γ (n + 1) *
    (⟪gradient f (θ_seq n ω), θ_seq n ω - θStar⟫ +
      ⟪gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq n ω), μ_seq n ω - μStar⟫)
  have hz_sm (n : ℕ) : StronglyMeasurable[ℱ n] (z_seq n) :=
    continuous_jointVec.comp_stronglyMeasurable ((hsm n).1.prodMk (hsm n).2.1)
  have hZ_sm (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (Z_grad k) :=
    continuous_jointVec.comp_stronglyMeasurable ((hsm k).2.2.1.prodMk (hsm k).2.2.2)
  have hS_sm (n : ℕ) : StronglyMeasurable[ℱ n] (S_seq n) := by
    rw [show S_seq n = ∑ k ∈ Finset.range n, ndaStepSize α γ (k + 1) • Z_grad k by
      ext ω; simp [S_seq]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      ((hZ_sm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).const_smul _
  have hR_adp : StronglyAdapted ℱ R := fun n ↦ by
    rw [show R n = fun ω ↦ ⟪S_seq n ω + (z_seq n ω - z₀), zStar - z_seq n ω⟫ +
      (1 / 2 : ℝ) * ‖z_seq n ω - zStar‖ ^ 2 from funext fun ω ↦ ndaLyapunov_apply ..]
    exact (((hS_sm n).add ((hz_sm n).sub stronglyMeasurable_const)).inner
      (stronglyMeasurable_const.sub (hz_sm n))).add
      ((((hz_sm n).sub stronglyMeasurable_const).norm.pow 2).const_mul (1 / 2 : ℝ))
  have hB_adp : StronglyAdapted ℱ B_proc := fun n ↦ by
    have hind : StronglyMeasurable[ℱ n] (fun ω ↦ ActSetᶜ.indicator (fun _ ↦ 2 * H_M) (θ_seq n ω)) :=
      ((stronglyMeasurable_const.indicator hAct_meas.compl).measurable.comp
        (hsm n).1.measurable).stronglyMeasurable
    exact stronglyMeasurable_const.add
      ((hind.add ((((hsm n).1.sub stronglyMeasurable_const).norm.pow 2).const_mul c₃)).const_mul _)
  have hC_adp : StronglyAdapted ℱ C_proc := fun n ↦ by
    have hgf : StronglyMeasurable[ℱ n] (fun ω ↦ gradient f (θ_seq n ω)) :=
      ((TauCeti.measurable_gradient f).comp (hsm n).1.measurable).stronglyMeasurable
    have hgv : StronglyMeasurable[ℱ n]
        (fun ω ↦ gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq n ω)) :=
      ((TauCeti.measurable_gradient (isVarObj A b ℙ₀ G ℓ θStar)).comp
        (hsm n).2.1.measurable).stronglyMeasurable
    exact ((hgf.inner ((hsm n).1.sub stronglyMeasurable_const)).add
      (hgv.inner ((hsm n).2.1.sub stronglyMeasurable_const))).const_mul _
  have hR_pt (n : ℕ) (ω : Ω) : 0 ≤ R n ω := by
    dsimp only [R]; rw [hz_eq n ω]
    exact ndaLyapunov_nonneg hJ_ne hJ_cl hJ_cv z₀ hzStar_mem (S_seq n ω)
  have hZ_int (k : ℕ) : Integrable (Z_grad k) P := by
    refine (((hcG k).1.norm).add ((hcH k).1.norm)).mono'
      ((hZ_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hsq := norm_jointVec_sq (G_seq k ω) (H_seq k ω)
    dsimp only [Z_grad, Pi.add_apply]
    nlinarith [norm_nonneg (jointVec (G_seq k ω) (H_seq k ω)), norm_nonneg (G_seq k ω),
      norm_nonneg (H_seq k ω)]
  have hS_int (n : ℕ) : Integrable (S_seq n) P := by
    change Integrable (fun ω ↦ ∑ k ∈ Finset.range n, (ndaStepSize α γ (k + 1) • Z_grad k) ω) P
    exact integrable_finsetSum _ fun k _ ↦ (hZ_int k).smul _
  have hR_int (n : ℕ) : Integrable (R n) P := by
    let Dz := 2 * (D_θ + D_μ)
    refine (((hS_int n).norm.add (integrable_const Dz)).mul_const Dz |>.add
      (integrable_const ((1 / 2 : ℝ) * Dz ^ 2))).mono'
      ((hR_adp n).mono (ℱ.le n)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hz_m : z_seq n ω ∈ J := jointVec_mem_jointSet_iff.mpr ⟨hθ_mem n ω, hμ_mem n ω⟩
    have h1 : ‖z_seq n ω - z₀‖ ≤ Dz :=
      hdiam_z hz_m (jointVec_mem_jointSet_iff.mpr ⟨hθ₀, hμ₀⟩)
    have h2 : ‖zStar - z_seq n ω‖ ≤ Dz := hdiam_z hzStar_mem hz_m
    rw [Real.norm_of_nonneg (hR_pt n ω)]; dsimp only [R]; rw [ndaLyapunov_apply]
    have hDz_nn : 0 ≤ Dz := by dsimp [Dz]; linarith [le_max_right D_θ0 0, le_max_right D_μ0 0]
    have hin := (real_inner_le_norm (S_seq n ω + (z_seq n ω - z₀)) (zStar - z_seq n ω)).trans
      (mul_le_mul ((norm_add_le _ _).trans (add_le_add le_rfl h1)) h2 (norm_nonneg _)
        (add_nonneg (norm_nonneg _) hDz_nn))
    have hsq : (1 / 2 : ℝ) * ‖z_seq n ω - zStar‖ ^ 2 ≤ (1 / 2 : ℝ) * Dz ^ 2 := by
      rw [norm_sub_rev]; gcongr
    change _ ≤ (‖S_seq n ω‖ + Dz) * Dz + (1 / 2 : ℝ) * Dz ^ 2; linarith
  have hGθS_m : AEStronglyMeasurable (G θStar) ℙ₀ :=
    (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hℓS_m : ∀ μ' ∈ U_ℳ, AEStronglyMeasurable (fun x ↦ ℓ x μ') ℙ₀ := fun _ _ ↦
    (hℓ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hrem (n : ℕ) (ω : Ω) := remark_no_timescale_separation hSO hIS (hθ_mem n ω) (hμ_mem n ω)
    hGθS_m hℓS_m (ndaStepSize_nonneg hα.le γ (n + 1)) (hdiam_μ n ω)
  have hC_lb (n : ℕ) (ω : Ω) :
      ndaStepSize α γ (n + 1) * (c₁ * (‖θ_seq n ω - θStar‖ ^ 2 + ‖μ_seq n ω - μStar‖ ^ 2)) ≤
        C_proc n ω := by
    have h1 := (hc₁_f _ (hθ_mem n ω)).trans (subgradient_le_of_convexOn hSO.convexOn (hθ_mem n ω)
      hSO.mem_polyhedron (hSO.differentiableAt_of_mem (hθ_mem n ω)).hasGradientAt)
    have hV_i (μ' : EucV m) (hμ' : μ' ∈ U_ℳ) :=
      hIS.integrable_isVarLoss hSO.mem_polyhedron hGθS_m hℓS_m hμ'
    obtain ⟨hv_cv, hv_gr⟩ := convexOn_and_hasGradientAt_isVarObj A b G θStar hIS.isOpen_domain
      hIS.isClass hV_i
    have hv_hg := (hv_gr _ (hIS.polyhedron_subset_domain (hμ_mem n ω))).2
    have h2 := (hc₁_v _ (hμ_mem n ω)).trans (subgradient_le_of_convexOn
      (hv_cv.subset hIS.polyhedron_subset_domain (convex_polyhedron C d)) (hμ_mem n ω)
      hIS.mem_polyhedron (hv_hg.gradient ▸ hv_hg))
    exact mul_le_mul_of_nonneg_left (by linarith) (ndaStepSize_nonneg hα.le γ (n + 1))
  have hB_nn (n : ℕ) : 0 ≤ᵐ[P] B_proc n := Eventually.of_forall fun ω ↦ by
    dsimp only [B_proc]
    have hind_nn : 0 ≤ ActSetᶜ.indicator (fun _ ↦ 2 * H_M) (θ_seq n ω) :=
      Set.indicator_nonneg (fun _ _ ↦ mul_nonneg zero_le_two hIS.nonneg_H_M) _
    have hα_nn := ndaStepSize_nonneg hα.le γ (n + 1)
    have hD_nn : 0 ≤ diam_ℳ := by dsimp [diam_ℳ, D_μ]; positivity
    have hc₃_nn : 0 ≤ c₃ := le_max_right c₃_raw 0
    positivity
  have hC_nn (n : ℕ) : 0 ≤ᵐ[P] C_proc n := Eventually.of_forall fun ω ↦ (hrem n ω).1
  have hrec (n : ℕ) :
      P[R (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + 0) * R n ω + B_proc n ω - C_proc n ω := by
    let a₁ := ndaStepSize α γ (n + 1)
    let a₂ := (1 / 2 : ℝ) * a₁ ^ 2
    let I_G (ω : Ω) := ⟪G_seq n ω, θ_seq n ω - θStar⟫
    let I_H (ω : Ω) := ⟪H_seq n ω, μ_seq n ω - μStar⟫
    have hIG_int : Integrable I_G P := by
      refine ((hcG n).1.norm.const_mul (2 * D_θ)).mono'
        ((((hsm n).2.2.1.mono (ℱ.le (n + 1))).inner (((hsm n).1.mono (ℱ.le n)).sub
          stronglyMeasurable_const)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
      have h3 : ‖θ_seq n ω - θStar‖ ≤ 2 * D_θ := (norm_sub_le _ _).trans (by
        linarith [(hD_θ0 _ (hθ_mem n ω)).trans (le_max_left D_θ0 0),
          (hD_θ0 _ hSO.mem_polyhedron).trans (le_max_left D_θ0 0)])
      change ‖I_G ω‖ ≤ (2 * D_θ) * ‖G_seq n ω‖
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hIH_int : Integrable I_H P := by
      refine ((hcH n).1.norm.const_mul diam_ℳ).mono'
        ((((hsm n).2.2.2.mono (ℱ.le (n + 1))).inner (((hsm n).2.1.mono (ℱ.le n)).sub
          stronglyMeasurable_const)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
      change ‖I_H ω‖ ≤ diam_ℳ * ‖H_seq n ω‖
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hdiam_μ n ω) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hpt (ω : Ω) : R (n + 1) ω ≤
        (R n - a₁ • (I_G + I_H) + a₂ • ((fun ω' ↦ ‖G_seq n ω'‖ ^ 2) +
          fun ω' ↦ ‖H_seq n ω'‖ ^ 2)) ω := by
      dsimp only [R, I_G, I_H, a₁, a₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hz_eq (n + 1) ω, hz_eq n ω]
      have hstep := ndaLyapunov_step_le hJ_ne hJ_cl hJ_cv z₀ zStar
        (fun k ↦ ndaStepSize α γ (k + 1)) (fun k ↦ Z_grad k ω) n
      dsimp only at hstep
      have hsub_z : ndaStep J z₀ (S_seq n ω) - zStar =
          jointVec (θ_seq n ω - θStar) (μ_seq n ω - μStar) := by
        rw [← hz_eq n ω]; dsimp only [z_seq, zStar]; rw [← jointVec_sub]
      rw [hsub_z, show Z_grad n ω = jointVec (G_seq n ω) (H_seq n ω) from rfl,
        inner_jointVec, norm_jointVec_sq] at hstep
      linarith
    have hsum_I := hIG_int.add hIH_int
    have hsum_N := (hcG2 n).1.add (hcH2 n).1
    have hce_le := condExp_mono (m := ℱ n) (hR_int (n + 1))
      (((hR_int n).sub (hsum_I.smul a₁)).add (hsum_N.smul a₂)) (Eventually.of_forall hpt)
    have hbil_G := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) (μ := P) (m := ℱ n)
      ((hsm n).1.sub stronglyMeasurable_const) hIG_int (hcG n).1
    have hbil_H := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) (μ := P) (m := ℱ n)
      ((hsm n).2.1.sub stronglyMeasurable_const) hIH_int (hcH n).1
    filter_upwards [hce_le,
      condExp_add ((hR_int n).sub (hsum_I.smul a₁)) (hsum_N.smul a₂) (ℱ n),
      condExp_sub (hR_int n) (hsum_I.smul a₁) (ℱ n),
      (condExp_of_stronglyMeasurable (ℱ.le n) (hR_adp n) (hR_int n)).eventuallyEq,
      condExp_smul a₁ (I_G + I_H) (ℱ n), condExp_add hIG_int hIH_int (ℱ n),
      hbil_G, (hcG n).2, hbil_H, (hcH n).2.2,
      condExp_smul a₂ ((fun ω' ↦ ‖G_seq n ω'‖ ^ 2) + fun ω' ↦ ‖H_seq n ω'‖ ^ 2) (ℱ n),
      condExp_add (hcG2 n).1 (hcH2 n).1 (ℱ n), (hcG2 n).2, (hcH2 n).2]
      with ω hl ha₁ hs₁ hR0 hsm₁ ha_I hbG hgG hbH hgH hsm₂ ha_N hG2 hH2
    change P[I_G | ℱ n] ω = ⟪P[G_seq n | ℱ n] ω, θ_seq n ω - θStar⟫ at hbG
    change P[I_H | ℱ n] ω = ⟪P[H_seq n | ℱ n] ω, μ_seq n ω - μStar⟫ at hbH
    change P[G_seq n | ℱ n] ω = gradient f (θ_seq n ω) at hgG
    change P[H_seq n | ℱ n] ω = gradient (isVarObj A b ℙ₀ G ℓ (θ_seq n ω)) (μ_seq n ω) at hgH
    change P[fun ω' ↦ ‖G_seq n ω'‖ ^ 2 | ℱ n] ω ≤ G_M ^ 2 at hG2
    change P[fun ω' ↦ ‖H_seq n ω'‖ ^ 2 | ℱ n] ω ≤ H_M ^ 2 at hH2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hl ha₁ hs₁ hsm₁ ha_I
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsm₂ ha_N
    rw [ha₁, hs₁, hR0, hsm₁, ha_I, hbG, hgG, hbH, hgH, hsm₂, ha_N] at hl
    have hv_diff : ‖gradient (isVarObj A b ℙ₀ G ℓ (θ_seq n ω)) (μ_seq n ω) -
        gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq n ω)‖ ≤
        ActSetᶜ.indicator (fun _ ↦ 2 * H_M) (θ_seq n ω) + c₃ * ‖θ_seq n ω - θStar‖ ^ 2 := by
      by_cases hact : θ_seq n ω ∈ ActSet
      · rw [Set.indicator_of_notMem (not_notMem.mpr hact), zero_add]
        exact (hc₃ _ (hμ_mem n ω) _ (hθ_mem n ω) hact.1 hact.2).trans
          (mul_le_mul_of_nonneg_right (le_max_left c₃_raw 0) (sq_nonneg _))
      · rw [Set.indicator_of_mem hact]
        have h2H := (norm_gradient_isVarObj_le_of_assumptionIS hIS hG_meas hℓ_meas
          (hθ_mem n ω) (hμ_mem n ω)).2 hSO.mem_polyhedron
        have : 0 ≤ c₃ * ‖θ_seq n ω - θStar‖ ^ 2 := mul_nonneg (le_max_right _ _) (sq_nonneg _)
        linarith
    have hrem2 := (hrem n ω).2
    have hmul_v := mul_le_mul_of_nonneg_left hv_diff
      (mul_nonneg (mul_nonneg zero_le_two (le_max_right D_μ0 0))
        (ndaStepSize_nonneg hα.le γ (n + 1)))
    have ha₂_nn : 0 ≤ a₂ := by dsimp [a₂]; positivity
    have hN_le := mul_le_mul_of_nonneg_left (add_le_add hG2 hH2) ha₂_nn
    dsimp only [B_proc, C_proc, a₁, a₂] at hl hrem2 hmul_v hN_le ⊢
    linarith
  have hrs := robbins_siegmund_ae_tendsto (A := fun _ _ ↦ 0) (B := B_proc) (C := C_proc)
    hR_adp (fun _ ↦ stronglyMeasurable_const) hB_adp hC_adp hR_int
    (fun n ↦ Eventually.of_forall (hR_pt n)) (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    hB_nn hC_nn hrec
  have hB_ae : ∀ᵐ ω ∂P, Summable (fun n ↦ B_proc n ω) := by
    filter_upwards [hb1.1, hb1.2.2.2.2] with ω hsum_θ ⟨N, hN⟩
    have h1 : Summable (fun n ↦
        (1 / 2 : ℝ) * (ndaStepSize α γ (n + 1) ^ 2 * (G_M ^ 2 + H_M ^ 2))) :=
      ((summable_ndaStepSize_succ_sq α hγ₁).mul_right (G_M ^ 2 + H_M ^ 2)).mul_left (1 / 2 : ℝ)
    have h2 : Summable (fun n ↦
        diam_ℳ * ndaStepSize α γ (n + 1) * ActSetᶜ.indicator (fun _ ↦ 2 * H_M) (θ_seq n ω)) := by
      refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
      have hn_ge : N ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
      obtain ⟨ha_eq, hi_eq⟩ := hN n hn_ge
      have hact : θ_seq n ω ∈ ActSet := ⟨fun j hj ↦ mem_activeFinset_iff.mp (ha_eq ▸ hj),
        fun j hj ↦ mem_inactiveFinset_iff.mp (hi_eq ▸ hj)⟩
      rw [Set.indicator_of_notMem (not_notMem.mpr hact), mul_zero]
    have h3 : Summable (fun n ↦ diam_ℳ * ndaStepSize α γ (n + 1) *
        (c₃ * ‖θ_seq n ω - θStar‖ ^ 2)) := by
      refine (hsum_θ.mul_left (diam_ℳ * c₃)).congr fun n ↦ by ring
    exact (h1.add (h2.add h3)).congr fun n ↦ by dsimp only [B_proc]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hrs, hB_ae] with ω hω hB
    exact Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (ndaStepSize_nonneg hα.le γ (n + 1)) (by positivity))
      (fun n ↦ (mul_le_mul_of_nonneg_left (hC_lb n ω) (inv_nonneg.mpr hc₁_pos.le)).trans_eq'
        (by field_simp [hc₁_pos.ne']))
      (((hω summable_zero hB).1).mul_left c₁⁻¹)
  · filter_upwards [hrs, hB_ae] with ω hω hB
    exact (hω summable_zero hB).2

/-- **Lemma B.3 (`arXiv:2504.03560`)**: almost-sure `O(b_{n+1})` quadratic growth bound on the
cumulative deterministic gradient error of the coupled NDA iterates. -/
theorem lemma_gradients_error_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M α γ : ℝ}
    (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ ≤ 1)
    {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) {μ₀ : EucV m} (hμ₀ : μ₀ ∈ polyhedron C d)
    {X_IS X_nom : ℕ → Ω → EucV r}
    (hSO : AssumptionSO A b f θStar)
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hReg : AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ (fun k ↦ ndaStepSize α γ (k + 1)) X_IS X_nom θ₀ μ₀)
      X_IS X_nom) :
    let α_seq := fun k ↦ ndaStepSize α γ (k + 1)
    let θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    ∀ᵐ ω ∂P, ∃ C_bd : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
        jointVec (gradient f (θ_seq k ω) - gradient f θStar)
          (gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
            gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar)‖ ^ 2 ≤
        C_bd * ndaStepClock α γ (n + 1) := by
  dsimp only
  let α_seq : ℕ → ℝ := fun k ↦ ndaStepSize α γ (k + 1)
  set θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  have hθ_mem (k : ℕ) := coupledNDATheta_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hθ₀ k
  have hμ_mem (k : ℕ) := coupledNDAMu_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hμ₀ k
  have hb1 := coupledNDATheta_lemma_as_conv_theta hα hγ₁ hγ₂ hθ₀ hμ₀ hF hIS hReg hSO.convexOn
    (fun θ hθ ↦ (hSO.differentiableAt_of_mem hθ).hasGradientAt) hSO.mem_polyhedron hSO.isBounded
    hG_meas hℓ_meas hmean hAdapt
  have hlyap := coupled_lyapunov_conv_and_summable hα hγ₁ hγ₂ hθ₀ hμ₀ hSO hF hIS hReg
    hG_meas hℓ_meas hmean hAdapt
  obtain ⟨D_θ0, hD_θ0⟩ := hSO.isBounded.exists_norm_le
  let diam_Θ : ℝ := 2 * max D_θ0 0
  have hdiam_θ (k : ℕ) (ω : Ω) : ‖θ_seq k ω - θStar‖ ≤ diam_Θ :=
    (norm_sub_le _ _).trans (by
      dsimp only [diam_Θ]
      linarith [(hD_θ0 _ (hθ_mem k ω)).trans (le_max_left D_θ0 0),
        (hD_θ0 _ hSO.mem_polyhedron).trans (le_max_left D_θ0 0)])
  obtain ⟨c₂_raw, hc₂_f, hc₂_v⟩ := hReg.lipschitz_grad
  obtain ⟨c₃_raw, hc₃⟩ := hReg.var_grad_theta_lip
  let c₂ : ℝ := max c₂_raw 0
  let c₃ : ℝ := max c₃_raw 0
  filter_upwards [hlyap.1, hb1.2.2.2.2] with ω hsum_z ⟨N, hN⟩
  let δ_vec (k : ℕ) : EucV (s + m) :=
    jointVec (gradient f (θ_seq k ω) - gradient f θStar)
      (gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
        gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar)
  have hδ_sum : Summable (fun k ↦ ndaStepSize α γ (k + 1) * ‖δ_vec k‖ ^ 2) := by
    let C_tail : ℝ := c₂ ^ 2 + 2 * (c₃ * diam_Θ) ^ 2 + 2 * c₂ ^ 2
    have htail : Summable (fun k ↦
        ndaStepSize α γ (k + 1) *
          (C_tail * (‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2))) :=
      (hsum_z.mul_left C_tail).congr fun k ↦ by ring
    let fin_part (k : ℕ) : ℝ :=
      if k < N then ndaStepSize α γ (k + 1) * (8 * H_M ^ 2) else 0
    have hfin : Summable fin_part := summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ by
      simp [fin_part, Finset.mem_range.not.mp hk]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (ndaStepSize_nonneg hα.le γ (k + 1)) (sq_nonneg _))
      (fun k ↦ ?_) (htail.add hfin)
    have ha_nn := ndaStepSize_nonneg hα.le γ (k + 1)
    have hf_le : ‖gradient f (θ_seq k ω) - gradient f θStar‖ ^ 2 ≤
        c₂ ^ 2 * ‖θ_seq k ω - θStar‖ ^ 2 := by
      have h1 := (hc₂_f _ (hθ_mem k ω)).trans
        (mul_le_mul_of_nonneg_right (le_max_left c₂_raw 0) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ _)
    have hv2_le : ‖gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq k ω) -
        gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar‖ ^ 2 ≤ c₂ ^ 2 * ‖μ_seq k ω - μStar‖ ^ 2 := by
      have h1 := (hc₂_v _ (hμ_mem k ω)).trans
        (mul_le_mul_of_nonneg_right (le_max_left c₂_raw 0) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ _)
    have hv_split : ‖gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
        gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar‖ ^ 2 ≤
        2 * ‖gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
          gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq k ω)‖ ^ 2 +
        2 * ‖gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq k ω) -
          gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar‖ ^ 2 := by
      set u₁ := gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
        gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq k ω)
      set u₂ := gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq k ω) -
        gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar
      have htri : ‖u₁ + u₂‖ ≤ ‖u₁‖ + ‖u₂‖ := norm_add_le u₁ u₂
      rw [show gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
        gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar = u₁ + u₂ by dsimp [u₁, u₂]; abel]
      nlinarith [norm_nonneg (u₁ + u₂), norm_nonneg u₁, norm_nonneg u₂, sq_nonneg (‖u₁‖ - ‖u₂‖)]
    have hnorm_δ : ‖δ_vec k‖ ^ 2 =
        ‖gradient f (θ_seq k ω) - gradient f θStar‖ ^ 2 +
        ‖gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
          gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar‖ ^ 2 := norm_jointVec_sq _ _
    by_cases hk : k < N
    · have h2H := (norm_gradient_isVarObj_le_of_assumptionIS hIS hG_meas hℓ_meas
        (hθ_mem k ω) (hμ_mem k ω)).2 hSO.mem_polyhedron
      have hv1_le : ‖gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
          gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq k ω)‖ ^ 2 ≤ 4 * H_M ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) h2H 2).trans_eq (by ring)
      have htot : ‖δ_vec k‖ ^ 2 ≤
          C_tail * (‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2) + 8 * H_M ^ 2 := by
        dsimp only [C_tail]; nlinarith [sq_nonneg ‖θ_seq k ω - θStar‖,
          sq_nonneg ‖μ_seq k ω - μStar‖, sq_nonneg (c₃ * diam_Θ), sq_nonneg c₂]
      simpa only [fin_part, hk, ↓reduceIte, mul_add] using mul_le_mul_of_nonneg_left htot ha_nn
    · obtain ⟨ha_eq, hi_eq⟩ := hN k (Nat.le_of_not_lt hk)
      have hv1_raw := (hc₃ _ (hμ_mem k ω) _ (hθ_mem k ω)
        (fun j hj ↦ mem_activeFinset_iff.mp (ha_eq ▸ hj))
        (fun j hj ↦ mem_inactiveFinset_iff.mp (hi_eq ▸ hj))).trans
        (mul_le_mul_of_nonneg_right (le_max_left c₃_raw 0) (sq_nonneg _))
      have hv1_lin : ‖gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
          gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq k ω)‖ ≤
          (c₃ * diam_Θ) * ‖θ_seq k ω - θStar‖ :=
        hv1_raw.trans (by
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hdiam_θ k ω) (le_max_right c₃_raw 0)) (norm_nonneg _))
      have hv1_le := (pow_le_pow_left₀ (norm_nonneg _) hv1_lin 2).trans_eq (mul_pow _ _ _)
      have htot : ‖δ_vec k‖ ^ 2 ≤
          C_tail * (‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2) := by
        dsimp only [C_tail]
        nlinarith [sq_nonneg ‖θ_seq k ω - θStar‖, sq_nonneg ‖μ_seq k ω - μStar‖,
          sq_nonneg (c₃ * diam_Θ), sq_nonneg c₂]
      simpa only [fin_part, hk, ↓reduceIte, add_zero] using mul_le_mul_of_nonneg_left htot ha_nn
  refine ⟨∑' k, ndaStepSize α γ (k + 1) * ‖δ_vec k‖ ^ 2, fun n ↦ ?_⟩
  have ha_nn (k : ℕ) : 0 ≤ ndaStepSize α γ (k + 1) := ndaStepSize_nonneg hα.le γ (k + 1)
  have h1 : ‖∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) • δ_vec k‖ ≤
      ∑ k ∈ Finset.range (n + 1), √(ndaStepSize α γ (k + 1)) *
        (√(ndaStepSize α γ (k + 1)) * ‖δ_vec k‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (ha_nn k), ← mul_assoc, Real.mul_self_sqrt (ha_nn k)]
  have hleft : (∑ k ∈ Finset.range (n + 1), √(ndaStepSize α γ (k + 1)) ^ 2) =
      ndaStepClock α γ (n + 1) := by
    rw [ndaStepClock_def]; exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (ha_nn k)
  have hright : (∑ k ∈ Finset.range (n + 1),
      (√(ndaStepSize α γ (k + 1)) * ‖δ_vec k‖) ^ 2) ≤
      ∑' k, ndaStepSize α γ (k + 1) * ‖δ_vec k‖ ^ 2 := by
    rw [show (∑ k ∈ Finset.range (n + 1), (√(ndaStepSize α γ (k + 1)) * ‖δ_vec k‖) ^ 2) =
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) * ‖δ_vec k‖ ^ 2 from
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (ha_nn k)]]
    exact hδ_sum.sum_le_tsum (Finset.range (n + 1)) fun k _ ↦ mul_nonneg (ha_nn k) (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
    (fun k ↦ √(ndaStepSize α γ (k + 1))) (fun k ↦ √(ndaStepSize α γ (k + 1)) * ‖δ_vec k‖)
  linarith [(pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs, mul_le_mul hleft.le hright
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (ndaStepClock_succ_pos hα γ n).le]

/-- **Theorem 5.2 (`arXiv:2504.03560`)**: under `AssumptionSO`, `IsParametricISFamily`,
`AssumptionIS`, `AssumptionRegI`, and `IsAdaptiveISSampling` with step sizes
`α_n = α / n^γ` (`α > 0`, `1 / 2 < γ ≤ 1`), the coupled single-loop NDA iterates `(θ_n, μ_n)` and
their Cesàro averages `(θ̄_n, μ̄_n)` converge almost surely to `(θ*, μ*)`. -/
theorem thm_as_conv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M α γ : ℝ}
    (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ ≤ 1)
    {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) {μ₀ : EucV m} (hμ₀ : μ₀ ∈ polyhedron C d)
    {X_IS X_nom : ℕ → Ω → EucV r}
    (hSO : AssumptionSO A b f θStar)
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hReg : AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ (fun k ↦ ndaStepSize α γ (k + 1)) X_IS X_nom θ₀ μ₀)
      X_IS X_nom) :
    let α_seq := fun k ↦ ndaStepSize α γ (k + 1)
    let θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ (θ_seq n ω, μ_seq n ω)) atTop (𝓝 (θStar, μStar))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ (ndaAvg (fun k ↦ θ_seq k ω) n, ndaAvg (fun k ↦ μ_seq k ω) n))
        atTop (𝓝 (θStar, μStar))) := by
  dsimp only
  have hlyap := coupled_lyapunov_conv_and_summable hα hγ₁ hγ₂ hθ₀ hμ₀ hSO hF hIS hReg
    hG_meas hℓ_meas hmean hAdapt
  have hnoise := (lemma_noise_convergence hα hγ₁ hγ₂ hθ₀ hμ₀ hF hIS hG_meas hℓ_meas hmean hAdapt).1
  have herr := lemma_gradients_error_bound hα hγ₁ hγ₂ hθ₀ hμ₀ hSO hF hIS hReg hG_meas hℓ_meas
    hmean hAdapt
  let α_seq : ℕ → ℝ := fun k ↦ ndaStepSize α γ (k + 1)
  set θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  have hθ_mem (k : ℕ) := coupledNDATheta_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hθ₀ k
  have hμ_mem (k : ℕ) := coupledNDAMu_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hμ₀ k
  have hopt_θ : ∀ θ ∈ polyhedron A b, 0 ≤ ⟪gradient f θStar, θ - θStar⟫ :=
    (isMinOn_polyhedron_iff_inner_gradient_nonneg hSO.convexOn
      (hSO.differentiableAt_of_mem hSO.mem_polyhedron) hSO.mem_polyhedron).mp hSO.isMinOn
  have hopt_μ := hIS.kkt_optimality_conditions.2.2
  let J := jointSet (polyhedron A b) (polyhedron C d)
  let z₀ := jointVec θ₀ μ₀
  let zStar := jointVec θStar μStar
  have hJ_ne : J.Nonempty := ⟨z₀, jointVec_mem_jointSet_iff.mpr ⟨hθ₀, hμ₀⟩⟩
  have hJ_cl : IsClosed J := by
    rw [show J = jointFst ⁻¹' (polyhedron A b) ∩ jointSnd ⁻¹' (polyhedron C d) by
      ext w; simp [J]]
    exact ((isClosed_polyhedron A b).preimage continuous_jointFst).inter
      ((isClosed_polyhedron C d).preimage continuous_jointSnd)
  have hJ_cv : Convex ℝ J := fun u hu v hv a₁ a₂ ha₁ ha₂ hab ↦ by
    obtain ⟨hu₁, hu₂⟩ := mem_jointSet_iff.mp hu
    obtain ⟨hv₁, hv₂⟩ := mem_jointSet_iff.mp hv
    rw [← jointVec_jointFst_jointSnd u, ← jointVec_jointFst_jointSnd v, ← jointVec_smul,
      ← jointVec_smul, ← jointVec_add]
    exact jointVec_mem_jointSet_iff.mpr
      ⟨(convex_polyhedron A b) hu₁ hv₁ ha₁ ha₂ hab, (convex_polyhedron C d) hu₂ hv₂ ha₁ ha₂ hab⟩
  have hzStar_mem : zStar ∈ J :=
    jointVec_mem_jointSet_iff.mpr ⟨hSO.mem_polyhedron, hIS.mem_polyhedron⟩
  have hmain : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (θ_seq n ω, μ_seq n ω)) atTop (𝓝 (θStar, μStar)) := by
    filter_upwards [hlyap.1, hlyap.2, hnoise, herr] with ω hsum ⟨r₀, _, hR_lim⟩ hM_lim ⟨C_bd, hE_bd⟩
    set G_seq := coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    set H_seq := coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let a (k : ℕ) := ndaStepSize α γ (k + 1)
    let bC (n : ℕ) := ndaStepClock α γ n
    let z (n : ℕ) := jointVec (θ_seq n ω) (μ_seq n ω)
    let S (n : ℕ) := ∑ k ∈ Finset.range n, a k • jointVec (G_seq k ω) (H_seq k ω)
    let R (n : ℕ) := ndaLyapunov z₀ zStar (S n) (z n)
    let M_sum (n : ℕ) := ∑ k ∈ Finset.range (n + 1), a k •
      jointVec (G_seq k ω - gradient f (θ_seq k ω))
        (H_seq k ω - gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω))
    let E_sum (n : ℕ) := ∑ k ∈ Finset.range (n + 1), a k •
      jointVec (gradient f (θ_seq k ω) - gradient f θStar)
        (gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
          gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar)
    let gStar := jointVec (gradient f θStar) (gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar)
    have hb_pos (k : ℕ) : 0 < bC (k + 1) := ndaStepClock_succ_pos hα γ k
    have hz_eq (n : ℕ) : z n = ndaStep J z₀ (S n) := by
      cases n with
      | zero =>
        dsimp only [z, z₀, S, θ_seq, μ_seq]
        rw [Finset.range_zero, Finset.sum_empty, coupledNDATheta_zero, coupledNDAMu_zero,
          ndaStep_zero_of_mem hJ_cl hJ_cv (jointVec_mem_jointSet_iff.mpr ⟨hθ₀, hμ₀⟩)]
      | succ k => exact jointVec_coupledNDA_succ A b C d G ℓ α_seq X_IS X_nom hθ₀ hμ₀ k ω
    have hS_split (n : ℕ) : S (n + 1) = M_sum n + E_sum n + bC (n + 1) • gStar := by
      dsimp only [S, M_sum, E_sum, bC, gStar]; rw [ndaStepClock_def, Finset.sum_smul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smul_add, ← smul_add, ← jointVec_add, ← jointVec_add]
      congr 2 <;> abel
    have hsum_z : Summable (fun k ↦ (a k / bC (k + 1)) * (bC (k + 1) * ‖z k - zStar‖ ^ 2)) := by
      refine hsum.congr fun k ↦ ?_
      dsimp only [a, bC, z, zStar]
      rw [← mul_assoc, div_mul_cancel₀ _ (hb_pos k).ne', ← jointVec_sub, norm_jointVec_sq]
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_zero_of_summable_mul
      (fun k ↦ div_nonneg (ndaStepSize_nonneg hα.le γ (k + 1)) (hb_pos k).le)
      (not_summable_ndaStepSize_div_ndaStepClock hα (by linarith) hγ₂)
      (fun k ↦ mul_nonneg (hb_pos k).le (sq_nonneg _)) hsum_z
    let idx (i : ℕ) := φ (i + 1)
    let prev (i : ℕ) := φ (i + 1) - 1
    have hφ_ge (i : ℕ) : i + 1 ≤ φ (i + 1) := hφ_mono.id_le (i + 1)
    have hkm (i : ℕ) : prev i + 1 = idx i := by dsimp only [prev, idx]; have := hφ_ge i; omega
    have hm_top : Tendsto idx atTop atTop := hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
    have hk_top : Tendsto prev atTop atTop :=
      tendsto_atTop_mono (fun i ↦ by dsimp [prev]; have := hφ_ge i; omega) tendsto_id
    have hm_sq : Tendsto (fun i ↦ bC (idx i) * ‖z (idx i) - zStar‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun i ↦ mul_nonneg (by rw [← hkm i]; exact (hb_pos (prev i)).le) (sq_nonneg _))
        (fun i ↦ mul_le_mul_of_nonneg_right
          ((ndaStepClock_strictMono hα γ).monotone (Nat.le_succ _)) (sq_nonneg _))
        (hφ_lim.comp (tendsto_add_atTop_nat 1))
    have h_sc_norm : Tendsto (fun i ↦ √(bC (idx i)) * ‖z (idx i) - zStar‖) atTop (𝓝 0) := by
      have hsq := (Real.continuous_sqrt.tendsto 0).comp hm_sq; rw [Real.sqrt_zero] at hsq
      refine hsq.congr fun i ↦ ?_; dsimp only [Function.comp_def]
      rw [Real.sqrt_mul (by rw [← hkm i]; exact (hb_pos (prev i)).le),
        Real.sqrt_sq (norm_nonneg _)]
    have h_norm : Tendsto (fun i ↦ ‖z (idx i) - zStar‖) atTop (𝓝 0) := by
      have hsc_pos : 0 < √(bC 1) := Real.sqrt_pos.mpr (hb_pos 0)
      refine squeeze_zero (g := fun i ↦ (√(bC 1))⁻¹ * (√(bC (idx i)) * ‖z (idx i) - zStar‖))
        (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
        (by simpa only [mul_zero] using h_sc_norm.const_mul (√(bC 1))⁻¹)
      have h1m : √(bC 1) ≤ √(bC (idx i)) :=
        Real.sqrt_le_sqrt ((ndaStepClock_strictMono hα γ).monotone (by have := hkm i; omega))
      rw [← mul_assoc, inv_mul_eq_div]
      exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hsc_pos).mpr h1m)
    let C_nn : ℝ := max C_bd 0
    let U (i : ℕ) : ℝ :=
      ‖(√(bC (prev i + 1)))⁻¹ • M_sum (prev i)‖ * (√(bC (idx i)) * ‖z (idx i) - zStar‖) +
        √C_nn * (√(bC (idx i)) * ‖z (idx i) - zStar‖) +
        (‖z (idx i) - zStar‖ + ‖zStar - z₀‖) * ‖z (idx i) - zStar‖ +
        (1 / 2 : ℝ) * ‖z (idx i) - zStar‖ ^ 2
    have hU_lim : Tendsto U atTop (𝓝 0) := by
      simpa only [U, Function.comp_def, norm_zero, zero_mul, mul_zero, zero_add, add_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (((((hM_lim.comp hk_top).norm.mul h_sc_norm).add
          ((tendsto_const_nhds (x := √C_nn)).mul h_sc_norm)).add
          ((h_norm.add (tendsto_const_nhds (x := ‖zStar - z₀‖))).mul h_norm)).add
          ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (h_norm.pow 2)))
    have hR_sub : Tendsto (fun i ↦ R (idx i)) atTop (𝓝 0) := by
      refine squeeze_zero (fun i ↦ ?_) (fun i ↦ ?_) hU_lim
      · dsimp only [R]; rw [hz_eq (idx i)]
        exact ndaLyapunov_nonneg hJ_ne hJ_cl hJ_cv z₀ hzStar_mem (S (idx i))
      · have hsq_pos : 0 < √(bC (prev i + 1)) := Real.sqrt_pos.mpr (hb_pos (prev i))
        have hM_bd : ⟪M_sum (prev i), zStar - z (idx i)⟫ ≤
            ‖(√(bC (prev i + 1)))⁻¹ • M_sum (prev i)‖ *
              (√(bC (idx i)) * ‖z (idx i) - zStar‖) := by
          conv_lhs => rw [← smul_inv_smul₀ hsq_pos.ne' (M_sum (prev i)), real_inner_smul_left]
          refine (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hsq_pos.le).trans_eq ?_
          rw [hkm i, norm_sub_rev]; ring
        have hE_bd' : ⟪E_sum (prev i), zStar - z (idx i)⟫ ≤
            √C_nn * (√(bC (idx i)) * ‖z (idx i) - zStar‖) := by
          have h2 := Real.sqrt_le_sqrt ((hE_bd (prev i)).trans
            (mul_le_mul_of_nonneg_right (le_max_left C_bd 0) (hb_pos (prev i)).le))
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (le_max_right C_bd 0),
            show ndaStepClock α γ (prev i + 1) = bC (idx i) by rw [← hkm i]] at h2
          exact (real_inner_le_norm _ _).trans (by
            rw [norm_sub_rev]
            exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (by ring))
        have hG_bd : ⟪bC (idx i) • gStar, zStar - z (idx i)⟫ ≤ 0 := by
          rw [real_inner_smul_left, show zStar - z (idx i) = -(z (idx i) - zStar) by abel,
            inner_neg_right]
          have hopt_z : 0 ≤ ⟪gStar, z (idx i) - zStar⟫ := by
            dsimp only [gStar, z, zStar]; rw [← jointVec_sub, inner_jointVec]
            exact add_nonneg (hopt_θ _ (hθ_mem (idx i) ω)) (hopt_μ _ (hμ_mem (idx i) ω))
          nlinarith [(by rw [← hkm i]; exact (hb_pos (prev i)).le : 0 ≤ bC (idx i))]
        have hth_bd : ⟪z (idx i) - z₀, zStar - z (idx i)⟫ ≤
            (‖z (idx i) - zStar‖ + ‖zStar - z₀‖) * ‖z (idx i) - zStar‖ := by
          have htri : ‖z (idx i) - z₀‖ ≤ ‖z (idx i) - zStar‖ + ‖zStar - z₀‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (z (idx i) - zStar) (zStar - z₀)
          exact (real_inner_le_norm _ _).trans (by
            rw [norm_sub_rev zStar (z (idx i))]
            exact mul_le_mul_of_nonneg_right htri (norm_nonneg _))
        dsimp only [R, U]; rw [ndaLyapunov_apply]
        conv_lhs => rw [← hkm i, hS_split (prev i), hkm i]
        rw [inner_add_left, inner_add_left, inner_add_left]; linarith
    rw [tendsto_nhds_unique (hR_lim.comp hm_top) hR_sub] at hR_lim
    have hnorm_sq_lim : Tendsto (fun n ↦ ‖z n - zStar‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (g := fun n ↦ 2 * R n) (fun _ ↦ sq_nonneg _) (fun n ↦ by
        have hle := half_norm_sub_sq_le_ndaLyapunov hJ_ne hJ_cl hJ_cv z₀ hzStar_mem (S n)
        rw [← hz_eq n] at hle; change (1 / 2 : ℝ) * ‖z n - zStar‖ ^ 2 ≤ R n at hle; linarith)
        (by simpa only [mul_zero] using hR_lim.const_mul 2)
    have hz_lim : Tendsto z atTop (𝓝 zStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
    have hfst : Tendsto (fun n ↦ θ_seq n ω) atTop (𝓝 θStar) := by
      simpa [Function.comp_def, z, zStar] using (continuous_jointFst.tendsto zStar).comp hz_lim
    have hsnd : Tendsto (fun n ↦ μ_seq n ω) atTop (𝓝 μStar) := by
      simpa [Function.comp_def, z, zStar] using (continuous_jointSnd.tendsto zStar).comp hz_lim
    exact hfst.prodMk_nhds hsnd
  refine ⟨hmain, hmain.mono fun ω hω ↦ ?_⟩
  exact (tendsto_ndaAvg (continuous_fst.tendsto _ |>.comp hω)).prodMk_nhds
    (tendsto_ndaAvg (continuous_snd.tendsto _ |>.comp hω))

end Papers.arxiv_2504_03560
