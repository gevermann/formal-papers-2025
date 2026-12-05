module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.ChartLaplace
public import Papers.arxiv_2509_23357.TubularProjectorDeriv

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2509_23357.SteinScore
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Probability.Density

/-!
# Explicit Local Score Projection and Covariance Jacobian (Appendix E.2 Theorem 17)

Formalizes the explicit-constant version of Appendix E.2 Theorem 17
(`thm:projectionScoreJacobian`) of `arXiv:2509.23357v2` for all intrinsic dimensions
$0 \le k \le d$, inside `namespace Papers.«arxiv-2509.23357»` under standard Lean axioms.

## Main declarations

- `localScoreProjectionJacobian_at`, `localScoreProjectionJacobian_explicit`: fixed-scale and
  explicit-constant local bounds for $\|\mathbb{E}\nu_{x,\sigma} - p\|$ and
  $\|\sigma^{-2}\mathrm{Cov}(\nu_{x,\sigma}) - P_0\|$, recording the repaired
  $(M \times M) \setminus (U \times U)$ cross-term decay $e^{-\delta/(2\sigma^2)}$ (in place of
  the source's $e^{-\delta/\sigma^2}$) and the corrected placement of $\|P_0\|$.

## Source correspondence

- Appendix E.2 (`thm:projectionScoreJacobian`, lines 1663–1866 of
  `iclr2026_conference_camera.tex` in `arXiv:2509.23357v2`).
-/

public section

namespace Papers.arxiv_2509_23357

open Asymptotics Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace Topology

noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev E2 (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-! ### 1. Private Helpers for Exponential Tails, Integrability, and Chart Products -/

private lemma abs_coord_sub_le {d : ℕ} (y x : E d) (l : Fin d) : |y l - x l| ≤ ‖y - x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) l

private lemma toEuclideanCLM_inner_basis {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (j l : Fin d) :
    ⟪EuclideanSpace.single j (1 : ℝ),
      Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single l 1)⟫ = M j l := by
  rw [PiLp.inner_apply]
  simp [EuclideanSpace.single, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]

private lemma kernel_le_one {d : ℕ} {σ : ℝ} (x y : E d) :
    Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

private lemma norm_innerSL_eq {d : ℕ} (v : E d) : ‖innerSL ℝ v‖ = ‖v‖ := by
  have h : innerSL ℝ v = (InnerProductSpace.toDual ℝ (E d) v : E d →L[ℝ] ℝ) :=
    ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply]
  rw [h, LinearIsometryEquiv.norm_map]

private lemma integrable_kernel_exp {d : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ]
    (x : E d) (σ : ℝ) :
    Integrable (fun y : E d ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) μ :=
  Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact kernel_le_one x y)

private lemma integrable_kernel_coord {d : ℕ} {μ : Measure (E d)} {x : E d}
    (hμ1 : Integrable (fun y ↦ ‖y - x‖) μ) (σ : ℝ) (l : Fin d) :
    Integrable (fun y : E d ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y l - x l)) μ := by
  refine hμ1.mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (kernel_le_one x y)).trans (abs_coord_sub_le y x l)

private lemma integrable_kernel_coord_mul {d : ℕ} {μ : Measure (E d)} {x : E d}
    (hμ2 : Integrable (fun y ↦ ‖y - x‖ ^ 2) μ) (σ : ℝ) (j l : Fin d) :
    Integrable (fun y : E d ↦
      Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * ((y j - x j) * (y l - x l))) μ := by
  refine hμ2.mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (kernel_le_one x y)).trans
    ((mul_le_mul (abs_coord_sub_le y x j) (abs_coord_sub_le y x l)
      (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm)

private lemma integral_split_set {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {M U : Set E}
    (hUM : U ⊆ M) (hM_meas : MeasurableSet M) (hU_meas : MeasurableSet U) (hμ_M : μ.restrict M = μ)
    {g : E → F} (hg : Integrable g μ) :
    ∫ y, g y ∂μ = (∫ y in U, g y ∂μ) + ∫ y in M \ U, g y ∂μ := by
  calc ∫ y, g y ∂μ = ∫ y in M, g y ∂μ := by nth_rw 1 [← hμ_M]
    _ = ∫ y in U ∪ (M \ U), g y ∂μ := by rw [Set.union_sdiff_cancel hUM]
    _ = (∫ y in U, g y ∂μ) + ∫ y in M \ U, g y ∂μ :=
        setIntegral_union disjoint_sdiff_self_right (hM_meas.diff hU_meas)
          hg.integrableOn hg.integrableOn

private lemma chart_prod_integral_barF2_eq {d k : ℕ}
    {U : Set (E d)} {μ : Measure (E d)} [SFinite μ] {V : Set (E k)} (hV_open : IsOpen V)
    {ψ : E k → E d} (hψ_diff : ∀ z ∈ V, DifferentiableAt ℝ ψ z) (hψ_inj : InjOn ψ V)
    (hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z)) (hU_eq : U = ψ '' V)
    {ρ : E d → ℝ}
    (hμ_U : μ.restrict U = (manifoldVolume k U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)))
    (hρ_nn : ∀ y ∈ U, 0 ≤ ρ y) (hρ_cont : ContinuousOn ρ U)
    {x : E d} {σ : ℝ}
    (hint_exp : Integrable (fun y : E d ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) μ)
    (hint_exp_jl : ∀ j l : Fin d, Integrable (fun y : E d ↦
      Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * ((y j - x j) * (y l - x l))) μ)
    (hint_exp_c : ∀ l : Fin d, Integrable (fun y : E d ↦
      Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y l - x l)) μ)
    (j l : Fin d) :
    let h : E k → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    let lam := localPullbackDensity ψ ρ
    let Gjl : E d × E d → ℝ := fun q ↦
      Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) *
        ((q.1 j - x j) * (q.1 l - x l) - (q.1 j - x j) * (q.2 l - x l))
    ∫ q in U ×ˢ U, Gjl q ∂(μ.prod μ) =
      ∫ z in V ×ˢ V, barF2 ψ lam x j l z * Real.exp (-(h z.1 + h z.2) / σ ^ 2) ∂volume := by
  intro h lam Gjl
  have hexp_h : ∀ z : E k, Real.exp (-‖x - ψ z‖ ^ 2 / (2 * σ ^ 2)) = Real.exp (-h z / σ ^ 2) :=
    fun z ↦ by dsimp only [h]; congr 1; ring
  have hcov := fun {g : E d → ℝ} ↦ integrableOn_and_integral_chart hV_open hψ_diff hψ_inj hψ_imm
    hU_eq hμ_U hρ_nn hρ_cont g
  have hpw1 : Gjl = fun q ↦
      (Real.exp (-‖x - q.1‖ ^ 2 / (2 * σ ^ 2)) * ((q.1 j - x j) * (q.1 l - x l))) *
        Real.exp (-‖x - q.2‖ ^ 2 / (2 * σ ^ 2)) -
      (Real.exp (-‖x - q.1‖ ^ 2 / (2 * σ ^ 2)) * (q.1 j - x j)) *
        (Real.exp (-‖x - q.2‖ ^ 2 / (2 * σ ^ 2)) * (q.2 l - x l)) := by
    ext q; dsimp only [Gjl]; rw [neg_add, add_div, Real.exp_add]; ring
  have hpw2 : (fun z : E2 k ↦ barF2 ψ lam x j l z * Real.exp (-(h z.1 + h z.2) / σ ^ 2)) =
      fun z ↦ (lam z.1 * Real.exp (-h z.1 / σ ^ 2) * ((ψ z.1 j - x j) * (ψ z.1 l - x l))) *
        (lam z.2 * Real.exp (-h z.2 / σ ^ 2)) -
      (lam z.1 * Real.exp (-h z.1 / σ ^ 2) * (ψ z.1 j - x j)) *
        (lam z.2 * Real.exp (-h z.2 / σ ^ 2) * (ψ z.2 l - x l)) := by
    ext z; rw [barF2_def, neg_add, add_div, Real.exp_add]; ring
  have hVa1 : IntegrableOn (fun z : E k ↦
      lam z * Real.exp (-h z / σ ^ 2) * ((ψ z j - x j) * (ψ z l - x l))) V volume :=
    ((hcov.1.mp (hint_exp_jl j l).integrableOn).congr_fun
      (fun z _ ↦ by dsimp only; rw [smul_eq_mul, hexp_h]; ring) hV_open.measurableSet)
  have hVb1 : IntegrableOn (fun z : E k ↦ lam z * Real.exp (-h z / σ ^ 2)) V volume :=
    ((hcov.1.mp hint_exp.integrableOn).congr_fun
      (fun z _ ↦ by dsimp only; rw [smul_eq_mul, hexp_h]) hV_open.measurableSet)
  have hVaj : IntegrableOn (fun z : E k ↦ lam z * Real.exp (-h z / σ ^ 2) * (ψ z j - x j))
      V volume :=
    ((hcov.1.mp (hint_exp_c j).integrableOn).congr_fun
      (fun z _ ↦ by dsimp only; rw [smul_eq_mul, hexp_h]; ring) hV_open.measurableSet)
  have hVbl : IntegrableOn (fun z : E k ↦ lam z * Real.exp (-h z / σ ^ 2) * (ψ z l - x l))
      V volume :=
    ((hcov.1.mp (hint_exp_c l).integrableOn).congr_fun
      (fun z _ ↦ by dsimp only; rw [smul_eq_mul, hexp_h]; ring) hV_open.measurableSet)
  have hUp1 : IntegrableOn (fun q : E d × E d ↦
      (Real.exp (-‖x - q.1‖ ^ 2 / (2 * σ ^ 2)) * ((q.1 j - x j) * (q.1 l - x l))) *
        Real.exp (-‖x - q.2‖ ^ 2 / (2 * σ ^ 2))) (U ×ˢ U) (μ.prod μ) :=
    ((hint_exp_jl j l).mul_prod hint_exp).integrableOn
  have hUp2 : IntegrableOn (fun q : E d × E d ↦
      (Real.exp (-‖x - q.1‖ ^ 2 / (2 * σ ^ 2)) * (q.1 j - x j)) *
        (Real.exp (-‖x - q.2‖ ^ 2 / (2 * σ ^ 2)) * (q.2 l - x l))) (U ×ˢ U) (μ.prod μ) :=
    ((hint_exp_c j).mul_prod (hint_exp_c l)).integrableOn
  rw [hpw1, integral_sub hUp1 hUp2]
  rw [setIntegral_prod_mul (f := fun y : E d ↦
      Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * ((y j - x j) * (y l - x l)))
    (g := fun y : E d ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))),
    setIntegral_prod_mul (f := fun y : E d ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y j - x j))
    (g := fun y : E d ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y l - x l))]
  rw [(hcov (g := fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) *
      ((y j - x j) * (y l - x l)))).2,
    (hcov (g := fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)))).2,
    (hcov (g := fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y j - x j))).2,
    (hcov (g := fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y l - x l))).2]
  simp only [smul_eq_mul, hexp_h]
  have hs1 : (∫ z in V, lam z * (Real.exp (-h z / σ ^ 2) * ((ψ z j - x j) * (ψ z l - x l)))) =
      ∫ z in V, lam z * Real.exp (-h z / σ ^ 2) * ((ψ z j - x j) * (ψ z l - x l)) :=
    setIntegral_congr_fun hV_open.measurableSet fun _ _ ↦ by ring
  have hs2 : (∫ z in V, lam z * (Real.exp (-h z / σ ^ 2) * (ψ z j - x j))) =
      ∫ z in V, lam z * Real.exp (-h z / σ ^ 2) * (ψ z j - x j) :=
    setIntegral_congr_fun hV_open.measurableSet fun _ _ ↦ by ring
  have hs3 : (∫ z in V, lam z * (Real.exp (-h z / σ ^ 2) * (ψ z l - x l))) =
      ∫ z in V, lam z * Real.exp (-h z / σ ^ 2) * (ψ z l - x l) :=
    setIntegral_congr_fun hV_open.measurableSet fun _ _ ↦ by ring
  have hVp1 : IntegrableOn (fun z : E2 k ↦
      (lam z.1 * Real.exp (-h z.1 / σ ^ 2) * ((ψ z.1 j - x j) * (ψ z.1 l - x l))) *
        (lam z.2 * Real.exp (-h z.2 / σ ^ 2))) (V ×ˢ V) (volume.prod volume) := by
    change Integrable _ ((volume.prod volume).restrict (V ×ˢ V))
    rw [← Measure.prod_restrict]; exact hVa1.mul_prod hVb1
  have hVp2 : IntegrableOn (fun z : E2 k ↦
      (lam z.1 * Real.exp (-h z.1 / σ ^ 2) * (ψ z.1 j - x j)) *
        (lam z.2 * Real.exp (-h z.2 / σ ^ 2) * (ψ z.2 l - x l)))
      (V ×ˢ V) (volume.prod volume) := by
    change Integrable _ ((volume.prod volume).restrict (V ×ˢ V))
    rw [← Measure.prod_restrict]; exact hVaj.mul_prod hVbl
  rw [hs1, hs2, hs3, hpw2, Measure.volume_eq_prod, integral_sub hVp1 hVp2,
    setIntegral_prod_mul (f := fun z : E k ↦
      lam z * Real.exp (-h z / σ ^ 2) * ((ψ z j - x j) * (ψ z l - x l)))
      (g := fun z : E k ↦ lam z * Real.exp (-h z / σ ^ 2)),
    setIntegral_prod_mul (f := fun z : E k ↦ lam z * Real.exp (-h z / σ ^ 2) * (ψ z j - x j))
      (g := fun z : E k ↦ lam z * Real.exp (-h z / σ ^ 2) * (ψ z l - x l))]

/-! ### 2. Factored Local Denominator, Mean, and Covariance Helpers -/

private lemma local_denom_split {d k : ℕ}
    {M U : Set (E d)} (hUM : U ⊆ M) (hM_meas : MeasurableSet M) (hU_meas : MeasurableSet U)
    {μ : Measure (E d)} [IsProbabilityMeasure μ] (hμ_supp : μ Mᶜ = 0)
    {V : Set (E k)} (hV_open : IsOpen V) {r : ℝ} (hr : 0 < r) (hball_sub : Metric.ball 0 r ⊆ V)
    {ψ : E k → E d} (hψ_diff : ∀ z ∈ V, DifferentiableAt ℝ ψ z) (hψ_inj : InjOn ψ V)
    (hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z)) (hU_eq : U = ψ '' V)
    {ρ : E d → ℝ}
    (hμ_U : μ.restrict U = (manifoldVolume k U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)))
    (hρ_nn : ∀ y ∈ U, 0 ≤ ρ y) (hρ_cont : ContinuousOn ρ U)
    {x : E d} {δ : ℝ} (hδ : ∀ y ∈ M \ U, δ ≤ ‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2)
    {η C c Δ lamMin : ℝ} (hη : 0 < η) (hηr : η ≤ r) (hC : 0 < C) (hc : 0 < c) (hΔ : 0 < Δ)
    (hlamMin : 0 < lamMin)
    (hlam_eig : ∀ w : E k, lamMin * ‖w‖ ^ 2 ≤
      ⟪w, (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).toEuclideanLin w⟫)
    (hquad : ∀ z ∈ Metric.ball (0 : E k) η,
      c * ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : E k) η,
      Δ ≤ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2)
    (hrem_h : ∀ z ∈ Metric.ball (0 : E k) η,
      |laplaceSecondRemainder (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) z| ≤ C * ‖z‖ ^ 3)
    (hrem_f0 : ∀ z ∈ Metric.ball (0 : E k) η,
      |laplaceFirstRemainder (localPullbackDensity ψ ρ) z| ≤ C * ‖z‖)
    (hh_cd3 : ContDiffOn ℝ 3 (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) V)
    (hgrad_h : ∇ (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0 = 0)
    (hlam_cd : ContDiffOn ℝ 2 (localPullbackDensity ψ ρ) V)
    (hlam0_pos : 0 < localPullbackDensity ψ ρ 0)
    (hf0_int : IntegrableOn (localPullbackDensity ψ ρ) V volume)
    {σ : ℝ} (hσ1 : σ ∈ Ioo 0 (laplaceSigmaBar η C)) :
    let h : E k → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    let SigmaM := hessianMatrix h 0
    let lam := localPullbackDensity ψ ρ
    let Zk := gaussianNormConst k σ
    let Zd := gaussianNormConst d σ
    let J := Real.exp (h 0 / σ ^ 2) * Real.sqrt SigmaM.det
    let S₀ := Zk⁻¹ * ∫ z in V, lam z * Real.exp (-h z / σ ^ 2)
    let Dnorm := (J / Zk) * (Zd * blurredDensity μ σ x)
    let T₀ := (Dnorm - lam 0) / lam 0
    S₀ = Zk⁻¹ * ∫ y in U, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ ∧
      |J * S₀ - lam 0| ≤
        laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0) (∫ z in V, ‖lam z‖) σ ∧
      Dnorm = lam 0 * (1 + T₀) ∧
      |T₀| ≤ (laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0) (∫ z in V, ‖lam z‖) σ +
        localUpsilon σ SigmaM δ) / lam 0 ∧
      (blurredDensity μ σ x)⁻¹ * Zd⁻¹ = (J / Zk) * Dnorm⁻¹ := by
  intro h SigmaM lam Zk Zd J S₀ Dnorm T₀
  have hσbar := mem_Ioo_laplaceSigmaBar hη hC hσ1
  have hσ_pos : 0 < σ := hσ1.1
  have hZk_pos : 0 < Zk := gaussianNormConst_pos k hσ_pos.ne'
  have hZd_pos : 0 < Zd := gaussianNormConst_pos d hσ_pos.ne'
  have hSbar_pd : SigmaM.PosDef :=
    (posDef_hessianMatrix_of_quadraticGrowth
      ((hh_cd3.of_le (by norm_num)).contDiffAt (hV_open.mem_nhds (hball_sub (mem_ball_self hr))))
      hgrad_h hη hC.le hc hrem_h hquad).2
  have hJ_pos : 0 < J := mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hSbar_pd.det_pos)
  have hμ_M : μ.restrict M = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_supp)
  have hint_exp := integrable_kernel_exp (μ := μ) x σ
  have hexp_h : ∀ z : E k, Real.exp (-‖x - ψ z‖ ^ 2 / (2 * σ ^ 2)) = Real.exp (-h z / σ ^ 2) :=
    fun z ↦ by dsimp only [h]; congr 1; ring
  have hcov := integrableOn_and_integral_chart hV_open hψ_diff hψ_inj hψ_imm hU_eq hμ_U
    hρ_nn hρ_cont (fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)))
  have hS0_chart : S₀ = Zk⁻¹ * ∫ y in U, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ := by
    dsimp only [S₀]; congr 1; simpa [lam, smul_eq_mul, hexp_h] using hcov.2.symm
  let R₀ : ℝ := Zk⁻¹ * ∫ y in M \ U, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ
  have hR0_bound : 0 ≤ (J / Zk) * R₀ * Zk ∧ (J / Zk) * R₀ * Zk ≤ localUpsilon σ SigmaM δ := by
    have hgap : ∀ y ∈ M \ U, J * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ≤
        Real.sqrt SigmaM.det * Real.exp (-δ / (2 * σ ^ 2)) := fun y hy ↦ by
      have hg : h 0 / σ ^ 2 + (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ≤ -δ / (2 * σ ^ 2) := by
        rw [show h 0 / σ ^ 2 + -‖x - y‖ ^ 2 / (2 * σ ^ 2) =
            -(‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2) / (2 * σ ^ 2) by simp only [h]; ring]
        exact div_le_div_of_nonneg_right (neg_le_neg (hδ y hy)) (by positivity)
      calc J * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))
          = Real.sqrt SigmaM.det *
              (Real.exp (h 0 / σ ^ 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) := by
            dsimp only [J]; ring
        _ ≤ Real.sqrt SigmaM.det * Real.exp (-δ / (2 * σ ^ 2)) := by
            rw [← Real.exp_add]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hg) (Real.sqrt_nonneg _)
    have hpull : (J / Zk) * R₀ * Zk =
        Zk⁻¹ * ∫ y in M \ U, J * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ := by
      dsimp only [R₀]; rw [integral_const_mul]; field_simp [hZk_pos.ne']
    have hle1 : ∫ y in M \ U, J * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ ≤
        Real.sqrt SigmaM.det * Real.exp (-δ / (2 * σ ^ 2)) := by
      calc ∫ y in M \ U, J * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ
          ≤ ∫ _ in M \ U, Real.sqrt SigmaM.det * Real.exp (-δ / (2 * σ ^ 2)) ∂μ :=
            setIntegral_mono_on (hint_exp.integrableOn.const_mul J)
              (integrableOn_const (measure_ne_top μ _)) (hM_meas.diff hU_meas) hgap
        _ = (Real.sqrt SigmaM.det * Real.exp (-δ / (2 * σ ^ 2))) * μ.real (M \ U) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (Real.sqrt SigmaM.det * Real.exp (-δ / (2 * σ ^ 2))) * 1 :=
            mul_le_mul_of_nonneg_left (by simp) (by positivity)
        _ = Real.sqrt SigmaM.det * Real.exp (-δ / (2 * σ ^ 2)) := mul_one _
    refine ⟨by dsimp only [R₀]; positivity, ?_⟩
    rw [hpull, localUpsilon_def, mul_comm Zk⁻¹]
    calc (∫ y in M \ U, J * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ) * Zk⁻¹
        ≤ (Real.sqrt SigmaM.det * Real.exp (-δ / (2 * σ ^ 2))) * Zk⁻¹ :=
          mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr hZk_pos.le)
      _ = (Real.sqrt SigmaM.det / Zk) * Real.exp (-δ / (2 * σ ^ 2)) := by ring
  have hD_split : Dnorm = J * S₀ + (J / Zk) * R₀ * Zk := by
    dsimp only [Dnorm]; rw [blurredDensity_def]; simp_rw [gaussianKernel_def, integral_const_mul]
    rw [mul_inv_cancel_left₀ hZd_pos.ne',
      integral_split_set hUM hM_meas hU_meas hμ_M hint_exp, mul_add]
    congr 1
    · rw [hS0_chart, div_eq_mul_inv, mul_assoc]
    · dsimp only [R₀]; field_simp [hZk_pos.ne']
  have hlap0 : |J * S₀ - lam 0| ≤
      laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0) (∫ z in V, ‖lam z‖) σ := by
    have h1 := laplaceFirstOrder_nonasymptotic hV_open hr hball_sub hh_cd3
      (hlam_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) hf0_int hgrad_h hη hηr hC hc hΔ hlamMin
      hlam_eig hrem_f0 hrem_h hquad hsep hσbar.1 hσbar.2.1 hσbar.2.2
    have hJS : J * S₀ = Real.exp (h 0 / σ ^ 2) *
        (Real.sqrt SigmaM.det / gaussianNormConst k σ) *
        (∫ z in V, lam z * Real.exp (-h z / σ ^ 2)) := by dsimp only [J, S₀, Zk]; ring
    rwa [hJS]
  have hD_eq : Dnorm = lam 0 * (1 + T₀) := by
    dsimp only [T₀]; rw [mul_add, mul_one, mul_div_cancel₀ _ hlam0_pos.ne']; ring
  have hT0_le : |T₀| ≤
      (laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0) (∫ z in V, ‖lam z‖) σ +
        localUpsilon σ SigmaM δ) / lam 0 := by
    dsimp only [T₀]; rw [abs_div, abs_of_pos hlam0_pos, hD_split]
    have htri : |J * S₀ + (J / Zk) * R₀ * Zk - lam 0| ≤
        |J * S₀ - lam 0| + |(J / Zk) * R₀ * Zk| := by
      rw [show J * S₀ + (J / Zk) * R₀ * Zk - lam 0 = (J * S₀ - lam 0) + (J / Zk) * R₀ * Zk by
        ring]
      exact abs_add_le _ _
    rw [abs_of_nonneg hR0_bound.1] at htri
    exact div_le_div_of_nonneg_right (htri.trans (add_le_add hlap0 hR0_bound.2)) hlam0_pos.le
  have hp_pos : 0 < blurredDensity μ σ x := blurredDensity_pos hσ_pos x
  have hinv_Dnorm : (blurredDensity μ σ x)⁻¹ * Zd⁻¹ = (J / Zk) * Dnorm⁻¹ := by
    dsimp only [Dnorm]; field_simp [hp_pos.ne', hZd_pos.ne', hJ_pos.ne', hZk_pos.ne']
  exact ⟨hS0_chart, hlap0, hD_eq, hT0_le, hinv_Dnorm⟩

private lemma local_mean_sub_bound {d k : ℕ}
    {M U : Set (E d)} (hUM : U ⊆ M) (hM_meas : MeasurableSet M) (hU_meas : MeasurableSet U)
    {μ : Measure (E d)} [IsProbabilityMeasure μ] (hμ_supp : μ Mᶜ = 0)
    {V : Set (E k)} (hV_open : IsOpen V) {r : ℝ} (hr : 0 < r) (hball_sub : Metric.ball 0 r ⊆ V)
    {ψ : E k → E d} (hψ_cd : ContDiffOn ℝ 3 ψ V) (hψ_inj : InjOn ψ V)
    (hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z)) (hU_eq : U = ψ '' V)
    {ρ : E d → ℝ}
    (hμ_U : μ.restrict U = (manifoldVolume k U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)))
    (hρ_nn : ∀ y ∈ U, 0 ≤ ρ y) (hρ_cont : ContinuousOn ρ U)
    {x : E d} (hμ1_int : Integrable (fun y ↦ ‖y - x‖) μ)
    {δ : ℝ} (hδ : ∀ y ∈ M \ U, δ ≤ ‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2)
    {η C c Δ lamMin : ℝ} (hη : 0 < η) (hηr : η ≤ r) (hC : 0 < C) (hc : 0 < c) (hΔ : 0 < Δ)
    (hlamMin : 0 < lamMin)
    (hlam_eig : ∀ w : E k, lamMin * ‖w‖ ^ 2 ≤
      ⟪w, (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).toEuclideanLin w⟫)
    (hquad : ∀ z ∈ Metric.ball (0 : E k) η,
      c * ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : E k) η,
      Δ ≤ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2)
    (hrem_h : ∀ z ∈ Metric.ball (0 : E k) η,
      |laplaceSecondRemainder (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) z| ≤ C * ‖z‖ ^ 3)
    (hrem_f1 : ∀ l : Fin d, ∀ z ∈ Metric.ball (0 : E k) η,
      |laplaceFirstRemainder (fun z ↦ localPullbackDensity ψ ρ z * (ψ z l - x l)) z| ≤ C * ‖z‖)
    (hh_cd3 : ContDiffOn ℝ 3 (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) V)
    (hgrad_h : ∇ (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0 = 0)
    (hlam_cd : ContDiffOn ℝ 2 (localPullbackDensity ψ ρ) V)
    (hlam0_pos : 0 < localPullbackDensity ψ ρ 0)
    (hf1l_int : ∀ l : Fin d, IntegrableOn (fun z ↦ localPullbackDensity ψ ρ z * (ψ z l - x l)) V)
    {σ : ℝ} (hσ1 : σ ∈ Ioo 0 (laplaceSigmaBar η C))
    (hS0_chart : (gaussianNormConst k σ)⁻¹ *
        ∫ z in V, localPullbackDensity ψ ρ z * Real.exp (-((1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) / σ ^ 2) =
      (gaussianNormConst k σ)⁻¹ * ∫ y in U, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ)
    (hlap0 : |(Real.exp (((1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2) / σ ^ 2) *
        Real.sqrt (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).det) *
        ((gaussianNormConst k σ)⁻¹ *
          ∫ z in V, localPullbackDensity ψ ρ z * Real.exp (-((1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) / σ ^ 2))
        - localPullbackDensity ψ ρ 0| ≤
      laplaceFirstOrderError k (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).det
        r c Δ C lamMin (localPullbackDensity ψ ρ 0)
        (∫ z in V, ‖localPullbackDensity ψ ρ z‖) σ)
    {T₀ : ℝ} (h1T0_pos : 0 < 1 + T₀) (h1T0_inv : (1 + T₀)⁻¹ ≤ 2)
    (hinv_Dnorm : (blurredDensity μ σ x)⁻¹ * (gaussianNormConst d σ)⁻¹ =
      (Real.exp (((1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2) / σ ^ 2) *
          Real.sqrt (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).det /
        gaussianNormConst k σ) * (localPullbackDensity ψ ρ 0 * (1 + T₀))⁻¹) :
    let h : E k → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    let SigmaM := hessianMatrix h 0
    let lam := localPullbackDensity ψ ρ
    let p := ψ 0
    let E1₀ : ℝ :=
      laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0) (∫ z in V, ‖lam z‖) σ
    let E1₁ : ℝ :=
      if h0 : (Finset.univ : Finset (Fin d)).Nonempty then
        Finset.univ.sup' h0 fun l ↦
          laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0 * (ψ 0 l - x l))
            (∫ z in V, ‖lam z * (ψ z l - x l)‖) σ
      else 0
    ‖posteriorMean μ σ x - p‖ ≤
      2 * (E1₀ * ‖p - x‖ + Real.sqrt d * E1₁ +
        (‖p - x‖ + centeredMoment μ x 1) * localUpsilon σ SigmaM δ) / lam 0 := by
  intro h SigmaM lam p E1₀ E1₁
  have hσbar := mem_Ioo_laplaceSigmaBar hη hC hσ1
  have hσ_pos : 0 < σ := hσ1.1
  set Zk := gaussianNormConst k σ
  have hZk_pos : 0 < Zk := gaussianNormConst_pos k hσ_pos.ne'
  set J : ℝ := Real.exp (h 0 / σ ^ 2) * Real.sqrt SigmaM.det
  have hJ_nn : 0 ≤ J := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  set S₀ : ℝ := Zk⁻¹ * ∫ z in V, lam z * Real.exp (-h z / σ ^ 2)
  set S₁ : E d := Zk⁻¹ • ∫ z in V, (lam z * Real.exp (-h z / σ ^ 2)) • (ψ z - x)
  have hψ_diff : ∀ z ∈ V, DifferentiableAt ℝ ψ z := fun z hz ↦
    (hψ_cd.contDiffAt (hV_open.mem_nhds hz)).differentiableAt (by norm_num)
  have hexp_h : ∀ z : E k, Real.exp (-‖x - ψ z‖ ^ 2 / (2 * σ ^ 2)) = Real.exp (-h z / σ ^ 2) :=
    fun z ↦ by dsimp only [h]; congr 1; ring
  have hcov := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E d → F} ↦
    integrableOn_and_integral_chart hV_open hψ_diff hψ_inj hψ_imm hU_eq hμ_U hρ_nn hρ_cont g
  have hμ_M : μ.restrict M = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_supp)
  have hint_exp := integrable_kernel_exp (μ := μ) x σ
  have hint_exp_vec : Integrable (fun y : E d ↦
      Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - p)) μ := by
    refine ((hμ1_int.add (integrable_const ‖p - x‖))).mono' (by fun_prop)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have htri : ‖y - p‖ ≤ ‖y - x‖ + ‖p - x‖ := by
      simpa [sub_add_sub_cancel] using norm_sub_le (y - x) (p - x)
    exact (mul_le_of_le_one_left (norm_nonneg _) (kernel_le_one x y)).trans htri
  have hS1_chart : S₁ = Zk⁻¹ • ∫ y in U,
      Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - x) ∂μ := by
    dsimp only [S₁]; congr 1
    refine (setIntegral_congr_fun hV_open.measurableSet fun z _ ↦ ?_).trans
      (hcov (g := fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - x))).2.symm
    dsimp only [lam]; rw [hexp_h, smul_smul, mul_comm]
  have hint_U_yx : IntegrableOn (fun y : E d ↦
      Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - x)) U μ := by
    refine hμ1_int.integrableOn.mono' (by fun_prop) (ae_restrict_of_forall_mem hU_meas fun y _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (kernel_le_one x y)
  have hU_sub_split : (∫ y in U, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - p) ∂μ) =
      (∫ y in U, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - x) ∂μ) -
        (∫ y in U, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ) • (p - x) := by
    have hsub := integral_sub hint_U_yx (hint_exp.integrableOn.smul_const (p - x))
    rw [integral_smul_const] at hsub
    refine (setIntegral_congr_fun hU_meas fun y _ ↦ ?_).trans hsub
    rw [← smul_sub, sub_sub_sub_cancel_right]
  have hsplit_all : (J / Zk) • ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - p) ∂μ =
      ((J • S₁ - lam 0 • (p - x)) - (J * S₀ - lam 0) • (p - x)) +
        (J / Zk) • ∫ y in M \ U, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - p) ∂μ := by
    rw [integral_split_set hUM hM_meas hU_meas hμ_M hint_exp_vec, smul_add, hU_sub_split, smul_sub]
    have ha : (J / Zk) • ∫ y in U, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - x) ∂μ =
        J • S₁ := by
      rw [hS1_chart, smul_smul, div_eq_mul_inv]
    have hb : (J / Zk) • ((∫ y in U, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ) • (p - x)) =
        (J * S₀) • (p - x) := by
      rw [← smul_assoc, smul_eq_mul]; congr 1
      rw [div_eq_mul_inv, mul_assoc, ← hS0_chart]
    rw [ha, hb]; module
  have hS1_coord : ∀ l : Fin d, |(J • S₁ - lam 0 • (p - x)) l| ≤ E1₁ := fun l ↦ by
    have hcoord : (J • S₁ - lam 0 • (p - x)) l =
        Real.exp (h 0 / σ ^ 2) * (Real.sqrt SigmaM.det / Zk) *
          (∫ z in V, (lam z * (ψ z l - x l)) * Real.exp (-h z / σ ^ 2)) -
        lam 0 * (ψ 0 l - x l) := by
      have hint_V : Integrable (fun z ↦ (lam z * Real.exp (-h z / σ ^ 2)) • (ψ z - x))
          (volume.restrict V) := by
        exact (hcov.1.mp hint_U_yx).congr_fun
          (fun z _ ↦ by dsimp only [lam]; rw [hexp_h, smul_smul, mul_comm])
          hV_open.measurableSet
      have hproj := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj l) hint_V
      have hpl : (∫ z in V, (lam z * Real.exp (-h z / σ ^ 2)) • (ψ z - x)) l =
          ∫ z in V, (lam z * (ψ z l - x l)) * Real.exp (-h z / σ ^ 2) := by
        change (EuclideanSpace.proj l) _ = _; rw [← hproj]
        refine setIntegral_congr_fun hV_open.measurableSet fun z _ ↦ ?_
        simp [EuclideanSpace.proj]; ring
      simp only [S₁, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hpl]; dsimp only [J, p]; ring
    have hf1_cd : ContDiffOn ℝ 1 (fun z ↦ lam z * (ψ z l - x l)) V :=
      (hlam_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).mul
        (((EuclideanSpace.proj l).contDiff.contDiffOn.comp (hψ_cd.of_le (by norm_num))
          (mapsTo_image _ _)).sub contDiffOn_const |>.congr fun _ _ ↦ rfl)
    have h1 := laplaceFirstOrder_nonasymptotic hV_open hr hball_sub hh_cd3 hf1_cd (hf1l_int l)
      hgrad_h hη hηr hC hc hΔ hlamMin hlam_eig (hrem_f1 l) hrem_h hquad hsep
      hσbar.1 hσbar.2.1 hσbar.2.2
    rw [hcoord]
    have hd_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨l, Finset.mem_univ l⟩
    refine h1.trans ?_
    dsimp only [E1₁]; rw [dite_eq_left hd_ne]
    exact Finset.le_sup' (f := fun m : Fin d ↦
      laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0 * (ψ 0 m - x m))
        (∫ z in V, ‖lam z * (ψ z m - x m)‖) σ) (Finset.mem_univ l)
  have hS1_norm : ‖J • S₁ - lam 0 • (p - x)‖ ≤ Real.sqrt d * E1₁ := by
    have hE1₁_nn : 0 ≤ E1₁ := by
      by_cases hd : (Finset.univ : Finset (Fin d)).Nonempty
      · have ⟨l, _⟩ := hd
        exact (abs_nonneg _).trans (hS1_coord l)
      · dsimp only [E1₁]; rw [dite_eq_right hd]
    have hsq : ‖J • S₁ - lam 0 • (p - x)‖ ^ 2 ≤ (Real.sqrt d * E1₁) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      have hsum_abs : ∑ l : Fin d, ((J • S₁ - lam 0 • (p - x)) l) ^ 2 =
          ∑ l : Fin d, |(J • S₁ - lam 0 • (p - x)) l| ^ 2 :=
        Finset.sum_congr rfl fun l _ ↦ (sq_abs _).symm
      rw [hsum_abs]
      calc ∑ l : Fin d, |(J • S₁ - lam 0 • (p - x)) l| ^ 2
          ≤ ∑ _l : Fin d, E1₁ ^ 2 := Finset.sum_le_sum fun l _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (hS1_coord l) 2
        _ = (d : ℝ) * E1₁ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact le_of_sq_le_sq hsq (by positivity)
  have hexp_gap_le : ∀ y ∈ M \ U,
      J * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ≤
        Real.sqrt SigmaM.det * Real.exp (-δ / (2 * σ ^ 2)) := fun y hy ↦ by
    have hgap : h 0 / σ ^ 2 + (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ≤ -δ / (2 * σ ^ 2) := by
      rw [show h 0 / σ ^ 2 + -‖x - y‖ ^ 2 / (2 * σ ^ 2) =
          -(‖x - y‖ ^ 2 - ‖x - p‖ ^ 2) / (2 * σ ^ 2) by simp only [h, p]; ring]
      exact div_le_div_of_nonneg_right (neg_le_neg (hδ y hy)) (by positivity)
    calc J * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))
        = Real.sqrt SigmaM.det *
            (Real.exp (h 0 / σ ^ 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) := by
          dsimp only [J]; ring
      _ ≤ Real.sqrt SigmaM.det * Real.exp (-δ / (2 * σ ^ 2)) := by
          rw [← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgap) (Real.sqrt_nonneg _)
  have hR1_norm : ‖(J / Zk) • ∫ y in M \ U,
      Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - p) ∂μ‖ ≤
      (‖p - x‖ + centeredMoment μ x 1) * localUpsilon σ SigmaM δ := by
    have hpull : (J / Zk) • ∫ y in M \ U,
        Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - p) ∂μ =
        Zk⁻¹ • ∫ y in M \ U, (J * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) • (y - p) ∂μ := by
      rw [← integral_smul, ← integral_smul]
      refine setIntegral_congr_fun (hM_meas.diff hU_meas) fun y _ ↦ ?_
      rw [smul_smul, smul_smul]; congr 1; ring
    rw [hpull, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZk_pos.le)]
    have hint_MUp : IntegrableOn (fun y ↦
        (J * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) • (y - p)) (M \ U) μ :=
      (hint_exp_vec.smul J).integrableOn.congr_fun
        (fun y _ ↦ by simp [smul_smul]) (hM_meas.diff hU_meas)
    have hint_bnd : Integrable (fun y : E d ↦ ‖p - x‖ + ‖y - x‖) μ :=
      (integrable_const _).add hμ1_int
    have hle_int := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hint_MUp.norm (hint_bnd.integrableOn.const_mul
        (Real.sqrt SigmaM.det * Real.exp (-δ / (2 * σ ^ 2)))) (hM_meas.diff hU_meas) fun y hy ↦ by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hJ_nn (Real.exp_pos _).le)]
        have htri : ‖y - p‖ ≤ ‖p - x‖ + ‖y - x‖ := by
          have h := norm_sub_le (y - x) (p - x); rw [sub_sub_sub_cancel_right] at h; linarith
        exact mul_le_mul (hexp_gap_le y hy) htri (norm_nonneg _) (by positivity))
    rw [integral_const_mul] at hle_int
    have hmono_univ := setIntegral_mono_set (s := M \ U) (t := Set.univ) hint_bnd.integrableOn
      (Eventually.of_forall fun y ↦ by positivity) (Eventually.of_forall fun _ _ ↦ mem_univ _)
    rw [setIntegral_univ, integral_add (integrable_const _) hμ1_int, integral_const,
      probReal_univ, one_smul] at hmono_univ
    rw [centeredMoment_def]; simp only [pow_one]
    exact (mul_le_mul_of_nonneg_left (hle_int.trans
      (mul_le_mul_of_nonneg_left hmono_univ (by positivity)))
      (inv_nonneg.mpr hZk_pos.le)).trans_eq (by rw [localUpsilon_def]; ring)
  have hN1_bound : ‖(J / Zk) • ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - p) ∂μ‖ ≤
      E1₀ * ‖p - x‖ + Real.sqrt d * E1₁ +
        (‖p - x‖ + centeredMoment μ x 1) * localUpsilon σ SigmaM δ := by
    rw [hsplit_all]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) hR1_norm)
    refine (add_le_add hS1_norm ?_).trans_eq (add_comm _ _)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hlap0 (norm_nonneg _)
  have hprob : IsProbabilityMeasure (posteriorMeasure μ σ x) :=
    posteriorMeasure_isProbabilityMeasure x
  have hid_int : Integrable (fun y ↦ y) (posteriorMeasure μ σ x) := by
    rw [posteriorMeasure_def, MeasureTheory.integrable_tilted_iff hint_exp]
    refine ((hμ1_int.add (integrable_const ‖x‖))).mono' (by fun_prop)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
    exact (mul_le_of_le_one_left (norm_nonneg _) (kernel_le_one x y)).trans htri
  have hsub_eq : posteriorMean μ σ x - p =
      (lam 0 * (1 + T₀))⁻¹ • ((J / Zk) • ∫ y,
        Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - p) ∂μ) := by
    have h1 := integral_posteriorMeasure_eq (μ := μ) hσ_pos x (fun y ↦ y - p)
    rw [integral_sub hid_int (integrable_const p), integral_const, probReal_univ, one_smul,
      ← posteriorMean_def] at h1
    rw [h1]; simp_rw [gaussianKernel_def, ← smul_smul]
    rw [integral_smul, smul_smul, hinv_Dnorm, smul_smul, mul_comm]
  rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hlam0_pos.le
    h1T0_pos.le)), mul_inv]
  have hinv_le : (lam 0)⁻¹ * (1 + T₀)⁻¹ ≤ 2 / lam 0 := by
    rw [div_eq_mul_inv, mul_comm 2]; exact mul_le_mul_of_nonneg_left h1T0_inv (inv_pos.mpr
      hlam0_pos).le
  calc (lam 0)⁻¹ * (1 + T₀)⁻¹ * ‖(J / Zk) • ∫ y,
        Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • (y - p) ∂μ‖
      ≤ (2 / lam 0) * (E1₀ * ‖p - x‖ + Real.sqrt d * E1₁ +
        (‖p - x‖ + centeredMoment μ x 1) * localUpsilon σ SigmaM δ) :=
        mul_le_mul hinv_le hN1_bound (norm_nonneg _) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

private lemma posteriorCov_prod_identity {d : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ]
    {x : E d} (hμ_sq : Integrable (fun y ↦ ‖y - x‖ ^ 2) μ)
    (hμ1_int : Integrable (fun y ↦ ‖y - x‖) μ) {σ : ℝ} (hσ_pos : 0 < σ)
    {lam0 T₀ J Zk : ℝ} (hlam0_pos : 0 < lam0) (h1T0_pos : 0 < 1 + T₀) (hZk_pos : 0 < Zk)
    (hinv_Dnorm : (blurredDensity μ σ x)⁻¹ * (gaussianNormConst d σ)⁻¹ =
      (J / Zk) * (lam0 * (1 + T₀))⁻¹) :
    let Gjl : Fin d → Fin d → E d × E d → ℝ := fun j l q ↦
      Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) *
        ((q.1 j - x j) * (q.1 l - x l) - (q.1 j - x j) * (q.2 l - x l))
    (∀ j l : Fin d, Integrable (Gjl j l) (μ.prod μ)) ∧
      ∀ j l : Fin d,
        ⟪EuclideanSpace.single j (1 : ℝ),
          ((1 / σ ^ 2) • posteriorCov μ σ x) (EuclideanSpace.single l 1)⟫ =
        (lam0 ^ 2 * (1 + T₀) ^ 2 * σ ^ 2)⁻¹ *
          ((J ^ 2 / Zk ^ 2) * ∫ q, Gjl j l q ∂(μ.prod μ)) := by
  intro Gjl
  set m := posteriorMean μ σ x
  set ν := posteriorMeasure μ σ x
  set Zd := gaussianNormConst d σ
  have hZd_pos : 0 < Zd := gaussianNormConst_pos d hσ_pos.ne'
  have hp_pos : 0 < blurredDensity μ σ x := blurredDensity_pos hσ_pos x
  have hprob_ν : IsProbabilityMeasure ν := posteriorMeasure_isProbabilityMeasure x
  have hint_tilt := integrable_kernel_exp (μ := μ) x σ
  have hint_ν_id : Integrable (fun y ↦ y) ν := by
    rw [show ν = posteriorMeasure μ σ x from rfl, posteriorMeasure_def,
      MeasureTheory.integrable_tilted_iff hint_tilt]
    refine ((hμ1_int.add (integrable_const ‖x‖))).mono' (by fun_prop)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
    exact (mul_le_of_le_one_left (norm_nonneg _) (kernel_le_one x y)).trans htri
  have hint_ν_sq : ∀ z : E d, Integrable (fun y ↦ ‖y - z‖ ^ 2) ν := fun z ↦ by
    rw [show ν = posteriorMeasure μ σ x from rfl, posteriorMeasure_def,
      MeasureTheory.integrable_tilted_iff hint_tilt]
    refine (((hμ_sq.const_mul 2).add (integrable_const (2 * ‖x - z‖ ^ 2)))).mono' (by fun_prop)
      (Eventually.of_forall fun y ↦ ?_)
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have h2 : ‖y - z‖ ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 * ‖x - z‖ ^ 2 := by
      have htri := norm_add_le (y - x) (x - z); rw [sub_add_sub_cancel] at htri
      nlinarith [sq_nonneg (‖y - x‖ - ‖x - z‖), norm_nonneg (y - z)]
    exact (mul_le_of_le_one_left (sq_nonneg _) (kernel_le_one x y)).trans h2
  have hint_outer_ν : Integrable (fun y ↦ (innerSL ℝ (y - m)).smulRight (y - m)) ν := by
    refine (hint_ν_sq m).mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_innerSL_eq, sq]
  have hint_cov_inner : ∀ u v : E d,
      ⟪u, posteriorCov μ σ x v⟫ = ∫ y, ⟪y - m, u⟫ * ⟪y - m, v⟫ ∂ν := fun u v ↦ by
    let ev : (E d →L[ℝ] E d) →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (E d) v)
    have hm_eq : posteriorMean μ σ x = m := rfl
    have hν_eq : posteriorMeasure μ σ x = ν := rfl
    rw [posteriorCov_def, hm_eq, hν_eq]
    change ev (∫ y, (innerSL ℝ (y - m)).smulRight (y - m) ∂ν) = _
    rw [← ev.integral_comp_comm hint_outer_ν]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
      real_inner_comm u]; ring
  have hcoord_ν : ∀ a : Fin d, ∫ y, (y a - x a) ∂ν = m a - x a := fun a ↦ by
    have hsub_int : Integrable (fun y : E d ↦ y - x) ν := hint_ν_id.sub (integrable_const x)
    have h1 := (EuclideanSpace.proj a).integral_comp_comm hsub_int
    have h2 : ∫ y : E d, y - x ∂ν = m - x := by
      rw [integral_sub hint_ν_id (integrable_const x), integral_const, probReal_univ, one_smul]
      rfl
    rw [h2] at h1
    exact h1
  have hcov_coord : ∀ j l : Fin d,
      ⟪EuclideanSpace.single j (1 : ℝ), posteriorCov μ σ x (EuclideanSpace.single l 1)⟫ =
        (∫ y, (y j - x j) * (y l - x l) ∂ν) - (m j - x j) * (m l - x l) := fun j l ↦ by
    rw [hint_cov_inner]
    have hi_sq : Integrable (fun y : E d ↦ (y j - x j) * (y l - x l)) ν :=
      (hint_ν_sq x).mono' (by fun_prop) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (abs_coord_sub_le y x j) (abs_coord_sub_le y x l) (abs_nonneg _)
          (norm_nonneg _)).trans_eq (sq _).symm)
    have hi_c : ∀ a : Fin d, Integrable (fun y : E d ↦ y a - x a) ν := fun a ↦
      (hint_ν_id.sub (integrable_const x)).norm.mono' (by fun_prop) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]; exact abs_coord_sub_le y x a)
    have h_eb : ∀ (v : E d) (a : Fin d), ⟪v, EuclideanSpace.single a (1 : ℝ)⟫ = v a := fun v a ↦ by
      rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
    have heq : (fun y : E d ↦ ⟪y - m, EuclideanSpace.single j (1 : ℝ)⟫ *
        ⟪y - m, EuclideanSpace.single l (1 : ℝ)⟫) =
        fun y ↦ (y j - x j) * (y l - x l) - (m l - x l) * (y j - x j) -
          (m j - x j) * (y l - x l) + (m j - x j) * (m l - x l) := by
      ext y; rw [h_eb _ j, h_eb _ l]; simp only [PiLp.sub_apply]; ring
    have h12 : Integrable (fun y : E d ↦
        (y j - x j) * (y l - x l) - (m l - x l) * (y j - x j)) ν :=
      hi_sq.sub ((hi_c j).const_mul _)
    have h123 : Integrable (fun y : E d ↦
        (y j - x j) * (y l - x l) - (m l - x l) * (y j - x j) - (m j - x j) * (y l - x l)) ν :=
      h12.sub ((hi_c l).const_mul _)
    rw [heq, integral_add h123 (integrable_const _), integral_sub h12 ((hi_c l).const_mul _),
      integral_sub hi_sq ((hi_c j).const_mul _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hcoord_ν j, hcoord_ν l]; ring
  have hint_exp_jl := fun j l ↦ integrable_kernel_coord_mul hμ_sq σ j l
  have hint_exp_c := fun l ↦ integrable_kernel_coord hμ1_int σ l
  have hint_Gjl : ∀ j l : Fin d, Integrable (Gjl j l) (μ.prod μ) := fun j l ↦ by
    refine ((hint_exp_jl j l).mul_prod hint_tilt |>.sub
      ((hint_exp_c j).mul_prod (hint_exp_c l))).congr (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Gjl, Pi.sub_apply]; rw [neg_add, add_div, Real.exp_add]; ring
  refine ⟨hint_Gjl, fun j l ↦ ?_⟩
  have hmc : ∀ a : Fin d, m a - x a = (blurredDensity μ σ x)⁻¹ * Zd⁻¹ *
      ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y a - x a) ∂μ := fun a ↦ by
    rw [← hcoord_ν a, integral_posteriorMeasure_eq (μ := μ) hσ_pos x (fun y ↦ y a - x a)]
    simp_rw [gaussianKernel_def, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, ← mul_assoc]
  have h1' : (∫ y, (y j - x j) * (y l - x l) ∂ν) =
      ((blurredDensity μ σ x)⁻¹ * Zd⁻¹) ^ 2 *
        ((∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * ((y j - x j) * (y l - x l)) ∂μ) *
          ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ) := by
    rw [integral_posteriorMeasure_eq (μ := μ) hσ_pos x (fun y ↦ (y j - x j) * (y l - x l))]
    simp_rw [gaussianKernel_def, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, blurredDensity_def]; simp_rw [gaussianKernel_def]
    rw [integral_const_mul]; dsimp only [Zd]; field_simp [hp_pos.ne', hZd_pos.ne']
  have hG_split : (∫ q, Gjl j l q ∂(μ.prod μ)) =
      (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * ((y j - x j) * (y l - x l)) ∂μ) *
        (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ) -
      (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y j - x j) ∂μ) *
        (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y l - x l) ∂μ) := by
    have hpw : Gjl j l = fun q ↦
        (Real.exp (-‖x - q.1‖ ^ 2 / (2 * σ ^ 2)) * ((q.1 j - x j) * (q.1 l - x l))) *
          Real.exp (-‖x - q.2‖ ^ 2 / (2 * σ ^ 2)) -
        (Real.exp (-‖x - q.1‖ ^ 2 / (2 * σ ^ 2)) * (q.1 j - x j)) *
          (Real.exp (-‖x - q.2‖ ^ 2 / (2 * σ ^ 2)) * (q.2 l - x l)) := by
      ext q; dsimp only [Gjl]; rw [neg_add, add_div, Real.exp_add]; ring
    rw [hpw, integral_sub ((hint_exp_jl j l).mul_prod hint_tilt)
        ((hint_exp_c j).mul_prod (hint_exp_c l)),
      integral_prod_mul (f := fun y : E d ↦
        Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * ((y j - x j) * (y l - x l)))
        (g := fun y : E d ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))),
      integral_prod_mul (f := fun y : E d ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y j - x j))
        (g := fun y : E d ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y l - x l))]
  rw [smul_apply, inner_smul_right, hcov_coord j l, h1', hmc j, hmc l]
  have hfac : ((blurredDensity μ σ x)⁻¹ * Zd⁻¹) ^ 2 *
        ((∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * ((y j - x j) * (y l - x l)) ∂μ) *
          ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ) -
      ((blurredDensity μ σ x)⁻¹ * Zd⁻¹ *
          ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y j - x j) ∂μ) *
        ((blurredDensity μ σ x)⁻¹ * Zd⁻¹ *
          ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) * (y l - x l) ∂μ) =
      ((blurredDensity μ σ x)⁻¹ * Zd⁻¹) ^ 2 * ∫ q, Gjl j l q ∂(μ.prod μ) := by
    rw [hG_split]; ring
  rw [hfac, show Zd = gaussianNormConst d σ from rfl, hinv_Dnorm]
  field_simp [hlam0_pos.ne', h1T0_pos.ne', hZk_pos.ne', hσ_pos.ne']

private lemma cross_prod_op_bound {d : ℕ}
    {M U : Set (E d)} (hM_meas : MeasurableSet M) (hU_meas : MeasurableSet U)
    {μ : Measure (E d)} [IsProbabilityMeasure μ]
    {x p : E d} {σ δ detSigma lam0 J Zk : ℝ} (hσ_pos : 0 < σ) (hdet : 0 ≤ detSigma)
    (hlam0_pos : 0 < lam0) (hZk_pos : 0 < Zk)
    (hμ_sq : Integrable (fun y ↦ ‖y - x‖ ^ 2) μ) (hμ1_int : Integrable (fun y ↦ ‖y - x‖) μ)
    (hmin_M : ∀ y ∈ M, ‖x - p‖ ≤ ‖x - y‖)
    (hδ : ∀ y ∈ M \ U, δ ≤ ‖x - y‖ ^ 2 - ‖x - p‖ ^ 2)
    (hJ2 : J ^ 2 = detSigma * Real.exp (‖x - p‖ ^ 2 / σ ^ 2)) :
    let Φ : E d × E d → E d →L[ℝ] E d := fun q ↦
      Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) •
        ((innerSL ℝ (q.1 - x)).smulRight (q.1 - x) - (innerSL ℝ (q.2 - x)).smulRight (q.1 - x))
    Integrable Φ (μ.prod μ) ∧
      ‖(J ^ 2 / (Zk ^ 2 * lam0 ^ 2 * σ ^ 2)) • ∫ q in (M ×ˢ M) \ (U ×ˢ U), Φ q ∂(μ.prod μ)‖ ≤
        (detSigma / Zk ^ 2 * Real.exp (-δ / (2 * σ ^ 2)) *
          (centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2)) / (lam0 ^ 2 * σ ^ 2) := by
  intro Φ
  have hΦ_le : ∀ q : E d × E d, ‖Φ q‖ ≤
      Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) *
        (‖q.1 - x‖ ^ 2 + ‖q.1 - x‖ * ‖q.2 - x‖) := fun q ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
      (Real.exp_pos _).le
    · rw [ContinuousLinearMap.norm_smulRight_apply, norm_innerSL_eq, sq]
    · rw [ContinuousLinearMap.norm_smulRight_apply, norm_innerSL_eq, mul_comm]
  have hint_mom_prod : Integrable (fun q : E d × E d ↦
      ‖q.1 - x‖ ^ 2 + ‖q.1 - x‖ * ‖q.2 - x‖) (μ.prod μ) :=
    ((hμ_sq.mul_prod (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun _ ↦ by
      simp)).add (hμ1_int.mul_prod hμ1_int)
  have hcont_kern : Continuous fun q : E d × E d ↦
      Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) :=
    Real.continuous_exp.comp
      ((((continuous_const.sub continuous_fst).norm.pow 2).add
        ((continuous_const.sub continuous_snd).norm.pow 2)).neg.div_const (2 * σ ^ 2))
  have hint_Φ : Integrable Φ (μ.prod μ) := by
    have hc : Continuous Φ := Continuous.smul hcont_kern (Continuous.sub
      (((ContinuousLinearMap.smulRightL ℝ (E d) (E d)).continuous.comp
        ((innerSL ℝ).continuous.comp (continuous_fst.sub continuous_const))).clm_apply
        (continuous_fst.sub continuous_const))
      (((ContinuousLinearMap.smulRightL ℝ (E d) (E d)).continuous.comp
        ((innerSL ℝ).continuous.comp (continuous_snd.sub continuous_const))).clm_apply
        (continuous_fst.sub continuous_const)))
    refine hint_mom_prod.mono' hc.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    exact (hΦ_le q).trans (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))))
  refine ⟨hint_Φ, ?_⟩
  have hMMU_meas : MeasurableSet ((M ×ˢ M) \ (U ×ˢ U)) :=
    (hM_meas.prod hM_meas).diff (hU_meas.prod hU_meas)
  have hgap_prod : ∀ q ∈ (M ×ˢ M) \ (U ×ˢ U),
      J ^ 2 * Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) ≤
        detSigma * Real.exp (-δ / (2 * σ ^ 2)) := fun q hq ↦ by
    have hnn1 : 0 ≤ ‖x - q.1‖ ^ 2 - ‖x - p‖ ^ 2 := by
      have := hmin_M q.1 hq.1.1; nlinarith [norm_nonneg (x - q.1), norm_nonneg (x - p)]
    have hnn2 : 0 ≤ ‖x - q.2‖ ^ 2 - ‖x - p‖ ^ 2 := by
      have := hmin_M q.2 hq.1.2; nlinarith [norm_nonneg (x - q.2), norm_nonneg (x - p)]
    have hsum_δ : δ ≤ (‖x - q.1‖ ^ 2 - ‖x - p‖ ^ 2) + (‖x - q.2‖ ^ 2 - ‖x - p‖ ^ 2) := by
      by_cases h1U : q.1 ∈ U
      · linarith [hδ q.2 ⟨hq.1.2, fun h2 ↦ hq.2 ⟨h1U, h2⟩⟩]
      · linarith [hδ q.1 ⟨hq.1.1, h1U⟩]
    have hJ2e : J ^ 2 * Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) =
        detSigma * Real.exp (-((‖x - q.1‖ ^ 2 - ‖x - p‖ ^ 2) +
          (‖x - q.2‖ ^ 2 - ‖x - p‖ ^ 2)) / (2 * σ ^ 2)) := by
      rw [hJ2, mul_assoc, ← Real.exp_add]; congr 2; field_simp [hσ_pos.ne']; ring
    rw [hJ2e]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hsum_δ) (by positivity))) hdet
  have hcont_exp : Continuous fun q : E d × E d ↦
      Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) *
        (‖q.1 - x‖ ^ 2 + ‖q.1 - x‖ * ‖q.2 - x‖) :=
    hcont_kern.mul (((continuous_fst.sub continuous_const).norm.pow 2).add
      ((continuous_fst.sub continuous_const).norm.mul
        (continuous_snd.sub continuous_const).norm))
  have hnorm_int : ‖∫ q in (M ×ˢ M) \ (U ×ˢ U), Φ q ∂(μ.prod μ)‖ ≤
      ∫ q in (M ×ˢ M) \ (U ×ˢ U),
        Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) *
          (‖q.1 - x‖ ^ 2 + ‖q.1 - x‖ * ‖q.2 - x‖) ∂(μ.prod μ) :=
    (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_Φ.integrableOn.norm
      (hint_mom_prod.integrableOn.mono' hcont_exp.aestronglyMeasurable
        (ae_restrict_of_forall_mem hMMU_meas fun q _ ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (by positivity)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (by positivity)) (by positivity)))))
      hMMU_meas fun q _ ↦ hΦ_le q)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (J ^ 2 / (Zk ^ 2 * lam0 ^ 2 * σ ^ 2)) *
        ‖∫ q in (M ×ˢ M) \ (U ×ˢ U), Φ q ∂(μ.prod μ)‖
      ≤ (Zk ^ 2 * lam0 ^ 2 * σ ^ 2)⁻¹ * (J ^ 2 * ∫ q in (M ×ˢ M) \ (U ×ˢ U),
          Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) *
            (‖q.1 - x‖ ^ 2 + ‖q.1 - x‖ * ‖q.2 - x‖) ∂(μ.prod μ)) := by
        rw [show J ^ 2 / (Zk ^ 2 * lam0 ^ 2 * σ ^ 2) =
          (Zk ^ 2 * lam0 ^ 2 * σ ^ 2)⁻¹ * J ^ 2 by ring, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_int (sq_nonneg J))
          (by positivity)
    _ = (Zk ^ 2 * lam0 ^ 2 * σ ^ 2)⁻¹ * ∫ q in (M ×ˢ M) \ (U ×ˢ U),
          (J ^ 2 * Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2))) *
            (‖q.1 - x‖ ^ 2 + ‖q.1 - x‖ * ‖q.2 - x‖) ∂(μ.prod μ) := by
        rw [← integral_const_mul]
        congr 1; exact setIntegral_congr_fun hMMU_meas fun _ _ ↦ by ring
    _ ≤ (Zk ^ 2 * lam0 ^ 2 * σ ^ 2)⁻¹ * ∫ q in (M ×ˢ M) \ (U ×ˢ U),
          (detSigma * Real.exp (-δ / (2 * σ ^ 2))) *
            (‖q.1 - x‖ ^ 2 + ‖q.1 - x‖ * ‖q.2 - x‖) ∂(μ.prod μ) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_
          (hint_mom_prod.integrableOn.const_mul _) hMMU_meas fun q hq ↦
          mul_le_mul_of_nonneg_right (hgap_prod q hq) (by positivity)) (by positivity)
        have hcont_J : Continuous fun q : E d × E d ↦
            J ^ 2 * Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) *
              (‖q.1 - x‖ ^ 2 + ‖q.1 - x‖ * ‖q.2 - x‖) :=
          (continuous_const.mul hcont_exp).congr fun _ ↦ (mul_assoc _ _ _).symm
        exact ((hint_mom_prod.const_mul (J ^ 2)).integrableOn).mono' hcont_J.aestronglyMeasurable
          (ae_restrict_of_forall_mem hMMU_meas fun q _ ↦ by
            rw [Real.norm_of_nonneg (by positivity), mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
              (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (by positivity)) (by positivity)))) (sq_nonneg J))
    _ ≤ (Zk ^ 2 * lam0 ^ 2 * σ ^ 2)⁻¹ * ((detSigma * Real.exp (-δ / (2 * σ ^ 2))) *
          ∫ q, (‖q.1 - x‖ ^ 2 + ‖q.1 - x‖ * ‖q.2 - x‖) ∂(μ.prod μ)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint_mom_prod (Eventually.of_forall fun _ ↦ by positivity))
          (by positivity)) (by positivity)
    _ = (detSigma / Zk ^ 2 * Real.exp (-δ / (2 * σ ^ 2)) *
          (centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2)) / (lam0 ^ 2 * σ ^ 2) := by
        have hc1 : ∫ y : E d, ‖y - x‖ ∂μ = centeredMoment μ x 1 := by simp [centeredMoment_def]
        have hm_int : ∫ q, (‖q.1 - x‖ ^ 2 + ‖q.1 - x‖ * ‖q.2 - x‖) ∂(μ.prod μ) =
            centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2 := by
          rw [integral_add ((hμ_sq.mul_prod (integrable_const (1 : ℝ))).congr
              (Eventually.of_forall fun _ ↦ by simp)) (hμ1_int.mul_prod hμ1_int),
            show (fun q : E d × E d ↦ ‖q.1 - x‖ ^ 2) = fun q ↦ ‖q.1 - x‖ ^ 2 * (1 : ℝ) by
              ext; simp,
            integral_prod_mul (f := fun y : E d ↦ ‖y - x‖ ^ 2) (g := fun _ : E d ↦ (1 : ℝ)),
            integral_prod_mul (f := fun y : E d ↦ ‖y - x‖) (g := fun y : E d ↦ ‖y - x‖),
            integral_const, probReal_univ, smul_eq_mul,
            mul_one, mul_one, ← centeredMoment_def, hc1, sq]
        rw [hm_int]; ring

private def localMaxSecondOrderError {d k : ℕ}
    (V : Set (E k)) (ψ : E k → E d) (ρ : E d → ℝ) (x : E d)
    (r c Δ C lamMin σ : ℝ) : ℝ :=
  let h : E k → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
  let lam := localPullbackDensity ψ ρ
  if h0 : (Finset.univ : Finset (Fin d × Fin d)).Nonempty then
    Finset.univ.sup' h0 fun p ↦
      laplaceSecondOrderError k (hessianMatrix h 0).det r c Δ C lamMin
        (whitenedProdHessianNorm (barF2 ψ lam x p.1 p.2) h)
        (∫ z in V ×ˢ V, ‖barF2 ψ lam x p.1 p.2 z‖) σ
  else 0

private lemma local_cov_sub_bound {d k : ℕ}
    {M U : Set (E d)} (hUM : U ⊆ M) (hM_meas : MeasurableSet M) (hU_meas : MeasurableSet U)
    {μ : Measure (E d)} [IsProbabilityMeasure μ] (hμ_supp : μ Mᶜ = 0)
    {V : Set (E k)} (hV_open : IsOpen V) {r : ℝ} (hr : 0 < r) (hball_sub : Metric.ball 0 r ⊆ V)
    {ψ : E k → E d} (hψ_cd : ContDiffOn ℝ 3 ψ V) (hψ_inj : InjOn ψ V)
    (hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z)) (hU_eq : U = ψ '' V)
    {ρ : E d → ℝ}
    (hμ_U : μ.restrict U = (manifoldVolume k U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)))
    (hρ_nn : ∀ y ∈ U, 0 ≤ ρ y) (hρ_cont : ContinuousOn ρ U)
    {x : E d} (hμ_sq : Integrable (fun y ↦ ‖y - x‖ ^ 2) μ)
    (hμ1_int : Integrable (fun y ↦ ‖y - x‖) μ)
    (hmin_M : ∀ y ∈ M, ‖x - ψ 0‖ ≤ ‖x - y‖)
    {δ : ℝ} (hδ : ∀ y ∈ M \ U, δ ≤ ‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2)
    {η C c Δ lamMin : ℝ} (hη : 0 < η) (hηr : η ≤ r) (hC : 0 < C) (hc : 0 < c) (hΔ : 0 < Δ)
    (hlamMin : 0 < lamMin)
    (hlam_eig : ∀ w : E k, lamMin * ‖w‖ ^ 2 ≤
      ⟪w, (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).toEuclideanLin w⟫)
    (hquad : ∀ z ∈ Metric.ball (0 : E k) η,
      c * ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : E k) η,
      Δ ≤ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2)
    (hrem_h : ∀ z ∈ Metric.ball (0 : E k) η,
      |laplaceSecondRemainder (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) z| ≤ C * ‖z‖ ^ 3)
    (hrem_f2 : ∀ j l : Fin d, ∀ z : E2 k, Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < η →
      |laplaceSecondRemainder (barF2 ψ (localPullbackDensity ψ ρ) x j l) z| ≤
        C * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2))
    (hh_cd3 : ContDiffOn ℝ 3 (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) V)
    (hgrad_h : ∇ (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0 = 0)
    (hSbar_pd : (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).PosDef)
    (hlam_cd : ContDiffOn ℝ 2 (localPullbackDensity ψ ρ) V)
    (hlam0_pos : 0 < localPullbackDensity ψ ρ 0)
    (hf2_int : ∀ j l : Fin d, IntegrableOn (barF2 ψ (localPullbackDensity ψ ρ) x j l) (V ×ˢ V))
    {σ : ℝ} (hσ2 : σ ∈ Ioo 0 (laplaceSecondSigmaBar η C))
    {T₀ : ℝ} (hT0_half : |T₀| ≤ 1 / 2)
    (hT0_le : |T₀| ≤
      (laplaceFirstOrderError k (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).det
        r c Δ C lamMin (localPullbackDensity ψ ρ 0) (∫ z in V, ‖localPullbackDensity ψ ρ z‖) σ +
        localUpsilon σ (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0) δ) /
        localPullbackDensity ψ ρ 0)
    (hinv_Dnorm : (blurredDensity μ σ x)⁻¹ * (gaussianNormConst d σ)⁻¹ =
      (Real.exp (((1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2) / σ ^ 2) *
          Real.sqrt (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).det /
        gaussianNormConst k σ) * (localPullbackDensity ψ ρ 0 * (1 + T₀))⁻¹) :
    let h : E k → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    let SigmaM := hessianMatrix h 0
    let lam := localPullbackDensity ψ ρ
    let P₀ := localTangentApproxProj ψ x
    let E1₀ : ℝ :=
      laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0) (∫ z in V, ‖lam z‖) σ
    let E2₂ : ℝ := localMaxSecondOrderError V ψ ρ x r c Δ C lamMin σ
    ‖(1 / σ ^ 2) • posteriorCov μ σ x - P₀‖ ≤
      4 * (d : ℝ) * (E2₂ / σ ^ 2) / lam 0 ^ 2 +
        4 * (SigmaM.det / gaussianNormConst k σ ^ 2 * Real.exp (-δ / (2 * σ ^ 2)) *
          (centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2)) / (lam 0 ^ 2 * σ ^ 2) +
        12 * ((E1₀ + localUpsilon σ SigmaM δ) / lam 0) * ‖P₀‖ := by
  intro h SigmaM lam P₀ E1₀ E2₂
  have hσ_pos : 0 < σ := hσ2.1
  set Zk := gaussianNormConst k σ
  have hZk_pos : 0 < Zk := gaussianNormConst_pos k hσ_pos.ne'
  set J : ℝ := Real.exp (h 0 / σ ^ 2) * Real.sqrt SigmaM.det
  have h0V : (0 : E k) ∈ V := hball_sub (Metric.mem_ball_self hr)
  have hψ_diff : ∀ z ∈ V, DifferentiableAt ℝ ψ z := fun z hz ↦
    (hψ_cd.contDiffAt (hV_open.mem_nhds hz)).differentiableAt (by norm_num)
  have h1T0_ge : 1 / 2 ≤ 1 + T₀ := by linarith [(abs_le.mp hT0_half).1]
  have h1T0_pos : 0 < 1 + T₀ := by linarith
  have hμ_M : μ.restrict M = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_supp)
  have hμμ_M : (μ.prod μ).restrict (M ×ˢ M) = μ.prod μ := by rw [← Measure.prod_restrict, hμ_M]
  have hMMU_meas : MeasurableSet ((M ×ˢ M) \ (U ×ˢ U)) :=
    (hM_meas.prod hM_meas).diff (hU_meas.prod hU_meas)
  obtain ⟨hint_Gjl, hcov_prod⟩ := posteriorCov_prod_identity hμ_sq hμ1_int hσ_pos hlam0_pos
    h1T0_pos hZk_pos hinv_Dnorm
  let Gjl (j l : Fin d) (q : E d × E d) : ℝ :=
    Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) *
      ((q.1 j - x j) * (q.1 l - x l) - (q.1 j - x j) * (q.2 l - x l))
  let Bmat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j l ↦
    ((J ^ 2 / Zk ^ 2) * ∫ z in V ×ˢ V,
        barF2 ψ lam x j l z * Real.exp (-(h z.1 + h z.2) / σ ^ 2) ∂volume -
      σ ^ 2 * laplaceSecondOrderCoeff (barF2 ψ lam x j l) h) / (lam 0 ^ 2 * σ ^ 2)
  let Bop : E d →L[ℝ] E d := Matrix.toEuclideanCLM (𝕜 := ℝ) Bmat
  have hBmat_le : ∀ j l : Fin d, |Bmat j l| ≤ (E2₂ / σ ^ 2) / lam 0 ^ 2 := fun j l ↦ by
    have hψ2 := hψ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
    have hf2_cd : ContDiffOn ℝ 2 (barF2 ψ lam x j l) (V ×ˢ V) := by
      have hc1 : ContDiffOn ℝ 2 (fun z : E2 k ↦ lam z.1 * lam z.2) (V ×ˢ V) :=
        (hlam_cd.comp (contDiffOn_fst (s := V ×ˢ V)) (fun _ hz ↦ hz.1)).mul
          (hlam_cd.comp (contDiffOn_snd (s := V ×ˢ V)) (fun _ hz ↦ hz.2))
      have hcψ : ∀ m : Fin d, ContDiffOn ℝ 2 (fun z : E k ↦ ψ z m - x m) V := fun m ↦
        (((EuclideanSpace.proj m).contDiff.contDiffOn.comp hψ2 (mapsTo_image _ _)).congr
          fun _ _ ↦ rfl).sub contDiffOn_const
      rw [show barF2 ψ lam x j l = _ from funext (barF2_def ψ lam x j l)]
      exact hc1.mul
        ((((hcψ j).comp (contDiffOn_fst (s := V ×ˢ V)) (fun _ hz ↦ hz.1)).mul
          ((hcψ l).comp (contDiffOn_fst (s := V ×ˢ V)) (fun _ hz ↦ hz.1))).sub
         (((hcψ j).comp (contDiffOn_fst (s := V ×ˢ V)) (fun _ hz ↦ hz.1)).mul
          ((hcψ l).comp (contDiffOn_snd (s := V ×ˢ V)) (fun _ hz ↦ hz.2))))
    obtain ⟨hf0, hgrad_f, _⟩ := laplaceSecondOrderCoeff_barF2_eq hV_open h0V hψ2 hlam_cd j l
      hSbar_pd.isHermitian.isSymm
    have h2bar := mem_Ioo_laplaceSecondSigmaBar hη hC hσ2
    have h2 := laplaceSecondOrder_nonasymptotic hV_open hr hball_sub hh_cd3 hf2_cd (hf2_int j l)
      hf0 hgrad_h hgrad_f hη hηr hC hc hΔ hlamMin hlam_eig (hrem_f2 j l) hrem_h hquad hsep
      h2bar.1 h2bar.2.1 h2bar.2.2
    have hJ2 : Real.exp (((1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2 + (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2) / σ ^ 2) *
        (SigmaM.det / gaussianNormConst (2 * k) σ) = J ^ 2 / Zk ^ 2 := by
      rw [gaussianNormConst_two_mul]; dsimp only [J, Zk, h]
      rw [mul_pow, Real.sq_sqrt hSbar_pd.det_pos.le, ← Real.exp_nat_mul]
      rw [show (2 : ℕ) * (((1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2) / σ ^ 2) =
          ((1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2 + (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2) / σ ^ 2 by push_cast; ring]
      ring
    rw [show (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).det = SigmaM.det from rfl,
      hJ2] at h2
    have hE2_le : laplaceSecondOrderError k SigmaM.det r c Δ C lamMin
        (whitenedProdHessianNorm (barF2 ψ lam x j l) h)
        (∫ z in V ×ˢ V, ‖barF2 ψ lam x j l z‖) σ ≤ E2₂ := by
      have hd_ne : (Finset.univ : Finset (Fin d × Fin d)).Nonempty := ⟨(j, l), Finset.mem_univ _⟩
      dsimp only [E2₂, localMaxSecondOrderError]; rw [dite_eq_left hd_ne]
      exact Finset.le_sup' (f := fun p : Fin d × Fin d ↦
        laplaceSecondOrderError k SigmaM.det r c Δ C lamMin
          (whitenedProdHessianNorm (barF2 ψ lam x p.1 p.2) h)
          (∫ z in V ×ˢ V, ‖barF2 ψ lam x p.1 p.2 z‖) σ) (Finset.mem_univ (j, l))
    dsimp only [Bmat]; rw [Matrix.of_apply, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hlam0_pos)
      (sq_pos_of_pos hσ_pos))]
    exact (div_le_div_of_nonneg_right (h2.trans hE2_le)
      (mul_pos (sq_pos_of_pos hlam0_pos) (sq_pos_of_pos hσ_pos)).le).trans_eq (by ring)
  have hBop_norm : ‖Bop‖ ≤ (d : ℝ) * ((E2₂ / σ ^ 2) / lam 0 ^ 2) := by
    have hE2₂_nn : 0 ≤ E2₂ := by
      by_cases hd : (Finset.univ : Finset (Fin d × Fin d)).Nonempty
      · obtain ⟨⟨j, l⟩, _⟩ := hd
        have hB := hBmat_le j l
        by_contra! hneg
        have : E2₂ / σ ^ 2 / lam 0 ^ 2 < 0 :=
          div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hneg (sq_pos_of_pos hσ_pos))
            (sq_pos_of_pos hlam0_pos)
        linarith [abs_nonneg (Bmat j l)]
      · dsimp only [E2₂, localMaxSecondOrderError]; rw [dite_eq_right hd]
    have hlam0' : 0 < lam 0 := hlam0_pos
    refine opNorm_le_mul_of_basis_entry_le Bop (by positivity) fun j l ↦ ?_
    rw [toEuclideanCLM_inner_basis]; exact hBmat_le j l
  let Φ (q : E d × E d) : E d →L[ℝ] E d :=
    Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) •
      ((innerSL ℝ (q.1 - x)).smulRight (q.1 - x) - (innerSL ℝ (q.2 - x)).smulRight (q.1 - x))
  have hJ2_eq : J ^ 2 = SigmaM.det * Real.exp (‖x - ψ 0‖ ^ 2 / σ ^ 2) := by
    dsimp only [J, h]
    rw [mul_pow, Real.sq_sqrt hSbar_pd.det_pos.le, ← Real.exp_nat_mul, mul_comm]
    congr 2; ring
  obtain ⟨hint_Φ, hCop_norm⟩ := cross_prod_op_bound hM_meas hU_meas hσ_pos hSbar_pd.det_pos.le
    hlam0_pos hZk_pos hμ_sq hμ1_int hmin_M hδ hJ2_eq
  let Cop : E d →L[ℝ] E d :=
    (J ^ 2 / (Zk ^ 2 * lam 0 ^ 2 * σ ^ 2)) • ∫ q in (M ×ˢ M) \ (U ×ˢ U), Φ q ∂(μ.prod μ)
  set T : E d →L[ℝ] E d := (1 / σ ^ 2) • posteriorCov μ σ x - P₀
  set s₁ : ℝ := (1 + T₀) ^ (-2 : ℤ)
  have hs1_eq : s₁ = ((1 + T₀) ^ 2)⁻¹ := by simp [s₁, zpow_neg]
  have hs1_le : |s₁| ≤ 4 := by
    rw [hs1_eq, abs_inv, abs_of_pos (sq_pos_of_pos h1T0_pos),
      inv_le_comm₀ (sq_pos_of_pos h1T0_pos) (by norm_num)]; nlinarith
  have hs1_sub_le : |s₁ - 1| ≤ 12 * ((E1₀ + localUpsilon σ SigmaM δ) / lam 0) := by
    have h2 : s₁ - 1 = -T₀ * (2 + T₀) / (1 + T₀) ^ 2 := by
      rw [hs1_eq]; field_simp [h1T0_pos.ne']; ring
    have hnum : |T₀ * (2 + T₀)| ≤ 3 * |T₀| := by
      rw [abs_mul, mul_comm 3 |T₀|]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hT0_half).1, (abs_le.mp hT0_half).2]
    have hsq_ge : (1 / 4 : ℝ) ≤ (1 + T₀) ^ 2 := by nlinarith
    have hcomb : |s₁ - 1| ≤ 12 * |T₀| := by
      rw [h2, abs_div, neg_mul, abs_neg, abs_of_pos (sq_pos_of_pos h1T0_pos),
        div_le_iff₀ (sq_pos_of_pos h1T0_pos)]
      exact hnum.trans (by nlinarith [hsq_ge, abs_nonneg T₀])
    exact hcomb.trans (mul_le_mul_of_nonneg_left hT0_le (by norm_num))
  have hint_exp := integrable_kernel_exp (μ := μ) x σ
  have hint_exp_jl := fun j l ↦ integrable_kernel_coord_mul hμ_sq σ j l
  have hint_exp_c := fun l ↦ integrable_kernel_coord hμ1_int σ l
  have hint_Gjl : ∀ j l : Fin d, Integrable (Gjl j l) (μ.prod μ) := fun j l ↦ by
    refine ((hint_exp_jl j l).mul_prod hint_exp |>.sub
      ((hint_exp_c j).mul_prod (hint_exp_c l))).congr (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Gjl, Pi.sub_apply]; rw [neg_add, add_div, Real.exp_add]; ring
  have hT_eq : T = s₁ • (Bop + Cop) + (s₁ - 1) • P₀ := by
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      ((opNorm_le_mul_of_basis_entry_le _ le_rfl fun j l ↦ ?_).trans_eq (mul_zero _))
      (norm_nonneg _)))
    rw [abs_nonpos_iff, sub_apply, inner_sub_right, sub_eq_zero]
    have hCop_entry : ⟪EuclideanSpace.single j (1 : ℝ), Cop (EuclideanSpace.single l 1)⟫ =
        (J ^ 2 / (Zk ^ 2 * lam 0 ^ 2 * σ ^ 2)) *
          ∫ q in (M ×ˢ M) \ (U ×ˢ U), Gjl j l q ∂(μ.prod μ) := by
      dsimp only [Cop]; rw [smul_apply, inner_smul_right]; congr 1
      let ev : (E d →L[ℝ] E d) →L[ℝ] ℝ := (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (E d) (EuclideanSpace.single l 1))
      change ev (∫ q in (M ×ˢ M) \ (U ×ˢ U), Φ q ∂(μ.prod μ)) = _
      rw [← ev.integral_comp_comm hint_Φ.integrableOn]
      refine setIntegral_congr_fun hMMU_meas fun q _ ↦ ?_
      simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_apply,
        sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_smul_right, inner_sub_right, Gjl]
      have hc (i : Fin d) (v : E d) : ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i := by
        rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
      have hcl (i : Fin d) (v w : E d) :
          ⟪v - w, EuclideanSpace.single i (1 : ℝ)⟫ = v i - w i := by
        rw [inner_sub_left, real_inner_comm, hc, real_inner_comm, hc]
      rw [hc j q.1, hc j x, hcl l q.1 x, hcl l q.2 x]; ring
    have hleft : ⟪EuclideanSpace.single j (1 : ℝ), T (EuclideanSpace.single l 1)⟫ =
        s₁ * (Bmat j l + (J ^ 2 / (Zk ^ 2 * lam 0 ^ 2 * σ ^ 2)) *
          ∫ q in (M ×ˢ M) \ (U ×ˢ U), Gjl j l q ∂(μ.prod μ)) +
        (s₁ - 1) * ⟪EuclideanSpace.single j (1 : ℝ), P₀ (EuclideanSpace.single l 1)⟫ := by
      rw [sub_apply, inner_sub_right, hcov_prod j l]
      have hG_split : ∫ q, Gjl j l q ∂(μ.prod μ) =
          (∫ q in U ×ˢ U, Gjl j l q ∂(μ.prod μ)) +
            ∫ q in (M ×ˢ M) \ (U ×ˢ U), Gjl j l q ∂(μ.prod μ) := by
        calc ∫ q, Gjl j l q ∂(μ.prod μ) = ∫ q in M ×ˢ M, Gjl j l q ∂(μ.prod μ) := by
              nth_rw 1 [← hμμ_M]
          _ = ∫ q in (U ×ˢ U) ∪ ((M ×ˢ M) \ (U ×ˢ U)), Gjl j l q ∂(μ.prod μ) := by
              rw [Set.union_sdiff_cancel (Set.prod_mono hUM hUM)]
          _ = _ := setIntegral_union disjoint_sdiff_self_right hMMU_meas
              (hint_Gjl j l).integrableOn (hint_Gjl j l).integrableOn
      set I := ∫ z in V ×ˢ V, barF2 ψ lam x j l z * Real.exp (-(h z.1 + h z.2) / σ ^ 2) ∂volume
      have hGUU := chart_prod_integral_barF2_eq hV_open hψ_diff hψ_inj hψ_imm hU_eq hμ_U
        hρ_nn hρ_cont hint_exp hint_exp_jl hint_exp_c j l
      have hGUU' : ∫ q in U ×ˢ U, Gjl j l q ∂(μ.prod μ) = I := hGUU
      obtain ⟨_, _, hcoeff⟩ := laplaceSecondOrderCoeff_barF2_eq hV_open h0V
        (hψ_cd.of_le (by norm_num)) hlam_cd j l hSbar_pd.isHermitian.isSymm
      have hB_def : Bmat j l = ((J ^ 2 / Zk ^ 2) * I) / (lam 0 ^ 2 * σ ^ 2) -
          ⟪EuclideanSpace.single j (1 : ℝ), P₀ (EuclideanSpace.single l 1)⟫ := by
        dsimp only [Bmat, Matrix.of_apply, lam]; rw [hcoeff]
        change ((J ^ 2 / Zk ^ 2) * I - _) / _ = _
        field_simp [hlam0_pos.ne', hσ_pos.ne']; ring
      rw [hG_split, hGUU', hB_def, hs1_eq]; dsimp only [lam]
      field_simp [hlam0_pos.ne', h1T0_pos.ne', hσ_pos.ne', hZk_pos.ne']; ring
    have hRHS : ⟪EuclideanSpace.single j (1 : ℝ),
        (s₁ • (Bop + Cop) + (s₁ - 1) • P₀) (EuclideanSpace.single l 1)⟫ =
        s₁ * (Bmat j l + (J ^ 2 / (Zk ^ 2 * lam 0 ^ 2 * σ ^ 2)) *
          ∫ q in (M ×ˢ M) \ (U ×ˢ U), Gjl j l q ∂(μ.prod μ)) +
        (s₁ - 1) * ⟪EuclideanSpace.single j (1 : ℝ), P₀ (EuclideanSpace.single l 1)⟫ := by
      rw [add_apply, inner_add_right, smul_apply, inner_smul_right, add_apply, inner_add_right,
        toEuclideanCLM_inner_basis, hCop_entry]
      congr 1; rw [smul_apply, inner_smul_right]
    rw [hleft, hRHS]
  rw [hT_eq]
  have hnorm_BC : ‖s₁ • (Bop + Cop)‖ ≤ |s₁| * (‖Bop‖ + ‖Cop‖) := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (norm_add_le Bop Cop)
      (abs_nonneg _)
  have hnorm_P : ‖(s₁ - 1) • P₀‖ ≤ 12 * ((E1₀ + localUpsilon σ SigmaM δ) / lam 0) * ‖P₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hs1_sub_le (norm_nonneg _)
  have h4B : |s₁| * (‖Bop‖ + ‖Cop‖) ≤ 4 * (d : ℝ) * (E2₂ / σ ^ 2) / lam 0 ^ 2 +
      4 * (SigmaM.det / Zk ^ 2 * Real.exp (-δ / (2 * σ ^ 2)) *
        (centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2)) / (lam 0 ^ 2 * σ ^ 2) := by
    calc |s₁| * (‖Bop‖ + ‖Cop‖)
        ≤ 4 * ((d : ℝ) * ((E2₂ / σ ^ 2) / lam 0 ^ 2) +
            (SigmaM.det / Zk ^ 2 * Real.exp (-δ / (2 * σ ^ 2)) *
              (centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2)) / (lam 0 ^ 2 * σ ^ 2)) :=
          mul_le_mul hs1_le (add_le_add hBop_norm hCop_norm) (by positivity) (by norm_num)
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add (hnorm_BC.trans h4B) hnorm_P)

/-! ### 3. Appendix E.2 Theorem 17: Explicit Local Bounds -/

/-- Pointwise explicit-constant local score projection and covariance Jacobian estimate at a fixed
noise scale $\sigma > 0$ satisfying the Laplace thresholds and denominator stability bound. -/
theorem localScoreProjectionJacobian_at {d k : ℕ}
    {M U : Set (EuclideanSpace ℝ (Fin d))} (hUM : U ⊆ M) (hM_meas : MeasurableSet M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ_supp : μ Mᶜ = 0)
    {V : Set (EuclideanSpace ℝ (Fin k))} (hV_open : IsOpen V) {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin k)) r ⊆ V)
    {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    (hψ_cd : ContDiffOn ℝ 3 ψ V) (hψ_inj : InjOn ψ V)
    (hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z)) (hU_eq : U = ψ '' V)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ_U : μ.restrict U = (manifoldVolume k U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)))
    (hρ_nn : ∀ y ∈ U, 0 ≤ ρ y) (hρ_cont : ContinuousOn ρ U)
    (hρψ_cd : ContDiffOn ℝ 2 (ρ ∘ ψ) V) (hρp_pos : 0 < ρ (ψ 0))
    {x : EuclideanSpace ℝ (Fin d)} (hμ_sq : Integrable (fun y ↦ ‖y - x‖ ^ 2) μ)
    (hmin_M : ∀ y ∈ M, ‖x - ψ 0‖ ≤ ‖x - y‖)
    {δ : ℝ} (hδ : ∀ y ∈ M \ U, δ ≤ ‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2)
    {η C c Δ lamMin : ℝ} (hη : 0 < η) (hηr : η ≤ r) (hC : 0 < C) (hc : 0 < c) (hΔ : 0 < Δ)
    (hlamMin : 0 < lamMin)
    (hlam_eig : ∀ w : EuclideanSpace ℝ (Fin k), lamMin * ‖w‖ ^ 2 ≤
      ⟪w, (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).toEuclideanLin w⟫)
    (hquad : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      c * ‖z‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      Δ ≤ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2)
    (hrem_h : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      |laplaceSecondRemainder (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) z| ≤ C * ‖z‖ ^ 3)
    (hrem_f0 : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      |laplaceFirstRemainder (localPullbackDensity ψ ρ) z| ≤ C * ‖z‖)
    (hrem_f1 : ∀ l : Fin d, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      |laplaceFirstRemainder (fun z ↦ localPullbackDensity ψ ρ z * (ψ z l - x l)) z| ≤ C * ‖z‖)
    (hrem_f2 : ∀ j l : Fin d, ∀ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
      Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < η →
      |laplaceSecondRemainder (barF2 ψ (localPullbackDensity ψ ρ) x j l) z| ≤
        C * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2))
    {σ : ℝ} (hσ_1 : σ ∈ Ioo 0 (laplaceSigmaBar η C))
    (hσ_2 : σ ∈ Ioo 0 (laplaceSecondSigmaBar η C))
    (hT0_half :
      (laplaceFirstOrderError k
          (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).det r c Δ C lamMin
          (localPullbackDensity ψ ρ 0) (∫ z in V, ‖localPullbackDensity ψ ρ z‖) σ +
        localUpsilon σ (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0) δ) /
        localPullbackDensity ψ ρ 0 ≤ 1 / 2) :
    let h : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    let SigmaM := hessianMatrix h 0
    let lam := localPullbackDensity ψ ρ
    let p := ψ 0
    let P₀ := localTangentApproxProj ψ x
    let E1₀ : ℝ :=
      laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0) (∫ z in V, ‖lam z‖) σ
    let E1₁ : ℝ :=
      if h0 : (Finset.univ : Finset (Fin d)).Nonempty then
        Finset.univ.sup' h0 fun l ↦
          laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0 * (ψ 0 l - x l))
            (∫ z in V, ‖lam z * (ψ z l - x l)‖) σ
      else 0
    let E2₂ : ℝ :=
      if h0 : (Finset.univ : Finset (Fin d × Fin d)).Nonempty then
        Finset.univ.sup' h0 fun p ↦
          laplaceSecondOrderError k SigmaM.det r c Δ C lamMin
            (whitenedProdHessianNorm (barF2 ψ lam x p.1 p.2) h)
            (∫ z in V ×ˢ V, ‖barF2 ψ lam x p.1 p.2 z‖) σ
      else 0
    ‖posteriorMean μ σ x - p‖ ≤
      2 * (E1₀ * ‖p - x‖ + Real.sqrt d * E1₁ +
        (‖p - x‖ + centeredMoment μ x 1) * localUpsilon σ SigmaM δ) / lam 0 ∧
    ‖(1 / σ ^ 2) • posteriorCov μ σ x - P₀‖ ≤
      4 * (d : ℝ) * (E2₂ / σ ^ 2) / lam 0 ^ 2 +
        4 * (SigmaM.det / gaussianNormConst k σ ^ 2 * Real.exp (-δ / (2 * σ ^ 2)) *
          (centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2)) / (lam 0 ^ 2 * σ ^ 2) +
        12 * ((E1₀ + localUpsilon σ SigmaM δ) / lam 0) * ‖P₀‖ := by
  intro h SigmaM lam p P₀ E1₀ E1₁ E2₂
  have h0V : (0 : E k) ∈ V := hball_sub (Metric.mem_ball_self hr)
  have hψ_diff : ∀ z ∈ V, DifferentiableAt ℝ ψ z := fun z hz ↦
    (hψ_cd.contDiffAt (hV_open.mem_nhds hz)).differentiableAt (by norm_num)
  have hψ_cont : ContinuousOn ψ V := fun z hz ↦ (hψ_diff z hz).continuousAt.continuousWithinAt
  have hU_meas : MeasurableSet U := hU_eq ▸ measurableSet_image_of_isOpen hV_open hψ_cont
  have hmin_V : ∀ z ∈ V, ‖x - ψ 0‖ ≤ ‖x - ψ z‖ := fun z hz ↦
    hmin_M (ψ z) (hUM (hU_eq ▸ ⟨z, hz, rfl⟩))
  obtain ⟨hgrad_h, _⟩ := hessianMatrix_half_norm_sub_comp_zero hV_open h0V
    (hψ_cd.of_le (by norm_num)) hmin_V
  have hh_cd3 : ContDiffOn ℝ 3 h V :=
    contDiffOn_const.mul ((((hψ_cd.sub contDiffOn_const).norm_sq ℝ).congr fun z _ ↦ by
      rw [norm_sub_rev]))
  have hh_at2 : ContDiffAt ℝ 2 h 0 := (hh_cd3.of_le (by norm_num)).contDiffAt (hV_open.mem_nhds h0V)
  have hSbar_pd : SigmaM.PosDef :=
    (posDef_hessianMatrix_of_quadraticGrowth hh_at2 hgrad_h hη hC.le hc hrem_h hquad).2
  obtain ⟨hnd_cd, hnd_pos⟩ := contDiffOn_normDet_fderiv hV_open hψ_cd hψ_imm
  have hlam_cd : ContDiffOn ℝ 2 lam V := hnd_cd.mul hρψ_cd
  have hlam0_pos : 0 < lam 0 := mul_pos (hnd_pos 0 h0V) hρp_pos
  have hlam_nn : ∀ z ∈ V, 0 ≤ lam z := fun z hz ↦
    mul_nonneg (hnd_pos z hz).le (hρ_nn (ψ z) (hU_eq ▸ ⟨z, hz, rfl⟩))
  have hμ1_int : Integrable (fun y ↦ ‖y - x‖) μ := integrable_norm_sub_of_sq hμ_sq
  have hcov := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E d → F} ↦
    integrableOn_and_integral_chart hV_open hψ_diff hψ_inj hψ_imm hU_eq hμ_U hρ_nn hρ_cont g
  have hf0_int : IntegrableOn lam V volume := by
    simpa [lam, smul_eq_mul, mul_one] using
      (hcov (g := fun _ : E d ↦ (1 : ℝ))).1.mp (integrable_const (1 : ℝ)).integrableOn
  have hf1l_int : ∀ l : Fin d, IntegrableOn (fun z ↦ lam z * (ψ z l - x l)) V volume := fun l ↦ by
    have hint_l : IntegrableOn (fun y : E d ↦ y l - x l) U μ :=
      (hμ1_int.mono' ((EuclideanSpace.proj l).continuous.comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ abs_coord_sub_le y x l |>.trans_eq'
          (Real.norm_eq_abs _))).integrableOn
    simpa [lam, smul_eq_mul] using (hcov (g := fun y : E d ↦ y l - x l)).1.mp hint_l
  have hf2_int : ∀ j l : Fin d, IntegrableOn (barF2 ψ lam x j l) (V ×ˢ V) volume := fun j l ↦ by
    have ha_v : IntegrableOn (fun z : E k ↦ lam z * ‖ψ z - x‖ ^ 2) V volume := by
      simpa [lam, smul_eq_mul] using (hcov (g := fun y : E d ↦ ‖y - x‖ ^ 2)).1.mp hμ_sq.integrableOn
    have hb_v : IntegrableOn (fun z : E k ↦ lam z * ‖ψ z - x‖) V volume := by
      simpa [lam, smul_eq_mul] using (hcov (g := fun y : E d ↦ ‖y - x‖)).1.mp hμ1_int.integrableOn
    have hprod1 : IntegrableOn (fun z : E2 k ↦ (lam z.1 * ‖ψ z.1 - x‖ ^ 2) * lam z.2)
        (V ×ˢ V) volume := by
      rw [Measure.volume_eq_prod]; change Integrable _ ((volume.prod volume).restrict (V ×ˢ V))
      rw [← Measure.prod_restrict]; exact ha_v.mul_prod hf0_int
    have hprod2 : IntegrableOn (fun z : E2 k ↦ (lam z.1 * ‖ψ z.1 - x‖) * (lam z.2 * ‖ψ z.2 - x‖))
        (V ×ˢ V) volume := by
      rw [Measure.volume_eq_prod]; change Integrable _ ((volume.prod volume).restrict (V ×ˢ V))
      rw [← Measure.prod_restrict]; exact hb_v.mul_prod hb_v
    have hcont_f2 : ContinuousOn (barF2 ψ lam x j l) (V ×ˢ V) := by
      have hfst : ContinuousOn Prod.fst (V ×ˢ V) := continuous_fst.continuousOn
      have hsnd : ContinuousOn Prod.snd (V ×ˢ V) := continuous_snd.continuousOn
      have hc_lam := (hlam_cd.continuousOn.comp hfst (fun _ hz ↦ hz.1)).mul
        (hlam_cd.continuousOn.comp hsnd (fun _ hz ↦ hz.2))
      have hc_coord : ∀ m : Fin d, ContinuousOn (fun z : E k ↦ ψ z m - x m) V := fun m ↦
        ((EuclideanSpace.proj m).continuous.comp_continuousOn hψ_cont).sub continuousOn_const
      exact hc_lam.mul (((hc_coord j |>.comp hfst (fun _ hz ↦ hz.1)).mul
        (hc_coord l |>.comp hfst (fun _ hz ↦ hz.1))).sub
        ((hc_coord j |>.comp hfst (fun _ hz ↦ hz.1)).mul
          (hc_coord l |>.comp hsnd (fun _ hz ↦ hz.2))))
    refine (hprod1.add hprod2).mono' (hcont_f2.aestronglyMeasurable
      (hV_open.prod hV_open).measurableSet) (ae_restrict_of_forall_mem
      (hV_open.prod hV_open).measurableSet fun z hz ↦ ?_)
    rw [Real.norm_eq_abs, barF2_def, abs_mul,
      abs_of_nonneg (mul_nonneg (hlam_nn z.1 hz.1) (hlam_nn z.2 hz.2))]
    have htri : |(ψ z.1 j - x j) * (ψ z.1 l - x l) - (ψ z.1 j - x j) * (ψ z.2 l - x l)| ≤
        ‖ψ z.1 - x‖ ^ 2 + ‖ψ z.1 - x‖ * ‖ψ z.2 - x‖ := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact (mul_le_mul (abs_coord_sub_le _ _ j) (abs_coord_sub_le _ _ l)
          (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm
      · rw [abs_mul]; exact mul_le_mul (abs_coord_sub_le _ _ j) (abs_coord_sub_le _ _ l)
          (abs_nonneg _) (norm_nonneg _)
    simp only [Pi.add_apply]
    calc lam z.1 * lam z.2 *
          |(ψ z.1 j - x j) * (ψ z.1 l - x l) - (ψ z.1 j - x j) * (ψ z.2 l - x l)|
        ≤ lam z.1 * lam z.2 * (‖ψ z.1 - x‖ ^ 2 + ‖ψ z.1 - x‖ * ‖ψ z.2 - x‖) :=
          mul_le_mul_of_nonneg_left htri (mul_nonneg (hlam_nn z.1 hz.1) (hlam_nn z.2 hz.2))
      _ = lam z.1 * ‖ψ z.1 - x‖ ^ 2 * lam z.2 + lam z.1 * ‖ψ z.1 - x‖ * (lam z.2 * ‖ψ z.2 - x‖) :=
          by ring
  obtain ⟨hS0_chart, hlap0, hD_eq, hT0_le, hinv_Dnorm⟩ := local_denom_split hUM hM_meas hU_meas
    hμ_supp hV_open hr hball_sub hψ_diff hψ_inj hψ_imm hU_eq hμ_U hρ_nn hρ_cont hδ hη hηr hC hc
    hΔ hlamMin hlam_eig hquad hsep hrem_h hrem_f0 hh_cd3 hgrad_h hlam_cd hlam0_pos hf0_int hσ_1
  set Zk := gaussianNormConst k σ; set Zd := gaussianNormConst d σ
  set J : ℝ := Real.exp (h 0 / σ ^ 2) * Real.sqrt SigmaM.det
  set T₀ : ℝ := ((J / Zk) * (Zd * blurredDensity μ σ x) - lam 0) / lam 0
  have hT0_half' : |T₀| ≤ 1 / 2 := hT0_le.trans hT0_half
  have h1T0_pos : 0 < 1 + T₀ := by linarith [(abs_le.mp hT0_half').1]
  have h1T0_inv : (1 + T₀)⁻¹ ≤ 2 :=
    (inv_le_comm₀ h1T0_pos (by norm_num)).mpr (by linarith [(abs_le.mp hT0_half').1])
  have hinv_Dnorm' : (blurredDensity μ σ x)⁻¹ * Zd⁻¹ = (J / Zk) * (lam 0 * (1 + T₀))⁻¹ := by
    rw [hinv_Dnorm, hD_eq]
  exact ⟨local_mean_sub_bound hUM hM_meas hU_meas hμ_supp hV_open hr hball_sub hψ_cd hψ_inj hψ_imm
      hU_eq hμ_U hρ_nn hρ_cont hμ1_int hδ hη hηr hC hc hΔ hlamMin hlam_eig hquad hsep hrem_h
      hrem_f1 hh_cd3 hgrad_h hlam_cd hlam0_pos hf1l_int hσ_1 hS0_chart hlap0
      h1T0_pos h1T0_inv hinv_Dnorm',
    local_cov_sub_bound hUM hM_meas hU_meas hμ_supp hV_open hr hball_sub hψ_cd hψ_inj hψ_imm hU_eq
      hμ_U hρ_nn hρ_cont hμ_sq hμ1_int hmin_M hδ hη hηr hC hc hΔ hlamMin hlam_eig hquad hsep hrem_h
      hrem_f2 hh_cd3 hgrad_h hSbar_pd hlam_cd hlam0_pos hf2_int hσ_2 hT0_half' hT0_le hinv_Dnorm'⟩

/-- Explicit-constant local score projection and covariance Jacobian theorem (Appendix E.2
Theorem 17, `thm:projectionScoreJacobian`), valid for all intrinsic dimensions `0 ≤ k ≤ d` and
recording the repaired `(M × M) \ (U × U)` cross-term decay `exp (-δ / (2σ²))`. -/
theorem localScoreProjectionJacobian_explicit {d k : ℕ}
    {M U : Set (EuclideanSpace ℝ (Fin d))} (hUM : U ⊆ M) (hM_meas : MeasurableSet M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ_supp : μ Mᶜ = 0)
    {V : Set (EuclideanSpace ℝ (Fin k))} (hV_open : IsOpen V) {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin k)) r ⊆ V)
    {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    (hψ_cd : ContDiffOn ℝ 3 ψ V) (hψ_inj : InjOn ψ V)
    (hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z)) (hU_eq : U = ψ '' V)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ_U : μ.restrict U = (manifoldVolume k U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)))
    (hρ_nn : ∀ y ∈ U, 0 ≤ ρ y) (hρ_cont : ContinuousOn ρ U)
    (hρψ_cd : ContDiffOn ℝ 2 (ρ ∘ ψ) V) (hρp_pos : 0 < ρ (ψ 0))
    {x : EuclideanSpace ℝ (Fin d)} (hμ_sq : Integrable (fun y ↦ ‖y - x‖ ^ 2) μ)
    (hmin_M : ∀ y ∈ M, ‖x - ψ 0‖ ≤ ‖x - y‖)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ : ∀ y ∈ M \ U, δ ≤ ‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2)
    {η C c Δ lamMin : ℝ} (hη : 0 < η) (hηr : η ≤ r) (hC : 0 < C) (hc : 0 < c) (hΔ : 0 < Δ)
    (hlamMin : 0 < lamMin)
    (hlam_eig : ∀ w : EuclideanSpace ℝ (Fin k), lamMin * ‖w‖ ^ 2 ≤
      ⟪w, (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).toEuclideanLin w⟫)
    (hquad : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      c * ‖z‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      Δ ≤ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2)
    (hrem_h : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      |laplaceSecondRemainder (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) z| ≤ C * ‖z‖ ^ 3)
    (hrem_f0 : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      |laplaceFirstRemainder (localPullbackDensity ψ ρ) z| ≤ C * ‖z‖)
    (hrem_f1 : ∀ l : Fin d, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      |laplaceFirstRemainder (fun z ↦ localPullbackDensity ψ ρ z * (ψ z l - x l)) z| ≤ C * ‖z‖)
    (hrem_f2 : ∀ j l : Fin d, ∀ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
      Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < η →
      |laplaceSecondRemainder (barF2 ψ (localPullbackDensity ψ ρ) x j l) z| ≤
        C * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2)) :
    let h : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    let SigmaM := hessianMatrix h 0
    let lam := localPullbackDensity ψ ρ
    let p := ψ 0
    let P₀ := localTangentApproxProj ψ x
    let E1₀ : ℝ → ℝ := fun σ ↦
      laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0) (∫ z in V, ‖lam z‖) σ
    let E1₁ : ℝ → ℝ := fun σ ↦
      if h0 : (Finset.univ : Finset (Fin d)).Nonempty then
        Finset.univ.sup' h0 fun l ↦
          laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0 * (ψ 0 l - x l))
            (∫ z in V, ‖lam z * (ψ z l - x l)‖) σ
      else 0
    let E2₂ : ℝ → ℝ := fun σ ↦
      if h0 : (Finset.univ : Finset (Fin d × Fin d)).Nonempty then
        Finset.univ.sup' h0 fun p ↦
          laplaceSecondOrderError k SigmaM.det r c Δ C lamMin
            (whitenedProdHessianNorm (barF2 ψ lam x p.1 p.2) h)
            (∫ z in V ×ˢ V, ‖barF2 ψ lam x p.1 p.2 z‖) σ
      else 0
    ∃ σBar > 0, σBar ≤ min (laplaceSigmaBar η C) (laplaceSecondSigmaBar η C) ∧
      ∀ σ ∈ Ioo 0 σBar,
        ‖posteriorMean μ σ x - p‖ ≤
          2 * (E1₀ σ * ‖p - x‖ + Real.sqrt d * E1₁ σ +
            (‖p - x‖ + centeredMoment μ x 1) * localUpsilon σ SigmaM δ) / lam 0 ∧
        ‖(1 / σ ^ 2) • posteriorCov μ σ x - P₀‖ ≤
          4 * (d : ℝ) * (E2₂ σ / σ ^ 2) / lam 0 ^ 2 +
            4 * (SigmaM.det / gaussianNormConst k σ ^ 2 * Real.exp (-δ / (2 * σ ^ 2)) *
              (centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2)) / (lam 0 ^ 2 * σ ^ 2) +
            12 * ((E1₀ σ + localUpsilon σ SigmaM δ) / lam 0) * ‖P₀‖ := by
  intro h SigmaM lam p P₀ E1₀ E1₁ E2₂
  have hE1_lim : Tendsto E1₀ (𝓝[>] 0) (𝓝 0) := by
    have hlog_lim : Tendsto (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have h64 : Tendsto (fun σ : ℝ ↦ 64 * σ ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝 0) := by
        have h0 : ContinuousAt (fun σ : ℝ ↦ 64 * σ ^ ((1 : ℝ) / 4)) 0 :=
          continuousAt_const.mul (ContinuousAt.rpow continuousAt_id continuousAt_const
            (Or.inr (by norm_num)))
        simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)] using
          h0.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h64
        (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun σ hσ ↦
          mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3))
        (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun σ hσ ↦
          mul_abs_log_cube_le_rpow_quarter hσ.1 hσ.2)
    exact (laplaceFirstOrderError_isBigO k SigmaM.det r c Δ C lamMin (lam 0) (∫ z in V, ‖lam z‖)
      hr hc hΔ hlamMin).trans_tendsto hlog_lim
  have hT0_ev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), (E1₀ σ + localUpsilon σ SigmaM δ) / lam 0 ≤ 1 / 2 :=
    ((hE1_lim.add (localUpsilon_tendsto_zero SigmaM hδ_pos)).div_const (lam 0)).eventually
      (Iic_mem_nhds (by rw [zero_add, zero_div]; norm_num))
  obtain ⟨σ₁, hσ₁, hT0_Ioo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hT0_ev
  set σBar0 := min (laplaceSigmaBar η C) (laplaceSecondSigmaBar η C)
  have hσBar0 : 0 < σBar0 := lt_min (laplaceSigmaBar_pos hη hC) (laplaceSecondSigmaBar_pos hη hC)
  refine ⟨min σBar0 σ₁, lt_min hσBar0 hσ₁, min_le_left _ _, fun σ hσ ↦ ?_⟩
  have hσ_1 : σ ∈ Ioo 0 (laplaceSigmaBar η C) :=
    ⟨hσ.1, lt_of_lt_of_le hσ.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hσ_2 : σ ∈ Ioo 0 (laplaceSecondSigmaBar η C) :=
    ⟨hσ.1, lt_of_lt_of_le hσ.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hT0_half : (E1₀ σ + localUpsilon σ SigmaM δ) / lam 0 ≤ 1 / 2 :=
    hT0_Ioo ⟨hσ.1, lt_of_lt_of_le hσ.2 (min_le_right _ _)⟩
  exact localScoreProjectionJacobian_at hUM hM_meas hμ_supp hV_open hr hball_sub hψ_cd hψ_inj
    hψ_imm hU_eq hμ_U hρ_nn hρ_cont hρψ_cd hρp_pos hμ_sq hmin_M hδ hη hηr hC hc hΔ hlamMin
    hlam_eig hquad hsep hrem_h hrem_f0 hrem_f1 hrem_f2 hσ_1 hσ_2 hT0_half

end

end Papers.arxiv_2509_23357
