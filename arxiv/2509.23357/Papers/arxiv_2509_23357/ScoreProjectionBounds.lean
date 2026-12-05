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

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2509_23357.ScoreProjectionLocal
public import Papers.arxiv_2509_23357.SteinScore

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Appendix E.2 Errata and Appendix E.3 Uniform Monge-Chart Laplace Bounds

Formalizes the two Appendix E.2 Theorem 17 errata counterexamples (`thm:projectionScoreJacobian`,
lines 1663–1866) and Appendix E.3 uniform Monge-chart Laplace bounds
(`sec:manifoldParametersLaplaceBound`, lines 1868–1989) of `arXiv:2509.23357v2` inside
`namespace Papers.«arxiv-2509.23357»` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace Topology

noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev E2 (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-! ### 1. Private Calculus, Chart, Matrix, and Measure Helpers -/

private lemma norm_fd1 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {z : X} {C : ℝ}
    (h : ‖iteratedFDeriv ℝ 1 f z‖ ≤ C) : ‖fderiv ℝ f z‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_one] using h

private lemma norm_fd2 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {z : X} {C : ℝ}
    (h : ‖iteratedFDeriv ℝ 2 f z‖ ≤ C) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C := by
  rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ)] at h; exact norm_fd1 h

private lemma norm_fd3 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {z : X} {C : ℝ}
    (h : ‖iteratedFDeriv ℝ 3 f z‖ ≤ C) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ C := by
  rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ)] at h; exact norm_fd2 h

private lemma fd2_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {z : X} {C : ℝ}
    (h : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C) : ‖iteratedFDeriv ℝ 2 f z‖ ≤ C := by
  rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_one]; exact h

private lemma comp_c2_bounds {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} {W : Set Y} (hU : IsOpen U) (hW : IsOpen W) {f : Y → Z} {g : X → Y}
    (hf : ContDiffOn ℝ 2 f W) (hg : ContDiffOn ℝ 2 g U) (hmap : MapsTo g U W)
    {Mf1 Mf2 Mg1 Mg2 : ℝ} (hMf1 : 0 ≤ Mf1) (hMf2 : 0 ≤ Mf2) (hMg1 : 0 ≤ Mg1) (hMg2 : 0 ≤ Mg2)
    (hf1 : ∀ y ∈ W, ‖fderiv ℝ f y‖ ≤ Mf1) (hf2 : ∀ y ∈ W, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ Mf2)
    (hg1 : ∀ z ∈ U, ‖fderiv ℝ g z‖ ≤ Mg1) (hg2 : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Mg2) :
    ∀ z ∈ U, ‖fderiv ℝ (f ∘ g) z‖ ≤ Mf1 * Mg1 ∧
      ‖fderiv ℝ (fderiv ℝ (f ∘ g)) z‖ ≤ Mf2 * Mg1 ^ 2 + Mf1 * Mg2 := by
  intro z hz
  have hfa : ContDiffAt ℝ 2 f (g z) := hf.contDiffAt (hW.mem_nhds (hmap hz))
  have hga : ContDiffAt ℝ 2 g z := hg.contDiffAt (hU.mem_nhds hz)
  refine ⟨?_, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_⟩
  · rw [fderiv_comp z (hfa.differentiableAt (by decide)) (hga.differentiableAt (by decide))]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hf1 _ (hmap hz)) (hg1 z hz)
      (norm_nonneg _) hMf1)
  · rw [TauCeti.fderiv_fderiv_comp_apply hfa hga v w]
    have hg_v := (ContinuousLinearMap.le_opNorm (fderiv ℝ g z) v).trans
      (mul_le_mul_of_nonneg_right (hg1 z hz) (norm_nonneg v))
    have hg_w := (ContinuousLinearMap.le_opNorm (fderiv ℝ g z) w).trans
      (mul_le_mul_of_nonneg_right (hg1 z hz) (norm_nonneg w))
    have h1 := (opNorm_bilin_le (hf2 _ (hmap hz)) _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hg_v hMf2) hg_w (norm_nonneg _) (by positivity))
    have h2 := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hf1 _ (hmap hz)) (opNorm_bilin_le (hg2 z hz) v w) (norm_nonneg _) hMf1)
    have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
    refine hsum.trans_eq ?_; ring

private lemma mul_c2_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) {u v : X → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    {Mu0 Mu1 Mu2 Mv0 Mv1 Mv2 : ℝ} (hMu0 : 0 ≤ Mu0) (hMu1 : 0 ≤ Mu1) (hMu2 : 0 ≤ Mu2)
    (hMv0 : 0 ≤ Mv0) (hMv1 : 0 ≤ Mv1) (hMv2 : 0 ≤ Mv2)
    (hu0 : ∀ z ∈ U, |u z| ≤ Mu0) (hu1 : ∀ z ∈ U, ‖fderiv ℝ u z‖ ≤ Mu1)
    (hu2 : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ Mu2)
    (hv0 : ∀ z ∈ U, |v z| ≤ Mv0) (hv1 : ∀ z ∈ U, ‖fderiv ℝ v z‖ ≤ Mv1)
    (hv2 : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ v) z‖ ≤ Mv2) :
    ∀ z ∈ U, |u z * v z| ≤ Mu0 * Mv0 ∧ ‖fderiv ℝ (u * v) z‖ ≤ Mu0 * Mv1 + Mv0 * Mu1 ∧
      ‖fderiv ℝ (fderiv ℝ (u * v)) z‖ ≤ Mu0 * Mv2 + Mv0 * Mu2 + 2 * Mu1 * Mv1 := by
  intro z hz
  have hua := hu.contDiffAt (hU.mem_nhds hz); have hva := hv.contDiffAt (hU.mem_nhds hz)
  refine ⟨by rw [abs_mul]; exact mul_le_mul (hu0 z hz) (hv0 z hz) (abs_nonneg _) hMu0, ?_, ?_⟩
  · rw [((hua.differentiableAt (by decide)).hasFDerivAt.mul
      (hva.differentiableAt (by decide)).hasFDerivAt).fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hu0 z hz) (hv1 z hz) (norm_nonneg _) hMu0
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hv0 z hz) (hu1 z hz) (norm_nonneg _) hMv0
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
    rw [Real.norm_eq_abs, TauCeti.fderiv_fderiv_mul_apply hua hva a b]
    have hn : ∀ (f : X → ℝ) (Mf : ℝ) (w : X),
        ‖fderiv ℝ f z‖ ≤ Mf → |fderiv ℝ f z w| ≤ Mf * ‖w‖ := fun f Mf w hf ↦
      (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg w))
    have hv2ab : |fderiv ℝ (fderiv ℝ v) z a b| ≤ Mv2 * ‖a‖ * ‖b‖ := by
      simpa [Real.norm_eq_abs] using opNorm_bilin_le (hv2 z hz) a b
    have hu2ab : |fderiv ℝ (fderiv ℝ u) z a b| ≤ Mu2 * ‖a‖ * ‖b‖ := by
      simpa [Real.norm_eq_abs] using opNorm_bilin_le (hu2 z hz) a b
    have h1 := mul_le_mul (hu0 z hz) hv2ab (abs_nonneg _) hMu0
    have h2 := mul_le_mul (hv0 z hz) hu2ab (abs_nonneg _) hMv0
    have h3 := mul_le_mul (hn u Mu1 a (hu1 z hz)) (hn v Mv1 b (hv1 z hz)) (abs_nonneg _)
      (by positivity)
    have h4 := mul_le_mul (hn v Mv1 a (hv1 z hz)) (hn u Mu1 b (hu1 z hz)) (abs_nonneg _)
      (by positivity)
    rw [← abs_mul] at h1 h2 h3 h4
    have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
    refine hsum.trans_eq ?_; ring

private lemma integral_two_dirac {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (a b : E d) (f : E d → F) (ha : ‖f a‖ₑ < ⊤) (hb : ‖f b‖ₑ < ⊤) :
    ∫ y, f y ∂((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) =
      (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f b := by
  rw [integral_add_measure ((integrable_dirac ha).smul_measure (by norm_num))
    ((integrable_dirac hb).smul_measure (by norm_num)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; simp

private lemma mongeComp_props {d k : ℕ} {τ₀ M_bound : ℝ} {M : Set (E d)}
    (hM : InManifoldClass k 3 τ₀ M_bound M) {p : E d} (hp : p ∈ M)
    (e : E k ≃ₗᵢ[ℝ] tangentSubspace M p) {r : ℝ} (hr_le : r ≤ mongeRadius M M_bound) :
    let V : Set (E k) := Metric.ball 0 r
    let ψ : E k → E d := mongeChart M p ∘ e
    MapsTo e V (Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound)) ∧
    ContDiffOn ℝ 3 ψ V ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ w ∈ V, ‖iteratedFDeriv ℝ m ψ w‖ ≤ M_bound) ∧
    (∀ z ∈ V, Injective (fderiv ℝ ψ z)) ∧ ψ 0 = p := by
  intro V ψ
  have hmap : MapsTo e V (Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound)) :=
    fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right, e.norm_map]
      exact (mem_ball_zero_iff.mp hz).trans_le hr_le
  have hcd : ContDiffOn ℝ 3 ψ V :=
    ((hM.2.2.2.2.2.2 p hp).1.of_le (by norm_num)).comp e.contDiff.contDiffOn hmap
  refine ⟨hmap, hcd, fun m hm1 hm3 w hw ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · rw [e.norm_iteratedFDeriv_comp_right (mongeChart M p) w m]
    exact (hM.2.2.2.2.2.2 p hp).2 m hm1 hm3 (e w) (hmap hw)
  · have hmcd : DifferentiableAt ℝ (mongeChart M p) (e z) :=
      ((hM.2.2.2.2.2.2 p hp).1.contDiffAt (Metric.isOpen_ball.mem_nhds (hmap hz))).differentiableAt
        (by simp)
    let eL : E k →L[ℝ] tangentSubspace M p := e
    have hfd : fderiv ℝ ψ z = (fderiv ℝ (mongeChart M p) (e z)).comp eL := by
      dsimp only [ψ]; exact (hmcd.hasFDerivAt.comp z eL.hasFDerivAt).fderiv
    rw [hfd]; exact (injective_fderiv_mongeChart hM (by decide) hp (hmap hz)).comp e.injective
  · dsimp only [ψ]; rw [Function.comp_apply, map_zero, mongeChart_apply_zero hM (by decide) hp]

private lemma smoothDensity_cont {d k : ℕ} {r : ℕ∞ω} {M : Set (E d)} {μ : Measure (E d)}
    {ρ : E d → ℝ} (hμ : HasSmoothManifoldDensity k r M μ ρ) : ContinuousOn ρ M := fun y hy ↦ by
  obtain ⟨U, hU, hyU, g, hg, heq⟩ := hμ.2.2 y hy
  refine ((hg.continuousOn.continuousAt (hU.mem_nhds hyU)).continuousWithinAt).congr_of_eventuallyEq
    ?_ (heq ⟨hy, hyU⟩)
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hyU), self_mem_nhdsWithin] with w hwU hwM
  exact heq ⟨hwM, hwU⟩

private lemma opNorm_prodHessianMatrix_le {k : ℕ} {f : E2 k → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ‖fderiv ℝ (fderiv ℝ f) (0, 0)‖ ≤ C) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (prodHessianMatrix f (0, 0))‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  set Av := Matrix.toEuclideanCLM (𝕜 := ℝ) (prodHessianMatrix f (0, 0)) v
  by_cases hAv : Av = 0
  · rw [hAv, norm_zero]; positivity
  have hpe : ∀ u : EuclideanSpace ℝ (Fin k ⊕ Fin k),
      ‖EuclideanSpace.sumEquivProd (𝕜 := ℝ) u‖ ≤ ‖u‖ := fun u ↦ by
    set pu := EuclideanSpace.sumEquivProd (𝕜 := ℝ) u
    have hsq : ‖u‖ ^ 2 = ‖pu.1‖ ^ 2 + ‖pu.2‖ ^ 2 := by
      simp only [pu, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; rfl
    rw [Prod.norm_def, ← Real.sqrt_sq (norm_nonneg u), hsq]
    exact max_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
  have hsq : ‖Av‖ * ‖Av‖ ≤ C * ‖v‖ * ‖Av‖ := by
    rw [← sq, ← real_inner_self_eq_norm_sq Av]
    have h1 := inner_prodHessianMatrix_toEuclideanLin f (0, 0)
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) Av) (EuclideanSpace.sumEquivProd (𝕜 := ℝ) v)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)] at h1
    change ⟪Av, Av⟫ = _ at h1; rw [h1]
    calc fderiv ℝ (fderiv ℝ f) (0, 0) (EuclideanSpace.sumEquivProd (𝕜 := ℝ) Av)
          (EuclideanSpace.sumEquivProd (𝕜 := ℝ) v)
        ≤ ‖fderiv ℝ (fderiv ℝ f) (0, 0) (EuclideanSpace.sumEquivProd (𝕜 := ℝ) Av)
            (EuclideanSpace.sumEquivProd (𝕜 := ℝ) v)‖ := le_abs_self _
      _ ≤ C * ‖EuclideanSpace.sumEquivProd (𝕜 := ℝ) Av‖ *
            ‖EuclideanSpace.sumEquivProd (𝕜 := ℝ) v‖ := opNorm_bilin_le hf _ _
      _ ≤ C * ‖Av‖ * ‖v‖ := by gcongr <;> exact hpe _
      _ = C * ‖v‖ * ‖Av‖ := by ring
  exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hAv)

/-! ### 2. Appendix E.2 Errata Counterexamples -/

/-- Counterexample witnessing why Appendix E.2 Theorem 17(ii)'s literal `‖P₀‖`-multiplied tail
coefficient vanishes at intrinsic dimension `k = 0` (`P₀ = 0` and `barF2 ≡ 0`) while the scaled
posterior covariance error `(1 / σ ^ 2) • posteriorCov μ σ x - P₀` stays strictly positive for
every `σ > 0`. -/
theorem erratum_localScoreProjection_zeroDim :
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 (2 : ℝ))
    let ψ : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    IsProbabilityMeasure μ ∧ localTangentApproxProj ψ x = 0 ∧
      barF2 ψ (localPullbackDensity ψ (fun _ ↦ (1 / 2 : ℝ))) x 0 0 = 0 ∧
      ∀ {σ : ℝ}, 0 < σ → 0 < ‖(1 / σ ^ 2) • posteriorCov μ σ x - localTangentApproxProj ψ x‖ := by
  intro x μ ψ
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hP0 : localTangentApproxProj ψ x = 0 := by
    ext1 v; have hfd : fderiv ℝ ψ 0 = 0 := by ext w; simp [Subsingleton.elim w 0]
    simp [localTangentApproxProj_def, hfd]
  have hbar : barF2 ψ (localPullbackDensity ψ (fun _ ↦ (1 / 2 : ℝ))) x 0 0 = 0 := by
    ext z; simp [barF2_def, ψ]
  refine ⟨hprob, hP0, hbar, fun {σ} hσ ↦ ?_⟩
  rw [hP0, sub_zero]
  set e₀ : E 1 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hpos_inner : 0 < ⟪e₀, ((1 / σ ^ 2) • posteriorCov μ σ x) e₀⟫ := by
    set ν := posteriorMeasure μ σ x; set m := posteriorMean μ σ x
    have hint_tilt : Integrable (fun y : E 1 ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) μ :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
    have hint_outer : Integrable (fun y : E 1 ↦ (innerSL ℝ (y - m)).smulRight (y - m)) ν := by
      rw [show ν = posteriorMeasure μ σ x from rfl, posteriorMeasure_def,
        MeasureTheory.integrable_tilted_iff hint_tilt]
      exact ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num)).add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))
    let ev : (E 1 →L[ℝ] E 1) →L[ℝ] ℝ :=
      (innerSL ℝ e₀).comp (ContinuousLinearMap.apply ℝ (E 1) e₀)
    have hev_cov : ⟪e₀, posteriorCov μ σ x e₀⟫ = ∫ y, (y 0 - m 0) ^ 2 ∂ν := by
      change ev (∫ y, (innerSL ℝ (y - m)).smulRight (y - m) ∂ν) = _
      rw [← ev.integral_comp_comm hint_outer]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_right]
      have hy : ⟪y - m, e₀⟫ = y 0 - m 0 := by rw [PiLp.inner_apply]; simp [e₀]
      rw [hy, real_inner_comm, hy, sq]
    rw [smul_apply, inner_smul_right, hev_cov,
      integral_posteriorMeasure_eq (μ := μ) hσ x (fun y : E 1 ↦ (y 0 - m 0) ^ 2), smul_eq_mul,
      integral_two_dirac 0 (EuclideanSpace.single 0 (2 : ℝ)) _ eNorm_lt_top eNorm_lt_top]
    have hp_pos := blurredDensity_pos (μ := μ) hσ x
    set kmin := min (gaussianKernel 1 σ (x - 0))
      (gaussianKernel 1 σ (x - EuclideanSpace.single 0 2))
    have hmin_pos : 0 < kmin := lt_min (gaussianKernel_pos (d := 1) hσ.ne' (x - 0))
      (gaussianKernel_pos (d := 1) hσ.ne' (x - EuclideanSpace.single 0 (2 : ℝ)))
    have hsq_pos : 0 < (0 - m 0) ^ 2 + (2 - m 0) ^ 2 := by nlinarith [sq_nonneg (m 0 - 1)]
    have hsum_pos : 0 < (1 / 2 : ℝ) * (gaussianKernel 1 σ (x - 0) * (0 - m 0) ^ 2) +
        (1 / 2 : ℝ) * (gaussianKernel 1 σ (x - EuclideanSpace.single 0 (2 : ℝ)) *
          (2 - m 0) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_left (gaussianKernel 1 σ (x - 0))
        (gaussianKernel 1 σ (x - EuclideanSpace.single 0 2))) (sq_nonneg (0 - m 0))
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (gaussianKernel 1 σ (x - 0))
        (gaussianKernel 1 σ (x - EuclideanSpace.single 0 2))) (sq_nonneg (2 - m 0))
      have h3 : 0 < (1 / 2 : ℝ) * (kmin * ((0 - m 0) ^ 2 + (2 - m 0) ^ 2)) := by positivity
      dsimp only [kmin] at h3; linarith
    have h0_0 : (0 : E 1) 0 = 0 := rfl
    have h2_0 : (EuclideanSpace.single 0 (2 : ℝ) : E 1) 0 = 2 := by simp
    simp only [smul_eq_mul, h0_0, h2_0]
    exact mul_pos (one_div_pos.mpr (sq_pos_of_pos hσ)) (mul_pos (inv_pos.mpr hp_pos) hsum_pos)
  exact hpos_inner.trans_le ((real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ e₀) (norm_nonneg _)).trans_eq
      (by rw [he₀]; ring)))

/-- Counterexample witnessing why Appendix E.2 Theorem 17(ii) line 1839 requires the cross-term
decay $\exp(-\delta / (2\sigma^2))$ rather than $\exp(-\delta / \sigma^2)$ when one point lies in
`U` and the other lies in `M \ U`. -/
theorem erratum_localScoreProjection_crossTerm :
    let M : Set (EuclideanSpace ℝ (Fin 1)) := {0, EuclideanSpace.single 0 (2 : ℝ)}
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 (2 : ℝ))
    let ψ : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let δ : ℝ := 2
    (∀ y ∈ M \ U, δ ≤ ‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2) ∧
      ∀ {σ : ℝ}, σ ∈ Ioo 0 (1 / 2 : ℝ) →
        Real.exp (-‖x - ψ 0‖ ^ 2 / σ ^ 2) *
            (Real.exp (-δ / σ ^ 2) / gaussianNormConst 1 σ ^ 2) *
            (centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2) <
          ‖∫ q in (M ×ˢ M) \ (U ×ˢ U),
            ((gaussianNormConst 1 σ)⁻¹ ^ 2 *
              Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2))) •
                ((innerSL ℝ (q.1 - x)).smulRight (q.1 - x) -
                  (innerSL ℝ (q.1 - x)).smulRight (q.2 - x)) ∂(μ.prod μ)‖ := by
  intro M U x μ ψ δ
  have hx0_sq : ‖x - 0‖ ^ 2 = 1 / 4 := by rw [EuclideanSpace.real_norm_sq_eq]; norm_num [x]
  have hx2_sq : ‖x - EuclideanSpace.single 0 (2 : ℝ)‖ ^ 2 = 9 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]; norm_num [x]
  have hx0 : ‖(0 : E 1) - x‖ = 1 / 2 := by
    rw [norm_sub_rev]; exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith [hx0_sq])
  have hx2 : ‖EuclideanSpace.single 0 (2 : ℝ) - x‖ = 3 / 2 := by
    rw [norm_sub_rev]; exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith [hx2_sq])
  refine ⟨fun y hy ↦ ?_, fun {σ} hσ ↦ ?_⟩
  · rcases hy.1 with rfl | rfl
    · exact (hy.2 rfl).elim
    · dsimp only [δ, ψ]; linarith [hx0_sq, hx2_sq]
  · have hm1 : centeredMoment μ x 1 = 1 := by
      rw [centeredMoment_def]; simp only [pow_one]
      rw [integral_two_dirac 0 (EuclideanSpace.single 0 (2 : ℝ)) _ eNorm_lt_top eNorm_lt_top,
        hx0, hx2]; simp only [smul_eq_mul]; norm_num
    have hm2 : centeredMoment μ x 2 = 5 / 4 := by
      rw [centeredMoment_def,
        integral_two_dirac 0 (EuclideanSpace.single 0 (2 : ℝ)) _ eNorm_lt_top eNorm_lt_top]
      simp only [smul_eq_mul]; rw [norm_sub_rev 0 x, hx0_sq, norm_sub_rev _ x, hx2_sq]; norm_num
    let p₂ : E 1 := EuclideanSpace.single 0 (2 : ℝ)
    let Φ : E 1 × E 1 → E 1 →L[ℝ] E 1 := fun q ↦
      ((gaussianNormConst 1 σ)⁻¹ ^ 2 *
        Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2))) •
          ((innerSL ℝ (q.1 - x)).smulRight (q.1 - x) -
            (innerSL ℝ (q.1 - x)).smulRight (q.2 - x))
    let e₀ : E 1 := EuclideanSpace.single 0 (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hprob_μ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
    have hM_meas : MeasurableSet M := (measurableSet_singleton _).insert _
    have hU_meas : MeasurableSet U := measurableSet_singleton _
    have hμ_M : μ Mᶜ = 0 := by
      rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hM_meas.compl,
        Measure.dirac_apply' _ hM_meas.compl]
      simp [M]
    have hMM : (μ.prod μ).restrict (M ×ˢ M) = μ.prod μ := by
      rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_M)]
    have hμ_supp : (μ.prod μ) (M ×ˢ M)ᶜ = 0 := by
      have hc : (μ.prod μ) (M ×ˢ M)ᶜ = ((μ.prod μ).restrict (M ×ˢ M)) (M ×ˢ M)ᶜ := by rw [hMM]
      rw [hc, Measure.restrict_apply' (hM_meas.prod hM_meas)]; simp
    have hcont_Φ : Continuous Φ := (continuous_const.mul (Real.continuous_exp.comp
      ((((continuous_const.sub continuous_fst).norm.pow 2).add
        ((continuous_const.sub continuous_snd).norm.pow 2)).neg.div_const (2 * σ ^ 2)))).smul
      (Continuous.sub (((ContinuousLinearMap.smulRightL ℝ (E 1) (E 1)).continuous.comp
        ((innerSL ℝ).continuous.comp (continuous_fst.sub continuous_const))).clm_apply
        (continuous_fst.sub continuous_const))
      (((ContinuousLinearMap.smulRightL ℝ (E 1) (E 1)).continuous.comp
        ((innerSL ℝ).continuous.comp (continuous_fst.sub continuous_const))).clm_apply
        (continuous_snd.sub continuous_const)))
    have hint_Φ : Integrable Φ (μ.prod μ) := by
      refine Integrable.of_bound hcont_Φ.aestronglyMeasurable ((gaussianNormConst 1 σ)⁻¹ ^ 2 * 5) ?_
      filter_upwards [ae_iff.mpr hμ_supp] with q hq
      have hq1 : ‖q.1 - x‖ ≤ 3 / 2 := by
        rcases hq.1 with h1 | h1 <;> rw [h1] <;> [linarith [hx0]; linarith [hx2]]
      have hq2 : ‖q.2 - x‖ ≤ 3 / 2 := by
        rcases hq.2 with h2 | h2 <;> rw [h2] <;> [linarith [hx0]; linarith [hx2]]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      have hker : (gaussianNormConst 1 σ)⁻¹ ^ 2 *
          Real.exp (-(‖x - q.1‖ ^ 2 + ‖x - q.2‖ ^ 2) / (2 * σ ^ 2)) ≤
          (gaussianNormConst 1 σ)⁻¹ ^ 2 := mul_le_of_le_one_right (sq_nonneg _)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
          (by positivity)))
      have hns : ∀ v : E 1, ‖innerSL ℝ v‖ = ‖v‖ := fun v ↦ by
        have h : innerSL ℝ v = (InnerProductSpace.toDual ℝ (E 1) v : E 1 →L[ℝ] ℝ) :=
          ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply]
        rw [h, LinearIsometryEquiv.norm_map]
      have hdiff : ‖(innerSL ℝ (q.1 - x)).smulRight (q.1 - x) -
          (innerSL ℝ (q.1 - x)).smulRight (q.2 - x)‖ ≤ 5 := by
        refine (norm_sub_le _ _).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply, hns]
        nlinarith [norm_nonneg (q.1 - x), norm_nonneg (q.2 - x)]
      exact mul_le_mul hker hdiff (norm_nonneg _) (sq_nonneg _)
    let ev : (E 1 →L[ℝ] E 1) →L[ℝ] ℝ :=
      (innerSL ℝ e₀).comp (ContinuousLinearMap.apply ℝ (E 1) e₀)
    have hev_int : Integrable (fun q ↦ ev (Φ q)) (μ.prod μ) := ev.integrable_comp hint_Φ
    have hev_eq : ⟪e₀, (∫ q in (M ×ˢ M) \ (U ×ˢ U), Φ q ∂(μ.prod μ)) e₀⟫ =
        ∫ q, ev (Φ q) ∂(μ.prod μ) := by
      have h1 : ⟪e₀, (∫ q in (M ×ˢ M) \ (U ×ˢ U), Φ q ∂(μ.prod μ)) e₀⟫ =
          ∫ q in (M ×ˢ M) \ (U ×ˢ U), ev (Φ q) ∂(μ.prod μ) := by
        change ev (∫ q in (M ×ˢ M) \ (U ×ˢ U), Φ q ∂(μ.prod μ)) = _
        exact (ev.integral_comp_comm hint_Φ.integrableOn).symm
      have hU_sub : U ×ˢ U ⊆ M ×ˢ M := Set.prod_mono
        (fun y hy ↦ by simp only [U, mem_singleton_iff] at hy; rw [hy]; exact Or.inl rfl)
        (fun y hy ↦ by simp only [U, mem_singleton_iff] at hy; rw [hy]; exact Or.inl rfl)
      have hUU : ∫ q in U ×ˢ U, ev (Φ q) ∂(μ.prod μ) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun q ⟨hq1, hq2⟩ ↦ by
          rw [mem_singleton_iff] at hq1 hq2; simp [ev, Φ, hq1, hq2]
      have hsp : ∫ q, ev (Φ q) ∂(μ.prod μ) = (∫ q in U ×ˢ U, ev (Φ q) ∂(μ.prod μ)) +
          ∫ q in (M ×ˢ M) \ (U ×ˢ U), ev (Φ q) ∂(μ.prod μ) := by
        calc ∫ q, ev (Φ q) ∂(μ.prod μ) = ∫ q in M ×ˢ M, ev (Φ q) ∂(μ.prod μ) := by nth_rw 1 [← hMM]
          _ = ∫ q in (U ×ˢ U) ∪ ((M ×ˢ M) \ (U ×ˢ U)), ev (Φ q) ∂(μ.prod μ) := by
              rw [Set.union_sdiff_cancel hU_sub]
          _ = _ := setIntegral_union disjoint_sdiff_self_right
              ((hM_meas.prod hM_meas).diff (hU_meas.prod hU_meas))
              hev_int.integrableOn hev_int.integrableOn
      linarith
    have hev_val : (∫ q, ev (Φ q) ∂(μ.prod μ)) =
        (gaussianNormConst 1 σ)⁻¹ ^ 2 * Real.exp (-5 / (4 * σ ^ 2)) := by
      rw [MeasureTheory.integral_prod (fun q ↦ ev (Φ q)) hev_int]
      have h_in : ∀ q₁ : E 1, ∫ q₂ : E 1, ev (Φ (q₁, q₂)) ∂μ =
          (1 / 2 : ℝ) * ev (Φ (q₁, 0)) + (1 / 2 : ℝ) * ev (Φ (q₁, p₂)) := fun q₁ ↦ by
        rw [integral_two_dirac 0 p₂ _ eNorm_lt_top eNorm_lt_top]; simp [smul_eq_mul]
      simp_rw [h_in]; rw [integral_two_dirac 0 p₂ _ eNorm_lt_top eNorm_lt_top]
      have hev_pt : ∀ a b : E 1, ev (Φ (a, b)) = (gaussianNormConst 1 σ)⁻¹ ^ 2 *
          Real.exp (-(‖x - a‖ ^ 2 + ‖x - b‖ ^ 2) / (2 * σ ^ 2)) *
          (⟪a - x, e₀⟫ * (⟪e₀, a - x⟫ - ⟪e₀, b - x⟫)) := fun a b ↦ by
        simp only [ev, Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          inner_sub_right, inner_smul_right]; ring
      have hi0 : ⟪e₀, (0 : E 1) - x⟫ = -1 / 2 := by rw [PiLp.inner_apply]; simp [e₀, x]; ring
      have hi2 : ⟪e₀, p₂ - x⟫ = 3 / 2 := by rw [PiLp.inner_apply]; simp [e₀, p₂, x]; ring
      have hxp02 : -(‖x - 0‖ ^ 2 + ‖x - p₂‖ ^ 2) / (2 * σ ^ 2) = -5 / (4 * σ ^ 2) := by
        rw [hx0_sq, show ‖x - p₂‖ ^ 2 = 9 / 4 from hx2_sq]; ring
      have hxp20 : -(‖x - p₂‖ ^ 2 + ‖x - 0‖ ^ 2) / (2 * σ ^ 2) = -5 / (4 * σ ^ 2) := by
        rw [add_comm]; exact hxp02
      have h02 : ev (Φ (0, p₂)) =
          (gaussianNormConst 1 σ)⁻¹ ^ 2 * Real.exp (-5 / (4 * σ ^ 2)) * 1 := by
        rw [hev_pt, hxp02, show ⟪(0 : E 1) - x, e₀⟫ = ⟪e₀, (0 : E 1) - x⟫ from real_inner_comm _ _,
          hi0, hi2]; ring
      have h20 : ev (Φ (p₂, 0)) =
          (gaussianNormConst 1 σ)⁻¹ ^ 2 * Real.exp (-5 / (4 * σ ^ 2)) * 3 := by
        rw [hev_pt, hxp20, show ⟪p₂ - x, e₀⟫ = ⟪e₀, p₂ - x⟫ from real_inner_comm _ _,
          hi2, hi0]; ring
      simp only [smul_eq_mul, show ev (Φ (0, 0)) = 0 by simp [hev_pt],
        show ev (Φ (p₂, p₂)) = 0 by simp [hev_pt], h02, h20]; ring
    have hnorm_ge : (gaussianNormConst 1 σ)⁻¹ ^ 2 * Real.exp (-5 / (4 * σ ^ 2)) ≤
        ‖∫ q in (M ×ˢ M) \ (U ×ˢ U), Φ q ∂(μ.prod μ)‖ := by
      rw [← hev_val, ← hev_eq]
      exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_opNorm _ e₀) (norm_nonneg _)).trans_eq (by rw [he₀]; ring))
    have hexp_gt : 9 / 4 < Real.exp (1 / σ ^ 2) := by
      have hsq : σ ^ 2 < (1 / 2 : ℝ) ^ 2 := sq_lt_sq' (by linarith [hσ.1]) hσ.2
      have h4 : (4 : ℝ) < 1 / σ ^ 2 := by rw [lt_div_iff₀ (sq_pos_of_pos hσ.1)]; linarith
      linarith [Real.add_one_lt_exp (by positivity : (1 / σ ^ 2 : ℝ) ≠ 0)]
    have hZ_pos : 0 < (gaussianNormConst 1 σ)⁻¹ ^ 2 :=
      sq_pos_of_pos (inv_pos.mpr (gaussianNormConst_pos 1 hσ.1.ne'))
    have hrhs_eq : Real.exp (-‖x - ψ 0‖ ^ 2 / σ ^ 2) *
        (Real.exp (-δ / σ ^ 2) / gaussianNormConst 1 σ ^ 2) *
        (centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2) =
        (gaussianNormConst 1 σ)⁻¹ ^ 2 * (Real.exp (-9 / (4 * σ ^ 2)) * (9 / 4)) := by
      have hexp_mul : Real.exp (-(1 / 4 : ℝ) / σ ^ 2) * Real.exp (-2 / σ ^ 2) =
          Real.exp (-9 / (4 * σ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
      rw [hm1, hm2, show ψ 0 = 0 from rfl, hx0_sq]; dsimp only [δ]
      rw [div_eq_mul_inv (Real.exp (-2 / σ ^ 2)), ← inv_pow, ← hexp_mul]; ring
    have hcmp : Real.exp (-9 / (4 * σ ^ 2)) * (9 / 4) < Real.exp (-5 / (4 * σ ^ 2)) := by
      rw [show Real.exp (-5 / (4 * σ ^ 2)) = Real.exp (-9 / (4 * σ ^ 2)) * Real.exp (1 / σ ^ 2) by
        rw [← Real.exp_add]; congr 1; ring]
      exact mul_lt_mul_of_pos_left hexp_gt (Real.exp_pos _)
    rw [hrhs_eq]; exact (mul_lt_mul_of_pos_left hcmp hZ_pos).trans_le hnorm_ge

/-! ### 3. Appendix E.3 Chart Derivatives, Quadratic Growth, and Hessian Bounds -/

/-- Uniform third-derivative bound on $h(z) = \frac{1}{2}\|x - \psi_p(z)\|^2$ over
`Metric.ball 0 (mongeRadius M M_bound)` for $x \in \mathcal{T}(\tau)$ and $p = \pi(x)$. -/
theorem chart_thirdFDeriv_le {d k : ℕ} {τ₀ M_bound τ : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k 3 τ₀ M_bound M)
    (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ M) (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] tangentSubspace M p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ)
    (hpx : p = Metric.nearestPointProj M x) :
    let V : Set (EuclideanSpace ℝ (Fin k)) := Metric.ball 0 (mongeRadius M M_bound)
    let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) := mongeChart M p ∘ e
    let h : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    ContDiffOn ℝ 3 ψ V ∧ ContDiffOn ℝ 3 h V ∧
      ∀ z ∈ V, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ h)) z‖ ≤
        3 * M_bound ^ 2 + (τ + (8 / 7 : ℝ) * mongeRadius M M_bound) * M_bound := by
  intro V ψ h
  have hMb_nn : 0 ≤ M_bound := hM.2.2.2.2.2.1.le
  have hmr_nn : 0 ≤ mongeRadius M M_bound := (mongeRadius_pos hM).le
  have hτ_nn : 0 ≤ τ := Metric.infDist_nonneg.trans ((mem_tubularNhbd_iff_infDist_lt hM.1).mp hx).le
  obtain ⟨hmap_e, hψ_cd, hψ_bnd, -⟩ := mongeComp_props hM hp e le_rfl
  have hh_cd : ContDiffOn ℝ 3 h V :=
    ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
      ((hψ_cd.sub (contDiffOn_const (c := x))).norm_sq ℝ)).congr fun z _ ↦ by
        dsimp [h]; rw [norm_sub_rev]; rfl
  refine ⟨hψ_cd, hh_cd, fun z hz ↦ ?_⟩
  have hψ1 : ‖fderiv ℝ ψ z‖ ≤ M_bound := norm_fd1 (hψ_bnd 1 (by decide) (by decide) z hz)
  have hψ2 : ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ M_bound :=
    norm_fd2 (hψ_bnd 2 (by decide) (by decide) z hz)
  have hψ3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) z‖ ≤ M_bound :=
    norm_fd3 (hψ_bnd 3 (by decide) (by decide) z hz)
  have hfd2_ev : ∀ᶠ y in 𝓝 z, ∀ v₁ v₂ : E k, fderiv ℝ (fderiv ℝ h) y v₁ v₂ =
      ⟪fderiv ℝ ψ y v₁, fderiv ℝ ψ y v₂⟫ + ⟪ψ y - x, fderiv ℝ (fderiv ℝ ψ) y v₁ v₂⟫ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    have hψ_at : ContDiffAt ℝ 3 ψ y := hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
    have hfd_h : ∀ᶠ u in 𝓝 y, fderiv ℝ h u = (innerSL ℝ (ψ u - x)).comp (fderiv ℝ ψ u) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with u hu
      have hψu := (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by decide)
      have hnsq : HasFDerivAt h
          ((1 / 2 : ℝ) • (2 • (innerSL ℝ (ψ u - x)).comp (fderiv ℝ ψ u))) u :=
        ((hψu.hasFDerivAt.sub_const x).norm_sq.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by dsimp [h]; rw [norm_sub_rev]; rfl)
      rw [hnsq.fderiv]; ext v; simp
    let toD : E d →L[ℝ] (E d →L[ℝ] ℝ) := (innerSL ℝ : E d →L[ℝ] (E d →L[ℝ] ℝ))
    have hd_f := (toD.hasFDerivAt.comp y
      ((hψ_at.differentiableAt (by decide)).hasFDerivAt.sub_const x)).clm_comp
      (hψ_at.hasFDerivAt_fderiv (by norm_num))
    have hfd2_eq := (hd_f.congr_of_eventuallyEq hfd_h).fderiv
    intro v₁ v₂; rw [hfd2_eq]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, Function.comp_apply, toD]
    rw [add_comm]; rfl
  have hxp_lt : ‖x - p‖ < τ := by
    rw [hpx, ← dist_eq_norm]
    exact dist_nearestPointProj_lt_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hx
  have hψp_le : ‖ψ z - p‖ ≤ (8 / 7 : ℝ) * mongeRadius M M_bound := by
    have h87 := ((lem_divolManifold_part1 hM (by decide) hp).2 (e z) (hmap_e hz)).2
    rw [e.norm_map] at h87
    exact h87.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (by norm_num))
  have hψx_le : ‖ψ z - x‖ ≤ τ + (8 / 7 : ℝ) * mongeRadius M M_bound := by
    calc ‖ψ z - x‖ = ‖(ψ z - p) + (p - x)‖ := by congr 1; abel
      _ ≤ ‖ψ z - p‖ + ‖p - x‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev p x]; linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₃ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₁ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₂ ↦ ?_
  have hh_at : ContDiffAt ℝ 3 h z := hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have hψ_at : ContDiffAt ℝ 3 ψ z := hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  let ev₁₂ : (E k →L[ℝ] E k →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v₂).comp (ContinuousLinearMap.apply ℝ (E k →L[ℝ] ℝ) v₁)
  have hchain := ev₁₂.hasFDerivAt.comp z
    (((hh_at.fderiv_right (m := (2 : ℕ∞ω)) (by norm_num)).fderiv_right
      (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hψv : ∀ v : E k, HasFDerivAt (fun y ↦ fderiv ℝ ψ y v)
      ((ContinuousLinearMap.apply ℝ (E d) v).comp (fderiv ℝ (fderiv ℝ ψ) z)) z := fun v ↦
    (ContinuousLinearMap.apply ℝ (E d) v).hasFDerivAt.comp z
      ((hψ_at.fderiv_right (m := (2 : ℕ∞ω)) (by norm_num)).differentiableAt
        (by simp)).hasFDerivAt
  have hψd2_v := ((ContinuousLinearMap.apply ℝ (E d) v₂).comp
    (ContinuousLinearMap.apply ℝ (E k →L[ℝ] E d) v₁)).hasFDerivAt.comp z
    (((hψ_at.fderiv_right (m := (2 : ℕ∞ω)) (by norm_num)).fderiv_right
      (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have heq_fd := ((((hψv v₁).inner ℝ (hψv v₂)).add
    (((hψ_at.differentiableAt (by decide)).hasFDerivAt.sub_const x).inner ℝ hψd2_v)
    ).congr_of_eventuallyEq (hfd2_ev.mono fun y hy ↦ hy v₁ v₂)).unique hchain
  have hv₃_eq : fderiv ℝ (fderiv ℝ (fderiv ℝ h)) z v₃ v₁ v₂ =
      ⟪fderiv ℝ ψ z v₂, fderiv ℝ (fderiv ℝ ψ) z v₃ v₁⟫ +
        ⟪fderiv ℝ ψ z v₁, fderiv ℝ (fderiv ℝ ψ) z v₃ v₂⟫ +
      (⟪fderiv ℝ (fderiv ℝ ψ) z v₁ v₂, fderiv ℝ ψ z v₃⟫ +
        ⟪ψ z - x, fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) z v₃ v₁ v₂⟫) := by
    have h1 := DFunLike.congr_fun heq_fd v₃
    simp only [ev₁₂, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, Function.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply] at h1
    rw [← h1, real_inner_comm (fderiv ℝ (fderiv ℝ ψ) z v₃ v₁), real_inner_comm (fderiv ℝ ψ z v₃)]
    ring
  rw [hv₃_eq, Real.norm_eq_abs]
  have hn : ∀ v : E k, ‖fderiv ℝ ψ z v‖ ≤ M_bound * ‖v‖ := fun v ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hψ1 (norm_nonneg _))
  have t1 := (abs_real_inner_le_norm _ _).trans (mul_le_mul (hn v₂) (opNorm_bilin_le hψ2 v₃ v₁)
    (norm_nonneg _) (by positivity))
  have t2 := (abs_real_inner_le_norm _ _).trans (mul_le_mul (hn v₁) (opNorm_bilin_le hψ2 v₃ v₂)
    (norm_nonneg _) (by positivity))
  have t3 := (abs_real_inner_le_norm _ _).trans (mul_le_mul (opNorm_bilin_le hψ2 v₁ v₂) (hn v₃)
    (norm_nonneg _) (by positivity))
  have t4 := (abs_real_inner_le_norm _ _).trans (mul_le_mul hψx_le (opNorm_trilin_le hψ3 v₃ v₁ v₂)
    (norm_nonneg _) (by positivity))
  have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
    ((abs_add_le _ _).trans (add_le_add t3 t4)))
  refine hsum.trans_eq ?_; ring

/-- Uniform tubular quadratic growth of $h(z) = \frac{1}{2}\|x - \psi_p(z)\|^2$ on
`Metric.ball 0 (mongeRadius M M_bound)`. -/
theorem chart_sqDist_quadraticGrowth {d k : ℕ} {τ₀ M_bound τ : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k 3 τ₀ M_bound M)
    (hτ0 : 0 ≤ τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] tangentSubspace M p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ)
    (hpx : p = Metric.nearestPointProj M x) :
    let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) := mongeChart M p ∘ e
    let h : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    let c : ℝ := (1 / 2 : ℝ) * ((1 - τ * invReach M) / (1 + τ * invReach M))
    0 < c ∧ ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (mongeRadius M M_bound),
      c * ‖z‖ ^ 2 ≤ h z - h 0 := by
  intro ψ h c
  refine ⟨by simpa [c] using tubeDistance_bound_pos hτ0 hτ_lt zero_lt_one, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hτ : 0 < τ := Metric.infDist_nonneg.trans_lt ((mem_tubularNhbd_iff_infDist_lt hM.1).mp hx)
    have hez : e z ∈ Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound) := by
      rw [Metric.mem_ball, dist_zero_right, e.norm_map]; exact mem_ball_zero_iff.mp hz
    have hnot_ball : ψ z ∉ Metric.ball (Metric.nearestPointProj M x) ‖z‖ := by
      rw [← hpx, Metric.mem_ball, dist_eq_norm, not_lt]
      simpa [ψ, e.norm_map] using ((lem_divolManifold_part1 hM (by decide) hp).2 (e z) hez).1
    have hpt := tubeDistance_pointwise hM.1 hM.2.1.isClosed hτ hτ_lt (norm_pos_iff.mpr hz0) hx
      ⟨mongeChart_mem hM (by decide) hp hez, hnot_ball⟩
    have hψ0 : ψ 0 = p := by
      dsimp only [ψ]; rw [Function.comp_apply, map_zero, mongeChart_apply_zero hM (by decide) hp]
    dsimp only [h, ψ, c] at *; rw [← hpx] at hpt; rw [hψ0]; exact hpt

/-- Outer chart separation bounds on `Metric.ball 0 r₁ \ Metric.ball 0 η` and
`M \ (ψ '' Metric.ball 0 r₁)`. -/
theorem chart_sqDist_outer_separation {d k : ℕ} {τ₀ M_bound τ : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k 3 τ₀ M_bound M)
    (hτ0 : 0 ≤ τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] tangentSubspace M p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ)
    (hpx : p = Metric.nearestPointProj M x) {r₁ η : ℝ} (hr₁ : 0 < r₁)
    (hr₁_le : r₁ ≤ mongeRadius M M_bound) (hη : 0 < η) :
    let V : Set (EuclideanSpace ℝ (Fin k)) := Metric.ball 0 r₁
    let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) := mongeChart M p ∘ e
    let h : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    let c : ℝ := (1 / 2 : ℝ) * ((1 - τ * invReach M) / (1 + τ * invReach M))
    (∀ z ∈ V \ Metric.ball 0 η, c * η ^ 2 ≤ h z - h 0) ∧
      (∀ y ∈ M \ (ψ '' V), 2 * c * r₁ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2) := by
  intro V ψ h c
  have hτ : 0 < τ := Metric.infDist_nonneg.trans_lt ((mem_tubularNhbd_iff_infDist_lt hM.1).mp hx)
  obtain ⟨hc_pos, hquad⟩ := chart_sqDist_quadraticGrowth hM hτ0 hτ_lt hp e hx hpx
  refine ⟨fun z hz ↦ ?_, fun y hy ↦ ?_⟩
  · have hη_le : η ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
    exact (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hη.le]) hη_le) hc_pos.le).trans
      (hquad z (Metric.ball_subset_ball hr₁_le hz.1))
  · have hy_not_ball : y ∉ Metric.ball (Metric.nearestPointProj M x) r₁ := by
      intro hyb; rw [← hpx] at hyb
      obtain ⟨w, hw, hweq⟩ :=
        ((lem_divolManifold_part1 hM (by decide) hp).1 r₁ hr₁ hr₁_le).1 ⟨hyb, hy.1⟩
      exact hy.2 ⟨e.symm w,
        by simpa [V, Metric.mem_ball, dist_zero_right, e.symm.norm_map] using hw, by simp [ψ, hweq]⟩
    have hpt := tubeDistance_pointwise hM.1 hM.2.1.isClosed hτ hτ_lt hr₁ hx ⟨hy.1, hy_not_ball⟩
    have hψ0 : ψ 0 = p := by
      dsimp only [ψ]; rw [Function.comp_apply, map_zero, mongeChart_apply_zero hM (by decide) hp]
    rw [← hpx] at hpt; rw [hψ0]; dsimp only [c] at *; linarith

/-- Spectral, determinant, and projector bounds for `SigmaM = hessianMatrix h 0` in the Monge
chart $\psi_p = \mathrm{mongeChart}\,\mathcal{M}\,p \circ e$. -/
theorem hessianMatrix_chartSqDist_bounds {d k : ℕ} {τ₀ M_bound τ : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k 3 τ₀ M_bound M)
    (hτ0 : 0 ≤ τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] tangentSubspace M p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ)
    (hpx : p = Metric.nearestPointProj M x) :
    let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) := mongeChart M p ∘ e
    let h : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    let SigmaM := hessianMatrix h 0
    have hSigma_herm : SigmaM.IsHermitian := by
      have hh := (chart_thirdFDeriv_le hM hτ_lt hp e hx hpx).2.1
      exact isHermitian_hessianMatrix ((hh.of_le (by norm_num)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (mongeRadius_pos hM))))
    (∀ u v : EuclideanSpace ℝ (Fin k),
      ⟪u, SigmaM.toEuclideanLin v⟫ =
        ⟪(e u : EuclideanSpace ℝ (Fin d)),
          (sqDistHessian M x (hpx ▸ e v) : EuclideanSpace ℝ (Fin d))⟫) ∧
    (∀ w : EuclideanSpace ℝ (Fin k),
      (1 - τ * invReach M) * ‖w‖ ^ 2 ≤ ⟪w, SigmaM.toEuclideanLin w⟫ ∧
      ⟪w, SigmaM.toEuclideanLin w⟫ ≤ (1 + τ * invReach M) * ‖w‖ ^ 2) ∧
    (∀ (hk : 1 ≤ k), 1 - τ * invReach M ≤ minEigenvalue hk hSigma_herm) ∧
    SigmaM.PosDef ∧ SigmaM.det ≤ (1 + τ * invReach M) ^ k ∧ (1 + τ * invReach M) ^ k ≤ (2 : ℝ) ^ k ∧
    localTangentApproxProj ψ x = projJacobian M x ∧
    ‖localTangentApproxProj ψ x‖ ≤ (1 - τ * invReach M)⁻¹ := by
  subst hpx; intro ψ h SigmaM hSigma_herm
  have h0V : (0 : E k) ∈ Metric.ball (0 : E k) (mongeRadius M M_bound) :=
    Metric.mem_ball_self (mongeRadius_pos hM)
  obtain ⟨-, hψ_cd3, -, hψ_imm, hψ0⟩ := mongeComp_props hM hp e le_rfl
  have hψ_at2 : ContDiffAt ℝ 2 ψ 0 := (hψ_cd3.of_le (by norm_num)).contDiffAt
    (Metric.isOpen_ball.mem_nhds h0V)
  have hmc_at2 : ContDiffAt ℝ 2 (mongeChart M (Metric.nearestPointProj M x)) 0 :=
    mongeChart_cdAt0 hM (by decide) hp
  let eCLM : E k →L[ℝ] tangentSubspace M (Metric.nearestPointProj M x) := e
  have hfderiv_ψ0 : ∀ u : E k, fderiv ℝ ψ 0 u = (e u : E d) := fun u ↦ by
    have hmcd : DifferentiableAt ℝ (mongeChart M (Metric.nearestPointProj M x)) (e 0) := by
      rw [map_zero]; exact hmc_at2.differentiableAt (by decide)
    dsimp only [ψ]
    rw [fderiv_comp (0 : E k) hmcd eCLM.differentiableAt, ContinuousLinearMap.comp_apply,
      show (⇑e : E k → tangentSubspace M _) = ⇑eCLM from rfl, eCLM.hasFDerivAt.fderiv, map_zero,
      fderiv_mongeChart_zero hM (by decide) hp]; rfl
  have hfderiv2_ψ0 : ∀ u v : E k, fderiv ℝ (fderiv ℝ ψ) 0 u v =
      fderiv ℝ (fderiv ℝ (mongeChart M (Metric.nearestPointProj M x))) 0 (e u) (e v) := fun u v ↦ by
    have hfd_e : fderiv ℝ (eCLM : E k → tangentSubspace M _) 0 = eCLM := eCLM.hasFDerivAt.fderiv
    have hfd2_e : fderiv ℝ (fderiv ℝ (eCLM : E k → tangentSubspace M _)) 0 = 0 := by
      rw [show fderiv ℝ (eCLM : E k → tangentSubspace M _) = fun _ ↦ eCLM from
        funext fun _ ↦ eCLM.hasFDerivAt.fderiv]; simp
    have hcomp := TauCeti.fderiv_fderiv_comp_apply
      (f := mongeChart M (Metric.nearestPointProj M x)) (φ := (eCLM : E k → _))
      (by rw [show (eCLM 0 : tangentSubspace M _) = 0 from map_zero e]; exact hmc_at2)
      eCLM.contDiff.contDiffAt u v
    rw [show (eCLM 0 : tangentSubspace M _) = 0 from map_zero e, hfd2_e, hfd_e] at hcomp
    simpa [ψ, eCLM] using hcomp
  have hψ0' : ψ 0 = Metric.nearestPointProj M x := hψ0
  have hmin_V : ∀ z ∈ Metric.ball (0 : E k) (mongeRadius M M_bound), ‖x - ψ 0‖ ≤ ‖x - ψ z‖ := by
    intro z hz
    have hmem := mongeChart_mem hM (by decide) hp
      (by rw [Metric.mem_ball, dist_zero_right, e.norm_map]; exact mem_ball_zero_iff.mp hz)
    rw [hψ0', ← dist_eq_norm, ← dist_eq_norm]
    exact (Metric.mem_metricProjSet_iff_norm.mp
      (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet
        (tubularNhbd_subset_unpSet hM.1 hM.2.1.isClosed hτ_lt.le hx))).2 (ψ z) hmem
  obtain ⟨-, hhess_mat⟩ := hessianMatrix_half_norm_sub_comp_zero Metric.isOpen_ball h0V
    (hψ_cd3.of_le (by norm_num)) hmin_V
  have hinner_hess : ∀ u v : E k, ⟪u, SigmaM.toEuclideanLin v⟫ = ⟪fderiv ℝ ψ 0 u, fderiv ℝ ψ 0 v⟫ +
      ⟪Metric.nearestPointProj M x - x, fderiv ℝ (fderiv ℝ ψ) 0 u v⟫ := fun u v ↦ by
    have hu : u = ∑ i : Fin k, u i • EuclideanSpace.single i 1 := by
      ext i; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    have hv : v = ∑ j : Fin k, v j • EuclideanSpace.single j 1 := by
      ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    rw [inner_hessianMatrix_toEuclideanLin]; conv_lhs => rw [hu, hv]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hmat_entry : ∀ i j : Fin k, fderiv ℝ (fderiv ℝ h) 0 (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = ⟪fderiv ℝ ψ 0 (EuclideanSpace.single i 1),
          fderiv ℝ ψ 0 (EuclideanSpace.single j 1)⟫ +
        ⟪Metric.nearestPointProj M x - x, fderiv ℝ (fderiv ℝ ψ) 0 (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)⟫ := fun i j ↦ by
      have h1 := congrFun (congrFun hhess_mat i) j
      simp only [hessianMatrix_def, Matrix.of_apply] at h1
      change fderiv ℝ (fderiv ℝ h) 0 _ _ =
          ⟪fderiv ℝ ψ 0 _, fderiv ℝ ψ 0 _⟫ + ⟪ψ 0 - x, fderiv ℝ (fderiv ℝ ψ) 0 _ _⟫ at h1
      rw [hψ0'] at h1; exact h1
    simp_rw [hmat_entry, mul_add, Finset.sum_add_distrib]; conv_rhs => rw [hu, hv]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Finset.mul_sum]
  have hinner_sq : ∀ u v : E k, ⟪u, SigmaM.toEuclideanLin v⟫ =
      ⟪(e u : E d), (sqDistHessian M x (e v) : E d)⟫ := fun u v ↦ by
    rw [hinner_hess u v, hfderiv_ψ0 u, hfderiv_ψ0 v, hfderiv2_ψ0 u v]
    have hweing : ⟪Metric.nearestPointProj M x - x,
          fderiv ℝ (fderiv ℝ (mongeChart M (Metric.nearestPointProj M x))) 0 (e u) (e v)⟫ =
        ⟪(e u : E d), (weingartenMap M (Metric.nearestPointProj M x)
          (Metric.nearestPointProj M x - x) (e v) : E d)⟫ := by
      rw [← inner_weingartenMap_apply hM (by decide) hp _ (e u) (e v)]
      exact isSymmetric_weingartenMap hM (by decide) hp _ (e u) (e v)
    rw [hweing, ← inner_add_right]; congr 1; simp [sqDistHessian_apply]
  have hx_tube := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_lt.le hx
  have hxp_lt : ‖x - Metric.nearestPointProj M x‖ < τ := by
    rw [← dist_eq_norm]
    exact dist_nearestPointProj_lt_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hx
  have hquad_bounds : ∀ w : E k, (1 - τ * invReach M) * ‖w‖ ^ 2 ≤ ⟪w, SigmaM.toEuclideanLin w⟫ ∧
      ⟪w, SigmaM.toEuclideanLin w⟫ ≤ (1 + τ * invReach M) * ‖w‖ ^ 2 := fun w ↦ by
    rw [hinner_sq w w]
    have h1 := inner_sqDistHessian_ge hM (by decide) hx_tube (e w)
    rw [real_inner_comm, show ‖e w‖ = ‖w‖ from e.norm_map w] at h1
    have hle := mul_le_mul_of_nonneg_right hxp_lt.le (invReach_nonneg M)
    have hwn : ‖weingartenMap M (Metric.nearestPointProj M x)
        (Metric.nearestPointProj M x - x)‖ ≤ τ * invReach M :=
      (norm_weingartenMap_le hM (by decide) hp (Metric.nearestPointProj M x - x)).trans
        (mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact hxp_lt.le) (invReach_nonneg M))
    have hle2 : ‖weingartenMap M (Metric.nearestPointProj M x)
        (Metric.nearestPointProj M x - x) (e w)‖ ≤ τ * invReach M * ‖w‖ :=
      ((weingartenMap _ _ _).le_opNorm (e w)).trans (mul_le_mul hwn (e.norm_map w).le
        (norm_nonneg _) (by positivity [invReach_nonneg M]))
    have hew : ‖(e w : E d)‖ = ‖w‖ := e.norm_map w
    have hin : ⟪(e w : E d), (weingartenMap M (Metric.nearestPointProj M x)
        (Metric.nearestPointProj M x - x) (e w) : E d)⟫ ≤ τ * invReach M * ‖w‖ ^ 2 :=
      (real_inner_le_norm _ _).trans ((mul_le_mul hew.le (by simpa using hle2)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    refine ⟨(by nlinarith [sq_nonneg ‖w‖, hle] : _ ≤ _).trans h1, ?_⟩
    rw [show (sqDistHessian M x (e w) : E d) = (e w : E d) + (weingartenMap M
      (Metric.nearestPointProj M x) (Metric.nearestPointProj M x - x) (e w) : E d) by
      simp [sqDistHessian_apply], inner_add_right, real_inner_self_eq_norm_sq, hew]; linarith
  have h1m_pos : 0 < 1 - τ * invReach M := sub_pos.mpr (mul_invReach_lt_one hτ0 hτ_lt)
  have hposDef : SigmaM.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hSigma_herm, fun v hv ↦ ?_⟩
    let w : E k := WithLp.toLp 2 v
    have heq : ⟪w, SigmaM.toEuclideanLin w⟫ = star v ⬝ᵥ (SigmaM *ᵥ v) := by
      simp [w, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [← heq]
    exact lt_of_lt_of_le (mul_pos h1m_pos (sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
      hv (congrArg WithLp.ofLp h0)))) (hquad_bounds w).1
  have hdet_le : SigmaM.det ≤ (1 + τ * invReach M) ^ k := by
    rw [hSigma_herm.det_eq_prod_eigenvalues]
    have heig_le : ∀ i : Fin k, hSigma_herm.eigenvalues i ≤ 1 + τ * invReach M := fun i ↦ by
      set v := hSigma_herm.eigenvectorBasis i
      have hv_norm : ‖v‖ = 1 := hSigma_herm.eigenvectorBasis.orthonormal.1 i
      have hin : ⟪v, SigmaM.toEuclideanLin v⟫ = hSigma_herm.eigenvalues i := by
        rw [hSigma_herm.toEuclideanLin_eigenvectorBasis i, inner_smul_right,
          real_inner_self_eq_norm_sq, hv_norm]; simp
      have hup := (hquad_bounds v).2; rwa [hin, hv_norm, one_pow, mul_one] at hup
    calc ∏ i : Fin k, (hSigma_herm.eigenvalues i : ℝ)
        ≤ ∏ _i : Fin k, (1 + τ * invReach M) :=
          Finset.prod_le_prod₀ (fun i _ ↦ (hposDef.eigenvalues_pos i).le) (fun i _ ↦ heig_le i)
      _ = (1 + τ * invReach M) ^ k := by simp [Finset.prod_const]
  have hpow_le : (1 + τ * invReach M) ^ k ≤ (2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity [invReach_nonneg M])
      (by linarith [mul_invReach_lt_one hτ0 hτ_lt]) k
  have hP0_eq : localTangentApproxProj ψ x = projJacobian M x := by
    have hψ_mem : ∀ᶠ v in 𝓝 (0 : E k), ψ v ∈ M := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0V] with v hv
      exact mongeChart_mem hM (by decide) hp
        (by rw [Metric.mem_ball, dist_zero_right, e.norm_map]; exact mem_ball_zero_iff.mp hv)
    obtain ⟨hinv_op, hproj⟩ := projJacobian_eq_local_chart hM (by decide) hx_tube hψ_at2 hψ0
      hψ_mem (hψ_imm 0 h0V) finrank_euclideanSpace_fin
    have hG_eq : localHessianOp ψ (Metric.nearestPointProj M x - x) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaM := by
      refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
      rw [inner_localHessianOp_apply, Matrix.toEuclideanCLM_apply]
      have hsum_in : (∑ i : Fin d, (Metric.nearestPointProj M x - x) i *
          fderiv ℝ (fderiv ℝ ψ) 0 u v i) = ⟪Metric.nearestPointProj M x - x,
          fderiv ℝ (fderiv ℝ ψ) 0 u v⟫ := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      have hsymm_lin : ⟪SigmaM.toEuclideanLin u, v⟫ = ⟪u, SigmaM.toEuclideanLin v⟫ := by
        have hsym : ⟪sqDistHessian M x (e v), e u⟫ = ⟪e v, sqDistHessian M x (e u)⟫ :=
          isSymmetric_sqDistHessian hM (by decide) hx_tube (e v) (e u)
        rw [real_inner_comm, hinner_sq v u]; change ⟪e v, sqDistHessian M x (e u)⟫ = _
        rw [← hsym, real_inner_comm]; exact (hinner_sq u v).symm
      rw [hsum_in, ← hinner_hess u v, hsymm_lin]
    have hinv_eq : (localHessianOp ψ (Metric.nearestPointProj M x - x)).inverse =
        Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaM⁻¹ := by
      rw [hG_eq]; refine ContinuousLinearMap.ext fun v ↦ ?_
      have h1 := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hposDef.det_pos.ne' v
      exact (by rwa [← hG_eq] :
        (Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaM).IsInvertible).inverse_apply_eq.mpr h1.symm
    rw [hproj, hinv_eq, localTangentApproxProj_def]
  have hP0_norm : ‖localTangentApproxProj ψ x‖ ≤ (1 - τ * invReach M)⁻¹ := by
    rw [hP0_eq]; have hbdd := bddAbove_norm_projJacobian_tubularNhbd hM (by decide) hτ0 hτ_lt
    exact (le_csSup hbdd.1 ⟨x, hx, rfl⟩).trans hbdd.2
  exact ⟨hinner_sq, hquad_bounds, fun hk ↦ (le_minEigenvalue_iff hk hSigma_herm).mpr
    (fun w ↦ (hquad_bounds w).1), hposDef, hdet_le, hpow_le, hP0_eq, hP0_norm⟩

/-! ### 4. Uniform `normDet`, Smooth-Density Ball, and Monge-Laplace Bounds -/

/-- Uniform $C^2$ bounds on $z \mapsto \|\det \mathrm{D}\psi_p(z)\|$ over
`Metric.ball 0 (mongeRadius M M_bound)`, depending only on `(d, k, M_bound)`. -/
theorem exists_uniform_normDet_bounds (d k : ℕ) {M_bound : ℝ} (hMb : 0 < M_bound) :
    ∃ (C_nd0 C_nd1 C_nd2 : ℝ), 0 ≤ C_nd0 ∧ 0 ≤ C_nd1 ∧ 0 ≤ C_nd2 ∧
      ∀ {τ₀ : ℝ} {M : Set (EuclideanSpace ℝ (Fin d))}, InManifoldClass k 3 τ₀ M_bound M →
        ∀ {p : EuclideanSpace ℝ (Fin d)}, p ∈ M →
        ∀ (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] tangentSubspace M p),
        let V : Set (EuclideanSpace ℝ (Fin k)) := Metric.ball 0 (mongeRadius M M_bound)
        let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) := mongeChart M p ∘ e
        ∀ z ∈ V, |(fderiv ℝ ψ z).normDet| ≤ C_nd0 ∧
          ‖fderiv ℝ (fun w ↦ (fderiv ℝ ψ w).normDet) z‖ ≤ C_nd1 ∧
          ‖fderiv ℝ (fderiv ℝ (fun w ↦ (fderiv ℝ ψ w).normDet)) z‖ ≤ C_nd2 := by
  let Op := E k →L[ℝ] E d
  let K_op : Set Op := Metric.closedBall (0 : Op) M_bound ∩ ⋂ v : E k, {T : Op | ‖v‖ ≤ ‖T v‖}
  have hK_comp : IsCompact K_op := (isCompact_closedBall (0 : Op) M_bound).inter_right
    (isClosed_iInter fun v ↦ isClosed_le continuous_const
      ((ContinuousLinearMap.apply ℝ (E d) v).continuous.norm))
  let adjMap : Op →L[ℝ] (E d →L[ℝ] E k) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E k) (F := E d)).toContinuousLinearMap
  let detGram : Op → ℝ := fun T ↦ (T.adjoint.comp T).det
  have hdetGram_cd : ContDiff ℝ ⊤ detGram := ContinuousLinearMap.contDiff_det.comp
    ((ContinuousLinearMap.compL ℝ (E k) (E d) (E k)).isBoundedBilinearMap.contDiff.comp₂
      adjMap.contDiff contDiff_id)
  let Ω : Set Op := {T : Op | 0 < detGram T}
  have hΩ_open : IsOpen Ω := isOpen_Ioi.preimage hdetGram_cd.continuous
  have hKΩ : K_op ⊆ Ω := fun T hT ↦ by
    have hT_inj : Injective T := fun v₁ v₂ hv ↦ by
      have h0 : ‖v₁ - v₂‖ ≤ ‖T (v₁ - v₂)‖ := mem_iInter.mp hT.2 (v₁ - v₂)
      rw [map_sub, hv, sub_self, norm_zero] at h0
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
    have hne : T.toLinearMap.normDet ≠ 0 := by
      rw [ne_eq, LinearMap.normDet_eq_zero_iff_ker_ne_bot, not_not]
      exact LinearMap.ker_eq_bot.mpr hT_inj
    change 0 < (T.adjoint.comp T).det; rw [← ContinuousLinearMap.normDet_sq T]
    exact sq_pos_of_pos (lt_of_le_of_ne (LinearMap.normDet_nonneg _) hne.symm)
  let F_nd : Op → ℝ := fun T ↦ Real.sqrt (detGram T)
  have hF_eq : ∀ T : Op, F_nd T = T.normDet := fun T ↦ by
    dsimp only [F_nd, detGram]; rw [← ContinuousLinearMap.normDet_sq T]
    exact Real.sqrt_sq (LinearMap.normDet_nonneg _)
  have hF_cd : ContDiffOn ℝ 2 F_nd Ω := fun T hT ↦
    ((contDiffAt_sqrt (ne_of_gt hT)).of_le le_top).comp_contDiffWithinAt T
      ((hdetGram_cd.of_le le_top).contDiffAt.contDiffWithinAt)
  have hmem_Kop : ∀ {τ₀ : ℝ} {M : Set (E d)} (hM : InManifoldClass k 3 τ₀ M_bound M)
      {p : E d} (hp : p ∈ M) (e : E k ≃ₗᵢ[ℝ] tangentSubspace M p),
      let V : Set (E k) := Metric.ball 0 (mongeRadius M M_bound)
      let ψ : E k → E d := mongeChart M p ∘ e
      ContDiffOn ℝ 3 ψ V ∧ (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ w ∈ V, ‖iteratedFDeriv ℝ m ψ w‖ ≤ M_bound) ∧
        ∀ z ∈ V, fderiv ℝ ψ z ∈ K_op := by
    intro τ₀ M hM p hp e V ψ
    obtain ⟨hmap_e, hψ_cd, hψ_bnd, -⟩ := mongeComp_props hM hp e le_rfl
    refine ⟨hψ_cd, hψ_bnd, fun z hz ↦ ⟨?_, mem_iInter.mpr fun v ↦ ?_⟩⟩
    · rw [mem_closedBall_zero_iff]; exact norm_fd1 (hψ_bnd 1 (by decide) (by decide) z hz)
    · let L : E d →L[ℝ] E k :=
        (e.symm : tangentSubspace M p →L[ℝ] E k).comp (tangentSubspace M p).orthogonalProjectionOnto
      have hL : ‖L‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp [e.symm.norm_map])
        (tangentSubspace M p).orthogonalProjectionOnto_norm_le (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
      have hψ_d := (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by decide)
      have hev : (fun w : E k ↦ L (ψ w - p)) =ᶠ[𝓝 z] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        change e.symm (mongeProj M p (mongeChart M p (e w))) = w
        rw [mongeProj_mongeChart hM (by decide) hp (hmap_e hw), e.symm_apply_apply]
      have hL_id := ((L.hasFDerivAt.comp z (hψ_d.hasFDerivAt.sub_const p)).congr_of_eventuallyEq
        hev.symm).unique (hasFDerivAt_id z)
      have hv : v = L (fderiv ℝ ψ z v) := (DFunLike.congr_fun hL_id v).symm
      calc ‖v‖ = ‖L (fderiv ℝ ψ z v)‖ := by rw [← hv]
        _ ≤ ‖L‖ * ‖fderiv ℝ ψ z v‖ := L.le_opNorm _
        _ ≤ 1 * ‖fderiv ℝ ψ z v‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
        _ = ‖fderiv ℝ ψ z v‖ := one_mul _
  rcases K_op.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, ?_⟩; intro τ₀ M hM p hp e V ψ z hz
    exact False.elim (hK_empty.subset ((hmem_Kop hM hp e).2.2 z hz))
  · have hF0_cont : ContinuousOn F_nd Ω := hF_cd.continuousOn
    have hF1_cd : ContDiffOn ℝ 1 (fderiv ℝ F_nd) Ω := hF_cd.fderiv_of_isOpen hΩ_open (by norm_num)
    have hF2_cd : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ F_nd)) Ω :=
      hF1_cd.fderiv_of_isOpen hΩ_open (by norm_num)
    obtain ⟨T0, -, hT0⟩ := hK_comp.exists_isMaxOn hK_ne (hF0_cont.abs.mono hKΩ)
    obtain ⟨T1, -, hT1⟩ := hK_comp.exists_isMaxOn hK_ne (hF1_cd.continuousOn.norm.mono hKΩ)
    obtain ⟨T2, -, hT2⟩ := hK_comp.exists_isMaxOn hK_ne (hF2_cd.continuousOn.norm.mono hKΩ)
    set MF0 : ℝ := |F_nd T0| + 1; set MF1 : ℝ := ‖fderiv ℝ F_nd T1‖ + 1
    set MF2 : ℝ := ‖fderiv ℝ (fderiv ℝ F_nd) T2‖ + 1
    let W0 := Ω ∩ (fun T ↦ |F_nd T|) ⁻¹' Iio MF0
    let W1 := W0 ∩ (fun T ↦ ‖fderiv ℝ F_nd T‖) ⁻¹' Iio MF1
    let W := W1 ∩ (fun T ↦ ‖fderiv ℝ (fderiv ℝ F_nd) T‖) ⁻¹' Iio MF2
    have hW0_open : IsOpen W0 := hF0_cont.abs.isOpen_inter_preimage hΩ_open isOpen_Iio
    have hW1_open : IsOpen W1 :=
      (hF1_cd.continuousOn.norm.mono inter_subset_left).isOpen_inter_preimage hW0_open isOpen_Iio
    have hW_open : IsOpen W := (hF2_cd.continuousOn.norm.mono
      (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage hW1_open isOpen_Iio
    have hWΩ : W ⊆ Ω := inter_subset_left.trans (inter_subset_left.trans inter_subset_left)
    have hKW : K_op ⊆ W := fun T hT ↦
      ⟨⟨⟨hKΩ hT, (hT0 hT).trans_lt (lt_add_one _)⟩, (hT1 hT).trans_lt (lt_add_one _)⟩,
        (hT2 hT).trans_lt (lt_add_one _)⟩
    refine ⟨MF0, MF1 * M_bound, MF2 * M_bound ^ 2 + MF1 * M_bound,
      by positivity, by positivity, by positivity, ?_⟩
    intro τ₀ M hM p hp e V ψ z hz
    obtain ⟨hψ_cd, hψ_bnd, hmap_K⟩ := hmem_Kop hM hp e
    have hcb := comp_c2_bounds Metric.isOpen_ball hW_open (hF_cd.mono hWΩ)
      (hψ_cd.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)) (fun w hw ↦ hKW (hmap_K w hw))
      (by positivity) (by positivity) hMb.le hMb.le (fun T hT ↦ hT.1.2.le) (fun T hT ↦ hT.2.le)
      (fun w hw ↦ norm_fd2 (hψ_bnd 2 (by decide) (by decide) w hw))
      (fun w hw ↦ norm_fd3 (hψ_bnd 3 (by decide) (by decide) w hw)) z hz
    have hfn : (fun w ↦ (fderiv ℝ ψ w).normDet) = F_nd ∘ fderiv ℝ ψ :=
      funext fun w ↦ (hF_eq _).symm
    rw [← hfn] at hcb; exact ⟨by rw [← hF_eq]; exact (hKW (hmap_K z hz)).1.1.2.le, hcb.1, hcb.2⟩

/-- Uniform ball radius $r_\rho \in (0, \mathrm{mongeRadius}(\mathcal{M}, M_{\mathrm{bound}})]$,
strictly positive density bounds $0 < \rho_{\min} \le \rho_{\max}$, and uniform $C^2$ bounds
on `localPullbackDensity (mongeChart M p ∘ e) ρ` over `Metric.ball 0 r_ρ` for all
$p \in \mathcal{M}$. -/
theorem exists_uniform_density_ball_bounds {d k : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k 3 τ₀ M_bound M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : HasSmoothManifoldDensity k 3 M μ ρ) (hρ_pos : ∀ p ∈ M, 0 < ρ p) :
    ∃ r_ρ > 0, r_ρ ≤ mongeRadius M M_bound ∧
      ∃ rhoMin rhoMax M_lam0 M_lam1 M_lam2 : ℝ,
        0 < rhoMin ∧ rhoMin ≤ rhoMax ∧ 0 ≤ M_lam0 ∧ 0 ≤ M_lam1 ∧ 0 ≤ M_lam2 ∧
        (∀ p ∈ M, rhoMin ≤ ρ p ∧ ρ p ≤ rhoMax) ∧
        ∀ {p : EuclideanSpace ℝ (Fin d)}, p ∈ M →
          ∀ (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] tangentSubspace M p),
          let V : Set (EuclideanSpace ℝ (Fin k)) := Metric.ball 0 r_ρ
          let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) := mongeChart M p ∘ e
          let lam : EuclideanSpace ℝ (Fin k) → ℝ := localPullbackDensity ψ ρ
          ContDiffOn ℝ 2 (ρ ∘ ψ) V ∧ ContDiffOn ℝ 2 lam V ∧
          ∀ z ∈ V, |lam z| ≤ M_lam0 ∧ ‖fderiv ℝ lam z‖ ≤ M_lam1 ∧
            ‖fderiv ℝ (fderiv ℝ lam) z‖ ≤ M_lam2 := by
  classical
  have hMb : 0 < M_bound := hM.2.2.2.2.2.1
  have hρ_cont := smoothDensity_cont hμ
  obtain ⟨p_min, hp_minM, hp_min⟩ := hM.2.1.exists_isMinOn hM.1 hρ_cont
  obtain ⟨p_max, hp_maxM, hp_max⟩ := hM.2.1.exists_isMaxOn hM.1 hρ_cont
  have hloc : ∀ q ∈ M, ∃ δ > 0, ∃ U : Set (E d), IsOpen U ∧ Metric.closedBall q δ ⊆ U ∧
      ∃ g : E d → ℝ, ContDiffOn ℝ 3 g U ∧ Set.EqOn ρ g (M ∩ U) := fun q hq ↦ by
    obtain ⟨U, hU, hqU, g, hg, heq⟩ := hμ.2.2 q hq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU q hqU
    exact ⟨ε / 2, half_pos hε, U, hU, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball,
      g, hg, heq⟩
  choose δ_q hδ_q U_q hU_q hcb_q g_q hg_cd_q heq_q using hloc
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hM.2.1.elim_finite_subcover_image
    (c := fun q ↦ if hq : q ∈ M then Metric.ball q (δ_q q hq / 2) else ∅)
    (fun q hq ↦ by simp only [hq, ↓reduceDIte]; exact Metric.isOpen_ball)
    (fun q hq ↦ mem_iUnion₂.mpr ⟨q, hq, by
      simp only [hq, ↓reduceDIte]; exact Metric.mem_ball_self (half_pos (hδ_q q hq))⟩)
  let s : Finset (E d) := ht_fin.toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hM.1; obtain ⟨q, hqt, -⟩ := mem_iUnion₂.mp (ht_cov hp₀)
    exact ⟨q, ht_fin.mem_toFinset.mpr hqt⟩
  let δ_fun : E d → ℝ := fun q ↦ if hq : q ∈ M then δ_q q hq else 1
  have hδ_min_pos : 0 < s.inf' hs_ne δ_fun := (Finset.lt_inf'_iff hs_ne).mpr fun q hq ↦ by
    have hqM : q ∈ M := ht_sub (ht_fin.mem_toFinset.mp hq)
    simp only [δ_fun, hqM, ↓reduceDIte]; exact hδ_q q hqM
  set δ_min : ℝ := s.inf' hs_ne δ_fun
  set r_ρ : ℝ := min (mongeRadius M M_bound) ((7 / 16 : ℝ) * δ_min)
  have hq_bnds : ∀ q : E d, ∃ G0 G1 G2 : ℝ, 0 ≤ G0 ∧ 0 ≤ G1 ∧ 0 ≤ G2 ∧
      ∀ (hq : q ∈ M), ∀ y ∈ Metric.closedBall q (δ_q q hq),
        |g_q q hq y| ≤ G0 ∧ ‖fderiv ℝ (g_q q hq) y‖ ≤ G1 ∧
          ‖fderiv ℝ (fderiv ℝ (g_q q hq)) y‖ ≤ G2 := fun q ↦ by
    by_cases hq : q ∈ M
    · have hK := isCompact_closedBall q (δ_q q hq)
      have hKne : (Metric.closedBall q (δ_q q hq)).Nonempty :=
        ⟨q, mem_closedBall_self (hδ_q q hq).le⟩
      have hcd2 := (hg_cd_q q hq).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
      have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ (g_q q hq)) (U_q q hq) :=
        hcd2.fderiv_of_isOpen (hU_q q hq) (by norm_num)
      have hcd0 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ (g_q q hq))) (U_q q hq) :=
        hcd1.fderiv_of_isOpen (hU_q q hq) (by norm_num)
      obtain ⟨y0, -, hy0⟩ := hK.exists_isMaxOn hKne (hcd2.continuousOn.abs.mono (hcb_q q hq))
      obtain ⟨y1, -, hy1⟩ := hK.exists_isMaxOn hKne (hcd1.continuousOn.norm.mono (hcb_q q hq))
      obtain ⟨y2, -, hy2⟩ := hK.exists_isMaxOn hKne (hcd0.continuousOn.norm.mono (hcb_q q hq))
      exact ⟨|g_q q hq y0|, ‖fderiv ℝ (g_q q hq) y1‖, ‖fderiv ℝ (fderiv ℝ (g_q q hq)) y2‖,
        abs_nonneg _, norm_nonneg _, norm_nonneg _, fun _ y hy ↦ ⟨hy0 hy, hy1 hy, hy2 hy⟩⟩
    · exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun hq' ↦ (hq hq').elim⟩
  choose G0 G1 G2 hG0_nn hG1_nn hG2_nn hGq using hq_bnds
  set MG0 := s.sup' hs_ne G0; set MG1 := s.sup' hs_ne G1; set MG2 := s.sup' hs_ne G2
  have hMG0_nn : 0 ≤ MG0 := (hG0_nn _).trans (Finset.le_sup' G0 hs_ne.choose_spec)
  have hMG1_nn : 0 ≤ MG1 := (hG1_nn _).trans (Finset.le_sup' G1 hs_ne.choose_spec)
  have hMG2_nn : 0 ≤ MG2 := (hG2_nn _).trans (Finset.le_sup' G2 hs_ne.choose_spec)
  obtain ⟨C_nd0, C_nd1, C_nd2, hCnd0, hCnd1, hCnd2, hCnd⟩ := exists_uniform_normDet_bounds d k hMb
  refine ⟨r_ρ, lt_min (mongeRadius_pos hM) (by positivity), min_le_left _ _, ρ p_min, ρ p_max,
    C_nd0 * MG0, C_nd0 * (MG1 * M_bound) + MG0 * C_nd1,
    C_nd0 * (MG2 * M_bound ^ 2 + MG1 * M_bound) + MG0 * C_nd2 + 2 * C_nd1 * (MG1 * M_bound),
    hρ_pos p_min hp_minM, hp_min hp_maxM, by positivity, by positivity, by positivity,
    fun p hp ↦ ⟨hp_min hp, hp_max hp⟩, fun {p} hp e ↦ ?_⟩
  intro V ψ lam
  obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.mp (ht_cov hp)
  have hqs : q ∈ s := ht_fin.mem_toFinset.mpr hqt; have hqM : q ∈ M := ht_sub hqt
  simp only [hqM, ↓reduceDIte] at hpq
  have hδ_le : δ_min ≤ δ_q q hqM := (Finset.inf'_le δ_fun hqs).trans_eq (by simp [δ_fun, hqM])
  obtain ⟨hmap_e, hψ_cd3, hψ_bnd, hψ_imm, -⟩ := mongeComp_props hM hp e (min_le_left _ _)
  have hψ_cd2 : ContDiffOn ℝ 2 ψ V := hψ_cd3.of_le (by norm_num)
  have hmap_q : MapsTo ψ V (Metric.ball q (δ_q q hqM)) := fun z hz ↦ by
    have hz_lt : ‖z‖ < (7 / 16 : ℝ) * δ_min := (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
    have h87 := ((lem_divolManifold_part1 hM (by decide) hp).2 (e z) (hmap_e hz)).2
    rw [e.norm_map] at h87
    have hdp : dist p q < δ_q q hqM / 2 := hpq
    have hdzp : dist (ψ z) p < δ_q q hqM / 2 := by
      rw [dist_eq_norm]
      calc ‖ψ z - p‖ ≤ (8 / 7 : ℝ) * ‖z‖ := h87
        _ < (8 / 7 : ℝ) * ((7 / 16 : ℝ) * δ_min) := by gcongr
        _ = δ_min / 2 := by ring
        _ ≤ δ_q q hqM / 2 := by linarith [hδ_le]
    exact (dist_triangle (ψ z) p q).trans_lt (by linarith)
  have heq_on : Set.EqOn (ρ ∘ ψ) (g_q q hqM ∘ ψ) V := fun z hz ↦
    heq_q q hqM ⟨mongeChart_mem hM (by decide) hp (hmap_e hz),
      hcb_q q hqM (Metric.ball_subset_closedBall (hmap_q hz))⟩
  have hg_ball_cd2 : ContDiffOn ℝ 2 (g_q q hqM) (Metric.ball q (δ_q q hqM)) :=
    ((hg_cd_q q hqM).of_le (by norm_num)).mono (Metric.ball_subset_closedBall.trans (hcb_q q hqM))
  have hρψ_cd : ContDiffOn ℝ 2 (ρ ∘ ψ) V := (hg_ball_cd2.comp hψ_cd2 hmap_q).congr heq_on
  obtain ⟨-, hψ_cdBig, -, hψ_immBig, -⟩ := mongeComp_props hM hp e le_rfl
  have hnd_cd : ContDiffOn ℝ 2 (fun z ↦ (fderiv ℝ ψ z).normDet) V :=
    (contDiffOn_normDet_fderiv Metric.isOpen_ball hψ_cdBig hψ_immBig).1.mono
      (Metric.ball_subset_ball (min_le_left _ _))
  have hcb_g := comp_c2_bounds Metric.isOpen_ball Metric.isOpen_ball hg_ball_cd2 hψ_cd2 hmap_q
    (hG1_nn q) (hG2_nn q) hMb.le hMb.le
    (fun y hy ↦ (hGq q hqM y (Metric.ball_subset_closedBall hy)).2.1)
    (fun y hy ↦ (hGq q hqM y (Metric.ball_subset_closedBall hy)).2.2)
    (fun z hz ↦ norm_fd1 (hψ_bnd 1 (by decide) (by decide) z hz))
    (fun z hz ↦ norm_fd2 (hψ_bnd 2 (by decide) (by decide) z hz))
  have hρψ_bnds : ∀ z ∈ V, |ρ (ψ z)| ≤ MG0 ∧ ‖fderiv ℝ (ρ ∘ ψ) z‖ ≤ MG1 * M_bound ∧
      ‖fderiv ℝ (fderiv ℝ (ρ ∘ ψ)) z‖ ≤ MG2 * M_bound ^ 2 + MG1 * M_bound := fun z hz ↦ by
    have hev : ρ ∘ ψ =ᶠ[𝓝 z] g_q q hqM ∘ ψ :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ heq_on hw
    refine ⟨?_, ?_, ?_⟩
    · rw [show ρ (ψ z) = g_q q hqM (ψ z) from heq_on hz]
      exact (hGq q hqM (ψ z) (Metric.ball_subset_closedBall (hmap_q hz))).1.trans
        (Finset.le_sup' G0 hqs)
    · rw [hev.fderiv.eq_of_nhds]
      exact (hcb_g z hz).1.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' G1 hqs) hMb.le)
    · rw [hev.fderiv.fderiv.eq_of_nhds]
      exact (hcb_g z hz).2.trans (add_le_add (mul_le_mul_of_nonneg_right (Finset.le_sup' G2 hqs)
        (sq_nonneg _)) (mul_le_mul_of_nonneg_right (Finset.le_sup' G1 hqs) hMb.le))
  have hc := fun z (hz : z ∈ V) ↦ hCnd hM hp e z (Metric.ball_subset_ball (min_le_left _ _) hz)
  exact ⟨hρψ_cd, hnd_cd.mul hρψ_cd, mul_c2_bounds Metric.isOpen_ball hnd_cd hρψ_cd hCnd0 hCnd1
    hCnd2 hMG0_nn (mul_nonneg hMG1_nn hMb.le)
    (add_nonneg (mul_nonneg hMG2_nn (sq_nonneg _)) (mul_nonneg hMG1_nn hMb.le))
    (fun z hz ↦ (hc z hz).1) (fun z hz ↦ (hc z hz).2.1) (fun z hz ↦ (hc z hz).2.2)
    (fun z hz ↦ (hρψ_bnds z hz).1) (fun z hz ↦ (hρψ_bnds z hz).2.1)
    (fun z hz ↦ (hρψ_bnds z hz).2.2)⟩

end

end Papers.arxiv_2509_23357
