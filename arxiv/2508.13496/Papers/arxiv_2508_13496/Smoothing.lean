module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingfan Xia, Zhenwei Lin, Qi Deng,
   "Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz
   Continuity", arXiv:2508.13496, https://arxiv.org/abs/2508.13496. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import Papers.arxiv_2508_13496.Defs

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Randomized Ball Smoothing Under Subgradient Growth

Formalizes Section 3.1–3.2 and Appendices C.4–C.7 of Xia, Lin, and Deng (`arXiv:2508.13496`):

1. **Radial ball truncation** (`TauCeti.projClosedBall`): nonexpansive projection onto
   `closedBall x₀ R` and local reduction of `ballSmoothedFun` to globally Lipschitz truncations.
2. **Lemma 2 (`lem:final`)**: $C^1$ regularity of `ballSmoothedFun δ f`, Rademacher integral
   representation of `gradient (ballSmoothedFun δ f) x`, and inclusion in the Goldstein
   `δ`-subdifferential `goldsteinSubdiff f δ x`.
3. **Proposition 2 (`prop:smoothness`) & Lemma 3 (`lem:smoothness_descent`)**: uniform
   approximation bound, local gradient norm and Lipschitz bounds, counterexample and repaired
   statement for `(α, β)`-growth of `ballSmoothedFun δ f`, the `(c, δ)`-local smoothness bound via
   the Euclidean unit-ball cap ratio, and the quadratic descent inequality.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module ProbabilityTheory Set TauCeti.Probability Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### 1. Radial Ball Truncation (`TauCeti.projClosedBall`) -/

section RadialTruncation

/-- Under `HasSubgradGrowth f α β` and `0 ≤ R`, `f ∘ TauCeti.projClosedBall x₀ R` is globally
`(α x₀ + β x₀ R)`-Lipschitz. -/
theorem lipschitzWith_comp_projClosedBall {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (x₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith ⟨α x₀ + β x₀ R, add_nonneg (hf.alpha_nonneg x₀) (hf.beta_nonneg x₀ hR)⟩
      (f ∘ TauCeti.projClosedBall x₀ R) := by
  have hlip := lipschitzOnWith_closedBall_of_hasSubgradGrowth hf x₀ hR
  have hproj : LipschitzWith 1 (TauCeti.projClosedBall x₀ R) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [dist_eq_norm] using TauCeti.norm_projClosedBall_sub_projClosedBall_le x₀ hR u v
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  calc dist (f (TauCeti.projClosedBall x₀ R u)) (f (TauCeti.projClosedBall x₀ R v))
      ≤ (α x₀ + β x₀ R) *
          dist (TauCeti.projClosedBall x₀ R u) (TauCeti.projClosedBall x₀ R v) :=
        hlip.dist_le_mul _ (TauCeti.mem_closedBall_projClosedBall hR u)
          _ (TauCeti.mem_closedBall_projClosedBall hR v)
    _ ≤ (α x₀ + β x₀ R) * ((1 : ℝ≥0) * dist u v) :=
        mul_le_mul_of_nonneg_left (hproj.dist_le_mul u v)
          (add_nonneg (hf.alpha_nonneg x₀) (hf.beta_nonneg x₀ hR))
    _ = (α x₀ + β x₀ R) * dist u v := by simp

/-- `f ∘ TauCeti.projClosedBall x₀ R` agrees with `f` on `closedBall x₀ R`. -/
theorem eqOn_comp_projClosedBall {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → α) (x₀ : E) (R : ℝ) :
    EqOn (f ∘ TauCeti.projClosedBall x₀ R) f (closedBall x₀ R) :=
  fun _ hx ↦ congrArg f (TauCeti.projClosedBall_of_mem_closedBall hx)

/-- On `closedBall x₀ r` (`0 ≤ r`, `0 ≤ δ`), `ballSmoothedFun δ f` agrees with
`ballSmoothedFun δ (f ∘ TauCeti.projClosedBall x₀ (r + δ))`. -/
theorem ballSmoothedFun_eq_comp_projClosedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (x₀ : E) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) {x : E}
    (hx : x ∈ closedBall x₀ r) :
    NonsmoothOptimization.ballSmoothedFun δ f x =
      NonsmoothOptimization.ballSmoothedFun δ (f ∘ TauCeti.projClosedBall x₀ (r + δ)) x := by
  let _ := hr
  rw [NonsmoothOptimization.ballSmoothedFun_def, NonsmoothOptimization.ballSmoothedFun_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu
  have hmem : x + δ • u ∈ closedBall x₀ (r + δ) := by
    rw [mem_closedBall, dist_eq_norm, show x + δ • u - x₀ = (x - x₀) + δ • u by abel]
    have hx' : ‖x - x₀‖ ≤ r := by rwa [← dist_eq_norm, ← mem_closedBall]
    have hu' : ‖u‖ ≤ 1 := by simpa using hu
    calc ‖(x - x₀) + δ • u‖ ≤ ‖x - x₀‖ + ‖δ • u‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + δ * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hδ]
      _ ≤ r + δ * 1 := add_le_add hx' (mul_le_mul_of_nonneg_left hu' hδ)
      _ = r + δ := by ring
  exact (congrArg f (TauCeti.projClosedBall_of_mem_closedBall hmem)).symm

/-- On `ball x₀ r` (`0 ≤ r`, `0 ≤ δ`), `ballSmoothedFun δ f` agrees with
`ballSmoothedFun δ (f ∘ TauCeti.projClosedBall x₀ (r + δ))`. -/
theorem eqOn_ballSmoothedFun_comp_projClosedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (x₀ : E) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) :
    EqOn (NonsmoothOptimization.ballSmoothedFun δ f)
      (NonsmoothOptimization.ballSmoothedFun δ (f ∘ TauCeti.projClosedBall x₀ (r + δ)))
      (ball x₀ r) :=
  fun _ hx ↦ ballSmoothedFun_eq_comp_projClosedBall f x₀ hr hδ (ball_subset_closedBall hx)

end RadialTruncation

/-! ### 2. Lemma 2 (`lem:final`, `main.tex` lines 371–375) -/

section Lemma2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lemma 2 (`lem:final`, regularity)**: Under `(α, β)`-subgradient growth and `0 < δ`,
`ballSmoothedFun δ f` is continuously differentiable ($C^1$) on `E`. -/
theorem contDiff_ballSmoothedFun_of_hasSubgradGrowth {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (NonsmoothOptimization.ballSmoothedFun δ f) :=
  NonsmoothOptimization.contDiff_ballSmoothedFun_of_continuous hf.locallyLipschitz.continuous hδ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma eventuallyEq_projClosedBall_shift (f : E → ℝ) (x : E) {δ : ℝ} (hδ : 0 < δ)
    {w : E} (hw : w ∈ closedBall (0 : E) 1) :
    (f ∘ TauCeti.projClosedBall x (δ + 1)) =ᶠ[𝓝 (x + δ • w)] f := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
  have hz' : ‖z - (x + δ • w)‖ < 1 := by simpa [dist_eq_norm] using hz
  have hw' : ‖w‖ ≤ 1 := by simpa using hw
  have hmem : z ∈ closedBall x (δ + 1) := by
    rw [mem_closedBall, dist_eq_norm, show z - x = (z - (x + δ • w)) + δ • w by abel]
    calc ‖(z - (x + δ • w)) + δ • w‖ ≤ ‖z - (x + δ • w)‖ + δ * ‖w‖ := by
          simpa [norm_smul, Real.norm_of_nonneg hδ.le] using norm_add_le (z - (x + δ • w)) (δ • w)
      _ ≤ 1 + δ * 1 := add_le_add hz'.le (mul_le_mul_of_nonneg_left hw' hδ.le)
      _ = δ + 1 := by ring
  exact congrArg f (TauCeti.projClosedBall_of_mem_closedBall hmem)

private lemma integrable_gradient_comp_ball_shift {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    Integrable (fun w : E ↦ gradient f (x + δ • w)) (uniformBallMeasure (0 : E) 1) := by
  let g : E → ℝ := f ∘ TauCeti.projClosedBall x (δ + 1)
  have hg := lipschitzWith_comp_projClosedBall hf x (by positivity : 0 ≤ δ + 1)
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have hint := L.integrable_comp (NonsmoothOptimization.integrable_fderiv_comp_ball_shift hg δ x)
  refine hint.congr ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with w hw
  change L (fderiv ℝ g (x + δ • w)) = gradient f (x + δ • w)
  rw [(eventuallyEq_projClosedBall_shift f x hδ hw).fderiv_eq]
  rfl

/-- **Lemma 2 (`lem:final`, integral formula)**: Under `(α, β)`-subgradient growth and `0 < δ`,
`gradient (ballSmoothedFun δ f) x = 𝔼_{w ~ Unif(B(0, 1))} [gradient f (x + δ • w)]`. -/
theorem gradient_ballSmoothedFun_eq_integral_gradient {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    gradient (NonsmoothOptimization.ballSmoothedFun δ f) x =
      ∫ w, gradient f (x + δ • w) ∂uniformBallMeasure (0 : E) 1 := by
  let g : E → ℝ := f ∘ TauCeti.projClosedBall x (δ + 1)
  have hg := lipschitzWith_comp_projClosedBall hf x (by positivity : 0 ≤ δ + 1)
  have hloc : NonsmoothOptimization.ballSmoothedFun δ f =ᶠ[𝓝 x]
      NonsmoothOptimization.vecBallSmooth δ g := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    rw [NonsmoothOptimization.vecBallSmooth_eq_ballSmoothedFun]
    dsimp only [g]
    rw [show δ + 1 = 1 + δ by ring]
    exact ballSmoothedFun_eq_comp_projClosedBall f x zero_le_one hδ.le (ball_subset_closedBall hz)
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  change L (fderiv ℝ (NonsmoothOptimization.ballSmoothedFun δ f) x) = _
  rw [hloc.fderiv_eq, NonsmoothOptimization.fderiv_vecBallSmooth_eq_integral_fderiv hg hδ x,
    ← L.integral_comp_comm (NonsmoothOptimization.integrable_fderiv_comp_ball_shift hg δ x)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with w hw
  change L (fderiv ℝ g (x + δ • w)) = gradient f (x + δ • w)
  rw [(eventuallyEq_projClosedBall_shift f x hδ hw).fderiv_eq]
  rfl

/-- **Lemma 2 (`lem:final`, Goldstein inclusion)**: Under `(α, β)`-subgradient growth and `0 < δ`,
`gradient (ballSmoothedFun δ f) x ∈ goldsteinSubdiff f δ x` for every `x : E`. -/
theorem gradient_ballSmoothedFun_mem_goldsteinSubdiff {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    gradient (NonsmoothOptimization.ballSmoothedFun δ f) x ∈
      NonsmoothOptimization.goldsteinSubdiff f δ x := by
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  set S := NonsmoothOptimization.goldsteinSubdiff f δ x
  have hS_closed : IsClosed S := isClosed_closure
  have hS_conv : Convex ℝ S := (convex_convexHull ℝ _).closure
  let g : E → ℝ := f ∘ TauCeti.projClosedBall x (δ + 1)
  have hg := lipschitzWith_comp_projClosedBall hf x (by positivity : 0 ≤ δ + 1)
  have hae_mem : ∀ᵐ w ∂uniformBallMeasure (0 : E) 1, gradient f (x + δ • w) ∈ S := by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1,
      NonsmoothOptimization.ae_differentiableAt_ball_shift hg hδ x] with w hw hdiff_g
    have hdiff_f : DifferentiableAt ℝ f (x + δ • w) :=
      hdiff_g.congr_of_eventuallyEq (eventuallyEq_projClosedBall_shift f x hδ hw).symm
    have hjac : fderiv ℝ f (x + δ • w) ∈ VariationalAnalysis.clarkeJacobian f (x + δ • w) :=
      VariationalAnalysis.fderiv_mem_clarkeJacobian hdiff_f
    have hloc := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      hf.locallyLipschitz (x + δ • w)
    rw [VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hloc] at hjac
    have hclarke : gradient f (x + δ • w) ∈ NonsmoothOptimization.clarkeGradSet f (x + δ • w) := by
      rw [NonsmoothOptimization.mem_clarkeGradSet_iff]
      simpa [gradient] using hjac
    have hball : x + δ • w ∈ closedBall x δ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      have hw' : ‖w‖ ≤ 1 := by simpa using hw
      exact (mul_le_mul_of_nonneg_left hw' hδ.le).trans_eq (mul_one δ)
    exact NonsmoothOptimization.clarkeGradBall_subset_goldsteinSubdiff f δ x
      (NonsmoothOptimization.mem_clarkeGradBall_iff.2 ⟨x + δ • w, hball, hclarke⟩)
  rw [gradient_ballSmoothedFun_eq_integral_gradient hf hδ x]
  have hint := integrable_gradient_comp_ball_shift hf hδ x
  by_contra hnot
  obtain ⟨l, c, hlS, hlc⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hnot
  have hle : ∫ w, l (gradient f (x + δ • w)) ∂uniformBallMeasure (0 : E) 1 ≤ c := by
    rw [← show (∫ _ : E, c ∂uniformBallMeasure (0 : E) 1) = c by simp]
    exact integral_mono_ae (l.integrable_comp hint) (integrable_const c)
      (hae_mem.mono fun w hw ↦ (hlS _ hw).le)
  linarith [l.integral_comp_comm hint]

/-- Any point `x` with `‖gradient (ballSmoothedFun δ f) x‖ ≤ ε` (`0 < δ`) is `(δ, ε)`-approximate
Goldstein stationary for `f`. -/
theorem isApproxGoldsteinStationary_of_norm_gradient_ballSmoothedFun_le {f : E → ℝ} {α : E → ℝ}
    {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β) {δ ε : ℝ} (hδ : 0 < δ) {x : E}
    (hgrad : ‖gradient (NonsmoothOptimization.ballSmoothedFun δ f) x‖ ≤ ε) :
    NonsmoothOptimization.IsApproxGoldsteinStationary f δ ε x :=
  ⟨gradient (NonsmoothOptimization.ballSmoothedFun δ f) x,
    gradient_ballSmoothedFun_mem_goldsteinSubdiff hf hδ x, hgrad⟩

end Lemma2

/-! ### 3. Proposition 2 (`prop:smoothness`) & Lemma 3 (`lem:smoothness_descent`) -/

section Proposition2AndLemma3

/-- Local smoothness modulus `L_{c, δ}(x, r) = c * √d * (2 α(x) + β(x, δ) + β(x, r + δ)) / (2 δ)`
from Proposition 2(3) (`main.tex` eq. in `prop:smoothness`). -/
def localSmoothness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) (r : ℝ) : ℝ :=
  c * Real.sqrt (Module.finrank ℝ E) * (2 * α x + β x δ + β x (r + δ)) / (2 * δ)

/-- Definitional formula for `localSmoothness`. -/
theorem localSmoothness_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) (r : ℝ) :
    localSmoothness c δ α β x r =
      c * Real.sqrt (Module.finrank ℝ E) * (2 * α x + β x δ + β x (r + δ)) / (2 * δ) := rfl

/-- Nonnegativity of `localSmoothness c δ α β x r` for `0 ≤ c`, `0 < δ`, and `0 ≤ r`. -/
theorem localSmoothness_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ r : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hr : 0 ≤ r) (x : E) :
    0 ≤ localSmoothness c δ α β x r := by
  unfold localSmoothness
  have h1 := hf.alpha_nonneg x
  have h2 := hf.beta_nonneg x hδ.le
  have h3 := hf.beta_nonneg x (add_nonneg hr hδ.le)
  positivity

/-- Monotonicity of `r ↦ localSmoothness c δ α β x r` on `[0, ∞)` for `0 ≤ c` and `0 < δ`. -/
theorem monotoneOn_localSmoothness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (x : E) :
    MonotoneOn (localSmoothness c δ α β x) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  unfold localSmoothness
  have hβ : β x (r₁ + δ) ≤ β x (r₂ + δ) :=
    hf.monotoneOn_beta x (add_nonneg hr₁ hδ.le) (add_nonneg hr₂ hδ.le) (by linarith)
  have hfac : 0 ≤ c * Real.sqrt (Module.finrank ℝ E) := by positivity
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) hfac) (by positivity)

section DimProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Proposition 2, Part 1 (`prop:smoothness`)**: Uniform pointwise approximation bound
`|ballSmoothedFun δ f x - f x| ≤ δ * (α x + β x δ)` for `0 ≤ δ`. -/
theorem abs_ballSmoothedFun_sub_le_of_hasSubgradGrowth {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 ≤ δ) (x : E) :
    |NonsmoothOptimization.ballSmoothedFun δ f x - f x| ≤ δ * (α x + β x δ) := by
  have heq := ballSmoothedFun_eq_comp_projClosedBall f x le_rfl hδ (mem_closedBall_self le_rfl)
  rw [zero_add] at heq
  have hfx : (f ∘ TauCeti.projClosedBall x δ) x = f x :=
    congrArg f (TauCeti.projClosedBall_of_mem_closedBall (mem_closedBall_self hδ))
  rw [heq, ← hfx]
  exact NonsmoothOptimization.abs_ballSmoothedFun_sub_le
    (lipschitzWith_comp_projClosedBall hf x hδ) hδ x

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_gradient_le_alpha {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (z : E) :
    ‖gradient f z‖ ≤ α z := by
  by_cases hd : DifferentiableAt ℝ f z
  · change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f z)‖ ≤ α z
    rw [LinearIsometryEquiv.norm_map]
    exact hf.norm_clarkeJacobian_le z _ (VariationalAnalysis.fderiv_mem_clarkeJacobian hd)
  · simp [gradient, fderiv_zero_of_not_differentiableAt hd, hf.alpha_nonneg z]

/-- **Proposition 2, Part 2 shifted gradient bound**: For `0 < δ` and all `x, y : E`,
`‖gradient (ballSmoothedFun δ f) y‖ ≤ α x + β x (‖x - y‖ + δ)`. -/
theorem norm_gradient_ballSmoothedFun_le_of_dist {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x y : E) :
    ‖gradient (NonsmoothOptimization.ballSmoothedFun δ f) y‖ ≤ α x + β x (‖x - y‖ + δ) := by
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  rw [gradient_ballSmoothedFun_eq_integral_gradient hf hδ y]
  refine (norm_integral_le_of_norm_le (integrable_const (α x + β x (‖x - y‖ + δ))) ?_).trans_eq
    (by simp)
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with w hw
  have hw' : ‖w‖ ≤ 1 := by simpa using hw
  have hdist : ‖(y + δ • w) - x‖ ≤ ‖x - y‖ + δ := by
    rw [show (y + δ • w) - x = (y - x) + δ • w by abel]
    calc ‖(y - x) + δ • w‖ ≤ ‖y - x‖ + δ * ‖w‖ := by
          simpa [norm_smul, Real.norm_of_nonneg hδ.le] using norm_add_le (y - x) (δ • w)
      _ ≤ ‖x - y‖ + δ := by
          rw [norm_sub_rev]
          linarith [mul_le_mul_of_nonneg_left hw' hδ.le]
  exact (norm_gradient_le_alpha hf _).trans (hf.alpha_le_add_beta x (y + δ • w) hdist)

/-- **Proposition 2, Part 2 gradient norm bound**: For `0 < δ`,
`‖gradient (ballSmoothedFun δ f) x‖ ≤ α x + β x δ`. -/
theorem norm_gradient_ballSmoothedFun_le {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    ‖gradient (NonsmoothOptimization.ballSmoothedFun δ f) x‖ ≤ α x + β x δ := by
  simpa using norm_gradient_ballSmoothedFun_le_of_dist hf hδ x x

/-- **Proposition 2, Part 2 local Lipschitz bound**: For `0 ≤ δ` and all `x, y : E`,
`|ballSmoothedFun δ f x - ballSmoothedFun δ f y| ≤ (α x + β x (‖x - y‖ + δ)) * ‖x - y‖`. -/
theorem abs_ballSmoothedFun_sub_ballSmoothedFun_le {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 ≤ δ) (x y : E) :
    |NonsmoothOptimization.ballSmoothedFun δ f x -
        NonsmoothOptimization.ballSmoothedFun δ f y| ≤
      (α x + β x (‖x - y‖ + δ)) * ‖x - y‖ := by
  set r := ‖x - y‖
  have hr : 0 ≤ r := norm_nonneg _
  have hR : 0 ≤ r + δ := add_nonneg hr hδ
  have hx := ballSmoothedFun_eq_comp_projClosedBall f x hr hδ (mem_closedBall_self hr)
  have hy_mem : y ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hy := ballSmoothedFun_eq_comp_projClosedBall f x hr hδ hy_mem
  rw [hx, hy]
  have hdist := (NonsmoothOptimization.lipschitzWith_ballSmoothedFun
    (lipschitzWith_comp_projClosedBall hf x hR) δ).dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm] at hdist
  exact hdist

end DimProps

/-- **Counterexample to the literal `(α̃, β̃)`-growth claim in Proposition 2, Part 2**:
On `E = ℝ`, `f x = (1 / 2) * x ^ 2` is nonnegative, coercive (so `ballSmoothedFun 1 f` has bounded
sublevel sets), and satisfies `HasSubgradGrowth f α β` with `α x = |x|` and
`β x r = |x| + (|x| + r)` via Example 4, yet for `δ = 1` the literal pair
`α̃ x = α x + β x 1` and `β̃ x r = β x (r + 1)` violates `|α̃ 0 - α̃ 2| ≤ β̃ 0 ‖2 - 0‖`. -/
theorem counterexample_prop2_part2_subgradGrowth :
    let f : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
    let α : ℝ → ℝ := fun x ↦ |x|
    let β : ℝ → ℝ → ℝ := fun x r ↦ |x| + (|x| + r)
    (∀ x : ℝ, 0 ≤ f x) ∧
      (∀ ν : ℝ, Bornology.IsBounded {x : ℝ | NonsmoothOptimization.ballSmoothedFun 1 f x ≤ ν}) ∧
      HasSubgradGrowth f α β ∧
      ¬ HasSubgradGrowth (NonsmoothOptimization.ballSmoothedFun 1 f)
        (fun x ↦ α x + β x 1) (fun x r ↦ β x (r + 1)) := by
  dsimp only
  have hf_grad (x : ℝ) : HasGradientAt (fun z : ℝ ↦ (1 / 2) * z ^ 2) x x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2) * z ^ 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [InnerProductSpace.toDual_apply_apply, mul_comm])
  have hf_sub := hasSubgradGrowth_of_lipschitzWith_gradient hf_grad LipschitzWith.id
  have hgrowth : HasSubgradGrowth (fun x : ℝ ↦ (1 / 2) * x ^ 2) (fun x ↦ |x|)
      (fun x r ↦ |x| + (|x| + r)) := by
    have hmain := hasSubgradGrowth_of_radial_monotone (γ := fun t : ℝ ↦ t)
      hf_sub.locallyLipschitz continuousOn_id (fun _ ht ↦ ht) (monotone_id.monotoneOn _)
      (fun x ζ hζ ↦ hf_sub.norm_clarkeGradSubdiff_le x hζ)
    simpa only [Real.norm_eq_abs] using hmain
  refine ⟨fun x ↦ by positivity, fun ν ↦ ?_, hgrowth, fun h ↦ ?_⟩
  · set R := 7 + 2 * max ν 0
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun x hx ↦ ?_
    simp only [mem_ofPred_eq] at hx
    have habs := abs_ballSmoothedFun_sub_le_of_hasSubgradGrowth hgrowth zero_le_one x
    have hlow : (1 / 2 : ℝ) * |x| ^ 2 - (3 * |x| + 1) ≤
        NonsmoothOptimization.ballSmoothedFun 1 (fun z : ℝ ↦ (1 / 2) * z ^ 2) x := by
      rw [sq_abs]; linarith [(abs_le.1 habs).1]
    have hν : NonsmoothOptimization.ballSmoothedFun 1 (fun z : ℝ ↦ (1 / 2) * z ^ 2) x ≤
        max ν 0 := hx.trans (le_max_left _ _)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_contra hgt
    push Not at hgt
    have hM0 : 0 ≤ max ν 0 := le_max_right ν 0
    have hR_def : R = 7 + 2 * max ν 0 := rfl
    have hprod : (1 + 2 * max ν 0) * 7 < (|x| - 6) * |x| :=
      mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by linarith)
    linarith
  · have habs := h.abs_alpha_sub_le 0 2
    norm_num at habs

/-! #### Unit-Ball Cap Volume Ratio and Proposition 2, Part 3 -/

private def unitBallVol (n : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

private lemma unitBallVol_pos (n : ℕ) : 0 < unitBallVol n :=
  div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) n) (Real.Gamma_pos_of_pos (by positivity))

private lemma unitBallVol_zero : unitBallVol 0 = 1 := by
  simp [unitBallVol, Real.Gamma_one]

private lemma unitBallVol_one : unitBallVol 1 = 2 := by
  unfold unitBallVol
  rw [Nat.cast_one, pow_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp [hpi]

private lemma unitBallVol_two : unitBallVol 2 = Real.pi := by
  unfold unitBallVol
  rw [Nat.cast_ofNat, Real.sq_sqrt Real.pi_pos.le, show (2 : ℝ) / 2 + 1 = 2 by norm_num,
    Real.Gamma_two, div_one]

private lemma unitBallVol_add_two (m : ℕ) :
    unitBallVol (m + 2) = (2 * Real.pi / ((m : ℝ) + 2)) * unitBallVol m := by
  unfold unitBallVol
  have hs : (m : ℝ) / 2 + 1 ≠ 0 := by positivity
  rw [pow_add, Real.sq_sqrt Real.pi_pos.le, Nat.cast_add, Nat.cast_ofNat,
    show ((m : ℝ) + 2) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 by ring, Real.Gamma_add_one hs]
  have h1 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h2 : Real.Gamma ((m : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [h1, h2]

private lemma unitBallVol_ratio_le :
    ∀ d : ℕ, 1 ≤ d → unitBallVol (d - 1) / unitBallVol d ≤ Real.sqrt d / 2
  | 0, h => absurd h (by decide)
  | 1, _ => by rw [Nat.sub_self, unitBallVol_zero, unitBallVol_one, Nat.cast_one, Real.sqrt_one]
  | 2, _ => by
      rw [show 2 - 1 = 1 from rfl, unitBallVol_one, unitBallVol_two, Nat.cast_ofNat]
      rw [div_le_div_iff₀ Real.pi_pos two_pos]
      have hsq : (2 * 2 : ℝ) ^ 2 ≤ (Real.sqrt 2 * Real.pi) ^ 2 := by
        rw [mul_pow (Real.sqrt 2), Real.sq_sqrt zero_le_two]
        nlinarith [Real.pi_gt_three]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  | m + 3, _ => by
      have ih := unitBallVol_ratio_le (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih
      rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 = (m + 1) + 2 from rfl,
        unitBallVol_add_two m, unitBallVol_add_two (m + 1)]
      have hpos1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hpos2 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hv : unitBallVol (m + 1) ≠ 0 := (unitBallVol_pos (m + 1)).ne'
      have hrec : (2 * Real.pi / ((m : ℝ) + 2) * unitBallVol m) /
          (2 * Real.pi / (((m + 1 : ℕ) : ℝ) + 2) * unitBallVol (m + 1)) =
          (((m : ℝ) + 3) / ((m : ℝ) + 2)) * (unitBallVol m / unitBallVol (m + 1)) := by
        push_cast
        field_simp [hpos1.ne', hpos2.ne', hpi, hv]
        ring
      rw [hrec]
      have hstep : (((m : ℝ) + 3) / ((m : ℝ) + 2)) * (unitBallVol m / unitBallVol (m + 1)) ≤
          (((m : ℝ) + 3) / ((m : ℝ) + 2)) * (Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      refine hstep.trans ?_
      have hsq : ((((m : ℝ) + 3) / ((m : ℝ) + 2)) * Real.sqrt ((m : ℝ) + 1)) ^ 2 ≤
          (Real.sqrt ((m : ℝ) + 3)) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hpos1)]
        nlinarith
      have hle : (((m : ℝ) + 3) / ((m : ℝ) + 2)) * Real.sqrt ((m : ℝ) + 1) ≤
          Real.sqrt ((m : ℝ) + 3) :=
        le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
      rw [show (((m + 1 : ℕ) + 2 : ℕ) : ℝ) = (m : ℝ) + 3 by push_cast; ring,
        show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
      linarith

private lemma volume_unitBall_euclidean (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) = ENNReal.ofReal (unitBallVol n) := by
  cases n with
  | zero =>
    rw [volume_euclideanSpace_eq_dirac, Measure.dirac_apply' 0 measurableSet_ball,
      Set.indicator_of_mem (mem_ball_self one_pos), Pi.one_apply, unitBallVol_zero,
      ENNReal.ofReal_one]
  | succ m =>
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rfl

private lemma volume_ball_diff_unit_single_le (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
        (ball 0 1 \ ball (r • EuclideanSpace.single 0 1) 1) ≤
      ENNReal.ofReal (r * unitBallVol n) := by
  let En1 := EuclideanSpace ℝ (Fin (n + 1))
  let En := EuclideanSpace ℝ (Fin n)
  let Ψ : En1 ≃ᵐ ℝ × En :=
    ((MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)))
  have hmpΨ : MeasurePreserving Ψ volume volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)).trans
      ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin n)))
  have hmp : MeasurePreserving Ψ.symm volume volume := hmpΨ.symm
  let A : Set En1 := ball 0 1 \ ball (r • EuclideanSpace.single 0 1) 1
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  rw [← hmp.measure_preimage hA_meas.nullMeasurableSet]
  change (volume : Measure ℝ).prod (volume : Measure En) (Ψ.symm ⁻¹' A) ≤ _
  rw [Measure.prod_apply_symm (Ψ.symm.measurable hA_meas)]
  have hfiber (z : En) :
      (volume : Measure ℝ) ((fun t : ℝ ↦ (t, z)) ⁻¹' (Ψ.symm ⁻¹' A)) ≤
        (ball (0 : En) 1).indicator (fun _ ↦ ENNReal.ofReal r) z := by
    by_cases hz : z ∈ ball (0 : En) 1
    · rw [Set.indicator_of_mem hz]
      have hz_lt : ‖z‖ < 1 := by simpa using hz
      have h1mz : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      set a := Real.sqrt (1 - ‖z‖ ^ 2)
      have ha_pos : 0 < a := Real.sqrt_pos.2 h1mz
      have ha_sq : a ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt h1mz.le
      have hsub : ((fun t : ℝ ↦ (t, z)) ⁻¹' (Ψ.symm ⁻¹' A)) ⊆ Ioc (-a) (-a + r) := by
        intro t ht
        obtain ⟨ht_in, ht_out⟩ := ht
        set y := Ψ.symm (t, z)
        have hΨy : Ψ y = (t, z) := Ψ.apply_symm_apply (t, z)
        have hy0 : y.ofLp 0 = t := congrArg Prod.fst hΨy
        have hy_succ (j : Fin n) : y.ofLp j.succ = z.ofLp j :=
          congrArg (fun w : En ↦ w.ofLp j) (congrArg Prod.snd hΨy)
        have hnorm_y : ‖y‖ ^ 2 = t ^ 2 + ‖z‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, hy0,
            EuclideanSpace.real_norm_sq_eq]
          simp_rw [hy_succ]
        let e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
        let wsh : EuclideanSpace ℝ (Fin (n + 1)) := y - r • e0
        have hsh0 : wsh.ofLp 0 = t - r := by
          rw [PiLp.sub_apply, PiLp.smul_apply, hy0]
          simp [e0]
        have hsh_succ (j : Fin n) : wsh.ofLp j.succ = z.ofLp j := by
          rw [PiLp.sub_apply, PiLp.smul_apply, hy_succ]
          simp [e0]
        have hnorm_shift : ‖y - r • EuclideanSpace.single 0 1‖ ^ 2 = (t - r) ^ 2 + ‖z‖ ^ 2 := by
          change ‖wsh‖ ^ 2 = (t - r) ^ 2 + ‖z‖ ^ 2
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, hsh0,
            EuclideanSpace.real_norm_sq_eq]
          simp_rw [hsh_succ]
        have hy_lt : ‖y‖ < 1 := by simpa [y] using ht_in
        have hy_ge : 1 ≤ ‖y - r • EuclideanSpace.single 0 1‖ := by
          simpa [y, mem_ball, dist_eq_norm] using ht_out
        have ht_sq : t ^ 2 < a ^ 2 := by nlinarith [norm_nonneg y]
        have htr_sq : a ^ 2 ≤ (t - r) ^ 2 := by
          nlinarith [norm_nonneg (y - r • EuclideanSpace.single 0 1)]
        have ht_gt : -a < t := by nlinarith
        have ht_lt : t < a := by nlinarith
        refine ⟨ht_gt, ?_⟩
        by_contra hgt
        push Not at hgt
        have hprod : 0 < (a - (t - r)) * (a + (t - r)) :=
          mul_pos (by linarith) (by linarith)
        nlinarith
      calc (volume : Measure ℝ) ((fun t : ℝ ↦ (t, z)) ⁻¹' (Ψ.symm ⁻¹' A))
          ≤ volume (Ioc (-a) (-a + r)) := measure_mono hsub
        _ = ENNReal.ofReal ((-a + r) - (-a)) := Real.volume_Ioc
        _ = ENNReal.ofReal r := by ring_nf
    · rw [Set.indicator_of_notMem hz]
      have hempty : ((fun t : ℝ ↦ (t, z)) ⁻¹' (Ψ.symm ⁻¹' A)) = ∅ := by
        ext t
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        rintro ⟨ht_in, -⟩
        set y := Ψ.symm (t, z)
        have hΨy : Ψ y = (t, z) := Ψ.apply_symm_apply (t, z)
        have hy0 : y.ofLp 0 = t := congrArg Prod.fst hΨy
        have hy_succ (j : Fin n) : y.ofLp j.succ = z.ofLp j :=
          congrArg (fun w : En ↦ w.ofLp j) (congrArg Prod.snd hΨy)
        have hnorm_y : ‖y‖ ^ 2 = t ^ 2 + ‖z‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, hy0,
            EuclideanSpace.real_norm_sq_eq]
          simp_rw [hy_succ]
        have hy_lt : ‖y‖ < 1 := by simpa [y] using ht_in
        have hz_lt : ‖z‖ < 1 := by
          have : ‖z‖ ^ 2 < 1 := by nlinarith [sq_nonneg t, norm_nonneg y]
          nlinarith [norm_nonneg z]
        exact hz (by simpa using hz_lt)
      simp [hempty]
  calc ∫⁻ z : En, (volume : Measure ℝ) ((fun t : ℝ ↦ (t, z)) ⁻¹' (Ψ.symm ⁻¹' A)) ∂volume
      ≤ ∫⁻ z : En, (ball (0 : En) 1).indicator (fun _ ↦ ENNReal.ofReal r) z ∂volume :=
        lintegral_mono hfiber
    _ = ENNReal.ofReal r * (volume : Measure En) (ball 0 1) := by
        rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
    _ = ENNReal.ofReal (r * unitBallVol n) := by
        rw [volume_unitBall_euclidean n, ← ENNReal.ofReal_mul hr.le]

private lemma uniformBallMeasure_compl_ball_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h1 : 1 ≤ Module.finrank ℝ E) (u : E) :
    (uniformBallMeasure (0 : E) 1).real (ball u 1)ᶜ ≤
      (Real.sqrt (Module.finrank ℝ E) / 2) * ‖u‖ := by
  by_cases hu : u = 0
  · subst hu
    have h0 : (uniformBallMeasure (0 : E) 1) (ball (0 : E) 1)ᶜ = 0 := by
      rw [uniformBallMeasure_apply one_ne_zero, inter_compl_self, measure_empty, ENNReal.zero_div]
    simp [measureReal_def, h0]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Module.finrank ℝ E = n + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  let s : Set (Fin (n + 1)) := {0}
  let v : Fin (n + 1) → E := fun _ ↦ ‖u‖⁻¹ • u
  have hv_ortho : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun ⟨i, _⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
    · simp only [Set.domRestrict_apply, v, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le),
        inv_mul_cancel₀ hu_pos.ne']
    · rw [mem_singleton_iff] at hi hj
      exact absurd (Subtype.ext (hi.trans hj.symm)) hij
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [hn]) hv_ortho
  have hb0 : b 0 = ‖u‖⁻¹ • u := hb 0 (mem_singleton 0)
  have hbu : b.repr u = ‖u‖ • EuclideanSpace.single 0 1 := by
    have hu_eq : u = ‖u‖ • b 0 := by rw [hb0, smul_inv_smul₀ hu_pos.ne']
    conv_lhs => rw [hu_eq]
    rw [map_smul, OrthonormalBasis.repr_self]
  have hmp : MeasurePreserving b.repr volume volume := b.measurePreserving_repr
  have hvol_diff : (volume : Measure E) (ball 0 1 \ ball u 1) ≤
      ENNReal.ofReal (‖u‖ * unitBallVol n) := by
    have hpre : b.repr ⁻¹' (ball 0 1 \ ball (‖u‖ • EuclideanSpace.single 0 1) 1) =
        ball 0 1 \ ball u 1 := by
      rw [Set.preimage_sdiff, ← hbu, b.repr.preimage_ball, b.repr.preimage_ball,
        map_zero, b.repr.symm_apply_apply]
    rw [← hpre, hmp.measure_preimage (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet]
    exact volume_ball_diff_unit_single_le n hu_pos
  have hvol_ball : (volume : Measure E) (ball 0 1) = ENNReal.ofReal (unitBallVol (n + 1)) := by
    have hpre : b.repr ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 = ball 0 1 := by
      rw [b.repr.preimage_ball, map_zero]
    rw [← hpre, hmp.measure_preimage measurableSet_ball.nullMeasurableSet,
      volume_unitBall_euclidean (n + 1)]
  have hv_pos := unitBallVol_pos (n + 1)
  have hratio : (uniformBallMeasure (0 : E) 1) (ball u 1)ᶜ ≤
      ENNReal.ofReal ((‖u‖ * unitBallVol n) / unitBallVol (n + 1)) := by
    rw [uniformBallMeasure_apply one_ne_zero, show ball (0 : E) 1 ∩ (ball u 1)ᶜ =
        ball 0 1 \ ball u 1 from rfl, hvol_ball,
      ENNReal.ofReal_div_of_pos hv_pos]
    exact ENNReal.div_le_div_right hvol_diff _
  have hreal : (uniformBallMeasure (0 : E) 1).real (ball u 1)ᶜ ≤
      (‖u‖ * unitBallVol n) / unitBallVol (n + 1) := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hratio).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hu_pos.le (unitBallVol_pos n).le) hv_pos.le))
  have hd_ratio := unitBallVol_ratio_le (n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hd_ratio
  calc (uniformBallMeasure (0 : E) 1).real (ball u 1)ᶜ
      ≤ (unitBallVol n / unitBallVol (n + 1)) * ‖u‖ := hreal.trans_eq (by ring)
    _ ≤ (Real.sqrt ((n + 1 : ℕ) : ℝ) / 2) * ‖u‖ :=
        mul_le_mul_of_nonneg_right hd_ratio hu_pos.le
    _ = (Real.sqrt (Module.finrank ℝ E) / 2) * ‖u‖ := by rw [hn]

private lemma uniformBallMeasure_shift_compl_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h1 : 1 ≤ Module.finrank ℝ E) (a b : E) {δ : ℝ} (hδ : 0 < δ) :
    (uniformBallMeasure a δ).real (ball b δ)ᶜ ≤
      (Real.sqrt (Module.finrank ℝ E) / (2 * δ)) * ‖a - b‖ := by
  have hpre : (fun w : E ↦ a + δ • w) ⁻¹' (ball b δ)ᶜ = (ball (δ⁻¹ • (b - a)) 1)ᶜ := by
    ext w
    simp only [mem_preimage, mem_compl_iff, mem_ball, dist_eq_norm]
    rw [show a + δ • w - b = δ • (w - δ⁻¹ • (b - a)) by
      rw [smul_sub, smul_inv_smul₀ hδ.ne']; abel,
      norm_smul, Real.norm_of_nonneg hδ.le]
    exact not_congr ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hmeas : Measurable (fun w : E ↦ a + δ • w) :=
    measurable_const.add (measurable_const.smul measurable_id)
  have heq : (uniformBallMeasure a δ).real (ball b δ)ᶜ =
      (uniformBallMeasure (0 : E) 1).real (ball (δ⁻¹ • (b - a)) 1)ᶜ := by
    simp only [measureReal_def, uniformBallMeasure_eq_map_unitBall a hδ.le,
      Measure.map_apply hmeas measurableSet_ball.compl, hpre]
  rw [heq]
  refine (uniformBallMeasure_compl_ball_le h1 (δ⁻¹ • (b - a))).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le), norm_sub_rev]
  ring

/-- **Proposition 2, Part 3 (`prop:smoothness`)**: Local gradient Lipschitz smoothness bound
`‖∇ f_δ(x) - ∇ f_δ(y)‖ ≤ localSmoothness c δ α β x ‖x - y‖ * ‖x - y‖` for `1 ≤ c` and `0 < δ`. -/
theorem norm_gradient_ballSmoothedFun_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) (x y : E) :
    ‖gradient (NonsmoothOptimization.ballSmoothedFun δ f) x -
        gradient (NonsmoothOptimization.ballSmoothedFun δ f) y‖ ≤
      localSmoothness c δ α β x ‖x - y‖ * ‖x - y‖ := by
  by_cases h0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.1 h0
    rw [Subsingleton.elim (gradient _ x - gradient _ y) 0, norm_zero]
    exact mul_nonneg (localSmoothness_nonneg hf (zero_le_one.trans hc) hδ (norm_nonneg _) x)
      (norm_nonneg _)
  have h1 : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.2 h0
  have : Nontrivial E := nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h0)
  borelize (E →L[ℝ] ℝ)
  have hmeas_grad : Measurable (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
  let μx := uniformBallMeasure x δ
  let μy := uniformBallMeasure y δ
  have hmeas_aff (a : E) : Measurable (fun w : E ↦ a + δ • w) :=
    measurable_const.add (measurable_const.smul measurable_id)
  have hgrad_eq (a : E) : gradient (NonsmoothOptimization.ballSmoothedFun δ f) a =
      ∫ z, gradient f z ∂uniformBallMeasure a δ := by
    rw [gradient_ballSmoothedFun_eq_integral_gradient hf hδ a,
      uniformBallMeasure_eq_map_unitBall a hδ.le,
      integral_map (hmeas_aff a).aemeasurable hmeas_grad.aestronglyMeasurable]
  have hint_a (a : E) : Integrable (gradient f) (uniformBallMeasure a δ) := by
    rw [uniformBallMeasure_eq_map_unitBall a hδ.le]
    exact (integrable_map_measure hmeas_grad.aestronglyMeasurable (hmeas_aff a).aemeasurable).2
      (integrable_gradient_comp_ball_shift hf hδ a)
  have hrestrict_eq : μx.restrict (ball y δ) = μy.restrict (ball x δ) := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
      uniformBallMeasure_apply hδ.ne', uniformBallMeasure_apply hδ.ne',
      InnerProductSpace.volume_ball x δ, InnerProductSpace.volume_ball y δ,
      show ball x δ ∩ (s ∩ ball y δ) = ball y δ ∩ (s ∩ ball x δ) by
        ext z; simp only [mem_inter_iff]; tauto]
  have hsplit_x := (integral_add_compl (s := ball y δ) (μ := μx) measurableSet_ball (hint_a x)).symm
  have hsplit_y := (integral_add_compl (s := ball x δ) (μ := μy) measurableSet_ball (hint_a y)).symm
  have hcommon : ∫ z in ball y δ, gradient f z ∂μx = ∫ z in ball x δ, gradient f z ∂μy := by
    rw [hrestrict_eq]
  have hdiff_eq : gradient (NonsmoothOptimization.ballSmoothedFun δ f) x -
      gradient (NonsmoothOptimization.ballSmoothedFun δ f) y =
      (∫ z in (ball y δ)ᶜ, gradient f z ∂μx) - (∫ z in (ball x δ)ᶜ, gradient f z ∂μy) := by
    rw [hgrad_eq x, hgrad_eq y, hsplit_x, hsplit_y, hcommon, add_sub_add_left_eq_sub]
  have hbd_x : ‖∫ z in (ball y δ)ᶜ, gradient f z ∂μx‖ ≤
      (α x + β x δ) * μx.real (ball y δ)ᶜ := by
    refine norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top μx _) ?_
    filter_upwards [ae_mem_ball_uniformBallMeasure (c := x) hδ] with z hz _
    have hz' : ‖z - x‖ ≤ δ := by simpa [dist_eq_norm] using (mem_ball.1 hz).le
    exact (norm_gradient_le_alpha hf z).trans (hf.alpha_le_add_beta x z hz')
  have hbd_y : ‖∫ z in (ball x δ)ᶜ, gradient f z ∂μy‖ ≤
      (α x + β x (‖x - y‖ + δ)) * μy.real (ball x δ)ᶜ := by
    refine norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top μy _) ?_
    filter_upwards [ae_mem_ball_uniformBallMeasure (c := y) hδ] with z hz _
    have hz' : ‖z - x‖ ≤ ‖x - y‖ + δ := by
      have hzy : ‖z - y‖ < δ := by simpa [dist_eq_norm] using hz
      calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by abel_nf
        _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ δ + ‖x - y‖ := by rw [norm_sub_rev y x]; linarith
        _ = ‖x - y‖ + δ := add_comm _ _
    exact (norm_gradient_le_alpha hf z).trans (hf.alpha_le_add_beta x z hz')
  have hcap_x := uniformBallMeasure_shift_compl_le h1 x y hδ
  have hcap_y : μy.real (ball x δ)ᶜ ≤
      (Real.sqrt (Module.finrank ℝ E) / (2 * δ)) * ‖x - y‖ := by
    simpa [norm_sub_rev] using uniformBallMeasure_shift_compl_le h1 y x hδ
  have hMx : 0 ≤ α x + β x δ := add_nonneg (hf.alpha_nonneg x) (hf.beta_nonneg x hδ.le)
  have hMy : 0 ≤ α x + β x (‖x - y‖ + δ) :=
    add_nonneg (hf.alpha_nonneg x) (hf.beta_nonneg x (add_nonneg (norm_nonneg _) hδ.le))
  calc ‖gradient (NonsmoothOptimization.ballSmoothedFun δ f) x -
          gradient (NonsmoothOptimization.ballSmoothedFun δ f) y‖
      ≤ ‖∫ z in (ball y δ)ᶜ, gradient f z ∂μx‖ + ‖∫ z in (ball x δ)ᶜ, gradient f z ∂μy‖ := by
        rw [hdiff_eq]; exact norm_sub_le _ _
    _ ≤ (α x + β x δ) * ((Real.sqrt (Module.finrank ℝ E) / (2 * δ)) * ‖x - y‖) +
          (α x + β x (‖x - y‖ + δ)) * ((Real.sqrt (Module.finrank ℝ E) / (2 * δ)) * ‖x - y‖) :=
        add_le_add (hbd_x.trans (mul_le_mul_of_nonneg_left hcap_x hMx))
          (hbd_y.trans (mul_le_mul_of_nonneg_left hcap_y hMy))
    _ = localSmoothness 1 δ α β x ‖x - y‖ * ‖x - y‖ := by unfold localSmoothness; ring
    _ ≤ localSmoothness c δ α β x ‖x - y‖ * ‖x - y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        unfold localSmoothness
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (by linarith))
          (by positivity)

/-- **Repaired Proposition 2, Part 2**: Under `HasSubgradGrowth f α β` and `0 < δ`, the smoothed
objective `ballSmoothedFun δ f` satisfies `HasSubgradGrowth` with exact gradient norm
`α_δ(x) = ‖gradient (ballSmoothedFun δ f) x‖` and local smoothness modulus
`β_δ(x, r) = localSmoothness 1 δ α β x r * r`. -/
theorem hasSubgradGrowth_ballSmoothedFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) :
    HasSubgradGrowth (NonsmoothOptimization.ballSmoothedFun δ f)
      (fun x ↦ ‖gradient (NonsmoothOptimization.ballSmoothedFun δ f) x‖)
      (fun x r ↦ localSmoothness 1 δ α β x r * r) := by
  set fδ := NonsmoothOptimization.ballSmoothedFun δ f
  have hc1 := contDiff_ballSmoothedFun_of_hasSubgradGrowth hf hδ
  have hgrad_cont : Continuous (gradient fδ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hc1.continuous_fderiv one_ne_zero)
  have hgrad_at (x : E) : HasGradientAt fδ (gradient fδ x) x :=
    (hc1.differentiable one_ne_zero x).hasGradientAt
  have hloc_lip : LocallyLipschitz fδ := by
    rw [VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro x
    have hstrict : HasStrictFDerivAt fδ (InnerProductSpace.toDual ℝ E (gradient fδ x)) x :=
      hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
        (.of_forall fun y ↦ (hgrad_at y).hasFDerivAt)
        (((InnerProductSpace.toDual ℝ E).continuous.comp hgrad_cont).continuousAt)
    obtain ⟨K, U, hU, hlip⟩ := hstrict.exists_lipschitzOnWith
    exact ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, hU, hlip⟩⟩
  rw [hasSubgradGrowth_real_iff]
  refine ⟨hloc_lip, hgrad_cont.norm, fun _ ↦ norm_nonneg _, ?_,
    fun x r hr ↦ mul_nonneg (localSmoothness_nonneg hf zero_le_one hδ hr x) hr,
    fun x a ha b hb hab ↦ mul_le_mul (monotoneOn_localSmoothness hf zero_le_one hδ x ha hb hab)
      hab ha (localSmoothness_nonneg hf zero_le_one hδ hb x),
    fun x g hg ↦ ?_, fun x y ↦ ?_⟩
  · have hβ1 : ContinuousOn (fun p : E × ℝ ↦ β p.1 δ) (Set.univ ×ˢ Set.Ici 0) :=
      hf.continuousOn_beta.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun _ _ ↦ ⟨trivial, hδ.le⟩
    have hβ2 : ContinuousOn (fun p : E × ℝ ↦ β p.1 (p.2 + δ)) (Set.univ ×ˢ Set.Ici 0) :=
      hf.continuousOn_beta.comp
        (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
        fun _ hp ↦ ⟨trivial, add_nonneg hp.2 hδ.le⟩
    have hnum : ContinuousOn (fun p : E × ℝ ↦
        1 * Real.sqrt (Module.finrank ℝ E) * (2 * α p.1 + β p.1 δ + β p.1 (p.2 + δ)))
        (Set.univ ×ˢ Set.Ici 0) :=
      continuousOn_const.mul
        (((continuous_const.mul (hf.continuous_alpha.comp continuous_fst)).continuousOn.add hβ1).add
          hβ2)
    exact (hnum.div_const (2 * δ)).mul continuous_snd.continuousOn
  · have hsing : VariationalAnalysis.clarkeGradSubdiff fδ x = {gradient fδ x} :=
      HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt
        (.of_forall fun z ↦ by
          have hf' := (hgrad_at z).hasFDerivAt
          exact hf'.congr_fderiv (ContinuousLinearMap.ext fun v ↦ rfl))
        hgrad_cont.continuousAt
    rw [hsing, mem_singleton_iff] at hg
    rw [hg]
  · calc |‖gradient fδ x‖ - ‖gradient fδ y‖|
        ≤ ‖gradient fδ x - gradient fδ y‖ := abs_norm_sub_norm_le _ _
      _ ≤ localSmoothness 1 δ α β x ‖x - y‖ * ‖x - y‖ :=
          norm_gradient_ballSmoothedFun_sub_le hf le_rfl hδ x y
      _ = localSmoothness 1 δ α β x ‖y - x‖ * ‖y - x‖ := by rw [norm_sub_rev]

/-- **Lemma 3 (`lem:smoothness_descent`, `main.tex` lines 393–399)**: Quadratic upper bound
(descent lemma) for `ballSmoothedFun δ f` under `(α, β)`-subgradient growth, `1 ≤ c`, and `0 < δ`.
-/
theorem ballSmoothedFun_le_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) (x y : E) :
    NonsmoothOptimization.ballSmoothedFun δ f y ≤
      NonsmoothOptimization.ballSmoothedFun δ f x +
        ⟪gradient (NonsmoothOptimization.ballSmoothedFun δ f) x, y - x⟫ +
        localSmoothness c δ α β x ‖y - x‖ / 2 * ‖y - x‖ ^ 2 := by
  set fδ := NonsmoothOptimization.ballSmoothedFun δ f
  set L := localSmoothness c δ α β x ‖y - x‖
  have hc1 := contDiff_ballSmoothedFun_of_hasSubgradGrowth hf hδ
  have hgrad_cont : Continuous (gradient fδ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hc1.continuous_fderiv one_ne_zero)
  have hderiv (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ fδ (x + s • (y - x))) ⟪gradient fδ (x + t • (y - x)), y - x⟫ t := by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hf_at := (hc1.differentiable one_ne_zero (x + t • (y - x))).hasGradientAt.hasFDerivAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf_at.comp_hasDerivAt t hline
  have hcont_inner : Continuous (fun t : ℝ ↦ ⟪gradient fδ (x + t • (y - x)), y - x⟫) :=
    (hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, ⟪gradient fδ (x + t • (y - x)), y - x⟫ = fδ y - fδ x := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_inner.intervalIntegrable 0 1)
  have hrem : fδ y - fδ x - ⟪gradient fδ x, y - x⟫ =
      ∫ t in (0 : ℝ)..1, ⟪gradient fδ (x + t • (y - x)) - gradient fδ x, y - x⟫ := by
    have hsub := intervalIntegral.integral_sub (hcont_inner.intervalIntegrable 0 1)
      (intervalIntegrable_const (μ := volume) (c := ⟪gradient fδ x, y - x⟫))
    simp only [intervalIntegral.integral_const, sub_zero, one_smul, hftc] at hsub
    simpa only [inner_sub_left] using hsub.symm
  have hcont_diff :
      Continuous (fun t : ℝ ↦ ⟪gradient fδ (x + t • (y - x)) - gradient fδ x, y - x⟫) :=
    (hcont_inner.sub continuous_const).congr fun t ↦ (inner_sub_left _ _ _).symm
  have hmono_int : ∫ t in (0 : ℝ)..1, ⟪gradient fδ (x + t • (y - x)) - gradient fδ x, y - x⟫ ≤
      ∫ t in (0 : ℝ)..1, (L * ‖y - x‖ ^ 2) * t := by
    refine intervalIntegral.integral_mono_on zero_le_one (hcont_diff.intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hnorm_t : ‖x - (x + t • (y - x))‖ = t * ‖y - x‖ := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht0]
    have hL_mono : localSmoothness c δ α β x (t * ‖y - x‖) ≤ L :=
      monotoneOn_localSmoothness hf (zero_le_one.trans hc) hδ x
        (mul_nonneg ht0 (norm_nonneg _)) (norm_nonneg _)
        (mul_le_of_le_one_left (norm_nonneg _) ht1)
    calc ⟪gradient fδ (x + t • (y - x)) - gradient fδ x, y - x⟫
        ≤ ‖gradient fδ (x + t • (y - x)) - gradient fδ x‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ = ‖gradient fδ x - gradient fδ (x + t • (y - x))‖ * ‖y - x‖ := by rw [norm_sub_rev]
      _ ≤ (localSmoothness c δ α β x (t * ‖y - x‖) * (t * ‖y - x‖)) * ‖y - x‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          simpa only [hnorm_t] using
            norm_gradient_ballSmoothedFun_sub_le hf hc hδ x (x + t • (y - x))
      _ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hL_mono (mul_nonneg ht0 (norm_nonneg _)))
            (norm_nonneg _)
      _ = (L * ‖y - x‖ ^ 2) * t := by ring
  have hint_t : ∫ t in (0 : ℝ)..1, (L * ‖y - x‖ ^ 2) * t = L / 2 * ‖y - x‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  linarith

end Proposition2AndLemma3

end Papers.arxiv_2508_13496

end
