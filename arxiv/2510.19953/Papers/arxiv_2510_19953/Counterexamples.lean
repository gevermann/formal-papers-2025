module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaocong Ma, Heng Huang, "On the Optimal
   Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization", arXiv:2510.19953
   (v1), https://arxiv.org/abs/2510.19953. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19953.SGDConvergence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# SGD Convergence Counterexample, Joint Non-Vacuity Witness, and Combined Theorems

This module completes the formalization of Shaocong Ma and Heng Huang, "On the Optimal Construction
of Unbiased Gradient Estimators for Zeroth-Order Optimization", `arXiv:2510.19953v1`, under
standard Lean axioms by establishing:
1. A genuine-carrier counterexample to the unguarded BC convergence corollary when the
exponential ABC restriction `L^2 d η^2 T ≤ 1` is
   omitted.
2. An intended-domain joint non-vacuity witness on a two-point stochastic quadratic model in
   `EuclideanSpace ℝ (Fin 2)` verifying all hypotheses and bounds of `lemma_2_repaired_p4`,
   `lemma_2_repaired_p3`, `cor_sgd_convergence_repaired_p4`, and `cor_sgd_convergence_repaired_p3`.
3. The unified top-level statements of `\label{thm:unbiased}` and `\label{thm:variance}` (repaired).

## Main declarations

* `Papers.arxiv_2510_19953.counterexample_cor_sgd_convergence`: genuine-carrier quadratic
  counterexample on `EuclideanSpace ℝ (Fin 2)` (`L = 1 / 4`, `d = 2`, `η = 8 = 1 / (L^2 d)`)
  showing failure of the unguarded BC corollary (and even of its `exp 1`-scaled variant) when
  `L^2 d η^2 T ≤ 1` fails.
* `Papers.arxiv_2510_19953.exists_joint_stochastic_zoo_sgd_witness`: intended-domain joint
  non-vacuity witness on a two-point stochastic quadratic model in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2510_19953.thm_unbiased`,
  `Papers.arxiv_2510_19953.thm_variance_repaired`: unified statements of `\label{thm:unbiased}`
  and the repaired `\label{thm:variance}`.

## Source correspondence

* `tex/main.tex` and `tex/appendix.tex`: `counterexample_cor_sgd_convergence`,
  `exists_joint_stochastic_zoo_sgd_witness`.
* `tex/main.tex` and `tex/appendix.tex`:
  `thm_unbiased`.
* `tex/main.tex` and `tex/appendix.tex`:
  `thm_variance_repaired`.

## Formalization Notes

* In `tex/main.tex` and `tex/appendix.tex` of `arXiv:2510.19953v1`, the convergence corollary
  invokes the BC regime under `η ∈ (0, 1 / (L^2 d)]` for `k = 2, 3, 4` without the exponential
  ABC stepsize condition `L^2 d η^2 T ≤ 1` (`3 L^2 d η^2 T ≤ 1` for `k = 3`), without the
  `exp 1` prefactor, and without adjusting `k = 2` (infinite variance) or `k = 3` (`C_3 = 9 L^2 / 4`
  and `6 d L` gap coefficient). On `EuclideanSpace ℝ (Fin 2)` with `F _ y = ‖y‖^2 / 8`
  (`L = 1 / 4`), `x₀ = (4, 0)`, and `η = 8 = 1 / (L^2 d)`, the iterates satisfy
  `𝔼‖∇ f(x_t)‖^2 = 5^t ≥ 1`, refuting both the literal BC bound and its `exp 1`-scaled form for
  all `T ≥ 10` (`counterexample_cor_sgd_convergence`).
-/

public section

namespace Papers.arxiv_2510_19953

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

/-! ### 1. Counterexample to Unguarded `\label{cor:sgd-convergence}` & Joint Non-Vacuity Witness -/

section CounterexampleAndWitness

private lemma quadratic_mul_grad {d : ℕ} (c : ℝ) :
    ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 * c) = fun y ↦ (2 * c) • y := by
  ext y i
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 * c) =
      fun z : EuclideanSpace ℝ (Fin d) ↦ (2 * c) / 2 * ‖z‖ ^ 2 + 0 := by
    ext z; ring
  rw [hfun, TauCeti.gradient_mul_norm_sq_add (2 * c) 0 y]

private lemma quadratic_mul_lipschitzGrad {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad (2 * c) (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 * c)
      (∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 * c)) := by
  rw [quadratic_mul_grad]
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 * c) =
        fun z : EuclideanSpace ℝ (Fin d) ↦ (2 * c) * (‖z‖ ^ 2 / 2) := by
      ext z; ring
    rw [hfun]
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 / 2)
        (innerSL ℝ x) x := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x
    refine (h1.const_mul (2 * c)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private lemma telescopingTerm_norm_sq_mul_sgd {d : ℕ} (c : ℝ) {μ₁ : ℝ} (hμ₁ : 0 < μ₁)
    {p : PMF ℕ+} (hp : IsPositivePMF p) (x v : EuclideanSpace ℝ (Fin d)) (n : ℕ+) :
    telescopingTerm (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 * c)
      (tailStepsize μ₁ p) p x n v =
      ⟪(2 * c) • x, v⟫_ℝ := by
  have hμ_pos : ∀ m : ℕ+, 0 < tailStepsize μ₁ p m := fun m ↦ tailStepsize_pos hμ₁ hp m
  have hdq : ∀ m : ℝ, m ≠ 0 →
      diffQuotient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 * c) x v m =
        ⟪(2 * c) • x, v⟫_ℝ + m * c * ‖v‖ ^ 2 := fun m hm ↦ by
    rw [diffQuotient_apply, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_left]
    field_simp [hm]
    ring
  rw [telescopingTerm_apply, hdq _ (hμ_pos 1).ne', hdq _ (hμ_pos (n + 1)).ne',
    hdq _ (hμ_pos n).ne', tailStepsize_one]
  have hsub := tailStepsize_sub_succ μ₁ p n
  have hp_ne := hp.toReal_ne_zero n
  have hdiff : tailStepsize μ₁ p (n + 1) - tailStepsize μ₁ p n = -(μ₁ * (p n).toReal) := by
    linarith
  calc ⟪(2 * c) • x, v⟫_ℝ + μ₁ * c * ‖v‖ ^ 2 +
        (⟪(2 * c) • x, v⟫_ℝ + tailStepsize μ₁ p (n + 1) * c * ‖v‖ ^ 2 -
          (⟪(2 * c) • x, v⟫_ℝ + tailStepsize μ₁ p n * c * ‖v‖ ^ 2)) / (p n).toReal
      = ⟪(2 * c) • x, v⟫_ℝ +
          (μ₁ + (tailStepsize μ₁ p (n + 1) - tailStepsize μ₁ p n) /
            (p n).toReal) * c * ‖v‖ ^ 2 := by ring
    _ = ⟪(2 * c) • x, v⟫_ℝ := by rw [hdiff]; field_simp [hp_ne]; ring

private lemma quadratic_div_eight_sgd_step_moment {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {p : PMF ℕ+}
    (hp : IsPositivePMF p) (z : EuclideanSpace ℝ (Fin 2)) :
    let F : Unit → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ ‖y‖ ^ 2 / 8
    let ν : Measure Unit := Measure.dirac ()
    let μ := tailStepsize μ₁ p
    let νStep := ν.prod (estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 1))
    ∫ q, ‖z - (8 : ℝ) • stochasticEstimatorP4 F μ p z q‖ ^ 2 ∂νStep = 5 * ‖z‖ ^ 2 := by
  intro F ν μ νStep
  have heq : (fun q : Unit × ℕ+ × EuclideanSpace ℝ (Fin 2) × Fin 1 ↦
      ‖z - (8 : ℝ) • stochasticEstimatorP4 F μ p z q‖ ^ 2) =
      fun q ↦ ‖z - (2 * ⟪z, q.2.2.1⟫_ℝ) • q.2.2.1‖ ^ 2 := by
    ext ⟨⟨⟩, n, v, _⟩
    have hF_fun : F () = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 * (1 / 8) := by
      ext y; simp [F, div_eq_mul_inv]
    have htel : telescopingTerm (F ()) μ p z n v = (1 / 4 : ℝ) * ⟪z, v⟫_ℝ := by
      rw [show telescopingTerm (F ()) μ p z n v =
          telescopingTerm (fun y ↦ ‖y‖ ^ 2 * (1 / 8)) μ p z n v by rw [hF_fun],
        telescopingTerm_norm_sq_mul_sgd (1 / 8 : ℝ) hμ₁ hp z v n, real_inner_smul_left]
      ring
    rw [stochasticEstimatorP4_apply, estimatorP4_apply]
    dsimp only
    rw [htel, smul_smul, show (8 : ℝ) * (1 / 4 * ⟪z, v⟫_ℝ) = 2 * ⟪z, v⟫_ℝ by ring]
  rw [heq]
  dsimp [νStep]
  rw [estimatorJointMeasure_def,
    integral_fun_snd (f := fun r : ℕ+ × EuclideanSpace ℝ (Fin 2) × Fin 1 ↦
      ‖z - (2 * ⟪z, r.2.1⟫_ℝ) • r.2.1‖ ^ 2),
    integral_fun_snd (f := fun r : EuclideanSpace ℝ (Fin 2) × Fin 1 ↦
      ‖z - (2 * ⟪z, r.1⟫_ℝ) • r.1‖ ^ 2),
    integral_fun_fst (f := fun v : EuclideanSpace ℝ (Fin 2) ↦
      ‖z - (2 * ⟪z, v⟫_ℝ) • v‖ ^ 2)]
  have hae : (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖z - (2 * ⟪z, v⟫_ℝ) • v‖ ^ 2) =ᵐ[
      scaledSphereMeasure 2]
      fun v ↦ ‖z‖ ^ 2 + 4 * (⟪z, v⟫_ℝ * ⟪z, v⟫_ℝ) := by
    filter_upwards [ae_norm_sq_scaledSphereMeasure (d := 2)] with v hv
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hv2 : ‖v‖ ^ 2 = 2 := by simpa using hv
    rw [hv2]
    ring
  rw [integral_congr_ae hae]
  have hint_in2 : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, v⟫_ℝ * ⟪z, v⟫_ℝ)
      (scaledSphereMeasure 2) := by
    have hiso := hasIsotropicSecondMoment_scaledSphereMeasure (d := 2)
    have hmem2 : MemLp (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, v⟫_ℝ) 2
        (scaledSphereMeasure 2) := by
      refine (memLp_two_iff_integrable_sq
        ((innerSL ℝ z).continuous.aestronglyMeasurable)).mpr ?_
      refine (hiso.integrable_norm_sq.const_mul (‖z‖ ^ 2)).mono'
        (((innerSL ℝ z).continuous.pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z v) 2
      rwa [mul_pow] at hcs
    simpa [sq] using hmem2.integrable_norm_pow two_ne_zero
  rw [integral_add (integrable_const _) (hint_in2.const_mul 4), integral_const, integral_const_mul]
  have hiso := (hasIsotropicSecondMoment_iff.mp
    (hasIsotropicSecondMoment_scaledSphereMeasure (d := 2))).2.2 z z
  rw [hiso, real_inner_self_eq_norm_sq]
  simp [probReal_univ]
  ring

/-- Genuine-carrier counterexample to the literal BC convergence corollary
(`\label{cor:sgd-convergence}` and `\label{sec:convergence-proof-appendix}`) in
`arXiv:2510.19953v1`: on `EuclideanSpace ℝ (Fin 2)` (`d = 2`) with `F _ y = ‖y‖ ^ 2 / 8`
(`L = 1 / 4`), `x₀ = EuclideanSpace.single 0 4`, `p = geometricPMF (1 / 4)`,
`μ = tailStepsize (1 / 10) p`, and stepsize `η = 8 = 1 / (L ^ 2 * d)` (satisfying
`0 < η ≤ 1 / (L ^ 2 * d)`), every iterate satisfies `𝔼‖∇ f(x_t)‖^2 = 5 ^ t ≥ 1`. Consequently,
for all `T ≥ 10`, `min_{t < T} 𝔼‖∇ f(x_t)‖^2 = 1` strictly violates both the literal paper bound
and its `exp 1`-multiplied ABC version when `L ^ 2 * d * η ^ 2 * T ≤ 1` is omitted. -/
theorem counterexample_cor_sgd_convergence :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ν : Measure Ξ) (_ : IsProbabilityMeasure ν)
      (F : Ξ → EuclideanSpace ℝ (Fin 2) → ℝ) (fStarXi : Ξ → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (p : PMF ℕ+) (μ₁ η : ℝ),
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∫ ξ, F ξ y ∂ν
      let μ : ℕ+ → ℝ := tailStepsize μ₁ p
      let L : ℝ := 1 / 4
      let fStar : ℝ := 0
      let νStep := ν.prod (estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 1))
      let P := Measure.infinitePi (fun _ : ℕ ↦ νStep)
      let x := zooSGDIterate (stochasticEstimatorP4 F μ p) η x₀
      0 < μ₁ ∧ IsPositivePMF p ∧ Summable μ ∧ varrho μ p = μ₁ ^ 2 ∧
      (∀ ξ, ContDiff ℝ 2 (F ξ)) ∧
      (∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ))) ∧
      (∀ ξ y, fStarXi ξ ≤ F ξ y) ∧ Integrable fStarXi ν ∧
      (∀ y, Integrable (fun ξ ↦ F ξ y) ν) ∧ IsGLB (Set.range f) fStar ∧
      0 < η ∧ η ≤ 1 / (L ^ 2 * (2 : ℝ)) ∧
      (∀ t : ℕ, ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P = (5 : ℝ) ^ t) ∧
      ∀ T : ℕ, 10 ≤ T → (hT : 0 < T) →
        ¬ ((Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
              (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
            L * η * (zooVarianceConst4 L * (2 : ℝ) ^ 3 * μ₁ ^ 2 +
              2 * (2 : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) +
              2 / (η * (T : ℝ)) * (f x₀ - fStar)) ∧
        ¬ ((Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
              (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
            Real.exp 1 * L * η * (zooVarianceConst4 L * (2 : ℝ) ^ 3 * μ₁ ^ 2 +
              2 * (2 : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) +
              2 * Real.exp 1 / (η * (T : ℝ)) * (f x₀ - fStar)) := by
  let ν : Measure Unit := Measure.dirac ()
  let F : Unit → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ ‖y‖ ^ 2 / 8
  let fStarXi : Unit → ℝ := fun _ ↦ 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 4
  let hc0 : (0 : ℝ) < 1 / 4 := by norm_num
  let hc1 : (1 / 4 : ℝ) < 1 := by norm_num
  let p : PMF ℕ+ := geometricPMF (1 / 4) hc0 hc1
  let μ₁ : ℝ := 1 / 10
  let η : ℝ := 8
  refine ⟨Unit, inferInstance, ν, inferInstance, F, fStarXi, x₀, p, μ₁, η, ?_⟩
  dsimp only
  let μ : ℕ+ → ℝ := tailStepsize μ₁ p
  let νStep := ν.prod (estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 1))
  let P := Measure.infinitePi (fun _ : ℕ ↦ νStep)
  let x := zooSGDIterate (stochasticEstimatorP4 F μ p) η x₀
  have hμ₁ : 0 < μ₁ := by norm_num
  have hp : IsPositivePMF p := isPositivePMF_geometricPMF (1 / 4) hc0 hc1
  have hμ_eq : μ = geometricStepsize μ₁ (1 / 4) :=
    funext fun n ↦ tailStepsize_geometricPMF μ₁ hc0 hc1 n
  have hμ_sum : Summable μ := by
    rw [hμ_eq]; exact summable_geometricStepsize μ₁ hc0 hc1
  have hvarrho : varrho μ p = μ₁ ^ 2 := varrho_tailStepsize μ₁ hp
  have hF_fun : ∀ ξ : Unit, F ξ = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 * (1 / 8) :=
    fun _ ↦ by ext y; simp [F, div_eq_mul_inv]
  have hFC2 : ∀ ξ : Unit, ContDiff ℝ 2 (F ξ) := fun _ ↦ (contDiff_norm_sq ℝ).div_const 8
  have hFL : ∀ ξ : Unit, TauCeti.HasLipschitzGrad (1 / 4) (F ξ) (∇ (F ξ)) := fun ξ ↦ by
    rw [hF_fun ξ, show (1 / 4 : ℝ) = 2 * (1 / 8) by norm_num]
    exact quadratic_mul_lipschitzGrad (d := 2) (c := 1 / 8) (by norm_num)
  have hf_app : ∀ y : EuclideanSpace ℝ (Fin 2), (∫ ξ : Unit, F ξ y ∂ν) = ‖y‖ ^ 2 / 8 :=
    fun y ↦ by simp [ν, F]
  have hf_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Unit, F ξ y ∂ν) =
      fun y ↦ ‖y‖ ^ 2 / 8 := funext hf_app
  have hglb : IsGLB (Set.range (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Unit, F ξ y ∂ν)) 0 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, rfl⟩; dsimp only; rw [hf_app]; positivity
    · intro b hb; have h0 := hb ⟨0, rfl⟩; simpa [hf_app] using h0
  have hgrad_f : ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Unit, F ξ y ∂ν) =
      fun y ↦ (1 / 4 : ℝ) • y := by
    rw [hf_eq]
    have h8 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 8) =
        fun y ↦ ‖y‖ ^ 2 * (1 / 8) := by ext y; ring
    rw [h8, quadratic_mul_grad, show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num]
  have hf_lip : TauCeti.HasLipschitzGrad (1 / 4)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Unit, F ξ y ∂ν)
      (∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Unit, F ξ y ∂ν)) := by
    rw [hf_eq]
    have h8 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 8) =
        fun y ↦ ‖y‖ ^ 2 * (1 / 8) := by ext y; ring
    rw [h8, show (1 / 4 : ℝ) = 2 * (1 / 8) by norm_num]
    exact quadratic_mul_lipschitzGrad (d := 2) (c := 1 / 8) (by norm_num)
  have hhes : ∀ y, Optimization.HasExpectedSmoothness νStep
      (fun z ↦ ∫ ξ, F ξ z ∂ν) 0 ((2 : ℝ) * (1 / 4)) 0
      (zooVarianceConst4 (1 / 4) * (2 : ℝ) ^ 3 * μ₁ ^ 2 +
        2 * (2 : ℝ) * (1 / 4) * (0 - ∫ ξ, fStarXi ξ ∂ν))
      y (stochasticEstimatorP4 F μ p y) :=
    fun y ↦ lemma_2_repaired_p4 (ν := ν) (f := fun z ↦ ∫ ξ, F ξ z ∂ν) (fStar := 0)
      hFL (fun _ z ↦ by dsimp [F, fStarXi]; positivity)
      Integrable.of_finite (fun _ ↦ measurable_const) (fun _ ↦ Integrable.of_finite)
      (fun _ ↦ rfl) hμ₁ hp hμ_sum y
  have hmeas_P4 := measurable_joint_stochasticEstimatorP4 hFL (fun _ ↦ measurable_const) μ p
  rcases iid_sgd_moments_bundle hf_lip (fun y ↦ by rw [hf_app]; positivity)
      hmeas_P4 hhes x₀ (η := η) with ⟨hfx_int, _, _, _, _⟩
  have hx_norm_sq : ∀ t : ℕ, ∫ ω, ‖x t ω‖ ^ 2 ∂P = (5 : ℝ) ^ t * 16 := by
    intro t
    induction t with
    | zero =>
      have hx0_norm : ‖x₀‖ ^ 2 = 16 := by simp [x₀]; norm_num
      simp [x, P, hx0_norm, integral_const, probReal_univ]
    | succ t ih =>
      have hfx1_int : Integrable (fun ω ↦ ‖x (t + 1) ω‖ ^ 2) P := by
        have heq : (fun ω ↦ ‖x (t + 1) ω‖ ^ 2) =
            fun ω ↦ 8 * (∫ ξ : Unit, F ξ (x (t + 1) ω) ∂ν) := by
          ext ω; rw [hf_app]; ring
        rw [heq]
        exact (hfx_int (t + 1)).const_mul 8
      have hstep_eq := integral_zooSGDIterate_succ νStep hmeas_P4 η x₀
        (φ := fun a : EuclideanSpace ℝ (Fin 2) ↦ ‖a‖ ^ 2)
        (continuous_norm.pow 2).measurable t hfx1_int
      have hslice_eq : (fun ω ↦ ∫ q, ‖x t ω - η • stochasticEstimatorP4 F μ p (x t ω) q‖ ^ 2
          ∂νStep) = fun ω ↦ 5 * ‖x t ω‖ ^ 2 := funext fun ω ↦
        quadratic_div_eight_sgd_step_moment hμ₁ hp (x t ω)
      dsimp only [P, x, νStep] at hstep_eq
      rw [hstep_eq, hslice_eq, integral_const_mul, ih, pow_succ']
      ring
  have hgrad_sq_all : ∀ t : ℕ,
      ∫ ω, ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Unit, F ξ y ∂ν) (x t ω)‖ ^ 2 ∂P =
        (5 : ℝ) ^ t := fun t ↦ by
    have heq : (fun ω ↦ ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Unit, F ξ y ∂ν)
        (x t ω)‖ ^ 2) = fun ω ↦ (1 / 16 : ℝ) * ‖x t ω‖ ^ 2 := by
      ext ω
      rw [hgrad_f]
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_pow]
      norm_num
    rw [heq, integral_const_mul, hx_norm_sq t]
    ring
  refine ⟨hμ₁, hp, hμ_sum, hvarrho, hFC2, hFL, fun _ y ↦ by dsimp [F, fStarXi]; positivity,
    Integrable.of_finite, fun _ ↦ Integrable.of_finite, hglb, by norm_num [η],
    by norm_num [η], hgrad_sq_all, fun T hT10 hT ↦ ?_⟩
  have hinf_eq : (Finset.range T).inf'
      (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
      (fun t ↦ ∫ ω, ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Unit, F ξ y ∂ν)
        (x t ω)‖ ^ 2 ∂P) = 1 := by
    refine le_antisymm ?_ ?_
    · have h0mem : 0 ∈ Finset.range T := Finset.mem_range.mpr hT
      exact (Finset.inf'_le (fun t : ℕ ↦ ∫ ω, ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ∫ ξ : Unit, F ξ y ∂ν) (x t ω)‖ ^ 2 ∂P) h0mem).trans_eq
        (by rw [hgrad_sq_all 0, pow_zero])
    · refine Finset.le_inf' _ _ fun t _ ↦ ?_
      rw [hgrad_sq_all t]
      exact one_le_pow₀ (by norm_num)
  have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hT_cast : (10 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT10
  have hfx0 : (∫ ξ : Unit, F ξ x₀ ∂ν) = 2 := by
    rw [hf_app]
    have hx0_norm : ‖x₀‖ ^ 2 = 16 := by simp [x₀]; norm_num
    rw [hx0_norm]
    norm_num
  have hfStar_int : ∫ ξ : Unit, fStarXi ξ ∂ν = 0 := by simp [ν, fStarXi]
  have hrhs_base : (1 / 4 : ℝ) * η * (zooVarianceConst4 (1 / 4) * (2 : ℝ) ^ 3 * μ₁ ^ 2 +
      2 * (2 : ℝ) * (1 / 4) * (0 - ∫ ξ : Unit, fStarXi ξ ∂ν)) +
      2 / (η * (T : ℝ)) * ((∫ ξ : Unit, F ξ x₀ ∂ν) - 0) ≤ 1 / 16 := by
    have hterm : 2 / (η * (T : ℝ)) * ((∫ ξ : Unit, F ξ x₀ ∂ν) - 0) = 4 / (8 * (T : ℝ)) := by
      rw [hfx0]; dsimp [η]; ring
    rw [zooVarianceConst4_apply, hfStar_int, hterm]
    have hdiv : 4 / (8 * (T : ℝ)) ≤ 4 / (8 * (10 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    norm_num [η, μ₁]
    linarith
  have hrhs_nn : 0 ≤ (1 / 4 : ℝ) * η * (zooVarianceConst4 (1 / 4) * (2 : ℝ) ^ 3 * μ₁ ^ 2 +
      2 * (2 : ℝ) * (1 / 4) * (0 - ∫ ξ : Unit, fStarXi ξ ∂ν)) +
      2 / (η * (T : ℝ)) * ((∫ ξ : Unit, F ξ x₀ ∂ν) - 0) := by
    rw [zooVarianceConst4_apply, hfx0, hfStar_int]
    positivity
  rw [hinf_eq]
  constructor
  · linarith
  · have hscaled : Real.exp 1 *
        ((1 / 4 : ℝ) * η * (zooVarianceConst4 (1 / 4) * (2 : ℝ) ^ 3 * μ₁ ^ 2 +
          2 * (2 : ℝ) * (1 / 4) * (0 - ∫ ξ : Unit, fStarXi ξ ∂ν)) +
          2 / (η * (T : ℝ)) * ((∫ ξ : Unit, F ξ x₀ ∂ν) - 0)) < 3 * (1 / 16) := by
      have hm1 := mul_le_mul_of_nonneg_left hrhs_base (Real.exp_pos 1).le
      nlinarith
    have heq_exp : Real.exp 1 * (1 / 4 : ℝ) * η *
          (zooVarianceConst4 (1 / 4) * (2 : ℝ) ^ 3 * μ₁ ^ 2 +
            2 * (2 : ℝ) * (1 / 4) * (0 - ∫ ξ : Unit, fStarXi ξ ∂ν)) +
          2 * Real.exp 1 / (η * (T : ℝ)) * ((∫ ξ : Unit, F ξ x₀ ∂ν) - 0) =
        Real.exp 1 * ((1 / 4 : ℝ) * η * (zooVarianceConst4 (1 / 4) * (2 : ℝ) ^ 3 * μ₁ ^ 2 +
          2 * (2 : ℝ) * (1 / 4) * (0 - ∫ ξ : Unit, fStarXi ξ ∂ν)) +
          2 / (η * (T : ℝ)) * ((∫ ξ : Unit, F ξ x₀ ∂ν) - 0)) := by ring
    linarith

private lemma shifted_half_norm_sq_grad (c : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖ ^ 2 / 2 - 1 / 2) = fun y ↦ y - c := by
  ext y i
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - c‖ ^ 2 / 2 - 1 / 2)
      (innerSL ℝ (y - c)) y := by
    have h1 := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (y - c)
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - c)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
      (hasFDerivAt_id y).sub_const c
    exact ((h1.comp y h2).sub_const (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hgr := (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient
  rw [hgr]

private lemma shifted_half_norm_sq_lipschitzGrad (c : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasLipschitzGrad 1
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖ ^ 2 / 2 - 1 / 2)
      (∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖ ^ 2 / 2 - 1 / 2)) := by
  rw [shifted_half_norm_sq_grad]
  refine ⟨zero_le_one, fun y ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (y - c)
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - c)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
      (hasFDerivAt_id y).sub_const c
    exact ((h1.comp y h2).sub_const (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  · rw [one_mul, sub_sub_sub_cancel_right]

/-- Intended-domain joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` over a two-point
stochastic model `(Fin 2, ν)` with `F ξ y = ‖y - s ξ • e₀‖^2 / 2 - 1 / 2` (`s = ±1`, `L = 1`,
`f y = ‖y‖^2 / 2`, `fStar = 0`, `fStarXi = -1 / 2`, `Δ = 1 / 2 > 0`), `p = geometricPMF (1 / 2)`,
`μ₁ = 1 / 2`, `x₀ = e₀`, `T = 4`, and `η = 1 / 4` (for `P₄`) / `η' = 1 / 6` (for `P₃`):
all hypotheses of `lemma_2_repaired_p4`, `lemma_2_repaired_p3`,
`cor_sgd_convergence_repaired_p4`, and `cor_sgd_convergence_repaired_p3` hold jointly, the SGD
step is genuinely stochastic (`x 1 ω₀ ≠ x 1 ω₁`), and the repaired bounds hold. -/
theorem exists_joint_stochastic_zoo_sgd_witness :
    ∃ (ν : Measure (Fin 2)) (_ : IsProbabilityMeasure ν)
      (F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (fStarXi : Fin 2 → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (p : PMF ℕ+) (μ₁ η₄ η₃ : ℝ)
      (ω₀ ω₁ : ℕ → Fin 2 × ℕ+ × EuclideanSpace ℝ (Fin 2) × Fin 1),
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∫ ξ, F ξ y ∂ν
      let μ : ℕ+ → ℝ := tailStepsize μ₁ p
      let νStep₄ := ν.prod (estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 1))
      let νStep₃ := ν.prod (estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 2))
      let P₄ := Measure.infinitePi (fun _ : ℕ ↦ νStep₄)
      let P₃ := Measure.infinitePi (fun _ : ℕ ↦ νStep₃)
      let x₄ := zooSGDIterate (stochasticEstimatorP4 F μ p) η₄ x₀
      let x₃ := zooSGDIterate (stochasticEstimatorP3 F μ p) η₃ x₀
      0 < μ₁ ∧ IsPositivePMF p ∧ Summable μ ∧ varrho μ p = μ₁ ^ 2 ∧
      (∀ ξ, ContDiff ℝ 2 (F ξ)) ∧
      (∀ ξ, TauCeti.HasLipschitzGrad 1 (F ξ) (∇ (F ξ))) ∧
      (∀ y, ∇ (F 0) y ≠ ∇ (F 1) y) ∧
      (∀ ξ y, fStarXi ξ ≤ F ξ y) ∧ Integrable fStarXi ν ∧
      (∀ y, Integrable (fun ξ ↦ F ξ y) ν) ∧ IsGLB (Set.range f) 0 ∧
      0 < (0 - ∫ ξ, fStarXi ξ ∂ν) ∧ ∇ f x₀ ≠ 0 ∧
      0 < η₄ ∧ 1 ^ 2 * (2 : ℝ) * η₄ ^ 2 * (4 : ℝ) ≤ 1 ∧
      0 < η₃ ∧ 3 * 1 ^ 2 * (2 : ℝ) * η₃ ^ 2 * (4 : ℝ) ≤ 1 ∧
      x₄ 1 ω₀ ≠ x₄ 1 ω₁ ∧
      (Finset.range 4).inf' (Finset.nonempty_range_iff.mpr (by decide))
          (fun t ↦ ∫ ω, ‖∇ f (x₄ t ω)‖ ^ 2 ∂P₄) ≤
        Real.exp 1 * 1 * η₄ *
            (zooVarianceConst4 1 * (2 : ℝ) ^ 3 * μ₁ ^ 2 +
              2 * (2 : ℝ) * 1 * (0 - ∫ ξ, fStarXi ξ ∂ν)) +
          2 * Real.exp 1 / (η₄ * (4 : ℝ)) * (f x₀ - 0) ∧
      (Finset.range 4).inf' (Finset.nonempty_range_iff.mpr (by decide))
          (fun t ↦ ∫ ω, ‖∇ f (x₃ t ω)‖ ^ 2 ∂P₃) ≤
        Real.exp 1 * 1 * η₃ *
            (zooVarianceConst3 1 * (2 : ℝ) ^ 3 * μ₁ ^ 2 +
              6 * (2 : ℝ) * 1 * (0 - ∫ ξ, fStarXi ξ ∂ν)) +
          2 * Real.exp 1 / (η₃ * (4 : ℝ)) * (f x₀ - 0) := by
  let ν : Measure (Fin 2) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hprob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  let s : Fin 2 → ℝ := fun ξ ↦ if ξ = 0 then 1 else -1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ξ y ↦ ‖y - s ξ • e₀‖ ^ 2 / 2 - 1 / 2
  let fStarXi : Fin 2 → ℝ := fun _ ↦ -1 / 2
  let hc0 : (0 : ℝ) < 1 / 2 := by norm_num
  let hc1 : (1 / 2 : ℝ) < 1 := by norm_num
  let p : PMF ℕ+ := geometricPMF (1 / 2) hc0 hc1
  let μ₁ : ℝ := 1 / 2
  let η₄ : ℝ := 1 / 4
  let η₃ : ℝ := 1 / 6
  let v₀ : EuclideanSpace ℝ (Fin 2) := Real.sqrt 2 • e₀
  let ω₀ : ℕ → Fin 2 × ℕ+ × EuclideanSpace ℝ (Fin 2) × Fin 1 := fun _ ↦ (0, 1, v₀, 0)
  let ω₁ : ℕ → Fin 2 × ℕ+ × EuclideanSpace ℝ (Fin 2) × Fin 1 := fun _ ↦ (1, 1, v₀, 0)
  refine ⟨ν, hprob, F, fStarXi, e₀, p, μ₁, η₄, η₃, ω₀, ω₁, ?_⟩
  dsimp only
  let μ : ℕ+ → ℝ := tailStepsize μ₁ p
  have hp : IsPositivePMF p := isPositivePMF_geometricPMF (1 / 2) hc0 hc1
  have hμ₁ : 0 < μ₁ := by norm_num
  have hμ_eq : μ = geometricStepsize μ₁ (1 / 2) :=
    funext fun n ↦ tailStepsize_geometricPMF μ₁ hc0 hc1 n
  have hμ_sum : Summable μ := by
    rw [hμ_eq]; exact summable_geometricStepsize μ₁ hc0 hc1
  have hvarrho : varrho μ p = μ₁ ^ 2 := varrho_tailStepsize μ₁ hp
  have hFC2 : ∀ ξ : Fin 2, ContDiff ℝ 2 (F ξ) := fun ξ ↦
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const 2).sub contDiff_const
  have hFL : ∀ ξ : Fin 2, TauCeti.HasLipschitzGrad 1 (F ξ) (∇ (F ξ)) := fun ξ ↦ by
    simpa [F] using shifted_half_norm_sq_lipschitzGrad (s ξ • e₀)
  have hint_eval : ∀ h : Fin 2 → ℝ, ∫ ξ, h ξ ∂ν = 1 / 2 * h 0 + 1 / 2 * h 1 := fun h ↦ by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp [Measure.real, ν]
  have hf_app : ∀ y : EuclideanSpace ℝ (Fin 2), (∫ ξ : Fin 2, F ξ y ∂ν) = ‖y‖ ^ 2 / 2 :=
    fun y ↦ by
      rw [hint_eval]
      have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
      have hpar := parallelogram_law_with_norm ℝ y e₀
      rw [he0_norm] at hpar
      dsimp [F, s]
      simp only [one_smul, neg_one_smul, sub_neg_eq_add]
      linarith
  have hf_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Fin 2, F ξ y ∂ν) =
      fun y ↦ ‖y‖ ^ 2 / 2 := funext hf_app
  have hglb : IsGLB (Set.range (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Fin 2, F ξ y ∂ν)) 0 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, rfl⟩; dsimp only; rw [hf_app]; positivity
    · intro b hb; have h0 := hb ⟨0, rfl⟩; simpa [hf_app] using h0
  have hgrad_neq : ∀ y : EuclideanSpace ℝ (Fin 2), ∇ (F 0) y ≠ ∇ (F 1) y := fun y heq ↦ by
    have h0 : ∇ (F 0) y = y - e₀ := by
      simpa [F, s] using congrFun (shifted_half_norm_sq_grad (s 0 • e₀)) y
    have h1 : ∇ (F 1) y = y + e₀ := by
      simpa [F, s] using congrFun (shifted_half_norm_sq_grad (s 1 • e₀)) y
    rw [h0, h1] at heq
    have h0eq : (2 : ℝ) • e₀ = 0 := by
      have : (y + e₀) - (y - e₀) = (2 : ℝ) • e₀ := by module
      rw [← this, heq, sub_self]
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0eq
    simp [e₀] at hval
  have hgap : 0 < 0 - ∫ ξ : Fin 2, fStarXi ξ ∂ν := by
    rw [hint_eval]; dsimp [fStarXi]; norm_num
  have hgrad_x0_ne : ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Fin 2, F ξ y ∂ν) e₀ ≠ 0 := by
    rw [hf_eq]
    have hgr : ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) = id := by
      ext y i
      have hf1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) =
          fun z ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0 := by ext z; ring
      rw [hf1, TauCeti.gradient_mul_norm_sq_add 1 0 y]; simp
    rw [hgr, id_eq]
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [e₀] at hval
  have hx_neq : zooSGDIterate (stochasticEstimatorP4 F μ p) η₄ e₀ 1 ω₀ ≠
      zooSGDIterate (stochasticEstimatorP4 F μ p) η₄ e₀ 1 ω₁ := by
    rw [zooSGDIterate_succ, zooSGDIterate_zero, zooSGDIterate_succ, zooSGDIterate_zero]
    have hμ_pos : ∀ m : ℕ+, 0 < μ m := fun m ↦ tailStepsize_pos hμ₁ hp m
    have hp1 : (p 1).toReal = 1 / 2 := by
      simp [p, geometricPMF_toReal_apply]; norm_num
    have hμ1_val : μ 1 = 1 / 2 := tailStepsize_one μ₁ p
    have hμ2_val : μ 2 = 1 / 4 := by
      rw [show μ = geometricStepsize μ₁ (1 / 2) from hμ_eq, geometricStepsize_apply]
      norm_num [μ₁]
    have hF0_eq : ∀ y : EuclideanSpace ℝ (Fin 2), F 0 y = ‖y - e₀‖ ^ 2 / 2 - 1 / 2 :=
      fun y ↦ by simp [F, s]
    have hF1_eq : ∀ y : EuclideanSpace ℝ (Fin 2), F 1 y = ‖y + e₀‖ ^ 2 / 2 - 1 / 2 :=
      fun y ↦ by simp [F, s]
    have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hdq0 : ∀ m : ℝ, diffQuotient (F 0) e₀ v₀ m = m * ‖e₀‖ ^ 2 := fun m ↦ by
      rw [diffQuotient_apply, hF0_eq, hF0_eq, sub_self, norm_zero, zero_pow two_ne_zero, zero_div,
        zero_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        show v₀ = Real.sqrt 2 • e₀ from rfl, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (by norm_num)]
      by_cases hm : m = 0
      · simp [hm]
      · field_simp [hm]; ring
    have he1_shift : ∀ m : ℝ, e₀ + m • v₀ + e₀ = (2 + m * Real.sqrt 2) • e₀ := fun m ↦ by
      dsimp [v₀]; module
    have hdq1 : ∀ m : ℝ, m ≠ 0 →
        diffQuotient (F 1) e₀ v₀ m = 2 * Real.sqrt 2 + m := fun m hm ↦ by
      rw [diffQuotient_apply, hF1_eq, hF1_eq, he1_shift, show e₀ + e₀ = (2 : ℝ) • e₀ by module,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he0_norm, mul_one, mul_one,
        sq_abs, sq_abs]
      have : ((2 + m * Real.sqrt 2) ^ 2 / 2 - 1 / 2 - ((2 : ℝ) ^ 2 / 2 - 1 / 2)) / m =
          (4 * m * Real.sqrt 2 + m ^ 2 * (Real.sqrt 2) ^ 2) / (2 * m) := by ring
      rw [this, Real.sq_sqrt (by norm_num)]
      field_simp [hm]
      ring
    have hP4_0 : stochasticEstimatorP4 F μ p e₀ (ω₀ 0) = 0 := by
      dsimp only [ω₀]
      rw [stochasticEstimatorP4_apply, estimatorP4_apply, telescopingTerm_apply]
      dsimp only
      rw [hdq0 (μ 1), hdq0 (μ (1 + 1)), hμ1_val, show (1 + 1 : ℕ+) = 2 from rfl,
        hμ2_val, hp1, he0_norm]
      rw [show (1 / 2 * 1 ^ 2 + (1 / 4 * 1 ^ 2 - 1 / 2 * 1 ^ 2) / (1 / 2) : ℝ) = 0 by norm_num,
        zero_smul]
    have hP4_1 : stochasticEstimatorP4 F μ p e₀ (ω₁ 0) = (4 : ℝ) • e₀ := by
      dsimp only [ω₁]
      rw [stochasticEstimatorP4_apply, estimatorP4_apply, telescopingTerm_apply]
      dsimp only
      rw [hdq1 (μ 1) (hμ_pos 1).ne', hdq1 (μ (1 + 1)) (hμ_pos (1 + 1)).ne',
        hμ1_val, show (1 + 1 : ℕ+) = 2 from rfl, hμ2_val, hp1]
      dsimp [v₀]
      rw [smul_smul]
      have hcoef : (2 * Real.sqrt 2 + 1 / 2 +
          (2 * Real.sqrt 2 + 1 / 4 - (2 * Real.sqrt 2 + 1 / 2)) / (1 / 2)) * Real.sqrt 2 =
          2 * (Real.sqrt 2) ^ 2 := by ring
      rw [hcoef, Real.sq_sqrt (by norm_num), show (2 * 2 : ℝ) = 4 by norm_num]
    rw [hP4_0, hP4_1, smul_zero, sub_zero, smul_smul, show η₄ * 4 = 1 by norm_num [η₄],
      one_smul, sub_self]
    intro he0_0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) he0_0
    simp [e₀] at hval
  have hconv4 := cor_sgd_convergence_repaired_p4
    (ν := ν) (L := 1) (fStar := 0) (μ₁ := μ₁) (η := η₄) (T := 4)
    (f := fun y ↦ ∫ ξ, F ξ y ∂ν) (F := F) (fStarXi := fStarXi)
    hFL (fun ξ y ↦ by dsimp [F, fStarXi]; linarith [sq_nonneg ‖y - s ξ • e₀‖])
    Integrable.of_finite (fun _ ↦ measurable_of_countable _) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ rfl) hglb hμ₁ hp hμ_sum (by norm_num [η₄]) (by norm_num [η₄]) (by decide : 0 < 4) e₀
  have hconv3 := cor_sgd_convergence_repaired_p3
    (ν := ν) (L := 1) (fStar := 0) (μ₁ := μ₁) (η := η₃) (T := 4)
    (f := fun y ↦ ∫ ξ, F ξ y ∂ν) (F := F) (fStarXi := fStarXi)
    hFC2 hFL (fun ξ y ↦ by dsimp [F, fStarXi]; linarith [sq_nonneg ‖y - s ξ • e₀‖])
    Integrable.of_finite (fun _ ↦ measurable_of_countable _) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ rfl) hglb hμ₁ hp hμ_sum (by norm_num [η₃]) (by norm_num [η₃]) (by decide : 0 < 4) e₀
  exact ⟨hμ₁, hp, hμ_sum, hvarrho, hFC2, hFL, hgrad_neq,
    fun ξ y ↦ by dsimp [F, fStarXi]; linarith [sq_nonneg ‖y - s ξ • e₀‖],
    Integrable.of_finite, fun _ ↦ Integrable.of_finite, hglb, hgap, hgrad_x0_ne,
    by norm_num [η₄], by norm_num [η₄], by norm_num [η₃], by norm_num [η₃], hx_neq,
    hconv4, hconv3⟩

end CounterexampleAndWitness

/-! ### 2. Unified Statements for `\label{thm:unbiased}` & `\label{thm:variance}` -/

section CombinedTheorems

/-- Unified unbiasedness theorem (`\label{thm:unbiased}` and `\label{thm:unbiased-appendix}`):
for any estimator `P ∈ InUnbiasedFamily f μ p V Q x`,
(a) `P` is an unbiased estimator of the directional derivative `lineDeriv ℝ f x v = ⟪∇ f x, v⟫_ℝ`
    for `V`-almost every direction `v`; and
(b) if `V` has isotropic second moment `𝔼[v v^⊤] = I_d`, then the vector estimator `P(n, v, ω) • v`
    is an unbiased estimator of `∇ f x`. -/
theorem thm_unbiased {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℕ+ → ℝ} {p : PMF ℕ+}
    {V : Measure (EuclideanSpace ℝ (Fin d))} {Q : Measure Ω}
    {x : EuclideanSpace ℝ (Fin d)} {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hP : InUnbiasedFamily f μ p V Q x P) :
    (∀ᵐ v ∂V,
      Integrable (fun n : ℕ+ ↦ ∫ ω, P n v ω ∂Q) p.toMeasure ∧
        (∫ n, (∫ ω, P n v ω ∂Q) ∂p.toMeasure = lineDeriv ℝ f x v) ∧
        (∫ n, (∫ ω, P n v ω ∂Q) ∂p.toMeasure = ⟪∇ f x, v⟫_ℝ)) ∧
      (HasIsotropicSecondMoment V →
        Integrable (fun v ↦ (∫ n, (∫ ω, P n v ω ∂Q) ∂p.toMeasure) • v) V ∧
          ∫ v, (∫ n, (∫ ω, P n v ω ∂Q) ∂p.toMeasure) • v ∂V = ∇ f x) :=
  ⟨thm_unbiased_directional hP, fun hV ↦ thm_unbiased_gradient hP hV⟩

/-- Unified variance theorem (`\label{thm:variance}` and `\label{thm:variance-appendix}`, repaired):
under `ContDiff ℝ 2 f`, `HasLipschitzGrad L f (∇ f)`, positive summable `μ`, positive `p`, and
`V = scaledSphereMeasure d`:
(a) if `f x ≠ 0` (in particular whenever `(Optimization.hessianMatrix f x).PosDef ∧ f x ≠ 0`),
    `estimatorP1` has variance `⊤`;
(b) when `varrho` is finite, `estimatorP4` satisfies
    `Var[P_4 v] ≤ (d - 1)‖∇ f x‖^2 + (3/4)L^2 d^3 μ₁^2 + (1/2)L^2 d^3 ϱ`;
(c) when `varrho` is finite, `estimatorP3` satisfies the repaired relative variance bound
    `Var[P_3 v] ≤ Var[P_4 v] + 2 d ‖∇ f x‖^2 + (7/4)L^2 d^3 μ₁^2 + (1/4)L^2 d^3 ϱ`;
(d) if `∇ f x ≠ 0` then `estimatorP2` has variance `⊤`, whereas if `∇ f x = 0` and both `varrho`
    and `varphi` are finite then `estimatorP2` has finite variance satisfying the repaired bound. -/
theorem thm_variance_repaired {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p) (x : EuclideanSpace ℝ (Fin d)) :
    ((Optimization.hessianMatrix f x).PosDef → f x ≠ 0 →
      estimatorVarianceENNReal f p (scaledSphereMeasure d) (uniformFinMeasure 4) x
        (estimatorP1 f μ p x) = ⊤) ∧
      (Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal) →
        estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 1) x
            (estimatorP4 f μ p x) ≤
          ((d : ℝ) - 1) * ‖∇ f x‖ ^ 2 + 3 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 +
            L ^ 2 * (d : ℝ) ^ 3 / 2 * varrho μ p ∧
        estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 2) x
            (estimatorP3 f μ p x) ≤
          estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 1) x
              (estimatorP4 f μ p x) +
            2 * (d : ℝ) * ‖∇ f x‖ ^ 2 + 7 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 +
            L ^ 2 / 4 * (d : ℝ) ^ 3 * varrho μ p) ∧
      (∇ f x ≠ 0 →
        estimatorVarianceENNReal f p (scaledSphereMeasure d) (uniformFinMeasure 3) x
          (estimatorP2 f μ p x) = ⊤) ∧
      (Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal) →
        Summable (fun n : ℕ+ ↦ (μ n) ^ 2 / (p n).toReal) →
        ∇ f x = 0 →
        estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 3) x
            (estimatorP2 f μ p x) ≤
          estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 1) x
              (estimatorP4 f μ p x) +
            3 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 +
            3 * L ^ 2 / 2 * (d : ℝ) ^ 3 * varrho μ p +
            9 * L ^ 2 / 4 * (d : ℝ) ^ 3 * varphi μ p) := by
  refine ⟨fun _ hfx ↦
      estimatorVarianceENNReal_estimatorP1_eq_top_of_ne_zero hfC2.continuous.continuousAt
        (isStepsizeSeq_of_summable hμ_pos hμ_sum) hp hfx,
    fun hvarrho ↦ ⟨thm_variance_p4 hfC2 hfL hμ_pos hμ_sum hp hvarrho x,
      lemma_variance_p3_repaired hfC2 hfL hμ_pos hμ_sum hp hvarrho x⟩,
    fun hgrad ↦ estimatorVarianceENNReal_estimatorP2_eq_top_of_grad_ne_zero hfL hμ_pos hμ_sum hp
      hgrad,
    fun hvarrho hvarphi hgrad ↦
      (lemma_variance_p2_at_critical_point hfC2 hfL hμ_pos hμ_sum hp hvarrho hvarphi hgrad).2.2⟩

end CombinedTheorems

end Papers.arxiv_2510_19953
