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

public import Papers.arxiv_2510_19953.Convergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Zeroth-Order SGD Convergence and Sample Complexity

This module formalizes the i.i.d. stochastic gradient descent iterate trajectory over
`Measure.infinitePi`, the general Khaled--Richtárik ABC convergence theorem for i.i.d. zeroth-order
oracles, the repaired convergence guarantees for `stochasticEstimatorP4` and
`stochasticEstimatorP3`, and the `O(d / ε^4)` sample complexity bounds of Shaocong Ma and Heng
Huang, "On the Optimal Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization",
`arXiv:2510.19953v1`, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_19953.zooSGDPrefix`,
  `Papers.arxiv_2510_19953.zooSGDIterate`: i.i.d. stochastic gradient descent iterates driven by a
  step oracle over an infinite product probability space `Measure.infinitePi`.
* `Papers.arxiv_2510_19953.measurable_zooSGDPrefix`,
  `Papers.arxiv_2510_19953.iid_sgd_moments_bundle`,
  `Papers.arxiv_2510_19953.integral_zooSGDIterate_succ`: measurability, square-integrability,
  tower property, and one-step expected recursion helpers for i.i.d. SGD iterates.
* `Papers.arxiv_2510_19953.iid_sgd_expected_smoothness_converges_abc`,
  `Papers.arxiv_2510_19953.iid_sgd_expected_smoothness_converges_exp`: general nonconvex SGD
  convergence over i.i.d. gradient samples satisfying `Optimization.HasExpectedSmoothness`.
* `Papers.arxiv_2510_19953.cor_sgd_convergence_repaired_p4_sharp`,
  `Papers.arxiv_2510_19953.cor_sgd_convergence_repaired_p4`,
  `Papers.arxiv_2510_19953.cor_sgd_convergence_repaired_p3`: repaired ABC nonconvex SGD
  convergence bounds for `stochasticEstimatorP4` and `stochasticEstimatorP3`.
* `Papers.arxiv_2510_19953.cor_sgd_sample_complexity_p4`,
  `Papers.arxiv_2510_19953.cor_sgd_sample_complexity_p3`: explicit `O(d / ε^4)` sample
  complexity bounds for achieving `min_{t < T} 𝔼‖∇ f(x_t)‖ ≤ ε` via `η = 1 / (2 L √(d T))` and
  `μ_1 ≤ μ_0 / d`.

## Source correspondence

* `tex/main.tex` and `tex/appendix.tex`: `zooSGDPrefix`, `zooSGDIterate`,
  `iid_sgd_expected_smoothness_converges_abc`, `iid_sgd_expected_smoothness_converges_exp`,
  `cor_sgd_convergence_repaired_p4_sharp`, `cor_sgd_convergence_repaired_p4`,
  `cor_sgd_convergence_repaired_p3`, `cor_sgd_sample_complexity_p4`,
  `cor_sgd_sample_complexity_p3`.

## Formalization Notes

* In `tex/main.tex` and `tex/appendix.tex` of `arXiv:2510.19953v1`, the convergence corollary
  invokes the BC regime under `η ∈ (0, 1 / (L^2 d)]` for `k = 2, 3, 4` without the exponential
  ABC stepsize condition `L^2 d η^2 T ≤ 1` (`3 L^2 d η^2 T ≤ 1` for `k = 3`), without the
  `exp 1` prefactor, and without adjusting `k = 2` (infinite variance) or `k = 3` (`C_3 = 9 L^2 / 4`
  and `6 d L` gap coefficient). The repaired convergence and complexity bounds are established here,
  while the explicit counterexample and joint non-vacuity witness are proved in
  `Papers/arxiv_2510_19953/Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2510_19953

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

/-! ### 1. I.i.d. SGD Trajectory & General ABC Convergence -/

section IIDSGD

/-- Finite-horizon prefix map defining the `t`-th SGD iterate on `Fin t → Q` driven by
`step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def zooSGDPrefix {d : ℕ} {Q : Type*}
    (step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (t : ℕ) → (Fin t → Q) → EuclideanSpace ℝ (Fin d)
  | 0, _ => x₀
  | t + 1, q =>
      zooSGDPrefix step η x₀ t (fun i ↦ q i.castSucc) -
        η • step (zooSGDPrefix step η x₀ t (fun i ↦ q i.castSucc)) (q (Fin.last t))

@[simp]
theorem zooSGDPrefix_zero {d : ℕ} {Q : Type*}
    (step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (q : Fin 0 → Q) :
    zooSGDPrefix step η x₀ 0 q = x₀ := by
  conv_lhs => unfold zooSGDPrefix

theorem zooSGDPrefix_succ {d : ℕ} {Q : Type*}
    (step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (q : Fin (t + 1) → Q) :
    zooSGDPrefix step η x₀ (t + 1) q =
      zooSGDPrefix step η x₀ t (fun i ↦ q i.castSucc) -
        η • step (zooSGDPrefix step η x₀ t (fun i ↦ q i.castSucc)) (q (Fin.last t)) := by
  conv_lhs => unfold zooSGDPrefix

/-- Sequence of SGD iterates `x t ω` on the infinite sample path space `ℕ → Q`, using fresh sample
`ω t` at step `t`. -/
@[nolint defsWithUnderscore]
noncomputable def zooSGDIterate {d : ℕ} {Q : Type*}
    (step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → Q) :
    EuclideanSpace ℝ (Fin d) :=
  zooSGDPrefix step η x₀ t (fun i : Fin t ↦ ω i.1)

theorem zooSGDIterate_def {d : ℕ} {Q : Type*}
    (step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    zooSGDIterate step η x₀ = fun t ω ↦ zooSGDPrefix step η x₀ t (fun i : Fin t ↦ ω i.1) := by
  unfold zooSGDIterate; rfl

@[simp, grind =]
theorem zooSGDIterate_apply {d : ℕ} {Q : Type*}
    (step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → Q) :
    zooSGDIterate step η x₀ t ω = zooSGDPrefix step η x₀ t (fun i : Fin t ↦ ω i.1) := by
  unfold zooSGDIterate; rfl

theorem zooSGDIterate_zero {d : ℕ} {Q : Type*}
    (step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Q) :
    zooSGDIterate step η x₀ 0 ω = x₀ := by
  rw [zooSGDIterate_apply, zooSGDPrefix_zero]

theorem zooSGDIterate_succ {d : ℕ} {Q : Type*}
    (step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → Q) :
    zooSGDIterate step η x₀ (t + 1) ω =
      zooSGDIterate step η x₀ t ω - η • step (zooSGDIterate step η x₀ t ω) (ω t) := by
  rw [zooSGDIterate_apply, zooSGDPrefix_succ, zooSGDIterate_apply]
  rfl

private def restrictFin {Q : Type*} (t : ℕ) (ω : ℕ → Q) : Fin t → Q :=
  fun i ↦ ω i.1

private def splitAtFin {Q : Type*} (t : ℕ) (ω : ℕ → Q) : Q × (Fin t → Q) :=
  (ω t, restrictFin t ω)

private def rangeFinEquiv (n : ℕ) : Fin n ≃ ↥(Finset.range n) where
  toFun i := ⟨i.1, Finset.mem_range.mpr i.2⟩
  invFun i := ⟨i.1, Finset.mem_range.mp i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma measurable_restrictFin {Q : Type*} [MeasurableSpace Q] (t : ℕ) :
    Measurable (restrictFin (Q := Q) t) :=
  measurable_pi_iff.mpr fun i : Fin t ↦ measurable_pi_apply i.1

private lemma measurable_splitAtFin {Q : Type*} [MeasurableSpace Q] (t : ℕ) :
    Measurable (splitAtFin (Q := Q) t) :=
  (measurable_pi_apply t).prodMk (measurable_restrictFin t)

private lemma measurePreserving_restrictFin {Q : Type*} [MeasurableSpace Q]
    (νStep : Measure Q) [IsProbabilityMeasure νStep] (t : ℕ) :
    MeasurePreserving (restrictFin (Q := Q) t)
      (Measure.infinitePi fun _ : ℕ ↦ νStep)
      (Measure.pi fun _ : Fin t ↦ νStep) := by
  let e := (rangeFinEquiv t).symm
  let equivPi := MeasurableEquiv.piCongrLeft (fun _ : Fin t ↦ Q) e
  have h1 : MeasurePreserving (Finset.range t).restrict
      (Measure.infinitePi fun _ : ℕ ↦ νStep)
      (Measure.pi fun _ : ↥(Finset.range t) ↦ νStep) :=
    ⟨Finset.measurable_restrict _, Measure.infinitePi_map_restrict _⟩
  have h2 : MeasurePreserving equivPi
      (Measure.pi fun _ : ↥(Finset.range t) ↦ νStep)
      (Measure.pi fun _ : Fin t ↦ νStep) :=
    measurePreserving_piCongrLeft (fun _ : Fin t ↦ νStep) e
  have hcomp : restrictFin (Q := Q) t = equivPi ∘ (Finset.range t).restrict := by
    ext ω i; rfl
  rw [hcomp]
  exact h2.comp h1

private lemma measurePreserving_splitAtFin {Q : Type*} [MeasurableSpace Q]
    (νStep : Measure Q) [IsProbabilityMeasure νStep] (t : ℕ) :
    MeasurePreserving (splitAtFin (Q := Q) t)
      (Measure.infinitePi fun _ : ℕ ↦ νStep)
      (νStep.prod (Measure.pi fun _ : Fin t ↦ νStep)) := by
  let succEquiv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ Q) (Fin.last t)
  have h1 := measurePreserving_restrictFin νStep (t + 1)
  have h2 : MeasurePreserving succEquiv
      (Measure.pi fun _ : Fin (t + 1) ↦ νStep)
      (νStep.prod (Measure.pi fun _ : Fin t ↦ νStep)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ νStep) (Fin.last t)
  have hcomp : splitAtFin (Q := Q) t = succEquiv ∘ restrictFin (Q := Q) (t + 1) := by
    ext ω
    · rfl
    · simp [splitAtFin, restrictFin, succEquiv, Fin.init]
  rw [hcomp]
  exact h2.comp h1

private lemma integral_comp_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → E}
    (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)]

/-- Measurability of the finite-horizon SGD prefix `zooSGDPrefix step η x₀ t` whenever the step
map `(x, q) ↦ step x q` is jointly measurable. -/
theorem measurable_zooSGDPrefix {d : ℕ} {Q : Type*} [MeasurableSpace Q]
    {step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d)}
    (hstep_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Q ↦ step p.1 p.2))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℕ, Measurable (zooSGDPrefix step η x₀ t)
  | 0 => by
      have heq : zooSGDPrefix step η x₀ 0 = fun _ ↦ x₀ :=
        funext fun q ↦ zooSGDPrefix_zero step η x₀ q
      rw [heq]
      exact measurable_const
  | t + 1 => by
      have ih := measurable_zooSGDPrefix hstep_meas η x₀ t
      have hcast : Measurable (fun q : Fin (t + 1) → Q ↦ fun i : Fin t ↦ q i.castSucc) :=
        measurable_pi_iff.mpr fun i : Fin t ↦ measurable_pi_apply i.castSucc
      have hprev : Measurable (fun q : Fin (t + 1) → Q ↦
          zooSGDPrefix step η x₀ t (fun i ↦ q i.castSucc)) :=
        ih.comp hcast
      have hstep : Measurable (fun q : Fin (t + 1) → Q ↦
          step (zooSGDPrefix step η x₀ t (fun i ↦ q i.castSucc)) (q (Fin.last t))) :=
        hstep_meas.comp (hprev.prodMk (measurable_pi_apply (Fin.last t)))
      have heq : zooSGDPrefix step η x₀ (t + 1) =
          fun q ↦ zooSGDPrefix step η x₀ t (fun i ↦ q i.castSucc) -
            η • step (zooSGDPrefix step η x₀ t (fun i ↦ q i.castSucc)) (q (Fin.last t)) :=
        funext fun q ↦ zooSGDPrefix_succ step η x₀ t q
      rw [heq]
      exact hprev.sub (hstep.const_smul η)

/-- Measurability of the `t`-th i.i.d. SGD iterate `fun ω ↦ zooSGDIterate step η x₀ t ω` on
`ℕ → Q`. -/
theorem measurable_zooSGDIterate {d : ℕ} {Q : Type*} [MeasurableSpace Q]
    {step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d)}
    (hstep_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Q ↦ step p.1 p.2))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable (zooSGDIterate step η x₀ t) := by
  have heq : zooSGDIterate step η x₀ t = zooSGDPrefix step η x₀ t ∘ restrictFin t := rfl
  rw [heq]
  exact (measurable_zooSGDPrefix hstep_meas η x₀ t).comp (measurable_restrictFin t)

private lemma lintegral_ofReal_lt_top_of_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : α → ℝ} (hh : Integrable h μ) :
    (∫⁻ a, ENNReal.ofReal (h a) ∂μ) < ⊤ := by
  have hle : ∀ a, ENNReal.ofReal (h a) ≤ ‖h a‖ₑ := fun a ↦ by
    simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (le_abs_self (h a))
  exact (lintegral_mono hle).trans_lt hh.hasFiniteIntegral

/-- Integrability, `L²` moment control, tower unbiasedness, and expected smoothness along the
entire i.i.d. SGD iterate trajectory `zooSGDIterate step η x₀`. -/
theorem iid_sgd_moments_bundle {d : ℕ} {Q : Type*} [MeasurableSpace Q]
    {νStep : Measure Q} [IsProbabilityMeasure νStep]
    {L fStar A B C η : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y, fStar ≤ f y)
    (hstep_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Q ↦ step p.1 p.2))
    (hhes : ∀ y, Optimization.HasExpectedSmoothness νStep f fStar A B C y (step y))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ νStep)
    let x := zooSGDIterate step η x₀
    let g := fun t ω ↦ step (x t ω) (ω t)
    (∀ t, Integrable (fun ω ↦ f (x t ω)) P) ∧
      (∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P) ∧
      (∀ t, MemLp (g t) 2 P) ∧
      (∀ t, ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ∧
      (∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤
        2 * A * ∫ ω, (f (x t ω) - fStar) ∂P + B * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P + C) := by
  intro P x g
  let π : (t : ℕ) → Measure (Fin t → Q) := fun t ↦ Measure.pi fun _ : Fin t ↦ νStep
  let xPre := zooSGDPrefix step η x₀
  have hmeas_pre : ∀ t, Measurable (xPre t) := measurable_zooSGDPrefix hstep_meas η x₀
  have h_inv : ∀ t : ℕ,
      Integrable (fun qPrev : Fin t → Q ↦ f (xPre t qPrev)) (π t) ∧
        Integrable (fun qPrev : Fin t → Q ↦ ‖∇ f (xPre t qPrev)‖ ^ 2) (π t) ∧
        MemLp (fun r : Q × (Fin t → Q) ↦ step (xPre t r.2) r.1) 2 (νStep.prod (π t)) := by
    intro t
    induction t with
    | zero =>
      have hf0 : Integrable (fun qPrev : Fin 0 → Q ↦ f (xPre 0 qPrev)) (π 0) :=
        integrable_const (f x₀)
      have hgrad0 : Integrable (fun qPrev : Fin 0 → Q ↦ ‖∇ f (xPre 0 qPrev)‖ ^ 2) (π 0) :=
        integrable_const (‖∇ f x₀‖ ^ 2)
      have hg0_meas : Measurable (fun r : Q × (Fin 0 → Q) ↦ step (xPre 0 r.2) r.1) :=
        hstep_meas.comp (((hmeas_pre 0).comp measurable_snd).prodMk measurable_fst)
      have hG0 : MemLp (fun q : Q ↦ step x₀ q) 2 νStep := (hhes x₀).memLp_two
      have hG0_prod : MemLp (fun r : Q × (Fin 0 → Q) ↦ step (xPre 0 r.2) r.1)
          2 (νStep.prod (π 0)) := by
        rw [memLp_two_iff_integrable_sq_norm hg0_meas.aestronglyMeasurable]
        have hcomp : (fun r : Q × (Fin 0 → Q) ↦ ‖step (xPre 0 r.2) r.1‖ ^ 2) =
            (fun q : Q ↦ ‖step x₀ q‖ ^ 2) ∘ Prod.fst := by
          ext ⟨q, q0⟩; simp [xPre]
        rw [hcomp]
        exact (hG0.integrable_norm_pow two_ne_zero).comp_fst (ν := π 0)
      exact ⟨hf0, hgrad0, hG0_prod⟩
    | succ t ih =>
      rcases ih with ⟨hfx_t, hgrad_t, hg_t_prod⟩
      have hmp_split := measurePreserving_splitAtFin νStep t
      have hmp_t := measurePreserving_restrictFin νStep t
      have hmp_t1 := measurePreserving_restrictFin νStep (t + 1)
      have hfx_ω : Integrable (fun ω ↦ f (x t ω)) P := by
        have hcomp : (fun ω ↦ f (x t ω)) = (fun qPrev ↦ f (xPre t qPrev)) ∘ restrictFin t := rfl
        rw [hcomp]
        exact hmp_t.integrable_comp_of_integrable hfx_t
      have hgrad_ω : Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P := by
        have hcomp : (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) =
            (fun qPrev ↦ ‖∇ f (xPre t qPrev)‖ ^ 2) ∘ restrictFin t := rfl
        rw [hcomp]
        exact hmp_t.integrable_comp_of_integrable hgrad_t
      have hg_ω : MemLp (g t) 2 P := by
        have hcomp : g t = (fun r : Q × (Fin t → Q) ↦ step (xPre t r.2) r.1) ∘ splitAtFin t :=
          rfl
        rw [hcomp]
        exact hg_t_prod.comp_measurePreserving hmp_split
      have hg_sq_ω : Integrable (fun ω ↦ ‖g t ω‖ ^ 2) P := by
        simpa using hg_ω.integrable_norm_pow two_ne_zero
      have hfx1_meas : Measurable (fun ω ↦ f (x (t + 1) ω) - fStar) :=
        (hf.continuous.measurable.comp
          ((hmeas_pre (t + 1)).comp (measurable_restrictFin (t + 1)))).sub measurable_const
      have hdom_ω : Integrable (fun ω ↦
          (f (x t ω) - fStar) + |η| / 2 * (‖∇ f (x t ω)‖ ^ 2 + ‖g t ω‖ ^ 2) +
            L / 2 * η ^ 2 * ‖g t ω‖ ^ 2) P :=
        ((hfx_ω.sub (integrable_const fStar)).add
          ((hgrad_ω.add hg_sq_ω).const_mul (|η| / 2))).add
          (hg_sq_ω.const_mul (L / 2 * η ^ 2))
      have hfx1_sub_ω : Integrable (fun ω ↦ f (x (t + 1) ω) - fStar) P := by
        refine hdom_ω.mono' hfx1_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        have hnn : 0 ≤ f (x (t + 1) ω) - fStar := sub_nonneg.mpr (hlow _)
        rw [Real.norm_of_nonneg hnn]
        dsimp only [x, g]
        rw [zooSGDIterate_succ]
        have hquad := hf.apply_le_add_inner_add_div_norm_sq (x t ω) (x t ω - η • g t ω)
        rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs] at hquad
        have hcs : -(η * ⟪∇ f (x t ω), g t ω⟫_ℝ) ≤ |η| * ‖∇ f (x t ω)‖ * ‖g t ω‖ := by
          calc -(η * ⟪∇ f (x t ω), g t ω⟫_ℝ)
              ≤ |η * ⟪∇ f (x t ω), g t ω⟫_ℝ| := neg_le_abs _
            _ = |η| * |⟪∇ f (x t ω), g t ω⟫_ℝ| := abs_mul _ _
            _ ≤ |η| * (‖∇ f (x t ω)‖ * ‖g t ω‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg η)
            _ = |η| * ‖∇ f (x t ω)‖ * ‖g t ω‖ := by ring
        have hamgm : 2 * (‖∇ f (x t ω)‖ * ‖g t ω‖) ≤ ‖∇ f (x t ω)‖ ^ 2 + ‖g t ω‖ ^ 2 := by
          linarith [two_mul_le_add_sq ‖∇ f (x t ω)‖ ‖g t ω‖]
        have hamgm' : |η| * ‖∇ f (x t ω)‖ * ‖g t ω‖ ≤
            |η| / 2 * (‖∇ f (x t ω)‖ ^ 2 + ‖g t ω‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ |η| / 2)
          linarith
        linarith
      have hfx1_ω : Integrable (fun ω ↦ f (x (t + 1) ω)) P := by
        have hadd := hfx1_sub_ω.add (integrable_const fStar)
        exact hadd.congr (Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
      have hfx1 : Integrable (fun qNext : Fin (t + 1) → Q ↦ f (xPre (t + 1) qNext))
          (π (t + 1)) := by
        have hm : AEStronglyMeasurable (fun qNext : Fin (t + 1) → Q ↦ f (xPre (t + 1) qNext))
            (π (t + 1)) :=
          (hf.continuous.measurable.comp (hmeas_pre (t + 1))).aestronglyMeasurable
        exact (hmp_t1.integrable_comp hm).mp hfx1_ω
      have hgrad1_meas :
          Measurable (fun qNext : Fin (t + 1) → Q ↦ ‖∇ f (xPre (t + 1) qNext)‖ ^ 2) :=
        ((hf.continuous_grad.measurable.comp (hmeas_pre (t + 1))).norm.pow_const 2)
      have hgrad1 : Integrable (fun qNext : Fin (t + 1) → Q ↦ ‖∇ f (xPre (t + 1) qNext)‖ ^ 2)
          (π (t + 1)) := by
        refine ((hfx1.sub (integrable_const fStar)).const_mul (2 * L)).mono'
          hgrad1_meas.aestronglyMeasurable (Eventually.of_forall fun qNext ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact Optimization.norm_gradient_sq_le_two_mul_sub_of_bddBelow hf hlow _
      have hg1_meas : Measurable (fun r : Q × (Fin (t + 1) → Q) ↦ step (xPre (t + 1) r.2) r.1) :=
        hstep_meas.comp (((hmeas_pre (t + 1)).comp measurable_snd).prodMk measurable_fst)
      have hdom_sq : Integrable (fun qNext : Fin (t + 1) → Q ↦
          2 * A * (f (xPre (t + 1) qNext) - fStar) + B * ‖∇ f (xPre (t + 1) qNext)‖ ^ 2 + C)
          (π (t + 1)) :=
        (((hfx1.sub (integrable_const fStar)).const_mul (2 * A)).add
          (hgrad1.const_mul B)).add (integrable_const C)
      have hlin_lt : (∫⁻ r : Q × (Fin (t + 1) → Q),
          ‖step (xPre (t + 1) r.2) r.1‖ₑ ^ 2 ∂(νStep.prod (π (t + 1)))) < ⊤ := by
        have hm_enorm : Measurable (fun r : Q × (Fin (t + 1) → Q) ↦
            ‖step (xPre (t + 1) r.2) r.1‖ₑ ^ 2) :=
          hg1_meas.eNorm.pow_const 2
        rw [lintegral_prod_symm' _ hm_enorm]
        have hslice_le : ∀ qNext : Fin (t + 1) → Q,
            (∫⁻ q₁ : Q, ‖step (xPre (t + 1) qNext) q₁‖ₑ ^ 2 ∂νStep) ≤
              ENNReal.ofReal (2 * A * (f (xPre (t + 1) qNext) - fStar) +
                B * ‖∇ f (xPre (t + 1) qNext)‖ ^ 2 + C) := fun qNext ↦ by
          have hhes_q := hhes (xPre (t + 1) qNext)
          have hsq_eq : (∫⁻ q₁ : Q, ‖step (xPre (t + 1) qNext) q₁‖ₑ ^ 2 ∂νStep) =
              ENNReal.ofReal (∫ q₁ : Q, ‖step (xPre (t + 1) qNext) q₁‖ ^ 2 ∂νStep) := by
            rw [ofReal_integral_eq_lintegral_ofReal hhes_q.integrable_norm_sq
              (Eventually.of_forall fun _ ↦ sq_nonneg _)]
            refine lintegral_congr fun q₁ ↦ ?_
            rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal,
              ← eNorm_eq_nnNorm]
          rw [hsq_eq]
          exact ENNReal.ofReal_le_ofReal hhes_q.integral_norm_sq_le
        exact (lintegral_mono hslice_le).trans_lt (lintegral_ofReal_lt_top_of_integrable hdom_sq)
      have hg1_sq_int : Integrable (fun r : Q × (Fin (t + 1) → Q) ↦
          ‖step (xPre (t + 1) r.2) r.1‖ ^ 2) (νStep.prod (π (t + 1))) := by
        refine ⟨(hg1_meas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hfun : (fun r : Q × (Fin (t + 1) → Q) ↦ ‖‖step (xPre (t + 1) r.2) r.1‖ ^ 2‖ₑ) =
            fun r ↦ ‖step (xPre (t + 1) r.2) r.1‖ₑ ^ 2 := by
          ext r
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
            ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal,
            ← eNorm_eq_nnNorm]
        rw [hfun]
        exact hlin_lt
      have hg1_prod : MemLp (fun r : Q × (Fin (t + 1) → Q) ↦ step (xPre (t + 1) r.2) r.1)
          2 (νStep.prod (π (t + 1))) :=
        (memLp_two_iff_integrable_sq_norm hg1_meas.aestronglyMeasurable).mpr hg1_sq_int
      exact ⟨hfx1, hgrad1, hg1_prod⟩
  have hfx_all : ∀ t, Integrable (fun ω ↦ f (x t ω)) P := fun t ↦
    (measurePreserving_restrictFin νStep t).integrable_comp_of_integrable (h_inv t).1
  have hgrad_all : ∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P := fun t ↦
    (measurePreserving_restrictFin νStep t).integrable_comp_of_integrable (h_inv t).2.1
  have hg_all : ∀ t, MemLp (g t) 2 P := fun t ↦
    (h_inv t).2.2.comp_measurePreserving (measurePreserving_splitAtFin νStep t)
  refine ⟨hfx_all, hgrad_all, hg_all, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hmp_split := measurePreserving_splitAtFin νStep t
    have hmp_t := measurePreserving_restrictFin νStep t
    let h_in : Q × (Fin t → Q) → ℝ := fun r ↦ ⟪∇ f (xPre t r.2), step (xPre t r.2) r.1⟫_ℝ
    have h_in_meas : Measurable h_in := by
      have hg_meas : Measurable (fun r : Q × (Fin t → Q) ↦ step (xPre t r.2) r.1) :=
        hstep_meas.comp (((hmeas_pre t).comp measurable_snd).prodMk measurable_fst)
      have hgr_meas : Measurable (fun r : Q × (Fin t → Q) ↦ ∇ f (xPre t r.2)) :=
        hf.continuous_grad.measurable.comp ((hmeas_pre t).comp measurable_snd)
      exact continuous_inner.measurable.comp (hgr_meas.prodMk hg_meas)
    have h_in_int_prod : Integrable h_in (νStep.prod (π t)) := by
      have hgrad_prod : Integrable (fun r : Q × (Fin t → Q) ↦ ‖∇ f (xPre t r.2)‖ ^ 2)
          (νStep.prod (π t)) :=
        (h_inv t).2.1.comp_snd νStep
      have hg_sq_prod : Integrable (fun r : Q × (Fin t → Q) ↦ ‖step (xPre t r.2) r.1‖ ^ 2)
          (νStep.prod (π t)) := by
        simpa using (h_inv t).2.2.integrable_norm_pow two_ne_zero
      have hsum : Integrable (fun r : Q × (Fin t → Q) ↦
          ‖∇ f (xPre t r.2)‖ ^ 2 + ‖step (xPre t r.2) r.1‖ ^ 2) (νStep.prod (π t)) :=
        hgrad_prod.add hg_sq_prod
      refine (hsum.const_mul (1 / 2 : ℝ)).mono'
        h_in_meas.aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_eq_abs]
      have hcs := abs_real_inner_le_norm (∇ f (xPre t r.2)) (step (xPre t r.2) r.1)
      have hamgm := two_mul_le_add_sq ‖∇ f (xPre t r.2)‖ ‖step (xPre t r.2) r.1‖
      dsimp only [h_in]
      linarith
    have hint_in_eq : ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂P = ∫ ω, h_in (splitAtFin t ω) ∂P := rfl
    rw [hint_in_eq, integral_comp_mp hmp_split h_in_meas.aestronglyMeasurable,
      integral_prod_symm _ h_in_int_prod]
    have hinner_eq : (fun qPrev : Fin t → Q ↦ ∫ q₁ : Q, h_in (q₁, qPrev) ∂νStep) =
        fun qPrev ↦ ‖∇ f (xPre t qPrev)‖ ^ 2 := by
      ext qPrev
      have hhes_q := hhes (xPre t qPrev)
      have hc := (innerSL ℝ (∇ f (xPre t qPrev))).integral_comp_comm hhes_q.integrable
      dsimp only [innerSL_apply_apply] at hc
      dsimp only [h_in]
      rw [hc, hhes_q.integral_eq_gradient, real_inner_self_eq_norm_sq]
    have hgrad_eq_int : ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P =
        ∫ qPrev, ‖∇ f (xPre t qPrev)‖ ^ 2 ∂(π t) :=
      integral_comp_mp hmp_t (h_inv t).2.1.aestronglyMeasurable
    rw [hinner_eq, ← hgrad_eq_int]
  · have hmp_split := measurePreserving_splitAtFin νStep t
    have hmp_t := measurePreserving_restrictFin νStep t
    let h_sq : Q × (Fin t → Q) → ℝ := fun r ↦ ‖step (xPre t r.2) r.1‖ ^ 2
    have h_sq_int : Integrable h_sq (νStep.prod (π t)) := by
      simpa [h_sq] using (h_inv t).2.2.integrable_norm_pow two_ne_zero
    have hint_sq_eq : ∫ ω, ‖g t ω‖ ^ 2 ∂P = ∫ ω, h_sq (splitAtFin t ω) ∂P := rfl
    rw [hint_sq_eq, integral_comp_mp hmp_split h_sq_int.aestronglyMeasurable,
      integral_prod_symm _ h_sq_int]
    have hpart1 : Integrable (fun qPrev ↦ 2 * A * (f (xPre t qPrev) - fStar)) (π t) :=
      ((h_inv t).1.sub (integrable_const fStar)).const_mul (2 * A)
    have hpart2 : Integrable (fun qPrev ↦ B * ‖∇ f (xPre t qPrev)‖ ^ 2) (π t) :=
      (h_inv t).2.1.const_mul B
    have hpart12 : Integrable (fun qPrev ↦
        2 * A * (f (xPre t qPrev) - fStar) + B * ‖∇ f (xPre t qPrev)‖ ^ 2) (π t) :=
      hpart1.add hpart2
    have hdom_t : Integrable (fun qPrev : Fin t → Q ↦
        2 * A * (f (xPre t qPrev) - fStar) + B * ‖∇ f (xPre t qPrev)‖ ^ 2 + C) (π t) :=
      hpart12.add (integrable_const C)
    have hmono := integral_mono h_sq_int.integral_prod_right hdom_t fun qPrev ↦
      (hhes (xPre t qPrev)).integral_norm_sq_le
    rw [integral_add hpart12 (integrable_const C), integral_add hpart1 hpart2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hmono
    have hf_eq_int : ∫ ω, (f (x t ω) - fStar) ∂P =
        ∫ qPrev, (f (xPre t qPrev) - fStar) ∂(π t) :=
      integral_comp_mp hmp_t ((h_inv t).1.sub (integrable_const fStar)).aestronglyMeasurable
    have hgrad_eq_int : ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P =
        ∫ qPrev, ‖∇ f (xPre t qPrev)‖ ^ 2 ∂(π t) :=
      integral_comp_mp hmp_t (h_inv t).2.1.aestronglyMeasurable
    rwa [hf_eq_int, hgrad_eq_int]

/-- One-step tower expectation identity for `zooSGDIterate`: the expectation of `φ (x (t + 1) ω)`
equals the expectation over past randomness `ω` of the conditional expectation over the fresh sample
`q ~ νStep`. -/
theorem integral_zooSGDIterate_succ {d : ℕ} {Q : Type*} [MeasurableSpace Q]
    (νStep : Measure Q) [IsProbabilityMeasure νStep]
    {step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d)}
    (hstep_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Q ↦ step p.1 p.2))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : Measurable φ) (t : ℕ)
    (hφ_int : Integrable (fun ω ↦ φ (zooSGDIterate step η x₀ (t + 1) ω))
      (Measure.infinitePi (fun _ : ℕ ↦ νStep))) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ νStep)
    let x := zooSGDIterate step η x₀
    ∫ ω, φ (x (t + 1) ω) ∂P =
      ∫ ω, (∫ q, φ (x t ω - η • step (x t ω) q) ∂νStep) ∂P := by
  intro P x
  let π : Measure (Fin t → Q) := Measure.pi fun _ : Fin t ↦ νStep
  let xPre := zooSGDPrefix step η x₀
  have hmp_split := measurePreserving_splitAtFin νStep t
  have hmp_t := measurePreserving_restrictFin νStep t
  let g : Q × (Fin t → Q) → ℝ := fun r ↦ φ (xPre t r.2 - η • step (xPre t r.2) r.1)
  have hg_meas : Measurable g := by
    have hm1 : Measurable (fun r : Q × (Fin t → Q) ↦ xPre t r.2) :=
      (measurable_zooSGDPrefix hstep_meas η x₀ t).comp measurable_snd
    have hm2 : Measurable (fun r : Q × (Fin t → Q) ↦ step (xPre t r.2) r.1) :=
      hstep_meas.comp (hm1.prodMk measurable_fst)
    exact hφ_meas.comp (hm1.sub (hm2.const_smul η))
  have hlhs_eq : (fun ω ↦ φ (x (t + 1) ω)) = fun ω ↦ g (splitAtFin t ω) := funext fun ω ↦ by
    dsimp [g, x, xPre, splitAtFin, restrictFin]
    rw [zooSGDIterate_succ]
    rfl
  have hlhs_comp : (fun ω ↦ φ (x (t + 1) ω)) = g ∘ splitAtFin t := hlhs_eq
  have hg_int : Integrable g (νStep.prod π) :=
    (hmp_split.integrable_comp hg_meas.aestronglyMeasurable).mp (hlhs_comp ▸ hφ_int)
  rw [hlhs_eq, integral_comp_mp hmp_split hg_meas.aestronglyMeasurable, integral_prod_symm _ hg_int]
  exact (integral_comp_mp hmp_t hg_int.integral_prod_right.aestronglyMeasurable).symm

/-- General nonconvex SGD stationarity guarantee over i.i.d. samples from `νStep` whose gradient
step oracle `step` is jointly measurable and satisfies `Optimization.HasExpectedSmoothness`. -/
theorem iid_sgd_expected_smoothness_converges_abc {d : ℕ} {Q : Type*} [MeasurableSpace Q]
    (νStep : Measure Q) [IsProbabilityMeasure νStep]
    {L fStar A B C η : ℝ} {T : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y, fStar ≤ f y)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) (hLBη : L * B * η ≤ 1) (hT : 0 < T)
    (hstep_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Q ↦ step p.1 p.2))
    (hhes : ∀ y, Optimization.HasExpectedSmoothness νStep f fStar A B C y (step y))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ νStep)
    let x := zooSGDIterate step η x₀
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
      (1 + L * A * η ^ 2) ^ T * (L * C * η + 2 / (η * (T : ℝ)) * (f x₀ - fStar)) := by
  intro P x
  rcases iid_sgd_moments_bundle hf hlow hstep_meas hhes x₀ (η := η) with
    ⟨hfx_int, hgrad_int, hg_mem, hunb, habc⟩
  have h0_eq : ∫ ω, (f (x 0 ω) - fStar) ∂P = f x₀ - fStar := by
    simp [x, P, integral_const, probReal_univ]
  have hsgd := lemma_1_abc hf hlow hA hC hη hLBη hT (zooSGDIterate_succ step η x₀)
    hfx_int hgrad_int hg_mem hunb habc
  rwa [h0_eq] at hsgd

/-- Constant-factor exponential nonconvex SGD stationarity guarantee over i.i.d. samples from
`νStep` under `L * A * η ^ 2 * T ≤ 1`. -/
theorem iid_sgd_expected_smoothness_converges_exp {d : ℕ} {Q : Type*} [MeasurableSpace Q]
    (νStep : Measure Q) [IsProbabilityMeasure νStep]
    {L fStar A B C η : ℝ} {T : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {step : EuclideanSpace ℝ (Fin d) → Q → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y, fStar ≤ f y)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) (hLBη : L * B * η ≤ 1)
    (hLAT : L * A * η ^ 2 * (T : ℝ) ≤ 1) (hT : 0 < T)
    (hstep_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Q ↦ step p.1 p.2))
    (hhes : ∀ y, Optimization.HasExpectedSmoothness νStep f fStar A B C y (step y))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ νStep)
    let x := zooSGDIterate step η x₀
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
      Real.exp 1 * L * C * η + 2 * Real.exp 1 / (η * (T : ℝ)) * (f x₀ - fStar) := by
  intro P x
  rcases iid_sgd_moments_bundle hf hlow hstep_meas hhes x₀ (η := η) with
    ⟨hfx_int, hgrad_int, hg_mem, hunb, habc⟩
  have h0_eq : ∫ ω, (f (x 0 ω) - fStar) ∂P = f x₀ - fStar := by
    simp [x, P, integral_const, probReal_univ]
  have hsgd := lemma_1_abc_exp hf hlow hA hC hη hLBη hLAT hT (zooSGDIterate_succ step η x₀)
    hfx_int hgrad_int hg_mem hunb habc
  rwa [h0_eq] at hsgd

end IIDSGD

/-! ### 2. Repaired Zeroth-Order SGD Convergence -/

section RepairedConvergence

private lemma measurable_joint_diffQuotient_sgd {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {L : ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y)) (m : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d) ↦
      diffQuotient (F p.2.1) p.1 p.2.2 m) := by
  have hF_joint :=
    measurable_uncurry_of_continuous_of_measurable (fun ξ ↦ (hF ξ).continuous) hF_meas
  have hshift : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d) ↦
      F p.2.1 (p.1 + m • p.2.2)) :=
    hF_joint.comp
      ((measurable_fst.add
          ((measurable_const (a := m)).smul (measurable_snd.comp measurable_snd))).prodMk
        (measurable_fst.comp measurable_snd))
  have hbase : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d) ↦
      F p.2.1 p.1) :=
    hF_joint.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  simp_rw [diffQuotient_apply]
  exact (hshift.sub hbase).div_const m

private lemma measurable_prod_discrete_sgd {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Countable β] [DiscreteMeasurableSpace β]
    [MeasurableSpace γ] [Countable γ] [DiscreteMeasurableSpace γ] [MeasurableSpace δ]
    {h : α × β × γ → δ} (hh : ∀ b c, Measurable (fun a ↦ h (a, b, c))) :
    Measurable h := by
  intro s hs
  have hpre : h ⁻¹' s =
      ⋃ (b : β) (c : γ), ((fun a ↦ h (a, b, c)) ⁻¹' s) ×ˢ (({b} : Set β) ×ˢ ({c} : Set γ)) := by
    ext ⟨a, b, c⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun c ↦
    (hh b c hs).prod (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete)

private def sgdReassocEquiv (E Ξ Ω : Type*) [MeasurableSpace E] [MeasurableSpace Ξ]
    [MeasurableSpace Ω] : (E × Ξ × E) × ℕ+ × Ω ≃ᵐ E × Ξ × ℕ+ × E × Ω where
  toFun := fun ⟨⟨x, ξ, v⟩, n, u⟩ ↦ (x, ξ, n, v, u)
  invFun := fun ⟨x, ξ, n, v, u⟩ ↦ ((x, ξ, v), n, u)
  left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
  measurable_toFun :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_snd))))
  measurable_invFun :=
    (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

private lemma measurable_uncurry_zoo_sgd {d : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω]
    (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) →
      ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (hscal : ∀ n u, Measurable (fun a : EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d) ↦
      P (F a.2.1) a.1 n a.2.2 u)) :
    Measurable (fun pq : EuclideanSpace ℝ (Fin d) × Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
      stochasticZOOEstimator F P pq.1 pq.2) := by
  let e := sgdReassocEquiv (EuclideanSpace ℝ (Fin d)) Ξ Ω
  have hm_e : Measurable
      (fun r : (EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d)) × ℕ+ × Ω ↦
        P (F r.1.2.1) r.1.1 r.2.1 r.1.2.2 r.2.2 • r.1.2.2) :=
    measurable_prod_discrete_sgd fun n u ↦ (hscal n u).smul (measurable_snd.comp measurable_snd)
  have hfun : (fun pq : EuclideanSpace ℝ (Fin d) × Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
      stochasticZOOEstimator F P pq.1 pq.2) =
      (fun r ↦ P (F r.1.2.1) r.1.1 r.2.1 r.1.2.2 r.2.2 • r.1.2.2) ∘ e.symm :=
    funext fun ⟨_, _, _, _, _⟩ ↦ by simp [e, sgdReassocEquiv, stochasticZOOEstimator_apply]
  rw [hfun]
  exact hm_e.comp e.symm.measurable

/-- Joint measurability of `stochasticEstimatorP4 F μ p` as a function of `(x, q)`. -/
theorem measurable_joint_stochasticEstimatorP4 {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {L : ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y)) (μ : ℕ+ → ℝ) (p : PMF ℕ+) :
    Measurable (fun pq : EuclideanSpace ℝ (Fin d) × Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1 ↦
      stochasticEstimatorP4 F μ p pq.1 pq.2) := by
  have heq : (fun pq : EuclideanSpace ℝ (Fin d) × Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1 ↦
      stochasticEstimatorP4 F μ p pq.1 pq.2) =
      fun pq ↦ stochasticZOOEstimator F (fun f' y ↦ estimatorP4 f' μ p y) pq.1 pq.2 :=
    funext fun ⟨_, _, _, _, _⟩ ↦ by simp [stochasticEstimatorP4_apply, stochasticZOOEstimator_apply]
  rw [heq]
  refine measurable_uncurry_zoo_sgd F (fun f' y ↦ estimatorP4 f' μ p y) fun n _ ↦ ?_
  simp_rw [estimatorP4_apply, telescopingTerm_apply]
  have hdq := measurable_joint_diffQuotient_sgd hF hF_meas
  exact (hdq (μ 1)).add (((hdq (μ (n + 1))).sub (hdq (μ n))).div_const (p n).toReal)

/-- Joint measurability of `stochasticEstimatorP3 F μ p` as a function of `(x, q)`. -/
theorem measurable_joint_stochasticEstimatorP3 {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {L : ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y)) (μ : ℕ+ → ℝ) (p : PMF ℕ+) :
    Measurable (fun pq : EuclideanSpace ℝ (Fin d) × Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 2 ↦
      stochasticEstimatorP3 F μ p pq.1 pq.2) := by
  have heq : (fun pq : EuclideanSpace ℝ (Fin d) × Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 2 ↦
      stochasticEstimatorP3 F μ p pq.1 pq.2) =
      fun pq ↦ stochasticZOOEstimator F (fun f' y ↦ estimatorP3 f' μ p y) pq.1 pq.2 :=
    funext fun ⟨_, _, _, _, _⟩ ↦ by simp [stochasticEstimatorP3_apply, stochasticZOOEstimator_apply]
  rw [heq]
  refine measurable_uncurry_zoo_sgd F (fun f' y ↦ estimatorP3 f' μ p y) fun n u ↦ ?_
  have hdq := measurable_joint_diffQuotient_sgd hF hF_meas
  fin_cases u
  · change Measurable (fun a : EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d) ↦
      estimatorP3 (F a.2.1) μ p a.1 n a.2.2 0)
    simp_rw [estimatorP3_zero]
    exact measurable_const.mul (((hdq (μ (n + 1))).sub (hdq (μ n))).div_const (p n).toReal)
  · change Measurable (fun a : EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d) ↦
      estimatorP3 (F a.2.1) μ p a.1 n a.2.2 1)
    simp_rw [estimatorP3_one]; exact measurable_const.mul (hdq (μ 1))

private lemma hasLipschitzGrad_expectation_sgd {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    (hFx : ∀ y, Integrable (fun ξ ↦ F ξ y) ν)
    (hf_eq : ∀ y, f y = ∫ ξ, F ξ y ∂ν) :
    TauCeti.HasLipschitzGrad L f (∇ f) := by
  have hGx : ∀ y, Integrable (fun ξ ↦ ∇ (F ξ) y) ν :=
    integrable_grad_of_integrable_apply hF hFx hF_meas
  rw [show f = fun y ↦ ∫ ξ, F ξ y ∂ν from funext hf_eq]
  exact hasLipschitzGrad_expectation hF hFx hGx

/-- Sharp repaired convergence corollary for
`stochasticEstimatorP4`: under `L ^ 2 * d * η ^ 2 * T ≤ 1`, `min_{t < T} 𝔼‖∇ f(x_t)‖^2` is
bounded by `e L η [ (L^2 / 4) d^3 μ₁^2 + 2 d L Δ ] + 2 e / (η T) * (f x₀ - fStar)`. -/
theorem cor_sgd_convergence_repaired_p4_sharp {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L fStar μ₁ η : ℝ} {T : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStarXi : Ξ → ℝ} (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y) (hfStarXi : Integrable fStarXi ν)
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    (hFx : ∀ y, Integrable (fun ξ ↦ F ξ y) ν)
    (hf_eq : ∀ y, f y = ∫ ξ, F ξ y ∂ν) (hglb : IsGLB (Set.range f) fStar)
    (hμ₁ : 0 < μ₁) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hμ_sum : Summable (tailStepsize μ₁ p))
    (hη : 0 < η) (hLAT : L ^ 2 * (d : ℝ) * η ^ 2 * (T : ℝ) ≤ 1) (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let μ := tailStepsize μ₁ p
    let νStep := ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1))
    let P := Measure.infinitePi (fun _ : ℕ ↦ νStep)
    let x := zooSGDIterate (stochasticEstimatorP4 F μ p) η x₀
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
      Real.exp 1 * L * η *
          (L ^ 2 / 4 * (d : ℝ) ^ 3 * μ₁ ^ 2 +
            2 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) +
        2 * Real.exp 1 / (η * (T : ℝ)) * (f x₀ - fStar) := by
  intro μ νStep P x
  have hf_lip := hasLipschitzGrad_expectation_sgd hF hF_meas hFx hf_eq
  have hL : 0 ≤ L := hf_lip.nonneg
  have hlow_f : ∀ y, fStar ≤ f y := fun y ↦ hglb.1 ⟨y, rfl⟩
  have hgap : 0 ≤ fStar - ∫ ξ, fStarXi ξ ∂ν :=
    sub_nonneg.mpr (integral_le_of_isGLB hf_eq hlow hfStarXi hFx hglb)
  have hC : 0 ≤ L ^ 2 / 4 * (d : ℝ) ^ 3 * μ₁ ^ 2 +
      2 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν) := by positivity
  have hLAT' : L * ((d : ℝ) * L) * η ^ 2 * (T : ℝ) ≤ 1 := by
    have heq : L * ((d : ℝ) * L) * η ^ 2 * (T : ℝ) =
        L ^ 2 * (d : ℝ) * η ^ 2 * (T : ℝ) := by ring
    rwa [heq]
  have hconv := iid_sgd_expected_smoothness_converges_exp νStep hf_lip hlow_f
    (by positivity) hC hη (by simp) hLAT' hT
    (measurable_joint_stochasticEstimatorP4 hF hF_meas μ p)
    (fun y ↦ lemma_2_repaired_p4_sharp (fStar := fStar) hF hlow hfStarXi hF_meas hFx hf_eq
      hμ₁ hp hμ_sum y)
    x₀
  refine hconv.trans_eq ?_
  ring

/-- Repaired convergence corollary for `stochasticEstimatorP4`
using `zooVarianceConst4 L = 5 * L ^ 2 / 4`: under `L ^ 2 * d * η ^ 2 * T ≤ 1`,
`min_{t < T} 𝔼‖∇ f(x_t)‖^2` is bounded by
`e L η [ (5 L^2 / 4) d^3 μ₁^2 + 2 d L Δ ] + 2 e / (η T) * (f x₀ - fStar)`. -/
theorem cor_sgd_convergence_repaired_p4 {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L fStar μ₁ η : ℝ} {T : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStarXi : Ξ → ℝ} (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y) (hfStarXi : Integrable fStarXi ν)
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    (hFx : ∀ y, Integrable (fun ξ ↦ F ξ y) ν)
    (hf_eq : ∀ y, f y = ∫ ξ, F ξ y ∂ν) (hglb : IsGLB (Set.range f) fStar)
    (hμ₁ : 0 < μ₁) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hμ_sum : Summable (tailStepsize μ₁ p))
    (hη : 0 < η) (hLAT : L ^ 2 * (d : ℝ) * η ^ 2 * (T : ℝ) ≤ 1) (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let μ := tailStepsize μ₁ p
    let νStep := ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1))
    let P := Measure.infinitePi (fun _ : ℕ ↦ νStep)
    let x := zooSGDIterate (stochasticEstimatorP4 F μ p) η x₀
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
      Real.exp 1 * L * η *
          (zooVarianceConst4 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
            2 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) +
        2 * Real.exp 1 / (η * (T : ℝ)) * (f x₀ - fStar) := by
  have hsharp := cor_sgd_convergence_repaired_p4_sharp hF hlow hfStarXi hF_meas hFx hf_eq hglb
    hμ₁ hp hμ_sum hη hLAT hT x₀
  refine hsharp.trans ?_
  have hL : 0 ≤ L := by
    rcases isEmpty_or_nonempty Ξ with hΞ | hΞ
    · exact absurd (Measure.eq_zero_of_isEmpty ν) (IsProbabilityMeasure.ne_zero ν)
    · exact (hF hΞ.some).nonneg
  rw [zooVarianceConst4_apply]
  have h1 : L ^ 2 / 4 * (d : ℝ) ^ 3 * μ₁ ^ 2 ≤ 5 * L ^ 2 / 4 * (d : ℝ) ^ 3 * μ₁ ^ 2 := by
    have : 0 ≤ L ^ 2 * (d : ℝ) ^ 3 * μ₁ ^ 2 := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (add_le_add_right h1 (2 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)))
    (show 0 ≤ Real.exp 1 * L * η by positivity)
  linarith

/-- Repaired convergence corollary for `stochasticEstimatorP3`:
under `3 * L ^ 2 * d * η ^ 2 * T ≤ 1`, `min_{t < T} 𝔼‖∇ f(x_t)‖^2` is bounded by
`e L η [ (9 L^2 / 4) d^3 μ₁^2 + 6 d L Δ ] + 2 e / (η T) * (f x₀ - fStar)`. -/
theorem cor_sgd_convergence_repaired_p3 {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L fStar μ₁ η : ℝ} {T : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStarXi : Ξ → ℝ} (hFC2 : ∀ ξ, ContDiff ℝ 2 (F ξ))
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y) (hfStarXi : Integrable fStarXi ν)
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    (hFx : ∀ y, Integrable (fun ξ ↦ F ξ y) ν)
    (hf_eq : ∀ y, f y = ∫ ξ, F ξ y ∂ν) (hglb : IsGLB (Set.range f) fStar)
    (hμ₁ : 0 < μ₁) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hμ_sum : Summable (tailStepsize μ₁ p))
    (hη : 0 < η) (hLAT : 3 * L ^ 2 * (d : ℝ) * η ^ 2 * (T : ℝ) ≤ 1) (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let μ := tailStepsize μ₁ p
    let νStep := ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 2))
    let P := Measure.infinitePi (fun _ : ℕ ↦ νStep)
    let x := zooSGDIterate (stochasticEstimatorP3 F μ p) η x₀
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
      Real.exp 1 * L * η *
          (zooVarianceConst3 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
            6 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) +
        2 * Real.exp 1 / (η * (T : ℝ)) * (f x₀ - fStar) := by
  intro μ νStep P x
  have hf_lip := hasLipschitzGrad_expectation_sgd hF hF_meas hFx hf_eq
  have hL : 0 ≤ L := hf_lip.nonneg
  have hlow_f : ∀ y, fStar ≤ f y := fun y ↦ hglb.1 ⟨y, rfl⟩
  have hgap : 0 ≤ fStar - ∫ ξ, fStarXi ξ ∂ν :=
    sub_nonneg.mpr (integral_le_of_isGLB hf_eq hlow hfStarXi hFx hglb)
  have hC : 0 ≤ zooVarianceConst3 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
      6 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν) := by
    rw [zooVarianceConst3_apply]; positivity
  have hLAT' : L * (3 * (d : ℝ) * L) * η ^ 2 * (T : ℝ) ≤ 1 := by
    have heq : L * (3 * (d : ℝ) * L) * η ^ 2 * (T : ℝ) =
        3 * L ^ 2 * (d : ℝ) * η ^ 2 * (T : ℝ) := by ring
    rwa [heq]
  have hconv := iid_sgd_expected_smoothness_converges_exp νStep hf_lip hlow_f
    (by positivity) hC hη (by simp) hLAT' hT
    (measurable_joint_stochasticEstimatorP3 hF hF_meas μ p)
    (fun y ↦ lemma_2_repaired_p3 (fStar := fStar) hFC2 hF hlow hfStarXi hF_meas hFx hf_eq
      hμ₁ hp hμ_sum y)
    x₀
  refine hconv.trans_eq ?_
  ring

end RepairedConvergence

/-! ### 3. `O(d / ε^4)` Sample Complexity Guarantees -/

section SampleComplexity

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → ℝ} (hh : MemLp h 2 P) :
    (∫ ω, h ω ∂P) ^ 2 ≤ ∫ ω, (h ω) ^ 2 ∂P := by
  let m : ℝ := ∫ ω, h ω ∂P
  have h1 : Integrable h P := hh.integrable one_le_two
  have h2 : Integrable (fun ω ↦ (h ω) ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using hh.integrable_norm_pow two_ne_zero
  have hint_sub : Integrable (fun ω ↦ (h ω) ^ 2 - 2 * m * h ω) P := h2.sub (h1.const_mul (2 * m))
  have hexp : (fun ω ↦ (h ω - m) ^ 2) = fun ω ↦ ((h ω) ^ 2 - 2 * m * h ω) + m ^ 2 := by
    ext ω; ring
  have hnn : 0 ≤ ∫ ω, (h ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hexp, integral_add hint_sub (integrable_const _), integral_sub h2 (h1.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
  have hm_eq : ∫ ω, h ω ∂P = m := rfl
  rw [hm_eq] at hnn
  linarith

private lemma min_norm_le_eps_of_min_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} (hT : 0 < T) {x : ℕ → Ω → E}
    (hx_meas : ∀ t, Measurable (fun ω ↦ ‖x t ω‖))
    (hx_sq_int : ∀ t, Integrable (fun ω ↦ ‖x t ω‖ ^ 2) P)
    {ε : ℝ} (hε : 0 < ε)
    (hmin : (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖x t ω‖ ^ 2 ∂P) ≤ ε ^ 2) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖x t ω‖ ∂P) ≤ ε := by
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT)
  rcases Finset.exists_mem_eq_inf' hne (fun t ↦ ∫ ω, ‖x t ω‖ ^ 2 ∂P) with ⟨t₀, ht₀, hinf⟩
  have hinf_le : (Finset.range T).inf' hne (fun t ↦ ∫ ω, ‖x t ω‖ ∂P) ≤ ∫ ω, ‖x t₀ ω‖ ∂P :=
    Finset.inf'_le (fun t ↦ ∫ ω, ‖x t ω‖ ∂P) ht₀
  have hmem : MemLp (fun ω ↦ ‖x t₀ ω‖) 2 P :=
    (memLp_two_iff_integrable_sq_norm (hx_meas t₀).aestronglyMeasurable).mpr
      (by simpa [Real.norm_eq_abs, sq_abs] using hx_sq_int t₀)
  have hsq := sq_integral_le_integral_sq hmem
  have ht0_sq : ∫ ω, ‖x t₀ ω‖ ^ 2 ∂P ≤ ε ^ 2 := hinf.symm ▸ hmin
  have h_sq_le : (∫ ω, ‖x t₀ ω‖ ∂P) ^ 2 ≤ ε ^ 2 := hsq.trans ht0_sq
  have h_nonneg : 0 ≤ ∫ ω, ‖x t₀ ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  have h_le : ∫ ω, ‖x t₀ ω‖ ∂P ≤ ε := by nlinarith
  exact hinf_le.trans h_le

private lemma sqrt_div_le_of_mul_div_le {d T : ℕ} {M ε : ℝ} (hT : 0 < T)
    (hM : 0 ≤ M) (hε : 0 < ε) (hT_ge : M ^ 2 * (d : ℝ) / ε ^ 4 ≤ (T : ℝ)) :
    M * Real.sqrt ((d : ℝ) / (T : ℝ)) ≤ ε ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hmul : M ^ 2 * ((d : ℝ) / (T : ℝ)) ≤ ε ^ 4 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hT_pos).mpr (by
      have h1 := (div_le_iff₀ (pow_pos hε 4)).mp hT_ge
      nlinarith)
  have hsqrt : Real.sqrt (M ^ 2 * ((d : ℝ) / (T : ℝ))) ≤ Real.sqrt (ε ^ 4) :=
    Real.sqrt_le_sqrt hmul
  rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM,
    show ε ^ 4 = (ε ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg ε)] at hsqrt
  exact hsqrt

/-- Optimal `O(d / ε ^ 4)` sample complexity for `stochasticEstimatorP4`: for any `ε > 0`, `L > 0`,
and `μ₁ ≤ μ₀ / d`, choosing `η = 1 / (2 * L * √(d * T))` ensures
`min_{t < T} 𝔼‖∇ f(x_t)‖^2 ≤ ε ^ 2` and `min_{t < T} 𝔼‖∇ f(x_t)‖ ≤ ε` whenever
`T ≥ C_comp * d / ε ^ 4`, where `C_comp` depends only on `(L, μ₀, Δ, f x₀ - fStar)`. -/
theorem cor_sgd_sample_complexity_p4 {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L fStar μ₀ μ₁ ε : ℝ} {T : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStarXi : Ξ → ℝ} (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y) (hfStarXi : Integrable fStarXi ν)
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    (hFx : ∀ y, Integrable (fun ξ ↦ F ξ y) ν)
    (hf_eq : ∀ y, f y = ∫ ξ, F ξ y ∂ν) (hglb : IsGLB (Set.range f) fStar)
    (hL : 0 < L) (hε : 0 < ε) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμ₁_le : μ₁ ≤ μ₀ / (d : ℝ))
    {p : PMF ℕ+} (hp : IsPositivePMF p) (hμ_sum : Summable (tailStepsize μ₁ p))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hT_pos : 0 < T)
    (hT_ge :
      (Real.exp 1 *
          ((zooVarianceConst4 L * μ₀ ^ 2 + 2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) / 2 +
            4 * L * (f x₀ - fStar))) ^ 2 *
        (d : ℝ) / ε ^ 4 ≤ (T : ℝ)) :
    let μ := tailStepsize μ₁ p
    let η := 1 / (2 * L * Real.sqrt ((d : ℝ) * (T : ℝ)))
    let νStep := ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1))
    let P := Measure.infinitePi (fun _ : ℕ ↦ νStep)
    let x := zooSGDIterate (stochasticEstimatorP4 F μ p) η x₀
    0 < η ∧ L ^ 2 * (d : ℝ) * η ^ 2 * (T : ℝ) ≤ 1 ∧
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT_pos))
          (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤ ε ^ 2 ∧
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT_pos))
          (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ∂P) ≤ ε := by
  intro μ η νStep P x
  have hd_pos : 0 < d := NeZero.pos d
  have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hTR_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) * (T : ℝ)) := Real.sqrt_pos.mpr (mul_pos hdR_pos hTR_pos)
  have hη : 0 < η := by dsimp [η]; positivity
  have hLAT : L ^ 2 * (d : ℝ) * η ^ 2 * (T : ℝ) ≤ 1 := by
    dsimp [η]
    have hsq : (Real.sqrt ((d : ℝ) * (T : ℝ))) ^ 2 = (d : ℝ) * (T : ℝ) :=
      Real.sq_sqrt (mul_pos hdR_pos hTR_pos).le
    rw [one_div, inv_pow, mul_pow, mul_pow, hsq]
    have hcalc : L ^ 2 * (d : ℝ) * (2 ^ 2 * L ^ 2 * ((d : ℝ) * (T : ℝ)))⁻¹ * (T : ℝ) =
        1 / 4 := by
      field_simp [hL.ne', hdR_pos.ne', hTR_pos.ne']
      norm_num
    linarith
  have hconv := cor_sgd_convergence_repaired_p4 hF hlow hfStarXi hF_meas hFx hf_eq hglb
    hμ₁ hp hμ_sum hη hLAT hT_pos x₀
  have hgap : 0 ≤ fStar - ∫ ξ, fStarXi ξ ∂ν :=
    sub_nonneg.mpr (integral_le_of_isGLB hf_eq hlow hfStarXi hFx hglb)
  have hdelta : 0 ≤ f x₀ - fStar := sub_nonneg.mpr (hglb.1 ⟨x₀, rfl⟩)
  have hd3_μ : (d : ℝ) ^ 3 * μ₁ ^ 2 ≤ (d : ℝ) * μ₀ ^ 2 := by
    have hμ_sq : μ₁ ^ 2 ≤ (μ₀ / (d : ℝ)) ^ 2 := pow_le_pow_left₀ hμ₁.le hμ₁_le 2
    have hm := mul_le_mul_of_nonneg_left hμ_sq (pow_nonneg hdR_pos.le 3)
    have heq : (d : ℝ) ^ 3 * (μ₀ / (d : ℝ)) ^ 2 = (d : ℝ) * μ₀ ^ 2 := by
      field_simp [hdR_pos.ne']
    rwa [heq] at hm
  let K := zooVarianceConst4 L * μ₀ ^ 2 + 2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)
  have hK_nn : 0 ≤ K := by dsimp [K]; rw [zooVarianceConst4_apply]; positivity
  have hC_le : zooVarianceConst4 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
      2 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν) ≤ (d : ℝ) * K := by
    have hC_const_nn : 0 ≤ zooVarianceConst4 L := by rw [zooVarianceConst4_apply]; positivity
    have hm1 := mul_le_mul_of_nonneg_left hd3_μ hC_const_nn
    linarith [show zooVarianceConst4 L * ((d : ℝ) * μ₀ ^ 2) +
        2 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν) = (d : ℝ) * K by dsimp [K]; ring]
  have hterm1 : Real.exp 1 * L * η *
      (zooVarianceConst4 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
        2 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) ≤
      Real.exp 1 * (K / 2) * Real.sqrt ((d : ℝ) / (T : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hC_le (show 0 ≤ Real.exp 1 * L * η by positivity)
    have heq : Real.exp 1 * L * η * ((d : ℝ) * K) =
        Real.exp 1 * (K / 2) * Real.sqrt ((d : ℝ) / (T : ℝ)) := by
      dsimp [η]
      rw [Real.sqrt_div hdR_pos.le, Real.sqrt_mul hdR_pos.le]
      field_simp [hL.ne', hdR_pos.ne', hTR_pos.ne']
      ring_nf
      rw [Real.sq_sqrt hdR_pos.le]
      ring
    exact hm.trans_eq heq
  have hterm2 : 2 * Real.exp 1 / (η * (T : ℝ)) * (f x₀ - fStar) =
      Real.exp 1 * (4 * L * (f x₀ - fStar)) * Real.sqrt ((d : ℝ) / (T : ℝ)) := by
    dsimp [η]
    rw [Real.sqrt_div hdR_pos.le, Real.sqrt_mul hdR_pos.le]
    field_simp [hL.ne', hdR_pos.ne', hTR_pos.ne']
    ring_nf
    rw [Real.sq_sqrt hTR_pos.le]
    ring
  let M : ℝ := Real.exp 1 * (K / 2 + 4 * L * (f x₀ - fStar))
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hcomb : Real.exp 1 * L * η *
      (zooVarianceConst4 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
        2 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) +
      2 * Real.exp 1 / (η * (T : ℝ)) * (f x₀ - fStar) ≤
      M * Real.sqrt ((d : ℝ) / (T : ℝ)) := by
    have : Real.exp 1 * (K / 2) * Real.sqrt ((d : ℝ) / (T : ℝ)) +
        Real.exp 1 * (4 * L * (f x₀ - fStar)) * Real.sqrt ((d : ℝ) / (T : ℝ)) =
        M * Real.sqrt ((d : ℝ) / (T : ℝ)) := by dsimp [M]; ring
    linarith
  have hmin_sq : (Finset.range T).inf'
      (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT_pos))
      (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤ ε ^ 2 :=
    hconv.trans (hcomb.trans (sqrt_div_le_of_mul_div_le hT_pos hM_nn hε hT_ge))
  have hf_lip := hasLipschitzGrad_expectation_sgd hF hF_meas hFx hf_eq
  have hlow_f : ∀ y, fStar ≤ f y := fun y ↦ hglb.1 ⟨y, rfl⟩
  have hhes : ∀ y, Optimization.HasExpectedSmoothness νStep f fStar ((d : ℝ) * L) 0
      (zooVarianceConst4 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
        2 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) y (stochasticEstimatorP4 F μ p y) :=
    fun y ↦ lemma_2_repaired_p4 hF hlow hfStarXi hF_meas hFx hf_eq hμ₁ hp hμ_sum y
  rcases iid_sgd_moments_bundle hf_lip hlow_f
      (measurable_joint_stochasticEstimatorP4 hF hF_meas μ p) hhes x₀ (η := η) with
    ⟨_, hgrad_sq_int, _, _, _⟩
  have hmeas_grad_norm : ∀ t, Measurable (fun ω ↦ ‖∇ f (x t ω)‖) := fun t ↦
    (hf_lip.continuous_grad.measurable.comp
      ((measurable_zooSGDPrefix (measurable_joint_stochasticEstimatorP4 hF hF_meas μ p) η x₀ t).comp
        (measurable_restrictFin t))).norm
  have hmin_norm : (Finset.range T).inf'
      (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT_pos))
      (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ∂P) ≤ ε :=
    min_norm_le_eps_of_min_norm_sq_le hT_pos hmeas_grad_norm hgrad_sq_int hε hmin_sq
  exact ⟨hη, hLAT, hmin_sq, hmin_norm⟩

/-- Optimal `O(d / ε ^ 4)` sample complexity for `stochasticEstimatorP3`: for any `ε > 0`, `L > 0`,
and `μ₁ ≤ μ₀ / d`, choosing `η = 1 / (2 * L * √(d * T))` ensures
`min_{t < T} 𝔼‖∇ f(x_t)‖^2 ≤ ε ^ 2` and `min_{t < T} 𝔼‖∇ f(x_t)‖ ≤ ε` whenever
`T ≥ C_comp * d / ε ^ 4`, where `C_comp` depends only on `(L, μ₀, Δ, f x₀ - fStar)`. -/
theorem cor_sgd_sample_complexity_p3 {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L fStar μ₀ μ₁ ε : ℝ} {T : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStarXi : Ξ → ℝ} (hFC2 : ∀ ξ, ContDiff ℝ 2 (F ξ))
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y) (hfStarXi : Integrable fStarXi ν)
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    (hFx : ∀ y, Integrable (fun ξ ↦ F ξ y) ν)
    (hf_eq : ∀ y, f y = ∫ ξ, F ξ y ∂ν) (hglb : IsGLB (Set.range f) fStar)
    (hL : 0 < L) (hε : 0 < ε) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμ₁_le : μ₁ ≤ μ₀ / (d : ℝ))
    {p : PMF ℕ+} (hp : IsPositivePMF p) (hμ_sum : Summable (tailStepsize μ₁ p))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hT_pos : 0 < T)
    (hT_ge :
      (Real.exp 1 *
          ((zooVarianceConst3 L * μ₀ ^ 2 + 6 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) / 2 +
            4 * L * (f x₀ - fStar))) ^ 2 *
        (d : ℝ) / ε ^ 4 ≤ (T : ℝ)) :
    let μ := tailStepsize μ₁ p
    let η := 1 / (2 * L * Real.sqrt ((d : ℝ) * (T : ℝ)))
    let νStep := ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 2))
    let P := Measure.infinitePi (fun _ : ℕ ↦ νStep)
    let x := zooSGDIterate (stochasticEstimatorP3 F μ p) η x₀
    0 < η ∧ 3 * L ^ 2 * (d : ℝ) * η ^ 2 * (T : ℝ) ≤ 1 ∧
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT_pos))
          (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤ ε ^ 2 ∧
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT_pos))
          (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ∂P) ≤ ε := by
  intro μ η νStep P x
  have hd_pos : 0 < d := NeZero.pos d
  have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hTR_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) * (T : ℝ)) := Real.sqrt_pos.mpr (mul_pos hdR_pos hTR_pos)
  have hη : 0 < η := by dsimp [η]; positivity
  have hLAT : 3 * L ^ 2 * (d : ℝ) * η ^ 2 * (T : ℝ) ≤ 1 := by
    dsimp [η]
    have hsq : (Real.sqrt ((d : ℝ) * (T : ℝ))) ^ 2 = (d : ℝ) * (T : ℝ) :=
      Real.sq_sqrt (mul_pos hdR_pos hTR_pos).le
    rw [one_div, inv_pow, mul_pow, mul_pow, hsq]
    have hcalc : 3 * L ^ 2 * (d : ℝ) * (2 ^ 2 * L ^ 2 * ((d : ℝ) * (T : ℝ)))⁻¹ * (T : ℝ) =
        3 / 4 := by
      field_simp [hL.ne', hdR_pos.ne', hTR_pos.ne']
      norm_num
    linarith
  have hconv := cor_sgd_convergence_repaired_p3 hFC2 hF hlow hfStarXi hF_meas hFx hf_eq hglb
    hμ₁ hp hμ_sum hη hLAT hT_pos x₀
  have hgap : 0 ≤ fStar - ∫ ξ, fStarXi ξ ∂ν :=
    sub_nonneg.mpr (integral_le_of_isGLB hf_eq hlow hfStarXi hFx hglb)
  have hdelta : 0 ≤ f x₀ - fStar := sub_nonneg.mpr (hglb.1 ⟨x₀, rfl⟩)
  have hd3_μ : (d : ℝ) ^ 3 * μ₁ ^ 2 ≤ (d : ℝ) * μ₀ ^ 2 := by
    have hμ_sq : μ₁ ^ 2 ≤ (μ₀ / (d : ℝ)) ^ 2 := pow_le_pow_left₀ hμ₁.le hμ₁_le 2
    have hm := mul_le_mul_of_nonneg_left hμ_sq (pow_nonneg hdR_pos.le 3)
    have heq : (d : ℝ) ^ 3 * (μ₀ / (d : ℝ)) ^ 2 = (d : ℝ) * μ₀ ^ 2 := by
      field_simp [hdR_pos.ne']
    rwa [heq] at hm
  let K := zooVarianceConst3 L * μ₀ ^ 2 + 6 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)
  have hK_nn : 0 ≤ K := by dsimp [K]; rw [zooVarianceConst3_apply]; positivity
  have hC_le : zooVarianceConst3 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
      6 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν) ≤ (d : ℝ) * K := by
    have hC_const_nn : 0 ≤ zooVarianceConst3 L := by rw [zooVarianceConst3_apply]; positivity
    have hm1 := mul_le_mul_of_nonneg_left hd3_μ hC_const_nn
    linarith [show zooVarianceConst3 L * ((d : ℝ) * μ₀ ^ 2) +
        6 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν) = (d : ℝ) * K by dsimp [K]; ring]
  have hterm1 : Real.exp 1 * L * η *
      (zooVarianceConst3 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
        6 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) ≤
      Real.exp 1 * (K / 2) * Real.sqrt ((d : ℝ) / (T : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hC_le (show 0 ≤ Real.exp 1 * L * η by positivity)
    have heq : Real.exp 1 * L * η * ((d : ℝ) * K) =
        Real.exp 1 * (K / 2) * Real.sqrt ((d : ℝ) / (T : ℝ)) := by
      dsimp [η]
      rw [Real.sqrt_div hdR_pos.le, Real.sqrt_mul hdR_pos.le]
      field_simp [hL.ne', hdR_pos.ne', hTR_pos.ne']
      ring_nf
      rw [Real.sq_sqrt hdR_pos.le]
      ring
    exact hm.trans_eq heq
  have hterm2 : 2 * Real.exp 1 / (η * (T : ℝ)) * (f x₀ - fStar) =
      Real.exp 1 * (4 * L * (f x₀ - fStar)) * Real.sqrt ((d : ℝ) / (T : ℝ)) := by
    dsimp [η]
    rw [Real.sqrt_div hdR_pos.le, Real.sqrt_mul hdR_pos.le]
    field_simp [hL.ne', hdR_pos.ne', hTR_pos.ne']
    ring_nf
    rw [Real.sq_sqrt hTR_pos.le]
    ring
  let M : ℝ := Real.exp 1 * (K / 2 + 4 * L * (f x₀ - fStar))
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hcomb : Real.exp 1 * L * η *
      (zooVarianceConst3 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
        6 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) +
      2 * Real.exp 1 / (η * (T : ℝ)) * (f x₀ - fStar) ≤
      M * Real.sqrt ((d : ℝ) / (T : ℝ)) := by
    have : Real.exp 1 * (K / 2) * Real.sqrt ((d : ℝ) / (T : ℝ)) +
        Real.exp 1 * (4 * L * (f x₀ - fStar)) * Real.sqrt ((d : ℝ) / (T : ℝ)) =
        M * Real.sqrt ((d : ℝ) / (T : ℝ)) := by dsimp [M]; ring
    linarith
  have hmin_sq : (Finset.range T).inf'
      (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT_pos))
      (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤ ε ^ 2 :=
    hconv.trans (hcomb.trans (sqrt_div_le_of_mul_div_le hT_pos hM_nn hε hT_ge))
  have hf_lip := hasLipschitzGrad_expectation_sgd hF hF_meas hFx hf_eq
  have hlow_f : ∀ y, fStar ≤ f y := fun y ↦ hglb.1 ⟨y, rfl⟩
  have hhes : ∀ y, Optimization.HasExpectedSmoothness νStep f fStar (3 * (d : ℝ) * L) 0
      (zooVarianceConst3 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
        6 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) y (stochasticEstimatorP3 F μ p y) :=
    fun y ↦ lemma_2_repaired_p3 hFC2 hF hlow hfStarXi hF_meas hFx hf_eq hμ₁ hp hμ_sum y
  rcases iid_sgd_moments_bundle hf_lip hlow_f
      (measurable_joint_stochasticEstimatorP3 hF hF_meas μ p) hhes x₀ (η := η) with
    ⟨_, hgrad_sq_int, _, _, _⟩
  have hmeas_grad_norm : ∀ t, Measurable (fun ω ↦ ‖∇ f (x t ω)‖) := fun t ↦
    (hf_lip.continuous_grad.measurable.comp
      ((measurable_zooSGDPrefix (measurable_joint_stochasticEstimatorP3 hF hF_meas μ p) η x₀ t).comp
        (measurable_restrictFin t))).norm
  have hmin_norm : (Finset.range T).inf'
      (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT_pos))
      (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ∂P) ≤ ε :=
    min_norm_le_eps_of_min_norm_sq_le hT_pos hmeas_grad_norm hgrad_sq_int hε hmin_sq
  exact ⟨hη, hLAT, hmin_sq, hmin_norm⟩

end SampleComplexity

end Papers.arxiv_2510_19953
