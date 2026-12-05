module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Carrizo Vergara, Marc Kéry, Trevor
   Hefley, "The evolving categories multinomial distribution: introduction with applications to
   movement ecology and vote transfer", arXiv:2505.20151 (v1), https://arxiv.org/abs/2505.20151v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20151.SteadyStateOU
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# 2D Brownian Motion, Non-Steady-State OU, and Behavioral Trajectory Mixtures (Section 5.1.2)

This module formalizes the exploratory Brownian, sedentary non-steady-state Ornstein–Uhlenbeck,
and mixed-behavior 2D movement models of Sections 5.1.1–5.1.2 (`Sec:SimuStudyOU`, `Sec:AppChickens`,
`Eq:XMixtureOUBrown`, `Eq:OneTimeMarginalMixture`, `Eq:TwoTimesMarginalMixture`) of
`arXiv:2505.20151v1` on canonical `PaperLib` Wiener and Ornstein–Uhlenbeck carriers:

1. **Planar exploratory Brownian motion (`brownian2DProcess`, `brownian2DLaw`)**: initial condition
   `X_B(t₀) = x₀`, continuity, measurability, coordinate independence, 2D Gaussianity, exact 1D
   marginals `N(x₀_j, σ^2 (t - t₀))`, constant mean `x₀`, covariance
   `δ_{j,k} σ^2 min(t - t₀, s - t₀)`, and instantaneous speed limit
   `Eq:OUQuadraticvariationSigma`.
2. **Planar non-steady-state Ornstein–Uhlenbeck process (`nonSteadyOU2DProcess`,
   `nonSteadyOU2DLaw`)**: initial condition `X_O(t₀) = x₀`, pathwise Langevin integral SDE around
   attractor `z`, Gaussianity, exact 1D marginals, exponential convergence of mean to `z` and
   variance to `τ^2`, exact covariance, and instantaneous speed limit
   `Eq:OUQuadraticvariationSigma`.
3. **Behavioral mixture process (`chickenMixtureProcess`)**: two-regime mixture on
   `Bool × wiener2DSpace` with probability `α` of Brownian exploration and `1 - α` of sedentary
   non-steady-state OU around `x₀`, exact law equality with `trajectoryMixtureMeasure`, one-time
   and two-time marginal decompositions, and ECM survey-count wiring.

## Main declarations

* `Papers.arxiv_2505_20151.wiener2DSpace`, `Papers.arxiv_2505_20151.wiener2DMeasure`,
  `Papers.arxiv_2505_20151.brownian2DProcess`, `Papers.arxiv_2505_20151.brownian2DLaw`,
  `Papers.arxiv_2505_20151.isGaussianProcess_brownian2DProcess`,
  `Papers.arxiv_2505_20151.hasLaw_brownian2DProcess_eval`,
  `Papers.arxiv_2505_20151.covariance_brownian2DProcess`,
  `Papers.arxiv_2505_20151.tendsto_brownian2DProcess_cov_increment_div`,
  `Papers.arxiv_2505_20151.tendsto_brownian2DProcess_var_increment_div`.
* `Papers.arxiv_2505_20151.nonSteadyOU2DProcess`, `Papers.arxiv_2505_20151.nonSteadyOU2DLaw`,
  `Papers.arxiv_2505_20151.isGaussianProcess_nonSteadyOU2DProcess`,
  `Papers.arxiv_2505_20151.hasLaw_nonSteadyOU2DProcess_eval`,
  `Papers.arxiv_2505_20151.covariance_nonSteadyOU2DProcess`,
  `Papers.arxiv_2505_20151.tendsto_nonSteadyOU2DProcess_cov_increment_div`,
  `Papers.arxiv_2505_20151.tendsto_nonSteadyOU2DProcess_var_increment_div`,
  `Papers.arxiv_2505_20151.tendsto_integral_nonSteadyOU2DProcess`,
  `Papers.arxiv_2505_20151.tendsto_variance_nonSteadyOU2DProcess`.
* `Papers.arxiv_2505_20151.bernBoolMeasure`,
  `Papers.arxiv_2505_20151.chickenMixtureProcess`,
  `Papers.arxiv_2505_20151.hasLaw_chickenMixtureProcess`,
  `Papers.arxiv_2505_20151.oneTimeProb_chickenMixture`,
  `Papers.arxiv_2505_20151.twoTimeProb_chickenMixture`,
  `Papers.arxiv_2505_20151.hasLaw_surveyArrangement_chickenMixture`.

## Source correspondence

* `arXiv:2505.20151v1`, Sections 5.1.1 and 5.1.2 (`Sec:SimuStudyOU`,
  `Eq:OUQuadraticvariationSigma`, `Sec:AppChickens`, `Eq:XMixtureOUBrown`,
  `Eq:OneTimeMarginalMixture`, `Eq:TwoTimesMarginalMixture`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_20151

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Local Gaussian-Process and Pathwise Helpers -/

section Helpers

private lemma indepFun_prod_fst_snd_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ : Measure Ω₁) (ν : Measure Ω₂)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) (Prod.snd : Ω₁ × Ω₂ → Ω₂) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, (measurePreserving_fst (μ := μ) (ν := ν)).map_eq,
    (measurePreserving_snd (μ := μ) (ν := ν)).map_eq]
  simp

private lemma hasGaussianLaw_comp_mp {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'} {Y : Ω' → E}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    (hY : HasGaussianLaw Y ν) (hmp : MeasurePreserving f μ ν) :
    HasGaussianLaw (fun ω ↦ Y (f ω)) μ := by
  have hlaw : HasLaw Y (ν.map Y) ν := ⟨hY.aemeasurable, rfl⟩
  have hcomp : HasLaw (Y ∘ f) (ν.map Y) μ := hlaw.comp hmp.hasLaw
  refine ⟨hcomp.aemeasurable, ?_⟩
  rw [Function.comp_def] at hcomp
  rw [hcomp.map_eq]
  exact hY.isGaussian_map

private lemma isGaussianProcess_comp_mp {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'} {Y : ℝ → Ω' → ℝ}
    (hY : IsGaussianProcess Y ν) (hmp : MeasurePreserving f μ ν) :
    IsGaussianProcess (fun t ω ↦ Y t (f ω)) μ where
  hasGaussianLaw I :=
    hasGaussianLaw_comp_mp (Y := fun ω' ↦ I.restrict (fun t ↦ Y t ω')) (hY.hasGaussianLaw I) hmp

private lemma isGaussianProcess_fin2_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₁ Y₂ : ℝ → Ω → ℝ} (hY₁ : IsGaussianProcess Y₁ P) (hY₂ : IsGaussianProcess Y₂ P)
    (hInd : IndepFun (fun ω t ↦ Y₁ t ω) (fun ω t ↦ Y₂ t ω) P) :
    IsGaussianProcess (fun t ω ↦ ![Y₁ t ω, Y₂ t ω]) P where
  hasGaussianLaw I := by
    let projI : (ℝ → ℝ) → (I → ℝ) := fun f i ↦ f i.1
    have hprojI : Measurable projI := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hIndI : IndepFun (fun ω ↦ I.restrict (Y₁ · ω)) (fun ω ↦ I.restrict (Y₂ · ω)) P :=
      hInd.comp hprojI hprojI
    have h12 : HasGaussianLaw (fun ω ↦ (I.restrict (Y₁ · ω), I.restrict (Y₂ · ω))) P :=
      hIndI.hasGaussianLaw (hY₁.hasGaussianLaw I) (hY₂.hasGaussianLaw I)
    let L : (I → ℝ) × (I → ℝ) →L[ℝ] (I → Fin 2 → ℝ) :=
      { toFun p i := ![p.1 i, p.2 i]
        map_add' x y := by ext i j; fin_cases j <;> simp
        map_smul' c x := by ext i j; fin_cases j <;> simp
        cont := continuous_pi fun i ↦ continuous_pi fun j ↦ by fin_cases j <;> fun_prop }
    exact (h12.map L).congr (.of_forall fun ω ↦ by ext i j; fin_cases j <;> rfl)

private lemma isGaussianProcess_fin2_add_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (z : Fin 2 → ℝ) {Y₁ Y₂ : ℝ → Ω → ℝ}
    (hY₁ : IsGaussianProcess Y₁ P) (hY₂ : IsGaussianProcess Y₂ P)
    (hInd : IndepFun (fun ω t ↦ Y₁ t ω) (fun ω t ↦ Y₂ t ω) P) :
    IsGaussianProcess (fun t ω ↦ ![z 0 + Y₁ t ω, z 1 + Y₂ t ω]) P where
  hasGaussianLaw I := by
    have h0 := (isGaussianProcess_fin2_of_indep hY₁ hY₂ hInd).hasGaussianLaw I
    let c₀ : I → Fin 2 → ℝ := fun _ ↦ z
    have hshift : (fun ω ↦ I.restrict (fun t ↦ ![z 0 + Y₁ t ω, z 1 + Y₂ t ω])) =
        (fun v ↦ c₀ + v) ∘ (fun ω ↦ I.restrict (fun t ↦ ![Y₁ t ω, Y₂ t ω])) := by
      ext ω i j; fin_cases j <;> simp [c₀, Finset.restrict_def]
    have hadd_m : Measurable (fun v : I → Fin 2 → ℝ ↦ c₀ + v) := measurable_const_add c₀
    refine ⟨AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ ?_, ?_⟩
    · fin_cases j
      · exact aemeasurable_const.add (hY₁.aemeasurable i.1)
      · exact aemeasurable_const.add (hY₂.aemeasurable i.1)
    · change IsGaussian (P.map fun ω ↦ I.restrict (fun t ↦ ![z 0 + Y₁ t ω, z 1 + Y₂ t ω]))
      rw [hshift, ← AEMeasurable.map_map_of_aemeasurable hadd_m.aemeasurable h0.aemeasurable]
      have := h0.isGaussian_map
      infer_instance

private lemma variance_increment_eq_mp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    Var[fun ω ↦ U ω - V ω; P] = cov[U, U; P] - 2 * cov[U, V; P] + cov[V, V; P] := by
  change Var[U - V; P] = _
  rw [← covariance_self (hU.sub hV).aemeasurable,
    covariance_sub_left hU hV (hU.sub hV), covariance_sub_right hU hU hV,
    covariance_sub_right hV hU hV, covariance_comm V U]
  ring

private noncomputable def mulWienerPathMP (σ : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    C(ℝ≥0, ℝ) :=
  ⟨fun u ↦ σ * gluedWienerProcess u ω, continuous_const.mul (continuous_gluedWienerProcess ω)⟩

private lemma measurable_mulWienerPathMP (σ : ℝ) : Measurable (mulWienerPathMP σ) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]; intro u _
  exact measurable_const.mul (measurable_gluedWienerProcess u)

private lemma ouPathwise_glued_eq_duhamel_mp (γ μ σ x₀ : ℝ) (u : ℝ≥0)
    (w : ℕ → C(unitInterval, ℝ)) :
    ornsteinUhlenbeckPathwise γ μ σ x₀ gluedWienerProcess u w =
      μ + ouDuhamelMap γ (x₀ - μ, mulWienerPathMP σ w) u := by
  have h1 := ouDuhamelMap_smul_eq_ornsteinUhlenbeckPathwise γ σ (x₀ - μ)
    (continuous_gluedWienerProcess w) (gluedWienerProcess_zero w) u
  change _ = μ + ouDuhamelMap γ (x₀ - μ, ⟨fun s ↦ σ * gluedWienerProcess s w,
    continuous_const.mul (continuous_gluedWienerProcess w)⟩) u
  rw [h1, ornsteinUhlenbeckPathwise_apply, ornsteinUhlenbeckPathwise_apply, gluedWienerProcess_zero]
  simp only [sub_zero, zero_add]
  ring

private lemma measurable_ouPathwise_glued_mp (γ μ σ x₀ : ℝ) (u : ℝ≥0) :
    Measurable fun w : ℕ → C(unitInterval, ℝ) ↦
      ornsteinUhlenbeckPathwise γ μ σ x₀ gluedWienerProcess u w := by
  simp_rw [ouPathwise_glued_eq_duhamel_mp]
  exact measurable_const.add ((ContinuousMap.measurable_eval u).comp
    ((continuous_ouDuhamelMap γ).measurable.comp
      (measurable_const.prodMk (measurable_mulWienerPathMP σ))))

end Helpers

/-! ### 2. 2D Exploratory Brownian Motion -/

/-- Canonical product sample space for two independent 1D glued Brownian motions driving a planar
movement process. -/
abbrev wiener2DSpace : Type := (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))

/-- Canonical probability measure `stdWienerInfinitePi.prod stdWienerInfinitePi` on
`wiener2DSpace`. -/
def wiener2DMeasure : Measure wiener2DSpace :=
  stdWienerInfinitePi.prod stdWienerInfinitePi

/-- `wiener2DMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_wiener2DMeasure : IsProbabilityMeasure wiener2DMeasure := by
  rw [wiener2DMeasure]; infer_instance

/-- Canonical 2D exploratory Brownian motion starting at `x₀ : Fin 2 → ℝ` at release time `t₀`
with speed `σ`. -/
def brownian2DProcess (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) (ω : wiener2DSpace) (t : ℝ) :
    Fin 2 → ℝ :=
  ![x₀ 0 + σ * gluedWienerProcess (t - t₀).toNNReal ω.1,
    x₀ 1 + σ * gluedWienerProcess (t - t₀).toNNReal ω.2]

/-- Defining equation for `brownian2DProcess`. -/
theorem brownian2DProcess_def (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) (ω : wiener2DSpace) (t : ℝ) :
    brownian2DProcess t₀ x₀ σ ω t =
      ![x₀ 0 + σ * gluedWienerProcess (t - t₀).toNNReal ω.1,
        x₀ 1 + σ * gluedWienerProcess (t - t₀).toNNReal ω.2] := (rfl)

/-- Initial condition `X_B(t) = x₀` for `t ≤ t₀` (and at `t = t₀`). -/
@[simp]
theorem brownian2DProcess_init (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) (ω : wiener2DSpace)
    {t : ℝ} (ht : t ≤ t₀) :
    brownian2DProcess t₀ x₀ σ ω t = x₀ := by
  have h0 : (t - t₀).toNNReal = 0 := Real.toNNReal_of_nonpos (sub_nonpos.mpr ht)
  ext j; fin_cases j <;> simp [brownian2DProcess_def, h0]

/-- Trajectory pushforward law of `brownian2DProcess t₀ x₀ σ` on `ℝ → Fin 2 → ℝ`. -/
def brownian2DLaw (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) : Measure (ℝ → Fin 2 → ℝ) :=
  wiener2DMeasure.map (brownian2DProcess t₀ x₀ σ)

/-- Sample-path continuity of `brownian2DProcess t₀ x₀ σ ω` in `t : ℝ`. -/
@[fun_prop]
theorem continuous_brownian2DProcess (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) (ω : wiener2DSpace) :
    Continuous (brownian2DProcess t₀ x₀ σ ω) := by
  rw [continuous_pi_iff]; intro j
  have ht : Continuous fun t : ℝ ↦ (t - t₀).toNNReal :=
    continuous_real_toNNReal.comp (continuous_id.sub continuous_const)
  fin_cases j
  · exact continuous_const.add
      (continuous_const.mul ((continuous_gluedWienerProcess ω.1).comp ht))
  · exact continuous_const.add
      (continuous_const.mul ((continuous_gluedWienerProcess ω.2).comp ht))

/-- Borel measurability of `brownian2DProcess t₀ x₀ σ` into `ℝ → Fin 2 → ℝ`. -/
@[fun_prop]
theorem measurable_brownian2DProcess (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) :
    Measurable (brownian2DProcess t₀ x₀ σ) := by
  apply measurable_pi_iff.mpr; intro t
  apply measurable_pi_iff.mpr; intro j
  fin_cases j
  · exact measurable_const.add
      (measurable_const.mul ((measurable_gluedWienerProcess _).comp measurable_fst))
  · exact measurable_const.add
      (measurable_const.mul ((measurable_gluedWienerProcess _).comp measurable_snd))

/-- `brownian2DLaw t₀ x₀ σ` is a probability measure. -/
instance instIsProbabilityMeasure_brownian2DLaw (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) :
    IsProbabilityMeasure (brownian2DLaw t₀ x₀ σ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_brownian2DProcess t₀ x₀ σ).aemeasurable).mpr inferInstance

/-- Independence of the two coordinate trajectory processes of `brownian2DProcess`. -/
theorem indepFun_brownian2DProcess_coords (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) :
    IndepFun (fun ω t ↦ brownian2DProcess t₀ x₀ σ ω t 0)
      (fun ω t ↦ brownian2DProcess t₀ x₀ σ ω t 1) wiener2DMeasure := by
  have hind := indepFun_prod_fst_snd_mp stdWienerInfinitePi stdWienerInfinitePi
  let ψ (c : ℝ) : (ℕ → C(unitInterval, ℝ)) → (ℝ → ℝ) :=
    fun w t ↦ c + σ * gluedWienerProcess (t - t₀).toNNReal w
  have hψ (c : ℝ) : Measurable (ψ c) :=
    measurable_pi_iff.mpr fun t ↦ measurable_const.add
      (measurable_const.mul (measurable_gluedWienerProcess _))
  exact hind.comp (hψ (x₀ 0)) (hψ (x₀ 1))

/-- `brownian2DProcess t₀ x₀ σ` is a 2D Gaussian process under `wiener2DMeasure`. -/
theorem isGaussianProcess_brownian2DProcess (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) :
    IsGaussianProcess (fun t ω ↦ brownian2DProcess t₀ x₀ σ ω t) wiener2DMeasure := by
  have hgp_raw : IsGaussianProcess gluedWienerProcess stdWienerInfinitePi := by
    rw [stdWienerInfinitePi_def]
    exact (isWienerMeasure_wienerMeasure 1).isGaussianProcess_gluedWienerProcess
  have hgp_base := (hgp_raw.comp_right (fun t : ℝ ↦ (t - t₀).toNNReal)).smul (fun _ ↦ σ)
  have hmp₁ : MeasurePreserving (Prod.fst : wiener2DSpace → _) wiener2DMeasure
      stdWienerInfinitePi := measurePreserving_fst
  have hmp₂ : MeasurePreserving (Prod.snd : wiener2DSpace → _) wiener2DMeasure
      stdWienerInfinitePi := measurePreserving_snd
  have hY₁ : IsGaussianProcess (fun (t : ℝ) (ω : wiener2DSpace) ↦
      σ * gluedWienerProcess (t - t₀).toNNReal ω.1) wiener2DMeasure :=
    isGaussianProcess_comp_mp hgp_base hmp₁
  have hY₂ : IsGaussianProcess (fun (t : ℝ) (ω : wiener2DSpace) ↦
      σ * gluedWienerProcess (t - t₀).toNNReal ω.2) wiener2DMeasure :=
    isGaussianProcess_comp_mp hgp_base hmp₂
  have hInd : IndepFun (fun ω (t : ℝ) ↦ σ * gluedWienerProcess (t - t₀).toNNReal ω.1)
      (fun ω (t : ℝ) ↦ σ * gluedWienerProcess (t - t₀).toNNReal ω.2) wiener2DMeasure := by
    have hψ : Measurable fun (w : ℕ → C(unitInterval, ℝ)) (t : ℝ) ↦
        σ * gluedWienerProcess (t - t₀).toNNReal w :=
      measurable_pi_iff.mpr fun t ↦ measurable_const.mul (measurable_gluedWienerProcess _)
    exact (indepFun_prod_fst_snd_mp stdWienerInfinitePi stdWienerInfinitePi).comp hψ hψ
  exact isGaussianProcess_fin2_add_of_indep x₀ hY₁ hY₂ hInd

/-- Exact 1D Gaussian marginal law `X_B,j(t) ~ N(x₀_j, σ^2 (t - t₀))` of `brownian2DProcess`
for `t ≥ t₀`. -/
theorem hasLaw_brownian2DProcess_eval (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) {t : ℝ} (ht : t₀ ≤ t)
    (j : Fin 2) :
    HasLaw (fun ω ↦ brownian2DProcess t₀ x₀ σ ω t j)
      (gaussianReal (x₀ j) (Real.toNNReal (σ ^ 2 * (t - t₀)))) wiener2DMeasure := by
  let u := (t - t₀).toNNReal
  have hvar : NNReal.mk (σ ^ 2) (sq_nonneg σ) * u = Real.toNNReal (σ ^ 2 * (t - t₀)) := by
    ext; simp [u, Real.coe_toNNReal _ (sub_nonneg.mpr ht),
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr ht))]
  have hmp₁ : MeasurePreserving (Prod.fst : wiener2DSpace → _) wiener2DMeasure
      stdWienerInfinitePi := measurePreserving_fst
  have hmp₂ : MeasurePreserving (Prod.snd : wiener2DSpace → _) wiener2DMeasure
      stdWienerInfinitePi := measurePreserving_snd
  have hB_fst : HasLaw (fun ω : wiener2DSpace ↦ gluedWienerProcess u ω.1) (gaussianReal 0 u)
      wiener2DMeasure :=
    (isBrownianReal_gluedWienerProcess.hasLaw_eval u).comp hmp₁.hasLaw
  have hB_snd : HasLaw (fun ω : wiener2DSpace ↦ gluedWienerProcess u ω.2) (gaussianReal 0 u)
      wiener2DMeasure :=
    (isBrownianReal_gluedWienerProcess.hasLaw_eval u).comp hmp₂.hasLaw
  fin_cases j
  · have h := gaussianReal_const_add (gaussianReal_const_mul hB_fst σ) (x₀ 0)
    simpa [brownian2DProcess_def, u, hvar, mul_zero, add_zero] using h
  · have h := gaussianReal_const_add (gaussianReal_const_mul hB_snd σ) (x₀ 1)
    simpa [brownian2DProcess_def, u, hvar, mul_zero, add_zero] using h

/-- Constant expectation `E[X_B,j(t)] = x₀_j` of `brownian2DProcess`. -/
theorem integral_brownian2DProcess (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) (t : ℝ) (j : Fin 2) :
    ∫ ω, brownian2DProcess t₀ x₀ σ ω t j ∂wiener2DMeasure = x₀ j := by
  rcases le_total t₀ t with ht | ht
  · rw [(hasLaw_brownian2DProcess_eval t₀ x₀ σ ht j).integral_eq, integral_id_gaussianReal]
  · simp_rw [brownian2DProcess_init t₀ x₀ σ _ ht, integral_const, probReal_univ, one_smul]

/-- Exact covariance structure of `brownian2DProcess` for `t, s ≥ t₀`:
`Cov(X_B,j(t), X_B,k(s)) = δ_{j, k} * σ ^ 2 * min (t - t₀) (s - t₀)`. -/
theorem covariance_brownian2DProcess (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) {t s : ℝ}
    (ht : t₀ ≤ t) (hs : t₀ ≤ s) (j k : Fin 2) :
    cov[fun ω ↦ brownian2DProcess t₀ x₀ σ ω t j,
        fun ω ↦ brownian2DProcess t₀ x₀ σ ω s k; wiener2DMeasure] =
      if j = k then σ ^ 2 * min (t - t₀) (s - t₀) else 0 := by
  let ut := (t - t₀).toNNReal
  let us := (s - t₀).toNNReal
  have hut : (ut : ℝ) = t - t₀ := Real.coe_toNNReal _ (sub_nonneg.mpr ht)
  have hus : (us : ℝ) = s - t₀ := Real.coe_toNNReal _ (sub_nonneg.mpr hs)
  have hmp₁ : MeasurePreserving (Prod.fst : wiener2DSpace → _) wiener2DMeasure
      stdWienerInfinitePi := measurePreserving_fst
  have hmp₂ : MeasurePreserving (Prod.snd : wiener2DSpace → _) wiener2DMeasure
      stdWienerInfinitePi := measurePreserving_snd
  have hB_fst (r : ℝ) : Integrable (fun ω : wiener2DSpace ↦
      σ * gluedWienerProcess (r - t₀).toNNReal ω.1) wiener2DMeasure :=
    (gaussianReal_const_mul ((isBrownianReal_gluedWienerProcess.hasLaw_eval
      (r - t₀).toNNReal).comp hmp₁.hasLaw) σ).hasGaussianLaw.integrable
  have hB_snd (r : ℝ) : Integrable (fun ω : wiener2DSpace ↦
      σ * gluedWienerProcess (r - t₀).toNNReal ω.2) wiener2DMeasure :=
    (gaussianReal_const_mul ((isBrownianReal_gluedWienerProcess.hasLaw_eval
      (r - t₀).toNNReal).comp hmp₂.hasLaw) σ).hasGaussianLaw.integrable
  have hmem (r : ℝ) (c : Fin 2) :
      MemLp (fun ω ↦ brownian2DProcess t₀ x₀ σ ω r c) 2 wiener2DMeasure :=
    (((isGaussianProcess_brownian2DProcess t₀ x₀ σ).hasGaussianLaw_eval r).map
      (.proj c)).memLp_two
  have hmin : ((min ut us : ℝ≥0) : ℝ) = min (ut : ℝ) (us : ℝ) := by
    rcases le_total ut us with h | h <;> simp [h]
  fin_cases j <;> fin_cases k
  · change cov[fun ω ↦ x₀ 0 + σ * gluedWienerProcess ut ω.1,
        fun ω ↦ x₀ 0 + σ * gluedWienerProcess us ω.1; wiener2DMeasure] =
      σ ^ 2 * min (t - t₀) (s - t₀)
    have hcov1 : cov[fun ω : wiener2DSpace ↦ gluedWienerProcess ut ω.1,
        fun ω : wiener2DSpace ↦ gluedWienerProcess us ω.1; wiener2DMeasure] =
        cov[gluedWienerProcess ut, gluedWienerProcess us; stdWienerInfinitePi] := by
      rw [← hmp₁.map_eq, covariance_map (measurable_gluedWienerProcess _).aestronglyMeasurable
        (measurable_gluedWienerProcess _).aestronglyMeasurable hmp₁.measurable.aemeasurable]
      rfl
    rw [covariance_const_add_left (hB_fst t), covariance_const_add_right (hB_fst s),
      covariance_const_mul_left, covariance_const_mul_right, hcov1,
      isBrownianReal_gluedWienerProcess.covariance_eval ut us, hmin, hut, hus]
    ring
  · change cov[fun ω ↦ brownian2DProcess t₀ x₀ σ ω t 0,
        fun ω ↦ brownian2DProcess t₀ x₀ σ ω s 1; wiener2DMeasure] = 0
    exact ((indepFun_brownian2DProcess_coords t₀ x₀ σ).comp
      (measurable_pi_apply t) (measurable_pi_apply s)).covariance_eq_zero
      (hmem t 0) (hmem s 1)
  · change cov[fun ω ↦ brownian2DProcess t₀ x₀ σ ω t 1,
        fun ω ↦ brownian2DProcess t₀ x₀ σ ω s 0; wiener2DMeasure] = 0
    exact ((indepFun_brownian2DProcess_coords t₀ x₀ σ).symm.comp
      (measurable_pi_apply t) (measurable_pi_apply s)).covariance_eq_zero
      (hmem t 1) (hmem s 0)
  · change cov[fun ω ↦ x₀ 1 + σ * gluedWienerProcess ut ω.2,
        fun ω ↦ x₀ 1 + σ * gluedWienerProcess us ω.2; wiener2DMeasure] =
      σ ^ 2 * min (t - t₀) (s - t₀)
    have hcov2 : cov[fun ω : wiener2DSpace ↦ gluedWienerProcess ut ω.2,
        fun ω : wiener2DSpace ↦ gluedWienerProcess us ω.2; wiener2DMeasure] =
        cov[gluedWienerProcess ut, gluedWienerProcess us; stdWienerInfinitePi] := by
      rw [← hmp₂.map_eq, covariance_map (measurable_gluedWienerProcess _).aestronglyMeasurable
        (measurable_gluedWienerProcess _).aestronglyMeasurable hmp₂.measurable.aemeasurable]
      rfl
    rw [covariance_const_add_left (hB_snd t), covariance_const_add_right (hB_snd s),
      covariance_const_mul_left, covariance_const_mul_right, hcov2,
      isBrownianReal_gluedWienerProcess.covariance_eval ut us, hmin, hut, hus]
    ring

/-- Exact increment variance `Var[X_B,j(t + Δt) - X_B,j(t)] = σ ^ 2 * Δt` of `brownian2DProcess`
for `t ≥ t₀` and `Δt ≥ 0`. -/
theorem variance_increment_brownian2DProcess (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) {t Δt : ℝ}
    (ht : t₀ ≤ t) (hΔt : 0 ≤ Δt) (j : Fin 2) :
    Var[fun ω ↦ brownian2DProcess t₀ x₀ σ ω (t + Δt) j -
        brownian2DProcess t₀ x₀ σ ω t j; wiener2DMeasure] = σ ^ 2 * Δt := by
  have ht' : t₀ ≤ t + Δt := ht.trans (le_add_of_nonneg_right hΔt)
  have hmem (r : ℝ) : MemLp (fun ω ↦ brownian2DProcess t₀ x₀ σ ω r j) 2 wiener2DMeasure :=
    (((isGaussianProcess_brownian2DProcess t₀ x₀ σ).hasGaussianLaw_eval r).map
      (.proj j)).memLp_two
  rw [variance_increment_eq_mp (hmem (t + Δt)) (hmem t),
    covariance_brownian2DProcess t₀ x₀ σ ht' ht' j j,
    covariance_brownian2DProcess t₀ x₀ σ ht' ht j j,
    covariance_brownian2DProcess t₀ x₀ σ ht ht j j]
  simp only [↓reduceIte, min_self, min_eq_right (by linarith : t - t₀ ≤ t + Δt - t₀)]
  ring

/-- Entrywise `2 × 2` increment covariance speed limit (`Eq:OUQuadraticvariationSigma`) for
`brownian2DProcess`: for `t ≥ t₀`,
`Cov(X_B,j(t + Δt) - X_B,j(t), X_B,k(t + Δt) - X_B,k(t)) / Δt → δ_{j, k} * σ ^ 2` as
`Δt → 0⁺`. -/
theorem tendsto_brownian2DProcess_cov_increment_div (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ)
    (j k : Fin 2) {t : ℝ} (ht : t₀ ≤ t) :
    Tendsto (fun Δt : ℝ ↦
        cov[fun ω ↦ brownian2DProcess t₀ x₀ σ ω (t + Δt) j - brownian2DProcess t₀ x₀ σ ω t j,
            fun ω ↦ brownian2DProcess t₀ x₀ σ ω (t + Δt) k - brownian2DProcess t₀ x₀ σ ω t k;
            wiener2DMeasure] / Δt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if j = k then σ ^ 2 else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
  have ht' : t₀ ≤ t + Δt := ht.trans (le_add_of_nonneg_right hΔt.le)
  have hmem (r : ℝ) (c : Fin 2) :
      MemLp (fun ω ↦ brownian2DProcess t₀ x₀ σ ω r c) 2 wiener2DMeasure :=
    (((isGaussianProcess_brownian2DProcess t₀ x₀ σ).hasGaussianLaw_eval r).map
      (.proj c)).memLp_two
  rw [covariance_fun_sub_fun_sub (hmem (t + Δt) j) (hmem t j) (hmem (t + Δt) k) (hmem t k),
    covariance_brownian2DProcess t₀ x₀ σ ht' ht' j k,
    covariance_brownian2DProcess t₀ x₀ σ ht' ht j k,
    covariance_brownian2DProcess t₀ x₀ σ ht ht' j k,
    covariance_brownian2DProcess t₀ x₀ σ ht ht j k]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, min_self, min_eq_right (by linarith : t - t₀ ≤ t + Δt - t₀),
      min_eq_left (by linarith : t - t₀ ≤ t + Δt - t₀)]
    have heq : σ ^ 2 * (t + Δt - t₀) - σ ^ 2 * (t - t₀) - σ ^ 2 * (t - t₀) + σ ^ 2 * (t - t₀) =
        σ ^ 2 * Δt := by ring
    rw [heq, mul_div_cancel_right₀ _ hΔt.ne']
  · simp [hjk]

/-- Instantaneous speed limit (`Eq:OUQuadraticvariationSigma`) for `brownian2DProcess`:
for `t ≥ t₀`, `Var[X_B,j(t + Δt) - X_B,j(t)] / Δt → σ ^ 2` as `Δt → 0⁺`. -/
theorem tendsto_brownian2DProcess_var_increment_div (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ) (j : Fin 2)
    {t : ℝ} (ht : t₀ ≤ t) :
    Tendsto (fun Δt : ℝ ↦
        Var[fun ω ↦ brownian2DProcess t₀ x₀ σ ω (t + Δt) j -
            brownian2DProcess t₀ x₀ σ ω t j; wiener2DMeasure] / Δt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
  rw [variance_increment_brownian2DProcess t₀ x₀ σ ht hΔt.le j, mul_div_cancel_right₀ _ hΔt.ne']

/-! ### 3. 2D Non-Steady-State Ornstein–Uhlenbeck Process -/

/-- Canonical 2D non-steady-state Ornstein–Uhlenbeck process starting at `x₀` at time `t₀` and
relaxing toward attractor `z` with home-range scale `τ` and speed `σ`. -/
def nonSteadyOU2DProcess (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) (τ σ : ℝ) (ω : wiener2DSpace)
    (t : ℝ) : Fin 2 → ℝ :=
  let θ := σ ^ 2 / (2 * τ ^ 2)
  let u := (t - t₀).toNNReal
  ![ornsteinUhlenbeckPathwise θ (z 0) σ (x₀ 0) gluedWienerProcess u ω.1,
    ornsteinUhlenbeckPathwise θ (z 1) σ (x₀ 1) gluedWienerProcess u ω.2]

/-- Defining equation for `nonSteadyOU2DProcess`. -/
theorem nonSteadyOU2DProcess_def (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) (τ σ : ℝ) (ω : wiener2DSpace)
    (t : ℝ) :
    nonSteadyOU2DProcess t₀ z x₀ τ σ ω t =
      let θ := σ ^ 2 / (2 * τ ^ 2)
      let u := (t - t₀).toNNReal
      ![ornsteinUhlenbeckPathwise θ (z 0) σ (x₀ 0) gluedWienerProcess u ω.1,
        ornsteinUhlenbeckPathwise θ (z 1) σ (x₀ 1) gluedWienerProcess u ω.2] := (rfl)

/-- Initial condition `X_O(t) = x₀` for `t ≤ t₀` (and at `t = t₀`). -/
@[simp]
theorem nonSteadyOU2DProcess_init (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) (τ σ : ℝ) (ω : wiener2DSpace)
    {t : ℝ} (ht : t ≤ t₀) :
    nonSteadyOU2DProcess t₀ z x₀ τ σ ω t = x₀ := by
  have h0 : (t - t₀).toNNReal = 0 := Real.toNNReal_of_nonpos (sub_nonpos.mpr ht)
  ext j; fin_cases j <;> simp [nonSteadyOU2DProcess_def, h0]

/-- Trajectory pushforward law of `nonSteadyOU2DProcess t₀ z x₀ τ σ` on `ℝ → Fin 2 → ℝ`. -/
def nonSteadyOU2DLaw (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) (τ σ : ℝ) : Measure (ℝ → Fin 2 → ℝ) :=
  wiener2DMeasure.map (nonSteadyOU2DProcess t₀ z x₀ τ σ)

/-- Sample-path continuity of `nonSteadyOU2DProcess t₀ z x₀ τ σ ω` in `t : ℝ`. -/
@[fun_prop]
theorem continuous_nonSteadyOU2DProcess (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) (τ σ : ℝ)
    (ω : wiener2DSpace) : Continuous (nonSteadyOU2DProcess t₀ z x₀ τ σ ω) := by
  rw [continuous_pi_iff]; intro j
  have ht : Continuous fun t : ℝ ↦ (t - t₀).toNNReal :=
    continuous_real_toNNReal.comp (continuous_id.sub continuous_const)
  fin_cases j
  · exact (continuous_ornsteinUhlenbeckPathwise (σ ^ 2 / (2 * τ ^ 2)) (z 0) σ (x₀ 0)
      (continuous_gluedWienerProcess ω.1)).comp ht
  · exact (continuous_ornsteinUhlenbeckPathwise (σ ^ 2 / (2 * τ ^ 2)) (z 1) σ (x₀ 1)
      (continuous_gluedWienerProcess ω.2)).comp ht

/-- Borel measurability of `nonSteadyOU2DProcess t₀ z x₀ τ σ` into `ℝ → Fin 2 → ℝ`. -/
@[fun_prop]
theorem measurable_nonSteadyOU2DProcess (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) (τ σ : ℝ) :
    Measurable (nonSteadyOU2DProcess t₀ z x₀ τ σ) := by
  apply measurable_pi_iff.mpr; intro t
  apply measurable_pi_iff.mpr; intro j
  fin_cases j
  · exact (measurable_ouPathwise_glued_mp _ (z 0) σ (x₀ 0) _).comp measurable_fst
  · exact (measurable_ouPathwise_glued_mp _ (z 1) σ (x₀ 1) _).comp measurable_snd

/-- `nonSteadyOU2DLaw t₀ z x₀ τ σ` is a probability measure. -/
instance instIsProbabilityMeasure_nonSteadyOU2DLaw (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) (τ σ : ℝ) :
    IsProbabilityMeasure (nonSteadyOU2DLaw t₀ z x₀ τ σ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_nonSteadyOU2DProcess t₀ z x₀ τ σ).aemeasurable).mpr inferInstance

/-- Independence of the two coordinate trajectory processes of `nonSteadyOU2DProcess`. -/
theorem indepFun_nonSteadyOU2DProcess_coords (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) (τ σ : ℝ) :
    IndepFun (fun ω t ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω t 0)
      (fun ω t ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω t 1) wiener2DMeasure := by
  have hind := indepFun_prod_fst_snd_mp stdWienerInfinitePi stdWienerInfinitePi
  let ψ (c y : ℝ) : (ℕ → C(unitInterval, ℝ)) → (ℝ → ℝ) := fun w t ↦
    ornsteinUhlenbeckPathwise (σ ^ 2 / (2 * τ ^ 2)) c σ y gluedWienerProcess (t - t₀).toNNReal w
  have hψ (c y : ℝ) : Measurable (ψ c y) :=
    measurable_pi_iff.mpr fun t ↦ measurable_ouPathwise_glued_mp _ c σ y _
  exact hind.comp (hψ (z 0) (x₀ 0)) (hψ (z 1) (x₀ 1))

/-- `nonSteadyOU2DProcess t₀ z x₀ τ σ` is a 2D Gaussian process under `wiener2DMeasure`. -/
theorem isGaussianProcess_nonSteadyOU2DProcess (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) (τ σ : ℝ) :
    IsGaussianProcess (fun t ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω t) wiener2DMeasure := by
  let θ := σ ^ 2 / (2 * τ ^ 2)
  have hmp₁ : MeasurePreserving (Prod.fst : wiener2DSpace → _) wiener2DMeasure
      stdWienerInfinitePi := measurePreserving_fst
  have hmp₂ : MeasurePreserving (Prod.snd : wiener2DSpace → _) wiener2DMeasure
      stdWienerInfinitePi := measurePreserving_snd
  have hY₁ : IsGaussianProcess (fun (t : ℝ) (ω : wiener2DSpace) ↦
      ornsteinUhlenbeckPathwise θ (z 0) σ (x₀ 0) gluedWienerProcess (t - t₀).toNNReal ω.1)
      wiener2DMeasure :=
    isGaussianProcess_comp_mp ((isBrownianReal_gluedWienerProcess
      |>.isGaussianProcess_ornsteinUhlenbeckPathwise θ (z 0) σ (x₀ 0)).comp_right
      (fun t : ℝ ↦ (t - t₀).toNNReal)) hmp₁
  have hY₂ : IsGaussianProcess (fun (t : ℝ) (ω : wiener2DSpace) ↦
      ornsteinUhlenbeckPathwise θ (z 1) σ (x₀ 1) gluedWienerProcess (t - t₀).toNNReal ω.2)
      wiener2DMeasure :=
    isGaussianProcess_comp_mp ((isBrownianReal_gluedWienerProcess
      |>.isGaussianProcess_ornsteinUhlenbeckPathwise θ (z 1) σ (x₀ 1)).comp_right
      (fun t : ℝ ↦ (t - t₀).toNNReal)) hmp₂
  exact isGaussianProcess_fin2_of_indep hY₁ hY₂ (indepFun_nonSteadyOU2DProcess_coords t₀ z x₀ τ σ)

/-- Exact 1D Gaussian marginal law of `nonSteadyOU2DProcess t₀ z x₀ τ σ` for `0 < τ`, `0 < σ`,
and `t ≥ t₀`. -/
theorem hasLaw_nonSteadyOU2DProcess_eval (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) {t : ℝ} (ht : t₀ ≤ t) (j : Fin 2) :
    HasLaw (fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω t j)
      (gaussianReal
        (ornsteinUhlenbeckMean (σ ^ 2 / (2 * τ ^ 2)) (z j) (t - t₀) (x₀ j))
        (ornsteinUhlenbeckVar (σ ^ 2 / (2 * τ ^ 2)) σ (t - t₀)))
      wiener2DMeasure := by
  let θ := σ ^ 2 / (2 * τ ^ 2)
  have hθ : 0 < θ := by positivity
  let u := (t - t₀).toNNReal
  have hu : (u : ℝ) = t - t₀ := Real.coe_toNNReal _ (sub_nonneg.mpr ht)
  have hmp₁ : MeasurePreserving (Prod.fst : wiener2DSpace → _) wiener2DMeasure
      stdWienerInfinitePi := measurePreserving_fst
  have hmp₂ : MeasurePreserving (Prod.snd : wiener2DSpace → _) wiener2DMeasure
      stdWienerInfinitePi := measurePreserving_snd
  fin_cases j
  · change HasLaw (fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω t 0)
      (gaussianReal (ornsteinUhlenbeckMean θ (z 0) (t - t₀) (x₀ 0))
        (ornsteinUhlenbeckVar θ σ (t - t₀))) wiener2DMeasure
    rw [← hu]
    exact (isBrownianReal_gluedWienerProcess.hasLaw_ornsteinUhlenbeckPathwise hθ (z 0) σ
      (x₀ 0) u).comp hmp₁.hasLaw
  · change HasLaw (fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω t 1)
      (gaussianReal (ornsteinUhlenbeckMean θ (z 1) (t - t₀) (x₀ 1))
        (ornsteinUhlenbeckVar θ σ (t - t₀))) wiener2DMeasure
    rw [← hu]
    exact (isBrownianReal_gluedWienerProcess.hasLaw_ornsteinUhlenbeckPathwise hθ (z 1) σ
      (x₀ 1) u).comp hmp₂.hasLaw

/-- Exact expectation `E[X_O,j(t)] = z_j + exp(-θ(t - t₀))(x₀_j - z_j)` of
`nonSteadyOU2DProcess` for `t ≥ t₀`. -/
theorem integral_nonSteadyOU2DProcess (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) {t : ℝ} (ht : t₀ ≤ t) (j : Fin 2) :
    ∫ ω, nonSteadyOU2DProcess t₀ z x₀ τ σ ω t j ∂wiener2DMeasure =
      z j + Real.exp (-(σ ^ 2 / (2 * τ ^ 2)) * (t - t₀)) * (x₀ j - z j) := by
  rw [(hasLaw_nonSteadyOU2DProcess_eval t₀ z x₀ hτ hσ ht j).integral_eq, integral_id_gaussianReal,
    ornsteinUhlenbeckMean_apply]

/-- Exact covariance structure of `nonSteadyOU2DProcess` for `0 < τ`, `0 < σ`, and `t, s ≥ t₀`. -/
theorem covariance_nonSteadyOU2DProcess (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) {t s : ℝ} (ht : t₀ ≤ t) (hs : t₀ ≤ s) (j k : Fin 2) :
    cov[fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω t j,
        fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω s k; wiener2DMeasure] =
      if j = k then
        τ ^ 2 * (Real.exp (-(σ ^ 2 / (2 * τ ^ 2)) * |t - s|) -
          Real.exp (-(σ ^ 2 / (2 * τ ^ 2)) * ((t - t₀) + (s - t₀))))
      else 0 := by
  let θ := σ ^ 2 / (2 * τ ^ 2)
  have hθ : 0 < θ := by positivity
  have hvar_eq : σ ^ 2 / (2 * θ) = τ ^ 2 := by
    have hτ_ne : τ ≠ 0 := hτ.ne'; have hσ_ne : σ ≠ 0 := hσ.ne'
    dsimp [θ]; field_simp
  let ut := (t - t₀).toNNReal
  let us := (s - t₀).toNNReal
  have hut : (ut : ℝ) = t - t₀ := Real.coe_toNNReal _ (sub_nonneg.mpr ht)
  have hus : (us : ℝ) = s - t₀ := Real.coe_toNNReal _ (sub_nonneg.mpr hs)
  have habs : |(us : ℝ) - (ut : ℝ)| = |t - s| := by
    rw [hut, hus, show (s - t₀) - (t - t₀) = s - t by ring, abs_sub_comm]
  have hadd : (us : ℝ) + (ut : ℝ) = (t - t₀) + (s - t₀) := by rw [hut, hus]; ring
  have hmp₁ : MeasurePreserving (Prod.fst : wiener2DSpace → _) wiener2DMeasure
      stdWienerInfinitePi := measurePreserving_fst
  have hmp₂ : MeasurePreserving (Prod.snd : wiener2DSpace → _) wiener2DMeasure
      stdWienerInfinitePi := measurePreserving_snd
  have hmem (r : ℝ) (c : Fin 2) :
      MemLp (fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω r c) 2 wiener2DMeasure :=
    (((isGaussianProcess_nonSteadyOU2DProcess t₀ z x₀ τ σ).hasGaussianLaw_eval r).map
      (.proj c)).memLp_two
  fin_cases j <;> fin_cases k
  · change cov[(fun w ↦ ornsteinUhlenbeckPathwise θ (z 0) σ (x₀ 0) gluedWienerProcess ut w) ∘
          Prod.fst,
        (fun w ↦ ornsteinUhlenbeckPathwise θ (z 0) σ (x₀ 0) gluedWienerProcess us w) ∘ Prod.fst;
        wiener2DMeasure] =
      τ ^ 2 * (Real.exp (-θ * |t - s|) - Real.exp (-θ * ((t - t₀) + (s - t₀))))
    rw [← covariance_map
        (measurable_ouPathwise_glued_mp θ (z 0) σ (x₀ 0) ut).aestronglyMeasurable
        (measurable_ouPathwise_glued_mp θ (z 0) σ (x₀ 0) us).aestronglyMeasurable
        hmp₁.measurable.aemeasurable,
      hmp₁.map_eq,
      isBrownianReal_gluedWienerProcess.covariance_ornsteinUhlenbeckPathwise hθ.ne' (z 0) σ
        (x₀ 0) ut us,
      hvar_eq, habs, hadd]
  · change cov[fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω t 0,
        fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω s 1; wiener2DMeasure] = 0
    exact ((indepFun_nonSteadyOU2DProcess_coords t₀ z x₀ τ σ).comp
      (measurable_pi_apply t) (measurable_pi_apply s)).covariance_eq_zero
      (hmem t 0) (hmem s 1)
  · change cov[fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω t 1,
        fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω s 0; wiener2DMeasure] = 0
    exact ((indepFun_nonSteadyOU2DProcess_coords t₀ z x₀ τ σ).symm.comp
      (measurable_pi_apply t) (measurable_pi_apply s)).covariance_eq_zero
      (hmem t 1) (hmem s 0)
  · change cov[(fun w ↦ ornsteinUhlenbeckPathwise θ (z 1) σ (x₀ 1) gluedWienerProcess ut w) ∘
          Prod.snd,
        (fun w ↦ ornsteinUhlenbeckPathwise θ (z 1) σ (x₀ 1) gluedWienerProcess us w) ∘ Prod.snd;
        wiener2DMeasure] =
      τ ^ 2 * (Real.exp (-θ * |t - s|) - Real.exp (-θ * ((t - t₀) + (s - t₀))))
    rw [← covariance_map
        (measurable_ouPathwise_glued_mp θ (z 1) σ (x₀ 1) ut).aestronglyMeasurable
        (measurable_ouPathwise_glued_mp θ (z 1) σ (x₀ 1) us).aestronglyMeasurable
        hmp₂.measurable.aemeasurable,
      hmp₂.map_eq,
      isBrownianReal_gluedWienerProcess.covariance_ornsteinUhlenbeckPathwise hθ.ne' (z 1) σ
        (x₀ 1) ut us,
      hvar_eq, habs, hadd]

/-- Instantaneous speed limit (`Eq:OUQuadraticvariationSigma`) for `nonSteadyOU2DProcess`:
for `0 < τ`, `0 < σ`, and `t ≥ t₀`, `Var[X_O,j(t + Δt) - X_O,j(t)] / Δt → σ ^ 2` as
`Δt → 0⁺`. -/
theorem tendsto_nonSteadyOU2DProcess_var_increment_div (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (j : Fin 2) {t : ℝ} (ht : t₀ ≤ t) :
    Tendsto (fun Δt : ℝ ↦
        Var[fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω (t + Δt) j -
            nonSteadyOU2DProcess t₀ z x₀ τ σ ω t j; wiener2DMeasure] / Δt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2)) := by
  let θ := σ ^ 2 / (2 * τ ^ 2)
  let c₀ := τ ^ 2 * Real.exp (-2 * θ * (t - t₀))
  have h1 : Tendsto (fun Δt : ℝ ↦ steadyStateOUIncrementVar τ σ Δt / Δt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2)) :=
    tendsto_steadyStateOUIncrementVar_div hτ σ
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-θ * x)) θ 0 := by
    have he := ((hasDerivAt_id' (0 : ℝ)).const_mul (-θ)).exp
    simpa [mul_zero, Real.exp_zero] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub he
  have hslope : Tendsto (fun Δt : ℝ ↦ (1 - Real.exp (-θ * Δt)) / Δt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds θ) := by
    refine (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δt _
    simp [slope_def_field, div_eq_inv_mul]
  have hrem0 : Tendsto (fun Δt : ℝ ↦ 1 - Real.exp (-θ * Δt))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous fun Δt : ℝ ↦ 1 - Real.exp (-θ * Δt) := by fun_prop
    have ht0 : Tendsto (fun Δt : ℝ ↦ 1 - Real.exp (-θ * Δt)) (nhds 0)
        (nhds (1 - Real.exp (-θ * 0))) :=
      hcont.tendsto 0
    simp only [mul_zero, Real.exp_zero, sub_self] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun Δt : ℝ ↦ c₀ * ((1 - Real.exp (-θ * Δt)) ^ 2 / Δt))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsq : Tendsto (fun Δt : ℝ ↦
        ((1 - Real.exp (-θ * Δt)) / Δt) * (1 - Real.exp (-θ * Δt)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (θ * 0)) := hslope.mul hrem0
    rw [mul_zero] at hsq
    have hmul := (tendsto_const_nhds (x := c₀)).mul hsq
    rw [mul_zero] at hmul
    exact hmul.congr fun Δt ↦ by ring
  simpa only [sub_zero] using (h1.sub h2).congr' (by
    filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
    have ht' : t₀ ≤ t + Δt := ht.trans (le_add_of_nonneg_right hΔt.le)
    have hmem (r : ℝ) : MemLp (fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω r j) 2
        wiener2DMeasure :=
      (((isGaussianProcess_nonSteadyOU2DProcess t₀ z x₀ τ σ).hasGaussianLaw_eval r).map
        (.proj j)).memLp_two
    rw [variance_increment_eq_mp (hmem (t + Δt)) (hmem t),
      covariance_nonSteadyOU2DProcess t₀ z x₀ hτ hσ ht' ht' j j,
      covariance_nonSteadyOU2DProcess t₀ z x₀ hτ hσ ht' ht j j,
      covariance_nonSteadyOU2DProcess t₀ z x₀ hτ hσ ht ht j j]
    simp only [↓reduceIte, sub_self, abs_zero, mul_zero, Real.exp_zero, add_sub_cancel_left,
      steadyStateOUIncrementVar_def, abs_of_pos hΔt]
    have he1 : Real.exp (-θ * (t + Δt - t₀ + (t + Δt - t₀))) =
        Real.exp (-2 * θ * (t - t₀)) * (Real.exp (-θ * Δt)) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-θ * (t + Δt - t₀ + (t - t₀))) =
        Real.exp (-2 * θ * (t - t₀)) * Real.exp (-θ * Δt) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (-θ * (t - t₀ + (t - t₀))) = Real.exp (-2 * θ * (t - t₀)) := by
      congr 1; ring
    have hhalf : -(1 / 2 : ℝ) * (σ ^ 2 / τ ^ 2) * Δt = -θ * Δt := by dsimp [θ]; ring
    dsimp [c₀]; simp only [θ] at he1 he2 he3 hhalf ⊢
    rw [he1, he2, he3, hhalf]
    ring)

/-- Entrywise `2 × 2` increment covariance speed limit (`Eq:OUQuadraticvariationSigma`) for
`nonSteadyOU2DProcess`: for `0 < τ`, `0 < σ`, and `t ≥ t₀`,
`Cov(X_O,j(t + Δt) - X_O,j(t), X_O,k(t + Δt) - X_O,k(t)) / Δt → δ_{j, k} * σ ^ 2` as
`Δt → 0⁺`. -/
theorem tendsto_nonSteadyOU2DProcess_cov_increment_div (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (j k : Fin 2) {t : ℝ} (ht : t₀ ≤ t) :
    Tendsto (fun Δt : ℝ ↦
        cov[fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω (t + Δt) j -
              nonSteadyOU2DProcess t₀ z x₀ τ σ ω t j,
            fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω (t + Δt) k -
              nonSteadyOU2DProcess t₀ z x₀ τ σ ω t k; wiener2DMeasure] / Δt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if j = k then σ ^ 2 else 0)) := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    refine (tendsto_nonSteadyOU2DProcess_var_increment_div t₀ z x₀ hτ hσ j ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δt _
    have hmem (r : ℝ) : MemLp (fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω r j) 2
        wiener2DMeasure :=
      (((isGaussianProcess_nonSteadyOU2DProcess t₀ z x₀ τ σ).hasGaussianLaw_eval r).map
        (.proj j)).memLp_two
    have hself : cov[fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω (t + Δt) j -
          nonSteadyOU2DProcess t₀ z x₀ τ σ ω t j,
        fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω (t + Δt) j -
          nonSteadyOU2DProcess t₀ z x₀ τ σ ω t j; wiener2DMeasure] =
        Var[fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω (t + Δt) j -
          nonSteadyOU2DProcess t₀ z x₀ τ σ ω t j; wiener2DMeasure] :=
      covariance_self ((hmem (t + Δt)).sub (hmem t)).aemeasurable
    rw [← hself]
  · simp only [hjk, ↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
    have ht' : t₀ ≤ t + Δt := ht.trans (le_add_of_nonneg_right hΔt.le)
    have hmem (r : ℝ) (c : Fin 2) :
        MemLp (fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω r c) 2 wiener2DMeasure :=
      (((isGaussianProcess_nonSteadyOU2DProcess t₀ z x₀ τ σ).hasGaussianLaw_eval r).map
        (.proj c)).memLp_two
    rw [covariance_fun_sub_fun_sub (hmem (t + Δt) j) (hmem t j) (hmem (t + Δt) k) (hmem t k),
      covariance_nonSteadyOU2DProcess t₀ z x₀ hτ hσ ht' ht' j k,
      covariance_nonSteadyOU2DProcess t₀ z x₀ hτ hσ ht' ht j k,
      covariance_nonSteadyOU2DProcess t₀ z x₀ hτ hσ ht ht' j k,
      covariance_nonSteadyOU2DProcess t₀ z x₀ hτ hσ ht ht j k]
    simp [hjk]

/-- Pathwise Langevin integral SDE satisfied by `nonSteadyOU2DProcess t₀ z x₀ τ σ` starting at
`x₀` at time `t₀` and relaxing toward `z` with rate `θ = σ ^ 2 / (2 * τ ^ 2)`. -/
theorem nonSteadyOU2DProcess_integral_eq (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) (τ σ : ℝ)
    (ω : wiener2DSpace) {t : ℝ} (ht : t₀ ≤ t) (j : Fin 2) :
    nonSteadyOU2DProcess t₀ z x₀ τ σ ω t j =
      x₀ j - (σ ^ 2 / (2 * τ ^ 2)) *
          (∫ s in t₀..t, (nonSteadyOU2DProcess t₀ z x₀ τ σ ω s j - z j)) +
        σ * gluedWienerProcess (t - t₀).toNNReal (if j = 0 then ω.1 else ω.2) := by
  let θ := σ ^ 2 / (2 * τ ^ 2)
  let u := (t - t₀).toNNReal
  have hu : (u : ℝ) = t - t₀ := Real.coe_toNNReal _ (sub_nonneg.mpr ht)
  have hshift (g : ℝ → ℝ) : ∫ s in t₀..t, g (s - t₀) = ∫ r in (0 : ℝ)..(u : ℝ), g r := by
    rw [intervalIntegral.integral_comp_sub_right g t₀, sub_self, hu]
  fin_cases j
  · change nonSteadyOU2DProcess t₀ z x₀ τ σ ω t 0 =
        x₀ 0 - θ * (∫ s in t₀..t, (nonSteadyOU2DProcess t₀ z x₀ τ σ ω s 0 - z 0)) +
        σ * gluedWienerProcess (t - t₀).toNNReal ω.1
    have h := ornsteinUhlenbeckPathwise_eq_integral θ (z 0) σ (x₀ 0)
      (continuous_gluedWienerProcess ω.1) u
    have hint : ∫ s in t₀..t, (nonSteadyOU2DProcess t₀ z x₀ τ σ ω s 0 - z 0) =
        ∫ s in t₀..t,
          (ornsteinUhlenbeckPathwise θ (z 0) σ (x₀ 0) gluedWienerProcess (s - t₀).toNNReal ω.1 -
            z 0) :=
      intervalIntegral.integral_congr fun s _ ↦ rfl
    have h_eq : nonSteadyOU2DProcess t₀ z x₀ τ σ ω t 0 =
        ornsteinUhlenbeckPathwise θ (z 0) σ (x₀ 0) gluedWienerProcess u ω.1 := rfl
    rw [hint, h_eq, hshift fun r ↦
      ornsteinUhlenbeckPathwise θ (z 0) σ (x₀ 0) gluedWienerProcess r.toNNReal ω.1 - z 0]
    simpa [gluedWienerProcess_zero] using h
  · change nonSteadyOU2DProcess t₀ z x₀ τ σ ω t 1 =
        x₀ 1 - θ * (∫ s in t₀..t, (nonSteadyOU2DProcess t₀ z x₀ τ σ ω s 1 - z 1)) +
        σ * gluedWienerProcess (t - t₀).toNNReal ω.2
    have h := ornsteinUhlenbeckPathwise_eq_integral θ (z 1) σ (x₀ 1)
      (continuous_gluedWienerProcess ω.2) u
    have hint : ∫ s in t₀..t, (nonSteadyOU2DProcess t₀ z x₀ τ σ ω s 1 - z 1) =
        ∫ s in t₀..t,
          (ornsteinUhlenbeckPathwise θ (z 1) σ (x₀ 1) gluedWienerProcess (s - t₀).toNNReal ω.2 -
            z 1) :=
      intervalIntegral.integral_congr fun s _ ↦ rfl
    have h_eq : nonSteadyOU2DProcess t₀ z x₀ τ σ ω t 1 =
        ornsteinUhlenbeckPathwise θ (z 1) σ (x₀ 1) gluedWienerProcess u ω.2 := rfl
    rw [hint, h_eq, hshift fun r ↦
      ornsteinUhlenbeckPathwise θ (z 1) σ (x₀ 1) gluedWienerProcess r.toNNReal ω.2 - z 1]
    simpa [gluedWienerProcess_zero] using h

/-- Exponential convergence of the mean of `nonSteadyOU2DProcess t₀ z x₀ τ σ` to `z` as
`t → ∞` (`0 < τ`, `0 < σ`). -/
theorem tendsto_integral_nonSteadyOU2DProcess (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (j : Fin 2) :
    Tendsto (fun t : ℝ ↦ ∫ ω, nonSteadyOU2DProcess t₀ z x₀ τ σ ω t j ∂wiener2DMeasure)
      atTop (nhds (z j)) := by
  let θ := σ ^ 2 / (2 * τ ^ 2)
  have hneg : -θ < 0 := neg_lt_zero.mpr (by positivity)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-θ * (t - t₀))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop_of_neg hneg)
  have hlim : Tendsto (fun t : ℝ ↦ z j + Real.exp (-θ * (t - t₀)) * (x₀ j - z j))
      atTop (nhds (z j + 0 * (x₀ j - z j))) :=
    tendsto_const_nhds.add (hexp.mul tendsto_const_nhds)
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact (integral_nonSteadyOU2DProcess t₀ z x₀ hτ hσ ht j).symm

/-- Convergence of the coordinate variance of `nonSteadyOU2DProcess t₀ z x₀ τ σ` to the
stationary variance `τ ^ 2` as `t → ∞` (`0 < τ`, `0 < σ`). -/
theorem tendsto_variance_nonSteadyOU2DProcess (t₀ : ℝ) (z x₀ : Fin 2 → ℝ) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (j : Fin 2) :
    Tendsto (fun t : ℝ ↦ Var[fun ω ↦ nonSteadyOU2DProcess t₀ z x₀ τ σ ω t j; wiener2DMeasure])
      atTop (nhds (τ ^ 2)) := by
  let θ := σ ^ 2 / (2 * τ ^ 2)
  have hθ : 0 < θ := by positivity
  have hneg : -2 * θ < 0 := by linarith
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * θ * (t - t₀))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop_of_neg hneg)
  have hlim : Tendsto (fun t : ℝ ↦ τ ^ 2 * (1 - Real.exp (-2 * θ * (t - t₀))))
      atTop (nhds (τ ^ 2 * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp)
  rw [sub_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [(hasLaw_nonSteadyOU2DProcess_eval t₀ z x₀ hτ hσ ht j).variance_eq, variance_id_gaussianReal,
    coe_ornsteinUhlenbeckVar hθ (sub_nonneg.mpr ht) σ]
  have hvar_eq : σ ^ 2 / (2 * θ) = τ ^ 2 := by
    have hτ_ne : τ ≠ 0 := hτ.ne'; have hσ_ne : σ ≠ 0 := hσ.ne'; dsimp [θ]; field_simp
  rw [hvar_eq]

/-! ### 4. Behavioral Exploratory/Sedentary Trajectory Mixture (Section 5.1.2) -/

/-- Bernoulli probability measure on `Bool` selecting exploratory (`true` with probability `α`)
versus sedentary (`false` with probability `1 - α`) movement regime. -/
def bernBoolMeasure (α : ℝ) : Measure Bool :=
  ENNReal.ofReal α • Measure.dirac true + ENNReal.ofReal (1 - α) • Measure.dirac false

/-- `bernBoolMeasure α` is a probability measure whenever `0 ≤ α ≤ 1`. -/
theorem isProbabilityMeasure_bernBoolMeasure {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    IsProbabilityMeasure (bernBoolMeasure α) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [bernBoolMeasure, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hα₀ (sub_nonneg.mpr hα₁), add_sub_cancel,
    ENNReal.ofReal_one]

/-- Behavioral exploratory/sedentary mixture movement process (`Eq:XMixtureOUBrown`) on
`Bool × wiener2DSpace`: Brownian motion with probability `α` (`true`) and non-steady-state OU
around `x₀` with probability `1 - α` (`false`). -/
def chickenMixtureProcess (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (τ σ : ℝ)
    (ω : Bool × wiener2DSpace) (t : ℝ) : Fin 2 → ℝ :=
  if ω.1 then brownian2DProcess t₀ x₀ σ ω.2 t else nonSteadyOU2DProcess t₀ x₀ x₀ τ σ ω.2 t

/-- Defining equation for `chickenMixtureProcess`. -/
theorem chickenMixtureProcess_def (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (τ σ : ℝ)
    (ω : Bool × wiener2DSpace) (t : ℝ) :
    chickenMixtureProcess t₀ x₀ τ σ ω t =
      if ω.1 then brownian2DProcess t₀ x₀ σ ω.2 t
      else nonSteadyOU2DProcess t₀ x₀ x₀ τ σ ω.2 t := (rfl)

/-- Both regimes of `chickenMixtureProcess` start at `x₀` for `t ≤ t₀` (and at `t = t₀`). -/
@[simp]
theorem chickenMixtureProcess_init (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (τ σ : ℝ)
    (ω : Bool × wiener2DSpace) {t : ℝ} (ht : t ≤ t₀) :
    chickenMixtureProcess t₀ x₀ τ σ ω t = x₀ := by
  cases hb : ω.1 <;> simp [chickenMixtureProcess_def, hb, ht]

/-- Sample-path continuity of `chickenMixtureProcess t₀ x₀ τ σ ω` in `t : ℝ`. -/
@[fun_prop]
theorem continuous_chickenMixtureProcess (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (τ σ : ℝ)
    (ω : Bool × wiener2DSpace) : Continuous (chickenMixtureProcess t₀ x₀ τ σ ω) := by
  cases hb : ω.1
  · have heq : chickenMixtureProcess t₀ x₀ τ σ ω = nonSteadyOU2DProcess t₀ x₀ x₀ τ σ ω.2 :=
      funext fun t ↦ by simp [chickenMixtureProcess, hb]
    rw [heq]; exact continuous_nonSteadyOU2DProcess t₀ x₀ x₀ τ σ ω.2
  · have heq : chickenMixtureProcess t₀ x₀ τ σ ω = brownian2DProcess t₀ x₀ σ ω.2 :=
      funext fun t ↦ by simp [chickenMixtureProcess, hb]
    rw [heq]; exact continuous_brownian2DProcess t₀ x₀ σ ω.2

/-- Borel measurability of `chickenMixtureProcess t₀ x₀ τ σ` into `ℝ → Fin 2 → ℝ`. -/
@[fun_prop]
theorem measurable_chickenMixtureProcess (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (τ σ : ℝ) :
    Measurable (chickenMixtureProcess t₀ x₀ τ σ) := by
  have heq : chickenMixtureProcess t₀ x₀ τ σ = fun ω : Bool × wiener2DSpace ↦
      if ω.1 = true then brownian2DProcess t₀ x₀ σ ω.2
      else nonSteadyOU2DProcess t₀ x₀ x₀ τ σ ω.2 := by
    funext ω t; cases hb : ω.1 <;> simp [chickenMixtureProcess, hb]
  rw [heq]
  exact Measurable.ite (measurable_fst (MeasurableSet.singleton true))
    ((measurable_brownian2DProcess t₀ x₀ σ).comp measurable_snd)
    ((measurable_nonSteadyOU2DProcess t₀ x₀ x₀ τ σ).comp measurable_snd)

/-- Exact trajectory law of `chickenMixtureProcess t₀ x₀ τ σ` under
`(bernBoolMeasure α).prod wiener2DMeasure`: equals
`trajectoryMixtureMeasure α (brownian2DLaw t₀ x₀ σ) (nonSteadyOU2DLaw t₀ x₀ x₀ τ σ)`
(`Eq:XMixtureOUBrown`). -/
theorem hasLaw_chickenMixtureProcess {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (t₀ : ℝ)
    (x₀ : Fin 2 → ℝ) (τ σ : ℝ) :
    let _ : IsProbabilityMeasure (bernBoolMeasure α) :=
      isProbabilityMeasure_bernBoolMeasure hα₀ hα₁
    HasLaw (chickenMixtureProcess t₀ x₀ τ σ)
      (trajectoryMixtureMeasure α (brownian2DLaw t₀ x₀ σ) (nonSteadyOU2DLaw t₀ x₀ x₀ τ σ))
      ((bernBoolMeasure α).prod wiener2DMeasure) := by
  intro _
  have hm := measurable_chickenMixtureProcess t₀ x₀ τ σ
  refine ⟨hm.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), bernBoolMeasure, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    trajectoryMixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    brownian2DLaw, nonSteadyOU2DLaw,
    Measure.map_apply (measurable_brownian2DProcess t₀ x₀ σ) hS,
    Measure.map_apply (measurable_nonSteadyOU2DProcess t₀ x₀ x₀ τ σ) hS]
  rfl

/-- One-time marginal decomposition (`Eq:OneTimeMarginalMixture`) for `chickenMixtureProcess`. -/
theorem oneTimeProb_chickenMixture {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (t₀ : ℝ)
    (x₀ : Fin 2 → ℝ) (τ σ : ℝ) (s : ℝ) {B : Set (Fin 2 → ℝ)} (hB : MeasurableSet B) :
    ((bernBoolMeasure α).prod wiener2DMeasure).real
        {ω | chickenMixtureProcess t₀ x₀ τ σ ω s ∈ B} =
      α * (brownian2DLaw t₀ x₀ σ).real {x | x s ∈ B} +
        (1 - α) * (nonSteadyOU2DLaw t₀ x₀ x₀ τ σ).real {x | x s ∈ B} := by
  let _ : IsProbabilityMeasure (bernBoolMeasure α) := isProbabilityMeasure_bernBoolMeasure hα₀ hα₁
  have hl := hasLaw_chickenMixtureProcess hα₀ hα₁ t₀ x₀ τ σ
  have hS : MeasurableSet {x : ℝ → Fin 2 → ℝ | x s ∈ B} := measurable_pi_apply s hB
  rw [hl.measureReal_eq hS]
  exact trajectoryMixtureMeasure_oneTime_real hα₀ hα₁ (brownian2DLaw t₀ x₀ σ)
    (nonSteadyOU2DLaw t₀ x₀ x₀ τ σ) s B

/-- Two-time marginal decomposition (`Eq:TwoTimesMarginalMixture`) for `chickenMixtureProcess`. -/
theorem twoTimeProb_chickenMixture {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (t₀ : ℝ)
    (x₀ : Fin 2 → ℝ) (τ σ : ℝ) (s₁ s₂ : ℝ) {B₁ B₂ : Set (Fin 2 → ℝ)}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    ((bernBoolMeasure α).prod wiener2DMeasure).real
        {ω | chickenMixtureProcess t₀ x₀ τ σ ω s₁ ∈ B₁ ∧
          chickenMixtureProcess t₀ x₀ τ σ ω s₂ ∈ B₂} =
      α * (brownian2DLaw t₀ x₀ σ).real {x | x s₁ ∈ B₁ ∧ x s₂ ∈ B₂} +
        (1 - α) * (nonSteadyOU2DLaw t₀ x₀ x₀ τ σ).real {x | x s₁ ∈ B₁ ∧ x s₂ ∈ B₂} := by
  let _ : IsProbabilityMeasure (bernBoolMeasure α) := isProbabilityMeasure_bernBoolMeasure hα₀ hα₁
  have hl := hasLaw_chickenMixtureProcess hα₀ hα₁ t₀ x₀ τ σ
  have hS : MeasurableSet {x : ℝ → Fin 2 → ℝ | x s₁ ∈ B₁ ∧ x s₂ ∈ B₂} :=
    (measurable_pi_apply s₁ hB₁).inter (measurable_pi_apply s₂ hB₂)
  rw [hl.measureReal_eq hS]
  exact trajectoryMixtureMeasure_twoTime_real hα₀ hα₁ (brownian2DLaw t₀ x₀ σ)
    (nonSteadyOU2DLaw t₀ x₀ x₀ τ σ) s₁ s₂ B₁ B₂

/-- For `N` i.i.d. individuals following the exploratory/sedentary mixture process
`chickenMixtureProcess t₀ x₀ τ σ`, `surveyArrangement` follows `ecmMeasure N` with full-path simplex
governed by `trajectoryMixtureMeasure α (brownian2DLaw t₀ x₀ σ) (nonSteadyOU2DLaw t₀ x₀ x₀ τ σ)`. -/
theorem hasLaw_surveyArrangement_chickenMixture {n N : ℕ} {m : Fin n → ℕ} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (τ σ : ℝ) (t : Fin n → ℝ)
    (A : (k : Fin n) → Fin (m k) → Set (Fin 2 → ℝ)) (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ) :
    let _ : IsProbabilityMeasure (bernBoolMeasure α) :=
      isProbabilityMeasure_bernBoolMeasure hα₀ hα₁
    let _ : IsProbabilityMeasure (trajectoryMixtureMeasure α (brownian2DLaw t₀ x₀ σ)
        (nonSteadyOU2DLaw t₀ x₀ x₀ τ σ)) :=
      isProbabilityMeasure_trajectoryMixtureMeasure hα₀ hα₁ (brownian2DLaw t₀ x₀ σ)
        (nonSteadyOU2DLaw t₀ x₀ x₀ τ σ)
    HasLaw (surveyArrangement (fun (j : Fin N) ω ↦ chickenMixtureProcess t₀ x₀ τ σ (ω j)) t A)
      (ecmMeasure N (trajectoryPathSimplex (trajectoryMixtureMeasure α (brownian2DLaw t₀ x₀ σ)
        (nonSteadyOU2DLaw t₀ x₀ x₀ τ σ)) t A hA_meas hA_disj hA_univ))
      (Measure.pi fun _ : Fin N ↦ (bernBoolMeasure α).prod wiener2DMeasure) := by
  intro _ _
  let P₀ : Measure (Bool × wiener2DSpace) := (bernBoolMeasure α).prod wiener2DMeasure
  have hind : iIndepFun (fun (j : Fin N) ω ↦ chickenMixtureProcess t₀ x₀ τ σ (ω j))
      (Measure.pi fun _ : Fin N ↦ P₀) :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ ↦ chickenMixtureProcess t₀ x₀ τ σ) fun _ ↦ measurable_chickenMixtureProcess t₀ x₀ τ σ
  have hlaw : ∀ j : Fin N, HasLaw (fun ω ↦ chickenMixtureProcess t₀ x₀ τ σ (ω j))
      (trajectoryMixtureMeasure α (brownian2DLaw t₀ x₀ σ) (nonSteadyOU2DLaw t₀ x₀ x₀ τ σ))
      (Measure.pi fun _ : Fin N ↦ P₀) := fun j ↦
    (hasLaw_chickenMixtureProcess hα₀ hα₁ t₀ x₀ τ σ).fun_comp
      (measurePreserving_eval (fun _ : Fin N ↦ P₀) j).hasLaw
  exact hasLaw_surveyArrangement_ecmMeasure t A hA_meas hA_disj hA_univ hind hlaw

end Papers.arxiv_2505_20151

end

end
