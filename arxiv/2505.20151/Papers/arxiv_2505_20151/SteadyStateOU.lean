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

public import PaperLib.Probability.Diffusion.StationaryOrnsteinUhlenbeck
public import Papers.arxiv_2505_20151.Applications
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Steady-State 2D Ornstein–Uhlenbeck Movement Process (Section 5.1.1)

This module formalizes the continuous-time 2D isotropic steady-state Ornstein–Uhlenbeck movement
model of Section 5.1.1 (`Sec:SimuStudyOU`) of `arXiv:2505.20151v1` on
`PaperLib.Probability.Diffusion.StationaryOrnsteinUhlenbeck`:

* Covariance kernel `steadyStateOUCov` and increment variance `steadyStateOUIncrementVar`,
  together with the instantaneous quadratic-variation speed limit (`Eq:OUQuadraticvariationSigma`).
* Canonical probability measure `steadyStateOUMeasure`, trajectory process `steadyStateOUProcess`,
  and trajectory law `steadyStateOULaw`.
* Proofs of pathwise continuity, Borel measurability, coordinate independence, 2D Gaussianity,
  stationary marginals `X_j(t) ~ N(z_j, τ^2)`, constant expectation `z`, exact covariance
  structure, the stochastic-process instantaneous speed limit (`Eq:OUQuadraticvariationSigma`),
  the pathwise Langevin integral SDE with `θ = σ^2 / (2 τ^2)`, and ECM survey-count wiring.

## Main declarations

* `Papers.arxiv_2505_20151.steadyStateOUCov`,
  `Papers.arxiv_2505_20151.steadyStateOUIncrementVar`,
  `Papers.arxiv_2505_20151.steadyStateOUCov_increment_eq`,
  `Papers.arxiv_2505_20151.tendsto_steadyStateOUIncrementVar_div`,
  `Papers.arxiv_2505_20151.tendsto_steadyStateOUCov_increment_div`.
* `Papers.arxiv_2505_20151.steadyStateOUMeasure`,
  `Papers.arxiv_2505_20151.steadyStateOUProcess`, `Papers.arxiv_2505_20151.steadyStateOULaw`,
  `Papers.arxiv_2505_20151.isGaussianProcess_steadyStateOUProcess`,
  `Papers.arxiv_2505_20151.hasLaw_steadyStateOUProcess_eval`,
  `Papers.arxiv_2505_20151.integral_steadyStateOUProcess`,
  `Papers.arxiv_2505_20151.covariance_steadyStateOUProcess`,
  `Papers.arxiv_2505_20151.tendsto_steadyStateOUProcess_cov_increment_div`,
  `Papers.arxiv_2505_20151.tendsto_steadyStateOUProcess_var_increment_div`,
  `Papers.arxiv_2505_20151.steadyStateOUProcess_integral_eq`,
  `Papers.arxiv_2505_20151.hasLaw_surveyArrangement_steadyStateOU`.

## Source correspondence

* `arXiv:2505.20151v1`, Section 5.1.1 (`Sec:SimuStudyOU`, `Eq:OUQuadraticvariationSigma`).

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

private lemma indepFun_prod_fst_snd_ou {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ : Measure Ω₁) (ν : Measure Ω₂)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) (Prod.snd : Ω₁ × Ω₂ → Ω₂) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, (measurePreserving_fst (μ := μ) (ν := ν)).map_eq,
    (measurePreserving_snd (μ := μ) (ν := ν)).map_eq]
  simp

private lemma hasGaussianLaw_comp_mp_ou {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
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

private lemma isGaussianProcess_comp_mp_ou {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'} {Y : ℝ → Ω' → ℝ}
    (hY : IsGaussianProcess Y ν) (hmp : MeasurePreserving f μ ν) :
    IsGaussianProcess (fun t ω ↦ Y t (f ω)) μ where
  hasGaussianLaw I :=
    hasGaussianLaw_comp_mp_ou (Y := fun ω' ↦ I.restrict (fun t ↦ Y t ω')) (hY.hasGaussianLaw I) hmp

private lemma isGaussianProcess_const_ou {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasGaussianLaw X P) :
    IsGaussianProcess (fun (_ : ℝ) ω ↦ X ω) P where
  hasGaussianLaw I := by
    let L : ℝ →L[ℝ] (I → ℝ) :=
      { toFun c _ := c
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        cont := continuous_pi fun _ ↦ continuous_id }
    exact hX.map L

private lemma isGaussianProcess_fin2_add_ou {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (z : Fin 2 → ℝ) {Y₁ Y₂ : ℝ → Ω → ℝ}
    (hY₁ : IsGaussianProcess Y₁ P) (hY₂ : IsGaussianProcess Y₂ P)
    (hInd : IndepFun (fun ω t ↦ Y₁ t ω) (fun ω t ↦ Y₂ t ω) P) :
    IsGaussianProcess (fun t ω ↦ ![z 0 + Y₁ t ω, z 1 + Y₂ t ω]) P where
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
    have hL := h12.map L
    have hae : AEMeasurable (fun ω (i : I) ↦ ![z 0 + Y₁ i.1 ω, z 1 + Y₂ i.1 ω]) P :=
      AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ by
        fin_cases j
        · exact aemeasurable_const.add (hY₁.aemeasurable i.1)
        · exact aemeasurable_const.add (hY₂.aemeasurable i.1)
    let c₀ : I → Fin 2 → ℝ := fun _ ↦ z
    have hshift : (fun ω ↦ I.restrict (fun t ↦ ![z 0 + Y₁ t ω, z 1 + Y₂ t ω])) =
        (fun v ↦ c₀ + v) ∘ (L ∘ fun ω ↦ (I.restrict (Y₁ · ω), I.restrict (Y₂ · ω))) := by
      ext ω i j; fin_cases j <;> simp [L, c₀, Finset.restrict_def]
    have hadd_m : Measurable (fun v : I → Fin 2 → ℝ ↦ c₀ + v) := measurable_const_add c₀
    refine ⟨hae, ?_⟩
    change IsGaussian (P.map fun ω ↦ I.restrict (fun t ↦ ![z 0 + Y₁ t ω, z 1 + Y₂ t ω]))
    rw [hshift, ← AEMeasurable.map_map_of_aemeasurable hadd_m.aemeasurable hL.aemeasurable]
    have := hL.isGaussian_map
    infer_instance

private lemma measurable_eval_nnreal_sub_ou (t₀ : ℝ) :
    Measurable (fun (γ : C(ℝ≥0, ℝ)) (t : ℝ) ↦ γ (t - t₀).toNNReal) := by
  apply measurable_pi_iff.mpr; intro t
  exact ContinuousMap.measurable_eval (t - t₀).toNNReal

private noncomputable def mulWienerPathOU (σ : ℝ) (ω : ℕ → C(unitInterval, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u ↦ σ * gluedWienerProcess u ω, continuous_const.mul (continuous_gluedWienerProcess ω)⟩

private lemma measurable_mulWienerPathOU (σ : ℝ) : Measurable (mulWienerPathOU σ) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]; intro u _
  exact measurable_const.mul (measurable_gluedWienerProcess u)

private lemma ouPathwise_glued_eq_duhamel (γ μ σ x₀ : ℝ) (u : ℝ≥0)
    (w : ℕ → C(unitInterval, ℝ)) :
    ornsteinUhlenbeckPathwise γ μ σ x₀ gluedWienerProcess u w =
      μ + ouDuhamelMap γ (x₀ - μ, mulWienerPathOU σ w) u := by
  have h1 := ouDuhamelMap_smul_eq_ornsteinUhlenbeckPathwise γ σ (x₀ - μ)
    (continuous_gluedWienerProcess w) (gluedWienerProcess_zero w) u
  change _ = μ + ouDuhamelMap γ (x₀ - μ, ⟨fun s ↦ σ * gluedWienerProcess s w,
    continuous_const.mul (continuous_gluedWienerProcess w)⟩) u
  rw [h1, ornsteinUhlenbeckPathwise_apply, ornsteinUhlenbeckPathwise_apply, gluedWienerProcess_zero]
  simp only [sub_zero, zero_add]
  ring

private lemma measurable_ouPathwise_glued (γ μ σ x₀ : ℝ) (u : ℝ≥0) :
    Measurable fun w : ℕ → C(unitInterval, ℝ) ↦
      ornsteinUhlenbeckPathwise γ μ σ x₀ gluedWienerProcess u w := by
  simp_rw [ouPathwise_glued_eq_duhamel]
  exact measurable_const.add ((ContinuousMap.measurable_eval u).comp
    ((continuous_ouDuhamelMap γ).measurable.comp
      (measurable_const.prodMk (measurable_mulWienerPathOU σ))))

end Helpers

/-! ### 2. Covariance Kernel and Instantaneous Speed Limit -/

/-- Covariance kernel `δ_{j, k} * τ ^ 2 * exp (-(1 / 2) * (σ ^ 2 / τ ^ 2) * |t - s|)` of an
isotropic 2D steady-state Ornstein–Uhlenbeck process. -/
def steadyStateOUCov (τ σ : ℝ) (j k : Fin 2) (t s : ℝ) : ℝ :=
  if j = k then τ ^ 2 * Real.exp (-(1 / 2) * (σ ^ 2 / τ ^ 2) * |t - s|) else 0

/-- Defining equation for `steadyStateOUCov`. -/
theorem steadyStateOUCov_def (τ σ : ℝ) (j k : Fin 2) (t s : ℝ) :
    steadyStateOUCov τ σ j k t s =
      if j = k then τ ^ 2 * Real.exp (-(1 / 2) * (σ ^ 2 / τ ^ 2) * |t - s|) else 0 := (rfl)

/-- Coordinate increment variance `2 * τ ^ 2 * (1 - exp (-(1 / 2) * (σ ^ 2 / τ ^ 2) * |Δt|))` of a
steady-state Ornstein–Uhlenbeck coordinate over lag `Δt`. -/
def steadyStateOUIncrementVar (τ σ Δt : ℝ) : ℝ :=
  2 * τ ^ 2 * (1 - Real.exp (-(1 / 2) * (σ ^ 2 / τ ^ 2) * |Δt|))

/-- Defining equation for `steadyStateOUIncrementVar`. -/
theorem steadyStateOUIncrementVar_def (τ σ Δt : ℝ) :
    steadyStateOUIncrementVar τ σ Δt =
      2 * τ ^ 2 * (1 - Real.exp (-(1 / 2) * (σ ^ 2 / τ ^ 2) * |Δt|)) := (rfl)

/-- Bilinear increment variance identity linking `steadyStateOUCov` and
`steadyStateOUIncrementVar`. -/
theorem steadyStateOUCov_increment_eq (τ σ : ℝ) (j : Fin 2) (t Δt : ℝ) :
    steadyStateOUCov τ σ j j (t + Δt) (t + Δt) - 2 * steadyStateOUCov τ σ j j (t + Δt) t +
        steadyStateOUCov τ σ j j t t =
      steadyStateOUIncrementVar τ σ Δt := by
  simp only [steadyStateOUCov_def, ↓reduceIte, sub_self, abs_zero, mul_zero, Real.exp_zero,
    mul_one, add_sub_cancel_left, steadyStateOUIncrementVar_def]; ring

/-- Instantaneous speed limit for a steady-state OU process: for `0 < τ`,
`steadyStateOUIncrementVar τ σ Δt / Δt → σ ^ 2` as `Δt → 0⁺`. -/
theorem tendsto_steadyStateOUIncrementVar_div {τ : ℝ} (hτ : 0 < τ) (σ : ℝ) :
    Tendsto (fun Δt : ℝ ↦ steadyStateOUIncrementVar τ σ Δt / Δt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2)) := by
  let c : ℝ := -(1 / 2) * (σ ^ 2 / τ ^ 2)
  have hmul := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    (((hasDerivAt_id' (0 : ℝ)).const_mul c).exp)).const_mul (2 * τ ^ 2))
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hval : 2 * τ ^ 2 * (0 - Real.exp (c * 0) * (c * 1)) = σ ^ 2 := by
    simp only [mul_zero, Real.exp_zero, one_mul, mul_one, zero_sub, c]; field_simp
  rw [hval] at hmul
  refine (hasDerivAt_iff_tendsto_slope_left_right.mp hmul).2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
  simp only [slope_def_field, Pi.sub_apply, mul_zero, Real.exp_zero, sub_self, sub_zero,
    steadyStateOUIncrementVar_def, abs_of_pos hΔt, c, div_eq_inv_mul]

/-- Entrywise `2 × 2` increment covariance limit of a steady-state OU process: for `0 < τ`,
`Cov(X_j(t + Δt) - X_j(t), X_k(t + Δt) - X_k(t)) / Δt → δ_{j, k} * σ ^ 2` as `Δt → 0⁺`. -/
theorem tendsto_steadyStateOUCov_increment_div {τ : ℝ} (hτ : 0 < τ) (σ : ℝ)
    (j k : Fin 2) (t : ℝ) :
    Tendsto (fun Δt : ℝ ↦
        (steadyStateOUCov τ σ j k (t + Δt) (t + Δt) - steadyStateOUCov τ σ j k (t + Δt) t -
          steadyStateOUCov τ σ j k t (t + Δt) + steadyStateOUCov τ σ j k t t) / Δt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if j = k then σ ^ 2 else 0)) := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    refine (tendsto_steadyStateOUIncrementVar_div hτ σ).congr fun Δt ↦ ?_
    congr 1; rw [← steadyStateOUCov_increment_eq τ σ j t Δt]
    have hsymm : steadyStateOUCov τ σ j j t (t + Δt) = steadyStateOUCov τ σ j j (t + Δt) t := by
      simp only [steadyStateOUCov_def, ↓reduceIte, abs_sub_comm]
    rw [hsymm]; ring
  · simp [steadyStateOUCov_def, hjk]

/-! ### 3. Canonical 2D Steady-State OU Stochastic Process -/

/-- Canonical probability measure on `stationaryOU2DSpace` for an isotropic 2D steady-state OU
process with home-range scale `τ` and speed `σ`, i.e. mean-reversion rate `θ = σ ^ 2 / (2 * τ ^ 2)`
and diffusion variance `σ ^ 2`. -/
def steadyStateOUMeasure (τ σ : ℝ) : Measure stationaryOU2DSpace :=
  stationaryOU2DMeasure (σ ^ 2 / (2 * τ ^ 2)) (σ ^ 2 / (2 * τ ^ 2)) (σ ^ 2) (σ ^ 2)

/-- Defining equation for `steadyStateOUMeasure`. -/
theorem steadyStateOUMeasure_def (τ σ : ℝ) :
    steadyStateOUMeasure τ σ =
      stationaryOU2DMeasure (σ ^ 2 / (2 * τ ^ 2)) (σ ^ 2 / (2 * τ ^ 2)) (σ ^ 2) (σ ^ 2) := (rfl)

/-- `steadyStateOUMeasure τ σ` is a probability measure. -/
instance instIsProbabilityMeasure_steadyStateOUMeasure (τ σ : ℝ) :
    IsProbabilityMeasure (steadyStateOUMeasure τ σ) := by
  rw [steadyStateOUMeasure_def]; infer_instance

/-- Canonical 2D steady-state Ornstein–Uhlenbeck trajectory process on `ℝ` starting stationary at
time `t₀` around activity center `z : Fin 2 → ℝ`, built from `stationaryIndependentOU2D`. -/
def steadyStateOUProcess (t₀ : ℝ) (z : Fin 2 → ℝ) (τ σ : ℝ)
    (ω : stationaryOU2DSpace) (t : ℝ) : Fin 2 → ℝ :=
  let y := stationaryIndependentOU2D (σ ^ 2 / (2 * τ ^ 2)) (σ ^ 2 / (2 * τ ^ 2))
    (σ ^ 2) (σ ^ 2) ω (t - t₀).toNNReal
  ![z 0 + y.1, z 1 + y.2]

/-- Defining equation for `steadyStateOUProcess`. -/
theorem steadyStateOUProcess_def (t₀ : ℝ) (z : Fin 2 → ℝ) (τ σ : ℝ)
    (ω : stationaryOU2DSpace) (t : ℝ) :
    steadyStateOUProcess t₀ z τ σ ω t =
      let y := stationaryIndependentOU2D (σ ^ 2 / (2 * τ ^ 2)) (σ ^ 2 / (2 * τ ^ 2))
        (σ ^ 2) (σ ^ 2) ω (t - t₀).toNNReal
      ![z 0 + y.1, z 1 + y.2] := (rfl)

/-- Trajectory pushforward law of `steadyStateOUProcess t₀ z τ σ` on `ℝ → Fin 2 → ℝ`. -/
def steadyStateOULaw (t₀ : ℝ) (z : Fin 2 → ℝ) (τ σ : ℝ) : Measure (ℝ → Fin 2 → ℝ) :=
  (steadyStateOUMeasure τ σ).map (steadyStateOUProcess t₀ z τ σ)

/-- Sample-path continuity of `steadyStateOUProcess t₀ z τ σ ω` in `t : ℝ`. -/
@[fun_prop]
theorem continuous_steadyStateOUProcess (t₀ : ℝ) (z : Fin 2 → ℝ) (τ σ : ℝ)
    (ω : stationaryOU2DSpace) : Continuous (steadyStateOUProcess t₀ z τ σ ω) := by
  rw [continuous_pi_iff]; intro j
  have ht : Continuous fun t : ℝ ↦ (t - t₀).toNNReal :=
    continuous_real_toNNReal.comp (continuous_id.sub continuous_const)
  have hcont_y := (stationaryIndependentOU2D (σ ^ 2 / (2 * τ ^ 2)) (σ ^ 2 / (2 * τ ^ 2))
    (σ ^ 2) (σ ^ 2) ω).continuous.comp ht
  fin_cases j
  · exact continuous_const.add (continuous_fst.comp hcont_y)
  · exact continuous_const.add (continuous_snd.comp hcont_y)

/-- Borel measurability of `steadyStateOUProcess t₀ z τ σ` into `ℝ → Fin 2 → ℝ`. -/
@[fun_prop]
theorem measurable_steadyStateOUProcess (t₀ : ℝ) (z : Fin 2 → ℝ) (τ σ : ℝ) :
    Measurable (steadyStateOUProcess t₀ z τ σ) := by
  apply measurable_pi_iff.mpr; intro t
  apply measurable_pi_iff.mpr; intro j
  have hm := (ContinuousMap.measurable_eval (t - t₀).toNNReal).comp
    (measurable_stationaryIndependentOU2D (σ ^ 2 / (2 * τ ^ 2)) (σ ^ 2 / (2 * τ ^ 2))
      (σ ^ 2) (σ ^ 2))
  fin_cases j
  · exact measurable_const.add (measurable_fst.comp hm)
  · exact measurable_const.add (measurable_snd.comp hm)

/-- `steadyStateOULaw t₀ z τ σ` is a probability measure. -/
instance instIsProbabilityMeasure_steadyStateOULaw (t₀ : ℝ) (z : Fin 2 → ℝ) (τ σ : ℝ) :
    IsProbabilityMeasure (steadyStateOULaw t₀ z τ σ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_steadyStateOUProcess t₀ z τ σ).aemeasurable).mpr inferInstance

/-- Independence of the two coordinate trajectory processes of `steadyStateOUProcess`. -/
theorem indepFun_steadyStateOUProcess_coords (t₀ : ℝ) (z : Fin 2 → ℝ) (τ σ : ℝ) :
    IndepFun (fun ω t ↦ steadyStateOUProcess t₀ z τ σ ω t 0)
      (fun ω t ↦ steadyStateOUProcess t₀ z τ σ ω t 1) (steadyStateOUMeasure τ σ) := by
  have hind := indepFun_stationaryIndependentOU2D_coords (σ ^ 2 / (2 * τ ^ 2))
    (σ ^ 2 / (2 * τ ^ 2)) (σ ^ 2) (σ ^ 2)
  let φ₁ : C(ℝ≥0, ℝ) → (ℝ → ℝ) := fun γ t ↦ z 0 + γ (t - t₀).toNNReal
  let φ₂ : C(ℝ≥0, ℝ) → (ℝ → ℝ) := fun γ t ↦ z 1 + γ (t - t₀).toNNReal
  have hφ₁ : Measurable φ₁ :=
    measurable_pi_iff.mpr fun t ↦ measurable_const.add (ContinuousMap.measurable_eval _)
  have hφ₂ : Measurable φ₂ :=
    measurable_pi_iff.mpr fun t ↦ measurable_const.add (ContinuousMap.measurable_eval _)
  exact hind.comp hφ₁ hφ₂

private lemma isGaussianProcess_stationaryIndependentOU2D_coord (t₀ α₁ α₂ v₁ v₂ : ℝ) :
    IsGaussianProcess (fun (t : ℝ) ω ↦
        (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω (t - t₀).toNNReal).1)
      (stationaryOU2DMeasure α₁ α₂ v₁ v₂) ∧
      IsGaussianProcess (fun (t : ℝ) ω ↦
          (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω (t - t₀).toNNReal).2)
        (stationaryOU2DMeasure α₁ α₂ v₁ v₂) := by
  let P := stationaryOU2DMeasure α₁ α₂ v₁ v₂
  let μ₁ := gaussianReal 0 (Real.toNNReal (v₁ / (2 * α₁)))
  let μ₂ := gaussianReal 0 (Real.toNNReal (v₂ / (2 * α₂)))
  have hmp₁ : MeasurePreserving (fun ω : stationaryOU2DSpace ↦ ω.1.1) P μ₁ :=
    (measurePreserving_fst (μ := μ₁) (ν := μ₂)).comp measurePreserving_fst
  have hmp₂ : MeasurePreserving (fun ω : stationaryOU2DSpace ↦ ω.1.2) P μ₂ :=
    (measurePreserving_snd (μ := μ₁) (ν := μ₂)).comp measurePreserving_fst
  have hmpW₁ : MeasurePreserving (fun ω : stationaryOU2DSpace ↦ ω.2.1) P stdWienerInfinitePi :=
    (measurePreserving_fst (μ := stdWienerInfinitePi) (ν := stdWienerInfinitePi)).comp
      measurePreserving_snd
  have hmpW₂ : MeasurePreserving (fun ω : stationaryOU2DSpace ↦ ω.2.2) P stdWienerInfinitePi :=
    (measurePreserving_snd (μ := stdWienerInfinitePi) (ν := stdWienerInfinitePi)).comp
      measurePreserving_snd
  have hOU₁ : IsGaussianProcess (fun (t : ℝ) ω ↦ ornsteinUhlenbeckPathwise α₁ 0 (Real.sqrt v₁) 0
      gluedWienerProcess (t - t₀).toNNReal ω.2.1) P :=
    isGaussianProcess_comp_mp_ou ((isBrownianReal_gluedWienerProcess
      |>.isGaussianProcess_ornsteinUhlenbeckPathwise α₁ 0 (Real.sqrt v₁) 0).comp_right
      (fun t : ℝ ↦ (t - t₀).toNNReal)) hmpW₁
  have hOU₂ : IsGaussianProcess (fun (t : ℝ) ω ↦ ornsteinUhlenbeckPathwise α₂ 0 (Real.sqrt v₂) 0
      gluedWienerProcess (t - t₀).toNNReal ω.2.2) P :=
    isGaussianProcess_comp_mp_ou ((isBrownianReal_gluedWienerProcess
      |>.isGaussianProcess_ornsteinUhlenbeckPathwise α₂ 0 (Real.sqrt v₂) 0).comp_right
      (fun t : ℝ ↦ (t - t₀).toNNReal)) hmpW₂
  have hG₁ : IsGaussianProcess (fun (_ : ℝ) ω ↦ ω.1.1) P :=
    isGaussianProcess_const_ou hmp₁.hasLaw.hasGaussianLaw
  have hG₂ : IsGaussianProcess (fun (_ : ℝ) ω ↦ ω.1.2) P :=
    isGaussianProcess_const_ou hmp₂.hasLaw.hasGaussianLaw
  have hInd₁ : IndepFun (fun ω : stationaryOU2DSpace ↦ ω.1.1) (fun ω ↦ ω.2.1) P :=
    (indepFun_prod_fst_snd_ou (μ₁.prod μ₂) (stdWienerInfinitePi.prod stdWienerInfinitePi)).comp
      measurable_fst measurable_fst
  have hInd₂ : IndepFun (fun ω : stationaryOU2DSpace ↦ ω.1.2) (fun ω ↦ ω.2.2) P :=
    (indepFun_prod_fst_snd_ou (μ₁.prod μ₂) (stdWienerInfinitePi.prod stdWienerInfinitePi)).comp
      measurable_snd measurable_snd
  refine ⟨⟨fun I ↦ ?_⟩, ⟨fun I ↦ ?_⟩⟩
  · let φ₁ : ℝ → (I → ℝ) := fun x _ ↦ x
    let φ₂ : (ℕ → C(unitInterval, ℝ)) → (I → ℝ) := fun w i ↦
      ornsteinUhlenbeckPathwise α₁ 0 (Real.sqrt v₁) 0 gluedWienerProcess (i.1 - t₀).toNNReal w
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun _ ↦ measurable_id
    have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun i ↦
      measurable_ouPathwise_glued α₁ 0 (Real.sqrt v₁) 0 (i.1 - t₀).toNNReal
    have hIndI : IndepFun (fun ω ↦ φ₁ ω.1.1) (fun ω ↦ φ₂ ω.2.1) P := hInd₁.comp hφ₁ hφ₂
    have hX₁ : HasGaussianLaw (fun ω ↦ φ₁ ω.1.1) P := hG₁.hasGaussianLaw I
    have hX₂ : HasGaussianLaw (fun ω ↦ φ₂ ω.2.1) P := hOU₁.hasGaussianLaw I
    have hpair : HasGaussianLaw (fun ω ↦ (φ₁ ω.1.1, φ₂ ω.2.1)) P :=
      hIndI.hasGaussianLaw hX₁ hX₂
    let L : (I → ℝ) × (I → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun p i := Real.exp (-α₁ * ((i.1 - t₀).toNNReal : ℝ)) * p.1 i + p.2 i
        map_add' x y := by ext i; dsimp; ring
        map_smul' c x := by ext i; dsimp; ring
        cont := continuous_pi fun i ↦ (continuous_const.mul ((continuous_apply i).comp
          continuous_fst)).add ((continuous_apply i).comp continuous_snd) }
    refine (hpair.map L).congr (.of_forall fun ω ↦ ?_)
    ext i
    change Real.exp (-α₁ * ((i.1 - t₀).toNNReal : ℝ)) * ω.1.1 +
        ornsteinUhlenbeckPathwise α₁ 0 (Real.sqrt v₁) 0 gluedWienerProcess (i.1 - t₀).toNNReal
          ω.2.1 =
      (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω (i.1 - t₀).toNNReal).1
    rw [stationaryIndependentOU2D_fst_eq_ornsteinUhlenbeckPathwise]
    simp only [ornsteinUhlenbeckPathwise_apply, sub_zero, zero_add, mul_zero,
      gluedWienerProcess_zero, sub_self]; ring
  · let φ₁ : ℝ → (I → ℝ) := fun x _ ↦ x
    let φ₂ : (ℕ → C(unitInterval, ℝ)) → (I → ℝ) := fun w i ↦
      ornsteinUhlenbeckPathwise α₂ 0 (Real.sqrt v₂) 0 gluedWienerProcess (i.1 - t₀).toNNReal w
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun _ ↦ measurable_id
    have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun i ↦
      measurable_ouPathwise_glued α₂ 0 (Real.sqrt v₂) 0 (i.1 - t₀).toNNReal
    have hIndI : IndepFun (fun ω ↦ φ₁ ω.1.2) (fun ω ↦ φ₂ ω.2.2) P := hInd₂.comp hφ₁ hφ₂
    have hX₁ : HasGaussianLaw (fun ω ↦ φ₁ ω.1.2) P := hG₂.hasGaussianLaw I
    have hX₂ : HasGaussianLaw (fun ω ↦ φ₂ ω.2.2) P := hOU₂.hasGaussianLaw I
    have hpair : HasGaussianLaw (fun ω ↦ (φ₁ ω.1.2, φ₂ ω.2.2)) P :=
      hIndI.hasGaussianLaw hX₁ hX₂
    let L : (I → ℝ) × (I → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun p i := Real.exp (-α₂ * ((i.1 - t₀).toNNReal : ℝ)) * p.1 i + p.2 i
        map_add' x y := by ext i; dsimp; ring
        map_smul' c x := by ext i; dsimp; ring
        cont := continuous_pi fun i ↦ (continuous_const.mul ((continuous_apply i).comp
          continuous_fst)).add ((continuous_apply i).comp continuous_snd) }
    refine (hpair.map L).congr (.of_forall fun ω ↦ ?_)
    ext i
    change Real.exp (-α₂ * ((i.1 - t₀).toNNReal : ℝ)) * ω.1.2 +
        ornsteinUhlenbeckPathwise α₂ 0 (Real.sqrt v₂) 0 gluedWienerProcess (i.1 - t₀).toNNReal
          ω.2.2 =
      (stationaryIndependentOU2D α₁ α₂ v₁ v₂ ω (i.1 - t₀).toNNReal).2
    rw [stationaryIndependentOU2D_snd_eq_ornsteinUhlenbeckPathwise]
    simp only [ornsteinUhlenbeckPathwise_apply, sub_zero, zero_add, mul_zero,
      gluedWienerProcess_zero, sub_self]; ring

/-- `steadyStateOUProcess t₀ z τ σ` is a 2D Gaussian process under `steadyStateOUMeasure τ σ`. -/
theorem isGaussianProcess_steadyStateOUProcess (t₀ : ℝ) (z : Fin 2 → ℝ) (τ σ : ℝ) :
    IsGaussianProcess (fun t ω ↦ steadyStateOUProcess t₀ z τ σ ω t)
      (steadyStateOUMeasure τ σ) := by
  have hgp := isGaussianProcess_stationaryIndependentOU2D_coord t₀ (σ ^ 2 / (2 * τ ^ 2))
    (σ ^ 2 / (2 * τ ^ 2)) (σ ^ 2) (σ ^ 2)
  have hind := (indepFun_stationaryIndependentOU2D_coords (σ ^ 2 / (2 * τ ^ 2))
    (σ ^ 2 / (2 * τ ^ 2)) (σ ^ 2) (σ ^ 2)).comp
    (measurable_eval_nnreal_sub_ou t₀) (measurable_eval_nnreal_sub_ou t₀)
  exact isGaussianProcess_fin2_add_ou z hgp.1 hgp.2 hind

private lemma steadyState_var_param_eq {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    Real.toNNReal (σ ^ 2 / (2 * (σ ^ 2 / (2 * τ ^ 2)))) = NNReal.mk (τ ^ 2) (sq_nonneg τ) := by
  ext; rw [Real.coe_toNNReal _ (by positivity)]
  have hτ_ne : τ ≠ 0 := hτ.ne'; have hσ_ne : σ ≠ 0 := hσ.ne'
  dsimp; field_simp

/-- Stationary one-dimensional Gaussian marginal `X_j(t) ~ N(z_j, τ^2)` of
`steadyStateOUProcess t₀ z τ σ` for `0 < τ` and `0 < σ`. -/
theorem hasLaw_steadyStateOUProcess_eval (t₀ : ℝ) (z : Fin 2 → ℝ) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (t : ℝ) (j : Fin 2) :
    HasLaw (fun ω ↦ steadyStateOUProcess t₀ z τ σ ω t j)
      (gaussianReal (z j) (NNReal.mk (τ ^ 2) (sq_nonneg τ))) (steadyStateOUMeasure τ σ) := by
  let θ := σ ^ 2 / (2 * τ ^ 2)
  have hθ : 0 < θ := by positivity
  have hv : 0 < σ ^ 2 := by positivity
  have hev := hasLaw_stationaryIndependentOU2D_eval hθ hθ hv hv (t - t₀).toNNReal
  have hvar : Real.toNNReal (σ ^ 2 / (2 * θ)) = NNReal.mk (τ ^ 2) (sq_nonneg τ) :=
    steadyState_var_param_eq hτ hσ
  rw [hvar] at hev
  fin_cases j
  · change HasLaw (fun ω ↦ steadyStateOUProcess t₀ z τ σ ω t 0)
      (gaussianReal (z 0) (NNReal.mk (τ ^ 2) (sq_nonneg τ))) (steadyStateOUMeasure τ σ)
    have hcoord := (measurePreserving_fst
      (μ := gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))
      (ν := gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))).hasLaw.comp hev
    simpa [steadyStateOUProcess_def, steadyStateOUMeasure_def, θ, add_zero] using
      gaussianReal_const_add hcoord (z 0)
  · change HasLaw (fun ω ↦ steadyStateOUProcess t₀ z τ σ ω t 1)
      (gaussianReal (z 1) (NNReal.mk (τ ^ 2) (sq_nonneg τ))) (steadyStateOUMeasure τ σ)
    have hcoord := (measurePreserving_snd
      (μ := gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))
      (ν := gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))).hasLaw.comp hev
    simpa [steadyStateOUProcess_def, steadyStateOUMeasure_def, θ, add_zero] using
      gaussianReal_const_add hcoord (z 1)

/-- Constant stationary mean `E[X_j(t)] = z_j` of `steadyStateOUProcess`. -/
theorem integral_steadyStateOUProcess (t₀ : ℝ) (z : Fin 2 → ℝ) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (t : ℝ) (j : Fin 2) :
    ∫ ω, steadyStateOUProcess t₀ z τ σ ω t j ∂(steadyStateOUMeasure τ σ) = z j := by
  rw [(hasLaw_steadyStateOUProcess_eval t₀ z hτ hσ t j).integral_eq, integral_id_gaussianReal]

/-- Exact covariance structure of `steadyStateOUProcess` for `t, s ≥ t₀`:
`Cov(X_j(t), X_k(s)) = steadyStateOUCov τ σ j k t s`. -/
theorem covariance_steadyStateOUProcess (t₀ : ℝ) (z : Fin 2 → ℝ) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) {t s : ℝ} (ht : t₀ ≤ t) (hs : t₀ ≤ s) (j k : Fin 2) :
    cov[fun ω ↦ steadyStateOUProcess t₀ z τ σ ω t j,
        fun ω ↦ steadyStateOUProcess t₀ z τ σ ω s k; steadyStateOUMeasure τ σ] =
      steadyStateOUCov τ σ j k t s := by
  let θ := σ ^ 2 / (2 * τ ^ 2)
  have hθ : 0 < θ := by positivity
  have hv : 0 < σ ^ 2 := by positivity
  have hvar_eq : σ ^ 2 / (2 * θ) = τ ^ 2 := by
    have hτ_ne : τ ≠ 0 := hτ.ne'; have hσ_ne : σ ≠ 0 := hσ.ne'
    dsimp [θ]; field_simp
  have habs_eq : |((s - t₀).toNNReal : ℝ) - ((t - t₀).toNNReal : ℝ)| = |t - s| := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs), Real.coe_toNNReal _ (sub_nonneg.mpr ht),
      show (s - t₀) - (t - t₀) = s - t by ring, abs_sub_comm]
  have hev_fst (r : ℝ) : Integrable (fun ω ↦ (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω
      (r - t₀).toNNReal).1) (steadyStateOUMeasure τ σ) :=
    ((measurePreserving_fst.hasLaw.comp (hasLaw_stationaryIndependentOU2D_eval hθ hθ hv hv
      (r - t₀).toNNReal)).hasGaussianLaw).integrable
  have hev_snd (r : ℝ) : Integrable (fun ω ↦ (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω
      (r - t₀).toNNReal).2) (steadyStateOUMeasure τ σ) :=
    ((measurePreserving_snd.hasLaw.comp (hasLaw_stationaryIndependentOU2D_eval hθ hθ hv hv
      (r - t₀).toNNReal)).hasGaussianLaw).integrable
  fin_cases j <;> fin_cases k
  · change cov[fun ω ↦ z 0 + (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω (t - t₀).toNNReal).1,
        fun ω ↦ z 0 + (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω (s - t₀).toNNReal).1;
        steadyStateOUMeasure τ σ] =
      τ ^ 2 * Real.exp (-(1 / 2) * (σ ^ 2 / τ ^ 2) * |t - s|)
    rw [covariance_const_add_left (hev_fst t), covariance_const_add_right (hev_fst s),
      steadyStateOUMeasure_def,
      covariance_stationaryIndependentOU2D_fst (α₂ := θ) (v₂ := σ ^ 2) hθ hv
        (t - t₀).toNNReal (s - t₀).toNNReal,
      hvar_eq, habs_eq]
    congr 2; dsimp [θ]; ring
  · change cov[fun ω ↦ z 0 + (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω (t - t₀).toNNReal).1,
        fun ω ↦ z 1 + (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω (s - t₀).toNNReal).2;
        steadyStateOUMeasure τ σ] = 0
    rw [covariance_const_add_left (hev_fst t), covariance_const_add_right (hev_snd s)]
    exact covariance_stationaryIndependentOU2D_cross θ θ (σ ^ 2) (σ ^ 2)
      (t - t₀).toNNReal (s - t₀).toNNReal
  · change cov[fun ω ↦ z 1 + (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω (t - t₀).toNNReal).2,
        fun ω ↦ z 0 + (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω (s - t₀).toNNReal).1;
        steadyStateOUMeasure τ σ] = 0
    rw [covariance_const_add_left (hev_snd t), covariance_const_add_right (hev_fst s),
      covariance_comm]
    exact covariance_stationaryIndependentOU2D_cross θ θ (σ ^ 2) (σ ^ 2)
      (s - t₀).toNNReal (t - t₀).toNNReal
  · change cov[fun ω ↦ z 1 + (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω (t - t₀).toNNReal).2,
        fun ω ↦ z 1 + (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω (s - t₀).toNNReal).2;
        steadyStateOUMeasure τ σ] =
      τ ^ 2 * Real.exp (-(1 / 2) * (σ ^ 2 / τ ^ 2) * |t - s|)
    rw [covariance_const_add_left (hev_snd t), covariance_const_add_right (hev_snd s),
      steadyStateOUMeasure_def,
      covariance_stationaryIndependentOU2D_snd (α₁ := θ) (v₁ := σ ^ 2) hθ hv
        (t - t₀).toNNReal (s - t₀).toNNReal,
      hvar_eq, habs_eq]
    congr 2; dsimp [θ]; ring

/-- Entrywise `2 × 2` increment covariance limit (`Eq:OUQuadraticvariationSigma`) on the canonical
stochastic process `steadyStateOUProcess t₀ z τ σ`: for `0 < τ`, `0 < σ`, and `t ≥ t₀`,
`Cov(X_j(t + Δt) - X_j(t), X_k(t + Δt) - X_k(t)) / Δt → δ_{j, k} * σ ^ 2` as `Δt → 0⁺`. -/
theorem tendsto_steadyStateOUProcess_cov_increment_div (t₀ : ℝ) (z : Fin 2 → ℝ) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (j k : Fin 2) {t : ℝ} (ht : t₀ ≤ t) :
    Tendsto (fun Δt : ℝ ↦
        cov[fun ω ↦ steadyStateOUProcess t₀ z τ σ ω (t + Δt) j -
              steadyStateOUProcess t₀ z τ σ ω t j,
            fun ω ↦ steadyStateOUProcess t₀ z τ σ ω (t + Δt) k -
              steadyStateOUProcess t₀ z τ σ ω t k; steadyStateOUMeasure τ σ] / Δt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if j = k then σ ^ 2 else 0)) := by
  refine (tendsto_steadyStateOUCov_increment_div hτ σ j k t).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
  have ht' : t₀ ≤ t + Δt := ht.trans (le_add_of_nonneg_right hΔt.le)
  have hmem (r : ℝ) (c : Fin 2) :
      MemLp (fun ω ↦ steadyStateOUProcess t₀ z τ σ ω r c) 2 (steadyStateOUMeasure τ σ) :=
    ((hasLaw_steadyStateOUProcess_eval t₀ z hτ hσ r c).hasGaussianLaw).memLp_two
  rw [covariance_fun_sub_fun_sub (hmem (t + Δt) j) (hmem t j) (hmem (t + Δt) k) (hmem t k),
    covariance_steadyStateOUProcess t₀ z hτ hσ ht' ht' j k,
    covariance_steadyStateOUProcess t₀ z hτ hσ ht' ht j k,
    covariance_steadyStateOUProcess t₀ z hτ hσ ht ht' j k,
    covariance_steadyStateOUProcess t₀ z hτ hσ ht ht j k]

/-- Coordinate increment variance speed limit (`Eq:OUQuadraticvariationSigma`) on the canonical
stochastic process `steadyStateOUProcess t₀ z τ σ`: for `0 < τ`, `0 < σ`, and `t ≥ t₀`,
`Var[X_j(t + Δt) - X_j(t)] / Δt → σ ^ 2` as `Δt → 0⁺`. -/
theorem tendsto_steadyStateOUProcess_var_increment_div (t₀ : ℝ) (z : Fin 2 → ℝ) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (j : Fin 2) {t : ℝ} (ht : t₀ ≤ t) :
    Tendsto (fun Δt : ℝ ↦
        Var[fun ω ↦ steadyStateOUProcess t₀ z τ σ ω (t + Δt) j -
            steadyStateOUProcess t₀ z τ σ ω t j; steadyStateOUMeasure τ σ] / Δt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2)) := by
  have hcov := tendsto_steadyStateOUProcess_cov_increment_div t₀ z hτ hσ j j ht
  simp only [↓reduceIte] at hcov
  refine hcov.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt _
  have hmem (r : ℝ) :
      MemLp (fun ω ↦ steadyStateOUProcess t₀ z τ σ ω r j) 2 (steadyStateOUMeasure τ σ) :=
    ((hasLaw_steadyStateOUProcess_eval t₀ z hτ hσ r j).hasGaussianLaw).memLp_two
  have hself : cov[fun ω ↦ steadyStateOUProcess t₀ z τ σ ω (t + Δt) j -
        steadyStateOUProcess t₀ z τ σ ω t j,
      fun ω ↦ steadyStateOUProcess t₀ z τ σ ω (t + Δt) j -
        steadyStateOUProcess t₀ z τ σ ω t j; steadyStateOUMeasure τ σ] =
      Var[fun ω ↦ steadyStateOUProcess t₀ z τ σ ω (t + Δt) j -
        steadyStateOUProcess t₀ z τ σ ω t j; steadyStateOUMeasure τ σ] :=
    covariance_self ((hmem (t + Δt)).sub (hmem t)).aemeasurable
  rw [hself]

/-- Pathwise Langevin integral SDE satisfied by `steadyStateOUProcess t₀ z τ σ` for `0 ≤ σ` and
`t ≥ t₀`, with mean-reversion rate `θ = σ ^ 2 / (2 * τ ^ 2)` around activity center `z`. -/
theorem steadyStateOUProcess_integral_eq (t₀ : ℝ) (z : Fin 2 → ℝ) (τ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (ω : stationaryOU2DSpace) {t : ℝ} (ht : t₀ ≤ t) (j : Fin 2) :
    steadyStateOUProcess t₀ z τ σ ω t j =
      steadyStateOUProcess t₀ z τ σ ω t₀ j -
        (σ ^ 2 / (2 * τ ^ 2)) * (∫ s in t₀..t, (steadyStateOUProcess t₀ z τ σ ω s j - z j)) +
        σ * gluedWienerProcess (t - t₀).toNNReal (if j = 0 then ω.2.1 else ω.2.2) := by
  let θ := σ ^ 2 / (2 * τ ^ 2)
  let u := (t - t₀).toNNReal
  have hu : (u : ℝ) = t - t₀ := Real.coe_toNNReal _ (sub_nonneg.mpr ht)
  have hsde := stationaryIndependentOU2D_integral_eq θ θ (σ ^ 2) (σ ^ 2) ω u
  have hsqrt : Real.sqrt (σ ^ 2) = σ := Real.sqrt_sq hσ
  have hshift (g : ℝ → ℝ) : ∫ s in t₀..t, g (s - t₀) = ∫ r in (0 : ℝ)..(u : ℝ), g r := by
    rw [intervalIntegral.integral_comp_sub_right g t₀, sub_self, hu]
  fin_cases j
  · change steadyStateOUProcess t₀ z τ σ ω t 0 = steadyStateOUProcess t₀ z τ σ ω t₀ 0 -
        θ * (∫ s in t₀..t, (steadyStateOUProcess t₀ z τ σ ω s 0 - z 0)) +
        σ * gluedWienerProcess (t - t₀).toNNReal ω.2.1
    have hint : ∫ s in t₀..t, (steadyStateOUProcess t₀ z τ σ ω s 0 - z 0) =
        ∫ s in t₀..t, (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω (s - t₀).toNNReal).1 :=
      intervalIntegral.integral_congr fun s _ ↦ by simp [steadyStateOUProcess_def, θ]
    have h0 : steadyStateOUProcess t₀ z τ σ ω t₀ 0 = z 0 + ω.1.1 := by
      simp [steadyStateOUProcess_def]
    have ht_eq : steadyStateOUProcess t₀ z τ σ ω t 0 =
        z 0 + (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω u).1 := rfl
    rw [hint, h0, ht_eq, hshift fun r ↦
      (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω r.toNNReal).1, hsde.1, hsqrt]
    ring
  · change steadyStateOUProcess t₀ z τ σ ω t 1 = steadyStateOUProcess t₀ z τ σ ω t₀ 1 -
        θ * (∫ s in t₀..t, (steadyStateOUProcess t₀ z τ σ ω s 1 - z 1)) +
        σ * gluedWienerProcess (t - t₀).toNNReal ω.2.2
    have hint : ∫ s in t₀..t, (steadyStateOUProcess t₀ z τ σ ω s 1 - z 1) =
        ∫ s in t₀..t, (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω (s - t₀).toNNReal).2 :=
      intervalIntegral.integral_congr fun s _ ↦ by simp [steadyStateOUProcess_def, θ]
    have h0 : steadyStateOUProcess t₀ z τ σ ω t₀ 1 = z 1 + ω.1.2 := by
      simp [steadyStateOUProcess_def]
    have ht_eq : steadyStateOUProcess t₀ z τ σ ω t 1 =
        z 1 + (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω u).2 := rfl
    rw [hint, h0, ht_eq, hshift fun r ↦
      (stationaryIndependentOU2D θ θ (σ ^ 2) (σ ^ 2) ω r.toNNReal).2, hsde.2, hsqrt]
    ring

/-- For `N` i.i.d. steady-state 2D OU individuals on `(Fin N → stationaryOU2DSpace)` under the
product measure `Measure.pi (fun _ ↦ steadyStateOUMeasure τ σ)`, `surveyArrangement` follows
`ecmMeasure N (trajectoryPathSimplex (steadyStateOULaw t₀ z τ σ) t A hA_meas hA_disj hA_univ)`. -/
theorem hasLaw_surveyArrangement_steadyStateOU {n N : ℕ} {m : Fin n → ℕ} (t₀ : ℝ)
    (z : Fin 2 → ℝ) (τ σ : ℝ) (t : Fin n → ℝ) (A : (k : Fin n) → Fin (m k) → Set (Fin 2 → ℝ))
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ) :
    HasLaw (surveyArrangement (fun (j : Fin N) ω ↦ steadyStateOUProcess t₀ z τ σ (ω j)) t A)
      (ecmMeasure N (trajectoryPathSimplex (steadyStateOULaw t₀ z τ σ) t A
        hA_meas hA_disj hA_univ))
      (Measure.pi fun _ : Fin N ↦ steadyStateOUMeasure τ σ) := by
  let P := Measure.pi fun _ : Fin N ↦ steadyStateOUMeasure τ σ
  have hind : iIndepFun (fun (j : Fin N) ω ↦ steadyStateOUProcess t₀ z τ σ (ω j)) P :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ ↦ steadyStateOUProcess t₀ z τ σ) fun _ ↦ measurable_steadyStateOUProcess t₀ z τ σ
  have hlaw : ∀ j : Fin N, HasLaw (fun ω ↦ steadyStateOUProcess t₀ z τ σ (ω j))
      (steadyStateOULaw t₀ z τ σ) P := fun j ↦
    (HasLaw.mk (measurable_steadyStateOUProcess t₀ z τ σ).aemeasurable rfl).fun_comp
      (measurePreserving_eval (fun _ : Fin N ↦ steadyStateOUMeasure τ σ) j).hasLaw
  exact hasLaw_surveyArrangement_ecmMeasure t A hA_meas hA_disj hA_univ hind hlaw

end Papers.arxiv_2505_20151

end

end
