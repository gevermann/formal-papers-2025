module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2511_03353.GaussianLargeAlpha
public import Papers.arxiv_2511_03353.GaussianSmallAlpha
public import Papers.arxiv_2511_03353.PeriodicApproximation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact

/-!
# Main Local Optimality Results (Proposition 3.1, Theorem 1, and Theorem 2)

Formalization of the main theorems of `arXiv:2511.03353v1`
(`localopt_with_CM_all.tex`):
- Proposition 3.1 (`prop:Gaussian_Quantitative`, `QuantitativeAlphaLarge`,
  `QuantitativeAlphaSmall`): `exists_gaussian_quantitative_bounds`.
- Theorem 1 (`theo:Local1`, `eq:Theorem1`): local optimality of the hexagonal lattice `A₂`
  for Gaussian potentials, both uniformly over compact subsets of `(0, ∞)`
  (`hexagonal_local_optimal_gaussian_compact`) and for individual `α > 0`
  (`hexagonal_local_optimal_gaussian`).
- Section 3.3 (Claims 3.9–3.10 and Step 3): `integral_large_alpha_cmsd_lb`
  (`eq:LargeAlphaSelection`), `integral_small_alpha_cmsd_lb` (`claim:epsilon_smallapha`,
  with the `\alpha⁻¹` small-`α` error kernel derived in its proof and used in Step 3),
  and `exists_cmsd_periodic_lb` (`LBFamily`).
- Theorem 2 (`theo:Family`, `eq:theofamily`, `condiF`): local optimality of `A₂` for every
  c.m.s.d. potential (`hexagonal_local_optimal_cmsd`) and uniform local optimality over
  families satisfying `(condiF)` (`hexagonal_uniform_local_optimal_cmsd`).

All proofs use standard Lean axioms.

## Source Notes

See `README.md#formalization-notes`. In Claim 3.10 (`claim:epsilon_smallapha`,
`localopt_with_CM_all.tex:1295`), the displayed equation prints `e^{-\pi r_*² / (2α)}` in the
second integral while the proof (`L1307`, `L1312`) and Step 3 (`L1326`) derive and use `α⁻¹`;
`integral_small_alpha_cmsd_lb` formalizes the `α⁻¹` bound proved in the paper.
-/

public section

namespace Papers.arxiv_2511_03353

open MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal ENNReal

/-! ### Part 1: Proposition 3.1 and Theorem 1 (Gaussian Local Optimality) -/

section GaussianMainResults

private lemma ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ δ : ℝ, 0 < δ → a ≤ b + (δ : EReal)) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | top =>
    cases b with
    | bot =>
      have h1 := h 1 one_pos
      rw [EReal.bot_add] at h1
      exact absurd h1 (by simp)
    | top => exact le_rfl
    | coe y =>
      have h1 := h 1 one_pos
      rw [← EReal.coe_add, top_le_iff] at h1
      exact absurd h1 (EReal.coe_ne_top _)
  | coe x =>
    cases b with
    | bot =>
      have h1 := h 1 one_pos
      rw [EReal.bot_add, le_bot_iff] at h1
      exact absurd h1 (EReal.coe_ne_bot _)
    | top => exact le_top
    | coe y =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have h1 := h δ hδ
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      exact h1

private lemma configEnergy_le_of_periodic_le {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    {ε : ℝ} (hε_lt : ε < rStar / 2)
    (hper : ∀ {N : ℕ}, 0 < N → ∀ {q : hexSubmodule → EuclideanSpace ℝ (Fin 2)},
      IsLatticePeriodic N q → (∀ x : hexSubmodule, ‖q x‖ ≤ ε) →
        configEnergy f (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ≤
          configEnergy f (perturbedLattice q))
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ ε) :
    configEnergy f (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ≤
      configEnergy f (perturbedLattice p) := by
  refine ereal_le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨N, q, hN, hq_per, _, hq_bd, hq_le⟩ :=
    exists_periodic_configEnergy_le hf hε_lt hp hδ
  exact (hper hN hq_per hq_bd).trans hq_le

private lemma configEnergy_le_of_toReal_sub_nonneg {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    {N : ℕ} (hN : 0 < N) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp_per : IsLatticePeriodic N p) {M : ℝ} (hM_lt : M < rStar / 2)
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M)
    (hdiff : 0 ≤ (configEnergy f (perturbedLattice p)).toReal -
      (configEnergy f (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal) :
    configEnergy f (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ≤
      configEnergy f (perturbedLattice p) := by
  have hp_eq := configEnergy_perturbedLattice_eq_integral_gaussianEnergy hf hint hN hp_per hM_lt hp
  have h0_eq := configEnergy_perturbedLattice_eq_integral_gaussianEnergy hf hint (N := 1) one_pos
    (p := 0) (fun _ _ ↦ rfl) (M := 0) (by positivity [rStar_pos]) (fun _ ↦ by simp)
  rw [perturbedLattice_zero] at h0_eq
  rw [hp_eq, h0_eq, EReal.toReal_coe, EReal.toReal_coe] at hdiff
  rw [hp_eq, h0_eq, EReal.coe_le_coe_iff]
  linarith

private lemma integrableOn_mul_gaussianPot_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun r : ℝ ↦ r * gaussianPot α r) (Set.Ioi (1 : ℝ)) volume := by
  have hcmsd := isCMSDPotential_gaussianPot hα.le
  rw [integrableOn_mul_iff_bernsteinMeasure hcmsd, bernsteinMeasure_gaussianPot hα.le]
  have hne : Real.toNNReal α ≠ 0 := by
    intro h0
    have hcoe : ((Real.toNNReal α : ℝ≥0) : ℝ) = 0 := by rw [h0, NNReal.coe_zero]
    rw [Real.coe_toNNReal α hα.le] at hcoe
    linarith
  refine ⟨by simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne], ?_⟩
  exact (integrable_dirac (by simp)).integrableOn

/-- Proposition 3.1 (`prop:Gaussian_Quantitative`, `QuantitativeAlphaLarge`,
`QuantitativeAlphaSmall`): there exist a threshold `αL ≥ 1` and a constant `c > 0` such that
every `N A₂`-periodic perturbation satisfies quantitative coercive lower bounds on
`E_α(A₂ + p) - E_α(A₂)` for both `α ≥ αL` (in terms of `firstShellSize N p`) and
`0 < α ≤ αL` (in terms of `spectralSize N p`). -/
theorem exists_gaussian_quantitative_bounds :
    ∃ αL ≥ (1 : ℝ), ∃ c > 0,
      αL⁻¹ ≤ rStar / 20 ∧
      c * Real.exp (-(2 * Real.pi / αL) * rStar ^ 2) ≤ rStar / 20 ∧
      ∀ {N : ℕ}, 0 < N → ∀ {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}, IsLatticePeriodic N p →
        (∀ α ≥ αL, (∀ x : hexSubmodule, ‖p x‖ ≤ α⁻¹) →
          c * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p ≤
            (gaussianEnergy α (perturbedLattice p)).toReal -
              (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ∧
        (∀ α, 0 < α → α ≤ αL →
          (∀ x : hexSubmodule, ‖p x‖ ≤ c * Real.exp (-(2 * Real.pi / α) * rStar ^ 2)) →
          c * Real.exp (-(Real.pi / α) * rStar ^ 2) * spectralSize N p ≤
            (gaussianEnergy α (perturbedLattice p)).toReal -
              (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal) := by
  obtain ⟨αL, hαL_ge1, cL, hcL_pos, _, _, hαL_inv, hLarge⟩ := exists_large_alpha_bounds
  obtain ⟨cS, hcS_pos, _, _, hcS_cap, hSmall⟩ := exists_small_alpha_bounds αL hαL_ge1
  let c : ℝ := min cL cS
  have hc_pos : 0 < c := lt_min hcL_pos hcS_pos
  have hc_le_L : c ≤ cL := min_le_left _ _
  have hc_le_S : c ≤ cS := min_le_right _ _
  have hc_cap : c * Real.exp (-(2 * Real.pi / αL) * rStar ^ 2) ≤ rStar / 20 :=
    (mul_le_mul_of_nonneg_right hc_le_S (Real.exp_pos _).le).trans hcS_cap
  refine ⟨αL, hαL_ge1, c, hc_pos, hαL_inv, hc_cap, ?_⟩
  intro N hN p hp_per
  refine ⟨fun α hα hp_bd ↦ ?_, fun α hα hα_le hp_bd ↦ ?_⟩
  · have h1 := (hLarge α hα hN hp_per).1 hp_bd
    have h2 : c * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p ≤
        cL * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc_le_L (Real.exp_pos _).le)
        (firstShellSize_nonneg N p)
    exact h2.trans h1
  · have hp_bdS : ∀ x : hexSubmodule,
        ‖p x‖ ≤ cS * Real.exp (-(2 * Real.pi / α) * rStar ^ 2) := fun x ↦
      (hp_bd x).trans (mul_le_mul_of_nonneg_right hc_le_S (Real.exp_pos _).le)
    have h1 := (hSmall α hα hα_le hN hp_per).1 hp_bdS
    have h2 : c * Real.exp (-(Real.pi / α) * rStar ^ 2) * spectralSize N p ≤
        cS * Real.exp (-(Real.pi / α) * rStar ^ 2) * spectralSize N p :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc_le_S (Real.exp_pos _).le)
        (spectralSize_nonneg N p)
    exact h2.trans h1

/-- Theorem 1 (`theo:Local1`, uniform version on compact subsets): for any compact subset
`K ⊆ (0, ∞)`, there exists `ε > 0` such that for every `α ∈ K` and every perturbation `p` of
`A₂` with `‖p x‖ ≤ ε` for all `x ∈ A₂` (equivalently `BddAbove` and `perturbationNorm p ≤ ε`
by `bounded_and_perturbationNorm_le_iff`), `E_α(A₂) ≤ E_α(A₂ + p)`. -/
theorem hexagonal_local_optimal_gaussian_compact {K : Set ℝ} (hK : IsCompact K)
    (hK_pos : K ⊆ Set.Ioi (0 : ℝ)) :
    ∃ ε > 0, ∀ α ∈ K, ∀ p : hexSubmodule → EuclideanSpace ℝ (Fin 2),
      (∀ x : hexSubmodule, ‖p x‖ ≤ ε) →
        gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ≤
          gaussianEnergy α (perturbedLattice p) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h ↦ absurd h (Set.notMem_empty _)⟩
  obtain ⟨αmin, hαmin_mem, hαmin_min⟩ := hK.exists_isMinOn hKne continuousOn_id
  obtain ⟨αmax, hαmax_mem, hαmax_max⟩ := hK.exists_isMaxOn hKne continuousOn_id
  have hαmin_pos : 0 < αmin := hK_pos hαmin_mem
  have hαmax_pos : 0 < αmax := hK_pos hαmax_mem
  obtain ⟨αL, _, c, hc_pos, _, _, hQ⟩ := exists_gaussian_quantitative_bounds
  let ε : ℝ := min (min (rStar / 20) αmax⁻¹)
    (c * Real.exp (-(2 * Real.pi / αmin) * rStar ^ 2))
  have hε_pos : 0 < ε := lt_min (lt_min (by positivity [rStar_pos]) (inv_pos.mpr hαmax_pos))
    (by positivity)
  have hε_le20 : ε ≤ rStar / 20 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_lt : ε < rStar / 2 := hε_le20.trans_lt (by linarith [rStar_pos])
  refine ⟨ε, hε_pos, fun α hαK p hp ↦ ?_⟩
  have hα_pos : 0 < α := hK_pos hαK
  have hα_ge : αmin ≤ α := hαmin_min hαK
  have hα_le : α ≤ αmax := hαmax_max hαK
  rw [gaussianEnergy_def, gaussianEnergy_def]
  refine configEnergy_le_of_periodic_le (isCMSDPotential_gaussianPot hα_pos.le) hε_lt ?_ hp
  intro N hN q hq_per hq_bd
  refine configEnergy_le_of_toReal_sub_nonneg (isCMSDPotential_gaussianPot hα_pos.le)
    (integrableOn_mul_gaussianPot_Ioi hα_pos) hN hq_per hε_lt hq_bd ?_
  rw [← gaussianEnergy_def, ← gaussianEnergy_def]
  by_cases hge : αL ≤ α
  · have hq_inv : ∀ x : hexSubmodule, ‖q x‖ ≤ α⁻¹ := fun x ↦
      (hq_bd x).trans (((min_le_left _ _).trans (min_le_right _ _)).trans
        (inv_anti₀ hα_pos hα_le))
    have hlb := (hQ hN hq_per).1 α hge hq_inv
    exact (by positivity [firstShellSize_nonneg N q] :
      0 ≤ c * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N q).trans hlb
  · push Not at hge
    have hq_exp : ∀ x : hexSubmodule,
        ‖q x‖ ≤ c * Real.exp (-(2 * Real.pi / α) * rStar ^ 2) := fun x ↦ by
      refine (hq_bd x).trans ((min_le_right _ _).trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc_pos.le
      have hdiv : 2 * Real.pi / α ≤ 2 * Real.pi / αmin :=
        div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) hαmin_pos hα_ge
      nlinarith [sq_nonneg rStar]
    have hlb := (hQ hN hq_per).2 α hα_pos hge.le hq_exp
    exact (by positivity [spectralSize_nonneg N q] :
      0 ≤ c * Real.exp (-(Real.pi / α) * rStar ^ 2) * spectralSize N q).trans hlb

/-- Theorem 1 (`theo:Local1`, `eq:Theorem1`): for every `α > 0`, there exists `ε > 0` such
that `E_α(A₂) ≤ E_α(A₂ + p)` for every perturbation `p` with `‖p x‖ ≤ ε` for all `x ∈ A₂`. -/
theorem hexagonal_local_optimal_gaussian {α : ℝ} (hα : 0 < α) :
    ∃ ε > 0, ∀ p : hexSubmodule → EuclideanSpace ℝ (Fin 2), (∀ x : hexSubmodule, ‖p x‖ ≤ ε) →
      gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ≤
        gaussianEnergy α (perturbedLattice p) := by
  obtain ⟨ε, hε, hopt⟩ := hexagonal_local_optimal_gaussian_compact (K := {α})
    isCompact_singleton (by simpa using hα)
  exact ⟨ε, hε, fun p hp ↦ hopt α rfl p hp⟩

end GaussianMainResults

/-! ### Part 2: Section 3.3 — Claims 3.8–3.9, Step 3 (`LBFamily`), and Theorem 2 -/

section CMSDMainResults

/-- Numerator in condition `(condiF)` of Theorem 2 (`theo:Family`):
`∫_{[α₁, ∞)} exp (-π α r_*² / 2) dW_f(α) + ∫_{(0, α₀)} α⁻¹ dW_f(α)`. -/
noncomputable def cmsdTail (f : ℝ → ℝ) (α₀ α₁ : ℝ≥0) : ℝ :=
  (∫ α in Set.Ici α₁, Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)
    ∂(bernsteinMeasure f)) +
  (∫ α in Set.Ioo (0 : ℝ≥0) α₀, ((α : ℝ))⁻¹ ∂(bernsteinMeasure f))

theorem cmsdTail_def (f : ℝ → ℝ) (α₀ α₁ : ℝ≥0) :
    cmsdTail f α₀ α₁ =
      (∫ α in Set.Ici α₁, Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)
        ∂(bernsteinMeasure f)) +
      (∫ α in Set.Ioo (0 : ℝ≥0) α₀, ((α : ℝ))⁻¹ ∂(bernsteinMeasure f)) := by rfl

/-- Denominator in condition `(condiF)` of Theorem 2 (`theo:Family`):
`∫_{[1, ∞)} exp (-π α r_*²) dW_f(α) + ∫_{(0, 1)} exp (-π r_*² / α) dW_f(α)`. -/
noncomputable def cmsdCore (f : ℝ → ℝ) : ℝ :=
  (∫ α in Set.Ici (1 : ℝ≥0), Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
    ∂(bernsteinMeasure f)) +
  (∫ α in Set.Ioo (0 : ℝ≥0) 1, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
    ∂(bernsteinMeasure f))

theorem cmsdCore_def (f : ℝ → ℝ) :
    cmsdCore f =
      (∫ α in Set.Ici (1 : ℝ≥0), Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
        ∂(bernsteinMeasure f)) +
      (∫ α in Set.Ioo (0 : ℝ≥0) 1, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
        ∂(bernsteinMeasure f)) := by rfl

private lemma integrable_gaussianEnergy_sub_bernsteinMeasure {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    {N : ℕ} (hN : 0 < N) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp_per : IsLatticePeriodic N p) (hp20 : ∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) :
    Integrable (fun α : ℝ≥0 ↦
      (gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
        (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
      (bernsteinMeasure f) := by
  have hM_lt : rStar / 20 < rStar / 2 := by linarith [rStar_pos]
  have h1 := integrable_gaussianEnergy_toReal_of_periodic hf hint hN hp_per hM_lt hp20
  have h0 := integrable_gaussianEnergy_toReal_of_periodic hf hint (N := 1) one_pos
    (p := 0) (fun _ _ ↦ rfl) (M := 0) (by positivity [rStar_pos]) (fun _ ↦ by simp)
  rw [perturbedLattice_zero] at h0
  exact h1.sub h0

private lemma integrable_exp_neg_mul_bernsteinMeasure {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun α : ℝ≥0 ↦ Real.exp (-a * (α : ℝ))) (bernsteinMeasure f) := by
  have hr : 0 < Real.sqrt (a / Real.pi) := Real.sqrt_pos.mpr (div_pos ha Real.pi_pos)
  have hint := (representsGaussianMixture_bernsteinMeasure hf).1 (Real.sqrt (a / Real.pi)) hr
  refine hint.congr (Filter.Eventually.of_forall fun α ↦ ?_)
  dsimp only
  rw [gaussianPot_def, Real.sq_sqrt (div_nonneg ha.le Real.pi_pos.le)]
  congr 1; field_simp [Real.pi_pos.ne']

private lemma integrableOn_exp_neg_div_bernsteinMeasure {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (b : ℝ≥0) :
    IntegrableOn (fun α : ℝ≥0 ↦ Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2))
      (Set.Ioo (0 : ℝ≥0) b) (bernsteinMeasure f) := by
  have hdom : IntegrableOn (fun α : ℝ≥0 ↦ Real.exp (Real.pi * (b : ℝ) * rStar ^ 2) *
      Real.exp (-(Real.pi * rStar ^ 2) * (α : ℝ))) (Set.Ioo (0 : ℝ≥0) b) (bernsteinMeasure f) :=
    ((integrable_exp_neg_mul_bernsteinMeasure hf (by positivity [Real.pi_pos, rStar_pos])).const_mul
      _).integrableOn
  refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun α hα ↦ ?_)
  · exact (Real.measurable_exp.comp
      (((measurable_const.div NNReal.continuous_coe.measurable).neg).mul
        measurable_const)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    have h1 : Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hαp : 0 < (α : ℝ) := NNReal.coe_pos.mpr hα.1
      have : 0 ≤ (Real.pi / (α : ℝ)) * rStar ^ 2 := by positivity [Real.pi_pos, rStar_pos]
      linarith
    have h2 : (1 : ℝ) ≤ Real.exp (Real.pi * (b : ℝ) * rStar ^ 2 +
        -(Real.pi * rStar ^ 2) * (α : ℝ)) := by
      rw [Real.one_le_exp_iff]
      have hαb : (α : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hα.2.le
      have hpr : 0 ≤ Real.pi * rStar ^ 2 := by positivity [Real.pi_pos]
      nlinarith
    exact h1.trans h2

private lemma integrableOn_inv_Ioo_bernsteinMeasure {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume) (b : ℝ≥0) :
    IntegrableOn (fun α : ℝ≥0 ↦ ((α : ℝ))⁻¹) (Set.Ioo (0 : ℝ≥0) b) (bernsteinMeasure f) := by
  have h1 := ((integrableOn_mul_iff_bernsteinMeasure hf).mp hint).2
  have h2 : IntegrableOn (fun α : ℝ≥0 ↦ ((α : ℝ))⁻¹) (Set.Ioo (1 : ℝ≥0) b)
      (bernsteinMeasure f) := by
    have hdom : IntegrableOn (fun α : ℝ≥0 ↦ Real.exp (Real.pi * (b : ℝ) * rStar ^ 2) *
        Real.exp (-(Real.pi * rStar ^ 2) * (α : ℝ))) (Set.Ioo (1 : ℝ≥0) b)
        (bernsteinMeasure f) :=
      ((integrable_exp_neg_mul_bernsteinMeasure hf
        (by positivity [Real.pi_pos, rStar_pos])).const_mul _).integrableOn
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun α hα ↦ ?_)
    · exact (measurable_inv.comp NNReal.continuous_coe.measurable).aestronglyMeasurable
    · have hα1 : (1 : ℝ) < (α : ℝ) := by exact_mod_cast hα.1
      have hαb : (α : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hα.2.le
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), ← Real.exp_add]
      have hinv_le : ((α : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα1.le
      have hexp_ge : (1 : ℝ) ≤ Real.exp (Real.pi * (b : ℝ) * rStar ^ 2 +
          -(Real.pi * rStar ^ 2) * (α : ℝ)) := by
        rw [Real.one_le_exp_iff]
        have hpr : 0 ≤ Real.pi * rStar ^ 2 := by positivity [Real.pi_pos]
        nlinarith
      exact hinv_le.trans hexp_ge
  have hsub : Set.Ioo (0 : ℝ≥0) b ⊆ Set.Ioc (0 : ℝ≥0) 1 ∪ Set.Ioo (1 : ℝ≥0) b := fun α hα ↦ by
    rcases le_or_gt α 1 with hle | hgt
    · exact Or.inl ⟨hα.1, hle⟩
    · exact Or.inr ⟨hgt, hα.2⟩
  exact (h1.union h2).mono_set hsub

/-- Nonnegativity of `cmsdTail`. -/
theorem cmsdTail_nonneg (f : ℝ → ℝ) (α₀ α₁ : ℝ≥0) : 0 ≤ cmsdTail f α₀ α₁ := by
  rw [cmsdTail_def]
  exact add_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (integral_nonneg fun _ ↦ inv_nonneg.mpr (NNReal.coe_nonneg _))

/-- Nonnegativity of `cmsdCore`. -/
theorem cmsdCore_nonneg (f : ℝ → ℝ) : 0 ≤ cmsdCore f := by
  rw [cmsdCore_def]
  exact add_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- Monotonicity of `cmsdTail` in `(α₀, α₁)`: decreasing `α₀` and increasing `α₁` decreases
`cmsdTail`. -/
theorem cmsdTail_mono {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    {α₀ β₀ α₁ β₁ : ℝ≥0} (h₀ : β₀ ≤ α₀) (h₁ : α₁ ≤ β₁) :
    cmsdTail f β₀ β₁ ≤ cmsdTail f α₀ α₁ := by
  rw [cmsdTail_def, cmsdTail_def]
  have hint_hi : IntegrableOn
      (fun α : ℝ≥0 ↦ Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2))
      (Set.Ici α₁) (bernsteinMeasure f) := by
    have h := (integrable_exp_neg_mul_bernsteinMeasure hf
      (a := Real.pi * rStar ^ 2 / 2) (by positivity [Real.pi_pos, rStar_pos])).integrableOn
      (s := Set.Ici α₁)
    exact h.congr_fun (fun α _ ↦ by dsimp only; congr 1; ring) measurableSet_Ici
  have h1 := setIntegral_mono_set hint_hi
    (Filter.Eventually.of_forall fun α ↦ (Real.exp_pos _).le)
    (ae_of_all _ fun _ h ↦ Set.Ici_subset_Ici.mpr h₁ h)
  have h2 := setIntegral_mono_set (integrableOn_inv_Ioo_bernsteinMeasure hf hint α₀)
    (Filter.Eventually.of_forall fun α ↦ inv_nonneg.mpr (NNReal.coe_nonneg α))
    (ae_of_all _ fun _ h ↦ Set.Ioo_subset_Ioo_right h₀ h)
  linarith

/-- Denominator comparison (Section 3.3, Step 3, `L1346`): for any threshold `αL ≥ 1`,
`cmsdCore f ≤ ∫_{[αL, ∞)} exp (-π α r_*²) dW_f + ∫_{(0, αL)} exp (-π r_*² / α) dW_f`. -/
theorem cmsdCore_le_threshold {f : ℝ → ℝ} (hf : IsCMSDPotential f) {αL : ℝ≥0} (hαL : 1 ≤ αL) :
    cmsdCore f ≤
      (∫ α in Set.Ici αL, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2) ∂(bernsteinMeasure f)) +
      (∫ α in Set.Ioo (0 : ℝ≥0) αL, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
        ∂(bernsteinMeasure f)) := by
  rw [cmsdCore_def]
  have hint_exp : Integrable (fun α : ℝ≥0 ↦ Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2))
      (bernsteinMeasure f) := by
    refine (integrable_exp_neg_mul_bernsteinMeasure hf (a := Real.pi * rStar ^ 2)
      (by positivity [Real.pi_pos, rStar_pos])).congr (Filter.Eventually.of_forall fun α ↦ ?_)
    dsimp only; congr 1; ring
  have hIci : Set.Ici (1 : ℝ≥0) = Set.Ico 1 αL ∪ Set.Ici αL :=
    (Set.Ico_union_Ici_eq_Ici hαL).symm
  have hIoo : Set.Ioo (0 : ℝ≥0) αL = Set.Ioo 0 1 ∪ Set.Ico 1 αL :=
    (Set.Ioo_union_Ico_eq_Ioo zero_lt_one hαL).symm
  have hdisj1 : Disjoint (Set.Ico (1 : ℝ≥0) αL) (Set.Ici αL) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  have hdisj2 : Disjoint (Set.Ioo (0 : ℝ≥0) 1) (Set.Ico 1 αL) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hsplit1 : ∫ α in Set.Ici (1 : ℝ≥0), Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
      ∂(bernsteinMeasure f) =
      (∫ α in Set.Ico 1 αL, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2) ∂(bernsteinMeasure f)) +
      (∫ α in Set.Ici αL, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2) ∂(bernsteinMeasure f)) := by
    rw [hIci, setIntegral_union hdisj1 measurableSet_Ici
      hint_exp.integrableOn hint_exp.integrableOn]
  have hsplit2 : ∫ α in Set.Ioo (0 : ℝ≥0) αL, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
      ∂(bernsteinMeasure f) =
      (∫ α in Set.Ioo 0 1, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2) ∂(bernsteinMeasure f)) +
      (∫ α in Set.Ico 1 αL, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
        ∂(bernsteinMeasure f)) := by
    have hioo := integrableOn_exp_neg_div_bernsteinMeasure hf αL
    rw [hIoo, setIntegral_union hdisj2 measurableSet_Ico
      (hioo.mono_set (Set.Ioo_subset_Ioo_right hαL))
      (hioo.mono_set fun α hα ↦ ⟨zero_lt_one.trans_le hα.1, hα.2⟩)]
  have hmid : ∫ α in Set.Ico (1 : ℝ≥0) αL, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
      ∂(bernsteinMeasure f) ≤
      ∫ α in Set.Ico (1 : ℝ≥0) αL, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
        ∂(bernsteinMeasure f) := by
    have hioo := integrableOn_exp_neg_div_bernsteinMeasure hf αL
    refine setIntegral_mono_on hint_exp.integrableOn
      (hioo.mono_set fun α hα ↦ ⟨zero_lt_one.trans_le hα.1, hα.2⟩) measurableSet_Ico
      fun α hα ↦ Real.exp_le_exp.mpr ?_
    have hα1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα.1
    have hαpos : (0 : ℝ) < (α : ℝ) := by linarith
    have hdiv_le : Real.pi / (α : ℝ) ≤ Real.pi * (α : ℝ) := by
      rw [div_le_iff₀ hαpos]
      have hsq : (1 : ℝ) ≤ (α : ℝ) * (α : ℝ) := by nlinarith
      nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg rStar]
  linarith

/-- Claim 3.9 (`eq:LargeAlphaSelection`): integrating Lemma 3.2 over `[αL, ∞)` splits at
`α₁ ≥ αL` to give a quantitative lower bound on the high-`α` energy contribution. -/
theorem integral_large_alpha_cmsd_lb {αL c C : ℝ} (hαL : 1 ≤ αL) (hc : 0 < c)
    (hLarge : ∀ α ≥ αL, ∀ {N : ℕ}, 0 < N →
      ∀ {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}, IsLatticePeriodic N p →
        ((∀ x : hexSubmodule, ‖p x‖ ≤ α⁻¹) →
          c * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p ≤
            (gaussianEnergy α (perturbedLattice p)).toReal -
              (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ∧
        ((∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) →
          -(C * Real.exp (-(Real.pi * α / 2) * rStar ^ 2) * firstShellSize N p) ≤
            (gaussianEnergy α (perturbedLattice p)).toReal -
              (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal))
    {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    {α₁ : ℝ≥0} (hα₁ : Real.toNNReal αL ≤ α₁)
    {N : ℕ} (hN : 0 < N) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp_per : IsLatticePeriodic N p)
    (hp_bd : ∀ x : hexSubmodule, ‖p x‖ ≤ ((α₁ : ℝ))⁻¹)
    (hp20 : ∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) :
    (c * (∫ α in Set.Ici (Real.toNNReal αL), Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
        ∂(bernsteinMeasure f)) -
      (c + C) * (∫ α in Set.Ici α₁, Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)
        ∂(bernsteinMeasure f))) * firstShellSize N p ≤
      ∫ α in Set.Ici (Real.toNNReal αL),
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f) := by
  let αL_nn : ℝ≥0 := Real.toNNReal αL
  have hαL_coe : (αL_nn : ℝ) = αL := Real.coe_toNNReal αL (by linarith)
  have hαL_pos : 0 < αL := by linarith
  have hint_diff := integrable_gaussianEnergy_sub_bernsteinMeasure hf hint hN hp_per hp20
  have hint_e1 : Integrable (fun α : ℝ≥0 ↦ Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2))
      (bernsteinMeasure f) :=
    (integrable_exp_neg_mul_bernsteinMeasure hf (a := Real.pi * rStar ^ 2)
      (by positivity [Real.pi_pos, rStar_pos])).congr (Filter.Eventually.of_forall fun α ↦ by
        dsimp only; congr 1; ring)
  have hint_e2 : Integrable (fun α : ℝ≥0 ↦ Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2))
      (bernsteinMeasure f) :=
    (integrable_exp_neg_mul_bernsteinMeasure hf (a := Real.pi * rStar ^ 2 / 2)
      (by positivity [Real.pi_pos, rStar_pos])).congr (Filter.Eventually.of_forall fun α ↦ by
        dsimp only; congr 1; ring)
  have hdisj : Disjoint (Set.Ico αL_nn α₁) (Set.Ici α₁) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  have hsplit_diff :
      ∫ α in Set.Ici αL_nn,
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f) =
      (∫ α in Set.Ico αL_nn α₁,
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f)) +
      (∫ α in Set.Ici α₁,
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f)) := by
    rw [← setIntegral_union hdisj measurableSet_Ici
      hint_diff.integrableOn hint_diff.integrableOn, Set.Ico_union_Ici_eq_Ici hα₁]
  have hpart1 :
      c * (∫ α in Set.Ico αL_nn α₁, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
        ∂(bernsteinMeasure f)) * firstShellSize N p ≤
      ∫ α in Set.Ico αL_nn α₁,
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f) := by
    have hconst : c * (∫ α in Set.Ico αL_nn α₁, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
        ∂(bernsteinMeasure f)) * firstShellSize N p =
        ∫ α in Set.Ico αL_nn α₁,
          (c * Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2) * firstShellSize N p)
          ∂(bernsteinMeasure f) := by
      rw [integral_mul_const, integral_const_mul]
    rw [hconst]
    refine setIntegral_mono_on ((hint_e1.const_mul c).mul_const _).integrableOn
      hint_diff.integrableOn measurableSet_Ico fun α hα ↦ ?_
    have hα_ge : αL ≤ (α : ℝ) := by rw [← hαL_coe]; exact NNReal.coe_le_coe.mpr hα.1
    have hα_le : (α : ℝ) ≤ (α₁ : ℝ) := NNReal.coe_le_coe.mpr hα.2.le
    have hα_pos : 0 < (α : ℝ) := hαL_pos.trans_le hα_ge
    exact (hLarge (α : ℝ) hα_ge hN hp_per).1 fun x ↦
      (hp_bd x).trans (inv_anti₀ hα_pos hα_le)
  have hpart2 :
      -(C * (∫ α in Set.Ici α₁, Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)
        ∂(bernsteinMeasure f)) * firstShellSize N p) ≤
      ∫ α in Set.Ici α₁,
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f) := by
    have hconst : -(C * (∫ α in Set.Ici α₁, Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)
        ∂(bernsteinMeasure f)) * firstShellSize N p) =
        ∫ α in Set.Ici α₁,
          (-(C * Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2) * firstShellSize N p))
          ∂(bernsteinMeasure f) := by
      rw [integral_neg, integral_mul_const, integral_const_mul]
    rw [hconst]
    refine setIntegral_mono_on (((hint_e2.const_mul C).mul_const _).neg).integrableOn
      hint_diff.integrableOn measurableSet_Ici fun α hα ↦ ?_
    have hα_ge : αL ≤ (α : ℝ) := by
      rw [← hαL_coe]; exact NNReal.coe_le_coe.mpr (hα₁.trans hα)
    exact (hLarge (α : ℝ) hα_ge hN hp_per).2 hp20
  have hsplit_e1 :
      ∫ α in Set.Ici αL_nn, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2) ∂(bernsteinMeasure f) =
      (∫ α in Set.Ico αL_nn α₁, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
        ∂(bernsteinMeasure f)) +
      (∫ α in Set.Ici α₁, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
        ∂(bernsteinMeasure f)) := by
    rw [← setIntegral_union hdisj measurableSet_Ici
      hint_e1.integrableOn hint_e1.integrableOn, Set.Ico_union_Ici_eq_Ici hα₁]
  have htail_cmp :
      ∫ α in Set.Ici α₁, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2) ∂(bernsteinMeasure f) ≤
      ∫ α in Set.Ici α₁, Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)
        ∂(bernsteinMeasure f) :=
    setIntegral_mono_on hint_e1.integrableOn hint_e2.integrableOn measurableSet_Ici
      fun α _ ↦ Real.exp_le_exp.mpr (by
        have hpa : 0 ≤ Real.pi * (α : ℝ) * rStar ^ 2 := by
          positivity [Real.pi_pos, NNReal.coe_nonneg α, sq_nonneg rStar]
        linarith)
  have hfs := firstShellSize_nonneg N p
  have hsub :
      (c * (∫ α in Set.Ici αL_nn, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
          ∂(bernsteinMeasure f)) -
        c * (∫ α in Set.Ici α₁, Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)
          ∂(bernsteinMeasure f))) * firstShellSize N p ≤
      c * (∫ α in Set.Ico αL_nn α₁, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
        ∂(bernsteinMeasure f)) * firstShellSize N p := by
    refine mul_le_mul_of_nonneg_right ?_ hfs
    nlinarith [hsplit_e1, htail_cmp, hc]
  dsimp only [αL_nn] at hsplit_diff hsub
  nlinarith [hsplit_diff, hpart1, hpart2, hsub]

/-- Claim 3.10 (`claim:epsilon_smallapha`, proof-intended `\alpha⁻¹` bound used in Step 3
`LBFamily`): integrating Lemma 3.3 over `(0, αL)` splits at `α₀ ∈ (0, αL]` to give a
quantitative lower bound on the low-`α` energy contribution. -/
theorem integral_small_alpha_cmsd_lb {αL c₁ C₁ : ℝ} (hαL : 1 ≤ αL) (hc₁ : 0 < c₁)
    (hSmall : ∀ α, 0 < α → α ≤ αL → ∀ {N : ℕ}, 0 < N →
      ∀ {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}, IsLatticePeriodic N p →
        ((∀ x : hexSubmodule, ‖p x‖ ≤ c₁ * Real.exp (-(2 * Real.pi / α) * rStar ^ 2)) →
          c₁ * Real.exp (-(Real.pi / α) * rStar ^ 2) * spectralSize N p ≤
            (gaussianEnergy α (perturbedLattice p)).toReal -
              (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ∧
        ((∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) →
          -(C₁ * α⁻¹ * spectralSize N p) ≤
            (gaussianEnergy α (perturbedLattice p)).toReal -
              (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal))
    {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    {α₀ : ℝ≥0} (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ Real.toNNReal αL)
    {N : ℕ} (hN : 0 < N) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp_per : IsLatticePeriodic N p)
    (hp_bd : ∀ x : hexSubmodule,
      ‖p x‖ ≤ c₁ * Real.exp (-(2 * Real.pi / (α₀ : ℝ)) * rStar ^ 2))
    (hp20 : ∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) :
    (c₁ * (∫ α in Set.Ioo (0 : ℝ≥0) (Real.toNNReal αL),
        Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2) ∂(bernsteinMeasure f)) -
      (c₁ * αL + C₁) * (∫ α in Set.Ioo (0 : ℝ≥0) α₀, ((α : ℝ))⁻¹
        ∂(bernsteinMeasure f))) * spectralSize N p ≤
      ∫ α in Set.Ioo (0 : ℝ≥0) (Real.toNNReal αL),
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f) := by
  let αL_nn : ℝ≥0 := Real.toNNReal αL
  have hαL_coe : (αL_nn : ℝ) = αL := Real.coe_toNNReal αL (by linarith)
  have hint_diff := integrable_gaussianEnergy_sub_bernsteinMeasure hf hint hN hp_per hp20
  have hint_exp := integrableOn_exp_neg_div_bernsteinMeasure hf αL_nn
  have hint_inv := integrableOn_inv_Ioo_bernsteinMeasure hf hint α₀
  have hdisj : Disjoint (Set.Ioo (0 : ℝ≥0) α₀) (Set.Ico α₀ αL_nn) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hsplit_diff :
      ∫ α in Set.Ioo (0 : ℝ≥0) αL_nn,
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f) =
      (∫ α in Set.Ioo (0 : ℝ≥0) α₀,
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f)) +
      (∫ α in Set.Ico α₀ αL_nn,
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f)) := by
    rw [← setIntegral_union hdisj measurableSet_Ico
      hint_diff.integrableOn hint_diff.integrableOn, Set.Ioo_union_Ico_eq_Ioo hα₀_pos hα₀_le]
  have hpart1 :
      c₁ * (∫ α in Set.Ico α₀ αL_nn, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
        ∂(bernsteinMeasure f)) * spectralSize N p ≤
      ∫ α in Set.Ico α₀ αL_nn,
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f) := by
    have hconst : c₁ * (∫ α in Set.Ico α₀ αL_nn, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
        ∂(bernsteinMeasure f)) * spectralSize N p =
        ∫ α in Set.Ico α₀ αL_nn,
          (c₁ * Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2) * spectralSize N p)
          ∂(bernsteinMeasure f) := by
      rw [integral_mul_const, integral_const_mul]
    rw [hconst]
    have hsub : Set.Ico α₀ αL_nn ⊆ Set.Ioo 0 αL_nn := fun α hα ↦ ⟨hα₀_pos.trans_le hα.1, hα.2⟩
    refine setIntegral_mono_on (((hint_exp.mono_set hsub).const_mul c₁).mul_const _)
      hint_diff.integrableOn measurableSet_Ico fun α hα ↦ ?_
    have hα_pos : 0 < (α : ℝ) := NNReal.coe_pos.mpr (hα₀_pos.trans_le hα.1)
    have hα_le : (α : ℝ) ≤ αL := by rw [← hαL_coe]; exact NNReal.coe_le_coe.mpr hα.2.le
    have hα₀_le_α : (α₀ : ℝ) ≤ (α : ℝ) := NNReal.coe_le_coe.mpr hα.1
    refine (hSmall (α : ℝ) hα_pos hα_le hN hp_per).1 fun x ↦ (hp_bd x).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₁.le
    have hdiv : 2 * Real.pi / (α : ℝ) ≤ 2 * Real.pi / (α₀ : ℝ) :=
      div_le_div_of_nonneg_left (by positivity [Real.pi_pos])
        (NNReal.coe_pos.mpr hα₀_pos) hα₀_le_α
    nlinarith [sq_nonneg rStar]
  have hpart2 :
      -(C₁ * (∫ α in Set.Ioo (0 : ℝ≥0) α₀, ((α : ℝ))⁻¹ ∂(bernsteinMeasure f)) *
        spectralSize N p) ≤
      ∫ α in Set.Ioo (0 : ℝ≥0) α₀,
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f) := by
    have hconst : -(C₁ * (∫ α in Set.Ioo (0 : ℝ≥0) α₀, ((α : ℝ))⁻¹ ∂(bernsteinMeasure f)) *
        spectralSize N p) =
        ∫ α in Set.Ioo (0 : ℝ≥0) α₀,
          (-(C₁ * ((α : ℝ))⁻¹ * spectralSize N p)) ∂(bernsteinMeasure f) := by
      rw [integral_neg, integral_mul_const, integral_const_mul]
    rw [hconst]
    refine setIntegral_mono_on (((hint_inv.const_mul C₁).mul_const _).neg)
      hint_diff.integrableOn measurableSet_Ioo fun α hα ↦ ?_
    have hα_pos : 0 < (α : ℝ) := NNReal.coe_pos.mpr hα.1
    have hα_le : (α : ℝ) ≤ αL := by
      rw [← hαL_coe]; exact NNReal.coe_le_coe.mpr (hα.2.le.trans hα₀_le)
    exact (hSmall (α : ℝ) hα_pos hα_le hN hp_per).2 hp20
  have hsplit_exp :
      ∫ α in Set.Ioo (0 : ℝ≥0) αL_nn, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
        ∂(bernsteinMeasure f) =
      (∫ α in Set.Ioo (0 : ℝ≥0) α₀, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
        ∂(bernsteinMeasure f)) +
      (∫ α in Set.Ico α₀ αL_nn, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
        ∂(bernsteinMeasure f)) := by
    rw [← setIntegral_union hdisj measurableSet_Ico
      (hint_exp.mono_set (Set.Ioo_subset_Ioo_right hα₀_le))
      (hint_exp.mono_set fun α hα ↦ ⟨hα₀_pos.trans_le hα.1, hα.2⟩),
      Set.Ioo_union_Ico_eq_Ioo hα₀_pos hα₀_le]
  have htail_cmp :
      ∫ α in Set.Ioo (0 : ℝ≥0) α₀, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
        ∂(bernsteinMeasure f) ≤
      αL * ∫ α in Set.Ioo (0 : ℝ≥0) α₀, ((α : ℝ))⁻¹ ∂(bernsteinMeasure f) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_exp.mono_set (Set.Ioo_subset_Ioo_right hα₀_le))
      (hint_inv.const_mul αL) measurableSet_Ioo fun α hα ↦ ?_
    have hα_pos : 0 < (α : ℝ) := NNReal.coe_pos.mpr hα.1
    have hα_le : (α : ℝ) ≤ αL := by
      rw [← hαL_coe]; exact NNReal.coe_le_coe.mpr (hα.2.le.trans hα₀_le)
    have hexp_le1 : Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (Real.pi / (α : ℝ)) * rStar ^ 2 := by positivity [Real.pi_pos, rStar_pos]
      linarith
    have h1_le : (1 : ℝ) ≤ αL * ((α : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hα_pos]; exact hα_le
    exact hexp_le1.trans h1_le
  have hsm := spectralSize_nonneg N p
  have hsub :
      (c₁ * (∫ α in Set.Ioo (0 : ℝ≥0) αL_nn, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
          ∂(bernsteinMeasure f)) -
        c₁ * αL * (∫ α in Set.Ioo (0 : ℝ≥0) α₀, ((α : ℝ))⁻¹ ∂(bernsteinMeasure f))) *
        spectralSize N p ≤
      c₁ * (∫ α in Set.Ico α₀ αL_nn, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
        ∂(bernsteinMeasure f)) * spectralSize N p := by
    refine mul_le_mul_of_nonneg_right ?_ hsm
    nlinarith [hsplit_exp, htail_cmp, hc₁]
  dsimp only [αL_nn] at hsplit_diff hsub
  nlinarith [hsplit_diff, hpart1, hpart2, hsub]

/-- Section 3.3 Step 3 (`LBFamily`): combined quantitative lower bound on
`E_f(A₂ + p) - E_f(A₂)` for periodic perturbations `p` and integrable c.m.s.d. potentials `f`. -/
theorem exists_cmsd_periodic_lb :
    ∃ αL : ℝ≥0, (1 : ℝ≥0) ≤ αL ∧ ∃ c₁ > 0, ∃ c > 0, ∃ C > 0,
      ((αL : ℝ))⁻¹ ≤ rStar / 20 ∧
      c₁ * Real.exp (-(2 * Real.pi / (αL : ℝ)) * rStar ^ 2) ≤ rStar / 20 ∧
      ∀ {f : ℝ → ℝ}, IsCMSDPotential f →
        IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume →
        ∀ {α₀ α₁ : ℝ≥0}, 0 < α₀ → α₀ ≤ αL → αL ≤ α₁ →
        ∀ {N : ℕ}, 0 < N → ∀ {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)},
          IsLatticePeriodic N p →
          (∀ x : hexSubmodule, ‖p x‖ ≤ min (((α₁ : ℝ))⁻¹)
            (c₁ * Real.exp (-(2 * Real.pi / (α₀ : ℝ)) * rStar ^ 2))) →
          (c * cmsdCore f - C * cmsdTail f α₀ α₁) * firstShellSize N p ≤
            (configEnergy f (perturbedLattice p)).toReal -
              (configEnergy f (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
  obtain ⟨αL_r, hαL_ge1, cL, hcL_pos, CL, hCL_pos, hαL_inv, hLarge⟩ := exists_large_alpha_bounds
  obtain ⟨c₁, hc₁_pos, C₁, hC₁_pos, hc₁_cap, hSmall⟩ := exists_small_alpha_bounds αL_r hαL_ge1
  let αL : ℝ≥0 := Real.toNNReal αL_r
  have hαL_coe : (αL : ℝ) = αL_r := Real.coe_toNNReal αL_r (by linarith)
  have hαL_nn1 : (1 : ℝ≥0) ≤ αL := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, hαL_coe]; exact hαL_ge1
  let c : ℝ := min cL (c₁ / (48 * Real.pi ^ 2 * rStar ^ 2))
  let C : ℝ := max (cL + CL) ((c₁ * αL_r + C₁) * (4 / (81 * rStar ^ 2)))
  have hc_pos : 0 < c := lt_min hcL_pos (by positivity [Real.pi_pos, rStar_pos])
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨αL, hαL_nn1, c₁, hc₁_pos, c, hc_pos, C, hC_pos,
    by rw [hαL_coe]; exact hαL_inv, by rw [hαL_coe]; exact hc₁_cap, ?_⟩
  intro f hf hint α₀ α₁ hα₀_pos hα₀_le hα₁_ge N hN p hp_per hp_bd
  have hα₁_le_inv : ((α₁ : ℝ))⁻¹ ≤ rStar / 20 := by
    have hαL_le_α₁ : αL_r ≤ (α₁ : ℝ) := by rw [← hαL_coe]; exact NNReal.coe_le_coe.mpr hα₁_ge
    exact (inv_anti₀ (by linarith) hαL_le_α₁).trans hαL_inv
  have hp20 : ∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20 := fun x ↦
    (hp_bd x).trans ((min_le_left _ _).trans hα₁_le_inv)
  have hp_hi : ∀ x : hexSubmodule, ‖p x‖ ≤ ((α₁ : ℝ))⁻¹ := fun x ↦
    (hp_bd x).trans (min_le_left _ _)
  have hp_lo : ∀ x : hexSubmodule,
      ‖p x‖ ≤ c₁ * Real.exp (-(2 * Real.pi / (α₀ : ℝ)) * rStar ^ 2) := fun x ↦
    (hp_bd x).trans (min_le_right _ _)
  have hM_lt : rStar / 20 < rStar / 2 := by linarith [rStar_pos]
  rw [configEnergy_sub_hexSubmodule_eq_integral hf hint hN hp_per hM_lt hp20]
  have hint_diff := integrable_gaussianEnergy_sub_bernsteinMeasure hf hint hN hp_per hp20
  have hW0 : bernsteinMeasure f {0} = 0 := ((integrableOn_mul_iff_bernsteinMeasure hf).mp hint).1
  have hdisj : Disjoint (Set.Ioo (0 : ℝ≥0) αL) (Set.Ici αL) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  have hfull_split :
      ∫ α : ℝ≥0, ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
        (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f) =
      (∫ α in Set.Ioo (0 : ℝ≥0) αL,
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f)) +
      (∫ α in Set.Ici αL,
        ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f)) := by
    have hIoi : ∫ α : ℝ≥0, ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
        (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f) =
        ∫ α in Set.Ioi (0 : ℝ≥0), ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
          (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f) := by
      rw [← setIntegral_univ]
      refine (setIntegral_congr_set ?_).symm
      rw [MeasureTheory.ae_eq_set]
      have hdiff1 : Set.Ioi (0 : ℝ≥0) \ Set.univ = ∅ := Set.sdiff_univ _
      have hdiff2 : Set.univ \ Set.Ioi (0 : ℝ≥0) = {0} := by
        ext x; simp [pos_iff_ne_zero]
      simp [hdiff1, hdiff2, hW0]
    rw [hIoi, ← setIntegral_union hdisj measurableSet_Ici
      hint_diff.integrableOn hint_diff.integrableOn,
      Set.Ioo_union_Ici_eq_Ioi (zero_lt_one.trans_le hαL_nn1)]
  have hhi := integral_large_alpha_cmsd_lb hαL_ge1 hcL_pos hLarge hf hint hα₁_ge hN hp_per
    hp_hi hp20
  have hlo := integral_small_alpha_cmsd_lb hαL_ge1 hc₁_pos hSmall hf hint hα₀_pos hα₀_le
    hN hp_per hp_lo hp20
  have hfs_nn := firstShellSize_nonneg N p
  have hfs_le_sm := firstShellSize_le_spectralSize hN hp_per
  have hsm_le_fs := spectralSize_le_firstShellSize hN hp_per
  have hlo_fs :
      (c * (∫ α in Set.Ioo (0 : ℝ≥0) αL, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
          ∂(bernsteinMeasure f)) -
        C * (∫ α in Set.Ioo (0 : ℝ≥0) α₀, ((α : ℝ))⁻¹ ∂(bernsteinMeasure f))) *
        firstShellSize N p ≤
      (c₁ * (∫ α in Set.Ioo (0 : ℝ≥0) αL, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
          ∂(bernsteinMeasure f)) -
        (c₁ * αL_r + C₁) * (∫ α in Set.Ioo (0 : ℝ≥0) α₀, ((α : ℝ))⁻¹ ∂(bernsteinMeasure f))) *
        spectralSize N p := by
    have hI1_nn : 0 ≤ ∫ α in Set.Ioo (0 : ℝ≥0) αL,
        Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2) ∂(bernsteinMeasure f) :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hI2_nn : 0 ≤ ∫ α in Set.Ioo (0 : ℝ≥0) α₀, ((α : ℝ))⁻¹ ∂(bernsteinMeasure f) :=
      integral_nonneg fun _ ↦ inv_nonneg.mpr (NNReal.coe_nonneg _)
    have hpos_term : c * firstShellSize N p ≤ c₁ * spectralSize N p := by
      have hc_le : c ≤ c₁ / (48 * Real.pi ^ 2 * rStar ^ 2) := min_le_right _ _
      have hden_pos : 0 < 48 * Real.pi ^ 2 * rStar ^ 2 := by positivity [Real.pi_pos, rStar_pos]
      calc c * firstShellSize N p
          ≤ (c₁ / (48 * Real.pi ^ 2 * rStar ^ 2)) * firstShellSize N p :=
            mul_le_mul_of_nonneg_right hc_le hfs_nn
        _ ≤ (c₁ / (48 * Real.pi ^ 2 * rStar ^ 2)) *
              (48 * Real.pi ^ 2 * rStar ^ 2 * spectralSize N p) :=
            mul_le_mul_of_nonneg_left hfs_le_sm (by positivity)
        _ = c₁ * spectralSize N p := by field_simp [hden_pos.ne', rStar_ne_zero]
    have hneg_term : (c₁ * αL_r + C₁) * spectralSize N p ≤ C * firstShellSize N p := by
      have hC_ge : (c₁ * αL_r + C₁) * (4 / (81 * rStar ^ 2)) ≤ C := le_max_right _ _
      calc (c₁ * αL_r + C₁) * spectralSize N p
          ≤ (c₁ * αL_r + C₁) * ((4 / (81 * rStar ^ 2)) * firstShellSize N p) :=
            mul_le_mul_of_nonneg_left hsm_le_fs (by positivity)
        _ = ((c₁ * αL_r + C₁) * (4 / (81 * rStar ^ 2))) * firstShellSize N p := by ring
        _ ≤ C * firstShellSize N p := mul_le_mul_of_nonneg_right hC_ge hfs_nn
    nlinarith [mul_le_mul_of_nonneg_right hpos_term hI1_nn,
      mul_le_mul_of_nonneg_right hneg_term hI2_nn]
  have hhi_cC :
      (c * (∫ α in Set.Ici αL, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2) ∂(bernsteinMeasure f)) -
        C * (∫ α in Set.Ici α₁, Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)
          ∂(bernsteinMeasure f))) * firstShellSize N p ≤
      (cL * (∫ α in Set.Ici αL, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
          ∂(bernsteinMeasure f)) -
        (cL + CL) * (∫ α in Set.Ici α₁, Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)
          ∂(bernsteinMeasure f))) * firstShellSize N p := by
    have hI1_nn : 0 ≤ ∫ α in Set.Ici αL, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
        ∂(bernsteinMeasure f) := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hI2_nn : 0 ≤ ∫ α in Set.Ici α₁, Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)
        ∂(bernsteinMeasure f) := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_right ?_ hfs_nn
    have hc_le : c ≤ cL := min_le_left _ _
    have hC_ge : cL + CL ≤ C := le_max_left _ _
    nlinarith [mul_le_mul_of_nonneg_right hc_le hI1_nn,
      mul_le_mul_of_nonneg_right hC_ge hI2_nn]
  have hcore := cmsdCore_le_threshold hf hαL_nn1
  rw [cmsdTail_def, hfull_split]
  have hcore_mul : c * cmsdCore f * firstShellSize N p ≤
      c * ((∫ α in Set.Ici αL, Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
          ∂(bernsteinMeasure f)) +
        (∫ α in Set.Ioo (0 : ℝ≥0) αL, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
          ∂(bernsteinMeasure f))) * firstShellSize N p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcore hc_pos.le) hfs_nn
  linarith [hhi, hlo, hlo_fs, hhi_cC, hcore_mul]

/-- Theorem 2 (`theo:Family`, uniform version over families satisfying `(condiF)`):
if `ℱ` is a family of finite-energy, nonzero c.m.s.d. potentials satisfying the uniform tail
condition `(condiF)` (`cmsdTail f α₀ α₁ / cmsdCore f → 0` uniformly over `f ∈ ℱ` as
`α₀ → 0⁺, α₁ → ∞`), then there exists `ε > 0` such that `E_f(A₂) ≤ E_f(A₂ + p)` for all
`f ∈ ℱ` and all perturbations `p` with `‖p x‖ ≤ ε` for all `x ∈ A₂`. -/
theorem hexagonal_uniform_local_optimal_cmsd {ℱ : Set (ℝ → ℝ)}
    (hℱ : ∀ f ∈ ℱ, IsCMSDPotential f)
    (hint : ∀ f ∈ ℱ, IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    (hpos : ∀ f ∈ ℱ, 0 < cmsdCore f)
    (hcond : ∀ η > 0, ∃ α₀ : ℝ≥0, 0 < α₀ ∧ ∃ α₁ : ℝ≥0,
      ∀ f ∈ ℱ, cmsdTail f α₀ α₁ / cmsdCore f ≤ η) :
    ∃ ε > 0, ∀ f ∈ ℱ, ∀ p : hexSubmodule → EuclideanSpace ℝ (Fin 2),
      (∀ x : hexSubmodule, ‖p x‖ ≤ ε) →
        configEnergy f (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ≤
          configEnergy f (perturbedLattice p) := by
  obtain ⟨αL, hαL_ge1, c₁, hc₁_pos, c, hc_pos, C, hC_pos, hαL_inv, _, hLB⟩ :=
    exists_cmsd_periodic_lb
  obtain ⟨α₀', hα₀'_pos, α₁', htail_le⟩ := hcond (c / C) (div_pos hc_pos hC_pos)
  let α₀ : ℝ≥0 := min α₀' αL
  let α₁ : ℝ≥0 := max α₁' αL
  have hα₀_pos : 0 < α₀ := lt_min hα₀'_pos (zero_lt_one.trans_le hαL_ge1)
  have hα₀_le : α₀ ≤ αL := min_le_right _ _
  have hα₁_ge : αL ≤ α₁ := le_max_right _ _
  let ε : ℝ := min (((α₁ : ℝ))⁻¹) (c₁ * Real.exp (-(2 * Real.pi / (α₀ : ℝ)) * rStar ^ 2))
  have hα₁_pos : (0 : ℝ) < (α₁ : ℝ) :=
    NNReal.coe_pos.mpr (zero_lt_one.trans_le (hαL_ge1.trans hα₁_ge))
  have hε_pos : 0 < ε := lt_min (inv_pos.mpr hα₁_pos) (by positivity)
  have hε_lt : ε < rStar / 2 := by
    have h1 : ε ≤ ((α₁ : ℝ))⁻¹ := min_le_left _ _
    have h2 : ((α₁ : ℝ))⁻¹ ≤ ((αL : ℝ))⁻¹ :=
      inv_anti₀ (NNReal.coe_pos.mpr (zero_lt_one.trans_le hαL_ge1))
        (NNReal.coe_le_coe.mpr hα₁_ge)
    exact (h1.trans (h2.trans hαL_inv)).trans_lt (by linarith [rStar_pos])
  refine ⟨ε, hε_pos, fun f hfℱ p hp ↦ ?_⟩
  have hf := hℱ f hfℱ
  have hf_int := hint f hfℱ
  have hf_pos := hpos f hfℱ
  refine configEnergy_le_of_periodic_le hf hε_lt ?_ hp
  intro N hN q hq_per hq_bd
  refine configEnergy_le_of_toReal_sub_nonneg hf hf_int hN hq_per hε_lt hq_bd ?_
  have hlb := hLB hf hf_int hα₀_pos hα₀_le hα₁_ge hN hq_per hq_bd
  have hmono := cmsdTail_mono hf hf_int (min_le_left α₀' αL) (le_max_left α₁' αL)
  have hrat : cmsdTail f α₀ α₁ ≤ (c / C) * cmsdCore f := by
    have h1 := htail_le f hfℱ
    rw [div_le_iff₀ hf_pos] at h1
    exact hmono.trans h1
  have hcoeff : 0 ≤ c * cmsdCore f - C * cmsdTail f α₀ α₁ := by
    have hmul := mul_le_mul_of_nonneg_left hrat hC_pos.le
    rw [show C * ((c / C) * cmsdCore f) = c * cmsdCore f by field_simp [hC_pos.ne']] at hmul
    linarith
  exact (mul_nonneg hcoeff (firstShellSize_nonneg N q)).trans hlb

/-- Equivalence between the `(α₀, α₁)` existential formulation of condition `(condiF)` and the
full tail-filter form (`∀ β₀ ∈ (0, α₀], ∀ β₁ ≥ α₁, cmsdTail f β₀ β₁ / cmsdCore f ≤ η`). -/
theorem cmsdUniformCondition_iff_eventually {ℱ : Set (ℝ → ℝ)}
    (hℱ : ∀ f ∈ ℱ, IsCMSDPotential f)
    (hint : ∀ f ∈ ℱ, IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    (hpos : ∀ f ∈ ℱ, 0 < cmsdCore f) :
    (∀ η > 0, ∃ α₀ : ℝ≥0, 0 < α₀ ∧ ∃ α₁ : ℝ≥0,
      ∀ f ∈ ℱ, cmsdTail f α₀ α₁ / cmsdCore f ≤ η) ↔
    (∀ η > 0, ∃ α₀ : ℝ≥0, 0 < α₀ ∧ ∃ α₁ : ℝ≥0,
      ∀ f ∈ ℱ, ∀ β₀ : ℝ≥0, 0 < β₀ → β₀ ≤ α₀ → ∀ β₁ : ℝ≥0, α₁ ≤ β₁ →
        cmsdTail f β₀ β₁ / cmsdCore f ≤ η) := by
  constructor
  · intro h η hη
    obtain ⟨α₀, hα₀, α₁, hle⟩ := h η hη
    refine ⟨α₀, hα₀, α₁, fun f hf β₀ _ hβ₀ β₁ hβ₁ ↦ ?_⟩
    exact (div_le_div_of_nonneg_right
      (cmsdTail_mono (hℱ f hf) (hint f hf) hβ₀ hβ₁) (hpos f hf).le).trans (hle f hf)
  · intro h η hη
    obtain ⟨α₀, hα₀, α₁, hle⟩ := h η hη
    exact ⟨α₀, hα₀, α₁, fun f hf ↦ hle f hf α₀ hα₀ le_rfl α₁ le_rfl⟩

private lemma exists_cmsdTail_le {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    {η : ℝ} (hη : 0 < η) :
    ∃ α₀ : ℝ≥0, 0 < α₀ ∧ ∃ α₁ : ℝ≥0, cmsdTail f α₀ α₁ ≤ η := by
  have hint_hi : Integrable (fun α : ℝ≥0 ↦ Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2))
      (bernsteinMeasure f) :=
    (integrable_exp_neg_mul_bernsteinMeasure hf (a := Real.pi * rStar ^ 2 / 2)
      (by positivity [Real.pi_pos, rStar_pos])).congr (Filter.Eventually.of_forall fun α ↦ by
        dsimp only; congr 1; ring)
  have htend_hi : Tendsto (fun n : ℕ ↦
      ∫ α in Set.Ici (n : ℝ≥0), Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)
        ∂(bernsteinMeasure f)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ∫ α in Set.Ici (n : ℝ≥0),
        Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2) ∂(bernsteinMeasure f)) =
        (fun n : ℕ ↦ ∫ α : ℝ≥0, Set.indicator (Set.Ici (n : ℝ≥0))
          (fun α : ℝ≥0 ↦ Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)) α
          ∂(bernsteinMeasure f)) := by
      ext n; exact (integral_indicator measurableSet_Ici).symm
    rw [heq, show (0 : ℝ) = ∫ _α : ℝ≥0, (0 : ℝ) ∂(bernsteinMeasure f) by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun α : ℝ≥0 ↦ Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)) ?_ hint_hi ?_ ?_
    · intro n
      exact (hint_hi.aestronglyMeasurable.indicator measurableSet_Ici)
    · intro n
      refine Filter.Eventually.of_forall fun α ↦ ?_
      by_cases hα : α ∈ Set.Ici (n : ℝ≥0)
      · rw [Set.indicator_of_mem hα, Real.norm_of_nonneg (Real.exp_pos _).le]
      · rw [Set.indicator_of_notMem hα, norm_zero]; exact (Real.exp_pos _).le
    · refine Filter.Eventually.of_forall fun α ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (α : ℝ)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hnot : α ∉ Set.Ici (n : ℝ≥0) := by
        simp only [Set.mem_Ici, not_le]
        rw [← NNReal.coe_lt_coe, NNReal.coe_natCast]
        exact hN.trans_le (Nat.cast_le.mpr hn)
      dsimp only
      rw [Set.indicator_of_notMem hnot]
  have hint_lo : Integrable (fun α : ℝ≥0 ↦ ((α : ℝ))⁻¹)
      ((bernsteinMeasure f).restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
    ((integrableOn_mul_iff_bernsteinMeasure hf).mp hint).2
  have htend_lo : Tendsto (fun n : ℕ ↦
      ∫ α in Set.Ioo (0 : ℝ≥0) (((n + 1 : ℕ) : ℝ≥0)⁻¹), ((α : ℝ))⁻¹
        ∂(bernsteinMeasure f)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ∫ α in Set.Ioo (0 : ℝ≥0) (((n + 1 : ℕ) : ℝ≥0)⁻¹),
        ((α : ℝ))⁻¹ ∂(bernsteinMeasure f)) =
        (fun n : ℕ ↦ ∫ α : ℝ≥0, Set.indicator (Set.Ioo (0 : ℝ≥0) (((n + 1 : ℕ) : ℝ≥0)⁻¹))
          (fun α : ℝ≥0 ↦ ((α : ℝ))⁻¹) α
          ∂((bernsteinMeasure f).restrict (Set.Ioc (0 : ℝ≥0) 1))) := by
      ext n
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
      have hsub : Set.Ioo (0 : ℝ≥0) (((n + 1 : ℕ) : ℝ≥0)⁻¹) ∩ Set.Ioc (0 : ℝ≥0) 1 =
          Set.Ioo (0 : ℝ≥0) (((n + 1 : ℕ) : ℝ≥0)⁻¹) := by
        refine Set.inter_eq_left.mpr fun α hα ↦ ⟨hα.1, hα.2.le.trans ?_⟩
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
      rw [hsub]
    rw [heq, show (0 : ℝ) = ∫ _α : ℝ≥0, (0 : ℝ)
      ∂((bernsteinMeasure f).restrict (Set.Ioc (0 : ℝ≥0) 1)) by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun α : ℝ≥0 ↦ ((α : ℝ))⁻¹) ?_ hint_lo ?_ ?_
    · intro n
      exact (hint_lo.aestronglyMeasurable.indicator measurableSet_Ioo)
    · intro n
      refine Filter.Eventually.of_forall fun α ↦ ?_
      by_cases hα : α ∈ Set.Ioo (0 : ℝ≥0) (((n + 1 : ℕ) : ℝ≥0)⁻¹)
      · rw [Set.indicator_of_mem hα, Real.norm_of_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg _))]
      · rw [Set.indicator_of_notMem hα, norm_zero]; exact inv_nonneg.mpr (NNReal.coe_nonneg _)
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun α hα ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα.1
      obtain ⟨N, hN⟩ := exists_nat_gt ((α : ℝ)⁻¹)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hnot : α ∉ Set.Ioo (0 : ℝ≥0) (((n + 1 : ℕ) : ℝ≥0)⁻¹) := by
        intro hmem
        have hlt : (α : ℝ) < ((n + 1 : ℝ))⁻¹ := by
          have := NNReal.coe_lt_coe.mpr hmem.2
          simpa using this
        have hn1 : (α : ℝ)⁻¹ < (n + 1 : ℝ) := by
          have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have hlt_inv : (n + 1 : ℝ) < (α : ℝ)⁻¹ :=
          (lt_inv_comm₀ hα_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ))).mp hlt
        linarith
      dsimp only
      rw [Set.indicator_of_notMem hnot]
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp htend_hi (η / 2) (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp htend_lo (η / 2) (by linarith))
  refine ⟨(((N₀ + 1 : ℕ) : ℝ≥0)⁻¹), inv_pos.mpr (by exact_mod_cast Nat.succ_pos N₀),
    (N₁ : ℝ≥0), ?_⟩
  rw [cmsdTail_def]
  have h1 := hN₁ N₁ le_rfl
  have h2 := hN₀ N₀ le_rfl
  rw [Real.dist_eq, sub_zero, abs_lt] at h1 h2
  linarith

private lemma bernsteinMeasure_eq_zero_of_cmsdCore_eq_zero {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    (h0 : cmsdCore f = 0) : bernsteinMeasure f = 0 := by
  have hW0 : bernsteinMeasure f {0} = 0 := ((integrableOn_mul_iff_bernsteinMeasure hf).mp hint).1
  rw [cmsdCore_def] at h0
  have h1_nn : 0 ≤ ∫ α in Set.Ici (1 : ℝ≥0), Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
      ∂(bernsteinMeasure f) := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have h2_nn : 0 ≤ ∫ α in Set.Ioo (0 : ℝ≥0) 1, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
      ∂(bernsteinMeasure f) := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have h1_zero : ∫ α in Set.Ici (1 : ℝ≥0), Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)
      ∂(bernsteinMeasure f) = 0 := by linarith
  have h2_zero : ∫ α in Set.Ioo (0 : ℝ≥0) 1, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
      ∂(bernsteinMeasure f) = 0 := by linarith
  have hint_e1 : IntegrableOn (fun α : ℝ≥0 ↦ Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2))
      (Set.Ici (1 : ℝ≥0)) (bernsteinMeasure f) :=
    ((integrable_exp_neg_mul_bernsteinMeasure hf (a := Real.pi * rStar ^ 2)
      (by positivity [Real.pi_pos, rStar_pos])).congr (Filter.Eventually.of_forall fun α ↦ by
        dsimp only; congr 1; ring)).integrableOn
  have hae1 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint_e1).mp h1_zero
  have hW1 : bernsteinMeasure f (Set.Ici (1 : ℝ≥0)) = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ici, ae_iff] at hae1
    simp only [Pi.zero_apply] at hae1
    have hset : {a : ℝ≥0 | ¬(a ∈ Set.Ici (1 : ℝ≥0) →
        Real.exp (-Real.pi * (a : ℝ) * rStar ^ 2) = 0)} = Set.Ici (1 : ℝ≥0) := by
      ext a; simp [(Real.exp_pos _).ne']
    rwa [hset] at hae1
  have hint_e2 := integrableOn_exp_neg_div_bernsteinMeasure hf 1
  have hae2 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint_e2).mp h2_zero
  have hW2 : bernsteinMeasure f (Set.Ioo (0 : ℝ≥0) 1) = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae2
    simp only [Pi.zero_apply] at hae2
    have hset : {a : ℝ≥0 | ¬(a ∈ Set.Ioo (0 : ℝ≥0) 1 →
        Real.exp (-(Real.pi / (a : ℝ)) * rStar ^ 2) = 0)} = Set.Ioo (0 : ℝ≥0) 1 := by
      ext a; simp [(Real.exp_pos _).ne']
    rwa [hset] at hae2
  refine Measure.measure_univ_eq_zero.mp ?_
  have huniv : (Set.univ : Set ℝ≥0) = {0} ∪ (Set.Ioo (0 : ℝ≥0) 1 ∪ Set.Ici (1 : ℝ≥0)) := by
    ext a
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo, Set.mem_Ici,
      true_iff]
    by_cases ha : a = 0
    · exact Or.inl ha
    · rcases lt_or_ge a 1 with hlt | hge
      · exact Or.inr (Or.inl ⟨pos_iff_ne_zero.mpr ha, hlt⟩)
      · exact Or.inr (Or.inr hge)
  rw [huniv]
  exact le_antisymm ((measure_union_le _ _).trans (by
    rw [hW0, zero_add]
    exact (measure_union_le _ _).trans (by simp [hW1, hW2]))) bot_le

/-- Theorem 2 (`theo:Family`, `eq:theofamily`, single c.m.s.d. potential): for every c.m.s.d.
potential `f`, there exists `ε > 0` such that `E_f(A₂) ≤ E_f(A₂ + p)` for every perturbation
`p` with `‖p x‖ ≤ ε` for all `x ∈ A₂`. (Handles both finite-energy and infinite-energy
potentials, as well as the zero potential.) -/
theorem hexagonal_local_optimal_cmsd {f : ℝ → ℝ} (hf : IsCMSDPotential f) :
    ∃ ε > 0, ∀ p : hexSubmodule → EuclideanSpace ℝ (Fin 2), (∀ x : hexSubmodule, ‖p x‖ ≤ ε) →
      configEnergy f (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ≤
        configEnergy f (perturbedLattice p) := by
  by_cases hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume
  swap
  · refine ⟨rStar / 4, by positivity [rStar_pos], fun p hp ↦ ?_⟩
    rw [configEnergy_eq_top_of_not_integrableOn hf hint (by linarith [rStar_pos]) hp]
    exact le_top
  rcases eq_or_lt_of_le (cmsdCore_nonneg f) with hcore0 | hcore_pos
  · have hW0 := bernsteinMeasure_eq_zero_of_cmsdCore_eq_zero hf hint hcore0.symm
    refine ⟨rStar / 4, by positivity [rStar_pos], fun p hp ↦ ?_⟩
    refine configEnergy_le_of_periodic_le hf (by linarith [rStar_pos]) ?_ hp
    intro N hN q hq_per hq_bd
    refine configEnergy_le_of_toReal_sub_nonneg hf hint hN hq_per
      (by linarith [rStar_pos]) hq_bd ?_
    rw [configEnergy_sub_hexSubmodule_eq_integral hf hint hN hq_per (by linarith [rStar_pos]) hq_bd,
      hW0, integral_zero_measure]
  · obtain ⟨ε, hε, hopt⟩ := hexagonal_uniform_local_optimal_cmsd (ℱ := {f})
      (by simpa using hf) (by simpa using hint) (by simpa using hcore_pos)
      (fun η hη ↦ by
        obtain ⟨α₀, hα₀, α₁, hle⟩ := exists_cmsdTail_le hf hint (mul_pos hη hcore_pos)
        exact ⟨α₀, hα₀, α₁, fun g hg ↦ by
          rw [Set.mem_singleton_iff.mp hg]
          exact (div_le_iff₀ hcore_pos).mpr hle⟩)
    exact ⟨ε, hε, fun p hp ↦ hopt f rfl p hp⟩

end CMSDMainResults

end Papers.arxiv_2511_03353
