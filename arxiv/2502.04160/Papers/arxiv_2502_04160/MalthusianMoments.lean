module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bondesan, Marco Menale, Giuseppe
   Toscani, Mattia Zanella, "Lotka–Volterra-type kinetic equations for interacting species",
   arXiv:2502.04160 (v2), https://arxiv.org/abs/2502.04160v2, DOI:
   https://doi.org/10.1088/1361-6544/addfa1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04160.FokkerPlanckMalthusian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Malthusian Moment Asymptotics, Orbit Separation, Periodic Variances, and Rescaled Laws

Formalization of Section 3.5 of Andrea Bondesan, Marco Menale, Giuseppe Toscani, and Mattia Zanella
(`arXiv:2502.04160v2`), verified under standard Lean axioms. (`Remark 3` global stationary Gamma
equilibria, uniqueness, and `Table 1` benchmark witnesses live in
`Papers.arxiv_2502_04160.MalthusianStationary`.)

## Main declarations

- `malthusianEquilMeanPrey`, `malthusianEquilMeanPredator`, `posMean_malthusianGammaPreyEquil`,
  `posMean_malthusianGammaPredatorEquil`, `l1PairDist_malthusianEquilMean`,
  `malthusianEquilMean_fixedPoint_iff`: local Gamma quasi-equilibrium means, planar `ℓ¹` distance
  decomposition, and unique positive fixed-point characterization.
- `exists_pos_gap_malthusianEquilMean`, `not_tendsto_malthusianEquilMean_dist`,
  `exists_crossing_of_isLotkaVolterraSol`, `orbit_image_ne_malthusianEquilMean`: uniform positive
  gap, non-relaxation, and strict orbit separation along non-equilibrium Lotka–Volterra cycles.
- `malthusianPreyRescale`, `malthusianPredatorRescale`, `malthusianRescaledPreyMeasure`,
  `malthusianRescaledPredatorMeasure`, `moments_malthusianRescaledMeasure`,
  `malthusian_rescaled_predator_var_discrepancy`: rescaled Gamma laws matching instantaneous means
  `(m₁, m₂)` and line 904 missing-square counterexample.
- `malthusianEquilVarPrey`, `malthusianEquilVarPredator`, `malthusianVarEquil`,
  `malthusianVarEquil_characterization`, `malthusianEquilVar_eq_nullcline_iff`,
  `exists_pos_upper_bound_dist_malthusianEquilVar`,
  `exists_periodic_malthusianVariance_and_tendsto`: local and global stationary variances `v*`,
  uniform variance-difference bounds, and periodic variance orbit with exponential attraction and
  non-constancy.

## Source correspondence

- Local Gamma means, orbit separation, rescaled Gamma laws, variance bounds, and periodic variance
  orbit attraction: `arXiv:2502.04160v2`, Section 3.5, `\eqref{eq:Gamma means}`,
  `\eqref{eq:main estimate}`, `\eqref{eq:rescaling}`, `\eqref{eq:Gamma variances}`,
  `\eqref{eq:variance equilibrium}`, and `\eqref{eq:rescaled variances}`.

## Formalization Notes

- In `\eqref{eq:main estimate}`, line 729 writes the planar `ℓ¹` sum under `\|\cdot\|_{l^\infty}`;
  both `dist` and `l1PairDist` bounds are proved.
- Line 904 omits the square exponent on the predator rescaling factor inside the integral for
  `\tilde{v}_2^{\eq}(t)` (`malthusian_rescaled_predator_var_discrepancy`, repaired by
  `moments_malthusianRescaledMeasure`).
-/

public section
namespace Papers.arxiv_2502_04160
open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 3.5: Local Gamma Equilibrium Means, Uniform Gap, and Orbit Separation -/

/-- Local Gamma equilibrium prey mean `m₁^eq = α * (χ + 1) * m₁ / (β * m₂ + α * χ)`. -/
noncomputable def malthusianEquilMeanPrey (α χ β m₁ m₂ : ℝ) : ℝ :=
  α * (χ + 1) * m₁ / (β * m₂ + α * χ)
theorem malthusianEquilMeanPrey_def : malthusianEquilMeanPrey = fun α χ β m₁ m₂ ↦
    α * (χ + 1) * m₁ / (β * m₂ + α * χ) := by rfl
@[simp, grind =] theorem malthusianEquilMeanPrey_apply (α χ β m₁ m₂ : ℝ) :
    malthusianEquilMeanPrey α χ β m₁ m₂ = α * (χ + 1) * m₁ / (β * m₂ + α * χ) := by rfl
/-- Local Gamma equilibrium predator mean `m₂^eq = ν * (θ + 1) * m₂ / (γ * (μ - m₁) + ν * θ)`. -/
noncomputable def malthusianEquilMeanPredator (ν θ γ μ m₁ m₂ : ℝ) : ℝ :=
  ν * (θ + 1) * m₂ / (γ * (μ - m₁) + ν * θ)
theorem malthusianEquilMeanPredator_def : malthusianEquilMeanPredator = fun ν θ γ μ m₁ m₂ ↦
    ν * (θ + 1) * m₂ / (γ * (μ - m₁) + ν * θ) := by rfl
@[simp, grind =] theorem malthusianEquilMeanPredator_apply (ν θ γ μ m₁ m₂ : ℝ) :
    malthusianEquilMeanPredator ν θ γ μ m₁ m₂ =
      ν * (θ + 1) * m₂ / (γ * (μ - m₁) + ν * θ) := by rfl

/-- First moment of `malthusianGammaPreyEquil` equals `malthusianEquilMeanPrey`. -/
theorem posMean_malthusianGammaPreyEquil {α χ β σ₁ m₁ m₂ : ℝ}
    (hα : 0 < α) (hχ : -1 < χ) (hσ₁ : 0 < σ₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdrift : 0 < β * m₂ + α * χ) :
    posMean (malthusianGammaPreyEquil α χ β σ₁ m₁ m₂) =
      malthusianEquilMeanPrey α χ β m₁ m₂ := by
  have hχ1 : 0 < χ + 1 := by linarith
  rw [malthusianGammaPreyEquil_def, posMean_gammaPDFReal
      (by rw [malthusianGammaPreyShape_apply]; positivity)
      (by rw [malthusianGammaPreyRate_apply]; positivity),
    malthusianGammaPreyShape_apply, malthusianGammaPreyRate_apply, malthusianEquilMeanPrey_apply]
  field_simp [hσ₁.ne', hm₂.ne', hdrift.ne']

/-- First moment of `malthusianGammaPredatorEquil` equals `malthusianEquilMeanPredator`. -/
theorem posMean_malthusianGammaPredatorEquil {ν θ γ μ σ₂ m₁ m₂ : ℝ}
    (hν : 0 < ν) (hθ : -1 < θ) (hσ₂ : 0 < σ₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdrift : 0 < γ * (μ - m₁) + ν * θ) :
    posMean (malthusianGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂) =
      malthusianEquilMeanPredator ν θ γ μ m₁ m₂ := by
  have hθ1 : 0 < θ + 1 := by linarith
  rw [malthusianGammaPredatorEquil_def, posMean_gammaPDFReal
      (by rw [malthusianGammaPredatorShape_apply]; positivity)
      (by rw [malthusianGammaPredatorRate_apply]; positivity),
    malthusianGammaPredatorShape_apply, malthusianGammaPredatorRate_apply,
    malthusianEquilMeanPredator_apply]
  field_simp [hσ₂.ne', hm₁.ne', hdrift.ne']

private lemma admissible_drift_pos {α χ ν θ β γ μ c₁_hi c₂_lo m₁ m₂ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hν : 0 < ν) (hγ : 0 ≤ γ)
    (hm₁_hi : m₁ ≤ c₁_hi) (hm₂_lo : c₂_lo ≤ m₂)
    (hχ : max (-1) (-(β / α) * c₂_lo) < χ) (hθ : max (-1) (-(γ / ν) * (μ - c₁_hi)) < θ) :
    0 < χ + 1 ∧ 0 < θ + 1 ∧ 0 < β * c₂_lo + α * χ ∧ 0 < γ * (μ - c₁_hi) + ν * θ ∧
    0 < β * m₂ + α * χ ∧ 0 < γ * (μ - m₁) + ν * θ := by
  have hχ1 : 0 < χ + 1 := by linarith [lt_of_le_of_lt (le_max_left _ _) hχ]
  have hθ1 : 0 < θ + 1 := by linarith [lt_of_le_of_lt (le_max_left _ _) hθ]
  have h1 : 0 < β * c₂_lo + α * χ := by
    have h := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) hχ) hα
    rw [show α * (-(β / α) * c₂_lo) = -β * c₂_lo by field_simp [hα.ne']] at h; linarith
  have h2 : 0 < γ * (μ - c₁_hi) + ν * θ := by
    have h := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) hθ) hν
    rw [show ν * (-(γ / ν) * (μ - c₁_hi)) = -γ * (μ - c₁_hi) by field_simp [hν.ne']] at h
    linarith
  exact ⟨hχ1, hθ1, h1, h2, by nlinarith, by nlinarith⟩

/-- Explicit planar `ℓ¹` and `ℓ^∞` distance formulas between `(m₁, m₂)` and `(m₁^eq, m₂^eq)`. -/
theorem l1PairDist_malthusianEquilMean {α χ β ν θ γ μ m₁ m₂ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hdrift₁ : 0 < β * m₂ + α * χ)
    (hdrift₂ : 0 < γ * (μ - m₁) + ν * θ) :
    l1PairDist (m₁, m₂)
      (malthusianEquilMeanPrey α χ β m₁ m₂, malthusianEquilMeanPredator ν θ γ μ m₁ m₂) =
      (β * |m₂ - α / β| / (β * m₂ + α * χ)) * m₁ +
        (γ * |m₁ - (γ * μ - ν) / γ| / (γ * (μ - m₁) + ν * θ)) * m₂ ∧
    dist (m₁, m₂)
      (malthusianEquilMeanPrey α χ β m₁ m₂, malthusianEquilMeanPredator ν θ γ μ m₁ m₂) =
      max ((β * |m₂ - α / β| / (β * m₂ + α * χ)) * m₁)
        ((γ * |m₁ - (γ * μ - ν) / γ| / (γ * (μ - m₁) + ν * θ)) * m₂) := by
  have h1 : |m₁ - malthusianEquilMeanPrey α χ β m₁ m₂| =
      (β * |m₂ - α / β| / (β * m₂ + α * χ)) * m₁ := by
    have hsub : m₁ - malthusianEquilMeanPrey α χ β m₁ m₂ =
        (β * (m₂ - α / β) / (β * m₂ + α * χ)) * m₁ := by
      rw [malthusianEquilMeanPrey_apply]; field_simp [hβ.ne', hdrift₁.ne']; ring
    rw [hsub, abs_mul, abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hdrift₁, abs_of_pos hm₁]
  have h2 : |m₂ - malthusianEquilMeanPredator ν θ γ μ m₁ m₂| =
      (γ * |m₁ - (γ * μ - ν) / γ| / (γ * (μ - m₁) + ν * θ)) * m₂ := by
    have hsub : m₂ - malthusianEquilMeanPredator ν θ γ μ m₁ m₂ =
        (γ * ((γ * μ - ν) / γ - m₁) / (γ * (μ - m₁) + ν * θ)) * m₂ := by
      rw [malthusianEquilMeanPredator_apply]; field_simp [hγ.ne', hdrift₂.ne']; ring
    rw [hsub, abs_mul, abs_div, abs_mul, abs_of_pos hγ, abs_sub_comm, abs_of_pos hdrift₂,
      abs_of_pos hm₂]
  exact ⟨by rw [l1PairDist_apply, h1, h2],
    by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, h1, h2]⟩

/-- `ODE.lotkaVolterraEquil` is the unique positive fixed point of `(m₁^eq, m₂^eq)`. -/
theorem malthusianEquilMean_fixedPoint_iff {α χ ν θ β γ μ m₁ m₂ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hd₁ : 0 < β * m₂ + α * χ) (hd₂ : 0 < γ * (μ - m₁) + ν * θ) :
    (malthusianEquilMeanPrey α χ β m₁ m₂ = m₁ ∧
      malthusianEquilMeanPredator ν θ γ μ m₁ m₂ = m₂) ↔
      (m₁, m₂) = ODE.lotkaVolterraEquil α β (γ * μ - ν) γ := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun heq ↦ ?_⟩
  · rw [malthusianEquilMeanPrey_apply, div_eq_iff hd₁.ne'] at h1
    rw [malthusianEquilMeanPredator_apply, div_eq_iff hd₂.ne'] at h2
    exact ODE.eq_lotkaVolterraEquil_of_deriv_zero hβ.ne' hγ.ne' hm₁.ne' hm₂.ne'
      (by linear_combination h1) (by linear_combination h2)
  · obtain ⟨hm1_eq, hm2_eq⟩ := Prod.ext_iff.mp heq
    dsimp only at hm1_eq hm2_eq
    rw [ODE.lotkaVolterraEquil_fst] at hm1_eq; rw [ODE.lotkaVolterraEquil_snd] at hm2_eq
    rw [hm2_eq] at hd₁; rw [hm1_eq] at hd₂; rw [hm1_eq, hm2_eq]
    have hdr1 : β * (α / β) + α * χ = α * (χ + 1) := by field_simp [hβ.ne']; ring
    have hdr2 : γ * (μ - (γ * μ - ν) / γ) + ν * θ = ν * (θ + 1) := by field_simp [hγ.ne']; ring
    rw [hdr1] at hd₁; rw [hdr2] at hd₂
    exact ⟨by rw [malthusianEquilMeanPrey_apply, hdr1, mul_div_cancel_left₀ _ hd₁.ne'],
      by rw [malthusianEquilMeanPredator_apply, hdr2, mul_div_cancel_left₀ _ hd₂.ne']⟩

/-- Uniform two-sided positive gap in `dist` and `l1PairDist` between any non-equilibrium
Lotka–Volterra trajectory `(m₁, m₂)` and `(m₁^eq, m₂^eq)` on `[0, ∞)`. -/
theorem exists_pos_gap_malthusianEquilMean {α χ ν θ β γ μ c₁_lo c₁_hi c₂_lo c₂_hi : ℝ}
    {m₁ m₂ : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hγ : 0 < γ) (hδ : 0 < γ * μ - ν)
    (hsol : ODE.IsLotkaVolterraSol α β (γ * μ - ν) γ m₁ m₂)
    (hc₁ : 0 < c₁_lo) (hc₂ : 0 < c₂_lo)
    (hm_bd : ∀ t ≥ 0, c₁_lo ≤ m₁ t ∧ m₁ t ≤ c₁_hi ∧ c₂_lo ≤ m₂ t ∧ m₂ t ≤ c₂_hi)
    (hχ : max (-1) (-(β / α) * c₂_lo) < χ) (hθ : max (-1) (-(γ / ν) * (μ - c₁_hi)) < θ)
    (hne : (m₁ 0, m₂ 0) ≠ ((γ * μ - ν) / γ, α / β)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      0 < c₀ * min (β * c₁_lo / (β * c₂_hi + α * χ)) (γ * c₂_lo / (γ * (μ - c₁_lo) + ν * θ)) ∧
      ∀ t ≥ 0,
        let pEq := (malthusianEquilMeanPrey α χ β (m₁ t) (m₂ t),
          malthusianEquilMeanPredator ν θ γ μ (m₁ t) (m₂ t))
        let lo := c₀ * min (β * c₁_lo / (β * c₂_hi + α * χ))
          (γ * c₂_lo / (γ * (μ - c₁_lo) + ν * θ))
        let hi := C₀ * max (β * c₁_hi / (β * c₂_lo + α * χ))
          (γ * c₂_hi / (γ * (μ - c₁_hi) + ν * θ))
        lo ≤ dist (m₁ t, m₂ t) pEq ∧ dist (m₁ t, m₂ t) pEq ≤ hi ∧
        lo ≤ l1PairDist (m₁ t, m₂ t) pEq ∧ l1PairDist (m₁ t, m₂ t) pEq ≤ 2 * hi := by
  have hm0 := hm_bd 0 le_rfl
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hd_bd, -⟩ := ODE.exists_pos_dist_bounds_of_isLotkaVolterraSol
    hα hβ hδ hγ hsol (hc₁.trans_le hm0.1) (hc₂.trans_le hm0.2.2.1) hne
  obtain ⟨_, _, hχ_lo, hθ_hi, _, _⟩ :=
    admissible_drift_pos hα hβ.le hν hγ.le hm0.2.1 hm0.2.2.1 hχ hθ
  have hβ2_hi : β * c₂_lo ≤ β * c₂_hi := mul_le_mul_of_nonneg_left (hm0.2.2.1.trans hm0.2.2.2) hβ.le
  have hγ1_lo : γ * c₁_lo ≤ γ * c₁_hi := mul_le_mul_of_nonneg_left (hm0.1.trans hm0.2.1) hγ.le
  have hχ_hi : 0 < β * c₂_hi + α * χ := by linarith
  have hθ_lo : 0 < γ * (μ - c₁_lo) + ν * θ := by linarith
  let k_lo := min (β * c₁_lo / (β * c₂_hi + α * χ)) (γ * c₂_lo / (γ * (μ - c₁_lo) + ν * θ))
  let k_hi := max (β * c₁_hi / (β * c₂_lo + α * χ)) (γ * c₂_hi / (γ * (μ - c₁_hi) + ν * θ))
  have hk_lo_pos : 0 < k_lo := lt_min (by positivity) (by positivity)
  refine ⟨c₀, C₀, hc₀, hc₀C₀, mul_pos hc₀ hk_lo_pos, fun t ht ↦ ?_⟩
  intro pEq lo hi
  have hpEq : (malthusianEquilMeanPrey α χ β (m₁ t) (m₂ t),
      malthusianEquilMeanPredator ν θ γ μ (m₁ t) (m₂ t)) = pEq := rfl
  have hlo_eq : c₀ * k_lo = lo := rfl
  have hhi_eq : C₀ * k_hi = hi := rfl
  have ⟨h1l, h1u, h2l, h2u⟩ := hm_bd t ht
  have hm1t : 0 < m₁ t := hc₁.trans_le h1l; have hm2t : 0 < m₂ t := hc₂.trans_le h2l
  have hc1_hi : 0 < c₁_hi := hm1t.trans_le h1u; have hc2_hi : 0 < c₂_hi := hm2t.trans_le h2u
  have hβ1l := mul_le_mul_of_nonneg_left h1l hβ.le; have hβ1u := mul_le_mul_of_nonneg_left h1u hβ.le
  have hβ2l := mul_le_mul_of_nonneg_left h2l hβ.le; have hβ2u := mul_le_mul_of_nonneg_left h2u hβ.le
  have hγ1l := mul_le_mul_of_nonneg_left h1l hγ.le; have hγ1u := mul_le_mul_of_nonneg_left h1u hγ.le
  have hγ2l := mul_le_mul_of_nonneg_left h2l hγ.le; have hγ2u := mul_le_mul_of_nonneg_left h2u hγ.le
  have hdr1 : 0 < β * m₂ t + α * χ := by linarith
  have hdr2 : 0 < γ * (μ - m₁ t) + ν * θ := by linarith
  have hdist_eq := (l1PairDist_malthusianEquilMean hβ hγ hm1t hm2t hdr1 hdr2).2
  rw [hpEq] at hdist_eq
  have ⟨hd_lo, hd_hi⟩ := hd_bd t ht
  have hw1_lo : k_lo ≤ β * m₁ t / (β * m₂ t + α * χ) :=
    (min_le_left _ _).trans (div_le_div₀ (by positivity) hβ1l hdr1 (by linarith))
  have hw2_lo : k_lo ≤ γ * m₂ t / (γ * (μ - m₁ t) + ν * θ) :=
    (min_le_right _ _).trans (div_le_div₀ (by positivity) hγ2l hdr2 (by linarith))
  have hw1_hi : β * m₁ t / (β * m₂ t + α * χ) ≤ k_hi :=
    (div_le_div₀ (by positivity) hβ1u hχ_lo (by linarith)).trans (le_max_left _ _)
  have hw2_hi : γ * m₂ t / (γ * (μ - m₁ t) + ν * θ) ≤ k_hi :=
    (div_le_div₀ (by positivity) hγ2u hθ_hi (by linarith)).trans (le_max_right _ _)
  have hlo : lo ≤ dist (m₁ t, m₂ t) pEq := by
    rw [← hlo_eq, hdist_eq]
    calc c₀ * k_lo ≤ max |m₁ t - (γ * μ - ν) / γ| |m₂ t - α / β| * k_lo :=
          mul_le_mul_of_nonneg_right hd_lo hk_lo_pos.le
      _ = max (|m₂ t - α / β| * k_lo) (|m₁ t - (γ * μ - ν) / γ| * k_lo) := by
          rw [max_comm, max_mul_of_nonneg _ _ hk_lo_pos.le]
      _ ≤ _ := max_le_max
          ((mul_le_mul_of_nonneg_left hw1_lo (abs_nonneg _)).trans_eq (by ring))
          ((mul_le_mul_of_nonneg_left hw2_lo (abs_nonneg _)).trans_eq (by ring))
  have hhi : dist (m₁ t, m₂ t) pEq ≤ hi := by
    have hk_hi_nn : 0 ≤ k_hi := hk_lo_pos.le.trans (hw1_lo.trans hw1_hi)
    rw [← hhi_eq, hdist_eq]
    calc _ ≤ max (|m₂ t - α / β| * k_hi) (|m₁ t - (γ * μ - ν) / γ| * k_hi) := max_le_max
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hw1_hi (abs_nonneg _)))
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hw2_hi (abs_nonneg _)))
      _ = max |m₁ t - (γ * μ - ν) / γ| |m₂ t - α / β| * k_hi := by
          rw [max_comm, max_mul_of_nonneg _ _ hk_hi_nn]
      _ ≤ C₀ * k_hi := mul_le_mul_of_nonneg_right hd_hi hk_hi_nn
  exact ⟨hlo, hhi, hlo.trans (dist_le_l1PairDist (m₁ t, m₂ t) pEq),
    (l1PairDist_le_two_mul_dist (m₁ t, m₂ t) pEq).trans
      (mul_le_mul_of_nonneg_left hhi zero_le_two)⟩

/-- Non-relaxation of `(m₁, m₂)` toward `(m₁^eq, m₂^eq)` as `t → ∞` in `dist` and `l1PairDist`. -/
theorem not_tendsto_malthusianEquilMean_dist {α χ ν θ β γ μ c₁_lo c₁_hi c₂_lo c₂_hi : ℝ}
    {m₁ m₂ : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hγ : 0 < γ) (hδ : 0 < γ * μ - ν)
    (hsol : ODE.IsLotkaVolterraSol α β (γ * μ - ν) γ m₁ m₂)
    (hc₁ : 0 < c₁_lo) (hc₂ : 0 < c₂_lo)
    (hm_bd : ∀ t ≥ 0, c₁_lo ≤ m₁ t ∧ m₁ t ≤ c₁_hi ∧ c₂_lo ≤ m₂ t ∧ m₂ t ≤ c₂_hi)
    (hχ : max (-1) (-(β / α) * c₂_lo) < χ) (hθ : max (-1) (-(γ / ν) * (μ - c₁_hi)) < θ)
    (hne : (m₁ 0, m₂ 0) ≠ ((γ * μ - ν) / γ, α / β)) :
    ¬ Tendsto (fun t ↦ dist (m₁ t, m₂ t) (malthusianEquilMeanPrey α χ β (m₁ t) (m₂ t),
        malthusianEquilMeanPredator ν θ γ μ (m₁ t) (m₂ t))) atTop (𝓝 0) ∧
    ¬ Tendsto (fun t ↦ l1PairDist (m₁ t, m₂ t) (malthusianEquilMeanPrey α χ β (m₁ t) (m₂ t),
        malthusianEquilMeanPredator ν θ γ μ (m₁ t) (m₂ t))) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, hlo_pos, hbd⟩ :=
    exists_pos_gap_malthusianEquilMean hα hβ hν hγ hδ hsol hc₁ hc₂ hm_bd hχ hθ hne
  exact ⟨fun h ↦ hlo_pos.not_ge
      (ge_of_tendsto h ((eventually_ge_atTop 0).mono fun t ht ↦ (hbd t ht).1)),
    fun h ↦ hlo_pos.not_ge
      (ge_of_tendsto h ((eventually_ge_atTop 0).mono fun t ht ↦ (hbd t ht).2.2.1))⟩

/-- Every positive non-equilibrium Lotka–Volterra trajectory crosses `m₂ t₁ = α / β` at some
`t₁ ≥ 0` with `m₁ t₁ ≠ (γ * μ - ν) / γ`, where `m₁^eq t₁ = m₁ t₁`, `m₂^eq t₁ ≠ α / β`, and the
Hamiltonian strictly increases: `H(m₁ t₁, m₂ t₁) < H(m₁^eq t₁, m₂^eq t₁)`. -/
theorem exists_crossing_of_isLotkaVolterraSol {α χ ν θ β γ μ c₁_lo c₁_hi c₂_lo : ℝ}
    {m₁ m₂ : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hγ : 0 < γ) (hδ : 0 < γ * μ - ν)
    (hsol : ODE.IsLotkaVolterraSol α β (γ * μ - ν) γ m₁ m₂)
    (hc₁ : 0 < c₁_lo) (hc₂ : 0 < c₂_lo)
    (hm_bd : ∀ t ≥ 0, c₁_lo ≤ m₁ t ∧ m₁ t ≤ c₁_hi ∧ c₂_lo ≤ m₂ t)
    (hχ : max (-1) (-(β / α) * c₂_lo) < χ) (hθ : max (-1) (-(γ / ν) * (μ - c₁_hi)) < θ)
    (hne : (m₁ 0, m₂ 0) ≠ ((γ * μ - ν) / γ, α / β)) :
    ∃ t₁ ≥ 0, m₂ t₁ = α / β ∧ m₁ t₁ ≠ (γ * μ - ν) / γ ∧
      malthusianEquilMeanPrey α χ β (m₁ t₁) (m₂ t₁) = m₁ t₁ ∧
      malthusianEquilMeanPredator ν θ γ μ (m₁ t₁) (m₂ t₁) ≠ α / β ∧
      ODE.lotkaVolterraHamiltonian α β (γ * μ - ν) γ (m₁ t₁) (m₂ t₁) <
        ODE.lotkaVolterraHamiltonian α β (γ * μ - ν) γ
          (malthusianEquilMeanPrey α χ β (m₁ t₁) (m₂ t₁))
          (malthusianEquilMeanPredator ν θ γ μ (m₁ t₁) (m₂ t₁)) := by
  set δ := γ * μ - ν
  have hm10 : 0 < m₁ 0 := hc₁.trans_le (hm_bd 0 le_rfl).1
  have hm20 : 0 < m₂ 0 := hc₂.trans_le (hm_bd 0 le_rfl).2.2
  have hpos := ODE.pos_of_isLotkaVolterraSol hsol hm10 hm20
  obtain ⟨c₁, C₁, c₂, C₂, hc₁', _, hc₂', _, hLV_bd⟩ :=
    ODE.exists_bounds_of_isLotkaVolterraSol hα hβ hδ hγ hsol hm10 hm20
  obtain ⟨c₀, _, hc₀, _, hd_bd, -⟩ :=
    ODE.exists_pos_dist_bounds_of_isLotkaVolterraSol hα hβ hδ hγ hsol hm10 hm20 hne
  have hhit : ∃ t₁ ≥ 0, m₂ t₁ = α / β := by
    by_contra! hno
    have hL_ex : ∃ L : ℝ, Tendsto m₁ atTop (𝓝 L) := by
      rcases lt_or_gt_of_ne (hno 0 le_rfl) with hlt0 | hgt0
      · have hlt : ∀ t ≥ 0, m₂ t < α / β := fun t ht ↦ by
          by_contra! hge
          rcases intermediate_value_Icc ht (hsol.continuousOn_snd.mono Icc_subset_Ici_self)
            ⟨hlt0.le, hge⟩ with ⟨s, hs, hms⟩
          exact hno s hs.1 hms
        have hmono : MonotoneOn m₁ (Ici 0) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hsol.continuousOn_fst
            (fun t ht ↦
              (hsol.hasDerivAt_fst (interior_Ici (a := (0 : ℝ)) ▸ ht).le).hasDerivWithinAt)
            (fun t ht ↦ by
              rw [interior_Ici] at ht
              have hbm := (lt_div_iff₀ hβ).mp (hlt t ht.le); nlinarith [(hpos t ht.le).1])
        exact ⟨_, TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici hmono
          ⟨C₁, by rintro _ ⟨t, ht, rfl⟩; exact (hLV_bd t ht).2.1⟩⟩
      · have hgt : ∀ t ≥ 0, α / β < m₂ t := fun t ht ↦ by
          by_contra! hle
          rcases intermediate_value_Icc' ht (hsol.continuousOn_snd.mono Icc_subset_Ici_self)
            ⟨hle, hgt0.le⟩ with ⟨s, hs, hms⟩
          exact hno s hs.1 hms
        have hanti : AntitoneOn m₁ (Ici 0) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hsol.continuousOn_fst
            (fun t ht ↦
              (hsol.hasDerivAt_fst (interior_Ici (a := (0 : ℝ)) ▸ ht).le).hasDerivWithinAt)
            (fun t ht ↦ by
              rw [interior_Ici] at ht
              have hbm := (div_lt_iff₀ hβ).mp (hgt t ht.le); nlinarith [(hpos t ht.le).1])
        exact ⟨_, TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici hanti
          ⟨c₁, by rintro _ ⟨t, ht, rfl⟩; exact (hLV_bd t ht).1⟩⟩
    obtain ⟨L, hL⟩ := hL_ex
    have hL_pos : 0 < L := hc₁'.trans_le
      (ge_of_tendsto hL ((eventually_ge_atTop 0).mono fun t ht ↦ (hLV_bd t ht).1))
    have hL_eq : L = δ / γ := by
      by_contra hL_ne
      let ε := |L - δ / γ| / 2; have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hL_ne))
      let κ := γ * ε; have hκ : 0 < κ := mul_pos hγ hε
      obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hL) ε hε
      let T := max T₀ 0; have hT : 0 ≤ T := le_max_right _ _
      have hC₂_pos : 0 < C₂ :=
        hc₂'.trans_le ((hLV_bd 0 le_rfl).2.2.1.trans (hLV_bd 0 le_rfl).2.2.2)
      let T' := T + (C₂ + 1) / (κ * c₂)
      have hTT' : T < T' := lt_add_of_pos_right T (div_pos (by linarith) (mul_pos hκ hc₂'))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope m₂
        (fun s ↦ -δ * m₂ s + γ * m₁ s * m₂ s) hTT'
        (hsol.continuousOn_snd.mono (fun s hs ↦ hT.trans hs.1))
        (fun s hs ↦ hsol.hasDerivAt_snd (hT.trans hs.1.le))
      have hξ0 : 0 ≤ ξ := hT.trans hξ.1.le
      have hm1_close : |m₁ ξ - L| < ε := by
        simpa [Real.dist_eq] using hT₀ ξ ((le_max_left _ _).trans hξ.1.le)
      have hm1_far : ε ≤ |m₁ ξ - δ / γ| := by
        have htri := abs_sub_le L (m₁ ξ) (δ / γ)
        rw [abs_sub_comm L (m₁ ξ)] at htri; dsimp [ε] at hm1_close ⊢; linarith
      have hgm : κ ≤ |γ * m₁ ξ - δ| := by
        calc κ = |γ| * ε := by rw [abs_of_pos hγ]
          _ ≤ |γ| * |m₁ ξ - δ / γ| := mul_le_mul_of_nonneg_left hm1_far (abs_nonneg _)
          _ = |γ * m₁ ξ - δ| := by rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hγ.ne']
      have hm2_ge : c₂ ≤ m₂ ξ := (hLV_bd ξ hξ0).2.2.1
      have hd_ge : κ * c₂ ≤ |(m₂ T' - m₂ T) / (T' - T)| := by
        rw [← hslope, show -δ * m₂ ξ + γ * m₁ ξ * m₂ ξ = (γ * m₁ ξ - δ) * m₂ ξ by ring,
          abs_mul, abs_of_pos (hc₂'.trans_le hm2_ge)]
        exact mul_le_mul hgm hm2_ge hc₂'.le (abs_nonneg _)
      rw [abs_div, abs_of_pos (sub_pos.mpr hTT')] at hd_ge
      have hmul := (le_div_iff₀ (sub_pos.mpr hTT')).mp hd_ge
      have hEqT : κ * c₂ * (T' - T) = C₂ + 1 := by
        dsimp [T']; rw [add_sub_cancel_left, mul_div_cancel₀ _ (mul_pos hκ hc₂').ne']
      have hm2T := hLV_bd T hT; have hm2T' := hLV_bd T' (hT.trans hTT'.le)
      have habs : |m₂ T' - m₂ T| ≤ C₂ := abs_le.mpr
        ⟨by linarith [hm2T.2.2.2, hm2T'.2.2.1, hc₂'], by linarith [hm2T'.2.2.2, hm2T.2.2.1, hc₂']⟩
      linarith
    rw [hL_eq] at hL hL_pos
    have hs : ∀ n : ℕ, ∃ s ∈ Ioo (n : ℝ) (n + 1),
        α * m₁ s - β * m₁ s * m₂ s = m₁ (n + 1) - m₁ n := fun n ↦ by
      obtain ⟨s, hs, hEq⟩ := exists_hasDerivAt_eq_slope m₁
        (fun u ↦ α * m₁ u - β * m₁ u * m₂ u) (by linarith : (n : ℝ) < n + 1)
        (hsol.continuousOn_fst.mono (fun u hu ↦ (Nat.cast_nonneg n).trans hu.1))
        (fun u hu ↦ hsol.hasDerivAt_fst ((Nat.cast_nonneg n).trans hu.1.le))
      exact ⟨s, hs, by rw [hEq, add_sub_cancel_left, div_one]⟩
    choose s hs_mem hs_eq using hs
    have hs1_lim : Tendsto (fun n : ℕ ↦ m₁ (s n)) atTop (𝓝 (δ / γ)) :=
      hL.comp (tendsto_atTop_mono (fun n ↦ (hs_mem n).1.le) tendsto_natCast_atTop_atTop)
    have hdiff_lim : Tendsto (fun n : ℕ ↦ m₁ (n + 1) - m₁ n) atTop (𝓝 0) := by
      simpa using (hL.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
        (hL.comp tendsto_natCast_atTop_atTop)
    have hquot_lim : Tendsto (fun n : ℕ ↦ (m₁ (n + 1) - m₁ n) / m₁ (s n)) atTop (𝓝 0) := by
      rw [← zero_div (δ / γ)]; exact hdiff_lim.div hs1_lim hL_pos.ne'
    have hs2_eq : ∀ n : ℕ, m₂ (s n) = (α - (m₁ (n + 1) - m₁ n) / m₁ (s n)) / β := fun n ↦ by
      have hm1s : m₁ (s n) ≠ 0 := (hpos (s n) ((Nat.cast_nonneg n).trans (hs_mem n).1.le)).1.ne'
      have := hs_eq n; field_simp [hm1s, hβ.ne'] at this ⊢; linarith
    have hs2_lim : Tendsto (fun n : ℕ ↦ m₂ (s n)) atTop (𝓝 (α / β)) := by
      simp_rw [hs2_eq]; simpa using (tendsto_const_nhds.sub hquot_lim).div_const β
    have hmax_lim : Tendsto (fun n : ℕ ↦ max |m₁ (s n) - δ / γ| |m₂ (s n) - α / β|)
        atTop (𝓝 0) := by
      simpa using ((hs1_lim.sub_const (δ / γ)).abs).max ((hs2_lim.sub_const (α / β)).abs)
    exact hc₀.not_ge (ge_of_tendsto' hmax_lim fun n ↦
      (hd_bd (s n) ((Nat.cast_nonneg n).trans (hs_mem n).1.le)).1)
  obtain ⟨t₁, ht₁, hm2_eq⟩ := hhit
  have hm1_ne : m₁ t₁ ≠ δ / γ := fun hm1_eq ↦ by
    have hH_const := ODE.lotkaVolterraHamiltonian_const_of_init_pos hsol hm10 hm20 t₁ ht₁
    rw [hm1_eq, hm2_eq] at hH_const
    exact hne (Prod.ext_iff.mpr ((ODE.lotkaVolterraHamiltonian_eq_min_iff
      hα hβ hδ hγ hm10 hm20).mp hH_const.symm))
  obtain ⟨hχ1, hθ1, _, _, _, hdr2⟩ := admissible_drift_pos hα hβ.le hν hγ.le
    (hm_bd t₁ ht₁).2.1 (hm_bd t₁ ht₁).2.2 hχ hθ
  have hm1eq : malthusianEquilMeanPrey α χ β (m₁ t₁) (m₂ t₁) = m₁ t₁ := by
    rw [malthusianEquilMeanPrey_apply, hm2_eq,
      show β * (α / β) + α * χ = α * (χ + 1) by field_simp [hβ.ne']; ring]
    have : α * (χ + 1) ≠ 0 := by positivity
    field_simp
  let yEq := malthusianEquilMeanPredator ν θ γ μ (m₁ t₁) (m₂ t₁)
  have hm2eq_pos : 0 < yEq := by
    dsimp [yEq]; rw [malthusianEquilMeanPredator_apply, hm2_eq]; positivity
  have hm2eq_ne : yEq ≠ α / β := fun hEq ↦ by
    dsimp [yEq] at hEq
    rw [malthusianEquilMeanPredator_apply, hm2_eq, div_eq_iff hdr2.ne'] at hEq
    have hlin : ν * (θ + 1) = γ * (μ - m₁ t₁) + ν * θ :=
      mul_left_cancel₀ (div_ne_zero hα.ne' hβ.ne') (by linarith)
    exact hm1_ne (by dsimp [δ]; rw [eq_div_iff hγ.ne']; linarith)
  refine ⟨t₁, ht₁, hm2_eq, hm1_ne, hm1eq, hm2eq_ne, ?_⟩
  change ODE.lotkaVolterraHamiltonian α β δ γ (m₁ t₁) (m₂ t₁) <
    ODE.lotkaVolterraHamiltonian α β δ γ (malthusianEquilMeanPrey α χ β (m₁ t₁) (m₂ t₁)) yEq
  rw [hm1eq, hm2_eq]
  have hmin_le := ODE.lotkaVolterraHamiltonian_min hα hβ hδ hγ (div_pos hδ hγ) hm2eq_pos
  have hmin_ne : ODE.lotkaVolterraHamiltonian α β δ γ (δ / γ) yEq ≠
      ODE.lotkaVolterraHamiltonian α β δ γ (δ / γ) (α / β) := fun hEq ↦
    hm2eq_ne ((ODE.lotkaVolterraHamiltonian_eq_min_iff hα hβ hδ hγ
      (div_pos hδ hγ) hm2eq_pos).mp hEq).2
  have hmin_lt := lt_of_le_of_ne hmin_le hmin_ne.symm
  rw [ODE.lotkaVolterraHamiltonian_apply, ODE.lotkaVolterraHamiltonian_apply] at hmin_lt ⊢
  linarith

/-- Non-coincidence of Hamiltonians and distinctness of closed orbit images `(m₁, m₂) '' [0, ∞)`
and `(m₁^eq, m₂^eq) '' [0, ∞)` for any positive non-equilibrium Lotka–Volterra trajectory. -/
theorem orbit_image_ne_malthusianEquilMean {α χ ν θ β γ μ c₁_lo c₁_hi c₂_lo : ℝ}
    {m₁ m₂ : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hγ : 0 < γ) (hδ : 0 < γ * μ - ν)
    (hsol : ODE.IsLotkaVolterraSol α β (γ * μ - ν) γ m₁ m₂)
    (hc₁ : 0 < c₁_lo) (hc₂ : 0 < c₂_lo)
    (hm_bd : ∀ t ≥ 0, c₁_lo ≤ m₁ t ∧ m₁ t ≤ c₁_hi ∧ c₂_lo ≤ m₂ t)
    (hχ : max (-1) (-(β / α) * c₂_lo) < χ) (hθ : max (-1) (-(γ / ν) * (μ - c₁_hi)) < θ)
    (hne : (m₁ 0, m₂ 0) ≠ ((γ * μ - ν) / γ, α / β)) :
    ¬ EqOn (fun t ↦ ODE.lotkaVolterraHamiltonian α β (γ * μ - ν) γ (m₁ t) (m₂ t))
      (fun t ↦ ODE.lotkaVolterraHamiltonian α β (γ * μ - ν) γ
        (malthusianEquilMeanPrey α χ β (m₁ t) (m₂ t))
        (malthusianEquilMeanPredator ν θ γ μ (m₁ t) (m₂ t))) (Ici 0) ∧
    (fun t ↦ (m₁ t, m₂ t)) '' Ici 0 ≠
      (fun t ↦ (malthusianEquilMeanPrey α χ β (m₁ t) (m₂ t),
        malthusianEquilMeanPredator ν θ γ μ (m₁ t) (m₂ t))) '' Ici 0 := by
  obtain ⟨t₁, ht₁, _, _, _, _, hH_lt⟩ :=
    exists_crossing_of_isLotkaVolterraSol hα hβ hν hγ hδ hsol hc₁ hc₂ hm_bd hχ hθ hne
  refine ⟨fun hEq ↦ hH_lt.ne (hEq ht₁), fun hImg ↦ ?_⟩
  have hmem : (malthusianEquilMeanPrey α χ β (m₁ t₁) (m₂ t₁),
      malthusianEquilMeanPredator ν θ γ μ (m₁ t₁) (m₂ t₁)) ∈ (fun t ↦ (m₁ t, m₂ t)) '' Ici 0 := by
    rw [hImg]; exact ⟨t₁, ht₁, rfl⟩
  rcases hmem with ⟨s, hs, hs_eq⟩; obtain ⟨hs1, hs2⟩ := Prod.mk.inj hs_eq
  have hm0 := hm_bd 0 le_rfl
  have hHs := ODE.lotkaVolterraHamiltonian_const_of_init_pos hsol
    (hc₁.trans_le hm0.1) (hc₂.trans_le hm0.2.2) s hs
  have hHt1 := ODE.lotkaVolterraHamiltonian_const_of_init_pos hsol
    (hc₁.trans_le hm0.1) (hc₂.trans_le hm0.2.2) t₁ ht₁
  rw [hs1, hs2] at hHs; linarith

/-! ### Section 3.5: Rescaled Populations, Equilibrium Variances, and Variance Fixed Point -/

/-- Prey mean/population rescaling factor `((β * m₂ - α) / (α * (χ + 1))) + 1`. -/
noncomputable def malthusianPreyRescale (α χ β m₂ : ℝ) : ℝ := (β * m₂ - α) / (α * (χ + 1)) + 1
theorem malthusianPreyRescale_def :
    malthusianPreyRescale = fun α χ β m₂ ↦ (β * m₂ - α) / (α * (χ + 1)) + 1 := by rfl
@[simp, grind =] theorem malthusianPreyRescale_apply (α χ β m₂ : ℝ) :
    malthusianPreyRescale α χ β m₂ = (β * m₂ - α) / (α * (χ + 1)) + 1 := by rfl
/-- Predator mean/population rescaling factor `((γ * μ - ν - γ * m₁) / (ν * (θ + 1))) + 1`. -/
noncomputable def malthusianPredatorRescale (ν θ γ μ m₁ : ℝ) : ℝ :=
  (γ * μ - ν - γ * m₁) / (ν * (θ + 1)) + 1
theorem malthusianPredatorRescale_def : malthusianPredatorRescale =
    fun ν θ γ μ m₁ ↦ (γ * μ - ν - γ * m₁) / (ν * (θ + 1)) + 1 := by rfl
@[simp, grind =] theorem malthusianPredatorRescale_apply (ν θ γ μ m₁ : ℝ) :
    malthusianPredatorRescale ν θ γ μ m₁ = (γ * μ - ν - γ * m₁) / (ν * (θ + 1)) + 1 := by rfl

/-- Positivity, unit value at `m*`, and mean-recovery identities for the rescaling factors. -/
theorem malthusianRescale_properties {α χ ν θ β γ μ m₁ m₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hγ : 0 < γ) (hχ : -1 < χ) (hθ : -1 < θ)
    (hdr1 : 0 < β * m₂ + α * χ) (hdr2 : 0 < γ * (μ - m₁) + ν * θ) :
    malthusianPreyRescale α χ β m₂ = (β * m₂ + α * χ) / (α * (χ + 1)) ∧
    malthusianPredatorRescale ν θ γ μ m₁ = (γ * (μ - m₁) + ν * θ) / (ν * (θ + 1)) ∧
    0 < malthusianPreyRescale α χ β m₂ ∧ 0 < malthusianPredatorRescale ν θ γ μ m₁ ∧
    malthusianPreyRescale α χ β (α / β) = 1 ∧
    malthusianPredatorRescale ν θ γ μ ((γ * μ - ν) / γ) = 1 ∧
    malthusianPreyRescale α χ β m₂ * malthusianEquilMeanPrey α χ β m₁ m₂ = m₁ ∧
    malthusianPredatorRescale ν θ γ μ m₁ * malthusianEquilMeanPredator ν θ γ μ m₁ m₂ = m₂ := by
  have hχ1 : 0 < χ + 1 := by linarith
  have hθ1 : 0 < θ + 1 := by linarith
  have h1 : malthusianPreyRescale α χ β m₂ = (β * m₂ + α * χ) / (α * (χ + 1)) := by
    rw [malthusianPreyRescale_apply]; field_simp [hα.ne', hχ1.ne']; ring
  have h2 : malthusianPredatorRescale ν θ γ μ m₁ = (γ * (μ - m₁) + ν * θ) / (ν * (θ + 1)) := by
    rw [malthusianPredatorRescale_apply]; field_simp [hν.ne', hθ1.ne']; ring
  exact ⟨h1, h2, h1.symm ▸ div_pos hdr1 (by positivity), h2.symm ▸ div_pos hdr2 (by positivity),
    by rw [malthusianPreyRescale_apply]; field_simp [hβ.ne', hα.ne', hχ1.ne']; ring,
    by rw [malthusianPredatorRescale_apply]; field_simp [hγ.ne', hν.ne', hθ1.ne']; ring,
    by rw [h1, malthusianEquilMeanPrey_apply]; field_simp [hα.ne', hχ1.ne', hdr1.ne'],
    by rw [h2, malthusianEquilMeanPredator_apply]; field_simp [hν.ne', hθ1.ne', hdr2.ne']⟩

/-- Local Gamma equilibrium prey variance
`v₁^eq = σ₁ * α * (χ + 1) * m₁ * m₂ / (2 * (β * m₂ + α * χ) ^ 2)`. -/
noncomputable def malthusianEquilVarPrey (α χ β σ₁ m₁ m₂ : ℝ) : ℝ :=
  σ₁ * α * (χ + 1) * m₁ * m₂ / (2 * (β * m₂ + α * χ) ^ 2)
theorem malthusianEquilVarPrey_def : malthusianEquilVarPrey = fun α χ β σ₁ m₁ m₂ ↦
    σ₁ * α * (χ + 1) * m₁ * m₂ / (2 * (β * m₂ + α * χ) ^ 2) := by rfl
@[simp, grind =] theorem malthusianEquilVarPrey_apply (α χ β σ₁ m₁ m₂ : ℝ) :
    malthusianEquilVarPrey α χ β σ₁ m₁ m₂ =
      σ₁ * α * (χ + 1) * m₁ * m₂ / (2 * (β * m₂ + α * χ) ^ 2) := by rfl
/-- Local Gamma equilibrium predator variance
`v₂^eq = σ₂ * ν * (θ + 1) * m₁ * m₂ / (2 * (γ * (μ - m₁) + ν * θ) ^ 2)`. -/
noncomputable def malthusianEquilVarPredator (ν θ γ μ σ₂ m₁ m₂ : ℝ) : ℝ :=
  σ₂ * ν * (θ + 1) * m₁ * m₂ / (2 * (γ * (μ - m₁) + ν * θ) ^ 2)
theorem malthusianEquilVarPredator_def : malthusianEquilVarPredator = fun ν θ γ μ σ₂ m₁ m₂ ↦
    σ₂ * ν * (θ + 1) * m₁ * m₂ / (2 * (γ * (μ - m₁) + ν * θ) ^ 2) := by rfl
@[simp, grind =] theorem malthusianEquilVarPredator_apply (ν θ γ μ σ₂ m₁ m₂ : ℝ) :
    malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂ =
      σ₂ * ν * (θ + 1) * m₁ * m₂ / (2 * (γ * (μ - m₁) + ν * θ) ^ 2) := by rfl

/-- Variances of the `p = 1 / 2` Gamma quasi-equilibria and their factored representations. -/
theorem posVariance_malthusianGammaEquil {α χ ν θ β γ μ σ₁ σ₂ m₁ m₂ : ℝ}
    (hα : 0 < α) (hν : 0 < ν) (hχ : -1 < χ) (hθ : -1 < θ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdr1 : 0 < β * m₂ + α * χ) (hdr2 : 0 < γ * (μ - m₁) + ν * θ) :
    posVariance (malthusianGammaPreyEquil α χ β σ₁ m₁ m₂) =
      malthusianEquilVarPrey α χ β σ₁ m₁ m₂ ∧
    posVariance (malthusianGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂) =
      malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂ ∧
    malthusianEquilVarPrey α χ β σ₁ m₁ m₂ =
      σ₁ * malthusianEquilMeanPrey α χ β m₁ m₂ * m₂ / (2 * (β * m₂ + α * χ)) ∧
    malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂ =
      σ₂ * m₁ * malthusianEquilMeanPredator ν θ γ μ m₁ m₂ / (2 * (γ * (μ - m₁) + ν * θ)) := by
  have hχ1 : 0 < χ + 1 := by linarith
  have hθ1 : 0 < θ + 1 := by linarith
  refine ⟨?_, ?_,
    by rw [malthusianEquilVarPrey_apply, malthusianEquilMeanPrey_apply]; field_simp [hdr1.ne'],
    by rw [malthusianEquilVarPredator_apply, malthusianEquilMeanPredator_apply]
       field_simp [hdr2.ne']⟩
  · rw [malthusianGammaPreyEquil_def, posVariance_gammaPDFReal
      (by rw [malthusianGammaPreyShape_apply]; positivity)
      (by rw [malthusianGammaPreyRate_apply]; positivity),
      malthusianGammaPreyShape_apply, malthusianGammaPreyRate_apply, malthusianEquilVarPrey_apply]
    field_simp [hσ₁.ne', hm₂.ne', hdr1.ne']
  · rw [malthusianGammaPredatorEquil_def, posVariance_gammaPDFReal
      (by rw [malthusianGammaPredatorShape_apply]; positivity)
      (by rw [malthusianGammaPredatorRate_apply]; positivity),
      malthusianGammaPredatorShape_apply, malthusianGammaPredatorRate_apply,
      malthusianEquilVarPredator_apply]
    field_simp [hσ₂.ne', hm₁.ne', hdr2.ne']

/-- Macroscopic variance equilibrium
`v* = (δ * σ₁ / (2 * β * γ * (χ + 1)), α * δ * σ₂ / (2 * β * γ * ν * (θ + 1)))`. -/
noncomputable def malthusianVarEquil (α χ ν θ β δ γ σ₁ σ₂ : ℝ) : ℝ × ℝ :=
  (δ * σ₁ / (2 * β * γ * (χ + 1)), α * δ * σ₂ / (2 * β * γ * ν * (θ + 1)))
theorem malthusianVarEquil_def (α χ ν θ β δ γ σ₁ σ₂ : ℝ) :
    malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂ =
      (δ * σ₁ / (2 * β * γ * (χ + 1)), α * δ * σ₂ / (2 * β * γ * ν * (θ + 1))) := by rfl
@[simp, grind =] theorem malthusianVarEquil_fst (α χ ν θ β δ γ σ₁ σ₂ : ℝ) :
    (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).1 = δ * σ₁ / (2 * β * γ * (χ + 1)) := by rfl
@[simp, grind =] theorem malthusianVarEquil_snd (α χ ν θ β δ γ σ₁ σ₂ : ℝ) :
    (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).2 = α * δ * σ₂ / (2 * β * γ * ν * (θ + 1)) := by rfl

/-- Nullcline cancellation for the `p = 1 / 2` variance ODEs, uniqueness of the joint `(m*, v*)`
equilibrium, and coincidence with `(v₁^eq, v₂^eq)` at `m*`. -/
theorem malthusianVarEquil_characterization {α χ ν θ β γ μ σ₁ σ₂ m₁ m₂ v₁ v₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hγ : 0 < γ) (hχ : -1 < χ) (hθ : -1 < θ)
    (hdr1 : 0 < β * m₂ + α * χ) (hdr2 : 0 < γ * (μ - m₁) + ν * θ) :
    let δ := γ * μ - ν
    (-2 * (β * m₂ + α * χ) * v₁ + σ₁ * m₁ * m₂ = 0 ∧
      -2 * (γ * (μ - m₁) + ν * θ) * v₂ + σ₂ * m₁ * m₂ = 0 ↔
      v₁ = σ₁ * m₁ * m₂ / (2 * (β * m₂ + α * χ)) ∧
      v₂ = σ₂ * m₁ * m₂ / (2 * (γ * (μ - m₁) + ν * θ))) ∧
    (m₁ ≠ 0 → m₂ ≠ 0 →
      (α * m₁ - β * m₁ * m₂ = 0 ∧ -δ * m₂ + γ * m₁ * m₂ = 0 ∧
        -2 * (β * m₂ + α * χ) * v₁ + σ₁ * m₁ * m₂ = 0 ∧
        -2 * (γ * (μ - m₁) + ν * θ) * v₂ + σ₂ * m₁ * m₂ = 0 ↔
        (m₁, m₂) = ODE.lotkaVolterraEquil α β δ γ ∧
        (v₁, v₂) = malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂)) ∧
    (malthusianEquilVarPrey α χ β σ₁ (δ / γ) (α / β),
      malthusianEquilVarPredator ν θ γ μ σ₂ (δ / γ) (α / β)) =
      malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂ := by
  intro δ
  have hχ1 : 0 < χ + 1 := by linarith
  have hθ1 : 0 < θ + 1 := by linarith
  have hnull : ∀ {x y u w : ℝ}, 0 < β * y + α * χ → 0 < γ * (μ - x) + ν * θ →
      (-2 * (β * y + α * χ) * u + σ₁ * x * y = 0 ∧
        -2 * (γ * (μ - x) + ν * θ) * w + σ₂ * x * y = 0 ↔
        u = σ₁ * x * y / (2 * (β * y + α * χ)) ∧ w = σ₂ * x * y / (2 * (γ * (μ - x) + ν * θ))) :=
    fun hd1 hd2 ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨(eq_div_iff (mul_ne_zero two_ne_zero hd1.ne')).mpr (by linarith),
          (eq_div_iff (mul_ne_zero two_ne_zero hd2.ne')).mpr (by linarith)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by rw [h1]; field_simp [hd1.ne']; ring,
          by rw [h2]; field_simp [hd2.ne']; ring⟩⟩
  have hdr1_eq : β * (α / β) + α * χ = α * (χ + 1) := by field_simp [hβ.ne']; ring
  have hdr2_eq : γ * (μ - δ / γ) + ν * θ = ν * (θ + 1) := by dsimp [δ]; field_simp [hγ.ne']; ring
  have hv1_star : σ₁ * (δ / γ) * (α / β) / (2 * (β * (α / β) + α * χ)) =
      (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).1 := by
    rw [hdr1_eq, malthusianVarEquil_fst]; field_simp [hα.ne', hβ.ne', hγ.ne', hχ1.ne']
  have hv2_star : σ₂ * (δ / γ) * (α / β) / (2 * (γ * (μ - δ / γ) + ν * θ)) =
      (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).2 := by
    rw [hdr2_eq, malthusianVarEquil_snd]; field_simp [hα.ne', hβ.ne', hν.ne', hγ.ne', hθ1.ne']
  refine ⟨hnull hdr1 hdr2, fun hm1 hm2 ↦ ⟨?_, ?_⟩, Prod.ext ?_ ?_⟩
  · rintro ⟨hlv1, hlv2, hv1, hv2⟩
    have hm_eq := ODE.eq_lotkaVolterraEquil_of_deriv_zero hβ.ne' hγ.ne' hm1 hm2 hlv1 hlv2
    rw [ODE.lotkaVolterraEquil_def] at hm_eq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm_eq
    obtain ⟨ru, rw⟩ := (hnull hdr1 hdr2).mp ⟨hv1, hv2⟩
    exact ⟨(ODE.lotkaVolterraEquil_def _ _ _ _).symm,
      Prod.ext (ru.trans hv1_star) (rw.trans hv2_star)⟩
  · rintro ⟨hm_eq, hv_eq⟩
    rw [ODE.lotkaVolterraEquil_def] at hm_eq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm_eq
    obtain ⟨hv1, hv2⟩ := Prod.ext_iff.mp hv_eq
    have hd1s : 0 < β * (α / β) + α * χ := hdr1_eq.symm ▸ mul_pos hα hχ1
    have hd2s : 0 < γ * (μ - δ / γ) + ν * θ := hdr2_eq.symm ▸ mul_pos hν hθ1
    have hvw := (hnull hd1s hd2s).mpr ⟨hv1.trans hv1_star.symm, hv2.trans hv2_star.symm⟩
    exact ⟨by field_simp [hβ.ne']; ring, by field_simp [hγ.ne']; ring, hvw.1, hvw.2⟩
  · rw [malthusianEquilVarPrey_apply, hdr1_eq, malthusianVarEquil_fst]
    field_simp [hα.ne', hβ.ne', hγ.ne', hχ1.ne']
  · rw [malthusianEquilVarPredator_apply, hdr2_eq, malthusianVarEquil_snd]
    field_simp [hα.ne', hβ.ne', hν.ne', hγ.ne', hθ1.ne']

/-- `(v₁^eq, v₂^eq)` matches the `p = 1 / 2` variance nullclines if and only if `(m₁, m₂) = m*`,
where `(v₁^eq, v₂^eq) = v*`. -/
theorem malthusianEquilVar_eq_nullcline_iff {α χ ν θ β γ μ σ₁ σ₂ m₁ m₂ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd₁ : 0 < β * m₂ + α * χ)
    (hd₂ : 0 < γ * (μ - m₁) + ν * θ) :
    ((malthusianEquilVarPrey α χ β σ₁ m₁ m₂ = σ₁ * m₁ * m₂ / (2 * (β * m₂ + α * χ)) ∧
      malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂ =
        σ₂ * m₁ * m₂ / (2 * (γ * (μ - m₁) + ν * θ))) ↔
      (m₁, m₂) = ODE.lotkaVolterraEquil α β (γ * μ - ν) γ) ∧
    ((m₁, m₂) = ODE.lotkaVolterraEquil α β (γ * μ - ν) γ →
      (malthusianEquilVarPrey α χ β σ₁ m₁ m₂,
        malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂) =
        malthusianVarEquil α χ ν θ β (γ * μ - ν) γ σ₁ σ₂) := by
  refine ⟨?_, fun hm_eq ↦ ?_⟩
  · have hv1_eq : malthusianEquilVarPrey α χ β σ₁ m₁ m₂ =
        σ₁ * malthusianEquilMeanPrey α χ β m₁ m₂ * m₂ / (2 * (β * m₂ + α * χ)) := by
      rw [malthusianEquilVarPrey_apply, malthusianEquilMeanPrey_apply]; field_simp [hd₁.ne']
    have hv2_eq : malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂ =
        σ₂ * m₁ * malthusianEquilMeanPredator ν θ γ μ m₁ m₂ / (2 * (γ * (μ - m₁) + ν * θ)) := by
      rw [malthusianEquilVarPredator_apply, malthusianEquilMeanPredator_apply]; field_simp [hd₂.ne']
    have h1_iff : malthusianEquilVarPrey α χ β σ₁ m₁ m₂ =
        σ₁ * m₁ * m₂ / (2 * (β * m₂ + α * χ)) ↔
        malthusianEquilMeanPrey α χ β m₁ m₂ = m₁ := by
      rw [hv1_eq]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
      have hc : 2 * (β * m₂ + α * χ) ≠ 0 := mul_ne_zero two_ne_zero hd₁.ne'
      have hmul := (div_left_inj₀ hc).mp h
      exact mul_left_cancel₀ (mul_ne_zero hσ₁.ne' hm₂.ne') (by linarith)
    have h2_iff : malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂ =
        σ₂ * m₁ * m₂ / (2 * (γ * (μ - m₁) + ν * θ)) ↔
        malthusianEquilMeanPredator ν θ γ μ m₁ m₂ = m₂ := by
      rw [hv2_eq]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
      have hc : 2 * (γ * (μ - m₁) + ν * θ) ≠ 0 := mul_ne_zero two_ne_zero hd₂.ne'
      have hmul := (div_left_inj₀ hc).mp h
      exact mul_left_cancel₀ (mul_ne_zero hσ₂.ne' hm₁.ne') (by linarith)
    rw [h1_iff, h2_iff]
    exact malthusianEquilMean_fixedPoint_iff hβ hγ hm₁ hm₂ hd₁ hd₂
  · obtain ⟨hm1_eq, hm2_eq⟩ := Prod.ext_iff.mp hm_eq
    dsimp only at hm1_eq hm2_eq
    rw [ODE.lotkaVolterraEquil_fst] at hm1_eq; rw [ODE.lotkaVolterraEquil_snd] at hm2_eq
    rw [hm2_eq] at hd₁; rw [hm1_eq] at hd₂
    have hdr1 : β * (α / β) + α * χ = α * (χ + 1) := by field_simp [hβ.ne']; ring
    have hdr2 : γ * (μ - (γ * μ - ν) / γ) + ν * θ = ν * (θ + 1) := by field_simp [hγ.ne']; ring
    rw [hdr1] at hd₁; rw [hdr2] at hd₂
    have ⟨hα_ne, hχ1_ne⟩ := mul_ne_zero_iff.mp hd₁.ne'
    have ⟨hν_ne, hθ1_ne⟩ := mul_ne_zero_iff.mp hd₂.ne'
    rw [hm1_eq, hm2_eq]
    refine Prod.ext ?_ ?_
    · rw [malthusianEquilVarPrey_apply, hdr1, malthusianVarEquil_fst]
      field_simp [hα_ne, hβ.ne', hγ.ne', hχ1_ne]
    · rw [malthusianEquilVarPredator_apply, hdr2, malthusianVarEquil_snd]
      field_simp [hα_ne, hβ.ne', hν_ne, hγ.ne', hθ1_ne]

/-- Uniform positive upper bound `dist (v₁ t, v₂ t) (v₁^eq t, v₂^eq t) ≤ C` on `[0, ∞)`. -/
theorem exists_pos_upper_bound_dist_malthusianEquilVar
    {α χ ν θ β γ μ σ₁ σ₂ c₁_lo c₁_hi c₂_lo c₂_hi : ℝ} {m₁ m₂ v₁ v₂ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hν : 0 < ν) (hγ : 0 ≤ γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hm₁_cont : ContinuousOn m₁ (Ici 0)) (hm₂_cont : ContinuousOn m₂ (Ici 0))
    (hc₁ : 0 < c₁_lo) (hc₂ : 0 < c₂_lo)
    (hm_bd : ∀ t ≥ 0, c₁_lo ≤ m₁ t ∧ m₁ t ≤ c₁_hi ∧ c₂_lo ≤ m₂ t ∧ m₂ t ≤ c₂_hi)
    (hχ : max (-1) (-(β / α) * c₂_lo) < χ) (hθ : max (-1) (-(γ / ν) * (μ - c₁_hi)) < θ)
    (hv₁0 : 0 ≤ v₁ 0) (hv₂0 : 0 ≤ v₂ 0)
    (hv₁ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (β * m₂ t + α * χ))
      (fun t ↦ σ₁ * m₁ t * m₂ t) v₁)
    (hv₂ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (γ * (μ - m₁ t) + ν * θ))
      (fun t ↦ σ₂ * m₁ t * m₂ t) v₂) :
    ∃ C > 0, ∀ t ≥ 0,
      dist (v₁ t, v₂ t) (malthusianEquilVarPrey α χ β σ₁ (m₁ t) (m₂ t),
        malthusianEquilVarPredator ν θ γ μ σ₂ (m₁ t) (m₂ t)) ≤ C := by
  have hm0 := hm_bd 0 le_rfl
  obtain ⟨hχ1, hθ1, hζ₁, hζ₂, _, _⟩ :=
    admissible_drift_pos hα hβ hν hγ hm0.2.1 hm0.2.2.1 hχ hθ
  let ζ₁ := β * c₂_lo + α * χ; let ζ₂ := γ * (μ - c₁_hi) + ν * θ
  have hc1_hi : 0 < c₁_hi := (hc₁.trans_le hm0.1).trans_le hm0.2.1
  have hc2_hi : 0 < c₂_hi := (hc₂.trans_le hm0.2.2.1).trans_le hm0.2.2.2
  let V₁ := max (v₁ 0) ((σ₁ / (2 * ζ₁)) * c₁_hi * c₂_hi)
  let V₂ := max (v₂ 0) ((σ₂ / (2 * ζ₂)) * c₁_hi * c₂_hi)
  let E₁ := σ₁ * α * (χ + 1) * c₁_hi * c₂_hi / (2 * ζ₁ ^ 2)
  let E₂ := σ₂ * ν * (θ + 1) * c₁_hi * c₂_hi / (2 * ζ₂ ^ 2)
  refine ⟨max (V₁ + E₁) (V₂ + E₂), lt_max_of_lt_left (add_pos_of_nonneg_of_pos
    (hv₁0.trans (le_max_left _ _)) (by dsimp [E₁]; positivity)), fun t ht ↦ ?_⟩
  have hvb := malthusianVariance_bounds_of_damping hβ hγ hσ₁.le hσ₂.le hm₁_cont hm₂_cont
    hc₁.le hc₂.le hm_bd hζ₁ le_rfl hζ₂ le_rfl hv₁0 hv₂0 hv₁ hv₂ ht
  have ⟨h1l, h1u, h2l, h2u⟩ := hm_bd t ht
  have hm1t : 0 ≤ m₁ t := hc₁.le.trans h1l; have hm2t : 0 ≤ m₂ t := hc₂.le.trans h2l
  have hdr1 : ζ₁ ≤ β * m₂ t + α * χ := by dsimp [ζ₁]; nlinarith
  have hdr2 : ζ₂ ≤ γ * (μ - m₁ t) + ν * θ := by dsimp [ζ₂]; nlinarith
  have he1_nn : 0 ≤ malthusianEquilVarPrey α χ β σ₁ (m₁ t) (m₂ t) := by
    rw [malthusianEquilVarPrey_apply]; positivity
  have he2_nn : 0 ≤ malthusianEquilVarPredator ν θ γ μ σ₂ (m₁ t) (m₂ t) := by
    rw [malthusianEquilVarPredator_apply]; positivity
  have he1_le : malthusianEquilVarPrey α χ β σ₁ (m₁ t) (m₂ t) ≤ E₁ := by
    rw [malthusianEquilVarPrey_apply]; dsimp [E₁]
    exact div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left h1u (by positivity)) h2u hm2t (by positivity))
      (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hζ₁.le hdr1 2) (by norm_num))
  have he2_le : malthusianEquilVarPredator ν θ γ μ σ₂ (m₁ t) (m₂ t) ≤ E₂ := by
    rw [malthusianEquilVarPredator_apply]; dsimp [E₂]
    exact div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left h1u (by positivity)) h2u hm2t (by positivity))
      (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hζ₂.le hdr2 2) (by norm_num))
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_
  · have htri := abs_sub (v₁ t) (malthusianEquilVarPrey α χ β σ₁ (m₁ t) (m₂ t))
    rw [abs_of_nonneg hvb.1, abs_of_nonneg he1_nn] at htri
    exact (htri.trans (add_le_add hvb.2.2.1 he1_le)).trans (le_max_left _ _)
  · have htri := abs_sub (v₂ t) (malthusianEquilVarPredator ν θ γ μ σ₂ (m₁ t) (m₂ t))
    rw [abs_of_nonneg hvb.2.2.2.1, abs_of_nonneg he2_nn] at htri
    exact (htri.trans (add_le_add hvb.2.2.2.2.2 he2_le)).trans (le_max_right _ _)

/-- For any positive Lotka–Volterra trajectory `(m₁, m₂)` bounded in `[c₁_lo, c₁_hi] × [c₂_lo,
c₂_hi]` under admissible `(χ, θ)`, there exists a period `T > 0` and a unique nonnegative
`T`-periodic variance solution `(v₁^per, v₂^per)` on `[0, ∞)` attracting every variance solution
`(v₁, v₂)` exponentially as `t → ∞`, while `(m₁, m₂)`, `(m₁^eq, m₂^eq)`, and `(v₁^eq, v₂^eq)`
are `T`-periodic. Whenever `(m₁ 0, m₂ 0) ≠ m*` and `0 < σ₁, σ₂`, both `(v₁^per, v₂^per)` and
`(v₁^eq, v₂^eq)` are non-constant and `(v₁^eq, v₂^eq)` strictly avoids `v*`. -/
theorem exists_periodic_malthusianVariance_and_tendsto
    {α χ ν θ β γ μ σ₁ σ₂ c₁_lo c₁_hi c₂_lo c₂_hi : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hγ : 0 < γ) (hδ : 0 < γ * μ - ν)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hsol : ODE.IsLotkaVolterraSol α β (γ * μ - ν) γ m₁ m₂)
    (hc₁ : 0 < c₁_lo) (hc₂ : 0 < c₂_lo)
    (hm_bd : ∀ t ≥ 0, c₁_lo ≤ m₁ t ∧ m₁ t ≤ c₁_hi ∧ c₂_lo ≤ m₂ t ∧ m₂ t ≤ c₂_hi)
    (hχ : max (-1) (-(β / α) * c₂_lo) < χ) (hθ : max (-1) (-(γ / ν) * (μ - c₁_hi)) < θ) :
    let ζ₁ := β * c₂_lo + α * χ
    let ζ₂ := γ * (μ - c₁_hi) + ν * θ
    let a₁ := fun t ↦ 2 * (β * m₂ t + α * χ)
    let b₁ := fun t ↦ σ₁ * m₁ t * m₂ t
    let a₂ := fun t ↦ 2 * (γ * (μ - m₁ t) + ν * θ)
    let b₂ := fun t ↦ σ₂ * m₁ t * m₂ t
    0 < ζ₁ ∧ 0 < ζ₂ ∧
    ∃ T > 0, ∃ v₁Per v₂Per : ℝ → ℝ,
      (∀ t ≥ 0, m₁ (t + T) = m₁ t ∧ m₂ (t + T) = m₂ t ∧
        malthusianEquilMeanPrey α χ β (m₁ (t + T)) (m₂ (t + T)) =
          malthusianEquilMeanPrey α χ β (m₁ t) (m₂ t) ∧
        malthusianEquilMeanPredator ν θ γ μ (m₁ (t + T)) (m₂ (t + T)) =
          malthusianEquilMeanPredator ν θ γ μ (m₁ t) (m₂ t) ∧
        malthusianEquilVarPrey α χ β σ₁ (m₁ (t + T)) (m₂ (t + T)) =
          malthusianEquilVarPrey α χ β σ₁ (m₁ t) (m₂ t) ∧
        malthusianEquilVarPredator ν θ γ μ σ₂ (m₁ (t + T)) (m₂ (t + T)) =
          malthusianEquilVarPredator ν θ γ μ σ₂ (m₁ t) (m₂ t)) ∧
      ODE.IsScalarLinearForcedSol a₁ b₁ v₁Per ∧
      ODE.IsScalarLinearForcedSol a₂ b₂ v₂Per ∧
      (∀ t ≥ 0, v₁Per (t + T) = v₁Per t ∧ 0 ≤ v₁Per t ∧
        v₂Per (t + T) = v₂Per t ∧ 0 ≤ v₂Per t) ∧
      (∀ w₁ w₂ : ℝ → ℝ, ODE.IsScalarLinearForcedSol a₁ b₁ w₁ →
        (∀ t ≥ 0, w₁ (t + T) = w₁ t) → ODE.IsScalarLinearForcedSol a₂ b₂ w₂ →
        (∀ t ≥ 0, w₂ (t + T) = w₂ t) → Set.EqOn w₁ v₁Per (Ici 0) ∧ Set.EqOn w₂ v₂Per (Ici 0)) ∧
      (∀ {v₁ v₂ : ℝ → ℝ}, ODE.IsScalarLinearForcedSol a₁ b₁ v₁ →
        ODE.IsScalarLinearForcedSol a₂ b₂ v₂ →
        (∀ t ≥ 0, |v₁ t - v₁Per t| ≤ |v₁ 0 - v₁Per 0| * Real.exp (-2 * ζ₁ * t) ∧
          |v₂ t - v₂Per t| ≤ |v₂ 0 - v₂Per 0| * Real.exp (-2 * ζ₂ * t)) ∧
        Tendsto (fun t ↦ v₁ t - v₁Per t) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ v₂ t - v₂Per t) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ dist (v₁ t, v₂ t) (v₁Per t, v₂Per t)) atTop (𝓝 0)) ∧
      ((m₁ 0, m₂ 0) ≠ ((γ * μ - ν) / γ, α / β) →
        (¬ ∃ c : ℝ, ∀ t ≥ 0, v₁Per t = c) ∧
        (¬ ∃ c : ℝ, ∀ t ≥ 0, v₂Per t = c) ∧
        (¬ ∃ c : ℝ × ℝ, ∀ t ≥ 0,
          (malthusianEquilVarPrey α χ β σ₁ (m₁ t) (m₂ t),
            malthusianEquilVarPredator ν θ γ μ σ₂ (m₁ t) (m₂ t)) = c) ∧
        ∃ t₁ ≥ 0, (malthusianEquilVarPrey α χ β σ₁ (m₁ t₁) (m₂ t₁),
          malthusianEquilVarPredator ν θ γ μ σ₂ (m₁ t₁) (m₂ t₁)) ≠
            malthusianVarEquil α χ ν θ β (γ * μ - ν) γ σ₁ σ₂) := by
  intro ζ₁ ζ₂ a₁ b₁ a₂ b₂
  have hm0 := hm_bd 0 le_rfl
  obtain ⟨hχ1, hθ1, hζ₁, hζ₂, _, _⟩ :=
    admissible_drift_pos hα hβ.le hν hγ.le hm0.2.1 hm0.2.2.1 hχ hθ
  have hm10 : 0 < m₁ 0 := hc₁.trans_le hm0.1
  have hm20 : 0 < m₂ 0 := hc₂.trans_le hm0.2.2.1
  obtain ⟨T, hT, hm_per, _⟩ := ODE.exists_period_of_isLotkaVolterraSol hα hβ hδ hγ hsol hm10 hm20
  obtain ⟨ha1, hb1, ha2, hb2⟩ := malthusianCoeff_contOn
    (α := α) (χ := χ) (ν := ν) (θ := θ) (β := β) (γ := γ) (μ := μ) (σ₁ := σ₁) (σ₂ := σ₂)
    hsol.continuousOn_fst hsol.continuousOn_snd
  have ha1_per : ∀ t ≥ 0, a₁ (t + T) = a₁ t := fun t ht ↦ by
    dsimp only [a₁]; rw [(hm_per t ht).2]
  have hb1_per : ∀ t ≥ 0, b₁ (t + T) = b₁ t := fun t ht ↦ by
    dsimp only [b₁]; rw [(hm_per t ht).1, (hm_per t ht).2]
  have ha2_per : ∀ t ≥ 0, a₂ (t + T) = a₂ t := fun t ht ↦ by
    dsimp only [a₂]; rw [(hm_per t ht).1]
  have hb2_per : ∀ t ≥ 0, b₂ (t + T) = b₂ t := fun t ht ↦ by
    dsimp only [b₂]; rw [(hm_per t ht).1, (hm_per t ht).2]
  have ha1_lo : ∀ t ≥ 0, 2 * ζ₁ ≤ a₁ t := fun t ht ↦ by
    dsimp only [a₁, ζ₁]; nlinarith [(hm_bd t ht).2.2.1]
  have ha2_lo : ∀ t ≥ 0, 2 * ζ₂ ≤ a₂ t := fun t ht ↦ by
    dsimp only [a₂, ζ₂]; nlinarith [(hm_bd t ht).2.1]
  have hb1_nn : ∀ s ≥ 0, 0 ≤ b₁ s := fun s hs ↦ by
    dsimp only [b₁]
    exact mul_nonneg (mul_nonneg hσ₁.le (hc₁.le.trans (hm_bd s hs).1))
      (hc₂.le.trans (hm_bd s hs).2.2.1)
  have hb2_nn : ∀ s ≥ 0, 0 ≤ b₂ s := fun s hs ↦ by
    dsimp only [b₂]
    exact mul_nonneg (mul_nonneg hσ₂.le (hc₁.le.trans (hm_bd s hs).1))
      (hc₂.le.trans (hm_bd s hs).2.2.1)
  have h2ζ₁ : 0 < 2 * ζ₁ := by linarith
  have h2ζ₂ : 0 < 2 * ζ₂ := by linarith
  let v₁Per := ODE.periodicScalarLinearForcedSol a₁ b₁ T
  let v₂Per := ODE.periodicScalarLinearForcedSol a₂ b₂ T
  have hv₁Per_sol := ODE.isScalarLinearForcedSol_periodicScalarLinearForcedSol ha1 hb1 T
  have hv₂Per_sol := ODE.isScalarLinearForcedSol_periodicScalarLinearForcedSol ha2 hb2 T
  refine ⟨hζ₁, hζ₂, T, hT, v₁Per, v₂Per, fun t ht ↦ ?_, hv₁Per_sol, hv₂Per_sol,
    fun t ht ↦ ⟨ODE.periodicScalarLinearForcedSol_add_period ha1 hb1 hT ha1_per hb1_per h2ζ₁
      ha1_lo t ht, ODE.periodicScalarLinearForcedSol_nonneg ha1 hb1 hT h2ζ₁ ha1_lo hb1_nn t ht,
      ODE.periodicScalarLinearForcedSol_add_period ha2 hb2 hT ha2_per hb2_per h2ζ₂ ha2_lo t ht,
      ODE.periodicScalarLinearForcedSol_nonneg ha2 hb2 hT h2ζ₂ ha2_lo hb2_nn t ht⟩,
    fun w₁ w₂ hw₁ hw₁_per hw₂ hw₂_per ↦
      ⟨(ODE.eqOn_periodicScalarLinearForcedSol_of_periodic ha1 hb1 hT h2ζ₁ ha1_lo hw₁
        hw₁_per).2,
       (ODE.eqOn_periodicScalarLinearForcedSol_of_periodic ha2 hb2 hT h2ζ₂ ha2_lo hw₂
        hw₂_per).2⟩,
    fun {v₁ v₂} hv₁ hv₂ ↦ ?_, fun hne ↦ ?_⟩
  · have hmt := hm_per t ht
    exact ⟨hmt.1, hmt.2, by rw [hmt.1, hmt.2], by rw [hmt.1, hmt.2],
      by rw [hmt.1, hmt.2], by rw [hmt.1, hmt.2]⟩
  · have ht1 := ODE.tendsto_sub_periodicScalarLinearForcedSol ha1 hb1 hv₁ h2ζ₁ ha1_lo T
    have ht2 := ODE.tendsto_sub_periodicScalarLinearForcedSol ha2 hb2 hv₂ h2ζ₂ ha2_lo T
    refine ⟨fun t ht ↦ ⟨(ODE.abs_sub_periodicScalarLinearForcedSol_le ha1 hb1 hv₁ ha1_lo T t ht
      ).trans_eq (by
        dsimp only [v₁Per, a₁, b₁]
        rw [ODE.periodicScalarLinearForcedSol_zero]
        ring_nf),
      (ODE.abs_sub_periodicScalarLinearForcedSol_le ha2 hb2 hv₂ ha2_lo T t ht).trans_eq (by
        dsimp only [v₂Per, a₂, b₂]
        rw [ODE.periodicScalarLinearForcedSol_zero]
        ring_nf)⟩, ht1, ht2, ?_⟩
    have h1a : Tendsto (fun t ↦ |v₁ t - v₁Per t|) atTop (𝓝 0) := by
      simpa only [abs_zero] using ht1.abs
    have h2a : Tendsto (fun t ↦ |v₂ t - v₂Per t|) atTop (𝓝 0) := by
      simpa only [abs_zero] using ht2.abs
    have hd : Tendsto (fun t ↦ max |v₁ t - v₁Per t| |v₂ t - v₂Per t|) atTop (𝓝 0) := by
      simpa only [max_self] using h1a.max h2a
    exact hd.congr fun t ↦ by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  · obtain ⟨t₁, ht₁, hm2_t1, hm1_ne, _, _, _⟩ := exists_crossing_of_isLotkaVolterraSol
      hα hβ hν hγ hδ hsol hc₁ hc₂ (fun t ht ↦ ⟨(hm_bd t ht).1, (hm_bd t ht).2.1,
        (hm_bd t ht).2.2.1⟩) hχ hθ hne
    have hm1_t1 : 0 < m₁ t₁ := hc₁.trans_le (hm_bd t₁ ht₁).1
    have hm1_d : HasDerivWithinAt m₁ 0 (Ici 0) t₁ :=
      (hsol.hasDerivAt_fst ht₁).hasDerivWithinAt.congr_deriv
        (by rw [hm2_t1]; field_simp [hβ.ne']; ring)
    set d₂ := (-(γ * μ - ν) + γ * m₁ t₁) * (α / β)
    have hm2_d : HasDerivWithinAt m₂ d₂ (Ici 0) t₁ :=
      (hsol.hasDerivAt_snd ht₁).hasDerivWithinAt.congr_deriv (by rw [hm2_t1]; dsimp [d₂]; ring)
    have hd₂_ne : d₂ ≠ 0 := by
      dsimp [d₂]; refine mul_ne_zero (fun h ↦ hm1_ne ?_) (div_pos hα hβ).ne'
      rw [eq_div_iff hγ.ne']; linarith
    refine ⟨?_, ?_, ?_, t₁, ht₁, ?_⟩
    · rintro ⟨c, hc⟩
      have hg0 : ∀ t ≥ 0, -a₁ t * c + b₁ t = 0 := fun t ht ↦ by
        have hdc := (hasDerivWithinAt_const t (Ici 0) c).congr (fun s hs ↦ hc s hs) (hc t ht)
        have hdv : HasDerivWithinAt v₁Per (-a₁ t * c + b₁ t) (Ici 0) t := by
          have hv := hv₁Per_sol t ht
          change HasDerivWithinAt v₁Per (-a₁ t * v₁Per t + b₁ t) (Ici 0) t at hv
          exact hv.congr_deriv (by rw [hc t ht])
        exact (hdv.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
          (hdc.derivWithin (uniqueDiffOn_Ici 0 t ht))
      have hg_d0 : HasDerivWithinAt (fun t ↦ -a₁ t * c + b₁ t) 0 (Ici 0) t₁ :=
        (hasDerivWithinAt_const t₁ (Ici 0) (0 : ℝ)).congr (fun s hs ↦ hg0 s hs) (hg0 t₁ ht₁)
      have ha1_d : HasDerivWithinAt a₁ (2 * β * d₂) (Ici 0) t₁ := by
        dsimp only [a₁]
        exact (((hm2_d.const_mul β).add_const (α * χ)).const_mul 2).congr_deriv (by ring)
      have hb1_d : HasDerivWithinAt b₁ (σ₁ * m₁ t₁ * d₂) (Ici 0) t₁ := by
        dsimp only [b₁]
        exact ((hm1_d.const_mul σ₁).mul hm2_d).congr_deriv (by ring)
      have hg_d1 : HasDerivWithinAt (fun t ↦ -a₁ t * c + b₁ t)
          ((-2 * β * c + σ₁ * m₁ t₁) * d₂) (Ici 0) t₁ :=
        ((ha1_d.neg.mul_const c).add hb1_d).congr_deriv (by ring)
      have hslope0 : (-2 * β * c + σ₁ * m₁ t₁) * d₂ = 0 :=
        (hg_d1.derivWithin (uniqueDiffOn_Ici 0 t₁ ht₁)).symm.trans
          (hg_d0.derivWithin (uniqueDiffOn_Ici 0 t₁ ht₁))
      have hc_eq : 2 * β * c = σ₁ * m₁ t₁ := by
        linarith [(mul_eq_zero.mp hslope0).resolve_right hd₂_ne]
      have hg_t1 := hg0 t₁ ht₁
      dsimp only [a₁, b₁] at hg_t1; rw [hm2_t1] at hg_t1
      have hχ0 : 2 * α * χ * c = 0 := by
        have hmul : -(2 * (β * (α / β) + α * χ)) * c + σ₁ * m₁ t₁ * (α / β) =
            -(2 * α * χ * c) + (α / β) * (-2 * β * c + σ₁ * m₁ t₁) := by
          field_simp [hβ.ne']; ring
        rw [hmul, show -2 * β * c + σ₁ * m₁ t₁ = 0 by linarith, mul_zero, add_zero] at hg_t1
        linarith
      have hc_pos : 0 < c := by nlinarith [mul_pos hσ₁ hm1_t1]
      have hχ_zero : χ = 0 := by
        rcases mul_eq_zero.mp hχ0 with h2αχ | hcz
        · rcases mul_eq_zero.mp h2αχ with h2α | hχz
          · linarith
          · exact hχz
        · exact absurd hcz hc_pos.ne'
      have hm1_const : ∀ t ≥ 0, m₁ t = 2 * β * c / σ₁ := fun t ht ↦ by
        have hgt := hg0 t ht; dsimp only [a₁, b₁] at hgt; rw [hχ_zero] at hgt
        have hfac : (-2 * β * c + σ₁ * m₁ t) * m₂ t = 0 := by linarith
        have hm2t : 0 < m₂ t := hc₂.trans_le (hm_bd t ht).2.2.1
        rw [eq_div_iff hσ₁.ne']; linarith [(mul_eq_zero.mp hfac).resolve_right hm2t.ne']
      have hm2_const : ∀ t ≥ 0, m₂ t = α / β := fun t ht ↦ by
        have hdm1 := (hasDerivWithinAt_const t (Ici 0) (2 * β * c / σ₁)).congr
          (fun s hs ↦ hm1_const s hs) (hm1_const t ht)
        have hm1_sol := (hsol.hasDerivAt_fst ht).hasDerivWithinAt (s := Ici 0)
        have h0 : α * m₁ t - β * m₁ t * m₂ t = 0 :=
          (hm1_sol.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
            (hdm1.derivWithin (uniqueDiffOn_Ici 0 t ht))
        have hm1t : 0 < m₁ t := hc₁.trans_le (hm_bd t ht).1
        have hsub : α - β * m₂ t = 0 :=
          mul_left_cancel₀ hm1t.ne' (by linear_combination h0)
        rw [eq_div_iff hβ.ne']; linear_combination -hsub
      have hdm2 := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (α / β)).congr
        (fun s hs ↦ hm2_const s hs) (hm2_const 0 le_rfl)
      have hm2_sol := (hsol.hasDerivAt_snd le_rfl).hasDerivWithinAt (s := Ici 0)
      have h0 : -(γ * μ - ν) * m₂ 0 + γ * m₁ 0 * m₂ 0 = 0 :=
        (hm2_sol.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm.trans
          (hdm2.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl))
      have hm10_eq : m₁ 0 = (γ * μ - ν) / γ := by
        rw [eq_div_iff hγ.ne']
        exact mul_right_cancel₀ hm20.ne' (by linarith)
      exact hne (Prod.ext hm10_eq (hm2_const 0 le_rfl))
    · rintro ⟨c, hc⟩
      have hg0 : ∀ t ≥ 0, -a₂ t * c + b₂ t = 0 := fun t ht ↦ by
        have hdc := (hasDerivWithinAt_const t (Ici 0) c).congr (fun s hs ↦ hc s hs) (hc t ht)
        have hdv : HasDerivWithinAt v₂Per (-a₂ t * c + b₂ t) (Ici 0) t := by
          have hv := hv₂Per_sol t ht
          change HasDerivWithinAt v₂Per (-a₂ t * v₂Per t + b₂ t) (Ici 0) t at hv
          exact hv.congr_deriv (by rw [hc t ht])
        exact (hdv.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
          (hdc.derivWithin (uniqueDiffOn_Ici 0 t ht))
      have hg_d0 : HasDerivWithinAt (fun t ↦ -a₂ t * c + b₂ t) 0 (Ici 0) t₁ :=
        (hasDerivWithinAt_const t₁ (Ici 0) (0 : ℝ)).congr (fun s hs ↦ hg0 s hs) (hg0 t₁ ht₁)
      have ha2_d : HasDerivWithinAt a₂ 0 (Ici 0) t₁ := by
        dsimp only [a₂]
        exact ((((hasDerivWithinAt_const t₁ (Ici 0) μ).sub hm1_d).const_mul γ |>.add_const
          (ν * θ)).const_mul 2).congr_deriv (by ring)
      have hb2_d : HasDerivWithinAt b₂ (σ₂ * m₁ t₁ * d₂) (Ici 0) t₁ := by
        dsimp only [b₂]
        exact ((hm1_d.const_mul σ₂).mul hm2_d).congr_deriv (by ring)
      have hg_d1 : HasDerivWithinAt (fun t ↦ -a₂ t * c + b₂ t) (σ₂ * m₁ t₁ * d₂) (Ici 0) t₁ :=
        ((ha2_d.neg.mul_const c).add hb2_d).congr_deriv (by ring)
      have hzero : σ₂ * m₁ t₁ * d₂ = 0 :=
        (hg_d1.derivWithin (uniqueDiffOn_Ici 0 t₁ ht₁)).symm.trans
          (hg_d0.derivWithin (uniqueDiffOn_Ici 0 t₁ ht₁))
      exact mul_ne_zero (mul_ne_zero hσ₂.ne' hm1_t1.ne') hd₂_ne hzero
    · rintro ⟨c, hc⟩
      let h : ℝ → ℝ := fun t ↦ malthusianEquilVarPredator ν θ γ μ σ₂ (m₁ t) (m₂ t)
      have hh0 : HasDerivWithinAt h 0 (Ici 0) t₁ :=
        (hasDerivWithinAt_const t₁ (Ici 0) c.2).congr
          (fun s hs ↦ congrArg Prod.snd (hc s hs)) (congrArg Prod.snd (hc t₁ ht₁))
      have hhd2 : HasDerivWithinAt (fun t ↦ γ * (μ - m₁ t) + ν * θ) 0 (Ici 0) t₁ := by
        simpa using (((hasDerivWithinAt_const t₁ (Ici 0) μ).sub hm1_d).const_mul γ).add_const
          (ν * θ)
      have hden2 : HasDerivWithinAt (fun t ↦ 2 * (γ * (μ - m₁ t) + ν * θ) ^ 2) 0 (Ici 0) t₁ := by
        simpa using (hhd2.pow 2).const_mul 2
      have hnum2 : HasDerivWithinAt (fun t ↦ σ₂ * ν * (θ + 1) * m₁ t * m₂ t)
          (σ₂ * ν * (θ + 1) * m₁ t₁ * d₂) (Ici 0) t₁ :=
        ((hm1_d.const_mul (σ₂ * ν * (θ + 1))).mul hm2_d).congr_deriv (by ring)
      have hdr2_pos : 0 < γ * (μ - m₁ t₁) + ν * θ :=
        (admissible_drift_pos hα hβ.le hν hγ.le (hm_bd t₁ ht₁).2.1 (hm_bd t₁ ht₁).2.2.1
          hχ hθ).2.2.2.2.2
      have hden_ne : 2 * (γ * (μ - m₁ t₁) + ν * θ) ^ 2 ≠ 0 := by positivity
      have hh1 : HasDerivWithinAt h
          (σ₂ * ν * (θ + 1) * m₁ t₁ * d₂ / (2 * (γ * (μ - m₁ t₁) + ν * θ) ^ 2)) (Ici 0) t₁ := by
        have hd : HasDerivWithinAt
            (fun t ↦ σ₂ * ν * (θ + 1) * m₁ t * m₂ t / (2 * (γ * (μ - m₁ t) + ν * θ) ^ 2))
            (σ₂ * ν * (θ + 1) * m₁ t₁ * d₂ / (2 * (γ * (μ - m₁ t₁) + ν * θ) ^ 2))
            (Ici 0) t₁ :=
          (hnum2.div hden2 hden_ne).congr_deriv (by field_simp [hden_ne]; ring)
        refine hd.congr (fun s _ ↦ ?_) ?_
        · dsimp [h]; rw [malthusianEquilVarPredator_apply]
        · dsimp [h]; rw [malthusianEquilVarPredator_apply]
      have hzero : σ₂ * ν * (θ + 1) * m₁ t₁ * d₂ / (2 * (γ * (μ - m₁ t₁) + ν * θ) ^ 2) = 0 :=
        (hh1.derivWithin (uniqueDiffOn_Ici 0 t₁ ht₁)).symm.trans
          (hh0.derivWithin (uniqueDiffOn_Ici 0 t₁ ht₁))
      have hnum_nz : σ₂ * ν * (θ + 1) * m₁ t₁ * d₂ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hσ₂.ne' hν.ne') hθ1.ne') hm1_t1.ne')
          hd₂_ne
      exact div_ne_zero hnum_nz hden_ne hzero
    · intro hEq
      have hfst := congrArg Prod.fst hEq
      dsimp only at hfst
      rw [malthusianEquilVarPrey_apply, malthusianVarEquil_fst, hm2_t1] at hfst
      have hden : β * (α / β) + α * χ = α * (χ + 1) := by field_simp [hβ.ne']; ring
      rw [hden] at hfst
      have hm1_eq : m₁ t₁ = (γ * μ - ν) / γ := by
        have hcross := (div_eq_div_iff (by positivity) (by positivity)).mp hfst
        have hcross' : σ₁ * α * (χ + 1) * m₁ t₁ * α * (2 * γ * (χ + 1)) =
            (γ * μ - ν) * σ₁ * (2 * (α * (χ + 1)) ^ 2) := by
          calc σ₁ * α * (χ + 1) * m₁ t₁ * α * (2 * γ * (χ + 1))
              = σ₁ * α * (χ + 1) * m₁ t₁ * (α / β) * (2 * β * γ * (χ + 1)) := by
                field_simp [hβ.ne']
            _ = (γ * μ - ν) * σ₁ * (2 * (α * (χ + 1)) ^ 2) := hcross
        have hmul : 2 * α ^ 2 * (χ + 1) ^ 2 * σ₁ * (γ * m₁ t₁ - (γ * μ - ν)) = 0 := by
          linear_combination hcross'
        have hnz : 2 * α ^ 2 * (χ + 1) ^ 2 * σ₁ ≠ 0 := by positivity
        rw [eq_div_iff hγ.ne']
        linarith [(mul_eq_zero.mp hmul).resolve_left hnz]
      exact hm1_ne hm1_eq

/-- Pushforward law of the rescaled prey population at local Gamma equilibrium. -/
noncomputable def malthusianRescaledPreyMeasure (α χ β σ₁ m₁ m₂ : ℝ) : Measure ℝ :=
  (ProbabilityTheory.gammaMeasure (malthusianGammaPreyShape α χ σ₁ m₁ m₂)
    (malthusianGammaPreyRate α χ β σ₁ m₂)).map (malthusianPreyRescale α χ β m₂ * ·)
theorem malthusianRescaledPreyMeasure_def : malthusianRescaledPreyMeasure =
    fun α χ β σ₁ m₁ m₂ ↦ (ProbabilityTheory.gammaMeasure (malthusianGammaPreyShape α χ σ₁ m₁ m₂)
      (malthusianGammaPreyRate α χ β σ₁ m₂)).map (malthusianPreyRescale α χ β m₂ * ·) := by rfl
@[simp, grind =] theorem malthusianRescaledPreyMeasure_apply (α χ β σ₁ m₁ m₂ : ℝ) :
    malthusianRescaledPreyMeasure α χ β σ₁ m₁ m₂ =
      (ProbabilityTheory.gammaMeasure (malthusianGammaPreyShape α χ σ₁ m₁ m₂)
        (malthusianGammaPreyRate α χ β σ₁ m₂)).map (malthusianPreyRescale α χ β m₂ * ·) := by rfl
/-- Pushforward law of the rescaled predator population at local Gamma equilibrium. -/
noncomputable def malthusianRescaledPredatorMeasure (ν θ γ μ σ₂ m₁ m₂ : ℝ) : Measure ℝ :=
  (ProbabilityTheory.gammaMeasure (malthusianGammaPredatorShape ν θ σ₂ m₁ m₂)
    (malthusianGammaPredatorRate ν θ γ μ σ₂ m₁)).map (malthusianPredatorRescale ν θ γ μ m₁ * ·)
theorem malthusianRescaledPredatorMeasure_def : malthusianRescaledPredatorMeasure =
    fun ν θ γ μ σ₂ m₁ m₂ ↦ (ProbabilityTheory.gammaMeasure
      (malthusianGammaPredatorShape ν θ σ₂ m₁ m₂)
      (malthusianGammaPredatorRate ν θ γ μ σ₂ m₁)).map
        (malthusianPredatorRescale ν θ γ μ m₁ * ·) := by rfl
@[simp, grind =] theorem malthusianRescaledPredatorMeasure_apply (ν θ γ μ σ₂ m₁ m₂ : ℝ) :
    malthusianRescaledPredatorMeasure ν θ γ μ σ₂ m₁ m₂ =
      (ProbabilityTheory.gammaMeasure (malthusianGammaPredatorShape ν θ σ₂ m₁ m₂)
        (malthusianGammaPredatorRate ν θ γ μ σ₂ m₁)).map
          (malthusianPredatorRescale ν θ γ μ m₁ * ·) := by rfl

/-- Exact means (`m₁`, `m₂`) and variances of the rescaled local Gamma equilibrium laws. -/
theorem moments_malthusianRescaledMeasure {α χ ν θ β γ μ σ₁ σ₂ m₁ m₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hγ : 0 < γ) (hχ : -1 < χ) (hθ : -1 < θ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdr1 : 0 < β * m₂ + α * χ) (hdr2 : 0 < γ * (μ - m₁) + ν * θ) :
    (∫ x, x ∂(malthusianRescaledPreyMeasure α χ β σ₁ m₁ m₂)) = m₁ ∧
    (∫ y, y ∂(malthusianRescaledPredatorMeasure ν θ γ μ σ₂ m₁ m₂)) = m₂ ∧
    ProbabilityTheory.variance id (malthusianRescaledPreyMeasure α χ β σ₁ m₁ m₂) =
      (malthusianPreyRescale α χ β m₂) ^ 2 * malthusianEquilVarPrey α χ β σ₁ m₁ m₂ ∧
    ProbabilityTheory.variance id (malthusianRescaledPreyMeasure α χ β σ₁ m₁ m₂) =
      σ₁ * m₁ * m₂ / (2 * α * (χ + 1)) ∧
    ProbabilityTheory.variance id (malthusianRescaledPredatorMeasure ν θ γ μ σ₂ m₁ m₂) =
      (malthusianPredatorRescale ν θ γ μ m₁) ^ 2 * malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂ ∧
    ProbabilityTheory.variance id (malthusianRescaledPredatorMeasure ν θ γ μ σ₂ m₁ m₂) =
      σ₂ * m₁ * m₂ / (2 * ν * (θ + 1)) := by
  have hχ1 : 0 < χ + 1 := by linarith
  have hθ1 : 0 < θ + 1 := by linarith
  have hdr1' : m₂ * β + α * χ ≠ 0 := by linarith
  have hresc := malthusianRescale_properties hα hβ hν hγ hχ hθ hdr1 hdr2
  have ha₁ : 0 < malthusianGammaPreyShape α χ σ₁ m₁ m₂ := by
    rw [malthusianGammaPreyShape_apply]; positivity
  have hb₁ : 0 < malthusianGammaPreyRate α χ β σ₁ m₂ := by
    rw [malthusianGammaPreyRate_apply]; positivity
  have ha₂ : 0 < malthusianGammaPredatorShape ν θ σ₂ m₁ m₂ := by
    rw [malthusianGammaPredatorShape_apply]; positivity
  have hb₂ : 0 < malthusianGammaPredatorRate ν θ γ μ σ₂ m₁ := by
    rw [malthusianGammaPredatorRate_apply]; positivity
  have hmap1 := TauCeti.Probability.gammaMeasure_map_const_mul
    (a := malthusianGammaPreyShape α χ σ₁ m₁ m₂) (r := malthusianGammaPreyRate α χ β σ₁ m₂)
    hresc.2.2.1
  have hmap2 := TauCeti.Probability.gammaMeasure_map_const_mul
    (a := malthusianGammaPredatorShape ν θ σ₂ m₁ m₂)
    (r := malthusianGammaPredatorRate ν θ γ μ σ₂ m₁) hresc.2.2.2.1
  have hb1' := div_pos hb₁ hresc.2.2.1; have hb2' := div_pos hb₂ hresc.2.2.2.1
  have hv1 : ProbabilityTheory.variance id (malthusianRescaledPreyMeasure α χ β σ₁ m₁ m₂) =
      σ₁ * m₁ * m₂ / (2 * α * (χ + 1)) := by
    rw [malthusianRescaledPreyMeasure_apply, hmap1,
      TauCeti.Probability.variance_id_gammaMeasure ha₁ hb1',
      malthusianGammaPreyShape_apply, malthusianGammaPreyRate_apply, hresc.1]
    field_simp [hσ₁.ne', hm₂.ne', hdr1.ne', hdr1', hα.ne', hχ1.ne']
  have hv2 : ProbabilityTheory.variance id (malthusianRescaledPredatorMeasure ν θ γ μ σ₂ m₁ m₂) =
      σ₂ * m₁ * m₂ / (2 * ν * (θ + 1)) := by
    rw [malthusianRescaledPredatorMeasure_apply, hmap2,
      TauCeti.Probability.variance_id_gammaMeasure ha₂ hb2',
      malthusianGammaPredatorShape_apply, malthusianGammaPredatorRate_apply, hresc.2.1]
    field_simp [hσ₂.ne', hm₁.ne', hdr2.ne', hν.ne', hθ1.ne']
  refine ⟨?_, ?_, ?_, hv1, ?_, hv2⟩
  · rw [malthusianRescaledPreyMeasure_apply, hmap1,
      TauCeti.Probability.integral_id_gammaMeasure ha₁ hb1',
      malthusianGammaPreyShape_apply, malthusianGammaPreyRate_apply, hresc.1]
    field_simp [hσ₁.ne', hm₂.ne', hdr1.ne', hdr1', hα.ne', hχ1.ne']
  · rw [malthusianRescaledPredatorMeasure_apply, hmap2,
      TauCeti.Probability.integral_id_gammaMeasure ha₂ hb2',
      malthusianGammaPredatorShape_apply, malthusianGammaPredatorRate_apply, hresc.2.1]
    field_simp [hσ₂.ne', hm₁.ne', hdr2.ne', hν.ne', hθ1.ne']
  · rw [hv1, hresc.1, malthusianEquilVarPrey_apply]
    field_simp [hα.ne', hχ1.ne', hdr1.ne', hdr1']
  · rw [hv2, hresc.2.1, malthusianEquilVarPredator_apply]
    field_simp [hν.ne', hθ1.ne', hdr2.ne']

/-- Weighted second central moment integral for `malthusianGammaPredatorEquil` equals
`posVariance` and `(malthusianPredatorRescale ...)^2 * v₂^eq` when weighted by the square of
`malthusianPredatorRescale`. -/
theorem integral_sq_rescaled_malthusianGammaPredatorEquil {ν θ γ μ σ₂ m₁ m₂ : ℝ}
    (hν : 0 < ν) (hθ : -1 < θ) (hσ₂ : 0 < σ₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdr2 : 0 < γ * (μ - m₁) + ν * θ) :
    let m₂Eq := malthusianEquilMeanPredator ν θ γ μ m₁ m₂
    let f₂Eq := malthusianGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂
    let r₂ := malthusianPredatorRescale ν θ γ μ m₁
    (∫ y in Ici (0 : ℝ), (y - m₂Eq) ^ 2 * f₂Eq y) =
      malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂ ∧
    (∫ y in Ici (0 : ℝ), r₂ ^ 2 * (y - m₂Eq) ^ 2 * f₂Eq y) =
      r₂ ^ 2 * malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂ ∧
    (∫ y in Ici (0 : ℝ), r₂ ^ 2 * (y - m₂Eq) ^ 2 * f₂Eq y) =
      σ₂ * m₁ * m₂ / (2 * ν * (θ + 1)) := by
  intro m₂Eq f₂Eq r₂
  have hθ1 : 0 < θ + 1 := by linarith
  have hm := posMean_malthusianGammaPredatorEquil hν hθ hσ₂ hm₁ hm₂ hdr2
  have hv : posVariance f₂Eq = malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂ := by
    dsimp only [f₂Eq]
    rw [malthusianGammaPredatorEquil_def, posVariance_gammaPDFReal
      (by rw [malthusianGammaPredatorShape_apply]; positivity)
      (by rw [malthusianGammaPredatorRate_apply]; positivity),
      malthusianGammaPredatorShape_apply, malthusianGammaPredatorRate_apply,
      malthusianEquilVarPredator_apply]
    field_simp [hσ₂.ne', hm₁.ne', hdr2.ne']
  have hint0 : (∫ y in Ici (0 : ℝ), (y - m₂Eq) ^ 2 * f₂Eq y) =
      malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂ := by
    dsimp only [m₂Eq, f₂Eq]
    rw [← hm, ← posVariance_apply, hv]
  have hint_sq : (∫ y in Ici (0 : ℝ), r₂ ^ 2 * (y - m₂Eq) ^ 2 * f₂Eq y) =
      r₂ ^ 2 * malthusianEquilVarPredator ν θ γ μ σ₂ m₁ m₂ := by
    have hmul : (fun y ↦ r₂ ^ 2 * (y - m₂Eq) ^ 2 * f₂Eq y) =
        fun y ↦ r₂ ^ 2 * ((y - m₂Eq) ^ 2 * f₂Eq y) := funext fun y ↦ by ring
    rw [hmul, integral_const_mul, hint0]
  have hr₂_eq : r₂ = (γ * (μ - m₁) + ν * θ) / (ν * (θ + 1)) := by
    dsimp only [r₂]; rw [malthusianPredatorRescale_apply]; field_simp [hν.ne', hθ1.ne']; ring
  refine ⟨hint0, hint_sq, hint_sq.trans ?_⟩
  rw [hr₂_eq, malthusianEquilVarPredator_apply]
  field_simp [hν.ne', hθ1.ne', hdr2.ne']

/-- Counterexample on Table 1 benchmark parameters at `(m₁, m₂) = (4, 3)` witnessing that omitting
the square on `malthusianPredatorRescale` in the line 904 integral (`Kinetic-Lotka-Volterra.tex`)
yields `1 / 150 ≠ 3 / 500`, differing from `(malthusianPredatorRescale)^2 * v₂^eq` by `1 / 1500`. -/
theorem malthusian_rescaled_predator_var_discrepancy :
    let m₁ : ℝ := 4; let m₂ : ℝ := 3
    let m₂Eq := malthusianEquilMeanPredator table1Nu table1Theta table1Gamma table1Mu m₁ m₂
    let f₂Eq := malthusianGammaPredatorEquil table1Nu table1Theta table1Gamma table1Mu
      table1Sigma2 m₁ m₂
    let r₂ := malthusianPredatorRescale table1Nu table1Theta table1Gamma table1Mu m₁
    0 < table1Gamma * (table1Mu - m₁) + table1Nu * table1Theta ∧
    r₂ = 9 / 10 ∧
    (∫ y in Ici (0 : ℝ), r₂ * (y - m₂Eq) ^ 2 * f₂Eq y) = 1 / 150 ∧
    (∫ y in Ici (0 : ℝ), r₂ ^ 2 * (y - m₂Eq) ^ 2 * f₂Eq y) = 3 / 500 ∧
    table1Sigma2 * m₁ * m₂ / (2 * table1Nu * (table1Theta + 1)) = 3 / 500 ∧
    (∫ y in Ici (0 : ℝ), r₂ ^ 2 * (y - m₂Eq) ^ 2 * f₂Eq y) <
      (∫ y in Ici (0 : ℝ), r₂ * (y - m₂Eq) ^ 2 * f₂Eq y) := by
  intro m₁ m₂ m₂Eq f₂Eq r₂
  have hν : 0 < table1Nu := by norm_num [table1Nu_eq]
  have hθ : -1 < table1Theta := by norm_num [table1Theta_eq]
  have hσ₂ : 0 < table1Sigma2 := by norm_num [table1Sigma2_eq]
  have hdr2 : 0 < table1Gamma * (table1Mu - m₁) + table1Nu * table1Theta := by
    dsimp [m₁]; rw [table1Gamma_eq, table1Mu_eq, table1Nu_eq, table1Theta_eq]; norm_num
  have hint := integral_sq_rescaled_malthusianGammaPredatorEquil hν hθ hσ₂
    (by norm_num : 0 < m₁) (by norm_num : 0 < m₂) hdr2
  have hr₂ : r₂ = 9 / 10 := by
    dsimp [r₂, m₁]; rw [malthusianPredatorRescale_apply, table1Nu_eq, table1Theta_eq,
      table1Gamma_eq, table1Mu_eq]; norm_num
  have hv2eq : malthusianEquilVarPredator table1Nu table1Theta table1Gamma table1Mu table1Sigma2
      m₁ m₂ = 1 / 135 := by
    dsimp [m₁, m₂]; rw [malthusianEquilVarPredator_apply, table1Sigma2_eq, table1Nu_eq,
      table1Theta_eq, table1Gamma_eq, table1Mu_eq]; norm_num
  have hbad : (∫ y in Ici (0 : ℝ), r₂ * (y - m₂Eq) ^ 2 * f₂Eq y) = 1 / 150 := by
    have hmul : (fun y ↦ r₂ * (y - m₂Eq) ^ 2 * f₂Eq y) =
        fun y ↦ r₂ * ((y - m₂Eq) ^ 2 * f₂Eq y) := funext fun y ↦ by ring
    rw [hmul, integral_const_mul, hint.1, hr₂, hv2eq]; norm_num
  have hgood : (∫ y in Ici (0 : ℝ), r₂ ^ 2 * (y - m₂Eq) ^ 2 * f₂Eq y) = 3 / 500 := by
    rw [hint.2.1, hv2eq]; change r₂ ^ 2 * (1 / 135) = 3 / 500; rw [hr₂]; norm_num
  have hval : table1Sigma2 * m₁ * m₂ / (2 * table1Nu * (table1Theta + 1)) = 3 / 500 := by
    dsimp [m₁, m₂]; rw [table1Sigma2_eq, table1Nu_eq, table1Theta_eq]; norm_num
  exact ⟨hdr2, hr₂, hbad, hgood, hval, by rw [hgood, hbad]; norm_num⟩

end Papers.arxiv_2502_04160

end
