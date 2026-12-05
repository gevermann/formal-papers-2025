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

public import Papers.arxiv_2502_04160.MalthusianMoments
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Malthusian Stationary Gamma Equilibrium, Uniqueness, and Table 1 Witnesses

Formalization of `Remark 3` (`\label{remark:equilibrium}`, lines 926–942) and `Table 1`
benchmark non-vacuity and periodic variance witnesses of Andrea Bondesan, Marco Menale, Giuseppe
Toscani, and Mattia Zanella (`arXiv:2502.04160v2`), verified under standard Lean axioms.

## Main declarations

- `malthusianStationaryPreyEquil`, `malthusianStationaryPredatorEquil`,
  `isWeakFPMalthusianSol_stationaryEquil`: `Remark 3` global stationary Gamma weak solution
  `(f₁*, f₂*)` with means `m*` and variances `v*`.
- `eq_malthusianStationaryEquil_of_fpFlux_eq_zero_iff`,
  `eq_malthusianStationaryEquil_of_isWeakFPMalthusianSol_iff`: uniqueness of `(f₁*, f₂*)` among
  uniform-in-time Gamma density pairs `(gammaPDFReal a₁ b₁, gammaPDFReal a₂ b₂)` (`aᵢ, bᵢ > 0`)
  under both self-consistent zero-flux equations and `IsWeakFPMalthusianSol (1 / 2)`.
- `table1_malthusian_nonVacuity`, `table1_malthusian_periodic_witness`: `Table 1` intended-domain
  benchmark trajectory and periodic variance orbit witnesses (`(m₁ 0, m₂ 0) = (4, 3)`,
  `(v₁ 0, v₂ 0) = (1 / 10, 1 / 10)`).

## Source correspondence

- Global stationary Gamma equilibria and uniqueness: `arXiv:2502.04160v2`, `Remark 3`
  (`\label{remark:equilibrium}`, lines 926–942).
- Benchmark parameters and non-equilibrium periodic orbit simulations: `Table 1`
  (`\ref{tab:parameters}`) and Figures 1–4.

## Formalization Notes

None in the statements of this module.
-/

public section
namespace Papers.arxiv_2502_04160
open Filter MeasureTheory Set
open scoped Topology

/-! ### Remark 3: Global Stationary Gamma Equilibrium `(f₁*, f₂*)` and Uniqueness -/

private lemma integrableOn_pow_mul_gammaPDFReal' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * ProbabilityTheory.gammaPDFReal a b x) (Ici (0 : ℝ)) := by
  have hint := (TauCeti.Probability.integrable_gammaMeasure_iff ha hb).mp
    (TauCeti.Probability.integrable_pow_gammaMeasure ha hb n)
  exact (hint.congr (Eventually.of_forall fun x ↦ by
    simp [smul_eq_mul, mul_comm])).integrableOn

private lemma setIntegral_weakGen_p_half_gammaPDFReal {σCoeff driftLin driftConst a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha_eq : σCoeff / 2 * a = driftConst)
    (hb_eq : σCoeff / 2 * b = driftLin) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hC : ∃ C : ℝ, ∀ x : ℝ, |deriv (deriv φ) x| ≤ C) :
    ∫ x in Ici (0 : ℝ), ((σCoeff / 2) * x ^ (2 * (1 / 2 : ℝ)) * deriv (deriv φ) x -
      (driftLin * x - driftConst) * deriv φ x) * ProbabilityTheory.gammaPDFReal a b x = 0 := by
  obtain ⟨C₀, hC₀⟩ := hC; let C : ℝ := max C₀ 0; have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hC_bd : ∀ x : ℝ, |deriv (deriv φ) x| ≤ C := fun x ↦ (hC₀ x).trans (le_max_left C₀ 0)
  have hd1_diff : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hd2_cont : Continuous (deriv (deriv φ)) :=
    (show ContDiff ℝ (1 + 1) φ from hφ).deriv'.continuous_deriv_one
  have hd1_lin : ∀ x : ℝ, 0 ≤ x → |deriv φ x| ≤ |deriv φ 0| + C * x := fun x hx ↦ by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hd1_diff u)
      (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hC_bd u) (mem_univ 0) (mem_univ x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx] at hmvt
    linarith [abs_sub_abs_le_abs_sub (deriv φ x) (deriv φ 0)]
  let N : ℝ := b ^ a / Real.Gamma a
  have hN_pos : 0 < N := div_pos (Real.rpow_pos_of_pos hb a) (Real.Gamma_pos_of_pos ha)
  let F : ℝ → ℝ := fun x ↦ (σCoeff / 2) * (x * ProbabilityTheory.gammaPDFReal a b x) * deriv φ x
  let F' : ℝ → ℝ := fun x ↦ ((σCoeff / 2) * x * deriv (deriv φ) x -
    (driftLin * x - driftConst) * deriv φ x) * ProbabilityTheory.gammaPDFReal a b x
  have hmul_eq : ∀ x ≥ (0 : ℝ),
      x * ProbabilityTheory.gammaPDFReal a b x = N * (x ^ a * Real.exp (-b * x)) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · dsimp [N]; simp [Real.zero_rpow ha.ne']
    · dsimp [N]; rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx]
      have hpow : x * x ^ (a - 1) = x ^ a := by
        calc x * x ^ (a - 1) = x ^ (1 : ℝ) * x ^ (a - 1) := by rw [Real.rpow_one]
          _ = x ^ a := by rw [← Real.rpow_add hx_pos 1 (a - 1)]; congr 1; ring
      rw [show -(b * x) = -b * x by ring]; linear_combination N * Real.exp (-b * x) * hpow
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    let G : ℝ → ℝ := fun x ↦ (σCoeff / 2) * (N * (x ^ a * Real.exp (-b * x))) * deriv φ x
    have hG : ContinuousAt G 0 :=
      ((continuousAt_const.mul (continuousAt_const.mul
        ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt))).mul
        hd1_diff.continuous.continuousAt)
    exact hG.continuousWithinAt.congr
      (fun x hx ↦ by dsimp only [F, G]; rw [hmul_eq x hx])
      (by dsimp only [F, G]; rw [hmul_eq 0 le_rfl])
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x := fun x hx ↦
    (((hasDerivAt_mul_gammaPDFReal hx).const_mul (σCoeff / 2)).mul
      (hd1_diff x).hasDerivAt : HasDerivAt F
        (((σCoeff / 2) * ((a - b * x) * ProbabilityTheory.gammaPDFReal a b x)) * deriv φ x +
          ((σCoeff / 2) * (x * ProbabilityTheory.gammaPDFReal a b x)) *
            deriv (deriv φ) x) x).congr_deriv (by dsimp [F']; rw [← ha_eq, ← hb_eq]; ring)
  have htend : Tendsto F atTop (𝓝 0) := by
    let K : ℝ := |σCoeff / 2| * N
    let B : ℝ → ℝ := fun x ↦ K * |deriv φ 0| * (x ^ a * Real.exp (-b * x)) +
      K * C * (x ^ (a + 1) * Real.exp (-b * x))
    have hB0 : Tendsto B atTop (𝓝 0) := by
      simpa [B] using
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb).const_mul (K * |deriv φ 0|)).add
          ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + 1) b hb).const_mul (K * C))
    have hFB : ∀ᶠ x in atTop, -B x ≤ F x ∧ F x ≤ B x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      refine abs_le.mp ?_
      have hFx : |F x| = K * (x ^ a * Real.exp (-b * x)) * |deriv φ x| := by
        dsimp only [F, K]
        rw [hmul_eq x hx.le, abs_mul, abs_mul, abs_mul, abs_of_pos hN_pos, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hx a), abs_of_pos (Real.exp_pos _)]; ring
      have hpow1 : x ^ a * x = x ^ (a + 1) := by
        calc x ^ a * x = x ^ a * x ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ (a + 1) := (Real.rpow_add hx a 1).symm
      calc |F x| ≤ K * (x ^ a * Real.exp (-b * x)) * (|deriv φ 0| + C * x) := by
            rw [hFx]; exact mul_le_mul_of_nonneg_left (hd1_lin x hx.le) (by positivity)
        _ = B x := by dsimp only [B]; linear_combination K * C * Real.exp (-b * x) * hpow1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hB0.neg) hB0
      (hFB.mono fun _ h ↦ h.1) (hFB.mono fun _ h ↦ h.2)
  have hint : IntegrableOn F' (Ioi 0) := by
    let g₀ := ProbabilityTheory.gammaPDFReal a b
    let M₀ := |driftConst| * |deriv φ 0|
    let M₁ := |σCoeff / 2| * C + |driftLin| * |deriv φ 0| + |driftConst| * C
    let M₂ := |driftLin| * C
    have hi0 : IntegrableOn g₀ (Ioi 0) :=
      (by simpa [g₀] using integrableOn_pow_mul_gammaPDFReal' ha hb 0 :
        IntegrableOn g₀ (Ici 0)).mono_set Ioi_subset_Ici_self
    have hi1 : IntegrableOn (fun x ↦ x * g₀ x) (Ioi 0) :=
      (by simpa [g₀] using integrableOn_pow_mul_gammaPDFReal' ha hb 1 :
        IntegrableOn (fun x ↦ x * g₀ x) (Ici 0)).mono_set Ioi_subset_Ici_self
    have hi2 := (integrableOn_pow_mul_gammaPDFReal' ha hb 2).mono_set Ioi_subset_Ici_self
    have hmeas : Measurable F' :=
      (((measurable_const.mul measurable_id).mul hd2_cont.measurable).sub
        (((measurable_const.mul measurable_id).sub measurable_const).mul
          hd1_diff.continuous.measurable)).mul (ProbabilityTheory.measurable_gammaPDFReal a b)
    refine (((hi0.const_mul M₀).add (hi1.const_mul M₁)).add (hi2.const_mul M₂)).mono'
      hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_)
    have hg0 : 0 ≤ g₀ x := ProbabilityTheory.gammaPDFReal_nonneg ha hb x
    have h1 : |(σCoeff / 2) * x * deriv (deriv φ) x| ≤ |σCoeff / 2| * C * x := by
      rw [abs_mul, abs_mul, abs_of_pos hx, mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hC_bd x) (abs_nonneg _)) hx.le
    have hlin : |driftLin * x - driftConst| ≤ |driftLin| * x + |driftConst| := by
      have := abs_sub (driftLin * x) driftConst; rw [abs_mul, abs_of_pos hx] at this; linarith
    have h2 : |(driftLin * x - driftConst) * deriv φ x| ≤
        (|driftLin| * x + |driftConst|) * (|deriv φ 0| + C * x) := by
      rw [abs_mul]; exact mul_le_mul hlin (hd1_lin x hx.le) (abs_nonneg _) (by positivity)
    have hcoef : |(σCoeff / 2) * x * deriv (deriv φ) x -
        (driftLin * x - driftConst) * deriv φ x| ≤ M₀ + M₁ * x + M₂ * x ^ 2 := by
      have htri := abs_sub ((σCoeff / 2) * x * deriv (deriv φ) x)
        ((driftLin * x - driftConst) * deriv φ x)
      dsimp [M₀, M₁, M₂]; nlinarith
    rw [Real.norm_eq_abs]; dsimp [F', g₀] at *; rw [abs_mul, abs_of_nonneg hg0]
    exact (mul_le_mul_of_nonneg_right hcoef hg0).trans_eq (by ring)
  have hcongr : EqOn
      (fun x ↦ ((σCoeff / 2) * x ^ (2 * (1 / 2 : ℝ)) * deriv (deriv φ) x -
        (driftLin * x - driftConst) * deriv φ x) * ProbabilityTheory.gammaPDFReal a b x)
      F' (Ioi 0) := fun x _ ↦ by
    dsimp only [F']; rw [show (2 * (1 / 2 : ℝ)) = 1 by ring, Real.rpow_one]
  rw [integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend]
  simp [F]

/-- Uniform-in-time prey Gamma equilibrium density `f₁*` evaluated at `m* = (δ / γ, α / β)`. -/
noncomputable def malthusianStationaryPreyEquil (α χ β δ γ σ₁ : ℝ) : ℝ → ℝ :=
  malthusianGammaPreyEquil α χ β σ₁ (δ / γ) (α / β)
theorem malthusianStationaryPreyEquil_def (α χ β δ γ σ₁ : ℝ) :
    malthusianStationaryPreyEquil α χ β δ γ σ₁ =
      malthusianGammaPreyEquil α χ β σ₁ (δ / γ) (α / β) := by rfl
@[simp, grind =] theorem malthusianStationaryPreyEquil_apply (α χ β δ γ σ₁ x : ℝ) :
    malthusianStationaryPreyEquil α χ β δ γ σ₁ x =
      malthusianGammaPreyEquil α χ β σ₁ (δ / γ) (α / β) x := by rfl
/-- Uniform-in-time predator Gamma equilibrium density `f₂*` evaluated at
`m* = (δ / γ, α / β)`. -/
noncomputable def malthusianStationaryPredatorEquil (α ν θ β δ γ μ σ₂ : ℝ) : ℝ → ℝ :=
  malthusianGammaPredatorEquil ν θ γ μ σ₂ (δ / γ) (α / β)
theorem malthusianStationaryPredatorEquil_def (α ν θ β δ γ μ σ₂ : ℝ) :
    malthusianStationaryPredatorEquil α ν θ β δ γ μ σ₂ =
      malthusianGammaPredatorEquil ν θ γ μ σ₂ (δ / γ) (α / β) := by rfl
@[simp, grind =] theorem malthusianStationaryPredatorEquil_apply (α ν θ β δ γ μ σ₂ y : ℝ) :
    malthusianStationaryPredatorEquil α ν θ β δ γ μ σ₂ y =
      malthusianGammaPredatorEquil ν θ γ μ σ₂ (δ / γ) (α / β) y := by rfl

/-- The stationary Gamma pair `(f₁*, f₂*)` has unit mass, means `m*`, variances `v*`, vanishing
pointwise Fokker–Planck fluxes on `(0, ∞)`, and forms a global weak solution on `[0, ∞)`. -/
theorem isWeakFPMalthusianSol_stationaryEquil {α χ ν θ β γ μ σ₁ σ₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hγ : 0 < γ) (hδ : 0 < γ * μ - ν)
    (hχ : -1 < χ) (hθ : -1 < θ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let δ := γ * μ - ν
    let f₁Star := malthusianStationaryPreyEquil α χ β δ γ σ₁
    let f₂Star := malthusianStationaryPredatorEquil α ν θ β δ γ μ σ₂
    posMass f₁Star = 1 ∧ posMass f₂Star = 1 ∧
    (posMean f₁Star, posMean f₂Star) = ODE.lotkaVolterraEquil α β δ γ ∧
    (posVariance f₁Star, posVariance f₂Star) = malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂ ∧
    (∀ x > 0, fpFlux (σ₁ * (α / β)) (1 / 2) (β * (α / β) + α * χ)
      (α * (χ + 1) * (δ / γ)) f₁Star x = 0) ∧
    (∀ y > 0, fpFlux (σ₂ * (δ / γ)) (1 / 2) (γ * (μ - δ / γ) + ν * θ)
      (ν * (θ + 1) * (α / β)) f₂Star y = 0) ∧
    IsWeakFPMalthusianSol (1 / 2) α χ ν θ β γ μ σ₁ σ₂
      (fun x _ ↦ f₁Star x) (fun y _ ↦ f₂Star y) := by
  intro δ f₁Star f₂Star
  have hχ1 : 0 < χ + 1 := by linarith
  have hθ1 : 0 < θ + 1 := by linarith
  have hm1_pos : 0 < δ / γ := div_pos hδ hγ; have hm2_pos : 0 < α / β := div_pos hα hβ
  have hdr1_eq : β * (α / β) + α * χ = α * (χ + 1) := by field_simp [hβ.ne']; ring
  have hdr2_eq : γ * (μ - δ / γ) + ν * θ = ν * (θ + 1) := by dsimp [δ]; field_simp [hγ.ne']; ring
  have hdr1 : 0 < β * (α / β) + α * χ := hdr1_eq.symm ▸ mul_pos hα hχ1
  have hdr2 : 0 < γ * (μ - δ / γ) + ν * θ := hdr2_eq.symm ▸ mul_pos hν hθ1
  have hfp1 := fpFlux_malthusianGammaPreyEquil hα hχ hσ₁ hm1_pos hm2_pos hdr1
  have hfp2 := fpFlux_malthusianGammaPredatorEquil hν hθ hσ₂ hm1_pos hm2_pos hdr2
  have hm1_eq : posMean f₁Star = δ / γ := by
    dsimp only [f₁Star]; rw [malthusianStationaryPreyEquil_def,
      posMean_malthusianGammaPreyEquil hα hχ hσ₁ hm1_pos hm2_pos hdr1,
      malthusianEquilMeanPrey_apply, hdr1_eq]
    field_simp [hα.ne', hχ1.ne']
  have hm2_eq : posMean f₂Star = α / β := by
    dsimp only [f₂Star]; rw [malthusianStationaryPredatorEquil_def,
      posMean_malthusianGammaPredatorEquil hν hθ hσ₂ hm1_pos hm2_pos hdr2,
      malthusianEquilMeanPredator_apply, hdr2_eq]
    field_simp [hν.ne', hθ1.ne']
  have hvar := posVariance_malthusianGammaEquil hα hν hχ hθ hσ₁ hσ₂ hm1_pos hm2_pos hdr1 hdr2
  have hv_char := (malthusianVarEquil_characterization (σ₁ := σ₁) (σ₂ := σ₂) (v₁ := 0) (v₂ := 0)
    hα hβ hν hγ hχ hθ hdr1 hdr2).2.2
  have ha₁ : 0 < malthusianGammaPreyShape α χ σ₁ (δ / γ) (α / β) := by
    rw [malthusianGammaPreyShape_apply]; positivity
  have hb₁ : 0 < malthusianGammaPreyRate α χ β σ₁ (α / β) := by
    rw [malthusianGammaPreyRate_apply]; positivity
  have ha₂ : 0 < malthusianGammaPredatorShape ν θ σ₂ (δ / γ) (α / β) := by
    rw [malthusianGammaPredatorShape_apply]; positivity
  have hb₂ : 0 < malthusianGammaPredatorRate ν θ γ μ σ₂ (δ / γ) := by
    rw [malthusianGammaPredatorRate_apply]; positivity
  refine ⟨hfp1.1, hfp2.1,
    (Prod.ext hm1_eq hm2_eq).trans (ODE.lotkaVolterraEquil_def _ _ _ _).symm,
    (Prod.ext hvar.1 hvar.2.1).trans hv_char, hfp1.2.2, hfp2.2.2, ?_⟩
  rw [isWeakFPMalthusianSol_iff]; intro t _
  have hf1_eq : (fun x ↦ f₁Star x) = ProbabilityTheory.gammaPDFReal
      (malthusianGammaPreyShape α χ σ₁ (δ / γ) (α / β))
      (malthusianGammaPreyRate α χ β σ₁ (α / β)) := by
    ext x; dsimp only [f₁Star]
    rw [malthusianStationaryPreyEquil_apply, malthusianGammaPreyEquil_apply]
  have hf2_eq : (fun y ↦ f₂Star y) = ProbabilityTheory.gammaPDFReal
      (malthusianGammaPredatorShape ν θ σ₂ (δ / γ) (α / β))
      (malthusianGammaPredatorRate ν θ γ μ σ₂ (δ / γ)) := by
    ext y; dsimp only [f₂Star]
    rw [malthusianStationaryPredatorEquil_apply, malthusianGammaPredatorEquil_apply]
  refine ⟨fun x _ ↦ ⟨(congr_fun hf1_eq x).symm ▸ ProbabilityTheory.gammaPDFReal_nonneg ha₁ hb₁ x,
      (congr_fun hf2_eq x).symm ▸ ProbabilityTheory.gammaPDFReal_nonneg ha₂ hb₂ x⟩,
    Eventually.of_forall fun _ ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun φ hφ hC ↦ ?_, fun ψ hψ hC ↦ ?_⟩
  · simpa [hf1_eq] using integrableOn_pow_mul_gammaPDFReal' ha₁ hb₁ 0
  · simpa [hf1_eq] using integrableOn_pow_mul_gammaPDFReal' ha₁ hb₁ 1
  · simpa [hf1_eq] using integrableOn_pow_mul_gammaPDFReal' ha₁ hb₁ 2
  · simpa [hf2_eq] using integrableOn_pow_mul_gammaPDFReal' ha₂ hb₂ 0
  · simpa [hf2_eq] using integrableOn_pow_mul_gammaPDFReal' ha₂ hb₂ 1
  · simpa [hf2_eq] using integrableOn_pow_mul_gammaPDFReal' ha₂ hb₂ 2
  · rw [hm1_eq, hm2_eq]; refine (hasDerivAt_const t _).congr_deriv ?_
    symm; rw [weakFPMalthusianPreyGen_apply]; simp_rw [congr_fun hf1_eq]
    exact setIntegral_weakGen_p_half_gammaPDFReal ha₁ hb₁
      (by rw [malthusianGammaPreyShape_apply]; field_simp [hσ₁.ne', hα.ne', hβ.ne'])
      (by rw [malthusianGammaPreyRate_apply]; field_simp [hσ₁.ne', hα.ne', hβ.ne']) hφ hC
  · rw [hm1_eq, hm2_eq]; refine (hasDerivAt_const t _).congr_deriv ?_
    have hδ' : δ ≠ 0 := hδ.ne'
    symm; rw [weakFPMalthusianPredatorGen_apply]; simp_rw [congr_fun hf2_eq]
    exact setIntegral_weakGen_p_half_gammaPDFReal ha₂ hb₂
      (by rw [malthusianGammaPredatorShape_apply]; field_simp [hσ₂.ne', hδ', hγ.ne'])
      (by rw [malthusianGammaPredatorRate_apply]; field_simp [hσ₂.ne', hδ', hγ.ne']) hψ hC

private lemma mul_rpow_sub_one_pos' {x a : ℝ} (hx : 0 < x) : x * x ^ (a - 1) = x ^ a := by
  conv_lhs => lhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]; congr 1; ring

private lemma hasDerivAt_exp_neg_mul' (b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-(b * u))) (-b * Real.exp (-(b * x))) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (-b) * u) (-b) x := by
    simpa using (hasDerivAt_id x).const_mul (-b)
  have heq : (fun u : ℝ ↦ Real.exp (-(b * u))) = fun u ↦ Real.exp ((-b) * u) := by
    ext u; rw [neg_mul]
  rw [heq, neg_mul]; simpa [mul_comm] using h1.exp

private lemma fpFlux_p_half_gammaPDFReal_params_eq {σCoeff driftLin driftConst a b : ℝ}
    (hσ : 0 < σCoeff) (ha : 0 < a) (hb : 0 < b)
    (hflux : ∀ x > 0, fpFlux σCoeff (1 / 2) driftLin driftConst
      (ProbabilityTheory.gammaPDFReal a b) x = 0) :
    a = 2 * driftConst / σCoeff ∧ b = 2 * driftLin / σCoeff := by
  have hlin : ∀ x > 0, (σCoeff / 2 * a - driftConst) + (driftLin - σCoeff / 2 * b) * x = 0 := by
    intro x hx
    have hev : (fun u ↦ u ^ (2 * (1 / 2 : ℝ)) * ProbabilityTheory.gammaPDFReal a b u) =ᶠ[𝓝 x]
        fun u ↦ (b ^ a / Real.Gamma a) * (u ^ a * Real.exp (-(b * u))) := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
        TauCeti.Probability.gammaPDFReal_of_nonneg hu.le]
      linear_combination
        (b ^ a / Real.Gamma a) * Real.exp (-(b * u)) * mul_rpow_sub_one_pos' (a := a) hu
    have hd_prod : HasDerivAt (fun u ↦ (b ^ a / Real.Gamma a) * (u ^ a * Real.exp (-(b * u))))
        ((b ^ a / Real.Gamma a) *
          (a * x ^ (a - 1) * Real.exp (-(b * x)) + x ^ a * (-b * Real.exp (-(b * x))))) x :=
      ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).mul
        (hasDerivAt_exp_neg_mul' b x)).const_mul _
    have hfl := hflux x hx
    rw [fpFlux_apply, hev.deriv_eq, hd_prod.deriv, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
      ← mul_rpow_sub_one_pos' (a := a) hx] at hfl
    have hpow_pos : 0 < b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) :=
      mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hb a) (Real.Gamma_pos_of_pos ha))
        (Real.rpow_pos_of_pos hx (a - 1))) (Real.exp_pos _)
    have hfac : ((σCoeff / 2 * a - driftConst) + (driftLin - σCoeff / 2 * b) * x) *
        (b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x))) = 0 := by
      linear_combination hfl
    exact (mul_eq_zero.mp hfac).resolve_right hpow_pos.ne'
  have h1 := hlin 1 one_pos
  have h2 := hlin 2 two_pos
  have hb_eq : b = 2 * driftLin / σCoeff := by
    have hdiff : driftLin - σCoeff / 2 * b = 0 := by linarith
    field_simp [hσ.ne']; linarith
  have ha_eq : a = 2 * driftConst / σCoeff := by
    have ha0 : σCoeff / 2 * a - driftConst = 0 := by linarith
    field_simp [hσ.ne']; linarith
  exact ⟨ha_eq, hb_eq⟩

/-- `Remark 3` uniqueness (self-consistent zero-flux characterization): among uniform-in-time
Gamma density pairs `(gammaPDFReal a₁ b₁, gammaPDFReal a₂ b₂)` with `a₁, b₁, a₂, b₂ > 0`,
`(f₁*, f₂*)` is the unique pair satisfying the self-consistent zero-flux Fokker–Planck equations
on `(0, ∞)`. -/
theorem eq_malthusianStationaryEquil_of_fpFlux_eq_zero_iff
    {α χ ν θ β γ μ σ₁ σ₂ a₁ b₁ a₂ b₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hγ : 0 < γ) (hδ : 0 < γ * μ - ν)
    (hχ : -1 < χ) (hθ : -1 < θ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    let g₁ := ProbabilityTheory.gammaPDFReal a₁ b₁
    let g₂ := ProbabilityTheory.gammaPDFReal a₂ b₂
    let m₁ := posMean g₁
    let m₂ := posMean g₂
    let δ := γ * μ - ν
    ((∀ x > 0, fpFlux (σ₁ * m₂) (1 / 2) (β * m₂ + α * χ) (α * (χ + 1) * m₁) g₁ x = 0) ∧
      (∀ y > 0, fpFlux (σ₂ * m₁) (1 / 2) (γ * (μ - m₁) + ν * θ)
        (ν * (θ + 1) * m₂) g₂ y = 0)) ↔
      g₁ = malthusianStationaryPreyEquil α χ β δ γ σ₁ ∧
      g₂ = malthusianStationaryPredatorEquil α ν θ β δ γ μ σ₂ := by
  intro g₁ g₂ m₁ m₂ δ
  have hg := isWeakFPMalthusianSol_stationaryEquil hα hβ hν hγ hδ hχ hθ hσ₁ hσ₂
  refine ⟨fun ⟨hfl₁, hfl₂⟩ ↦ ?_, fun ⟨heq₁, heq₂⟩ ↦ ?_⟩
  · have hm₁ : m₁ = a₁ / b₁ := posMean_gammaPDFReal ha₁ hb₁
    have hm₂ : m₂ = a₂ / b₂ := posMean_gammaPDFReal ha₂ hb₂
    have hm₁_pos : 0 < m₁ := hm₁.symm ▸ div_pos ha₁ hb₁
    have hm₂_pos : 0 < m₂ := hm₂.symm ▸ div_pos ha₂ hb₂
    have hσ1_pos : 0 < σ₁ * m₂ := mul_pos hσ₁ hm₂_pos
    have hσ2_pos : 0 < σ₂ * m₁ := mul_pos hσ₂ hm₁_pos
    obtain ⟨ha1_eq, hb1_eq⟩ := fpFlux_p_half_gammaPDFReal_params_eq hσ1_pos ha₁ hb₁ hfl₁
    obtain ⟨ha2_eq, hb2_eq⟩ := fpFlux_p_half_gammaPDFReal_params_eq hσ2_pos ha₂ hb₂ hfl₂
    have hd₁_pos : 0 < β * m₂ + α * χ := by
      have hmul : σ₁ * m₂ * b₁ = 2 * (β * m₂ + α * χ) := by
        rw [hb1_eq]; field_simp [hσ1_pos.ne']
      nlinarith [mul_pos hσ1_pos hb₁]
    have hd₂_pos : 0 < γ * (μ - m₁) + ν * θ := by
      have hmul : σ₂ * m₁ * b₂ = 2 * (γ * (μ - m₁) + ν * θ) := by
        rw [hb2_eq]; field_simp [hσ2_pos.ne']
      nlinarith [mul_pos hσ2_pos hb₂]
    have hm1_fp : malthusianEquilMeanPrey α χ β m₁ m₂ = m₁ := by
      rw [malthusianEquilMeanPrey_apply]
      calc α * (χ + 1) * m₁ / (β * m₂ + α * χ)
          = a₁ / b₁ := by rw [ha1_eq, hb1_eq]; field_simp [hσ1_pos.ne', hd₁_pos.ne']
        _ = m₁ := hm₁.symm
    have hm2_fp : malthusianEquilMeanPredator ν θ γ μ m₁ m₂ = m₂ := by
      rw [malthusianEquilMeanPredator_apply]
      calc ν * (θ + 1) * m₂ / (γ * (μ - m₁) + ν * θ)
          = a₂ / b₂ := by rw [ha2_eq, hb2_eq]; field_simp [hσ2_pos.ne', hd₂_pos.ne']
        _ = m₂ := hm₂.symm
    have hm_eq := (malthusianEquilMean_fixedPoint_iff hβ hγ hm₁_pos hm₂_pos hd₁_pos hd₂_pos).mp
      ⟨hm1_fp, hm2_fp⟩
    obtain ⟨hm1_inf, hm2_inf⟩ := Prod.ext_iff.mp hm_eq
    dsimp only at hm1_inf hm2_inf
    rw [ODE.lotkaVolterraEquil_fst] at hm1_inf
    rw [ODE.lotkaVolterraEquil_snd] at hm2_inf
    have ha₁_sh : a₁ = malthusianGammaPreyShape α χ σ₁ (δ / γ) (α / β) := by
      rw [ha1_eq, malthusianGammaPreyShape_apply, hm1_inf, hm2_inf]; ring
    have hb₁_rt : b₁ = malthusianGammaPreyRate α χ β σ₁ (α / β) := by
      rw [hb1_eq, malthusianGammaPreyRate_apply, hm2_inf]; ring
    have ha₂_sh : a₂ = malthusianGammaPredatorShape ν θ σ₂ (δ / γ) (α / β) := by
      rw [ha2_eq, malthusianGammaPredatorShape_apply, hm1_inf, hm2_inf]
      dsimp only [δ]; field_simp [hδ.ne', hγ.ne', hβ.ne', hσ₂.ne']
    have hb₂_rt : b₂ = malthusianGammaPredatorRate ν θ γ μ σ₂ (δ / γ) := by
      rw [hb2_eq, malthusianGammaPredatorRate_apply, hm1_inf]
      dsimp only [δ]; field_simp [hδ.ne', hγ.ne', hσ₂.ne']
    refine ⟨?_, ?_⟩
    · dsimp only [g₁]
      rw [ha₁_sh, hb₁_rt, malthusianStationaryPreyEquil_def, malthusianGammaPreyEquil_def]
    · dsimp only [g₂]
      rw [ha₂_sh, hb₂_rt, malthusianStationaryPredatorEquil_def, malthusianGammaPredatorEquil_def]
  · have hm_eq : (m₁, m₂) = ODE.lotkaVolterraEquil α β δ γ := by
      dsimp only [m₁, m₂]; rw [heq₁, heq₂]; exact hg.2.2.1
    obtain ⟨hm1_inf, hm2_inf⟩ := Prod.ext_iff.mp hm_eq
    dsimp only at hm1_inf hm2_inf
    rw [ODE.lotkaVolterraEquil_fst] at hm1_inf
    rw [ODE.lotkaVolterraEquil_snd] at hm2_inf
    rw [heq₁, heq₂, hm1_inf, hm2_inf]
    exact ⟨fun x hx ↦ hg.2.2.2.2.1 x hx, fun y hy ↦ hg.2.2.2.2.2.1 y hy⟩

/-- `Remark 3` uniqueness (stationary weak Fokker–Planck PDE characterization): among
uniform-in-time Gamma density pairs `(gammaPDFReal a₁ b₁, gammaPDFReal a₂ b₂)` with
`a₁, b₁, a₂, b₂ > 0`, `(f₁*, f₂*)` is the unique pair solving `IsWeakFPMalthusianSol (1 / 2)`. -/
theorem eq_malthusianStationaryEquil_of_isWeakFPMalthusianSol_iff
    {α χ ν θ β γ μ σ₁ σ₂ a₁ b₁ a₂ b₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hγ : 0 < γ) (hδ : 0 < γ * μ - ν)
    (hχ : -1 < χ) (hθ : -1 < θ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    let g₁ := ProbabilityTheory.gammaPDFReal a₁ b₁
    let g₂ := ProbabilityTheory.gammaPDFReal a₂ b₂
    let δ := γ * μ - ν
    IsWeakFPMalthusianSol (1 / 2) α χ ν θ β γ μ σ₁ σ₂ (fun x _ ↦ g₁ x) (fun y _ ↦ g₂ y) ↔
      g₁ = malthusianStationaryPreyEquil α χ β δ γ σ₁ ∧
      g₂ = malthusianStationaryPredatorEquil α ν θ β δ γ μ σ₂ := by
  intro g₁ g₂ δ
  have hg := isWeakFPMalthusianSol_stationaryEquil hα hβ hν hγ hδ hχ hθ hσ₁ hσ₂
  refine ⟨fun hsol ↦ ?_, fun ⟨heq₁, heq₂⟩ ↦ ?_⟩
  · have hmass₁ : posMass g₁ = 1 := posMass_gammaPDFReal ha₁ hb₁
    have hmass₂ : posMass g₂ = 1 := posMass_gammaPDFReal ha₂ hb₂
    have hlv := isLotkaVolterraSol_of_isWeakFPMalthusianSol hsol hmass₁ hmass₂
    have hvar := isScalarLinearForcedSol_variance_p_half_of_isWeakFPMalthusianSol hsol
      hmass₁ hmass₂
    have hm1_deriv0 := (ODE.isLotkaVolterraSol_iff _ _ _ _ _ _).mp hlv 0 le_rfl |>.1
    have hm2_deriv0 := (ODE.isLotkaVolterraSol_iff _ _ _ _ _ _).mp hlv 0 le_rfl |>.2
    have hm1_zero : α * posMean g₁ - β * posMean g₁ * posMean g₂ = 0 :=
      ((hasDerivAt_const (0 : ℝ) (posMean g₁)).unique hm1_deriv0).symm
    have hm2_zero : -(γ * μ - ν) * posMean g₂ + γ * posMean g₁ * posMean g₂ = 0 :=
      ((hasDerivAt_const (0 : ℝ) (posMean g₂)).unique hm2_deriv0).symm
    have hm₁_pos : 0 < posMean g₁ := by rw [posMean_gammaPDFReal ha₁ hb₁]; exact div_pos ha₁ hb₁
    have hm₂_pos : 0 < posMean g₂ := by rw [posMean_gammaPDFReal ha₂ hb₂]; exact div_pos ha₂ hb₂
    have hm_eq := ODE.eq_lotkaVolterraEquil_of_deriv_zero hβ.ne' hγ.ne' hm₁_pos.ne' hm₂_pos.ne'
      hm1_zero hm2_zero
    obtain ⟨hm1_inf, hm2_inf⟩ := Prod.ext_iff.mp hm_eq
    rw [ODE.lotkaVolterraEquil_fst] at hm1_inf
    rw [ODE.lotkaVolterraEquil_snd] at hm2_inf
    have hv1_w := (ODE.isScalarLinearForcedSol_iff _ _ _).mp hvar.1 0 le_rfl
    have hv2_w := (ODE.isScalarLinearForcedSol_iff _ _ _).mp hvar.2 0 le_rfl
    have hv1_c := hasDerivWithinAt_const (0 : ℝ) (Ici 0) (posVariance g₁)
    have hv2_c := hasDerivWithinAt_const (0 : ℝ) (Ici 0) (posVariance g₂)
    have hv1_deriv_eq :
        -(2 * (β * posMean g₂ + α * χ)) * posVariance g₁ + σ₁ * posMean g₁ * posMean g₂ = 0 := by
      have h1 := hv1_w.derivWithin (uniqueDiffWithinAt_Ici 0)
      have h2 := hv1_c.derivWithin (uniqueDiffWithinAt_Ici 0)
      dsimp only at h1 h2; rw [h1] at h2; simpa using h2
    have hv2_deriv_eq :
        -(2 * (γ * (μ - posMean g₁) + ν * θ)) * posVariance g₂ +
          σ₂ * posMean g₁ * posMean g₂ = 0 := by
      have h1 := hv2_w.derivWithin (uniqueDiffWithinAt_Ici 0)
      have h2 := hv2_c.derivWithin (uniqueDiffWithinAt_Ici 0)
      dsimp only at h1 h2; rw [h1] at h2; simpa using h2
    have hdr1_eq : β * (α / β) + α * χ = α * (χ + 1) := by field_simp [hβ.ne']; ring
    have hdr2_eq : γ * (μ - δ / γ) + ν * θ = ν * (θ + 1) := by
      dsimp [δ]; field_simp [hγ.ne']; ring
    have hχ1 : 0 < χ + 1 := by linarith
    have hθ1 : 0 < θ + 1 := by linarith
    have hdr1 : 0 < β * (α / β) + α * χ := hdr1_eq.symm ▸ mul_pos hα hχ1
    have hdr2 : 0 < γ * (μ - δ / γ) + ν * θ := hdr2_eq.symm ▸ mul_pos hν hθ1
    have hv1_zero : -2 * (β * (α / β) + α * χ) * posVariance g₁ +
        σ₁ * (δ / γ) * (α / β) = 0 := by rw [← hm1_inf, ← hm2_inf]; linarith
    have hv2_zero : -2 * (γ * (μ - δ / γ) + ν * θ) * posVariance g₂ +
        σ₂ * (δ / γ) * (α / β) = 0 := by rw [← hm1_inf, ← hm2_inf]; linarith
    have hnull := (malthusianVarEquil_characterization (α := α) (χ := χ) (ν := ν) (θ := θ)
      (β := β) (γ := γ) (μ := μ) (σ₁ := σ₁) (σ₂ := σ₂) (m₁ := δ / γ) (m₂ := α / β)
      (v₁ := posVariance g₁) (v₂ := posVariance g₂) hα hβ hν hγ hχ hθ hdr1 hdr2).2.1
      (div_pos hδ hγ).ne' (div_pos hα hβ).ne'
    have hv_eq := (hnull.mp ⟨by field_simp [hβ.ne']; ring, by field_simp [hγ.ne']; ring,
      hv1_zero, hv2_zero⟩).2
    obtain ⟨hv1_inf, hv2_inf⟩ := Prod.ext_iff.mp hv_eq
    dsimp only at hv1_inf hv2_inf
    have hm1_ab : a₁ / b₁ = δ / γ := (posMean_gammaPDFReal ha₁ hb₁).symm.trans hm1_inf
    have hm2_ab : a₂ / b₂ = α / β := (posMean_gammaPDFReal ha₂ hb₂).symm.trans hm2_inf
    have hv1_ab : a₁ / b₁ ^ 2 = (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).1 :=
      (posVariance_gammaPDFReal ha₁ hb₁).symm.trans hv1_inf
    have hv2_ab : a₂ / b₂ ^ 2 = (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).2 :=
      (posVariance_gammaPDFReal ha₂ hb₂).symm.trans hv2_inf
    have hb₁_eq : b₁ = (δ / γ) / (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).1 := by
      rw [← hm1_ab, ← hv1_ab]; field_simp [ha₁.ne', hb₁.ne']
    have ha₁_eq : a₁ = (δ / γ) ^ 2 / (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).1 := by
      calc a₁ = (a₁ / b₁) * b₁ := by field_simp [hb₁.ne']
        _ = (δ / γ) * ((δ / γ) / (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).1) := by
          rw [hm1_ab, hb₁_eq]
        _ = (δ / γ) ^ 2 / (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).1 := by ring
    have hb₂_eq : b₂ = (α / β) / (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).2 := by
      rw [← hm2_ab, ← hv2_ab]; field_simp [ha₂.ne', hb₂.ne']
    have ha₂_eq : a₂ = (α / β) ^ 2 / (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).2 := by
      calc a₂ = (a₂ / b₂) * b₂ := by field_simp [hb₂.ne']
        _ = (α / β) * ((α / β) / (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).2) := by
          rw [hm2_ab, hb₂_eq]
        _ = (α / β) ^ 2 / (malthusianVarEquil α χ ν θ β δ γ σ₁ σ₂).2 := by ring
    have hb₁_rt : b₁ = malthusianGammaPreyRate α χ β σ₁ (α / β) := by
      rw [hb₁_eq, malthusianVarEquil_fst, malthusianGammaPreyRate_apply, hdr1_eq]
      dsimp only [δ]; field_simp [hδ.ne', hσ₁.ne', hα.ne', hβ.ne', hγ.ne', hχ1.ne']
    have ha₁_sh : a₁ = malthusianGammaPreyShape α χ σ₁ (δ / γ) (α / β) := by
      rw [ha₁_eq, malthusianVarEquil_fst, malthusianGammaPreyShape_apply]
      field_simp [hδ.ne', hσ₁.ne', hα.ne', hβ.ne', hγ.ne', hχ1.ne']
    have hb₂_rt : b₂ = malthusianGammaPredatorRate ν θ γ μ σ₂ (δ / γ) := by
      rw [hb₂_eq, malthusianVarEquil_snd, malthusianGammaPredatorRate_apply, hdr2_eq]
      dsimp only [δ]; field_simp [hα.ne', hβ.ne', hδ.ne', hσ₂.ne', hν.ne', hγ.ne', hθ1.ne']
    have ha₂_sh : a₂ = malthusianGammaPredatorShape ν θ σ₂ (δ / γ) (α / β) := by
      rw [ha₂_eq, malthusianVarEquil_snd, malthusianGammaPredatorShape_apply]
      field_simp [hα.ne', hβ.ne', hδ.ne', hσ₂.ne', hν.ne', hγ.ne', hθ1.ne']
    refine ⟨?_, ?_⟩
    · dsimp only [g₁]
      rw [ha₁_sh, hb₁_rt, malthusianStationaryPreyEquil_def, malthusianGammaPreyEquil_def]
    · dsimp only [g₂]
      rw [ha₂_sh, hb₂_rt, malthusianStationaryPredatorEquil_def, malthusianGammaPredatorEquil_def]
  · rw [heq₁, heq₂]; exact hg.2.2.2.2.2.2

/-! ### Table 1 Benchmark Non-Vacuity and Periodic Variance Orbit Witnesses -/

private lemma table1_lv_orbit_data :
    ODE.lotkaVolterraHamiltonian table1Alpha table1Beta table1Delta table1Gamma 9 2 -
      ODE.lotkaVolterraHamiltonian table1Alpha table1Beta table1Delta table1Gamma 4 3 = 1 / 4 ∧
    ODE.lotkaVolterraEquil table1Alpha table1Beta table1Delta table1Gamma = (10 / 3, 2) ∧
    malthusianVarEquil table1Alpha table1Chi table1Nu table1Theta table1Beta table1Delta
      table1Gamma table1Sigma1 table1Sigma2 = (1 / 300, 1 / 300) ∧
    ∃ (m₁ m₂ : ℝ → ℝ) (c₁_lo c₂_lo c₂_hi : ℝ),
      m₁ 0 = 4 ∧ m₂ 0 = 3 ∧ 0 < c₁_lo ∧ 0 < c₂_lo ∧
      max (-1) (-(table1Beta / table1Alpha) * c₂_lo) < table1Chi ∧
      max (-1) (-(table1Gamma / table1Nu) * (table1Mu - 9)) < table1Theta ∧
      ODE.IsLotkaVolterraSol table1Alpha table1Beta
        (table1Gamma * table1Mu - table1Nu) table1Gamma m₁ m₂ ∧
      (∀ t ≥ 0, c₁_lo ≤ m₁ t ∧ m₁ t ≤ 9 ∧ c₂_lo ≤ m₂ t ∧ m₂ t ≤ c₂_hi) ∧
      (m₁ 0, m₂ 0) ≠ ((table1Gamma * table1Mu - table1Nu) / table1Gamma,
        table1Alpha / table1Beta) := by
  have hH_diff :
      ODE.lotkaVolterraHamiltonian table1Alpha table1Beta table1Delta table1Gamma 9 2 -
        ODE.lotkaVolterraHamiltonian table1Alpha table1Beta table1Delta table1Gamma 4 3 =
        1 / 4 := by
    rw [ODE.lotkaVolterraHamiltonian_apply, ODE.lotkaVolterraHamiltonian_apply,
      table1Alpha_eq, table1Beta_eq, table1Delta_eq, table1Gamma_eq,
      show (9 : ℝ) = 3 ^ 2 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hm_star : ODE.lotkaVolterraEquil table1Alpha table1Beta table1Delta table1Gamma =
      (10 / 3, 2) := by
    rw [ODE.lotkaVolterraEquil_def, table1Alpha_eq, table1Beta_eq, table1Delta_eq, table1Gamma_eq]
    norm_num
  have hv_star : malthusianVarEquil table1Alpha table1Chi table1Nu table1Theta table1Beta
      table1Delta table1Gamma table1Sigma1 table1Sigma2 = (1 / 300, 1 / 300) := by
    rw [malthusianVarEquil_def, table1Alpha_eq, table1Chi_eq, table1Nu_eq, table1Theta_eq,
      table1Beta_eq, table1Delta_eq, table1Gamma_eq, table1Sigma1_eq, table1Sigma2_eq]
    norm_num
  have hα : 0 < table1Alpha := by norm_num [table1Alpha_eq]
  have hβ : 0 < table1Beta := by norm_num [table1Beta_eq]
  have hγ : 0 < table1Gamma := by norm_num [table1Gamma_eq]
  have hδ : 0 < table1Gamma * table1Mu - table1Nu := by rw [← table1Delta_eq_relation]; norm_num
  obtain ⟨m₁, m₂, hsol, hm10, hm20⟩ := ODE.exists_isLotkaVolterraSol hα hβ hδ hγ
    (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 3)
  have hpos := ODE.pos_of_isLotkaVolterraSol hsol (hm10.symm ▸ by norm_num)
    (hm20.symm ▸ by norm_num)
  obtain ⟨c₁_lo, _, c₂_lo, c₂_hi, hc₁_lo, _, hc₂_lo, _, hLV_bd⟩ :=
    ODE.exists_bounds_of_isLotkaVolterraSol hα hβ hδ hγ hsol (hm10.symm ▸ by norm_num)
      (hm20.symm ▸ by norm_num)
  have hm1_le9 : ∀ t ≥ 0, m₁ t ≤ 9 := fun t ht ↦ by
    by_contra! hgt9
    rcases intermediate_value_Icc ht (hsol.continuousOn_fst.mono Icc_subset_Ici_self)
      ⟨hm10.symm ▸ by norm_num, hgt9.le⟩ with ⟨s, hs, hms⟩
    have hHs := ODE.lotkaVolterraHamiltonian_const_of_init_pos hsol (hm10.symm ▸ by norm_num)
      (hm20.symm ▸ by norm_num) s hs.1
    rw [← table1Delta_eq_relation, hms, hm10, hm20] at hHs
    have hmin := ODE.lotkaVolterraHamiltonian_min hα hβ (table1Delta_eq_relation ▸ hδ) hγ
      (by norm_num : (0 : ℝ) < 10 / 3) (hpos s hs.1).2
    have heq1 : table1Delta / table1Gamma = 10 / 3 := by
      rw [table1Delta_eq, table1Gamma_eq]; norm_num
    have heq2 : table1Alpha / table1Beta = 2 := by rw [table1Alpha_eq, table1Beta_eq]; norm_num
    rw [heq1, heq2] at hmin
    rw [ODE.lotkaVolterraHamiltonian_apply, ODE.lotkaVolterraHamiltonian_apply] at hmin hHs
    rw [ODE.lotkaVolterraHamiltonian_apply, ODE.lotkaVolterraHamiltonian_apply] at hH_diff
    linarith
  have hm_bd9 : ∀ t ≥ 0, c₁_lo ≤ m₁ t ∧ m₁ t ≤ 9 ∧ c₂_lo ≤ m₂ t ∧ m₂ t ≤ c₂_hi :=
    fun t ht ↦ ⟨(hLV_bd t ht).1, hm1_le9 t ht, (hLV_bd t ht).2.2.1, (hLV_bd t ht).2.2.2⟩
  have hχ_adm : max (-1) (-(table1Beta / table1Alpha) * c₂_lo) < table1Chi := by
    rw [table1Beta_eq, table1Alpha_eq, table1Chi_eq]; exact max_lt (by norm_num) (by linarith)
  have hθ_adm : max (-1) (-(table1Gamma / table1Nu) * (table1Mu - 9)) < table1Theta := by
    rw [table1Gamma_eq, table1Nu_eq, table1Mu_eq, table1Theta_eq]; norm_num
  have hne : (m₁ 0, m₂ 0) ≠ ((table1Gamma * table1Mu - table1Nu) / table1Gamma,
      table1Alpha / table1Beta) := by
    rw [hm10, hm20, table1Alpha_eq, table1Beta_eq]
    intro h; have h2 := (Prod.ext_iff.mp h).2; norm_num at h2
  exact ⟨hH_diff, hm_star, hv_star, m₁, m₂, c₁_lo, c₂_lo, c₂_hi, hm10, hm20, hc₁_lo, hc₂_lo,
    hχ_adm, hθ_adm, hsol, hm_bd9, hne⟩

/-- Benchmark intended-domain non-vacuity on `(m₁ 0, m₂ 0) = (4, 3)` and
`(v₁ 0, v₂ 0) = (1 / 10, 1 / 10)`: `H(9, 2) - H(4, 3) = 1 / 4 > 0`, `m₁ t ≤ 9 < 10 = table1Mu`
on `[0, ∞)`, `table1Chi` and `table1Theta` are admissible, `(m₁, m₂, v₁, v₂)` exist globally and
remain bounded, `m* = (10 / 3, 2)`, `v* = (1 / 300, 1 / 300)`, and `(m₁, m₂)` maintains a uniform
positive gap and distinct orbit from `(m₁^eq, m₂^eq)`. -/
theorem table1_malthusian_nonVacuity :
    ODE.lotkaVolterraHamiltonian table1Alpha table1Beta table1Delta table1Gamma 9 2 -
      ODE.lotkaVolterraHamiltonian table1Alpha table1Beta table1Delta table1Gamma 4 3 = 1 / 4 ∧
    ODE.lotkaVolterraEquil table1Alpha table1Beta table1Delta table1Gamma = (10 / 3, 2) ∧
    malthusianVarEquil table1Alpha table1Chi table1Nu table1Theta table1Beta table1Delta
      table1Gamma table1Sigma1 table1Sigma2 = (1 / 300, 1 / 300) ∧
    ∃ (m₁ m₂ v₁ v₂ : ℝ → ℝ) (c₁_lo c₂_lo c₂_hi gap Vmax : ℝ),
      m₁ 0 = 4 ∧ m₂ 0 = 3 ∧ v₁ 0 = 1 / 10 ∧ v₂ 0 = 1 / 10 ∧
      0 < c₁_lo ∧ 0 < c₂_lo ∧ 0 < gap ∧ 0 < Vmax ∧
      max (-1) (-(table1Beta / table1Alpha) * c₂_lo) < table1Chi ∧
      max (-1) (-(table1Gamma / table1Nu) * (table1Mu - 9)) < table1Theta ∧
      ODE.IsLotkaVolterraSol table1Alpha table1Beta
        (table1Gamma * table1Mu - table1Nu) table1Gamma m₁ m₂ ∧
      ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (table1Beta * m₂ t + table1Alpha * table1Chi))
        (fun t ↦ table1Sigma1 * m₁ t * m₂ t) v₁ ∧
      ODE.IsScalarLinearForcedSol
        (fun t ↦ 2 * (table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta))
        (fun t ↦ table1Sigma2 * m₁ t * m₂ t) v₂ ∧
      (∀ t ≥ 0, c₁_lo ≤ m₁ t ∧ m₁ t ≤ 9 ∧ m₁ t < table1Mu ∧ c₂_lo ≤ m₂ t ∧ m₂ t ≤ c₂_hi ∧
        0 ≤ v₁ t ∧ v₁ t ≤ Vmax ∧ 0 ≤ v₂ t ∧ v₂ t ≤ Vmax ∧
        gap ≤ dist (m₁ t, m₂ t) (malthusianEquilMeanPrey table1Alpha table1Chi table1Beta
          (m₁ t) (m₂ t), malthusianEquilMeanPredator table1Nu table1Theta table1Gamma table1Mu
          (m₁ t) (m₂ t))) ∧
      (fun t ↦ (m₁ t, m₂ t)) '' Ici 0 ≠
        (fun t ↦ (malthusianEquilMeanPrey table1Alpha table1Chi table1Beta (m₁ t) (m₂ t),
          malthusianEquilMeanPredator table1Nu table1Theta table1Gamma table1Mu
            (m₁ t) (m₂ t))) '' Ici 0 := by
  obtain ⟨hH_diff, hm_star, hv_star, m₁, m₂, c₁_lo, c₂_lo, c₂_hi, hm10, hm20, hc₁_lo, hc₂_lo,
    hχ_adm, hθ_adm, hsol, hm_bd9, hne⟩ := table1_lv_orbit_data
  have hα : 0 < table1Alpha := by norm_num [table1Alpha_eq]
  have hβ : 0 < table1Beta := by norm_num [table1Beta_eq]
  have hν : 0 < table1Nu := by norm_num [table1Nu_eq]
  have hγ : 0 < table1Gamma := by norm_num [table1Gamma_eq]
  have hδ : 0 < table1Gamma * table1Mu - table1Nu := by rw [← table1Delta_eq_relation]; norm_num
  obtain ⟨ha1, hb1, ha2, hb2⟩ := malthusianCoeff_contOn
    (α := table1Alpha) (χ := table1Chi) (ν := table1Nu) (θ := table1Theta) (β := table1Beta)
    (γ := table1Gamma) (μ := table1Mu) (σ₁ := table1Sigma1) (σ₂ := table1Sigma2)
    hsol.continuousOn_fst hsol.continuousOn_snd
  let v₁ := ODE.scalarLinearForcedSol (fun t ↦ 2 * (table1Beta * m₂ t + table1Alpha * table1Chi))
    (fun t ↦ table1Sigma1 * m₁ t * m₂ t) (1 / 10)
  let v₂ := ODE.scalarLinearForcedSol
    (fun t ↦ 2 * (table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta))
    (fun t ↦ table1Sigma2 * m₁ t * m₂ t) (1 / 10)
  have hv₁_sol := ODE.isScalarLinearForcedSol_scalarLinearForcedSol ha1 hb1 (1 / 10)
  have hv₂_sol := ODE.isScalarLinearForcedSol_scalarLinearForcedSol ha2 hb2 (1 / 10)
  have hv₁0 : v₁ 0 = 1 / 10 := ODE.scalarLinearForcedSol_zero _ _ _
  have hv₂0 : v₂ 0 = 1 / 10 := ODE.scalarLinearForcedSol_zero _ _ _
  let ζ₁ := table1Beta * c₂_lo + table1Alpha * table1Chi
  let ζ₂ := table1Gamma * (table1Mu - 9) + table1Nu * table1Theta
  have hζ₁ : 0 < ζ₁ := by dsimp [ζ₁]; rw [table1Beta_eq, table1Chi_eq]; positivity
  have hζ₂ : 0 < ζ₂ := by dsimp [ζ₂]; rw [table1Gamma_eq, table1Mu_eq, table1Theta_eq]; norm_num
  let Vmax := max (max (v₁ 0) ((table1Sigma1 / (2 * ζ₁)) * 9 * c₂_hi))
    (max (v₂ 0) ((table1Sigma2 / (2 * ζ₂)) * 9 * c₂_hi))
  have hVmax : 0 < Vmax := lt_of_lt_of_le (by rw [hv₁0]; norm_num)
    ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨c₀, _, _, _, hgap_pos, hgap_bd⟩ := exists_pos_gap_malthusianEquilMean
    hα hβ hν hγ hδ hsol hc₁_lo hc₂_lo hm_bd9 hχ_adm hθ_adm hne
  have horb := (orbit_image_ne_malthusianEquilMean hα hβ hν hγ hδ hsol hc₁_lo hc₂_lo
    (fun t ht ↦ ⟨(hm_bd9 t ht).1, (hm_bd9 t ht).2.1, (hm_bd9 t ht).2.2.1⟩) hχ_adm hθ_adm hne).2
  refine ⟨hH_diff, hm_star, hv_star, m₁, m₂, v₁, v₂, c₁_lo, c₂_lo, c₂_hi, _, Vmax,
    hm10, hm20, hv₁0, hv₂0, hc₁_lo, hc₂_lo, hgap_pos, hVmax, hχ_adm, hθ_adm,
    hsol, hv₁_sol, hv₂_sol, fun t ht ↦ ?_, horb⟩
  have hvb := malthusianVariance_bounds_of_damping hβ.le hγ.le
    (by norm_num [table1Sigma1_eq]) (by norm_num [table1Sigma2_eq])
    hsol.continuousOn_fst hsol.continuousOn_snd hc₁_lo.le hc₂_lo.le hm_bd9 hζ₁ le_rfl hζ₂ le_rfl
    (show 0 ≤ v₁ 0 by rw [hv₁0]; norm_num) (show 0 ≤ v₂ 0 by rw [hv₂0]; norm_num)
    hv₁_sol hv₂_sol ht
  exact ⟨(hm_bd9 t ht).1, (hm_bd9 t ht).2.1, by rw [table1Mu_eq]; linarith [(hm_bd9 t ht).2.1],
    (hm_bd9 t ht).2.2.1, (hm_bd9 t ht).2.2.2, hvb.1, hvb.2.2.1.trans (le_max_left _ _),
    hvb.2.2.2.1, hvb.2.2.2.2.2.trans (le_max_right _ _), (hgap_bd t ht).1⟩

/-- Benchmark Section 3.5 periodic variance orbit witness on Table 1 with initial means
`(m₁ 0, m₂ 0) = (4, 3)` and initial variances `(v₁ 0, v₂ 0) = (1 / 10, 1 / 10)` (Figures 3–4):
exhibits `T > 0` and the unique nonnegative `T`-periodic variance orbit `(v₁Per, v₂Per)` to
which `(v₁, v₂)` converges exponentially, while `(v₁Per, v₂Per)` and `(v₁^eq, v₂^eq)` are
non-constant and `(v₁^eq, v₂^eq)` avoids `v* = (1 / 300, 1 / 300)`. -/
theorem table1_malthusian_periodic_witness :
    ∃ (T : ℝ) (m₁ m₂ v₁ v₂ v₁Per v₂Per : ℝ → ℝ) (ζ₁ ζ₂ : ℝ),
      0 < T ∧ 0 < ζ₁ ∧ 0 < ζ₂ ∧
      m₁ 0 = 4 ∧ m₂ 0 = 3 ∧ v₁ 0 = 1 / 10 ∧ v₂ 0 = 1 / 10 ∧
      ODE.IsLotkaVolterraSol table1Alpha table1Beta
        (table1Gamma * table1Mu - table1Nu) table1Gamma m₁ m₂ ∧
      ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (table1Beta * m₂ t + table1Alpha * table1Chi))
        (fun t ↦ table1Sigma1 * m₁ t * m₂ t) v₁ ∧
      ODE.IsScalarLinearForcedSol
        (fun t ↦ 2 * (table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta))
        (fun t ↦ table1Sigma2 * m₁ t * m₂ t) v₂ ∧
      ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (table1Beta * m₂ t + table1Alpha * table1Chi))
        (fun t ↦ table1Sigma1 * m₁ t * m₂ t) v₁Per ∧
      ODE.IsScalarLinearForcedSol
        (fun t ↦ 2 * (table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta))
        (fun t ↦ table1Sigma2 * m₁ t * m₂ t) v₂Per ∧
      (∀ t ≥ 0, m₁ (t + T) = m₁ t ∧ m₂ (t + T) = m₂ t ∧
        v₁Per (t + T) = v₁Per t ∧ 0 ≤ v₁Per t ∧ v₂Per (t + T) = v₂Per t ∧ 0 ≤ v₂Per t ∧
        |v₁ t - v₁Per t| ≤ |v₁ 0 - v₁Per 0| * Real.exp (-2 * ζ₁ * t) ∧
        |v₂ t - v₂Per t| ≤ |v₂ 0 - v₂Per 0| * Real.exp (-2 * ζ₂ * t)) ∧
      Tendsto (fun t ↦ dist (v₁ t, v₂ t) (v₁Per t, v₂Per t)) atTop (𝓝 0) ∧
      (¬ ∃ c : ℝ, ∀ t ≥ 0, v₁Per t = c) ∧
      (¬ ∃ c : ℝ, ∀ t ≥ 0, v₂Per t = c) ∧
      (¬ ∃ c : ℝ × ℝ, ∀ t ≥ 0,
        (malthusianEquilVarPrey table1Alpha table1Chi table1Beta table1Sigma1 (m₁ t) (m₂ t),
          malthusianEquilVarPredator table1Nu table1Theta table1Gamma table1Mu table1Sigma2
            (m₁ t) (m₂ t)) = c) ∧
      ∃ t₁ ≥ 0,
        (malthusianEquilVarPrey table1Alpha table1Chi table1Beta table1Sigma1 (m₁ t₁) (m₂ t₁),
          malthusianEquilVarPredator table1Nu table1Theta table1Gamma table1Mu table1Sigma2
            (m₁ t₁) (m₂ t₁)) ≠
          (1 / 300, 1 / 300) := by
  obtain ⟨_, _, hv_star, m₁, m₂, c₁_lo, c₂_lo, _, hm10, hm20, hc₁_lo, hc₂_lo,
    hχ_adm, hθ_adm, hsol, hm_bd9, hne⟩ := table1_lv_orbit_data
  have hα : 0 < table1Alpha := by norm_num [table1Alpha_eq]
  have hβ : 0 < table1Beta := by norm_num [table1Beta_eq]
  have hν : 0 < table1Nu := by norm_num [table1Nu_eq]
  have hγ : 0 < table1Gamma := by norm_num [table1Gamma_eq]
  have hδ : 0 < table1Gamma * table1Mu - table1Nu := by rw [← table1Delta_eq_relation]; norm_num
  have hσ₁ : 0 < table1Sigma1 := by norm_num [table1Sigma1_eq]
  have hσ₂ : 0 < table1Sigma2 := by norm_num [table1Sigma2_eq]
  obtain ⟨ha1, hb1, ha2, hb2⟩ := malthusianCoeff_contOn
    (α := table1Alpha) (χ := table1Chi) (ν := table1Nu) (θ := table1Theta) (β := table1Beta)
    (γ := table1Gamma) (μ := table1Mu) (σ₁ := table1Sigma1) (σ₂ := table1Sigma2)
    hsol.continuousOn_fst hsol.continuousOn_snd
  let v₁ := ODE.scalarLinearForcedSol (fun t ↦ 2 * (table1Beta * m₂ t + table1Alpha * table1Chi))
    (fun t ↦ table1Sigma1 * m₁ t * m₂ t) (1 / 10)
  let v₂ := ODE.scalarLinearForcedSol
    (fun t ↦ 2 * (table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta))
    (fun t ↦ table1Sigma2 * m₁ t * m₂ t) (1 / 10)
  have hv₁_sol := ODE.isScalarLinearForcedSol_scalarLinearForcedSol ha1 hb1 (1 / 10)
  have hv₂_sol := ODE.isScalarLinearForcedSol_scalarLinearForcedSol ha2 hb2 (1 / 10)
  obtain ⟨hζ₁, hζ₂, T, hT, v₁Per, v₂Per, hper_m, hv₁Per_sol, hv₂Per_sol, hper_v, _, hattr,
    hnonconst⟩ := exists_periodic_malthusianVariance_and_tendsto hα hβ hν hγ hδ hσ₁ hσ₂
    hsol hc₁_lo hc₂_lo hm_bd9 hχ_adm hθ_adm
  obtain ⟨hbd, _, _, hdist⟩ := hattr hv₁_sol hv₂_sol
  obtain ⟨hnc1, hnc2, hnceq, t₁, ht₁, hne_star⟩ := hnonconst hne
  rw [← table1Delta_eq_relation, hv_star] at hne_star
  exact ⟨T, m₁, m₂, v₁, v₂, v₁Per, v₂Per, _, _, hT, hζ₁, hζ₂, hm10, hm20,
    ODE.scalarLinearForcedSol_zero _ _ _, ODE.scalarLinearForcedSol_zero _ _ _,
    hsol, hv₁_sol, hv₂_sol, hv₁Per_sol, hv₂Per_sol,
    fun t ht ↦ ⟨(hper_m t ht).1, (hper_m t ht).2.1, (hper_v t ht).1, (hper_v t ht).2.1,
      (hper_v t ht).2.2.1, (hper_v t ht).2.2.2, (hbd t ht).1, (hbd t ht).2⟩,
    hdist, hnc1, hnc2, hnceq, t₁, ht₁, hne_star⟩

end Papers.arxiv_2502_04160

end
