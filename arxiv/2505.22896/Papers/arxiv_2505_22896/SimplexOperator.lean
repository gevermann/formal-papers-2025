module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. D. George, C. Vignat, "Exploring
   Integration by Differentiation", arXiv:2505.22896, https://arxiv.org/abs/2505.22896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2505_22896.Basic
public import Papers.arxiv_2505_22896.SimplexReduction
public import TauCeti.Geometry.Convex.FullSimplex

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Three-Dimensional Simplex Reduction and Pseudo-Differential Truncation

Formalizes the three-dimensional specialization and operator derivation of Section 6.4 of R. D.
George and C. Vignat, "Exploring Integration by Differentiation" (`arXiv:2505.22896`,
`paper2.tex:691-764, 776-777`):

1. **Three-dimensional integral `I_{α,β,γ}` and Laplace regularization `J_{α,β,γ}(u)`
   (`paper2.tex:695-763`)**:
   - Evaluation `integral_fullSimplex3_comp_sum` and `simplex3WeightedLaplace_eq_integral`.
   - `u → 0⁺` convergence `tendsto_simplex3WeightedLaplace_nhdsGT_zero`.
   - 3D positive-orthant Euler integral factorization (`paper2.tex:728-739`).
2. **Pseudo-differential operator derivation `H(1 + ∂_u) f(-∂_u)` (`paper2.tex:718-756`)**:
   - Action of `f(-∂_u)` on `∫_0^∞ e^{-wt} t^{A-1} dt` via `pseudoDiffOp`.
   - Complex shift identity `e^{iy ∂_u} Φ(u) = Φ(u + iy)` via `HasFPowerSeriesOnBall` and
     `pseudoDiffOp_cexp_shift` on `LaplaceTransform.laplaceTransform`.
   - Fourier–Heaviside truncation of `∫_0^∞ e^{-ut} g(t) dt` to `∫_0^1 e^{-ut} g(t) dt` via
     `Real.sineIntegral` and dominated convergence (`Real.abs_sineIntegral_le`).

## Main declarations

* `Papers.«arxiv-2505.22896».integral_fullSimplex3_comp_sum`,
  `Papers.«arxiv-2505.22896».simplex3WeightedLaplace`,
  `Papers.«arxiv-2505.22896».simplex3WeightedLaplace_eq_integral`,
  `Papers.«arxiv-2505.22896».tendsto_simplex3WeightedLaplace_nhdsGT_zero`
* `Papers.«arxiv-2505.22896».integral_posOrthant3_rpow_mul_exp_neg_mul`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_rpow_laplace_Ioi`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_cexp_shift_laplace_Ioi`,
  `Papers.«arxiv-2505.22896».tendsto_fourier_heaviside_laplace_Ioi`

## Source correspondence

* `paper2.tex` Section 6.4 (`L691-764, L776-777`).
-/

public section

namespace Papers.arxiv_2505_22896

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Nat

/-! ### Three-dimensional `I_{α,β,γ}`, Laplace regularization `J_{α,β,γ}(u)`, and operator rule -/

section ThreeDimAndOperator

/-- Three-dimensional Prudnikov Entry (3.2.2.3) (`paper2.tex:695-700, 757-763`):
`I_{α,β,γ} = (Γ(α) Γ(β) Γ(γ) / Γ(α + β + γ)) ∫_0^1 f(t) t^{α + β + γ - 1} dt`. -/
theorem integral_fullSimplex3_comp_sum {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hint : IntegrableOn (fun t : ℝ ↦ f t * t ^ (α + β + γ - 1)) (Ioo (0 : ℝ) 1)) :
    ∫ x in TauCeti.fullSimplex 3,
        x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) * f (x 0 + x 1 + x 2) =
      (Real.Gamma α * Real.Gamma β * Real.Gamma γ / Real.Gamma (α + β + γ)) *
        ∫ t in Ioo (0 : ℝ) 1, f t * t ^ (α + β + γ - 1) := by
  let a : Fin 3 → ℝ := ![α, β, γ]
  have ha : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> assumption
  have hsum : ∑ i : Fin 3, a i = α + β + γ := by simp [a, Fin.sum_univ_three, add_assoc]
  have hprod : ∏ i : Fin 3, Real.Gamma (a i) = Real.Gamma α * Real.Gamma β * Real.Gamma γ := by
    simp [a, Fin.prod_univ_three, mul_assoc]
  rw [← hsum] at hint
  have hmain := integral_fullSimplex_comp_sum_mul_prod_rpow ha hf hint
  rw [hsum, hprod] at hmain
  refine Eq.trans (congrArg (fun g : EuclideanSpace ℝ (Fin 3) → ℝ ↦
      ∫ x in TauCeti.fullSimplex 3, g x) ?_) hmain
  ext x
  simp only [a, Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Regularized 3D simplex integral `J_{α,β,γ}(u)` (`paper2.tex:702-706`). -/
noncomputable def simplex3WeightedLaplace (α β γ : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ x in TauCeti.fullSimplex 3,
    x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
      f (x 0 + x 1 + x 2) * Real.exp (-(u * (x 0 + x 1 + x 2)))

theorem simplex3WeightedLaplace_def (α β γ : ℝ) (f : ℝ → ℝ) :
    simplex3WeightedLaplace α β γ f = fun u : ℝ ↦
      ∫ x in TauCeti.fullSimplex 3,
        x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
          f (x 0 + x 1 + x 2) * Real.exp (-(u * (x 0 + x 1 + x 2))) := by rfl

@[simp]
theorem simplex3WeightedLaplace_apply (α β γ : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    simplex3WeightedLaplace α β γ f u =
      ∫ x in TauCeti.fullSimplex 3,
        x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
          f (x 0 + x 1 + x 2) * Real.exp (-(u * (x 0 + x 1 + x 2))) := by rfl

/-- Evaluation of `J_{α,β,γ}(u)` (`paper2.tex:753-756`). -/
theorem simplex3WeightedLaplace_eq_integral {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hint : IntegrableOn (fun t : ℝ ↦ f t * t ^ (α + β + γ - 1)) (Ioo (0 : ℝ) 1))
    {u : ℝ} (hu : 0 ≤ u) :
    simplex3WeightedLaplace α β γ f u =
      (Real.Gamma α * Real.Gamma β * Real.Gamma γ / Real.Gamma (α + β + γ)) *
        ∫ t in Ioo (0 : ℝ) 1, f t * Real.exp (-(u * t)) * t ^ (α + β + γ - 1) := by
  let g : ℝ → ℝ := fun t ↦ f t * Real.exp (-(u * t))
  have hg_int : IntegrableOn (fun t : ℝ ↦ g t * t ^ (α + β + γ - 1)) (Ioo (0 : ℝ) 1) := by
    refine hint.norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hexp_le : Real.exp (-(u * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu ht.1.le))
    dsimp [g]
    rw [show f t * Real.exp (-(u * t)) * t ^ (α + β + γ - 1) =
        Real.exp (-(u * t)) * (f t * t ^ (α + β + γ - 1)) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) hexp_le
  have hmain := integral_fullSimplex3_comp_sum hα hβ hγ (f := g) (by fun_prop) hg_int
  rw [simplex3WeightedLaplace_apply]
  calc ∫ x in TauCeti.fullSimplex 3,
        x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
          f (x 0 + x 1 + x 2) * Real.exp (-(u * (x 0 + x 1 + x 2)))
      = ∫ x in TauCeti.fullSimplex 3,
          x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) * g (x 0 + x 1 + x 2) := by
        refine setIntegral_congr_fun (TauCeti.isCompact_fullSimplex 3).measurableSet fun x _ ↦ ?_
        dsimp [g]; ring
    _ = _ := hmain

/-- Convergence `J_{α,β,γ}(u) → I_{α,β,γ}` as `u → 0⁺` (`paper2.tex:757-761`). -/
theorem tendsto_simplex3WeightedLaplace_nhdsGT_zero {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) {f : ℝ → ℝ} (hf : Measurable f)
    (hint : IntegrableOn (fun t : ℝ ↦ f t * t ^ (α + β + γ - 1)) (Ioo (0 : ℝ) 1)) :
    Tendsto (simplex3WeightedLaplace α β γ f) (𝓝[>] 0)
      (𝓝 (∫ x in TauCeti.fullSimplex 3,
        x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) * f (x 0 + x 1 + x 2))) := by
  rw [integral_fullSimplex3_comp_sum hα hβ hγ hf hint]
  have hev : simplex3WeightedLaplace α β γ f =ᶠ[𝓝[>] 0]
      fun u : ℝ ↦ (Real.Gamma α * Real.Gamma β * Real.Gamma γ / Real.Gamma (α + β + γ)) *
        ∫ t in Ioo (0 : ℝ) 1, f t * Real.exp (-(u * t)) * t ^ (α + β + γ - 1) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact simplex3WeightedLaplace_eq_integral hα hβ hγ hf hint (mem_Ioi.mp hu).le
  rw [tendsto_congr' hev]
  refine Tendsto.const_mul _ ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ ↦ ‖f t * t ^ (α + β + γ - 1)‖) ?_ ?_ hint.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with u _
    exact (by fun_prop : Measurable fun t : ℝ ↦
      f t * Real.exp (-(u * t)) * t ^ (α + β + γ - 1)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hexp_le : Real.exp (-(u * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu0.le ht.1.le))
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show f t * Real.exp (-(u * t)) * t ^ (α + β + γ - 1) =
        Real.exp (-(u * t)) * (f t * t ^ (α + β + γ - 1)) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) hexp_le
  · filter_upwards with t
    have hcont : Continuous fun u : ℝ ↦ f t * Real.exp (-(u * t)) * t ^ (α + β + γ - 1) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Positive-orthant 3D Euler integral factorization (`paper2.tex:728-739`):
for `α, β, γ, u > 0`,
`∫_{(0,∞)^3} x₀^{α-1} x₁^{β-1} x₂^{γ-1} exp (-(u (x₀ + x₁ + x₂))) dx
  = Γ(α) Γ(β) Γ(γ) / u^{α + β + γ}
  = (Γ(α) Γ(β) Γ(γ) / Γ(α + β + γ)) ∫_0^∞ exp (-(u t)) t^{α + β + γ - 1} dt`. -/
theorem integral_posOrthant3_rpow_mul_exp_neg_mul {α β γ u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, 0 < x i},
        x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
          Real.exp (-(u * (x 0 + x 1 + x 2))) =
      Real.Gamma α * Real.Gamma β * Real.Gamma γ / u ^ (α + β + γ)) ∧
    (Real.Gamma α * Real.Gamma β * Real.Gamma γ / u ^ (α + β + γ) =
      (Real.Gamma α * Real.Gamma β * Real.Gamma γ / Real.Gamma (α + β + γ)) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-(u * t)) * t ^ (α + β + γ - 1)) := by
  have hA_pos : 0 < α + β + γ := by positivity
  have h1d : (∫ t in Ioi (0 : ℝ), Real.exp (-(u * t)) * t ^ (α + β + γ - 1)) =
      (1 / u) ^ (α + β + γ) * Real.Gamma (α + β + γ) := by
    simpa [mul_comm] using Real.integral_rpow_mul_exp_neg_mul_Ioi hA_pos hu
  have hrhs_eq : Real.Gamma α * Real.Gamma β * Real.Gamma γ / u ^ (α + β + γ) =
      (Real.Gamma α * Real.Gamma β * Real.Gamma γ / Real.Gamma (α + β + γ)) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-(u * t)) * t ^ (α + β + γ - 1) := by
    rw [h1d, one_div, Real.inv_rpow hu.le]
    have hgam : Real.Gamma (α + β + γ) ≠ 0 := (Real.Gamma_pos_of_pos hA_pos).ne'
    field_simp [hgam]
  refine ⟨?_, hrhs_eq⟩
  let a : Fin 3 → ℝ := ![α, β, γ]
  have ha : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> assumption
  let P : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Ioi (0 : ℝ)
  have hP_meas : MeasurableSet P := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  let E : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i : Fin 3, 0 < x i}
  have hE_eq : E = ⋂ i : Fin 3, {x : EuclideanSpace ℝ (Fin 3) | 0 < x i} := by
    ext x; simp [E]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hpi_eq : (volume : Measure (Fin 3 → ℝ)).restrict P =
      Measure.pi fun _ : Fin 3 ↦ volume.restrict (Ioi (0 : ℝ)) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hinter : P ∩ Set.univ.pi s = Set.univ.pi fun i : Fin 3 ↦ Ioi (0 : ℝ) ∩ s i := by
      ext y; simp [P, forall_and]
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), Set.inter_comm _ P, hinter,
      MeasureTheory.volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.restrict_apply (hs i), Set.inter_comm]
  have h1d_lint : ∀ i : Fin 3,
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a i - 1) * Real.exp (-(u * t))) =
        ENNReal.ofReal ((1 / u) ^ a i * Real.Gamma (a i)) := fun i ↦ by
    have hint_i : IntegrableOn (fun t : ℝ ↦ t ^ (a i - 1) * Real.exp (-(u * t))) (Ioi 0) :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (ha i) hu
    have hnn_i : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ t ^ (a i - 1) * Real.exp (-(u * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (ha i) hu,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_i hnn_i]
  have hprod_lint :
      ∫⁻ x in E, ‖x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
          Real.exp (-(u * (x 0 + x 1 + x 2)))‖ₑ =
        ENNReal.ofReal (Real.Gamma α * Real.Gamma β * Real.Gamma γ / u ^ (α + β + γ)) := by
    have hmeas_E : Measurable (E.indicator fun x : EuclideanSpace ℝ (Fin 3) ↦
        ‖x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
          Real.exp (-(u * (x 0 + x 1 + x 2)))‖ₑ) :=
      Measurable.indicator (by fun_prop) hE_meas
    rw [← lintegral_indicator hE_meas, ← hmp.lintegral_comp' hmeas_E.aemeasurable]
    have hcongr_P : (fun y : Fin 3 → ℝ ↦
        E.indicator (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ‖x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
            Real.exp (-(u * (x 0 + x 1 + x 2)))‖ₑ) (MeasurableEquiv.toLp 2 (Fin 3 → ℝ) y)) =
        P.indicator (fun y : Fin 3 → ℝ ↦
          ∏ i : Fin 3, ENNReal.ofReal (y i ^ (a i - 1) * Real.exp (-(u * y i)))) := by
      ext y
      have hy_iff : MeasurableEquiv.toLp 2 (Fin 3 → ℝ) y ∈ E ↔ y ∈ P := by
        simp [E, P, MeasurableEquiv.toLp_apply]
      by_cases hy : y ∈ P
      · rw [indicator_of_mem (hy_iff.mpr hy), indicator_of_mem hy]
        have hy_pos : ∀ i : Fin 3, 0 < y i := fun i ↦ hy i (mem_univ i)
        have hnn : 0 ≤ y 0 ^ (α - 1) * y 1 ^ (β - 1) * y 2 ^ (γ - 1) *
            Real.exp (-(u * (y 0 + y 1 + y 2))) :=
          mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hy_pos 0).le _)
            (Real.rpow_nonneg (hy_pos 1).le _)) (Real.rpow_nonneg (hy_pos 2).le _))
            (Real.exp_pos _).le
        simp only [MeasurableEquiv.toLp_apply]
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn,
          ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
            mul_nonneg (Real.rpow_nonneg (hy_pos i).le _) (Real.exp_pos _).le]
        congr 1
        simp only [Fin.prod_univ_three, a,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hexp : Real.exp (-(u * (y 0 + y 1 + y 2))) =
            Real.exp (-(u * y 0)) * Real.exp (-(u * y 1)) * Real.exp (-(u * y 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      · have hnot : MeasurableEquiv.toLp 2 (Fin 3 → ℝ) y ∉ E := fun hc ↦ hy (hy_iff.mp hc)
        rw [indicator_of_notMem hnot, indicator_of_notMem hy]
    rw [hcongr_P, lintegral_indicator hP_meas, hpi_eq]
    have hprod_sep := TauCeti.lintegral_fintype_prod_eq_prod₀
      (fun _ : Fin 3 ↦ (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
      (f := fun i t ↦ ENNReal.ofReal (t ^ (a i - 1) * Real.exp (-(u * t))))
      fun i ↦ (by fun_prop : Measurable fun t : ℝ ↦
        ENNReal.ofReal (t ^ (a i - 1) * Real.exp (-(u * t)))).aemeasurable
    rw [hprod_sep]
    simp_rw [h1d_lint]
    rw [Fin.prod_univ_three]
    have hnn0 : 0 ≤ (1 / u) ^ a 0 * Real.Gamma (a 0) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.Gamma_pos_of_pos (ha 0)).le
    have hnn1 : 0 ≤ (1 / u) ^ a 1 * Real.Gamma (a 1) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.Gamma_pos_of_pos (ha 1)).le
    rw [← ENNReal.ofReal_mul hnn0, ← ENNReal.ofReal_mul (mul_nonneg hnn0 hnn1)]
    congr 1
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_div,
      Real.inv_rpow hu.le]
    have hadd : u ^ α * u ^ β * u ^ γ = u ^ (α + β + γ) := by
      rw [← Real.rpow_add hu, ← Real.rpow_add hu]
    have hu0 : u ^ α ≠ 0 := (Real.rpow_pos_of_pos hu α).ne'
    have hu1 : u ^ β ≠ 0 := (Real.rpow_pos_of_pos hu β).ne'
    have hu2 : u ^ γ ≠ 0 := (Real.rpow_pos_of_pos hu γ).ne'
    rw [← hadd]
    field_simp [hu0, hu1, hu2]
  have hint_E : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
        Real.exp (-(u * (x 0 + x 1 + x 2)))) E := by
    refine ⟨?_, ?_⟩
    · exact (Measurable.mul (Measurable.mul (Measurable.mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable.pow_const _)
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable.pow_const _))
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).measurable.pow_const _))
        (by fun_prop)).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_eNorm, hprod_lint]
      exact ENNReal.ofReal_lt_top
  have hnn_E : 0 ≤ᵐ[volume.restrict E] fun x : EuclideanSpace ℝ (Fin 3) ↦
      x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
        Real.exp (-(u * (x 0 + x 1 + x 2))) := by
    filter_upwards [ae_restrict_mem hE_meas] with x hx
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hx 0).le _)
      (Real.rpow_nonneg (hx 1).le _)) (Real.rpow_nonneg (hx 2).le _)) (Real.exp_pos _).le
  have hofReal := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_E hnn_E
  have hnorm_eq : ∫⁻ x in E, ENNReal.ofReal (x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
        Real.exp (-(u * (x 0 + x 1 + x 2)))) =
      ∫⁻ x in E, ‖x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
        Real.exp (-(u * (x 0 + x 1 + x 2)))‖ₑ := by
    refine setLIntegral_congr_fun hE_meas fun x hx ↦ ?_
    have hx_nn : 0 ≤ x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
        Real.exp (-(u * (x 0 + x 1 + x 2))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hx 0).le _)
        (Real.rpow_nonneg (hx 1).le _)) (Real.rpow_nonneg (hx 2).le _)) (Real.exp_pos _).le
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx_nn]
  rw [hnorm_eq, hprod_lint] at hofReal
  have hint_nn : 0 ≤ ∫ x in E, x 0 ^ (α - 1) * x 1 ^ (β - 1) * x 2 ^ (γ - 1) *
      Real.exp (-(u * (x 0 + x 1 + x 2))) :=
    setIntegral_nonneg hE_meas fun x hx ↦
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hx 0).le _)
        (Real.rpow_nonneg (hx 1).le _)) (Real.rpow_nonneg (hx 2).le _)) (Real.exp_pos _).le
  have hrhs_nn : 0 ≤ Real.Gamma α * Real.Gamma β * Real.Gamma γ / u ^ (α + β + γ) :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hα).le
      (Real.Gamma_pos_of_pos hβ).le) (Real.Gamma_pos_of_pos hγ).le)
      (Real.rpow_nonneg hu.le _)
  exact (ENNReal.ofReal_eq_ofReal_iff hint_nn hrhs_nn).mp hofReal

private lemma rpow_nat_mul_rpow_sub_one {t A : ℝ} (ht : 0 < t) (n : ℕ) :
    t ^ n * t ^ (A - 1) = t ^ (A + n - 1) := by
  rw [← Real.rpow_natCast t n, ← Real.rpow_add ht]
  congr 1; ring

/-- Action of `f(-∂_u)` on `∫_0^∞ e^{-wt} t^{A-1} dt` (`paper2.tex:718-746`):
for `A > 0`, `u > 0`, and power series `f(t) = ∑' n, c n * t^n` satisfying
`∑' n, |c n| * (1 / u)^(A + n) * Γ(A + n) < ∞`,
`∫_0^∞ f(t) e^{-ut} t^{A-1} dt = f(-∂_u) (∫_0^∞ e^{-wt} t^{A-1} dt)`. -/
theorem pseudoDiffOp_rpow_laplace_Ioi {A u : ℝ} (hA : 0 < A) (hu : 0 < u) {c : ℕ → ℝ}
    (habs : Summable fun n : ℕ ↦ |c n| * (1 / u) ^ (A + n) * Real.Gamma (A + n)) :
    ∫ t in Ioi (0 : ℝ), (∑' n : ℕ, c n * t ^ n) * Real.exp (-(u * t)) * t ^ (A - 1) =
      pseudoDiffOp c (fun w : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * t ^ (A - 1)) u := by
  let ε : ℝ := u / 2
  have hε : 0 < ε := half_pos hu
  have hpos_ball : ∀ w ∈ Metric.ball u ε, u / 2 < w := fun w hw ↦ by
    have hdist : |w - u| < u / 2 := by simpa [Real.dist_eq, ε] using hw
    linarith [(abs_lt.mp hdist).1]
  have hint_all : ∀ n : ℕ, ∀ w ∈ Metric.ball u ε,
      IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-(w * t)) * t ^ (A - 1)) (Ioi 0) :=
    fun n w hw ↦ by
      have hw0 : 0 < w := lt_trans (half_pos hu) (hpos_ball w hw)
      have hAe : (fun t : ℝ ↦ t ^ n * Real.exp (-(w * t)) * t ^ (A - 1)) =ᵐ[
          volume.restrict (Ioi (0 : ℝ))]
          fun t : ℝ ↦ t ^ (A + n - 1) * Real.exp (-(w * t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [mul_right_comm, rpow_nat_mul_rpow_sub_one ht n]
      exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < A + n) hw0).congr
        hAe.symm
  have hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      ∀ w ∈ Metric.ball u ε, ∀ t ∈ Ioi 0,
        ‖(-t) ^ (n + 1) * Real.exp (-(w * t)) * t ^ (A - 1)‖ ≤ B t := fun n ↦ by
    refine ⟨fun t ↦ t ^ (A + (n + 1 : ℕ) - 1) * Real.exp (-((u / 2) * t)),
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < A + (n + 1 : ℕ))
        (half_pos hu),
      fun w hw t ht ↦ ?_⟩
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hw_gt : u / 2 < w := hpos_ball w hw
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos ht0,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos ht0 _), mul_right_comm,
      rpow_nat_mul_rpow_sub_one ht0 (n + 1)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ht0.le _)
    nlinarith [ht0.le]
  have hderiv := iteratedDeriv_setIntegral_exp_neg_mul measurableSet_Ioi hint_all hdom
  have hderiv_at_u : ∀ n : ℕ,
      iteratedDeriv n (fun w : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * t ^ (A - 1)) u =
        ∫ t in Ioi (0 : ℝ), (-t) ^ n * Real.exp (-(u * t)) * t ^ (A - 1) := fun n ↦
    hderiv n u (Metric.mem_ball_self hε)
  have hint_c : ∀ n : ℕ,
      IntegrableOn (fun t : ℝ ↦ c n * t ^ n * Real.exp (-(u * t)) * t ^ (A - 1)) (Ioi 0) :=
    fun n ↦ by
      have h := (hint_all n u (Metric.mem_ball_self hε)).const_mul (c n)
      exact h.congr (.of_forall fun t ↦ by ring)
  have hsumnorm : Summable fun n : ℕ ↦
      ∫ t in Ioi (0 : ℝ), ‖c n * t ^ n * Real.exp (-(u * t)) * t ^ (A - 1)‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) habs
    have hcongr : ∫ t in Ioi (0 : ℝ), ‖c n * t ^ n * Real.exp (-(u * t)) * t ^ (A - 1)‖ =
        |c n| * ∫ t in Ioi (0 : ℝ), t ^ (A + n - 1) * Real.exp (-(u * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0.le n),
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      calc |c n| * t ^ n * Real.exp (-(u * t)) * t ^ (A - 1)
          = |c n| * ((t ^ n * t ^ (A - 1)) * Real.exp (-(u * t))) := by ring
        _ = |c n| * (t ^ (A + n - 1) * Real.exp (-(u * t))) := by
            rw [rpow_nat_mul_rpow_sub_one ht0 n]
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < A + n) hu]
    exact le_of_eq (by ring)
  exact pseudoDiffOp_laplace_set measurableSet_Ioi hint_c hsumnorm hderiv_at_u

private lemma integrableOn_exp_neg_mul_norm_of_le {g : ℝ → ℝ} (hg : Measurable g) {r r₀ : ℝ}
    (hr : r ≤ r₀)
    (hgr : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * ‖g t‖) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(r₀ * t)) * ‖g t‖) (Ioi 0) := by
  refine hgr.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hexp : Real.exp (-(r₀ * t)) ≤ Real.exp (-(r * t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hr ht.le))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)

private lemma integrableOn_id_mul_exp_neg_mul_norm {g : ℝ → ℝ} (hg : Measurable g) {r r₀ : ℝ}
    (hr : r < r₀)
    (hgr : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * ‖g t‖) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(r₀ * t)) * ‖g t‖) (Ioi 0) := by
  let η : ℝ := r₀ - r
  have hη : 0 < η := sub_pos.mpr hr
  refine (hgr.const_mul η⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hlin : t * Real.exp (-(η * t)) ≤ η⁻¹ := by
    have hexp_ge : η * t ≤ Real.exp (η * t) := by linarith [Real.add_one_le_exp (η * t)]
    have hmul : t * Real.exp (-(η * t)) * η ≤ 1 := by
      calc t * Real.exp (-(η * t)) * η = (η * t) * Real.exp (-(η * t)) := by ring
        _ ≤ Real.exp (η * t) * Real.exp (-(η * t)) :=
          mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact (le_div_iff₀ hη).mpr hmul |>.trans_eq (one_div η)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le) (norm_nonneg _))]
  have hrew : Real.exp (-(r₀ * t)) = Real.exp (-(η * t)) * Real.exp (-(r * t)) := by
    rw [← Real.exp_add]; congr 1; dsimp [η]; ring
  calc t * Real.exp (-(r₀ * t)) * ‖g t‖
      = (t * Real.exp (-(η * t))) * (Real.exp (-(r * t)) * ‖g t‖) := by rw [hrew]; ring
    _ ≤ η⁻¹ * (Real.exp (-(r * t)) * ‖g t‖) :=
        mul_le_mul_of_nonneg_right hlin (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

private lemma norm_cexp_neg_mul_ofReal {z : ℂ} {t : ℝ} :
    ‖Complex.exp (-(z * (t : ℂ)))‖ = Real.exp (-(z.re * t)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

private lemma differentiableAt_laplaceTransform {g : ℝ → ℝ} (hg : Measurable g) {r : ℝ}
    (hgr : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * ‖g t‖) (Ioi 0))
    {z₀ : ℂ} (hz₀ : r < z₀.re) :
    DifferentiableAt ℂ (LaplaceTransform.laplaceTransform g) z₀ := by
  let δ : ℝ := (z₀.re - r) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hz₀)
  let r₀ : ℝ := (z₀.re + r) / 2
  have hr₀_gt : r < r₀ := by dsimp [r₀]; linarith
  have hball_re : ∀ z ∈ Metric.ball z₀ δ, r₀ < z.re := fun z hz ↦ by
    have hdist : |z₀.re - z.re| < δ := by
      have h1 : ‖z₀ - z‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hz
      have h2 : |z₀.re - z.re| ≤ ‖z₀ - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z₀ - z)
      exact lt_of_le_of_lt h2 h1
    dsimp [δ, r₀] at hdist ⊢
    linarith [(abs_lt.mp hdist).2]
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (g t : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) :=
    .of_forall fun z ↦ (Measurable.mul (by fun_prop) (by fun_prop)).aestronglyMeasurable
  have hF_int : Integrable (fun t : ℝ ↦ Complex.exp (-z₀ * (t : ℂ)) * (g t : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine (integrableOn_exp_neg_mul_norm_of_le hg hz₀.le hgr).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, neg_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real]
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ (-(t : ℂ)) * Complex.exp (-z₀ * (t : ℂ)) * (g t : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Measurable.mul (by fun_prop) (by fun_prop)).aestronglyMeasurable
  have hbound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ δ,
      ‖(-(t : ℂ)) * Complex.exp (-z * (t : ℂ)) * (g t : ℂ)‖ ≤
        t * Real.exp (-(r₀ * t)) * ‖g t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      neg_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real]
    have hexp : Real.exp (-(z.re * t)) ≤ Real.exp (-(r₀ * t)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hball_re z hz).le ht.le))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp ht.le) (norm_nonneg _)
  have hB_int : Integrable (fun t : ℝ ↦ t * Real.exp (-(r₀ * t)) * ‖g t‖)
      (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_id_mul_exp_neg_mul_norm hg hr₀_gt hgr
  have hdiff : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ δ,
      HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (t : ℂ)) * (g t : ℂ))
        ((-(t : ℂ)) * Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) z := by
    refine .of_forall fun t z _ ↦ ?_
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (t : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * (-(t : ℂ))) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp
    convert hexp.mul_const (g t : ℂ) using 1
    ring
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun z (t : ℝ) ↦ (-(t : ℂ)) * Complex.exp (-z * (t : ℂ)) * (g t : ℂ))
    (Metric.ball_mem_nhds z₀ hδ) hF_meas hF_int hF'_meas hbound hB_int hdiff
  have heq_fn : (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) =
      LaplaceTransform.laplaceTransform g := by
    ext z; exact (LaplaceTransform.laplaceTransform_def g z).symm
  rw [heq_fn] at hd
  exact hd.2.differentiableAt

/-- Complex shift operator identity `e^{iy ∂_u} Φ_g(u) = Φ_g(u + iy)` (`paper2.tex:748-752`):
for `r < u`, `|y| < u - r`, and `e^{-rt} ‖g(t)‖` integrable on `(0, ∞)`,
`pseudoDiffOp (fun n ↦ (-i y)^n / n!) (LaplaceTransform.laplaceTransform g) u =`
`LaplaceTransform.laplaceTransform g (u + i y)`. -/
theorem pseudoDiffOp_cexp_shift_laplace_Ioi {g : ℝ → ℝ} (hg : Measurable g) {r u y : ℝ}
    (hru : r < u) (hgr : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * ‖g t‖) (Ioi 0))
    (hy : |y| < u - r) :
    pseudoDiffOp (fun n : ℕ ↦ (-Complex.I * (y : ℂ)) ^ n / (n ! : ℂ))
        (LaplaceTransform.laplaceTransform g) (u : ℂ) =
      LaplaceTransform.laplaceTransform g ((u : ℂ) + (y : ℂ) * Complex.I) := by
  let R : ℝ≥0 := ⟨(|y| + (u - r)) / 2, by positivity⟩
  have hRy : |y| < (R : ℝ) := by change |y| < (|y| + (u - r)) / 2; linarith
  have hR_lt : (R : ℝ) < u - r := by change (|y| + (u - r)) / 2 < u - r; linarith
  have hRpos : (0 : ℝ) < R := lt_of_le_of_lt (abs_nonneg y) hRy
  have hpow : HasFPowerSeriesOnBall (LaplaceTransform.laplaceTransform g)
      (cauchyPowerSeries (LaplaceTransform.laplaceTransform g) (u : ℂ) R) (u : ℂ) R := by
    refine DifferentiableOn.hasFPowerSeriesOnBall (fun z hz ↦ ?_) hRpos
    have hre : r < z.re := by
      have hdist : |(u : ℝ) - z.re| ≤ R := by
        have h1 : ‖(u : ℂ) - z‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
        exact le_trans (by simpa [Complex.sub_re] using Complex.abs_re_le_norm ((u : ℂ) - z)) h1
      linarith [(abs_le.mp hdist).2]
    exact (differentiableAt_laplaceTransform hg hgr hre).differentiableWithinAt
  have ha_mem : -(-Complex.I * (y : ℂ)) ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
    change ‖-(-Complex.I * (y : ℂ))‖ < (R : ℝ)
    simpa [abs_mul] using hRy
  have hshift := pseudoDiffOp_cexp_shift hpow ha_mem
  rw [hshift]
  congr 1
  ring

private lemma intervalIntegral_symm_sin_mul_div (R c : ℝ) :
    ∫ y in (-R)..R, Real.sin (y * c) / y = 2 * Real.sineIntegral (R * c) := by
  by_cases hc : c = 0
  · subst hc; simp [Real.sineIntegral_zero]
  · have hint_sin : ∀ a b : ℝ,
        IntervalIntegrable (fun y : ℝ ↦ Real.sin (y * c) / y) volume a b := fun a b ↦ by
      refine (intervalIntegrable_const (c := |c|) (a := a) (b := b)).mono_fun
        (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      by_cases hy : y = 0
      · simp [hy]
      · rw [abs_div, div_le_iff₀ (abs_pos.mpr hy)]
        exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, mul_comm])
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hint_sin (-R) 0) (hint_sin 0 R)).symm
    have hneg : ∫ y in (-R)..(0 : ℝ), Real.sin (y * c) / y =
        ∫ y in (0 : ℝ)..R, Real.sin (y * c) / y := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun y : ℝ ↦ Real.sin (y * c) / y) (a := (0 : ℝ)) (b := R)
      simp only [neg_zero, neg_mul, Real.sin_neg, neg_div_neg_eq] at hcomp
      exact hcomp.symm
    have heq_mul : (fun y : ℝ ↦ Real.sin (y * c) / y) =
        fun y : ℝ ↦ c * (Real.sin (y * c) / (y * c)) := by
      ext y
      by_cases hy : y = 0
      · simp [hy]
      · field_simp [hy, hc]
    have hmul : ∫ y in (0 : ℝ)..R, Real.sin (y * c) / y = Real.sineIntegral (R * c) := by
      rw [heq_mul, intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := R)
        (f := fun s : ℝ ↦ Real.sin s / s) (c := c)
      rw [zero_mul] at hsub
      exact hsub.trans (Real.sineIntegral_eq_integral_sin_div (R * c)).symm
    rw [hsplit, hneg, two_mul, hmul]

private lemma norm_sin_mul_sub_div_exp_neg_mul_le {g : ℝ → ℝ} {r u y t : ℝ}
    (hru : r < u) (ht : 0 < t) :
    ‖(Real.sin (y * (1 - t)) / y) * Real.exp (-(u * t)) * g t‖ ≤
      (1 + (u - r)⁻¹) * (Real.exp (-(r * t)) * ‖g t‖) := by
  let η : ℝ := u - r
  have hη : 0 < η := sub_pos.mpr hru
  have hsin : |Real.sin (y * (1 - t)) / y| ≤ 1 + t := by
    by_cases hy : y = 0
    · simp [hy]; linarith
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hy)]
      calc |Real.sin (y * (1 - t))|
          ≤ |y * (1 - t)| := Real.abs_sin_le_abs
        _ = |1 - t| * |y| := by rw [abs_mul, mul_comm]
        _ ≤ (1 + t) * |y| := by
          gcongr
          calc |1 - t| ≤ |(1 : ℝ)| + |t| := abs_sub 1 t
            _ = 1 + t := by rw [abs_one, abs_of_pos ht]
  have hlin : (1 + t) * Real.exp (-(u * t)) ≤ (1 + η⁻¹) * Real.exp (-(r * t)) := by
    have hexp1 : 1 ≤ Real.exp (η * t) := Real.one_le_exp (mul_nonneg hη.le ht.le)
    have hexp2 : η * t ≤ Real.exp (η * t) := by linarith [Real.add_one_le_exp (η * t)]
    have ht_le : t ≤ η⁻¹ * Real.exp (η * t) := by
      have := (le_div_iff₀ hη).mpr (by linarith : t * η ≤ Real.exp (η * t))
      simpa [div_eq_mul_inv, mul_comm] using this
    have h1t : (1 + t) * Real.exp (-(η * t)) ≤ 1 + η⁻¹ := by
      calc (1 + t) * Real.exp (-(η * t))
          ≤ (Real.exp (η * t) + η⁻¹ * Real.exp (η * t)) * Real.exp (-(η * t)) :=
            mul_le_mul_of_nonneg_right (add_le_add hexp1 ht_le) (Real.exp_pos _).le
        _ = (1 + η⁻¹) * (Real.exp (η * t) * Real.exp (-(η * t))) := by ring
        _ = 1 + η⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hrew : Real.exp (-(u * t)) = Real.exp (-(η * t)) * Real.exp (-(r * t)) := by
      rw [← Real.exp_add]; congr 1; dsimp [η]; ring
    rw [hrew, ← mul_assoc (1 + t)]
    exact mul_le_mul_of_nonneg_right h1t (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs (g t)]
  calc |Real.sin (y * (1 - t)) / y| * Real.exp (-(u * t)) * ‖g t‖
      ≤ ((1 + t) * Real.exp (-(u * t))) * ‖g t‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsin (Real.exp_pos _).le) (norm_nonneg _)
    _ ≤ ((1 + η⁻¹) * Real.exp (-(r * t))) * ‖g t‖ :=
        mul_le_mul_of_nonneg_right hlin (norm_nonneg _)
    _ = (1 + (u - r)⁻¹) * (Real.exp (-(r * t)) * ‖g t‖) := by ring

/-- Fourier–Heaviside operator truncation `H(1 + ∂_u) Φ_g(u) = ∫_0^1 e^{-ut} g(t) dt`
(`paper2.tex:748-756`): for `r < u` and `e^{-rt} ‖g(t)‖` integrable on `(0, ∞)`,
1. `(e^{iy} Φ_g(u + iy)).im = ∫_0^∞ sin(y(1 - t)) e^{-ut} g(t) dt`;
2. `(1/2) Re Φ_g(u) + (2π)⁻¹ ∫_{-R}^R (e^{iy} Φ_g(u + iy)).im / y dy → ∫_0^1 e^{-ut} g(t) dt`
   as `R → ∞`. -/
theorem tendsto_fourier_heaviside_laplace_Ioi {g : ℝ → ℝ} (hg : Measurable g) {r u : ℝ}
    (hru : r < u) (hgr : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * ‖g t‖) (Ioi 0)) :
    (∀ y : ℝ,
      (Complex.exp ((y : ℂ) * Complex.I) *
          LaplaceTransform.laplaceTransform g ((u : ℂ) + (y : ℂ) * Complex.I)).im =
        ∫ t in Ioi (0 : ℝ), Real.sin (y * (1 - t)) * Real.exp (-(u * t)) * g t) ∧
    Tendsto (fun R : ℝ ↦
        (1 / 2 : ℝ) * (LaplaceTransform.laplaceTransform g (u : ℂ)).re +
          (2 * Real.pi)⁻¹ * ∫ y in (-R)..R,
            (Complex.exp ((y : ℂ) * Complex.I) *
              LaplaceTransform.laplaceTransform g ((u : ℂ) + (y : ℂ) * Complex.I)).im / y)
      atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, Real.exp (-(u * t)) * g t)) := by
  have hint_c : ∀ y : ℝ, IntegrableOn
      (fun t : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I) *
        (Complex.exp (-((u : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) * (g t : ℂ))) (Ioi 0) :=
    fun y ↦ by
      refine (integrableOn_exp_neg_mul_norm_of_le hg hru.le hgr).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [norm_mul, norm_mul,
        show (y : ℂ) * Complex.I = ((y : ℝ) : ℂ) * Complex.I from rfl,
        Complex.norm_exp_ofReal_mul_I, one_mul, neg_mul, norm_cexp_neg_mul_ofReal,
        Complex.norm_real]
      simp [Complex.add_re]
  have him_eval : ∀ y : ℝ,
      (Complex.exp ((y : ℂ) * Complex.I) *
          LaplaceTransform.laplaceTransform g ((u : ℂ) + (y : ℂ) * Complex.I)).im =
        ∫ t in Ioi (0 : ℝ), Real.sin (y * (1 - t)) * Real.exp (-(u * t)) * g t := fun y ↦ by
    rw [LaplaceTransform.laplaceTransform_def, ← integral_const_mul]
    have hint_inner : Integrable (fun t : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I) *
        (Complex.exp (-((u : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) * (g t : ℂ)))
        (volume.restrict (Ioi (0 : ℝ))) := hint_c y
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_inner]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hexp_split : Complex.exp ((y : ℂ) * Complex.I) *
          (Complex.exp (-((u : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) * (g t : ℂ)) =
        (Complex.exp (((y * (1 - t) : ℝ) : ℂ) * Complex.I)) *
          ((Real.exp (-(u * t)) * g t : ℝ) : ℂ) := by
      have h1 : Complex.exp ((y : ℂ) * Complex.I) *
            Complex.exp (-((u : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) =
          Complex.exp (((y * (1 - t) : ℝ) : ℂ) * Complex.I) *
            (Real.exp (-(u * t)) : ℂ) := by
        rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [← mul_assoc, h1, mul_assoc, ← Complex.ofReal_mul (Real.exp (-(u * t))) (g t)]
    rw [Complex.imCLM_apply, hexp_split, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.mul_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  refine ⟨him_eval, ?_⟩
  have hre_u : (LaplaceTransform.laplaceTransform g (u : ℂ)).re =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(u * t)) * g t := by
    have hint_u : Integrable (fun t : ℝ ↦ Complex.exp (-(u : ℂ) * (t : ℂ)) * (g t : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine (integrableOn_exp_neg_mul_norm_of_le hg hru.le hgr).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [norm_mul, neg_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real]
      simp
    rw [LaplaceTransform.laplaceTransform_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_u]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Complex.reCLM_apply, show -(u : ℂ) * (t : ℂ) = ((-(u * t) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hswap_R : ∀ᶠ R : ℝ in atTop,
      ∫ y in (-R)..R, (Complex.exp ((y : ℂ) * Complex.I) *
          LaplaceTransform.laplaceTransform g ((u : ℂ) + (y : ℂ) * Complex.I)).im / y =
        ∫ t in Ioi (0 : ℝ), (2 * Real.sineIntegral (R * (1 - t))) *
          Real.exp (-(u * t)) * g t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hcongr_y : (fun y : ℝ ↦ (Complex.exp ((y : ℂ) * Complex.I) *
        LaplaceTransform.laplaceTransform g ((u : ℂ) + (y : ℂ) * Complex.I)).im / y) =
        fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ),
          (Real.sin (y * (1 - t)) / y) * Real.exp (-(u * t)) * g t := by
      ext y
      rw [him_eval y, ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hcongr_y, intervalIntegral.integral_of_le (by linarith)]
    have hint_prod : Integrable
        (Function.uncurry fun y t : ℝ ↦
          (Real.sin (y * (1 - t)) / y) * Real.exp (-(u * t)) * g t)
        ((volume.restrict (Ioc (-R) R)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun y t : ℝ ↦
            (Real.sin (y * (1 - t)) / y) * Real.exp (-(u * t)) * g t)
          ((volume.restrict (Ioc (-R) R)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
        (Measurable.mul (Measurable.mul (by fun_prop) (by fun_prop))
          (hg.comp measurable_snd)).aestronglyMeasurable
      have hint_slice : ∀ y : ℝ, IntegrableOn
          (fun t : ℝ ↦ (Real.sin (y * (1 - t)) / y) * Real.exp (-(u * t)) * g t) (Ioi 0) :=
        fun y ↦ (hgr.const_mul (1 + (u - r)⁻¹)).mono'
          (Measurable.aestronglyMeasurable (by fun_prop)) <| by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact norm_sin_mul_sub_div_exp_neg_mul_le (g := g) hru ht
      rw [integrable_prod_iff hmeas]
      refine ⟨.of_forall hint_slice, ?_⟩
      let C : ℝ := ∫ t in Ioi (0 : ℝ), (1 + (u - r)⁻¹) * (Real.exp (-(r * t)) * ‖g t‖)
      refine Integrable.mono' (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne))
        hmeas.norm.integral_prod_right' ?_
      filter_upwards with y
      have hle : ∫ t in Ioi (0 : ℝ),
          ‖(Real.sin (y * (1 - t)) / y) * Real.exp (-(u * t)) * g t‖ ≤ C := by
        refine setIntegral_mono_on (hint_slice y).norm (hgr.const_mul (1 + (u - r)⁻¹))
          measurableSet_Ioi fun t ht ↦ ?_
        exact norm_sin_mul_sub_div_exp_neg_mul_le (g := g) hru (mem_Ioi.mp ht)
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hle
    rw [integral_integral_swap hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [integral_mul_const, integral_mul_const,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral_symm_sin_mul_div R (1 - t)]
  have hev_comb : (fun R : ℝ ↦ (1 / 2 : ℝ) * (LaplaceTransform.laplaceTransform g (u : ℂ)).re +
        (2 * Real.pi)⁻¹ * ∫ y in (-R)..R,
          (Complex.exp ((y : ℂ) * Complex.I) *
            LaplaceTransform.laplaceTransform g ((u : ℂ) + (y : ℂ) * Complex.I)).im / y) =ᶠ[atTop]
      fun R : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        ((1 / 2 : ℝ) + Real.pi⁻¹ * Real.sineIntegral (R * (1 - t))) *
          (Real.exp (-(u * t)) * g t) := by
    filter_upwards [hswap_R] with R hR
    rw [hre_u, hR, ← integral_const_mul, ← integral_const_mul]
    have hint1 : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (-(u * t)) * g t)) (Ioi 0) := by
      refine ((integrableOn_exp_neg_mul_norm_of_le hg hru.le hgr).const_mul (1 / 2 : ℝ)).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs (g t)]
    have hint2 : IntegrableOn
        (fun t : ℝ ↦ (2 * Real.pi)⁻¹ * ((2 * Real.sineIntegral (R * (1 - t))) *
          Real.exp (-(u * t)) * g t)) (Ioi 0) := by
      have hmeas2 : Measurable (fun t : ℝ ↦ (2 * Real.pi)⁻¹ *
          ((2 * Real.sineIntegral (R * (1 - t))) * Real.exp (-(u * t)) * g t)) :=
        measurable_const.mul ((measurable_const.mul
          (Real.continuous_sineIntegral.comp (by fun_prop)).measurable).mul
            (by fun_prop) |>.mul hg)
      refine ((integrableOn_exp_neg_mul_norm_of_le hg hru.le hgr).const_mul
        ((2 * Real.pi)⁻¹ * (2 * (Real.pi / 2 + 2)))).mono'
        hmeas2.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _),
        ← Real.norm_eq_abs (g t)]
      have hbd := Real.abs_sineIntegral_le (R * (1 - t))
      calc (2 * Real.pi)⁻¹ * (2 * |Real.sineIntegral (R * (1 - t))| *
            Real.exp (-(u * t)) * ‖g t‖)
          = (2 * Real.pi)⁻¹ * (2 * |Real.sineIntegral (R * (1 - t))| *
              (Real.exp (-(u * t)) * ‖g t‖)) := by ring
        _ ≤ (2 * Real.pi)⁻¹ * (2 * (Real.pi / 2 + 2) * (Real.exp (-(u * t)) * ‖g t‖)) := by
            gcongr
        _ = (2 * Real.pi)⁻¹ * (2 * (Real.pi / 2 + 2)) * (Real.exp (-(u * t)) * ‖g t‖) := by ring
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    field_simp [Real.pi_ne_zero]
  rw [tendsto_congr' hev_comb]
  have hlim_eq : ∫ t in Ioo (0 : ℝ) 1, Real.exp (-(u * t)) * g t =
      ∫ t in Ioi (0 : ℝ), (if t < 1 then (1 : ℝ) else 0) * (Real.exp (-(u * t)) * g t) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht0 : 0 < t
    · by_cases ht1 : t < 1
      · simp [ht0, ht1]
      · simp [ht0, ht1]
    · have hnot0 : t ∉ Ioi (0 : ℝ) := ht0
      have hnot1 : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ ht0 h.1
      simp [hnot0, hnot1]
  rw [hlim_eq]
  let B : ℝ → ℝ := fun t ↦ (1 / 2 + Real.pi⁻¹ * (Real.pi / 2 + 2)) * (Real.exp (-(r * t)) * ‖g t‖)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_
    (hgr.const_mul _) ?_
  · filter_upwards with R
    exact ((measurable_const.add (measurable_const.mul
      (Real.continuous_sineIntegral.comp (by fun_prop)).measurable)).mul
        ((Real.continuous_exp.comp (by fun_prop)).measurable.mul hg)).aestronglyMeasurable
  · filter_upwards with R
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hexp : Real.exp (-(u * t)) ≤ Real.exp (-(r * t)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hru.le ht.le))
    have hcoeff : |1 / 2 + Real.pi⁻¹ * Real.sineIntegral (R * (1 - t))| ≤
        1 / 2 + Real.pi⁻¹ * (Real.pi / 2 + 2) := by
      calc |1 / 2 + Real.pi⁻¹ * Real.sineIntegral (R * (1 - t))|
          ≤ |(1 / 2 : ℝ)| + |Real.pi⁻¹ * Real.sineIntegral (R * (1 - t))| := abs_add_le _ _
        _ = 1 / 2 + Real.pi⁻¹ * |Real.sineIntegral (R * (1 - t))| := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
              abs_of_pos (inv_pos.mpr Real.pi_pos)]
        _ ≤ 1 / 2 + Real.pi⁻¹ * (Real.pi / 2 + 2) := by
            gcongr; exact Real.abs_sineIntegral_le _
    dsimp only [B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      ← Real.norm_eq_abs (g t)]
    exact mul_le_mul hcoeff (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (by positivity)
  · have hae1 : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      have hsing : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [hsing] with t ht _
      exact ht
    filter_upwards [hae1] with t ht1
    refine Tendsto.mul_const _ ?_
    rcases lt_or_gt_of_ne ht1 with ht_lt | ht_gt
    · simp only [ht_lt, ↓reduceIte]
      have hpos : 0 < 1 - t := sub_pos.mpr ht_lt
      have harg : Tendsto (fun R : ℝ ↦ R * (1 - t)) atTop atTop :=
        Tendsto.atTop_mul_const hpos tendsto_id
      have hlim := ((Real.tendsto_sineIntegral_atTop.comp harg).const_mul Real.pi⁻¹).const_add
        (1 / 2 : ℝ)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rwa [show (1 / 2 : ℝ) + Real.pi⁻¹ * (Real.pi / 2) = 1 by field_simp [hpi]; ring] at hlim
    · simp only [not_lt.mpr ht_gt.le, ↓reduceIte]
      have hpos : 0 < t - 1 := sub_pos.mpr ht_gt
      have harg : Tendsto (fun R : ℝ ↦ R * (t - 1)) atTop atTop :=
        Tendsto.atTop_mul_const hpos tendsto_id
      have heq_neg : (fun R : ℝ ↦ (1 / 2 : ℝ) + Real.pi⁻¹ * Real.sineIntegral (R * (1 - t))) =
          fun R : ℝ ↦ (1 / 2 : ℝ) + Real.pi⁻¹ * (-Real.sineIntegral (R * (t - 1))) := by
        ext R
        rw [show R * (1 - t) = -(R * (t - 1)) by ring, Real.sineIntegral_neg]
      rw [heq_neg]
      have hlim :=
        (((Real.tendsto_sineIntegral_atTop.comp harg).neg).const_mul Real.pi⁻¹).const_add
          (1 / 2 : ℝ)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rwa [show (1 / 2 : ℝ) + Real.pi⁻¹ * -(Real.pi / 2) = 0 by field_simp [hpi]; ring] at hlim

end ThreeDimAndOperator

end Papers.arxiv_2505_22896
