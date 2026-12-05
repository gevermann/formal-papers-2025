module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farshid Jafarpour, "Exactly Solvable
   Population Model with Square-Root Growth Noise and Cell-Size Regulation", arXiv:2512.05190
   (v2), https://arxiv.org/abs/2512.05190, DOI: https://doi.org/10.1103/tld7-xr8p. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05190.BellmanHarris
public import Papers.arxiv_2512_05190.CellSizeRegulation
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Partitioning Noise and Asymmetric Cell Division

Formalization of Section 5 of Farshid Jafarpour, "Exactly Solvable Population Model with
Square-Root Growth Noise and Cell-Size Regulation" (`arXiv:2512.05190v2`), together with the
source discrepancy and sharp repair of Eqs. (53)–(54).

## Main declarations

- `genTimeLaplace_at_one`, `asymBirthRate`, `asymDivRate`, `asymBirthRate_dirac_half`,
  `integral_asymBirthRate_Ioi`, `asymDivRate_eq_integral_genTimeLaplace`,
  `asymBirthRate_solves_renewal`: Section 5 noise-independent birth/division rate equations.
- `asymDetSizeDensity`, `asymSizeDensity`, `fokkerPlanckSizeOp_asymSizeDensity`,
  `asymDetSizeDensity_dirac_half`, `asymSizeDensity_dirac_half`: literal paper formulas from
  Section 5.
- `asymDetSizeDensity_dirac_half_neg`, `integral_asymDetSizeDensity_dirac_half_eq_zero`,
  `asymDetSizeDensity_dirac_half_ne_detGeneralSizeDensity`,
  `absorbedMassZero_add_integral_asymSizeDensity_eq_zero`, `asymSizeDensity_dirac_half_neg`:
  genuine-carrier counterexamples proving that the literal factor `2` outside the bracket in
  Eqs. (53)–(54) yields negative values, zero total mass, and fails to recover the
  symmetric-division solution.
- `asymDetSizeDensityRepaired`, `asymSizeDensityRepaired`,
  `asymDetSizeDensityRepaired_nonneg`, `asymDetSizeDensityRepaired_dirac_half`,
  `transportDiffOp_asymDetSizeDensityRepaired`, `fokkerPlanckSizeOp_asymSizeDensityRepaired`,
  `integral_asymDetSizeDensityRepaired_Ioi`,
  `absorbedMassZero_add_integral_asymSizeDensityRepaired`: sharp repaired densities restoring
  nonnegativity, the symmetric-division limit, the PDE, and total normalization.

## Source correspondence

- `main.tex`, Section 5 (`main.tex:368-406`,
  `\label{eq:asym_decomp}` Eq. 48, Eqs. 49–53, `\label{eq:asym_n(s)_exact}` Eq. 54).

## Formalization notes

- Eqs. (53)–(54) (`main.tex:398-405`, `arXiv:2512.05190v2`): a factor
  of `2` is placed outside the bracket `⟨r F_d^{bck}(s/r)⟩_π - F_d^{bck}(s)` rather than inside on
  `2 ⟨r F_d^{bck}(s/r)⟩_π`; disproved by `integral_asymDetSizeDensity_eq_zero`,
  `asymDetSizeDensity_dirac_half_neg`, `integral_asymDetSizeDensity_dirac_half_eq_zero`,
  `asymDetSizeDensity_dirac_half_ne_detGeneralSizeDensity`,
  `absorbedMassZero_add_integral_asymSizeDensity_eq_zero`, and `asymSizeDensity_dirac_half_neg`,
  and repaired by `asymDetSizeDensityRepaired` and `asymSizeDensityRepaired`.
-/

namespace Papers.arxiv_2512_05190

open Filter MeasureTheory ProbabilityTheory Real Set Topology

public section

/-! ### Sound Renewal and Rate Relations under Asymmetric Division -/

/-- Noise independence of the Bellman-Harris Euler-Lotka factor `\tilde \rho(1) = s_b / s_d` for
arbitrary birth and division sizes `s_b, s_d` and growth noise `\sigma`. -/
theorem genTimeLaplace_at_one (σ s_b s_d : ℝ) : genTimeLaplace σ s_b s_d 1 = s_b / s_d := by
  simp [genTimeLaplace_apply]

/-- Steady-state per-capita birth rate `\beta(s_b) = 2 \int \alpha(s_b/r) r^{-1}\,d\pi(r)` under
asymmetric partitioning with division-ratio measure `piRatio`. -/
noncomputable def asymBirthRate (α : ℝ → ℝ) (piRatio : Measure ℝ) (s_b : ℝ) : ℝ :=
  2 * ∫ r, α (s_b / r) * (1 / r) ∂piRatio

@[simp]
lemma asymBirthRate_apply (α : ℝ → ℝ) (piRatio : Measure ℝ) (s_b : ℝ) :
    asymBirthRate α piRatio s_b = 2 * ∫ r, α (s_b / r) * (1 / r) ∂piRatio := by
  unfold asymBirthRate; rfl

lemma asymBirthRate_def :
    asymBirthRate = fun α piRatio s_b ↦ 2 * ∫ r, α (s_b / r) * (1 / r) ∂piRatio := by
  funext α piRatio s_b; exact asymBirthRate_apply α piRatio s_b

/-- Steady-state per-capita division rate `\alpha(s) = f_d^{\mathrm{bck}}(s) / (s \langle 1/s_d
\rangle_{\mathrm{bck}})` in terms of the backward-lineage division-size density. -/
noncomputable def asymDivRate (f_d_bck : ℝ → ℝ) (invMeanBck s : ℝ) : ℝ :=
  f_d_bck s / (s * invMeanBck)

@[simp]
lemma asymDivRate_apply (f_d_bck : ℝ → ℝ) (invMeanBck s : ℝ) :
    asymDivRate f_d_bck invMeanBck s = f_d_bck s / (s * invMeanBck) := by
  unfold asymDivRate; rfl

lemma asymDivRate_def :
    asymDivRate = fun f_d_bck invMeanBck s ↦ f_d_bck s / (s * invMeanBck) := by
  funext f_d_bck invMeanBck s; exact asymDivRate_apply f_d_bck invMeanBck s

/-- Reduction `\beta(s_b) = 4 \alpha(2 s_b)` at symmetric division `\pi = \delta_{1/2}`. -/
theorem asymBirthRate_dirac_half (α : ℝ → ℝ) (s_b : ℝ) :
    asymBirthRate α (Measure.dirac (1 / 2 : ℝ)) s_b = 4 * α (2 * s_b) := by
  rw [asymBirthRate_apply, integral_dirac, show s_b / (1 / 2 : ℝ) = 2 * s_b by ring,
    show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]; ring

/-- Closed-form expression for `asymBirthRate (asymDivRate f_d_bck invMeanBck) piRatio`. -/
theorem asymBirthRate_asymDivRate_eq {piRatio : Measure ℝ} (f_d_bck : ℝ → ℝ)
    {invMeanBck s_b : ℝ} (hinv : invMeanBck ≠ 0) (hs : s_b ≠ 0)
    (hpi : ∀ᵐ r ∂piRatio, 0 < r) :
    asymBirthRate (asymDivRate f_d_bck invMeanBck) piRatio s_b =
      (2 / (s_b * invMeanBck)) * ∫ r, f_d_bck (s_b / r) ∂piRatio := by
  rw [asymBirthRate_apply, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hpi] with r hr
  simp only [asymDivRate_apply]
  field_simp [hr.ne', hs, hinv]

private lemma integral_Ioi_inv_mul_div (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), r⁻¹ * f (s / r) = ∫ u in Ioi (0 : ℝ), f u := by
  have hcomp := MeasureTheory.integral_comp_mul_right_Ioi f 0 (inv_pos.mpr hr)
  rw [zero_mul, inv_inv, smul_eq_mul] at hcomp
  rw [integral_const_mul, show (∫ s in Ioi (0 : ℝ), f (s / r)) = ∫ s in Ioi (0 : ℝ), f (s * r⁻¹)
    from setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [div_eq_mul_inv], hcomp,
    inv_mul_cancel_left₀ hr.ne']

/-- Total birth-rate normalization `\int_0^\infty \beta(s_b)\,ds_b = 2` whenever `piRatio` is a
probability measure supported on `(0, 1)` and `\int_0^\infty \alpha(u)\,du = 1`. -/
theorem integral_asymBirthRate_Ioi {α : ℝ → ℝ} {piRatio : Measure ℝ}
    [IsProbabilityMeasure piRatio] (hpi : ∀ᵐ r ∂piRatio, r ∈ Ioo (0 : ℝ) 1)
    (hα_meas : Measurable α) (hint : IntegrableOn α (Ioi 0))
    (hnorm : ∫ u in Ioi (0 : ℝ), α u = 1) :
    IntegrableOn (asymBirthRate α piRatio) (Ioi 0) ∧
      ∫ s_b in Ioi (0 : ℝ), asymBirthRate α piRatio s_b = 2 := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ × ℝ → ℝ := fun p ↦ α (p.1 / p.2) * (1 / p.2)
  have hG_meas : AEStronglyMeasurable G (μ₀.prod piRatio) :=
    ((hα_meas.comp (measurable_fst.div measurable_snd)).mul
      (measurable_const.div measurable_snd)).aestronglyMeasurable
  have hG_int : Integrable G (μ₀.prod piRatio) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hpi] with r (hr : r ∈ Ioo 0 1)
      have h1 : IntegrableOn (fun s_b ↦ α (s_b * r⁻¹)) (Ioi 0) :=
        (integrableOn_Ioi_comp_mul_right_iff (f := α) 0 (inv_pos.mpr hr.1)).mpr
          (by simpa [zero_mul] using hint)
      exact (h1.mul_const (1 / r)).congr (ae_of_all _ fun s_b ↦ by simp [G, div_eq_mul_inv])
    · refine (integrable_const (∫ u in Ioi (0 : ℝ), ‖α u‖)).congr ?_
      filter_upwards [hpi] with r (hr : r ∈ Ioo 0 1)
      have heq : ∫ s_b in Ioi (0 : ℝ), ‖G (s_b, r)‖ =
          ∫ s_b in Ioi (0 : ℝ), r⁻¹ * ‖α (s_b / r)‖ :=
        setIntegral_congr_fun measurableSet_Ioi fun s_b _ ↦ by
          simp only [G, one_div, norm_mul, norm_inv, Real.norm_of_nonneg hr.1.le]; ring
      rw [heq, integral_Ioi_inv_mul_div (fun u ↦ ‖α u‖) hr.1]
  have h_ae_int : ∀ᵐ r ∂piRatio, ∫ s_b in Ioi (0 : ℝ), G (s_b, r) = 1 := by
    filter_upwards [hpi] with r (hr : r ∈ Ioo 0 1)
    have heq : ∫ s_b in Ioi (0 : ℝ), G (s_b, r) = ∫ s_b in Ioi (0 : ℝ), r⁻¹ * α (s_b / r) :=
      setIntegral_congr_fun measurableSet_Ioi fun s_b _ ↦ by simp only [G, one_div]; ring
    rw [heq, integral_Ioi_inv_mul_div α hr.1, hnorm]
  refine ⟨(hG_int.integral_prod_left.const_mul 2).congr
    (ae_of_all _ fun s_b ↦ (asymBirthRate_apply α piRatio s_b).symm), ?_⟩
  have hcongr : ∫ s_b in Ioi (0 : ℝ), asymBirthRate α piRatio s_b =
      2 * ∫ s_b in Ioi (0 : ℝ), ∫ r, G (s_b, r) ∂piRatio := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s_b _ ↦ asymBirthRate_apply α piRatio s_b
  rw [hcongr, integral_integral_swap hG_int, integral_congr_ae h_ae_int, integral_const,
    smul_eq_mul, mul_one, Measure.real_def, measure_univ, ENNReal.toReal_one]; ring

/-- Division-rate integral balance in terms of the Bellman-Harris Laplace factor at `p = 1`. -/
theorem asymDivRate_eq_integral_genTimeLaplace {piRatio : Measure ℝ}
    {f_d_bck : ℝ → ℝ} {fLinCond : ℝ → ℝ → ℝ} {invMeanBck σ s_d : ℝ}
    (hinv : invMeanBck ≠ 0) (hs_d : 0 < s_d) (hpi : ∀ᵐ r ∂piRatio, 0 < r)
    (hstat : ∀ s ∈ Ioi (0 : ℝ), f_d_bck s =
      2 * ∫ s_b' in Ioi (0 : ℝ), (∫ q, f_d_bck (s_b' / q) ∂piRatio) * fLinCond s s_b') :
    asymDivRate f_d_bck invMeanBck s_d =
      ∫ s_b' in Ioi (0 : ℝ),
        asymBirthRate (asymDivRate f_d_bck invMeanBck) piRatio s_b' *
          genTimeLaplace σ s_b' s_d 1 * fLinCond s_d s_b' := by
  have hcongr : ∫ s_b' in Ioi (0 : ℝ),
        asymBirthRate (asymDivRate f_d_bck invMeanBck) piRatio s_b' *
          genTimeLaplace σ s_b' s_d 1 * fLinCond s_d s_b' =
      (1 / (s_d * invMeanBck)) *
        (2 * ∫ s_b' in Ioi (0 : ℝ), (∫ q, f_d_bck (s_b' / q) ∂piRatio) * fLinCond s_d s_b') := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s_b' (hs_b' : 0 < s_b') ↦ ?_
    rw [asymBirthRate_asymDivRate_eq f_d_bck hinv hs_b'.ne' hpi, genTimeLaplace_at_one]
    field_simp [hs_b'.ne', hs_d.ne', hinv]
  rw [hcongr, ← hstat s_d hs_d, asymDivRate_apply]; ring

/-- Noise-independent renewal equation satisfied by `\beta = \mathrm{asymBirthRate}(\alpha, \pi)`
for `\alpha = \mathrm{asymDivRate}(f_d^{\mathrm{bck}}, \mathrm{invMeanBck})`. -/
theorem asymBirthRate_solves_renewal {piRatio : Measure ℝ}
    {f_d_bck : ℝ → ℝ} {fLinCond : ℝ → ℝ → ℝ} {invMeanBck σ s_b : ℝ}
    (hinv : invMeanBck ≠ 0) (hs_b : 0 < s_b) (hpi : ∀ᵐ r ∂piRatio, 0 < r)
    (hstat : ∀ s ∈ Ioi (0 : ℝ), f_d_bck s =
      2 * ∫ s_b' in Ioi (0 : ℝ), (∫ q, f_d_bck (s_b' / q) ∂piRatio) * fLinCond s s_b') :
    asymBirthRate (asymDivRate f_d_bck invMeanBck) piRatio s_b =
      2 * ∫ r, (∫ s_b' in Ioi (0 : ℝ),
        asymBirthRate (asymDivRate f_d_bck invMeanBck) piRatio s_b' *
          genTimeLaplace σ s_b' (s_b / r) 1 * fLinCond (s_b / r) s_b') * (1 / r) ∂piRatio := by
  rw [asymBirthRate_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hpi] with r hr
  rw [asymDivRate_eq_integral_genTimeLaplace hinv (div_pos hs_b hr) hpi hstat]

/-! ### Literal Section 5 Size-Density Formulas and Source Discrepancy -/

/-- Literal deterministic (`\sigma = 0`) cell-size distribution expression from the source text
under asymmetric division with division-ratio measure `piRatio` and backward-lineage division-size
CDF `F_d^{\mathrm{bck}}` (containing a factor-of-2 misplacement addressed below). -/
noncomputable def asymDetSizeDensity (piRatio : Measure ℝ) (F_d_bck : ℝ → ℝ)
    (invMeanBck s : ℝ) : ℝ :=
  (2 / invMeanBck) * ((∫ r, r * F_d_bck (s / r) ∂piRatio) - F_d_bck s) / s ^ 2

@[simp]
lemma asymDetSizeDensity_apply (piRatio : Measure ℝ) (F_d_bck : ℝ → ℝ) (invMeanBck s : ℝ) :
    asymDetSizeDensity piRatio F_d_bck invMeanBck s =
      (2 / invMeanBck) * ((∫ r, r * F_d_bck (s / r) ∂piRatio) - F_d_bck s) / s ^ 2 := by
  unfold asymDetSizeDensity; rfl

lemma asymDetSizeDensity_def :
    asymDetSizeDensity = fun piRatio F_d_bck invMeanBck s ↦
      (2 / invMeanBck) * ((∫ r, r * F_d_bck (s / r) ∂piRatio) - F_d_bck s) / s ^ 2 := by
  funext piRatio F_d_bck invMeanBck s; exact asymDetSizeDensity_apply piRatio F_d_bck invMeanBck s

/-- Literal steady-state cell-size distribution (`\sigma > 0`) under asymmetric partitioning from
the source text, given by the one-sided exponential moving average of `asymDetSizeDensity`. -/
noncomputable def asymSizeDensity (σ : ℝ) (piRatio : Measure ℝ) (F_d_bck : ℝ → ℝ)
    (invMeanBck s : ℝ) : ℝ :=
  expMovingAvg σ (asymDetSizeDensity piRatio F_d_bck invMeanBck) s

@[simp]
lemma asymSizeDensity_apply (σ : ℝ) (piRatio : Measure ℝ) (F_d_bck : ℝ → ℝ) (invMeanBck s : ℝ) :
    asymSizeDensity σ piRatio F_d_bck invMeanBck s =
      expMovingAvg σ (asymDetSizeDensity piRatio F_d_bck invMeanBck) s := by
  unfold asymSizeDensity; rfl

lemma asymSizeDensity_def :
    asymSizeDensity = fun σ piRatio F_d_bck invMeanBck s ↦
      expMovingAvg σ (asymDetSizeDensity piRatio F_d_bck invMeanBck) s := by
  funext σ piRatio F_d_bck invMeanBck s
  exact asymSizeDensity_apply σ piRatio F_d_bck invMeanBck s

/-- Invariance of the Fokker-Planck size operator under exponential smoothing of
`asymDetSizeDensity`. -/
theorem fokkerPlanckSizeOp_asymSizeDensity {σ : ℝ} (hσ : σ ≠ 0) (piRatio : Measure ℝ)
    (F_d_bck : ℝ → ℝ) (invMeanBck : ℝ) {s : ℝ} (hs : 0 < s)
    (hcont : ContinuousOn (asymDetSizeDensity piRatio F_d_bck invMeanBck) (Ioi 0))
    (hint : IntegrableOn (fun s' ↦
      asymDetSizeDensity piRatio F_d_bck invMeanBck s' * Real.exp (-s' / σ ^ 2)) (Ioi 0))
    (hdiff : DifferentiableAt ℝ (asymDetSizeDensity piRatio F_d_bck invMeanBck) s) :
    fokkerPlanckSizeOp σ (asymSizeDensity σ piRatio F_d_bck invMeanBck) s =
      transportDiffOp (asymDetSizeDensity piRatio F_d_bck invMeanBck) s := by
  have heq : asymSizeDensity σ piRatio F_d_bck invMeanBck =
      expMovingAvg σ (asymDetSizeDensity piRatio F_d_bck invMeanBck) := by
    ext x; exact asymSizeDensity_apply σ piRatio F_d_bck invMeanBck x
  rw [heq, fokkerPlanckSizeOp_expMovingAvg_eq_transportDiffOp hσ hs hcont hint hdiff]

/-- Evaluation of `asymDetSizeDensity` when `\pi = \delta_{1/2}` and
`F_d^{\mathrm{bck}}(s) = F_b(s/2)`. -/
theorem asymDetSizeDensity_dirac_half (F_b : ℝ → ℝ) (invMeanBck s : ℝ) :
    asymDetSizeDensity (Measure.dirac (1 / 2 : ℝ)) (fun u ↦ F_b (u / 2)) invMeanBck s =
      (2 / invMeanBck) * ((1 / 2) * F_b s - F_b (s / 2)) / s ^ 2 := by
  simp only [asymDetSizeDensity_apply, integral_dirac, show s / (1 / 2 : ℝ) / 2 = s by ring]

/-- Evaluation of `asymSizeDensity` when `\pi = \delta_{1/2}` and
`F_d^{\mathrm{bck}}(s) = F_b(s/2)`. -/
theorem asymSizeDensity_dirac_half (σ : ℝ) (F_b : ℝ → ℝ) (invMeanBck s : ℝ) :
    asymSizeDensity σ (Measure.dirac (1 / 2 : ℝ)) (fun u ↦ F_b (u / 2)) invMeanBck s =
      expMovingAvg σ (fun x ↦ (2 / invMeanBck) * ((1 / 2) * F_b x - F_b (x / 2)) / x ^ 2) s := by
  simp only [asymSizeDensity_apply]; congr 1; ext x
  exact asymDetSizeDensity_dirac_half F_b invMeanBck x

private lemma continuousOn_Ioi_of_setIntegral {F f : ℝ → ℝ}
    (hF : ∀ s : ℝ, 0 < s → F s = ∫ u in Ioc 0 s, f u)
    (hint_f : IntegrableOn f (Ioi 0)) : ContinuousOn F (Ioi 0) := by
  intro s₀ (hs₀ : 0 < s₀)
  have hint_icc : IntegrableOn f (uIcc (s₀ / 2) (s₀ + 1)) := by
    rw [uIcc_of_le (by linarith)]
    exact hint_f.mono_set fun x hx ↦ (half_pos hs₀).trans_le hx.1
  have hcont_iv : ContinuousOn (fun s ↦ (∫ u in Ioc 0 (s₀ / 2), f u) +
      ∫ u in (s₀ / 2)..s, f u) (Icc (s₀ / 2) (s₀ + 1)) := by
    refine continuousOn_const.add ?_
    simpa only [uIcc_of_le (by linarith : s₀ / 2 ≤ s₀ + 1)] using
      intervalIntegral.continuousOn_primitive_interval hint_icc
  have hev : (fun s ↦ (∫ u in Ioc 0 (s₀ / 2), f u) + ∫ u in (s₀ / 2)..s, f u) =ᶠ[𝓝 s₀] F := by
    filter_upwards [Ioo_mem_nhds (half_lt_self hs₀) (lt_add_one s₀)] with s hs
    have hpos : 0 < s := (half_pos hs₀).trans hs.1
    rw [hF s hpos, intervalIntegral.integral_of_le hs.1.le,
      ← Ioc_union_Ioc_eq_Ioc (half_pos hs₀).le hs.1.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_f.mono_set Ioc_subset_Ioi_self)
        (hint_f.mono_set fun u hu ↦ (half_pos hs₀).trans hu.1)]
  exact ((hcont_iv.continuousAt (Icc_mem_nhds (half_lt_self hs₀) (lt_add_one s₀))).congr
    hev).continuousWithinAt

private lemma integral_cdf_div_sq_Ioi {F f : ℝ → ℝ}
    (hF : ∀ s : ℝ, 0 < s → F s = ∫ u in Ioc 0 s, f u)
    (hint_f : IntegrableOn f (Ioi 0)) (hint_inv : IntegrableOn (fun u ↦ f u / u) (Ioi 0)) :
    IntegrableOn (fun s ↦ F s / s ^ 2) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), F s / s ^ 2 = ∫ u in Ioi (0 : ℝ), f u / u := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then f p.1 * (p.2 ^ 2)⁻¹ else 0
  have hfst : QuasiMeasurePreserving Prod.fst (μ₀.prod μ₀) μ₀ :=
    Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd (μ₀.prod μ₀) μ₀ :=
    Measure.quasiMeasurePreserving_snd
  have hG_meas : AEStronglyMeasurable G (μ₀.prod μ₀) := by
    have hf1 := hint_f.aestronglyMeasurable.comp_quasiMeasurePreserving hfst
    have hw2 := (by fun_prop : Measurable fun s : ℝ ↦ (s ^ 2)⁻¹).aestronglyMeasurable
      |>.comp_quasiMeasurePreserving hsnd
    refine ((hf1.mul hw2).indicator (measurableSet_le measurable_fst measurable_snd)).congr
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p.1 ≤ p.2 <;> simp [G, Set.indicator, hp]
  have hinv_sq : ∀ {u : ℝ}, 0 < u →
      IntegrableOn (fun s : ℝ ↦ (s ^ 2)⁻¹) (Ioi u) ∧ ∫ s in Ioi u, (s ^ 2)⁻¹ = u⁻¹ :=
    fun {u} hu ↦ by
      have hd : ∀ x ∈ Ici u, HasDerivAt (fun t : ℝ ↦ -t⁻¹) ((x ^ 2)⁻¹) x := fun x hx ↦
        ((hasDerivAt_neg x⁻¹).comp x (hasDerivAt_inv (hu.trans_le hx).ne')).congr_deriv (by simp)
      have ht : Tendsto (fun t : ℝ ↦ -t⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0)).neg
      refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd
        (fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)) ht, ?_⟩
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)) ht]
      ring
  have hG_u : ∀ u ∈ Ioi (0 : ℝ),
      EqOn (fun s ↦ G (u, s)) ((Ici u).indicator (fun s ↦ f u * (s ^ 2)⁻¹)) (Ioi 0) :=
    fun u _ s _ ↦ by by_cases h1 : u ≤ s <;> simp [G, h1]
  have hG_int : Integrable G (μ₀.prod μ₀) := by
    rw [integrable_prod_iff hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have h_ind : Integrable ((Ici u).indicator (fun s ↦ f u * (s ^ 2)⁻¹)) μ₀ := by
        refine (integrable_indicator_iff measurableSet_Ici).mpr ?_
        rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ici,
          inter_eq_left.mpr fun _ hs ↦ hu.trans_le hs]
        exact ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (hinv_sq hu).1).const_mul (f u)
      exact h_ind.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hG_u u hu hs).symm)
    · refine hint_inv.norm.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
      have hcongr : EqOn (fun s ↦ ‖G (u, s)‖)
          ((Ici u).indicator (fun s ↦ ‖f u‖ * (s ^ 2)⁻¹)) (Ioi 0) := fun s hs ↦ by
        have hGs : G (u, s) = (Ici u).indicator (fun s ↦ f u * (s ^ 2)⁻¹) s := hG_u u hu hs
        dsimp only
        rw [hGs, norm_indicator_eq_indicator_norm]
        exact congrFun (indicator_congr fun _ _ ↦ by
          rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]) s
      have hsub : Ici u ⊆ Ioi 0 := fun _ hs ↦ hu.trans_le hs
      have h_eq : ∫ s in Ioi (0 : ℝ), ‖G (u, s)‖ = ‖f u‖ * ∫ s in Ioi u, (s ^ 2)⁻¹ := by
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr hsub,
          integral_Ici_eq_integral_Ioi, integral_const_mul]
      dsimp only
      rw [norm_div, Real.norm_of_nonneg hu.le, div_eq_mul_inv, h_eq, (hinv_sq hu).2]
  have hinner_s : ∀ s ∈ Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), G (u, s) = F s / s ^ 2 :=
    fun s (hs : 0 < s) ↦ by
      have hcongr : EqOn (fun u ↦ G (u, s)) ((Ioc 0 s).indicator (fun u ↦ f u * (s ^ 2)⁻¹))
          (Ioi 0) := fun u (hu : 0 < u) ↦ by by_cases h1 : u ≤ s <;> simp [G, hu, h1]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
        integral_mul_const, ← hF s hs, div_eq_mul_inv]
  have hinner_u : ∀ u ∈ Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G (u, s) = f u / u :=
    fun u (hu : 0 < u) ↦ by
      have hsub : Ici u ⊆ Ioi 0 := fun _ hs ↦ hu.trans_le hs
      rw [setIntegral_congr_fun measurableSet_Ioi (hG_u u hu),
        integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr hsub,
        integral_Ici_eq_integral_Ioi, integral_const_mul, (hinv_sq hu).2, div_eq_mul_inv]
  refine ⟨hG_int.integral_prod_right.congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hinner_s s hs), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hinner_s,
    ← setIntegral_congr_fun measurableSet_Ioi hinner_u]
  exact (integral_integral_swap (f := fun u s ↦ G (u, s)) hG_int).symm

private lemma integral_shifted_cdf_div_sq {piRatio : Measure ℝ} [IsProbabilityMeasure piRatio]
    {F_d_bck f_d_bck : ℝ → ℝ} (hpi : ∀ᵐ r ∂piRatio, r ∈ Ioo (0 : ℝ) 1)
    (hF : ∀ s : ℝ, 0 < s → F_d_bck s = ∫ u in Ioc 0 s, f_d_bck u)
    (hint_f : IntegrableOn f_d_bck (Ioi 0))
    (hint_inv : IntegrableOn (fun u ↦ f_d_bck u / u) (Ioi 0)) :
    IntegrableOn (fun s ↦ (∫ r, r * F_d_bck (s / r) ∂piRatio) / s ^ 2) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (∫ r, r * F_d_bck (s / r) ∂piRatio) / s ^ 2 =
        ∫ u in Ioi (0 : ℝ), f_d_bck u / u := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let H : ℝ × ℝ → ℝ := fun p ↦ p.2 * F_d_bck (p.1 / p.2) / p.1 ^ 2
  obtain ⟨hint_g, heq_g⟩ := integral_cdf_div_sq_Ioi hF hint_f hint_inv
  have hF_cont := continuousOn_Ioi_of_setIntegral hF hint_f
  have hU_ae : ∀ᵐ p ∂(μ₀.prod piRatio), p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioo)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    filter_upwards [hpi] with r hr; exact ⟨hs, hr⟩
  have hH_cont : ContinuousOn H (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
    have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / p.2) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
      continuousOn_fst.div continuousOn_snd fun p hp ↦ hp.2.1.ne'
    have hF_comp :
        ContinuousOn (fun p : ℝ × ℝ ↦ F_d_bck (p.1 / p.2)) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
      hF_cont.comp hdiv fun p hp ↦ div_pos hp.1 hp.2.1
    exact (continuousOn_snd.mul hF_comp).div (continuousOn_fst.pow 2)
      fun p hp ↦ pow_ne_zero 2 hp.1.ne'
  have hH_meas : AEStronglyMeasurable H (μ₀.prod piRatio) := by
    have hsm : AEStronglyMeasurable H
        ((μ₀.prod piRatio).restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1)) :=
      hH_cont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioo)
    rwa [Measure.restrict_eq_self_of_ae_mem hU_ae] at hsm
  have hH_int : Integrable H (μ₀.prod piRatio) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hpi] with r (hr : r ∈ Ioo 0 1)
      have h1 : IntegrableOn (fun s ↦ F_d_bck (s * r⁻¹) / (s * r⁻¹) ^ 2) (Ioi 0) :=
        (integrableOn_Ioi_comp_mul_right_iff (f := fun u ↦ F_d_bck u / u ^ 2) 0
          (inv_pos.mpr hr.1)).mpr (by simpa [zero_mul] using hint_g)
      exact (h1.const_mul r⁻¹).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ by
        simp only [H]; field_simp [hr.1.ne'])
    · refine (integrable_const (∫ u in Ioi (0 : ℝ), ‖F_d_bck u / u ^ 2‖)).congr ?_
      filter_upwards [hpi] with r (hr : r ∈ Ioo 0 1)
      have heq : ∫ s in Ioi (0 : ℝ), ‖H (s, r)‖ =
          ∫ s in Ioi (0 : ℝ), r⁻¹ * ‖F_d_bck (s / r) / (s / r) ^ 2‖ :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
          rw [show H (s, r) = r⁻¹ * (F_d_bck (s / r) / (s / r) ^ 2) by
            simp only [H]; field_simp [hr.1.ne'], norm_mul, norm_inv, Real.norm_of_nonneg hr.1.le]
      rw [heq, integral_Ioi_inv_mul_div (fun u ↦ ‖F_d_bck u / u ^ 2‖) hr.1]
  have h_ae_r :
      ∀ᵐ r ∂piRatio, ∫ s in Ioi (0 : ℝ), H (s, r) = ∫ u in Ioi (0 : ℝ), f_d_bck u / u := by
    filter_upwards [hpi] with r (hr : r ∈ Ioo 0 1)
    have heq : ∫ s in Ioi (0 : ℝ), H (s, r) =
        ∫ s in Ioi (0 : ℝ), r⁻¹ * (F_d_bck (s / r) / (s / r) ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        simp only [H]; field_simp [hr.1.ne']
    rw [heq, integral_Ioi_inv_mul_div (fun u ↦ F_d_bck u / u ^ 2) hr.1, heq_g]
  have hswap := integral_integral_swap (f := fun s r ↦ H (s, r)) hH_int
  have hs_eq : ∀ s : ℝ, (∫ r, H (s, r) ∂piRatio) = (∫ r, r * F_d_bck (s / r) ∂piRatio) / s ^ 2 :=
    fun s ↦ by
      simp only [H, div_eq_mul_inv, integral_mul_const]
  refine ⟨hH_int.integral_prod_left.congr (ae_of_all _ hs_eq), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (hs_eq s).symm, hswap,
    integral_congr_ae h_ae_r, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_mul]

/-- The literal `asymDetSizeDensity` expression from the source text integrates to `0` over
`(0, \infty)` instead of `1` for every regular backward division-size density. -/
theorem integral_asymDetSizeDensity_eq_zero {piRatio : Measure ℝ} [IsProbabilityMeasure piRatio]
    {F_d_bck f_d_bck : ℝ → ℝ} {invMeanBck : ℝ}
    (hpi : ∀ᵐ r ∂piRatio, r ∈ Ioo (0 : ℝ) 1)
    (hF : ∀ s : ℝ, 0 < s → F_d_bck s = ∫ u in Ioc 0 s, f_d_bck u)
    (hint_f : IntegrableOn f_d_bck (Ioi 0))
    (hint_inv : IntegrableOn (fun u ↦ f_d_bck u / u) (Ioi 0)) :
    IntegrableOn (asymDetSizeDensity piRatio F_d_bck invMeanBck) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), asymDetSizeDensity piRatio F_d_bck invMeanBck s = 0 := by
  obtain ⟨hint1, heq1⟩ := integral_shifted_cdf_div_sq hpi hF hint_f hint_inv
  obtain ⟨hint2, heq2⟩ := integral_cdf_div_sq_Ioi hF hint_f hint_inv
  have hcongr : EqOn (asymDetSizeDensity piRatio F_d_bck invMeanBck)
      (fun s ↦ (2 / invMeanBck) * ((∫ r, r * F_d_bck (s / r) ∂piRatio) / s ^ 2 -
        F_d_bck s / s ^ 2)) (Ioi 0) := fun s _ ↦ by
    simp only [asymDetSizeDensity_apply]; ring
  refine ⟨((hint1.sub hint2).const_mul (2 / invMeanBck)).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hcongr hs).symm), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_sub hint1 hint2, heq1, heq2, sub_self, mul_zero]

/-- Standing-hypothesis witness for the counterexample: `\pi = \delta_{1/2}` is symmetric around
`1/2` and supported on `(0, 1)`, and `\gamma(2, 1)` is a smooth probability law on `(0, \infty)`
with `\langle 1/s_d \rangle_{\mathrm{bck}} = 1`. -/
theorem dirac_half_gamma_two_one_valid :
    IsProbabilityMeasure (Measure.dirac (1 / 2 : ℝ)) ∧
      Measure.map (fun r ↦ 1 - r) (Measure.dirac (1 / 2 : ℝ)) = Measure.dirac (1 / 2 : ℝ) ∧
      (∀ᵐ r ∂Measure.dirac (1 / 2 : ℝ), r ∈ Ioo (0 : ℝ) 1) ∧
      IsProbabilityMeasure (gammaMeasure 2 1) ∧
      ∫ x, x⁻¹ ∂gammaMeasure 2 1 = (1 : ℝ) := by
  have hp : IsProbabilityMeasure (gammaMeasure 2 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  refine ⟨inferInstance, ?_, ?_, hp, ?_⟩
  · rw [Measure.map_dirac' (by fun_prop : Measurable fun r : ℝ ↦ 1 - r)]; norm_num
  · simp [ae_dirac_eq]; norm_num
  · have h_inv := TauCeti.Probability.integral_inv_pow_gammaMeasure (r := 1) (a := 2)
      zero_lt_one 1 (by norm_num)
    simp only [pow_one, one_mul, Nat.cast_one, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.Gamma_one, Real.Gamma_two, div_one] at h_inv
    exact h_inv

private lemma cdf_gamma_two_one_four_gt : (11 / 16 : ℝ) < cdf (gammaMeasure 2 1) 4 := by
  have h4 : cdf (gammaMeasure 2 1) 4 = 1 - Real.exp (-4) * (1 + 4) := by
    rw [TauCeti.Probability.cdf_gammaMeasure_eq (by norm_num) (by norm_num), one_mul,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      TauCeti.regularizedGamma_natCast (by norm_num) (by norm_num),
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp4 : (16 : ℝ) < Real.exp 4 := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp_neg4 : Real.exp (-4) < 1 / 16 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]; linarith
  rw [h4]; linarith

private lemma gamma_two_one_regular :
    (∀ s : ℝ, 0 < s → cdf (gammaMeasure 2 1) s = ∫ u in Ioc 0 s, gammaPDFReal 2 1 u) ∧
      IntegrableOn (gammaPDFReal 2 1) (Ioi 0) ∧
      IntegrableOn (fun u ↦ gammaPDFReal 2 1 u / u) (Ioi 0) := by
  have hint_all := TauCeti.Probability.integrable_gammaPDFReal (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1)
  have hint_f : IntegrableOn (gammaPDFReal 2 1) (Ioi 0) := hint_all.integrableOn
  have hF : ∀ s : ℝ, 0 < s → cdf (gammaMeasure 2 1) s = ∫ u in Ioc 0 s, gammaPDFReal 2 1 u := by
    intro s hs
    have hneg : ∫ u in Iic (0 : ℝ), gammaPDFReal 2 1 u = 0 := by
      rw [integral_Iic_eq_integral_Iio]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        simp [gammaPDFReal, not_le.mpr hu]
    rw [cdf_gammaMeasure_eq_integral (by norm_num) (by norm_num), ← Iic_union_Ioc_eq_Iic hs.le,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn, hneg, zero_add]
  have hint_m : Integrable (fun x : ℝ ↦ x⁻¹) (gammaMeasure 2 1) := by
    simpa using (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff (a := 2) (r := 1)
      (by norm_num) (by norm_num) 1).mpr (by norm_num)
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi
    (by norm_num) (by norm_num)] at hint_m
  have hint_inv : IntegrableOn (fun u ↦ gammaPDFReal 2 1 u / u) (Ioi 0) :=
    hint_m.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
      simp only [smul_eq_mul, TauCeti.Probability.gammaPDFReal_of_nonneg hu.le, div_eq_mul_inv])
  exact ⟨hF, hint_f, hint_inv⟩

/-- Genuine-carrier counterexample: at `\pi = \delta_{1/2}` and
`F_d^{\mathrm{bck}} = \mathrm{cdf}(\mathrm{Gamma}(2, 1))`, the literal expression
`asymDetSizeDensity` takes a strictly negative value at `s = 4`. -/
theorem asymDetSizeDensity_dirac_half_neg :
    asymDetSizeDensity (Measure.dirac (1 / 2 : ℝ)) (cdf (gammaMeasure 2 1)) 1 4 < 0 := by
  have h8 : cdf (gammaMeasure 2 1) 8 < 1 :=
    TauCeti.Probability.cdf_gammaMeasure_lt_one (by norm_num) (by norm_num) 8
  have h4_gt : (11 / 16 : ℝ) < cdf (gammaMeasure 2 1) 4 := cdf_gamma_two_one_four_gt
  rw [asymDetSizeDensity_apply, integral_dirac, show (4 : ℝ) / (1 / 2 : ℝ) = 8 by norm_num]
  nlinarith

/-- Genuine-carrier counterexample: at `\pi = \delta_{1/2}` and
`F_d^{\mathrm{bck}} = \mathrm{cdf}(\mathrm{Gamma}(2, 1))`, the literal expression
`asymDetSizeDensity` integrates to `0` on `(0, \infty)` rather than `1`. -/
theorem integral_asymDetSizeDensity_dirac_half_eq_zero :
    ∫ s in Ioi (0 : ℝ),
        asymDetSizeDensity (Measure.dirac (1 / 2 : ℝ)) (cdf (gammaMeasure 2 1)) 1 s = 0 := by
  have hpi : ∀ᵐ r ∂Measure.dirac (1 / 2 : ℝ), r ∈ Ioo (0 : ℝ) 1 :=
    dirac_half_gamma_two_one_valid.2.2.1
  obtain ⟨hF, hint_f, hint_inv⟩ := gamma_two_one_regular
  exact (integral_asymDetSizeDensity_eq_zero hpi hF hint_f hint_inv).2

/-- Genuine-carrier counterexample: under the symmetric specialization `\pi = \delta_{1/2}`,
`F_d^{\mathrm{bck}}(s) = F_b(s/2)`, `\mathrm{invMeanBck} = \mathrm{invMean}/2`, the literal
`asymDetSizeDensity` disagrees with `detGeneralSizeDensity`. -/
theorem asymDetSizeDensity_dirac_half_ne_detGeneralSizeDensity :
    asymDetSizeDensity (Measure.dirac (1 / 2 : ℝ))
      (fun u ↦ (fun s ↦ cdf (gammaMeasure 2 1) (2 * s)) (u / 2)) 1 4 ≠
      detGeneralSizeDensity (fun s ↦ cdf (gammaMeasure 2 1) (2 * s)) 2 4 := by
  have hneg : asymDetSizeDensity (Measure.dirac (1 / 2 : ℝ))
      (fun u ↦ (fun s ↦ cdf (gammaMeasure 2 1) (2 * s)) (u / 2)) 1 4 < 0 := by
    simpa [show ∀ u : ℝ, 2 * (u / 2) = u by intro u; ring] using
      asymDetSizeDensity_dirac_half_neg
  have hnn : 0 ≤ detGeneralSizeDensity (fun s ↦ cdf (gammaMeasure 2 1) (2 * s)) 2 4 := by
    have hm : cdf (gammaMeasure 2 1) 4 ≤ cdf (gammaMeasure 2 1) 8 :=
      (monotone_cdf (gammaMeasure 2 1)) (by norm_num)
    simp only [detGeneralSizeDensity_apply]
    norm_num at hm ⊢; positivity
  linarith

/-- For every `\sigma \ne 0`, the literal `asymSizeDensity` expression from Eq. (54) has total
mass `n_{\mathrm{abs}} + \int_0^\infty n(s)\,ds = 0`
instead of `1`. -/
theorem absorbedMassZero_add_integral_asymSizeDensity_eq_zero {σ : ℝ} (hσ : σ ≠ 0)
    {piRatio : Measure ℝ} [IsProbabilityMeasure piRatio] {F_d_bck f_d_bck : ℝ → ℝ}
    {invMeanBck : ℝ} (hpi : ∀ᵐ r ∂piRatio, r ∈ Ioo (0 : ℝ) 1)
    (hF : ∀ s : ℝ, 0 < s → F_d_bck s = ∫ u in Ioc 0 s, f_d_bck u)
    (hint_f : IntegrableOn f_d_bck (Ioi 0))
    (hint_inv : IntegrableOn (fun u ↦ f_d_bck u / u) (Ioi 0)) :
    absorbedMassZero σ (asymDetSizeDensity piRatio F_d_bck invMeanBck) +
      ∫ s in Ioi (0 : ℝ), asymSizeDensity σ piRatio F_d_bck invMeanBck s = 0 := by
  let n₀ := asymDetSizeDensity piRatio F_d_bck invMeanBck
  obtain ⟨hint_n0, hzero_n0⟩ := integral_asymDetSizeDensity_eq_zero hpi hF hint_f hint_inv
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hfub := fubini_expMovingAvg_pow hσ 0 hint_n0
    (hint_n0.congr (Eventually.of_forall fun _ ↦ by simp))
  simp only [pow_zero, one_mul] at hfub
  have h_inner : ∀ s' ∈ Ioi (0 : ℝ),
      ∫ s in Ioc (0 : ℝ) s', Real.exp ((s - s') / σ ^ 2) =
        σ ^ 2 * (1 - Real.exp (-s' / σ ^ 2)) := fun s' (hs' : 0 < s') ↦ by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) s',
        HasDerivAt (fun s ↦ σ ^ 2 * Real.exp ((s - s') / σ ^ 2))
          (Real.exp ((x - s') / σ ^ 2)) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun s ↦ (s - s') / σ ^ 2) (1 / σ ^ 2) x := by
        simpa using ((hasDerivAt_id x).sub_const s').div_const (σ ^ 2)
      refine (hlin.exp.const_mul (σ ^ 2)).congr_deriv ?_; field_simp
    rw [← intervalIntegral.integral_of_le hs'.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
      hderiv ((by fun_prop : Continuous fun s ↦ Real.exp ((s - s') / σ ^ 2)).intervalIntegrable
        0 s'), show (s' - s') / σ ^ 2 = 0 by simp, Real.exp_zero,
      show (0 - s') / σ ^ 2 = -s' / σ ^ 2 by ring]
    ring
  have heq : ∫ s in Ioi (0 : ℝ), asymSizeDensity σ piRatio F_d_bck invMeanBck s =
      ∫ s in Ioi (0 : ℝ), expMovingAvg σ n₀ s :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦
      asymSizeDensity_apply σ piRatio F_d_bck invMeanBck s
  have hcongr : (1 / σ ^ 2) *
        ∫ s' in Ioi (0 : ℝ), n₀ s' * ∫ s in Ioc (0 : ℝ) s', Real.exp ((s - s') / σ ^ 2) =
      ∫ s' in Ioi (0 : ℝ), (n₀ s' - n₀ s' * Real.exp (-s' / σ ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s' hs' ↦ ?_
    rw [h_inner s' hs']; field_simp
  rw [heq, hfub, hcongr, integral_sub hint_n0 (integrableOn_mul_exp_neg_div hint_n0), hzero_n0,
    absorbedMassZero_apply]
  ring

/-- Genuine-carrier counterexample for `\sigma > 0`: at `\pi = \delta_{1/2}` and
`F_d^{\mathrm{bck}} = \mathrm{cdf}(\mathrm{Gamma}(2, 1))`, the literal Eq. (54) expression
`asymSizeDensity` takes a strictly negative value at `s = 4`. -/
theorem asymSizeDensity_dirac_half_neg {σ : ℝ} (hσ : 0 < σ) :
    asymSizeDensity σ (Measure.dirac (1 / 2 : ℝ)) (cdf (gammaMeasure 2 1)) 1 4 < 0 := by
  let n₀ := asymDetSizeDensity (Measure.dirac (1 / 2 : ℝ)) (cdf (gammaMeasure 2 1)) 1
  have hpi : ∀ᵐ r ∂Measure.dirac (1 / 2 : ℝ), r ∈ Ioo (0 : ℝ) 1 :=
    dirac_half_gamma_two_one_valid.2.2.1
  obtain ⟨hF, hint_f, hint_inv⟩ := gamma_two_one_regular
  obtain ⟨hint_n0, -⟩ := integral_asymDetSizeDensity_eq_zero hpi hF hint_f hint_inv
  have hint_g : IntegrableOn (fun s' ↦ n₀ s' * Real.exp ((4 - s') / σ ^ 2)) (Ioi 4) := by
    have hmul : IntegrableOn (fun s' ↦ Real.exp (4 / σ ^ 2) * (n₀ s' * Real.exp (-s' / σ ^ 2)))
        (Ioi 4) := ((integrableOn_mul_exp_neg_div (σ := σ) hint_n0).mono_set
          (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 4))).const_mul (Real.exp (4 / σ ^ 2))
    refine hmul.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s' _ ↦ ?_)
    dsimp only
    rw [show (4 - s') / σ ^ 2 = 4 / σ ^ 2 + -s' / σ ^ 2 by ring, Real.exp_add]; ring
  have h4_gt : (11 / 16 : ℝ) < cdf (gammaMeasure 2 1) 4 := cdf_gamma_two_one_four_gt
  have hn₀_neg : ∀ s' ∈ Ioi (4 : ℝ), n₀ s' < -(3 / 8 : ℝ) / s' ^ 2 := fun s' hs' ↦ by
    have hs4 : cdf (gammaMeasure 2 1) 4 ≤ cdf (gammaMeasure 2 1) s' :=
      (monotone_cdf (gammaMeasure 2 1)) hs'.le
    have hs2 : cdf (gammaMeasure 2 1) (2 * s') < 1 :=
      TauCeti.Probability.cdf_gammaMeasure_lt_one (by norm_num) (by norm_num) (2 * s')
    have hs_pos : 0 < s' := lt_trans (by norm_num) hs'
    simp only [n₀, asymDetSizeDensity_apply, integral_dirac,
      show s' / (1 / 2 : ℝ) = 2 * s' by ring]
    have hnum : (2 / 1 : ℝ) * ((1 / 2 : ℝ) * cdf (gammaMeasure 2 1) (2 * s') -
        cdf (gammaMeasure 2 1) s') < -(3 / 8 : ℝ) := by linarith
    exact div_lt_div_of_pos_right hnum (sq_pos_of_pos hs_pos)
  let c : ℝ := -(3 / 8 : ℝ) / 64 * Real.exp (-4 / σ ^ 2)
  have hc_neg : c < 0 := by
    have hexp : 0 < Real.exp (-4 / σ ^ 2) := Real.exp_pos _
    dsimp [c]; linarith
  have hbound : ∀ s' ∈ Ioi (4 : ℝ),
      n₀ s' * Real.exp ((4 - s') / σ ^ 2) ≤ (Ioc (4 : ℝ) 8).indicator (fun _ ↦ c) s' := by
    intro s' (hs' : 4 < s')
    have hn_le0 : n₀ s' ≤ 0 := (hn₀_neg s' hs').le.trans (div_nonpos_of_nonpos_of_nonneg
      (by norm_num) (sq_nonneg s'))
    by_cases hmem : s' ∈ Ioc (4 : ℝ) 8
    · rw [Set.indicator_of_mem hmem]
      have hs_sq_le : s' ^ 2 ≤ 64 := by nlinarith [hmem.1, hmem.2]
      have hinv_ge : (64 : ℝ)⁻¹ ≤ (s' ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos (lt_trans (by norm_num) hs')) hs_sq_le
      have hn_le : n₀ s' ≤ -(3 / 8 : ℝ) / 64 := by
        have h1 := (hn₀_neg s' hs').le
        rw [div_eq_mul_inv, div_eq_mul_inv] at h1 ⊢
        nlinarith
      have hexp_le : Real.exp (-4 / σ ^ 2) ≤ Real.exp ((4 - s') / σ ^ 2) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hmem.2]) (sq_nonneg σ))
      dsimp [c]
      nlinarith [Real.exp_pos (-4 / σ ^ 2)]
    · rw [Set.indicator_of_notMem hmem]
      exact mul_nonpos_of_nonpos_of_nonneg hn_le0 (Real.exp_nonneg _)
  have hint_ind : IntegrableOn ((Ioc (4 : ℝ) 8).indicator (fun _ ↦ c)) (Ioi 4) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (C := c) (hs := by simp))).integrableOn
  have hint_mono := setIntegral_mono_on hint_g hint_ind measurableSet_Ioi hbound
  have hval_ind : ∫ s' in Ioi (4 : ℝ), (Ioc (4 : ℝ) 8).indicator (fun _ ↦ c) s' = 4 * c := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num : (4 : ℝ) ≤ 8)]
    ring
  rw [hval_ind] at hint_mono
  rw [asymSizeDensity_apply, expMovingAvg_apply]
  have hint_neg : ∫ s' in Ioi (4 : ℝ), n₀ s' * Real.exp ((4 - s') / σ ^ 2) < 0 := by linarith
  exact mul_neg_of_pos_of_neg (by positivity) hint_neg

/-! ### Sharp Repaired Section 5 Asymmetric Size Densities -/

/-- Repaired deterministic (`\sigma = 0`) cell-size distribution under asymmetric partitioning:
`n_0(s) = \frac{1}{\langle 1/s_d \rangle_{\mathrm{bck}}} \frac{2 \langle r F_d^{\mathrm{bck}}
(s/r) \rangle_\pi - F_d^{\mathrm{bck}}(s)}{s^2}`. -/
noncomputable def asymDetSizeDensityRepaired (piRatio : Measure ℝ) (F_d_bck : ℝ → ℝ)
    (invMeanBck s : ℝ) : ℝ :=
  (1 / invMeanBck) * (2 * (∫ r, r * F_d_bck (s / r) ∂piRatio) - F_d_bck s) / s ^ 2

@[simp]
lemma asymDetSizeDensityRepaired_apply (piRatio : Measure ℝ) (F_d_bck : ℝ → ℝ)
    (invMeanBck s : ℝ) :
    asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck s =
      (1 / invMeanBck) * (2 * (∫ r, r * F_d_bck (s / r) ∂piRatio) - F_d_bck s) / s ^ 2 := by
  unfold asymDetSizeDensityRepaired; rfl

lemma asymDetSizeDensityRepaired_def :
    asymDetSizeDensityRepaired = fun piRatio F_d_bck invMeanBck s ↦
      (1 / invMeanBck) * (2 * (∫ r, r * F_d_bck (s / r) ∂piRatio) - F_d_bck s) / s ^ 2 := by
  funext piRatio F_d_bck invMeanBck s
  exact asymDetSizeDensityRepaired_apply piRatio F_d_bck invMeanBck s

/-- Repaired steady-state cell-size distribution for `\sigma > 0` under asymmetric partitioning.
-/
noncomputable def asymSizeDensityRepaired (σ : ℝ) (piRatio : Measure ℝ) (F_d_bck : ℝ → ℝ)
    (invMeanBck s : ℝ) : ℝ :=
  expMovingAvg σ (asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck) s

@[simp]
lemma asymSizeDensityRepaired_apply (σ : ℝ) (piRatio : Measure ℝ) (F_d_bck : ℝ → ℝ)
    (invMeanBck s : ℝ) :
    asymSizeDensityRepaired σ piRatio F_d_bck invMeanBck s =
      expMovingAvg σ (asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck) s := by
  unfold asymSizeDensityRepaired; rfl

lemma asymSizeDensityRepaired_def :
    asymSizeDensityRepaired = fun σ piRatio F_d_bck invMeanBck s ↦
      expMovingAvg σ (asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck) s := by
  funext σ piRatio F_d_bck invMeanBck s
  exact asymSizeDensityRepaired_apply σ piRatio F_d_bck invMeanBck s

/-- Nonnegativity of `asymDetSizeDensityRepaired` on `(0, \infty)` for any division-ratio
probability measure supported on `(0, 1)` with mean `1/2`, monotone `F_d^{\mathrm{bck}}`, and
positive `invMeanBck`. -/
theorem asymDetSizeDensityRepaired_nonneg {piRatio : Measure ℝ} [IsProbabilityMeasure piRatio]
    {F_d_bck : ℝ → ℝ} {invMeanBck s : ℝ} (hinv : 0 < invMeanBck) (hs : 0 < s)
    (hpi : ∀ᵐ r ∂piRatio, r ∈ Ioo (0 : ℝ) 1) (hpi_mean : ∫ r, r ∂piRatio = 1 / 2)
    (hF_mono : MonotoneOn F_d_bck (Ioi 0))
    (hint : Integrable (fun r ↦ r * F_d_bck (s / r)) piRatio) :
    0 ≤ asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck s := by
  have hint_id : Integrable (fun r : ℝ ↦ r) piRatio := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [hpi] with r hr
    rw [Real.norm_of_nonneg hr.1.le]; exact hr.2.le
  have hle : ∫ r, r * F_d_bck s ∂piRatio ≤ ∫ r, r * F_d_bck (s / r) ∂piRatio := by
    refine integral_mono_ae (hint_id.mul_const _) hint ?_
    filter_upwards [hpi] with r hr
    have hlt : s < s / r := lt_div_iff₀ hr.1 |>.mpr (by nlinarith [hr.2])
    exact mul_le_mul_of_nonneg_left (hF_mono hs (div_pos hs hr.1) hlt.le) hr.1.le
  rw [integral_mul_const, hpi_mean] at hle
  simp only [asymDetSizeDensityRepaired_apply]
  have hdiff : 0 ≤ 2 * (∫ r, r * F_d_bck (s / r) ∂piRatio) - F_d_bck s := by linarith
  positivity

/-- Exact recovery of `detGeneralSizeDensity` by `asymDetSizeDensityRepaired` at symmetric
division `\pi = \delta_{1/2}`, `F_d^{\mathrm{bck}}(s) = F_b(s/2)`, and
`\mathrm{invMeanBck} = \mathrm{invMean}/2`. -/
theorem asymDetSizeDensityRepaired_dirac_half (F_b : ℝ → ℝ) (invMean s : ℝ) :
    asymDetSizeDensityRepaired (Measure.dirac (1 / 2 : ℝ)) (fun u ↦ F_b (u / 2))
      (invMean / 2) s = detGeneralSizeDensity F_b invMean s := by
  simp only [asymDetSizeDensityRepaired_apply, detGeneralSizeDensity_apply, integral_dirac,
    show s / (1 / 2 : ℝ) / 2 = s by ring]
  by_cases hs : s = 0
  · simp [hs]
  by_cases hinv : invMean = 0
  · simp [hinv]
  field_simp

/-- Exact recovery of the smoothed symmetric cell-size density by `asymSizeDensityRepaired` at
`\pi = \delta_{1/2}`, `F_d^{\mathrm{bck}}(s) = F_b(s/2)`, and
`\mathrm{invMeanBck} = \mathrm{invMean}/2`. -/
theorem asymSizeDensityRepaired_dirac_half (σ : ℝ) (F_b : ℝ → ℝ) (invMean s : ℝ) :
    asymSizeDensityRepaired σ (Measure.dirac (1 / 2 : ℝ)) (fun u ↦ F_b (u / 2))
      (invMean / 2) s = expMovingAvg σ (detGeneralSizeDensity F_b invMean) s := by
  simp only [asymSizeDensityRepaired_apply]; congr 1; ext x
  exact asymDetSizeDensityRepaired_dirac_half F_b invMean x

private lemma hasDerivAt_integral_asym_cdf {piRatio : Measure ℝ} [IsProbabilityMeasure piRatio]
    {F_d_bck f_d_bck : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hpi : ∀ᵐ r ∂piRatio, r ∈ Ioo (0 : ℝ) 1)
    (hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F_d_bck (f_d_bck u) u)
    (hf_cont : ContinuousOn f_d_bck (Ioi 0))
    (hF_int : Integrable (fun r ↦ r * F_d_bck (s / r)) piRatio)
    (hf_bd : ∃ M : ℝ, ∀ u ∈ Ioi (s / 2), ‖f_d_bck u‖ ≤ M) :
    HasDerivAt (fun x ↦ ∫ r, r * F_d_bck (x / r) ∂piRatio) (∫ r, f_d_bck (s / r) ∂piRatio) s := by
  obtain ⟨M, hM⟩ := hf_bd
  have hF_cont : ContinuousOn F_d_bck (Ioi 0) := fun u hu ↦
    (hd u hu).continuousAt.continuousWithinAt
  have h_ae_meas : ∀ (x : ℝ), 0 < x →
      AEStronglyMeasurable (fun r ↦ r * F_d_bck (x / r)) piRatio := fun x hx ↦ by
    have hc : ContinuousOn (fun r ↦ r * F_d_bck (x / r)) (Ioo 0 1) :=
      continuousOn_id.mul (hF_cont.comp (continuousOn_const.div continuousOn_id
        (fun r hr ↦ hr.1.ne')) (fun r hr ↦ div_pos hx hr.1))
    have hsm : AEStronglyMeasurable (fun r ↦ r * F_d_bck (x / r)) (piRatio.restrict (Ioo 0 1)) :=
      hc.aestronglyMeasurable measurableSet_Ioo
    rwa [Measure.restrict_eq_self_of_ae_mem hpi] at hsm
  have hF_meas : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable (fun r ↦ r * F_d_bck (x / r)) piRatio := by
    filter_upwards [Ioi_mem_nhds hs] with x hx; exact h_ae_meas x hx
  have hF'_meas : AEStronglyMeasurable (fun r ↦ f_d_bck (s / r)) piRatio := by
    have hc : ContinuousOn (fun r ↦ f_d_bck (s / r)) (Ioo 0 1) :=
      hf_cont.comp (continuousOn_const.div continuousOn_id (fun r hr ↦ hr.1.ne'))
        (fun r hr ↦ div_pos hs hr.1)
    have hsm : AEStronglyMeasurable (fun r ↦ f_d_bck (s / r)) (piRatio.restrict (Ioo 0 1)) :=
      hc.aestronglyMeasurable measurableSet_Ioo
    rwa [Measure.restrict_eq_self_of_ae_mem hpi] at hsm
  have h_bound : ∀ᵐ r ∂piRatio, ∀ x ∈ Ioo (s / 2) (3 * s / 2), ‖f_d_bck (x / r)‖ ≤ M := by
    filter_upwards [hpi] with r hr x hx
    exact hM (x / r) (lt_div_iff₀ hr.1 |>.mpr (by nlinarith [hx.1, hr.2]))
  have h_diff : ∀ᵐ r ∂piRatio, ∀ x ∈ Ioo (s / 2) (3 * s / 2),
      HasDerivAt (fun t ↦ r * F_d_bck (t / r)) (f_d_bck (x / r)) x := by
    filter_upwards [hpi] with r hr x hx
    have hx_pos : 0 < x := lt_trans (half_pos hs) hx.1
    have hlin : HasDerivAt (fun t : ℝ ↦ t / r) (1 / r) x := by
      simpa using (hasDerivAt_id x).div_const r
    refine (((hd (x / r) (div_pos hx_pos hr.1)).comp x hlin).const_mul r).congr_deriv ?_
    field_simp [hr.1.ne']
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith)) hF_meas hF_int hF'_meas h_bound
    (integrable_const M) h_diff).2

/-- Deterministic transport ODE `(-s \partial_s - 2) n_0(s) = \alpha(s) - \beta(s)` for the
repaired density `asymDetSizeDensityRepaired`. -/
theorem transportDiffOp_asymDetSizeDensityRepaired {piRatio : Measure ℝ}
    [IsProbabilityMeasure piRatio] {F_d_bck f_d_bck : ℝ → ℝ} {invMeanBck s : ℝ}
    (hinv : invMeanBck ≠ 0) (hs : 0 < s) (hpi : ∀ᵐ r ∂piRatio, r ∈ Ioo (0 : ℝ) 1)
    (hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F_d_bck (f_d_bck u) u)
    (hf_cont : ContinuousOn f_d_bck (Ioi 0))
    (hF_int : Integrable (fun r ↦ r * F_d_bck (s / r)) piRatio)
    (hf_bd : ∃ M : ℝ, ∀ u ∈ Ioi (s / 2), ‖f_d_bck u‖ ≤ M) :
    transportDiffOp (asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck) s =
      asymDivRate f_d_bck invMeanBck s -
        asymBirthRate (asymDivRate f_d_bck invMeanBck) piRatio s := by
  have hdI := hasDerivAt_integral_asym_cdf hs hpi hd hf_cont hF_int hf_bd
  have hd_quot : HasDerivAt (asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck)
      (((1 / invMeanBck) * (2 * (∫ r, f_d_bck (s / r) ∂piRatio) - f_d_bck s) * s ^ 2 -
        (1 / invMeanBck) * (2 * (∫ r, r * F_d_bck (s / r) ∂piRatio) - F_d_bck s) * (2 * s)) /
        (s ^ 2) ^ 2) s := by
    have hd_num := ((hdI.const_mul 2).sub (hd s hs)).const_mul (1 / invMeanBck)
    have hd_sq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    exact (hd_num.div hd_sq (pow_ne_zero 2 hs.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ asymDetSizeDensityRepaired_apply piRatio F_d_bck invMeanBck x)
  have hpi_pos : ∀ᵐ r ∂piRatio, 0 < r := hpi.mono fun _ hr ↦ hr.1
  rw [transportDiffOp_apply, asymDetSizeDensityRepaired_apply, hd_quot.deriv, asymDivRate_apply,
    asymBirthRate_asymDivRate_eq f_d_bck hinv hs.ne' hpi_pos]
  field_simp [hs.ne', hinv]; ring

/-- Steady-state Fokker-Planck PDE `fokkerPlanckSizeOp \sigma n s = \alpha(s) - \beta(s)` for
the repaired asymmetric cell-size distribution `asymSizeDensityRepaired`. -/
theorem fokkerPlanckSizeOp_asymSizeDensityRepaired {σ : ℝ} (hσ : σ ≠ 0)
    {piRatio : Measure ℝ} [IsProbabilityMeasure piRatio]
    {F_d_bck f_d_bck : ℝ → ℝ} {invMeanBck s : ℝ} (hinv : invMeanBck ≠ 0) (hs : 0 < s)
    (hpi : ∀ᵐ r ∂piRatio, r ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn (asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck) (Ioi 0))
    (hint : IntegrableOn (fun s' ↦
      asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck s' * Real.exp (-s' / σ ^ 2)) (Ioi 0))
    (hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F_d_bck (f_d_bck u) u)
    (hf_cont : ContinuousOn f_d_bck (Ioi 0))
    (hF_int : Integrable (fun r ↦ r * F_d_bck (s / r)) piRatio)
    (hf_bd : ∃ M : ℝ, ∀ u ∈ Ioi (s / 2), ‖f_d_bck u‖ ≤ M) :
    fokkerPlanckSizeOp σ (asymSizeDensityRepaired σ piRatio F_d_bck invMeanBck) s =
      asymDivRate f_d_bck invMeanBck s -
        asymBirthRate (asymDivRate f_d_bck invMeanBck) piRatio s := by
  have hdI := hasDerivAt_integral_asym_cdf hs hpi hd hf_cont hF_int hf_bd
  have hdiff : DifferentiableAt ℝ (asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck) s := by
    have hd_num := (((hdI.const_mul 2).sub (hd s hs)).const_mul (1 / invMeanBck)).differentiableAt
    exact (hd_num.div (differentiableAt_id.pow 2) (pow_ne_zero 2 hs.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ asymDetSizeDensityRepaired_apply piRatio F_d_bck invMeanBck x)
  have heq : asymSizeDensityRepaired σ piRatio F_d_bck invMeanBck =
      expMovingAvg σ (asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck) := by
    ext x; exact asymSizeDensityRepaired_apply σ piRatio F_d_bck invMeanBck x
  rw [heq, fokkerPlanckSizeOp_expMovingAvg_eq_transportDiffOp hσ hs hcont hint hdiff,
    transportDiffOp_asymDetSizeDensityRepaired hinv hs hpi hd hf_cont hF_int hf_bd]

/-- Normalization `\int_0^\infty n_0^{\mathrm{rep}}(s)\,ds = 1` for `asymDetSizeDensityRepaired`
whenever `F_d^{\mathrm{bck}}(s) = \int_0^s f_d^{\mathrm{bck}}(u)\,du` and
`\int_0^\infty f_d^{\mathrm{bck}}(u)/u\,du = \mathrm{invMeanBck} \ne 0`. -/
theorem integral_asymDetSizeDensityRepaired_Ioi {piRatio : Measure ℝ}
    [IsProbabilityMeasure piRatio] {F_d_bck f_d_bck : ℝ → ℝ} {invMeanBck : ℝ}
    (hinv : invMeanBck ≠ 0) (hpi : ∀ᵐ r ∂piRatio, r ∈ Ioo (0 : ℝ) 1)
    (hF : ∀ s : ℝ, 0 < s → F_d_bck s = ∫ u in Ioc 0 s, f_d_bck u)
    (hint_f : IntegrableOn f_d_bck (Ioi 0))
    (hint_inv : IntegrableOn (fun u ↦ f_d_bck u / u) (Ioi 0))
    (hmom_inv : ∫ u in Ioi (0 : ℝ), f_d_bck u / u = invMeanBck) :
    IntegrableOn (asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck s = 1 := by
  obtain ⟨hint1, heq1⟩ := integral_shifted_cdf_div_sq hpi hF hint_f hint_inv
  obtain ⟨hint2, heq2⟩ := integral_cdf_div_sq_Ioi hF hint_f hint_inv
  have hcongr : EqOn (asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck)
      (fun s ↦ (1 / invMeanBck) * (2 * ((∫ r, r * F_d_bck (s / r) ∂piRatio) / s ^ 2) -
        F_d_bck s / s ^ 2)) (Ioi 0) := fun s _ ↦ by
    simp only [asymDetSizeDensityRepaired_apply]; ring
  refine ⟨(((hint1.const_mul 2).sub hint2).const_mul (1 / invMeanBck)).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hcongr hs).symm), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_sub (hint1.const_mul 2) hint2, integral_const_mul, heq1, heq2, hmom_inv]
  field_simp; ring

/-- Total probability normalization `n_{\mathrm{abs}} + \int_0^\infty n^{\mathrm{rep}}(s)\,ds =
1` for the repaired asymmetric cell-size distribution `asymSizeDensityRepaired`. -/
theorem absorbedMassZero_add_integral_asymSizeDensityRepaired {σ : ℝ} (hσ : σ ≠ 0)
    {piRatio : Measure ℝ} [IsProbabilityMeasure piRatio] {F_d_bck f_d_bck : ℝ → ℝ}
    {invMeanBck : ℝ} (hinv : invMeanBck ≠ 0) (hpi : ∀ᵐ r ∂piRatio, r ∈ Ioo (0 : ℝ) 1)
    (hF : ∀ s : ℝ, 0 < s → F_d_bck s = ∫ u in Ioc 0 s, f_d_bck u)
    (hint_f : IntegrableOn f_d_bck (Ioi 0))
    (hint_inv : IntegrableOn (fun u ↦ f_d_bck u / u) (Ioi 0))
    (hmom_inv : ∫ u in Ioi (0 : ℝ), f_d_bck u / u = invMeanBck) :
    absorbedMassZero σ (asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck) +
      ∫ s in Ioi (0 : ℝ), asymSizeDensityRepaired σ piRatio F_d_bck invMeanBck s = 1 := by
  obtain ⟨hint_rep, hnorm_rep⟩ :=
    integral_asymDetSizeDensityRepaired_Ioi hinv hpi hF hint_f hint_inv hmom_inv
  have heq : ∫ s in Ioi (0 : ℝ), asymSizeDensityRepaired σ piRatio F_d_bck invMeanBck s =
      ∫ s in Ioi (0 : ℝ),
        expMovingAvg σ (asymDetSizeDensityRepaired piRatio F_d_bck invMeanBck) s :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦
      asymSizeDensityRepaired_apply σ piRatio F_d_bck invMeanBck s
  rw [heq]
  exact absorbedMassZero_add_integral_expMovingAvg hσ hint_rep hnorm_rep

end

end Papers.arxiv_2512_05190
