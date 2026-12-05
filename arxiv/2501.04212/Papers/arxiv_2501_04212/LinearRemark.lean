module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.LinearInterface

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Model Growth Functional, `(dandiao2)`, and `(4.31)` Convergence (Remark 4.4)

Formalizes the linear-model growth functional `F(R, λ)` (`(4.27)`/`(4.30)`), its closed-form
evaluation `linearGrowthF_eq_expr`, unique stationary radius `R_{s,λ}` (`linearStationaryRadius`),
the derivative monotonicity `(dandiao2)` (`dR_{s,λ}/dλ = -∂_λ F / ∂_R F < 0`), the convergence
`(4.31)` to the necrotic limit as `λ → 0⁺`, and a concrete non-vacuous witness on `(fhg)` for
`arXiv:2501.04212v1`.

## Source correspondence

- `main.tex`, Section 4 (`\begin{rem}`, lines 1969–2020; equations
  `\label{fhg}`, `(4.27)`, `(4.30)`, `(4.31)`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Linear Growth Functional `(4.27)` and `(4.30)` -/

/-- Closed-form algebraic expression matching `linearGrowthF` for `0 < ρ ≤ R`, `0 ≤ λ`. -/
noncomputable def linearGrowthFExpr (μ σHat σTilde ν ρ R lam : ℝ) : ℝ :=
  (1 / R ^ 3) * (μ * (σHat * (cothMul (Real.sqrt lam * ρ) *
    (R * Real.cosh (R - ρ) - Real.sinh (R - ρ) - ρ) +
    ρ * (R * Real.sinh (R - ρ) - Real.cosh (R - ρ) + 1)) -
    (σTilde / 3) * (R ^ 3 - ρ ^ 3)) - (ν / 3) * ρ ^ 3)

theorem linearGrowthFExpr_def (μ σHat σTilde ν ρ R lam : ℝ) :
    linearGrowthFExpr μ σHat σTilde ν ρ R lam =
      (1 / R ^ 3) * (μ * (σHat * (cothMul (Real.sqrt lam * ρ) *
        (R * Real.cosh (R - ρ) - Real.sinh (R - ρ) - ρ) +
        ρ * (R * Real.sinh (R - ρ) - Real.cosh (R - ρ) + 1)) -
        (σTilde / 3) * (R ^ 3 - ρ ^ 3)) - (ν / 3) * ρ ^ 3) := by rfl

/-- Linear growth functional `F(R, λ)` from `(4.27)` (`0 < λ ≤ 1`) and `(4.30)` (`λ = 0`). -/
noncomputable def linearGrowthF (μ σHat σTilde σBar ν R lam : ℝ) : ℝ :=
  let ρ := linearCoreRadius σHat σBar R lam
  (1 / R ^ 3) * ((∫ r in ρ..R, μ * (linearShellExplicit σHat ρ lam r - σTilde) * r ^ 2) -
    (ν / 3) * ρ ^ 3)

theorem linearGrowthF_def (μ σHat σTilde σBar ν R lam : ℝ) :
    linearGrowthF μ σHat σTilde σBar ν R lam =
      let ρ := linearCoreRadius σHat σBar R lam
      (1 / R ^ 3) * ((∫ r in ρ..R, μ * (linearShellExplicit σHat ρ lam r - σTilde) * r ^ 2) -
        (ν / 3) * ρ ^ 3) := by rfl

/-- Joint continuity of `linearGrowthFExpr` away from `R = 0`. -/
private lemma continuousOn_linearGrowthFExpr (μ σHat σTilde ν : ℝ) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ linearGrowthFExpr μ σHat σTilde ν q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | q.2.1 ≠ 0} := by
  have hfn : (fun q : ℝ × ℝ × ℝ ↦ linearGrowthFExpr μ σHat σTilde ν q.1 q.2.1 q.2.2) =
      fun q : ℝ × ℝ × ℝ ↦
        (1 / q.2.1 ^ 3) * (μ * (σHat * (cothMul (Real.sqrt q.2.2 * q.1) *
          (q.2.1 * Real.cosh (q.2.1 - q.1) - Real.sinh (q.2.1 - q.1) - q.1) +
          q.1 * (q.2.1 * Real.sinh (q.2.1 - q.1) - Real.cosh (q.2.1 - q.1) + 1)) -
          (σTilde / 3) * (q.2.1 ^ 3 - q.1 ^ 3)) - (ν / 3) * q.1 ^ 3) := by
    ext q; rw [linearGrowthFExpr_def]
  rw [hfn]
  have h1 : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.1) := continuous_fst
  have h2 : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := continuous_fst.comp continuous_snd
  have h3 : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := continuous_snd.comp continuous_snd
  have hcoth : Continuous (fun q : ℝ × ℝ × ℝ ↦ cothMul (Real.sqrt q.2.2 * q.1)) :=
    continuous_cothMul.comp ((Real.continuous_sqrt.comp h3).mul h1)
  have hsh : Continuous (fun q : ℝ × ℝ × ℝ ↦ Real.sinh (q.2.1 - q.1)) :=
    Real.continuous_sinh.comp (h2.sub h1)
  have hch : Continuous (fun q : ℝ × ℝ × ℝ ↦ Real.cosh (q.2.1 - q.1)) :=
    Real.continuous_cosh.comp (h2.sub h1)
  have hinv : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ (1 : ℝ) / q.2.1 ^ 3)
      {q : ℝ × ℝ × ℝ | q.2.1 ≠ 0} :=
    continuousOn_const.div (h2.pow 3).continuousOn fun q hq ↦ pow_ne_zero 3 hq
  have hnum : Continuous (fun q : ℝ × ℝ × ℝ ↦
      μ * (σHat * (cothMul (Real.sqrt q.2.2 * q.1) *
        (q.2.1 * Real.cosh (q.2.1 - q.1) - Real.sinh (q.2.1 - q.1) - q.1) +
        q.1 * (q.2.1 * Real.sinh (q.2.1 - q.1) - Real.cosh (q.2.1 - q.1) + 1)) -
        (σTilde / 3) * (q.2.1 ^ 3 - q.1 ^ 3)) - (ν / 3) * q.1 ^ 3) :=
    ((continuous_const.mul ((continuous_const.mul ((hcoth.mul
      (((h2.mul hch).sub hsh).sub h1)).add
      (h1.mul (((h2.mul hsh).sub hch).add continuous_const)))).sub
      (continuous_const.mul ((h2.pow 3).sub (h1.pow 3))))).sub
      (continuous_const.mul (h1.pow 3)))
  exact hinv.mul hnum.continuousOn

/-- Exact algebraic closed form of `linearGrowthF` for `R > R_c` and `0 ≤ λ ≤ 1`. -/
theorem linearGrowthF_eq_expr {μ σHat σTilde σBar ν R lam : ℝ}
    (hHat : 0 < σHat) (hHatBar : σHat < σBar)
    (hR : criticalRadius (linearConsumption 1 0) 0 σHat σBar < R)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    linearGrowthF μ σHat σTilde σBar ν R lam =
      linearGrowthFExpr μ σHat σTilde ν (linearCoreRadius σHat σBar R lam) R lam := by
  set ρ := linearCoreRadius σHat σBar R lam
  set A := cothMul (Real.sqrt lam * ρ)
  obtain ⟨hρ_pos, hρ_lt, _, _⟩ := linearInterfaceL_eq_zero_iff hHat hHatBar hR hlam0 hlam1
  have hcongr : ∫ r in ρ..R, μ * (linearShellExplicit σHat ρ lam r - σTilde) * r ^ 2 =
      ∫ r in ρ..R, (μ * σHat * (A * (r * Real.sinh (r - ρ)) + ρ * (r * Real.cosh (r - ρ))) -
        μ * σTilde * r ^ 2) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hρ_lt.le] at hr
    have hr_pos : 0 < r := hρ_pos.trans_le hr.1
    rw [linearShellExplicit_def]
    field_simp [hr_pos.ne']
    ring
  let G : ℝ → ℝ := fun r ↦ μ * σHat * (A * (r * Real.cosh (r - ρ) - Real.sinh (r - ρ)) +
    ρ * (r * Real.sinh (r - ρ) - Real.cosh (r - ρ))) - μ * σTilde * (r ^ 3 / 3)
  have hderiv : ∀ r ∈ uIcc ρ R, HasDerivAt G
      (μ * σHat * (A * (r * Real.sinh (r - ρ)) + ρ * (r * Real.cosh (r - ρ))) -
        μ * σTilde * r ^ 2) r := fun r _ ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - ρ) 1 r := (hasDerivAt_id' r).sub_const ρ
    have hc : HasDerivAt (fun t ↦ Real.cosh (t - ρ)) (Real.sinh (r - ρ)) r :=
      hsub.cosh.congr_deriv (mul_one _)
    have hs : HasDerivAt (fun t ↦ Real.sinh (t - ρ)) (Real.cosh (r - ρ)) r :=
      hsub.sinh.congr_deriv (mul_one _)
    have h1 : HasDerivAt (fun t ↦ t * Real.cosh (t - ρ) - Real.sinh (t - ρ))
        (r * Real.sinh (r - ρ)) r :=
      (((hasDerivAt_id' r).fun_mul hc).fun_sub hs).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ t * Real.sinh (t - ρ) - Real.cosh (t - ρ))
        (r * Real.cosh (r - ρ)) r :=
      (((hasDerivAt_id' r).fun_mul hs).fun_sub hc).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (r ^ 2) r :=
      ((hasDerivAt_pow 3 r).div_const 3).congr_deriv (by simp)
    exact (((h1.const_mul A).fun_add (h2.const_mul ρ)).const_mul (μ * σHat)).fun_sub
      (h3.const_mul (μ * σTilde))
  have hcont : Continuous (fun r : ℝ ↦
      μ * σHat * (A * (r * Real.sinh (r - ρ)) + ρ * (r * Real.cosh (r - ρ))) -
        μ * σTilde * r ^ 2) := by fun_prop
  rw [linearGrowthF_def]
  dsimp only
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable ρ R)]
  dsimp [G]
  rw [linearGrowthFExpr_def]
  simp only [sub_self, Real.cosh_zero, Real.sinh_zero]
  change (1 / R ^ 3) * (μ * σHat * (A * (R * Real.cosh (R - ρ) - Real.sinh (R - ρ)) +
      ρ * (R * Real.sinh (R - ρ) - Real.cosh (R - ρ))) - μ * σTilde * (R ^ 3 / 3) -
      (μ * σHat * (A * (ρ * 1 - 0) + ρ * (ρ * 0 - 1)) - μ * σTilde * (ρ ^ 3 / 3)) -
      ν / 3 * ρ ^ 3) =
    (1 / R ^ 3) * (μ * (σHat * (A * (R * Real.cosh (R - ρ) - Real.sinh (R - ρ) - ρ) +
      ρ * (R * Real.sinh (R - ρ) - Real.cosh (R - ρ) + 1)) -
      σTilde / 3 * (R ^ 3 - ρ ^ 3)) - ν / 3 * ρ ^ 3)
  ring

/-- Identification of `linearGrowthF` with `twoLayerGrowthFunc` (`0 < λ ≤ 1`) and
`auxGrowthFunc ... 0` (`λ = 0`). -/
theorem linearGrowthF_eq_twoLayer_or_aux {μ σHat σTilde σBar ν R lam : ℝ}
    (hHat : 0 < σHat) (hHatBar : σHat < σBar)
    (hR : criticalRadius (linearConsumption 1 0) 0 σHat σBar < R)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (0 < lam → linearGrowthF μ σHat σTilde σBar ν R lam =
      twoLayerGrowthFunc (linearConsumption 1 0) (linearConsumption lam 0)
        (linearProliferation μ σTilde) 0 σHat σBar ν R) ∧
    (lam = 0 → linearGrowthF μ σHat σTilde σBar ν R 0 =
      auxGrowthFunc (linearConsumption 1 0) (linearProliferation μ σTilde) 0 σHat σBar ν R 0) := by
  refine ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩
  · have hA1 := conditionA1_linear hl hlam1 hHat.le
    set ρ := twoLayerCoreRadius (linearConsumption 1 0) (linearConsumption lam 0) 0 σHat σBar R
    have hρ_pos := twoLayerCoreRadius_pos_of_gt hA1 hHat hHatBar hR
    have hρ_lt := twoLayerCoreRadius_lt_self hA1 hHat hHatBar hR.le
    rw [linearGrowthF_def, linearCoreRadius_of_pos hl, twoLayerGrowthFunc_def]
    dsimp only
    congr 1; congr 1
    rw [intervalIntegral.integral_of_le hρ_lt.le, intervalIntegral.integral_of_le hρ_lt.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [twoLayerProfile_of_gt (linearConsumption 1 0) (linearConsumption lam 0) 0 σHat hr.1,
      (linear_shellProfile_eq hHat hρ_pos hl.le hlam1 hr.1.le).1 hl, linearProliferation_apply]
  · subst hl
    have hf1 := IsConsumptionRate.linear one_pos (σ₀ := 0)
    set ρ := auxCoreRadius (linearConsumption 1 0) 0 σHat σBar R 0
    have hf_pos : (0 : ℝ) < (1 / 3 : ℝ) * linearConsumption 1 0 σHat := by
      rw [linearConsumption_apply]; positivity
    have hρ_pos := auxCoreRadius_pos_of_gt hf1 hHat hHatBar le_rfl hf_pos hR
    have hρ_lt := auxCoreRadius_lt_self hf1 hHat hHatBar le_rfl hf_pos hR.le
    rw [linearGrowthF_def, linearCoreRadius_zero, auxGrowthFunc_def]
    dsimp only
    congr 1; congr 1
    rw [intervalIntegral.integral_of_le hρ_lt.le, intervalIntegral.integral_of_le hρ_lt.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [(linear_shellProfile_eq hHat hρ_pos le_rfl hlam1 hr.1.le).2 rfl, linearProliferation_apply]

/-! ### 2. Stationary Radius `R_{s,λ}` and `(dandiao2)` Monotonicity -/

/-- Linear stationary outer radius `R_{s,λ}` (`0 ≤ λ ≤ 1`): `stationaryRadius` for `0 < λ ≤ 1`
and `necroticStationaryRadius` for `λ = 0`. -/
noncomputable def linearStationaryRadius (μ σHat σTilde σBar ν lam : ℝ) : ℝ :=
  if lam ≤ 0 then
    necroticStationaryRadius (linearConsumption 1 0) (linearProliferation μ σTilde) 0 σHat σBar ν
  else
    stationaryRadius (linearConsumption 1 0) (linearConsumption lam 0)
      (linearProliferation μ σTilde) 0 σHat σBar ν

theorem linearStationaryRadius_def (μ σHat σTilde σBar ν lam : ℝ) :
    linearStationaryRadius μ σHat σTilde σBar ν lam =
      if lam ≤ 0 then
        necroticStationaryRadius (linearConsumption 1 0) (linearProliferation μ σTilde)
          0 σHat σBar ν
      else
        stationaryRadius (linearConsumption 1 0) (linearConsumption lam 0)
          (linearProliferation μ σTilde) 0 σHat σBar ν := by rfl

/-- Linear stationary quiescent-core radius `ρ_{s,λ} = ρ(R_{s,λ}, λ)`. -/
noncomputable def linearStationaryCoreRadius (μ σHat σTilde σBar ν lam : ℝ) : ℝ :=
  linearCoreRadius σHat σBar (linearStationaryRadius μ σHat σTilde σBar ν lam) lam

theorem linearStationaryCoreRadius_def (μ σHat σTilde σBar ν lam : ℝ) :
    linearStationaryCoreRadius μ σHat σTilde σBar ν lam =
      linearCoreRadius σHat σBar (linearStationaryRadius μ σHat σTilde σBar ν lam) lam := by rfl

/-- Unique root characterization of `R_{s,λ}` (`main.tex` L1969–1973, L2000–2003). -/
theorem linearStationaryRadius_root {μ σHat σTilde σBar ν lam : ℝ}
    (hμ : 0 < μ) (hHat : 0 < σHat) (hHatTilde : σHat < σTilde) (hν : 0 < ν)
    (hbal : μ * (σTilde - σHat) ≤ ν)
    (h_star : criticalNutrient (linearConsumption 1 0) (linearProliferation μ σTilde) 0 σHat <
      σBar)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let Rs := linearStationaryRadius μ σHat σTilde σBar ν lam
    let Rc := criticalRadius (linearConsumption 1 0) 0 σHat σBar
    Rc < Rs ∧ linearGrowthF μ σHat σTilde σBar ν Rs lam = 0 ∧
      StrictAntiOn (fun R ↦ linearGrowthF μ σHat σTilde σBar ν R lam) (Ioi Rc) ∧
      ∀ R > Rc, linearGrowthF μ σHat σTilde σBar ν R lam = 0 → R = Rs := by
  have hf1 := IsConsumptionRate.linear one_pos (σ₀ := 0)
  have hA2 := conditionA2_linear hμ (hHat.le.trans hHatTilde.le)
  have hA3 := conditionA3_linear le_rfl hHat hHatTilde hν hbal
  have hHatBar := hHatTilde.trans ((sigmaTilde_lt_criticalNutrient hf1 hA2 hHat hHatTilde).trans
    h_star)
  set Rc := criticalRadius (linearConsumption 1 0) 0 σHat σBar
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · have hf_pos : (0 : ℝ) < (1 / 3 : ℝ) * linearConsumption 1 0 σHat := by
      rw [linearConsumption_apply]; positivity
    have hroot := auxStationaryRadius_root hf1 hA2 hA3 h_star le_rfl hf_pos
    have hanti := strictAntiOn_auxGrowthFunc_R (linearProliferation μ σTilde) hf1 hA2 hHat
      hHatBar hA3.g_sigmaQ_add_nu_nonneg le_rfl hf_pos
    have hRs_eq : linearStationaryRadius μ σHat σTilde σBar ν 0 =
        auxStationaryRadius (linearConsumption 1 0) (linearProliferation μ σTilde)
          0 σHat σBar ν 0 := by
      rw [linearStationaryRadius_def, ite_eq_left le_rfl, necroticStationaryRadius_def]
    rw [hRs_eq]
    have hF_congr : ∀ R ∈ Ioi Rc, linearGrowthF μ σHat σTilde σBar ν R 0 =
        auxGrowthFunc (linearConsumption 1 0) (linearProliferation μ σTilde)
          0 σHat σBar ν R 0 := fun R hR ↦
      (linearGrowthF_eq_twoLayer_or_aux hHat hHatBar hR le_rfl hlam1).2 rfl
    refine ⟨hroot.1, (hF_congr _ hroot.1).trans hroot.2,
      (hanti.mono Ioi_subset_Ici_self).congr fun R hR ↦ (hF_congr R hR).symm, fun R hR hFR ↦ ?_⟩
    rw [hF_congr R hR] at hFR
    exact eq_auxStationaryRadius_of_eq hf1 hA2 hA3 h_star le_rfl hf_pos hR.le hFR
  · have hA1 := conditionA1_linear hlam_pos hlam1 hHat.le
    obtain ⟨hRs_gt, hF_eq, _, _, _⟩ := (thm2_5 hA1 hA2 hA3 (hHat.trans hHatBar)).1 h_star
    have hRs_eq : linearStationaryRadius μ σHat σTilde σBar ν lam =
        stationaryRadius (linearConsumption 1 0) (linearConsumption lam 0)
          (linearProliferation μ σTilde) 0 σHat σBar ν := by
      rw [linearStationaryRadius_def, ite_eq_right hlam_pos.not_ge]
    rw [hRs_eq]
    have hF_congr : ∀ R ∈ Ioi Rc, linearGrowthF μ σHat σTilde σBar ν R lam =
        twoLayerGrowthFunc (linearConsumption 1 0) (linearConsumption lam 0)
          (linearProliferation μ σTilde) 0 σHat σBar ν R := fun R hR ↦
      (linearGrowthF_eq_twoLayer_or_aux hHat hHatBar hR hlam0 hlam1).1 hlam_pos
    have hanti := (strictAntiOn_twoLayerGrowthFunc (linearProliferation μ σTilde) ν hA1 hA2 hA3
      hHat hHatBar).mono Ioi_subset_Ici_self
    have hF_root : twoLayerGrowthFunc (linearConsumption 1 0) (linearConsumption lam 0)
        (linearProliferation μ σTilde) 0 σHat σBar ν
        (stationaryRadius (linearConsumption 1 0) (linearConsumption lam 0)
          (linearProliferation μ σTilde) 0 σHat σBar ν) = 0 := by
      rwa [← tumorGrowthFunc_of_gt hRs_gt]
    refine ⟨hRs_gt, (hF_congr _ hRs_gt).trans hF_root,
      hanti.congr fun R hR ↦ (hF_congr R hR).symm, fun R hR hFR ↦ ?_⟩
    rw [hF_congr R hR] at hFR
    exact hanti.injOn hR hRs_gt (hFR.trans hF_root.symm)

/-- Partial derivatives of `F(R, λ)` (`(dandiao2)` first two inequalities, `main.tex` L1974–1981):
for `R > R_c` and `0 < λ ≤ 1` (`0 < λ < 1` for full `HasDerivAt`), `∂_R F < 0` and `∂_λ F < 0`. -/
theorem linearGrowthF_and_stationary_derivs {μ σHat σTilde σBar ν R₀ lam₀ : ℝ}
    (hμ : 0 < μ) (hHat : 0 < σHat) (hHatTilde : σHat < σTilde) (hν : 0 < ν)
    (hbal : μ * (σTilde - σHat) ≤ ν)
    (h_star : criticalNutrient (linearConsumption 1 0) (linearProliferation μ σTilde) 0 σHat <
      σBar)
    (hR₀ : criticalRadius (linearConsumption 1 0) 0 σHat σBar < R₀)
    (hlam₀ : lam₀ ∈ Ioc 0 1) :
    let dR := deriv (fun R ↦ linearGrowthF μ σHat σTilde σBar ν R lam₀) R₀
    let dlam := derivWithin (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν R₀ lam) (Ioc 0 1) lam₀
    HasDerivAt (fun R ↦ linearGrowthF μ σHat σTilde σBar ν R lam₀) dR R₀ ∧ dR < 0 ∧
    HasDerivWithinAt (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν R₀ lam) dlam (Ioc 0 1) lam₀ ∧
    dlam < 0 ∧
    (lam₀ ∈ Ioo 0 1 →
      HasDerivAt (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν R₀ lam) dlam lam₀) := by
  have hf1 := IsConsumptionRate.linear one_pos (σ₀ := 0)
  have hA1 := conditionA1_linear hlam₀.1 hlam₀.2 hHat.le
  have hA2 := conditionA2_linear hμ (hHat.le.trans hHatTilde.le)
  have hA3 := conditionA3_linear le_rfl hHat hHatTilde hν hbal
  have hHatBar := hHatTilde.trans ((sigmaTilde_lt_criticalNutrient hf1 hA2 hHat hHatTilde).trans
    h_star)
  have hd_R_two := deriv_twoLayerGrowthFunc_neg hA1 hA2 hA3 hHat hHatBar hR₀
  have h_diff_two : DifferentiableAt ℝ
      (twoLayerGrowthFunc (linearConsumption 1 0) (linearConsumption lam₀ 0)
        (linearProliferation μ σTilde) 0 σHat σBar ν) R₀ :=
    ((contDiffOn_twoLayerGrowthFunc hA1 hA2 hHat hHatBar).differentiableOn
      one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hR₀)
  have h_ev_R : (fun R ↦ linearGrowthF μ σHat σTilde σBar ν R lam₀) =ᶠ[𝓝 R₀]
      twoLayerGrowthFunc (linearConsumption 1 0) (linearConsumption lam₀ 0)
        (linearProliferation μ σTilde) 0 σHat σBar ν :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR₀) fun R hR ↦
      (linearGrowthF_eq_twoLayer_or_aux hHat hHatBar hR hlam₀.1.le hlam₀.2).1 hlam₀.1
  have hda_R := h_diff_two.hasDerivAt.congr_of_eventuallyEq h_ev_R
  have hdR_neg : deriv (fun R ↦ linearGrowthF μ σHat σTilde σBar ν R lam₀) R₀ < 0 := by
    rw [hda_R.deriv]; exact hd_R_two
  have hda_R' : HasDerivAt (fun R ↦ linearGrowthF μ σHat σTilde σBar ν R lam₀)
      (deriv (fun R ↦ linearGrowthF μ σHat σTilde σBar ν R lam₀) R₀) R₀ :=
    hda_R.congr_deriv hda_R.deriv.symm
  obtain ⟨hρ₀_pos, hρ₀_lt, _, _⟩ :=
    linearInterfaceL_eq_zero_iff hHat hHatBar hR₀ hlam₀.1.le hlam₀.2
  set ρ₀ := linearCoreRadius σHat σBar R₀ lam₀
  have hR₀_pos := hρ₀_pos.trans hρ₀_lt
  obtain ⟨_, hdw_ρ, hd_ρ_pos, _⟩ := linearCoreRadius_hasFDerivWithinAt hHat hHatBar hR₀ hlam₀
  set dρ_lam := -(linearInterfaceL_dLam ρ₀ R₀ lam₀ / linearInterfaceL_dRho ρ₀ R₀ lam₀)
  set ρ1 : ℝ → ℝ := fun lam ↦ linearCoreRadius σHat σBar R₀ lam
  set A : ℝ → ℝ := fun lam ↦ cothMul (Real.sqrt lam * ρ1 lam)
  have ha0 : 0 < Real.sqrt lam₀ := Real.sqrt_pos.mpr hlam₀.1
  have hdw_arg : HasDerivWithinAt (fun lam ↦ Real.sqrt lam * ρ1 lam)
      ((1 / (2 * Real.sqrt lam₀)) * ρ₀ + Real.sqrt lam₀ * dρ_lam) (Ioc 0 1) lam₀ :=
    ((Real.hasDerivAt_sqrt hlam₀.1.ne').hasDerivWithinAt.fun_mul hdw_ρ).congr_deriv (by ring)
  have hdw_A : HasDerivWithinAt A
      (cothMulDeriv (Real.sqrt lam₀ * ρ₀) *
        ((1 / (2 * Real.sqrt lam₀)) * ρ₀ + Real.sqrt lam₀ * dρ_lam)) (Ioc 0 1) lam₀ := by
    change HasDerivWithinAt (cothMul ∘ fun lam ↦ Real.sqrt lam * ρ1 lam) _ (Ioc 0 1) lam₀
    exact (hasDerivAt_cothMul (mul_pos ha0 hρ₀_pos).ne').comp_hasDerivWithinAt lam₀ hdw_arg
  set A' := cothMulDeriv (Real.sqrt lam₀ * ρ₀) *
    ((1 / (2 * Real.sqrt lam₀)) * ρ₀ + Real.sqrt lam₀ * dρ_lam)
  set S_h := Real.sinh (R₀ - ρ₀)
  set C_h := Real.cosh (R₀ - ρ₀)
  set A₀ := A lam₀
  have hS_pos : 0 < S_h := Real.sinh_pos_iff.mpr (sub_pos.mpr hρ₀_lt)
  have hdw_sub : HasDerivWithinAt (fun lam ↦ R₀ - ρ1 lam) (-dρ_lam) (Ioc 0 1) lam₀ := by
    simpa using (hasDerivWithinAt_const lam₀ (Ioc 0 1) R₀).fun_sub hdw_ρ
  have hdw_Sh : HasDerivWithinAt (fun lam ↦ Real.sinh (R₀ - ρ1 lam)) (-C_h * dρ_lam)
      (Ioc 0 1) lam₀ :=
    hdw_sub.sinh.congr_deriv (by ring)
  have hdw_Ch : HasDerivWithinAt (fun lam ↦ Real.cosh (R₀ - ρ1 lam)) (-S_h * dρ_lam)
      (Ioc 0 1) lam₀ :=
    hdw_sub.cosh.congr_deriv (by ring)
  have hL_const : HasDerivWithinAt
      (fun lam ↦ A lam * Real.sinh (R₀ - ρ1 lam) + ρ1 lam * Real.cosh (R₀ - ρ1 lam) -
        (σBar / σHat) * R₀) 0 (Ioc 0 1) lam₀ := by
    refine (hasDerivWithinAt_const lam₀ (Ioc 0 1) 0).congr (fun lam hlam ↦ ?_) ?_
    · dsimp only [A, ρ1]; rw [← linearInterfaceL_def]
      exact (linearInterfaceL_eq_zero_iff hHat hHatBar hR₀ hlam.1.le hlam.2).2.2.1
    · dsimp only [A, ρ1]; rw [← linearInterfaceL_def]
      exact (linearInterfaceL_eq_zero_iff hHat hHatBar hR₀ hlam₀.1.le hlam₀.2).2.2.1
  have hL_deriv : HasDerivWithinAt
      (fun lam ↦ A lam * Real.sinh (R₀ - ρ1 lam) + ρ1 lam * Real.cosh (R₀ - ρ1 lam) -
        (σBar / σHat) * R₀)
      (A' * S_h + A₀ * (-C_h * dρ_lam) + (dρ_lam * C_h + ρ₀ * (-S_h * dρ_lam)))
      (Ioc 0 1) lam₀ :=
    ((hdw_A.fun_mul hdw_Sh).fun_add (hdw_ρ.fun_mul hdw_Ch)).sub_const _
  have h_uI : UniqueDiffWithinAt ℝ (Ioc 0 1) lam₀ := uniqueDiffOn_Ioc (0 : ℝ) 1 lam₀ hlam₀
  have h_rel : A' * S_h = dρ_lam * (ρ₀ * S_h + (A₀ - 1) * C_h) := by
    have heq : A' * S_h + A₀ * (-C_h * dρ_lam) + (dρ_lam * C_h + ρ₀ * (-S_h * dρ_lam)) = 0 :=
      (hL_deriv.derivWithin h_uI).symm.trans (hL_const.derivWithin h_uI)
    linarith
  have hA'_eq : A' = dρ_lam * (ρ₀ * S_h + (A₀ - 1) * C_h) / S_h :=
    (eq_div_iff hS_pos.ne').mpr h_rel
  set dExpr : ℝ := (1 / R₀ ^ 3) * (μ * (σHat * (A' * (R₀ * C_h - S_h - ρ₀) +
    A₀ * (R₀ * (-S_h * dρ_lam) - (-C_h * dρ_lam) - dρ_lam) +
    dρ_lam * (R₀ * S_h - C_h + 1) + ρ₀ * (R₀ * (-C_h * dρ_lam) - (-S_h * dρ_lam))) -
    (σTilde / 3) * (0 - 3 * ρ₀ ^ 2 * dρ_lam)) - (ν / 3) * (3 * ρ₀ ^ 2 * dρ_lam))
  have hdw_Fexpr : HasDerivWithinAt
      (fun lam ↦ linearGrowthFExpr μ σHat σTilde ν (ρ1 lam) R₀ lam) dExpr (Ioc 0 1) lam₀ := by
    have h1 : HasDerivWithinAt (fun lam ↦ R₀ * Real.cosh (R₀ - ρ1 lam) -
          Real.sinh (R₀ - ρ1 lam) - ρ1 lam)
        (R₀ * (-S_h * dρ_lam) - (-C_h * dρ_lam) - dρ_lam) (Ioc 0 1) lam₀ :=
      ((((hasDerivWithinAt_const lam₀ (Ioc 0 1) R₀).fun_mul hdw_Ch).fun_sub hdw_Sh).fun_sub
        hdw_ρ).congr_deriv (by ring)
    have h2 : HasDerivWithinAt (fun lam ↦ R₀ * Real.sinh (R₀ - ρ1 lam) -
          Real.cosh (R₀ - ρ1 lam) + 1)
        (R₀ * (-C_h * dρ_lam) - (-S_h * dρ_lam)) (Ioc 0 1) lam₀ :=
      ((((hasDerivWithinAt_const lam₀ (Ioc 0 1) R₀).fun_mul hdw_Sh).fun_sub
        hdw_Ch).add_const 1).congr_deriv (by ring)
    have h3 : HasDerivWithinAt (fun lam ↦ ρ1 lam ^ 3) (3 * ρ₀ ^ 2 * dρ_lam) (Ioc 0 1) lam₀ :=
      (hdw_ρ.pow 3).congr_deriv (by dsimp [ρ₀, ρ1])
    have h4 := (hdw_A.fun_mul h1).fun_add (hdw_ρ.fun_mul h2)
    have h5 := ((h4.const_mul σHat).fun_sub
      (((hasDerivWithinAt_const lam₀ (Ioc 0 1) (R₀ ^ 3)).fun_sub h3).const_mul
        (σTilde / 3))).const_mul μ
    have h6 : HasDerivWithinAt (fun lam ↦ (1 / R₀ ^ 3) * (μ * (σHat * (A lam *
          (R₀ * Real.cosh (R₀ - ρ1 lam) - Real.sinh (R₀ - ρ1 lam) - ρ1 lam) +
          ρ1 lam * (R₀ * Real.sinh (R₀ - ρ1 lam) - Real.cosh (R₀ - ρ1 lam) + 1)) -
          (σTilde / 3) * (R₀ ^ 3 - ρ1 lam ^ 3)) - (ν / 3) * ρ1 lam ^ 3))
        dExpr (Ioc 0 1) lam₀ :=
      ((h5.fun_sub (h3.const_mul (ν / 3))).const_mul (1 / R₀ ^ 3)).congr_deriv (by
        dsimp [dExpr, A₀, C_h, S_h, ρ₀, ρ1, A]; ring)
    have h_fn : (fun lam ↦ (1 / R₀ ^ 3) * (μ * (σHat * (A lam *
        (R₀ * Real.cosh (R₀ - ρ1 lam) - Real.sinh (R₀ - ρ1 lam) - ρ1 lam) +
        ρ1 lam * (R₀ * Real.sinh (R₀ - ρ1 lam) - Real.cosh (R₀ - ρ1 lam) + 1)) -
        (σTilde / 3) * (R₀ ^ 3 - ρ1 lam ^ 3)) - (ν / 3) * ρ1 lam ^ 3)) =
        fun lam ↦ linearGrowthFExpr μ σHat σTilde ν (ρ1 lam) R₀ lam := by
      ext lam; rw [linearGrowthFExpr_def]
    rwa [h_fn] at h6
  have hdw_F : HasDerivWithinAt (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν R₀ lam) dExpr
      (Ioc 0 1) lam₀ :=
    hdw_Fexpr.congr (fun lam hlam ↦ linearGrowthF_eq_expr hHat hHatBar hR₀ hlam.1.le hlam.2)
      (linearGrowthF_eq_expr hHat hHatBar hR₀ hlam₀.1.le hlam₀.2)
  have hcs : C_h ^ 2 - S_h ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (R₀ - ρ₀)
  set dClean : ℝ := (dρ_lam / R₀ ^ 3) *
    (μ * σHat * ((A₀ - 1) * (R₀ - ρ₀ * C_h - S_h) / S_h) -
      (μ * (σHat - σTilde) + ν) * ρ₀ ^ 2)
  have h_simp : dExpr = dClean := by
    dsimp [dExpr, dClean]
    rw [hA'_eq]
    have h_id : μ * (σHat * (dρ_lam * (ρ₀ * S_h + (A₀ - 1) * C_h) * (R₀ * C_h - S_h - ρ₀) +
          S_h * (A₀ * (R₀ * (-S_h * dρ_lam) - (-C_h * dρ_lam) - dρ_lam) +
          dρ_lam * (R₀ * S_h - C_h + 1) + ρ₀ * (R₀ * (-C_h * dρ_lam) - (-S_h * dρ_lam)))) +
          σTilde * S_h * ρ₀ ^ 2 * dρ_lam) - ν * S_h * ρ₀ ^ 2 * dρ_lam =
        dρ_lam * (μ * σHat * ((A₀ - 1) * (R₀ - ρ₀ * C_h - S_h)) -
          (μ * (σHat - σTilde) + ν) * ρ₀ ^ 2 * S_h) := by
      linear_combination (dρ_lam * μ * σHat * (A₀ - 1) * R₀) * hcs
    have h_lhs : (1 / R₀ ^ 3) * (μ * (σHat * ((dρ_lam * (ρ₀ * S_h + (A₀ - 1) * C_h) / S_h) *
          (R₀ * C_h - S_h - ρ₀) + A₀ * (R₀ * (-S_h * dρ_lam) - (-C_h * dρ_lam) - dρ_lam) +
          dρ_lam * (R₀ * S_h - C_h + 1) + ρ₀ * (R₀ * (-C_h * dρ_lam) - (-S_h * dρ_lam))) -
          (σTilde / 3) * (0 - 3 * ρ₀ ^ 2 * dρ_lam)) - (ν / 3) * (3 * ρ₀ ^ 2 * dρ_lam)) =
        (1 / (R₀ ^ 3 * S_h)) * (μ * (σHat * (dρ_lam * (ρ₀ * S_h + (A₀ - 1) * C_h) *
          (R₀ * C_h - S_h - ρ₀) + S_h * (A₀ * (R₀ * (-S_h * dρ_lam) - (-C_h * dρ_lam) -
          dρ_lam) + dρ_lam * (R₀ * S_h - C_h + 1) + ρ₀ * (R₀ * (-C_h * dρ_lam) -
          (-S_h * dρ_lam)))) + σTilde * S_h * ρ₀ ^ 2 * dρ_lam) - ν * S_h * ρ₀ ^ 2 * dρ_lam) := by
      field_simp [hS_pos.ne', hR₀_pos.ne']; ring
    have h_rhs : (dρ_lam / R₀ ^ 3) *
        (μ * σHat * ((A₀ - 1) * (R₀ - ρ₀ * C_h - S_h) / S_h) -
          (μ * (σHat - σTilde) + ν) * ρ₀ ^ 2) =
        (1 / (R₀ ^ 3 * S_h)) * (dρ_lam * (μ * σHat * ((A₀ - 1) * (R₀ - ρ₀ * C_h - S_h)) -
          (μ * (σHat - σTilde) + ν) * ρ₀ ^ 2 * S_h)) := by
      field_simp [hS_pos.ne', hR₀_pos.ne']
    rw [h_lhs, h_rhs, h_id]
  have hA₀_gt : 1 < A₀ := cothMul_gt_one (mul_pos ha0 hρ₀_pos)
  have h_geo_neg : R₀ - ρ₀ * C_h - S_h < 0 := by
    have hc1 : 1 < C_h := Real.one_lt_cosh.mpr (sub_pos.mpr hρ₀_lt).ne'
    have hs1 : R₀ - ρ₀ < S_h := self_lt_sinh (sub_pos.mpr hρ₀_lt)
    nlinarith
  have hgn : 0 ≤ μ * (σHat - σTilde) + ν := by
    have h3 := hA3.g_sigmaQ_add_nu_nonneg
    rwa [linearProliferation_apply] at h3
  have hdlam_neg : dClean < 0 := by
    have hnum_neg : μ * σHat * ((A₀ - 1) * (R₀ - ρ₀ * C_h - S_h) / S_h) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hμ hHat)
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hA₀_gt) h_geo_neg) hS_pos)
    have h2_nn : 0 ≤ (μ * (σHat - σTilde) + ν) * ρ₀ ^ 2 := mul_nonneg hgn (sq_nonneg ρ₀)
    exact mul_neg_of_pos_of_neg (div_pos hd_ρ_pos (pow_pos hR₀_pos 3)) (by linarith)
  have hdw_F' : HasDerivWithinAt (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν R₀ lam)
      dClean (Ioc 0 1) lam₀ :=
    hdw_F.congr_deriv h_simp
  have hdlam_eq : derivWithin (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν R₀ lam)
      (Ioc 0 1) lam₀ = dClean :=
    hdw_F'.derivWithin h_uI
  rw [hdlam_eq]
  exact ⟨hda_R', hdR_neg, hdw_F', hdlam_neg, fun hIoo ↦ hdw_F'.hasDerivAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hIoo) Ioo_subset_Ioc_self)⟩

private lemma continuousOn_linearGrowthF {μ σHat σTilde σBar ν : ℝ}
    (hHat : 0 < σHat) (hHatBar : σHat < σBar) :
    ContinuousOn (fun p : ℝ × ℝ ↦ linearGrowthF μ σHat σTilde σBar ν p.1 p.2)
      (Ioi (criticalRadius (linearConsumption 1 0) 0 σHat σBar) ×ˢ Icc 0 1) := by
  have hf1 := IsConsumptionRate.linear one_pos (σ₀ := 0)
  have hmap : ContinuousOn
      (fun p : ℝ × ℝ ↦ (linearCoreRadius σHat σBar p.1 p.2, (p.1, p.2)))
      (Ioi (criticalRadius (linearConsumption 1 0) 0 σHat σBar) ×ˢ Icc 0 1) :=
    (continuousOn_linearCoreRadius hHat hHatBar).prodMk continuousOn_id
  have hc_expr : ContinuousOn
      (fun p : ℝ × ℝ ↦ linearGrowthFExpr μ σHat σTilde ν
        (linearCoreRadius σHat σBar p.1 p.2) p.1 p.2)
      (Ioi (criticalRadius (linearConsumption 1 0) 0 σHat σBar) ×ˢ Icc 0 1) :=
    (continuousOn_linearGrowthFExpr μ σHat σTilde ν).comp hmap fun p hp ↦
      ((criticalRadius_pos hf1 hHat hHatBar).trans hp.1).ne'
  exact hc_expr.congr fun p hp ↦ linearGrowthF_eq_expr hHat hHatBar hp.1 hp.2.1 hp.2.2

private lemma continuousOn_linearGrowthF_R {μ σHat σTilde σBar ν R₁ R₂ lam : ℝ}
    (hcF : ContinuousOn (fun p : ℝ × ℝ ↦ linearGrowthF μ σHat σTilde σBar ν p.1 p.2)
      (Ioi (criticalRadius (linearConsumption 1 0) 0 σHat σBar) ×ˢ Icc 0 1))
    (hRc : criticalRadius (linearConsumption 1 0) 0 σHat σBar < R₁)
    (hlam : lam ∈ Icc 0 1) :
    ContinuousOn (fun R ↦ linearGrowthF μ σHat σTilde σBar ν R lam) (Icc R₁ R₂) :=
  hcF.comp (continuousOn_id.prodMk continuousOn_const) fun _ hR ↦ ⟨hRc.trans_le hR.1, hlam⟩

private lemma continuousAt_linearGrowthF_lam {μ σHat σTilde σBar ν R lam₀ : ℝ}
    (hcF : ContinuousOn (fun p : ℝ × ℝ ↦ linearGrowthF μ σHat σTilde σBar ν p.1 p.2)
      (Ioi (criticalRadius (linearConsumption 1 0) 0 σHat σBar) ×ˢ Icc 0 1))
    (hR : criticalRadius (linearConsumption 1 0) 0 σHat σBar < R)
    (hlam₀ : lam₀ ∈ Ioo 0 1) :
    ContinuousAt (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν R lam) lam₀ :=
  ((hcF.comp (continuousOn_const.prodMk continuousOn_id) fun _ (hl : _ ∈ Ioo 0 1) ↦
    ⟨hR, hl.1.le, hl.2.le⟩) lam₀ hlam₀).continuousAt (isOpen_Ioo.mem_nhds hlam₀)

private lemma continuousAt_linearStationaryRadius {μ σHat σTilde σBar ν lam₀ : ℝ}
    (hμ : 0 < μ) (hHat : 0 < σHat) (hHatTilde : σHat < σTilde) (hν : 0 < ν)
    (hbal : μ * (σTilde - σHat) ≤ ν)
    (h_star : criticalNutrient (linearConsumption 1 0) (linearProliferation μ σTilde) 0 σHat <
      σBar)
    (hHatBar : σHat < σBar) (hlam₀ : lam₀ ∈ Ioo 0 1) :
    ContinuousAt (linearStationaryRadius μ σHat σTilde σBar ν) lam₀ := by
  set Rc := criticalRadius (linearConsumption 1 0) 0 σHat σBar
  set Rs := linearStationaryRadius μ σHat σTilde σBar ν lam₀
  have hroot := linearStationaryRadius_root hμ hHat hHatTilde hν hbal h_star hlam₀.1.le hlam₀.2.le
  have hRs_gt : Rc < Rs := hroot.1
  have hFRs : linearGrowthF μ σHat σTilde σBar ν Rs lam₀ = 0 := hroot.2.1
  have hcF := continuousOn_linearGrowthF (μ := μ) (σTilde := σTilde) (ν := ν) hHat hHatBar
  rw [Metric.continuousAt_iff]; intro ε hε
  set R₁ := max ((Rc + Rs) / 2) (Rs - ε / 2)
  set R₂ := Rs + ε / 2
  have hRc_R₁ : Rc < R₁ := lt_max_of_lt_left (by linarith)
  have hR₁_Rs : R₁ < Rs := max_lt (by linarith) (by linarith)
  have hRs_R₂ : Rs < R₂ := by dsimp [R₂]; linarith
  have hanti := hroot.2.2.1
  have hF1_pos : 0 < linearGrowthF μ σHat σTilde σBar ν R₁ lam₀ := by
    rw [← hFRs]; exact hanti hRc_R₁ hRs_gt hR₁_Rs
  have hF2_neg : linearGrowthF μ σHat σTilde σBar ν R₂ lam₀ < 0 := by
    rw [← hFRs]; exact hanti hRs_gt (hRs_gt.trans hRs_R₂) hRs_R₂
  have hc1 := continuousAt_linearGrowthF_lam hcF hRc_R₁ hlam₀
  have hc2 := continuousAt_linearGrowthF_lam hcF (hRs_gt.trans hRs_R₂) hlam₀
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp hc1 _ hF1_pos
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp hc2 _ (neg_pos.mpr hF2_neg)
  set γ := min (min lam₀ (1 - lam₀)) (min δ₁ δ₂)
  have hγ : 0 < γ := lt_min (lt_min hlam₀.1 (sub_pos.mpr hlam₀.2)) (lt_min hδ₁ hδ₂)
  refine ⟨γ, hγ, fun {lam} hdist ↦ ?_⟩
  have hlam_mem : lam ∈ Ioo 0 1 := by
    have hd : |lam - lam₀| < min lam₀ (1 - lam₀) :=
      (Real.dist_eq _ _ ▸ hdist).trans_le (min_le_left _ _)
    exact ⟨by linarith [(abs_lt.mp hd).1, min_le_left lam₀ (1 - lam₀)],
      by linarith [(abs_lt.mp hd).2, min_le_right lam₀ (1 - lam₀)]⟩
  have h1 : 0 < linearGrowthF μ σHat σTilde σBar ν R₁ lam := by
    have ha := hb₁ (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq] at ha; linarith [(abs_lt.mp ha).1]
  have h2 : linearGrowthF μ σHat σTilde σBar ν R₂ lam < 0 := by
    have ha := hb₂ (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq] at ha; linarith [(abs_lt.mp ha).2]
  have hc_R := continuousOn_linearGrowthF_R (R₂ := R₂) hcF hRc_R₁ ⟨hlam_mem.1.le, hlam_mem.2.le⟩
  obtain ⟨R', hR'_mem, hR'_eq⟩ := intermediate_value_Icc' (hR₁_Rs.trans hRs_R₂).le hc_R
    ⟨h2.le, h1.le⟩
  have hR'_gt : Rc < R' := hRc_R₁.trans_le hR'_mem.1
  have heq := (linearStationaryRadius_root hμ hHat hHatTilde hν hbal h_star
    hlam_mem.1.le hlam_mem.2.le).2.2.2 R' hR'_gt hR'_eq
  rw [← heq, Real.dist_eq]
  have hlo : Rs - ε / 2 ≤ R' := (le_max_right _ _).trans hR'_mem.1
  have hhi : R' ≤ Rs + ε / 2 := hR'_mem.2
  dsimp only [Rs] at hlo hhi
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma hasFDerivAt_linearGrowthF {μ σHat σTilde σBar ν R₀ lam₀ : ℝ}
    (hHat : 0 < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius (linearConsumption 1 0) 0 σHat σBar < R₀) (hlam₀ : lam₀ ∈ Ioo 0 1)
    {dR_val dlam_val : ℝ}
    (hda_R : HasDerivAt (fun R ↦ linearGrowthF μ σHat σTilde σBar ν R lam₀) dR_val R₀)
    (hda_lam : HasDerivAt (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν R₀ lam) dlam_val lam₀) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ linearGrowthF μ σHat σTilde σBar ν p.1 p.2)
      (dR_val • ContinuousLinearMap.fst ℝ ℝ ℝ + dlam_val • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (R₀, lam₀) := by
  have hf1 := IsConsumptionRate.linear one_pos (σ₀ := 0)
  have h_op : (fun p : ℝ × ℝ ↦ linearGrowthF μ σHat σTilde σBar ν p.1 p.2) =ᶠ[𝓝 (R₀, lam₀)]
      fun p : ℝ × ℝ ↦ linearGrowthFExpr μ σHat σTilde ν
        (linearCoreRadius σHat σBar p.1 p.2) p.1 p.2 :=
    Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨hR₀, hlam₀⟩) fun p hp ↦
      linearGrowthF_eq_expr hHat hHatBar hp.1 hp.2.1.le hp.2.2.le
  obtain ⟨hfd_ρ, _, _, _⟩ := linearCoreRadius_hasFDerivWithinAt hHat hHatBar hR₀
    ⟨hlam₀.1, hlam₀.2.le⟩
  have hfd_ρ_at : HasFDerivAt (fun p : ℝ × ℝ ↦ linearCoreRadius σHat σBar p.1 p.2) _
      (R₀, lam₀) :=
    hfd_ρ.hasFDerivAt (Filter.mem_of_superset
      ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨hR₀, hlam₀⟩) fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.le⟩)
  set ρ₀ := linearCoreRadius σHat σBar R₀ lam₀
  obtain ⟨hρ₀_pos, _, _, _⟩ := linearInterfaceL_eq_zero_iff hHat hHatBar hR₀ hlam₀.1.le hlam₀.2.le
  have hdiff_expr : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ ↦ linearGrowthFExpr μ σHat σTilde ν q.1 q.2.1 q.2.2) (ρ₀, R₀, lam₀) := by
    have ha : Real.sqrt lam₀ * ρ₀ ≠ 0 := (mul_pos (Real.sqrt_pos.mpr hlam₀.1) hρ₀_pos).ne'
    have hd_r1 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1) (ρ₀, R₀, lam₀) :=
      differentiableAt_fst
    have hd_r2 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (ρ₀, R₀, lam₀) :=
      differentiableAt_fst.comp (ρ₀, R₀, lam₀) differentiableAt_snd
    have hd_r3 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (ρ₀, R₀, lam₀) :=
      differentiableAt_snd.comp (ρ₀, R₀, lam₀) differentiableAt_snd
    have hd_sqrt : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ Real.sqrt q.2.2) (ρ₀, R₀, lam₀) :=
      (Real.hasDerivAt_sqrt hlam₀.1.ne').differentiableAt.comp (ρ₀, R₀, lam₀) hd_r3
    have hd_coth : DifferentiableAt ℝ
        (fun q : ℝ × ℝ × ℝ ↦ cothMul (Real.sqrt q.2.2 * q.1)) (ρ₀, R₀, lam₀) :=
      (hasDerivAt_cothMul ha).differentiableAt.comp (ρ₀, R₀, lam₀) (hd_sqrt.fun_mul hd_r1)
    have hd_sh : DifferentiableAt ℝ
        (fun q : ℝ × ℝ × ℝ ↦ Real.sinh (q.2.1 - q.1)) (ρ₀, R₀, lam₀) :=
      (hd_r2.fun_sub hd_r1).sinh
    have hd_ch : DifferentiableAt ℝ
        (fun q : ℝ × ℝ × ℝ ↦ Real.cosh (q.2.1 - q.1)) (ρ₀, R₀, lam₀) :=
      (hd_r2.fun_sub hd_r1).cosh
    have hd_inv : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ (1 : ℝ) / q.2.1 ^ 3) (ρ₀, R₀, lam₀) := by
      simpa only [one_div] using (hd_r2.fun_pow 3).fun_inv
        (pow_pos ((criticalRadius_pos hf1 hHat hHatBar).trans hR₀) 3).ne'
    have h_fn : (fun q : ℝ × ℝ × ℝ ↦ linearGrowthFExpr μ σHat σTilde ν q.1 q.2.1 q.2.2) =
        fun q : ℝ × ℝ × ℝ ↦
          (1 / q.2.1 ^ 3) * (μ * (σHat * (cothMul (Real.sqrt q.2.2 * q.1) *
            (q.2.1 * Real.cosh (q.2.1 - q.1) - Real.sinh (q.2.1 - q.1) - q.1) +
            q.1 * (q.2.1 * Real.sinh (q.2.1 - q.1) - Real.cosh (q.2.1 - q.1) + 1)) -
            (σTilde / 3) * (q.2.1 ^ 3 - q.1 ^ 3)) - (ν / 3) * q.1 ^ 3) := by
      ext q; rw [linearGrowthFExpr_def]
    rw [h_fn]
    exact hd_inv.fun_mul (((((hd_coth.fun_mul (((hd_r2.fun_mul hd_ch).fun_sub hd_sh).fun_sub
      hd_r1)).fun_add (hd_r1.fun_mul (((hd_r2.fun_mul hd_sh).fun_sub hd_ch).add_const 1))).const_mul
      σHat).fun_sub (((hd_r2.pow 3).fun_sub (hd_r1.pow 3)).const_mul (σTilde / 3))).const_mul
      μ |>.fun_sub ((hd_r1.pow 3).const_mul (ν / 3)))
  have hcomp_fd := (HasFDerivAt.comp (R₀, lam₀)
    (f := fun p : ℝ × ℝ ↦ (linearCoreRadius σHat σBar p.1 p.2, id p)) hdiff_expr.hasFDerivAt
    (hfd_ρ_at.prodMk (hasFDerivAt_id (𝕜 := ℝ) (R₀, lam₀)))).congr_of_eventuallyEq h_op
  obtain ⟨L_f, hcomp_L⟩ : ∃ L_f : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun p : ℝ × ℝ ↦ linearGrowthF μ σHat σTilde σBar ν p.1 p.2) L_f (R₀, lam₀) :=
    ⟨_, hcomp_fd⟩
  have h_R_line : HasDerivAt (fun R : ℝ ↦ (R, lam₀)) ((1 : ℝ), (0 : ℝ)) R₀ :=
    (hasDerivAt_id' R₀).prodMk (hasDerivAt_const R₀ lam₀)
  have h_lam_line : HasDerivAt (fun lam : ℝ ↦ (R₀, lam)) ((0 : ℝ), (1 : ℝ)) lam₀ :=
    (hasDerivAt_const lam₀ R₀).prodMk (hasDerivAt_id' lam₀)
  have hL1 : L_f (1, 0) = dR_val :=
    (HasFDerivAt.comp_hasDerivAt (f := fun R : ℝ ↦ (R, lam₀)) R₀ hcomp_L h_R_line).unique hda_R
  have hL2 : L_f (0, 1) = dlam_val :=
    (HasFDerivAt.comp_hasDerivAt (f := fun lam : ℝ ↦ (R₀, lam)) lam₀ hcomp_L h_lam_line).unique
      hda_lam
  refine hcomp_L.congr_fderiv (ContinuousLinearMap.ext fun ⟨vR, vlam⟩ ↦ ?_)
  have hv : (vR, vlam) = vR • ((1 : ℝ), (0 : ℝ)) + vlam • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  nth_rw 1 [hv]
  rw [map_add, map_smul, map_smul, hL1, hL2]
  simp [smul_eq_mul]
  ring

/-- Joint continuity of `(R, λ) ↦ linearGrowthF μ σHat σTilde σBar ν R lam` on
`(R_c, +∞) × [0, 1]`, plus `(dandiao2)` stationary derivative `d R_{s,λ} / d λ = -∂_λ F / ∂_R F < 0`
for `0 < λ < 1` (`main.tex` L1975–1981). -/
theorem dandiao2_eq {μ σHat σTilde σBar ν lam₀ : ℝ}
    (hμ : 0 < μ) (hHat : 0 < σHat) (hHatTilde : σHat < σTilde) (hν : 0 < ν)
    (hbal : μ * (σTilde - σHat) ≤ ν)
    (h_star : criticalNutrient (linearConsumption 1 0) (linearProliferation μ σTilde) 0 σHat <
      σBar)
    (hlam₀ : lam₀ ∈ Ioo 0 1) :
    let Rs := linearStationaryRadius μ σHat σTilde σBar ν lam₀
    let dR := deriv (fun R ↦ linearGrowthF μ σHat σTilde σBar ν R lam₀) Rs
    let dlam := deriv (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν Rs lam) lam₀
    dR < 0 ∧ dlam < 0 ∧
    HasDerivAt (linearStationaryRadius μ σHat σTilde σBar ν) (-(dlam / dR)) lam₀ ∧
    -(dlam / dR) < 0 := by
  have hf1 := IsConsumptionRate.linear one_pos (σ₀ := 0)
  have hA2 := conditionA2_linear hμ (hHat.le.trans hHatTilde.le)
  have hHatBar := hHatTilde.trans ((sigmaTilde_lt_criticalNutrient hf1 hA2 hHat hHatTilde).trans
    h_star)
  set Rc := criticalRadius (linearConsumption 1 0) 0 σHat σBar
  set Rs := linearStationaryRadius μ σHat σTilde σBar ν lam₀
  have hroot := linearStationaryRadius_root hμ hHat hHatTilde hν hbal h_star hlam₀.1.le hlam₀.2.le
  have hRs_gt : Rc < Rs := hroot.1
  have hFRs : linearGrowthF μ σHat σTilde σBar ν Rs lam₀ = 0 := hroot.2.1
  obtain ⟨hda_R, hdR_neg, hdw_lam, hdlam_neg, hda_lam⟩ :=
    linearGrowthF_and_stationary_derivs hμ hHat hHatTilde hν hbal h_star hRs_gt
      ⟨hlam₀.1, hlam₀.2.le⟩
  have hda_lam := hda_lam hlam₀
  have hdlam_eq : deriv (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν Rs lam) lam₀ =
      derivWithin (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν Rs lam) (Ioc 0 1) lam₀ :=
    hda_lam.deriv.trans (hdw_lam.derivWithin (uniqueDiffOn_Ioc 0 1 lam₀
      ⟨hlam₀.1, hlam₀.2.le⟩)).symm
  rw [← hdlam_eq] at hdlam_neg hda_lam
  have hcont_Rs := continuousAt_linearStationaryRadius hμ hHat hHatTilde hν hbal h_star hHatBar
    hlam₀
  set dR_val := deriv (fun R ↦ linearGrowthF μ σHat σTilde σBar ν R lam₀) Rs
  set dlam_val := deriv (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν Rs lam) lam₀
  set D_F : ℝ × ℝ →L[ℝ] ℝ :=
    dR_val • ContinuousLinearMap.fst ℝ ℝ ℝ + dlam_val • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfd_F : HasFDerivAt (fun p : ℝ × ℝ ↦ linearGrowthF μ σHat σTilde σBar ν p.1 p.2)
      D_F (Rs, lam₀) :=
    hasFDerivAt_linearGrowthF hHat hHatBar hRs_gt hlam₀ hda_R hda_lam
  have hzero_Rs : ∀ᶠ lam in 𝓝 lam₀,
      linearGrowthF μ σHat σTilde σBar ν (linearStationaryRadius μ σHat σTilde σBar ν lam) lam =
        0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hlam₀] with lam hlam
    exact (linearStationaryRadius_root hμ hHat hHatTilde hν hbal h_star hlam.1.le hlam.2.le).2.1
  have hD_fst : D_F (1, 0) = dR_val := by simp [D_F]
  have ha_ne : D_F (1, 0) ≠ 0 := by rw [hD_fst]; exact hdR_neg.ne
  have h_imp := hasFDerivWithinAt_implicit (s := univ) hfd_F hFRs ha_ne rfl
    hcont_Rs.continuousWithinAt (by simpa using hzero_Rs)
  have hda_Rs : HasDerivAt (linearStationaryRadius μ σHat σTilde σBar ν)
      (-(dlam_val / dR_val)) lam₀ := by
    have hda := (hasFDerivWithinAt_univ.mp h_imp).hasDerivAt
    refine hda.congr_deriv ?_
    simp [D_F, div_eq_mul_inv, mul_comm]
  refine ⟨hdR_neg, hdlam_neg, hda_Rs, neg_neg_iff_pos.mpr (div_pos_of_neg_of_neg hdlam_neg hdR_neg)⟩

/-! ### 3. Convergence `(4.31)` as `λ → 0⁺` and Linear Concrete Witness -/

/-- Convergence `(4.31)` as `λ → 0⁺`: for `R > R_c`, `ρ(R, λ) → ρ(R, 0)`,
`σ(·, R, λ) → σ(·, R, 0)` uniformly on `[0, T]` and pointwise on `[0, +∞)`,
`F(R, λ) → F(R, 0)`, and the stationary solutions satisfy `ρ_{s,λ} → ρ_{nec}`,
`R_{s,λ} → R_{nec}`, and `σ_{s,λ} → σ_{nec}` uniformly on `[0, T]` and pointwise on `[0, +∞)`. -/
theorem remark4_4_tendsto_zero {μ σHat σTilde σBar ν : ℝ}
    (hμ : 0 < μ) (hHat : 0 < σHat) (hHatTilde : σHat < σTilde) (hν : 0 < ν)
    (hbal : μ * (σTilde - σHat) ≤ ν)
    (h_star : criticalNutrient (linearConsumption 1 0) (linearProliferation μ σTilde) 0 σHat <
      σBar) :
    let Rc := criticalRadius (linearConsumption 1 0) 0 σHat σBar
    (∀ R > Rc,
      Tendsto (fun lam ↦ linearCoreRadius σHat σBar R lam) (𝓝[>] 0)
        (𝓝 (linearCoreRadius σHat σBar R 0)) ∧
      (∀ T ε : ℝ, 0 < ε → ∀ᶠ lam in 𝓝[>] 0, ∀ r ∈ Icc 0 T,
        |linearLayerExplicit σHat (linearCoreRadius σHat σBar R lam) lam r -
          linearLayerExplicit σHat (linearCoreRadius σHat σBar R 0) 0 r| < ε) ∧
      (∀ r ≥ (0 : ℝ),
        Tendsto (fun lam ↦ linearLayerExplicit σHat (linearCoreRadius σHat σBar R lam) lam r)
          (𝓝[>] 0) (𝓝 (linearLayerExplicit σHat (linearCoreRadius σHat σBar R 0) 0 r))) ∧
      Tendsto (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν R lam) (𝓝[>] 0)
        (𝓝 (linearGrowthF μ σHat σTilde σBar ν R 0))) ∧
    Tendsto (linearStationaryCoreRadius μ σHat σTilde σBar ν) (𝓝[>] 0)
      (𝓝 (necroticStationaryCoreRadius (linearConsumption 1 0)
        (linearProliferation μ σTilde) 0 σHat σBar ν)) ∧
    Tendsto (linearStationaryRadius μ σHat σTilde σBar ν) (𝓝[>] 0)
      (𝓝 (necroticStationaryRadius (linearConsumption 1 0)
        (linearProliferation μ σTilde) 0 σHat σBar ν)) ∧
    (∀ T ε : ℝ, 0 < ε → ∀ᶠ lam in 𝓝[>] 0, ∀ r ∈ Icc 0 T,
      |linearLayerExplicit σHat (linearStationaryCoreRadius μ σHat σTilde σBar ν lam) lam r -
        necroticStationaryProfile (linearConsumption 1 0)
          (linearProliferation μ σTilde) 0 σHat σBar ν r| < ε) := by
  have hf1 := IsConsumptionRate.linear one_pos (σ₀ := 0)
  have hA2 := conditionA2_linear hμ (hHat.le.trans hHatTilde.le)
  have hA3 := conditionA3_linear le_rfl hHat hHatTilde hν hbal
  have hHatBar := hHatTilde.trans ((sigmaTilde_lt_criticalNutrient hf1 hA2 hHat hHatTilde).trans
    h_star)
  set f := linearConsumption 1 0
  set g := linearProliferation μ σTilde
  refine ⟨fun R hR ↦ ?_, ?_, ?_, ?_⟩
  · have hρ_lim : Tendsto (fun lam ↦ linearCoreRadius σHat σBar R lam) (𝓝[>] 0)
        (𝓝 (linearCoreRadius σHat σBar R 0)) := by
      have hc := (continuousOn_linearCoreRadius hHat hHatBar (R, 0) ⟨hR, le_rfl, zero_le_one⟩)
      have hmap : Tendsto (fun lam : ℝ ↦ (R, lam)) (𝓝[>] 0)
          (𝓝[Ioi (criticalRadius f 0 σHat σBar) ×ˢ Icc 0 1] (R, 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuousAt_const.prodMk continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
            (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos))) fun lam hlam ↦
            ⟨hR, hlam.1.le, hlam.2.le⟩)
      exact hc.tendsto.comp hmap
    have h_prof_unif : ∀ T ε : ℝ, 0 < ε → ∀ᶠ lam in 𝓝[>] 0, ∀ r ∈ Icc 0 T,
        |linearLayerExplicit σHat (linearCoreRadius σHat σBar R lam) lam r -
          linearLayerExplicit σHat (linearCoreRadius σHat σBar R 0) 0 r| < ε := by
      intro T ε hε
      obtain ⟨hρ0_pos, _, _, _⟩ := linearInterfaceL_eq_zero_iff hHat hHatBar hR le_rfl
        zero_le_one
      set ρ₀ := linearCoreRadius σHat σBar R 0
      obtain ⟨δ, hδ, hclose⟩ := shellIVP_piecewise_close_uniform (T := T) (σHat := σHat) hf1
        hρ0_pos hε
      have hlam_small : ∀ᶠ lam in 𝓝[>] 0, lam ∈ Ioo 0 1 ∧
          |linearCoreRadius σHat σBar R lam - ρ₀| < δ ∧
          ((R + 1) ^ 2 / 6) * (lam * σHat) < ε / 2 ∧
          (1 / 3 : ℝ) * (lam * σHat) * (R + 1) < δ := by
        have h1 : Tendsto (fun lam : ℝ ↦ ((R + 1) ^ 2 / 6) * (lam * σHat)) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((by fun_prop :
            Continuous fun lam : ℝ ↦ ((R + 1) ^ 2 / 6) * (lam * σHat)).tendsto 0).mono_left
            nhdsWithin_le_nhds
        have h2 : Tendsto (fun lam : ℝ ↦ (1 / 3 : ℝ) * (lam * σHat) * (R + 1))
            (𝓝[>] 0) (𝓝 0) := by
          simpa using ((by fun_prop :
            Continuous fun lam : ℝ ↦ (1 / 3 : ℝ) * (lam * σHat) * (R + 1)).tendsto 0).mono_left
            nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin,
          eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos),
          hρ_lim (Metric.ball_mem_nhds ρ₀ hδ),
          h1 (Iio_mem_nhds (half_pos hε)), h2 (Iio_mem_nhds hδ)] with
          lam h0 h1_lt hρd hc1 hc2
        exact ⟨⟨h0, h1_lt⟩, Metric.mem_ball.mp hρd, hc1, hc2⟩
      filter_upwards [hlam_small] with lam ⟨hlam, hρ_dist, hcore_bd, hflux_bd⟩
      have hA1 := conditionA1_linear hlam.1 hlam.2.le hHat.le
      obtain ⟨hρ_pos, hρ_lt, _, _⟩ :=
        linearInterfaceL_eq_zero_iff hHat hHatBar hR hlam.1.le hlam.2.le
      set ρ := linearCoreRadius σHat σBar R lam
      set S := quiescentFlux (linearConsumption lam 0) 0 σHat ρ
      have hS0 : 0 ≤ S := (quiescentFlux_pos hA1 hHat hρ_pos).le
      have hR_pos : 0 < R := hρ_pos.trans hρ_lt
      have hS_lt : S < δ := by
        have hlt := quiescentFlux_lt hA1 hHat hρ_pos
        rw [linearConsumption_apply, sub_zero] at hlt
        calc S < (1 / 3 : ℝ) * (lam * σHat) * ρ := hlt
          _ ≤ (1 / 3 : ℝ) * (lam * σHat) * (R + 1) :=
              mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg (by positivity) (mul_nonneg hlam.1.le hHat.le))
          _ < δ := hflux_bd
      have hw_close : ∀ s ∈ Icc 0 ρ,
          |quiescentProfile (linearConsumption lam 0) 0 σHat ρ s - σHat| < ε / 2 := fun s hs ↦ by
        obtain ⟨hlo, hhi⟩ := quiescentProfile_sub_ge_bound hA1 hHat hρ_pos hs
        rw [abs_of_nonpos (sub_nonpos.mpr hhi), neg_sub]
        rw [linearConsumption_apply, sub_zero] at hlo
        have hsq : ρ ^ 2 ≤ (R + 1) ^ 2 := by nlinarith
        calc σHat - quiescentProfile (linearConsumption lam 0) 0 σHat ρ s
            ≤ (ρ ^ 2 / 6) * (lam * σHat) := by linarith
          _ ≤ ((R + 1) ^ 2 / 6) * (lam * σHat) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by norm_num))
                (mul_nonneg hlam.1.le hHat.le)
          _ < ε / 2 := hcore_bd
      intro r hr
      have h_lhs : linearLayerExplicit σHat ρ lam r =
          if r ≤ ρ then quiescentProfile (linearConsumption lam 0) 0 σHat ρ r
          else shellIVP f 0 σHat ρ S r := by
        rw [← (linear_layerProfile_eq hHat hρ_pos hlam.1.le hlam.2.le hr.1).1 hlam.1,
          twoLayerProfile_def, proliferatingProfile_def]
      have h_rhs : linearLayerExplicit σHat ρ₀ 0 r =
          if r ≤ ρ₀ then σHat else shellIVP f 0 σHat ρ₀ 0 r := by
        rw [← (linear_layerProfile_eq hHat hρ0_pos le_rfl zero_le_one hr.1).2 rfl,
          necroticLayerProfile_def]
      rw [h_lhs, h_rhs]
      exact hclose hρ_dist hS0 hS_lt hw_close r hr
    have h_prof_pt : ∀ r ≥ (0 : ℝ),
        Tendsto (fun lam ↦ linearLayerExplicit σHat (linearCoreRadius σHat σBar R lam) lam r)
          (𝓝[>] 0) (𝓝 (linearLayerExplicit σHat (linearCoreRadius σHat σBar R 0) 0 r)) := by
      intro r hr
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [h_prof_unif r ε hε] with lam hlam
      exact Real.dist_eq _ _ ▸ hlam r ⟨hr, le_rfl⟩
    have hF_lim : Tendsto (fun lam ↦ linearGrowthF μ σHat σTilde σBar ν R lam) (𝓝[>] 0)
        (𝓝 (linearGrowthF μ σHat σTilde σBar ν R 0)) := by
      have hR_pos := (criticalRadius_pos hf1 hHat hHatBar).trans hR
      have hcρ : ContinuousOn (fun lam ↦ linearCoreRadius σHat σBar R lam) (Icc 0 1) :=
        (continuousOn_linearCoreRadius hHat hHatBar).comp
          (continuousOn_const.prodMk continuousOn_id) fun lam (hl : lam ∈ Icc 0 1) ↦ ⟨hR, hl⟩
      have hmap : ContinuousOn (fun lam ↦ (linearCoreRadius σHat σBar R lam, (R, lam))) (Icc 0 1) :=
        hcρ.prodMk (continuousOn_const.prodMk continuousOn_id)
      have hc_expr : ContinuousWithinAt
          (fun lam ↦ linearGrowthFExpr μ σHat σTilde ν (linearCoreRadius σHat σBar R lam) R lam)
          (Icc 0 1) 0 :=
        (continuousOn_linearGrowthFExpr μ σHat σTilde ν).comp hmap
          (fun _ _ ↦ hR_pos.ne') 0 ⟨le_rfl, zero_le_one⟩
      have h_map_tend : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] 0) (𝓝[Icc 0 1] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
            (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos))) fun lam hl ↦
            ⟨hl.1.le, hl.2.le⟩)
      have h_tend := hc_expr.tendsto.comp h_map_tend
      have hev : (fun lam ↦ linearGrowthFExpr μ σHat σTilde ν
            (linearCoreRadius σHat σBar R lam) R lam) =ᶠ[𝓝[>] 0]
          fun lam ↦ linearGrowthF μ σHat σTilde σBar ν R lam := by
        filter_upwards [self_mem_nhdsWithin,
          eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)] with lam h0 h1
        exact (linearGrowthF_eq_expr hHat hHatBar hR h0.le h1.le).symm
      rw [← linearGrowthF_eq_expr hHat hHatBar hR le_rfl zero_le_one] at h_tend
      exact h_tend.congr' hev
    exact ⟨hρ_lim, h_prof_unif, h_prof_pt, hF_lim⟩
  all_goals
    obtain ⟨hR_43, hprof_43, _⟩ := thm4_3 hf1 hA2 hA3 h_star
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hbd⟩ := hR_43 ε hε
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (lt_min one_pos (div_pos hδ hHat)))]
      with lam h0 hlt
    have hlam1 : lam ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
    have hA1 := conditionA1_linear h0 hlam1 hHat.le
    have hnorm : quiescentNorm (linearConsumption lam 0) 0 σHat < δ := by
      rw [quiescentNorm_eq_at_right hA1 hHat.le, linearConsumption_apply, sub_zero]
      exact (mul_lt_mul_of_pos_right (hlt.trans_le (min_le_right _ _)) hHat).trans_eq
        (div_mul_cancel₀ δ hHat.ne')
    rw [linearStationaryCoreRadius_def, linearStationaryRadius_def, ite_eq_right h0.not_ge,
      linearCoreRadius_of_pos h0, Real.dist_eq]
    exact (hbd (linearConsumption lam 0) hA1 hnorm).2
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hbd⟩ := hR_43 ε hε
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (lt_min one_pos (div_pos hδ hHat)))]
      with lam h0 hlt
    have hlam1 : lam ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
    have hA1 := conditionA1_linear h0 hlam1 hHat.le
    have hnorm : quiescentNorm (linearConsumption lam 0) 0 σHat < δ := by
      rw [quiescentNorm_eq_at_right hA1 hHat.le, linearConsumption_apply, sub_zero]
      exact (mul_lt_mul_of_pos_right (hlt.trans_le (min_le_right _ _)) hHat).trans_eq
        (div_mul_cancel₀ δ hHat.ne')
    rw [linearStationaryRadius_def, ite_eq_right h0.not_ge, Real.dist_eq]
    exact (hbd (linearConsumption lam 0) hA1 hnorm).1
  · intro T ε hε
    obtain ⟨δ, hδ, hbd⟩ := hprof_43 T ε hε
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (lt_min one_pos (div_pos hδ hHat)))]
      with lam h0 hlt
    have hlam1 : lam ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
    have hA1 := conditionA1_linear h0 hlam1 hHat.le
    have hnorm : quiescentNorm (linearConsumption lam 0) 0 σHat < δ := by
      rw [quiescentNorm_eq_at_right hA1 hHat.le, linearConsumption_apply, sub_zero]
      exact (mul_lt_mul_of_pos_right (hlt.trans_le (min_le_right _ _)) hHat).trans_eq
        (div_mul_cancel₀ δ hHat.ne')
    intro r hr
    have heq_ρ : linearStationaryCoreRadius μ σHat σTilde σBar ν lam =
        twoLayerCoreRadius f (linearConsumption lam 0) 0 σHat σBar
          (stationaryRadius f (linearConsumption lam 0) g 0 σHat σBar ν) := by
      rw [linearStationaryCoreRadius_def, linearStationaryRadius_def, ite_eq_right h0.not_ge,
        linearCoreRadius_of_pos h0]
    rw [heq_ρ, ← (linear_layerProfile_eq hHat (twoLayerCoreRadius_pos_of_gt hA1 hHat hHatBar
      ((thm2_5 hA1 hA2 hA3 (hHat.trans hHatBar)).1 h_star).1) h0.le hlam1 hr.1).1 h0]
    exact hbd (linearConsumption lam 0) hA1 hnorm r hr

/-- Joint non-vacuous concrete witness for Remark 4.4 (`(fhg)`, `(4.24)`–`(4.31)`):
`μ = 1`, `σ̂ = 1`, `σ̃ = 2`, `ν = 1`, `σ̄ = shellSolZero (linearConsumption 1 0) 0 1 8`,
`R = 9 > R_c = 8`, `λ = 1 / 2`. -/
theorem remark4_4_linear_witness :
    let μ : ℝ := 1; let σHat : ℝ := 1; let σTilde : ℝ := 2; let ν : ℝ := 1
    let σBar := shellSolZero (linearConsumption 1 0) 0 σHat 8
    let R : ℝ := 9; let lam : ℝ := 1 / 2
    criticalRadius (linearConsumption 1 0) 0 σHat σBar = 8 ∧
    criticalNutrient (linearConsumption 1 0) (linearProliferation μ σTilde) 0 σHat < σBar ∧
    linearInterfaceL_dRho (linearCoreRadius σHat σBar R lam) R lam < 0 ∧
    0 < linearInterfaceL_dLam (linearCoreRadius σHat σBar R lam) R lam ∧
    deriv (fun R' ↦ linearGrowthF μ σHat σTilde σBar ν R' lam) R < 0 ∧
    deriv (fun lam' ↦ linearGrowthF μ σHat σTilde σBar ν R lam') lam < 0 ∧
    deriv (linearStationaryRadius μ σHat σTilde σBar ν) lam < 0 := by
  dsimp only
  set σBar := shellSolZero (linearConsumption 1 0) 0 1 8
  have h_star : criticalNutrient (linearConsumption 1 0) (linearProliferation 1 2) 0 1 < σBar :=
    linear_eight_gt_criticalNutrient
  have hHatBar : (1 : ℝ) < σBar :=
    one_lt_two.trans ((sigmaTilde_lt_criticalNutrient (IsConsumptionRate.linear one_pos)
      (conditionA2_linear one_pos (by norm_num)) one_pos one_lt_two).trans h_star)
  have hRc_eq : criticalRadius (linearConsumption 1 0) 0 1 σBar = 8 :=
    (eq_criticalRadius_of_eq (IsConsumptionRate.linear one_pos) one_pos hHatBar
      (by norm_num) rfl).symm
  have hR_gt : criticalRadius (linearConsumption 1 0) 0 1 σBar < 9 := by rw [hRc_eq]; norm_num
  obtain ⟨hL_rho, hL_lam, _, _⟩ := dandiao_eq (lam := 1 / 2) one_pos hHatBar hR_gt
    ⟨by norm_num, by norm_num⟩
  obtain ⟨_, hdR, _, hdlam, hda_F_lam⟩ := linearGrowthF_and_stationary_derivs (lam₀ := 1 / 2)
    one_pos one_pos one_lt_two one_pos (by norm_num) h_star hR_gt ⟨by norm_num, by norm_num⟩
  have hda_F_lam' := hda_F_lam ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, hda_Rs, hRs_neg⟩ := dandiao2_eq (lam₀ := 1 / 2) one_pos one_pos one_lt_two
    one_pos (by norm_num) h_star ⟨by norm_num, by norm_num⟩
  have hF_R_neg : deriv (fun R' ↦ linearGrowthF 1 1 2 σBar 1 R' (1 / 2)) 9 < 0 := hdR
  have hF_lam_neg : deriv (fun lam' ↦ linearGrowthF 1 1 2 σBar 1 9 lam') (1 / 2) < 0 := by
    rw [hda_F_lam'.deriv]; exact hdlam
  have hRs_deriv_neg : deriv (linearStationaryRadius 1 1 2 σBar 1) (1 / 2) < 0 := by
    rw [hda_Rs.deriv]; exact hRs_neg
  exact ⟨hRc_eq, h_star, hL_rho, hL_lam, hF_R_neg, hF_lam_neg, hRs_deriv_neg⟩

end Papers.arxiv_2501_04212
