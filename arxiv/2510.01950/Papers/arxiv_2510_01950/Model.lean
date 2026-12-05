module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.PDE.DirichletHeat.DiscreteApprox
public import PaperLib.Analysis.InnerProductSpace.SpectralScale
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

/-!
# Model Parameters, Regularized Potential, Dirichlet Kernel, and Covariance Operators

Formalizes the regularized 1D Ising stochastic quantization model from Section 2
of Kaiyuan Cui and Fuzhou Gong (*The log-Sobolev inequality and correlation functions for the
renormalization of 1D Ising model*, `arXiv:2510.01950v1`):

1. Piecewise-linear sign approximation `gEps`, its inverse `gEpsInv`, standard compactly supported
   smooth mollifier `jTilde` and rescaled `jTildeDelta`, mollified potential `uPotential`
   (`U_{ε,δ}`), and SPDE drift `drift` (`b`), together with full `ContDiff ℝ ∞` regularity,
   derivative bounds `-ε⁻¹ ≤ U'_{ε,δ} ≤ -ε`, second-derivative formula and uniform bound, and the
   piecewise expression for `0 < δ ≤ 1` (plus a counterexample showing `δ ≤ 1` cannot be dropped).
2. Dirichlet heat kernel `rhoTilde`, periodic-domain kernel `rhoM`, noise
   covariance kernel `kKernel`, spatial `L²((0, 1))` Hilbert space
   `StateSpace` with canonical sine orthonormal basis `sineBasis`, trace-class covariance
   operators `qHalfOp` (`Q_ρ^{1/2}`), `qOp` (`Q_ρ`), Cameron–Martin space `InCameronMartinSpace`
   (`\mathcal{H}_ρ`), Hilbert–Schmidt norm square `qPartialHalfNormSq` (`‖Q_{∂ρ}^{1/2}‖₂²`),
   finite-point covariance matrix `kHatMatrix` and smallest eigenvalue `cHat`, and dissipation
   constants `c1Const`, `c2Const`.

## Main declarations

* `gEps`, `gEpsInv`, `gEps_gEpsInv`, `gEpsInv_gEps`, `gEpsInv_mono`, `abs_gEpsInv_sub_le`
* `jBump`, `jHat`, `jTilde`, `jTildeDelta`, `intervalIntegral_jTilde`, `integral_jTildeDelta`
* `uPotential`, `hasDerivAt_uPotential`, `deriv_uPotential_mem_Icc`,
  `deriv_uPotential_piecewise_of_delta_le_one`, `not_deriv_uPotential_piecewise_at_two`,
  `contDiff_uPotential`, `hasDerivAt_deriv_uPotential`, `abs_deriv_deriv_uPotential_le`,
  `abs_uPotential_sub_le`, `mul_uPotential_sub_le`
* `drift`, `contDiff_drift`, `hasDerivAt_drift`, `deriv_drift_mem_Icc`, `deriv_deriv_drift_eq`,
  `abs_drift_sub_le`, `mul_drift_sub_le`, `self_mul_drift_le`
* `rhoM`, `rhoTilde`, `rhoTilde_symm`, `kKernel`, `kKernel_symm`, `StateSpace`, `sineBasis`,
  `dirichletEig`, `qHalfOp`, `qOp`, `qHalfOp_comp_qHalfOp`, `InCameronMartinSpace`,
  `cameronMartinNormSq`, `cameronMartinInner`, `trQ`, `qPartialHalfVec`, `qPartialHalfNormSq`,
  `kHatMatrix`, `isHermitian_kHatMatrix`, `cHat`, `cHat_mul_dotProduct_le`,
  `c1Const`, `c2Const`, `IsModelRegime`

## Source correspondence

* `\label{sec:2.1}` (`The_log-Sobolev_...tex:174-307`): `gEps`, `gEpsInv`, `jHat`, `jTilde`,
  `jTildeDelta`, `uPotential`, `drift`, `rhoM`, `rhoTilde`, `kKernel`, `IsModelRegime`.
* `\label{sec:2.2}` (`The_log-Sobolev_...tex:397-460`): `StateSpace`, `sineBasis`,
  `dirichletEig`, `qHalfOp`, `qOp`, `InCameronMartinSpace`, `cameronMartinNormSq`,
  `cameronMartinInner`, `trQ`, `qPartialHalfVec`, `qPartialHalfNormSq`, `kHatMatrix`, `cHat`.
* `\label{thm:3.2}`, `\label{thm:diffestima}` constants (`tex:535,690`): `c1Const`, `c2Const`.

## Formalization Notes

* Line 234–241 gives the 5-branch piecewise formula for `U'_{ε,δ}` assuming disjoint transition
  regions `1 - δ > -1 + δ` (`δ < 1`); `deriv_uPotential_eq` and `deriv_uPotential_mem_Icc` hold
  unconditionally for all `δ > 0`, while `deriv_uPotential_piecewise_of_delta_le_one` records the
  exact `0 < δ ≤ 1` regime (see `not_deriv_uPotential_piecewise_at_two`).
* Line 458 defines `‖Q_{∂ρ}^{1/2}‖₂² := ∑_{k≥1} ‖Q_{∂ρ}^{1/2} e_k‖_{L²}²`, which evaluates to
  `∑_{k≥1} k² π² exp(-2 k² π² ρ)` rather than the halved value in Line 466 (handled in
  `TraceAndGronwallBounds.lean`).
-/

open MeasureTheory Filter Set Real
open scoped ContDiff InnerProductSpace Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

/-! ### 1. Regularized sign function `g_ε`, inverse `g_ε⁻¹`, and mollifier `J̃` -/

/-- Piecewise-linear regularization `g_ε` of the sign function (`\label{sec:2.1}`, L191–196). -/
noncomputable def gEps (ε x : ℝ) : ℝ :=
  if ε ≤ x then ε * x + 1 - ε ^ 2
  else if -ε < x then x / ε
  else ε * x - 1 + ε ^ 2

/-- Function-level definitional identity for `gEps`. -/
theorem gEps_def (ε : ℝ) :
    gEps ε = fun x ↦ if ε ≤ x then ε * x + 1 - ε ^ 2
      else if -ε < x then x / ε
      else ε * x - 1 + ε ^ 2 := by rfl

/-- Pointwise evaluation for `gEps`. -/
@[simp, grind =]
theorem gEps_apply (ε x : ℝ) :
    gEps ε x = if ε ≤ x then ε * x + 1 - ε ^ 2
      else if -ε < x then x / ε
      else ε * x - 1 + ε ^ 2 := by rfl

/-- Odd symmetry `g_ε(-x) = -g_ε(x)` when `0 < ε`. -/
theorem gEps_neg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : gEps ε (-x) = -gEps ε x := by
  simp only [gEps_apply]
  split_ifs <;> first | linarith | ring

/-- Exact inverse `g_ε⁻¹` of `g_ε` (`\label{sec:2.1}`, L200–205). -/
noncomputable def gEpsInv (ε x : ℝ) : ℝ :=
  if 1 ≤ x then x / ε + ε - ε⁻¹
  else if -1 < x then ε * x
  else x / ε - ε + ε⁻¹

/-- Function-level definitional identity for `gEpsInv`. -/
theorem gEpsInv_def (ε : ℝ) :
    gEpsInv ε = fun x ↦ if 1 ≤ x then x / ε + ε - ε⁻¹
      else if -1 < x then ε * x
      else x / ε - ε + ε⁻¹ := by rfl

/-- Pointwise evaluation for `gEpsInv`. -/
@[grind =]
theorem gEpsInv_apply (ε x : ℝ) :
    gEpsInv ε x = if 1 ≤ x then x / ε + ε - ε⁻¹
      else if -1 < x then ε * x
      else x / ε - ε + ε⁻¹ := by rfl

/-- Continuity of `g_ε⁻¹` on `ℝ` for `ε ≠ 0`. -/
theorem continuous_gEpsInv {ε : ℝ} (hε : ε ≠ 0) : Continuous (gEpsInv ε) := by
  have hc1 : Continuous (fun x : ℝ ↦ if -1 < x then ε * x else x / ε - ε + ε⁻¹) := by
    have hsplit : (fun x : ℝ ↦ if -1 < x then ε * x else x / ε - ε + ε⁻¹) =
        fun x ↦ if x ≤ -1 then x / ε - ε + ε⁻¹ else ε * x := by
      ext x
      by_cases h : x ≤ -1
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h]
    rw [hsplit]
    exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx ↦ by
      rw [hx]; field_simp; ring
  have hsplit2 : gEpsInv ε =
      fun x ↦ if 1 ≤ x then x / ε + ε - ε⁻¹ else
        (if -1 < x then ε * x else x / ε - ε + ε⁻¹) := by rfl
  rw [hsplit2]
  exact Continuous.if_le (by fun_prop) hc1 continuous_const continuous_id fun x hx ↦ by
    rw [← hx]
    have hlt : (-1 : ℝ) < 1 := by norm_num
    simp only [hlt, ↓reduceIte]; field_simp; ring

/-- Odd symmetry `g_ε⁻¹(-x) = -g_ε⁻¹(x)`. -/
theorem gEpsInv_neg (ε x : ℝ) : gEpsInv ε (-x) = -gEpsInv ε x := by
  simp only [gEpsInv_apply]
  split_ifs <;> first | linarith | ring

/-- At `x = 0`, `g_ε⁻¹(0) = 0`. -/
@[simp]
theorem gEpsInv_zero (ε : ℝ) : gEpsInv ε 0 = 0 := by
  simp [gEpsInv_apply]

/-- Right-inverse identity `g_ε(g_ε⁻¹(x)) = x` for `0 < ε`. -/
theorem gEps_gEpsInv {ε : ℝ} (hε : 0 < ε) (x : ℝ) : gEps ε (gEpsInv ε x) = x := by
  by_cases hx1 : 1 ≤ x
  · have hg : gEpsInv ε x = x / ε + ε - ε⁻¹ := by rw [gEpsInv_apply, ite_eq_left hx1]
    have hge : ε ≤ x / ε + ε - ε⁻¹ := by
      have : ε⁻¹ ≤ x / ε := by
        rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hx1 hε.le
      linarith
    rw [hg, gEps_apply, ite_eq_left hge]
    field_simp
    ring
  · by_cases hx2 : -1 < x
    · have hg : gEpsInv ε x = ε * x := by
        rw [gEpsInv_apply, ite_eq_right hx1, ite_eq_left hx2]
      have hnot : ¬(ε ≤ ε * x) := not_le.mpr (by nlinarith [not_le.mp hx1])
      have hpos : -ε < ε * x := by nlinarith
      rw [hg, gEps_apply, ite_eq_right hnot, ite_eq_left hpos]
      field_simp
    · have hxle : x ≤ -1 := not_lt.mp hx2
      have hg : gEpsInv ε x = x / ε - ε + ε⁻¹ := by
        rw [gEpsInv_apply, ite_eq_right hx1, ite_eq_right hx2]
      have hle : x / ε - ε + ε⁻¹ ≤ -ε := by
        have : x / ε ≤ -ε⁻¹ := by
          rw [div_le_iff₀ hε, neg_mul, inv_mul_cancel₀ hε.ne']
          exact hxle
        linarith
      rw [hg, gEps_apply, ite_eq_right (not_le.mpr (by linarith)),
        ite_eq_right (not_lt.mpr hle)]
      field_simp
      ring

/-- Left-inverse identity `g_ε⁻¹(g_ε(x)) = x` for `0 < ε`. -/
theorem gEpsInv_gEps {ε : ℝ} (hε : 0 < ε) (x : ℝ) : gEpsInv ε (gEps ε x) = x := by
  by_cases hx1 : ε ≤ x
  · have hg : gEps ε x = ε * x + 1 - ε ^ 2 := by rw [gEps_apply, ite_eq_left hx1]
    have hge : 1 ≤ ε * x + 1 - ε ^ 2 := by nlinarith
    rw [hg, gEpsInv_apply, ite_eq_left hge]
    field_simp
    ring
  · by_cases hx2 : -ε < x
    · have hg : gEps ε x = x / ε := by
        rw [gEps_apply, ite_eq_right hx1, ite_eq_left hx2]
      have hnot : ¬(1 ≤ x / ε) := not_le.mpr ((div_lt_one hε).mpr (not_le.mp hx1))
      have hgt : -1 < x / ε := by rw [lt_div_iff₀ hε]; linarith
      rw [hg, gEpsInv_apply, ite_eq_right hnot, ite_eq_left hgt]
      field_simp
    · have hxle : x ≤ -ε := not_lt.mp hx2
      have hg : gEps ε x = ε * x - 1 + ε ^ 2 := by
        rw [gEps_apply, ite_eq_right hx1, ite_eq_right hx2]
      have hle : ε * x - 1 + ε ^ 2 ≤ -1 := by nlinarith
      rw [hg, gEpsInv_apply, ite_eq_right (not_le.mpr (by linarith)),
        ite_eq_right (not_lt.mpr hle)]
      field_simp
      ring

/-- Monotonicity of `g_ε⁻¹` for `0 < ε`. -/
theorem gEpsInv_mono {ε : ℝ} (hε : 0 < ε) : Monotone (gEpsInv ε) := by
  intro x y hxy
  have h01 : Monotone (fun t : ℝ ↦ t / ε + ε - ε⁻¹) :=
    fun a b hab ↦ by linarith [div_le_div_of_nonneg_right hab hε.le]
  have h02 : Monotone (fun t : ℝ ↦ ε * t) := fun a b hab ↦ mul_le_mul_of_nonneg_left hab hε.le
  have h03 : Monotone (fun t : ℝ ↦ t / ε - ε + ε⁻¹) :=
    fun a b hab ↦ by linarith [div_le_div_of_nonneg_right hab hε.le]
  by_cases hx1 : 1 ≤ x
  · have hy1 : 1 ≤ y := hx1.trans hxy
    simpa [gEpsInv_apply, hx1, hy1] using h01 hxy
  · by_cases hx2 : -1 < x
    · by_cases hy1 : 1 ≤ y
      · calc gEpsInv ε x ≤ gEpsInv ε 1 := by
              simpa [gEpsInv_apply, hx1, hx2, show (1 : ℝ) ≤ 1 from le_rfl,
                show (1 : ℝ) / ε + ε - ε⁻¹ = ε * 1 by field_simp; ring] using
                h02 (le_of_not_ge hx1)
          _ ≤ gEpsInv ε y := by
              simpa [gEpsInv_apply, hy1, show (1 : ℝ) ≤ 1 from le_rfl] using h01 hy1
      · have hy2 : -1 < y := hx2.trans_le hxy
        simpa [gEpsInv_apply, hx1, hx2, hy1, hy2] using h02 hxy
    · have hx_le : x ≤ -1 := not_lt.1 hx2
      have heq_neg1 : gEpsInv ε (-1) = ε * (-1) := by
        rw [gEpsInv_apply, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
        field_simp; ring
      have heq_one : gEpsInv ε 1 = ε * 1 := by
        rw [gEpsInv_apply, ite_eq_left le_rfl]
        field_simp; ring
      by_cases hy1 : 1 ≤ y
      · calc gEpsInv ε x ≤ gEpsInv ε (-1) := by
              simpa [gEpsInv_apply, hx1, hx2, show ¬(1 : ℝ) ≤ -1 by norm_num] using h03 hx_le
          _ ≤ gEpsInv ε 1 := by rw [heq_neg1, heq_one]; exact h02 (by norm_num)
          _ ≤ gEpsInv ε y := by
              simpa [gEpsInv_apply, hy1] using h01 hy1
      · by_cases hy2 : -1 < y
        · calc gEpsInv ε x ≤ gEpsInv ε (-1) := by
                simpa [gEpsInv_apply, hx1, hx2, show ¬(1 : ℝ) ≤ -1 by norm_num] using h03 hx_le
            _ ≤ gEpsInv ε y := by
                rw [heq_neg1]; simp only [gEpsInv_apply, hy1, hy2, ↓reduceIte]
                exact h02 hy2.le
        · simpa [gEpsInv_apply, hx1, hx2, hy1, hy2] using h03 hxy

/-- Global Lipschitz bound on `g_ε⁻¹` for `0 < ε ≤ 1`: `|g_ε⁻¹ x - g_ε⁻¹ y| ≤ ε⁻¹ * |x - y|`. -/
theorem abs_gEpsInv_sub_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x y : ℝ) :
    |gEpsInv ε x - gEpsInv ε y| ≤ ε⁻¹ * |x - y| := by
  wlog hxy : x ≤ y with H
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact H hε hε1 y x (le_of_not_ge hxy)
  have hslope : gEpsInv ε y - gEpsInv ε x ≤ ε⁻¹ * (y - x) := by
    let φ : ℝ → ℝ := fun t ↦ ε⁻¹ * t - gEpsInv ε t
    suffices hmono : Monotone φ by
      have := hmono hxy
      dsimp [φ] at this
      linarith
    have hbranch1 : Monotone (fun t : ℝ ↦ ε⁻¹ * t - (t / ε + ε - ε⁻¹)) := fun a b hab ↦ by
      have heq : ∀ z : ℝ, ε⁻¹ * z - (z / ε + ε - ε⁻¹) = ε⁻¹ - ε := fun z ↦ by ring
      dsimp only
      rw [heq a, heq b]
    have hbranch2 : Monotone (fun t : ℝ ↦ ε⁻¹ * t - ε * t) := fun a b hab ↦ by
      have hc : 0 ≤ ε⁻¹ - ε := by
        rw [sub_nonneg]; exact hε1.trans (one_le_inv₀ hε |>.mpr hε1)
      nlinarith
    have hbranch3 : Monotone (fun t : ℝ ↦ ε⁻¹ * t - (t / ε - ε + ε⁻¹)) := fun a b hab ↦ by
      have heq : ∀ z : ℝ, ε⁻¹ * z - (z / ε - ε + ε⁻¹) = ε - ε⁻¹ := fun z ↦ by ring
      dsimp only
      rw [heq a, heq b]
    intro a b hab
    dsimp [φ]
    by_cases ha1 : 1 ≤ a
    · have hb1 : 1 ≤ b := ha1.trans hab
      simpa [gEpsInv_apply, ha1, hb1] using hbranch1 hab
    · by_cases ha2 : -1 < a
      · by_cases hb1 : 1 ≤ b
        · calc ε⁻¹ * a - gEpsInv ε a
              ≤ ε⁻¹ * 1 - gEpsInv ε 1 := by
                have ha_le : a ≤ 1 := le_of_not_ge ha1
                simpa [gEpsInv_apply, ha1, ha2, show (1 : ℝ) ≤ 1 from le_rfl,
                  show (-1 : ℝ) < 1 from by norm_num, mul_one,
                  show (1 : ℝ) / ε + ε - ε⁻¹ = ε by field_simp; ring] using hbranch2 ha_le
            _ ≤ ε⁻¹ * b - gEpsInv ε b := by
                simpa [gEpsInv_apply, hb1, show (1 : ℝ) ≤ 1 from le_rfl] using hbranch1 hb1
        · have hb2 : -1 < b := ha2.trans_le hab
          simpa [gEpsInv_apply, ha1, ha2, hb1, hb2] using hbranch2 hab
      · have ha_le : a ≤ -1 := not_lt.1 ha2
        by_cases hb1 : 1 ≤ b
        · have hmid : φ a ≤ φ (-1) := by
            simpa [φ, gEpsInv_apply, ha1, ha2, show ¬(1 : ℝ) ≤ -1 by norm_num,
              show ¬(-1 : ℝ) < -1 by norm_num] using hbranch3 ha_le
          have hmid2 : φ (-1) ≤ φ 1 := by
            have heq1 : φ (-1) = ε⁻¹ * (-1) - ε * (-1) := by
              dsimp [φ]
              rw [gEpsInv_apply, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
              field_simp; ring
            have heq2 : φ 1 = ε⁻¹ * 1 - ε * 1 := by
              dsimp [φ]
              rw [gEpsInv_apply, ite_eq_left le_rfl]
              field_simp; ring
            rw [heq1, heq2]
            exact hbranch2 (by norm_num : (-1 : ℝ) ≤ 1)
          have hmid3 : φ 1 ≤ φ b := by
            simpa [φ, gEpsInv_apply, show (1 : ℝ) ≤ 1 from le_rfl, hb1] using hbranch1 hb1
          exact hmid.trans (hmid2.trans hmid3)
        · by_cases hb2 : -1 < b
          · have hmid : φ a ≤ φ (-1) := by
              simpa [φ, gEpsInv_apply, ha1, ha2, show ¬(1 : ℝ) ≤ -1 by norm_num,
                show ¬(-1 : ℝ) < -1 by norm_num] using hbranch3 ha_le
            have hmid2 : φ (-1) ≤ φ b := by
              have heq1 : φ (-1) = ε⁻¹ * (-1) - ε * (-1) := by
                dsimp [φ]
                rw [gEpsInv_apply, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
                field_simp; ring
              have heqb : φ b = ε⁻¹ * b - ε * b := by simp [φ, gEpsInv_apply, hb1, hb2]
              rw [heq1, heqb]
              exact hbranch2 hb2.le
            exact hmid.trans hmid2
          · simpa [φ, gEpsInv_apply, ha1, ha2, hb1, hb2] using hbranch3 hab
  have hmono_g : gEpsInv ε x ≤ gEpsInv ε y := gEpsInv_mono hε hxy
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono_g),
    abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact hslope

/-- Linear growth bound `|g_ε⁻¹ x| ≤ ε⁻¹ * |x|` for `0 < ε ≤ 1`. -/
theorem abs_gEpsInv_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : ℝ) :
    |gEpsInv ε x| ≤ ε⁻¹ * |x| := by
  have h0 := abs_gEpsInv_sub_le hε hε1 x 0
  rwa [gEpsInv_zero, sub_zero, sub_zero] at h0

/-- Unnormalized standard bump kernel `x ↦ exp(-1 / (1 - x²))` for `|x| < 1` and `0` otherwise. -/
noncomputable def jBump (x : ℝ) : ℝ := expNegInvGlue (1 - x ^ 2)

/-- Function-level definitional identity for `jBump`. -/
theorem jBump_def : jBump = fun x ↦ expNegInvGlue (1 - x ^ 2) := by rfl

/-- Pointwise evaluation for `jBump`. -/
@[simp, grind =]
theorem jBump_apply (x : ℝ) : jBump x = expNegInvGlue (1 - x ^ 2) := by rfl

/-- Explicit piecewise formula matching L221–224 up to normalization `jHat`. -/
theorem jBump_eq_exp {x : ℝ} (hx : |x| < 1) : jBump x = Real.exp (-1 / (1 - x ^ 2)) := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.1 hx]
  simp [jBump_apply, expNegInvGlue, not_le.2 hpos, neg_div, one_div]

/-- `jBump x = 0` for `|x| ≥ 1`. -/
theorem jBump_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : jBump x = 0 := by
  have hle : 1 - x ^ 2 ≤ 0 := by
    have : 1 ≤ x ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hx 2
    linarith
  exact expNegInvGlue.zero_of_nonpos hle

/-- Smoothness of `jBump` on `ℝ`. -/
theorem contDiff_jBump {n : ℕ∞} : ContDiff ℝ n jBump :=
  expNegInvGlue.contDiff.comp (by fun_prop)

/-- Nonnegativity of `jBump`. -/
theorem jBump_nonneg (x : ℝ) : 0 ≤ jBump x := expNegInvGlue.nonneg _

/-- Upper bound `jBump x ≤ exp (-1)`. -/
theorem jBump_le_exp_neg_one (x : ℝ) : jBump x ≤ Real.exp (-1) := by
  by_cases hx : |x| < 1
  · rw [jBump_eq_exp hx, Real.exp_le_exp]
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.1 hx]
    have hle : 1 - x ^ 2 ≤ 1 := by nlinarith
    rw [neg_div, one_div, neg_le_neg_iff]
    exact one_le_inv_iff₀.mpr ⟨hpos, hle⟩
  · rw [jBump_eq_zero_of_one_le_abs (not_lt.1 hx)]
    exact (Real.exp_pos _).le

/-- Even symmetry `jBump(-x) = jBump(x)`. -/
theorem jBump_neg (x : ℝ) : jBump (-x) = jBump x := by
  simp [jBump_apply]

/-- Normalization constant `Ĵ > 0` such that `∫ J̃ = 1` (`\label{sec:2.1}`, L226). -/
noncomputable def jHat : ℝ := (∫ x in (-1 : ℝ)..1, jBump x)⁻¹

/-- Definitional identity for `jHat`. -/
theorem jHat_def : jHat = (∫ x in (-1 : ℝ)..1, jBump x)⁻¹ := by rfl

/-- Positivity of `∫_{-1}^1 jBump x dx`. -/
theorem integral_jBump_pos : 0 < ∫ x in (-1 : ℝ)..1, jBump x := by
  have hcont : Continuous jBump := (contDiff_jBump (n := 1)).continuous
  have h0 : 0 < jBump 0 := by
    rw [jBump_eq_exp (by norm_num)]; positivity
  refine intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
    (fun x _ ↦ jBump_nonneg x) ⟨0, ⟨by norm_num, by norm_num⟩, h0⟩

/-- Strict positivity `0 < jHat`. -/
theorem jHat_pos : 0 < jHat := inv_pos.mpr integral_jBump_pos

/-- Standard compactly supported smooth mollifier `J̃` (`\label{sec:2.1}`, L220–226). -/
noncomputable def jTilde (x : ℝ) : ℝ := jHat * jBump x

/-- Function-level definitional identity for `jTilde`. -/
theorem jTilde_def : jTilde = fun x ↦ jHat * jBump x := by rfl

/-- Pointwise evaluation for `jTilde`. -/
@[simp, grind =]
theorem jTilde_apply (x : ℝ) : jTilde x = jHat * jBump x := by rfl

/-- Rescaled mollifier `J̃^δ(x) = δ⁻¹ J̃(x / δ)` (`\label{sec:2.1}`, L227). -/
noncomputable def jTildeDelta (δ x : ℝ) : ℝ := δ⁻¹ * jTilde (x / δ)

/-- Function-level definitional identity for `jTildeDelta`. -/
theorem jTildeDelta_def (δ : ℝ) : jTildeDelta δ = fun x ↦ δ⁻¹ * jTilde (x / δ) := by rfl

/-- Pointwise evaluation for `jTildeDelta`. -/
@[simp, grind =]
theorem jTildeDelta_apply (δ x : ℝ) : jTildeDelta δ x = δ⁻¹ * jTilde (x / δ) := by rfl

/-- Smoothness of `J̃` on `ℝ`. -/
theorem contDiff_jTilde {n : ℕ∞} : ContDiff ℝ n jTilde :=
  contDiff_const.mul contDiff_jBump

/-- Smoothness of `J̃^δ` on `ℝ`. -/
theorem contDiff_jTildeDelta {n : ℕ∞} (δ : ℝ) : ContDiff ℝ n (jTildeDelta δ) :=
  contDiff_const.mul (contDiff_jTilde.comp (by fun_prop))

/-- Nonnegativity of `J̃`. -/
theorem jTilde_nonneg (x : ℝ) : 0 ≤ jTilde x :=
  mul_nonneg jHat_pos.le (jBump_nonneg x)

/-- Nonnegativity of `J̃^δ` for `0 ≤ δ`. -/
theorem jTildeDelta_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : 0 ≤ jTildeDelta δ x :=
  mul_nonneg (inv_nonneg.mpr hδ) (jTilde_nonneg _)

/-- Even symmetry `J̃(-x) = J̃(x)`. -/
theorem jTilde_neg (x : ℝ) : jTilde (-x) = jTilde x := by
  rw [jTilde_apply, jBump_neg, jTilde_apply]

/-- Even symmetry `J̃^δ(-x) = J̃^δ(x)`. -/
theorem jTildeDelta_neg (δ x : ℝ) : jTildeDelta δ (-x) = jTildeDelta δ x := by
  rw [jTildeDelta_apply, neg_div, jTilde_neg, jTildeDelta_apply]

/-- Compact support of `J̃`: `J̃(x) = 0` for `|x| ≥ 1`. -/
theorem jTilde_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : jTilde x = 0 := by
  rw [jTilde_apply, jBump_eq_zero_of_one_le_abs hx, mul_zero]

/-- Compact support of `J̃^δ`: `J̃^δ(x) = 0` for `|x| ≥ δ`. -/
theorem jTildeDelta_eq_zero_of_le_abs {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|) :
    jTildeDelta δ x = 0 := by
  have h1 : 1 ≤ |x / δ| := by
    rw [abs_div, abs_of_pos hδ]; exact (one_le_div hδ).mpr hx
  rw [jTildeDelta_apply, jTilde_eq_zero_of_one_le_abs h1, mul_zero]

/-- Pointwise bound `J̃(x) ≤ Ĵ exp(-1)`. -/
theorem jTilde_le (x : ℝ) : jTilde x ≤ jHat * Real.exp (-1) :=
  mul_le_mul_of_nonneg_left (jBump_le_exp_neg_one x) jHat_pos.le

/-- Pointwise bound `J̃^δ(x) ≤ Ĵ exp(-1) / δ`. -/
theorem jTildeDelta_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    jTildeDelta δ x ≤ jHat * Real.exp (-1) / δ := by
  simpa [jTildeDelta_apply, div_eq_inv_mul, mul_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left (jTilde_le (x / δ)) (inv_nonneg.mpr hδ.le)

/-- Normalization `∫_{-1}^1 J̃(x) dx = 1`. -/
theorem intervalIntegral_jTilde : ∫ x in (-1 : ℝ)..1, jTilde x = 1 := by
  simp only [jTilde_apply, intervalIntegral.integral_const_mul, jHat_def]
  exact inv_mul_cancel₀ integral_jBump_pos.ne'

/-- Full-line integral `∫ x, J̃^δ(x) dx = 1` for `δ > 0`. -/
theorem integral_jTildeDelta {δ : ℝ} (hδ : 0 < δ) : ∫ x : ℝ, jTildeDelta δ x = 1 := by
  have hsupp : ∀ x ∉ Ioc (-δ) δ, jTildeDelta δ x = 0 := fun x hx ↦
    jTildeDelta_eq_zero_of_le_abs hδ (by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h | h
      · exact le_trans (by linarith) (neg_le_abs x)
      · exact le_trans h.le (le_abs_self x))
  have heq : ∫ x : ℝ, jTildeDelta δ x = ∫ x in (-δ)..δ, jTildeDelta δ x := by
    rw [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
    exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  rw [heq]
  simp only [jTildeDelta_apply, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_div (f := jTilde) hδ.ne']
  have h1 : (-δ) / δ = -1 := by field_simp
  have h2 : δ / δ = 1 := by field_simp
  rw [h1, h2, intervalIntegral_jTilde, smul_eq_mul, mul_one, inv_mul_cancel₀ hδ.ne']

/-- Integrability of `J̃^δ` on `ℝ` for `δ > 0`. -/
theorem integrable_jTildeDelta {δ : ℝ} (hδ : 0 < δ) : Integrable (jTildeDelta δ) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := Icc (-δ) δ) ?_).mp ?_
  · intro x hx
    by_contra hnot
    exact hx (jTildeDelta_eq_zero_of_le_abs hδ (by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h | h
      · exact le_trans (by linarith) (neg_le_abs x)
      · exact le_trans h.le (le_abs_self x)))
  · exact (contDiff_jTildeDelta (n := 1) δ).continuous.continuousOn.integrableOn_compact
      isCompact_Icc

/-! ### 2. Mollified potential `U_{ε,δ}` and SPDE drift `b` -/

/-- Mollified potential `U_{ε,δ}(x) = -(J̃^δ * g_ε⁻¹)(x)` (`\label{sec:2.1}`, L227). -/
noncomputable def uPotential (ε δ x : ℝ) : ℝ :=
  -∫ y : ℝ, jTildeDelta δ y * gEpsInv ε (x - y)

/-- Function-level definitional identity for `uPotential`. -/
theorem uPotential_def (ε δ : ℝ) :
    uPotential ε δ = fun x ↦ -∫ y : ℝ, jTildeDelta δ y * gEpsInv ε (x - y) := by rfl

/-- Pointwise evaluation for `uPotential`. -/
@[grind =]
theorem uPotential_apply (ε δ x : ℝ) :
    uPotential ε δ x = -∫ y : ℝ, jTildeDelta δ y * gEpsInv ε (x - y) := by rfl

/-- Compact-interval integral formula for `uPotential` (`0 < δ`). -/
theorem uPotential_eq_intervalIntegral {ε δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    uPotential ε δ x = -∫ y in (-δ)..δ, jTildeDelta δ y * gEpsInv ε (x - y) := by
  rw [uPotential_apply, intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
  congr 1
  refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
  have h0 : jTildeDelta δ y = 0 := jTildeDelta_eq_zero_of_le_abs hδ (by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with h | h
    · exact le_trans (by linarith) (neg_le_abs y)
    · exact le_trans h.le (le_abs_self y))
  rw [h0, zero_mul]

/-- Change-of-variables representation `U_{ε,δ}(x) = -∫ z, J̃^δ(x - z) g_ε⁻¹(z) dz`. -/
theorem uPotential_eq_integral_sub (ε δ x : ℝ) :
    uPotential ε δ x = -∫ z : ℝ, jTildeDelta δ (x - z) * gEpsInv ε z := by
  rw [uPotential_apply]
  congr 1
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun y ↦ jTildeDelta δ (x - y) * gEpsInv ε y) volume x
  simp only [sub_sub_cancel] at hsub
  exact hsub

/-- Odd symmetry `U_{ε,δ}(-x) = -U_{ε,δ}(x)` for all `ε, δ, x`. -/
theorem uPotential_neg (ε δ x : ℝ) : uPotential ε δ (-x) = -uPotential ε δ x := by
  rw [uPotential_apply, uPotential_apply]
  have h1 : (∫ y : ℝ, jTildeDelta δ y * gEpsInv ε (-x - y)) =
      ∫ y : ℝ, jTildeDelta δ (-y) * gEpsInv ε (-x - -y) :=
    (MeasureTheory.integral_neg_eq_self
      (fun y ↦ jTildeDelta δ y * gEpsInv ε (-x - y)) volume).symm
  have h2 : (∫ y : ℝ, jTildeDelta δ (-y) * gEpsInv ε (-x - -y)) =
      ∫ y : ℝ, -(jTildeDelta δ y * gEpsInv ε (x - y)) := by
    refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [jTildeDelta_neg, show -x - -y = -(x - y) by ring, gEpsInv_neg, mul_neg]
  rw [h1, h2, MeasureTheory.integral_neg, neg_neg]

/-- At `x = 0`, `U_{ε,δ}(0) = 0`. -/
@[simp]
theorem uPotential_zero (ε δ : ℝ) : uPotential ε δ 0 = 0 := by
  have h := uPotential_neg ε δ 0
  rw [neg_zero] at h
  linarith

private lemma uPotential_eq_intervalIntegral_box {ε δ : ℝ} (hδ : 0 < δ) {R x : ℝ}
    (hR : |x| + δ ≤ R) :
    uPotential ε δ x = -∫ z in (-R)..R, jTildeDelta δ (x - z) * gEpsInv ε z := by
  rw [uPotential_eq_integral_sub]
  have hle : -R ≤ R := by linarith [abs_nonneg x, hδ]
  rw [intervalIntegral.integral_of_le hle]
  congr 1
  refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_).symm
  have hmem : δ ≤ |x - z| := by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hz
    rcases hz with h | h
    · have hx1 : -x ≤ |x| := neg_le_abs x
      exact le_trans (by linarith) (le_abs_self (x - z))
    · have hx2 : x ≤ |x| := le_abs_self x
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self (z - x))
  rw [jTildeDelta_eq_zero_of_le_abs hδ hmem, zero_mul]

/-- SPDE nonlinear drift `b(x) = U_{ε,δ}(x) + (1 - γ) x` (`\label{eq:drift}`, L274). -/
noncomputable def drift (ε δ γ x : ℝ) : ℝ := uPotential ε δ x + (1 - γ) * x

/-- Function-level definitional identity for `drift`. -/
theorem drift_def (ε δ γ : ℝ) :
    drift ε δ γ = fun x ↦ uPotential ε δ x + (1 - γ) * x := by rfl

/-- Pointwise evaluation for `drift`. -/
@[grind =]
theorem drift_apply (ε δ γ x : ℝ) :
    drift ε δ γ x = uPotential ε δ x + (1 - γ) * x := by rfl

/-- Odd symmetry `b(-x) = -b(x)`. -/
theorem drift_neg (ε δ γ x : ℝ) : drift ε δ γ (-x) = -drift ε δ γ x := by
  simp only [drift_apply, uPotential_neg]; ring

/-- At `x = 0`, `b(0) = 0`. -/
@[simp]
theorem drift_zero (ε δ γ : ℝ) : drift ε δ γ 0 = 0 := by
  rw [drift_apply, uPotential_zero, mul_zero, add_zero]

/-! ### 3. Exact derivatives, smoothness, bounds, and §2.1 piecewise erratum -/

/-- Exact first derivative `U'_{ε,δ}(x) = -ε⁻¹ + (ε⁻¹ - ε) ∫_{-1}^1 J̃^δ(x - z) dz`
holding unconditionally for all `δ > 0`, `ε ≠ 0`. -/
theorem hasDerivAt_uPotential {ε δ : ℝ} (hε : ε ≠ 0) (hδ : 0 < δ) (x₀ : ℝ) :
    HasDerivAt (uPotential ε δ)
      (-ε⁻¹ + (ε⁻¹ - ε) * ∫ z in (-1 : ℝ)..1, jTildeDelta δ (x₀ - z)) x₀ := by
  let R : ℝ := |x₀| + δ + 2
  have hR1 : (1 : ℝ) ≤ R := by linarith [abs_nonneg x₀, hδ]
  have hRneg : -R ≤ -1 := by linarith
  have hRpos : -R ≤ R := by linarith
  have hloc : uPotential ε δ =ᶠ[𝓝 x₀]
      fun x ↦ -∫ z in (-R)..R, jTildeDelta δ (x - z) * gEpsInv ε z := by
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    have hRx : |x| + δ ≤ R := by
      have := abs_sub_abs_le_abs_sub x x₀
      rw [Metric.mem_ball, Real.dist_eq] at hx
      linarith
    exact uPotential_eq_intervalIntegral_box hδ hRx
  rw [hloc.hasDerivAt_iff]
  let φ : ℝ → ℝ → ℝ := fun x z ↦ jTildeDelta δ (x - z) * gEpsInv ε z
  let φ' : ℝ → ℝ → ℝ := fun x z ↦ deriv (jTildeDelta δ) (x - z) * gEpsInv ε z
  have hj_cd : ContDiff ℝ 1 (jTildeDelta δ) := contDiff_jTildeDelta δ
  have hj_deriv_cont : Continuous (deriv (jTildeDelta δ)) := hj_cd.continuous_deriv le_rfl
  obtain ⟨Mφ', hMφ'⟩ : ∃ C : ℝ, ∀ x ∈ Metric.closedBall x₀ 1, ∀ z ∈ uIcc (-R) R,
      ‖φ' x z‖ ≤ C := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖φ' p.1 p.2‖) :=
      ((hj_deriv_cont.comp (continuous_fst.sub continuous_snd)).mul
        ((continuous_gEpsInv hε).comp continuous_snd)).norm
    obtain ⟨m, hm⟩ := (isCompact_closedBall x₀ 1 |>.prod isCompact_uIcc).exists_isMaxOn
      (s := Metric.closedBall x₀ 1 ×ˢ uIcc (-R) R)
      ⟨(x₀, -R), Metric.mem_closedBall_self zero_le_one, left_mem_uIcc⟩ hcont.continuousOn
    exact ⟨‖φ' m.1 m.2‖, fun x hx z hz ↦ hm.2 (mk_mem_prod hx hz)⟩
  have hdiff := _root_.intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (F := φ) (F' := φ') (a := -R) (b := R) (x₀ := x₀) (bound := fun _ ↦ Mφ')
    (Eventually.of_forall fun x ↦
      ((hj_cd.continuous.comp (continuous_const.sub continuous_id)).mul
        (continuous_gEpsInv hε)).aestronglyMeasurable)
    (((hj_cd.continuous.comp (continuous_const.sub continuous_id)).mul
      (continuous_gEpsInv hε)).continuousOn.intervalIntegrable)
    (hj_deriv_cont.comp (continuous_const.sub continuous_id) |>.mul
      (continuous_gEpsInv hε)).aestronglyMeasurable
    (Eventually.of_forall fun z hz ↦ fun x hx ↦
      hMφ' x (Metric.ball_subset_closedBall hx) z (uIoc_subset_uIcc hz))
    intervalIntegrable_const
    (Eventually.of_forall fun z _ x _ ↦ by
      have hd := (hj_cd.differentiable one_ne_zero (x - z)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub_const z)
      simpa [φ, φ', mul_comm] using hd.mul_const (gEpsInv ε z))
  refine hdiff.2.neg.congr_deriv ?_
  let ψ : ℝ → ℝ := fun z ↦ jTildeDelta δ (x₀ - z)
  let ψ' : ℝ → ℝ := fun z ↦ -deriv (jTildeDelta δ) (x₀ - z)
  have hψ_deriv : ∀ z : ℝ, HasDerivAt ψ (ψ' z) z := fun z ↦ by
    have hd := (hj_cd.differentiable one_ne_zero (x₀ - z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_sub x₀)
    exact hd.congr_deriv (by dsimp [ψ']; ring)
  have hψ_cont : Continuous ψ := hj_cd.continuous.comp (continuous_const.sub continuous_id)
  have hψ'_cont : Continuous ψ' :=
    (hj_deriv_cont.comp (continuous_const.sub continuous_id)).neg
  have hψR0 : ψ R = 0 := jTildeDelta_eq_zero_of_le_abs hδ (by
    have h1 : δ ≤ R - x₀ := by linarith [le_abs_self x₀, neg_le_abs x₀]
    have h2 : |x₀ - R| = R - x₀ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith)
  have hψnegR0 : ψ (-R) = 0 := jTildeDelta_eq_zero_of_le_abs hδ (by
    have h1 : δ ≤ x₀ + R := by linarith [neg_le_abs x₀]
    have h2 : |x₀ - (-R)| = x₀ + R := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
    linarith)
  have hψ_int : ∀ a b : ℝ, IntervalIntegrable ψ volume a b := fun a b ↦
    hψ_cont.continuousOn.intervalIntegrable
  have hint_v : ∀ (v : ℝ → ℝ) (a b : ℝ), Continuous v →
      IntervalIntegrable (fun z ↦ ψ' z * v z) volume a b := fun v a b hv ↦
    (hψ'_cont.mul hv).continuousOn.intervalIntegrable
  have hsplit : (∫ z in (-R)..R, ψ' z * gEpsInv ε z) =
      (∫ z in (-R)..(-1 : ℝ), ψ' z * gEpsInv ε z) +
      ((∫ z in (-1 : ℝ)..1, ψ' z * gEpsInv ε z) +
       (∫ z in (1 : ℝ)..R, ψ' z * gEpsInv ε z)) := by
    have hi1 := hint_v _ (-R) (-1) (continuous_gEpsInv hε)
    have hi2 := hint_v _ (-1) 1 (continuous_gEpsInv hε)
    have hi3 := hint_v _ 1 R (continuous_gEpsInv hε)
    rw [intervalIntegral.integral_add_adjacent_intervals hi2 hi3,
      intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3)]
  have hibp1 : ∫ z in (-R)..(-1 : ℝ), ψ' z * gEpsInv ε z =
      ψ (-1) * (-ε) - ε⁻¹ * ∫ z in (-R)..(-1 : ℝ), ψ z := by
    let g1 : ℝ → ℝ := fun z ↦ z / ε - ε + ε⁻¹
    have hcongr : EqOn (fun z ↦ ψ' z * gEpsInv ε z) (fun z ↦ ψ' z * g1 z) (uIcc (-R) (-1)) := by
      intro z hz
      rw [uIcc_of_le hRneg] at hz
      have hz1 : z ≤ -1 := hz.2
      simp [gEpsInv_apply, g1, (by linarith : ¬(1 : ℝ) ≤ z), not_lt.mpr hz1]
    rw [intervalIntegral.integral_congr hcongr]
    have hg1_deriv : ∀ z ∈ uIcc (-R) (-1 : ℝ), HasDerivAt g1 ε⁻¹ z := fun z _ ↦ by
      simpa [g1, one_div] using (((hasDerivAt_id z).div_const ε).sub_const ε).add_const ε⁻¹
    have hibp := intervalIntegral.integral_deriv_mul_eq_sub (a := -R) (b := -1)
      (u := ψ) (v := g1) (u' := ψ') (v' := fun _ ↦ ε⁻¹)
      (fun z _ ↦ hψ_deriv z) hg1_deriv hψ'_cont.continuousOn.intervalIntegrable
      continuousOn_const.intervalIntegrable
    have hadd := intervalIntegral.integral_add (f := fun z ↦ ψ' z * g1 z)
      (g := fun z ↦ ψ z * ε⁻¹) (hint_v g1 (-R) (-1) (by fun_prop))
      ((hψ_cont.mul continuous_const).continuousOn.intervalIntegrable)
    have heq_sub : ∫ z in (-R)..(-1 : ℝ), ψ' z * g1 z =
        ψ (-1) * g1 (-1) - ψ (-R) * g1 (-R) - ∫ z in (-R)..(-1 : ℝ), ψ z * ε⁻¹ := by
      linarith
    rw [heq_sub, hψnegR0, zero_mul, sub_zero,
      show g1 (-1) = -ε by dsimp [g1]; field_simp; ring,
      intervalIntegral.integral_mul_const, mul_comm (∫ z in (-R)..(-1 : ℝ), ψ z) ε⁻¹]
  have hibp2 : ∫ z in (-1 : ℝ)..1, ψ' z * gEpsInv ε z =
      ψ 1 * ε - ψ (-1) * (-ε) - ε * ∫ z in (-1 : ℝ)..1, ψ z := by
    let g2 : ℝ → ℝ := fun z ↦ ε * z
    have hcongr : EqOn (fun z ↦ ψ' z * gEpsInv ε z) (fun z ↦ ψ' z * g2 z) (uIcc (-1) 1) := by
      intro z hz
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
      simp only [gEpsInv_apply, g2]
      split_ifs with h1 h2
      · have hz1 : z = 1 := by linarith [hz.2]
        subst hz1; field_simp; ring
      · rfl
      · have hz1 : z = -1 := by linarith [hz.1, not_lt.1 h2]
        subst hz1; field_simp; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hg2_deriv : ∀ z ∈ uIcc (-1 : ℝ) 1, HasDerivAt g2 ε z := fun z _ ↦ by
      simpa [g2] using (hasDerivAt_id z).const_mul ε
    have hibp := intervalIntegral.integral_deriv_mul_eq_sub (a := -1) (b := 1)
      (u := ψ) (v := g2) (u' := ψ') (v' := fun _ ↦ ε)
      (fun z _ ↦ hψ_deriv z) hg2_deriv hψ'_cont.continuousOn.intervalIntegrable
      continuousOn_const.intervalIntegrable
    have hadd := intervalIntegral.integral_add (f := fun z ↦ ψ' z * g2 z)
      (g := fun z ↦ ψ z * ε) (hint_v g2 (-1) 1 (by fun_prop))
      ((hψ_cont.mul continuous_const).continuousOn.intervalIntegrable)
    have heq_sub : ∫ z in (-1 : ℝ)..1, ψ' z * g2 z =
        ψ 1 * g2 1 - ψ (-1) * g2 (-1) - ∫ z in (-1 : ℝ)..1, ψ z * ε := by
      linarith
    rw [heq_sub, show g2 1 = ε by simp [g2], show g2 (-1) = -ε by simp [g2],
      intervalIntegral.integral_mul_const, mul_comm (∫ z in (-1 : ℝ)..1, ψ z) ε]
  have hibp3 : ∫ z in (1 : ℝ)..R, ψ' z * gEpsInv ε z =
      -ψ 1 * ε - ε⁻¹ * ∫ z in (1 : ℝ)..R, ψ z := by
    let g3 : ℝ → ℝ := fun z ↦ z / ε + ε - ε⁻¹
    have hcongr : EqOn (fun z ↦ ψ' z * gEpsInv ε z) (fun z ↦ ψ' z * g3 z) (uIcc 1 R) := by
      intro z hz
      rw [uIcc_of_le hR1] at hz
      simp [gEpsInv_apply, g3, hz.1]
    rw [intervalIntegral.integral_congr hcongr]
    have hg3_deriv : ∀ z ∈ uIcc (1 : ℝ) R, HasDerivAt g3 ε⁻¹ z := fun z _ ↦ by
      simpa [g3, one_div] using (((hasDerivAt_id z).div_const ε).add_const ε).sub_const ε⁻¹
    have hibp := intervalIntegral.integral_deriv_mul_eq_sub (a := 1) (b := R)
      (u := ψ) (v := g3) (u' := ψ') (v' := fun _ ↦ ε⁻¹)
      (fun z _ ↦ hψ_deriv z) hg3_deriv hψ'_cont.continuousOn.intervalIntegrable
      continuousOn_const.intervalIntegrable
    have hadd := intervalIntegral.integral_add (f := fun z ↦ ψ' z * g3 z)
      (g := fun z ↦ ψ z * ε⁻¹) (hint_v g3 1 R (by fun_prop))
      ((hψ_cont.mul continuous_const).continuousOn.intervalIntegrable)
    have heq_sub : ∫ z in (1 : ℝ)..R, ψ' z * g3 z =
        ψ R * g3 R - ψ 1 * g3 1 - ∫ z in (1 : ℝ)..R, ψ z * ε⁻¹ := by
      linarith
    rw [heq_sub, hψR0, zero_mul, zero_sub,
      show g3 1 = ε by dsimp [g3]; field_simp; ring,
      intervalIntegral.integral_mul_const, mul_comm (∫ z in (1 : ℝ)..R, ψ z) ε⁻¹]
    ring
  have hψ_full : (∫ z in (-R)..(-1 : ℝ), ψ z) +
      ((∫ z in (-1 : ℝ)..1, ψ z) + (∫ z in (1 : ℝ)..R, ψ z)) = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hψ_int (-1) 1) (hψ_int 1 R),
      intervalIntegral.integral_add_adjacent_intervals (hψ_int (-R) (-1))
        ((hψ_int (-1) 1).trans (hψ_int 1 R)),
      intervalIntegral.integral_of_le hRpos]
    have hsupp_box : ∫ z in Ioc (-R) R, ψ z = ∫ z : ℝ, ψ z := by
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
      have hmem : δ ≤ |x₀ - z| := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hz
        rcases hz with h | h
        · have : R + x₀ ≤ x₀ - z := by linarith
          have : δ ≤ x₀ - z := by linarith [neg_le_abs x₀]
          exact this.trans (le_abs_self _)
        · have : z - x₀ ≥ δ := by linarith [le_abs_self x₀]
          exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      exact jTildeDelta_eq_zero_of_le_abs hδ hmem
    rw [hsupp_box, MeasureTheory.integral_sub_left_eq_self (jTildeDelta δ) volume x₀,
      integral_jTildeDelta hδ]
  have hneg_eq : -(∫ z in (-R)..R, φ' x₀ z) = ∫ z in (-R)..R, ψ' z * gEpsInv ε z := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    dsimp [φ', ψ']
    ring
  rw [hneg_eq, hsplit, hibp1, hibp2, hibp3]
  have hsplit_ψ : ∫ z in (-R)..(-1 : ℝ), ψ z =
      1 - (∫ z in (-1 : ℝ)..1, ψ z) - (∫ z in (1 : ℝ)..R, ψ z) := by linarith
  rw [hsplit_ψ]
  ring

/-- `deriv` identity for `uPotential`. -/
theorem deriv_uPotential_eq {ε δ : ℝ} (hε : ε ≠ 0) (hδ : 0 < δ) (x : ℝ) :
    deriv (uPotential ε δ) x =
      -ε⁻¹ + (ε⁻¹ - ε) * ∫ z in (-1 : ℝ)..1, jTildeDelta δ (x - z) :=
  (hasDerivAt_uPotential hε hδ x).deriv

/-- Derivative bounds `-ε⁻¹ ≤ U'_{ε,δ}(x) ≤ -ε` for `0 < ε ≤ 1`, `δ > 0`. -/
theorem deriv_uPotential_mem_Icc {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (x : ℝ) :
    deriv (uPotential ε δ) x ∈ Icc (-ε⁻¹) (-ε) := by
  rw [deriv_uPotential_eq hε.ne' hδ x]
  have hj_cont : Continuous (fun z : ℝ ↦ jTildeDelta δ (x - z)) :=
    (contDiff_jTildeDelta (n := 1) δ).continuous.comp (continuous_const.sub continuous_id)
  have hnonneg : 0 ≤ ∫ z in (-1 : ℝ)..1, jTildeDelta δ (x - z) :=
    intervalIntegral.integral_nonneg (by norm_num) fun z _ ↦ jTildeDelta_nonneg hδ.le _
  have hle_one : ∫ z in (-1 : ℝ)..1, jTildeDelta δ (x - z) ≤ 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hle_full : ∫ z in Ioc (-1 : ℝ) 1, jTildeDelta δ (x - z) ≤
        ∫ z : ℝ, jTildeDelta δ (x - z) := by
      refine MeasureTheory.setIntegral_le_integral ?_ ?_
      · exact (integrable_jTildeDelta hδ).comp_sub_left x
      · exact Eventually.of_forall fun z ↦ jTildeDelta_nonneg hδ.le _
    refine hle_full.trans_eq ?_
    rw [MeasureTheory.integral_sub_left_eq_self (jTildeDelta δ) volume x, integral_jTildeDelta hδ]
  have hcoeff : 0 ≤ ε⁻¹ - ε := by
    rw [sub_nonneg]; exact hε1.trans ((one_le_inv₀ hε).mpr hε1)
  constructor <;> nlinarith

/-- Truncated CDF helper `δ₁(x)` (`\label{sec:2.1}`, L229). -/
noncomputable def delta1 (δ x : ℝ) : ℝ :=
  ∫ y in (-δ)..(x - 1), jTildeDelta δ y

/-- Function-level definitional identity for `delta1`. -/
theorem delta1_def (δ : ℝ) :
    delta1 δ = fun x ↦ ∫ y in (-δ)..(x - 1), jTildeDelta δ y := by rfl

/-- Pointwise evaluation for `delta1`. -/
@[simp, grind =]
theorem delta1_apply (δ x : ℝ) :
    delta1 δ x = ∫ y in (-δ)..(x - 1), jTildeDelta δ y := by rfl

/-- Truncated CDF helper `δ₂(x)` (`\label{sec:2.1}`, L230). -/
noncomputable def delta2 (δ x : ℝ) : ℝ :=
  ∫ y in (-δ)..(x + 1), jTildeDelta δ y

/-- Function-level definitional identity for `delta2`. -/
theorem delta2_def (δ : ℝ) :
    delta2 δ = fun x ↦ ∫ y in (-δ)..(x + 1), jTildeDelta δ y := by rfl

/-- Pointwise evaluation for `delta2`. -/
@[simp, grind =]
theorem delta2_apply (δ x : ℝ) :
    delta2 δ x = ∫ y in (-δ)..(x + 1), jTildeDelta δ y := by rfl

/-- For `0 < δ ≤ 1`, the paper's 5-branch piecewise formula for `U'_{ε,δ}(x)` (L234–241) holds
exact. -/
theorem deriv_uPotential_piecewise_of_delta_le_one {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (x : ℝ) :
    deriv (uPotential ε δ) x =
      if 1 + δ ≤ x then -ε⁻¹
      else if 1 - δ < x then -ε * (1 - delta1 δ x) - ε⁻¹ * delta1 δ x
      else if -1 + δ ≤ x then -ε
      else if -1 - δ < x then -ε * delta2 δ x - ε⁻¹ * (1 - delta2 δ x)
      else -ε⁻¹ := by
  rw [deriv_uPotential_eq hε.ne' hδ x]
  have hcov : ∫ z in (-1 : ℝ)..1, jTildeDelta δ (x - z) =
      ∫ y in (x - 1)..(x + 1), jTildeDelta δ y := by
    have h := intervalIntegral.integral_comp_sub_left (f := jTildeDelta δ) (a := -1) (b := 1) x
    simpa [sub_neg_eq_add] using h
  rw [hcov]
  have hj_cont : Continuous (jTildeDelta δ) := (contDiff_jTildeDelta (n := 1) δ).continuous
  have hzero_on : ∀ a b : ℝ, (∀ y ∈ uIcc a b, jTildeDelta δ y = 0) →
      ∫ y in a..b, jTildeDelta δ y = 0 := fun a b h ↦
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun y hy ↦ h y (uIoc_subset_uIcc hy))
  have hj_int : ∀ a b : ℝ, IntervalIntegrable (jTildeDelta δ) volume a b := fun a b ↦
    hj_cont.continuousOn.intervalIntegrable
  have hfull : ∫ y in (-δ)..δ, jTildeDelta δ y = 1 := by
    rw [← integral_jTildeDelta hδ, intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    refine jTildeDelta_eq_zero_of_le_abs hδ ?_
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with h | h
    · exact le_trans (by linarith) (neg_le_abs y)
    · exact le_trans h.le (le_abs_self y)
  split_ifs with h1 h2 h3 h4
  · have h0 : ∫ y in (x - 1)..(x + 1), jTildeDelta δ y = 0 := by
      refine hzero_on _ _ fun y hy ↦ jTildeDelta_eq_zero_of_le_abs hδ ?_
      rw [uIcc_of_le (by linarith)] at hy
      exact le_trans (by linarith [hy.1]) (le_abs_self y)
    rw [h0, mul_zero, add_zero]
  · have hx1 : x < 1 + δ := not_le.1 h1
    have hsplit_main : ∫ y in (x - 1)..(x + 1), jTildeDelta δ y =
        (∫ y in (x - 1)..δ, jTildeDelta δ y) + ∫ y in δ..(x + 1), jTildeDelta δ y :=
      (intervalIntegral.integral_add_adjacent_intervals (hj_int _ _) (hj_int _ _)).symm
    have htail : ∫ y in δ..(x + 1), jTildeDelta δ y = 0 := by
      refine hzero_on _ _ fun y hy ↦ jTildeDelta_eq_zero_of_le_abs hδ ?_
      rw [uIcc_of_le (by linarith)] at hy
      exact le_trans hy.1 (le_abs_self y)
    have hdelta1 : (∫ y in (-δ)..(x - 1), jTildeDelta δ y) +
        (∫ y in (x - 1)..δ, jTildeDelta δ y) = 1 := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hj_int _ _) (hj_int _ _), hfull]
    have heq_int : ∫ y in (x - 1)..(x + 1), jTildeDelta δ y = 1 - delta1 δ x := by
      rw [delta1_apply]; linarith
    rw [heq_int]; ring
  · have hx2 : x ≤ 1 - δ := not_lt.1 h2
    have h1a : ∫ y in (x - 1)..(-δ), jTildeDelta δ y = 0 := by
      refine hzero_on _ _ fun y hy ↦ jTildeDelta_eq_zero_of_le_abs hδ ?_
      rw [uIcc_of_le (by linarith)] at hy
      exact le_trans (by linarith [hy.2]) (neg_le_abs y)
    have h1b : ∫ y in δ..(x + 1), jTildeDelta δ y = 0 := by
      refine hzero_on _ _ fun y hy ↦ jTildeDelta_eq_zero_of_le_abs hδ ?_
      rw [uIcc_of_le (by linarith)] at hy
      exact le_trans hy.1 (le_abs_self y)
    have hsplit_mid : ∫ y in (x - 1)..(x + 1), jTildeDelta δ y =
        (∫ y in (x - 1)..(-δ), jTildeDelta δ y) +
        ((∫ y in (-δ)..δ, jTildeDelta δ y) + ∫ y in δ..(x + 1), jTildeDelta δ y) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hj_int _ _) (hj_int _ _),
        intervalIntegral.integral_add_adjacent_intervals (hj_int _ _) (hj_int _ _)]
    rw [hsplit_mid, h1a, h1b, hfull, zero_add, add_zero, mul_one]
    ring
  · have hx3 : x < -1 + δ := not_le.1 h3
    have h1a : ∫ y in (x - 1)..(-δ), jTildeDelta δ y = 0 := by
      refine hzero_on _ _ fun y hy ↦ jTildeDelta_eq_zero_of_le_abs hδ ?_
      rw [uIcc_of_le (by linarith)] at hy
      exact le_trans (by linarith [hy.2]) (neg_le_abs y)
    have hsplit_left : ∫ y in (x - 1)..(x + 1), jTildeDelta δ y =
        (∫ y in (x - 1)..(-δ), jTildeDelta δ y) + ∫ y in (-δ)..(x + 1), jTildeDelta δ y :=
      (intervalIntegral.integral_add_adjacent_intervals (hj_int _ _) (hj_int _ _)).symm
    have heq_int : ∫ y in (x - 1)..(x + 1), jTildeDelta δ y = delta2 δ x := by
      rw [delta2_apply]; linarith
    rw [heq_int]; ring
  · have hx4 : x ≤ -1 - δ := not_lt.1 h4
    have h0 : ∫ y in (x - 1)..(x + 1), jTildeDelta δ y = 0 := by
      refine hzero_on _ _ fun y hy ↦ jTildeDelta_eq_zero_of_le_abs hδ ?_
      rw [uIcc_of_le (by linarith)] at hy
      exact le_trans (by linarith [hy.2]) (neg_le_abs y)
    rw [h0, mul_zero, add_zero]

/-- Case-1 erratum witness (L234–241): the 5-branch piecewise formula for `U'_{ε,δ}` fails when
`δ > 1` (concretely at `ε = 1/2`, `δ = 2`, `x = 0`), because the two transition regions overlap. -/
theorem not_deriv_uPotential_piecewise_at_two :
    let ε : ℝ := 1 / 2
    let δ : ℝ := 2
    let x : ℝ := 0
    deriv (uPotential ε δ) x ≠
      if 1 + δ ≤ x then -ε⁻¹
      else if 1 - δ < x then -ε * (1 - delta1 δ x) - ε⁻¹ * delta1 δ x
      else if -1 + δ ≤ x then -ε
      else if -1 - δ < x then -ε * delta2 δ x - ε⁻¹ * (1 - delta2 δ x)
      else -ε⁻¹ := by
  intro ε δ x
  have hε : ε ≠ 0 := by norm_num [ε]
  have hδ : 0 < δ := by norm_num [δ]
  have hc1 : ¬ (1 + δ ≤ x) := by norm_num [δ, x]
  have hc2 : 1 - δ < x := by norm_num [δ, x]
  simp only [hc1, hc2, ↓reduceIte]
  rw [deriv_uPotential_eq hε hδ x]
  have hcov : ∫ z in (-1 : ℝ)..1, jTildeDelta δ (x - z) =
      ∫ y in (-1 : ℝ)..1, jTildeDelta δ y := by
    have h := intervalIntegral.integral_comp_sub_left (f := jTildeDelta δ) (a := -1) (b := 1) x
    simpa [x] using h
  rw [hcov]
  have hj_cont : Continuous (jTildeDelta δ) := (contDiff_jTildeDelta (n := 1) δ).continuous
  have hj_int : ∀ a b : ℝ, IntervalIntegrable (jTildeDelta δ) volume a b := fun a b ↦
    hj_cont.continuousOn.intervalIntegrable
  have hfull : ∫ y in (-2 : ℝ)..2, jTildeDelta δ y = 1 := by
    rw [← integral_jTildeDelta hδ, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    refine jTildeDelta_eq_zero_of_le_abs hδ ?_
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with h | h
    · exact le_trans (by norm_num [δ]; linarith) (neg_le_abs y)
    · exact le_trans (by norm_num [δ]; exact h.le) (le_abs_self y)
  have hsplit : (∫ y in (-2 : ℝ)..(-1 : ℝ), jTildeDelta δ y) +
      ((∫ y in (-1 : ℝ)..1, jTildeDelta δ y) +
       ∫ y in (1 : ℝ)..2, jTildeDelta δ y) = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hj_int _ _) (hj_int _ _),
      intervalIntegral.integral_add_adjacent_intervals (hj_int _ _) (hj_int _ _)]
    exact hfull
  have htail_pos : 0 < ∫ y in (1 : ℝ)..2, jTildeDelta δ y := by
    refine intervalIntegral.integral_pos (by norm_num) hj_cont.continuousOn
      (fun y _ ↦ jTildeDelta_nonneg hδ.le y) ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hj_pos : 0 < jBump ((3 / 2 : ℝ) / δ) := by
      rw [jBump_eq_exp (by norm_num [δ])]
      positivity
    simpa [jTildeDelta_apply, jTilde_apply] using mul_pos (inv_pos.mpr hδ) (mul_pos jHat_pos hj_pos)
  have h1d : 1 - delta1 δ x = (∫ y in (-1 : ℝ)..1, jTildeDelta δ y) +
      ∫ y in (1 : ℝ)..2, jTildeDelta δ y := by
    dsimp [delta1, δ, x] at hsplit ⊢
    norm_num at *
    linarith
  have hneq : -ε⁻¹ + (ε⁻¹ - ε) * ∫ y in (-1 : ℝ)..1, jTildeDelta δ y <
      -ε * (1 - delta1 δ x) - ε⁻¹ * delta1 δ x := by
    rw [show -ε * (1 - delta1 δ x) - ε⁻¹ * delta1 δ x =
        -ε⁻¹ + (ε⁻¹ - ε) * (1 - delta1 δ x) by ring, h1d]
    have hcoeff : 0 < ε⁻¹ - ε := by norm_num [ε]
    nlinarith
  linarith

/-- Smoothness (`C^∞`) of the mollified potential `U_{ε,δ}` on `ℝ` for `ε ≠ 0, δ > 0`. -/
theorem contDiff_uPotential {ε δ : ℝ} (hε : ε ≠ 0) (hδ : 0 < δ) {n : ℕ∞} :
    ContDiff ℝ n (uPotential ε δ) := by
  suffices hinf : ContDiff ℝ ∞ (uPotential ε δ) from
    hinf.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_uPotential hε hδ x).differentiableAt, ?_⟩
  let F : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..t, jTildeDelta δ y
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (jTildeDelta δ t) t := fun t ↦ by
    have hj_cont : Continuous (jTildeDelta δ) := (contDiff_jTildeDelta (n := 1) δ).continuous
    exact intervalIntegral.integral_hasDerivAt_right (hj_cont.continuousOn.intervalIntegrable)
      (hj_cont.stronglyMeasurableAtFilter _ _) hj_cont.continuousAt
  have hF_inf : ContDiff ℝ ∞ F := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t ↦ (hF_deriv t).differentiableAt, ?_⟩
    have hder : deriv F = jTildeDelta δ := funext fun t ↦ (hF_deriv t).deriv
    rw [hder]
    exact contDiff_jTildeDelta δ
  have hderiv_eq : deriv (uPotential ε δ) =
      fun x ↦ -ε⁻¹ + (ε⁻¹ - ε) * (F (x + 1) - F (x - 1)) := by
    ext x
    rw [deriv_uPotential_eq hε hδ x]
    have hcov : ∫ z in (-1 : ℝ)..1, jTildeDelta δ (x - z) =
        ∫ y in (x - 1)..(x + 1), jTildeDelta δ y := by
      have h := intervalIntegral.integral_comp_sub_left (f := jTildeDelta δ) (a := -1) (b := 1) x
      simpa [sub_neg_eq_add] using h
    have hj_int : ∀ a b : ℝ, IntervalIntegrable (jTildeDelta δ) volume a b := fun a b ↦
      (contDiff_jTildeDelta (n := 1) δ).continuous.continuousOn.intervalIntegrable
    have hsub : ∫ y in (x - 1)..(x + 1), jTildeDelta δ y = F (x + 1) - F (x - 1) := by
      dsimp [F]
      linarith [intervalIntegral.integral_add_adjacent_intervals (hj_int 0 (x - 1))
        (hj_int (x - 1) (x + 1))]
    rw [hcov, hsub]
  rw [hderiv_eq]
  exact contDiff_const.add (contDiff_const.mul
    ((hF_inf.comp (by fun_prop)).sub (hF_inf.comp (by fun_prop))))

/-- Exact second derivative of `U_{ε,δ}`: `U''_{ε,δ}(x) = (ε⁻¹ - ε) (J̃^δ(x + 1) - J̃^δ(x - 1))`. -/
theorem hasDerivAt_deriv_uPotential {ε δ : ℝ} (hε : ε ≠ 0) (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (deriv (uPotential ε δ))
      ((ε⁻¹ - ε) * (jTildeDelta δ (x + 1) - jTildeDelta δ (x - 1))) x := by
  let F : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..t, jTildeDelta δ y
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (jTildeDelta δ t) t := fun t ↦ by
    have hj_cont : Continuous (jTildeDelta δ) := (contDiff_jTildeDelta (n := 1) δ).continuous
    exact intervalIntegral.integral_hasDerivAt_right (hj_cont.continuousOn.intervalIntegrable)
      (hj_cont.stronglyMeasurableAtFilter _ _) hj_cont.continuousAt
  have hderiv_eq : deriv (uPotential ε δ) =
      fun t ↦ -ε⁻¹ + (ε⁻¹ - ε) * (F (t + 1) - F (t - 1)) := by
    ext t
    rw [deriv_uPotential_eq hε hδ t]
    have hcov : ∫ z in (-1 : ℝ)..1, jTildeDelta δ (t - z) =
        ∫ y in (t - 1)..(t + 1), jTildeDelta δ y := by
      have h := intervalIntegral.integral_comp_sub_left (f := jTildeDelta δ) (a := -1) (b := 1) t
      simpa [sub_neg_eq_add] using h
    have hj_int : ∀ a b : ℝ, IntervalIntegrable (jTildeDelta δ) volume a b := fun a b ↦
      (contDiff_jTildeDelta (n := 1) δ).continuous.continuousOn.intervalIntegrable
    have hsub : ∫ y in (t - 1)..(t + 1), jTildeDelta δ y = F (t + 1) - F (t - 1) := by
      dsimp [F]
      linarith [intervalIntegral.integral_add_adjacent_intervals (hj_int 0 (t - 1))
        (hj_int (t - 1) (t + 1))]
    rw [hcov, hsub]
  rw [hderiv_eq]
  have hd1 := (hF_deriv (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
  have hd2 := (hF_deriv (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)
  simpa using ((hd1.sub hd2).const_mul (ε⁻¹ - ε)).const_add (-ε⁻¹)

/-- Uniform second-derivative bound `|U''_{ε,δ}(x)| ≤ jHat * exp(-1) * (ε⁻¹ - ε) / δ` for
`0 < ε ≤ 1`, `δ > 0`. -/
theorem abs_deriv_deriv_uPotential_le {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (x : ℝ) :
    |deriv (deriv (uPotential ε δ)) x| ≤
      jHat * Real.exp (-1) * (ε⁻¹ - ε) / δ := by
  rw [(hasDerivAt_deriv_uPotential hε.ne' hδ x).deriv, abs_mul]
  have hcoeff : 0 ≤ ε⁻¹ - ε := by
    rw [sub_nonneg]; exact hε1.trans ((one_le_inv₀ hε).mpr hε1)
  have h1 : jTildeDelta δ (x + 1) ∈ Icc 0 (jHat * Real.exp (-1) / δ) :=
    ⟨jTildeDelta_nonneg hδ.le _, jTildeDelta_le hδ _⟩
  have h2 : jTildeDelta δ (x - 1) ∈ Icc 0 (jHat * Real.exp (-1) / δ) :=
    ⟨jTildeDelta_nonneg hδ.le _, jTildeDelta_le hδ _⟩
  have hdiff : |jTildeDelta δ (x + 1) - jTildeDelta δ (x - 1)| ≤ jHat * Real.exp (-1) / δ :=
    abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  rw [abs_of_nonneg hcoeff]
  calc (ε⁻¹ - ε) * |jTildeDelta δ (x + 1) - jTildeDelta δ (x - 1)|
      ≤ (ε⁻¹ - ε) * (jHat * Real.exp (-1) / δ) := mul_le_mul_of_nonneg_left hdiff hcoeff
    _ = jHat * Real.exp (-1) * (ε⁻¹ - ε) / δ := by ring

/-- Global Lipschitz bound `|U_{ε,δ}(x) - U_{ε,δ}(y)| ≤ ε⁻¹ * |x - y|` for `0 < ε ≤ 1`,
`0 < δ`. -/
theorem abs_uPotential_sub_le {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (x y : ℝ) :
    |uPotential ε δ x - uPotential ε δ y| ≤ ε⁻¹ * |x - y| := by
  have hbd : ∀ t : ℝ, ‖deriv (uPotential ε δ) t‖ ≤ ε⁻¹ := fun t ↦ by
    have hm := deriv_uPotential_mem_Icc hε hε1 hδ t
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨hm.1, hm.2.trans ?_⟩
    linarith [inv_pos.mpr hε]
  have hd : ∀ t : ℝ, HasDerivAt (uPotential ε δ) (deriv (uPotential ε δ) t) t := fun t ↦
    (hasDerivAt_uPotential hε.ne' hδ t).congr_deriv (deriv_uPotential_eq hε.ne' hδ t).symm
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
      (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ hbd t) convex_univ trivial trivial

/-- Dissipativity / monotonicity bound `(x - y) * (U_{ε,δ}(x) - U_{ε,δ}(y)) ≤ -ε * (x - y)²` for
`0 < ε ≤ 1`, `0 < δ`. -/
theorem mul_uPotential_sub_le {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (x y : ℝ) :
    (x - y) * (uPotential ε δ x - uPotential ε δ y) ≤ -ε * (x - y) ^ 2 := by
  wlog hyx : y ≤ x with H
  · have hxy : x ≤ y := le_of_not_ge hyx
    have h := H hε hε1 hδ y x hxy
    nlinarith
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (uPotential ε δ) (deriv (uPotential ε δ)) hlt
    (contDiff_uPotential (n := 1) hε.ne' hδ).continuous.continuousOn
    fun t _ ↦
      (hasDerivAt_uPotential hε.ne' hδ t).congr_deriv (deriv_uPotential_eq hε.ne' hδ t).symm
  have hle : (uPotential ε δ x - uPotential ε δ y) / (x - y) ≤ -ε := by
    rw [← hc]; exact (deriv_uPotential_mem_Icc hε hε1 hδ c).2
  have hpos : 0 < x - y := sub_pos.mpr hlt
  nlinarith [(div_le_iff₀ hpos).1 hle]

/-- Smoothness (`C^∞`) of the SPDE drift `b` on `ℝ` for `ε ≠ 0, δ > 0`. -/
theorem contDiff_drift {ε δ γ : ℝ} (hε : ε ≠ 0) (hδ : 0 < δ) {n : ℕ∞} :
    ContDiff ℝ n (drift ε δ γ) :=
  (contDiff_uPotential hε hδ).add (by fun_prop)

/-- Exact first derivative `b'(x) = U'_{ε,δ}(x) + (1 - γ)`. -/
theorem hasDerivAt_drift {ε δ γ : ℝ} (hε : ε ≠ 0) (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (drift ε δ γ) (deriv (uPotential ε δ) x + (1 - γ)) x := by
  have hd1 := ((contDiff_uPotential (n := 1) hε hδ).differentiable one_ne_zero x).hasDerivAt
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - γ) * t) (1 - γ) x := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul (1 - γ)
  rw [drift_def]
  exact hd1.add hd2

/-- `deriv` formula for `drift`. -/
theorem deriv_drift_eq {ε δ γ : ℝ} (hε : ε ≠ 0) (hδ : 0 < δ) (x : ℝ) :
    deriv (drift ε δ γ) x = deriv (uPotential ε δ) x + (1 - γ) :=
  (hasDerivAt_drift hε hδ x).deriv

/-- Derivative bounds `1 - γ - ε⁻¹ ≤ b'(x) ≤ 1 - γ - ε` for `0 < ε ≤ 1, δ > 0`. -/
theorem deriv_drift_mem_Icc {ε δ γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (x : ℝ) :
    deriv (drift ε δ γ) x ∈ Icc (1 - γ - ε⁻¹) (1 - γ - ε) := by
  rw [deriv_drift_eq hε.ne' hδ x]
  have hm := deriv_uPotential_mem_Icc hε hε1 hδ x
  constructor <;> linarith [hm.1, hm.2]

/-- Second derivative of `drift` equals the second derivative of `uPotential`. -/
theorem deriv_deriv_drift_eq {ε δ γ : ℝ} (hε : ε ≠ 0) (hδ : 0 < δ) (x : ℝ) :
    deriv (deriv (drift ε δ γ)) x = deriv (deriv (uPotential ε δ)) x := by
  have heq : deriv (drift ε δ γ) = fun t ↦ deriv (uPotential ε δ) t + (1 - γ) :=
    funext fun t ↦ deriv_drift_eq hε hδ t
  rw [heq, ((hasDerivAt_deriv_uPotential hε hδ x).add_const (1 - γ)).deriv,
    (hasDerivAt_deriv_uPotential hε hδ x).deriv]

/-- Global Lipschitz bound `|b x - b y| ≤ (ε⁻¹ + |1 - γ|) * |x - y|` for `0 < ε ≤ 1, δ > 0`. -/
theorem abs_drift_sub_le {ε δ γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (x y : ℝ) :
    |drift ε δ γ x - drift ε δ γ y| ≤ (ε⁻¹ + |1 - γ|) * |x - y| := by
  simp only [drift_apply]
  calc |uPotential ε δ x + (1 - γ) * x - (uPotential ε δ y + (1 - γ) * y)|
      = |(uPotential ε δ x - uPotential ε δ y) + (1 - γ) * (x - y)| := by ring_nf
    _ ≤ |uPotential ε δ x - uPotential ε δ y| + |(1 - γ) * (x - y)| := abs_add_le _ _
    _ ≤ ε⁻¹ * |x - y| + |1 - γ| * |x - y| := by
        rw [abs_mul]; gcongr; exact abs_uPotential_sub_le hε hε1 hδ x y
    _ = (ε⁻¹ + |1 - γ|) * |x - y| := by ring

/-- Dissipativity bound `(x - y) * (b x - b y) ≤ (1 - γ - ε) * (x - y)²` (`0 < ε ≤ 1, δ > 0`). -/
theorem mul_drift_sub_le {ε δ γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (x y : ℝ) :
    (x - y) * (drift ε δ γ x - drift ε δ γ y) ≤ (1 - γ - ε) * (x - y) ^ 2 := by
  simp only [drift_apply]
  have h := mul_uPotential_sub_le hε hε1 hδ x y
  nlinarith

/-- One-sided energy bound `x * b x ≤ (1 - γ - ε) * x²` (hence `≤ (1 - γ + ε⁻¹) * x²`) for
`0 < ε ≤ 1, δ > 0`. -/
theorem self_mul_drift_le {ε δ γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (x : ℝ) :
    x * drift ε δ γ x ≤ (1 - γ - ε) * x ^ 2 := by
  have h := mul_drift_sub_le (γ := γ) hε hε1 hδ x 0
  simpa only [sub_zero, drift_zero] using h

/-! ### 4. Heat kernels `ρ_M`, `\tilde{ρ}`, covariance `\mathcal{K}`, and Hilbert space operators -/

/-- Periodic-domain heat kernel `ρ_M(x, y)` on `[-M, M]` (`\label{sec:2.1}`, L256). -/
noncomputable def rhoM (M ρ x y : ℝ) : ℝ :=
  (8 * M * π * ρ) ^ (-(1 / 2 : ℝ)) *
    ∑' n : ℤ, (Real.exp (-(4 * M * (n : ℝ) + y - x) ^ 2 / (16 * M ^ 2 * ρ)) -
      Real.exp (-(4 * M * (n : ℝ) + y + x) ^ 2 / (16 * M ^ 2 * ρ)))

/-- Definitional identity for `rhoM`. -/
theorem rhoM_def (M ρ : ℝ) :
    rhoM M ρ = fun x y ↦ (8 * M * π * ρ) ^ (-(1 / 2 : ℝ)) *
      ∑' n : ℤ, (Real.exp (-(4 * M * (n : ℝ) + y - x) ^ 2 / (16 * M ^ 2 * ρ)) -
        Real.exp (-(4 * M * (n : ℝ) + y + x) ^ 2 / (16 * M ^ 2 * ρ))) := by rfl

/-- Pointwise evaluation for `rhoM`. -/
@[simp, grind =]
theorem rhoM_apply (M ρ x y : ℝ) :
    rhoM M ρ x y = (8 * M * π * ρ) ^ (-(1 / 2 : ℝ)) *
      ∑' n : ℤ, (Real.exp (-(4 * M * (n : ℝ) + y - x) ^ 2 / (16 * M ^ 2 * ρ)) -
        Real.exp (-(4 * M * (n : ℝ) + y + x) ^ 2 / (16 * M ^ 2 * ρ))) := by rfl

/-- Dirichlet heat kernel `\tilde{ρ}(x, y)` on `[0, 1]` (`\label{eq:2.5}`, L282). -/
noncomputable def rhoTilde (ρ x y : ℝ) : ℝ :=
  (4 * π * ρ) ^ (-(1 / 2 : ℝ)) *
    ∑' n : ℤ, (Real.exp (-(2 * (n : ℝ) + y - x) ^ 2 / (4 * ρ)) -
      Real.exp (-(2 * (n : ℝ) + y + x) ^ 2 / (4 * ρ)))

/-- Function-level definitional identity for `rhoTilde`. -/
theorem rhoTilde_def (ρ : ℝ) :
    rhoTilde ρ = fun x y ↦ (4 * π * ρ) ^ (-(1 / 2 : ℝ)) *
      ∑' n : ℤ, (Real.exp (-(2 * (n : ℝ) + y - x) ^ 2 / (4 * ρ)) -
        Real.exp (-(2 * (n : ℝ) + y + x) ^ 2 / (4 * ρ))) := by rfl

/-- Pointwise evaluation for `rhoTilde`. -/
@[grind =]
theorem rhoTilde_apply (ρ x y : ℝ) :
    rhoTilde ρ x y = (4 * π * ρ) ^ (-(1 / 2 : ℝ)) *
      ∑' n : ℤ, (Real.exp (-(2 * (n : ℝ) + y - x) ^ 2 / (4 * ρ)) -
        Real.exp (-(2 * (n : ℝ) + y + x) ^ 2 / (4 * ρ))) := by rfl

private lemma rhoTilde_of_nonpos {ρ : ℝ} (hρ : ρ ≤ 0) (x y : ℝ) : rhoTilde ρ x y = 0 := by
  rw [rhoTilde_apply]
  rcases eq_or_lt_of_le hρ with rfl | hneg
  · simp
  · have h4 : 4 * π * ρ < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    have hrpow : (4 * π * ρ) ^ (-(1 / 2 : ℝ)) = 0 := by
      rw [Real.rpow_def_of_neg h4, neg_mul, Real.cos_neg,
        show (1 / 2 : ℝ) * π = π / 2 by ring, Real.cos_pi_div_two, mul_zero]
    rw [hrpow, zero_mul]

private lemma summable_exp_neg_shift_sq_div {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) :
    Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + a) ^ 2 / (4 * ρ)) := by
  have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-(a / 2)) hρ
  refine h.congr fun n ↦ ?_
  simp only [pow_zero, one_mul, sub_neg_eq_add]
  congr 1
  field_simp
  ring

/-- Spatial symmetry `\tilde{ρ}(x, y) = \tilde{ρ}(y, x)`. -/
theorem rhoTilde_symm (ρ x y : ℝ) : rhoTilde ρ x y = rhoTilde ρ y x := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [rhoTilde_of_nonpos hρ, rhoTilde_of_nonpos hρ]
  · simp only [rhoTilde_apply]
    congr 1
    have h1 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y - x) ^ 2 / (4 * ρ)) := by
      simpa [add_sub_assoc] using summable_exp_neg_shift_sq_div hρ (y - x)
    have h2 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y + x) ^ 2 / (4 * ρ)) := by
      simpa [add_assoc] using summable_exp_neg_shift_sq_div hρ (y + x)
    have h3 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + x - y) ^ 2 / (4 * ρ)) := by
      simpa [add_sub_assoc] using summable_exp_neg_shift_sq_div hρ (x - y)
    have h4 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + x + y) ^ 2 / (4 * ρ)) := by
      simpa [add_assoc] using summable_exp_neg_shift_sq_div hρ (x + y)
    rw [h1.tsum_sub h2, h3.tsum_sub h4]
    congr 1
    · refine ((Equiv.neg ℤ).tsum_eq
        (fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y - x) ^ 2 / (4 * ρ)))).symm.trans ?_
      refine tsum_congr fun n ↦ ?_
      simp only [Equiv.neg_apply, Int.cast_neg]
      congr 2; ring
    · refine tsum_congr fun n ↦ ?_
      congr 2; ring

/-- Dirichlet boundary vanishing `\tilde{ρ}(0, y) = 0`. -/
@[simp]
theorem rhoTilde_zero_left (ρ y : ℝ) : rhoTilde ρ 0 y = 0 := by
  simp [rhoTilde_apply]

/-- Dirichlet boundary vanishing `\tilde{ρ}(x, 0) = 0`. -/
@[simp]
theorem rhoTilde_zero_right (ρ x : ℝ) : rhoTilde ρ x 0 = 0 := by
  rw [rhoTilde_symm, rhoTilde_zero_left]

/-- Colored noise covariance kernel `\mathcal{K}(x, y) = ∫₀¹ \tilde{ρ}(x, z) \tilde{ρ}(z, y) dz`
(`\label{eq:noisecova}`, L291). -/
noncomputable def kKernel (ρ x y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, rhoTilde ρ x z * rhoTilde ρ z y

/-- Function-level definitional identity for `kKernel`. -/
theorem kKernel_def (ρ : ℝ) :
    kKernel ρ = fun x y ↦ ∫ z in (0 : ℝ)..1, rhoTilde ρ x z * rhoTilde ρ z y := by rfl

/-- Pointwise evaluation for `kKernel`. -/
@[simp, grind =]
theorem kKernel_apply (ρ x y : ℝ) :
    kKernel ρ x y = ∫ z in (0 : ℝ)..1, rhoTilde ρ x z * rhoTilde ρ z y := by rfl

/-- Symmetry `\mathcal{K}(x, y) = \mathcal{K}(y, x)`. -/
theorem kKernel_symm (ρ x y : ℝ) : kKernel ρ x y = kKernel ρ y x := by
  simp only [kKernel_apply]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [rhoTilde_symm ρ x z, rhoTilde_symm ρ z y, mul_comm]

/-- Canonical state space `L²((0, 1))` for SPDE `(2.4)` (`\label{sec:2.2}`, L420). -/
abbrev StateSpace : Type := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))

/-- Canonical Dirichlet sine orthonormal basis `e_k(x) = √2 sin((k + 1) π x)` indexed by
`k : ℕ` (`0`-indexed, so index `k` corresponds to the paper's `k + 1`). -/
noncomputable abbrev sineBasis : HilbertBasis ℕ ℝ StateSpace :=
  TauCeti.PDE.unitIntervalSineHilbertBasis

/-- Dirichlet Laplacian eigenvalue `((k + 1) π)²` of `-Δ` on `sineBasis k`. -/
noncomputable def dirichletEig (k : ℕ) : ℝ := (((k : ℝ) + 1) * π) ^ 2

/-- Definitional identity for `dirichletEig`. -/
theorem dirichletEig_def : dirichletEig = fun k : ℕ ↦ (((k : ℝ) + 1) * π) ^ 2 := by rfl

/-- Pointwise evaluation for `dirichletEig`. -/
@[simp, grind =]
theorem dirichletEig_apply (k : ℕ) : dirichletEig k = (((k : ℝ) + 1) * π) ^ 2 := by rfl

/-- Strict positivity `0 < dirichletEig k`. -/
theorem dirichletEig_pos (k : ℕ) : 0 < dirichletEig k := by
  rw [dirichletEig_apply]; positivity

/-- Nonnegativity `0 ≤ dirichletEig k`. -/
theorem dirichletEig_nonneg (k : ℕ) : 0 ≤ dirichletEig k := (dirichletEig_pos k).le

/-- Lower bound `π² ≤ dirichletEig k`. -/
theorem pi_sq_le_dirichletEig (k : ℕ) : π ^ 2 ≤ dirichletEig k := by
  rw [dirichletEig_apply, mul_pow]
  have h1 : 1 ≤ ((k : ℝ) + 1) ^ 2 := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  nlinarith [sq_nonneg π]

/-- Half-power covariance operator `Q_ρ^{1/2}` on `StateSpace` (`\label{eq:ope}`, L424). -/
noncomputable def qHalfOp (ρ : ℝ) : StateSpace →L[ℝ] StateSpace :=
  sineBasis.spectralMultiplier (fun k ↦ Real.exp (-dirichletEig k * max ρ 0))
    ⟨1, fun k ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have h1 := dirichletEig_nonneg k
      have h2 := le_max_right ρ 0
      nlinarith⟩

/-- Definitional identity for `qHalfOp`. -/
theorem qHalfOp_def (ρ : ℝ) :
    qHalfOp ρ =
      sineBasis.spectralMultiplier (fun k ↦ Real.exp (-dirichletEig k * max ρ 0))
        ⟨1, fun k ↦ by
          rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          have h1 := dirichletEig_nonneg k
          have h2 := le_max_right ρ 0
          nlinarith⟩ := by rfl

/-- Pointwise action on basis vectors `Q_ρ^{1/2} e_k = exp(-(k+1)² π² ρ) e_k` for `0 ≤ ρ`. -/
@[simp]
theorem qHalfOp_apply_basis {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    qHalfOp ρ (sineBasis k) = Real.exp (-dirichletEig k * ρ) • sineBasis k := by
  rw [qHalfOp_def, HilbertBasis.spectralMultiplier_apply_basis, max_eq_left hρ]

/-- Covariance operator `Q_ρ = Q_ρ^{1/2} ∘ Q_ρ^{1/2}` on `StateSpace` (`\label{sec:2.2}`, L434). -/
noncomputable def qOp (ρ : ℝ) : StateSpace →L[ℝ] StateSpace := qHalfOp (2 * ρ)

/-- Definitional identity for `qOp`. -/
theorem qOp_def (ρ : ℝ) : qOp ρ = qHalfOp (2 * ρ) := by rfl

/-- Pointwise action on basis vectors `Q_ρ e_k = exp(-2 (k+1)² π² ρ) e_k` for `0 ≤ ρ`. -/
@[simp]
theorem qOp_apply_basis {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    qOp ρ (sineBasis k) = Real.exp (-2 * dirichletEig k * ρ) • sineBasis k := by
  rw [qOp_def, qHalfOp_apply_basis (by linarith)]
  congr 2; ring

/-- Composition identity `Q_ρ^{1/2} ∘ Q_ρ^{1/2} = Q_ρ` for `0 ≤ ρ`. -/
theorem qHalfOp_comp_qHalfOp {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (qHalfOp ρ).comp (qHalfOp ρ) = qOp ρ := by
  rw [qOp_def, qHalfOp_def, qHalfOp_def, HilbertBasis.spectralMultiplier_comp]
  refine sineBasis.spectralMultiplier_congr _ _ fun k ↦ ?_
  rw [max_eq_left hρ, max_eq_left (by linarith : 0 ≤ 2 * ρ), ← Real.exp_add]
  congr 1; ring

/-- Cameron–Martin space `\mathcal{H}_ρ` (`\label{sec:2.2}`, L439). -/
def InCameronMartinSpace (ρ : ℝ) (φ : StateSpace) : Prop :=
  Summable fun k : ℕ ↦ Real.exp (2 * dirichletEig k * ρ) * (sineBasis.repr φ k) ^ 2

/-- Membership characterization for `InCameronMartinSpace`. -/
@[simp, grind =]
theorem inCameronMartinSpace_iff (ρ : ℝ) (φ : StateSpace) :
    InCameronMartinSpace ρ φ ↔
      Summable fun k : ℕ ↦ Real.exp (2 * dirichletEig k * ρ) * (sineBasis.repr φ k) ^ 2 :=
  Iff.rfl

/-- Cameron–Martin squared norm `‖φ‖_{\mathcal{H}_ρ}² = ‖Q_ρ^{-1/2} φ‖_{L²}²` (L439). -/
noncomputable def cameronMartinNormSq (ρ : ℝ) (φ : StateSpace) : ℝ :=
  ∑' k : ℕ, Real.exp (2 * dirichletEig k * ρ) * (sineBasis.repr φ k) ^ 2

/-- Definitional identity for `cameronMartinNormSq`. -/
theorem cameronMartinNormSq_def (ρ : ℝ) (φ : StateSpace) : cameronMartinNormSq ρ φ =
    ∑' k : ℕ, Real.exp (2 * dirichletEig k * ρ) * (sineBasis.repr φ k) ^ 2 := by rfl

/-- Cameron–Martin inner product `⟪φ, ψ⟫_{\mathcal{H}_ρ} = ⟪Q_ρ^{-1/2} φ, Q_ρ^{-1/2} ψ⟫_{L²}`. -/
noncomputable def cameronMartinInner (ρ : ℝ) (φ ψ : StateSpace) : ℝ :=
  ∑' k : ℕ, Real.exp (2 * dirichletEig k * ρ) * sineBasis.repr φ k * sineBasis.repr ψ k

/-- Definitional identity for `cameronMartinInner`. -/
theorem cameronMartinInner_def (ρ : ℝ) (φ ψ : StateSpace) : cameronMartinInner ρ φ ψ =
    ∑' k : ℕ, Real.exp (2 * dirichletEig k * ρ) * sineBasis.repr φ k * sineBasis.repr ψ k := by
  rfl

/-- Trace `Tr(Q_ρ) = ∑_{k≥0} exp(-2 (k+1)² π² ρ)` (`\label{eq:trespt}`, L465). -/
noncomputable def trQ (ρ : ℝ) : ℝ := ∑' k : ℕ, Real.exp (-2 * dirichletEig k * ρ)

/-- Definitional identity for `trQ`. -/
theorem trQ_def (ρ : ℝ) : trQ ρ = ∑' k : ℕ, Real.exp (-2 * dirichletEig k * ρ) := by rfl

/-- Pointwise function `(Q_{∂ρ}^{1/2} e_{k+1})(x) = √2 exp(-(k+1)² π² ρ) (k+1) π cos((k+1) π x)`
(`\label{sec:2.2}`, L454). -/
noncomputable def qPartialHalfVec (ρ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.exp (-dirichletEig k * ρ) * (((k : ℝ) + 1) * π) *
    Real.cos (((k : ℝ) + 1) * π * x)

/-- Definitional identity for `qPartialHalfVec`. -/
theorem qPartialHalfVec_def (ρ : ℝ) (k : ℕ) : qPartialHalfVec ρ k = fun x ↦
    Real.sqrt 2 * Real.exp (-dirichletEig k * ρ) * (((k : ℝ) + 1) * π) *
      Real.cos (((k : ℝ) + 1) * π * x) := by rfl

/-- Pointwise evaluation for `qPartialHalfVec`. -/
@[simp, grind =]
theorem qPartialHalfVec_apply (ρ : ℝ) (k : ℕ) (x : ℝ) : qPartialHalfVec ρ k x =
    Real.sqrt 2 * Real.exp (-dirichletEig k * ρ) * (((k : ℝ) + 1) * π) *
      Real.cos (((k : ℝ) + 1) * π * x) := by rfl

/-- Hilbert–Schmidt norm square `‖Q_{∂ρ}^{1/2}‖₂² := ∑_{k≥1} ‖Q_{∂ρ}^{1/2} e_k‖_{L²}²`
(L458; equals `∑_{k≥1} k² π² exp(-2 k² π² ρ)`, without the erroneous `1/2` factor of L466). -/
noncomputable def qPartialHalfNormSq (ρ : ℝ) : ℝ :=
  ∑' k : ℕ, dirichletEig k * Real.exp (-2 * dirichletEig k * ρ)

/-- Definitional identity for `qPartialHalfNormSq`. -/
theorem qPartialHalfNormSq_def (ρ : ℝ) :
    qPartialHalfNormSq ρ = ∑' k : ℕ, dirichletEig k * Real.exp (-2 * dirichletEig k * ρ) := by rfl

/-- Finite-point covariance matrix `\hat{\mathcal{K}}` with entries `\mathcal{K}(x_i, x_j)`
(`\label{lem:lowerbound}`, L398). -/
noncomputable def kHatMatrix {n : ℕ} (ρ : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ kKernel ρ (x i) (x j)

/-- Definitional identity for `kHatMatrix`. -/
theorem kHatMatrix_def {n : ℕ} (ρ : ℝ) (x : Fin n → ℝ) :
    kHatMatrix ρ x = Matrix.of fun i j ↦ kKernel ρ (x i) (x j) := by rfl

/-- Entrywise evaluation of `kHatMatrix`. -/
@[simp, grind =]
theorem kHatMatrix_apply {n : ℕ} (ρ : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    kHatMatrix ρ x i j = kKernel ρ (x i) (x j) := by rfl

/-- Real symmetry (`IsHermitian`) of `kHatMatrix ρ x`. -/
theorem isHermitian_kHatMatrix {n : ℕ} (ρ : ℝ) (x : Fin n → ℝ) :
    (kHatMatrix ρ x).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, kHatMatrix_apply, star_trivial, kKernel_symm]

/-- Smallest eigenvalue `\hat{c}(ρ)` of `\hat{\mathcal{K}}` (`\label{lem:lowerbound}`, L399). -/
noncomputable def cHat {n : ℕ} [NeZero n] (ρ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (isHermitian_kHatMatrix ρ x).eigenvaluesInc ⟨0, Fintype.card_pos⟩

/-- Definitional identity for `cHat`. -/
theorem cHat_def {n : ℕ} [NeZero n] (ρ : ℝ) (x : Fin n → ℝ) :
    cHat ρ x = (isHermitian_kHatMatrix ρ x).eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by rfl

/-- Spectral lower bound `\hat{c}(ρ) (v ⬝ᵥ v) ≤ v ⬝ᵥ \hat{\mathcal{K}} *ᵥ v` for all `v : Fin n → ℝ`
(`\label{lem:lowerbound}`, L400). -/
theorem cHat_mul_dotProduct_le {n : ℕ} [NeZero n] (ρ : ℝ) (x : Fin n → ℝ) (v : Fin n → ℝ) :
    cHat ρ x * (v ⬝ᵥ v) ≤ v ⬝ᵥ kHatMatrix ρ x *ᵥ v := by
  by_cases hv : v = 0
  · subst hv; simp
  have h := (Matrix.le_rayleighQuotient_iff (A := kHatMatrix ρ x) hv).mp
    ((isHermitian_kHatMatrix ρ x).eigenvaluesInc_zero_le_rayleighQuotient hv)
  simpa [cHat_def] using h

/-- Dissipation constant `C₁ = 2(1 - γ + ε⁻¹ + 2K)` (`\label{thm:3.2}`, L535). -/
noncomputable def c1Const (ε γ K : ℝ) : ℝ := 2 * (1 - γ + ε⁻¹ + 2 * K)

/-- Definitional identity for `c1Const`. -/
theorem c1Const_def (ε γ K : ℝ) : c1Const ε γ K = 2 * (1 - γ + ε⁻¹ + 2 * K) := by rfl

/-- Gradient dissipation constant `C₂ = 2(1 - γ - ε + 2K)` (`\label{thm:diffestima}`, L690). -/
noncomputable def c2Const (ε γ K : ℝ) : ℝ := 2 * (1 - γ - ε + 2 * K)

/-- Definitional identity for `c2Const`. -/
theorem c2Const_def (ε γ K : ℝ) : c2Const ε γ K = 2 * (1 - γ - ε + 2 * K) := by rfl

/-- Standing regime hypotheses of Section 2.1: `0 < ε ≤ 1`, `0 < δ`, `1 < γ`, `0 < K`, `0 < M`,
`0 < ρ`, `0 < T`. -/
def IsModelRegime (ε δ γ K M ρ T : ℝ) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ 1 < γ ∧ 0 < K ∧ 0 < M ∧ 0 < ρ ∧ 0 < T

/-- Characterization of `IsModelRegime`. -/
@[simp, grind =]
theorem isModelRegime_iff (ε δ γ K M ρ T : ℝ) : IsModelRegime ε δ γ K M ρ T ↔
    0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ 1 < γ ∧ 0 < K ∧ 0 < M ∧ 0 < ρ ∧ 0 < T := Iff.rfl

end

end Papers.arxiv_2510_01950
