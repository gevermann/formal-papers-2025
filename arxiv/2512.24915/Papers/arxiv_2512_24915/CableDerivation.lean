module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_24915.HyperbolicBounds
public import Papers.arxiv_2512_24915.SobolevNavier

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Cable Mechanics Derivation, Bridge Design Parameters, and Concrete Suspension Bridges

This module formalizes under standard Lean axioms the physical derivation of the classical Melan
suspension-bridge equation from coupled beam-cable static equilibrium (`arXiv:2512.24915v1`),
together with the structural suspension-bridge model, applicability and uniqueness thresholds,
and concrete suspension-bridge case studies.

## Main declarations

* `Papers.arxiv_2512_24915.deadLoadCable`, `Papers.arxiv_2512_24915.cableArcLength`,
  `Papers.arxiv_2512_24915.cableArcLength_deadLoadCable`: parabolic dead-load cable profile,
  equilibrium relation `H y''(x) = -q`, sag-span identity, and closed-form arc-length formula.
* `Papers.arxiv_2512_24915.melan_equilibrium_elimination`,
  `Papers.arxiv_2512_24915.cableElongation`,
  `Papers.arxiv_2512_24915.hasDerivAt_sqrt_elongation_integrand`,
  `Papers.arxiv_2512_24915.tendsto_sqrt_elongation_div`,
  `Papers.arxiv_2512_24915.hasDerivAt_cableElongation`,
  `Papers.arxiv_2512_24915.shallow_cable_ibp`,
  `Papers.arxiv_2512_24915.vonKarmanTension`: coupled beam-cable static equilibrium elimination,
  exact cable elongation functional, first-order asymptotic expansion and Gateaux derivative under
  the integral sign, shallow-cable integration by parts, and the Von Kármán–Biot nonlocal cable
  tension.
* `Papers.arxiv_2512_24915.SuspensionBridge`,
  `Papers.arxiv_2512_24915.SuspensionBridge.uniqueness_cond_of_sigma_cond`,
  `Papers.arxiv_2512_24915.IsClassicalMelanSol`,
  `Papers.arxiv_2512_24915.isClassicalMelanSol_iff_normalized`: suspension-bridge structural
  model, normalized coefficients `a, b, c, M, N`, live-load upper bound, necessary applicability
  conditions, sag-span uniqueness implication, and classical Melan solution equivalence.
* `Papers.arxiv_2512_24915.example61Bridge`, `Papers.arxiv_2512_24915.example62Bridge`,
  `Papers.arxiv_2512_24915.example63Bridge`: concrete suspension-bridge design schemes and
  verification/violation of the hyperbolic maximum-principle threshold and live-load bounds.

## Source correspondence

* `arXiv:2512.24915v1`, Section 1, equations `(1.1)`–`(1.4)`: `vonKarmanTension`,
  `IsClassicalMelanSol`.
* `arXiv:2512.24915v1`, Section 6, equations `(6.1)`–`(6.18)`, Remark 6.2, and Examples 6.1–6.3:
  `SuspensionBridge`, `isClassicalMelanSol_iff_normalized`, `SuspensionBridge.liveLoadBound_eq`,
  `SuspensionBridge.sigma_cond_iff_paramB`, `SuspensionBridge.uniqueness_cond_of_sigma_cond`,
  `example61Bridge`, `example62Bridge`, `example63Bridge`.
* `arXiv:2512.24915v1`, Section 8 (Appendix), equations `(8.1)`–`(8.11)`: `deadLoadCable`,
  `cableArcLength`, `cableArcLength_deadLoadCable`, `melan_equilibrium_elimination`,
  `cableElongation`, `hasDerivAt_sqrt_elongation_integrand`, `tendsto_sqrt_elongation_div`,
  `hasDerivAt_cableElongation`, `shallow_cable_ibp`.

## Formalization Notes

* In Section 6, equation `(6.10)` writes `((800 n + π^2) / (8 n)) c ≤ 80 / L^5` as the inequality
  equivalent to `(6.9)` (`((800 n + π^2) / 100) b ≤ 80 / L^4`). Since `c = (8 n / L) b`,
  substituting `b = (L / (8 n)) c` into `(6.9)` yields denominator `800 n` rather than `8 n`,
  matching `(6.6)` (`((800 n + π^2) / (800 n)) c ≤ 80 / L^5`). Both the sharp repaired equivalence
  (`SuspensionBridge.nec_cond_paramB_iff_paramC`) and a concrete witness on the modified Waal River
  bridge (`example62Bridge_nec_cond_unscaled_false`, showing `(6.9)` holds while the unscaled
  denominator `8 n` fails) are proved below. See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2512_24915

/-! ### Parabolic Dead-Load Cable Configuration and Closed-Form Arc Length -/

section DeadLoadCable

/-- Parabolic vertical configuration `y(x) = (q / (2 H)) x (L - x)` of a flexible cable of span
`L` under uniform horizontal tension `H` and uniform downward dead load `q`. -/
noncomputable def deadLoadCable (q H L x : ℝ) : ℝ :=
  q / (2 * H) * x * (L - x)

/-- Definitional unfolding of `deadLoadCable`. -/
theorem deadLoadCable_def (q H L x : ℝ) :
    deadLoadCable q H L x = q / (2 * H) * x * (L - x) := by
  rfl

/-- The parabolic dead-load cable profile vanishes at the left tower `x = 0`. -/
@[simp, grind =]
theorem deadLoadCable_zero (q H L : ℝ) : deadLoadCable q H L 0 = 0 := by
  simp [deadLoadCable_def]

/-- The parabolic dead-load cable profile vanishes at the right tower `x = L`. -/
@[simp, grind =]
theorem deadLoadCable_span (q H L : ℝ) : deadLoadCable q H L L = 0 := by
  simp [deadLoadCable_def]

/-- Symmetry of the parabolic dead-load cable profile across mid-span. -/
theorem deadLoadCable_symm (q H L x : ℝ) :
    deadLoadCable q H L (L - x) = deadLoadCable q H L x := by
  rw [deadLoadCable_def, deadLoadCable_def]
  ring

/-- Mid-span sag `y(L / 2) = q L^2 / (8 H)` of the parabolic dead-load cable. -/
theorem deadLoadCable_midpoint (q H L : ℝ) :
    deadLoadCable q H L (L / 2) = q * L ^ 2 / (8 * H) := by
  simp only [deadLoadCable_def, div_eq_mul_inv, mul_inv]
  ring

/-- Equivalence between the mid-span sag-to-span ratio `y(L / 2) / L = n` and the cable-load
ratio `q / H = 8 n / L` for `H > 0` and `L > 0`. -/
theorem deadLoadCable_sag_ratio_iff {q H L n : ℝ} (hH : 0 < H) (hL : 0 < L) :
    deadLoadCable q H L (L / 2) / L = n ↔ q / H = 8 * n / L := by
  rw [deadLoadCable_midpoint]
  have hH_ne : H ≠ 0 := hH.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  field_simp [hH_ne, hL_ne]

/-- Pointwise derivative `HasDerivAt` of `deadLoadCable q H L` at `x`. -/
theorem hasDerivAt_deadLoadCable (q H L x : ℝ) :
    HasDerivAt (deadLoadCable q H L) (q / H * (L / 2 - x)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ q / (2 * H) * (t * (L - t)))
      (q / (2 * H) * (1 * (L - x) + x * (-1))) x := by
    refine (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub L)).const_mul
      (q / (2 * H))).congr_deriv ?_
    ring
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [deadLoadCable_def, mul_assoc]
  · simp only [div_eq_mul_inv, mul_inv]
    ring

/-- First derivative `y'(x) = (q / H) (L / 2 - x)` of `deadLoadCable q H L`. -/
theorem deriv_deadLoadCable (q H L x : ℝ) :
    deriv (deadLoadCable q H L) x = q / H * (L / 2 - x) :=
  (hasDerivAt_deadLoadCable q H L x).deriv

/-- Second derivative `y''(x) = -(q / H)` of `deadLoadCable q H L`. -/
theorem iteratedDeriv_two_deadLoadCable (q H L x : ℝ) :
    iteratedDeriv 2 (deadLoadCable q H L) x = -(q / H) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd_eq : deriv (deadLoadCable q H L) = fun t ↦ q / H * (L / 2 - t) :=
    funext (deriv_deadLoadCable q H L)
  rw [hd_eq]
  have hd2 : HasDerivAt (fun t : ℝ ↦ q / H * (L / 2 - t)) (-(q / H)) x := by
    refine (((hasDerivAt_id' x).const_sub (L / 2)).const_mul (q / H)).congr_deriv ?_
    ring
  exact hd2.deriv

/-- Static dead-load cable equilibrium `H y''(x) = -q` for `H ≠ 0`. -/
theorem deadLoadCable_equilibrium {q H L : ℝ} (hH : H ≠ 0) (x : ℝ) :
    H * iteratedDeriv 2 (deadLoadCable q H L) x = -q := by
  rw [iteratedDeriv_two_deadLoadCable]
  field_simp [hH]

/-- Smoothness of the parabolic dead-load cable configuration. -/
theorem contDiff_deadLoadCable (q H L : ℝ) {k : ℕ∞} :
    ContDiff ℝ k (deadLoadCable q H L) := by
  unfold deadLoadCable
  exact (contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)

/-- The parabolic dead-load cable belongs to the Dirichlet Sobolev domain `InDomainD0 L`. -/
theorem inDomainD0_deadLoadCable (q H : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    InDomainD0 L (deadLoadCable q H L) :=
  inDomainD0_iff.mpr ⟨MemW21Icc.of_contDiffOn hL (contDiff_deadLoadCable q H L).contDiffOn,
    deadLoadCable_zero q H L, deadLoadCable_span q H L⟩

/-- Arc-length functional `L_c(y) = ∫₀^L √(1 + (y'(x))^2) dx` of a cable profile `y` on `[0, L]`. -/
noncomputable def cableArcLength (L : ℝ) (y : ℝ → ℝ) : ℝ :=
  ∫ x in 0..L, √(1 + (deriv y x) ^ 2)

/-- Definitional unfolding of `cableArcLength`. -/
theorem cableArcLength_def (L : ℝ) (y : ℝ → ℝ) :
    cableArcLength L y = ∫ x in 0..L, √(1 + (deriv y x) ^ 2) := by
  rfl

/-- Arc length of the unloaded flat profile `y = 0` over `[0, L]` equals `L`. -/
@[simp]
theorem cableArcLength_zero_right (L : ℝ) : cableArcLength L 0 = L := by
  simp [cableArcLength_def]

private lemma add_sqrt_one_add_sq_pos (t : ℝ) : 0 < t + √(1 + t ^ 2) := by
  have hsq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ √(1 + t ^ 2) := Real.sqrt_nonneg (1 + t ^ 2)
  nlinarith

private lemma neg_add_sqrt_one_add_sq_eq_inv (t : ℝ) :
    -t + √(1 + t ^ 2) = (t + √(1 + t ^ 2))⁻¹ := by
  have hpos : (t + √(1 + t ^ 2)) ≠ 0 := (add_sqrt_one_add_sq_pos t).ne'
  have hsq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  apply eq_inv_of_mul_eq_one_left
  nlinarith

private noncomputable def arcLengthPrim (t : ℝ) : ℝ :=
  t / 2 * √(1 + t ^ 2) + 1 / 2 * Real.log (t + √(1 + t ^ 2))

private lemma arcLengthPrim_neg (t : ℝ) : arcLengthPrim (-t) = -arcLengthPrim t := by
  simp only [arcLengthPrim, neg_sq, neg_add_sqrt_one_add_sq_eq_inv, Real.log_inv]
  ring

private lemma hasDerivAt_sqrt_one_add_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ √(1 + s ^ 2)) (t / √(1 + t ^ 2)) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add 1)
  refine (hsq.sqrt hpos.ne').congr_deriv ?_
  have hrt : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hrt]

private lemma hasDerivAt_arcLengthPrim (t : ℝ) :
    HasDerivAt arcLengthPrim √(1 + t ^ 2) t := by
  have hrt_pos : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrt_ne : √(1 + t ^ 2) ≠ 0 := hrt_pos.ne'
  have hsum_ne : t + √(1 + t ^ 2) ≠ 0 := (add_sqrt_one_add_sq_pos t).ne'
  have hd_sqrt : HasDerivAt (fun s : ℝ ↦ √(1 + s ^ 2)) (t / √(1 + t ^ 2)) t :=
    hasDerivAt_sqrt_one_add_sq t
  have hd1 : HasDerivAt (fun s : ℝ ↦ s / 2 * √(1 + s ^ 2))
      (1 / 2 * √(1 + t ^ 2) + t / 2 * (t / √(1 + t ^ 2))) t :=
    (((hasDerivAt_id t).div_const 2).mul hd_sqrt)
  have hd2 : HasDerivAt (fun s : ℝ ↦ 1 / 2 * Real.log (s + √(1 + s ^ 2)))
      (1 / 2 * ((1 + t / √(1 + t ^ 2)) / (t + √(1 + t ^ 2)))) t :=
    ((((hasDerivAt_id t).add hd_sqrt).log hsum_ne).const_mul (1 / 2))
  refine (hd1.add hd2).congr_deriv ?_
  have hsq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hlog_d : (1 + t / √(1 + t ^ 2)) / (t + √(1 + t ^ 2)) = 1 / √(1 + t ^ 2) := by
    field_simp [hrt_ne, hsum_ne]
    ring
  rw [hlog_d]
  field_simp [hrt_ne]
  linarith [hsq]

/-- Closed-form parabolic cable arc-length formula for `q > 0`, `H > 0`, and `L > 0`:
`L_c = (L / 2) √(1 + (L^2 / 4) (q / H)^2) +
  (H / q) log((L / 2) (q / H) + √(1 + (L^2 / 4) (q / H)^2))`. -/
theorem cableArcLength_deadLoadCable {q H L : ℝ} (hq : 0 < q) (hH : 0 < H) (hL : 0 < L) :
    cableArcLength L (deadLoadCable q H L) =
      L / 2 * √(1 + L ^ 2 / 4 * (q / H) ^ 2) +
        H / q * Real.log (L / 2 * (q / H) + √(1 + L ^ 2 / 4 * (q / H) ^ 2)) := by
  have hq_ne : q ≠ 0 := hq.ne'
  have hH_ne : H ≠ 0 := hH.ne'
  let u : ℝ → ℝ := fun x ↦ q / H * (x - L / 2)
  let F : ℝ → ℝ := fun x ↦ H / q * arcLengthPrim (u x)
  have hderiv_F : ∀ x : ℝ, HasDerivAt F √(1 + (deriv (deadLoadCable q H L) x) ^ 2) x := fun x ↦ by
    have hu : HasDerivAt u (q / H) x := by
      simpa [u] using ((hasDerivAt_id' x).sub_const (L / 2)).const_mul (q / H)
    have hcomp : HasDerivAt F (H / q * (√(1 + (u x) ^ 2) * (q / H))) x :=
      ((hasDerivAt_arcLengthPrim (u x)).comp x hu).const_mul (H / q)
    refine hcomp.congr_deriv ?_
    have hsq_eq : (u x) ^ 2 = (deriv (deadLoadCable q H L) x) ^ 2 := by
      rw [deriv_deadLoadCable]
      dsimp only [u]
      ring
    rw [hsq_eq]
    field_simp [hq_ne, hH_ne]
  have hint_cont : Continuous (fun x : ℝ ↦ √(1 + (deriv (deadLoadCable q H L) x) ^ 2)) := by
    simp_rw [deriv_deadLoadCable]
    exact Real.continuous_sqrt.comp
      (continuous_const.add ((continuous_const.mul (continuous_const.sub continuous_id)).pow 2))
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun x ↦ (hderiv_F x).continuousAt
  rw [cableArcLength_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hF_cont.continuousOn
      (fun x _ ↦ hderiv_F x) (hint_cont.continuousOn.intervalIntegrable_of_Icc hL.le)]
  set A : ℝ := L / 2 * (q / H)
  have huL : u L = A := by dsimp only [u, A]; ring
  have hu0 : u 0 = -A := by dsimp only [u, A]; ring
  have hA2 : A ^ 2 = L ^ 2 / 4 * (q / H) ^ 2 := by dsimp only [A]; ring
  dsimp only [F]
  rw [huL, hu0, arcLengthPrim_neg]
  simp only [arcLengthPrim, hA2]
  dsimp only [A]
  field_simp [hq_ne, hH_ne]
  ring

end DeadLoadCable

/-! ### Coupled Equilibrium Elimination, Cable Elongation, and Von Kármán–Biot Tension -/

section ElongationAndTension

/-- Algebraic elimination of the hanger load `px1` and dead-load cable curvature `y2` from
`H y'' = -q`, `EI w'''' = p - p₁`, and `(H + h(w)) (y'' + w'') = -q - p₁`, yielding Melan's
fundamental suspension-bridge equation `EI w'''' - (H + h(w)) w'' + (q / H) h(w) = p`. -/
theorem melan_equilibrium_elimination {EI H q hw w4 y2 w2 p px1 : ℝ} (hH : H ≠ 0)
    (h81 : H * y2 = -q) (h83 : EI * w4 = p - px1)
    (h84 : (H + hw) * (y2 + w2) = -q - px1) :
    EI * w4 - (H + hw) * w2 + q / H * hw = p := by
  have hy2 : y2 = -(q / H) := by
    field_simp [hH]
    linarith
  rw [hy2] at h84
  have hpx1 : px1 = q / H * hw - (H + hw) * w2 := by
    field_simp [hH] at h84 ⊢
    linarith
  linarith

/-- Exact cable elongation functional
`Γ(w) = ∫₀^L (√(1 + (y'(x) + w'(x))^2) - √(1 + (y'(x))^2)) dx` induced by a vertical deck
deflection `w` relative to the dead-load cable configuration `y`. -/
noncomputable def cableElongation (L : ℝ) (y w : ℝ → ℝ) : ℝ :=
  ∫ x in 0..L, (√(1 + (deriv y x + derivWithin w (Icc 0 L) x) ^ 2) - √(1 + (deriv y x) ^ 2))

/-- Definitional unfolding of `cableElongation`. -/
theorem cableElongation_def (L : ℝ) (y w : ℝ → ℝ) :
    cableElongation L y w =
      ∫ x in 0..L,
        (√(1 + (deriv y x + derivWithin w (Icc 0 L) x) ^ 2) - √(1 + (deriv y x) ^ 2)) := by
  rfl

/-- Zero vertical deflection produces zero cable elongation. -/
@[simp]
theorem cableElongation_zero_right (L : ℝ) (y : ℝ → ℝ) :
    cableElongation L y 0 = 0 := by
  simp [cableElongation_def, Pi.zero_def]

/-- For globally `C¹` profiles `y` and `w` on `[0, L]` (`0 < L`), `cableElongation L y w` equals
the arc-length difference `cableArcLength L (y + w) - cableArcLength L y`. -/
theorem cableElongation_eq_sub_cableArcLength {L : ℝ} (hL : 0 < L) {y w : ℝ → ℝ}
    (hy : ContDiff ℝ 1 y) (hw : ContDiff ℝ 1 w) :
    cableElongation L y w = cableArcLength L (fun x ↦ y x + w x) - cableArcLength L y := by
  have hcongr : EqOn
      (fun x ↦ √(1 + (deriv y x + derivWithin w (Icc 0 L) x) ^ 2) - √(1 + (deriv y x) ^ 2))
      (fun x ↦ √(1 + (deriv (fun t ↦ y t + w t) x) ^ 2) - √(1 + (deriv y x) ^ 2))
      (uIcc 0 L) := fun x hx ↦ by
    rw [uIcc_of_le hL.le] at hx
    have hdw : derivWithin w (Icc 0 L) x = deriv w x := by
      rw [← iteratedDerivWithin_one, iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hL hw hx,
        iteratedDeriv_one]
    have hdadd : deriv (fun t ↦ y t + w t) x = deriv y x + deriv w x :=
      ((hy.differentiable one_ne_zero x).hasDerivAt.add
        (hw.differentiable one_ne_zero x).hasDerivAt).deriv
    dsimp only
    rw [hdw, hdadd]
  have hc1 : Continuous (fun x ↦ √(1 + (deriv (fun t ↦ y t + w t) x) ^ 2)) :=
    Real.continuous_sqrt.comp
      (continuous_const.add (((hy.add hw).continuous_deriv le_rfl).pow 2))
  have hc2 : Continuous (fun x ↦ √(1 + (deriv y x) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add ((hy.continuous_deriv le_rfl).pow 2))
  rw [cableElongation_def, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (hc1.intervalIntegrable 0 L) (hc2.intervalIntegrable 0 L),
    ← cableArcLength_def, ← cableArcLength_def]

/-- First-order expansion derivative of the cable-elongation integrand:
`d/dε |_{ε=0} (√(1 + (ρ + ε)^2) - √(1 + ρ^2)) = ρ / √(1 + ρ^2)`. -/
theorem hasDerivAt_sqrt_elongation_integrand (ρ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ √(1 + (ρ + ε) ^ 2) - √(1 + ρ ^ 2)) (ρ / √(1 + ρ ^ 2)) 0 := by
  have hpos : 0 < 1 + (ρ + 0) ^ 2 := by positivity
  have hd_in : HasDerivAt (fun ε : ℝ ↦ 1 + (ρ + ε) ^ 2) (2 * (ρ + 0) ^ 1 * 1) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_add ρ).pow 2).const_add 1
  refine ((hd_in.sqrt hpos.ne').sub_const √(1 + ρ ^ 2)).congr_deriv ?_
  have hrt : √(1 + (ρ + 0) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [add_zero, pow_one, mul_one]
  field_simp [hrt]

/-- Asymptotic quotient limit `(√(1 + (ρ + ε)^2) - √(1 + ρ^2)) / ε → ρ / √(1 + ρ^2)` as
`ε → 0` through nonzero perturbations. -/
theorem tendsto_sqrt_elongation_div (ρ : ℝ) :
    Tendsto (fun ε : ℝ ↦ (√(1 + (ρ + ε) ^ 2) - √(1 + ρ ^ 2)) / ε)
      (𝓝[≠] 0) (𝓝 (ρ / √(1 + ρ ^ 2))) := by
  refine (hasDerivAt_sqrt_elongation_integrand ρ).tendsto_slope.congr fun ε ↦ ?_
  rw [slope_def_field]
  simp

/-- Gateaux derivative of the cable elongation functional `ε ↦ cableElongation L y (ε • w)` at
`ε = 0` under `0 < L`, `y ∈ C¹(ℝ)`, and `w ∈ C¹[0, L]`. -/
theorem hasDerivAt_cableElongation {L : ℝ} (hL : 0 < L) {y w : ℝ → ℝ}
    (hy : ContDiff ℝ 1 y) (hw : ContDiffOn ℝ 1 w (Icc 0 L)) :
    HasDerivAt (fun ε : ℝ ↦ cableElongation L y (fun x ↦ ε * w x))
      (∫ x in 0..L, derivWithin w (Icc 0 L) x * deriv y x / √(1 + (deriv y x) ^ 2)) 0 := by
  let a : ℝ → ℝ := deriv y
  let b : ℝ → ℝ := derivWithin w (Icc 0 L)
  let F : ℝ → ℝ → ℝ := fun ε x ↦ √(1 + (a x + ε * b x) ^ 2) - √(1 + (a x) ^ 2)
  let F' : ℝ → ℝ → ℝ := fun ε x ↦
    b x * (a x + ε * b x) / √(1 + (a x + ε * b x) ^ 2)
  have ha_cont : Continuous a := hy.continuous_deriv le_rfl
  have hb_cont : ContinuousOn b (Icc 0 L) := by
    dsimp only [b]
    rw [← iteratedDerivWithin_one]
    exact hw.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  have hb_uIcc : ContinuousOn b (uIcc 0 L) := by
    rwa [uIcc_of_le hL.le]
  have hF_eq : ∀ ε : ℝ, cableElongation L y (fun x ↦ ε * w x) = ∫ x in 0..L, F ε x := fun ε ↦ by
    rw [cableElongation_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hdw : derivWithin (fun t ↦ ε * w t) (Icc 0 L) x = ε * b x := by
      dsimp only [b]
      rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_one]
      exact iteratedDerivWithin_const_mul_Icc 1 L ε w x
    dsimp only [F, a]
    rw [hdw]
  have hF_cont : ∀ ε : ℝ, ContinuousOn (F ε) (uIcc 0 L) := fun ε ↦ by
    have hlin : ContinuousOn (fun x ↦ a x + ε * b x) (uIcc 0 L) :=
      ha_cont.continuousOn.add (continuousOn_const.mul hb_uIcc)
    exact (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.add (hlin.pow 2))).sub
      (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.add (ha_cont.continuousOn.pow 2)))
  have hF'0_eq : F' 0 = fun x ↦ b x * a x / √(1 + (a x) ^ 2) := by
    ext x
    simp [F']
  have hF'0_cont : ContinuousOn (F' 0) (uIcc 0 L) := by
    rw [hF'0_eq]
    refine (hb_uIcc.mul ha_cont.continuousOn).div
      (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.add (ha_cont.continuousOn.pow 2))) fun x _ ↦ ?_
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hF_diff : ∀ x ε : ℝ, HasDerivAt (fun t ↦ F t x) (F' ε x) ε := fun x ε ↦ by
    have hpos : 0 < 1 + (a x + ε * b x) ^ 2 := by positivity
    have hrt_ne : √(1 + (a x + ε * b x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ a x + t * b x) (b x) ε := by
      simpa using (((hasDerivAt_id' ε).mul_const (b x)).const_add (a x))
    have hsq : HasDerivAt (fun t : ℝ ↦ 1 + (a x + t * b x) ^ 2)
        (2 * (a x + ε * b x) ^ 1 * b x) ε :=
      (hlin.pow 2).const_add 1
    refine ((hsq.sqrt hpos.ne').sub_const √(1 + (a x) ^ 2)).congr_deriv ?_
    dsimp only [F']
    field_simp [hrt_ne]
  have hF'_bound : ∀ x ε : ℝ, ‖F' ε x‖ ≤ |b x| := fun x ε ↦ by
    set u := a x + ε * b x
    have hden_pos : 0 < √(1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hu_le : |u| ≤ √(1 + u ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hdiv_le : |u| / √(1 + u ^ 2) ≤ 1 := (div_le_one hden_pos).mpr hu_le
    rw [Real.norm_eq_abs]
    dsimp only [F']
    rw [abs_div, abs_mul, abs_of_pos hden_pos, mul_div_assoc]
    exact mul_le_of_le_one_right (abs_nonneg (b x)) hdiv_le
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀ := (0 : ℝ)) (s := Set.univ) (a := 0) (b := L) (μ := volume)
    (F := F) (F' := F') (bound := fun x ↦ |b x|)
    Filter.univ_mem
    (Eventually.of_forall fun ε ↦
      ((hF_cont ε).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hF_cont 0).intervalIntegrable
    ((hF'0_cont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun x _ ε _ ↦ hF'_bound x ε)
    hb_uIcc.abs.intervalIntegrable
    (Eventually.of_forall fun x _ ε _ ↦ hF_diff x ε)).2
  simp only [hF'0_eq] at hmain
  exact hmain.congr_of_eventuallyEq (Eventually.of_forall hF_eq)

/-- Shallow-cable integration by parts on `[0, L]`: for `0 < L`, `H ≠ 0`, `y ∈ C²[0, L]`
satisfying `H y''(x) = -q` on `[0, L]`, and `w ∈ D(K₀)` (`w(0) = w(L) = 0`),
`∫₀^L w'(x) y'(x) dx = -∫₀^L w(x) y''(x) dx = (q / H) ∫₀^L w(x) dx`. -/
theorem shallow_cable_ibp {L H q : ℝ} (hL : 0 < L) (hH : H ≠ 0) {y w : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Icc 0 L))
    (heq : ∀ x ∈ Icc 0 L, H * iteratedDerivWithin 2 y (Icc 0 L) x = -q)
    (hw : InDomainD0 L w) :
    (∫ x in 0..L, derivWithin w (Icc 0 L) x * derivWithin y (Icc 0 L) x) =
      -(∫ x in 0..L, w x * iteratedDerivWithin 2 y (Icc 0 L) x) ∧
    -(∫ x in 0..L, w x * iteratedDerivWithin 2 y (Icc 0 L) x) =
      q / H * (∫ x in 0..L, w x) := by
  obtain ⟨hw_w21, hw0, hwL⟩ := inDomainD0_iff.mp hw
  obtain ⟨hw_c1, -⟩ := memW21Icc_iff.mp hw_w21
  have hy_split := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1)
    (uniqueDiffOn_Icc hL)).mp hy
  have hy1_c1 : ContDiffOn ℝ 1 (derivWithin y (Icc 0 L)) (Icc 0 L) := by
    rw [← iteratedDerivWithin_one]
    exact hy_split.2
  have hw_cont : ContinuousOn w (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact hw_c1.continuousOn
  have hy1_cont : ContinuousOn (derivWithin y (Icc 0 L)) (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact hy1_c1.continuousOn
  have hw1_cont : ContinuousOn (derivWithin w (Icc 0 L)) (Icc 0 L) := by
    rw [← iteratedDerivWithin_one]
    exact hw_c1.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  have hy2_cont : ContinuousOn (iteratedDerivWithin 2 y (Icc 0 L)) (Icc 0 L) :=
    hy.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  have hw_deriv : ∀ x ∈ Ioo (min 0 L) (max 0 L),
      HasDerivAt w (derivWithin w (Icc 0 L) x) x := fun x hx ↦ by
    rw [min_eq_left hL.le, max_eq_right hL.le] at hx
    have hdiff : DifferentiableAt ℝ w x :=
      ((hw_c1 x (Ioo_subset_Icc_self hx)).contDiffAt
        (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hdiff.hasDerivAt
  have hy1_deriv : ∀ x ∈ Ioo (min 0 L) (max 0 L),
      HasDerivAt (derivWithin y (Icc 0 L)) (iteratedDerivWithin 2 y (Icc 0 L) x) x := fun x hx ↦ by
    rw [min_eq_left hL.le, max_eq_right hL.le] at hx
    have hdiff : DifferentiableAt ℝ (derivWithin y (Icc 0 L)) x :=
      ((hy1_c1 x (Ioo_subset_Icc_self hx)).contDiffAt
        (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero
    rw [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one,
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hdiff.hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hw_cont hy1_cont hw_deriv hy1_deriv
    (hw1_cont.intervalIntegrable_of_Icc hL.le)
    (hy2_cont.intervalIntegrable_of_Icc hL.le)
  rw [hw0, hwL, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  refine ⟨by linarith, ?_⟩
  have hcongr : EqOn (fun x ↦ w x * iteratedDerivWithin 2 y (Icc 0 L) x)
      (fun x ↦ -(q / H) * w x) (uIcc 0 L) := fun x hx ↦ by
    rw [uIcc_of_le hL.le] at hx
    have hy2x : iteratedDerivWithin 2 y (Icc 0 L) x = -(q / H) := by
      have h := heq x hx
      field_simp [hH] at h ⊢
      linarith
    dsimp only
    rw [hy2x]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  ring

/-- Specialization of `shallow_cable_ibp` to `deadLoadCable q H L`. -/
theorem shallow_cable_ibp_deadLoadCable {L H q : ℝ} (hL : 0 < L) (hH : H ≠ 0) {w : ℝ → ℝ}
    (hw : InDomainD0 L w) :
    (∫ x in 0..L, derivWithin w (Icc 0 L) x * derivWithin (deadLoadCable q H L) (Icc 0 L) x) =
      q / H * (∫ x in 0..L, w x) := by
  have hibp := shallow_cable_ibp hL hH (contDiff_deadLoadCable q H L).contDiffOn
    (fun x hx ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hL (contDiff_deadLoadCable q H L) hx]
      exact deadLoadCable_equilibrium hH x) hw
  exact hibp.1.trans hibp.2

/-- Von Kármán–Biot linearized additional horizontal cable tension
`h(w) = (Ec Ac / Lc) (q / H) ∫₀^L w(x) dx`. -/
noncomputable def vonKarmanTension (Ec Ac Lc q H L : ℝ) (w : ℝ → ℝ) : ℝ :=
  Ec * Ac / Lc * (q / H) * ∫ x in 0..L, w x

/-- Definitional unfolding of `vonKarmanTension`. -/
theorem vonKarmanTension_def (Ec Ac Lc q H L : ℝ) (w : ℝ → ℝ) :
    vonKarmanTension Ec Ac Lc q H L w = Ec * Ac / Lc * (q / H) * ∫ x in 0..L, w x := by
  rfl

/-- `vonKarmanTension` vanishes at zero deflection. -/
@[simp]
theorem vonKarmanTension_zero (Ec Ac Lc q H L : ℝ) :
    vonKarmanTension Ec Ac Lc q H L 0 = 0 := by
  simp [vonKarmanTension_def]

/-- Product identity `(q / H) * vonKarmanTension Ec Ac Lc q H L w =
(q^2 / H^2) (Ec Ac / Lc) ∫₀^L w(x) dx`. -/
theorem q_div_H_mul_vonKarmanTension (Ec Ac Lc q H L : ℝ) (w : ℝ → ℝ) :
    q / H * vonKarmanTension Ec Ac Lc q H L w =
      q ^ 2 / H ^ 2 * (Ec * Ac / Lc) * ∫ x in 0..L, w x := by
  rw [vonKarmanTension_def, ← div_pow]
  ring

/-- Substitution of `vonKarmanTension` into `melan_equilibrium_elimination` yields the classical
nonlocal Melan equation. -/
theorem melan_classical_substitution {EI Ec Ac Lc H q L w4 y2 w2 p px1 : ℝ} {w : ℝ → ℝ}
    (hH : H ≠ 0) (h81 : H * y2 = -q) (h83 : EI * w4 = p - px1)
    (h84 : (H + vonKarmanTension Ec Ac Lc q H L w) * (y2 + w2) = -q - px1) :
    EI * w4 - (H + vonKarmanTension Ec Ac Lc q H L w) * w2 +
      q ^ 2 / H ^ 2 * (Ec * Ac / Lc) * (∫ x in 0..L, w x) = p := by
  rw [← q_div_H_mul_vonKarmanTension]
  exact melan_equilibrium_elimination hH h81 h83 h84

end ElongationAndTension

/-! ### Suspension-Bridge Parameters, Threshold Equivalences, and Classical Melan Solutions -/

section BridgeParameters

/-- Structural and material parameter bundle of a single-span suspension bridge with main span
`L`, deck flexural rigidity `EI`, horizontal dead-load cable tension `H`, dead load `q`, cable
elastic modulus `Ec`, cable cross-sectional area `Ac`, dead-load cable length `Lc`, and sag-span
ratio `n` linked by `q / H = 8 n / L`. -/
@[ext]
structure SuspensionBridge where
  /-- Main span length between towers. -/
  L : ℝ
  /-- Flexural rigidity of the bridge deck. -/
  EI : ℝ
  /-- Horizontal cable tension under dead load. -/
  H : ℝ
  /-- Distributed downward dead load per unit horizontal length. -/
  q : ℝ
  /-- Elastic modulus of the sustaining cable. -/
  Ec : ℝ
  /-- Cross-sectional area of the sustaining cable. -/
  Ac : ℝ
  /-- Length of the sustaining cable under dead load. -/
  Lc : ℝ
  /-- Design sag-span ratio of the sustaining cable. -/
  n : ℝ
  /-- Positivity of the main span `L`. -/
  hL : 0 < L
  /-- Positivity of the flexural rigidity `EI`. -/
  hEI : 0 < EI
  /-- Positivity of the horizontal tension `H`. -/
  hH : 0 < H
  /-- Positivity of the dead load `q`. -/
  hq : 0 < q
  /-- Positivity of the cable elastic modulus `Ec`. -/
  hEc : 0 < Ec
  /-- Positivity of the cable cross-sectional area `Ac`. -/
  hAc : 0 < Ac
  /-- Positivity of the cable length `Lc`. -/
  hLc : 0 < Lc
  /-- Positivity of the sag-span ratio `n`. -/
  hn : 0 < n
  /-- Engineering sag-span relation `q / H = 8 n / L`. -/
  hsag : q / H = 8 * n / L

/-- For any `B : SuspensionBridge`, the mid-span sag-to-span ratio of `deadLoadCable` equals
`B.n`. -/
theorem SuspensionBridge.deadLoadCable_sag_ratio (B : SuspensionBridge) :
    deadLoadCable B.q B.H B.L (B.L / 2) / B.L = B.n :=
  (deadLoadCable_sag_ratio_iff B.hH B.hL).mpr B.hsag

/-- Normalized linear tension-to-rigidity coefficient `a = H / EI`. -/
noncomputable def SuspensionBridge.paramA (B : SuspensionBridge) : ℝ :=
  B.H / B.EI

/-- Definitional unfolding of `SuspensionBridge.paramA`. -/
theorem SuspensionBridge.paramA_def (B : SuspensionBridge) : B.paramA = B.H / B.EI := by
  rfl

/-- Normalized nonlinear cable-stiffness coefficient `b = (q / H) (Ec Ac / EI) (1 / Lc)`. -/
noncomputable def SuspensionBridge.paramB (B : SuspensionBridge) : ℝ :=
  B.q / B.H * (B.Ec * B.Ac / B.EI) * (1 / B.Lc)

/-- Definitional unfolding of `SuspensionBridge.paramB`. -/
theorem SuspensionBridge.paramB_def (B : SuspensionBridge) :
    B.paramB = B.q / B.H * (B.Ec * B.Ac / B.EI) * (1 / B.Lc) := by
  rfl

/-- Normalized nonlocal restoring coefficient `c = (q / H)^2 (Ec Ac / EI) (1 / Lc)`. -/
noncomputable def SuspensionBridge.paramC (B : SuspensionBridge) : ℝ :=
  (B.q / B.H) ^ 2 * (B.Ec * B.Ac / B.EI) * (1 / B.Lc)

/-- Definitional unfolding of `SuspensionBridge.paramC`. -/
theorem SuspensionBridge.paramC_def (B : SuspensionBridge) :
    B.paramC = (B.q / B.H) ^ 2 * (B.Ec * B.Ac / B.EI) * (1 / B.Lc) := by
  rfl

/-- Reference maximum vertical deck displacement amplitude `λ = L / 100`. -/
noncomputable def SuspensionBridge.deckAmplitude (B : SuspensionBridge) : ℝ :=
  B.L / 100

/-- Definitional unfolding of `SuspensionBridge.deckAmplitude`. -/
theorem SuspensionBridge.deckAmplitude_def (B : SuspensionBridge) :
    B.deckAmplitude = B.L / 100 := by
  rfl

/-- Shifted second-order operator coefficient `M = a + 2 b λ L / π`. -/
noncomputable def SuspensionBridge.paramM (B : SuspensionBridge) : ℝ :=
  B.paramA + 2 * B.paramB * B.deckAmplitude * B.L / Real.pi

/-- Definitional unfolding of `SuspensionBridge.paramM`. -/
theorem SuspensionBridge.paramM_def (B : SuspensionBridge) :
    B.paramM = B.paramA + 2 * B.paramB * B.deckAmplitude * B.L / Real.pi := by
  rfl

/-- Shifted nonlocal operator coefficient `N = c + b λ π^2 / L^2`. -/
noncomputable def SuspensionBridge.paramN (B : SuspensionBridge) : ℝ :=
  B.paramC + B.paramB * B.deckAmplitude * Real.pi ^ 2 / B.L ^ 2

/-- Definitional unfolding of `SuspensionBridge.paramN`. -/
theorem SuspensionBridge.paramN_def (B : SuspensionBridge) :
    B.paramN = B.paramC + B.paramB * B.deckAmplitude * Real.pi ^ 2 / B.L ^ 2 := by
  rfl

/-- Sinusoidal admissible live-load upper profile on `[0, L]` expressed in terms of the sag-span
ratio `n`. -/
noncomputable def SuspensionBridge.liveLoadBound (B : SuspensionBridge) (x : ℝ) : ℝ :=
  (Real.pi ^ 4 / (100 * B.L ^ 3) * B.EI + B.H * Real.pi ^ 2 / (100 * B.L) +
      B.n * Real.pi / 625 * (B.Ec * B.Ac / B.Lc)) * Real.sin (Real.pi / B.L * x) +
    32 * B.n ^ 2 / (25 * Real.pi) * (B.Ec * B.Ac / B.Lc)

/-- Definitional unfolding of `SuspensionBridge.liveLoadBound`. -/
theorem SuspensionBridge.liveLoadBound_def (B : SuspensionBridge) (x : ℝ) :
    B.liveLoadBound x =
      (Real.pi ^ 4 / (100 * B.L ^ 3) * B.EI + B.H * Real.pi ^ 2 / (100 * B.L) +
          B.n * Real.pi / 625 * (B.Ec * B.Ac / B.Lc)) * Real.sin (Real.pi / B.L * x) +
        32 * B.n ^ 2 / (25 * Real.pi) * (B.Ec * B.Ac / B.Lc) := by
  rfl

/-- Strict positivity of `B.paramA`. -/
theorem SuspensionBridge.paramA_pos (B : SuspensionBridge) : 0 < B.paramA :=
  div_pos B.hH B.hEI

/-- Strict positivity of `B.paramB`. -/
theorem SuspensionBridge.paramB_pos (B : SuspensionBridge) : 0 < B.paramB := by
  rw [SuspensionBridge.paramB_def]
  have h1 : 0 < B.q / B.H := div_pos B.hq B.hH
  have h2 : 0 < B.Ec * B.Ac / B.EI := div_pos (mul_pos B.hEc B.hAc) B.hEI
  have h3 : 0 < 1 / B.Lc := one_div_pos.mpr B.hLc
  positivity

/-- Strict positivity of `B.paramC`. -/
theorem SuspensionBridge.paramC_pos (B : SuspensionBridge) : 0 < B.paramC := by
  rw [SuspensionBridge.paramC_def]
  have h1 : 0 < B.q / B.H := div_pos B.hq B.hH
  have h2 : 0 < B.Ec * B.Ac / B.EI := div_pos (mul_pos B.hEc B.hAc) B.hEI
  have h3 : 0 < 1 / B.Lc := one_div_pos.mpr B.hLc
  positivity

/-- Strict positivity of `B.deckAmplitude`. -/
theorem SuspensionBridge.deckAmplitude_pos (B : SuspensionBridge) : 0 < B.deckAmplitude := by
  rw [SuspensionBridge.deckAmplitude_def]
  linarith [B.hL]

/-- Strict positivity of `B.paramM`. -/
theorem SuspensionBridge.paramM_pos (B : SuspensionBridge) : 0 < B.paramM := by
  rw [SuspensionBridge.paramM_def]
  have hA := B.paramA_pos
  have hB := B.paramB_pos
  have hD := B.deckAmplitude_pos
  have hL := B.hL
  have hpi := Real.pi_pos
  positivity

/-- Strict positivity of `B.paramN`. -/
theorem SuspensionBridge.paramN_pos (B : SuspensionBridge) : 0 < B.paramN := by
  rw [SuspensionBridge.paramN_def]
  have hC := B.paramC_pos
  have hB := B.paramB_pos
  have hD := B.deckAmplitude_pos
  have hL := B.hL
  have hpi := Real.pi_pos
  positivity

/-- Fundamental scaling identity `c = (q / H) b`. -/
theorem SuspensionBridge.paramC_eq (B : SuspensionBridge) :
    B.paramC = B.q / B.H * B.paramB := by
  rw [SuspensionBridge.paramC_def, SuspensionBridge.paramB_def]
  ring

/-- Sag-span scaling identity `c = (8 n / L) b`. -/
theorem SuspensionBridge.paramC_eq_sag (B : SuspensionBridge) :
    B.paramC = 8 * B.n / B.L * B.paramB := by
  rw [B.paramC_eq, B.hsag]

/-- Inverse sag-span scaling identity `b = (L / (8 n)) c`. -/
theorem SuspensionBridge.paramB_eq_paramC (B : SuspensionBridge) :
    B.paramB = B.L / (8 * B.n) * B.paramC := by
  rw [B.paramC_eq_sag]
  have hL_ne : B.L ≠ 0 := B.hL.ne'
  have hn_ne : B.n ≠ 0 := B.hn.ne'
  field_simp [hL_ne, hn_ne]

/-- Equivalence of the raw `q / H` live-load upper formula and the sag-span form
`B.liveLoadBound x`. -/
theorem SuspensionBridge.liveLoadBound_eq (B : SuspensionBridge) (x : ℝ) :
    (Real.pi ^ 4 / (100 * B.L ^ 3) * B.EI + B.H * Real.pi ^ 2 / (100 * B.L) +
        B.q / B.H * (B.Ec * B.Ac / B.Lc) * (Real.pi * B.L / 5000)) *
      Real.sin (Real.pi / B.L * x) +
      2 * (B.q / B.H) ^ 2 * (B.Ec * B.Ac / B.Lc) * (B.L ^ 2 / (100 * Real.pi)) =
      B.liveLoadBound x := by
  rw [B.liveLoadBound_def, B.hsag]
  have hL_ne : B.L ≠ 0 := B.hL.ne'
  have hLc_ne : B.Lc ≠ 0 := B.hLc.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hL_ne, hLc_ne, hpi_ne]
  ring

/-- Equivalence between the normalized sinusoidal live-load inequality for `p(x) / EI` and
`p(x) ≤ B.liveLoadBound x`. -/
theorem SuspensionBridge.div_EI_le_iff_le_liveLoadBound (B : SuspensionBridge) (p : ℝ → ℝ) (x : ℝ) :
    p x / B.EI ≤
      (B.deckAmplitude * Real.pi ^ 4 / B.L ^ 4 +
          B.paramA * B.deckAmplitude * Real.pi ^ 2 / B.L ^ 2 +
          2 * B.paramB * B.deckAmplitude ^ 2 * Real.pi / B.L) *
        Real.sin (Real.pi / B.L * x) +
        2 * B.deckAmplitude * B.paramC * B.L / Real.pi ↔
      p x ≤ B.liveLoadBound x := by
  rw [div_le_iff₀ B.hEI, ← B.liveLoadBound_eq x]
  have hrhs :
      ((B.deckAmplitude * Real.pi ^ 4 / B.L ^ 4 +
            B.paramA * B.deckAmplitude * Real.pi ^ 2 / B.L ^ 2 +
            2 * B.paramB * B.deckAmplitude ^ 2 * Real.pi / B.L) *
          Real.sin (Real.pi / B.L * x) +
          2 * B.deckAmplitude * B.paramC * B.L / Real.pi) * B.EI =
        (Real.pi ^ 4 / (100 * B.L ^ 3) * B.EI + B.H * Real.pi ^ 2 / (100 * B.L) +
            B.q / B.H * (B.Ec * B.Ac / B.Lc) * (Real.pi * B.L / 5000)) *
          Real.sin (Real.pi / B.L * x) +
          2 * (B.q / B.H) ^ 2 * (B.Ec * B.Ac / B.Lc) * (B.L ^ 2 / (100 * Real.pi)) := by
    rw [B.deckAmplitude_def, B.paramA_def, B.paramB_def, B.paramC_def]
    have hL_ne : B.L ≠ 0 := B.hL.ne'
    have hEI_ne : B.EI ≠ 0 := B.hEI.ne'
    have hH_ne : B.H ≠ 0 := B.hH.ne'
    have hLc_ne : B.Lc ≠ 0 := B.hLc.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hL_ne, hEI_ne, hH_ne, hLc_ne, hpi_ne]
    ring
  rw [hrhs]

/-- Representation `N = c (1 + π^2 / (800 n))` of the shifted nonlocal parameter `B.paramN`. -/
theorem SuspensionBridge.paramN_eq (B : SuspensionBridge) :
    B.paramN = B.paramC * (1 + Real.pi ^ 2 / (800 * B.n)) := by
  rw [B.paramN_def, B.deckAmplitude_def, B.paramB_eq_paramC]
  have hL_ne : B.L ≠ 0 := B.hL.ne'
  have hn_ne : B.n ≠ 0 := B.hn.ne'
  field_simp [hL_ne, hn_ne]
  ring

/-- Fractional representation `N = c ((800 n + π^2) / (800 n))` of `B.paramN`. -/
theorem SuspensionBridge.paramN_eq_div (B : SuspensionBridge) :
    B.paramN = B.paramC * ((800 * B.n + Real.pi ^ 2) / (800 * B.n)) := by
  rw [B.paramN_eq]
  have hn_ne : B.n ≠ 0 := B.hn.ne'
  field_simp [hn_ne]

/-- Representation `M = a + c L^3 / (400 n π)` of the shifted second-order parameter `B.paramM`. -/
theorem SuspensionBridge.paramM_eq (B : SuspensionBridge) :
    B.paramM = B.paramA + B.paramC * B.L ^ 3 / (400 * B.n * Real.pi) := by
  rw [B.paramM_def, B.deckAmplitude_def, B.paramB_eq_paramC]
  have hn_ne : B.n ≠ 0 := B.hn.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hn_ne, hpi_ne]
  ring

/-- Representation `M = a + b L^2 / (50 π)` of `B.paramM` in terms of `a` and `b`. -/
theorem SuspensionBridge.paramM_eq_paramB (B : SuspensionBridge) :
    B.paramM = B.paramA + B.paramB * B.L ^ 2 / (50 * Real.pi) := by
  rw [B.paramM_def, B.deckAmplitude_def]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne]
  ring

/-- Equivalence of the hyperbolic maximum-principle condition
`N ≤ (4 M / L^3) σ(√M L)` and its explicit `(a, c, n)` bridge-parameter form. -/
theorem SuspensionBridge.sigma_cond_iff_explicit (B : SuspensionBridge) :
    B.paramN ≤ 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L) ↔
      B.paramC * ((800 * B.n + Real.pi ^ 2) / (800 * B.n)) ≤
        4 * (B.paramA + B.paramC * B.L ^ 3 / (400 * B.n * Real.pi)) / B.L ^ 3 *
          melanSigma (√(B.paramA + B.paramC * B.L ^ 3 / (400 * B.n * Real.pi)) * B.L) := by
  rw [B.paramN_eq_div, B.paramM_eq]

/-- Equivalence of `N ≤ (4 M / L^3) σ(√M L)` and the `(a, b, n)` threshold inequality
`((800 n + π^2) / 100) b ≤ (4 (√(a + b L^2 / (50 π)) L)^2 / L^4) σ(√(a + b L^2 / (50 π)) L)`. -/
theorem SuspensionBridge.sigma_cond_iff_paramB (B : SuspensionBridge) :
    B.paramN ≤ 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L) ↔
      (800 * B.n + Real.pi ^ 2) / 100 * B.paramB ≤
        4 * (√(B.paramA + B.paramB * B.L ^ 2 / (50 * Real.pi)) * B.L) ^ 2 / B.L ^ 4 *
          melanSigma (√(B.paramA + B.paramB * B.L ^ 2 / (50 * Real.pi)) * B.L) := by
  have hL_pos : 0 < B.L := B.hL
  have hL_ne : B.L ≠ 0 := hL_pos.ne'
  have hn_ne : B.n ≠ 0 := B.hn.ne'
  have hM_nn : 0 ≤ B.paramM := B.paramM_pos.le
  have hN_rew : B.paramN * B.L = (800 * B.n + Real.pi ^ 2) / 100 * B.paramB := by
    rw [B.paramN_eq_div, B.paramC_eq_sag]
    field_simp [hL_ne, hn_ne]
    ring
  have hR_rew : 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L) * B.L =
      4 * (√(B.paramA + B.paramB * B.L ^ 2 / (50 * Real.pi)) * B.L) ^ 2 / B.L ^ 4 *
        melanSigma (√(B.paramA + B.paramB * B.L ^ 2 / (50 * Real.pi)) * B.L) := by
    rw [← B.paramM_eq_paramB, mul_pow, Real.sq_sqrt hM_nn]
    field_simp [hL_ne]
  rw [← mul_le_mul_iff_left₀ hL_pos, hN_rew, hR_rew]

/-- Necessary upper bound `N ≤ 80 / L^5` implied by `N ≤ (4 M / L^3) σ(√M L)`. -/
theorem SuspensionBridge.paramN_le_eighty_div_pow_five (B : SuspensionBridge)
    (hN : B.paramN ≤ 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L)) :
    B.paramN ≤ 80 / B.L ^ 5 :=
  hN.trans (four_mul_div_cube_melanSigma_le B.paramM_pos B.hL)

/-- Strict necessary upper bound `N < 80 / L^5` implied by `N ≤ (4 M / L^3) σ(√M L)`. -/
theorem SuspensionBridge.paramN_lt_eighty_div_pow_five (B : SuspensionBridge)
    (hN : B.paramN ≤ 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L)) :
    B.paramN < 80 / B.L ^ 5 :=
  lt_of_le_of_lt hN (four_mul_div_cube_melanSigma_lt B.paramM_pos B.hL)

/-- Expansion `N = (8 n / L + (L / 100) (π^2 / L^2)) b` of `B.paramN` in terms of `b`. -/
theorem SuspensionBridge.paramN_eq_paramB (B : SuspensionBridge) :
    B.paramN = (8 * B.n / B.L + B.L / 100 * (Real.pi ^ 2 / B.L ^ 2)) * B.paramB := by
  rw [B.paramN_def, B.deckAmplitude_def, B.paramC_eq_sag]
  ring

/-- Equivalence of `(8 n / L + (L / 100) (π^2 / L^2)) b ≤ 80 / L^5` and
`((800 n + π^2) / 100) b ≤ 80 / L^4`. -/
theorem SuspensionBridge.nec_cond_sum_iff_paramB (B : SuspensionBridge) :
    (8 * B.n / B.L + B.L / 100 * (Real.pi ^ 2 / B.L ^ 2)) * B.paramB ≤ 80 / B.L ^ 5 ↔
      (800 * B.n + Real.pi ^ 2) / 100 * B.paramB ≤ 80 / B.L ^ 4 := by
  have hL_pos : 0 < B.L := B.hL
  have hL_ne : B.L ≠ 0 := hL_pos.ne'
  rw [← mul_le_mul_iff_left₀ hL_pos]
  have hlhs :
      (8 * B.n / B.L + B.L / 100 * (Real.pi ^ 2 / B.L ^ 2)) * B.paramB * B.L =
        (800 * B.n + Real.pi ^ 2) / 100 * B.paramB := by
    field_simp [hL_ne]
    ring
  have hrhs : 80 / B.L ^ 5 * B.L = 80 / B.L ^ 4 := by
    field_simp [hL_ne]
  rw [hlhs, hrhs]

/-- Necessary applicability condition `((800 n + π^2) / 100) b ≤ 80 / L^4` implied by
`N ≤ (4 M / L^3) σ(√M L)`. -/
theorem SuspensionBridge.nec_cond_paramB_of_sigma_cond (B : SuspensionBridge)
    (hN : B.paramN ≤ 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L)) :
    (800 * B.n + Real.pi ^ 2) / 100 * B.paramB ≤ 80 / B.L ^ 4 := by
  rw [← B.nec_cond_sum_iff_paramB, ← B.paramN_eq_paramB]
  exact B.paramN_le_eighty_div_pow_five hN

/-- Sharp equivalence between `((800 n + π^2) / 100) b ≤ 80 / L^4` and the `c`-inequality
`((800 n + π^2) / (800 n)) c ≤ 80 / L^5` (with denominator `800 n`). -/
theorem SuspensionBridge.nec_cond_paramB_iff_paramC (B : SuspensionBridge) :
    (800 * B.n + Real.pi ^ 2) / 100 * B.paramB ≤ 80 / B.L ^ 4 ↔
      (800 * B.n + Real.pi ^ 2) / (800 * B.n) * B.paramC ≤ 80 / B.L ^ 5 := by
  rw [← B.nec_cond_sum_iff_paramB, ← B.paramN_eq_paramB, B.paramN_eq_div, mul_comm B.paramC]

/-- Equivalence between the sinusoidal contraction-uniqueness inequality
`λ (L^3 / 4) (2 b / π + b π^2 / 4) ≤ 1` and `((40 / π + 5 π^2) / 100) b ≤ 80 / L^4`. -/
theorem SuspensionBridge.uniqueness_cond_iff_paramB (B : SuspensionBridge) :
    B.deckAmplitude * (B.L ^ 3 / 4) *
        (2 * B.paramB / Real.pi + B.paramB * Real.pi ^ 2 / 4) ≤ 1 ↔
      (40 / Real.pi + 5 * Real.pi ^ 2) / 100 * B.paramB ≤ 80 / B.L ^ 4 := by
  have hfac_pos : 0 < 80 / B.L ^ 4 := by
    have hL := B.hL
    positivity
  have hL_ne : B.L ≠ 0 := B.hL.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [← mul_le_mul_iff_left₀ hfac_pos]
  have hlhs :
      B.deckAmplitude * (B.L ^ 3 / 4) *
          (2 * B.paramB / Real.pi + B.paramB * Real.pi ^ 2 / 4) * (80 / B.L ^ 4) =
        (40 / Real.pi + 5 * Real.pi ^ 2) / 100 * B.paramB := by
    rw [B.deckAmplitude_def]
    field_simp [hL_ne, hpi_ne]
    ring
  rw [hlhs, one_mul]

/-- Whenever `1 / 15.32 ≤ B.n`, the necessary condition `((800 n + π^2) / 100) b ≤ 80 / L^4`
implies the uniqueness condition `((40 / π + 5 π^2) / 100) b ≤ 80 / L^4`. -/
theorem SuspensionBridge.uniqueness_cond_paramB_of_nec_cond (B : SuspensionBridge)
    (hn : 1 / 15.32 ≤ B.n)
    (hnec : (800 * B.n + Real.pi ^ 2) / 100 * B.paramB ≤ 80 / B.L ^ 4) :
    (40 / Real.pi + 5 * Real.pi ^ 2) / 100 * B.paramB ≤ 80 / B.L ^ 4 := by
  have hthresh := sag_span_uniqueness_threshold hn
  have hB := B.paramB_pos.le
  refine le_trans ?_ hnec
  exact mul_le_mul_of_nonneg_right (by linarith) hB

/-- For any suspension bridge with sag-span ratio `1 / 15.32 ≤ B.n`, the hyperbolic
maximum-principle condition `B.paramN ≤ (4 B.paramM / B.L^3) σ(√B.paramM B.L)` automatically
guarantees the contraction-uniqueness bound
`B.deckAmplitude * (B.L^3 / 4) * (2 B.paramB / π + B.paramB π^2 / 4) ≤ 1`. -/
theorem SuspensionBridge.uniqueness_cond_of_sigma_cond (B : SuspensionBridge) (hn : 1 / 15.32 ≤ B.n)
    (hN : B.paramN ≤ 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L)) :
    B.deckAmplitude * (B.L ^ 3 / 4) *
      (2 * B.paramB / Real.pi + B.paramB * Real.pi ^ 2 / 4) ≤ 1 :=
  B.uniqueness_cond_iff_paramB.mpr
    (B.uniqueness_cond_paramB_of_nec_cond hn (B.nec_cond_paramB_of_sigma_cond hN))

/-- Classical strong `W^{4,1}[0, L]` Navier solution predicate for Melan's suspension-bridge
equation `EI w'''' - (H + h(w)) w'' + (q^2 / H^2) (Ec Ac / Lc) ∫₀^L w = p` almost everywhere on
`(0, L)`. -/
def IsClassicalMelanSol (B : SuspensionBridge) (p w : ℝ → ℝ) : Prop :=
  InDomainDK B.L w ∧
    ∀ᵐ x ∂volume.restrict (Ioo 0 B.L),
      B.EI * iteratedDeriv 4 w x -
        (B.H + vonKarmanTension B.Ec B.Ac B.Lc B.q B.H B.L w) * iteratedDeriv 2 w x +
        B.q ^ 2 / B.H ^ 2 * (B.Ec * B.Ac / B.Lc) * (∫ t in 0..B.L, w t) = p x

/-- Definitional unfolding of `IsClassicalMelanSol`. -/
theorem isClassicalMelanSol_def (B : SuspensionBridge) (p w : ℝ → ℝ) :
    IsClassicalMelanSol B p w =
      (InDomainDK B.L w ∧
        ∀ᵐ x ∂volume.restrict (Ioo 0 B.L),
          B.EI * iteratedDeriv 4 w x -
            (B.H + vonKarmanTension B.Ec B.Ac B.Lc B.q B.H B.L w) * iteratedDeriv 2 w x +
            B.q ^ 2 / B.H ^ 2 * (B.Ec * B.Ac / B.Lc) * (∫ t in 0..B.L, w t) = p x) := by
  rfl

/-- Logical characterization of `IsClassicalMelanSol`. -/
@[simp, grind =]
theorem isClassicalMelanSol_iff {B : SuspensionBridge} {p w : ℝ → ℝ} :
    IsClassicalMelanSol B p w ↔
      InDomainDK B.L w ∧
        ∀ᵐ x ∂volume.restrict (Ioo 0 B.L),
          B.EI * iteratedDeriv 4 w x -
            (B.H + vonKarmanTension B.Ec B.Ac B.Lc B.q B.H B.L w) * iteratedDeriv 2 w x +
            B.q ^ 2 / B.H ^ 2 * (B.Ec * B.Ac / B.Lc) * (∫ t in 0..B.L, w t) = p x := by
  rfl

/-- Equivalence between `IsClassicalMelanSol B p w` and the flexural-rigidity-normalized
equation `w'''' - (a + b ∫₀^L w) w'' + c ∫₀^L w = p / EI` almost everywhere on `(0, L)`. -/
theorem isClassicalMelanSol_iff_normalized (B : SuspensionBridge) (p w : ℝ → ℝ) :
    IsClassicalMelanSol B p w ↔
      InDomainDK B.L w ∧
        ∀ᵐ x ∂volume.restrict (Ioo 0 B.L),
          iteratedDeriv 4 w x -
            (B.paramA + B.paramB * ∫ t in 0..B.L, w t) * iteratedDeriv 2 w x +
            B.paramC * (∫ t in 0..B.L, w t) = p x / B.EI := by
  have hEI_ne : B.EI ≠ 0 := B.hEI.ne'
  have hH_ne : B.H ≠ 0 := B.hH.ne'
  have hLc_ne : B.Lc ≠ 0 := B.hLc.ne'
  have hpt : ∀ x : ℝ,
      B.EI * iteratedDeriv 4 w x -
          (B.H + vonKarmanTension B.Ec B.Ac B.Lc B.q B.H B.L w) * iteratedDeriv 2 w x +
          B.q ^ 2 / B.H ^ 2 * (B.Ec * B.Ac / B.Lc) * (∫ t in 0..B.L, w t) = p x ↔
        iteratedDeriv 4 w x -
          (B.paramA + B.paramB * ∫ t in 0..B.L, w t) * iteratedDeriv 2 w x +
          B.paramC * (∫ t in 0..B.L, w t) = p x / B.EI := fun x ↦ by
    have hmul :
        B.EI * (iteratedDeriv 4 w x -
            (B.paramA + B.paramB * ∫ t in 0..B.L, w t) * iteratedDeriv 2 w x +
            B.paramC * (∫ t in 0..B.L, w t)) =
          B.EI * iteratedDeriv 4 w x -
            (B.H + vonKarmanTension B.Ec B.Ac B.Lc B.q B.H B.L w) * iteratedDeriv 2 w x +
            B.q ^ 2 / B.H ^ 2 * (B.Ec * B.Ac / B.Lc) * (∫ t in 0..B.L, w t) := by
      rw [B.paramA_def, B.paramB_def, B.paramC_def, vonKarmanTension_def]
      field_simp [hEI_ne, hH_ne, hLc_ne]
    rw [← hmul, eq_div_iff hEI_ne, mul_comm]
  rw [isClassicalMelanSol_iff]
  exact and_congr_right' (eventually_congr (Eventually.of_forall hpt))

/-- Equivalence between `IsClassicalMelanSol B p w` and the normalized equation written with
interval derivatives `iteratedDerivWithin` on `[0, L]`. -/
theorem isClassicalMelanSol_iff_normalized_within (B : SuspensionBridge) (p w : ℝ → ℝ) :
    IsClassicalMelanSol B p w ↔
      InDomainDK B.L w ∧
        ∀ᵐ x ∂volume.restrict (Ioo 0 B.L),
          iteratedDerivWithin 4 w (Icc 0 B.L) x -
            (B.paramA + B.paramB * ∫ t in 0..B.L, w t) *
              iteratedDerivWithin 2 w (Icc 0 B.L) x +
            B.paramC * (∫ t in 0..B.L, w t) = p x / B.EI := by
  rw [isClassicalMelanSol_iff_normalized]
  refine and_congr_right' (eventually_congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo 4 w hx,
    iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo 2 w hx]

end BridgeParameters

/-! ### Concrete Suspension-Bridge Design Schemes -/

section ConcreteBridges

/-- Reference suspension-bridge design scheme across the Waal River in Nijmegen (`L = 150` m,
sag-span ratio `n = 1 / 5`). -/
noncomputable def example61Bridge : SuspensionBridge where
  L := 150
  EI := 455700000
  H := 16542
  q := 16542 * (8 * (1 / 5) / 150)
  Ec := 4121730
  Ac := 1
  Lc := 163.2
  n := 1 / 5
  hL := by norm_num
  hEI := by norm_num
  hH := by norm_num
  hq := by norm_num
  hEc := by norm_num
  hAc := by norm_num
  hLc := by norm_num
  hn := by norm_num
  hsag := by norm_num

@[simp, grind =] theorem example61Bridge_L : example61Bridge.L = 150 := by rfl
@[simp, grind =] theorem example61Bridge_EI : example61Bridge.EI = 455700000 := by rfl
@[simp, grind =] theorem example61Bridge_H : example61Bridge.H = 16542 := by rfl
@[simp, grind =] theorem example61Bridge_q :
    example61Bridge.q = 16542 * (8 * (1 / 5) / 150) := by rfl
@[simp, grind =] theorem example61Bridge_Ec : example61Bridge.Ec = 4121730 := by rfl
@[simp, grind =] theorem example61Bridge_Ac : example61Bridge.Ac = 1 := by rfl
@[simp, grind =] theorem example61Bridge_Lc : example61Bridge.Lc = 163.2 := by rfl
@[simp, grind =] theorem example61Bridge_n : example61Bridge.n = 1 / 5 := by rfl

/-- Sag-span uniqueness threshold check `1 / 15.32 ≤ example61Bridge.n`. -/
theorem example61Bridge_sag_ge : 1 / 15.32 ≤ example61Bridge.n := by
  norm_num [example61Bridge]

/-- The `L = 150` m, `n = 1 / 5` Waal River reference bridge design violates the hyperbolic
maximum-principle condition `N ≤ (4 M / L^3) σ(√M L)`. -/
theorem example61Bridge_violates_sigma_cond :
    ¬ (example61Bridge.paramN ≤
        4 * example61Bridge.paramM / example61Bridge.L ^ 3 *
          melanSigma (√example61Bridge.paramM * example61Bridge.L)) := by
  have hlt := four_mul_div_cube_melanSigma_lt example61Bridge.paramM_pos example61Bridge.hL
  have hC_gt : 80 / example61Bridge.L ^ 5 < example61Bridge.paramC := by
    norm_num [example61Bridge, SuspensionBridge.paramC_def]
  have hadd_pos :
      0 < example61Bridge.paramB * example61Bridge.deckAmplitude * Real.pi ^ 2 /
        example61Bridge.L ^ 2 := by
    have hB := example61Bridge.paramB_pos
    have hD := example61Bridge.deckAmplitude_pos
    have hL := example61Bridge.hL
    have hpi := Real.pi_pos
    positivity
  have hN_gt : 80 / example61Bridge.L ^ 5 < example61Bridge.paramN := by
    rw [example61Bridge.paramN_def]
    linarith
  exact not_le_of_gt (lt_trans hlt hN_gt)

/-- Shortened-span Waal River suspension-bridge design scheme (`L = 100` m, sag-span ratio
`n = 1 / 9`). -/
noncomputable def example62Bridge : SuspensionBridge where
  L := 100
  EI := 455700000
  H := 19850.4
  q := 19850.4 * (8 * (1 / 9) / 100)
  Ec := 4121730
  Ac := 1
  Lc := 103.2
  n := 1 / 9
  hL := by norm_num
  hEI := by norm_num
  hH := by norm_num
  hq := by norm_num
  hEc := by norm_num
  hAc := by norm_num
  hLc := by norm_num
  hn := by norm_num
  hsag := by norm_num

@[simp, grind =] theorem example62Bridge_L : example62Bridge.L = 100 := by rfl
@[simp, grind =] theorem example62Bridge_EI : example62Bridge.EI = 455700000 := by rfl
@[simp, grind =] theorem example62Bridge_H : example62Bridge.H = 19850.4 := by rfl
@[simp, grind =] theorem example62Bridge_q :
    example62Bridge.q = 19850.4 * (8 * (1 / 9) / 100) := by rfl
@[simp, grind =] theorem example62Bridge_Ec : example62Bridge.Ec = 4121730 := by rfl
@[simp, grind =] theorem example62Bridge_Ac : example62Bridge.Ac = 1 := by rfl
@[simp, grind =] theorem example62Bridge_Lc : example62Bridge.Lc = 103.2 := by rfl
@[simp, grind =] theorem example62Bridge_n : example62Bridge.n = 1 / 9 := by rfl

/-- Sag-span uniqueness threshold check `1 / 15.32 ≤ example62Bridge.n`. -/
theorem example62Bridge_sag_ge : 1 / 15.32 ≤ example62Bridge.n := by
  norm_num

/-- The `L = 100` m, `n = 1 / 9` suspension-bridge design scheme satisfies the hyperbolic
maximum-principle condition `N ≤ (4 M / L^3) σ(√M L)`. -/
theorem example62Bridge_satisfies_sigma_cond :
    example62Bridge.paramN ≤
      4 * example62Bridge.paramM / example62Bridge.L ^ 3 *
        melanSigma (√example62Bridge.paramM * example62Bridge.L) := by
  have hpi_gt : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi2 : Real.pi ^ 2 < 3.141593 ^ 2 := by nlinarith
  have hM_pos : 0 < example62Bridge.paramM := example62Bridge.paramM_pos
  have hL_pos : 0 < example62Bridge.L := example62Bridge.hL
  have hA_val : example62Bridge.paramA = 19850.4 / 455700000 := by
    rfl
  have hB_val : example62Bridge.paramB =
      (8 * (1 / 9 : ℝ) / 100) * (4121730 * 1 / 455700000) * (1 / 103.2) := by
    simp only [SuspensionBridge.paramB_def, example62Bridge]
    norm_num
  have hC_val : example62Bridge.paramC =
      (8 * (1 / 9 : ℝ) / 100) ^ 2 * (4121730 * 1 / 455700000) * (1 / 103.2) := by
    simp only [SuspensionBridge.paramC_def, example62Bridge]
    norm_num
  have hD_val : example62Bridge.deckAmplitude = 1 := by
    norm_num [SuspensionBridge.deckAmplitude_def]
  have hL_val : example62Bridge.L = 100 := rfl
  have hML_lt : example62Bridge.paramM * example62Bridge.L ^ 2 < 0.93157 := by
    rw [SuspensionBridge.paramM_def, hA_val, hB_val, hD_val, hL_val]
    have hdiv :
        2 * ((8 * (1 / 9 : ℝ) / 100) * (4121730 * 1 / 455700000) * (1 / 103.2)) * 1 * 100 /
            Real.pi <
          2 * ((8 * (1 / 9 : ℝ) / 100) * (4121730 * 1 / 455700000) * (1 / 103.2)) * 1 * 100 /
            3.141592 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
    linarith
  have hML_le : example62Bridge.paramM * example62Bridge.L ^ 2 ≤ 1 := by linarith
  have hge := four_mul_div_cube_melanSigma_ge_of_mul_sq_le_one hM_pos hL_pos hML_le
  set X : ℝ := example62Bridge.paramM * example62Bridge.L ^ 2
  have hX_pos : 0 < X := mul_pos hM_pos (pow_pos hL_pos 2)
  have hpoly_lt :
      example62Bridge.L ^ 5 * (3 / 20 + 1 / 168 * X + 161 / 1080000 * X ^ 2) <
        100 ^ 5 * (3 / 20 + 1 / 168 * 0.93157 + 161 / 1080000 * 0.93157 ^ 2) := by
    rw [hL_val]
    nlinarith [hX_pos, hML_lt]
  have hden_pos :
      0 < example62Bridge.L ^ 5 * (3 / 20 + 1 / 168 * X + 161 / 1080000 * X ^ 2) := by
    positivity
  have hfrac_gt :
      12 / (100 ^ 5 * (3 / 20 + 1 / 168 * 0.93157 + 161 / 1080000 * 0.93157 ^ 2)) <
        12 / (example62Bridge.L ^ 5 * (3 / 20 + 1 / 168 * X + 161 / 1080000 * X ^ 2)) :=
    div_lt_div_of_pos_left (by norm_num) hden_pos hpoly_lt
  have hN_lt :
      example62Bridge.paramN <
        12 / (100 ^ 5 * (3 / 20 + 1 / 168 * 0.93157 + 161 / 1080000 * 0.93157 ^ 2)) := by
    rw [SuspensionBridge.paramN_def, hC_val, hB_val, hD_val, hL_val]
    linarith
  linarith

/-- Concrete uniqueness condition verification on `example62Bridge`. -/
theorem example62Bridge_satisfies_uniqueness_cond :
    example62Bridge.deckAmplitude * (example62Bridge.L ^ 3 / 4) *
      (2 * example62Bridge.paramB / Real.pi + example62Bridge.paramB * Real.pi ^ 2 / 4) ≤ 1 :=
  example62Bridge.uniqueness_cond_of_sigma_cond example62Bridge_sag_ge
    example62Bridge_satisfies_sigma_cond

/-- Concrete witness on `example62Bridge` that the `b`-necessary condition holds while the
unscaled `8 n` denominator in `((800 n + π^2) / (8 n)) c ≤ 80 / L^5` fails. -/
theorem example62Bridge_nec_cond_unscaled_false :
    (800 * example62Bridge.n + Real.pi ^ 2) / 100 * example62Bridge.paramB ≤
        80 / example62Bridge.L ^ 4 ∧
      ¬ ((800 * example62Bridge.n + Real.pi ^ 2) / (8 * example62Bridge.n) *
          example62Bridge.paramC ≤ 80 / example62Bridge.L ^ 5) := by
  refine ⟨example62Bridge.nec_cond_paramB_of_sigma_cond example62Bridge_satisfies_sigma_cond, ?_⟩
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi2 : 9 < Real.pi ^ 2 := by nlinarith
  have hC_val : example62Bridge.paramC =
      (8 * (1 / 9 : ℝ) / 100) ^ 2 * (4121730 * 1 / 455700000) * (1 / 103.2) := by
    simp only [SuspensionBridge.paramC_def, example62Bridge]
    norm_num
  have hn_val : example62Bridge.n = 1 / 9 := rfl
  have hL_val : example62Bridge.L = 100 := rfl
  rw [hC_val, hn_val, hL_val]
  intro hle
  norm_num at hle
  linarith

/-- A uniformly distributed live load of `200` kN/m satisfies
`200 ≤ example62Bridge.liveLoadBound x` everywhere on `[0, 100]`. -/
theorem example62Bridge_load_200_le :
    ∀ x ∈ Icc 0 example62Bridge.L, 200 ≤ example62Bridge.liveLoadBound x := by
  intro x hx
  rw [SuspensionBridge.liveLoadBound_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have harg0 : 0 ≤ Real.pi / example62Bridge.L * x :=
    mul_nonneg (div_nonneg hpi_pos.le example62Bridge.hL.le) hx.1
  have harg_pi : Real.pi / example62Bridge.L * x ≤ Real.pi := by
    have hdiv_le : x / example62Bridge.L ≤ 1 := (div_le_one example62Bridge.hL).mpr hx.2
    calc
      Real.pi / example62Bridge.L * x = Real.pi * (x / example62Bridge.L) := by ring
      _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hdiv_le hpi_pos.le
      _ = Real.pi := mul_one Real.pi
  have hsin_nn : 0 ≤ Real.sin (Real.pi / example62Bridge.L * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi harg0 harg_pi
  have hcoeff_nn :
      0 ≤ Real.pi ^ 4 / (100 * example62Bridge.L ^ 3) * example62Bridge.EI +
          example62Bridge.H * Real.pi ^ 2 / (100 * example62Bridge.L) +
          example62Bridge.n * Real.pi / 625 *
            (example62Bridge.Ec * example62Bridge.Ac / example62Bridge.Lc) := by
    have hL := example62Bridge.hL
    have hEI := example62Bridge.hEI
    have hH := example62Bridge.hH
    have hn := example62Bridge.hn
    have hEc := example62Bridge.hEc
    have hAc := example62Bridge.hAc
    have hLc := example62Bridge.hLc
    positivity
  have hterm1_nn :
      0 ≤ (Real.pi ^ 4 / (100 * example62Bridge.L ^ 3) * example62Bridge.EI +
            example62Bridge.H * Real.pi ^ 2 / (100 * example62Bridge.L) +
            example62Bridge.n * Real.pi / 625 *
              (example62Bridge.Ec * example62Bridge.Ac / example62Bridge.Lc)) *
          Real.sin (Real.pi / example62Bridge.L * x) :=
    mul_nonneg hcoeff_nn hsin_nn
  have hconst_gt :
      200 < 32 * example62Bridge.n ^ 2 / (25 * Real.pi) *
        (example62Bridge.Ec * example62Bridge.Ac / example62Bridge.Lc) := by
    have hrew :
        32 * example62Bridge.n ^ 2 / (25 * Real.pi) *
            (example62Bridge.Ec * example62Bridge.Ac / example62Bridge.Lc) =
          (32 * (1 / 9 : ℝ) ^ 2 * (4121730 * 1 / 103.2) / 25) / Real.pi := by
      simp only [example62Bridge]
      ring
    rw [hrew, lt_div_iff₀ hpi_pos]
    linarith
  linarith

/-- Longer-span suspension bridge (`L = 460` m, sag-span ratio `n = 1 / 10`). -/
noncomputable def example63Bridge : SuspensionBridge where
  L := 460
  EI := 57000000
  H := 97750
  q := 97750 * (8 * (1 / 10) / 460)
  Ec := 36000000
  Ac := 1
  Lc := 472
  n := 1 / 10
  hL := by norm_num
  hEI := by norm_num
  hH := by norm_num
  hq := by norm_num
  hEc := by norm_num
  hAc := by norm_num
  hLc := by norm_num
  hn := by norm_num
  hsag := by norm_num

@[simp, grind =] theorem example63Bridge_L : example63Bridge.L = 460 := by rfl
@[simp, grind =] theorem example63Bridge_EI : example63Bridge.EI = 57000000 := by rfl
@[simp, grind =] theorem example63Bridge_H : example63Bridge.H = 97750 := by rfl
@[simp, grind =] theorem example63Bridge_q :
    example63Bridge.q = 97750 * (8 * (1 / 10) / 460) := by rfl
@[simp, grind =] theorem example63Bridge_Ec : example63Bridge.Ec = 36000000 := by rfl
@[simp, grind =] theorem example63Bridge_Ac : example63Bridge.Ac = 1 := by rfl
@[simp, grind =] theorem example63Bridge_Lc : example63Bridge.Lc = 472 := by rfl
@[simp, grind =] theorem example63Bridge_n : example63Bridge.n = 1 / 10 := by rfl

/-- Sag-span uniqueness threshold check `1 / 15.32 ≤ example63Bridge.n`. -/
theorem example63Bridge_sag_ge : 1 / 15.32 ≤ example63Bridge.n := by
  norm_num

/-- The `L = 460` m, `n = 1 / 10` suspension bridge violates the hyperbolic maximum-principle
condition `N ≤ (4 M / L^3) σ(√M L)`. -/
theorem example63Bridge_violates_sigma_cond :
    ¬ (example63Bridge.paramN ≤
        4 * example63Bridge.paramM / example63Bridge.L ^ 3 *
          melanSigma (√example63Bridge.paramM * example63Bridge.L)) := by
  have hlt := four_mul_div_cube_melanSigma_lt example63Bridge.paramM_pos example63Bridge.hL
  have hC_gt : 80 / example63Bridge.L ^ 5 < example63Bridge.paramC := by
    norm_num [example63Bridge, SuspensionBridge.paramC_def]
  have hadd_pos :
      0 < example63Bridge.paramB * example63Bridge.deckAmplitude * Real.pi ^ 2 /
        example63Bridge.L ^ 2 := by
    have hB := example63Bridge.paramB_pos
    have hD := example63Bridge.deckAmplitude_pos
    have hL := example63Bridge.hL
    have hpi := Real.pi_pos
    positivity
  have hN_gt : 80 / example63Bridge.L ^ 5 < example63Bridge.paramN := by
    rw [example63Bridge.paramN_def]
    linarith
  exact not_le_of_gt (lt_trans hlt hN_gt)

end ConcreteBridges

end Papers.arxiv_2512_24915
