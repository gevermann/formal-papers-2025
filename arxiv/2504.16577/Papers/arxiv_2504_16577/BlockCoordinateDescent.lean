module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Zhang, Hao Xu, Chongjun Ouyang,
   Qiuyun Zou, Hongwen Yang, "Uplink Sum Rate Maximization for Pinching Antenna-Assisted
   Multiuser MISO", arXiv:2504.16577 (v1), https://arxiv.org/abs/2504.16577v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.QuadBall
public import Papers.arxiv_2504_16577.PositionOptimization
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Power Subproblem, Block Coordinate Descent, and Analytical Comparisons

This module formalizes Section III-A.3 (user transmit power subproblem, Eqs. 14–15, and
Algorithm 2 block coordinate descent monotone convergence, Eq. 16) and Section IV (analytical
performance comparisons and intended-domain non-vacuity on `simulationPass`) of Jiarui Zhang,
Hao Xu, Chongjun Ouyang, Qiuyun Zou, and Hongwen Yang, *"Uplink Sum-Rate Maximization for
Pinching Antenna-Assisted Multiuser MISO Communications"*, arXiv:2504.16577v1, under standard
Lean axioms.

## Main declarations

* **Section 1 (Eqs. 14–15)**: `powerCoeffB`, `powerCoeffA`, `f3UserObjective`, `f3PowerObjective`,
  `f2Objective_eq_const_sub_f3PowerObjective`, `convexOn_f3UserObjective`,
  `hasDerivAt_f3UserObjective`, `f3UserObjective_deriv_eq_zero_iff`, `optimalPower`,
  `optimalPower_eq_boxQuadMax_sq`, `optimalPower_eq_eq15`, `isFeasiblePower_optimalPower`,
  `f3UserObjective_optimalPower_le`, `f3PowerObjective_optimalPower_le`, and
  `le_f2Objective_optimalPower`.
* **Section 2 (`\label{Algorithm_BCD}`, Eq. 16)**: `bcdStepSic`,
  `bcdTrajectorySic`, `isFeasibleAllocation_bcdStepSic`,
  `isFeasibleAllocation_bcdTrajectorySic`, `bcd_convergence_chain`, `sumRateSic_le_bcdStepSic`,
  `bcdTrajectorySic_sumRateSic_monotone`, and `bcdTrajectorySic_sumRateSic_converges`.
* **Section 3 (Section IV Comparisons & Non-Vacuity)**: `passSumRateSicSet`,
  `passSumRateNsicSet`, `bddAbove_passSumRateSicSet`, `bddAbove_passSumRateNsicSet`,
  `conventionalSumRateSic_le_sSup_passSumRateSic`,
  `conventionalSumRateNsic_le_sSup_passSumRateNsic`,
  `sSup_passSumRateNsicSet_le_sSup_passSumRateSicSet`, `sSup_passSumRateSicSet_mono_Pmax`,
  and `simulationPass_bcd_nonvacuity`.
-/

public section

namespace Papers.arxiv_2504_16577

open Matrix Complex Filter Topology PaperLib
open scoped BigOperators ComplexOrder Matrix

variable {N M : ℕ}

/-! ### Section 1: Power Optimization Subproblem (Section III-A.3, Eqs. 14–15) -/

/-- Quadratic power coefficient $B_m = \sum_{i=1}^m \|\bm{\beta}_i^{\mathsf{H}} \mathbf{g}_m\|^2$
from Section III-A.3 (Eq. 14). -/
noncomputable def powerCoeffB (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (beta : Fin M → Fin N → ℂ) (m : Fin M) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i ≤ m),
    ‖star (beta i) ⬝ᵥ effectiveChannel P xPa m‖ ^ 2
/-- Definitional unfolding of `powerCoeffB`. -/
theorem powerCoeffB_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    powerCoeffB P xPa beta m = ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i ≤ m),
      ‖star (beta i) ⬝ᵥ effectiveChannel P xPa m‖ ^ 2 := by rfl

/-- The quadratic power coefficient $B_m$ is always nonnegative. -/
theorem powerCoeffB_nonneg (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (beta : Fin M → Fin N → ℂ) (m : Fin M) : 0 ≤ powerCoeffB P xPa beta m :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The $i = m$ term $\|\bm{\beta}_m^{\mathsf{H}} \mathbf{g}_m\|^2$ is bounded above by $B_m$. -/
theorem norm_sq_le_powerCoeffB (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    ‖star (beta m) ⬝ᵥ effectiveChannel P xPa m‖ ^ 2 ≤ powerCoeffB P xPa beta m :=
  Finset.single_le_sum
    (f := fun i : Fin M ↦ ‖star (beta i) ⬝ᵥ effectiveChannel P xPa m‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (by simp)

/-- Linear power coefficient $a_m = \sqrt{1 + \alpha_m}\bm{\beta}_m^{\mathsf{H}}\mathbf{g}_m$
(Eq. 14). -/
noncomputable def powerCoeffA (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M) : ℂ :=
  (Real.sqrt (1 + alpha m) : ℂ) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m)
/-- Definitional unfolding of `powerCoeffA`. -/
theorem powerCoeffA_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    powerCoeffA P xPa alpha beta m =
      (Real.sqrt (1 + alpha m) : ℂ) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m) := by rfl

/-- Real part $\Re(a_m) = \sqrt{1 + \alpha_m} \Re(\bm{\beta}_m^{\mathsf{H}} \mathbf{g}_m)$. -/
theorem powerCoeffA_re (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    (powerCoeffA P xPa alpha beta m).re =
      Real.sqrt (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re := by
  simp [powerCoeffA_def]

/-- If $B_m = 0$, then $\bm{\beta}_m^{\mathsf{H}} \mathbf{g}_m = 0$ and therefore $a_m = 0$. -/
theorem powerCoeffA_eq_zero_of_powerCoeffB_eq_zero {P : UplinkPass N M} {xPa : Fin N → ℝ}
    {alpha : Fin M → ℝ} {beta : Fin M → Fin N → ℂ} {m : Fin M}
    (hB : powerCoeffB P xPa beta m = 0) : powerCoeffA P xPa alpha beta m = 0 := by
  have hle := norm_sq_le_powerCoeffB P xPa beta m
  rw [hB] at hle
  have hnorm : ‖star (beta m) ⬝ᵥ effectiveChannel P xPa m‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  rw [powerCoeffA_def, norm_eq_zero.mp hnorm, mul_zero]

/-- When $\bm{\beta} = \bm{\beta}^\dagger(\bm{\alpha}, \mathbf{P}, \bm{\Psi}^p)$ with $\sigma > 0$
and $p_i \ge 0$, $\Re(a_m) \ge 0$ for every user $m$. -/
theorem powerCoeffA_re_optimalBeta_nonneg (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p alpha : Fin M → ℝ) (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) (m : Fin M) :
    0 ≤ (powerCoeffA P xPa alpha (optimalBeta P xPa p alpha) m).re := by
  rw [powerCoeffA_re, optimalBeta_def, star_smul, smul_dotProduct, RCLike.star_def,
    Complex.conj_ofReal, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hdot : (star ((sicTotalMatrix P xPa p m)⁻¹ *ᵥ effectiveChannel P xPa m) ⬝ᵥ
      effectiveChannel P xPa m).re =
      quadInvTerm (sicTotalMatrix P xPa p m) (effectiveChannel P xPa m) := by
    have hHerm := (sicTotalMatrix_posDef P xPa p m hsigma hp).inv.isHermitian
    rw [Matrix.star_mulVec, hHerm.eq, ← Matrix.dotProduct_mulVec, quadInvTerm_def]
  rw [hdot]
  have hq : 0 ≤ quadInvTerm (sicTotalMatrix P xPa p m) (effectiveChannel P xPa m) :=
    quadInvTerm_nonneg (sicTotalMatrix_posDef P xPa p m hsigma hp).posSemidef _
  positivity

/-- Per-user power objective $f_{3,m}(p_m) = p_m B_m - 2\Re(a_m)\sqrt{p_m}$ from Eq. (14). -/
noncomputable def f3UserObjective (Bm amRe pm : ℝ) : ℝ := pm * Bm - 2 * amRe * Real.sqrt pm
/-- Definitional unfolding of `f3UserObjective`. -/
theorem f3UserObjective_def (Bm amRe pm : ℝ) :
    f3UserObjective Bm amRe pm = pm * Bm - 2 * amRe * Real.sqrt pm := by rfl

/-- Total power objective $f_3(\mathbf{P}) = \sum_{m=1}^M (p_m B_m - 2\Re(a_m)\sqrt{p_m})$. -/
noncomputable def f3PowerObjective (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (p : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, f3UserObjective (powerCoeffB P xPa beta m) (powerCoeffA P xPa alpha beta m).re (p m)
/-- Definitional unfolding of `f3PowerObjective`. -/
theorem f3PowerObjective_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (p : Fin M → ℝ) :
    f3PowerObjective P xPa alpha beta p = ∑ m : Fin M,
      f3UserObjective (powerCoeffB P xPa beta m) (powerCoeffA P xPa alpha beta m).re (p m) := by rfl

/-- Exact triangular double-sum rearrangement expressing $\mathcal{F}_2(\bm{\alpha}, \bm{\beta},
\mathbf{P}, \bm{\Psi}^p)$ in terms of the separable per-user power objectives $f_{3,m}(p_m)$. -/
theorem f2Objective_eq_const_sub_f3PowerObjective (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) :
    f2Objective P xPa p alpha beta =
      ((∑ m : Fin M, Real.log (1 + alpha m)) - (∑ m : Fin M, alpha m) -
        P.sigma ^ 2 * ∑ m : Fin M, (star (beta m) ⬝ᵥ beta m).re) -
      f3PowerObjective P xPa alpha beta p := by
  rw [f2Objective_eq_const_add_f1PositionObjective, f1PositionObjective_def, f3PowerObjective_def]
  simp only [f3UserObjective_def, powerCoeffB_def]
  have hlin (m : Fin M) : 2 * Real.sqrt (1 + alpha m) *
        ((star (beta m) ⬝ᵥ effectiveChannel P xPa m) * (Real.sqrt (p m) : ℂ)).re =
      2 * (powerCoeffA P xPa alpha beta m).re * Real.sqrt (p m) := by
    rw [powerCoeffA_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hquad_term (m i : Fin M) :
      (star (beta m) ⬝ᵥ (rankOneChannel (effectiveChannel P xPa i)).mulVec (beta m)).re =
        ‖star (beta m) ⬝ᵥ effectiveChannel P xPa i‖ ^ 2 := by
    rw [re_star_dotProduct_rankOneChannel_mulVec,
      ← norm_star (star (effectiveChannel P xPa i) ⬝ᵥ _), star_dotProduct, star_star]
  have hswap : (∑ m : Fin M, ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i),
        p i * ‖star (beta m) ⬝ᵥ effectiveChannel P xPa i‖ ^ 2) =
      ∑ m : Fin M, p m * ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i ≤ m),
        ‖star (beta i) ⬝ᵥ effectiveChannel P xPa m‖ ^ 2 := by
    simp only [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  simp only [hlin, hquad_term, Finset.sum_sub_distrib, hswap]
  ring

/-- Convexity of $p_m \mapsto f_{3,m}(p_m)$ on $[0, \infty)$ whenever $\Re(a_m) \ge 0$. -/
theorem convexOn_f3UserObjective {Bm amRe : ℝ} (ham : 0 ≤ amRe) :
    ConvexOn ℝ (Set.Ici 0) (f3UserObjective Bm amRe) := by
  have hlin : ConvexOn ℝ (Set.Ici 0) (fun pm : ℝ ↦ (LinearMap.mul ℝ ℝ Bm) pm) :=
    (LinearMap.mul ℝ ℝ Bm).convexOn (convex_Ici 0)
  have hsqrt : ConvexOn ℝ (Set.Ici 0) (fun pm : ℝ ↦ -(2 * amRe * Real.sqrt pm)) := by
    simpa only [Pi.neg_def, Pi.smul_apply, smul_eq_mul] using
      (Real.strictConcaveOn_sqrt.concaveOn.smul (by positivity : 0 ≤ 2 * amRe)).neg
  have hfun : f3UserObjective Bm amRe =
      fun pm : ℝ ↦ (LinearMap.mul ℝ ℝ Bm) pm + -(2 * amRe * Real.sqrt pm) := by
    ext pm
    rw [f3UserObjective_def, LinearMap.mul_apply', mul_comm, sub_eq_add_neg]
  rw [hfun]
  exact hlin.add hsqrt

/-- First-order derivative $f_{3,m}'(p_m) = B_m - \frac{\Re(a_m)}{\sqrt{p_m}}$ on $p_m > 0$. -/
theorem hasDerivAt_f3UserObjective (Bm amRe : ℝ) {pm : ℝ} (hpm : 0 < pm) :
    HasDerivAt (f3UserObjective Bm amRe) (Bm - amRe / Real.sqrt pm) pm := by
  have hfun : f3UserObjective Bm amRe = fun x : ℝ ↦ x * Bm - 2 * amRe * Real.sqrt x :=
    funext fun x ↦ f3UserObjective_def Bm amRe x
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Bm) Bm pm := by
    simpa using (hasDerivAt_id pm).mul_const Bm
  have hsqrt_id : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt pm)) pm := by
    simpa using (hasDerivAt_id pm).sqrt hpm.ne'
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * amRe * Real.sqrt x) (amRe / Real.sqrt pm) pm := by
    convert hsqrt_id.const_mul (2 * amRe) using 1
    have hsqrt : Real.sqrt pm ≠ 0 := (Real.sqrt_pos.mpr hpm).ne'
    field_simp [hsqrt]
  exact h1.sub h2

/-- Stationarity characterization $f_{3,m}'(p_m) = 0 \iff p_m = \frac{\Re(a_m)^2}{B_m^2}$ on
$p_m > 0$. -/
theorem f3UserObjective_deriv_eq_zero_iff {Bm amRe pm : ℝ}
    (hBm : 0 < Bm) (ham : 0 < amRe) (hpm : 0 < pm) :
    Bm - amRe / Real.sqrt pm = 0 ↔ pm = amRe ^ 2 / Bm ^ 2 := by
  constructor
  · intro h
    have hdiv : amRe / Real.sqrt pm = Bm := by linarith
    have hsqrt_eq : Real.sqrt pm = amRe / Bm := by rw [← hdiv, div_div_cancel₀ ham.ne']
    calc pm = (Real.sqrt pm) ^ 2 := (Real.sq_sqrt hpm.le).symm
      _ = (amRe / Bm) ^ 2 := by rw [hsqrt_eq]
      _ = amRe ^ 2 / Bm ^ 2 := div_pow amRe Bm 2
  · rintro rfl
    have hsq : amRe ^ 2 / Bm ^ 2 = (amRe / Bm) ^ 2 := (div_pow amRe Bm 2).symm
    rw [hsq, Real.sqrt_sq (div_nonneg ham.le hBm.le), div_div_cancel₀ ham.ne', sub_self]

/-- Guarded closed-form optimal transmit power $p_m^\dagger$ from Eq. (15),
returning $0$ when $B_m = 0$ and clamping negative $\Re(a_m)$ at $0$. -/
noncomputable def optimalPower (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M) : ℝ :=
  if powerCoeffB P xPa beta m = 0 then 0
  else min P.Pmax
    ((max 0 (powerCoeffA P xPa alpha beta m).re) ^ 2 / (powerCoeffB P xPa beta m) ^ 2)
/-- Definitional unfolding of `optimalPower`. -/
theorem optimalPower_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    optimalPower P xPa alpha beta m = if powerCoeffB P xPa beta m = 0 then 0
      else min P.Pmax ((max 0 (powerCoeffA P xPa alpha beta m).re) ^ 2 /
        (powerCoeffB P xPa beta m) ^ 2) := by rfl

/-- Relation between `optimalPower` and `(boxQuadMax B_m (Re a_m) √P_max)^2` for
$P_{\max} \ge 0$. -/
theorem optimalPower_eq_boxQuadMax_sq (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M) (hPmax : 0 ≤ P.Pmax) :
    optimalPower P xPa alpha beta m =
      (Optimization.FractionalProgramming.boxQuadMax
        (powerCoeffB P xPa beta m) (powerCoeffA P xPa alpha beta m).re
        (Real.sqrt P.Pmax)) ^ 2 := by
  set B : ℝ := powerCoeffB P xPa beta m
  set a : ℝ := (powerCoeffA P xPa alpha beta m).re
  set u : ℝ := Real.sqrt P.Pmax
  have hu : 0 ≤ u := Real.sqrt_nonneg P.Pmax
  rw [optimalPower_def]
  by_cases hB0 : B = 0
  · have ha0 : a = 0 := by
      simp only [a, powerCoeffA_eq_zero_of_powerCoeffB_eq_zero hB0, Complex.zero_re]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hB0 h, hB0, ha0,
      Optimization.FractionalProgramming.boxQuadMax_zero_zero hu, zero_pow (by norm_num)]
  · have hB_pos : 0 < B := lt_of_le_of_ne (powerCoeffB_nonneg P xPa beta m) (Ne.symm hB0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hB0,
      Optimization.FractionalProgramming.boxQuadMax_def]
    set r : ℝ := max 0 (a / B)
    have hr : 0 ≤ r := le_max_left 0 (a / B)
    have hmax_div : max 0 a / B = r := by
      dsimp only [r]
      rcases le_total 0 a with ha | ha
      · rw [max_eq_right ha, max_eq_right (div_nonneg ha hB_pos.le)]
      · rw [max_eq_left ha, zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg ha hB_pos.le)]
    have hpow : (max 0 a) ^ 2 / B ^ 2 = r ^ 2 := by rw [← div_pow, hmax_div]
    change min P.Pmax ((max 0 a) ^ 2 / B ^ 2) = (min u r) ^ 2
    rw [hpow]
    rcases le_total P.Pmax (r ^ 2) with hle | hle
    · have hur : u ≤ r := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hr)
      rw [min_eq_left hle, min_eq_left hur, Real.sq_sqrt hPmax]
    · have hru : r ≤ u := (Real.sqrt_sq hr).symm.trans_le (Real.sqrt_le_sqrt hle)
      rw [min_eq_right hle, min_eq_right hru]

/-- Equivalence of `optimalPower` with literal Eq. (15) when $B_m > 0$ and $\Re(a_m) \ge 0$. -/
theorem optimalPower_eq_eq15 (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M)
    (hB : 0 < powerCoeffB P xPa beta m)
    (ham : 0 ≤ (powerCoeffA P xPa alpha beta m).re) :
    optimalPower P xPa alpha beta m =
      min P.Pmax (((powerCoeffA P xPa alpha beta m).re) ^ 2 / (powerCoeffB P xPa beta m) ^ 2) := by
  rw [optimalPower_def, ite_eq_right_iff.mpr fun h ↦ absurd h hB.ne', max_eq_right ham]

/-- Feasibility $0 \le p_m^\dagger \le P_{\max}$ of `optimalPower` whenever $P_{\max} \ge 0$. -/
theorem isFeasiblePower_optimalPower (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (hPmax : 0 ≤ P.Pmax) :
    IsFeasiblePower P (optimalPower P xPa alpha beta) := by
  rw [isFeasiblePower_iff]
  intro m
  rw [optimalPower_def]
  split_ifs
  · exact ⟨le_rfl, hPmax⟩
  · exact ⟨le_min hPmax (div_nonneg (sq_nonneg _) (sq_nonneg _)), min_le_left _ _⟩

/-- Optimality of `(boxQuadMax B_m a_m √P_max)^2` for `f3UserObjective B_m a_m` on
$[0, P_{\max}]$. -/
private theorem f3UserObjective_boxQuadMax_le {Bm amRe Pmax pm : ℝ}
    (hBm : 0 < Bm ∨ (Bm = 0 ∧ amRe = 0)) (hpm0 : 0 ≤ pm) (hpmMax : pm ≤ Pmax) :
    f3UserObjective Bm amRe
        ((Optimization.FractionalProgramming.boxQuadMax Bm amRe (Real.sqrt Pmax)) ^ 2) ≤
      f3UserObjective Bm amRe pm := by
  have hPmax : 0 ≤ Pmax := hpm0.trans hpmMax
  have hu : 0 ≤ Real.sqrt Pmax := Real.sqrt_nonneg Pmax
  set xStar : ℝ := Optimization.FractionalProgramming.boxQuadMax Bm amRe (Real.sqrt Pmax)
  have hxStar_mem : xStar ∈ Set.Icc 0 (Real.sqrt Pmax) :=
    Optimization.FractionalProgramming.boxQuadMax_mem_Icc Bm amRe hu
  have hpm_mem : Real.sqrt pm ∈ Set.Icc 0 (Real.sqrt Pmax) :=
    ⟨Real.sqrt_nonneg pm, Real.sqrt_le_sqrt hpmMax⟩
  have hmax := Optimization.FractionalProgramming.isMaxOn_boxQuadMax_of_nonneg hBm hu hpm_mem
  dsimp only [Set.mem_ofPred_eq] at hmax
  have hsq : (Real.sqrt pm) ^ 2 = pm := Real.sq_sqrt hpm0
  rw [hsq] at hmax
  rw [f3UserObjective_def, f3UserObjective_def, Real.sqrt_sq hxStar_mem.1]
  linarith

/-- Optimality of `optimalPower` for `f3UserObjective` on $[0, P_{\max}]$ for all $\bm{\beta}$. -/
theorem f3UserObjective_optimalPower_le (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) {m : Fin M}
    {pm : ℝ} (hpm0 : 0 ≤ pm) (hpmMax : pm ≤ P.Pmax) :
    f3UserObjective (powerCoeffB P xPa beta m) (powerCoeffA P xPa alpha beta m).re
        (optimalPower P xPa alpha beta m) ≤
      f3UserObjective (powerCoeffB P xPa beta m) (powerCoeffA P xPa alpha beta m).re pm := by
  have hPmax : 0 ≤ P.Pmax := hpm0.trans hpmMax
  have hab : 0 < powerCoeffB P xPa beta m ∨
      (powerCoeffB P xPa beta m = 0 ∧ (powerCoeffA P xPa alpha beta m).re = 0) := by
    rcases eq_or_lt_of_le (powerCoeffB_nonneg P xPa beta m) with hB0 | hBpos
    · exact Or.inr ⟨hB0.symm, by
        rw [powerCoeffA_eq_zero_of_powerCoeffB_eq_zero hB0.symm, Complex.zero_re]⟩
    · exact Or.inl hBpos
  rw [optimalPower_eq_boxQuadMax_sq P xPa alpha beta m hPmax]
  exact f3UserObjective_boxQuadMax_le hab hpm0 hpmMax

/-- Optimality of `optimalPower` for `f3PowerObjective` over `IsFeasiblePower P`. -/
theorem f3PowerObjective_optimalPower_le (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ)
    {p : Fin M → ℝ} (hp : IsFeasiblePower P p) :
    f3PowerObjective P xPa alpha beta (optimalPower P xPa alpha beta) ≤
      f3PowerObjective P xPa alpha beta p := by
  rw [f3PowerObjective_def, f3PowerObjective_def]
  exact Finset.sum_le_sum fun m _ ↦
    f3UserObjective_optimalPower_le P xPa alpha beta (hp.nonneg m) (hp.le_Pmax m)

/-- Optimality of `optimalPower` for $\mathcal{F}_2$ over `IsFeasiblePower P`. -/
theorem le_f2Objective_optimalPower (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ)
    {p : Fin M → ℝ} (hp : IsFeasiblePower P p) :
    f2Objective P xPa p alpha beta ≤
      f2Objective P xPa (optimalPower P xPa alpha beta) alpha beta := by
  rw [f2Objective_eq_const_sub_f3PowerObjective P xPa p,
    f2Objective_eq_const_sub_f3PowerObjective P xPa (optimalPower P xPa alpha beta)]
  linarith [f3PowerObjective_optimalPower_le P xPa alpha beta hp]

/-! ### Section 2: Algorithm 2 (BCD) Monotone Ascent and Convergence -/

/-- One full iteration of Algorithm 2 for solving
$\mathcal{P}_{\mathrm{sic}}$ in exact Section III-A order:
1) $\bm{\alpha}, \bm{\beta}$, 2) $\bm{\Psi}^p$ (`gdPositionRun`), 3) $\mathbf{P}$
(`optimalPower`). -/
noncomputable def bcdStepSic (P : UplinkPass N M) (l0 lMin : ℝ) (numTrials gdIters : ℕ)
    (cfg : (Fin N → ℝ) × (Fin M → ℝ)) : (Fin N → ℝ) × (Fin M → ℝ) :=
  let xPa := cfg.1; let p := cfg.2
  let alpha := optimalAlpha P xPa p; let beta := optimalBeta P xPa p alpha
  let xPaNext := gdPositionRun P p alpha beta l0 lMin numTrials gdIters xPa
  (xPaNext, optimalPower P xPaNext alpha beta)
/-- Definitional unfolding of `bcdStepSic`. -/
theorem bcdStepSic_def (P : UplinkPass N M) (l0 lMin : ℝ) (numTrials gdIters : ℕ)
    (cfg : (Fin N → ℝ) × (Fin M → ℝ)) :
    bcdStepSic P l0 lMin numTrials gdIters cfg =
      let xPa := cfg.1; let p := cfg.2
      let alpha := optimalAlpha P xPa p; let beta := optimalBeta P xPa p alpha
      let xPaNext := gdPositionRun P p alpha beta l0 lMin numTrials gdIters xPa
      (xPaNext, optimalPower P xPaNext alpha beta) := by rfl

/-- Sequence of iterates $\{(\bm{\Psi}^{p,(j)}, \mathbf{P}^{(j)})\}_{j \in \mathbb{N}}$ of
Algorithm 2. -/
noncomputable def bcdTrajectorySic (P : UplinkPass N M) (l0 lMin : ℝ) (numTrials gdIters : ℕ)
    (xPa0 : Fin N → ℝ) (p0 : Fin M → ℝ) : ℕ → (Fin N → ℝ) × (Fin M → ℝ)
  | 0 => (xPa0, p0)
  | j + 1 => bcdStepSic P l0 lMin numTrials gdIters
      (bcdTrajectorySic P l0 lMin numTrials gdIters xPa0 p0 j)
/-- Base case (`j = 0`) of `bcdTrajectorySic`. -/
@[simp, grind =]
theorem bcdTrajectorySic_zero (P : UplinkPass N M) (l0 lMin : ℝ) (numTrials gdIters : ℕ)
    (xPa0 : Fin N → ℝ) (p0 : Fin M → ℝ) :
    bcdTrajectorySic P l0 lMin numTrials gdIters xPa0 p0 0 = (xPa0, p0) := by rfl
/-- Inductive step (`j + 1`) of `bcdTrajectorySic`. -/
theorem bcdTrajectorySic_succ (P : UplinkPass N M) (l0 lMin : ℝ) (numTrials gdIters : ℕ)
    (xPa0 : Fin N → ℝ) (p0 : Fin M → ℝ) (j : ℕ) :
    bcdTrajectorySic P l0 lMin numTrials gdIters xPa0 p0 (j + 1) =
      bcdStepSic P l0 lMin numTrials gdIters
        (bcdTrajectorySic P l0 lMin numTrials gdIters xPa0 p0 j) := by rfl

/-- One iteration of Algorithm 2 preserves joint feasibility `IsFeasibleAllocation P`. -/
theorem isFeasibleAllocation_bcdStepSic (P : UplinkPass N M) (l0 lMin : ℝ)
    (numTrials gdIters : ℕ) {cfg : (Fin N → ℝ) × (Fin M → ℝ)}
    (hcfg : IsFeasibleAllocation P cfg.1 cfg.2) (hPmax : 0 ≤ P.Pmax) :
    IsFeasibleAllocation P (bcdStepSic P l0 lMin numTrials gdIters cfg).1
      (bcdStepSic P l0 lMin numTrials gdIters cfg).2 := by
  rw [bcdStepSic_def, isFeasibleAllocation_iff]
  rw [isFeasibleAllocation_iff] at hcfg
  exact ⟨isFeasiblePosition_gdPositionRun P _ _ _ l0 lMin numTrials gdIters hcfg.1,
    isFeasiblePower_optimalPower P _ _ _ hPmax⟩

/-- Every iterate of Algorithm 2 is jointly feasible (`IsFeasibleAllocation P`). -/
theorem isFeasibleAllocation_bcdTrajectorySic (P : UplinkPass N M) (l0 lMin : ℝ)
    (numTrials gdIters : ℕ) {xPa0 : Fin N → ℝ} {p0 : Fin M → ℝ}
    (h0 : IsFeasibleAllocation P xPa0 p0) (hPmax : 0 ≤ P.Pmax) (j : ℕ) :
    IsFeasibleAllocation P (bcdTrajectorySic P l0 lMin numTrials gdIters xPa0 p0 j).1
      (bcdTrajectorySic P l0 lMin numTrials gdIters xPa0 p0 j).2 := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    rw [bcdTrajectorySic_succ]
    exact isFeasibleAllocation_bcdStepSic P l0 lMin numTrials gdIters ih hPmax

/-- Exact block-by-block monotone ascent chain of Eq. (16):
$\mathcal{R}_{\mathrm{sic}}(\mathbf{P}, \bm{\Psi}^p) =
\mathcal{F}_2(\bm{\alpha}, \bm{\beta}, \mathbf{P}, \bm{\Psi}^p) \le
\mathcal{F}_2(\bm{\alpha}, \bm{\beta}, \mathbf{P}, \bm{\Psi}^{p,\mathrm{next}}) \le$
$\mathcal{F}_2(\bm{\alpha}, \bm{\beta}, \mathbf{P}^{\mathrm{next}}, \bm{\Psi}^{p,\mathrm{next}}) \le
\mathcal{F}_2(\bm{\alpha}^{\mathrm{next}}, \bm{\beta}^{\mathrm{next}},
\mathbf{P}^{\mathrm{next}}, \bm{\Psi}^{p,\mathrm{next}}) =
\mathcal{R}_{\mathrm{sic}}(\mathbf{P}^{\mathrm{next}}, \bm{\Psi}^{p,\mathrm{next}})$. -/
theorem bcd_convergence_chain (P : UplinkPass N M) (l0 lMin : ℝ) (numTrials gdIters : ℕ)
    {cfg : (Fin N → ℝ) × (Fin M → ℝ)} (hsigma : 0 < P.sigma) (hPmax : 0 ≤ P.Pmax)
    (hcfg : IsFeasibleAllocation P cfg.1 cfg.2) :
    let xPa := cfg.1; let p := cfg.2
    let alpha := optimalAlpha P xPa p; let beta := optimalBeta P xPa p alpha
    let next := bcdStepSic P l0 lMin numTrials gdIters cfg
    let xPaNext := next.1; let pNext := next.2
    let alphaNext := optimalAlpha P xPaNext pNext
    let betaNext := optimalBeta P xPaNext pNext alphaNext
    sumRateSic P xPa p = f2Objective P xPa p alpha beta ∧
      f2Objective P xPa p alpha beta ≤ f2Objective P xPaNext p alpha beta ∧
      f2Objective P xPaNext p alpha beta ≤ f2Objective P xPaNext pNext alpha beta ∧
      f2Objective P xPaNext pNext alpha beta ≤ f2Objective P xPaNext pNext alphaNext betaNext ∧
      f2Objective P xPaNext pNext alphaNext betaNext = sumRateSic P xPaNext pNext := by
  intro xPa p alpha beta next xPaNext pNext alphaNext betaNext
  have hp : IsFeasiblePower P p := ((isFeasibleAllocation_iff P xPa p).mp hcfg).2
  have hnext := isFeasibleAllocation_bcdStepSic P l0 lMin numTrials gdIters hcfg hPmax
  have hpNext : IsFeasiblePower P pNext := ((isFeasibleAllocation_iff P xPaNext pNext).mp hnext).2
  have heq1 : sumRateSic P xPa p = f2Objective P xPa p alpha beta :=
    (f2Objective_optimalAlpha_optimalBeta hsigma hp.nonneg).symm
  have hle_x : f2Objective P xPa p alpha beta ≤ f2Objective P xPaNext p alpha beta := by
    change f2Objective P xPa p alpha beta ≤
      f2Objective P (gdPositionRun P p alpha beta l0 lMin numTrials gdIters xPa) p alpha beta
    exact f2Objective_le_gdPositionRun P p alpha beta l0 lMin numTrials gdIters xPa
  have hle_p : f2Objective P xPaNext p alpha beta ≤ f2Objective P xPaNext pNext alpha beta := by
    change f2Objective P xPaNext p alpha beta ≤
      f2Objective P xPaNext (optimalPower P xPaNext alpha beta) alpha beta
    exact le_f2Objective_optimalPower P xPaNext alpha beta hp
  have heq2 : f2Objective P xPaNext pNext alphaNext betaNext = sumRateSic P xPaNext pNext :=
    f2Objective_optimalAlpha_optimalBeta hsigma hpNext.nonneg
  have hle_ab :
      f2Objective P xPaNext pNext alpha beta ≤ f2Objective P xPaNext pNext alphaNext betaNext := by
    rw [heq2]
    exact f2Objective_le_sumRateSic hsigma hpNext.nonneg
      (fun m ↦ by linarith [optimalAlpha_nonneg (xPa := xPa) hsigma hp.nonneg m]) beta
  exact ⟨heq1, hle_x, hle_p, hle_ab, heq2⟩

/-- Monotone ascent of $\mathcal{R}_{\mathrm{sic}}$ in one iteration of Algorithm 2 (Eq. 16). -/
theorem sumRateSic_le_bcdStepSic (P : UplinkPass N M) (l0 lMin : ℝ) (numTrials gdIters : ℕ)
    {cfg : (Fin N → ℝ) × (Fin M → ℝ)} (hsigma : 0 < P.sigma) (hPmax : 0 ≤ P.Pmax)
    (hcfg : IsFeasibleAllocation P cfg.1 cfg.2) :
    sumRateSic P cfg.1 cfg.2 ≤
      sumRateSic P (bcdStepSic P l0 lMin numTrials gdIters cfg).1
        (bcdStepSic P l0 lMin numTrials gdIters cfg).2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    bcd_convergence_chain P l0 lMin numTrials gdIters hsigma hPmax hcfg
  linarith

/-- The MMSE-SIC sum-rate sequence generated by Algorithm 2 is monotonically non-decreasing. -/
theorem bcdTrajectorySic_sumRateSic_monotone (P : UplinkPass N M) (l0 lMin : ℝ)
    (numTrials gdIters : ℕ) {xPa0 : Fin N → ℝ} {p0 : Fin M → ℝ}
    (hsigma : 0 < P.sigma) (hPmax : 0 ≤ P.Pmax) (h0 : IsFeasibleAllocation P xPa0 p0) :
    Monotone (fun j ↦
      sumRateSic P (bcdTrajectorySic P l0 lMin numTrials gdIters xPa0 p0 j).1
        (bcdTrajectorySic P l0 lMin numTrials gdIters xPa0 p0 j).2) :=
  monotone_nat_of_le_succ fun j ↦
    sumRateSic_le_bcdStepSic P l0 lMin numTrials gdIters hsigma hPmax
      (isFeasibleAllocation_bcdTrajectorySic P l0 lMin numTrials gdIters h0 hPmax j)

/-- Convergence theorem for Algorithm 2: the
MMSE-SIC sum-rate sequence is monotone non-decreasing, bounded above by `sumRateUpperBound P`,
and converges to a finite limit $R^\star \in \mathbb{R}$. -/
theorem bcdTrajectorySic_sumRateSic_converges (P : UplinkPass N M) (l0 lMin : ℝ)
    (numTrials gdIters : ℕ) {xPa0 : Fin N → ℝ} {p0 : Fin M → ℝ}
    (hsigma : 0 < P.sigma) (hd : 0 < P.d) (hPmax : 0 ≤ P.Pmax)
    (h0 : IsFeasibleAllocation P xPa0 p0) :
    ∃ RStar : ℝ, Tendsto (fun j ↦
        sumRateSic P (bcdTrajectorySic P l0 lMin numTrials gdIters xPa0 p0 j).1
          (bcdTrajectorySic P l0 lMin numTrials gdIters xPa0 p0 j).2)
        atTop (𝓝 RStar) := by
  let rSeq : ℕ → ℝ := fun j ↦ sumRateSic P
    (bcdTrajectorySic P l0 lMin numTrials gdIters xPa0 p0 j).1
    (bcdTrajectorySic P l0 lMin numTrials gdIters xPa0 p0 j).2
  have hmono : Monotone rSeq :=
    bcdTrajectorySic_sumRateSic_monotone P l0 lMin numTrials gdIters hsigma hPmax h0
  have hbdd : BddAbove (Set.range rSeq) := by
    refine ⟨sumRateUpperBound P, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hj := isFeasibleAllocation_bcdTrajectorySic P l0 lMin numTrials gdIters h0 hPmax j
    exact sumRateSic_le_sumRateUpperBound P _ ((isFeasibleAllocation_iff P _ _).mp hj).2 hsigma hd
  exact ⟨⨆ j, rSeq j, tendsto_atTop_ciSup hmono hbdd⟩

/-! ### Section 3: Section IV Analytical Comparisons & Intended-Domain Non-Vacuity -/

/-- Set of achievable MMSE-SIC sum-rates over all feasible PASS allocations `(xPa, p)`. -/
def passSumRateSicSet (P : UplinkPass N M) : Set ℝ :=
  {r : ℝ | ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r = sumRateSic P xPa p}
/-- Definitional unfolding of `passSumRateSicSet`. -/
theorem passSumRateSicSet_def (P : UplinkPass N M) :
    passSumRateSicSet P =
      {r : ℝ | ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r = sumRateSic P xPa p} := by rfl

/-- Set of achievable MMSE-nSIC sum-rates over all feasible PASS allocations `(xPa, p)`. -/
def passSumRateNsicSet (P : UplinkPass N M) : Set ℝ :=
  {r : ℝ | ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r = sumRateNsic P xPa p}
/-- Definitional unfolding of `passSumRateNsicSet`. -/
theorem passSumRateNsicSet_def (P : UplinkPass N M) :
    passSumRateNsicSet P =
      {r : ℝ | ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r = sumRateNsic P xPa p} := by rfl

/-- Uniform upper bound on `passSumRateSicSet P` when $\sigma > 0$ and $d > 0$. -/
theorem bddAbove_passSumRateSicSet (P : UplinkPass N M)
    (hsigma : 0 < P.sigma) (hd : 0 < P.d) : BddAbove (passSumRateSicSet P) := by
  refine ⟨sumRateUpperBound P, ?_⟩
  rintro _ ⟨xPa, p, hfeas, rfl⟩
  exact sumRateSic_le_sumRateUpperBound P xPa
    ((isFeasibleAllocation_iff P xPa p).mp hfeas).2 hsigma hd

/-- Uniform upper bound on `passSumRateNsicSet P` when $\sigma > 0$ and $d > 0$. -/
theorem bddAbove_passSumRateNsicSet (P : UplinkPass N M)
    (hsigma : 0 < P.sigma) (hd : 0 < P.d) : BddAbove (passSumRateNsicSet P) := by
  refine ⟨sumRateUpperBound P, ?_⟩
  rintro _ ⟨xPa, p, hfeas, rfl⟩
  exact sumRateNsic_le_sumRateUpperBound P xPa
    ((isFeasibleAllocation_iff P xPa p).mp hfeas).2 hsigma hd

/-- Dominance of `sSup (passSumRateSicSet P)` over the conventional centered array
`conventionalX N`. -/
theorem conventionalSumRateSic_le_sSup_passSumRateSic (P : UplinkPass N M)
    (hDx : 0 ≤ P.Dx) (hsigma : 0 < P.sigma) (hd : 0 < P.d)
    {p : Fin M → ℝ} (hp : IsFeasiblePower P p) :
    sumRateSic P (conventionalX N) p ≤ sSup (passSumRateSicSet P) :=
  le_csSup (bddAbove_passSumRateSicSet P hsigma hd)
    ⟨conventionalX N, p, (isFeasibleAllocation_iff P _ _).mpr
      ⟨isFeasiblePosition_conventionalX P hDx, hp⟩, rfl⟩

/-- Dominance of `sSup (passSumRateNsicSet P)` over the conventional centered array
`conventionalX N`. -/
theorem conventionalSumRateNsic_le_sSup_passSumRateNsic (P : UplinkPass N M)
    (hDx : 0 ≤ P.Dx) (hsigma : 0 < P.sigma) (hd : 0 < P.d)
    {p : Fin M → ℝ} (hp : IsFeasiblePower P p) :
    sumRateNsic P (conventionalX N) p ≤ sSup (passSumRateNsicSet P) :=
  le_csSup (bddAbove_passSumRateNsicSet P hsigma hd)
    ⟨conventionalX N, p, (isFeasibleAllocation_iff P _ _).mpr
      ⟨isFeasiblePosition_conventionalX P hDx, hp⟩, rfl⟩

/-- Dominance of optimal PASS MMSE-SIC sum-rate over MMSE-nSIC sum-rate (Section IV). -/
theorem sSup_passSumRateNsicSet_le_sSup_passSumRateSicSet (P : UplinkPass N M)
    (hDx : 0 ≤ P.Dx) (hPmax : 0 ≤ P.Pmax) (hsigma : 0 < P.sigma) (hd : 0 < P.d) :
    sSup (passSumRateNsicSet P) ≤ sSup (passSumRateSicSet P) := by
  have hne : (passSumRateNsicSet P).Nonempty :=
    ⟨sumRateNsic P (conventionalX N) (fun _ ↦ 0), conventionalX N, fun _ ↦ 0,
      (isFeasibleAllocation_iff P _ _).mpr
        ⟨isFeasiblePosition_conventionalX P hDx, isFeasiblePower_zero P hPmax⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨xPa, p, hfeas, rfl⟩
  have hp := ((isFeasibleAllocation_iff P xPa p).mp hfeas).2
  exact (sumRateNsic_le_sumRateSic P xPa p hsigma hp.nonneg).trans
    (le_csSup (bddAbove_passSumRateSicSet P hsigma hd) ⟨xPa, p, hfeas, rfl⟩)

private theorem sumRateSic_eq_of_fields_eq {P1 P2 : UplinkPass N M} (hc : P1.c = P2.c)
    (hfc : P1.fc = P2.fc) (hneff : P1.neff = P2.neff) (hDy : P1.Dy = P2.Dy) (hd : P1.d = P2.d)
    (hx0 : P1.x0 = P2.x0) (hsigma : P1.sigma = P2.sigma) (huserX : P1.userX = P2.userX)
    (huserY : P1.userY = P2.userY) (xPa : Fin N → ℝ) (p : Fin M → ℝ) :
    sumRateSic P1 xPa p = sumRateSic P2 xPa p := by
  have heff (m : Fin M) : effectiveChannel P1 xPa m = effectiveChannel P2 xPa m := by
    ext n
    simp only [effectiveChannel_apply, phaseShiftVec_apply, waveguidePhase_def,
      guidedWavelength_def, wavelength_def, spatialChannel_apply, pathLossCoeff_def,
      userPaDist_def, userPosition_def, paPosition_def, waveguideY_def,
      hc, hfc, hneff, hDy, hd, hx0, huserX, huserY]
  simp only [sumRateSic_def, sicSinr_def, sicInterferenceMatrix_def, interferenceMatrix_def,
    heff, hsigma]

/-- Monotonicity of `sSup (passSumRateSicSet P)` with respect to $P_{\max}$ (Section IV). -/
theorem sSup_passSumRateSicSet_mono_Pmax {P1 P2 : UplinkPass N M}
    (hP : P2 = { P1 with Pmax := P2.Pmax }) (hPmax_le : P1.Pmax ≤ P2.Pmax)
    (hsigma : 0 < P1.sigma) (hd : 0 < P1.d) (hDx : 0 ≤ P1.Dx) (hPmax : 0 ≤ P1.Pmax) :
    sSup (passSumRateSicSet P1) ≤ sSup (passSumRateSicSet P2) := by
  set P2' : UplinkPass N M := { P1 with Pmax := P2.Pmax }
  rw [show P2 = P2' from hP]
  have hne : (passSumRateSicSet P1).Nonempty :=
    ⟨sumRateSic P1 (conventionalX N) (fun _ ↦ 0), conventionalX N, fun _ ↦ 0,
      (isFeasibleAllocation_iff P1 _ _).mpr
        ⟨isFeasiblePosition_conventionalX P1 hDx, isFeasiblePower_zero P1 hPmax⟩, rfl⟩
  refine csSup_le_csSup (bddAbove_passSumRateSicSet P2' hsigma hd) hne ?_
  rintro _ ⟨xPa, p, hfeas, rfl⟩
  rw [isFeasibleAllocation_iff] at hfeas
  refine ⟨xPa, p, (isFeasibleAllocation_iff P2' _ _).mpr
    ⟨(isFeasiblePosition_iff P2' xPa).mpr ((isFeasiblePosition_iff P1 xPa).mp hfeas.1), ?_⟩,
    sumRateSic_eq_of_fields_eq (P1 := P1) (P2 := P2') rfl rfl rfl rfl rfl rfl rfl rfl rfl xPa p⟩
  rw [isFeasiblePower_iff] at hfeas ⊢
  exact fun m ↦ ⟨(hfeas.2 m).1, (hfeas.2 m).2.trans hPmax_le⟩

/-- Unconditional intended-domain non-vacuity witness on `simulationPass` ($N = 4, M = 4$):
`simulationPass` is admissible, `(conventionalX 4, fun _ ↦ simulationPass.Pmax)` is feasible with
positive MMSE-SIC sum-rate, every Algorithm 2 iterate stays feasible, and the sum-rate trajectory
monotonically converges to $R^\star \in (0, \mathrm{sumRateUpperBound}\ \mathrm{simulationPass}]$.
-/
theorem simulationPass_bcd_nonvacuity :
    let x0 : Fin 4 → ℝ := conventionalX 4
    let p0 : Fin 4 → ℝ := fun _ ↦ simulationPass.Pmax
    let traj := bcdTrajectorySic simulationPass 1 (1 / 10) (gdBacktrackTrials 1 (1 / 10)) 1 x0 p0
    AdmissiblePass simulationPass ∧
      IsFeasibleAllocation simulationPass x0 p0 ∧
      0 < sumRateSic simulationPass x0 p0 ∧
      (∀ j, IsFeasibleAllocation simulationPass (traj j).1 (traj j).2) ∧
      Monotone (fun j ↦ sumRateSic simulationPass (traj j).1 (traj j).2) ∧
      ∃ RStar : ℝ, 0 < RStar ∧ RStar ≤ sumRateUpperBound simulationPass ∧
        Tendsto (fun j ↦ sumRateSic simulationPass (traj j).1 (traj j).2) atTop (𝓝 RStar) := by
  intro x0 p0 traj
  have hAdm := admissiblePass_simulationPass
  have h0 : IsFeasibleAllocation simulationPass x0 p0 :=
    isFeasibleAllocation_conventional_maxPower simulationPass hAdm.Dx_nonneg hAdm.Pmax_nonneg
  have hp0 : IsFeasiblePower simulationPass p0 :=
    ((isFeasibleAllocation_iff simulationPass x0 p0).mp h0).2
  have hrate_pos : 0 < sumRateSic simulationPass x0 p0 := by
    rw [sumRateSic_def]
    refine Finset.sum_pos (fun m _ ↦ Real.log_pos ?_) Finset.univ_nonempty
    linarith [sicSinr_pos hAdm x0 p0 m hp0.nonneg hAdm.hPmax]
  have hfeas_traj := isFeasibleAllocation_bcdTrajectorySic simulationPass 1 (1 / 10)
    (gdBacktrackTrials 1 (1 / 10)) 1 h0 hAdm.Pmax_nonneg
  have hmono := bcdTrajectorySic_sumRateSic_monotone simulationPass 1 (1 / 10)
    (gdBacktrackTrials 1 (1 / 10)) 1 hAdm.hsigma hAdm.Pmax_nonneg h0
  obtain ⟨RStar, hconv⟩ := bcdTrajectorySic_sumRateSic_converges simulationPass 1 (1 / 10)
    (gdBacktrackTrials 1 (1 / 10)) 1 hAdm.hsigma hAdm.hd hAdm.Pmax_nonneg h0
  have hle0 : sumRateSic simulationPass x0 p0 ≤ RStar := by
    simpa only [bcdTrajectorySic_zero] using hmono.ge_of_tendsto hconv 0
  have hRStar_pos : 0 < RStar := by linarith
  have hRStar_ub : RStar ≤ sumRateUpperBound simulationPass := le_of_tendsto hconv
    (Eventually.of_forall fun j ↦ sumRateSic_le_sumRateUpperBound simulationPass _
      ((isFeasibleAllocation_iff simulationPass _ _).mp (hfeas_traj j)).2 hAdm.hsigma hAdm.hd)
  exact ⟨hAdm, h0, hrate_pos, hfeas_traj, hmono, RStar, hRStar_pos, hRStar_ub, hconv⟩

end Papers.arxiv_2504_16577
