module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halina Wiśniewska, "Weierstrass functions
   and a generalization of the additive-multiplicative Weierstrass inequality",
   arXiv:2512.04650 (v1), https://arxiv.org/abs/2512.04650. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LogConcave
public import PaperLib.Analysis.SpecialFunctions.GammaQuadrant.DigammaQuadrant
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2512_04650.Criteria

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Weierstrass Properties of Rescaled Euler Gamma Functions

Formalization of the Euler Gamma function theory in Section 5 of Halina Wiśniewska, *"Weierstrass
functions and a generalization of the additive-multiplicative Weierstrass inequality"*
(`arXiv:2512.04650v1`), covering the rescaled Gamma family `Γ_{a}(x) = Γ(a * x) / Γ(a)`, the
unique global minimizer `x_min` of `Real.Gamma` on `(0, ∞)` and threshold `x_1 = x_min - 1`, the
Finol–Wójtowicz submultiplicativity threshold `ξ`, the `C^2` log-convexity criterion for
`l`-Weierstrass functions, and the resulting multiplicative-additive Gamma inequalities.

## Main declarations

* `Papers.arxiv_2512_04650.gammaScaled`, `Papers.arxiv_2512_04650.gammaScaled_def`,
  `Papers.arxiv_2512_04650.gammaScaled_apply`, `Papers.arxiv_2512_04650.gammaScaled_one`,
  `Papers.arxiv_2512_04650.gammaScaled_pos`, `Papers.arxiv_2512_04650.mul_gammaScaled_eq`,
  `Papers.arxiv_2512_04650.contDiffOn_gammaScaled_Ioi`,
  `Papers.arxiv_2512_04650.convexOn_log_gammaScaled_Ioi`,
  `Papers.arxiv_2512_04650.logConvexOn_gammaScaled_Ioi`:
  the rescaled Euler Gamma function `Γ_{a}(x) = Γ(a * x) / Γ(a)`, its normalization, positivity,
  shift identity, smoothness, and log-convexity on `(0, ∞)`.
* `Papers.arxiv_2512_04650.existsUnique_digamma_eq_zero_Ioi`,
  `Papers.arxiv_2512_04650.gammaMinPoint`,
  `Papers.arxiv_2512_04650.gammaMinPoint_eq_gammaMinPos`,
  `Papers.arxiv_2512_04650.gammaMinPoint_spec`,
  `Papers.arxiv_2512_04650.gammaMinPoint_eq`, `Papers.arxiv_2512_04650.gammaMinPoint_pos`,
  `Papers.arxiv_2512_04650.digamma_gammaMinPoint`,
  `Papers.arxiv_2512_04650.gammaMinPoint_mem_Ioo`,
  `Papers.arxiv_2512_04650.gammaMinPoint_lt_three_halves`,
  `Papers.arxiv_2512_04650.strictAntiOn_gamma_Ioc_gammaMinPoint`,
  `Papers.arxiv_2512_04650.strictMonoOn_gamma_Ici_gammaMinPoint`,
  `Papers.arxiv_2512_04650.gamma_gammaMinPoint_lt_of_ne`,
  `Papers.arxiv_2512_04650.isMinOn_gamma_Ioi_gammaMinPoint`,
  `Papers.arxiv_2512_04650.gammaMinPoint_unique_min`,
  `Papers.arxiv_2512_04650.existsUnique_isMinOn_gamma_Ioi`,
  `Papers.arxiv_2512_04650.gammaThresholdOne`,
  `Papers.arxiv_2512_04650.gammaThresholdOne_def`,
  `Papers.arxiv_2512_04650.gammaThresholdOne_pos`,
  `Papers.arxiv_2512_04650.gammaThresholdOne_lt_one`,
  `Papers.arxiv_2512_04650.gammaThresholdOne_lt_half`:
  the unique global minimizer `x_min ∈ (1, 3/2)` of `Real.Gamma` on `(0, ∞)` (reusing
  `Real.gammaMinPos`), piecewise strict monotonicity of `Real.Gamma`, and the threshold
  `x_1 = x_min - 1 ∈ (0, 1/2)`.
* `Papers.arxiv_2512_04650.gammaSubmultSeries`,
  `Papers.arxiv_2512_04650.gammaSubmultSeries_def`,
  `Papers.arxiv_2512_04650.summable_gammaSubmultSeries`,
  `Papers.arxiv_2512_04650.digamma_add_mul_polygamma_one_eq`,
  `Papers.arxiv_2512_04650.digamma_add_one_add_mul_polygamma_one_eq`,
  `Papers.arxiv_2512_04650.gammaSubmultSeries_zero`,
  `Papers.arxiv_2512_04650.gammaSubmultSeries_one`,
  `Papers.arxiv_2512_04650.strictMonoOn_gammaSubmultSeries_Ici_zero`,
  `Papers.arxiv_2512_04650.continuousOn_gammaSubmultSeries_Ici_zero`,
  `Papers.arxiv_2512_04650.existsUnique_gammaSubmultSeries_eq_eulerMascheroniConstant`,
  `Papers.arxiv_2512_04650.existsUnique_gammaSubmultSeries_eq_eulerMascheroniConstant_Ioi`,
  `Papers.arxiv_2512_04650.gammaSubmultThreshold`,
  `Papers.arxiv_2512_04650.gammaSubmultThreshold_spec`,
  `Papers.arxiv_2512_04650.gammaSubmultThreshold_eq`,
  `Papers.arxiv_2512_04650.gammaSubmultThreshold_eq_of_pos`,
  `Papers.arxiv_2512_04650.gammaSubmultThreshold_pos`,
  `Papers.arxiv_2512_04650.gammaSubmultThreshold_lt_one`,
  `Papers.arxiv_2512_04650.gammaSubmultSeries_gammaSubmultThreshold`,
  `Papers.arxiv_2512_04650.gammaSubmultThreshold_lt_gammaThresholdOne`,
  `Papers.arxiv_2512_04650.antitoneOn_mul_digamma_Ioc_gammaSubmultThreshold`,
  `Papers.arxiv_2512_04650.isSubmultiplicativeOn_gammaScaled`:
  Finol–Wójtowicz threshold `ξ ∈ (0, x_1)` (unique on `(0, ∞)`) and submultiplicativity of
  `gammaScaled a` on `(0, 1]` for `a ∈ (0, ξ]`.
* `Papers.arxiv_2512_04650.deriv2_mul_sub_sq_nonneg_of_convexOn_log`,
  `Papers.arxiv_2512_04650.convexOn_log_of_deriv2_mul_sub_sq_nonneg`,
  `Papers.arxiv_2512_04650.convexOn_log_iff_deriv2_mul_sub_sq_nonneg`,
  `Papers.arxiv_2512_04650.logConvexOn_iff_deriv2_mul_sub_sq_nonneg_Ioo`,
  `Papers.arxiv_2512_04650.logConvexOn_iff_deriv2_mul_sub_sq_nonneg`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_of_logConvex_of_strictAntiOn`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_of_logConvex_of_strictMonoOn`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_of_logConvexOn_of_strictAntiOn`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_of_logConvexOn_of_strictMonoOn`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_exp_sub_one_Ici_one`:
  second-order characterization of `C^2` log-convexity, the log-convex `l`-Weierstrass
  criterion in both `Convex.LogConvexOn` and `ConvexOn ℝ J (Real.log ∘ f)` forms, and a
  non-degenerate increasing witness on `[1, ∞)`.
* `Papers.arxiv_2512_04650.isLeftWeierstrass_gammaScaled`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_gammaScaled`,
  `Papers.arxiv_2512_04650.exists_isWeierstrassFun_gammaScaled`,
  `Papers.arxiv_2512_04650.gammaScaled_mul_ge`,
  `Papers.arxiv_2512_04650.gamma_mul_mul_ge`,
  `Papers.arxiv_2512_04650.gamma_mul_div_ge`,
  `Papers.arxiv_2512_04650.exists_gamma_mul_div_ge`:
  `l`-Weierstrass and Weierstrass properties of `gammaScaled a` on `(0, 1]`, the resulting
  additive-multiplicative Euler Gamma inequalities, and unconditional non-degenerate witnesses.

## Source correspondence

* `WeierstrassaInequality.tex` (Section 5, `arXiv:2512.04650v1`):
  * Definition of `Γ_{a}` (line 349): `Papers.arxiv_2512_04650.gammaScaled`,
    `Papers.arxiv_2512_04650.gammaScaled_one`, `Papers.arxiv_2512_04650.gammaScaled_pos`.
  * Lemma 1 (`\cite[Theorem 8 (i)]{Finol-Wojt}`, lines 351–353):
    `Papers.arxiv_2512_04650.gammaSubmultSeries`,
    `Papers.arxiv_2512_04650.existsUnique_gammaSubmultSeries_eq_eulerMascheroniConstant_Ioi`,
    `Papers.arxiv_2512_04650.gammaSubmultThreshold`,
    `Papers.arxiv_2512_04650.isSubmultiplicativeOn_gammaScaled`.
  * Unique minimum `x_min` and `x_1 = x_min - 1` (line 356):
    `Papers.arxiv_2512_04650.gammaMinPoint`,
    `Papers.arxiv_2512_04650.gammaMinPoint_eq_gammaMinPos`,
    `Papers.arxiv_2512_04650.isMinOn_gamma_Ioi_gammaMinPoint`,
    `Papers.arxiv_2512_04650.gammaMinPoint_unique_min`,
    `Papers.arxiv_2512_04650.gammaThresholdOne`.
  * Equation `\label{D}` (lines 367–370):
    `Papers.arxiv_2512_04650.deriv2_mul_sub_sq_nonneg_of_convexOn_log`,
    `Papers.arxiv_2512_04650.convexOn_log_iff_deriv2_mul_sub_sq_nonneg`,
    `Papers.arxiv_2512_04650.logConvexOn_iff_deriv2_mul_sub_sq_nonneg_Ioo`,
    `Papers.arxiv_2512_04650.logConvexOn_iff_deriv2_mul_sub_sq_nonneg`.
  * Lemma 2 (`\label{lem-dwoch-fun}`, lines 374–380):
    `Papers.arxiv_2512_04650.isLeftWeierstrass_of_logConvex_of_strictAntiOn`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_of_logConvex_of_strictMonoOn`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_of_logConvexOn_of_strictAntiOn`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_of_logConvexOn_of_strictMonoOn`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_exp_sub_one_Ici_one`.
  * Theorem 4 (`\label{tw-o-gamma}`, lines 358–362):
    `Papers.arxiv_2512_04650.logConvexOn_gammaScaled_Ioi`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_gammaScaled`,
    `Papers.arxiv_2512_04650.isWeierstrassFun_gammaScaled`,
    `Papers.arxiv_2512_04650.exists_isWeierstrassFun_gammaScaled`.
  * Corollary 5 (`\label{e1}`, lines 426–435):
    `Papers.arxiv_2512_04650.gammaScaled_mul_ge`,
    `Papers.arxiv_2512_04650.gamma_mul_mul_ge` (stated on the full range `a ∈ (0, x_1]`).
  * Corollary 6 (lines 440–445): `Papers.arxiv_2512_04650.gamma_mul_div_ge`,
    `Papers.arxiv_2512_04650.exists_gamma_mul_div_ge` (stated on the full range `a ∈ (0, x_1]`).

## Formalization notes

* In Corollary 6 (`WeierstrassaInequality.tex`, line 443, `arXiv:2512.04650v1`), the left-hand side
  argument is printed as `xy / a` (with unbound `x, y`) instead of `u * v / a` following the
  substitution `u = ax`, `v = ay` on line 437; `Papers.arxiv_2512_04650.gamma_mul_div_ge` uses the
  intended argument `u * v / a` (see `Papers/arxiv_2512_04650/README.md`,
  `## Formalization Notes`).
* Theorem 4 and Corollaries 5–6 are formalized over the full
  range `0 < a ≤ gammaThresholdOne` (specializing to `0 < a < gammaThresholdOne`), while
  `Papers.arxiv_2512_04650.gammaMinPoint` reuses the canonical PaperLib minimizer
  `Real.gammaMinPos` from `PaperLib.Analysis.SpecialFunctions.GammaQuadrant.DigammaQuadrant`.
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2512_04650

section RescaledGamma

private lemma real_ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : x ≠ -(k : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma contDiffAt_gamma_of_pos {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ Real.Gamma x := by
  have hre : 0 < (x : ℂ).re := by simpa using hx
  have hdiff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    refine (Complex.differentiableAt_Gamma z fun k hk ↦ ?_).differentiableWithinAt
    have hzk := congrArg Complex.re hk
    simp only [Complex.neg_re, Complex.natCast_re] at hzk
    linarith [show 0 < z.re from hz, Nat.cast_nonneg (α := ℝ) k]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hana : AnalyticAt ℂ Complex.Gamma (x : ℂ) :=
    (hdiff.analyticOnNhd hopen) (x : ℂ) hre
  have hre_c : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (Complex.Gamma (y : ℂ)).re) x :=
    hana.contDiffAt.real_of_complex
  have heq : (fun y : ℝ ↦ (Complex.Gamma (y : ℂ)).re) = Real.Gamma := by
    ext y
    rw [Complex.Gamma_ofReal, Complex.ofReal_re]
  rwa [heq] at hre_c

private lemma contDiffOn_gamma_Ioi : ContDiffOn ℝ ∞ Real.Gamma (Set.Ioi 0) :=
  fun _ hx ↦ (contDiffAt_gamma_of_pos hx).contDiffWithinAt

private lemma hasDerivAt_gamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) x := by
  have hdiff : HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
    (Real.differentiableAt_Gamma (real_ne_neg_nat_of_pos hx)).hasDerivAt
  have hlog : Real.digamma x = deriv Real.Gamma x / Real.Gamma x := by
    rw [Real.digamma_def, logDeriv_apply]
  have hΓ : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hderiv : deriv Real.Gamma x = Real.Gamma x * Real.digamma x := by
    rw [hlog]
    field_simp [hΓ]
  rwa [hderiv] at hdiff

/-- Rescaled Euler gamma function `Γ_{a}(x) = Γ(a * x) / Γ(a)`. -/
@[expose] noncomputable def gammaScaled (a x : ℝ) : ℝ :=
  Real.Gamma (a * x) / Real.Gamma a

/-- Definitional equality for `Papers.arxiv_2512_04650.gammaScaled`. -/
theorem gammaScaled_def (a : ℝ) :
    gammaScaled a = fun x ↦ Real.Gamma (a * x) / Real.Gamma a :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2512_04650.gammaScaled`. -/
@[simp, grind =]
theorem gammaScaled_apply (a x : ℝ) :
    gammaScaled a x = Real.Gamma (a * x) / Real.Gamma a :=
  rfl

/-- Normalization at `1`: for `0 < a`, `gammaScaled a 1 = 1`. -/
theorem gammaScaled_one {a : ℝ} (ha : 0 < a) : gammaScaled a 1 = 1 := by
  simp [(Real.Gamma_pos_of_pos ha).ne']

/-- Positivity of `gammaScaled a x` for `0 < a` and `0 < x`. -/
theorem gammaScaled_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 < gammaScaled a x :=
  div_pos (Real.Gamma_pos_of_pos (mul_pos ha hx)) (Real.Gamma_pos_of_pos ha)

/-- Shift identity `x * Γ_{a}(x) = Γ(a * x + 1) / Γ(a + 1)` for `0 < a` and `0 < x`. -/
theorem mul_gammaScaled_eq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x * gammaScaled a x = Real.Gamma (a * x + 1) / Real.Gamma (a + 1) := by
  have hax : 0 < a * x := mul_pos ha hx
  rw [gammaScaled_apply, Real.Gamma_add_one hax.ne', Real.Gamma_add_one ha.ne']
  field_simp [ha.ne', (Real.Gamma_pos_of_pos ha).ne']

/-- Smoothness of `gammaScaled a` on `(0, ∞)` for `0 < a`. -/
theorem contDiffOn_gammaScaled_Ioi {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ∞ (gammaScaled a) (Set.Ioi 0) := by
  have hlin : ContDiffOn ℝ ∞ (fun x : ℝ ↦ a * x) (Set.Ioi 0) :=
    contDiffOn_const.mul contDiffOn_id
  have hcomp : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.Gamma (a * x)) (Set.Ioi 0) :=
    contDiffOn_gamma_Ioi.comp hlin fun _ hx ↦ mul_pos ha hx
  simpa only [gammaScaled_def] using hcomp.div_const (Real.Gamma a)

/-- Log-convexity of `gammaScaled a` on `(0, ∞)` for `0 < a`. -/
theorem convexOn_log_gammaScaled_Ioi {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Set.Ioi 0) (Real.log ∘ gammaScaled a) := by
  refine ⟨convex_Ioi 0, fun x hx y hy t s ht hs hts ↦ ?_⟩
  have hΓa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hax : 0 < a * x := mul_pos ha hx
  have hay : 0 < a * y := mul_pos ha hy
  have hxy : 0 < t * x + s * y := by
    rcases eq_or_lt_of_le ht with rfl | ht'
    · rw [zero_mul, zero_add]
      have hs1 : s = 1 := by linarith
      simpa [hs1] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ht' hx) (mul_nonneg hs (le_of_lt hy))
  have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr hax) (Set.mem_Ioi.mpr hay) ht hs hts
  simp only [Function.comp_apply, smul_eq_mul] at hconv ⊢
  have hlin : a * (t * x + s * y) = t * (a * x) + s * (a * y) := by ring
  rw [gammaScaled_apply, gammaScaled_apply, gammaScaled_apply,
    Real.log_div (Real.Gamma_pos_of_pos (mul_pos ha hxy)).ne' hΓa.ne',
    Real.log_div (Real.Gamma_pos_of_pos hax).ne' hΓa.ne',
    Real.log_div (Real.Gamma_pos_of_pos hay).ne' hΓa.ne', hlin]
  have hsub :
      t * (Real.log (Real.Gamma (a * x)) - Real.log (Real.Gamma a)) +
          s * (Real.log (Real.Gamma (a * y)) - Real.log (Real.Gamma a)) =
        t * Real.log (Real.Gamma (a * x)) + s * Real.log (Real.Gamma (a * y)) -
          Real.log (Real.Gamma a) := by
    linear_combination (Real.log (Real.Gamma a)) * (-hts)
  linarith

/-- Canonical `Convex.LogConvexOn` log-convexity of `gammaScaled a` on `(0, ∞)` for `0 < a`. -/
theorem logConvexOn_gammaScaled_Ioi {a : ℝ} (ha : 0 < a) :
    Convex.LogConvexOn (Set.Ioi 0) (gammaScaled a) :=
  (Convex.logConvexOn_iff_convexOn_log fun _ hx ↦ gammaScaled_pos ha hx).mpr
    (convexOn_log_gammaScaled_Ioi ha)

end RescaledGamma

section GammaMinimum

/-- Existence and uniqueness of a zero of `Real.digamma` on `(0, ∞)`. -/
theorem existsUnique_digamma_eq_zero_Ioi : ∃! x ∈ Set.Ioi (0 : ℝ), Real.digamma x = 0 := by
  obtain ⟨x, ⟨hx0, hxd⟩, huniq⟩ := Real.existsUnique_pos_digamma_eq_zero
  exact ⟨x, ⟨Set.mem_Ioi.mpr hx0, hxd⟩, fun y ⟨hy0, hyd⟩ ↦ huniq y ⟨Set.mem_Ioi.mp hy0, hyd⟩⟩

/-- Unique global minimizer of `Real.Gamma` on `(0, ∞)`, equal to `Real.gammaMinPos` and
characterized by `Real.digamma gammaMinPoint = 0`. -/
@[expose] noncomputable def gammaMinPoint : ℝ :=
  Real.gammaMinPos

/-- `Papers.arxiv_2512_04650.gammaMinPoint` coincides with `Real.gammaMinPos`. -/
theorem gammaMinPoint_eq_gammaMinPos : gammaMinPoint = Real.gammaMinPos :=
  rfl

/-- Defining specification of `Papers.arxiv_2512_04650.gammaMinPoint`. -/
theorem gammaMinPoint_spec :
    gammaMinPoint ∈ Set.Ioi (0 : ℝ) ∧ Real.digamma gammaMinPoint = 0 := by
  rw [gammaMinPoint_eq_gammaMinPos]
  exact ⟨Set.mem_Ioi.mpr Real.gammaMinPos_pos, Real.digamma_gammaMinPos⟩

/-- Uniqueness characterization of `Papers.arxiv_2512_04650.gammaMinPoint`. -/
theorem gammaMinPoint_eq {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) (hdig : Real.digamma x = 0) :
    x = gammaMinPoint := by
  rw [gammaMinPoint_eq_gammaMinPos]
  exact Real.eq_gammaMinPos_of_digamma_eq_zero (Set.mem_Ioi.mp hx) hdig

/-- `gammaMinPoint` is strictly positive. -/
theorem gammaMinPoint_pos : 0 < gammaMinPoint := by
  rw [gammaMinPoint_eq_gammaMinPos]
  exact Real.gammaMinPos_pos

/-- `Real.digamma` vanishes at `gammaMinPoint`. -/
theorem digamma_gammaMinPoint : Real.digamma gammaMinPoint = 0 := by
  rw [gammaMinPoint_eq_gammaMinPos]
  exact Real.digamma_gammaMinPos

/-- `gammaMinPoint` lies in the open interval `(1, 2)`. -/
theorem gammaMinPoint_mem_Ioo : gammaMinPoint ∈ Set.Ioo (1 : ℝ) 2 := by
  rw [gammaMinPoint_eq_gammaMinPos]
  exact ⟨Real.one_lt_gammaMinPos, Real.gammaMinPos_lt_two⟩

private lemma digamma_three_halves_pos : 0 < Real.digamma (3 / 2) := by
  have hhalf : Real.digamma (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
    apply Complex.ofReal_injective
    push_cast
    rw [← Complex.digamma_ofReal, Complex.ofReal_log zero_le_two]
    simpa using Complex.digamma_one_half
  have h32 : Real.digamma (3 / 2) = Real.digamma (1 / 2) + 2 := by
    have h := Real.digamma_apply_add_one (real_ne_neg_nat_of_pos (by norm_num : (0 : ℝ) < 1 / 2))
    norm_num at h ⊢
    exact h
  have hγ := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 16
  have hseq : Real.eulerMascheroniSeq' 16 = (harmonic 16 : ℝ) - 4 * Real.log 2 := by
    simp only [Real.eulerMascheroniSeq', Nat.ofNat_pos, ne_of_gt, ↓reduceIte]
    have hlog16 : Real.log ((16 : ℕ) : ℝ) = 4 * Real.log 2 := by
      rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog16]
  have hhar : harmonic 16 < (3381 / 1000 : ℚ) := by
    simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hharR : (harmonic 16 : ℝ) < 3381 / 1000 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hhar
  have hlog2 := Real.log_two_gt_d9
  linarith

/-- Upper bound `gammaMinPoint < 3 / 2`. -/
theorem gammaMinPoint_lt_three_halves : gammaMinPoint < 3 / 2 := by
  have hlt : Real.digamma gammaMinPoint < Real.digamma (3 / 2) := by
    rw [digamma_gammaMinPoint]
    exact digamma_three_halves_pos
  exact (Real.strictMonoOn_digamma_Ioi.lt_iff_lt gammaMinPoint_pos (by norm_num)).mp hlt

/-- `Real.Gamma` is strictly decreasing on `(0, gammaMinPoint]`. -/
theorem strictAntiOn_gamma_Ioc_gammaMinPoint :
    StrictAntiOn Real.Gamma (Set.Ioc 0 gammaMinPoint) := by
  rw [gammaMinPoint_eq_gammaMinPos]
  exact Real.strictAntiOn_Gamma_Ioc_gammaMinPos

/-- `Real.Gamma` is strictly increasing on `[gammaMinPoint, ∞)`. -/
theorem strictMonoOn_gamma_Ici_gammaMinPoint :
    StrictMonoOn Real.Gamma (Set.Ici gammaMinPoint) := by
  rw [gammaMinPoint_eq_gammaMinPos]
  exact Real.strictMonoOn_Gamma_Ici_gammaMinPos

/-- `gammaMinPoint` is a strict global minimizer of `Real.Gamma` on `(0, ∞)`. -/
theorem gamma_gammaMinPoint_lt_of_ne {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ))
    (hne : x ≠ gammaMinPoint) :
    Real.Gamma gammaMinPoint < Real.Gamma x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_gamma_Ioc_gammaMinPoint ⟨hx, hlt.le⟩ ⟨gammaMinPoint_pos, le_rfl⟩ hlt
  · exact strictMonoOn_gamma_Ici_gammaMinPoint le_rfl hgt.le hgt

/-- `gammaMinPoint` minimizes `Real.Gamma` on `(0, ∞)`. -/
theorem isMinOn_gamma_Ioi_gammaMinPoint : IsMinOn Real.Gamma (Set.Ioi 0) gammaMinPoint := by
  rw [gammaMinPoint_eq_gammaMinPos, isMinOn_iff]
  intro x hx
  exact Real.Gamma_gammaMinPos_le (Set.mem_Ioi.mp hx)

/-- Any minimizer of `Real.Gamma` on `(0, ∞)` equals `gammaMinPoint`. -/
theorem gammaMinPoint_unique_min {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ))
    (hmin : IsMinOn Real.Gamma (Set.Ioi 0) x) :
    x = gammaMinPoint := by
  by_contra hne
  have hlt := gamma_gammaMinPoint_lt_of_ne hx hne
  have hle : Real.Gamma x ≤ Real.Gamma gammaMinPoint :=
    isMinOn_iff.mp hmin gammaMinPoint gammaMinPoint_pos
  linarith

/-- `gammaMinPoint` is the unique minimizer of `Real.Gamma` on `(0, ∞)`. -/
theorem existsUnique_isMinOn_gamma_Ioi :
    ∃! x ∈ Set.Ioi (0 : ℝ), IsMinOn Real.Gamma (Set.Ioi 0) x :=
  ⟨gammaMinPoint, ⟨gammaMinPoint_pos, isMinOn_gamma_Ioi_gammaMinPoint⟩,
    fun _ hx ↦ gammaMinPoint_unique_min hx.1 hx.2⟩

/-- Threshold `gammaMinPoint - 1` (approximately `0.4616`), where `gammaMinPoint` is the unique
global minimizer of `Real.Gamma` on `(0, ∞)`. -/
@[expose] noncomputable def gammaThresholdOne : ℝ :=
  gammaMinPoint - 1

/-- Definitional equality for `Papers.arxiv_2512_04650.gammaThresholdOne`. -/
theorem gammaThresholdOne_def : gammaThresholdOne = gammaMinPoint - 1 :=
  rfl

/-- `gammaThresholdOne` is strictly positive. -/
theorem gammaThresholdOne_pos : 0 < gammaThresholdOne := by
  linarith [gammaMinPoint_mem_Ioo.1, gammaThresholdOne_def]

/-- `gammaThresholdOne` is strictly less than `1`. -/
theorem gammaThresholdOne_lt_one : gammaThresholdOne < 1 := by
  linarith [gammaMinPoint_mem_Ioo.2, gammaThresholdOne_def]

/-- `gammaThresholdOne` is strictly less than `1 / 2`. -/
theorem gammaThresholdOne_lt_half : gammaThresholdOne < 1 / 2 := by
  linarith [gammaMinPoint_lt_three_halves, gammaThresholdOne_def]

end GammaMinimum

section SubmultiplicativityThreshold

private noncomputable def gammaSubmultTerm (x : ℝ) (n : ℕ) : ℝ :=
  (2 * ((n : ℝ) + 1) * x + x ^ 2) / (((n : ℝ) + 1) * ((n : ℝ) + 1 + x) ^ 2)

private lemma gammaSubmultTerm_eq_sub {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    gammaSubmultTerm x n = 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1) / ((n : ℝ) + 1 + x) ^ 2 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnx : (n : ℝ) + 1 + x ≠ 0 := by positivity
  rw [gammaSubmultTerm, div_sub_div _ _ hn (pow_ne_zero 2 hnx)]
  congr 1
  ring

private lemma gammaSubmultTerm_eq_gauss_add {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    gammaSubmultTerm x n =
      (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + x)) + x / ((n : ℝ) + 1 + x) ^ 2 := by
  have hnx : (n : ℝ) + 1 + x ≠ 0 := by positivity
  rw [gammaSubmultTerm_eq_sub hx n]
  field_simp [hnx]
  ring

private lemma gammaSubmultTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ gammaSubmultTerm x n := by
  have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 1 + x) ^ 2 := by positivity
  rw [gammaSubmultTerm]
  exact div_nonneg (by positivity) hden.le

private lemma gammaSubmultTerm_le_bound {R x : ℝ} (hx0 : 0 ≤ x) (hxR : x ≤ R) (n : ℕ) :
    ‖gammaSubmultTerm x n‖ ≤ (2 * R + R ^ 2) / ((n : ℝ) + 1) ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (gammaSubmultTerm_nonneg hx0 n), gammaSubmultTerm]
  have hR0 : 0 ≤ R := hx0.trans hxR
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_one : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnum : 2 * ((n : ℝ) + 1) * x + x ^ 2 ≤ (2 * R + R ^ 2) * ((n : ℝ) + 1) := by
    have hxsq : x ^ 2 ≤ R ^ 2 * ((n : ℝ) + 1) := by
      calc
        x ^ 2 ≤ R ^ 2 := by nlinarith
        _ = R ^ 2 * 1 := (mul_one _).symm
        _ ≤ R ^ 2 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hn_one (sq_nonneg R)
    nlinarith
  have hden : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1 + x) ^ 2 := by
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1 + x) ^ 2 := by nlinarith
    calc
      ((n : ℝ) + 1) ^ 3 = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 := by ring
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1 + x) ^ 2 := mul_le_mul_of_nonneg_left hsq hn_pos.le
  calc
    (2 * ((n : ℝ) + 1) * x + x ^ 2) / (((n : ℝ) + 1) * ((n : ℝ) + 1 + x) ^ 2)
      ≤ ((2 * R + R ^ 2) * ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ 3 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (2 * R + R ^ 2) / ((n : ℝ) + 1) ^ 2 := by
        field_simp [hn_pos.ne']

private lemma summable_const_div_nat_add_one_sq (C : ℝ) :
    Summable fun n : ℕ ↦ C / ((n : ℝ) + 1) ^ 2 := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  exact (hs.mul_left C).congr fun n ↦ by push_cast; ring

/-- Finol–Wójtowicz series
`∑_{n=1}^∞ (2 n x + x^2) / (n (n + x)^2)` (indexed 0-based via `n + 1`). -/
@[expose] noncomputable def gammaSubmultSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, (2 * ((n : ℝ) + 1) * x + x ^ 2) / (((n : ℝ) + 1) * ((n : ℝ) + 1 + x) ^ 2)

/-- Definitional equality for `Papers.arxiv_2512_04650.gammaSubmultSeries`. -/
theorem gammaSubmultSeries_def (x : ℝ) :
    gammaSubmultSeries x =
      ∑' n : ℕ, (2 * ((n : ℝ) + 1) * x + x ^ 2) / (((n : ℝ) + 1) * ((n : ℝ) + 1 + x) ^ 2) :=
  rfl

/-- Summability of the Finol–Wójtowicz series for `0 ≤ x`. -/
theorem summable_gammaSubmultSeries {x : ℝ} (hx : 0 ≤ x) :
    Summable fun n : ℕ ↦
      (2 * ((n : ℝ) + 1) * x + x ^ 2) / (((n : ℝ) + 1) * ((n : ℝ) + 1 + x) ^ 2) := by
  refine (summable_const_div_nat_add_one_sq (2 * x + x ^ 2)).of_norm_bounded fun n ↦ ?_
  exact gammaSubmultTerm_le_bound hx le_rfl n

private lemma hasSum_gauss_real_of_pos {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / (u + n))
      (Real.digamma u + Real.eulerMascheroniConstant) := by
  have hpoles (k : ℕ) : (u : ℂ) ≠ -(k : ℂ) := by
    intro hk
    have hre := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs := Complex.hasSum_re (Complex.summable_gaussSeries (u : ℂ)).hasSum
  have heq := congrArg Complex.re (Complex.digamma_eq_gaussSeries hpoles)
  rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re] at heq
  rw [show (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((u : ℂ) + n))).re =
      Real.digamma u + Real.eulerMascheroniConstant by linarith] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hc : 1 / ((n : ℂ) + 1) - 1 / ((u : ℂ) + n) =
      (((1 / ((n : ℝ) + 1) - 1 / (u + n) : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [hc, Complex.ofReal_re]

/-- Shifted digamma–trigamma series identity: for `0 < u`,
`Real.digamma (u + 1) + u * Real.polygamma 1 (u + 1) =
  gammaSubmultSeries u - Real.eulerMascheroniConstant`. -/
theorem digamma_add_one_add_mul_polygamma_one_eq {u : ℝ} (hu : 0 < u) :
    Real.digamma (u + 1) + u * Real.polygamma 1 (u + 1) =
      gammaSubmultSeries u - Real.eulerMascheroniConstant := by
  have hu1 : 0 < u + 1 := by linarith
  have hgauss := (hasSum_gauss_real_of_pos hu1).congr_fun fun n ↦ by
    rw [show u + 1 + (n : ℝ) = (n : ℝ) + 1 + u by ring]
  have hpoly : HasSum (fun n : ℕ ↦ u / ((n : ℝ) + 1 + u) ^ 2)
      (u * Real.polygamma 1 (u + 1)) := by
    refine ((Real.hasSum_polygamma_of_pos (le_refl 1) hu1).mul_left u).congr_fun fun n ↦ ?_
    have hpow : u + 1 + (n : ℝ) = (n : ℝ) + 1 + u := by ring
    rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.factorial_one, Nat.cast_one, neg_one_sq, one_mul,
      hpow, mul_div_assoc', mul_one]
  have hadd := (hgauss.add hpoly).congr_fun fun n ↦
    gammaSubmultTerm_eq_gauss_add hu.le n
  have htsum : gammaSubmultSeries u =
      Real.digamma (u + 1) + Real.eulerMascheroniConstant + u * Real.polygamma 1 (u + 1) :=
    hadd.tsum_eq
  linarith

/-- Digamma–trigamma series identity: for `0 < u`,
`Real.digamma u + u * Real.polygamma 1 u = gammaSubmultSeries u - Real.eulerMascheroniConstant`. -/
theorem digamma_add_mul_polygamma_one_eq {u : ℝ} (hu : 0 < u) :
    Real.digamma u + u * Real.polygamma 1 u =
      gammaSubmultSeries u - Real.eulerMascheroniConstant := by
  have hdig := Real.digamma_apply_add_one (real_ne_neg_nat_of_pos hu)
  have hpoly := Real.polygamma_add_one_of_pos (le_refl 1) hu
  norm_num at hpoly
  have hshift : Real.digamma (u + 1) + u * Real.polygamma 1 (u + 1) =
      Real.digamma u + u * Real.polygamma 1 u := by
    rw [hdig, hpoly]
    field_simp [hu.ne']
    ring
  rw [← hshift, digamma_add_one_add_mul_polygamma_one_eq hu]

/-- Value of `gammaSubmultSeries` at `0`. -/
theorem gammaSubmultSeries_zero : gammaSubmultSeries 0 = 0 := by
  simp [gammaSubmultSeries_def]

/-- Value of `gammaSubmultSeries` at `1`: `gammaSubmultSeries 1 = π^2 / 6`. -/
theorem gammaSubmultSeries_one : gammaSubmultSeries 1 = Real.pi ^ 2 / 6 := by
  have h := digamma_add_mul_polygamma_one_eq zero_lt_one
  rw [Real.digamma_one, one_mul, Real.polygamma_one_one] at h
  linarith

/-- `gammaSubmultSeries` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_gammaSubmultSeries_Ici_zero :
    StrictMonoOn gammaSubmultSeries (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hsx := (summable_gammaSubmultSeries hx0).hasSum
  have hsy := (summable_gammaSubmultSeries hy0).hasSum
  have hterm : ∀ n : ℕ, gammaSubmultTerm x n < gammaSubmultTerm y n := by
    intro n
    rw [gammaSubmultTerm_eq_sub hx0 n, gammaSubmultTerm_eq_sub hy0 n]
    have hnx : 0 < (n : ℝ) + 1 + x := by positivity
    have hlt_sq : ((n : ℝ) + 1 + x) ^ 2 < ((n : ℝ) + 1 + y) ^ 2 := by nlinarith
    have hfrac := div_lt_div_of_pos_left (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      (pow_pos hnx 2) hlt_sq
    linarith
  exact hasSum_lt (fun n ↦ (hterm n).le) (hterm 0) hsx hsy

/-- `gammaSubmultSeries` is continuous on `[0, ∞)`. -/
theorem continuousOn_gammaSubmultSeries_Ici_zero :
    ContinuousOn gammaSubmultSeries (Set.Ici 0) := by
  intro x hx
  have hcont_Icc : ContinuousOn gammaSubmultSeries (Set.Icc 0 (x + 1)) := by
    refine continuousOn_tsum (fun n ↦ ?_)
      (summable_const_div_nat_add_one_sq (2 * (x + 1) + (x + 1) ^ 2))
      (fun n y hy ↦ gammaSubmultTerm_le_bound hy.1 hy.2 n)
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_
    have hy0 : 0 ≤ y := hy.1
    positivity
  have hmem : Set.Icc (0 : ℝ) (x + 1) ∈ 𝓝[Set.Ici 0] x := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio (x + 1), IsOpen.mem_nhds isOpen_Iio (by linarith : x < x + 1), fun y hy ↦ ?_⟩
    exact ⟨hy.2, hy.1.le⟩
  exact (hcont_Icc x ⟨hx, by linarith⟩).mono_left (nhdsWithin_le_of_mem hmem)

/-- Existence and uniqueness of the Finol–Wójtowicz threshold `ξ ∈ (0, 1)` solving
`gammaSubmultSeries ξ = γ`. -/
theorem existsUnique_gammaSubmultSeries_eq_eulerMascheroniConstant :
    ∃! x ∈ Set.Ioo (0 : ℝ) 1, gammaSubmultSeries x = Real.eulerMascheroniConstant := by
  have hcont : ContinuousOn gammaSubmultSeries (Set.Icc 0 1) :=
    continuousOn_gammaSubmultSeries_Ici_zero.mono Set.Icc_subset_Ici_self
  have hgt_pi : Real.eulerMascheroniConstant < Real.pi ^ 2 / 6 := by
    have hpi : (3 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hmem_γ : Real.eulerMascheroniConstant ∈
      Set.Icc (gammaSubmultSeries 0) (gammaSubmultSeries 1) := by
    rw [gammaSubmultSeries_zero, gammaSubmultSeries_one]
    exact ⟨(lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant).le, hgt_pi.le⟩
  obtain ⟨x, hxIcc, hx⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem_γ
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [gammaSubmultSeries_zero] at hx
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hx1 : x ≠ 1 := by
    rintro rfl
    rw [gammaSubmultSeries_one] at hx
    linarith
  have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0), lt_of_le_of_ne hxIcc.2 hx1⟩
  refine ⟨x, ⟨hxIoo, hx⟩, fun y hy ↦ ?_⟩
  exact strictMonoOn_gammaSubmultSeries_Ici_zero.injOn
    hy.1.1.le hxIoo.1.le (hy.2.trans hx.symm)

/-- Existence and uniqueness of the Finol–Wójtowicz threshold `ξ ∈ (0, ∞)` solving
`gammaSubmultSeries ξ = γ` on all of `(0, ∞)`. -/
theorem existsUnique_gammaSubmultSeries_eq_eulerMascheroniConstant_Ioi :
    ∃! x ∈ Set.Ioi (0 : ℝ), gammaSubmultSeries x = Real.eulerMascheroniConstant := by
  obtain ⟨x, ⟨hxIoo, hx⟩, _⟩ := existsUnique_gammaSubmultSeries_eq_eulerMascheroniConstant
  refine ⟨x, ⟨hxIoo.1, hx⟩, fun y hy ↦ ?_⟩
  exact strictMonoOn_gammaSubmultSeries_Ici_zero.injOn hy.1.le hxIoo.1.le (hy.2.trans hx.symm)

/-- Submultiplicativity threshold in `(0, 1)` solving
`gammaSubmultSeries gammaSubmultThreshold = Real.eulerMascheroniConstant`. -/
@[expose] noncomputable def gammaSubmultThreshold : ℝ :=
  Classical.choose existsUnique_gammaSubmultSeries_eq_eulerMascheroniConstant.exists

/-- Defining specification of `Papers.arxiv_2512_04650.gammaSubmultThreshold`. -/
theorem gammaSubmultThreshold_spec :
    gammaSubmultThreshold ∈ Set.Ioo (0 : ℝ) 1 ∧
      gammaSubmultSeries gammaSubmultThreshold = Real.eulerMascheroniConstant :=
  Classical.choose_spec existsUnique_gammaSubmultSeries_eq_eulerMascheroniConstant.exists

/-- Uniqueness characterization of `Papers.arxiv_2512_04650.gammaSubmultThreshold` on
`(0, 1)`. -/
theorem gammaSubmultThreshold_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : gammaSubmultSeries x = Real.eulerMascheroniConstant) :
    x = gammaSubmultThreshold :=
  existsUnique_gammaSubmultSeries_eq_eulerMascheroniConstant.unique ⟨hx, hsum⟩
    gammaSubmultThreshold_spec

/-- `gammaSubmultThreshold` is strictly positive. -/
theorem gammaSubmultThreshold_pos : 0 < gammaSubmultThreshold :=
  gammaSubmultThreshold_spec.1.1

/-- `gammaSubmultThreshold` is strictly less than `1`. -/
theorem gammaSubmultThreshold_lt_one : gammaSubmultThreshold < 1 :=
  gammaSubmultThreshold_spec.1.2

/-- Value of `gammaSubmultSeries` at `gammaSubmultThreshold`. -/
theorem gammaSubmultSeries_gammaSubmultThreshold :
    gammaSubmultSeries gammaSubmultThreshold = Real.eulerMascheroniConstant :=
  gammaSubmultThreshold_spec.2

/-- Uniqueness characterization of `Papers.arxiv_2512_04650.gammaSubmultThreshold` on all of
`(0, ∞)`. -/
theorem gammaSubmultThreshold_eq_of_pos {x : ℝ} (hx : 0 < x)
    (hsum : gammaSubmultSeries x = Real.eulerMascheroniConstant) :
    x = gammaSubmultThreshold :=
  existsUnique_gammaSubmultSeries_eq_eulerMascheroniConstant_Ioi.unique ⟨hx, hsum⟩
    ⟨gammaSubmultThreshold_pos, gammaSubmultSeries_gammaSubmultThreshold⟩

/-- The submultiplicativity threshold `gammaSubmultThreshold` is strictly smaller than
`gammaThresholdOne = gammaMinPoint - 1`. -/
theorem gammaSubmultThreshold_lt_gammaThresholdOne :
    gammaSubmultThreshold < gammaThresholdOne := by
  have hξ := gammaSubmultThreshold_pos
  have hid := digamma_add_one_add_mul_polygamma_one_eq hξ
  rw [gammaSubmultSeries_gammaSubmultThreshold, sub_self] at hid
  have hpoly : 0 < Real.polygamma 1 (gammaSubmultThreshold + 1) := by
    simpa using Real.neg_one_pow_mul_polygamma_pos (le_refl 1)
      (by linarith : 0 < gammaSubmultThreshold + 1)
  have hdig_lt : Real.digamma (gammaSubmultThreshold + 1) < Real.digamma gammaMinPoint := by
    rw [digamma_gammaMinPoint]
    nlinarith
  have hξ1 : 0 < gammaSubmultThreshold + 1 := by linarith
  have hlt : gammaSubmultThreshold + 1 < gammaMinPoint :=
    (Real.strictMonoOn_digamma_Ioi.lt_iff_lt hξ1 gammaMinPoint_pos).mp hdig_lt
  linarith [gammaThresholdOne_def]

/-- On `(0, gammaSubmultThreshold]`, the function `u ↦ u * Real.digamma u` is antitone. -/
theorem antitoneOn_mul_digamma_Ioc_gammaSubmultThreshold :
    AntitoneOn (fun u : ℝ ↦ u * Real.digamma u) (Set.Ioc 0 gammaSubmultThreshold) := by
  have hIoc : Set.Ioc 0 gammaSubmultThreshold ⊆ Set.Ioi 0 := fun _ hu ↦ hu.1
  have hdig_cont : ContinuousOn Real.digamma (Set.Ioi 0) := by
    simpa only [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn
  have hcont : ContinuousOn (fun u : ℝ ↦ u * Real.digamma u) (Set.Ioc 0 gammaSubmultThreshold) :=
    continuousOn_id.mul (hdig_cont.mono hIoc)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 gammaSubmultThreshold)
    (f' := fun u : ℝ ↦ Real.digamma u + u * Real.polygamma 1 u) hcont
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [interior_Ioc] at hu
    have hdiff_dig : DifferentiableAt ℝ Real.digamma u := by
      simpa only [funext Real.polygamma_zero] using
        Real.differentiableAt_polygamma 0 fun k hk ↦ by
          linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]
    have hdig : HasDerivAt Real.digamma (Real.polygamma 1 u) u := by
      rw [Real.polygamma_one]
      exact hdiff_dig.hasDerivAt
    have hmul := (hasDerivAt_id u).mul hdig
    rw [one_mul] at hmul
    exact hmul.hasDerivWithinAt
  · rw [interior_Ioc] at hu
    rw [digamma_add_mul_polygamma_one_eq hu.1, sub_nonpos,
      ← gammaSubmultSeries_gammaSubmultThreshold]
    exact strictMonoOn_gammaSubmultSeries_Ici_zero.monotoneOn hu.1.le gammaSubmultThreshold_pos.le
      hu.2.le

/-- For every `a ∈ (0, gammaSubmultThreshold]`, the rescaled Gamma function `gammaScaled a` is
submultiplicative on `(0, 1]`. -/
theorem isSubmultiplicativeOn_gammaScaled {a : ℝ} (ha : a ∈ Set.Ioc 0 gammaSubmultThreshold) :
    IsSubmultiplicativeOn (gammaScaled a) (Set.Ioc 0 1) := by
  have ha0 : 0 < a := ha.1
  have haξ : a ≤ gammaSubmultThreshold := ha.2
  let f' : ℝ → ℝ := fun x ↦ a * gammaScaled a x * Real.digamma (a * x)
  have hcont : ContinuousOn (gammaScaled a) (Set.Ioc 0 1) :=
    (contDiffOn_gammaScaled_Ioi ha0).continuousOn.mono Set.Ioc_subset_Ioi_self
  have hderiv : ∀ x ∈ interior (Set.Ioc (0 : ℝ) 1), HasDerivAt (gammaScaled a) (f' x) x := by
    intro x hx
    rw [interior_Ioc] at hx
    have hcomp : HasDerivAt (fun t ↦ Real.Gamma (a * t))
        (Real.Gamma (a * x) * Real.digamma (a * x) * a) x :=
      (hasDerivAt_gamma_of_pos (mul_pos ha0 hx.1)).comp x (hasDerivAt_const_mul a)
    refine (hcomp.div_const (Real.Gamma a)).congr_deriv ?_
    dsimp [f', gammaScaled]
    ring
  have hanti : AntitoneOn (fun x ↦ x * f' x / gammaScaled a x) (interior (Set.Ioc (0 : ℝ) 1)) := by
    intro x hx y hy hxy
    rw [interior_Ioc] at hx hy
    have heq (t : ℝ) (ht : 0 < t) :
        t * f' t / gammaScaled a t = (a * t) * Real.digamma (a * t) := by
      have hgt : gammaScaled a t ≠ 0 := (gammaScaled_pos ha0 ht).ne'
      dsimp only [f']
      rw [show t * (a * gammaScaled a t * Real.digamma (a * t)) =
        (a * t * Real.digamma (a * t)) * gammaScaled a t by ring, mul_div_cancel_right₀ _ hgt]
    dsimp only
    rw [heq y hy.1, heq x hx.1]
    have hax_mem : a * x ∈ Set.Ioc 0 gammaSubmultThreshold :=
      ⟨mul_pos ha0 hx.1, (mul_le_of_le_one_right ha0.le hx.2.le).trans haξ⟩
    have hay_mem : a * y ∈ Set.Ioc 0 gammaSubmultThreshold :=
      ⟨mul_pos ha0 hy.1, (mul_le_of_le_one_right ha0.le hy.2.le).trans haξ⟩
    exact antitoneOn_mul_digamma_Ioc_gammaSubmultThreshold hax_mem hay_mem
      (mul_le_mul_of_nonneg_left hxy ha0.le)
  exact isSubmultiplicativeOn_of_antitoneOn_mul_div isWeierstrassInterval_Ioc_zero_one
    (fun x hx ↦ gammaScaled_pos ha0 hx.1) (gammaScaled_one ha0) hcont hderiv hanti

end SubmultiplicativityThreshold

section LogConvexCriterion

private lemma contDiffOn_interior_deriv_and_deriv2 {S : Set ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f S) {x : ℝ} (hx : x ∈ interior S) :
    DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x := by
  have hf_int : ContDiffOn ℝ 2 f (interior S) := hf.mono interior_subset
  have hf1 : DifferentiableOn ℝ f (interior S) := hf_int.differentiableOn (by norm_num)
  have hf2 : ContDiffOn ℝ 1 (deriv f) (interior S) :=
    hf_int.deriv_of_isOpen isOpen_interior (by norm_num)
  have hd2 : DifferentiableOn ℝ (deriv f) (interior S) := hf2.differentiableOn (by norm_num)
  exact ⟨(hf1 x hx).differentiableAt (isOpen_interior.mem_nhds hx),
    (hd2 x hx).differentiableAt (isOpen_interior.mem_nhds hx)⟩

/-- Necessary second-derivative condition for `C^2` log-convexity on the interior of `S`:
`0 ≤ f x * deriv (deriv f) x - (deriv f x)^2`. -/
theorem deriv2_mul_sub_sq_nonneg_of_convexOn_log {S : Set ℝ} {f : ℝ → ℝ}
    (hpos : ∀ x ∈ S, 0 < f x) (hf : ContDiffOn ℝ 2 f S)
    (hconv : ConvexOn ℝ S (Real.log ∘ f)) {x : ℝ} (hx : x ∈ interior S) :
    0 ≤ f x * deriv (deriv f) x - (deriv f x) ^ 2 := by
  have hlc : Convex.LogConvexOn (interior S) f :=
    (Convex.ConvexOn.logConvexOn_of_log hpos hconv).subset interior_subset hconv.1.interior
  have hiff := Convex.logConvexOn_iff_deriv2_nonneg hconv.1.interior isOpen_interior
    (fun y hy ↦ hpos y (interior_subset hy))
    (fun y hy ↦ (contDiffOn_interior_deriv_and_deriv2 hf hy).1)
    (fun y hy ↦ (contDiffOn_interior_deriv_and_deriv2 hf hy).2)
  have hle := (hiff.mp hlc) x hx
  change deriv f x ^ 2 ≤ deriv (deriv f) x * f x at hle
  linarith

/-- Sufficient second-derivative condition for `C^2` log-convexity on a convex set `S`:
if `0 ≤ f x * deriv (deriv f) x - (deriv f x)^2` on `interior S`, then `Real.log ∘ f` is
convex on `S`. -/
theorem convexOn_log_of_deriv2_mul_sub_sq_nonneg {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (hpos : ∀ x ∈ S, 0 < f x) (hf : ContDiffOn ℝ 2 f S)
    (hnonneg : ∀ x ∈ interior S, 0 ≤ f x * deriv (deriv f) x - (deriv f x) ^ 2) :
    ConvexOn ℝ S (Real.log ∘ f) := by
  have hcont : ContinuousOn (Real.log ∘ f) S :=
    hf.continuousOn.log fun y hy ↦ (hpos y hy).ne'
  refine convexOn_of_hasDerivWithinAt2_nonneg hS hcont
    (f' := fun y ↦ deriv f y / f y)
    (f'' := fun y ↦ (deriv (deriv f) y * f y - deriv f y * deriv f y) / f y ^ 2)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · have hfy := (contDiffOn_interior_deriv_and_deriv2 hf hy).1
    exact (hfy.hasDerivAt.log (hpos y (interior_subset hy)).ne').hasDerivWithinAt
  · obtain ⟨hfy_diff, hfy'_diff⟩ := contDiffOn_interior_deriv_and_deriv2 hf hy
    exact (hfy'_diff.hasDerivAt.div hfy_diff.hasDerivAt
      (hpos y (interior_subset hy)).ne').hasDerivWithinAt
  · have hsq : 0 ≤ f y ^ 2 := sq_nonneg _
    have hnum : 0 ≤ deriv (deriv f) y * f y - deriv f y * deriv f y := by
      linarith [hnonneg y hy]
    exact div_nonneg hnum hsq

/-- A positive `C^2` function `f` on a convex set `S ⊆ ℝ` is log-convex on `S` if and only if
`0 ≤ f x * deriv (deriv f) x - (deriv f x)^2` on `interior S`. -/
theorem convexOn_log_iff_deriv2_mul_sub_sq_nonneg {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (hpos : ∀ x ∈ S, 0 < f x) (hf : ContDiffOn ℝ 2 f S) :
    ConvexOn ℝ S (Real.log ∘ f) ↔
      ∀ x ∈ interior S, 0 ≤ f x * deriv (deriv f) x - (deriv f x) ^ 2 :=
  ⟨fun hconv _ hx ↦ deriv2_mul_sub_sq_nonneg_of_convexOn_log hpos hf hconv hx,
    fun hnonneg ↦ convexOn_log_of_deriv2_mul_sub_sq_nonneg hS hpos hf hnonneg⟩

/-- Equation `(\ref{D})` on an open interval `(a, b)`: a positive `C^2` function `f` on `(a, b)`
is log-convex on `(a, b)` if and only if `0 ≤ f x * deriv (deriv f) x - (deriv f x)^2` for all
`x ∈ (a, b)`. -/
theorem logConvexOn_iff_deriv2_mul_sub_sq_nonneg_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < f x) (hf : ContDiffOn ℝ 2 f (Set.Ioo a b)) :
    Convex.LogConvexOn (Set.Ioo a b) f ↔
      ∀ x ∈ Set.Ioo a b, 0 ≤ f x * deriv (deriv f) x - (deriv f x) ^ 2 := by
  have hiff := Convex.logConvexOn_iff_deriv2_nonneg (convex_Ioo a b) isOpen_Ioo hpos
    (fun x hx ↦ (contDiffOn_interior_deriv_and_deriv2 hf (by rwa [interior_Ioo])).1)
    (fun x hx ↦ (contDiffOn_interior_deriv_and_deriv2 hf (by rwa [interior_Ioo])).2)
  refine hiff.trans ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hle := h x hx
    change deriv f x ^ 2 ≤ deriv (deriv f) x * f x at hle
    linarith
  · have hle := h x hx
    change deriv f x ^ 2 ≤ deriv (deriv f) x * f x
    linarith

/-- Equation `(\ref{D})` on a general convex set `S ⊆ ℝ`: a positive `C^2` function `f` on `S`
is log-convex on `S` if and only if `0 ≤ f x * deriv (deriv f) x - (deriv f x)^2` on
`interior S`. -/
theorem logConvexOn_iff_deriv2_mul_sub_sq_nonneg {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (hpos : ∀ x ∈ S, 0 < f x) (hf : ContDiffOn ℝ 2 f S) :
    Convex.LogConvexOn S f ↔
      ∀ x ∈ interior S, 0 ≤ f x * deriv (deriv f) x - (deriv f x) ^ 2 := by
  rw [Convex.logConvexOn_iff_convexOn_log hpos]
  exact convexOn_log_iff_deriv2_mul_sub_sq_nonneg hS hpos hf

private lemma isLeftWeierstrass_of_logConvex_of_mul_deriv_nonneg {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 2 f J) (hconv : ConvexOn ℝ J (Real.log ∘ f))
    (hmul : ∀ x ∈ interior J, 0 ≤ deriv f x * (f x + x * deriv f x)) :
    IsLeftWeierstrass f J := by
  refine isLeftWeierstrass_of_deriv_div_add_deriv2_nonneg hJ hpos h1 hf fun x hx ↦ ?_
  have hxpos : 0 < x := hJ.pos_of_mem (interior_subset hx)
  have hfxpos : 0 < f x := hpos x (interior_subset hx)
  have hderiv1 : derivWithin f J x = deriv f x :=
    derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  have hderiv2 : derivWithin (derivWithin f J) J x = deriv (deriv f) x := by
    rw [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)
  have hD := deriv2_mul_sub_sq_nonneg_of_convexOn_log hpos hf hconv hx
  have hprod : 0 ≤ f x * (deriv f x + x * deriv (deriv f) x) := by
    calc
      0 ≤ deriv f x * (f x + x * deriv f x) := hmul x hx
      _ = deriv f x * f x + x * (deriv f x) ^ 2 := by ring
      _ ≤ deriv f x * f x + x * (f x * deriv (deriv f) x) := by
          gcongr
          linarith
      _ = f x * (deriv f x + x * deriv (deriv f) x) := by ring
  have hsum : 0 ≤ deriv f x + x * deriv (deriv f) x :=
    nonneg_of_mul_nonneg_right hprod hfxpos
  rw [hderiv1, hderiv2, show deriv f x / x + deriv (deriv f) x =
    (deriv f x + x * deriv (deriv f) x) / x by field_simp [hxpos.ne']]
  exact div_nonneg hsum hxpos.le

/-- If `f` is positive, `C^2`, and log-convex on a Weierstrass interval `J` with `f 1 = 1`, and
both `f` and `x ↦ x * f x` are strictly decreasing on `J`, then `f` is `l`-Weierstrass on `J`. -/
theorem isLeftWeierstrass_of_logConvex_of_strictAntiOn {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1) (hf : ContDiffOn ℝ 2 f J)
    (hconv : ConvexOn ℝ J (Real.log ∘ f)) (hanti : StrictAntiOn f J)
    (hxanti : StrictAntiOn (fun x ↦ x * f x) J) :
    IsLeftWeierstrass f J := by
  refine isLeftWeierstrass_of_logConvex_of_mul_deriv_nonneg hJ hpos h1 hf hconv fun x hx ↦ ?_
  have hfx_diff : DifferentiableAt ℝ f x := (contDiffOn_interior_deriv_and_deriv2 hf hx).1
  have h1_nonpos : deriv f x ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
    exact hanti.antitoneOn.derivWithin_nonpos
  have h2_deriv : deriv (fun t ↦ t * f t) x = f x + x * deriv f x := by
    have hm := (hasDerivAt_id x).mul hfx_diff.hasDerivAt
    rw [one_mul] at hm
    exact hm.deriv
  have h2_nonpos : f x + x * deriv f x ≤ 0 := by
    rw [← h2_deriv, ← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
    exact hxanti.antitoneOn.derivWithin_nonpos
  exact mul_nonneg_of_nonpos_of_nonpos h1_nonpos h2_nonpos

/-- If `f` is positive, `C^2`, and log-convex on a Weierstrass interval `J` with `f 1 = 1`, and
both `f` and `x ↦ x * f x` are strictly increasing on `J`, then `f` is `l`-Weierstrass on `J`. -/
theorem isLeftWeierstrass_of_logConvex_of_strictMonoOn {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1) (hf : ContDiffOn ℝ 2 f J)
    (hconv : ConvexOn ℝ J (Real.log ∘ f)) (hmono : StrictMonoOn f J)
    (hxmono : StrictMonoOn (fun x ↦ x * f x) J) :
    IsLeftWeierstrass f J := by
  refine isLeftWeierstrass_of_logConvex_of_mul_deriv_nonneg hJ hpos h1 hf hconv fun x hx ↦ ?_
  have hfx_diff : DifferentiableAt ℝ f x := (contDiffOn_interior_deriv_and_deriv2 hf hx).1
  have h1_nonneg : 0 ≤ deriv f x := by
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
    exact hmono.monotoneOn.derivWithin_nonneg
  have h2_deriv : deriv (fun t ↦ t * f t) x = f x + x * deriv f x := by
    have hm := (hasDerivAt_id x).mul hfx_diff.hasDerivAt
    rw [one_mul] at hm
    exact hm.deriv
  have h2_nonneg : 0 ≤ f x + x * deriv f x := by
    rw [← h2_deriv, ← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
    exact hxmono.monotoneOn.derivWithin_nonneg
  exact mul_nonneg h1_nonneg h2_nonneg

/-- Lemma 2, case (i) in canonical `Convex.LogConvexOn` form: if `f` is
positive, `C^2`, and log-convex on a Weierstrass interval `J` with `f 1 = 1`, and both `f` and
`x ↦ x * f x` are strictly decreasing on `J`, then `f` is `l`-Weierstrass on `J`. -/
theorem isLeftWeierstrass_of_logConvexOn_of_strictAntiOn {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 2 f J) (hlc : Convex.LogConvexOn J f) (hanti : StrictAntiOn f J)
    (hxanti : StrictAntiOn (fun x ↦ x * f x) J) :
    IsLeftWeierstrass f J :=
  isLeftWeierstrass_of_logConvex_of_strictAntiOn hJ hpos h1 hf (hlc.convexOn_log hpos) hanti hxanti

/-- Lemma 2, case (ii) in canonical `Convex.LogConvexOn` form: if `f` is
positive, `C^2`, and log-convex on a Weierstrass interval `J` with `f 1 = 1`, and both `f` and
`x ↦ x * f x` are strictly increasing on `J`, then `f` is `l`-Weierstrass on `J`. -/
theorem isLeftWeierstrass_of_logConvexOn_of_strictMonoOn {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 2 f J) (hlc : Convex.LogConvexOn J f) (hmono : StrictMonoOn f J)
    (hxmono : StrictMonoOn (fun x ↦ x * f x) J) :
    IsLeftWeierstrass f J :=
  isLeftWeierstrass_of_logConvex_of_strictMonoOn hJ hpos h1 hf (hlc.convexOn_log hpos) hmono hxmono

/-- Non-degenerate Case (ii) witness for Lemma 2:
`x ↦ Real.exp (x - 1)` is `l`-Weierstrass on `[1, ∞)`. -/
theorem isLeftWeierstrass_exp_sub_one_Ici_one :
    IsLeftWeierstrass (fun x : ℝ ↦ Real.exp (x - 1)) (Set.Ici 1) := by
  have hc2 : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.exp (x - 1)) (Set.Ici 1) :=
    (contDiff_id.sub contDiff_const).exp.contDiffOn
  have hlc : Convex.LogConvexOn (Set.Ici 1) (fun x : ℝ ↦ Real.exp (x - 1)) := by
    refine ⟨convex_Ici 1, fun _ _ ↦ (Real.exp_pos _).le, fun x _ y _ a b _ _ hab ↦ ?_⟩
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp, Real.log_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    simp only [smul_eq_mul]
    linarith
  have hmono : StrictMonoOn (fun x : ℝ ↦ Real.exp (x - 1)) (Set.Ici 1) :=
    fun x _ y _ hxy ↦ Real.exp_lt_exp.mpr (by linarith)
  have hxmono : StrictMonoOn (fun x : ℝ ↦ x * Real.exp (x - 1)) (Set.Ici 1) := by
    intro x hx y hy hxy
    have hx1 : (1 : ℝ) ≤ x := hx
    have hy1 : (1 : ℝ) ≤ y := hy
    have hexp_lt : Real.exp (x - 1) < Real.exp (y - 1) := Real.exp_lt_exp.mpr (by linarith)
    calc
      x * Real.exp (x - 1) < y * Real.exp (x - 1) := mul_lt_mul_of_pos_right hxy (Real.exp_pos _)
      _ ≤ y * Real.exp (y - 1) := mul_le_mul_of_nonneg_left hexp_lt.le (by linarith)
  exact isLeftWeierstrass_of_logConvexOn_of_strictMonoOn isWeierstrassInterval_Ici_one
    (fun _ _ ↦ Real.exp_pos _) (by simp) hc2 hlc hmono hxmono

end LogConvexCriterion

section GammaWeierstrass

/-- For every `a ∈ (0, gammaThresholdOne]`, the rescaled Gamma function `gammaScaled a` is
`l`-Weierstrass on `(0, 1]`. -/
theorem isLeftWeierstrass_gammaScaled {a : ℝ} (ha : a ∈ Set.Ioc 0 gammaThresholdOne) :
    IsLeftWeierstrass (gammaScaled a) (Set.Ioc 0 1) := by
  have ha0 : 0 < a := ha.1
  have ha1 : a ≤ gammaThresholdOne := ha.2
  have ha_min : a < gammaMinPoint := by linarith [gammaThresholdOne_def]
  have hΓa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  have hΓa1 : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hc2 : ContDiffOn ℝ 2 (gammaScaled a) (Set.Ioc 0 1) :=
    ((contDiffOn_gammaScaled_Ioi ha0).of_le (by norm_num)).mono Set.Ioc_subset_Ioi_self
  have hlc : Convex.LogConvexOn (Set.Ioc 0 1) (gammaScaled a) :=
    (logConvexOn_gammaScaled_Ioi ha0).subset Set.Ioc_subset_Ioi_self (convex_Ioc 0 1)
  have hanti : StrictAntiOn (gammaScaled a) (Set.Ioc 0 1) := by
    intro x hx y hy hxy
    have hax_mem : a * x ∈ Set.Ioc 0 gammaMinPoint :=
      ⟨mul_pos ha0 hx.1, (mul_le_of_le_one_right ha0.le hx.2).trans ha_min.le⟩
    have hay_mem : a * y ∈ Set.Ioc 0 gammaMinPoint :=
      ⟨mul_pos ha0 hy.1, (mul_le_of_le_one_right ha0.le hy.2).trans ha_min.le⟩
    have hΓ := strictAntiOn_gamma_Ioc_gammaMinPoint hax_mem hay_mem (mul_lt_mul_of_pos_left hxy ha0)
    exact div_lt_div_of_pos_right hΓ hΓa
  have hxanti : StrictAntiOn (fun x ↦ x * gammaScaled a x) (Set.Ioc 0 1) := by
    intro x hx y hy hxy
    dsimp only
    rw [mul_gammaScaled_eq ha0 hx.1, mul_gammaScaled_eq ha0 hy.1]
    have hax1_mem : a * x + 1 ∈ Set.Ioc 0 gammaMinPoint :=
      ⟨by linarith [mul_pos ha0 hx.1],
        by linarith [mul_le_of_le_one_right ha0.le hx.2, gammaThresholdOne_def]⟩
    have hay1_mem : a * y + 1 ∈ Set.Ioc 0 gammaMinPoint :=
      ⟨by linarith [mul_pos ha0 hy.1],
        by linarith [mul_le_of_le_one_right ha0.le hy.2, gammaThresholdOne_def]⟩
    have hΓ := strictAntiOn_gamma_Ioc_gammaMinPoint hax1_mem hay1_mem
      (by linarith [mul_lt_mul_of_pos_left hxy ha0])
    exact div_lt_div_of_pos_right hΓ hΓa1
  exact isLeftWeierstrass_of_logConvexOn_of_strictAntiOn isWeierstrassInterval_Ioc_zero_one
    (fun x hx ↦ gammaScaled_pos ha0 hx.1) (gammaScaled_one ha0) hc2 hlc hanti hxanti

/-- For every `a ∈ (0, gammaSubmultThreshold]`, the rescaled Gamma function `gammaScaled a` is a
Weierstrass function on `(0, 1]`. -/
theorem isWeierstrassFun_gammaScaled {a : ℝ} (ha : a ∈ Set.Ioc 0 gammaSubmultThreshold) :
    IsWeierstrassFun (gammaScaled a) (Set.Ioc 0 1) :=
  (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn _ _).mpr
    ⟨isLeftWeierstrass_gammaScaled ⟨ha.1, ha.2.trans gammaSubmultThreshold_lt_gammaThresholdOne.le⟩,
      isSubmultiplicativeOn_gammaScaled ha⟩

/-- Unconditional non-degenerate witness for Theorem 4: there exists
`a ∈ (0, gammaSubmultThreshold]` such that `gammaScaled a` is a Weierstrass function on `(0, 1]`.
-/
theorem exists_isWeierstrassFun_gammaScaled :
    ∃ a ∈ Set.Ioc 0 gammaSubmultThreshold, IsWeierstrassFun (gammaScaled a) (Set.Ioc 0 1) := by
  have hmem : gammaSubmultThreshold / 2 ∈ Set.Ioc 0 gammaSubmultThreshold :=
    ⟨half_pos gammaSubmultThreshold_pos, half_le_self gammaSubmultThreshold_pos.le⟩
  exact ⟨gammaSubmultThreshold / 2, hmem, isWeierstrassFun_gammaScaled hmem⟩

/-- Rescaled additive-multiplicative inequality: for `0 < a ≤ gammaThresholdOne` and
`x, y ∈ (0, 1]`, `Γ_{a}(x) + Γ_{a}(y) - 1 ≤ Γ_{a}(x * y)`. -/
theorem gammaScaled_mul_ge {a x y : ℝ} (ha0 : 0 < a) (ha1 : a ≤ gammaThresholdOne)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    gammaScaled a x + gammaScaled a y - 1 ≤ gammaScaled a (x * y) :=
  (isLeftWeierstrass_gammaScaled ⟨ha0, ha1⟩).ineq hx hy

/-- Additive-multiplicative Euler Gamma inequality: for `0 < a ≤ gammaThresholdOne` and
`x, y ∈ (0, 1]`, `Γ(a * x) + Γ(a * y) - Γ(a) ≤ Γ(a * x * y)`. -/
theorem gamma_mul_mul_ge {a x y : ℝ} (ha0 : 0 < a) (ha1 : a ≤ gammaThresholdOne)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    Real.Gamma (a * x) + Real.Gamma (a * y) - Real.Gamma a ≤ Real.Gamma (a * x * y) := by
  have h := gammaScaled_mul_ge ha0 ha1 hx hy
  have hΓa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  have hmul := mul_le_mul_of_nonneg_right h hΓa.le
  simp only [gammaScaled_apply] at hmul
  rw [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hΓa.ne', div_mul_cancel₀ _ hΓa.ne',
    div_mul_cancel₀ _ hΓa.ne'] at hmul
  simpa [mul_assoc] using hmul

/-- Quotient form of the additive-multiplicative Euler Gamma inequality (using the intended
argument `u * v / a` under the substitution `u = a * x`, `v = a * y` where the source prints
`xy / a`): for `0 < a ≤ gammaThresholdOne` and `u, v ∈ (0, a]`,
`Γ(u) + Γ(v) - Γ(a) ≤ Γ(u * v / a)`. -/
theorem gamma_mul_div_ge {a u v : ℝ} (ha0 : 0 < a) (ha1 : a ≤ gammaThresholdOne)
    (hu : u ∈ Set.Ioc (0 : ℝ) a) (hv : v ∈ Set.Ioc (0 : ℝ) a) :
    Real.Gamma u + Real.Gamma v - Real.Gamma a ≤ Real.Gamma (u * v / a) := by
  have hx : u / a ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hu.1 ha0, (div_le_one ha0).mpr hu.2⟩
  have hy : v / a ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hv.1 ha0, (div_le_one ha0).mpr hv.2⟩
  have h := gamma_mul_mul_ge ha0 ha1 hx hy
  have h1 : a * (u / a) = u := mul_div_cancel₀ u ha0.ne'
  have h2 : a * (v / a) = v := mul_div_cancel₀ v ha0.ne'
  rw [h1, h2, mul_div_assoc'] at h
  exact h

/-- Unconditional non-degenerate witness for Corollary 6: there exist `a ∈ (0, gammaThresholdOne]`
and interior points `u, v ∈ (0, a)` satisfying `Γ(u) + Γ(v) - Γ(a) ≤ Γ(u * v / a)`. -/
theorem exists_gamma_mul_div_ge :
    ∃ a ∈ Set.Ioc 0 gammaThresholdOne, ∃ u ∈ Set.Ioo 0 a, ∃ v ∈ Set.Ioo 0 a,
      Real.Gamma u + Real.Gamma v - Real.Gamma a ≤ Real.Gamma (u * v / a) := by
  set a : ℝ := gammaThresholdOne / 2
  have ha0 : 0 < a := half_pos gammaThresholdOne_pos
  have ha1 : a ≤ gammaThresholdOne := half_le_self gammaThresholdOne_pos.le
  have hu : a / 2 ∈ Set.Ioo 0 a := ⟨half_pos ha0, half_lt_self ha0⟩
  exact ⟨a, ⟨ha0, ha1⟩, a / 2, hu, a / 2, hu,
    gamma_mul_div_ge ha0 ha1 ⟨hu.1, hu.2.le⟩ ⟨hu.1, hu.2.le⟩⟩

end GammaWeierstrass

end Papers.arxiv_2512_04650
