module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, "Extension of a complete
   monotonicity theorem with applications", arXiv:2507.10954, https://arxiv.org/abs/2507.10954v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.LSeries.LerchSpecialValues
public import Papers.arxiv_2507_10954.ExtensionTheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Nielsen's Generalized Beta Function and the Alternating Hurwitz Zeta Function

Formalizes the first part of Section 4.2 (lines 877–1054) of Zhen-Hang Yang,
*Extension of a complete monotonicity theorem with applications* (`arXiv:2507.10954v1`), under
standard Lean axioms:

1. **Nielsen's generalized beta (`nielsenBeta`)**: integral definition, integrability, positivity,
   complete monotonicity on `(0, ∞)`, `p = 0` evaluation via `Real.digamma`, and iterated
   derivative identity (`neg_one_pow_iteratedDeriv_nielsenBeta`).
2. **Alternating Hurwitz zeta (`altHurwitzZeta`)**: defined via `LerchZeta.alternatingHurwitzZeta`
   (`PaperLib.NumberTheory.LSeries.LerchSpecialValues`), matching alternating partial sums for
   `0 < p ≤ 1` and unconditional `tsum` for `p > 1`, paired series, shift identity, Gamma bridges,
   and asymptotics.
3. **Critical constants (`tZero`, `thetaZero`) and kernel log-concavity/convexity**: unique root
   `tZero ∈ (2, 12 / 5)` of `t e^t - 2 e^t - t - 2 = 0`, sharp threshold
   `thetaZero = -(tZero ^ 2 * exp tZero / (exp tZero + 1) ^ 2) = -((tZero ^ 2 - 4) / 4)`, and iff
   characterizations of log-concavity/convexity of `t ↦ t ^ θ / (1 + e^{-t})` on `(0, ∞)`.
4. **Propositions 3–4, Turán bounds, and Corollary 4**.

## Formalization notes

1. Lines 884–885 write `\beta_p(x) = (-1)^{p-1} \beta^{(p)}(x)` for `p ∈ ℕ`; the true sign is
   `(-1)^p` (`neg_one_pow_iteratedDeriv_nielsenBeta`), and `(-1)^{p-1}` fails for all `p ≥ 1, x > 0`
   (`not_neg_one_pow_sub_one_iteratedDeriv_nielsenBeta`). See `Papers/arxiv_2507_10954/README.md`.
2. Lines 936–939 write `\theta_0 = t_0^2 e^{t_0} / (e^{t_0} + 1)^2 = -0.439 228...`, omitting the
   minus sign on the fraction while using `-0.439 228...` downstream; see
   `pos_tZero_sq_mul_exp_div_sq_and_not_logConvex_zero`.
-/

public section

namespace Papers.arxiv_2507_10954

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Nielsen's Generalized Beta Function -/

/-- Nielsen's generalized beta function
`β_p(x) = ∫₀^∞ t ^ p * (1 / (1 + exp (-t))) * exp (-(x * t)) dt`. -/
noncomputable def nielsenBeta (p x : ℝ) : ℝ :=
  laplaceMoment (fun t ↦ 1 / (1 + Real.exp (-t))) p x

/-- Unfolding lemma for `nielsenBeta`. -/
theorem nielsenBeta_def (p x : ℝ) :
    nielsenBeta p x = laplaceMoment (fun t ↦ 1 / (1 + Real.exp (-t))) p x := by
  rw [nielsenBeta]

/-- Explicit integral formula for `nielsenBeta`. -/
theorem nielsenBeta_eq_integral (p x : ℝ) :
    nielsenBeta p x =
      ∫ t in Set.Ioi 0, t ^ p * (1 / (1 + Real.exp (-t))) * Real.exp (-(x * t)) := by
  rw [nielsenBeta, laplaceMoment_def]

private lemma nielsenKernel_pos {t : ℝ} : 0 < 1 / (1 + Real.exp (-t)) :=
  div_pos zero_lt_one (by positivity)

private lemma nielsenKernel_le_one {t : ℝ} : 1 / (1 + Real.exp (-t)) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith [Real.exp_pos (-t)]

private lemma continuous_nielsenKernel : Continuous (fun t : ℝ ↦ 1 / (1 + Real.exp (-t))) :=
  continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    fun _ ↦ by positivity

/-- Integrability of `t ↦ t ^ p * (1 / (1 + exp (-t))) * exp (-(x * t))` on `(0, ∞)` for
`p > -1` and `x > 0`. -/
theorem integrableOn_rpow_div_one_add_exp_mul_exp {p x : ℝ} (hp : -1 < p) (hx : 0 < x) :
    MeasureTheory.IntegrableOn
      (fun t ↦ t ^ p * (1 / (1 + Real.exp (-t))) * Real.exp (-(x * t))) (Set.Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (by linarith) hx).mono'
    ((((by fun_prop : Measurable fun t : ℝ ↦ t ^ p).mul
      continuous_nielsenKernel.measurable).mul
      (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-(x * t)))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hnn : 0 ≤ t ^ p * (1 / (1 + Real.exp (-t))) * Real.exp (-(x * t)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le p) nielsenKernel_pos.le) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn, add_sub_cancel_right]
  calc t ^ p * (1 / (1 + Real.exp (-t))) * Real.exp (-(x * t))
      ≤ t ^ p * 1 * Real.exp (-(x * t)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left nielsenKernel_le_one (Real.rpow_nonneg ht.le p))
          (Real.exp_pos _).le
    _ = t ^ p * Real.exp (-(x * t)) := by ring

/-- Strict positivity of `nielsenBeta p x` for `p > -1` and `x > 0`. -/
theorem nielsenBeta_pos {p x : ℝ} (hp : -1 < p) (hx : 0 < x) : 0 < nielsenBeta p x := by
  rw [nielsenBeta_def]
  exact laplaceMoment_pos (fun _ _ ↦ nielsenKernel_pos) hx
    (integrableOn_rpow_div_one_add_exp_mul_exp hp hx)

/-- Complete monotonicity of `nielsenBeta p` on `(0, ∞)` for `p > -1`. -/
theorem nielsenBeta_cm_Ioi {p : ℝ} (hp : -1 < p) :
    TauCeti.IsCompletelyMonotoneOnIoi (nielsenBeta p) := by
  have heq : nielsenBeta p = laplaceMoment (fun t ↦ 1 / (1 + Real.exp (-t))) p := by
    ext x; rw [nielsenBeta_def]
  rw [heq]
  exact isCompletelyMonotoneOnIoi_laplaceMoment
    continuous_nielsenKernel.measurable.aestronglyMeasurable
    (fun _ _ ↦ nielsenKernel_pos.le)
    (fun _ hx ↦ integrableOn_rpow_div_one_add_exp_mul_exp hp hx)

private lemma integral_rpow_mul_exp_neg_mul_Ioi_eq {p c : ℝ} (hp : -1 < p) (hc : 0 < c) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ p * Real.exp (-(c * t))) =
      Real.Gamma (p + 1) / c ^ (p + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one hp hc
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), t ^ p * Real.exp (-(c * t))) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ p * Real.exp (-c * t ^ (1 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_one, neg_mul]
  rw [hcongr, h, div_one, div_one, div_one, mul_one, Real.rpow_neg hc.le, inv_mul_eq_div]

private lemma nielsenBeta_zero_add_add_one {x : ℝ} (hx : 0 < x) :
    nielsenBeta 0 x + nielsenBeta 0 (x + 1) = 1 / x := by
  have hint0 := integrableOn_rpow_div_one_add_exp_mul_exp neg_one_lt_zero hx
  have hint1 := integrableOn_rpow_div_one_add_exp_mul_exp neg_one_lt_zero (by linarith : 0 < x + 1)
  rw [nielsenBeta_eq_integral, nielsenBeta_eq_integral, ← integral_add hint0 hint1]
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
        (t ^ (0 : ℝ) * (1 / (1 + Real.exp (-t))) * Real.exp (-(x * t)) +
          t ^ (0 : ℝ) * (1 / (1 + Real.exp (-t))) * Real.exp (-((x + 1) * t)))) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (0 : ℝ) * Real.exp (-(x * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hexp : Real.exp (-((x + 1) * t)) = Real.exp (-(x * t)) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hden : 1 + Real.exp (-t) ≠ 0 := by positivity
    rw [hexp, Real.rpow_zero, one_mul, one_mul]; field_simp [hden]
  rw [hcongr, integral_rpow_mul_exp_neg_mul_Ioi_eq neg_one_lt_zero hx, zero_add, Real.Gamma_one,
    Real.rpow_one]

/-- Representation of Nielsen's beta function `β_0(x)` via the digamma function:
`nielsenBeta 0 x = Real.digamma x - Real.digamma (x / 2) - Real.log 2` for `x > 0`. -/
theorem nielsenBeta_zero_eq_digamma {x : ℝ} (hx : 0 < x) :
    nielsenBeta 0 x = Real.digamma x - Real.digamma (x / 2) - Real.log 2 := by
  let g : ℝ → ℝ := fun y ↦ Real.digamma y - Real.digamma (y / 2) - Real.log 2
  have hg_step : ∀ y > 0, g (y + 2) - g y = 1 / (y + 1) - 1 / y := fun y hy ↦ by
    have hy0 : ∀ m : ℕ, y ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hy1 : ∀ m : ℕ, y + 1 ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hyh : ∀ m : ℕ, y / 2 ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd1 : Real.digamma (y + 2) = Real.digamma y + 1 / y + 1 / (y + 1) := by
      rw [show y + 2 = (y + 1) + 1 by ring, Real.digamma_apply_add_one hy1,
        Real.digamma_apply_add_one hy0]
    have hd2 : Real.digamma ((y + 2) / 2) = Real.digamma (y / 2) + 2 / y := by
      rw [show (y + 2) / 2 = y / 2 + 1 by ring, Real.digamma_apply_add_one hyh, one_div_div]
    dsimp only [g]; rw [hd1, hd2]; field_simp [hy.ne', (by linarith : y + 1 ≠ 0)]; ring
  have hb_step : ∀ y > 0, nielsenBeta 0 (y + 2) - nielsenBeta 0 y = 1 / (y + 1) - 1 / y := by
    intro y hy
    have h1 := nielsenBeta_zero_add_add_one hy
    have h2 := nielsenBeta_zero_add_add_one (by linarith : 0 < y + 1)
    rw [show y + 1 + 1 = y + 2 by ring] at h2; linarith
  let d : ℝ → ℝ := fun y ↦ nielsenBeta 0 y - g y
  have hd_per : ∀ k : ℕ, d x = d (x + 2 * (k : ℝ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hy : 0 < x + 2 * (k : ℝ) := by positivity
      have hstep : d (x + 2 * (k : ℝ) + 2) = d (x + 2 * (k : ℝ)) := by
        dsimp only [d]; linarith [hb_step _ hy, hg_step _ hy]
      rw [ih, ← hstep]; congr 1; push_cast; ring
  have hd_bound : ∀ y > 0, |d y| ≤ 4 / y := fun y hy ↦ by
    have hb_pos : 0 < nielsenBeta 0 y := nielsenBeta_pos neg_one_lt_zero hy
    have hb1_pos : 0 < nielsenBeta 0 (y + 1) := nielsenBeta_pos neg_one_lt_zero (by linarith)
    have hb_lt : nielsenBeta 0 y ≤ 1 / y := by linarith [nielsenBeta_zero_add_add_one hy]
    have hlog_eq : Real.log y - Real.log (y / 2) = Real.log 2 := by
      rw [Real.log_div hy.ne' two_ne_zero]; ring
    have hg_eq : g y = (Real.digamma y - Real.log y) -
        (Real.digamma (y / 2) - Real.log (y / 2)) := by dsimp only [g]; linarith
    have hdig1 := Real.abs_digamma_sub_log_le hy
    have hdig2 := Real.abs_digamma_sub_log_le (half_pos hy)
    rw [one_div_div] at hdig2
    have hg_abs : |g y| ≤ 3 / y := by
      rw [hg_eq]
      calc |(Real.digamma y - Real.log y) - (Real.digamma (y / 2) - Real.log (y / 2))|
          ≤ |Real.digamma y - Real.log y| + |Real.digamma (y / 2) - Real.log (y / 2)| :=
            abs_sub _ _
        _ ≤ 1 / y + 2 / y := add_le_add hdig1 hdig2
        _ = 3 / y := by ring
    calc |d y| ≤ |nielsenBeta 0 y| + |g y| := abs_sub _ _
      _ ≤ 1 / y + 3 / y := add_le_add (by rw [abs_of_pos hb_pos]; exact hb_lt) hg_abs
      _ = 4 / y := by ring
  have htend : Filter.Tendsto (fun k : ℕ ↦ (4 : ℝ) / (x + 2 * (k : ℝ)))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ x
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos))
  have habs_le : |d x| ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ by
      rw [hd_per k]; exact hd_bound (x + 2 * (k : ℝ)) (by positivity))
  have hd_zero : d x = 0 := abs_nonpos_iff.mp habs_le
  dsimp only [d, g] at hd_zero; linarith

/-- Iterated differentiation formula for Nielsen's beta function:
`(-1) ^ m * iteratedDeriv m (nielsenBeta 0) x = nielsenBeta m x` for all `m : ℕ` and `x > 0`. -/
theorem neg_one_pow_iteratedDeriv_nielsenBeta (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ m * iteratedDeriv m (nielsenBeta 0) x = nielsenBeta m x := by
  have heq : nielsenBeta 0 = laplaceMoment (fun t ↦ 1 / (1 + Real.exp (-t))) 0 := by
    ext y; rw [nielsenBeta_def]
  rw [heq, nielsenBeta_def]
  refine neg_one_pow_iteratedDeriv_laplaceMoment (fun _ _ ↦ nielsenKernel_pos.le)
    (fun y hy ↦ ?_) m hx
  simpa using integrableOn_rpow_div_one_add_exp_mul_exp neg_one_lt_zero hy

/-- Counterexample for `arXiv:2507.10954v1` line 884: the displayed exponent `(-1)^(m - 1)`
has the opposite sign for every `m ≥ 1` and `x > 0`; in particular at `m = 1, x = 1`,
`(-1)^(1 - 1) * deriv (nielsenBeta 0) 1 ≠ nielsenBeta 1 1`. -/
theorem not_neg_one_pow_sub_one_iteratedDeriv_nielsenBeta :
    (-1 : ℝ) ^ (1 - 1 : ℕ) * deriv (nielsenBeta 0) 1 ≠ nielsenBeta 1 1 ∧
      ∀ m : ℕ, 1 ≤ m → ∀ x > 0,
        (-1 : ℝ) ^ (m - 1) * iteratedDeriv m (nielsenBeta 0) x ≠ nielsenBeta m x := by
  have hgen : ∀ m : ℕ, 1 ≤ m → ∀ x > 0,
      (-1 : ℝ) ^ (m - 1) * iteratedDeriv m (nielsenBeta 0) x ≠ nielsenBeta m x := by
    intro m hm x hx heq
    have hid := neg_one_pow_iteratedDeriv_nielsenBeta m hx
    have hpos : 0 < nielsenBeta m x :=
      nielsenBeta_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) hx
    have hm1 : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
    have hneg : (-1 : ℝ) ^ m * iteratedDeriv m (nielsenBeta 0) x =
        -((-1 : ℝ) ^ (m - 1) * iteratedDeriv m (nielsenBeta 0) x) := by rw [hm1]; ring
    linarith
  exact ⟨by simpa [iteratedDeriv_one] using hgen 1 le_rfl 1 zero_lt_one, hgen⟩

/-! ### 2. The Alternating Hurwitz Zeta Function -/

/-- The alternating Hurwitz zeta function `ζ*(p, x)`, defined as the real part of
`LerchZeta.alternatingHurwitzZeta (p : ℂ) x`
(`PaperLib.NumberTheory.LSeries.LerchSpecialValues`). For `x > 0` and `p > 0`, it agrees with
the partial-sum limit `lim_{N → ∞} ∑_{k = 0}^{N - 1} (-1)^k / (k + x)^p` across `0 < p ≤ 1` as
well as `p > 1`, and vanishes for `x ≤ 0`. -/
noncomputable def altHurwitzZeta (p x : ℝ) : ℝ :=
  (LerchZeta.alternatingHurwitzZeta (p : ℂ) x).re

/-- Unfolding lemma for `altHurwitzZeta`. -/
theorem altHurwitzZeta_def (p x : ℝ) :
    altHurwitzZeta p x = (LerchZeta.alternatingHurwitzZeta (p : ℂ) x).re := by
  rw [altHurwitzZeta]

/-- Domain guard: `altHurwitzZeta p x = 0` whenever `x ≤ 0`. -/
@[simp]
theorem altHurwitzZeta_of_nonpos (p : ℝ) {x : ℝ} (hx : x ≤ 0) :
    altHurwitzZeta p x = 0 := by
  rw [altHurwitzZeta_def, LerchZeta.alternatingHurwitzZeta_of_nonpos (p : ℂ) hx]
  exact Complex.zero_re

private lemma re_altHurwitzTerm_ofReal {p x : ℝ} (hx : 0 < x) (k : ℕ) :
    ((-1 : ℂ) ^ k / ((k + x : ℝ) : ℂ) ^ (p : ℂ)).re =
      (-1 : ℝ) ^ k / ((k : ℝ) + x) ^ p := by
  have hrpow : ((((k : ℝ) + x) ^ p : ℝ) : ℂ) = ((k + x : ℝ) : ℂ) ^ (p : ℂ) :=
    Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (k : ℝ) + x) p
  have hcast : ((((-1 : ℝ) ^ k / ((k : ℝ) + x) ^ p) : ℝ) : ℂ) =
      (-1 : ℂ) ^ k / ((k + x : ℝ) : ℂ) ^ (p : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, hrpow]
  rw [← hcast, Complex.ofReal_re]

/-- Convergence of the alternating partial sums to `altHurwitzZeta p x` for all `p > 0, x > 0`. -/
theorem tendsto_sum_range_altHurwitzZeta {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + x) ^ p)
      Filter.atTop (𝓝 (altHurwitzZeta p x)) := by
  have hC := LerchZeta.tendsto_sum_alternatingHurwitzZeta_of_re_pos hx (s := (p : ℂ))
    (by simpa using hp)
  have hR := (Complex.continuous_re.tendsto _).comp hC
  rw [← altHurwitzZeta_def] at hR
  refine hR.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ re_altHurwitzTerm_ofReal hx k

private noncomputable def altHurwitzPair (p x : ℝ) (m : ℕ) : ℝ :=
  1 / ((2 * (m : ℝ)) + x) ^ p - 1 / ((2 * (m : ℝ) + 1) + x) ^ p

private lemma altHurwitzPair_pos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) (m : ℕ) :
    0 < altHurwitzPair p x m := by
  dsimp only [altHurwitzPair]
  have ha : 0 < 2 * (m : ℝ) + x := by positivity
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos ha p)
    (Real.rpow_lt_rpow ha.le (by linarith) hp))

private lemma altHurwitzPair_le {p x : ℝ} (hp : 0 < p) (hx : 0 < x) (m : ℕ) :
    altHurwitzPair p x m ≤ p / (2 * (m : ℝ) + x) ^ (p + 1) := by
  set a : ℝ := 2 * (m : ℝ) + x
  have ha : 0 < a := by positivity
  have hderiv : ∀ u ∈ Set.Ioo a (a + 1),
      HasDerivAt (fun t : ℝ ↦ t ^ (-p)) (-p * u ^ (-p - 1)) u := fun u hu ↦ by
    simpa using Real.hasDerivAt_rpow_const (p := -p) (Or.inl (ha.trans hu.1).ne')
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-p)) (Set.Icc a (a + 1)) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (ha.trans_le hu.1).ne'
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-p))
    (fun u ↦ -p * u ^ (-p - 1)) (by linarith : a < a + 1) hcont hderiv
  rw [add_sub_cancel_left, div_one] at hslope
  have hc_pos : 0 < c := ha.trans hc.1
  have hrpow_le : c ^ (-(p + 1)) ≤ a ^ (-(p + 1)) := by
    rw [Real.rpow_neg hc_pos.le, Real.rpow_neg ha.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha _)
      (Real.rpow_le_rpow ha.le hc.1.le (by linarith))
  have heq : altHurwitzPair p x m = a ^ (-p) - (a + 1) ^ (-p) := by
    dsimp only [altHurwitzPair, a]
    rw [one_div, one_div, Real.rpow_neg ha.le, Real.rpow_neg (by positivity),
      show 2 * (m : ℝ) + 1 + x = 2 * (m : ℝ) + x + 1 by ring]
  have hdiff : a ^ (-p) - (a + 1) ^ (-p) = p * c ^ (-(p + 1)) := by
    rw [show -(p + 1) = -p - 1 by ring]; linarith
  rw [heq, hdiff, div_eq_mul_inv, ← Real.rpow_neg ha.le]
  exact mul_le_mul_of_nonneg_left hrpow_le hp.le

private lemma summable_altHurwitzPair {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    Summable (altHurwitzPair p x) := by
  rw [← summable_nat_add_iff 1]
  have hbase : Summable (fun m : ℕ ↦ p * (1 / ((m + 1 : ℕ) : ℝ) ^ (p + 1))) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by linarith))).mul_left p
  refine Summable.of_nonneg_of_le (fun m ↦ (altHurwitzPair_pos hp hx (m + 1)).le)
    (fun m ↦ ?_) hbase
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  calc altHurwitzPair p x (m + 1)
      ≤ p / (2 * ((m + 1 : ℕ) : ℝ) + x) ^ (p + 1) := altHurwitzPair_le hp hx (m + 1)
    _ = p * (1 / (2 * ((m + 1 : ℕ) : ℝ) + x) ^ (p + 1)) := by ring
    _ ≤ p * (1 / ((m + 1 : ℕ) : ℝ) ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hm_pos _)
            (Real.rpow_le_rpow hm_pos.le (by linarith) (by linarith))) hp.le

private lemma sum_range_two_mul_altHurwitz (p x : ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range (2 * M), (-1 : ℝ) ^ k / ((k : ℝ) + x) ^ p) =
      ∑ m ∈ Finset.range M, altHurwitzPair p x m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    dsimp only [altHurwitzPair]
    have heven : (-1 : ℝ) ^ (2 * M) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hodd : (-1 : ℝ) ^ (2 * M + 1) = -1 := by rw [pow_succ, heven, one_mul]
    rw [heven, hodd]; push_cast; ring

private lemma tendsto_sum_range_paired {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + x) ^ p)
      Filter.atTop (𝓝 (∑' m : ℕ, altHurwitzPair p x m)) := by
  have hsum_even := (summable_altHurwitzPair hp hx).hasSum.tendsto_sum_nat
  have hdiv2 : Filter.Tendsto (fun N : ℕ ↦ N / 2) Filter.atTop Filter.atTop :=
    Nat.tendsto_div_const_atTop two_ne_zero
  have hmain := hsum_even.comp hdiv2
  have hrem_zero : Filter.Tendsto
      (fun N : ℕ ↦ if N % 2 = 0 then (0 : ℝ) else 1 / ((2 * ((N / 2 : ℕ) : ℝ)) + x) ^ p)
      Filter.atTop (𝓝 0) := by
    have hbase : Filter.Tendsto (fun N : ℕ ↦ 2 * ((N / 2 : ℕ) : ℝ) + x)
        Filter.atTop Filter.atTop :=
      tendsto_atTop_add_const_right _ x
        (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hdiv2).const_mul_atTop two_pos)
    have hbound : Filter.Tendsto (fun N : ℕ ↦ 1 / ((2 * ((N / 2 : ℕ) : ℝ)) + x) ^ p)
        Filter.atTop (𝓝 0) :=
      ((tendsto_rpow_atTop hp).inv_tendsto_atTop.comp hbase).congr fun N ↦ by
        simp [Function.comp_apply, one_div]
    refine squeeze_zero (fun N ↦ by split_ifs <;> positivity)
      (fun N ↦ by
        split_ifs
        · positivity
        · exact le_rfl) hbound
  have hcomb := hmain.add hrem_zero
  rw [add_zero] at hcomb
  refine hcomb.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  have hN : N = 2 * (N / 2) + N % 2 := (Nat.div_add_mod N 2).symm
  rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
  · simp only [hmod, ↓reduceIte, add_zero]
    conv_rhs => rw [hN, hmod, add_zero]
    exact (sum_range_two_mul_altHurwitz p x (N / 2)).symm
  · simp only [hmod, one_ne_zero, ↓reduceIte]
    conv_rhs => rw [hN, hmod]
    rw [Finset.sum_range_succ, sum_range_two_mul_altHurwitz]
    have heven : (-1 : ℝ) ^ (2 * (N / 2)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [heven]; push_cast; ring

/-- Paired-series formula for `altHurwitzZeta p x` across the full domain `p > 0, x > 0`. -/
theorem altHurwitzZeta_eq_tsum_paired {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    altHurwitzZeta p x =
      ∑' m : ℕ, (1 / ((2 * (m : ℝ)) + x) ^ p - 1 / ((2 * (m : ℝ) + 1) + x) ^ p) :=
  tendsto_nhds_unique (tendsto_sum_range_altHurwitzZeta hp hx) (tendsto_sum_range_paired hp hx)

/-- Strict positivity of `altHurwitzZeta p x` for all `p > 0` and `x > 0`. -/
theorem altHurwitzZeta_pos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    0 < altHurwitzZeta p x := by
  rw [altHurwitzZeta_eq_tsum_paired hp hx]
  exact (summable_altHurwitzPair hp hx).tsum_pos (fun m ↦ (altHurwitzPair_pos hp hx m).le) 0
    (altHurwitzPair_pos hp hx 0)

/-- On the absolute-convergence half-line `p > 1`, `altHurwitzZeta p x` agrees with the
unconditional `tsum`. -/
theorem altHurwitzZeta_eq_tsum {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    altHurwitzZeta p x = ∑' k : ℕ, (-1 : ℝ) ^ k / ((k : ℝ) + x) ^ p := by
  have hC := LerchZeta.hasSum_alternatingHurwitzZeta_of_one_lt_re hx (s := (p : ℂ))
    (by simpa using hp)
  have hR := (Complex.hasSum_re hC).congr_fun fun k ↦ (re_altHurwitzTerm_ofReal hx k).symm
  rw [altHurwitzZeta_def]
  exact hR.tsum_eq.symm

/-- Shift functional equation `ζ*(p, x) + ζ*(p, x + 1) = x ^ (-p)` for `p > 0` and `x > 0`. -/
theorem altHurwitzZeta_add_altHurwitzZeta_add_one {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    altHurwitzZeta p x + altHurwitzZeta p (x + 1) = x ^ (-p) := by
  have ht1 := (tendsto_sum_range_altHurwitzZeta hp hx).comp (tendsto_add_atTop_nat 1)
  have ht2 := tendsto_const_nhds (x := 1 / x ^ p).sub
    (tendsto_sum_range_altHurwitzZeta hp (by linarith : 0 < x + 1))
  have hcongr : ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k / ((k : ℝ) + x) ^ p) =
        1 / x ^ p - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + (x + 1)) ^ p := fun N ↦ by
    rw [Finset.sum_range_succ', pow_zero, Nat.cast_zero, zero_add, add_comm _ (1 / x ^ p),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg : ((k + 1 : ℕ) : ℝ) + x = (k : ℝ) + (x + 1) := by push_cast; ring
    rw [pow_succ, mul_neg_one, neg_div, harg]
  have heq := tendsto_nhds_unique ht1 (ht2.congr fun N ↦ (hcongr N).symm)
  rw [Real.rpow_neg hx.le, ← one_div]; linarith

/-- Gamma–integral representation `β_p(x) = Γ(p + 1) * ζ*(p + 1, x)` for `p > -1, x > 0`. -/
theorem nielsenBeta_eq_gamma_mul_altHurwitzZeta {p x : ℝ} (hp : -1 < p) (hx : 0 < x) :
    nielsenBeta p x = Real.Gamma (p + 1) * altHurwitzZeta (p + 1) x := by
  have hp1 : 0 < p + 1 := by linarith
  let g : ℕ → ℝ → ℝ := fun m t ↦
    t ^ p * Real.exp (-((2 * (m : ℝ) + x) * t)) -
      t ^ p * Real.exp (-(((2 * (m : ℝ) + 1) + x) * t))
  have hg_nonneg : ∀ m : ℕ, ∀ t > 0, 0 ≤ g m t := fun m t ht ↦
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (Real.rpow_nonneg ht.le p))
  have hg_int : ∀ m : ℕ, Integrable (g m) (volume.restrict (Set.Ioi 0)) := fun m ↦ by
    have h1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hp1
      (by positivity : 0 < 2 * (m : ℝ) + x)
    have h2 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hp1
      (by positivity : 0 < (2 * (m : ℝ) + 1) + x)
    rw [add_sub_cancel_right] at h1 h2; exact h1.sub h2
  have hg_eval : ∀ m : ℕ, (∫ t in Set.Ioi 0, g m t) =
      Real.Gamma (p + 1) * altHurwitzPair (p + 1) x m := fun m ↦ by
    have h1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hp1
      (by positivity : 0 < 2 * (m : ℝ) + x)
    have h2 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hp1
      (by positivity : 0 < (2 * (m : ℝ) + 1) + x)
    rw [add_sub_cancel_right] at h1 h2; dsimp only [g, altHurwitzPair]
    rw [integral_sub h1 h2,
      integral_rpow_mul_exp_neg_mul_Ioi_eq hp (by positivity : 0 < 2 * (m : ℝ) + x),
      integral_rpow_mul_exp_neg_mul_Ioi_eq hp (by positivity : 0 < (2 * (m : ℝ) + 1) + x)]; ring
  have hg_norm_sum : Summable (fun m : ℕ ↦ ∫ t in Set.Ioi 0, ‖g m t‖) := by
    refine ((summable_altHurwitzPair hp1 hx).mul_left (Real.Gamma (p + 1))).congr fun m ↦ ?_
    rw [← hg_eval m]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
      (Real.norm_of_nonneg (hg_nonneg m t ht)).symm
  have htsum_int :=
    (MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hg_norm_sum).symm
  have hpoint : ∀ t > 0, (∑' m : ℕ, g m t) =
      t ^ p * (1 / (1 + Real.exp (-t))) * Real.exp (-(x * t)) := fun t ht ↦ by
    set r : ℝ := Real.exp (-t)
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg r)
      (pow_lt_one₀ (Real.exp_pos (-t)).le hr1 two_ne_zero)).mul_left
      (t ^ p * (1 - r) * Real.exp (-(x * t)))
    have hterm : (fun m : ℕ ↦ t ^ p * (1 - r) * Real.exp (-(x * t)) * (r ^ 2) ^ m) =
        fun m : ℕ ↦ g m t := by
      ext m; dsimp only [g, r]
      have he1 : (Real.exp (-t) ^ 2) ^ m * Real.exp (-(x * t)) =
          Real.exp (-((2 * (m : ℝ) + x) * t)) := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      have he2 : Real.exp (-t) * ((Real.exp (-t) ^ 2) ^ m * Real.exp (-(x * t))) =
          Real.exp (-(((2 * (m : ℝ) + 1) + x) * t)) := by
        rw [he1, ← Real.exp_add]; congr 1; ring
      calc t ^ p * (1 - Real.exp (-t)) * Real.exp (-(x * t)) * (Real.exp (-t) ^ 2) ^ m
          = t ^ p * ((Real.exp (-t) ^ 2) ^ m * Real.exp (-(x * t))) -
              t ^ p * (Real.exp (-t) * ((Real.exp (-t) ^ 2) ^ m * Real.exp (-(x * t)))) := by ring
        _ = _ := by rw [he2, he1]
    rw [← hterm, hgeom.tsum_eq, show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
    have h1r : 1 - r ≠ 0 := by linarith
    have h1pr : 1 + r ≠ 0 := by linarith [Real.exp_pos (-t)]
    field_simp [h1r, h1pr]
  rw [nielsenBeta_eq_integral, altHurwitzZeta_eq_tsum_paired hp1 hx, ← tsum_mul_left]
  calc (∫ t in Set.Ioi 0, t ^ p * (1 / (1 + Real.exp (-t))) * Real.exp (-(x * t)))
      = ∫ t in Set.Ioi 0, ∑' m : ℕ, g m t :=
        setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ (hpoint t ht).symm
    _ = ∑' m : ℕ, ∫ t in Set.Ioi 0, g m t := htsum_int
    _ = ∑' m : ℕ, Real.Gamma (p + 1) * altHurwitzPair (p + 1) x m := tsum_congr hg_eval

/-- Shifted Gamma–integral representation `β_{p - 1}(x) = Γ(p) * ζ*(p, x)` for `p > 0, x > 0`. -/
theorem nielsenBeta_sub_one_eq_gamma_mul_altHurwitzZeta {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    nielsenBeta (p - 1) x = Real.Gamma p * altHurwitzZeta p x := by
  have h := nielsenBeta_eq_gamma_mul_altHurwitzZeta (p := p - 1) (by linarith) hx
  rwa [sub_add_cancel] at h

/-! ### 3. Boundary and Infinity Asymptotics -/

private lemma altHurwitzZeta_add_one_le {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    altHurwitzZeta p (x + 1) ≤ altHurwitzZeta p x := by
  have hle : nielsenBeta (p - 1) (x + 1) ≤ nielsenBeta (p - 1) x := by
    rw [nielsenBeta_eq_integral, nielsenBeta_eq_integral]
    refine setIntegral_mono_on
      (integrableOn_rpow_div_one_add_exp_mul_exp (by linarith) (by linarith))
      (integrableOn_rpow_div_one_add_exp_mul_exp (by linarith) hx)
      measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (mul_nonneg (Real.rpow_nonneg ht.le _) nielsenKernel_pos.le)
  rw [nielsenBeta_sub_one_eq_gamma_mul_altHurwitzZeta hp (by linarith),
    nielsenBeta_sub_one_eq_gamma_mul_altHurwitzZeta hp hx] at hle
  exact le_of_mul_le_mul_left hle (Real.Gamma_pos_of_pos hp)

/-- Near `x = 0⁺`, `x ^ p * altHurwitzZeta p x → 1` for every `p > 0`. -/
theorem tendsto_rpow_mul_altHurwitzZeta_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun x ↦ x ^ p * altHurwitzZeta p x) (𝓝[>] 0) (𝓝 1) := by
  have hlow_lim : Filter.Tendsto (fun x : ℝ ↦ 1 - (x / (x + 1)) ^ p) (𝓝[>] 0) (𝓝 1) := by
    have hq0 : Filter.Tendsto (fun x : ℝ ↦ x / (x + 1)) (𝓝 0) (𝓝 0) := by
      have h := tendsto_id.div (tendsto_id.add (tendsto_const_nhds (x := (1 : ℝ))))
        (by norm_num : (0 : ℝ) + 1 ≠ 0)
      rwa [zero_div] at h
    have hr : Filter.Tendsto (fun x : ℝ ↦ (x / (x + 1)) ^ p) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
        (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hq0
    simpa using (tendsto_const_nhds.sub hr).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have h1 := altHurwitzZeta_add_altHurwitzZeta_add_one hp hx
    have h2 := altHurwitzZeta_add_altHurwitzZeta_add_one hp (by linarith : 0 < x + 1)
    have hpos2 : 0 < altHurwitzZeta p (x + 1 + 1) := altHurwitzZeta_pos hp (by linarith)
    have hge : x ^ (-p) - (x + 1) ^ (-p) ≤ altHurwitzZeta p x := by linarith
    have hx_cancel : x ^ p * x ^ (-p) = 1 := by
      rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    have hdiv_eq : x ^ p * (x + 1) ^ (-p) = (x / (x + 1)) ^ p := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, Real.div_rpow hx.le (by linarith)]
    calc 1 - (x / (x + 1)) ^ p = x ^ p * (x ^ (-p) - (x + 1) ^ (-p)) := by
          rw [mul_sub, hx_cancel, hdiv_eq]
      _ ≤ x ^ p * altHurwitzZeta p x :=
          mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hx.le p)
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have h1 := altHurwitzZeta_add_altHurwitzZeta_add_one hp hx
    have hpos1 : 0 < altHurwitzZeta p (x + 1) := altHurwitzZeta_pos hp (by linarith)
    calc x ^ p * altHurwitzZeta p x
        ≤ x ^ p * x ^ (-p) := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx.le p)
      _ = 1 := by rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

/-- As `x → ∞`, `x ^ p * altHurwitzZeta p x → 1 / 2` for every `p > 0`. -/
theorem tendsto_rpow_mul_altHurwitzZeta_atTop {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun x ↦ x ^ p * altHurwitzZeta p x) Filter.atTop (𝓝 (1 / 2)) := by
  have hhalf_lb : ∀ y > 0, (1 / 2 : ℝ) * y ^ (-p) ≤ altHurwitzZeta p y := fun y hy ↦ by
    linarith [altHurwitzZeta_add_altHurwitzZeta_add_one hp hy, altHurwitzZeta_add_one_le hp hy]
  have hup_lim : Filter.Tendsto (fun x : ℝ ↦ 1 - (1 / 2 : ℝ) * (x / (x + 1)) ^ p)
      Filter.atTop (𝓝 (1 / 2)) := by
    have hrat : Filter.Tendsto (fun x : ℝ ↦ x / (x + 1)) Filter.atTop (𝓝 1) := by
      have hsum : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) + (1 : ℝ) / x)
          Filter.atTop (𝓝 ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      have hinv : Filter.Tendsto (fun x : ℝ ↦ ((1 : ℝ) + (1 : ℝ) / x)⁻¹) Filter.atTop (𝓝 1) := by
        simpa using hsum.inv₀ (by norm_num)
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne', (by linarith : x + 1 ≠ 0)]
    have hrpow : Filter.Tendsto (fun x : ℝ ↦ (x / (x + 1)) ^ p) Filter.atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hrat
    have hcomb := tendsto_const_nhds (x := (1 : ℝ)).sub (hrpow.const_mul (1 / 2 : ℝ))
    norm_num at hcomb
    exact hcomb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx_cancel : x ^ p * x ^ (-p) = 1 := by
      rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    calc (1 / 2 : ℝ) = x ^ p * ((1 / 2 : ℝ) * x ^ (-p)) := by
          rw [← mul_assoc, mul_comm (x ^ p), mul_assoc, hx_cancel, mul_one]
      _ ≤ x ^ p * altHurwitzZeta p x :=
          mul_le_mul_of_nonneg_left (hhalf_lb x hx) (Real.rpow_nonneg hx.le p)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h1 := altHurwitzZeta_add_altHurwitzZeta_add_one hp hx
    have h2 := hhalf_lb (x + 1) (by linarith)
    have hle : altHurwitzZeta p x ≤ x ^ (-p) - (1 / 2 : ℝ) * (x + 1) ^ (-p) := by linarith
    have hx_cancel : x ^ p * x ^ (-p) = 1 := by
      rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    have hdiv_eq : x ^ p * (x + 1) ^ (-p) = (x / (x + 1)) ^ p := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, Real.div_rpow hx.le (by linarith)]
    calc x ^ p * altHurwitzZeta p x
        ≤ x ^ p * (x ^ (-p) - (1 / 2 : ℝ) * (x + 1) ^ (-p)) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hx.le p)
      _ = 1 - (1 / 2 : ℝ) * (x / (x + 1)) ^ p := by
          rw [mul_sub, hx_cancel, ← mul_assoc, mul_comm (x ^ p), mul_assoc, hdiv_eq]

/-! ### 4. Critical Constants `tZero` and `thetaZero` and Kernel Log-Concavity/Convexity -/

private noncomputable def tZeroAux (t : ℝ) : ℝ :=
  t * Real.exp t - 2 * Real.exp t - t - 2

private lemma tZeroAux_lt_zero_of_le_two {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) :
    tZeroAux t < 0 := by
  dsimp only [tZeroAux]
  linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : t - 2 ≤ 0) (Real.exp_pos t).le]

private lemma strictMonoOn_tZeroAux_Ici_two : StrictMonoOn tZeroAux (Set.Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 2) (by unfold tZeroAux; fun_prop) ?_
  rw [interior_Ici]
  intro t (ht : 2 < t)
  have hd : HasDerivAt tZeroAux ((t - 1) * Real.exp t - 1) t := by
    unfold tZeroAux
    have h1 : HasDerivAt (fun u : ℝ ↦ u * Real.exp u) (1 * Real.exp t + t * Real.exp t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_exp t)
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * Real.exp u) (2 * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul 2
    exact (((h1.sub h2).sub (hasDerivAt_id t)).sub (hasDerivAt_const t 2)).congr_deriv (by ring)
  rw [hd.deriv]
  nlinarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < t)]

private lemma tZeroAux_twelve_fifths_pos : 0 < tZeroAux (12 / 5) := by
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow12 : (11 : ℝ) ^ 5 < Real.exp 1 ^ 12 := by
    calc (11 : ℝ) ^ 5 < (2.7182818283 : ℝ) ^ 12 := by norm_num
      _ < Real.exp 1 ^ 12 := pow_lt_pow_left₀ hexp1 (by norm_num) (by omega)
  have hexp_eq : Real.exp 1 ^ 12 = Real.exp (12 / 5) ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  rw [hexp_eq] at hpow12
  have hexp_gt : 11 < Real.exp (12 / 5) := by
    by_contra! hle
    linarith [pow_le_pow_left₀ (Real.exp_pos _).le hle 5]
  dsimp only [tZeroAux]; linarith

/-- Existence and uniqueness of the positive root `t₀` of `t * exp t - 2 * exp t - t - 2 = 0`. -/
theorem existsUnique_tZero :
    ∃! t : ℝ, 0 < t ∧ t * Real.exp t - 2 * Real.exp t - t - 2 = 0 := by
  have h2 : tZeroAux 2 ≤ 0 := by dsimp only [tZeroAux]; norm_num
  have hcont : ContinuousOn tZeroAux (Set.Icc 2 (12 / 5)) := by unfold tZeroAux; fun_prop
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 12 / 5)
    hcont ⟨h2, tZeroAux_twelve_fifths_pos.le⟩
  refine ⟨t₀, ⟨by linarith [ht₀_mem.1], ht₀_zero⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  have hy_ge : 2 ≤ y := by
    by_contra! hlt
    exact (tZeroAux_lt_zero_of_le_two hy_pos hlt.le).ne hy_eq
  exact strictMonoOn_tZeroAux_Ici_two.injOn hy_ge ht₀_mem.1 (hy_eq.trans ht₀_zero.symm)

/-- The unique positive solution `t₀ ≈ 2.399357` of `t * exp t - 2 * exp t - t - 2 = 0`. -/
noncomputable def tZero : ℝ := Classical.choose existsUnique_tZero.exists

/-- Defining positivity of `tZero`. -/
theorem tZero_pos : 0 < tZero := (Classical.choose_spec existsUnique_tZero.exists).1

/-- Defining transcendental equation satisfied by `tZero`. -/
theorem tZero_eq : tZero * Real.exp tZero - 2 * Real.exp tZero - tZero - 2 = 0 :=
  (Classical.choose_spec existsUnique_tZero.exists).2

/-- Uniqueness of `tZero` on `(0, ∞)`. -/
theorem tZero_unique {t : ℝ} (ht : 0 < t)
    (heq : t * Real.exp t - 2 * Real.exp t - t - 2 = 0) : t = tZero :=
  existsUnique_tZero.unique ⟨ht, heq⟩ ⟨tZero_pos, tZero_eq⟩

/-- Strict lower bound `2 < tZero`. -/
theorem two_lt_tZero : 2 < tZero := by
  by_contra! hle
  exact (tZeroAux_lt_zero_of_le_two tZero_pos hle).ne tZero_eq

/-- Strict upper bound `tZero < 12 / 5`. -/
theorem tZero_lt_twelve_fifths : tZero < 12 / 5 := by
  by_contra! hge
  have hmono : tZeroAux (12 / 5) ≤ tZeroAux tZero :=
    strictMonoOn_tZeroAux_Ici_two.monotoneOn (by norm_num) two_lt_tZero.le hge
  rw [show tZeroAux tZero = 0 from tZero_eq] at hmono
  linarith [tZeroAux_twelve_fifths_pos]

/-- Critical parameter `θ₀ = -(t₀ ^ 2 * exp t₀ / (exp t₀ + 1) ^ 2) ≈ -0.439228`. -/
noncomputable def thetaZero : ℝ :=
  -(tZero ^ 2 * Real.exp tZero / (Real.exp tZero + 1) ^ 2)

/-- Unfolding lemma for `thetaZero`. -/
theorem thetaZero_def :
    thetaZero = -(tZero ^ 2 * Real.exp tZero / (Real.exp tZero + 1) ^ 2) := by
  rw [thetaZero]

/-- Algebraic simplification `thetaZero = -((tZero ^ 2 - 4) / 4)` deduced from `tZero_eq`. -/
theorem thetaZero_eq_neg_sq_sub_four_div_four :
    thetaZero = -((tZero ^ 2 - 4) / 4) := by
  rw [thetaZero_def, neg_inj]
  have hrel : (tZero - 2) * Real.exp tZero = tZero + 2 := by linarith [tZero_eq]
  have hsub_ne : tZero - 2 ≠ 0 := sub_ne_zero.mpr two_lt_tZero.ne'
  have hexp_pos : Real.exp tZero + 1 ≠ 0 := by positivity
  have h1 : (tZero - 2) * (Real.exp tZero + 1) = 2 * tZero := by linarith
  have h2 : (tZero - 2) ^ 2 * (Real.exp tZero + 1) ^ 2 = 4 * tZero ^ 2 := by
    calc (tZero - 2) ^ 2 * (Real.exp tZero + 1) ^ 2
        = ((tZero - 2) * (Real.exp tZero + 1)) ^ 2 := by ring
      _ = 4 * tZero ^ 2 := by rw [h1]; ring
  have h3 : (tZero - 2) ^ 2 * (tZero ^ 2 * Real.exp tZero) = tZero ^ 2 * (tZero ^ 2 - 4) := by
    calc (tZero - 2) ^ 2 * (tZero ^ 2 * Real.exp tZero)
        = tZero ^ 2 * (tZero - 2) * ((tZero - 2) * Real.exp tZero) := by ring
      _ = tZero ^ 2 * (tZero ^ 2 - 4) := by rw [hrel]; ring
  rw [div_eq_div_iff (pow_ne_zero 2 hexp_pos) (by norm_num)]
  apply mul_left_cancel₀ (pow_ne_zero 2 hsub_ne)
  calc (tZero - 2) ^ 2 * (tZero ^ 2 * Real.exp tZero * 4)
      = 4 * ((tZero - 2) ^ 2 * (tZero ^ 2 * Real.exp tZero)) := by ring
    _ = (tZero ^ 2 - 4) * (4 * tZero ^ 2) := by rw [h3]; ring
    _ = (tZero - 2) ^ 2 * ((tZero ^ 2 - 4) * (Real.exp tZero + 1) ^ 2) := by rw [← h2]; ring

/-- Sharp enclosure `-1 / 2 < thetaZero < 0`. -/
theorem neg_half_lt_thetaZero_and_lt_zero : -1 / 2 < thetaZero ∧ thetaZero < 0 := by
  rw [thetaZero_eq_neg_sq_sub_four_div_four]
  have hgt : 2 < tZero := two_lt_tZero
  have hlt : tZero < 12 / 5 := tZero_lt_twelve_fifths
  exact ⟨by nlinarith, by nlinarith⟩

private noncomputable def nielsenPsi (t : ℝ) : ℝ :=
  t ^ 2 * Real.exp t / (Real.exp t + 1) ^ 2

private lemma continuous_nielsenPsi : Continuous nielsenPsi :=
  ((continuous_pow 2).mul Real.continuous_exp).div
    ((Real.continuous_exp.add continuous_const).pow 2) fun _ ↦ by positivity

private lemma hasDerivAt_log_rpow_div_one_add_exp (theta : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Real.log ∘ fun u : ℝ ↦ u ^ theta * (1 / (1 + Real.exp (-u))))
      (theta / t + 1 / (Real.exp t + 1)) t := by
  have hev : (Real.log ∘ fun u : ℝ ↦ u ^ theta * (1 / (1 + Real.exp (-u)))) =ᶠ[𝓝 t]
      fun u : ℝ ↦ theta * Real.log u - Real.log (1 + Real.exp (-u)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
    simp only [Function.comp_apply]
    rw [Real.log_mul (Real.rpow_pos_of_pos hu theta).ne' nielsenKernel_pos.ne',
      Real.log_rpow hu, one_div, Real.log_inv]
    ring
  have hd_log : HasDerivAt (fun u : ℝ ↦ theta * Real.log u) (theta * t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').const_mul theta
  have hd_neg_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
  have hd_exp : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-u)) (-Real.exp (-t)) t :=
    ((hasDerivAt_const t (1 : ℝ)).add hd_neg_exp).congr_deriv (by ring)
  refine ((hd_log.sub (hd_exp.log (by positivity))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Real.exp_neg t]
  have he_pos : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have he1_pos : Real.exp t + 1 ≠ 0 := by positivity
  field_simp [ht.ne', he_pos, he1_pos]
  ring

private lemma deriv2_log_rpow_div_one_add_exp (theta : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv^[2] (Real.log ∘ fun u : ℝ ↦ u ^ theta * (1 / (1 + Real.exp (-u)))) t =
      -(theta + nielsenPsi t) / t ^ 2 := by
  have hd1_ev : deriv (Real.log ∘ fun u : ℝ ↦ u ^ theta * (1 / (1 + Real.exp (-u)))) =ᶠ[𝓝 t]
      fun u : ℝ ↦ theta * u⁻¹ + (Real.exp u + 1)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
    rw [(hasDerivAt_log_rpow_div_one_add_exp theta hu).deriv, div_eq_mul_inv, one_div]
  have ha : HasDerivAt (fun u : ℝ ↦ theta * u⁻¹) (theta * -(t ^ 2)⁻¹) t :=
    (hasDerivAt_inv ht.ne').const_mul theta
  have hs1 : HasDerivAt (fun u : ℝ ↦ Real.exp u + 1) (Real.exp t) t :=
    ((Real.hasDerivAt_exp t).add (hasDerivAt_const t 1)).congr_deriv (by ring)
  have hb : HasDerivAt (fun u : ℝ ↦ (Real.exp u + 1)⁻¹)
      (-(Real.exp t) / (Real.exp t + 1) ^ 2) t := hs1.inv (by positivity)
  have hab : HasDerivAt (fun u : ℝ ↦ theta * u⁻¹ + (Real.exp u + 1)⁻¹)
      (theta * -(t ^ 2)⁻¹ + -(Real.exp t) / (Real.exp t + 1) ^ 2) t := ha.add hb
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1_ev.deriv_eq, hab.deriv]
  dsimp only [nielsenPsi]
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  have he2 : (Real.exp t + 1) ^ 2 ≠ 0 := by positivity
  field_simp [ht2, he2]; ring

private lemma nielsenPsi_lt_at_tZero {t : ℝ} (ht : 0 < t) (hne : t ≠ tZero) :
    nielsenPsi t < nielsenPsi tZero := by
  have hderiv : ∀ u > 0, HasDerivAt nielsenPsi
      (-(u * Real.exp u * tZeroAux u) / (Real.exp u + 1) ^ 3) u := fun u _ ↦ by
    unfold nielsenPsi tZeroAux
    have hp2 : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by ring)
    have hnum : HasDerivAt (fun v : ℝ ↦ v ^ 2 * Real.exp v)
        ((2 * u) * Real.exp u + u ^ 2 * Real.exp u) u := hp2.mul (Real.hasDerivAt_exp u)
    have hs1 : HasDerivAt (fun v : ℝ ↦ Real.exp v + 1) (Real.exp u) u :=
      ((Real.hasDerivAt_exp u).add (hasDerivAt_const u 1)).congr_deriv (by ring)
    have hden : HasDerivAt (fun v : ℝ ↦ (Real.exp v + 1) ^ 2)
        (2 * (Real.exp u + 1) * Real.exp u) u := (hs1.pow 2).congr_deriv (by ring)
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    have he1 : Real.exp u + 1 ≠ 0 := by positivity
    field_simp [he1]; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn nielsenPsi (Set.Icc t tZero) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t tZero)
        continuous_nielsenPsi.continuousOn fun u hu ↦ ?_
      rw [interior_Icc] at hu
      have hu_pos : 0 < u := ht.trans hu.1
      have hue : 0 < u * Real.exp u := mul_pos hu_pos (Real.exp_pos u)
      rw [(hderiv u hu_pos).deriv]
      have hphi_neg : tZeroAux u < 0 := by
        rcases le_or_gt u 2 with hu2 | hu2
        · exact tZeroAux_lt_zero_of_le_two hu_pos hu2
        · exact (strictMonoOn_tZeroAux_Ici_two hu2.le two_lt_tZero.le hu.2).trans_eq tZero_eq
      exact div_pos (by nlinarith) (by positivity)
    exact hmono (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
  · have hanti : StrictAntiOn nielsenPsi (Set.Icc tZero t) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc tZero t)
        continuous_nielsenPsi.continuousOn fun u hu ↦ ?_
      rw [interior_Icc] at hu
      have hu_pos : 0 < u := tZero_pos.trans hu.1
      have hue : 0 < u * Real.exp u := mul_pos hu_pos (Real.exp_pos u)
      rw [(hderiv u hu_pos).deriv]
      have hphi_pos : 0 < tZeroAux u := by
        calc (0 : ℝ) = tZeroAux tZero := tZero_eq.symm
          _ < tZeroAux u :=
            strictMonoOn_tZeroAux_Ici_two two_lt_tZero.le (two_lt_tZero.trans hu.1).le hu.1
      exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    exact hanti (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt

private lemma continuousOn_log_rpow_nielsenKernel (theta : ℝ) {s : Set ℝ}
    (hs : ∀ t ∈ s, 0 < t) :
    ContinuousOn (Real.log ∘ fun t : ℝ ↦ t ^ theta * (1 / (1 + Real.exp (-t)))) s :=
  ContinuousOn.log
    ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hs t ht).ne').mul
      continuous_nielsenKernel.continuousOn)
    fun t ht ↦ (mul_pos (Real.rpow_pos_of_pos (hs t ht) theta) nielsenKernel_pos).ne'

/-- Strict log-concavity of `t ↦ t ^ theta * (1 / (1 + exp (-t)))` on `(0, ∞)` for `0 ≤ theta`. -/
theorem strictLogConcaveOnIoi_rpow_div_one_add_exp {theta : ℝ} (htheta : 0 ≤ theta) :
    StrictLogConcaveOnIoi (fun t ↦ t ^ theta * (1 / (1 + Real.exp (-t)))) := by
  refine strictLogConcaveOnIoi_of_deriv2_neg
    (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht theta) nielsenKernel_pos)
    (continuousOn_log_rpow_nielsenKernel theta fun _ ht ↦ ht) fun t (ht : 0 < t) ↦ ?_
  rw [deriv2_log_rpow_div_one_add_exp theta ht]
  have hpsi : 0 < nielsenPsi t := by dsimp [nielsenPsi]; positivity
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos ht)

/-- Strict log-convexity of `t ↦ t ^ theta * (1 / (1 + exp (-t)))` on `(0, ∞)` for
`theta ≤ thetaZero`. -/
theorem strictLogConvexOnIoi_rpow_div_one_add_exp {theta : ℝ} (htheta : theta ≤ thetaZero) :
    StrictLogConvexOnIoi (fun t ↦ t ^ theta * (1 / (1 + Real.exp (-t)))) := by
  refine strictLogConvexOnIoi_of_deriv2_pos_except
    (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht theta) nielsenKernel_pos)
    (continuousOn_log_rpow_nielsenKernel theta fun _ ht ↦ ht) ?_
    ⟨tZero, tZero_pos, fun t ht hne ↦ ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ theta / t + 1 / (Real.exp t + 1)) (Set.Ioi 0) :=
      (continuousOn_const.div continuousOn_id fun t (ht : 0 < t) ↦ ht.ne').add
        (continuousOn_const.div (Real.continuous_exp.continuousOn.add continuousOn_const)
          fun _ _ ↦ by positivity)
    exact hcont.congr fun t (ht : 0 < t) ↦ (hasDerivAt_log_rpow_div_one_add_exp theta ht).deriv
  · rw [deriv2_log_rpow_div_one_add_exp theta ht]
    have hlt := nielsenPsi_lt_at_tZero ht hne
    have hth0 : thetaZero = -nielsenPsi tZero := by rw [thetaZero_def]; rfl
    exact div_pos (by linarith) (sq_pos_of_pos ht)

/-- Necessary and sufficient condition for log-concavity of
`t ↦ t ^ theta * (1 / (1 + exp (-t)))` on `(0, ∞)`. -/
theorem logConcaveOnIoi_rpow_div_one_add_exp_iff {theta : ℝ} :
    Convex.LogConcaveOn (Set.Ioi 0) (fun t ↦ t ^ theta * (1 / (1 + Real.exp (-t)))) ↔
      0 ≤ theta := by
  refine ⟨fun hconc ↦ ?_, fun htheta ↦
    (strictLogConcaveOnIoi_rpow_div_one_add_exp htheta).logConcaveOn⟩
  by_contra! hneg
  have hlim : Filter.Tendsto nielsenPsi Filter.atTop (𝓝 0) := by
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 zero_lt_one
    refine squeeze_zero' (Eventually.of_forall fun t ↦ by dsimp [nielsenPsi]; positivity) ?_ h0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    dsimp only [nielsenPsi]; rw [Real.rpow_two, neg_one_mul]
    have he : t ^ 2 * Real.exp (-t) = t ^ 2 * Real.exp t / (Real.exp t) ^ 2 := by
      rw [Real.exp_neg]; have hne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'; field_simp [hne]
    rw [he]
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (Real.exp_pos t))
      (pow_le_pow_left₀ (Real.exp_pos t).le (by linarith) 2)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (neg_pos.mpr hneg)))
  set a : ℝ := max T 1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
  have hconv_Ioi : StrictConvexOn ℝ (Set.Ioi a)
      (Real.log ∘ fun u : ℝ ↦ u ^ theta * (1 / (1 + Real.exp (-u)))) := by
    refine strictConvexOn_of_deriv2_pos' (convex_Ioi a)
      (continuousOn_log_rpow_nielsenKernel theta fun _ ht ↦ ha_pos.trans ht)
      fun t (ht : a < t) ↦ ?_
    rw [deriv2_log_rpow_div_one_add_exp theta (ha_pos.trans ht)]
    have hpsi_lt : nielsenPsi t < -theta := hT t ((le_max_left T 1).trans ht.le)
    exact div_pos (by linarith) (sq_pos_of_pos (ha_pos.trans ht))
  have h1 := hconv_Ioi.2 (show a < a + 1 by linarith) (show a < a + 3 by linarith) (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h2 := hconc.concaveOn_log.2 (show 0 < a + 1 by linarith) (show 0 < a + 3 by linarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Function.comp_apply, smul_eq_mul] at h1 h2; linarith

/-- Necessary and sufficient condition for log-convexity of
`t ↦ t ^ theta * (1 / (1 + exp (-t)))` on `(0, ∞)`. -/
theorem logConvexOnIoi_rpow_div_one_add_exp_iff {theta : ℝ} :
    Convex.LogConvexOn (Set.Ioi 0) (fun t ↦ t ^ theta * (1 / (1 + Real.exp (-t)))) ↔
      theta ≤ thetaZero := by
  refine ⟨fun hconv ↦ ?_, fun htheta ↦
    (strictLogConvexOnIoi_rpow_div_one_add_exp htheta).logConvexOn⟩
  by_contra! hgt
  have hsum_pos : 0 < theta + nielsenPsi tZero := by
    have hth0 : thetaZero = -nielsenPsi tZero := by rw [thetaZero_def]; rfl
    linarith
  have hev_pos : ∀ᶠ t in 𝓝 tZero, 0 < theta + nielsenPsi t :=
    (continuousAt_const.add continuous_nielsenPsi.continuousAt).eventually (lt_mem_nhds hsum_pos)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev_pos
  set r : ℝ := min (δ / 2) (tZero / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos tZero_pos)
  have hconc_Ioo : StrictConcaveOn ℝ (Set.Ioo (tZero - r) (tZero + r))
      (Real.log ∘ fun u : ℝ ↦ u ^ theta * (1 / (1 + Real.exp (-u)))) := by
    refine strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _)
      (continuousOn_log_rpow_nielsenKernel theta fun t ht ↦ by
        linarith [ht.1, min_le_right (δ / 2) (tZero / 2)])
      fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1, min_le_right (δ / 2) (tZero / 2)]
    have hdist : dist t tZero < δ := by
      rw [Real.dist_eq, abs_lt]
      have hr_le : r ≤ δ / 2 := min_le_left _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [deriv2_log_rpow_div_one_add_exp theta ht_pos]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hδ_ball hdist)) (sq_pos_of_pos ht_pos)
  have hx_mem : tZero - r / 2 ∈ Set.Ioo (tZero - r) (tZero + r) := ⟨by linarith, by linarith⟩
  have hy_mem : tZero + r / 2 ∈ Set.Ioo (tZero - r) (tZero + r) := ⟨by linarith, by linarith⟩
  have h1 := hconc_Ioo.2 hx_mem hy_mem (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h2 := (hconv.convexOn_log (fun t ht ↦
      mul_pos (Real.rpow_pos_of_pos ht theta) nielsenKernel_pos)).2
    (show 0 < tZero - r / 2 by linarith [min_le_right (δ / 2) (tZero / 2)])
    (show 0 < tZero + r / 2 by linarith [tZero_pos]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Function.comp_apply, smul_eq_mul] at h1 h2; linarith

/-- Counterexample for `arXiv:2507.10954v1` line 938: the unsigned expression
`tZero ^ 2 * exp tZero / (exp tZero + 1) ^ 2` is strictly positive, whereas `theta = 0` satisfies
`0 ≤ tZero ^ 2 * exp tZero / (exp tZero + 1) ^ 2` yet fails both kernel log-convexity and upper
complete monotonicity in Proposition 3 (for `p = ![1, 1]`, `q = ![2, 0]`). -/
theorem pos_tZero_sq_mul_exp_div_sq_and_not_logConvex_zero :
    0 < tZero ^ 2 * Real.exp tZero / (Real.exp tZero + 1) ^ 2 ∧
      ¬ Convex.LogConvexOn (Set.Ioi 0) (fun t ↦ t ^ (0 : ℝ) * (1 / (1 + Real.exp (-t)))) ∧
      ¬ TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ -mathcalD (fun t ↦ 1 / (1 + Real.exp (-t))) ![1, 1] ![2, 0]
          (lambdaTheta ![1, 1] ![2, 0] 0) x) := by
  have hpos : 0 < tZero ^ 2 * Real.exp tZero / (Real.exp tZero + 1) ^ 2 :=
    div_pos (mul_pos (sq_pos_of_pos tZero_pos) (Real.exp_pos _)) (by positivity)
  refine ⟨hpos, ?_, ?_⟩
  · rw [logConvexOnIoi_rpow_div_one_add_exp_iff]
    linarith [neg_half_lt_thetaZero_and_lt_zero.2]
  · intro hcm
    have hm : StrictAntitoneMajorized (![1, 1] : Fin 2 → ℝ) ![2, 0] := by
      refine ⟨antitoneMajorized_fin2_iff.mpr (by simp; norm_num), fun h ↦ ?_⟩
      have h0 := congr_fun h 0; norm_num at h0
    have hgt := (theorem1_strictLogConcave_pos (fun _ _ ↦ nielsenKernel_pos) (convex_Ioi (-1))
      (fun _ hr _ hx ↦ integrableOn_rpow_div_one_add_exp_mul_exp hr hx) le_rfl
      (fun j ↦ by fin_cases j <;> simp)
      (fun j ↦ by fin_cases j <;> norm_num [Set.mem_Ioi]) hm
      (by simp) (strictLogConcaveOnIoi_rpow_div_one_add_exp le_rfl)).2 1 zero_lt_one
    linarith [hcm.nonneg zero_lt_one]

/-! ### 5. Complete Monotonicity, Sharp Ratio Bounds, Turán Inequalities, and Log-Convexity -/

private lemma cm_Ioi_scale_congr {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (heq : Set.EqOn f (fun x ↦ c * g x) (Set.Ioi 0)) :
    TauCeti.IsCompletelyMonotoneOnIoi g ↔ TauCeti.IsCompletelyMonotoneOnIoi f := by
  refine ⟨fun hg ↦ (hg.smul hc.le).congr heq, fun hf ↦ ?_⟩
  refine (hf.smul (inv_pos.mpr hc).le).congr fun x (hx : 0 < x) ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, heq hx, inv_mul_cancel_left₀ hc.ne']

/-- **Proposition 3 (lower complete monotonicity)**: for `n ≥ 2`, `p, q ∈ (-1, ∞)^n` with
`AntitoneMajorized p q`, and `0 ≤ theta < 1 + min (p_{n-1}) (q_{n-1})`,
`x ↦ (∏ j, β_{p j}(x)) - lambdaTheta p q theta * (∏ j, β_{q j}(x))` is completely monotone on
`(0, ∞)`. -/
theorem prop_nielsenBeta_cm_lower {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, -1 < p j) (hq : ∀ j, -1 < q j) (hpq : AntitoneMajorized p q)
    {theta : ℝ} (htheta0 : 0 ≤ theta)
    (htheta : theta < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩)) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ (∏ j, nielsenBeta (p j) x) - lambdaTheta p q theta * ∏ j, nielsenBeta (q j) x) := by
  refine (theorem1_logConcave (fun _ _ ↦ nielsenKernel_pos) (convex_Ioi (-1))
    (fun _ hr _ hx ↦ integrableOn_rpow_div_one_add_exp_mul_exp hr hx) hn hp hq hpq htheta
    (strictLogConcaveOnIoi_rpow_div_one_add_exp htheta0).logConcaveOn).congr fun x _ ↦ ?_
  rw [mathcalD_def]; simp only [nielsenBeta_def]

/-- **Proposition 3 (upper complete monotonicity)**: for `n ≥ 2`, `p, q ∈ (-1, ∞)^n` with
`AntitoneMajorized p q`, and `theta ≤ thetaZero`,
`x ↦ -((∏ j, β_{p j}(x)) - lambdaTheta p q theta * (∏ j, β_{q j}(x)))` is completely monotone on
`(0, ∞)`. -/
theorem prop_nielsenBeta_cm_upper {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, -1 < p j) (hq : ∀ j, -1 < q j) (hpq : AntitoneMajorized p q)
    {theta : ℝ} (htheta : theta ≤ thetaZero) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ -((∏ j, nielsenBeta (p j) x) -
        lambdaTheta p q theta * ∏ j, nielsenBeta (q j) x)) := by
  have hlt : theta < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := by
    linarith [lt_min (hp ⟨n - 1, by omega⟩) (hq ⟨n - 1, by omega⟩),
      neg_half_lt_thetaZero_and_lt_zero.2]
  refine (theorem1_logConvex (fun _ _ ↦ nielsenKernel_pos) (convex_Ioi (-1))
    (fun _ hr _ hx ↦ integrableOn_rpow_div_one_add_exp_mul_exp hr hx) hn hp hq hpq hlt
    (strictLogConvexOnIoi_rpow_div_one_add_exp htheta).logConvexOn).congr fun x _ ↦ ?_
  dsimp only; rw [mathcalD_def]; simp only [nielsenBeta_def]

private lemma tendsto_prod_altHurwitzZeta_div {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hsum : ∑ j, p j = ∑ j, q j) :
    Filter.Tendsto
        (fun x ↦ (∏ j, altHurwitzZeta (p j) x) / (∏ j, altHurwitzZeta (q j) x))
        (𝓝[>] 0) (𝓝 1) ∧
      Filter.Tendsto
        (fun x ↦ (∏ j, altHurwitzZeta (p j) x) / (∏ j, altHurwitzZeta (q j) x))
        Filter.atTop (𝓝 1) := by
  have hcongr : ∀ x > 0,
      (∏ j, altHurwitzZeta (p j) x) / (∏ j, altHurwitzZeta (q j) x) =
        (∏ j, (x ^ p j * altHurwitzZeta (p j) x)) /
          (∏ j, (x ^ q j * altHurwitzZeta (q j) x)) := fun x hx ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hx,
      ← Real.rpow_sum_of_pos hx, hsum, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hx _).ne']
  constructor
  · have hnum : Filter.Tendsto (fun x ↦ ∏ j, (x ^ p j * altHurwitzZeta (p j) x))
        (𝓝[>] 0) (𝓝 (∏ _j : Fin n, (1 : ℝ))) :=
      tendsto_finsetProd Finset.univ fun j _ ↦ tendsto_rpow_mul_altHurwitzZeta_nhdsGT_zero (hp j)
    have hden : Filter.Tendsto (fun x ↦ ∏ j, (x ^ q j * altHurwitzZeta (q j) x))
        (𝓝[>] 0) (𝓝 (∏ _j : Fin n, (1 : ℝ))) :=
      tendsto_finsetProd Finset.univ fun j _ ↦ tendsto_rpow_mul_altHurwitzZeta_nhdsGT_zero (hq j)
    simp only [Finset.prod_const_one] at hnum hden
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦
      (hcongr x hx).symm)
  · have hnum : Filter.Tendsto (fun x ↦ ∏ j, (x ^ p j * altHurwitzZeta (p j) x))
        Filter.atTop (𝓝 (∏ _j : Fin n, (1 / 2 : ℝ))) :=
      tendsto_finsetProd Finset.univ fun j _ ↦ tendsto_rpow_mul_altHurwitzZeta_atTop (hp j)
    have hden : Filter.Tendsto (fun x ↦ ∏ j, (x ^ q j * altHurwitzZeta (q j) x))
        Filter.atTop (𝓝 (∏ _j : Fin n, (1 / 2 : ℝ))) :=
      tendsto_finsetProd Finset.univ fun j _ ↦ tendsto_rpow_mul_altHurwitzZeta_atTop (hq j)
    have hc_ne : (∏ _j : Fin n, (1 / 2 : ℝ)) ≠ 0 := (Finset.prod_pos fun _ _ ↦ by norm_num).ne'
    have hdiv := hnum.div hden hc_ne
    rw [div_self hc_ne] at hdiv
    exact hdiv.congr' (Filter.Eventually.mono (eventually_gt_atTop 0) fun x hx ↦
      (hcongr x hx).symm)

/-- **Proposition 3 (double inequality and boundary limits)**: for `n ≥ 2`, `p, q ∈ (-1, ∞)^n`
with `StrictAntitoneMajorized p q`, `0 ≤ vartheta < 1 + min (p_{n-1}) (q_{n-1})`, and
`theta ≤ thetaZero`, the strict Gamma-ratio double inequality holds on `(0, ∞)` and the ratio
converges to `∏ j, Γ(p j + 1) / Γ(q j + 1)` both as `x → 0⁺` and as `x → ∞`. -/
theorem prop_nielsenBeta_ratio_bounds {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, -1 < p j) (hq : ∀ j, -1 < q j) (hpq : StrictAntitoneMajorized p q)
    {vartheta theta : ℝ} (hvt0 : 0 ≤ vartheta)
    (hvt : vartheta < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩))
    (hth : theta ≤ thetaZero) :
    (∀ x > 0,
      (∏ j, Real.Gamma (p j - vartheta + 1) / Real.Gamma (q j - vartheta + 1)) <
        (∏ j, nielsenBeta (p j) x) / (∏ j, nielsenBeta (q j) x) ∧
      (∏ j, nielsenBeta (p j) x) / (∏ j, nielsenBeta (q j) x) <
        ∏ j, Real.Gamma (p j - theta + 1) / Real.Gamma (q j - theta + 1)) ∧
    Filter.Tendsto
      (fun x ↦ (∏ j, nielsenBeta (p j) x) / (∏ j, nielsenBeta (q j) x))
      (𝓝[>] 0) (𝓝 (∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1))) ∧
    Filter.Tendsto
      (fun x ↦ (∏ j, nielsenBeta (p j) x) / (∏ j, nielsenBeta (q j) x))
      Filter.atTop (𝓝 (∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1))) := by
  have hth_lt : theta < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := by
    linarith [lt_min (hp ⟨n - 1, by omega⟩) (hq ⟨n - 1, by omega⟩),
      neg_half_lt_thetaZero_and_lt_zero.2]
  have hlow := (theorem1_strictLogConcave_pos (fun _ _ ↦ nielsenKernel_pos) (convex_Ioi (-1))
    (fun _ hr _ hx ↦ integrableOn_rpow_div_one_add_exp_mul_exp hr hx)
    hn hp hq hpq hvt (strictLogConcaveOnIoi_rpow_div_one_add_exp hvt0)).2
  have hup := (theorem1_strictLogConvex_neg (fun _ _ ↦ nielsenKernel_pos) (convex_Ioi (-1))
    (fun _ hr _ hx ↦ integrableOn_rpow_div_one_add_exp_mul_exp hr hx)
    hn hp hq hpq hth_lt (strictLogConvexOnIoi_rpow_div_one_add_exp hth)).2
  obtain ⟨hl0, hltop⟩ := tendsto_prod_altHurwitzZeta_div (p := fun j ↦ p j + 1)
    (q := fun j ↦ q j + 1) (fun j ↦ by linarith [hp j])
    (fun j ↦ by linarith [hq j])
    (by simp only [Finset.sum_add_distrib, hpq.1.2.2.2])
  set C : ℝ := ∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1)
  have hratio_eq : ∀ x > 0,
      (∏ j, nielsenBeta (p j) x) / (∏ j, nielsenBeta (q j) x) =
        C * ((∏ j, altHurwitzZeta (p j + 1) x) / (∏ j, altHurwitzZeta (q j + 1) x)) := by
    intro x hx
    have h1 : (∏ j, nielsenBeta (p j) x) =
        (∏ j, Real.Gamma (p j + 1)) * ∏ j, altHurwitzZeta (p j + 1) x := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ nielsenBeta_eq_gamma_mul_altHurwitzZeta (hp j) hx
    have h2 : (∏ j, nielsenBeta (q j) x) =
        (∏ j, Real.Gamma (q j + 1)) * ∏ j, altHurwitzZeta (q j + 1) x := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ nielsenBeta_eq_gamma_mul_altHurwitzZeta (hq j) hx
    rw [h1, h2]; dsimp only [C]; rw [Finset.prod_div_distrib]; ring
  refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · have hq_prod_pos : 0 < ∏ j, nielsenBeta (q j) x :=
      Finset.prod_pos fun j _ ↦ nielsenBeta_pos (hq j) hx
    have hl := hlow x hx; have hu := hup x hx
    rw [mathcalD_def, lambdaTheta_def] at hl hu
    simp only [← nielsenBeta_def] at hl hu
    exact ⟨(lt_div_iff₀ hq_prod_pos).mpr (by linarith),
      (div_lt_iff₀ hq_prod_pos).mpr (by linarith)⟩
  · have h := hl0.const_mul C; rw [mul_one] at h
    exact h.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦
      (hratio_eq x hx).symm)
  · have h := hltop.const_mul C; rw [mul_one] at h
    exact h.congr' (Filter.Eventually.mono (eventually_gt_atTop 0) fun x hx ↦
      (hratio_eq x hx).symm)

/-- Sharpness of the `ϑ = 0` lower bound in Proposition 3:
`x ↦ (∏ j, β_{p j}(x)) - lam * (∏ j, β_{q j}(x))` is completely monotone on `(0, ∞)` if and only
if `lam ≤ ∏ j, Γ(p j + 1) / Γ(q j + 1)`. -/
theorem prop_nielsenBeta_cm_lower_zero_iff {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, -1 < p j) (hq : ∀ j, -1 < q j) (hpq : StrictAntitoneMajorized p q) (lam : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ (∏ j, nielsenBeta (p j) x) - lam * ∏ j, nielsenBeta (q j) x) ↔
      lam ≤ ∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1) := by
  have hmin0 : (0 : ℝ) < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) :=
    lt_add_of_sub_left_lt (by simpa using lt_min (hp _) (hq _))
  refine ⟨fun hcm ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨_, _, hltop⟩ := prop_nielsenBeta_ratio_bounds hn hp hq hpq le_rfl hmin0 le_rfl
    refine ge_of_tendsto hltop ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hq_pos : 0 < ∏ j, nielsenBeta (q j) x :=
      Finset.prod_pos fun j _ ↦ nielsenBeta_pos (hq j) hx
    have hnn := hcm.nonneg hx
    exact (le_div_iff₀ hq_pos).mpr (by linarith)
  · set c : ℝ := ∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1)
    have hc_eq : lambdaTheta p q 0 = c := by
      rw [lambdaTheta_def]; exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
    have hbase := prop_nielsenBeta_cm_lower hn hp hq hpq.1 le_rfl hmin0
    rw [hc_eq] at hbase
    have hq_cm : TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ ∏ j, nielsenBeta (q j) x) :=
      TauCeti.IsCompletelyMonotoneOnIoi.prod fun j _ ↦ nielsenBeta_cm_Ioi (hq j)
    refine (hbase.add (hq_cm.smul (sub_nonneg.mpr hle))).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma antitoneMajorized_sub_one {n : ℕ} {p q : Fin n → ℝ}
    (hpq : AntitoneMajorized p q) :
    AntitoneMajorized (fun j ↦ p j - 1) (fun j ↦ q j - 1) := by
  refine ⟨fun _ _ hij ↦ sub_le_sub_right (hpq.1 hij) 1,
    fun _ _ hij ↦ sub_le_sub_right (hpq.2.1 hij) 1, fun k ↦ ?_, ?_⟩
  · simp only [Finset.sum_sub_distrib]; exact sub_le_sub_right (hpq.2.2.1 k) _
  · simp only [Finset.sum_sub_distrib, hpq.2.2.2]

private lemma strictAntitoneMajorized_sub_one {n : ℕ} {p q : Fin n → ℝ}
    (hpq : StrictAntitoneMajorized p q) :
    StrictAntitoneMajorized (fun j ↦ p j - 1) (fun j ↦ q j - 1) :=
  ⟨antitoneMajorized_sub_one hpq.1, fun h ↦ hpq.2 (funext fun j ↦ by
    have hj := congr_fun h j; linarith)⟩

private lemma prod_nielsenBeta_sub_one {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {x : ℝ} (hx : 0 < x) :
    (∏ j, nielsenBeta (p j - 1) x) =
      (∏ j, Real.Gamma (p j)) * ∏ j, altHurwitzZeta (p j) x := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ nielsenBeta_sub_one_eq_gamma_mul_altHurwitzZeta (hp j) hx

private lemma lambdaTheta_sub_one_eq_div {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (theta : ℝ) :
    lambdaTheta (fun j ↦ p j - 1) (fun j ↦ q j - 1) theta =
      ((∏ j, Real.Gamma (p j)) / (∏ j, Real.Gamma (q j))) *
        (lambdaTheta p q (theta + 1) / lambdaTheta p q 1) := by
  have h1 : lambdaTheta (fun j ↦ p j - 1) (fun j ↦ q j - 1) theta =
      lambdaTheta p q (theta + 1) := by
    rw [lambdaTheta_def, lambdaTheta_def]
    exact Finset.prod_congr rfl fun j _ ↦ by congr 2 <;> ring
  have h2 : lambdaTheta p q 1 = (∏ j, Real.Gamma (p j)) / (∏ j, Real.Gamma (q j)) := by
    rw [lambdaTheta_def, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [sub_add_cancel, sub_add_cancel]
  have hgp : (∏ j, Real.Gamma (p j)) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hp j)).ne'
  have hgq : (∏ j, Real.Gamma (q j)) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hq j)).ne'
  rw [h1, h2]; field_simp [hgp, hgq]

/-- **Proposition 4 (lower complete monotonicity)**: for `n ≥ 2`, `p, q ∈ (0, ∞)^n` with
`AntitoneMajorized p q`, and `0 ≤ theta < min (p_{n-1}) (q_{n-1})`,
`x ↦ (∏ j, ζ*(p j, x)) - (lambdaTheta p q (theta + 1) / lambdaTheta p q 1) * (∏ j, ζ*(q j, x))`
is completely monotone on `(0, ∞)`. -/
theorem prop_altHurwitzZeta_cm_lower {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hpq : AntitoneMajorized p q)
    {theta : ℝ} (htheta0 : 0 ≤ theta)
    (htheta : theta < min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩)) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ (∏ j, altHurwitzZeta (p j) x) -
        (lambdaTheta p q (theta + 1) / lambdaTheta p q 1) * ∏ j, altHurwitzZeta (q j) x) := by
  set Gp : ℝ := ∏ j, Real.Gamma (p j)
  set Gq : ℝ := ∏ j, Real.Gamma (q j)
  have hGp : 0 < Gp := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hp j)
  have hGq : 0 < Gq := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hq j)
  have hmin : theta < 1 + min (p ⟨n - 1, by omega⟩ - 1) (q ⟨n - 1, by omega⟩ - 1) :=
    lt_add_of_sub_left_lt (lt_min (by linarith [(lt_min_iff.mp htheta).1])
      (by linarith [(lt_min_iff.mp htheta).2]))
  refine (cm_Ioi_scale_congr hGp ?_).mpr (prop_nielsenBeta_cm_lower hn
    (fun j ↦ by linarith [hp j]) (fun j ↦ by linarith [hq j])
    (antitoneMajorized_sub_one hpq) htheta0 hmin)
  intro x (hx : 0 < x)
  dsimp only
  rw [prod_nielsenBeta_sub_one hp hx, prod_nielsenBeta_sub_one hq hx,
    lambdaTheta_sub_one_eq_div hp hq theta]
  change Gp * _ - Gp / Gq * _ * (Gq * _) = Gp * _
  field_simp [hGq.ne']

/-- **Proposition 4 (upper complete monotonicity)**: for `n ≥ 2`, `p, q ∈ (0, ∞)^n` with
`AntitoneMajorized p q`, and `theta ≤ thetaZero`,
`x ↦ -((∏ j, ζ*(p j, x)) - (lambdaTheta p q (theta + 1) / lambdaTheta p q 1) * (∏ j, ζ*(q j, x)))`
is completely monotone on `(0, ∞)`. -/
theorem prop_altHurwitzZeta_cm_upper {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hpq : AntitoneMajorized p q)
    {theta : ℝ} (htheta : theta ≤ thetaZero) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ -((∏ j, altHurwitzZeta (p j) x) -
        (lambdaTheta p q (theta + 1) / lambdaTheta p q 1) * ∏ j, altHurwitzZeta (q j) x)) := by
  set Gp : ℝ := ∏ j, Real.Gamma (p j)
  set Gq : ℝ := ∏ j, Real.Gamma (q j)
  have hGp : 0 < Gp := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hp j)
  have hGq : 0 < Gq := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hq j)
  refine (cm_Ioi_scale_congr hGp ?_).mpr (prop_nielsenBeta_cm_upper hn
    (fun j ↦ by linarith [hp j]) (fun j ↦ by linarith [hq j])
    (antitoneMajorized_sub_one hpq) htheta)
  intro x (hx : 0 < x)
  dsimp only
  rw [prod_nielsenBeta_sub_one hp hx, prod_nielsenBeta_sub_one hq hx,
    lambdaTheta_sub_one_eq_div hp hq theta]
  change -(Gp * _ - Gp / Gq * _ * (Gq * _)) = Gp * _
  field_simp [hGq.ne']

/-- **Proposition 4 (double inequality and boundary limits)**: for `n ≥ 2`, `p, q ∈ (0, ∞)^n` with
`StrictAntitoneMajorized p q`, `0 ≤ vartheta < min (p_{n-1}) (q_{n-1})`, and `theta ≤ thetaZero`,
the strict Gamma-ratio bounds hold for all `x > 0` and the ratio tends to `1` as `x → 0⁺` and as
`x → ∞`. -/
theorem prop_altHurwitzZeta_ratio_bounds {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hpq : StrictAntitoneMajorized p q)
    {vartheta theta : ℝ} (hvt0 : 0 ≤ vartheta)
    (hvt : vartheta < min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩))
    (hth : theta ≤ thetaZero) :
    (∀ x > 0,
      (∏ j, (Real.Gamma (p j - vartheta) * Real.Gamma (q j)) /
        (Real.Gamma (q j - vartheta) * Real.Gamma (p j))) <
        (∏ j, altHurwitzZeta (p j) x) / (∏ j, altHurwitzZeta (q j) x) ∧
      (∏ j, altHurwitzZeta (p j) x) / (∏ j, altHurwitzZeta (q j) x) <
        ∏ j, (Real.Gamma (p j - theta) * Real.Gamma (q j)) /
          (Real.Gamma (q j - theta) * Real.Gamma (p j))) ∧
    Filter.Tendsto
      (fun x ↦ (∏ j, altHurwitzZeta (p j) x) / (∏ j, altHurwitzZeta (q j) x))
      (𝓝[>] 0) (𝓝 1) ∧
    Filter.Tendsto
      (fun x ↦ (∏ j, altHurwitzZeta (p j) x) / (∏ j, altHurwitzZeta (q j) x))
      Filter.atTop (𝓝 1) := by
  have hvt' : vartheta < 1 + min (p ⟨n - 1, by omega⟩ - 1) (q ⟨n - 1, by omega⟩ - 1) :=
    lt_add_of_sub_left_lt (lt_min (by linarith [(lt_min_iff.mp hvt).1])
      (by linarith [(lt_min_iff.mp hvt).2]))
  obtain ⟨hb, _⟩ := prop_nielsenBeta_ratio_bounds hn (fun j ↦ by linarith [hp j])
    (fun j ↦ by linarith [hq j]) (strictAntitoneMajorized_sub_one hpq) hvt0 hvt' hth
  obtain ⟨hl0, hltop⟩ := tendsto_prod_altHurwitzZeta_div hp hq hpq.1.2.2.2
  refine ⟨fun x hx ↦ ?_, hl0, hltop⟩
  obtain ⟨h1, h2⟩ := hb x hx
  set Gp : ℝ := ∏ j, Real.Gamma (p j)
  set Gq : ℝ := ∏ j, Real.Gamma (q j)
  have hGp : 0 < Gp := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hp j)
  have hGq : 0 < Gq := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hq j)
  have hGdiv : 0 < Gp / Gq := div_pos hGp hGq
  have hrat : (∏ j, nielsenBeta (p j - 1) x) / (∏ j, nielsenBeta (q j - 1) x) =
      (Gp / Gq) * ((∏ j, altHurwitzZeta (p j) x) / (∏ j, altHurwitzZeta (q j) x)) := by
    rw [prod_nielsenBeta_sub_one hp hx, prod_nielsenBeta_sub_one hq hx]
    dsimp only [Gp, Gq]; ring
  have hprod_gamma : ∀ r : ℝ,
      (∏ j, Real.Gamma (p j - 1 - r + 1) / Real.Gamma (q j - 1 - r + 1)) =
        (Gp / Gq) * ∏ j, (Real.Gamma (p j - r) * Real.Gamma (q j)) /
          (Real.Gamma (q j - r) * Real.Gamma (p j)) := fun r ↦ by
    dsimp only [Gp, Gq]
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hgpj : Real.Gamma (p j) ≠ 0 := (Real.Gamma_pos_of_pos (hp j)).ne'
    have hgqj : Real.Gamma (q j) ≠ 0 := (Real.Gamma_pos_of_pos (hq j)).ne'
    rw [show p j - 1 - r + 1 = p j - r by ring, show q j - 1 - r + 1 = q j - r by ring]
    field_simp [hgpj, hgqj]
  rw [hrat, hprod_gamma vartheta] at h1
  rw [hrat, hprod_gamma theta] at h2
  exact ⟨lt_of_mul_lt_mul_left h1 hGdiv.le, lt_of_mul_lt_mul_left h2 hGdiv.le⟩

/-- Sharpness of the `ϑ = 0` lower bound in Proposition 4:
`x ↦ (∏ j, ζ*(p j, x)) - lam * (∏ j, ζ*(q j, x))` is completely monotone on `(0, ∞)` if and only
if `lam ≤ 1`. -/
theorem prop_altHurwitzZeta_cm_lower_zero_iff {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hpq : StrictAntitoneMajorized p q) (lam : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ (∏ j, altHurwitzZeta (p j) x) - lam * ∏ j, altHurwitzZeta (q j) x) ↔
      lam ≤ 1 := by
  set Gp : ℝ := ∏ j, Real.Gamma (p j)
  set Gq : ℝ := ∏ j, Real.Gamma (q j)
  have hGp : 0 < Gp := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hp j)
  have hGq : 0 < Gq := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hq j)
  have hGdiv : 0 < Gp / Gq := div_pos hGp hGq
  have hiff := cm_Ioi_scale_congr hGp
    (f := fun x ↦ (∏ j, nielsenBeta (p j - 1) x) -
      (lam * (Gp / Gq)) * ∏ j, nielsenBeta (q j - 1) x)
    (g := fun x ↦ (∏ j, altHurwitzZeta (p j) x) - lam * ∏ j, altHurwitzZeta (q j) x)
    fun x (hx : 0 < x) ↦ by
      dsimp only
      rw [prod_nielsenBeta_sub_one hp hx, prod_nielsenBeta_sub_one hq hx]
      change Gp * _ - lam * (Gp / Gq) * (Gq * _) = Gp * _
      field_simp [hGq.ne']
  have hc_eq : (∏ j, Real.Gamma (p j - 1 + 1) / Real.Gamma (q j - 1 + 1)) = Gp / Gq := by
    dsimp only [Gp, Gq]; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [sub_add_cancel, sub_add_cancel]
  rw [hiff, prop_nielsenBeta_cm_lower_zero_iff hn (fun j ↦ by linarith [hp j])
    (fun j ↦ by linarith [hq j]) (strictAntitoneMajorized_sub_one hpq), hc_eq]
  exact ⟨fun h ↦ le_of_mul_le_mul_right (by simpa using h) hGdiv,
    fun h ↦ by simpa using mul_le_mul_of_nonneg_right h hGdiv.le⟩

private lemma altHurwitzZeta_turan_bounds_of_lt {x p q : ℝ} (hx : 0 < x) (hp : 0 < p)
    (hq : 0 < q) (hqp : q < p) :
    1 < altHurwitzZeta ((p + q) / 2) x ^ 2 / (altHurwitzZeta p x * altHurwitzZeta q x) ∧
      altHurwitzZeta ((p + q) / 2) x ^ 2 / (altHurwitzZeta p x * altHurwitzZeta q x) <
        (Real.Gamma ((p + q) / 2 - thetaZero) ^ 2 * Real.Gamma p * Real.Gamma q) /
          (Real.Gamma ((p + q) / 2) ^ 2 * Real.Gamma (p - thetaZero) *
            Real.Gamma (q - thetaZero)) := by
  let u : Fin 2 → ℝ := ![(p + q) / 2, (p + q) / 2]
  let v : Fin 2 → ℝ := ![p, q]
  have hu_pos : ∀ j : Fin 2, 0 < u j := fun j ↦ by fin_cases j <;> simp [u] <;> linarith
  have hv_pos : ∀ j : Fin 2, 0 < v j := fun j ↦ by fin_cases j <;> simp [v, hp, hq]
  have huv_maj : AntitoneMajorized u v := antitoneMajorized_fin2_iff.mpr (by
    simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, le_rfl, by linarith, by ring⟩)
  have huv_ne : u ≠ v := fun h ↦ by
    have h0 := congr_fun h 0; simp only [u, v, Matrix.cons_val_zero] at h0; linarith
  obtain ⟨h1, h2⟩ := (prop_altHurwitzZeta_ratio_bounds le_rfl hu_pos hv_pos ⟨huv_maj, huv_ne⟩
    le_rfl (lt_min (hu_pos _) (hv_pos _)) le_rfl).1 x hx
  simp only [u, v, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h1 h2
  have hgp_ne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hgq_ne : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hgm_ne : Real.Gamma ((p + q) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgpt_ne : Real.Gamma (p - thetaZero) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [neg_half_lt_thetaZero_and_lt_zero.2])).ne'
  have hgqt_ne : Real.Gamma (q - thetaZero) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [neg_half_lt_thetaZero_and_lt_zero.2])).ne'
  have hl_eq :
      (Real.Gamma ((p + q) / 2) * Real.Gamma p / (Real.Gamma p * Real.Gamma ((p + q) / 2))) *
        (Real.Gamma ((p + q) / 2) * Real.Gamma q / (Real.Gamma q * Real.Gamma ((p + q) / 2))) =
        1 := by field_simp [hgp_ne, hgq_ne, hgm_ne]
  have hu_eq :
      (Real.Gamma ((p + q) / 2 - thetaZero) * Real.Gamma p /
        (Real.Gamma (p - thetaZero) * Real.Gamma ((p + q) / 2))) *
        (Real.Gamma ((p + q) / 2 - thetaZero) * Real.Gamma q /
          (Real.Gamma (q - thetaZero) * Real.Gamma ((p + q) / 2))) =
        (Real.Gamma ((p + q) / 2 - thetaZero) ^ 2 * Real.Gamma p * Real.Gamma q) /
          (Real.Gamma ((p + q) / 2) ^ 2 * Real.Gamma (p - thetaZero) *
            Real.Gamma (q - thetaZero)) := by field_simp [hgm_ne, hgpt_ne, hgqt_ne]
  have hz_eq :
      (altHurwitzZeta ((p + q) / 2) x * altHurwitzZeta ((p + q) / 2) x) /
        (altHurwitzZeta p x * altHurwitzZeta q x) =
        altHurwitzZeta ((p + q) / 2) x ^ 2 / (altHurwitzZeta p x * altHurwitzZeta q x) := by ring
  rw [hl_eq, hz_eq] at h1; rw [hu_eq, hz_eq] at h2
  exact ⟨h1, h2⟩

/-- Turán-type double inequality for `altHurwitzZeta`: for `x > 0`
and distinct `p, q > 0`,
`1 < ζ*((p + q) / 2, x) ^ 2 / (ζ*(p, x) * ζ*(q, x)) < ...`. -/
theorem altHurwitzZeta_turan_bounds {x p q : ℝ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) :
    1 < altHurwitzZeta ((p + q) / 2) x ^ 2 / (altHurwitzZeta p x * altHurwitzZeta q x) ∧
      altHurwitzZeta ((p + q) / 2) x ^ 2 / (altHurwitzZeta p x * altHurwitzZeta q x) <
        (Real.Gamma ((p + q) / 2 - thetaZero) ^ 2 * Real.Gamma p * Real.Gamma q) /
          (Real.Gamma ((p + q) / 2) ^ 2 * Real.Gamma (p - thetaZero) *
            Real.Gamma (q - thetaZero)) := by
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · obtain ⟨h1, h2⟩ := altHurwitzZeta_turan_bounds_of_lt hx hq hp hlt
    rw [add_comm q p, mul_comm (altHurwitzZeta q x) (altHurwitzZeta p x)] at h1 h2
    exact ⟨h1, h2.trans_eq (by ring)⟩
  · exact altHurwitzZeta_turan_bounds_of_lt hx hp hq hgt

private lemma continuousOn_altHurwitzPair (x : ℝ) (hx : 0 < x) (m : ℕ) (s : Set ℝ) :
    ContinuousOn (fun p : ℝ ↦ altHurwitzPair p x m) s := by
  dsimp only [altHurwitzPair]
  refine (continuousOn_const.div
    (Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl (by positivity)).continuousOn
    fun p _ ↦ (Real.rpow_pos_of_pos (by positivity) p).ne').sub
    (continuousOn_const.div
      (Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl (by positivity)).continuousOn
      fun p _ ↦ (Real.rpow_pos_of_pos (by positivity) p).ne')

private lemma continuousOn_altHurwitzZeta_Ioi {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun p : ℝ ↦ altHurwitzZeta p x) (Set.Ioi 0) := by
  intro p₀ (hp₀ : 0 < p₀)
  let a : ℝ := p₀ / 2
  let b : ℝ := p₀ + 1
  have ha0 : 0 < a := half_pos hp₀
  have hu_sum : Summable (fun m : ℕ ↦ b / ((m + 1 : ℕ) : ℝ) ^ (a + 1)) :=
    (((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < a + 1))).mul_left b).congr
      fun _ ↦ by ring
  have hf_bound : ∀ m : ℕ, ∀ p ∈ Set.Icc a b,
      ‖altHurwitzPair p x (m + 1)‖ ≤ b / ((m + 1 : ℕ) : ℝ) ^ (a + 1) := by
    intro m p ⟨hpa, hpb'⟩
    have hp_pos : 0 < p := ha0.trans_le hpa
    rw [Real.norm_of_nonneg (altHurwitzPair_pos hp_pos hx (m + 1)).le]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    calc altHurwitzPair p x (m + 1)
        ≤ p / (2 * ((m + 1 : ℕ) : ℝ) + x) ^ (p + 1) := altHurwitzPair_le hp_pos hx (m + 1)
      _ ≤ b / ((m + 1 : ℕ) : ℝ) ^ (a + 1) :=
          div_le_div₀ (by linarith) hpb' (Real.rpow_pos_of_pos (by positivity) _)
            ((Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)).trans
              (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)))
  have hcont_Icc : ContinuousOn (fun p : ℝ ↦ altHurwitzZeta p x) (Set.Icc a b) := by
    refine ((continuousOn_altHurwitzPair x hx 0 _).add
      (continuousOn_tsum (fun m ↦ continuousOn_altHurwitzPair x hx (m + 1) _)
        hu_sum hf_bound)).congr fun p hp ↦ ?_
    have hp_pos : 0 < p := ha0.trans_le hp.1
    rw [altHurwitzZeta_eq_tsum_paired hp_pos hx]
    exact (summable_altHurwitzPair hp_pos hx).tsum_eq_zero_add
  exact (hcont_Icc.continuousAt
    (Icc_mem_nhds (half_lt_self hp₀) (lt_add_one p₀))).continuousWithinAt

private lemma continuousOn_gamma_Ioi_pos : ContinuousOn Real.Gamma (Set.Ioi 0) :=
  fun _ (hp : 0 < _) ↦
    (Real.differentiableAt_Gamma fun m ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt

/-- Strict log-concavity of `p ↦ ζ*(p, x)` on `(0, ∞)` for fixed `x > 0`. -/
theorem strictLogConcaveOnSet_altHurwitzZeta {x : ℝ} (hx : 0 < x) :
    StrictLogConcaveOnSet (Set.Ioi 0) (fun p ↦ altHurwitzZeta p x) := by
  refine strictLogConcaveOnSet_of_midpoint (convex_Ioi 0)
    (fun p hp ↦ altHurwitzZeta_pos hp hx) (continuousOn_altHurwitzZeta_Ioi hx)
    fun p hp q hq hpq ↦ ?_
  have h1 := (altHurwitzZeta_turan_bounds hx hp hq hpq).1
  rwa [one_lt_div (mul_pos (altHurwitzZeta_pos hp hx) (altHurwitzZeta_pos hq hx))] at h1

/-- Strict log-convexity of `p ↦ (Γ(p) / Γ(p - thetaZero)) * ζ*(p, x)` on `(0, ∞)` for fixed
`x > 0`. -/
theorem strictLogConvexOnSet_gamma_div_gamma_mul_altHurwitzZeta {x : ℝ} (hx : 0 < x) :
    StrictLogConvexOnSet (Set.Ioi 0)
      (fun p ↦ Real.Gamma p / Real.Gamma (p - thetaZero) * altHurwitzZeta p x) := by
  have hth0_neg : thetaZero < 0 := neg_half_lt_thetaZero_and_lt_zero.2
  have hcont_shift : ContinuousOn (fun p : ℝ ↦ Real.Gamma (p - thetaZero)) (Set.Ioi 0) :=
    continuousOn_gamma_Ioi_pos.comp (continuousOn_id.sub continuousOn_const)
      fun p (hp : 0 < p) ↦ show 0 < p - thetaZero by linarith
  refine strictLogConvexOnSet_of_midpoint (convex_Ioi 0)
    (fun p (hp : 0 < p) ↦ mul_pos
      (div_pos (Real.Gamma_pos_of_pos hp) (Real.Gamma_pos_of_pos (by linarith)))
      (altHurwitzZeta_pos hp hx))
    ((continuousOn_gamma_Ioi_pos.div hcont_shift fun p (hp : 0 < p) ↦
      (Real.Gamma_pos_of_pos (by linarith)).ne').mul (continuousOn_altHurwitzZeta_Ioi hx))
    fun p (hp : 0 < p) q (hq : 0 < q) hpq ↦ ?_
  have h2 := (altHurwitzZeta_turan_bounds hx hp hq hpq).2
  have hz_pos : 0 < altHurwitzZeta p x * altHurwitzZeta q x :=
    mul_pos (altHurwitzZeta_pos hp hx) (altHurwitzZeta_pos hq hx)
  have hg_den_pos : 0 < Real.Gamma ((p + q) / 2) ^ 2 * Real.Gamma (p - thetaZero) *
      Real.Gamma (q - thetaZero) :=
    mul_pos (mul_pos (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))
  have hgm_pos : 0 < Real.Gamma ((p + q) / 2 - thetaZero) ^ 2 :=
    sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith))
  have hg_sub_pos : 0 < Real.Gamma (p - thetaZero) * Real.Gamma (q - thetaZero) :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  rw [div_lt_div_iff₀ hz_pos hg_den_pos] at h2
  rw [show (Real.Gamma ((p + q) / 2) / Real.Gamma ((p + q) / 2 - thetaZero) *
        altHurwitzZeta ((p + q) / 2) x) ^ 2 =
      (Real.Gamma ((p + q) / 2) ^ 2 * altHurwitzZeta ((p + q) / 2) x ^ 2) /
        Real.Gamma ((p + q) / 2 - thetaZero) ^ 2 by ring,
    show (Real.Gamma p / Real.Gamma (p - thetaZero) * altHurwitzZeta p x) *
        (Real.Gamma q / Real.Gamma (q - thetaZero) * altHurwitzZeta q x) =
      (Real.Gamma p * Real.Gamma q * (altHurwitzZeta p x * altHurwitzZeta q x)) /
        (Real.Gamma (p - thetaZero) * Real.Gamma (q - thetaZero)) by ring,
    div_lt_div_iff₀ hgm_pos hg_sub_pos]
  linarith

/-- **Corollary 4 (`\label{C-P2}`, log-concave part)**: for fixed `x > 0`, `p ↦ ζ*(p, x)` is
strictly log-concave on `(1, ∞)`. -/
theorem strictLogConcaveOnSet_altHurwitzZeta_Ioi_one {x : ℝ} (hx : 0 < x) :
    StrictLogConcaveOnSet (Set.Ioi 1) (fun p ↦ altHurwitzZeta p x) :=
  (strictLogConcaveOnSet_altHurwitzZeta hx).mono (Set.Ioi_subset_Ioi zero_le_one) (convex_Ioi 1)

/-- **Corollary 4 (`\label{C-P2}`, log-convex part)**: for fixed `x > 0`,
`p ↦ (Γ(p) / Γ(p - thetaZero)) * ζ*(p, x)` is strictly log-convex on `(1, ∞)`. -/
theorem strictLogConvexOnSet_gamma_div_gamma_mul_altHurwitzZeta_Ioi_one {x : ℝ} (hx : 0 < x) :
    StrictLogConvexOnSet (Set.Ioi 1)
      (fun p ↦ Real.Gamma p / Real.Gamma (p - thetaZero) * altHurwitzZeta p x) :=
  (strictLogConvexOnSet_gamma_div_gamma_mul_altHurwitzZeta hx).mono
    (Set.Ioi_subset_Ioi zero_le_one) (convex_Ioi 1)

end Papers.arxiv_2507_10954
