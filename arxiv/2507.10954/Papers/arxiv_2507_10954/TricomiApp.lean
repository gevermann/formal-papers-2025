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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerU
public import Papers.arxiv_2507_10954.ExtensionTheorem
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Application to the Tricomi Function

This module formalizes Section 4.3 of Zhen-Hang Yang, *Extension of a complete monotonicity
theorem with applications* (`arXiv:2507.10954v1`), applying the majorized Laplace-moment
extension theorem to Tricomi's confluent hypergeometric function of the second kind `U(a, b, x)`
(canonically `Real.kummerU` from
`PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerU`, specializing `Complex.kummerU`
from `PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics`):

1. **Real Tricomi bridge and Laplace moments**: `tricomiU` (`abbrev` for `Real.kummerU`),
   `kummerU_ofReal_eq_tricomiU`, `tricomiMoment`, integrability on `(0, ∞)` for `p > -a`,
   the shifted identity `tricomiMoment_eq_gamma_div_gamma_mul_tricomiU`, complete monotonicity
   `tricomiU_cm_Ioi`, iterated derivative formula `neg_one_pow_iteratedDeriv_tricomiU`, and
   majorization operators `mathcalU` and `tricomiLambdaStar`.
2. **Kernel logarithmic concavity and convexity**: strict log-concavity and strict log-convexity
   of `t ↦ t ^ (2 - b) * f(t)` and `t ↦ t ^ (1 - a) * f(t)` on `(0, ∞)` according to the sign
   of `a - b + 1`.
3. **Complete monotonicity and sharp product-ratio bounds**: both sign regimes (`a - b + 1 > 0`
   and `a - b + 1 < 0`) for the `x → ∞` ratio bound `1` on the full domain `(-a, ∞)^n` and for
   the `x → 0^+` Gamma-ratio bound `tricomiLambdaStar` on the sharp domain
   `(max (-a) (1 - b), ∞)^n` (which equals `(-a, ∞)^n` when `a - b + 1 < 0`), together with
   explicit asymptotic sharpness limits as `x → ∞` and `x → 0^+`.
4. **Parameter log-convexity and log-concavity**: strict log-convexity and strict log-concavity
   of `p ↦ tricomiU (a + p) (b + p) x` on `(-a, ∞)` and of
   `p ↦ (Γ(a + p) / Γ(b + p - 1)) * tricomiU (a + p) (b + p) x` on `(max (-a) (1 - b), ∞)`.
5. **Counterexamples on `(-a, ∞)` when `a - b + 1 > 0`**: `not_prop_tricomi_part1_on_Ioi_neg_a`
   and `not_cor_tricomi_part1_on_Ioi_neg_a`.

## Main declarations

* `Papers.arxiv_2507_10954.tricomiU`, `Papers.arxiv_2507_10954.kummerU_ofReal_eq_tricomiU`,
  `Papers.arxiv_2507_10954.tricomiMoment`,
  `Papers.arxiv_2507_10954.tricomiMoment_eq_gamma_div_gamma_mul_tricomiU`,
  `Papers.arxiv_2507_10954.neg_one_pow_iteratedDeriv_tricomiU`,
  `Papers.arxiv_2507_10954.mathcalU`, `Papers.arxiv_2507_10954.tricomiLambdaStar`
* `Papers.arxiv_2507_10954.prop_tricomi_part2_pos`,
  `Papers.arxiv_2507_10954.prop_tricomi_part2_neg`,
  `Papers.arxiv_2507_10954.prop_tricomi_part1_pos`,
  `Papers.arxiv_2507_10954.prop_tricomi_part1_neg`
* `Papers.arxiv_2507_10954.strictLogConvexOnSet_tricomiU`,
  `Papers.arxiv_2507_10954.strictLogConcaveOnSet_tricomiU`,
  `Papers.arxiv_2507_10954.strictLogConcaveOnSet_gamma_div_gamma_mul_tricomiU`,
  `Papers.arxiv_2507_10954.strictLogConvexOnSet_gamma_div_gamma_mul_tricomiU`
* `Papers.arxiv_2507_10954.not_prop_tricomi_part1_on_Ioi_neg_a`,
  `Papers.arxiv_2507_10954.not_cor_tricomi_part1_on_Ioi_neg_a`

## Source correspondence

Read against `An_extension_of_the_complete_monotonicity_theorem.tex`
(`arXiv:2507.10954v1`):

* Section 4.3, Eqs. `(\ref{Up})`, `(\ref{Un})`, and `(\ref{Ur})` (lines 1180–1215):
  `tricomiU`, `tricomiMoment`, `tricomiMoment_eq_gamma_div_gamma_mul_tricomiU`,
  `neg_one_pow_iteratedDeriv_tricomiU`, `mathcalU`, `tricomiLambdaStar`.
* Section 4.3, Proposition `\label{P-U-cm}`, Eqs. `(\ref{PUpi/Uqi><lk*})` and
  `(\ref{PUpi/Uqi<>1})` (lines 1209–1247): `prop_tricomi_part1_pos`, `prop_tricomi_part1_neg`,
  `prop_tricomi_part2_pos`, `prop_tricomi_part2_neg`, `tendsto_prod_tricomiU_div_atTop`,
  `tendsto_prod_tricomiU_div_nhdsGT`.
* Section 4.3, Corollary (lines 1256–1269): `strictLogConcaveOnSet_gamma_div_gamma_mul_tricomiU`,
  `strictLogConvexOnSet_gamma_div_gamma_mul_tricomiU`, `strictLogConvexOnSet_tricomiU`,
  `strictLogConcaveOnSet_tricomiU`.

## Formalization notes

In `arXiv:2507.10954v1` Section 4.3, Proposition 5(i) (lines 1216–1236) and Corollary 6(i)
(lines 1259–1264) state the parameter domain `(-a, ∞)` under `a > 0`, `b > 1`, and
`a - b + 1 > 0`. When `a - b + 1 > 0`, `-a < 1 - b`, so `b + p - 1 ≤ 0` on the nonempty
subinterval `(-a, 1 - b] ⊂ (-a, ∞)`, violating `theta = 2 - b < 1 + min (p_n, q_n)` and causing
`Γ(b + p - 1)` to change sign or hit poles:

* At `a = 3`, `b = 2` (`a - b + 1 = 2 > 0`), `p = ![-3/2, -3/2]`, `q = ![-1/2, -5/2] ∈ (-3, ∞)^2`,
  `tricomiLambdaStar 3 2 p q = 9 > 1 > ∏ j, U(3 + p j, 2 + p j, 1) / U(3 + q j, 2 + q j, 1)`
  (`not_prop_tricomi_part1_on_Ioi_neg_a`).
* At `a = 3`, `b = 2`, `x = 1`, `p = -3/2 ∈ (-3, ∞)`,
  `(Γ(3 + p) / Γ(2 + p - 1)) * U(3 + p, 2 + p, 1) < 0` (`not_cor_tricomi_part1_on_Ioi_neg_a`).

Both claims hold verbatim on `(max (-a) (1 - b), ∞)` (which equals `(-a, ∞)` when
`a - b + 1 < 0`). See `Papers/arxiv_2507_10954/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2507_10954

open MeasureTheory Set Filter
open scoped Topology

/-! ### Section 1: Real Tricomi function and Laplace moments -/

/-- Real-valued Tricomi confluent hypergeometric function `U(a, b, x)`, reusing the canonical
`Real.kummerU` from `PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerU`. -/
noncomputable abbrev tricomiU (a b x : ℝ) : ℝ :=
  Real.kummerU a b x

/-- Unfolding lemma for `tricomiU` in terms of `Complex.kummerU`. -/
theorem tricomiU_def (a b x : ℝ) :
    tricomiU a b x = (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re :=
  Real.kummerU_def a b x

/-- Evaluation of `tricomiU` as the real part of `Complex.kummerU`. -/
theorem tricomiU_apply (a b x : ℝ) :
    (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re = tricomiU a b x :=
  (Real.kummerU_def a b x).symm

/-- For real parameters `a, b, x`, `Complex.kummerU` coincides with `(tricomiU a b x : ℂ)`. -/
theorem kummerU_ofReal_eq_tricomiU (a b x : ℝ) :
    Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ) = (tricomiU a b x : ℂ) :=
  Real.complex_kummerU_ofReal a b x

/-- Strict positivity of `tricomiU a b x` for `a > 0` and `x > 0`. -/
theorem tricomiU_pos {a : ℝ} (ha : 0 < a) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < tricomiU a b x :=
  Real.kummerU_pos ha b hx

/-- Power-weighted Laplace moment of the Tricomi kernel
`f(t) = (Γ a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)`. -/
noncomputable def tricomiMoment (a b p x : ℝ) : ℝ :=
  laplaceMoment (fun t ↦ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) p x

/-- Unfolding lemma for `tricomiMoment`. -/
theorem tricomiMoment_def (a b p x : ℝ) :
    tricomiMoment a b p x =
      laplaceMoment (fun t ↦ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) p x := by
  rw [tricomiMoment]

private lemma one_add_rpow_le_two_pow_mul_one_add_pow (c : ℝ) {t : ℝ} (ht : 0 < t) :
    (1 + t) ^ c ≤ (2 : ℝ) ^ Nat.ceil (max c 0) * (1 + t ^ Nat.ceil (max c 0)) := by
  set m : ℕ := Nat.ceil (max c 0)
  have hc_le : c ≤ (m : ℝ) := (le_max_left c 0).trans (Nat.le_ceil _)
  have h1t : (1 + t) ^ c ≤ (1 + t) ^ m :=
    (Real.rpow_natCast (1 + t) m) ▸ Real.rpow_le_rpow_of_exponent_le (by linarith) hc_le
  refine h1t.trans ?_
  rcases le_or_gt t 1 with ht1 | ht1
  · calc (1 + t) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ (2 : ℝ) ^ m * (1 + t ^ m) := by
        nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) m, pow_nonneg ht.le m]
  · calc (1 + t) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = (2 : ℝ) ^ m * t ^ m := mul_pow 2 t m
      _ ≤ (2 : ℝ) ^ m * (1 + t ^ m) := by gcongr; linarith

private lemma integrableOn_rpow_one_add_rpow_exp {q c x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ (q - 1) * (1 + t) ^ c * Real.exp (-(x * t))) (Ioi 0) := by
  set m : ℕ := Nat.ceil (max c 0)
  have h1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hq hx
  have h2 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := q + m) (by positivity) hx
  have hdom := (h1.add h2).const_mul ((2 : ℝ) ^ m)
  have hcont : ContinuousOn
      (fun t : ℝ ↦ t ^ (q - 1) * (1 + t) ^ c * Real.exp (-(x * t))) (Ioi 0) :=
    ((ContinuousOn.rpow_const continuousOn_id fun _ (ht : 0 < _) ↦ Or.inl ht.ne').mul
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun _ (ht : 0 < _) ↦
        Or.inl (by dsimp; linarith))).mul (by fun_prop)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hnn : 0 ≤ t ^ (q - 1) * (1 + t) ^ c * Real.exp (-(x * t)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (by linarith) _))
      (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have htm : t ^ (q - 1) * t ^ m = t ^ (q + m - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]; congr 1; ring
  calc t ^ (q - 1) * (1 + t) ^ c * Real.exp (-(x * t))
      ≤ t ^ (q - 1) * ((2 : ℝ) ^ m * (1 + t ^ m)) * Real.exp (-(x * t)) := by
        gcongr; exact one_add_rpow_le_two_pow_mul_one_add_pow c ht
    _ = (2 : ℝ) ^ m * (t ^ (q - 1) * Real.exp (-(x * t)) +
          (t ^ (q - 1) * t ^ m) * Real.exp (-(x * t))) := by ring
    _ = (2 : ℝ) ^ m * (t ^ (q - 1) * Real.exp (-(x * t)) +
          t ^ (q + m - 1) * Real.exp (-(x * t))) := by rw [htm]

/-- Integrability of the `p`-th Tricomi Laplace-moment integrand on `(0, ∞)` whenever `p > -a`
and `x > 0`. -/
theorem integrableOn_tricomiMoment {a p : ℝ} (hap : -a < p) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun t : ℝ ↦
        t ^ p * ((Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) * Real.exp (-(x * t)))
      (Ioi 0) := by
  have hbase : IntegrableOn
      (fun t : ℝ ↦
        (Real.Gamma a)⁻¹ * (t ^ (a + p - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t))))
      (Ioi 0) :=
    (integrableOn_rpow_one_add_rpow_exp (q := a + p) (c := b - a - 1) (by linarith) hx).const_mul
      (Real.Gamma a)⁻¹
  refine hbase.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  have htp : t ^ p * t ^ (a - 1) = t ^ (a + p - 1) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  calc (Real.Gamma a)⁻¹ * (t ^ (a + p - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t)))
      = (Real.Gamma a)⁻¹ * (t ^ p * t ^ (a - 1)) * (1 + t) ^ (b - a - 1) *
          Real.exp (-(x * t)) := by rw [htp]; ring
    _ = t ^ p * ((Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) *
          Real.exp (-(x * t)) := by ring

private lemma tricomiU_eq_inv_gamma_mul_integral (a b x : ℝ) :
    tricomiU a b x =
      (Real.Gamma a)⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t)) := by
  have hint_eq : ∀ t ∈ Ioi (0 : ℝ),
      Complex.exp (-(x : ℂ) * t) * (t : ℂ) ^ ((a : ℂ) - 1) *
        (1 + (t : ℂ)) ^ ((b : ℂ) - a - 1) =
      ((t ^ (a - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t)) : ℝ) : ℂ) := by
    intro t (ht : 0 < t)
    have h1 : Complex.exp (-(x : ℂ) * t) = ((Real.exp (-(x * t)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have h2 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.le]; push_cast; rfl
    have h3 : (1 + (t : ℂ)) ^ ((b : ℂ) - a - 1) = (((1 + t) ^ (b - a - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by linarith : 0 ≤ 1 + t)]; push_cast; rfl
    rw [h1, h2, h3]; push_cast; ring
  have hofReal :
      ∫ t in Ioi (0 : ℝ),
        ((t ^ (a - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t)) : ℝ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ),
        t ^ (a - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t)) : ℝ) : ℂ) :=
    integral_ofReal
  rw [tricomiU_def, Complex.kummerU_def, Complex.Gamma_ofReal, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, setIntegral_congr_fun measurableSet_Ioi hint_eq, hofReal,
    Complex.ofReal_re]

/-- At `p = 0`, `tricomiMoment a b 0 x` coincides with `tricomiU a b x`. -/
@[simp]
theorem tricomiMoment_zero (a b x : ℝ) :
    tricomiMoment a b 0 x = tricomiU a b x := by
  rw [tricomiMoment_def, laplaceMoment_def, tricomiU_eq_inv_gamma_mul_integral,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Real.rpow_zero, one_mul]
  ring

/-- Exact shifted representation of the `p`-th Tricomi Laplace moment for `p > -a`:
`tricomiMoment a b p x = (Γ(a + p) / Γ a) * tricomiU (a + p) (b + p) x`. -/
theorem tricomiMoment_eq_gamma_div_gamma_mul_tricomiU {a p : ℝ} (hap : -a < p) (b x : ℝ) :
    tricomiMoment a b p x =
      (Real.Gamma (a + p) / Real.Gamma a) * tricomiU (a + p) (b + p) x := by
  have hgap : Real.Gamma (a + p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [tricomiMoment_def, laplaceMoment_def, tricomiU_eq_inv_gamma_mul_integral]
  have hcongr :
      ∫ t in Ioi (0 : ℝ),
        t ^ p * ((Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) * Real.exp (-(x * t)) =
      (Real.Gamma a)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          t ^ (a + p - 1) * (1 + t) ^ (b + p - (a + p) - 1) * Real.exp (-(x * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have htp : t ^ p * t ^ (a - 1) = t ^ (a + p - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hsub : b + p - (a + p) - 1 = b - a - 1 := by ring
    rw [hsub]
    calc t ^ p * ((Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) * Real.exp (-(x * t))
        = (Real.Gamma a)⁻¹ * ((t ^ p * t ^ (a - 1)) * (1 + t) ^ (b - a - 1) *
            Real.exp (-(x * t))) := by ring
      _ = (Real.Gamma a)⁻¹ * (t ^ (a + p - 1) * (1 + t) ^ (b - a - 1) *
            Real.exp (-(x * t))) := by rw [htp]
  rw [hcongr]
  set I : ℝ := ∫ t in Ioi (0 : ℝ),
    t ^ (a + p - 1) * (1 + t) ^ (b + p - (a + p) - 1) * Real.exp (-(x * t))
  field_simp [hgap]

/-- Complete monotonicity of `x ↦ tricomiU a b x` on `(0, ∞)` for `a > 0` and `b : ℝ`. -/
theorem tricomiU_cm_Ioi {a : ℝ} (ha : 0 < a) (b : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi (tricomiU a b) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1))
      (volume.restrict (Ioi 0)) := by
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    exact ((continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun _ (ht : 0 < _) ↦ Or.inl ht.ne')).mul
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun _ (ht : 0 < _) ↦
        Or.inl (by dsimp; linarith)))
  have hf_nn : ∀ t > 0, 0 ≤ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1) :=
    fun t ht ↦ mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le) (Real.rpow_nonneg ht.le _))
      (Real.rpow_nonneg (by linarith) _)
  have hcm := isCompletelyMonotoneOnIoi_laplaceMoment hmeas hf_nn fun x hx ↦
    integrableOn_tricomiMoment (a := a) (p := 0) (by linarith) b hx
  exact hcm.congr fun x _ ↦ by rw [← tricomiMoment_def, tricomiMoment_zero]

/-- Iterated differentiation formula for `tricomiU` on `(0, ∞)`: for `a > 0`, `m : ℕ`, and `x > 0`,
`(-1) ^ m * iteratedDeriv m (tricomiU a b) x = (ascPochhammer ℝ m).eval a * U(a + m, b + m, x)`. -/
theorem neg_one_pow_iteratedDeriv_tricomiU {a : ℝ} (ha : 0 < a) (b : ℝ) (m : ℕ)
    {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ m * iteratedDeriv m (tricomiU a b) x =
      (ascPochhammer ℝ m).eval a * tricomiU (a + m) (b + m) x := by
  have hf_nn : ∀ t > 0, 0 ≤ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1) :=
    fun t ht ↦ mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le) (Real.rpow_nonneg ht.le _))
      (Real.rpow_nonneg (by linarith) _)
  have hint0 : ∀ y > 0, IntegrableOn
      (fun t : ℝ ↦
        ((Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) * Real.exp (-(y * t)))
      (Ioi 0) := by
    intro y hy
    refine (integrableOn_tricomiMoment (a := a) (p := 0) (by linarith) b hy).congr_fun
      (fun t _ ↦ by dsimp only; rw [Real.rpow_zero, one_mul]) measurableSet_Ioi
  have heq : tricomiU a b = tricomiMoment a b 0 := funext fun y ↦ (tricomiMoment_zero a b y).symm
  have hiter := neg_one_pow_iteratedDeriv_laplaceMoment hf_nn hint0 m hx
  have hfun : tricomiMoment a b 0 =
      laplaceMoment (fun t ↦ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) 0 :=
    funext fun y ↦ tricomiMoment_def a b 0 y
  rw [heq, hfun, hiter, ← tricomiMoment_def,
    tricomiMoment_eq_gamma_div_gamma_mul_tricomiU
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) b x,
    Real.Gamma_add_nat_div_Gamma_eq a (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])]

/-- Majorization difference operator for shifted Tricomi products:
`mathcalU a b p q rho x = ∏ j, U(a + p j, b + p j, x) - rho * ∏ j, U(a + q j, b + q j, x)`. -/
noncomputable def mathcalU (a b : ℝ) {n : ℕ} (p q : Fin n → ℝ) (rho x : ℝ) : ℝ :=
  (∏ j, tricomiU (a + p j) (b + p j) x) - rho * (∏ j, tricomiU (a + q j) (b + q j) x)

/-- Unfolding lemma for `mathcalU`. -/
theorem mathcalU_def (a b : ℝ) {n : ℕ} (p q : Fin n → ℝ) (rho x : ℝ) :
    mathcalU a b p q rho x =
      (∏ j, tricomiU (a + p j) (b + p j) x) - rho * (∏ j, tricomiU (a + q j) (b + q j) x) := by
  rw [mathcalU]

/-- Sharp Gamma-ratio threshold `λ_n^*` for the Tricomi complete monotonicity problem:
`∏ j, (Γ(b + p j - 1) * Γ(a + q j)) / (Γ(b + q j - 1) * Γ(a + p j))`. -/
noncomputable def tricomiLambdaStar (a b : ℝ) {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∏ j, (Real.Gamma (b + p j - 1) * Real.Gamma (a + q j)) /
    (Real.Gamma (b + q j - 1) * Real.Gamma (a + p j))

/-- Unfolding lemma for `tricomiLambdaStar`. -/
theorem tricomiLambdaStar_def (a b : ℝ) {n : ℕ} (p q : Fin n → ℝ) :
    tricomiLambdaStar a b p q =
      ∏ j, (Real.Gamma (b + p j - 1) * Real.Gamma (a + q j)) /
        (Real.Gamma (b + q j - 1) * Real.Gamma (a + p j)) := by
  rw [tricomiLambdaStar]

/-! ### Section 2: Kernel logarithmic concavity and convexity -/

private lemma tricomiKernel_pos {a : ℝ} (ha : 0 < a) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1) :=
  mul_pos (mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos ha)) (Real.rpow_pos_of_pos ht _))
    (Real.rpow_pos_of_pos (by linarith) _)

private lemma log_rpow_two_sub_b_mul_tricomiKernel {a : ℝ} (ha : 0 < a) (b : ℝ)
    {t : ℝ} (ht : 0 < t) :
    Real.log (t ^ (2 - b) * ((Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1))) =
      -Real.log (Real.Gamma a) + (a - b + 1) * Real.log t + (b - a - 1) * Real.log (1 + t) := by
  have hga : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have h1t : 0 < 1 + t := by linarith
  have ht1 : 0 < t ^ (2 - b) := Real.rpow_pos_of_pos ht _
  have ht2 : 0 < t ^ (a - 1) := Real.rpow_pos_of_pos ht _
  have ht3 : 0 < (1 + t) ^ (b - a - 1) := Real.rpow_pos_of_pos h1t _
  rw [Real.log_mul ht1.ne' (tricomiKernel_pos ha b ht).ne',
    Real.log_mul (mul_pos (inv_pos.mpr hga) ht2).ne' ht3.ne',
    Real.log_mul (inv_pos.mpr hga).ne' ht2.ne', Real.log_inv,
    Real.log_rpow ht, Real.log_rpow ht, Real.log_rpow h1t]
  ring

private lemma deriv2_log_rpow_two_sub_b_mul_tricomiKernel {a : ℝ} (ha : 0 < a) (b : ℝ)
    {t : ℝ} (ht : 0 < t) :
    deriv^[2]
      (Real.log ∘ fun u : ℝ ↦
        u ^ (2 - b) * ((Real.Gamma a)⁻¹ * u ^ (a - 1) * (1 + u) ^ (b - a - 1))) t =
      -(a - b + 1) * (2 * t + 1) / (t ^ 2 * (1 + t) ^ 2) := by
  have hd1 :
      deriv (Real.log ∘ fun u : ℝ ↦
        u ^ (2 - b) * ((Real.Gamma a)⁻¹ * u ^ (a - 1) * (1 + u) ^ (b - a - 1))) =ᶠ[𝓝 t]
      (fun u : ℝ ↦ (a - b + 1) * u⁻¹ + (b - a - 1) * (1 + u)⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
    have hev :
        (Real.log ∘ fun v : ℝ ↦
          v ^ (2 - b) * ((Real.Gamma a)⁻¹ * v ^ (a - 1) * (1 + v) ^ (b - a - 1))) =ᶠ[𝓝 u]
        (fun v : ℝ ↦
          -Real.log (Real.Gamma a) + (a - b + 1) * Real.log v +
            (b - a - 1) * Real.log (1 + v)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
      exact log_rpow_two_sub_b_mul_tricomiKernel ha b hv
    have h1u : 1 + u ≠ 0 := by linarith
    have hdu : HasDerivAt
        (fun v : ℝ ↦
          -Real.log (Real.Gamma a) + (a - b + 1) * Real.log v +
            (b - a - 1) * Real.log (1 + v))
        ((a - b + 1) * u⁻¹ + (b - a - 1) * (1 + u)⁻¹) u := by
      have hd_log1 : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 + u)⁻¹ u :=
        (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log h1u).congr_deriv
          (by dsimp; ring)
      exact (((hasDerivAt_const u (-Real.log (Real.Gamma a))).add
        ((Real.hasDerivAt_log hu.ne').const_mul (a - b + 1))).add
        (hd_log1.const_mul (b - a - 1))).congr_deriv (by ring)
    rw [hev.deriv_eq, hdu.deriv]
  have h1t : 1 + t ≠ 0 := by linarith
  have hdt : HasDerivAt
      (fun u : ℝ ↦ (a - b + 1) * u⁻¹ + (b - a - 1) * (1 + u)⁻¹)
      (-(a - b + 1) * (2 * t + 1) / (t ^ 2 * (1 + t) ^ 2)) t := by
    have hd_inv1 : HasDerivAt (fun u : ℝ ↦ (1 + u)⁻¹) (-((1 + t) ^ 2)⁻¹) t :=
      (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).inv h1t).congr_deriv
        (by dsimp; ring)
    refine (((hasDerivAt_inv ht.ne').const_mul (a - b + 1)).add
      (hd_inv1.const_mul (b - a - 1))).congr_deriv ?_
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
    have h1t2 : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 h1t
    field_simp [ht2, h1t2]
    ring
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1.deriv_eq, hdt.deriv]

private lemma continuousOn_log_rpow_mul_tricomiKernel {a : ℝ} (ha : 0 < a) (b theta : ℝ) :
    ContinuousOn
      (Real.log ∘ fun t : ℝ ↦
        t ^ theta * ((Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1))) (Ioi 0) := by
  refine ContinuousOn.log ?_ fun t (ht : 0 < t) ↦
    (mul_pos (Real.rpow_pos_of_pos ht theta) (tricomiKernel_pos ha b ht)).ne'
  exact (ContinuousOn.rpow_const continuousOn_id fun _ (ht : 0 < _) ↦ Or.inl ht.ne').mul
    (((continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun _ (ht : 0 < _) ↦ Or.inl ht.ne')).mul
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun _ (ht : 0 < _) ↦
        Or.inl (by dsimp; linarith))))

/-- For `a > 0` and `a - b + 1 > 0`, `t ↦ t ^ (2 - b) * f(t)` is strictly log-concave on
`(0, ∞)`. -/
theorem strictLogConcaveOnIoi_tricomi_two_sub_b {a b : ℝ} (ha : 0 < a) (hab : 0 < a - b + 1) :
    StrictLogConcaveOnIoi fun t ↦
      t ^ (2 - b) * ((Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) := by
  refine strictLogConcaveOnIoi_of_deriv2_neg
    (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht _) (tricomiKernel_pos ha b ht))
    (continuousOn_log_rpow_mul_tricomiKernel ha b (2 - b)) fun t ht ↦ ?_
  rw [deriv2_log_rpow_two_sub_b_mul_tricomiKernel ha b ht]
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

/-- For `a > 0` and `a - b + 1 < 0`, `t ↦ t ^ (2 - b) * f(t)` is strictly log-convex on
`(0, ∞)`. -/
theorem strictLogConvexOnIoi_tricomi_two_sub_b {a b : ℝ} (ha : 0 < a) (hab : a - b + 1 < 0) :
    StrictLogConvexOnIoi fun t ↦
      t ^ (2 - b) * ((Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) := by
  refine strictLogConvexOnIoi_of_deriv2_pos
    (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht _) (tricomiKernel_pos ha b ht))
    (continuousOn_log_rpow_mul_tricomiKernel ha b (2 - b)) fun t ht ↦ ?_
  rw [deriv2_log_rpow_two_sub_b_mul_tricomiKernel ha b ht]
  exact div_pos (by nlinarith) (by positivity)

private lemma deriv2_log_rpow_one_sub_a_mul_tricomiKernel {a : ℝ} (ha : 0 < a) (b : ℝ)
    {t : ℝ} (ht : 0 < t) :
    deriv^[2]
      (Real.log ∘ fun u : ℝ ↦
        u ^ (1 - a) * ((Real.Gamma a)⁻¹ * u ^ (a - 1) * (1 + u) ^ (b - a - 1))) t =
      (a - b + 1) / (1 + t) ^ 2 := by
  have hd1 :
      deriv (Real.log ∘ fun u : ℝ ↦
        u ^ (1 - a) * ((Real.Gamma a)⁻¹ * u ^ (a - 1) * (1 + u) ^ (b - a - 1))) =ᶠ[𝓝 t]
      (fun u : ℝ ↦ (b - a - 1) * (1 + u)⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
    have hev :
        (Real.log ∘ fun v : ℝ ↦
          v ^ (1 - a) * ((Real.Gamma a)⁻¹ * v ^ (a - 1) * (1 + v) ^ (b - a - 1))) =ᶠ[𝓝 u]
        (fun v : ℝ ↦ -Real.log (Real.Gamma a) + (b - a - 1) * Real.log (1 + v)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with v (hv : 0 < v)
      have hga : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
      have h1v : 0 < 1 + v := by linarith
      have hv_cancel : v ^ (1 - a) * ((Real.Gamma a)⁻¹ * v ^ (a - 1) * (1 + v) ^ (b - a - 1)) =
          (Real.Gamma a)⁻¹ * (1 + v) ^ (b - a - 1) := by
        have hvp : v ^ (1 - a) * v ^ (a - 1) = 1 := by
          rw [← Real.rpow_add hv, show 1 - a + (a - 1) = 0 by ring, Real.rpow_zero]
        calc v ^ (1 - a) * ((Real.Gamma a)⁻¹ * v ^ (a - 1) * (1 + v) ^ (b - a - 1))
            = (Real.Gamma a)⁻¹ * (v ^ (1 - a) * v ^ (a - 1)) * (1 + v) ^ (b - a - 1) := by ring
          _ = (Real.Gamma a)⁻¹ * (1 + v) ^ (b - a - 1) := by rw [hvp, mul_one]
      simp only [Function.comp_apply, hv_cancel]
      rw [Real.log_mul (inv_pos.mpr hga).ne' (Real.rpow_pos_of_pos h1v _).ne', Real.log_inv,
        Real.log_rpow h1v]
    have h1u : 1 + u ≠ 0 := by linarith
    have hd_log1 : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 + u)⁻¹ u :=
      (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log h1u).congr_deriv
        (by dsimp; ring)
    have hdu : HasDerivAt
        (fun v : ℝ ↦ -Real.log (Real.Gamma a) + (b - a - 1) * Real.log (1 + v))
        ((b - a - 1) * (1 + u)⁻¹) u :=
      ((hasDerivAt_const u (-Real.log (Real.Gamma a))).add
        (hd_log1.const_mul (b - a - 1))).congr_deriv (by ring)
    rw [hev.deriv_eq, hdu.deriv]
  have h1t : 1 + t ≠ 0 := by linarith
  have hd_inv1 : HasDerivAt (fun u : ℝ ↦ (1 + u)⁻¹) (-((1 + t) ^ 2)⁻¹) t :=
    (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).inv h1t).congr_deriv
      (by dsimp; ring)
  have hdt : HasDerivAt
      (fun u : ℝ ↦ (b - a - 1) * (1 + u)⁻¹) ((a - b + 1) / (1 + t) ^ 2) t :=
    (hd_inv1.const_mul (b - a - 1)).congr_deriv (by field_simp [pow_ne_zero 2 h1t]; ring)
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1.deriv_eq, hdt.deriv]

/-- For `a > 0` and `a - b + 1 > 0`, `t ↦ t ^ (1 - a) * f(t)` is strictly log-convex on
`(0, ∞)`. -/
theorem strictLogConvexOnIoi_tricomi_one_sub_a {a b : ℝ} (ha : 0 < a) (hab : 0 < a - b + 1) :
    StrictLogConvexOnIoi fun t ↦
      t ^ (1 - a) * ((Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) := by
  refine strictLogConvexOnIoi_of_deriv2_pos
    (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht _) (tricomiKernel_pos ha b ht))
    (continuousOn_log_rpow_mul_tricomiKernel ha b (1 - a)) fun t ht ↦ ?_
  rw [deriv2_log_rpow_one_sub_a_mul_tricomiKernel ha b ht]
  exact div_pos hab (by positivity)

/-- For `a > 0` and `a - b + 1 < 0`, `t ↦ t ^ (1 - a) * f(t)` is strictly log-concave on
`(0, ∞)`. -/
theorem strictLogConcaveOnIoi_tricomi_one_sub_a {a b : ℝ} (ha : 0 < a) (hab : a - b + 1 < 0) :
    StrictLogConcaveOnIoi fun t ↦
      t ^ (1 - a) * ((Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) := by
  refine strictLogConcaveOnIoi_of_deriv2_neg
    (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht _) (tricomiKernel_pos ha b ht))
    (continuousOn_log_rpow_mul_tricomiKernel ha b (1 - a)) fun t ht ↦ ?_
  rw [deriv2_log_rpow_one_sub_a_mul_tricomiKernel ha b ht]
  exact div_neg_of_neg_of_pos hab (by positivity)

/-! ### Section 3: Asymptotic sharpness limits and complete monotonicity -/

/-- Large-`x` asymptotic normalization for real `tricomiU`: for `a > 0` and `b : ℝ`,
`x ^ a * tricomiU a b x → 1` as `x → ∞`. -/
theorem tendsto_rpow_mul_tricomiU_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ a * tricomiU a b x) atTop (𝓝 1) :=
  Real.tendsto_rpow_mul_kummerU_atTop ha b

/-- As `x → ∞`, the product ratio `∏ j, U(a + p j, b + p j, x) / U(a + q j, b + q j, x)` tends
to `1` whenever `p j > -a`, `q j > -a`, and `∑ j, p j = ∑ j, q j`. -/
theorem tendsto_prod_tricomiU_div_atTop {a b : ℝ} {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ j, -a < p j) (hq : ∀ j, -a < q j) (hsum : ∑ j, p j = ∑ j, q j) :
    Tendsto
      (fun x : ℝ ↦ ∏ j, tricomiU (a + p j) (b + p j) x / tricomiU (a + q j) (b + q j) x)
      atTop (𝓝 1) := by
  let g : ℝ → ℝ := fun x ↦
    ∏ j, (x ^ (a + p j) * tricomiU (a + p j) (b + p j) x) /
      (x ^ (a + q j) * tricomiU (a + q j) (b + q j) x)
  have hg : Tendsto g atTop (𝓝 1) := by
    have hprod : Tendsto g atTop (𝓝 (∏ _j : Fin n, (1 : ℝ) / 1)) :=
      tendsto_finsetProd Finset.univ fun j _ ↦
        (tendsto_rpow_mul_tricomiU_atTop (by linarith [hp j]) (b + p j)).div
          (tendsto_rpow_mul_tricomiU_atTop (by linarith [hq j]) (b + q j)) one_ne_zero
    simpa using hprod
  refine hg.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [g]
  have hrpow_eq : (∏ j, x ^ (a + p j)) = ∏ j, x ^ (a + q j) := by
    rw [← Real.rpow_sum_of_pos hx, ← Real.rpow_sum_of_pos hx]
    congr 1
    simp [Finset.sum_add_distrib, hsum]
  have hrpow_ne : (∏ j, x ^ (a + q j)) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos hx _).ne'
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, hrpow_eq]
  rw [mul_div_mul_left _ _ hrpow_ne]

/-- As `x → 0^+`, the product ratio `∏ j, U(a + p j, b + p j, x) / U(a + q j, b + q j, x)` tends
to `tricomiLambdaStar a b p q` whenever `p j > max (-a) (1 - b)`, `q j > max (-a) (1 - b)`, and
`∑ j, p j = ∑ j, q j`. -/
theorem tendsto_prod_tricomiU_div_nhdsGT {a b : ℝ} {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ j, max (-a) (1 - b) < p j) (hq : ∀ j, max (-a) (1 - b) < q j)
    (hsum : ∑ j, p j = ∑ j, q j) :
    Tendsto
      (fun x : ℝ ↦ ∏ j, tricomiU (a + p j) (b + p j) x / tricomiU (a + q j) (b + q j) x)
      (𝓝[>] 0) (𝓝 (tricomiLambdaStar a b p q)) := by
  let g : ℝ → ℝ := fun x ↦
    ∏ j, (x ^ (b + p j - 1) * tricomiU (a + p j) (b + p j) x) /
      (x ^ (b + q j - 1) * tricomiU (a + q j) (b + q j) x)
  have hlim_eq :
      (∏ j, (Real.Gamma (b + p j - 1) / Real.Gamma (a + p j)) /
        (Real.Gamma (b + q j - 1) / Real.Gamma (a + q j))) =
      tricomiLambdaStar a b p q := by
    rw [tricomiLambdaStar_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (tricomiLambdaStar a b p q)) := by
    rw [← hlim_eq]
    refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
    have hap : 0 < a + p j := by linarith [(le_max_left (-a) (1 - b)).trans_lt (hp j)]
    have hbp : 1 < b + p j := by linarith [(le_max_right (-a) (1 - b)).trans_lt (hp j)]
    have haq : 0 < a + q j := by linarith [(le_max_left (-a) (1 - b)).trans_lt (hq j)]
    have hbq : 1 < b + q j := by linarith [(le_max_right (-a) (1 - b)).trans_lt (hq j)]
    have hden_ne : Real.Gamma (b + q j - 1) / Real.Gamma (a + q j) ≠ 0 :=
      (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos haq)).ne'
    have hp_lim : Tendsto (fun x : ℝ ↦ x ^ (b + p j - 1) * tricomiU (a + p j) (b + p j) x)
        (𝓝[>] 0) (𝓝 (Real.Gamma (b + p j - 1) / Real.Gamma (a + p j))) := by
      simpa only [← tricomiU_def] using Real.tendsto_rpow_mul_kummerU_re_nhdsGT hap hbp
    have hq_lim : Tendsto (fun x : ℝ ↦ x ^ (b + q j - 1) * tricomiU (a + q j) (b + q j) x)
        (𝓝[>] 0) (𝓝 (Real.Gamma (b + q j - 1) / Real.Gamma (a + q j))) := by
      simpa only [← tricomiU_def] using Real.tendsto_rpow_mul_kummerU_re_nhdsGT haq hbq
    exact hp_lim.div hq_lim hden_ne
  refine hg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [g]
  have hrpow_eq : (∏ j, x ^ (b + p j - 1)) = ∏ j, x ^ (b + q j - 1) := by
    rw [← Real.rpow_sum_of_pos hx, ← Real.rpow_sum_of_pos hx]
    congr 1
    have h1 : (∑ j, (b + p j - 1)) = ∑ j, ((b - 1) + p j) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ j, (b + q j - 1)) = ∑ j, ((b - 1) + q j) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum]
  have hrpow_ne : (∏ j, x ^ (b + q j - 1)) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos hx _).ne'
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, hrpow_eq]
  rw [mul_div_mul_left _ _ hrpow_ne]

private lemma mathcalD_tricomi_eq_mul_mathcalU {a b : ℝ} (ha : 0 < a) {n : ℕ}
    {p q : Fin n → ℝ} (hp : ∀ j, -a < p j) (hq : ∀ j, -a < q j) (lam x : ℝ) :
    mathcalD (fun t ↦ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) p q lam x =
      (∏ j, Real.Gamma (a + p j) / Real.Gamma a) *
        mathcalU a b p q
          (lam * ∏ j, Real.Gamma (a + q j) / Real.Gamma (a + p j)) x := by
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hgp : ∀ j, Real.Gamma (a + p j) ≠ 0 :=
    fun j ↦ (Real.Gamma_pos_of_pos (by linarith [hp j])).ne'
  have hp_eq : (∏ j, laplaceMoment
      (fun t ↦ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) (p j) x) =
      (∏ j, Real.Gamma (a + p j) / Real.Gamma a) *
        ∏ j, tricomiU (a + p j) (b + p j) x := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦
      tricomiMoment_eq_gamma_div_gamma_mul_tricomiU (hp j) b x
  have hq_eq : (∏ j, laplaceMoment
      (fun t ↦ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) (q j) x) =
      (∏ j, Real.Gamma (a + q j) / Real.Gamma a) *
        ∏ j, tricomiU (a + q j) (b + q j) x := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦
      tricomiMoment_eq_gamma_div_gamma_mul_tricomiU (hq j) b x
  have hscale :
      (∏ j, Real.Gamma (a + p j) / Real.Gamma a) *
        (∏ j, Real.Gamma (a + q j) / Real.Gamma (a + p j)) =
      ∏ j, Real.Gamma (a + q j) / Real.Gamma a := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hpj := hgp j
    field_simp [hga, hpj]
  rw [mathcalD_def, mathcalU_def, hp_eq, hq_eq]
  calc (∏ j, Real.Gamma (a + p j) / Real.Gamma a) *
        (∏ j, tricomiU (a + p j) (b + p j) x) -
      lam * ((∏ j, Real.Gamma (a + q j) / Real.Gamma a) *
        ∏ j, tricomiU (a + q j) (b + q j) x)
      = (∏ j, Real.Gamma (a + p j) / Real.Gamma a) *
          (∏ j, tricomiU (a + p j) (b + p j) x) -
        lam * (((∏ j, Real.Gamma (a + p j) / Real.Gamma a) *
          (∏ j, Real.Gamma (a + q j) / Real.Gamma (a + p j))) *
          ∏ j, tricomiU (a + q j) (b + q j) x) := by rw [hscale]
    _ = _ := by ring

private lemma lambdaTheta_one_sub_a_mul_eq_one {a : ℝ} {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ j, -a < p j) (hq : ∀ j, -a < q j) :
    lambdaTheta p q (1 - a) * (∏ j, Real.Gamma (a + q j) / Real.Gamma (a + p j)) = 1 := by
  rw [lambdaTheta_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hpj : Real.Gamma (a + p j) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hp j])).ne'
  have hqj : Real.Gamma (a + q j) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hq j])).ne'
  have h1 : p j - (1 - a) + 1 = a + p j := by ring
  have h2 : q j - (1 - a) + 1 = a + q j := by ring
  rw [h1, h2]
  field_simp [hpj, hqj]

private lemma lambdaTheta_two_sub_b_mul_eq_tricomiLambdaStar (a b : ℝ) {n : ℕ}
    (p q : Fin n → ℝ) :
    lambdaTheta p q (2 - b) * (∏ j, Real.Gamma (a + q j) / Real.Gamma (a + p j)) =
      tricomiLambdaStar a b p q := by
  rw [lambdaTheta_def, tricomiLambdaStar_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : p j - (2 - b) + 1 = b + p j - 1 := by ring
  have h2 : q j - (2 - b) + 1 = b + q j - 1 := by ring
  rw [h1, h2]
  ring

/-- **Tricomi complete monotonicity and upper ratio bound (`a - b + 1 > 0` regime)**:
for `a > 0`, `a - b + 1 > 0`, `n ≥ 2`, and `p, q ∈ (-a, ∞)^n` with `StrictAntitoneMajorized p q`,
`x ↦ -mathcalU a b p q rho x` is completely monotone on `(0, ∞)` iff `1 ≤ rho`, and
`∏ j, U(a + p j, b + p j, x) / U(a + q j, b + q j, x) < 1` for all `x > 0`. -/
theorem prop_tricomi_part2_pos {a b : ℝ} (ha : 0 < a) (hab : 0 < a - b + 1)
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, -a < p j) (hq : ∀ j, -a < q j) (hpq : StrictAntitoneMajorized p q) (rho : ℝ) :
    (TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ -mathcalU a b p q rho x) ↔ 1 ≤ rho) ∧
      ∀ x > 0, (∏ j, tricomiU (a + p j) (b + p j) x / tricomiU (a + q j) (b + q j) x) < 1 := by
  let f : ℝ → ℝ := fun t ↦ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)
  have htheta : 1 - a < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := by
    have hmin : -a < min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := lt_min (hp _) (hq _)
    linarith
  obtain ⟨hcmD, hnegD⟩ := theorem1_strictLogConvex_neg
    (f := f) (fun _ ht ↦ tricomiKernel_pos ha b ht) (convex_Ioi (-a))
    (fun _ hr _ hx ↦ integrableOn_tricomiMoment hr b hx) hn hp hq hpq htheta
    (strictLogConvexOnIoi_tricomi_one_sub_a ha hab)
  set Cp : ℝ := ∏ j, Real.Gamma (a + p j) / Real.Gamma a
  have hCp_pos : 0 < Cp := Finset.prod_pos fun j _ ↦
    div_pos (Real.Gamma_pos_of_pos (by linarith [hp j])) (Real.Gamma_pos_of_pos ha)
  have hD_eq : ∀ x, mathcalD f p q (lambdaTheta p q (1 - a)) x = Cp * mathcalU a b p q 1 x := by
    intro x
    rw [mathcalD_tricomi_eq_mul_mathcalU ha hp hq, lambdaTheta_one_sub_a_mul_eq_one hp hq]
  have hcm1 : TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ -mathcalU a b p q 1 x) := by
    refine (hcmD.smul (inv_nonneg.mpr hCp_pos.le)).congr fun x _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, hD_eq]
    field_simp [hCp_pos.ne']
  have hlt1 : ∀ x > 0,
      (∏ j, tricomiU (a + p j) (b + p j) x / tricomiU (a + q j) (b + q j) x) < 1 := by
    intro x hx
    have hneg : Cp * mathcalU a b p q 1 x < 0 := hD_eq x ▸ hnegD x hx
    have hU_neg : mathcalU a b p q 1 x < 0 := neg_pos.mp (pos_of_mul_pos_right
      (show 0 < Cp * (-mathcalU a b p q 1 x) by linarith) hCp_pos.le)
    have hq_pos : 0 < ∏ j, tricomiU (a + q j) (b + q j) x :=
      Finset.prod_pos fun j _ ↦ tricomiU_pos (by linarith [hq j]) (b + q j) hx
    rw [Finset.prod_div_distrib, div_lt_one hq_pos]
    rw [mathcalU_def, one_mul, sub_lt_zero] at hU_neg
    exact hU_neg
  refine ⟨⟨fun hcm ↦ ?_, fun hrho ↦ ?_⟩, hlt1⟩
  · have hlim := tendsto_prod_tricomiU_div_atTop (b := b) hp hq hpq.1.2.2.2
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hnn := hcm.nonneg hx
    have hq_pos : 0 < ∏ j, tricomiU (a + q j) (b + q j) x :=
      Finset.prod_pos fun j _ ↦ tricomiU_pos (by linarith [hq j]) (b + q j) hx
    rw [Finset.prod_div_distrib, div_le_iff₀ hq_pos]
    rw [mathcalU_def] at hnn
    linarith
  · have hprod_cm : TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ ∏ j, tricomiU (a + q j) (b + q j) x) :=
      TauCeti.IsCompletelyMonotoneOnIoi.prod fun j _ ↦
        tricomiU_cm_Ioi (by linarith [hq j]) (b + q j)
    refine (hcm1.add (hprod_cm.smul (sub_nonneg.mpr hrho))).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mathcalU_def]
    ring

/-- **Tricomi complete monotonicity and lower ratio bound (`a - b + 1 < 0` regime)**:
for `a > 0`, `a - b + 1 < 0`, `n ≥ 2`, and `p, q ∈ (-a, ∞)^n` with `StrictAntitoneMajorized p q`,
`x ↦ mathcalU a b p q rho x` is completely monotone on `(0, ∞)` iff `rho ≤ 1`, and
`1 < ∏ j, U(a + p j, b + p j, x) / U(a + q j, b + q j, x)` for all `x > 0`. -/
theorem prop_tricomi_part2_neg {a b : ℝ} (ha : 0 < a) (hab : a - b + 1 < 0)
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, -a < p j) (hq : ∀ j, -a < q j) (hpq : StrictAntitoneMajorized p q) (rho : ℝ) :
    (TauCeti.IsCompletelyMonotoneOnIoi (mathcalU a b p q rho) ↔ rho ≤ 1) ∧
      ∀ x > 0, 1 < (∏ j, tricomiU (a + p j) (b + p j) x / tricomiU (a + q j) (b + q j) x) := by
  let f : ℝ → ℝ := fun t ↦ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)
  have htheta : 1 - a < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := by
    have hmin : -a < min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := lt_min (hp _) (hq _)
    linarith
  obtain ⟨hcmD, hposD⟩ := theorem1_strictLogConcave_pos
    (f := f) (fun _ ht ↦ tricomiKernel_pos ha b ht) (convex_Ioi (-a))
    (fun _ hr _ hx ↦ integrableOn_tricomiMoment hr b hx) hn hp hq hpq htheta
    (strictLogConcaveOnIoi_tricomi_one_sub_a ha hab)
  set Cp : ℝ := ∏ j, Real.Gamma (a + p j) / Real.Gamma a
  have hCp_pos : 0 < Cp := Finset.prod_pos fun j _ ↦
    div_pos (Real.Gamma_pos_of_pos (by linarith [hp j])) (Real.Gamma_pos_of_pos ha)
  have hD_eq : ∀ x, mathcalD f p q (lambdaTheta p q (1 - a)) x = Cp * mathcalU a b p q 1 x := by
    intro x
    rw [mathcalD_tricomi_eq_mul_mathcalU ha hp hq, lambdaTheta_one_sub_a_mul_eq_one hp hq]
  have hcm1 : TauCeti.IsCompletelyMonotoneOnIoi (mathcalU a b p q 1) := by
    refine (hcmD.smul (inv_nonneg.mpr hCp_pos.le)).congr fun x _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, hD_eq]
    field_simp [hCp_pos.ne']
  have hgt1 : ∀ x > 0,
      1 < (∏ j, tricomiU (a + p j) (b + p j) x / tricomiU (a + q j) (b + q j) x) := by
    intro x hx
    have hpos : 0 < Cp * mathcalU a b p q 1 x := hD_eq x ▸ hposD x hx
    have hU_pos : 0 < mathcalU a b p q 1 x := pos_of_mul_pos_right hpos hCp_pos.le
    have hq_pos : 0 < ∏ j, tricomiU (a + q j) (b + q j) x :=
      Finset.prod_pos fun j _ ↦ tricomiU_pos (by linarith [hq j]) (b + q j) hx
    rw [Finset.prod_div_distrib, one_lt_div hq_pos]
    rw [mathcalU_def, one_mul, sub_pos] at hU_pos
    exact hU_pos
  refine ⟨⟨fun hcm ↦ ?_, fun hrho ↦ ?_⟩, hgt1⟩
  · have hlim := tendsto_prod_tricomiU_div_atTop (b := b) hp hq hpq.1.2.2.2
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hnn := hcm.nonneg hx
    have hq_pos : 0 < ∏ j, tricomiU (a + q j) (b + q j) x :=
      Finset.prod_pos fun j _ ↦ tricomiU_pos (by linarith [hq j]) (b + q j) hx
    rw [Finset.prod_div_distrib, le_div_iff₀ hq_pos]
    rw [mathcalU_def] at hnn
    linarith
  · have hprod_cm : TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ ∏ j, tricomiU (a + q j) (b + q j) x) :=
      TauCeti.IsCompletelyMonotoneOnIoi.prod fun j _ ↦
        tricomiU_cm_Ioi (by linarith [hq j]) (b + q j)
    refine (hcm1.add (hprod_cm.smul (sub_nonneg.mpr hrho))).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mathcalU_def]
    ring

/-- **Tricomi complete monotonicity and sharp Gamma-ratio lower bound (`a - b + 1 > 0` regime)**:
for `a > 0`, `a - b + 1 > 0`, `n ≥ 2`, and `p, q ∈ (max (-a) (1 - b), ∞)^n` with
`StrictAntitoneMajorized p q`, `x ↦ mathcalU a b p q rho x` is completely monotone on `(0, ∞)` iff
`rho ≤ tricomiLambdaStar a b p q`, and
`tricomiLambdaStar a b p q < ∏ j, U(a + p j, b + p j, x) / U(a + q j, b + q j, x)` for all `x > 0`.
-/
theorem prop_tricomi_part1_pos {a b : ℝ} (ha : 0 < a) (hab : 0 < a - b + 1)
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, max (-a) (1 - b) < p j) (hq : ∀ j, max (-a) (1 - b) < q j)
    (hpq : StrictAntitoneMajorized p q) (rho : ℝ) :
    (TauCeti.IsCompletelyMonotoneOnIoi (mathcalU a b p q rho) ↔
      rho ≤ tricomiLambdaStar a b p q) ∧
      ∀ x > 0, tricomiLambdaStar a b p q <
        (∏ j, tricomiU (a + p j) (b + p j) x / tricomiU (a + q j) (b + q j) x) := by
  let f : ℝ → ℝ := fun t ↦ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)
  have hp_a : ∀ j, -a < p j := fun j ↦ (le_max_left (-a) (1 - b)).trans_lt (hp j)
  have hq_a : ∀ j, -a < q j := fun j ↦ (le_max_left (-a) (1 - b)).trans_lt (hq j)
  have htheta : 2 - b < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := by
    have h1 := (le_max_right (-a) (1 - b)).trans_lt (hp ⟨n - 1, by omega⟩)
    have h2 := (le_max_right (-a) (1 - b)).trans_lt (hq ⟨n - 1, by omega⟩)
    have hmin : 1 - b < min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := lt_min h1 h2
    linarith
  obtain ⟨hcmD, hposD⟩ := theorem1_strictLogConcave_pos
    (f := f) (fun _ ht ↦ tricomiKernel_pos ha b ht) (convex_Ioi (-a))
    (fun _ hr _ hx ↦ integrableOn_tricomiMoment hr b hx) hn hp_a hq_a hpq htheta
    (strictLogConcaveOnIoi_tricomi_two_sub_b ha hab)
  set Cp : ℝ := ∏ j, Real.Gamma (a + p j) / Real.Gamma a
  have hCp_pos : 0 < Cp := Finset.prod_pos fun j _ ↦
    div_pos (Real.Gamma_pos_of_pos (by linarith [hp_a j])) (Real.Gamma_pos_of_pos ha)
  have hD_eq : ∀ x, mathcalD f p q (lambdaTheta p q (2 - b)) x =
      Cp * mathcalU a b p q (tricomiLambdaStar a b p q) x := by
    intro x
    rw [mathcalD_tricomi_eq_mul_mathcalU ha hp_a hq_a,
      lambdaTheta_two_sub_b_mul_eq_tricomiLambdaStar]
  have hcmL : TauCeti.IsCompletelyMonotoneOnIoi
      (mathcalU a b p q (tricomiLambdaStar a b p q)) := by
    refine (hcmD.smul (inv_nonneg.mpr hCp_pos.le)).congr fun x _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, hD_eq]
    field_simp [hCp_pos.ne']
  have hgtL : ∀ x > 0, tricomiLambdaStar a b p q <
      (∏ j, tricomiU (a + p j) (b + p j) x / tricomiU (a + q j) (b + q j) x) := by
    intro x hx
    have hpos : 0 < Cp * mathcalU a b p q (tricomiLambdaStar a b p q) x := hD_eq x ▸ hposD x hx
    have hU_pos : 0 < mathcalU a b p q (tricomiLambdaStar a b p q) x :=
      pos_of_mul_pos_right hpos hCp_pos.le
    have hq_pos : 0 < ∏ j, tricomiU (a + q j) (b + q j) x :=
      Finset.prod_pos fun j _ ↦ tricomiU_pos (by linarith [hq_a j]) (b + q j) hx
    rw [Finset.prod_div_distrib, lt_div_iff₀ hq_pos]
    rw [mathcalU_def, sub_pos] at hU_pos
    exact hU_pos
  refine ⟨⟨fun hcm ↦ ?_, fun hrho ↦ ?_⟩, hgtL⟩
  · have hlim := tendsto_prod_tricomiU_div_nhdsGT hp hq hpq.1.2.2.2
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hnn := hcm.nonneg hx
    have hq_pos : 0 < ∏ j, tricomiU (a + q j) (b + q j) x :=
      Finset.prod_pos fun j _ ↦ tricomiU_pos (by linarith [hq_a j]) (b + q j) hx
    rw [Finset.prod_div_distrib, le_div_iff₀ hq_pos]
    rw [mathcalU_def] at hnn
    linarith
  · have hprod_cm : TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ ∏ j, tricomiU (a + q j) (b + q j) x) :=
      TauCeti.IsCompletelyMonotoneOnIoi.prod fun j _ ↦
        tricomiU_cm_Ioi (by linarith [hq_a j]) (b + q j)
    refine (hcmL.add (hprod_cm.smul (sub_nonneg.mpr hrho))).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mathcalU_def]
    ring

/-- **Tricomi complete monotonicity and sharp Gamma-ratio upper bound (`a - b + 1 < 0` regime)**:
when `a > 0` and `a - b + 1 < 0` (so `-a > 1 - b` and `(-a, ∞) = (max (-a) (1 - b), ∞)`), for any
`n ≥ 2` and `p, q ∈ (-a, ∞)^n` with `StrictAntitoneMajorized p q`,
`x ↦ -mathcalU a b p q rho x` is completely monotone on `(0, ∞)` iff
`tricomiLambdaStar a b p q ≤ rho`, and
`∏ j, U(a + p j, b + p j, x) / U(a + q j, b + q j, x) < tricomiLambdaStar a b p q` for all `x > 0`.
-/
theorem prop_tricomi_part1_neg {a b : ℝ} (ha : 0 < a) (hab : a - b + 1 < 0)
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, -a < p j) (hq : ∀ j, -a < q j)
    (hpq : StrictAntitoneMajorized p q) (rho : ℝ) :
    (TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ -mathcalU a b p q rho x) ↔
      tricomiLambdaStar a b p q ≤ rho) ∧
      ∀ x > 0, (∏ j, tricomiU (a + p j) (b + p j) x / tricomiU (a + q j) (b + q j) x) <
        tricomiLambdaStar a b p q := by
  let f : ℝ → ℝ := fun t ↦ (Real.Gamma a)⁻¹ * t ^ (a - 1) * (1 + t) ^ (b - a - 1)
  have hp_max : ∀ j, max (-a) (1 - b) < p j := fun j ↦
    max_lt (hp j) (by linarith [hp j])
  have hq_max : ∀ j, max (-a) (1 - b) < q j := fun j ↦
    max_lt (hq j) (by linarith [hq j])
  have htheta : 2 - b < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := by
    have hmin : -a < min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := lt_min (hp _) (hq _)
    linarith
  obtain ⟨hcmD, hnegD⟩ := theorem1_strictLogConvex_neg
    (f := f) (fun _ ht ↦ tricomiKernel_pos ha b ht) (convex_Ioi (-a))
    (fun _ hr _ hx ↦ integrableOn_tricomiMoment hr b hx) hn hp hq hpq htheta
    (strictLogConvexOnIoi_tricomi_two_sub_b ha hab)
  set Cp : ℝ := ∏ j, Real.Gamma (a + p j) / Real.Gamma a
  have hCp_pos : 0 < Cp := Finset.prod_pos fun j _ ↦
    div_pos (Real.Gamma_pos_of_pos (by linarith [hp j])) (Real.Gamma_pos_of_pos ha)
  have hD_eq : ∀ x, mathcalD f p q (lambdaTheta p q (2 - b)) x =
      Cp * mathcalU a b p q (tricomiLambdaStar a b p q) x := by
    intro x
    rw [mathcalD_tricomi_eq_mul_mathcalU ha hp hq,
      lambdaTheta_two_sub_b_mul_eq_tricomiLambdaStar]
  have hcmL : TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ -mathcalU a b p q (tricomiLambdaStar a b p q) x) := by
    refine (hcmD.smul (inv_nonneg.mpr hCp_pos.le)).congr fun x _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, hD_eq]
    field_simp [hCp_pos.ne']
  have hltL : ∀ x > 0, (∏ j, tricomiU (a + p j) (b + p j) x / tricomiU (a + q j) (b + q j) x) <
      tricomiLambdaStar a b p q := by
    intro x hx
    have hneg : Cp * mathcalU a b p q (tricomiLambdaStar a b p q) x < 0 := hD_eq x ▸ hnegD x hx
    have hU_neg : mathcalU a b p q (tricomiLambdaStar a b p q) x < 0 :=
      neg_pos.mp (pos_of_mul_pos_right
        (show 0 < Cp * (-mathcalU a b p q (tricomiLambdaStar a b p q) x) by linarith) hCp_pos.le)
    have hq_pos : 0 < ∏ j, tricomiU (a + q j) (b + q j) x :=
      Finset.prod_pos fun j _ ↦ tricomiU_pos (by linarith [hq j]) (b + q j) hx
    rw [Finset.prod_div_distrib, div_lt_iff₀ hq_pos]
    rw [mathcalU_def, sub_lt_zero] at hU_neg
    exact hU_neg
  refine ⟨⟨fun hcm ↦ ?_, fun hrho ↦ ?_⟩, hltL⟩
  · have hlim := tendsto_prod_tricomiU_div_nhdsGT hp_max hq_max hpq.1.2.2.2
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hnn := hcm.nonneg hx
    have hq_pos : 0 < ∏ j, tricomiU (a + q j) (b + q j) x :=
      Finset.prod_pos fun j _ ↦ tricomiU_pos (by linarith [hq j]) (b + q j) hx
    rw [Finset.prod_div_distrib, div_le_iff₀ hq_pos]
    rw [mathcalU_def] at hnn
    linarith
  · have hprod_cm : TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ ∏ j, tricomiU (a + q j) (b + q j) x) :=
      TauCeti.IsCompletelyMonotoneOnIoi.prod fun j _ ↦
        tricomiU_cm_Ioi (by linarith [hq j]) (b + q j)
    refine (hcmL.add (hprod_cm.smul (sub_nonneg.mpr hrho))).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mathcalU_def]
    ring

/-! ### Section 4: Parameter log-convexity and log-concavity -/

private lemma continuousOn_tricomi_integral_shift (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousOn
      (fun p : ℝ ↦
        ∫ t in Ioi (0 : ℝ), t ^ (a + p - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t)))
      (Ioi (-a)) := by
  intro p₀ (hp₀ : -a < p₀)
  refine ContinuousAt.continuousWithinAt ?_
  set δ : ℝ := (a + p₀) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set r₀ : ℝ := p₀ - δ
  set r₁ : ℝ := p₀ + δ
  have hr₀ : 0 < a + r₀ := by dsimp [r₀, δ]; linarith
  have hr₁ : 0 < a + r₁ := by dsimp [r₁, δ]; linarith
  let bound : ℝ → ℝ := fun t ↦
    t ^ (a + r₀ - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t)) +
      t ^ (a + r₁ - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t))
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_rpow_one_add_rpow_exp hr₀ hx).add
      (integrableOn_rpow_one_add_rpow_exp hr₁ hx)
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun p ↦ ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((ContinuousOn.rpow_const continuousOn_id fun _ (ht : 0 < _) ↦ Or.inl ht.ne').mul
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun _ (ht : 0 < _) ↦
        Or.inl (by dsimp; linarith))).mul (by fun_prop)
  · filter_upwards [Ioo_mem_nhds (show r₀ < p₀ by dsimp [r₀]; linarith)
      (show p₀ < r₁ by dsimp [r₁]; linarith)] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have h1t_pos : 0 < 1 + t := by linarith
    have h1t_nn : 0 ≤ (1 + t) ^ (b - a - 1) * Real.exp (-(x * t)) :=
      mul_nonneg (Real.rpow_nonneg h1t_pos.le _) (Real.exp_pos _).le
    have hnn : 0 ≤ t ^ (a + p - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg h1t_pos.le _))
        (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp only [bound]
    have hr0_nn : 0 ≤ t ^ (a + r₀ - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg h1t_pos.le _))
        (Real.exp_pos _).le
    have hr1_nn : 0 ≤ t ^ (a + r₁ - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg h1t_pos.le _))
        (Real.exp_pos _).le
    rcases le_or_gt t 1 with ht1 | ht1
    · have hle : t ^ (a + p - 1) ≤ t ^ (a + r₀ - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [hp.1])
      have hm := mul_le_mul_of_nonneg_right hle h1t_nn
      linarith
    · have hle : t ^ (a + p - 1) ≤ t ^ (a + r₁ - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [hp.2])
      have hm := mul_le_mul_of_nonneg_right hle h1t_nn
      linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hcont : Continuous
        (fun p : ℝ ↦ t ^ (a + p - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t))) := by
      have hrp : Continuous (fun p : ℝ ↦ t ^ (a + p - 1)) :=
        (Real.continuous_const_rpow ht.ne').comp (by fun_prop)
      exact (hrp.mul continuous_const).mul continuous_const
    exact hcont.continuousAt

/-- Continuity of `p ↦ tricomiU (a + p) (b + p) x` on `(-a, ∞)` for fixed `x > 0`. -/
theorem continuousOn_tricomiU_shift (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun p : ℝ ↦ tricomiU (a + p) (b + p) x) (Ioi (-a)) := by
  have hinv : Continuous (fun p : ℝ ↦ (Real.Gamma (a + p))⁻¹) :=
    Real.continuous_inv_Gamma.comp (continuous_const.add continuous_id)
  refine (hinv.continuousOn.mul (continuousOn_tricomi_integral_shift a b hx)).congr
    fun p _ ↦ ?_
  simp only [Pi.mul_apply]
  rw [tricomiU_eq_inv_gamma_mul_integral]
  have hsub : b + p - (a + p) - 1 = b - a - 1 := by ring
  rw [hsub]

private lemma strictAntitoneMajorized_midpoint_pair {p₁ p₂ : ℝ} (hne : p₁ ≠ p₂) :
    StrictAntitoneMajorized ![(p₁ + p₂) / 2, (p₁ + p₂) / 2] ![max p₁ p₂, min p₁ p₂] := by
  refine ⟨antitoneMajorized_fin2_iff.mpr ?_, fun h ↦ ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le]
      exact ⟨by linarith, le_rfl, by linarith, by ring⟩
    · rw [max_eq_left hgt.le, min_eq_right hgt.le]
      exact ⟨by linarith, le_rfl, by linarith, by ring⟩
  · have h0 := congr_fun h 0
    simp only [Matrix.cons_val_zero] at h0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le] at h0; linarith
    · rw [max_eq_left hgt.le] at h0; linarith

private lemma prod_max_min_pair (g : ℝ → ℝ) (p₁ p₂ : ℝ) :
    (∏ j : Fin 2, g (![max p₁ p₂, min p₁ p₂] j)) = g p₁ * g p₂ := by
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases le_total p₁ p₂ with hle | hle
  · rw [max_eq_right hle, min_eq_left hle, mul_comm]
  · rw [max_eq_left hle, min_eq_right hle]

/-- For `a > 0`, `a - b + 1 > 0`, and `x > 0`, `p ↦ tricomiU (a + p) (b + p) x` is strictly
log-convex on `(-a, ∞)`. -/
theorem strictLogConvexOnSet_tricomiU {a b : ℝ} (ha : 0 < a) (hab : 0 < a - b + 1)
    {x : ℝ} (hx : 0 < x) :
    StrictLogConvexOnSet (Ioi (-a)) (fun p ↦ tricomiU (a + p) (b + p) x) := by
  refine strictLogConvexOnSet_of_midpoint (convex_Ioi (-a))
    (fun p (hp : -a < p) ↦ tricomiU_pos (by linarith) (b + p) hx)
    (continuousOn_tricomiU_shift a b hx) fun p₁ (hp₁ : -a < p₁) p₂ (hp₂ : -a < p₂) hne ↦ ?_
  set pv : Fin 2 → ℝ := ![(p₁ + p₂) / 2, (p₁ + p₂) / 2]
  set qv : Fin 2 → ℝ := ![max p₁ p₂, min p₁ p₂]
  have hpv : ∀ j, -a < pv j := fun j ↦ by fin_cases j <;> (simp [pv]; linarith)
  have hqv : ∀ j, -a < qv j := fun j ↦ by
    fin_cases j <;> simp [qv, hp₁, hp₂]
  have hlt := (prop_tricomi_part2_pos ha hab le_rfl hpv hqv
    (strictAntitoneMajorized_midpoint_pair hne) 1).2 x hx
  have hden_pos : 0 < ∏ j, tricomiU (a + qv j) (b + qv j) x :=
    Finset.prod_pos fun j _ ↦ tricomiU_pos (by linarith [hqv j]) (b + qv j) hx
  rw [Finset.prod_div_distrib, div_lt_one hden_pos,
    prod_max_min_pair (fun r ↦ tricomiU (a + r) (b + r) x) p₁ p₂, Fin.prod_univ_two] at hlt
  simpa [pv, sq] using hlt

/-- For `a > 0`, `a - b + 1 < 0`, and `x > 0`, `p ↦ tricomiU (a + p) (b + p) x` is strictly
log-concave on `(-a, ∞)`. -/
theorem strictLogConcaveOnSet_tricomiU {a b : ℝ} (ha : 0 < a) (hab : a - b + 1 < 0)
    {x : ℝ} (hx : 0 < x) :
    StrictLogConcaveOnSet (Ioi (-a)) (fun p ↦ tricomiU (a + p) (b + p) x) := by
  refine strictLogConcaveOnSet_of_midpoint (convex_Ioi (-a))
    (fun p (hp : -a < p) ↦ tricomiU_pos (by linarith) (b + p) hx)
    (continuousOn_tricomiU_shift a b hx) fun p₁ (hp₁ : -a < p₁) p₂ (hp₂ : -a < p₂) hne ↦ ?_
  set pv : Fin 2 → ℝ := ![(p₁ + p₂) / 2, (p₁ + p₂) / 2]
  set qv : Fin 2 → ℝ := ![max p₁ p₂, min p₁ p₂]
  have hpv : ∀ j, -a < pv j := fun j ↦ by fin_cases j <;> (simp [pv]; linarith)
  have hqv : ∀ j, -a < qv j := fun j ↦ by
    fin_cases j <;> simp [qv, hp₁, hp₂]
  have hgt := (prop_tricomi_part2_neg ha hab le_rfl hpv hqv
    (strictAntitoneMajorized_midpoint_pair hne) 1).2 x hx
  have hden_pos : 0 < ∏ j, tricomiU (a + qv j) (b + qv j) x :=
    Finset.prod_pos fun j _ ↦ tricomiU_pos (by linarith [hqv j]) (b + qv j) hx
  rw [Finset.prod_div_distrib, one_lt_div hden_pos,
    prod_max_min_pair (fun r ↦ tricomiU (a + r) (b + r) x) p₁ p₂, Fin.prod_univ_two] at hgt
  simpa [pv, sq] using hgt

private lemma continuousOn_gamma_div_gamma_mul_tricomiU (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousOn
      (fun p : ℝ ↦ (Real.Gamma (a + p) / Real.Gamma (b + p - 1)) * tricomiU (a + p) (b + p) x)
      (Ioi (max (-a) (1 - b))) := by
  have hinv : Continuous (fun p : ℝ ↦ (Real.Gamma (b + p - 1))⁻¹) :=
    Real.continuous_inv_Gamma.comp ((continuous_const.add continuous_id).sub continuous_const)
  have hint : ContinuousOn
      (fun p : ℝ ↦
        ∫ t in Ioi (0 : ℝ), t ^ (a + p - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t)))
      (Ioi (max (-a) (1 - b))) :=
    (continuousOn_tricomi_integral_shift a b hx).mono
      (Ioi_subset_Ioi (le_max_left (-a) (1 - b)))
  refine (hinv.continuousOn.mul hint).congr fun p (hp : max (-a) (1 - b) < p) ↦ ?_
  simp only [Pi.mul_apply]
  have hap : 0 < a + p := by linarith [le_max_left (-a) (1 - b)]
  have hga : Real.Gamma (a + p) ≠ 0 := (Real.Gamma_pos_of_pos hap).ne'
  rw [tricomiU_eq_inv_gamma_mul_integral]
  have hsub : b + p - (a + p) - 1 = b - a - 1 := by ring
  rw [hsub]
  set I : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (a + p - 1) * (1 + t) ^ (b - a - 1) * Real.exp (-(x * t))
  field_simp [hga]

/-- For `a > 0`, `a - b + 1 > 0`, and `x > 0`,
`p ↦ (Γ(a + p) / Γ(b + p - 1)) * tricomiU (a + p) (b + p) x` is strictly log-concave on the
sharp domain `(max (-a) (1 - b), ∞)`. -/
theorem strictLogConcaveOnSet_gamma_div_gamma_mul_tricomiU {a b : ℝ} (ha : 0 < a)
    (hab : 0 < a - b + 1) {x : ℝ} (hx : 0 < x) :
    StrictLogConcaveOnSet (Ioi (max (-a) (1 - b)))
      (fun p ↦ (Real.Gamma (a + p) / Real.Gamma (b + p - 1)) * tricomiU (a + p) (b + p) x) := by
  set g : ℝ → ℝ := fun p ↦
    (Real.Gamma (a + p) / Real.Gamma (b + p - 1)) * tricomiU (a + p) (b + p) x
  have hg_pos : ∀ p ∈ Ioi (max (-a) (1 - b)), 0 < g p := by
    intro p (hp : max (-a) (1 - b) < p)
    have hap : 0 < a + p := by linarith [le_max_left (-a) (1 - b)]
    have hbp : 0 < b + p - 1 := by linarith [le_max_right (-a) (1 - b)]
    exact mul_pos (div_pos (Real.Gamma_pos_of_pos hap) (Real.Gamma_pos_of_pos hbp))
      (tricomiU_pos hap (b + p) hx)
  refine strictLogConcaveOnSet_of_midpoint (convex_Ioi _) hg_pos
    (continuousOn_gamma_div_gamma_mul_tricomiU a b hx)
    fun p₁ (hp₁ : max (-a) (1 - b) < p₁) p₂ (hp₂ : max (-a) (1 - b) < p₂) hne ↦ ?_
  set pv : Fin 2 → ℝ := ![(p₁ + p₂) / 2, (p₁ + p₂) / 2]
  set qv : Fin 2 → ℝ := ![max p₁ p₂, min p₁ p₂]
  have hm : max (-a) (1 - b) < (p₁ + p₂) / 2 := by linarith
  have hpv : ∀ j, max (-a) (1 - b) < pv j := fun j ↦ by fin_cases j <;> exact hm
  have hqv : ∀ j, max (-a) (1 - b) < qv j := fun j ↦ by
    fin_cases j <;> simp [qv, hp₁, hp₂]
  have hgt := (prop_tricomi_part1_pos ha hab le_rfl hpv hqv
    (strictAntitoneMajorized_midpoint_pair hne) 0).2 x hx
  have hqU_pos : 0 < ∏ j, tricomiU (a + qv j) (b + qv j) x :=
    Finset.prod_pos fun j _ ↦ tricomiU_pos
      (by linarith [(le_max_left (-a) (1 - b)).trans_lt (hqv j)]) (b + qv j) hx
  rw [Finset.prod_div_distrib, lt_div_iff₀ hqU_pos] at hgt
  set C : ℝ := ∏ j, Real.Gamma (b + pv j - 1) / Real.Gamma (a + pv j)
  have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦ div_pos
    (Real.Gamma_pos_of_pos (by linarith [(le_max_right (-a) (1 - b)).trans_lt (hpv j)]))
    (Real.Gamma_pos_of_pos (by linarith [(le_max_left (-a) (1 - b)).trans_lt (hpv j)]))
  have hlhs : C * (∏ j, g (qv j)) =
      tricomiLambdaStar a b pv qv * (∏ j, tricomiU (a + qv j) (b + qv j) x) := by
    dsimp only [C, g]
    rw [tricomiLambdaStar_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hrhs : C * (∏ j, g (pv j)) = ∏ j, tricomiU (a + pv j) (b + pv j) x := by
    dsimp only [C, g]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : Real.Gamma (b + pv j - 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [(le_max_right (-a) (1 - b)).trans_lt (hpv j)])).ne'
    have h2 : Real.Gamma (a + pv j) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [(le_max_left (-a) (1 - b)).trans_lt (hpv j)])).ne'
    field_simp [h1, h2]
  rw [← hlhs, ← hrhs] at hgt
  have hlt_prod : (∏ j, g (qv j)) < ∏ j, g (pv j) := lt_of_mul_lt_mul_left hgt hC_pos.le
  rw [prod_max_min_pair g p₁ p₂, Fin.prod_univ_two] at hlt_prod
  simpa [pv, sq] using hlt_prod

/-- For `a > 0`, `a - b + 1 < 0`, and `x > 0`,
`p ↦ (Γ(a + p) / Γ(b + p - 1)) * tricomiU (a + p) (b + p) x` is strictly log-convex on `(-a, ∞)`.
-/
theorem strictLogConvexOnSet_gamma_div_gamma_mul_tricomiU {a b : ℝ} (ha : 0 < a)
    (hab : a - b + 1 < 0) {x : ℝ} (hx : 0 < x) :
    StrictLogConvexOnSet (Ioi (-a))
      (fun p ↦ (Real.Gamma (a + p) / Real.Gamma (b + p - 1)) * tricomiU (a + p) (b + p) x) := by
  set g : ℝ → ℝ := fun p ↦
    (Real.Gamma (a + p) / Real.Gamma (b + p - 1)) * tricomiU (a + p) (b + p) x
  have hmax : max (-a) (1 - b) = -a := max_eq_left (by linarith)
  have hg_pos : ∀ p ∈ Ioi (-a), 0 < g p := by
    intro p (hp : -a < p)
    exact mul_pos
      (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
      (tricomiU_pos (by linarith) (b + p) hx)
  have hg_cont : ContinuousOn g (Ioi (-a)) :=
    hmax ▸ continuousOn_gamma_div_gamma_mul_tricomiU a b hx
  refine strictLogConvexOnSet_of_midpoint (convex_Ioi (-a)) hg_pos hg_cont
    fun p₁ (hp₁ : -a < p₁) p₂ (hp₂ : -a < p₂) hne ↦ ?_
  set pv : Fin 2 → ℝ := ![(p₁ + p₂) / 2, (p₁ + p₂) / 2]
  set qv : Fin 2 → ℝ := ![max p₁ p₂, min p₁ p₂]
  have hpv : ∀ j, -a < pv j := fun j ↦ by fin_cases j <;> (simp [pv]; linarith)
  have hqv : ∀ j, -a < qv j := fun j ↦ by fin_cases j <;> simp [qv, hp₁, hp₂]
  have hlt := (prop_tricomi_part1_neg ha hab le_rfl hpv hqv
    (strictAntitoneMajorized_midpoint_pair hne) 0).2 x hx
  have hqU_pos : 0 < ∏ j, tricomiU (a + qv j) (b + qv j) x :=
    Finset.prod_pos fun j _ ↦ tricomiU_pos (by linarith [hqv j]) (b + qv j) hx
  rw [Finset.prod_div_distrib, div_lt_iff₀ hqU_pos] at hlt
  set C : ℝ := ∏ j, Real.Gamma (b + pv j - 1) / Real.Gamma (a + pv j)
  have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦ div_pos
    (Real.Gamma_pos_of_pos (by linarith [hpv j]))
    (Real.Gamma_pos_of_pos (by linarith [hpv j]))
  have hlhs : C * (∏ j, g (qv j)) =
      tricomiLambdaStar a b pv qv * (∏ j, tricomiU (a + qv j) (b + qv j) x) := by
    dsimp only [C, g]
    rw [tricomiLambdaStar_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hrhs : C * (∏ j, g (pv j)) = ∏ j, tricomiU (a + pv j) (b + pv j) x := by
    dsimp only [C, g]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : Real.Gamma (b + pv j - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hpv j])).ne'
    have h2 : Real.Gamma (a + pv j) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hpv j])).ne'
    field_simp [h1, h2]
  rw [← hlhs, ← hrhs] at hlt
  have hlt_prod : (∏ j, g (pv j)) < ∏ j, g (qv j) := lt_of_mul_lt_mul_left hlt hC_pos.le
  rw [prod_max_min_pair g p₁ p₂, Fin.prod_univ_two] at hlt_prod
  simpa [pv, sq] using hlt_prod

/-! ### Section 5: Counterexamples on `(-a, ∞)` when `a - b + 1 > 0` -/

/-- Counterexample on `(-a, ∞)` when `a - b + 1 > 0`: at `a = 3`, `b = 2` (`a > 0`, `b > 1`,
`a - b + 1 = 2 > 0`), `p = ![-3/2, -3/2] ∈ (-3, ∞)^2`, and `q = ![-1/2, -5/2] ∈ (-3, ∞)^2`,
`StrictAntitoneMajorized p q` holds and `tricomiLambdaStar 3 2 p q = 9`, yet at `x = 1` the
ratio is strictly below `1 < 9`, refuting both the lower bound `tricomiLambdaStar < ratio` and
complete monotonicity of `mathcalU 3 2 p q (tricomiLambdaStar 3 2 p q)` on `(0, ∞)`. -/
theorem not_prop_tricomi_part1_on_Ioi_neg_a :
    let a : ℝ := 3
    let b : ℝ := 2
    let p : Fin 2 → ℝ := ![-3 / 2, -3 / 2]
    let q : Fin 2 → ℝ := ![-1 / 2, -5 / 2]
    0 < a ∧ 1 < b ∧ 0 < a - b + 1 ∧
      (∀ j, -a < p j) ∧ (∀ j, -a < q j) ∧ StrictAntitoneMajorized p q ∧
      tricomiLambdaStar a b p q = 9 ∧
      ¬ (tricomiLambdaStar a b p q <
          ∏ j, tricomiU (a + p j) (b + p j) 1 / tricomiU (a + q j) (b + q j) 1) ∧
      ¬ TauCeti.IsCompletelyMonotoneOnIoi (mathcalU a b p q (tricomiLambdaStar a b p q)) := by
  dsimp only
  set p : Fin 2 → ℝ := ![-3 / 2, -3 / 2]
  set q : Fin 2 → ℝ := ![-1 / 2, -5 / 2]
  have hp : ∀ j, -(3 : ℝ) < p j := fun j ↦ by fin_cases j <;> (simp [p]; norm_num)
  have hq : ∀ j, -(3 : ℝ) < q j := fun j ↦ by fin_cases j <;> (simp [q]; norm_num)
  have hpq : StrictAntitoneMajorized p q := by
    refine ⟨antitoneMajorized_fin2_iff.mpr ?_, fun h ↦ ?_⟩
    · simp [p, q]; norm_num
    · have h0 := congr_fun h 0; simp [p, q] at h0
  have hg_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg0 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := hg_pos.ne'
  have hg32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.Gamma (1 / 2) := by
    simpa [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num] using
      Real.Gamma_add_one (s := 1 / 2) (by norm_num)
  have hg52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4) * Real.Gamma (1 / 2) := by
    have h := Real.Gamma_add_one (s := 3 / 2) (by norm_num)
    rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, hg32] at h
    linarith
  have hgm12 : Real.Gamma (-1 / 2 : ℝ) = -2 * Real.Gamma (1 / 2) := by
    have h := Real.Gamma_add_one (s := -1 / 2) (by norm_num)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
    linarith
  have hgm32 : Real.Gamma (-3 / 2 : ℝ) = (4 / 3) * Real.Gamma (1 / 2) := by
    have h := Real.Gamma_add_one (s := -3 / 2) (by norm_num)
    rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num, hgm12] at h
    linarith
  have hlam : tricomiLambdaStar 3 2 p q = 9 := by
    rw [tricomiLambdaStar_def, Fin.prod_univ_two]
    simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (2 : ℝ) + -3 / 2 - 1 = -1 / 2 by norm_num,
      show (3 : ℝ) + -1 / 2 = 5 / 2 by norm_num,
      show (2 : ℝ) + -1 / 2 - 1 = 1 / 2 by norm_num,
      show (3 : ℝ) + -3 / 2 = 3 / 2 by norm_num,
      show (3 : ℝ) + -5 / 2 = 1 / 2 by norm_num,
      show (2 : ℝ) + -5 / 2 - 1 = -3 / 2 by norm_num,
      hg32, hg52, hgm12, hgm32]
    field_simp [hg0]
    ring
  have hlt1 : (∏ j, tricomiU (3 + p j) (2 + p j) 1 / tricomiU (3 + q j) (2 + q j) 1) < 1 :=
    (prop_tricomi_part2_pos (by norm_num) (by norm_num) le_rfl hp hq hpq 1).2 1 zero_lt_one
  refine ⟨by norm_num, by norm_num, by norm_num, hp, hq, hpq, hlam, ?_, ?_⟩
  · rw [hlam]; linarith
  · intro hcm
    have hnn := hcm.nonneg zero_lt_one
    have hq_pos : 0 < ∏ j, tricomiU (3 + q j) (2 + q j) 1 :=
      Finset.prod_pos fun j _ ↦ tricomiU_pos (by linarith [hq j]) (2 + q j) zero_lt_one
    rw [Finset.prod_div_distrib, div_lt_one hq_pos] at hlt1
    rw [mathcalU_def, hlam] at hnn
    nlinarith

/-- Counterexample to log-concavity on `(-a, ∞)` when `a - b + 1 > 0`: at `a = 3`, `b = 2`
(`a > 0`, `b > 1`, `a - b + 1 = 2 > 0`), `x = 1 > 0`, and `p = -3 / 2 ∈ (-3, ∞)`,
`(Γ(3 + p) / Γ(2 + p - 1)) * U(3 + p, 2 + p, 1) < 0`, so the function is not positive (hence
not `Convex.LogConcaveOn`) on `(-3, ∞)`. -/
theorem not_cor_tricomi_part1_on_Ioi_neg_a :
    let a : ℝ := 3
    let b : ℝ := 2
    0 < a ∧ 1 < b ∧ 0 < a - b + 1 ∧ (-3 / 2 : ℝ) ∈ Ioi (-a) ∧
      (Real.Gamma (a + (-3 / 2)) / Real.Gamma (b + (-3 / 2) - 1)) *
        tricomiU (a + (-3 / 2)) (b + (-3 / 2)) 1 < 0 ∧
      ¬ Convex.LogConcaveOn (Ioi (-a))
        (fun p ↦ (Real.Gamma (a + p) / Real.Gamma (b + p - 1)) * tricomiU (a + p) (b + p) 1) := by
  dsimp only
  have hp_mem : (-3 / 2 : ℝ) ∈ Ioi (-(3 : ℝ)) := by simp; norm_num
  have hg12 : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg32 : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hgm12 : Real.Gamma (-1 / 2 : ℝ) < 0 := by
    have h := Real.Gamma_add_one (s := -1 / 2) (by norm_num)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
    linarith
  have hU_pos : 0 < tricomiU (3 / 2) (1 / 2) 1 :=
    tricomiU_pos (by norm_num) _ zero_lt_one
  have hval_neg :
      (Real.Gamma (3 + (-3 / 2)) / Real.Gamma (2 + (-3 / 2) - 1)) *
        tricomiU (3 + (-3 / 2)) (2 + (-3 / 2)) 1 < 0 := by
    rw [show (3 : ℝ) + (-3 / 2) = 3 / 2 by norm_num,
      show (2 : ℝ) + (-3 / 2) - 1 = -1 / 2 by norm_num,
      show (2 : ℝ) + (-3 / 2) = 1 / 2 by norm_num]
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hg32 hgm12) hU_pos
  refine ⟨by norm_num, by norm_num, by norm_num, hp_mem, hval_neg, fun hlc ↦ ?_⟩
  linarith [hlc.pos hp_mem]

end Papers.arxiv_2507_10954
