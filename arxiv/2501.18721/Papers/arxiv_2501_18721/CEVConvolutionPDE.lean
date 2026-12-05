module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_18721.CEVConvolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# CEV Convolution PDE Verification (`\eqref{SolE}`)

Formalization of the forward-time extension `cevConvolutionCauchy` of `\eqref{SolE}` and the
classical verification that `cevConvolutionSol σ α Φ` solves the forward zero-rate CEV PDE on
$(0, \infty) \times (0, \infty)$ for $\alpha \ne 1$ and continuous linearly growing initial data
$\Phi$, via differentiation under the Feller integral representation. Corresponds to Section 2
(`main.tex` L265--269) of Ekaterina A. Ladykova and Olga S. Rozanova, *On non-uniqueness in the
option valuation problem* (`arXiv:2501.18721v1`).

## Main declarations

- `Papers.arxiv_2501_18721.cevConvolutionCauchy`: forward-time Cauchy extension of
  `\eqref{SolE}`.
- `Papers.arxiv_2501_18721.fellerNormBessel`,
  `Papers.arxiv_2501_18721.fellerSwapPref`,
  `Papers.arxiv_2501_18721.fellerFundSol_swap_eq_fellerNormBessel`: normalized modified Bessel
  representation of the swapped Feller fundamental kernel.
- `Papers.arxiv_2501_18721.cevConvolutionSol_eq_fellerIntegral`: Feller coordinate integral
  representation of `cevConvolutionSol`.
- `Papers.arxiv_2501_18721.cevConvolutionSol_solvesCEVPDEOn`: classical PDE verification for
  `cevConvolutionSol` ($\alpha \ne 1$).

## Source correspondence

- `\eqref{SolE}` (Section 2, `main.tex` L265--269):
  `Papers.arxiv_2501_18721.cevConvolutionCauchy`,
  `Papers.arxiv_2501_18721.cevConvolutionSol_solvesCEVPDEOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter MeasureTheory Set

/-- Forward-time Cauchy extension of the CEV convolution solution `\eqref{SolE}`, equal to
$\Phi(x)$ for $t \le 0$ and `cevConvolutionSol σ α Φ t x` for $t > 0$. -/
def cevConvolutionCauchy (σ α : ℝ) (Φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if t ≤ 0 then Φ x else cevConvolutionSol σ α Φ t x

/-- Unfolding formula for `cevConvolutionCauchy`. -/
theorem cevConvolutionCauchy_def (σ α : ℝ) (Φ : ℝ → ℝ) (t x : ℝ) :
    cevConvolutionCauchy σ α Φ t x =
      if t ≤ 0 then Φ x else cevConvolutionSol σ α Φ t x := by rfl

/-- Simp/grind unfolding formula for `cevConvolutionCauchy`. -/
@[simp, grind =]
theorem cevConvolutionCauchy_apply (σ α : ℝ) (Φ : ℝ → ℝ) (t x : ℝ) :
    cevConvolutionCauchy σ α Φ t x =
      if t ≤ 0 then Φ x else cevConvolutionSol σ α Φ t x := by rfl

/-- Evaluation of `cevConvolutionCauchy` for $t \le 0$. -/
theorem cevConvolutionCauchy_of_nonpos (σ α : ℝ) (Φ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    cevConvolutionCauchy σ α Φ t x = Φ x := by simp [ht]

/-- Evaluation of `cevConvolutionCauchy` for $t > 0$. -/
theorem cevConvolutionCauchy_of_pos (σ α : ℝ) (Φ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    cevConvolutionCauchy σ α Φ t x = cevConvolutionSol σ α Φ t x := by simp [not_le.mpr ht]

/-- If $|\Phi(\eta)| \le A + B\eta$ for all $\eta > 0$, then necessarily $A \ge 0$ and $B \ge 0$. -/
theorem nonneg_of_abs_le_linear_sub {Φ : ℝ → ℝ} {A B : ℝ}
    (hΦ : ∀ η > 0, |Φ η| ≤ A + B * η) : 0 ≤ A ∧ 0 ≤ B := by
  have hB : 0 ≤ B := by
    by_contra hlt; push Not at hlt
    have h1 := (abs_nonneg (Φ ((|A| + 1) / (-B)))).trans
      (hΦ _ (div_pos (by positivity) (neg_pos.mpr hlt)))
    have h2 : B * ((|A| + 1) / (-B)) = -(|A| + 1) := by field_simp [hlt.ne]
    linarith [le_abs_self A]
  refine ⟨?_, hB⟩
  by_contra hlt; push Not at hlt
  rcases eq_or_lt_of_le hB with rfl | hBp
  · linarith [(abs_nonneg (Φ 1)).trans (hΦ 1 one_pos)]
  · have h1 := (abs_nonneg (Φ ((-A) / (2 * B)))).trans
      (hΦ _ (div_pos (neg_pos.mpr hlt) (by positivity)))
    have h2 : B * ((-A) / (2 * B)) = (-A) / 2 := by field_simp [hBp.ne']
    linarith

/-- For $r \ge 0$ and $a > 0$, $\xi \mapsto \xi^r e^{-\xi/a}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_rpow_mul_exp_neg_div {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    IntegrableOn (fun ξ : ℝ ↦ ξ ^ r * Real.exp (-ξ / a)) (Set.Ioi 0) := by
  have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ Real.exp (-x) * x ^ ((r + 1) - 1)) 0 (inv_pos.mpr ha)).mpr
    (by simpa only [mul_zero] using Real.GammaIntegral_convergent (by linarith : 0 < r + 1))
  refine IntegrableOn.congr_fun (hcomp.const_mul (a ^ r))
    (fun ξ (hξ : 0 < ξ) ↦ ?_) measurableSet_Ioi
  rw [add_sub_cancel_right, Real.mul_rpow (inv_pos.mpr ha).le hξ.le, mul_left_comm (a ^ r),
    ← mul_assoc (a ^ r), ← Real.mul_rpow ha.le (inv_pos.mpr ha).le, mul_inv_cancel₀ ha.ne',
    Real.one_rpow, one_mul, div_eq_mul_inv, mul_comm a⁻¹]; ring

private lemma integrableOn_feller_dom (A B' p q c₀ c₁ c₂ a : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < a) :
    IntegrableOn (fun ξ : ℝ ↦
        (A * ξ ^ q + B' * ξ ^ p) * (c₀ + c₁ * ξ + c₂ * ξ ^ 2) * Real.exp (-ξ / a))
      (Set.Ioi 0) := by
  have hint := (((((integrableOn_rpow_mul_exp_neg_div hq ha).const_mul (A * c₀)).add
    ((integrableOn_rpow_mul_exp_neg_div (by linarith : 0 ≤ q + 1) ha).const_mul (A * c₁))).add
    ((integrableOn_rpow_mul_exp_neg_div (by linarith : 0 ≤ q + 2) ha).const_mul (A * c₂))).add
    ((integrableOn_rpow_mul_exp_neg_div hp ha).const_mul (B' * c₀))).add
    (((integrableOn_rpow_mul_exp_neg_div (by linarith : 0 ≤ p + 1) ha).const_mul (B' * c₁)).add
    ((integrableOn_rpow_mul_exp_neg_div (by linarith : 0 ≤ p + 2) ha).const_mul (B' * c₂)))
  refine IntegrableOn.congr_fun hint (fun ξ (hξ : 0 < ξ) ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply]
  rw [show ξ ^ (q + 1) = ξ ^ q * ξ by rw [Real.rpow_add hξ, Real.rpow_one],
    show ξ ^ (q + 2) = ξ ^ q * ξ ^ 2 by rw [Real.rpow_add hξ, Real.rpow_two],
    show ξ ^ (p + 1) = ξ ^ p * ξ by rw [Real.rpow_add hξ, Real.rpow_one],
    show ξ ^ (p + 2) = ξ ^ p * ξ ^ 2 by rw [Real.rpow_add hξ, Real.rpow_two]]; ring

private lemma exp_feller_box_le {t₁ t₂ y₂ t y ξ : ℝ}
    (ht₁ : 0 < t₁) (htt₁ : t₁ ≤ t) (htt₂ : t ≤ t₂) (hy : 0 < y) (hyy₂ : y ≤ y₂) (hξ : 0 < ξ) :
    Real.exp (-(y + ξ) / (2 * t) + Real.sqrt (y * ξ) / t) ≤
      Real.exp (y₂ / t₁) * Real.exp (-ξ / (4 * t₂)) := by
  have hy₂ : 0 ≤ y₂ := hy.le.trans hyy₂
  have hsq2 : Real.sqrt (y₂ * ξ) ≤ ξ / 4 + y₂ := by
    have hnn : 0 ≤ (Real.sqrt ξ / 2 - Real.sqrt y₂) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (y₂ * ξ) = Real.sqrt y₂ * Real.sqrt ξ := Real.sqrt_mul hy₂ ξ
    nlinarith [Real.sq_sqrt hξ.le, Real.sq_sqrt hy₂]
  have hsq1 : Real.sqrt (y * ξ) ≤ Real.sqrt (y₂ * ξ) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hyy₂ hξ.le)
  have h1 : -ξ / (4 * t) ≤ -ξ / (4 * t₂) := by
    rw [neg_div, neg_div, neg_le_neg_iff]; have := ht₁.trans_le htt₁; gcongr
  have h2 : y₂ / t ≤ y₂ / t₁ := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (inv_anti₀ ht₁ htt₁) hy₂
  rw [← Real.exp_add, Real.exp_le_exp]
  calc -(y + ξ) / (2 * t) + Real.sqrt (y * ξ) / t
      ≤ -(0 + ξ) / (2 * t) + (ξ / 4 + y₂) / t := by
        have := ht₁.trans_le htt₁; gcongr; exact hsq1.trans hsq2
    _ = -ξ / (4 * t) + y₂ / t := by ring
    _ ≤ y₂ / t₁ + -ξ / (4 * t₂) := by linarith

/-- Normalized modified Bessel function $(z / 2)^{-m} I_m(z)$. -/
def fellerNormBessel (m z : ℝ) : ℝ := (z / 2) ^ (-m) * Real.besselI m z

/-- Unfolding formula for `fellerNormBessel`. -/
theorem fellerNormBessel_def (m z : ℝ) :
    fellerNormBessel m z = (z / 2) ^ (-m) * Real.besselI m z := by rfl

/-- Simp/grind unfolding formula for `fellerNormBessel`. -/
@[simp, grind =]
theorem fellerNormBessel_apply (m z : ℝ) :
    fellerNormBessel m z = (z / 2) ^ (-m) * Real.besselI m z := by rfl

/-- For $k \ge 0$ and $z > 0$, `fellerNormBessel k z ≥ 0`. -/
theorem fellerNormBessel_nonneg {k z : ℝ} (hk : 0 ≤ k) (hz : 0 < z) :
    0 ≤ fellerNormBessel k z :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.besselI_pos (by linarith) hz).le

/-- For $k \ge 0$ and $z > 0$, `fellerNormBessel k z ≤ Real.exp z / Real.Gamma (k + 1)`. -/
theorem fellerNormBessel_le {k z : ℝ} (hk : 0 ≤ k) (hz : 0 < z) :
    fellerNormBessel k z ≤ Real.exp z / Real.Gamma (k + 1) := by
  rw [fellerNormBessel, show Real.exp z / Real.Gamma (k + 1) =
      (z / 2) ^ (-k) * ((z / 2) ^ k * Real.exp z / Real.Gamma (k + 1)) by
    rw [← mul_div_assoc, ← mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel,
      Real.rpow_zero, one_mul]]
  exact mul_le_mul_of_nonneg_left (besselI_le_rpow_mul_exp hk hz.le) (by positivity)

private lemma hasDerivAt_fellerNormBessel (m : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fellerNormBessel m) ((z / 2) * fellerNormBessel (m + 1) z) z := by
  refine (Real.hasDerivAt_rpow_neg_mul_besselI m hz.ne').congr_deriv ?_
  have hpow : (z / 2) ^ (-m) = (z / 2) * (z / 2) ^ (-(m + 1)) := by
    rw [show -m = (1 : ℝ) + -(m + 1) by ring, Real.rpow_add (by positivity), Real.rpow_one]
  rw [fellerNormBessel, hpow]; ring

private lemma hasDerivAt_fellerNormBessel_space (k : ℝ) {t y ξ : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    HasDerivAt (fun u ↦ fellerNormBessel k (Real.sqrt (u * ξ) / t))
      ((ξ / (4 * t ^ 2)) * fellerNormBessel (k + 1) (Real.sqrt (y * ξ) / t)) y := by
  have hsq_ne : Real.sqrt (y * ξ) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hy hξ)).ne'
  have hsq : Real.sqrt (y * ξ) ^ 2 = y * ξ := Real.sq_sqrt (mul_pos hy hξ).le
  have hdz : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u * ξ) / t)
      (Real.sqrt (y * ξ) / (2 * t * y)) y := by
    refine (((Real.hasDerivAt_sqrt (mul_ne_zero hy.ne' hξ.ne')).comp y
      (((hasDerivAt_id' y).mul_const ξ).congr_deriv (by ring))).div_const t).congr_deriv ?_
    field_simp [hy.ne', ht.ne', hsq_ne]; nlinarith [hsq]
  refine ((hasDerivAt_fellerNormBessel k (div_pos (Real.sqrt_pos.mpr (mul_pos hy hξ)) ht)).comp y
    hdz).congr_deriv ?_
  calc _ = (Real.sqrt (y * ξ) ^ 2 / (4 * t ^ 2 * y)) *
          fellerNormBessel (k + 1) (Real.sqrt (y * ξ) / t) := by ring
    _ = _ := by rw [hsq]; field_simp [hy.ne', ht.ne']

private lemma hasDerivAt_fellerNormBessel_time (k : ℝ) {t y ξ : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    HasDerivAt (fun s ↦ fellerNormBessel k (Real.sqrt (y * ξ) / s))
      (-(y * ξ / (2 * t ^ 3)) * fellerNormBessel (k + 1) (Real.sqrt (y * ξ) / t)) t := by
  have hdz : HasDerivAt (fun s : ℝ ↦ Real.sqrt (y * ξ) / s) (-Real.sqrt (y * ξ) / t ^ 2) t :=
    (((hasDerivAt_inv ht.ne').const_mul (Real.sqrt (y * ξ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by field_simp [ht.ne'])
  refine ((hasDerivAt_fellerNormBessel k (div_pos (Real.sqrt_pos.mpr (mul_pos hy hξ)) ht)).comp t
    hdz).congr_deriv ?_
  calc _ = -(Real.sqrt (y * ξ) ^ 2 / (2 * t ^ 3)) *
          fellerNormBessel (k + 1) (Real.sqrt (y * ξ) / t) := by ring
    _ = _ := by rw [Real.sq_sqrt (mul_pos hy hξ).le]

/-- Prefactor in the normalized Bessel factorization of the swapped Feller fundamental kernel
`fellerFundSol α t ξ y`. -/
def fellerSwapPref (α t y ξ : ℝ) : ℝ :=
  2 ^ (-(|fellerNu α| + 1)) * ξ ^ ((|fellerNu α| + fellerNu α) / 2) *
    t ^ (-(|fellerNu α| + 1)) * y ^ ((|fellerNu α| - fellerNu α) / 2) *
    Real.exp (-(y + ξ) / (2 * t))

/-- Unfolding formula for `fellerSwapPref`. -/
theorem fellerSwapPref_def (α t y ξ : ℝ) :
    fellerSwapPref α t y ξ =
      2 ^ (-(|fellerNu α| + 1)) * ξ ^ ((|fellerNu α| + fellerNu α) / 2) *
        t ^ (-(|fellerNu α| + 1)) * y ^ ((|fellerNu α| - fellerNu α) / 2) *
        Real.exp (-(y + ξ) / (2 * t)) := by rfl

/-- Simp/grind unfolding formula for `fellerSwapPref`. -/
@[simp, grind =]
theorem fellerSwapPref_apply (α t y ξ : ℝ) :
    fellerSwapPref α t y ξ =
      2 ^ (-(|fellerNu α| + 1)) * ξ ^ ((|fellerNu α| + fellerNu α) / 2) *
        t ^ (-(|fellerNu α| + 1)) * y ^ ((|fellerNu α| - fellerNu α) / 2) *
        Real.exp (-(y + ξ) / (2 * t)) := by rfl

/-- Normalized Bessel factorization of `fellerFundSol α t ξ y` for $t, y, \xi > 0$. -/
theorem fellerFundSol_swap_eq_fellerNormBessel {α t y ξ : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    fellerFundSol α t ξ y =
      fellerSwapPref α t y ξ * fellerNormBessel |fellerNu α| (Real.sqrt (y * ξ) / t) := by
  set ν := fellerNu α; set m := |ν|
  have hb : Real.besselI m (Real.sqrt (ξ * y) / t) =
      (Real.sqrt (y * ξ) / (2 * t)) ^ m * fellerNormBessel m (Real.sqrt (y * ξ) / t) := by
    rw [fellerNormBessel, mul_comm ξ y, div_div, mul_comm t 2, ← mul_assoc,
      ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
  have hsq : (Real.sqrt (y * ξ) / (2 * t)) ^ m =
      y ^ (m / 2) * ξ ^ (m / 2) * 2 ^ (-m) * t ^ (-m) := by
    rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity), Real.mul_rpow zero_le_two ht.le,
      Real.sqrt_eq_rpow, Real.mul_rpow hy.le hξ.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hy.le, ← Real.rpow_mul hξ.le, show (1 / 2 : ℝ) * m = m / 2 by ring,
      div_eq_mul_inv, mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg ht.le]; ring
  have hy_pow : y ^ (-ν / 2) * y ^ (m / 2) = y ^ ((m - ν) / 2) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  have hξ_pow : ξ ^ (ν / 2) * ξ ^ (m / 2) = ξ ^ ((m + ν) / 2) := by
    rw [← Real.rpow_add hξ]; congr 1; ring
  have ht_pow : (1 / (2 * t)) * (2 ^ (-m) * t ^ (-m)) = 2 ^ (-(m + 1)) * t ^ (-(m + 1)) := by
    rw [show 1 / (2 * t) = (2 : ℝ) ^ (-1 : ℝ) * t ^ (-1 : ℝ) by
        rw [Real.rpow_neg zero_le_two, Real.rpow_neg ht.le, Real.rpow_one, Real.rpow_one]; ring,
      show (2 : ℝ) ^ (-1 : ℝ) * t ^ (-1 : ℝ) * (2 ^ (-m) * t ^ (-m)) =
        (2 ^ (-1 : ℝ) * 2 ^ (-m)) * (t ^ (-1 : ℝ) * t ^ (-m)) by ring,
      ← Real.rpow_add zero_lt_two, ← Real.rpow_add ht, show (-1 : ℝ) + -m = -(m + 1) by ring]
  rw [fellerFundSol_def, fellerSwapPref, hb, hsq, Real.div_rpow hξ.le hy.le,
    show ξ ^ (ν / 2) / y ^ (ν / 2) = ξ ^ (ν / 2) * y ^ (-ν / 2) by
      rw [div_eq_mul_inv, ← Real.rpow_neg hy.le, neg_div], add_comm ξ y]
  calc _ = ((1 / (2 * t)) * (2 ^ (-m) * t ^ (-m))) *
          ((ξ ^ (ν / 2) * ξ ^ (m / 2)) * (y ^ (-ν / 2) * y ^ (m / 2))) *
          Real.exp (-(y + ξ) / (2 * t)) * fellerNormBessel m (Real.sqrt (y * ξ) / t) := by ring
    _ = _ := by rw [ht_pow, hξ_pow, hy_pow]; ring

private def fellerSwapDt (α t ξ y : ℝ) : ℝ :=
  fellerSwapPref α t y ξ *
    ((-(|fellerNu α| + 1) / t + (y + ξ) / (2 * t ^ 2)) *
        fellerNormBessel |fellerNu α| (Real.sqrt (y * ξ) / t) -
      (y * ξ / (2 * t ^ 3)) * fellerNormBessel (|fellerNu α| + 1) (Real.sqrt (y * ξ) / t))

private def fellerSwapDy (α t ξ y : ℝ) : ℝ :=
  fellerSwapPref α t y ξ *
    (((|fellerNu α| - fellerNu α) / 2 / y - 1 / (2 * t)) *
        fellerNormBessel |fellerNu α| (Real.sqrt (y * ξ) / t) +
      (ξ / (4 * t ^ 2)) * fellerNormBessel (|fellerNu α| + 1) (Real.sqrt (y * ξ) / t))

private def fellerSwapDyy (α t ξ y : ℝ) : ℝ :=
  let m := |fellerNu α|; let p := (m - fellerNu α) / 2
  fellerSwapPref α t y ξ *
    ((p * (p - 1) / y ^ 2 - p / (y * t) + 1 / (4 * t ^ 2)) *
        fellerNormBessel m (Real.sqrt (y * ξ) / t) +
      (2 * p / y - 1 / t) * (ξ / (4 * t ^ 2)) *
        fellerNormBessel (m + 1) (Real.sqrt (y * ξ) / t) +
      (ξ / (4 * t ^ 2)) ^ 2 * fellerNormBessel (m + 2) (Real.sqrt (y * ξ) / t))

private lemma hasDerivAt_exp_neg_add_div (t y ξ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-(u + ξ) / (2 * t)))
      (Real.exp (-(y + ξ) / (2 * t)) * (-1 / (2 * t))) y :=
  (Real.hasDerivAt_exp _).comp y
    ((((hasDerivAt_id' y).add_const ξ).neg.div_const (2 * t)).congr_deriv (by ring))

private lemma hasDerivAt_fellerFundSol_swap_time {α t y ξ : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    HasDerivAt (fun s ↦ fellerFundSol α s ξ y) (fellerSwapDt α t ξ y) t := by
  set m := |fellerNu α|; set p := (m - fellerNu α) / 2; set q := (m + fellerNu α) / 2
  set C₀ := 2 ^ (-(m + 1)) * ξ ^ q * y ^ p
  have hEq : (fun s ↦ fellerFundSol α s ξ y) =ᶠ[𝓝 t] fun s ↦
      C₀ * (s ^ (-(m + 1)) * Real.exp (-(y + ξ) / (2 * s)) *
        fellerNormBessel m (Real.sqrt (y * ξ) / s)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [fellerFundSol_swap_eq_fellerNormBessel hs hy hξ, fellerSwapPref]
    dsimp only [C₀, m, p, q]; ring
  have hd_arg : HasDerivAt (fun s : ℝ ↦ -(y + ξ) / (2 * s)) ((y + ξ) / (2 * t ^ 2)) t :=
    (((hasDerivAt_inv ht.ne').const_mul (-(y + ξ) / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by field_simp [ht.ne'])
  refine ((((Real.hasDerivAt_rpow_const (p := -(m + 1)) (Or.inl ht.ne')).mul
    ((Real.hasDerivAt_exp _).comp t hd_arg)).mul
    (hasDerivAt_fellerNormBessel_time m ht hy hξ)).const_mul C₀).congr_deriv
      ?_ |>.congr_of_eventuallyEq hEq
  dsimp only [Pi.mul_apply, Function.comp_def, C₀]
  rw [fellerSwapDt, fellerSwapPref, Real.rpow_sub_one ht.ne']; dsimp only [m, p, q]
  field_simp [ht.ne']; ring

private lemma hasDerivAt_fellerFundSol_swap_space {α t y ξ : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    HasDerivAt (fun u ↦ fellerFundSol α t ξ u) (fellerSwapDy α t ξ y) y := by
  set m := |fellerNu α|; set p := (m - fellerNu α) / 2; set q := (m + fellerNu α) / 2
  set C₁ := 2 ^ (-(m + 1)) * ξ ^ q * t ^ (-(m + 1))
  have hEq : (fun u ↦ fellerFundSol α t ξ u) =ᶠ[𝓝 y] fun u ↦
      C₁ * (u ^ p * Real.exp (-(u + ξ) / (2 * t)) *
        fellerNormBessel m (Real.sqrt (u * ξ) / t)) := by
    filter_upwards [Ioi_mem_nhds hy] with u hu
    rw [fellerFundSol_swap_eq_fellerNormBessel ht hu hξ, fellerSwapPref]
    dsimp only [C₁, m, p, q]; ring
  refine ((((Real.hasDerivAt_rpow_const (p := p) (Or.inl hy.ne')).mul
    (hasDerivAt_exp_neg_add_div t y ξ)).mul
    (hasDerivAt_fellerNormBessel_space m ht hy hξ)).const_mul C₁).congr_deriv
      ?_ |>.congr_of_eventuallyEq hEq
  dsimp only [Pi.mul_apply, C₁]
  rw [fellerSwapDy, fellerSwapPref, Real.rpow_sub_one hy.ne']; dsimp only [m, p, q]
  field_simp [hy.ne', ht.ne']; ring

private lemma hasDerivAt_fellerSwapDy_space {α t y ξ : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    HasDerivAt (fun u ↦ fellerSwapDy α t ξ u) (fellerSwapDyy α t ξ y) y := by
  set m := |fellerNu α|; set p := (m - fellerNu α) / 2; set q := (m + fellerNu α) / 2
  set C₁ := 2 ^ (-(m + 1)) * ξ ^ q * t ^ (-(m + 1))
  have hd_pref : HasDerivAt (fun u ↦ fellerSwapPref α t u ξ)
      (fellerSwapPref α t y ξ * (p / y - 1 / (2 * t))) y := by
    rw [show (fun u ↦ fellerSwapPref α t u ξ) = fun u ↦ C₁ * (u ^ p * Real.exp (-(u + ξ) / (2 * t)))
      from funext fun u ↦ by rw [fellerSwapPref]; dsimp only [C₁, m, p, q]; ring]
    refine (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hy.ne')).mul
      (hasDerivAt_exp_neg_add_div t y ξ)).const_mul C₁).congr_deriv ?_
    rw [fellerSwapPref, Real.rpow_sub_one hy.ne']; dsimp only [Pi.mul_apply, C₁, m, p, q]
    field_simp [hy.ne', ht.ne']; ring
  have hd_inv : HasDerivAt (fun u : ℝ ↦ p / u - 1 / (2 * t)) (-p / y ^ 2) y :=
    (((hasDerivAt_inv hy.ne').const_mul p |>.sub_const (1 / (2 * t))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by ring)).congr_deriv (by field_simp [hy.ne'])
  have hd_t := (hd_inv.mul (hasDerivAt_fellerNormBessel_space m ht hy hξ)).add
    ((hasDerivAt_fellerNormBessel_space (m + 1) ht hy hξ).const_mul (ξ / (4 * t ^ 2)))
  refine (hd_pref.mul hd_t).congr_deriv ?_ |>.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ by
      dsimp only [Pi.mul_apply, Pi.add_apply, m, p]; rw [fellerSwapDy])
  dsimp only [Pi.mul_apply, Pi.add_apply]; rw [fellerSwapDyy]; dsimp only [m, p]; ring

private lemma fellerSwapDt_pde_eq {α t y ξ : ℝ}
    (hα : α ≠ 1) (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    fellerSwapDt α t ξ y =
      2 * y * fellerSwapDyy α t ξ y + (2 * 2 - fellerBackwardC α) * fellerSwapDy α t ξ y := by
  have hpde := ((solvesFellerEqOn_zero_drift_iff_expanded.mp
    (fellerFundSol_swap_solvesFellerEqOn hα hξ)) t ht y hy).2.2.2
  have heq_dy : deriv (fun u ↦ fellerFundSol α t ξ u) =ᶠ[𝓝 y] fun u ↦ fellerSwapDy α t ξ u :=
    Eventually.mono (Ioi_mem_nhds hy) fun u hu ↦
      (hasDerivAt_fellerFundSol_swap_space ht hu hξ).deriv
  rwa [(hasDerivAt_fellerFundSol_swap_time ht hy hξ).deriv,
    (hasDerivAt_fellerFundSol_swap_space ht hy hξ).deriv,
    heq_dy.deriv_eq, (hasDerivAt_fellerSwapDy_space ht hy hξ).deriv] at hpde

/-- Growth bound for $|\Phi(x(\xi))|\,\xi^{(|\nu| + \nu)/2}$ under $|\Phi(\eta)| \le A + B\eta$. -/
theorem feller_growth_mul_rpow {σ α A B ξ : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (hξ : 0 < ξ) (hΦ : ∀ η > 0, |Φ η| ≤ A + B * η) :
    |Φ (fellerInvCoord σ α ξ)| * ξ ^ ((|fellerNu α| + fellerNu α) / 2) ≤
      A * ξ ^ ((|fellerNu α| + fellerNu α) / 2) +
        (B * (σ ^ 2 / (4 * fellerNu α ^ 2)) ^ (-fellerNu α)) *
          ξ ^ ((|fellerNu α| - fellerNu α) / 2) := by
  have hB : 0 ≤ B := (nonneg_of_abs_le_linear_sub hΦ).2
  set ν := fellerNu α; set m := |ν|; set C_inv := (σ ^ 2 / (4 * ν ^ 2)) ^ (-ν)
  have hbound : |Φ (fellerInvCoord σ α ξ)| ≤ A + B * C_inv * ξ ^ (-ν) :=
    (hΦ _ (fellerInvCoord_pos hσ hα hξ)).trans_eq (by
      rw [fellerInvCoord_eq_nu_form hα, Real.mul_rpow (by positivity) hξ.le]; ring)
  calc _ ≤ (A + B * C_inv * ξ ^ (-ν)) * ξ ^ ((m + ν) / 2) :=
        mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hξ.le _)
    _ = A * ξ ^ ((m + ν) / 2) + (B * C_inv) * (ξ ^ (-ν) * ξ ^ ((m + ν) / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hξ, show -ν + (m + ν) / 2 = (m - ν) / 2 by ring]

private lemma fellerSwapPref_normBessel_box_le {α t₁ t₂ y₁ y₂ t y ξ k : ℝ}
    (ht₁ : 0 < t₁) (htt₁ : t₁ ≤ t) (htt₂ : t ≤ t₂)
    (hy₁ : 0 < y₁) (_hyy₁ : y₁ ≤ y) (hyy₂ : y ≤ y₂) (hξ : 0 < ξ) (hk : 0 ≤ k) :
    |fellerSwapPref α t y ξ * fellerNormBessel k (Real.sqrt (y * ξ) / t)| ≤
      (2 ^ (-(|fellerNu α| + 1)) * t₁ ^ (-(|fellerNu α| + 1)) *
          y₂ ^ ((|fellerNu α| - fellerNu α) / 2) * Real.exp (y₂ / t₁) / Real.Gamma (k + 1)) *
        ξ ^ ((|fellerNu α| + fellerNu α) / 2) * Real.exp (-ξ / (4 * t₂)) := by
  set ν := fellerNu α; set m := |ν|; set p := (m - ν) / 2; set q := (m + ν) / 2
  have ht := ht₁.trans_le htt₁; have hy := hy₁.trans_le _hyy₁; have hy₂ := hy.le.trans hyy₂
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr (le_abs_self ν)) zero_le_two
  have hgam := Real.Gamma_pos_of_pos (by linarith : 0 < k + 1)
  have hnb_nn : 0 ≤ fellerNormBessel k (Real.sqrt (y * ξ) / t) :=
    fellerNormBessel_nonneg hk (by positivity)
  have hnb := fellerNormBessel_le hk (div_pos (Real.sqrt_pos.mpr (mul_pos hy hξ)) ht)
  have ht_pow : t ^ (-(m + 1)) ≤ t₁ ^ (-(m + 1)) :=
    Real.rpow_le_rpow_of_nonpos ht₁ htt₁ (by dsimp only [m]; linarith [abs_nonneg ν])
  have hy_pow : y ^ p ≤ y₂ ^ p := Real.rpow_le_rpow hy.le hyy₂ hp
  have hexp_mul : Real.exp (-(y + ξ) / (2 * t)) * Real.exp (Real.sqrt (y * ξ) / t) ≤
      Real.exp (y₂ / t₁) * Real.exp (-ξ / (4 * t₂)) := by
    rw [← Real.exp_add]; exact exp_feller_box_le ht₁ htt₁ htt₂ hy hyy₂ hξ
  have hpref_nn : 0 ≤ fellerSwapPref α t y ξ := by rw [fellerSwapPref]; positivity
  rw [abs_of_nonneg (mul_nonneg hpref_nn hnb_nn), fellerSwapPref]
  calc 2 ^ (-(m + 1)) * ξ ^ q * t ^ (-(m + 1)) * y ^ p * Real.exp (-(y + ξ) / (2 * t)) *
        fellerNormBessel k (Real.sqrt (y * ξ) / t)
      ≤ 2 ^ (-(m + 1)) * ξ ^ q * t₁ ^ (-(m + 1)) * y₂ ^ p * Real.exp (-(y + ξ) / (2 * t)) *
          (Real.exp (Real.sqrt (y * ξ) / t) / Real.Gamma (k + 1)) := by gcongr
    _ = (2 ^ (-(m + 1)) * t₁ ^ (-(m + 1)) * y₂ ^ p / Real.Gamma (k + 1)) * ξ ^ q *
          (Real.exp (-(y + ξ) / (2 * t)) * Real.exp (Real.sqrt (y * ξ) / t)) := by ring
    _ ≤ (2 ^ (-(m + 1)) * t₁ ^ (-(m + 1)) * y₂ ^ p / Real.Gamma (k + 1)) * ξ ^ q *
          (Real.exp (y₂ / t₁) * Real.exp (-ξ / (4 * t₂))) := by gcongr
    _ = _ := by ring

private lemma box_dom_feller_lincomb {σ α A B t₁ t₂ y₁ y₂ : ℝ} {Φ : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ → ℝ} (a b c : ℝ → ℝ → ℝ → ℝ)
    (hσ : 0 < σ) (hα : α ≠ 1) (ht₁ : 0 < t₁) (ht₂ : t₁ ≤ t₂) (hy₁ : 0 < y₁) (hy₂ : y₁ ≤ y₂)
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η)
    (hF : ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ Set.Icc y₁ y₂, ∀ ξ > 0, F t ξ y = fellerSwapPref α t y ξ *
      (a t ξ y * fellerNormBessel |fellerNu α| (Real.sqrt (y * ξ) / t) +
        b t ξ y * fellerNormBessel (|fellerNu α| + 1) (Real.sqrt (y * ξ) / t) +
        c t ξ y * fellerNormBessel (|fellerNu α| + 2) (Real.sqrt (y * ξ) / t)))
    (a₀ a₁ b₀ b₁ c₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (hc₂ : 0 ≤ c₂)
    (ha : ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ Set.Icc y₁ y₂, ∀ ξ > 0, |a t ξ y| ≤ a₀ + a₁ * ξ)
    (hb : ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ Set.Icc y₁ y₂, ∀ ξ > 0, |b t ξ y| ≤ b₀ + b₁ * ξ)
    (hc : ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ Set.Icc y₁ y₂, ∀ ξ > 0, |c t ξ y| ≤ c₂ * ξ ^ 2) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ Set.Icc y₁ y₂, ∀ ξ > 0,
        ‖Φ (fellerInvCoord σ α ξ) * F t ξ y‖ ≤ bound ξ := by
  set ν := fellerNu α; set m := |ν|; set p := (m - ν) / 2; set q := (m + ν) / 2
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr (le_abs_self ν)) zero_le_two
  have hq : 0 ≤ q := div_nonneg (by dsimp only [m]; linarith [neg_le_abs ν]) zero_le_two
  have hy₂ : 0 ≤ y₂ := hy₁.le.trans hy₂
  set M := 2 ^ (-(m + 1)) * t₁ ^ (-(m + 1)) * y₂ ^ p * Real.exp (y₂ / t₁)
  set K₀ := M / Real.Gamma (m + 1)
  set K₁ := M / Real.Gamma (m + 2)
  set K₂ := M / Real.Gamma (m + 3)
  set B' := B * (σ ^ 2 / (4 * ν ^ 2)) ^ (-ν)
  set c₀ := a₀ * K₀ + b₀ * K₁; set c₁ := a₁ * K₀ + b₁ * K₁; set c₂' := c₂ * K₂
  refine ⟨fun ξ ↦ (A * ξ ^ q + B' * ξ ^ p) * (c₀ + c₁ * ξ + c₂' * ξ ^ 2) * Real.exp (-ξ / (4 * t₂)),
    integrableOn_feller_dom A B' p q c₀ c₁ c₂' (4 * t₂) hp hq (by linarith),
    fun t ht y hy ξ hξ ↦ ?_⟩
  have hnb (k : ℝ) (hk : 0 ≤ k) :
      |fellerSwapPref α t y ξ * fellerNormBessel k (Real.sqrt (y * ξ) / t)| ≤
        (M / Real.Gamma (k + 1)) * ξ ^ q * Real.exp (-ξ / (4 * t₂)) :=
    fellerSwapPref_normBessel_box_le ht₁ ht.1 ht.2 hy₁ hy.1 hy.2 hξ hk
  set nb0 := fellerSwapPref α t y ξ * fellerNormBessel m (Real.sqrt (y * ξ) / t)
  set nb1 := fellerSwapPref α t y ξ * fellerNormBessel (m + 1) (Real.sqrt (y * ξ) / t)
  set nb2 := fellerSwapPref α t y ξ * fellerNormBessel (m + 2) (Real.sqrt (y * ξ) / t)
  have hnb0 : |nb0| ≤ K₀ * ξ ^ q * Real.exp (-ξ / (4 * t₂)) := hnb m (abs_nonneg ν)
  have hnb1 : |nb1| ≤ K₁ * ξ ^ q * Real.exp (-ξ / (4 * t₂)) := by
    rw [show K₁ = M / Real.Gamma ((m + 1) + 1) by dsimp only [K₁]; ring_nf]
    exact hnb (m + 1) (by positivity)
  have hnb2 : |nb2| ≤ K₂ * ξ ^ q * Real.exp (-ξ / (4 * t₂)) := by
    rw [show K₂ = M / Real.Gamma ((m + 2) + 1) by dsimp only [K₂]; ring_nf]
    exact hnb (m + 2) (by positivity)
  have hF_bd : |F t ξ y| ≤ ξ ^ q * (c₀ + c₁ * ξ + c₂' * ξ ^ 2) * Real.exp (-ξ / (4 * t₂)) := by
    have ha' := ha t ht y hy ξ hξ; have hb' := hb t ht y hy ξ hξ; have hc' := hc t ht y hy ξ hξ
    have hK₀ : 0 ≤ K₀ := div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
    have hK₁ : 0 ≤ K₁ := div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
    have hK₂ : 0 ≤ K₂ := div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
    have hcoef : |a t ξ y| * K₀ + |b t ξ y| * K₁ + |c t ξ y| * K₂ ≤ c₀ + c₁ * ξ + c₂' * ξ ^ 2 := by
      dsimp only [c₀, c₁, c₂']; nlinarith
    calc |F t ξ y| = |a t ξ y * nb0 + b t ξ y * nb1 + c t ξ y * nb2| := by
          rw [hF t ht y hy ξ hξ]; dsimp only [nb0, nb1, nb2]; ring
      _ ≤ |a t ξ y| * |nb0| + |b t ξ y| * |nb1| + |c t ξ y| * |nb2| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq
            (by rw [abs_mul (a t ξ y) nb0, abs_mul (b t ξ y) nb1, abs_mul (c t ξ y) nb2])
      _ ≤ (|a t ξ y| * K₀ + |b t ξ y| * K₁ + |c t ξ y| * K₂) *
            (ξ ^ q * Real.exp (-ξ / (4 * t₂))) := by
          have h0 := mul_le_mul_of_nonneg_left hnb0 (abs_nonneg (a t ξ y))
          have h1 := mul_le_mul_of_nonneg_left hnb1 (abs_nonneg (b t ξ y))
          have h2 := mul_le_mul_of_nonneg_left hnb2 (abs_nonneg (c t ξ y))
          linarith
      _ ≤ (c₀ + c₁ * ξ + c₂' * ξ ^ 2) * (ξ ^ q * Real.exp (-ξ / (4 * t₂))) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  have hgr := feller_growth_mul_rpow hσ hα hξ hΦ_bound
  have hc_nn : 0 ≤ (c₀ + c₁ * ξ + c₂' * ξ ^ 2) * Real.exp (-ξ / (4 * t₂)) := by positivity
  rw [Real.norm_eq_abs, abs_mul]
  calc |Φ (fellerInvCoord σ α ξ)| * |F t ξ y|
      ≤ (|Φ (fellerInvCoord σ α ξ)| * ξ ^ q) *
          ((c₀ + c₁ * ξ + c₂' * ξ ^ 2) * Real.exp (-ξ / (4 * t₂))) :=
        (mul_le_mul_of_nonneg_left hF_bd (abs_nonneg _)).trans_eq (by ring)
    _ ≤ (A * ξ ^ q + B' * ξ ^ p) * ((c₀ + c₁ * ξ + c₂' * ξ ^ 2) * Real.exp (-ξ / (4 * t₂))) :=
        mul_le_mul_of_nonneg_right hgr hc_nn
    _ = _ := by ring

/-- Uniform integrable domination on a compact box
$[t_1, t_2] \times [y_1, y_2] \subset (0, \infty)^2$ for the transformed Feller convolution
integrand. -/
theorem box_dom_fellerFundSol {σ α A B t₁ t₂ y₁ y₂ : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (ht₁ : 0 < t₁) (ht₂ : t₁ ≤ t₂) (hy₁ : 0 < y₁) (hy₂ : y₁ ≤ y₂)
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ Set.Icc y₁ y₂, ∀ ξ > 0,
        ‖Φ (fellerInvCoord σ α ξ) * fellerFundSol α t ξ y‖ ≤ bound ξ :=
  box_dom_feller_lincomb (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    hσ hα ht₁ ht₂ hy₁ hy₂ hΦ_bound
    (fun t ht y hy ξ hξ ↦ by
      rw [fellerFundSol_swap_eq_fellerNormBessel (ht₁.trans_le ht.1) (hy₁.trans_le hy.1) hξ]; ring)
    1 0 0 0 0 zero_le_one le_rfl le_rfl le_rfl le_rfl
    (fun _ _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ _ ↦ by simp)

private lemma box_dom_fellerSwapDt {σ α A B t₁ t₂ y₁ y₂ : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (ht₁ : 0 < t₁) (ht₂ : t₁ ≤ t₂) (hy₁ : 0 < y₁) (hy₂ : y₁ ≤ y₂)
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ Set.Icc y₁ y₂, ∀ ξ > 0,
        ‖Φ (fellerInvCoord σ α ξ) * fellerSwapDt α t ξ y‖ ≤ bound ξ := by
  set m := |fellerNu α|; have hy₂p : 0 ≤ y₂ := hy₁.le.trans hy₂
  refine box_dom_feller_lincomb (fun t ξ y ↦ -(m + 1) / t + (y + ξ) / (2 * t ^ 2))
    (fun t ξ y ↦ -(y * ξ / (2 * t ^ 3))) (fun _ _ _ ↦ 0)
    hσ hα ht₁ ht₂ hy₁ hy₂ hΦ_bound (fun t _ y _ ξ _ ↦ by rw [fellerSwapDt]; ring)
    ((m + 1) / t₁ + y₂ / (2 * t₁ ^ 2)) (1 / (2 * t₁ ^ 2)) 0 (y₂ / (2 * t₁ ^ 3)) 0
    (by positivity) (by positivity) le_rfl (by positivity) le_rfl
    (fun t ht y hy ξ hξ ↦ by
      have htp := ht₁.trans_le ht.1; have hyp := hy₁.trans_le hy.1
      calc _ ≤ |-(m + 1) / t| + |(y + ξ) / (2 * t ^ 2)| := abs_add_le _ _
        _ = (m + 1) / t + y / (2 * t ^ 2) + (1 / (2 * t ^ 2)) * ξ := by
            rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ m + 1), abs_of_pos htp,
              abs_of_pos (div_pos (by linarith) (by positivity))]; ring
        _ ≤ _ := by have := ht.1; have := hy.2; gcongr)
    (fun t ht y hy ξ hξ ↦ by
      have htp := ht₁.trans_le ht.1; have hyp := hy₁.trans_le hy.1
      rw [abs_neg, abs_of_pos (div_pos (mul_pos hyp hξ) (by positivity)), zero_add,
        show y * ξ / (2 * t ^ 3) = (y / (2 * t ^ 3)) * ξ by ring]
      have := ht.1; have := hy.2; gcongr)
    (fun _ _ _ _ _ _ ↦ by simp)

private lemma box_dom_fellerSwapDy {σ α A B t₁ t₂ y₁ y₂ : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (ht₁ : 0 < t₁) (ht₂ : t₁ ≤ t₂) (hy₁ : 0 < y₁) (hy₂ : y₁ ≤ y₂)
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ Set.Icc y₁ y₂, ∀ ξ > 0,
        ‖Φ (fellerInvCoord σ α ξ) * fellerSwapDy α t ξ y‖ ≤ bound ξ := by
  set p := (|fellerNu α| - fellerNu α) / 2
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr (le_abs_self _)) zero_le_two
  refine box_dom_feller_lincomb (fun t _ y ↦ p / y - 1 / (2 * t)) (fun t ξ _ ↦ ξ / (4 * t ^ 2))
    (fun _ _ _ ↦ 0) hσ hα ht₁ ht₂ hy₁ hy₂ hΦ_bound (fun t _ y _ ξ _ ↦ by rw [fellerSwapDy]; ring)
    (p / y₁ + 1 / (2 * t₁)) 0 0 (1 / (4 * t₁ ^ 2)) 0 (by positivity) le_rfl le_rfl (by positivity)
    le_rfl
    (fun t ht y hy _ _ ↦ by
      have htp := ht₁.trans_le ht.1; have hyp := hy₁.trans_le hy.1
      calc _ ≤ |p / y| + |1 / (2 * t)| := abs_sub _ _
        _ = p / y + 1 / (2 * t) := by rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
        _ ≤ _ := by rw [zero_mul, add_zero]; have := ht.1; have := hy.1; gcongr)
    (fun t ht _ _ ξ hξ ↦ by
      have htp := ht₁.trans_le ht.1
      rw [abs_of_pos (div_pos hξ (by positivity)), zero_add,
        show ξ / (4 * t ^ 2) = (1 / (4 * t ^ 2)) * ξ by ring]
      have := ht.1; gcongr)
    (fun _ _ _ _ _ _ ↦ by simp)

private lemma box_dom_fellerSwapDyy {σ α A B t₁ t₂ y₁ y₂ : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (ht₁ : 0 < t₁) (ht₂ : t₁ ≤ t₂) (hy₁ : 0 < y₁) (hy₂ : y₁ ≤ y₂)
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ Set.Icc y₁ y₂, ∀ ξ > 0,
        ‖Φ (fellerInvCoord σ α ξ) * fellerSwapDyy α t ξ y‖ ≤ bound ξ := by
  set p := (|fellerNu α| - fellerNu α) / 2
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr (le_abs_self _)) zero_le_two
  refine box_dom_feller_lincomb
    (fun t _ y ↦ p * (p - 1) / y ^ 2 - p / (y * t) + 1 / (4 * t ^ 2))
    (fun t ξ y ↦ (2 * p / y - 1 / t) * (ξ / (4 * t ^ 2))) (fun t ξ _ ↦ (ξ / (4 * t ^ 2)) ^ 2)
    hσ hα ht₁ ht₂ hy₁ hy₂ hΦ_bound (fun t _ y _ ξ _ ↦ by rw [fellerSwapDyy])
    (|p * (p - 1)| / y₁ ^ 2 + p / (y₁ * t₁) + 1 / (4 * t₁ ^ 2)) 0 0
    ((2 * p / y₁ + 1 / t₁) / (4 * t₁ ^ 2)) (1 / (16 * t₁ ^ 4))
    (by positivity) le_rfl le_rfl (by positivity) (by positivity)
    (fun t ht y hy _ _ ↦ by
      have htp := ht₁.trans_le ht.1; have hyp := hy₁.trans_le hy.1
      calc _ ≤ |p * (p - 1) / y ^ 2| + |p / (y * t)| + |1 / (4 * t ^ 2)| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ = |p * (p - 1)| / y ^ 2 + p / (y * t) + 1 / (4 * t ^ 2) := by
            rw [abs_div, abs_of_pos (sq_pos_of_pos hyp),
              abs_of_nonneg (div_nonneg hp (mul_pos hyp htp).le),
              abs_of_pos (by positivity : 0 < 1 / (4 * t ^ 2))]
        _ ≤ _ := by rw [zero_mul, add_zero]; have := ht.1; have := hy.1; gcongr)
    (fun t ht y hy ξ hξ ↦ by
      have htp := ht₁.trans_le ht.1; have hyp := hy₁.trans_le hy.1
      have h2a : |2 * p / y - 1 / t| ≤ 2 * p / y₁ + 1 / t₁ :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
          have := ht.1; have := hy.1; gcongr)
      have h4t : ξ / (4 * t ^ 2) ≤ ξ / (4 * t₁ ^ 2) := by have := ht.1; gcongr
      rw [abs_mul, abs_of_pos (div_pos hξ (by positivity)), zero_add]
      exact (mul_le_mul h2a h4t (by positivity) (by positivity)).trans_eq (by ring))
    (fun t ht _ _ ξ _ ↦ by
      have htp := ht₁.trans_le ht.1
      rw [abs_of_nonneg (sq_nonneg _), div_pow, show (4 * t ^ 2) ^ 2 = 16 * t ^ 4 by ring,
        show ξ ^ 2 / (16 * t ^ 4) = (1 / (16 * t ^ 4)) * ξ ^ 2 by ring]
      have := ht.1; gcongr)

/-- Almost-everywhere strong measurability of $\xi \mapsto \Phi(x(\xi))$ on $(0, \infty)$ when
$\Phi$ is continuous on $(0, \infty)$. -/
theorem aemeas_psi {σ α : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (hΦ_cont : ContinuousOn Φ (Set.Ioi 0)) :
    AEStronglyMeasurable (fun ξ ↦ Φ (fellerInvCoord σ α ξ)) (volume.restrict (Set.Ioi 0)) := by
  have hA : 0 < σ ^ 2 * (1 - α) ^ 2 :=
    mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hα.symm))
  have hinv_cont : ContinuousOn (fellerInvCoord σ α) (Set.Ioi 0) := by
    rw [show fellerInvCoord σ α = fun ξ ↦ (σ ^ 2 * (1 - α) ^ 2 * ξ) ^ (1 / (2 * (1 - α))) from
      funext fun ξ ↦ fellerInvCoord_def σ α ξ]
    exact (continuousOn_const.mul continuousOn_id).rpow_const fun _ (hξ : 0 < _) ↦
      Or.inl (mul_pos hA hξ).ne'
  exact (hΦ_cont.comp hinv_cont fun _ hξ ↦ fellerInvCoord_pos hσ hα hξ).aestronglyMeasurable
    measurableSet_Ioi

/-- Measurability of $\xi \mapsto \mathcal{E}_\alpha(t, \xi; y)$. -/
theorem meas_fellerFundSol_swap (α t y : ℝ) :
    Measurable (fun ξ ↦ fellerFundSol α t ξ y) := by
  simp_rw [fellerFundSol_def]; fun_prop [Real.measurable_besselI]

/-- Feller-coordinate integral representation of `cevConvolutionSol σ α Φ t x`. -/
theorem cevConvolutionSol_eq_fellerIntegral {σ α : ℝ} (hσ : 0 < σ) (hα : α ≠ 1)
    (Φ : ℝ → ℝ) (t : ℝ) {x : ℝ} (_hx : 0 < x) :
    cevConvolutionSol σ α Φ t x =
      ∫ ξ in Set.Ioi 0, Φ (fellerInvCoord σ α ξ) * fellerFundSol α t ξ (fellerCoord σ α x) := by
  rw [cevConvolutionSol_def]
  have heq : ∫ η in Set.Ioi 0, Φ η * cevFundSol σ α t x η =
      ∫ η in Set.Ioi 0, (Φ (fellerInvCoord σ α (fellerCoord σ α η)) *
        fellerFundSol α t (fellerCoord σ α η) (fellerCoord σ α x)) *
          |deriv (fellerCoord σ α) η| :=
    setIntegral_congr_fun measurableSet_Ioi fun η (hη : 0 < η) ↦ by
      rw [cevFundSol_def, fellerInvCoord_fellerCoord hσ hα hη]; ring
  rw [heq]
  exact integral_comp_fellerCoord_mul_abs_deriv hσ hα
    (fun ξ ↦ Φ (fellerInvCoord σ α ξ) * fellerFundSol α t ξ (fellerCoord σ α x))

private lemma integral_hasDerivAt_feller_box {ψ : ℝ → ℝ} {g dg : ℝ → ℝ → ℝ} {a b x₀ : ℝ}
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Set.Ioi 0))) (ha : a < x₀) (hb : x₀ < b)
    (hg_meas : ∀ x, Measurable (g x)) (hdg_meas : Measurable (dg x₀))
    (hF_int : IntegrableOn (fun ξ ↦ ψ ξ * g x₀ ξ) (Set.Ioi 0))
    {bound : ℝ → ℝ} (hbd_int : IntegrableOn bound (Set.Ioi 0))
    (hbd : ∀ x ∈ Set.Icc a b, ∀ ξ > 0, ‖ψ ξ * dg x ξ‖ ≤ bound ξ)
    (hd : ∀ x ∈ Set.Ioo a b, ∀ ξ > 0, HasDerivAt (fun z ↦ g z ξ) (dg x ξ) x) :
    IntegrableOn (fun ξ ↦ ψ ξ * dg x₀ ξ) (Set.Ioi 0) ∧
      HasDerivAt (fun x ↦ ∫ ξ in Set.Ioi 0, ψ ξ * g x ξ)
        (∫ ξ in Set.Ioi 0, ψ ξ * dg x₀ ξ) x₀ :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds ha hb)
    (Eventually.of_forall fun x ↦ hψ.mul (hg_meas x).aestronglyMeasurable) hF_int
    (hψ.mul hdg_meas.aestronglyMeasurable)
    (ae_restrict_mem measurableSet_Ioi |>.mono fun ξ (hξ : 0 < ξ) x hx ↦
      hbd x ⟨hx.1.le, hx.2.le⟩ ξ hξ)
    hbd_int
    (ae_restrict_mem measurableSet_Ioi |>.mono fun ξ (hξ : 0 < ξ) x hx ↦
      (hd x hx ξ hξ).const_mul (ψ ξ))

private lemma fellerConvolution_solvesFellerEqOn {σ α A B : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    SolvesFellerEqOn 2 0 (fellerBackwardC α) (Set.Ioi 0)
      (fun t y ↦ ∫ ξ in Set.Ioi 0, Φ (fellerInvCoord σ α ξ) * fellerFundSol α t ξ y) := by
  set ψ := fun ξ ↦ Φ (fellerInvCoord σ α ξ); have hψ := aemeas_psi hσ hα hΦ_cont
  have hmeas_dt : ∀ t y, Measurable (fun ξ ↦ fellerSwapDt α t ξ y) := fun t y ↦ by
    simp_rw [fellerSwapDt, fellerSwapPref, fellerNormBessel]; fun_prop [Real.measurable_besselI]
  have hmeas_dy : ∀ t y, Measurable (fun ξ ↦ fellerSwapDy α t ξ y) := fun t y ↦ by
    simp_rw [fellerSwapDy, fellerSwapPref, fellerNormBessel]; fun_prop [Real.measurable_besselI]
  have hmeas_dyy : ∀ t y, Measurable (fun ξ ↦ fellerSwapDyy α t ξ y) := fun t y ↦ by
    simp_rw [fellerSwapDyy, fellerSwapPref, fellerNormBessel]; fun_prop [Real.measurable_besselI]
  rw [solvesFellerEqOn_zero_drift_iff_expanded]
  intro t₀ (ht₀ : 0 < t₀) y₀ (hy₀ : 0 < y₀)
  obtain ⟨b0t, hb0t_int, hb0t_bd⟩ := box_dom_fellerFundSol hσ hα (half_pos ht₀)
    (by linarith : t₀ / 2 ≤ 2 * t₀) hy₀ le_rfl hΦ_bound
  obtain ⟨bt, hbt_int, hbt_bd⟩ := box_dom_fellerSwapDt hσ hα (half_pos ht₀)
    (by linarith : t₀ / 2 ≤ 2 * t₀) hy₀ le_rfl hΦ_bound
  have hF_int : IntegrableOn (fun ξ ↦ ψ ξ * fellerFundSol α t₀ ξ y₀) (Set.Ioi 0) :=
    hb0t_int.mono' (hψ.mul (meas_fellerFundSol_swap α t₀ y₀).aestronglyMeasurable)
      (ae_restrict_mem measurableSet_Ioi |>.mono fun ξ (hξ : 0 < ξ) ↦
        hb0t_bd t₀ ⟨by linarith, by linarith⟩ y₀ ⟨le_rfl, le_rfl⟩ ξ hξ)
  have hdt := integral_hasDerivAt_feller_box hψ (half_lt_self ht₀) (lt_two_mul_self ht₀)
    (fun t ↦ meas_fellerFundSol_swap α t y₀) (hmeas_dt t₀ y₀) hF_int hbt_int
    (fun t ht ξ hξ ↦ hbt_bd t ht y₀ ⟨le_rfl, le_rfl⟩ ξ hξ)
    (fun t ht ξ hξ ↦ hasDerivAt_fellerFundSol_swap_time (by linarith [ht.1]) hy₀ hξ)
  have hdy_all : ∀ {t u : ℝ}, 0 < t → 0 < u →
      IntegrableOn (fun ξ ↦ ψ ξ * fellerSwapDy α t ξ u) (Set.Ioi 0) ∧
        HasDerivAt (fun y ↦ ∫ ξ in Set.Ioi 0, ψ ξ * fellerFundSol α t ξ y)
          (∫ ξ in Set.Ioi 0, ψ ξ * fellerSwapDy α t ξ u) u := by
    intro t u ht hu
    obtain ⟨b0y, hb0y_int, hb0y_bd⟩ := box_dom_fellerFundSol hσ hα ht le_rfl (half_pos hu)
      (by linarith : u / 2 ≤ 2 * u) hΦ_bound
    obtain ⟨_, hby_int, hby_bd⟩ := box_dom_fellerSwapDy hσ hα ht le_rfl (half_pos hu)
      (by linarith : u / 2 ≤ 2 * u) hΦ_bound
    exact integral_hasDerivAt_feller_box hψ (half_lt_self hu) (lt_two_mul_self hu)
      (fun y ↦ meas_fellerFundSol_swap α t y) (hmeas_dy t u)
      (hb0y_int.mono' (hψ.mul (meas_fellerFundSol_swap α t u).aestronglyMeasurable)
        (ae_restrict_mem measurableSet_Ioi |>.mono fun ξ (hξ : 0 < ξ) ↦
          hb0y_bd t ⟨le_rfl, le_rfl⟩ u ⟨by linarith, by linarith⟩ ξ hξ))
      hby_int (fun y hy ξ hξ ↦ hby_bd t ⟨le_rfl, le_rfl⟩ y hy ξ hξ)
      (fun y hy ξ hξ ↦ hasDerivAt_fellerFundSol_swap_space ht (by linarith [hy.1]) hξ)
  have hdy0 := hdy_all ht₀ hy₀
  obtain ⟨_, hbyy_int, hbyy_bd⟩ := box_dom_fellerSwapDyy hσ hα ht₀ le_rfl (half_pos hy₀)
    (by linarith : y₀ / 2 ≤ 2 * y₀) hΦ_bound
  have hd2y_p := integral_hasDerivAt_feller_box hψ (half_lt_self hy₀) (lt_two_mul_self hy₀)
    (fun y ↦ hmeas_dy t₀ y) (hmeas_dyy t₀ y₀) hdy0.1 hbyy_int
    (fun y hy ξ hξ ↦ hbyy_bd t₀ ⟨le_rfl, le_rfl⟩ y hy ξ hξ)
    (fun y hy ξ hξ ↦ hasDerivAt_fellerSwapDy_space ht₀ (by linarith [hy.1]) hξ)
  have hd2y := hd2y_p.2.congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds hy₀) fun y hy ↦ (hdy_all ht₀ hy).2.deriv)
  refine ⟨hdt.2.differentiableAt, hdy0.2.differentiableAt, hd2y.differentiableAt, ?_⟩
  rw [hdt.2.deriv, hdy0.2.deriv, hd2y.deriv]
  have hcongr : ∫ ξ in Set.Ioi 0, ψ ξ * fellerSwapDt α t₀ ξ y₀ =
      ∫ ξ in Set.Ioi 0, (2 * y₀ * (ψ ξ * fellerSwapDyy α t₀ ξ y₀) +
        (2 * 2 - fellerBackwardC α) * (ψ ξ * fellerSwapDy α t₀ ξ y₀)) :=
    setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ by
      rw [fellerSwapDt_pde_eq hα ht₀ hy₀ hξ]; ring
  rw [hcongr, integral_add (hd2y_p.1.const_mul _) (hdy0.1.const_mul _),
    integral_const_mul, integral_const_mul]

/-- For $\sigma > 0$, $\alpha \ne 1$, and continuous linearly growing initial data $\Phi$ on
$(0, \infty)$, the CEV convolution `cevConvolutionSol σ α Φ` solves the forward zero-rate CEV PDE
on $(0, \infty) \times (0, \infty)$. -/
theorem cevConvolutionSol_solvesCEVPDEOn {σ α A B : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    SolvesCEVPDEOn σ α (Set.Ioi 0) (cevConvolutionSol σ α Φ) :=
  solvesCEVPDEOn_congr_pos (fun t _ hx ↦ (cevConvolutionSol_eq_fellerIntegral hσ hα Φ t hx).symm)
    ((solvesCEVPDEOn_comp_fellerCoord_iff hσ hα).mpr
      (fellerConvolution_solvesFellerEqOn hσ hα hΦ_cont hΦ_bound))

end Papers.arxiv_2501_18721

end
