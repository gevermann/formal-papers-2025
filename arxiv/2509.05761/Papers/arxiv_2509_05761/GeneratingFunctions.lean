module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Spivey-type
   recurrence relation for fully degenerate Bell polynomials", arXiv:2509.05761v1,
   https://arxiv.org/abs/2509.05761v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05761.Definitions

import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Formal and Real-Analytic Exponential Generating Functions

1-to-1 recalls and specializations of formal, bivariate, and real exponential generating
functions and $\lambda \to 0$ limits for Kim and Kim (`arXiv:2509.05761v1`).
-/

@[expose] public section

namespace Papers.arxiv_2509_05761

open scoped Topology PowerSeries

/-! ### Formal one-variable EGFs -/

namespace PowerSeries

open _root_.PowerSeries (C X degExp degLog exp subst mk rescale invOneSubPow)

/-- Rising-Pochhammer series $\sum_{k=0}^{\infty} \langle \alpha \rangle_k \frac{X^k}{k!}$. -/
noncomputable abbrev ascPochhammerSeries (R : Type*) [CommRing R] [Algebra ℚ R] (alpha : R)
    : R⟦X⟧ :=
  _root_.PowerSeries.ascPochhammerSeries R alpha

section

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Derivative relation $(1 + \lambda X) L_\lambda'(X) = 1$ in $R\llbracket X \rrbracket$. -/
theorem one_add_C_mul_X_mul_derivative_degLog (lam : R) :
    (1 + C lam * X) * d⁄dX (degLog lam) = 1 :=
  _root_.PowerSeries.one_add_C_mul_X_mul_derivative_degLog lam

/-- Formal identity $e_\lambda^x(X) = \exp(x L_\lambda(X))$ in $R\llbracket X \rrbracket$. -/
theorem degExp_eq_exp_subst_degLog (lam x : R) :
    degExp lam x = (exp R).subst (C x * degLog lam) :=
  _root_.PowerSeries.degExp_eq_exp_subst_degLog lam x

/-- Reciprocal identity $(1 + \lambda X) e_\lambda^{-\lambda}(X) = 1$. -/
theorem one_add_C_mul_X_mul_degExp_neg (lam : R) :
    (1 + C lam * X) * degExp lam (-lam) = 1 :=
  _root_.PowerSeries.one_add_C_mul_X_mul_degExp_neg lam

/-- Power reciprocal identity $(1 + \lambda X)^m e_\lambda^{-m\lambda}(X) = 1$. -/
theorem one_add_C_mul_X_pow_mul_degExp_neg (lam : R) (m : ℕ) :
    (1 + C lam * X) ^ m * degExp lam (-((m : R) * lam)) = 1 :=
  _root_.PowerSeries.one_add_C_mul_X_pow_mul_degExp_neg lam m

/-- Formal EGF for fully degenerate Bell polynomials $\mathrm{Bel}_{n,\lambda}(x)$ (Eq. (9)). -/
theorem degExp_subst_fullyDegenerateBellPoly (lam x : R) :
    (degExp lam 1).subst (C x * (degExp lam 1 - 1)) =
      mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * fullyDegenerateBellPoly lam x n :=
  _root_.PowerSeries.degExp_subst_fullyDegenerateBellPoly lam x

/-- Formal EGF for fully degenerate Bell numbers $\mathrm{Bel}_{n,\lambda}$ (Eq. (9)). -/
theorem degExp_subst_fullyDegenerateBellNum (lam : R) :
    (degExp lam 1).subst (degExp lam 1 - 1) =
      mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * fullyDegenerateBellNum lam n :=
  _root_.PowerSeries.degExp_subst_fullyDegenerateBellNum lam

/-- Formal EGF for classical Bell polynomials $\phi_n(x)$ (Eq. (8)). -/
theorem exp_subst_bellPoly (x : R) :
    (exp R).subst (C x * (exp R - 1)) =
      mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * Combinatorics.touchardBellPoly n x := by
  simpa [_root_.PowerSeries.degExp_zero_left, _root_.PowerSeries.rescale_one] using
    _root_.PowerSeries.degExp_subst_fullyDegenerateBellPoly (0 : R) x

/-- Formal EGF for two-variable higher-order degenerate Fubini polynomials (Eq. (11)). -/
theorem twoVarDegFubiniPoly_egf (lam alpha x y : R) :
    (ascPochhammerSeries R alpha).subst (C x * (degExp lam 1 - 1)) * degExp lam y =
      mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * twoVarDegFubiniPoly lam alpha x y n :=
  _root_.PowerSeries.twoVarDegFubiniPoly_egf lam alpha x y

/-- Natural-number order form of the formal EGF for $F_{n,\lambda}^{(r)}(x, y)$. -/
theorem invOneSubPow_subst_degExp_mul_degExp (r : ℕ) (lam x y : R) :
    (invOneSubPow R r).val.subst (C x * (degExp lam 1 - 1)) * degExp lam y =
      mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * twoVarDegFubiniPoly lam (r : R) x y n :=
  _root_.PowerSeries.invOneSubPow_subst_degExp_mul_degExp r lam x y

/-- Classical formal EGF for two-variable higher-order Fubini polynomials (Eq. (11)). -/
theorem twoVarFubiniPoly_egf (alpha x y : R) :
    (ascPochhammerSeries R alpha).subst (C x * (exp R - 1)) * rescale y (exp R) =
      mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * twoVarFubiniPoly alpha x y n :=
  _root_.PowerSeries.twoVarFubiniPoly_egf alpha x y

/-- Formal EGF for degenerate Fubini polynomials $F_{n,\lambda}(x)$ (Eq. (14)). -/
theorem invOneSubPow_one_subst_degExp (lam x : R) :
    (invOneSubPow R 1).val.subst (C x * (degExp lam 1 - 1)) =
      mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateFubiniPoly lam x n :=
  _root_.PowerSeries.invOneSubPow_one_subst_degExp lam x

/-- Formal EGF for classical Fubini polynomials $F_n(x)$ (Eq. (13)). -/
theorem invOneSubPow_one_subst_exp (x : R) :
    (invOneSubPow R 1).val.subst (C x * (exp R - 1)) =
      mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * fubiniPoly x n :=
  _root_.PowerSeries.invOneSubPow_one_subst_exp x

end

end PowerSeries

/-! ### Bivariate addition laws in `MvPowerSeries (Fin 2) R` -/

namespace MvPowerSeries

open _root_.MvPowerSeries (X)

/-- Addition law for substituting a sum into `PowerSeries.exp R` in `MvPowerSeries τ R`. -/
theorem subst_exp_add {R τ : Type*} [CommRing R] [Algebra ℚ R] {a b : MvPowerSeries τ R}
    (ha : PowerSeries.HasSubst a) (hb : PowerSeries.HasSubst b) :
    (PowerSeries.exp R).subst (a + b) = (PowerSeries.exp R).subst a * (PowerSeries.exp R).subst b :=
  _root_.MvPowerSeries.subst_exp_add ha hb

/-- Bivariate addition law for `PowerSeries.degLog` in `MvPowerSeries (Fin 2) R`. -/
theorem degLog_subst_add {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    (PowerSeries.degLog lam).subst ((X (0 : Fin 2) : MvPowerSeries (Fin 2) R) + X 1) =
      (PowerSeries.degLog lam).subst (X 0) +
        (PowerSeries.degLog lam).subst (X 1 * (PowerSeries.degExp lam (-lam)).subst (X 0)) :=
  _root_.MvPowerSeries.degLog_subst_add lam

/-- Bivariate addition law for `PowerSeries.degExp` in `MvPowerSeries (Fin 2) R`. -/
theorem degExp_subst_add {R : Type*} [CommRing R] [Algebra ℚ R] (lam t : R) :
    (PowerSeries.degExp lam t).subst ((X (0 : Fin 2) : MvPowerSeries (Fin 2) R) + X 1) =
      (PowerSeries.degExp lam t).subst (X 0) *
        (PowerSeries.degExp lam t).subst (X 1 * (PowerSeries.degExp lam (-lam)).subst (X 0)) :=
  _root_.MvPowerSeries.degExp_subst_add lam t

end MvPowerSeries

/-! ### Convergent real exponential generating functions and λ → 0 limits -/

namespace Real

open _root_.Real (degenerateExp degenerateExp_zero_left degenerateExp_of_ne_zero exp exp_add)

/-- Convergent real series for $e_\lambda^x(t)$ ($\lambda \neq 0$, $|\lambda t| < 1$; Eq. (5)). -/
theorem hasSum_degenerateExp_of_ne_zero (lam x t : ℝ) (hlam : lam ≠ 0) (ht : |lam * t| < 1) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam x k * (t ^ k / (k.factorial : ℝ)))
      ((1 + lam * t) ^ (x / lam)) := by
  simpa [degenerateExp_of_ne_zero hlam] using _root_.Real.hasSum_degenerateExp ht

/-- Real addition law $e_\lambda(x + y) = e_\lambda(x)\, e_\lambda(y / (1 + \lambda x))$. -/
theorem degenerateExp_add_arg (lam x y : ℝ) (hx : 0 < 1 + lam * x) (hxy : 0 < 1 + lam * (x + y)) :
    degenerateExp lam 1 (x + y) =
      degenerateExp lam 1 x * degenerateExp lam 1 (y / (1 + lam * x)) := by
  by_cases hlam : lam = 0
  · subst hlam; simp [degenerateExp_zero_left, exp_add]
  · rw [degenerateExp_of_ne_zero hlam, degenerateExp_of_ne_zero hlam, degenerateExp_of_ne_zero hlam]
    have hdiv : 1 + lam * (y / (1 + lam * x)) = (1 + lam * (x + y)) / (1 + lam * x) := by
      field_simp [hx.ne']; ring
    rw [← _root_.Real.mul_rpow hx.le (hdiv ▸ (div_pos hxy hx).le), hdiv, mul_div_cancel₀ _ hx.ne']

/-- Convergent real EGF for degenerate Stirling numbers of the second kind (Eq. (6)). -/
theorem hasSum_degStirlingSecond_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)))
      ((degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) :=
  _root_.Real.hasSum_degStirlingSecond_div_factorial lam k ht

/-- Index-shifted convergent real EGF for degenerate Stirling numbers (Eq. (6)). -/
theorem hasSum_degStirlingSecond_add_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun m : ℕ ↦
        degenerateStirlingSecond lam (m + k) k * (t ^ (m + k) / ((m + k).factorial : ℝ)))
      ((degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) :=
  _root_.Real.hasSum_degStirlingSecond_add_div_factorial lam k ht

/-- Convergent real EGF for degenerate Bell polynomials (Eq. (7)). -/
theorem hasSum_degenerateBellPoly {lam : ℝ} (x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      (exp (x * (degenerateExp lam 1 t - 1))) :=
  _root_.Real.hasSum_degenerateBellPoly x ht

/-- `tsum` form of `Real.hasSum_degenerateBellPoly` (Eq. (7)). -/
theorem tsum_degenerateBellPoly {lam : ℝ} (x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    exp (x * (degenerateExp lam 1 t - 1)) =
      ∑' n : ℕ, degenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)) :=
  _root_.Real.tsum_degenerateBellPoly x ht

/-- Convergent real EGF for fully degenerate Bell polynomials (Eq. (9)). -/
theorem hasSum_fullyDegenerateBellPoly (lam x : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hx : |lam * x| * (degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦ fullyDegenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      (degenerateExp lam 1 (x * (degenerateExp lam 1 t - 1))) :=
  _root_.Real.hasSum_fullyDegenerateBellPoly lam x ht hx

/-- `tsum` form of `Real.hasSum_fullyDegenerateBellPoly` (Eq. (9)). -/
theorem tsum_fullyDegenerateBellPoly (lam x : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hx : |lam * x| * (degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    degenerateExp lam 1 (x * (degenerateExp lam 1 t - 1)) =
      ∑' n : ℕ, fullyDegenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)) :=
  _root_.Real.tsum_fullyDegenerateBellPoly lam x ht hx

/-- Convergent real EGF for fully degenerate Bell numbers (Eq. (9) at $x = 1$). -/
theorem hasSum_fullyDegenerateBellNum (lam : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (h1 : |lam| * (degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦ fullyDegenerateBellNum lam n * (t ^ n / (n.factorial : ℝ)))
      (degenerateExp lam 1 (degenerateExp lam 1 t - 1)) := by
  simpa [fullyDegenerateBellNum_def] using
    _root_.Real.hasSum_fullyDegenerateBellPoly lam 1 ht (by simpa using h1)

/-- Convergent real EGF for two-variable higher-order degenerate Fubini polynomials (Eq. (11)). -/
theorem hasSum_twoVarDegFubiniPoly (lam alpha x y : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hx : |x| * (degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦ twoVarDegFubiniPoly lam alpha x y n * (t ^ n / (n.factorial : ℝ)))
      ((1 - x * (degenerateExp lam 1 t - 1)) ^ (-alpha) * degenerateExp lam y t) :=
  _root_.Real.hasSum_twoVarDegFubiniPoly lam alpha x y ht hx

/-- `tsum` form of `Real.hasSum_twoVarDegFubiniPoly` (Eq. (11)). -/
theorem tsum_twoVarDegFubiniPoly (lam alpha x y : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hx : |x| * (degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    (1 - x * (degenerateExp lam 1 t - 1)) ^ (-alpha) * degenerateExp lam y t =
      ∑' n : ℕ, twoVarDegFubiniPoly lam alpha x y n * (t ^ n / (n.factorial : ℝ)) :=
  _root_.Real.tsum_twoVarDegFubiniPoly lam alpha x y ht hx

/-- Convergent real EGF for two-variable higher-order classical Fubini polynomials (Eq. (11)). -/
theorem hasSum_twoVarFubiniPoly (alpha x y : ℝ) {t : ℝ} (hx : |x| * (exp |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦ twoVarFubiniPoly alpha x y n * (t ^ n / (n.factorial : ℝ)))
      ((1 - x * (exp t - 1)) ^ (-alpha) * exp (y * t)) :=
  _root_.Real.hasSum_twoVarFubiniPoly alpha x y hx

/-- `tsum` form of `Real.hasSum_twoVarFubiniPoly` (Eq. (11)). -/
theorem tsum_twoVarFubiniPoly (alpha x y : ℝ) {t : ℝ} (hx : |x| * (exp |t| - 1) < 1) :
    (1 - x * (exp t - 1)) ^ (-alpha) * exp (y * t) =
      ∑' n : ℕ, twoVarFubiniPoly alpha x y n * (t ^ n / (n.factorial : ℝ)) :=
  _root_.Real.tsum_twoVarFubiniPoly alpha x y hx

/-- Convergent real EGF for degenerate Fubini polynomials (Eq. (14)). -/
theorem hasSum_degenerateFubiniPoly (lam x : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hx : |x| * (degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦ degenerateFubiniPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      ((1 - x * (degenerateExp lam 1 t - 1))⁻¹) :=
  _root_.Real.hasSum_degenerateFubiniPoly lam x ht hx

/-- Convergent real EGF for classical Fubini polynomials (Eq. (13)). -/
theorem hasSum_fubiniPoly {x t : ℝ} (hxt : |x| * (exp |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦ fubiniPoly x n * (t ^ n / (n.factorial : ℝ)))
      ((1 - x * (exp t - 1))⁻¹) :=
  _root_.Real.hasSum_fubiniPoly hxt

/-- Convergent real EGF for classical Bell polynomials (Eq. (8)). -/
theorem hasSum_touchardBellPoly (x t : ℝ) :
    HasSum (fun n : ℕ ↦ Combinatorics.touchardBellPoly n x * (t ^ n / (n.factorial : ℝ)))
      (exp (x * (exp t - 1))) := by
  simpa [degenerateExp_zero_left] using
    _root_.Real.hasSum_fullyDegenerateBellPoly (0 : ℝ) x (t := t) (by norm_num) (by norm_num)

/-- `tsum` form of `Real.hasSum_touchardBellPoly` (Eq. (8)). -/
theorem tsum_touchardBellPoly (x t : ℝ) :
    exp (x * (exp t - 1)) =
      ∑' n : ℕ, Combinatorics.touchardBellPoly n x * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_touchardBellPoly x t).tsum_eq.symm

/-- Limit $\lim_{\lambda \to 0} (x)_{n,\lambda} = x^n$ over $\mathbb{R}$. -/
theorem tendsto_degenerateDescFactorial_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateDescFactorial lam x n) (𝓝 0) (𝓝 (x ^ n)) := by
  simpa using (show Continuous fun lam : ℝ ↦ degenerateDescFactorial lam x n by
    simp only [degenerateDescFactorial_def]; fun_prop).tendsto 0

/-- Limit $\lim_{\lambda \to 0} {n \brace k}_\lambda = {n \brace k}$ over $\mathbb{R}$. -/
theorem tendsto_degenerateStirlingSecond_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateStirlingSecond lam n k) (𝓝 0)
      (𝓝 (n.stirlingSecond k : ℝ)) := by
  simpa using (show Continuous fun lam : ℝ ↦ degenerateStirlingSecond lam n k by
    simp only [degenerateStirlingSecond_def, degenerateStirlingFirst_def]; fun_prop).tendsto 0

/-- Limit $\lim_{\lambda \to 0} \phi_{n,\lambda}(x) = \phi_n(x)$ over $\mathbb{R}$. -/
theorem tendsto_degenerateBellPoly_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateBellPoly lam x n) (𝓝 0) (𝓝 (bellPoly x n)) := by
  simpa [bellPoly_def] using (show Continuous fun lam : ℝ ↦ degenerateBellPoly lam x n by
    simp only [degenerateBellPoly_def, degenerateStirlingSecond_def, degenerateStirlingFirst_def]
    fun_prop).tendsto 0

/-- Limit $\lim_{\lambda \to 0} \mathrm{Bel}_{n,\lambda}(x) = \phi_n(x)$ (Eq. (10)). -/
theorem tendsto_fullyDegenerateBellPoly_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ fullyDegenerateBellPoly lam x n) (𝓝 0) (𝓝 (bellPoly x n)) :=
  _root_.Real.tendsto_fullyDegenerateBellPoly_zero x n

/-- Limit $\lim_{\lambda \to 0} \mathrm{Bel}_{n,\lambda} = \phi_n$ over $\mathbb{R}$ (Eq. (10)). -/
theorem tendsto_fullyDegenerateBellNum_zero (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ fullyDegenerateBellNum lam n) (𝓝 0) (𝓝 (Nat.bell n : ℝ)) :=
  _root_.Real.tendsto_fullyDegenerateBellNum_zero n

/-- Limit $\lim_{\lambda \to 0} F_{n,\lambda}^{(\alpha)}(x, y) = F_n^{(\alpha)}(x, y)$. -/
theorem tendsto_twoVarDegFubiniPoly_zero (alpha x y : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ twoVarDegFubiniPoly lam alpha x y n) (𝓝 0)
      (𝓝 (twoVarFubiniPoly alpha x y n)) :=
  _root_.Real.tendsto_twoVarDegFubiniPoly_zero alpha x y n

/-- Limit $\lim_{\lambda \to 0} F_{n,\lambda}(x) = F_n(x)$ (Eqs. (13)--(14)). -/
theorem tendsto_degenerateFubiniPoly_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateFubiniPoly lam x n) (𝓝 0) (𝓝 (fubiniPoly x n)) := by
  simpa [twoVarDegFubiniPoly_one_zero_snd, twoVarFubiniPoly_one_zero_snd] using
    tendsto_twoVarDegFubiniPoly_zero (1 : ℝ) x 0 n

/-- Limit $\lim_{\lambda \to 0} F_{n,\lambda}^{(1)}(x, 0) = F_n(x)$ over $\mathbb{R}$. -/
theorem tendsto_twoVarDegFubiniPoly_one_zero_snd_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ twoVarDegFubiniPoly lam 1 x 0 n) (𝓝 0) (𝓝 (fubiniPoly x n)) := by
  simpa [twoVarDegFubiniPoly_one_zero_snd] using tendsto_degenerateFubiniPoly_zero x n

end Real

end Papers.arxiv_2509_05761
