module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Vinet, Alexei Zhedanov, "Eigenvalue
   equations for sieved polynomials or proving Askey right again", arXiv:2507.03862,
   https://arxiv.org/abs/2507.03862. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03862.CmvEigenvalue

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Self-Adjointness of the Sieved Dunkl Operator $L(N)$ on the Unit Circle

Formalizes the self-adjointness theorem (`\label{Prop2}`, Eqs. (5.28)–(5.37)) in Section 5 of
Vinet and Zhedanov, *Eigenvalue equations for sieved polynomials or proving Askey right again*
(`arXiv:2507.03862`):

* **Hermitian unit-circle inner product**: `sievedUnitCircleInner`.
* **Weight symmetries and global differentiability**: reflection invariance
  `sievedJacobiWeight_refl`, $2\pi$-periodicity `sievedJacobiWeight_periodic`, factorization
  `sievedJacobiWeight_eq_abs_sin_mul`, interior derivative `hasDerivAt_sievedJacobiWeight`, and
  global differentiability `hasDerivAt_sievedJacobiWeight_of_pos` for $\alpha, \beta > 0$.
* **Adjoint coefficient identities on $|z| = 1$**: `star_sievedDunklCoeffB`,
  `sievedDunklCoeffB_sub_inv`, `sievedDunklOpL_selfAdjoint_weight`, and
  the reflection-adjoint coefficient relation `sievedDunklCoeffA_refl_eq_star` /
  `star_sievedDunklCoeffA_refl` ($R_k A_k(z)^* = A_k(z) R_k$) for both even and odd $N$.
* **Formal adjoint operator identity**: `sievedDunklOpL_adjoint` and
  `sievedDunklOpL_adjoint_mul_weight` ($L(N)^\dagger \rho(\theta; N) = \rho(\theta; N) L(N)$).
* **Integral self-adjointness on the unit circle**:
  `sievedUnitCircleInner_sievedDunklOpL` for $C^1$ functions on the unit circle and
  `sievedUnitCircleInner_sievedDunklOpL_laurent` for all Laurent polynomials
  $f, g \in \mathbb{C}[z, z^{-1}]$.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_03862

open Finset MeasureTheory Real
open scoped LaurentPolynomial

/-! ### Hermitian Unit-Circle Inner Product and Weight Properties -/

/-- Hermitian unit-circle inner product
$(f(z), g(z)) = \int_0^{2\pi} f(e^{i\theta}) \overline{g(e^{i\theta})} \rho(\theta; N)\, d\theta$
with respect to the sieved Jacobi weight $\rho(\theta; N)$. -/
def sievedUnitCircleInner (α β : ℝ) (N : ℕ) (f g : ℂ → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    f (Complex.exp (Complex.I * θ)) * starRingEnd ℂ (g (Complex.exp (Complex.I * θ))) *
      (sievedJacobiWeight α β N θ : ℂ)

theorem sievedUnitCircleInner_def (α β : ℝ) (N : ℕ) (f g : ℂ → ℂ) :
    sievedUnitCircleInner α β N f g =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Complex.exp (Complex.I * θ)) * starRingEnd ℂ (g (Complex.exp (Complex.I * θ))) *
          (sievedJacobiWeight α β N θ : ℂ) := rfl

/-- Reflection invariance $R_k \rho(\theta; N) = \rho(\theta; N)$ of the sieved Jacobi weight. -/
theorem sievedJacobiWeight_refl (α β : ℝ) {N : ℕ} (hN : N ≠ 0) (k : ℕ) (θ : ℝ) :
    sievedJacobiWeight α β N (-θ + 2 * Real.pi * (k : ℝ) / (N : ℝ)) =
      sievedJacobiWeight α β N θ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hangle : (N : ℝ) * (-θ + 2 * Real.pi * (k : ℝ) / (N : ℝ)) =
      -(N : ℝ) * θ + (k : ℝ) * (2 * Real.pi) := by field_simp [hN']
  rw [sievedJacobiWeight_def, sievedJacobiWeight_def, hangle, Real.cos_add_nat_mul_two_pi,
    neg_mul, Real.cos_neg]

/-- $2\pi$-periodicity of the sieved Jacobi weight $\rho(\theta; N)$. -/
theorem sievedJacobiWeight_periodic (α β : ℝ) (N : ℕ) :
    Function.Periodic (sievedJacobiWeight α β N) (2 * Real.pi) := by
  intro θ
  rw [sievedJacobiWeight_def, sievedJacobiWeight_def, mul_add,
    Real.cos_add_nat_mul_two_pi]

/-- Factorization $\rho(\theta; N) = |\sin(N\theta)| (1 - \cos(N\theta))^\alpha
(1 + \cos(N\theta))^\beta$ valid for all $\alpha, \beta \ge 0$. -/
theorem sievedJacobiWeight_eq_abs_sin_mul {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (N : ℕ) (θ : ℝ) :
    sievedJacobiWeight α β N θ =
      |Real.sin ((N : ℝ) * θ)| * (1 - Real.cos ((N : ℝ) * θ)) ^ α *
        (1 + Real.cos ((N : ℝ) * θ)) ^ β := by
  have h1 : 0 ≤ 1 - Real.cos ((N : ℝ) * θ) := sub_nonneg.mpr (Real.cos_le_one _)
  have h2 : 0 ≤ 1 + Real.cos ((N : ℝ) * θ) := by linarith [Real.neg_one_le_cos ((N : ℝ) * θ)]
  have h1_rpow : (1 - Real.cos ((N : ℝ) * θ)) ^ (α + 1 / 2) =
      (1 - Real.cos ((N : ℝ) * θ)) ^ α * (1 - Real.cos ((N : ℝ) * θ)) ^ (1 / 2 : ℝ) := by
    by_cases h0 : 1 - Real.cos ((N : ℝ) * θ) = 0
    · rw [h0, Real.zero_rpow (by linarith : α + 1 / 2 ≠ 0),
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero]
    · exact Real.rpow_add (lt_of_le_of_ne h1 (Ne.symm h0)) α (1 / 2)
  have h2_rpow : (1 + Real.cos ((N : ℝ) * θ)) ^ (β + 1 / 2) =
      (1 + Real.cos ((N : ℝ) * θ)) ^ β * (1 + Real.cos ((N : ℝ) * θ)) ^ (1 / 2 : ℝ) := by
    by_cases h0 : 1 + Real.cos ((N : ℝ) * θ) = 0
    · rw [h0, Real.zero_rpow (by linarith : β + 1 / 2 ≠ 0),
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero]
    · exact Real.rpow_add (lt_of_le_of_ne h2 (Ne.symm h0)) β (1 / 2)
  have hsqrt : (1 - Real.cos ((N : ℝ) * θ)) ^ (1 / 2 : ℝ) *
      (1 + Real.cos ((N : ℝ) * θ)) ^ (1 / 2 : ℝ) = |Real.sin ((N : ℝ) * θ)| := by
    rw [← Real.mul_rpow h1 h2,
      show (1 - Real.cos ((N : ℝ) * θ)) * (1 + Real.cos ((N : ℝ) * θ)) =
        Real.sin ((N : ℝ) * θ) ^ 2 by linear_combination -(Real.sin_sq_add_cos_sq ((N : ℝ) * θ)),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  rw [sievedJacobiWeight_def, h1_rpow, h2_rpow]
  linear_combination
    (1 - Real.cos ((N : ℝ) * θ)) ^ α * (1 + Real.cos ((N : ℝ) * θ)) ^ β * hsqrt

theorem sievedJacobiWeight_eq_zero_of_sin_eq_zero {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (N : ℕ)
    {θ : ℝ} (hsin : Real.sin ((N : ℝ) * θ) = 0) : sievedJacobiWeight α β N θ = 0 := by
  rw [sievedJacobiWeight_eq_abs_sin_mul hα hβ, hsin, abs_zero, zero_mul, zero_mul]

/-- Logarithmic derivative of $\rho(\theta; N)$ away from $\cos(N\theta) = \pm 1$. -/
theorem hasDerivAt_sievedJacobiWeight (α β : ℝ) (N : ℕ) {θ : ℝ}
    (hc1 : -1 < Real.cos ((N : ℝ) * θ)) (hc2 : Real.cos ((N : ℝ) * θ) < 1) :
    HasDerivAt (sievedJacobiWeight α β N)
      (((N : ℝ) * Real.sin ((N : ℝ) * θ) / (1 - Real.cos ((N : ℝ) * θ) ^ 2)) *
        ((α + β + 1) * Real.cos ((N : ℝ) * θ) + (α - β)) * sievedJacobiWeight α β N θ) θ := by
  have h1pos : 0 < 1 - Real.cos ((N : ℝ) * θ) := by linarith
  have h2pos : 0 < 1 + Real.cos ((N : ℝ) * θ) := by linarith
  have hd_angle : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * t) (N : ℝ) θ := by
    simpa using (hasDerivAt_id θ).const_mul (N : ℝ)
  have hd_cos : HasDerivAt (fun t : ℝ ↦ Real.cos ((N : ℝ) * t))
      (-Real.sin ((N : ℝ) * θ) * (N : ℝ)) θ :=
    (Real.hasDerivAt_cos ((N : ℝ) * θ)).comp θ hd_angle
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos ((N : ℝ) * t))
      (0 - (-Real.sin ((N : ℝ) * θ) * (N : ℝ))) θ := (hasDerivAt_const θ (1 : ℝ)).sub hd_cos
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - Real.cos ((N : ℝ) * t)) ^ (α + 1 / 2)) _ θ :=
    hsub.rpow_const (Or.inl h1pos.ne')
  have hadd : HasDerivAt (fun t : ℝ ↦ 1 + Real.cos ((N : ℝ) * t))
      (0 + (-Real.sin ((N : ℝ) * θ) * (N : ℝ))) θ := (hasDerivAt_const θ (1 : ℝ)).add hd_cos
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 + Real.cos ((N : ℝ) * t)) ^ (β + 1 / 2)) _ θ :=
    hadd.rpow_const (Or.inl h2pos.ne')
  have hmul : HasDerivAt (sievedJacobiWeight α β N) _ θ := hd1.mul hd2
  refine hmul.congr_deriv ?_; rw [sievedJacobiWeight_def]
  have hr1 : (1 - Real.cos ((N : ℝ) * θ)) ^ (α + 1 / 2) =
      (1 - Real.cos ((N : ℝ) * θ)) ^ (α + 1 / 2 - 1) * (1 - Real.cos ((N : ℝ) * θ)) := by
    rw [← Real.rpow_add_one h1pos.ne', sub_add_cancel]
  have hr2 : (1 + Real.cos ((N : ℝ) * θ)) ^ (β + 1 / 2) =
      (1 + Real.cos ((N : ℝ) * θ)) ^ (β + 1 / 2 - 1) * (1 + Real.cos ((N : ℝ) * θ)) := by
    rw [← Real.rpow_add_one h2pos.ne', sub_add_cancel]
  have hsq_ne : 1 - Real.cos ((N : ℝ) * θ) ^ 2 ≠ 0 := by
    rw [show 1 - Real.cos ((N : ℝ) * θ) ^ 2 =
      (1 - Real.cos ((N : ℝ) * θ)) * (1 + Real.cos ((N : ℝ) * θ)) by ring]
    exact mul_ne_zero h1pos.ne' h2pos.ne'
  rw [hr1, hr2]; field_simp [hsq_ne]; ring

/-- Global derivative of $\rho(\theta; N)$ for $\alpha, \beta > 0$, vanishing wherever
$\sin(N\theta) = 0$. -/
def sievedJacobiWeightDeriv (α β : ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  if Real.sin ((N : ℝ) * θ) = 0 then 0
  else ((N : ℝ) * Real.sin ((N : ℝ) * θ) / (1 - Real.cos ((N : ℝ) * θ) ^ 2)) *
    ((α + β + 1) * Real.cos ((N : ℝ) * θ) + (α - β)) * sievedJacobiWeight α β N θ

/-- For $\alpha > 0$ and $\beta > 0$, the sieved Jacobi weight $\rho(\theta; N)$ is everywhere
differentiable on $\mathbb{R}$ with derivative `sievedJacobiWeightDeriv`. -/
theorem hasDerivAt_sievedJacobiWeight_of_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N : ℕ)
    (θ : ℝ) : HasDerivAt (sievedJacobiWeight α β N) (sievedJacobiWeightDeriv α β N θ) θ := by
  by_cases hsin : Real.sin ((N : ℝ) * θ) = 0
  · simp only [sievedJacobiWeightDeriv, hsin, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : sievedJacobiWeight α β N θ = 0 :=
      sievedJacobiWeight_eq_zero_of_sin_eq_zero hα.le hβ.le N hsin
    have hsq : Real.cos ((N : ℝ) * θ) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq ((N : ℝ) * θ)
      rw [hsin, sq, zero_mul, zero_add] at this; exact this
    have hbound : ∀ t : ℝ,
        ‖t⁻¹ • (sievedJacobiWeight α β N (θ + t) - sievedJacobiWeight α β N θ)‖ ≤
          (N : ℝ) * ((1 - Real.cos ((N : ℝ) * (θ + t))) ^ α *
            (1 + Real.cos ((N : ℝ) * (θ + t))) ^ β) := by
      intro t
      rw [h0, sub_zero, sievedJacobiWeight_eq_abs_sin_mul hα.le hβ.le N (θ + t),
        smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_inv, abs_abs,
        abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith [Real.neg_one_le_cos ((N : ℝ) * (θ + t))]) _)]
      have hsin_le : |Real.sin ((N : ℝ) * (θ + t))| ≤ (N : ℝ) * |t| := by
        have hdiff : Real.sin ((N : ℝ) * (θ + t)) =
            Real.sin ((N : ℝ) * (θ + t)) - Real.sin ((N : ℝ) * θ) := by rw [hsin, sub_zero]
        rw [hdiff]
        calc |Real.sin ((N : ℝ) * (θ + t)) - Real.sin ((N : ℝ) * θ)|
            ≤ |(N : ℝ) * (θ + t) - (N : ℝ) * θ| := Real.abs_sin_sub_sin_le _ _
          _ = (N : ℝ) * |t| := by
                rw [show (N : ℝ) * (θ + t) - (N : ℝ) * θ = (N : ℝ) * t by ring, abs_mul,
                  abs_of_nonneg (Nat.cast_nonneg N)]
      have hratio : |t|⁻¹ * |Real.sin ((N : ℝ) * (θ + t))| ≤ (N : ℝ) := by
        by_cases ht : t = 0
        · rw [ht, abs_zero, inv_zero, zero_mul]; exact Nat.cast_nonneg N
        · rw [inv_mul_le_iff₀ (abs_pos.mpr ht)]
          simpa [mul_comm] using hsin_le
      have hprod_nn : 0 ≤ (1 - Real.cos ((N : ℝ) * (θ + t))) ^ α *
          (1 + Real.cos ((N : ℝ) * (θ + t))) ^ β :=
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) _)
          (Real.rpow_nonneg (by linarith [Real.neg_one_le_cos ((N : ℝ) * (θ + t))]) _)
      calc |t|⁻¹ * (|Real.sin ((N : ℝ) * (θ + t))| * (1 - Real.cos ((N : ℝ) * (θ + t))) ^ α *
            (1 + Real.cos ((N : ℝ) * (θ + t))) ^ β)
          = (|t|⁻¹ * |Real.sin ((N : ℝ) * (θ + t))|) *
              ((1 - Real.cos ((N : ℝ) * (θ + t))) ^ α *
                (1 + Real.cos ((N : ℝ) * (θ + t))) ^ β) := by ring
        _ ≤ (N : ℝ) * ((1 - Real.cos ((N : ℝ) * (θ + t))) ^ α *
              (1 + Real.cos ((N : ℝ) * (θ + t))) ^ β) :=
            mul_le_mul_of_nonneg_right hratio hprod_nn
    have htend0 : Filter.Tendsto
        (fun t : ℝ ↦ (N : ℝ) * ((1 - Real.cos ((N : ℝ) * (θ + t))) ^ α *
          (1 + Real.cos ((N : ℝ) * (θ + t))) ^ β)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hcont : Continuous (fun t : ℝ ↦ (N : ℝ) * ((1 - Real.cos ((N : ℝ) * (θ + t))) ^ α *
          (1 + Real.cos ((N : ℝ) * (θ + t))) ^ β)) :=
        continuous_const.mul
          (((continuous_const.sub (Real.continuous_cos.comp
            (continuous_const.mul (continuous_const.add continuous_id)))).rpow_const
              fun _ ↦ Or.inr hα.le).mul
          ((continuous_const.add (Real.continuous_cos.comp
            (continuous_const.mul (continuous_const.add continuous_id)))).rpow_const
              fun _ ↦ Or.inr hβ.le))
      have hval0 : (N : ℝ) * ((1 - Real.cos ((N : ℝ) * (θ + 0))) ^ α *
          (1 + Real.cos ((N : ℝ) * (θ + 0))) ^ β) = 0 := by
        rw [add_zero]
        rcases sq_eq_one_iff.mp hsq with hc | hc
        · rw [hc, sub_self, Real.zero_rpow hα.ne', zero_mul, mul_zero]
        · rw [hc, add_neg_cancel, Real.zero_rpow hβ.ne', mul_zero, mul_zero]
      exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
        (by rw [hval0])
    exact squeeze_zero_norm (fun t ↦ hbound t) htend0
  · simp only [sievedJacobiWeightDeriv, hsin, ↓reduceIte]
    have hcos_sq : 1 - Real.cos ((N : ℝ) * θ) ^ 2 = Real.sin ((N : ℝ) * θ) ^ 2 := by
      linear_combination -(Real.sin_sq_add_cos_sq ((N : ℝ) * θ))
    have hsin_sq_pos : 0 < Real.sin ((N : ℝ) * θ) ^ 2 := sq_pos_of_ne_zero hsin
    have habs : |Real.cos ((N : ℝ) * θ)| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; linarith
    rcases abs_lt.mp habs with ⟨hc1, hc2⟩
    exact hasDerivAt_sievedJacobiWeight α β N hc1 hc2

/-! ### Adjoint Coefficient Identities on the Unit Circle -/

private lemma star_eq_inv_of_mul_star_eq_one {z : ℂ} (hz : z * starRingEnd ℂ z = 1) :
    starRingEnd ℂ z = z⁻¹ := by
  have hz0 : z ≠ 0 := by intro h0; rw [h0, zero_mul] at hz; exact zero_ne_one hz
  exact eq_inv_of_mul_eq_one_right hz

private lemma primRoot_mul_star_eq_one {N : ℕ} (hN : 0 < N) {q : ℂ} (hq : IsPrimitiveRoot q N) :
    q * starRingEnd ℂ q = 1 := by
  have hnorm_pow : ‖q‖ ^ N = 1 := by rw [← norm_pow, hq.pow_eq_one, norm_one]
  have hnorm : ‖q‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖q‖ ^ N < 1 ^ N := pow_lt_pow_left₀ hlt (norm_nonneg q) hN.ne'
      rw [one_pow] at this; linarith
    · have : 1 ^ N < ‖q‖ ^ N := pow_lt_pow_left₀ hgt zero_le_one hN.ne'
      rw [one_pow] at this; linarith
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]

private lemma exp_I_mul_star_eq_one (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) *
      starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]

/-- On the unit circle $|z| = 1$ with real parameters $\alpha, \beta \in \mathbb{R}$,
$B^*(z) = B(z^{-1})$. -/
theorem star_sievedDunklCoeffB (α β : ℝ) (N : ℕ) {z : ℂ} (hz : z * starRingEnd ℂ z = 1) :
    starRingEnd ℂ (sievedDunklCoeffB (α : ℂ) (β : ℂ) N z) =
      sievedDunklCoeffB (α : ℂ) (β : ℂ) N z⁻¹ := by
  have hstar : starRingEnd ℂ z = z⁻¹ := star_eq_inv_of_mul_star_eq_one hz
  rw [sievedDunklCoeffB_def, sievedDunklCoeffB_def]
  simp only [map_mul, map_div₀, map_add, map_sub, map_pow, map_natCast, map_one,
    Complex.conj_ofReal, hstar]

private lemma coeffB_sub_inv_aux (α β : ℂ) (N : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (N : ℂ) * (((α + β + 1) * w ^ 2 + (α - β) * w) / (w ^ 2 - 1)) -
      (N : ℂ) * (((α + β + 1) * (w ^ 2)⁻¹ + (α - β) * w⁻¹) / ((w ^ 2)⁻¹ - 1)) =
      (N : ℂ) / (w - w⁻¹) * ((α + β + 1) * (w + w⁻¹) + 2 * (α - β)) := by
  have hw2_ne : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have h1 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have h2 : w ^ 2 * (w ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hw2_ne
  rw [← mul_div_mul_left ((α + β + 1) * (w ^ 2)⁻¹ + (α - β) * w⁻¹) ((w ^ 2)⁻¹ - 1) hw2_ne,
    show w ^ 2 * ((α + β + 1) * (w ^ 2)⁻¹ + (α - β) * w⁻¹) =
      (α + β + 1) * (w ^ 2 * (w ^ 2)⁻¹) + (α - β) * w * (w * w⁻¹) by ring,
    show w ^ 2 * ((w ^ 2)⁻¹ - 1) = w ^ 2 * (w ^ 2)⁻¹ - w ^ 2 by ring, div_mul_eq_mul_div,
    ← mul_div_mul_left ((N : ℂ) * ((α + β + 1) * (w + w⁻¹) + 2 * (α - β))) (w - w⁻¹) hw,
    show w * ((N : ℂ) * ((α + β + 1) * (w + w⁻¹) + 2 * (α - β))) =
      (N : ℂ) * ((α + β + 1) * (w ^ 2 + w * w⁻¹) + 2 * (α - β) * w) by ring,
    show w * (w - w⁻¹) = w ^ 2 - w * w⁻¹ by ring,
    h1, h2, show 1 - w ^ 2 = -(w ^ 2 - 1) by ring, div_neg]; ring

/-- Unit-circle identity $B(z) - B(z^{-1}) = \frac{N}{z^N - z^{-N}}
\left((\alpha+\beta+1)(z^N + z^{-N}) + 2(\alpha-\beta)\right)$. -/
theorem sievedDunklCoeffB_sub_inv (α β : ℂ) (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sievedDunklCoeffB α β N z - sievedDunklCoeffB α β N z⁻¹ =
      (N : ℂ) / (z ^ N - (z ^ N)⁻¹) * ((α + β + 1) * (z ^ N + (z ^ N)⁻¹) + 2 * (α - β)) := by
  rw [sievedDunklCoeffB_def, sievedDunklCoeffB_def]
  simp only [inv_pow, show z ^ (2 * N) = (z ^ N) ^ 2 by rw [mul_comm, pow_mul]]
  exact coeffB_sub_inv_aux α β N (pow_ne_zero N hz)

/-- Pointwise weight differential identity:
$-i \partial_\theta \rho(\theta; N) = (B(e^{i\theta}) - B^*(e^{i\theta})) \rho(\theta; N)$
whenever $\sin(N\theta) \ne 0$. -/
theorem sievedDunklOpL_selfAdjoint_weight (α β : ℝ) (N : ℕ) {θ : ℝ}
    (hsin : Real.sin ((N : ℝ) * θ) ≠ 0) :
    -Complex.I * ((deriv (sievedJacobiWeight α β N) θ : ℝ) : ℂ) =
      (sievedDunklCoeffB (α : ℂ) (β : ℂ) N (Complex.exp (Complex.I * (θ : ℂ))) -
        starRingEnd ℂ (sievedDunklCoeffB (α : ℂ) (β : ℂ) N
          (Complex.exp (Complex.I * (θ : ℂ))))) *
        (sievedJacobiWeight α β N θ : ℂ) := by
  rw [star_sievedDunklCoeffB α β N (exp_I_mul_star_eq_one θ)]
  have hcos_sq : 1 - Real.cos ((N : ℝ) * θ) ^ 2 = Real.sin ((N : ℝ) * θ) ^ 2 := by
    linear_combination -(Real.sin_sq_add_cos_sq ((N : ℝ) * θ))
  have hsin_sq_pos : 0 < Real.sin ((N : ℝ) * θ) ^ 2 := sq_pos_of_ne_zero hsin
  have habs : |Real.cos ((N : ℝ) * θ)| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; linarith
  rcases abs_lt.mp habs with ⟨hc1, hc2⟩
  rw [(hasDerivAt_sievedJacobiWeight α β N hc1 hc2).deriv, hcos_sq]
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  let t : ℂ := (((N : ℝ) * θ : ℝ) : ℂ)
  have hzN : z ^ N = Complex.exp (t * Complex.I) := by
    dsimp only [z, t]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsum : z ^ N + (z ^ N)⁻¹ = 2 * ((Real.cos ((N : ℝ) * θ) : ℝ) : ℂ) := by
    rw [hzN, ← Complex.exp_neg, show -(t * Complex.I) = (-t) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos]; ring
  have hdiff : z ^ N - (z ^ N)⁻¹ = 2 * Complex.I * ((Real.sin ((N : ℝ) * θ) : ℝ) : ℂ) := by
    rw [hzN, ← Complex.exp_neg, show -(t * Complex.I) = (-t) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]; ring
  have hsinC : ((Real.sin ((N : ℝ) * θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin
  rw [sievedDunklCoeffB_sub_inv (α : ℂ) (β : ℂ) N (Complex.exp_ne_zero _), hsum, hdiff]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one]
  field_simp [hsinC, Complex.I_ne_zero]
  linear_combination -(N : ℂ) * (sievedJacobiWeight α β N θ : ℂ) *
    (((α : ℂ) + (β : ℂ) + 1) * ((Real.cos ((N : ℝ) * θ) : ℝ) : ℂ) + ((α : ℂ) - (β : ℂ))) *
    Complex.I_mul_I

/-- For $\alpha > 0$ and $\beta > 0$, the differential weight identity
$-i \partial_\theta \rho(\theta; N) = (B(e^{i\theta}) - B^*(e^{i\theta})) \rho(\theta; N)$ holds
at **every** $\theta \in \mathbb{R}$. -/
theorem sievedDunklOpL_selfAdjoint_weight_everywhere {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (N : ℕ) (θ : ℝ) :
    -Complex.I * ((sievedJacobiWeightDeriv α β N θ : ℝ) : ℂ) =
      (sievedDunklCoeffB (α : ℂ) (β : ℂ) N (Complex.exp (Complex.I * (θ : ℂ))) -
        starRingEnd ℂ (sievedDunklCoeffB (α : ℂ) (β : ℂ) N
          (Complex.exp (Complex.I * (θ : ℂ))))) *
        (sievedJacobiWeight α β N θ : ℂ) := by
  by_cases hsin : Real.sin ((N : ℝ) * θ) = 0
  · simp only [sievedJacobiWeightDeriv, hsin, ↓reduceIte]
    rw [sievedJacobiWeight_eq_zero_of_sin_eq_zero hα.le hβ.le N hsin]
    simp
  · rw [← (hasDerivAt_sievedJacobiWeight_of_pos hα hβ N θ).deriv]
    exact sievedDunklOpL_selfAdjoint_weight α β N hsin

/-- Reflection-adjoint coefficient identity $A_k(q^k / z; N) = A_k(z; N)^*$ on the unit circle
$|z| = 1$ for real parameters $\alpha, \beta \in \mathbb{R}$ and any primitive $N$-th root of
unity $q$ (both even and odd $N$; proof of `\label{Prop2}`). -/
theorem sievedDunklCoeffA_refl_eq_star (α β : ℝ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (k : ℕ) {z : ℂ} (hz : z * starRingEnd ℂ z = 1) :
    sievedDunklCoeffA (α : ℂ) (β : ℂ) q N k (q ^ k / z) =
      starRingEnd ℂ (sievedDunklCoeffA (α : ℂ) (β : ℂ) q N k z) := by
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  have hz0 : z ≠ 0 := by intro h0; rw [h0, zero_mul] at hz; exact zero_ne_one hz
  have hq_star : starRingEnd ℂ q = q⁻¹ :=
    star_eq_inv_of_mul_star_eq_one (primRoot_mul_star_eq_one hN hq)
  have hz_star : starRingEnd ℂ z = z⁻¹ := star_eq_inv_of_mul_star_eq_one hz
  have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq0
  have hz20 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
  have hqkz0 : q ^ k * z ^ 2 ≠ 0 := mul_ne_zero hqk0 hz20
  have hqk_mul : q ^ k * (q ^ k)⁻¹ = 1 := mul_inv_cancel₀ hqk0
  have hz2_mul : z ^ 2 * (z ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hz20
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
  · have hNe : Even (2 * M) := even_two_mul M
    have hsig_star : starRingEnd ℂ (sievedDunklSigma (α : ℂ) (β : ℂ) k) =
        sievedDunklSigma (α : ℂ) (β : ℂ) k := by
      rw [sievedDunklSigma_def]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, Complex.conj_ofReal]
    simp only [sievedDunklCoeffA_def, hNe, ↓reduceIte, map_div₀, map_mul, map_sub, map_pow,
      hsig_star, hq_star, hz_star, inv_pow, div_pow]
    rw [← mul_div_mul_left _ _ (div_ne_zero hz20 hqk0),
      ← mul_div_mul_left (sievedDunklSigma (α : ℂ) (β : ℂ) k * (z ^ 2)⁻¹)
        ((q ^ k)⁻¹ - (z ^ 2)⁻¹) hqkz0]
    have hnum1 : z ^ 2 / q ^ k * (sievedDunklSigma (α : ℂ) (β : ℂ) k * ((q ^ k) ^ 2 / z ^ 2)) =
        sievedDunklSigma (α : ℂ) (β : ℂ) k * q ^ k := by field_simp [hqk0, hz20]
    have hden1 : z ^ 2 / q ^ k * (q ^ k - (q ^ k) ^ 2 / z ^ 2) = z ^ 2 - q ^ k := by
      field_simp [hqk0, hz20]
    have hnum2 : q ^ k * z ^ 2 * (sievedDunklSigma (α : ℂ) (β : ℂ) k * (z ^ 2)⁻¹) =
        sievedDunklSigma (α : ℂ) (β : ℂ) k * q ^ k := by
      calc q ^ k * z ^ 2 * (sievedDunklSigma (α : ℂ) (β : ℂ) k * (z ^ 2)⁻¹)
          = sievedDunklSigma (α : ℂ) (β : ℂ) k * q ^ k * (z ^ 2 * (z ^ 2)⁻¹) := by ring
        _ = sievedDunklSigma (α : ℂ) (β : ℂ) k * q ^ k := by rw [hz2_mul, mul_one]
    have hden2 : q ^ k * z ^ 2 * ((q ^ k)⁻¹ - (z ^ 2)⁻¹) = z ^ 2 - q ^ k := by
      calc q ^ k * z ^ 2 * ((q ^ k)⁻¹ - (z ^ 2)⁻¹)
          = z ^ 2 * (q ^ k * (q ^ k)⁻¹) - q ^ k * (z ^ 2 * (z ^ 2)⁻¹) := by ring
        _ = z ^ 2 - q ^ k := by rw [hqk_mul, hz2_mul, mul_one, mul_one]
    rw [hnum1, hden1, hnum2, hden2]
  · have hNo : ¬Even (2 * M + 1) := Nat.not_even_iff_odd.mpr ⟨M, rfl⟩
    let ρ := q ^ (k * (M + 1))
    have hρ0 : ρ ≠ 0 := pow_ne_zero _ hq0
    have hρ_sq : ρ ^ 2 = q ^ k := by
      dsimp only [ρ]
      rw [← pow_mul, show k * (M + 1) * 2 = (2 * M + 1) * k + k by ring,
        pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
    have hρ_inv_mul : ρ⁻¹ * q ^ k = ρ := by
      rw [← hρ_sq, sq, inv_mul_cancel_left₀ hρ0]
    simp only [sievedDunklCoeffA_def, hNo, ↓reduceIte, sievedDunklRho_eq_pow hq,
      map_div₀, map_add, map_sub, map_mul, map_pow, map_one, Complex.conj_ofReal,
      hq_star, hz_star, inv_pow, div_pow]
    change (((α : ℂ) + (β : ℂ) + 1) * ((q ^ k) ^ 2 / z ^ 2) +
        ρ * ((α : ℂ) - (β : ℂ)) * (q ^ k / z)) / (q ^ k - (q ^ k) ^ 2 / z ^ 2) =
      (((α : ℂ) + (β : ℂ) + 1) * (z ^ 2)⁻¹ + ρ⁻¹ * ((α : ℂ) - (β : ℂ)) * z⁻¹) /
        ((q ^ k)⁻¹ - (z ^ 2)⁻¹)
    rw [← mul_div_mul_left _ _ (div_ne_zero hz20 hqk0),
      ← mul_div_mul_left _ ((q ^ k)⁻¹ - (z ^ 2)⁻¹) hqkz0]
    have hnum1 : z ^ 2 / q ^ k *
        (((α : ℂ) + (β : ℂ) + 1) * ((q ^ k) ^ 2 / z ^ 2) +
          ρ * ((α : ℂ) - (β : ℂ)) * (q ^ k / z)) =
        ((α : ℂ) + (β : ℂ) + 1) * q ^ k + ρ * ((α : ℂ) - (β : ℂ)) * z := by
      field_simp [hqk0, hz0]
    have hden1 : z ^ 2 / q ^ k * (q ^ k - (q ^ k) ^ 2 / z ^ 2) = z ^ 2 - q ^ k := by
      field_simp [hqk0, hz20]
    have hz_mul : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    have hnum2 : q ^ k * z ^ 2 *
        (((α : ℂ) + (β : ℂ) + 1) * (z ^ 2)⁻¹ + ρ⁻¹ * ((α : ℂ) - (β : ℂ)) * z⁻¹) =
        ((α : ℂ) + (β : ℂ) + 1) * q ^ k + ρ * ((α : ℂ) - (β : ℂ)) * z := by
      calc q ^ k * z ^ 2 *
            (((α : ℂ) + (β : ℂ) + 1) * (z ^ 2)⁻¹ + ρ⁻¹ * ((α : ℂ) - (β : ℂ)) * z⁻¹)
          = ((α : ℂ) + (β : ℂ) + 1) * q ^ k * (z ^ 2 * (z ^ 2)⁻¹) +
              (ρ⁻¹ * q ^ k) * ((α : ℂ) - (β : ℂ)) * z * (z * z⁻¹) := by ring
        _ = ((α : ℂ) + (β : ℂ) + 1) * q ^ k + ρ * ((α : ℂ) - (β : ℂ)) * z := by
              rw [hz2_mul, hz_mul, hρ_inv_mul, mul_one, mul_one]
    have hden2 : q ^ k * z ^ 2 * ((q ^ k)⁻¹ - (z ^ 2)⁻¹) = z ^ 2 - q ^ k := by
      calc q ^ k * z ^ 2 * ((q ^ k)⁻¹ - (z ^ 2)⁻¹)
          = z ^ 2 * (q ^ k * (q ^ k)⁻¹) - q ^ k * (z ^ 2 * (z ^ 2)⁻¹) := by ring
        _ = z ^ 2 - q ^ k := by rw [hqk_mul, hz2_mul, mul_one, mul_one]
    rw [hnum1, hden1, hnum2, hden2]

/-- Equivalent form $R_k A_k(z)^* = A_k(z) R_k$ (evaluated at $z$):
$(A_k(q^k / z; N))^* = A_k(z; N)$ on $|z| = 1$. -/
theorem star_sievedDunklCoeffA_refl (α β : ℝ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (k : ℕ) {z : ℂ} (hz : z * starRingEnd ℂ z = 1) :
    starRingEnd ℂ (sievedDunklCoeffA (α : ℂ) (β : ℂ) q N k (q ^ k / z)) =
      sievedDunklCoeffA (α : ℂ) (β : ℂ) q N k z := by
  rw [sievedDunklCoeffA_refl_eq_star α β hN hq k hz, Complex.conj_conj]

/-! ### Formal Adjoint Operator $L(N)^\dagger$ and $L(N)^\dagger \rho = \rho L(N)$ -/

private lemma exp_I_refl_eq_primRoot_div (N k : ℕ) (θ : ℝ) :
    Complex.exp (Complex.I * ((-θ + 2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
      (primRoot N) ^ k / Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [primRoot_def, ← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1; push_cast; ring

private lemma one_sub_exp_I_pow_two_mul_eq (N : ℕ) (θ : ℝ) :
    1 - Complex.exp (Complex.I * (θ : ℂ)) ^ (2 * N) =
      -2 * Complex.I * Complex.exp (Complex.I * ((N : ℝ) * θ : ℝ)) *
        ((Real.sin ((N : ℝ) * θ) : ℝ) : ℂ) := by
  let t : ℂ := (((N : ℝ) * θ : ℝ) : ℂ)
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) ^ (2 * N) =
      Complex.exp (Complex.I * t) * Complex.exp (Complex.I * t) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; dsimp only [t]; push_cast; ring
  have h2 : Complex.exp (Complex.I * t) * Complex.exp (-(Complex.I * t)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hdiff : Complex.exp (Complex.I * t) - Complex.exp (-(Complex.I * t)) =
      2 * Complex.I * ((Real.sin ((N : ℝ) * θ) : ℝ) : ℂ) := by
    rw [show Complex.I * t = t * Complex.I by ring,
      show -(t * Complex.I) = (-t) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]; ring
  calc 1 - Complex.exp (Complex.I * (θ : ℂ)) ^ (2 * N)
      = Complex.exp (Complex.I * t) *
          (Complex.exp (-(Complex.I * t)) - Complex.exp (Complex.I * t)) := by
        rw [h1, mul_sub, h2]
    _ = -2 * Complex.I * Complex.exp (Complex.I * t) * ((Real.sin ((N : ℝ) * θ) : ℝ) : ℂ) := by
        linear_combination -Complex.exp (Complex.I * t) * hdiff

private lemma one_sub_exp_I_pow_two_mul_ne_zero {N : ℕ} {θ : ℝ}
    (hsin : Real.sin ((N : ℝ) * θ) ≠ 0) :
    1 - Complex.exp (Complex.I * (θ : ℂ)) ^ (2 * N) ≠ 0 := by
  rw [one_sub_exp_I_pow_two_mul_eq]
  have hsinC : ((Real.sin ((N : ℝ) * θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.exp_ne_zero _)) hsinC

/-- Formal adjoint operator $L(N)^\dagger$ acting on functions of $\theta \in \mathbb{R}$ on the
unit circle:
$L(N)^\dagger F(\theta) = -i \partial_\theta F(\theta) +
\sum_{k=0}^{N-1} A_k(e^{i\theta}; N) F(-\theta + \frac{2\pi k}{N}) + B^*(e^{i\theta}) F(\theta)$. -/
def sievedDunklOpL_adjoint (α β : ℝ) (N : ℕ) (F : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -Complex.I * deriv F θ +
    (∑ k ∈ range N,
      sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (Complex.exp (Complex.I * (θ : ℂ))) *
        F (-θ + 2 * Real.pi * (k : ℝ) / (N : ℝ))) +
    starRingEnd ℂ (sievedDunklCoeffB (α : ℂ) (β : ℂ) N (Complex.exp (Complex.I * (θ : ℂ)))) * F θ

private lemma hasDerivAt_comp_exp_I {f : ℂ → ℂ} {θ : ℝ}
    (hf : DifferentiableAt ℂ f (Complex.exp (Complex.I * (θ : ℂ)))) :
    HasDerivAt (fun t : ℝ ↦ f (Complex.exp (Complex.I * (t : ℂ))))
      (deriv f (Complex.exp (Complex.I * (θ : ℂ))) *
        (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I) θ :=
    ((Complex.hasDerivAt_exp _).scomp θ h1).congr_deriv (by simp [smul_eq_mul, mul_comm])
  exact (hf.hasDerivAt.scomp θ h2).congr_deriv (by simp [smul_eq_mul, mul_comm])

/-- Formal adjoint operator identity (`\label{self_L}`, proof of `\label{Prop2}`):
$L(N)^\dagger (\rho(\theta; N) f(e^{i\theta})) = \rho(\theta; N) (L(N) f)(e^{i\theta})$
for every $\theta$ with $\sin(N\theta) \ne 0$ and $f$ differentiable at $e^{i\theta}$. -/
theorem sievedDunklOpL_adjoint_mul_weight (α β : ℝ) {N : ℕ} (hN : 0 < N) {f : ℂ → ℂ} {θ : ℝ}
    (hsin : Real.sin ((N : ℝ) * θ) ≠ 0)
    (hf : DifferentiableAt ℂ f (Complex.exp (Complex.I * (θ : ℂ)))) :
    sievedDunklOpL_adjoint α β N
        (fun t ↦ (sievedJacobiWeight α β N t : ℂ) * f (Complex.exp (Complex.I * (t : ℂ)))) θ =
      (sievedJacobiWeight α β N θ : ℂ) *
        sievedDunklOpL (α : ℂ) (β : ℂ) (primRoot N) N f (Complex.exp (Complex.I * (θ : ℂ))) := by
  have hq : IsPrimitiveRoot (primRoot N) N := isPrimitiveRoot_primRoot hN.ne'
  have hz2N : 1 - Complex.exp (Complex.I * (θ : ℂ)) ^ (2 * N) ≠ 0 :=
    one_sub_exp_I_pow_two_mul_ne_zero hsin
  have hcos_sq : 1 - Real.cos ((N : ℝ) * θ) ^ 2 = Real.sin ((N : ℝ) * θ) ^ 2 := by
    linear_combination -(Real.sin_sq_add_cos_sq ((N : ℝ) * θ))
  have habs : |Real.cos ((N : ℝ) * θ)| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]; linarith [sq_pos_of_ne_zero hsin]
  rcases abs_lt.mp habs with ⟨hc1, hc2⟩
  have hd_w : HasDerivAt (fun t : ℝ ↦ (sievedJacobiWeight α β N t : ℂ))
      ((deriv (sievedJacobiWeight α β N) θ : ℝ) : ℂ) θ := by
    have h := hasDerivAt_sievedJacobiWeight α β N hc1 hc2
    rw [h.deriv]; exact h.ofReal_comp
  have hd_f := hasDerivAt_comp_exp_I hf
  have hd_prod : HasDerivAt
      (fun t : ℝ ↦ (sievedJacobiWeight α β N t : ℂ) * f (Complex.exp (Complex.I * (t : ℂ))))
      (((deriv (sievedJacobiWeight α β N) θ : ℝ) : ℂ) * f (Complex.exp (Complex.I * (θ : ℂ))) +
        (sievedJacobiWeight α β N θ : ℂ) *
          (deriv f (Complex.exp (Complex.I * (θ : ℂ))) *
            (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I))) θ := hd_w.mul hd_f
  rw [sievedDunklOpL_adjoint, hd_prod.deriv, sievedDunklOpL_eq_add_B _ _ hN hq f hz2N]
  have hsum : ∑ k ∈ range N,
      sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (Complex.exp (Complex.I * (θ : ℂ))) *
        ((sievedJacobiWeight α β N (-θ + 2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℂ) *
          f (Complex.exp (Complex.I * ((-θ + 2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)))) =
      (sievedJacobiWeight α β N θ : ℂ) * ∑ k ∈ range N,
        sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (Complex.exp (Complex.I * (θ : ℂ))) *
          reflOp (primRoot N) k f (Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sievedJacobiWeight_refl α β hN.ne' k θ, exp_I_refl_eq_primRoot_div N k θ, reflOp_apply]
    ring
  rw [hsum]
  have hw := sievedDunklOpL_selfAdjoint_weight α β N hsin
  linear_combination f (Complex.exp (Complex.I * (θ : ℂ))) * hw -
    (sievedJacobiWeight α β N θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      deriv f (Complex.exp (Complex.I * (θ : ℂ))) * Complex.I_mul_I

/-! ### Integral Self-Adjointness of $L(N)$ on the Unit Circle (Theorem `\label{Prop2}`) -/

private lemma measurable_sievedJacobiWeight (α β : ℝ) (N : ℕ) :
    Measurable (sievedJacobiWeight α β N) := by
  have h1 : Measurable (fun θ : ℝ ↦ (1 - Real.cos ((N : ℝ) * θ)) ^ (α + 1 / 2)) :=
    (measurable_const.sub (Real.continuous_cos.measurable.comp
      (measurable_const.mul measurable_id))).pow_const (α + 1 / 2)
  have h2 : Measurable (fun θ : ℝ ↦ (1 + Real.cos ((N : ℝ) * θ)) ^ (β + 1 / 2)) :=
    (measurable_const.add (Real.continuous_cos.measurable.comp
      (measurable_const.mul measurable_id))).pow_const (β + 1 / 2)
  exact h1.mul h2

private lemma intervalIntegrable_of_measurable_bounded {h : ℝ → ℂ} (hm : Measurable h)
    {C : ℝ} (hb : ∀ θ : ℝ, ‖h θ‖ ≤ C) : IntervalIntegrable h volume 0 (2 * Real.pi) := by
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hint : IntegrableOn h (Set.uIoc 0 (2 * Real.pi)) volume :=
    Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hb)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
    (by simpa [Set.uIoc_of_le Real.two_pi_pos.le] using hint)

private lemma norm_sievedJacobiWeight_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (N : ℕ) (θ : ℝ) :
    sievedJacobiWeight α β N θ ≤ 2 ^ α * 2 ^ β * |Real.sin ((N : ℝ) * θ)| := by
  rw [sievedJacobiWeight_eq_abs_sin_mul hα hβ N θ]
  have h1 : (1 - Real.cos ((N : ℝ) * θ)) ^ α ≤ 2 ^ α :=
    Real.rpow_le_rpow (sub_nonneg.mpr (Real.cos_le_one _))
      (by linarith [Real.neg_one_le_cos ((N : ℝ) * θ)]) hα
  have h2 : (1 + Real.cos ((N : ℝ) * θ)) ^ β ≤ 2 ^ β :=
    Real.rpow_le_rpow (by linarith [Real.neg_one_le_cos ((N : ℝ) * θ)])
      (by linarith [Real.cos_le_one ((N : ℝ) * θ)]) hβ
  have hprod : (1 - Real.cos ((N : ℝ) * θ)) ^ α * (1 + Real.cos ((N : ℝ) * θ)) ^ β ≤
      2 ^ α * 2 ^ β :=
    mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith [Real.neg_one_le_cos ((N : ℝ) * θ)]) _)
      (Real.rpow_nonneg zero_le_two _)
  calc |Real.sin ((N : ℝ) * θ)| * (1 - Real.cos ((N : ℝ) * θ)) ^ α *
        (1 + Real.cos ((N : ℝ) * θ)) ^ β
      = ((1 - Real.cos ((N : ℝ) * θ)) ^ α * (1 + Real.cos ((N : ℝ) * θ)) ^ β) *
          |Real.sin ((N : ℝ) * θ)| := by ring
    _ ≤ 2 ^ α * 2 ^ β * |Real.sin ((N : ℝ) * θ)| :=
        mul_le_mul_of_nonneg_right hprod (abs_nonneg _)

private lemma norm_sievedDunklCoeffB_mul_weight_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (N : ℕ) (θ : ℝ) :
    ‖sievedDunklCoeffB (α : ℂ) (β : ℂ) N (Complex.exp (Complex.I * (θ : ℂ))) *
        (sievedJacobiWeight α β N θ : ℂ)‖ ≤
      (N : ℝ) * (|α + β + 1| + |α - β|) * (2 ^ α * 2 ^ β) := by
  by_cases hsin : Real.sin ((N : ℝ) * θ) = 0
  · rw [sievedJacobiWeight_eq_zero_of_sin_eq_zero hα hβ N hsin, Complex.ofReal_zero, mul_zero,
      norm_zero]
    positivity
  · set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hden : ‖z ^ (2 * N) - 1‖ = 2 * |Real.sin ((N : ℝ) * θ)| := by
      rw [← norm_neg, neg_sub, one_sub_exp_I_pow_two_mul_eq]
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      ring
    have hnum : ‖((α : ℂ) + (β : ℂ) + 1) * z ^ (2 * N) + ((α : ℂ) - (β : ℂ)) * z ^ N‖ ≤
        |α + β + 1| + |α - β| := by
      calc ‖((α : ℂ) + (β : ℂ) + 1) * z ^ (2 * N) + ((α : ℂ) - (β : ℂ)) * z ^ N‖
          ≤ ‖((α : ℂ) + (β : ℂ) + 1) * z ^ (2 * N)‖ + ‖((α : ℂ) - (β : ℂ)) * z ^ N‖ :=
            norm_add_le _ _
        _ = |α + β + 1| + |α - β| := by
            simp only [norm_mul, norm_pow, hz_norm, one_pow, mul_one]
            rw [show (α : ℂ) + (β : ℂ) + 1 = ((α + β + 1 : ℝ) : ℂ) by push_cast; rfl,
              show (α : ℂ) - (β : ℂ) = ((α - β : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsin_pos : 0 < |Real.sin ((N : ℝ) * θ)| := abs_pos.mpr hsin
    rw [sievedDunklCoeffB_def, norm_mul, norm_mul, norm_div, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sievedJacobiWeight_nonneg α β N θ),
      hden]
    have hB : (N : ℝ) *
        (‖((α : ℂ) + (β : ℂ) + 1) * z ^ (2 * N) + ((α : ℂ) - (β : ℂ)) * z ^ N‖ /
          (2 * |Real.sin ((N : ℝ) * θ)|)) * sievedJacobiWeight α β N θ ≤
        (N : ℝ) * ((|α + β + 1| + |α - β|) / (2 * |Real.sin ((N : ℝ) * θ)|)) *
          (2 ^ α * 2 ^ β * |Real.sin ((N : ℝ) * θ)|) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hnum (by positivity)) (Nat.cast_nonneg N))
        (norm_sievedJacobiWeight_le hα hβ N θ) (sievedJacobiWeight_nonneg α β N θ) (by positivity)
    have hsimp : (N : ℝ) * ((|α + β + 1| + |α - β|) / (2 * |Real.sin ((N : ℝ) * θ)|)) *
        (2 ^ α * 2 ^ β * |Real.sin ((N : ℝ) * θ)|) =
        (1 / 2) * ((N : ℝ) * (|α + β + 1| + |α - β|) * (2 ^ α * 2 ^ β)) := by
      field_simp [hsin_pos.ne']
    linarith [hB, hsimp, show (0 : ℝ) ≤ (N : ℝ) * (|α + β + 1| + |α - β|) * (2 ^ α * 2 ^ β) by
      positivity]

private lemma norm_sievedDunklCoeffA_mul_weight_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (θ : ℝ) :
    ‖sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (Complex.exp (Complex.I * (θ : ℂ))) *
        (sievedJacobiWeight α β N θ : ℂ)‖ ≤
      (N : ℝ) * (|α + β + 1| + |α - β|) * (2 ^ α * 2 ^ β) := by
  by_cases hsin : Real.sin ((N : ℝ) * θ) = 0
  · rw [sievedJacobiWeight_eq_zero_of_sin_eq_zero hα hβ N hsin, Complex.ofReal_zero, mul_zero,
      norm_zero]
    positivity
  · have hq : IsPrimitiveRoot (primRoot N) N := isPrimitiveRoot_primRoot hN.ne'
    have hq_norm : ‖primRoot N‖ = 1 := by
      have h := primRoot_mul_star_eq_one hN hq
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
      have h1 : ‖primRoot N‖ ^ 2 = 1 := by exact_mod_cast h
      nlinarith [norm_nonneg (primRoot N)]
    set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hz2N_ne : 1 - z ^ (2 * N) ≠ 0 := one_sub_exp_I_pow_two_mul_ne_zero hsin
    have hqkz_ne : (primRoot N) ^ k - z ^ 2 ≠ 0 := by
      intro h0; apply hz2N_ne
      rw [show z ^ (2 * N) = (z ^ 2) ^ N by rw [pow_mul], ← sub_eq_zero.mp h0, ← pow_mul,
        mul_comm, pow_mul, hq.pow_eq_one, one_pow, sub_self]
    have hgeom : ((primRoot N) ^ k - z ^ 2) *
        ((primRoot N) ^ k)⁻¹ * ∑ j ∈ range N, (((primRoot N) ^ k)⁻¹ * z ^ 2) ^ j =
        1 - z ^ (2 * N) := by
      have hqk0 : (primRoot N) ^ k ≠ 0 := pow_ne_zero k (hq.ne_zero hN.ne')
      have hqkN : ((primRoot N) ^ k) ^ N = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
      have hmul : (1 - ((primRoot N) ^ k)⁻¹ * z ^ 2) *
          ∑ j ∈ range N, (((primRoot N) ^ k)⁻¹ * z ^ 2) ^ j =
          1 - (((primRoot N) ^ k)⁻¹ * z ^ 2) ^ N := by
        rw [mul_comm (1 - _), geom_sum_mul_neg]
      have h1 : ((primRoot N) ^ k - z ^ 2) * ((primRoot N) ^ k)⁻¹ =
          1 - ((primRoot N) ^ k)⁻¹ * z ^ 2 := by
        rw [sub_mul, mul_inv_cancel₀ hqk0, mul_comm]
      rw [h1, hmul, mul_pow, inv_pow, hqkN, inv_one, one_mul, ← pow_mul]
    have hinv_le : ‖((primRoot N) ^ k - z ^ 2)⁻¹‖ ≤ (N : ℝ) / (2 * |Real.sin ((N : ℝ) * θ)|) := by
      have hden_norm : ‖1 - z ^ (2 * N)‖ = 2 * |Real.sin ((N : ℝ) * θ)| := by
        rw [one_sub_exp_I_pow_two_mul_eq]
        simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        ring
      have hinv_eq : ((primRoot N) ^ k - z ^ 2)⁻¹ =
          (((primRoot N) ^ k)⁻¹ * ∑ j ∈ range N, (((primRoot N) ^ k)⁻¹ * z ^ 2) ^ j) /
            (1 - z ^ (2 * N)) := by
        rw [eq_div_iff hz2N_ne, inv_mul_eq_iff_eq_mul₀ hqkz_ne]
        linear_combination -hgeom
      rw [hinv_eq, norm_div, hden_norm, norm_mul, norm_inv, norm_pow, hq_norm, one_pow, inv_one,
        one_mul]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc ‖∑ j ∈ range N, (((primRoot N) ^ k)⁻¹ * z ^ 2) ^ j‖
          ≤ ∑ j ∈ range N, ‖(((primRoot N) ^ k)⁻¹ * z ^ 2) ^ j‖ := norm_sum_le _ _
        _ = ∑ _j ∈ range N, (1 : ℝ) := by
            refine sum_congr rfl fun j _ ↦ ?_
            simp [norm_pow, norm_inv, hq_norm, hz_norm]
        _ = (N : ℝ) := by simp
    have hnum_le : ‖if Even N then sievedDunklSigma (α : ℂ) (β : ℂ) k * z ^ 2
        else ((α : ℂ) + (β : ℂ) + 1) * z ^ 2 +
          sievedDunklRho (primRoot N) N k * ((α : ℂ) - (β : ℂ)) * z‖ ≤
        |α + β + 1| + |α - β| := by
      split_ifs with hNe
      · rw [sievedDunklSigma_def, norm_mul, norm_pow, hz_norm, one_pow, mul_one]
        calc ‖(α : ℂ) + (β : ℂ) + 1 + (-1 : ℂ) ^ k * ((α : ℂ) - (β : ℂ))‖
            ≤ ‖(α : ℂ) + (β : ℂ) + 1‖ + ‖(-1 : ℂ) ^ k * ((α : ℂ) - (β : ℂ))‖ := norm_add_le _ _
          _ = |α + β + 1| + |α - β| := by
              rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                show (α : ℂ) + (β : ℂ) + 1 = ((α + β + 1 : ℝ) : ℂ) by push_cast; rfl,
                show (α : ℂ) - (β : ℂ) = ((α - β : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      · have hrho_norm : ‖sievedDunklRho (primRoot N) N k‖ = 1 := by
          rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
          · exact (hNe (even_two_mul M)).elim
          · rw [sievedDunklRho_eq_pow hq, norm_pow, hq_norm, one_pow]
        calc ‖((α : ℂ) + (β : ℂ) + 1) * z ^ 2 +
              sievedDunklRho (primRoot N) N k * ((α : ℂ) - (β : ℂ)) * z‖
            ≤ ‖((α : ℂ) + (β : ℂ) + 1) * z ^ 2‖ +
                ‖sievedDunklRho (primRoot N) N k * ((α : ℂ) - (β : ℂ)) * z‖ := norm_add_le _ _
          _ = |α + β + 1| + |α - β| := by
              simp only [norm_mul, norm_pow, hz_norm, hrho_norm, one_pow, mul_one, one_mul]
              rw [show (α : ℂ) + (β : ℂ) + 1 = ((α + β + 1 : ℝ) : ℂ) by push_cast; rfl,
                show (α : ℂ) - (β : ℂ) = ((α - β : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hA_eq : sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k z =
        (if Even N then sievedDunklSigma (α : ℂ) (β : ℂ) k * z ^ 2
        else ((α : ℂ) + (β : ℂ) + 1) * z ^ 2 +
          sievedDunklRho (primRoot N) N k * ((α : ℂ) - (β : ℂ)) * z) *
          ((primRoot N) ^ k - z ^ 2)⁻¹ := by
      rw [sievedDunklCoeffA_def]; split_ifs <;> rw [div_eq_mul_inv]
    have hsin_pos : 0 < |Real.sin ((N : ℝ) * θ)| := abs_pos.mpr hsin
    rw [hA_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sievedJacobiWeight_nonneg α β N θ)]
    have hle : ‖if Even N then sievedDunklSigma (α : ℂ) (β : ℂ) k * z ^ 2
        else ((α : ℂ) + (β : ℂ) + 1) * z ^ 2 +
          sievedDunklRho (primRoot N) N k * ((α : ℂ) - (β : ℂ)) * z‖ *
        ‖((primRoot N) ^ k - z ^ 2)⁻¹‖ * sievedJacobiWeight α β N θ ≤
        (|α + β + 1| + |α - β|) * ((N : ℝ) / (2 * |Real.sin ((N : ℝ) * θ)|)) *
          (2 ^ α * 2 ^ β * |Real.sin ((N : ℝ) * θ)|) :=
      mul_le_mul (mul_le_mul hnum_le hinv_le (norm_nonneg _) (by positivity))
        (norm_sievedJacobiWeight_le hα hβ N θ) (sievedJacobiWeight_nonneg α β N θ) (by positivity)
    have hsimp : (|α + β + 1| + |α - β|) * ((N : ℝ) / (2 * |Real.sin ((N : ℝ) * θ)|)) *
        (2 ^ α * 2 ^ β * |Real.sin ((N : ℝ) * θ)|) =
        (1 / 2) * ((N : ℝ) * (|α + β + 1| + |α - β|) * (2 ^ α * 2 ^ β)) := by
      field_simp [hsin_pos.ne']
    linarith [hle, hsimp, show (0 : ℝ) ≤ (N : ℝ) * (|α + β + 1| + |α - β|) * (2 ^ α * 2 ^ β) by
      positivity]

private lemma periodic_integral_refl_shift {F : ℝ → ℂ} (hper : Function.Periodic F (2 * Real.pi))
    (c : ℝ) : ∫ θ in (0 : ℝ)..(2 * Real.pi), F (-θ + c) = ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := by
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), F (-θ + c) =
      ∫ θ in (c - 2 * Real.pi)..c, F θ := by
    have hsub := intervalIntegral.integral_comp_sub_left F c (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [sub_zero] at hsub
    simpa [sub_eq_add_neg, add_comm] using hsub
  rw [h1]
  have hper_eq := hper.intervalIntegral_add_eq (c - 2 * Real.pi) 0
  simp only [sub_add_cancel, zero_add] at hper_eq
  exact hper_eq

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      have hfx : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
      have hfs : IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) volume a b := by
        have hfun : (fun θ ↦ ∑ i ∈ s, f i θ) = ∑ i ∈ s, f i := by ext θ; simp [Finset.sum_apply]
        exact hfun ▸ IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert hx]
      rw [intervalIntegral.integral_add hfx hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_bound_periodic {F : ℝ → ℂ} (hcont : Continuous F)
    (hper : Function.Periodic F (2 * Real.pi)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, ‖F θ‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun θ ↦ ?_⟩
  let n : ℤ := ⌊θ / (2 * Real.pi)⌋
  let t : ℝ := θ - (n : ℝ) * (2 * Real.pi)
  have ht0 : 0 ≤ t := by
    dsimp only [t, n]
    have h := Int.floor_le (θ / (2 * Real.pi))
    have := (le_div_iff₀ Real.two_pi_pos).mp h
    linarith
  have ht1 : t ≤ 2 * Real.pi := by
    dsimp only [t, n]
    have h := Int.lt_floor_add_one (θ / (2 * Real.pi))
    have := (div_lt_iff₀ Real.two_pi_pos).mp h
    linarith
  have hFt : F θ = F t := by
    have h := hper.int_mul n t
    simpa [t, add_comm, sub_add_cancel] using h
  rw [hFt]
  exact (hM t ⟨ht0, ht1⟩).trans (le_max_left _ _)

/-- **Theorem `\label{Prop2}` (Self-Adjointness of $L(N)$ on the Unit Circle)**:
for real parameters $\alpha, \beta > 0$, any $N \ge 1$, and any $C^1$ functions $f, g : \mathbb{C}
\to \mathbb{C}$ on the unit circle, the sieved Dunkl operator $L(N)$ is self-adjoint with respect
to the Hermitian unit-circle inner product `sievedUnitCircleInner`:
$(L(N) f, g) = (f, L(N) g)$. -/
theorem sievedUnitCircleInner_sievedDunklOpL {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {N : ℕ} (hN : 0 < N) {f g : ℂ → ℂ}
    (hf : ∀ θ : ℝ, DifferentiableAt ℂ f (Complex.exp (Complex.I * (θ : ℂ))))
    (hg : ∀ θ : ℝ, DifferentiableAt ℂ g (Complex.exp (Complex.I * (θ : ℂ))))
    (hfc : Continuous (fun θ : ℝ ↦ deriv f (Complex.exp (Complex.I * (θ : ℂ)))))
    (hgc : Continuous (fun θ : ℝ ↦ deriv g (Complex.exp (Complex.I * (θ : ℂ))))) :
    sievedUnitCircleInner α β N (sievedDunklOpL (α : ℂ) (β : ℂ) (primRoot N) N f) g =
      sievedUnitCircleInner α β N f (sievedDunklOpL (α : ℂ) (β : ℂ) (primRoot N) N g) := by
  have hq : IsPrimitiveRoot (primRoot N) N := isPrimitiveRoot_primRoot hN.ne'
  set e : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ))
  have he_per : Function.Periodic e (2 * Real.pi) := fun θ ↦ by
    dsimp only [e]; rw [Complex.ofReal_add, mul_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have he_cont : Continuous e := by
    dsimp only [e]; fun_prop
  have hf_cont : Continuous (fun θ ↦ f (e θ)) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_comp_exp_I (hf θ)).continuousAt
  have hg_cont : Continuous (fun θ ↦ g (e θ)) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_comp_exp_I (hg θ)).continuousAt
  obtain ⟨Mf, hMf0, hMf⟩ := continuous_bound_periodic hf_cont (fun θ ↦ by rw [he_per θ])
  obtain ⟨Mg, hMg0, hMg⟩ := continuous_bound_periodic hg_cont (fun θ ↦ by rw [he_per θ])
  obtain ⟨Mdf, hMdf0, hMdf⟩ := continuous_bound_periodic hfc
    (fun θ ↦ by change deriv f (e (θ + 2 * Real.pi)) = deriv f (e θ); rw [he_per θ])
  obtain ⟨Mdg, hMdg0, hMdg⟩ := continuous_bound_periodic hgc
    (fun θ ↦ by change deriv g (e (θ + 2 * Real.pi)) = deriv g (e θ); rw [he_per θ])
  have hw_meas : Measurable (fun θ : ℝ ↦ (sievedJacobiWeight α β N θ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_sievedJacobiWeight α β N)
  have hw_le (θ : ℝ) : ‖(sievedJacobiWeight α β N θ : ℂ)‖ ≤ 2 ^ α * 2 ^ β := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sievedJacobiWeight_nonneg α β N θ)]
    calc sievedJacobiWeight α β N θ
        ≤ 2 ^ α * 2 ^ β * |Real.sin ((N : ℝ) * θ)| := norm_sievedJacobiWeight_le hα.le hβ.le N θ
      _ ≤ 2 ^ α * 2 ^ β * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ = 2 ^ α * 2 ^ β := mul_one _
  have he_norm (θ : ℝ) : ‖e θ‖ = 1 := by
    dsimp only [e]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  -- Measurability of A_k(e^{iθ}) and B(e^{iθ})
  have hB_meas : Measurable (fun θ : ℝ ↦ sievedDunklCoeffB (α : ℂ) (β : ℂ) N (e θ)) := by
    have hfun : (fun θ : ℝ ↦ sievedDunklCoeffB (α : ℂ) (β : ℂ) N (e θ)) =
        fun θ ↦ (N : ℂ) * (((α : ℂ) + (β : ℂ) + 1) * (e θ) ^ (2 * N) +
          ((α : ℂ) - (β : ℂ)) * (e θ) ^ N) / ((e θ) ^ (2 * N) - 1) := by
      ext θ; rw [sievedDunklCoeffB_def, mul_div_assoc']
    rw [hfun]
    exact (measurable_const.mul ((measurable_const.mul (he_cont.measurable.pow_const _)).add
      (measurable_const.mul (he_cont.measurable.pow_const _)))).div
      ((he_cont.measurable.pow_const _).sub measurable_const)
  have hA_meas (k : ℕ) : Measurable (fun θ : ℝ ↦
      sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (e θ)) := by
    by_cases hNe : Even N
    · have hfun : (fun θ : ℝ ↦ sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (e θ)) =
          fun θ ↦ sievedDunklSigma (α : ℂ) (β : ℂ) k * (e θ) ^ 2 /
            ((primRoot N) ^ k - (e θ) ^ 2) := by
        ext θ; simp [sievedDunklCoeffA_def, hNe]
      rw [hfun]
      exact (measurable_const.mul (he_cont.measurable.pow_const 2)).div
        (measurable_const.sub (he_cont.measurable.pow_const 2))
    · have hfun : (fun θ : ℝ ↦ sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (e θ)) =
          fun θ ↦ (((α : ℂ) + (β : ℂ) + 1) * (e θ) ^ 2 +
            sievedDunklRho (primRoot N) N k * ((α : ℂ) - (β : ℂ)) * e θ) /
            ((primRoot N) ^ k - (e θ) ^ 2) := by
        ext θ; simp [sievedDunklCoeffA_def, hNe]
      rw [hfun]
      exact ((measurable_const.mul (he_cont.measurable.pow_const 2)).add
        (measurable_const.mul he_cont.measurable)).div
        (measurable_const.sub (he_cont.measurable.pow_const 2))
  -- Step 1: Integration by parts for the differential + B(z) part
  let F : ℝ → ℂ := fun θ ↦ f (e θ) * starRingEnd ℂ (g (e θ)) * (sievedJacobiWeight α β N θ : ℂ)
  let Tdf : ℝ → ℂ := fun θ ↦
    e θ * deriv f (e θ) * starRingEnd ℂ (g (e θ)) * (sievedJacobiWeight α β N θ : ℂ)
  let Tdg : ℝ → ℂ := fun θ ↦
    f (e θ) * starRingEnd ℂ (e θ * deriv g (e θ)) * (sievedJacobiWeight α β N θ : ℂ)
  let TBf : ℝ → ℂ := fun θ ↦
    sievedDunklCoeffB (α : ℂ) (β : ℂ) N (e θ) * f (e θ) * starRingEnd ℂ (g (e θ)) *
      (sievedJacobiWeight α β N θ : ℂ)
  let TBg : ℝ → ℂ := fun θ ↦
    f (e θ) * starRingEnd ℂ (sievedDunklCoeffB (α : ℂ) (β : ℂ) N (e θ) * g (e θ)) *
      (sievedJacobiWeight α β N θ : ℂ)
  have hTdf_int : IntervalIntegrable Tdf volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_measurable_bounded
      (((he_cont.measurable.mul hfc.measurable).mul
        (Complex.continuous_conj.measurable.comp hg_cont.measurable)).mul hw_meas)
      (C := Mdf * Mg * (2 ^ α * 2 ^ β)) fun θ ↦ by
        dsimp only [Tdf]; rw [norm_mul, norm_mul, norm_mul, he_norm, one_mul, Complex.norm_conj]
        have h1 : ‖deriv f (e θ)‖ * ‖g (e θ)‖ ≤ Mdf * Mg :=
          mul_le_mul (hMdf θ) (hMg θ) (norm_nonneg _) hMdf0
        exact mul_le_mul h1 (hw_le θ) (norm_nonneg _) (mul_nonneg hMdf0 hMg0)
  have hTdg_int : IntervalIntegrable Tdg volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_measurable_bounded
      ((hf_cont.measurable.mul (Complex.continuous_conj.measurable.comp
        (he_cont.measurable.mul hgc.measurable))).mul hw_meas)
      (C := Mf * Mdg * (2 ^ α * 2 ^ β)) fun θ ↦ by
        dsimp only [Tdg]; rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul, he_norm, one_mul]
        have h1 : ‖f (e θ)‖ * ‖deriv g (e θ)‖ ≤ Mf * Mdg :=
          mul_le_mul (hMf θ) (hMdg θ) (norm_nonneg _) hMf0
        exact mul_le_mul h1 (hw_le θ) (norm_nonneg _) (mul_nonneg hMf0 hMdg0)
  have hTBf_int : IntervalIntegrable TBf volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_measurable_bounded
      (((hB_meas.mul hf_cont.measurable).mul
        (Complex.continuous_conj.measurable.comp hg_cont.measurable)).mul hw_meas)
      (C := ((N : ℝ) * (|α + β + 1| + |α - β|) * (2 ^ α * 2 ^ β)) * (Mf * Mg)) fun θ ↦ by
        dsimp only [TBf]
        have hre : ‖sievedDunklCoeffB (α : ℂ) (β : ℂ) N (e θ) * f (e θ) *
            starRingEnd ℂ (g (e θ)) * (sievedJacobiWeight α β N θ : ℂ)‖ =
            ‖sievedDunklCoeffB (α : ℂ) (β : ℂ) N (e θ) * (sievedJacobiWeight α β N θ : ℂ)‖ *
              (‖f (e θ)‖ * ‖g (e θ)‖) := by
          simp only [norm_mul, Complex.norm_conj]; ring
        rw [hre]
        exact mul_le_mul (norm_sievedDunklCoeffB_mul_weight_le hα.le hβ.le N θ)
          (mul_le_mul (hMf θ) (hMg θ) (norm_nonneg _) hMf0) (by positivity) (by positivity)
  have hTBg_int : IntervalIntegrable TBg volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_measurable_bounded
      ((hf_cont.measurable.mul (Complex.continuous_conj.measurable.comp
        (hB_meas.mul hg_cont.measurable))).mul hw_meas)
      (C := ((N : ℝ) * (|α + β + 1| + |α - β|) * (2 ^ α * 2 ^ β)) * (Mf * Mg)) fun θ ↦ by
        dsimp only [TBg]
        have hre : ‖f (e θ) * starRingEnd ℂ (sievedDunklCoeffB (α : ℂ) (β : ℂ) N (e θ) * g (e θ)) *
            (sievedJacobiWeight α β N θ : ℂ)‖ =
            ‖sievedDunklCoeffB (α : ℂ) (β : ℂ) N (e θ) * (sievedJacobiWeight α β N θ : ℂ)‖ *
              (‖f (e θ)‖ * ‖g (e θ)‖) := by
          simp only [map_mul, norm_mul, Complex.norm_conj]; ring
        rw [hre]
        exact mul_le_mul (norm_sievedDunklCoeffB_mul_weight_le hα.le hβ.le N θ)
          (mul_le_mul (hMf θ) (hMg θ) (norm_nonneg _) hMf0) (by positivity) (by positivity)
  have hdF (θ : ℝ) : HasDerivAt (fun t ↦ -Complex.I * F t)
      ((Tdf θ + TBf θ) - (Tdg θ + TBg θ)) θ := by
    have hd_f : HasDerivAt (fun t ↦ f (e t)) (deriv f (e θ) * (e θ * Complex.I)) θ :=
      hasDerivAt_comp_exp_I (hf θ)
    have hd_g : HasDerivAt (fun t ↦ starRingEnd ℂ (g (e t)))
        (starRingEnd ℂ (deriv g (e θ) * (e θ * Complex.I))) θ :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_comp_exp_I (hg θ))
    have hd_w : HasDerivAt (fun t : ℝ ↦ (sievedJacobiWeight α β N t : ℂ))
        ((sievedJacobiWeightDeriv α β N θ : ℝ) : ℂ) θ :=
      (hasDerivAt_sievedJacobiWeight_of_pos hα hβ N θ).ofReal_comp
    have hprod := ((hd_f.mul hd_g).mul hd_w).const_mul (-Complex.I)
    refine hprod.congr_deriv ?_
    have hw := sievedDunklOpL_selfAdjoint_weight_everywhere hα hβ N θ
    dsimp only [Tdf, Tdg, TBf, TBg]
    simp only [Pi.mul_apply, map_mul, Complex.conj_I]
    linear_combination f (e θ) * starRingEnd ℂ (g (e θ)) * hw -
      (e θ * deriv f (e θ) * starRingEnd ℂ (g (e θ)) -
        f (e θ) * starRingEnd ℂ (e θ) * starRingEnd ℂ (deriv g (e θ))) *
        (sievedJacobiWeight α β N θ : ℂ) * Complex.I_mul_I
  have hIBP : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Tdf θ + TBf θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Tdg θ + TBg θ) := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ -Complex.I * F t)
      (f' := fun t ↦ (Tdf t + TBf t) - (Tdg t + TBg t))
      (fun θ _ ↦ hdF θ) ((hTdf_int.add hTBf_int).sub (hTdg_int.add hTBg_int))
    have hF_eq : F (2 * Real.pi) = F 0 := by
      dsimp only [F]
      have h1 := he_per 0
      have h2 := sievedJacobiWeight_periodic α β N 0
      simp only [zero_add] at h1 h2
      rw [h1, h2]
    rw [hF_eq, sub_self, intervalIntegral.integral_sub (hTdf_int.add hTBf_int)
      (hTdg_int.add hTBg_int)] at hsub
    exact sub_eq_zero.mp hsub
  -- Step 2: Reflection-sum self-adjointness via change of variables θ ↦ -θ + 2πk/N
  let TAf : ℕ → ℝ → ℂ := fun k θ ↦
    sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (e θ) *
      reflOp (primRoot N) k f (e θ) * starRingEnd ℂ (g (e θ)) * (sievedJacobiWeight α β N θ : ℂ)
  let TAg : ℕ → ℝ → ℂ := fun k θ ↦
    f (e θ) * starRingEnd ℂ (sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (e θ) *
      reflOp (primRoot N) k g (e θ)) * (sievedJacobiWeight α β N θ : ℂ)
  have hTAf_int (k : ℕ) : IntervalIntegrable (TAf k) volume 0 (2 * Real.pi) := by
    have hrf_meas : Measurable (fun θ : ℝ ↦ reflOp (primRoot N) k f (e θ)) := by
      have hfun : (fun θ : ℝ ↦ reflOp (primRoot N) k f (e θ)) =
          fun θ ↦ f (e (-θ + 2 * Real.pi * (k : ℝ) / (N : ℝ))) := by
        ext θ; rw [reflOp_apply, ← exp_I_refl_eq_primRoot_div N k θ]
      rw [hfun]
      exact hf_cont.measurable.comp (measurable_id.neg.add measurable_const)
    refine intervalIntegrable_of_measurable_bounded
      (((hA_meas k |>.mul hrf_meas).mul
        (Complex.continuous_conj.measurable.comp hg_cont.measurable)).mul hw_meas)
      (C := ((N : ℝ) * (|α + β + 1| + |α - β|) * (2 ^ α * 2 ^ β)) * (Mf * Mg)) fun θ ↦ ?_
    dsimp only [TAf]
    have hre : ‖sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (e θ) *
        reflOp (primRoot N) k f (e θ) * starRingEnd ℂ (g (e θ)) *
        (sievedJacobiWeight α β N θ : ℂ)‖ =
        ‖sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (e θ) *
          (sievedJacobiWeight α β N θ : ℂ)‖ *
        (‖reflOp (primRoot N) k f (e θ)‖ * ‖g (e θ)‖) := by
      simp only [norm_mul, Complex.norm_conj]; ring
    have hrf_le : ‖reflOp (primRoot N) k f (e θ)‖ ≤ Mf := by
      rw [reflOp_apply, ← exp_I_refl_eq_primRoot_div N k θ]; exact hMf _
    rw [hre]
    exact mul_le_mul (norm_sievedDunklCoeffA_mul_weight_le hα.le hβ.le hN k θ)
      (mul_le_mul hrf_le (hMg θ) (norm_nonneg _) hMf0) (by positivity) (by positivity)
  have hTAg_int (k : ℕ) : IntervalIntegrable (TAg k) volume 0 (2 * Real.pi) := by
    have hrg_meas : Measurable (fun θ : ℝ ↦ reflOp (primRoot N) k g (e θ)) := by
      have hfun : (fun θ : ℝ ↦ reflOp (primRoot N) k g (e θ)) =
          fun θ ↦ g (e (-θ + 2 * Real.pi * (k : ℝ) / (N : ℝ))) := by
        ext θ; rw [reflOp_apply, ← exp_I_refl_eq_primRoot_div N k θ]
      rw [hfun]
      exact hg_cont.measurable.comp (measurable_id.neg.add measurable_const)
    refine intervalIntegrable_of_measurable_bounded
      ((hf_cont.measurable.mul (Complex.continuous_conj.measurable.comp
        ((hA_meas k).mul hrg_meas))).mul hw_meas)
      (C := ((N : ℝ) * (|α + β + 1| + |α - β|) * (2 ^ α * 2 ^ β)) * (Mf * Mg)) fun θ ↦ ?_
    dsimp only [TAg]
    have hre : ‖f (e θ) * starRingEnd ℂ (sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (e θ) *
        reflOp (primRoot N) k g (e θ)) * (sievedJacobiWeight α β N θ : ℂ)‖ =
        ‖sievedDunklCoeffA (α : ℂ) (β : ℂ) (primRoot N) N k (e θ) *
          (sievedJacobiWeight α β N θ : ℂ)‖ *
        (‖f (e θ)‖ * ‖reflOp (primRoot N) k g (e θ)‖) := by
      simp only [map_mul, norm_mul, Complex.norm_conj]; ring
    have hrg_le : ‖reflOp (primRoot N) k g (e θ)‖ ≤ Mg := by
      rw [reflOp_apply, ← exp_I_refl_eq_primRoot_div N k θ]; exact hMg _
    rw [hre]
    exact mul_le_mul (norm_sievedDunklCoeffA_mul_weight_le hα.le hβ.le hN k θ)
      (mul_le_mul (hMf θ) hrg_le (norm_nonneg _) hMf0) (by positivity) (by positivity)
  have hTA_eq (k : ℕ) :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), TAf k θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), TAg k θ := by
    have hper : Function.Periodic (TAf k) (2 * Real.pi) := fun θ ↦ by
      dsimp only [TAf]; rw [he_per θ, sievedJacobiWeight_periodic α β N θ]
    rw [← periodic_integral_refl_shift hper (2 * Real.pi * (k : ℝ) / (N : ℝ))]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [TAf, TAg]
    have h1 : e (-θ + 2 * Real.pi * (k : ℝ) / (N : ℝ)) = (primRoot N) ^ k / e θ :=
      exp_I_refl_eq_primRoot_div N k θ
    have h2 : (primRoot N) ^ k / ((primRoot N) ^ k / e θ) = e θ := by
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero k (hq.ne_zero hN.ne'))]
    rw [h1, sievedJacobiWeight_refl α β hN.ne' k θ,
      sievedDunklCoeffA_refl_eq_star α β hN hq k (exp_I_mul_star_eq_one θ),
      reflOp_apply, reflOp_apply, h2, map_mul]
    ring
  -- Step 3: Reassemble L(N) from its B-form and combine Steps 1 & 2
  have hL_left : ∀ θ : ℝ,
      sievedDunklOpL (α : ℂ) (β : ℂ) (primRoot N) N f (e θ) *
          starRingEnd ℂ (g (e θ)) * (sievedJacobiWeight α β N θ : ℂ) =
        (Tdf θ + TBf θ) + ∑ k ∈ range N, TAf k θ := fun θ ↦ by
    by_cases hsin : Real.sin ((N : ℝ) * θ) = 0
    · have hw0 : sievedJacobiWeight α β N θ = 0 :=
        sievedJacobiWeight_eq_zero_of_sin_eq_zero hα.le hβ.le N hsin
      dsimp only [Tdf, TBf, TAf]; simp [hw0]
    · rw [sievedDunklOpL_eq_add_B _ _ hN hq f (one_sub_exp_I_pow_two_mul_ne_zero hsin)]
      dsimp only [Tdf, TBf, TAf]
      simp only [add_mul, sum_mul]; ring
  have hL_right : ∀ θ : ℝ,
      f (e θ) * starRingEnd ℂ (sievedDunklOpL (α : ℂ) (β : ℂ) (primRoot N) N g (e θ)) *
          (sievedJacobiWeight α β N θ : ℂ) =
        (Tdg θ + TBg θ) + ∑ k ∈ range N, TAg k θ := fun θ ↦ by
    by_cases hsin : Real.sin ((N : ℝ) * θ) = 0
    · have hw0 : sievedJacobiWeight α β N θ = 0 :=
        sievedJacobiWeight_eq_zero_of_sin_eq_zero hα.le hβ.le N hsin
      dsimp only [Tdg, TBg, TAg]; simp [hw0]
    · rw [sievedDunklOpL_eq_add_B _ _ hN hq g (one_sub_exp_I_pow_two_mul_ne_zero hsin)]
      dsimp only [Tdg, TBg, TAg]
      simp only [map_add, map_sum, mul_add, add_mul, mul_sum, sum_mul]
      ring
  have hsum_TAf_int : IntervalIntegrable (fun θ ↦ ∑ k ∈ range N, TAf k θ) volume 0 (2 * Real.pi) :=
    have hfun : (fun θ ↦ ∑ k ∈ range N, TAf k θ) = ∑ k ∈ range N, TAf k := by
      ext θ; simp [Finset.sum_apply]
    hfun ▸ IntervalIntegrable.sum (range N) fun k _ ↦ hTAf_int k
  have hsum_TAg_int : IntervalIntegrable (fun θ ↦ ∑ k ∈ range N, TAg k θ) volume 0 (2 * Real.pi) :=
    have hfun : (fun θ ↦ ∑ k ∈ range N, TAg k θ) = ∑ k ∈ range N, TAg k := by
      ext θ; simp [Finset.sum_apply]
    hfun ▸ IntervalIntegrable.sum (range N) fun k _ ↦ hTAg_int k
  rw [sievedUnitCircleInner_def, sievedUnitCircleInner_def,
    intervalIntegral.integral_congr (fun θ _ ↦ hL_left θ),
    intervalIntegral.integral_congr (fun θ _ ↦ hL_right θ),
    intervalIntegral.integral_add (hTdf_int.add hTBf_int) hsum_TAf_int,
    intervalIntegral.integral_add (hTdg_int.add hTBg_int) hsum_TAg_int,
    integral_finset_sum_aux (range N) TAf (fun k _ ↦ hTAf_int k),
    integral_finset_sum_aux (range N) TAg (fun k _ ↦ hTAg_int k),
    hIBP]
  congr 1
  exact sum_congr rfl fun k _ ↦ hTA_eq k

/-- **Theorem `\label{Prop2}` for Laurent Polynomials**: for real parameters $\alpha, \beta > 0$,
any $N \ge 1$, and any Laurent polynomials $f, g \in \mathbb{C}[z, z^{-1}]$,
$(L(N) f, g) = (f, L(N) g)$ with respect to `sievedUnitCircleInner`. -/
theorem sievedUnitCircleInner_sievedDunklOpL_laurent {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {N : ℕ} (hN : 0 < N) (f g : LaurentPolynomial ℂ) :
    sievedUnitCircleInner α β N
        (sievedDunklOpL (α : ℂ) (β : ℂ) (primRoot N) N (laurentEval f)) (laurentEval g) =
      sievedUnitCircleInner α β N
        (laurentEval f) (sievedDunklOpL (α : ℂ) (β : ℂ) (primRoot N) N (laurentEval g)) := by
  have hcont_deriv (p : LaurentPolynomial ℂ) :
      Continuous (fun θ : ℝ ↦ deriv (laurentEval p) (Complex.exp (Complex.I * (θ : ℂ)))) := by
    have hfun : (fun θ : ℝ ↦ deriv (laurentEval p) (Complex.exp (Complex.I * (θ : ℂ)))) =
        fun θ : ℝ ↦ (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ *
          laurentEval (laurentZDeriv p) (Complex.exp (Complex.I * (θ : ℂ))) := by
      ext θ
      have hz := Complex.exp_ne_zero (Complex.I * (θ : ℂ))
      rw [← z_mul_deriv_laurentEval p hz, inv_mul_cancel_left₀ hz]
    rw [hfun]
    have hce : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
    have hcp : Continuous (fun θ : ℝ ↦
        laurentEval (laurentZDeriv p) (Complex.exp (Complex.I * (θ : ℂ)))) :=
      continuous_iff_continuousAt.mpr fun θ ↦
        (hasDerivAt_comp_exp_I (hasDerivAt_laurentEval (laurentZDeriv p)
          (Complex.exp_ne_zero _)).differentiableAt).continuousAt
    exact (hce.inv₀ fun θ ↦ Complex.exp_ne_zero _).mul hcp
  exact sievedUnitCircleInner_sievedDunklOpL hα hβ hN
    (fun θ ↦ (hasDerivAt_laurentEval f (Complex.exp_ne_zero _)).differentiableAt)
    (fun θ ↦ (hasDerivAt_laurentEval g (Complex.exp_ne_zero _)).differentiableAt)
    (hcont_deriv f) (hcont_deriv g)

end Papers.arxiv_2507_03862
