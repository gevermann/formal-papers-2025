module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Jin, Yuhan Huang, Shaojun Wu, Guanyu
   Zhou, Chang-Ling Zou, Luyan Sun, Xiaoting Wang, "Fixed-point quantum continuous search
   algorithm with optimal query complexity", arXiv:2502.15556, https://arxiv.org/abs/2502.15556,
   DOI: https://doi.org/10.1007/s11433-024-2629-1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15556.Defs
public import Papers.arxiv_2502_15556.ChebyshevMatrix
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Fixed-Point Quantum Continuous Search Algorithm and Optimal Query Complexity

This module formalizes the fixed-point quantum continuous search algorithm of Section 2.1
(`sec_algorithm_design`, `main.tex:200-206`, Eq. (4)) of `arXiv:2502.15556`, proving the exact
Yoder–Low–Chuang Chebyshev success-probability identity and optimal $\mathcal{O}(1/\sqrt{\lambda})$
query complexity unconditionally under standard Lean axioms.

## Main definitions

- `arccot`: Real inverse cotangent $\cot^{-1}(x) = \frac{\pi}{2} - \arctan(x) \in (0, \pi)$.
- `ylcParamU`, `ylcEta`, `ylcAlpha`, `ylcBeta`: Fixed-point search parameters
  $\eta^{-1} = T_{1/L}(1/\sqrt{\delta})$, $L = 2q + 1$, and
  $\alpha_j = \beta_{q - j + 1} = -2 \cot^{-1}(\tan(2\pi j / L)\sqrt{1 - \eta^2})$
  (`main.tex:200`).

## Main results

- `fixedPointSearch_matrix_failProb`: Exact 2D subspace failure probability
  $|\langle \bar t | U^{(q)} | \varphi \rangle|^2 = \delta \cdot T_{2q+1}(\sqrt{1-\lambda}/\eta)^2$.
- `fixedPointSearch_successProb`: Exact Hilbert-space success probability identity
  $|\langle t | U^{(q)} | \varphi \rangle|^2 = 1 - \delta \cdot T_{2q+1}(\sqrt{1-\lambda}/\eta)^2$.
- `fixedPointSearch_query_complexity`, `fixedPointSearch_csp_query_complexity`: Eq. (4)
  (`main.tex:201-204`), proving that
  $q \ge \frac{1}{2}\big(\frac{\ln(2/\sqrt{\delta})}{\sqrt{\lambda}} - 1\big)$ guarantees
  $|\langle t | U^{(q)} | \varphi \rangle|^2 \ge 1 - \delta$.
- `fixedPointSearch_sharp_at_extremum`: Sharpness witness showing exact equality
  $|\langle t | U^{(q)} | \varphi \rangle|^2 = 1 - \delta$ is attained at Chebyshev extrema
  $\lambda = 1 - \eta^2 \cos^2(\pi / (2q+1))$ while satisfying Eq. (4).
- `standardGrover_successProb`: Special case $\alpha_j = \beta_j = \pi$ (`main.tex:200`), giving
  $|\langle t | U^{(q)} | \varphi \rangle|^2 = \sin^2((2q+1)\arcsin\sqrt{\lambda})$.
-/

public section

namespace Papers.arxiv_2502_15556

open Complex Matrix Polynomial MeasureTheory
open scoped InnerProductSpace

section YLCParameters

/-- Principal inverse cotangent $\cot^{-1}(x) = \frac{\pi}{2} - \arctan(x) \in (0, \pi)$. -/
noncomputable def arccot (x : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan x

/-- Hyperbolic parameter $u = \frac{1}{2q + 1} \mathrm{arcosh}(1/\sqrt{\delta})$ so that
$\cosh u = T_{1/L}(1/\sqrt{\delta}) = \eta^{-1}$ (`main.tex:200`). -/
noncomputable def ylcParamU (q : ℕ) (δ : ℝ) : ℝ :=
  Real.arcosh (1 / Real.sqrt δ) / (2 * (q : ℝ) + 1)

/-- Parameter $\eta = \big(T_{1/L}(1/\sqrt{\delta})\big)^{-1} = (\cosh u)^{-1}$
(`main.tex:200`). -/
noncomputable def ylcEta (q : ℕ) (δ : ℝ) : ℝ :=
  (Real.cosh (ylcParamU q δ))⁻¹

/-- Fixed-point phase angles $\alpha_j = -2\cot^{-1}(\tan(2\pi j / L)\sqrt{1 - \eta^2})$ for
$L = 2q + 1$ (`main.tex:200`), taking 1-based index $j$. -/
noncomputable def ylcAlpha (q : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  -2 * arccot (Real.tan (2 * Real.pi * (j : ℝ) / (2 * (q : ℝ) + 1)) *
    Real.sqrt (1 - ylcEta q δ ^ 2))

/-- Paired phase angles $\beta_j = \alpha_{q - j + 1}$ (`main.tex:200`), 1-based index $j$. -/
noncomputable def ylcBeta (q : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  ylcAlpha q δ (q + 1 - j)

/-- For $0 < \delta < 1$, `ylcParamU q δ` is strictly positive. -/
theorem ylcParamU_pos (q : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < ylcParamU q δ := by
  unfold ylcParamU
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsqrt_lt1 : Real.sqrt δ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hδ0.le hδ1
  have h1lt : 1 < 1 / Real.sqrt δ := (one_lt_div hsqrt_pos).mpr hsqrt_lt1
  exact div_pos (Real.arcosh_pos h1lt) (by positivity)

/-- Chebyshev defining relation $T_{2q+1}(\eta^{-1}) = 1/\sqrt{\delta}$ (`main.tex:200`). -/
theorem chebyshevT_inv_ylcEta (q : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (ylcEta q δ)⁻¹ = 1 / Real.sqrt δ := by
  rw [ylcEta, inv_inv, Chebyshev.T_real_cosh]
  have hL : (2 * (q : ℝ) + 1) ≠ 0 := by positivity
  have hmul : (((2 * q + 1 : ℕ) : ℤ) : ℝ) * ylcParamU q δ = Real.arcosh (1 / Real.sqrt δ) := by
    unfold ylcParamU
    push_cast
    field_simp [hL]
  rw [hmul]
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have h1le : 1 ≤ 1 / Real.sqrt δ := (one_le_div hsqrt_pos).mpr
    ((Real.sqrt_le_sqrt hδ1.le).trans_eq Real.sqrt_one)
  exact Real.cosh_arcosh h1le

/-- Hyperbolic identity $\sqrt{1 - \eta^2} = \tanh u$ for $u \ge 0$. -/
theorem sqrt_one_sub_ylcEta_sq (q : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.sqrt (1 - ylcEta q δ ^ 2) = Real.tanh (ylcParamU q δ) := by
  set u := ylcParamU q δ
  have hu : 0 < u := ylcParamU_pos q hδ0 hδ1
  have hch : 0 < Real.cosh u := Real.cosh_pos u
  have hsh : 0 ≤ Real.sinh u := (Real.sinh_pos_iff.mpr hu).le
  have hsq : 1 - ylcEta q δ ^ 2 = (Real.tanh u) ^ 2 := by
    rw [ylcEta, Real.tanh_eq_sinh_div_cosh]
    have hid := Real.cosh_sq_sub_sinh_sq u
    have hinv : (Real.cosh u)⁻¹ ^ 2 = 1 / Real.cosh u ^ 2 := by rw [inv_pow, one_div]
    rw [hinv, div_pow]
    field_simp [hch.ne']
    linarith
  rw [hsq, Real.sqrt_sq (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg hsh hch.le)]

end YLCParameters

section YLCMatrixReduction

/-- Factoring $R_\varphi(\alpha)$ as $e^{i\alpha/2} U_0(b, a) S(\alpha/2) U_0(b, a)$. -/
private theorem phaseInversionInitialMatrix_eq_conj {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (α : ℝ) :
    let b : ℂ := ((Real.sqrt (1 - lam) : ℝ) : ℂ)
    let a : ℂ := ((Real.sqrt lam : ℝ) : ℂ)
    phaseInversionInitialMatrix lam α =
      Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) •
        (reflU0 b a * diagS (α / 2) * reflU0 b a) := by
  intro b a
  have hab : b * b + a * a = 1 := by
    have hreal : Real.sqrt (1 - lam) ^ 2 + Real.sqrt lam ^ 2 = 1 := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hlam0]
      ring
    have hc := congrArg Complex.ofReal hreal
    simpa [b, a, sq] using hc
  have hexp_add : Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * (α : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp_sub : Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add]
    simp
  obtain ⟨h00, h01, h10, h11⟩ := phaseInversionInitialMatrix_entries lam α
  obtain ⟨u00, u01, u10, u11⟩ := reflU0_entries b a
  obtain ⟨s00, s01, s10, s11⟩ := diagS_entries (α / 2)
  have hb_eq : ((Real.sqrt (1 - lam) : ℝ) : ℂ) = b := rfl
  have ha_eq : ((Real.sqrt lam : ℝ) : ℂ) = a := rfl
  rw [hb_eq] at h00 h01 h10
  rw [ha_eq] at h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11, u00, u01, u10, u11, s00, s01, s10,
      s11, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, mul_zero,
      add_zero, zero_add]
  · linear_combination -hab - (b * b) * hexp_add - (a * a) * hexp_sub
  · linear_combination -(a * b) * hexp_add + (a * b) * hexp_sub
  · linear_combination -(a * b) * hexp_add + (a * b) * hexp_sub
  · linear_combination -hab - (a * a) * hexp_add - (b * b) * hexp_sub

/-- Factoring $R_t(\beta)$ as $e^{i\beta/2} S(-\beta/2)$. -/
private theorem phaseInversionTargetMatrix_eq_smul (β : ℝ) :
    phaseInversionTargetMatrix β =
      Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ)) • diagS (-(β / 2)) := by
  have hexp_add : Complex.exp (Complex.I * ((β : ℂ) / 2)) *
      Complex.exp (Complex.I * ((β : ℂ) / 2)) = Complex.exp (Complex.I * (β : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hexp_sub : Complex.exp (Complex.I * ((β : ℂ) / 2)) *
      Complex.exp (-(Complex.I * ((β : ℂ) / 2))) = 1 := by
    rw [← Complex.exp_add]
    simp
  obtain ⟨h00, h01, h10, h11⟩ := phaseInversionTargetMatrix_entries β
  obtain ⟨s00, s01, s10, s11⟩ := diagS_entries (-(β / 2))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11, s00, s01, s10, s11,
      Matrix.smul_apply, smul_eq_mul, mul_zero, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, mul_neg, neg_neg]
  · exact hexp_sub.symm
  · exact hexp_add.symm

/-- Core proportionality lemma: for odd $L = 2q + 1$, $u > 0$, and $1 \le m < L$,
each YLC phase matrix `diagS (θ_m)` is a scalar multiple of `unnormS L u m` with scalar of
exact norm `‖cos(mπ/L - iu)‖⁻¹`. -/
private theorem diagS_ylc_eq_smul_unnormS (q : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ} (hmL : m < 2 * q + 1) :
    let L : ℕ := 2 * q + 1
    let u : ℝ := ylcParamU q δ
    let θ : ℝ :=
      if Even m then
        ylcAlpha q δ (m / 2) / 2
      else
        -(ylcBeta q δ ((m + 1) / 2) / 2)
    ∃ c : ℂ,
      ‖c‖ = ‖Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ))‖⁻¹ ∧
      diagS θ = c • unnormS L u m := by
  intro L u θ
  set t : ℝ := (m : ℝ) * Real.pi / (L : ℝ)
  have hu : 0 < u := ylcParamU_pos q hδ0 hδ1
  have hch : 0 < Real.cosh u := Real.cosh_pos u
  have hcost_ne : Real.cos t ≠ 0 := by
    intro hcos0
    rw [Real.cos_eq_zero_iff] at hcos0
    obtain ⟨k, hk⟩ := hcos0
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hrat : (m : ℝ) / (L : ℝ) = (k : ℝ) + 1 / 2 := by
      have : (m : ℝ) / (L : ℝ) * Real.pi = ((k : ℝ) + 1 / 2) * Real.pi := by
        linarith [show t = (m : ℝ) / (L : ℝ) * Real.pi by unfold t; ring]
      exact mul_right_cancel₀ hpi this
    have h2m : (2 * m : ℤ) = (2 * k + 1) * (L : ℤ) := by
      have hreal : (2 * (m : ℝ)) = (2 * (k : ℝ) + 1) * (L : ℝ) := by
        field_simp [hLpos.ne'] at hrat
        linarith
      exact_mod_cast hreal
    have heven : Even ((2 * k + 1) * (L : ℤ)) := by
      rw [← h2m]
      exact ⟨m, by ring⟩
    have hodd : Odd ((2 * k + 1) * (L : ℤ)) :=
      Odd.mul ⟨k, by ring⟩ ⟨q, by simp [L]⟩
    exact (Int.not_even_iff_odd.mpr hodd) heven
  have hsqrt_eta : Real.sqrt (1 - ylcEta q δ ^ 2) = Real.tanh u :=
    sqrt_one_sub_ylcEta_sq q hδ0 hδ1
  set x : ℝ := Real.tan t * Real.tanh u
  have hden_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos_arccot : ∀ y : ℝ, Real.cos (arccot y) = y / Real.sqrt (1 + y ^ 2) := by
    intro y
    rw [arccot, Real.cos_pi_div_two_sub, Real.sin_arctan]
  have hsin_arccot : ∀ y : ℝ, Real.sin (arccot y) = 1 / Real.sqrt (1 + y ^ 2) := by
    intro y
    rw [arccot, Real.sin_pi_div_two_sub, Real.cos_arctan]
  have ht_cast : (((m : ℝ) * Real.pi / (L : ℝ) : ℂ)) = (t : ℂ) := by
    simp [t]
  have hcos_cmplx_sub : Complex.cos ((t : ℂ) - Complex.I * (u : ℂ)) =
      ((Real.cos t * Real.cosh u : ℝ) : ℂ) +
        Complex.I * ((Real.sin t * Real.sinh u : ℝ) : ℂ) := by
    rw [Complex.cos_sub, mul_comm Complex.I (u : ℂ), Complex.cos_mul_I, Complex.sin_mul_I]
    push_cast
    ring
  have hcos_cmplx_add : Complex.cos ((t : ℂ) + Complex.I * (u : ℂ)) =
      ((Real.cos t * Real.cosh u : ℝ) : ℂ) -
        Complex.I * ((Real.sin t * Real.sinh u : ℝ) : ℂ) := by
    rw [Complex.cos_add, mul_comm Complex.I (u : ℂ), Complex.cos_mul_I, Complex.sin_mul_I]
    push_cast
    ring
  have hx_real : x = (Real.sin t * Real.sinh u) / (Real.cos t * Real.cosh u) := by
    rw [show x = Real.tan t * Real.tanh u from rfl, Real.tan_eq_sin_div_cos,
      Real.tanh_eq_sinh_div_cosh]
    ring
  have hnorm_cos : ‖Complex.cos ((t : ℂ) - Complex.I * (u : ℂ))‖ =
      |Real.cos t * Real.cosh u| * Real.sqrt (1 + x ^ 2) := by
    have hsq : ‖Complex.cos ((t : ℂ) - Complex.I * (u : ℂ))‖ ^ 2 =
        (|Real.cos t * Real.cosh u| * Real.sqrt (1 + x ^ 2)) ^ 2 := by
      rw [hcos_cmplx_sub, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        one_mul, zero_add]
      rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), hx_real]
      field_simp [hcost_ne, hch.ne']
    nlinarith [norm_nonneg (Complex.cos ((t : ℂ) - Complex.I * (u : ℂ))),
      mul_nonneg (abs_nonneg (Real.cos t * Real.cosh u)) hden_pos.le]
  have hx_c : (x : ℂ) = ((Real.sin t * Real.sinh u : ℝ) : ℂ) /
      ((Real.cos t * Real.cosh u : ℝ) : ℂ) := by
    exact_mod_cast hx_real
  have hcc : ((Real.cos t * Real.cosh u : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hcost_ne hch.ne')
  have hsq : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  obtain ⟨u00, u01, u10, u11⟩ := unnormS_entries L u m
  obtain ⟨d00, d01, d10, d11⟩ := diagS_entries θ
  rw [ht_cast] at u00 u11
  by_cases hev : Even m
  · have hm_eq : 2 * (m / 2) = m := Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
    have hθ : θ = -arccot x := by
      simp only [θ, hev, ↓reduceIte, ylcAlpha, hsqrt_eta]
      have harg : 2 * Real.pi * ((m / 2 : ℕ) : ℝ) / (2 * (q : ℝ) + 1) = t := by
        unfold t L
        have hcast : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
        push_cast
        have hnum : 2 * Real.pi * ((m / 2 : ℕ) : ℝ) = (m : ℝ) * Real.pi := by
          calc
            2 * Real.pi * ((m / 2 : ℕ) : ℝ) = (2 * ((m / 2 : ℕ) : ℝ)) * Real.pi := by ring
            _ = (m : ℝ) * Real.pi := by rw [hcast]
        rw [hnum]
      rw [harg]
      ring
    refine ⟨(-Complex.I) / (((Real.cos t * Real.cosh u * Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)), ?_, ?_⟩
    · rw [ht_cast, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos hden_pos, ← hnorm_cos, one_div]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, d00, d01, d10, d11, u00, u01, u10, u11,
          Matrix.smul_apply, smul_eq_mul, mul_zero]
      · rw [hθ, Complex.ofReal_neg, mul_neg, mul_comm Complex.I, ← neg_mul, Complex.exp_mul_I,
          Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          hcos_arccot, hsin_arccot, hcos_cmplx_sub, Complex.ofReal_div, Complex.ofReal_div,
          Complex.ofReal_one, Complex.ofReal_mul (Real.cos t * Real.cosh u), hx_c]
        field_simp [hcc, hsq]
        ring_nf
        simp [Complex.I_sq]
      · rw [hθ, Complex.ofReal_neg, mul_neg, neg_neg, mul_comm Complex.I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_arccot, hsin_arccot, hcos_cmplx_add,
          Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_mul (Real.cos t * Real.cosh u), hx_c]
        field_simp [hcc, hsq]
        ring_nf
        simp [Complex.I_sq]
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    obtain ⟨j, hj_eq⟩ := hodd
    have hj_lt : j < q := by omega
    have hidx : q + 1 - (m + 1) / 2 = q - j := by omega
    have hθ : θ = arccot (-x) := by
      simp only [θ, hev, ↓reduceIte, ylcBeta, ylcAlpha, hidx, hsqrt_eta]
      have harg : 2 * Real.pi * ((q - j : ℕ) : ℝ) / (2 * (q : ℝ) + 1) = Real.pi - t := by
        unfold t L
        have hsub : ((q - j : ℕ) : ℝ) = (q : ℝ) - (j : ℝ) := Nat.cast_sub hj_lt.le
        have hmcast : (m : ℝ) = 2 * (j : ℝ) + 1 := by exact_mod_cast hj_eq
        rw [hsub, hmcast]
        have hLne : (2 * (q : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hLne]
        ring
      rw [harg, Real.tan_pi_sub, show -Real.tan t * Real.tanh u = -x by simp [x]]
      ring
    refine ⟨Complex.I / (((Real.cos t * Real.cosh u * Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)), ?_, ?_⟩
    · rw [ht_cast, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos hden_pos, ← hnorm_cos, one_div]
    · ext i j'
      fin_cases i <;> fin_cases j' <;>
        simp only [Fin.zero_eta, Fin.mk_one, d00, d01, d10, d11, u00, u01, u10, u11,
          Matrix.smul_apply, smul_eq_mul, mul_zero]
      · rw [hθ, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, hcos_arccot, hsin_arccot, neg_sq, hcos_cmplx_sub,
          Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
          Complex.ofReal_mul (Real.cos t * Real.cosh u), hx_c]
        field_simp [hcc, hsq]
        ring_nf
        simp [Complex.I_sq]
      · rw [hθ, mul_comm Complex.I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg,
          Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_arccot, hsin_arccot,
          neg_sq, hcos_cmplx_add, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_neg,
          Complex.ofReal_one, Complex.ofReal_mul (Real.cos t * Real.cosh u), hx_c]
        field_simp [hcc, hsq]
        ring_nf
        simp [Complex.I_sq]

/-- Exact 2×2 matrix failure probability of the Yoder–Low–Chuang fixed-point search sequence
(`main.tex:200`):
$|\langle \bar t | U^{(q)} | \varphi \rangle|^2 =
\delta \cdot T_{2q+1}(\sqrt{1-\lambda}/\eta)^2$. -/
theorem fixedPointSearch_matrix_failProb (q : ℕ) {δ lam : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let α : ℕ → ℝ := fun j ↦ ylcAlpha q δ (j + 1)
    let β : ℕ → ℝ := fun j ↦ ylcBeta q δ (j + 1)
    let v₀ : Fin 2 → ℂ := ![((Real.sqrt (1 - lam) : ℝ) : ℂ), ((Real.sqrt lam : ℝ) : ℂ)]
    ‖(groverMatrixSeq lam α β q).mulVec v₀ 0‖ ^ 2 =
      δ * ((Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (Real.sqrt (1 - lam) / ylcEta q δ)) ^ 2 := by
  intro α β v₀
  set L : ℕ := 2 * q + 1
  set u : ℝ := ylcParamU q δ
  set b : ℂ := ((Real.sqrt (1 - lam) : ℝ) : ℂ)
  set a : ℂ := ((Real.sqrt lam : ℝ) : ℂ)
  have hab : b ^ 2 + a ^ 2 = 1 := by
    have hr : Real.sqrt (1 - lam) ^ 2 + Real.sqrt lam ^ 2 = 1 := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hlam0]; ring
    have hc := congrArg Complex.ofReal hr
    simpa [b, a] using hc
  have hscale : ∀ k ≤ q, ∃ c : ℂ,
      ‖c‖ = (∏ m ∈ Finset.Icc 1 (2 * k),
        ‖Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ))‖)⁻¹ ∧
      groverMatrixSeq lam α β k * reflU0 b a = c • unnormProd b a L u (2 * k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨1, by simp, by simp [groverMatrixSeq_zero]⟩
    | succ k ih =>
      obtain ⟨ck, hck_norm, hck_eq⟩ := ih (Nat.le_of_succ_le hk)
      have hm1_lt : 2 * k + 1 < 2 * q + 1 := by omega
      have hm2_lt : 2 * k + 2 < 2 * q + 1 := by omega
      obtain ⟨c1, hc1_norm, hc1_eq⟩ := diagS_ylc_eq_smul_unnormS q hδ0 hδ1 hm1_lt
      obtain ⟨c2, hc2_norm, hc2_eq⟩ := diagS_ylc_eq_smul_unnormS q hδ0 hδ1 hm2_lt
      have hnot_ev : ¬ Even (2 * k + 1) := by
        rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
      have hev : Even (2 * k + 2) := ⟨k + 1, by ring⟩
      have hdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hdiv2 : (2 * k + 2) / 2 = k + 1 := by omega
      simp only [hnot_ev, ↓reduceIte, hdiv1] at hc1_eq
      simp only [hev, ↓reduceIte, hdiv2] at hc2_eq
      set p1 : ℂ := Complex.exp (Complex.I * ((α k / 2 : ℝ) : ℂ))
      set p2 : ℂ := Complex.exp (Complex.I * ((β k / 2 : ℝ) : ℂ))
      have hp1 : ‖p1‖ = 1 := by
        dsimp only [p1]
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have hp2 : ‖p2‖ = 1 := by
        dsimp only [p2]
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      refine ⟨p1 * p2 * c2 * c1 * ck, ?_, ?_⟩
      · have hIcc : Finset.Icc 1 (2 * (k + 1)) =
            insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (2 * k))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
        simp only [norm_mul, hp1, hp2, one_mul, hc1_norm, hc2_norm, hck_norm, mul_inv]
        ring
      · rw [groverMatrixSeq_succ, phaseInversionInitialMatrix_eq_conj hlam0 hlam1,
          phaseInversionTargetMatrix_eq_smul]
        change (p1 • (reflU0 b a * diagS (α k / 2) * reflU0 b a)) *
            (p2 • diagS (-(β k / 2))) * groverMatrixSeq lam α β k * reflU0 b a = _
        have hstep_eq : (p1 • (reflU0 b a * diagS (α k / 2) * reflU0 b a)) *
            (p2 • diagS (-(β k / 2))) * groverMatrixSeq lam α β k * reflU0 b a =
            (p1 * p2) • (reflU0 b a * diagS (α k / 2) * reflU0 b a * diagS (-(β k / 2)) *
              (groverMatrixSeq lam α β k * reflU0 b a)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          rw [mul_comm p2 p1]
        rw [hstep_eq, hck_eq, hc2_eq, hc1_eq]
        change (p1 * p2) • (reflU0 b a * (c2 • unnormS L u (2 * k + 2)) * reflU0 b a *
            (c1 • unnormS L u (2 * k + 1)) * (ck • unnormProd b a L u (2 * k))) =
          (p1 * p2 * c2 * c1 * ck) • unnormProd b a L u (2 * k + 2)
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        congr 1
        · ring
        · simp only [unnormProd_succ, Matrix.mul_assoc]
  obtain ⟨u00, u01, u10, u11⟩ := reflU0_entries b a
  have hv₀ : v₀ = (reflU0 b a).mulVec ![1, 0] := by
    ext i
    fin_cases i <;>
      simp [Fin.zero_eta, Fin.mk_one, v₀, u00, u01, u10, u11, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, b, a]
  have hentry : (groverMatrixSeq lam α β q).mulVec v₀ 0 =
      (groverMatrixSeq lam α β q * reflU0 b a) 0 0 := by
    rw [hv₀, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨c, hc_norm, hc_eq⟩ := hscale q le_rfl
  rw [hentry, hc_eq, Matrix.smul_apply, smul_eq_mul, norm_mul, hc_norm, prod_norm_cos_eq q u]
  have hW00 := unnormProd_zero_zero b a hab q u
  have hnormW := congrArg norm hW00
  have hch_pos : 0 < Real.cosh u := Real.cosh_pos u
  have hnorm_chu : ‖Complex.cosh (u : ℂ)‖ = Real.cosh u := by
    rw [← Complex.ofReal_cosh, Complex.norm_real, Real.norm_of_nonneg hch_pos.le]
  have hT_real : (Chebyshev.T ℂ (2 * q + 1 : ℕ)).eval (b * Complex.cosh (u : ℂ)) =
      (((Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (Real.sqrt (1 - lam) / ylcEta q δ) : ℝ) : ℂ) := by
    have harg : b * Complex.cosh (u : ℂ) = ((Real.sqrt (1 - lam) / ylcEta q δ : ℝ) : ℂ) := by
      rw [ylcEta, div_inv_eq_mul, Complex.ofReal_mul, Complex.ofReal_cosh]
    rw [harg, ← Chebyshev.complex_ofReal_eval_T]
  rw [hT_real] at hnormW
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_ofNat,
    hnorm_chu, Complex.norm_real, Real.norm_eq_abs] at hnormW
  have hW_norm : ‖unnormProd b a L u (2 * q) 0 0‖ =
      |(Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (Real.sqrt (1 - lam) / ylcEta q δ)| /
        ((2 : ℝ) ^ (2 * q) * Real.cosh u) := by
    rw [eq_div_iff (mul_ne_zero (by positivity) hch_pos.ne')]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * q) := by positivity
    calc
      ‖unnormProd b a L u (2 * q) 0 0‖ * ((2 : ℝ) ^ (2 * q) * Real.cosh u)
          = (2 : ℝ) ^ (2 * q) * (Real.cosh u * ‖unnormProd b a L u (2 * q) 0 0‖) := by ring
      _ = (2 : ℝ) ^ (2 * q) *
            (1 / (2 : ℝ) ^ (2 * q) *
              |(Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (Real.sqrt (1 - lam) / ylcEta q δ)|) := by
        rw [hnormW]
      _ = |(Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (Real.sqrt (1 - lam) / ylcEta q δ)| := by
        field_simp [h2pos.ne']
  rw [hW_norm]
  have hchLu_eq : Real.cosh ((L : ℝ) * u) = 1 / Real.sqrt δ := by
    have h1 := chebyshevT_inv_ylcEta q hδ0 hδ1
    rw [ylcEta, inv_inv, Chebyshev.T_real_cosh] at h1
    simpa [L, u] using h1
  have hden_ne : (2 : ℝ) ^ (2 * q) * Real.cosh u ≠ 0 := by positivity
  have hratio : (Real.cosh ((L : ℝ) * u) / ((2 : ℝ) ^ (2 * q) * Real.cosh u))⁻¹ *
      (|(Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (Real.sqrt (1 - lam) / ylcEta q δ)| /
        ((2 : ℝ) ^ (2 * q) * Real.cosh u)) =
      Real.sqrt δ *
        |(Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (Real.sqrt (1 - lam) / ylcEta q δ)| := by
    rw [hchLu_eq]
    have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
    field_simp [hden_ne, hsqrt_pos.ne']
  rw [hratio, mul_pow, Real.sq_sqrt hδ0.le, sq_abs]

end YLCMatrixReduction

section FixedPointSearchMain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Exact fixed-point success probability identity on any complex Hilbert space (`main.tex:200`):
$|\langle t | U^{(q)} | \varphi \rangle|^2 = 1 - \delta \cdot T_{2q+1}(\sqrt{1-\lambda}/\eta)^2$. -/
theorem fixedPointSearch_successProb {tbar t φ : H}
    (htbar : ‖tbar‖ = 1) (ht : ‖t‖ = 1) (hφ_norm : ‖φ‖ = 1) (horth : ⟪tbar, t⟫_ℂ = 0)
    {lam δ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hφ : φ = ((Real.sqrt (1 - lam) : ℝ) : ℂ) • tbar + ((Real.sqrt lam : ℝ) : ℂ) • t)
    (q : ℕ) :
    let α : ℕ → ℝ := fun j ↦ ylcAlpha q δ (j + 1)
    let β : ℕ → ℝ := fun j ↦ ylcBeta q δ (j + 1)
    ‖⟪t, groverSeq hφ_norm ht α β q φ⟫_ℂ‖ ^ 2 =
      1 - δ *
        ((Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (Real.sqrt (1 - lam) / ylcEta q δ)) ^ 2 := by
  intro α β
  let v₀ : Fin 2 → ℂ := ![((Real.sqrt (1 - lam) : ℝ) : ℂ), ((Real.sqrt lam : ℝ) : ℂ)]
  set w : Fin 2 → ℂ := (groverMatrixSeq lam α β q).mulVec v₀
  have hstate : groverSeq hφ_norm ht α β q φ = fromTwoDimCoords tbar t w := by
    have hv₀ : φ = fromTwoDimCoords tbar t v₀ := by
      rw [fromTwoDimCoords_eq]
      simpa [v₀] using hφ
    conv_lhs => arg 2; rw [hv₀]
    exact groverSeq_fromTwoDimCoords htbar ht hφ_norm horth hφ α β q v₀
  have hnorm_w : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by
    have h1 : ‖fromTwoDimCoords tbar t w‖ ^ 2 = 1 := by
      rw [← hstate, LinearIsometryEquiv.norm_map, hφ_norm, one_pow]
    have horth_smul : ⟪w 0 • tbar, w 1 • t⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
    rw [fromTwoDimCoords_eq, norm_add_sq_of_inner_eq_zero horth_smul, norm_smul, norm_smul,
      htbar, ht, mul_one, mul_one] at h1
    exact h1
  have hinner_t : ⟪t, groverSeq hφ_norm ht α β q φ⟫_ℂ = w 1 := by
    rw [hstate, inner_t_fromTwoDimCoords ht horth]
  have hfail := fixedPointSearch_matrix_failProb q hδ0 hδ1 hlam0 hlam1
  rw [hinner_t]
  linarith

/-- Eq. (4) (`main.tex:201-204`, Optimal $\mathcal{O}(1/\sqrt{\lambda})$ query complexity):
for $0 < \delta < 1$, $0 < \lambda \le 1$, and any $q \in \mathbb{N}$ satisfying
$q \ge \frac{1}{2}\big(\frac{\ln(2/\sqrt{\delta})}{\sqrt{\lambda}} - 1\big)$,
the fixed-point quantum continuous search algorithm achieves
$|\langle t | U^{(q)} | \varphi \rangle|^2 \ge 1 - \delta$. -/
theorem fixedPointSearch_query_complexity {tbar t φ : H}
    (htbar : ‖tbar‖ = 1) (ht : ‖t‖ = 1) (hφ_norm : ‖φ‖ = 1) (horth : ⟪tbar, t⟫_ℂ = 0)
    {lam δ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hφ : φ = ((Real.sqrt (1 - lam) : ℝ) : ℂ) • tbar + ((Real.sqrt lam : ℝ) : ℂ) • t)
    {q : ℕ} (hq : (Real.log (2 / Real.sqrt δ) / Real.sqrt lam - 1) / 2 ≤ (q : ℝ)) :
    let α : ℕ → ℝ := fun j ↦ ylcAlpha q δ (j + 1)
    let β : ℕ → ℝ := fun j ↦ ylcBeta q δ (j + 1)
    1 - δ ≤ ‖⟪t, groverSeq hφ_norm ht α β q φ⟫_ℂ‖ ^ 2 := by
  intro α β
  rw [fixedPointSearch_successProb htbar ht hφ_norm horth hlam0.le hlam1 hδ0 hδ1 hφ q]
  set u := ylcParamU q δ
  have hu : 0 < u := ylcParamU_pos q hδ0 hδ1
  have hsqrtδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsqrtlam_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have harcosh_lt : Real.arcosh (1 / Real.sqrt δ) < Real.log (2 / Real.sqrt δ) := by
    have h1lt : 1 < 1 / Real.sqrt δ := (one_lt_div hsqrtδ_pos).mpr
      ((Real.sqrt_lt_sqrt hδ0.le hδ1).trans_eq Real.sqrt_one)
    have hexp_arcosh := Real.exp_arcosh h1lt.le
    have hsq_lt : Real.sqrt ((1 / Real.sqrt δ) ^ 2 - 1) < 1 / Real.sqrt δ := by
      rw [Real.sqrt_lt' (by positivity)]
      linarith
    have htwo : 2 / Real.sqrt δ = 1 / Real.sqrt δ + 1 / Real.sqrt δ := by ring
    have hsum_lt : 1 / Real.sqrt δ + Real.sqrt ((1 / Real.sqrt δ) ^ 2 - 1) < 2 / Real.sqrt δ := by
      linarith
    rw [← Real.exp_lt_exp, hexp_arcosh, Real.exp_log (by positivity)]
    exact hsum_lt
  have hL_ge : Real.log (2 / Real.sqrt δ) / Real.sqrt lam ≤ 2 * (q : ℝ) + 1 := by linarith
  have hL_pos : (0 : ℝ) < 2 * (q : ℝ) + 1 := by positivity
  have hu_lt : u < Real.sqrt lam := by
    unfold u ylcParamU
    rw [div_lt_iff₀ hL_pos]
    calc
      Real.arcosh (1 / Real.sqrt δ) < Real.log (2 / Real.sqrt δ) := harcosh_lt
      _ ≤ Real.sqrt lam * (2 * (q : ℝ) + 1) := by
        rwa [div_le_iff₀ hsqrtlam_pos, mul_comm] at hL_ge
  have htanh_lt : Real.tanh u < u := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos u)]
    let f : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
    have hf0 : f 0 = 0 := by simp [f]
    have hderiv : ∀ s, HasDerivAt f (s * Real.sinh s) s := by
      intro s
      have h1 : HasDerivAt (fun r ↦ r * Real.cosh r)
          (1 * Real.cosh s + s * Real.sinh s) s :=
        (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
      have h2 : HasDerivAt (fun r ↦ r * Real.cosh r - Real.sinh r)
          ((1 * Real.cosh s + s * Real.sinh s) - Real.cosh s) s :=
        h1.sub (Real.hasDerivAt_sinh s)
      simpa [f] using h2
    have hstrict : StrictMonoOn f (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
      · exact fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hderiv s).deriv]
        exact mul_pos hs (Real.sinh_pos_iff.mpr hs)
    have hpos : f 0 < f u := hstrict (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu.le hu
    rw [hf0] at hpos
    change 0 < u * Real.cosh u - Real.sinh u at hpos
    linarith
  have harg_le1 : |Real.sqrt (1 - lam) / ylcEta q δ| ≤ 1 := by
    have hη_pos : 0 < ylcEta q δ := inv_pos.mpr (Real.cosh_pos u)
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hη_pos.le), div_le_one hη_pos]
    have hsq_lt : 1 - ylcEta q δ ^ 2 < lam := by
      have h1 : Real.sqrt (1 - ylcEta q δ ^ 2) < Real.sqrt lam := by
        rw [sqrt_one_sub_ylcEta_sq q hδ0 hδ1]
        exact htanh_lt.trans hu_lt
      have h2 := mul_self_lt_mul_self (Real.sqrt_nonneg _) h1
      rwa [Real.mul_self_sqrt (by
        have hch1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
        have : ylcEta q δ ≤ 1 := inv_le_one_of_one_le₀ hch1
        nlinarith), Real.mul_self_sqrt hlam0.le] at h2
    have hle : 1 - lam ≤ ylcEta q δ ^ 2 := by linarith
    calc
      Real.sqrt (1 - lam) ≤ Real.sqrt (ylcEta q δ ^ 2) := Real.sqrt_le_sqrt hle
      _ = ylcEta q δ := Real.sqrt_sq hη_pos.le
  have hT_le1 :
      |(Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (Real.sqrt (1 - lam) / ylcEta q δ)| ≤ 1 :=
    Chebyshev.abs_eval_T_real_le_one _ harg_le1
  have hT_sq_le1 :
      ((Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (Real.sqrt (1 - lam) / ylcEta q δ)) ^ 2 ≤ 1 := by
    nlinarith [sq_abs ((Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (Real.sqrt (1 - lam) / ylcEta q δ)),
      abs_nonneg ((Chebyshev.T ℝ (2 * q + 1 : ℕ)).eval (Real.sqrt (1 - lam) / ylcEta q δ))]
  nlinarith

/-- Concrete $L^2(X, \mu; \mathbb{C})$ fixed-point continuous search guarantee (`main.tex:200-204`):
for a normalized initial state $|\varphi\rangle \in L^2(X, \mu; \mathbb{C})$ with target overlap
$\lambda = \int_Q |\varphi(x)|^2 \, d\mu \in (0, 1)$, running
$q \ge \frac{1}{2}\big(\frac{\ln(2/\sqrt{\delta})}{\sqrt{\lambda}} - 1\big)$ iterations of
`groverSeq` achieves $|\langle t | U^{(q)} | \varphi \rangle|^2 \ge 1 - \delta$. -/
theorem fixedPointSearch_csp_query_complexity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Q : Set X} (hQ : MeasurableSet Q) {φ : Lp ℂ 2 μ} (hφ : ‖φ‖ = 1)
    (hlam0 : 0 < targetOverlap Q hQ φ) (hlam1 : targetOverlap Q hQ φ < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {q : ℕ}
    (hq : (Real.log (2 / Real.sqrt δ) / Real.sqrt (targetOverlap Q hQ φ) - 1) / 2 ≤ (q : ℝ)) :
    let α : ℕ → ℝ := fun j ↦ ylcAlpha q δ (j + 1)
    let β : ℕ → ℝ := fun j ↦ ylcBeta q δ (j + 1)
    1 - δ ≤ ‖⟪targetState Q hQ φ,
      groverSeq hφ (norm_targetState hQ hlam0) α β q φ⟫_ℂ‖ ^ 2 :=
  fixedPointSearch_query_complexity (norm_nonTargetState hQ hφ hlam1) (norm_targetState hQ hlam0)
    hφ (inner_nonTargetState_targetState Q hQ φ) hlam0 hlam1.le hδ0 hδ1
    (initialState_decomp hQ hφ hlam0 hlam1) hq

/-- Sharpness of $\ge 1 - \delta$ vs strict $> 1 - \delta$ in `main.tex:200-202`:
for $q = 1, \delta = 1/4$, at the Chebyshev extremum $\lambda = 1 - (\eta \cos(\pi/3))^2$,
Eq. (4) holds ($q \ge \frac{1}{2}(\frac{\ln(2/\sqrt{\delta})}{\sqrt{\lambda}} - 1)$),
yet the exact success probability equals $1 - \delta$ (not strictly $> 1 - \delta$). -/
theorem fixedPointSearch_sharp_at_extremum {tbar t : H}
    (htbar : ‖tbar‖ = 1) (ht : ‖t‖ = 1) (horth : ⟪tbar, t⟫_ℂ = 0) :
    let δ : ℝ := 1 / 4
    let q : ℕ := 1
    let lam : ℝ := 1 - (ylcEta q δ * Real.cos (Real.pi / 3)) ^ 2
    let φ : H := ((Real.sqrt (1 - lam) : ℝ) : ℂ) • tbar + ((Real.sqrt lam : ℝ) : ℂ) • t
    0 < lam ∧ lam < 1 ∧ ∃ hφ_norm : ‖φ‖ = 1,
      (Real.log (2 / Real.sqrt δ) / Real.sqrt lam - 1) / 2 ≤ (q : ℝ) ∧
      ‖⟪t, groverSeq hφ_norm ht (fun j ↦ ylcAlpha q δ (j + 1))
        (fun j ↦ ylcBeta q δ (j + 1)) q φ⟫_ℂ‖ ^ 2 = 1 - δ := by
  intro δ q lam φ
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ1 : δ < 1 := by norm_num [δ]
  have hu : 0 < ylcParamU q δ := ylcParamU_pos q hδ0 hδ1
  have hη_pos : 0 < ylcEta q δ := inv_pos.mpr (Real.cosh_pos _)
  have hη_lt1 : ylcEta q δ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr hu.ne')
  have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hlam_eq : lam = 1 - (ylcEta q δ) ^ 2 / 4 := by
    simp only [lam, hcos]; ring
  have hlam0 : 0 < lam := by
    rw [hlam_eq]
    nlinarith [sq_nonneg (ylcEta q δ)]
  have hlam1 : lam < 1 := by
    rw [hlam_eq]
    nlinarith
  have hφ_norm : ‖φ‖ = 1 := by
    have hhorth : ⟪((Real.sqrt (1 - lam) : ℝ) : ℂ) • tbar,
        ((Real.sqrt lam : ℝ) : ℂ) • t⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [show φ = _ from rfl, norm_add_sq_of_inner_eq_zero hhorth, norm_smul, norm_smul,
        htbar, ht, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith), Real.sq_sqrt hlam0.le]
      ring
    nlinarith [norm_nonneg φ]
  refine ⟨hlam0, hlam1, hφ_norm, ?_, ?_⟩
  · have hsqrtδ : Real.sqrt δ = 1 / 2 := by
      rw [show δ = (1 / 2) ^ 2 by norm_num [δ], Real.sqrt_sq (by norm_num)]
    rw [hsqrtδ]
    have hlam_ge : (3 / 4 : ℝ) < lam := by
      rw [hlam_eq]; nlinarith
    have hsqrtlam_gt : (4 / 5 : ℝ) < Real.sqrt lam := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hlog4_lt : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
      have h4 : (2 / (1 / 2 : ℝ)) = 4 := by norm_num
      rw [h4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have hlog2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      norm_num
      linarith
    have hdiv_le : Real.log (2 / (1 / 2 : ℝ)) / Real.sqrt lam ≤ 3 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hlam0)]
      nlinarith
    simp only [q, Nat.cast_one]
    linarith
  · rw [fixedPointSearch_successProb htbar ht hφ_norm horth hlam0.le hlam1.le hδ0 hδ1 rfl q]
    have harg : Real.sqrt (1 - lam) / ylcEta q δ = Real.cos (Real.pi / 3) := by
      have h1mlam : 1 - lam = (ylcEta q δ * Real.cos (Real.pi / 3)) ^ 2 := by simp [lam]
      rw [h1mlam, Real.sqrt_sq (mul_nonneg hη_pos.le (by rw [hcos]; norm_num)),
        mul_div_cancel_left₀ _ hη_pos.ne']
    rw [harg, Chebyshev.T_real_cos]
    have h3 : (((2 * q + 1 : ℕ) : ℤ) : ℝ) * (Real.pi / 3) = Real.pi := by
      simp [q]; ring
    rw [h3, Real.cos_pi]
    ring

/-- Original non-fixed-point Grover special case (`main.tex:200`): when $\alpha_j = \beta_j = \pi$,
$q$ iterations rotate the state in $\mathcal{T}$ by $2q \arcsin\sqrt{\lambda}$, giving
$|\langle t | U^{(q)} | \varphi \rangle|^2 = \sin^2((2q+1)\arcsin\sqrt{\lambda})$. -/
theorem standardGrover_successProb {tbar t φ : H}
    (htbar : ‖tbar‖ = 1) (ht : ‖t‖ = 1) (hφ_norm : ‖φ‖ = 1) (horth : ⟪tbar, t⟫_ℂ = 0)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hφ : φ = ((Real.sqrt (1 - lam) : ℝ) : ℂ) • tbar + ((Real.sqrt lam : ℝ) : ℂ) • t)
    (q : ℕ) :
    ‖⟪t, groverSeq hφ_norm ht (fun _ ↦ Real.pi) (fun _ ↦ Real.pi) q φ⟫_ℂ‖ ^ 2 =
      Real.sin ((2 * (q : ℝ) + 1) * Real.arcsin (Real.sqrt lam)) ^ 2 := by
  set θ : ℝ := Real.arcsin (Real.sqrt lam)
  have hsinθ : Real.sin θ = Real.sqrt lam := by
    refine Real.sin_arcsin ?_ ?_
    · linarith [Real.sqrt_nonneg lam]
    · exact (Real.sqrt_le_sqrt hlam1).trans_eq Real.sqrt_one
  have hcosθ : Real.cos θ = Real.sqrt (1 - lam) := by
    rw [Real.cos_arcsin, Real.sq_sqrt hlam0]
  let v₀ : Fin 2 → ℂ := ![((Real.sqrt (1 - lam) : ℝ) : ℂ), ((Real.sqrt lam : ℝ) : ℂ)]
  have hv₀ : φ = fromTwoDimCoords tbar t v₀ := by
    rw [fromTwoDimCoords_eq]
    simpa [v₀] using hφ
  obtain ⟨h00, h01, h10, h11⟩ := phaseInversionInitialMatrix_entries lam Real.pi
  obtain ⟨t00, t01, t10, t11⟩ := phaseInversionTargetMatrix_entries Real.pi
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  rw [hexp] at h00 h01 h10 h11 t11
  have hstep : ∀ k : ℕ,
      (groverMatrixSeq lam (fun _ ↦ Real.pi) (fun _ ↦ Real.pi) k).mulVec v₀ =
        ![(((-1 : ℝ) ^ k * Real.cos ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ),
          (((-1 : ℝ) ^ k * Real.sin ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ)] := by
    intro k
    induction k with
    | zero =>
      ext i
      fin_cases i <;> simp [groverMatrixSeq_zero, v₀, hcosθ, hsinθ]
    | succ k ih =>
      rw [groverMatrixSeq_succ, ← Matrix.mulVec_mulVec, ih]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_two, h00, h01, t00, t01, t10, t11, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, add_zero, zero_add, Nat.cast_add, Nat.cast_one]
        have hangle : (2 * ((k : ℝ) + 1) + 1) * θ = (2 * (k : ℝ) + 1) * θ + 2 * θ := by ring
        rw [hangle, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul, ← hcosθ, ← hsinθ]
        push_cast
        rw [pow_succ]
        ring
      · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_two, h10, h11, t00, t01, t10, t11, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, add_zero, zero_add, Nat.cast_add, Nat.cast_one]
        have hangle : (2 * ((k : ℝ) + 1) + 1) * θ = (2 * (k : ℝ) + 1) * θ + 2 * θ := by ring
        rw [hangle, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul, ← hcosθ, ← hsinθ]
        have hcs : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 :=
          Complex.cos_sq_add_sin_sq (θ : ℂ)
        push_cast
        rw [pow_succ]
        linear_combination 2 * (-1 : ℂ) ^ k * Complex.sin ((2 * (k : ℂ) + 1) * (θ : ℂ)) * hcs
  have hstate : groverSeq hφ_norm ht (fun _ ↦ Real.pi) (fun _ ↦ Real.pi) q φ =
      fromTwoDimCoords tbar t
        ((groverMatrixSeq lam (fun _ ↦ Real.pi) (fun _ ↦ Real.pi) q).mulVec v₀) := by
    conv_lhs => arg 2; rw [hv₀]
    exact groverSeq_fromTwoDimCoords htbar ht hφ_norm horth hφ _ _ q v₀
  rw [hstate, inner_t_fromTwoDimCoords ht horth, hstep q]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_pow]
  rw [← pow_mul, mul_comm q 2, pow_mul, neg_one_sq, one_pow, one_mul]

end FixedPointSearchMain

end Papers.arxiv_2502_15556

end
