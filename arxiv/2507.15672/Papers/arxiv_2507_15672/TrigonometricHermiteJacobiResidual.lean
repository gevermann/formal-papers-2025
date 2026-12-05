module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Starovoitov, I. V. Kruglikov, T. M.
   Osnach, "Consistent rational approximations of power series, trigonometric series and series
   of Chebyshev polynomials", arXiv:2507.15672v1, https://arxiv.org/abs/2507.15672v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15672.TrigonometricHermiteJacobiDefs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Trigonometric Hermite–Jacobi Existence and Eq. (32) Residual Analysis

Part 1 of Theorem 4 and the residual Fourier analysis (Eq. (32)) of
Starovoitov, Kruglikov, and Osnach (`arXiv:2507.15672`, Section 2.3), proved under standard Lean
axioms.

Includes the sharp repair of the factor-of-2 slip in Eq. (32) (line 790): the `(n + 1)`-st
cosine residual coefficient equals `b_m * b_0 * \tilde{a}^j_{n+m+1}` rather than
`2 * b_m * b_0 * \tilde{a}^j_{n+m+1}` (`trigML_residual_coeff_succ`,
`trigML_residual_coeff_succ_ne_two_mul`).

## Main declarations

* `trigML_isTrigHermiteJacobiApprox`: Theorem 4 Part 1 (existence of real
  trigonometric Hermite–Jacobi approximations to `G_{k,\gamma}` for `n ≥ n₀`, Eqs. (28)–(29)).
* `trigMLDenPoly_cosCoeff_top`: leading cosine coefficient of `trigMLDenPoly`.
* `trigML_residual_hasSum`: Eq. (32) Fourier identity and convergent cosine residual expansion.
* `trigML_residual_coeff_succ`, `trigML_residual_coeff_succ_ne_two_mul`: sharp Eq. (32)
  formula `α^j_{n+1} = b_m * b_0 * \tilde{a}^j_{n+m+1}` and explicit nonvanishing witness.
* `trigML_not_isTrigHermitePadeApprox`: `(trigMLNumPoly, trigMLDenPoly)` does not solve
  Problem `A^t` when `mVec ≠ 0` and `0 < λ_0 < ... < λ_{k-1}`.
-/

public section

open Filter MeasureTheory Polynomial PowerSeries Set
open scoped BigOperators ComplexConjugate LaurentPolynomial Matrix Polynomial

namespace Papers.arxiv_2507_15672

section RealComplexBridgeHelpers

private lemma map_aptekarevDenPolyReal_inv (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) :
    (PowerSeries.map Complex.ofRealHom (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧))⁻¹ =
      PowerSeries.map Complex.ofRealHom ((aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹) := by
  have hQ0 : PowerSeries.constantCoeff (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_aptekarevDenPolyReal]
    exact one_ne_zero
  refine (PowerSeries.inv_eq_iff_mul_eq_one (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact Complex.ofRealHom.injective.ne hQ0)).mpr ?_
  rw [← map_mul, PowerSeries.inv_mul_cancel _ hQ0, map_one]

private lemma map_real_aptekarev_rat (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) :
    PowerSeries.map Complex.ofRealHom
        ((aptekarevNumPolyReal γ n lam mVec j : ℝ⟦X⟧) *
          (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹) =
      (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
        (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹ := by
  rw [map_mul, ← map_aptekarevDenPolyReal_inv, aptekarevNumPoly_def, aptekarevDenPoly_def,
    coe_poly_map_ofReal, coe_poly_map_ofReal]

private lemma map_real_aptekarev_rem (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) :
    PowerSeries.map Complex.ofRealHom
        (systemEReal γ lam j -
          (aptekarevNumPolyReal γ n lam mVec j : ℝ⟦X⟧) *
            (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹) =
      systemE γ lam j -
        (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
          (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹ := by
  rw [map_sub, map_systemEReal, map_real_aptekarev_rat]

end RealComplexBridgeHelpers

/-! ### Section 4: Theorem 4 Part 1 (Existence) -/

section Theorem8Part1

/-- **Theorem 4, Part 1 (Existence, Eqs. (28) and (29))**:
for `NonNegIntFree γ`, there exists `n₀` such that for every `n ≥ n₀`:
`mVec i ≤ n` for all `i`, `1 ≤ n + γ`, `trigMLDenPoly` is strictly positive on `ℝ`, and
`(trigMLNumPoly, trigMLDenPoly)` forms a real trigonometric Hermite–Jacobi approximation to
`systemG γ lam`. -/
theorem trigML_isTrigHermiteJacobiApprox {γ : ℝ} (hγ : NonNegIntFree γ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ i : Fin k, mVec i ≤ n) ∧
      1 ≤ (n : ℝ) + γ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (aptekarevDenPoly γ n lam mVec).eval z ≠ 0) ∧
      (∀ x : ℝ, 0 < (trigMLDenPoly γ n lam mVec).eval x) ∧
      IsTrigHermiteJacobiApprox (systemG γ lam) n mVec
        (fun j ↦ ofRealTrigPoly (trigMLNumPoly γ n lam mVec j))
        (ofRealTrigPoly (trigMLDenPoly γ n lam mVec)) := by
  obtain ⟨n₁, hn₁⟩ := aptekarev_closedBall_hasSum_remainder hγ lam mVec
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 - γ)
  refine ⟨max n₁ (max (PowerSeries.multiIndexOrder mVec) n₂), fun n hn ↦ ?_⟩
  set m := PowerSeries.multiIndexOrder mVec
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hmn : m ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2 : n₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hmi : ∀ i : Fin k, mVec i ≤ n := fun i ↦ (PowerSeries.le_multiIndexOrder mVec i).trans hmn
  have hnγ : 1 ≤ (n : ℝ) + γ := by
    have : 1 - γ < (n : ℝ) := hn₂.trans_le (Nat.cast_le.mpr hn2); linarith
  obtain ⟨hmi1, hQ_ball, hRem_sum, _⟩ := hn₁ n hn1
  have hQ_pos : ∀ x : ℝ, 0 < (trigMLDenPoly γ n lam mVec).eval x := fun x ↦
    trigMLDenPoly_eval_pos_of_ne_zero (hQ_ball _ (by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]))
  refine ⟨hmi, hnγ, hQ_ball, hQ_pos, isTrigHermiteJacobiApprox_of_realTrigPoly (systemG γ lam)
    n mVec (trigMLNumPoly γ n lam mVec) (trigMLDenPoly γ n lam mVec)
    (fun x ↦ (hQ_pos x).ne') ?_ ?_⟩
  · intro j
    let g_R : ℝ⟦X⟧ := (aptekarevNumPolyReal γ n lam mVec j : ℝ⟦X⟧) *
      (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹
    let s : TrigSeries := ⟨2 * PowerSeries.coeff 0 g_R, fun l ↦ PowerSeries.coeff l g_R, fun _ ↦ 0⟩
    have hg_map : PowerSeries.map Complex.ofRealHom g_R =
        (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
          (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹ :=
      map_real_aptekarev_rat γ n lam mVec j
    have hg_hasSum : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        HasSum (fun l : ℕ ↦ ((PowerSeries.coeff l g_R : ℝ) : ℂ) * z ^ l)
          ((aptekarevNumPoly γ n lam mVec j).eval z /
            (aptekarevDenPoly γ n lam mVec).eval z) := by
      intro z hz
      have hf_has : HasSum (fun l : ℕ ↦ (systemE γ lam j).coeff l * z ^ l)
          ((systemE γ lam j).evalSeries z) := by
        rw [PowerSeries.evalSeries_def, systemE_apply]
        exact (summable_mittagLefflerSeries hγ (lam j) z).hasSum
      have hHJ := isHermiteJacobiApprox_aptekarev hγ n lam mVec hmi1
      have hr_full : HasSum (fun l : ℕ ↦
          (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
            (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff l * z ^ l)
          ((systemE γ lam j).evalSeries z -
            (aptekarevNumPoly γ n lam mVec j).eval z /
              (aptekarevDenPoly γ n lam mVec).eval z) := by
        refine (hasSum_nat_add_iff' (n + m + 1)).mp ?_
        rw [Finset.sum_eq_zero (fun l hl ↦ by
          rw [hHJ.coeff_sub_mul_inv_eq_zero j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)),
            zero_mul]), sub_zero]
        exact (hRem_sum j z hz).1.congr_fun fun l ↦ by rw [add_comm l _]
      rw [← sub_sub_cancel ((systemE γ lam j).evalSeries z)
        ((aptekarevNumPoly γ n lam mVec j).eval z / (aptekarevDenPoly γ n lam mVec).eval z)]
      refine (hf_has.sub hr_full).congr_fun fun l ↦ ?_
      have hc : ((PowerSeries.coeff l g_R : ℝ) : ℂ) =
          ((aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
            (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff l := by
        rw [← hg_map, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe]
      rw [hc, map_sub]; ring
    have hs_conv : s.ConvergesTo (fun x ↦ (trigMLNumPoly γ n lam mVec j).eval x /
        (trigMLDenPoly γ n lam mVec).eval x) := by
      rw [TrigSeries.convergesTo_iff]; intro x
      have hre := Complex.reCLM.hasSum (hg_hasSum (Complex.exp ((x : ℂ) * Complex.I)) (by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]))
      rw [Complex.reCLM_apply, ← trigML_ratio_eq_re_div hmi j x] at hre
      refine hre.congr_fun fun l ↦ ?_
      rw [TrigSeries.term_def]
      split_ifs with hl
      · subst hl; simp [s, Complex.reCLM_apply]
      · simp only [s, Complex.reCLM_apply, ← Complex.exp_nat_mul,
          show (l : ℂ) * ((x : ℂ) * Complex.I) = (((l : ℝ) * x : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          add_zero, Complex.exp_ofReal_mul_I_re]
    have hs_abs : Summable (fun l : ℕ ↦ |s.a l| + |s.b l|) := by
      have h1 := Complex.reCLM.summable
        (hg_hasSum 1 (by simp [Metric.mem_closedBall])).summable
      have h1' : Summable (fun l : ℕ ↦ PowerSeries.coeff l g_R) :=
        h1.congr fun l ↦ by simp [Complex.reCLM_apply]
      simpa [s] using h1'.abs
    exact ⟨s, hs_conv, hs_abs⟩
  · intro j
    let r_R : ℝ⟦X⟧ := systemEReal γ lam j -
      (aptekarevNumPolyReal γ n lam mVec j : ℝ⟦X⟧) *
        (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹
    refine ⟨fun l ↦ PowerSeries.coeff (n + m + 1 + l) r_R, fun _ ↦ 0, fun x ↦ ?_⟩
    have hz : Complex.exp ((x : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
    have hre := Complex.reCLM.hasSum (hRem_sum j _ hz).1
    have hval : ((systemE γ lam j).evalSeries (Complex.exp ((x : ℂ) * Complex.I)) -
        (aptekarevNumPoly γ n lam mVec j).eval (Complex.exp ((x : ℂ) * Complex.I)) /
          (aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I))).re =
        systemG γ lam j x -
          (trigMLNumPoly γ n lam mVec j).eval x / (trigMLDenPoly γ n lam mVec).eval x := by
      rw [Complex.sub_re, systemE_apply, ← trigMittagLefflerVal_eq_re, ← systemG_apply,
        ← trigML_ratio_eq_re_div hmi j x]
    rw [Complex.reCLM_apply, hval] at hre
    refine hre.congr_fun fun l ↦ ?_
    have hr_coeff : (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
        (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff (n + m + 1 + l) =
        ((PowerSeries.coeff (n + m + 1 + l) r_R : ℝ) : ℂ) := by
      dsimp [r_R]; rw [← map_real_aptekarev_rem, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe]
    rw [hr_coeff, Complex.reCLM_apply, ← Complex.exp_nat_mul, zero_mul, add_zero,
      show ((n + m + 1 + l : ℕ) : ℂ) * ((x : ℂ) * Complex.I) =
        (((n + m + 1 + l : ℕ) : ℝ) * x : ℝ) * Complex.I by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]

end Theorem8Part1

/-! ### Section 5: Eq. (32) Residual Expansion and Repair -/

section ResidualAndEq324

private lemma fourier_coeff_eq_zero_of_hasSum_zero {u : ℤ → ℂ}
    (hu_norm : Summable (fun l : ℤ ↦ ‖u l‖))
    (hsum : ∀ x : ℝ, HasSum (fun l : ℤ ↦ u l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I)) 0)
    (m : ℤ) : u m = 0 := by
  let F : ℤ → ℝ → ℂ := fun l x ↦
    u l * Complex.exp (((l - m : ℤ) : ℂ) * (x : ℂ) * Complex.I)
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hF_int : ∀ l : ℤ, Integrable (F l) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun l ↦
    ((by fun_prop : Continuous (F l)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hF_norm : ∀ l : ℤ,
      ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖F l x‖ = (2 * Real.pi) * ‖u l‖ := fun l ↦ by
    have hnorm : ∀ x : ℝ, ‖F l x‖ = ‖u l‖ := fun x ↦ by
      dsimp [F]
      rw [norm_mul, show ((l - m : ℤ) : ℂ) * (x : ℂ) * Complex.I =
          (((l - m : ℤ) : ℝ) * x : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simp_rw [hnorm, setIntegral_const, Real.volume_real_Ioc_of_le hpi, sub_zero, smul_eq_mul]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int
    (by simp_rw [hF_norm]; exact hu_norm.mul_left _)
  have hLHS : (∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' l : ℤ, F l x) = 0 := by
    have hzero : ∀ x : ℝ, (∑' l : ℤ, F l x) = 0 := fun x ↦ by
      have hm_eq : (fun l : ℤ ↦ F l x) = fun l : ℤ ↦
          Complex.exp (-(m : ℂ) * (x : ℂ) * Complex.I) *
            (u l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I)) := funext fun l ↦ by
        dsimp [F]; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hm_eq, (hsum x).summable.tsum_mul_left, (hsum x).tsum_eq, mul_zero]
    simp_rw [hzero, integral_zero]
  have hRHS : ∀ l : ℤ, ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), F l x =
      if l = m then u m * ((2 * Real.pi : ℝ) : ℂ) else 0 := fun l ↦ by
    rw [← intervalIntegral.integral_of_le hpi]; dsimp [F]; rw [intervalIntegral.integral_const_mul]
    split_ifs with hl
    · subst hl; simp [sub_self, intervalIntegral.integral_const, Complex.real_smul]
    · have hne : ((l - m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hl
      have hint := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi)
        (c := ((l - m : ℤ) : ℂ) * Complex.I) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hne)
          Complex.I_ne_zero)
      have h2pi : Complex.exp (((l - m : ℤ) : ℂ) * Complex.I * ↑(2 * Real.pi)) = 1 := by
        rw [show ((l - m : ℤ) : ℂ) * Complex.I * ↑(2 * Real.pi) =
            ((l - m : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      have hcon : (fun x : ℝ ↦ Complex.exp (((l - m : ℤ) : ℂ) * (x : ℂ) * Complex.I)) =
          (fun x : ℝ ↦ Complex.exp ((((l - m : ℤ) : ℂ) * Complex.I) * (x : ℂ))) := funext fun x ↦ by
        congr 1; ring
      rw [hcon, hint, h2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self,
        zero_div, mul_zero]
  rw [hLHS] at hswap; simp_rw [hRHS] at hswap
  rw [tsum_ite_eq m _] at hswap
  exact (mul_eq_zero.mp hswap).resolve_right (Complex.ofReal_ne_zero.mpr (by positivity))

private lemma summable_norm_fourierCoeff_of_abs (f : TrigSeries)
    (habs : Summable (fun l : ℕ ↦ |f.a l| + |f.b l|)) :
    Summable (fun l : ℤ ↦ ‖f.fourierCoeff l‖) := by
  let g : ℕ → ℝ := fun l ↦ if l = 0 then |f.a0| / 2 else |f.a l| + |f.b l|
  have hg : Summable g := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr habs).congr fun l ↦ by simp [g]
  have hpos : Summable (fun l : ℕ ↦ ‖f.fourierCoeff (l : ℤ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hg
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [g, Complex.norm_real, Real.norm_eq_abs]
    · rw [f.fourierCoeff_ofNat_pos hl, norm_div, Complex.norm_ofNat]
      simp only [g, hl.ne', ↓reduceIte]
      calc ‖(f.a l : ℂ) - Complex.I * (f.b l : ℂ)‖ / 2
          ≤ (‖(f.a l : ℂ)‖ + ‖Complex.I * (f.b l : ℂ)‖) / 2 := by gcongr; exact norm_sub_le _ _
        _ = (|f.a l| + |f.b l|) / 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |f.a l| + |f.b l| := by linarith [abs_nonneg (f.a l), abs_nonneg (f.b l)]
  have hneg : Summable (fun l : ℕ ↦ ‖f.fourierCoeff (-(l : ℤ))‖) :=
    hpos.congr fun l ↦ by rw [f.fourierCoeff_neg, RCLike.norm_conj]
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, by simpa using hneg⟩

private lemma summable_norm_trigMulCoeff (Q : ℂ[T;T⁻¹]) {c : ℤ → ℂ}
    (hc : Summable (fun l : ℤ ↦ ‖c l‖)) :
    Summable (fun l : ℤ ↦ ‖trigMulCoeff Q c l‖) := by
  have hs : Summable (fun l : ℤ ↦ ∑ p ∈ Q.coeff.support, ‖Q.coeff p‖ * ‖c (l - p)‖) :=
    summable_sum (s := Q.coeff.support) fun p _ ↦
      (Equiv.subRight p).summable_iff.mpr (hc.mul_left ‖Q.coeff p‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hs
  rw [trigMulCoeff_def]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ (norm_mul _ _).le)

/-- Leading cosine coefficient of `trigMLDenPoly` (Eqs. (31)–(32)):
for `1 ≤ m`, `(trigMLDenPoly ...).cosCoeff m = 2 * b_m * b_0` and
`(ofRealTrigPoly (trigMLDenPoly ...)).coeff (-m) = b_m * b_0`. -/
theorem trigMLDenPoly_cosCoeff_top (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (hm : 1 ≤ PowerSeries.multiIndexOrder mVec) :
    (trigMLDenPoly γ n lam mVec).cosCoeff
        ⟨PowerSeries.multiIndexOrder mVec, Nat.lt_succ_self _⟩ =
      2 * (aptekarevDenPolyReal γ n lam mVec).coeff (PowerSeries.multiIndexOrder mVec) *
        (aptekarevDenPolyReal γ n lam mVec).coeff 0 ∧
      (ofRealTrigPoly (trigMLDenPoly γ n lam mVec)).coeff
          (-(PowerSeries.multiIndexOrder mVec : ℤ)) =
        (((aptekarevDenPolyReal γ n lam mVec).coeff (PowerSeries.multiIndexOrder mVec) *
          (aptekarevDenPolyReal γ n lam mVec).coeff 0 : ℝ) : ℂ) := by
  set m := PowerSeries.multiIndexOrder mVec
  set Q := aptekarevDenPolyReal γ n lam mVec
  have hcos : (trigMLDenPoly γ n lam mVec).cosCoeff ⟨m, Nat.lt_succ_self m⟩ =
      2 * Q.coeff m * Q.coeff 0 := by
    rw [trigMLDenPoly_def]
    change (∑ l : Fin (m + 1), ∑ s : Fin (m + 1),
        if Int.natAbs ((l.1 : ℤ) - (s.1 : ℤ)) = m then Q.coeff l.1 * Q.coeff s.1 else 0) =
      2 * Q.coeff m * Q.coeff 0
    have h0m : (0 : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hinner0 : (∑ s : Fin (m + 1),
        if Int.natAbs (((0 : Fin (m + 1)).1 : ℤ) - (s.1 : ℤ)) = m then
          Q.coeff (0 : Fin (m + 1)).1 * Q.coeff s.1
        else 0) = Q.coeff 0 * Q.coeff m := by
      rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
      · simp
      · intro s _ hne
        have hs : s.1 ≠ m := fun h ↦ hne (Fin.ext h)
        have hsle : s.1 ≤ m := Nat.lt_succ_iff.mp s.2
        exact ite_eq_right_iff.mpr (by simp only [Fin.val_zero]; omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hinnerm : (∑ s : Fin (m + 1),
        if Int.natAbs (((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).1 : ℤ) - (s.1 : ℤ)) = m then
          Q.coeff (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).1 * Q.coeff s.1
        else 0) = Q.coeff m * Q.coeff 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro s _ hne
        have hs : s.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        have hsle : s.1 ≤ m := Nat.lt_succ_iff.mp s.2
        exact ite_eq_right_iff.mpr (by dsimp only; omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))),
      ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin (m + 1))) _
        (Finset.mem_erase.mpr
          ⟨h0m.symm, Finset.mem_univ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase ⟨m, Nat.lt_succ_self m⟩,
        ∑ s : Fin (m + 1),
          (if Int.natAbs ((l.1 : ℤ) - (s.1 : ℤ)) = m then Q.coeff l.1 * Q.coeff s.1 else 0) =
        0 := by
      refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hl
      have hl0 : l.1 ≠ 0 := fun h ↦ hl.2.1 (Fin.ext h)
      have hlm : l.1 ≠ m := fun h ↦ hl.1 (Fin.ext h)
      have hlle : l.1 ≤ m := Nat.lt_succ_iff.mp l.2
      have hsle : s.1 ≤ m := Nat.lt_succ_iff.mp s.2
      exact ite_eq_right_iff.mpr (by omega)
    rw [hinner0, hinnerm, hrest, add_zero]; ring
  refine ⟨hcos, ?_⟩
  rw [ofRealTrigPoly_def, coeff_laurentOfFun m _ (by dsimp [m]; simp [abs_neg]),
    realTrigPolyFourierCoeff_def]
  have hm0 : (-(PowerSeries.multiIndexOrder mVec : ℤ)) ≠ 0 := by omega
  have hnot : ¬ (0 < -(PowerSeries.multiIndexOrder mVec : ℤ)) := by omega
  have hna : (-(PowerSeries.multiIndexOrder mVec : ℤ)).natAbs ≤
      PowerSeries.multiIndexOrder mVec := by omega
  have hfin : (⟨(-(PowerSeries.multiIndexOrder mVec : ℤ)).natAbs, by omega⟩ :
      Fin (PowerSeries.multiIndexOrder mVec + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
    ext; dsimp [m]; omega
  have hsin : (trigMLDenPoly γ n lam mVec).sinCoeff ⟨m, Nat.lt_succ_self m⟩ = 0 := by
    rw [trigMLDenPoly_def]; rfl
  simp only [hm0, ↓reduceIte, hnot, hna, ↓reduceDIte, hfin, hsin]
  rw [hcos]; dsimp only [m]; push_cast; ring

/-- **Eq. (32) expansion and Fourier residual identity**:
`trigMulCoeff Q_trig (systemGSeries γ lam j).fourierCoeff l - P_trig.coeff l` equals
`trigMulCoeff Q_trig remTrig.fourierCoeff l`, vanishes for `|l| ≤ n`, and gives the convergent
cosine expansion of `Q̃^t_m(x) G_γ(x; λ_j) - P̃^t_j(x)` starting at frequency `n + 1`. -/
theorem trigML_residual_hasSum {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) (hn : ∀ i : Fin k, mVec i ≤ n)
    (hQ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (aptekarevDenPoly γ n lam mVec).eval z ≠ 0)
    (j : Fin k) :
    let Q_trig := ofRealTrigPoly (trigMLDenPoly γ n lam mVec)
    let P_trig := ofRealTrigPoly (trigMLNumPoly γ n lam mVec j)
    let r_R := systemEReal γ lam j -
      (aptekarevNumPolyReal γ n lam mVec j : ℝ⟦X⟧) * (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹
    let remTrig : TrigSeries :=
      ⟨2 * PowerSeries.coeff 0 r_R, fun l ↦ PowerSeries.coeff l r_R, fun _ ↦ 0⟩
    (∀ l : ℤ, trigMulCoeff Q_trig (systemGSeries γ lam j).fourierCoeff l - P_trig.coeff l =
        trigMulCoeff Q_trig remTrig.fourierCoeff l) ∧
      (∀ l : ℤ, |l| ≤ (n : ℤ) →
        trigMulCoeff Q_trig (systemGSeries γ lam j).fourierCoeff l - P_trig.coeff l = 0) ∧
      ∀ x : ℝ, HasSum (fun l : ℕ ↦
        2 * (trigMulCoeff Q_trig (systemGSeries γ lam j).fourierCoeff ((n + 1 + l : ℕ) : ℤ) -
          P_trig.coeff ((n + 1 + l : ℕ) : ℤ)).re * Real.cos (((n + 1 + l : ℕ) : ℝ) * x))
        ((trigMLDenPoly γ n lam mVec).eval x * systemG γ lam j x -
          (trigMLNumPoly γ n lam mVec j).eval x) := by
  intro Q_trig P_trig r_R remTrig
  set m := PowerSeries.multiIndexOrder mVec
  have hmi1 : ∀ i : Fin k, mVec i ≤ n + 1 := fun i ↦ (hn i).trans (Nat.le_succ n)
  have hrem_rad := PowerSeries.analytic_hermiteJacobi_remainder_hasSum (systemE γ lam) n mVec
    (isHermiteJacobiApprox_aptekarev hγ n lam mVec hmi1) zero_lt_one
    (fun i ↦ by
      rw [systemE_apply, mittagLefflerSeries_radius_top hγ, ENNReal.ofReal_one]
      exact ENNReal.one_lt_top) hQ
  have hr_map : PowerSeries.map Complex.ofRealHom r_R =
      systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
        (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹ :=
    map_real_aptekarev_rem γ n lam mVec j
  have hr_zero : ∀ l ≤ n + m, PowerSeries.coeff l r_R = 0 :=
    fun l hl ↦
      (isHermiteJacobiApprox_aptekarevReal hγ n lam mVec hmi1).coeff_sub_mul_inv_eq_zero j hl
  have hrem_conv : remTrig.ConvergesTo
      (fun x ↦ systemG γ lam j x -
        (trigMLNumPoly γ n lam mVec j).eval x / (trigMLDenPoly γ n lam mVec).eval x) := by
    rw [TrigSeries.convergesTo_iff]; intro x
    have hz : Complex.exp ((x : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
    have hs_full : HasSum (fun l : ℕ ↦
        (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
          (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff l *
          (Complex.exp ((x : ℂ) * Complex.I)) ^ l)
        ((systemE γ lam j).evalSeries (Complex.exp ((x : ℂ) * Complex.I)) -
          (aptekarevNumPoly γ n lam mVec j).eval (Complex.exp ((x : ℂ) * Complex.I)) /
            (aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I))) := by
      refine (hasSum_nat_add_iff' (n + m + 1)).mp ?_
      have hprefix : ∑ l ∈ Finset.range (n + m + 1),
          (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
            (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff l *
            (Complex.exp ((x : ℂ) * Complex.I)) ^ l = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hc0 : (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
            (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff l =
            ((PowerSeries.coeff l r_R : ℝ) : ℂ) := by
          rw [← hr_map, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe]
        rw [hc0, hr_zero l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)), Complex.ofReal_zero,
          zero_mul]
      rw [hprefix, sub_zero]
      exact (hrem_rad j _ hz).congr_fun fun l ↦ by rw [add_comm l _]
    have hre := Complex.reCLM.hasSum hs_full
    have hval : ((systemE γ lam j).evalSeries (Complex.exp ((x : ℂ) * Complex.I)) -
        (aptekarevNumPoly γ n lam mVec j).eval (Complex.exp ((x : ℂ) * Complex.I)) /
          (aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I))).re =
        systemG γ lam j x -
          (trigMLNumPoly γ n lam mVec j).eval x / (trigMLDenPoly γ n lam mVec).eval x := by
      rw [Complex.sub_re, systemE_apply, ← trigMittagLefflerVal_eq_re, ← systemG_apply,
        ← trigML_ratio_eq_re_div hn j x]
    rw [Complex.reCLM_apply, hval] at hre
    refine hre.congr_fun fun l ↦ ?_
    have hc : (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
        (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff l =
        ((PowerSeries.coeff l r_R : ℝ) : ℂ) := by
      rw [← hr_map, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe]
    rw [TrigSeries.term_def, hc, Complex.reCLM_apply, ← Complex.exp_nat_mul,
      show (l : ℂ) * ((x : ℂ) * Complex.I) = (((l : ℝ) * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.mul_re]
    simp only [remTrig, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      Complex.exp_ofReal_mul_I_re]
    split_ifs with hl
    · subst hl; simp
    · rfl
  have hrem_abs : Summable (fun l : ℕ ↦ |remTrig.a l| + |remTrig.b l|) := by
    have hz1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp [Metric.mem_closedBall]
    have h1 := Complex.reCLM.summable ((hrem_rad j 1 hz1).summable)
    have h1' : Summable (fun l : ℕ ↦ PowerSeries.coeff (n + m + 1 + l) r_R) :=
      h1.congr fun l ↦ by
        have hc : (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
            (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff (n + m + 1 + l) =
            ((PowerSeries.coeff (n + m + 1 + l) r_R : ℝ) : ℂ) := by
          rw [← hr_map, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe]
        rw [hc, one_pow, mul_one, Complex.reCLM_apply, Complex.ofReal_re]
    simpa [remTrig] using ((summable_nat_add_iff (n + m + 1)).mp
      (h1'.congr fun l ↦ by rw [add_comm])).abs
  have hprod_eq : ∀ x : ℝ, HasSum (fun l : ℤ ↦
      trigMulCoeff Q_trig remTrig.fourierCoeff l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I))
      (((trigMLDenPoly γ n lam mVec).eval x * systemG γ lam j x -
        (trigMLNumPoly γ n lam mVec j).eval x : ℝ) : ℂ) := fun x ↦ by
    have h3 := hasSum_trigMulCoeff_of_convergesTo Q_trig remTrig hrem_conv hrem_abs x
    have hQ_ne : (trigMLDenPoly γ n lam mVec).eval x ≠ 0 := (trigMLDenPoly_eval_pos_of_ne_zero
      (hQ _ (by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]))).ne'
    have hval : evalTrig Q_trig x * ((systemG γ lam j x -
        (trigMLNumPoly γ n lam mVec j).eval x / (trigMLDenPoly γ n lam mVec).eval x : ℝ) : ℂ) =
        (((trigMLDenPoly γ n lam mVec).eval x * systemG γ lam j x -
          (trigMLNumPoly γ n lam mVec j).eval x : ℝ) : ℂ) := by
      dsimp [Q_trig]; rw [evalTrig_ofRealTrigPoly]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hQ_ne]
    rwa [hval] at h3
  have hcoeff_eq : ∀ l : ℤ,
      trigMulCoeff Q_trig (systemGSeries γ lam j).fourierCoeff l - P_trig.coeff l =
        trigMulCoeff Q_trig remTrig.fourierCoeff l := fun l ↦ by
    rw [← sub_eq_zero]
    refine fourier_coeff_eq_zero_of_hasSum_zero
      (u := fun p ↦ trigMulCoeff Q_trig (systemGSeries γ lam j).fourierCoeff p - P_trig.coeff p -
        trigMulCoeff Q_trig remTrig.fourierCoeff p) ?_ ?_ l
    · have hs1 := summable_norm_trigMulCoeff Q_trig
        (summable_norm_fourierCoeff_of_abs _ (systemGSeries_abs_summable hγ lam j))
      have hs2 : Summable (fun p : ℤ ↦ ‖P_trig.coeff p‖) :=
        (hasSum_sum_of_ne_finset_zero (s := P_trig.coeff.support) fun p hp ↦ by
          rw [Finsupp.notMem_support_iff.mp hp, norm_zero]).summable
      have hs3 := summable_norm_trigMulCoeff Q_trig (summable_norm_fourierCoeff_of_abs _ hrem_abs)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) ((hs1.add hs2).add hs3)
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    · intro x
      have h1 := hasSum_trigMulCoeff_of_convergesTo Q_trig (systemGSeries γ lam j)
        (systemGSeries_convergesTo hγ lam j) (systemGSeries_abs_summable hγ lam j) x
      have h2 : HasSum (fun p : ℤ ↦ P_trig.coeff p * Complex.exp ((p : ℂ) * (x : ℂ) * Complex.I))
          (evalTrig P_trig x) := by
        rw [evalTrig_def]; exact hasSum_sum_of_ne_finset_zero fun p hp ↦ by
          rw [Finsupp.notMem_support_iff.mp hp, zero_mul]
      have hval : evalTrig Q_trig x * (systemG γ lam j x : ℂ) - evalTrig P_trig x -
          (((trigMLDenPoly γ n lam mVec).eval x * systemG γ lam j x -
            (trigMLNumPoly γ n lam mVec j).eval x : ℝ) : ℂ) = 0 := by
        dsimp [Q_trig, P_trig]; rw [evalTrig_ofRealTrigPoly, evalTrig_ofRealTrigPoly]
        push_cast; ring
      have hsub : HasSum (fun p : ℤ ↦
          (trigMulCoeff Q_trig (systemGSeries γ lam j).fourierCoeff p - P_trig.coeff p -
            trigMulCoeff Q_trig remTrig.fourierCoeff p) *
            Complex.exp ((p : ℂ) * (x : ℂ) * Complex.I))
          (evalTrig Q_trig x * (systemG γ lam j x : ℂ) - evalTrig P_trig x -
            (((trigMLDenPoly γ n lam mVec).eval x * systemG γ lam j x -
              (trigMLNumPoly γ n lam mVec j).eval x : ℝ) : ℂ)) :=
        ((h1.sub h2).sub (hprod_eq x)).congr_fun fun p ↦ by ring
      rwa [hval] at hsub
  have hvan : ∀ l : ℤ, |l| ≤ (n : ℤ) → trigMulCoeff Q_trig remTrig.fourierCoeff l = 0 := by
    intro l hl
    rw [trigMulCoeff_eq_sum_Icc (trigDegLE_ofRealTrigPoly (trigMLDenPoly γ n lam mVec))]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_Icc] at hp
    have hq : (l - p).natAbs ≤ n + m := by
      have := abs_le.mp hl; omega
    have hfc : remTrig.fourierCoeff (l - p) = 0 := by
      rw [TrigSeries.fourierCoeff_def]
      split_ifs with h0
      · simp [remTrig, hr_zero 0 (Nat.zero_le _)]
      · simp [remTrig, hr_zero _ (by omega : (l - p).toNat ≤ n + m)]
      · simp [remTrig, hr_zero _ hq]
    rw [hfc, mul_zero]
  refine ⟨hcoeff_eq, fun l hl ↦ (hcoeff_eq l).trans (hvan l hl), fun x ↦ ?_⟩
  let u : ℤ → ℂ := fun l ↦ trigMulCoeff Q_trig remTrig.fourierCoeff l
  have hu_even_real : ∀ l : ℤ, u (-l) = u l ∧ (u l).im = 0 := by
    have hQ_even : ∀ p : ℤ, Q_trig.coeff (-p) = Q_trig.coeff p ∧ (Q_trig.coeff p).im = 0 := by
      intro p
      have hsin0 : ∀ r : Fin (m + 1), (trigMLDenPoly γ n lam mVec).sinCoeff r = 0 := fun r ↦ by
        rw [trigMLDenPoly_def]; rfl
      have him : (Q_trig.coeff p).im = 0 := by
        by_cases hp : |p| ≤ (m : ℤ)
        · dsimp [Q_trig]
          rw [ofRealTrigPoly_def, coeff_laurentOfFun m _ hp, realTrigPolyFourierCoeff_def]
          split_ifs <;> simp [hsin0]
        · rw [(trigDegLE_iff _ _).mp (trigDegLE_ofRealTrigPoly _) p (not_le.mp hp)]; simp
      have hherm := (isHermitianCoeff_iff _).mp
        (isHermitianCoeff_ofRealTrigPoly (trigMLDenPoly γ n lam mVec)) p
      exact ⟨by rw [hherm]; exact Complex.ext rfl (by dsimp only [Q_trig] at *; simp [him]),
        him⟩
    have hr_even : ∀ q : ℤ,
        remTrig.fourierCoeff (-q) = remTrig.fourierCoeff q ∧ (remTrig.fourierCoeff q).im = 0 := by
      intro q
      have him : (remTrig.fourierCoeff q).im = 0 := by
        rw [TrigSeries.fourierCoeff_def]; split_ifs <;> simp [remTrig]
      exact ⟨by rw [remTrig.fourierCoeff_neg]; exact Complex.ext rfl (by simp [him]), him⟩
    intro l
    refine ⟨?_, ?_⟩
    · dsimp only [u]
      rw [trigMulCoeff_eq_sum_Icc (trigDegLE_ofRealTrigPoly (trigMLDenPoly γ n lam mVec)),
        trigMulCoeff_eq_sum_Icc (trigDegLE_ofRealTrigPoly (trigMLDenPoly γ n lam mVec))]
      refine Finset.sum_bij (fun p _ ↦ -p)
        (fun p hp ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hp; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun p hp ↦ ⟨-p, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hp; omega), neg_neg p⟩)
        (fun p _ ↦ ?_)
      rw [(hQ_even p).1, show -l - p = -(l - -p) by ring, (hr_even (l - -p)).1]
    · dsimp only [u]
      rw [trigMulCoeff_eq_sum_Icc (trigDegLE_ofRealTrigPoly (trigMLDenPoly γ n lam mVec)),
        Complex.im_sum]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [Complex.mul_im, (hQ_even p).2, (hr_even (l - p)).2, mul_zero, zero_mul, add_zero]
  let s : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hcompl : HasSum (fun l : ↥(sᶜ : Set ℤ) ↦
      u l.1 * Complex.exp ((l.1 : ℂ) * (x : ℂ) * Complex.I))
      (((trigMLDenPoly γ n lam mVec).eval x * systemG γ lam j x -
        (trigMLNumPoly γ n lam mVec j).eval x : ℝ) : ℂ) := by
    refine (Finset.hasSum_compl_iff
      (f := fun l : ℤ ↦ u l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I)) s).mpr ?_
    have hs0 : ∑ l ∈ s, u l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        dsimp only [u]; rw [hvan l (abs_le.mpr (Finset.mem_Icc.mp hl)), zero_mul]
    simpa [hs0] using hprod_eq x
  have hm1 : ∀ l : ℕ, ((n + 1 + l : ℕ) : ℤ) ∈ (sᶜ : Set ℤ) := fun l ↦ by
    simp only [Set.mem_compl_iff, Finset.mem_coe, s, Finset.mem_Icc]; omega
  have hm2 : ∀ l : ℕ, -((n + 1 + l : ℕ) : ℤ) ∈ (sᶜ : Set ℤ) := fun l ↦ by
    simp only [Set.mem_compl_iff, Finset.mem_coe, s, Finset.mem_Icc]; omega
  let e : (ℕ ⊕ ℕ) ≃ ↥(sᶜ : Set ℤ) :=
    { toFun := Sum.elim (fun l ↦ ⟨((n + 1 + l : ℕ) : ℤ), hm1 l⟩)
        (fun l ↦ ⟨-((n + 1 + l : ℕ) : ℤ), hm2 l⟩)
      invFun := fun l ↦
        if 0 ≤ l.1 then Sum.inl (l.1.toNat - (n + 1)) else Sum.inr (l.1.natAbs - (n + 1))
      left_inv := by
        rintro (l | l) <;> dsimp
        · split_ifs with hl
          · have h1 : (n : ℤ) + 1 + (l : ℤ) = ((n + 1 + l : ℕ) : ℤ) := by push_cast; ring
            rw [h1, Int.toNat_natCast, Nat.add_sub_cancel_left]
          · exfalso; omega
        · split_ifs with hl <;> [omega; exact congrArg Sum.inr (by omega)]
      right_inv := fun l ↦ by
        have hlc := l.2
        simp only [Set.mem_compl_iff, Finset.mem_coe, s, Finset.mem_Icc,
          not_and_or, not_le] at hlc
        dsimp; split_ifs with hl <;> ext <;> dsimp <;> omega }
  have helim := e.hasSum_iff.mpr hcompl
  have hu1 : Summable (fun l : ℕ ↦
      u (e (Sum.inl l)).1 * Complex.exp (((e (Sum.inl l)).1 : ℂ) * (x : ℂ) * Complex.I)) :=
    helim.summable.comp_injective Sum.inl_injective
  have hu2 : Summable (fun l : ℕ ↦
      u (e (Sum.inr l)).1 * Complex.exp (((e (Sum.inr l)).1 : ℂ) * (x : ℂ) * Complex.I)) :=
    helim.summable.comp_injective Sum.inr_injective
  have hpair : HasSum (fun l : ℕ ↦
      u ((n + 1 + l : ℕ) : ℤ) * Complex.exp (((n + 1 + l : ℕ) : ℂ) * (x : ℂ) * Complex.I) +
      u (-((n + 1 + l : ℕ) : ℤ)) * Complex.exp (-((n + 1 + l : ℕ) : ℂ) * (x : ℂ) * Complex.I))
      (((trigMLDenPoly γ n lam mVec).eval x * systemG γ lam j x -
        (trigMLNumPoly γ n lam mVec j).eval x : ℝ) : ℂ) := by
    have hsum_eq := (HasSum.sum hu1.hasSum hu2.hasSum).unique helim
    exact (hsum_eq ▸ (hu1.hasSum.add hu2.hasSum)).congr_fun fun l ↦ by
      simp [e, Int.cast_neg]
  refine (Complex.reCLM.hasSum hpair).congr_fun fun l ↦ ?_
  have hre_u : ((u ((n + 1 + l : ℕ) : ℤ)).re : ℂ) = u ((n + 1 + l : ℕ) : ℤ) :=
    Complex.ext rfl (hu_even_real _).2.symm
  rw [Complex.reCLM_apply, (hu_even_real ((n + 1 + l : ℕ) : ℤ)).1, ← hre_u,
    show ((n + 1 + l : ℕ) : ℂ) * (x : ℂ) * Complex.I =
      ((((n + 1 + l : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -((n + 1 + l : ℕ) : ℂ) * (x : ℂ) * Complex.I =
      -((((((n + 1 + l : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I)) by push_cast; ring,
    ← mul_add,
    show Complex.exp ((((n + 1 + l : ℕ) : ℝ) * x : ℝ) * Complex.I) +
        Complex.exp (-((((n + 1 + l : ℕ) : ℝ) * x : ℝ) * Complex.I)) =
        ((2 * Real.cos (((n + 1 + l : ℕ) : ℝ) * x) : ℝ) : ℂ) by
      rw [show -((((n + 1 + l : ℕ) : ℝ) * x : ℝ) * Complex.I) =
          ((-(((n + 1 + l : ℕ) : ℝ) * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring,
    ← Complex.ofReal_mul, Complex.ofReal_re, hcoeff_eq]; ring

/-- **Eq. (32) factor-of-2 repair**: for `1 ≤ m`, the exact `(n + 1)`-st cosine residual
coefficient is `α^j_{n+1} = b_m * b_0 * ã^j_{n+m+1}` (NOT `2 * b_m * b_0 * ã^j_{n+m+1}`). -/
theorem trigML_residual_coeff_succ {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) (hn : ∀ i : Fin k, mVec i ≤ n)
    (hm : 1 ≤ PowerSeries.multiIndexOrder mVec)
    (hQ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (aptekarevDenPoly γ n lam mVec).eval z ≠ 0)
    (j : Fin k) :
    2 * (trigMulCoeff (ofRealTrigPoly (trigMLDenPoly γ n lam mVec))
          (systemGSeries γ lam j).fourierCoeff ((n + 1 : ℕ) : ℤ) -
        (ofRealTrigPoly (trigMLNumPoly γ n lam mVec j)).coeff ((n + 1 : ℕ) : ℤ)).re =
      (aptekarevDenPolyReal γ n lam mVec).coeff (PowerSeries.multiIndexOrder mVec) *
        (aptekarevDenPolyReal γ n lam mVec).coeff 0 *
        PowerSeries.coeff (n + PowerSeries.multiIndexOrder mVec + 1)
          (systemEReal γ lam j -
            (aptekarevNumPolyReal γ n lam mVec j : ℝ⟦X⟧) *
              (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹) := by
  set m := PowerSeries.multiIndexOrder mVec
  set r_R : ℝ⟦X⟧ := systemEReal γ lam j -
    (aptekarevNumPolyReal γ n lam mVec j : ℝ⟦X⟧) * (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹
  have hres := trigML_residual_hasSum hγ n lam mVec hn hQ j
  rw [hres.1 ((n + 1 : ℕ) : ℤ), trigMulCoeff_eq_sum_Icc (trigDegLE_ofRealTrigPoly _)]
  have hmi1 : ∀ i : Fin k, mVec i ≤ n + 1 := fun i ↦ (hn i).trans (Nat.le_succ n)
  have hr0 : ∀ l ≤ n + m, PowerSeries.coeff l r_R = 0 :=
    fun l hl ↦
      (isHermiteJacobiApprox_aptekarevReal hγ n lam mVec hmi1).coeff_sub_mul_inv_eq_zero j hl
  rw [Finset.sum_eq_single (-(m : ℤ))]
  · rw [(trigMLDenPoly_cosCoeff_top γ n lam mVec hm).2,
      show ((n + 1 : ℕ) : ℤ) - -(m : ℤ) = ((n + m + 1 : ℕ) : ℤ) by push_cast; ring,
      TrigSeries.fourierCoeff_ofNat_pos _ (by omega)]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero]
    have hre : (((aptekarevDenPolyReal γ n lam mVec).coeff m *
        (aptekarevDenPolyReal γ n lam mVec).coeff 0 : ℝ) : ℂ) *
        (((PowerSeries.coeff (n + m + 1) r_R : ℝ) : ℂ) / 2) =
        (((aptekarevDenPolyReal γ n lam mVec).coeff m *
          (aptekarevDenPolyReal γ n lam mVec).coeff 0 *
          PowerSeries.coeff (n + m + 1) r_R / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.ofReal_re]
    dsimp only [m, r_R]
    ring
  · intro p hp hne
    rw [Finset.mem_Icc] at hp
    have hle : (((n + 1 : ℕ) : ℤ) - p).natAbs ≤ n + m := by omega
    have hfc : (⟨2 * PowerSeries.coeff 0 r_R, fun l ↦ PowerSeries.coeff l r_R,
          fun _ ↦ 0⟩ : TrigSeries).fourierCoeff (((n + 1 : ℕ) : ℤ) - p) = 0 := by
      rw [TrigSeries.fourierCoeff_def]
      split_ifs with h0
      · dsimp only; rw [hr0 0 (Nat.zero_le _)]; simp
      · dsimp only; rw [hr0 _ (by omega)]; simp
      · dsimp only; rw [hr0 _ hle]; simp
    rw [hfc, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot

/-- Explicit nonvanishing witness for Eq. (32): when `k ≥ 1`, `mVec ≠ 0`, and
`0 < λ_0 < ... < λ_{k-1}`, the `(n + 1)`-st cosine residual coefficient at `j = 0` is nonzero and
differs from `2 * b_m * b_0 * ã^0_{n+m+1}`. -/
theorem trigML_residual_coeff_succ_ne_two_mul {γ : ℝ} (hγ : NonNegIntFree γ) {n : ℕ}
    (hnγ : 0 < (n : ℝ) + γ) {k : ℕ} (hk : 0 < k) {lam : Fin k → ℝ}
    (hlam_pos : ∀ p, 0 < lam p) (hlam_mono : StrictMono lam) {mVec : Fin k → ℕ}
    (hm0 : mVec ≠ 0) (hn : ∀ i : Fin k, mVec i ≤ n)
    (hQ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (aptekarevDenPoly γ n lam mVec).eval z ≠ 0) :
    let j0 : Fin k := ⟨0, hk⟩
    let m := PowerSeries.multiIndexOrder mVec
    let Q_trig := ofRealTrigPoly (trigMLDenPoly γ n lam mVec)
    let P_trig := ofRealTrigPoly (trigMLNumPoly γ n lam mVec j0)
    let bm := (aptekarevDenPolyReal γ n lam mVec).coeff m
    let b0 := (aptekarevDenPolyReal γ n lam mVec).coeff 0
    let aRem := PowerSeries.coeff (n + m + 1)
      (systemEReal γ lam j0 -
        (aptekarevNumPolyReal γ n lam mVec j0 : ℝ⟦X⟧) *
          (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹)
    2 * (trigMulCoeff Q_trig (systemGSeries γ lam j0).fourierCoeff ((n + 1 : ℕ) : ℤ) -
        P_trig.coeff ((n + 1 : ℕ) : ℤ)).re ≠ 0 ∧
      2 * (trigMulCoeff Q_trig (systemGSeries γ lam j0).fourierCoeff ((n + 1 : ℕ) : ℤ) -
        P_trig.coeff ((n + 1 : ℕ) : ℤ)).re ≠ 2 * bm * b0 * aRem := by
  intro j0 m Q_trig P_trig bm b0 aRem
  have hm : 1 ≤ m := by
    by_contra hm0'
    apply hm0; ext i
    exact Nat.eq_zero_of_le_zero ((PowerSeries.le_multiIndexOrder mVec i).trans_eq (by omega))
  have hbm : bm ≠ 0 := by
    have hdeg := natDegree_aptekarevDenPolyReal hγ n (fun p ↦ (hlam_pos p).ne') mVec
    have hne : aptekarevDenPolyReal γ n lam mVec ≠ 0 := fun h0 ↦ by
      have h1 := eval_zero_aptekarevDenPolyReal γ n lam mVec; rw [h0, Polynomial.eval_zero] at h1
      exact zero_ne_one h1
    dsimp [bm, m]; rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hne
  have hb0 : b0 = 1 := by
    dsimp [b0]; rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_aptekarevDenPolyReal]
  have haRem : aRem ≠ 0 := coeff_aptekarev_remainder_succ_ne_zero_of_min hγ hnγ lam mVec
    (fun i ↦ (hn i).trans (Nat.le_succ n)) (hlam_pos j0)
    (fun p ↦ hlam_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le p.1)))
  have heq : 2 * (trigMulCoeff Q_trig (systemGSeries γ lam j0).fourierCoeff ((n + 1 : ℕ) : ℤ) -
      P_trig.coeff ((n + 1 : ℕ) : ℤ)).re = bm * b0 * aRem :=
    trigML_residual_coeff_succ hγ n lam mVec hn hm hQ j0
  have hne0 : 2 * (trigMulCoeff Q_trig (systemGSeries γ lam j0).fourierCoeff ((n + 1 : ℕ) : ℤ) -
      P_trig.coeff ((n + 1 : ℕ) : ℤ)).re ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hbm (by rw [hb0]; exact one_ne_zero)) haRem
  refine ⟨hne0, fun h2 ↦ hne0 ?_⟩
  rw [heq] at h2 ⊢; linarith

/-- `(trigMLNumPoly, trigMLDenPoly)` is NOT a trigonometric Hermite–Padé solution to Problem `A^t`
for `systemGSeries γ lam` when `mVec ≠ 0` and `0 < λ_0 < ... < λ_{k-1}`. -/
theorem trigML_not_isTrigHermitePadeApprox {γ : ℝ} (hγ : NonNegIntFree γ) {n : ℕ}
    (hnγ : 0 < (n : ℝ) + γ) {k : ℕ} {lam : Fin k → ℝ} (hlam_pos : ∀ p, 0 < lam p)
    (hlam_mono : StrictMono lam) {mVec : Fin k → ℕ} (hm0 : mVec ≠ 0)
    (hn : ∀ i : Fin k, mVec i ≤ n)
    (hQ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (aptekarevDenPoly γ n lam mVec).eval z ≠ 0) :
    ¬ IsTrigHermitePadeApprox (fun j ↦ (systemGSeries γ lam j).fourierCoeff) n mVec
        (fun j ↦ ofRealTrigPoly (trigMLNumPoly γ n lam mVec j))
        (ofRealTrigPoly (trigMLDenPoly γ n lam mVec)) := by
  intro hHP
  have hk : 0 < k := by
    by_contra h
    exact hm0 (funext fun i ↦ absurd i.isLt (by omega))
  have hm : 1 ≤ PowerSeries.multiIndexOrder mVec := by
    by_contra hm0'
    apply hm0; ext i
    exact Nat.eq_zero_of_le_zero ((PowerSeries.le_multiIndexOrder mVec i).trans_eq (by omega))
  have hle : |((n + 1 : ℕ) : ℤ)| ≤ (n + PowerSeries.multiIndexOrder mVec : ℤ) := by
    rw [abs_of_nonneg (by positivity)]; omega
  have hzero := (isTrigHermitePadeApprox_iff _ _ _ _ _).mp hHP |>.2.2.2 ⟨0, hk⟩ ((n + 1 : ℕ) : ℤ)
    hle
  have hne := (trigML_residual_coeff_succ_ne_two_mul hγ hnγ hk hlam_pos hlam_mono hm0 hn hQ).1
  apply hne; rw [hzero]; simp

end ResidualAndEq324

end Papers.arxiv_2507_15672
