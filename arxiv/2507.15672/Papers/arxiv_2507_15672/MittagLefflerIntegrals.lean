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

public import PaperLib.NumericalAnalysis.Approximation.HermitePadeAnalytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2507_15672.MittagLefflerUniqueness

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.RingTheory.PowerSeries.Entire.Eval

/-!
# Integral Representations and Closed-Unit-Disc Convergence for `E_{k,γ}`

Formalization of Section 1.3 (Eqs. (8), (9), and (11)) of Starovoitov–Kruglikov–Osnach
(`arXiv:2507.15672`), proved under standard Lean axioms.

## Main declarations

* `coeff_aptekarev_remainder_succ_real`, `coeff_aptekarev_remainder_succ`: explicit leading
  remainder coefficient at degree $n + m + 1$.
* `integral_zero_lam_aptekarevWeight`, `coeff_aptekarev_remainder_succ_eq_integral`,
  `coeff_aptekarev_remainder_succ_ne_zero_of_min`: integral formula and non-vanishing of the
  leading remainder coefficient at the minimal positive $\lambda_{j_0}$.
* `aptekarevDenPoly_eq_laplace_integral`: Laplace integral representation of $Q_m$ (Eq. (8)).
* `aptekarev_remainder_eq_integral`: integral representation of the Hermite–Padé remainder
  $R^j_{n,\vec{m}}(z)$ on $\mathbb{C}$ (Eq. (9)).
* `exists_aptekarevDenPoly_ne_zero_closedBall`, `aptekarev_closedBall_hasSum_remainder`: for all
  sufficiently large $n$, $Q_m(z)$ has no zeros in `Metric.closedBall 0 1` and the Hermite–Jacobi
  remainder converges on `Metric.closedBall 0 1` as a power series from degree $n + m + 1$
  (Eq. (11)).
-/

public section

open Filter MeasureTheory Polynomial PowerSeries Set
open scoped BigOperators ENNReal Interval NNReal Topology

namespace Papers.arxiv_2507_15672

/-! ### Section 4: Remainder Coefficient, Integral Representations, and Non-vanishing -/

section RemainderAndIntegrals

theorem coeff_aptekarev_remainder_succ_real {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) (hn : ∀ i : Fin k, mVec i ≤ n + 1) (j : Fin k) :
    (systemEReal γ lam j - (aptekarevNumPolyReal γ n lam mVec j : ℝ⟦X⟧) *
        (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹).coeff
        (n + PowerSeries.multiIndexOrder mVec + 1) =
      ((lam j) ^ (n + 1) / (ascPochhammer ℝ (n + PowerSeries.multiIndexOrder mVec)).eval γ) *
        ∑ s ∈ Finset.range (PowerSeries.multiIndexOrder mVec + 1),
          (lamPoly lam mVec).coeff s * (lam j) ^ s / ((n : ℝ) + (s : ℝ) + γ) := by
  set m := PowerSeries.multiIndexOrder mVec
  set Q := aptekarevDenPolyReal γ n lam mVec; set P := aptekarevNumPolyReal γ n lam mVec
  have hQ0 : PowerSeries.constantCoeff (Q : ℝ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_aptekarevDenPolyReal]
  have hinv_cancel : (Q : ℝ⟦X⟧)⁻¹ * (Q : ℝ⟦X⟧) = 1 :=
    PowerSeries.inv_mul_cancel (Q : ℝ⟦X⟧) (by rw [hQ0]; exact one_ne_zero)
  have hfac : systemEReal γ lam j - (P j : ℝ⟦X⟧) * (Q : ℝ⟦X⟧)⁻¹ =
      (Q : ℝ⟦X⟧)⁻¹ * ((Q : ℝ⟦X⟧) * systemEReal γ lam j - (P j : ℝ⟦X⟧)) := by
    rw [mul_sub, ← mul_assoc, hinv_cancel, one_mul, mul_comm (Q : ℝ⟦X⟧)⁻¹]
  have hvan : ∀ l ≤ n + m, ((Q : ℝ⟦X⟧) * systemEReal γ lam j - (P j : ℝ⟦X⟧)).coeff l = 0 :=
    ((PowerSeries.isHermiteJacobiApprox_iff_field _ _ _ _ _).mp
      (isHermiteJacobiApprox_aptekarevReal hγ n lam mVec hn)).2.2.2 j
  rw [hfac, PowerSeries.coeff_mul, Finset.sum_eq_single (0, n + m + 1)]
  · have hc0 : ((Q : ℝ⟦X⟧)⁻¹).coeff 0 = 1 := by
      have h1 := congrArg PowerSeries.constantCoeff hinv_cancel
      rwa [map_mul, map_one, hQ0, mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    have hPj0 : (P j).coeff (n + m + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt <| by
      have hnp := natDegree_aptekarevNumPolyReal_le γ n lam mVec j
      have hmj := PowerSeries.le_multiIndexOrder mVec j
      rw [PowerSeries.hermiteNumDeg_def] at hnp; dsimp [P, m] at hnp ⊢; omega
    rw [hc0, one_mul, map_sub, Polynomial.coeff_coe, hPj0, sub_zero,
      coeff_mul_systemEReal_of_le hγ n lam mVec j (by omega), show n + m + 1 - m = n + 1 by omega]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show n + 1 + s = (n + s) + 1 by omega, ascPochhammer_succ_eval,
      div_mul_cancel_left₀ (ascPochhammer_eval_ne_zero_real hγ _),
      show γ + ((n + s : ℕ) : ℝ) = (n : ℝ) + (s : ℝ) + γ by push_cast; ring, mul_div_assoc]; ring
  · intro x hx hne; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    exact (hvan x.2 (by by_contra; exact hne (Prod.ext (by omega) (by omega)))).symm ▸ by
      rw [mul_zero]
  · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)) hnot

theorem coeff_aptekarev_remainder_succ {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) (hn : ∀ i : Fin k, mVec i ≤ n + 1) (j : Fin k) :
    (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
        (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff
        (n + PowerSeries.multiIndexOrder mVec + 1) =
      (((lam j) ^ (n + 1) / (ascPochhammer ℝ (n + PowerSeries.multiIndexOrder mVec)).eval γ *
        ∑ s ∈ Finset.range (PowerSeries.multiIndexOrder mVec + 1),
          (lamPoly lam mVec).coeff s * (lam j) ^ s / ((n : ℝ) + (s : ℝ) + γ) : ℝ) : ℂ) := by
  have hQ0 : PowerSeries.constantCoeff (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_aptekarevDenPolyReal]; exact one_ne_zero
  have hinv_map :
      (PowerSeries.map Complex.ofRealHom (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧))⁻¹ =
        PowerSeries.map Complex.ofRealHom ((aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹) :=
    (PowerSeries.inv_eq_iff_mul_eq_one (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact Complex.ofRealHom.injective.ne hQ0)).mpr
      (by rw [← map_mul, PowerSeries.inv_mul_cancel _ hQ0, map_one])
  rw [aptekarevDenPoly_def, aptekarevNumPoly_def, coe_poly_map_ofReal, coe_poly_map_ofReal,
    hinv_map, ← map_systemEReal, ← map_mul, ← map_sub, PowerSeries.coeff_map,
    Complex.ofRealHom_eq_coe, coeff_aptekarev_remainder_succ_real hγ n lam mVec hn j]

private lemma eqOn_Ioc_aptekarevWeight {γ : ℝ} (n : ℕ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) (L : ℝ) :
    EqOn (aptekarevWeight γ n lam mVec)
      (fun x ↦ ∑ s ∈ Finset.range (PowerSeries.multiIndexOrder mVec + 1),
        (lamPoly lam mVec).coeff s * x ^ ((n : ℝ) + (s : ℝ) + γ - 1)) (Set.Ioc 0 L) := by
  set m := PowerSeries.multiIndexOrder mVec
  have hsum_poly := Polynomial.as_sum_range_C_mul_X_pow' (lamPoly lam mVec)
    ((natDegree_lamPoly lam mVec).trans_lt (Nat.lt_succ_self m))
  intro x hx; rw [aptekarevWeight_def]; conv_lhs => rw [hsum_poly, Polynomial.eval_finsetSum]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Real.rpow_natCast x s, ← mul_assoc, mul_comm (x ^ ((n : ℝ) + γ - 1)), mul_assoc,
    ← Real.rpow_add hx.1]; congr 2; ring

private lemma intervalIntegrable_aptekarevWeight {γ : ℝ} {n : ℕ} (hnγ : 0 < (n : ℝ) + γ)
    {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) {L : ℝ} (hL : 0 ≤ L) :
    IntervalIntegrable (aptekarevWeight γ n lam mVec) volume 0 L := by
  set m := PowerSeries.multiIndexOrder mVec
  have hsum_int : IntervalIntegrable (fun x : ℝ ↦ ∑ s ∈ Finset.range (m + 1),
      (lamPoly lam mVec).coeff s * x ^ ((n : ℝ) + (s : ℝ) + γ - 1)) volume 0 L := by
    rw [show (fun x : ℝ ↦ ∑ s ∈ Finset.range (m + 1), (lamPoly lam mVec).coeff s *
        x ^ ((n : ℝ) + (s : ℝ) + γ - 1)) = ∑ s ∈ Finset.range (m + 1), fun x : ℝ ↦
        (lamPoly lam mVec).coeff s * x ^ ((n : ℝ) + (s : ℝ) + γ - 1) from by ext x; simp]
    exact IntervalIntegrable.sum (Finset.range (m + 1)) fun s _ ↦
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith [Nat.cast_nonneg (α := ℝ) s])).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL] at hsum_int ⊢
  exact hsum_int.congr_fun (eqOn_Ioc_aptekarevWeight n lam mVec L).symm measurableSet_Ioc

theorem integral_zero_lam_aptekarevWeight {γ : ℝ} {n : ℕ} (hnγ : 0 < (n : ℝ) + γ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) {L : ℝ} (hL : 0 < L) :
    ∫ x in (0 : ℝ)..L, aptekarevWeight γ n lam mVec x =
      L ^ ((n : ℝ) + γ) * ∑ s ∈ Finset.range (PowerSeries.multiIndexOrder mVec + 1),
        (lamPoly lam mVec).coeff s * L ^ s / ((n : ℝ) + (s : ℝ) + γ) := by
  set m := PowerSeries.multiIndexOrder mVec
  have hint_term : ∀ s ∈ Finset.range (m + 1), IntervalIntegrable (fun x : ℝ ↦
      (lamPoly lam mVec).coeff s * x ^ ((n : ℝ) + (s : ℝ) + γ - 1)) volume 0 L := fun s _ ↦
    (intervalIntegral.intervalIntegrable_rpow'
      (by linarith [Nat.cast_nonneg (α := ℝ) s])).const_mul _
  have hcongr : ∫ x in (0 : ℝ)..L, aptekarevWeight γ n lam mVec x =
      ∫ x in (0 : ℝ)..L, ∑ s ∈ Finset.range (m + 1),
        (lamPoly lam mVec).coeff s * x ^ ((n : ℝ) + (s : ℝ) + γ - 1) := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
    exact setIntegral_congr_fun measurableSet_Ioc (eqOn_Ioc_aptekarevWeight n lam mVec L)
  rw [hcongr, intervalIntegral.integral_finsetSum hint_term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) s])),
    show (n : ℝ) + (s : ℝ) + γ - 1 + 1 = (n : ℝ) + (s : ℝ) + γ by ring,
    Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) s]), sub_zero,
    show L ^ ((n : ℝ) + (s : ℝ) + γ) = L ^ ((n : ℝ) + γ) * L ^ s from by
      rw [← Real.rpow_natCast L s, ← Real.rpow_add hL]; congr 1; ring]; ring

theorem coeff_aptekarev_remainder_succ_eq_integral {γ : ℝ} (hγ : NonNegIntFree γ) {n : ℕ}
    (hnγ : 0 < (n : ℝ) + γ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ)
    (hn : ∀ i : Fin k, mVec i ≤ n + 1) (j : Fin k) (hj : 0 < lam j) :
    (systemEReal γ lam j - (aptekarevNumPolyReal γ n lam mVec j : ℝ⟦X⟧) *
        (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹).coeff
        (n + PowerSeries.multiIndexOrder mVec + 1) =
      (1 / ((lam j) ^ (γ - 1) *
        (ascPochhammer ℝ (n + PowerSeries.multiIndexOrder mVec)).eval γ)) *
        ∫ x in (0 : ℝ)..(lam j), aptekarevWeight γ n lam mVec x := by
  rw [coeff_aptekarev_remainder_succ_real hγ n lam mVec hn j,
    integral_zero_lam_aptekarevWeight hnγ lam mVec hj]
  have hpow : (lam j) ^ ((n : ℝ) + γ) / (lam j) ^ (γ - 1) = (lam j) ^ (n + 1) := by
    rw [← Real.rpow_sub hj, show (n : ℝ) + γ - (γ - 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [← hpow]
  field_simp [(Real.rpow_pos_of_pos hj _).ne', ascPochhammer_eval_ne_zero_real hγ _]

theorem coeff_aptekarev_remainder_succ_ne_zero_of_min {γ : ℝ} (hγ : NonNegIntFree γ) {n : ℕ}
    (hnγ : 0 < (n : ℝ) + γ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ)
    (hn : ∀ i : Fin k, mVec i ≤ n + 1) {j₀ : Fin k} (hj₀ : 0 < lam j₀)
    (hmin : ∀ p : Fin k, lam j₀ ≤ lam p) :
    (systemEReal γ lam j₀ - (aptekarevNumPolyReal γ n lam mVec j₀ : ℝ⟦X⟧) *
        (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹).coeff
        (n + PowerSeries.multiIndexOrder mVec + 1) ≠ 0 := by
  rw [coeff_aptekarev_remainder_succ_eq_integral hγ hnγ lam mVec hn j₀ hj₀]
  refine mul_ne_zero (div_ne_zero one_ne_zero
    (mul_ne_zero (Real.rpow_pos_of_pos hj₀ _).ne' (ascPochhammer_eval_ne_zero_real hγ _))) ?_
  set m := PowerSeries.multiIndexOrder mVec; let L := lam j₀
  let f : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ m * aptekarevWeight γ n lam mVec x
  have hf_val : ∀ x : ℝ, f x =
      x ^ ((n : ℝ) + γ - 1) * ∏ p : Fin k, (lam p - x) ^ (mVec p) := fun x ↦ by
    dsimp [f]; rw [aptekarevWeight_def, lamPoly_def, Polynomial.eval_prod,
      show (-1 : ℝ) ^ m = ∏ p : Fin k, (-1 : ℝ) ^ (mVec p) by
        dsimp [m]; rw [PowerSeries.multiIndexOrder_def, Finset.prod_pow_eq_pow_sum],
      ← mul_assoc, mul_comm (∏ p : Fin k, (-1 : ℝ) ^ mVec p), mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      ← mul_pow]; ring_nf
  have hint_f : IntervalIntegrable f volume 0 L :=
    (intervalIntegrable_aptekarevWeight hnγ lam mVec hj₀.le).const_mul _
  have hsub_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ L → IntervalIntegrable f volume a b :=
    fun a b ha hab hb ↦ hint_f.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hj₀.le]; exact Set.Icc_subset_Icc ha hb)
  have hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 ≤ f x := fun x hx ↦ by
    rw [hf_val]; exact mul_nonneg (Real.rpow_nonneg hx.1 _)
      (Finset.prod_nonneg fun p _ ↦ pow_nonneg (sub_nonneg.mpr (hx.2.trans (hmin p))) _)
  have hcont : ContinuousOn f (Set.Icc (L / 3) (2 * L / 3)) :=
    (continuousOn_of_forall_continuousAt fun x hx ↦
      (Real.continuousAt_rpow_const x _ (Or.inl (by linarith [hx.1]))).mul
        (by fun_prop : Continuous fun y : ℝ ↦ ∏ p : Fin k, (lam p - y) ^ mVec p).continuousAt
      ).congr fun x _ ↦ hf_val x
  have hpos_mid : 0 < ∫ x in (L / 3)..(2 * L / 3), f x := by
    refine intervalIntegral.integral_pos (by linarith) hcont
      (fun x hx ↦ hf_nonneg x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      ⟨L / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hf_val]; exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Finset.prod_pos fun p _ ↦ pow_pos (by linarith [hmin p]) _)
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..(L / 3), f x := intervalIntegral.integral_nonneg (by linarith)
    fun x hx ↦ hf_nonneg x ⟨hx.1, by linarith [hx.2]⟩
  have h3 : 0 ≤ ∫ x in (2 * L / 3)..L, f x := intervalIntegral.integral_nonneg (by linarith)
    fun x hx ↦ hf_nonneg x ⟨by linarith [hx.1], hx.2⟩
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hsub_int 0 (L / 3) le_rfl (by linarith) (by linarith))
    (hsub_int (L / 3) (2 * L / 3) (by linarith) (by linarith) (by linarith))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hsub_int 0 (2 * L / 3) le_rfl (by linarith) (by linarith))
    (hsub_int (2 * L / 3) L (by linarith) (by linarith) le_rfl)
  intro hw0
  have h0 : ∫ x in (0 : ℝ)..L, f x = 0 := by
    change ∫ x in (0 : ℝ)..L, (-1 : ℝ) ^ m * aptekarevWeight γ n lam mVec x = 0
    rw [intervalIntegral.integral_const_mul, hw0, mul_zero]
  linarith

private lemma aesm_rpow_cexp (b : ℝ) (w : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ ((t ^ b : ℝ) : ℂ) * Complex.exp (-(w * (t : ℂ))))
      (volume.restrict (Set.Ioi 0)) :=
  ContinuousOn.aestronglyMeasurable
    ((continuousOn_of_forall_continuousAt fun t ht ↦ Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const t b (Or.inl (ne_of_gt ht)))).mul (by fun_prop))
    measurableSet_Ioi

private lemma integrableOn_rpow_mul_cexp_neg_mul {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ ((t ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(z * (t : ℂ))))
      (Set.Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hz).mono' (aesm_rpow_cexp (a - 1) z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  simp [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Complex.norm_exp]

private lemma integral_Ioi_rpow_mul_cexp_neg_mul {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((t ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(z * (t : ℂ))) =
      z ^ (-(a : ℂ)) * Complex.Gamma (a : ℂ) := by
  let F : ℂ → ℂ := fun w ↦
    ∫ t in Set.Ioi (0 : ℝ), ((t ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(w * (t : ℂ)))
  let G : ℂ → ℂ := fun w ↦ w ^ (-(a : ℂ)) * Complex.Gamma (a : ℂ)
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := fun x hx y hy c d hc hd hcd ↦ by
    change 0 < (c • x + d • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le hc with rfl | hc'
    · rw [zero_add] at hcd; rw [hcd, zero_mul, zero_add, one_mul]; exact hy
    · linarith [mul_pos hc' hx, mul_nonneg hd hy.le]
  have hF_an : AnalyticOnNhd ℂ F U := DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ by
    let ε : ℝ := z₀.re / 2; have hε : 0 < ε := half_pos hz₀
    let F' : ℂ → ℝ → ℂ := fun w t ↦ -(((t ^ a : ℝ) : ℂ) * Complex.exp (-(w * (t : ℂ))))
    have h_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable
        (fun t ↦ ((t ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(w * (t : ℂ))))
        (volume.restrict (Set.Ioi 0)) :=
      Filter.Eventually.of_forall fun w ↦ aesm_rpow_cexp (a - 1) w
    have h_bound_int : Integrable (fun t : ℝ ↦ t ^ a * Real.exp (-(ε * t)))
        (volume.restrict (Set.Ioi 0)) := by
      simpa only [IntegrableOn, add_sub_cancel_right] using
        TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := a + 1) (by linarith) hε
    have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ w ∈ Metric.ball z₀ ε,
        ‖F' w t‖ ≤ t ^ a * Real.exp (-(ε * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
      have hw_re : ε ≤ w.re := by
        have h1 : |w.re - z₀.re| ≤ ‖w - z₀‖ :=
          Complex.sub_re w z₀ ▸ Complex.abs_re_le_norm (w - z₀)
        have h2 : ‖w - z₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        dsimp only [ε] at *; linarith [(abs_le.mp (h1.trans h2.le)).1]
      dsimp [F']; rw [norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Complex.norm_exp, Complex.neg_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right hw_re ht.le))) (Real.rpow_nonneg ht.le _)
    have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ w ∈ Metric.ball z₀ ε,
        HasDerivAt (fun x ↦ ((t ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(x * (t : ℂ))))
          (F' w t) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w _
      refine (((hasDerivAt_id w).mul_const (t : ℂ)).fun_neg.cexp.const_mul
        ((t ^ (a - 1) : ℝ) : ℂ)).congr_deriv ?_
      have hpow : (t ^ (a - 1) : ℝ) * t = t ^ a := by
        conv_rhs => rw [show a = (a - 1) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
      dsimp [F']; rw [← hpow]; push_cast; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hε) h_meas
      (integrableOn_rpow_mul_cexp_neg_mul ha hz₀) (aesm_rpow_cexp a z₀).neg h_bound h_bound_int
      h_diff).2.differentiableAt.differentiableWithinAt) hU_open
  have hG_an : AnalyticOnNhd ℂ G U := DifferentiableOn.analyticOnNhd (fun w hw ↦
    (differentiableWithinAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).mul_const _)
    hU_open
  have hreal : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := fun r hr ↦ by
    dsimp [F, G]
    have hcast : (∫ t in Set.Ioi (0 : ℝ), ((t ^ (a - 1) : ℝ) : ℂ) *
        Complex.exp (-((r : ℂ) * (t : ℂ)))) =
        Complex.ofRealCLM (∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(r * t))) := by
      rw [← Complex.ofRealCLM.integral_comp_comm
        (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [Complex.ofRealCLM_apply]
    rw [hcast, Complex.ofRealCLM_apply, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr,
      Complex.ofReal_mul, show ((1 / r) ^ a : ℝ) = r ^ (-a) by
        rw [one_div, Real.inv_rpow hr.le, Real.rpow_neg hr.le],
      Complex.ofReal_cpow hr.le, Complex.Gamma_ofReal]; simp
  have hclosure : (1 : ℂ) ∈ closure ({w : ℂ | F w = G w} \ {(1 : ℂ)}) := by
    rw [Metric.mem_closure_iff]; intro δ hδ; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    let r : ℝ := 1 + 1 / ((m : ℝ) + 1)
    refine ⟨(r : ℂ), ⟨hreal r (by positivity), fun heq ↦ by
      rw [Set.mem_singleton_iff] at heq; have hre := congrArg Complex.re heq; dsimp [r] at hre
      linarith [(by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))]⟩, ?_⟩
    rw [dist_eq_norm, show (1 : ℂ) - (r : ℂ) = -((1 / ((m : ℝ) + 1) : ℝ) : ℂ) by
      dsimp [r]; push_cast; ring, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hm
  exact hF_an.eqOn_of_preconnected_of_mem_closure hG_an hU_conv.isPreconnected
    (by change (0 : ℝ) < (1 : ℂ).re; simp) hclosure hz

private lemma gamma_add_natCast {a : ℝ} (ha : 0 < a) : ∀ r : ℕ,
    Complex.Gamma ((a : ℂ) + (r : ℂ)) =
      ((Polynomial.eval a (ascPochhammer ℝ r) : ℝ) : ℂ) * Complex.Gamma (a : ℂ)
  | 0 => by simp
  | r + 1 => by
    have har : (a : ℂ) + (r : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) r]
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ har, gamma_add_natCast ha r,
      ascPochhammer_succ_eval]; push_cast; ring

/-- **Laplace integral representation of `aptekarevDenPoly`** (Eq. (8)). -/
theorem aptekarevDenPoly_eq_laplace_integral {γ : ℝ} {n : ℕ} (hnγ : 0 < (n : ℝ) + γ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) {z : ℂ} (hz : 0 < z.re) :
    (aptekarevDenPoly γ n lam mVec).eval z =
      (z ^ ((n : ℂ) + (PowerSeries.multiIndexOrder mVec : ℂ) + (γ : ℂ)) /
          Complex.Gamma ((n : ℂ) + (PowerSeries.multiIndexOrder mVec : ℂ) + (γ : ℂ))) *
        ∫ x in Set.Ioi (0 : ℝ),
          ((aptekarevWeight γ n lam mVec x : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ))) := by
  set m := PowerSeries.multiIndexOrder mVec
  have hsum_poly := Polynomial.as_sum_range_C_mul_X_pow' (lamPoly lam mVec)
    ((natDegree_lamPoly lam mVec).trans_lt (Nat.lt_succ_self m))
  have hint_each : ∀ s ∈ Finset.range (m + 1),
      IntegrableOn (fun x : ℝ ↦ ((lamPoly lam mVec).coeff s : ℂ) *
        (((x ^ ((n : ℝ) + (s : ℝ) + γ - 1) : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ)))))
        (Set.Ioi 0) := fun s _ ↦ (integrableOn_rpow_mul_cexp_neg_mul
    (by linarith [Nat.cast_nonneg (α := ℝ) s]) hz).const_mul _
  have hcongr : (∫ x in Set.Ioi (0 : ℝ),
      ((aptekarevWeight γ n lam mVec x : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ)))) =
      ∫ x in Set.Ioi (0 : ℝ), ∑ s ∈ Finset.range (m + 1),
        ((lamPoly lam mVec).coeff s : ℂ) *
          (((x ^ ((n : ℝ) + (s : ℝ) + γ - 1) : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [aptekarevWeight_def]; conv_lhs => rw [hsum_poly, Polynomial.eval_finsetSum]
    push_cast; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hrpow : (x ^ ((n : ℝ) + γ - 1) * x ^ s : ℝ) = x ^ ((n : ℝ) + (s : ℝ) + γ - 1) := by
      rw [← Real.rpow_natCast x s, ← Real.rpow_add hx]; congr 1; ring
    have hmul_cast : (((x ^ ((n : ℝ) + γ - 1) : ℝ) * ((lamPoly lam mVec).coeff s * x ^ s) :
        ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ))) = ((lamPoly lam mVec).coeff s : ℂ) *
        (((x ^ ((n : ℝ) + (s : ℝ) + γ - 1) : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ)))) := by
      rw [← hrpow]; push_cast; ring
    simpa only [Complex.ofReal_mul] using hmul_cast
  rw [hcongr, MeasureTheory.integral_finsetSum _ hint_each, Finset.mul_sum]
  have hQ_eval : (aptekarevDenPoly γ n lam mVec).eval z = ∑ s ∈ Finset.range (m + 1),
      ((aptekarevDenPolyReal γ n lam mVec).coeff (m - s) : ℂ) * z ^ (m - s) := by
    rw [aptekarevDenPoly_def, Polynomial.eval_map]
    conv_lhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow' (aptekarevDenPolyReal γ n lam mVec)
        ((natDegree_aptekarevDenPolyReal_le γ n lam mVec).trans_lt (Nat.lt_succ_self m)),
        Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Complex.ofRealHom_eq_coe]
    rw [← Finset.sum_range_reflect
      (fun r ↦ ((aptekarevDenPolyReal γ n lam mVec).coeff r : ℂ) * z ^ r) (m + 1)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_range] at hs; simp
  rw [hQ_eval]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs; have hle : s ≤ m := Nat.lt_succ_iff.mp hs
  rw [integral_const_mul,
    integral_Ioi_rpow_mul_cexp_neg_mul (by linarith [Nat.cast_nonneg (α := ℝ) s]) hz]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hpow_z : z ^ ((n : ℂ) + (m : ℂ) + (γ : ℂ)) *
      z ^ (-(((n : ℝ) + (s : ℝ) + γ : ℝ) : ℂ)) = z ^ (m - s) := by
    rw [← Complex.cpow_add _ _ hz_ne, ← Complex.cpow_natCast z (m - s)]
    congr 1; push_cast [hle]; ring
  have hgam_eq : Complex.Gamma ((n : ℂ) + (m : ℂ) + (γ : ℂ)) =
      ((Polynomial.eval ((n : ℝ) + (s : ℝ) + γ) (ascPochhammer ℝ (m - s)) : ℝ) : ℂ) *
        Complex.Gamma ((((n : ℝ) + (s : ℝ) + γ : ℝ) : ℂ)) := by
    rw [← show (((n : ℝ) + (s : ℝ) + γ : ℝ) : ℂ) + ((m - s : ℕ) : ℂ) =
      (n : ℂ) + (m : ℂ) + (γ : ℂ) by push_cast [hle]; ring]
    exact gamma_add_natCast (by linarith [Nat.cast_nonneg (α := ℝ) s]) (m - s)
  have hG_pos : Complex.Gamma ((((n : ℝ) + (s : ℝ) + γ : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) s])).ne'
  have hPoch_ne :
      ((Polynomial.eval ((n : ℝ) + (s : ℝ) + γ) (ascPochhammer ℝ (m - s)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ascPochhammer_eval_ne_zero_real
      (nonNegIntFree_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) s])) (m - s))
  rw [coeff_aptekarevDenPolyReal, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_le _ _) h,
    Nat.sub_sub_self hle, show n + m - (m - s) = n + s by omega,
    show ((n + s : ℕ) : ℝ) + γ = (n : ℝ) + (s : ℝ) + γ by push_cast; ring,
    Complex.ofReal_div, hgam_eq, ← hpow_z]
  field_simp [hG_pos, hPoch_ne]

private lemma sum_neg_inv_factorial_div_ascPochhammer :
    ∀ (l : ℕ) {A : ℝ}, (∀ u ≤ l, A + (u : ℝ) ≠ 0) →
      ∑ u ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ (l - u) / ((l - u).factorial : ℝ) / (ascPochhammer ℝ (u + 1)).eval A =
      (-1 : ℝ) ^ l / ((l.factorial : ℝ) * (A + (l : ℝ)))
  | 0, A, _ => by simp [ascPochhammer_one]
  | l + 1, A, hA => by
    rw [Finset.sum_range_succ']
    have hA0 : A ≠ 0 := by simpa using hA 0 (Nat.zero_le _)
    have hA1 : ∀ u ≤ l, (A + 1) + (u : ℝ) ≠ 0 := fun u hu ↦ by
      rw [show (A + 1) + (u : ℝ) = A + ((u + 1 : ℕ) : ℝ) by push_cast; ring]
      exact hA (u + 1) (Nat.succ_le_succ hu)
    have hstep : ∀ u ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ (l + 1 - (u + 1)) / ((l + 1 - (u + 1)).factorial : ℝ) /
            (ascPochhammer ℝ (u + 1 + 1)).eval A =
          A⁻¹ * ((-1 : ℝ) ^ (l - u) / ((l - u).factorial : ℝ) /
            (ascPochhammer ℝ (u + 1)).eval (A + 1)) := fun u _ ↦ by
      have hp : (ascPochhammer ℝ (u + 1 + 1)).eval A =
          A * (ascPochhammer ℝ (u + 1)).eval (A + 1) := by
        have h := ascPochhammer_shift_mul_eq A (a := 1) (b := u + 1)
        rw [show 1 + (u + 1) = u + 1 + 1 by omega, ascPochhammer_one, Polynomial.eval_X,
          Nat.cast_one, add_comm 1 A] at h; exact h.symm
      rw [Nat.add_sub_add_right, hp]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum,
      sum_neg_inv_factorial_div_ascPochhammer l hA1]
    have h0 : (-1 : ℝ) ^ (l + 1 - 0) / ((l + 1 - 0).factorial : ℝ) /
        (ascPochhammer ℝ (0 + 1)).eval A =
        (-1 : ℝ) ^ (l + 1) / ((l + 1).factorial : ℝ) / A := by simp [ascPochhammer_one]
    have hA_succ : (1 : ℝ) + (l : ℝ) + A ≠ 0 :=
      fun h0 ↦ hA (l + 1) le_rfl (by push_cast; linarith)
    have hfac : ((l + 1).factorial : ℝ) = ((l : ℝ) + 1) * (l.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h0, hfac, pow_succ, show (A + 1) + (l : ℝ) = (1 : ℝ) + (l : ℝ) + A by ring,
      show A + ((l + 1 : ℕ) : ℝ) = (1 : ℝ) + (l : ℝ) + A by push_cast; ring]
    field_simp [hA0, hA_succ, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l),
      show (l : ℝ) + 1 ≠ 0 by positivity]
    ring

private lemma aptekarevWeight_add_right {γ : ℝ} (n l : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) {x : ℝ} (hx : 0 < x) :
    aptekarevWeight γ (n + l) lam mVec x = aptekarevWeight γ n lam mVec x * x ^ l := by
  rw [aptekarevWeight_def, aptekarevWeight_def, ← Real.rpow_natCast x l]
  have hr : x ^ (((n + l : ℕ) : ℝ) + γ - 1) = x ^ ((n : ℝ) + γ - 1) * x ^ (l : ℝ) := by
    rw [← Real.rpow_add hx]; congr 1; push_cast; ring
  rw [hr]; ring

private lemma integral_aptekarevWeight_mul_cexp_neg {γ : ℝ} {n : ℕ} (hnγ : 0 < (n : ℝ) + γ)
    {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) {L : ℝ} (hL : 0 < L) (z : ℂ) :
    Summable (fun l : ℕ ↦ ((-z) ^ l / (l.factorial : ℂ)) *
        ((∫ x in (0 : ℝ)..L, aptekarevWeight γ (n + l) lam mVec x : ℝ) : ℂ)) ∧
      (∫ x in (0 : ℝ)..L, ((aptekarevWeight γ n lam mVec x : ℝ) : ℂ) *
          Complex.exp (-(z * (x : ℂ)))) =
        ∑' l : ℕ, ((-z) ^ l / (l.factorial : ℂ)) *
          ((∫ x in (0 : ℝ)..L, aptekarevWeight γ (n + l) lam mVec x : ℝ) : ℂ) := by
  let F : ℕ → ℝ → ℂ := fun l x ↦
    ((-z) ^ l / (l.factorial : ℂ)) * ((aptekarevWeight γ (n + l) lam mVec x : ℝ) : ℂ)
  have hint_w : ∀ l : ℕ, IntegrableOn (aptekarevWeight γ (n + l) lam mVec) (Set.Ioc 0 L) :=
    fun l ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp
      (intervalIntegrable_aptekarevWeight (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) l])
        lam mVec hL.le)
  have hF_int : ∀ l : ℕ, Integrable (F l) (volume.restrict (Set.Ioc 0 L)) := fun l ↦
    (Complex.ofRealCLM.integrable_comp (hint_w l)).const_mul _
  have hF_val : ∀ l : ℕ, ∫ x in Set.Ioc (0 : ℝ) L, F l x = ((-z) ^ l / (l.factorial : ℂ)) *
      ((∫ x in (0 : ℝ)..L, aptekarevWeight γ (n + l) lam mVec x : ℝ) : ℂ) := fun l ↦ by
    dsimp [F]; rw [integral_const_mul, intervalIntegral.integral_of_le hL.le,
      ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm (hint_w l)]; rfl
  let C : ℝ := ∫ x in Set.Ioc (0 : ℝ) L, ‖aptekarevWeight γ n lam mVec x‖
  have hF_sum : Summable fun l : ℕ ↦ ∫ x in Set.Ioc (0 : ℝ) L, ‖F l x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      ((Real.summable_pow_div_factorial (L * ‖z‖)).mul_right C)
    have hbound : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 L)),
        ‖F l x‖ ≤ ((L * ‖z‖) ^ l / (l.factorial : ℝ)) * ‖aptekarevWeight γ n lam mVec x‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; dsimp [F]
      rw [aptekarevWeight_add_right n l lam mVec hx.1, Complex.ofReal_mul, norm_mul, norm_mul,
        norm_div, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hx.1.le l), mul_pow]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx.1.le hx.2 l) (abs_nonneg (aptekarevWeight γ n lam mVec x)))
        (by positivity : 0 ≤ ‖z‖ ^ l / (l.factorial : ℝ))
      rw [Real.norm_eq_abs]; exact h1.trans_eq (by ring)
    exact (integral_mono_ae (hF_int l).norm ((hint_w 0).norm.const_mul _) hbound).trans_eq
      (integral_const_mul _ _)
  have hsum_F : Summable fun l : ℕ ↦ ∫ x in Set.Ioc (0 : ℝ) L, F l x :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun l ↦ norm_integral_le_integral_norm _) hF_sum).of_norm
  refine ⟨hsum_F.congr fun l ↦ hF_val l, ?_⟩
  rw [intervalIntegral.integral_of_le hL.le]
  have hfun_eq : EqOn (fun x : ℝ ↦
      ((aptekarevWeight γ n lam mVec x : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ))))
      (fun x : ℝ ↦ ∑' l : ℕ, F l x) (Set.Ioc 0 L) := fun x hx ↦ by
    have hsum_e := (NormedSpace.expSeries_div_hasSum_exp (-(z * (x : ℂ)))).summable
    dsimp only; rw [Complex.exp_eq_exp_ℂ,
      (NormedSpace.expSeries_div_hasSum_exp (-(z * (x : ℂ)))).tsum_eq.symm, ← hsum_e.tsum_mul_left]
    refine tsum_congr fun l ↦ ?_; dsimp [F]
    rw [aptekarevWeight_add_right n l lam mVec hx.1, Complex.ofReal_mul, Complex.ofReal_pow,
      ← neg_mul, mul_pow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hfun_eq,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact tsum_congr hF_val

private lemma expNegSeries_isEntire_evalAt (c z : ℂ) :
    (PowerSeries.mk fun r : ℕ ↦ (-c) ^ r / (r.factorial : ℂ)).IsEntire ∧
      (PowerSeries.mk fun r : ℕ ↦ (-c) ^ r / (r.factorial : ℂ)).evalAt z =
        Complex.exp (-(c * z)) := by
  set E : ℂ⟦X⟧ := PowerSeries.mk fun r : ℕ ↦ (-c) ^ r / (r.factorial : ℂ)
  have hE : E.IsEntire := by
    rw [PowerSeries.isEntire_iff]; intro r; rw [PowerSeries.isRestricted_iff']
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    rw [(show (fun t : ℕ ↦ ‖‖E.coeff t‖ * r ^ t‖) = fun t ↦ (‖c‖ * |r|) ^ t / (t.factorial : ℝ) by
      ext t; rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_pow, PowerSeries.coeff_mk, norm_div,
        norm_pow, norm_neg, Complex.norm_natCast, mul_pow, div_mul_eq_mul_div])]
    exact (Real.summable_pow_div_factorial (‖c‖ * |r|)).tendsto_atTop_zero
  refine ⟨hE, ?_⟩
  have h1 := hE.hasSum_evalAt z
  rw [(show (fun r : ℕ ↦ E.coeff r • z ^ r) = fun r : ℕ ↦ (-(c * z)) ^ r / (r.factorial : ℂ) by
    ext r; rw [PowerSeries.coeff_mk, smul_eq_mul, div_mul_eq_mul_div, ← mul_pow, neg_mul])] at h1
  exact h1.unique (by rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _)

/-- **Integral representation of the Hermite–Padé remainder for `E_{k,γ}`** (Eq. (9)). -/
theorem aptekarev_remainder_eq_integral {γ : ℝ} (hγ : NonNegIntFree γ) {n : ℕ}
    (hnγ : 0 < (n : ℝ) + γ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ)
    (hn : ∀ i : Fin k, mVec i ≤ n + 1) (j : Fin k) (hj : 0 < lam j) (z : ℂ) :
    (aptekarevDenPoly γ n lam mVec).eval z * (systemE γ lam j).evalSeries z -
        (aptekarevNumPoly γ n lam mVec j).eval z =
      (Complex.exp ((lam j : ℂ) * z) * z ^ (n + PowerSeries.multiIndexOrder mVec + 1) /
          ((lam j : ℂ) ^ ((γ : ℂ) - 1) *
            ((Polynomial.eval γ (ascPochhammer ℝ (n + PowerSeries.multiIndexOrder mVec)) : ℝ) :
              ℂ))) *
        ∫ x in (0 : ℝ)..(lam j),
          ((aptekarevWeight γ n lam mVec x : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ))) := by
  set m := PowerSeries.multiIndexOrder mVec
  let E : ℂ⟦X⟧ := PowerSeries.mk fun r : ℕ ↦ (-(lam j : ℂ)) ^ r / (r.factorial : ℂ)
  let Q : ℂ[X] := aptekarevDenPoly γ n lam mVec
  let Pj : ℂ[X] := aptekarevNumPoly γ n lam mVec j
  let fj : ℂ⟦X⟧ := systemE γ lam j
  let R : ℂ⟦X⟧ := (Q : ℂ⟦X⟧) * fj - (Pj : ℂ⟦X⟧)
  obtain ⟨hE_ent, hE_eval⟩ := expNegSeries_isEntire_evalAt (lam j : ℂ) z
  have hfj_ent : fj.IsEntire := by
    rw [PowerSeries.isEntire_iff]; intro r; refine PowerSeries.isRestricted_of_lt_radius ?_
    dsimp [fj]; rw [systemE_apply, mittagLefflerSeries_radius_top hγ (lam j)]; simp
  have hR_ent : R.IsEntire :=
    ((PowerSeries.isEntire_coe Q).mul hfj_ent).sub (PowerSeries.isEntire_coe Pj)
  have hER_ent : (E * R).IsEntire := hE_ent.mul hR_ent
  have hER_eval : (E * R).evalAt z = Complex.exp (-((lam j : ℂ) * z)) *
      (Q.eval z * fj.evalSeries z - Pj.eval z) := by
    rw [hE_ent.evalAt_mul hR_ent, hE_eval]; dsimp [R]
    rw [((PowerSeries.isEntire_coe Q).mul hfj_ent).evalAt_sub (PowerSeries.isEntire_coe Pj),
      (PowerSeries.isEntire_coe Q).evalAt_mul hfj_ent, ← PowerSeries.evalSeries_eq_evalAt,
      ← PowerSeries.evalSeries_eq_evalAt, ← PowerSeries.evalSeries_eq_evalAt,
      PowerSeries.evalSeries_coe, PowerSeries.evalSeries_coe]
  have hR_van : ∀ p ≤ n + m, R.coeff p = 0 :=
    ((PowerSeries.isHermiteJacobiApprox_iff_field _ _ _ _ _).mp
      (isHermiteJacobiApprox_aptekarev hγ n lam mVec hn)).2.2.2 j
  have hER_hasSum : HasSum (fun l : ℕ ↦ (E * R).coeff (n + m + 1 + l) * z ^ (n + m + 1 + l))
      (Complex.exp (-((lam j : ℂ) * z)) * (Q.eval z * fj.evalSeries z - Pj.eval z)) := by
    have hs := (hasSum_nat_add_iff' (n + m + 1)).mpr (hER_ent.hasSum_evalAt z)
    rw [Finset.sum_eq_zero fun p hp ↦ by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_zero fun ab hab ↦ by
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          rw [hR_van ab.2 (by have := Finset.mem_range.mp hp; omega), mul_zero], zero_smul],
      sub_zero, hER_eval] at hs
    exact hs.congr_fun fun l ↦ by rw [smul_eq_mul, add_comm (n + m + 1) l]
  have hER_coeff : ∀ l : ℕ, (E * R).coeff (n + m + 1 + l) =
      ((((-1 : ℝ) ^ l / (l.factorial : ℝ)) *
        ((lam j) ^ (n + l + 1) / (ascPochhammer ℝ (n + m)).eval γ) *
        ∑ s ∈ Finset.range (m + 1), (lamPoly lam mVec).coeff s * (lam j) ^ s /
          (((n + l : ℕ) : ℝ) + (s : ℝ) + γ) : ℝ) : ℂ) := fun l ↦ by
    rw [mul_comm E R, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only; rw [Nat.succ_eq_add_one,
      show n + m + 1 + l + 1 = (n + m + 1) + (l + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun b hb ↦ by
        rw [hR_van b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)), zero_mul], zero_add]
    have hR_tail : ∀ u ∈ Finset.range (l + 1),
        R.coeff (n + m + 1 + u) * E.coeff (n + m + 1 + l - (n + m + 1 + u)) =
        ((((-1 : ℝ) ^ (l - u) / ((l - u).factorial : ℝ)) * (lam j) ^ (l - u) *
          (((aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧) * systemEReal γ lam j).coeff
            (n + m + 1 + u)) : ℝ) : ℂ) := fun u _ ↦ by
      have hPj0 : Pj.coeff (n + m + 1 + u) = 0 := by
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have hnp := natDegree_aptekarevNumPoly_le γ n lam mVec j
        have hmj := PowerSeries.le_multiIndexOrder mVec j
        rw [PowerSeries.hermiteNumDeg_def] at hnp
        change Pj.natDegree ≤ n + m - mVec j at hnp; omega
      have hRu : R.coeff (n + m + 1 + u) =
          (((aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧) * systemEReal γ lam j).coeff
            (n + m + 1 + u) : ℂ) := by
        dsimp [R, Q, fj]; rw [map_sub, Polynomial.coeff_coe, hPj0, sub_zero, aptekarevDenPoly_def,
          coe_poly_map_ofReal, ← map_systemEReal, ← map_mul, PowerSeries.coeff_map,
          Complex.ofRealHom_eq_coe]
      rw [show n + m + 1 + l - (n + m + 1 + u) = l - u by omega, hRu]
      dsimp [E]; rw [PowerSeries.coeff_mk]; push_cast; ring
    rw [Finset.sum_congr rfl hR_tail, ← Complex.ofReal_sum]; congr 1
    have hinner : ∀ u ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ (l - u) / ((l - u).factorial : ℝ) * (lam j) ^ (l - u) *
          ((aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧) * systemEReal γ lam j).coeff
            (n + m + 1 + u) =
        ∑ s ∈ Finset.range (m + 1),
          ((lamPoly lam mVec).coeff s * (lam j) ^ (n + l + 1 + s) /
            (ascPochhammer ℝ (n + m)).eval γ) *
          ((-1 : ℝ) ^ (l - u) / ((l - u).factorial : ℝ) /
            (ascPochhammer ℝ (u + 1)).eval (((n + s : ℕ) : ℝ) + γ)) := fun u hu ↦ by
      rw [Finset.mem_range] at hu
      rw [coeff_mul_systemEReal_of_le hγ n lam mVec j (by omega),
        show n + m + 1 + u - m = n + 1 + u by omega, Finset.mul_sum, Finset.mul_sum]
      dsimp only [m]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hpoch := ascPochhammer_shift_mul_eq γ (a := n + s) (b := u + 1)
      rw [show (n + s) + (u + 1) = n + 1 + u + s by omega] at hpoch
      have hdiv : (ascPochhammer ℝ (n + s)).eval γ / (ascPochhammer ℝ (n + 1 + u + s)).eval γ =
          ((ascPochhammer ℝ (u + 1)).eval (((n + s : ℕ) : ℝ) + γ))⁻¹ := by
        rw [← hpoch]; field_simp [ascPochhammer_eval_ne_zero_real hγ (n + s),
          ascPochhammer_shift_ne_zero hγ (n + s) (u + 1)]
      have hpow : (lam j) ^ (l - u) * ((lam j) ^ (n + 1 + u) * (lam j) ^ s) =
          (lam j) ^ (n + l + 1 + s) := by rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hdiv, ← hpow]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum, sum_neg_inv_factorial_div_ascPochhammer l (fun u _ ↦
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) u] :
        0 < ((n + s : ℕ) : ℝ) + γ + (u : ℝ)).ne')]
    rw [show ((n + s : ℕ) : ℝ) + γ + (l : ℝ) = ((n + l : ℕ) : ℝ) + (s : ℝ) + γ by
      push_cast; ring, pow_add, ← div_div]; ring
  obtain ⟨hsum_rhs, hint_eq⟩ := integral_aptekarevWeight_mul_cexp_neg hnγ lam mVec hj z
  let denomR : ℝ := (lam j) ^ (γ - 1) * (ascPochhammer ℝ (n + m)).eval γ
  have hdenomC : (lam j : ℂ) ^ ((γ : ℂ) - 1) *
      ((Polynomial.eval γ (ascPochhammer ℝ (n + m)) : ℝ) : ℂ) = (denomR : ℂ) := by
    dsimp [denomR]; rw [Complex.ofReal_mul, show (γ : ℂ) - 1 = ((γ - 1 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_cpow hj.le]
  have hmul_rhs : (z ^ (n + m + 1) / (denomR : ℂ)) *
      ∫ x in (0 : ℝ)..(lam j),
        ((aptekarevWeight γ n lam mVec x : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ))) =
      Complex.exp (-((lam j : ℂ) * z)) * (Q.eval z * fj.evalSeries z - Pj.eval z) := by
    rw [hint_eq, ← hsum_rhs.tsum_mul_left, ← hER_hasSum.tsum_eq]
    refine tsum_congr fun l ↦ ?_
    rw [integral_zero_lam_aptekarevWeight
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) l]) lam mVec hj, hER_coeff l]
    have hpow_real : (lam j) ^ (((n + l : ℕ) : ℝ) + γ) / (lam j) ^ (γ - 1) =
        (lam j) ^ (n + l + 1) := by
      rw [← Real.rpow_sub hj, show ((n + l : ℕ) : ℝ) + γ - (γ - 1) = ((n + l + 1 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast]
    let S : ℝ := ∑ s ∈ Finset.range (m + 1),
      (lamPoly lam mVec).coeff s * (lam j) ^ s / (((n + l : ℕ) : ℝ) + (s : ℝ) + γ)
    have hdivC : (((lam j) ^ (((n + l : ℕ) : ℝ) + γ) * S : ℝ) : ℂ) / (denomR : ℂ) =
        (((lam j) ^ (n + l + 1) / (ascPochhammer ℝ (n + m)).eval γ * S : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div]; congr 1; dsimp [denomR]; rw [← hpow_real]; ring
    have hmul_c : z ^ (n + m + 1) / (denomR : ℂ) *
        ((-z) ^ l / (l.factorial : ℂ) * (((lam j) ^ (((n + l : ℕ) : ℝ) + γ) * S : ℝ) : ℂ)) =
        ((-1 : ℂ) ^ l / (l.factorial : ℂ)) * ((((lam j) ^ (((n + l : ℕ) : ℝ) + γ) * S : ℝ) : ℂ) /
          (denomR : ℂ)) * z ^ (n + m + 1 + l) := by
      rw [neg_eq_neg_one_mul z, mul_pow, pow_add]; ring
    rw [hmul_c, hdivC]; dsimp only [S]; push_cast; ring
  have hmul_exp := congrArg (fun w : ℂ ↦ Complex.exp ((lam j : ℂ) * z) * w) hmul_rhs.symm
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at hmul_exp
  rw [hmul_exp, hdenomC]; ring

end RemainderAndIntegrals

/-! ### Section 5: Zero-Free Closed Unit Disc and Remainder Series Convergence -/

section UnitDiscZeroFree

private lemma ascPochhammer_eval_ge_of_one_le {a A : ℝ} (hA : 1 ≤ A) (ha : A ≤ a) :
    ∀ r : ℕ, 1 ≤ r → A ≤ (ascPochhammer ℝ r).eval a
  | 0, h => absurd h (by omega)
  | 1, _ => by simpa using ha
  | r + 2, _ => by
    rw [ascPochhammer_succ_eval]
    have ih := ascPochhammer_eval_ge_of_one_le hA ha (r + 1) (by omega)
    have hstep : 1 ≤ a + ((r + 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (r + 1)]
    simpa only [mul_one] using mul_le_mul ih hstep zero_le_one (by linarith)

/-- For sufficiently large `n ≥ n₀`, `aptekarevDenPoly γ n lam mVec` has no roots in the closed
unit disc `Metric.closedBall 0 1`. -/
theorem exists_aptekarevDenPoly_ne_zero_closedBall (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      (aptekarevDenPoly γ n lam mVec).eval z ≠ 0 := by
  set m := PowerSeries.multiIndexOrder mVec
  let C : ℝ := ∑ r ∈ Finset.range (m + 1), |(lamPoly lam mVec).coeff (m - r)|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (|γ| + 1 + C)
  refine ⟨n₀, fun n hn z hz ↦ ?_⟩
  have hn_real : |γ| + 1 + C < (n : ℝ) := hn₀.trans_le (Nat.cast_le.mpr hn)
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hsumQ : (aptekarevDenPoly γ n lam mVec).eval z =
      1 + ∑ r ∈ Finset.Ico 1 (m + 1),
        ((aptekarevDenPolyReal γ n lam mVec).coeff r : ℂ) * z ^ r := by
    rw [aptekarevDenPoly_def, Polynomial.eval_map]
    conv_lhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow' (aptekarevDenPolyReal γ n lam mVec)
        ((natDegree_aptekarevDenPolyReal_le γ n lam mVec).trans_lt (Nat.lt_succ_self m)),
        Polynomial.eval₂_finsetSum]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Complex.ofRealHom_eq_coe, pow_zero, mul_one, Polynomial.coeff_zero_eq_eval_zero,
      eval_zero_aptekarevDenPolyReal, Complex.ofReal_one]
  have hterm_le : ∀ r ∈ Finset.Ico 1 (m + 1),
      ‖((aptekarevDenPolyReal γ n lam mVec).coeff r : ℂ) * z ^ r‖ ≤
        |(lamPoly lam mVec).coeff (m - r)| / (1 + C) := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr; have hrm : r ≤ m := Nat.lt_succ_iff.mp hr.2
    have hpoch_ge : 1 + C ≤ (ascPochhammer ℝ r).eval (((n + m - r : ℕ) : ℝ) + γ) := by
      refine ascPochhammer_eval_ge_of_one_le (by linarith) ?_ r hr.1
      have hle : (n : ℝ) ≤ ((n + m - r : ℕ) : ℝ) := by exact_mod_cast show n ≤ n + m - r by omega
      linarith [(abs_le.mp (le_refl |γ|)).1]
    rw [coeff_aptekarevDenPolyReal, ite_eq_left_iff.mpr fun h ↦ absurd hrm h, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (lt_of_lt_of_le (by linarith) hpoch_ge)]
    exact (mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hpoch_ge)
      (pow_le_one₀ (norm_nonneg z) hzn) (by positivity) (by positivity)).trans_eq (mul_one _)
  have hsum_lt : ‖∑ r ∈ Finset.Ico 1 (m + 1),
      ((aptekarevDenPolyReal γ n lam mVec).coeff r : ℂ) * z ^ r‖ < 1 :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)).trans_lt <|
      ((Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
        (fun _ _ _ ↦ by positivity)).trans_eq (Finset.sum_div _ _ _).symm).trans_lt
        ((div_lt_one (by linarith)).mpr (lt_one_add C))
  intro hev; rw [hsumQ] at hev
  linarith [(show ‖∑ r ∈ Finset.Ico 1 (m + 1),
    ((aptekarevDenPolyReal γ n lam mVec).coeff r : ℂ) * z ^ r‖ = 1 by
      rw [eq_neg_of_add_eq_zero_right hev, norm_neg, norm_one])]

/-- **Closed-unit-disc Hermite–Jacobi remainder expansion** (Eq. (11)): for all sufficiently large
`n ≥ n₀` and all `z ∈ Metric.closedBall 0 1`, `aptekarevDenPoly` does not vanish, the remainder
`E_γ(λ_j z) - P^j_{n_j}(z) / Q_m(z)` expands as the convergent series starting at degree
`n + m + 1`, and its `l = 0` coefficient equals `coeff_aptekarev_remainder_succ`. -/
theorem aptekarev_closedBall_hasSum_remainder {γ : ℝ} (hγ : NonNegIntFree γ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ i : Fin k, mVec i ≤ n + 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (aptekarevDenPoly γ n lam mVec).eval z ≠ 0) ∧
      (∀ j : Fin k, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        HasSum (fun l : ℕ ↦
            (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
              (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff
              (n + PowerSeries.multiIndexOrder mVec + 1 + l) *
              z ^ (n + PowerSeries.multiIndexOrder mVec + 1 + l))
          ((systemE γ lam j).evalSeries z -
            (aptekarevNumPoly γ n lam mVec j).eval z /
              (aptekarevDenPoly γ n lam mVec).eval z) ∧
        (systemE γ lam j).evalSeries z -
            (aptekarevNumPoly γ n lam mVec j).eval z /
              (aptekarevDenPoly γ n lam mVec).eval z =
          ∑' l : ℕ,
            (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
              (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff
              (n + PowerSeries.multiIndexOrder mVec + 1 + l) *
              z ^ (n + PowerSeries.multiIndexOrder mVec + 1 + l)) ∧
      (∀ j : Fin k,
        (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
            (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff
            (n + PowerSeries.multiIndexOrder mVec + 1 + 0) =
          (((lam j) ^ (n + 1) /
            (ascPochhammer ℝ (n + PowerSeries.multiIndexOrder mVec)).eval γ *
            ∑ s ∈ Finset.range (PowerSeries.multiIndexOrder mVec + 1),
              (lamPoly lam mVec).coeff s * (lam j) ^ s /
                ((n : ℝ) + (s : ℝ) + γ) : ℝ) : ℂ)) := by
  obtain ⟨n₁, hn₁⟩ := exists_aptekarevDenPoly_ne_zero_closedBall γ lam mVec
  refine ⟨max n₁ (PowerSeries.multiIndexOrder mVec), fun n hn ↦ ?_⟩
  have hmi : ∀ i : Fin k, mVec i ≤ n + 1 := fun i ↦ ((PowerSeries.le_multiIndexOrder mVec i).trans
    ((le_max_right _ _).trans hn)).trans (Nat.le_succ n)
  have hQ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (aptekarevDenPoly γ n lam mVec).eval z ≠ 0 :=
    hn₁ n ((le_max_left _ _).trans hn)
  have hSum := PowerSeries.analytic_hermiteJacobi_remainder_hasSum (systemE γ lam) n mVec
    (isHermiteJacobiApprox_aptekarev hγ n lam mVec hmi) zero_lt_one (fun j ↦ by
      rw [systemE_apply, mittagLefflerSeries_radius_top hγ (lam j), ENNReal.ofReal_one]
      exact ENNReal.one_lt_top) hQ
  refine ⟨hmi, hQ, fun j z hz ↦ ⟨hSum j z hz, (hSum j z hz).tsum_eq.symm⟩, fun j ↦ ?_⟩
  rw [add_zero]; exact coeff_aptekarev_remainder_succ hγ n lam mVec hmi j

end UnitDiscZeroFree

end Papers.arxiv_2507_15672
