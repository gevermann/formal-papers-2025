module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.NonlinearBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-!
# Hermite IBP, Tail-Series, and Claim 1 Helpers (`arXiv:2510.07250`)

Supporting Hermite derivative/IBP, nonnegative `tsum` integration, weighted Hermite polynomial
exponential bounds, and Claim 1 integrability (`claim1_integrable`) for Section 2.3 of
`arXiv:2510.07250`.
-/

@[expose] public section

noncomputable section

open Filter PaperLib MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma ntd_eq (f : ℝ → ℝ) (τ y θ : ℝ) :
    nonlinearTargetDensity f τ y θ =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (θ / τ)) ^ 2 / 2)) := by
  change ProbabilityTheory.gaussianPDFReal (f (θ / τ)) 1 y = _
  rw [ProbabilityTheory.gaussianPDFReal_def]; simp [neg_div]

private lemma pHermite_eq (n : ℕ) (x : ℝ) :
    physHermite n x =
      (Real.sqrt 2) ^ n * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) := rfl

private lemma normHermite_eq (n : ℕ) (x : ℝ) :
    normHermite n x =
      physHermite n x / Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ n * (n ! : ℝ)) := rfl

private lemma nh_eq_hf_exp (n : ℕ) (x : ℝ) :
    normHermite n x = TauCeti.hermiteFunction n x * Real.exp (x ^ 2 / 2) := by
  rw [← normHermite_mul_exp_eq_hermiteFunction n x, mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one]

private lemma cd_iter {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) : ∀ k : ℕ, ContDiff ℝ ⊤ (iteratedDeriv k g)
  | 0 => by simpa using hg
  | k + 1 => by rw [iteratedDeriv_succ']; exact cd_iter (contDiff_succ_iff_deriv.mp hg).2.2 k

/-- Ratio of factorials bounded by power of the upper factorial argument. -/
theorem factorial_div_factorial_le_pow :
    ∀ (m d : ℕ), ((m + d)! : ℝ) / (m ! : ℝ) ≤ ((m + d : ℕ) : ℝ) ^ d
  | m, 0 => by simp [div_self (by positivity : (m ! : ℝ) ≠ 0)]
  | m, d + 1 => by
    rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, mul_div_assoc, pow_succ']
    have hcast : ((m + d : ℕ) : ℝ) ≤ ((m + d + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    exact mul_le_mul_of_nonneg_left
      ((factorial_div_factorial_le_pow m d).trans (pow_le_pow_left₀ (by positivity) hcast d))
      (by positivity)

/-- Derivative ladder relation for `normHermite`:
$\frac{d}{dx}\overline{H}_{n+1}(x) = \sqrt{2(n+1)}\,\overline{H}_n(x)$. -/
theorem hasDerivAt_normHermite_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (normHermite (n + 1))
      (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) * normHermite n x) x := by
  rw [show normHermite (n + 1) = fun t ↦ TauCeti.hermiteFunction (n + 1) t * Real.exp (t ^ 2 / 2)
    from funext (nh_eq_hf_exp (n + 1))]
  have hd1 := TauCeti.hasDerivAt_hermiteFunction (n + 1) x
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) (x * Real.exp (x ^ 2 / 2)) x := by
    simpa [mul_comm (Real.exp (x ^ 2 / 2))] using
      ((((hasDerivAt_id x).pow 2).div_const 2).congr_deriv (by dsimp only [id]; ring)).exp
  have hrec := TauCeti.mul_add_deriv_hermiteFunction (n + 1) x
  rw [hd1.deriv, Nat.add_sub_cancel] at hrec; rw [Nat.add_sub_cancel] at hd1
  refine (hd1.mul hd2).congr_deriv ?_
  rw [nh_eq_hf_exp n x]
  calc _ = (x * TauCeti.hermiteFunction (n + 1) x +
          (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction n x -
            Real.sqrt ((((n + 1 : ℕ) : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 2) x)) *
          Real.exp (x ^ 2 / 2) := by ring
    _ = _ := by push_cast at hrec ⊢; rw [hrec]; ring

/-- Integrability and Tonelli interchange for nonnegative `tsum` with summable integrals. -/
theorem integrable_tsum_nonneg {F : ℕ → ℝ → ℝ}
    (hF_int : ∀ k, Integrable (F k) volume) (hF_nn : ∀ k y, 0 ≤ F k y)
    (hF_sum : Summable fun k ↦ ∫ y : ℝ, F k y) :
    (∀ᵐ y : ℝ, Summable fun k ↦ F k y) ∧
      Integrable (fun y : ℝ ↦ ∑' k : ℕ, F k y) volume ∧
      (∫ y : ℝ, ∑' k : ℕ, F k y) = ∑' k : ℕ, ∫ y : ℝ, F k y := by
  have hof : ∀ k, ∫⁻ y : ℝ, ENNReal.ofReal (F k y) = ENNReal.ofReal (∫ y, F k y) := fun k ↦
    (ofReal_integral_eq_lintegral_ofReal (hF_int k) (ae_of_all _ (hF_nn k))).symm
  have hae : ∀ k, AEMeasurable (fun y ↦ ENNReal.ofReal (F k y)) volume :=
    fun k ↦ (hF_int k).1.aemeasurable.ennreal_ofReal
  have htsum_ae : AEMeasurable (fun y ↦ ∑' k : ℕ, ENNReal.ofReal (F k y)) volume :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun M ↦ Finset.aemeasurable_sum (Finset.range M) fun k _ ↦ hae k) (ae_of_all _ fun y ↦ by
        simpa only [Finset.sum_apply] using
          ENNReal.tendsto_nat_tsum (fun k ↦ ENNReal.ofReal (F k y)))
  have hlt : (∫⁻ y : ℝ, ∑' k : ℕ, ENNReal.ofReal (F k y)) ≠ ⊤ := by
    rw [lintegral_tsum hae]
    simp_rw [hof, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg (hF_nn k)) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hsum_ae : ∀ᵐ y : ℝ, Summable fun k ↦ F k y := (ae_lt_top' htsum_ae hlt).mono fun y hy ↦ by
    simpa only [ENNReal.toReal_ofReal (hF_nn _ y)] using ENNReal.summable_toReal hy.ne
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ ∑' k : ℕ, F k y) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun M ↦ Finset.aestronglyMeasurable_sum (Finset.range M) fun k _ ↦ (hF_int k).1)
      (hsum_ae.mono fun y hy ↦ by simpa only [Finset.sum_apply] using hy.hasSum.tendsto_sum_nat)
  have hfin : HasFiniteIntegral (fun y : ℝ ↦ ∑' k : ℕ, F k y) volume := by
    rw [HasFiniteIntegral]
    have heq : (fun y ↦ ‖∑' k : ℕ, F k y‖ₑ) =ᵐ[volume]
        fun y ↦ ∑' k : ℕ, ENNReal.ofReal (F k y) := hsum_ae.mono fun y hy ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg (hF_nn · y)),
        ENNReal.ofReal_tsum_of_nonneg (hF_nn · y) hy]
    exact (lintegral_congr_ae heq).symm ▸ lt_top_iff_ne_top.mpr hlt
  exact ⟨hsum_ae, ⟨hmeas, hfin⟩, (integral_tsum_of_summable_integral_norm hF_int (hF_sum.congr
    fun k ↦ integral_congr_ae (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (hF_nn k y)).symm))).symm⟩

/-- Pointwise bound on $|H_k(x)| e^{-x^2 / (2q)}$ for $q \ge 1$. -/
theorem abs_physHermite_mul_exp_div_le (k : ℕ) {q : ℝ} (hq : 1 ≤ q) (x : ℝ) :
    |physHermite k x| * Real.exp (-(x ^ 2 / (2 * q))) ≤
      2 * ((k ! : ℝ) / (((k / 2)! : ℕ) : ℝ)) * (2 * Real.sqrt (3 * q)) ^ k := by
  have hq0 : 0 < q := by linarith
  have hev : Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite k) =
      ∑ j ∈ Finset.range (k + 1),
        ((Polynomial.hermite k).coeff j : ℝ) * (x * Real.sqrt 2) ^ j := by
    rw [Polynomial.aeval_eq_sum_range' (n := k + 1)
      (Nat.lt_succ_of_le (by simp [Polynomial.natDegree_hermite]))]; simp
  rw [pHermite_eq, abs_mul, abs_pow, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), hev]
  let t : ℕ := k / 2
  have hterm : ∀ j ∈ Finset.range (k + 1),
      |((Polynomial.hermite k).coeff j : ℝ) * (x * Real.sqrt 2) ^ j| *
        Real.exp (-(x ^ 2 / (2 * q))) ≤
      (if Even (k + j) then 2 * ((k ! : ℝ) / (t ! : ℝ)) *
        (Nat.choose t (j / 2) : ℝ) * (1 / 2 : ℝ) ^ (t - j / 2) else 0) *
        (Real.sqrt (2 * q)) ^ k * (Real.sqrt 2) ^ k := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_hermite, abs_mul, abs_pow]
    by_cases hev_kj : Even (k + j)
    · rw [ite_eq_left hev_kj, ite_eq_left hev_kj]
      obtain ⟨s, hkj2⟩ := (Nat.even_sub hjk).mpr (Nat.even_add.mp hev_kj)
      have hkj2' : k - j = 2 * s := by omega
      let a : ℕ := j / 2
      have hkb : j = 2 * a ∨ j = 2 * a + 1 := by omega
      have hs_eq : s = t - a := by have := Nat.even_iff.mp hev_kj; omega
      have hdf : (2 * s - 1)‼ * (2 ^ s * s !) = (2 * s)! := by
        cases s with
        | zero => simp
        | succ s' =>
          rw [show 2 * (s' + 1) - 1 = 2 * s' + 1 by omega, ← Nat.doubleFactorial_two_mul,
            mul_comm ((2 * s' + 1)‼), show 2 * (s' + 1) = (2 * s' + 1) + 1 by omega,
            ← Nat.factorial_eq_mul_doubleFactorial (2 * s' + 1)]
      have hc_eq : |(((-1 : ℤ) ^ ((k - j) / 2) * ↑(k - j - 1)‼ * ↑(Nat.choose k j) : ℤ) : ℝ)| =
          (k ! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ) * (j ! : ℝ)) := by
        have hnat : ((k - j - 1)‼ * Nat.choose k j) * (2 ^ s * s ! * j !) = k ! := by
          rw [hkj2']
          calc ((2 * s - 1)‼ * Nat.choose k j) * (2 ^ s * s ! * j !)
              = ((2 * s - 1)‼ * (2 ^ s * s !)) * (Nat.choose k j * j !) := by ring
            _ = Nat.choose k j * j ! * (k - j)! := by rw [hdf, ← hkj2']; ring
            _ = k ! := Nat.choose_mul_factorial_mul_factorial hjk
        have hcast : (((k - j - 1)‼ : ℕ) : ℝ) * (Nat.choose k j : ℝ) =
            (k ! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ) * (j ! : ℝ)) := by
          rw [eq_div_iff (by positivity : (2 : ℝ) ^ s * (s ! : ℝ) * (j ! : ℝ) ≠ 0)]
          exact_mod_cast hnat
        rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Int.cast_natCast, Int.cast_natCast, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
          hcast]
      have u_bd : |x| ^ j * Real.exp (-(x ^ 2 / (2 * q))) ≤
          (Real.sqrt (2 * q)) ^ k * (2 * ((j ! : ℝ) / (a ! : ℝ))) := by
        let u : ℝ := x ^ 2 / (2 * q)
        have hu0 : 0 ≤ u := by positivity
        have h2a_fac : a ! * a ! ≤ (2 * a)! := by
          have hc := Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ 2 * a)
          rw [show 2 * a - a = a by omega] at hc
          nlinarith [Nat.factorial_pos a, Nat.choose_pos (by omega : a ≤ 2 * a)]
        have hu_exp : ∀ m : ℕ, u ^ m * Real.exp (-u) ≤ (m ! : ℝ) := fun m ↦ by
          have h1 := (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp u hu0 m)
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
          rwa [mul_assoc (Real.exp u), mul_comm (m ! : ℝ), ← mul_assoc (Real.exp u),
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
        have hq1 : (1 : ℝ) ≤ Real.sqrt (2 * q) := Real.one_le_sqrt.mpr (by linarith)
        have h2q_pow : (Real.sqrt (2 * q)) ^ (2 * a) = (2 * q) ^ a := by
          rw [pow_mul, Real.sq_sqrt (by positivity)]
        have hxu : x ^ 2 = (2 * q) * u := by dsimp [u]; field_simp [hq0.ne']
        rcases hkb with hj2 | hj2
        · have hfac_j : (a ! : ℝ) ≤ 2 * ((j ! : ℝ) / (a ! : ℝ)) := by
            rw [hj2, ← mul_div_assoc, le_div_iff₀ (by positivity)]
            linarith [show (a ! : ℝ) * (a ! : ℝ) ≤ ((2 * a)! : ℝ) by exact_mod_cast h2a_fac,
              show (0 : ℝ) ≤ ((2 * a)! : ℝ) from Nat.cast_nonneg _]
          have hxj : |x| ^ j * Real.exp (-u) = (2 * q) ^ a * (u ^ a * Real.exp (-u)) := by
            rw [hj2, pow_mul, sq_abs, hxu, mul_pow]; ring
          rw [show Real.exp (-(x ^ 2 / (2 * q))) = Real.exp (-u) from rfl, hxj]
          calc (2 * q) ^ a * (u ^ a * Real.exp (-u))
              ≤ (Real.sqrt (2 * q)) ^ (2 * a) * (a ! : ℝ) := by
                rw [h2q_pow]; exact mul_le_mul_of_nonneg_left (hu_exp a) (by positivity)
            _ ≤ (Real.sqrt (2 * q)) ^ k * (2 * ((j ! : ℝ) / (a ! : ℝ))) :=
                mul_le_mul (pow_le_pow_right₀ hq1 (by omega)) hfac_j (by positivity) (by positivity)
        · have hfac_j : ((a + 1)! : ℝ) ≤ (j ! : ℝ) / (a ! : ℝ) := by
            rw [hj2, le_div_iff₀ (by positivity)]
            exact_mod_cast (show (a + 1)! * a ! ≤ (2 * a + 1)! by
              rw [Nat.factorial_succ, Nat.factorial_succ (2 * a), mul_comm (2 * a + 1)]
              calc (a + 1) * a ! * a ! = (a ! * a !) * (a + 1) := by ring
                _ ≤ (2 * a)! * (2 * a + 1) := Nat.mul_le_mul h2a_fac (by omega))
          have hsq_u : Real.sqrt u ≤ 1 + u := by nlinarith [Real.sq_sqrt hu0, Real.sqrt_nonneg u]
          have hxj : |x| ^ j * Real.exp (-u) =
              ((2 * q) ^ a * Real.sqrt (2 * q)) * (u ^ a * Real.sqrt u * Real.exp (-u)) := by
            rw [hj2, pow_succ, pow_mul, sq_abs, hxu, ← Real.sqrt_sq (abs_nonneg x), sq_abs, hxu,
              Real.sqrt_mul (by positivity), mul_pow]; ring
          have hus : u ^ a * Real.sqrt u * Real.exp (-u) ≤ 2 * ((a + 1)! : ℝ) := by
            have ha1 : (a ! : ℝ) ≤ ((a + 1)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
            calc u ^ a * Real.sqrt u * Real.exp (-u)
                ≤ u ^ a * (1 + u) * Real.exp (-u) := by gcongr
              _ = u ^ a * Real.exp (-u) + u ^ (a + 1) * Real.exp (-u) := by rw [pow_succ]; ring
              _ ≤ (a ! : ℝ) + ((a + 1)! : ℝ) := add_le_add (hu_exp a) (hu_exp (a + 1))
              _ ≤ 2 * ((a + 1)! : ℝ) := by linarith
          rw [show Real.exp (-(x ^ 2 / (2 * q))) = Real.exp (-u) from rfl, hxj]
          calc ((2 * q) ^ a * Real.sqrt (2 * q)) * (u ^ a * Real.sqrt u * Real.exp (-u))
              ≤ (Real.sqrt (2 * q)) ^ (2 * a + 1) * (2 * ((a + 1)! : ℝ)) := by
                rw [pow_succ, h2q_pow]; gcongr
            _ ≤ (Real.sqrt (2 * q)) ^ k * (2 * ((j ! : ℝ) / (a ! : ℝ))) :=
                mul_le_mul (pow_le_pow_right₀ hq1 (by omega)) (by linarith) (by positivity)
                  (by positivity)
      have hsq2 : (Real.sqrt 2) ^ j ≤ (Real.sqrt 2) ^ k :=
        pow_le_pow_right₀ (Real.one_le_sqrt.mpr one_le_two) hjk
      have hch : (t ! : ℝ) / ((s ! : ℝ) * (a ! : ℝ)) = (Nat.choose t a : ℝ) := by
        have hnat_c : Nat.choose t a * a ! * s ! = t ! := by
          rw [show s = t - a from hs_eq]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
        rw [div_eq_iff (by positivity : (s ! : ℝ) * (a ! : ℝ) ≠ 0)]
        exact_mod_cast (by linarith [hnat_c] : t ! = Nat.choose t a * (s ! * a !))
      rw [hc_eq, abs_mul, mul_pow, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
      have hmid : ((k ! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ) * (j ! : ℝ))) *
          (|x| ^ j * Real.exp (-(x ^ 2 / (2 * q)))) * (Real.sqrt 2) ^ j ≤
          ((k ! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ) * (j ! : ℝ))) *
          ((Real.sqrt (2 * q)) ^ k * (2 * ((j ! : ℝ) / (a ! : ℝ)))) * (Real.sqrt 2) ^ k := by
        gcongr
      refine (hmid.trans_eq' (by ring)).trans_eq ?_
      rw [one_div, inv_pow, ← hch, show t - j / 2 = s from hs_eq.symm]
      field_simp [show (j ! : ℝ) ≠ 0 by positivity, show (t ! : ℝ) ≠ 0 by positivity,
        show (s ! : ℝ) ≠ 0 by positivity, show (a ! : ℝ) ≠ 0 by positivity]
    · rw [ite_eq_right hev_kj, ite_eq_right hev_kj]; simp
  have hsum_le : ∑ j ∈ Finset.range (k + 1),
      (if Even (k + j) then 2 * ((k ! : ℝ) / (t ! : ℝ)) * (Nat.choose t (j / 2) : ℝ) *
        (1 / 2 : ℝ) ^ (t - j / 2) else 0) ≤
      2 * ((k ! : ℝ) / (t ! : ℝ)) * (3 / 2 : ℝ) ^ t := by
    let S := (Finset.range (k + 1)).filter (fun j ↦ Even (k + j))
    rw [← Finset.sum_filter]
    have hinj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ / 2 = j₂ / 2 → j₁ = j₂ := fun j₁ hj₁ j₂ hj₂ _ ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      have hp1 := Nat.even_iff.mp hj₁.2; have hp2 := Nat.even_iff.mp hj₂.2; omega
    calc ∑ j ∈ S, 2 * ((k ! : ℝ) / (t ! : ℝ)) * (Nat.choose t (j / 2) : ℝ) *
          (1 / 2 : ℝ) ^ (t - j / 2)
        = ∑ a ∈ S.image (fun j ↦ j / 2), 2 * ((k ! : ℝ) / (t ! : ℝ)) * (Nat.choose t a : ℝ) *
            (1 / 2 : ℝ) ^ (t - a) := (Finset.sum_image (f := fun a ↦
              2 * ((k ! : ℝ) / (t ! : ℝ)) * (Nat.choose t a : ℝ) * (1 / 2 : ℝ) ^ (t - a))
              hinj).symm
      _ ≤ ∑ a ∈ Finset.range (t + 1), 2 * ((k ! : ℝ) / (t ! : ℝ)) * (Nat.choose t a : ℝ) *
            (1 / 2 : ℝ) ^ (t - a) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun j hj ↦ ?_)
            fun _ _ _ ↦ by positivity
          rw [Finset.mem_filter, Finset.mem_range] at hj; exact Finset.mem_range.mpr (by omega)
      _ = 2 * ((k ! : ℝ) / (t ! : ℝ)) * ∑ a ∈ Finset.range (t + 1),
            (1 : ℝ) ^ a * (1 / 2 : ℝ) ^ (t - a) * (Nat.choose t a : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by rw [one_pow, one_mul]; ring
      _ = 2 * ((k ! : ℝ) / (t ! : ℝ)) * (3 / 2 : ℝ) ^ t := by rw [← add_pow]; norm_num
  have hrhs_t : (3 / 2 : ℝ) ^ t * (Real.sqrt (2 * q)) ^ k * (Real.sqrt 2) ^ k *
      (Real.sqrt 2) ^ k ≤ (2 * Real.sqrt (3 * q)) ^ k := by
    have h32 : (3 / 2 : ℝ) ^ t ≤ (Real.sqrt (3 / 2)) ^ k := by
      rw [show (3 / 2 : ℝ) ^ t = (Real.sqrt (3 / 2)) ^ (2 * t) by
        rw [pow_mul, Real.sq_sqrt (by norm_num)]]
      exact pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by norm_num)) (Nat.mul_div_le k 2)
    have hbase : Real.sqrt (3 / 2) * Real.sqrt (2 * q) * Real.sqrt 2 * Real.sqrt 2 =
        2 * Real.sqrt (3 * q) := by
      rw [mul_assoc _ (Real.sqrt 2), Real.mul_self_sqrt zero_le_two, mul_comm _ 2,
        ← Real.sqrt_mul (by norm_num), show (3 / 2 : ℝ) * (2 * q) = 3 * q by ring]
    calc (3 / 2 : ℝ) ^ t * (Real.sqrt (2 * q)) ^ k * (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k
        ≤ (Real.sqrt (3 / 2)) ^ k * (Real.sqrt (2 * q)) ^ k * (Real.sqrt 2) ^ k *
            (Real.sqrt 2) ^ k := by gcongr
      _ = (Real.sqrt (3 / 2) * Real.sqrt (2 * q) * Real.sqrt 2 * Real.sqrt 2) ^ k := by
          simp only [mul_pow]
      _ = (2 * Real.sqrt (3 * q)) ^ k := by rw [hbase]
  calc (Real.sqrt 2) ^ k * |∑ j ∈ Finset.range (k + 1),
        ((Polynomial.hermite k).coeff j : ℝ) * (x * Real.sqrt 2) ^ j| *
        Real.exp (-(x ^ 2 / (2 * q)))
      = (Real.sqrt 2) ^ k * (|∑ j ∈ Finset.range (k + 1),
          ((Polynomial.hermite k).coeff j : ℝ) * (x * Real.sqrt 2) ^ j| *
          Real.exp (-(x ^ 2 / (2 * q)))) := by ring
    _ ≤ (Real.sqrt 2) ^ k * ((∑ j ∈ Finset.range (k + 1),
          |((Polynomial.hermite k).coeff j : ℝ) * (x * Real.sqrt 2) ^ j|) *
          Real.exp (-(x ^ 2 / (2 * q)))) := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = (Real.sqrt 2) ^ k * ∑ j ∈ Finset.range (k + 1),
          |((Polynomial.hermite k).coeff j : ℝ) * (x * Real.sqrt 2) ^ j| *
          Real.exp (-(x ^ 2 / (2 * q))) := by rw [Finset.sum_mul]
    _ ≤ (Real.sqrt 2) ^ k * ∑ j ∈ Finset.range (k + 1),
          (if Even (k + j) then 2 * ((k ! : ℝ) / (t ! : ℝ)) * (Nat.choose t (j / 2) : ℝ) *
            (1 / 2 : ℝ) ^ (t - j / 2) else 0) * (Real.sqrt (2 * q)) ^ k * (Real.sqrt 2) ^ k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (∑ j ∈ Finset.range (k + 1), (if Even (k + j) then 2 * ((k ! : ℝ) / (t ! : ℝ)) *
          (Nat.choose t (j / 2) : ℝ) * (1 / 2 : ℝ) ^ (t - j / 2) else 0)) *
          ((Real.sqrt 2) ^ k * (Real.sqrt (2 * q)) ^ k * (Real.sqrt 2) ^ k) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    _ ≤ (2 * ((k ! : ℝ) / (t ! : ℝ)) * (3 / 2 : ℝ) ^ t) *
          ((Real.sqrt 2) ^ k * (Real.sqrt (2 * q)) ^ k * (Real.sqrt 2) ^ k) := by gcongr
    _ = 2 * ((k ! : ℝ) / (t ! : ℝ)) *
          ((3 / 2 : ℝ) ^ t * (Real.sqrt (2 * q)) ^ k * (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k) := by
        ring
    _ ≤ 2 * ((k ! : ℝ) / (t ! : ℝ)) * (2 * Real.sqrt (3 * q)) ^ k := by gcongr

/-- Sub-stretched-exponential tail sum bound via explicit telescoping antiderivative. -/
theorem exp_tail_sum_le (cLink N : ℕ) (hN : constCLinkB cLink ≤ 2 * (N : ℝ) + 1) :
    Summable (fun k : ℕ ↦
      Real.exp (-((Real.exp 1)⁻¹ * ((2 * (N + 1 + k) : ℕ) : ℝ) ^ ((2 * (1 + cLink) : ℝ)⁻¹)))) ∧
      (∑' k : ℕ, Real.exp (-((Real.exp 1)⁻¹ *
        ((2 * (N + 1 + k) : ℕ) : ℝ) ^ ((2 * (1 + cLink) : ℝ)⁻¹)))) ≤
      4 * (1 + (cLink : ℝ)) ^ 2 * Real.exp 1 * (2 * (N : ℝ) + 1) *
        Real.exp (-((Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) := by
  let b : ℕ := 2 * (1 + cLink)
  have hb2 : 2 ≤ b := by omega
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  let e1 : ℝ := Real.exp 1
  have he1 : 2 ≤ e1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he1_pos : 0 < e1 := by dsimp [e1]; positivity
  let a : ℝ := 2 * (N : ℝ) + 1
  have ha1 : 1 ≤ a := le_trans (by linarith [constCLinkB_ge_thousand cLink]) hN
  let u : ℝ → ℝ := fun t ↦ e1⁻¹ * t ^ ((b : ℝ)⁻¹)
  let G : ℝ → ℝ := fun t ↦ -(b : ℝ) * e1 ^ b * Real.exp (-u t) *
    ∑ m ∈ Finset.range b, (((b - 1)! : ℝ) / (m ! : ℝ)) * u t ^ m
  have hu_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt u (e1⁻¹ * (b : ℝ)⁻¹ * t ^ ((b : ℝ)⁻¹ - 1)) t := fun t ht ↦
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul e1⁻¹).congr_deriv (by ring)
  have hG_deriv : ∀ t : ℝ, 0 < t → HasDerivAt G (Real.exp (-u t)) t := fun t ht ↦ by
    have hdu := hu_deriv t ht
    let S : ℝ → ℝ := fun y ↦ ∑ m ∈ Finset.range b, (((b - 1)! : ℝ) / (m ! : ℝ)) * u y ^ m
    have hdS : HasDerivAt S ((∑ m ∈ Finset.range b, (((b - 1)! : ℝ) / (m ! : ℝ)) *
        ((m : ℝ) * u t ^ (m - 1))) * (e1⁻¹ * (b : ℝ)⁻¹ * t ^ ((b : ℝ)⁻¹ - 1))) t := by
      refine (HasDerivAt.fun_sum fun m _ ↦
        (hdu.pow m).const_mul (((b - 1)! : ℝ) / (m ! : ℝ))).congr_deriv ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hd_exp : HasDerivAt (fun y ↦ Real.exp (-u y))
        (-(e1⁻¹ * (b : ℝ)⁻¹ * t ^ ((b : ℝ)⁻¹ - 1)) * Real.exp (-u t)) t := by
      simpa [mul_comm (Real.exp (-u t))] using hdu.neg.exp
    have htele : S t - (∑ m ∈ Finset.range b, (((b - 1)! : ℝ) / (m ! : ℝ)) *
        ((m : ℝ) * u t ^ (m - 1))) = u t ^ (b - 1) := by
      have hshift : ∑ m ∈ Finset.range b, (((b - 1)! : ℝ) / (m ! : ℝ)) *
          ((m : ℝ) * u t ^ (m - 1)) =
          ∑ m ∈ Finset.range (b - 1), (((b - 1)! : ℝ) / (m ! : ℝ)) * u t ^ m := by
        rw [show b = (b - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show m + 1 - 1 = m by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one]
        field_simp [show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity, show (m ! : ℝ) ≠ 0 by positivity]
      rw [hshift, show S t = ∑ m ∈ Finset.range ((b - 1) + 1), (((b - 1)! : ℝ) / (m ! : ℝ)) *
          u t ^ m from by rw [show (b - 1) + 1 = b by omega],
        Finset.sum_range_succ, div_self (by positivity : ((b - 1)! : ℝ) ≠ 0), one_mul]
      ring
    have hut_pow : u t ^ (b - 1) * (e1 ^ (b - 1) * t ^ ((b : ℝ)⁻¹ - 1)) = 1 := by
      have h1 : (t ^ ((b : ℝ)⁻¹)) ^ (b - 1) * t ^ ((b : ℝ)⁻¹ - 1) = 1 := by
        rw [← Real.rpow_natCast (t ^ ((b : ℝ)⁻¹)) (b - 1), ← Real.rpow_mul ht.le,
          ← Real.rpow_add ht, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one,
          show (b : ℝ)⁻¹ * ((b : ℝ) - 1) + ((b : ℝ)⁻¹ - 1) = 0 by field_simp [hbpos.ne']; ring,
          Real.rpow_zero]
      dsimp only [u]; rw [mul_pow, inv_pow]
      calc (e1 ^ (b - 1))⁻¹ * (t ^ ((b : ℝ)⁻¹)) ^ (b - 1) * (e1 ^ (b - 1) * t ^ ((b : ℝ)⁻¹ - 1))
          = ((e1 ^ (b - 1))⁻¹ * e1 ^ (b - 1)) *
              ((t ^ ((b : ℝ)⁻¹)) ^ (b - 1) * t ^ ((b : ℝ)⁻¹ - 1)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ (pow_ne_zero _ he1_pos.ne'), h1, mul_one]
    refine ((hd_exp.const_mul (-(b : ℝ) * e1 ^ b)).mul hdS).congr_deriv ?_
    change -(b : ℝ) * e1 ^ b * (-(e1⁻¹ * (b : ℝ)⁻¹ * t ^ ((b : ℝ)⁻¹ - 1)) * Real.exp (-u t)) * S t +
        -(b : ℝ) * e1 ^ b * Real.exp (-u t) *
          ((∑ m ∈ Finset.range b, (((b - 1)! : ℝ) / (m ! : ℝ)) * ((m : ℝ) * u t ^ (m - 1))) *
            (e1⁻¹ * (b : ℝ)⁻¹ * t ^ ((b : ℝ)⁻¹ - 1))) = Real.exp (-u t)
    have heb : e1 ^ b * e1⁻¹ = e1 ^ (b - 1) := by
      calc e1 ^ b * e1⁻¹ = e1 ^ ((b - 1) + 1) * e1⁻¹ := by rw [show b - 1 + 1 = b by omega]
        _ = e1 ^ (b - 1) * (e1 * e1⁻¹) := by rw [pow_succ]; ring
        _ = e1 ^ (b - 1) := by rw [mul_inv_cancel₀ he1_pos.ne', mul_one]
    calc _ = (b : ℝ) * (e1 ^ b * e1⁻¹) * (b : ℝ)⁻¹ * Real.exp (-u t) *
            ((S t - ∑ m ∈ Finset.range b, (((b - 1)! : ℝ) / (m ! : ℝ)) *
              ((m : ℝ) * u t ^ (m - 1))) * t ^ ((b : ℝ)⁻¹ - 1)) := by ring
      _ = ((b : ℝ) * (b : ℝ)⁻¹) * Real.exp (-u t) *
            (u t ^ (b - 1) * (e1 ^ (b - 1) * t ^ ((b : ℝ)⁻¹ - 1))) := by
          rw [htele, heb]; ring
      _ = Real.exp (-u t) := by rw [mul_inv_cancel₀ hbpos.ne', one_mul, hut_pow, mul_one]
  have hG_nonpos : ∀ t : ℝ, 0 ≤ t → G t ≤ 0 := fun t ht ↦ by
    have hsum : 0 ≤ ∑ m ∈ Finset.range b, (((b - 1)! : ℝ) / (m ! : ℝ)) * u t ^ m :=
      Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by positivity) (pow_nonneg (by dsimp [u]; positivity) _)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le) hsum
  have hsum_bd : ∀ M : ℕ, ∑ k ∈ Finset.range M, Real.exp (-u ((2 * (N + 1 + k) : ℕ) : ℝ)) ≤
      -G a := fun M ↦ by
    have hcont : ∀ c₁ c₂ : ℝ, 1 ≤ c₁ → c₁ ≤ c₂ →
        IntervalIntegrable (fun t ↦ Real.exp (-u t)) volume c₁ c₂ := fun c₁ c₂ hc₁ hc₁₂ ↦
      ContinuousOn.intervalIntegrable (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ by
          rw [Set.uIcc_of_le hc₁₂] at ht; exact Or.inl (by linarith [ht.1] : t ≠ 0))).neg))
    have hstep : ∀ k ∈ Finset.range M,
        Real.exp (-u ((2 * (N + 1 + k) : ℕ) : ℝ)) ≤
          ∫ t in (a + (k : ℝ))..(a + ((k + 1 : ℕ) : ℝ)), Real.exp (-u t) := fun k _ ↦ by
      have hle_arg : a + ((k + 1 : ℕ) : ℝ) ≤ ((2 * (N + 1 + k) : ℕ) : ℝ) := by
        dsimp only [a]; push_cast; linarith
      have hint_c := intervalIntegral.integral_const (a := a + (k : ℝ))
        (b := a + ((k + 1 : ℕ) : ℝ)) (Real.exp (-u ((2 * (N + 1 + k) : ℕ) : ℝ)))
      rw [show a + ((k + 1 : ℕ) : ℝ) - (a + (k : ℝ)) = 1 by push_cast; ring, smul_eq_mul,
        one_mul] at hint_c
      refine hint_c ▸ intervalIntegral.integral_mono_on (by push_cast; linarith)
        intervalIntegrable_const (hcont _ _ (by linarith) (by push_cast; linarith)) fun t ht ↦ ?_
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith [ht.1]) (ht.2.trans hle_arg) (by positivity))
        (by positivity)))
    have hadj : ∑ k ∈ Finset.range M,
          ∫ t in (a + (k : ℝ))..(a + ((k + 1 : ℕ) : ℝ)), Real.exp (-u t) =
        ∫ t in a..(a + (M : ℝ)), Real.exp (-u t) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ a + (k : ℝ))
        (f := fun t ↦ Real.exp (-u t)) (n := M) fun k _ ↦
        hcont _ _ (by linarith) (by push_cast; linarith)
      rw [Nat.cast_zero, add_zero] at h; exact h
    have hftc : ∫ t in a..(a + (M : ℝ)), Real.exp (-u t) = G (a + (M : ℝ)) - G a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht; exact hG_deriv t (by linarith [ht.1]))
        (hcont _ _ ha1 (by linarith))
    exact (Finset.sum_le_sum hstep).trans_eq (hadj.trans hftc) |>.trans
      (by linarith [hG_nonpos (a + (M : ℝ)) (by linarith)])
  have ha_pow : (2 * e1) ^ (2 * b) * Real.exp ((b : ℝ) ^ 2) ≤ a := by
    have h1 : (1 : ℝ) ≤ 32 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h3 : 32 * Real.pi ^ 2 * ((2 * e1) ^ (2 * b) * Real.exp ((b : ℝ) ^ 2)) =
        constCLinkB cLink := by
      rw [constCLinkB_def]; dsimp only [b, e1]
      rw [show 2 * (2 * (1 + cLink)) = 4 * (1 + cLink) by ring]; push_cast; ring_nf
    exact ((le_mul_of_one_le_left (by positivity) h1).trans_eq h3).trans hN
  have hu_ge : (b : ℝ) ≤ u a := by
    have hpow : ((b : ℝ) * e1) ^ b ≤ a := by
      have h_b2 : (b : ℝ) ^ b ≤ Real.exp ((b : ℝ) ^ 2) := by
        calc (b : ℝ) ^ b ≤ (Real.exp (b : ℝ)) ^ b :=
              pow_le_pow_left₀ hbpos.le (by linarith [Real.add_one_le_exp (b : ℝ)]) b
          _ = Real.exp ((b : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have he_b : e1 ^ b ≤ (2 * e1) ^ (2 * b) :=
        (pow_le_pow_left₀ he1_pos.le (by linarith) b).trans
          (pow_le_pow_right₀ (by linarith) (by omega : b ≤ 2 * b))
      calc ((b : ℝ) * e1) ^ b = (b : ℝ) ^ b * e1 ^ b := mul_pow _ _ _
        _ ≤ Real.exp ((b : ℝ) ^ 2) * (2 * e1) ^ (2 * b) :=
            mul_le_mul h_b2 he_b (by positivity) (by positivity)
        _ = (2 * e1) ^ (2 * b) * Real.exp ((b : ℝ) ^ 2) := mul_comm _ _
        _ ≤ a := ha_pow
    have hr := Real.rpow_le_rpow (by positivity) hpow (inv_nonneg.mpr hbpos.le)
    rw [← Real.rpow_natCast ((b : ℝ) * e1) b, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ hbpos.ne', Real.rpow_one] at hr
    calc (b : ℝ) = e1⁻¹ * ((b : ℝ) * e1) := by field_simp [he1_pos.ne']
      _ ≤ e1⁻¹ * a ^ ((b : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hr (by positivity)
  have hG_bd : -G a ≤ 4 * (1 + (cLink : ℝ)) ^ 2 * e1 * a * Real.exp (-u a) := by
    have hsum_term : ∑ m ∈ Finset.range b, (((b - 1)! : ℝ) / (m ! : ℝ)) * u a ^ m ≤
        (b : ℝ) * u a ^ (b - 1) := by
      refine (Finset.sum_le_sum fun m hm ↦ ?_).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hm' : m ≤ b - 1 := Nat.lt_succ_iff.mp (by rw [Finset.mem_range] at hm; omega)
      have hfac : ((b - 1)! : ℝ) / (m ! : ℝ) ≤ (b : ℝ) ^ (b - 1 - m) := by
        have h1 := factorial_div_factorial_le_pow m (b - 1 - m)
        rw [show m + (b - 1 - m) = b - 1 by omega] at h1
        exact h1.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _)
      exact (mul_le_mul_of_nonneg_right (hfac.trans (pow_le_pow_left₀ (by positivity) hu_ge _))
        (by positivity)).trans_eq (by rw [← pow_add, show b - 1 - m + m = b - 1 by omega])
    have hua_pow : u a ^ (b - 1) ≤ e1 ^ (-((b - 1 : ℕ) : ℤ)) * a := by
      have h1 : (a ^ ((b : ℝ)⁻¹)) ^ (b - 1) ≤ a := by
        rw [← Real.rpow_natCast (a ^ ((b : ℝ)⁻¹)) (b - 1), ← Real.rpow_mul (by positivity)]
        exact (Real.rpow_le_rpow_of_exponent_le ha1 (by
          rw [inv_mul_le_iff₀ hbpos]; exact_mod_cast (by omega : b - 1 ≤ b * 1))).trans_eq
          (Real.rpow_one a)
      dsimp only [u]; rw [mul_pow, inv_pow, ← zpow_neg_coe_of_pos e1 (by omega)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have he1_z : e1 ^ b * e1 ^ (-((b - 1 : ℕ) : ℤ)) = e1 := by
      rw [← zpow_natCast e1 b, ← zpow_add₀ he1_pos.ne',
        show ((b : ℤ) + -((b - 1 : ℕ) : ℤ)) = 1 by omega, zpow_one]
    calc -G a = (b : ℝ) * e1 ^ b * Real.exp (-u a) *
          ∑ m ∈ Finset.range b, (((b - 1)! : ℝ) / (m ! : ℝ)) * u a ^ m := by dsimp [G]; ring
      _ ≤ (b : ℝ) * e1 ^ b * Real.exp (-u a) * ((b : ℝ) * (e1 ^ (-((b - 1 : ℕ) : ℤ)) * a)) := by
          gcongr; exact hsum_term.trans (mul_le_mul_of_nonneg_left hua_pow (by positivity))
      _ = 4 * (1 + (cLink : ℝ)) ^ 2 * e1 * a * Real.exp (-u a) := by
          rw [show (b : ℝ) * e1 ^ b * Real.exp (-u a) *
              ((b : ℝ) * (e1 ^ (-((b - 1 : ℕ) : ℤ)) * a)) =
            (b : ℝ) ^ 2 * (e1 ^ b * e1 ^ (-((b - 1 : ℕ) : ℤ))) * a * Real.exp (-u a) by ring,
            he1_z]
          dsimp only [b]; push_cast; ring
  dsimp only [a, b, e1, u] at hsum_bd hG_bd
  rw [show ((2 * (1 + cLink) : ℕ) : ℝ) = 2 * (1 + (cLink : ℝ)) by push_cast; rfl] at hsum_bd hG_bd
  exact ⟨summable_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hsum_bd,
    (Real.tsum_le_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hsum_bd).trans hG_bd⟩

/-- Repeated Hermite integration by parts under $L^1$ derivative-Hermite integrability. -/
theorem ibp_normHermite_rec {F : ℝ → ℝ} (hF_cd : ContDiff ℝ ⊤ F)
    (hF_int : ∀ k m' : ℕ, Integrable (fun x ↦ iteratedDeriv k F x * normHermite m' x) volume) :
    ∀ (r k m' : ℕ), ∫ x : ℝ, iteratedDeriv k F x * normHermite m' x =
      (-1 : ℝ) ^ r * (∏ j ∈ Finset.range r, (Real.sqrt (2 * ((m' + j + 1 : ℕ) : ℝ)))⁻¹) *
        ∫ x : ℝ, iteratedDeriv (k + r) F x * normHermite (m' + r) x := by
  have hnh_cd : ∀ m' : ℕ, ContDiff ℝ ⊤ (normHermite m') := fun m' ↦ by
    rw [show normHermite m' = fun t ↦ TauCeti.hermiteFunction m' t * Real.exp (t ^ 2 / 2) from
      funext (nh_eq_hf_exp m')]
    exact (TauCeti.contDiff_hermiteFunction m').mul
      (Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2))
  have hvan : ∀ k m' : ℕ,
      Tendsto (fun x : ℝ ↦ iteratedDeriv k F x * normHermite m' x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ iteratedDeriv k F x * normHermite m' x) atBot (𝓝 0) := fun k m' ↦ by
    let G : ℝ → ℝ := fun x ↦ iteratedDeriv k F x * normHermite m' x
    have hG_dint : Integrable (deriv G) volume := by
      cases m' with
      | zero =>
        have h0 : normHermite 0 = fun _ ↦ (Real.sqrt (Real.sqrt Real.pi))⁻¹ := by
          ext t; rw [normHermite_eq, pHermite_eq]; simp
        rw [show deriv G = fun x ↦ iteratedDeriv (k + 1) F x * normHermite 0 x from
          funext fun x ↦ by
            have hd1 := ((cd_iter hF_cd k).differentiable (by simp) x).hasDerivAt
            rw [← iteratedDeriv_succ] at hd1
            exact (hd1.mul (h0 ▸ hasDerivAt_const x _)).deriv.trans (by ring)]
        exact hF_int (k + 1) 0
      | succ m'' =>
        rw [show deriv G = fun x ↦ iteratedDeriv (k + 1) F x * normHermite (m'' + 1) x +
            Real.sqrt (2 * ((m'' + 1 : ℕ) : ℝ)) * (iteratedDeriv k F x * normHermite m'' x) from
          funext fun x ↦ by
            have hd1 := ((cd_iter hF_cd k).differentiable (by simp) x).hasDerivAt
            rw [← iteratedDeriv_succ] at hd1
            exact (hd1.mul (hasDerivAt_normHermite_succ m'' x)).deriv.trans (by ring)]
        exact (hF_int (k + 1) (m'' + 1)).add ((hF_int k m'').const_mul _)
    obtain ⟨ht, hb, _⟩ := tendsto_atTop_atBot_zero_of_integrable_deriv
      (((cd_iter hF_cd k).mul (hnh_cd m')).of_le le_top) (hF_int k m') hG_dint
    exact ⟨ht, hb⟩
  intro r; induction r with
  | zero => intro k m'; simp
  | succ r ih =>
    intro k m'
    let c : ℝ := Real.sqrt (2 * ((m' + 1 : ℕ) : ℝ))
    have hc0 : c ≠ 0 := by dsimp [c]; positivity
    have hda : ∀ x : ℝ, HasDerivAt (fun t ↦ iteratedDeriv k F t * normHermite (m' + 1) t)
        (iteratedDeriv (k + 1) F x * normHermite (m' + 1) x +
          c * (iteratedDeriv k F x * normHermite m' x)) x := fun x ↦ by
      have hd1 := ((cd_iter hF_cd k).differentiable (by simp) x).hasDerivAt
      rw [← iteratedDeriv_succ] at hd1
      exact (hd1.mul (hasDerivAt_normHermite_succ m' x)).congr_deriv (by dsimp [c]; ring)
    have hftc := integral_of_hasDerivAt_of_tendsto hda
      ((hF_int (k + 1) (m' + 1)).add ((hF_int k m').const_mul c))
      (hvan k (m' + 1)).2 (hvan k (m' + 1)).1
    rw [sub_self, integral_add (hF_int (k + 1) (m' + 1)) ((hF_int k m').const_mul c),
      integral_const_mul] at hftc
    have hstep : ∫ x : ℝ, iteratedDeriv k F x * normHermite m' x =
        -(Real.sqrt (2 * ((m' + 1 : ℕ) : ℝ)))⁻¹ *
          ∫ x : ℝ, iteratedDeriv (k + 1) F x * normHermite (m' + 1) x := by
      calc ∫ x : ℝ, iteratedDeriv k F x * normHermite m' x
          = c⁻¹ * (c * ∫ x : ℝ, iteratedDeriv k F x * normHermite m' x) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
        _ = c⁻¹ * -(∫ x : ℝ, iteratedDeriv (k + 1) F x * normHermite (m' + 1) x) := by
            rw [eq_neg_of_add_eq_zero_right hftc]
        _ = _ := by dsimp [c]; ring
    rw [hstep, ih (k + 1) (m' + 1), Finset.prod_range_succ']
    simp only [Nat.add_zero, pow_succ']
    have hidx : ∀ j : ℕ, m' + 1 + j + 1 = m' + (j + 1) + 1 := fun j ↦ by omega
    simp_rw [hidx, show k + 1 + r = k + (r + 1) by omega, show m' + 1 + r = m' + (r + 1) by omega]
    ring

/-- Leibniz expansion of $\frac{d^k}{dx^k}[v(x) e^{-x^2}]$ against physicist's Hermite
polynomials. -/
theorem leibniz_ntd_mul_exp (v : ℝ → ℝ) (hv : ContDiff ℝ ⊤ v) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ v t * Real.exp (-t ^ 2)) x =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv (k - i) v x *
          ((-1 : ℝ) ^ i * physHermite i x * Real.exp (-x ^ 2)) := by
  have he : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (-t ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_id.pow 2).neg
  rw [show (fun t : ℝ ↦ v t * Real.exp (-t ^ 2)) = fun t ↦ Real.exp (-t ^ 2) * v t from
      funext fun _ ↦ mul_comm _ _,
    iteratedDeriv_fun_mul (he.contDiffAt.of_le le_top) (hv.contDiffAt.of_le le_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
  have h2 : Real.exp (-x ^ 2) * Real.exp (x ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [physHermite_eq_rodrigues]
  have hrod : (-1 : ℝ) ^ i * ((-1 : ℝ) ^ i * Real.exp (x ^ 2) *
      iteratedDeriv i (fun t ↦ Real.exp (-t ^ 2)) x) * Real.exp (-x ^ 2) =
      iteratedDeriv i (fun t ↦ Real.exp (-t ^ 2)) x := by
    calc _ = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * (Real.exp (-x ^ 2) * Real.exp (x ^ 2)) *
          iteratedDeriv i (fun t ↦ Real.exp (-t ^ 2)) x := by ring
      _ = _ := by rw [h1, h2, one_mul, one_mul]
  rw [hrod]; ring

/-- Claim 1 integrability: for all `k m' : ℕ`,
$x \mapsto \frac{d^k}{dx^k}[v(y;\theta+\sqrt{2}x) e^{-x^2}] \overline{H}_{m'}(x)$ is $L^1$. -/
theorem claim1_integrable {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink τ : ℝ}
    (hLink : LinkAssumptions f cLink cTildeLink) (hτ_pos : 0 < τ)
    {θ : ℝ} (hθ : 2 * Real.sqrt 2 * max 1 |θ| ≤ τ) (y : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ nonlinearTargetDensity f τ y (θ + Real.sqrt 2 * x) *
      Real.exp (-x ^ 2)) ∧
      ∀ k m' : ℕ, Integrable (fun x : ℝ ↦ iteratedDeriv k
        (fun t ↦ nonlinearTargetDensity f τ y (θ + Real.sqrt 2 * t) * Real.exp (-t ^ 2)) x *
        normHermite m' x) volume := by
  have hcT : 0 < cTildeLink := hLink.cTildePos
  have hv_cd0 : ContDiff ℝ ⊤ (fun t ↦ nonlinearTargetDensity f τ y t) := by
    rw [show (fun t ↦ nonlinearTargetDensity f τ y t) =
      fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (t / τ)) ^ 2 / 2)) from
        funext fun t ↦ ntd_eq ..]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      (((contDiff_const.sub (hLink.smooth.comp (contDiff_id.div_const τ))).pow 2).div_const 2).neg)
  have hsmooth_v : ContDiff ℝ ⊤ (fun t ↦ nonlinearTargetDensity f τ y (θ + Real.sqrt 2 * t)) :=
    hv_cd0.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  refine ⟨hsmooth_v.mul (Real.contDiff_exp.comp (contDiff_id.pow 2).neg), fun k m' ↦ ?_⟩
  rw [show (fun x : ℝ ↦ iteratedDeriv k
        (fun t ↦ nonlinearTargetDensity f τ y (θ + Real.sqrt 2 * t) * Real.exp (-t ^ 2)) x *
      normHermite m' x) = fun x ↦ ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * iteratedDeriv (k - i)
        (fun t ↦ nonlinearTargetDensity f τ y (θ + Real.sqrt 2 * t)) x *
        ((-1 : ℝ) ^ i * physHermite i x * Real.exp (-x ^ 2) * normHermite m' x) from
    funext fun x ↦ by rw [leibniz_ntd_mul_exp _ hsmooth_v k x, Finset.sum_mul]; refine
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine integrable_finsetSum _ fun i hi ↦ ?_
  have hpsi_sq : Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction m' x ^ 2) volume :=
    (TauCeti.memLp_two_hermiteFunction m').integrable_sq
  have hpsi_i : Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction i x ^ 2) volume :=
    (TauCeti.memLp_two_hermiteFunction i).integrable_sq
  have hnh_cont : Continuous (normHermite m') := by
    rw [show normHermite m' = fun t ↦ TauCeti.hermiteFunction m' t * Real.exp (t ^ 2 / 2) from
      funext (nh_eq_hf_exp m')]
    exact (TauCeti.continuous_hermiteFunction m').mul (by fun_prop)
  have hph_cont : Continuous (physHermite i) :=
    continuous_const.mul ((Polynomial.hermite i).continuous_aeval.comp
      (continuous_id.mul continuous_const))
  have hmeas : Continuous (fun x : ℝ ↦ (k.choose i : ℝ) * iteratedDeriv (k - i)
      (fun t ↦ nonlinearTargetDensity f τ y (θ + Real.sqrt 2 * t)) x *
      ((-1 : ℝ) ^ i * physHermite i x * Real.exp (-x ^ 2) * normHermite m' x)) :=
    (continuous_const.mul (hsmooth_v.continuous_iteratedDeriv (k - i) (by simp))).mul
      (((continuous_const.mul hph_cont).mul (by fun_prop)).mul hnh_cont)
  rcases Nat.eq_zero_or_pos (k - i) with hm0 | hm1
  · let gi : ℝ := Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ i * (i ! : ℝ))
    have hgi_pos : 0 < gi := by dsimp only [gi]; positivity
    refine ((hpsi_i.add hpsi_sq).const_mul ((k.choose i : ℝ) * gi / 2)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hv_le : |iteratedDeriv (k - i)
        (fun t ↦ nonlinearTargetDensity f τ y (θ + Real.sqrt 2 * t)) x| ≤ 1 := by
      rw [hm0, iteratedDeriv_zero, ntd_eq, abs_mul,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))), abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith
        [Real.pi_gt_three]))) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
        (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    have hnh_prod : |(-1 : ℝ) ^ i * physHermite i x * Real.exp (-x ^ 2) * normHermite m' x| =
        gi * |TauCeti.hermiteFunction i x * TauCeti.hermiteFunction m' x| := by
      have hp : physHermite i x = gi * normHermite i x := by
        rw [normHermite_eq]; dsimp only [gi]; field_simp [hgi_pos.ne']
      have hexp : Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [show (-1 : ℝ) ^ i * physHermite i x * Real.exp (-x ^ 2) * normHermite m' x =
          (-1 : ℝ) ^ i * gi * ((normHermite i x * Real.exp (-(x ^ 2 / 2))) *
            (normHermite m' x * Real.exp (-(x ^ 2 / 2)))) by rw [hp, hexp]; ring,
        normHermite_mul_exp_eq_hermiteFunction, normHermite_mul_exp_eq_hermiteFunction,
        abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hgi_pos]
    have h2 : |TauCeti.hermiteFunction i x * TauCeti.hermiteFunction m' x| ≤
        (TauCeti.hermiteFunction i x ^ 2 + TauCeti.hermiteFunction m' x ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|TauCeti.hermiteFunction i x| -
        |TauCeti.hermiteFunction m' x|), sq_abs (TauCeti.hermiteFunction i x),
        sq_abs (TauCeti.hermiteFunction m' x)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hnh_prod]
    calc (k.choose i : ℝ) * |iteratedDeriv (k - i)
          (fun t ↦ nonlinearTargetDensity f τ y (θ + Real.sqrt 2 * t)) x| *
          (gi * |TauCeti.hermiteFunction i x * TauCeti.hermiteFunction m' x|)
        ≤ (k.choose i : ℝ) * 1 * (gi * ((TauCeti.hermiteFunction i x ^ 2 +
            TauCeti.hermiteFunction m' x ^ 2) / 2)) := by gcongr
      _ = ((k.choose i : ℝ) * gi / 2) * ((fun x ↦ TauCeti.hermiteFunction i x ^ 2) +
            fun x ↦ TauCeti.hermiteFunction m' x ^ 2) x := by dsimp only [Pi.add_apply]; ring
  · set m := k - i
    let S : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Icc 1 m,
      |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ))
    let S2 : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Icc 1 (2 * m),
      |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ))
    let C1 : ℝ := (Real.sqrt 2) ^ m * ((2 * cTildeLink) ^ m / τ ^ m) * (m ! : ℝ) * Real.exp m
    let Ki : ℝ := 2 * ((i ! : ℝ) / (((i / 2)! : ℕ) : ℝ)) * (2 * Real.sqrt (3 * 2)) ^ i
    have hlink_int : Integrable (fun x : ℝ ↦ S2 x ^ (2 * m) * Real.exp (-(x ^ 2 / 2))) volume :=
      ((hLink.derivIntegrable (2 * m) θ τ (by omega) hθ).const_mul
        (Real.sqrt (2 * Real.pi))).congr (ae_of_all _ fun t ↦ by
        dsimp only [S2]; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne'])
    have hexp4 : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 4))) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).congr
        (ae_of_all _ fun x ↦ by dsimp only; congr 1; ring)
    refine ((((hlink_int.add hpsi_sq).div_const 2).add hexp4).const_mul
        ((k.choose i : ℝ) * C1 * Ki)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hv_bd : |iteratedDeriv m
        (fun t ↦ nonlinearTargetDensity f τ y (θ + Real.sqrt 2 * t)) x| ≤ C1 * (S x ^ m + 1) := by
      have haff := iteratedDeriv_comp_affine hv_cd0 m (Real.sqrt 2) θ x
      simp only [add_comm _ θ] at haff
      have hbd := aux_derivative_bound_nonlinear hLink.smooth hcT hτ_pos hm1 y (θ + Real.sqrt 2 * x)
      have hexp1 : Real.exp (-(((f ((θ + Real.sqrt 2 * x) / τ) - y) / Real.sqrt 2) ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hmax : max (S x ^ m) 1 ≤ S x ^ m + 1 := max_le (le_add_of_nonneg_right zero_le_one)
        (le_add_of_nonneg_left (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _))
      have hbd' : |iteratedDeriv m (fun t ↦ nonlinearTargetDensity f τ y t) (θ + Real.sqrt 2 * x)| ≤
          1 * ((2 * cTildeLink) ^ m / τ ^ m) * (m ! : ℝ) * Real.exp m * (S x ^ m + 1) := by
        refine hbd.trans ?_; gcongr
      rw [haff, abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg 2) m)]
      exact (mul_le_mul_of_nonneg_left hbd' (by positivity)).trans_eq (by dsimp only [C1]; ring)
    have hnh_bd : |(-1 : ℝ) ^ i * physHermite i x * Real.exp (-x ^ 2) * normHermite m' x| ≤
        Ki * Real.exp (-(x ^ 2 / 4)) * |TauCeti.hermiteFunction m' x| := by
      have hherm_bd := abs_physHermite_mul_exp_div_le i (by norm_num : (1 : ℝ) ≤ 2) x
      have hexp_s : Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / (2 * 2))) *
          Real.exp (-(x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [show (-1 : ℝ) ^ i * physHermite i x * Real.exp (-x ^ 2) * normHermite m' x =
          (-1 : ℝ) ^ i * (physHermite i x * Real.exp (-(x ^ 2 / (2 * 2)))) *
          Real.exp (-(x ^ 2 / 4)) * (normHermite m' x * Real.exp (-(x ^ 2 / 2))) by
          rw [hexp_s]; ring, normHermite_mul_exp_eq_hermiteFunction, abs_mul, abs_mul, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_pos (Real.exp_pos _)]
      gcongr
    have ham : (S x ^ m * Real.exp (-(x ^ 2 / 4))) * |TauCeti.hermiteFunction m' x| ≤
        (S2 x ^ (2 * m) * Real.exp (-(x ^ 2 / 2)) + TauCeti.hermiteFunction m' x ^ 2) / 2 := by
      have hS_le : S x ^ (2 * m) ≤ S2 x ^ (2 * m) := pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (by omega)) fun _ _ _ ↦ by positivity) (2 * m)
      have h1 : (S x ^ m * Real.exp (-(x ^ 2 / 4))) ^ 2 =
          S x ^ (2 * m) * Real.exp (-(x ^ 2 / 2)) := by
        rw [mul_pow, ← pow_mul, mul_comm m 2, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      nlinarith [sq_nonneg (S x ^ m * Real.exp (-(x ^ 2 / 4)) - |TauCeti.hermiteFunction m' x|),
        sq_abs (TauCeti.hermiteFunction m' x), hS_le, h1, Real.exp_pos (-(x ^ 2 / 2))]
    have hpsi1 : |TauCeti.hermiteFunction m' x| ≤ 1 := Real.abs_hermiteFunction_le_one m' x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (k.choose i : ℝ) * |iteratedDeriv m
          (fun t ↦ nonlinearTargetDensity f τ y (θ + Real.sqrt 2 * t)) x| *
          |(-1 : ℝ) ^ i * physHermite i x * Real.exp (-x ^ 2) * normHermite m' x|
        ≤ (k.choose i : ℝ) * (C1 * (S x ^ m + 1)) *
            (Ki * Real.exp (-(x ^ 2 / 4)) * |TauCeti.hermiteFunction m' x|) := by gcongr
      _ = (k.choose i : ℝ) * C1 * Ki * ((S x ^ m * Real.exp (-(x ^ 2 / 4))) *
            |TauCeti.hermiteFunction m' x| + Real.exp (-(x ^ 2 / 4)) *
            |TauCeti.hermiteFunction m' x|) := by ring
      _ ≤ (k.choose i : ℝ) * C1 * Ki * ((S2 x ^ (2 * m) * Real.exp (-(x ^ 2 / 2)) +
            TauCeti.hermiteFunction m' x ^ 2) / 2 + Real.exp (-(x ^ 2 / 4))) := by
          gcongr; simpa only [mul_one] using mul_le_mul_of_nonneg_left hpsi1 (Real.exp_pos _).le
      _ = _ := rfl

end Papers.arxiv_2510_07250
