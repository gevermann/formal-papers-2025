module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song, "A
   Framework for Covariate-Adjusted Bivariate Causal Discovery", arXiv:2502.10317 (v1),
   https://arxiv.org/abs/2502.10317. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_10317.Estimation

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Density

/-!
# Nadaraya–Watson Kernel Conditional Density Consistency and End-to-End Entropy Theorems

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of uniform
strong consistency and boundary-safe density bounds for the Nadaraya–Watson kernel conditional
density estimator, closing the consistency gap between Assumptions 2–6 and Theorem 1 in
`Papers.arxiv_2502_10317.Estimation`.
-/

public section
open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology
noncomputable section
namespace Papers.arxiv_2502_10317

/-! ### 1. Nadaraya–Watson KCDE Definitions and Bridge to `kcdeLoss` -/

/-- Joint kernel density numerator `(I.card : ℝ)⁻¹ * ∑ i ∈ I, K_b(X_i - x) W_h(Z_i - z)` on
index subset `I : Finset ℕ`. -/
@[expose] def nwJointDensity (K W : ℝ → ℝ) (b h : ℝ) (I : Finset ℕ) (X Z : ℕ → ℝ) (x z : ℝ) : ℝ :=
  (I.card : ℝ)⁻¹ * ∑ i ∈ I, scaledKernel K b (X i - x) * scaledKernel W h (Z i - z)

theorem nwJointDensity_def (K W : ℝ → ℝ) (b h : ℝ) (I : Finset ℕ) (X Z : ℕ → ℝ) (x z : ℝ) :
    nwJointDensity K W b h I X Z x z =
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, scaledKernel K b (X i - x) * scaledKernel W h (Z i - z) := rfl

@[simp, grind =] theorem nwJointDensity_apply (K W : ℝ → ℝ) (b h : ℝ) (I : Finset ℕ) (X Z : ℕ → ℝ)
    (x z : ℝ) : nwJointDensity K W b h I X Z x z =
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, scaledKernel K b (X i - x) * scaledKernel W h (Z i - z) := rfl

/-- Marginal kernel density denominator `(I.card : ℝ)⁻¹ * ∑ i ∈ I, W_h(Z_i - z)` on
index subset `I : Finset ℕ`. -/
@[expose] def nwMarginalDensity (W : ℝ → ℝ) (h : ℝ) (I : Finset ℕ) (Z : ℕ → ℝ) (z : ℝ) : ℝ :=
  (I.card : ℝ)⁻¹ * ∑ i ∈ I, scaledKernel W h (Z i - z)

theorem nwMarginalDensity_def (W : ℝ → ℝ) (h : ℝ) (I : Finset ℕ) (Z : ℕ → ℝ) (z : ℝ) :
    nwMarginalDensity W h I Z z = (I.card : ℝ)⁻¹ * ∑ i ∈ I, scaledKernel W h (Z i - z) := rfl

@[simp, grind =] theorem nwMarginalDensity_apply (W : ℝ → ℝ) (h : ℝ) (I : Finset ℕ) (Z : ℕ → ℝ)
    (z : ℝ) :
    nwMarginalDensity W h I Z z = (I.card : ℝ)⁻¹ * ∑ i ∈ I, scaledKernel W h (Z i - z) := rfl

/-- Nadaraya–Watson kernel conditional density estimator
`nwJointDensity K W b h I X Z x z / nwMarginalDensity W h I Z z`. -/
@[expose] def nwCondDensity (K W : ℝ → ℝ) (b h : ℝ) (I : Finset ℕ) (X Z : ℕ → ℝ) (x z : ℝ) : ℝ :=
  nwJointDensity K W b h I X Z x z / nwMarginalDensity W h I Z z

theorem nwCondDensity_def (K W : ℝ → ℝ) (b h : ℝ) (I : Finset ℕ) (X Z : ℕ → ℝ) (x z : ℝ) :
    nwCondDensity K W b h I X Z x z =
      nwJointDensity K W b h I X Z x z / nwMarginalDensity W h I Z z := rfl

@[simp, grind =] theorem nwCondDensity_apply (K W : ℝ → ℝ) (b h : ℝ) (I : Finset ℕ) (X Z : ℕ → ℝ)
    (x z : ℝ) : nwCondDensity K W b h I X Z x z =
      nwJointDensity K W b h I X Z x z / nwMarginalDensity W h I Z z := rfl

theorem nwCondDensity_nonneg {K W : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (hW : ∀ u, 0 ≤ W u)
    {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (I : Finset ℕ) (X Z : ℕ → ℝ) (x z : ℝ) :
    0 ≤ nwCondDensity K W b h I X Z x z := by
  rw [nwCondDensity_def, nwJointDensity_def, nwMarginalDensity_def]
  refine div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (scaledKernel_nonneg hK hb.le _)
      (scaledKernel_nonneg hW hh.le _)))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ scaledKernel_nonneg hW hh.le _))

/-- Over `Finset.range m` (`m ≥ 1`), `nwCondDensity` equals `kcdeAtZero` at the exact
local-constant minimizer of `kcdeLoss` from `kcdeAtZero_intercept_minimizer_eq_nadarayaWatson`. -/
theorem nwCondDensity_range_eq_kcdeAtZero (K W : ℝ → ℝ) (b h : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (X Z : ℕ → ℝ) (x z : ℝ)
    (hSW : 0 < ∑ i : Fin m, h⁻¹ * W (h⁻¹ • (Z i - z)))
    (hSKW : 0 < ∑ i : Fin m, scaledKernel K b (X i - x) * (h⁻¹ * W (h⁻¹ • (Z i - z)))) :
    nwCondDensity K W b h (Finset.range m) X Z x z =
      kcdeAtZero (log ((∑ i : Fin m, scaledKernel K b (X i - x) * (h⁻¹ * W (h⁻¹ • (Z i - z)))) /
        (∑ i : Fin m, h⁻¹ * W (h⁻¹ • (Z i - z))))) (0 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmin := kcdeAtZero_intercept_minimizer_eq_nadarayaWatson K W b h
    (fun i : Fin m ↦ X i) (fun i : Fin m ↦ Z i) z x hSW hSKW
  dsimp only at hmin
  rw [hmin, nwCondDensity_def, nwJointDensity_def, nwMarginalDensity_def, Finset.card_range,
    mul_div_mul_left _ _ (inv_ne_zero hm_pos.ne'), ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [scaledKernel_apply W, smul_eq_mul, div_eq_inv_mul, mul_comm h⁻¹]
  · rw [scaledKernel_apply W, smul_eq_mul, div_eq_inv_mul, mul_comm h⁻¹]

/-! ### 2. Bandwidth Summability and Concrete MSE-Optimal Witness -/

/-- Strong-consistency bandwidth pair predicate: `IsAdmissibleBandwidthPair b h` strengthened
with sub-Gaussian exponential tail summability for the marginal denominator (`m * h_m^2`) and
uniform joint numerator (`(b_m^2 * h_m)⁻¹ * exp(-c * m * b_m^2 * h_m^2)`). -/
@[expose] def IsStronglyConsistentBandwidthPair (b h : ℕ → ℝ) : Prop :=
  IsAdmissibleBandwidthPair b h ∧
    (∀ c > 0, Summable (fun m : ℕ ↦ exp (-c * (m : ℝ) * (h m) ^ 2))) ∧
    (∀ c > 0, Summable (fun m : ℕ ↦
      ((b m) ^ 2 * h m)⁻¹ * exp (-c * (m : ℝ) * (b m) ^ 2 * (h m) ^ 2)))

theorem isStronglyConsistentBandwidthPair_def (b h : ℕ → ℝ) :
    IsStronglyConsistentBandwidthPair b h ↔
      IsAdmissibleBandwidthPair b h ∧
        (∀ c > 0, Summable (fun m : ℕ ↦ exp (-c * (m : ℝ) * (h m) ^ 2))) ∧
        (∀ c > 0, Summable (fun m : ℕ ↦
          ((b m) ^ 2 * h m)⁻¹ * exp (-c * (m : ℝ) * (b m) ^ 2 * (h m) ^ 2))) := Iff.rfl

@[simp, grind =] theorem isStronglyConsistentBandwidthPair_iff {b h : ℕ → ℝ} :
    IsStronglyConsistentBandwidthPair b h ↔
      IsAdmissibleBandwidthPair b h ∧
        (∀ c > 0, Summable (fun m : ℕ ↦ exp (-c * (m : ℝ) * (h m) ^ 2))) ∧
        (∀ c > 0, Summable (fun m : ℕ ↦
          ((b m) ^ 2 * h m)⁻¹ * exp (-c * (m : ℝ) * (b m) ^ 2 * (h m) ^ 2))) := Iff.rfl

private lemma summable_inv_nat_add_one_sq :
    Summable (fun m : ℕ ↦ (((m : ℝ) + 1) ^ 2)⁻¹) := by
  have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have h3 := (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr h2
  simpa only [Nat.cast_add, Nat.cast_one] using h3

private lemma rpow_neg_one_fifth_sq (x : ℝ) (hx : 0 < x) :
    (x ^ (-(1 / 5 : ℝ))) ^ 2 = x ^ (-(2 / 5 : ℝ)) := by
  rw [← Real.rpow_mul_natCast hx.le]
  congr 1; push_cast; norm_num

private lemma rpow_neg_one_fifth_cube (x : ℝ) (hx : 0 < x) :
    (x ^ (-(1 / 5 : ℝ))) ^ 2 * x ^ (-(1 / 5 : ℝ)) = x ^ (-(3 / 5 : ℝ)) := by
  rw [rpow_neg_one_fifth_sq x hx, ← Real.rpow_add hx]
  congr 1; norm_num

private lemma rpow_neg_one_fifth_four (x : ℝ) (hx : 0 < x) :
    (x ^ (-(1 / 5 : ℝ))) ^ 2 * (x ^ (-(1 / 5 : ℝ))) ^ 2 = x ^ (-(4 / 5 : ℝ)) := by
  rw [rpow_neg_one_fifth_sq x hx, ← Real.rpow_add hx]
  congr 1; norm_num

private lemma exp_neg_le_factorial_div {y : ℝ} (hy : 0 < y) (k : ℕ) :
    exp (-y) ≤ (Nat.factorial k : ℝ) / y ^ k := by
  have h1 : y ^ k / (Nat.factorial k : ℝ) ≤ exp y := Real.pow_div_factorial_le_exp y hy.le k
  have hk : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hyk : 0 < y ^ k := pow_pos hy k
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (exp_pos y) hyk, one_mul, mul_comm]
  exact (div_le_iff₀ hk).mp h1

/-- Concrete MSE-optimal bandwidth witness `b m = h m = (m + 1) ^ (-1/5)` satisfies
`IsStronglyConsistentBandwidthPair`. -/
theorem isStronglyConsistentBandwidthPair_inv_rpow_five :
    IsStronglyConsistentBandwidthPair
      (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(1 / 5 : ℝ)))
      (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(1 / 5 : ℝ))) := by
  set h : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ (-(1 / 5 : ℝ))
  refine ⟨isAdmissibleBandwidthPair_inv_rpow_five, ?_, ?_⟩
  · intro c hc
    refine Summable.of_norm_bounded_eventually_nat
      (summable_inv_nat_add_one_sq.const_smul ((Nat.factorial 15 : ℝ) / (c / 2) ^ 15)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm_ge : (1 / 2 : ℝ) * ((m : ℝ) + 1) ≤ (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      linarith
    have h_arg : (c / 2) * ((m : ℝ) + 1) ^ (3 / 5 : ℝ) ≤ c * (m : ℝ) * (h m) ^ 2 := by
      have h_eq : ((m : ℝ) + 1) ^ (3 / 5 : ℝ) = ((m : ℝ) + 1) * (h m) ^ 2 := by
        dsimp only [h]; rw [rpow_neg_one_fifth_sq _ hm1]
        nth_rw 2 [← Real.rpow_one ((m : ℝ) + 1)]
        rw [← Real.rpow_add hm1]; congr 1; norm_num
      rw [h_eq]
      calc (c / 2) * (((m : ℝ) + 1) * (h m) ^ 2)
          = c * ((1 / 2 : ℝ) * ((m : ℝ) + 1)) * (h m) ^ 2 := by ring
        _ ≤ c * (m : ℝ) * (h m) ^ 2 := by gcongr
    have hy_pos : 0 < (c / 2) * ((m : ℝ) + 1) ^ (3 / 5 : ℝ) := by positivity
    have hexp : exp (-c * (m : ℝ) * (h m) ^ 2) ≤
        exp (-((c / 2) * ((m : ℝ) + 1) ^ (3 / 5 : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hfac := exp_neg_le_factorial_div hy_pos 15
    have hpow : (((c / 2) * ((m : ℝ) + 1) ^ (3 / 5 : ℝ)) ^ 15) =
        (c / 2) ^ 15 * ((m : ℝ) + 1) ^ 9 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hm1.le]
      rw [show (3 / 5 : ℝ) * (15 : ℕ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hdom : ((Nat.factorial 15 : ℝ) / ((c / 2) ^ 15 * ((m : ℝ) + 1) ^ 9)) ≤
        ((Nat.factorial 15 : ℝ) / (c / 2) ^ 15) * (((m : ℝ) + 1) ^ 2)⁻¹ := by
      have hm_one : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
      have h9 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 9 :=
        pow_le_pow_right₀ hm_one (by norm_num)
      have hc15 : 0 < (c / 2) ^ 15 := by positivity
      have hconst : (0 : ℝ) ≤ (Nat.factorial 15 : ℝ) / (c / 2) ^ 15 := by positivity
      rw [div_mul_eq_div_div, div_eq_mul_inv _ (((m : ℝ) + 1) ^ 9)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h9) hconst
    rw [Real.norm_of_nonneg (exp_pos _).le, smul_eq_mul]
    exact hexp.trans (hfac.trans ((le_of_eq (by rw [hpow])).trans hdom))
  · intro c hc
    refine Summable.of_norm_bounded_eventually_nat
      (summable_inv_nat_add_one_sq.const_smul ((Nat.factorial 15 : ℝ) / (c / 2) ^ 15)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm_ge : (1 / 2 : ℝ) * ((m : ℝ) + 1) ≤ (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      linarith
    have hcube : (h m) ^ 2 * h m = ((m : ℝ) + 1) ^ (-(3 / 5 : ℝ)) :=
      rpow_neg_one_fifth_cube _ hm1
    have hfour : (h m) ^ 2 * (h m) ^ 2 = ((m : ℝ) + 1) ^ (-(4 / 5 : ℝ)) :=
      rpow_neg_one_fifth_four _ hm1
    have hinv_cube : ((h m) ^ 2 * h m)⁻¹ = ((m : ℝ) + 1) ^ (3 / 5 : ℝ) := by
      rw [hcube, ← Real.rpow_neg hm1.le, neg_neg]
    have h_arg : (c / 2) * ((m : ℝ) + 1) ^ (1 / 5 : ℝ) ≤
        c * (m : ℝ) * (h m) ^ 2 * (h m) ^ 2 := by
      have h_eq : ((m : ℝ) + 1) ^ (1 / 5 : ℝ) = ((m : ℝ) + 1) * ((h m) ^ 2 * (h m) ^ 2) := by
        rw [hfour]; nth_rw 2 [← Real.rpow_one ((m : ℝ) + 1)]
        rw [← Real.rpow_add hm1]; congr 1; norm_num
      rw [h_eq]
      calc (c / 2) * (((m : ℝ) + 1) * ((h m) ^ 2 * (h m) ^ 2))
          = c * ((1 / 2 : ℝ) * ((m : ℝ) + 1)) * ((h m) ^ 2 * (h m) ^ 2) := by ring
        _ ≤ c * (m : ℝ) * (h m) ^ 2 * (h m) ^ 2 := by
            have hnn : 0 ≤ (h m) ^ 2 * (h m) ^ 2 := by positivity
            have h1 := mul_le_mul_of_nonneg_left hm_ge hc.le
            have h2 := mul_le_mul_of_nonneg_right h1 hnn
            linarith
    have hy_pos : 0 < (c / 2) * ((m : ℝ) + 1) ^ (1 / 5 : ℝ) := by positivity
    have hexp : exp (-c * (m : ℝ) * (h m) ^ 2 * (h m) ^ 2) ≤
        exp (-((c / 2) * ((m : ℝ) + 1) ^ (1 / 5 : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hfac := exp_neg_le_factorial_div hy_pos 15
    have hpow : (((c / 2) * ((m : ℝ) + 1) ^ (1 / 5 : ℝ)) ^ 15) =
        (c / 2) ^ 15 * ((m : ℝ) + 1) ^ 3 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hm1.le]
      rw [show (1 / 5 : ℝ) * (15 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpre : ((m : ℝ) + 1) ^ (3 / 5 : ℝ) ≤ ((m : ℝ) + 1) := by
      have hm_one : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
      calc ((m : ℝ) + 1) ^ (3 / 5 : ℝ) ≤ ((m : ℝ) + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm_one (by norm_num)
        _ = (m : ℝ) + 1 := Real.rpow_one _
    have hterm_nonneg : 0 ≤ ((h m) ^ 2 * h m)⁻¹ * exp (-c * (m : ℝ) * (h m) ^ 2 * (h m) ^ 2) := by
      positivity
    rw [Real.norm_of_nonneg hterm_nonneg, smul_eq_mul]
    calc ((h m) ^ 2 * h m)⁻¹ * exp (-c * (m : ℝ) * (h m) ^ 2 * (h m) ^ 2)
        ≤ ((m : ℝ) + 1) ^ (3 / 5 : ℝ) *
            ((Nat.factorial 15 : ℝ) / ((c / 2) ^ 15 * ((m : ℝ) + 1) ^ 3)) := by
          rw [hinv_cube]
          exact mul_le_mul_of_nonneg_left (hexp.trans (hfac.trans (le_of_eq (by rw [hpow]))))
            (by positivity)
      _ ≤ ((m : ℝ) + 1) * ((Nat.factorial 15 : ℝ) / ((c / 2) ^ 15 * ((m : ℝ) + 1) ^ 3)) :=
          mul_le_mul_of_nonneg_right hpre (by positivity)
      _ = ((Nat.factorial 15 : ℝ) / (c / 2) ^ 15) * (((m : ℝ) + 1) ^ 2)⁻¹ := by
          have hm_ne : (m : ℝ) + 1 ≠ 0 := hm1.ne'
          field_simp [hm_ne]

/-! ### 3. Hoeffding + Borel–Cantelli Concentration on Shifted Splits `Finset.Ico` -/

private lemma measure_abs_sub_integral_ge_le_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY_ind : iIndepFun Y μ)
    (hY_meas : ∀ k, Measurable (Y k)) {M : ℝ} (hM : 0 < M)
    (hY_bdd : ∀ k ω, Y k ω ∈ Set.Icc (0 : ℝ) M) (I : Finset ℕ) (hI_ne : I.Nonempty)
    {E : ℝ} (hmean : ∀ k ∈ I, ∫ ω, Y k ω ∂μ = E) {ε : ℝ} (hε : 0 ≤ ε) :
    μ {ω | ε ≤ |(I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E|} ≤
      ENNReal.ofReal (2 * exp (-2 * (I.card : ℝ) * ε ^ 2 / M ^ 2)) := by
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_ne.card_pos
  let Zp : ℕ → Ω → ℝ := fun k ω ↦ Y k ω - ∫ ω', Y k ω' ∂μ
  let Zn : ℕ → Ω → ℝ := fun k ω ↦ -(Y k ω - ∫ ω', Y k ω' ∂μ)
  have hsub_p : ∀ k, HasSubgaussianMGF (Zp k) ((‖M - 0‖₊ / 2) ^ 2) μ := fun k ↦
    hasSubgaussianMGF_of_mem_Icc (hY_meas k).aemeasurable (ae_of_all _ fun ω ↦ hY_bdd k ω)
  have hsub_n : ∀ k, HasSubgaussianMGF (Zn k) ((‖M - 0‖₊ / 2) ^ 2) μ :=
    fun k ↦ (hsub_p k).neg
  have hind_p : iIndepFun Zp μ :=
    hY_ind.comp (fun k y ↦ y - ∫ ω', Y k ω' ∂μ) (fun k ↦ measurable_id.sub measurable_const)
  have hind_n : iIndepFun Zn μ :=
    hind_p.comp (fun _ y ↦ -y) (fun _ ↦ measurable_neg)
  have hp_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_p
    (s := I) (fun k _ ↦ hsub_p k) (mul_nonneg hcard_pos.le hε)
  have hn_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_n
    (s := I) (fun k _ ↦ hsub_n k) (mul_nonneg hcard_pos.le hε)
  have hsum_coe : (∑ _k ∈ I, (((‖M - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
      (I.card : ℝ) * (M / 2) ^ 2 := by
    simp [Finset.sum_const, sub_zero, Real.norm_of_nonneg hM.le]
  have htail_eq : -((I.card : ℝ) * ε) ^ 2 /
      (2 * ∑ _k ∈ I, (((‖M - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
      -2 * (I.card : ℝ) * ε ^ 2 / M ^ 2 := by
    rw [hsum_coe]
    field_simp [hcard_pos.ne', hM.ne']
  have hp_set : {ω | ε ≤ (I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E} =
      {ω | (I.card : ℝ) * ε ≤ ∑ k ∈ I, Zp k ω} := by
    ext ω
    have hsum : ∑ k ∈ I, Zp k ω = (∑ k ∈ I, Y k ω) - (I.card : ℝ) * E := by
      calc ∑ k ∈ I, (Y k ω - ∫ ω', Y k ω' ∂μ)
          = ∑ k ∈ I, (Y k ω - E) := Finset.sum_congr rfl fun k hk ↦ by rw [hmean k hk]
        _ = (∑ k ∈ I, Y k ω) - (∑ _k ∈ I, E) :=
            Finset.sum_sub_distrib (fun k ↦ Y k ω) (fun _ ↦ E)
        _ = (∑ k ∈ I, Y k ω) - (I.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
    simp only [Set.mem_ofPred_eq]
    rw [hsum, ← le_mul_inv_iff₀' hcard_pos]
    have heq : ((∑ k ∈ I, Y k ω) - (I.card : ℝ) * E) * (I.card : ℝ)⁻¹ =
        (I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E := by
      field_simp [hcard_pos.ne']
    rw [heq]
  have hn_set : {ω | ε ≤ -((I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E)} =
      {ω | (I.card : ℝ) * ε ≤ ∑ k ∈ I, Zn k ω} := by
    ext ω
    have hsum : ∑ k ∈ I, Zn k ω = -((∑ k ∈ I, Y k ω) - (I.card : ℝ) * E) := by
      have hsum_p : ∑ k ∈ I, Zp k ω = (∑ k ∈ I, Y k ω) - (I.card : ℝ) * E := by
        calc ∑ k ∈ I, (Y k ω - ∫ ω', Y k ω' ∂μ)
            = ∑ k ∈ I, (Y k ω - E) := Finset.sum_congr rfl fun k hk ↦ by rw [hmean k hk]
          _ = (∑ k ∈ I, Y k ω) - (∑ _k ∈ I, E) :=
              Finset.sum_sub_distrib (fun k ↦ Y k ω) (fun _ ↦ E)
          _ = (∑ k ∈ I, Y k ω) - (I.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hsum_p]; simp only [Zn, Zp, Finset.sum_neg_distrib]
    simp only [Set.mem_ofPred_eq]
    rw [hsum]
    constructor <;> intro h
    · have := mul_le_mul_of_nonneg_left h hcard_pos.le
      have heq : (I.card : ℝ) * (-((I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E)) =
          -((∑ k ∈ I, Y k ω) - (I.card : ℝ) * E) := by
        field_simp [hcard_pos.ne']
      linarith
    · have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hcard_pos.le)
      have heq : (I.card : ℝ)⁻¹ * (-((∑ k ∈ I, Y k ω) - (I.card : ℝ) * E)) =
          -((I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E) := by
        field_simp [hcard_pos.ne']
      have heq2 : (I.card : ℝ)⁻¹ * ((I.card : ℝ) * ε) = ε := by field_simp [hcard_pos.ne']
      linarith
  have hpos_le : μ.real {ω | ε ≤ (I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E} ≤
      exp (-2 * (I.card : ℝ) * ε ^ 2 / M ^ 2) := by
    rw [hp_set]; simpa only [NNReal.coe_sum, htail_eq] using hp_tail
  have hneg_le : μ.real {ω | ε ≤ -((I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E)} ≤
      exp (-2 * (I.card : ℝ) * ε ^ 2 / M ^ 2) := by
    rw [hn_set]; simpa only [NNReal.coe_sum, htail_eq] using hn_tail
  have hsub_set : {ω | ε ≤ |(I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E|} ⊆
      {ω | ε ≤ (I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E} ∪
      {ω | ε ≤ -((I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E)} := by
    intro ω hω
    rcases le_total 0 ((I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E) with hnn | hnp
    · left; simpa only [Set.mem_ofPred_eq, abs_of_nonneg hnn] using hω
    · right; simpa only [Set.mem_ofPred_eq, abs_of_nonpos hnp] using hω
  have hreal_le : μ.real {ω | ε ≤ |(I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E|} ≤
      2 * exp (-2 * (I.card : ℝ) * ε ^ 2 / M ^ 2) := by
    calc μ.real {ω | ε ≤ |(I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E|}
        ≤ μ.real ({ω | ε ≤ (I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E} ∪
            {ω | ε ≤ -((I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E)}) :=
          measureReal_mono hsub_set
      _ ≤ μ.real {ω | ε ≤ (I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E} +
            μ.real {ω | ε ≤ -((I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E)} :=
          measureReal_union_le _ _
      _ ≤ exp (-2 * (I.card : ℝ) * ε ^ 2 / M ^ 2) +
            exp (-2 * (I.card : ℝ) * ε ^ 2 / M ^ 2) := add_le_add hpos_le hneg_le
      _ = 2 * exp (-2 * (I.card : ℝ) * ε ^ 2 / M ^ 2) := by ring
  rw [← ofReal_measureReal (s := {ω | ε ≤ |(I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E|})]
  exact ENNReal.ofReal_le_ofReal hreal_le

private lemma summable_ennreal_ofReal_of_summable {f : ℕ → ℝ} (hf_nn : ∀ m, 0 ≤ f m)
    (hf : Summable f) : (∑' m, ENNReal.ofReal (f m)) ≠ ∞ := by
  let g : ℕ → ℝ≥0 := fun m ↦ ⟨f m, hf_nn m⟩
  have h1 : Summable g := NNReal.summable_coe.mp hf
  have h2 : (∑' m, (g m : ℝ≥0∞)) ≠ ∞ := ENNReal.tsum_coe_ne_top_iff_summable.mpr h1
  have h3 : (fun m ↦ ENNReal.ofReal (f m)) = fun m ↦ (g m : ℝ≥0∞) := by
    ext m; exact ENNReal.ofReal_coe_nnreal (p := g m)
  rw [h3]
  exact h2

private lemma integral_withDensity_real_mul {g f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) :
    ∫ y, g y ∂(volume.withDensity fun w ↦ ENNReal.ofReal (f w)) = ∫ y, f y * g y := by
  rw [TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable (ae_of_all _ hf_nn)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ smul_eq_mul _ _)

private lemma prod_integral_withDensity_real_mul {g f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ p, 0 ≤ f p) :
    ∫ p, g p ∂((volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (f p)) =
      ∫ p, f p * g p ∂(volume.prod volume) := by
  rw [TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable (ae_of_all _ hf_nn)]
  exact integral_congr_ae (ae_of_all _ fun p ↦ smul_eq_mul _ _)

private lemma scaledKernel_mem_Icc {K : ℝ → ℝ} (hK_nn : ∀ u, 0 ≤ K u) {M_K : ℝ}
    (hK_le : ∀ u, K u ≤ M_K) {b : ℝ} (hb : 0 < b) (u : ℝ) :
    scaledKernel K b u ∈ Set.Icc (0 : ℝ) (M_K / b) :=
  ⟨scaledKernel_nonneg hK_nn hb.le u, by
    rw [scaledKernel_apply, div_eq_inv_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hK_le _) (inv_nonneg.mpr hb.le)⟩

private lemma integral_scaledKernel_sub_mul_eq {W f_Z : ℝ → ℝ} (hW_sym : ∀ u, W (-u) = W u)
    {h : ℝ} (hh : 0 < h) (z : ℝ) :
    ∫ y, scaledKernel W h (y - z) * f_Z y = ∫ u, W u * f_Z (z - h * u) := by
  have h1 : (fun y ↦ scaledKernel W h (y - z) * f_Z y) =
      fun y ↦ h⁻¹ * (W ((z - y) / h) * f_Z y) := by
    ext y; rw [scaledKernel_apply, ← neg_sub z y, neg_div, hW_sym, mul_assoc]
  have h2 : ∫ y, W ((z - y) / h) * f_Z y = ∫ v, W (v / h) * f_Z (z - v) := by
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun y ↦ W ((z - y) / h) * f_Z y) volume z).symm
  have h3 : (fun v ↦ W (v / h) * f_Z (z - v)) =
      fun v ↦ (fun u ↦ W u * f_Z (z - h * u)) (v / h) :=
    funext fun v ↦ by dsimp only; rw [mul_div_cancel₀ _ hh.ne']
  rw [h1, integral_const_mul, h2, h3,
    Measure.integral_comp_div (fun u ↦ W u * f_Z (z - h * u)) h, abs_of_pos hh,
    smul_eq_mul, inv_mul_cancel_left₀ hh.ne']

/-- Almost-sure convergence of the shifted-split Nadaraya–Watson marginal density denominator
`nwMarginalDensity W (h m) (Finset.Ico (offset m) (offset m + m)) (fun k ↦ Z k ω) z → f_Z z`. -/
theorem tendsto_nwMarginalDensity_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (offset : ℕ → ℕ) {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k))
    (hZ_indep : iIndepFun Z μ) {f_Z : ℝ → ℝ} (hfZ_meas : Measurable f_Z)
    (hfZ_nn : ∀ w, 0 ≤ f_Z w)
    {M_fZ : ℝ} (hfZ_le : ∀ w, f_Z w ≤ M_fZ)
    (hZ_law : ∀ k, μ.map (Z k) = volume.withDensity fun w ↦ ENNReal.ofReal (f_Z w))
    {z : ℝ} (hfZ_cont : ContinuousAt f_Z z)
    {W : ℝ → ℝ} (hW_meas : Measurable W) (hW_kern : IsDensityKernel W)
    (hW_sym : ∀ u, W (-u) = W u)
    {M_W : ℝ} (hM_W : 0 < M_W) (hW_le : ∀ u, W u ≤ M_W)
    {h : ℕ → ℝ} (hh_pos : ∀ m, 0 < h m) (hh_zero : Tendsto h atTop (𝓝 0))
    (hh_sum : ∀ c > 0, Summable (fun m : ℕ ↦ exp (-c * (m : ℝ) * (h m) ^ 2))) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun m ↦ nwMarginalDensity W (h m) (Finset.Ico (offset m) (offset m + m))
        (fun k ↦ Z k ω) z) atTop (𝓝 (f_Z z)) := by
  have : IsProbabilityMeasure μ := hZ_indep.isProbabilityMeasure
  let E : ℕ → ℝ := fun m ↦ ∫ u, W u * f_Z (z - h m * u)
  have hbias : Tendsto E atTop (𝓝 (f_Z z)) := by
    have habs : ∀ y, |f_Z y| ≤ M_fZ := fun y ↦ (abs_of_nonneg (hfZ_nn y)).trans_le (hfZ_le y)
    exact tendsto_integral_mul_sub_of_tendsto_zero hh_zero hW_kern.integrable
      hW_kern.integral_eq_one hfZ_meas habs hfZ_cont
  have hvar : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      |nwMarginalDensity W (h m) (Finset.Ico (offset m) (offset m + m))
        (fun k ↦ Z k ω) z - E m| < ε := by
    intro ε hε
    let B : ℕ → Set Ω := fun m ↦ {ω | ε ≤
      |nwMarginalDensity W (h m) (Finset.Ico (offset m) (offset m + m))
        (fun k ↦ Z k ω) z - E m|}
    have hB_le : ∀ m ≥ 1, μ (B m) ≤
        ENNReal.ofReal (2 * exp (-(2 * ε ^ 2 / M_W ^ 2) * (m : ℝ) * (h m) ^ 2)) := by
      intro m hm
      let I := Finset.Ico (offset m) (offset m + m)
      have hI_card : I.card = m := by simp [I]
      have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
      let Y : ℕ → Ω → ℝ := fun k ω ↦ scaledKernel W (h m) (Z k ω - z)
      have hY_ind : iIndepFun Y μ :=
        hZ_indep.comp (fun _ w ↦ scaledKernel W (h m) (w - z)) fun _ ↦
          (measurable_scaledKernel hW_meas (h m)).comp (measurable_id.sub measurable_const)
      have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
        (measurable_scaledKernel hW_meas (h m)).comp ((hZ_meas k).sub measurable_const)
      have hM_pos : 0 < M_W / h m := div_pos hM_W (hh_pos m)
      have hY_bdd : ∀ k ω, Y k ω ∈ Set.Icc (0 : ℝ) (M_W / h m) := fun k ω ↦
        scaledKernel_mem_Icc hW_kern.nonneg hW_le (hh_pos m) (Z k ω - z)
      have hmean : ∀ k ∈ I, ∫ ω, Y k ω ∂μ = E m := fun k _ ↦ by
        have hg_meas : Measurable (fun y ↦ scaledKernel W (h m) (y - z)) :=
          (measurable_scaledKernel hW_meas (h m)).comp (measurable_id.sub measurable_const)
        change ∫ ω, ((fun y ↦ scaledKernel W (h m) (y - z)) ∘ Z k) ω ∂μ = E m
        rw [Function.comp_def, ← integral_map (hZ_meas k).aemeasurable hg_meas.aestronglyMeasurable,
          hZ_law k, integral_withDensity_real_mul hfZ_meas hfZ_nn]
        rw [integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)]
        exact integral_scaledKernel_sub_mul_eq hW_sym (hh_pos m) z
      have hconc := measure_abs_sub_integral_ge_le_of_mem_Icc hY_ind hY_meas hM_pos hY_bdd I
        hI_ne hmean hε.le
      have hB_eq : B m = {ω | ε ≤ |(I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω - E m|} := by
        ext ω; simp [B, Y, I]
      rw [hB_eq]
      refine hconc.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) (by norm_num)))
      rw [hI_card, div_pow]
      have hh_ne : h m ≠ 0 := (hh_pos m).ne'
      have hMW_ne : M_W ≠ 0 := hM_W.ne'
      have h_eq : -2 * (m : ℝ) * ε ^ 2 / (M_W ^ 2 / h m ^ 2) =
          -(2 * ε ^ 2 / M_W ^ 2) * (m : ℝ) * h m ^ 2 := by
        field_simp [hh_ne, hMW_ne]
      rw [h_eq]
    have h_summable : Summable (fun m : ℕ ↦
        2 * exp (-(2 * ε ^ 2 / M_W ^ 2) * ((m + 1 : ℕ) : ℝ) * (h (m + 1)) ^ 2)) := by
      have h1 : Summable (fun m : ℕ ↦ exp (-(2 * ε ^ 2 / M_W ^ 2) * (m : ℝ) * (h m) ^ 2)) :=
        hh_sum (2 * ε ^ 2 / M_W ^ 2) (by positivity)
      have h2 : Summable (fun m : ℕ ↦
          exp (-(2 * ε ^ 2 / M_W ^ 2) * ((m + 1 : ℕ) : ℝ) * (h (m + 1)) ^ 2)) :=
        h1.comp_injective Nat.succ_injective
      exact h2.mul_left 2
    have h_ae : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ω ∉ B (m + 1) := by
      refine ae_eventually_notMem ?_
      have h_ne_top : (∑' m : ℕ, ENNReal.ofReal
          (2 * exp (-(2 * ε ^ 2 / M_W ^ 2) * ((m + 1 : ℕ) : ℝ) * (h (m + 1)) ^ 2))) ≠ ∞ :=
        summable_ennreal_ofReal_of_summable (fun m ↦ by positivity) h_summable
      have h_le_tsum : (∑' m : ℕ, μ (B (m + 1))) ≤
          ∑' m : ℕ, ENNReal.ofReal
            (2 * exp (-(2 * ε ^ 2 / M_W ^ 2) * ((m + 1 : ℕ) : ℝ) * (h (m + 1)) ^ 2)) :=
        tsum_le_tsum (fun m ↦ hB_le (m + 1) (by omega))
      exact ne_top_of_le_ne_top h_ne_top h_le_tsum
    filter_upwards [h_ae] with ω hω
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hω
    refine Filter.eventually_atTop.mpr ⟨M₀ + 1, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hnot : ω ∉ B (k + 1) := hM₀ k (by omega)
    simpa only [B, Set.mem_ofPred_eq, not_le] using hnot
  have hvar_all : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop,
      |nwMarginalDensity W (h m) (Finset.Ico (offset m) (offset m + m))
        (fun k ↦ Z k ω) z - E m| < ε := by
    have hq : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
        |nwMarginalDensity W (h m) (Finset.Ico (offset m) (offset m + m))
          (fun k ↦ Z k ω) z - E m| < ((k : ℝ) + 1)⁻¹ :=
      fun k ↦ hvar ((k : ℝ) + 1)⁻¹ (by positivity)
    filter_upwards [ae_all_iff.mpr hq] with ω hω ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    rw [one_div] at hk
    filter_upwards [hω k] with m hm
    exact hm.trans hk
  filter_upwards [hvar_all] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hω (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hbias (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  have h1 := hN₁ m (le_trans (le_max_left _ _) hm)
  have h2 : |E m - f_Z z| < ε / 2 := by
    simpa only [Real.dist_eq] using hN₂ m (le_trans (le_max_right _ _) hm)
  rw [Real.dist_eq]
  calc |nwMarginalDensity W (h m) (Finset.Ico (offset m) (offset m + m))
          (fun k ↦ Z k ω) z - f_Z z|
      = |(nwMarginalDensity W (h m) (Finset.Ico (offset m) (offset m + m))
          (fun k ↦ Z k ω) z - E m) + (E m - f_Z z)| := by ring_nf
    _ ≤ |nwMarginalDensity W (h m) (Finset.Ico (offset m) (offset m + m))
          (fun k ↦ Z k ω) z - E m| + |E m - f_Z z| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-! ### 4. Uniform Concentration of `nwJointDensity` Around `nwJointExpectation` -/

/-- Deterministic expectation of the Nadaraya–Watson joint kernel density estimator at `(x, z)`. -/
@[expose] def nwJointExpectation (K W : ℝ → ℝ) (b h : ℝ) (f_XZ : ℝ × ℝ → ℝ) (x z : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, f_XZ p * (scaledKernel K b (p.1 - x) * scaledKernel W h (p.2 - z))
    ∂(volume.prod volume)

theorem nwJointExpectation_def (K W : ℝ → ℝ) (b h : ℝ) (f_XZ : ℝ × ℝ → ℝ) (x z : ℝ) :
    nwJointExpectation K W b h f_XZ x z =
      ∫ p : ℝ × ℝ, f_XZ p * (scaledKernel K b (p.1 - x) * scaledKernel W h (p.2 - z))
        ∂(volume.prod volume) := rfl

@[simp, grind =] theorem nwJointExpectation_apply (K W : ℝ → ℝ) (b h : ℝ) (f_XZ : ℝ × ℝ → ℝ)
    (x z : ℝ) :
    nwJointExpectation K W b h f_XZ x z =
      ∫ p : ℝ × ℝ, f_XZ p * (scaledKernel K b (p.1 - x) * scaledKernel W h (p.2 - z))
        ∂(volume.prod volume) := rfl

private lemma scaledKernel_lipschitz {K : ℝ → ℝ} {L_K : ℝ}
    (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|) {b : ℝ} (hb : 0 < b) (y x₁ x₂ : ℝ) :
    |scaledKernel K b (y - x₁) - scaledKernel K b (y - x₂)| ≤ (L_K / b ^ 2) * |x₁ - x₂| := by
  rw [scaledKernel_apply, scaledKernel_apply, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hb)]
  have h1 : |K ((y - x₁) / b) - K ((y - x₂) / b)| ≤ L_K * |(x₂ - x₁) / b| := by
    simpa only [show (y - x₁) / b - (y - x₂) / b = (x₂ - x₁) / b by ring] using
      hK_lip ((y - x₁) / b) ((y - x₂) / b)
  calc b⁻¹ * |K ((y - x₁) / b) - K ((y - x₂) / b)|
      ≤ b⁻¹ * (L_K * |(x₂ - x₁) / b|) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hb.le)
    _ = b⁻¹ * (L_K * (|x₁ - x₂| / b)) := by rw [abs_div, abs_of_pos hb, abs_sub_comm]
    _ = (L_K / b ^ 2) * |x₁ - x₂| := by field_simp [hb.ne']

private lemma nwJointDensity_lipschitz {K W : ℝ → ℝ} {L_K M_W : ℝ} (hL_K : 0 ≤ L_K)
    (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|) (hW_nn : ∀ u, 0 ≤ W u)
    (hW_le : ∀ u, W u ≤ M_W) {b h : ℝ} (hb : 0 < b) (hh : 0 < h)
    {I : Finset ℕ} (hI_ne : I.Nonempty) (X Z : ℕ → ℝ) (x₁ x₂ z : ℝ) :
    |nwJointDensity K W b h I X Z x₁ z - nwJointDensity K W b h I X Z x₂ z| ≤
      (L_K * M_W / (b ^ 2 * h)) * |x₁ - x₂| := by
  have hcard : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_ne.card_pos
  have hdiff : nwJointDensity K W b h I X Z x₁ z - nwJointDensity K W b h I X Z x₂ z =
      (I.card : ℝ)⁻¹ * ∑ i ∈ I,
        (scaledKernel K b (X i - x₁) - scaledKernel K b (X i - x₂)) *
          scaledKernel W h (Z i - z) := by
    simp only [nwJointDensity_apply, ← mul_sub, ← Finset.sum_sub_distrib, sub_mul]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hcard)]
  have hsum : |∑ i ∈ I, (scaledKernel K b (X i - x₁) - scaledKernel K b (X i - x₂)) *
        scaledKernel W h (Z i - z)| ≤ ∑ _i ∈ I, (L_K * M_W / (b ^ 2 * h)) * |x₁ - x₂| := by
    refine (Finset.abs_sum_le_sum_abs _ I).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hK := scaledKernel_lipschitz hK_lip hb (X i) x₁ x₂
    have hW := scaledKernel_mem_Icc hW_nn hW_le hh (Z i - z)
    rw [abs_mul, abs_of_nonneg hW.1]
    exact (mul_le_mul hK hW.2 hW.1 (by positivity)).trans (le_of_eq (by ring))
  calc (I.card : ℝ)⁻¹ * _ ≤ (I.card : ℝ)⁻¹ * _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (L_K * M_W / (b ^ 2 * h)) * |x₁ - x₂| := by
        rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']

private lemma integrable_fXZ_mul_scaledKernels {K W : ℝ → ℝ} (hK_meas : Measurable K)
    (hW_meas : Measurable W) (hK_nn : ∀ u, 0 ≤ K u) (hW_nn : ∀ u, 0 ≤ W u)
    {M_K M_W : ℝ} (hK_le : ∀ u, K u ≤ M_K) (hW_le : ∀ u, W u ≤ M_W)
    {f_XZ : ℝ × ℝ → ℝ} (hfXZ_nn : ∀ p, 0 ≤ f_XZ p)
    (hfXZ_int : Integrable f_XZ (volume.prod volume))
    {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (x z : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ f_XZ p * (scaledKernel K b (p.1 - x) * scaledKernel W h (p.2 - z)))
      (volume.prod volume) := by
  have hg_meas : Measurable (fun p : ℝ × ℝ ↦
      scaledKernel K b (p.1 - x) * scaledKernel W h (p.2 - z)) :=
    ((measurable_scaledKernel hK_meas b).comp (measurable_fst.sub measurable_const)).mul
      ((measurable_scaledKernel hW_meas h).comp (measurable_snd.sub measurable_const))
  refine (hfXZ_int.const_mul (M_K * M_W / (b * h))).mono'
    (hfXZ_int.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
  have hK := scaledKernel_mem_Icc hK_nn hK_le hb (p.1 - x)
  have hW := scaledKernel_mem_Icc hW_nn hW_le hh (p.2 - z)
  rw [Real.norm_of_nonneg (mul_nonneg (hfXZ_nn p) (mul_nonneg hK.1 hW.1))]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hK.2 hW.2 hW.1 (le_trans hK.1 hK.2))
    (hfXZ_nn p)).trans (le_of_eq (by ring))

private lemma nwJointExpectation_lipschitz {K W : ℝ → ℝ} (hK_meas : Measurable K)
    (hW_meas : Measurable W) (hK_nn : ∀ u, 0 ≤ K u) (hW_nn : ∀ u, 0 ≤ W u)
    {M_K M_W L_K : ℝ} (hL_K : 0 ≤ L_K) (hK_le : ∀ u, K u ≤ M_K) (hW_le : ∀ u, W u ≤ M_W)
    (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    {f_XZ : ℝ × ℝ → ℝ} (hfXZ_nn : ∀ p, 0 ≤ f_XZ p)
    (hfXZ_int : Integrable f_XZ (volume.prod volume))
    (hfXZ_one : ∫ p, f_XZ p ∂(volume.prod volume) = 1)
    {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (x₁ x₂ z : ℝ) :
    |nwJointExpectation K W b h f_XZ x₁ z - nwJointExpectation K W b h f_XZ x₂ z| ≤
      (L_K * M_W / (b ^ 2 * h)) * |x₁ - x₂| := by
  have hi1 := integrable_fXZ_mul_scaledKernels hK_meas hW_meas hK_nn hW_nn hK_le hW_le
    hfXZ_nn hfXZ_int hb hh x₁ z
  have hi2 := integrable_fXZ_mul_scaledKernels hK_meas hW_meas hK_nn hW_nn hK_le hW_le
    hfXZ_nn hfXZ_int hb hh x₂ z
  rw [nwJointExpectation_apply, nwJointExpectation_apply, ← integral_sub hi1 hi2]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hi1.sub hi2).abs
    (hfXZ_int.const_mul ((L_K * M_W / (b ^ 2 * h)) * |x₁ - x₂|)) fun p ↦ ?_).trans
    (by rw [integral_const_mul, hfXZ_one, mul_one]))
  have hK := scaledKernel_lipschitz hK_lip hb p.1 x₁ x₂
  have hW := scaledKernel_mem_Icc hW_nn hW_le hh (p.2 - z)
  simp only [Pi.sub_apply]
  rw [show f_XZ p * (scaledKernel K b (p.1 - x₁) * scaledKernel W h (p.2 - z)) -
      f_XZ p * (scaledKernel K b (p.1 - x₂) * scaledKernel W h (p.2 - z)) =
      f_XZ p * ((scaledKernel K b (p.1 - x₁) - scaledKernel K b (p.1 - x₂)) *
        scaledKernel W h (p.2 - z)) by ring,
    abs_mul, abs_of_nonneg (hfXZ_nn p), abs_mul, abs_of_nonneg hW.1]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hK hW.2 hW.1 (by positivity))
    (hfXZ_nn p)).trans (le_of_eq (by ring))

private lemma exists_grid_point_dist_le {lo hi : ℝ} (hlo : lo < hi) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    ∃ j ∈ Finset.range (N + 1), |x - (lo + (j : ℝ) * (hi - lo) / (N : ℝ))| ≤
      (hi - lo) / (N : ℝ) := by
  have hlen : 0 < hi - lo := sub_pos.mpr hlo
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℝ := (x - lo) / (hi - lo) * (N : ℝ)
  have ht_nn : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hlen.le) hN_pos.le
  have ht_le : t ≤ (N : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      ((div_le_one hlen).mpr (sub_le_sub_right hx.2 lo)) hN_pos.le
  refine ⟨⌊t⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le ht_le)), ?_⟩
  have hstep : 0 < (hi - lo) / (N : ℝ) := div_pos hlen hN_pos
  have ht_mul : t * ((hi - lo) / (N : ℝ)) = x - lo := by
    dsimp only [t]; field_simp [hlen.ne', hN_pos.ne']
  have hlow : (⌊t⌋₊ : ℝ) * (hi - lo) / (N : ℝ) ≤ x - lo := by
    have := mul_le_mul_of_nonneg_right (Nat.floor_le ht_nn) hstep.le
    rw [ht_mul, ← mul_div_assoc] at this; exact this
  have hhigh : x - lo ≤ ((⌊t⌋₊ : ℝ) + 1) * (hi - lo) / (N : ℝ) := by
    have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one t).le hstep.le
    rw [ht_mul, ← mul_div_assoc] at this; exact this
  rw [abs_of_nonneg (by linarith)]
  have : ((⌊t⌋₊ : ℝ) + 1) * (hi - lo) / (N : ℝ) =
      (⌊t⌋₊ : ℝ) * (hi - lo) / (N : ℝ) + (hi - lo) / (N : ℝ) := by ring
  linarith

/-- Uniform almost-sure concentration of the shifted-split Nadaraya–Watson joint density numerator
`nwJointDensity` around its deterministic expectation `nwJointExpectation` on `[lo, hi]`. -/
theorem tendsto_nwJointDensity_sub_expectation_uniform_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (offset : ℕ → ℕ) {lo hi : ℝ} (hlo : lo < hi)
    {X Z : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hZ_meas : ∀ k, Measurable (Z k))
    (hXZ_indep : iIndepFun (fun k ω ↦ (X k ω, Z k ω)) μ)
    {f_XZ : ℝ × ℝ → ℝ} (hfXZ_meas : Measurable f_XZ) (hfXZ_nn : ∀ p, 0 ≤ f_XZ p)
    (hfXZ_int : Integrable f_XZ (volume.prod volume))
    (hfXZ_one : ∫ p, f_XZ p ∂(volume.prod volume) = 1)
    (hXZ_law : ∀ k, μ.map (fun ω ↦ (X k ω, Z k ω)) =
      (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (f_XZ p))
    {K W : ℝ → ℝ} (hK_meas : Measurable K) (hW_meas : Measurable W)
    (hK_nn : ∀ u, 0 ≤ K u) (hW_nn : ∀ u, 0 ≤ W u)
    {M_K M_W L_K : ℝ} (hM_K : 0 < M_K) (hM_W : 0 < M_W) (hL_K : 0 < L_K)
    (hK_le : ∀ u, K u ≤ M_K) (hW_le : ∀ u, W u ≤ M_W)
    (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    {b h : ℕ → ℝ} (hb_pos : ∀ m, 0 < b m) (hh_pos : ∀ m, 0 < h m)
    (hb_zero : Tendsto b atTop (𝓝 0)) (hh_zero : Tendsto h atTop (𝓝 0))
    (hbh_sum : ∀ c > 0, Summable (fun m : ℕ ↦
      ((b m) ^ 2 * h m)⁻¹ * exp (-c * (m : ℝ) * (b m) ^ 2 * (h m) ^ 2)))
    (z : ℝ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ Set.Icc lo hi,
      |nwJointDensity K W (b m) (h m) (Finset.Ico (offset m) (offset m + m))
          (fun k ↦ X k ω) (fun k ↦ Z k ω) x z -
        nwJointExpectation K W (b m) (h m) f_XZ x z| < ε := by
  have : IsProbabilityMeasure μ := hXZ_indep.isProbabilityMeasure
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (show Tendsto (fun m ↦ (b m) ^ 2 * h m) atTop (𝓝 0)
    by simpa using (hb_zero.pow 2).mul hh_zero) 1 one_pos
  have hfixed : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ x ∈ Set.Icc lo hi,
      |nwJointDensity K W (b m) (h m) (Finset.Ico (offset m) (offset m + m))
          (fun k ↦ X k ω) (fun k ↦ Z k ω) x z -
        nwJointExpectation K W (b m) (h m) f_XZ x z| < ε := by
    intro ε hε
    let N : ℕ → ℕ := fun m ↦ ⌈(hi - lo) * (4 * L_K * M_W) / (ε * (b m) ^ 2 * h m)⌉₊ + 1
    let g : ℕ → ℕ → ℝ := fun m j ↦ lo + (j : ℝ) * (hi - lo) / (N m : ℝ)
    let B : ℕ → Set Ω := fun m ↦ {ω | ∃ x ∈ Set.Icc lo hi, ε ≤
      |nwJointDensity K W (b m) (h m) (Finset.Ico (offset m) (offset m + m))
          (fun k ↦ X k ω) (fun k ↦ Z k ω) x z -
        nwJointExpectation K W (b m) (h m) f_XZ x z|}
    let C_grid : ℝ := (hi - lo) * (4 * L_K * M_W) / ε + 3
    let c_exp : ℝ := ε ^ 2 / (2 * (M_K * M_W) ^ 2)
    have hM₀_le : ∀ m ≥ max M₁ 1, μ (B m) ≤ ENNReal.ofReal ((2 * C_grid) *
        (((b m) ^ 2 * h m)⁻¹ * exp (-c_exp * (m : ℝ) * (b m) ^ 2 * (h m) ^ 2))) := by
      intro m hm
      have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
      have hbm : 0 < b m := hb_pos m
      have hhm : 0 < h m := hh_pos m
      have hlen : 0 < hi - lo := sub_pos.mpr hlo
      have hbh1 : (b m) ^ 2 * h m ≤ 1 := by
        have hd := hM₁ m (le_trans (le_max_left _ _) hm)
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd; exact hd.le
      let I := Finset.Ico (offset m) (offset m + m)
      have hI_card : I.card = m := by simp [I]
      have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
      have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hlip_step : (L_K * M_W / ((b m) ^ 2 * h m)) * ((hi - lo) / (N m : ℝ)) ≤ ε / 4 := by
        have hceil : (hi - lo) * (4 * L_K * M_W) / (ε * (b m) ^ 2 * h m) ≤ (N m : ℝ) :=
          (Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith)
        rw [div_le_iff₀ (by positivity)] at hceil
        refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 4 * ((b m) ^ 2 * h m) * (N m : ℝ)
          by positivity)
        calc _ = (hi - lo) * (4 * L_K * M_W) := by field_simp [hbm.ne', hhm.ne', hN_pos.ne']
          _ ≤ (N m : ℝ) * (ε * (b m) ^ 2 * h m) := hceil
          _ = (ε / 4) * (4 * ((b m) ^ 2 * h m) * (N m : ℝ)) := by ring
      have hB_sub : B m ⊆ ⋃ j ∈ Finset.range (N m + 1), {ω | ε / 2 ≤
          |nwJointDensity K W (b m) (h m) I (fun k ↦ X k ω) (fun k ↦ Z k ω) (g m j) z -
            nwJointExpectation K W (b m) (h m) f_XZ (g m j) z|} := by
        intro ω ⟨x, hx_mem, hx_ge⟩
        obtain ⟨j, hj_mem, hj_dist⟩ := exists_grid_point_dist_le hlo (Nat.le_add_left 1 _) hx_mem
        refine Set.mem_iUnion₂.mpr ⟨j, hj_mem, ?_⟩
        have hJ := (nwJointDensity_lipschitz hL_K.le hK_lip hW_nn hW_le hbm hhm hI_ne
          (fun k ↦ X k ω) (fun k ↦ Z k ω) x (g m j) z).trans
          ((mul_le_mul_of_nonneg_left hj_dist (by positivity)).trans hlip_step)
        have hE := (nwJointExpectation_lipschitz hK_meas hW_meas hK_nn hW_nn hL_K.le hK_le
          hW_le hK_lip hfXZ_nn hfXZ_int hfXZ_one hbm hhm (g m j) x z).trans
          ((mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hj_dist) (by positivity)).trans
            hlip_step)
        have htri := (abs_sub_le
          (nwJointDensity K W (b m) (h m) I (fun k ↦ X k ω) (fun k ↦ Z k ω) x z)
          (nwJointDensity K W (b m) (h m) I (fun k ↦ X k ω) (fun k ↦ Z k ω) (g m j) z)
          (nwJointExpectation K W (b m) (h m) f_XZ x z)).trans (add_le_add le_rfl (abs_sub_le
          (nwJointDensity K W (b m) (h m) I (fun k ↦ X k ω) (fun k ↦ Z k ω) (g m j) z)
          (nwJointExpectation K W (b m) (h m) f_XZ (g m j) z)
          (nwJointExpectation K W (b m) (h m) f_XZ x z)))
        simpa only [Set.mem_ofPred_eq] using show ε / 2 ≤ _ by linarith
      have hpt : ∀ j ∈ Finset.range (N m + 1), μ {ω | ε / 2 ≤
            |nwJointDensity K W (b m) (h m) I (fun k ↦ X k ω) (fun k ↦ Z k ω) (g m j) z -
              nwJointExpectation K W (b m) (h m) f_XZ (g m j) z|} ≤
          ENNReal.ofReal (2 * exp (-c_exp * (m : ℝ) * (b m) ^ 2 * (h m) ^ 2)) := by
        intro j _
        let φ : ℝ × ℝ → ℝ := fun p ↦ scaledKernel K (b m) (p.1 - g m j) *
          scaledKernel W (h m) (p.2 - z)
        have hφ_meas : Measurable φ :=
          ((measurable_scaledKernel hK_meas (b m)).comp (measurable_fst.sub measurable_const)).mul
            ((measurable_scaledKernel hW_meas (h m)).comp (measurable_snd.sub measurable_const))
        let Y : ℕ → Ω → ℝ := fun k ω ↦ φ (X k ω, Z k ω)
        have hY_bdd : ∀ k ω, Y k ω ∈ Set.Icc (0 : ℝ) (M_K * M_W / (b m * h m)) := fun k ω ↦ by
          have hK := scaledKernel_mem_Icc hK_nn hK_le hbm (X k ω - g m j)
          have hW := scaledKernel_mem_Icc hW_nn hW_le hhm (Z k ω - z)
          exact ⟨mul_nonneg hK.1 hW.1,
            (mul_le_mul hK.2 hW.2 hW.1 (le_trans hK.1 hK.2)).trans (le_of_eq (by ring))⟩
        have hmean : ∀ k ∈ I, ∫ ω, Y k ω ∂μ =
            nwJointExpectation K W (b m) (h m) f_XZ (g m j) z := fun k _ ↦ by
          change ∫ ω, (φ ∘ fun ω ↦ (X k ω, Z k ω)) ω ∂μ = _
          rw [Function.comp_def, ← integral_map ((hX_meas k).prodMk (hZ_meas k)).aemeasurable
              hφ_meas.aestronglyMeasurable, hXZ_law k,
            prod_integral_withDensity_real_mul hfXZ_meas hfXZ_nn, nwJointExpectation_apply]
        have hconc := measure_abs_sub_integral_ge_le_of_mem_Icc
          (hXZ_indep.comp (fun _ p ↦ φ p) (fun _ ↦ hφ_meas))
          (fun k ↦ hφ_meas.comp ((hX_meas k).prodMk (hZ_meas k))) (by positivity) hY_bdd I
          hI_ne hmean (by positivity : (0 : ℝ) ≤ ε / 2)
        have hset : {ω | ε / 2 ≤ |nwJointDensity K W (b m) (h m) I (fun k ↦ X k ω) (fun k ↦ Z k ω)
            (g m j) z - nwJointExpectation K W (b m) (h m) f_XZ (g m j) z|} =
            {ω | ε / 2 ≤ |(I.card : ℝ)⁻¹ * ∑ k ∈ I, Y k ω -
              nwJointExpectation K W (b m) (h m) f_XZ (g m j) z|} := by ext ω; simp [Y, φ]
        rw [hset]
        refine hconc.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (le_of_eq ?_)) (by norm_num)))
        rw [hI_card]; dsimp only [c_exp]; field_simp [hbm.ne', hhm.ne', hM_K.ne', hM_W.ne']
      have hN_card : ((N m + 1 : ℕ) : ℝ) ≤ C_grid * ((b m) ^ 2 * h m)⁻¹ := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ (hi - lo) * (4 * L_K * M_W) /
          (ε * (b m) ^ 2 * h m) by positivity)
        have hinv1 : (1 : ℝ) ≤ ((b m) ^ 2 * h m)⁻¹ := (one_le_inv₀ (by positivity)).mpr hbh1
        have hcast : ((N m + 1 : ℕ) : ℝ) ≤
            ((hi - lo) * (4 * L_K * M_W) / ε) * ((b m) ^ 2 * h m)⁻¹ + 3 := by
          have hdiv : (hi - lo) * (4 * L_K * M_W) / (ε * (b m) ^ 2 * h m) =
              ((hi - lo) * (4 * L_K * M_W) / ε) * ((b m) ^ 2 * h m)⁻¹ := by
            field_simp [hε.ne', hbm.ne', hhm.ne']
          dsimp only [N]; push_cast; linarith
        dsimp only [C_grid]; linarith
      calc μ (B m)
          ≤ ∑ _j ∈ Finset.range (N m + 1),
              ENNReal.ofReal (2 * exp (-c_exp * (m : ℝ) * (b m) ^ 2 * (h m) ^ 2)) :=
            ((measure_mono hB_sub).trans (measure_biUnion_finset_le _ _)).trans
              (Finset.sum_le_sum hpt)
        _ = ENNReal.ofReal (((N m + 1 : ℕ) : ℝ) *
              (2 * exp (-c_exp * (m : ℝ) * (b m) ^ 2 * (h m) ^ 2))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((2 * C_grid) * (((b m) ^ 2 * h m)⁻¹ *
              exp (-c_exp * (m : ℝ) * (b m) ^ 2 * (h m) ^ 2))) :=
            ENNReal.ofReal_le_ofReal (by
              have := mul_le_mul_of_nonneg_right hN_card
                (by positivity : 0 ≤ 2 * exp (-c_exp * (m : ℝ) * (b m) ^ 2 * (h m) ^ 2))
              linarith)
    let M₀ : ℕ := max M₁ 1
    have h_ae : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ω ∉ B (m + M₀) := by
      refine ae_eventually_notMem (ne_top_of_le_ne_top (summable_ennreal_ofReal_of_summable
        (fun m ↦ by
          have hlen := sub_pos.mpr hlo
          have hbm := hb_pos (m + M₀); have hhm := hh_pos (m + M₀)
          dsimp only [C_grid, Function.comp_apply]; positivity)
        (((hbh_sum c_exp (by positivity)).comp_injective
          (fun m₁ m₂ (h : m₁ + M₀ = m₂ + M₀) ↦ Nat.add_right_cancel h)).mul_left (2 * C_grid)))
        (tsum_le_tsum fun m ↦ hM₀_le (m + M₀) (Nat.le_add_left M₀ m)))
    filter_upwards [h_ae] with ω hω
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hω
    refine Filter.eventually_atTop.mpr ⟨K₀ + M₀, fun m hm x hx ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + M₀ := ⟨m - M₀, by omega⟩
    by_contra hge; push Not at hge; exact hK₀ k (by omega) ⟨x, hx, hge⟩
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ hfixed ((k : ℝ) + 1)⁻¹ (by positivity)] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  rw [one_div] at hk
  filter_upwards [hω k] with m hm x hx
  exact (hm x hx).trans hk

/-! ### 5. Deterministic Bias, Boundary-Safe Bounds, and Uniform KCDE Consistency -/

private lemma integrable_scaledKernel_sub {K : ℝ → ℝ} (hK_kern : IsDensityKernel K)
    {b : ℝ} (hb : 0 < b) (x : ℝ) : Integrable (fun y ↦ scaledKernel K b (y - x)) volume := by
  simpa only [scaledKernel_apply] using
    ((hK_kern.integrable.comp_div hb.ne').comp_sub_right x).const_mul b⁻¹

private lemma integral_scaledKernel_sub_eq_one {K : ℝ → ℝ} (hK_kern : IsDensityKernel K)
    {b : ℝ} (hb : 0 < b) (x : ℝ) : ∫ y, scaledKernel K b (y - x) = 1 := by
  have h1 : (fun y ↦ scaledKernel K b (y - x)) = fun y ↦ b⁻¹ * K ((y - x) / b) :=
    funext fun y ↦ scaledKernel_apply K b (y - x)
  rw [h1, integral_const_mul, integral_sub_right_eq_self (fun v ↦ K (v / b)) x,
    Measure.integral_comp_div K b, abs_of_pos hb, smul_eq_mul, hK_kern.integral_eq_one,
    mul_one, inv_mul_cancel₀ hb.ne']

private lemma integral_Iic_and_Ici_zero_of_sym {K : ℝ → ℝ} (hK_kern : IsDensityKernel K)
    (hK_sym : ∀ u, K (-u) = K u) :
    (∫ u in Set.Iic (0 : ℝ), K u = 1 / 2) ∧ (∫ u in Set.Ici (0 : ℝ), K u = 1 / 2) := by
  have heq : ∫ u in Set.Iic (0 : ℝ), K u = ∫ u in Set.Ici (0 : ℝ), K u := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← integral_neg_eq_self ((Set.Iic (0 : ℝ)).indicator K)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : 0 ≤ u
    · simp [Set.indicator_of_mem (show -u ∈ Set.Iic (0 : ℝ) by simp [hu]),
        Set.indicator_of_mem (show u ∈ Set.Ici (0 : ℝ) from hu), hK_sym]
    · simp [Set.indicator_of_notMem (show -u ∉ Set.Iic (0 : ℝ) by simp [hu]),
        Set.indicator_of_notMem (show u ∉ Set.Ici (0 : ℝ) from hu)]
  have hsum : (∫ u in Set.Iic (0 : ℝ), K u) + (∫ u in Set.Ici (0 : ℝ), K u) = 1 := by
    rw [integral_Ici_eq_integral_Ioi, ← Set.compl_Iic]
    exact (integral_add_compl measurableSet_Iic hK_kern.integrable).trans hK_kern.integral_eq_one
  exact ⟨by linarith, by linarith⟩

private lemma integral_indicator_half_scaledKernel_sub {K : ℝ → ℝ} (hK_kern : IsDensityKernel K)
    (hK_sym : ∀ u, K (-u) = K u) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (∫ y, (Set.Ici x).indicator (fun t ↦ scaledKernel K b (t - x)) y = 1 / 2) ∧
    (∫ y, (Set.Iic x).indicator (fun t ↦ scaledKernel K b (t - x)) y = 1 / 2) := by
  have hhalf := integral_Iic_and_Ici_zero_of_sym hK_kern hK_sym
  have hgen : ∀ (s s₀ : Set ℝ), MeasurableSet s₀ → (∀ y, y ∈ s ↔ (y - x) / b ∈ s₀) →
      ∫ y, s.indicator (fun t ↦ scaledKernel K b (t - x)) y = ∫ u in s₀, K u :=
        fun s s₀ hm hiff ↦ by
    have h1 : s.indicator (fun t ↦ scaledKernel K b (t - x)) =
        fun y ↦ b⁻¹ * s₀.indicator K ((y - x) / b) := by
      ext y; by_cases hy : y ∈ s
      · simp [Set.indicator_of_mem hy, Set.indicator_of_mem ((hiff y).mp hy), scaledKernel_apply]
      · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt (hiff y).mpr hy)]
    rw [h1, integral_const_mul, integral_sub_right_eq_self (fun v ↦ s₀.indicator K (v / b)) x,
      Measure.integral_comp_div (s₀.indicator K) b, abs_of_pos hb, smul_eq_mul,
      inv_mul_cancel_left₀ hb.ne', integral_indicator hm]
  exact ⟨(hgen _ _ measurableSet_Ici fun y ↦ by
      simp only [Set.mem_Ici, div_nonneg_iff, sub_nonneg, sub_nonpos]
      exact ⟨fun h ↦ Or.inl ⟨h, hb.le⟩, fun h ↦ h.elim (·.1) fun h' ↦ by linarith⟩).trans hhalf.2,
    (hgen _ _ measurableSet_Iic fun y ↦ by
      simp only [Set.mem_Iic, div_nonpos_iff, sub_nonpos, sub_nonneg]
      exact ⟨fun h ↦ Or.inr ⟨h, hb.le⟩, fun h ↦ h.elim (fun h' ↦ by linarith) (·.1)⟩).trans hhalf.1⟩

private lemma abs_sub_le_of_scaledKernel_ne_zero {K : ℝ → ℝ} {R b y x : ℝ} (hb : 0 < b)
    (hK_supp : ∀ u, R < |u| → K u = 0) (hne : scaledKernel K b (y - x) ≠ 0) :
    |y - x| ≤ b * R := by
  by_contra hlt; push Not at hlt; apply hne
  rw [scaledKernel_apply, hK_supp _ (by rw [abs_div, abs_of_pos hb, lt_div_iff₀ hb]; linarith),
    mul_zero]

private lemma eventually_mul_lt_of_tendsto_zero {u : ℕ → ℝ} (hu_pos : ∀ m, 0 < u m)
    (hu_zero : Tendsto u atTop (𝓝 0)) {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    ∀ᶠ m in atTop, u m * R < c := by
  have hmul : Tendsto (fun m ↦ u m * R) atTop (𝓝 0) := by simpa using hu_zero.mul_const R
  filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hmul c hc)] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (hu_pos m) hR)] at hm; exact hm

private lemma tendsto_nwJointExpectation_interior_uniform {lo hi δ r R M_K M_W : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hR : 0 < R)
    {f_XZ : ℝ × ℝ → ℝ} (hfXZ_nn : ∀ p, 0 ≤ f_XZ p)
    (hfXZ_int : Integrable f_XZ (volume.prod volume)) {z : ℝ}
    (hfXZ_cont : ContinuousOn f_XZ (Set.Icc lo hi ×ˢ Set.Icc (z - r / 2) (z + r / 2)))
    {K W : ℝ → ℝ} (hK_meas : Measurable K) (hW_meas : Measurable W)
    (hK_kern : IsDensityKernel K) (hW_kern : IsDensityKernel W)
    (hK_le : ∀ u, K u ≤ M_K) (hW_le : ∀ u, W u ≤ M_W)
    (hK_supp : ∀ u, R < |u| → K u = 0) (hW_supp : ∀ u, R < |u| → W u = 0)
    {b h : ℕ → ℝ} (hb_pos : ∀ m, 0 < b m) (hh_pos : ∀ m, 0 < h m)
    (hb_zero : Tendsto b atTop (𝓝 0)) (hh_zero : Tendsto h atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ Set.Icc (lo + δ) (hi - δ),
      |nwJointExpectation K W (b m) (h m) f_XZ x z - f_XZ (x, z)| < ε := by
  intro ε hε
  let S : Set (ℝ × ℝ) := Set.Icc lo hi ×ˢ Set.Icc (z - r / 2) (z + r / 2)
  obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hfXZ_cont)
    (ε / 2) (half_pos hε)
  filter_upwards [eventually_mul_lt_of_tendsto_zero hb_pos hb_zero hR (lt_min hδ hη),
    eventually_mul_lt_of_tendsto_zero hh_pos hh_zero hR (lt_min (half_pos hr) hη)]
    with m hbm hhm x hx
  let g : ℝ × ℝ → ℝ := fun p ↦ scaledKernel K (b m) (p.1 - x) * scaledKernel W (h m) (p.2 - z)
  have hg_int : Integrable g (volume.prod volume) :=
    (integrable_scaledKernel_sub hK_kern (hb_pos m) x).mul_prod
      (integrable_scaledKernel_sub hW_kern (hh_pos m) z)
  have hg_one : ∫ p, g p ∂(volume.prod volume) = 1 := by
    have hp := integral_prod_mul (μ := volume) (ν := volume)
      (fun y ↦ scaledKernel K (b m) (y - x)) (fun y ↦ scaledKernel W (h m) (y - z))
    rw [integral_scaledKernel_sub_eq_one hK_kern (hb_pos m) x,
      integral_scaledKernel_sub_eq_one hW_kern (hh_pos m) z, mul_one] at hp
    exact hp
  have hfg_int := integrable_fXZ_mul_scaledKernels hK_meas hW_meas hK_kern.nonneg hW_kern.nonneg
    hK_le hW_le hfXZ_nn hfXZ_int (hb_pos m) (hh_pos m) x z
  have hxz_S : (x, z) ∈ S := ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩
  have hpt : ∀ p : ℝ × ℝ, (f_XZ (x, z) - ε / 2) * g p ≤ f_XZ p * g p ∧
      f_XZ p * g p ≤ (f_XZ (x, z) + ε / 2) * g p := fun p ↦ by
    by_cases hgp : g p = 0
    · simp [hgp]
    · have hp1 := abs_sub_le_of_scaledKernel_ne_zero (hb_pos m) hK_supp (left_ne_zero_of_mul hgp)
      have hp2 := abs_sub_le_of_scaledKernel_ne_zero (hh_pos m) hW_supp (right_ne_zero_of_mul hgp)
      have hp1' := abs_le.mp hp1; have hp2' := abs_le.mp hp2
      have hp_S : p ∈ S := ⟨⟨by linarith [hx.1, lt_min_iff.mp hbm],
        by linarith [hx.2, lt_min_iff.mp hbm]⟩,
        ⟨by linarith [lt_min_iff.mp hhm], by linarith [lt_min_iff.mp hhm]⟩⟩
      have hdist : dist p (x, z) < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
        exact ⟨lt_of_le_of_lt hp1 (lt_min_iff.mp hbm).2, lt_of_le_of_lt hp2 (lt_min_iff.mp hhm).2⟩
      have hbound := abs_lt.mp (show |f_XZ p - f_XZ (x, z)| < ε / 2 by
        simpa only [Real.dist_eq] using hη_dist p hp_S (x, z) hxz_S hdist)
      have hgp_nn : 0 ≤ g p := mul_nonneg (scaledKernel_nonneg hK_kern.nonneg (hb_pos m).le _)
        (scaledKernel_nonneg hW_kern.nonneg (hh_pos m).le _)
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) hgp_nn,
        mul_le_mul_of_nonneg_right (by linarith) hgp_nn⟩
  have hlow := integral_mono (hg_int.const_mul (f_XZ (x, z) - ε / 2)) hfg_int fun p ↦ (hpt p).1
  have hhigh := integral_mono hfg_int (hg_int.const_mul (f_XZ (x, z) + ε / 2)) fun p ↦ (hpt p).2
  rw [integral_const_mul, hg_one, mul_one] at hlow hhigh
  rw [nwJointExpectation_apply]; exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma eventually_nwJointExpectation_bounds {lo hi r R m₀ M₀ M_K M_W : ℝ}
    (hlo : lo < hi) (hr : 0 < r) (hR : 0 < R) (hm₀ : 0 < m₀)
    {f_XZ : ℝ × ℝ → ℝ} {f_X : ℝ → ℝ → ℝ} {f_Z : ℝ → ℝ}
    (hfXZ_nn : ∀ p, 0 ≤ f_XZ p) (hfXZ_int : Integrable f_XZ (volume.prod volume))
    (hfXZ_factor : ∀ x w, f_XZ (x, w) = f_X x w * f_Z w)
    {z : ℝ} (hfX_bnd : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ x ∈ Set.Icc lo hi,
      m₀ ≤ f_X x w ∧ f_X x w ≤ M₀)
    (hfX_zero : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ x ∉ Set.Icc lo hi, f_X x w = 0)
    (hfZ_cont : ContinuousAt f_Z z) (hfZ_pos : 0 < f_Z z)
    {K W : ℝ → ℝ} (hK_meas : Measurable K) (hW_meas : Measurable W)
    (hK_kern : IsDensityKernel K) (hW_kern : IsDensityKernel W)
    (hK_sym : ∀ u, K (-u) = K u)
    (hK_le : ∀ u, K u ≤ M_K) (hW_le : ∀ u, W u ≤ M_W)
    (hK_supp : ∀ u, R < |u| → K u = 0) (hW_supp : ∀ u, R < |u| → W u = 0)
    {b h : ℕ → ℝ} (hb_pos : ∀ m, 0 < b m) (hh_pos : ∀ m, 0 < h m)
    (hb_zero : Tendsto b atTop (𝓝 0)) (hh_zero : Tendsto h atTop (𝓝 0)) :
    ∀ᶠ m in atTop, ∀ x ∈ Set.Icc lo hi,
      (3 / 8 : ℝ) * m₀ * f_Z z ≤ nwJointExpectation K W (b m) (h m) f_XZ x z ∧
      nwJointExpectation K W (b m) (h m) f_XZ x z ≤ (5 / 4 : ℝ) * M₀ * f_Z z := by
  have hm₀_le_M₀ : m₀ ≤ M₀ := by
    have h := hfX_bnd z ⟨by linarith, by linarith⟩ lo ⟨le_rfl, hlo.le⟩; exact h.1.trans h.2
  obtain ⟨r_Z, hr_Z, hcont_Z⟩ := Metric.continuousAt_iff.mp hfZ_cont (f_Z z / 4) (by positivity)
  filter_upwards [eventually_mul_lt_of_tendsto_zero hb_pos hb_zero hR
    (by linarith : 0 < (hi - lo) / 2),
    eventually_mul_lt_of_tendsto_zero hh_pos hh_zero hR (lt_min hr hr_Z)] with m hbm hhm x hx
  let g : ℝ × ℝ → ℝ := fun p ↦ scaledKernel K (b m) (p.1 - x) * scaledKernel W (h m) (p.2 - z)
  have hg_int : Integrable g (volume.prod volume) :=
    (integrable_scaledKernel_sub hK_kern (hb_pos m) x).mul_prod
      (integrable_scaledKernel_sub hW_kern (hh_pos m) z)
  have hg_one : ∫ p, g p ∂(volume.prod volume) = 1 := by
    have hp := integral_prod_mul (μ := volume) (ν := volume)
      (fun y ↦ scaledKernel K (b m) (y - x)) (fun y ↦ scaledKernel W (h m) (y - z))
    rw [integral_scaledKernel_sub_eq_one hK_kern (hb_pos m) x,
      integral_scaledKernel_sub_eq_one hW_kern (hh_pos m) z, mul_one] at hp
    exact hp
  have hfg_int := integrable_fXZ_mul_scaledKernels hK_meas hW_meas hK_kern.nonneg hW_kern.nonneg
    hK_le hW_le hfXZ_nn hfXZ_int (hb_pos m) (hh_pos m) x z
  have hfZ_near : ∀ w : ℝ, |w - z| ≤ h m * R →
      w ∈ Set.Ioo (z - r) (z + r) ∧ (3 / 4 : ℝ) * f_Z z ≤ f_Z w ∧
      f_Z w ≤ (5 / 4 : ℝ) * f_Z z := fun w hw ↦ by
    have h1 := abs_lt.mp (lt_of_le_of_lt hw (lt_min_iff.mp hhm).1)
    have h2 := abs_lt.mp (show |f_Z w - f_Z z| < f_Z z / 4 by
      simpa only [Real.dist_eq] using hcont_Z (by
        simpa only [Real.dist_eq] using lt_of_le_of_lt hw (lt_min_iff.mp hhm).2))
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hhalf := integral_indicator_half_scaledKernel_sub hK_kern hK_sym (hb_pos m) x
  constructor
  · let s : Set ℝ := if x ≤ (lo + hi) / 2 then Set.Ici x else Set.Iic x
    have hs_meas : MeasurableSet s := by
      dsimp only [s]; split_ifs <;> [exact measurableSet_Ici; exact measurableSet_Iic]
    have hs_half : ∫ y, s.indicator (fun t ↦ scaledKernel K (b m) (t - x)) y = 1 / 2 := by
      dsimp only [s]; split_ifs <;> [exact hhalf.1; exact hhalf.2]
    have hs_sub : ∀ y ∈ s, |y - x| ≤ b m * R → y ∈ Set.Icc lo hi := fun y hys hyr ↦ by
      have hyr' := abs_le.mp hyr; dsimp only [s] at hys
      split_ifs at hys with hside
      · exact ⟨le_trans hx.1 hys, by linarith⟩
      · exact ⟨by linarith, le_trans hys hx.2⟩
    let gs : ℝ × ℝ → ℝ := fun p ↦
      s.indicator (fun t ↦ scaledKernel K (b m) (t - x)) p.1 * scaledKernel W (h m) (p.2 - z)
    have hgs_int : Integrable gs (volume.prod volume) :=
      ((integrable_scaledKernel_sub hK_kern (hb_pos m) x).indicator hs_meas).mul_prod
        (integrable_scaledKernel_sub hW_kern (hh_pos m) z)
    have hgs_half : ∫ p, gs p ∂(volume.prod volume) = 1 / 2 := by
      have hp := integral_prod_mul (μ := volume) (ν := volume)
        (fun y ↦ s.indicator (fun t ↦ scaledKernel K (b m) (t - x)) y)
        (fun y ↦ scaledKernel W (h m) (y - z))
      rw [hs_half, integral_scaledKernel_sub_eq_one hW_kern (hh_pos m) z, mul_one] at hp
      exact hp
    have hle := integral_mono (hgs_int.const_mul ((3 / 4 : ℝ) * m₀ * f_Z z)) hfg_int fun p ↦ by
      by_cases h0 : gs p = 0
      · rw [h0, mul_zero]
        exact mul_nonneg (hfXZ_nn p) (mul_nonneg (scaledKernel_nonneg hK_kern.nonneg
          (hb_pos m).le _) (scaledKernel_nonneg hW_kern.nonneg (hh_pos m).le _))
      · have h1 := left_ne_zero_of_mul h0; have h2 := right_ne_zero_of_mul h0
        have hp1_s : p.1 ∈ s := by by_contra hn; exact h1 (Set.indicator_of_notMem hn _)
        have hK_ne : scaledKernel K (b m) (p.1 - x) ≠ 0 := by
          simpa only [Set.indicator_of_mem hp1_s] using h1
        have hp1_Icc :=
          hs_sub p.1 hp1_s (abs_sub_le_of_scaledKernel_ne_zero (hb_pos m) hK_supp hK_ne)
        have hp2 := hfZ_near p.2 (abs_sub_le_of_scaledKernel_ne_zero (hh_pos m) hW_supp h2)
        have hfX_ge := (hfX_bnd p.2 hp2.1 p.1 hp1_Icc).1
        have hgs_eq : gs p = g p := by dsimp only [gs, g]; rw [Set.indicator_of_mem hp1_s]
        have hg_nn : 0 ≤ g p := mul_nonneg (scaledKernel_nonneg hK_kern.nonneg (hb_pos m).le _)
          (scaledKernel_nonneg hW_kern.nonneg (hh_pos m).le _)
        rw [hgs_eq, show f_XZ p = f_X p.1 p.2 * f_Z p.2 from hfXZ_factor p.1 p.2]
        exact mul_le_mul_of_nonneg_right
          (by have := mul_le_mul hfX_ge hp2.2.1 (by positivity) (le_trans hm₀.le hfX_ge); linarith)
          hg_nn
    rw [integral_const_mul, hgs_half] at hle; rw [nwJointExpectation_apply]; linarith
  · have hle := integral_mono hfg_int (hg_int.const_mul ((5 / 4 : ℝ) * M₀ * f_Z z)) fun p ↦ by
      by_cases h0 : g p = 0
      · change f_XZ p * g p ≤ _; rw [h0, mul_zero, mul_zero]
      · have hp2 := hfZ_near p.2 (abs_sub_le_of_scaledKernel_ne_zero (hh_pos m) hW_supp
          (right_ne_zero_of_mul h0))
        have hfX_le : f_X p.1 p.2 ≤ M₀ := by
          by_cases hp1 : p.1 ∈ Set.Icc lo hi
          · exact (hfX_bnd p.2 hp2.1 p.1 hp1).2
          · rw [hfX_zero p.2 hp2.1 p.1 hp1]; linarith
        have hg_nn : 0 ≤ g p := mul_nonneg (scaledKernel_nonneg hK_kern.nonneg (hb_pos m).le _)
          (scaledKernel_nonneg hW_kern.nonneg (hh_pos m).le _)
        rw [show f_XZ p = f_X p.1 p.2 * f_Z p.2 from hfXZ_factor p.1 p.2]
        exact mul_le_mul_of_nonneg_right
          (by have := mul_le_mul hfX_le hp2.2.2 (by linarith [hp2.2.1]) (by linarith); linarith)
          hg_nn
    rw [integral_const_mul, hg_one, mul_one] at hle; exact hle

/-- Uniform strong consistency of the shifted-split Nadaraya–Watson kernel conditional density
estimator on every interior compact subinterval `[lo + δ, hi - δ]` of `[lo, hi]`. -/
theorem tendsto_nwCondDensity_interior_uniform_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (offset : ℕ → ℕ) {lo hi δ r R m₀ M₀ M_fZ M_K M_W L_K : ℝ}
    (hlo : lo < hi) (hδ : 0 < δ) (hr : 0 < r) (hR : 0 < R) (hm₀ : 0 < m₀)
    (hM_K : 0 < M_K) (hM_W : 0 < M_W) (hL_K : 0 < L_K)
    {X Z : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hZ_meas : ∀ k, Measurable (Z k))
    (hXZ_indep : iIndepFun (fun k ω ↦ (X k ω, Z k ω)) μ)
    {f_XZ : ℝ × ℝ → ℝ} {f_X : ℝ → ℝ → ℝ} {f_Z : ℝ → ℝ}
    (hfXZ_meas : Measurable f_XZ) (hfXZ_nn : ∀ p, 0 ≤ f_XZ p)
    (hfXZ_int : Integrable f_XZ (volume.prod volume))
    (hfXZ_one : ∫ p, f_XZ p ∂(volume.prod volume) = 1)
    (hfXZ_factor : ∀ x w, f_XZ (x, w) = f_X x w * f_Z w)
    (hXZ_law : ∀ k, μ.map (fun ω ↦ (X k ω, Z k ω)) =
      (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (f_XZ p))
    (hZ_law : ∀ k, μ.map (Z k) = volume.withDensity fun w ↦ ENNReal.ofReal (f_Z w))
    {z : ℝ} (hfX_bnd : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ x ∈ Set.Icc lo hi,
      m₀ ≤ f_X x w ∧ f_X x w ≤ M₀)
    (hfXZ_cont : ContinuousOn f_XZ (Set.Icc lo hi ×ˢ Set.Icc (z - r / 2) (z + r / 2)))
    (hfZ_meas : Measurable f_Z) (hfZ_nn : ∀ w, 0 ≤ f_Z w) (hfZ_le : ∀ w, f_Z w ≤ M_fZ)
    (hfZ_cont : ContinuousAt f_Z z) (hfZ_pos : 0 < f_Z z)
    {K W : ℝ → ℝ} (hK_meas : Measurable K) (hW_meas : Measurable W)
    (hK_kern : IsDensityKernel K) (hW_kern : IsDensityKernel W)
    (hW_sym : ∀ u, W (-u) = W u)
    (hK_le : ∀ u, K u ≤ M_K) (hW_le : ∀ u, W u ≤ M_W)
    (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, R < |u| → K u = 0) (hW_supp : ∀ u, R < |u| → W u = 0)
    {b h : ℕ → ℝ} (hbw : IsStronglyConsistentBandwidthPair b h) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ Set.Icc (lo + δ) (hi - δ),
      |nwCondDensity K W (b m) (h m) (Finset.Ico (offset m) (offset m + m))
          (fun k ↦ X k ω) (fun k ↦ Z k ω) x z - f_X x z| < ε := by
  have hb_pos := hbw.1.1; have hh_pos := hbw.1.2.1
  have hh_zero := hbw.1.2.2.1; have hb_zero := hbw.1.2.2.2.1
  have hJ_unif := tendsto_nwJointDensity_sub_expectation_uniform_ae offset hlo hX_meas hZ_meas
    hXZ_indep hfXZ_meas hfXZ_nn hfXZ_int hfXZ_one hXZ_law hK_meas hW_meas hK_kern.nonneg
    hW_kern.nonneg hM_K hM_W hL_K hK_le hW_le hK_lip hb_pos hh_pos hb_zero hh_zero hbw.2.2 z
  have hD_lim := tendsto_nwMarginalDensity_ae offset hZ_meas
    (hXZ_indep.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)) hfZ_meas hfZ_nn hfZ_le
    hZ_law hfZ_cont hW_meas hW_kern hW_sym hM_W hW_le hh_pos hh_zero hbw.2.1
  have hE_bias := tendsto_nwJointExpectation_interior_uniform hδ hr hR hfXZ_nn hfXZ_int
    hfXZ_cont hK_meas hW_meas hK_kern hW_kern hK_le hW_le hK_supp hW_supp hb_pos hh_pos
    hb_zero hh_zero
  have hz_mem : z ∈ Set.Ioo (z - r) (z + r) := ⟨by linarith, by linarith⟩
  have hM₀_pos : 0 < M₀ := by have := hfX_bnd z hz_mem lo ⟨le_rfl, hlo.le⟩; linarith
  filter_upwards [hJ_unif, hD_lim] with ω hω_J hω_D ε hε
  let η₁ : ℝ := ε * f_Z z / 4
  let η₂ : ℝ := min (f_Z z / 2) (ε * f_Z z / (4 * M₀))
  filter_upwards [hω_J (η₁ / 2) (by positivity), hE_bias (η₁ / 2) (by positivity),
    Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hω_D η₂
      (lt_min (half_pos hfZ_pos) (by positivity)))] with m hmJ hmE hmD x hx
  have hx_Icc : x ∈ Set.Icc lo hi := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfX_x := hfX_bnd z hz_mem x hx_Icc
  set J := nwJointDensity K W (b m) (h m) (Finset.Ico (offset m) (offset m + m))
    (fun k ↦ X k ω) (fun k ↦ Z k ω) x z
  set D := nwMarginalDensity W (h m) (Finset.Ico (offset m) (offset m + m)) (fun k ↦ Z k ω) z
  have hD_diff : |D - f_Z z| < η₂ := by simpa only [Real.dist_eq] using hmD
  have hD_ge : f_Z z / 2 < D := by
    have := (abs_lt.mp (lt_of_lt_of_le hD_diff (min_le_left _ _))).1; linarith
  have hD_pos : 0 < D := by linarith
  have hJ_diff : |J - f_X x z * f_Z z| < η₁ := by
    rw [← hfXZ_factor x z]
    exact (abs_sub_le J (nwJointExpectation K W (b m) (h m) f_XZ x z) (f_XZ (x, z))).trans_lt
      (by linarith [hmJ x hx_Icc, hmE x hx])
  rw [nwCondDensity_apply, show J / D - f_X x z =
    ((J - f_X x z * f_Z z) + f_X x z * (f_Z z - D)) / D by field_simp [hD_pos.ne']; ring,
    abs_div, abs_of_pos hD_pos, div_lt_iff₀ hD_pos]
  have hterm2 : |f_X x z * (f_Z z - D)| < ε * f_Z z / 4 := by
    rw [abs_mul, abs_of_nonneg (by linarith [hfX_x.1]), abs_sub_comm]
    calc f_X x z * |D - f_Z z| ≤ M₀ * |D - f_Z z| :=
          mul_le_mul_of_nonneg_right hfX_x.2 (abs_nonneg _)
      _ < M₀ * (ε * f_Z z / (4 * M₀)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hD_diff (min_le_right _ _)) hM₀_pos
      _ = ε * f_Z z / 4 := by field_simp [hM₀_pos.ne']
  have htri := abs_add_le (J - f_X x z * f_Z z) (f_X x z * (f_Z z - D))
  have hεD : ε * (f_Z z / 2) < ε * D := mul_lt_mul_of_pos_left hD_ge hε
  dsimp only [η₁] at hJ_diff; linarith

/-- Boundary-safe almost-sure uniform upper and lower bounds `m₀ / 4 ≤ nwCondDensity ≤ 2 * M₀`
across the entire support interval `[lo, hi]`. -/
theorem eventually_nwCondDensity_bounds_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (offset : ℕ → ℕ) {lo hi r R m₀ M₀ M_fZ M_K M_W L_K : ℝ}
    (hlo : lo < hi) (hr : 0 < r) (hR : 0 < R) (hm₀ : 0 < m₀)
    (hM_K : 0 < M_K) (hM_W : 0 < M_W) (hL_K : 0 < L_K)
    {X Z : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hZ_meas : ∀ k, Measurable (Z k))
    (hXZ_indep : iIndepFun (fun k ω ↦ (X k ω, Z k ω)) μ)
    {f_XZ : ℝ × ℝ → ℝ} {f_X : ℝ → ℝ → ℝ} {f_Z : ℝ → ℝ}
    (hfXZ_meas : Measurable f_XZ) (hfXZ_nn : ∀ p, 0 ≤ f_XZ p)
    (hfXZ_int : Integrable f_XZ (volume.prod volume))
    (hfXZ_one : ∫ p, f_XZ p ∂(volume.prod volume) = 1)
    (hfXZ_factor : ∀ x w, f_XZ (x, w) = f_X x w * f_Z w)
    (hXZ_law : ∀ k, μ.map (fun ω ↦ (X k ω, Z k ω)) =
      (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (f_XZ p))
    (hZ_law : ∀ k, μ.map (Z k) = volume.withDensity fun w ↦ ENNReal.ofReal (f_Z w))
    {z : ℝ} (hfX_bnd : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ x ∈ Set.Icc lo hi,
      m₀ ≤ f_X x w ∧ f_X x w ≤ M₀)
    (hfX_zero : ∀ w ∈ Set.Ioo (z - r) (z + r), ∀ x ∉ Set.Icc lo hi, f_X x w = 0)
    (hfZ_meas : Measurable f_Z) (hfZ_nn : ∀ w, 0 ≤ f_Z w) (hfZ_le : ∀ w, f_Z w ≤ M_fZ)
    (hfZ_cont : ContinuousAt f_Z z) (hfZ_pos : 0 < f_Z z)
    {K W : ℝ → ℝ} (hK_meas : Measurable K) (hW_meas : Measurable W)
    (hK_kern : IsDensityKernel K) (hW_kern : IsDensityKernel W)
    (hK_sym : ∀ u, K (-u) = K u) (hW_sym : ∀ u, W (-u) = W u)
    (hK_le : ∀ u, K u ≤ M_K) (hW_le : ∀ u, W u ≤ M_W)
    (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, R < |u| → K u = 0) (hW_supp : ∀ u, R < |u| → W u = 0)
    {b h : ℕ → ℝ} (hbw : IsStronglyConsistentBandwidthPair b h) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ x ∈ Set.Icc lo hi,
      m₀ / 4 ≤ nwCondDensity K W (b m) (h m) (Finset.Ico (offset m) (offset m + m))
          (fun k ↦ X k ω) (fun k ↦ Z k ω) x z ∧
      nwCondDensity K W (b m) (h m) (Finset.Ico (offset m) (offset m + m))
          (fun k ↦ X k ω) (fun k ↦ Z k ω) x z ≤ 2 * M₀ := by
  have hb_pos := hbw.1.1; have hh_pos := hbw.1.2.1
  have hh_zero := hbw.1.2.2.1; have hb_zero := hbw.1.2.2.2.1
  have hJ_unif := tendsto_nwJointDensity_sub_expectation_uniform_ae offset hlo hX_meas hZ_meas
    hXZ_indep hfXZ_meas hfXZ_nn hfXZ_int hfXZ_one hXZ_law hK_meas hW_meas hK_kern.nonneg
    hW_kern.nonneg hM_K hM_W hL_K hK_le hW_le hK_lip hb_pos hh_pos hb_zero hh_zero hbw.2.2 z
  have hD_lim := tendsto_nwMarginalDensity_ae offset hZ_meas
    (hXZ_indep.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)) hfZ_meas hfZ_nn hfZ_le
    hZ_law hfZ_cont hW_meas hW_kern hW_sym hM_W hW_le hh_pos hh_zero hbw.2.1
  have hE_bnd := eventually_nwJointExpectation_bounds hlo hr hR hm₀ hfXZ_nn hfXZ_int hfXZ_factor
    hfX_bnd hfX_zero hfZ_cont hfZ_pos hK_meas hW_meas hK_kern hW_kern hK_sym hK_le hW_le
    hK_supp hW_supp hb_pos hh_pos hb_zero hh_zero
  have hm₀_le_M₀ : m₀ ≤ M₀ := by
    have h := hfX_bnd z ⟨by linarith, by linarith⟩ lo ⟨le_rfl, hlo.le⟩; exact h.1.trans h.2
  filter_upwards [hJ_unif, hD_lim] with ω hω_J hω_D
  filter_upwards [hω_J ((1 / 16 : ℝ) * m₀ * f_Z z) (by positivity), hE_bnd,
    Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hω_D ((1 / 4 : ℝ) * f_Z z)
      (by positivity))] with m hmJ hmE hmD x hx
  set J := nwJointDensity K W (b m) (h m) (Finset.Ico (offset m) (offset m + m))
    (fun k ↦ X k ω) (fun k ↦ Z k ω) x z
  set D := nwMarginalDensity W (h m) (Finset.Ico (offset m) (offset m + m)) (fun k ↦ Z k ω) z
  have hD_abs := abs_lt.mp (by simpa only [Real.dist_eq] using hmD)
  have hJ_abs := abs_lt.mp (hmJ x hx)
  have hD_pos : 0 < D := by linarith
  have hJ_low : (5 / 16 : ℝ) * m₀ * f_Z z ≤ J := by linarith [(hmE x hx).1]
  have hJ_high : J ≤ (21 / 16 : ℝ) * M₀ * f_Z z := by
    have := mul_le_mul_of_nonneg_right hm₀_le_M₀ hfZ_pos.le; linarith [(hmE x hx).2]
  rw [nwCondDensity_apply]
  refine ⟨(le_div_iff₀ hD_pos).mpr ?_, (div_le_iff₀ hD_pos).mpr ?_⟩ <;> nlinarith

end Papers.arxiv_2502_10317
end
