module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.CarberyWright
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import CslibFrontier.Foundations.BooleanAnalysis.Invariance
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Probability.Multilinear.Bonami
import CslibFrontier.Foundations.Probability.SmoothTests
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harsha–Klivans–Meka (2009) Noise Sensitivity Bound for Polynomial Threshold Functions

This module proves the Harsha–Klivans–Meka (2009) noise sensitivity bound for bounded-degree
polynomial threshold functions on the Boolean hypercube `{0, 1}^ι`, combining:

* Iterative regularity decomposition (fixing heavy-influence coordinates in `R` rounds and
  using hypercontractivity + Paley–Zygmund + Markov to bound the probability of bad leaves);
* The `C⁴` Mossel–O'Donnell–Oleszkiewicz invariance principle with Lipschitz smoothing;
* Multilinear Carbery–Wright Gaussian anti-concentration (`CarberyWright.lean`).

## Main results

* `ptf_noiseSensitivity_le`: For every `k ≥ 1`, there exists `C > 0` such that every degree-`≤ k`
  PTF `f : (ι → Bool) → Bool` satisfies `noiseSensitivity ε f ≤ C * ε ^ (1 / (4 * k + 6))` for all
  `ε ∈ [0, 1/2]`.
-/

public section

namespace Papers.arxiv_2509_26248

open Cslib.BitString ProbabilityTheory MeasureTheory Finset
open scoped BigOperators NNReal

private theorem expect_mul_right {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    (𝔼 x : α, f x * c) = (𝔼 x : α, f x) * c := by
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_mul, div_mul_eq_mul_div]

private theorem expect_mul_left {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    (𝔼 x : α, c * f x) = c * (𝔼 x : α, f x) := by
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, mul_div_assoc]

private theorem expect_sum_finset {α β : Type*} [Fintype α] (s : Finset β)
    (f : β → α → ℝ) :
    (𝔼 x : α, ∑ b ∈ s, f b x) = ∑ b ∈ s, 𝔼 x : α, f b x := by
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (1 - x) ^ m ≤ (m : ℝ) * x := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hpow_le : (1 - x) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

private theorem lipschitz_tent {η : ℝ} (hη : 0 < η) :
    LipschitzWith (1 / η).toNNReal (fun u : ℝ ↦ max 0 (min 1 (2 - |u| / η))) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal (1 / η) (by positivity), Real.dist_eq, Real.dist_eq]
  have h1 : |max (0 : ℝ) (min 1 (2 - |x| / η)) - max 0 (min 1 (2 - |y| / η))| ≤
      |min (1 : ℝ) (2 - |x| / η) - min 1 (2 - |y| / η)| := by
    rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min (1 : ℝ) (2 - |x| / η) - min 1 (2 - |y| / η)| ≤
      |(2 - |x| / η) - (2 - |y| / η)| := by
    rcases le_total (1 : ℝ) (2 - |x| / η) with hx1 | hx1 <;>
      rcases le_total (1 : ℝ) (2 - |y| / η) with hy1 | hy1 <;>
      simp only [min_eq_left, min_eq_right, hx1, hy1, sub_self, abs_zero]
    · exact abs_nonneg _
    · rw [abs_of_nonneg (by linarith)]
      exact (by linarith : 1 - (2 - |y| / η) ≤ (2 - |x| / η) - (2 - |y| / η)).trans (le_abs_self _)
    · rw [abs_of_nonpos (by linarith)]
      exact (by linarith : -(2 - |x| / η - 1) ≤ -((2 - |x| / η) - (2 - |y| / η))).trans
        (neg_le_abs _)
    · exact le_rfl
  have h3 : |(2 - |x| / η) - (2 - |y| / η)| ≤ 1 / η * |x - y| := by
    have hrew : (2 - |x| / η) - (2 - |y| / η) = (|y| - |x|) / η := by ring
    rw [hrew, abs_div, abs_of_pos hη, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by simpa [abs_sub_comm] using abs_abs_sub_abs_le_abs_sub y x)
      hη.le
  exact h1.trans (h2.trans h3)

/-- Noise sensitivity bound for a single `L²`-normalized PTF with bounded sum of squared
influences (`∑ i, influence i p ^ 2 ≤ B`), combining `L²` noise Markov, `C⁴` Invariance +
Lipschitz smoothing, and multilinear Carbery–Wright anti-concentration. -/
private theorem ptf_noiseSensitivity_regular_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (_hk : 1 ≤ k) {f : (ι → Bool) → Bool} {p : (ι → Bool) → ℝ}
    (hpdeg : ∀ S : Finset ι, k < S.card → fourierCoeff p S = 0)
    (hpsign : ∀ x : ι → Bool, 0 < signVal (f x) * p x)
    (hpL2 : (𝔼 x : ι → Bool, p x ^ 2) = 1)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∑ i : ι, influence i p ^ 2 ≤ B)
    {C_cw : ℝ} (_hCcw_pos : 0 < C_cw)
    (hCW : ∀ (c : Finset ι → ℝ), (∀ S, k < S.card → c S = 0) → (0 < ∑ S, c S ^ 2) →
      ∀ {t : ℝ}, 0 < t →
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
          {z | |multilinearEval c z| ≤ t * √(∑ S, c S ^ 2)} ≤
          C_cw * t ^ (1 / ((k : ℝ) + 1 / 10)))
    {ε η : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2) (hη : 0 < η) :
    noiseSensitivity ε f ≤
      C_cw * (2 * η) ^ (1 / ((k : ℝ) + 1 / 10)) +
      16 * (1 / η) * ((9 ^ k / 12 : ℝ) * B) ^ ((1 : ℝ) / 4) +
      4 * (k : ℝ) * ε / η ^ 2 := by
  classical
  -- Pointwise split: if `f x ≠ f (x + P)` then either `|p x| ≤ η` or `η ≤ |p x - p (x + P)|`.
  let ψ : ℝ → ℝ := fun u ↦ max 0 (min 1 (2 - |u| / η))
  have hψ_bound : ∀ x P : ι → Bool,
      (if f x ≠ f (x + P) then (1 : ℝ) else 0) ≤
        ψ (p x) + (p x - p (x + P)) ^ 2 / η ^ 2 := by
    intro x P
    have hψ_nn : 0 ≤ ψ (p x) := le_max_left _ _
    have hsq_nn : 0 ≤ (p x - p (x + P)) ^ 2 / η ^ 2 := by positivity
    split_ifs with hne
    · by_cases hsmall : |p x| ≤ η
      · have hψ1 : ψ (p x) = 1 := by
          have hdiv : |p x| / η ≤ 1 := (div_le_one hη).2 hsmall
          simp only [ψ]
          rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        linarith
      · push Not at hsmall
        have hdiff_ge : |p x| ≤ |p x - p (x + P)| := by
          have hx := hpsign x
          have hy := hpsign (x + P)
          cases hfx : f x <;> cases hfy : f (x + P)
          · exact absurd (hfx.trans hfy.symm) hne
          · rw [hfx, signVal_false, one_mul] at hx
            rw [hfy, signVal_true, neg_one_mul] at hy
            rw [abs_of_pos hx, abs_of_pos (by linarith)]
            linarith
          · rw [hfx, signVal_true, neg_one_mul] at hx
            rw [hfy, signVal_false, one_mul] at hy
            rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
            linarith
          · exact absurd (hfx.trans hfy.symm) hne
        have hge : 1 ≤ (p x - p (x + P)) ^ 2 / η ^ 2 := by
          rw [one_le_div (by positivity), ← sq_abs (p x - p (x + P))]
          exact pow_le_pow_left₀ hη.le (hsmall.le.trans hdiff_ge) 2
        linarith
    · linarith
  have hns_split : noiseSensitivity ε f ≤
      (𝔼 x : ι → Bool, ψ (p x)) +
      (𝔼 x : ι → Bool, bernoulliAverage ε fun P ↦ (p x - p (x + P)) ^ 2) / η ^ 2 := by
    unfold noiseSensitivity
    have h1 : ∀ x : ι → Bool,
        bernoulliAverage ε (fun P ↦ if f x ≠ f (x + P) then (1 : ℝ) else 0) ≤
          ψ (p x) + bernoulliAverage ε (fun P ↦ (p x - p (x + P)) ^ 2) / η ^ 2 := by
      intro x
      have hm := bernoulliAverage_mono hε0 (by linarith) (hψ_bound x)
      have hrew : (fun P ↦ ψ (p x) + (p x - p (x + P)) ^ 2 / η ^ 2) =
          fun P ↦ ψ (p x) + (η ^ 2)⁻¹ * (p x - p (x + P)) ^ 2 :=
        funext fun P ↦ by rw [div_eq_inv_mul]
      rw [hrew, bernoulliAverage_add, bernoulliAverage_const, bernoulliAverage_const_mul,
        ← div_eq_inv_mul] at hm
      exact hm
    calc (𝔼 x, bernoulliAverage ε fun P ↦ if f x ≠ f (x + P) then (1 : ℝ) else 0)
        ≤ 𝔼 x, (ψ (p x) + bernoulliAverage ε (fun P ↦ (p x - p (x + P)) ^ 2) / η ^ 2) :=
          Finset.expect_le_expect fun x _ ↦ h1 x
      _ = (𝔼 x, ψ (p x)) +
            (𝔼 x, bernoulliAverage ε fun P ↦ (p x - p (x + P)) ^ 2) / η ^ 2 := by
          rw [expect_add_distrib, div_eq_mul_inv, ← expect_mul_right]
          simp only [div_eq_mul_inv]
  -- Bound the `L²` noise term: `𝔼_x 𝔼_P[(p x - p (x + P))²] ≤ 4 * k * ε`.
  have hL2_noise : (𝔼 x : ι → Bool, bernoulliAverage ε fun P ↦ (p x - p (x + P)) ^ 2) ≤
      4 * (k : ℝ) * ε := by
    have hexpand : ∀ x P : ι → Bool,
        (p x - p (x + P)) ^ 2 = p x ^ 2 + p (x + P) ^ 2 - 2 * (p x * p (x + P)) := fun x P ↦ by
      ring
    simp_rw [hexpand, bernoulliAverage_sub, bernoulliAverage_add, bernoulliAverage_const,
      bernoulliAverage_const_mul]
    rw [expect_sub_distrib, expect_add_distrib, expect_mul_left]
    have hshift : (𝔼 x : ι → Bool, bernoulliAverage ε fun P ↦ p (x + P) ^ 2) = 1 := by
      have hcomm : (𝔼 x : ι → Bool, bernoulliAverage ε fun P ↦ p (x + P) ^ 2) =
          bernoulliAverage ε (fun P ↦ 𝔼 x : ι → Bool, p (x + P) ^ 2) := by
        simp only [bernoulliAverage, Fintype.expect_eq_sum_div_card, Finset.mul_sum, Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        simp_rw [mul_div_assoc]
      rw [hcomm]
      have hinv : ∀ P : ι → Bool, (𝔼 x : ι → Bool, p (x + P) ^ 2) = 1 := fun P ↦ by
        rw [← hpL2]
        simp only [Fintype.expect_eq_sum_div_card]
        congr 1
        exact Equiv.sum_comp (Equiv.addRight P) (fun y ↦ p y ^ 2)
      simp_rw [hinv, bernoulliAverage_const]
    have hstab : (𝔼 x : ι → Bool, p x * bernoulliAverage ε fun P ↦ p (x + P)) =
        noiseStability (1 - 2 * ε) p := by
      simp only [noiseStability, noiseOp, show (1 - (1 - 2 * ε)) / 2 = ε by ring]
    rw [hpL2, hshift, hstab, noiseStability_eq_sum]
    have hsum_fc : ∑ S : Finset ι, fourierCoeff p S ^ 2 = 1 := by
      rw [← expect_sq_eq_sum_fourierCoeff_sq, hpL2]
    have hdiff : 1 + 1 - 2 * ∑ S : Finset ι, (1 - 2 * ε) ^ S.card * fourierCoeff p S ^ 2 =
        2 * ∑ S : Finset ι, (1 - (1 - 2 * ε) ^ S.card) * fourierCoeff p S ^ 2 := by
      rw [show (1 : ℝ) + 1 = 2 * ∑ S : Finset ι, fourierCoeff p S ^ 2 by rw [hsum_fc]; ring,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ by ring
    rw [hdiff]
    calc 2 * ∑ S : Finset ι, (1 - (1 - 2 * ε) ^ S.card) * fourierCoeff p S ^ 2
        ≤ 2 * ∑ S : Finset ι, (2 * (k : ℝ) * ε) * fourierCoeff p S ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ ↦ ?_) (by norm_num)
          by_cases hS : k < S.card
          · rw [hpdeg S hS]; simp
          · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have h1 := one_sub_pow_le_mul (x := 2 * ε) (by linarith) (by linarith) S.card
            have hSle : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (not_lt.1 hS)
            nlinarith
      _ = 4 * (k : ℝ) * ε := by
          rw [← Finset.mul_sum, hsum_fc]; ring
  -- Bound `𝔼 x, ψ (p x)` by `C⁴` Invariance + `SmoothTests` + Carbery–Wright.
  let P_rad := Measure.pi (fun _ : ι ↦ rademacher)
  let Q_gau := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  let τ : ℝ := ((9 ^ k / 12 : ℝ) * B) ^ ((1 : ℝ) / 4)
  have hτ_nn : 0 ≤ τ := by positivity
  have hτ4 : τ ^ 4 = (9 ^ k / 12 : ℝ) * B := by
    dsimp only [τ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have htotdeg : totalDegree p ≤ k := totalDegree_le_iff_fourierCoeff_eq_zero.2 hpdeg
  have hsmooth := abs_integral_comp_sub_le_of_lipschitzWith
    (P := P_rad) (Q := Q_gau)
    (X := multilinearEval (fourierCoeff p)) (Y := multilinearEval (fourierCoeff p))
    (m := 4) (by norm_num) hτ_nn
    (fun φ C hφ hC ↦ by
      have hXmem : MemLp (multilinearEval (fourierCoeff p)) (4 : ℕ) P_rad :=
        memLp_multilinearEval (fun _ ↦ rademacher) (by norm_num)
          (fun _ ↦ hasInvarianceMoments_rademacher.memLp_four) _
      have hYmem : MemLp (multilinearEval (fourierCoeff p)) (4 : ℕ) Q_gau :=
        memLp_multilinearEval (fun _ ↦ gaussianReal 0 1) (by norm_num)
          (fun _ ↦ hasInvarianceMoments_gaussianReal.memLp_four) _
      have hXint : Integrable (fun z ↦ φ (multilinearEval (fourierCoeff p) z)) P_rad :=
        integrable_comp_of_memLp (n := 3) hφ hC hXmem
      have hYint : Integrable (fun z ↦ φ (multilinearEval (fourierCoeff p) z)) Q_gau :=
        integrable_comp_of_memLp (n := 3) hφ hC hYmem
      refine ⟨hXint, hYint, ?_⟩
      have hinv := abs_expect_comp_sub_integral_comp_multilinearEval_le
        (fun _ : ι ↦ gaussianReal 0 1) (fun _ ↦ hasInvarianceMoments_gaussianReal)
        htotdeg hφ hC
      have hrad_eq : ∫ z, φ (multilinearEval (fourierCoeff p) z) ∂P_rad = 𝔼 x, φ (p x) := by
        rw [integral_pi_rademacher]
        simp_rw [multilinearEval_fourierCoeff_signVal]
      rw [hrad_eq]
      have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
      calc |𝔼 x, φ (p x) - ∫ z, φ (multilinearEval (fourierCoeff p) z) ∂Q_gau|
          ≤ C / 12 * 9 ^ k * ∑ i, influence i p ^ 2 := hinv
        _ ≤ C / 12 * 9 ^ k * B := mul_le_mul_of_nonneg_left hB (by positivity)
        _ = C * τ ^ 4 := by rw [hτ4]; ring)
    (lipschitz_tent hη)
  have hrad_ψ : ∫ z, ψ (multilinearEval (fourierCoeff p) z) ∂P_rad = 𝔼 x, ψ (p x) := by
    rw [integral_pi_rademacher]
    simp_rw [multilinearEval_fourierCoeff_signVal]
  rw [hrad_ψ] at hsmooth
  have hψ_gau_le : ∫ z, ψ (multilinearEval (fourierCoeff p) z) ∂Q_gau ≤
      C_cw * (2 * η) ^ (1 / ((k : ℝ) + 1 / 10)) := by
    let S : Set (ι → ℝ) := {z | |multilinearEval (fourierCoeff p) z| ≤ 2 * η}
    have hSmeas : MeasurableSet S :=
      measurableSet_Iic.preimage (continuous_multilinearEval _).abs.measurable
    have hψ_le_ind : ∀ z : ι → ℝ, ψ (multilinearEval (fourierCoeff p) z) ≤
        S.indicator (1 : (ι → ℝ) → ℝ) z := by
      intro z
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]
        exact max_le (by norm_num) (min_le_left _ _)
      · rw [Set.indicator_of_notMem hz]
        have hgt : 2 * η < |multilinearEval (fourierCoeff p) z| := not_le.1 hz
        have hdiv : 2 < |multilinearEval (fourierCoeff p) z| / η := (lt_div_iff₀ hη).2 hgt
        simp only [ψ]
        exact max_le le_rfl ((min_le_right _ _).trans (by linarith))
    have hψ_cont : Continuous fun z ↦ ψ (multilinearEval (fourierCoeff p) z) :=
      (lipschitz_tent hη).continuous.comp (continuous_multilinearEval _)
    have hψ_int : Integrable (fun z ↦ ψ (multilinearEval (fourierCoeff p) z)) Q_gau :=
      Integrable.of_bound hψ_cont.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le (by norm_num) (min_le_left _ _))
    have hind_int : Integrable (S.indicator (1 : (ι → ℝ) → ℝ)) Q_gau :=
      (integrable_const (1 : ℝ)).indicator hSmeas
    have h1 : ∫ z, ψ (multilinearEval (fourierCoeff p) z) ∂Q_gau ≤ Q_gau.real S := by
      calc ∫ z, ψ (multilinearEval (fourierCoeff p) z) ∂Q_gau
          ≤ ∫ z, S.indicator (1 : (ι → ℝ) → ℝ) z ∂Q_gau :=
            integral_mono hψ_int hind_int hψ_le_ind
        _ = Q_gau.real S := by rw [integral_indicator_one hSmeas]
    have hL2_fc : ∑ S : Finset ι, fourierCoeff p S ^ 2 = 1 := by
      rw [← expect_sq_eq_sum_fourierCoeff_sq, hpL2]
    have hcw_app := hCW (fourierCoeff p) hpdeg (by linarith) (t := 2 * η) (by positivity)
    rw [hL2_fc, Real.sqrt_one, mul_one] at hcw_app
    exact h1.trans hcw_app
  have h16 : (2 * (4 : ℕ) + 2 ^ (4 - 1) : ℝ) * (1 / η) * τ =
      16 * (1 / η) * ((9 ^ k / 12 : ℝ) * B) ^ ((1 : ℝ) / 4) := by
    norm_num [τ]
  have hψ_exp_le : (𝔼 x, ψ (p x)) ≤
      C_cw * (2 * η) ^ (1 / ((k : ℝ) + 1 / 10)) +
      16 * (1 / η) * ((9 ^ k / 12 : ℝ) * B) ^ ((1 : ℝ) / 4) := by
    have habs := (abs_le.1 hsmooth).2
    rw [Real.coe_toNNReal (1 / η) (by positivity)] at habs
    linarith [h16]
  have hnoise_div : (𝔼 x : ι → Bool, bernoulliAverage ε fun P ↦ (p x - p (x + P)) ^ 2) / η ^ 2 ≤
      4 * (k : ℝ) * ε / η ^ 2 :=
    div_le_div_of_nonneg_right hL2_noise (by positivity)
  linarith

/-- Splitting a function on `ι → Bool` along a subset `H : Finset ι` into `H → Bool` and
`{i // i ∉ H} → Bool`. -/
private def splitAssign {ι : Type*} [DecidableEq ι] (H : Finset ι)
    (b : H → Bool) (y : {i : ι // i ∉ H} → Bool) : ι → Bool :=
  fun i ↦ if hi : i ∈ H then b ⟨i, hi⟩ else y ⟨i, hi⟩

private def splitEquiv {ι : Type*} [DecidableEq ι] (H : Finset ι) :
    ((H → Bool) × ({i : ι // i ∉ H} → Bool)) ≃ (ι → Bool) where
  toFun p := splitAssign H p.1 p.2
  invFun x := (fun i ↦ x i.1, fun j ↦ x j.1)
  left_inv p := by
    ext i <;> simp [splitAssign, i.2]
  right_inv x := by
    funext i; by_cases hi : i ∈ H <;> simp [splitAssign, hi]

private theorem expect_split {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Finset ι)
    (g : (ι → Bool) → ℝ) :
    (𝔼 x : ι → Bool, g x) =
      𝔼 b : H → Bool, 𝔼 y : {i : ι // i ∉ H} → Bool, g (splitAssign H b y) := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [← Fintype.card_congr (splitEquiv H), Fintype.card_prod]
  rw [← Equiv.sum_comp (splitEquiv H) g, Fintype.sum_prod_type]
  simp only [splitEquiv, Equiv.coe_fn_mk, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm (Fintype.card (H → Bool) : ℝ)]

private theorem fourierCoeff_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) (p : (ι → Bool) → ℝ) (b : H → Bool) (U : Finset {i : ι // i ∉ H}) :
    fourierCoeff (fun y ↦ p (splitAssign H b y)) U =
      ∑ T : Finset H,
        fourierCoeff p (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
          U.map ⟨Subtype.val, Subtype.val_injective⟩) * chi ℝ T b := by
  let ιH : H ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let ιC : {i : ι // i ∉ H} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hchi_split : ∀ (S : Finset ι) (y : {i : ι // i ∉ H} → Bool),
      chi ℝ S (splitAssign H b y) =
        chi ℝ (S.preimage Subtype.val fun _ _ _ _ h ↦ Subtype.ext h) b *
        chi ℝ (S.preimage Subtype.val fun _ _ _ _ h ↦ Subtype.ext h) y := by
    intro S y
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal, chi_eq_prod_signVal]
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ H)]
    congr 1
    · refine (Finset.prod_bij (fun (i : H) _ ↦ i.1)
        (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_preimage.1 hi, i.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.1 hx).2⟩,
          Finset.mem_preimage.2 (Finset.mem_filter.1 hx).1, rfl⟩)
        (fun i _ ↦ by simp [splitAssign, i.2])).symm
    · refine (Finset.prod_bij (fun (j : {i : ι // i ∉ H}) _ ↦ j.1)
        (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_preimage.1 hj, j.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.1 hx).2⟩,
          Finset.mem_preimage.2 (Finset.mem_filter.1 hx).1, rfl⟩)
        (fun j _ ↦ by simp [splitAssign, j.2])).symm
  have hp_eq : (fun y : {i : ι // i ∉ H} → Bool ↦ p (splitAssign H b y)) =
      fun y ↦ ∑ U' : Finset {i : ι // i ∉ H},
        (∑ T : Finset H, fourierCoeff p (T.map ιH ∪ U'.map ιC) * chi ℝ T b) * chi ℝ U' y := by
    funext y
    rw [← sum_fourierCoeff_mul_chi p (splitAssign H b y)]
    let eSet : (Finset H × Finset {i : ι // i ∉ H}) ≃ Finset ι :=
      { toFun := fun q ↦ q.1.map ιH ∪ q.2.map ιC
        invFun := fun S ↦ (S.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h),
          S.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h))
        left_inv := by
          rintro ⟨T, U'⟩
          dsimp only
          refine Prod.ext (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_)
          · constructor
            · intro hx
              dsimp only at hx
              have hx' := Finset.mem_preimage.1 hx
              rcases Finset.mem_union.1 hx' with h1 | h2
              · obtain ⟨a, ha, h⟩ := Finset.mem_map.1 h1
                exact Subtype.ext h ▸ ha
              · obtain ⟨a, _, h⟩ := Finset.mem_map.1 h2
                change a.1 = x.1 at h
                exact absurd (h ▸ x.2) a.2
            · intro hx
              dsimp only
              exact Finset.mem_preimage.2 (Finset.mem_union_left _ (Finset.mem_map.2 ⟨x, hx, rfl⟩))
          · constructor
            · intro hx
              dsimp only at hx
              have hx' := Finset.mem_preimage.1 hx
              rcases Finset.mem_union.1 hx' with h1 | h2
              · obtain ⟨a, _, h⟩ := Finset.mem_map.1 h1
                change a.1 = x.1 at h
                exact absurd (h ▸ a.2) x.2
              · obtain ⟨a, ha, h⟩ := Finset.mem_map.1 h2
                exact Subtype.ext h ▸ ha
            · intro hx
              dsimp only
              exact Finset.mem_preimage.2 (Finset.mem_union_right _ (Finset.mem_map.2 ⟨x, hx, rfl⟩))
        right_inv := fun S ↦ Finset.ext fun i ↦ by
          dsimp only
          constructor
          · intro hi
            rcases Finset.mem_union.1 hi with h1 | h2
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h1
              exact Finset.mem_preimage.1 ha
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h2
              exact Finset.mem_preimage.1 ha
          · intro hi
            by_cases hiH : i ∈ H
            · exact Finset.mem_union_left _
                (Finset.mem_map.2 ⟨⟨i, hiH⟩, Finset.mem_preimage.2 hi, rfl⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_map.2 ⟨⟨i, hiH⟩, Finset.mem_preimage.2 hi, rfl⟩) }
    rw [← Equiv.sum_comp eSet, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun U' _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hsplit := hchi_split (eSet (T, U')) y
    have hinv := eSet.left_inv (T, U')
    have h1 : (eSet (T, U')).preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h) = T :=
      congrArg Prod.fst hinv
    have h2 : (eSet (T, U')).preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h) = U' :=
      congrArg Prod.snd hinv
    rw [hsplit, h1, h2, mul_assoc]
    rfl
  rw [hp_eq, fourierCoeff_sum_mul_chi]

private theorem expect_sq_sum_sq_lowDegree_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] {k : ℕ} (g : β → (α → Bool) → ℝ)
    (hg : ∀ u : β, ∀ T : Finset α, k < T.card → fourierCoeff (g u) T = 0) :
    (𝔼 b : α → Bool, (∑ u : β, g u b ^ 2) ^ 2) ≤
      (9 : ℝ) ^ k * (∑ u : β, 𝔼 b : α → Bool, g u b ^ 2) ^ 2 := by
  have hexp : ∀ b : α → Bool, (∑ u : β, g u b ^ 2) ^ 2 =
      ∑ u₁ : β, ∑ u₂ : β, g u₁ b ^ 2 * g u₂ b ^ 2 := fun b ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp, expect_sum_finset]
  have hcs : ∀ u₁ u₂ : β, (𝔼 b : α → Bool, g u₁ b ^ 2 * g u₂ b ^ 2) ≤
      (9 : ℝ) ^ k * (𝔼 b : α → Bool, g u₁ b ^ 2) * (𝔼 b : α → Bool, g u₂ b ^ 2) := by
    intro u₁ u₂
    have hbon1 : (𝔼 b, g u₁ b ^ 4) ≤ (9 : ℝ) ^ k * (𝔼 b, g u₁ b ^ 2) ^ 2 :=
      expect_pow_four_le_of_fourierCoeff_eq_zero (hg u₁)
    have hbon2 : (𝔼 b, g u₂ b ^ 4) ≤ (9 : ℝ) ^ k * (𝔼 b, g u₂ b ^ 2) ^ 2 :=
      expect_pow_four_le_of_fourierCoeff_eq_zero (hg u₂)
    have hsq_le : (𝔼 b : α → Bool, g u₁ b ^ 2 * g u₂ b ^ 2) ^ 2 ≤
        (𝔼 b : α → Bool, g u₁ b ^ 4) * (𝔼 b : α → Bool, g u₂ b ^ 4) := by
      have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α → Bool))
        (fun b ↦ g u₁ b ^ 2) (fun b ↦ g u₂ b ^ 2)
      simp only [Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← sq]
      have hcard_pos : (0 : ℝ) < (Fintype.card (α → Bool) : ℝ) ^ 2 := by positivity
      refine div_le_div_of_nonneg_right ?_ hcard_pos.le
      have h4 : ∀ u : β, (∑ b : α → Bool, (g u b ^ 2) ^ 2) = ∑ b : α → Bool, g u b ^ 4 :=
        fun u ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rwa [h4 u₁, h4 u₂] at hsum_cs
    have hnn_lhs : 0 ≤ 𝔼 b : α → Bool, g u₁ b ^ 2 * g u₂ b ^ 2 :=
      Finset.expect_nonneg fun _ _ ↦ by positivity
    have hnn_rhs : 0 ≤ (9 : ℝ) ^ k * (𝔼 b, g u₁ b ^ 2) * (𝔼 b, g u₂ b ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _))
        (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq_rhs : (𝔼 b : α → Bool, g u₁ b ^ 2 * g u₂ b ^ 2) ^ 2 ≤
        ((9 : ℝ) ^ k * (𝔼 b, g u₁ b ^ 2) * (𝔼 b, g u₂ b ^ 2)) ^ 2 := by
      calc (𝔼 b : α → Bool, g u₁ b ^ 2 * g u₂ b ^ 2) ^ 2
          ≤ (𝔼 b, g u₁ b ^ 4) * (𝔼 b, g u₂ b ^ 4) := hsq_le
        _ ≤ ((9 : ℝ) ^ k * (𝔼 b, g u₁ b ^ 2) ^ 2) * ((9 : ℝ) ^ k * (𝔼 b, g u₂ b ^ 2) ^ 2) :=
            mul_le_mul hbon1 hbon2 (Finset.expect_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = ((9 : ℝ) ^ k * (𝔼 b, g u₁ b ^ 2) * (𝔼 b, g u₂ b ^ 2)) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ hnn_lhs hnn_rhs two_ne_zero).1 hsq_rhs
  calc ∑ u₁ : β, ∑ u₂ : β, (𝔼 b : α → Bool, g u₁ b ^ 2 * g u₂ b ^ 2)
      ≤ ∑ u₁ : β, ∑ u₂ : β,
          (9 : ℝ) ^ k * (𝔼 b, g u₁ b ^ 2) * (𝔼 b, g u₂ b ^ 2) :=
        Finset.sum_le_sum fun u₁ _ ↦ Finset.sum_le_sum fun u₂ _ ↦ hcs u₁ u₂
    _ = (9 : ℝ) ^ k * (∑ u : β, 𝔼 b, g u b ^ 2) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₂ _ ↦ by ring

private theorem noiseSensitivity_le_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (f : (ι → Bool) → Bool) :
    noiseSensitivity ε f ≤
      (H.card : ℝ) * ε +
      𝔼 b : H → Bool,
        noiseSensitivity ε (fun y : {i : ι // i ∉ H} → Bool ↦ f (splitAssign H b y)) := by
  classical
  unfold noiseSensitivity
  rw [expect_split H]
  have hber_split : ∀ (g : (ι → Bool) → ℝ),
      bernoulliAverage ε g =
        bernoulliAverage ε (fun P₁ : H → Bool ↦
          bernoulliAverage ε (fun P₂ : {i : ι // i ∉ H} → Bool ↦ g (splitAssign H P₁ P₂))) := by
    intro g
    simp only [bernoulliAverage, Finset.mul_sum]
    rw [← Equiv.sum_comp (splitEquiv H), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun P₁ _ ↦ Finset.sum_congr rfl fun P₂ _ ↦ ?_
    rw [← mul_assoc]
    congr 1
    simp only [splitEquiv, Equiv.coe_fn_mk, bernoulliWeight]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ H)]
    congr 1
    · refine (Finset.prod_bij (fun (i : H) _ ↦ i.1)
        (fun i _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.1 hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ by simp [splitAssign, i.2])).symm
    · refine (Finset.prod_bij (fun (j : {i : ι // i ∉ H}) _ ↦ j.1)
        (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.1 hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ ↦ by simp [splitAssign, j.2])).symm
  have hpoint : ∀ (b : H → Bool) (y : {i : ι // i ∉ H} → Bool),
      bernoulliAverage ε
          (fun P ↦ if f (splitAssign H b y) ≠ f (splitAssign H b y + P) then 1 else 0) ≤
        (H.card : ℝ) * ε +
        bernoulliAverage ε (fun P₂ : {i : ι // i ∉ H} → Bool ↦
          if f (splitAssign H b y) ≠ f (splitAssign H b (y + P₂)) then (1 : ℝ) else 0) := by
    intro b y
    rw [hber_split]
    have hsplit_add : ∀ P₁ P₂, splitAssign H b y + splitAssign H P₁ P₂ =
        splitAssign H (b + P₁) (y + P₂) := fun P₁ P₂ ↦ by
      funext i; by_cases hi : i ∈ H <;> simp [splitAssign, hi]
    simp_rw [hsplit_add]
    let g₁ (P₁ : H → Bool) : ℝ := bernoulliAverage ε fun P₂ ↦
      if f (splitAssign H b y) ≠ f (splitAssign H (b + P₁) (y + P₂)) then (1 : ℝ) else 0
    have hg₁_le1 : ∀ P₁, g₁ P₁ ≤ 1 := fun P₁ ↦ by
      simpa only [bernoulliAverage_const] using bernoulliAverage_mono hε0 hε1 (g := fun _ ↦ (1 : ℝ))
        fun P₂ ↦ by split_ifs <;> norm_num
    have hzero_term : g₁ (0 : H → Bool) = bernoulliAverage ε fun P₂ ↦
        if f (splitAssign H b y) ≠ f (splitAssign H b (y + P₂)) then (1 : ℝ) else 0 := by
      simp [g₁]
    have hwt_nn : ∀ P₁ : H → Bool, 0 ≤ bernoulliWeight ε P₁ := fun P₁ ↦
      Finset.prod_nonneg fun i _ ↦ by cases P₁ i <;> simp <;> linarith
    have hwt0_le1 : bernoulliWeight ε (0 : H → Bool) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i _ ↦ by simp [Bool.zero_eq_false]; linarith)
        (fun i _ ↦ by simp [Bool.zero_eq_false]; linarith)
    have hwt0_eq : bernoulliWeight ε (0 : H → Bool) = (1 - ε) ^ H.card := by
      simp [bernoulliWeight, Bool.zero_eq_false]
    have hsum_wt : ∑ P₁ : H → Bool, bernoulliWeight ε P₁ = 1 := by
      simpa [bernoulliAverage] using bernoulliAverage_const (ι := H) ε (1 : ℝ)
    calc bernoulliAverage ε g₁
        = bernoulliWeight ε 0 * g₁ 0 +
            ∑ P₁ ∈ Finset.univ.erase (0 : H → Bool), bernoulliWeight ε P₁ * g₁ P₁ := by
          simp only [bernoulliAverage]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : H → Bool))]
      _ ≤ 1 * g₁ 0 + ∑ P₁ ∈ Finset.univ.erase (0 : H → Bool), bernoulliWeight ε P₁ * 1 := by
          refine add_le_add ?_ (Finset.sum_le_sum fun P₁ _ ↦
            mul_le_mul_of_nonneg_left (hg₁_le1 P₁) (hwt_nn P₁))
          have h0nn : 0 ≤ g₁ 0 := by
            simpa only [bernoulliAverage_const] using
              bernoulliAverage_mono hε0 hε1 (f := fun _ ↦ (0 : ℝ))
                fun P₂ ↦ by split_ifs <;> norm_num
          exact mul_le_mul_of_nonneg_right hwt0_le1 h0nn
      _ = g₁ 0 + (1 - (1 - ε) ^ H.card) := by
          rw [one_mul]
          congr 1
          simp_rw [mul_one]
          have := Finset.add_sum_erase Finset.univ (bernoulliWeight ε)
            (Finset.mem_univ (0 : H → Bool))
          rw [hsum_wt, hwt0_eq] at this
          linarith
      _ ≤ (H.card : ℝ) * ε + g₁ 0 := by
          have := one_sub_pow_le_mul hε0 hε1 H.card
          linarith
      _ = (H.card : ℝ) * ε + bernoulliAverage ε fun P₂ ↦
            if f (splitAssign H b y) ≠ f (splitAssign H b (y + P₂)) then (1 : ℝ) else 0 := by
          rw [hzero_term]
  calc (𝔼 b : H → Bool, 𝔼 y : {i : ι // i ∉ H} → Bool,
          bernoulliAverage ε fun P ↦
            if f (splitAssign H b y) ≠ f (splitAssign H b y + P) then 1 else 0)
      ≤ 𝔼 b : H → Bool, 𝔼 y : {i : ι // i ∉ H} → Bool,
          ((H.card : ℝ) * ε + bernoulliAverage ε fun P₂ ↦
            if f (splitAssign H b y) ≠ f (splitAssign H b (y + P₂)) then 1 else 0) :=
        Finset.expect_le_expect fun b _ ↦ Finset.expect_le_expect fun y _ ↦ hpoint b y
    _ = (H.card : ℝ) * ε +
          𝔼 b : H → Bool, 𝔼 y : {i : ι // i ∉ H} → Bool,
            bernoulliAverage ε fun P₂ ↦
              if f (splitAssign H b y) ≠ f (splitAssign H b (y + P₂)) then 1 else 0 := by
        simp_rw [expect_add_distrib, Fintype.expect_const]

/-- Iterative regularity-round induction (zero explicit tree types needed): for every `R : ℕ`,
`τ, η > 0`, `ε ∈ [0, 1/2]`, and degree-`≤ k` PTF `f`, `noiseSensitivity ε f` is bounded by the
sum of `R` query-hit terms, geometric bad-leaf failure `(1 - 1 / (8 * 9^k))^R`, and the single-leaf
regular bound. -/
private theorem ptf_noiseSensitivity_induction_rounds.{u} {k : ℕ} (hk : 1 ≤ k)
    {C_cw : ℝ} (hCcw_pos : 0 < C_cw)
    (hCW : ∀ {ι : Type u} [Fintype ι] (c : Finset ι → ℝ),
      (∀ S, k < S.card → c S = 0) → (0 < ∑ S, c S ^ 2) →
      ∀ {t : ℝ}, 0 < t →
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
          {z | |multilinearEval c z| ≤ t * √(∑ S, c S ^ 2)} ≤
          C_cw * t ^ (1 / ((k : ℝ) + 1 / 10)))
    {ε τ η : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2) (hτ : 0 < τ) (hη : 0 < η) :
    ∀ (R : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      IsPTF k f →
      noiseSensitivity ε f ≤
        (R : ℝ) * ((k : ℝ) / τ) * ε +
        (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ R +
        (C_cw * (2 * η) ^ (1 / ((k : ℝ) + 1 / 10)) +
          16 * (1 / η) * ((9 ^ k / 12 : ℝ) * (32 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ)) ^
            ((1 : ℝ) / 4) +
          4 * (k : ℝ) * ε / η ^ 2) := by
  let L_reg : ℝ :=
    C_cw * (2 * η) ^ (1 / ((k : ℝ) + 1 / 10)) +
    16 * (1 / η) * ((9 ^ k / 12 : ℝ) * (32 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ)) ^ ((1 : ℝ) / 4) +
    4 * (k : ℝ) * ε / η ^ 2
  have hLreg_nn : 0 ≤ L_reg := by positivity
  intro R
  induction R with
  | zero =>
    intro ι _ _ f _
    have h1 : noiseSensitivity ε f ≤ 1 := (noiseSensitivity_mem_Icc hε0 (by linarith) f).2
    simp only [Nat.cast_zero, zero_mul, pow_zero, zero_add]
    linarith
  | succ r ih =>
    intro ι _ _ f hf
    classical
    obtain ⟨p₀, hp₀deg, hp₀sign⟩ := isPTF_iff.1 hf
    -- Rescale `p₀` so that `𝔼[p^2] = 1`.
    have hp₀L2_pos : 0 < 𝔼 x : ι → Bool, p₀ x ^ 2 := by
      rw [Fintype.expect_eq_sum_div_card]
      refine div_pos (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨fun _ ↦ false, Finset.mem_univ _, ?_⟩) (by positivity)
      have hne : p₀ (fun _ ↦ false) ≠ 0 := by
        have := hp₀sign (fun _ ↦ false)
        intro h0; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
      exact sq_pos_of_ne_zero hne
    let s := √(𝔼 x : ι → Bool, p₀ x ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.2 hp₀L2_pos
    let p : (ι → Bool) → ℝ := fun x ↦ p₀ x / s
    have hpdeg : ∀ S : Finset ι, k < S.card → fourierCoeff p S = 0 := fun S hS ↦ by
      have : p = fun x ↦ s⁻¹ * p₀ x := funext fun x ↦ by simp [p, div_eq_inv_mul]
      rw [this, fourierCoeff_const_mul, hp₀deg S hS, mul_zero]
    have hpsign : ∀ x : ι → Bool, 0 < signVal (f x) * p x := fun x ↦ by
      simp only [p, ← mul_div_assoc]; exact div_pos (hp₀sign x) hs_pos
    have hpL2 : (𝔼 x : ι → Bool, p x ^ 2) = 1 := by
      have hrew : (fun x : ι → Bool ↦ p x ^ 2) = fun x ↦ p₀ x ^ 2 * (s ^ 2)⁻¹ :=
        funext fun x ↦ by dsimp only [p]; rw [div_pow, div_eq_mul_inv]
      rw [hrew, expect_mul_right, Real.sq_sqrt hp₀L2_pos.le, mul_inv_cancel₀ hp₀L2_pos.ne']
    -- Heavy coordinate set `H = {i | τ < influence i p}`, size `≤ k / τ`.
    let H : Finset ι := Finset.univ.filter fun i : ι ↦ τ < influence i p
    have hsum_inf : ∑ i : ι, influence i p ≤ (k : ℝ) := by
      have htot : ∑ i : ι, influence i p = ∑ S : Finset ι, (S.card : ℝ) * fourierCoeff p S ^ 2 := by
        simpa [totalInfluence] using totalInfluence_eq_sum_card_mul_fourierCoeff_sq p
      rw [htot]
      have hsum_fc : ∑ S : Finset ι, fourierCoeff p S ^ 2 = 1 := by
        rw [← expect_sq_eq_sum_fourierCoeff_sq, hpL2]
      calc ∑ S : Finset ι, (S.card : ℝ) * fourierCoeff p S ^ 2
          ≤ ∑ S : Finset ι, (k : ℝ) * fourierCoeff p S ^ 2 := by
            refine Finset.sum_le_sum fun S _ ↦ ?_
            by_cases hS : k < S.card
            · rw [hpdeg S hS]; simp
            · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (not_lt.1 hS)) (sq_nonneg _)
        _ = (k : ℝ) := by rw [← Finset.mul_sum, hsum_fc, mul_one]
    have hHcard : (H.card : ℝ) ≤ (k : ℝ) / τ := by
      rw [le_div_iff₀ hτ]
      calc (H.card : ℝ) * τ = ∑ _i ∈ H, τ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ H, influence i p := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.1 hi).2.le
        _ ≤ ∑ i : ι, influence i p :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
              influence_nonneg i p
        _ ≤ (k : ℝ) := hsum_inf
    -- Restricted polynomials `p_b` on `Hᶜ = {i // i ∉ H}`.
    let pb (b : H → Bool) (y : {i : ι // i ∉ H} → Bool) : ℝ := p (splitAssign H b y)
    let fb (b : H → Bool) (y : {i : ι // i ∉ H} → Bool) : Bool := f (splitAssign H b y)
    have hpb_deg : ∀ b U, k < U.card → fourierCoeff (pb b) U = 0 := by
      intro b U hU
      rw [fourierCoeff_restrict]
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      have hcard_ge : U.card ≤ (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
          U.map ⟨Subtype.val, Subtype.val_injective⟩).card := by
        calc U.card = (U.map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
          _ ≤ _ := Finset.card_le_card Finset.subset_union_right
      rw [hpdeg _ (lt_of_lt_of_le hU hcard_ge), zero_mul]
    have hfb_ptf : ∀ b : H → Bool, IsPTF k (fb b) := fun b ↦
      isPTF_iff.2 ⟨pb b, hpb_deg b, fun y ↦ hpsign (splitAssign H b y)⟩
    -- Second-moment statistics of `F(b) = 𝔼_y[pb b y ^ 2]` and `G(b) = ∑_j Inf_j[pb b] ^ 2`.
    let F (b : H → Bool) : ℝ := 𝔼 y : {i : ι // i ∉ H} → Bool, pb b y ^ 2
    let G (b : H → Bool) : ℝ := ∑ j : {i : ι // i ∉ H}, influence j (pb b) ^ 2
    let cCoeff (U : Finset {i : ι // i ∉ H}) (b : H → Bool) : ℝ := fourierCoeff (pb b) U
    have hcCoeff_deg : ∀ U T, k < T.card → fourierCoeff (cCoeff U) T = 0 := by
      intro U T hT
      have hfun : cCoeff U = fun b ↦ ∑ T' : Finset H,
          fourierCoeff p (T'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
            U.map ⟨Subtype.val, Subtype.val_injective⟩) * chi ℝ T' b :=
        funext fun b ↦ fourierCoeff_restrict H p b U
      rw [hfun, fourierCoeff_sum_mul_chi]
      have hcard_ge : T.card ≤ (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
          U.map ⟨Subtype.val, Subtype.val_injective⟩).card := by
        calc T.card = (T.map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
          _ ≤ _ := Finset.card_le_card Finset.subset_union_left
      exact hpdeg _ (lt_of_lt_of_le hT hcard_ge)
    have hF_eq : ∀ b, F b = ∑ U : Finset {i : ι // i ∉ H}, cCoeff U b ^ 2 := fun b ↦
      expect_sq_eq_sum_fourierCoeff_sq (pb b)
    have hEF : (𝔼 b : H → Bool, F b) = 1 := by
      rw [← hpL2, expect_split H]
    have hEF2 : (𝔼 b : H → Bool, F b ^ 2) ≤ (9 : ℝ) ^ k := by
      simp_rw [hF_eq]
      have h1 := expect_sq_sum_sq_lowDegree_le cCoeff hcCoeff_deg
      have hsum_eq : (∑ U : Finset {i : ι // i ∉ H}, 𝔼 b : H → Bool, cCoeff U b ^ 2) = 1 := by
        rw [← expect_sum_finset]; simpa only [← hF_eq] using hEF
      rw [hsum_eq, one_pow, mul_one] at h1
      exact h1
    have hEG : (𝔼 b : H → Bool, G b) ≤ (k : ℝ) * (9 : ℝ) ^ k * τ := by
      simp only [G, expect_sum_finset]
      have hinf_eq : ∀ j : {i : ι // i ∉ H},
          (𝔼 b : H → Bool, influence j (pb b) ^ 2) ≤ (9 : ℝ) ^ k * influence j.1 p ^ 2 := by
        intro j
        have hinf_sum : ∀ b, influence j (pb b) =
            ∑ U : {U : Finset {i : ι // i ∉ H} // j ∈ U}, cCoeff U.1 b ^ 2 := fun b ↦ by
          rw [influence_eq_sum_fourierCoeff_sq]
          exact Finset.sum_subtype (Finset.univ.filter fun U : Finset {i : ι // i ∉ H} ↦ j ∈ U)
            (fun U ↦ by simp) (fun U ↦ cCoeff U b ^ 2)
        simp_rw [hinf_sum]
        have h1 := expect_sq_sum_sq_lowDegree_le (fun U : {U // j ∈ U} ↦ cCoeff U.1)
          (fun U ↦ hcCoeff_deg U.1)
        have hEinf : (∑ U : {U : Finset {i : ι // i ∉ H} // j ∈ U},
            𝔼 b : H → Bool, cCoeff U.1 b ^ 2) = influence j.1 p := by
          rw [← expect_sum_finset]
          simp_rw [← hinf_sum]
          have hsub_eq : ∀ U : Finset {i : ι // i ∉ H},
              (𝔼 b : H → Bool, cCoeff U b ^ 2) =
                ∑ T : Finset H,
                  fourierCoeff p (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
                    U.map ⟨Subtype.val, Subtype.val_injective⟩) ^ 2 := fun U ↦ by
            have hfun : cCoeff U = fun b ↦ ∑ T : Finset H,
                fourierCoeff p (T.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
                  U.map ⟨Subtype.val, Subtype.val_injective⟩) * chi ℝ T b :=
              funext fun b ↦ fourierCoeff_restrict H p b U
            rw [expect_sq_eq_sum_fourierCoeff_sq, hfun]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [fourierCoeff_sum_mul_chi]
          simp_rw [influence_eq_sum_fourierCoeff_sq]
          change (𝔼 b : H → Bool, ∑ U ∈ Finset.univ.filter (fun U ↦ j ∈ U), cCoeff U b ^ 2) = _
          rw [expect_sum_finset]
          simp_rw [hsub_eq]
          rw [Finset.sum_comm, ← Finset.sum_product']
          -- Reindex `(T, U)` with `j ∈ U` to `S ⊆ ι` with `j.1 ∈ S`.
          refine Finset.sum_bij
            (fun (q : Finset H × Finset {i : ι // i ∉ H}) _ ↦
              q.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
                q.2.map ⟨Subtype.val, Subtype.val_injective⟩)
            ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · rintro ⟨T, U⟩ hq
            have hU := (Finset.mem_filter.1 (Finset.mem_product.1 hq).2).2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
              Finset.mem_union_right _ (Finset.mem_map.2 ⟨j, hU, rfl⟩)⟩
          · rintro ⟨T₁, U₁⟩ _ ⟨T₂, U₂⟩ _ heq
            refine Prod.ext ?_ ?_ <;> ext x
            · constructor <;> intro hx
              · have hmem : x.1 ∈ T₂.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
                    U₂.map ⟨Subtype.val, Subtype.val_injective⟩ :=
                  heq ▸ Finset.mem_union_left _ (Finset.mem_map.2 ⟨x, hx, rfl⟩)
                rcases Finset.mem_union.1 hmem with h1 | h2
                · obtain ⟨a, ha, hax⟩ := Finset.mem_map.1 h1
                  exact Subtype.ext hax ▸ ha
                · obtain ⟨a, _, hax⟩ := Finset.mem_map.1 h2
                  change a.1 = x.1 at hax
                  exact absurd (hax ▸ x.2) a.2
              · have hmem : x.1 ∈ T₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
                    U₁.map ⟨Subtype.val, Subtype.val_injective⟩ :=
                  heq.symm ▸ Finset.mem_union_left _ (Finset.mem_map.2 ⟨x, hx, rfl⟩)
                rcases Finset.mem_union.1 hmem with h1 | h2
                · obtain ⟨a, ha, hax⟩ := Finset.mem_map.1 h1
                  exact Subtype.ext hax ▸ ha
                · obtain ⟨a, _, hax⟩ := Finset.mem_map.1 h2
                  change a.1 = x.1 at hax
                  exact absurd (hax ▸ x.2) a.2
            · constructor <;> intro hx
              · have hmem : x.1 ∈ T₂.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
                    U₂.map ⟨Subtype.val, Subtype.val_injective⟩ :=
                  heq ▸ Finset.mem_union_right _ (Finset.mem_map.2 ⟨x, hx, rfl⟩)
                rcases Finset.mem_union.1 hmem with h1 | h2
                · obtain ⟨a, _, hax⟩ := Finset.mem_map.1 h1
                  change a.1 = x.1 at hax
                  exact absurd (hax ▸ a.2) x.2
                · obtain ⟨a, ha, hax⟩ := Finset.mem_map.1 h2
                  exact Subtype.ext hax ▸ ha
              · have hmem : x.1 ∈ T₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
                    U₁.map ⟨Subtype.val, Subtype.val_injective⟩ :=
                  heq.symm ▸ Finset.mem_union_right _ (Finset.mem_map.2 ⟨x, hx, rfl⟩)
                rcases Finset.mem_union.1 hmem with h1 | h2
                · obtain ⟨a, _, hax⟩ := Finset.mem_map.1 h1
                  change a.1 = x.1 at hax
                  exact absurd (hax ▸ a.2) x.2
                · obtain ⟨a, ha, hax⟩ := Finset.mem_map.1 h2
                  exact Subtype.ext hax ▸ ha
          · intro S hS
            have hjS : j.1 ∈ S := (Finset.mem_filter.1 hS).2
            let T := S.preimage (Subtype.val : H → ι) fun _ _ _ _ h ↦ Subtype.ext h
            let U := S.preimage (Subtype.val : {i : ι // i ∉ H} → ι) fun _ _ _ _ h ↦ Subtype.ext h
            have hjU : j ∈ U := Finset.mem_preimage.2 hjS
            refine ⟨(T, U), Finset.mem_product.2 ⟨Finset.mem_univ _,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hjU⟩⟩, Finset.ext fun i ↦ ?_⟩
            simp only [T, U, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
            by_cases hi : i ∈ H
            · exact ⟨fun h ↦ by
                  rcases h with ⟨⟨a, _⟩, ha, rfl⟩ | ⟨⟨a, _⟩, ha, rfl⟩ <;>
                    exact Finset.mem_preimage.1 ha,
                fun h ↦ Or.inl ⟨⟨i, hi⟩, Finset.mem_preimage.2 h, rfl⟩⟩
            · exact ⟨fun h ↦ by
                  rcases h with ⟨⟨a, _⟩, ha, rfl⟩ | ⟨⟨a, _⟩, ha, rfl⟩ <;>
                    exact Finset.mem_preimage.1 ha,
                fun h ↦ Or.inr ⟨⟨i, hi⟩, Finset.mem_preimage.2 h, rfl⟩⟩
        rwa [hEinf] at h1
      calc ∑ j : {i : ι // i ∉ H}, 𝔼 b : H → Bool, influence j (pb b) ^ 2
          ≤ ∑ j : {i : ι // i ∉ H}, (9 : ℝ) ^ k * influence j.1 p ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hinf_eq j
        _ ≤ ∑ j : {i : ι // i ∉ H}, (9 : ℝ) ^ k * (τ * influence j.1 p) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hj_le : influence j.1 p ≤ τ := by
              have hnot : j.1 ∉ H := j.2
              simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
              exact hnot
            rw [sq]; exact mul_le_mul_of_nonneg_right hj_le (influence_nonneg j.1 p)
        _ = (9 : ℝ) ^ k * τ * ∑ j : {i : ι // i ∉ H}, influence j.1 p := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ (9 : ℝ) ^ k * τ * ∑ i : ι, influence i p := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            let emb : {i : ι // i ∉ H} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
            have hmap : ∑ j : {i : ι // i ∉ H}, influence j.1 p =
                ∑ i ∈ (Finset.univ : Finset {i : ι // i ∉ H}).map emb, influence i p := by
              rw [Finset.sum_map]; rfl
            rw [hmap]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
              influence_nonneg i p
        _ ≤ (k : ℝ) * (9 : ℝ) ^ k * τ := by
            have h9τ : 0 ≤ (9 : ℝ) ^ k * τ := by positivity
            nlinarith [hsum_inf]
    -- Paley–Zygmund on `F` + Markov on `G` ⇒ `Good` has density `≥ 1 / (8 * 9^k)`.
    let Good : Finset (H → Bool) :=
      Finset.univ.filter fun b ↦ 1 / 2 ≤ F b ∧ G b ≤ 8 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ
    let S_F : Finset (H → Bool) := Finset.univ.filter fun b ↦ 1 / 2 ≤ F b
    let S_G : Finset (H → Bool) :=
      Finset.univ.filter fun b ↦ 8 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ < G b
    have hSF_ge : 1 / (4 * (9 : ℝ) ^ k) ≤ (S_F.card : ℝ) / (Fintype.card (H → Bool) : ℝ) := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (H → Bool) : ℝ) := by positivity
      have hsum_F : (Fintype.card (H → Bool) : ℝ) = ∑ b : H → Bool, F b := by
        rw [Fintype.expect_eq_sum_div_card, div_eq_iff hcard_pos.ne'] at hEF
        linarith
      have hsplit_F : ∑ b : H → Bool, F b ≤
          (1 / 2 : ℝ) * (Fintype.card (H → Bool) : ℝ) + ∑ b ∈ S_F, F b := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : H → Bool ↦ 1 / 2 ≤ F b)]
        have hnot : ∑ b ∈ Finset.univ.filter (fun b : H → Bool ↦ ¬1 / 2 ≤ F b), F b ≤
            (1 / 2 : ℝ) * (Fintype.card (H → Bool) : ℝ) := by
          calc ∑ b ∈ Finset.univ.filter (fun b : H → Bool ↦ ¬1 / 2 ≤ F b), F b
              ≤ ∑ _b ∈ Finset.univ.filter (fun b : H → Bool ↦ ¬1 / 2 ≤ F b), (1 / 2 : ℝ) :=
                Finset.sum_le_sum fun b hb ↦ (not_le.1 (Finset.mem_filter.1 hb).2).le
            _ ≤ ∑ _b : H → Bool, (1 / 2 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by norm_num
            _ = (1 / 2 : ℝ) * (Fintype.card (H → Bool) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        linarith
      have hcs_F : (∑ b ∈ S_F, F b) ^ 2 ≤ (S_F.card : ℝ) * ∑ b : H → Bool, F b ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_F (fun _ ↦ (1 : ℝ)) F
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)
          (Nat.cast_nonneg _))
      have hsum_F2 : ∑ b : H → Bool, F b ^ 2 ≤ (9 : ℝ) ^ k * (Fintype.card (H → Bool) : ℝ) := by
        rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hcard_pos] at hEF2
        exact hEF2
      have hhalf : (1 / 2 : ℝ) * (Fintype.card (H → Bool) : ℝ) ≤ ∑ b ∈ S_F, F b := by linarith
      have hsq : ((1 / 2 : ℝ) * (Fintype.card (H → Bool) : ℝ)) ^ 2 ≤
          (S_F.card : ℝ) * ((9 : ℝ) ^ k * (Fintype.card (H → Bool) : ℝ)) := by
        calc ((1 / 2 : ℝ) * (Fintype.card (H → Bool) : ℝ)) ^ 2
            ≤ (∑ b ∈ S_F, F b) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
          _ ≤ (S_F.card : ℝ) * ∑ b : H → Bool, F b ^ 2 := hcs_F
          _ ≤ (S_F.card : ℝ) * ((9 : ℝ) ^ k * (Fintype.card (H → Bool) : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_F2 (Nat.cast_nonneg _)
      rw [div_le_div_iff₀ (by positivity) hcard_pos]
      nlinarith
    have hSG_le : (S_G.card : ℝ) / (Fintype.card (H → Bool) : ℝ) ≤ 1 / (8 * (9 : ℝ) ^ k) := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (H → Bool) : ℝ) := by positivity
      have hT_pos : 0 < 8 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ := by positivity
      have hmark : (8 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ) *
          ((S_G.card : ℝ) / (Fintype.card (H → Bool) : ℝ)) ≤ 𝔼 b : H → Bool, G b := by
        rw [Fintype.expect_eq_sum_div_card, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hcard_pos.le
        calc 8 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ * (S_G.card : ℝ)
            = ∑ _b ∈ S_G, (8 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ b ∈ S_G, G b := Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.1 hb).2.le
          _ ≤ ∑ b : H → Bool, G b :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h9pow : (9 : ℝ) ^ (2 * k) = (9 : ℝ) ^ k * (9 : ℝ) ^ k := by
        rw [two_mul, pow_add]
      rw [le_div_iff₀ (by positivity)]
      have h1 : (8 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ) *
          ((S_G.card : ℝ) / (Fintype.card (H → Bool) : ℝ)) ≤ (k : ℝ) * (9 : ℝ) ^ k * τ :=
        hmark.trans hEG
      rw [h9pow] at h1
      have hfac_pos : 0 < (k : ℝ) * (9 : ℝ) ^ k * τ := by positivity
      nlinarith
    have hGood_ge : 1 / (8 * (9 : ℝ) ^ k) ≤ (Good.card : ℝ) / (Fintype.card (H → Bool) : ℝ) := by
      have hsub : S_F ⊆ Good ∪ S_G := by
        intro b hb
        have hFb := (Finset.mem_filter.1 hb).2
        by_cases hGb : G b ≤ 8 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hFb, hGb⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hGb⟩)
      have hcard : S_F.card ≤ Good.card + S_G.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcardR : (S_F.card : ℝ) ≤ (Good.card : ℝ) + (S_G.card : ℝ) := by exact_mod_cast hcard
      have hcard_pos : (0 : ℝ) < (Fintype.card (H → Bool) : ℝ) := by positivity
      have hdiv : (S_F.card : ℝ) / (Fintype.card (H → Bool) : ℝ) ≤
          (Good.card : ℝ) / (Fintype.card (H → Bool) : ℝ) +
          (S_G.card : ℝ) / (Fintype.card (H → Bool) : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hcardR hcard_pos.le
      have hfrac : 1 / (4 * (9 : ℝ) ^ k) - 1 / (8 * (9 : ℝ) ^ k) = 1 / (8 * (9 : ℝ) ^ k) := by
        field_simp; ring
      linarith
    -- Apply regular bound on `Good` leaves and IH on non-`Good` leaves.
    have hgood_leaf : ∀ b ∈ Good, noiseSensitivity ε (fb b) ≤ L_reg := by
      intro b hb
      obtain ⟨hFb, hGb⟩ := (Finset.mem_filter.1 hb).2
      have hFb_pos : 0 < F b := by linarith
      let sb := √(F b)
      have hsb_pos : 0 < sb := Real.sqrt_pos.2 hFb_pos
      let ptilde : ({i : ι // i ∉ H} → Bool) → ℝ := fun y ↦ pb b y / sb
      have hpt_deg : ∀ U, k < U.card → fourierCoeff ptilde U = 0 := fun U hU ↦ by
        have : ptilde = fun y ↦ sb⁻¹ * pb b y := funext fun y ↦ by simp [ptilde, div_eq_inv_mul]
        rw [this, fourierCoeff_const_mul, hpb_deg b U hU, mul_zero]
      have hpt_sign : ∀ y, 0 < signVal (fb b y) * ptilde y := fun y ↦ by
        simp only [ptilde, ← mul_div_assoc]; exact div_pos (hpsign (splitAssign H b y)) hsb_pos
      have hpt_L2 : (𝔼 y, ptilde y ^ 2) = 1 := by
        have hrew : (fun y : {i : ι // i ∉ H} → Bool ↦ ptilde y ^ 2) =
            fun y ↦ pb b y ^ 2 * (sb ^ 2)⁻¹ :=
          funext fun y ↦ by dsimp only [ptilde]; rw [div_pow, div_eq_mul_inv]
        rw [hrew, expect_mul_right, Real.sq_sqrt hFb_pos.le,
          show (𝔼 y, pb b y ^ 2) = F b from rfl, mul_inv_cancel₀ hFb_pos.ne']
      have hpt_inf : ∑ j : {i : ι // i ∉ H}, influence j ptilde ^ 2 ≤
          32 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ := by
        have hinf_scale : ∀ j, influence j ptilde = influence j (pb b) / F b := fun j ↦ by
          have hpt : ptilde = fun y ↦ sb⁻¹ * pb b y :=
            funext fun y ↦ by simp [ptilde, div_eq_inv_mul]
          rw [influence_eq_sum_fourierCoeff_sq, influence_eq_sum_fourierCoeff_sq, hpt]
          simp_rw [fourierCoeff_const_mul, mul_pow, inv_pow,
            show sb ^ 2 = F b from Real.sq_sqrt hFb_pos.le]
          rw [← Finset.mul_sum, inv_mul_eq_div]
        simp_rw [hinf_scale, div_pow, ← Finset.sum_div]
        change G b / F b ^ 2 ≤ _
        rw [div_le_iff₀ (by positivity)]
        have hsq_ge : (1 / 4 : ℝ) ≤ F b ^ 2 := by nlinarith
        nlinarith [show 0 ≤ 32 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ by positivity]
      exact ptf_noiseSensitivity_regular_le hk hpt_deg hpt_sign hpt_L2 (by positivity) hpt_inf
        hCcw_pos hCW hε0 hε_half hη
    have hbad_leaf : ∀ b : H → Bool, noiseSensitivity ε (fb b) ≤
        (r : ℝ) * ((k : ℝ) / τ) * ε + (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ r + L_reg := fun b ↦
      ih (fb b) (hfb_ptf b)
    -- Average over `b : H → Bool` and combine with `noiseSensitivity_le_split`.
    have havg : (𝔼 b : H → Bool, noiseSensitivity ε (fb b)) ≤
        (r : ℝ) * ((k : ℝ) / τ) * ε + (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ (r + 1) + L_reg := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (H → Bool) : ℝ) := by positivity
      let q : ℝ := (Good.card : ℝ) / (Fintype.card (H → Bool) : ℝ)
      have hq_le1 : q ≤ 1 := by
        rw [div_le_one hcard_pos]
        exact_mod_cast Finset.card_le_univ Good
      have hnot_card :
          ((Finset.univ \ Good).card : ℝ) / (Fintype.card (H → Bool) : ℝ) = 1 - q := by
        have h1 : (Finset.univ \ Good).card + Good.card = Fintype.card (H → Bool) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          have := Finset.card_le_univ Good; omega
        have h1R : ((Finset.univ \ Good).card : ℝ) + (Good.card : ℝ) =
            (Fintype.card (H → Bool) : ℝ) := by exact_mod_cast h1
        dsimp only [q]
        field_simp [hcard_pos.ne']
        linarith
      have hsum_split : (𝔼 b : H → Bool, noiseSensitivity ε (fb b)) ≤
          q * L_reg + (1 - q) * ((r : ℝ) * ((k : ℝ) / τ) * ε +
            (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ r + L_reg) := by
        rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_sdiff (Finset.subset_univ Good)]
        have h1 : ∑ b ∈ Good, noiseSensitivity ε (fb b) ≤ (Good.card : ℝ) * L_reg := by
          calc ∑ b ∈ Good, noiseSensitivity ε (fb b) ≤ ∑ _b ∈ Good, L_reg :=
                Finset.sum_le_sum fun b hb ↦ hgood_leaf b hb
            _ = (Good.card : ℝ) * L_reg := by rw [Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ b ∈ Finset.univ \ Good, noiseSensitivity ε (fb b) ≤
            ((Finset.univ \ Good).card : ℝ) *
              ((r : ℝ) * ((k : ℝ) / τ) * ε + (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ r + L_reg) := by
          calc ∑ b ∈ Finset.univ \ Good, noiseSensitivity ε (fb b)
              ≤ ∑ _b ∈ Finset.univ \ Good, ((r : ℝ) * ((k : ℝ) / τ) * ε +
                  (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ r + L_reg) :=
                Finset.sum_le_sum fun b _ ↦ hbad_leaf b
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [add_div]
        have h1' : (∑ b ∈ Good, noiseSensitivity ε (fb b)) / (Fintype.card (H → Bool) : ℝ) ≤
            q * L_reg := by
          dsimp only [q]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h1 hcard_pos.le
        have h2' : (∑ b ∈ Finset.univ \ Good, noiseSensitivity ε (fb b)) /
              (Fintype.card (H → Bool) : ℝ) ≤
            (1 - q) * ((r : ℝ) * ((k : ℝ) / τ) * ε +
              (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ r + L_reg) := by
          rw [← hnot_card, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right h2 hcard_pos.le
        linarith
      have h1q_le : 1 - q ≤ 1 - 1 / (8 * (9 : ℝ) ^ k) := by linarith
      have hpow_nn : 0 ≤ (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ r := by
        refine pow_nonneg ?_ r
        have : (1 : ℝ) ≤ 8 * (9 : ℝ) ^ k := by
          have : (1 : ℝ) ≤ (9 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          linarith
        have : 1 / (8 * (9 : ℝ) ^ k) ≤ 1 := (div_le_one (by positivity)).2 this
        linarith
      have hterm_nn : 0 ≤ (r : ℝ) * ((k : ℝ) / τ) * ε := by positivity
      have h1q_nn : 0 ≤ 1 - q := by linarith
      have hq_nn : 0 ≤ q := by positivity
      calc (𝔼 b : H → Bool, noiseSensitivity ε (fb b))
          ≤ q * L_reg + (1 - q) * ((r : ℝ) * ((k : ℝ) / τ) * ε +
              (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ r + L_reg) := hsum_split
        _ = (1 - q) * ((r : ℝ) * ((k : ℝ) / τ) * ε) +
              (1 - q) * (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ r + L_reg := by ring
        _ ≤ 1 * ((r : ℝ) * ((k : ℝ) / τ) * ε) +
              (1 - 1 / (8 * (9 : ℝ) ^ k)) * (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ r + L_reg := by
            refine add_le_add (add_le_add ?_ ?_) le_rfl
            · exact mul_le_mul_of_nonneg_right (by linarith) hterm_nn
            · exact mul_le_mul_of_nonneg_right h1q_le hpow_nn
        _ = (r : ℝ) * ((k : ℝ) / τ) * ε + (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ (r + 1) + L_reg := by
            rw [one_mul, pow_succ']
    calc noiseSensitivity ε f
        ≤ (H.card : ℝ) * ε + 𝔼 b : H → Bool, noiseSensitivity ε (fb b) :=
          noiseSensitivity_le_split H hε0 (by linarith) f
      _ ≤ ((k : ℝ) / τ) * ε +
            ((r : ℝ) * ((k : ℝ) / τ) * ε + (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ (r + 1) + L_reg) :=
          add_le_add (mul_le_mul_of_nonneg_right hHcard hε0) havg
      _ = ((r + 1 : ℕ) : ℝ) * ((k : ℝ) / τ) * ε + (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ (r + 1) +
            L_reg := by push_cast; ring

/-- **Harsha–Klivans–Meka (2009) Noise Sensitivity Bound** on `Cslib.BitString.IsPTF`:
for every `k ≥ 1`, there exists `C > 0` such that for every finite index type `ι`, every
degree-`≤ k` polynomial threshold function `f : (ι → Bool) → Bool`, and every `ε ∈ [0, 1/2]`,
`noiseSensitivity ε f ≤ C * ε ^ (1 / (4 * k + 6))`. -/
theorem ptf_noiseSensitivity_le.{u} {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      IsPTF k f → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 / 2 →
        noiseSensitivity ε f ≤ C * ε ^ (1 / (4 * (k : ℝ) + 6)) := by
  obtain ⟨C_cw, hCcw_pos, hCW⟩ := carberyWright_multilinear.{u} hk (α := 1 / 10) (by norm_num)
  let D₀ : ℝ := 4 * (k : ℝ) + 5 + 4 * (1 / 10 : ℝ)
  let s : ℝ := 1 / D₀ - 1 / (4 * (k : ℝ) + 6)
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; positivity
  have hD₀_lt : D₀ < 4 * (k : ℝ) + 6 := by dsimp only [D₀]; linarith
  have hs_pos : 0 < s := sub_pos.2 (one_div_lt_one_div_of_lt hD₀_pos hD₀_lt)
  let A_k : ℝ := (9 ^ k / 12 : ℝ) * (32 * (k : ℝ) * (9 : ℝ) ^ (2 * k))
  let C : ℝ :=
    (8 * (9 : ℝ) ^ k * (k : ℝ) / s + 2 * (k : ℝ)) + 1 + 2 * C_cw +
    16 * A_k ^ ((1 : ℝ) / 4) + 4 * (k : ℝ)
  have hC_pos : 0 < C := by dsimp only [C, A_k]; positivity
  refine ⟨C, hC_pos, fun f hf ε hε0 hε_half ↦ ?_⟩
  rcases hε0.eq_or_lt with rfl | hε_pos
  · rw [noiseSensitivity_zero]; positivity
  · have hε_le1 : ε ≤ 1 := by linarith
    let τ : ℝ := ε ^ ((4 * (k : ℝ) + 4 + 4 * (1 / 10 : ℝ)) / D₀)
    let η : ℝ := ε ^ (((k : ℝ) + 1 / 10) / D₀)
    let R : ℕ := Nat.ceil (8 * (9 : ℝ) ^ k * Real.log (1 / ε)) + 1
    have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hε_pos _
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hε_pos _
    have hround := ptf_noiseSensitivity_induction_rounds hk hCcw_pos hCW hε0 hε_half hτ_pos hη_pos
      R f hf
    have hexp_le : 1 / (4 * (k : ℝ) + 6) ≤ 1 / D₀ :=
      one_div_le_one_div_of_le hD₀_pos hD₀_lt.le
    have hεD_le : ε ^ (1 / D₀) ≤ ε ^ (1 / (4 * (k : ℝ) + 6)) :=
      Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 hexp_le
    -- Term 1: `R * (k / τ) * ε ≤ (8 * 9^k * k / s + 2 * k) * ε ^ (1 / (4 * k + 6))`.
    have hε_div_τ : ε / τ = ε ^ (1 / D₀) := by
      dsimp only [τ]
      rw [show ε / ε ^ ((4 * (k : ℝ) + 4 + 4 * (1 / 10 : ℝ)) / D₀) =
          ε ^ (1 : ℝ) / ε ^ ((4 * (k : ℝ) + 4 + 4 * (1 / 10 : ℝ)) / D₀) by rw [Real.rpow_one],
        ← Real.rpow_sub hε_pos]
      congr 1; dsimp only [D₀]; field_simp [hD₀_pos.ne']; ring
    have hlog_le : Real.log (1 / ε) ≤ (1 / s) * ε ^ (-s) := by
      have hu : 0 < (1 / ε) ^ s := Real.rpow_pos_of_pos (by positivity) s
      have h1 : Real.log ((1 / ε) ^ s) ≤ (1 / ε) ^ s - 1 := Real.log_le_sub_one_of_pos hu
      rw [Real.log_rpow (by positivity)] at h1
      have h2 : (1 / ε) ^ s = ε ^ (-s) := by
        rw [one_div, Real.inv_rpow hε_pos.le, Real.rpow_neg hε_pos.le]
      rw [h2] at h1
      rw [show (1 / s) * ε ^ (-s) = ε ^ (-s) / s by ring, le_div_iff₀' hs_pos]
      linarith
    have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [one_le_div hε_pos]; linarith)
    have hR_le : (R : ℝ) ≤ 8 * (9 : ℝ) ^ k * Real.log (1 / ε) + 2 := by
      have hceil : (Nat.ceil (8 * (9 : ℝ) ^ k * Real.log (1 / ε)) : ℝ) <
          8 * (9 : ℝ) ^ k * Real.log (1 / ε) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      dsimp only [R]; push_cast; linarith
    have hT1 : (R : ℝ) * ((k : ℝ) / τ) * ε ≤
        (8 * (9 : ℝ) ^ k * (k : ℝ) / s + 2 * (k : ℝ)) * ε ^ (1 / (4 * (k : ℝ) + 6)) := by
      have hrew : (R : ℝ) * ((k : ℝ) / τ) * ε = (R : ℝ) * (k : ℝ) * (ε / τ) := by ring
      rw [hrew, hε_div_τ]
      have hprod : Real.log (1 / ε) * ε ^ (1 / D₀) ≤ (1 / s) * ε ^ (1 / (4 * (k : ℝ) + 6)) := by
        calc Real.log (1 / ε) * ε ^ (1 / D₀)
            ≤ ((1 / s) * ε ^ (-s)) * ε ^ (1 / D₀) :=
              mul_le_mul_of_nonneg_right hlog_le (by positivity)
          _ = (1 / s) * (ε ^ (-s) * ε ^ (1 / D₀)) := by ring
          _ = (1 / s) * ε ^ (-s + 1 / D₀) := by rw [← Real.rpow_add hε_pos]
          _ = (1 / s) * ε ^ (1 / (4 * (k : ℝ) + 6)) := by congr 2; dsimp only [s]; ring
      calc (R : ℝ) * (k : ℝ) * ε ^ (1 / D₀)
          ≤ (8 * (9 : ℝ) ^ k * Real.log (1 / ε) + 2) * (k : ℝ) * ε ^ (1 / D₀) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR_le (by positivity))
              (by positivity)
        _ = 8 * (9 : ℝ) ^ k * (k : ℝ) * (Real.log (1 / ε) * ε ^ (1 / D₀)) +
              2 * (k : ℝ) * ε ^ (1 / D₀) := by ring
        _ ≤ 8 * (9 : ℝ) ^ k * (k : ℝ) * ((1 / s) * ε ^ (1 / (4 * (k : ℝ) + 6))) +
              2 * (k : ℝ) * ε ^ (1 / (4 * (k : ℝ) + 6)) :=
            add_le_add (mul_le_mul_of_nonneg_left hprod (by positivity))
              (mul_le_mul_of_nonneg_left hεD_le (by positivity))
        _ = (8 * (9 : ℝ) ^ k * (k : ℝ) / s + 2 * (k : ℝ)) * ε ^ (1 / (4 * (k : ℝ) + 6)) := by
            ring
    -- Term 2: `(1 - 1 / (8 * 9^k))^R ≤ ε ≤ ε ^ (1 / (4 * k + 6))`.
    have hT2 : (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ R ≤ 1 * ε ^ (1 / (4 * (k : ℝ) + 6)) := by
      have hbase_nn : 0 ≤ 1 - 1 / (8 * (9 : ℝ) ^ k) := by
        have : (1 : ℝ) ≤ 8 * (9 : ℝ) ^ k := by
          have : (1 : ℝ) ≤ (9 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          linarith
        have : 1 / (8 * (9 : ℝ) ^ k) ≤ 1 := (div_le_one (by positivity)).2 this
        linarith
      have hexp1 : 1 - 1 / (8 * (9 : ℝ) ^ k) ≤ Real.exp (-(1 / (8 * (9 : ℝ) ^ k))) := by
        linarith [Real.add_one_le_exp (-(1 / (8 * (9 : ℝ) ^ k)))]
      have hR_ge : 8 * (9 : ℝ) ^ k * Real.log (1 / ε) ≤ (R : ℝ) := by
        have h1 : 8 * (9 : ℝ) ^ k * Real.log (1 / ε) ≤
            (Nat.ceil (8 * (9 : ℝ) ^ k * Real.log (1 / ε)) : ℝ) := Nat.le_ceil _
        dsimp only [R]; push_cast; linarith
      have hexp_le' : -(R : ℝ) / (8 * (9 : ℝ) ^ k) ≤ -Real.log (1 / ε) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hpow_exp : (Real.exp (-(1 / (8 * (9 : ℝ) ^ k)))) ^ R =
          Real.exp (-(R : ℝ) / (8 * (9 : ℝ) ^ k)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_log : Real.exp (-Real.log (1 / ε)) = ε := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
      have h16_le1 : 1 / (4 * (k : ℝ) + 6) ≤ 1 :=
        (div_le_one (by positivity)).2 (by linarith)
      calc (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ R
          ≤ (Real.exp (-(1 / (8 * (9 : ℝ) ^ k)))) ^ R := pow_le_pow_left₀ hbase_nn hexp1 R
        _ = Real.exp (-(R : ℝ) / (8 * (9 : ℝ) ^ k)) := hpow_exp
        _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.2 hexp_le'
        _ = ε := hexp_log
        _ = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
        _ ≤ 1 * ε ^ (1 / (4 * (k : ℝ) + 6)) := by
            rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 h16_le1
    -- Term 3: `C_cw * (2 * η) ^ (1 / (k + 1/10)) ≤ 2 * C_cw * ε ^ (1 / (4 * k + 6))`.
    have hT3 : C_cw * (2 * η) ^ (1 / ((k : ℝ) + 1 / 10)) ≤
        2 * C_cw * ε ^ (1 / (4 * (k : ℝ) + 6)) := by
      have hη_pow : η ^ (1 / ((k : ℝ) + 1 / 10)) = ε ^ (1 / D₀) := by
        dsimp only [η]
        rw [← Real.rpow_mul hε_pos.le]
        congr 1
        have hk10 : (0 : ℝ) < (k : ℝ) + 1 / 10 := by positivity
        field_simp [hk10.ne', hD₀_pos.ne']
      have h2pow : (2 : ℝ) ^ (1 / ((k : ℝ) + 1 / 10)) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / ((k : ℝ) + 1 / 10)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                ((div_le_one (by positivity)).2 (by
                  have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                  linarith))
          _ = 2 := Real.rpow_one 2
      rw [Real.mul_rpow (by norm_num) hη_pos.le, hη_pow]
      calc C_cw * ((2 : ℝ) ^ (1 / ((k : ℝ) + 1 / 10)) * ε ^ (1 / D₀))
          ≤ C_cw * (2 * ε ^ (1 / (4 * (k : ℝ) + 6))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h2pow hεD_le (by positivity) (by norm_num)) hCcw_pos.le
        _ = 2 * C_cw * ε ^ (1 / (4 * (k : ℝ) + 6)) := by ring
    -- Term 4: `16 * (1 / η) * (A_k * τ) ^ (1/4) ≤ 16 * A_k^(1/4) * ε ^ (1 / (4 * k + 6))`.
    have hT4 : 16 * (1 / η) *
          ((9 ^ k / 12 : ℝ) * (32 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ)) ^ ((1 : ℝ) / 4) ≤
        16 * A_k ^ ((1 : ℝ) / 4) * ε ^ (1 / (4 * (k : ℝ) + 6)) := by
      have hrew : (9 ^ k / 12 : ℝ) * (32 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ) = A_k * τ := by
        dsimp only [A_k]; ring
      rw [hrew, Real.mul_rpow (by dsimp only [A_k]; positivity) hτ_pos.le]
      have hτ_div_η : (1 / η) * τ ^ ((1 : ℝ) / 4) = ε ^ (1 / D₀) := by
        dsimp only [τ, η]
        rw [← Real.rpow_mul hε_pos.le, one_div, inv_mul_eq_div, ← Real.rpow_sub hε_pos]
        congr 1; field_simp [hD₀_pos.ne']; ring
      calc 16 * (1 / η) * (A_k ^ ((1 : ℝ) / 4) * τ ^ ((1 : ℝ) / 4))
          = 16 * A_k ^ ((1 : ℝ) / 4) * ((1 / η) * τ ^ ((1 : ℝ) / 4)) := by ring
        _ = 16 * A_k ^ ((1 : ℝ) / 4) * ε ^ (1 / D₀) := by rw [hτ_div_η]
        _ ≤ 16 * A_k ^ ((1 : ℝ) / 4) * ε ^ (1 / (4 * (k : ℝ) + 6)) :=
            mul_le_mul_of_nonneg_left hεD_le (by dsimp only [A_k]; positivity)
    -- Term 5: `4 * k * ε / η ^ 2 ≤ 4 * k * ε ^ (1 / (4 * k + 6))`.
    have hT5 : 4 * (k : ℝ) * ε / η ^ 2 ≤ 4 * (k : ℝ) * ε ^ (1 / (4 * (k : ℝ) + 6)) := by
      have hdiv : ε / η ^ 2 = ε ^ ((2 * (k : ℝ) + 5 + 2 * (1 / 10 : ℝ)) / D₀) := by
        dsimp only [η]
        rw [show (ε ^ (((k : ℝ) + 1 / 10) / D₀)) ^ 2 =
            (ε ^ (((k : ℝ) + 1 / 10) / D₀)) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hε_pos.le,
          show ε / ε ^ ((((k : ℝ) + 1 / 10) / D₀) * 2) =
            ε ^ (1 : ℝ) / ε ^ ((((k : ℝ) + 1 / 10) / D₀) * 2) by rw [Real.rpow_one],
          ← Real.rpow_sub hε_pos]
        congr 1; dsimp only [D₀]; field_simp [hD₀_pos.ne']; ring
      have hexp5 : 1 / D₀ ≤ (2 * (k : ℝ) + 5 + 2 * (1 / 10 : ℝ)) / D₀ :=
        div_le_div_of_nonneg_right (by linarith) hD₀_pos.le
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hdiv]
      exact (Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 hexp5).trans hεD_le
    calc noiseSensitivity ε f
        ≤ (R : ℝ) * ((k : ℝ) / τ) * ε + (1 - 1 / (8 * (9 : ℝ) ^ k)) ^ R +
            (C_cw * (2 * η) ^ (1 / ((k : ℝ) + 1 / 10)) +
              16 * (1 / η) *
                ((9 ^ k / 12 : ℝ) * (32 * (k : ℝ) * (9 : ℝ) ^ (2 * k) * τ)) ^ ((1 : ℝ) / 4) +
              4 * (k : ℝ) * ε / η ^ 2) := hround
      _ ≤ (8 * (9 : ℝ) ^ k * (k : ℝ) / s + 2 * (k : ℝ)) * ε ^ (1 / (4 * (k : ℝ) + 6)) +
            1 * ε ^ (1 / (4 * (k : ℝ) + 6)) +
            (2 * C_cw * ε ^ (1 / (4 * (k : ℝ) + 6)) +
              16 * A_k ^ ((1 : ℝ) / 4) * ε ^ (1 / (4 * (k : ℝ) + 6)) +
              4 * (k : ℝ) * ε ^ (1 / (4 * (k : ℝ) + 6))) :=
          add_le_add (add_le_add hT1 hT2) (add_le_add (add_le_add hT3 hT4) hT5)
      _ = C * ε ^ (1 / (4 * (k : ℝ) + 6)) := by dsimp only [C]; ring

end Papers.arxiv_2509_26248
