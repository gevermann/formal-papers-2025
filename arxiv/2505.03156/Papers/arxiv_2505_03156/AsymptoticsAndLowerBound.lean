module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Mayrink Verdun, Alex Oesterling,
   Himabindu Lakkaraju, Flavio P. Calmon, "Soft Best-of-n Sampling for Model Alignment",
   arXiv:2505.03156 (v1), https://arxiv.org/abs/2505.03156. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03156.UpperBounds
public import PaperLib.Probability.Moments.SobolSensitivity.BhatiaDavis
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Asymptotic Rates, Lower-Bound Disproof, and Binary Sharpness Repair

This module establishes universal non-asymptotic `O(1 / n)` total-variation and `O(1 / n ^ 2)`
KL-divergence upper bounds for Soft Best-of-`n` sampling over any finite alphabet, proves the
Case-2 universal disproof of Theorem 2, resolves the Case-1 binary
sharpness discrepancy with `Θ(1 / n)` TV and `Θ(1 / n ^ 2)` KL lower bounds, and provides a
standing-hypothesis non-vacuity witness.

## Main declarations

* `Papers.arxiv_2505_03156.tvRateConst`, `Papers.arxiv_2505_03156.klRateConst`:
  explicit `n`-independent nonnegative rate constants.
* `Papers.arxiv_2505_03156.abs_one_sub_mu_integral_inv_le`,
  `Papers.arxiv_2505_03156.probTvDist_tiltedDist_softBonMeasure_le`,
  `Papers.arxiv_2505_03156.toReal_klDiv_tiltedDist_softBonMeasure_le_sq`:
  universal `O(1 / n)` denominator-bias, `O(1 / n)` TV, and `O(1 / n ^ 2)` KL upper bounds.
* `Papers.arxiv_2505_03156.thm_KL_bound_sqCoeffOfVariation`,
  `Papers.arxiv_2505_03156.toReal_klDiv_tiltedDist_softBonMeasure_le_sqCoeffOfVariation`:
  Theorem 1 via
  `ProbabilityTheory.sqCoeffOfVariation`.
* `Papers.arxiv_2505_03156.thm_KL_lowerbound_disproof`,
  `Papers.arxiv_2505_03156.thm_KL_lowerbound_witness_disproof`,
  `Papers.arxiv_2505_03156.non_vacuity_tilted_softBon`,
  `Papers.arxiv_2505_03156.non_vacuity_upper_and_variational`:
  universal Case-2 disproof of Theorem 2 and `Bool` fair-coin non-vacuity witnesses.
* `Papers.arxiv_2505_03156.r_ind`,
  `Papers.arxiv_2505_03156.binary_sqCoeffOfVariation_eq`,
  `Papers.arxiv_2505_03156.binary_sharpness_literal_counterexample`,
  `Papers.arxiv_2505_03156.binary_tv_lower_bound`,
  `Papers.arxiv_2505_03156.binary_kl_lower_bound`:
  Case-1 counterexample to `(1 / n) CV^2` and sharp `Θ(1 / n)` TV / `Θ(1 / n ^ 2)` KL bounds.

## Source correspondence

* `arxiv/guarantees.tex:54-60` & `appendix.tex:289-380`:
  `\label{thm:KL-lowerbound}` (`thm_KL_lowerbound_disproof`, `thm_KL_lowerbound_witness_disproof`).
* `arxiv/guarantees.tex:50` & `appendix.tex:124-286`:
  binary sharpness (`binary_sqCoeffOfVariation_eq`, `binary_sharpness_literal_counterexample`,
  `binary_tv_lower_bound`, `binary_kl_lower_bound`).

## Formalization Notes

* Case 2 (`thm:KL-lowerbound`, `guarantees.tex:54-60`, `appendix.tex:289-380`): the claimed
  `Ω(1 / √(n - 1))` TV and `Ω(1 / n)` KL lower bounds fail for every finite alphabet `X`,
  probability measure `P`, reward `r`, and `λ > 0`, as `probTvDist = O(1 / n)` and
  `KL = O(1 / n ^ 2)`.
* Case 1 (`guarantees.tex:50`, `appendix.tex:124-286`): the first-order `1 / n` terms cancel in
  `KL(P^*_λ ‖ P_{n,λ})`, so the claimed `(1 / n) CV^2` identity and `(1 / n) CV^2 + O(1 / n ^ 2)`
  asymptotic fail; the sharp rate is `Θ(1 / n)` in TV and `Θ(1 / n ^ 2)` in KL.
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory PaperLib.ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2505_03156

section UniversalBounds

private lemma nonempty_of_prob {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] : Nonempty X := by
  by_contra h; rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty] at h1; exact zero_ne_one h1

private lemma sum_prob_real_eq_one {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (ν : Measure X) [IsProbabilityMeasure ν] :
    ∑ x : X, ν.real {x} = 1 := by
  have h := integral_eq_sum_measureReal ν (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h; exact h.symm

private noncomputable def expW {X : Type*} (r : X → ℝ) (lam : ℝ) (x : X) : ℝ :=
  Real.exp (r x / lam)

private noncomputable def expWMin {X : Type*} [Fintype X] (hne : (Finset.univ : Finset X).Nonempty)
    (r : X → ℝ) (lam : ℝ) : ℝ := Finset.univ.inf' hne (expW r lam)

private noncomputable def expWMax {X : Type*} [Fintype X] (hne : (Finset.univ : Finset X).Nonempty)
    (r : X → ℝ) (lam : ℝ) : ℝ := Finset.univ.sup' hne (expW r lam)

private noncomputable def expWDev {X : Type*} [Fintype X] [MeasurableSpace X]
    (hne : (Finset.univ : Finset X).Nonempty) (P : Measure X) (r : X → ℝ) (lam : ℝ) : ℝ :=
  Finset.univ.sup' hne (fun x ↦ |expW r lam x - ∫ y, expW r lam y ∂P|)

private noncomputable def rateConstBase {X : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure X) (r : X → ℝ) (lam : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if hne_ty : Nonempty X then
    let hne : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty_iff.mpr hne_ty
    let μ := ∫ y, expW r lam y ∂P; let B := expWDev hne P r lam
    B / μ + (B ^ 2 + variance (expW r lam) P) / (μ * expWMin hne r lam)
  else 0

private noncomputable def klRateConstBase {X : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure X) (r : X → ℝ) (lam : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if hne_ty : Nonempty X then
    let hne : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty_iff.mpr hne_ty
    expWMax hne r lam * rateConstBase P r lam ^ 2 / ∫ y, expW r lam y ∂P
  else 0

/-- Explicit `n`-independent constant for the `O(1 / n)` total-variation convergence bound. -/
noncomputable def tvRateConst {X : Type*} [Finite X] [MeasurableSpace X]
    (P : Measure X) (r : X → ℝ) (lam : ℝ) : ℝ :=
  let _ : Fintype X := Fintype.ofFinite X; rateConstBase P r lam / 2

/-- Explicit `n`-independent constant for the `O(1 / n ^ 2)` KL-divergence convergence bound. -/
noncomputable def klRateConst {X : Type*} [Finite X] [MeasurableSpace X]
    (P : Measure X) (r : X → ℝ) (lam : ℝ) : ℝ :=
  let _ : Fintype X := Fintype.ofFinite X; klRateConstBase P r lam

private lemma expWMin_pos {X : Type*} [Fintype X]
    (hne : (Finset.univ : Finset X).Nonempty) (r : X → ℝ) (lam : ℝ) : 0 < expWMin hne r lam :=
  (Finset.lt_inf'_iff hne).mpr fun _ _ ↦ Real.exp_pos _

private lemma expWMax_pos {X : Type*} [Fintype X]
    (hne : (Finset.univ : Finset X).Nonempty) (r : X → ℝ) (lam : ℝ) : 0 < expWMax hne r lam :=
  lt_of_lt_of_le (Real.exp_pos _) (Finset.le_sup' (expW r lam) (Finset.mem_univ hne.choose))

private lemma expWDev_nonneg {X : Type*} [Fintype X] [MeasurableSpace X]
    (hne : (Finset.univ : Finset X).Nonempty) (P : Measure X) (r : X → ℝ) (lam : ℝ) :
    0 ≤ expWDev hne P r lam :=
  (abs_nonneg _).trans <| Finset.le_sup'
    (fun z ↦ |expW r lam z - ∫ y, expW r lam y ∂P|) (Finset.mem_univ hne.choose)

private lemma rateConstBase_nonneg {X : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure X) (r : X → ℝ) (lam : ℝ) : 0 ≤ rateConstBase P r lam := by
  classical
  unfold rateConstBase; split_ifs with hne_ty
  · have hμ : 0 ≤ ∫ y, expW r lam y ∂P := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hWmin := (expWMin_pos (Finset.univ_nonempty_iff.mpr hne_ty) r lam).le
    have hB := expWDev_nonneg (Finset.univ_nonempty_iff.mpr hne_ty) P r lam
    have hσ := variance_nonneg (expW r lam) P; positivity
  · exact le_rfl

/-- Nonnegativity of `tvRateConst`. -/
theorem tvRateConst_nonneg {X : Type*} [Finite X] [MeasurableSpace X]
    (P : Measure X) (r : X → ℝ) (lam : ℝ) : 0 ≤ tvRateConst P r lam :=
  let _ : Fintype X := Fintype.ofFinite X; div_nonneg (rateConstBase_nonneg P r lam) (by norm_num)

/-- Nonnegativity of `klRateConst`. -/
theorem klRateConst_nonneg {X : Type*} [Finite X] [MeasurableSpace X]
    (P : Measure X) (r : X → ℝ) (lam : ℝ) : 0 ≤ klRateConst P r lam := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  change 0 ≤ klRateConstBase P r lam; unfold klRateConstBase; split_ifs with hne_ty
  · have hμ : 0 ≤ ∫ y, expW r lam y ∂P := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hWmax := (expWMax_pos (Finset.univ_nonempty_iff.mpr hne_ty) r lam).le
    have hC0 := rateConstBase_nonneg P r lam; positivity
  · exact le_rfl

private noncomputable def sampleAvgW {X : Type*} (r : X → ℝ) (n : ℕ) (lam : ℝ)
    (x : X) (xs : Fin (n - 1) → X) : ℝ :=
  (1 / (n : ℝ)) * (expW r lam x + ∑ i : Fin (n - 1), expW r lam (xs i))

private lemma sampleAvgW_bounds {X : Type*} [Fintype X]
    (hne : (Finset.univ : Finset X).Nonempty) (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    (lam : ℝ) (x : X) (xs : Fin (n - 1) → X) :
    expWMin hne r lam ≤ sampleAvgW r n lam x xs ∧
      sampleAvgW r n lam x xs ≤ expWMax hne r lam := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcard : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.cast_pred hn]; ring
  have h1min : expWMin hne r lam ≤ expW r lam x := Finset.inf'_le _ (Finset.mem_univ x)
  have h1max : expW r lam x ≤ expWMax hne r lam := Finset.le_sup' _ (Finset.mem_univ x)
  have h2min : ((n - 1 : ℕ) : ℝ) * expWMin hne r lam ≤ ∑ i, expW r lam (xs i) := by
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum (s := Finset.univ)
      (f := fun i : Fin (n - 1) ↦ expW r lam (xs i)) (n := expWMin hne r lam)
      fun i _ ↦ Finset.inf'_le _ (Finset.mem_univ (xs i))
  have h2max : ∑ i, expW r lam (xs i) ≤ ((n - 1 : ℕ) : ℝ) * expWMax hne r lam := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (s := Finset.univ)
      (f := fun i : Fin (n - 1) ↦ expW r lam (xs i)) (n := expWMax hne r lam)
      fun i _ ↦ Finset.le_sup' _ (Finset.mem_univ (xs i))
  rw [sampleAvgW, one_div, le_inv_mul_iff₀ hn_pos, inv_mul_le_iff₀ hn_pos]
  exact ⟨by rw [mul_comm, ← hcard]; linarith, by rw [mul_comm, ← hcard]; linarith⟩

private lemma integral_eval_fin {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] {k : ℕ}
    (i : Fin k) (g : X → ℝ) :
    ∫ xs : Fin k → X, g (xs i) ∂(Measure.pi fun _ : Fin k ↦ P) = ∫ y : X, g y ∂P :=
  ((integral_map (μ := Measure.pi fun _ : Fin k ↦ P) (φ := Function.eval i) (f := g)
    (measurable_pi_apply i).aemeasurable (measurable_of_finite _).aestronglyMeasurable).symm).trans
    (by rw [(measurePreserving_eval (fun _ : Fin k ↦ P) i).map_eq])

private lemma integral_eval_pair_fin {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] {k : ℕ}
    {i j : Fin k} (hij : i ≠ j) (g : X → ℝ) :
    ∫ xs : Fin k → X, g (xs i) * g (xs j) ∂(Measure.pi fun _ : Fin k ↦ P) =
      (∫ y : X, g y ∂P) * (∫ y : X, g y ∂P) := by
  have him := (integral_map (μ := Measure.pi fun _ : Fin k ↦ P)
    (φ := fun xs : Fin k → X ↦ (xs i, xs j)) (f := fun p : X × X ↦ g p.1 * g p.2)
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable).symm
  rw [him, (TauCeti.measurePreserving_eval_pair (fun _ : Fin k ↦ P) hij).map_eq,
    integral_prod_mul g g]

private lemma integral_sampleAvgW_moments {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {n : ℕ} (hn : 0 < n) (lam : ℝ) (x : X) :
    (∫ xs : Fin (n - 1) → X, (sampleAvgW r n lam x xs - ∫ y, expW r lam y ∂P)
        ∂(Measure.pi fun _ : Fin (n - 1) ↦ P) =
      (1 / (n : ℝ)) * (expW r lam x - ∫ y, expW r lam y ∂P)) ∧
    (∫ xs : Fin (n - 1) → X, (sampleAvgW r n lam x xs - ∫ y, expW r lam y ∂P) ^ 2
        ∂(Measure.pi fun _ : Fin (n - 1) ↦ P) =
      ((expW r lam x - ∫ y, expW r lam y ∂P) ^ 2 +
        ((n - 1 : ℕ) : ℝ) * variance (expW r lam) P) / (n : ℝ) ^ 2) := by
  set μ := ∫ y, expW r lam y ∂P; set μ_pi := Measure.pi fun _ : Fin (n - 1) ↦ P
  set Z : X → ℝ := fun y ↦ expW r lam y - μ
  have hZ_int : ∫ y, Z y ∂P = 0 := by
    dsimp only [Z]; rw [integral_sub Integrable.of_finite (integrable_const _)]; simp [μ]
  have hvar : variance (expW r lam) P = ∫ y, Z y ^ 2 ∂P :=
    variance_eq_integral (measurable_of_finite _).aemeasurable
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcard : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.cast_pred hn]; ring
  have hlin : ∀ xs : Fin (n - 1) → X,
      sampleAvgW r n lam x xs - μ = (1 / (n : ℝ)) * (Z x + ∑ i : Fin (n - 1), Z (xs i)) := by
    intro xs; simp only [sampleAvgW, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hmul : (n : ℝ) * μ = μ + ((n - 1 : ℕ) : ℝ) * μ := by rw [← hcard]; ring
    field_simp [hn_pos.ne']; linarith
  have hcross : ∑ i : Fin (n - 1), ∫ xs : Fin (n - 1) → X, Z (xs i) ∂μ_pi = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (integral_eval_fin P i Z).trans hZ_int
  refine ⟨?_, ?_⟩
  · simp_rw [hlin]; rw [integral_const_mul, integral_add (integrable_const _) Integrable.of_finite,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), hcross, add_zero]
  · have hsq_fun : ∀ xs : Fin (n - 1) → X, (sampleAvgW r n lam x xs - μ) ^ 2 =
        (1 / (n : ℝ) ^ 2) * (Z x ^ 2 + 2 * Z x * (∑ i : Fin (n - 1), Z (xs i)) +
          ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), Z (xs i) * Z (xs j)) := fun xs ↦ by
      have hsq : (∑ i : Fin (n - 1), Z (xs i)) ^ 2 =
          ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), Z (xs i) * Z (xs j) := by
        rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [hlin xs, mul_pow, one_div, inv_pow, ← one_div, add_sq, hsq]
    simp_rw [hsq_fun]
    rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
      integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul,
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), hcross, mul_zero, add_zero,
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    have hinner : ∀ i : Fin (n - 1), (∫ xs : Fin (n - 1) → X,
        ∑ j : Fin (n - 1), Z (xs i) * Z (xs j) ∂μ_pi) = variance (expW r lam) P := fun i ↦ by
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), Finset.sum_eq_single i]
      · simp_rw [← sq]; exact (integral_eval_fin P i (fun y ↦ Z y ^ 2)).trans hvar.symm
      · exact fun j _ hji ↦ by rw [integral_eval_pair_fin P hji.symm Z, hZ_int, mul_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Z]; ring

/-- Uniform `O(1 / n)` bound on the bias `|1 - μ * E[1 / Y_x]|` for all `n ≥ 1`. -/
theorem abs_one_sub_mu_integral_inv_le {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (_ : 0 < lam) (x : X) :
    |1 - (∫ y, Real.exp (r y / lam) ∂P) *
        ∫ xs : Fin (n - 1) → X, 1 / ((1 / (n : ℝ)) *
          (Real.exp (r x / lam) + ∑ i : Fin (n - 1), Real.exp (r (xs i) / lam)))
          ∂(Measure.pi fun _ : Fin (n - 1) ↦ P)| ≤
      2 * tvRateConst P r lam / (n : ℝ) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; have hne_ty : Nonempty X := nonempty_of_prob P
  have hne : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty_iff.mpr hne_ty
  set μ := ∫ y, expW r lam y ∂P; set Wmin := expWMin hne r lam
  set B := expWDev hne P r lam; set σ2 := variance (expW r lam) P
  set μ_pi := Measure.pi fun _ : Fin (n - 1) ↦ P
  have hμ_pos : 0 < μ := integral_exp_div_pos P r lam; have hWmin_pos := expWMin_pos hne r lam
  have hσ2_nn : 0 ≤ σ2 := variance_nonneg _ _; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h_eq : 1 - μ * ∫ xs : Fin (n - 1) → X, 1 / sampleAvgW r n lam x xs ∂μ_pi =
      (∫ xs, (sampleAvgW r n lam x xs - μ) ∂μ_pi) / μ -
        ∫ xs, (sampleAvgW r n lam x xs - μ) ^ 2 / (μ * sampleAvgW r n lam x xs) ∂μ_pi := by
    rw [show 1 - μ * ∫ xs, 1 / sampleAvgW r n lam x xs ∂μ_pi =
        ∫ xs, (1 - μ * (1 / sampleAvgW r n lam x xs)) ∂μ_pi by
          simp [integral_sub (integrable_const _) Integrable.of_finite, integral_const_mul],
      ← integral_div, ← integral_sub Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (ae_of_all _ fun xs ↦ ?_)
    have hY := lt_of_lt_of_le hWmin_pos (sampleAvgW_bounds hne r hn lam x xs).1
    field_simp [hμ_pos.ne', hY.ne']; ring
  have hmom := integral_sampleAvgW_moments P r hn lam x
  have hbx : |expW r lam x - μ| ≤ B :=
    Finset.le_sup' (fun z ↦ |expW r lam z - μ|) (Finset.mem_univ x)
  have h_term1 :
      |∫ xs : Fin (n - 1) → X, (sampleAvgW r n lam x xs - μ) ∂μ_pi| / μ ≤ (B / μ) / n := by
    rw [hmom.1, abs_mul, abs_of_pos (by positivity)]
    calc (1 / (n : ℝ)) * |expW r lam x - μ| / μ ≤ (1 / (n : ℝ)) * B / μ := by gcongr
      _ = (B / μ) / n := by ring
  have h_term2 : |∫ xs : Fin (n - 1) → X,
      (sampleAvgW r n lam x xs - μ) ^ 2 / (μ * sampleAvgW r n lam x xs) ∂μ_pi| ≤
      ((B ^ 2 + σ2) / (μ * Wmin)) / n := by
    rw [abs_of_nonneg (integral_nonneg fun xs ↦ div_nonneg (sq_nonneg _) (mul_nonneg hμ_pos.le
      (lt_of_lt_of_le hWmin_pos (sampleAvgW_bounds hne r hn lam x xs).1).le))]
    have hbxn : (expW r lam x - μ) ^ 2 ≤ B ^ 2 * n := by
      have : (expW r lam x - μ) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (expW r lam x - μ)]; exact pow_le_pow_left₀ (abs_nonneg _) hbx 2
      nlinarith [sq_nonneg B]
    have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ n := by rw [Nat.cast_pred hn]; linarith
    calc ∫ xs, (sampleAvgW r n lam x xs - μ) ^ 2 / (μ * sampleAvgW r n lam x xs) ∂μ_pi
        ≤ ∫ xs, (sampleAvgW r n lam x xs - μ) ^ 2 / (μ * Wmin) ∂μ_pi :=
          integral_mono Integrable.of_finite Integrable.of_finite fun xs ↦
            div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hμ_pos hWmin_pos)
              (mul_le_mul_of_nonneg_left (sampleAvgW_bounds hne r hn lam x xs).1 hμ_pos.le)
      _ = (((expW r lam x - μ) ^ 2 + ((n - 1 : ℕ) : ℝ) * σ2) / (n : ℝ) ^ 2) / (μ * Wmin) := by
          rw [integral_div, hmom.2]
      _ ≤ ((B ^ 2 * n + (n : ℝ) * σ2) / (n : ℝ) ^ 2) / (μ * Wmin) := by gcongr
      _ = ((B ^ 2 + σ2) / (μ * Wmin)) / n := by field_simp [hn_pos.ne', hμ_pos.ne', hWmin_pos.ne']
  have hC0 : 2 * tvRateConst P r lam = B / μ + (B ^ 2 + σ2) / (μ * Wmin) := by
    simp only [tvRateConst, rateConstBase]; split_ifs; ring
  change |1 - μ * ∫ xs : Fin (n - 1) → X, 1 / sampleAvgW r n lam x xs ∂μ_pi| ≤ _
  rw [hC0, h_eq]
  have habs := abs_sub ((∫ xs, (sampleAvgW r n lam x xs - μ) ∂μ_pi) / μ)
    (∫ xs, (sampleAvgW r n lam x xs - μ) ^ 2 / (μ * sampleAvgW r n lam x xs) ∂μ_pi)
  rw [abs_div, abs_of_pos hμ_pos] at habs
  linarith [habs, h_term1, h_term2, add_div (B / μ) ((B ^ 2 + σ2) / (μ * Wmin)) (n : ℝ)]

private lemma abs_tilted_sub_softBon_le {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) (x : X) :
    |(tiltedDist P r lam).real {x} - (softBonMeasure P r n lam).real {x}| ≤
      (tiltedDist P r lam).real {x} * (2 * tvRateConst P r lam / (n : ℝ)) := by
  set μ := ∫ y, Real.exp (r y / lam) ∂P
  set I := ∫ xs : Fin (n - 1) → X, 1 / ((1 / (n : ℝ)) *
    (Real.exp (r x / lam) + ∑ i : Fin (n - 1), Real.exp (r (xs i) / lam)))
    ∂(Measure.pi fun _ : Fin (n - 1) ↦ P)
  have hμ_pos : 0 < μ := integral_exp_div_pos P r lam
  rw [tiltedDist_real_singleton, lem_p_char_eq P r hn lam x]
  change |P.real {x} * Real.exp (r x / lam) / μ - P.real {x} * Real.exp (r x / lam) * I| ≤ _
  have hdiff : P.real {x} * Real.exp (r x / lam) / μ - P.real {x} * Real.exp (r x / lam) * I =
      (P.real {x} * Real.exp (r x / lam) / μ) * (1 - μ * I) := by field_simp [hμ_pos.ne']
  have h_nn : 0 ≤ P.real {x} * Real.exp (r x / lam) / μ :=
    div_nonneg (mul_nonneg measureReal_nonneg (Real.exp_pos _).le) hμ_pos.le
  rw [hdiff, abs_mul, abs_of_nonneg h_nn]
  exact mul_le_mul_of_nonneg_left (abs_one_sub_mu_integral_inv_le P r hn hlam x) h_nn

/-- Universal `O(1 / n)` total-variation upper bound for Soft Best-of-`n` sampling. -/
theorem probTvDist_tiltedDist_softBonMeasure_le {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    probTvDist (tiltedDist P r lam) (softBonMeasure P r n lam) ≤
      tvRateConst P r lam / (n : ℝ) := by
  let _ : Fintype X := Fintype.ofFinite X; have _ := isProbabilityMeasure_softBonMeasure P r hn lam
  rw [probTvDist_eq_half_sum_abs]
  calc (1 / 2 : ℝ) * ∑ x : X, |(tiltedDist P r lam).real {x} - (softBonMeasure P r n lam).real {x}|
      ≤ (1 / 2 : ℝ) * ∑ x : X,
          (tiltedDist P r lam).real {x} * (2 * tvRateConst P r lam / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ ↦ abs_tilted_sub_softBon_le P r hn hlam x) (by norm_num)
    _ = tvRateConst P r lam / (n : ℝ) := by
        rw [← Finset.sum_mul, sum_prob_real_eq_one (tiltedDist P r lam), one_mul]; ring

/-- Universal `O(1 / n ^ 2)` KL-divergence upper bound for Soft Best-of-`n` sampling. -/
theorem toReal_klDiv_tiltedDist_softBonMeasure_le_sq {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal ≤
      klRateConst P r lam / (n : ℝ) ^ 2 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; have _ := isProbabilityMeasure_softBonMeasure P r hn lam
  have hne_ty : Nonempty X := nonempty_of_prob P
  have hne : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty_iff.mpr hne_ty
  set μ := ∫ y, expW r lam y ∂P; set Wmax := expWMax hne r lam; set C0 := 2 * tvRateConst P r lam
  have hμ_pos : 0 < μ := integral_exp_div_pos P r lam; have hWmax_pos := expWMax_pos hne r lam
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (klRateConst_nonneg P r lam) (sq_nonneg _)) ?_
  rw [klDiv_tiltedDist_softBonMeasure_eq P r hn lam]; refine ENNReal.ofReal_le_ofReal ?_
  set p : X → ℝ := fun x ↦ (tiltedDist P r lam).real {x}
  set q : X → ℝ := fun x ↦ (softBonMeasure P r n lam).real {x}
  have h_pt : ∀ x : X,
      p x * Real.log (p x / q x) - (p x - q x) ≤ (Wmax / μ) * p x * (C0 / (n : ℝ)) ^ 2 := by
    intro x; by_cases hPx : P {x} = 0
    · have hp0 : p x = 0 := by simp [p, Measure.real, hPx]
      have hq0 : q x = 0 := by
        dsimp only [q]; rw [lem_p_char_eq P r hn lam x]; simp [Measure.real, hPx]
      simp [hp0, hq0]
    · have hp_pos : 0 < p x := by
        simp only [p, tiltedDist_real_singleton]
        exact div_pos (mul_pos (ENNReal.toReal_pos hPx (measure_ne_top P _)) (Real.exp_pos _))
          hμ_pos
      have hq_pos : 0 < q x := softBonMeasure_real_singleton_pos_of_pos P r hn lam hPx
      have hq_lb : (μ / Wmax) * p x ≤ q x := by
        simp only [p, q, tiltedDist_real_singleton, lem_p_char_eq P r hn lam x]
        have h_inv_lb : 1 / Wmax ≤ ∫ xs : Fin (n - 1) → X, 1 / sampleAvgW r n lam x xs
            ∂(Measure.pi fun _ : Fin (n - 1) ↦ P) := by
          calc 1 / Wmax = ∫ _ : Fin (n - 1) → X, 1 / Wmax
              ∂(Measure.pi fun _ : Fin (n - 1) ↦ P) := by simp
            _ ≤ _ := integral_mono (integrable_const _) Integrable.of_finite fun xs ↦
                one_div_le_one_div_of_le
                  (lt_of_lt_of_le (expWMin_pos hne r lam) (sampleAvgW_bounds hne r hn lam x xs).1)
                  (sampleAvgW_bounds hne r hn lam x xs).2
        change (μ / Wmax) * (P.real {x} * Real.exp (r x / lam) / μ) ≤ _
        calc (μ / Wmax) * (P.real {x} * Real.exp (r x / lam) / μ)
            = P.real {x} * Real.exp (r x / lam) * (1 / Wmax) := by field_simp [hμ_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left h_inv_lb
              (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      have h_log : p x * Real.log (p x / q x) - (p x - q x) ≤ (p x - q x) ^ 2 / q x := by
        have h1 := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)) hp_pos.le
        have h2 : p x * (p x / q x - 1) - (p x - q x) = (p x - q x) ^ 2 / q x := by
          field_simp [hq_pos.ne']
        linarith
      have h_sq_le : (p x - q x) ^ 2 ≤ (p x * (C0 / (n : ℝ))) ^ 2 := by
        rw [← sq_abs (p x - q x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_tilted_sub_softBon_le P r hn hlam x) 2
      calc p x * Real.log (p x / q x) - (p x - q x) ≤ (p x - q x) ^ 2 / q x := h_log
        _ ≤ (p x * (C0 / (n : ℝ))) ^ 2 / ((μ / Wmax) * p x) :=
            div_le_div₀ (sq_nonneg _) h_sq_le (mul_pos (div_pos hμ_pos hWmax_pos) hp_pos) hq_lb
        _ = (Wmax / μ) * p x * (C0 / (n : ℝ)) ^ 2 := by
            field_simp [hp_pos.ne', hμ_pos.ne', hWmax_pos.ne']
  have hsum_p := sum_prob_real_eq_one (tiltedDist P r lam)
  have hsum_q := sum_prob_real_eq_one (softBonMeasure P r n lam)
  have hkl_eq : klRateConst P r lam = Wmax * C0 ^ 2 / μ := by
    simp only [klRateConst, klRateConstBase, C0, tvRateConst]; split_ifs; ring
  calc ∑ x : X, p x * Real.log (p x / q x)
      = (∑ x : X, (p x * Real.log (p x / q x) - (p x - q x))) +
          (∑ x : X, p x - ∑ x : X, q x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
    _ = ∑ x : X, (p x * Real.log (p x / q x) - (p x - q x)) := by
        rw [show ∑ x : X, p x = 1 from hsum_p, show ∑ x : X, q x = 1 from hsum_q]; simp
    _ ≤ ∑ x : X, (Wmax / μ) * p x * (C0 / (n : ℝ)) ^ 2 := Finset.sum_le_sum fun x _ ↦ h_pt x
    _ = klRateConst P r lam / (n : ℝ) ^ 2 := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [show ∑ x : X, p x = 1 from hsum_p, hkl_eq]
        ring

/-- Coefficient-of-variation KL upper bound
expressed using `ProbabilityTheory.sqCoeffOfVariation`. -/
theorem thm_KL_bound_sqCoeffOfVariation {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    klDiv (tiltedDist P r lam) (softBonMeasure P r n lam) ≤
      ENNReal.ofReal (Real.log (1 + (1 / (n : ℝ)) *
        sqCoeffOfVariation (fun x ↦ Real.exp (r x / lam)) P)) := by
  rw [sqCoeffOfVariation_def]
  exact thm_KL_bound_cv P r hn hlam

/-- Real-valued `.toReal` version of `thm_KL_bound_sqCoeffOfVariation`. -/
theorem toReal_klDiv_tiltedDist_softBonMeasure_le_sqCoeffOfVariation {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal ≤
      Real.log (1 + (1 / (n : ℝ)) *
        sqCoeffOfVariation (fun x ↦ Real.exp (r x / lam)) P) := by
  rw [sqCoeffOfVariation_def]
  exact toReal_klDiv_tiltedDist_softBonMeasure_le_cv P r hn hlam

end UniversalBounds

section BinarySetup

/-- Binary indicator reward `1_{x = true}` on `Bool`. -/
def r_ind (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional unfolding of `r_ind`. -/
theorem r_ind_def (b : Bool) : r_ind b = if b then 1 else 0 := by rfl

/-- Evaluation of `r_ind` at `false`. -/
@[simp] theorem r_ind_false : r_ind false = 0 := by rfl

/-- Evaluation of `r_ind` at `true`. -/
@[simp] theorem r_ind_true : r_ind true = 1 := by rfl

end BinarySetup

section LowerBoundDisproof

/-- Case-2 universal disproof of Theorem 2: for any finite space,
probability measure `P`, reward `r`, temperature `λ > 0`, and constant `C' > 0`, both claimed
lower bounds fail strictly for all sufficiently large `n`. -/
theorem thm_KL_lowerbound_disproof {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {C' : ℝ} (hC' : 0 < C') :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      probTvDist (tiltedDist P r lam) (softBonMeasure P r n lam) < C' / Real.sqrt ((n : ℝ) - 1) ∧
      (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal < C' / (n : ℝ) := by
  set Ctv := tvRateConst P r lam; set Ckl := klRateConst P r lam
  refine ⟨max (Nat.ceil ((Ctv / C') ^ 2) + 2) (Nat.ceil (Ckl / C') + 2),
    le_trans (by omega) (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_ge2 : 2 ≤ n := le_trans (le_trans (by omega) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn_ge2; linarith
  have hn_gt_sq : Ctv ^ 2 < (n : ℝ) * C' ^ 2 := by
    have h : (Ctv / C') ^ 2 < (n : ℝ) := (Nat.le_ceil _).trans_lt
      (Nat.cast_lt.mpr (lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) hn)))
    rwa [div_pow, div_lt_iff₀ (sq_pos_of_pos hC')] at h
  have hn_gt_kl : Ckl < (n : ℝ) * C' := by
    have h : Ckl / C' < (n : ℝ) := (Nat.le_ceil _).trans_lt
      (Nat.cast_lt.mpr (lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) hn)))
    rwa [div_lt_iff₀ hC'] at h
  refine ⟨?_, lt_of_le_of_lt
    (toReal_klDiv_tiltedDist_softBonMeasure_le_sq P r (by omega : 0 < n) hlam)
    ((div_lt_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos).mpr (by nlinarith [hn_pos]))⟩
  have h_sq_lt : (Ctv * Real.sqrt ((n : ℝ) - 1)) ^ 2 < (C' * (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn1_pos.le, mul_pow]; nlinarith [sq_nonneg Ctv]
  exact lt_of_le_of_lt (probTvDist_tiltedDist_softBonMeasure_le P r (by omega : 0 < n) hlam)
    ((div_lt_div_iff₀ hn_pos (Real.sqrt_pos.mpr hn1_pos)).mpr
      (lt_of_pow_lt_pow_left₀ 2 (by positivity) h_sq_lt))

end LowerBoundDisproof

section BinarySharpness

/-- Exact squared coefficient of variation for the binary Bernoulli example. -/
theorem binary_sqCoeffOfVariation_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {lam : ℝ} (_ : 0 < lam) :
    sqCoeffOfVariation (fun x ↦ Real.exp (r_ind x / lam))
        (bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩) =
      p * (1 - p) * (Real.exp (1 / lam) - 1) ^ 2 / (p * Real.exp (1 / lam) + (1 - p)) ^ 2 := by
  let P : Measure Bool := bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩
  set W : Bool → ℝ := fun x ↦ Real.exp (r_ind x / lam)
  have hMemLp : MemLp W 2 P :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).mpr
      Integrable.of_finite
  have hP_false : P.real {false} = 1 - p := by simp [P]
  have hP_true : P.real {true} = p := by simp [P]
  have hmean : ∫ x : Bool, W x ∂P = p * Real.exp (1 / lam) + (1 - p) := by
    rw [integral_eq_sum_measureReal, Fintype.sum_bool, hP_false, hP_true]; simp [W]
  have hsq : ∫ x : Bool, W x ^ 2 ∂P = p * Real.exp (1 / lam) ^ 2 + (1 - p) := by
    rw [integral_eq_sum_measureReal, Fintype.sum_bool, hP_false, hP_true]; simp [W]
  rw [sqCoeffOfVariation_def, variance_eq_sub hMemLp]
  change (∫ x : Bool, W x ^ 2 ∂P - (∫ x : Bool, W x ∂P) ^ 2) / (∫ x : Bool, W x ∂P) ^ 2 = _
  rw [hsq, hmean]; ring

/-- Case-1 counterexample refuting the literal `(1 / n) CV^2` binary sharpness claim in
`guarantees.tex:50` and `appendix.tex:279`. -/
theorem binary_sharpness_literal_counterexample {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (klDiv (tiltedDist (bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩) r_ind lam)
        (softBonMeasure (bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩) r_ind n lam)).toReal <
        (1 / 2 : ℝ) * (1 / (n : ℝ)) *
          sqCoeffOfVariation (fun x ↦ Real.exp (r_ind x / lam))
            (bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩
  set K := klRateConst P r_ind lam
  set cv2 := sqCoeffOfVariation (fun x ↦ Real.exp (r_ind x / lam)) P
  have hcv2_pos : 0 < cv2 := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have he1 : 0 < Real.exp (1 / lam) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    change 0 < sqCoeffOfVariation _ P
    rw [binary_sqCoeffOfVariation_eq hp0 hp1 hlam]; positivity
  refine ⟨Nat.ceil (2 * K / cv2) + 1, by omega, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_gt : 2 * K < (n : ℝ) * cv2 := by
    have h : 2 * K / cv2 < (n : ℝ) := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (by omega))
    rwa [div_lt_iff₀ hcv2_pos] at h
  refine lt_of_le_of_lt
    (toReal_klDiv_tiltedDist_softBonMeasure_le_sq P r_ind (by omega : 0 < n) hlam) ?_
  rw [show (1 / 2 : ℝ) * (1 / (n : ℝ)) * cv2 = cv2 / (2 * (n : ℝ)) by ring,
    div_lt_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]
  nlinarith [hn_pos]

/-- Sharp `Ω(1 / n)` total-variation lower bound on the binary Bernoulli example for all
`n ≥ 1`. -/
theorem binary_tv_lower_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (_ : 0 < lam) :
    (p * (1 - p) * (Real.exp (1 / lam) - 1) / (p * Real.exp (1 / lam) + (1 - p)) ^ 2) /
        (n : ℝ) ≤
      probTvDist (tiltedDist (bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩) r_ind lam)
        (softBonMeasure (bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩) r_ind n lam) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩
  have hP_false : P.real {false} = 1 - p := by simp [P]
  have hP_true : P.real {true} = p := by simp [P]
  set μ := ∫ y : Bool, Real.exp (r_ind y / lam) ∂P
  have hμ_eq : μ = p * Real.exp (1 / lam) + (1 - p) := by
    rw [show μ = ∫ y : Bool, Real.exp (r_ind y / lam) ∂P from rfl,
      integral_eq_sum_measureReal, Fintype.sum_bool, hP_false, hP_true]; simp
  have hμ_pos : 0 < μ := integral_exp_div_pos P r_ind lam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set μ_pi := Measure.pi fun _ : Fin (n - 1) ↦ P
  set Y : (Fin (n - 1) → Bool) → ℝ := fun xs ↦
    (1 / (n : ℝ)) * (1 + ∑ i : Fin (n - 1), Real.exp (r_ind (xs i) / lam))
  have h_pt : ∀ xs : Fin (n - 1) → Bool, (μ - Y xs) / μ ^ 2 ≤ 1 / Y xs - 1 / μ := fun xs ↦ by
    have hs : 0 ≤ ∑ i : Fin (n - 1), Real.exp (r_ind (xs i) / lam) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hY : 0 < Y xs := by positivity
    have hid : 1 / Y xs - 1 / μ = (μ - Y xs) / μ ^ 2 + (μ - Y xs) ^ 2 / (μ ^ 2 * Y xs) := by
      field_simp [hY.ne', hμ_pos.ne']; ring
    linarith [show 0 ≤ (μ - Y xs) ^ 2 / (μ ^ 2 * Y xs) by positivity]
  have h_int_Y : ∫ xs, Y xs ∂μ_pi = (1 / (n : ℝ)) * (1 + ((n - 1 : ℕ) : ℝ) * μ) := by
    have h_each : ∀ i : Fin (n - 1), ∫ xs, Real.exp (r_ind (xs i) / lam) ∂μ_pi = μ :=
      fun i ↦ integral_eval_fin P i (fun y ↦ Real.exp (r_ind y / lam))
    simp only [Y]; rw [integral_const_mul, integral_add (integrable_const _) Integrable.of_finite,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [h_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_int_lb : (μ - ∫ xs, Y xs ∂μ_pi) / μ ^ 2 ≤ (∫ xs, 1 / Y xs ∂μ_pi) - 1 / μ := by
    simpa [integral_div, integral_sub (integrable_const _) Integrable.of_finite,
      integral_sub Integrable.of_finite (integrable_const _)] using
      integral_mono (μ := μ_pi) Integrable.of_finite Integrable.of_finite h_pt
  have h_mean_gap : μ - ∫ xs, Y xs ∂μ_pi = p * (Real.exp (1 / lam) - 1) / (n : ℝ) := by
    rw [h_int_Y, Nat.cast_pred hn, hμ_eq]; field_simp [hn_pos.ne']; ring
  have h_false_diff :
      (p * (1 - p) * (Real.exp (1 / lam) - 1) / (p * Real.exp (1 / lam) + (1 - p)) ^ 2) /
          (n : ℝ) ≤
        (softBonMeasure P r_ind n lam).real {false} - (tiltedDist P r_ind lam).real {false} := by
    rw [lem_p_char_eq P r_ind hn lam false, tiltedDist_real_singleton, hP_false]
    simp only [r_ind_false, zero_div, Real.exp_zero, mul_one]
    change _ ≤ (1 - p) * (∫ xs, 1 / Y xs ∂μ_pi) - (1 - p) / μ
    rw [show (1 - p) * (∫ xs, 1 / Y xs ∂μ_pi) - (1 - p) / μ =
        (1 - p) * ((∫ xs, 1 / Y xs ∂μ_pi) - 1 / μ) by ring]
    calc _ = (1 - p) * ((μ - ∫ xs, Y xs ∂μ_pi) / μ ^ 2) := by rw [h_mean_gap, hμ_eq]; ring
      _ ≤ (1 - p) * ((∫ xs, 1 / Y xs ∂μ_pi) - 1 / μ) :=
          mul_le_mul_of_nonneg_left h_int_lb (sub_nonneg.mpr hp1.le)
  have _ := isProbabilityMeasure_softBonMeasure P r_ind hn lam
  rw [probTvDist_eq_sum_pos_part, Fintype.sum_bool]
  linarith [le_max_right (0 : ℝ) ((softBonMeasure P r_ind n lam).real {false} -
    (tiltedDist P r_ind lam).real {false}),
    le_max_left (0 : ℝ) ((softBonMeasure P r_ind n lam).real {true} -
      (tiltedDist P r_ind lam).real {true})]

/-- Sharp `Ω(1 / n ^ 2)` KL-divergence lower bound on the binary Bernoulli example for all
`n ≥ 1` via Pinsker's inequality. -/
theorem binary_kl_lower_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    2 * (p * (1 - p) * (Real.exp (1 / lam) - 1) /
        (p * Real.exp (1 / lam) + (1 - p)) ^ 2) ^ 2 / (n : ℝ) ^ 2 ≤
      (klDiv (tiltedDist (bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩) r_ind lam)
        (softBonMeasure (bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩) r_ind n lam)).toReal := by
  let P : Measure Bool := bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩
  have _ := isProbabilityMeasure_softBonMeasure P r_ind hn lam
  have hfin : klDiv (tiltedDist P r_ind lam) (softBonMeasure P r_ind n lam) ≠ ∞ := by
    rw [klDiv_tiltedDist_softBonMeasure_eq P r_ind hn lam]; exact ENNReal.ofReal_ne_top
  have hc_nn : 0 ≤ (p * (1 - p) * (Real.exp (1 / lam) - 1) /
      (p * Real.exp (1 / lam) + (1 - p)) ^ 2) / (n : ℝ) := by
    have hp_sub : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
    have hexp_ge : 0 ≤ Real.exp (1 / lam) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (div_pos one_pos hlam).le)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  have hsq := pow_le_pow_left₀ hc_nn
    ((binary_tv_lower_bound hp0 hp1 hn hlam).trans (probTvDist_le_sqrt_half_klDiv hfin)) 2
  rw [Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg (by norm_num))] at hsq
  have hid : 2 * (p * (1 - p) * (Real.exp (1 / lam) - 1) /
      (p * Real.exp (1 / lam) + (1 - p)) ^ 2) ^ 2 / (n : ℝ) ^ 2 = 2 * ((p * (1 - p) *
      (Real.exp (1 / lam) - 1) / (p * Real.exp (1 / lam) + (1 - p)) ^ 2) / (n : ℝ)) ^ 2 := by ring
  linarith

end BinarySharpness

section NonVacuity

/-- Standing-hypothesis non-vacuity witness on the `Bool` fair coin at `n = 2`, `λ = 1`:
all standing hypotheses and upper bounds hold strictly while the Theorem 2 lower bound fails. -/
theorem non_vacuity_tilted_softBon :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (r : Bool → ℝ) (lam : ℝ) (n : ℕ),
      0 < n ∧ 0 < lam ∧ (∀ x : Bool, 0 ≤ r x ∧ r x ≤ 1) ∧
      0 < variance (fun x ↦ Real.exp (r x / lam)) P ∧
      0 < probTvDist (tiltedDist P r lam) (softBonMeasure P r n lam) ∧
      0 < (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal ∧
      probTvDist (tiltedDist P r lam) (softBonMeasure P r n lam) ≤
        tvRateConst P r lam / (n : ℝ) ∧
      (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal ≤
        klRateConst P r lam / (n : ℝ) ^ 2 ∧
      (¬ ∃ C' : ℝ, 0 < C' ∧ ∀ k : ℕ, 2 ≤ k →
        C' / Real.sqrt ((k : ℝ) - 1) ≤
          probTvDist (tiltedDist P r lam) (softBonMeasure P r k lam)) ∧
      (¬ ∃ C' : ℝ, 0 < C' ∧ ∀ k : ℕ, 1 ≤ k →
        C' / (k : ℝ) ≤
          (klDiv (tiltedDist P r lam) (softBonMeasure P r k lam)).toReal) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hP : IsProbabilityMeasure P := inferInstance
  have hsub : 0 < Real.exp (1 / 1) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have htv_pos : 0 < probTvDist (tiltedDist P r_ind 1) (softBonMeasure P r_ind 2 1) :=
    lt_of_lt_of_le (by positivity)
      (binary_tv_lower_bound (p := 1 / 2) (by norm_num) (by norm_num) (n := 2) (by norm_num)
        one_pos)
  have hkl_pos : 0 < (klDiv (tiltedDist P r_ind 1) (softBonMeasure P r_ind 2 1)).toReal :=
    lt_of_lt_of_le (by positivity)
      (binary_kl_lower_bound (p := 1 / 2) (by norm_num) (by norm_num) (n := 2) (by norm_num)
        one_pos)
  have hvar : 0 < variance (fun x ↦ Real.exp (r_ind x / 1)) P := by
    have hcv_pos : 0 < sqCoeffOfVariation (fun x ↦ Real.exp (r_ind x / 1)) P := by
      rw [binary_sqCoeffOfVariation_eq (p := 1 / 2) (by norm_num) (by norm_num) one_pos]; positivity
    rw [sqCoeffOfVariation_def] at hcv_pos
    exact pos_of_mul_pos_left hcv_pos (inv_nonneg.mpr (sq_nonneg _))
  refine ⟨P, hP, r_ind, 1, 2, by norm_num, one_pos, fun x ↦ by cases x <;> norm_num,
    hvar, htv_pos, hkl_pos,
    probTvDist_tiltedDist_softBonMeasure_le P r_ind (by norm_num) one_pos,
    toReal_klDiv_tiltedDist_softBonMeasure_le_sq P r_ind (by norm_num) one_pos,
    ?_, ?_⟩
  · rintro ⟨C', hC', htv⟩
    obtain ⟨n₀, hn₀, hbad⟩ := thm_KL_lowerbound_disproof P r_ind one_pos hC'
    exact not_le_of_gt (hbad n₀ le_rfl).1 (htv n₀ hn₀)
  · rintro ⟨C', hC', hkl⟩
    obtain ⟨n₀, hn₀, hbad⟩ := thm_KL_lowerbound_disproof P r_ind one_pos hC'
    exact not_le_of_gt (hbad n₀ le_rfl).2 (hkl n₀ (by omega))

/-- Joint non-vacuity and non-degeneracy witness on the `Bool` fair coin across the
upper-bound, relative-reward, Donsker–Varadhan sub-Gaussian, variational optimality, and
blockwise matching theorems (`n = 2`, `ε = 1 / 2`, `λ = 1`, `m = 2`, `λ' = 1`, `ε_blk = 1`). -/
theorem non_vacuity_upper_and_variational :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (r : Bool → ℝ)
      (n m : ℕ) (lam eps lam' eps_blk : ℝ),
      0 < n ∧ 0 < m ∧ 0 < lam ∧ 0 < eps ∧ 0 < lam' ∧ 0 < eps_blk ∧
      (∀ x : Bool, 0 ≤ r x ∧ r x ≤ 1) ∧
      (∀ x : Bool, r x = 0 ∨ r x = 1) ∧
      0 < ∫ x, r x ∂P ∧
      ∫ x, r x ∂P + (1 / 4 : ℝ) < 1 ∧
      1 / Real.log (1 + 4 * (n : ℝ) * eps) ≤ lam ∧
      0 < (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal ∧
      klDiv (tiltedDist P r lam) (softBonMeasure P r n lam) ≤ ENNReal.ofReal eps ∧
      0 < ∫ x, r x / lam ∂tiltedDist P r lam ∧
      0 < M_tilted P r lam ∧
      0 < ((∫ x, r x / lam ∂tiltedDist P r lam) -
          (∫ x, r x / lam ∂softBonMeasure P r n lam)) /
        (∫ x, r x / lam ∂tiltedDist P r lam) ∧
      HasSubgaussianMGF
        (fun x ↦ r x / lam - ∫ y, r y / lam ∂softBonMeasure P r n lam)
        (Real.toNNReal ((1 / 2 : ℝ) ^ 2)) (softBonMeasure P r n lam) ∧
      P ≠ tiltedDist P r lam ∧
      klDiv P P ≤ klDiv (tiltedDist P r lam) P ∧
      ∫ x, r x ∂P < ∫ x, r x ∂tiltedDist P r lam ∧
      (1 / eps_blk) * ((1 + (Real.exp (1 / lam') - 1) / 4) ^ m - 1) ≤ (n : ℝ) ∧
      0 < (klDiv (blockwiseTiltedDist P r m (lam' / m))
        (blockwiseSoftBonMeasure P r m n (lam' / m))).toReal := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hP : IsProbabilityMeasure P := inferInstance
  have _ := isProbabilityMeasure_softBonMeasure P r_ind (by norm_num : 0 < 2) 1
  have hP_false : P.real {false} = 1 / 2 := by simp [P]; norm_num
  have hP_true : P.real {true} = 1 / 2 := by simp [P]
  have hr01 : ∀ x : Bool, 0 ≤ r_ind x ∧ r_ind x ≤ 1 := fun x ↦ by cases x <;> norm_num
  have hr_bin : ∀ x : Bool, r_ind x = 0 ∨ r_ind x = 1 := fun x ↦ by cases x <;> simp
  have hint_P : ∫ x, r_ind x ∂P = 1 / 2 := by
    rw [integral_eq_sum_measureReal, Fintype.sum_bool, hP_false, hP_true]; simp
  have hexp1_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hexp1_ub : Real.exp 1 ≤ 27 / 8 := by
    have hneg : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have hthird : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      rw [Real.exp_neg] at hneg
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) hneg
      rw [inv_inv] at hinv
      linarith
    calc
      Real.exp 1 = Real.exp (1 / 3 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 / 2 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le hthird 3
      _ = 27 / 8 := by norm_num
  have hcor1_lam : 1 / Real.log (1 + 4 * ((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) ≤ (1 : ℝ) := by
    have harg : 1 + 4 * ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 5 := by norm_num
    rw [harg]
    have hlog5_gt : (1 : ℝ) < Real.log 5 := by
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 5 := Real.log_lt_log (Real.exp_pos 1) (by linarith)
    exact (div_le_one (by linarith)).mpr hlog5_gt.le
  have hsub : 0 < Real.exp (1 / 1) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hkl_pos : 0 < (klDiv (tiltedDist P r_ind 1) (softBonMeasure P r_ind 2 1)).toReal :=
    lt_of_lt_of_le (by positivity)
      (binary_kl_lower_bound (p := 1 / 2) (by norm_num) (by norm_num) (n := 2) (by norm_num)
        one_pos)
  have hZ : ∫ x, Real.exp (r_ind x / 1) ∂P = (1 + Real.exp 1) / 2 := by
    rw [integral_eq_sum_measureReal, Fintype.sum_bool, hP_false, hP_true]; simp; ring
  have htilt_true : (tiltedDist P r_ind 1).real {true} = Real.exp 1 / (1 + Real.exp 1) := by
    rw [tiltedDist_real_singleton, hP_true, hZ]
    simp only [r_ind_true, div_one]
    have hpos : 0 < 1 + Real.exp 1 := by positivity
    field_simp
  have hint_tilt : ∫ x, r_ind x / 1 ∂tiltedDist P r_ind 1 = Real.exp 1 / (1 + Real.exp 1) := by
    rw [integral_eq_sum_measureReal, Fintype.sum_bool, htilt_true]; simp
  have hint_tilt_raw : ∫ x, r_ind x ∂tiltedDist P r_ind 1 = Real.exp 1 / (1 + Real.exp 1) := by
    simpa using hint_tilt
  have hsoft_true :
      (softBonMeasure P r_ind 2 1).real {true} =
        (3 * Real.exp 1 + 1) / (4 * (Real.exp 1 + 1)) := by
    rw [lem_p_char_eq P r_ind (by norm_num : 0 < 2) 1 true, hP_true]
    simp only [r_ind_true, div_one]
    rw [integral_eq_sum_measureReal,
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
        (fun b : Bool ↦ (1 / 2 : ℝ) * (1 / ((1 / (2 : ℝ)) * (Real.exp 1 + Real.exp (r_ind b)))))
        (fun xs ↦ by
          have hpi : (Measure.pi fun _ : Fin 1 ↦ P).real {xs} = P.real {xs 0} := by
            rw [Measure.real, Measure.pi_singleton, Fin.prod_univ_one]; rfl
          rw [hpi, Fin.sum_univ_one]
          cases h0 : xs 0 <;> simp [h0, hP_false, hP_true, Equiv.funUnique])]
    rw [Fintype.sum_bool]; simp only [r_ind_false, r_ind_true, Real.exp_zero]
    have h1 : 0 < Real.exp 1 + 1 := by positivity
    have h2 : 0 < Real.exp 1 + Real.exp 1 := by positivity
    field_simp; ring
  have hint_soft :
      ∫ x, r_ind x / 1 ∂softBonMeasure P r_ind 2 1 =
        (3 * Real.exp 1 + 1) / (4 * (Real.exp 1 + 1)) := by
    rw [integral_eq_sum_measureReal, Fintype.sum_bool, hsoft_true]; simp
  have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    (μ := softBonMeasure P r_ind 2 1) (X := fun x : Bool ↦ r_ind x / (1 : ℝ))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (measurable_of_finite _).aemeasurable
    (ae_of_all _ fun x ↦ by cases x <;> norm_num)
  have hc_eq : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = Real.toNNReal ((1 / 2 : ℝ) ^ 2) := by
    ext; norm_num
  rw [hc_eq] at hsubG
  let μ_pi : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ P
  let f : (Fin 2 → Bool) → ℝ := additiveReward r_ind 2
  have _ := isProbabilityMeasure_softBonMeasure μ_pi f (by norm_num : 0 < 2) (1 / 2)
  have _ := isProbabilityMeasure_blockwiseSoftBonMeasure P r_ind 2 (by norm_num : 0 < 2)
    ((1 : ℝ) / (2 : ℕ))
  set Z2 := ∫ ys : Fin 2 → Bool, Real.exp (f ys / (1 / 2)) ∂μ_pi
  have hZ2_eq : Z2 = ((1 + Real.exp 1) / 2) ^ 2 := by
    dsimp only [Z2, f]
    rw [integral_exp_additiveReward_pi_eq, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, hZ]
  have hZ2_gt : 1 < Z2 := by
    rw [hZ2_eq]
    have h1 : 1 < (1 + Real.exp 1) / 2 := by linarith
    nlinarith
  let x₀ : Fin 2 → Bool := fun _ ↦ false
  have hx₀_mass : μ_pi.real {x₀} = 1 / 4 := by
    rw [Measure.real, Measure.pi_singleton, Fin.prod_univ_two, ENNReal.toReal_mul]
    change P.real {x₀ 0} * P.real {x₀ 1} = 1 / 4
    simp [x₀, hP_false]; norm_num
  have hfx₀ : f x₀ = 0 := by simp [f, x₀, additiveReward_apply]
  have hlb := lem_p_char_lb μ_pi f (by norm_num : 0 < 2) (1 / 2) x₀
  rw [hfx₀, zero_div, Real.exp_zero, hx₀_mass] at hlb
  have hD_lt : (1 / (2 : ℝ)) * 1 + ((2 - 1 : ℝ) / 2) * Z2 < Z2 := by linarith
  have hD_pos : 0 < (1 / (2 : ℝ)) * 1 + ((2 - 1 : ℝ) / 2) * Z2 := by linarith
  have hlt_x₀ : (tiltedDist μ_pi f (1 / 2)).real {x₀} <
      (softBonMeasure μ_pi f 2 (1 / 2)).real {x₀} := by
    rw [tiltedDist_real_singleton, hfx₀, zero_div, Real.exp_zero, hx₀_mass, div_eq_mul_inv]
    have hinv_lt : Z2⁻¹ < ((1 / (2 : ℝ)) * 1 + ((2 - 1 : ℝ) / 2) * Z2)⁻¹ :=
      inv_strictAnti₀ hD_pos hD_lt
    have hmul := mul_lt_mul_of_pos_left hinv_lt (by norm_num : (0 : ℝ) < 1 / 4 * 1)
    exact hmul.trans_le hlb
  have hne_blk : blockwiseTiltedDist P r_ind 2 ((1 : ℝ) / (2 : ℕ)) ≠
      blockwiseSoftBonMeasure P r_ind 2 2 ((1 : ℝ) / (2 : ℕ)) := by
    rw [blockwiseTiltedDist_def, blockwiseSoftBonMeasure_def]
    intro heq
    have h1 : (tiltedDist μ_pi f (1 / 2)).real {x₀} =
        (softBonMeasure μ_pi f 2 (1 / 2)).real {x₀} :=
      congrArg (fun ν : Measure (Fin 2 → Bool) ↦ ν.real {x₀}) heq
    linarith
  have hfin_blk : klDiv (blockwiseTiltedDist P r_ind 2 ((1 : ℝ) / (2 : ℕ)))
      (blockwiseSoftBonMeasure P r_ind 2 2 ((1 : ℝ) / (2 : ℕ))) ≠ ⊤ := by
    rw [blockwiseTiltedDist_def, blockwiseSoftBonMeasure_def,
      klDiv_tiltedDist_softBonMeasure_eq _ _ (by norm_num : 0 < 2)]
    exact ENNReal.ofReal_ne_top
  have hne_zero_blk : klDiv (blockwiseTiltedDist P r_ind 2 ((1 : ℝ) / (2 : ℕ)))
      (blockwiseSoftBonMeasure P r_ind 2 2 ((1 : ℝ) / (2 : ℕ))) ≠ 0 := by
    rwa [ne_eq, InformationTheory.klDiv_eq_zero_iff]
  refine ⟨P, hP, r_ind, 2, 2, 1, 1 / 2, 1, 1,
    by norm_num, by norm_num, one_pos, by norm_num, one_pos, one_pos,
    hr01, hr_bin, by linarith, by linarith, hcor1_lam, hkl_pos,
    cor_lambda_lower_bound P r_ind hr01 (by norm_num) (by norm_num) hcor1_lam,
    ?_, ?_, ?_, hsubG, ?_, ?_, ?_, ?_, ENNReal.toReal_pos hne_zero_blk hfin_blk⟩
  · rw [hint_tilt]; exact div_pos (Real.exp_pos 1) (by positivity)
  · rw [M_tilted_def, hZ, div_one, sub_pos, lt_div_iff₀ (by positivity)]; linarith
  · rw [hint_tilt, hint_soft]
    have hden1 : 0 < 1 + Real.exp 1 := by positivity
    refine div_pos ?_ (div_pos (Real.exp_pos 1) hden1)
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hden1]; nlinarith
  · intro heq
    have h1 : P.real {true} = (tiltedDist P r_ind 1).real {true} :=
      congrArg (fun ν : Measure Bool ↦ ν.real {true}) heq
    rw [hP_true, htilt_true, eq_div_iff (by positivity)] at h1
    linarith
  · simp [klDiv_self]
  · rw [hint_P, hint_tilt_raw, lt_div_iff₀ (by positivity)]; linarith
  · simp only [div_one, one_mul, Nat.cast_ofNat]
    have hbase : 0 ≤ 1 + (Real.exp 1 - 1) / 4 := by linarith
    have hpow : (1 + (Real.exp 1 - 1) / 4) ^ (2 : ℕ) ≤ (51 / 32 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hbase (by linarith) 2
    linarith [show ((51 / 32 : ℝ) ^ (2 : ℕ)) ≤ 3 by norm_num]

/-- Explicit `Bool` fair-coin witness refuting both lower-bound claims of Theorem 2. -/
theorem thm_KL_lowerbound_witness_disproof :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (r : Bool → ℝ) (lam : ℝ),
      (∀ x : Bool, 0 ≤ r x ∧ r x ≤ 1) ∧ 0 < lam ∧
      0 < variance (fun x ↦ Real.exp (r x / lam)) P ∧
      (¬ ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 2 ≤ n →
        C' / Real.sqrt ((n : ℝ) - 1) ≤
          probTvDist (tiltedDist P r lam) (softBonMeasure P r n lam)) ∧
      (¬ ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 1 ≤ n →
        C' / (n : ℝ) ≤
          (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal) := by
  obtain ⟨P, hP, r, lam, _, _, hlam, hr, hvar, _, _, _, _, htv, hkl⟩ := non_vacuity_tilted_softBon
  exact ⟨P, hP, r, lam, hr, hlam, hvar, htv, hkl⟩

end NonVacuity

end Papers.arxiv_2505_03156
