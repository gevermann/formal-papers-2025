module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Zhi Fu, Vadim Kaloshin,
   Zhiqiang Li, Carlangelo Liverani, "Normal distribution of Lyapunov exponents of periodic
   orbits for expanding circle maps", arXiv:2511.15662, https://arxiv.org/abs/2511.15662.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15662.Defs
public import Papers.arxiv_2511_15662.Average
public import Papers.arxiv_2511_15662.Variance
public import Papers.arxiv_2511_15662.Characteristic
public import PaperLib.Dynamics.Circle.SmoothExpandingMap
public import Mathlib.Probability.Distributions.Gaussian.Real

import Papers.arxiv_2511_15662.Partition
import PaperLib.Dynamics.Circle.ExpandingTransferOperator
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Normal Distribution of Periodic Lyapunov Exponents (Main Theorem)

Completion of Section 5 and Main Theorem of
`Normal_distribution_final.tex` (`arXiv:2511.15662`): quantitative Berry--Esseen convergence at
rate $\mathcal{O}(n^{-1/4})$ of the standardized empirical distribution of periodic-orbit Lyapunov
exponents $(\chi_n - \overline{\chi})\sqrt{n} / \sigma$ to the standard normal distribution over
all intervals $[a, b]$ with $a, b \in \mathbb{R} \cup \{+\infty\}$ ($a < b$), together with the
extended-real and finite-interval generalizations and a concrete analytic non-vacuity witness.

## Main declarations

- `Papers.arxiv_2511_15662.abs_empiricalCdf_sub_gaussianCdf_le`: quantitative uniform CDF
  rate $|F_n(x) - \Phi(x)| \le C n^{-1/4}$.
- `Papers.arxiv_2511_15662.abs_standardizedMeasure_Iio_sub_gaussianCdf_le`: quantitative
  left-open CDF bound for `Set.Iio x`.
- `Papers.arxiv_2511_15662.main_theorem_ereal`: extended-real (`EReal`) interval Berry--Esseen
  theorem with explicit `sigma f`.
- `Papers.arxiv_2511_15662.main_theorem_with_sigma`: `WithTop ℝ` interval Berry--Esseen theorem
  with explicit `sigma f`.
- `Papers.arxiv_2511_15662.main_theorem`: Main Theorem (`theoremM`) over `WithTop ℝ`
  intervals $[a, b]$ with $a < b$.
- `Papers.arxiv_2511_15662.main_theorem_real`: finite-endpoint interval-integral variant of
  `main_theorem` for $a, b \in \mathbb{R}$ ($a < b$).
- `Papers.arxiv_2511_15662.main_theorem_sinCosExpandingMap`: concrete non-vacuity witness
  instantiating `main_theorem` on `Dynamics.sinCosExpandingMap` for all $r \ge 2$.

## Source correspondence

- `Normal_distribution_final.tex` (`arXiv:2511.15662`):
  - Section 5 (`\label{Eq:Int}`, lines 1185–1294): `abs_empiricalCdf_sub_gaussianCdf_le`,
    `abs_standardizedMeasure_Iio_sub_gaussianCdf_le`.
  - Section 1 (`theoremM`, lines 940–945): `main_theorem_ereal`, `main_theorem_with_sigma`,
    `main_theorem`, `main_theorem_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15662

open Dynamics Filter MeasureTheory Set
open scoped ContDiff NNReal

section BerryEsseenCDF

private lemma abs_cdf_gaussianReal_zero_one_sub_le (u v : ℝ) :
    |ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) u -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) v| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * |u - v| := by
  have hpdf_le : ∀ z : ℝ,
      ‖ProbabilityTheory.gaussianPDFReal 0 1 z‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z),
      ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1))
    (f' := ProbabilityTheory.gaussianPDFReal 0 1) (s := Set.univ)
    (C := (Real.sqrt (2 * Real.pi))⁻¹)
    (fun z _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).hasDerivWithinAt)
    (fun z _ ↦ hpdf_le z) convex_univ (Set.mem_univ v) (Set.mem_univ u)

private lemma gaussianReal_zero_one_real_eq_integral (s : Set ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).real s =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in s, Real.exp (-(x ^ 2 / 2)) := by
  rw [Measure.real_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero s,
    ENNReal.toReal_ofReal
      (integral_nonneg fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x),
    ← integral_const_mul]
  congr 1
  ext x
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]

private lemma gaussianReal_zero_one_real_Iio (x : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Iio x) =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  rw [← Set.Iic_sdiff_right,
    measureReal_sdiff (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl))
      (measurableSet_singleton x)]
  simp_rw [Measure.real_def]
  rw [measure_singleton, ENNReal.toReal_zero, sub_zero, ← Measure.real_def,
    ← ProbabilityTheory.cdf_eq_real]

private lemma periodicProb_scaled_mem_eq (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    periodicProb f n {y : ℝ | (y - chiBar f) * Real.sqrt n / σ ∈ s} =
      (standardizedMeasure f σ n).real s := by
  rw [periodicProb_apply, standardizedMeasure_def, map_measureReal_apply (by fun_prop) hs]
  rfl

private noncomputable def withTopToEReal : WithTop ℝ → EReal
  | ⊤ => ⊤
  | (x : ℝ) => (x : EReal)

private lemma withTopToEReal_lt_iff {a b : WithTop ℝ} :
    withTopToEReal a < withTopToEReal b ↔ a < b := by
  cases a <;> cases b <;> simp [withTopToEReal, WithTop.coe_lt_coe, EReal.coe_lt_coe_iff]

private lemma mem_Icc_withTop_iff_withTopToEReal {a b : WithTop ℝ} (x : ℝ) :
    (a ≤ (x : WithTop ℝ) ∧ (x : WithTop ℝ) ≤ b) ↔
      (withTopToEReal a ≤ (x : EReal) ∧ (x : EReal) ≤ withTopToEReal b) := by
  cases a <;> cases b <;>
    simp [withTopToEReal, WithTop.coe_le_coe, EReal.coe_le_coe_iff]

/-- Quantitative uniform Berry--Esseen CDF rate (`Eq:Int` + $I_1 + I_2$):
$|F_n(x) - \Phi(x)| \le C / n^{1/4}$ for all $n \ge 1$ and $x \in \mathbb{R}$. -/
theorem abs_empiricalCdf_sub_gaussianCdf_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (hσ : 0 < sigma f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ x : ℝ,
      |empiricalCdf f (sigma f) n x -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x| ≤
        C / (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨ε, hε_pos, C₁, hC₁_pos, hI⟩ := exists_cutoff_integral_charFunError_div_le hf hσ
  refine ⟨2 / Real.pi * C₁ + 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * ε), by positivity,
    fun {n} hn x ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let T : ℝ := ε * (n : ℝ) ^ (1 / 4 : ℝ)
  have hT_pos : 0 < T := by positivity
  have hfin := periodicFixPts_finite hf hn
  have hne : (periodicFixPts f n).Nonempty := periodicFixPts_nonempty hf
  have hprob : IsProbabilityMeasure (standardizedMeasure f (sigma f) n) :=
    isProbabilityMeasure_standardizedMeasure (sigma f) hfin hne
  have hint : IntegrableOn
      (fun t : ℝ ↦ ‖charFun (standardizedMeasure f (sigma f) n) t -
        Complex.exp (-(t ^ 2 / 2))‖ / t) (Set.Ioc 0 T) := by
    simpa only [charFunError_apply, empiricalCharFun_apply] using
      integrableOn_charFunError_div_Ioc hf hσ hn T
  have hsmooth := ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_zero_one_le
    (standardizedMeasure f (sigma f) n) hT_pos hint x
  rw [← empiricalCdf_eq_cdf (sigma f) hfin hne x] at hsmooth
  have hI' : (∫ t in Set.Ioc 0 T, ‖charFun (standardizedMeasure f (sigma f) n) t -
      Complex.exp (-(t ^ 2 / 2))‖ / t) ≤ C₁ / (n : ℝ) ^ (1 / 4 : ℝ) := by
    simpa only [charFunError_apply, empiricalCharFun_apply] using hI hn
  have hterm1 : 2 / Real.pi * (∫ t in Set.Ioc 0 T,
      ‖charFun (standardizedMeasure f (sigma f) n) t - Complex.exp (-(t ^ 2 / 2))‖ / t) ≤
      (2 / Real.pi * C₁) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hI' (by positivity : 0 ≤ 2 / Real.pi)
    exact hmul.trans_eq (by ring)
  have hterm2 : 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T) =
      (24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * ε)) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp only [T]
    ring
  linarith [hsmooth, hterm1, hterm2,
    show (2 / Real.pi * C₁) / (n : ℝ) ^ (1 / 4 : ℝ) +
        (24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * ε)) / (n : ℝ) ^ (1 / 4 : ℝ) =
      (2 / Real.pi * C₁ + 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * ε)) /
        (n : ℝ) ^ (1 / 4 : ℝ) by ring]

/-- Quantitative Berry--Esseen bound for left-open half-lines $(-\infty, x)$. -/
theorem abs_standardizedMeasure_Iio_sub_gaussianCdf_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (hσ : 0 < sigma f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ x : ℝ,
      |(standardizedMeasure f (sigma f) n).real (Set.Iio x) -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x| ≤
        C / (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hcdf⟩ := abs_empiricalCdf_sub_gaussianCdf_le hf hσ
  let M : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  refine ⟨C₀ + M, by positivity, fun {n} hn x ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let δ : ℝ := ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hfin : IsFiniteMeasure (standardizedMeasure f (sigma f) n) :=
    isFiniteMeasure_standardizedMeasure f (sigma f) n
  have hmono_lo : empiricalCdf f (sigma f) n (x - δ) ≤
      (standardizedMeasure f (sigma f) n).real (Set.Iio x) := by
    rw [empiricalCdf_apply]
    exact measureReal_mono fun y (hy : y ≤ x - δ) ↦ show y < x by linarith
  have hmono_hi : (standardizedMeasure f (sigma f) n).real (Set.Iio x) ≤
      empiricalCdf f (sigma f) n x := by
    rw [empiricalCdf_apply]
    exact measureReal_mono Set.Iio_subset_Iic_self
  have hcdf_hi := hcdf hn x
  have hcdf_lo := hcdf hn (x - δ)
  have hlip : |ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (x - δ) -
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x| ≤
      M / (n : ℝ) ^ (1 / 4 : ℝ) := by
    refine (abs_cdf_gaussianReal_zero_one_sub_le (x - δ) x).trans_eq ?_
    rw [show (x - δ) - x = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    dsimp only [M, δ]
    ring
  rw [abs_le]
  constructor
  · have h1 := neg_le_of_abs_le hcdf_lo
    have h2 := neg_le_of_abs_le hlip
    linarith [show (C₀ + M) / (n : ℝ) ^ (1 / 4 : ℝ) =
      C₀ / (n : ℝ) ^ (1 / 4 : ℝ) + M / (n : ℝ) ^ (1 / 4 : ℝ) by ring]
  · have h1 := (le_abs_self _).trans hcdf_hi
    have hM_nn : 0 ≤ M / (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    linarith [show (C₀ + M) / (n : ℝ) ^ (1 / 4 : ℝ) =
      C₀ / (n : ℝ) ^ (1 / 4 : ℝ) + M / (n : ℝ) ^ (1 / 4 : ℝ) by ring]

end BerryEsseenCDF

section MainTheoremStatements

private lemma abs_standardizedMeasure_interval_sub_gaussianReal_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) (hσ : 0 < sigma f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {a b : EReal}, a < b →
      |(standardizedMeasure f (sigma f) n).real {x : ℝ | a ≤ (x : EReal) ∧ (x : EReal) ≤ b} -
          (ProbabilityTheory.gaussianReal 0 1).real
            {x : ℝ | a ≤ (x : EReal) ∧ (x : EReal) ≤ b}| ≤
        C / (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hIic⟩ := abs_empiricalCdf_sub_gaussianCdf_le hf hσ
  obtain ⟨C₂, hC₂_pos, hIio⟩ := abs_standardizedMeasure_Iio_sub_gaussianCdf_le hf hσ
  refine ⟨C₁ + C₂, by positivity, fun {n} hn {a b} hab ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfin := periodicFixPts_finite hf hn
  have hne : (periodicFixPts f n).Nonempty := periodicFixPts_nonempty hf
  have hprob : IsProbabilityMeasure (standardizedMeasure f (sigma f) n) :=
    isProbabilityMeasure_standardizedMeasure (sigma f) hfin hne
  have hC1_le : C₁ / (n : ℝ) ^ (1 / 4 : ℝ) ≤ (C₁ + C₂) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have : 0 ≤ C₂ / (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    rw [add_div]; linarith
  have hC2_le : C₂ / (n : ℝ) ^ (1 / 4 : ℝ) ≤ (C₁ + C₂) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have : 0 ≤ C₁ / (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    rw [add_div]; linarith
  induction a with
  | top => exact absurd hab (not_lt_of_ge le_top)
  | bot =>
    induction b with
    | bot => exact absurd hab (not_lt_of_ge bot_le)
    | top =>
      have huniv : {x : ℝ | (⊥ : EReal) ≤ (x : EReal) ∧ (x : EReal) ≤ (⊤ : EReal)} = Set.univ := by
        ext x; simp
      rw [huniv, probReal_univ, probReal_univ, sub_self, abs_zero]
      positivity
    | coe b₀ =>
      have hiic : {x : ℝ | (⊥ : EReal) ≤ (x : EReal) ∧ (x : EReal) ≤ (b₀ : EReal)} =
          Set.Iic b₀ := by
        ext x; simp
      rw [hiic, ← empiricalCdf_apply, ← ProbabilityTheory.cdf_eq_real]
      exact (hIic hn b₀).trans hC1_le
  | coe a₀ =>
    induction b with
    | bot => exact absurd hab (not_lt_of_ge bot_le)
    | top =>
      have hici : {x : ℝ | (a₀ : EReal) ≤ (x : EReal) ∧ (x : EReal) ≤ (⊤ : EReal)} =
          Set.Ici a₀ := by
        ext x; simp
      rw [hici, ← Set.compl_Iio, measureReal_compl measurableSet_Iio,
        measureReal_compl measurableSet_Iio, probReal_univ, probReal_univ,
        gaussianReal_zero_one_real_Iio,
        show (1 - (standardizedMeasure f (sigma f) n).real (Set.Iio a₀)) -
            (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a₀) =
          -((standardizedMeasure f (sigma f) n).real (Set.Iio a₀) -
            ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a₀) by ring,
        abs_neg]
      exact (hIio hn a₀).trans hC2_le
    | coe b₀ =>
      have ha₀b₀ : a₀ < b₀ := EReal.coe_lt_coe_iff.mp hab
      have hicc : {x : ℝ | (a₀ : EReal) ≤ (x : EReal) ∧ (x : EReal) ≤ (b₀ : EReal)} =
          Set.Iic b₀ \ Set.Iio a₀ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio,
          EReal.coe_le_coe_iff, not_lt, and_comm]
      rw [hicc, measureReal_sdiff (Set.Iio_subset_Iic ha₀b₀.le) measurableSet_Iio,
        measureReal_sdiff (Set.Iio_subset_Iic ha₀b₀.le) measurableSet_Iio,
        ← empiricalCdf_apply, ← ProbabilityTheory.cdf_eq_real, gaussianReal_zero_one_real_Iio]
      have hsplit :
          (empiricalCdf f (sigma f) n b₀ - (standardizedMeasure f (sigma f) n).real (Set.Iio a₀)) -
            (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) b₀ -
              ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a₀) =
          (empiricalCdf f (sigma f) n b₀ -
              ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) b₀) -
            ((standardizedMeasure f (sigma f) n).real (Set.Iio a₀) -
              ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a₀) := by ring
      rw [hsplit]
      refine (abs_sub _ _).trans ?_
      have hb := hIic hn b₀
      have ha := hIio hn a₀
      linarith [show C₁ / (n : ℝ) ^ (1 / 4 : ℝ) + C₂ / (n : ℝ) ^ (1 / 4 : ℝ) =
        (C₁ + C₂) / (n : ℝ) ^ (1 / 4 : ℝ) by ring]

/-- Extended-real (`EReal`) Main Theorem with explicit asymptotic standard deviation `sigma f`. -/
theorem main_theorem_ereal {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    (hnc : ¬ IsSmoothlyConjugateCircleMap r f (circleMulMap (expandingDeg f))) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {a b : EReal}, a < b →
      |periodicProb f n
          {y : ℝ | a ≤ ((y - chiBar f) * Real.sqrt n / sigma f : EReal) ∧
            ((y - chiBar f) * Real.sqrt n / sigma f : EReal) ≤ b} -
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ x in {x : ℝ | a ≤ (x : EReal) ∧ (x : EReal) ≤ b}, Real.exp (-(x ^ 2 / 2))| ≤
        C / (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hf2 : IsExpandingCircleMap 2 f := hf.mono_regularity (by decide) hr
  have hσ : 0 < sigma f := sigma_pos hr hf hnc
  obtain ⟨C, hC_pos, hbd⟩ := abs_standardizedMeasure_interval_sub_gaussianReal_le hf2 hσ
  refine ⟨C, hC_pos, fun {n} hn {a b} hab ↦ ?_⟩
  let S : Set ℝ := {x : ℝ | a ≤ (x : EReal) ∧ (x : EReal) ≤ b}
  have hS : MeasurableSet S := measurableSet_Icc.preimage measurable_coe_real_ereal
  rw [show {y : ℝ | a ≤ ((y - chiBar f) * Real.sqrt n / sigma f : EReal) ∧
        ((y - chiBar f) * Real.sqrt n / sigma f : EReal) ≤ b} =
      {y : ℝ | (y - chiBar f) * Real.sqrt n / sigma f ∈ S} from rfl,
    periodicProb_scaled_mem_eq f (sigma f) n hS, ← gaussianReal_zero_one_real_eq_integral S]
  exact hbd hn hab

/-- Main Theorem (`theoremM`) with explicit asymptotic standard deviation `sigma f` over all
intervals $[a, b]$ with $a, b \in \mathbb{R} \cup \{+\infty\}$ (`WithTop ℝ`) and $a < b$. -/
theorem main_theorem_with_sigma {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    (hnc : ¬ IsSmoothlyConjugateCircleMap r f (circleMulMap (expandingDeg f))) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {a b : WithTop ℝ}, a < b →
      |periodicProb f n
          {y : ℝ | a ≤ ((y - chiBar f) * Real.sqrt n / sigma f : WithTop ℝ) ∧
            ((y - chiBar f) * Real.sqrt n / sigma f : WithTop ℝ) ≤ b} -
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ x in {x : ℝ | a ≤ (x : WithTop ℝ) ∧ (x : WithTop ℝ) ≤ b}, Real.exp (-(x ^ 2 / 2))| ≤
        C / (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC_pos, hbd⟩ := main_theorem_ereal hr hf hnc
  refine ⟨C, hC_pos, fun {n} hn {a b} hab ↦ ?_⟩
  have h1 : {y : ℝ | a ≤ ((y - chiBar f) * Real.sqrt n / sigma f : WithTop ℝ) ∧
        ((y - chiBar f) * Real.sqrt n / sigma f : WithTop ℝ) ≤ b} =
      {y : ℝ | withTopToEReal a ≤ ((y - chiBar f) * Real.sqrt n / sigma f : EReal) ∧
        ((y - chiBar f) * Real.sqrt n / sigma f : EReal) ≤ withTopToEReal b} := by
    ext y; exact mem_Icc_withTop_iff_withTopToEReal _
  have h2 : {x : ℝ | a ≤ (x : WithTop ℝ) ∧ (x : WithTop ℝ) ≤ b} =
      {x : ℝ | withTopToEReal a ≤ (x : EReal) ∧ (x : EReal) ≤ withTopToEReal b} := by
    ext x; exact mem_Icc_withTop_iff_withTopToEReal x
  rw [h1, h2]
  exact hbd hn (withTopToEReal_lt_iff.mpr hab)

/-- Main Theorem (`theoremM`, `Normal_distribution_final.tex`): for any $C^r$ ($r \ge 2$)
expanding circle map $f : \mathbb{T} \to \mathbb{T}$ not smoothly conjugate to the linear map
$x \mapsto K x \pmod 1$, there exist $\sigma > 0$ and $C > 0$ such that for all $n \ge 1$ and
$a, b \in \mathbb{R} \cup \{+\infty\}$ with $a < b$,
$$\left|\mathbb{P}\left(\frac{(\chi_n - \overline{\chi})\sqrt{n}}{\sigma} \in [a, b]\right) -
\frac{1}{\sqrt{2\pi}} \int_a^b \exp\left(-\frac{x^2}{2}\right)\,\mathrm{d}x\right| \le
\frac{C}{n^{1/4}}.$$ -/
theorem main_theorem {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    (hnc : ¬ IsSmoothlyConjugateCircleMap r f (circleMulMap (expandingDeg f))) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {a b : WithTop ℝ}, a < b →
      |periodicProb f n
          {y : ℝ | a ≤ ((y - chiBar f) * Real.sqrt n / σ : WithTop ℝ) ∧
            ((y - chiBar f) * Real.sqrt n / σ : WithTop ℝ) ≤ b} -
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ x in {x : ℝ | a ≤ (x : WithTop ℝ) ∧ (x : WithTop ℝ) ≤ b}, Real.exp (-(x ^ 2 / 2))| ≤
        C / (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC_pos, hbd⟩ := main_theorem_with_sigma hr hf hnc
  exact ⟨sigma f, sigma_pos hr hf hnc, C, hC_pos, hbd⟩

/-- Finite-endpoint interval-integral variant of `main_theorem` for real endpoints $a < b$. -/
theorem main_theorem_real {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    (hnc : ¬ IsSmoothlyConjugateCircleMap r f (circleMulMap (expandingDeg f))) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {a b : ℝ}, a < b →
      |periodicProb f n {y : ℝ | (y - chiBar f) * Real.sqrt n / σ ∈ Set.Icc a b} -
          (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in a..b, Real.exp (-(x ^ 2 / 2))| ≤
        C / (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨σ, hσ, C, hC_pos, hbd⟩ := main_theorem hr hf hnc
  refine ⟨σ, hσ, C, hC_pos, fun {n} hn {a b} hab ↦ ?_⟩
  have h1 : {y : ℝ | (y - chiBar f) * Real.sqrt n / σ ∈ Set.Icc a b} =
      {y : ℝ | (a : WithTop ℝ) ≤ ((y - chiBar f) * Real.sqrt n / σ : WithTop ℝ) ∧
        ((y - chiBar f) * Real.sqrt n / σ : WithTop ℝ) ≤ (b : WithTop ℝ)} := by
    ext y; simp
  have h2 : {x : ℝ | (a : WithTop ℝ) ≤ (x : WithTop ℝ) ∧ (x : WithTop ℝ) ≤ (b : WithTop ℝ)} =
      Set.Icc a b := by
    ext x; simp
  have hint := hbd hn (WithTop.coe_lt_coe.mpr hab)
  rw [← h1, h2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le] at hint
  exact hint

/-- Joint non-vacuity witness: `Dynamics.sinCosExpandingMap` satisfies all hypotheses of
`main_theorem` for every regularity $r \ge 2$ ($2 \le r \le \omega$). -/
theorem main_theorem_sinCosExpandingMap {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {a b : WithTop ℝ}, a < b →
      |periodicProb Dynamics.sinCosExpandingMap n
          {y : ℝ | a ≤ ((y - chiBar Dynamics.sinCosExpandingMap) * Real.sqrt n / σ : WithTop ℝ) ∧
            ((y - chiBar Dynamics.sinCosExpandingMap) * Real.sqrt n / σ : WithTop ℝ) ≤ b} -
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ x in {x : ℝ | a ≤ (x : WithTop ℝ) ∧ (x : WithTop ℝ) ≤ b}, Real.exp (-(x ^ 2 / 2))| ≤
        C / (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hr1 : (1 : ℕ∞ω) ≤ r := le_trans (by decide : (1 : ℕ∞ω) ≤ 2) hr
  have hf : IsExpandingCircleMap r Dynamics.sinCosExpandingMap :=
    isExpandingCircleMap_sinCosExpandingMap.mono_regularity hr1 le_top
  have hnc : ¬ IsSmoothlyConjugateCircleMap r Dynamics.sinCosExpandingMap
      (circleMulMap (expandingDeg Dynamics.sinCosExpandingMap)) := by
    rw [expandingDeg_sinCosExpandingMap]
    exact not_isSmoothlyConjugate_sinCosExpandingMap r hr1
  exact main_theorem hr hf hnc

end MainTheoremStatements

end Papers.arxiv_2511_15662

end
