module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Moments.SubGaussian

/-!
# Privacy Mechanisms and Gaussian / Chi-Squared Tail Bounds

This module formalizes the core probabilistic mechanisms and concentration facts from
Alina Ene, Huy Le Nguyen, Ta Duy Nguyen, and Adrian Vladu,
*Solving Linear Programs with Differential Privacy* (`arXiv:2507.10946`):

* **Laplace mechanism** (Section 2, Theorem [Dwork et al. 2006], `main.tex:338-343`):
  `laplaceMechanism_dp` and scalar `laplaceMechanism1D_dp`, plus the continuous
  **AboveThreshold** mechanism (`aboveThresholdMechanism_dp`).
* **Gaussian and chi-squared facts** (Section 3.3, Fact `fact`, `main.tex:646-652`):
  1D Gaussian tail (`gaussianReal_tail_le`), multivariate Gaussian inner-product law
  (`hasLaw_inner_gaussianNoise`), squared norm chi-squared law
  (`hasLaw_norm_sq_div_gaussianNoise`), and Laurent–Massart chi-squared upper tail
  (`chiSquared_laurent_massart_tail`, `gaussianNoise_norm_sq_tail`).
* **Gaussian mechanism** (Section 2, Theorem [Dwork et al. 2006], `main.tex:345-350`):
  `gaussianMechanism_dp` under the standard regime `0 < ε ≤ 1` (in fact `ε ≤ 2 * log 2`),
  together with `gaussianMechanism_counterexample_large_eps` demonstrating that the
  unrestricted statement without an upper bound on `ε` fails for large `ε`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal RealInnerProductSpace NNReal

public section

namespace Papers.arxiv_2507_10946

/-! ### Laplace Mechanism (Section 2, Theorem [Dwork et al. 2006]) -/

/-- Scalar Laplace mechanism adding `Lap(b)` noise to `f x`. -/
noncomputable def laplaceMechanism1D {D : Type*} (f : D → ℝ) (b : ℝ) (x : D) : Measure ℝ :=
  laplaceMeasure (f x) b

/-- Coordinatewise `d`-dimensional Laplace mechanism adding independent `Lap(b)` noise to each
coordinate of `f x : Fin d → ℝ`. -/
noncomputable def laplaceMechanism {D : Type*} {d : ℕ} (f : D → Fin d → ℝ) (b : ℝ) (x : D) :
    Measure (Fin d → ℝ) :=
  Measure.pi fun i ↦ laplaceMeasure (f x i) b

/-- `laplaceMechanism1D` is a probability measure whenever `0 < b`. -/
theorem isProbabilityMeasure_laplaceMechanism1D {D : Type*} (f : D → ℝ) {b : ℝ} (hb : 0 < b)
    (x : D) : IsProbabilityMeasure (laplaceMechanism1D f b x) :=
  isProbabilityMeasure_laplaceMeasure hb (f x)

/-- `laplaceMechanism` is a probability measure whenever `0 < b`. -/
theorem isProbabilityMeasure_laplaceMechanism {D : Type*} {d : ℕ} (f : D → Fin d → ℝ) {b : ℝ}
    (hb : 0 < b) (x : D) : IsProbabilityMeasure (laplaceMechanism f b x) := by
  have (i : Fin d) : IsProbabilityMeasure (laplaceMeasure (f x i) b) :=
    isProbabilityMeasure_laplaceMeasure hb (f x i)
  exact Measure.pi.instIsProbabilityMeasure _

/-- Pointwise density ratio bound for two Laplace distributions with the same scale `b > 0`. -/
theorem laplacePDF_le_exp_mul_laplacePDF {b : ℝ} (hb : 0 < b) (μ₁ μ₂ y : ℝ) :
    laplacePDF μ₁ b y ≤ ENNReal.ofReal (Real.exp (|μ₁ - μ₂| / b)) * laplacePDF μ₂ b y := by
  rw [laplacePDF_of_pos hb, laplacePDF_of_pos hb, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have htri : |y - μ₂| - |y - μ₁| ≤ |μ₁ - μ₂| := by
    have h1 : |y - μ₂| ≤ |y - μ₁| + |μ₁ - μ₂| := by
      have : y - μ₂ = (y - μ₁) + (μ₁ - μ₂) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  have hexp : Real.exp (-|y - μ₁| / b) ≤
      Real.exp (|μ₁ - μ₂| / b) * Real.exp (-|y - μ₂| / b) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [← add_div, div_le_div_iff_of_pos_right hb]
    linarith
  have h2b : 0 ≤ (2 * b)⁻¹ := by positivity
  calc (2 * b)⁻¹ * Real.exp (-|y - μ₁| / b)
      ≤ (2 * b)⁻¹ * (Real.exp (|μ₁ - μ₂| / b) * Real.exp (-|y - μ₂| / b)) :=
        mul_le_mul_of_nonneg_left hexp h2b
    _ = Real.exp (|μ₁ - μ₂| / b) * ((2 * b)⁻¹ * Real.exp (-|y - μ₂| / b)) := by ring

/-- **Laplace mechanism** (`main.tex:338-343`, Dwork et al. 2006): if `f : D → Fin d → ℝ` has
`ℓ₁`-sensitivity `k > 0` and `ε > 0`, adding independent `Lap(k / ε)` noise to each coordinate is
`ε`-DP. -/
theorem laplaceMechanism_dp {D : Type*} {d : ℕ} {Adj : D → D → Prop}
    {f : D → Fin d → ℝ} {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hsens : ∀ ⦃x y : D⦄, Adj x y → ∑ i : Fin d, |f x i - f y i| ≤ k) :
    MeasDifferentiallyPrivate Adj (laplaceMechanism f (k / ε)) ε 0 := by
  have hb : 0 < k / ε := div_pos hk hε
  rw [measDifferentiallyPrivate_iff]
  intro x y hxy S hS
  rw [ENNReal.ofReal_zero, add_zero]
  have hsf_x (i : Fin d) : SigmaFinite ((volume : Measure ℝ).withDensity
      (laplacePDF (f x i) (k / ε))) := by
    rw [← laplaceMeasure_eq_withDensity]
    have := isProbabilityMeasure_laplaceMeasure hb (f x i)
    infer_instance
  have hsf_y (i : Fin d) : SigmaFinite ((volume : Measure ℝ).withDensity
      (laplacePDF (f y i) (k / ε))) := by
    rw [← laplaceMeasure_eq_withDensity]
    have := isProbabilityMeasure_laplaceMeasure hb (f y i)
    infer_instance
  simp only [laplaceMechanism, laplaceMeasure_eq_withDensity]
  rw [TauCeti.pi_withDensity (fun _ ↦ volume) (fun i ↦ measurable_laplacePDF (f x i) (k / ε)),
      TauCeti.pi_withDensity (fun _ ↦ volume) (fun i ↦ measurable_laplacePDF (f y i) (k / ε))]
  rw [withDensity_apply _ hS, withDensity_apply _ hS, ← lintegral_const_mul]
  · refine setLIntegral_mono' hS fun z _ ↦ ?_
    have hprod : ∏ i : Fin d, laplacePDF (f x i) (k / ε) (z i) ≤
        (∏ i : Fin d, ENNReal.ofReal (Real.exp (|f x i - f y i| / (k / ε)))) *
          ∏ i : Fin d, laplacePDF (f y i) (k / ε) (z i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun i _ ↦
        laplacePDF_le_exp_mul_laplacePDF hb (f x i) (f y i) (z i)
    refine hprod.trans ?_
    gcongr
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [← Finset.sum_div]
    calc (∑ i : Fin d, |f x i - f y i|) / (k / ε)
        ≤ k / (k / ε) := div_le_div_of_nonneg_right (hsens hxy) hb.le
      _ = ε := by field_simp
  · exact Finset.measurable_prod _ fun i _ ↦
      (measurable_laplacePDF _ _).comp (measurable_pi_apply i)

/-- Scalar Laplace mechanism (`d = 1` specialization): adding `Lap(k / ε)` to a sensitivity-`k`
scalar function is `ε`-DP. -/
theorem laplaceMechanism1D_dp {D : Type*} {Adj : D → D → Prop}
    {f : D → ℝ} {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hsens : ∀ ⦃x y : D⦄, Adj x y → |f x - f y| ≤ k) :
    MeasDifferentiallyPrivate Adj (laplaceMechanism1D f (k / ε)) ε 0 := by
  have hb : 0 < k / ε := div_pos hk hε
  rw [measDifferentiallyPrivate_iff]
  intro x y hxy S hS
  rw [ENNReal.ofReal_zero, add_zero]
  simp only [laplaceMechanism1D, laplaceMeasure_eq_withDensity]
  rw [withDensity_apply _ hS, withDensity_apply _ hS,
      ← lintegral_const_mul _ (measurable_laplacePDF _ _)]
  refine setLIntegral_mono' hS fun z _ ↦ ?_
  refine (laplacePDF_le_exp_mul_laplacePDF hb (f x) (f y) z).trans ?_
  gcongr
  calc |f x - f y| / (k / ε) ≤ k / (k / ε) := div_le_div_of_nonneg_right (hsens hxy) hb.le
    _ = ε := by field_simp

/-- Upper tail of `Lap(0, b)` for `t ≥ 0`: `Pr[X > t] = (1/2) exp (-t / b)`. -/
theorem laplaceMeasure_zero_Ioi {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (laplaceMeasure 0 b).real (Set.Ioi t) = Real.exp (-t / b) / 2 := by
  simpa [sub_zero] using measureReal_Ioi_laplaceMeasure hb (μ := 0) ht

/-- Lower tail of `Lap(0, b)` for `t ≥ 0`: `Pr[X ≤ -t] = (1/2) exp (-t / b)`. -/
theorem laplaceMeasure_zero_Iic_neg {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (laplaceMeasure 0 b).real (Set.Iic (-t)) = Real.exp (-t / b) / 2 := by
  have h := measureReal_Iic_laplaceMeasure_of_le hb (μ := 0) (x := -t) (by linarith)
  simpa [sub_zero] using h

/-- Shifted Laplace law: `laplaceMeasure μ b = (laplaceMeasure 0 b).map (μ + ·)`. -/
theorem laplaceMeasure_eq_map_add {b : ℝ} (hb : 0 < b) (μ : ℝ) :
    laplaceMeasure μ b = (laplaceMeasure 0 b).map (μ + ·) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_add μ) hs,
      laplaceMeasure_eq_withDensity, laplaceMeasure_eq_withDensity,
      withDensity_apply _ hs, withDensity_apply _ ((measurable_const_add μ) hs)]
  have hcomp : ∫⁻ x in (μ + ·) ⁻¹' s, laplacePDF 0 b x ∂volume =
      ∫⁻ y in s, laplacePDF 0 b (y - μ) ∂volume := by
    have hpre : (μ + ·) ⁻¹' s = (fun y ↦ y - μ) '' s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx; exact ⟨μ + x, hx, by ring⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [← lintegral_indicator ((measurable_const_add μ) hs),
        ← lintegral_indicator hs,
        ← lintegral_add_left_eq_self (fun y ↦ s.indicator (fun z ↦ laplacePDF 0 b (z - μ)) y) μ]
    congr 1; ext x
    by_cases hx : μ + x ∈ s <;> simp [Set.indicator, hx]
  rw [hcomp]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  simp [laplacePDF_of_pos hb, sub_zero]

/-! ### Continuous AboveThreshold Mechanism -/

/-- Return the first index `i : Fin m` where `T + ρ ≤ q i x + ν i`, or `none` if none exceeds
the noisy threshold. -/
noncomputable def aboveThresholdIndex {D : Type*} {m : ℕ} (q : Fin m → D → ℝ) (T : ℝ)
    (x : D) (ω : ℝ × (Fin m → ℝ)) : Option (Fin m) := by
  classical
  exact (List.finRange m).find? fun i ↦ decide (T + ω.1 ≤ q i x + ω.2 i)

/-- Measurability of `aboveThresholdIndex` in the noise `(ρ, ν)`. -/
theorem measurable_aboveThresholdIndex {D : Type*} {m : ℕ} (q : Fin m → D → ℝ) (T : ℝ) (x : D) :
    Measurable (aboveThresholdIndex q T x) := by
  classical
  have hlist : ∀ l : List (Fin m),
      Measurable (fun ω : ℝ × (Fin m → ℝ) ↦
        l.find? fun i ↦ decide (T + ω.1 ≤ q i x + ω.2 i)) := by
    intro l
    induction l with
    | nil => exact measurable_const
    | cons i tl ih =>
      have hset : MeasurableSet {ω : ℝ × (Fin m → ℝ) | T + ω.1 ≤ q i x + ω.2 i} :=
        measurableSet_le (measurable_const.add measurable_fst)
          (measurable_const.add ((measurable_pi_apply i).comp measurable_snd))
      have hcond : (fun ω : ℝ × (Fin m → ℝ) ↦
          (i :: tl).find? fun j ↦ decide (T + ω.1 ≤ q j x + ω.2 j)) =
          fun ω : ℝ × (Fin m → ℝ) ↦
            if T + ω.1 ≤ q i x + ω.2 i then some i
            else tl.find? fun j ↦ decide (T + ω.1 ≤ q j x + ω.2 j) := by
        funext ω
        simp only [List.find?_cons]
        cases hdec : decide (T + ω.1 ≤ q i x + ω.2 i)
        · have h : ¬ (T + ω.1 ≤ q i x + ω.2 i) := of_decide_eq_false hdec
          simp [h]
        · have h : T + ω.1 ≤ q i x + ω.2 i := of_decide_eq_true hdec
          simp [h]
      rw [hcond]
      exact Measurable.ite hset measurable_const ih
  exact hlist (List.finRange m)

/-- Characterization of `aboveThresholdIndex q T x ω = some i`. -/
theorem aboveThresholdIndex_eq_some_iff {D : Type*} {m : ℕ} (q : Fin m → D → ℝ) (T : ℝ)
    (x : D) (ω : ℝ × (Fin m → ℝ)) (i : Fin m) :
    aboveThresholdIndex q T x ω = some i ↔
      (T + ω.1 ≤ q i x + ω.2 i) ∧ ∀ j : Fin m, j < i → q j x + ω.2 j < T + ω.1 := by
  classical
  simp only [aboveThresholdIndex]
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hi, pre, suf, hsplit, hlt⟩
    refine ⟨of_decide_eq_true hi, fun j hj ↦ ?_⟩
    have hi_idx : pre.length = i.1 := by
      have hlen : pre.length < (List.finRange m).length := by
        rw [hsplit, List.length_append, List.length_cons]; omega
      have hget : (List.finRange m)[pre.length]'hlen = i := by
        simp [hsplit]
      have hfin := List.getElem_finRange hlen
      have : i = ⟨pre.length, by simpa using hlen⟩ := hget.symm.trans hfin
      exact (congrArg Fin.val this).symm
    have hmem : j ∈ pre := by
      have hj_pre : j.1 < pre.length := by rw [hi_idx]; exact hj
      have hj_len : j.1 < (List.finRange m).length := by simp
      have h1 : (List.finRange m)[j.1]'hj_len = j := by simp
      have h2 : (pre ++ i :: suf)[j.1]'(by rw [← hsplit]; exact hj_len) = pre[j.1]'hj_pre :=
        List.getElem_append_left hj_pre
      have h3 : pre[j.1]'hj_pre = j := by
        rw [← h2]
        simpa [hsplit] using h1
      rw [← h3]
      exact List.getElem_mem hj_pre
    have hnot := hlt j hmem
    have hfalse : decide (T + ω.1 ≤ q j x + ω.2 j) = false := by
      cases hdec : decide (T + ω.1 ≤ q j x + ω.2 j)
      · rfl
      · simp [hdec] at hnot
    exact not_le.mp (of_decide_eq_false hfalse)
  · rintro ⟨hi, hprev⟩
    have htake : List.finRange m =
        (List.finRange m).take i.1 ++ i :: (List.finRange m).drop (i.1 + 1) := by
      have hi' : i.1 < (List.finRange m).length := by simp
      have hget : (List.finRange m)[i.1]'hi' = i := by simp
      conv_lhs => rw [← List.take_append_drop i.1 (List.finRange m)]
      congr 1
      rw [List.drop_eq_getElem_cons hi', hget]
    refine ⟨decide_eq_true hi, (List.finRange m).take i.1, (List.finRange m).drop (i.1 + 1),
      htake, fun j hj ↦ ?_⟩
    have hj_lt : j < i := by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hj
      have hk_lt : k < i.1 := by
        rw [List.length_take, List.length_finRange] at hk
        omega
      have hk_m : k < m := lt_trans hk_lt i.2
      rw [List.getElem_take] at hget
      have : j = ⟨k, hk_m⟩ := by
        rw [← hget]
        exact List.getElem_finRange (by simpa using hk_m)
      rw [this]
      exact hk_lt
    have hlt := hprev j hj_lt
    simp [decide_eq_false (not_le.mpr hlt)]

/-- Characterization of `aboveThresholdIndex q T x ω = none`. -/
theorem aboveThresholdIndex_eq_none_iff {D : Type*} {m : ℕ} (q : Fin m → D → ℝ) (T : ℝ)
    (x : D) (ω : ℝ × (Fin m → ℝ)) :
    aboveThresholdIndex q T x ω = none ↔ ∀ i : Fin m, q i x + ω.2 i < T + ω.1 := by
  classical
  simp only [aboveThresholdIndex, List.find?_eq_none, List.mem_finRange, true_implies,
    decide_eq_true_eq, not_le]

/-- Noise measure for `aboveThresholdMechanism`: `Lap(0, 2/ε) × Lap(0, 4/ε)^m`. -/
noncomputable def aboveThresholdNoise (m : ℕ) (ε : ℝ) : Measure (ℝ × (Fin m → ℝ)) :=
  (laplaceMeasure 0 (2 / ε)).prod (Measure.pi fun _ : Fin m ↦ laplaceMeasure 0 (4 / ε))

/-- Characterization of `aboveThresholdNoise` as a product of Laplace measures. -/
theorem aboveThresholdNoise_eq_prod (m : ℕ) (ε : ℝ) :
    aboveThresholdNoise m ε =
      (laplaceMeasure 0 (2 / ε)).prod (Measure.pi fun _ : Fin m ↦ laplaceMeasure 0 (4 / ε)) := by
  rfl

/-- `aboveThresholdNoise` is a probability measure for `ε > 0`. -/
theorem isProbabilityMeasure_aboveThresholdNoise (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (aboveThresholdNoise m ε) := by
  have : IsProbabilityMeasure (laplaceMeasure 0 (2 / ε)) :=
    isProbabilityMeasure_laplaceMeasure (by positivity) 0
  have (_ : Fin m) : IsProbabilityMeasure (laplaceMeasure 0 (4 / ε)) :=
    isProbabilityMeasure_laplaceMeasure (by positivity) 0
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Continuous AboveThreshold mechanism returning the first index exceeding `T + Lap(2/ε)` using
fresh `Lap(4/ε)` noise per query. -/
noncomputable def aboveThresholdMechanism {D : Type*} {m : ℕ} (q : Fin m → D → ℝ) (T ε : ℝ)
    (x : D) : Measure (Option (Fin m)) :=
  (aboveThresholdNoise m ε).map (aboveThresholdIndex q T x)

/-- Characterization of `aboveThresholdMechanism` as a pushforward of `aboveThresholdNoise`. -/
theorem aboveThresholdMechanism_eq_map {D : Type*} {m : ℕ} (q : Fin m → D → ℝ) (T ε : ℝ)
    (x : D) :
    aboveThresholdMechanism q T ε x =
      (aboveThresholdNoise m ε).map (aboveThresholdIndex q T x) := by
  rfl

/-- **AboveThreshold privacy** (Dwork–Roth 2014, Theorem 3.23): for any stream of `m` sensitivity-1
queries, `aboveThresholdMechanism q T ε` is pure `ε`-DP. -/
theorem aboveThresholdMechanism_dp {D : Type*} {m : ℕ} {Adj : D → D → Prop}
    {q : Fin m → D → ℝ} (T : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hsens : ∀ (i : Fin m) ⦃x y : D⦄, Adj x y → |q i x - q i y| ≤ 1) :
    MeasDifferentiallyPrivate Adj (aboveThresholdMechanism q T ε) ε 0 := by
  have hb1 : 0 < 2 / ε := by positivity
  have hb2 : 0 < 4 / ε := by positivity
  have hprob1 : IsProbabilityMeasure (laplaceMeasure 0 (2 / ε)) :=
    isProbabilityMeasure_laplaceMeasure hb1 0
  have hprob2 : IsProbabilityMeasure (laplaceMeasure 0 (4 / ε)) :=
    isProbabilityMeasure_laplaceMeasure hb2 0
  have : ∀ _ : Fin m, IsProbabilityMeasure (laplaceMeasure 0 (4 / ε)) := fun _ ↦ hprob2
  have hsing : MeasurableSingletonClass (Option (Fin m)) := ⟨fun r ↦ by
    cases r with
    | none => exact Option.measurableSet_none
    | some i =>
      simpa [Set.image_singleton] using
        Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton i)⟩
  have hsingle : ∀ ⦃x y : D⦄, Adj x y → ∀ r : Option (Fin m),
      aboveThresholdMechanism q T ε x {r} ≤
        ENNReal.ofReal (Real.exp ε) * aboveThresholdMechanism q T ε y {r} := by
    intro x y hxy r
    rw [aboveThresholdMechanism, aboveThresholdMechanism,
        Measure.map_apply (measurable_aboveThresholdIndex q T x) (measurableSet_singleton r),
        Measure.map_apply (measurable_aboveThresholdIndex q T y) (measurableSet_singleton r)]
    cases r with
    | none =>
      set Ax : Set (ℝ × (Fin m → ℝ)) := aboveThresholdIndex q T x ⁻¹' {none}
      set Ay : Set (ℝ × (Fin m → ℝ)) := aboveThresholdIndex q T y ⁻¹' {none}
      have hAx : MeasurableSet Ax :=
        (measurable_aboveThresholdIndex q T x) (measurableSet_singleton none)
      have hAy : MeasurableSet Ay :=
        (measurable_aboveThresholdIndex q T y) (measurableSet_singleton none)
      rw [aboveThresholdNoise, Measure.prod_apply_symm hAx, Measure.prod_apply_symm hAy,
          ← lintegral_const_mul _ (measurable_measure_prodMk_right hAy)]
      refine lintegral_mono fun ν ↦ ?_
      set Sx : Set ℝ := (fun ρ ↦ (ρ, ν)) ⁻¹' Ax
      set Sy : Set ℝ := (fun ρ ↦ (ρ, ν)) ⁻¹' Ay
      have hSx : MeasurableSet Sx := measurable_prodMk_right hAx
      have hSy : MeasurableSet Sy := measurable_prodMk_right hAy
      have hsub : (fun ρ ↦ ρ + 1) '' Sx ⊆ Sy := by
        rintro _ ⟨ρ, hρ, rfl⟩
        change aboveThresholdIndex q T y (ρ + 1, ν) = none
        rw [aboveThresholdIndex_eq_none_iff]
        have hρ' : ∀ i : Fin m, q i x + ν i < T + ρ :=
          (aboveThresholdIndex_eq_none_iff q T x (ρ, ν)).mp hρ
        intro i
        have hi := hρ' i
        have hdiff := abs_le.mp (hsens i hxy)
        linarith
      rw [laplaceMeasure_eq_withDensity, withDensity_apply _ hSx, withDensity_apply _ hSy]
      have hshift : ∫⁻ ρ in Sx, laplacePDF 0 (2 / ε) ρ ∂volume =
          ∫⁻ ρ' in (fun ρ ↦ ρ + 1) '' Sx, laplacePDF 0 (2 / ε) (ρ' - 1) ∂volume := by
        have him : MeasurableSet ((fun ρ : ℝ ↦ ρ + 1) '' Sx) :=
          (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding.measurableSet_image.mpr hSx
        rw [← lintegral_indicator hSx, ← lintegral_indicator him,
            ← lintegral_add_right_eq_self
              (fun ρ' ↦ ((fun ρ : ℝ ↦ ρ + 1) '' Sx).indicator
                (fun z ↦ laplacePDF 0 (2 / ε) (z - 1)) ρ') 1]
        congr 1; ext ρ
        by_cases hρ : ρ ∈ Sx
        · simp [Set.indicator, hρ]
        · simp [Set.indicator, hρ]
      rw [hshift, ← lintegral_const_mul _ (measurable_laplacePDF _ _)]
      refine (lintegral_mono_set hsub).trans (setLIntegral_mono' hSy fun ρ' _ ↦ ?_)
      have hpdf : laplacePDF 0 (2 / ε) (ρ' - 1) = laplacePDF 1 (2 / ε) ρ' := by
        simp [laplacePDF_of_pos hb1]
      rw [hpdf]
      refine (laplacePDF_le_exp_mul_laplacePDF hb1 1 0 ρ').trans ?_
      gcongr
      rw [sub_zero, abs_one, one_div_div]
      linarith
    | some i =>
      -- Factor out the `i`-th coordinate of `ν` and shift `(ρ, ν i) ↦ (ρ + 1, ν i + 2)`
      let e : (ℝ × (Fin m → ℝ)) ≃ᵐ ((ℝ × ℝ) × (∀ j : {j : Fin m // j ≠ i}, ℝ)) :=
        ((MeasurableEquiv.refl ℝ).prodCongr
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (· = i)))
        |>.trans (MeasurableEquiv.prodAssoc.symm.trans
          (((MeasurableEquiv.refl ℝ).prodCongr
            (MeasurableEquiv.piUnique (fun _ : {j : Fin m // j = i} ↦ ℝ))).prodCongr
            (MeasurableEquiv.refl _)))
      have hmp : MeasurePreserving e (aboveThresholdNoise m ε)
          (((laplaceMeasure 0 (2 / ε)).prod (laplaceMeasure 0 (4 / ε))).prod
            (Measure.pi fun _ : {j : Fin m // j ≠ i} ↦ laplaceMeasure 0 (4 / ε))) := by
        have hpi := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
          (fun _ : Fin m ↦ laplaceMeasure 0 (4 / ε)) (· = i)
        have h1 := (MeasurePreserving.id (laplaceMeasure 0 (2 / ε))).prod hpi
        have h2 := (MeasureTheory.measurePreserving_prodAssoc
          (μa := laplaceMeasure 0 (2 / ε))
          (μb := @Measure.pi {j : Fin m // j = i} (fun _ ↦ ℝ) (Subtype.fintype (· = i)) _
            (fun _ ↦ laplaceMeasure 0 (4 / ε)))
          (μc := @Measure.pi {j : Fin m // ¬ j = i} (fun _ ↦ ℝ) (Subtype.fintype _) _
            (fun _ ↦ laplaceMeasure 0 (4 / ε)))).symm.comp h1
        have huniq : MeasurePreserving
            (MeasurableEquiv.piUnique (fun _ : {j : Fin m // j = i} ↦ ℝ))
            (@Measure.pi {j : Fin m // j = i} (fun _ ↦ ℝ) (Subtype.fintype (· = i)) _
              (fun _ ↦ laplaceMeasure 0 (4 / ε)))
            (laplaceMeasure 0 (4 / ε)) := by
          have : Measure.pi (α := fun _ : {j : Fin m // j = i} ↦ ℝ)
              (fun _ ↦ laplaceMeasure 0 (4 / ε)) =
              @Measure.pi {j : Fin m // j = i} (fun _ ↦ ℝ) (Subtype.fintype (· = i)) _
                (fun _ ↦ laplaceMeasure 0 (4 / ε)) := by
            congr 1; exact Subsingleton.elim _ _
          rw [← this]
          exact MeasureTheory.measurePreserving_eval
            (fun _ : {j : Fin m // j = i} ↦ laplaceMeasure 0 (4 / ε)) ⟨i, rfl⟩
        have h3 := (((MeasurePreserving.id (laplaceMeasure 0 (2 / ε))).prod huniq).prod
          (MeasurePreserving.id _)).comp h2
        have hpi_eq : (Measure.pi fun _ : {j : Fin m // j ≠ i} ↦ laplaceMeasure 0 (4 / ε)) =
            @Measure.pi {j : Fin m // ¬ j = i} (fun _ ↦ ℝ) (Subtype.fintype _) _
              (fun _ ↦ laplaceMeasure 0 (4 / ε)) := by
          congr 1
        rw [hpi_eq]
        exact h3
      set Ax : Set (ℝ × (Fin m → ℝ)) := aboveThresholdIndex q T x ⁻¹' {some i}
      set Ay : Set (ℝ × (Fin m → ℝ)) := aboveThresholdIndex q T y ⁻¹' {some i}
      have hAx : MeasurableSet Ax :=
        (measurable_aboveThresholdIndex q T x) (measurableSet_singleton (some i))
      have hAy : MeasurableSet Ay :=
        (measurable_aboveThresholdIndex q T y) (measurableSet_singleton (some i))
      have hmeas_x : aboveThresholdNoise m ε Ax =
          (((laplaceMeasure 0 (2 / ε)).prod (laplaceMeasure 0 (4 / ε))).prod
            (Measure.pi fun _ : {j : Fin m // j ≠ i} ↦ laplaceMeasure 0 (4 / ε)))
              (e.symm ⁻¹' Ax) := by
        rw [← hmp.measure_preimage (e.symm.measurable hAx).nullMeasurableSet]
        congr 1; ext ω; simp
      have hmeas_y : aboveThresholdNoise m ε Ay =
          (((laplaceMeasure 0 (2 / ε)).prod (laplaceMeasure 0 (4 / ε))).prod
            (Measure.pi fun _ : {j : Fin m // j ≠ i} ↦ laplaceMeasure 0 (4 / ε)))
              (e.symm ⁻¹' Ay) := by
        rw [← hmp.measure_preimage (e.symm.measurable hAy).nullMeasurableSet]
        congr 1; ext ω; simp
      rw [hmeas_x, hmeas_y,
          Measure.prod_apply_symm (e.symm.measurable hAx),
          Measure.prod_apply_symm (e.symm.measurable hAy),
          ← lintegral_const_mul _ (measurable_measure_prodMk_right (e.symm.measurable hAy))]
      refine lintegral_mono fun νrest ↦ ?_
      set Sx : Set (ℝ × ℝ) := (fun p ↦ (p, νrest)) ⁻¹' (e.symm ⁻¹' Ax)
      set Sy : Set (ℝ × ℝ) := (fun p ↦ (p, νrest)) ⁻¹' (e.symm ⁻¹' Ay)
      have hSx : MeasurableSet Sx := measurable_prodMk_right (e.symm.measurable hAx)
      have hSy : MeasurableSet Sy := measurable_prodMk_right (e.symm.measurable hAy)
      have hsub : (fun p : ℝ × ℝ ↦ (p.1 + 1, p.2 + 2)) '' Sx ⊆ Sy := by
        rintro _ ⟨⟨ρ, v⟩, hp, rfl⟩
        change aboveThresholdIndex q T y (e.symm ((ρ + 1, v + 2), νrest)) = some i
        have hp' : aboveThresholdIndex q T x (e.symm ((ρ, v), νrest)) = some i := hp
        rw [aboveThresholdIndex_eq_some_iff] at hp' ⊢
        have he_symm : ∀ a b, e.symm ((a, b), νrest) =
            (a, fun j : Fin m ↦ if hj : j = i then b else νrest ⟨j, hj⟩) := by
          intro a b
          apply e.injective
          rw [e.apply_symm_apply]
          apply Prod.ext
          · apply Prod.ext
            · rfl
            · change b = (if h : (default : {j : Fin m // j = i}).1 = i then b
                else νrest ⟨(default : {j : Fin m // j = i}).1, h⟩)
              simp [(default : {j : Fin m // j = i}).2]
          · funext ⟨j, hj⟩
            change νrest ⟨j, hj⟩ = if h : j = i then b else νrest ⟨j, h⟩
            simp [hj]
        rw [he_symm ρ v] at hp'
        rw [he_symm (ρ + 1) (v + 2)]
        simp only [↓reduceDIte] at hp' ⊢
        refine ⟨?_, fun j hj ↦ ?_⟩
        · have hi := abs_le.mp (hsens i hxy)
          linarith [hp'.1]
        · have hjne : j ≠ i := ne_of_lt hj
          have hprev := hp'.2 j hj
          simp only [hjne, ↓reduceDIte] at hprev ⊢
          have hj_diff := abs_le.mp (hsens j hxy)
          linarith
      have hmeas_p : Measurable (fun p : ℝ × ℝ ↦
          laplacePDF 0 (2 / ε) p.1 * laplacePDF 0 (4 / ε) p.2) :=
        ((measurable_laplacePDF _ _).comp measurable_fst).mul
          ((measurable_laplacePDF _ _).comp measurable_snd)
      have hprod_wd : (laplaceMeasure 0 (2 / ε)).prod (laplaceMeasure 0 (4 / ε)) =
          (volume.prod volume).withDensity
            (fun p : ℝ × ℝ ↦ laplacePDF 0 (2 / ε) p.1 * laplacePDF 0 (4 / ε) p.2) := by
        ext s hs
        rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
            lintegral_prod _ (hmeas_p.indicator hs).aemeasurable]
        rw [laplaceMeasure_eq_withDensity (μ := 0) (b := 2 / ε),
            lintegral_withDensity_eq_lintegral_mul _ (measurable_laplacePDF _ _)
              (measurable_measure_prodMk_left hs)]
        refine lintegral_congr fun a ↦ ?_
        dsimp only [Pi.mul_apply]
        rw [laplaceMeasure_eq_withDensity (μ := 0) (b := 4 / ε),
            withDensity_apply _ (measurable_prodMk_left hs),
            ← lintegral_const_mul _ (measurable_laplacePDF _ _),
            ← lintegral_indicator (measurable_prodMk_left hs)]
        refine lintegral_congr fun b ↦ ?_
        by_cases h : (a, b) ∈ s <;> simp [Set.indicator, h]
      rw [hprod_wd, withDensity_apply _ hSx, withDensity_apply _ hSy]
      let sh : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
        (MeasurableEquiv.addRight (1 : ℝ)).prodCongr (MeasurableEquiv.addRight (2 : ℝ))
      have hsh_mp : MeasurePreserving sh (volume.prod volume) (volume.prod volume) :=
        (measurePreserving_add_right volume (1 : ℝ)).prod
          (measurePreserving_add_right volume (2 : ℝ))
      have him : MeasurableSet (sh '' Sx) := sh.measurableEmbedding.measurableSet_image.mpr hSx
      have hshift : ∫⁻ p in Sx, laplacePDF 0 (2 / ε) p.1 * laplacePDF 0 (4 / ε) p.2
            ∂(volume.prod volume) =
          ∫⁻ q' in sh '' Sx,
            laplacePDF 0 (2 / ε) (q'.1 - 1) * laplacePDF 0 (4 / ε) (q'.2 - 2)
            ∂(volume.prod volume) := by
        rw [← lintegral_indicator hSx, ← lintegral_indicator him]
        conv_rhs => rw [← hsh_mp.lintegral_comp_emb sh.measurableEmbedding]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : p ∈ Sx
        · have hmem : sh p ∈ sh '' Sx := ⟨p, hp, rfl⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hmem]
          change laplacePDF 0 (2 / ε) p.1 * laplacePDF 0 (4 / ε) p.2 =
            laplacePDF 0 (2 / ε) (p.1 + 1 - 1) * laplacePDF 0 (4 / ε) (p.2 + 2 - 2)
          simp
        · have hmem : sh p ∉ sh '' Sx := by
            rintro ⟨p₀, hp₀, heq⟩; exact hp (sh.injective heq ▸ hp₀)
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hmem]
      have hsh_eq : sh '' Sx = (fun p : ℝ × ℝ ↦ (p.1 + 1, p.2 + 2)) '' Sx := rfl
      rw [hshift, hsh_eq, ← lintegral_const_mul _ hmeas_p]
      refine (lintegral_mono_set hsub).trans (setLIntegral_mono' hSy fun q' _ ↦ ?_)
      have h1 : laplacePDF 0 (2 / ε) (q'.1 - 1) = laplacePDF 1 (2 / ε) q'.1 := by
        simp [laplacePDF_of_pos hb1]
      have h2 : laplacePDF 0 (4 / ε) (q'.2 - 2) = laplacePDF 2 (4 / ε) q'.2 := by
        simp [laplacePDF_of_pos hb2]
      rw [h1, h2]
      have hb1' := laplacePDF_le_exp_mul_laplacePDF hb1 1 0 q'.1
      have hb2' := laplacePDF_le_exp_mul_laplacePDF hb2 2 0 q'.2
      calc laplacePDF 1 (2 / ε) q'.1 * laplacePDF 2 (4 / ε) q'.2
          ≤ (ENNReal.ofReal (Real.exp (|1 - 0| / (2 / ε))) * laplacePDF 0 (2 / ε) q'.1) *
            (ENNReal.ofReal (Real.exp (|2 - 0| / (4 / ε))) * laplacePDF 0 (4 / ε) q'.2) :=
            mul_le_mul' hb1' hb2'
        _ = (ENNReal.ofReal (Real.exp (|1 - 0| / (2 / ε))) *
              ENNReal.ofReal (Real.exp (|2 - 0| / (4 / ε)))) *
            (laplacePDF 0 (2 / ε) q'.1 * laplacePDF 0 (4 / ε) q'.2) := by ring
        _ = ENNReal.ofReal (Real.exp ε) *
            (laplacePDF 0 (2 / ε) q'.1 * laplacePDF 0 (4 / ε) q'.2) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 3
            norm_num
            field_simp
            ring
  rw [measDifferentiallyPrivate_iff]
  intro x y hxy S _
  rw [ENNReal.ofReal_zero, add_zero]
  classical
  have hS_eq : S = ⋃ r ∈ (Set.univ.toFinset.filter (· ∈ S)), ({r} : Set (Option (Fin m))) := by
    ext r; simp
  have hsum : ∀ z : D, aboveThresholdMechanism q T ε z S =
      ∑ r ∈ Set.univ.toFinset.filter (· ∈ S), aboveThresholdMechanism q T ε z {r} := by
    intro z
    conv_lhs => rw [hS_eq]
    rw [measure_biUnion_finset]
    · intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab
    · intro r _
      exact measurableSet_singleton r
  rw [hsum x, hsum y, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦ hsingle hxy r

/-! ### Gaussian & Chi-Squared Facts (Section 3.3, Fact `fact`, `main.tex:646-652`) -/

/-- Isotropic `d`-dimensional Gaussian noise `N(0, σ² I_d)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianNoise (d : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map (σ • ·)

/-- `gaussianNoise d σ` is a probability measure for all `σ : ℝ`. -/
instance instIsProbabilityMeasureGaussianNoise (d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianNoise d σ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const_smul σ).aemeasurable).mpr inferInstance

/-- Fact `fact` (Part 1, `main.tex:647`): if `X ~ N(0, σ²)` (`σ > 0`) and `a ≥ 0`, then
`Pr[X ≥ σ a] ≤ exp (-a² / 2)`. -/
theorem gaussianReal_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | σ * a ≤ X ω} ≤ Real.exp (-(a ^ 2) / 2) := by
  have hsubG : HasSubgaussianMGF X (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P := hX.hasSubgaussianMGF
  have htail := hsubG.measure_ge_le (mul_nonneg hσ.le ha)
  refine htail.trans_eq ?_
  congr 1
  have hσne : σ ≠ 0 := hσ.ne'
  change -(σ * a) ^ 2 / (2 * σ ^ 2) = -(a ^ 2) / 2
  field_simp

/-- Strict upper tail of `N(0, σ²)` valid for all `σ ≥ 0`: `Pr[X > σ a] ≤ exp (-a² / 2)`. -/
theorem gaussianReal_strict_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : HasLaw X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | σ * a < X ω} ≤ Real.exp (-(a ^ 2) / 2) := by
  rcases hσ.eq_or_lt with rfl | hσpos
  · have hdirac : P.map X = Measure.dirac 0 := by
      have h0v : NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) = 0 := by ext; simp
      rw [h0v, gaussianReal_zero_var] at hX
      exact hX.map_eq
    have h0 : P {ω | 0 < X ω} = 0 := by
      have h1 : P (X ⁻¹' Set.Ioi 0) = (P.map X) (Set.Ioi 0) :=
        (Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi).symm
      rw [show {ω | (0 : ℝ) < X ω} = X ⁻¹' Set.Ioi 0 from rfl, h1, hdirac,
          Measure.dirac_apply' _ measurableSet_Ioi]
      simp
    simp only [zero_mul, measureReal_def, h0, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · calc P.real {ω | σ * a < X ω}
        ≤ P.real {ω | σ * a ≤ X ω} := measureReal_mono (fun _ (h : σ * a < X _) ↦ h.le)
      _ ≤ Real.exp (-(a ^ 2) / 2) := gaussianReal_tail_le hσpos hX ha

/-- Two-sided tail of `N(0, σ²)` for `σ ≥ 0`: `Pr[|X| > σ a] ≤ 2 exp (-a² / 2)`. -/
theorem gaussianReal_abs_strict_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : HasLaw X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | σ * a < |X ω|} ≤ 2 * Real.exp (-(a ^ 2) / 2) := by
  have hneg : HasLaw (fun ω ↦ -X ω) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P := by
    have h := gaussianReal_mul_const hX (-1)
    have hsim : (fun ω ↦ X ω * (-1 : ℝ)) = (fun ω ↦ -X ω) := by ext ω; ring
    have hμ : (-1 : ℝ) * 0 = 0 := by ring
    have hv : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * NNReal.mk (σ ^ 2) (sq_nonneg σ) =
        NNReal.mk (σ ^ 2) (sq_nonneg σ) := by
      ext; change ((-1 : ℝ) ^ 2) * σ ^ 2 = σ ^ 2; ring
    rw [hsim, hμ, hv] at h
    exact h
  have hsub : {ω | σ * a < |X ω|} ⊆ {ω | σ * a < X ω} ∪ {ω | σ * a < -X ω} := by
    intro ω (hω : σ * a < |X ω|)
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  calc P.real {ω | σ * a < |X ω|}
      ≤ P.real ({ω | σ * a < X ω} ∪ {ω | σ * a < -X ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | σ * a < X ω} + P.real {ω | σ * a < -X ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-(a ^ 2) / 2) + Real.exp (-(a ^ 2) / 2) :=
        add_le_add (gaussianReal_strict_tail_le hσ hX ha)
          (gaussianReal_strict_tail_le hσ hneg ha)
    _ = 2 * Real.exp (-(a ^ 2) / 2) := by ring

/-- Fact `fact` (Part 2a, `main.tex:648-649`): for `X ~ N(0, σ² I_d)` and `u ∈ ℝᵈ`,
`⟪u, X⟫ ~ N(0, σ² ‖u‖²)`. -/
theorem map_inner_gaussianNoise {d : ℕ} (σ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    (gaussianNoise d σ).map (fun x ↦ ⟪u, x⟫) =
      gaussianReal 0 (NNReal.mk ((σ * ‖u‖) ^ 2) (sq_nonneg _)) := by
  have : IsProbabilityMeasure ((gaussianNoise d σ).map (fun x ↦ ⟪u, x⟫)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const.inner continuous_id).measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_apply_real, charFun_gaussianReal]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫) :=
    (continuous_const.inner continuous_id).measurable
  rw [integral_map hmeas.aemeasurable (by fun_prop)]
  rw [gaussianNoise, integral_map (measurable_const_smul σ).aemeasurable (by fun_prop)]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      Complex.exp ((t : ℂ) * (⟪u, σ • x⟫ : ℂ) * Complex.I) =
      Complex.exp (⟪(t * σ) • u, x⟫ * Complex.I) := by
    intro x
    congr 1
    rw [real_inner_smul_right, real_inner_smul_left]
    push_cast
    ring
  simp_rw [hinner]
  have hcf := charFun_stdGaussian (E := EuclideanSpace ℝ (Fin d)) ((t * σ) • u)
  rw [charFun_apply] at hcf
  have hcomm : (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (⟪(t * σ) • u, x⟫ * Complex.I)) =
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (⟪x, (t * σ) • u⟫ * Complex.I)) := by
    ext x; rw [real_inner_comm]
  rw [hcomm]
  convert hcf using 2
  · have hnorm : ‖(t * σ) • u‖ ^ 2 = (t * σ) ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    conv_rhs => rw [← Complex.ofReal_pow, hnorm]
    push_cast
    ring

/-- Law of `⟪u, X⟫` when `X` has law `gaussianNoise d σ`. -/
theorem hasLaw_inner_gaussianNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hX : HasLaw X (gaussianNoise d σ) P) (u : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω ↦ ⟪u, X ω⟫) (gaussianReal 0 (NNReal.mk ((σ * ‖u‖) ^ 2) (sq_nonneg _))) P := by
  have hm : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦ ⟪u, t⟫) :=
    (continuous_const.inner continuous_id).measurable
  refine ⟨hm.comp_aemeasurable hX.aemeasurable, ?_⟩
  change Measure.map ((fun t : EuclideanSpace ℝ (Fin d) ↦ ⟪u, t⟫) ∘ X) P = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hX.aemeasurable,
      hX.map_eq, map_inner_gaussianNoise]

/-- Fact `fact` (Part 2b, `main.tex:649-650`): for `X ~ N(0, σ² I_d)` with `σ ≠ 0`,
`‖X‖² / σ²` follows the chi-squared distribution with `d` degrees of freedom. -/
theorem map_norm_sq_div_gaussianNoise {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) :
    (gaussianNoise d σ).map (fun x ↦ ‖x‖ ^ 2 / σ ^ 2) = chiSquaredMeasure d := by
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2) :=
    (map_pi_eq_stdGaussian (ι := Fin d)).symm
  have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / σ ^ 2) :=
    (continuous_norm.pow 2 |>.div_const _).measurable
  rw [gaussianNoise, hstd,
      Measure.map_map hm1 (measurable_const_smul σ),
      Measure.map_map (hm1.comp (measurable_const_smul σ)) (PiLp.continuous_toLp 2 _).measurable]
  have hfn : (((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / σ ^ 2) ∘ (σ • ·)) ∘
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))) =
      fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i ^ 2 := by
    ext y
    simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hσ), EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hfn]
  have hchi := map_sum_sq_pi_gaussianReal (ι := Fin d) (1 : ℝ≥0)
  simpa [Fintype.card_fin] using hchi

/-- Law of `‖X‖² / σ²` when `X` has law `gaussianNoise d σ` (`σ ≠ 0`). -/
theorem hasLaw_norm_sq_div_gaussianNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : σ ≠ 0)
    (hX : HasLaw X (gaussianNoise d σ) P) :
    HasLaw (fun ω ↦ ‖X ω‖ ^ 2 / σ ^ 2) (chiSquaredMeasure d) P := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / σ ^ 2) :=
    (continuous_norm.pow 2 |>.div_const _).measurable
  refine ⟨hm.comp_aemeasurable hX.aemeasurable, ?_⟩
  change Measure.map ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / σ ^ 2) ∘ X) P = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hX.aemeasurable,
      hX.map_eq, map_norm_sq_div_gaussianNoise hσ]

/-- Elementary inequality for Laurent–Massart: for `0 ≤ t < 1/2`,
`-(1/2) * log (1 - 2 t) ≤ t + t² / (1 - 2 t)`. -/
private theorem neg_half_log_one_sub_two_mul_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 2⁻¹) :
    -(1 / 2 : ℝ) * Real.log (1 - 2 * t) ≤ t + t ^ 2 / (1 - 2 * t) := by
  let g : ℝ → ℝ := fun u ↦ u + u ^ 2 / (1 - 2 * u) + (1 / 2 : ℝ) * Real.log (1 - 2 * u)
  have hg0 : g 0 = 0 := by simp [g]
  suffices h : 0 ≤ g t by
    simp only [g] at h; linarith
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.add continuousOn_id ?_) ?_
      · exact ContinuousOn.div (continuousOn_pow 2)
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          fun u hu ↦ by linarith [hu.2]
      · exact continuousOn_const.mul
          (Real.continuousOn_log.comp
            (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
            fun u hu ↦ ne_of_gt (by linarith [hu.2]))
    · refine DifferentiableOn.add (DifferentiableOn.add differentiableOn_id ?_) ?_
      · exact DifferentiableOn.div (differentiableOn_pow 2)
          (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul differentiableOn_id))
          fun u hu ↦ by rw [interior_Icc] at hu; linarith [hu.2]
      · refine DifferentiableOn.const_mul ?_ _
        exact DifferentiableOn.log
          (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul differentiableOn_id))
          fun u hu ↦ ne_of_gt (by rw [interior_Icc] at hu; linarith [hu.2])
    · intro u hu
      rw [interior_Icc] at hu
      have hu2 : 0 < 1 - 2 * u := by linarith [hu.2]
      have hb : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-(2 * 1)) u :=
          ((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub (1 : ℝ)
        rwa [show -(2 * 1 : ℝ) = -2 by norm_num] at h1
      have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (1 - 2 * x))
          ((2 * u * (1 - 2 * u) - u ^ 2 * (-2)) / (1 - 2 * u) ^ 2) u := by
        have ha : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        exact ha.div hb hu2.ne'
      have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - 2 * x))
          ((1 / 2 : ℝ) * ((-2) / (1 - 2 * u))) u :=
        (hb.log hu2.ne').const_mul (1 / 2 : ℝ)
      have hdg : HasDerivAt g
          (1 + (2 * u * (1 - 2 * u) - u ^ 2 * (-2)) / (1 - 2 * u) ^ 2 +
            (1 / 2 : ℝ) * ((-2) / (1 - 2 * u))) u :=
        ((hasDerivAt_id u).add hd1).add hd2
      rw [hdg.deriv]
      have heq : 1 + (2 * u * (1 - 2 * u) - u ^ 2 * (-2)) / (1 - 2 * u) ^ 2 +
          (1 / 2 : ℝ) * ((-2) / (1 - 2 * u)) = 2 * u ^ 2 / (1 - 2 * u) ^ 2 := by
        field_simp
        ring
      rw [heq]
      positivity
  rw [← hg0]
  exact hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0

/-- Fact `fact` (Part 3, `main.tex:651`, Laurent–Massart 2000 Lemma 1): for `k : ℕ` and `a ≥ 0`,
`Pr[χ²_k ≥ k + 2 √(k a) + 2 a] ≤ exp (-a)`. -/
theorem chiSquared_laurent_massart_tail (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (chiSquaredMeasure k).real {x : ℝ | (k : ℝ) + 2 * Real.sqrt ((k : ℝ) * a) + 2 * a ≤ x} ≤
      Real.exp (-a) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hprob : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk0
  rcases ha.eq_or_lt with rfl | hapos
  · simp only [mul_zero, Real.sqrt_zero, add_zero, neg_zero, Real.exp_zero]
    exact measureReal_le_one
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [Nat.cast_zero, chiSquaredMeasure_zero]
    simp only [zero_mul, Real.sqrt_zero, mul_zero, zero_add, measureReal_def]
    have hset : Measure.dirac (0 : ℝ) (Set.Ici (2 * a)) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Ici]
      have hnot : (0 : ℝ) ∉ Set.Ici (2 * a) := by simp [Set.mem_Ici]; linarith
      simp [hnot]
    change (Measure.dirac (0 : ℝ) (Set.Ici (2 * a))).toReal ≤ Real.exp (-a)
    rw [hset, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  have hkpos' : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  set u : ℝ := Real.sqrt (a / k)
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos hapos hkpos')
  set t : ℝ := u / (1 + 2 * u)
  have ht0 : 0 < t := div_pos hu (by positivity)
  have ht : t < 2⁻¹ := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h1sub : 1 - 2 * t = 1 / (1 + 2 * u) := by
    dsimp only [t]
    have hden : 1 + 2 * u ≠ 0 := by positivity
    field_simp
    ring
  have ht_div : t / (1 - 2 * t) = u := by
    rw [h1sub]
    dsimp only [t]
    have hden : 1 + 2 * u ≠ 0 := by positivity
    field_simp
  set θ : ℝ := (k : ℝ) + 2 * Real.sqrt ((k : ℝ) * a) + 2 * a
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (chiSquaredMeasure k) := by
    have hmem : t ∈ integrableExpSet id (chiSquaredMeasure k) := by
      rw [integrableExpSet_id_chiSquaredMeasure hkpos']
      simpa [one_div] using ht
    exact hmem
  have hmarkov : (chiSquaredMeasure k).real {x : ℝ | θ ≤ x} ≤
      Real.exp (-t * θ) * mgf id (chiSquaredMeasure k) t := by
    have hsub : {x : ℝ | θ ≤ x} ⊆ {x : ℝ | Real.exp (t * θ) ≤ Real.exp (t * x)} := by
      intro x hx
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht0.le)
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := chiSquaredMeasure k)
      (f := fun x : ℝ ↦ Real.exp (t * x))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (t * θ))
    have h2 : Real.exp (t * θ) * (chiSquaredMeasure k).real {x : ℝ | θ ≤ x} ≤
        mgf id (chiSquaredMeasure k) t := by
      calc Real.exp (t * θ) * (chiSquaredMeasure k).real {x : ℝ | θ ≤ x}
          ≤ Real.exp (t * θ) * (chiSquaredMeasure k).real
              {x : ℝ | Real.exp (t * θ) ≤ Real.exp (t * x)} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
        _ ≤ ∫ x, Real.exp (t * x) ∂chiSquaredMeasure k := h1
        _ = mgf id (chiSquaredMeasure k) t := rfl
    have h3 : (chiSquaredMeasure k).real {x : ℝ | θ ≤ x} ≤
        (Real.exp (t * θ))⁻¹ * mgf id (chiSquaredMeasure k) t := by
      rw [inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
      exact h2
    rwa [← Real.exp_neg, ← neg_mul] at h3
  rw [mgf_id_chiSquaredMeasure hk0 ht] at hmarkov
  have hpow_eq : (1 - 2 * t) ^ (-((k : ℝ) / 2)) =
      Real.exp ((k : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 - 2 * t))) := by
    have hpos1 : 0 < 1 - 2 * t := by linarith
    rw [Real.rpow_def_of_pos hpos1]
    congr 1; ring
  have hlog := neg_half_log_one_sub_two_mul_le ht0.le ht
  have hexp_bound : Real.exp (-t * θ) * (1 - 2 * t) ^ (-((k : ℝ) / 2)) ≤ Real.exp (-a) := by
    rw [hpow_eq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hstep1 : -t * θ + (k : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 - 2 * t)) ≤
        -t * θ + (k : ℝ) * (t + t ^ 2 / (1 - 2 * t)) := by
      have := mul_le_mul_of_nonneg_left hlog hk0
      linarith
    refine hstep1.trans_eq ?_
    have hku : (k : ℝ) * u = Real.sqrt ((k : ℝ) * a) := by
      dsimp only [u]
      rw [Real.sqrt_div ha, Real.sqrt_mul hk0]
      have hsqk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hkpos').ne'
      have hksq : (k : ℝ) = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hk0).symm
      calc (k : ℝ) * (Real.sqrt a / Real.sqrt k)
          = (Real.sqrt k * Real.sqrt k) * (Real.sqrt a / Real.sqrt k) := by rw [← hksq]
        _ = Real.sqrt k * Real.sqrt a := by field_simp
    have hku2 : (k : ℝ) * u ^ 2 = a := by
      dsimp only [u]
      rw [Real.sq_sqrt (div_nonneg ha hk0)]
      field_simp
    have ht2 : t ^ 2 / (1 - 2 * t) = t * u := by
      rw [sq, mul_div_assoc, ht_div]
    rw [ht2]
    dsimp only [θ]
    have hlin : -t * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * a) + 2 * a) +
        (k : ℝ) * (t + t * u) = -t * (Real.sqrt ((k : ℝ) * a) + 2 * a) := by
      linear_combination t * hku
    rw [hlin]
    have hdenom : 1 + 2 * u ≠ 0 := by positivity
    dsimp only [t]
    rw [← hku]
    have hnum : u * ((k : ℝ) * u + 2 * a) = a * (1 + 2 * u) := by
      linear_combination hku2
    calc -(u / (1 + 2 * u)) * ((k : ℝ) * u + 2 * a)
        = -(u * ((k : ℝ) * u + 2 * a)) / (1 + 2 * u) := by ring
      _ = -(a * (1 + 2 * u)) / (1 + 2 * u) := by rw [hnum]
      _ = -a := by field_simp
  exact hmarkov.trans hexp_bound

/-- Fact `fact` (Part 3 for `X ~ N(0, σ² I_d)`): for `σ > 0` and `a ≥ 0`,
`Pr[‖X‖² ≥ σ² (d + 2 √(d a) + 2 a)] ≤ exp (-a)`. -/
theorem gaussianNoise_norm_sq_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hσ : 0 < σ) (hX : HasLaw X (gaussianNoise d σ) P) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | σ ^ 2 * ((d : ℝ) + 2 * Real.sqrt ((d : ℝ) * a) + 2 * a) ≤ ‖X ω‖ ^ 2} ≤
      Real.exp (-a) := by
  have hchi := hasLaw_norm_sq_div_gaussianNoise hσ.ne' hX
  have hset : {ω | σ ^ 2 * ((d : ℝ) + 2 * Real.sqrt ((d : ℝ) * a) + 2 * a) ≤ ‖X ω‖ ^ 2} =
      (fun ω ↦ ‖X ω‖ ^ 2 / σ ^ 2) ⁻¹'
        Set.Ici ((d : ℝ) + 2 * Real.sqrt ((d : ℝ) * a) + 2 * a) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
    rw [le_div_iff₀' (sq_pos_of_pos hσ)]
  rw [hset, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hchi.aemeasurable measurableSet_Ici,
      hchi.map_eq, ← measureReal_def]
  exact chiSquared_laurent_massart_tail d ha

/-! ### Gaussian Mechanism (Section 2, Theorem [Dwork et al. 2006]) -/

/-- `d`-dimensional Gaussian mechanism adding `N(0, σ² I_d)` noise to `f x`. -/
noncomputable def gaussianMechanism {D : Type*} {d : ℕ}
    (f : D → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (x : D) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (gaussianNoise d σ).map (f x + ·)

/-- Characterization of `gaussianMechanism` as a translated `gaussianNoise`. -/
theorem gaussianMechanism_eq_map {D : Type*} {d : ℕ}
    (f : D → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (x : D) :
    gaussianMechanism f σ x = (gaussianNoise d σ).map (f x + ·) := by
  rfl

/-- `gaussianMechanism` is a probability measure for all `σ : ℝ`. -/
instance instIsProbabilityMeasureGaussianMechanism {D : Type*} {d : ℕ}
    (f : D → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (x : D) :
    IsProbabilityMeasure (gaussianMechanism f σ x) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const_add (f x)).aemeasurable).mpr inferInstance

/-- Density of `gaussianMechanism f σ x` with respect to Lebesgue measure `volume` for `σ ≠ 0`. -/
theorem gaussianMechanism_eq_withDensity {D : Type*} {d : ℕ}
    (f : D → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (x : D) :
    gaussianMechanism f σ x = volume.withDensity fun z ↦
      ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖z - f x‖ ^ 2 / (2 * σ ^ 2))) := by
  have hnoise := map_smul_stdGaussian_eq_withDensity_norm (EuclideanSpace ℝ (Fin d)) hσ
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [hfin] at hnoise
  ext s hs
  rw [gaussianMechanism, Measure.map_apply (measurable_const_add (f x)) hs,
      gaussianNoise, hnoise,
      withDensity_apply _ ((measurable_const_add (f x)) hs),
      withDensity_apply _ hs]
  rw [← lintegral_indicator ((measurable_const_add (f x)) hs),
      ← lintegral_indicator hs,
      ← lintegral_add_left_eq_self
        (fun z ↦ s.indicator (fun w ↦ ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖w - f x‖ ^ 2 / (2 * σ ^ 2)))) z) (f x)]
  congr 1; ext w
  by_cases hw : f x + w ∈ s <;> simp [Set.indicator, hw]

/-- **Gaussian mechanism** (`main.tex:345-350`, Dwork et al. 2006): if `f` has `ℓ₂`-sensitivity
`k > 0`, `0 < ε ≤ 1` (in fact `ε ≤ 2 * log 2`), `0 < δ ≤ 1`, and
`σ ≥ (k / ε) * √(2 * log (2 / δ))`, then `gaussianMechanism f σ` is `(ε, δ)`-DP. -/
theorem gaussianMechanism_dp {D : Type*} {d : ℕ} {Adj : D → D → Prop}
    {f : D → EuclideanSpace ℝ (Fin d)} {k ε δ σ : ℝ}
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε ≤ 2 * Real.log 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hσ : (k / ε) * Real.sqrt (2 * Real.log (2 / δ)) ≤ σ)
    (hsens : ∀ ⦃x y : D⦄, Adj x y → ‖f x - f y‖ ≤ k) :
    MeasDifferentiallyPrivate Adj (gaussianMechanism f σ) ε δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (2 / δ) :=
    Real.log_le_log (by positivity) (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog_pos : 0 < Real.log (2 / δ) := lt_of_lt_of_le hlog2 hlog_ge
  have hσpos : 0 < σ := lt_of_lt_of_le
    (mul_pos (div_pos hk hε0) (Real.sqrt_pos.mpr (by linarith))) hσ
  rw [measDifferentiallyPrivate_iff]
  intro x y hxy S hS
  set v : EuclideanSpace ℝ (Fin d) := f x - f y
  by_cases hv : ‖v‖ = 0
  · have hxy_eq : f x = f y := sub_eq_zero.mp (norm_eq_zero.mp hv)
    rw [gaussianMechanism, gaussianMechanism, hxy_eq]
    calc (gaussianNoise d σ).map (f y + ·) S
        ≤ ENNReal.ofReal (Real.exp ε) * (gaussianNoise d σ).map (f y + ·) S :=
          le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε0.le))
      _ ≤ _ := le_self_add
  have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  have hvk : ‖v‖ ≤ k := hsens hxy
  -- Split S into good region G (likelihood ratio ≤ e^ε) and bad region B (likelihood ratio > e^ε)
  set G : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | ‖z - f y‖ ^ 2 - ‖z - f x‖ ^ 2 ≤ 2 * σ ^ 2 * ε}
  have hG : MeasurableSet G :=
    measurableSet_le
      (((continuous_id.sub continuous_const).norm.pow 2).sub
        ((continuous_id.sub continuous_const).norm.pow 2)).measurable
      measurable_const
  have hsplit : gaussianMechanism f σ x S ≤
      gaussianMechanism f σ x (S ∩ G) + gaussianMechanism f σ x Gᶜ := by
    calc gaussianMechanism f σ x S
        ≤ gaussianMechanism f σ x ((S ∩ G) ∪ Gᶜ) :=
          measure_mono fun z hz ↦ by
            by_cases hzg : z ∈ G
            · exact Or.inl ⟨hz, hzg⟩
            · exact Or.inr hzg
      _ ≤ gaussianMechanism f σ x (S ∩ G) + gaussianMechanism f σ x Gᶜ := measure_union_le _ _
  -- Bound the good part using the density ratio
  have hgood : gaussianMechanism f σ x (S ∩ G) ≤
      ENNReal.ofReal (Real.exp ε) * gaussianMechanism f σ y S := by
    rw [gaussianMechanism_eq_withDensity f hσpos.ne' x,
        gaussianMechanism_eq_withDensity f hσpos.ne' y,
        withDensity_apply _ (hS.inter hG), withDensity_apply _ hS,
        ← lintegral_const_mul _ (by fun_prop)]
    refine (setLIntegral_mono' (hS.inter hG) fun z hz ↦ ?_).trans
      (lintegral_mono_set Set.inter_subset_left)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcoeff : 0 ≤ (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) :=
      Real.rpow_nonneg (by positivity) _
    have hexp : Real.exp (-‖z - f x‖ ^ 2 / (2 * σ ^ 2)) ≤
        Real.exp ε * Real.exp (-‖z - f y‖ ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hzg : ‖z - f y‖ ^ 2 - ‖z - f x‖ ^ 2 ≤ 2 * σ ^ 2 * ε := hz.2
      have hden : 0 < 2 * σ ^ 2 := by positivity
      rw [div_le_iff₀ hden]
      have hmul : (ε + -‖z - f y‖ ^ 2 / (2 * σ ^ 2)) * (2 * σ ^ 2) =
          2 * σ ^ 2 * ε - ‖z - f y‖ ^ 2 := by field_simp; ring
      rw [hmul]
      linarith
    calc (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - f x‖ ^ 2 / (2 * σ ^ 2))
        ≤ (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
            (Real.exp ε * Real.exp (-‖z - f y‖ ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp hcoeff
      _ = Real.exp ε * ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖z - f y‖ ^ 2 / (2 * σ ^ 2))) := by ring
  -- Bound the bad part using Fact `fact` (1D Gaussian tail of `⟪v, w⟫`)
  have hbad : gaussianMechanism f σ x Gᶜ ≤ ENNReal.ofReal δ := by
    rw [gaussianMechanism, Measure.map_apply (measurable_const_add (f x)) hG.compl]
    have hpre : (f x + ·) ⁻¹' Gᶜ =
        {w : EuclideanSpace ℝ (Fin d) | (2 * σ ^ 2 * ε - ‖v‖ ^ 2) / 2 < ⟪v, w⟫} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_le]
      have hdiff : f x + w - f y = w + v := by dsimp only [v]; abel
      have hdiff2 : f x + w - f x = w := by abel
      rw [hdiff, hdiff2, norm_add_sq_real, real_inner_comm w v]
      constructor <;> intro h <;> linarith
    rw [hpre]
    set c : ℝ := σ * ε / ‖v‖
    have hc : Real.sqrt (2 * Real.log (2 / δ)) ≤ c := by
      dsimp only [c]
      rw [le_div_iff₀ hvpos]
      have h1 : Real.sqrt (2 * Real.log (2 / δ)) * ‖v‖ ≤
          Real.sqrt (2 * Real.log (2 / δ)) * k :=
        mul_le_mul_of_nonneg_left hvk (Real.sqrt_nonneg _)
      have h2 : k * Real.sqrt (2 * Real.log (2 / δ)) ≤ σ * ε := by
        rwa [div_mul_eq_mul_div, div_le_iff₀ hε0] at hσ
      linarith
    have hc_pos : 0 < c := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) hc
    have hc_sq : 2 * Real.log (2 / δ) ≤ c ^ 2 := by
      calc 2 * Real.log (2 / δ)
          = (Real.sqrt (2 * Real.log (2 / δ))) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ ≤ c ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
    set a : ℝ := c - ε / (2 * c)
    have ha : 0 ≤ a := by
      dsimp only [a]
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      have h1 : ε ≤ 2 * Real.log (2 / δ) := by linarith
      nlinarith
    have hthresh : (σ * ‖v‖) * a = (2 * σ ^ 2 * ε - ‖v‖ ^ 2) / 2 := by
      dsimp only [a, c]
      have hεne : ε ≠ 0 := hε0.ne'
      have hσne : σ ≠ 0 := hσpos.ne'
      have hvne : ‖v‖ ≠ 0 := hvpos.ne'
      field_simp
    have hlaw : HasLaw (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪v, w⟫)
        (gaussianReal 0 (NNReal.mk ((σ * ‖v‖) ^ 2) (sq_nonneg _))) (gaussianNoise d σ) :=
      hasLaw_inner_gaussianNoise ⟨aemeasurable_id, Measure.map_id⟩ v
    have htail := gaussianReal_strict_tail_le (mul_nonneg hσpos.le (norm_nonneg v)) hlaw ha
    rw [hthresh] at htail
    have hexp_le : Real.exp (-(a ^ 2) / 2) ≤ δ := by
      have ha2 : -(a ^ 2) / 2 ≤ -(c ^ 2 / 2) + ε / 2 := by
        dsimp only [a]
        have hsq : 0 ≤ (ε / (2 * c)) ^ 2 / 2 := by positivity
        have hident : -(c - ε / (2 * c)) ^ 2 / 2 =
            -(c ^ 2 / 2) + ε / 2 - (ε / (2 * c)) ^ 2 / 2 := by
          have hcne : c ≠ 0 := hc_pos.ne'
          field_simp
          ring
        linarith
      calc Real.exp (-(a ^ 2) / 2)
          ≤ Real.exp (-(c ^ 2 / 2) + ε / 2) := Real.exp_le_exp.mpr ha2
        _ = Real.exp (-(c ^ 2 / 2)) * Real.exp (ε / 2) := Real.exp_add _ _
        _ ≤ Real.exp (-Real.log (2 / δ)) * Real.exp (Real.log 2) := by
            gcongr
            · linarith
            · linarith
        _ = (δ / 2) * 2 := by
            rw [Real.exp_neg, Real.exp_log (by positivity), Real.exp_log two_pos, inv_div]
        _ = δ := by ring
    have hfin : gaussianNoise d σ
        {w | (2 * σ ^ 2 * ε - ‖v‖ ^ 2) / 2 < ⟪v, w⟫} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (htail.trans hexp_le)
  exact hsplit.trans (add_le_add hgood hbad)

/-- Counterexample showing that the Gaussian mechanism threshold
`σ = (k / ε) * √(2 * log (2 / δ))` (`main.tex:348`) fails to be `(ε, δ)`-DP without an upper bound
on `ε`: for `d = 1`, `k = 1`, `ε = 100`, and `δ = 1 / 2`, the mechanism violates `(ε, δ)`-DP on
`f false = 0`, `f true = e₁`. -/
theorem gaussianMechanism_counterexample_large_eps :
    ∃ (f : Bool → EuclideanSpace ℝ (Fin 1)),
      (∀ x y : Bool, ‖f x - f y‖ ≤ 1) ∧
      let ε : ℝ := 100
      let δ : ℝ := 1 / 2
      let σ : ℝ := (1 / ε) * Real.sqrt (2 * Real.log (2 / δ))
      ¬ MeasDifferentiallyPrivate (fun _ _ : Bool ↦ True) (gaussianMechanism f σ) ε δ := by
  let f : Bool → EuclideanSpace ℝ (Fin 1) :=
    fun b ↦ if b then EuclideanSpace.single 0 (1 : ℝ) else 0
  refine ⟨f, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> simp [f, EuclideanSpace.single, PiLp.norm_single]
  · dsimp only
    intro hdp
    set ε : ℝ := 100
    set δ : ℝ := 1 / 2
    set σ : ℝ := (1 / ε) * Real.sqrt (2 * Real.log (2 / δ))
    have hlog4_lt : Real.log 4 < 2 := by
      have h4 : (4 : ℝ) < Real.exp 2 := by
        have h1 : (2 : ℝ) < Real.exp 1 := by
          have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
          linarith
        have h2 : (4 : ℝ) = 2 * 2 := by norm_num
        rw [h2, show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
        nlinarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h2div : 2 / δ = 4 := by norm_num [δ]
    have hσpos : 0 < σ := by
      dsimp only [σ]
      rw [h2div]
      positivity
    have hσsq_lt : σ ^ 2 < 1 / 2500 := by
      dsimp only [σ, ε]
      rw [h2div, mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    set e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
    set S : Set (EuclideanSpace ℝ (Fin 1)) := {z | ⟪e0, z⟫ ≤ 1 / 2}
    have hS : MeasurableSet S :=
      measurableSet_le (continuous_const.inner continuous_id).measurable measurable_const
    have hinst := hdp.measure_le (x := false) (y := true) trivial hS
    -- Bound tail probability Pr[⟪e0, w⟫ ≥ 1/2] ≤ exp (-312)
    have ha_ge : (25 : ℝ) ≤ (1 / 2 : ℝ) / σ := by
      rw [le_div_iff₀ hσpos]
      have hsq : (25 * σ) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
      nlinarith [hσpos]
    have hlaw : HasLaw (fun w : EuclideanSpace ℝ (Fin 1) ↦ ⟪e0, w⟫)
        (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) (gaussianNoise 1 σ) := by
      simpa [he0, mul_one] using
        hasLaw_inner_gaussianNoise ⟨aemeasurable_id, Measure.map_id⟩ e0
    have htail_val : (gaussianNoise 1 σ).real {w | 1 / 2 ≤ ⟪e0, w⟫} ≤ Real.exp (-300) := by
      have ha : (0 : ℝ) ≤ (1 / 2 : ℝ) / σ := by positivity
      have h1 := gaussianReal_tail_le hσpos hlaw ha
      rw [mul_div_cancel₀ _ hσpos.ne'] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have htail_neg : (gaussianNoise 1 σ).real {w | ⟪e0, w⟫ ≤ -(1 / 2 : ℝ)} ≤ Real.exp (-300) := by
      have hneg_law : HasLaw (fun w : EuclideanSpace ℝ (Fin 1) ↦ -⟪e0, w⟫)
          (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) (gaussianNoise 1 σ) := by
        have h := gaussianReal_mul_const hlaw (-1)
        have hsim : (fun w ↦ ⟪e0, w⟫ * (-1 : ℝ)) = (fun w ↦ -⟪e0, w⟫) := by ext w; ring
        have hμ : (-1 : ℝ) * 0 = 0 := by ring
        have hv : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * NNReal.mk (σ ^ 2) (sq_nonneg σ) =
            NNReal.mk (σ ^ 2) (sq_nonneg σ) := by
          ext; change ((-1 : ℝ) ^ 2) * σ ^ 2 = σ ^ 2; ring
        rw [hsim, hμ, hv] at h
        exact h
      have ha : (0 : ℝ) ≤ (1 / 2 : ℝ) / σ := by positivity
      have h1 := gaussianReal_tail_le hσpos hneg_law ha
      rw [mul_div_cancel₀ _ hσpos.ne'] at h1
      have hset : {w : EuclideanSpace ℝ (Fin 1) | ⟪e0, w⟫ ≤ -(1 / 2 : ℝ)} =
          {w | (1 / 2 : ℝ) ≤ -⟪e0, w⟫} := by
        ext w; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rw [hset]
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hexp300 : Real.exp (-300) ≤ 1 / 100 := by
      have h1 : (100 : ℝ) ≤ Real.exp 300 := by
        have := Real.add_one_le_exp (300 : ℝ)
        linarith
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 300) (by norm_num)).mpr (by simpa using h1)
    have hexp200 : Real.exp 100 * Real.exp (-300) ≤ 1 / 100 := by
      rw [← Real.exp_add]
      have h1 : (100 : ℝ) ≤ Real.exp 200 := by
        have := Real.add_one_le_exp (200 : ℝ)
        linarith
      have heq : (100 : ℝ) + -300 = -200 := by norm_num
      rw [heq, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 200) (by norm_num)).mpr (by simpa using h1)
    -- Lower bound M false S ≥ 1 - 1/100
    have hMfalse : (99 / 100 : ℝ) ≤ (gaussianMechanism f σ false).real S := by
      rw [gaussianMechanism, measureReal_def,
          Measure.map_apply (measurable_const_add (f false)) hS, ← measureReal_def]
      have hpre : (f false + ·) ⁻¹' S = {w | ⟪e0, w⟫ ≤ 1 / 2} := by
        ext w; simp [f, S]
      rw [hpre]
      have hcompl : (gaussianNoise 1 σ).real {w | ⟪e0, w⟫ ≤ 1 / 2} =
          1 - (gaussianNoise 1 σ).real {w | 1 / 2 < ⟪e0, w⟫} := by
        have hc : {w : EuclideanSpace ℝ (Fin 1) | ⟪e0, w⟫ ≤ 1 / 2} =
            {w | 1 / 2 < ⟪e0, w⟫}ᶜ := by ext w; simp [Set.mem_ofPred_eq]
        have hms : MeasurableSet {w : EuclideanSpace ℝ (Fin 1) | 1 / 2 < ⟪e0, w⟫} :=
          measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
        rw [hc, probReal_compl_eq_one_sub hms]
      rw [hcompl]
      have hsub_tail : {w : EuclideanSpace ℝ (Fin 1) | 1 / 2 < ⟪e0, w⟫} ⊆
          {w | 1 / 2 ≤ ⟪e0, w⟫} := fun w (h : 1 / 2 < ⟪e0, w⟫) ↦ show 1 / 2 ≤ ⟪e0, w⟫ from h.le
      have hle : (gaussianNoise 1 σ).real {w | 1 / 2 < ⟪e0, w⟫} ≤ 1 / 100 :=
        (measureReal_mono hsub_tail).trans (htail_val.trans hexp300)
      linarith
    -- Upper bound M true S ≤ exp (-300)
    have hMtrue : (gaussianMechanism f σ true).real S ≤ Real.exp (-300) := by
      rw [gaussianMechanism, measureReal_def,
          Measure.map_apply (measurable_const_add (f true)) hS, ← measureReal_def]
      have hpre : (f true + ·) ⁻¹' S = {w | ⟪e0, w⟫ ≤ -(1 / 2 : ℝ)} := by
        ext w
        simp only [Set.mem_preimage, S, f, ↓reduceIte, Set.mem_ofPred_eq, inner_add_right]
        have h1 : ⟪e0, e0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he0, one_pow]
        change ⟪e0, e0⟫ + ⟪e0, w⟫ ≤ 1 / 2 ↔ ⟪e0, w⟫ ≤ -(1 / 2 : ℝ)
        rw [h1]
        constructor <;> intro h <;> linarith
      rw [hpre]
      exact htail_neg
    have hreal : (gaussianMechanism f σ false).real S ≤
        Real.exp ε * (gaussianMechanism f σ true).real S + δ := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
          ENNReal.ofReal_ne_top⟩) hinst
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          ENNReal.ofReal_ne_top,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
          ENNReal.toReal_ofReal (by norm_num [δ])] at h1
      exact h1
    have hupper : Real.exp ε * (gaussianMechanism f σ true).real S + δ ≤ 1 / 100 + 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hMtrue (Real.exp_pos ε).le
      linarith [hmul, hexp200]
    have hbot : (99 / 100 : ℝ) ≤ 1 / 100 + 1 / 2 := hMfalse.trans (hreal.trans hupper)
    norm_num at hbot

end Papers.arxiv_2507_10946
