module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2503_16039.MeanFieldDynamics
public import Papers.arxiv_2503_16039.MeanFieldSetup

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2503_16039.MeyerMarket
import TauCeti.Probability.Distributions.Tilted

/-!
# Two-Type Log-Normal Benchmark Model and Certainty Equivalent

Sections 4.1–4.2 (`\label{sec:numerics1}`–`\label{sec:numerics2}`) of arXiv:2503.16039v4
(Bank & Sedrakjan):

* Mark spaces `E^{\mathtt{c}} = \mathbb{R}` and `E^{\mathtt{i}} = \mathbb{R} \times [0, 1]`,
  jump intensity measure `twoTypeNu`, log-normal jump map `twoTypeEta`, perturbed jump mark
  `twoTypePerturbedSignal`, and categorical seven-valued signal map `twoTypeZeta` (encoding
  `±∞` by `±2` inside the finite real signal range `{-2, -1, -0.5, 0, 0.5, 1, 2}`).
* Repaired signal-partition intervals `twoTypeI` (`I(-1) = [-1, -0.5)`, fixing the `[-1, 0.5)`
  typo at `main.tex:1205`) and conditional intervals `twoTypeCondI` / `twoTypeCondOpenI`.
* Verification of `IsMeasurableTypeParam`, `IsAdmissibleMFTypeDist` (`Assumption T`),
  `Φ^t(z) = [0, 1]`, signal frequencies `\mu^t`, and conditional mark kernel `K^t`.
* Explicit CDF formulas for `\eqref{eq:compute_mean}`, nonzero-signal target integrals, and the
  Section 4.2 certainty equivalent identity.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2503_16039
open scoped Papers.arxiv_2503_16039

/-! ### 1. Mark Space, Jump Intensity Measure, Type Distribution, and Log-Normal Jumps -/

/-- Common jump-mark distribution `\nu^{\mathtt{c}} = N_{0,1}` on `E^{\mathtt{c}} = \mathbb{R}`
(`main.tex` L1158–1161). -/
def twoTypeNuC : Measure ℝ := gaussianReal 0 1
theorem twoTypeNuC_def : twoTypeNuC = gaussianReal 0 1 := by rfl
scoped instance instIsProbabilityMeasureTwoTypeNuC : IsProbabilityMeasure twoTypeNuC :=
  ⟨by rw [twoTypeNuC_def, measure_univ]⟩

/-- Idiosyncratic jump-mark distribution
`\nu^{\mathtt{i}} = N_{0,1} \otimes \mathcal{U}_{[0,1]}` on
`E^{\mathtt{i}} = \mathbb{R} \times [0,1]` (`main.tex` L1158–1161). -/
def twoTypeNuI : Measure (ℝ × unitInterval) := (gaussianReal 0 1).prod volume
theorem twoTypeNuI_def : twoTypeNuI = (gaussianReal 0 1).prod volume := by rfl
scoped instance instIsProbabilityMeasureTwoTypeNuI : IsProbabilityMeasure twoTypeNuI :=
  ⟨by rw [twoTypeNuI_def, measure_univ]⟩

/-- Total jump intensity measure `\nu = \lambda (\nu^{\mathtt{c}} \otimes \nu^{\mathtt{i}})` on
`E = \mathbb{R} \times (\mathbb{R} \times [0,1])` (`main.tex` L1158–1161). -/
def twoTypeNu (lam : ℝ≥0) : Measure (ℝ × (ℝ × unitInterval)) :=
  (lam : ℝ≥0∞) • twoTypeNuC.prod twoTypeNuI
theorem twoTypeNu_def (lam : ℝ≥0) :
    twoTypeNu lam = (lam : ℝ≥0∞) • twoTypeNuC.prod twoTypeNuI := by rfl
scoped instance instIsFiniteMeasureTwoTypeNu (lam : ℝ≥0) : IsFiniteMeasure (twoTypeNu lam) := ⟨by
  rw [twoTypeNu_def, smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.coe_lt_top⟩

/-- Population type distribution `\mathbb{T} = p^{\mathtt{A}} \delta_{\mathtt{A}} +
(1 - p^{\mathtt{A}}) \delta_{\mathtt{B}}` on `Bool` (`main.tex` L1158). -/
def twoTypeDist (pA : ℝ) : Measure Bool :=
  ENNReal.ofReal pA • Measure.dirac false + ENNReal.ofReal (1 - pA) • Measure.dirac true
theorem twoTypeDist_def (pA : ℝ) :
    twoTypeDist pA = ENNReal.ofReal pA • Measure.dirac false +
      ENNReal.ofReal (1 - pA) • Measure.dirac true := by rfl
theorem isProbabilityMeasure_twoTypeDist {pA : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (twoTypeDist pA) := ⟨by
  rw [twoTypeDist_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_univ,
    measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add hpA.1 (sub_nonneg.mpr hpA.2)]; simp⟩
theorem hasFiniteMeasureSupport_twoTypeDist (pA : ℝ) :
    HasFiniteMeasureSupport (twoTypeDist pA) :=
  hasFiniteMeasureSupport_iff.mpr
    ⟨Finset.univ, by rw [Finset.coe_univ, Set.compl_univ, measure_empty]⟩

/-- Common log-normal stock price jump `\eta(e) = \exp(\hat{\sigma} e^{\mathtt{c}} + \hat{\kappa}
- \frac{1}{2} \hat{\sigma}^2) - 1` (`main.tex` L1164). -/
def twoTypeEta (kappaHat sigmaHat : ℝ) (e : ℝ × (ℝ × unitInterval)) : ℝ :=
  Real.exp (sigmaHat * e.1 + kappaHat - (1 / 2 : ℝ) * sigmaHat ^ 2) - 1
theorem twoTypeEta_def (kappaHat sigmaHat : ℝ) (e : ℝ × (ℝ × unitInterval)) :
    twoTypeEta kappaHat sigmaHat e =
      Real.exp (sigmaHat * e.1 + kappaHat - (1 / 2 : ℝ) * sigmaHat ^ 2) - 1 := by rfl
@[simp] theorem twoTypeEta_apply (kappaHat sigmaHat : ℝ) (e : ℝ × (ℝ × unitInterval)) :
    twoTypeEta kappaHat sigmaHat e =
      Real.exp (sigmaHat * e.1 + kappaHat - (1 / 2 : ℝ) * sigmaHat ^ 2) - 1 := by rfl
theorem twoTypeEta_const_snd (kappaHat sigmaHat ec : ℝ) (ei ei' : ℝ × unitInterval) :
    twoTypeEta kappaHat sigmaHat (ec, ei) = twoTypeEta kappaHat sigmaHat (ec, ei') := by simp
@[fun_prop] theorem measurable_twoTypeEta (kappaHat sigmaHat : ℝ) :
    Measurable (twoTypeEta kappaHat sigmaHat) :=
  (((measurable_const.mul measurable_fst).add measurable_const).sub
    measurable_const).exp.sub measurable_const
theorem twoTypeEta_gt_neg_one (kappaHat sigmaHat : ℝ) (e : ℝ × (ℝ × unitInterval)) :
    -1 < twoTypeEta kappaHat sigmaHat e := by
  rw [twoTypeEta_apply]
  linarith [Real.exp_pos (sigmaHat * e.1 + kappaHat - (1 / 2 : ℝ) * sigmaHat ^ 2)]
theorem twoType_nonnegJumpCond (lam : ℝ≥0) (kappaHat sigmaHat : ℝ) :
    NonnegJumpCond (twoTypeNu lam) (twoTypeEta kappaHat sigmaHat) :=
  (nonnegJumpCond_iff _ _).mpr <| measure_mono_null
    (fun e he ↦ absurd he (twoTypeEta_gt_neg_one _ _ e).not_gt) measure_empty
private lemma twoTypeEta_rpow_eq (kappaHat sigmaHat p : ℝ) :
    (fun e : ℝ × (ℝ × unitInterval) ↦ (1 + twoTypeEta kappaHat sigmaHat e) ^ p) = fun e ↦
      Real.exp (p * (kappaHat - (1 / 2 : ℝ) * sigmaHat ^ 2)) *
        Real.exp ((p * sigmaHat) * e.1) := by
  ext e; rw [twoTypeEta_apply, add_sub_cancel, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
theorem twoType_integrable_one_add_eta_rpow (lam : ℝ≥0) (kappaHat sigmaHat p : ℝ) :
    Integrable (fun e ↦ (1 + twoTypeEta kappaHat sigmaHat e) ^ p) (twoTypeNu lam) := by
  rw [twoTypeEta_rpow_eq, twoTypeNu_def, twoTypeNuC_def]
  exact (((integrable_exp_mul_gaussianReal (p * sigmaHat)).const_mul _).comp_fst
    twoTypeNuI).smul_measure ENNReal.coe_ne_top
theorem twoType_integral_one_add_eta_rpow (lam : ℝ≥0) (kappaHat sigmaHat p : ℝ) :
    ∫ e, (1 + twoTypeEta kappaHat sigmaHat e) ^ p ∂(twoTypeNu lam) =
      (lam : ℝ) * Real.exp (p * (kappaHat - (1 / 2 : ℝ) * sigmaHat ^ 2) +
        (p * sigmaHat) ^ 2 / 2) := by
  rw [twoTypeEta_rpow_eq, twoTypeNu_def, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
    integral_fun_fst (fun ec ↦ Real.exp (p * (kappaHat - (1 / 2 : ℝ) * sigmaHat ^ 2)) *
      Real.exp ((p * sigmaHat) * ec)), Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_smul, integral_const_mul, twoTypeNuC_def, ← setIntegral_univ,
    setIntegral_exp_mul_gaussianReal 0 1 (p * sigmaHat) univ]; simp [← Real.exp_add]

/-! ### 2. Perturbed Signal, Seven-Valued Signal Map, and Repaired Signal Intervals -/

/-- Idiosyncratically perturbed jump mark
`z^{\mathtt{t}}(e^{\mathtt{c}}, e_1^{\mathtt{i}}) = \rho^{\mathtt{t}} e^{\mathtt{c}}
+ \sqrt{1 - (\rho^{\mathtt{t}})^2} e_1^{\mathtt{i}}` (`main.tex` L1170). -/
def twoTypePerturbedSignal (ρ ec ei1 : ℝ) : ℝ := ρ * ec + Real.sqrt (1 - ρ ^ 2) * ei1
theorem twoTypePerturbedSignal_def (ρ ec ei1 : ℝ) :
    twoTypePerturbedSignal ρ ec ei1 = ρ * ec + Real.sqrt (1 - ρ ^ 2) * ei1 := by rfl
@[simp] theorem twoTypePerturbedSignal_apply (ρ ec ei1 : ℝ) :
    twoTypePerturbedSignal ρ ec ei1 = ρ * ec + Real.sqrt (1 - ρ ^ 2) * ei1 := by rfl
@[fun_prop] theorem measurable_twoTypePerturbedSignal (ρ : ℝ) :
    Measurable (Function.uncurry (twoTypePerturbedSignal ρ)) :=
  (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
private lemma measurable_twoTypePerturbedSignal_pair (ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ twoTypePerturbedSignal ρ p.1 p.2) :=
  measurable_twoTypePerturbedSignal ρ

/-- Categorized seven-valued jump signal `\zeta^{\mathtt{t}}(e)` (`main.tex` L1173–1182).
Because `InvestorType.ζ : E → ℝ` is real-valued, the large-shock categorical labels `-\infty`
and `+\infty` are encoded by `-2` and `2`, preserving the exact fiber partition, conditional mark
kernels, jump bounds, and admissible portfolio intervals over `{-2, -1, -0.5, 0, 0.5, 1, 2}`. -/
def twoTypeZeta (ps ρ : ℝ) (e : ℝ × (ℝ × unitInterval)) : ℝ :=
  let w := twoTypePerturbedSignal ρ e.1 e.2.1
  if (e.2.2 : ℝ) ∈ Set.Icc 0 ps then
    if 1 < w then 2 else if 0.5 < w then 1 else if 0 < w then 0.5
    else if w = 0 then 0 else if -0.5 ≤ w then -0.5 else if -1 ≤ w then -1 else -2
  else 0
theorem twoTypeZeta_def (ps ρ : ℝ) (e : ℝ × (ℝ × unitInterval)) :
    twoTypeZeta ps ρ e = let w := twoTypePerturbedSignal ρ e.1 e.2.1
      if (e.2.2 : ℝ) ∈ Set.Icc 0 ps then
        if 1 < w then 2 else if 0.5 < w then 1 else if 0 < w then 0.5
        else if w = 0 then 0 else if -0.5 ≤ w then -0.5 else if -1 ≤ w then -1 else -2
      else 0 := by rfl
theorem twoTypeZeta_eq_sign_cases (ps ρ : ℝ) (e : ℝ × (ℝ × unitInterval)) :
    twoTypeZeta ps ρ e =
      let w := twoTypePerturbedSignal ρ e.1 e.2.1
      if (e.2.2 : ℝ) ∈ Set.Icc 0 ps then
        (SignType.sign w : ℝ) * (if |w| ≤ 0.5 then (0.5 : ℝ) else if |w| ≤ 1 then 1 else 2)
      else 0 := by
  rw [twoTypeZeta_def]; dsimp only; set w := twoTypePerturbedSignal ρ e.1 e.2.1
  by_cases hps : (e.2.2 : ℝ) ∈ Set.Icc 0 ps; swap; · simp [hps]
  simp only [hps, ↓reduceIte]; rcases lt_trichotomy w 0 with h | h | h
  · simp only [show (SignType.sign w : ℝ) = -1 from by simp [sign_neg h], abs_of_neg h]
    split_ifs <;> linarith
  · simp only [h]; norm_num
  · simp only [show (SignType.sign w : ℝ) = 1 from by simp [sign_pos h], abs_of_pos h]
    split_ifs <;> linarith
private lemma twoType_measurable_comp_zeta (ps ρ : ℝ) (f : ℝ → ℝ) :
    Measurable (fun e : ℝ × (ℝ × unitInterval) ↦ f (twoTypeZeta ps ρ e)) := by
  let g : ℝ → ℝ := fun w ↦ if 1 < w then f 2 else if 0.5 < w then f 1 else if 0 < w then f 0.5
    else if w = 0 then f 0 else if -0.5 ≤ w then f (-0.5) else if -1 ≤ w then f (-1) else f (-2)
  have hg : Measurable g := .ite measurableSet_Ioi measurable_const <|
    .ite measurableSet_Ioi measurable_const <| .ite measurableSet_Ioi measurable_const <|
    .ite (measurableSet_singleton 0) measurable_const <| .ite measurableSet_Ici measurable_const
    <| .ite measurableSet_Ici measurable_const measurable_const
  rw [show (fun e : ℝ × (ℝ × unitInterval) ↦ f (twoTypeZeta ps ρ e)) = fun e ↦
      if (e.2.2 : ℝ) ∈ Set.Icc 0 ps then g (twoTypePerturbedSignal ρ e.1 e.2.1) else f 0 from
    funext fun e ↦ by rw [twoTypeZeta_def]; dsimp only [g]; split_ifs <;> rfl]
  exact .ite ((continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_snd))
    measurableSet_Icc) (hg.comp ((measurable_twoTypePerturbedSignal ρ).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))) measurable_const
@[fun_prop] theorem measurable_twoTypeZeta (ps ρ : ℝ) : Measurable (twoTypeZeta ps ρ) :=
  twoType_measurable_comp_zeta ps ρ id

/-- The six nonzero signal codes `{-2, -1, -0.5, 0.5, 1, 2}` (`\zeta(E) \setminus \{0\}`). -/
def twoTypeNonzeroSignals : Finset ℝ := {-2, -1, -0.5, 0.5, 1, 2}
/-- All seven signal codes `{-2, -1, -0.5, 0, 0.5, 1, 2}` (`\zeta(E) \cup \{0\}`). -/
def twoTypeSignals : Finset ℝ := insert 0 twoTypeNonzeroSignals
theorem mem_twoTypeNonzeroSignals_iff {z : ℝ} :
    z ∈ twoTypeNonzeroSignals ↔ z = -2 ∨ z = -1 ∨ z = -0.5 ∨ z = 0.5 ∨ z = 1 ∨ z = 2 := by
  simp [twoTypeNonzeroSignals]
theorem zero_notMem_twoTypeNonzeroSignals : (0 : ℝ) ∉ twoTypeNonzeroSignals := by
  norm_num [twoTypeNonzeroSignals]
theorem twoTypeZeta_mem_signals (ps ρ : ℝ) (e : ℝ × (ℝ × unitInterval)) :
    twoTypeZeta ps ρ e ∈ (twoTypeSignals : Set ℝ) := by
  rw [twoTypeZeta_def]; dsimp only; split_ifs <;> norm_num [twoTypeSignals, twoTypeNonzeroSignals]
theorem range_twoTypeZeta_subset (ps ρ : ℝ) :
    Set.range (twoTypeZeta ps ρ) ⊆ (twoTypeSignals : Set ℝ) := by
  rintro _ ⟨e, rfl⟩; exact twoTypeZeta_mem_signals ps ρ e
theorem finite_range_twoTypeZeta (ps ρ : ℝ) : (Set.range (twoTypeZeta ps ρ)).Finite :=
  twoTypeSignals.finite_toSet.subset (range_twoTypeZeta_subset ps ρ)
theorem range_twoTypeZeta_eq {ps ρ : ℝ} (hps : 0 ≤ ps) (hρ : |ρ| < 1) :
    Set.range (twoTypeZeta ps ρ) = (twoTypeSignals : Set ℝ) := by
  refine Set.Subset.antisymm (range_twoTypeZeta_subset ps ρ) fun z hz ↦ ?_
  have hs := (Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hρ] : 0 < 1 - ρ ^ 2)).ne'
  have hpt (w z0 : ℝ) (hw : (if 1 < w then (2 : ℝ) else if 0.5 < w then 1 else if 0 < w then 0.5
      else if w = 0 then 0 else if -0.5 ≤ w then -0.5 else if -1 ≤ w then -1 else -2) = z0) :
      z0 ∈ Set.range (twoTypeZeta ps ρ) := ⟨(0, (w / Real.sqrt (1 - ρ ^ 2), 0)), by
    simpa [twoTypeZeta_def, mul_div_cancel₀ _ hs, hps] using hw⟩
  rcases (by simpa [twoTypeSignals, mem_twoTypeNonzeroSignals_iff] using hz) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact hpt 0 0 (by norm_num) | exact hpt (-2) (-2) (by norm_num)
    | exact hpt (-0.75) (-1) (by norm_num) | exact hpt (-0.25) (-0.5) (by norm_num)
    | exact hpt 0.25 0.5 (by norm_num) | exact hpt 0.75 1 (by norm_num)
    | exact hpt 2 2 (by norm_num)

/-- Repaired signal-partition intervals `I(z)` (`main.tex` L1200–1208, fixing the `I(-1) =
[-1, 0.5)` typo at L1205 to `[-1, -0.5)`). -/
def twoTypeI (z : ℝ) : Set ℝ :=
  if z = 2 then Set.Ioi 1 else if z = 1 then Set.Ioc 0.5 1
  else if z = 0.5 then Set.Ioc 0 0.5 else if z = -0.5 then Set.Ico (-0.5) 0
  else if z = -1 then Set.Ico (-1) (-0.5) else if z = -2 then Set.Iio (-1) else ∅
theorem twoTypeI_def (z : ℝ) :
    twoTypeI z = if z = 2 then Set.Ioi 1 else if z = 1 then Set.Ioc 0.5 1
      else if z = 0.5 then Set.Ioc 0 0.5 else if z = -0.5 then Set.Ico (-0.5) 0
      else if z = -1 then Set.Ico (-1) (-0.5) else if z = -2 then Set.Iio (-1) else ∅ := by rfl
@[simp] theorem twoTypeI_two : twoTypeI 2 = Set.Ioi 1 := by simp [twoTypeI_def]
@[simp] theorem twoTypeI_one : twoTypeI 1 = Set.Ioc 0.5 1 := by norm_num [twoTypeI_def]
@[simp] theorem twoTypeI_half : twoTypeI 0.5 = Set.Ioc 0 0.5 := by norm_num [twoTypeI_def]
@[simp]
theorem twoTypeI_neg_half : twoTypeI (-0.5) = Set.Ico (-0.5) 0 := by norm_num [twoTypeI_def]
@[simp]
theorem twoTypeI_neg_one : twoTypeI (-1) = Set.Ico (-1) (-0.5) := by norm_num [twoTypeI_def]
@[simp] theorem twoTypeI_neg_two : twoTypeI (-2) = Set.Iio (-1) := by norm_num [twoTypeI_def]
theorem measurableSet_twoTypeI (z : ℝ) : MeasurableSet (twoTypeI z) := by
  rw [twoTypeI_def]; split_ifs <;> simp
private lemma twoType_mem_partition (w : ℝ) :
    w = 0 ∨ ∃ z ∈ twoTypeNonzeroSignals, w ∈ twoTypeI z := by
  by_cases hw0 : w = 0; · exact .inl hw0
  refine .inr ⟨if 1 < w then 2 else if 0.5 < w then 1 else if 0 < w then 0.5
    else if -0.5 ≤ w then -0.5 else if -1 ≤ w then -1 else -2,
    by split_ifs <;> norm_num [twoTypeNonzeroSignals], ?_⟩
  split_ifs <;> simp only [twoTypeI_two, twoTypeI_one, twoTypeI_half, twoTypeI_neg_half,
    twoTypeI_neg_one, twoTypeI_neg_two, Set.mem_Ioi, Set.mem_Ioc, Set.mem_Ico, Set.mem_Iio] <;>
    first | linarith | exact ⟨by linarith, by linarith⟩ |
      exact ⟨by linarith, lt_of_le_of_ne (by linarith) hw0⟩
private lemma twoTypeZeta_eq_of_mem_twoTypeI {ps ρ z : ℝ} (hz : z ∈ twoTypeNonzeroSignals)
    {e : ℝ × (ℝ × unitInterval)} (hps : (e.2.2 : ℝ) ∈ Set.Icc 0 ps)
    (hw : twoTypePerturbedSignal ρ e.1 e.2.1 ∈ twoTypeI z) : twoTypeZeta ps ρ e = z := by
  rw [twoTypeZeta_def]; dsimp only; simp only [hps, ↓reduceIte]
  rw [mem_twoTypeNonzeroSignals_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [twoTypeI_neg_two, twoTypeI_neg_one, twoTypeI_neg_half, twoTypeI_half,
      twoTypeI_one, twoTypeI_two, Set.mem_Iio, Set.mem_Ico, Set.mem_Ioc, Set.mem_Ioi] at hw <;>
    split_ifs <;> first | rfl | linarith
theorem twoTypeZeta_eq_iff_mem_twoTypeI {ps ρ z : ℝ} (hz : z ∈ twoTypeNonzeroSignals)
    (e : ℝ × (ℝ × unitInterval)) :
    twoTypeZeta ps ρ e = z ↔
      (e.2.2 : ℝ) ∈ Set.Icc 0 ps ∧ twoTypePerturbedSignal ρ e.1 e.2.1 ∈ twoTypeI z := by
  refine ⟨fun h ↦ ?_, fun ⟨hps, hw⟩ ↦ twoTypeZeta_eq_of_mem_twoTypeI hz hps hw⟩
  have hz_ne : z ≠ 0 := fun h0 ↦ zero_notMem_twoTypeNonzeroSignals (h0 ▸ hz)
  have hps : (e.2.2 : ℝ) ∈ Set.Icc 0 ps := by
    by_contra hnot; rw [twoTypeZeta_def] at h; simp [hnot] at h; exact hz_ne h.symm
  rcases twoType_mem_partition (twoTypePerturbedSignal ρ e.1 e.2.1) with hw0 | ⟨z', hz', hw'⟩
  · rw [twoTypeZeta_def] at h; dsimp only at h; simp only [hps, ↓reduceIte] at h
    rw [hw0] at h; norm_num at h; exact absurd h.symm hz_ne
  · exact ⟨hps, (h.symm.trans (twoTypeZeta_eq_of_mem_twoTypeI hz' hps hw')) ▸ hw'⟩

/-- Discrepancy witness for Section 4.1 (`main.tex` L1205): `-0.2` lies in the printed
`[-1, 0.5)` yet produces signal `-0.5 ≠ -1`, whereas the repaired `twoTypeI (-1) = [-1, -0.5)`
matches `twoTypeZeta` everywhere. -/
theorem twoType_erratum5_point_eval (ps ρ : ℝ) (hps : 0 ≤ ps) (hρ : |ρ| < 1) :
    let ei1 : ℝ := (-0.2 : ℝ) / Real.sqrt (1 - ρ ^ 2)
    (-0.2 : ℝ) ∈ Set.Ico (-1 : ℝ) 0.5 ∧ (-0.2 : ℝ) ∉ twoTypeI (-1) ∧
      twoTypePerturbedSignal ρ 0 ei1 = -0.2 ∧ twoTypeZeta ps ρ (0, (ei1, 0)) = -0.5 := by
  have hs := (Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hρ] : 0 < 1 - ρ ^ 2)).ne'
  have hw : twoTypePerturbedSignal ρ 0 ((-0.2 : ℝ) / Real.sqrt (1 - ρ ^ 2)) = -0.2 := by
    simp [mul_div_cancel₀ _ hs]
  refine ⟨by norm_num, by norm_num, hw, ?_⟩
  have h0 : ((0 : unitInterval) : ℝ) ∈ Set.Icc 0 ps := by simpa using hps
  rw [twoTypeZeta_def]; dsimp only; simp only [h0, ↓reduceIte, hw]; norm_num

/-- Exact conditional `e_1^{\mathtt{i}}`-interval `I(z, e^{\mathtt{c}})` matching
`z^{\mathtt{t}}(e^{\mathtt{c}}, e_1^{\mathtt{i}}) \in I(z)`. -/
def twoTypeCondI (ρ z ec : ℝ) : Set ℝ :=
  let s := Real.sqrt (1 - ρ ^ 2)
  if z = 2 then Set.Ioi ((1 - ρ * ec) / s)
  else if z = 1 then Set.Ioc ((0.5 - ρ * ec) / s) ((1 - ρ * ec) / s)
  else if z = 0.5 then Set.Ioc ((-ρ * ec) / s) ((0.5 - ρ * ec) / s)
  else if z = -0.5 then Set.Ico ((-0.5 - ρ * ec) / s) ((-ρ * ec) / s)
  else if z = -1 then Set.Ico ((-1 - ρ * ec) / s) ((-0.5 - ρ * ec) / s)
  else if z = -2 then Set.Iio ((-1 - ρ * ec) / s) else ∅
theorem twoTypeCondI_def (ρ z ec : ℝ) :
    twoTypeCondI ρ z ec = let s := Real.sqrt (1 - ρ ^ 2)
      if z = 2 then Set.Ioi ((1 - ρ * ec) / s)
      else if z = 1 then Set.Ioc ((0.5 - ρ * ec) / s) ((1 - ρ * ec) / s)
      else if z = 0.5 then Set.Ioc ((-ρ * ec) / s) ((0.5 - ρ * ec) / s)
      else if z = -0.5 then Set.Ico ((-0.5 - ρ * ec) / s) ((-ρ * ec) / s)
      else if z = -1 then Set.Ico ((-1 - ρ * ec) / s) ((-0.5 - ρ * ec) / s)
      else if z = -2 then Set.Iio ((-1 - ρ * ec) / s) else ∅ := by rfl

/-- Open conditional `e_1^{\mathtt{i}}`-intervals `I(z, e^{\mathtt{c}})` as written in
`main.tex` L1246–1251. -/
def twoTypeCondOpenI (ρ z ec : ℝ) : Set ℝ :=
  let s := Real.sqrt (1 - ρ ^ 2)
  if z = 2 then Set.Ioi ((1 - ρ * ec) / s)
  else if z = 1 then Set.Ioo ((0.5 - ρ * ec) / s) ((1 - ρ * ec) / s)
  else if z = 0.5 then Set.Ioo ((-ρ * ec) / s) ((0.5 - ρ * ec) / s)
  else if z = -0.5 then Set.Ioo ((-0.5 - ρ * ec) / s) ((-ρ * ec) / s)
  else if z = -1 then Set.Ioo ((-1 - ρ * ec) / s) ((-0.5 - ρ * ec) / s)
  else if z = -2 then Set.Iio ((-1 - ρ * ec) / s) else ∅
theorem twoTypeCondOpenI_def (ρ z ec : ℝ) :
    twoTypeCondOpenI ρ z ec = let s := Real.sqrt (1 - ρ ^ 2)
      if z = 2 then Set.Ioi ((1 - ρ * ec) / s)
      else if z = 1 then Set.Ioo ((0.5 - ρ * ec) / s) ((1 - ρ * ec) / s)
      else if z = 0.5 then Set.Ioo ((-ρ * ec) / s) ((0.5 - ρ * ec) / s)
      else if z = -0.5 then Set.Ioo ((-0.5 - ρ * ec) / s) ((-ρ * ec) / s)
      else if z = -1 then Set.Ioo ((-1 - ρ * ec) / s) ((-0.5 - ρ * ec) / s)
      else if z = -2 then Set.Iio ((-1 - ρ * ec) / s) else ∅ := by rfl
theorem measurableSet_twoTypeCondI (ρ z ec : ℝ) : MeasurableSet (twoTypeCondI ρ z ec) := by
  rw [twoTypeCondI_def]; split_ifs <;> simp
theorem measurableSet_twoTypeCondOpenI (ρ z ec : ℝ) :
    MeasurableSet (twoTypeCondOpenI ρ z ec) := by
  rw [twoTypeCondOpenI_def]; split_ifs <;> simp
theorem twoType_perturbedSignal_mem_twoTypeI_iff {ρ z ec ei1 : ℝ} (hρ : |ρ| < 1)
    (hz : z ∈ twoTypeNonzeroSignals) :
    twoTypePerturbedSignal ρ ec ei1 ∈ twoTypeI z ↔ ei1 ∈ twoTypeCondI ρ z ec := by
  have hs_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hρ])
  rw [mem_twoTypeNonzeroSignals_iff] at hz; rw [twoTypePerturbedSignal_apply]
  have hmul : ei1 * Real.sqrt (1 - ρ ^ 2) = Real.sqrt (1 - ρ ^ 2) * ei1 := mul_comm _ _
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [twoTypeI_def, twoTypeCondI_def]
    norm_num [Set.mem_Iio, Set.mem_Ico, Set.mem_Ioc, Set.mem_Ioi,
      div_le_iff₀ hs_pos, le_div_iff₀ hs_pos, lt_div_iff₀ hs_pos, div_lt_iff₀ hs_pos, hmul]
    exact ⟨fun h ↦ by first | linarith | exact ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ by first | linarith | exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
theorem twoType_I_cond_mem_iff {ps ρ z : ℝ} (hρ : |ρ| < 1) (hz : z ∈ twoTypeNonzeroSignals)
    (e : ℝ × (ℝ × unitInterval)) :
    twoTypeZeta ps ρ e = z ↔ (e.2.2 : ℝ) ∈ Set.Icc 0 ps ∧ e.2.1 ∈ twoTypeCondI ρ z e.1 := by
  rw [twoTypeZeta_eq_iff_mem_twoTypeI hz, twoType_perturbedSignal_mem_twoTypeI_iff hρ hz]
private lemma twoTypeNuC_nullSingleton : NullSingletonClass twoTypeNuC :=
  twoTypeNuC_def ▸ nullSingletonClass_gaussianReal one_ne_zero
private lemma twoTypeNuC_Ioo_eq_Ioc {a b : ℝ} (hab : a ≤ b) :
    twoTypeNuC (Set.Ioo a b) = twoTypeNuC (Set.Ioc a b) := by
  have := twoTypeNuC_nullSingleton; rcases hab.eq_or_lt with rfl | hlt; · simp
  rw [← Ioo_union_right hlt, measure_union (disjoint_singleton_right.mpr (by simp))
    (measurableSet_singleton b), measure_singleton, add_zero]
theorem twoTypeNuC_twoTypeCondI_eq_open (ρ z ec : ℝ) :
    twoTypeNuC (twoTypeCondI ρ z ec) = twoTypeNuC (twoTypeCondOpenI ρ z ec) := by
  have := twoTypeNuC_nullSingleton; have hs : 0 ≤ Real.sqrt (1 - ρ ^ 2) := Real.sqrt_nonneg _
  have hIco {a b : ℝ} (hab : a ≤ b) : twoTypeNuC (Set.Ioo a b) = twoTypeNuC (Set.Ico a b) := by
    rcases hab.eq_or_lt with rfl | hlt; · simp
    rw [← Ioo_union_left hlt, measure_union (disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton a), measure_singleton, add_zero]
  rw [twoTypeCondI_def, twoTypeCondOpenI_def]; dsimp only
  split_ifs <;> first | rfl | exact (twoTypeNuC_Ioo_eq_Ioc
    (div_le_div_of_nonneg_right (by linarith) hs)).symm | exact (hIco
    (div_le_div_of_nonneg_right (by linarith) hs)).symm
theorem twoTypeNuC_twoTypeCondOpenI_real_eq_cdf (ρ z ec : ℝ) :
    let s := Real.sqrt (1 - ρ ^ 2)
    let Φ := cdf (gaussianReal 0 1)
    twoTypeNuC.real (twoTypeCondOpenI ρ z ec) =
      if z = 2 then 1 - Φ ((1 - ρ * ec) / s)
      else if z = 1 then Φ ((1 - ρ * ec) / s) - Φ ((0.5 - ρ * ec) / s)
      else if z = 0.5 then Φ ((0.5 - ρ * ec) / s) - Φ ((-ρ * ec) / s)
      else if z = -0.5 then Φ ((-ρ * ec) / s) - Φ ((-0.5 - ρ * ec) / s)
      else if z = -1 then Φ ((-0.5 - ρ * ec) / s) - Φ ((-1 - ρ * ec) / s)
      else if z = -2 then Φ ((-1 - ρ * ec) / s) else 0 := by
  have := twoTypeNuC_nullSingleton
  have hIoi (a : ℝ) : twoTypeNuC.real (Ioi a) = 1 - cdf (gaussianReal 0 1) a := by
    rw [twoTypeNuC_def, show Ioi a = (Iic a)ᶜ by ext; simp, measureReal_compl measurableSet_Iic,
      Measure.real_def, measure_univ, ENNReal.toReal_one, cdf_eq_real, Measure.real_def]
  have hIio (b : ℝ) : twoTypeNuC.real (Iio b) = cdf (gaussianReal 0 1) b := by
    rw [cdf_eq_real, Measure.real_def, Measure.real_def, twoTypeNuC_def]; congr 1
    rw [← Iio_union_right, measure_union (disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton b), ← twoTypeNuC_def, measure_singleton, add_zero]
  have hIoo {a b : ℝ} (hab : a ≤ b) :
      twoTypeNuC.real (Set.Ioo a b) = cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a := by
    rw [Measure.real_def, twoTypeNuC_Ioo_eq_Ioc hab, twoTypeNuC_def,
      ← show Iic b \ Iic a = Ioc a b by ext x; simp, measure_sdiff (Set.Iic_subset_Iic.mpr hab)
        measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (Set.Iic_subset_Iic.mpr hab)) (measure_ne_top _ _)]
    simp only [← Measure.real_def, cdf_eq_real]
  rw [twoTypeCondOpenI_def]; dsimp only
  split_ifs <;> first | exact hIoi _ | exact hIio _ | exact measureReal_empty |
    exact hIoo (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
theorem twoTypeNuC_pos_of_Ioo {a b : ℝ} (hab : a < b) : 0 < twoTypeNuC (Set.Ioo a b) := by
  rw [twoTypeNuC_def, pos_iff_ne_zero]; intro h0
  have hvol0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  rw [Real.volume_Ioo] at hvol0; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol0
private lemma twoTypeI_contains_Ioo {z : ℝ} (hz : z ∈ twoTypeNonzeroSignals) :
    ∃ l u : ℝ, l < u ∧ Set.Ioo l u ⊆ twoTypeI z := by
  rw [mem_twoTypeNonzeroSignals_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    [exact ⟨-2, -1, by norm_num, fun _ h ↦ by simp [h.2]⟩;
     exact ⟨-1, -0.5, by norm_num, fun _ h ↦ by simp [h.1.le, h.2]⟩;
     exact ⟨-0.5, 0, by norm_num, fun _ h ↦ by simp [h.1.le, h.2]⟩;
     exact ⟨0, 0.5, by norm_num, fun _ h ↦ by simp [h.1, h.2.le]⟩;
     exact ⟨0.5, 1, by norm_num, fun _ h ↦ by simp [h.1, h.2.le]⟩;
     exact ⟨1, 2, by norm_num, fun _ h ↦ by simp [h.1]⟩]
theorem twoTypeNuC_twoTypeI_pos {z : ℝ} (hz : z ∈ twoTypeNonzeroSignals) :
    0 < twoTypeNuC (twoTypeI z) :=
  let ⟨_, _, hlu, hsub⟩ := twoTypeI_contains_Ioo hz
  lt_of_lt_of_le (twoTypeNuC_pos_of_Ioo hlu) (measure_mono hsub)

/-! ### 3. Standard Normal Law of `z^t`, Signal Frequency `\mu^t`, and Fiber Measures -/

theorem twoTypePerturbedSignal_map {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (twoTypeNuC.prod twoTypeNuC).map (fun p : ℝ × ℝ ↦ twoTypePerturbedSignal ρ p.1 p.2) =
      twoTypeNuC := by
  let P := twoTypeNuC.prod twoTypeNuC; let s := Real.sqrt (1 - ρ ^ 2)
  have hind : IndepFun (fun p : ℝ × ℝ ↦ ρ * p.1) (fun p : ℝ × ℝ ↦ s * p.2) P :=
    (indepFun_prod measurable_id measurable_id).comp
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have h1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) P := ⟨measurable_fst.aemeasurable,
    by rw [Measure.map_fst_prod, measure_univ, one_smul, twoTypeNuC_def]⟩
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) P := ⟨measurable_snd.aemeasurable,
    by rw [Measure.map_snd_prod, measure_univ, one_smul, twoTypeNuC_def]⟩
  rw [show (fun p : ℝ × ℝ ↦ twoTypePerturbedSignal ρ p.1 p.2) = (fun p ↦ ρ * p.1) +
      (fun p ↦ s * p.2) from rfl, gaussianReal_add_gaussianReal_of_indepFun hind
      (gaussianReal_const_mul h1 ρ) (gaussianReal_const_mul h2 s), twoTypeNuC_def]
  congr 1; · simp
  exact NNReal.eq (by simp [s, Real.sq_sqrt (by nlinarith [abs_le.mp hρ] : 0 ≤ 1 - ρ ^ 2)])
private lemma twoType_prod_measure_rect {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    {B : Set unitInterval} (hB : MeasurableSet B) :
    (twoTypeNuC.prod twoTypeNuI) {e : ℝ × (ℝ × unitInterval) | (e.1, e.2.1) ∈ A ∧ e.2.2 ∈ B} =
      (twoTypeNuC.prod twoTypeNuC) A * volume B := by
  have hS : MeasurableSet {e : ℝ × (ℝ × unitInterval) | (e.1, e.2.1) ∈ A ∧ e.2.2 ∈ B} :=
    (hA.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      (hB.preimage (measurable_snd.comp measurable_snd))
  have hinner (ec : ℝ) : twoTypeNuI (Prod.mk ec ⁻¹' {e | (e.1, e.2.1) ∈ A ∧ e.2.2 ∈ B}) =
      ∫⁻ ei1, A.indicator (fun _ ↦ volume B) (ec, ei1) ∂twoTypeNuC := by
    rw [twoTypeNuI_def, Measure.prod_apply (hS.preimage measurable_prodMk_left)]
    exact lintegral_congr fun ei1 ↦ by by_cases h : (ec, ei1) ∈ A <;> simp [h]
  rw [Measure.prod_apply hS]; simp_rw [hinner]
  rw [← lintegral_prod _ (measurable_const.indicator hA).aemeasurable, lintegral_indicator hA,
    setLIntegral_const, mul_comm]
private lemma measurableSet_unitInterval_Icc (ps : ℝ) :
    MeasurableSet {u : unitInterval | (u : ℝ) ∈ Set.Icc 0 ps} :=
  continuous_subtype_val.measurable measurableSet_Icc
private lemma unitInterval_volume_mem_Icc {ps : ℝ} (hps : ps ∈ Set.Icc (0 : ℝ) 1) :
    volume {u : unitInterval | (u : ℝ) ∈ Set.Icc 0 ps} = ENNReal.ofReal ps := by
  rw [show {u : unitInterval | (u : ℝ) ∈ Set.Icc 0 ps} = Set.Iic ⟨ps, hps⟩ from
    Set.ext fun u ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨u.2.1, h⟩⟩, unitInterval.volume_Iic]
private lemma unitInterval_volume_notMem_Icc {ps : ℝ} (hps : ps ∈ Set.Icc (0 : ℝ) 1) :
    volume {u : unitInterval | (u : ℝ) ∉ Set.Icc 0 ps} = ENNReal.ofReal (1 - ps) := by
  rw [show {u : unitInterval | (u : ℝ) ∉ Set.Icc 0 ps} = (Set.Iic (⟨ps, hps⟩ : unitInterval))ᶜ
      from Set.ext fun u ↦ ⟨fun h hle ↦ h ⟨u.2.1, hle⟩, fun h ⟨_, hle⟩ ↦ h hle⟩,
    measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, unitInterval.volume_Iic,
    ENNReal.ofReal_sub 1 hps.1, ENNReal.ofReal_one]
private lemma twoTypeNu_perturbedSignal_eq_zero (lam : ℝ≥0) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    twoTypeNu lam {e : ℝ × (ℝ × unitInterval) | twoTypePerturbedSignal ρ e.1 e.2.1 = 0} = 0 := by
  have := twoTypeNuC_nullSingleton
  have hZ : MeasurableSet {p : ℝ × ℝ | twoTypePerturbedSignal ρ p.1 p.2 = 0} :=
    (measurable_twoTypePerturbedSignal_pair ρ) (measurableSet_singleton 0)
  rw [show {e : ℝ × (ℝ × unitInterval) | twoTypePerturbedSignal ρ e.1 e.2.1 = 0} =
      {e | (e.1, e.2.1) ∈ {p : ℝ × ℝ | twoTypePerturbedSignal ρ p.1 p.2 = 0} ∧
        e.2.2 ∈ (Set.univ : Set unitInterval)} from by ext e; simp,
    twoTypeNu_def, smul_apply, smul_eq_mul, twoType_prod_measure_rect hZ .univ,
    show (twoTypeNuC.prod twoTypeNuC) {p : ℝ × ℝ | twoTypePerturbedSignal ρ p.1 p.2 = 0} = 0
      from by rw [show {p : ℝ × ℝ | twoTypePerturbedSignal ρ p.1 p.2 = 0} =
        (fun p : ℝ × ℝ ↦ twoTypePerturbedSignal ρ p.1 p.2) ⁻¹' {0} from rfl,
        ← Measure.map_apply (measurable_twoTypePerturbedSignal_pair ρ) (measurableSet_singleton 0),
        twoTypePerturbedSignal_map hρ, measure_singleton], zero_mul, mul_zero]
theorem twoType_measure_zeta_eq_nonzero (lam : ℝ≥0) {ps ρ z : ℝ}
    (hps : ps ∈ Set.Icc (0 : ℝ) 1) (hρ : |ρ| ≤ 1) (hz : z ∈ twoTypeNonzeroSignals) :
    twoTypeNu lam {e | twoTypeZeta ps ρ e = z} =
      (lam : ℝ≥0∞) * (twoTypeNuC (twoTypeI z) * ENNReal.ofReal ps) := by
  rw [show {e : ℝ × (ℝ × unitInterval) | twoTypeZeta ps ρ e = z} =
      {e | (e.1, e.2.1) ∈ (fun p : ℝ × ℝ ↦ twoTypePerturbedSignal ρ p.1 p.2) ⁻¹' twoTypeI z ∧
        e.2.2 ∈ {u : unitInterval | (u : ℝ) ∈ Set.Icc 0 ps}} from
      Set.ext fun e ↦ by simp [twoTypeZeta_eq_iff_mem_twoTypeI hz e, and_comm],
    twoTypeNu_def, smul_apply, smul_eq_mul,
    twoType_prod_measure_rect ((measurable_twoTypePerturbedSignal_pair ρ)
      (measurableSet_twoTypeI z)) (measurableSet_unitInterval_Icc ps),
    ← Measure.map_apply (measurable_twoTypePerturbedSignal_pair ρ) (measurableSet_twoTypeI z),
    twoTypePerturbedSignal_map hρ, unitInterval_volume_mem_Icc hps]
theorem twoType_measure_zeta_eq_zero (lam : ℝ≥0) {ps ρ : ℝ}
    (hps : ps ∈ Set.Icc (0 : ℝ) 1) (hρ : |ρ| ≤ 1) :
    twoTypeNu lam {e | twoTypeZeta ps ρ e = 0} = (lam : ℝ≥0∞) * ENNReal.ofReal (1 - ps) := by
  let B : Set unitInterval := {u : unitInterval | (u : ℝ) ∉ Set.Icc 0 ps}
  have hBm : MeasurableSet B := (measurableSet_unitInterval_Icc ps).compl
  let S0 : Set (ℝ × (ℝ × unitInterval)) := {e | (e.1, e.2.1) ∈ Set.univ ∧ e.2.2 ∈ B}
  have hS0 : twoTypeNu lam S0 = (lam : ℝ≥0∞) * ENNReal.ofReal (1 - ps) := by
    rw [twoTypeNu_def, smul_apply, smul_eq_mul, twoType_prod_measure_rect .univ hBm,
      measure_univ, one_mul, unitInterval_volume_notMem_Icc hps]
  refine le_antisymm ((measure_mono (t := S0 ∪ {e | twoTypePerturbedSignal ρ e.1 e.2.1 = 0})
      fun e he ↦ ?_).trans ((measure_union_le S0 _).trans
        (by rw [hS0, twoTypeNu_perturbedSignal_eq_zero lam hρ, add_zero])))
    (hS0.symm.trans_le (measure_mono (s := S0) fun e ⟨_, hnot⟩ ↦ by
      change twoTypeZeta ps ρ e = 0; rw [twoTypeZeta_def]
      simp [show (e.2.2 : ℝ) ∉ Set.Icc 0 ps from hnot]))
  by_cases hps_e : (e.2.2 : ℝ) ∈ Set.Icc 0 ps
  · rcases twoType_mem_partition (twoTypePerturbedSignal ρ e.1 e.2.1) with hw0 | ⟨z, hz, hw⟩
    · exact .inr hw0
    · exact absurd (he.symm.trans (twoTypeZeta_eq_of_mem_twoTypeI hz hps_e hw))
        fun h0 ↦ zero_notMem_twoTypeNonzeroSignals (h0 ▸ hz)
  · exact .inl ⟨trivial, hps_e⟩
theorem twoType_measure_zeta_eq_zero_and_eta_ne_zero (lam : ℝ≥0) (kappaHat : ℝ)
    {sigmaHat ps ρ : ℝ} (hσ : sigmaHat ≠ 0) (hps : ps ∈ Set.Icc (0 : ℝ) 1) (hρ : |ρ| ≤ 1) :
    twoTypeNu lam {e | twoTypeZeta ps ρ e = 0 ∧ twoTypeEta kappaHat sigmaHat e ≠ 0} =
      (lam : ℝ≥0∞) * ENNReal.ofReal (1 - ps) := by
  have := twoTypeNuC_nullSingleton
  let c0 : ℝ := ((1 / 2 : ℝ) * sigmaHat ^ 2 - kappaHat) / sigmaHat
  let E0 : Set (ℝ × (ℝ × unitInterval)) :=
    {e | (e.1, e.2.1) ∈ ({c0} ×ˢ Set.univ) ∧ e.2.2 ∈ Set.univ}
  have hE0 : twoTypeNu lam E0 = 0 := by
    rw [twoTypeNu_def, smul_apply, smul_eq_mul,
      twoType_prod_measure_rect ((measurableSet_singleton c0).prod .univ) .univ,
      Measure.prod_prod, measure_singleton, zero_mul, zero_mul, mul_zero]
  let S : Set (ℝ × (ℝ × unitInterval)) :=
    {e | twoTypeZeta ps ρ e = 0 ∧ twoTypeEta kappaHat sigmaHat e ≠ 0}
  have hm := twoType_measure_zeta_eq_zero lam hps hρ
  refine le_antisymm ((measure_mono (s := S) fun _ h ↦ h.1).trans_eq hm)
    (hm.symm.trans_le ((measure_mono (t := S ∪ E0) fun e he ↦ ?_).trans
      ((measure_union_le S E0).trans (by rw [hE0, add_zero]))))
  by_cases hη : twoTypeEta kappaHat sigmaHat e = 0
  · refine .inr ⟨⟨?_, trivial⟩, trivial⟩
    rw [twoTypeEta_apply, sub_eq_zero, Real.exp_eq_one_iff] at hη
    change e.1 = c0; dsimp only [c0]; field_simp [hσ]; linarith
  · exact .inl ⟨he, hη⟩
private lemma twoType_measure_zeta_non_atomic (lam : ℝ≥0) {ps ρ : ℝ}
    (hps : ps ∈ Set.Icc (0 : ℝ) 1) (hρ : |ρ| ≤ 1) :
    twoTypeNu lam {e | twoTypeZeta ps ρ e ≠ 0 ∧
        twoTypeNu lam {e' | twoTypeZeta ps ρ e' = twoTypeZeta ps ρ e} = 0} = 0 := by
  by_cases hlam0 : lam = 0; · subst hlam0; simp [twoTypeNu_def]
  rcases eq_or_lt_of_le hps.1 with rfl | hps_pos
  · have hnull : twoTypeNu lam {e : ℝ × (ℝ × unitInterval) | (e.1, e.2.1) ∈ Set.univ ∧
        e.2.2 ∈ {u : unitInterval | (u : ℝ) ∈ Set.Icc (0 : ℝ) 0}} = 0 := by
      rw [twoTypeNu_def, smul_apply, smul_eq_mul, twoType_prod_measure_rect .univ
        (measurableSet_unitInterval_Icc 0), unitInterval_volume_mem_Icc hps]; simp
    refine measure_mono_null ?_ hnull; rintro e ⟨hne, _⟩; refine ⟨trivial, ?_⟩
    by_contra hnot; rw [twoTypeZeta_def] at hne
    exact hne (by simp only [show (e.2.2 : ℝ) ∉ Set.Icc (0 : ℝ) 0 from hnot, ↓reduceIte])
  · refine measure_mono_null (fun e ⟨hne, h0⟩ ↦ ?_) measure_empty
    have hz_mem : twoTypeZeta ps ρ e ∈ twoTypeNonzeroSignals :=
      (Finset.mem_insert.mp (twoTypeZeta_mem_signals ps ρ e)).resolve_left hne
    rw [twoType_measure_zeta_eq_nonzero lam hps hρ hz_mem] at h0
    exact (ENNReal.mul_pos (ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hlam0)).ne'
      (ENNReal.mul_pos (twoTypeNuC_twoTypeI_pos hz_mem).ne'
        (ENNReal.ofReal_pos.mpr hps_pos).ne').ne').ne' h0
private lemma jumpEssSup_twoTypeEta_eq_top_of_pos (kappaHat sigmaHat : ℝ)
    {μ : Measure (ℝ × (ℝ × unitInterval))}
    (hpos : ∀ c : ℝ, 0 < μ {e | c < twoTypeEta kappaHat sigmaHat e}) :
    jumpEssSup μ (twoTypeEta kappaHat sigmaHat) = ⊤ := by
  by_contra hne
  obtain ⟨c, hc⟩ : ∃ c : ℝ, jumpEssSup μ (twoTypeEta kappaHat sigmaHat) ≤ (c : EReal) := by
    induction hx : jumpEssSup μ (twoTypeEta kappaHat sigmaHat) using EReal.rec with
    | bot => exact ⟨0, bot_le⟩ | top => exact absurd hx hne | coe r => exact ⟨r, le_rfl⟩
  have hae := ((ae_le_essSup (f := fun e ↦ (twoTypeEta kappaHat sigmaHat e : EReal))).mono
    fun _ h ↦ h.trans (jumpEssSup_def μ (twoTypeEta kappaHat sigmaHat) ▸ hc))
  rw [ae_iff] at hae; simp only [not_le, EReal.coe_lt_coe_iff] at hae; exact (hpos c).ne' hae
private lemma jumpEssInf_twoTypeEta_eq_neg_one_of_pos (kappaHat sigmaHat : ℝ)
    {μ : Measure (ℝ × (ℝ × unitInterval))}
    (hpos : ∀ c : ℝ, -1 < c → 0 < μ {e | twoTypeEta kappaHat sigmaHat e < c}) :
    jumpEssInf μ (twoTypeEta kappaHat sigmaHat) = (-1 : EReal) := by
  have hge : (-1 : EReal) ≤ jumpEssInf μ (twoTypeEta kappaHat sigmaHat) := by
    rw [jumpEssInf_def]; exact le_essInf_of_ae_le (-1 : EReal)
      (Eventually.of_forall fun e ↦ EReal.coe_le_coe_iff.mpr (twoTypeEta_gt_neg_one _ _ e).le)
  refine le_antisymm ?_ hge; by_contra hlt; push Not at hlt
  obtain ⟨c, hc1, hc⟩ :
      ∃ c : ℝ, -1 < c ∧ (c : EReal) ≤ jumpEssInf μ (twoTypeEta kappaHat sigmaHat) := by
    induction hx : jumpEssInf μ (twoTypeEta kappaHat sigmaHat) using EReal.rec with
    | bot => rw [hx] at hlt; exact absurd hlt (not_lt_of_ge bot_le)
    | top => exact ⟨0, by norm_num, le_top⟩
    | coe r => rw [hx] at hlt; exact ⟨r, EReal.coe_lt_coe_iff.mp hlt, le_rfl⟩
  have hae := ((ae_essInf_le (f := fun e ↦ (twoTypeEta kappaHat sigmaHat e : EReal))).mono
    fun _ h ↦ (jumpEssInf_def μ (twoTypeEta kappaHat sigmaHat) ▸ hc).trans h)
  rw [ae_iff] at hae; simp only [not_le, EReal.coe_lt_coe_iff] at hae; exact (hpos c hc1).ne' hae
private lemma twoType_rect_pert_mem_I {ρ l u M ec ei1 : ℝ} (hρ : |ρ| < 1) (hlu : l < u)
    (hec : |ec - M| < (u - l) / (4 * (|ρ| + 1)))
    (hei1 : ei1 ∈ Set.Ioo ((l - ρ * M + (u - l) / 4) / Real.sqrt (1 - ρ ^ 2))
        ((u - ρ * M - (u - l) / 4) / Real.sqrt (1 - ρ ^ 2))) :
    twoTypePerturbedSignal ρ ec ei1 ∈ Set.Ioo l u := by
  have hs_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hρ])
  have h1 := (div_lt_iff₀ hs_pos).mp hei1.1; have h2 := (lt_div_iff₀ hs_pos).mp hei1.2
  have hρ_lt : |ρ| * ((u - l) / (4 * (|ρ| + 1))) < (u - l) / 4 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [show 0 < u - l by linarith]
  have hdiff := abs_lt.mp (show |ρ * (ec - M)| < (u - l) / 4 from by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hec.le (abs_nonneg ρ)).trans_lt hρ_lt)
  rw [twoTypePerturbedSignal_apply]; exact ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩
private lemma twoType_nu_Ioo_rect_pos {lam : ℝ≥0} (hlam : 0 < lam) {a b c d : ℝ} (hab : a < b)
    (hcd : c < d) {B : Set unitInterval} (hB : MeasurableSet B) (hB_pos : 0 < volume B)
    {S : Set (ℝ × (ℝ × unitInterval))} (hsub : ∀ e : ℝ × (ℝ × unitInterval),
      e.1 ∈ Set.Ioo a b → e.2.1 ∈ Set.Ioo c d → e.2.2 ∈ B → e ∈ S) : 0 < twoTypeNu lam S := by
  refine lt_of_lt_of_le (b := twoTypeNu lam {e | (e.1, e.2.1) ∈ Set.Ioo a b ×ˢ Set.Ioo c d ∧
      e.2.2 ∈ B}) ?_ (measure_mono fun e ⟨⟨hec, hei1⟩, hu⟩ ↦ hsub e hec hei1 hu)
  rw [twoTypeNu_def, smul_apply, smul_eq_mul,
    twoType_prod_measure_rect (measurableSet_Ioo.prod measurableSet_Ioo) hB, Measure.prod_prod]
  exact ENNReal.mul_pos (ENNReal.coe_pos.mpr hlam).ne' (ENNReal.mul_pos
    (ENNReal.mul_pos (twoTypeNuC_pos_of_Ioo hab).ne' (twoTypeNuC_pos_of_Ioo hcd).ne').ne'
    hB_pos.ne').ne'
private lemma twoType_eta_pos_of_halfline {lam : ℝ≥0} (kappaHat : ℝ) {sigmaHat : ℝ}
    (hσ : 0 < sigmaHat) {S : Set (ℝ × (ℝ × unitInterval))}
    (hgt : ∀ M : ℝ, 0 < twoTypeNu lam (S ∩ {e | M < e.1}))
    (hlt : ∀ M : ℝ, 0 < twoTypeNu lam (S ∩ {e | e.1 < M})) :
    (∀ c : ℝ, 0 < twoTypeNu lam (S ∩ {e | twoTypeEta kappaHat sigmaHat e ≠ 0 ∧
        c < twoTypeEta kappaHat sigmaHat e})) ∧
      (∀ c : ℝ, -1 < c → 0 < twoTypeNu lam (S ∩ {e | twoTypeEta kappaHat sigmaHat e ≠ 0 ∧
        twoTypeEta kappaHat sigmaHat e < c})) := by
  refine ⟨fun c ↦ ?_, fun c hc1 ↦ ?_⟩
  · refine (hgt ((Real.log (max c 0 + 1) - kappaHat + (1 / 2 : ℝ) * sigmaHat ^ 2) /
      sigmaHat)).trans_le (measure_mono fun e ⟨hS, hec⟩ ↦ ⟨hS, ?_⟩)
    have hexp : max c 0 + 1 < Real.exp (sigmaHat * e.1 + kappaHat - (1 / 2) * sigmaHat ^ 2) :=
      (Real.exp_log (show 0 < max c 0 + 1 by positivity)).symm.trans_lt
        (Real.exp_lt_exp.mpr (by linarith [(div_lt_iff₀' hσ).mp hec]))
    simp only [Set.mem_ofPred_eq, twoTypeEta_apply]
    exact ⟨(lt_of_le_of_lt (le_max_right c 0) (by linarith)).ne',
      lt_of_le_of_lt (le_max_left c 0) (by linarith)⟩
  · let c' := min c (-1 / 2)
    refine (hlt ((Real.log (c' + 1) - kappaHat + (1 / 2 : ℝ) * sigmaHat ^ 2) /
      sigmaHat)).trans_le (measure_mono fun e ⟨hS, hec⟩ ↦ ⟨hS, ?_⟩)
    have hc' : 0 < c' + 1 := by
      dsimp only [c']; linarith [lt_min hc1 (by norm_num : (-1 : ℝ) < -1 / 2)]
    have hexp : Real.exp (sigmaHat * e.1 + kappaHat - (1 / 2) * sigmaHat ^ 2) - 1 < c' := by
      have h1 := (Real.exp_lt_exp.mpr (by linarith [(lt_div_iff₀' hσ).mp hec] :
        sigmaHat * e.1 + kappaHat - (1 / 2) * sigmaHat ^ 2 < Real.log (c' + 1))).trans_eq
        (Real.exp_log hc')
      linarith
    simp only [Set.mem_ofPred_eq, twoTypeEta_apply]
    exact ⟨(lt_trans (lt_of_lt_of_le hexp (min_le_right c (-1 / 2))) (by norm_num)).ne,
      lt_of_lt_of_le hexp (min_le_left c (-1 / 2))⟩
private lemma twoType_eta_pos_on_nonzero_fiber {lam : ℝ≥0} (hlam : 0 < lam)
    (kappaHat : ℝ) {sigmaHat : ℝ} (hσ : 0 < sigmaHat) {ps ρ z : ℝ}
    (hps : ps ∈ Set.Ioc (0 : ℝ) 1) (hρ : |ρ| < 1) (hz : z ∈ twoTypeNonzeroSignals) :
    (∀ c : ℝ, 0 < twoTypeNu lam
        {e | twoTypeZeta ps ρ e = z ∧ c < twoTypeEta kappaHat sigmaHat e}) ∧
      (∀ c : ℝ, -1 < c → 0 < twoTypeNu lam
        {e | twoTypeZeta ps ρ e = z ∧ twoTypeEta kappaHat sigmaHat e < c}) := by
  obtain ⟨l, u, hlu, hsub_I⟩ := twoTypeI_contains_Ioo hz
  have hs_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hρ])
  let δ : ℝ := (u - l) / (4 * (|ρ| + 1))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlu) (by positivity)
  have hU_pos : 0 < volume {u : unitInterval | (u : ℝ) ∈ Set.Icc 0 ps} := by
    rw [unitInterval_volume_mem_Icc ⟨hps.1.le, hps.2⟩]; exact ENNReal.ofReal_pos.mpr hps.1
  have hrect (a b M : ℝ) (hab : a < b) (hM : ∀ ec ∈ Set.Ioo a b, |ec - M| < δ)
      {P : ℝ × (ℝ × unitInterval) → Prop} (hP : ∀ e, e.1 ∈ Set.Ioo a b → P e) :
      0 < twoTypeNu lam ({e | twoTypeZeta ps ρ e = z} ∩ {e | P e}) :=
    twoType_nu_Ioo_rect_pos hlam hab (div_lt_div_of_pos_right (by linarith) hs_pos)
      (measurableSet_unitInterval_Icc ps) hU_pos fun e hec hei1 hu ↦
        ⟨(twoTypeZeta_eq_iff_mem_twoTypeI hz e).mpr
          ⟨hu, hsub_I (twoType_rect_pert_mem_I hρ hlu (hM e.1 hec) hei1)⟩, hP e hec⟩
  have hres := twoType_eta_pos_of_halfline kappaHat hσ
    (fun M ↦ hrect M (M + δ) M (lt_add_of_pos_right M hδ)
      (fun _ h ↦ abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩) fun _ h ↦ h.1)
    (fun M ↦ hrect (M - δ) M M (sub_lt_self M hδ)
      (fun _ h ↦ abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩) fun _ h ↦ h.2)
  exact ⟨fun c ↦ (hres.1 c).trans_le (measure_mono fun _ ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩),
    fun c hc ↦ (hres.2 c hc).trans_le (measure_mono fun _ ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩)⟩
private lemma twoType_eta_pos_on_zero_fiber {lam : ℝ≥0} (hlam : 0 < lam)
    (kappaHat : ℝ) {sigmaHat : ℝ} (hσ : 0 < sigmaHat) {ps : ℝ} (ρ : ℝ)
    (hps : ps ∈ Set.Ico (0 : ℝ) 1) :
    (∀ c : ℝ, 0 < twoTypeNu lam {e | twoTypeZeta ps ρ e = 0 ∧
        twoTypeEta kappaHat sigmaHat e ≠ 0 ∧ c < twoTypeEta kappaHat sigmaHat e}) ∧
      (∀ c : ℝ, -1 < c → 0 < twoTypeNu lam {e | twoTypeZeta ps ρ e = 0 ∧
        twoTypeEta kappaHat sigmaHat e ≠ 0 ∧ twoTypeEta kappaHat sigmaHat e < c}) := by
  have hBm := (measurableSet_unitInterval_Icc ps).compl
  have hU_pos : 0 < volume {u : unitInterval | (u : ℝ) ∉ Set.Icc 0 ps} := by
    rw [unitInterval_volume_notMem_Icc ⟨hps.1, hps.2.le⟩]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hps.2)
  have hz0 (e : ℝ × (ℝ × unitInterval)) (hu : (e.2.2 : ℝ) ∉ Set.Icc 0 ps) :
      twoTypeZeta ps ρ e = 0 := by rw [twoTypeZeta_def]; simp [hu]
  exact twoType_eta_pos_of_halfline kappaHat hσ (S := {e | twoTypeZeta ps ρ e = 0})
    (fun M ↦ twoType_nu_Ioo_rect_pos hlam (lt_add_one M) zero_lt_one hBm hU_pos
      fun e he _ hu ↦ ⟨hz0 e hu, he.1⟩)
    (fun M ↦ twoType_nu_Ioo_rect_pos hlam (sub_lt_self M zero_lt_one) zero_lt_one hBm hU_pos
      fun e he _ hu ↦ ⟨hz0 e hu, he.2⟩)

/-! ### 4. Investor-Type Parameterization, Assumption T, and Disintegration Kernel -/

/-- Individual investor type `\mathtt{t}` in the two-type log-normal model
(`main.tex` L1158–1182), with `σ = 0`, log-normal jump `twoTypeEta`, and signal `twoTypeZeta`. -/
def twoTypeInvestorType (x0 r kappa sigma0 kappaHat sigmaHat α θ ps ρ : ℝ)
    (hx0 : 0 < x0) (hσ0 : 0 ≤ sigma0) (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : InvestorType (ℝ × (ℝ × unitInterval)) where
  x₀ := x0; r := r; κ := kappa; σ := 0; σ₀ := sigma0
  η := twoTypeEta kappaHat sigmaHat; ζ := twoTypeZeta ps ρ; α := α; θ := θ
  η_meas := measurable_twoTypeEta kappaHat sigmaHat; ζ_meas := measurable_twoTypeZeta ps ρ
  x₀_pos := hx0; σ_nonneg := le_rfl; σ₀_nonneg := hσ0
  α_pos := hα0; α_ne_one := hα1; θ_nonneg := hθ0; θ_le_one := hθ1

section InvestorAccessors
variable (x0 r kappa sigma0 kappaHat sigmaHat α θ ps ρ : ℝ)
  (hx0 : 0 < x0) (hσ0 : 0 ≤ sigma0) (hα0 : 0 < α) (hα1 : α ≠ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
@[simp] theorem twoTypeInvestorType_x₀ : (twoTypeInvestorType x0 r kappa sigma0 kappaHat
    sigmaHat α θ ps ρ hx0 hσ0 hα0 hα1 hθ0 hθ1).x₀ = x0 := by rfl
@[simp] theorem twoTypeInvestorType_r : (twoTypeInvestorType x0 r kappa sigma0 kappaHat
    sigmaHat α θ ps ρ hx0 hσ0 hα0 hα1 hθ0 hθ1).r = r := by rfl
@[simp] theorem twoTypeInvestorType_κ : (twoTypeInvestorType x0 r kappa sigma0 kappaHat
    sigmaHat α θ ps ρ hx0 hσ0 hα0 hα1 hθ0 hθ1).κ = kappa := by rfl
@[simp] theorem twoTypeInvestorType_σ : (twoTypeInvestorType x0 r kappa sigma0 kappaHat
    sigmaHat α θ ps ρ hx0 hσ0 hα0 hα1 hθ0 hθ1).σ = 0 := by rfl
@[simp] theorem twoTypeInvestorType_σ₀ : (twoTypeInvestorType x0 r kappa sigma0 kappaHat
    sigmaHat α θ ps ρ hx0 hσ0 hα0 hα1 hθ0 hθ1).σ₀ = sigma0 := by rfl
@[simp] theorem twoTypeInvestorType_η : (twoTypeInvestorType x0 r kappa sigma0 kappaHat
    sigmaHat α θ ps ρ hx0 hσ0 hα0 hα1 hθ0 hθ1).η = twoTypeEta kappaHat sigmaHat := by rfl
@[simp] theorem twoTypeInvestorType_ζ : (twoTypeInvestorType x0 r kappa sigma0 kappaHat
    sigmaHat α θ ps ρ hx0 hσ0 hα0 hα1 hθ0 hθ1).ζ = twoTypeZeta ps ρ := by rfl
@[simp] theorem twoTypeInvestorType_α : (twoTypeInvestorType x0 r kappa sigma0 kappaHat
    sigmaHat α θ ps ρ hx0 hσ0 hα0 hα1 hθ0 hθ1).α = α := by rfl
@[simp] theorem twoTypeInvestorType_θ : (twoTypeInvestorType x0 r kappa sigma0 kappaHat
    sigmaHat α θ ps ρ hx0 hσ0 hα0 hα1 hθ0 hθ1).θ = θ := by rfl
end InvestorAccessors

/-- Two-type parameterization `τ : Bool → InvestorType (ℝ × (ℝ × unitInterval))` with common
market parameters `(r, κ, σ₀, κ̂, σ̂)` (`σ = 0`) and type-dependent `(x₀, α, θ, p_s, ρ)`. -/
def twoTypeParam (r kappa sigma0 kappaHat sigmaHat : ℝ) (hσ0 : 0 ≤ sigma0)
    (x0 α θ ps ρ : Bool → ℝ) (hx0 : ∀ t, 0 < x0 t) (hα0 : ∀ t, 0 < α t) (hα1 : ∀ t, α t ≠ 1)
    (hθ0 : ∀ t, 0 ≤ θ t) (hθ1 : ∀ t, θ t ≤ 1) :
    Bool → InvestorType (ℝ × (ℝ × unitInterval)) :=
  fun t ↦ twoTypeInvestorType (x0 t) r kappa sigma0 kappaHat sigmaHat (α t) (θ t) (ps t) (ρ t)
    (hx0 t) hσ0 (hα0 t) (hα1 t) (hθ0 t) (hθ1 t)
@[simp]
theorem twoTypeParam_apply (r kappa sigma0 kappaHat sigmaHat : ℝ) (hσ0 : 0 ≤ sigma0)
    (x0 α θ ps ρ : Bool → ℝ) (hx0 : ∀ t, 0 < x0 t) (hα0 : ∀ t, 0 < α t) (hα1 : ∀ t, α t ≠ 1)
    (hθ0 : ∀ t, 0 ≤ θ t) (hθ1 : ∀ t, θ t ≤ 1) (t : Bool) :
    twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ
        hx0 hα0 hα1 hθ0 hθ1 t =
      twoTypeInvestorType (x0 t) r kappa sigma0 kappaHat sigmaHat (α t) (θ t) (ps t) (ρ t)
        (hx0 t) hσ0 (hα0 t) (hα1 t) (hθ0 t) (hθ1 t) := by rfl
theorem twoType_isMeasurableTypeParam (r kappa sigma0 kappaHat sigmaHat : ℝ) (hσ0 : 0 ≤ sigma0)
    (x0 α θ ps ρ : Bool → ℝ) (hx0 : ∀ t, 0 < x0 t) (hα0 : ∀ t, 0 < α t) (hα1 : ∀ t, α t ≠ 1)
    (hθ0 : ∀ t, 0 ≤ θ t) (hθ1 : ∀ t, θ t ≤ 1) :
    IsMeasurableTypeParam
      (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1) := by
  rw [isMeasurableTypeParam_iff]
  refine ⟨.of_discrete, .of_discrete, .of_discrete, .of_discrete, .of_discrete, .of_discrete,
    .of_discrete, (measurable_twoTypeEta kappaHat sigmaHat).comp measurable_snd, ?_⟩
  rw [show Function.uncurry (fun t ↦ (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ
        ps ρ hx0 hα0 hα1 hθ0 hθ1 t).ζ) = fun q ↦ if q.1 then twoTypeZeta (ps true) (ρ true) q.2
      else twoTypeZeta (ps false) (ρ false) q.2 from by ext ⟨t, _⟩; cases t <;> rfl]
  exact .ite (measurable_fst (measurableSet_singleton true))
    ((measurable_twoTypeZeta _ _).comp measurable_snd)
    ((measurable_twoTypeZeta _ _).comp measurable_snd)

section TwoTypeModelAPI

variable {lam : ℝ≥0} {r kappa sigma0 kappaHat sigmaHat : ℝ} {hσ0 : 0 ≤ sigma0}
  {x0 α θ ps ρ : Bool → ℝ} {hx0 : ∀ t, 0 < x0 t} {hα0 : ∀ t, 0 < α t} {hα1 : ∀ t, α t ≠ 1}
  {hθ0 : ∀ t, 0 ≤ θ t} {hθ1 : ∀ t, θ t ≤ 1}
  {hη : Measurable (Function.uncurry (fun t ↦
    (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ
      hx0 hα0 hα1 hθ0 hθ1 t).η))}
  {hζ : Measurable (Function.uncurry (fun t ↦
    (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ
      hx0 hα0 hα1 hθ0 hθ1 t).ζ))}

private lemma twoType_eta_pos_smul (kappaHat sigmaHat : ℝ)
    {μ : Measure (ℝ × (ℝ × unitInterval))} {S : Set (ℝ × (ℝ × unitInterval))}
    (a : ℝ≥0∞) (ha : a ≠ 0)
    (hS : (∀ c : ℝ, 0 < μ (S ∩ {e | c < twoTypeEta kappaHat sigmaHat e})) ∧
      (∀ c : ℝ, -1 < c → 0 < μ (S ∩ {e | twoTypeEta kappaHat sigmaHat e < c}))) :
    (∀ c : ℝ, 0 < (a • μ.restrict S) {e | c < twoTypeEta kappaHat sigmaHat e}) ∧
      (∀ c : ℝ, -1 < c → 0 < (a • μ.restrict S) {e | twoTypeEta kappaHat sigmaHat e < c}) :=
  ⟨fun c ↦ by rw [smul_apply, smul_eq_mul, Measure.restrict_apply
      (measurableSet_lt measurable_const (measurable_twoTypeEta _ _)), inter_comm]; exact
      ENNReal.mul_pos ha (hS.1 c).ne',
   fun c hc ↦ by rw [smul_apply, smul_eq_mul, Measure.restrict_apply
      (measurableSet_lt (measurable_twoTypeEta _ _) measurable_const), inter_comm]; exact
      ENNReal.mul_pos ha (hS.2 c hc).ne'⟩
private lemma twoType_mfTypeKernel_eta_pos (hlam : 0 < lam) (hσ : 0 < sigmaHat)
    (hps : ∀ t, ps t ∈ Set.Ico (0 : ℝ) 1) (hρ : ∀ t, |ρ t| < 1) (t : Bool) (z : ℝ) :
    let τ :=
      twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1
    let μ := if z = 0 then (twoTypeNu lam).restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}
      else mfTypeKernel (twoTypeNu lam) τ hη hζ (t, z)
    (∀ c : ℝ, 0 < μ {e | c < twoTypeEta kappaHat sigmaHat e}) ∧
      (∀ c : ℝ, -1 < c → 0 < μ {e | twoTypeEta kappaHat sigmaHat e < c}) := by
  set τ := twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1
  have hps_cc : ps t ∈ Set.Icc (0 : ℝ) 1 := ⟨(hps t).1, (hps t).2.le⟩
  have hzf := twoType_eta_pos_on_zero_fiber hlam kappaHat hσ (ρ t) (hps t)
  have hS0 : (∀ c : ℝ, 0 < twoTypeNu lam ({e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0} ∩
        {e | c < twoTypeEta kappaHat sigmaHat e})) ∧ (∀ c : ℝ, -1 < c → 0 < twoTypeNu lam
        ({e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0} ∩ {e | twoTypeEta kappaHat sigmaHat e < c})) :=
    ⟨fun c ↦ by convert hzf.1 c using 2; ext; simp [τ, and_assoc],
     fun c hc ↦ by convert hzf.2 c hc using 2; ext; simp [τ, and_assoc]⟩
  by_cases hz0 : z = 0
  · simp only [hz0, ↓reduceIte]
    simpa only [one_smul] using twoType_eta_pos_smul kappaHat sigmaHat 1 one_ne_zero hS0
  · simp only [hz0, ↓reduceIte]; by_cases hpos_z : 0 < twoTypeNu lam {e | (τ t).ζ e = z}
    · rw [mfTypeKernel_of_ne_zero_of_pos _ _ _ _ hz0 hpos_z]
      have hz_mem : z ∈ twoTypeNonzeroSignals := by
        by_contra hnot; refine hpos_z.ne' (measure_mono_null (fun e (h : (τ t).ζ e = z) ↦ ?_)
          measure_empty)
        have hm := twoTypeZeta_mem_signals (ps t) (ρ t) e
        rw [show twoTypeZeta (ps t) (ρ t) e = z from h, Finset.mem_coe, twoTypeSignals,
          Finset.mem_insert] at hm; exact hnot (hm.resolve_left hz0)
      have hps_pos : 0 < ps t := lt_of_le_of_ne (hps t).1 fun h0 ↦ hpos_z.ne' <| by
        change twoTypeNu lam {e | twoTypeZeta (ps t) (ρ t) e = z} = 0
        rw [twoType_measure_zeta_eq_nonzero lam hps_cc (hρ t).le hz_mem, ← h0]; simp
      have hnz :=
        twoType_eta_pos_on_nonzero_fiber hlam kappaHat hσ ⟨hps_pos, (hps t).2.le⟩ (hρ t) hz_mem
      exact twoType_eta_pos_smul kappaHat sigmaHat _
        (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
        ⟨fun c ↦ by convert hnz.1 c using 2; ext; simp [τ],
         fun c hc ↦ by convert hnz.2 c hc using 2; ext; simp [τ]⟩
    · have hna : twoTypeNu lam
          {e | (τ t).ζ e ≠ 0 ∧ twoTypeNu lam {e' | (τ t).ζ e' = (τ t).ζ e} = 0} = 0 := by
        simpa [τ] using twoType_measure_zeta_non_atomic lam hps_cc (hρ t).le
      have hpos0 : 0 < twoTypeNu lam {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0} := by
        simp only [τ, twoTypeParam_apply, twoTypeInvestorType_ζ, twoTypeInvestorType_η,
          twoType_measure_zeta_eq_zero_and_eta_ne_zero lam kappaHat hσ.ne' hps_cc (hρ t).le]
        exact ENNReal.mul_pos (ENNReal.coe_pos.mpr hlam).ne'
          (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hps t).2)).ne'
      have hfb : mfTypeKernel (twoTypeNu lam) τ hη hζ (t, z) =
          (twoTypeNu lam {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0})⁻¹ •
            (twoTypeNu lam).restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0} := by
        rw [mfTypeKernel_def]
        exact paramSignalKernel_eq_unsignaled_fallback (twoTypeNu lam) _ _ hη hζ
          (nonpos_iff_eq_zero.mp (not_lt.mp hpos_z)) hna hpos0
      rw [hfb]; exact twoType_eta_pos_smul kappaHat sigmaHat _
        (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hS0
theorem twoType_mfEtaOver_eq_top (hlam : 0 < lam) (hσ : 0 < sigmaHat)
    (hps : ∀ t, ps t ∈ Set.Ico (0 : ℝ) 1) (hρ : ∀ t, |ρ t| < 1) (t : Bool) (z : ℝ) :
    mfEtaOver (twoTypeNu lam)
      (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1)
      hη hζ t z = ⊤ := by
  have hpos := (twoType_mfTypeKernel_eta_pos hlam hσ hps hρ (hη := hη) (hζ := hζ) t z).1
  by_cases hz0 : z = 0
  · subst hz0; simpa [mfEtaOver_zero] using
      jumpEssSup_twoTypeEta_eq_top_of_pos _ _ (by simpa using hpos)
  · simpa [mfEtaOver_of_ne_zero _ _ _ _ _ hz0, hz0] using
      jumpEssSup_twoTypeEta_eq_top_of_pos _ _ (by simpa [hz0] using hpos)
theorem twoType_mfEtaUnder_eq_neg_one (hlam : 0 < lam) (hσ : 0 < sigmaHat)
    (hps : ∀ t, ps t ∈ Set.Ico (0 : ℝ) 1) (hρ : ∀ t, |ρ t| < 1) (t : Bool) (z : ℝ) :
    mfEtaUnder (twoTypeNu lam)
      (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1)
      hη hζ t z = (-1 : EReal) := by
  have hpos := (twoType_mfTypeKernel_eta_pos hlam hσ hps hρ (hη := hη) (hζ := hζ) t z).2
  by_cases hz0 : z = 0
  · subst hz0; simpa [mfEtaUnder_zero] using
      jumpEssInf_twoTypeEta_eq_neg_one_of_pos _ _ (by simpa using hpos)
  · simpa [mfEtaUnder_of_ne_zero _ _ _ _ _ hz0, hz0] using
      jumpEssInf_twoTypeEta_eq_neg_one_of_pos _ _ (by simpa [hz0] using hpos)
theorem twoType_isAdmissibleMFTypeDist (hlam : 0 < lam) {pA : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < sigmaHat)
    (hps : ∀ t, ps t ∈ Set.Ico (0 : ℝ) 1) (hρ : ∀ t, |ρ t| < 1) :
    IsAdmissibleMFTypeDist (twoTypeDist pA) (twoTypeNu lam)
      (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1)
      hη hζ := by
  have := isProbabilityMeasure_twoTypeDist hpA; rw [isAdmissibleMFTypeDist_iff]
  have hO := twoType_mfEtaOver_eq_top (hη := hη) (hζ := hζ) hlam hσ hps hρ
  have hU := twoType_mfEtaUnder_eq_neg_one (hη := hη) (hζ := hζ) hlam hσ hps hρ
  refine ⟨Eventually.of_forall fun t ↦ by
      simpa using twoType_nonnegJumpCond lam kappaHat sigmaHat,
    Eventually.of_forall fun t z _ ↦ by rw [hU t z, hO t z]; exact ⟨by norm_num, by simp⟩,
    Eventually.of_forall fun t ↦ by simpa using finite_range_twoTypeZeta (ps t) (ρ t),
    ⟨⟨|r| + |kappa| + sigma0 + max (α false) (α true),
      Eventually.of_forall fun t ↦ by cases t <;> simp⟩, Integrable.of_finite⟩,
    ⟨1, zero_lt_one, Eventually.of_forall fun t z ↦ by
      rw [hO t z, hU t z]; exact ⟨le_top, le_rfl⟩⟩,
    ⟨fun _ ↦ ⟨Finset.univ, by rw [Finset.coe_univ, Set.compl_univ, measure_empty],
        fun t _ p _ ↦ by simpa using twoType_integrable_one_add_eta_rpow lam kappaHat _ p⟩,
      fun hnot ↦ absurd (hasFiniteMeasureSupport_twoTypeDist pA) hnot⟩⟩
theorem twoType_mfAdmissiblePosRange_eq_Icc (hlam : 0 < lam) (hσ : 0 < sigmaHat)
    (hps : ∀ t, ps t ∈ Set.Ico (0 : ℝ) 1) (hρ : ∀ t, |ρ t| < 1) (t : Bool) (z : ℝ) :
    mfAdmissiblePosRange (twoTypeNu lam)
      (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1)
      hη hζ t z = Set.Icc 0 1 := by
  set τ := twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1
  rw [mfAdmissiblePosRange_def, admissiblePosRange_def, ← mfEtaUnder_def, ← mfEtaOver_def,
    twoType_mfEtaOver_eq_top (hη := hη) (hζ := hζ) hlam hσ hps hρ t z,
    twoType_mfEtaUnder_eq_neg_one (hη := hη) (hζ := hζ) hlam hσ hps hρ t z]
  have hinv : -erealInvReal (-1 : EReal) = 1 := by
    rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by rfl, erealInvReal_coe]; norm_num
  by_cases hz0 : z = 0; swap; · simp [hz0, hinv]
  subst hz0
  have hne0 : twoTypeNu lam {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0} ≠ 0 := by
    simp only [τ, twoTypeParam_apply, twoTypeInvestorType_ζ, twoTypeInvestorType_η,
      twoType_measure_zeta_eq_zero_and_eta_ne_zero lam kappaHat hσ.ne'
        ⟨(hps t).1, (hps t).2.le⟩ (hρ t).le]
    exact (ENNReal.mul_pos (ENNReal.coe_pos.mpr hlam).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hps t).2)).ne').ne'
  dsimp only [τ] at hne0
  simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hne0]; norm_num [hinv]
theorem twoType_signalMeasure_singleton (lam : ℝ≥0)
    (hps : ∀ t, ps t ∈ Set.Icc (0 : ℝ) 1) (hρ : ∀ t, |ρ t| ≤ 1) (t : Bool) {z : ℝ}
    (hz : z ∈ twoTypeNonzeroSignals) :
    signalMeasure (twoTypeNu lam)
        (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ
          hx0 hα0 hα1 hθ0 hθ1 t).ζ {z} =
      (lam : ℝ≥0∞) * ENNReal.ofReal (ps t * twoTypeNuC.real (twoTypeI z)) := by
  simp only [twoTypeParam_apply, twoTypeInvestorType_ζ]
  rw [signalMeasure_apply _ (measurable_twoTypeZeta _ _).aemeasurable (measurableSet_singleton z)]
  change twoTypeNu lam {e | twoTypeZeta (ps t) (ρ t) e = z} = _
  rw [twoType_measure_zeta_eq_nonzero lam (hps t) (hρ t) hz, Measure.real_def,
    ENNReal.ofReal_mul (hps t).1, ENNReal.ofReal_toReal (measure_ne_top _ _)]; ring
theorem twoType_mfTypeKernel_eq_atom (hlam : 0 < lam)
    (hps : ∀ t, ps t ∈ Set.Ioc (0 : ℝ) 1) (hρ : ∀ t, |ρ t| ≤ 1)
    (t : Bool) {z : ℝ} (hz : z ∈ twoTypeNonzeroSignals) :
    mfTypeKernel (twoTypeNu lam)
        (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1)
        hη hζ (t, z) =
      (twoTypeNuC (twoTypeI z) * ENNReal.ofReal (ps t))⁻¹ •
        (twoTypeNuC.prod twoTypeNuI).restrict
          {e | (e.2.2 : ℝ) ∈ Set.Icc 0 (ps t) ∧
            twoTypePerturbedSignal (ρ t) e.1 e.2.1 ∈ twoTypeI z} := by
  set τ := twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1
  have hmeas_eq := twoType_measure_zeta_eq_nonzero lam ⟨(hps t).1.le, (hps t).2⟩ (hρ t) hz
  have hpos_z : 0 < twoTypeNu lam {e | (τ t).ζ e = z} := by
    simp only [τ, twoTypeParam_apply, twoTypeInvestorType_ζ, hmeas_eq]
    exact ENNReal.mul_pos (ENNReal.coe_pos.mpr hlam).ne' (ENNReal.mul_pos
      (twoTypeNuC_twoTypeI_pos hz).ne' (ENNReal.ofReal_pos.mpr (hps t).1).ne').ne'
  rw [mfTypeKernel_of_ne_zero_of_pos _ _ _ _
    (fun h0 ↦ zero_notMem_twoTypeNonzeroSignals (h0 ▸ hz)) hpos_z]
  simp only [τ, twoTypeParam_apply, twoTypeInvestorType_ζ, hmeas_eq]
  rw [show {e : ℝ × (ℝ × unitInterval) | twoTypeZeta (ps t) (ρ t) e = z} =
      {e | (e.2.2 : ℝ) ∈ Set.Icc 0 (ps t) ∧ twoTypePerturbedSignal (ρ t) e.1 e.2.1 ∈ twoTypeI z}
      from Set.ext fun e ↦ twoTypeZeta_eq_iff_mem_twoTypeI hz e,
    twoTypeNu_def, Measure.restrict_smul, smul_smul,
    ENNReal.mul_inv (Or.inl (ENNReal.coe_pos.mpr hlam).ne') (Or.inl ENNReal.coe_ne_top),
    mul_right_comm, ENNReal.inv_mul_cancel (ENNReal.coe_pos.mpr hlam).ne' ENNReal.coe_ne_top,
    one_mul]
theorem twoType_mfTypeKernel_map_eq (hlam : 0 < lam)
    (hps : ∀ t, ps t ∈ Set.Ioc (0 : ℝ) 1) (hρ : ∀ t, |ρ t| ≤ 1)
    (t : Bool) {z : ℝ} (hz : z ∈ twoTypeNonzeroSignals) :
    (mfTypeKernel (twoTypeNu lam)
        (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1)
        hη hζ (t, z)).map (fun e : ℝ × (ℝ × unitInterval) ↦ (e.1, e.2.1)) =
      (twoTypeNuC (twoTypeI z))⁻¹ •
        (twoTypeNuC.prod twoTypeNuC).restrict
          {p : ℝ × ℝ | twoTypePerturbedSignal (ρ t) p.1 p.2 ∈ twoTypeI z} := by
  have hm_proj : Measurable (fun e : ℝ × (ℝ × unitInterval) ↦ (e.1, e.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let Sz : Set (ℝ × ℝ) := {p : ℝ × ℝ | twoTypePerturbedSignal (ρ t) p.1 p.2 ∈ twoTypeI z}
  have hSz : MeasurableSet Sz :=
    (measurable_twoTypePerturbedSignal (ρ t)) (measurableSet_twoTypeI z)
  have hps_pos : ENNReal.ofReal (ps t) ≠ 0 := (ENNReal.ofReal_pos.mpr (hps t).1).ne'
  ext A hA
  rw [Measure.map_apply hm_proj hA, twoType_mfTypeKernel_eq_atom hlam hps hρ t hz, smul_apply,
    smul_eq_mul, Measure.restrict_apply (hm_proj hA), smul_apply, smul_eq_mul,
    Measure.restrict_apply hA, show (fun e : ℝ × (ℝ × unitInterval) ↦ (e.1, e.2.1)) ⁻¹' A ∩
      {e | (e.2.2 : ℝ) ∈ Set.Icc 0 (ps t) ∧
        twoTypePerturbedSignal (ρ t) e.1 e.2.1 ∈ twoTypeI z} = {e | (e.1, e.2.1) ∈ A ∩ Sz ∧
        e.2.2 ∈ {u : unitInterval | (u : ℝ) ∈ Set.Icc 0 (ps t)}} from by
      ext e; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Sz]; tauto,
    twoType_prod_measure_rect (hA.inter hSz) (measurableSet_unitInterval_Icc (ps t)),
    unitInterval_volume_mem_Icc ⟨(hps t).1.le, (hps t).2⟩,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr hps_pos), mul_assoc,
    mul_left_comm (ENNReal.ofReal (ps t))⁻¹, ENNReal.inv_mul_cancel hps_pos ENNReal.ofReal_ne_top,
    mul_one]
theorem twoType_integral_mfTypeKernel_eq_prod (hlam : 0 < lam)
    (hps : ∀ t, ps t ∈ Set.Ioc (0 : ℝ) 1) (hρ : ∀ t, |ρ t| ≤ 1)
    (t : Bool) {z : ℝ} (hz : z ∈ twoTypeNonzeroSignals)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    ∫ e, g (e.1, e.2.1) ∂(mfTypeKernel (twoTypeNu lam)
      (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1)
      hη hζ (t, z)) =
      (twoTypeNuC.real (twoTypeI z))⁻¹ *
        ∫ p in {p : ℝ × ℝ | twoTypePerturbedSignal (ρ t) p.1 p.2 ∈ twoTypeI z},
          g p ∂(twoTypeNuC.prod twoTypeNuC) := by
  have hm_proj : Measurable (fun e : ℝ × (ℝ × unitInterval) ↦ (e.1, e.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [← integral_map hm_proj.aemeasurable hg.stronglyMeasurable.aestronglyMeasurable,
    twoType_mfTypeKernel_map_eq (hη := hη) (hζ := hζ) hlam hps hρ t hz,
    integral_smul_measure, smul_eq_mul, Measure.real_def, ENNReal.toReal_inv]

/-! ### 5. Mean Components, Explicit CDF Formula, and Target Integrals -/

theorem twoType_integral_dist {pA : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    ∫ t, f t ∂(twoTypeDist pA) = pA * f false + (1 - pA) * f true := by
  rw [twoTypeDist_def, integral_add_measure (Integrable.of_finite.smul_measure
      ENNReal.ofReal_ne_top) (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_ofReal hpA.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hpA.2)]
theorem twoType_mfMeanCommonVol_eq {pA : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (π : Bool → ℝ → ℝ) :
    mfMeanCommonVol (twoTypeDist pA) (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ
        ps ρ hx0 hα0 hα1 hθ0 hθ1) π =
      sigma0 * (pA * π false 0 + (1 - pA) * π true 0) := by
  rw [mfMeanCommonVol_def, twoType_integral_dist hpA]; simp; ring
private def twoTypeZetaSup (f : ℝ → ℝ) : ℝ :=
  |f 0| + |f 2| + |f 1| + |f 0.5| + |f (-0.5)| + |f (-1)| + |f (-2)|
private lemma twoType_comp_zeta_measurable_ei (ps ρ ec : ℝ) (f : ℝ → ℝ) :
    Measurable (fun ei : ℝ × unitInterval ↦ f (twoTypeZeta ps ρ (ec, ei))) :=
  (twoType_measurable_comp_zeta ps ρ f).comp (measurable_const.prodMk measurable_id)
private lemma twoType_comp_zeta_measurable_prod (ps ρ : Bool → ℝ) (ec : ℝ) (f : Bool → ℝ → ℝ) :
    Measurable (fun q : Bool × (ℝ × unitInterval) ↦
      f q.1 (twoTypeZeta (ps q.1) (ρ q.1) (ec, q.2))) := by
  rw [show (fun q : Bool × (ℝ × unitInterval) ↦ f q.1 (twoTypeZeta (ps q.1) (ρ q.1) (ec, q.2)))
      = fun q ↦ if q.1 then f true (twoTypeZeta (ps true) (ρ true) (ec, q.2))
        else f false (twoTypeZeta (ps false) (ρ false) (ec, q.2)) from by
    ext ⟨t, _⟩; cases t <;> rfl]
  exact .ite (measurable_fst (measurableSet_singleton true))
    ((twoType_comp_zeta_measurable_ei _ _ _ _).comp measurable_snd)
    ((twoType_comp_zeta_measurable_ei _ _ _ _).comp measurable_snd)
private lemma twoType_comp_zeta_bound (ps ρ ec : ℝ) (f : ℝ → ℝ) (ei : ℝ × unitInterval) :
    ‖f (twoTypeZeta ps ρ (ec, ei))‖ ≤ twoTypeZetaSup f := by
  have hm := twoTypeZeta_mem_signals ps ρ (ec, ei); have ha x := abs_nonneg (f x)
  rw [Finset.mem_coe, twoTypeSignals, Finset.mem_insert, mem_twoTypeNonzeroSignals_iff] at hm
  rcases hm with h | h | h | h | h | h | h <;> simp only [h, twoTypeZetaSup, Real.norm_eq_abs] <;>
    linarith [ha 0, ha 2, ha 1, ha 0.5, ha (-0.5), ha (-1), ha (-2)]
private lemma twoType_integrable_comp_zeta_ei1 (ρ ec : ℝ) (f : ℝ → ℝ) :
    Integrable (fun ei1 : ℝ ↦ f (twoTypeZeta 1 ρ (ec, (ei1, 0)))) twoTypeNuC :=
  .of_bound ((twoType_comp_zeta_measurable_ei 1 ρ ec f).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (twoTypeZetaSup f)
    (Eventually.of_forall fun ei1 ↦ twoType_comp_zeta_bound 1 ρ ec f (ei1, 0))
theorem twoType_integral_ei_eq {ps : ℝ} (hps : ps ∈ Set.Icc (0 : ℝ) 1) (ρ ec : ℝ) (f : ℝ → ℝ) :
    ∫ ei : ℝ × unitInterval, f (twoTypeZeta ps ρ (ec, ei)) ∂twoTypeNuI =
      (1 - ps) * f 0 + ps * ∫ ei1 : ℝ, f (twoTypeZeta 1 ρ (ec, (ei1, 0))) ∂twoTypeNuC := by
  let A : Set unitInterval := {u : unitInterval | (u : ℝ) ∈ Set.Icc 0 ps}
  have hA := measurableSet_unitInterval_Icc ps
  have hinner (ei1 : ℝ) : ∫ ei2 : unitInterval, f (twoTypeZeta ps ρ (ec, (ei1, ei2))) ∂volume =
      ps * f (twoTypeZeta 1 ρ (ec, (ei1, 0))) + (1 - ps) * f 0 := by
    rw [show (fun ei2 : unitInterval ↦ f (twoTypeZeta ps ρ (ec, (ei1, ei2)))) = fun ei2 ↦
        A.indicator (fun _ ↦ f (twoTypeZeta 1 ρ (ec, (ei1, 0)))) ei2 +
        Aᶜ.indicator (fun _ ↦ f 0) ei2 from funext fun ei2 ↦ by
      by_cases hmem : ei2 ∈ A <;> simp [hmem, twoTypeZeta_def,
        show (ei2 : ℝ) ∈ Set.Icc 0 ps ↔ ei2 ∈ A from Iff.rfl],
      integral_add ((integrable_const _).indicator hA) ((integrable_const _).indicator hA.compl),
      integral_indicator hA, integral_indicator hA.compl, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, Measure.real_def, Measure.real_def, unitInterval_volume_mem_Icc
        hps, show Aᶜ = {u : unitInterval | (u : ℝ) ∉ Set.Icc 0 ps} from rfl,
      unitInterval_volume_notMem_Icc hps, ENNReal.toReal_ofReal hps.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hps.2)]
  rw [twoTypeNuI_def, ← twoTypeNuC_def, integral_prod _ (by
    simpa [twoTypeNuI_def, ← twoTypeNuC_def] using Integrable.of_bound
      (twoType_comp_zeta_measurable_ei ps ρ ec f).aestronglyMeasurable (twoTypeZetaSup f)
      (Eventually.of_forall (twoType_comp_zeta_bound ps ρ ec f)))]
  simp_rw [hinner]
  rw [integral_add ((twoType_integrable_comp_zeta_ei1 ρ ec f).const_mul ps) (integrable_const _),
    integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_smul]; ring
theorem twoType_integral_ei1_eq_signals {ρ : ℝ} (hρ : |ρ| < 1) (ec : ℝ) (f : ℝ → ℝ) :
    ∫ ei1 : ℝ, f (twoTypeZeta 1 ρ (ec, (ei1, 0))) ∂twoTypeNuC =
      ∑ z ∈ twoTypeNonzeroSignals, f z * twoTypeNuC.real (twoTypeCondOpenI ρ z ec) := by
  have := twoTypeNuC_nullSingleton
  have hs_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hρ])
  have hae : ∀ᵐ ei1 ∂twoTypeNuC, twoTypePerturbedSignal ρ ec ei1 ≠ 0 := by
    rw [ae_iff, show {ei1 : ℝ | ¬twoTypePerturbedSignal ρ ec ei1 ≠ 0} =
        {(-ρ * ec) / Real.sqrt (1 - ρ ^ 2)} from by
      ext ei1; simp only [mem_ofPred_eq, not_not, mem_singleton_iff, twoTypePerturbedSignal_apply]
      exact ⟨fun h ↦ by field_simp [hs_pos.ne']; linarith,
        fun h ↦ by rw [h, mul_div_cancel₀ _ hs_pos.ne']; ring⟩, measure_singleton]
  have hsum_ae : (fun ei1 : ℝ ↦ f (twoTypeZeta 1 ρ (ec, (ei1, 0)))) =ᵐ[twoTypeNuC] fun ei1 ↦
      ∑ z ∈ twoTypeNonzeroSignals, (twoTypeCondI ρ z ec).indicator (fun _ ↦ f z) ei1 := by
    filter_upwards [hae] with ei1 hne
    rcases twoType_mem_partition (twoTypePerturbedSignal ρ ec ei1) with hw0 | ⟨z0, hz0, hw0⟩
    · exact absurd hw0 hne
    · have h01 : ((0 : unitInterval) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hzeta := twoTypeZeta_eq_of_mem_twoTypeI hz0 (e := (ec, (ei1, 0))) h01 hw0
      rw [hzeta, Finset.sum_eq_single z0 (fun z' hz' hne' ↦ indicator_of_notMem (fun h' ↦ hne'
          (((twoType_I_cond_mem_iff hρ hz' (ec, (ei1, 0))).mpr ⟨h01, h'⟩).symm.trans hzeta)) _)
        (fun hnot ↦ absurd hz0 hnot)]
      simp [(twoType_perturbedSignal_mem_twoTypeI_iff hρ hz0).mp hw0]
  rw [integral_congr_ae hsum_ae, MeasureTheory.integral_finsetSum _ fun z _ ↦
    (integrable_const (f z)).indicator (measurableSet_twoTypeCondI ρ z ec)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [integral_indicator (measurableSet_twoTypeCondI ρ z ec), setIntegral_const, smul_eq_mul,
    mul_comm, Measure.real_def, Measure.real_def, twoTypeNuC_twoTypeCondI_eq_open]
theorem twoType_mfMeanJump_eq {pA : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hps : ∀ t, ps t ∈ Set.Icc (0 : ℝ) 1) (π : Bool → ℝ → ℝ) (ec : ℝ) :
    mfMeanJump (twoTypeDist pA) twoTypeNuI (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0
        α θ ps ρ hx0 hα0 hα1 hθ0 hθ1) π ec =
      Real.exp (pA * ((1 - ps false) * Real.log (1 + π false 0 * twoTypeEta kappaHat
            sigmaHat (ec, (0, 0))) + ps false * ∫ ei1 : ℝ, Real.log (1 + π false
            (twoTypeZeta 1 (ρ false) (ec, (ei1, 0))) * twoTypeEta kappaHat sigmaHat
            (ec, (0, 0))) ∂twoTypeNuC) +
        (1 - pA) * ((1 - ps true) * Real.log (1 + π true 0 * twoTypeEta kappaHat
            sigmaHat (ec, (0, 0))) + ps true * ∫ ei1 : ℝ, Real.log (1 + π true
            (twoTypeZeta 1 (ρ true) (ec, (ei1, 0))) * twoTypeEta kappaHat sigmaHat
            (ec, (0, 0))) ∂twoTypeNuC)) := by
  have := isProbabilityMeasure_twoTypeDist hpA
  let f (t : Bool) (z : ℝ) : ℝ := Real.log (1 + π t z * twoTypeEta kappaHat sigmaHat (ec, (0, 0)))
  have hg_int : Integrable (fun q : Bool × (ℝ × unitInterval) ↦
      f q.1 (twoTypeZeta (ps q.1) (ρ q.1) (ec, q.2))) ((twoTypeDist pA).prod twoTypeNuI) :=
    .of_bound (twoType_comp_zeta_measurable_prod ps ρ ec f).aestronglyMeasurable
      (∑ t : Bool, twoTypeZetaSup (f t)) (Eventually.of_forall fun ⟨t, ei⟩ ↦
        (twoType_comp_zeta_bound (ps t) (ρ t) ec (f t) ei).trans (Finset.single_le_sum
          (fun b _ ↦ show 0 ≤ twoTypeZetaSup (f b) by dsimp only [twoTypeZetaSup]; positivity)
          (Finset.mem_univ t)))
  rw [mfMeanJump_def, show (fun q : Bool × (ℝ × unitInterval) ↦ _) =
      fun q ↦ f q.1 (twoTypeZeta (ps q.1) (ρ q.1) (ec, q.2)) from funext fun ⟨_, _⟩ ↦ rfl,
    integral_prod _ hg_int, twoType_integral_dist hpA,
    twoType_integral_ei_eq (hps false) (ρ false) ec (f false),
    twoType_integral_ei_eq (hps true) (ρ true) ec (f true)]
theorem twoType_mfMeanJump_eq_sum {pA : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hps : ∀ t, ps t ∈ Set.Icc (0 : ℝ) 1) (hρ : ∀ t, |ρ t| < 1)
    (π : Bool → ℝ → ℝ) (ec : ℝ) :
    mfMeanJump (twoTypeDist pA) twoTypeNuI (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0
        α θ ps ρ hx0 hα0 hα1 hθ0 hθ1) π ec =
      Real.exp (pA * ((1 - ps false) * Real.log (1 + π false 0 * twoTypeEta kappaHat
            sigmaHat (ec, (0, 0))) + ps false * ∑ z ∈ twoTypeNonzeroSignals,
            Real.log (1 + π false z * twoTypeEta kappaHat sigmaHat (ec, (0, 0))) *
              twoTypeNuC.real (twoTypeCondOpenI (ρ false) z ec)) +
        (1 - pA) * ((1 - ps true) * Real.log (1 + π true 0 * twoTypeEta kappaHat
            sigmaHat (ec, (0, 0))) + ps true * ∑ z ∈ twoTypeNonzeroSignals,
            Real.log (1 + π true z * twoTypeEta kappaHat sigmaHat (ec, (0, 0))) *
              twoTypeNuC.real (twoTypeCondOpenI (ρ true) z ec))) := by
  let f (t : Bool) (z : ℝ) : ℝ := Real.log (1 + π t z * twoTypeEta kappaHat sigmaHat (ec, (0, 0)))
  rw [twoType_mfMeanJump_eq hpA hps π ec,
    twoType_integral_ei1_eq_signals (hρ false) ec (f false),
    twoType_integral_ei1_eq_signals (hρ true) ec (f true)]
theorem twoType_mfMeanJump_eq_cdf {pA : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hps : ∀ t, ps t ∈ Set.Icc (0 : ℝ) 1) (hρ : ∀ t, |ρ t| < 1)
    (π : Bool → ℝ → ℝ) (ec : ℝ) :
    let Φ := cdf (gaussianReal 0 1)
    let term (t : Bool) : ℝ :=
      let s := Real.sqrt (1 - (ρ t) ^ 2)
      (1 - ps t) * Real.log (1 + π t 0 * twoTypeEta kappaHat sigmaHat (ec, (0, 0))) +
        ps t * ∑ z ∈ twoTypeNonzeroSignals,
          Real.log (1 + π t z * twoTypeEta kappaHat sigmaHat (ec, (0, 0))) *
            (if z = 2 then 1 - Φ ((1 - ρ t * ec) / s)
             else if z = 1 then Φ ((1 - ρ t * ec) / s) - Φ ((0.5 - ρ t * ec) / s)
             else if z = 0.5 then Φ ((0.5 - ρ t * ec) / s) - Φ ((-ρ t * ec) / s)
             else if z = -0.5 then Φ ((-ρ t * ec) / s) - Φ ((-0.5 - ρ t * ec) / s)
             else if z = -1 then Φ ((-0.5 - ρ t * ec) / s) - Φ ((-1 - ρ t * ec) / s)
             else if z = -2 then Φ ((-1 - ρ t * ec) / s) else 0)
    mfMeanJump (twoTypeDist pA) twoTypeNuI (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0
        α θ ps ρ hx0 hα0 hα1 hθ0 hθ1) π ec =
      Real.exp (pA * term false + (1 - pA) * term true) := by
  rw [twoType_mfMeanJump_eq_sum hpA hps hρ π ec]
  simp only [twoTypeNuC_twoTypeCondOpenI_real_eq_cdf]
private lemma twoType_measurable_condOpenI_real (ρ z : ℝ) :
    Measurable (fun ec : ℝ ↦ twoTypeNuC.real (twoTypeCondOpenI ρ z ec)) := by
  have hm (c : ℝ) : Measurable (fun ec : ℝ ↦
      cdf (gaussianReal 0 1) ((c - ρ * ec) / Real.sqrt (1 - ρ ^ 2))) :=
    (monotone_cdf _).measurable.comp
      ((measurable_const.sub (measurable_const.mul measurable_id)).div_const _)
  have hm0 : Measurable (fun ec : ℝ ↦
      cdf (gaussianReal 0 1) ((-ρ * ec) / Real.sqrt (1 - ρ ^ 2))) := by simpa using hm 0
  simp_rw [twoTypeNuC_twoTypeCondOpenI_real_eq_cdf]
  split_ifs <;> first
    | exact measurable_const.sub (hm 1) | exact (hm 1).sub (hm 0.5)
    | exact (hm 0.5).sub hm0 | exact hm0.sub (hm (-0.5)) | exact (hm (-0.5)).sub (hm (-1))
    | exact hm (-1) | exact measurable_const
private lemma twoType_measurable_mfMeanJump {pA : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hps : ∀ t, ps t ∈ Set.Icc (0 : ℝ) 1) (hρ : ∀ t, |ρ t| < 1) (π : Bool → ℝ → ℝ) :
    Measurable (mfMeanJump (twoTypeDist pA) twoTypeNuI (twoTypeParam r kappa sigma0 kappaHat
      sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1) π) := by
  have hm_eta : Measurable (fun ec : ℝ ↦ twoTypeEta kappaHat sigmaHat (ec, (0, 0))) :=
    (measurable_twoTypeEta kappaHat sigmaHat).comp (measurable_id.prodMk measurable_const)
  let term (t : Bool) (ec : ℝ) : ℝ :=
    (1 - ps t) * Real.log (1 + π t 0 * twoTypeEta kappaHat sigmaHat (ec, (0, 0))) +
      ps t * ∑ z ∈ twoTypeNonzeroSignals, Real.log (1 + π t z *
        twoTypeEta kappaHat sigmaHat (ec, (0, 0))) * twoTypeNuC.real (twoTypeCondOpenI (ρ t) z ec)
  have hm_term (t : Bool) : Measurable (term t) :=
    (measurable_const.mul ((measurable_const.add (measurable_const.mul hm_eta)).log)).add
      (measurable_const.mul (Finset.measurable_fun_sum _ fun z _ ↦
        ((measurable_const.add (measurable_const.mul hm_eta)).log).mul
          (twoType_measurable_condOpenI_real (ρ t) z)))
  rw [show mfMeanJump (twoTypeDist pA) twoTypeNuI _ π =
      fun ec ↦ Real.exp (pA * term false ec + (1 - pA) * term true ec) from
    funext fun ec ↦ twoType_mfMeanJump_eq_sum hpA hps hρ π ec]
  exact ((measurable_const.mul (hm_term false)).add
    (measurable_const.mul (hm_term true))).exp
private lemma twoType_rpow_le_one_add {y u q : ℝ} (hy : 0 < y)
    (hmin : min 1 y ≤ u) (hmax : u ≤ max 1 y) : 0 ≤ u ^ q ∧ u ^ q ≤ 1 + y ^ q := by
  have hu : 0 < u := lt_of_lt_of_le (lt_min zero_lt_one hy) hmin
  refine ⟨(Real.rpow_pos_of_pos hu q).le, ?_⟩
  by_cases hq : 0 ≤ q
  · refine (Real.rpow_le_rpow hu.le hmax hq).trans ?_
    rcases le_total 1 y with h | h <;> [simp [max_eq_right h];
      (simp [max_eq_left h]; linarith [(Real.rpow_pos_of_pos hy q).le])]
  · refine (Real.rpow_le_rpow_of_nonpos (lt_min zero_lt_one hy) hmin (not_le.mp hq).le).trans ?_
    rcases le_total 1 y with h | h <;> [
      (simp [min_eq_left h]; linarith [(Real.rpow_pos_of_pos hy q).le]); simp [min_eq_right h]]
private lemma twoType_convex_eta_bounds {a η : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    min 1 (1 + η) ≤ 1 + a * η ∧ 1 + a * η ≤ max 1 (1 + η) :=
  ⟨by nlinarith [min_le_left (1 : ℝ) (1 + η), min_le_right (1 : ℝ) (1 + η), ha.1, ha.2],
   by nlinarith [le_max_left (1 : ℝ) (1 + η), le_max_right (1 : ℝ) (1 + η), ha.1, ha.2]⟩
private lemma twoType_mfMeanJump_mem_Icc {pA : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (π : Bool → ℝ → ℝ) (hπ : ∀ t z, π t z ∈ Set.Icc (0 : ℝ) 1) (ec : ℝ) :
    let Y := 1 + twoTypeEta kappaHat sigmaHat (ec, (0, 0))
    min 1 Y ≤ mfMeanJump (twoTypeDist pA) twoTypeNuI (twoTypeParam r kappa sigma0 kappaHat
        sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1) π ec ∧
      mfMeanJump (twoTypeDist pA) twoTypeNuI (twoTypeParam r kappa sigma0 kappaHat sigmaHat
        hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1) π ec ≤ max 1 Y := by
  have := isProbabilityMeasure_twoTypeDist hpA
  set τ := twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1
  set Y := 1 + twoTypeEta kappaHat sigmaHat (ec, (0, 0))
  have hm_pos : 0 < min 1 Y := lt_min zero_lt_one (by
    simp only [Y, twoTypeEta_apply, add_sub_cancel]; exact Real.exp_pos _)
  let f : Bool → ℝ → ℝ := fun t z ↦ Real.log (1 + π t z * (Y - 1))
  let g : Bool × (ℝ × unitInterval) → ℝ :=
    fun q ↦ Real.log (1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2))
  have hbounds (q : Bool × (ℝ × unitInterval)) :
      Real.log (min 1 Y) ≤ g q ∧ g q ≤ Real.log (max 1 Y) := by
    have hcb := twoType_convex_eta_bounds (η := Y - 1) (hπ q.1 ((τ q.1).ζ (ec, q.2)))
    rw [add_sub_cancel, ← show (τ q.1).η (ec, q.2) = Y - 1 by simp [τ, Y]] at hcb
    exact ⟨Real.log_le_log hm_pos hcb.1, Real.log_le_log (lt_of_lt_of_le hm_pos hcb.1) hcb.2⟩
  let M := max |Real.log (min 1 Y)| |Real.log (max 1 Y)|
  have hg_int : Integrable g ((twoTypeDist pA).prod twoTypeNuI) := .of_bound
    (((show g = fun q : Bool × (ℝ × unitInterval) ↦ f q.1 (twoTypeZeta (ps q.1) (ρ q.1) (ec, q.2))
      from by ext ⟨t, ei⟩; simp [f, g, τ, Y]) ▸ twoType_comp_zeta_measurable_prod ps ρ ec
        f).aestronglyMeasurable) M (Eventually.of_forall fun q ↦ Real.norm_eq_abs (g q) ▸
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans <| (neg_abs_le _).trans (hbounds q).1,
        (hbounds q).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩)
  rw [mfMeanJump_def]; refine ⟨(Real.exp_log hm_pos).symm.trans_le (Real.exp_le_exp.mpr ?_),
    (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (lt_max_of_lt_left zero_lt_one))⟩
  · simpa [integral_const] using integral_mono (integrable_const _) hg_int fun q ↦ (hbounds q).1
  · simpa [integral_const] using integral_mono hg_int (integrable_const _) fun q ↦ (hbounds q).2
private lemma twoType_measurable_utility_integrand {pA : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hps : ∀ t, ps t ∈ Set.Icc (0 : ℝ) 1) (hρ : ∀ t, |ρ t| < 1) (t : Bool) (φ : ℝ)
    (π : Bool → ℝ → ℝ) :
    Measurable (fun ec : ℝ ↦ ((1 + φ * twoTypeEta kappaHat sigmaHat (ec, (0, 0))) ^ (1 - α t) *
      (mfMeanJump (twoTypeDist pA) twoTypeNuI (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0
        x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1) π ec) ^ (-θ t * (1 - α t)) - 1) / (1 - α t)) :=
  ((((measurable_const.add (measurable_const.mul ((measurable_twoTypeEta kappaHat sigmaHat).comp
    (measurable_id.prodMk measurable_const)))).pow_const _).mul
    ((twoType_measurable_mfMeanJump hpA hps hρ π).pow_const _)).sub measurable_const).div_const _
theorem twoType_integrable_utility_integrand {pA : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hps : ∀ t, ps t ∈ Set.Icc (0 : ℝ) 1) (hρ : ∀ t, |ρ t| < 1) (t : Bool) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (π : Bool → ℝ → ℝ) (hπ : ∀ t' z', π t' z' ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ec : ℝ ↦ ((1 + φ * twoTypeEta kappaHat sigmaHat (ec, (0, 0))) ^ (1 - α t) *
      (mfMeanJump (twoTypeDist pA) twoTypeNuI (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0
        x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1) π ec) ^ (-θ t * (1 - α t)) - 1) / (1 - α t))
      twoTypeNuC := by
  let E (ec : ℝ) : ℝ := 1 + twoTypeEta kappaHat sigmaHat (ec, (0, 0))
  have hint_pow (q : ℝ) : Integrable (fun ec : ℝ ↦ E ec ^ q) twoTypeNuC := by
    rw [show (fun ec : ℝ ↦ E ec ^ q) = fun ec ↦ Real.exp (q * (kappaHat - (1 / 2 : ℝ) *
          sigmaHat ^ 2)) * Real.exp ((q * sigmaHat) * ec) from funext fun ec ↦
        congrFun (twoTypeEta_rpow_eq kappaHat sigmaHat q) (ec, (0, 0)), twoTypeNuC_def]
    exact (integrable_exp_mul_gaussianReal (q * sigmaHat)).const_mul _
  have hB : Integrable (fun ec ↦ |(1 - α t)⁻¹| * (2 + E ec ^ (1 - α t) +
      E ec ^ (-θ t * (1 - α t)) + E ec ^ (1 - α t + -θ t * (1 - α t)))) twoTypeNuC :=
    ((((integrable_const (2 : ℝ)).add (hint_pow (1 - α t))).add
      (hint_pow (-θ t * (1 - α t)))).add (hint_pow (1 - α t + -θ t * (1 - α t)))).const_mul _
  refine hB.mono (twoType_measurable_utility_integrand hpA hps hρ t φ π).aestronglyMeasurable
    (Eventually.of_forall fun ec ↦ ?_)
  set Y := E ec
  have hY : 0 < Y := by simp only [Y, E, twoTypeEta_apply, add_sub_cancel]; exact Real.exp_pos _
  have hcb1 := twoType_convex_eta_bounds (η := Y - 1) hφ; rw [add_sub_cancel] at hcb1
  have hb1 := twoType_rpow_le_one_add hY hcb1.1 hcb1.2 (q := 1 - α t)
  have hcb2 := twoType_mfMeanJump_mem_Icc (r := r) (kappa := kappa) (sigma0 := sigma0)
    (kappaHat := kappaHat) (sigmaHat := sigmaHat) (hσ0 := hσ0) (x0 := x0) (α := α) (θ := θ)
    (ps := ps) (ρ := ρ) (hx0 := hx0) (hα0 := hα0) (hα1 := hα1) (hθ0 := hθ0) (hθ1 := hθ1)
    hpA π hπ ec
  have hb2 := twoType_rpow_le_one_add hY hcb2.1 hcb2.2 (q := -θ t * (1 - α t))
  have hprod := mul_le_mul hb1.2 hb2.2 hb2.1 (by positivity)
  rw [add_mul, mul_add, mul_add, mul_one, one_mul, ← Real.rpow_add hY] at hprod
  rw [div_eq_inv_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    show twoTypeEta kappaHat sigmaHat (ec, (0, 0)) = Y - 1 by simp [Y, E]]
  change _ ≤ |(|(1 - α t)⁻¹| * (2 + Y ^ (1 - α t) + Y ^ (-θ t * (1 - α t)) +
    Y ^ (1 - α t + -θ t * (1 - α t))))|
  refine (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [mul_nonneg hb1.1 hb2.1,
      (Real.rpow_pos_of_pos hY (1 - α t)).le, (Real.rpow_pos_of_pos hY (-θ t * (1 - α t))).le,
      (Real.rpow_pos_of_pos hY (1 - α t + -θ t * (1 - α t))).le], by linarith⟩)
    (abs_nonneg _)).trans (le_abs_self _)
private lemma twoType_utility_integrand_eq (pA : ℝ) (t : Bool) (φ : ℝ)
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (π : Bool → ℝ → ℝ) (e : ℝ × (ℝ × unitInterval)) :
    let τ := twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1
    let M := mfMeanJump (twoTypeDist pA) twoTypeNuI τ π
    relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (M e.1) -
        relUtilityReal (τ t).α (τ t).θ 1 1 =
      ((1 + φ * twoTypeEta kappaHat sigmaHat (e.1, (0, 0))) ^ (1 - α t) *
        (M e.1) ^ (-θ t * (1 - α t)) - 1) / (1 - α t) := by
  set τ := twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1
  simp only [τ, twoTypeParam_apply, twoTypeInvestorType_α, twoTypeInvestorType_θ,
    twoTypeInvestorType_η]
  rw [relUtilityReal_eq_rpow_mul_one_sub, twoTypeEta_const_snd (ei := e.2) (ei' := (0, 0))]
  have h1 : 0 ≤ 1 + φ * twoTypeEta kappaHat sigmaHat (e.1, (0, 0)) :=
    (lt_min zero_lt_one (by linarith [twoTypeEta_gt_neg_one kappaHat sigmaHat (e.1, (0, 0))])
      ).le.trans (twoType_convex_eta_bounds
        (η := twoTypeEta kappaHat sigmaHat (e.1, (0, 0))) hφ).1
  have hM0 : 0 ≤ mfMeanJump (twoTypeDist pA) twoTypeNuI τ π e.1 := by
    rw [mfMeanJump_def]; exact (Real.exp_pos _).le
  rw [Real.mul_rpow h1 (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hM0]
theorem twoType_zeroSignal_utility_integral_eq (lam : ℝ≥0) {pA : ℝ}
    (hps : ∀ t, ps t ∈ Set.Icc (0 : ℝ) 1) (hρ : ∀ t, |ρ t| < 1) (t : Bool) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (π : Bool → ℝ → ℝ) :
    let τ := twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1
    ∫ e in {e : ℝ × (ℝ × unitInterval) | (τ t).ζ e = 0},
        (relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mfMeanJump (twoTypeDist pA)
          twoTypeNuI τ π e.1) - relUtilityReal (τ t).α (τ t).θ 1 1) ∂(twoTypeNu lam) =
      (lam : ℝ) * (1 - ps t) * ∫ ec : ℝ,
        ((1 + φ * twoTypeEta kappaHat sigmaHat (ec, (0, 0))) ^ (1 - α t) * (mfMeanJump
          (twoTypeDist pA) twoTypeNuI τ π ec) ^ (-θ t * (1 - α t)) - 1) /
          (1 - α t) ∂twoTypeNuC := by
  dsimp only
  set τ := twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ
    hx0 hα0 hα1 hθ0 hθ1
  let F : ℝ → ℝ := fun ec ↦ ((1 + φ * twoTypeEta kappaHat sigmaHat (ec, (0, 0))) ^ (1 - α t) *
    (mfMeanJump (twoTypeDist pA) twoTypeNuI τ π ec) ^ (-θ t * (1 - α t)) - 1) / (1 - α t)
  rw [show (fun e : ℝ × (ℝ × unitInterval) ↦ _) = fun e ↦ F e.1 from
    funext fun e ↦ twoType_utility_integrand_eq pA t φ hφ π e]
  have hae_set : {e : ℝ × (ℝ × unitInterval) | (τ t).ζ e = 0} =ᵐ[twoTypeNu lam]
      (Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ
        {u : unitInterval | (u : ℝ) ∉ Set.Icc 0 (ps t)}) := by
    filter_upwards [compl_mem_ae_iff.mpr (twoTypeNu_perturbedSignal_eq_zero lam (hρ t).le)]
      with e he
    suffices twoTypeZeta (ps t) (ρ t) e = 0 ↔ (e.2.2 : ℝ) ∉ Set.Icc 0 (ps t) by simpa [τ]
    refine ⟨fun hz0 hmem ↦ ?_, fun hnot ↦ by rw [twoTypeZeta_def]; simp [hnot]⟩
    rcases twoType_mem_partition (twoTypePerturbedSignal (ρ t) e.1 e.2.1) with hw0 | ⟨z, hz, hw⟩
    · exact he hw0
    · exact zero_notMem_twoTypeNonzeroSignals
        ((hz0 ▸ twoTypeZeta_eq_of_mem_twoTypeI hz hmem hw) ▸ hz)
  rw [setIntegral_congr_set hae_set, twoTypeNu_def, Measure.restrict_smul, integral_smul_measure,
    ENNReal.coe_toReal, smul_eq_mul,
    show (fun e : ℝ × (ℝ × unitInterval) ↦ F e.1) = fun e ↦ F e.1 * (1 : ℝ) from by ext; simp,
    setIntegral_prod_mul F (fun _ : ℝ × unitInterval ↦ (1 : ℝ)) Set.univ
      ((Set.univ : Set ℝ) ×ˢ {u : unitInterval | (u : ℝ) ∉ Set.Icc 0 (ps t)}),
    setIntegral_univ, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, twoTypeNuI_def,
    Measure.prod_prod, measure_univ, one_mul, unitInterval_volume_notMem_Icc (hps t),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hps t).2)]
  change (lam : ℝ) * ((∫ x, F x ∂twoTypeNuC) * (1 - ps t)) =
    (lam : ℝ) * (1 - ps t) * ∫ ec, F ec ∂twoTypeNuC; ring
theorem twoType_nonzeroSignal_utility_integral_eq (hlam : 0 < lam) {pA : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hps : ∀ t, ps t ∈ Set.Ioc (0 : ℝ) 1)
    (hρ : ∀ t, |ρ t| < 1) (t : Bool) {z : ℝ} (hz : z ∈ twoTypeNonzeroSignals)
    {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (π : Bool → ℝ → ℝ)
    (hπ : ∀ t' z', π t' z' ∈ Set.Icc (0 : ℝ) 1) :
    let τ := twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1
    ∫ e in {e : ℝ × (ℝ × unitInterval) | (τ t).ζ e = z}, (relUtilityReal (τ t).α (τ t).θ
        (1 + φ * (τ t).η e) (mfMeanJump (twoTypeDist pA) twoTypeNuI τ π e.1) -
        relUtilityReal (τ t).α (τ t).θ 1 1) ∂(mfTypeKernel (twoTypeNu lam) τ hη hζ (t, z)) =
      ∫ ec : ℝ, (((1 + φ * twoTypeEta kappaHat sigmaHat (ec, (0, 0))) ^ (1 - α t) * (mfMeanJump
          (twoTypeDist pA) twoTypeNuI τ π ec) ^ (-θ t * (1 - α t)) - 1) / (1 - α t)) *
        (twoTypeNuC.real (twoTypeCondOpenI (ρ t) z ec) / twoTypeNuC.real (twoTypeI z))
        ∂twoTypeNuC := by
  dsimp only
  set τ := twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1
  let F : ℝ → ℝ := fun ec ↦ ((1 + φ * twoTypeEta kappaHat sigmaHat (ec, (0, 0))) ^ (1 - α t) *
    (mfMeanJump (twoTypeDist pA) twoTypeNuI τ π ec) ^ (-θ t * (1 - α t)) - 1) / (1 - α t)
  rw [show (fun e : ℝ × (ℝ × unitInterval) ↦ _) = fun e ↦ F e.1 from
    funext fun e ↦ twoType_utility_integrand_eq pA t φ hφ π e]
  have hps_cc : ∀ i, ps i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨(hps i).1.le, (hps i).2⟩
  have hres_eq : (mfTypeKernel (twoTypeNu lam) τ hη hζ (t, z)).restrict
      {e : ℝ × (ℝ × unitInterval) | (τ t).ζ e = z} =
      mfTypeKernel (twoTypeNu lam) τ hη hζ (t, z) := by
    have hset : {e : ℝ × (ℝ × unitInterval) | (τ t).ζ e = z} = {e | (e.2.2 : ℝ) ∈ Set.Icc 0 (ps t)
        ∧ twoTypePerturbedSignal (ρ t) e.1 e.2.1 ∈ twoTypeI z} := by
      ext e; simp [τ, twoTypeZeta_eq_iff_mem_twoTypeI hz e]
    rw [twoType_mfTypeKernel_eq_atom hlam hps (fun i ↦ (hρ i).le) t hz, Measure.restrict_smul,
      hset, Measure.restrict_restrict
        (hset ▸ (measurable_twoTypeZeta _ _) (measurableSet_singleton z)), inter_self]
  change ∫ e, F e.1 ∂((mfTypeKernel (twoTypeNu lam) τ hη hζ (t, z)).restrict _) = _
  rw [hres_eq, twoType_integral_mfTypeKernel_eq_prod (hη := hη) (hζ := hζ) hlam hps
    (fun i ↦ (hρ i).le) t hz (g := fun p : ℝ × ℝ ↦ F p.1)
    ((twoType_measurable_utility_integrand hpA hps_cc hρ t φ π).comp measurable_fst)]
  let Sz : Set (ℝ × ℝ) := {p : ℝ × ℝ | twoTypePerturbedSignal (ρ t) p.1 p.2 ∈ twoTypeI z}
  have hSz : MeasurableSet Sz :=
    (measurable_twoTypePerturbedSignal (ρ t)) (measurableSet_twoTypeI z)
  have hind_eq : Sz.indicator (fun p : ℝ × ℝ ↦ F p.1) =
      fun p : ℝ × ℝ ↦ (twoTypeCondI (ρ t) z p.1).indicator (fun _ ↦ F p.1) p.2 := by
    classical
    ext ⟨ec, ei1⟩; dsimp only [Sz]; rw [indicator_apply, indicator_apply]
    exact if_congr (twoType_perturbedSignal_mem_twoTypeI_iff (hρ t) hz) rfl rfl
  change (twoTypeNuC.real (twoTypeI z))⁻¹ * ∫ p in Sz, F p.1 ∂(twoTypeNuC.prod twoTypeNuC) = _
  rw [← integral_indicator hSz, hind_eq, integral_prod _ (hind_eq ▸
    ((twoType_integrable_utility_integrand hpA hps_cc hρ t hφ π hπ).comp_fst twoTypeNuC).indicator
      hSz)]
  dsimp only; simp_rw [integral_indicator (measurableSet_twoTypeCondI _ _ _), setIntegral_const,
    smul_eq_mul, Measure.real_def, twoTypeNuC_twoTypeCondI_eq_open, ← Measure.real_def]
  rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ec ↦ by ring)

end TwoTypeModelAPI

/-! ### 6. Section 4.2 Benchmark Environments and Certainty Equivalent Identity -/

/-- Reference homogeneous two-type benchmark environment `\mathtt{T}^{\mathrm{ref}}`
(`main.tex` L1274–1278), with `r = 0`, `κ = 0.08`, `σ₀ = 0.3`, `κ̂ = 0`, `σ̂ = 0.1`,
`α = 2`, `x₀ = 1`, `p_s = 0.5`, `ρ = 0.5`, `θ = 1`. -/
def twoTypeBenchmarkRefParam : Bool → InvestorType (ℝ × (ℝ × unitInterval)) :=
  twoTypeParam 0 0.08 0.3 0 0.1 (by norm_num) (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1)
    (fun _ ↦ 0.5) (fun _ ↦ 0.5) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
/-- Alternative two-type benchmark environment `\mathtt{T}^{\mathrm{alt}}` (`main.tex` L1280–1284)
holding Type `A` at `(x_0, p_s, ρ, θ, α) = (1, 0.5, 0.5, 1, 2)` while varying Type `B`
parameters `(p_s^B, ρ^B, θ^B)`. -/
def twoTypeBenchmarkAltParam (psB ρB θB : ℝ) (hθB0 : 0 ≤ θB) (hθB1 : θB ≤ 1) :
    Bool → InvestorType (ℝ × (ℝ × unitInterval)) :=
  twoTypeParam 0 0.08 0.3 0 0.1 (by norm_num) (fun _ ↦ 1) (fun _ ↦ 2)
    (fun t ↦ if t then θB else 1) (fun t ↦ if t then psB else 0.5)
    (fun t ↦ if t then ρB else 0.5) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun t ↦ by cases t <;> [norm_num; exact hθB0])
    (fun t ↦ by cases t <;> [norm_num; exact hθB1])
theorem twoTypeBenchmarkAltParam_ref_eq :
    twoTypeBenchmarkAltParam 0.5 0.5 1 (by norm_num) (by norm_num) =
      twoTypeBenchmarkRefParam := by ext t <;> cases t <;> rfl
theorem twoTypeBenchmarkRef_isMeasurableTypeParam :
    IsMeasurableTypeParam twoTypeBenchmarkRefParam :=
  twoType_isMeasurableTypeParam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
theorem twoTypeBenchmarkAlt_isMeasurableTypeParam (psB ρB θB : ℝ) (hθB0 : 0 ≤ θB)
    (hθB1 : θB ≤ 1) : IsMeasurableTypeParam (twoTypeBenchmarkAltParam psB ρB θB hθB0 hθB1) :=
  twoType_isMeasurableTypeParam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
theorem twoTypeBenchmarkRef_isAdmissibleMFTypeDist :
    IsAdmissibleMFTypeDist (twoTypeDist 0.5) (twoTypeNu 10) twoTypeBenchmarkRefParam
      twoTypeBenchmarkRef_isMeasurableTypeParam.measurable_η
      twoTypeBenchmarkRef_isMeasurableTypeParam.measurable_ζ :=
  twoType_isAdmissibleMFTypeDist (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
theorem twoTypeBenchmarkAlt_isAdmissibleMFTypeDist {pB psB ρB θB : ℝ}
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hpsB : psB ∈ Set.Ico (0 : ℝ) 1) (hρB : |ρB| < 1)
    (hθB0 : 0 ≤ θB) (hθB1 : θB ≤ 1) :
    IsAdmissibleMFTypeDist (twoTypeDist (1 - pB)) (twoTypeNu 10)
      (twoTypeBenchmarkAltParam psB ρB θB hθB0 hθB1)
      (twoTypeBenchmarkAlt_isMeasurableTypeParam psB ρB θB hθB0 hθB1).measurable_η
      (twoTypeBenchmarkAlt_isMeasurableTypeParam psB ρB θB hθB0 hθB1).measurable_ζ :=
  twoType_isAdmissibleMFTypeDist (by norm_num) ⟨sub_nonneg.mpr hpB.2, by linarith [hpB.1]⟩
    (by norm_num) (fun t ↦ by cases t <;> [norm_num; exact hpsB])
    (fun t ↦ by cases t <;> [norm_num; exact hρB])
/-- Certainty equivalent initial capital
`x_0^{\mathtt{A}} = \exp(M_{\mathrm{alt}} - M_{\mathrm{ref}})` for horizon `T = 1`
(`main.tex` L1287–1290). -/
def twoTypeCertEquiv (M_ref M_alt : ℝ) : ℝ := Real.exp (M_alt - M_ref)
theorem twoTypeCertEquiv_def (M_ref M_alt : ℝ) :
    twoTypeCertEquiv M_ref M_alt = Real.exp (M_alt - M_ref) := by rfl
theorem twoTypeCertEquiv_pos (M_ref M_alt : ℝ) :
    0 < twoTypeCertEquiv M_ref M_alt := Real.exp_pos _
/-- General-horizon certainty equivalent utility identity matching `\eqref{eq:value_fct_mf}`
(`main.tex` L993) at `x_0 = \exp(T (M_{\mathrm{alt}} - M_{\mathrm{ref}}))` and `\bar{x}_0 = 1`. -/
theorem twoTypeCertEquiv_horizon_utility_eq (α θ r T M_ref M_alt : ℝ) :
    relUtilityReal α θ (Real.exp (T * (M_alt - M_ref))) 1 *
        Real.exp (T * (1 - α) * (r + M_ref)) =
      relUtilityReal α θ 1 1 * Real.exp (T * (1 - α) * (r + M_alt)) := by
  simp only [relUtilityReal_apply, Real.one_rpow, mul_one, ← Real.exp_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, ← Real.exp_add]; congr 2; ring
/-- Section 4.2 certainty equivalent identity at `T = 1` (`main.tex` L1287–1290) using `r + M`
from `\eqref{eq:value_fct_mf}` (`main.tex` L993). -/
theorem twoTypeCertEquiv_utility_eq (α θ r M_ref M_alt : ℝ) :
    relUtilityReal α θ (twoTypeCertEquiv M_ref M_alt) 1 * Real.exp ((1 - α) * (r + M_ref)) =
      relUtilityReal α θ 1 1 * Real.exp ((1 - α) * (r + M_alt)) := by
  simpa [twoTypeCertEquiv_def] using twoTypeCertEquiv_horizon_utility_eq α θ r 1 M_ref M_alt
/-- Specialization of `twoTypeCertEquiv_utility_eq` to the Section 4.2 standard reference
parameters (`α = 2`, `θ = 1`, `r = 0`, `T = 1`; `main.tex` L1275–1278). -/
theorem twoTypeCertEquiv_utility_eq_zero_r (M_ref M_alt : ℝ) :
    relUtilityReal 2 1 (twoTypeCertEquiv M_ref M_alt) 1 * Real.exp ((1 - 2 : ℝ) * M_ref) =
      relUtilityReal 2 1 1 1 * Real.exp ((1 - 2 : ℝ) * M_alt) := by
  simpa using twoTypeCertEquiv_utility_eq 2 1 0 M_ref M_alt
/-- Uniqueness of the positive certainty-equivalent capital `x_0^{\mathtt{A}} =
\exp(M_{\mathrm{alt}} - M_{\mathrm{ref}})` at `T = 1` when `α ≠ 1` (`main.tex` L993,
L1287–1290). -/
theorem twoTypeCertEquiv_utility_eq_iff {α θ r x0A M_ref M_alt : ℝ} (hx0A : 0 < x0A)
    (hα : α ≠ 1) :
    relUtilityReal α θ x0A 1 * Real.exp ((1 - α) * (r + M_ref)) =
        relUtilityReal α θ 1 1 * Real.exp ((1 - α) * (r + M_alt)) ↔
      x0A = twoTypeCertEquiv M_ref M_alt := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ twoTypeCertEquiv_utility_eq α θ r M_ref M_alt⟩
  rw [← twoTypeCertEquiv_utility_eq α θ r M_ref M_alt] at h
  have hrel := mul_right_cancel₀ (Real.exp_pos _).ne' h
  simp only [relUtilityReal_apply, Real.one_rpow, mul_one] at hrel
  exact Real.log_injOn_pos hx0A (twoTypeCertEquiv_pos M_ref M_alt) (mul_left_cancel₀
    (sub_ne_zero.mpr hα.symm) <| by
      simpa [Real.log_rpow hx0A, Real.log_rpow (twoTypeCertEquiv_pos M_ref M_alt)] using
        congrArg Real.log ((div_left_inj₀ (sub_ne_zero.mpr hα.symm)).mp hrel))

end Papers.arxiv_2503_16039
end
