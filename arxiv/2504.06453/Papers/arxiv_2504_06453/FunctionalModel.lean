module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nino G. Tinio, Mokhtar Z. Alaya, Salim
   Bouzebda, "Bounds in Wasserstein Distance for Locally Stationary Functional Time Series",
   arXiv:2504.06453 (v1), https://arxiv.org/abs/2504.06453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06453.DenominatorOp

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Independence.Integration

/-!
# Infinite-Dimensional $L^2([0, 1])$ Joint Inhabitation of All Locally Stationary FTS Assumptions

Constructs a non-stationary, locally stationary functional regression model on the infinite-
dimensional Hilbert space `L²([0, 1])` (`Lp ℝ 2 unitIntervalMeasure`) with a rank-`2` Karhunen–Loève
Fourier projection semi-metric (`τ₀ = 2 > 1`) and verifies under standard Lean axioms that all
assumptions of the Nadaraya–Watson conditional distribution theory hold simultaneously.

## Main declarations

* `FnModelSpace`, `fnModelEquivLp`, `fnModel_not_finiteDimensional_lp`, `fnModelBasis`,
  `fnModelOrthogWitness_ne_zero`, `dist_fnModelOrthogWitness_zero_eq_zero`.
* `isSymmetricTimeKernel_fnModelTimeKernel`, `isTypeIISpaceKernel_fnModelSpaceKernel`,
  `isLocallyStationaryArray_fnModelCovariate`, `isSmallBallProcess_fnModelStatCovariate`,
  `hasVolumetricSmallBall_fnModelSmallBallPhi`, `isRegularBandwidth_fnModelBandwidth`,
  `isBlockingSeq_fnModelBlockingSeq`.
* `isAdditiveRegression_fnModel`, `isLipschitzCondLaw_fnModel`, `ae_abs_fnModelResponse_le`,
  `fnModelCondLaw_Icc_eq_one`, `isArithmeticBetaMixing_fnModelNoise`,
  `isArithmeticBetaMixing_fnModelResponse`, `isUniformBigOInProbability_fnModel_nwJ_inv`.

## Source correspondence

Corresponds to `wasslsfts.tex` (`arXiv:2504.06453v1`): Sections
2.1–2.3, Section 3.1 Assumptions 1–7, Section 4.1, and Appendix B, Proposition 4
(`\label{lemma: J1 is Op(1)}`).

## Formalization notes

None in this module; all repaired hypotheses in `README.md#formalization-notes` are inhabited.
-/

public section
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2504_06453

/-! ### 1. Infinite-Dimensional `L²([0, 1])` Carrier and Strict KL Semi-Metric -/

private lemma memLp_fourierBasisFn (j : ℕ) : MemLp (fourierBasisFn j) 2 unitIntervalMeasure :=
  MemLp.of_bound (continuous_fourierBasisFn j).measurable.aestronglyMeasurable (√2)
    (Eventually.of_forall fun τ ↦ by rw [Real.norm_eq_abs]; exact abs_fourierBasisFn_le j τ)
private def fnModelEvenMode (n : ℕ) : Lp ℝ 2 unitIntervalMeasure :=
  (memLp_fourierBasisFn (2 * (n + 1))).toLp (fourierBasisFn (2 * (n + 1)))
private lemma inner_fnModelEvenMode (m n : ℕ) :
    ⟪fnModelEvenMode m, fnModelEvenMode n⟫ = if m = n then (1 : ℝ) else 0 := by
  have hm_ae := (memLp_fourierBasisFn (2 * (m + 1))).coeFn_toLp
  have hn_ae := (memLp_fourierBasisFn (2 * (n + 1))).coeFn_toLp
  have hodd : ∀ k : ℕ, ¬ Odd (2 * (k + 1)) := fun k ↦ Nat.not_odd_iff_even.mpr ⟨k + 1, by ring⟩
  rw [L2.inner_def, show (∫ τ, ⟪fnModelEvenMode m τ, fnModelEvenMode n τ⟫ ∂unitIntervalMeasure) =
      ∫ τ in Set.Icc (0 : ℝ) 1,
        fourierBasisFn (2 * (m + 1)) τ * fourierBasisFn (2 * (n + 1)) τ from
    integral_congr_ae (hm_ae.mp (hn_ae.mono fun τ hn hm ↦ by
      simp only [fnModelEvenMode] at hm hn ⊢
      rw [hm, hn, RCLike.inner_apply, conj_trivial, mul_comm]))]
  split_ifs with hmn
  · subst hmn; simpa only [sq] using integral_fourierBasisFn_sq_eq_one (j := 2 * (m + 1)) (by omega)
  · exact integral_fourierBasisFn_mul_eq_zero_of_same_parity (by omega) (by omega) (by omega)
      (by simp [hodd])

/-- `Lp ℝ 2 unitIntervalMeasure` (`L²([0, 1])`) is infinite-dimensional over `ℝ`. -/
theorem fnModel_not_finiteDimensional_lp :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 unitIntervalMeasure) := fun _ ↦ by
  have horth : Orthonormal ℝ fnModelEvenMode := orthonormal_iff_ite.mpr inner_fnModelEvenMode
  let k : ℕ := Module.finrank ℝ (Lp ℝ 2 unitIntervalMeasure) + 1
  have hle := (horth.linearIndependent.comp (fun i : Fin k ↦ i.1)
    Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega
/-- Even cosine Fourier mode `fourierBasisFn 2` as a unit vector in `L²([0, 1])`. -/
def fnModelMode2 : Lp ℝ 2 unitIntervalMeasure := fnModelEvenMode 0
/-- Even cosine Fourier mode `fourierBasisFn 4` as a unit vector in `L²([0, 1])`. -/
def fnModelMode4 : Lp ℝ 2 unitIntervalMeasure := fnModelEvenMode 1
/-- Even cosine Fourier mode `fourierBasisFn 6` in `L²([0, 1])`, orthogonal to modes `2` and `4`. -/
def fnModelMode6 : Lp ℝ 2 unitIntervalMeasure := fnModelEvenMode 2
/-- Two-element orthonormal Karhunen–Loève basis `![fnModelMode2, fnModelMode4]` in `L²([0, 1])`. -/
def fnModelBasis : Fin 2 → Lp ℝ 2 unitIntervalMeasure := ![fnModelMode2, fnModelMode4]
@[simp, grind =] theorem fnModelBasis_zero : fnModelBasis 0 = fnModelMode2 := by rfl
@[simp, grind =] theorem fnModelBasis_one : fnModelBasis 1 = fnModelMode4 := by rfl
/-- Functional covariate carrier wrapping `L²([0, 1])` with KL projection semi-metric. -/
@[ext] structure FnModelSpace : Type where
  /-- Underlying `L²([0, 1])` equivalence class. -/
  toLp : Lp ℝ 2 unitIntervalMeasure
/-- Zero element of `FnModelSpace`. -/
instance instZeroFnModelSpace : Zero FnModelSpace := ⟨⟨0⟩⟩
@[simp, grind =] theorem fnModelSpace_zero_toLp : (0 : FnModelSpace).toLp = 0 := by rfl
/-- Canonical bijection between `FnModelSpace` and `Lp ℝ 2 unitIntervalMeasure`. -/
def fnModelEquivLp : FnModelSpace ≃ Lp ℝ 2 unitIntervalMeasure :=
  ⟨FnModelSpace.toLp, FnModelSpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Rank-`2` Karhunen–Loève projection `PseudoMetricSpace` structure on `FnModelSpace`. -/
instance instPseudoMetricSpaceFnModelSpace : PseudoMetricSpace FnModelSpace :=
  PseudoMetricSpace.induced FnModelSpace.toLp (klProjPseudoMetric fnModelBasis)
/-- Borel measurable space on `FnModelSpace` generated by its Karhunen–Loève semi-metric. -/
instance instMeasurableSpaceFnModelSpace : MeasurableSpace FnModelSpace := borel FnModelSpace
/-- `FnModelSpace` is a `BorelSpace` (providing `OpensMeasurableSpace FnModelSpace`). -/
instance instBorelSpaceFnModelSpace : BorelSpace FnModelSpace := ⟨rfl⟩
/-- Distance in `FnModelSpace` equals `klProjDist fnModelBasis` on underlying `L²` elements. -/
theorem fnModelSpace_dist_def (x y : FnModelSpace) :
    dist x y = klProjDist fnModelBasis x.toLp y.toLp := by rfl
private lemma klCoordMap_fnModelBasis_apply (f : Lp ℝ 2 unitIntervalMeasure) (i : Fin 2) :
    klCoordMap fnModelBasis f i = ⟪f, fnModelBasis i⟫ := rfl
private lemma fnModelSpace_dist_sq (x y : FnModelSpace) :
    dist x y = √((klCoordMap fnModelBasis x.toLp 0 - klCoordMap fnModelBasis y.toLp 0) ^ 2 +
      (klCoordMap fnModelBasis x.toLp 1 - klCoordMap fnModelBasis y.toLp 1) ^ 2) := by
  rw [fnModelSpace_dist_def, klProjDist_def, Fin.sum_univ_two]
  simp only [klCoordMap_fnModelBasis_apply, inner_sub_left]
/-- Nonzero `L²([0, 1])` mode `fourierBasisFn 6` in `FnModelSpace` orthogonal to `fnModelBasis`. -/
def fnModelOrthogWitness : FnModelSpace := ⟨fnModelMode6⟩
/-- `fnModelOrthogWitness` is a nonzero element of `FnModelSpace`. -/
theorem fnModelOrthogWitness_ne_zero : fnModelOrthogWitness ≠ 0 := fun h0 ↦ by
  have hin : ⟪fnModelMode6, fnModelMode6⟫ = (1 : ℝ) := inner_fnModelEvenMode 2 2
  rw [show fnModelMode6 = 0 from congrArg FnModelSpace.toLp h0, inner_zero_left] at hin
  norm_num at hin
/-- `fnModelOrthogWitness` has zero KL projection distance to `0` (strictly non-Hausdorff). -/
theorem dist_fnModelOrthogWitness_zero_eq_zero : dist fnModelOrthogWitness 0 = 0 := by
  rw [fnModelSpace_dist_def, fnModelSpace_zero_toLp]
  refine klProjDist_eq_zero_of_orthog fnModelBasis fun i ↦ ?_
  fin_cases i <;> [exact inner_fnModelEvenMode 2 0; exact inner_fnModelEvenMode 2 1]
/-- Three-mode Fourier embedding `(c₁, c₂, c₃) ↦ c₁ • e₂ + c₂ • e₄ + c₃ • e₆` in `FnModelSpace`. -/
def fnModelEmbed3 (c₁ c₂ c₃ : ℝ) : FnModelSpace :=
  ⟨c₁ • fnModelMode2 + c₂ • fnModelMode4 + c₃ • fnModelMode6⟩
private lemma klCoordMap_fnModelEmbed3_zero (c₁ c₂ c₃ : ℝ) :
    klCoordMap fnModelBasis (fnModelEmbed3 c₁ c₂ c₃).toLp 0 = c₁ := by
  rw [klCoordMap_fnModelBasis_apply, fnModelBasis_zero]; dsimp only [fnModelEmbed3]
  rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
    fnModelMode2, fnModelMode4, fnModelMode6,
    inner_fnModelEvenMode, inner_fnModelEvenMode, inner_fnModelEvenMode]; norm_num
private lemma klCoordMap_fnModelEmbed3_one (c₁ c₂ c₃ : ℝ) :
    klCoordMap fnModelBasis (fnModelEmbed3 c₁ c₂ c₃).toLp 1 = c₂ := by
  rw [klCoordMap_fnModelBasis_apply, fnModelBasis_one]; dsimp only [fnModelEmbed3]
  rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
    fnModelMode2, fnModelMode4, fnModelMode6,
    inner_fnModelEvenMode, inner_fnModelEvenMode, inner_fnModelEvenMode]; norm_num
private lemma dist_fnModelEmbed3_right (x : FnModelSpace) (c₁ c₂ c₃ : ℝ) :
    dist x (fnModelEmbed3 c₁ c₂ c₃) = √((klCoordMap fnModelBasis x.toLp 0 - c₁) ^ 2 +
      (klCoordMap fnModelBasis x.toLp 1 - c₂) ^ 2) := by
  rw [fnModelSpace_dist_sq, klCoordMap_fnModelEmbed3_zero, klCoordMap_fnModelEmbed3_one]
private lemma dist_fnModelEmbed3_same_second (a₁ b₁ c₂ a₃ b₃ : ℝ) :
    dist (fnModelEmbed3 a₁ c₂ a₃) (fnModelEmbed3 b₁ c₂ b₃) = |a₁ - b₁| := by
  rw [dist_fnModelEmbed3_right, klCoordMap_fnModelEmbed3_zero, klCoordMap_fnModelEmbed3_one,
    sub_self]; simpa using Real.sqrt_sq_eq_abs (a₁ - b₁)
private lemma measurable_fnModelEmbed3_triple :
    Measurable fun p : ℝ × ℝ × ℝ ↦ fnModelEmbed3 p.1 p.2.1 p.2.2 := by
  refine Continuous.measurable (Metric.continuous_iff.mpr fun p ε hε ↦
    ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩)
  have h1 : |q.1 - p.1| ≤ ε / 2 := (le_max_left _ _).trans hq.le
  have h2 : |q.2.1 - p.2.1| ≤ ε / 2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hq.le
  rw [dist_fnModelEmbed3_right, klCoordMap_fnModelEmbed3_zero, klCoordMap_fnModelEmbed3_one]
  exact (Real.sqrt_lt' hε).mpr (by nlinarith [abs_le.mp h1, abs_le.mp h2, sq_pos_of_pos hε])
private lemma measurable_fnModelEmbed3_comp {α : Type*} [MeasurableSpace α]
    {g₁ g₂ g₃ : α → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hg₃ : Measurable g₃) :
    Measurable fun a ↦ fnModelEmbed3 (g₁ a) (g₂ a) (g₃ a) := by
  have hEq : (fun a ↦ fnModelEmbed3 (g₁ a) (g₂ a) (g₃ a)) =
      ((fun p : ℝ × ℝ × ℝ ↦ fnModelEmbed3 p.1 p.2.1 p.2.2) ∘ fun a ↦ (g₁ a, g₂ a, g₃ a)) := by
    funext a; dsimp only [Function.comp_apply]
  rw [hEq]; exact measurable_fnModelEmbed3_triple.comp (hg₁.prodMk (hg₂.prodMk hg₃))

/-! ### 2. Concrete Symmetric Time Kernel and Type-II Space Kernel -/

/-- Triangular time kernel `K₁(v) = max 0 (1 - |v|)` supported on `[-1, 1]`. -/
def fnModelTimeKernel (v : ℝ) : ℝ := max 0 (1 - |v|)
@[simp, grind =] theorem fnModelTimeKernel_apply (v : ℝ) :
    fnModelTimeKernel v = max 0 (1 - |v|) := by rfl
private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb]
    exact abs_le.mpr ⟨by linarith [le_abs_self (a - b)], by linarith [le_abs_self (a - b)]⟩
  · rw [max_eq_left ha, max_eq_right hb]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (a - b)], by linarith [neg_le_abs (a - b)]⟩
  · simp [max_eq_left ha, max_eq_left hb]
private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb]
    exact abs_le.mpr ⟨by linarith [le_abs_self (a - b)], by linarith [le_abs_self (a - b)]⟩
  · rw [min_eq_right ha, min_eq_left hb]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (a - b)], by linarith [neg_le_abs (a - b)]⟩
  · simp [min_eq_right ha, min_eq_right hb]

/-- `fnModelTimeKernel` satisfies `IsSymmetricTimeKernel` with `C₁ = 1` and `L₁ = 1`. -/
theorem isSymmetricTimeKernel_fnModelTimeKernel :
    IsSymmetricTimeKernel fnModelTimeKernel 1 1 where
  C₁_pos := zero_lt_one; L₁_nonneg := zero_le_one; nonneg _ := le_max_left 0 _
  symm v := by simp [fnModelTimeKernel_apply]
  support_subset v hv := by rw [fnModelTimeKernel_apply]; exact max_eq_left (by linarith)
  lipschitz v v' := by
    rw [fnModelTimeKernel_apply, fnModelTimeKernel_apply, one_mul]
    refine (abs_max_sub_max_le 0 (1 - |v|) (1 - |v'|)).trans ?_
    rw [show (1 - |v|) - (1 - |v'|) = |v'| - |v| by ring, abs_sub_comm]
    exact abs_abs_sub_abs_le v v'
  integral_eq_one := by
    have hcont : Continuous fnModelTimeKernel := by unfold fnModelTimeKernel; fun_prop
    have hind : (∫ z : ℝ, fnModelTimeKernel z) =
        ∫ z in Set.Icc (-1 : ℝ) 1, fnModelTimeKernel z := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
      · simp [hz]
      · have hgt : 1 < |z| := lt_of_not_ge fun hle ↦ hz (abs_le.mp hle)
        simp [hz, fnModelTimeKernel_apply, max_eq_left (by linarith : 1 - |z| ≤ 0)]
    rw [hind, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
    have hleft : ∫ z in (-1 : ℝ)..0, fnModelTimeKernel z = 1 / 2 := by
      have hc : ∫ z in (-1 : ℝ)..0, fnModelTimeKernel z = ∫ z in (-1 : ℝ)..0, (1 + z) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hz
          rw [fnModelTimeKernel_apply, abs_of_nonpos hz.2, sub_neg_eq_add,
            max_eq_right (by linarith [hz.1])]
      have hd : ∀ z ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 2) (1 + z) z :=
        fun z _ ↦ (hasDerivAt_id' z).add (by simpa using (hasDerivAt_pow 2 z).div_const 2)
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) (-1) 0)]; norm_num
    have hright : ∫ z in (0 : ℝ)..1, fnModelTimeKernel z = 1 / 2 := by
      have hc : ∫ z in (0 : ℝ)..1, fnModelTimeKernel z = ∫ z in (0 : ℝ)..1, (1 - z) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz
          rw [fnModelTimeKernel_apply, abs_of_nonneg hz.1, max_eq_right (by linarith [hz.2])]
      have hd : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - z) z :=
        fun z _ ↦ (hasDerivAt_id' z).sub (by simpa using (hasDerivAt_pow 2 z).div_const 2)
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
    linarith

/-- Linear Type-II spatial kernel `K₂(v) = 2(1 - v)` on `[0, 1]` and `0` elsewhere. -/
def fnModelSpaceKernel (v : ℝ) : ℝ := if v ∈ Set.Icc (0 : ℝ) 1 then 2 * (1 - v) else 0
/-- Constant derivative `-2` of `fnModelSpaceKernel` on `[0, 1]`. -/
def fnModelSpaceKernelDeriv (_ : ℝ) : ℝ := -2
/-- Definitional unfolding of `fnModelSpaceKernel`. -/
theorem fnModelSpaceKernel_def (v : ℝ) :
    fnModelSpaceKernel v = if v ∈ Set.Icc (0 : ℝ) 1 then 2 * (1 - v) else 0 := by rfl
@[simp, grind =] theorem fnModelSpaceKernelDeriv_apply (v : ℝ) :
    fnModelSpaceKernelDeriv v = -2 := by rfl

/-- `fnModelSpaceKernel` satisfies `IsTypeIISpaceKernel` with `C₁' = C₂' = -2` and `L₂ = 2`. -/
theorem isTypeIISpaceKernel_fnModelSpaceKernel :
    IsTypeIISpaceKernel fnModelSpaceKernel fnModelSpaceKernelDeriv (-2) (-2) 2 where
  C₁'_le_C₂' := le_rfl; C₂'_neg := (by norm_num); L₂_nonneg := zero_le_two
  nonneg v := by rw [fnModelSpaceKernel_def]; split_ifs with hv <;> [linarith [hv.2]; exact le_rfl]
  support_subset v hv := by simp [fnModelSpaceKernel_def, hv]
  pos_zero := by simp [fnModelSpaceKernel_def]
  zero_at_one := by simp [fnModelSpaceKernel_def]
  hasDerivWithinAt v hv := by
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ 2 * (1 - x)) (-2) (Set.Icc 0 1) v := by
      simpa using
        (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).const_mul 2).hasDerivWithinAt
    exact hlin.congr (fun x hx ↦ by simp [fnModelSpaceKernel_def, hx])
      (by simp [fnModelSpaceKernel_def, hv])
  deriv_lower _ _ := le_rfl; deriv_upper _ _ := le_rfl
  lipschitz_Icc v hv v' hv' := by
    simp only [fnModelSpaceKernel_def, hv, hv', ↓reduceIte]
    rw [show 2 * (1 - v) - 2 * (1 - v') = -(2 * (v - v')) by ring, abs_neg, abs_mul,
      abs_of_pos zero_lt_two]
  integral_eq_one := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ z in (0 : ℝ)..1, fnModelSpaceKernel z = ∫ z in (0 : ℝ)..1, 2 * (1 - z) :=
      intervalIntegral.integral_congr fun z hz ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hz; simp [fnModelSpaceKernel_def, hz]
    have hd : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ 2 * x - x ^ 2) (2 * (1 - z)) z :=
      fun z _ ↦ ((by simpa using (hasDerivAt_id' z).const_mul 2 :
        HasDerivAt (fun x : ℝ ↦ 2 * x) 2 z).sub (by simpa using hasDerivAt_pow 2 z)).congr_deriv
          (by ring)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num

/-! ### 3. Sample Space, Non-Stationary Functional Array, and Local Stationarity -/

/-- Single-step innovation probability measure `Uniform([0, 1])^4` on `Fin 4 → ℝ`. -/
def fnModelStepMeasure : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ unitIntervalMeasure
/-- `fnModelStepMeasure` is a probability measure on `Fin 4 → ℝ`. -/
instance instIsProbabilityMeasureFnModelStepMeasure :
    IsProbabilityMeasure fnModelStepMeasure := by unfold fnModelStepMeasure; infer_instance
/-- Row sample probability measure `fnModelStepMeasure ^ T` on `Fin T → Fin 4 → ℝ`. -/
def fnModelMeasure (T : ℕ) : Measure (Fin T → Fin 4 → ℝ) := Measure.pi fun _ ↦ fnModelStepMeasure
/-- Every row measure `fnModelMeasure T` is a probability measure. -/
instance instIsProbabilityMeasureFnModelMeasure (T : ℕ) :
    IsProbabilityMeasure (fnModelMeasure T) := by unfold fnModelMeasure; infer_instance
private lemma measurePreserving_eval_fnModelMeasure (T : ℕ) (a : Fin T) :
    MeasurePreserving (Function.eval a) (fnModelMeasure T) fnModelStepMeasure :=
  measurePreserving_eval (μ := fun _ : Fin T ↦ fnModelStepMeasure) a
private lemma measurable_fin4_coord (i : Fin 4) : Measurable fun v : Fin 4 → ℝ ↦ v i :=
  measurable_pi_apply i
private def fnModelCovariateStep (T : ℕ) (a : Fin T) (v : Fin 4 → ℝ) : FnModelSpace :=
  fnModelEmbed3 ((2 * v 0 - 1) + rescaledTime T a / 4 + 1 / (4 * (T : ℝ)))
    (2 * v 1 - 1) (2 * v 2 - 1)
private def fnModelStatStep (u : ℝ) (v : Fin 4 → ℝ) : FnModelSpace :=
  fnModelEmbed3 ((2 * v 0 - 1) + u / 4) (2 * v 1 - 1) (2 * v 2 - 1)
private lemma measurable_fnModelCovariateStep (T : ℕ) (a : Fin T) :
    Measurable (fnModelCovariateStep T a) := measurable_fnModelEmbed3_comp
  ((((measurable_fin4_coord 0).const_mul 2).sub measurable_const).add_const _ |>.add_const _)
  (((measurable_fin4_coord 1).const_mul 2).sub measurable_const)
  (((measurable_fin4_coord 2).const_mul 2).sub measurable_const)
private lemma measurable_fnModelStatStep (u : ℝ) : Measurable (fnModelStatStep u) :=
  measurable_fnModelEmbed3_comp
    ((((measurable_fin4_coord 0).const_mul 2).sub measurable_const).add_const _)
    (((measurable_fin4_coord 1).const_mul 2).sub measurable_const)
    (((measurable_fin4_coord 2).const_mul 2).sub measurable_const)
/-- Non-stationary triangular array of `FnModelSpace`-valued functional covariates. -/
def fnModelCovariate (T : ℕ) (a : Fin T) (ω : Fin T → Fin 4 → ℝ) : FnModelSpace :=
  fnModelCovariateStep T a (ω a)
/-- Stationary local approximation of `fnModelCovariate` frozen at rescaled time `u ∈ ℝ`. -/
def fnModelStatCovariate (u : ℝ) (T : ℕ) (a : Fin T) (ω : Fin T → Fin 4 → ℝ) : FnModelSpace :=
  fnModelStatStep u (ω a)
/-- Constant local-stationarity dominating array `U_{a,T}(u) = 1 / 2`. -/
def fnModelDomVar (_ : ℝ) (T : ℕ) (_ : Fin T) (_ : Fin T → Fin 4 → ℝ) : ℝ := 1 / 2
private lemma measurable_fnModelCovariate (T : ℕ) (a : Fin T) :
    Measurable (fnModelCovariate T a) :=
  (measurable_fnModelCovariateStep T a).comp (measurable_pi_apply a)
private lemma measurable_fnModelStatCovariate (u : ℝ) (T : ℕ) (a : Fin T) :
    Measurable (fnModelStatCovariate u T a) :=
  (measurable_fnModelStatStep u).comp (measurable_pi_apply a)
/-- `fnModelCovariate` is a locally stationary functional array with `ρ = 2 ≥ 1` and `C_U = 1`. -/
theorem isLocallyStationaryArray_fnModelCovariate :
    IsLocallyStationaryArray fnModelCovariate fnModelStatCovariate
      fnModelDomVar fnModelMeasure 2 1 where
  ρ_pos := zero_lt_two; C_U_pos := zero_lt_one; measurable_X := measurable_fnModelCovariate
  measurable_Xstat u _ T t := measurable_fnModelStatCovariate u T t
  aemeasurable_U _ _ _ _ := aemeasurable_const
  U_nonneg _ _ _ _ := Eventually.of_forall fun _ ↦ by norm_num [fnModelDomVar]
  dist_le u _ T t := Eventually.of_forall fun ω ↦ by
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr t.pos
    dsimp only [fnModelCovariate, fnModelStatCovariate, fnModelCovariateStep, fnModelStatStep,
      fnModelDomVar]
    rw [dist_fnModelEmbed3_same_second,
      show ((2 * ω t 0 - 1) + rescaledTime T t / 4 + 1 / (4 * (T : ℝ))) -
          ((2 * ω t 0 - 1) + u / 4) = (rescaledTime T t - u) / 4 + 1 / (4 * (T : ℝ)) by ring]
    calc |(rescaledTime T t - u) / 4 + 1 / (4 * (T : ℝ))|
        ≤ |(rescaledTime T t - u) / 4| + |1 / (4 * (T : ℝ))| := abs_add_le _ _
      _ = |rescaledTime T t - u| / 4 + (1 / (T : ℝ)) / 4 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * (T : ℝ)))]; ring
      _ ≤ (|rescaledTime T t - u| + 1 / (T : ℝ)) * (1 / 2) := by
          linarith [abs_nonneg (rescaledTime T t - u), show (0 : ℝ) ≤ 1 / (T : ℝ) by positivity]
  integrable_rpow_U _ _ _ _ := by dsimp only [fnModelDomVar]; exact integrable_const _
  integral_rpow_U_lt _ _ _ _ := by
    dsimp only [fnModelDomVar]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; norm_num
  identDistrib_Xstat u _ T t s :=
    (Measure.map_map (measurable_fnModelStatStep u) (measurable_pi_apply t)).symm.trans <| by
      rw [(measurePreserving_eval_fnModelMeasure T t).map_eq,
        ← (measurePreserving_eval_fnModelMeasure T s).map_eq]
      exact Measure.map_map (measurable_fnModelStatStep u) (measurable_pi_apply s)
/-- `fnModelCovariate` is strictly separated from its diagonal stationary approximation. -/
theorem dist_fnModelCovariate_stat_pos {T : ℕ} (a : Fin T) (ω : Fin T → Fin 4 → ℝ) :
    dist (fnModelCovariate T a ω) (fnModelStatCovariate (rescaledTime T a) T a ω) =
      1 / (4 * (T : ℝ)) ∧
      0 < dist (fnModelCovariate T a ω) (fnModelStatCovariate (rescaledTime T a) T a ω) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr a.pos
  have heq : dist (fnModelCovariate T a ω) (fnModelStatCovariate (rescaledTime T a) T a ω) =
      1 / (4 * (T : ℝ)) := by
    dsimp only [fnModelCovariate, fnModelStatCovariate, fnModelCovariateStep, fnModelStatStep]
    rw [dist_fnModelEmbed3_same_second,
      show ((2 * ω a 0 - 1) + rescaledTime T a / 4 + 1 / (4 * (T : ℝ))) -
          ((2 * ω a 0 - 1) + rescaledTime T a / 4) = 1 / (4 * (T : ℝ)) by ring,
      abs_of_pos (by positivity)]
  exact ⟨heq, heq ▸ by positivity⟩

/-! ### 4. Small-Ball Probability Bounds on `FnModelSpace` -/

/-- Covariate small-ball evaluation region `Metric.closedBall 0 (1 / 4)` in `FnModelSpace`. -/
def fnModelSmallBallSet : Set FnModelSpace := Metric.closedBall 0 (1 / 4)
/-- Quadratic small-ball volumetric function `φ(h) = h²` (`τ₀ = 2 > 1`). -/
def fnModelSmallBallPhi (h : ℝ) : ℝ := h ^ 2
/-- Constant local density factor `ψ(x) = 1` on `FnModelSpace`. -/
def fnModelSmallBallPsi (_ : FnModelSpace) : ℝ := 1
@[simp, grind =] theorem fnModelSmallBallPhi_apply (h : ℝ) :
    fnModelSmallBallPhi h = h ^ 2 := by rfl
@[simp, grind =] theorem fnModelSmallBallPsi_apply (x : FnModelSpace) :
    fnModelSmallBallPsi x = 1 := by rfl
private lemma unitIntervalMeasure_Icc_of_subset {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitIntervalMeasure (Set.Icc a b) = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb), Real.volume_Icc]
private def fnModelRect (A₀ A₁ : Set ℝ) : Set (Fin 4 → ℝ) :=
  Set.pi Set.univ ![A₀, A₁, Set.univ, Set.univ]
private lemma fnModelMeasure_preimage_rect {T : ℕ} (t : Fin T) (c₀ c₁ r : ℝ)
    (hr : 0 ≤ r) (hc₀_lo : -1 ≤ c₀ - r) (hc₀_hi : c₀ + r ≤ 1)
    (hc₁_lo : -1 ≤ c₁ - r) (hc₁_hi : c₁ + r ≤ 1) :
    (fnModelMeasure T).real ((Function.eval t) ⁻¹'
      fnModelRect (Set.Icc ((c₀ - r + 1) / 2) ((c₀ + r + 1) / 2))
        (Set.Icc ((c₁ - r + 1) / 2) ((c₁ + r + 1) / 2))) = r ^ 2 := by
  set I₀ := Set.Icc ((c₀ - r + 1) / 2) ((c₀ + r + 1) / 2)
  set I₁ := Set.Icc ((c₁ - r + 1) / 2) ((c₁ + r + 1) / 2)
  have hmR : MeasurableSet (fnModelRect I₀ I₁) := MeasurableSet.univ_pi fun i ↦ by
    fin_cases i <;> [exact measurableSet_Icc; exact measurableSet_Icc;
      exact MeasurableSet.univ; exact MeasurableSet.univ]
  have hmap : (fnModelMeasure T) ((Function.eval t) ⁻¹' fnModelRect I₀ I₁) =
      fnModelStepMeasure (fnModelRect I₀ I₁) := by
    rw [← Measure.map_apply (measurable_pi_apply t) hmR,
      (measurePreserving_eval_fnModelMeasure T t).map_eq]
  have hpi : fnModelStepMeasure (fnModelRect I₀ I₁) = ENNReal.ofReal (r ^ 2) := by
    unfold fnModelStepMeasure fnModelRect; rw [Measure.pi_pi, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hI₀ : unitIntervalMeasure I₀ = ENNReal.ofReal r := by
      dsimp only [I₀]; rw [unitIntervalMeasure_Icc_of_subset (by linarith) (by linarith)]
      congr 1; ring
    have hI₁ : unitIntervalMeasure I₁ = ENNReal.ofReal r := by
      dsimp only [I₁]; rw [unitIntervalMeasure_Icc_of_subset (by linarith) (by linarith)]
      congr 1; ring
    rw [hI₀, hI₁, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_mul hr, sq]
  rw [Measure.real, hmap, hpi, ENNReal.toReal_ofReal (sq_nonneg r)]
private lemma abs_klCoord_le_of_mem_fnModelSmallBallSet {x : FnModelSpace}
    (hx : x ∈ fnModelSmallBallSet) :
    |klCoordMap fnModelBasis x.toLp 0| ≤ 1 / 4 ∧ |klCoordMap fnModelBasis x.toLp 1| ≤ 1 / 4 := by
  have hd : dist x 0 ≤ 1 / 4 := Metric.mem_closedBall.mp hx; rw [fnModelSpace_dist_sq] at hd
  simp only [klCoordMap_fnModelBasis_apply, fnModelSpace_zero_toLp, inner_zero_left,
    sub_zero] at hd ⊢
  exact ⟨(Real.sqrt_sq_eq_abs _).symm.le.trans
      ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ⟪x.toLp, fnModelBasis 1⟫])).trans hd),
    (Real.sqrt_sq_eq_abs _).symm.le.trans
      ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ⟪x.toLp, fnModelBasis 0⟫])).trans hd)⟩
/-- `fnModelSmallBallPhi` (`φ(h) = h²`) satisfies `HasVolumetricSmallBall` on `(0, 1/4]` with
`c_φ = 1/3`. -/
theorem hasVolumetricSmallBall_fnModelSmallBallPhi :
    HasVolumetricSmallBall fnModelSmallBallPhi (1 / 4) (1 / 3) where
  c_φ_pos := by norm_num
  integrableOn_φ_scale h _ := Continuous.integrableOn_Icc (by unfold fnModelSmallBallPhi; fun_prop)
  integral_φ_ge h _ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun z ↦ (z ^ 3 / 3) * h ^ 2) ((s * h) ^ 2) s :=
      fun s _ ↦ (((hasDerivAt_pow 3 s).div_const 3).mul_const (h ^ 2)).congr_deriv (by ring)
    simp only [fnModelSmallBallPhi_apply]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; linarith
/-- `fnModelStatCovariate` satisfies `IsSmallBallProcess` with `φ(h) = h²`, `ψ = 1`, `h₀ = 1/4`,
`C_low = 1/2`, and `C_high = 1`. -/
theorem isSmallBallProcess_fnModelStatCovariate :
    IsSmallBallProcess fnModelStatCovariate fnModelMeasure fnModelSmallBallSet
      fnModelSmallBallPhi fnModelSmallBallPsi (1 / 4) (1 / 2) 1 1 1 where
  S_nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  h₀_pos := (by norm_num); C_low_pos := (by norm_num); C_low_le_C_high := (by norm_num)
  ψ_min_pos := zero_lt_one; ψ_min_le_ψ_max := le_rfl; ψ_bounds _ _ := ⟨le_rfl, le_rfl⟩
  φ_pos _ hh := sq_pos_of_pos hh.1
  tendsto_φ_zero := by
    unfold fnModelSmallBallPhi
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  smallBall_lower u hu x hx h hh T t := by
    obtain ⟨hx₀, hx₁⟩ := abs_klCoord_le_of_mem_fnModelSmallBallSet hx; rw [abs_le] at hx₀ hx₁
    let x₀ := klCoordMap fnModelBasis x.toLp 0; let x₁ := klCoordMap fnModelBasis x.toLp 1
    let r := h / √2; have hr_nn : 0 ≤ r := div_nonneg hh.1.le (Real.sqrt_nonneg 2)
    have hr_le : r ≤ 1 / 4 := (div_le_self hh.1.le (Real.one_le_sqrt.mpr one_le_two)).trans hh.2
    have hrect := fnModelMeasure_preimage_rect t (x₀ - u / 4) x₁ r hr_nn
      (by linarith [hx₀.1, hu.2]) (by linarith [hx₀.2, hu.1])
      (by linarith [hx₁.1]) (by linarith [hx₁.2])
    have hsub : (Function.eval t) ⁻¹'
        fnModelRect (Set.Icc ((x₀ - u / 4 - r + 1) / 2) ((x₀ - u / 4 + r + 1) / 2))
          (Set.Icc ((x₁ - r + 1) / 2) ((x₁ + r + 1) / 2)) ⊆
        {ω | dist x (fnModelStatCovariate u T t ω) ≤ h} := fun ω hω ↦ by
      have h0 : ω t 0 ∈ Set.Icc ((x₀ - u / 4 - r + 1) / 2) ((x₀ - u / 4 + r + 1) / 2) :=
        hω 0 (Set.mem_univ _)
      have h1 : ω t 1 ∈ Set.Icc ((x₁ - r + 1) / 2) ((x₁ + r + 1) / 2) := hω 1 (Set.mem_univ _)
      have hr2 : r ^ 2 + r ^ 2 = h ^ 2 := by
        dsimp only [r]; rw [div_pow, Real.sq_sqrt zero_le_two]; ring
      change dist x (fnModelStatStep u (ω t)) ≤ h; rw [fnModelStatStep, dist_fnModelEmbed3_right]
      exact Real.sqrt_le_iff.mpr ⟨hh.1.le, by nlinarith [h0.1, h0.2, h1.1, h1.2, hr_nn, hr2]⟩
    have hr_val : (1 / 2) * fnModelSmallBallPhi h * fnModelSmallBallPsi x = r ^ 2 := by
      dsimp only [r, fnModelSmallBallPhi, fnModelSmallBallPsi]
      rw [div_pow, Real.sq_sqrt zero_le_two]; ring
    rw [hr_val, ← hrect]; exact measureReal_mono hsub
  smallBall_upper u hu x hx h hh T t := by
    obtain ⟨hx₀, hx₁⟩ := abs_klCoord_le_of_mem_fnModelSmallBallSet hx; rw [abs_le] at hx₀ hx₁
    let x₀ := klCoordMap fnModelBasis x.toLp 0; let x₁ := klCoordMap fnModelBasis x.toLp 1
    have hrect := fnModelMeasure_preimage_rect t (x₀ - u / 4) x₁ h hh.1.le
      (by linarith [hx₀.1, hu.2, hh.2]) (by linarith [hx₀.2, hu.1, hh.2])
      (by linarith [hx₁.1, hh.2]) (by linarith [hx₁.2, hh.2])
    have hsub : {ω | dist x (fnModelStatCovariate u T t ω) ≤ h} ⊆
        (Function.eval t) ⁻¹'
          fnModelRect (Set.Icc ((x₀ - u / 4 - h + 1) / 2) ((x₀ - u / 4 + h + 1) / 2))
            (Set.Icc ((x₁ - h + 1) / 2) ((x₁ + h + 1) / 2)) := fun ω hω ↦ by
      have hd : dist x (fnModelStatStep u (ω t)) ≤ h := hω
      rw [fnModelStatStep, dist_fnModelEmbed3_right] at hd
      have habs0 : |x₀ - ((2 * ω t 0 - 1) + u / 4)| ≤ h := (Real.sqrt_sq_eq_abs _).symm.le.trans
        ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x₁ - (2 * ω t 1 - 1))])).trans hd)
      have habs1 : |x₁ - (2 * ω t 1 - 1)| ≤ h := (Real.sqrt_sq_eq_abs _).symm.le.trans
        ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x₀ - ((2 * ω t 0 - 1) + u / 4))])).trans hd)
      rw [abs_le] at habs0 habs1; intro i _; fin_cases i
      · change ω t 0 ∈ _; exact ⟨by linarith [habs0.2], by linarith [habs0.1]⟩
      · change ω t 1 ∈ _; exact ⟨by linarith [habs1.2], by linarith [habs1.1]⟩
      · exact Set.mem_univ _
      · exact Set.mem_univ _
    calc (fnModelMeasure T).real {ω | dist x (fnModelStatCovariate u T t ω) ≤ h}
        ≤ h ^ 2 := (measureReal_mono hsub).trans_eq hrect
      _ = 1 * fnModelSmallBallPhi h * fnModelSmallBallPsi x := by
          simp [fnModelSmallBallPhi, fnModelSmallBallPsi]

/-! ### 5. Regular Bandwidth and Bernstein Blocking Sequence -/

/-- Bandwidth sequence `h_T = (T + 2)^(-1/8)` (`ξ = 1 / 8 ∈ (0, 1 / 6)`). -/
def fnModelBandwidth (T : ℕ) : ℝ := ((T + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))
/-- Bernstein big-block length sequence `q_T = ⌊(T + 2)^(1/32)⌋₊ + 1`. -/
def fnModelBlockingSeq (T : ℕ) : ℕ := ⌊((T + 2 : ℕ) : ℝ) ^ (1 / 32 : ℝ)⌋₊ + 1
/-- Definitional unfolding of `fnModelBandwidth`. -/
theorem fnModelBandwidth_def (T : ℕ) :
    fnModelBandwidth T = ((T + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by rfl
/-- Definitional unfolding of `fnModelBlockingSeq`. -/
theorem fnModelBlockingSeq_def (T : ℕ) :
    fnModelBlockingSeq T = ⌊((T + 2 : ℕ) : ℝ) ^ (1 / 32 : ℝ)⌋₊ + 1 := by rfl
private lemma tendsto_add_two_real_atTop :
    Tendsto (fun T : ℕ ↦ ((T + 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
private lemma half_add_two_le_cast {T : ℕ} (hT : 2 ≤ T) : ((T + 2 : ℕ) : ℝ) / 2 ≤ T := by
  have hr : ((T + 2 : ℕ) : ℝ) ≤ ((2 * T : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  push_cast at hr ⊢; linarith
private lemma fnModelBandwidth_mul_phi_eq (T : ℕ) :
    fnModelBandwidth T * fnModelSmallBallPhi (fnModelBandwidth T) =
      ((T + 2 : ℕ) : ℝ) ^ (-(3 / 8 : ℝ)) := by
  have hx : (0 : ℝ) < ((T + 2 : ℕ) : ℝ) := by positivity
  rw [fnModelBandwidth_def, fnModelSmallBallPhi_apply, sq, ← mul_assoc,
    ← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring

/-- `fnModelBandwidth` satisfies `IsRegularBandwidth` with `φ(h) = h²` (`√T h_T³ ~ T^(1/8) → ∞`). -/
theorem isRegularBandwidth_fnModelBandwidth :
    IsRegularBandwidth fnModelBandwidth fnModelSmallBallPhi where
  eventually_pos := Eventually.of_forall fun T ↦ by
    rw [fnModelBandwidth_def]; exact Real.rpow_pos_of_pos (by positivity) _
  tendsto_zero :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_add_two_real_atTop
  tendsto_rate_atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_add_two_real_atTop).const_mul_atTop (by positivity : (0 : ℝ) < 1 / √2))
    filter_upwards [eventually_ge_atTop 2] with T hT2
    let x : ℝ := ((T + 2 : ℕ) : ℝ); have hx_pos : 0 < x := by positivity
    have hsqrt : (1 / √2) * x ^ (1 / 2 : ℝ) ≤ √(T : ℝ) := by
      rw [← Real.sqrt_eq_rpow, one_div_mul_eq_div, ← Real.sqrt_div hx_pos.le 2]
      exact Real.sqrt_le_sqrt (half_add_two_le_cast hT2)
    calc (1 / √2) * x ^ (1 / 8 : ℝ)
        = ((1 / √2) * x ^ (1 / 2 : ℝ)) * x ^ (-(3 / 8 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hx_pos]; congr 2; ring
      _ ≤ √(T : ℝ) * x ^ (-(3 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg hx_pos.le _)
      _ = √(T : ℝ) * fnModelBandwidth T * fnModelSmallBallPhi (fnModelBandwidth T) := by
          rw [mul_assoc, fnModelBandwidth_mul_phi_eq]

/-- `fnModelBlockingSeq` satisfies `IsBlockingSeq` for `fnModelBandwidth` and `φ(h) = h²`. -/
theorem isBlockingSeq_fnModelBlockingSeq :
    IsBlockingSeq fnModelBandwidth fnModelSmallBallPhi fnModelBlockingSeq where
  pos _ := Nat.succ_pos _
  tendsto_atTop := by
    refine tendsto_atTop_mono (fun T ↦ ?_)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp tendsto_add_two_real_atTop)
    rw [fnModelBlockingSeq_def]
    exact_mod_cast (Nat.lt_floor_add_one (((T + 2 : ℕ) : ℝ) ^ (1 / 32 : ℝ))).le
  tendsto_div_sqrt_zero := by
    have hup : Tendsto (fun T : ℕ ↦ (2 * √2) * ((T + 2 : ℕ) : ℝ) ^ (-(9 / 32 : ℝ)))
        atTop (𝓝 0) := by
      simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 32)).comp
        tendsto_add_two_real_atTop).const_mul (2 * √2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun T ↦ div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 2] with T hT2
    let x : ℝ := ((T + 2 : ℕ) : ℝ); have hx_pos : 0 < x := by positivity
    have hq_le : (fnModelBlockingSeq T : ℝ) ≤ 2 * x ^ (1 / 32 : ℝ) := by
      have hfl := Nat.floor_le (Real.rpow_nonneg hx_pos.le (1 / 32 : ℝ))
      have hone : 1 ≤ x ^ (1 / 32 : ℝ) := by
        simpa using Real.rpow_le_rpow zero_le_one (by dsimp only [x]; push_cast; linarith)
          (by norm_num : (0 : ℝ) ≤ 1 / 32)
      have hc : (fnModelBlockingSeq T : ℝ) = (⌊x ^ (1 / 32 : ℝ)⌋₊ : ℝ) + 1 := by
        rw [fnModelBlockingSeq_def]; exact Nat.cast_add_one _
      linarith
    have hprod_ge : x ^ (5 / 8 : ℝ) / 2 ≤
        (T : ℝ) * fnModelBandwidth T * fnModelSmallBallPhi (fnModelBandwidth T) := by
      calc x ^ (5 / 8 : ℝ) / 2
          = (x / 2) * x ^ (-(3 / 8 : ℝ)) := by
            rw [show (5 / 8 : ℝ) = 1 + -(3 / 8) by ring, Real.rpow_add hx_pos, Real.rpow_one]; ring
        _ ≤ (T : ℝ) * x ^ (-(3 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_right (half_add_two_le_cast hT2) (Real.rpow_nonneg hx_pos.le _)
        _ = (T : ℝ) * fnModelBandwidth T * fnModelSmallBallPhi (fnModelBandwidth T) := by
            rw [mul_assoc, fnModelBandwidth_mul_phi_eq]
    have hden_ge : x ^ (5 / 16 : ℝ) / √2 ≤
        √((T : ℝ) * fnModelBandwidth T * fnModelSmallBallPhi (fnModelBandwidth T)) := by
      have hsq : √(x ^ (5 / 8 : ℝ) / 2) = x ^ (5 / 16 : ℝ) / √2 := by
        rw [Real.sqrt_div (Real.rpow_nonneg hx_pos.le _) 2, Real.sqrt_eq_rpow (x ^ (5 / 8 : ℝ)),
          ← Real.rpow_mul hx_pos.le]; norm_num
      exact hsq ▸ Real.sqrt_le_sqrt hprod_ge
    calc (fnModelBlockingSeq T : ℝ) /
            √((T : ℝ) * fnModelBandwidth T * fnModelSmallBallPhi (fnModelBandwidth T))
        ≤ (2 * x ^ (1 / 32 : ℝ)) / (x ^ (5 / 16 : ℝ) / √2) :=
          div_le_div₀ (by positivity) hq_le (by positivity) hden_ge
      _ = (2 * √2) * (x ^ (1 / 32 : ℝ) * (x ^ (5 / 16 : ℝ))⁻¹) := by
          rw [div_div_eq_mul_div, div_eq_mul_inv]; ring
      _ = (2 * √2) * x ^ (-(9 / 32 : ℝ)) := by
          rw [← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]; congr 2; ring

/-! ### 6. Additive Regression, Bounded Response, and Lipschitz Conditional Law -/

/-- Bounded Lipschitz conditional mean `max (-1/2) (min (1/2) (u/4 + ⟪x, fnModelMode2⟫/4))`. -/
def fnModelMeanFn (u : ℝ) (x : FnModelSpace) : ℝ :=
  max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) (u / 4 + (1 / 4 : ℝ) * klCoordMap fnModelBasis x.toLp 0))
/-- Uniform bound `|fnModelMeanFn u x| ≤ 1 / 2` across all `(u, x) ∈ ℝ × FnModelSpace`. -/
theorem abs_fnModelMeanFn_le (u : ℝ) (x : FnModelSpace) : |fnModelMeanFn u x| ≤ 1 / 2 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
private lemma abs_fnModelMeanFn_sub_le (u u' : ℝ) (x x' : FnModelSpace) :
    |fnModelMeanFn u x - fnModelMeanFn u' x'| ≤ (1 / 4) * (dist x x' + |u - u'|) := by
  dsimp only [fnModelMeanFn]
  have hcoord : |klCoordMap fnModelBasis x.toLp 0 - klCoordMap fnModelBasis x'.toLp 0| ≤
      dist x x' := by
    rw [fnModelSpace_dist_sq]
    exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt (by
      nlinarith [sq_nonneg (klCoordMap fnModelBasis x.toLp 1 - klCoordMap fnModelBasis x'.toLp 1)]))
  refine (abs_max_sub_max_le _ _ _).trans ((abs_min_sub_min_le _ _ _).trans ?_)
  rw [show (u / 4 + (1 / 4 : ℝ) * klCoordMap fnModelBasis x.toLp 0) -
      (u' / 4 + (1 / 4 : ℝ) * klCoordMap fnModelBasis x'.toLp 0) = (1 / 4 : ℝ) * (u - u') +
      (1 / 4 : ℝ) * (klCoordMap fnModelBasis x.toLp 0 - klCoordMap fnModelBasis x'.toLp 0) by ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
private lemma measurable_fnModelMeanFn (u : ℝ) : Measurable (fnModelMeanFn u) := by
  refine Continuous.measurable (Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨2 * ε, by positivity, fun x' hlt ↦ ?_⟩)
  have hm := abs_fnModelMeanFn_sub_le u u x' x; rw [sub_self, abs_zero, add_zero] at hm
  rw [Real.dist_eq]; linarith

/-- Centered `Uniform([-1, 1])` additive regression noise `ε_{a,T}(ω) = 2 ω(a, 3) - 1`. -/
def fnModelNoise (T : ℕ) (a : Fin T) (ω : Fin T → Fin 4 → ℝ) : ℝ := 2 * ω a 3 - 1
/-- Real-valued regression response `Y_{a,T} = m^\star((a+1)/T, X_{a,T}) + ε_{a,T}`. -/
def fnModelResponse (T : ℕ) (a : Fin T) (ω : Fin T → Fin 4 → ℝ) : ℝ :=
  fnModelMeanFn (rescaledTime T a) (fnModelCovariate T a ω) + fnModelNoise T a ω
private lemma measurable_coord3 (T : ℕ) (a : Fin T) :
    Measurable fun ω : Fin T → Fin 4 → ℝ ↦ ω a 3 :=
  (measurable_fin4_coord 3).comp (measurable_pi_apply (a := a))
private lemma measurable_fnModelNoise (T : ℕ) (a : Fin T) : Measurable (fnModelNoise T a) :=
  ((measurable_coord3 T a).const_mul 2).sub measurable_const
private lemma measurable_fnModelResponse (T : ℕ) (a : Fin T) :
    Measurable (fnModelResponse T a) :=
  ((measurable_fnModelMeanFn (rescaledTime T a)).comp (measurable_fnModelCovariate T a)).add
    (measurable_fnModelNoise T a)
private lemma map_eval_three_fnModelMeasure (T : ℕ) (a : Fin T) :
    Measure.map (fun ω : Fin T → Fin 4 → ℝ ↦ ω a 3) (fnModelMeasure T) = unitIntervalMeasure := by
  change Measure.map ((Function.eval (3 : Fin 4)) ∘ Function.eval a) (fnModelMeasure T) = _
  rw [← Measure.map_map (measurable_fin4_coord 3) (measurable_pi_apply (a := a)),
    (measurePreserving_eval_fnModelMeasure T a).map_eq]; unfold fnModelStepMeasure
  exact (measurePreserving_eval (μ := fun _ : Fin 4 ↦ unitIntervalMeasure) (3 : Fin 4)).map_eq
private lemma ae_abs_fnModelNoise_le_one (T : ℕ) (a : Fin T) :
    ∀ᵐ ω ∂(fnModelMeasure T), |fnModelNoise T a ω| ≤ 1 := by
  have hae : ∀ᵐ v ∂unitIntervalMeasure, v ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  rw [← map_eval_three_fnModelMeasure T a] at hae
  filter_upwards [ae_of_ae_map (measurable_coord3 T a).aemeasurable hae] with ω hω
  exact abs_le.mpr ⟨by dsimp [fnModelNoise]; linarith [hω.1],
    by dsimp [fnModelNoise]; linarith [hω.2]⟩

/-- Almost-everywhere response bound `|fnModelResponse T a ω| ≤ 2` under `fnModelMeasure T`. -/
theorem ae_abs_fnModelResponse_le (T : ℕ) (a : Fin T) :
    ∀ᵐ ω ∂(fnModelMeasure T), |fnModelResponse T a ω| ≤ 2 := by
  filter_upwards [ae_abs_fnModelNoise_le_one T a] with ω hε
  have hm := abs_fnModelMeanFn_le (rescaledTime T a) (fnModelCovariate T a ω)
  exact (abs_add_le _ _).trans ((add_le_add hm hε).trans (by norm_num))
/-- Row-uniform almost-everywhere response bound `∀ a : Fin T, |fnModelResponse T a ω| ≤ 2`. -/
theorem ae_forall_abs_fnModelResponse_le (T : ℕ) :
    ∀ᵐ ω ∂(fnModelMeasure T), ∀ a : Fin T, |fnModelResponse T a ω| ≤ 2 :=
  ae_all_iff.mpr (ae_abs_fnModelResponse_le T)

private lemma indepFun_fnModelCovariate_fnModelNoise (T : ℕ) (a : Fin T) :
    IndepFun (fnModelCovariate T a) (fnModelNoise T a) (fnModelMeasure T) := by
  have hpi : iIndepFun (fun (i : Fin 4) (v : Fin 4 → ℝ) ↦ v i) fnModelStepMeasure :=
    iIndepFun_pi (μ := fun _ : Fin 4 ↦ unitIntervalMeasure)
      (X := fun _ (r : ℝ) ↦ r) fun _ ↦ aemeasurable_id
  let S : Finset (Fin 4) := {0, 1, 2}; let R : Finset (Fin 4) := {3}
  have hfin := hpi.indepFun_finset S R
    (Finset.disjoint_singleton_right.mpr (by simp [S])) measurable_fin4_coord
  have hmS : ∀ j : S, Measurable fun q : S → ℝ ↦ q j := fun j ↦ measurable_pi_apply j
  let gX : (S → ℝ) → FnModelSpace := fun q ↦
    fnModelEmbed3 ((2 * q ⟨0, by simp [S]⟩ - 1) + rescaledTime T a / 4 + 1 / (4 * (T : ℝ)))
      (2 * q ⟨1, by simp [S]⟩ - 1) (2 * q ⟨2, by simp [S]⟩ - 1)
  have hgX : Measurable gX := measurable_fnModelEmbed3_comp
    ((((hmS ⟨0, by simp [S]⟩).const_mul 2).sub measurable_const).add_const _ |>.add_const _)
    (((hmS ⟨1, by simp [S]⟩).const_mul 2).sub measurable_const)
    (((hmS ⟨2, by simp [S]⟩).const_mul 2).sub measurable_const)
  let gE : (R → ℝ) → ℝ := fun q ↦ 2 * q ⟨3, Finset.mem_singleton_self 3⟩ - 1
  have hgE : Measurable gE :=
    ((measurable_pi_apply (X := fun _ : R ↦ ℝ) _).const_mul 2).sub measurable_const
  let εStep : (Fin 4 → ℝ) → ℝ := fun v ↦ 2 * v 3 - 1
  have hεStep : Measurable εStep := ((measurable_fin4_coord 3).const_mul 2).sub measurable_const
  have hc := hfin.comp hgX hgE
  have hEqX : (gX ∘ fun (v : Fin 4 → ℝ) (i : S) ↦ v i) = fnModelCovariateStep T a := rfl
  have hEqE : (gE ∘ fun (v : Fin 4 → ℝ) (i : R) ↦ v i) = εStep := rfl
  rw [hEqX, hEqE] at hc
  have hstep_prod := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_fnModelCovariateStep T a).aemeasurable hεStep.aemeasurable).mp hc
  have heval := (measurePreserving_eval_fnModelMeasure T a).map_eq
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_fnModelCovariate T a).aemeasurable
    (measurable_fnModelNoise T a).aemeasurable).mpr ?_
  calc Measure.map (fun ω ↦ (fnModelCovariate T a ω, fnModelNoise T a ω)) (fnModelMeasure T)
      = Measure.map (fun v ↦ (fnModelCovariateStep T a v, εStep v))
          (Measure.map (Function.eval a) (fnModelMeasure T)) :=
        (Measure.map_map ((measurable_fnModelCovariateStep T a).prodMk hεStep)
          (measurable_pi_apply a)).symm
    _ = (Measure.map (fnModelCovariateStep T a) fnModelStepMeasure).prod
          (Measure.map εStep fnModelStepMeasure) := by rw [heval, hstep_prod]
    _ = (Measure.map (fnModelCovariate T a) (fnModelMeasure T)).prod
          (Measure.map (fnModelNoise T a) (fnModelMeasure T)) := by
        rw [← heval, Measure.map_map (measurable_fnModelCovariateStep T a) (measurable_pi_apply a),
          Measure.map_map hεStep (measurable_pi_apply a)]; rfl
private lemma integral_two_mul_sub_one_unitIntervalMeasure :
    ∫ v, (2 * v - 1) ∂unitIntervalMeasure = 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 - x) (2 * v - 1) v :=
    fun v _ ↦ (by simpa using hasDerivAt_pow 2 v :
      HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v).sub (hasDerivAt_id' v)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
private lemma integral_fnModelNoise_eq_zero (T : ℕ) (a : Fin T) :
    ∫ ω, fnModelNoise T a ω ∂(fnModelMeasure T) = 0 := by
  have hg : AEStronglyMeasurable (fun v : ℝ ↦ 2 * v - 1)
      (Measure.map (fun ω : Fin T → Fin 4 → ℝ ↦ ω a 3) (fnModelMeasure T)) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hmap := integral_map (measurable_coord3 T a).aemeasurable hg
  rw [map_eval_three_fnModelMeasure T a] at hmap
  exact hmap.symm.trans integral_two_mul_sub_one_unitIntervalMeasure

/-- `(fnModelCovariate T, fnModelResponse T, fnModelNoise T)` satisfies `IsAdditiveRegression`. -/
theorem isAdditiveRegression_fnModel (T : ℕ) :
    IsAdditiveRegression (fnModelCovariate T) (fnModelResponse T) (fnModelNoise T)
      fnModelMeanFn (fnModelMeasure T) :=
  IsAdditiveRegression.of_indepFun (measurable_fnModelCovariate T)
    (fun t ↦ measurable_fnModelMeanFn (rescaledTime T t))
    (fun t ↦ (MemLp.of_bound (measurable_fnModelResponse T t).aestronglyMeasurable 2
      ((ae_abs_fnModelResponse_le T t).mono fun _ hω ↦ by rwa [Real.norm_eq_abs])).integrable
      le_rfl) (measurable_fnModelNoise T)
    (fun t ↦ (MemLp.of_bound (measurable_fnModelNoise T t).aestronglyMeasurable 1
      ((ae_abs_fnModelNoise_le_one T t).mono fun _ hω ↦ by rwa [Real.norm_eq_abs])).integrable
      le_rfl) (integral_fnModelNoise_eq_zero T) (indepFun_fnModelCovariate_fnModelNoise T)
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
/-- Regular conditional distribution Markov kernel of `fnModelResponse` given `fnModelCovariate`. -/
def fnModelCondLaw (T : ℕ) (t : Fin T) : Kernel FnModelSpace ℝ where
  toFun x := Measure.map
    (fun v : ℝ ↦ fnModelMeanFn (rescaledTime T t) x + (2 * v - 1)) unitIntervalMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let F : FnModelSpace × ℝ → ℝ := fun p ↦ fnModelMeanFn (rescaledTime T t) p.1 + (2 * p.2 - 1)
    have hF : Measurable F := ((measurable_fnModelMeanFn (rescaledTime T t)).comp
      measurable_fst).add ((measurable_snd.const_mul 2).sub measurable_const)
    have heq : (fun x : FnModelSpace ↦
        (Measure.map (fun v : ℝ ↦ fnModelMeanFn (rescaledTime T t) x + (2 * v - 1))
          unitIntervalMeasure) s) =
        fun x : FnModelSpace ↦ unitIntervalMeasure (Prod.mk x ⁻¹' (F ⁻¹' s)) := by
      ext x; exact Measure.map_apply (by fun_prop) hs
    rw [heq]; exact measurable_measure_prodMk_left (hF hs)
/-- `fnModelCondLaw T t` is a Markov kernel for all `T : ℕ` and `t : Fin T`. -/
instance instIsMarkovKernelFnModelCondLaw (T : ℕ) (t : Fin T) :
    IsMarkovKernel (fnModelCondLaw T t) :=
  ⟨fun x ↦ (Measure.isProbabilityMeasure_map_iff (μ := unitIntervalMeasure)
    ((by fun_prop : Measurable (fun v : ℝ ↦
      fnModelMeanFn (rescaledTime T t) x + (2 * v - 1))).aemeasurable)).mpr inferInstance⟩
/-- Pointwise measure formula for `fnModelCondLaw`. -/
theorem fnModelCondLaw_apply (T : ℕ) (t : Fin T) (x : FnModelSpace) :
    fnModelCondLaw T t x = Measure.map
      (fun v : ℝ ↦ fnModelMeanFn (rescaledTime T t) x + (2 * v - 1)) unitIntervalMeasure := by rfl
private lemma cdf_fnModelCondLaw (T : ℕ) (t : Fin T) (x : FnModelSpace) (y : ℝ) :
    cdf (fnModelCondLaw T t x) y =
      max 0 (min 1 ((y - fnModelMeanFn (rescaledTime T t) x + 1) / 2)) := by
  have : IsProbabilityMeasure (fnModelCondLaw T t x) := inferInstance
  set c := fnModelMeanFn (rescaledTime T t) x; set q := (y - c + 1) / 2
  have hg : Measurable (fun v : ℝ ↦ c + (2 * v - 1)) := by fun_prop
  have hpre : (fun v : ℝ ↦ c + (2 * v - 1)) ⁻¹' Set.Iic y = Set.Iic q := by
    ext v; simp only [Set.mem_preimage, Set.mem_Iic, q]; constructor <;> intro hv <;> linarith
  rw [cdf_eq_real, Measure.real, fnModelCondLaw_apply, Measure.map_apply hg measurableSet_Iic,
    hpre, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge q 0 with hq0 | hq0
  · have hemp : Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v ⟨hv1, hv2⟩ ↦ by linarith [Set.mem_Iic.mp hv1, hv2.1]
    rw [hemp, measure_empty, ENNReal.toReal_zero, min_eq_right (by linarith), max_eq_left hq0.le]
  · rcases le_or_gt q 1 with hq1 | hq1
    · have hicc : Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 q := by
        ext v; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hq1⟩⟩
      rw [hicc, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hq0,
        min_eq_right hq1, max_eq_right hq0]
    · have hicc : Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 :=
        Set.inter_eq_right.mpr fun v hv ↦ hv.2.trans hq1.le
      rw [hicc, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one,
        min_eq_left hq1.le, max_eq_right zero_le_one]
/-- `(fnModelCovariate, fnModelResponse, fnModelCondLaw)` satisfies `IsLipschitzCondLaw` (`1/8`). -/
theorem isLipschitzCondLaw_fnModel :
    IsLipschitzCondLaw fnModelCovariate fnModelResponse fnModelMeasure fnModelCondLaw (1 / 8) where
  measurable_X := measurable_fnModelCovariate; measurable_Y := measurable_fnModelResponse
  isMarkov T a := inferInstance; L_F_nonneg := by norm_num
  cond_law T a {A B} hA hB := by
    let X := fnModelCovariate T a; let ε := fnModelNoise T a
    let m := fnModelMeanFn (rescaledTime T a)
    have hX : Measurable X := measurable_fnModelCovariate T a
    have hε : Measurable ε := measurable_fnModelNoise T a
    have hm : Measurable m := measurable_fnModelMeanFn (rescaledTime T a)
    have hprod_eq := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hε.aemeasurable).mp
      (indepFun_fnModelCovariate_fnModelNoise T a)
    have hm21 : Measurable (fun v : ℝ ↦ 2 * v - 1) := by fun_prop
    have hε_law : Measure.map ε (fnModelMeasure T) =
        Measure.map (fun v : ℝ ↦ 2 * v - 1) unitIntervalMeasure := by
      rw [show ε = (fun v : ℝ ↦ 2 * v - 1) ∘ fun ω : Fin T → Fin 4 → ℝ ↦ ω a 3 from rfl,
        ← Measure.map_map hm21 (measurable_coord3 T a), map_eval_three_fnModelMeasure T a]
    let E : Set (FnModelSpace × ℝ) :=
      (Prod.fst ⁻¹' A) ∩ ((fun p : FnModelSpace × ℝ ↦ m p.1 + p.2) ⁻¹' B)
    have hE : MeasurableSet E :=
      (measurable_fst hA).inter (((hm.comp measurable_fst).add measurable_snd) hB)
    have hslice : ∀ x : FnModelSpace, (Measure.map ε (fnModelMeasure T)) (Prod.mk x ⁻¹' E) =
        A.indicator (fun z ↦ fnModelCondLaw T a z B) x := fun x ↦ by
      by_cases hx : x ∈ A
      · have hmk : Prod.mk x ⁻¹' E = (fun e : ℝ ↦ m x + e) ⁻¹' B := by ext e; simp [E, hx]
        have hmx : Measurable (fun e : ℝ ↦ m x + e) := measurable_const.add measurable_id
        have hmv : Measurable (fun v : ℝ ↦ m x + (2 * v - 1)) := by fun_prop
        rw [Set.indicator_of_mem hx, hmk, hε_law, Measure.map_apply hm21 (hmx hB),
          fnModelCondLaw_apply, Measure.map_apply hmv hB]; rfl
      · have hmk : Prod.mk x ⁻¹' E = ∅ := by ext e; simp [E, hx]
        rw [Set.indicator_of_notMem hx, hmk, measure_empty]
    have hκB : Measurable (fun z : FnModelSpace ↦ fnModelCondLaw T a z B) :=
      Kernel.measurable_coe (fnModelCondLaw T a) hB
    rw [show X ⁻¹' A ∩ fnModelResponse T a ⁻¹' B = (fun ω ↦ (X ω, ε ω)) ⁻¹' E from rfl,
      ← Measure.map_apply (hX.prodMk hε) hE, hprod_eq, Measure.prod_apply hE]
    simp_rw [hslice]; rw [lintegral_map (hκB.indicator hA) hX, ← lintegral_indicator (hX hA)]
    exact lintegral_congr fun ω ↦ by by_cases hω : X ω ∈ A <;> simp [X, hω]
  cdf_lipschitz T a t x x' y := by
    rw [cdf_fnModelCondLaw, cdf_fnModelCondLaw]
    have hm := abs_fnModelMeanFn_sub_le (rescaledTime T a) (rescaledTime T t) x x'
    refine (abs_max_sub_max_le _ _ _).trans ((abs_min_sub_min_le _ _ _).trans ?_)
    rw [show ((y - fnModelMeanFn (rescaledTime T a) x + 1) / 2) -
          ((y - fnModelMeanFn (rescaledTime T t) x' + 1) / 2) =
        -((1 / 2 : ℝ) * (fnModelMeanFn (rescaledTime T a) x -
          fnModelMeanFn (rescaledTime T t) x')) by ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
/-- Every conditional law `fnModelCondLaw T t x` is supported inside `[-2, 2]` with mass `1`. -/
theorem fnModelCondLaw_Icc_eq_one (T : ℕ) (t : Fin T) (x : FnModelSpace) :
    fnModelCondLaw T t x (Set.Icc (-2) 2) = 1 := by
  have hg : Measurable (fun v : ℝ ↦ fnModelMeanFn (rescaledTime T t) x + (2 * v - 1)) := by fun_prop
  rw [fnModelCondLaw_apply, Measure.map_apply hg measurableSet_Icc]
  refine le_antisymm prob_le_one ?_
  have hsub : Set.Icc (0 : ℝ) 1 ⊆
      (fun v : ℝ ↦ fnModelMeanFn (rescaledTime T t) x + (2 * v - 1)) ⁻¹' Set.Icc (-2) 2 :=
    fun v hv ↦ by
      have hm := abs_le.mp (abs_fnModelMeanFn_le (rescaledTime T t) x)
      exact ⟨by linarith [hm.1, hv.1], by linarith [hm.2, hv.2]⟩
  have h1 : unitIntervalMeasure (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [unitIntervalMeasure_Icc_of_subset le_rfl le_rfl, sub_zero, ENNReal.ofReal_one]
  exact h1 ▸ measure_mono hsub
/-- The conditional mean `condKernelMean fnModelCondLaw T t x` equals `fnModelMeanFn (t/T) x`. -/
theorem condKernelMean_fnModelCondLaw (T : ℕ) (t : Fin T) (x : FnModelSpace) :
    condKernelMean fnModelCondLaw T t x = fnModelMeanFn (rescaledTime T t) x := by
  change ∫ y, id y ∂(fnModelCondLaw T t x) = _
  have hg : Measurable (fun v : ℝ ↦ fnModelMeanFn (rescaledTime T t) x + (2 * v - 1)) := by fun_prop
  rw [fnModelCondLaw_apply, integral_map hg.aemeasurable aestronglyMeasurable_id,
    show (fun x_1 : ℝ ↦ id (fnModelMeanFn (rescaledTime T t) x + (2 * x_1 - 1))) =
      (fun x_1 : ℝ ↦ fnModelMeanFn (rescaledTime T t) x + (2 * x_1 - 1)) from rfl,
    integral_add (integrable_const _) (Continuous.integrableOn_Icc (by fun_prop)),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_two_mul_sub_one_unitIntervalMeasure, add_zero]

/-! ### 7. Arithmetic $\beta$-Mixing and Nadaraya–Watson Denominator Instantiations -/

private lemma isArithmeticBetaMixing_fnModelRaw :
    IsArithmeticBetaMixing (fun T a (ω : Fin T → Fin 4 → ℝ) ↦ ω a) fnModelMeasure 1 3 4 1 :=
  IsArithmeticBetaMixing.of_iIndepFun (fun _ a ↦ measurable_pi_apply a) fun _ ↦
    iIndepFun_pi (μ := fun _ ↦ fnModelStepMeasure) (X := fun _ v ↦ v) fun _ ↦ aemeasurable_id
/-- `(fnModelCovariate, fnModelNoise)` satisfies `IsArithmeticBetaMixing` with `(1, 3, 4, 1)`. -/
theorem isArithmeticBetaMixing_fnModelNoise :
    IsArithmeticBetaMixing (fun T a ω ↦ (fnModelCovariate T a ω, fnModelNoise T a ω))
      fnModelMeasure 1 3 4 1 :=
  isArithmeticBetaMixing_fnModelRaw.comp_measurable
    (Φ := fun T a v ↦ (fnModelCovariateStep T a v, 2 * v 3 - 1)) fun T a ↦
      (measurable_fnModelCovariateStep T a).prodMk
        (((measurable_fin4_coord 3).const_mul 2).sub measurable_const)
/-- `(fnModelCovariate, fnModelResponse)` satisfies `IsArithmeticBetaMixing` with `(1, 3, 4, 1)`. -/
theorem isArithmeticBetaMixing_fnModelResponse :
    IsArithmeticBetaMixing (fun T a ω ↦ (fnModelCovariate T a ω, fnModelResponse T a ω))
      fnModelMeasure 1 3 4 1 :=
  isArithmeticBetaMixing_fnModelNoise.pair_add_of_pair fun T t ↦
    measurable_fnModelMeanFn (rescaledTime T t)
/-- `fnModelCovariate` satisfies `IsArithmeticBetaMixing` with `(A, γ, p, ζ) = (1, 3, 4, 1)`. -/
theorem isArithmeticBetaMixing_fnModelCovariate :
    IsArithmeticBetaMixing fnModelCovariate fnModelMeasure 1 3 4 1 :=
  isArithmeticBetaMixing_fnModelNoise.fst
/-- Eventually for large `T`, `InteriorSTParam 1 fnModelBandwidth fnModelSmallBallSet T` is
nonempty. -/
theorem eventually_nonempty_fnModel_interiorSTParam :
    ∀ᶠ T in atTop, Nonempty (InteriorSTParam 1 fnModelBandwidth fnModelSmallBallSet T) := by
  filter_upwards [eventually_ge_atTop 4,
    isRegularBandwidth_fnModelBandwidth.eventually_mem_Ioc (by norm_num : (0 : ℝ) < 1 / 4)]
    with T hT4 hhT
  let t : Fin T := ⟨T / 2, by omega⟩; have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlo : 1 / 2 ≤ rescaledTime T t := by
    rw [rescaledTime_def, le_div_iff₀ hT_pos]
    have hr : (T : ℝ) ≤ ((2 * (T / 2 + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hr; linarith
  have hhi : rescaledTime T t ≤ 3 / 4 := by
    rw [rescaledTime_def, div_le_iff₀ hT_pos]
    have hr : ((4 * (T / 2 + 1) : ℕ) : ℝ) ≤ ((3 * T : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hr; linarith
  exact ⟨⟨(t, 0), mem_interiorTimeInterval_iff.mpr ⟨by linarith [hhT.2], by linarith [hhT.2]⟩,
    Metric.mem_closedBall_self (by norm_num)⟩⟩
/-- Uniform stochastic boundedness `nwJ⁻¹ = O_P(1)` across all interior spatio-temporal parameters
on the infinite-dimensional carrier `FnModelSpace`. -/
theorem isUniformBigOInProbability_fnModel_nwJ_inv :
    IsUniformBigOInProbability fnModelMeasure
      (fun T (q : InteriorSTParam 1 fnModelBandwidth fnModelSmallBallSet T) ω ↦
        (nwJ fnModelTimeKernel fnModelSpaceKernel (fnModelBandwidth T)
          (fnModelSmallBallPhi (fnModelBandwidth T)) (fun a ↦ fnModelCovariate T a ω)
          (rescaledTime T q.1.1) q.1.2)⁻¹) (fun _ ↦ 1) :=
  isUniformBigOInProbability_nwJ_inv isLocallyStationaryArray_fnModelCovariate one_le_two
    isSymmetricTimeKernel_fnModelTimeKernel isTypeIISpaceKernel_fnModelSpaceKernel
    isSmallBallProcess_fnModelStatCovariate hasVolumetricSmallBall_fnModelSmallBallPhi
    isRegularBandwidth_fnModelBandwidth isArithmeticBetaMixing_fnModelCovariate
/-- Pointwise stochastic boundedness `nwJ⁻¹ = O_P(1)` on `FnModelSpace` at any `u ∈ (0, 1)` and
`x ∈ fnModelSmallBallSet`. -/
theorem isAsymptoticBigOInProbability_fnModel_nwJ_inv
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {x : FnModelSpace} (hx : x ∈ fnModelSmallBallSet) :
    IsAsymptoticBigOInProbability fnModelMeasure
      (fun T ω ↦ (nwJ fnModelTimeKernel fnModelSpaceKernel (fnModelBandwidth T)
        (fnModelSmallBallPhi (fnModelBandwidth T)) (fun a ↦ fnModelCovariate T a ω) u x)⁻¹)
      (fun _ ↦ 1) :=
  isAsymptoticBigOInProbability_nwJ_inv isLocallyStationaryArray_fnModelCovariate one_le_two
    isSymmetricTimeKernel_fnModelTimeKernel isTypeIISpaceKernel_fnModelSpaceKernel
    isSmallBallProcess_fnModelStatCovariate hasVolumetricSmallBall_fnModelSmallBallPhi
    isRegularBandwidth_fnModelBandwidth isArithmeticBetaMixing_fnModelCovariate hu hx

end Papers.arxiv_2504_06453
end
