module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Papers.arxiv_2512_24128.SteinKernel
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Weighted `L^2_w([0, 1])` Space, Empirical Stein Process, and Goodness-of-Fit Statistic `T_n`

Formalizes the weighted Hilbert space `L^2_w([0, 1])`, the empirical Stein process `Z_n(t; s)`,
the weighted `L^2` test statistic `T_n`, its repaired closed-form
Beta-weight representation `T_{n,β}` for `w(t) = (1 - t)^β`, and the Remark 2.5 feature-map /
Stein-kernel V-statistic and Gram positive-semidefiniteness properties under standard Lean axioms.

## Main declarations

* **Weighted `L^2_w([0, 1])`**: `Papers.arxiv_2512_24128.unitIntervalWeightMeasure`,
  `Papers.arxiv_2512_24128.isFiniteMeasure_unitIntervalWeightMeasure`,
  `Papers.arxiv_2512_24128.ae_unitIntervalWeightMeasure_iff`,
  `Papers.arxiv_2512_24128.unitIntervalWeightMeasure_ac_volume`,
  `Papers.arxiv_2512_24128.separableSpace_lp_unitIntervalWeightMeasure`,
  `Papers.arxiv_2512_24128.steinKernelLp`, `Papers.arxiv_2512_24128.coeFn_steinKernelLp`.
* **Empirical Stein process & statistic**: `Papers.arxiv_2512_24128.empiricalSteinProcess`,
  `Papers.arxiv_2512_24128.empiricalSteinLp`, `Papers.arxiv_2512_24128.testStatistic`,
  `Papers.arxiv_2512_24128.testStatistic_eq_norm_sq_empiricalSteinLp`.
* **Closed-form Beta representation `T_{n,β}`**:
  `Papers.arxiv_2512_24128.closedFormTestStatistic`,
  `Papers.arxiv_2512_24128.testStatistic_betaWeight_eq_closedForm`,
  `Papers.arxiv_2512_24128.closedFormTestStatistic_literal_two_div_counterexample`.
* **Remark 2.5 feature map, V-statistic & Gram matrix**:
  `Papers.arxiv_2512_24128.steinFeatureMap`, `Papers.arxiv_2512_24128.steinInnerKernel`,
  `Papers.arxiv_2512_24128.testStatistic_eq_vStat_steinInnerKernel`,
  `Papers.arxiv_2512_24128.posSemidef_steinInnerKernel_gram`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2512_24128

/-! ### 1. Weighted `L^2_w([0, 1])`, Empirical Stein Process `Z_n`, and Test Statistic `T_n` -/

section WeightedL2AndTestStatistic

/-- The weighted Lebesgue measure `w(t) dt` restricted to `[0, 1]`. -/
def unitIntervalWeightMeasure (w : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun t ↦ ENNReal.ofReal (w t))

/-- Definitional formula for `unitIntervalWeightMeasure`. -/
theorem unitIntervalWeightMeasure_def (w : ℝ → ℝ) :
    unitIntervalWeightMeasure w =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun t ↦ ENNReal.ofReal (w t)) := rfl

/-- If `w` is integrable on `[0, 1]`, then `unitIntervalWeightMeasure w` is a finite measure. -/
theorem isFiniteMeasure_unitIntervalWeightMeasure {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) :
    IsFiniteMeasure (unitIntervalWeightMeasure w) := by
  refine ⟨?_⟩
  rw [unitIntervalWeightMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : (∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (w t)) ≤
      ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖w t‖ₑ := lintegral_mono fun t ↦ by
    rcases le_total 0 (w t) with ht | ht
    · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ht]
    · simp [ENNReal.ofReal_of_nonpos ht]
  exact hle.trans_lt hw_int.2

/-- The weighted unit-interval measure is absolutely continuous with respect to Lebesgue measure.
-/
theorem unitIntervalWeightMeasure_ac_volume (w : ℝ → ℝ) :
    unitIntervalWeightMeasure w ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- Almost every point under `unitIntervalWeightMeasure w` lies in `[0, 1]`. -/
theorem ae_mem_Icc_unitIntervalWeightMeasure (w : ℝ → ℝ) :
    ∀ᵐ t ∂unitIntervalWeightMeasure w, t ∈ Set.Icc (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

/-- When `w` is a.e. measurable and a.e. positive on `[0, 1]`, `unitIntervalWeightMeasure w` and
`volume.restrict (Set.Icc 0 1)` have the same a.e. properties. -/
theorem ae_unitIntervalWeightMeasure_iff {w : ℝ → ℝ}
    (hw_meas : AEMeasurable w (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t) {p : ℝ → Prop} :
    (∀ᵐ t ∂unitIntervalWeightMeasure w, p t) ↔
      ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), p t :=
  ⟨fun hp ↦ (absolutelyContinuous_withDensity_ofReal hw_meas hw_pos).ae_le hp,
   fun hp ↦ (withDensity_absolutelyContinuous _ _).ae_le hp⟩

/-- For `w` integrable on `[0, 1]`, `Lp ℝ 2 (unitIntervalWeightMeasure w)` is separable. -/
theorem separableSpace_lp_unitIntervalWeightMeasure {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w)) := by
  have hfin := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  have h1 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have h2 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

/-- Bochner integration against `unitIntervalWeightMeasure w` for an integrable, a.e.-nonnegative
weight `w` on `[0, 1]` equals `∫ t in Icc 0 1, f t * w t`. -/
theorem integral_unitIntervalWeightMeasure {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (hw_nonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ w t) (f : ℝ → ℝ) :
    ∫ t, f t ∂unitIntervalWeightMeasure w = ∫ t in Set.Icc (0 : ℝ) 1, f t * w t := by
  have hw_meas : AEMeasurable (fun t ↦ ENNReal.ofReal (w t))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [unitIntervalWeightMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hw_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hw_nonneg] with t ht
  rw [ENNReal.toReal_ofReal ht, smul_eq_mul, mul_comm]

/-- For an integrable weight `w` on `[0, 1]`, `steinKernel s x` belongs to `L^2_w([0, 1])`. -/
theorem memLp_steinKernel (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) (x : ℕ) : MemLp (steinKernel s x) 2 (unitIntervalWeightMeasure w) := by
  have hfin := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  refine MemLp.of_bound (continuous_steinKernel s x).aestronglyMeasurable (2 ^ max s 0) ?_
  filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
  simpa only [Real.norm_eq_abs] using abs_steinKernel_le s x ht

/-- The Stein kernel `t ↦ steinKernel s x t` as an element of
`Lp ℝ 2 (unitIntervalWeightMeasure w)`. -/
def steinKernelLp (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (s : ℝ)
    (x : ℕ) : Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  (memLp_steinKernel w hw_int s x).toLp (steinKernel s x)

/-- Definitional formula for `steinKernelLp`. -/
theorem steinKernelLp_def (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) (x : ℕ) :
    steinKernelLp w hw_int s x = (memLp_steinKernel w hw_int s x).toLp (steinKernel s x) := rfl

/-- The `Lp` representative `steinKernelLp w hw_int s x` agrees a.e. with `steinKernel s x`. -/
theorem coeFn_steinKernelLp (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) (x : ℕ) :
    (steinKernelLp w hw_int s x : ℝ → ℝ) =ᵐ[unitIntervalWeightMeasure w] steinKernel s x :=
  (memLp_steinKernel w hw_int s x).coeFn_toLp

/-- The empirical Stein process `Z_n(t; s) = n ^ (-1/2) * ∑ i, steinKernel s (X i) t`. -/
def empiricalSteinProcess (n : ℕ) (s : ℝ) (X : Fin n → ℕ) (t : ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i : Fin n, steinKernel s (X i) t

/-- Definitional formula for `empiricalSteinProcess`. -/
theorem empiricalSteinProcess_def (n : ℕ) (s : ℝ) (X : Fin n → ℕ) (t : ℝ) :
    empiricalSteinProcess n s X t = (√(n : ℝ))⁻¹ * ∑ i : Fin n, steinKernel s (X i) t := rfl

/-- The empirical Stein process `Z_n(·; s)` as an element of `L^2_w([0, 1])`. -/
def empiricalSteinLp (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (n : ℕ)
    (s : ℝ) (X : Fin n → ℕ) : Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  (√(n : ℝ))⁻¹ • ∑ i : Fin n, steinKernelLp w hw_int s (X i)

/-- Definitional formula for `empiricalSteinLp`. -/
theorem empiricalSteinLp_def (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (n : ℕ) (s : ℝ) (X : Fin n → ℕ) :
    empiricalSteinLp w hw_int n s X =
      (√(n : ℝ))⁻¹ • ∑ i : Fin n, steinKernelLp w hw_int s (X i) := rfl

/-- The `Lp` element `empiricalSteinLp` agrees a.e. with `empiricalSteinProcess`. -/
theorem coeFn_empiricalSteinLp (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (n : ℕ) (s : ℝ) (X : Fin n → ℕ) :
    (empiricalSteinLp w hw_int n s X : ℝ → ℝ) =ᵐ[unitIntervalWeightMeasure w]
      empiricalSteinProcess n s X := by
  have hsum : ⇑(∑ i : Fin n, steinKernelLp w hw_int s (X i)) =ᵐ[unitIntervalWeightMeasure w]
      fun t ↦ ∑ i : Fin n, steinKernel s (X i) t := by
    have h1 := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin n))
      (fun i ↦ steinKernelLp w hw_int s (X i))
    have h2 : ∀ i : Fin n, (steinKernelLp w hw_int s (X i) : ℝ → ℝ) =ᵐ[unitIntervalWeightMeasure w]
        steinKernel s (X i) := fun i ↦ coeFn_steinKernelLp w hw_int s (X i)
    filter_upwards [h1, eventually_all.mpr h2] with t ht1 ht2
    rw [ht1]
    exact Finset.sum_congr rfl fun i _ ↦ ht2 i
  filter_upwards [Lp.coeFn_smul (√(n : ℝ))⁻¹ (∑ i : Fin n, steinKernelLp w hw_int s (X i)),
    hsum] with t hsmul hsum_t
  simp only [empiricalSteinLp_def, empiricalSteinProcess_def, Pi.smul_apply, smul_eq_mul]
    at hsmul ⊢
  rw [hsmul, hsum_t]

/-- The weighted `L^2` goodness-of-fit test statistic `T_n = ∫_[0, 1] Z_n(t; s)^2 w(t) dt`. -/
def testStatistic (w : ℝ → ℝ) (n : ℕ) (s : ℝ) (X : Fin n → ℕ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, empiricalSteinProcess n s X t ^ 2 * w t

/-- Definitional formula for `testStatistic`. -/
theorem testStatistic_def (w : ℝ → ℝ) (n : ℕ) (s : ℝ) (X : Fin n → ℕ) :
    testStatistic w n s X =
      ∫ t in Set.Icc (0 : ℝ) 1, empiricalSteinProcess n s X t ^ 2 * w t := rfl

/-- Hilbert-space norm representation: `T_n = ‖Z_n(·; s)‖_{L^2_w}^2`. -/
theorem testStatistic_eq_norm_sq_empiricalSteinLp {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (hw_nonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ w t) (n : ℕ) (s : ℝ)
    (X : Fin n → ℕ) :
    testStatistic w n s X = ‖empiricalSteinLp w hw_int n s X‖ ^ 2 := by
  have hnorm : ‖empiricalSteinLp w hw_int n s X‖ ^ 2 =
      ∫ t, empiricalSteinLp w hw_int n s X t ^ 2 ∂unitIntervalWeightMeasure w := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, sq]
  rw [hnorm, integral_congr_ae ((coeFn_empiricalSteinLp w hw_int n s X).mono fun t ht ↦ by rw [ht]),
    integral_unitIntervalWeightMeasure hw_int hw_nonneg, testStatistic_def]

end WeightedL2AndTestStatistic

/-! ### 2. Closed-Form Beta Representation `T_{n,β}` -/

section ClosedFormBeta

/-- Repaired integration-free closed-form representation `T_{n,β}` for the test statistic with
Beta-type weight `w(t) = (1 - t)^β` (`β ≥ 0`), with outer normalization `1 / n` and all three
case terms grouped inside the double sum over `j, k : Fin n`. -/
def closedFormTestStatistic (β : ℝ) (n : ℕ) (s : ℝ) (X : Fin n → ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, ∑ k : Fin n,
    ((if X j = 1 ∧ X k = 1 then 2 / ((3 + β) * (4 + β) * (5 + β)) else 0) -
     (if 2 ≤ X j ∧ X k = 1 then
       2 * (((X j : ℝ) / ((X j : ℝ) - 1)) ^ s - ((X j : ℝ) + 1) / (β + (X j : ℝ) + 4)) *
         ProbabilityTheory.beta ((X j : ℝ) + 1) (3 + β)
     else 0) +
     (if 2 ≤ X j ∧ 2 ≤ X k then
       ProbabilityTheory.beta ((X j : ℝ) + (X k : ℝ) - 1) (3 + β) *
           ((X j : ℝ) / ((X j : ℝ) - 1)) ^ s * ((X k : ℝ) / ((X k : ℝ) - 1)) ^ s -
         ProbabilityTheory.beta ((X j : ℝ) + (X k : ℝ)) (3 + β) *
           (((X j : ℝ) / ((X j : ℝ) - 1)) ^ s + ((X k : ℝ) / ((X k : ℝ) - 1)) ^ s) +
         ProbabilityTheory.beta ((X j : ℝ) + (X k : ℝ) + 1) (3 + β)
     else 0))

/-- Definitional formula for `closedFormTestStatistic`. -/
theorem closedFormTestStatistic_def (β : ℝ) (n : ℕ) (s : ℝ) (X : Fin n → ℕ) :
    closedFormTestStatistic β n s X =
      (1 / (n : ℝ)) * ∑ j : Fin n, ∑ k : Fin n,
        ((if X j = 1 ∧ X k = 1 then 2 / ((3 + β) * (4 + β) * (5 + β)) else 0) -
         (if 2 ≤ X j ∧ X k = 1 then
           2 * (((X j : ℝ) / ((X j : ℝ) - 1)) ^ s - ((X j : ℝ) + 1) / (β + (X j : ℝ) + 4)) *
             ProbabilityTheory.beta ((X j : ℝ) + 1) (3 + β)
         else 0) +
         (if 2 ≤ X j ∧ 2 ≤ X k then
           ProbabilityTheory.beta ((X j : ℝ) + (X k : ℝ) - 1) (3 + β) *
               ((X j : ℝ) / ((X j : ℝ) - 1)) ^ s * ((X k : ℝ) / ((X k : ℝ) - 1)) ^ s -
             ProbabilityTheory.beta ((X j : ℝ) + (X k : ℝ)) (3 + β) *
               (((X j : ℝ) / ((X j : ℝ) - 1)) ^ s + ((X k : ℝ) / ((X k : ℝ) - 1)) ^ s) +
             ProbabilityTheory.beta ((X j : ℝ) + (X k : ℝ) + 1) (3 + β)
         else 0)) := rfl

private lemma integral_Icc_pow_mul_one_sub_sq_mul_rpow (a : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ a * (1 - t) ^ 2 * (1 - t) ^ β =
      ProbabilityTheory.beta ((a : ℝ) + 1) (3 + β) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← TauCeti.integral_rpow_mul_one_sub_rpow (by positivity : (0 : ℝ) < (a : ℝ) + 1)
      (by linarith : 0 < 3 + β)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [add_sub_cancel_right, Real.rpow_natCast, show (3 + β) - 1 = (2 : ℝ) + β by ring]
  have h1t : (1 - t) ^ 2 * (1 - t) ^ β = (1 - t) ^ ((2 : ℝ) + β) := by
    rcases lt_or_eq_of_le ht.2 with ht1 | rfl
    · rw [← Real.rpow_natCast (1 - t) 2, ← Real.rpow_add (sub_pos.mpr ht1)]; norm_num
    · rw [sub_self, zero_pow two_ne_zero, zero_mul, Real.zero_rpow (by linarith)]
  rw [mul_assoc, h1t]

private lemma integrableOn_pow_mul_one_sub_sq_mul_rpow (a : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IntegrableOn (fun t : ℝ ↦ t ^ a * (1 - t) ^ 2 * (1 - t) ^ β) (Set.Icc 0 1) volume :=
  ((continuous_id.pow a).mul ((continuous_const.sub continuous_id).pow 2) |>.mul
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hβ)).integrableOn_Icc

private lemma integral_Icc_steinKernel_one_one {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, steinKernel s 1 t * steinKernel s 1 t * (1 - t) ^ β =
      2 / ((3 + β) * (4 + β) * (5 + β)) := by
  have heq11 : (fun t : ℝ ↦ steinKernel s 1 t * steinKernel s 1 t * (1 - t) ^ β) =
      fun t : ℝ ↦ t ^ 2 * (1 - t) ^ 2 * (1 - t) ^ β :=
    funext fun t ↦ by rw [steinKernel_one]; ring
  rw [heq11, integral_Icc_pow_mul_one_sub_sq_mul_rpow 2 hβ]
  norm_num
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hG : Real.Gamma (3 + (3 + β)) = (5 + β) * (4 + β) * (3 + β) * Real.Gamma (3 + β) := by
    rw [show 3 + (3 + β) = (5 + β) + 1 by ring, Real.Gamma_add_one (by linarith),
      show 5 + β = (4 + β) + 1 by ring, Real.Gamma_add_one (by linarith),
      show 4 + β = (3 + β) + 1 by ring, Real.Gamma_add_one (by linarith)]
    ring
  rw [ProbabilityTheory.beta, hG3, hG]
  field_simp [(Real.Gamma_pos_of_pos (show 0 < 3 + β by linarith)).ne']

private lemma integral_Icc_steinKernel_ge_two_one {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) {x : ℕ}
    (hx : 2 ≤ x) :
    ∫ t in Set.Icc (0 : ℝ) 1, steinKernel s x t * steinKernel s 1 t * (1 - t) ^ β =
      -((((x : ℝ) / ((x : ℝ) - 1)) ^ s - ((x : ℝ) + 1) / (β + (x : ℝ) + 4)) *
        ProbabilityTheory.beta ((x : ℝ) + 1) (3 + β)) := by
  let dx : ℝ := ((x : ℝ) / ((x : ℝ) - 1)) ^ s
  have heq : (fun t : ℝ ↦ steinKernel s x t * steinKernel s 1 t * (1 - t) ^ β) =
      fun t : ℝ ↦ (-dx) * (t ^ x * (1 - t) ^ 2 * (1 - t) ^ β) +
        t ^ (x + 1) * (1 - t) ^ 2 * (1 - t) ^ β := by
    ext t; rw [steinKernel_of_two_le s hx, steinKernel_one]
    have ht1 : t ^ (x - 1) * t = t ^ x := by rw [← pow_succ, show (x - 1) + 1 = x by omega]
    have ht2 : t ^ (x - 1) * t ^ 2 = t ^ (x + 1) := by
      rw [← pow_add, show (x - 1) + 2 = x + 1 by omega]
    calc (1 - t) * t ^ (x - 1) * (dx - t) * (-t * (1 - t)) * (1 - t) ^ β
        = (1 - t) ^ 2 * (1 - t) ^ β * (-dx * (t ^ (x - 1) * t) + t ^ (x - 1) * t ^ 2) := by ring
      _ = _ := by rw [ht1, ht2]; ring
  rw [heq, integral_add ((integrableOn_pow_mul_one_sub_sq_mul_rpow x hβ).const_mul (-dx))
      (integrableOn_pow_mul_one_sub_sq_mul_rpow (x + 1) hβ), integral_const_mul,
    integral_Icc_pow_mul_one_sub_sq_mul_rpow x hβ,
    integral_Icc_pow_mul_one_sub_sq_mul_rpow (x + 1) hβ]
  push_cast
  have hbeta := ProbabilityTheory.beta_add_one_left (a := (x : ℝ) + 1) (b := 3 + β)
    (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) x])
  rw [show (x : ℝ) + 1 + 1 = (x : ℝ) + 2 by ring,
    show (x : ℝ) + 1 + (3 + β) = β + (x : ℝ) + 4 by ring] at hbeta
  rw [show (x : ℝ) + 1 + 1 = (x : ℝ) + 2 by ring, hbeta]
  ring

private lemma integral_Icc_steinKernel_ge_two_ge_two {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) {x y : ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) :
    ∫ t in Set.Icc (0 : ℝ) 1, steinKernel s x t * steinKernel s y t * (1 - t) ^ β =
      ProbabilityTheory.beta ((x : ℝ) + (y : ℝ) - 1) (3 + β) *
          ((x : ℝ) / ((x : ℝ) - 1)) ^ s * ((y : ℝ) / ((y : ℝ) - 1)) ^ s -
        ProbabilityTheory.beta ((x : ℝ) + (y : ℝ)) (3 + β) *
          (((x : ℝ) / ((x : ℝ) - 1)) ^ s + ((y : ℝ) / ((y : ℝ) - 1)) ^ s) +
        ProbabilityTheory.beta ((x : ℝ) + (y : ℝ) + 1) (3 + β) := by
  let dx : ℝ := ((x : ℝ) / ((x : ℝ) - 1)) ^ s
  let dy : ℝ := ((y : ℝ) / ((y : ℝ) - 1)) ^ s
  have heq : (fun t : ℝ ↦ steinKernel s x t * steinKernel s y t * (1 - t) ^ β) =
      fun t : ℝ ↦ (dx * dy) * (t ^ (x + y - 2) * (1 - t) ^ 2 * (1 - t) ^ β) -
        (dx + dy) * (t ^ (x + y - 1) * (1 - t) ^ 2 * (1 - t) ^ β) +
        t ^ (x + y) * (1 - t) ^ 2 * (1 - t) ^ β := by
    ext t; rw [steinKernel_of_two_le s hx, steinKernel_of_two_le s hy]
    have h0 : t ^ (x - 1) * t ^ (y - 1) = t ^ (x + y - 2) := by
      rw [← pow_add, show (x - 1) + (y - 1) = x + y - 2 by omega]
    have h1 : t ^ (x - 1) * t ^ (y - 1) * t = t ^ (x + y - 1) := by
      rw [h0, ← pow_succ, show (x + y - 2) + 1 = x + y - 1 by omega]
    have h2 : t ^ (x - 1) * t ^ (y - 1) * t ^ 2 = t ^ (x + y) := by
      rw [h0, ← pow_add, show (x + y - 2) + 2 = x + y by omega]
    calc (1 - t) * t ^ (x - 1) * (dx - t) * ((1 - t) * t ^ (y - 1) * (dy - t)) * (1 - t) ^ β
        = (1 - t) ^ 2 * (1 - t) ^ β * (dx * dy * (t ^ (x - 1) * t ^ (y - 1)) -
            (dx + dy) * (t ^ (x - 1) * t ^ (y - 1) * t) +
            (t ^ (x - 1) * t ^ (y - 1) * t ^ 2)) := by ring
      _ = _ := by rw [h1, h2, h0]; ring
  let f0 : ℝ → ℝ := fun t ↦ (dx * dy) * (t ^ (x + y - 2) * (1 - t) ^ 2 * (1 - t) ^ β)
  let f1 : ℝ → ℝ := fun t ↦ (dx + dy) * (t ^ (x + y - 1) * (1 - t) ^ 2 * (1 - t) ^ β)
  let f2 : ℝ → ℝ := fun t ↦ t ^ (x + y) * (1 - t) ^ 2 * (1 - t) ^ β
  have hI0 : IntegrableOn f0 (Set.Icc 0 1) volume :=
    (integrableOn_pow_mul_one_sub_sq_mul_rpow (x + y - 2) hβ).const_mul (dx * dy)
  have hI1 : IntegrableOn f1 (Set.Icc 0 1) volume :=
    (integrableOn_pow_mul_one_sub_sq_mul_rpow (x + y - 1) hβ).const_mul (dx + dy)
  have hI2 : IntegrableOn f2 (Set.Icc 0 1) volume :=
    integrableOn_pow_mul_one_sub_sq_mul_rpow (x + y) hβ
  have hI01 : IntegrableOn (fun t ↦ f0 t - f1 t) (Set.Icc 0 1) volume := hI0.sub hI1
  have heq' : (fun t : ℝ ↦ steinKernel s x t * steinKernel s y t * (1 - t) ^ β) =
      fun t ↦ (f0 t - f1 t) + f2 t := heq
  rw [heq', integral_add hI01 hI2, integral_sub hI0 hI1]
  have hc2 : ((x + y - 2 : ℕ) : ℝ) + 1 = (x : ℝ) + (y : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 2 ≤ x + y)]; push_cast; ring
  have hc1 : ((x + y - 1 : ℕ) : ℝ) + 1 = (x : ℝ) + (y : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ x + y)]; push_cast; ring
  have hc0 : ((x + y : ℕ) : ℝ) + 1 = (x : ℝ) + (y : ℝ) + 1 := by push_cast; ring
  simp only [f0, f1, f2, integral_const_mul,
    integral_Icc_pow_mul_one_sub_sq_mul_rpow (x + y - 2) hβ,
    integral_Icc_pow_mul_one_sub_sq_mul_rpow (x + y - 1) hβ,
    integral_Icc_pow_mul_one_sub_sq_mul_rpow (x + y) hβ, hc2, hc1, hc0]
  dsimp [dx, dy]; ring

private lemma integral_Icc_steinKernel_mul_rpow_eq {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ∫ t in Set.Icc (0 : ℝ) 1, steinKernel s x t * steinKernel s y t * (1 - t) ^ β =
      (if x = 1 ∧ y = 1 then 2 / ((3 + β) * (4 + β) * (5 + β)) else 0) -
      (if 2 ≤ x ∧ y = 1 then (((x : ℝ) / ((x : ℝ) - 1)) ^ s - ((x : ℝ) + 1) / (β + (x : ℝ) + 4)) *
        ProbabilityTheory.beta ((x : ℝ) + 1) (3 + β) else 0) -
      (if x = 1 ∧ 2 ≤ y then (((y : ℝ) / ((y : ℝ) - 1)) ^ s - ((y : ℝ) + 1) / (β + (y : ℝ) + 4)) *
        ProbabilityTheory.beta ((y : ℝ) + 1) (3 + β) else 0) +
      (if 2 ≤ x ∧ 2 ≤ y then
        ProbabilityTheory.beta ((x : ℝ) + (y : ℝ) - 1) (3 + β) *
            ((x : ℝ) / ((x : ℝ) - 1)) ^ s * ((y : ℝ) / ((y : ℝ) - 1)) ^ s -
          ProbabilityTheory.beta ((x : ℝ) + (y : ℝ)) (3 + β) *
            (((x : ℝ) / ((x : ℝ) - 1)) ^ s + ((y : ℝ) / ((y : ℝ) - 1)) ^ s) +
          ProbabilityTheory.beta ((x : ℝ) + (y : ℝ) + 1) (3 + β) else 0) := by
  rcases Nat.eq_or_lt_of_le hx with hx1 | hx2 <;> rcases Nat.eq_or_lt_of_le hy with hy1 | hy2
  · have hx' : x = 1 := hx1.symm; have hy' : y = 1 := hy1.symm
    split_ifs <;> first | omega | (rw [hx', hy', integral_Icc_steinKernel_one_one hβ s]; ring)
  · have hx' : x = 1 := hx1.symm
    split_ifs <;> first | omega | (rw [hx',
      show (fun t ↦ steinKernel s 1 t * steinKernel s y t * (1 - t) ^ β) =
        fun t ↦ steinKernel s y t * steinKernel s 1 t * (1 - t) ^ β by ext t; ring,
      integral_Icc_steinKernel_ge_two_one hβ s hy2]; ring)
  · have hy' : y = 1 := hy1.symm
    split_ifs <;> first | omega | (rw [hy', integral_Icc_steinKernel_ge_two_one hβ s hx2]; ring)
  · split_ifs <;> first | omega | (rw [integral_Icc_steinKernel_ge_two_ge_two hβ s hx2 hy2]; ring)

/-- **Explicit closed-form Beta representation of `T_n` (`T_{n,β}`).** For any sample size
`n > 0`, exponent `β ≥ 0`, and positive integer sample `X : Fin n → ℕ`, the weighted `L^2`
statistic for `w(t) = (1 - t)^β` equals `closedFormTestStatistic β n s X`. -/
theorem testStatistic_betaWeight_eq_closedForm {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n)
    (s : ℝ) {X : Fin n → ℕ} (hX : ∀ i, 0 < X i) :
    testStatistic (fun t ↦ (1 - t) ^ β) n s X = closedFormTestStatistic β n s X := by
  have hsq : ∀ t : ℝ, empiricalSteinProcess n s X t ^ 2 * (1 - t) ^ β =
      (1 / (n : ℝ)) * ∑ j : Fin n, ∑ k : Fin n,
        (steinKernel s (X j) t * steinKernel s (X k) t * (1 - t) ^ β) := by
    intro t
    have hsqrtn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    rw [empiricalSteinProcess_def, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq,
      mul_assoc, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hsqrtn]
  have hint : ∀ j k : Fin n,
      IntegrableOn (fun t : ℝ ↦ steinKernel s (X j) t * steinKernel s (X k) t * (1 - t) ^ β)
        (Set.Icc 0 1) volume := fun j k ↦
    (((continuous_steinKernel s (X j)).mul (continuous_steinKernel s (X k))).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hβ)).integrableOn_Icc
  rw [testStatistic_def]
  simp_rw [hsq]
  have hsum_j := integral_finsetSum (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) Finset.univ
    (f := fun j t ↦ ∑ k : Fin n, steinKernel s (X j) t * steinKernel s (X k) t * (1 - t) ^ β)
    (fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ hint j k)
  rw [integral_const_mul, hsum_j, closedFormTestStatistic_def]
  congr 1
  have hsum_split : (∑ j : Fin n, ∫ t in Set.Icc (0 : ℝ) 1,
      ∑ k : Fin n, steinKernel s (X j) t * steinKernel s (X k) t * (1 - t) ^ β) =
      ∑ j : Fin n, ∑ k : Fin n,
        ∫ t in Set.Icc (0 : ℝ) 1, steinKernel s (X j) t * steinKernel s (X k) t * (1 - t) ^ β :=
    Finset.sum_congr rfl fun j _ ↦
      integral_finsetSum Finset.univ (f := fun k t ↦ steinKernel s (X j) t * steinKernel s (X k) t *
        (1 - t) ^ β) fun k _ ↦ hint j k
  rw [hsum_split]
  simp_rw [integral_Icc_steinKernel_mul_rpow_eq hβ s (hX _) (hX _),
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsym : (∑ j : Fin n, ∑ k : Fin n, if X j = 1 ∧ 2 ≤ X k then
      (((X k : ℝ) / ((X k : ℝ) - 1)) ^ s - ((X k : ℝ) + 1) / (β + (X k : ℝ) + 4)) *
        ProbabilityTheory.beta ((X k : ℝ) + 1) (3 + β) else 0) =
      ∑ j : Fin n, ∑ k : Fin n, if 2 ≤ X j ∧ X k = 1 then
      (((X j : ℝ) / ((X j : ℝ) - 1)) ^ s - ((X j : ℝ) + 1) / (β + (X j : ℝ) + 4)) *
        ProbabilityTheory.beta ((X j : ℝ) + 1) (3 + β) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp only [and_comm]
  rw [hsym]
  have hdouble : (∑ j : Fin n, ∑ k : Fin n, if 2 ≤ X j ∧ X k = 1 then
      2 * (((X j : ℝ) / ((X j : ℝ) - 1)) ^ s - ((X j : ℝ) + 1) / (β + (X j : ℝ) + 4)) *
        ProbabilityTheory.beta ((X j : ℝ) + 1) (3 + β) else 0) =
      2 * ∑ j : Fin n, ∑ k : Fin n, if 2 ≤ X j ∧ X k = 1 then
        (((X j : ℝ) / ((X j : ℝ) - 1)) ^ s - ((X j : ℝ) + 1) / (β + (X j : ℝ) + 4)) *
          ProbabilityTheory.beta ((X j : ℝ) + 1) (3 + β) else 0 := by
    simp_rw [Finset.mul_sum, mul_ite, mul_zero, ← mul_assoc]
  rw [hdouble]
  ring

/-- **Erratum 2 counterexample.** For `n = 1`, `X = ![2]`, `s = 2`, and `β = 0`, the unweighted
test statistic `testStatistic (fun t ↦ (1 - t) ^ (0 : ℝ)) 1 2 ![2]` equals `43 / 105`, whereas
carrying the global factor `2` from the displayed `2 / n` prefix yields `86 / 105 ≠ 43 / 105`. -/
theorem closedFormTestStatistic_literal_two_div_counterexample :
    testStatistic (fun t ↦ (1 - t) ^ (0 : ℝ)) 1 2 ![2] = 43 / 105 ∧
      (2 : ℝ) * closedFormTestStatistic 0 1 2 ![2] = 86 / 105 ∧
      (2 : ℝ) * closedFormTestStatistic 0 1 2 ![2] ≠
        testStatistic (fun t ↦ (1 - t) ^ (0 : ℝ)) 1 2 ![2] := by
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hB33 : ProbabilityTheory.beta 3 3 = 1 / 30 := by
    have hG6 : Real.Gamma 6 = 120 := by
      rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [ProbabilityTheory.beta, hG3, show (3 : ℝ) + 3 = 6 by norm_num, hG6]; norm_num
  have hB43 : ProbabilityTheory.beta 4 3 = 1 / 60 := by
    have hG4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hG7 : Real.Gamma 7 = 720 := by
      rw [show (7 : ℝ) = ((6 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [ProbabilityTheory.beta, hG4, hG3, show (4 : ℝ) + 3 = 7 by norm_num, hG7]; norm_num
  have hB53 : ProbabilityTheory.beta 5 3 = 1 / 105 := by
    have hG5 : Real.Gamma 5 = 24 := by
      rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hG8 : Real.Gamma 8 = 5040 := by
      rw [show (8 : ℝ) = ((7 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [ProbabilityTheory.beta, hG5, hG3, show (5 : ℝ) + 3 = 8 by norm_num, hG8]; norm_num
  have hcf : closedFormTestStatistic 0 1 2 ![2] = 43 / 105 := by
    rw [closedFormTestStatistic_def]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_one, Nat.cast_ofNat, div_one]
    norm_num [hB33, hB43, hB53]
  have hts : testStatistic (fun t ↦ (1 - t) ^ (0 : ℝ)) 1 2 ![2] = 43 / 105 := by
    rw [testStatistic_betaWeight_eq_closedForm (by norm_num) one_pos 2 fun i ↦ by
      fin_cases i; norm_num, hcf]
  exact ⟨hts, by rw [hcf]; norm_num, by rw [hcf, hts]; norm_num⟩

end ClosedFormBeta

/-! ### 3. Remark 2.5: Feature Map `Φ_s`, Stein Kernel `k_s`, V-Statistic & Gram PSD -/

section Remark25

/-- Feature map `Φ_s(x) = h_s(x, ·)` into `L^2_w([0, 1])` (Remark 2.5). -/
def steinFeatureMap (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (s : ℝ)
    (x : ℕ) : Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  steinKernelLp w hw_int s x

/-- Definitional formula for `steinFeatureMap`. -/
theorem steinFeatureMap_def (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) (x : ℕ) :
    steinFeatureMap w hw_int s x = steinKernelLp w hw_int s x := rfl

/-- Stein reproducing kernel `k_s(x, y) = ⟪Φ_s(x), Φ_s(y)⟫_{L^2_w}` (Remark 2.5). -/
def steinInnerKernel (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (s : ℝ)
    (x y : ℕ) : ℝ :=
  ⟪steinFeatureMap w hw_int s x, steinFeatureMap w hw_int s y⟫_ℝ

/-- Definitional formula for `steinInnerKernel`. -/
theorem steinInnerKernel_def (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) (x y : ℕ) :
    steinInnerKernel w hw_int s x y =
      ⟪steinFeatureMap w hw_int s x, steinFeatureMap w hw_int s y⟫_ℝ := rfl

/-- Symmetry of the Stein reproducing kernel `k_s(x, y) = k_s(y, x)`. -/
theorem steinInnerKernel_symm (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) (x y : ℕ) :
    steinInnerKernel w hw_int s x y = steinInnerKernel w hw_int s y x :=
  real_inner_comm _ _

/-- **Remark 2.5 V-statistic representation.** The weighted `L^2` statistic equals
`n⁻¹ * ∑ j, ∑ k, k_s(X_j, X_k)`. -/
theorem testStatistic_eq_vStat_steinInnerKernel {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (hw_nonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ w t) (n : ℕ)
    (s : ℝ) (X : Fin n → ℕ) :
    testStatistic w n s X =
      (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ k : Fin n, steinInnerKernel w hw_int s (X j) (X k) := by
  rw [testStatistic_eq_norm_sq_empiricalSteinLp hw_int hw_nonneg n s X,
    ← real_inner_self_eq_norm_sq, empiricalSteinLp_def, inner_smul_left, inner_smul_right,
    conj_trivial, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n), sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  rfl

/-- **Remark 2.5 Gram positive semidefiniteness.** For every sample `X : Fin n → ℕ`, the
Stein kernel Gram matrix `(k_s(X_i, X_j))_{i, j}` is positive semidefinite. -/
theorem posSemidef_steinInnerKernel_gram (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (s : ℝ) (n : ℕ) (X : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n ↦ steinInnerKernel w hw_int s (X i) (X j)).PosSemidef := by
  have heq : (Matrix.of fun i j : Fin n ↦ steinInnerKernel w hw_int s (X i) (X j)) =
      Matrix.gram ℝ (fun i : Fin n ↦ steinFeatureMap w hw_int s (X i)) := by
    ext i j
    simp [Matrix.gram_apply, steinInnerKernel_def]
  rw [heq]
  exact Matrix.posSemidef_gram ℝ (fun i : Fin n ↦ steinFeatureMap w hw_int s (X i))

end Remark25

end Papers.arxiv_2512_24128
