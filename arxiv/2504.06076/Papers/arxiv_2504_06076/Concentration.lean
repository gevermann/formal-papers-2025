module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Nicholas Spanier,
   "$K_4^-$-free triple systems without large stars in the complement", arXiv:2504.06076 (v1),
   https://arxiv.org/abs/2504.06076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finset.Fold
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Concentration Inequalities for Independent Bernoulli Families

This module formalizes Section 6 ("Concentration bounds") of Dhruv Mubayi and Nicholas Spanier,
*"$K_4^-$-free triple systems without large stars in the complement"* (`arXiv:2504.06076v1`),
in Lean with standard axioms: heterogeneous Bernoulli product measures (`bernoulliPiMeasure`) and
`iIndepFun` cylinder transfer, standard Chernoff bounds with a `Ber(1/10)` erratum counterexample,
asymmetrically weighted McDiarmid–Warnke bounded-differences bounds, Warnke's bounded-overlap
inequality, and Krivelevich's maximal pairwise-disjoint witness tail and Poissonian MGF bounds.

## Main declarations
- `Papers.arxiv_2504_06076.bernoulliMass`, `Papers.arxiv_2504_06076.bernoulliPiMeasure`,
  `Papers.arxiv_2504_06076.bernoulliCoord`, `Papers.arxiv_2504_06076.bernoulliParam`,
  `Papers.arxiv_2504_06076.integral_mul_of_disjoint_coords`,
  `Papers.arxiv_2504_06076.integral_comp_bernoulliVec_eq`,
  `Papers.arxiv_2504_06076.measureReal_comp_bernoulliVec_eq`.
- `Papers.arxiv_2504_06076.chernoff_bernoulli_upper_div_three`,
  `Papers.arxiv_2504_06076.chernoff_bernoulli_upper`,
  `Papers.arxiv_2504_06076.chernoff_bernoulli_upper_of_mean_le`,
  `Papers.arxiv_2504_06076.chernoff_bernoulli_lower`,
  `Papers.arxiv_2504_06076.chernoff_bernoulli_lower_mul_of_mean_ge`,
  `Papers.arxiv_2504_06076.not_verbatim_standard_chernoff_upper`.
- `Papers.arxiv_2504_06076.measureReal_ge_add_le_of_antitone_bernoulliPiMeasure`,
  `Papers.arxiv_2504_06076.measureReal_le_sub_le_bernoulliPiMeasure`,
  `Papers.arxiv_2504_06076.mcdiarmid_bernoulli_antitone_upper`,
  `Papers.arxiv_2504_06076.mcdiarmid_bernoulli_general_tails`.
- `Papers.arxiv_2504_06076.overlapCount`, `Papers.arxiv_2504_06076.boundedOverlapMax`,
  `Papers.arxiv_2504_06076.measureReal_boundedOverlapMax_ge_le`,
  `Papers.arxiv_2504_06076.measureReal_boundedOverlapMax_id_ge_le`.
- `Papers.arxiv_2504_06076.disjointWitnessMax`,
  `Papers.arxiv_2504_06076.integral_choose_disjointWitnessMax_le`,
  `Papers.arxiv_2504_06076.measureReal_disjointWitnessMax_ge_le`,
  `Papers.arxiv_2504_06076.mgf_disjointWitnessMax_le_exp`.

## Source correspondence
- Section 6 (`main.tex`, lines 569–608): Theorem 6 (`chernoff_bernoulli_upper`,
  `chernoff_bernoulli_lower`, `not_verbatim_standard_chernoff_upper`), Theorem 7
  (`mcdiarmid_bernoulli_antitone_upper`, `mcdiarmid_bernoulli_general_tails`), Theorem 8
  (`measureReal_boundedOverlapMax_ge_le`, `measureReal_boundedOverlapMax_id_ge_le`), and Theorem 9
  (`measureReal_disjointWitnessMax_ge_le`, `mgf_disjointWitnessMax_le_exp`).

## Formalization Notes
- In Theorem 6 (`\label{standard chernoff}`, `arXiv:2504.06076v1`, `main.tex` lines 576–577), the
  denominators `2\lambda` and `2(\lambda + t)` in the upper-tail and lower-tail bounds are
  transposed (`t ≥ 0` tacit); `not_verbatim_standard_chernoff_upper` refutes this on `Ber(1/10)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2504_06076

/-! ### 1. Heterogeneous Bernoulli Product Measure and Cylinder Transfer Bridge -/

section BernoulliProduct
/-- Pointwise probability mass `∏ j : J, if z j then p j else 1 - p j` of `z : J → Bool`. -/
def bernoulliMass {J : Type*} [Fintype J] (p : J → ℝ) (z : J → Bool) : ℝ :=
  ∏ j : J, if z j then p j else 1 - p j
/-- Definitional unfolding of `bernoulliMass`. -/
theorem bernoulliMass_def {J : Type*} [Fintype J] (p : J → ℝ) (z : J → Bool) :
    bernoulliMass p z = ∏ j : J, if z j then p j else 1 - p j := rfl
/-- `bernoulliMass p z` is nonnegative whenever every coordinate parameter lies in `[0, 1]`. -/
theorem bernoulliMass_nonneg {J : Type*} [Fintype J] {p : J → ℝ}
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (z : J → Bool) : 0 ≤ bernoulliMass p z := by
  rw [bernoulliMass_def]; refine Finset.prod_nonneg fun j _ ↦ ?_
  rcases Bool.dichotomy (z j) with h | h <;> simp [h, (hp j).1, sub_nonneg.mpr (hp j).2]
/-- Heterogeneous Bernoulli product probability measure on `J → Bool`. -/
noncomputable def bernoulliPiMeasure {J : Type*} [Fintype J] (p : J → unitInterval) :
    Measure (J → Bool) := Measure.pi fun j : J ↦ Ber(true, false, p j)
/-- Definitional unfolding of `bernoulliPiMeasure`. -/
theorem bernoulliPiMeasure_def {J : Type*} [Fintype J] (p : J → unitInterval) :
    bernoulliPiMeasure p = Measure.pi fun j : J ↦ Ber(true, false, p j) := rfl
instance instIsProbabilityMeasureBernoulliPiMeasure {J : Type*} [Fintype J]
    (p : J → unitInterval) : IsProbabilityMeasure (bernoulliPiMeasure p) := by
  rw [bernoulliPiMeasure_def]; infer_instance
private theorem measurableSet_boolPi {J : Type*} [Finite J] (s : Set (J → Bool)) :
    MeasurableSet s := by
  rw [← Set.biUnion_of_singleton s]
  exact s.toFinite.measurableSet_biUnion fun z _ ↦ measurableSet_singleton z
/-- Singleton evaluation of `(bernoulliPiMeasure p).real` as `bernoulliMass`. -/
@[simp, grind =]
theorem bernoulliPiMeasure_real_singleton {J : Type*} [Fintype J] (p : J → unitInterval)
    (z : J → Bool) : (bernoulliPiMeasure p).real {z} = bernoulliMass (fun j ↦ (p j : ℝ)) z := by
  have hset : ({z} : Set (J → Bool)) = Set.univ.pi fun j ↦ ({z j} : Set Bool) := by
    ext w; simp [funext_iff]
  rw [bernoulliPiMeasure_def, measureReal_def, hset, Measure.pi_pi, ENNReal.toReal_prod,
    bernoulliMass_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change (Ber(true, false, p j)).real {z j} = if z j then (p j : ℝ) else 1 - (p j : ℝ)
  cases z j
  · simp [bernoulliMeasure_real_apply_of_notMem_of_mem (p j) (measurableSet_singleton false)]
  · simp [bernoulliMeasure_real_apply_of_mem_of_notMem (p j) (measurableSet_singleton true)]
/-- Exact finite-sum formula for Bochner expectations under `bernoulliPiMeasure p`. -/
theorem integral_bernoulliPiMeasure {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → unitInterval) (F : (J → Bool) → ℝ) : ∫ z, F z ∂(bernoulliPiMeasure p) =
      ∑ z : J → Bool, bernoulliMass (fun j ↦ (p j : ℝ)) z * F z := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [smul_eq_mul, bernoulliPiMeasure_real_singleton]
/-- Real `{0, 1}`-valued `j`-th coordinate indicator on `J → Bool`. -/
def bernoulliCoord {J : Type*} (j : J) (z : J → Bool) : ℝ := if z j then 1 else 0
/-- Definitional unfolding of `bernoulliCoord`. -/
theorem bernoulliCoord_def {J : Type*} (j : J) (z : J → Bool) :
    bernoulliCoord j z = if z j then 1 else 0 := rfl
/-- Evaluation of `bernoulliCoord` at `(j, z)`. -/
theorem bernoulliCoord_apply {J : Type*} (j : J) (z : J → Bool) :
    bernoulliCoord j z = if z j then 1 else 0 := rfl
/-- `bernoulliCoord j z` takes values in `{0, 1}`. -/
theorem bernoulliCoord_eq_zero_or_one {J : Type*} (j : J) (z : J → Bool) :
    bernoulliCoord j z = 0 ∨ bernoulliCoord j z = 1 := by
  rw [bernoulliCoord_def]; cases z j <;> simp
/-- `bernoulliCoord j z` lies in `[0, 1]`. -/
theorem bernoulliCoord_mem_Icc {J : Type*} (j : J) (z : J → Bool) :
    bernoulliCoord j z ∈ Set.Icc (0 : ℝ) 1 := by rw [bernoulliCoord_def]; cases z j <;> simp
/-- Under `bernoulliPiMeasure p`, the Boolean coordinate projections are mutually independent. -/
theorem iIndepFun_eval_bernoulliPiMeasure {J : Type*} [Fintype J] (p : J → unitInterval) :
    iIndepFun (fun (j : J) (z : J → Bool) ↦ z j) (bernoulliPiMeasure p) := by
  rw [bernoulliPiMeasure_def]; exact iIndepFun_pi fun _ ↦ aemeasurable_id
/-- Under `bernoulliPiMeasure p`, `bernoulliCoord` is a mutually independent family. -/
theorem iIndepFun_bernoulliCoord {J : Type*} [Fintype J] (p : J → unitInterval) :
    iIndepFun (bernoulliCoord (J := J)) (bernoulliPiMeasure p) := by
  let g : J → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  change iIndepFun (fun j z ↦ g j (z j)) (bernoulliPiMeasure p)
  exact (iIndepFun_eval_bernoulliPiMeasure p).comp g fun _ ↦ Measurable.of_discrete
/-- Expectation of a conjunction product `∏ j ∈ A, bernoulliCoord j z`. -/
theorem integral_prod_bernoulliCoord {J : Type*} [Fintype J] (p : J → unitInterval)
    (A : Finset J) : ∫ z, (∏ j ∈ A, bernoulliCoord j z) ∂(bernoulliPiMeasure p) =
      ∏ j ∈ A, (p j : ℝ) := by
  classical
  let g : J → Bool → ℝ := fun j b ↦ if j ∈ A then (if b then 1 else 0) else 1
  have hrew : ∀ z : J → Bool, (∏ j ∈ A, bernoulliCoord j z) = ∏ j : J, g j (z j) := fun z ↦ by
    simp only [g, bernoulliCoord_apply, Finset.prod_ite_mem, Finset.univ_inter]
  have hcoord : ∀ j : J,
      ∫ b, g j b ∂Ber(true, false, p j) = if j ∈ A then (p j : ℝ) else 1 := fun j ↦ by
    by_cases hj : j ∈ A
    · simp [g, hj, bernoulliMeasure_def, integral_add_measure Integrable.of_finite
        Integrable.of_finite, NNReal.smul_def]
    · simp [g, hj]
  simp_rw [hrew, bernoulliPiMeasure_def]; rw [integral_fintype_prod_eq_prod]
  simp_rw [hcoord]; rw [Finset.prod_ite_mem, Finset.univ_inter]
/-- Expectation of `bernoulliCoord j` under `bernoulliPiMeasure p` equals `p j`. -/
@[simp, grind =]
theorem integral_bernoulliCoord {J : Type*} [Fintype J] (p : J → unitInterval) (j : J) :
    ∫ z, bernoulliCoord j z ∂(bernoulliPiMeasure p) = (p j : ℝ) := by
  simpa using integral_prod_bernoulliCoord p {j}
/-- Marginal probability that `bernoulliCoord j z = 1` under `bernoulliPiMeasure p`. -/
@[simp]
theorem bernoulliPiMeasure_real_coord_eq_one {J : Type*} [Fintype J] (p : J → unitInterval)
    (j : J) : (bernoulliPiMeasure p).real {z | bernoulliCoord j z = 1} = (p j : ℝ) := by
  rw [← integral_indicator_one (measurableSet_boolPi _), ← integral_bernoulliCoord p j]
  congr 1; ext z; cases z j <;> simp [Set.indicator, bernoulliCoord_apply]
/-- **Disjoint-coordinate expectation factorization** under `bernoulliPiMeasure p`. -/
theorem integral_mul_of_disjoint_coords {J : Type*} [Fintype J] (p : J → unitInterval)
    (A : Set J) {f g : (J → Bool) → ℝ}
    (hf : ∀ z z' : J → Bool, (∀ j ∈ A, z j = z' j) → f z = f z')
    (hg : ∀ z z' : J → Bool, (∀ j, j ∉ A → z j = z' j) → g z = g z') :
    ∫ z, f z * g z ∂(bernoulliPiMeasure p) =
      (∫ z, f z ∂(bernoulliPiMeasure p)) * (∫ z, g z ∂(bernoulliPiMeasure p)) := by
  classical
  let S : Finset J := Finset.univ.filter (· ∈ A); let T : Finset J := Finset.univ.filter (· ∉ A)
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun j hjS hjT ↦
    (Finset.mem_filter.mp hjT).2 (Finset.mem_filter.mp hjS).2
  have hInd := (iIndepFun_eval_bernoulliPiMeasure p).indepFun_finset S T hST
    fun _ ↦ measurable_pi_apply _
  let f₁ : (↥S → Bool) → ℝ := fun u ↦ f (fun j ↦ if hj : j ∈ S then u ⟨j, hj⟩ else false)
  let g₂ : (↥T → Bool) → ℝ := fun v ↦ g (fun j ↦ if hj : j ∈ T then v ⟨j, hj⟩ else false)
  simp_rw [show ∀ z, f z = f₁ (fun i : ↥S ↦ z i.1) from fun z ↦ hf z _ fun j hj ↦ by simp [S, hj],
    show ∀ z, g z = g₂ (fun i : ↥T ↦ z i.1) from fun z ↦ hg z _ fun j hj ↦ by simp [T, hj]]
  exact hInd.integral_fun_comp_mul_comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable
    (show Measurable f₁ from fun _ _ ↦ measurableSet_boolPi _).aestronglyMeasurable
    (show Measurable g₂ from fun _ _ ↦ measurableSet_boolPi _).aestronglyMeasurable
/-- Coordinate success-probability vector `min (μ.real {ω | ξ j ω = 1}) 1` in `unitInterval`. -/
noncomputable def bernoulliParam {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : J → Ω → ℝ) (j : J) : unitInterval :=
  ⟨min (μ.real {ω | ξ j ω = 1}) 1, ⟨le_min measureReal_nonneg zero_le_one, min_le_right _ _⟩⟩
/-- Definitional unfolding of `bernoulliParam`. -/
theorem bernoulliParam_def {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : J → Ω → ℝ) (j : J) : bernoulliParam μ ξ j = ⟨min (μ.real {ω | ξ j ω = 1}) 1,
      ⟨le_min measureReal_nonneg zero_le_one, min_le_right _ _⟩⟩ := rfl
/-- On any probability space, `(bernoulliParam μ ξ j : ℝ)` equals `μ.real {ω | ξ j ω = 1}`. -/
@[simp, grind =]
theorem coe_bernoulliParam {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : J → Ω → ℝ) (j : J) :
    (bernoulliParam μ ξ j : ℝ) = μ.real {ω | ξ j ω = 1} := min_eq_left measureReal_le_one
private theorem measurable_decide_eq_one : Measurable (fun x : ℝ ↦ decide (x = 1)) := by
  intro s _; have h1 : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · convert MeasurableSet.univ using 1; ext x; by_cases hx : x = 1 <;> simp [hx, ht, hf]
  · convert h1 using 1; ext x; by_cases hx : x = 1 <;> simp [hx, ht, hf]
  · convert h1.compl using 1; ext x; by_cases hx : x = 1 <;> simp [hx, ht, hf]
  · convert MeasurableSet.empty using 1; ext x; by_cases hx : x = 1 <;> simp [hx, ht, hf]
private theorem measure_bool_eq_bernoulliMeasure (ν : Measure Bool) [IsProbabilityMeasure ν] :
    ν = Ber(true, false, ⟨ν.real {true}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩) := by
  set q : unitInterval := ⟨ν.real {true}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩; ext s hs
  have htrue : ν {true} = (unitInterval.toNNReal q : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν {true}), ← measureReal_def, ENNReal.ofReal]
    exact ENNReal.coe_inj.mpr (NNReal.eq (Real.coe_toNNReal _ measureReal_nonneg))
  have hfalse : ν {false} = (unitInterval.toNNReal (σ q) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν {false}), ← measureReal_def,
      show ({false} : Set Bool) = {true}ᶜ by ext b; cases b <;> simp,
      probReal_compl_eq_one_sub (measurableSet_singleton true), ENNReal.ofReal]
    exact ENNReal.coe_inj.mpr (NNReal.eq (Real.coe_toNNReal _ (sub_nonneg.mpr measureReal_le_one)))
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · rw [show s = Set.univ by ext b; cases b <;> simp [ht, hf], measure_univ,
      bernoulliMeasure_apply_of_mem_of_mem _ .univ trivial trivial]
  · rw [show s = {true} by ext b; cases b <;> simp [ht, hf], htrue,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
  · rw [show s = {false} by ext b; cases b <;> simp [ht, hf], hfalse,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
  · simp [show s = ∅ by ext b; cases b <;> simp [ht, hf]]
/-- **Joint pushforward law of independent indicators** onto `bernoulliPiMeasure`. -/
theorem map_decide_eq_one_eq_bernoulliPiMeasure {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {ξ : J → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_meas : ∀ j, AEMeasurable (ξ j) μ) :
    μ.map (fun ω (j : J) ↦ decide (ξ j ω = 1)) = bernoulliPiMeasure (bernoulliParam μ ξ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let B : J → Ω → Bool := fun j ω ↦ (fun x : ℝ ↦ decide (x = 1)) (ξ j ω)
  have hB_indep : iIndepFun B μ := h_indep.comp _ fun _ ↦ measurable_decide_eq_one
  have hB_meas : ∀ j, AEMeasurable (B j) μ :=
    fun j ↦ measurable_decide_eq_one.comp_aemeasurable (h_meas j)
  change μ.map (fun ω j ↦ B j ω) = bernoulliPiMeasure (bernoulliParam μ ξ)
  rw [hB_indep.map_fun_eq_pi_map hB_meas, bernoulliPiMeasure_def]; congr 1; ext j : 1
  have : IsProbabilityMeasure (μ.map (B j)) :=
    (Measure.isProbabilityMeasure_map_iff (hB_meas j)).mpr ‹_›
  rw [measure_bool_eq_bernoulliMeasure (μ.map (B j))]; congr 1; refine Subtype.ext ?_
  change (μ.map (B j)).real {true} = (bernoulliParam μ ξ j : ℝ)
  rw [coe_bernoulliParam, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable (hB_meas j) (measurableSet_singleton true)]
  congr 2; ext ω; simp [B]
/-- Integrability of any Boolean observable `F` composed with independent indicators. -/
theorem integrable_comp_decide_eq_one {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
    {μ : Measure Ω} {ξ : J → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_meas : ∀ j, AEMeasurable (ξ j) μ)
    (F : (J → Bool) → ℝ) : Integrable (fun ω ↦ F (fun j ↦ decide (ξ j ω = 1))) μ := by
  cases nonempty_fintype J
  have hB : AEMeasurable (fun ω (j : J) ↦ decide (ξ j ω = 1)) μ :=
    AEMeasurable.of_eval fun j ↦ measurable_decide_eq_one.comp_aemeasurable (h_meas j)
  have hint : Integrable F (μ.map (fun ω (j : J) ↦ decide (ξ j ω = 1))) := by
    rw [map_decide_eq_one_eq_bernoulliPiMeasure h_indep h_meas]; exact Integrable.of_finite
  exact hint.comp_aemeasurable hB
/-- Expectation transfer for Boolean-input observables `F : (J → Bool) → ℝ`. -/
theorem integral_comp_decide_eq_one_eq {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {ξ : J → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_meas : ∀ j, AEMeasurable (ξ j) μ)
    (F : (J → Bool) → ℝ) : μ[fun ω ↦ F (fun j ↦ decide (ξ j ω = 1))] =
      ∫ z, F z ∂(bernoulliPiMeasure (bernoulliParam μ ξ)) := by
  have hB : AEMeasurable (fun ω (j : J) ↦ decide (ξ j ω = 1)) μ :=
    AEMeasurable.of_eval fun j ↦ measurable_decide_eq_one.comp_aemeasurable (h_meas j)
  rw [← map_decide_eq_one_eq_bernoulliPiMeasure h_indep h_meas]
  exact (integral_map hB (f := F) Measurable.of_discrete.aestronglyMeasurable).symm
/-- Tail/event probability transfer for Boolean-input observables `F : (J → Bool) → ℝ`. -/
theorem measureReal_comp_decide_eq_one_eq {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {ξ : J → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_meas : ∀ j, AEMeasurable (ξ j) μ)
    (F : (J → Bool) → ℝ) (T : Set ℝ) : μ.real {ω | F (fun j ↦ decide (ξ j ω = 1)) ∈ T} =
      (bernoulliPiMeasure (bernoulliParam μ ξ)).real {z | F z ∈ T} := by
  have hB : AEMeasurable (fun ω (j : J) ↦ decide (ξ j ω = 1)) μ :=
    AEMeasurable.of_eval fun j ↦ measurable_decide_eq_one.comp_aemeasurable (h_meas j)
  rw [← map_decide_eq_one_eq_bernoulliPiMeasure h_indep h_meas, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hB (measurableSet_boolPi {z | F z ∈ T})]; rfl
private theorem ae_bernoulliVec_eq {Ω J : Type*} [MeasurableSpace Ω] [Finite J] {μ : Measure Ω}
    {ξ : J → Ω → ℝ} (h01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) :
    ∀ᵐ ω ∂μ, (fun j ↦ ξ j ω) = fun j ↦ bernoulliCoord j (fun i ↦ decide (ξ i ω = 1)) := by
  filter_upwards [Filter.eventually_all.mpr h01] with ω hω
  ext j; rcases hω j with h0 | h1 <;> [simp [h0, bernoulliCoord_apply];
    simp [h1, bernoulliCoord_apply]]
/-- Integrability of any real-vector observable `G` on a finite independent `{0, 1}` family. -/
theorem integrable_comp_bernoulliVec {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
    {μ : Measure Ω} {ξ : J → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_meas : ∀ j, AEMeasurable (ξ j) μ)
    (h01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) (G : (J → ℝ) → ℝ) :
    Integrable (fun ω ↦ G (fun j ↦ ξ j ω)) μ :=
  (integrable_comp_decide_eq_one h_indep h_meas (fun z ↦ G (fun j ↦ bernoulliCoord j z))).congr
    ((ae_bernoulliVec_eq h01).mono fun _ h ↦ congrArg G h.symm)
/-- Expectation transfer for any real-vector observable `G : (J → ℝ) → ℝ` on `{0, 1}` variables. -/
theorem integral_comp_bernoulliVec_eq {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {ξ : J → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_meas : ∀ j, AEMeasurable (ξ j) μ)
    (h01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) (G : (J → ℝ) → ℝ) :
    μ[fun ω ↦ G (fun j ↦ ξ j ω)] =
      ∫ z, G (fun j ↦ bernoulliCoord j z) ∂(bernoulliPiMeasure (bernoulliParam μ ξ)) :=
  (integral_congr_ae ((ae_bernoulliVec_eq h01).mono fun _ h ↦ congrArg G h)).trans
    (integral_comp_decide_eq_one_eq h_indep h_meas fun z ↦ G (fun j ↦ bernoulliCoord j z))
/-- Event probability transfer for any real-vector observable `G` on `{0, 1}` variables. -/
theorem measureReal_comp_bernoulliVec_eq {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {ξ : J → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_meas : ∀ j, AEMeasurable (ξ j) μ)
    (h01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) (G : (J → ℝ) → ℝ) (T : Set ℝ) :
    μ.real {ω | G (fun j ↦ ξ j ω) ∈ T} =
      (bernoulliPiMeasure (bernoulliParam μ ξ)).real {z | G (fun j ↦ bernoulliCoord j z) ∈ T} :=
  (measureReal_congr ((ae_bernoulliVec_eq h01).mono fun _ h ↦ by simp [h])).trans
    (measureReal_comp_decide_eq_one_eq h_indep h_meas (fun z ↦ G (fun j ↦ bernoulliCoord j z)) T)
end BernoulliProduct

/-! ### 2. Standard Chernoff Bounds (Repaired Upper/Lower Tails & Counterexample) -/

section StandardChernoff

private theorem ae_mem_Icc_of_eq_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (h01 : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [h01] with ω hω; rcases hω with h0 | h1 <;> [simp [h0]; simp [h1]]
private theorem exp_neg_sq_div_mono {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a ∨ t = 0) (hab : a ≤ b) :
    Real.exp (-t ^ 2 / (2 * a)) ≤ Real.exp (-t ^ 2 / (2 * b)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have ha_pos : 0 < a := ha.resolve_right ht_pos.ne'; refine Real.exp_le_exp.mpr ?_
    have hdiv : t ^ 2 / (2 * b) ≤ t ^ 2 / (2 * a) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by linarith) (by linarith)
    linarith [show -t ^ 2 / (2 * a) = -(t ^ 2 / (2 * a)) by ring,
      show -t ^ 2 / (2 * b) = -(t ^ 2 / (2 * b)) by ring]

/-- **Repaired upper-tail Chernoff bound (`2 * (λ + t / 3)` Bernstein denominator)**. -/
theorem chernoff_bernoulli_upper_div_three {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ α ∈ s, AEMeasurable (X α) μ)
    (h01 : ∀ α ∈ s, ∀ᵐ ω ∂μ, X α ω = 0 ∨ X α ω = 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (∑ α ∈ s, μ[X α]) + t ≤ ∑ α ∈ s, X α ω} ≤
      Real.exp (-t ^ 2 / (2 * ((∑ α ∈ s, μ[X α]) + t / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hIcc : ∀ α ∈ s, ∀ᵐ ω ∂μ, X α ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun α hα ↦ ae_mem_Icc_of_eq_zero_or_one (h01 α hα)
  set m : ℝ := ∑ α ∈ s, μ[X α]
  have hm : 0 ≤ m :=
    Finset.sum_nonneg fun α hα ↦ integral_nonneg_of_ae ((hIcc α hα).mono fun _ hω ↦ hω.1)
  rcases hm.eq_or_lt with hm0 | hm_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · rw [← hm0]; simp [measureReal_le_one]
    · have hint : ∀ α ∈ s, Integrable (X α) μ := fun α hα ↦
        Integrable.of_mem_Icc 0 1 (hX α hα) (hIcc α hα)
      have hnn : 0 ≤ᵐ[μ] fun ω ↦ ∑ α ∈ s, X α ω := by
        filter_upwards [(Filter.eventually_all_finset s).2 hIcc] with ω hω
        exact Finset.sum_nonneg fun α hα ↦ (hω α hα).1
      have hae0 : ∀ᵐ ω ∂μ, ∑ α ∈ s, X α ω = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_finsetSum s hint)).1
          (by rw [integral_finsetSum s hint]; exact hm0.symm)
      have hnull : μ {ω | m + t ≤ ∑ α ∈ s, X α ω} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae0)
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [hm0]
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  · set δ : ℝ := t / m
    have hstep := h_indep.measureReal_sum_ge_one_add_mul_le_exp hX hIcc (div_nonneg ht hm_pos.le)
    have hthr : (1 + δ) * m = m + t := by dsimp only [δ]; field_simp [hm_pos.ne']
    have hexp : -m * δ ^ 2 / (2 + 2 * δ / 3) = -t ^ 2 / (2 * (m + t / 3)) := by
      dsimp only [δ]; have hd1 : (2 + 2 * (t / m) / 3 : ℝ) ≠ 0 := by positivity
      have hd2 : (2 * (m + t / 3) : ℝ) ≠ 0 := by positivity
      field_simp [hm_pos.ne', hd1, hd2]
    rwa [hthr, hexp] at hstep
/-- **Upper-tail Chernoff bound under `∑ α ∈ s, μ[X α] ≤ μ_up`** (`2 * (μ_up + t)` denominator). -/
theorem chernoff_bernoulli_upper_of_mean_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ α ∈ s, AEMeasurable (X α) μ)
    (h01 : ∀ α ∈ s, ∀ᵐ ω ∂μ, X α ω = 0 ∨ X α ω = 1) {μ_up t : ℝ} (hμ : ∑ α ∈ s, μ[X α] ≤ μ_up)
    (ht : 0 ≤ t) :
    μ.real {ω | (∑ α ∈ s, μ[X α]) + t ≤ ∑ α ∈ s, X α ω} ≤ Real.exp (-t ^ 2 / (2 * (μ_up + t))) ∧
      μ.real {ω | μ_up + t ≤ ∑ α ∈ s, X α ω} ≤ Real.exp (-t ^ 2 / (2 * (μ_up + t))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hm : 0 ≤ ∑ α ∈ s, μ[X α] := Finset.sum_nonneg fun α hα ↦
    integral_nonneg_of_ae ((ae_mem_Icc_of_eq_zero_or_one (h01 α hα)).mono fun _ hω ↦ hω.1)
  have h1 : μ.real {ω | (∑ α ∈ s, μ[X α]) + t ≤ ∑ α ∈ s, X α ω} ≤
      Real.exp (-t ^ 2 / (2 * (μ_up + t))) := by
    refine (chernoff_bernoulli_upper_div_three h_indep hX h01 ht).trans
      (exp_neg_sq_div_mono ht ?_ (by linarith))
    rcases ht.eq_or_lt with rfl | ht_pos <;> [exact Or.inr rfl; exact Or.inl (by linarith)]
  refine ⟨h1, (measureReal_mono fun ω hω ↦ ?_).trans h1⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
/-- **Repaired upper-tail Chernoff bound (`2 * (λ + t)` denominator)** for `λ = ∑ α ∈ s, μ[X α]`. -/
theorem chernoff_bernoulli_upper {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ α ∈ s, AEMeasurable (X α) μ)
    (h01 : ∀ α ∈ s, ∀ᵐ ω ∂μ, X α ω = 0 ∨ X α ω = 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (∑ α ∈ s, μ[X α]) + t ≤ ∑ α ∈ s, X α ω} ≤
      Real.exp (-t ^ 2 / (2 * ((∑ α ∈ s, μ[X α]) + t))) :=
  (chernoff_bernoulli_upper_of_mean_le h_indep hX h01 le_rfl ht).1
/-- **Repaired lower-tail Chernoff bound (`2 * λ` denominator)**. -/
theorem chernoff_bernoulli_lower {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ α ∈ s, AEMeasurable (X α) μ)
    (h01 : ∀ α ∈ s, ∀ᵐ ω ∂μ, X α ω = 0 ∨ X α ω = 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∑ α ∈ s, X α ω ≤ (∑ α ∈ s, μ[X α]) - t} ≤
      Real.exp (-t ^ 2 / (2 * ∑ α ∈ s, μ[X α])) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hIcc : ∀ α ∈ s, ∀ᵐ ω ∂μ, X α ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun α hα ↦ ae_mem_Icc_of_eq_zero_or_one (h01 α hα)
  set m : ℝ := ∑ α ∈ s, μ[X α]
  have hm : 0 ≤ m :=
    Finset.sum_nonneg fun α hα ↦ integral_nonneg_of_ae ((hIcc α hα).mono fun _ hω ↦ hω.1)
  rcases hm.eq_or_lt with hm0 | hm_pos
  · rw [← hm0]; simp [measureReal_le_one]
  · set δ : ℝ := t / m
    have hstep := h_indep.measureReal_sum_le_one_sub_mul_le_exp hX hIcc (div_nonneg ht hm_pos.le)
    have hthr : (1 - δ) * m = m - t := by dsimp only [δ]; field_simp [hm_pos.ne']
    have hexp : -m * δ ^ 2 / 2 = -t ^ 2 / (2 * m) := by dsimp only [δ]; field_simp [hm_pos.ne']
    rwa [hthr, hexp] at hstep
/-- **Multiplicative lower-tail Chernoff bound under `μ_lo ≤ ∑ α ∈ s, μ[X α]`**. -/
theorem chernoff_bernoulli_lower_mul_of_mean_ge {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ α ∈ s, AEMeasurable (X α) μ)
    (h01 : ∀ α ∈ s, ∀ᵐ ω ∂μ, X α ω = 0 ∨ X α ω = 1) {μ_lo δ : ℝ} (hμ0 : 0 ≤ μ_lo)
    (hμ : μ_lo ≤ ∑ α ∈ s, μ[X α]) (hδ : 0 ≤ δ) :
    μ.real {ω | ∑ α ∈ s, X α ω ≤ (1 - δ) * μ_lo} ≤ Real.exp (-μ_lo * δ ^ 2 / 2) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hIcc : ∀ α ∈ s, ∀ᵐ ω ∂μ, X α ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun α hα ↦ ae_mem_Icc_of_eq_zero_or_one (h01 α hα)
  rcases hμ0.eq_or_lt with rfl | hμ_pos
  · simp [measureReal_le_one]
  · rcases lt_trichotomy δ 1 with hδ_lt | rfl | hδ_gt
    · have h1d : 0 < 1 - δ := sub_pos.mpr hδ_lt
      set r : ℝ := Real.log (1 - δ); have hr : r ≤ 0 := Real.log_nonpos h1d.le (by linarith)
      have hexp_le : (∑ α ∈ s, μ[X α]) * (Real.exp r - 1) ≤ μ_lo * (Real.exp r - 1) :=
        mul_le_mul_of_nonpos_right hμ (by dsimp only [r]; rw [Real.exp_log h1d]; linarith)
      calc
        μ.real {ω | ∑ α ∈ s, X α ω ≤ (1 - δ) * μ_lo}
          ≤ Real.exp (-r * ((1 - δ) * μ_lo)) * mgf (fun ω ↦ ∑ α ∈ s, X α ω) μ r :=
            measure_le_le_exp_mul_mgf ((1 - δ) * μ_lo) hr
              (h_indep.integrable_exp_mul_sum_of_ae_mem_Icc hX hIcc r)
        _ ≤ Real.exp (-r * ((1 - δ) * μ_lo)) * Real.exp (μ_lo * (Real.exp r - 1)) := by
            gcongr
            exact (h_indep.mgf_sum_le_exp_mul_exp_sub_one hX hIcc r).trans
              (Real.exp_le_exp.mpr hexp_le)
        _ = Real.exp (-μ_lo * bennettRate (-δ)) := by
            rw [← Real.exp_add]; congr 1; dsimp only [r]
            rw [Real.exp_log h1d, bennettRate_def (-δ), show 1 + -δ = 1 - δ by ring]; ring
        _ ≤ Real.exp (-μ_lo * δ ^ 2 / 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hrate :=
              mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_neg hδ hδ_lt) hμ_pos.le
            linarith [show -(μ_lo * (δ ^ 2 / 2)) = -μ_lo * δ ^ 2 / 2 by ring]
    · simp only [sub_self, zero_mul, one_pow, mul_one]
      exact (h_indep.measureReal_sum_le_zero_le_exp_neg hX hIcc).trans
        (Real.exp_le_exp.mpr (by linarith))
    · have hneg : (1 - δ) * μ_lo < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hδ_gt) hμ_pos
      have hae_nn : ∀ᵐ ω ∂μ, 0 ≤ ∑ α ∈ s, X α ω := by
        filter_upwards [(Filter.eventually_all_finset s).2 hIcc] with ω hω
        exact Finset.sum_nonneg fun α hα ↦ (hω α hα).1
      have hnull : μ {ω | ∑ α ∈ s, X α ω ≤ (1 - δ) * μ_lo} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae_nn)
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
/-- **Counterexample to the transposed upper-tail Chernoff denominator `2 * λ`**. -/
theorem not_verbatim_standard_chernoff_upper :
    let p₀ : Unit → unitInterval := fun _ ↦ ⟨1 / 10, by norm_num, by norm_num⟩
    let μ₀ : Measure (Unit → Bool) := bernoulliPiMeasure p₀
    let X₀ : Unit → (Unit → Bool) → ℝ := bernoulliCoord
    let lam : ℝ := μ₀[fun ω ↦ ∑ α : Unit, X₀ α ω]; let t : ℝ := 9 / 10
    iIndepFun X₀ μ₀ ∧ (∀ α, Measurable (X₀ α)) ∧ (∀ α ω, X₀ α ω = 0 ∨ X₀ α ω = 1) ∧
      0 < lam ∧ 0 < t ∧
      Real.exp (-t ^ 2 / (2 * lam)) < μ₀.real {ω | lam + t ≤ ∑ α : Unit, X₀ α ω} := by
  intro p₀ μ₀ X₀ lam t
  have hlam : lam = 1 / 10 := by
    change ∫ ω, (∑ α : Unit, bernoulliCoord α ω) ∂(bernoulliPiMeasure p₀) = 1 / 10
    simp_rw [Fintype.sum_unique]; exact integral_bernoulliCoord p₀ ()
  have hprob : μ₀.real {ω | lam + t ≤ ∑ α : Unit, X₀ α ω} = 1 / 10 := by
    have hset : ({ω : Unit → Bool | lam + t ≤ ∑ α : Unit, X₀ α ω} : Set (Unit → Bool)) =
        {ω | bernoulliCoord () ω = 1} := by
      ext ω; rw [hlam]
      change (1 / 10 + 9 / 10 : ℝ) ≤ ∑ α : Unit, bernoulliCoord α ω ↔ bernoulliCoord () ω = 1
      rw [Fintype.sum_unique]; cases h : ω ()
      · simp [h, bernoulliCoord_apply]; norm_num
      · simp [h, bernoulliCoord_apply]; norm_num
    rw [hset]; exact bernoulliPiMeasure_real_coord_eq_one p₀ ()
  have hexp_lt : Real.exp (-t ^ 2 / (2 * lam)) < 1 / 10 := by
    rw [show -t ^ 2 / (2 * lam) = -(81 / 20 : ℝ) by rw [hlam]; dsimp only [t]; norm_num,
      Real.exp_neg]
    have hsum := Real.sum_le_exp_of_nonneg (x := (81 / 20 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).2 (by linarith)
  refine ⟨iIndepFun_bernoulliCoord p₀, fun _ ↦ Measurable.of_discrete,
    bernoulliCoord_eq_zero_or_one, by linarith, by dsimp only [t]; norm_num, ?_⟩
  rwa [hprob]

end StandardChernoff

/-! ### 3. Asymmetrically Weighted Bounded Differences (McDiarmid–Warnke Inequalities) -/

section BoundedDifferences

/-- One-coordinate sub-Gaussian exponential tilt bound for an antitone step on `Ber(p)`. -/
theorem bernoulli_tilt_antitone_le_exp {p u : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) :
    (1 - p) * Real.exp (p * u) + p * Real.exp (-(1 - p) * u) ≤ Real.exp (p * u ^ 2 / 2) := by
  let D : ℝ → ℝ := fun x ↦ 1 - p + p * Real.exp (-x)
  have hD_pos : ∀ x : ℝ, 0 < D x := fun x ↦ by
    rcases hp.1.eq_or_lt with rfl | hp_pos
    · simp [D]
    · dsimp only [D]; linarith [sub_nonneg.mpr hp.2, mul_pos hp_pos (Real.exp_pos (-x))]
  let ψ : ℝ → ℝ := fun x ↦ p * x ^ 2 / 2 - p * x - Real.log (D x)
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (p * x - p - (-p * Real.exp (-x)) / D x) x := fun x ↦ by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h1 : HasDerivAt (fun y : ℝ ↦ p * y ^ 2 / 2) (p * x) x := by
      convert (hsq.const_mul p).div_const 2 using 1; ring
    have hpoly : HasDerivAt (fun y : ℝ ↦ p * y ^ 2 / 2 - p * y) (p * x - p) x :=
      h1.sub (by simpa using (hasDerivAt_id x).const_mul p)
    have hD_d : HasDerivAt D (-p * Real.exp (-x)) x := by
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      simpa [D, neg_mul, mul_neg] using (hexp.const_mul p).const_add (1 - p)
    exact hpoly.sub (hD_d.log (hD_pos x).ne')
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hψ_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hψ_deriv x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]; intro x (hx : 0 < x); rw [(hψ_deriv x).deriv]
    have halg : p * x - p - (-p * Real.exp (-x)) / D x =
        p * (D x * x - (1 - p) * (1 - Real.exp (-x))) / D x := by
      set d : ℝ := D x; have hd : d ≠ 0 := (hD_pos x).ne'
      change p * x - p - (-p * Real.exp (-x)) / d = p * (d * x - (1 - p) * (1 - Real.exp (-x))) / d
      field_simp [hd]; dsimp only [d, D]; ring
    rw [halg]
    have he1 : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have he2 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    have hD1 : 1 - p ≤ D x := by dsimp only [D]; linarith [mul_nonneg hp.1 (Real.exp_pos (-x)).le]
    have hmul : (1 - p) * (1 - Real.exp (-x)) ≤ D x * x :=
      (mul_le_mul_of_nonneg_right hD1 he1).trans (mul_le_mul_of_nonneg_left he2 (hD_pos x).le)
    exact div_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hmul)) (hD_pos x).le
  have hψu : 0 ≤ ψ u := (show ψ 0 = 0 by simp [ψ, D]) ▸ hψ_mono (Set.mem_Ici.mpr le_rfl) hu hu
  have hDu_le : D u ≤ Real.exp (p * u ^ 2 / 2 - p * u) := by
    rw [← Real.exp_log (hD_pos u)]; exact Real.exp_le_exp.mpr (by dsimp only [ψ] at hψu; linarith)
  calc
    (1 - p) * Real.exp (p * u) + p * Real.exp (-(1 - p) * u) = Real.exp (p * u) * D u := by
      dsimp only [D]; rw [mul_add, mul_left_comm (Real.exp (p * u)) p, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (p * u) * Real.exp (p * u ^ 2 / 2 - p * u) :=
      mul_le_mul_of_nonneg_left hDu_le (Real.exp_pos _).le
    _ = Real.exp (p * u ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
/-- One-coordinate Bennett exponential tilt bound for an arbitrary step `|b - a| ≤ c ≤ C`. -/
theorem bernoulli_tilt_general_le_exp_bennettPhi {p θ a b c C : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hθ : 0 ≤ θ) (hC : 0 < C) (hcC : c ≤ C) (hab : |b - a| ≤ c) :
    p * Real.exp (θ * (1 - p) * (b - a)) + (1 - p) * Real.exp (-θ * p * (b - a)) ≤
      Real.exp ((c ^ 2 * p / C ^ 2) * bennettPhi (C * θ)) := by
  have hp0 : 0 ≤ p := hp.1
  rcases le_total b a with hba | hab_le
  · set d : ℝ := a - b; have hd0 : 0 ≤ d := sub_nonneg.mpr hba
    have hdc : d ≤ c := (le_abs_self (a - b)).trans (abs_sub_comm b a ▸ hab)
    have hlhs : p * Real.exp (θ * (1 - p) * (b - a)) + (1 - p) * Real.exp (-θ * p * (b - a)) =
        (1 - p) * Real.exp (p * (θ * d)) + p * Real.exp (-(1 - p) * (θ * d)) := by
      dsimp only [d]; ring_nf
    rw [hlhs]
    refine (bernoulli_tilt_antitone_le_exp hp (mul_nonneg hθ hd0)).trans (Real.exp_le_exp.mpr ?_)
    have hphi_quad : (C * θ) ^ 2 / 2 ≤ bennettPhi (C * θ) := by
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hC.le hθ) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      rw [bennettPhi_def]; linarith
    have h1 : p * (θ * d) ^ 2 / 2 ≤ (c ^ 2 * p / C ^ 2) * ((C * θ) ^ 2 / 2) := by
      have hrew : (c ^ 2 * p / C ^ 2) * ((C * θ) ^ 2 / 2) = (p * θ ^ 2 / 2) * c ^ 2 := by
        field_simp [hC.ne']
      rw [hrew, show p * (θ * d) ^ 2 / 2 = (p * θ ^ 2 / 2) * d ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hdc 2) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left hphi_quad (by positivity))
  · set d : ℝ := b - a; have hd0 : 0 ≤ d := sub_nonneg.mpr hab_le
    have hdc : d ≤ c := (le_abs_self _).trans hab; set u : ℝ := θ * d
    rw [show p * Real.exp (θ * (1 - p) * (b - a)) + (1 - p) * Real.exp (-θ * p * (b - a)) =
        Real.exp (-p * u) * (p * (Real.exp u - 1) + 1) by
      rw [show θ * (1 - p) * (b - a) = -p * u + u by dsimp only [u, d]; ring,
        show -θ * p * (b - a) = -p * u by dsimp only [u, d]; ring, Real.exp_add]; ring]
    have hstep1 : Real.exp (-p * u) * (p * (Real.exp u - 1) + 1) ≤ Real.exp (p * bennettPhi u) :=
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, bennettPhi_def]; ring_nf)
    refine hstep1.trans (Real.exp_le_exp.mpr ?_)
    have hphi := bennettPhi_mul_le_div_sq_mul_bennettPhi hC hθ (hdc.trans hcC)
    calc
      p * bennettPhi u ≤ p * ((d ^ 2 / C ^ 2) * bennettPhi (θ * C)) :=
        mul_le_mul_of_nonneg_left hphi hp0
      _ ≤ p * ((c ^ 2 / C ^ 2) * bennettPhi (θ * C)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd0 hdc 2) (sq_nonneg C))
          (bennettPhi_nonneg _)) hp0
      _ = (c ^ 2 * p / C ^ 2) * bennettPhi (C * θ) := by rw [mul_comm θ C]; ring
private theorem mgf_patch_induction {J : Type*} [Fintype J] [DecidableEq J] (p : J → unitInterval)
    (f : (J → Bool) → ℝ) (R : J → ℝ → ℝ → Prop) (K : J → ℝ) (θ : ℝ)
    (hR : ∀ (s' : Finset J) (α : J) (w₀ w₁ : J → Bool), α ∉ s' →
      (∀ β, β ≠ α → w₀ β = w₁ β) → w₀ α = false → w₁ α = true →
      R α (∫ z, f (fun j ↦ if j ∈ s' then z j else w₀ j) ∂(bernoulliPiMeasure p))
          (∫ z, f (fun j ↦ if j ∈ s' then z j else w₁ j) ∂(bernoulliPiMeasure p)))
    (hstep : ∀ α a b, R α a b →
      (p α : ℝ) * Real.exp (θ * (1 - (p α : ℝ)) * (b - a)) +
          (1 - (p α : ℝ)) * Real.exp (-θ * (p α : ℝ) * (b - a)) ≤ Real.exp (K α)) :
    ∫ z, Real.exp (θ * (f z - ∫ u, f u ∂(bernoulliPiMeasure p))) ∂(bernoulliPiMeasure p) ≤
      Real.exp (∑ α : J, K α) := by
  let patch (s : Finset J) (w z : J → Bool) : J → Bool := fun j ↦ if j ∈ s then z j else w j
  have hsplit : ∀ (s' : Finset J) (α : J), α ∉ s' → ∀ (w : J → Bool) (H : (J → Bool) → ℝ),
      ∫ z, H (patch (insert α s') w z) ∂(bernoulliPiMeasure p) =
        (p α : ℝ) * ∫ z, H (patch s' (Function.update w α true) z) ∂(bernoulliPiMeasure p) +
          (1 - (p α : ℝ)) *
            ∫ z, H (patch s' (Function.update w α false) z) ∂(bernoulliPiMeasure p) := by
    intro s' α hα w H; let w₁ := Function.update w α true; let w₀ := Function.update w α false
    have hpt : ∀ z : J → Bool, H (patch (insert α s') w z) =
        bernoulliCoord α z * H (patch s' w₁ z) +
          (1 - bernoulliCoord α z) * H (patch s' w₀ z) := fun z ↦ by
      cases hza : z α
      · have hp0 : patch (insert α s') w z = patch s' w₀ z := by
          ext j; by_cases hj : j = α <;> [subst hj; skip]
          · simp [patch, w₀, hα, hza]
          · by_cases hjs : j ∈ s' <;> simp [patch, w₀, hj, hjs]
        simp [bernoulliCoord_apply, hza, hp0]
      · have hp1 : patch (insert α s') w z = patch s' w₁ z := by
          ext j; by_cases hj : j = α <;> [subst hj; skip]
          · simp [patch, w₁, hα, hza]
          · by_cases hjs : j ∈ s' <;> simp [patch, w₁, hj, hjs]
        simp [bernoulliCoord_apply, hza, hp1]
    have hdisj_g : ∀ (u : J → Bool) (F : (J → Bool) → ℝ), (∀ z z', z α = z' α → F z = F z') →
        ∫ z, F z * H (patch s' u z) ∂(bernoulliPiMeasure p) =
          (∫ z, F z ∂(bernoulliPiMeasure p)) * ∫ z, H (patch s' u z) ∂(bernoulliPiMeasure p) :=
      fun u F hF ↦ integral_mul_of_disjoint_coords p ({α} : Set J)
        (fun _ _ h ↦ hF _ _ (h α (Set.mem_singleton α)))
        (fun _ _ h ↦ congrArg H (funext fun j ↦ by
          by_cases hjs : j ∈ s' <;> [simp [patch, hjs, h j fun heq ↦ hα (heq ▸ hjs)];
            simp [patch, hjs]]))
    simp_rw [hpt]; rw [integral_add Integrable.of_finite Integrable.of_finite,
      hdisj_g w₁ (bernoulliCoord α) (fun _ _ h ↦ by simp [h, bernoulliCoord_apply]),
      hdisj_g w₀ (fun z ↦ 1 - bernoulliCoord α z) (fun _ _ h ↦ by simp [h, bernoulliCoord_apply]),
      integral_bernoulliCoord, integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const, probReal_univ, one_smul, integral_bernoulliCoord]
  have hind : ∀ (s : Finset J) (w : J → Bool),
      ∫ z, Real.exp (θ * (f (patch s w z) - ∫ u, f (patch s w u) ∂(bernoulliPiMeasure p)))
        ∂(bernoulliPiMeasure p) ≤ Real.exp (∑ α ∈ s, K α) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro w; simp_rw [show ∀ z, patch ∅ w z = w from fun z ↦ by ext j; simp [patch]]
      simp [integral_const]
    | @insert α s' hα ih =>
      intro w; let w₁ := Function.update w α true; let w₀ := Function.update w α false
      set b : ℝ := ∫ z, f (patch s' w₁ z) ∂(bernoulliPiMeasure p)
      set a : ℝ := ∫ z, f (patch s' w₀ z) ∂(bernoulliPiMeasure p)
      set m : ℝ := ∫ z, f (patch (insert α s') w z) ∂(bernoulliPiMeasure p)
      have hm : m = (p α : ℝ) * b + (1 - (p α : ℝ)) * a := hsplit s' α hα w f
      have hrew1 : ∀ u, ∫ z, Real.exp (θ * (f (patch s' u z) - m)) ∂(bernoulliPiMeasure p) =
          Real.exp (θ * ((∫ z, f (patch s' u z) ∂(bernoulliPiMeasure p)) - m)) *
            ∫ z, Real.exp (θ * (f (patch s' u z) -
              ∫ y, f (patch s' u y) ∂(bernoulliPiMeasure p))) ∂(bernoulliPiMeasure p) := fun u ↦ by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          dsimp only; rw [← Real.exp_add]; congr 1; ring)
      change ∫ z, Real.exp (θ * (f (patch (insert α s') w z) - m)) ∂(bernoulliPiMeasure p) ≤
        Real.exp (∑ j ∈ insert α s', K j)
      rw [hsplit s' α hα w (fun v ↦ Real.exp (θ * (f v - m))), hrew1 w₁, hrew1 w₀]
      have hb_m : b - m = (1 - (p α : ℝ)) * (b - a) := by rw [hm]; ring
      have ha_m : a - m = -(p α : ℝ) * (b - a) := by rw [hm]; ring
      have hp0 : 0 ≤ (p α : ℝ) := (p α).2.1
      have hp1 : 0 ≤ 1 - (p α : ℝ) := sub_nonneg.mpr (p α).2.2
      have h_ih1 := ih w₁; have h_ih0 := ih w₀
      have hrel : R α a b := hR s' α w₀ w₁ hα
        (fun β hβ ↦ by simp [w₀, w₁, hβ]) (by simp [w₀]) (by simp [w₁])
      calc
        (p α : ℝ) * (Real.exp (θ * (b - m)) *
            ∫ z, Real.exp (θ * (f (patch s' w₁ z) - b)) ∂(bernoulliPiMeasure p)) +
          (1 - (p α : ℝ)) * (Real.exp (θ * (a - m)) *
            ∫ z, Real.exp (θ * (f (patch s' w₀ z) - a)) ∂(bernoulliPiMeasure p))
          ≤ (p α : ℝ) * (Real.exp (θ * (b - m)) * Real.exp (∑ j ∈ s', K j)) +
              (1 - (p α : ℝ)) * (Real.exp (θ * (a - m)) * Real.exp (∑ j ∈ s', K j)) := by gcongr
        _ = ((p α : ℝ) * Real.exp (θ * (1 - (p α : ℝ)) * (b - a)) +
              (1 - (p α : ℝ)) * Real.exp (-θ * (p α : ℝ) * (b - a))) *
              Real.exp (∑ j ∈ s', K j) := by rw [hb_m, ha_m]; ring_nf
        _ ≤ Real.exp (K α) * Real.exp (∑ j ∈ s', K j) :=
            mul_le_mul_of_nonneg_right (hstep α a b hrel) (Real.exp_pos _).le
        _ = Real.exp (∑ j ∈ insert α s', K j) := by rw [← Real.exp_add, Finset.sum_insert hα]
  simpa [show ∀ z, patch Finset.univ (fun _ ↦ false) z = z from fun z ↦ by ext j; simp [patch]]
    using hind Finset.univ (fun _ ↦ false)
private theorem measureReal_ge_eq_zero_of_mgf_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hint : ∀ θ : ℝ, 0 ≤ θ → Integrable (fun ω ↦ Real.exp (θ * Y ω)) μ)
    (hmgf : ∀ θ : ℝ, 0 ≤ θ → mgf Y μ θ ≤ 1) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ Y ω} = 0 := by
  have hstep : ∀ k : ℕ, μ.real {ω | t ≤ Y ω} ≤ Real.exp (-(k : ℝ) * t) := fun k ↦ by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    exact (measure_ge_le_exp_mul_mgf t hk (hint (k : ℝ) hk)).trans
      ((mul_le_mul_of_nonneg_left (hmgf (k : ℝ) hk) (Real.exp_pos _).le).trans_eq (mul_one _))
  have h2 : Filter.Tendsto (fun k : ℕ ↦ -(k : ℝ) * t) Filter.atTop Filter.atBot := by
    simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.atTop_mul_const ht tendsto_natCast_atTop_atTop)
  exact le_antisymm
    (ge_of_tendsto (Real.tendsto_exp_atBot.comp h2) (Filter.Eventually.of_forall hstep))
    measureReal_nonneg
private theorem measureReal_ge_le_of_mgf_bennettPhi {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {Y : Ω → ℝ} {C lam t : ℝ} (hC : 0 < C)
    (hlam0 : 0 ≤ lam) (ht : 0 ≤ t)
    (hint : ∀ θ : ℝ, 0 ≤ θ → Integrable (fun ω ↦ Real.exp (θ * Y ω)) ν)
    (hmgf : ∀ θ : ℝ, 0 ≤ θ → mgf Y ν θ ≤ Real.exp ((lam / C ^ 2) * bennettPhi (C * θ))) :
    ν.real {ω | t ≤ Y ω} ≤ Real.exp (-t ^ 2 / (2 * (lam + C * t / 3))) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [measureReal_le_one]
  · rcases hlam0.eq_or_lt with rfl | hlam_pos
    · have h1 : ∀ θ : ℝ, 0 ≤ θ → mgf Y ν θ ≤ 1 := fun θ hθ ↦ by simpa using hmgf θ hθ
      rw [measureReal_ge_eq_zero_of_mgf_le_one hint h1 ht_pos]; exact (Real.exp_pos _).le
    · set u : ℝ := C * t / lam; have hu : 0 ≤ u := by positivity
      set θ : ℝ := Real.log (1 + u) / C
      have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg (by linarith)) hC.le
      have hCθ : C * θ = Real.log (1 + u) := by dsimp only [θ]; field_simp [hC.ne']
      calc
        ν.real {ω | t ≤ Y ω} ≤ Real.exp (-θ * t) * mgf Y ν θ :=
          measure_ge_le_exp_mul_mgf t hθ (hint θ hθ)
        _ ≤ Real.exp (-θ * t) * Real.exp ((lam / C ^ 2) * bennettPhi (C * θ)) := by
          gcongr; exact hmgf θ hθ
        _ = Real.exp (-(lam / C ^ 2) * bennettRate u) := by
          rw [← Real.exp_add]; congr 1
          have hdual := mul_sub_bennettPhi_log_one_add (u := u) (by linarith)
          have ht_eq : t = lam * u / C := by dsimp only [u]; field_simp [hlam_pos.ne', hC.ne']
          rw [hCθ, ht_eq]
          have halg : -θ * (lam * u / C) + lam / C ^ 2 * bennettPhi (Real.log (1 + u)) =
              -(lam / C ^ 2) * (Real.log (1 + u) * u - bennettPhi (Real.log (1 + u))) := by
            dsimp only [θ]; field_simp [hC.ne']; ring
          rw [halg, hdual]
        _ ≤ Real.exp (-t ^ 2 / (2 * (lam + C * t / 3))) := by
          refine Real.exp_le_exp.mpr ?_
          have hrate := mul_le_mul_of_nonneg_left (bernstein_rate_le_bennettRate hu)
            (show 0 ≤ lam / C ^ 2 by positivity)
          have halg : (lam / C ^ 2) * (u ^ 2 / (2 * (1 + u / 3))) =
              t ^ 2 / (2 * (lam + C * t / 3)) := by
            dsimp only [u]; have hd1 : (2 * (1 + C * t / lam / 3) : ℝ) ≠ 0 := by positivity
            have hd2 : (2 * (lam + C * t / 3) : ℝ) ≠ 0 := by positivity
            field_simp [hC.ne', hlam_pos.ne', hd1, hd2]
          linarith [halg, show -t ^ 2 / (2 * (lam + C * t / 3)) =
            -(t ^ 2 / (2 * (lam + C * t / 3))) by ring,
            show -(lam / C ^ 2) * bennettRate u = -((lam / C ^ 2) * bennettRate u) by ring]

/-- **Upper-tail McDiarmid–Warnke bound for antitone observables on `bernoulliPiMeasure`**. -/
theorem measureReal_ge_add_le_of_antitone_bernoulliPiMeasure {J : Type*} [Fintype J]
    (p : J → unitInterval) {f : (J → Bool) → ℝ} {c : J → ℝ} {lam t : ℝ} (hf_anti : Antitone f)
    (hc : ∀ (α : J) (z z' : J → Bool), (∀ β, β ≠ α → z β = z' β) → |f z - f z'| ≤ c α)
    (hlam : ∑ α : J, c α ^ 2 * (p α : ℝ) ≤ lam) (ht : 0 ≤ t) :
    (bernoulliPiMeasure p).real {z | (∫ u, f u ∂(bernoulliPiMeasure p)) + t ≤ f z} ≤
      Real.exp (-t ^ 2 / (2 * lam)) := by
  classical
  set m : ℝ := ∫ u, f u ∂(bernoulliPiMeasure p); let Y : (J → Bool) → ℝ := fun z ↦ f z - m
  have hmgf_anti : ∀ {θ : ℝ}, 0 ≤ θ →
      ∫ z, Real.exp (θ * Y z) ∂(bernoulliPiMeasure p) ≤
        Real.exp (θ ^ 2 * (∑ α : J, c α ^ 2 * (p α : ℝ)) / 2) := fun {θ} hθ ↦ by
    have h := mgf_patch_induction p f (fun α a b ↦ b ≤ a ∧ a - b ≤ c α)
      (fun α ↦ θ ^ 2 * (c α ^ 2 * (p α : ℝ)) / 2) θ
      (fun s' α w₀ w₁ _ hw hw₀ hw₁ ↦ by
        refine ⟨integral_mono Integrable.of_finite Integrable.of_finite fun z ↦ hf_anti fun j ↦ ?_,
          ?_⟩
        · by_cases hjs : j ∈ s'
          · simp [hjs]
          · by_cases hja : j = α
            · subst hja; simp [hjs, hw₀, hw₁]
            · simp [hjs, hw j hja]
        · rw [← integral_sub Integrable.of_finite Integrable.of_finite]
          exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans
            ((integral_mono Integrable.of_finite Integrable.of_finite fun z ↦
              hc α _ _ fun β hβ ↦ by by_cases hbs : β ∈ s' <;> simp [hbs, hw β hβ]).trans_eq
                (by simp [integral_const]))))
      (fun α a b ⟨hba, habc⟩ ↦ by
        set d : ℝ := a - b; have hd0 : 0 ≤ d := sub_nonneg.mpr hba
        rw [show (p α : ℝ) * Real.exp (θ * (1 - (p α : ℝ)) * (b - a)) +
            (1 - (p α : ℝ)) * Real.exp (-θ * (p α : ℝ) * (b - a)) =
          (1 - (p α : ℝ)) * Real.exp ((p α : ℝ) * (θ * d)) +
            (p α : ℝ) * Real.exp (-(1 - (p α : ℝ)) * (θ * d)) by dsimp only [d]; ring_nf]
        refine (bernoulli_tilt_antitone_le_exp (p α).2 (mul_nonneg hθ hd0)).trans
          (Real.exp_le_exp.mpr ?_)
        rw [show (p α : ℝ) * (θ * d) ^ 2 / 2 = (θ ^ 2 * (p α : ℝ) / 2) * d ^ 2 by ring,
          show θ ^ 2 * (c α ^ 2 * (p α : ℝ)) / 2 = (θ ^ 2 * (p α : ℝ) / 2) * c α ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 habc 2)
          (div_nonneg (mul_nonneg (sq_nonneg θ) (p α).2.1) zero_le_two))
    rwa [← Finset.sum_div, ← Finset.mul_sum] at h
  rw [show ({z : J → Bool | m + t ≤ f z} : Set (J → Bool)) = {z | t ≤ Y z} by
    ext z; simp [Y, le_sub_iff_add_le']]
  have hlam0 : 0 ≤ ∑ α : J, c α ^ 2 * (p α : ℝ) :=
    Finset.sum_nonneg fun α _ ↦ mul_nonneg (sq_nonneg _) (p α).2.1
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [measureReal_le_one]
  · rcases (hlam0.trans hlam).eq_or_lt with hlam_z | hlam_pos
    · have hmgf1 : ∀ θ : ℝ, 0 ≤ θ → mgf Y (bernoulliPiMeasure p) θ ≤ 1 := fun θ hθ ↦ by
        have hz : ∑ α : J, c α ^ 2 * (p α : ℝ) = 0 := le_antisymm (hlam.trans hlam_z.symm.le) hlam0
        change ∫ z, Real.exp (θ * Y z) ∂(bernoulliPiMeasure p) ≤ 1; simpa [hz] using hmgf_anti hθ
      rw [measureReal_ge_eq_zero_of_mgf_le_one (fun _ _ ↦ Integrable.of_finite) hmgf1 ht_pos]
      exact (Real.exp_pos _).le
    · set θ : ℝ := t / lam; have hθ : 0 ≤ θ := div_nonneg ht_pos.le hlam_pos.le
      calc
        (bernoulliPiMeasure p).real {z | t ≤ Y z}
          ≤ Real.exp (-θ * t) * mgf Y (bernoulliPiMeasure p) θ :=
            measure_ge_le_exp_mul_mgf t hθ Integrable.of_finite
        _ ≤ Real.exp (-θ * t) * Real.exp (θ ^ 2 * lam / 2) := by
            gcongr
            exact (hmgf_anti hθ).trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlam (sq_nonneg θ)) zero_le_two))
        _ = Real.exp (-t ^ 2 / (2 * lam)) := by
            rw [← Real.exp_add]; congr 1; dsimp only [θ]; field_simp [hlam_pos.ne']; ring
/-- **Upper-tail Bernstein/Bennett McDiarmid–Warnke bound on `bernoulliPiMeasure`**. -/
theorem measureReal_ge_add_le_div_three_bernoulliPiMeasure {J : Type*} [Fintype J]
    (p : J → unitInterval) {f : (J → Bool) → ℝ} {c : J → ℝ} {C lam t : ℝ}
    (hc : ∀ (α : J) (z z' : J → Bool), (∀ β, β ≠ α → z β = z' β) → |f z - f z'| ≤ c α)
    (hC0 : 0 ≤ C) (hcC : ∀ α, c α ≤ C) (hlam : ∑ α : J, c α ^ 2 * (p α : ℝ) ≤ lam) (ht : 0 ≤ t) :
    (bernoulliPiMeasure p).real {z | (∫ u, f u ∂(bernoulliPiMeasure p)) + t ≤ f z} ≤
      Real.exp (-t ^ 2 / (2 * (lam + C * t / 3))) := by
  classical
  set m : ℝ := ∫ u, f u ∂(bernoulliPiMeasure p); let Y : (J → Bool) → ℝ := fun z ↦ f z - m
  rw [show ({z : J → Bool | m + t ≤ f z} : Set (J → Bool)) = {z | t ≤ Y z} by
    ext z; simp [Y, le_sub_iff_add_le']]
  have hlam0 : 0 ≤ lam :=
    (Finset.sum_nonneg fun α _ ↦ mul_nonneg (sq_nonneg _) (p α).2.1).trans hlam
  rcases hC0.eq_or_lt with rfl | hC_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp [measureReal_le_one]
    · have hf_const : ∀ z z' : J → Bool, f z = f z' := fun z z' ↦ by
        have hpatch : ∀ s : Finset J, f (fun j ↦ if j ∈ s then z' j else z j) = f z := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert α s' _ ih =>
            refine (sub_eq_zero.mp (abs_nonpos_iff.mp ((hc α _ _ fun β hβ ↦ ?_).trans
              (hcC α)))).trans ih
            simp [hβ]
        have hu := hpatch Finset.univ; simp only [Finset.mem_univ, ↓reduceIte] at hu; exact hu.symm
      have hm_eq : ∀ z, Y z = 0 := fun z ↦ by
        have hfeq : f = fun _ ↦ f z := funext fun w ↦ hf_const w z
        dsimp only [Y, m]; rw [hfeq]; simp [integral_const]
      have hempty : ({z : J → Bool | t ≤ Y z} : Set (J → Bool)) = ∅ := by
        ext z; simp [hm_eq z, ht_pos.not_ge]
      rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · refine measureReal_ge_le_of_mgf_bennettPhi hC_pos hlam0 ht (fun _ _ ↦ Integrable.of_finite)
      fun θ hθ ↦ ?_
    have h := mgf_patch_induction p f (fun α a b ↦ |b - a| ≤ c α)
      (fun α ↦ (c α ^ 2 * (p α : ℝ) / C ^ 2) * bennettPhi (C * θ)) θ
      (fun s' α w₀ w₁ _ hw _ _ ↦ by
        rw [← integral_sub Integrable.of_finite Integrable.of_finite]
        exact abs_integral_le_integral_abs.trans
          ((integral_mono Integrable.of_finite Integrable.of_finite fun z ↦
            hc α _ _ fun β hβ ↦ by by_cases hbs : β ∈ s' <;> simp [hbs, hw β hβ]).trans_eq
              (by simp [integral_const])))
      (fun α a b hab ↦ bernoulli_tilt_general_le_exp_bennettPhi (p α).2 hθ hC_pos (hcC α) hab)
    rw [← Finset.sum_mul, ← Finset.sum_div] at h
    exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hlam (sq_nonneg C)) (bennettPhi_nonneg _)))
/-- **Lower-tail Bernstein/Bennett McDiarmid–Warnke bound on `bernoulliPiMeasure`**. -/
theorem measureReal_le_sub_le_bernoulliPiMeasure {J : Type*} [Fintype J]
    (p : J → unitInterval) {f : (J → Bool) → ℝ} {c : J → ℝ} {C lam t : ℝ}
    (hc : ∀ (α : J) (z z' : J → Bool), (∀ β, β ≠ α → z β = z' β) → |f z - f z'| ≤ c α)
    (hC0 : 0 ≤ C) (hcC : ∀ α, c α ≤ C) (hlam : ∑ α : J, c α ^ 2 * (p α : ℝ) ≤ lam) (ht : 0 ≤ t) :
    (bernoulliPiMeasure p).real {z | f z ≤ (∫ u, f u ∂(bernoulliPiMeasure p)) - t} ≤
        Real.exp (-t ^ 2 / (2 * (lam + C * t / 3))) ∧
      (bernoulliPiMeasure p).real {z | f z ≤ (∫ u, f u ∂(bernoulliPiMeasure p)) - t} ≤
        Real.exp (-t ^ 2 / (2 * (lam + C * t))) := by
  have hc_neg : ∀ (α : J) (z z' : J → Bool),
      (∀ β, β ≠ α → z β = z' β) → |(-f z) - (-f z')| ≤ c α := fun α z z' h ↦ by
    rw [← neg_sub', abs_neg]; exact hc α z z' h
  have hup := measureReal_ge_add_le_div_three_bernoulliPiMeasure p (f := fun z ↦ -f z)
    hc_neg hC0 hcC hlam ht
  rw [show ({z : J → Bool | f z ≤ (∫ u, f u ∂(bernoulliPiMeasure p)) - t} : Set (J → Bool)) =
    {z | (∫ u, -f u ∂(bernoulliPiMeasure p)) + t ≤ -f z} by
      ext z; rw [integral_neg]; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
  have hlam0 : 0 ≤ lam :=
    (Finset.sum_nonneg fun α _ ↦ mul_nonneg (sq_nonneg _) (p α).2.1).trans hlam
  refine ⟨hup, hup.trans ?_⟩
  rcases (add_nonneg hlam0 (div_nonneg (mul_nonneg hC0 ht) (by norm_num : (0 : ℝ) ≤ 3))).eq_or_lt
      with hzero | hpos
  · have htC : C * t = 0 := by linarith [mul_nonneg hC0 ht]
    rw [show lam = 0 by linarith, show C * t / 3 = 0 by linarith, htC]
  · exact exp_neg_sq_div_mono ht (Or.inl hpos) (by linarith [mul_nonneg hC0 ht])
/-- **Asymmetrically weighted McDiarmid–Warnke upper-tail inequality** (antitone `f`). -/
theorem mcdiarmid_bernoulli_antitone_upper {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {ξ : J → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_meas : ∀ α, AEMeasurable (ξ α) μ)
    {f : (J → Bool) → ℝ} {c : J → ℝ} {lam t : ℝ} (hf_anti : Antitone f)
    (hc : ∀ (α : J) (z z' : J → Bool), (∀ β, β ≠ α → z β = z' β) → |f z - f z'| ≤ c α)
    (hlam : ∑ α : J, c α ^ 2 * μ.real {ω | ξ α ω = 1} ≤ lam) (ht : 0 ≤ t) :
    μ.real {ω | μ[fun u ↦ f (fun α ↦ decide (ξ α u = 1))] + t ≤
        f (fun α ↦ decide (ξ α ω = 1))} ≤ Real.exp (-t ^ 2 / (2 * lam)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rw [integral_comp_decide_eq_one_eq h_indep h_meas f]
  have htr := measureReal_comp_decide_eq_one_eq h_indep h_meas f
    (Set.Ici ((∫ z, f z ∂(bernoulliPiMeasure (bernoulliParam μ ξ))) + t))
  simp only [Set.mem_Ici] at htr; rw [htr]
  refine measureReal_ge_add_le_of_antitone_bernoulliPiMeasure (bernoulliParam μ ξ) hf_anti hc ?_ ht
  simpa only [coe_bernoulliParam] using hlam
/-- **Asymmetrically weighted McDiarmid–Warnke tail inequalities** (general `f`). -/
theorem mcdiarmid_bernoulli_general_tails {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {ξ : J → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_meas : ∀ α, AEMeasurable (ξ α) μ)
    {f : (J → Bool) → ℝ} {c : J → ℝ} {C lam t : ℝ}
    (hc : ∀ (α : J) (z z' : J → Bool), (∀ β, β ≠ α → z β = z' β) → |f z - f z'| ≤ c α)
    (hC0 : 0 ≤ C) (hcC : ∀ α, c α ≤ C) (hlam : ∑ α : J, c α ^ 2 * μ.real {ω | ξ α ω = 1} ≤ lam)
    (ht : 0 ≤ t) :
    μ.real {ω | f (fun α ↦ decide (ξ α ω = 1)) ≤
          μ[fun u ↦ f (fun α ↦ decide (ξ α u = 1))] - t} ≤
        Real.exp (-t ^ 2 / (2 * (lam + C * t))) ∧
      μ.real {ω | μ[fun u ↦ f (fun α ↦ decide (ξ α u = 1))] + t ≤
          f (fun α ↦ decide (ξ α ω = 1))} ≤
        Real.exp (-t ^ 2 / (2 * (lam + C * t))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hlam' : ∑ α : J, c α ^ 2 * (bernoulliParam μ ξ α : ℝ) ≤ lam := by
    simpa only [coe_bernoulliParam] using hlam
  rw [integral_comp_decide_eq_one_eq h_indep h_meas f]
  set m : ℝ := ∫ z, f z ∂(bernoulliPiMeasure (bernoulliParam μ ξ))
  have hlo := measureReal_comp_decide_eq_one_eq h_indep h_meas f (Set.Iic (m - t))
  have hhi := measureReal_comp_decide_eq_one_eq h_indep h_meas f (Set.Ici (m + t))
  simp only [Set.mem_Iic, Set.mem_Ici] at hlo hhi; rw [hlo, hhi]
  have hc_neg : ∀ (α : J) (z z' : J → Bool),
      (∀ β, β ≠ α → z β = z' β) → |(-f z) - (-f z')| ≤ c α := fun α z z' h ↦ by
    rw [← neg_sub', abs_neg]; exact hc α z z' h
  have hset : ({z : J → Bool | m + t ≤ f z} : Set (J → Bool)) =
      {z | -f z ≤ (∫ u, -f u ∂(bernoulliPiMeasure (bernoulliParam μ ξ))) - t} := by
    ext z; rw [integral_neg]; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  exact ⟨(measureReal_le_sub_le_bernoulliPiMeasure (bernoulliParam μ ξ) hc hC0 hcC hlam' ht).2,
    hset ▸ (measureReal_le_sub_le_bernoulliPiMeasure (bernoulliParam μ ξ) (f := fun z ↦ -f z)
      hc_neg hC0 hcC hlam' ht).2⟩

end BoundedDifferences
/-! ### 4. Warnke's Bounded-Overlap Concentration Inequality -/
section BoundedOverlap
/-- Maximum overlap degree `max_{β ∈ J} |{α ∈ J : ¬ Disjoint (S α) (S β)}|` of `J : Finset ι`. -/
def overlapCount {ι O : Type*} [DecidableEq O] (S : ι → Finset O) (J : Finset ι) : ℕ :=
  J.sup fun β ↦ (J.filter fun α ↦ ¬Disjoint (S α) (S β)).card
/-- Definitional unfolding of `overlapCount`. -/
theorem overlapCount_def {ι O : Type*} [DecidableEq O] (S : ι → Finset O) (J : Finset ι) :
    overlapCount S J = J.sup fun β ↦ (J.filter fun α ↦ ¬Disjoint (S α) (S β)).card := rfl
/-- `overlapCount` vanishes on `J = ∅`. -/
@[simp, grind =]
theorem overlapCount_empty {ι O : Type*} [DecidableEq O] (S : ι → Finset O) :
    overlapCount S ∅ = 0 := rfl
/-- `overlapCount S` is monotone under subfamily inclusion. -/
theorem overlapCount_mono {ι O : Type*} [DecidableEq O] (S : ι → Finset O) {J₁ J₂ : Finset ι}
    (h : J₁ ⊆ J₂) : overlapCount S J₁ ≤ overlapCount S J₂ :=
  Finset.sup_le fun _ hβ ↦ (Finset.card_le_card (Finset.filter_subset_filter _ h)).trans
    (Finset.le_sup (f := fun b ↦ (J₂.filter fun α ↦ ¬Disjoint (S α) (S b)).card) (h hβ))
/-- Maximum partial sum `max {∑ α ∈ J, Y α | J ⊆ L ∧ (overlapCount S J : ℝ) ≤ C}` (`0` if
`C < 0`). -/
noncomputable def boundedOverlapMax {ι O : Type*} [DecidableEq O] (L : Finset ι)
    (S : ι → Finset O) (C : ℝ) (Y : ι → ℝ) : ℝ := by
  classical
  exact (L.powerset.filter fun J ↦ (overlapCount S J : ℝ) ≤ C).fold max 0 (fun J ↦ ∑ α ∈ J, Y α)
/-- Definitional unfolding of `boundedOverlapMax`. -/
theorem boundedOverlapMax_def {ι O : Type*} [DecidableEq O] (L : Finset ι)
    (S : ι → Finset O) (C : ℝ) (Y : ι → ℝ) : boundedOverlapMax L S C Y = by
      classical
      exact (L.powerset.filter fun J ↦ (overlapCount S J : ℝ) ≤ C).fold max 0
        (fun J ↦ ∑ α ∈ J, Y α) := rfl
private theorem boundedOverlapMax_congr {ι O O' : Type*} [DecidableEq O] [DecidableEq O']
    {L : Finset ι} {S : ι → Finset O} {S' : ι → Finset O'} {C : ℝ} {Y Y' : ι → ℝ}
    (hov : ∀ J ⊆ L, overlapCount S J = overlapCount S' J) (hY : ∀ α ∈ L, Y α = Y' α) :
    boundedOverlapMax L S C Y = boundedOverlapMax L S' C Y' := by
  classical
  have hflt : (L.powerset.filter fun J ↦ (overlapCount S J : ℝ) ≤ C) =
      L.powerset.filter fun J ↦ (overlapCount S' J : ℝ) ≤ C :=
    Finset.filter_congr fun J hJ ↦ by rw [hov J (Finset.mem_powerset.mp hJ)]
  rw [boundedOverlapMax_def, boundedOverlapMax_def, hflt]
  exact Finset.fold_congr fun J hJ ↦ Finset.sum_congr rfl fun α hα ↦
    hY α (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1 hα)
/-- Any subfamily `K ⊆ L` with `(overlapCount S K : ℝ) ≤ C` has sum at most `boundedOverlapMax`. -/
theorem sum_le_boundedOverlapMax {ι O : Type*} [DecidableEq O] {L K : Finset ι}
    {S : ι → Finset O} {C : ℝ} (Y : ι → ℝ) (hKL : K ⊆ L) (hK : (overlapCount S K : ℝ) ≤ C) :
    ∑ α ∈ K, Y α ≤ boundedOverlapMax L S C Y := by
  classical
  rw [boundedOverlapMax_def, Finset.le_fold_max]
  exact Or.inr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKL, hK⟩, le_rfl⟩
/-- Attainment of `boundedOverlapMax L S C Y` for `0 ≤ C`. -/
theorem exists_mem_eq_boundedOverlapMax {ι O : Type*} [DecidableEq O] (L : Finset ι)
    (S : ι → Finset O) {C : ℝ} (hC : 0 ≤ C) (Y : ι → ℝ) :
    ∃ J ⊆ L, (overlapCount S J : ℝ) ≤ C ∧ boundedOverlapMax L S C Y = ∑ α ∈ J, Y α := by
  classical
  let valid := L.powerset.filter fun J ↦ (overlapCount S J : ℝ) ≤ C
  have hemp : (∅ : Finset ι) ∈ valid := by simp [valid, hC]
  have heq_sup : boundedOverlapMax L S C Y = valid.sup' ⟨∅, hemp⟩ (fun J ↦ ∑ α ∈ J, Y α) := by
    rw [boundedOverlapMax_def]; refine le_antisymm ?_ (Finset.sup'_le _ _ fun J hJ ↦ ?_)
    · rw [Finset.fold_max_le]
      exact ⟨by simpa using Finset.le_sup' (fun J ↦ ∑ α ∈ J, Y α) hemp,
        fun J hJ ↦ Finset.le_sup' (fun J ↦ ∑ α ∈ J, Y α) hJ⟩
    · rw [Finset.le_fold_max]; exact Or.inr ⟨J, hJ, le_rfl⟩
  rcases Finset.exists_mem_eq_sup' ⟨∅, hemp⟩ (fun J ↦ ∑ α ∈ J, Y α) with ⟨J, hJ, hmax⟩
  rcases Finset.mem_filter.mp hJ with ⟨hJL, hJC⟩
  exact ⟨J, Finset.mem_powerset.mp hJL, hJC, heq_sup.trans hmax⟩
/-- Monotonicity of `boundedOverlapMax` in the ambient index set `L` for `0 ≤ C`. -/
theorem boundedOverlapMax_mono_subset {ι O : Type*} [DecidableEq O] {L₁ L₂ : Finset ι}
    (S : ι → Finset O) {C : ℝ} (Y : ι → ℝ) (hL : L₁ ⊆ L₂) (hC : 0 ≤ C) :
    boundedOverlapMax L₁ S C Y ≤ boundedOverlapMax L₂ S C Y := by
  rcases exists_mem_eq_boundedOverlapMax L₁ S hC Y with ⟨J, hJL₁, hJC, heq⟩
  exact heq ▸ sum_le_boundedOverlapMax Y (hJL₁.trans hL) hJC
private theorem mgf_boundedOverlapMax_le_bernoulliPiMeasure {ι Q : Type*} [Fintype Q]
    [DecidableEq Q] (p : Q → unitInterval) (L : Finset ι) (S : ι → Finset Q) {C μ_bar : ℝ}
    (hC : 0 < C) (hμ : ∑ α ∈ L, ∫ z, (∏ j ∈ S α, bernoulliCoord j z) ∂(bernoulliPiMeasure p) ≤
      μ_bar) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ z, Real.exp (θ * boundedOverlapMax L S C (fun α ↦ ∏ j ∈ S α, bernoulliCoord j z))
      ∂(bernoulliPiMeasure p) ≤ Real.exp ((μ_bar / C) * (Real.exp (C * θ) - 1)) := by
  classical
  let y : ι → (Q → Bool) → ℝ := fun α z ↦ ∏ j ∈ S α, bernoulliCoord j z
  let Z : Finset ι → (Q → Bool) → ℝ := fun K z ↦ boundedOverlapMax K S C (fun α ↦ y α z)
  have hy01 : ∀ α z, y α z = 0 ∨ y α z = 1 := fun α z ↦ by
    by_cases hz : ∀ j ∈ S α, z j = true
    · exact Or.inr (Finset.prod_eq_one fun j hj ↦ by simp [hz j hj, bernoulliCoord_apply])
    · push Not at hz; rcases hz with ⟨j, hj, hzj⟩
      exact Or.inl (Finset.prod_eq_zero hj
        (by simp [Bool.eq_false_iff.mpr hzj, bernoulliCoord_apply]))
  have hy_nn : ∀ α z, 0 ≤ y α z := fun α z ↦ by rcases hy01 α z with h | h <;> simp [h]
  let φ : ℝ → ℝ := fun r ↦ ∫ z, Real.exp (r * Z L z) ∂(bernoulliPiMeasure p)
  have hφ_deriv : ∀ r : ℝ,
      HasDerivAt φ (∫ z, Z L z * Real.exp (r * Z L z) ∂(bernoulliPiMeasure p)) r := fun r ↦ by
    rw [show φ = fun s ↦ ∑ z : Q → Bool,
      bernoulliMass (fun j ↦ (p j : ℝ)) z * Real.exp (s * Z L z) from
        funext fun s ↦ integral_bernoulliPiMeasure p _, integral_bernoulliPiMeasure]
    refine HasDerivAt.fun_sum fun z _ ↦ ?_
    exact (show HasDerivAt (fun s : ℝ ↦ Real.exp (s * Z L z)) (Z L z * Real.exp (r * Z L z)) r by
      simpa [mul_comm] using ((hasDerivAt_id r).mul_const (Z L z)).exp).const_mul _
  have hpt_bound : ∀ r : ℝ, 0 ≤ r → ∀ z : Q → Bool, Z L z * Real.exp (r * Z L z) ≤
      ∑ α ∈ L, y α z * (Real.exp (C * r) * Real.exp (r * Z (L \
        L.filter (fun γ ↦ ¬Disjoint (S γ) (S α))) z)) := by
    intro r _ z
    rcases exists_mem_eq_boundedOverlapMax L S hC.le (fun α ↦ y α z) with ⟨J₀, hJ₀L, hJ₀C, hZ_eq⟩
    set Jstar := J₀.filter fun α ↦ y α z = 1
    have hJsL : Jstar ⊆ L := (Finset.filter_subset _ J₀).trans hJ₀L
    have hJsC : (overlapCount S Jstar : ℝ) ≤ C :=
      (Nat.cast_le.mpr (overlapCount_mono S (Finset.filter_subset _ J₀))).trans hJ₀C
    have hZ_card : Z L z = (Jstar.card : ℝ) := by
      change boundedOverlapMax L S C (fun α ↦ y α z) = (Jstar.card : ℝ); rw [hZ_eq]
      have hsplit : ∑ α ∈ J₀, y α z = ∑ α ∈ Jstar, y α z := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ J₀) fun α hαJ₀ hαnot ↦ ?_
        exact (hy01 α z).resolve_right fun h1 ↦ hαnot (Finset.mem_filter.mpr ⟨hαJ₀, h1⟩)
      rw [hsplit, Finset.sum_congr rfl fun α hα ↦ (Finset.mem_filter.mp hα).2,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hstep_α : ∀ α ∈ Jstar, Real.exp (r * Z L z) ≤ y α z *
        (Real.exp (C * r) * Real.exp (r * Z (L \ L.filter (fun γ ↦ ¬Disjoint (S γ) (S α))) z)) := by
      intro α hα; set Nα := L.filter fun γ ↦ ¬Disjoint (S γ) (S α)
      have hy1 : y α z = 1 := (Finset.mem_filter.mp hα).2
      have hsdiff_le : ((Jstar \ Nα).card : ℝ) ≤ Z (L \ Nα) z := by
        rw [show ((Jstar \ Nα).card : ℝ) = ∑ γ ∈ Jstar \ Nα, y γ z by
          rw [Finset.sum_congr rfl fun γ hγ ↦ (Finset.mem_filter.mp (Finset.sdiff_subset hγ)).2,
            Finset.sum_const, nsmul_eq_mul, mul_one]]
        exact sum_le_boundedOverlapMax (fun γ ↦ y γ z)
          (Finset.sdiff_subset_sdiff hJsL (Finset.Subset.refl _))
          ((Nat.cast_le.mpr (overlapCount_mono S Finset.sdiff_subset)).trans hJsC)
      have hinter_le : ((Jstar ∩ Nα).card : ℝ) ≤ C := by
        rw [show Jstar ∩ Nα = Jstar.filter (fun γ ↦ ¬Disjoint (S γ) (S α)) by
          ext γ; simp only [Finset.mem_inter, Finset.mem_filter, Nα]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hJsL h1, h2⟩⟩]
        exact (Nat.cast_le.mpr (Finset.le_sup
          (f := fun β ↦ (Jstar.filter fun γ ↦ ¬Disjoint (S γ) (S β)).card) hα)).trans hJsC
      have hcard : (Jstar.card : ℝ) = ((Jstar \ Nα).card : ℝ) + ((Jstar ∩ Nα).card : ℝ) := by
        exact_mod_cast (Finset.card_sdiff_add_card_inter Jstar Nα).symm
      rw [hy1, one_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hZ_card, hcard, hsdiff_le, hinter_le])
    calc
      Z L z * Real.exp (r * Z L z) = ∑ _α ∈ Jstar, Real.exp (r * Z L z) := by
        rw [hZ_card, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ α ∈ Jstar, y α z * (Real.exp (C * r) * Real.exp (r * Z (L \
            L.filter (fun γ ↦ ¬Disjoint (S γ) (S α))) z)) := Finset.sum_le_sum hstep_α
      _ ≤ ∑ α ∈ L, y α z * (Real.exp (C * r) * Real.exp (r * Z (L \
            L.filter (fun γ ↦ ¬Disjoint (S γ) (S α))) z)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hJsL fun α _ _ ↦
            mul_nonneg (hy_nn α z) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hdiff_ineq : ∀ r : ℝ, 0 ≤ r →
      ∫ z, Z L z * Real.exp (r * Z L z) ∂(bernoulliPiMeasure p) ≤
        μ_bar * Real.exp (C * r) * φ r := fun r hr ↦ by
    calc
      ∫ z, Z L z * Real.exp (r * Z L z) ∂(bernoulliPiMeasure p)
        ≤ ∫ z, (∑ α ∈ L, y α z * (Real.exp (C * r) * Real.exp (r * Z (L \
            L.filter (fun γ ↦ ¬Disjoint (S γ) (S α))) z))) ∂(bernoulliPiMeasure p) :=
          integral_mono Integrable.of_finite Integrable.of_finite (hpt_bound r hr)
      _ = ∑ α ∈ L, Real.exp (C * r) * ∫ z, y α z * Real.exp (r * Z (L \
            L.filter (fun γ ↦ ¬Disjoint (S γ) (S α))) z) ∂(bernoulliPiMeasure p) := by
          rw [integral_finsetSum L fun _ _ ↦ Integrable.of_finite]
          refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp only; ring)
      _ ≤ ∑ α ∈ L, Real.exp (C * r) * ((∫ z, y α z ∂(bernoulliPiMeasure p)) * φ r) := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          let Nα := L.filter fun γ ↦ ¬Disjoint (S γ) (S α)
          rw [integral_mul_of_disjoint_coords p (S α : Set Q)
            (f := y α) (g := fun z ↦ Real.exp (r * Z (L \ Nα) z))
            (fun z z' h ↦ Finset.prod_congr rfl fun j hj ↦ by simp [h j hj, bernoulliCoord_apply])
            (fun z z' h ↦ by
              congr 1; congr 1
              exact boundedOverlapMax_congr (fun _ _ ↦ rfl) fun γ hγ ↦
                Finset.prod_congr rfl fun j hjγ ↦ by
                  rcases Finset.mem_sdiff.mp hγ with ⟨hγL, hγnot⟩
                  have hdisj : Disjoint (S γ) (S α) := by
                    by_contra hnd; exact hγnot (Finset.mem_filter.mpr ⟨hγL, hnd⟩)
                  simp [h j (Finset.disjoint_left.mp hdisj hjγ), bernoulliCoord_apply])]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
            (integral_nonneg fun z ↦ hy_nn α z)) (Real.exp_pos _).le
          exact integral_mono Integrable.of_finite Integrable.of_finite fun z ↦
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (boundedOverlapMax_mono_subset S _ Finset.sdiff_subset hC.le) hr)
      _ = Real.exp (C * r) * (∑ α ∈ L, ∫ z, y α z ∂(bernoulliPiMeasure p)) * φ r := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      _ ≤ μ_bar * Real.exp (C * r) * φ r := by
          have hφ0 : 0 ≤ φ r := integral_nonneg fun _ ↦ (Real.exp_pos _).le
          have hle : Real.exp (C * r) * (∑ α ∈ L, ∫ z, y α z ∂(bernoulliPiMeasure p)) * φ r ≤
              Real.exp (C * r) * μ_bar * φ r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ (Real.exp_pos (C * r)).le) hφ0
          linarith [hle, show Real.exp (C * r) * μ_bar * φ r = μ_bar * Real.exp (C * r) * φ r
            by ring]
  let g : ℝ → ℝ := fun r ↦ Real.exp (-(μ_bar / C) * (Real.exp (C * r) - 1))
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (-(μ_bar * Real.exp (C * r)) * g r) r := fun r ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (C * s) - 1) (C * Real.exp (C * r)) r := by
      simpa [mul_comm] using (((hasDerivAt_id r).const_mul C).exp).sub_const 1
    have h2 : HasDerivAt (fun s : ℝ ↦ -(μ_bar / C) * (Real.exp (C * s) - 1))
        (-(μ_bar * Real.exp (C * r))) r := by
      convert h1.const_mul (-(μ_bar / C)) using 1; field_simp [hC.ne']
    simpa [g, mul_comm] using h2.exp
  let ψ : ℝ → ℝ := fun r ↦ φ r * g r
  have hψ_deriv : ∀ r : ℝ,
      HasDerivAt ψ ((∫ z, Z L z * Real.exp (r * Z L z) ∂(bernoulliPiMeasure p) -
        μ_bar * Real.exp (C * r) * φ r) * g r) r := fun r ↦ by
    convert (hφ_deriv r).mul (hg_deriv r) using 1; ring
  have hψ_anti : AntitoneOn ψ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun r _ ↦ (hψ_deriv r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hψ_deriv r).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]; intro r (hr : 0 < r); rw [(hψ_deriv r).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hdiff_ineq r hr.le)) (Real.exp_pos _).le
  have hψθ : ψ θ ≤ 1 := (show ψ 0 = 1 by simp [ψ, φ, g, integral_const]) ▸
    hψ_anti (Set.mem_Ici.mpr le_rfl) hθ hθ
  have hmul := mul_le_mul_of_nonneg_right hψθ
    (Real.exp_pos ((μ_bar / C) * (Real.exp (C * θ) - 1))).le
  rw [show ψ θ * Real.exp ((μ_bar / C) * (Real.exp (C * θ) - 1)) = φ θ by
    dsimp only [ψ, g]; rw [mul_assoc, ← Real.exp_add]; simp, one_mul] at hmul
  exact hmul
private theorem subtype_finset_disjoint_and_prod {O : Type*} [DecidableEq O] (A : Finset O) :
    (∀ s t : Finset O, s ⊆ A →
      (Disjoint (A.attach.filter fun j ↦ j.1 ∈ s) (A.attach.filter fun j ↦ j.1 ∈ t) ↔
        Disjoint s t)) ∧
    (∀ (s : Finset O), s ⊆ A → ∀ g : O → ℝ,
      (∏ j ∈ A.attach.filter (fun j ↦ j.1 ∈ s), g j.1) = ∏ i ∈ s, g i) :=
  ⟨fun _ _ hsA ↦ by
    simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun h x hxs hxt ↦ h (a := ⟨x, hsA hxs⟩) hxs hxt, fun h _ hjs hjt ↦ h hjs hjt⟩,
   fun _ hsA _ ↦ Finset.prod_bij (fun j _ ↦ j.1) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, hsA hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi⟩, rfl⟩)
    (fun _ _ ↦ rfl)⟩
/-- **Warnke's bounded-overlap concentration inequality**. -/
theorem measureReal_boundedOverlapMax_ge_le {Ω ι O : Type*} [MeasurableSpace Ω] [DecidableEq O]
    {μ : Measure Ω} {ξ : O → Ω → ℝ} (h_indep : iIndepFun ξ μ) (L : Finset ι) (S : ι → Finset O)
    (h_meas : ∀ i, AEMeasurable (ξ i) μ) (h01 : ∀ i, ∀ᵐ ω ∂μ, ξ i ω = 0 ∨ ξ i ω = 1)
    {μ_bar C t : ℝ} (hμ : ∑ α ∈ L, μ[fun ω ↦ ∏ i ∈ S α, ξ i ω] ≤ μ_bar) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    μ.real {ω | μ_bar + t ≤ boundedOverlapMax L S C (fun α ↦ ∏ i ∈ S α, ξ i ω)} ≤
        Real.exp (-t ^ 2 / (2 * C * (μ_bar + t / 3))) ∧
      μ.real {ω | μ_bar + t ≤ boundedOverlapMax L S C (fun α ↦ ∏ i ∈ S α, ξ i ω)} ≤
        Real.exp (-t ^ 2 / (2 * C * (μ_bar + t))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let A : Finset O := L.biUnion S; let ξA : ↥A → Ω → ℝ := fun j ω ↦ ξ j.1 ω
  have hA_indep : iIndepFun ξA μ := h_indep.precomp Subtype.val_injective
  have hA_meas : ∀ j : ↥A, AEMeasurable (ξA j) μ := fun j ↦ h_meas j.1
  have hA_01 : ∀ j : ↥A, ∀ᵐ ω ∂μ, ξA j ω = 0 ∨ ξA j ω = 1 := fun j ↦ h01 j.1
  let SA : ι → Finset ↥A := fun α ↦ A.attach.filter fun j ↦ j.1 ∈ S α
  have hsubA : ∀ α ∈ L, S α ⊆ A := fun α hα ↦ Finset.subset_biUnion_of_mem S hα
  obtain ⟨hdisj_br, hprod_br⟩ := subtype_finset_disjoint_and_prod A
  have hov_eq : ∀ J ⊆ L, overlapCount SA J = overlapCount S J := fun J hJL ↦ by
    rw [overlapCount_def, overlapCount_def]
    refine Finset.sup_congr rfl fun β _ ↦ congrArg Finset.card (Finset.filter_congr fun α hα ↦ ?_)
    rw [hdisj_br (S α) (S β) (hsubA α (hJL hα))]
  have hZ_eq : ∀ ω, boundedOverlapMax L SA C (fun α ↦ ∏ j ∈ SA α, ξA j ω) =
      boundedOverlapMax L S C (fun α ↦ ∏ i ∈ S α, ξ i ω) := fun ω ↦
    boundedOverlapMax_congr hov_eq fun α hα ↦ hprod_br (S α) (hsubA α hα) (fun i ↦ ξ i ω)
  simp_rw [← hZ_eq]; let p := bernoulliParam μ ξA
  have hμ_p : ∑ α ∈ L, ∫ z, (∏ j ∈ SA α, bernoulliCoord j z) ∂(bernoulliPiMeasure p) ≤ μ_bar := by
    have heq : ∀ α ∈ L, ∫ z, (∏ j ∈ SA α, bernoulliCoord j z) ∂(bernoulliPiMeasure p) =
        μ[fun ω ↦ ∏ i ∈ S α, ξ i ω] := fun α hα ↦ by
      rw [← integral_comp_bernoulliVec_eq hA_indep hA_meas hA_01 (fun v ↦ ∏ j ∈ SA α, v j)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        hprod_br (S α) (hsubA α hα) (fun i ↦ ξ i ω))
    rwa [Finset.sum_congr rfl heq]
  rw [show μ.real {ω | μ_bar + t ≤ boundedOverlapMax L SA C (fun α ↦ ∏ j ∈ SA α, ξA j ω)} =
    (bernoulliPiMeasure p).real {z | μ_bar + t ≤
      boundedOverlapMax L SA C (fun α ↦ ∏ j ∈ SA α, bernoulliCoord j z)} by
    simpa only [Set.mem_Ici] using measureReal_comp_bernoulliVec_eq hA_indep hA_meas hA_01
      (fun v ↦ boundedOverlapMax L SA C (fun α ↦ ∏ j ∈ SA α, v j)) (Set.Ici (μ_bar + t))]
  have hμ0 : 0 ≤ μ_bar := (Finset.sum_nonneg fun α _ ↦ integral_nonneg fun z ↦
    Finset.prod_nonneg fun j _ ↦ (bernoulliCoord_mem_Icc j z).1).trans hμ_p
  have hmain : (bernoulliPiMeasure p).real {z | μ_bar + t ≤
        boundedOverlapMax L SA C (fun α ↦ ∏ j ∈ SA α, bernoulliCoord j z)} ≤
      Real.exp (-t ^ 2 / (2 * C * (μ_bar + t / 3))) := by
    rcases hC.eq_or_lt with rfl | hC_pos
    · simp [measureReal_le_one]
    · let Y : (↥A → Bool) → ℝ :=
        fun z ↦ boundedOverlapMax L SA C (fun α ↦ ∏ j ∈ SA α, bernoulliCoord j z) - μ_bar
      rw [show ({z : ↥A → Bool | μ_bar + t ≤
          boundedOverlapMax L SA C (fun α ↦ ∏ j ∈ SA α, bernoulliCoord j z)} : Set (↥A → Bool)) =
          {z | t ≤ Y z} by ext z; simp [Y, le_sub_iff_add_le']]
      have hben := measureReal_ge_le_of_mgf_bennettPhi hC_pos (mul_nonneg hC_pos.le hμ0) ht
        (fun _ _ ↦ Integrable.of_finite) fun θ hθ ↦ by
          change ∫ z, Real.exp (θ * Y z) ∂(bernoulliPiMeasure p) ≤ _
          simp_rw [show ∀ z, Real.exp (θ * Y z) = Real.exp (-θ * μ_bar) *
              Real.exp (θ * boundedOverlapMax L SA C (fun α ↦ ∏ j ∈ SA α, bernoulliCoord j z))
            from fun z ↦ by dsimp only [Y]; rw [← Real.exp_add]; congr 1; ring]
          rw [integral_const_mul]
          refine (mul_le_mul_of_nonneg_left
            (mgf_boundedOverlapMax_le_bernoulliPiMeasure p L SA hC_pos hμ_p hθ)
              (Real.exp_pos _).le).trans_eq ?_
          rw [← Real.exp_add, bennettPhi_def]; congr 1; field_simp [hC_pos.ne']; ring
      rwa [show 2 * (C * μ_bar + C * t / 3) = 2 * C * (μ_bar + t / 3) by ring] at hben
  refine ⟨hmain, hmain.trans ?_⟩
  rcases hC.eq_or_lt with rfl | hC_pos
  · simp
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · refine Real.exp_le_exp.mpr ?_
      have hdiv : t ^ 2 / (2 * C * (μ_bar + t)) ≤ t ^ 2 / (2 * C * (μ_bar + t / 3)) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      linarith [show -t ^ 2 / (2 * C * (μ_bar + t / 3)) =
        -(t ^ 2 / (2 * C * (μ_bar + t / 3))) by ring,
        show -t ^ 2 / (2 * C * (μ_bar + t)) = -(t ^ 2 / (2 * C * (μ_bar + t))) by ring]
/-- Subset-family specialization (`L : Finset (Finset O)`, `S = id`) of Warnke's inequality. -/
theorem measureReal_boundedOverlapMax_id_ge_le {Ω O : Type*} [MeasurableSpace Ω] [DecidableEq O]
    {μ : Measure Ω} {ξ : O → Ω → ℝ} (h_indep : iIndepFun ξ μ) (L : Finset (Finset O))
    (h_meas : ∀ i, AEMeasurable (ξ i) μ) (h01 : ∀ i, ∀ᵐ ω ∂μ, ξ i ω = 0 ∨ ξ i ω = 1)
    {μ_bar C t : ℝ} (hμ : ∑ α ∈ L, μ[fun ω ↦ ∏ i ∈ α, ξ i ω] ≤ μ_bar) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    μ.real {ω | μ_bar + t ≤ boundedOverlapMax L id C (fun α ↦ ∏ i ∈ α, ξ i ω)} ≤
      Real.exp (-t ^ 2 / (2 * C * (μ_bar + t))) :=
  (measureReal_boundedOverlapMax_ge_le h_indep L id h_meas h01 hμ hC ht).2
end BoundedOverlap
/-! ### 5. Krivelevich's Maximal Disjoint-Witness Tail and MGF Bounds -/
section DisjointWitness
/-- Maximum cardinality `max {#M | M ⊆ J ∧ PairwiseDisjoint M Q_sub ∧ ∀ α ∈ M, X_ind α = 1}` of an
active pairwise-disjoint witness subfamily. -/
noncomputable def disjointWitnessMax {ι Q : Type*} (J : Finset ι) (Q_sub : ι → Finset Q)
    (X_ind : ι → ℝ) : ℕ := by
  classical
  exact (J.powerset.filter fun M : Finset ι ↦
    (M : Set ι).PairwiseDisjoint Q_sub ∧ ∀ α ∈ M, X_ind α = 1).sup Finset.card
/-- Definitional unfolding of `disjointWitnessMax`. -/
theorem disjointWitnessMax_def {ι Q : Type*} (J : Finset ι) (Q_sub : ι → Finset Q)
    (X_ind : ι → ℝ) : disjointWitnessMax J Q_sub X_ind = by
      classical
      exact (J.powerset.filter fun M : Finset ι ↦
        (M : Set ι).PairwiseDisjoint Q_sub ∧ ∀ α ∈ M, X_ind α = 1).sup Finset.card := rfl
/-- `disjointWitnessMax` vanishes on `J = ∅`. -/
@[simp, grind =]
theorem disjointWitnessMax_empty {ι Q : Type*} (Q_sub : ι → Finset Q) (X_ind : ι → ℝ) :
    disjointWitnessMax ∅ Q_sub X_ind = 0 := by
  classical simp [disjointWitnessMax_def]
/-- `disjointWitnessMax J Q_sub X_ind` never exceeds `J.card`. -/
theorem disjointWitnessMax_le_card {ι Q : Type*} (J : Finset ι) (Q_sub : ι → Finset Q)
    (X_ind : ι → ℝ) : disjointWitnessMax J Q_sub X_ind ≤ J.card := by
  classical
  rw [disjointWitnessMax_def]
  exact Finset.sup_le fun _ hM ↦
    Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1)
/-- Any pairwise-disjoint active subfamily `M ⊆ J` has cardinality at most `disjointWitnessMax`. -/
theorem card_le_disjointWitnessMax {ι Q : Type*} {J M : Finset ι} {Q_sub : ι → Finset Q}
    {X_ind : ι → ℝ} (hMJ : M ⊆ J) (hdisj : (M : Set ι).PairwiseDisjoint Q_sub)
    (hact : ∀ α ∈ M, X_ind α = 1) : M.card ≤ disjointWitnessMax J Q_sub X_ind := by
  classical
  rw [disjointWitnessMax_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMJ, hdisj, hact⟩)
/-- Attainment of `disjointWitnessMax J Q_sub X_ind` by a pairwise-disjoint active subfamily. -/
theorem exists_eq_disjointWitnessMax {ι Q : Type*} (J : Finset ι) (Q_sub : ι → Finset Q)
    (X_ind : ι → ℝ) : ∃ M ⊆ J, (M : Set ι).PairwiseDisjoint Q_sub ∧ (∀ α ∈ M, X_ind α = 1) ∧
      M.card = disjointWitnessMax J Q_sub X_ind := by
  classical
  let valid := J.powerset.filter fun M : Finset ι ↦
    (M : Set ι).PairwiseDisjoint Q_sub ∧ ∀ α ∈ M, X_ind α = 1
  rcases Finset.exists_mem_eq_sup valid ⟨∅, by simp [valid]⟩ Finset.card with ⟨M, hM, heq⟩
  rcases Finset.mem_filter.mp hM with ⟨hMJ, hdisj, hact⟩
  exact ⟨M, Finset.mem_powerset.mp hMJ, hdisj, hact, heq.symm⟩
private theorem factorial_mul_sum_powersetCard_prod_le {ι : Type*} (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ α ∈ J, 0 ≤ a α) (k : ℕ) :
    (k.factorial : ℝ) * ∑ M ∈ J.powersetCard k, ∏ α ∈ M, a α ≤ (∑ α ∈ J, a α) ^ k := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ M ∈ J.powersetCard (k + 1), ∏ α ∈ M, a α ≤
        (∑ β ∈ J, a β) * ∑ M' ∈ J.powersetCard k, ∏ α ∈ M', a α := by
      have h1 : ∀ M ∈ J.powersetCard (k + 1), ((k + 1 : ℕ) : ℝ) * (∏ α ∈ M, a α) =
          ∑ β ∈ J, if β ∈ M then a β * ∏ α ∈ M.erase β, a α else 0 := fun M hM ↦ by
        rcases Finset.mem_powersetCard.mp hM with ⟨hMJ, hMcard⟩
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hMJ,
          Finset.sum_congr rfl fun β hβ ↦ Finset.mul_prod_erase M a hβ,
          Finset.sum_const, hMcard, nsmul_eq_mul]
      rw [Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun β hβJ ↦ ?_; rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (ha β hβJ)
      have hbij : (∑ M ∈ (J.powersetCard (k + 1)).filter (β ∈ ·), ∏ α ∈ M.erase β, a α) =
          ∑ M' ∈ (J.erase β).powersetCard k, ∏ α ∈ M', a α :=
        Finset.sum_bij (fun M _ ↦ M.erase β)
          (fun M hM ↦ by
            rcases Finset.mem_filter.mp hM with ⟨hMp, hβM⟩
            rcases Finset.mem_powersetCard.mp hMp with ⟨hMJ, hMc⟩
            exact Finset.mem_powersetCard.mpr
              ⟨Finset.erase_subset_erase β hMJ, by rw [Finset.card_erase_of_mem hβM, hMc]; omega⟩)
          (fun M₁ hM₁ M₂ hM₂ heq ↦ by
            rw [← Finset.insert_erase (Finset.mem_filter.mp hM₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp hM₂).2, heq])
          (fun M' hM' ↦ by
            rcases Finset.mem_powersetCard.mp hM' with ⟨hM'J, hM'c⟩
            have hβnot : β ∉ M' := fun h ↦ Finset.notMem_erase β J (hM'J h)
            exact ⟨insert β M', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.insert_subset_iff.mpr ⟨hβJ, hM'J.trans (Finset.erase_subset β J)⟩,
                by rw [Finset.card_insert_of_notMem hβnot, hM'c]⟩,
              Finset.mem_insert_self β M'⟩, Finset.erase_insert hβnot⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powersetCard_mono (Finset.erase_subset β J))
        fun M' hM' _ ↦ Finset.prod_nonneg fun α hα ↦ ha α ((Finset.mem_powersetCard.mp hM').1 hα)
    calc
      ((k + 1).factorial : ℝ) * ∑ M ∈ J.powersetCard (k + 1), ∏ α ∈ M, a α
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ M ∈ J.powersetCard (k + 1), ∏ α ∈ M, a α) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ (k.factorial : ℝ) * ((∑ β ∈ J, a β) * ∑ M' ∈ J.powersetCard k, ∏ α ∈ M', a α) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ β ∈ J, a β) * ((k.factorial : ℝ) * ∑ M' ∈ J.powersetCard k, ∏ α ∈ M', a α) := by ring
      _ ≤ (∑ β ∈ J, a β) * (∑ β ∈ J, a β) ^ k := mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg ha)
      _ = (∑ β ∈ J, a β) ^ (k + 1) := by rw [pow_succ']
private theorem choose_disjointWitnessMax_le_bernoulliPiMeasure {ι Q : Type*} [Fintype Q]
    (p : Q → unitInterval) (J : Finset ι) (QA : ι → Finset Q) (k : ℕ) :
    ∫ z, ((disjointWitnessMax J QA (fun α ↦ ∏ j ∈ QA α, bernoulliCoord j z)).choose k : ℝ)
        ∂(bernoulliPiMeasure p) ≤
      (∑ α ∈ J, ∫ z, (∏ j ∈ QA α, bernoulliCoord j z) ∂(bernoulliPiMeasure p)) ^ k /
        (k.factorial : ℝ) := by
  classical
  let y : ι → (Q → Bool) → ℝ := fun α z ↦ ∏ j ∈ QA α, bernoulliCoord j z
  let P_filt := (J.powersetCard k).filter fun M : Finset ι ↦ (M : Set ι).PairwiseDisjoint QA
  have hpt : ∀ z : Q → Bool, ((disjointWitnessMax J QA (fun α ↦ y α z)).choose k : ℝ) ≤
      ∑ M ∈ P_filt, ∏ α ∈ M, y α z := fun z ↦ by
    rcases exists_eq_disjointWitnessMax J QA (fun α ↦ y α z) with ⟨Mstar, hMsJ, hdisj, hact, hc⟩
    rw [show ((disjointWitnessMax J QA (fun α ↦ y α z)).choose k : ℝ) =
        ∑ _M ∈ Mstar.powersetCard k, (1 : ℝ) by rw [← hc, ← Finset.card_powersetCard]; simp,
      Finset.sum_congr rfl fun M hM ↦
        (Finset.prod_eq_one fun α hα ↦ hact α ((Finset.mem_powersetCard.mp hM).1 hα)).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun M hM ↦ Finset.mem_filter.mpr ⟨Finset.powersetCard_mono hMsJ hM,
        hdisj.subset (Finset.mem_powersetCard.mp hM).1⟩)
      fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun j _ ↦
        (bernoulliCoord_mem_Icc j z).1
  calc
    ∫ z, ((disjointWitnessMax J QA (fun α ↦ y α z)).choose k : ℝ) ∂(bernoulliPiMeasure p)
      ≤ ∫ z, (∑ M ∈ P_filt, ∏ α ∈ M, y α z) ∂(bernoulliPiMeasure p) :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = ∑ M ∈ P_filt, ∏ α ∈ M, ∫ z, y α z ∂(bernoulliPiMeasure p) := by
        rw [integral_finsetSum P_filt fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun M hM ↦ ?_
        have hdisj : (M : Set ι).PairwiseDisjoint QA := (Finset.mem_filter.mp hM).2
        have hbiU : ∀ z : Q → Bool, (∏ α ∈ M, y α z) = ∏ j ∈ M.biUnion QA, bernoulliCoord j z :=
          fun z ↦ (Finset.prod_biUnion hdisj).symm
        simp_rw [hbiU]
        rw [integral_prod_bernoulliCoord p (M.biUnion QA), Finset.prod_biUnion hdisj]
        exact Finset.prod_congr rfl fun α _ ↦ (integral_prod_bernoulliCoord p (QA α)).symm
    _ ≤ ∑ M ∈ J.powersetCard k, ∏ α ∈ M, ∫ z, y α z ∂(bernoulliPiMeasure p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun z ↦
            Finset.prod_nonneg fun j _ ↦ (bernoulliCoord_mem_Icc j z).1
    _ ≤ (∑ α ∈ J, ∫ z, y α z ∂(bernoulliPiMeasure p)) ^ k / (k.factorial : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_comm]
        exact factorial_mul_sum_powersetCard_prod_le J _
          (fun _ _ ↦ integral_nonneg fun z ↦
            Finset.prod_nonneg fun j _ ↦ (bernoulliCoord_mem_Icc j z).1) k
private theorem disjointWitnessMax_moment_and_tail {Ω ι Q : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Q → Ω → ℝ} (h_indep : iIndepFun ξ μ) (J : Finset ι)
    (Q_sub : ι → Finset Q) (h_meas : ∀ i, AEMeasurable (ξ i) μ)
    (h01 : ∀ i, ∀ᵐ ω ∂μ, ξ i ω = 0 ∨ ξ i ω = 1) (k : ℕ) :
    (Integrable (fun ω ↦
        ((disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω)).choose k : ℝ)) μ ∧
      μ[fun ω ↦ ((disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω)).choose k : ℝ)] ≤
        (μ[fun ω ↦ ∑ α ∈ J, ∏ i ∈ Q_sub α, ξ i ω]) ^ k / (k.factorial : ℝ)) ∧
    μ.real {ω | k ≤ disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω)} ≤
      (μ[fun ω ↦ ∑ α ∈ J, ∏ i ∈ Q_sub α, ξ i ω]) ^ k / (k.factorial : ℝ) := by
  classical
  let A : Finset Q := J.biUnion Q_sub; let ξA : ↥A → Ω → ℝ := fun j ω ↦ ξ j.1 ω
  have hA_indep : iIndepFun ξA μ := h_indep.precomp Subtype.val_injective
  have hA_meas : ∀ j : ↥A, AEMeasurable (ξA j) μ := fun j ↦ h_meas j.1
  have hA_01 : ∀ j : ↥A, ∀ᵐ ω ∂μ, ξA j ω = 0 ∨ ξA j ω = 1 := fun j ↦ h01 j.1
  let QA : ι → Finset ↥A := fun α ↦ A.attach.filter fun j ↦ j.1 ∈ Q_sub α
  have hsubA : ∀ α ∈ J, Q_sub α ⊆ A := fun α hα ↦ Finset.subset_biUnion_of_mem Q_sub hα
  obtain ⟨hdisj_br, hprod_br⟩ := subtype_finset_disjoint_and_prod A
  have hX₀_eq : ∀ ω, disjointWitnessMax J QA (fun α ↦ ∏ j ∈ QA α, ξA j ω) =
      disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω) := fun ω ↦ by
    rw [disjointWitnessMax_def, disjointWitnessMax_def]; congr 1
    refine Finset.filter_congr fun M hM ↦ ?_; have hMJ : M ⊆ J := Finset.mem_powerset.mp hM
    refine and_congr
      ⟨fun h x hx y hy hne ↦ (hdisj_br _ _ (hsubA x (hMJ hx))).mp (h hx hy hne),
       fun h x hx y hy hne ↦ (hdisj_br _ _ (hsubA x (hMJ hx))).mpr (h hx hy hne)⟩
      (forall₂_congr fun α hα ↦ by
        change (∏ j ∈ QA α, ξ j.1 ω) = 1 ↔ (∏ i ∈ Q_sub α, ξ i ω) = 1
        rw [hprod_br (Q_sub α) (hsubA α (hMJ hα)) (fun i ↦ ξ i ω)])
  let G : (↥A → ℝ) → ℝ := fun v ↦
    ((disjointWitnessMax J QA (fun α ↦ ∏ j ∈ QA α, v j)).choose k : ℝ)
  have hint : Integrable (fun ω ↦
      ((disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω)).choose k : ℝ)) μ := by
    simp_rw [← hX₀_eq]; exact integrable_comp_bernoulliVec hA_indep hA_meas hA_01 G
  have hmean_eq : μ[fun ω ↦ ∑ α ∈ J, ∏ i ∈ Q_sub α, ξ i ω] =
      ∑ α ∈ J, ∫ z, (∏ j ∈ QA α, bernoulliCoord j z)
        ∂(bernoulliPiMeasure (bernoulliParam μ ξA)) := by
    rw [show (fun ω ↦ ∑ α ∈ J, ∏ i ∈ Q_sub α, ξ i ω) = fun ω ↦ ∑ α ∈ J, ∏ j ∈ QA α, ξA j ω from
      funext fun ω ↦ Finset.sum_congr rfl fun α hα ↦
        (hprod_br (Q_sub α) (hsubA α hα) (fun i ↦ ξ i ω)).symm,
      integral_comp_bernoulliVec_eq hA_indep hA_meas hA_01 (fun v ↦ ∑ α ∈ J, ∏ j ∈ QA α, v j),
      integral_finsetSum J fun _ _ ↦ Integrable.of_finite]
  have hmom_p := choose_disjointWitnessMax_le_bernoulliPiMeasure (bernoulliParam μ ξA) J QA k
  refine ⟨⟨hint, by
    simp_rw [← hX₀_eq]
    rw [integral_comp_bernoulliVec_eq hA_indep hA_meas hA_01 G, hmean_eq]; exact hmom_p⟩, ?_⟩
  have hev : ({ω : Ω | k ≤ disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω)} : Set Ω) =
      {ω | G (fun j ↦ ξA j ω) ∈ Set.Ici (1 : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ici, G, hX₀_eq ω]
    set m := disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω)
    exact ⟨fun hm ↦ by exact_mod_cast Nat.choose_pos hm, fun h1 ↦ by
      by_contra hlt
      linarith [show (m.choose k : ℝ) = 0 by
        exact_mod_cast Nat.choose_eq_zero_of_lt (not_le.mp hlt)]⟩
  let S_p : Set (↥A → Bool) := {w | G (fun j ↦ bernoulliCoord j w) ∈ Set.Ici (1 : ℝ)}
  rw [hev, measureReal_comp_bernoulliVec_eq hA_indep hA_meas hA_01 G (Set.Ici 1),
    ← integral_indicator_one (measurableSet_boolPi S_p), hmean_eq]
  refine (integral_mono Integrable.of_finite Integrable.of_finite fun z ↦ ?_).trans hmom_p
  by_cases hz : z ∈ S_p
  · rw [Set.indicator_of_mem hz, Pi.one_apply]; exact hz
  · rw [Set.indicator_of_notMem hz]; exact Nat.cast_nonneg _
/-- **Expected binomial-moment bound for `disjointWitnessMax`**. -/
theorem integral_choose_disjointWitnessMax_le {Ω ι Q : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Q → Ω → ℝ} (h_indep : iIndepFun ξ μ) (J : Finset ι)
    (Q_sub : ι → Finset Q) (h_meas : ∀ i, AEMeasurable (ξ i) μ)
    (h01 : ∀ i, ∀ᵐ ω ∂μ, ξ i ω = 0 ∨ ξ i ω = 1) (k : ℕ) :
    Integrable (fun ω ↦
        ((disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω)).choose k : ℝ)) μ ∧
      μ[fun ω ↦ ((disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω)).choose k : ℝ)] ≤
        (μ[fun ω ↦ ∑ α ∈ J, ∏ i ∈ Q_sub α, ξ i ω]) ^ k / (k.factorial : ℝ) :=
  (disjointWitnessMax_moment_and_tail h_indep J Q_sub h_meas h01 k).1
/-- **Krivelevich's maximal pairwise-disjoint witness tail bound**. -/
theorem measureReal_disjointWitnessMax_ge_le {Ω ι Q : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Q → Ω → ℝ} (h_indep : iIndepFun ξ μ) (J : Finset ι)
    (Q_sub : ι → Finset Q) (h_meas : ∀ i, AEMeasurable (ξ i) μ)
    (h01 : ∀ i, ∀ᵐ ω ∂μ, ξ i ω = 0 ∨ ξ i ω = 1) (k : ℕ) :
    μ.real {ω | k ≤ disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω)} ≤
      (μ[fun ω ↦ ∑ α ∈ J, ∏ i ∈ Q_sub α, ξ i ω]) ^ k / (k.factorial : ℝ) :=
  (disjointWitnessMax_moment_and_tail h_indep J Q_sub h_meas h01 k).2
/-- **Poissonian MGF bound for `disjointWitnessMax`**. -/
theorem mgf_disjointWitnessMax_le_exp {Ω ι Q : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Q → Ω → ℝ} (h_indep : iIndepFun ξ μ) (J : Finset ι)
    (Q_sub : ι → Finset Q) (h_meas : ∀ i, AEMeasurable (ξ i) μ)
    (h01 : ∀ i, ∀ᵐ ω ∂μ, ξ i ω = 0 ∨ ξ i ω = 1) {μ_up θ : ℝ}
    (hμ : μ[fun ω ↦ ∑ α ∈ J, ∏ i ∈ Q_sub α, ξ i ω] ≤ μ_up) (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦
        Real.exp (θ * (disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω) : ℝ))) μ ∧
      mgf (fun ω ↦ (disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω) : ℝ)) μ θ ≤
        Real.exp (μ_up * (Real.exp θ - 1)) := by
  classical
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let X₀ : Ω → ℕ := fun ω ↦ disjointWitnessMax J Q_sub (fun α ↦ ∏ i ∈ Q_sub α, ξ i ω)
  have hbinom : ∀ ω : Ω, Real.exp (θ * (X₀ ω : ℝ)) =
      ∑ k ∈ Finset.range (J.card + 1), ((X₀ ω).choose k : ℝ) * (Real.exp θ - 1) ^ k := fun ω ↦ by
    have hexp_pow : Real.exp (θ * (X₀ ω : ℝ)) = ((Real.exp θ - 1) + 1) ^ (X₀ ω) := by
      rw [sub_add_cancel, ← Real.exp_nat_mul, mul_comm]
    have hsub : Finset.range (X₀ ω + 1) ⊆ Finset.range (J.card + 1) :=
      Finset.range_mono (Nat.add_le_add_right (disjointWitnessMax_le_card J Q_sub _) 1)
    rw [hexp_pow, add_pow, Finset.sum_subset hsub fun k _ hk ↦ by
      have hgt : X₀ ω < k :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (not_lt.mp (mt Finset.mem_range.mpr hk))
      change (Real.exp θ - 1) ^ k * 1 ^ (X₀ ω - k) * ↑((X₀ ω).choose k) = 0
      simp [Nat.choose_eq_zero_of_lt hgt]]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm_int : ∀ k ∈ Finset.range (J.card + 1),
      Integrable (fun ω ↦ ((X₀ ω).choose k : ℝ) * (Real.exp θ - 1) ^ k) μ := fun k _ ↦
    (integral_choose_disjointWitnessMax_le h_indep J Q_sub h_meas h01 k).1.mul_const _
  have hint : Integrable (fun ω ↦ Real.exp (θ * (X₀ ω : ℝ))) μ := by
    simp_rw [hbinom]; exact integrable_finsetSum _ hterm_int
  refine ⟨hint, ?_⟩
  change ∫ ω, Real.exp (θ * (X₀ ω : ℝ)) ∂μ ≤ Real.exp (μ_up * (Real.exp θ - 1))
  simp_rw [hbinom]; rw [integral_finsetSum _ hterm_int]
  have hm0 : 0 ≤ μ[fun ω ↦ ∑ α ∈ J, ∏ i ∈ Q_sub α, ξ i ω] := by
    have hA : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ ξ i ω := fun i ↦
      (ae_mem_Icc_of_eq_zero_or_one (h01 i)).mono fun _ h ↦ h.1
    refine integral_nonneg_of_ae ?_; let A : Finset Q := J.biUnion Q_sub
    filter_upwards [(Filter.eventually_all_finset A).2 fun i _ ↦ hA i] with ω hω
    exact Finset.sum_nonneg fun α hα ↦ Finset.prod_nonneg fun i hi ↦
      hω i (Finset.mem_biUnion.mpr ⟨α, hα, hi⟩)
  have he0 : 0 ≤ Real.exp θ - 1 := sub_nonneg.mpr (Real.one_le_exp hθ)
  calc
    (∑ k ∈ Finset.range (J.card + 1), ∫ ω, ((X₀ ω).choose k : ℝ) * (Real.exp θ - 1) ^ k ∂μ)
      = ∑ k ∈ Finset.range (J.card + 1), (∫ ω, ((X₀ ω).choose k : ℝ) ∂μ) * (Real.exp θ - 1) ^ k :=
        Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _
    _ ≤ ∑ k ∈ Finset.range (J.card + 1),
          ((μ[fun ω ↦ ∑ α ∈ J, ∏ i ∈ Q_sub α, ξ i ω]) ^ k / (k.factorial : ℝ)) *
            (Real.exp θ - 1) ^ k :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (integral_choose_disjointWitnessMax_le h_indep J Q_sub h_meas h01 k).2 (pow_nonneg he0 k)
    _ ≤ ∑ k ∈ Finset.range (J.card + 1), (μ_up * (Real.exp θ - 1)) ^ k / (k.factorial : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_; rw [mul_pow, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0 hμ k) (pow_nonneg he0 k))
          (Nat.cast_nonneg _)
    _ ≤ Real.exp (μ_up * (Real.exp θ - 1)) :=
        Real.sum_le_exp_of_nonneg (mul_nonneg (hm0.trans hμ) he0) (J.card + 1)

end DisjointWitness

end Papers.arxiv_2504_06076
