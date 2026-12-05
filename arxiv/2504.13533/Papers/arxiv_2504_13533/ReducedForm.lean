module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, Gustavo Posta, and Imre Péter
   Tóth, "Spectral Gap for the Stochastic Exchange Model", arXiv:2504.13533 (v2),
   https://arxiv.org/abs/2504.13533, DOI: https://doi.org/10.1016/j.spa.2025.104769. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_13533.Simplex

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Reduced Dirichlet form, weighted projections, weight bounds, and polynomial comparison

This module develops the reduced Dirichlet form `G_{γ,N}` and its spectral gap `Γ_{γ,N}`
appearing in the inductive reduction of the stochastic exchange model, together with the
weighted coordinate projection operator `P^{(γ)}`, the averaged weight function `W^{(γ)}`,
the comparison and concavity estimates of Section 4, and the quadratic polynomial lower-bound
objects `m_N^{(γ)}`, `W̃^{(γ)}`, `P̃^{(γ)}`, and `G̃_{γ,N}`. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.13533».sliceWeight`: single-coordinate jump weight `w^{(γ)}_N`.
* `Papers.«arxiv-2504.13533».avgWeight`: averaged jump weight `W^{(γ)}`.
* `Papers.«arxiv-2504.13533».weightedProjOp`: weighted coordinate projection `P^{(γ)}`.
* `Papers.«arxiv-2504.13533».reducedForm`: reduced Dirichlet form `G_{γ,N}`.
* `Papers.«arxiv-2504.13533».reducedGap`: spectral gap `Γ_{γ,N}` of `G_{γ,N}`.
* `Papers.«arxiv-2504.13533».inner_weightedProjOp_le`: comparison of `P^{(γ)}` against `P^{(0)}`.
* `Papers.«arxiv-2504.13533».avgWeight_bounds`: sharp concavity bounds for `W^{(γ)}`.
* `Papers.«arxiv-2504.13533».rpow_one_add_ge_quadratic`: quadratic lower bound for `(1 + x)^γ`.
* `Papers.«arxiv-2504.13533».polyWeight`: quadratic polynomial weight `m_N^{(γ)}`.
* `Papers.«arxiv-2504.13533».polyAvgWeight`: averaged polynomial weight `W̃^{(γ)}`.
* `Papers.«arxiv-2504.13533».polyWeightedProjOp`: polynomial weighted projection `P̃^{(γ)}`.
* `Papers.«arxiv-2504.13533».polyReducedForm`: polynomial reduced Dirichlet form `G̃_{γ,N}`.

## Source correspondence

From `arXiv:2504.13533v2` (`SESGv2.tex`, Sections 2 and 4):
* Definition `\label{fformdef}` (`\label{find2}`, `\label{find3}`) ->
  `sliceWeight`, `reducedForm`.
* Definition `\label{gapdefinition}` -> `reducedGap`.
* Equations `\label{pgdef}`, `\label{pg2}`, `\label{wgdef}`, `\label{difform}`, `\label{SIMCAS}`
  -> `weightedProjOp`, `avgWeight`, `inner_weightedProjOp_self_eq`,
  `reducedForm_eq_avgWeight_sub_weightedProjOp`, `reducedForm_zero_eq`, `reducedForm_one_eq`.
* Lemma `\label{projL}` (`\label{proj2}`) -> `inner_weightedProjOp_le`.
* Lemma `\label{weight}` (`\label{wlb1}`) -> `avgWeight_bounds`.
* Lemma `\label{comp1}` (`\label{com}`) -> `rpow_one_add_ge_quadratic`.
* Equations `\label{WELOBND}`, `\label{wabnd1B}`, `\label{wabnd1}`, `\label{wabnd2}`,
  `\label{Dtodef}` and Remark `\label{GTREM}` -> `polyWeight`, `polyAvgWeight`,
  `polyWeightedProjOp`, `polyReducedForm`, `reducedForm_ge_polyReducedForm`,
  `le_reducedGap_of_polyReducedForm`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2504_13533

/-! ### Private Hilbert-space helpers for averaged weighted projections -/

section PrivateHelpers

private theorem ratio_rpow_nonneg {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ ((N : ℝ) / ((N : ℝ) - 1)) ^ γ := by
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  exact Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) γ

private theorem coord_mem_Icc {N : ℕ} {η : EuclideanSpace ℝ (Fin N)}
    (hη : η ∈ energySimplex N 1) (k : Fin N) : η k ∈ Set.Icc (0 : ℝ) N :=
  ⟨(mem_energySimplex_iff.mp hη).1 k,
    by simpa only [mul_one] using coord_le_of_mem_energySimplex hη k⟩

private theorem coeFn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (F : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, F i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x hadd hsum
    simp only [Pi.add_apply] at hadd; rw [hadd, hsum, Finset.sum_insert ha]

private theorem integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs_int, hfs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact ⟨hfa.add hfs_int, by rw [integral_add hfa hfs_int, hfs_eq]⟩

private def avgMulProjOp (N : ℕ) (u : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hum : Measurable u)
    (hub : ∀ k : Fin N, ∀ᵐ η ∂uniformSimplexMeasure N 1, |u (η k)| ≤ C) :
    EnergySpace N 1 →L[ℝ] EnergySpace N 1 :=
  (1 / (N : ℝ)) • ∑ k : Fin N,
    (mulBoundedOp (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C hC
      (hum.comp (PiLp.continuous_apply 2 _ k).measurable) (hub k)).comp (coordProjOp N k)

private theorem avgMulProjOp_apply (N : ℕ) (u : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hum : Measurable u)
    (hub : ∀ k : Fin N, ∀ᵐ η ∂uniformSimplexMeasure N 1, |u (η k)| ≤ C) (f : EnergySpace N 1) :
    avgMulProjOp N u C hC hum hub f =
      (1 / (N : ℝ)) • ∑ k : Fin N,
        mulBoundedOp (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C hC
          (hum.comp (PiLp.continuous_apply 2 _ k).measurable) (hub k) (coordProjOp N k f) := by
  simp [avgMulProjOp]

private theorem avgMulProjOp_isSymmetric (N : ℕ) (u : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hum : Measurable u)
    (hub : ∀ k : Fin N, ∀ᵐ η ∂uniformSimplexMeasure N 1, |u (η k)| ≤ C) :
    (avgMulProjOp N u C hC hum hub).toLinearMap.IsSymmetric := by
  intro f g
  simp only [ContinuousLinearMap.coe_coe, avgMulProjOp_apply, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomm := DFunLike.congr_fun
    (mulBoundedOp_coord_comm_coordProjOp N k u C hC hum (hub k)) f
  have hsym := mulBoundedOp_isSymmetric (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C hC
    (hum.comp (PiLp.continuous_apply 2 _ k).measurable) (hub k)
  simp only [ContinuousLinearMap.comp_apply] at hcomm
  rw [hcomm, coordProjOp_symm, ← ContinuousLinearMap.coe_coe, hsym]

private theorem inner_avgMulProjOp_eq (N : ℕ) (u : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hum : Measurable u)
    (hub : ∀ k : Fin N, ∀ᵐ η ∂uniformSimplexMeasure N 1, |u (η k)| ≤ C)
    (f g : EnergySpace N 1) :
    ⟪f, avgMulProjOp N u C hC hum hub g⟫_ℝ =
      (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, u (η k) * ((coordProjOp N k f η) * (coordProjOp N k g η))
          ∂uniformSimplexMeasure N 1 := by
  rw [avgMulProjOp_apply, real_inner_smul_right, inner_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomm := DFunLike.congr_fun
    (mulBoundedOp_coord_comm_coordProjOp N k u C hC hum (hub k)) (coordProjOp N k g)
  simp only [ContinuousLinearMap.comp_apply] at hcomm
  calc ⟪f, mulBoundedOp (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C hC
          (hum.comp (PiLp.continuous_apply 2 _ k).measurable) (hub k) (coordProjOp N k g)⟫_ℝ
      = ⟪f, mulBoundedOp (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C hC
          (hum.comp (PiLp.continuous_apply 2 _ k).measurable) (hub k)
          (coordProjOp N k (coordProjOp N k g))⟫_ℝ := by rw [coordProjOp_idem]
    _ = ⟪f, coordProjOp N k (mulBoundedOp (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C hC
          (hum.comp (PiLp.continuous_apply 2 _ k).measurable) (hub k)
          (coordProjOp N k g))⟫_ℝ := by
        rw [hcomm]
    _ = ⟪coordProjOp N k f, mulBoundedOp (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C hC
          (hum.comp (PiLp.continuous_apply 2 _ k).measurable) (hub k) (coordProjOp N k g)⟫_ℝ := by
        rw [coordProjOp_symm]
    _ = ∫ η, u (η k) * (coordProjOp N k f) η * (coordProjOp N k g) η
          ∂uniformSimplexMeasure N 1 :=
        inner_mulBoundedOp_eq_integral _ _ C hC _ (hub k) (coordProjOp N k f) (coordProjOp N k g)
    _ = ∫ η, u (η k) * ((coordProjOp N k f η) * (coordProjOp N k g η))
          ∂uniformSimplexMeasure N 1 :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private theorem inner_avgMulProjOp_self_eq (N : ℕ) (u : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hum : Measurable u)
    (hub : ∀ k : Fin N, ∀ᵐ η ∂uniformSimplexMeasure N 1, |u (η k)| ≤ C) (f : EnergySpace N 1) :
    ⟪f, avgMulProjOp N u C hC hum hub f⟫_ℝ =
      (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, u (η k) * (coordProjOp N k f η) ^ 2 ∂uniformSimplexMeasure N 1 := by
  rw [inner_avgMulProjOp_eq]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private theorem coeFn_avgMulProjOp_constOne (N : ℕ) (u : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hum : Measurable u)
    (hub : ∀ k : Fin N, ∀ᵐ η ∂uniformSimplexMeasure N 1, |u (η k)| ≤ C) :
    (avgMulProjOp N u C hC hum hub (constOne N 1) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[uniformSimplexMeasure N 1] fun η ↦ (1 / (N : ℝ)) * ∑ k : Fin N, u (η k) := by
  rw [avgMulProjOp_apply]
  have h1 := Lp.coeFn_smul (1 / (N : ℝ))
    (∑ k : Fin N, mulBoundedOp (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C hC
      (hum.comp (PiLp.continuous_apply 2 _ k).measurable) (hub k)
      (coordProjOp N k (constOne N 1)))
  have h2 := coeFn_finset_sum Finset.univ
    (fun k : Fin N ↦ mulBoundedOp (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C hC
      (hum.comp (PiLp.continuous_apply 2 _ k).measurable) (hub k)
      (coordProjOp N k (constOne N 1)))
  have h3 : ∀ᵐ η ∂uniformSimplexMeasure N 1, ∀ k : Fin N,
      (mulBoundedOp (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C hC
        (hum.comp (PiLp.continuous_apply 2 _ k).measurable) (hub k) (constOne N 1)) η =
        u (η k) * (constOne N 1) η :=
    ae_all_iff.mpr fun k ↦ coeFn_mulBoundedOp _ _ C hC _ (hub k) (constOne N 1)
  filter_upwards [h1, h2, h3, coeFn_constOne N 1] with η hη1 hη2 hη3 hηc
  simp only [Pi.smul_apply, smul_eq_mul] at hη1
  rw [hη1, hη2]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coordProjOp_constOne, hη3 k, hηc, mul_one]

private theorem integrable_coord_mul_pair (N : ℕ) (k : Fin N) (u : ℝ → ℝ) (C : ℝ)
    (hum : Measurable u) (hub : ∀ᵐ η ∂uniformSimplexMeasure N 1, |u (η k)| ≤ C)
    (f g : EnergySpace N 1) :
    Integrable (fun η ↦ u (η k) * (f η * g η)) (uniformSimplexMeasure N 1) := by
  have hmem := memLp_mul_of_ae_abs_le (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C
    (hum.comp (PiLp.continuous_apply 2 _ k).measurable) hub f
  exact (hmem.integrable_mul (Lp.memLp g)).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

private theorem integrable_coord_mul_sq (N : ℕ) (k : Fin N) (u : ℝ → ℝ) (C : ℝ)
    (hum : Measurable u) (hub : ∀ᵐ η ∂uniformSimplexMeasure N 1, |u (η k)| ≤ C)
    (f : EnergySpace N 1) :
    Integrable (fun η ↦ u (η k) * f η ^ 2) (uniformSimplexMeasure N 1) :=
  (integrable_coord_mul_pair N k u C hum hub f f).congr
    (Filter.Eventually.of_forall fun _ ↦ by ring)

private theorem avg_integral_mul_sub_coordProjOp_sq (N : ℕ) (u : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hum : Measurable u)
    (hub : ∀ k : Fin N, ∀ᵐ η ∂uniformSimplexMeasure N 1, |u (η k)| ≤ C) (f : EnergySpace N 1) :
    (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, u (η k) * (f η - (coordProjOp N k f) η) ^ 2 ∂uniformSimplexMeasure N 1 =
      ∫ η, ((1 / (N : ℝ)) * ∑ k : Fin N, u (η k)) * f η ^ 2 ∂uniformSimplexMeasure N 1 -
        ⟪f, avgMulProjOp N u C hC hum hub f⟫_ℝ := by
  have hsplit : ∑ k : Fin N,
      ∫ η, u (η k) * (f η - (coordProjOp N k f) η) ^ 2 ∂uniformSimplexMeasure N 1 =
      (∑ k : Fin N, ∫ η, u (η k) * f η ^ 2 ∂uniformSimplexMeasure N 1) -
        ∑ k : Fin N,
          ∫ η, u (η k) * (coordProjOp N k f) η ^ 2 ∂uniformSimplexMeasure N 1 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ integral_mul_sub_coordProjOp_sq N k u C hC hum (hub k) f
  have hsum_int :
      (1 / (N : ℝ)) * ∑ k : Fin N, ∫ η, u (η k) * f η ^ 2 ∂uniformSimplexMeasure N 1 =
        ∫ η, ((1 / (N : ℝ)) * ∑ k : Fin N, u (η k)) * f η ^ 2 ∂uniformSimplexMeasure N 1 := by
    rw [← (integral_finset_sum_fun Finset.univ
        (fun k _ ↦ integrable_coord_mul_sq N k u C hum (hub k) f)).2, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
      dsimp only; rw [← Finset.sum_mul, mul_assoc])
  rw [hsplit, mul_sub, hsum_int, inner_avgMulProjOp_self_eq]

end PrivateHelpers

/-! ### Weights `w^{(γ)}_N`, `W^{(γ)}`, and weighted projection operator `P^{(γ)}` -/

section WeightsAndProjection

/-- The single-coordinate jump weight `w^{(γ)}_N(η) = ((N - η) / (N - 1)) ^ γ`
(Definition `\label{fformdef}`, equation `\label{find3}`). -/
def sliceWeight (γ : ℝ) (N : ℕ) (η : ℝ) : ℝ :=
  (((N : ℝ) - η) / ((N : ℝ) - 1)) ^ γ

/-- Unfolding lemma for `sliceWeight`. -/
theorem sliceWeight_def (γ : ℝ) (N : ℕ) (η : ℝ) :
    sliceWeight γ N η = (((N : ℝ) - η) / ((N : ℝ) - 1)) ^ γ := by rw [sliceWeight]

/-- At `γ = 0`, `sliceWeight 0 N η = 1`. -/
@[simp]
theorem sliceWeight_zero_exponent (N : ℕ) (η : ℝ) : sliceWeight 0 N η = 1 := by
  rw [sliceWeight_def, Real.rpow_zero]

/-- At `γ = 1`, `sliceWeight 1 N η = (N - η) / (N - 1)`. -/
@[simp]
theorem sliceWeight_one_exponent (N : ℕ) (η : ℝ) :
    sliceWeight 1 N η = ((N : ℝ) - η) / ((N : ℝ) - 1) := by
  rw [sliceWeight_def, Real.rpow_one]

/-- `sliceWeight γ N` is measurable. -/
theorem measurable_sliceWeight (γ : ℝ) (N : ℕ) : Measurable (sliceWeight γ N) := by
  have h : sliceWeight γ N = fun η ↦ (((N : ℝ) - η) / ((N : ℝ) - 1)) ^ γ :=
    funext (sliceWeight_def γ N)
  rw [h]; exact ((measurable_const.sub measurable_id).div_const _).pow_const γ

/-- `sliceWeight γ N η` is nonnegative for `2 ≤ N` and `η ≤ N`. -/
theorem sliceWeight_nonneg {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (hη : η ≤ N) :
    0 ≤ sliceWeight γ N η := by
  rw [sliceWeight_def]
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  exact Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) γ

/-- Upper bound `w^{(γ)}_N(η) ≤ (N / (N - 1)) ^ γ` for `0 ≤ γ`, `2 ≤ N`, and `0 ≤ η ≤ N`. -/
theorem sliceWeight_le_ratio {γ : ℝ} (hγ : 0 ≤ γ) {N : ℕ} (hN : 2 ≤ N) {η : ℝ}
    (hη0 : 0 ≤ η) (hηN : η ≤ N) :
    sliceWeight γ N η ≤ ((N : ℝ) / ((N : ℝ) - 1)) ^ γ := by
  rw [sliceWeight_def]
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  exact Real.rpow_le_rpow (div_nonneg (by linarith) hNm1.le)
    (div_le_div_of_nonneg_right (by linarith) hNm1.le) hγ

/-- `|sliceWeight γ N (η k)| ≤ (N / (N - 1)) ^ γ` almost everywhere under `σ_{N,1}`. -/
theorem ae_abs_sliceWeight_le {γ : ℝ} (hγ : 0 ≤ γ) {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    ∀ᵐ η ∂uniformSimplexMeasure N 1,
      |sliceWeight γ N (η k)| ≤ ((N : ℝ) / ((N : ℝ) - 1)) ^ γ := by
  filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
    with η hη
  have hIcc := coord_mem_Icc hη k
  rw [abs_of_nonneg (sliceWeight_nonneg hN hIcc.2)]
  exact sliceWeight_le_ratio hγ hN hIcc.1 hIcc.2

/-- The averaged weight `W^{(γ)}(η) = (1 / N) ∑_k w^{(γ)}_N(η_k)` (equation `\label{wgdef}`). -/
def avgWeight (γ : ℝ) (N : ℕ) (η : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, sliceWeight γ N (η k)

/-- Unfolding lemma for `avgWeight`. -/
theorem avgWeight_def (γ : ℝ) (N : ℕ) (η : EuclideanSpace ℝ (Fin N)) :
    avgWeight γ N η = (1 / (N : ℝ)) * ∑ k : Fin N, sliceWeight γ N (η k) := by rw [avgWeight]

/-- `avgWeight γ N` is measurable. -/
theorem measurable_avgWeight (γ : ℝ) (N : ℕ) : Measurable (avgWeight γ N) := by
  have h : avgWeight γ N = fun η ↦ (1 / (N : ℝ)) * ∑ k : Fin N, sliceWeight γ N (η k) :=
    funext (avgWeight_def γ N)
  rw [h]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    (measurable_sliceWeight γ N).comp (PiLp.continuous_apply 2 _ k).measurable)

/-- At `γ = 0`, `W^{(0)}(η) = 1` for `1 ≤ N`. -/
theorem avgWeight_zero_exponent {N : ℕ} (hN : 1 ≤ N) (η : EuclideanSpace ℝ (Fin N)) :
    avgWeight 0 N η = 1 := by
  rw [avgWeight_def]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hN0]

/-- At `γ = 1`, `W^{(1)}(η) = 1` on the unit-mean energy simplex `S_{N,1}` for `2 ≤ N`. -/
theorem avgWeight_one_exponent {N : ℕ} (hN : 2 ≤ N) {η : EuclideanSpace ℝ (Fin N)}
    (hη : η ∈ energySimplex N 1) : avgWeight 1 N η = 1 := by
  rw [avgWeight_def]
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hsum : ∑ k : Fin N, η k = (N : ℝ) := by
    simpa only [mul_one] using sum_of_mem_energySimplex (by omega : 1 ≤ N) hη
  have hcalc : ∑ k : Fin N, sliceWeight 1 N (η k) = (N : ℝ) := by
    simp only [sliceWeight_one_exponent, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    field_simp [hNm1]
  rw [hcalc]; field_simp [hN0]

/-- `avgWeight γ N η` is nonnegative on `S_{N,1}` for `2 ≤ N`. -/
theorem avgWeight_nonneg {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) {η : EuclideanSpace ℝ (Fin N)}
    (hη : η ∈ energySimplex N 1) : 0 ≤ avgWeight γ N η := by
  rw [avgWeight_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ sliceWeight_nonneg hN (coord_mem_Icc hη k).2)

/-- The weighted coordinate projection operator
`P^{(γ)} = (1 / N) ∑_k w^{(γ)}_N(η_k) P_k` on `H_{N,1}` (equation `\label{pgdef}`). -/
def weightedProjOp (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) :
    EnergySpace N 1 →L[ℝ] EnergySpace N 1 :=
  avgMulProjOp N (sliceWeight γ N) (((N : ℝ) / ((N : ℝ) - 1)) ^ γ) (ratio_rpow_nonneg hN)
    (measurable_sliceWeight γ N) (ae_abs_sliceWeight_le hγ hN)

/-- `P^{(γ)}` is symmetric on `EnergySpace N 1`. -/
theorem weightedProjOp_isSymmetric (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) :
    (weightedProjOp γ N hN hγ).toLinearMap.IsSymmetric :=
  avgMulProjOp_isSymmetric N (sliceWeight γ N) _ (ratio_rpow_nonneg hN)
    (measurable_sliceWeight γ N) (ae_abs_sliceWeight_le hγ hN)

/-- Bilinear form representation of `P^{(γ)}`. -/
theorem inner_weightedProjOp_eq (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (f g : EnergySpace N 1) :
    ⟪f, weightedProjOp γ N hN hγ g⟫_ℝ =
      (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, sliceWeight γ N (η k) * ((coordProjOp N k f η) * (coordProjOp N k g η))
          ∂uniformSimplexMeasure N 1 :=
  inner_avgMulProjOp_eq N (sliceWeight γ N) _ (ratio_rpow_nonneg hN)
    (measurable_sliceWeight γ N) (ae_abs_sliceWeight_le hγ hN) f g

/-- Diagonal quadratic form of `P^{(γ)}` (equation `\label{pg2}`). -/
theorem inner_weightedProjOp_self_eq (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (f : EnergySpace N 1) :
    ⟪f, weightedProjOp γ N hN hγ f⟫_ℝ =
      (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, sliceWeight γ N (η k) * (coordProjOp N k f η) ^ 2 ∂uniformSimplexMeasure N 1 :=
  inner_avgMulProjOp_self_eq N (sliceWeight γ N) _ (ratio_rpow_nonneg hN)
    (measurable_sliceWeight γ N) (ae_abs_sliceWeight_le hγ hN) f

/-- `P^{(γ)}` is positive semidefinite on `EnergySpace N 1`. -/
theorem inner_weightedProjOp_self_nonneg (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (f : EnergySpace N 1) : 0 ≤ ⟪f, weightedProjOp γ N hN hγ f⟫_ℝ := by
  rw [inner_weightedProjOp_self_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ integral_nonneg_of_ae ?_)
  filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
    with η hη
  exact mul_nonneg (sliceWeight_nonneg hN (coord_mem_Icc hη k).2) (sq_nonneg _)

/-- At `γ = 0`, `P^{(0)} f = (1 / N) • ∑_k P_k f`. -/
theorem weightedProjOp_zero_apply (N : ℕ) (hN : 2 ≤ N) (f : EnergySpace N 1) :
    weightedProjOp 0 N hN le_rfl f = (1 / (N : ℝ)) • ∑ k : Fin N, coordProjOp N k f := by
  rw [weightedProjOp, avgMulProjOp_apply]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ext1
  filter_upwards [coeFn_mulBoundedOp (uniformSimplexMeasure N 1)
    (fun η ↦ sliceWeight 0 N (η k)) _ (ratio_rpow_nonneg hN)
    ((measurable_sliceWeight 0 N).comp (PiLp.continuous_apply 2 _ k).measurable)
    (ae_abs_sliceWeight_le le_rfl hN k) (coordProjOp N k f)] with η hη
  rw [hη, sliceWeight_zero_exponent, one_mul]

/-- `P^{(0)}` fixes the constant function `1`. -/
theorem weightedProjOp_zero_constOne (N : ℕ) (hN : 2 ≤ N) :
    weightedProjOp 0 N hN le_rfl (constOne N 1) = constOne N 1 := by
  rw [weightedProjOp_zero_apply]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [coordProjOp_constOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ N (constOne N 1), smul_smul, one_div_mul_cancel hN0, one_smul]

/-- Pointwise a.e. action of `P^{(γ)}` on `constOne N 1` is `W^{(γ)}`. -/
theorem weightedProjOp_constOne (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) :
    (weightedProjOp γ N hN hγ (constOne N 1) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[uniformSimplexMeasure N 1] avgWeight γ N :=
  (coeFn_avgMulProjOp_constOne N (sliceWeight γ N) _ (ratio_rpow_nonneg hN)
    (measurable_sliceWeight γ N) (ae_abs_sliceWeight_le hγ hN)).trans
    (Filter.Eventually.of_forall fun η ↦ (avgWeight_def γ N η).symm)

end WeightsAndProjection

/-! ### Reduced Dirichlet form `G_{γ,N}` and spectral gap `Γ_{γ,N}` -/

section ReducedFormAndGap

/-- The bilinear reduced Dirichlet form `G_{γ,N}(f, g)` on `EnergySpace N 1`
(Definition `\label{fformdef}`, equation `\label{find2}`). -/
def reducedForm (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (f g : EnergySpace N 1) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N,
    ⟪f - coordProjOp N k f,
      mulBoundedOp (uniformSimplexMeasure N 1) (fun η ↦ sliceWeight γ N (η k))
        (((N : ℝ) / ((N : ℝ) - 1)) ^ γ) (ratio_rpow_nonneg hN)
        ((measurable_sliceWeight γ N).comp (PiLp.continuous_apply 2 _ k).measurable)
        (ae_abs_sliceWeight_le hγ hN k) (g - coordProjOp N k g)⟫_ℝ

/-- Integral representation of the bilinear form `reducedForm`. -/
theorem reducedForm_def (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (f g : EnergySpace N 1) :
    reducedForm γ N hN hγ f g =
      (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, sliceWeight γ N (η k) *
          ((f η - coordProjOp N k f η) * (g η - coordProjOp N k g η))
            ∂uniformSimplexMeasure N 1 := by
  rw [reducedForm]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_mulBoundedOp_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f (coordProjOp N k f),
    Lp.coeFn_sub g (coordProjOp N k g)] with η hηf hηg
  simp only [Pi.sub_apply] at hηf hηg; rw [hηf, hηg]; ring

/-- Diagonal quadratic form representation of `G_{γ,N}(f, f)` (equation `\label{find2}`). -/
theorem reducedForm_self_eq (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (f : EnergySpace N 1) :
    reducedForm γ N hN hγ f f =
      (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, sliceWeight γ N (η k) * (f η - coordProjOp N k f η) ^ 2
          ∂uniformSimplexMeasure N 1 := by
  rw [reducedForm_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- `reducedForm` is symmetric in its two arguments. -/
theorem reducedForm_symm (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (f g : EnergySpace N 1) :
    reducedForm γ N hN hγ f g = reducedForm γ N hN hγ g f := by
  rw [reducedForm_def, reducedForm_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- `reducedForm` is positive semidefinite. -/
theorem reducedForm_nonneg (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (f : EnergySpace N 1) :
    0 ≤ reducedForm γ N hN hγ f f := by
  rw [reducedForm_self_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ integral_nonneg_of_ae ?_)
  filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
    with η hη
  exact mul_nonneg (sliceWeight_nonneg hN (coord_mem_Icc hη k).2) (sq_nonneg _)

/-- Left additivity of `reducedForm`. -/
theorem reducedForm_add_left (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (f₁ f₂ g : EnergySpace N 1) :
    reducedForm γ N hN hγ (f₁ + f₂) g =
      reducedForm γ N hN hγ f₁ g + reducedForm γ N hN hγ f₂ g := by
  simp only [reducedForm, map_add, add_sub_add_comm, inner_add_left, Finset.sum_add_distrib,
    mul_add]

/-- Right additivity of `reducedForm`. -/
theorem reducedForm_add_right (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (f g₁ g₂ : EnergySpace N 1) :
    reducedForm γ N hN hγ f (g₁ + g₂) =
      reducedForm γ N hN hγ f g₁ + reducedForm γ N hN hγ f g₂ := by
  rw [reducedForm_symm, reducedForm_add_left, reducedForm_symm γ N hN hγ g₁,
    reducedForm_symm γ N hN hγ g₂]

/-- Left homogeneity of `reducedForm`. -/
theorem reducedForm_smul_left (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (c : ℝ) (f g : EnergySpace N 1) :
    reducedForm γ N hN hγ (c • f) g = c * reducedForm γ N hN hγ f g := by
  simp only [reducedForm, map_smul, ← smul_sub, real_inner_smul_left, ← Finset.mul_sum]; ring

/-- Right homogeneity of `reducedForm`. -/
theorem reducedForm_smul_right (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (c : ℝ) (f g : EnergySpace N 1) :
    reducedForm γ N hN hγ f (c • g) = c * reducedForm γ N hN hγ f g := by
  rw [reducedForm_symm, reducedForm_smul_left, reducedForm_symm]

/-- Difference representation `G_{γ,N}(f, f) = ∫ W^{(γ)} f^2 dσ_N - ⟪f, P^{(γ)} f⟫`
(equation `\label{difform}`). -/
theorem reducedForm_eq_avgWeight_sub_weightedProjOp (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (f : EnergySpace N 1) :
    reducedForm γ N hN hγ f f =
      ∫ η, avgWeight γ N η * f η ^ 2 ∂uniformSimplexMeasure N 1 -
        ⟪f, weightedProjOp γ N hN hγ f⟫_ℝ := by
  rw [reducedForm_self_eq,
    avg_integral_mul_sub_coordProjOp_sq N (sliceWeight γ N) _ (ratio_rpow_nonneg hN)
      (measurable_sliceWeight γ N) (ae_abs_sliceWeight_le hγ hN) f]
  rfl

/-- At `γ = 0`, `G_{0,N}(f, f) = ⟪f, f - P^{(0)} f⟫` (equation `\label{SIMCAS}`). -/
theorem reducedForm_zero_eq (N : ℕ) (hN : 2 ≤ N) (f : EnergySpace N 1) :
    reducedForm 0 N hN le_rfl f f = ⟪f, f - weightedProjOp 0 N hN le_rfl f⟫_ℝ := by
  rw [reducedForm_eq_avgWeight_sub_weightedProjOp, inner_sub_right]; congr 1
  calc ∫ η, avgWeight 0 N η * f η ^ 2 ∂uniformSimplexMeasure N 1
      = ∫ η, f η ^ 2 ∂uniformSimplexMeasure N 1 :=
        integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
          dsimp only; rw [avgWeight_zero_exponent (by omega : 1 ≤ N), one_mul])
    _ = ‖f‖ ^ 2 := (norm_sq_eq_integral_sq f).symm
    _ = ⟪f, f⟫_ℝ := (real_inner_self_eq_norm_sq f).symm

/-- At `γ = 1`, `G_{1,N}(f, f) = ⟪f, f - P^{(1)} f⟫` (equation `\label{SIMCAS}`). -/
theorem reducedForm_one_eq (N : ℕ) (hN : 2 ≤ N) (f : EnergySpace N 1) :
    reducedForm 1 N hN zero_le_one f f = ⟪f, f - weightedProjOp 1 N hN zero_le_one f⟫_ℝ := by
  rw [reducedForm_eq_avgWeight_sub_weightedProjOp, inner_sub_right]; congr 1
  calc ∫ η, avgWeight 1 N η * f η ^ 2 ∂uniformSimplexMeasure N 1
      = ∫ η, f η ^ 2 ∂uniformSimplexMeasure N 1 := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
          with η hη
        rw [avgWeight_one_exponent hN hη, one_mul]
    _ = ‖f‖ ^ 2 := (norm_sq_eq_integral_sq f).symm
    _ = ⟪f, f⟫_ℝ := (real_inner_self_eq_norm_sq f).symm

/-- For every `2 ≤ N`, there exists a unit-norm function in `EnergySpace N 1` orthogonal to
`constOne N 1` (witnessed by normalizing `η ↦ η 0 - 1`). -/
theorem exists_unit_orth_constOne {N : ℕ} (hN : 2 ≤ N) :
    ∃ f : EnergySpace N 1, ‖f‖ = 1 ∧ ⟪f, constOne N 1⟫_ℝ = 0 := by
  let k0 : Fin N := ⟨0, by omega⟩
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNp1 : (N : ℝ) + 1 ≠ 0 := by linarith
  have hmp := measurePreserving_coordProj hN k0
  have _ := isProbabilityMeasure_marginalMeasure hN
  have hmem : MemLp (fun η : EuclideanSpace ℝ (Fin N) ↦ η k0 - 1) 2
      (uniformSimplexMeasure N 1) := by
    refine MemLp.of_bound
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k0).sub continuous_const).aestronglyMeasurable
      (N : ℝ) ?_
    filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
      with η hη
    have hIcc := coord_mem_Icc hη k0
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hIcc.1, hIcc.2]
  let g : EnergySpace N 1 := hmem.toLp (fun η ↦ η k0 - 1)
  have hg_coe := hmem.coeFn_toLp
  have hm1 : ∫ t : ℝ, t ∂marginalMeasure N = 1 := by
    have h := integral_pow_marginalMeasure_eq_prod hN 1
    simp only [pow_one, Finset.prod_range_one, Nat.cast_zero, add_zero] at h
    rw [h]; field_simp [hNpos.ne']
  have hm2 : ∫ t : ℝ, t ^ 2 ∂marginalMeasure N = 2 * (N : ℝ) / ((N : ℝ) + 1) := by
    have h := integral_pow_marginalMeasure_eq_prod hN 2
    simp only [Finset.prod_range_succ, Nat.cast_zero, Nat.cast_one, add_zero,
      Finset.prod_range_zero, one_mul] at h
    rw [h]; field_simp [hNpos.ne', hNp1]; ring
  have hint1 : Integrable (fun t : ℝ ↦ t) (marginalMeasure N) := by
    simpa only [pow_one] using memLp_one_iff_integrable.mp (memLp_pow_marginalMeasure hN 1 1)
  have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) (marginalMeasure N) :=
    memLp_one_iff_integrable.mp (memLp_pow_marginalMeasure hN 2 1)
  have hone : ∫ _t : ℝ, (1 : ℝ) ∂marginalMeasure N = 1 := by simp
  have horth_g : ⟪g, constOne N 1⟫_ℝ = 0 := by
    have hmap := integral_map (μ := uniformSimplexMeasure N 1)
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k0).aemeasurable
      (f := fun t : ℝ ↦ t - 1) (by fun_prop)
    rw [hmp.map_eq] at hmap
    rw [inner_constOne_eq_integral, integral_congr_ae hg_coe, ← hmap,
      integral_sub hint1 (integrable_const 1), hm1, hone, sub_self]
  have hnorm_sq : ‖g‖ ^ 2 = ((N : ℝ) - 1) / ((N : ℝ) + 1) := by
    have hmap := integral_map (μ := uniformSimplexMeasure N 1)
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k0).aemeasurable
      (f := fun t : ℝ ↦ (t - 1) ^ 2) (by fun_prop)
    rw [hmp.map_eq] at hmap
    have hsq_eq : ∫ η, g η ^ 2 ∂uniformSimplexMeasure N 1 =
        ∫ η, (η k0 - 1) ^ 2 ∂uniformSimplexMeasure N 1 :=
      integral_congr_ae (hg_coe.mono fun _ h ↦ by dsimp only; rw [h])
    have hexp : (fun t : ℝ ↦ (t - 1) ^ 2) = fun t ↦ t ^ 2 - 2 * t + 1 := funext fun _ ↦ by ring
    have hint_sub : Integrable (fun t : ℝ ↦ t ^ 2 - 2 * t) (marginalMeasure N) :=
      hint2.sub (hint1.const_mul 2)
    rw [norm_sq_eq_integral_sq, hsq_eq, ← hmap, hexp,
      integral_add hint_sub (integrable_const 1),
      integral_sub hint2 (hint1.const_mul 2), integral_const_mul, hm2, hm1, hone]
    field_simp [hNp1]; ring
  have hg_pos : 0 < ‖g‖ := by
    have hsq_pos : 0 < ‖g‖ ^ 2 := by rw [hnorm_sq]; exact div_pos (by linarith) (by linarith)
    nlinarith [norm_nonneg g]
  refine ⟨‖g‖⁻¹ • g, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_pos), inv_mul_cancel₀ hg_pos.ne']
  · rw [real_inner_smul_left, horth_g, mul_zero]

/-- The spectral gap `Γ_{γ,N}` of the reduced Dirichlet form `G_{γ,N}`
(Definition `\label{gapdefinition}`). -/
def reducedGap (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) : ℝ :=
  sInf { reducedForm γ N hN hγ f f |
    (f : EnergySpace N 1) (_ : ‖f‖ = 1) (_ : ⟪f, constOne N 1⟫_ℝ = 0) }

/-- Unfolding lemma for `reducedGap`. -/
theorem reducedGap_def (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) :
    reducedGap γ N hN hγ =
      sInf { reducedForm γ N hN hγ f f |
        (f : EnergySpace N 1) (_ : ‖f‖ = 1) (_ : ⟪f, constOne N 1⟫_ℝ = 0) } := by
  rw [reducedGap]

/-- The defining set of `reducedGap` is nonempty for all `2 ≤ N`. -/
theorem reducedGap_nonempty_set (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) :
    { reducedForm γ N hN hγ f f |
      (f : EnergySpace N 1) (_ : ‖f‖ = 1) (_ : ⟪f, constOne N 1⟫_ℝ = 0) }.Nonempty := by
  obtain ⟨f, hf, horth⟩ := exists_unit_orth_constOne hN
  exact ⟨reducedForm γ N hN hγ f f, f, hf, horth, rfl⟩

/-- The defining set of `reducedGap` is bounded below by `0`. -/
theorem reducedGap_bddBelow (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) :
    BddBelow { reducedForm γ N hN hγ f f |
      (f : EnergySpace N 1) (_ : ‖f‖ = 1) (_ : ⟪f, constOne N 1⟫_ℝ = 0) } :=
  ⟨0, by rintro r ⟨f, _, _, rfl⟩; exact reducedForm_nonneg γ N hN hγ f⟩

/-- `reducedGap γ N hN hγ` is nonnegative. -/
theorem reducedGap_nonneg (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) :
    0 ≤ reducedGap γ N hN hγ := by
  rw [reducedGap_def]
  exact le_csInf (reducedGap_nonempty_set γ N hN hγ)
    (by rintro r ⟨f, _, _, rfl⟩; exact reducedForm_nonneg γ N hN hγ f)

/-- `Γ_{γ,N} ≤ G_{γ,N}(f, f)` for any unit-norm `f` orthogonal to `1`. -/
theorem reducedGap_le_reducedForm_of_norm_eq_one {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    {f : EnergySpace N 1} (hf : ‖f‖ = 1) (horth : ⟪f, constOne N 1⟫_ℝ = 0) :
    reducedGap γ N hN hγ ≤ reducedForm γ N hN hγ f f := by
  rw [reducedGap_def]
  exact csInf_le (reducedGap_bddBelow γ N hN hγ) ⟨f, hf, horth, rfl⟩

/-- Poincaré inequality `Γ_{γ,N} ‖f‖^2 ≤ G_{γ,N}(f, f)` for any `f` orthogonal to `1`. -/
theorem reducedGap_mul_norm_sq_le {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    {f : EnergySpace N 1} (horth : ⟪f, constOne N 1⟫_ℝ = 0) :
    reducedGap γ N hN hγ * ‖f‖ ^ 2 ≤ reducedForm γ N hN hγ f f := by
  by_cases hf0 : f = 0
  · subst hf0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact reducedForm_nonneg γ N hN hγ 0
  · have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    let g : EnergySpace N 1 := ‖f‖⁻¹ • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hg_orth : ⟪g, constOne N 1⟫_ℝ = 0 := by rw [real_inner_smul_left, horth, mul_zero]
    have hle := reducedGap_le_reducedForm_of_norm_eq_one hN hγ hg_norm hg_orth
    rw [reducedForm_smul_left, reducedForm_smul_right] at hle
    calc reducedGap γ N hN hγ * ‖f‖ ^ 2
        ≤ (‖f‖⁻¹ * (‖f‖⁻¹ * reducedForm γ N hN hγ f f)) * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = reducedForm γ N hN hγ f f := by field_simp [hpos.ne']

/-- Lower bound characterization of `Γ_{γ,N}` by testing all unit-norm `f ⊥ 1`. -/
theorem le_reducedGap_of_forall {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : 0 ≤ γ) {c : ℝ}
    (hc : ∀ f : EnergySpace N 1, ‖f‖ = 1 → ⟪f, constOne N 1⟫_ℝ = 0 →
      c ≤ reducedForm γ N hN hγ f f) :
    c ≤ reducedGap γ N hN hγ := by
  rw [reducedGap_def]
  exact le_csInf (reducedGap_nonempty_set γ N hN hγ)
    (by rintro r ⟨f, hf, horth, rfl⟩; exact hc f hf horth)

end ReducedFormAndGap

/-! ### Section 4 comparison, concavity, and quadratic lower-bound lemmas -/

section ComparisonLemmas

/-- Lemma `\label{projL}` (equation `\label{proj2}`): for `2 ≤ N`, `γ ∈ [0, 1]`, and all
`f ∈ H_{N,1}`, `⟪f, P^{(γ)} f⟫ ≤ (N / (N - 1)) ^ γ * ⟪f, P^{(0)} f⟫`. -/
theorem inner_weightedProjOp_le {γ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1) :
    ⟪f, weightedProjOp γ N hN hγ.1 f⟫_ℝ ≤
      ((N : ℝ) / ((N : ℝ) - 1)) ^ γ * ⟪f, weightedProjOp 0 N hN le_rfl f⟫_ℝ := by
  rw [inner_weightedProjOp_self_eq, inner_weightedProjOp_self_eq,
    ← mul_assoc, mul_comm (((N : ℝ) / ((N : ℝ) - 1)) ^ γ) (1 / (N : ℝ)), mul_assoc]
  have hN0 : 0 ≤ 1 / (N : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hN0
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_mono_ae
    (integrable_coord_mul_sq N k (sliceWeight γ N) _ (measurable_sliceWeight γ N)
      (ae_abs_sliceWeight_le hγ.1 hN k) (coordProjOp N k f))
    ((integrable_coord_mul_sq N k (sliceWeight 0 N) _ (measurable_sliceWeight 0 N)
      (ae_abs_sliceWeight_le le_rfl hN k) (coordProjOp N k f)).const_mul _) ?_
  filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
    with η hη
  have hIcc := coord_mem_Icc hη k
  rw [sliceWeight_zero_exponent, one_mul]
  exact mul_le_mul_of_nonneg_right (sliceWeight_le_ratio hγ.1 hN hIcc.1 hIcc.2) (sq_nonneg _)

/-- Lemma `\label{weight}` (equation `\label{wlb1}`): for `2 ≤ N`, `γ ∈ [0, 1]`, and
`η ∈ S_{N,1}`, `((N - 1) / N) ^ (1 - γ) ≤ W^{(γ)}(η) ≤ 1`. -/
theorem avgWeight_bounds {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {η : EuclideanSpace ℝ (Fin N)} (hη : η ∈ energySimplex N 1) :
    (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) ≤ avgWeight γ N η ∧ avgWeight γ N η ≤ 1 := by
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ γ) :=
    Real.concaveOn_rpow hγ.1 hγ.2
  have hsum : ∑ k : Fin N, η k = (N : ℝ) := by
    simpa only [mul_one] using sum_of_mem_energySimplex (by omega : 1 ≤ N) hη
  constructor
  · let R : ℝ := (N : ℝ) / ((N : ℝ) - 1)
    have hRpos : 0 < R := div_pos hNpos hNm1
    have hpt : ∀ k : Fin N, (1 - η k / (N : ℝ)) * R ^ γ ≤ sliceWeight γ N (η k) := by
      intro k
      have hIcc := coord_mem_Icc hη k
      have ha : 0 ≤ 1 - η k / (N : ℝ) := by linarith [(div_le_one hNpos).mpr hIcc.2]
      have hb : 0 ≤ η k / (N : ℝ) := div_nonneg hIcc.1 hNpos.le
      have hcomb : (1 - η k / (N : ℝ)) * R + (η k / (N : ℝ)) * (0 : ℝ) =
          ((N : ℝ) - η k) / ((N : ℝ) - 1) := by
        dsimp only [R]; field_simp [hNpos.ne', hNm1.ne']; ring
      have hineq := hconc.2 (Set.mem_Ici.mpr hRpos.le) (Set.mem_Ici.mpr le_rfl) ha hb (by ring)
      simp only [smul_eq_mul] at hineq
      rw [hcomb, ← sliceWeight_def] at hineq
      linarith [mul_nonneg hb (Real.rpow_nonneg le_rfl γ)]
    have havg_ge : ((1 / (N : ℝ)) * ∑ k : Fin N, (1 - η k / (N : ℝ))) * R ^ γ ≤
        avgWeight γ N η := by
      rw [avgWeight_def, mul_assoc, Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpt k) (by positivity)
    have hcoef : (1 / (N : ℝ)) * ∑ k : Fin N, (1 - η k / (N : ℝ)) =
        ((N : ℝ) - 1) / (N : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.sum_div, hsum, div_self hNpos.ne']; ring
    have hpow : (((N : ℝ) - 1) / (N : ℝ)) * R ^ γ = (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) := by
      let q : ℝ := ((N : ℝ) - 1) / (N : ℝ)
      have hqpos : 0 < q := div_pos hNm1 hNpos
      have hRq : R = q⁻¹ := by dsimp only [R, q]; rw [inv_div]
      calc q * R ^ γ = q ^ (1 : ℝ) * (q⁻¹) ^ γ := by rw [Real.rpow_one, hRq]
        _ = q ^ (1 : ℝ) * q ^ (-γ) := by rw [Real.inv_rpow hqpos.le, Real.rpow_neg hqpos.le]
        _ = q ^ (1 - γ) := by rw [← Real.rpow_add hqpos, sub_eq_add_neg]
    rwa [hcoef, hpow] at havg_ge
  · have hjen := hconc.le_map_sum (t := Finset.univ) (w := fun _ : Fin N ↦ 1 / (N : ℝ))
      (p := fun k : Fin N ↦ ((N : ℝ) - η k) / ((N : ℝ) - 1))
      (fun _ _ ↦ by positivity) (by simp [hNpos.ne'])
      (fun k _ ↦ Set.mem_Ici.mpr (div_nonneg (by linarith [(coord_mem_Icc hη k).2]) hNm1.le))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
    have hbase : (1 / (N : ℝ)) * ∑ k : Fin N, ((N : ℝ) - η k) / ((N : ℝ) - 1) = 1 := by
      simpa only [avgWeight_def, sliceWeight_one_exponent] using avgWeight_one_exponent hN hη
    rw [hbase, Real.one_rpow] at hjen
    simpa only [avgWeight_def, sliceWeight_def] using hjen

/-- Lemma `\label{comp1}` (equation `\label{com}`): for `0 < γ < 1` and `-1 < x`,
`1 + γ * x - (1 - γ) * x ^ 2 ≤ (1 + x) ^ γ`. -/
theorem rpow_one_add_ge_quadratic {γ x : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hx : -1 < x) :
    1 + γ * x - (1 - γ) * x ^ 2 ≤ (1 + x) ^ γ := by
  let φ : ℝ → ℝ := fun t ↦ (1 + t) ^ γ - (1 + γ * t - (1 - γ) * t ^ 2)
  let φ' : ℝ → ℝ := fun t ↦ γ * (1 + t) ^ (γ - 1) - γ + 2 * (1 - γ) * t
  let φ'' : ℝ → ℝ := fun t ↦ (1 - γ) * (2 - γ * (1 + t) ^ (γ - 2))
  let tstar : ℝ := (γ / 2) ^ (1 / (2 - γ))
  let xstar : ℝ := tstar - 1
  have h2γ : 0 < 2 - γ := by linarith
  have htstar_pos : 0 < tstar := Real.rpow_pos_of_pos (by linarith) _
  have htstar_lt_one : tstar < 1 :=
    Real.rpow_lt_one (by linarith) (by linarith) (div_pos one_pos h2γ)
  have hxstar_gt : -1 < xstar := by dsimp only [xstar]; linarith
  have hxstar_lt : xstar < 0 := by dsimp only [xstar]; linarith
  have htstar_pow : tstar ^ (2 - γ) = γ / 2 := by
    dsimp only [tstar]
    rw [← Real.rpow_mul (by linarith : 0 ≤ γ / 2), one_div_mul_cancel h2γ.ne', Real.rpow_one]
  have hderiv : ∀ t : ℝ, -1 < t → HasDerivAt φ (φ' t) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ γ) (γ * (1 + t) ^ (γ - 1)) t := by
      have hc := (Real.hasDerivAt_rpow_const (p := γ) (x := 1 + t) (Or.inl h1t.ne')).comp t
        ((hasDerivAt_id' t).const_add 1)
      simpa only [Function.comp_def, mul_one] using hc
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 + γ * y - (1 - γ) * y ^ 2)
        (γ - 2 * (1 - γ) * t) t := by
      have ha : HasDerivAt (fun y : ℝ ↦ 1 + γ * y) γ t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul γ).const_add 1
      have hb : HasDerivAt (fun y : ℝ ↦ (1 - γ) * y ^ 2) (2 * (1 - γ) * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (1 - γ) using 1; ring
      exact ha.sub hb
    convert h1.sub h2 using 1; dsimp only [φ']; ring
  have hderiv' : ∀ t : ℝ, -1 < t → HasDerivAt φ' (φ'' t) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun y : ℝ ↦ γ * (1 + y) ^ (γ - 1))
        (γ * ((γ - 1) * (1 + t) ^ (γ - 2))) t := by
      have hc := ((Real.hasDerivAt_rpow_const (p := γ - 1) (x := 1 + t) (Or.inl h1t.ne')).comp t
        ((hasDerivAt_id' t).const_add 1)).const_mul γ
      have hfn : (fun y : ℝ ↦ γ * (1 + y) ^ (γ - 1)) =
          fun y ↦ γ * ((fun u : ℝ ↦ u ^ (γ - 1)) ∘ (fun y : ℝ ↦ 1 + y)) y := rfl
      rw [hfn]; convert hc using 1
      rw [show γ - 1 - 1 = γ - 2 by ring, mul_one]
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * (1 - γ) * y) (2 * (1 - γ)) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * (1 - γ))
    convert (h1.sub_const γ).add h2 using 1; dsimp only [φ'']; ring
  have hcont_φ : ContinuousOn φ (Set.Ici (-1)) :=
    (((continuous_const.add continuous_id).rpow_const (fun _ ↦ Or.inr hγ0.le)).sub
      (by fun_prop)).continuousOn
  have hcont_φ' : ContinuousOn φ' (Set.Ioi (-1)) :=
    fun t ht ↦ (hderiv' t ht).continuousAt.continuousWithinAt
  have hφ''_nonpos : ∀ t ∈ Set.Ioo (-1) xstar, φ'' t ≤ 0 := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hpow_le : (1 + t) ^ (2 - γ) ≤ γ / 2 := by
      rw [← htstar_pow]
      exact Real.rpow_le_rpow h1t.le (by dsimp only [xstar] at ht; linarith [ht.2]) h2γ.le
    have hpow_pos : 0 < (1 + t) ^ (2 - γ) := Real.rpow_pos_of_pos h1t _
    have hinv : 2 ≤ γ * (1 + t) ^ (γ - 2) := by
      rw [show γ - 2 = -(2 - γ) by ring, Real.rpow_neg h1t.le, ← div_eq_mul_inv,
        le_div_iff₀ hpow_pos]
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hφ''_nonneg : ∀ t ∈ Set.Ioi xstar, 0 ≤ φ'' t := by
    intro t ht
    have hle : tstar ≤ 1 + t := by dsimp only [xstar] at ht; linarith [Set.mem_Ioi.mp ht]
    have h1t : 0 < 1 + t := by linarith
    have hpow_ge : γ / 2 ≤ (1 + t) ^ (2 - γ) := by
      rw [← htstar_pow]; exact Real.rpow_le_rpow htstar_pos.le hle h2γ.le
    have hpow_pos : 0 < (1 + t) ^ (2 - γ) := Real.rpow_pos_of_pos h1t _
    have hinv : γ * (1 + t) ^ (γ - 2) ≤ 2 := by
      rw [show γ - 2 = -(2 - γ) by ring, Real.rpow_neg h1t.le, ← div_eq_mul_inv,
        div_le_iff₀ hpow_pos]
      linarith
    exact mul_nonneg (by linarith) (by linarith)
  have hφ'_anti : AntitoneOn φ' (Set.Ioc (-1) xstar) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (-1) xstar)
      (hcont_φ'.mono fun _ ht ↦ ht.1)
      (fun t ht ↦ by rw [interior_Ioc] at ht; exact (hderiv' t ht.1).hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Ioc] at ht; exact hφ''_nonpos t ht)
  have hφ'_mono : MonotoneOn φ' (Set.Ici xstar) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici xstar)
      (hcont_φ'.mono fun t ht ↦ lt_of_lt_of_le hxstar_gt ht)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hderiv' t (lt_trans hxstar_gt ht)).hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; exact hφ''_nonneg t ht)
  have hφ'_zero : φ' 0 = 0 := by simp [φ']
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_neg_one : φ (-1) = 0 := by
    dsimp only [φ]; rw [show (1 : ℝ) + (-1) = 0 by ring, Real.zero_rpow hγ0.ne']; ring
  have hφ_mono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (hcont_φ.mono fun t ht ↦ Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ht]))
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hderiv t (by linarith [Set.mem_Ioi.mp ht])).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
        rw [← hφ'_zero]; exact hφ'_mono hxstar_lt.le (le_trans hxstar_lt.le ht0) ht0)
  have hφ_anti : AntitoneOn φ (Set.Icc xstar 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc xstar 0)
      (hcont_φ.mono fun t ht ↦ Set.mem_Ici.mpr (by linarith [ht.1]))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hderiv t (lt_trans hxstar_gt ht.1)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; rw [← hφ'_zero]
        exact hφ'_mono ht.1.le hxstar_lt.le ht.2.le)
  have hφ_xstar : 0 ≤ φ xstar := by
    rw [← hφ_zero]; exact hφ_anti ⟨le_rfl, hxstar_lt.le⟩ ⟨hxstar_lt.le, le_rfl⟩ hxstar_lt.le
  have hgoal : 0 ≤ φ x := by
    by_cases hx0 : 0 ≤ x
    · rw [← hφ_zero]; exact hφ_mono le_rfl hx0 hx0
    · push Not at hx0
      by_cases hxs : xstar ≤ x
      · rw [← hφ_zero]; exact hφ_anti ⟨hxs, hx0.le⟩ ⟨hxstar_lt.le, le_rfl⟩ hx0.le
      · push Not at hxs
        by_contra hlt; push Not at hlt
        obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ φ' hx
          (hcont_φ.mono fun _ ht ↦ ht.1) (fun t ht ↦ hderiv t ht.1)
        obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ φ' hxs
          (hcont_φ.mono fun t ht ↦ Set.mem_Ici.mpr (by linarith [ht.1]))
          (fun t ht ↦ hderiv t (lt_trans hx ht.1))
        have hc₁_neg : φ' c₁ < 0 := by
          rw [hslope₁, hφ_neg_one, sub_zero]; exact div_neg_of_neg_of_pos hlt (by linarith)
        have hc₂_pos : 0 < φ' c₂ := by
          rw [hslope₂]; exact div_pos (by linarith) (by linarith)
        have hanti := hφ'_anti ⟨hc₁.1, (lt_trans hc₁.2 hxs).le⟩
          ⟨lt_trans hx hc₂.1, hc₂.2.le⟩ (lt_trans hc₁.2 hc₂.1).le
        linarith
  dsimp only [φ] at hgoal; linarith

/-- Closed-interval extension of Lemma `\label{comp1}` to all `γ ∈ [0, 1]` and `-1 ≤ x`. -/
theorem rpow_one_add_ge_quadratic_Icc {γ x : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hx : -1 ≤ x) :
    1 + γ * x - (1 - γ) * x ^ 2 ≤ (1 + x) ^ γ := by
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ0
  · rw [Real.rpow_zero]; nlinarith [sq_nonneg x]
  · rcases eq_or_lt_of_le hγ.2 with rfl | hγ1
    · rw [Real.rpow_one]; ring_nf; exact le_rfl
    · rcases eq_or_lt_of_le hx with rfl | hx_gt
      · rw [show (1 : ℝ) + (-1) = 0 by ring, Real.zero_rpow hγ0.ne']; ring_nf; exact le_rfl
      · exact rpow_one_add_ge_quadratic hγ0 hγ1 hx_gt

end ComparisonLemmas

/-! ### Polynomial modified weights `m_N^{(γ)}`, `W̃^{(γ)}`, `P̃^{(γ)}`, and `G̃_{γ,N}` -/

section PolynomialForm

/-- The quadratic polynomial lower-bound weight
`m_N^{(γ)}(η) = 1 + γ ((1 - η)/(N - 1)) - (1 - γ) ((1 - η)/(N - 1))^2`
(equation `\label{WELOBND}`). -/
def polyWeight (γ : ℝ) (N : ℕ) (η : ℝ) : ℝ :=
  1 + γ * ((1 - η) / ((N : ℝ) - 1)) - (1 - γ) * ((1 - η) / ((N : ℝ) - 1)) ^ 2

/-- Unfolding lemma for `polyWeight`. -/
theorem polyWeight_def (γ : ℝ) (N : ℕ) (η : ℝ) :
    polyWeight γ N η =
      1 + γ * ((1 - η) / ((N : ℝ) - 1)) - (1 - γ) * ((1 - η) / ((N : ℝ) - 1)) ^ 2 := by
  rw [polyWeight]

/-- `polyWeight γ N` is measurable. -/
theorem measurable_polyWeight (γ : ℝ) (N : ℕ) : Measurable (polyWeight γ N) := by
  have h : polyWeight γ N = fun η ↦
      1 + γ * ((1 - η) / ((N : ℝ) - 1)) - (1 - γ) * ((1 - η) / ((N : ℝ) - 1)) ^ 2 :=
    funext (polyWeight_def γ N)
  rw [h]; fun_prop

/-- Factorization of `m_N^{(γ)}(η)` from Section 4 (`SESGv2.tex`, following `\label{WELOBND}`). -/
theorem polyWeight_factor (γ : ℝ) (N : ℕ) (η : ℝ) :
    polyWeight γ N η =
      (1 - (1 - γ) * ((1 - η) / ((N : ℝ) - 1))) * (((1 - η) / ((N : ℝ) - 1)) + 1) := by
  rw [polyWeight_def]; ring

/-- Strict positivity of `m_N^{(γ)}(η)` on `(0, N)` for `3 ≤ N` and `γ ∈ [0, 1]`. -/
theorem polyWeight_pos {γ : ℝ} {N : ℕ} (hN : 3 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) N) : 0 < polyWeight γ N η := by
  rw [polyWeight_factor]
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have hx_lt : (1 - η) / ((N : ℝ) - 1) < 1 := (div_lt_one hNm1).mpr (by linarith [hη.1])
  have h1 : 0 < 1 - (1 - γ) * ((1 - η) / ((N : ℝ) - 1)) := by
    by_cases hsign : 0 ≤ (1 - η) / ((N : ℝ) - 1) <;> nlinarith [hγ.1, hγ.2]
  have h2 : 0 < (1 - η) / ((N : ℝ) - 1) + 1 := by
    rw [show (1 - η) / ((N : ℝ) - 1) + 1 = ((N : ℝ) - η) / ((N : ℝ) - 1) by
      field_simp [hNm1.ne']; ring]
    exact div_pos (by linarith [hη.2]) hNm1
  exact mul_pos h1 h2

/-- Nonnegativity of `m_N^{(γ)}(η)` on `[0, N]` for `2 ≤ N` and `γ ∈ [0, 1]`. -/
theorem polyWeight_nonneg {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) N) : 0 ≤ polyWeight γ N η := by
  rw [polyWeight_factor]
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have hx_le : (1 - η) / ((N : ℝ) - 1) ≤ 1 := (div_le_one hNm1).mpr (by linarith [hη.1])
  have h1 : 0 ≤ 1 - (1 - γ) * ((1 - η) / ((N : ℝ) - 1)) := by nlinarith [hγ.1, hγ.2]
  have h2f : 0 ≤ (1 - η) / ((N : ℝ) - 1) + 1 := by
    rw [show (1 - η) / ((N : ℝ) - 1) + 1 = ((N : ℝ) - η) / ((N : ℝ) - 1) by
      field_simp [hNm1.ne']; ring]
    exact div_nonneg (by linarith [hη.2]) hNm1.le
  exact mul_nonneg h1 h2f

/-- Pointwise comparison `m_N^{(γ)}(η) ≤ w^{(γ)}_N(η)` on `[0, N]`
(equation `\label{WELOBND}`). -/
theorem polyWeight_le_sliceWeight {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) N) : polyWeight γ N η ≤ sliceWeight γ N η := by
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have h1x : 1 + (1 - η) / ((N : ℝ) - 1) = ((N : ℝ) - η) / ((N : ℝ) - 1) := by
    field_simp [hNm1.ne']; ring
  have hx : -1 ≤ (1 - η) / ((N : ℝ) - 1) := by
    linarith [h1x, div_nonneg (by linarith [hη.2] : 0 ≤ (N : ℝ) - η) hNm1.le]
  rw [polyWeight_def, sliceWeight_def, ← h1x]
  exact rpow_one_add_ge_quadratic_Icc hγ hx

/-- Upper bound `m_N^{(γ)}(η) ≤ (N / (N - 1)) ^ γ` on `[0, N]` for `2 ≤ N` and `γ ∈ [0, 1]`. -/
theorem polyWeight_le_ratio {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) N) :
    polyWeight γ N η ≤ ((N : ℝ) / ((N : ℝ) - 1)) ^ γ :=
  (polyWeight_le_sliceWeight hN hγ hη).trans (sliceWeight_le_ratio hγ.1 hN hη.1 hη.2)

/-- Uniform upper bound `m_N^{(γ)}(η) ≤ 2` on `[0, N]` for `3 ≤ N` and `γ ∈ [0, 1]`. -/
theorem polyWeight_le_two {γ : ℝ} {N : ℕ} (hN : 3 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) N) : polyWeight γ N η ≤ 2 := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have hge1 : 1 ≤ (N : ℝ) / ((N : ℝ) - 1) := (one_le_div hNm1).mpr (by linarith)
  calc polyWeight γ N η
      ≤ ((N : ℝ) / ((N : ℝ) - 1)) ^ γ := polyWeight_le_ratio (by omega) hγ hη
    _ ≤ ((N : ℝ) / ((N : ℝ) - 1)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hγ.2
    _ = (N : ℝ) / ((N : ℝ) - 1) := Real.rpow_one _
    _ ≤ 2 := (div_le_iff₀ hNm1).mpr (by linarith)

/-- `|polyWeight γ N (η k)| ≤ (N / (N - 1)) ^ γ` almost everywhere under `σ_{N,1}`. -/
theorem ae_abs_polyWeight_le {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (k : Fin N) :
    ∀ᵐ η ∂uniformSimplexMeasure N 1,
      |polyWeight γ N (η k)| ≤ ((N : ℝ) / ((N : ℝ) - 1)) ^ γ := by
  filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
    with η hη
  have hIcc := coord_mem_Icc hη k
  rw [abs_of_nonneg (polyWeight_nonneg hN hγ hIcc)]
  exact polyWeight_le_ratio hN hγ hIcc

/-- The averaged polynomial weight `W̃^{(γ)}(η) = (1 / N) ∑_k m_N^{(γ)}(η_k)`
(equation `\label{wabnd1}`). -/
def polyAvgWeight (γ : ℝ) (N : ℕ) (η : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, polyWeight γ N (η k)

/-- Unfolding lemma for `polyAvgWeight`. -/
theorem polyAvgWeight_def (γ : ℝ) (N : ℕ) (η : EuclideanSpace ℝ (Fin N)) :
    polyAvgWeight γ N η = (1 / (N : ℝ)) * ∑ k : Fin N, polyWeight γ N (η k) := by
  rw [polyAvgWeight]

/-- `polyAvgWeight γ N` is measurable. -/
theorem measurable_polyAvgWeight (γ : ℝ) (N : ℕ) : Measurable (polyAvgWeight γ N) := by
  have h : polyAvgWeight γ N = fun η ↦ (1 / (N : ℝ)) * ∑ k : Fin N, polyWeight γ N (η k) :=
    funext (polyAvgWeight_def γ N)
  rw [h]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    (measurable_polyWeight γ N).comp (PiLp.continuous_apply 2 _ k).measurable)

/-- Exact identity for `W̃^{(γ)}` on `S_{N,1}` (equation `\label{wabnd1}`):
`W̃^{(γ)}(η) = 1 - ((1 - γ) / (N - 1)^2) * ((1 / N) ∑_k (η_k^2 - 1))`. -/
theorem polyAvgWeight_eq_sum_sq (γ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    {η : EuclideanSpace ℝ (Fin N)} (hη : η ∈ energySimplex N 1) :
    polyAvgWeight γ N η =
      1 - (1 - γ) / ((N : ℝ) - 1) ^ 2 * ((1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1)) := by
  rw [polyAvgWeight_def]
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hsum : ∑ k : Fin N, η k = (N : ℝ) := by
    simpa only [mul_one] using sum_of_mem_energySimplex (by omega : 1 ≤ N) hη
  have hlin : ∑ k : Fin N, (1 - η k) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum, sub_self]
  have hquad : ∑ k : Fin N, (1 - η k) ^ 2 = ∑ k : Fin N, (η k ^ 2 - 1) := by
    have h1 : ∀ k : Fin N, (1 - η k) ^ 2 = (η k ^ 2 - 1) + 2 * (1 - η k) := fun _ ↦ by ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hlin, mul_zero, add_zero]
  have hterm : ∑ k : Fin N, polyWeight γ N (η k) =
      (N : ℝ) - (1 - γ) / ((N : ℝ) - 1) ^ 2 * ∑ k : Fin N, (η k ^ 2 - 1) := by
    have hexp : ∀ k : Fin N, polyWeight γ N (η k) =
        1 + (γ / ((N : ℝ) - 1)) * (1 - η k) -
          ((1 - γ) / ((N : ℝ) - 1) ^ 2) * (1 - η k) ^ 2 := fun k ↦ by
      rw [polyWeight_def]; field_simp [hNm1]
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hlin,
      mul_zero, add_zero, hquad]
  rw [hterm]; field_simp [hN0]

/-- Lower bound `1 - (1 - γ) / (N - 1) ≤ W̃^{(γ)}(η)` on `S_{N,1}` (equation `\label{wabnd1}`). -/
theorem polyAvgWeight_ge {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {η : EuclideanSpace ℝ (Fin N)} (hη : η ∈ energySimplex N 1) :
    1 - (1 - γ) / ((N : ℝ) - 1) ≤ polyAvgWeight γ N η := by
  rw [polyAvgWeight_eq_sum_sq γ hN hη]
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have hsum : ∑ k : Fin N, η k = (N : ℝ) := by
    simpa only [mul_one] using sum_of_mem_energySimplex (by omega : 1 ≤ N) hη
  have hsq_le : ∑ k : Fin N, η k ^ 2 ≤ (N : ℝ) ^ 2 :=
    calc ∑ k : Fin N, η k ^ 2
        ≤ ∑ k : Fin N, (N : ℝ) * η k :=
          Finset.sum_le_sum fun k _ ↦ by
            nlinarith [(coord_mem_Icc hη k).1, (coord_mem_Icc hη k).2]
      _ = (N : ℝ) * ∑ k : Fin N, η k := (Finset.mul_sum _ _ _).symm
      _ = (N : ℝ) ^ 2 := by rw [hsum, sq]
  have havg_le : (1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1) ≤ (N : ℝ) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, one_div, inv_mul_le_iff₀ hNpos]
    nlinarith
  have hmul : (1 - γ) / ((N : ℝ) - 1) ^ 2 * ((1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1)) ≤
      (1 - γ) / ((N : ℝ) - 1) :=
    calc (1 - γ) / ((N : ℝ) - 1) ^ 2 * ((1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1))
        ≤ (1 - γ) / ((N : ℝ) - 1) ^ 2 * ((N : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left havg_le (div_nonneg (by linarith [hγ.2]) (sq_nonneg _))
      _ = (1 - γ) / ((N : ℝ) - 1) := by field_simp [hNm1.ne']
  linarith

/-- Upper bound `W̃^{(γ)}(η) ≤ 1` on `S_{N,1}` for `2 ≤ N` and `γ ∈ [0, 1]`. -/
theorem polyAvgWeight_le_one {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {η : EuclideanSpace ℝ (Fin N)} (hη : η ∈ energySimplex N 1) :
    polyAvgWeight γ N η ≤ 1 := by
  have hle : polyAvgWeight γ N η ≤ avgWeight γ N η := by
    rw [polyAvgWeight_def, avgWeight_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ polyWeight_le_sliceWeight hN hγ (coord_mem_Icc hη k))
      (by positivity)
  exact hle.trans (avgWeight_bounds hN hγ hη).2

/-- Nonnegativity of `W̃^{(γ)}(η)` on `S_{N,1}` for `2 ≤ N` and `γ ∈ [0, 1]`. -/
theorem polyAvgWeight_nonneg {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {η : EuclideanSpace ℝ (Fin N)} (hη : η ∈ energySimplex N 1) :
    0 ≤ polyAvgWeight γ N η := by
  rw [polyAvgWeight_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ polyWeight_nonneg hN hγ (coord_mem_Icc hη k))

/-- The polynomial weighted projection operator
`P̃^{(γ)} = (1 / N) ∑_k m_N^{(γ)}(η_k) P_k` on `H_{N,1}` (equation `\label{wabnd2}`). -/
def polyWeightedProjOp (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    EnergySpace N 1 →L[ℝ] EnergySpace N 1 :=
  avgMulProjOp N (polyWeight γ N) (((N : ℝ) / ((N : ℝ) - 1)) ^ γ) (ratio_rpow_nonneg hN)
    (measurable_polyWeight γ N) (ae_abs_polyWeight_le hN hγ)

/-- `P̃^{(γ)}` is symmetric on `EnergySpace N 1`. -/
theorem polyWeightedProjOp_isSymmetric (γ : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (polyWeightedProjOp γ N hN hγ).toLinearMap.IsSymmetric :=
  avgMulProjOp_isSymmetric N (polyWeight γ N) _ (ratio_rpow_nonneg hN)
    (measurable_polyWeight γ N) (ae_abs_polyWeight_le hN hγ)

/-- Bilinear form representation of `P̃^{(γ)}`. -/
theorem inner_polyWeightedProjOp_eq (γ : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f g : EnergySpace N 1) :
    ⟪f, polyWeightedProjOp γ N hN hγ g⟫_ℝ =
      (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, polyWeight γ N (η k) * ((coordProjOp N k f η) * (coordProjOp N k g η))
          ∂uniformSimplexMeasure N 1 :=
  inner_avgMulProjOp_eq N (polyWeight γ N) _ (ratio_rpow_nonneg hN)
    (measurable_polyWeight γ N) (ae_abs_polyWeight_le hN hγ) f g

/-- Diagonal quadratic form representation of `P̃^{(γ)}`. -/
theorem inner_polyWeightedProjOp_self_eq (γ : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1) :
    ⟪f, polyWeightedProjOp γ N hN hγ f⟫_ℝ =
      (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, polyWeight γ N (η k) * (coordProjOp N k f η) ^ 2 ∂uniformSimplexMeasure N 1 :=
  inner_avgMulProjOp_self_eq N (polyWeight γ N) _ (ratio_rpow_nonneg hN)
    (measurable_polyWeight γ N) (ae_abs_polyWeight_le hN hγ) f

/-- `P̃^{(γ)}` is positive semidefinite on `EnergySpace N 1`. -/
theorem inner_polyWeightedProjOp_self_nonneg (γ : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1) :
    0 ≤ ⟪f, polyWeightedProjOp γ N hN hγ f⟫_ℝ := by
  rw [inner_polyWeightedProjOp_self_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ integral_nonneg_of_ae ?_)
  filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
    with η hη
  exact mul_nonneg (polyWeight_nonneg hN hγ (coord_mem_Icc hη k)) (sq_nonneg _)

/-- Pointwise a.e. action of `P̃^{(γ)}` on `constOne N 1` is `W̃^{(γ)}`. -/
theorem polyWeightedProjOp_constOne (γ : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (polyWeightedProjOp γ N hN hγ (constOne N 1) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[uniformSimplexMeasure N 1] polyAvgWeight γ N :=
  (coeFn_avgMulProjOp_constOne N (polyWeight γ N) _ (ratio_rpow_nonneg hN)
    (measurable_polyWeight γ N) (ae_abs_polyWeight_le hN hγ)).trans
    (Filter.Eventually.of_forall fun η ↦ (polyAvgWeight_def γ N η).symm)

/-- The bilinear polynomial reduced Dirichlet form
`G̃_{γ,N}(f, g) = ∫ W̃^{(γ)} f g dσ_N - ⟪f, P̃^{(γ)} g⟫` (equation `\label{Dtodef}`). -/
def polyReducedForm (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (f g : EnergySpace N 1) : ℝ :=
  ∫ η, polyAvgWeight γ N η * (f η * g η) ∂uniformSimplexMeasure N 1 -
    ⟪f, polyWeightedProjOp γ N hN hγ g⟫_ℝ

/-- Unfolding lemma for `polyReducedForm`. -/
theorem polyReducedForm_def (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (f g : EnergySpace N 1) :
    polyReducedForm γ N hN hγ f g =
      ∫ η, polyAvgWeight γ N η * (f η * g η) ∂uniformSimplexMeasure N 1 -
        ⟪f, polyWeightedProjOp γ N hN hγ g⟫_ℝ := by rw [polyReducedForm]

private theorem integrable_polyAvgWeight_mul_pair {γ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f g : EnergySpace N 1) :
    Integrable (fun η ↦ polyAvgWeight γ N η * (f η * g η)) (uniformSimplexMeasure N 1) := by
  have hbound : ∀ᵐ η ∂uniformSimplexMeasure N 1, |polyAvgWeight γ N η| ≤ 1 := by
    filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
      with η hη
    rw [abs_of_nonneg (polyAvgWeight_nonneg hN hγ hη)]
    exact polyAvgWeight_le_one hN hγ hη
  have hmem := memLp_mul_of_ae_abs_le (uniformSimplexMeasure N 1) (polyAvgWeight γ N) 1
    (measurable_polyAvgWeight γ N) hbound f
  exact (hmem.integrable_mul (Lp.memLp g)).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

/-- `polyReducedForm` is symmetric in its two arguments. -/
theorem polyReducedForm_symm (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (f g : EnergySpace N 1) :
    polyReducedForm γ N hN hγ f g = polyReducedForm γ N hN hγ g f := by
  rw [polyReducedForm_def, polyReducedForm_def]; congr 1
  · exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  · have hsym := polyWeightedProjOp_isSymmetric γ N hN hγ f g
    simp only [ContinuousLinearMap.coe_coe] at hsym
    rw [← hsym, real_inner_comm]

/-- Left additivity of `polyReducedForm`. -/
theorem polyReducedForm_add_left (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (f₁ f₂ g : EnergySpace N 1) :
    polyReducedForm γ N hN hγ (f₁ + f₂) g =
      polyReducedForm γ N hN hγ f₁ g + polyReducedForm γ N hN hγ f₂ g := by
  rw [polyReducedForm_def, polyReducedForm_def, polyReducedForm_def, inner_add_left]
  have hint :
      ∫ η, polyAvgWeight γ N η * ((f₁ + f₂) η * g η) ∂uniformSimplexMeasure N 1 =
        ∫ η, polyAvgWeight γ N η * (f₁ η * g η) ∂uniformSimplexMeasure N 1 +
          ∫ η, polyAvgWeight γ N η * (f₂ η * g η) ∂uniformSimplexMeasure N 1 := by
    rw [← integral_add (integrable_polyAvgWeight_mul_pair hN hγ f₁ g)
      (integrable_polyAvgWeight_mul_pair hN hγ f₂ g)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f₁ f₂] with η hη
    simp only [Pi.add_apply] at hη; rw [hη]; ring
  rw [hint]; ring

/-- Right additivity of `polyReducedForm`. -/
theorem polyReducedForm_add_right (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (f g₁ g₂ : EnergySpace N 1) :
    polyReducedForm γ N hN hγ f (g₁ + g₂) =
      polyReducedForm γ N hN hγ f g₁ + polyReducedForm γ N hN hγ f g₂ := by
  rw [polyReducedForm_symm, polyReducedForm_add_left, polyReducedForm_symm γ N hN hγ g₁,
    polyReducedForm_symm γ N hN hγ g₂]

/-- Left homogeneity of `polyReducedForm`. -/
theorem polyReducedForm_smul_left (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (f g : EnergySpace N 1) :
    polyReducedForm γ N hN hγ (c • f) g = c * polyReducedForm γ N hN hγ f g := by
  rw [polyReducedForm_def, polyReducedForm_def, real_inner_smul_left]
  have hint :
      ∫ η, polyAvgWeight γ N η * ((c • f) η * g η) ∂uniformSimplexMeasure N 1 =
        c * ∫ η, polyAvgWeight γ N η * (f η * g η) ∂uniformSimplexMeasure N 1 := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with η hη
    simp only [Pi.smul_apply, smul_eq_mul] at hη; rw [hη]; ring
  rw [hint]; ring

/-- Right homogeneity of `polyReducedForm`. -/
theorem polyReducedForm_smul_right (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (f g : EnergySpace N 1) :
    polyReducedForm γ N hN hγ f (c • g) = c * polyReducedForm γ N hN hγ f g := by
  rw [polyReducedForm_symm, polyReducedForm_smul_left, polyReducedForm_symm]

/-- Sum-of-integrals representation of `G̃_{γ,N}(f, f)` (equation `\label{wabnd1B}` RHS). -/
theorem polyReducedForm_self_eq_sum_integral (γ : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1) :
    polyReducedForm γ N hN hγ f f =
      (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, polyWeight γ N (η k) * (f η - coordProjOp N k f η) ^ 2
          ∂uniformSimplexMeasure N 1 := by
  rw [polyReducedForm_def,
    avg_integral_mul_sub_coordProjOp_sq N (polyWeight γ N) _ (ratio_rpow_nonneg hN)
      (measurable_polyWeight γ N) (ae_abs_polyWeight_le hN hγ) f]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
    dsimp only; rw [polyAvgWeight_def]; ring)

/-- `polyReducedForm` is positive semidefinite on `EnergySpace N 1`. -/
theorem polyReducedForm_nonneg (γ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (f : EnergySpace N 1) : 0 ≤ polyReducedForm γ N hN hγ f f := by
  rw [polyReducedForm_self_eq_sum_integral]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ integral_nonneg_of_ae ?_)
  filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
    with η hη
  exact mul_nonneg (polyWeight_nonneg hN hγ (coord_mem_Icc hη k)) (sq_nonneg _)

/-- Form comparison `G̃_{γ,N}(f, f) ≤ G_{γ,N}(f, f)` (equation `\label{wabnd1B}`). -/
theorem reducedForm_ge_polyReducedForm {γ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1) :
    polyReducedForm γ N hN hγ f f ≤ reducedForm γ N hN hγ.1 f f := by
  rw [polyReducedForm_self_eq_sum_integral, reducedForm_self_eq]
  have hN0 : 0 ≤ 1 / (N : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hN0
  have hint_poly : Integrable (fun η ↦ polyWeight γ N (η k) * (f η - coordProjOp N k f η) ^ 2)
      (uniformSimplexMeasure N 1) :=
    (integrable_coord_mul_sq N k (polyWeight γ N) _ (measurable_polyWeight γ N)
      (ae_abs_polyWeight_le hN hγ k) (f - coordProjOp N k f)).congr
      ((Lp.coeFn_sub f (coordProjOp N k f)).mono fun _ h ↦ by
        simp only [Pi.sub_apply] at h; dsimp only; rw [h])
  have hint_slice : Integrable (fun η ↦ sliceWeight γ N (η k) * (f η - coordProjOp N k f η) ^ 2)
      (uniformSimplexMeasure N 1) :=
    (integrable_coord_mul_sq N k (sliceWeight γ N) _ (measurable_sliceWeight γ N)
      (ae_abs_sliceWeight_le hγ.1 hN k) (f - coordProjOp N k f)).congr
      ((Lp.coeFn_sub f (coordProjOp N k f)).mono fun _ h ↦ by
        simp only [Pi.sub_apply] at h; dsimp only; rw [h])
  refine integral_mono_ae hint_poly hint_slice ?_
  filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
    with η hη
  exact mul_le_mul_of_nonneg_right
    (polyWeight_le_sliceWeight hN hγ (coord_mem_Icc hη k)) (sq_nonneg _)

/-- Remark `\label{GTREM}`: any spectral gap lower bound for `G̃_{γ,N}` yields the same lower
bound for `Γ_{γ,N}`. -/
theorem le_reducedGap_of_polyReducedForm {γ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : ∀ f : EnergySpace N 1, ‖f‖ = 1 → ⟪f, constOne N 1⟫_ℝ = 0 →
      c ≤ polyReducedForm γ N hN hγ f f) :
    c ≤ reducedGap γ N hN hγ.1 :=
  le_reducedGap_of_forall hN hγ.1 fun f hf horth ↦
    (hc f hf horth).trans (reducedForm_ge_polyReducedForm hN hγ f)

end PolynomialForm

end Papers.arxiv_2504_13533
