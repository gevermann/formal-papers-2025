module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "Concentration Inequalities
   for Sub-Weibull Random Tensors", arXiv:2509.03439 (v2), https://arxiv.org/abs/2509.03439.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03439.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne

/-!
# Martingale Analysis of Euclidean Functions of Simple Random Tensors

This module formalizes the sound results of Section 5 of
*Concentration Inequalities for Sub-Weibull Random Tensors* (`arXiv:2509.03439v2`):
the conditional effective matrix $Q_k$, Lemma 5.2 (`\label{lem:5.2}`), and the unconditional
pointwise quadratic-form and operator-norm bounds on $Q_k$ from Proposition 5.4
(`\label{prop:5.4}`).

## Main definitions

* `simpleTensorSlice`, `simpleTensorWith`:
  simple tensors obtained by freezing past modes `j < k` at `ω`, inserting a vector `u` (or
  standard basis vector `EuclideanSpace.single a 1`) at mode `k`, and evaluating future modes
  `j > k` at `ω'`.
* `effectiveMatrix`:
  the conditional effective Hessian matrix $Q_k(\omega)$ of Lemma 5.2 (`\label{lem:5.2}`).

## Main results

* `effectiveMatrix_eq_of_eq_lt`, `effectiveMatrix_isSymm`, `effectiveMatrix_posSemidef`,
  `stronglyMeasurable_effectiveMatrix`:
  past-dependence, symmetry, positive semidefiniteness, and $\mathcal{F}_k$-measurability of
  $Q_k$.
* `condExp_succ_sq_euclidean`, `condExp_curr_sq_euclidean`,
  `condExp_curr_sq_euclidean_eq_trace`, `lem_5_2_quadratic_decomposition`,
  `lem_5_2_quadratic_decomposition_sub_trace`:
  Lemma 5.2 (`\label{lem:5.2}`), quadratic decomposition of the martingale increments
  $\Delta_k = \mathbb{E}[Z \mid \mathcal{F}_{k+1}] - \mathbb{E}[Z \mid \mathcal{F}_k]$.
* `quadForm_effectiveMatrix_le`, `quadFormVec_effectiveMatrix_le`, `opNorm_effectiveMatrix_le`:
  pointwise quadratic-form and operator-norm bounds on $Q_k$ (`\label{prop:5.4}`, proof).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator Matrix

namespace Papers.arxiv_2509_03439

/-! ### Private Finset Partition, Independence, and Measure Helpers -/

section PrivateHelpers

private def ltIdx {d : ℕ} (k : Fin d) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d ↦ j < k

private def leIdx {d : ℕ} (k : Fin d) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d ↦ j ≤ k

private def gtIdx {d : ℕ} (k : Fin d) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d ↦ k < j

private def geIdx {d : ℕ} (k : Fin d) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d ↦ k ≤ j

private lemma prod_eq_prod_leIdx_mul_prod_gtIdx {d : ℕ} (k : Fin d) (g : Fin d → ℝ) :
    ∏ j : Fin d, g j = (∏ j ∈ leIdx k, g j) * (∏ j ∈ gtIdx k, g j) := by
  have hpart := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d))
    (fun j : Fin d ↦ j ≤ k) g
  have hgt : Finset.univ.filter (fun j : Fin d ↦ ¬ j ≤ k) = gtIdx k := by
    ext j; simp only [gtIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  rw [← hpart, leIdx, hgt]

private lemma prod_eq_prod_ltIdx_mul_prod_geIdx {d : ℕ} (k : Fin d) (g : Fin d → ℝ) :
    ∏ j : Fin d, g j = (∏ j ∈ ltIdx k, g j) * (∏ j ∈ geIdx k, g j) := by
  have hpart := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d))
    (fun j : Fin d ↦ j < k) g
  have hge : Finset.univ.filter (fun j : Fin d ↦ ¬ j < k) = geIdx k := by
    ext j; simp only [geIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [← hpart, ltIdx, hge]

private lemma prod_leIdx_eq {d : ℕ} (k : Fin d) (g : Fin d → ℝ) :
    ∏ j ∈ leIdx k, g j = g k * ∏ j ∈ ltIdx k, g j := by
  have hins : leIdx k = insert k (ltIdx k) := by
    ext j
    simp only [leIdx, ltIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hk : k ∉ ltIdx k := by simp [ltIdx]
  rw [hins, Finset.prod_insert hk]

private lemma prod_geIdx_eq {d : ℕ} (k : Fin d) (g : Fin d → ℝ) :
    ∏ j ∈ geIdx k, g j = g k * ∏ j ∈ gtIdx k, g j := by
  have hins : geIdx k = insert k (gtIdx k) := by
    ext j
    simp only [geIdx, gtIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.ext_iff, Fin.le_def, Fin.lt_def]
    omega
  have hk : k ∉ gtIdx k := by simp [gtIdx]
  rw [hins, Finset.prod_insert hk]

private lemma card_gtIdx {d : ℕ} (k : Fin d) : (gtIdx k).card = d - 1 - (k : ℕ) := by
  have hcard : (gtIdx k).card = (Finset.Ico ((k : ℕ) + 1) d).card := by
    refine Finset.card_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    · simp only [gtIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Ico]
      exact ⟨hj, j.isLt⟩
    · simp only [Finset.mem_Ico] at hm
      refine ⟨⟨m, hm.2⟩, ?_, rfl⟩
      simp only [gtIdx, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact hm.1
  rw [hcard, Nat.card_Ico]
  omega

private lemma ae_eq_finset_sum {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f g : ι → Ω → ℝ} (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (fun ω ↦ ∑ i ∈ s, f i ω) =ᵐ[μ] (fun ω ↦ ∑ i ∈ s, g i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hrest : ∀ j ∈ s, f j =ᵐ[μ] g j := fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    have hhead : f i =ᵐ[μ] g i := h i (Finset.mem_insert_self i s)
    filter_upwards [hhead, ih hrest] with ω h1 h2
    simp only [Finset.sum_insert hi, h1, h2]

private lemma iIndepFun_integrable_finset_prod {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ι → Ω → ℝ} (hind : iIndepFun f μ)
    (hm : ∀ i, Measurable (f i)) (hint : ∀ i, Integrable (f i) μ) (s : Finset ι) :
    Integrable (fun ω ↦ ∏ i ∈ s, f i ω) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    have hfun : (fun ω ↦ ∏ j ∈ Finset.cons i s hi, f j ω) = f i * ∏ j ∈ s, f j := by
      ext ω; simp [Finset.prod_cons]
    have hpi : (∏ j ∈ s, f j) = fun ω ↦ ∏ j ∈ s, f j ω := by
      ext ω; simp
    rw [hfun]
    exact (hind.indepFun_finsetProd_of_notMem hm hi).symm.integrable_mul (hint i)
      (hpi.symm ▸ ih)

private lemma iIndepFun_integral_finset_prod {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ι → Ω → ℝ} (hind : iIndepFun f μ)
    (hm : ∀ i, Measurable (f i)) (s : Finset ι) :
    ∫ ω, ∏ i ∈ s, f i ω ∂μ = ∏ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    have hfun : (fun ω ↦ ∏ j ∈ Finset.cons i s hi, f j ω) = f i * ∏ j ∈ s, f j := by
      ext ω; simp [Finset.prod_cons]
    have hpi : (∏ j ∈ s, f j) = fun ω ↦ ∏ j ∈ s, f j ω := by
      ext ω; simp
    have hmul_eq : ∫ ω, (f i * ∏ j ∈ s, f j) ω ∂μ =
        (∫ ω, f i ω ∂μ) * ∫ ω, (∏ j ∈ s, f j) ω ∂μ :=
      (hind.indepFun_finsetProd_of_notMem hm hi).symm.integral_fun_mul_eq_mul_integral
        (hm i).aestronglyMeasurable
        (hpi.symm ▸ Finset.aestronglyMeasurable_fun_prod s fun j _ ↦ (hm j).aestronglyMeasurable)
    have hint_eq : ∫ ω, (∏ j ∈ s, f j) ω ∂μ = ∫ ω, ∏ j ∈ s, f j ω ∂μ := by
      simp
    rw [hfun]
    change ∫ ω, (f i * ∏ j ∈ s, f j) ω ∂μ = _
    rw [hmul_eq, hint_eq, ih, Finset.prod_cons]

private lemma coord_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (j : Fin d) (a : Fin n) :
    Integrable (fun ω ↦ x j ω a) μ :=
  ((hx.memOrliczPsi j a).memLp hα (hx.measurable_coord j a).aestronglyMeasurable 1).integrable
    le_rfl

private lemma coord_mul_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (j : Fin d) (a b : Fin n) :
    Integrable (fun ω ↦ x j ω a * x j ω b) μ := by
  by_cases hab : a = b
  · subst hab
    have hmem := (hx.memOrliczPsi j a).memLp hα (hx.measurable_coord j a).aestronglyMeasurable 2
    simpa [sq] using hmem.integrable_sq
  · exact ((hx.indep_coord j).indepFun hab).integrable_mul
      (coord_integrable hα hx j a) (coord_integrable hα hx j b)

private lemma integral_coord_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} {α K : ℝ}
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (j : Fin d) (a b : Fin n) :
    ∫ ω, x j ω a * x j ω b ∂μ = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simpa [sq] using hx.integral_sq_eq_one j a
  · simp only [hab, ↓reduceIte]
    rw [((hx.indep_coord j).indepFun hab).integral_fun_mul_eq_mul_integral
        (hx.measurable_coord j a).aestronglyMeasurable
        (hx.measurable_coord j b).aestronglyMeasurable,
      hx.integral_eq_zero j a, zero_mul]

private lemma coord_mul_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} {α K : ℝ} {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSimpleRandomTensor μ n d α K x) (i i' : Fin d → Fin n) :
    iIndepFun (fun j ω ↦ x j ω (i j) * x j ω (i' j)) μ :=
  hx.indep_vec.comp (fun j (v : EuclideanSpace ℝ (Fin n)) ↦ v (i j) * v (i' j)) fun j ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (i j)).mul
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (i' j))).measurable

private lemma coord_mul_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} {α K : ℝ} {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSimpleRandomTensor μ n d α K x) (i i' : Fin d → Fin n) (j : Fin d) :
    Measurable (fun ω ↦ x j ω (i j) * x j ω (i' j)) :=
  (hx.measurable_coord j (i j)).mul (hx.measurable_coord j (i' j))

private lemma coord_mul_prod_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (i i' : Fin d → Fin n) (s : Finset (Fin d)) :
    Integrable (fun ω ↦ ∏ j ∈ s, x j ω (i j) * x j ω (i' j)) μ :=
  iIndepFun_integrable_finset_prod (coord_mul_iIndepFun hx i i')
    (coord_mul_measurable hx i i') (fun j ↦ coord_mul_integrable hα hx j (i j) (i' j)) s

private lemma integral_coord_mul_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} {α K : ℝ}
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (i i' : Fin d → Fin n) (s : Finset (Fin d)) :
    ∫ ω, ∏ j ∈ s, x j ω (i j) * x j ω (i' j) ∂μ =
      ∏ j ∈ s, if i j = i' j then (1 : ℝ) else 0 := by
  rw [iIndepFun_integral_finset_prod (coord_mul_iIndepFun hx i i')
    (coord_mul_measurable hx i i') s]
  exact Finset.prod_congr rfl fun j _ ↦ integral_coord_mul hx j (i j) (i' j)

private lemma norm_sq_vec_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (j : Fin d) :
    Integrable (fun ω ↦ ‖x j ω‖ ^ 2) μ := by
  have heq : (fun ω ↦ ‖x j ω‖ ^ 2) = fun ω ↦ ∑ i : Fin n, x j ω i * x j ω i := by
    ext ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ coord_mul_integrable hα hx j i i

private lemma integral_norm_sq_vec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (j : Fin d) :
    ∫ ω, ‖x j ω‖ ^ 2 ∂μ = (n : ℝ) := by
  have heq : (fun ω ↦ ‖x j ω‖ ^ 2) = fun ω ↦ ∑ i : Fin n, x j ω i * x j ω i := by
    ext ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ coord_mul_integrable hα hx j i i]
  simp only [integral_coord_mul hx j, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma norm_sq_vec_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} {α K : ℝ} {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSimpleRandomTensor μ n d α K x) :
    iIndepFun (fun j ω ↦ ‖x j ω‖ ^ 2) μ :=
  hx.indep_vec.comp (fun _ (v : EuclideanSpace ℝ (Fin n)) ↦ ‖v‖ ^ 2) fun _ ↦
    (continuous_norm.pow 2).measurable

private lemma norm_sq_vec_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} {α K : ℝ} {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSimpleRandomTensor μ n d α K x) (j : Fin d) :
    Measurable (fun ω ↦ ‖x j ω‖ ^ 2) :=
  (continuous_norm.pow 2).measurable.comp (hx.measurable_vec j)

private lemma integrable_prod_norm_sq_vec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (s : Finset (Fin d)) :
    Integrable (fun ω ↦ ∏ j ∈ s, ‖x j ω‖ ^ 2) μ :=
  iIndepFun_integrable_finset_prod (norm_sq_vec_iIndepFun hx) (norm_sq_vec_measurable hx)
    (norm_sq_vec_integrable hα hx) s

private lemma integral_prod_norm_sq_vec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (s : Finset (Fin d)) :
    ∫ ω, ∏ j ∈ s, ‖x j ω‖ ^ 2 ∂μ = (n : ℝ) ^ s.card := by
  rw [iIndepFun_integral_finset_prod (norm_sq_vec_iIndepFun hx) (norm_sq_vec_measurable hx) s]
  simp [integral_norm_sq_vec hα hx]

private lemma simpleTensorVec_eq_sum {n d : ℕ} (y : Fin d → Fin n → ℝ) :
    simpleTensorVec y =
      ∑ i : Fin d → Fin n, (∏ j : Fin d, y j (i j)) • EuclideanSpace.single i (1 : ℝ) := by
  have hrepr := (EuclideanSpace.basisFun (Fin d → Fin n) ℝ).sum_repr (simpleTensorVec y)
  refine hrepr.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, simpleTensorVec_apply]

end PrivateHelpers

/-! ### Conditional Tensor Slices and Effective Matrix $Q_k$ -/

/-- Simple tensor obtained from `x` by fixing past modes `j < k` at `ω`, inserting `u` at mode
`k`, and evaluating future modes `j > k` at `ω'`. -/
noncomputable def simpleTensorSlice {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin n)) (ω ω' : Ω) :
    EuclideanSpace ℝ (Fin d → Fin n) :=
  simpleTensorVec fun j i ↦
    if j < k then x j ω i else if j = k then u i else x j ω' i

/-- Coordinate evaluation of `simpleTensorSlice`. -/
@[simp]
theorem simpleTensorSlice_apply {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin n)) (ω ω' : Ω) (θ : Fin d → Fin n) :
    simpleTensorSlice x k u ω ω' θ =
      ∏ j : Fin d,
        if j < k then x j ω (θ j)
        else if j = k then u (θ j) else x j ω' (θ j) := by
  rw [simpleTensorSlice, simpleTensorVec_apply]

/-- Simple tensor slice with the `a`-th standard basis vector `EuclideanSpace.single a 1` inserted
at mode `k`. -/
noncomputable def simpleTensorWith {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d) (a : Fin n)
    (ω ω' : Ω) : EuclideanSpace ℝ (Fin d → Fin n) :=
  simpleTensorSlice x k (EuclideanSpace.single a 1) ω ω'

/-- Coordinate evaluation of `simpleTensorWith`. -/
@[simp]
theorem simpleTensorWith_apply {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d) (a : Fin n)
    (ω ω' : Ω) (θ : Fin d → Fin n) :
    simpleTensorWith x k a ω ω' θ =
      ∏ j : Fin d,
        if j < k then x j ω (θ j)
        else if j = k then EuclideanSpace.single a (1 : ℝ) (θ j) else x j ω' (θ j) :=
  simpleTensorSlice_apply x k (EuclideanSpace.single a 1) ω ω' θ

/-- Linearity of `simpleTensorSlice` in the inserted mode-`k` vector `u`. -/
theorem simpleTensorSlice_eq_sum {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin n)) (ω ω' : Ω) :
    simpleTensorSlice x k u ω ω' =
      ∑ a : Fin n, u a • simpleTensorWith x k a ω ω' := by
  ext θ
  change simpleTensorSlice x k u ω ω' θ =
    (∑ a : Fin n, u a • simpleTensorWith x k a ω ω').ofLp θ
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, simpleTensorSlice_apply]
  have hwith : ∀ a : Fin n, (simpleTensorWith x k a ω ω').ofLp θ =
      ∏ j : Fin d, if j < k then x j ω (θ j)
        else if j = k then EuclideanSpace.single a (1 : ℝ) (θ j) else x j ω' (θ j) :=
    fun a ↦ simpleTensorWith_apply x k a ω ω' θ
  simp_rw [hwith]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hk0 : ¬ k < k := lt_irrefl _
  simp only [hk0, ↓reduceIte]
  set P : ℝ := ∏ j ∈ Finset.univ.erase k,
    if j < k then x j ω (θ j) else if j = k then u (θ j) else x j ω' (θ j)
  have hP : ∀ a : Fin n,
      (∏ j ∈ Finset.univ.erase k,
        if j < k then x j ω (θ j)
        else if j = k then EuclideanSpace.single a (1 : ℝ) (θ j) else x j ω' (θ j)) = P := by
    intro a
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    by_cases hlt : j < k
    · simp [hlt]
    · simp [hlt, hjk]
  have hrhs : ∀ a : Fin n,
      u.ofLp a * ∏ j : Fin d,
        (if j < k then (x j ω).ofLp (θ j)
          else if j = k then (EuclideanSpace.single a (1 : ℝ)).ofLp (θ j)
          else (x j ω').ofLp (θ j)) =
        if a = θ k then u.ofLp a * P else 0 := by
    intro a
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hP' : (∏ j ∈ Finset.univ.erase k,
        if j < k then (x j ω).ofLp (θ j)
        else if j = k then (EuclideanSpace.single a (1 : ℝ)).ofLp (θ j)
        else (x j ω').ofLp (θ j)) = P := hP a
    rw [hP']
    simp only [hk0, ↓reduceIte, PiLp.single_apply]
    by_cases ha : a = θ k
    · subst ha; simp
    · have hne : θ k ≠ a := Ne.symm ha
      simp [ha, hne]
  simp_rw [hrhs]
  simp [Finset.sum_ite_eq']

/-- Setting `u = x k ω` and `ω' = ω` recovers `simpleRandomTensor x ω`. -/
theorem simpleTensorSlice_eq_simpleRandomTensor {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d) (ω : Ω) :
    simpleTensorSlice x k (x k ω) ω ω = simpleRandomTensor x ω := by
  ext θ
  simp only [simpleTensorSlice_apply, simpleRandomTensor_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hlt heq
  · rfl
  · subst heq; rfl
  · rfl

/-- Euclidean norm factorization of `simpleTensorSlice`. -/
theorem norm_simpleTensorSlice {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin n)) (ω ω' : Ω) :
    ‖simpleTensorSlice x k u ω ω'‖ =
      ∏ j : Fin d,
        if j < k then ‖x j ω‖ else if j = k then ‖u‖ else ‖x j ω'‖ := by
  rw [simpleTensorSlice, norm_simpleTensorVec]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hlt heq
  · have : (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ x j ω i) = x j ω := by ext; rfl
    rw [this]
  · have : (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ u i) = u := by ext; rfl
    rw [this]
  · have : (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ x j ω' i) = x j ω' := by ext; rfl
    rw [this]

/-- Squared Euclidean norm factorization of `simpleTensorSlice`. -/
theorem norm_sq_simpleTensorSlice {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin n)) (ω ω' : Ω) :
    ‖simpleTensorSlice x k u ω ω'‖ ^ 2 =
      ∏ j : Fin d,
        if j < k then ‖x j ω‖ ^ 2
        else if j = k then ‖u‖ ^ 2 else ‖x j ω'‖ ^ 2 := by
  rw [norm_simpleTensorSlice, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hlt heq <;> simp

/-- The effective conditional matrix $Q_k(\omega)$ (`lem:5.2`, `main.tex:349-351` and
`main.tex:414-417`): integrating the bilinear Hessian of `‖A(X)‖^2` at mode `k` over future
modes `j > k` with past modes `j < k` frozen at `ω`. -/
noncomputable def effectiveMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H)
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦
    ∫ ω', inner ℝ (A (simpleTensorWith x k a ω ω')) (A (simpleTensorWith x k b ω ω')) ∂μ

/-- Entrywise evaluation of `effectiveMatrix`. -/
@[simp]
theorem effectiveMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H)
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d) (ω : Ω) (a b : Fin n) :
    effectiveMatrix μ A x k ω a b =
      ∫ ω', inner ℝ (A (simpleTensorWith x k a ω ω')) (A (simpleTensorWith x k b ω ω')) ∂μ := by
  rw [effectiveMatrix, Matrix.of_apply]

/-- `effectiveMatrix μ A x k ω` depends only on the past coordinates `j < k`. -/
theorem effectiveMatrix_eq_of_eq_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H)
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d) {ω₁ ω₂ : Ω}
    (h : ∀ j : Fin d, j < k → x j ω₁ = x j ω₂) :
    effectiveMatrix μ A x k ω₁ = effectiveMatrix μ A x k ω₂ := by
  ext a b
  simp only [effectiveMatrix_apply]
  refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
  dsimp only
  have hs (c : Fin n) : simpleTensorWith x k c ω₁ ω' = simpleTensorWith x k c ω₂ ω' := by
    ext θ
    simp only [simpleTensorWith_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs with hlt
    · rw [h j hlt]
    · rfl
    · rfl
  rw [hs a, hs b]

/-- The effective matrix `effectiveMatrix μ A x k ω` is symmetric. -/
theorem effectiveMatrix_isSymm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H)
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d) (ω : Ω) :
    (effectiveMatrix μ A x k ω).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, effectiveMatrix_apply]
  exact integral_congr_ae (ae_of_all _ fun ω' ↦ real_inner_comm _ _)

private lemma measurable_simpleTensorWith_prod {Ω : Type*} (mΩ : MeasurableSpace Ω)
    {n d : ℕ} (x : Fin d → Ω → EuclideanSpace ℝ (Fin n))
    (hx : ∀ j, @Measurable Ω (EuclideanSpace ℝ (Fin n)) mΩ inferInstance (x j))
    (k : Fin d) (c : Fin n) :
    @Measurable (Ω × Ω) (EuclideanSpace ℝ (Fin d → Fin n))
      ((tensorSigma x k).prod mΩ) inferInstance
      fun p : Ω × Ω ↦ simpleTensorWith x k c p.1 p.2 := by
  let mProd : MeasurableSpace (Ω × Ω) := (tensorSigma x k).prod mΩ
  let _ := mProd
  have hcoord (θ : Fin d → Fin n) :
      @Measurable (Ω × Ω) ℝ mProd _ fun p : Ω × Ω ↦ simpleTensorWith x k c p.1 p.2 θ := by
    let _ := mProd
    simp_rw [simpleTensorWith_apply]
    refine Finset.measurable_fun_prod Finset.univ fun j _ ↦ ?_
    by_cases hlt : j < k
    · simp only [hlt, ↓reduceIte]
      have hj_mk : @Measurable Ω (EuclideanSpace ℝ (Fin n)) (tensorSigma x k) inferInstance
          (x j) := by
        let _ : MeasurableSpace Ω := tensorSigma x k
        exact Measurable.of_comap_le
          (le_iSup₂ (f := fun j _ ↦ MeasurableSpace.comap (x j) inferInstance) j hlt)
      exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (θ j)).measurable.comp
        (hj_mk.comp (@measurable_fst Ω Ω (tensorSigma x k) mΩ))
    · by_cases heq : j = k
      · subst heq
        simp only [lt_irrefl, ↓reduceIte]
        exact measurable_const
      · simp only [hlt, ↓reduceIte, heq]
        exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (θ j)).measurable.comp
          ((hx j).comp (@measurable_snd Ω Ω (tensorSigma x k) mΩ))
  have hpi : @Measurable (Ω × Ω) ((Fin d → Fin n) → ℝ) mProd _
      fun p : Ω × Ω ↦ fun θ ↦ simpleTensorWith x k c p.1 p.2 θ := by
    let _ := mProd
    exact Measurable.of_eval hcoord
  have heq_fun : (fun p : Ω × Ω ↦ simpleTensorWith x k c p.1 p.2) =
      WithLp.toLp 2 ∘ (fun p : Ω × Ω ↦ fun θ ↦ simpleTensorWith x k c p.1 p.2 θ) := by
    ext p θ; rfl
  rw [heq_fun]
  let _ := mProd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d → Fin n ↦ ℝ)).measurable.comp hpi

private lemma stronglyMeasurable_matrix_of_entries {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : Ω → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ a b : Fin n, StronglyMeasurable (fun ω ↦ M ω a b)) :
    StronglyMeasurable M := by
  let E (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i = a ∧ j = b then 1 else 0
  have hsum : M = fun ω ↦ ∑ a : Fin n, ∑ b : Fin n, M ω a b • E a b := by
    ext ω i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
    have h1 : ∀ a : Fin n,
        (∑ b : Fin n, M ω a b * if i = a ∧ j = b then 1 else 0) =
          if i = a then M ω a j else 0 := by
      intro a
      by_cases hia : i = a
      · subst hia; simp
      · simp [hia]
    simp_rw [h1]
    simp
  rw [hsum]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ ↦ ?_
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦ ?_
  exact (h a b).smul_const (E a b)

private lemma stronglyMeasurable_integral_right_helper {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ : Measure Ω₂) [SFinite μ] (g : Ω₁ → Ω₂ → ℝ)
    (hg : StronglyMeasurable (Function.uncurry g)) :
    StronglyMeasurable fun ω ↦ ∫ ω', g ω ω' ∂μ :=
  hg.integral_prod_right

private lemma stronglyMeasurable_of_measurable_real {α : Type*} [MeasurableSpace α] (f : α → ℝ)
    (hf : Measurable f) : StronglyMeasurable f :=
  hf.stronglyMeasurable

/-- Measurability of `effectiveMatrix μ A x k` with respect to `tensorFiltration x hx k`. -/
theorem stronglyMeasurable_effectiveMatrix {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H)
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (hx : ∀ j, Measurable (x j)) (k : Fin d) :
    StronglyMeasurable[tensorFiltration x hx k] (effectiveMatrix μ A x k) := by
  refine @stronglyMeasurable_matrix_of_entries Ω (tensorSigma x k) n
    (effectiveMatrix μ A x k) fun a b ↦ ?_
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d → Fin n) ×
      EuclideanSpace ℝ (Fin d → Fin n) ↦ inner ℝ (A p.1) (A p.2)) :=
    continuous_inner.comp ((A.continuous.comp continuous_fst).prodMk
      (A.continuous.comp continuous_snd))
  have huncurry : StronglyMeasurable[(tensorSigma x k).prod mΩ]
      (Function.uncurry fun ω ω' ↦
        inner ℝ (A (simpleTensorWith x k a ω ω')) (A (simpleTensorWith x k b ω ω'))) :=
    @stronglyMeasurable_of_measurable_real (Ω × Ω) ((tensorSigma x k).prod mΩ) _
      (hcont.measurable.comp ((measurable_simpleTensorWith_prod mΩ x hx k a).prodMk
        (measurable_simpleTensorWith_prod mΩ x hx k b)))
  have hint_prod :=
    @stronglyMeasurable_integral_right_helper Ω Ω (tensorSigma x k) mΩ μ _ _ huncurry
  simpa only [effectiveMatrix_apply] using hint_prod

/-- Under entrywise integrability, `quadFormVec (effectiveMatrix μ A x k ω) u` equals the
expected squared norm `∫ ω', ‖A (simpleTensorSlice x k (WithLp.toLp 2 u) ω ω')‖ ^ 2 ∂μ`. -/
theorem quadFormVec_effectiveMatrix_eq_integral_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H)
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d) (ω : Ω)
    (hint : ∀ a b : Fin n, Integrable
      (fun ω' ↦ inner ℝ (A (simpleTensorWith x k a ω ω')) (A (simpleTensorWith x k b ω ω'))) μ)
    (u : Fin n → ℝ) :
    ProbabilityTheory.QuadraticConc.quadFormVec (effectiveMatrix μ A x k ω) u =
      ∫ ω', ‖A (simpleTensorSlice x k (WithLp.toLp 2 u) ω ω')‖ ^ 2 ∂μ := by
  rw [ProbabilityTheory.QuadraticConc.quadFormVec_eq_sum]
  have hterm (a b : Fin n) :
      effectiveMatrix μ A x k ω a b * u a * u b =
        ∫ ω', u a * u b *
          inner ℝ (A (simpleTensorWith x k a ω ω')) (A (simpleTensorWith x k b ω ω')) ∂μ := by
    rw [effectiveMatrix_apply, mul_assoc, mul_comm _ (u a * u b), ← integral_const_mul]
  have hint_ab (a b : Fin n) : Integrable (fun ω' ↦ u a * u b *
      inner ℝ (A (simpleTensorWith x k a ω ω')) (A (simpleTensorWith x k b ω ω'))) μ :=
    (hint a b).const_mul _
  simp_rw [hterm]
  have hinner (a : Fin n) :
      (∑ b : Fin n, ∫ ω', u a * u b *
        inner ℝ (A (simpleTensorWith x k a ω ω')) (A (simpleTensorWith x k b ω ω')) ∂μ) =
        ∫ ω', ∑ b : Fin n, u a * u b *
          inner ℝ (A (simpleTensorWith x k a ω ω'))
            (A (simpleTensorWith x k b ω ω')) ∂μ :=
    (integral_finsetSum Finset.univ fun b _ ↦ hint_ab a b).symm
  simp_rw [hinner]
  rw [← integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ hint_ab a b]
  refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
  dsimp only
  have hlin : A (simpleTensorSlice x k (WithLp.toLp 2 u) ω ω') =
      ∑ a : Fin n, u a • A (simpleTensorWith x k a ω ω') := by
    rw [simpleTensorSlice_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul]
  rw [← real_inner_self_eq_norm_sq, hlin, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Under entrywise integrability, `effectiveMatrix μ A x k ω` is positive semidefinite. -/
theorem effectiveMatrix_posSemidef_of_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H)
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d) (ω : Ω)
    (hint : ∀ a b : Fin n, Integrable
      (fun ω' ↦ inner ℝ (A (simpleTensorWith x k a ω ω')) (A (simpleTensorWith x k b ω ω'))) μ) :
    (effectiveMatrix μ A x k ω).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (effectiveMatrix_isSymm μ A x k ω)) fun u ↦ ?_
  simp only [star_trivial]
  rw [← ProbabilityTheory.QuadraticConc.quadFormVec_def,
    quadFormVec_effectiveMatrix_eq_integral_of_integrable μ A x k ω hint u]
  exact integral_nonneg fun ω' ↦ sq_nonneg _

/-! ### Algebraic Expansions and Integrability for Simple Random Tensors -/

section TensorExpansions

private lemma sq_euclidean_simpleRandomTensor_eq_sum {Ω : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H)
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    ‖A (simpleRandomTensor x ω)‖ ^ 2 =
      ∑ i : Fin d → Fin n, ∑ i' : Fin d → Fin n,
        inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
          ∏ j : Fin d, x j ω (i j) * x j ω (i' j) := by
  have hlin : A (simpleRandomTensor x ω) =
      ∑ i : Fin d → Fin n, (∏ j : Fin d, x j ω (i j)) • A (EuclideanSpace.single i 1) := by
    have hsrt : simpleRandomTensor x ω =
        ∑ i : Fin d → Fin n, (∏ j : Fin d, x j ω (i j)) • EuclideanSpace.single i (1 : ℝ) := by
      have hrepr := (EuclideanSpace.basisFun (Fin d → Fin n) ℝ).sum_repr (simpleRandomTensor x ω)
      refine hrepr.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, simpleRandomTensor_apply]
    rw [hsrt, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  rw [← real_inner_self_eq_norm_sq, hlin, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  calc (∏ x_1 : Fin d, (x x_1 ω).ofLp (i x_1)) *
        ((∏ x_1 : Fin d, (x x_1 ω).ofLp (i' x_1)) *
          inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)))
      = inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
          ((∏ x_1 : Fin d, (x x_1 ω).ofLp (i x_1)) *
            (∏ x_1 : Fin d, (x x_1 ω).ofLp (i' x_1))) := by ring
    _ = inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
          ∏ x_1 : Fin d, (x x_1 ω).ofLp (i x_1) * (x x_1 ω).ofLp (i' x_1) := by
        rw [← Finset.prod_mul_distrib]

private lemma inner_simpleTensorWith_eq_sum {Ω : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H)
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin d) (a b : Fin n) (ω ω' : Ω) :
    inner ℝ (A (simpleTensorWith x k a ω ω')) (A (simpleTensorWith x k b ω ω')) =
      ∑ i : Fin d → Fin n, ∑ i' : Fin d → Fin n,
        (inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
            (if i k = a then (1 : ℝ) else 0) * (if i' k = b then (1 : ℝ) else 0) *
            ∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
          ∏ j ∈ gtIdx k, x j ω' (i j) * x j ω' (i' j) := by
  have hlin (c : Fin n) : A (simpleTensorWith x k c ω ω') =
      ∑ i : Fin d → Fin n,
        ((if i k = c then (1 : ℝ) else 0) * (∏ j ∈ ltIdx k, x j ω (i j)) *
          (∏ j ∈ gtIdx k, x j ω' (i j))) • A (EuclideanSpace.single i 1) := by
    rw [simpleTensorWith, simpleTensorSlice, simpleTensorVec_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    congr 1
    let g : Fin d → ℝ := fun j ↦
      if j < k then x j ω (i j)
      else if j = k then EuclideanSpace.single c (1 : ℝ) (i j) else x j ω' (i j)
    have hg_eq : (∏ j : Fin d, if j < k then x j ω (i j)
        else if j = k then EuclideanSpace.single c (1 : ℝ) (i j) else x j ω' (i j)) =
        ∏ j : Fin d, g j := rfl
    rw [hg_eq, prod_eq_prod_ltIdx_mul_prod_geIdx k g, prod_geIdx_eq k g]
    have hlt_prod : ∏ j ∈ ltIdx k, g j = ∏ j ∈ ltIdx k, x j ω (i j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have h : j < k := (Finset.mem_filter.mp hj).2
      dsimp only [g]
      simp only [h, ↓reduceIte]
    have hgt_prod : ∏ j ∈ gtIdx k, g j = ∏ j ∈ gtIdx k, x j ω' (i j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have h : k < j := (Finset.mem_filter.mp hj).2
      have h1 : ¬ j < k := not_lt.mpr h.le
      have h2 : j ≠ k := ne_of_gt h
      dsimp only [g]
      simp only [h1, ↓reduceIte, h2]
    have hk_val : g k = if i k = c then (1 : ℝ) else 0 := by
      have h1 : ¬ k < k := lt_irrefl _
      dsimp only [g]
      simp only [h1, ↓reduceIte, PiLp.single_apply, eq_comm]
    rw [hlt_prod, hgt_prod, hk_val]
    ring
  rw [hlin a, hlin b, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  have hlt_mul : (∏ j ∈ ltIdx k, (x j ω).ofLp (i j)) * ∏ j ∈ ltIdx k, (x j ω).ofLp (i' j) =
      ∏ j ∈ ltIdx k, (x j ω).ofLp (i j) * (x j ω).ofLp (i' j) :=
    Finset.prod_mul_distrib.symm
  have hgt_mul : (∏ j ∈ gtIdx k, (x j ω').ofLp (i j)) * ∏ j ∈ gtIdx k, (x j ω').ofLp (i' j) =
      ∏ j ∈ gtIdx k, (x j ω').ofLp (i j) * (x j ω').ofLp (i' j) :=
    Finset.prod_mul_distrib.symm
  calc (((if i k = a then (1 : ℝ) else 0) * ∏ j ∈ ltIdx k, (x j ω).ofLp (i j)) *
          ∏ j ∈ gtIdx k, (x j ω').ofLp (i j)) *
        ((((if i' k = b then (1 : ℝ) else 0) * ∏ j ∈ ltIdx k, (x j ω).ofLp (i' j)) *
          ∏ j ∈ gtIdx k, (x j ω').ofLp (i' j)) *
          inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)))
      = inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
          (if i k = a then 1 else 0) * (if i' k = b then 1 else 0) *
          ((∏ j ∈ ltIdx k, (x j ω).ofLp (i j)) * ∏ j ∈ ltIdx k, (x j ω).ofLp (i' j)) *
          ((∏ j ∈ gtIdx k, (x j ω').ofLp (i j)) * ∏ j ∈ gtIdx k, (x j ω').ofLp (i' j)) := by
        ring
    _ = _ := by rw [hlt_mul, hgt_mul]

end TensorExpansions

/-- Integrability of the entries inside the Bochner integral defining `effectiveMatrix`
for a simple random tensor of class `S_α` (`0 < α`). -/
theorem integrable_inner_simpleTensorWith {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H) (k : Fin d) (ω : Ω) (a b : Fin n) :
    Integrable
      (fun ω' ↦ inner ℝ (A (simpleTensorWith x k a ω ω')) (A (simpleTensorWith x k b ω ω'))) μ := by
  simp_rw [inner_simpleTensorWith_eq_sum A x k a b ω]
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun i' _ ↦ ?_
  exact (coord_mul_prod_integrable hα hx i i' (gtIdx k)).const_mul _

/-- For a simple random tensor (`0 < α`), `effectiveMatrix μ A x k ω` is positive
semidefinite. -/
theorem effectiveMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H) (k : Fin d) (ω : Ω) :
    (effectiveMatrix μ A x k ω).PosSemidef :=
  effectiveMatrix_posSemidef_of_integrable μ A x k ω
    (integrable_inner_simpleTensorWith hα hx A k ω)

/-- Quadratic form of `effectiveMatrix` expressed as the conditional expectation over future
modes `j > k` (`main.tex:416`). -/
theorem quadFormVec_effectiveMatrix_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H) (k : Fin d) (ω : Ω)
    (u : EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.QuadraticConc.quadFormVec (effectiveMatrix μ A x k ω) u =
      ∫ ω', ‖A (simpleTensorSlice x k u ω ω')‖ ^ 2 ∂μ := by
  have hu : WithLp.toLp 2 (WithLp.ofLp u) = u := rfl
  simpa only [hu] using quadFormVec_effectiveMatrix_eq_integral_of_integrable μ A x k ω
    (integrable_inner_simpleTensorWith hα hx A k ω) u

/-- `ProbabilityTheory.quadForm` version of `quadFormVec_effectiveMatrix_eq_integral`. -/
theorem quadForm_effectiveMatrix_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H) (k : Fin d) (ω : Ω)
    (u : EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.quadForm (effectiveMatrix μ A x k ω) (fun i _ ↦ u i) ω =
      ∫ ω', ‖A (simpleTensorSlice x k u ω ω')‖ ^ 2 ∂μ := by
  rw [← ProbabilityTheory.QuadraticConc.quadFormVec_eq_quadForm
    (effectiveMatrix μ A x k ω) (fun _ ↦ u) ω]
  exact quadFormVec_effectiveMatrix_eq_integral hα hx A k ω u

section MatrixExpansions

private lemma effectiveMatrix_apply_eq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H) (k : Fin d) (ω : Ω) (a b : Fin n) :
    effectiveMatrix μ A x k ω a b =
      ∑ i : Fin d → Fin n, ∑ i' : Fin d → Fin n,
        inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
          (if i k = a then (1 : ℝ) else 0) * (if i' k = b then (1 : ℝ) else 0) *
          (∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
          (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0) := by
  rw [effectiveMatrix_apply]
  simp_rw [inner_simpleTensorWith_eq_sum A x k a b ω]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun i' _ ↦
    (coord_mul_prod_integrable hα hx i i' (gtIdx k)).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun i' _ ↦
    (coord_mul_prod_integrable hα hx i i' (gtIdx k)).const_mul _]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [integral_const_mul, integral_coord_mul_prod hx i i' (gtIdx k)]

private lemma quadForm_effectiveMatrix_eq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H) (k : Fin d) (ω : Ω) :
    ProbabilityTheory.quadForm (effectiveMatrix μ A x k ω) (fun a ω' ↦ x k ω' a) ω =
      ∑ i : Fin d → Fin n, ∑ i' : Fin d → Fin n,
        inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
          (∏ j ∈ leIdx k, x j ω (i j) * x j ω (i' j)) *
          (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0) := by
  rw [ProbabilityTheory.quadForm_def]
  simp_rw [effectiveMatrix_apply_eq_sum hα hx A k ω, Finset.sum_mul]
  have hswap1 : ∀ a : Fin n,
      (∑ b : Fin n, ∑ i : Fin d → Fin n, ∑ i' : Fin d → Fin n,
        inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
          (if i k = a then (1 : ℝ) else 0) * (if i' k = b then (1 : ℝ) else 0) *
          (∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
          (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0) *
          x k ω a * x k ω b) =
        ∑ i : Fin d → Fin n, ∑ i' : Fin d → Fin n, ∑ b : Fin n,
          inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
            (if i k = a then (1 : ℝ) else 0) * (if i' k = b then (1 : ℝ) else 0) *
            (∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
            (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0) *
            x k ω a * x k ω b := by
    intro a
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  have hsum_ab :
      (∑ a : Fin n, ∑ b : Fin n,
        inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
          (if i k = a then (1 : ℝ) else 0) * (if i' k = b then (1 : ℝ) else 0) *
          (∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
          (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0) *
          x k ω a * x k ω b) =
        inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
          (x k ω (i k) * x k ω (i' k) * ∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
          (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0) := by
    have hfactor (a b : Fin n) :
        inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
            (if i k = a then (1 : ℝ) else 0) * (if i' k = b then (1 : ℝ) else 0) *
            (∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
            (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0) *
            x k ω a * x k ω b =
          inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
            (∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
            (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0) *
            ((if i k = a then x k ω a else 0) * (if i' k = b then x k ω b else 0)) := by
      split_ifs <;> ring
    simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
    have hsum1 : (∑ a : Fin n, if i k = a then x k ω a else 0) = x k ω (i k) := by
      have heq : (∑ a : Fin n, if i k = a then x k ω a else 0) =
          ∑ a : Fin n, if a = i k then x k ω a else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by simp [eq_comm]
      rw [heq, Finset.sum_ite_eq']
      simp
    have hsum2 : (∑ b : Fin n, if i' k = b then x k ω b else 0) = x k ω (i' k) := by
      have heq : (∑ b : Fin n, if i' k = b then x k ω b else 0) =
          ∑ b : Fin n, if b = i' k then x k ω b else 0 :=
        Finset.sum_congr rfl fun b _ ↦ by simp [eq_comm]
      rw [heq, Finset.sum_ite_eq']
      simp
    rw [hsum1, hsum2]
    ring
  rw [hsum_ab, ← prod_leIdx_eq k (fun j ↦ x j ω (i j) * x j ω (i' j))]

private lemma trace_effectiveMatrix_eq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H) (k : Fin d) (ω : Ω) :
    (effectiveMatrix μ A x k ω).trace =
      ∑ i : Fin d → Fin n, ∑ i' : Fin d → Fin n,
        inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
          (∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
          (∏ j ∈ geIdx k, if i j = i' j then (1 : ℝ) else 0) := by
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [effectiveMatrix_apply_eq_sum hα hx A k ω]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  have hfactor (a : Fin n) :
      inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
          (if i k = a then (1 : ℝ) else 0) * (if i' k = a then (1 : ℝ) else 0) *
          (∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
          (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0) =
        inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
          (∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
          (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0) *
          (if a = i k ∧ a = i' k then (1 : ℝ) else 0) := by
    have hite : (if i k = a then (1 : ℝ) else 0) * (if i' k = a then (1 : ℝ) else 0) =
        if a = i k ∧ a = i' k then (1 : ℝ) else 0 := by
      by_cases ha : a = i k <;> by_cases hb : a = i' k <;> simp [ha, hb, eq_comm]
    calc inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
            (if i k = a then (1 : ℝ) else 0) * (if i' k = a then (1 : ℝ) else 0) *
            (∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
            (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0)
        = inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
            (∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
            (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0) *
            ((if i k = a then (1 : ℝ) else 0) * (if i' k = a then (1 : ℝ) else 0)) := by ring
      _ = _ := by rw [hite]
  simp_rw [hfactor, ← Finset.mul_sum]
  have hdiag : (∑ a : Fin n, if a = i k ∧ a = i' k then (1 : ℝ) else 0) =
      if i k = i' k then 1 else 0 := by
    by_cases h : i k = i' k
    · have heq : (∑ a : Fin n, if a = i k ∧ a = i' k then (1 : ℝ) else 0) =
          ∑ a : Fin n, if a = i k then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by
          by_cases ha : a = i k <;> simp [ha, h]
      rw [heq, Finset.sum_ite_eq']
      simp [h]
    · have h0 : ∀ a : Fin n, ¬ (a = i k ∧ a = i' k) := fun a ⟨ha1, ha2⟩ ↦ h (ha1.symm.trans ha2)
      simp [h, h0]
  rw [hdiag, mul_assoc (inner ℝ _ _ * _), mul_comm (∏ j ∈ gtIdx k, _),
    ← prod_geIdx_eq k (fun j ↦ if i j = i' j then (1 : ℝ) else 0)]

end MatrixExpansions

/-! ### Lemma 5.2: Quadratic Decomposition of Martingale Increments -/

/-- Integrability of `f (simpleRandomTensor x ω) ^ 2` for a Euclidean function `f` and simple
random tensor `x` of class `S_α` (`0 < α`). -/
theorem integrable_sq_simpleRandomTensor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    {A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H}
    {f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ} (hf : IsEuclideanFunctionOf A f) :
    Integrable (fun ω ↦ f (simpleRandomTensor x ω) ^ 2) μ := by
  have heq : (fun ω ↦ f (simpleRandomTensor x ω) ^ 2) =
      fun ω ↦ ‖A (simpleRandomTensor x ω)‖ ^ 2 := by
    ext ω; rw [hf.apply]
  rw [heq]
  simp_rw [sq_euclidean_simpleRandomTensor_eq_sum A x]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun i' _ ↦
      (coord_mul_prod_integrable hα hx i i' Finset.univ).const_mul _

private lemma stronglyMeasurable_of_comap_prod {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (i i' : Fin d → Fin n)
    (S : Finset (Fin d)) (m : MeasurableSpace Ω)
    (hm : ∀ j ∈ S, MeasurableSpace.comap (x j) inferInstance ≤ m) :
    StronglyMeasurable[m] (fun ω ↦ ∏ j ∈ S, x j ω (i j) * x j ω (i' j)) := by
  let _ : MeasurableSpace Ω := m
  refine Finset.stronglyMeasurable_fun_prod S fun j hj ↦ ?_
  have hxj : Measurable[m] (x j) := Measurable.of_comap_le (hm j hj)
  exact (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (i j)).measurable.comp hxj).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (i' j)).measurable.comp hxj)).stronglyMeasurable

@[instance_reducible]
private def futureSigma {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (m : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ ({j : Fin d | (j : ℕ) < m}ᶜ : Set (Fin d)),
    MeasurableSpace.comap (x j) inferInstance

private lemma stronglyMeasurable_coord_mul_prod_lt {Ω : Type*}
    {n d : ℕ} (x : Fin d → Ω → EuclideanSpace ℝ (Fin n))
    (i i' : Fin d → Fin n) (m : ℕ) :
    StronglyMeasurable[tensorSigma x m]
      (fun ω ↦ ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m),
        x j ω (i j) * x j ω (i' j)) :=
  stronglyMeasurable_of_comap_prod x i i' _ (tensorSigma x m) fun j hj ↦
    le_iSup₂ (f := fun j _ ↦ MeasurableSpace.comap (x j) inferInstance) j
      (Finset.mem_filter.mp hj).2

private lemma stronglyMeasurable_futureSigma_prod {Ω : Type*}
    {n d : ℕ} (x : Fin d → Ω → EuclideanSpace ℝ (Fin n))
    (i i' : Fin d → Fin n) (m : ℕ) :
    StronglyMeasurable[futureSigma x m]
      (fun ω ↦ ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ (j : ℕ) < m),
        x j ω (i j) * x j ω (i' j)) :=
  stronglyMeasurable_of_comap_prod x i i' _ (futureSigma x m) fun j hj ↦
    le_iSup₂ (f := fun j _ ↦ MeasurableSpace.comap (x j) inferInstance) j
      (Finset.mem_filter.mp hj).2

private lemma condExp_prod_split {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (i i' : Fin d → Fin n) (m : ℕ) :
    μ[fun ω ↦ ∏ j : Fin d, x j ω (i j) * x j ω (i' j) |
        tensorFiltration x hx.measurable_vec m] =ᵐ[μ]
      fun ω ↦ (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m),
          x j ω (i j) * x j ω (i' j)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ (j : ℕ) < m),
          if i j = i' j then (1 : ℝ) else 0) := by
  let S_lt : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < m
  let S_ge : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ ¬ (j : ℕ) < m
  let P_lt : Ω → ℝ := fun ω ↦ ∏ j ∈ S_lt, x j ω (i j) * x j ω (i' j)
  let P_ge : Ω → ℝ := fun ω ↦ ∏ j ∈ S_ge, x j ω (i j) * x j ω (i' j)
  have hsplit : (fun ω ↦ ∏ j : Fin d, x j ω (i j) * x j ω (i' j)) = P_lt * P_ge := by
    ext ω
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d ↦ (j : ℕ) < m)
      fun j ↦ x j ω (i j) * x j ω (i' j)).symm
  have hP_lt_sm : StronglyMeasurable[tensorFiltration x hx.measurable_vec m] P_lt :=
    stronglyMeasurable_coord_mul_prod_lt x i i' m
  have hP_ge_int : Integrable P_ge μ := coord_mul_prod_integrable hα hx i i' S_ge
  have hfull_int : Integrable (P_lt * P_ge) μ := by
    rw [← hsplit]
    exact coord_mul_prod_integrable hα hx i i' Finset.univ
  have hpulled : μ[P_lt * P_ge | tensorFiltration x hx.measurable_vec m] =ᵐ[μ]
      P_lt * μ[P_ge | tensorFiltration x hx.measurable_vec m] :=
    condExp_mul_of_stronglyMeasurable_left hP_lt_sm hfull_int hP_ge_int
  have hm_ge_le : futureSigma x m ≤ mΩ := iSup₂_le fun j _ ↦ (hx.measurable_vec j).comap_le
  have hP_ge_sm : StronglyMeasurable[futureSigma x m] P_ge :=
    stronglyMeasurable_futureSigma_prod x i i' m
  have hindep_σ : Indep (futureSigma x m) (tensorFiltration x hx.measurable_vec m) μ := by
    have hind := indep_biSup_compl (fun j ↦ (hx.measurable_vec j).comap_le)
      hx.indep_vec.iIndep {j : Fin d | (j : ℕ) < m}
    change Indep (tensorFiltration x hx.measurable_vec m) (futureSigma x m) μ at hind
    exact hind.symm
  have hcond_ge : μ[P_ge | tensorFiltration x hx.measurable_vec m] =ᵐ[μ] fun _ ↦ μ[P_ge] :=
    condExp_indep_eq hm_ge_le ((tensorFiltration x hx.measurable_vec).le m) hP_ge_sm hindep_σ
  have hint_val : μ[P_ge] = ∏ j ∈ S_ge, if i j = i' j then (1 : ℝ) else 0 :=
    integral_coord_mul_prod hx i i' S_ge
  rw [hsplit]
  filter_upwards [hpulled, hcond_ge] with ω h1 h2
  change (μ[P_lt * P_ge | tensorFiltration x hx.measurable_vec m]) ω = P_lt ω * _
  rw [h1, Pi.mul_apply, h2, hint_val]

/-- **Lemma 5.2 (part 1, `lem:5.2`, `main.tex:346-352`)**: For `Z = f(X)^2`, `Z` is integrable
and `E[Z | F_{k+1}]` equals almost surely the quadratic form `x_k^T Q_k x_k`. -/
theorem condExp_succ_sq_euclidean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    {A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H}
    {f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ} (hf : IsEuclideanFunctionOf A f)
    (k : Fin d) :
    Integrable (fun ω ↦ f (simpleRandomTensor x ω) ^ 2) μ ∧
      μ[fun ω ↦ f (simpleRandomTensor x ω) ^ 2 |
          tensorFiltration x hx.measurable_vec (k + 1)] =ᵐ[μ]
        fun ω ↦ ProbabilityTheory.quadForm (effectiveMatrix μ A x k ω)
          (fun i ω' ↦ x k ω' i) ω := by
  refine ⟨integrable_sq_simpleRandomTensor hα hx hf, ?_⟩
  let term : (Fin d → Fin n) → Ω → ℝ := fun i ω ↦ ∑ i' : Fin d → Fin n,
    inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
      ∏ j : Fin d, x j ω (i j) * x j ω (i' j)
  have heq : (fun ω ↦ f (simpleRandomTensor x ω) ^ 2) = ∑ i : Fin d → Fin n, term i := by
    ext ω
    simp only [hf.apply, sq_euclidean_simpleRandomTensor_eq_sum, Finset.sum_apply, term]
  rw [heq]
  have hint_inner (i : Fin d → Fin n) : Integrable (term i) μ :=
    integrable_finsetSum Finset.univ fun i' _ ↦
      (coord_mul_prod_integrable hα hx i i' Finset.univ).const_mul _
  have hcond_sum1 :
      μ[∑ i : Fin d → Fin n, term i | tensorFiltration x hx.measurable_vec (k + 1)] =ᵐ[μ]
        fun ω ↦ ∑ i : Fin d → Fin n,
          μ[term i | tensorFiltration x hx.measurable_vec (k + 1)] ω :=
    (condExp_finsetSum (s := Finset.univ) (f := term) (fun i _ ↦ hint_inner i)
      (tensorFiltration x hx.measurable_vec (k + 1))).trans
      (EventuallyEq.of_eq (by ext ω; simp only [Finset.sum_apply]))
  have hcond_term (i : Fin d → Fin n) :
      μ[term i | tensorFiltration x hx.measurable_vec (k + 1)] =ᵐ[μ]
        fun ω ↦ ∑ i' : Fin d → Fin n,
          inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
            (∏ j ∈ leIdx k, x j ω (i j) * x j ω (i' j)) *
            (∏ j ∈ gtIdx k, if i j = i' j then (1 : ℝ) else 0) := by
    let term2 : (Fin d → Fin n) → Ω → ℝ := fun i' ω ↦
      inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
        ∏ j : Fin d, x j ω (i j) * x j ω (i' j)
    have hsum2 : term i = ∑ i' : Fin d → Fin n, term2 i' := by
      ext ω; simp only [term, term2, Finset.sum_apply]
    rw [hsum2]
    have hint2 (i' : Fin d → Fin n) : Integrable (term2 i') μ :=
      (coord_mul_prod_integrable hα hx i i' Finset.univ).const_mul _
    have hcond_sum2 :
        μ[∑ i' : Fin d → Fin n, term2 i' | tensorFiltration x hx.measurable_vec (k + 1)] =ᵐ[μ]
          fun ω ↦ ∑ i' : Fin d → Fin n,
            μ[term2 i' | tensorFiltration x hx.measurable_vec (k + 1)] ω :=
      (condExp_finsetSum (s := Finset.univ) (f := term2) (fun i' _ ↦ hint2 i')
        (tensorFiltration x hx.measurable_vec (k + 1))).trans
        (EventuallyEq.of_eq (by ext ω; simp only [Finset.sum_apply]))
    refine hcond_sum2.trans ?_
    refine ae_eq_finset_sum Finset.univ fun i' _ ↦ ?_
    let c : ℝ := inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1))
    have hsmul : μ[term2 i' | tensorFiltration x hx.measurable_vec (k + 1)] =ᵐ[μ]
        c • μ[fun ω ↦ ∏ j : Fin d, x j ω (i j) * x j ω (i' j) |
          tensorFiltration x hx.measurable_vec (k + 1)] :=
      condExp_smul c _ (tensorFiltration x hx.measurable_vec (k + 1))
    have hsplit := condExp_prod_split hα hx i i' ((k : ℕ) + 1)
    have hS_lt : Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < (k : ℕ) + 1) = leIdx k := by
      ext j; simp only [leIdx, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    have hS_gt : Finset.univ.filter (fun j : Fin d ↦ ¬ (j : ℕ) < (k : ℕ) + 1) = gtIdx k := by
      ext j; simp only [gtIdx, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
    filter_upwards [hsmul, hsplit] with ω h1 h2
    simp only [h1, Pi.smul_apply, smul_eq_mul, h2, hS_lt, hS_gt, c]
    ring
  refine hcond_sum1.trans ?_
  have hsum_ae := ae_eq_finset_sum Finset.univ fun i _ ↦ hcond_term i
  filter_upwards [hsum_ae] with ω hω
  rw [hω, quadForm_effectiveMatrix_eq_sum hα hx A k ω]

/-- Expectation of `quadForm (effectiveMatrix μ A x k ω) (fun i ω'' ↦ x k ω'' i)` over `x_k`
equals `Trace(effectiveMatrix μ A x k ω)`. -/
theorem integral_quadForm_effectiveMatrix_eq_trace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H) (k : Fin d) (ω : Ω) :
    ∫ ω', ProbabilityTheory.quadForm (effectiveMatrix μ A x k ω)
        (fun i ω'' ↦ x k ω'' i) ω' ∂μ =
      (effectiveMatrix μ A x k ω).trace := by
  rw [ProbabilityTheory.integral_quadForm_eq_sum_diag (effectiveMatrix μ A x k ω)
    (hx.indep_coord k) (fun i ↦ coord_integrable hα hx k i)
    (fun i ↦ by simpa [sq] using coord_mul_integrable hα hx k i i)
    (fun i ↦ hx.integral_eq_zero k i)]
  simp only [hx.integral_sq_eq_one, mul_one, Matrix.trace, Matrix.diag]

/-- **Lemma 5.2 (trace form, `lem:5.2`, `main.tex:346-352`)**: `E[Z | F_k]` equals almost surely
`Trace(Q_k)`. -/
theorem condExp_curr_sq_euclidean_eq_trace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    {A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H}
    {f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ} (hf : IsEuclideanFunctionOf A f)
    (k : Fin d) :
    μ[fun ω ↦ f (simpleRandomTensor x ω) ^ 2 |
        tensorFiltration x hx.measurable_vec k] =ᵐ[μ]
      fun ω ↦ (effectiveMatrix μ A x k ω).trace := by
  let term : (Fin d → Fin n) → Ω → ℝ := fun i ω ↦ ∑ i' : Fin d → Fin n,
    inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
      ∏ j : Fin d, x j ω (i j) * x j ω (i' j)
  have heq : (fun ω ↦ f (simpleRandomTensor x ω) ^ 2) = ∑ i : Fin d → Fin n, term i := by
    ext ω
    simp only [hf.apply, sq_euclidean_simpleRandomTensor_eq_sum, Finset.sum_apply, term]
  rw [heq]
  have hint_inner (i : Fin d → Fin n) : Integrable (term i) μ :=
    integrable_finsetSum Finset.univ fun i' _ ↦
      (coord_mul_prod_integrable hα hx i i' Finset.univ).const_mul _
  have hcond_sum1 :
      μ[∑ i : Fin d → Fin n, term i | tensorFiltration x hx.measurable_vec k] =ᵐ[μ]
        fun ω ↦ ∑ i : Fin d → Fin n,
          μ[term i | tensorFiltration x hx.measurable_vec k] ω :=
    (condExp_finsetSum (s := Finset.univ) (f := term) (fun i _ ↦ hint_inner i)
      (tensorFiltration x hx.measurable_vec k)).trans
      (EventuallyEq.of_eq (by ext ω; simp only [Finset.sum_apply]))
  have hcond_term (i : Fin d → Fin n) :
      μ[term i | tensorFiltration x hx.measurable_vec k] =ᵐ[μ]
        fun ω ↦ ∑ i' : Fin d → Fin n,
          inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
            (∏ j ∈ ltIdx k, x j ω (i j) * x j ω (i' j)) *
            (∏ j ∈ geIdx k, if i j = i' j then (1 : ℝ) else 0) := by
    let term2 : (Fin d → Fin n) → Ω → ℝ := fun i' ω ↦
      inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1)) *
        ∏ j : Fin d, x j ω (i j) * x j ω (i' j)
    have hsum2 : term i = ∑ i' : Fin d → Fin n, term2 i' := by
      ext ω; simp only [term, term2, Finset.sum_apply]
    rw [hsum2]
    have hint2 (i' : Fin d → Fin n) : Integrable (term2 i') μ :=
      (coord_mul_prod_integrable hα hx i i' Finset.univ).const_mul _
    have hcond_sum2 :
        μ[∑ i' : Fin d → Fin n, term2 i' | tensorFiltration x hx.measurable_vec k] =ᵐ[μ]
          fun ω ↦ ∑ i' : Fin d → Fin n,
            μ[term2 i' | tensorFiltration x hx.measurable_vec k] ω :=
      (condExp_finsetSum (s := Finset.univ) (f := term2) (fun i' _ ↦ hint2 i')
        (tensorFiltration x hx.measurable_vec k)).trans
        (EventuallyEq.of_eq (by ext ω; simp only [Finset.sum_apply]))
    refine hcond_sum2.trans ?_
    refine ae_eq_finset_sum Finset.univ fun i' _ ↦ ?_
    let c : ℝ := inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i' 1))
    have hsmul : μ[term2 i' | tensorFiltration x hx.measurable_vec k] =ᵐ[μ]
        c • μ[fun ω ↦ ∏ j : Fin d, x j ω (i j) * x j ω (i' j) |
          tensorFiltration x hx.measurable_vec k] :=
      condExp_smul c _ (tensorFiltration x hx.measurable_vec k)
    have hsplit := condExp_prod_split hα hx i i' k
    have hS_lt : Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < (k : ℕ)) = ltIdx k := by
      ext j; simp only [ltIdx, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    have hS_ge : Finset.univ.filter (fun j : Fin d ↦ ¬ (j : ℕ) < (k : ℕ)) = geIdx k := by
      ext j; simp only [geIdx, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    filter_upwards [hsmul, hsplit] with ω h1 h2
    simp only [h1, Pi.smul_apply, smul_eq_mul, h2, hS_lt, hS_ge, c]
    ring
  refine hcond_sum1.trans ?_
  have hsum_ae := ae_eq_finset_sum Finset.univ fun i _ ↦ hcond_term i
  filter_upwards [hsum_ae] with ω hω
  rw [hω, trace_effectiveMatrix_eq_sum hα hx A k ω]

/-- **Lemma 5.2 (part 2, `lem:5.2`, `main.tex:346-352`)**: `E[Z | F_k]` equals almost surely
`∫ ω', quadForm (effectiveMatrix μ A x k ω) (fun i ω'' ↦ x k ω'' i) ω' ∂μ`. -/
theorem condExp_curr_sq_euclidean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    {A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H}
    {f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ} (hf : IsEuclideanFunctionOf A f)
    (k : Fin d) :
    μ[fun ω ↦ f (simpleRandomTensor x ω) ^ 2 |
        tensorFiltration x hx.measurable_vec k] =ᵐ[μ]
      fun ω ↦ ∫ ω', ProbabilityTheory.quadForm (effectiveMatrix μ A x k ω)
        (fun i ω'' ↦ x k ω'' i) ω' ∂μ := by
  filter_upwards [condExp_curr_sq_euclidean_eq_trace hα hx hf k] with ω hω
  rw [hω, integral_quadForm_effectiveMatrix_eq_trace hα hx A k ω]

/-- **Lemma 5.2 (`lem:5.2`, `main.tex:346-352`)**: Quadratic decomposition of the tensor
martingale difference `Δ_k = E[Z | F_{k+1}] - E[Z | F_k]`:
`Δ_k = x_k^T Q_k x_k - E_{x_k}[x_k^T Q_k x_k]`. -/
theorem lem_5_2_quadratic_decomposition {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    {A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H}
    {f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ} (hf : IsEuclideanFunctionOf A f)
    (k : Fin d) :
    tensorMartingaleDiff μ x hx.measurable_vec (fun ω ↦ f (simpleRandomTensor x ω) ^ 2) k =ᵐ[μ]
      fun ω ↦ ProbabilityTheory.quadForm (effectiveMatrix μ A x k ω)
          (fun i ω' ↦ x k ω' i) ω -
        ∫ ω', ProbabilityTheory.quadForm (effectiveMatrix μ A x k ω)
          (fun i ω'' ↦ x k ω'' i) ω' ∂μ := by
  have h1 := (condExp_succ_sq_euclidean hα hx hf k).2
  have h2 := condExp_curr_sq_euclidean hα hx hf k
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [tensorMartingaleDiff_apply, hω1, hω2]

/-- Trace-centered form of Lemma 5.2 (`lem:5.2`):
`Δ_k = x_k^T Q_k x_k - Trace(Q_k)` almost surely. -/
theorem lem_5_2_quadratic_decomposition_sub_trace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    {A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H}
    {f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ} (hf : IsEuclideanFunctionOf A f)
    (k : Fin d) :
    tensorMartingaleDiff μ x hx.measurable_vec (fun ω ↦ f (simpleRandomTensor x ω) ^ 2) k =ᵐ[μ]
      fun ω ↦ ProbabilityTheory.quadForm (effectiveMatrix μ A x k ω)
          (fun i ω' ↦ x k ω' i) ω -
        (effectiveMatrix μ A x k ω).trace := by
  filter_upwards [lem_5_2_quadratic_decomposition hα hx hf k] with ω hω
  rw [hω, integral_quadForm_effectiveMatrix_eq_trace hα hx A k ω]

/-! ### Unconditional Pointwise Quadratic-Form and Operator-Norm Bounds (`prop:5.4` proof) -/

/-- Pointwise quadratic-form bound on $Q_k$ (`prop:5.4` proof, `main.tex:437`):
`u^T Q_k u ≤ ‖A‖^2 * ∏_{j} (if j < k then ‖x_j‖^2 else if j = k then ‖u‖^2 else n)`. -/
theorem quadForm_effectiveMatrix_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H) (k : Fin d) (ω : Ω)
    (u : EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.quadForm (effectiveMatrix μ A x k ω) (fun i _ ↦ u i) ω ≤
      ‖A‖ ^ 2 * ∏ j : Fin d,
        if j < k then ‖x j ω‖ ^ 2 else if j = k then ‖u‖ ^ 2 else (n : ℝ) := by
  rw [quadForm_effectiveMatrix_eq_integral hα hx A k ω u]
  let cPast : ℝ := (∏ j ∈ ltIdx k, ‖x j ω‖ ^ 2) * ‖u‖ ^ 2
  have hpt : ∀ ω' : Ω,
      ‖A (simpleTensorSlice x k u ω ω')‖ ^ 2 ≤
        (‖A‖ ^ 2 * cPast) * ∏ j ∈ gtIdx k, ‖x j ω'‖ ^ 2 := by
    intro ω'
    have hnorm : ‖A (simpleTensorSlice x k u ω ω')‖ ^ 2 ≤
        ‖A‖ ^ 2 * ‖simpleTensorSlice x k u ω ω'‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
    refine hnorm.trans_eq ?_
    rw [norm_sq_simpleTensorSlice]
    let g : Fin d → ℝ := fun j ↦
      if j < k then ‖x j ω‖ ^ 2 else if j = k then ‖u‖ ^ 2 else ‖x j ω'‖ ^ 2
    change ‖A‖ ^ 2 * ∏ j : Fin d, g j = (‖A‖ ^ 2 * cPast) * ∏ j ∈ gtIdx k, ‖x j ω'‖ ^ 2
    rw [prod_eq_prod_ltIdx_mul_prod_geIdx k g, prod_geIdx_eq k g]
    have hlt_prod : ∏ j ∈ ltIdx k, g j = ∏ j ∈ ltIdx k, ‖x j ω‖ ^ 2 := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have h : j < k := (Finset.mem_filter.mp hj).2
      dsimp only [g]; simp only [h, ↓reduceIte]
    have hk_val : g k = ‖u‖ ^ 2 := by
      dsimp only [g]; simp only [lt_irrefl, ↓reduceIte]
    have hgt_prod : ∏ j ∈ gtIdx k, g j = ∏ j ∈ gtIdx k, ‖x j ω'‖ ^ 2 := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have h : k < j := (Finset.mem_filter.mp hj).2
      have h1 : ¬ j < k := not_lt.mpr h.le
      have h2 : j ≠ k := ne_of_gt h
      dsimp only [g]; simp only [h1, ↓reduceIte, h2]
    rw [hlt_prod, hk_val, hgt_prod]
    simp only [cPast]
    ring
  have hint_lhs : Integrable (fun ω' ↦ ‖A (simpleTensorSlice x k u ω ω')‖ ^ 2) μ := by
    have heq : (fun ω' ↦ ‖A (simpleTensorSlice x k u ω ω')‖ ^ 2) =
        fun ω' ↦ ∑ a : Fin n, ∑ b : Fin n, u a * u b *
          inner ℝ (A (simpleTensorWith x k a ω ω')) (A (simpleTensorWith x k b ω ω')) := by
      ext ω'
      have hlin : A (simpleTensorSlice x k u ω ω') =
          ∑ a : Fin n, u a • A (simpleTensorWith x k a ω ω') := by
        rw [simpleTensorSlice_eq_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul]
      rw [← real_inner_self_eq_norm_sq, hlin, sum_inner]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [heq]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        (integrable_inner_simpleTensorWith hα hx A k ω a b).const_mul _
  have hint_rhs : Integrable (fun ω' ↦ (‖A‖ ^ 2 * cPast) * ∏ j ∈ gtIdx k, ‖x j ω'‖ ^ 2) μ :=
    (integrable_prod_norm_sq_vec hα hx (gtIdx k)).const_mul _
  have hle : ∫ ω', ‖A (simpleTensorSlice x k u ω ω')‖ ^ 2 ∂μ ≤
      ∫ ω', (‖A‖ ^ 2 * cPast) * ∏ j ∈ gtIdx k, ‖x j ω'‖ ^ 2 ∂μ :=
    integral_mono hint_lhs hint_rhs hpt
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_prod_norm_sq_vec hα hx (gtIdx k)]
  let h : Fin d → ℝ := fun j ↦
    if j < k then ‖x j ω‖ ^ 2 else if j = k then ‖u‖ ^ 2 else (n : ℝ)
  change (‖A‖ ^ 2 * cPast) * (n : ℝ) ^ (gtIdx k).card = ‖A‖ ^ 2 * ∏ j : Fin d, h j
  rw [prod_eq_prod_ltIdx_mul_prod_geIdx k h, prod_geIdx_eq k h]
  have hlt_h : ∏ j ∈ ltIdx k, h j = ∏ j ∈ ltIdx k, ‖x j ω‖ ^ 2 := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjm : j < k := (Finset.mem_filter.mp hj).2
    dsimp only [h]; simp only [hjm, ↓reduceIte]
  have hk_h : h k = ‖u‖ ^ 2 := by
    dsimp only [h]; simp only [lt_irrefl, ↓reduceIte]
  have hgt_h : ∏ j ∈ gtIdx k, h j = (n : ℝ) ^ (gtIdx k).card := by
    calc ∏ j ∈ gtIdx k, h j = ∏ _j ∈ gtIdx k, (n : ℝ) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjk : k < j := (Finset.mem_filter.mp hj).2
          have h1 : ¬ j < k := not_lt.mpr hjk.le
          have h2 : j ≠ k := ne_of_gt hjk
          dsimp only [h]; simp only [h1, ↓reduceIte, h2]
      _ = (n : ℝ) ^ (gtIdx k).card := by simp
  rw [hlt_h, hk_h, hgt_h]
  simp only [cPast]
  ring

/-- Factored pointwise quadratic-form bound on $Q_k$ (`main.tex:437`):
`u^T Q_k u ≤ ‖A‖^2 * (∏_{j < k} ‖x_j‖^2) * n^{d - 1 - k} * ‖u‖^2`. -/
theorem quadFormVec_effectiveMatrix_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H) (k : Fin d) (ω : Ω)
    (u : EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.QuadraticConc.quadFormVec (effectiveMatrix μ A x k ω) u ≤
      ‖A‖ ^ 2 * (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j < k), ‖x j ω‖ ^ 2) *
        (n : ℝ) ^ (d - 1 - (k : ℕ)) * ‖u‖ ^ 2 := by
  have hq := quadForm_effectiveMatrix_le hα hx A k ω u
  rw [← ProbabilityTheory.QuadraticConc.quadFormVec_eq_quadForm
    (effectiveMatrix μ A x k ω) (fun _ ↦ u) ω] at hq
  refine hq.trans_eq ?_
  let g : Fin d → ℝ := fun j ↦
    if j < k then ‖x j ω‖ ^ 2 else if j = k then ‖u‖ ^ 2 else (n : ℝ)
  change ‖A‖ ^ 2 * ∏ j : Fin d, g j = _
  rw [prod_eq_prod_ltIdx_mul_prod_geIdx k g, prod_geIdx_eq k g]
  have hlt : ∏ j ∈ ltIdx k, g j =
      ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j < k), ‖x j ω‖ ^ 2 := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjm : j < k := (Finset.mem_filter.mp hj).2
    dsimp only [g]; simp only [hjm, ↓reduceIte]
  have hk : g k = ‖u‖ ^ 2 := by dsimp only [g]; simp only [lt_irrefl, ↓reduceIte]
  have hgt : ∏ j ∈ gtIdx k, g j = (n : ℝ) ^ (d - 1 - (k : ℕ)) := by
    calc ∏ j ∈ gtIdx k, g j = ∏ _j ∈ gtIdx k, (n : ℝ) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjk : k < j := (Finset.mem_filter.mp hj).2
          have h1 : ¬ j < k := not_lt.mpr hjk.le
          have h2 : j ≠ k := ne_of_gt hjk
          dsimp only [g]; simp only [h1, ↓reduceIte, h2]
      _ = (n : ℝ) ^ (gtIdx k).card := by simp
      _ = (n : ℝ) ^ (d - 1 - (k : ℕ)) := by rw [card_gtIdx]
  rw [hlt, hk, hgt]
  ring

/-- Operator-norm bound for a real symmetric positive-semidefinite matrix from its quadratic-form
bound `u^T M u ≤ C * ‖u‖^2`. -/
theorem opNorm_le_of_isSymm_of_quadFormVec_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : M.IsSymm) (hPSD : M.PosSemidef) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u : EuclideanSpace ℝ (Fin n),
      ProbabilityTheory.QuadraticConc.quadFormVec M u ≤ C * ‖u‖ ^ 2) :
    ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  set v : EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M u
  have hv_def : WithLp.ofLp v = Matrix.mulVec M (WithLp.ofLp u) := rfl
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
  · rw [← hv0]; exact mul_nonneg hC (norm_nonneg u)
  have huv : dotProduct (WithLp.ofLp u) (Matrix.mulVec M (WithLp.ofLp v)) = ‖v‖ ^ 2 := by
    calc dotProduct (WithLp.ofLp u) (Matrix.mulVec M (WithLp.ofLp v))
        = dotProduct (Matrix.vecMul (WithLp.ofLp u) M) (WithLp.ofLp v) :=
          Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (Matrix.mulVec Mᵀ (WithLp.ofLp u)) (WithLp.ofLp v) :=
          congrArg (· ⬝ᵥ WithLp.ofLp v) (Matrix.mulVec_transpose M (WithLp.ofLp u)).symm
      _ = dotProduct (Matrix.mulVec M (WithLp.ofLp u)) (WithLp.ofLp v) := by rw [hSymm.eq]
      _ = dotProduct (WithLp.ofLp v) (Matrix.mulVec M (WithLp.ofLp u)) := dotProduct_comm _ _
      _ = inner ℝ v v := by rw [← hv_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have hpoly (t : ℝ) : 0 ≤ t ^ 2 * ProbabilityTheory.QuadraticConc.quadFormVec M u +
      2 * t * ‖v‖ ^ 2 + ProbabilityTheory.QuadraticConc.quadFormVec M v := by
    have hnonneg := hPSD.dotProduct_mulVec_nonneg (WithLp.ofLp (t • u + v))
    simp only [star_trivial, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul] at hnonneg
    have hvu : dotProduct (WithLp.ofLp v) (Matrix.mulVec M (WithLp.ofLp u)) = ‖v‖ ^ 2 := by
      rw [← hv_def, ← real_inner_self_eq_norm_sq v, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
    rw [← ProbabilityTheory.QuadraticConc.quadFormVec_def,
      ← ProbabilityTheory.QuadraticConc.quadFormVec_def, huv, hvu] at hnonneg
    linarith
  set p : ℝ := ProbabilityTheory.QuadraticConc.quadFormVec M u
  set q : ℝ := ‖v‖ ^ 2
  set r : ℝ := ProbabilityTheory.QuadraticConc.quadFormVec M v
  have hp_nonneg : 0 ≤ p := by
    dsimp only [p]
    rw [ProbabilityTheory.QuadraticConc.quadFormVec_def]
    simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg (WithLp.ofLp u)
  have hr_nonneg : 0 ≤ r := by
    dsimp only [r]
    rw [ProbabilityTheory.QuadraticConc.quadFormVec_def]
    simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg (WithLp.ofLp v)
  have hcs : q ^ 2 ≤ p * r := by
    rcases eq_or_lt_of_le hp_nonneg with hp0 | hppos
    · have hlin := hpoly (-(r + 1) / (2 * q))
      have hqpos : 0 < q := sq_pos_of_pos hvpos
      rw [← hp0, mul_zero, zero_add] at hlin
      have hneg : 2 * (-(r + 1) / (2 * q)) * q + r = -1 := by
        field_simp
        ring
      linarith
    · have hmin := hpoly (-q / p)
      have hsimp : (-q / p) ^ 2 * p + 2 * (-q / p) * q + r = (p * r - q ^ 2) / p := by
        field_simp
        ring
      rw [hsimp, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hq4 : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤ (C * ‖u‖ ^ 2) * (C * ‖v‖ ^ 2) := by
    calc ‖v‖ ^ 2 * ‖v‖ ^ 2 = q ^ 2 := by simp [q, sq]
      _ ≤ p * r := hcs
      _ ≤ (C * ‖u‖ ^ 2) * (C * ‖v‖ ^ 2) :=
        mul_le_mul (hbound u) (hbound v) hr_nonneg (mul_nonneg hC (sq_nonneg _))
  have hq2 : ‖v‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
    have hqpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hvpos
    have hle' : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤ (C ^ 2 * ‖u‖ ^ 2) * ‖v‖ ^ 2 := by
      linarith [hq4]
    exact le_of_mul_le_mul_right hle' hqpos
  rw [← mul_pow] at hq2
  exact le_of_sq_le_sq hq2 (mul_nonneg hC (norm_nonneg u))

/-- Unconditional pointwise operator-norm bound on `effectiveMatrix` (`prop:5.4`,
`main.tex:441`): `‖Q_k(ω)‖_{op} ≤ ‖A‖^2 * (∏_{j < k} ‖x_j(ω)‖^2) * n^{d - 1 - k}`. -/
theorem opNorm_effectiveMatrix_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} {α K : ℝ} (hα : 0 < α)
    {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsSimpleRandomTensor μ n d α K x)
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H) (k : Fin d) (ω : Ω) :
    ‖effectiveMatrix μ A x k ω‖ ≤
      ‖A‖ ^ 2 * (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j < k), ‖x j ω‖ ^ 2) *
        (n : ℝ) ^ (d - 1 - (k : ℕ)) :=
  opNorm_le_of_isSymm_of_quadFormVec_le
    (effectiveMatrix_isSymm μ A x k ω)
    (effectiveMatrix_posSemidef hα hx A k ω)
    (by positivity)
    (quadFormVec_effectiveMatrix_le hα hx A k ω)

end Papers.arxiv_2509_03439
