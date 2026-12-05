module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santos Gutierrez, Niccolo Zagli,
   Giulia Carigi, "Markov matrix perturbations to optimize dynamical and entropy functionals",
   arXiv:2507.14040, https://arxiv.org/abs/2507.14040. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
public import PaperLib.Analysis.Matrix.RealExponential
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
/-!
# Ulam Discretization, Matrix-Logarithm Generator, and Drift Reconstruction

Formalization of Section 4 (`\label{sec:ulam}`, lines 741–835), Remark 5
(`\label{eq:drift_recons}`, lines 799–805), and Appendix C
(`\label{app:additive_reversibilization_check}`, lines 1247–1258) of
`revised_arxiv.tex` (`arXiv:2507.14040v2`), proved under standard
Lean axioms (continuous-time PDE/ODE models from Sections 4, 5.2–5.3, and 5.5 are formalized in
`ContinuousFlowModels.lean`, and Appendix A's perturbative Neumann inverse and matrix-logarithm
difference expansion `\label{app:finite_difference}` is formalized in
`PerturbativeLogExpansion.lean`):

1. Row- and column-normalized Ulam transfer matrices (`ulamMatrix`, `ulamColMatrix`),
   stochasticity, invariant cell measures, similarity, adjoint duality, and `Fin 2` witness
   (`finTwoUlamWitness`).
2. Empirical lag-`m` trajectory transition matrix (`empiricalTransMatrix`) and `Fin 2` witness.
3. Continuous-time matrix-logarithm generator (`generatorLog`), exponential recovery, zero column
   sums, steady-state annihilation, and `O(‖1 - M‖²)` finite-difference remainder.
4. Drift reconstruction operator (`reconstructDrift`), linearity, forward-difference recovery, and
   Appendix C `u⁻¹`-adjoint and `ProbabilityTheory.l2Inner` skew-reversibilization identities
   (`uAdjoint`, `skewRevPert`, `uAdjoint_l2Inner`, `antisymPart_l2Inner_skew`,
   `additiveRev_l2Inner_selfAdjoint`, `finTwoGeneratorAndAppendixAWitness`).

## Main declarations

* `ulamMatrix`, `ulamColMatrix`, `ulamMatrix_mem_rowStochastic`, `ulamColMatrix_mem_colStochastic`,
  `ulamColMatrix_mulVec_measure`, `ulamColMatrix_eq_diag_mul_ulamMatrix`,
  `ulamMatrix_transpose_eq_ulamColMatrix_of_adjoint`, `finTwoUlamWitness`
* `lagStart`, `lagEnd`, `empiricalHitCount`, `empiricalPairCount`, `empiricalTransMatrix`,
  `empiricalTransMatrix_mem_colStochastic`, `finTwoEmpiricalWitness`
* `generatorLog`, `generatorLog_eq_tsum_real`, `exp_smul_generatorLog_of_operator`,
  `exp_smul_generatorLog_of_l1OpNorm`, `exp_smul_generatorLog_of_diag_gt_half`,
  `one_vecMul_generatorLog_eq_zero`, `generatorLog_mulVec_eq_zero`,
  `generatorLog_sub_finiteDiff_norm_le`
* `reconstructDrift`, `reconstructDrift_forwardDiff_eq_of_mean_disp`, `uAdjoint`, `additiveRev`,
  `antisymPart`, `skewRevPert`, `additiveRev_isReversible`, `additiveRev_mem_colStochastic`,
  `uAdjoint_l2Inner`, `antisymPart_l2Inner_skew`, `additiveRev_l2Inner_selfAdjoint`,
  `uAdjoint_generatorLog`, `reconstructDrift_skewRevPert`,
  `reconstructDrift_skewRevPert_sym_add_skew`, `finTwoGeneratorAndAppendixAWitness`

## Source correspondence

Corresponds to `arXiv:2507.14040v2` (`revised_arxiv.tex`):
* Section 4 (`\label{sec:ulam}`, lines 741–835, `\eqref{eq:fpe 2}`,
  `\eqref{projected transfer operator}`, `\eqref{eq:transition_matrix_1D}`): Ulam discretization
  and empirical transition matrices.
* Section 4.1 & Remark 5 (`\label{subsec:drift_reconstr}`,
  lines 769–805): generator logarithm and finite-difference drift reconstruction (see also
  `PerturbativeLogExpansion.lean` for Appendix A `\label{app:finite_difference}`, lines
  1183–1210).
* Appendix C (`\label{app:additive_reversibilization_check}`, lines 1247–1258): skew-reversibilized
  drift reconstruction and `u⁻¹`-weighted inner product identities.
-/
public section
namespace Papers.arxiv_2507_14040
open Filter Function MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology
section UlamDiscretization
variable {E ι : Type*}
/-- Ulam row-normalized transfer matrix on measurable cells `B` with respect to measure `ρ₀`. -/
@[expose] noncomputable def ulamMatrix [MeasurableSpace E] (P : (E → ℝ) → (E → ℝ))
    (ρ₀ : Measure E) (B : ι → Set E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (ρ₀ (B i)).toReal⁻¹ * ∫ x in B i, P (Set.indicator (B j) 1) x ∂ρ₀
@[simp, grind =] theorem ulamMatrix_apply [MeasurableSpace E] (P : (E → ℝ) → (E → ℝ))
    (ρ₀ : Measure E) (B : ι → Set E) (i j : ι) : ulamMatrix P ρ₀ B i j =
      (ρ₀ (B i)).toReal⁻¹ * ∫ x in B i, P (Set.indicator (B j) 1) x ∂ρ₀ := rfl
/-- Column-normalized Ulam matrix weighted by target cell measure `ρ₀ (B j)`. -/
@[expose] noncomputable def ulamColMatrix [MeasurableSpace E] (P : (E → ℝ) → (E → ℝ))
    (ρ₀ : Measure E) (B : ι → Set E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (ρ₀ (B j)).toReal⁻¹ * ∫ x in B i, P (Set.indicator (B j) 1) x ∂ρ₀
@[simp, grind =] theorem ulamColMatrix_apply [MeasurableSpace E] (P : (E → ℝ) → (E → ℝ))
    (ρ₀ : Measure E) (B : ι → Set E) (i j : ι) : ulamColMatrix P ρ₀ B i j =
      (ρ₀ (B j)).toReal⁻¹ * ∫ x in B i, P (Set.indicator (B j) 1) x ∂ρ₀ := rfl
private lemma indicator_iUnion_eq_sum [Fintype ι] {B : ι → Set E}
    (hB : Pairwise (Disjoint on B)) :
    Set.indicator (⋃ j : ι, B j) (1 : E → ℝ) = ∑ j : ι, Set.indicator (B j) (1 : E → ℝ) := by
  ext x; by_cases hx : x ∈ ⋃ j : ι, B j
  · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hx; rw [Set.indicator_of_mem hx, Pi.one_apply,
      Finset.sum_apply, Finset.sum_eq_single j₀ (fun j _ hj => Set.indicator_of_notMem
        (Set.disjoint_left.mp (hB hj).symm hj₀) _) (fun h => absurd (Finset.mem_univ j₀) h),
      Set.indicator_of_mem hj₀, Pi.one_apply]
  · rw [Set.indicator_of_notMem hx, Finset.sum_apply, Finset.sum_eq_zero]
    exact fun j _ => Set.indicator_of_notMem (fun h => hx (Set.mem_iUnion.mpr ⟨j, h⟩)) _
private lemma additive_sum {P : (E → ℝ) → (E → ℝ)} (hP0 : P 0 = 0)
    (hPa : ∀ f g, P (f + g) = P f + P g) {s : Finset ι} (f : ι → E → ℝ) :
    P (∑ j ∈ s, f j) = ∑ j ∈ s, P (f j) := by classical
  induction s using Finset.induction_on with
  | empty => simp [hP0]
  | insert a s ha ih => rw [Finset.sum_insert ha, hPa, ih, Finset.sum_insert ha]
private lemma setIntegral_sum_indicator [Fintype ι] [MeasurableSpace E] {P : (E → ℝ) → (E → ℝ)}
    {ρ₀ : Measure E} {B : ι → Set E} {i : ι} (hBm : MeasurableSet (B i))
    (hBd : Pairwise (Disjoint on B)) (hP0 : P 0 = 0) (hPa : ∀ f g, P (f + g) = P f + P g)
    (hP1 : ∀ x ∈ B i, P (Set.indicator (⋃ j : ι, B j) 1) x = 1)
    (hInt : ∀ j : ι, IntegrableOn (P (Set.indicator (B j) 1)) (B i) ρ₀) :
    ∑ j : ι, ∫ x in B i, P (Set.indicator (B j) 1) x ∂ρ₀ = (ρ₀ (B i)).toReal := by
  have hsum : (fun x => ∑ j : ι, P (Set.indicator (B j) 1) x) =
      P (Set.indicator (⋃ j : ι, B j) 1) := by
    ext x; rw [indicator_iUnion_eq_sum hBd, additive_sum hP0 hPa]; simp [Finset.sum_apply]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ => hInt j, hsum,
    MeasureTheory.setIntegral_congr_fun hBm hP1, MeasureTheory.setIntegral_const, smul_eq_mul,
    mul_one, Measure.real_def]
/-- Entrywise nonnegativity of `ulamMatrix` under positivity on `B i`. -/
theorem ulamMatrix_nonneg [MeasurableSpace E] {P : (E → ℝ) → (E → ℝ)} {ρ₀ : Measure E}
    {B : ι → Set E} {i j : ι} (hB : MeasurableSet (B i))
    (hpos : ∀ x ∈ B i, 0 ≤ P (Set.indicator (B j) 1) x) : 0 ≤ ulamMatrix P ρ₀ B i j :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (MeasureTheory.setIntegral_nonneg hB hpos)
/-- Entrywise nonnegativity of `ulamColMatrix` under positivity on `B i`. -/
theorem ulamColMatrix_nonneg [MeasurableSpace E] {P : (E → ℝ) → (E → ℝ)} {ρ₀ : Measure E}
    {B : ι → Set E} {i j : ι} (hB : MeasurableSet (B i))
    (hpos : ∀ x ∈ B i, 0 ≤ P (Set.indicator (B j) 1) x) : 0 ≤ ulamColMatrix P ρ₀ B i j :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (MeasureTheory.setIntegral_nonneg hB hpos)
/-- Row-stochasticity of `ulamMatrix`, measure invariance, and column-stochasticity. -/
theorem ulamMatrix_mem_rowStochastic [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
    {P : (E → ℝ) → (E → ℝ)} {ρ₀ : Measure E} {B : ι → Set E} (hBm : ∀ i : ι, MeasurableSet (B i))
    (hBd : Pairwise (Disjoint on B)) (hBp : ∀ i : ι, ρ₀ (B i) ≠ 0) (hBf : ∀ i : ι, ρ₀ (B i) ≠ ⊤)
    (hP0 : P 0 = 0) (hPa : ∀ f g, P (f + g) = P f + P g)
    (hPp : ∀ i j : ι, ∀ x ∈ B i, 0 ≤ P (Set.indicator (B j) 1) x)
    (hP1 : ∀ i : ι, ∀ x ∈ B i, P (Set.indicator (⋃ j : ι, B j) 1) x = 1)
    (hInt : ∀ i j : ι, IntegrableOn (P (Set.indicator (B j) 1)) (B i) ρ₀) :
    ulamMatrix P ρ₀ B ∈ Matrix.rowStochastic ℝ ι := by
  refine Matrix.mem_rowStochastic.mpr ⟨fun i j => ulamMatrix_nonneg (hBm i) (hPp i j), ?_⟩
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, ulamMatrix_apply,
    ← Finset.mul_sum]; rw [setIntegral_sum_indicator (hBm i) hBd hP0 hPa (hP1 i) (hInt i),
    inv_mul_cancel₀ (ENNReal.toReal_pos (hBp i) (hBf i)).ne']
private lemma setIntegral_iUnion_one [MeasurableSpace E] {ρ₀ : Measure E} {B : ι → Set E} {j : ι}
    (hBm : MeasurableSet (B j)) :
    ∫ x in ⋃ i : ι, B i, Set.indicator (B j) (1 : E → ℝ) x ∂ρ₀ = (ρ₀ (B j)).toReal := by
  rw [MeasureTheory.setIntegral_indicator hBm, Set.inter_eq_right.mpr (Set.subset_iUnion B j),
    show (∫ x in B j, (1 : E → ℝ) x ∂ρ₀) = ∫ _ in B j, (1 : ℝ) ∂ρ₀ from rfl,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
/-- Preservation of cell measures `(ρ₀ (B i)).toReal` by left action on `ulamMatrix`. -/
theorem sum_measure_mul_ulamMatrix [Fintype ι] [MeasurableSpace E] {P : (E → ℝ) → (E → ℝ)}
    {ρ₀ : Measure E} {B : ι → Set E} {j : ι} (hBm : ∀ i : ι, MeasurableSet (B i))
    (hBd : Pairwise (Disjoint on B)) (hBp : ∀ i : ι, ρ₀ (B i) ≠ 0) (hBf : ∀ i : ι, ρ₀ (B i) ≠ ⊤)
    (hInt : ∀ i : ι, IntegrableOn (P (Set.indicator (B j) 1)) (B i) ρ₀)
    (hP_pres : ∫ x in ⋃ i : ι, B i, P (Set.indicator (B j) 1) x ∂ρ₀ =
      ∫ x in ⋃ i : ι, B i, Set.indicator (B j) (1 : E → ℝ) x ∂ρ₀) :
    ∑ i : ι, (ρ₀ (B i)).toReal * ulamMatrix P ρ₀ B i j = (ρ₀ (B j)).toReal := by
  simp_rw [ulamMatrix_apply, ← mul_assoc, fun i => mul_inv_cancel₀
    (ENNReal.toReal_pos (hBp i) (hBf i)).ne', one_mul]
  rw [← MeasureTheory.integral_iUnion_fintype hBm hBd hInt, hP_pres,
    setIntegral_iUnion_one (hBm j)]
/-- `ulamColMatrix` is column-stochastic under additivity, positivity, and measure preservation.
-/
theorem ulamColMatrix_mem_colStochastic [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
    {P : (E → ℝ) → (E → ℝ)} {ρ₀ : Measure E} {B : ι → Set E} (hBm : ∀ i : ι, MeasurableSet (B i))
    (hBd : Pairwise (Disjoint on B)) (hBp : ∀ i : ι, ρ₀ (B i) ≠ 0) (hBf : ∀ i : ι, ρ₀ (B i) ≠ ⊤)
    (hPp : ∀ i j : ι, ∀ x ∈ B i, 0 ≤ P (Set.indicator (B j) 1) x)
    (hInt : ∀ i j : ι, IntegrableOn (P (Set.indicator (B j) 1)) (B i) ρ₀)
    (hP_pres : ∀ j : ι, ∫ x in ⋃ i : ι, B i, P (Set.indicator (B j) 1) x ∂ρ₀ =
      ∫ x in ⋃ i : ι, B i, Set.indicator (B j) (1 : E → ℝ) x ∂ρ₀) :
    ulamColMatrix P ρ₀ B ∈ Matrix.colStochastic ℝ ι := by
  refine Matrix.mem_colStochastic_iff_sum.mpr ⟨fun i j => ulamColMatrix_nonneg (hBm i) (hPp i j),
    fun j => ?_⟩; simp_rw [ulamColMatrix_apply, ← Finset.mul_sum]
  rw [← MeasureTheory.integral_iUnion_fintype hBm hBd (fun i => hInt i j), hP_pres j,
    setIntegral_iUnion_one (hBm j), inv_mul_cancel₀ (ENNReal.toReal_pos (hBp j) (hBf j)).ne']
/-- Stationarity of `u i = (ρ₀ (B i)).toReal`, similarity bridge, and adjoint duality. -/
theorem ulamColMatrix_mulVec_measure [Fintype ι] [MeasurableSpace E] {P : (E → ℝ) → (E → ℝ)}
    {ρ₀ : Measure E} {B : ι → Set E} (hBm : ∀ i : ι, MeasurableSet (B i))
    (hBd : Pairwise (Disjoint on B)) (hBp : ∀ i : ι, ρ₀ (B i) ≠ 0) (hBf : ∀ i : ι, ρ₀ (B i) ≠ ⊤)
    (hP0 : P 0 = 0) (hPa : ∀ f g, P (f + g) = P f + P g)
    (hP1 : ∀ i : ι, ∀ x ∈ B i, P (Set.indicator (⋃ j : ι, B j) 1) x = 1)
    (hInt : ∀ i j : ι, IntegrableOn (P (Set.indicator (B j) 1)) (B i) ρ₀) :
    ulamColMatrix P ρ₀ B *ᵥ (fun i => (ρ₀ (B i)).toReal) = fun i => (ρ₀ (B i)).toReal := by
  ext i; simp only [Matrix.mulVec, dotProduct, ulamColMatrix_apply]
  simp_rw [fun j => show (ρ₀ (B j)).toReal⁻¹ * (∫ x in B i, P (Set.indicator (B j) 1) x ∂ρ₀) *
    (ρ₀ (B j)).toReal = ∫ x in B i, P (Set.indicator (B j) 1) x ∂ρ₀ by rw [mul_assoc, mul_comm
    (∫ x in B i, _ ∂ρ₀), ← mul_assoc, inv_mul_cancel₀ (ENNReal.toReal_pos (hBp j) (hBf j)).ne',
    one_mul]]; exact setIntegral_sum_indicator (hBm i) hBd hP0 hPa (hP1 i) (hInt i)
private lemma inv_diagonal_of_ne [Fintype ι] [DecidableEq ι] {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0) :
    (Matrix.diagonal u)⁻¹ = Matrix.diagonal (fun i => (u i)⁻¹) := Matrix.inv_eq_right_inv (by
  rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hu i)]
  · simp [hij])
/-- Similarity identity `ulamColMatrix = diag(u) * ulamMatrix * (diag u)⁻¹` for
`u i = (ρ₀ (B i)).toReal`. -/
theorem ulamColMatrix_eq_diag_mul_ulamMatrix [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
    (P : (E → ℝ) → (E → ℝ)) {ρ₀ : Measure E} {B : ι → Set E}
    (hBp : ∀ i : ι, ρ₀ (B i) ≠ 0) (hBf : ∀ i : ι, ρ₀ (B i) ≠ ⊤) :
    let u : ι → ℝ := fun i => (ρ₀ (B i)).toReal
    ulamColMatrix P ρ₀ B = Matrix.diagonal u * ulamMatrix P ρ₀ B * (Matrix.diagonal u)⁻¹ := by
  intro u; have hu : ∀ i : ι, u i ≠ 0 := fun i => (ENNReal.toReal_pos (hBp i) (hBf i)).ne'
  rw [inv_diagonal_of_ne hu]; ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal,
    ulamColMatrix_apply, ulamMatrix_apply]
  change (u j)⁻¹ * _ = u i * ((u i)⁻¹ * _) * (u j)⁻¹; field_simp [hu i, hu j]
/-- Adjoint operator duality `(ulamMatrix P ρ₀ B)ᵀ = ulamColMatrix P_adj ρ₀ B`. -/
theorem ulamMatrix_transpose_eq_ulamColMatrix_of_adjoint [MeasurableSpace E]
    (P P_adj : (E → ℝ) → (E → ℝ)) (ρ₀ : Measure E) (B : ι → Set E)
    (hBm : ∀ i : ι, MeasurableSet (B i)) (hadj : ∀ i j : ι,
      ∫ x in ⋃ k : ι, B k, Set.indicator (B j) (1 : E → ℝ) x * P (Set.indicator (B i) 1) x ∂ρ₀ =
        ∫ x in ⋃ k : ι, B k, P_adj (Set.indicator (B j) 1) x * Set.indicator (B i) 1 x ∂ρ₀) :
    (ulamMatrix P ρ₀ B)ᵀ = ulamColMatrix P_adj ρ₀ B := by
  ext i j; rw [Matrix.transpose_apply, ulamMatrix_apply, ulamColMatrix_apply]; congr 1
  have hsub (S : Set E) (hS : MeasurableSet S) (f : E → ℝ) (hss : S ⊆ ⋃ k : ι, B k) :
      ∫ x in S, f x ∂ρ₀ = ∫ x in ⋃ k : ι, B k, Set.indicator S (1 : E → ℝ) x * f x ∂ρ₀ := by
    have hm : Set.indicator S f = fun x => Set.indicator S (1 : E → ℝ) x * f x := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    conv_lhs => rw [← Set.inter_eq_right.mpr hss, ← MeasureTheory.setIntegral_indicator hS, hm]
  rw [hsub (B j) (hBm j) _ (Set.subset_iUnion B j), hadj i j]
  simp_rw [mul_comm (P_adj _ _) _]; exact (hsub (B i) (hBm i) _ (Set.subset_iUnion B i)).symm
/-- Lag-`m` trajectory start index. -/
@[expose] def lagStart {K m : ℕ} (k : Fin (K - m)) : Fin K := Fin.castLE (Nat.sub_le K m) k
/-- Lag-`m` trajectory end index. -/
@[expose] def lagEnd {K m : ℕ} (k : Fin (K - m)) : Fin K := ⟨k.1 + m, by have := k.isLt; omega⟩
/-- Empirical count of trajectory hits in cell `B j`. -/
@[expose] noncomputable def empiricalHitCount (B : ι → Set E) {K : ℕ} (x : Fin K → E) (m : ℕ)
    (j : ι) : ℝ := ∑ k : Fin (K - m), Set.indicator (B j) (1 : E → ℝ) (x (lagStart k))
@[simp, grind =] theorem empiricalHitCount_apply (B : ι → Set E) {K : ℕ} (x : Fin K → E)
    (m : ℕ) (j : ι) : empiricalHitCount B x m j =
      ∑ k : Fin (K - m), Set.indicator (B j) (1 : E → ℝ) (x (lagStart k)) := rfl
/-- Empirical lag-`m` transition pair count from `B j` to `B i`. -/
@[expose] noncomputable def empiricalPairCount (B : ι → Set E) {K : ℕ} (x : Fin K → E) (m : ℕ)
    (i j : ι) : ℝ := ∑ k : Fin (K - m),
  Set.indicator (B j) (1 : E → ℝ) (x (lagStart k)) * Set.indicator (B i) 1 (x (lagEnd k))
@[simp, grind =] theorem empiricalPairCount_apply (B : ι → Set E) {K : ℕ} (x : Fin K → E)
    (m : ℕ) (i j : ι) : empiricalPairCount B x m i j = ∑ k : Fin (K - m),
      Set.indicator (B j) (1 : E → ℝ) (x (lagStart k)) *
        Set.indicator (B i) (1 : E → ℝ) (x (lagEnd k)) := rfl
/-- Empirical lag-`m` column-stochastic transition matrix along trajectory `x`. -/
@[expose] noncomputable def empiricalTransMatrix (B : ι → Set E) {K : ℕ} (x : Fin K → E)
    (m : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => empiricalPairCount B x m i j / empiricalHitCount B x m j
@[simp, grind =] theorem empiricalTransMatrix_apply (B : ι → Set E) {K : ℕ} (x : Fin K → E)
    (m : ℕ) (i j : ι) : empiricalTransMatrix B x m i j =
      empiricalPairCount B x m i j / empiricalHitCount B x m j := rfl
/-- `empiricalHitCount` equals the cardinality of trajectory steps starting in cell `B j`. -/
theorem empiricalHitCount_eq_card (B : ι → Set E) {K : ℕ} (x : Fin K → E) (m : ℕ) (j : ι)
    [DecidablePred fun k : Fin (K - m) => x (lagStart k) ∈ B j] : empiricalHitCount B x m j =
      ((Finset.univ.filter fun k : Fin (K - m) => x (lagStart k) ∈ B j).card : ℝ) := by
  rw [empiricalHitCount_apply, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ => by by_cases hk : x (lagStart k) ∈ B j <;> simp [hk]
/-- `empiricalPairCount` equals the cardinality of lag-`m` transitions from `B j` to `B i`. -/
theorem empiricalPairCount_eq_card (B : ι → Set E) {K : ℕ} (x : Fin K → E) (m : ℕ) (i j : ι)
    [DecidablePred fun k : Fin (K - m) => x (lagStart k) ∈ B j ∧ x (lagEnd k) ∈ B i] :
    empiricalPairCount B x m i j = ((Finset.univ.filter fun k : Fin (K - m) =>
      x (lagStart k) ∈ B j ∧ x (lagEnd k) ∈ B i).card : ℝ) := by
  rw [empiricalPairCount_apply, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ => by
    by_cases hj : x (lagStart k) ∈ B j <;> by_cases hi : x (lagEnd k) ∈ B i <;> simp [hj, hi]
/-- Every entry of `empiricalTransMatrix` is nonnegative. -/
theorem empiricalTransMatrix_nonneg (B : ι → Set E) {K : ℕ} (x : Fin K → E) (m : ℕ) (i j : ι) :
    0 ≤ empiricalTransMatrix B x m i j := div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg
  (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Set.indicator_nonneg (fun _ _ => zero_le_one)
    _)) (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
/-- Every entry of `empiricalTransMatrix` is at most `1`. -/
theorem empiricalTransMatrix_le_one (B : ι → Set E) {K : ℕ} (x : Fin K → E) (m : ℕ) (i j : ι) :
    empiricalTransMatrix B x m i j ≤ 1 := by
  rw [empiricalTransMatrix_apply]; by_cases h0 : empiricalHitCount B x m j = 0
  · rw [h0, div_zero]; norm_num
  · refine (div_le_one (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg
        (fun _ _ => zero_le_one) _) (Ne.symm h0))).mpr (Finset.sum_le_sum fun k _ => by
      by_cases hi : x (lagEnd k) ∈ B i <;> simp [hi, Set.indicator_nonneg]; rfl)
/-- Column `j` of `empiricalTransMatrix` sums to `1` when hit count is positive and boxes cover.
-/
theorem sum_col_empiricalTransMatrix_eq_one [Fintype ι] {B : ι → Set E} {K : ℕ}
    (x : Fin K → E) (m : ℕ) (j : ι) (hBd : Pairwise (Disjoint on B))
    (hHit : 0 < empiricalHitCount B x m j)
    (hCov : ∀ k : Fin (K - m), x (lagStart k) ∈ B j → x (lagEnd k) ∈ ⋃ i : ι, B i) :
    ∑ i : ι, empiricalTransMatrix B x m i j = 1 := by
  simp_rw [empiricalTransMatrix_apply, ← Finset.sum_div, empiricalPairCount_apply]
  rw [Finset.sum_comm, show (∑ k : Fin (K - m), ∑ i : ι, Set.indicator (B j) (1 : E → ℝ)
      (x (lagStart k)) * Set.indicator (B i) (1 : E → ℝ) (x (lagEnd k))) =
      empiricalHitCount B x m j from Finset.sum_congr rfl fun k _ => by
    rw [← Finset.mul_sum, show (∑ i : ι, Set.indicator (B i) (1 : E → ℝ) (x (lagEnd k))) =
      Set.indicator (⋃ i : ι, B i) (1 : E → ℝ) (x (lagEnd k)) by
        rw [indicator_iUnion_eq_sum hBd, Finset.sum_apply]]
    by_cases hkj : x (lagStart k) ∈ B j <;> simp [hkj, hCov k], div_self hHit.ne']
/-- `empiricalTransMatrix` is column-stochastic whenever every box is hit and boxes cover. -/
theorem empiricalTransMatrix_mem_colStochastic [Fintype ι] [DecidableEq ι] {B : ι → Set E}
    {K : ℕ} (x : Fin K → E) (m : ℕ) (hBd : Pairwise (Disjoint on B))
    (hHit : ∀ j : ι, 0 < empiricalHitCount B x m j) (hCov : ∀ k : Fin K, x k ∈ ⋃ i : ι, B i) :
    empiricalTransMatrix B x m ∈ Matrix.colStochastic ℝ ι :=
  Matrix.mem_colStochastic_iff_sum.mpr ⟨fun i j => empiricalTransMatrix_nonneg B x m i j,
    fun j => sum_col_empiricalTransMatrix_eq_one x m j hBd (hHit j) fun _ _ => hCov _⟩
/-- Concrete `Fin 2` empirical transition matrix witness for lag `1`. -/
theorem finTwoEmpiricalWitness : let B : Fin 2 → Set (Fin 2) := fun i => {i}
    let x : Fin 4 → Fin 2 := ![0, 1, 1, 0]; empiricalTransMatrix B x 1 ∈ Matrix.colStochastic ℝ
      (Fin 2) ∧ empiricalTransMatrix B x 1 = Matrix.of ![![(0 : ℝ), 1 / 2], ![1, 1 / 2]] := by
  dsimp only; set B : Fin 2 → Set (Fin 2) := fun i => {i}; set x : Fin 4 → Fin 2 := ![0, 1, 1, 0]
  refine ⟨empiricalTransMatrix_mem_colStochastic x 1 (fun _ _ hij => Set.disjoint_singleton.mpr
    hij) (fun j => by fin_cases j <;> simp [empiricalHitCount_apply, B, x, lagStart,
    Fin.sum_univ_three]) fun k => Set.mem_iUnion.mpr ⟨x k, rfl⟩, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [empiricalTransMatrix_apply,
    empiricalPairCount_apply, empiricalHitCount_apply, B, x, lagStart, lagEnd,
    Fin.sum_univ_three] <;> norm_num
/-- Concrete non-vacuity witness for Ulam row- and column-stochastic discretization on `Fin 2`. -/
theorem finTwoUlamWitness :
    let B : Fin 2 → Set (Fin 2) := fun i => {i}
    let ρ₀ : Measure (Fin 2) :=
      (1 / 3 : ENNReal) • Measure.dirac 0 + (2 / 3 : ENNReal) • Measure.dirac 1
    let P : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun f i =>
      ∑ j : Fin 2, (Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 4, 3 / 4]]) i j * f j
    ulamMatrix P ρ₀ B = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 4, 3 / 4]] ∧
      ulamColMatrix P ρ₀ B = Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![1 / 2, 3 / 4]] ∧
      ulamMatrix P ρ₀ B ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      ulamColMatrix P ρ₀ B ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      (∀ j : Fin 2, ∑ i : Fin 2, (ρ₀ (B i)).toReal * ulamMatrix P ρ₀ B i j =
        (ρ₀ (B j)).toReal) ∧
      ulamColMatrix P ρ₀ B *ᵥ (fun i => (ρ₀ (B i)).toReal) =
        (fun i => (ρ₀ (B i)).toReal) ∧
      ulamColMatrix P ρ₀ B = Matrix.diagonal (fun i => (ρ₀ (B i)).toReal) *
        ulamMatrix P ρ₀ B * (Matrix.diagonal (fun i => (ρ₀ (B i)).toReal))⁻¹ := by
  dsimp only
  set B : Fin 2 → Set (Fin 2) := fun i => {i}
  set ρ₀ : Measure (Fin 2) :=
    (1 / 3 : ENNReal) • Measure.dirac 0 + (2 / 3 : ENNReal) • Measure.dirac 1
  set M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 4, 3 / 4]]
  set P : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun f i => ∑ j : Fin 2, M₀ i j * f j
  have hmeas0 : (ρ₀ (B 0)).toReal = 1 / 3 := by simp [ρ₀, B]
  have hmeas1 : (ρ₀ (B 1)).toReal = 2 / 3 := by simp [ρ₀, B]
  have hBm : ∀ i : Fin 2, MeasurableSet (B i) := fun i => measurableSet_singleton i
  have hBd : Pairwise (Disjoint on B) := fun _ _ hij => Set.disjoint_singleton.mpr hij
  have hBp : ∀ i : Fin 2, ρ₀ (B i) ≠ 0 := fun i => by fin_cases i <;> simp [ρ₀, B]
  have hBf : ∀ i : Fin 2, ρ₀ (B i) ≠ ⊤ := fun i => by
    fin_cases i <;> simp [ρ₀, B, ENNReal.div_ne_top]
  have hfin : IsFiniteMeasure ρ₀ := ⟨by
    change (((1 / 3 : ENNReal) • Measure.dirac 0 +
      (2 / 3 : ENNReal) • Measure.dirac 1 : Measure (Fin 2)) Set.univ) < ⊤
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.div_lt_top (by norm_num) (by norm_num),
      ENNReal.div_lt_top (by norm_num) (by norm_num)⟩⟩
  have hP0 : P 0 = 0 := by ext i; simp [P]
  have hPa : ∀ f g, P (f + g) = P f + P g := fun f g => by
    ext i; simp [P, mul_add]; ring
  have hP_ind (i j : Fin 2) : P (Set.indicator (B j) 1) i = M₀ i j := by
    fin_cases i <;> fin_cases j <;> simp [P, B, M₀, Fin.sum_univ_two]
  have hPp : ∀ i j : Fin 2, ∀ x ∈ B i, 0 ≤ P (Set.indicator (B j) 1) x := by
    intro i j x hx; rw [Set.mem_singleton_iff.mp hx, hP_ind]
    fin_cases i <;> fin_cases j <;> norm_num [M₀]
  have huniv : (⋃ j : Fin 2, B j) = Set.univ := Set.iUnion_of_singleton (Fin 2)
  have hP1 : ∀ i : Fin 2, ∀ x ∈ B i, P (Set.indicator (⋃ j : Fin 2, B j) 1) x = 1 := by
    intro i x hx; rw [Set.mem_singleton_iff.mp hx, huniv]
    fin_cases i <;> simp [P, M₀, Fin.sum_univ_two] <;> norm_num
  have hInt : ∀ i j : Fin 2, IntegrableOn (P (Set.indicator (B j) 1)) (B i) ρ₀ :=
    fun _ _ => Integrable.of_finite.integrableOn
  have hP_pres : ∀ j : Fin 2, ∫ x in ⋃ i : Fin 2, B i, P (Set.indicator (B j) 1) x ∂ρ₀ =
      ∫ x in ⋃ i : Fin 2, B i, Set.indicator (B j) (1 : Fin 2 → ℝ) x ∂ρ₀ := by
    intro j; rw [huniv, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ,
      MeasureTheory.integral_fintype Integrable.of_finite,
      MeasureTheory.integral_fintype Integrable.of_finite]
    simp only [Measure.real_def, smul_eq_mul, Fin.sum_univ_two]
    change (ρ₀ (B 0)).toReal * P (Set.indicator (B j) 1) 0 +
        (ρ₀ (B 1)).toReal * P (Set.indicator (B j) 1) 1 =
      (ρ₀ (B 0)).toReal * Set.indicator (B j) (1 : Fin 2 → ℝ) 0 +
        (ρ₀ (B 1)).toReal * Set.indicator (B j) (1 : Fin 2 → ℝ) 1
    rw [hmeas0, hmeas1, hP_ind 0 j, hP_ind 1 j]
    fin_cases j <;> simp [B, M₀] <;> norm_num
  have hU_eq : ulamMatrix P ρ₀ B = M₀ := by
    ext i j; rw [ulamMatrix_apply, show B i = {i} from rfl, MeasureTheory.integral_singleton,
      Measure.real_def, smul_eq_mul, hP_ind i j, ← mul_assoc]
    rw [inv_mul_cancel₀ (ENNReal.toReal_pos (hBp i) (hBf i)).ne', one_mul]
  have hC_eq : ulamColMatrix P ρ₀ B = Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![1 / 2, 3 / 4]] := by
    ext i j; rw [ulamColMatrix_apply, show B i = {i} from rfl, MeasureTheory.integral_singleton,
      Measure.real_def, smul_eq_mul, hP_ind i j]
    change (ρ₀ (B j)).toReal⁻¹ * ((ρ₀ (B i)).toReal * M₀ i j) = _
    fin_cases i <;> fin_cases j <;> simp [hmeas0, hmeas1, M₀] <;> norm_num
  exact ⟨hU_eq, hC_eq, ulamMatrix_mem_rowStochastic hBm hBd hBp hBf hP0 hPa hPp hP1 hInt,
    ulamColMatrix_mem_colStochastic hBm hBd hBp hBf hPp hInt hP_pres,
    fun j => sum_measure_mul_ulamMatrix hBm hBd hBp hBf (fun i => hInt i j) (hP_pres j),
    ulamColMatrix_mulVec_measure hBm hBd hBp hBf hP0 hPa hP1 hInt,
    ulamColMatrix_eq_diag_mul_ulamMatrix P hBp hBf⟩
end UlamDiscretization
section MatrixLogAndDriftReconstruction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Continuous-time Markov generator `L = (1 / τ) • NormedSpace.log M`. -/
@[expose] noncomputable def generatorLog (M : Matrix ι ι ℝ) (τ : ℝ) : Matrix ι ι ℝ :=
  (1 / τ) • NormedSpace.log M
@[simp, grind =] theorem generatorLog_apply (M : Matrix ι ι ℝ) (τ : ℝ) (i j : ι) :
    generatorLog M τ i j = (1 / τ) * NormedSpace.log M i j := rfl
/-- Mercator expansion of `generatorLog M τ` in rational powers of `1 - M`. -/
theorem generatorLog_eq_neg_tsum (M : Matrix ι ι ℝ) (τ : ℝ) : generatorLog M τ =
    -(1 / τ) • ∑' k : ℕ, ((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1) := by
  rw [generatorLog, NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow, smul_neg, neg_smul]
/-- Alternating real power-series expansion
`(1 / τ) • ∑' k, ((-1)^k / (k + 1)) • (M - 1)^(k + 1)`. -/
theorem generatorLog_eq_tsum_real (M : Matrix ι ι ℝ) (τ : ℝ) : generatorLog M τ =
    (1 / τ) • ∑' k : ℕ, ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) • (M - 1) ^ (k + 1) := by
  rw [generatorLog, NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow, ← tsum_neg]; congr 1
  refine tsum_congr fun k => ?_; have hsub : 1 - M = (-1 : ℝ) • (M - 1) := by ext i j; simp
  rw [← Rat.cast_smul_eq_qsmul ℝ, hsub, smul_pow, smul_smul, ← neg_smul]; congr 1
  push_cast; rw [pow_succ (-1 : ℝ) k]; ring
/-- On `‖1 - M‖ < 1`, `exp (τ • generatorLog M τ) = M` and `0 < M.det` for `τ ≠ 0`. -/
theorem exp_smul_generatorLog_of_operator {M : Matrix ι ι ℝ} {τ : ℝ} (hτ : τ ≠ 0)
    (hM : let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ); ‖1 - M‖ < 1) :
    NormedSpace.exp (τ • generatorLog M τ) = M ∧ 0 < M.det := by
  open scoped Matrix.Norms.Operator in
  let _ := TauCeti.normedAlgebraRatOfReal (R := Matrix ι ι ℝ)
  have hexp : NormedSpace.exp (τ • generatorLog M τ) = M := by
    rw [generatorLog, smul_smul, mul_one_div_cancel hτ, one_smul]
    exact NormedSpace.exp_log_of_mem_ball (by simpa [dist_eq_norm, norm_sub_rev] using hM)
  exact ⟨hexp, hexp ▸ Matrix.det_exp_pos _⟩
omit [DecidableEq ι] in
private lemma l1OpNorm_eq_linfty_opNorm_transpose [Nonempty ι] (A : Matrix ι ι ℝ) :
    Matrix.l1OpNorm A =
      (let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ); ‖Aᵀ‖) := by
  open scoped Matrix.Norms.Operator in
  let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  rw [Matrix.l1OpNorm_eq_sup'_colSum, Matrix.linfty_opNorm_def]
  have hterm (j : ι) : ∑ i : ι, |A i j| = ((∑ i : ι, ‖Aᵀ j i‖₊ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sum]; exact Finset.sum_congr rfl fun i _ => by
      rw [coe_nnNorm, Real.norm_eq_abs, Matrix.transpose_apply]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ => (hterm j).trans_le (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun i => ∑ k : ι, ‖Aᵀ i k‖₊) (Finset.mem_univ j)))) ?_
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι) Finset.univ_nonempty
    (fun i => ∑ k : ι, ‖Aᵀ i k‖₊)
  rw [hj₀, ← hterm j₀]; exact Finset.le_sup' (fun j => ∑ i : ι, |A i j|) (Finset.mem_univ j₀)
private lemma log_eq_of_invol {M N : Matrix ι ι ℝ} (Φ : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ)
    (hΦΦ : ∀ A, Φ (Φ A) = A) (hpow : ∀ k : ℕ, Φ ((1 - M) ^ (k + 1)) = (1 - N) ^ (k + 1)) :
    NormedSpace.log N = Φ (NormedSpace.log M) := by
  rw [NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow,
    NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow, map_neg]; congr 1
  simp_rw [show ∀ k : ℕ, ((k + 1 : ℚ)⁻¹) • (1 - N) ^ (k + 1) = Φ (((k + 1 : ℚ)⁻¹) • (1 - M) ^
    (k + 1)) from fun k => by rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ,
      Φ.map_smul, hpow]]
  by_cases hs : Summable fun k : ℕ => ((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1)
  · exact (hs.map_tsum Φ.toAddMonoidHom Φ.continuous_of_finiteDimensional).symm
  · have hsΦ : ¬ Summable fun k : ℕ => Φ (((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1)) := fun hT =>
      hs ((hT.map Φ.toAddMonoidHom Φ.continuous_of_finiteDimensional).congr fun _ => hΦΦ _)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hsΦ, map_zero]
private lemma log_transpose_eq (M : Matrix ι ι ℝ) : NormedSpace.log (Mᵀ) = (NormedSpace.log M)ᵀ :=
  log_eq_of_invol (⟨⟨Matrix.transpose, fun _ _ => Matrix.transpose_add _ _⟩,
    fun r A => Matrix.transpose_smul r A⟩ : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ) (fun _ => rfl)
    fun k => by change ((1 - M) ^ (k + 1))ᵀ = _; rw [Matrix.transpose_pow, Matrix.transpose_sub,
      Matrix.transpose_one]
/-- On `l1OpNorm (1 - M) < 1` and `τ ≠ 0`, `exp (τ • generatorLog M τ) = M` and `0 < M.det`. -/
theorem exp_smul_generatorLog_of_l1OpNorm [Nonempty ι] {M : Matrix ι ι ℝ} {τ : ℝ}
    (hτ : τ ≠ 0) (hM : Matrix.l1OpNorm (1 - M) < 1) :
    NormedSpace.exp (τ • generatorLog M τ) = M ∧ 0 < M.det := by
  have hMT : let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
      ‖1 - Mᵀ‖ < 1 := by
    let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    rw [← Matrix.transpose_one, ← Matrix.transpose_sub]; change ‖(1 - M)ᵀ‖ < 1
    rwa [← l1OpNorm_eq_linfty_opNorm_transpose]
  obtain ⟨hexpT, -⟩ := exp_smul_generatorLog_of_operator hτ hMT
  have hexp : NormedSpace.exp (τ • generatorLog M τ) = M := Matrix.transpose_injective <| by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, generatorLog, Matrix.transpose_smul,
      ← log_transpose_eq]; exact hexpT
  exact ⟨hexp, hexp ▸ Matrix.det_exp_pos _⟩
/-- Column-stochastic `M` with diagonal `> 1 / 2` satisfies `exp (τ • generatorLog M τ) = M`. -/
theorem exp_smul_generatorLog_of_diag_gt_half [Nonempty ι] {M : Matrix ι ι ℝ} {τ : ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hdiag : ∀ j : ι, (1 / 2 : ℝ) < M j j) (hτ : τ ≠ 0) :
    NormedSpace.exp (τ • generatorLog M τ) = M ∧ 0 < M.det := by
  refine exp_smul_generatorLog_of_l1OpNorm hτ ?_
  rw [Matrix.l1OpNorm_eq_sup'_colSum, Finset.sup'_lt_iff]; intro j _
  have hd : |(1 - M) j j| = 1 - M j j := by
    simp only [Matrix.sub_apply, Matrix.one_apply_eq]
    exact abs_of_nonneg (sub_nonneg.mpr (Matrix.le_one_of_mem_colStochastic hM))
  have ho : ∑ i ∈ Finset.univ.erase j, |(1 - M) i j| = 1 - M j j := by
    rw [Finset.sum_congr rfl fun i hi => by
      simp only [Matrix.sub_apply, Matrix.one_apply_ne (Finset.mem_erase.mp hi).1, zero_sub,
        abs_neg]; exact abs_of_nonneg (Matrix.nonneg_of_mem_colStochastic hM)]
    have htot := Matrix.sum_col_of_mem_colStochastic hM j
    rw [← Finset.add_sum_erase Finset.univ (fun i => M i j) (Finset.mem_univ j)] at htot; linarith
  rw [← Finset.add_sum_erase Finset.univ (fun i => |(1 - M) i j|) (Finset.mem_univ j), hd, ho]
  linarith [hdiag j]
private lemma tsum_linearMap_eq_zero (L : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ)) {M : Matrix ι ι ℝ}
    (h0 : ∀ k : ℕ, L (((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1)) = 0) :
    L (∑' k : ℕ, ((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1)) = 0 := by
  by_cases hs : Summable fun k : ℕ => ((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1)
  · change L.toAddMonoidHom (∑' k : ℕ, ((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1)) = 0
    rw [hs.map_tsum L.toAddMonoidHom L.continuous_of_finiteDimensional]
    exact (tsum_congr h0).trans tsum_zero
  · rw [tsum_eq_zero_of_not_summable hs, map_zero]
/-- Column sums of `generatorLog M τ` vanish when columns of `M` sum to `1`, and `M *ᵥ u = u`
gives `generatorLog M τ *ᵥ u = 0`. -/
theorem one_vecMul_generatorLog_eq_zero {M : Matrix ι ι ℝ} (hM : ∀ j : ι, ∑ i : ι, M i j = 1)
    (τ : ℝ) : (1 : ι → ℝ) ᵥ* generatorLog M τ = 0 := by
  have h1M : (1 : ι → ℝ) ᵥ* (1 - M) = 0 := by
    ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_sub_distrib, Matrix.one_apply, hM j]
  have htsum := tsum_linearMap_eq_zero (⟨⟨fun A => (1 : ι → ℝ) ᵥ* A, fun A B =>
      Matrix.vecMul_add A B 1⟩, fun r A => by simp [Matrix.vecMul_smul]⟩ :
      Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ)) (M := M) fun k => by
    change (1 : ι → ℝ) ᵥ* (((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1)) = 0
    rw [← Rat.cast_smul_eq_qsmul ℝ, Matrix.vecMul_smul, pow_succ', ← Matrix.vecMul_vecMul, h1M,
      Matrix.zero_vecMul, smul_zero]
  rw [generatorLog_eq_neg_tsum, neg_smul, Matrix.vecMul_neg, Matrix.vecMul_smul]
  exact (congrArg (fun x => -((1 / τ) • x)) htsum).trans (by simp)
/-- Any fixed vector `u` of `M` lies in the kernel of `generatorLog M τ`. -/
theorem generatorLog_mulVec_eq_zero {M : Matrix ι ι ℝ} {u : ι → ℝ} (hMu : M *ᵥ u = u) (τ : ℝ) :
    generatorLog M τ *ᵥ u = 0 := by
  have h1M : (1 - M) *ᵥ u = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hMu, sub_self]
  have htsum := tsum_linearMap_eq_zero (⟨⟨fun A => A *ᵥ u, fun A B => Matrix.add_mulVec A B u⟩,
      fun r A => Matrix.smul_mulVec r A u⟩ : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ)) (M := M) fun k => by
    change (((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1)) *ᵥ u = 0
    rw [← Rat.cast_smul_eq_qsmul ℝ, Matrix.smul_mulVec, pow_succ, ← Matrix.mulVec_mulVec, h1M,
      Matrix.mulVec_zero, smul_zero]
  rw [generatorLog_eq_neg_tsum, neg_smul, Matrix.neg_mulVec, Matrix.smul_mulVec]
  exact (congrArg (fun x => -((1 / τ) • x)) htsum).trans (by simp)
/-- Remainder bound between `generatorLog M τ` and `(1 / τ) • (M - 1)`. -/
theorem generatorLog_sub_finiteDiff_norm_le {M : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hM : let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ); ‖1 - M‖ < 1) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    ‖generatorLog M τ - (1 / τ) • (M - 1)‖ ≤ (1 / τ) * (‖1 - M‖ ^ 2 / (2 * (1 - ‖1 - M‖))) := by
  open scoped Matrix.Norms.Operator in
  let _ := TauCeti.normedAlgebraRatOfReal (R := Matrix ι ι ℝ)
  have hs : Summable fun k : ℕ => ((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1) :=
    NormedSpace.summable_inv_add_one_smul_one_sub_pow hM
  have hs_shift : Summable fun k : ℕ => ((k + 2 : ℚ)⁻¹) • (1 - M) ^ (k + 2) :=
    ((summable_nat_add_iff (f := fun k : ℕ => ((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1)) 1).mpr
      hs).congr fun k => by simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  have hdiff : generatorLog M τ - (1 / τ) • (M - 1) =
      -(1 / τ) • ∑' k : ℕ, ((k + 2 : ℚ)⁻¹) • (1 - M) ^ (k + 2) := by
    rw [generatorLog_eq_neg_tsum, hs.tsum_eq_zero_add, show (((0 : ℕ) + 1 : ℚ)⁻¹) • (1 - M) ^
      (0 + 1) = 1 - M by simp, show (∑' k : ℕ, (((k + 1 : ℕ) + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1 + 1))
        = ∑' k : ℕ, ((k + 2 : ℚ)⁻¹) • (1 - M) ^ (k + 2) from tsum_congr fun k => by
        push_cast; ring_nf, neg_smul, neg_smul, smul_add,
      show M - 1 = -(1 - M) from (neg_sub _ _).symm, smul_neg]; abel
  rw [hdiff]; change ‖(-(1 / τ)) • ∑' k : ℕ, ((k + 2 : ℚ)⁻¹) • (1 - M) ^ (k + 2)‖ ≤ _
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (one_div_nonneg.mpr hτ.le)]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hτ.le)
  have hterm (k : ℕ) :
      ‖((k + 2 : ℚ)⁻¹) • (1 - M) ^ (k + 2)‖ ≤ (1 / 2 : ℝ) * ‖1 - M‖ ^ 2 * ‖1 - M‖ ^ k := by
    rw [← Rat.cast_smul_eq_qsmul ℝ, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hc : (((k + 2 : ℚ)⁻¹ : ℚ) : ℝ) ≤ 1 / 2 := by
      push_cast; rw [one_div]; exact inv_anti₀ (by norm_num) (by norm_cast; omega)
    calc (((k + 2 : ℚ)⁻¹ : ℚ) : ℝ) * ‖(1 - M) ^ (k + 2)‖
        ≤ (1 / 2 : ℝ) * ‖(1 - M) ^ (k + 2)‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ ≤ (1 / 2 : ℝ) * ‖1 - M‖ ^ (k + 2) :=
          mul_le_mul_of_nonneg_left (norm_pow_le' _ (by omega)) (by norm_num)
      _ = (1 / 2 : ℝ) * ‖1 - M‖ ^ 2 * ‖1 - M‖ ^ k := by rw [pow_add]; ring
  calc ‖∑' k : ℕ, ((k + 2 : ℚ)⁻¹) • (1 - M) ^ (k + 2)‖
      ≤ ∑' k : ℕ, ‖((k + 2 : ℚ)⁻¹) • (1 - M) ^ (k + 2)‖ := norm_tsum_le_tsum_norm hs_shift.norm
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) * ‖1 - M‖ ^ 2 * ‖1 - M‖ ^ k := Summable.tsum_le_tsum hterm
        hs_shift.norm ((summable_geometric_of_lt_one (norm_nonneg _) hM).mul_left _)
    _ = ‖1 - M‖ ^ 2 / (2 * (1 - ‖1 - M‖)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hM]
        field_simp [sub_ne_zero.mpr hM.ne']
end MatrixLogAndDriftReconstruction
section DriftReconstruction
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
/-- Drift reconstruction operator `reconstructDrift L c i = ∑ j, L j i • (c j - c i)`. -/
@[expose] def reconstructDrift (L : Matrix ι ι ℝ) (c : ι → V) (i : ι) : V :=
  ∑ j : ι, L j i • (c j - c i)
@[simp, grind =] theorem reconstructDrift_apply (L : Matrix ι ι ℝ) (c : ι → V) (i : ι) :
    reconstructDrift L c i = ∑ j : ι, L j i • (c j - c i) := rfl
/-- When column `i` of `L` sums to `0`, `reconstructDrift L c i = ∑ j, L j i • c j`. -/
theorem reconstructDrift_eq_sum_of_colSum_eq_zero {L : Matrix ι ι ℝ} {i : ι}
    (hcol : ∑ j : ι, L j i = 0) (c : ι → V) : reconstructDrift L c i = ∑ j : ι, L j i • c j := by
  simp [reconstructDrift_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcol]
/-- Translation invariance of `reconstructDrift` under shifting `c` by a constant vector. -/
theorem reconstructDrift_add_const (L : Matrix ι ι ℝ) (c : ι → V) (c₀ : V) (i : ι) :
    reconstructDrift L (fun j => c j + c₀) i = reconstructDrift L c i := by simp
/-- Additivity under subtraction in the matrix argument of `reconstructDrift`. -/
theorem reconstructDrift_sub_left (L₁ L₂ : Matrix ι ι ℝ) (c : ι → V) (i : ι) :
    reconstructDrift (L₁ - L₂) c i = reconstructDrift L₁ c i - reconstructDrift L₂ c i := by
  simp [reconstructDrift_apply, sub_smul, Finset.sum_sub_distrib]
/-- Scalar linearity in the matrix argument of `reconstructDrift`. -/
theorem reconstructDrift_smul_left (a : ℝ) (L : Matrix ι ι ℝ) (c : ι → V) (i : ι) :
    reconstructDrift (a • L) c i = a • reconstructDrift L c i := by
  simp [reconstructDrift_apply, Finset.smul_sum, smul_smul]
/-- Negation property `reconstructDrift (-L) c i = -reconstructDrift L c i`. -/
theorem reconstructDrift_neg_left (L : Matrix ι ι ℝ) (c : ι → V) (i : ι) :
    reconstructDrift (-L) c i = -reconstructDrift L c i := by simp [Finset.sum_neg_distrib]
/-- Forward-difference evaluation `reconstructDrift ((1 / τ) • (M - 1)) c i`. -/
theorem reconstructDrift_forwardDiff [DecidableEq ι] (M : Matrix ι ι ℝ) (τ : ℝ) (c : ι → V)
    (i : ι) : reconstructDrift ((1 / τ) • (M - 1)) c i =
      (1 / τ) • ∑ j : ι, M j i • (c j - c i) := by
  rw [reconstructDrift_smul_left]; congr 1
  simp only [reconstructDrift_apply, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [show ∑ j : ι, (1 : Matrix ι ι ℝ) j i • (c j - c i) = 0 from
    (Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne hj])
      (fun h => absurd (Finset.mem_univ i) h)).trans (by simp), sub_zero]
/-- Exact recovery of `v` when `∑ j, M j i = 1` and mean displacement satisfies `c i + τ • v`.
-/
theorem reconstructDrift_forwardDiff_eq_of_mean_disp [DecidableEq ι] {M : Matrix ι ι ℝ} {τ : ℝ}
    (hτ : τ ≠ 0) {c : ι → V} {i : ι} {v : V} (hcol : ∑ j : ι, M j i = 1)
    (hdisp : ∑ j : ι, M j i • c j = c i + τ • v) :
    reconstructDrift ((1 / τ) • (M - 1)) c i = v := by
  rw [reconstructDrift_forwardDiff]; simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    hcol, one_smul, hdisp, add_sub_cancel_left, smul_smul, one_div_mul_cancel hτ, one_smul]
end DriftReconstruction
section DriftReconstructionNormed
variable {ι V : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Entrywise `ℓ¹`-column sensitivity bound for `reconstructDrift L₁ c i - reconstructDrift L₂ c i`.
-/
theorem reconstructDrift_sub_norm_le (L₁ L₂ : Matrix ι ι ℝ) (c : ι → V) (i : ι) :
    ‖reconstructDrift L₁ c i - reconstructDrift L₂ c i‖ ≤
      (∑ j : ι, |L₁ j i - L₂ j i|) *
        (Finset.univ.sup' Finset.univ_nonempty fun j => ‖c j - c i‖) := by
  rw [← reconstructDrift_sub_left, reconstructDrift_apply]
  refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (f := fun k => ‖c k - c i‖) (Finset.mem_univ j)) (abs_nonneg _)
/-- `O(‖1 - M‖²)` drift reconstruction error between `generatorLog M τ` and forward differences.
-/
theorem reconstructDrift_generatorLog_sub_forwardDiff_norm_le [DecidableEq ι]
    {M : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hM : let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ); ‖1 - M‖ < 1)
    (c : ι → V) (i : ι) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    ‖reconstructDrift (generatorLog M τ) c i -
        reconstructDrift ((1 / τ) • (M - 1)) c i‖ ≤
      (Fintype.card ι : ℝ) * ((1 / τ) * (‖1 - M‖ ^ 2 / (2 * (1 - ‖1 - M‖)))) *
        (Finset.univ.sup' Finset.univ_nonempty fun j => ‖c j - c i‖) := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  set B := generatorLog M τ - (1 / τ) • (M - 1)
  have hcol : ∑ j : ι, |generatorLog M τ j i - ((1 / τ) • (M - 1)) j i| ≤
      (Fintype.card ι : ℝ) * ‖B‖ := by
    have hle (j : ι) : |generatorLog M τ j i - ((1 / τ) • (M - 1)) j i| ≤ ‖B‖ := by
      rw [← Matrix.sub_apply, ← Real.norm_eq_abs]
      change ((‖B j i‖₊ : ℝ≥0) : ℝ) ≤ _
      rw [Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
      exact (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun j => ∑ k : ι, ‖B j k‖₊) (Finset.mem_univ j))
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle j
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    exact hsum
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j => ‖c j - c i‖ :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖c j - c i‖) (Finset.mem_univ i))
  calc ‖reconstructDrift (generatorLog M τ) c i - reconstructDrift ((1 / τ) • (M - 1)) c i‖
      ≤ (∑ j : ι, |generatorLog M τ j i - ((1 / τ) • (M - 1)) j i|) *
          (Finset.univ.sup' Finset.univ_nonempty fun j => ‖c j - c i‖) :=
        reconstructDrift_sub_norm_le _ _ c i
    _ ≤ ((Fintype.card ι : ℝ) * ‖B‖) *
          (Finset.univ.sup' Finset.univ_nonempty fun j => ‖c j - c i‖) :=
        mul_le_mul_of_nonneg_right hcol hsup
    _ ≤ (Fintype.card ι : ℝ) * ((1 / τ) * (‖1 - M‖ ^ 2 / (2 * (1 - ‖1 - M‖)))) *
          (Finset.univ.sup' Finset.univ_nonempty fun j => ‖c j - c i‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (generatorLog_sub_finiteDiff_norm_le hτ hM) (Nat.cast_nonneg (Fintype.card ι))) hsup
end DriftReconstructionNormed
section AppendixA
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- `u⁻¹`-adjoint `diag(u) Mᵀ diag(u)⁻¹`. -/
@[expose] noncomputable def uAdjoint (M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal u * Mᵀ * (Matrix.diagonal u)⁻¹
@[simp, grind =] theorem uAdjoint_apply (M : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0)
    (i j : ι) : uAdjoint M u i j = u i * M j i * (u j)⁻¹ := by
  rw [uAdjoint, inv_diagonal_of_ne hu, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.transpose_apply]
/-- Additive `u`-reversibilization `(1 / 2) • (M + uAdjoint M u)`. -/
@[expose] noncomputable def additiveRev (M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (M + uAdjoint M u)
@[simp, grind =] theorem additiveRev_apply (M : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0)
    (i j : ι) : additiveRev M u i j = (1 / 2 : ℝ) * (M i j + u i * M j i * (u j)⁻¹) := by
  simp [additiveRev, uAdjoint_apply M hu]
/-- `u`-antisymmetric part `(1 / 2) • (M - uAdjoint M u)`. -/
@[expose] noncomputable def antisymPart (M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (M - uAdjoint M u)
@[simp, grind =] theorem antisymPart_apply (M : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0)
    (i j : ι) : antisymPart M u i j = (1 / 2 : ℝ) * (M i j - u i * M j i * (u j)⁻¹) := by
  simp [antisymPart, uAdjoint_apply M hu]
/-- Skew-reversibilization perturbation `(1 / 2) • (M + uAdjoint M u) - M`. -/
@[expose] noncomputable def skewRevPert (M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (M + uAdjoint M u) - M
@[simp, grind =] theorem skewRevPert_apply (M : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0)
    (i j : ι) : skewRevPert M u i j = (1 / 2 : ℝ) * (u i * M j i * (u j)⁻¹ - M i j) := by
  simp only [skewRevPert, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    uAdjoint_apply M hu]; ring
/-- Identity `skewRevPert M u = -antisymPart M u`. -/
theorem skewRevPert_eq_neg_antisymPart (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    skewRevPert M u = -antisymPart M u := by rw [skewRevPert, antisymPart]; ext i j; simp; ring
/-- Identity `skewRevPert M u = -(M - additiveRev M u)`. -/
theorem skewRevPert_eq_neg_sub_additiveRev (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    skewRevPert M u = -(M - additiveRev M u) := by rw [skewRevPert, additiveRev, neg_sub]
/-- Identity `skewRevPert M u = (1 / 2) • (uAdjoint M u - M)`. -/
theorem skewRevPert_eq_half_sub (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    skewRevPert M u = (1 / 2 : ℝ) • (uAdjoint M u - M) := by
  rw [skewRevPert_eq_neg_antisymPart, antisymPart, ← smul_neg, neg_sub]
/-- Identity `M + skewRevPert M u = additiveRev M u`. -/
theorem add_skewRevPert_eq_additiveRev (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    M + skewRevPert M u = additiveRev M u := by rw [skewRevPert, additiveRev, add_sub_cancel]
/-- The `u⁻¹`-adjoint of the identity matrix is the identity matrix. -/
theorem uAdjoint_one {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0) : uAdjoint 1 u = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [uAdjoint_apply 1 hu, mul_inv_cancel₀ (hu i)]
  · simp [uAdjoint_apply 1 hu, Matrix.one_apply_ne (Ne.symm hij), hij]
/-- `uAdjoint (·) u` is an involution whenever `∀ i, u i ≠ 0`. -/
theorem uAdjoint_uAdjoint (M : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0) :
    uAdjoint (uAdjoint M u) u = M := by
  ext i j; rw [uAdjoint_apply _ hu, uAdjoint_apply M hu]; field_simp [hu i, hu j]
/-- Additivity of `uAdjoint` in the matrix argument. -/
theorem uAdjoint_add (A B : Matrix ι ι ℝ) (u : ι → ℝ) :
    uAdjoint (A + B) u = uAdjoint A u + uAdjoint B u := by
  simp only [uAdjoint, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
/-- Scalar homogeneity of `uAdjoint` in the matrix argument. -/
theorem uAdjoint_smul (a : ℝ) (A : Matrix ι ι ℝ) (u : ι → ℝ) :
    uAdjoint (a • A) u = a • uAdjoint A u := by
  simp only [uAdjoint, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
/-- Detailed balance and column-stochasticity of `additiveRev M u` and `skewRevPert`. -/
theorem additiveRev_isReversible (M : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0) :
    ∀ i j : ι, u j * additiveRev M u i j = u i * additiveRev M u j i := fun i j => by
  simp only [additiveRev_apply M hu]; field_simp [hu i, hu j]; ring
/-- Column sums of `skewRevPert M u` vanish when `M` has unit column sums and `M *ᵥ u = u`. -/
theorem skewRevPert_colSum_eq_zero {M : Matrix ι ι ℝ} {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0)
    (hM_col : ∀ j : ι, ∑ i : ι, M i j = 1) (hMu : M *ᵥ u = u) :
    (1 : ι → ℝ) ᵥ* skewRevPert M u = 0 := by
  ext j; simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, skewRevPert_apply M hu,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hM_col j, Pi.zero_apply]
  have hrow : ∑ i : ι, u i * M j i = u j := by
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hMu j
  rw [hrow, mul_inv_cancel₀ (hu j), sub_self, mul_zero]
/-- `additiveRev M u` is column-stochastic for column-stochastic `M` with `0 < u` and
`M *ᵥ u = u`. -/
theorem additiveRev_mem_colStochastic {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hu : ∀ i : ι, 0 < u i) (hMu : M *ᵥ u = u) :
    additiveRev M u ∈ Matrix.colStochastic ℝ ι := by
  have hu_ne : ∀ i : ι, u i ≠ 0 := fun i => (hu i).ne'
  refine Matrix.mem_colStochastic_iff_sum.mpr ⟨fun i j => ?_, fun j => ?_⟩
  · rw [additiveRev_apply M hu_ne]; exact mul_nonneg (by norm_num) (add_nonneg
      (Matrix.nonneg_of_mem_colStochastic hM) (mul_nonneg (mul_nonneg (hu i).le
        (Matrix.nonneg_of_mem_colStochastic hM)) (inv_nonneg.mpr (hu j).le)))
  · rw [← add_skewRevPert_eq_additiveRev]
    simp only [Matrix.add_apply, Finset.sum_add_distrib, Matrix.sum_col_of_mem_colStochastic hM j]
    have h0 := congrFun
      (skewRevPert_colSum_eq_zero hu_ne (Matrix.sum_col_of_mem_colStochastic hM) hMu) j
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.zero_apply] at h0; linarith
/-- `uAdjoint M u` is the adjoint of `M` in the `u⁻¹`-weighted `ℓ²` inner product. -/
theorem uAdjoint_l2Inner (M : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0) (x y : ι → ℝ) :
    ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) (uAdjoint M u *ᵥ x) y =
      ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) x (M *ᵥ y) := by
  simp only [ProbabilityTheory.l2Inner_def, Matrix.mulVec, dotProduct, uAdjoint_apply M hu]
  calc ∑ i : ι, (u i)⁻¹ * ((∑ j : ι, u i * M j i * (u j)⁻¹ * x j) * y i)
      = ∑ i : ι, ∑ j : ι, (u j)⁻¹ * (x j * (M j i * y i)) :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by
              have hi : u i ≠ 0 := hu i
              calc (u i)⁻¹ * (u i * M j i * (u j)⁻¹ * x j * y i)
                  = ((u i)⁻¹ * u i) * ((u j)⁻¹ * (x j * (M j i * y i))) := by ring
                _ = (u j)⁻¹ * (x j * (M j i * y i)) := by rw [inv_mul_cancel₀ hi, one_mul]
    _ = ∑ j : ι, ∑ i : ι, (u j)⁻¹ * (x j * (M j i * y i)) := Finset.sum_comm
    _ = ∑ j : ι, (u j)⁻¹ * (x j * ∑ i : ι, M j i * y i) :=
          Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
/-- `antisymPart M u` is skew-adjoint in the `u⁻¹`-weighted `ℓ²` inner product. -/
theorem antisymPart_l2Inner_skew (M : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0)
    (x y : ι → ℝ) :
    ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) (antisymPart M u *ᵥ x) y =
      -ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) x (antisymPart M u *ᵥ y) := by
  have hformula (a b : ι → ℝ) :
      ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) (antisymPart M u *ᵥ a) b =
        (1 / 2 : ℝ) * (ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) (M *ᵥ a) b -
          ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) a (M *ᵥ b)) := by
    rw [antisymPart, Matrix.smul_mulVec, Matrix.sub_mulVec, ProbabilityTheory.l2Inner_smul_left,
      sub_eq_add_neg, ProbabilityTheory.l2Inner_add_left]
    have hneg : ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) (-(uAdjoint M u *ᵥ a)) b =
        -ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) (uAdjoint M u *ᵥ a) b := by
      rw [← neg_one_smul ℝ (uAdjoint M u *ᵥ a), ProbabilityTheory.l2Inner_smul_left]; ring
    rw [hneg, uAdjoint_l2Inner M hu a b, ← sub_eq_add_neg]
  rw [hformula x y, ProbabilityTheory.l2Inner_comm (fun i => (u i)⁻¹) x (antisymPart M u *ᵥ y),
    hformula y x, ProbabilityTheory.l2Inner_comm (fun i => (u i)⁻¹) (M *ᵥ y) x,
    ProbabilityTheory.l2Inner_comm (fun i => (u i)⁻¹) y (M *ᵥ x)]
  ring
/-- `additiveRev M u` is self-adjoint in the `u⁻¹`-weighted `ℓ²` inner product. -/
theorem additiveRev_l2Inner_selfAdjoint (M : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0)
    (x y : ι → ℝ) :
    ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) (additiveRev M u *ᵥ x) y =
      ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) x (additiveRev M u *ᵥ y) := by
  refine ProbabilityTheory.l2Inner_mulVec_eq ?_ x y
  intro i j
  have hrev := additiveRev_isReversible M hu i j
  have hi : u i ≠ 0 := hu i
  have hj : u j ≠ 0 := hu j
  calc (u i)⁻¹ * additiveRev M u i j
      = (u i)⁻¹ * ((u j)⁻¹ * (u j * additiveRev M u i j)) := by
          rw [← mul_assoc (u j)⁻¹ (u j), inv_mul_cancel₀ hj, one_mul]
    _ = (u i)⁻¹ * ((u j)⁻¹ * (u i * additiveRev M u j i)) := by rw [hrev]
    _ = ((u i)⁻¹ * u i) * ((u j)⁻¹ * additiveRev M u j i) := by ring
    _ = (u j)⁻¹ * additiveRev M u j i := by rw [inv_mul_cancel₀ hi, one_mul]
/-- `uAdjoint` commutes with `generatorLog` whenever `∀ i, u i ≠ 0`. -/
theorem uAdjoint_generatorLog (M : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0) (τ : ℝ) :
    uAdjoint (generatorLog M τ) u = generatorLog (uAdjoint M u) τ := by
  rw [generatorLog, generatorLog, uAdjoint_smul]; congr 1
  have hmul (A B : Matrix ι ι ℝ) : uAdjoint (A * B) u = uAdjoint B u * uAdjoint A u := by
    ext i j; simp only [Matrix.mul_apply, uAdjoint_apply _ hu, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by field_simp [hu k]
  have hpow (A : Matrix ι ι ℝ) (n : ℕ) : uAdjoint (A ^ n) u = (uAdjoint A u) ^ n := by
    induction n with
    | zero => simpa using uAdjoint_one hu | succ n ih => rw [pow_succ', pow_succ, hmul, ih]
  exact (log_eq_of_invol (⟨⟨fun A => uAdjoint A u, fun A B => uAdjoint_add A B u⟩,
    fun r A => uAdjoint_smul r A u⟩ : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ)
    (fun A => uAdjoint_uAdjoint A hu) fun k => by
      change uAdjoint ((1 - M) ^ (k + 1)) u = _; rw [hpow, show uAdjoint (1 - M) u =
        1 - uAdjoint M u by rw [sub_eq_add_neg, uAdjoint_add, uAdjoint_one hu,
          ← neg_one_smul ℝ M, uAdjoint_smul]; simp [sub_eq_add_neg]]).symm
/-- Skew-reversibilization drift identities for `reconstructDrift (skewRevPert M u) c i`. -/
theorem reconstructDrift_skewRevPert {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : Matrix ι ι ℝ) (u : ι → ℝ) (c : ι → V) (i : ι) :
    reconstructDrift (skewRevPert M u) c i = -reconstructDrift (antisymPart M u) c i ∧
      reconstructDrift (skewRevPert M u) c i = -reconstructDrift (M - additiveRev M u) c i ∧
      reconstructDrift (skewRevPert M u) c i =
        (1 / 2 : ℝ) • (reconstructDrift (uAdjoint M u) c i - reconstructDrift M c i) :=
  ⟨by rw [skewRevPert_eq_neg_antisymPart, reconstructDrift_neg_left],
   by rw [skewRevPert_eq_neg_sub_additiveRev, reconstructDrift_neg_left],
   by rw [skewRevPert_eq_half_sub, reconstructDrift_smul_left, reconstructDrift_sub_left]⟩
/-- Drift of `(1 / τ) • skewRevPert (1 + τ • L) u` equals `-reconstructDrift (antisymPart L u)`.
-/
theorem reconstructDrift_skewRevPert_one_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Matrix ι ι ℝ) {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0) {τ : ℝ} (hτ : τ ≠ 0) (c : ι → V)
    (i : ι) : skewRevPert (1 + τ • L) u = -(τ • antisymPart L u) ∧
      reconstructDrift ((1 / τ) • skewRevPert (1 + τ • L) u) c i =
        -reconstructDrift (antisymPart L u) c i := by
  have hrev : skewRevPert (1 + τ • L) u = -(τ • antisymPart L u) := by
    rw [skewRevPert_eq_neg_antisymPart]; congr 1; rw [antisymPart, antisymPart, uAdjoint_add,
      uAdjoint_one hu, uAdjoint_smul]; ext a b; simp; ring
  exact ⟨hrev, by rw [hrev, smul_neg, smul_smul, one_div_mul_cancel hτ, one_smul,
    reconstructDrift_neg_left]⟩
/-- For `u`-symmetric `L_sym` plus `u`-skew `L_rot`, skew-reversibilization recovers `-L_rot`
drift. -/
theorem reconstructDrift_skewRevPert_sym_add_skew {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L_sym L_rot : Matrix ι ι ℝ} {u : ι → ℝ} (hu : ∀ i : ι, u i ≠ 0)
    (hsym : uAdjoint L_sym u = L_sym) (hskew : uAdjoint L_rot u = -L_rot)
    {τ : ℝ} (hτ : τ ≠ 0) (c : ι → V) (i : ι) : antisymPart (L_sym + L_rot) u = L_rot ∧
      skewRevPert (L_sym + L_rot) u = -L_rot ∧
      reconstructDrift (skewRevPert (L_sym + L_rot) u) c i = -reconstructDrift L_rot c i ∧
      reconstructDrift ((1 / τ) • skewRevPert (1 + τ • (L_sym + L_rot)) u) c i =
        -reconstructDrift L_rot c i := by
  have hanti : antisymPart (L_sym + L_rot) u = L_rot := by
    rw [antisymPart, uAdjoint_add, hsym, hskew]; ext a b; simp; ring
  have hrev : skewRevPert (L_sym + L_rot) u = -L_rot := by
    rw [skewRevPert_eq_neg_antisymPart, hanti]
  exact ⟨hanti, hrev, by rw [hrev, reconstructDrift_neg_left], by
    have h4 := (reconstructDrift_skewRevPert_one_add_smul (L_sym + L_rot) hu hτ c i).2
    rwa [hanti] at h4⟩
/-- Concrete non-degenerate `Fin 2` witness for `exp_smul_generatorLog_of_diag_gt_half`,
`uAdjoint_l2Inner`, and `reconstructDrift_skewRevPert_sym_add_skew` with non-uniform `u`. -/
theorem finTwoGeneratorAndAppendixAWitness :
    let u : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]
    let L_sym : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![(-1 : ℝ) / 4, 1 / 2], ![1 / 4, -1 / 2]]
    let L_rot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1 / 2], ![1 / 4, 0]]
    let τ : ℝ := 1 / 4
    let x : Fin 2 → ℝ := ![1, -1]
    let y : Fin 2 → ℝ := ![2, 3]
    let c : Fin 2 → ℝ := ![1, 3]
    L_sym ≠ 0 ∧ L_rot ≠ 0 ∧ u 0 ≠ u 1 ∧ M ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      (∀ j : Fin 2, (1 / 2 : ℝ) < M j j) ∧
      NormedSpace.exp (τ • generatorLog M τ) = M ∧ 0 < M.det ∧
      ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) (uAdjoint M u *ᵥ x) y =
        ProbabilityTheory.l2Inner (fun i => (u i)⁻¹) x (M *ᵥ y) ∧
      antisymPart (L_sym + L_rot) u = L_rot ∧
      skewRevPert (L_sym + L_rot) u = -L_rot ∧
      reconstructDrift (skewRevPert (L_sym + L_rot) u) c 0 = -reconstructDrift L_rot c 0 ∧
      reconstructDrift ((1 / τ) • skewRevPert (1 + τ • (L_sym + L_rot)) u) c 0 =
        -reconstructDrift L_rot c 0 ∧
      reconstructDrift L_rot c 0 ≠ 0 := by
  dsimp only
  set u : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]
  set L_sym : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(-1 : ℝ) / 4, 1 / 2], ![1 / 4, -1 / 2]]
  set L_rot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1 / 2], ![1 / 4, 0]]
  set τ : ℝ := 1 / 4
  set x : Fin 2 → ℝ := ![1, -1]
  set y : Fin 2 → ℝ := ![2, 3]
  set c : Fin 2 → ℝ := ![1, 3]
  have hLsym_ne : L_sym ≠ 0 := fun h => by
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) h
    simp [L_sym] at h00
  have hLrot_ne : L_rot ≠ 0 := fun h => by
    have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) h
    simp [L_rot] at h10
  have hu_unif : u 0 ≠ u 1 := by simp [u]; norm_num
  have hu : ∀ i : Fin 2, u i ≠ 0 := fun i => by fin_cases i <;> simp [u]
  have hM_col : M ∈ Matrix.colStochastic ℝ (Fin 2) :=
    Matrix.mem_colStochastic_iff_sum.mpr
      ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [M] <;> norm_num,
       fun j => by fin_cases j <;> simp [M, Fin.sum_univ_two] <;> norm_num⟩
  have hM_diag : ∀ j : Fin 2, (1 / 2 : ℝ) < M j j := fun j => by
    fin_cases j <;> simp [M] <;> norm_num
  have hexp := exp_smul_generatorLog_of_diag_gt_half (τ := τ) hM_col hM_diag (by norm_num [τ])
  have hl2 := uAdjoint_l2Inner M hu x y
  have hsym : uAdjoint L_sym u = L_sym := by
    ext i j; rw [uAdjoint_apply L_sym hu]
    fin_cases i <;> fin_cases j <;> simp [L_sym, u] <;> norm_num
  have hskew : uAdjoint L_rot u = -L_rot := by
    ext i j; rw [uAdjoint_apply L_rot hu]
    fin_cases i <;> fin_cases j <;> simp [L_rot, u] <;> norm_num
  have hdrift :=
    reconstructDrift_skewRevPert_sym_add_skew hu hsym hskew (τ := τ) (by norm_num [τ]) c 0
  have hdrift_ne : reconstructDrift L_rot c 0 ≠ 0 := by
    simp [reconstructDrift_apply, L_rot, c, Fin.sum_univ_two]; norm_num
  exact ⟨hLsym_ne, hLrot_ne, hu_unif, hM_col, hM_diag, hexp.1, hexp.2, hl2,
    hdrift.1, hdrift.2.1, hdrift.2.2.1, hdrift.2.2.2, hdrift_ne⟩
end AppendixA
end Papers.arxiv_2507_14040
