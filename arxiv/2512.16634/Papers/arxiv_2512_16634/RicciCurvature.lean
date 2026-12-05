module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Michel, "Wasserstein error bounds for aggregations of continuous-time Markov chains",
arXiv:2512.16634 (2025-12-18), https://arxiv.org/abs/2512.16634. Original paper copyright (c)
2025 Fabian Michel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.Coupling.PathCoupling
public import Papers.arxiv_2512_16634.DanskinDerivative
public import Papers.arxiv_2512_16634.LinearProgramDuality
public import Papers.arxiv_2512_16634.WassersteinNorm

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Coarse Ricci Curvature and Wasserstein Derivative Bounds for Finite Markov Chains

This module formalizes Sections 2.2.1 (non-submultiplicativity of the Wasserstein matrix norm),
2.3 (coarse Ricci curvature for DTMCs and CTMCs), and 3.1.1 (accumulated-error Wasserstein
derivative bounds) of Fabian Michel, *"Wasserstein error bounds for aggregations of
continuous-time Markov chains"* (`arXiv:2512.16634`), establishing:

1. **Non-submultiplicativity counterexample**:
   `exists_wassersteinMatrixNorm_mul_gt` and
   `exists_wassersteinMatrixNorm_mul_gt_of_discrete` showing that
   `‖D₁ * D₂‖_W ≤ ‖D₁‖_W * ‖D₂‖_W` fails in general on zero-row-sum matrices.
2. **Coarse Ricci curvature definitions**: `ricciCurvatureDTMC`,
   `minRicciCurvatureDTMC`, `ricciCurvatureCTMC`, and
   `minRicciCurvatureCTMC`, together with the bridge
   `ricciCurvatureDTMC_eq_ollivierCurvature` to
   `ProbabilityTheory.ollivierCurvature`.
3. **CTMC derivative formula and LP characterization**:
   `hasDerivWithinAt_wassersteinVec_exp_smul`,
   `derivWithin_wassersteinVec_exp_smul_eq`, and
   `ricciCurvatureCTMC_eq_neg_sSup_ricciLPSet_div`.
4. **Sharp coupling and infimum Ricci derivative bounds**:
   `derivWithin_wassersteinVec_exp_smul_le_sum_ricci`,
   `derivWithin_wassersteinVec_exp_smul_le_neg_minRicciCurvatureCTMC`,
   `ricciLowerBoundEntry`,
   `ricciLowerBoundEntry_le_ricciCurvatureCTMC`,
   `minRicciLowerBound`, `linearRicciUpperBound`, and
   `derivWithin_wassersteinVec_exp_smul_le_linearRicciUpperBound`.
5. **Discrete-metric specialization**: `ricciLowerBoundEntry_eq_add_of_discrete`,
   `linearRicciUpperBound_eq_zero_of_discrete`, and
   `derivWithin_wassersteinVec_exp_smul_nonpos_of_discrete`.

## Main declarations

* `Papers.«arxiv-2512.16634».exists_wassersteinMatrixNorm_mul_gt_of_discrete`,
  `Papers.«arxiv-2512.16634».exists_wassersteinMatrixNorm_mul_gt`.
* `Papers.«arxiv-2512.16634».diracVec`, `Papers.«arxiv-2512.16634».ricciCurvatureDTMC`,
  `Papers.«arxiv-2512.16634».ricciCurvatureDTMC_eq_ollivierCurvature`,
  `Papers.«arxiv-2512.16634».minRicciCurvatureDTMC`,
  `Papers.«arxiv-2512.16634».ricciCurvatureCTMC`,
  `Papers.«arxiv-2512.16634».minRicciCurvatureCTMC`.
* `Papers.«arxiv-2512.16634».hasDerivAt_vecMul_exp_smul`,
  `Papers.«arxiv-2512.16634».hasDerivWithinAt_wassersteinVec_exp_smul`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_exp_smul_eq`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_exp_smul_le_sSup`.
* `Papers.«arxiv-2512.16634».ricciLPSet`,
  `Papers.«arxiv-2512.16634».ricciCurvatureCTMC_eq_neg_sSup_ricciLPSet_div`,
  `Papers.«arxiv-2512.16634».exists_isWassersteinPrimalLPFeasible_ricciCurvatureCTMC_eq`.
* `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_exp_smul_le_sum_ricci`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_exp_smul_le_neg_minRicciCurvatureCTMC`.
* `Papers.«arxiv-2512.16634».ricciLowerBoundEntry`,
  `Papers.«arxiv-2512.16634».ricciLowerBoundEntry_le_ricciCurvatureCTMC`,
  `Papers.«arxiv-2512.16634».minRicciLowerBound`,
  `Papers.«arxiv-2512.16634».linearRicciUpperBound`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_exp_smul_le_neg_minRicciLowerBound`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_exp_smul_le_linearRicciUpperBound`.
* `Papers.«arxiv-2512.16634».ricciLowerBoundEntry_eq_add_of_discrete`,
  `Papers.«arxiv-2512.16634».minRicciLowerBound_nonneg_of_discrete`,
  `Papers.«arxiv-2512.16634».minRicciCurvatureCTMC_nonneg_of_discrete`,
  `Papers.«arxiv-2512.16634».linearRicciUpperBound_eq_zero_of_discrete`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_exp_smul_nonpos_of_discrete`.

## Source correspondence

`main.tex`, `arXiv:2512.16634` (Sections 2.2.1, 2.3, 3.1.1):
* Section 2.2.1 (non-submultiplicativity of `‖·‖_W`):
  `exists_wassersteinMatrixNorm_mul_gt_of_discrete`, `exists_wassersteinMatrixNorm_mul_gt`.
* Definition `\label{def:ricci_curvature_dtmc}`: `ricciCurvatureDTMC`,
  `ricciCurvatureDTMC_eq_ollivierCurvature`, `minRicciCurvatureDTMC`.
* Definition `\label{def:ricci_curvature}`: `ricciCurvatureCTMC`, `minRicciCurvatureCTMC`.
* Corollary `\label{cor:wdderiv_error}`: `hasDerivWithinAt_wassersteinVec_exp_smul`,
  `derivWithin_wassersteinVec_exp_smul_eq`, `derivWithin_wassersteinVec_exp_smul_le_sSup`.
* Lemma `\label{lem:ricci_linearprogram}`: `ricciLPSet`,
  `ricciCurvatureCTMC_eq_neg_sSup_ricciLPSet_div`,
  `exists_isWassersteinPrimalLPFeasible_ricciCurvatureCTMC_eq`.
* Equation `\eqref{eq:ricci_bound_sharp}` and Lemma `\label{lem:wdderiv_error_ricciinfbound}`:
  `derivWithin_wassersteinVec_exp_smul_le_sum_ricci`,
  `derivWithin_wassersteinVec_exp_smul_le_neg_minRicciCurvatureCTMC`.
* Lemma `\label{lem:ricci_lower_bound}`: `ricciLowerBoundEntry`,
  `ricciLowerBoundEntry_le_ricciCurvatureCTMC`.
* Corollary `\label{cor:wdderiv_error_bound}`: `minRicciLowerBound`, `linearRicciUpperBound`,
  `derivWithin_wassersteinVec_exp_smul_le_neg_minRicciLowerBound`,
  `derivWithin_wassersteinVec_exp_smul_le_linearRicciUpperBound`.
* Lemma `\label{lem:krs_discrmet}` and Corollary `\label{cor:wdderiv_error_discrmet}`:
  `ricciLowerBoundEntry_eq_add_of_discrete`, `minRicciLowerBound_nonneg_of_discrete`,
  `linearRicciUpperBound_eq_zero_of_discrete`,
  `derivWithin_wassersteinVec_exp_smul_nonpos_of_discrete`.

-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16634

/-! ### 1. Non-submultiplicativity of `wassersteinMatrixNorm` -/

section NonSubmultiplicative

/-- On any nontrivial finite pseudometric space with the discrete metric, `wassersteinMatrixNorm`
fails to be submultiplicative on zero-row-sum square matrices. -/
theorem exists_wassersteinMatrixNorm_mul_gt_of_discrete {S : Type*} [Fintype S] [Nontrivial S]
    [PseudoMetricSpace S] (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1) :
    ∃ D₁ D₂ : Matrix S S ℝ,
      (∀ i, ∑ j, D₁ i j = 0) ∧ (∀ i, ∑ j, D₂ i j = 0) ∧
        wassersteinMatrixNorm D₁ * wassersteinMatrixNorm D₂ <
          wassersteinMatrixNorm (D₁ * D₂) := by
  classical
  obtain ⟨r, s, hrs⟩ := exists_pair_ne S
  let D₁ : Matrix S S ℝ := Matrix.of fun _ j ↦ if j = r then 1 else if j = s then -1 else 0
  let D₂ : Matrix S S ℝ := Matrix.of fun i j ↦
    if i = r then (if j = r then 1 else if j = s then -1 else 0)
    else (if j = r then -1 else if j = s then 1 else 0)
  have hrow1 : ∀ i, ∑ j, D₁ i j = 0 := fun i ↦ by
    have hr : (∑ j : S, if j = r then (1 : ℝ) else if j = s then -1 else 0) =
        1 + (-1 : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [ite_true]
      rw [← Finset.add_sum_erase (Finset.univ.erase r) _
        (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
      simp only [hrs.symm, ite_false, ite_true]
      have hrest : ∑ j ∈ (Finset.univ.erase r).erase s,
          (if j = r then (1 : ℝ) else if j = s then -1 else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
          have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [hjr, hjs]
      rw [hrest, add_zero]
    simp only [D₁, Matrix.of_apply]
    linarith
  have hrow2 : ∀ i, ∑ j, D₂ i j = 0 := fun i ↦ by
    have h1 := hrow1 i
    simp only [D₁, Matrix.of_apply] at h1
    by_cases hir : i = r
    · simp only [D₂, Matrix.of_apply, hir, ite_true]
      exact h1
    · simp only [D₂, Matrix.of_apply, hir, ite_false]
      have hneg : (∑ j : S, if j = r then (-1 : ℝ) else if j = s then 1 else 0) =
          -(∑ j : S, if j = r then (1 : ℝ) else if j = s then -1 else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> norm_num
      linarith
  have hrow12 : ∀ i, ∑ j, (D₁ * D₂) i j = 0 := fun i ↦ by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ k, ∑ j, D₁ i k * D₂ k j = ∑ k, D₁ i k * ∑ j, D₂ k j :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = 0 := Finset.sum_eq_zero fun k _ ↦ by rw [hrow2 k, mul_zero]
  have hmul : ∀ i j : S, (D₁ * D₂) i j = 2 * D₁ i j := fun i j ↦ by
    rw [Matrix.mul_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase (Finset.univ.erase r) _
        (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase r).erase s, D₁ i k * D₂ k j = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hks : k ≠ s := (Finset.mem_erase.mp hk).1
        have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [D₁, hkr, hks]
    rw [hrest, add_zero]
    simp only [D₁, D₂, Matrix.of_apply, ite_true, hrs.symm, ite_false]
    split_ifs <;> ring
  have hnorm1 : linftyMatrixNorm D₁ = 2 := by
    have hrow_abs : ∀ i, ∑ j, |D₁ i j| = 2 := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.add_sum_erase (Finset.univ.erase r) _
          (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase r).erase s, |D₁ i j| = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
          have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [D₁, hjr, hjs]
      rw [hrest, add_zero]
      norm_num [D₁, hrs.symm]
    rw [linftyMatrixNorm_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hrow_abs i).le)
      ((hrow_abs r).ge.trans (Finset.le_sup' (fun i ↦ ∑ j, |D₁ i j|) (Finset.mem_univ r)))
  have hnorm2 : linftyMatrixNorm D₂ = 2 := by
    have hrow_abs : ∀ i, ∑ j, |D₂ i j| = 2 := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.add_sum_erase (Finset.univ.erase r) _
          (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase r).erase s, |D₂ i j| = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
          have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          by_cases hir : i = r <;> simp [D₂, hir, hjr, hjs]
      rw [hrest, add_zero]
      by_cases hir : i = r <;> norm_num [D₂, hir, hrs.symm]
    rw [linftyMatrixNorm_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hrow_abs i).le)
      ((hrow_abs r).ge.trans (Finset.le_sup' (fun i ↦ ∑ j, |D₂ i j|) (Finset.mem_univ r)))
  have hW1 : wassersteinMatrixNorm D₁ = 1 := by
    have hne : wassersteinMatrixNorm D₁ ≠ ⊤ := (wassersteinMatrixNorm_ne_top_iff D₁).mpr hrow1
    have htoReal : (wassersteinMatrixNorm D₁).toReal = 1 := by
      rw [wassersteinMatrixNorm_toReal_eq_half_linftyMatrixNorm_of_discrete hdisc hrow1, hnorm1]
      norm_num
    rw [← ENNReal.ofReal_toReal hne, htoReal, ENNReal.ofReal_one]
  have hW2 : wassersteinMatrixNorm D₂ = 1 := by
    have hne : wassersteinMatrixNorm D₂ ≠ ⊤ := (wassersteinMatrixNorm_ne_top_iff D₂).mpr hrow2
    have htoReal : (wassersteinMatrixNorm D₂).toReal = 1 := by
      rw [wassersteinMatrixNorm_toReal_eq_half_linftyMatrixNorm_of_discrete hdisc hrow2, hnorm2]
      norm_num
    rw [← ENNReal.ofReal_toReal hne, htoReal, ENNReal.ofReal_one]
  have hW12 : wassersteinMatrixNorm (D₁ * D₂) = 2 := by
    have heq : D₁ * D₂ = (2 : ℝ) • D₁ := by
      ext i j; simp [hmul i j]
    rw [heq, wassersteinMatrixNorm_smul, hW1, mul_one]
    norm_num
  refine ⟨D₁, D₂, hrow1, hrow2, ?_⟩
  rw [hW1, hW2, hW12, one_mul]
  norm_num

/-- Explicit finite `MetricSpace` counterexample showing that `wassersteinMatrixNorm` is not
submultiplicative on zero-row-sum matrices. -/
theorem exists_wassersteinMatrixNorm_mul_gt :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (_ : MetricSpace S) (D₁ D₂ : Matrix S S ℝ),
      (∀ i, ∑ j, D₁ i j = 0) ∧ (∀ i, ∑ j, D₂ i j = 0) ∧
        wassersteinMatrixNorm D₁ * wassersteinMatrixNorm D₂ <
          wassersteinMatrixNorm (D₁ * D₂) := by
  let m : MetricSpace (Fin 2) :=
    MetricSpace.induced (fun x : Fin 2 ↦ (x : ℝ))
      (fun a b hab ↦ Fin.ext (Nat.cast_injective hab)) inferInstance
  refine ⟨Fin 2, inferInstance, inferInstance, m, ?_⟩
  refine @exists_wassersteinMatrixNorm_mul_gt_of_discrete (Fin 2) inferInstance inferInstance
    m.toPseudoMetricSpace fun r s hrs ↦ ?_
  fin_cases r <;> fin_cases s
  · exact absurd rfl hrs
  · change dist ((0 : Fin 2) : ℝ) ((1 : Fin 2) : ℝ) = 1
    simp
  · change dist ((1 : Fin 2) : ℝ) ((0 : Fin 2) : ℝ) = 1
    simp
  · exact absurd rfl hrs

end NonSubmultiplicative

/-! ### 2. Dirac vectors and coarse Ricci curvature definitions -/

section RicciDefinitions

/-- Unit Dirac distribution vector `δ_r` on `S` (`1` at `r` and `0` elsewhere). -/
def diracVec {S : Type*} [DecidableEq S] (r : S) : S → ℝ :=
  Pi.single r 1

theorem diracVec_def {S : Type*} [DecidableEq S] (r : S) :
    diracVec r = Pi.single r (1 : ℝ) :=
  rfl

@[simp, grind =]
theorem diracVec_apply {S : Type*} [DecidableEq S] (r s : S) :
    diracVec r s = if s = r then 1 else 0 := by
  rw [diracVec_def, Pi.single_apply]

/-- Every unit Dirac vector `diracVec r` is a probability distribution. -/
theorem isProbDist_diracVec {S : Type*} [Fintype S] [DecidableEq S] (r : S) :
    IsProbDist (diracVec r) := by
  rw [isProbDist_iff]
  refine ⟨fun s ↦ by rw [diracVec_apply]; split_ifs <;> norm_num, ?_⟩
  simp [diracVec_apply]

/-- Left multiplication of `M` by `diracVec r` extracts the `r`-th row `M r`. -/
@[simp, grind =]
theorem diracVec_vecMul_eq_row {S S' : Type*} [Fintype S] [DecidableEq S] (r : S)
    (M : Matrix S S' ℝ) : diracVec r ᵥ* M = M r := by
  ext j
  simp [Matrix.vecMul, dotProduct, diracVec_apply]

/-- Pairing `(diracVec r - diracVec s) ⬝ᵥ f` equals `f r - f s`. -/
theorem diracVec_sub_dotProduct {S : Type*} [Fintype S] [DecidableEq S] (r s : S) (f : S → ℝ) :
    (diracVec r - diracVec s) ⬝ᵥ f = f r - f s := by
  rw [sub_dotProduct]
  simp [dotProduct, diracVec_apply]

/-- Coarse Ricci curvature `κ(r, s) = 1 - W₁(P r, P s) / dist r s` of a matrix `P` along
`(r, s)` on a finite pseudometric space (for row-stochastic transition matrices, the DTMC coarse
Ricci curvature). -/
noncomputable def ricciCurvatureDTMC {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (P : Matrix S S ℝ) (r s : S) : ℝ :=
  1 - wassersteinVec (P r) (P s) / dist r s

theorem ricciCurvatureDTMC_def {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (P : Matrix S S ℝ) (r s : S) :
    ricciCurvatureDTMC P r s = 1 - wassersteinVec (P r) (P s) / dist r s :=
  rfl

/-- Symmetry of `ricciCurvatureDTMC P r s` in `r` and `s`. -/
theorem ricciCurvatureDTMC_comm {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (P : Matrix S S ℝ) (r s : S) :
    ricciCurvatureDTMC P r s = ricciCurvatureDTMC P s r := by
  simp only [ricciCurvatureDTMC_def, wassersteinVec_comm, dist_comm]

/-- Bridge to `ProbabilityTheory.ollivierCurvature`: for a row-stochastic matrix `P` on a finite
pseudometric space with measurable singletons, `ricciCurvatureDTMC P r s` agrees with the
Ollivier coarse Ricci curvature of the corresponding Markov kernel. -/
theorem ricciCurvatureDTMC_eq_ollivierCurvature {S : Type*} [Fintype S] [PseudoMetricSpace S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (κ : Kernel S S)
    (hκ : ∀ r, κ r = (isProbDist_iff.mpr ⟨hP.nonneg r, hP.row_sum r⟩).toPMF.toMeasure)
    (r s : S) :
    ricciCurvatureDTMC P r s = ollivierCurvature κ r s := by
  rw [ricciCurvatureDTMC_def, ollivierCurvature_def, hκ r, hκ s]
  congr 2
  exact wassersteinVec_eq_wassersteinEDist_toReal
    (isProbDist_iff.mpr ⟨hP.nonneg r, hP.row_sum r⟩)
    (isProbDist_iff.mpr ⟨hP.nonneg s, hP.row_sum s⟩)

/-- Finset of ordered off-diagonal pairs `(r, s)` with `r ≠ s` on a finite type `S`. -/
def offDiagPairs (S : Type*) [Fintype S] [DecidableEq S] : Finset (S × S) :=
  Finset.univ.filter fun z : S × S ↦ z.1 ≠ z.2

theorem mem_offDiagPairs_iff {S : Type*} [Fintype S] [DecidableEq S] (r s : S) :
    (r, s) ∈ offDiagPairs S ↔ r ≠ s := by
  simp [offDiagPairs]

theorem offDiagPairs_nonempty (S : Type*) [Fintype S] [Nontrivial S] [DecidableEq S] :
    (offDiagPairs S).Nonempty := by
  obtain ⟨r, s, hrs⟩ := exists_pair_ne S
  exact ⟨(r, s), (mem_offDiagPairs_iff r s).mpr hrs⟩

/-- Global minimum coarse Ricci curvature `min_{r ≠ s} ricciCurvatureDTMC P r s` of a matrix
`P` on a nontrivial finite metric space. -/
noncomputable def minRicciCurvatureDTMC {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (P : Matrix S S ℝ) : ℝ :=
  (offDiagPairs S).inf' (offDiagPairs_nonempty S) fun z ↦ ricciCurvatureDTMC P z.1 z.2

theorem minRicciCurvatureDTMC_def {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (P : Matrix S S ℝ) :
    minRicciCurvatureDTMC P =
      (offDiagPairs S).inf' (offDiagPairs_nonempty S) fun z ↦ ricciCurvatureDTMC P z.1 z.2 :=
  rfl

/-- `minRicciCurvatureDTMC P ≤ ricciCurvatureDTMC P r s` for all `r ≠ s`. -/
theorem minRicciCurvatureDTMC_le {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (P : Matrix S S ℝ) {r s : S} (hrs : r ≠ s) :
    minRicciCurvatureDTMC P ≤ ricciCurvatureDTMC P r s :=
  Finset.inf'_le (fun z : S × S ↦ ricciCurvatureDTMC P z.1 z.2)
    ((mem_offDiagPairs_iff r s).mpr hrs)

/-- Some pair `r ≠ s` attains `ricciCurvatureDTMC P r s = minRicciCurvatureDTMC P`. -/
theorem exists_ricciCurvatureDTMC_eq_min {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (P : Matrix S S ℝ) :
    ∃ r s : S, r ≠ s ∧ ricciCurvatureDTMC P r s = minRicciCurvatureDTMC P := by
  obtain ⟨z, hz, hzEq⟩ := Finset.exists_mem_eq_inf' (offDiagPairs_nonempty S)
    (fun z : S × S ↦ ricciCurvatureDTMC P z.1 z.2)
  exact ⟨z.1, z.2, (mem_offDiagPairs_iff z.1 z.2).mp hz, hzEq.symm⟩

/-- For any `P : Matrix S S ℝ` and `c : ℝ`, `c ≤ minRicciCurvatureDTMC P` holds iff
`c ≤ ricciCurvatureDTMC P r s` for all `r ≠ s`. -/
theorem le_minRicciCurvatureDTMC_iff {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (P : Matrix S S ℝ) (c : ℝ) :
    c ≤ minRicciCurvatureDTMC P ↔ ∀ r s : S, r ≠ s → c ≤ ricciCurvatureDTMC P r s := by
  rw [minRicciCurvatureDTMC_def, Finset.le_inf'_iff]
  constructor
  · intro h r s hrs
    exact h (r, s) ((mem_offDiagPairs_iff r s).mpr hrs)
  · rintro h ⟨r, s⟩ hrs
    exact h r s ((mem_offDiagPairs_iff r s).mp hrs)

/-- Row-wise contraction inequality `W₁(P r, P s) ≤ (1 - minRicciCurvatureDTMC P) * dist r s`
for a row-stochastic matrix `P`. -/
theorem wassersteinVec_row_le_of_minRicciCurvatureDTMC {S : Type*} [Fintype S] [Nontrivial S]
    [DecidableEq S] [MetricSpace S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (r s : S) :
    wassersteinVec (P r) (P s) ≤ (1 - minRicciCurvatureDTMC P) * dist r s := by
  by_cases hrs : r = s
  · subst hrs
    rw [dist_self, mul_zero, wassersteinVec_self (hP.nonneg r)]
  · have hdpos : 0 < dist r s := dist_pos.mpr hrs
    have hle := minRicciCurvatureDTMC_le P hrs
    rw [ricciCurvatureDTMC_def] at hle
    have hdiv : wassersteinVec (P r) (P s) / dist r s ≤ 1 - minRicciCurvatureDTMC P := by
      linarith
    exact (div_le_iff₀ hdpos).mp hdiv

/-- Coarse Ricci curvature `κ(r, s)` of a matrix `Q` along states `r` and `s` on a finite
pseudometric space, defined as
`-(d/dt)|_{t=0⁺} W₁(δ_rᵀ exp(t Q), δ_sᵀ exp(t Q)) / dist r s`. -/
noncomputable def ricciCurvatureCTMC {S : Type*} [Fintype S] [DecidableEq S] [PseudoMetricSpace S]
    (Q : Matrix S S ℝ) (r s : S) : ℝ :=
  -(derivWithin (fun u : ℝ ↦
      wassersteinVec (diracVec r ᵥ* NormedSpace.exp (u • Q))
        (diracVec s ᵥ* NormedSpace.exp (u • Q))) (Set.Ioi 0) 0) / dist r s

theorem ricciCurvatureCTMC_def {S : Type*} [Fintype S] [DecidableEq S] [PseudoMetricSpace S]
    (Q : Matrix S S ℝ) (r s : S) :
    ricciCurvatureCTMC Q r s =
      -(derivWithin (fun u : ℝ ↦
        wassersteinVec (diracVec r ᵥ* NormedSpace.exp (u • Q))
          (diracVec s ᵥ* NormedSpace.exp (u • Q))) (Set.Ioi 0) 0) / dist r s :=
  rfl

/-- Symmetry of `ricciCurvatureCTMC Q r s` in `r` and `s`. -/
theorem ricciCurvatureCTMC_comm {S : Type*} [Fintype S] [DecidableEq S] [PseudoMetricSpace S]
    (Q : Matrix S S ℝ) (r s : S) :
    ricciCurvatureCTMC Q r s = ricciCurvatureCTMC Q s r := by
  simp only [ricciCurvatureCTMC_def, wassersteinVec_comm, dist_comm]

/-- Global minimum coarse Ricci curvature `min_{r ≠ s} ricciCurvatureCTMC Q r s` of a matrix
`Q` on a nontrivial finite metric space. -/
noncomputable def minRicciCurvatureCTMC {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (Q : Matrix S S ℝ) : ℝ :=
  (offDiagPairs S).inf' (offDiagPairs_nonempty S) fun z ↦ ricciCurvatureCTMC Q z.1 z.2

theorem minRicciCurvatureCTMC_def {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (Q : Matrix S S ℝ) :
    minRicciCurvatureCTMC Q =
      (offDiagPairs S).inf' (offDiagPairs_nonempty S) fun z ↦ ricciCurvatureCTMC Q z.1 z.2 :=
  rfl

/-- `minRicciCurvatureCTMC Q ≤ ricciCurvatureCTMC Q r s` for all `r ≠ s`. -/
theorem minRicciCurvatureCTMC_le {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (Q : Matrix S S ℝ) {r s : S} (hrs : r ≠ s) :
    minRicciCurvatureCTMC Q ≤ ricciCurvatureCTMC Q r s :=
  Finset.inf'_le (fun z : S × S ↦ ricciCurvatureCTMC Q z.1 z.2)
    ((mem_offDiagPairs_iff r s).mpr hrs)

/-- Some pair `r ≠ s` attains `ricciCurvatureCTMC Q r s = minRicciCurvatureCTMC Q`. -/
theorem exists_ricciCurvatureCTMC_eq_min {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (Q : Matrix S S ℝ) :
    ∃ r s : S, r ≠ s ∧ ricciCurvatureCTMC Q r s = minRicciCurvatureCTMC Q := by
  obtain ⟨z, hz, hzEq⟩ := Finset.exists_mem_eq_inf' (offDiagPairs_nonempty S)
    (fun z : S × S ↦ ricciCurvatureCTMC Q z.1 z.2)
  exact ⟨z.1, z.2, (mem_offDiagPairs_iff z.1 z.2).mp hz, hzEq.symm⟩

/-- `c ≤ minRicciCurvatureCTMC Q` iff `c ≤ ricciCurvatureCTMC Q r s` for all `r ≠ s`. -/
theorem le_minRicciCurvatureCTMC_iff {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (Q : Matrix S S ℝ) (c : ℝ) :
    c ≤ minRicciCurvatureCTMC Q ↔ ∀ r s : S, r ≠ s → c ≤ ricciCurvatureCTMC Q r s := by
  rw [minRicciCurvatureCTMC_def, Finset.le_inf'_iff]
  constructor
  · intro h r s hrs
    exact h (r, s) ((mem_offDiagPairs_iff r s).mpr hrs)
  · rintro h ⟨r, s⟩ hrs
    exact h r s ((mem_offDiagPairs_iff r s).mp hrs)

end RicciDefinitions

/-! ### 3. Derivative formula and LP characterization -/

section DerivativeAndLP

private lemma hasDerivAt_exp_smul_apply {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) i j) ((NormedSpace.exp (t • Q) * Q) i j) t :=
  HasFDerivAtFilter.of_isLittleOTVS (((Matrix.hasDerivAt_exp_smul Q t).isLittleOTVS.proj i).proj j)

/-- Two-sided derivative of `u ↦ p ᵥ* NormedSpace.exp (u • Q)` at any `t : ℝ`. -/
theorem hasDerivAt_vecMul_exp_smul {S : Type*} [Fintype S] [DecidableEq S] (p : S → ℝ)
    (Q : Matrix S S ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ p ᵥ* NormedSpace.exp (u • Q))
      ((p ᵥ* NormedSpace.exp (t • Q)) ᵥ* Q) t := by
  rw [hasDerivAt_pi]
  intro j
  have hderiv : HasDerivAt (fun u : ℝ ↦ ∑ i : S, p i * NormedSpace.exp (u • Q) i j)
      (∑ i : S, p i * (NormedSpace.exp (t • Q) * Q) i j) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.const_mul (p i) (hasDerivAt_exp_smul_apply Q t i j)
  have hfn : (fun u : ℝ ↦ ∑ i : S, p i * NormedSpace.exp (u • Q) i j) =
      (fun u : ℝ ↦ (p ᵥ* NormedSpace.exp (u • Q)) j) := rfl
  have hval : (∑ i : S, p i * (NormedSpace.exp (t • Q) * Q) i j) =
      ((p ᵥ* NormedSpace.exp (t • Q)) ᵥ* Q) j := by
    rw [Matrix.vecMul_vecMul]
    rfl
  rwa [hfn, hval] at hderiv

/-- At `t = 0`, `u ↦ p ᵥ* NormedSpace.exp (u • Q)` has derivative `p ᵥ* Q`. -/
theorem hasDerivAt_vecMul_exp_smul_zero {S : Type*} [Fintype S] [DecidableEq S] (p : S → ℝ)
    (Q : Matrix S S ℝ) :
    HasDerivAt (fun u : ℝ ↦ p ᵥ* NormedSpace.exp (u • Q)) (p ᵥ* Q) 0 := by
  simpa [zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one] using
    hasDerivAt_vecMul_exp_smul p Q 0

private lemma vecMul_sub_dotProduct_eq {S : Type*} [Fintype S] (p q : S → ℝ) (Q : Matrix S S ℝ)
    (f : S → ℝ) :
    (p ᵥ* Q - q ᵥ* Q) ⬝ᵥ f = (p - q) ⬝ᵥ (Q *ᵥ f) := by
  rw [← Matrix.sub_vecMul, Matrix.dotProduct_mulVec]

/-- Right-derivative existence and value on `(0, ∞)` at `0`: for probability distributions `p, q`
on a nonempty finite pseudometric space and a Markov generator `Q`, the map
`u ↦ wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q))` has right
derivative `optimalPotentialsDerivSup p q (p ᵥ* Q) (q ᵥ* Q)` at `0`. -/
theorem hasDerivWithinAt_wassersteinVec_exp_smul {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [PseudoMetricSpace S] {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    HasDerivWithinAt
      (fun u : ℝ ↦
        wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)))
      (optimalPotentialsDerivSup p q (p ᵥ* Q) (q ᵥ* Q)) (Set.Ioi 0) 0 := by
  have hdp : HasDerivWithinAt (fun u : ℝ ↦ p ᵥ* NormedSpace.exp (u • Q))
      (p ᵥ* Q) (Set.Ioi 0) 0 :=
    (hasDerivAt_vecMul_exp_smul_zero p Q).hasDerivWithinAt
  have hdq : HasDerivWithinAt (fun u : ℝ ↦ q ᵥ* NormedSpace.exp (u • Q))
      (q ᵥ* Q) (Set.Ioi 0) 0 :=
    (hasDerivAt_vecMul_exp_smul_zero q Q).hasDerivWithinAt
  simpa only [zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one] using
    hasDerivWithinAt_wassersteinVec
      (fun u hu ↦ isProbDist_vecMul_exp_smul hp hQ hu)
      (fun u hu ↦ isProbDist_vecMul_exp_smul hq hQ hu) hdp hdq

/-- Right-derivative existence on `[0, ∞)` at `0` for `wassersteinVec` along a CTMC semigroup. -/
theorem hasDerivWithinAt_Ici_wassersteinVec_exp_smul {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [PseudoMetricSpace S] {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    HasDerivWithinAt
      (fun u : ℝ ↦
        wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)))
      (optimalPotentialsDerivSup p q (p ᵥ* Q) (q ᵥ* Q)) (Set.Ici 0) 0 :=
  (hasDerivWithinAt_wassersteinVec_exp_smul hp hq hQ).Ici_of_Ioi

/-- Exact formula for the right derivative at `0` along `(0, ∞)` of
`u ↦ wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q))` for
probability distributions `p, q` and a Markov generator `Q`. -/
theorem derivWithin_wassersteinVec_exp_smul_eq {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [PseudoMetricSpace S] {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    derivWithin
        (fun u : ℝ ↦
          wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)))
        (Set.Ioi 0) 0 =
      optimalPotentialsDerivSup p q (p ᵥ* Q) (q ᵥ* Q) :=
  (hasDerivWithinAt_wassersteinVec_exp_smul hp hq hQ).derivWithin (uniqueDiffWithinAt_Ioi 0)

/-- Upper bound on the right derivative at `0` along `(0, ∞)` of
`u ↦ wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q))`: it is at
most the supremum of `(p ᵥ* Q - q ᵥ* Q) ⬝ᵥ f` over all bounded $1$-Lipschitz potentials `f`. -/
theorem derivWithin_wassersteinVec_exp_smul_le_sSup {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [PseudoMetricSpace S] {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    derivWithin
        (fun u : ℝ ↦
          wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)))
        (Set.Ioi 0) 0 ≤
      sSup {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ (p ᵥ* Q - q ᵥ* Q) ⬝ᵥ f = r} := by
  rw [derivWithin_wassersteinVec_exp_smul_eq hp hq hQ]
  exact optimalPotentialsDerivSup_le_sSup_isBoundedLipPot p q (p ᵥ* Q) (q ᵥ* Q)

/-- Characterization of optimal potentials `M(δ_r, δ_s)`: bounded $1$-Lipschitz potentials
satisfying `f r - f s = dist r s`. -/
theorem mem_optimalPotentials_diracVec_iff {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [PseudoMetricSpace S] (r s : S) (f : S → ℝ) :
    f ∈ optimalPotentials (diracVec r) (diracVec s) ↔ IsBoundedLipPot f ∧ f r - f s = dist r s := by
  have hw : wassersteinVec (diracVec r) (diracVec s) = dist r s := by
    refine le_antisymm ?_ ?_
    · rw [wassersteinVec_eq_sSup_isBoundedLipPot (isProbDist_diracVec r).nonneg
        (isProbDist_diracVec s).nonneg
        ((isProbDist_diracVec r).sum_eq_one.trans (isProbDist_diracVec s).sum_eq_one.symm)]
      refine csSup_le ⟨0, 0, isBoundedLipPot_zero, dotProduct_zero _⟩ ?_
      rintro _ ⟨g, hg, rfl⟩
      rw [diracVec_sub_dotProduct]
      exact (le_abs_self _).trans (hg.isLipOne r s)
    · have hlip : IsLipOne (fun x ↦ dist x s) := isLipOne_dist_left s
      have hle := dotProduct_sub_le_wassersteinVec (isProbDist_diracVec r).nonneg
        (isProbDist_diracVec s).nonneg
        ((isProbDist_diracVec r).sum_eq_one.trans (isProbDist_diracVec s).sum_eq_one.symm) hlip
      rw [diracVec_sub_dotProduct, dist_self, sub_zero] at hle
      exact hle
  rw [mem_optimalPotentials_iff, diracVec_sub_dotProduct, hw]

/-- Objective value set for the linear program characterizing `ricciCurvatureCTMC Q r s`:
values `(Q r - Q s) ⬝ᵥ f` over nonnegative $1$-Lipschitz potentials `f` attaining
`f r - f s = dist r s`. -/
def ricciLPSet {S : Type*} [Fintype S] [PseudoMetricSpace S] (Q : Matrix S S ℝ) (r s : S) :
    Set ℝ :=
  {v : ℝ | ∃ f : S → ℝ, IsWassersteinPrimalLPFeasible f ∧ f r - f s = dist r s ∧
    (Q r - Q s) ⬝ᵥ f = v}

theorem ricciLPSet_def {S : Type*} [Fintype S] [PseudoMetricSpace S] (Q : Matrix S S ℝ) (r s : S) :
    ricciLPSet Q r s =
      {v : ℝ | ∃ f : S → ℝ, IsWassersteinPrimalLPFeasible f ∧ f r - f s = dist r s ∧
        (Q r - Q s) ⬝ᵥ f = v} :=
  rfl

/-- Expression of `ricciCurvatureCTMC Q r s` directly via `optimalPotentialsDerivSup` at
`diracVec r, diracVec s` when `Q` is a Markov generator. -/
theorem ricciCurvatureCTMC_eq_neg_optimalPotentialsDerivSup_div {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [PseudoMetricSpace S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (r s : S) :
    ricciCurvatureCTMC Q r s =
      -(optimalPotentialsDerivSup (diracVec r) (diracVec s) (Q r) (Q s)) / dist r s := by
  rw [ricciCurvatureCTMC_def,
    derivWithin_wassersteinVec_exp_smul_eq (isProbDist_diracVec r) (isProbDist_diracVec s) hQ,
    diracVec_vecMul_eq_row, diracVec_vecMul_eq_row]

private lemma sum_row_sub_row_eq_zero {S : Type*} [Fintype S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (r s : S) :
    ∑ k : S, (Q r - Q s) k = 0 := by
  simp [Pi.sub_apply, Finset.sum_sub_distrib, hQ.row_sum]

/-- Linear programming characterization of CTMC coarse Ricci curvature: for a Markov generator
`Q` on a nonempty finite pseudometric space and any states `r, s : S`, `ricciCurvatureCTMC Q r s`
equals `-sSup (ricciLPSet Q r s) / dist r s`. -/
theorem ricciCurvatureCTMC_eq_neg_sSup_ricciLPSet_div {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [PseudoMetricSpace S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (r s : S) :
    ricciCurvatureCTMC Q r s = -(sSup (ricciLPSet Q r s)) / dist r s := by
  rw [ricciCurvatureCTMC_eq_neg_optimalPotentialsDerivSup_div hQ r s]
  congr 2
  have hne_opt : (optimalPotentials (diracVec r) (diracVec s)).Nonempty :=
    optimalPotentials_nonempty (isProbDist_diracVec r).nonneg (isProbDist_diracVec s).nonneg
      ((isProbDist_diracVec r).sum_eq_one.trans (isProbDist_diracVec s).sum_eq_one.symm)
  obtain ⟨f₀, hf₀⟩ := hne_opt
  have hf₀_lp : IsWassersteinPrimalLPFeasible f₀ :=
    (mem_optimalPotentials_diracVec_iff r s f₀).mp hf₀ |>.1.isWassersteinPrimalLPFeasible
  have hf₀_diff : f₀ r - f₀ s = dist r s :=
    (mem_optimalPotentials_diracVec_iff r s f₀).mp hf₀ |>.2
  have hne_lp : (ricciLPSet Q r s).Nonempty := ⟨(Q r - Q s) ⬝ᵥ f₀, f₀, hf₀_lp, hf₀_diff, rfl⟩
  have hbd_lp : ∀ v ∈ ricciLPSet Q r s,
      v ≤ optimalPotentialsDerivSup (diracVec r) (diracVec s) (Q r) (Q s) := by
    rintro v ⟨f, hf_lp, hdiff, rfl⟩
    obtain ⟨g, hg_pot, hgf⟩ := hf_lp.isLipOne.exists_shift_isBoundedLipPot
    have hg_diff : g r - g s = dist r s := by rw [hgf r s, hdiff]
    have hg_opt : g ∈ optimalPotentials (diracVec r) (diracVec s) :=
      (mem_optimalPotentials_diracVec_iff r s g).mpr ⟨hg_pot, hg_diff⟩
    rw [← dotProduct_eq_of_forall_sub_eq (sum_row_sub_row_eq_zero hQ r s) hgf]
    exact dotProduct_le_optimalPotentialsDerivSup (diracVec r) (diracVec s) (Q r) (Q s) hg_opt
  refine le_antisymm ?_ (csSup_le hne_lp hbd_lp)
  obtain ⟨f₁, hf₁_mem, hf₁_eq⟩ := exists_mem_optimalPotentials_eq_optimalPotentialsDerivSup
    (isProbDist_diracVec r).nonneg (isProbDist_diracVec s).nonneg
    ((isProbDist_diracVec r).sum_eq_one.trans (isProbDist_diracVec s).sum_eq_one.symm)
    (Q r) (Q s)
  obtain ⟨hf₁_pot, hf₁_diff⟩ := (mem_optimalPotentials_diracVec_iff r s f₁).mp hf₁_mem
  rw [← hf₁_eq]
  exact le_csSup ⟨_, hbd_lp⟩ ⟨f₁, hf₁_pot.isWassersteinPrimalLPFeasible, hf₁_diff, rfl⟩

/-- Optimal potential attainment for CTMC coarse Ricci curvature: for a Markov generator `Q` on a
nonempty finite pseudometric space and states `r, s` with `0 < dist r s`, some potential `f`
satisfies `IsBoundedLipPot f`, `IsWassersteinPrimalLPFeasible f`, `f r - f s = dist r s`, and
`(Q r - Q s) ⬝ᵥ f = -(dist r s) * ricciCurvatureCTMC Q r s`. -/
theorem exists_isWassersteinPrimalLPFeasible_ricciCurvatureCTMC_eq {S : Type*} [Fintype S]
    [Nonempty S] [DecidableEq S] [PseudoMetricSpace S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {r s : S} (hrs : 0 < dist r s) :
    ∃ f : S → ℝ, IsBoundedLipPot f ∧ IsWassersteinPrimalLPFeasible f ∧
      f r - f s = dist r s ∧ (Q r - Q s) ⬝ᵥ f = -(dist r s) * ricciCurvatureCTMC Q r s := by
  obtain ⟨f, hf_mem, hf_eq⟩ := exists_mem_optimalPotentials_eq_optimalPotentialsDerivSup
    (isProbDist_diracVec r).nonneg (isProbDist_diracVec s).nonneg
    ((isProbDist_diracVec r).sum_eq_one.trans (isProbDist_diracVec s).sum_eq_one.symm)
    (Q r) (Q s)
  obtain ⟨hf_pot, hf_diff⟩ := (mem_optimalPotentials_diracVec_iff r s f).mp hf_mem
  refine ⟨f, hf_pot, hf_pot.isWassersteinPrimalLPFeasible, hf_diff, ?_⟩
  rw [hf_eq, ricciCurvatureCTMC_eq_neg_optimalPotentialsDerivSup_div hQ r s]
  field_simp

/-- For a Markov generator `Q` on a nonempty finite pseudometric space and states `r, s` with
`0 < dist r s`, any $1$-Lipschitz potential `f` satisfying `f r - f s = dist r s` obeys
`(Q r - Q s) ⬝ᵥ f ≤ -(dist r s) * ricciCurvatureCTMC Q r s`. -/
theorem dotProduct_sub_row_le_neg_dist_mul_ricciCurvatureCTMC {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [PseudoMetricSpace S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {r s : S} (hrs : 0 < dist r s) {f : S → ℝ} (hf : IsLipOne f) (hdiff : f r - f s = dist r s) :
    (Q r - Q s) ⬝ᵥ f ≤ -(dist r s) * ricciCurvatureCTMC Q r s := by
  obtain ⟨g, hg_pot, hgf⟩ := hf.exists_shift_isBoundedLipPot
  have hg_opt : g ∈ optimalPotentials (diracVec r) (diracVec s) :=
    (mem_optimalPotentials_diracVec_iff r s g).mpr ⟨hg_pot, by rw [hgf r s, hdiff]⟩
  rw [← dotProduct_eq_of_forall_sub_eq (sum_row_sub_row_eq_zero hQ r s) hgf]
  have hle := dotProduct_le_optimalPotentialsDerivSup (diracVec r) (diracVec s) (Q r) (Q s) hg_opt
  rw [ricciCurvatureCTMC_eq_neg_optimalPotentialsDerivSup_div hQ r s]
  have heq : -(dist r s) *
      (-optimalPotentialsDerivSup (diracVec r) (diracVec s) (Q r) (Q s) / dist r s) =
      optimalPotentialsDerivSup (diracVec r) (diracVec s) (Q r) (Q s) := by
    field_simp
  linarith

end DerivativeAndLP

/-! ### 4. Sharp coupling bound, `minRicciCurvatureCTMC`, and lower bounds -/

section RicciInfAndLowerBounds

/-- Sharp coupling bound: for probability distributions `p, q` on a nonempty finite metric space, a
Markov generator `Q`, and any optimal discrete coupling `γ` attaining `wassersteinVec p q`, the
right derivative at `0` along `(0, ∞)` of
`u ↦ wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q))` is bounded
above by the off-diagonal sum
`∑ r, ∑ s ∈ Finset.univ.erase r, γ r s * dist r s * (-ricciCurvatureCTMC Q r s)`. -/
theorem derivWithin_wassersteinVec_exp_smul_le_sum_ricci {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [MetricSpace S] {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {γ : S → S → ℝ}
    (hγ : MeasureTheory.IsDiscreteCoupling p q γ)
    (hγ_eq : ∑ r, ∑ s, dist r s * γ r s = wassersteinVec p q) :
    derivWithin
        (fun u : ℝ ↦
          wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)))
        (Set.Ioi 0) 0 ≤
      ∑ r : S, ∑ s ∈ Finset.univ.erase r, γ r s * dist r s * (-ricciCurvatureCTMC Q r s) := by
  have hmass : ∑ s, p s = ∑ s, q s := hp.sum_eq_one.trans hq.sum_eq_one.symm
  rw [derivWithin_wassersteinVec_exp_smul_eq hp hq hQ]
  obtain ⟨f, hf_mem, hf_deriv⟩ :=
    exists_mem_optimalPotentials_eq_optimalPotentialsDerivSup hp.nonneg hq.nonneg hmass
      (p ᵥ* Q) (q ᵥ* Q)
  obtain ⟨hf_pot, hf_val⟩ := (mem_optimalPotentials_iff).mp hf_mem
  rw [← hf_deriv, vecMul_sub_dotProduct_eq]
  have hdiff_sum : (p - q) ⬝ᵥ (Q *ᵥ f) =
      ∑ r : S, ∑ s ∈ Finset.univ.erase r, γ r s * ((Q r - Q s) ⬝ᵥ f) := by
    have hp_sum : ∑ r, p r * (Q *ᵥ f) r = ∑ r, ∑ s, γ r s * (Q *ᵥ f) r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← hγ.sum_snd r, Finset.sum_mul]
    have hq_sum : ∑ s, q s * (Q *ᵥ f) s = ∑ r, ∑ s, γ r s * (Q *ᵥ f) s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← hγ.sum_fst s, Finset.sum_mul]
    calc
      (p - q) ⬝ᵥ (Q *ᵥ f) = ∑ r, p r * (Q *ᵥ f) r - ∑ s, q s * (Q *ᵥ f) s := by
        rw [sub_dotProduct, dotProduct, dotProduct]
      _ = ∑ r, ∑ s, γ r s * ((Q r - Q s) ⬝ᵥ f) := by
        rw [hp_sum, hq_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [sub_dotProduct, ← mul_sub]
        rfl
      _ = ∑ r, ∑ s ∈ Finset.univ.erase r, γ r s * ((Q r - Q s) ⬝ᵥ f) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), sub_self, zero_dotProduct,
          mul_zero, zero_add]
  rw [hdiff_sum]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
  have hrs : r ≠ s := (Finset.mem_erase.mp hs).1.symm
  by_cases hpos : 0 < γ r s
  · have hcs : f r - f s = dist r s :=
      wasserstein_complementary_slackness hγ hf_pot.isLipOne hγ_eq hf_val hpos
    have hle := dotProduct_sub_row_le_neg_dist_mul_ricciCurvatureCTMC hQ (dist_pos.mpr hrs)
      hf_pot.isLipOne hcs
    calc
      γ r s * ((Q r - Q s) ⬝ᵥ f) ≤ γ r s * (-(dist r s) * ricciCurvatureCTMC Q r s) :=
        mul_le_mul_of_nonneg_left hle hpos.le
      _ = γ r s * dist r s * (-ricciCurvatureCTMC Q r s) := by ring
  · have hzero : γ r s = 0 := le_antisymm (not_lt.mp hpos) (hγ.nonneg r s)
    simp [hzero]

/-- Infimum Ricci curvature bound: for probability distributions `p, q` and a Markov generator `Q`
on a nontrivial finite metric space, the right derivative at `0` along `(0, ∞)` of
`u ↦ wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q))` is at most
`-(minRicciCurvatureCTMC Q) * wassersteinVec p q`. -/
theorem derivWithin_wassersteinVec_exp_smul_le_neg_minRicciCurvatureCTMC {S : Type*} [Fintype S]
    [Nontrivial S] [DecidableEq S] [MetricSpace S] {p q : S → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    derivWithin
        (fun u : ℝ ↦
          wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)))
        (Set.Ioi 0) 0 ≤
      -(minRicciCurvatureCTMC Q) * wassersteinVec p q := by
  obtain ⟨γ, hγ, hγ_eq⟩ := exists_isDiscreteCoupling_wassersteinVec_eq hp.nonneg hq.nonneg
    (hp.sum_eq_one.trans hq.sum_eq_one.symm)
  refine (derivWithin_wassersteinVec_exp_smul_le_sum_ricci hp hq hQ hγ hγ_eq).trans ?_
  calc
    ∑ r : S, ∑ s ∈ Finset.univ.erase r, γ r s * dist r s * (-ricciCurvatureCTMC Q r s)
        ≤ ∑ r : S, ∑ s ∈ Finset.univ.erase r,
            γ r s * dist r s * (-(minRicciCurvatureCTMC Q)) := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
          have hrs : r ≠ s := (Finset.mem_erase.mp hs).1.symm
          exact mul_le_mul_of_nonneg_left (neg_le_neg (minRicciCurvatureCTMC_le Q hrs))
            (mul_nonneg (hγ.nonneg r s) dist_nonneg)
    _ = ∑ r : S, ∑ s : S, γ r s * dist r s * (-(minRicciCurvatureCTMC Q)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), dist_self, mul_zero,
            zero_mul, zero_add]
    _ = -(minRicciCurvatureCTMC Q) * ∑ r : S, ∑ s : S, dist r s * γ r s := by
          simp_rw [← Finset.sum_mul]
          rw [mul_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    _ = -(minRicciCurvatureCTMC Q) * wassersteinVec p q := by rw [hγ_eq]

/-- Pairwise computable Ricci curvature lower bound on a finite pseudometric space:
`-(min (Q r ⬝ᵥ dist r) (Q r ⬝ᵥ dist s) + min (Q s ⬝ᵥ dist s) (Q s ⬝ᵥ dist r)) / dist r s`. -/
noncomputable def ricciLowerBoundEntry {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (Q : Matrix S S ℝ) (r s : S) : ℝ :=
  -(min (Q r ⬝ᵥ fun k ↦ dist r k) (Q r ⬝ᵥ fun k ↦ dist s k) +
      min (Q s ⬝ᵥ fun k ↦ dist s k) (Q s ⬝ᵥ fun k ↦ dist r k)) /
    dist r s

theorem ricciLowerBoundEntry_def {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (Q : Matrix S S ℝ) (r s : S) :
    ricciLowerBoundEntry Q r s =
      -(min (Q r ⬝ᵥ fun k ↦ dist r k) (Q r ⬝ᵥ fun k ↦ dist s k) +
          min (Q s ⬝ᵥ fun k ↦ dist s k) (Q s ⬝ᵥ fun k ↦ dist r k)) /
        dist r s :=
  rfl

/-- Symmetry of `ricciLowerBoundEntry Q r s` in `r` and `s`. -/
theorem ricciLowerBoundEntry_comm {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (Q : Matrix S S ℝ) (r s : S) :
    ricciLowerBoundEntry Q r s = ricciLowerBoundEntry Q s r := by
  simp only [ricciLowerBoundEntry_def, dist_comm r s]
  rw [min_comm (Q r ⬝ᵥ fun k ↦ dist r k) (Q r ⬝ᵥ fun k ↦ dist s k),
    min_comm (Q s ⬝ᵥ fun k ↦ dist s k) (Q s ⬝ᵥ fun k ↦ dist r k),
    add_comm]

private lemma row_sub_row_dotProduct_le_of_isLipOne {S : Type*} [Fintype S]
    [PseudoMetricSpace S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {r s rTilde sTilde : S}
    {f : S → ℝ} (hf : IsLipOne f) :
    (Q r - Q s) ⬝ᵥ f ≤
      (Q r ⬝ᵥ fun k ↦ dist rTilde k) + (Q s ⬝ᵥ fun k ↦ dist sTilde k) +
        Q r r * (f r - f rTilde - dist rTilde r) +
        Q s s * (f sTilde - f s - dist sTilde s) := by
  classical
  have hr_sum : ∑ k : S, Q r k * f rTilde = 0 := by
    rw [← Finset.sum_mul, hQ.row_sum r, zero_mul]
  have hs_sum : ∑ k : S, Q s k * f sTilde = 0 := by
    rw [← Finset.sum_mul, hQ.row_sum s, zero_mul]
  have hrewrite : (Q r - Q s) ⬝ᵥ f =
      ∑ k : S, Q r k * (f k - f rTilde) + ∑ k : S, Q s k * (f sTilde - f k) := by
    rw [sub_dotProduct, dotProduct, dotProduct]
    have h1 : ∑ k, Q r k * (f k - f rTilde) = ∑ k, Q r k * f k := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hr_sum, sub_zero]
    have h2 : ∑ k, Q s k * (f sTilde - f k) = -∑ k, Q s k * f k := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hs_sum, zero_sub]
    linarith
  have h1_le : ∑ k : S, Q r k * (f k - f rTilde) ≤
      (Q r ⬝ᵥ fun k ↦ dist rTilde k) + Q r r * (f r - f rTilde - dist rTilde r) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hoff : ∑ k ∈ Finset.univ.erase r, Q r k * (f k - f rTilde) ≤
        ∑ k ∈ Finset.univ.erase r, Q r k * dist rTilde k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkr : r ≠ k := (Finset.mem_erase.mp hk).1.symm
      exact mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans ((hf k rTilde).trans_eq (dist_comm k rTilde))) (hQ.offDiag hkr)
    have hr_dot : (Q r ⬝ᵥ fun k ↦ dist rTilde k) =
        Q r r * dist rTilde r + ∑ k ∈ Finset.univ.erase r, Q r k * dist rTilde k := by
      rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    linarith
  have h2_le : ∑ k : S, Q s k * (f sTilde - f k) ≤
      (Q s ⬝ᵥ fun k ↦ dist sTilde k) + Q s s * (f sTilde - f s - dist sTilde s) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
    have hoff : ∑ k ∈ Finset.univ.erase s, Q s k * (f sTilde - f k) ≤
        ∑ k ∈ Finset.univ.erase s, Q s k * dist sTilde k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hks : s ≠ k := (Finset.mem_erase.mp hk).1.symm
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf sTilde k)) (hQ.offDiag hks)
    have hs_dot : (Q s ⬝ᵥ fun k ↦ dist sTilde k) =
        Q s s * dist sTilde s + ∑ k ∈ Finset.univ.erase s, Q s k * dist sTilde k := by
      rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
    linarith
  linarith

/-- Pairwise curvature lower bound: `ricciLowerBoundEntry Q r s ≤ ricciCurvatureCTMC Q r s` for
every Markov generator `Q` on a nonempty finite pseudometric space and states `r, s` with
`0 < dist r s`. -/
theorem ricciLowerBoundEntry_le_ricciCurvatureCTMC {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [PseudoMetricSpace S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {r s : S} (hrs : 0 < dist r s) :
    ricciLowerBoundEntry Q r s ≤ ricciCurvatureCTMC Q r s := by
  obtain ⟨f, hf_pot, _, hdiff, hfeq⟩ :=
    exists_isWassersteinPrimalLPFeasible_ricciCurvatureCTMC_eq hQ hrs
  have h_all : ∀ rTilde ∈ ({r, s} : Set S), ∀ sTilde ∈ ({r, s} : Set S),
      (Q r - Q s) ⬝ᵥ f ≤ (Q r ⬝ᵥ fun k ↦ dist rTilde k) + (Q s ⬝ᵥ fun k ↦ dist sTilde k) := by
    intro rTilde hrTilde sTilde hsTilde
    have hr0 : f r - f rTilde - dist rTilde r = 0 := by
      rcases hrTilde with rfl | rfl
      · simp [dist_self]
      · rw [dist_comm, hdiff, sub_self]
    have hs0 : f sTilde - f s - dist sTilde s = 0 := by
      rcases hsTilde with rfl | rfl
      · rw [hdiff, sub_self]
      · simp [dist_self]
    have hle := row_sub_row_dotProduct_le_of_isLipOne hQ (r := r) (s := s)
      (rTilde := rTilde) (sTilde := sTilde) hf_pot.isLipOne
    rw [hr0, hs0, mul_zero, mul_zero, add_zero, add_zero] at hle
    exact hle
  have h11 := h_all r (Or.inl rfl) s (Or.inr rfl)
  have h12 := h_all r (Or.inl rfl) r (Or.inl rfl)
  have h21 := h_all s (Or.inr rfl) s (Or.inr rfl)
  have h22 := h_all s (Or.inr rfl) r (Or.inl rfl)
  have hmin : (Q r - Q s) ⬝ᵥ f ≤
      min (Q r ⬝ᵥ fun k ↦ dist r k) (Q r ⬝ᵥ fun k ↦ dist s k) +
        min (Q s ⬝ᵥ fun k ↦ dist s k) (Q s ⬝ᵥ fun k ↦ dist r k) := by
    rcases le_total (Q r ⬝ᵥ fun k ↦ dist r k) (Q r ⬝ᵥ fun k ↦ dist s k) with hmr | hmr <;>
      rcases le_total (Q s ⬝ᵥ fun k ↦ dist s k) (Q s ⬝ᵥ fun k ↦ dist r k) with hms | hms
    · rw [min_eq_left hmr, min_eq_left hms]; exact h11
    · rw [min_eq_left hmr, min_eq_right hms]; exact h12
    · rw [min_eq_right hmr, min_eq_left hms]; exact h21
    · rw [min_eq_right hmr, min_eq_right hms]; exact h22
  rw [hfeq] at hmin
  rw [ricciLowerBoundEntry_def, div_le_iff₀ hrs]
  linarith

/-- Global minimum of the pairwise curvature lower bound,
`min_{r ≠ s} ricciLowerBoundEntry Q r s`, on a nontrivial finite metric space. -/
noncomputable def minRicciLowerBound {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (Q : Matrix S S ℝ) : ℝ :=
  (offDiagPairs S).inf' (offDiagPairs_nonempty S) fun z ↦ ricciLowerBoundEntry Q z.1 z.2

theorem minRicciLowerBound_def {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (Q : Matrix S S ℝ) :
    minRicciLowerBound Q =
      (offDiagPairs S).inf' (offDiagPairs_nonempty S) fun z ↦ ricciLowerBoundEntry Q z.1 z.2 :=
  rfl

/-- `minRicciLowerBound Q ≤ ricciLowerBoundEntry Q r s` for all `r ≠ s`. -/
theorem minRicciLowerBound_le {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (Q : Matrix S S ℝ) {r s : S} (hrs : r ≠ s) :
    minRicciLowerBound Q ≤ ricciLowerBoundEntry Q r s :=
  Finset.inf'_le (fun z : S × S ↦ ricciLowerBoundEntry Q z.1 z.2)
    ((mem_offDiagPairs_iff r s).mpr hrs)

/-- Ordering between the lower bound and exact curvature: for a Markov generator `Q` on a
nontrivial finite metric space, `minRicciLowerBound Q ≤ minRicciCurvatureCTMC Q`. -/
theorem minRicciLowerBound_le_minRicciCurvatureCTMC {S : Type*} [Fintype S] [Nontrivial S]
    [DecidableEq S] [MetricSpace S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    minRicciLowerBound Q ≤ minRicciCurvatureCTMC Q := by
  rw [minRicciCurvatureCTMC_def, Finset.le_inf'_iff]
  rintro ⟨r, s⟩ hrs
  have hne : r ≠ s := (mem_offDiagPairs_iff r s).mp hrs
  exact (minRicciLowerBound_le Q hne).trans
    (ricciLowerBoundEntry_le_ricciCurvatureCTMC hQ (dist_pos.mpr hne))

/-- Linear growth constant `max 0 (-min_{r ≠ s} dist r s * ricciLowerBoundEntry Q r s)` on a
nontrivial finite metric space. -/
noncomputable def linearRicciUpperBound {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (Q : Matrix S S ℝ) : ℝ :=
  max 0 (-((offDiagPairs S).inf' (offDiagPairs_nonempty S) fun z ↦
    dist z.1 z.2 * ricciLowerBoundEntry Q z.1 z.2))

theorem linearRicciUpperBound_def {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (Q : Matrix S S ℝ) :
    linearRicciUpperBound Q =
      max 0 (-((offDiagPairs S).inf' (offDiagPairs_nonempty S) fun z ↦
        dist z.1 z.2 * ricciLowerBoundEntry Q z.1 z.2)) :=
  rfl

/-- `linearRicciUpperBound Q` is always nonnegative. -/
theorem linearRicciUpperBound_nonneg {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (Q : Matrix S S ℝ) : 0 ≤ linearRicciUpperBound Q :=
  le_max_left 0 _

/-- For every `r ≠ s`, `-(dist r s * ricciLowerBoundEntry Q r s) ≤ linearRicciUpperBound Q`. -/
theorem neg_dist_mul_ricciLowerBoundEntry_le_linearRicciUpperBound {S : Type*} [Fintype S]
    [Nontrivial S] [DecidableEq S] [MetricSpace S] (Q : Matrix S S ℝ) {r s : S} (hrs : r ≠ s) :
    -(dist r s * ricciLowerBoundEntry Q r s) ≤ linearRicciUpperBound Q := by
  have hle : (offDiagPairs S).inf' (offDiagPairs_nonempty S)
      (fun z ↦ dist z.1 z.2 * ricciLowerBoundEntry Q z.1 z.2) ≤
      dist r s * ricciLowerBoundEntry Q r s :=
    Finset.inf'_le (fun z : S × S ↦ dist z.1 z.2 * ricciLowerBoundEntry Q z.1 z.2)
      ((mem_offDiagPairs_iff r s).mpr hrs)
  exact (neg_le_neg hle).trans (le_max_right 0 _)

/-- Infimum lower-bound derivative estimate: for probability distributions `p, q` and a Markov
generator `Q` on a nontrivial finite metric space, the right derivative at `0` along `(0, ∞)` of
`u ↦ wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q))` is at most
`-(minRicciLowerBound Q) * wassersteinVec p q`. -/
theorem derivWithin_wassersteinVec_exp_smul_le_neg_minRicciLowerBound {S : Type*} [Fintype S]
    [Nontrivial S] [DecidableEq S] [MetricSpace S] {p q : S → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    derivWithin
        (fun u : ℝ ↦
          wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)))
        (Set.Ioi 0) 0 ≤
      -(minRicciLowerBound Q) * wassersteinVec p q := by
  refine (derivWithin_wassersteinVec_exp_smul_le_neg_minRicciCurvatureCTMC hp hq hQ).trans ?_
  exact mul_le_mul_of_nonneg_right (neg_le_neg (minRicciLowerBound_le_minRicciCurvatureCTMC hQ))
    (wassersteinVec_nonneg p q)

/-- Linear-growth derivative bound: for probability distributions `p, q` and a Markov generator `Q`
on a nontrivial finite metric space, the right derivative at `0` along `(0, ∞)` of
`u ↦ wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q))` is at most
`linearRicciUpperBound Q`. -/
theorem derivWithin_wassersteinVec_exp_smul_le_linearRicciUpperBound {S : Type*} [Fintype S]
    [Nontrivial S] [DecidableEq S] [MetricSpace S] {p q : S → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    derivWithin
        (fun u : ℝ ↦
          wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)))
        (Set.Ioi 0) 0 ≤
      linearRicciUpperBound Q := by
  obtain ⟨γ, hγ, hγ_eq⟩ := exists_isDiscreteCoupling_wassersteinVec_eq hp.nonneg hq.nonneg
    (hp.sum_eq_one.trans hq.sum_eq_one.symm)
  refine (derivWithin_wassersteinVec_exp_smul_le_sum_ricci hp hq hQ hγ hγ_eq).trans ?_
  have h1 : ∑ r : S, ∑ s ∈ Finset.univ.erase r, γ r s * dist r s * (-ricciCurvatureCTMC Q r s) ≤
      ∑ r : S, ∑ s ∈ Finset.univ.erase r, γ r s * linearRicciUpperBound Q := by
    refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
    have hrs : r ≠ s := (Finset.mem_erase.mp hs).1.symm
    have hdpos : 0 < dist r s := dist_pos.mpr hrs
    have hcurv : dist r s * (-ricciCurvatureCTMC Q r s) ≤
        -(dist r s * ricciLowerBoundEntry Q r s) := by
      have hle := ricciLowerBoundEntry_le_ricciCurvatureCTMC hQ hdpos
      nlinarith
    have hbound : dist r s * (-ricciCurvatureCTMC Q r s) ≤ linearRicciUpperBound Q :=
      hcurv.trans (neg_dist_mul_ricciLowerBoundEntry_le_linearRicciUpperBound Q hrs)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (hγ.nonneg r s)
  have h2 : ∑ r : S, ∑ s ∈ Finset.univ.erase r, γ r s * linearRicciUpperBound Q =
      (∑ r : S, ∑ s ∈ Finset.univ.erase r, γ r s) * linearRicciUpperBound Q := by
    simp_rw [← Finset.sum_mul]
  have h3 : ∑ r : S, ∑ s ∈ Finset.univ.erase r, γ r s ≤ 1 := by
    calc
      ∑ r : S, ∑ s ∈ Finset.univ.erase r, γ r s ≤ ∑ r : S, ∑ s : S, γ r s :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset r Finset.univ) fun s _ _ ↦ hγ.nonneg r s
      _ = 1 := hγ.sum_sum_eq_sum_left.trans hp.sum_eq_one
  refine h1.trans (h2.symm ▸ ?_)
  exact mul_le_of_le_one_left (linearRicciUpperBound_nonneg Q) h3

end RicciInfAndLowerBounds

/-! ### 5. Discrete-metric specialization -/

section DiscreteMetric

/-- Discrete-metric formula: for a Markov generator `Q` on a finite pseudometric space with the
discrete metric (`r ≠ s → dist r s = 1`) and any `r ≠ s`,
`ricciLowerBoundEntry Q r s = Q r s + Q s r`. -/
theorem ricciLowerBoundEntry_eq_add_of_discrete {S : Type*} [Fintype S]
    [PseudoMetricSpace S] (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1) {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {r s : S} (hrs : r ≠ s) :
    ricciLowerBoundEntry Q r s = Q r s + Q s r := by
  classical
  have hdot : ∀ a b : S, (Q a ⬝ᵥ fun k ↦ dist b k) = -Q a b := fun a b ↦ by
    have hsum : Q a b + ∑ k ∈ Finset.univ.erase b, Q a k = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      exact hQ.row_sum a
    calc
      (Q a ⬝ᵥ fun k ↦ dist b k) = Q a b * dist b b +
          ∑ k ∈ Finset.univ.erase b, Q a k * dist b k := by
        rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      _ = ∑ k ∈ Finset.univ.erase b, Q a k := by
        rw [dist_self, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hdisc (Finset.ne_of_mem_erase hk).symm, mul_one]
      _ = -Q a b := by linarith
  rw [ricciLowerBoundEntry_def, hdot r r, hdot r s, hdot s s, hdot s r, hdisc hrs, div_one]
  have hrr_nn : 0 ≤ -Q r r := neg_nonneg.mpr (hQ.diag_nonpos r)
  have hrs_np : -Q r s ≤ 0 := neg_nonpos.mpr (hQ.offDiag hrs)
  have hss_nn : 0 ≤ -Q s s := neg_nonneg.mpr (hQ.diag_nonpos s)
  have hsr_np : -Q s r ≤ 0 := neg_nonpos.mpr (hQ.offDiag hrs.symm)
  rw [min_eq_right (hrs_np.trans hrr_nn), min_eq_right (hsr_np.trans hss_nn)]
  ring

/-- Under the discrete metric on a nontrivial finite metric space, every Markov generator `Q`
satisfies `0 ≤ minRicciLowerBound Q`. -/
theorem minRicciLowerBound_nonneg_of_discrete {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    [MetricSpace S] (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1) {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) : 0 ≤ minRicciLowerBound Q := by
  rw [minRicciLowerBound_def, Finset.le_inf'_iff]
  rintro ⟨r, s⟩ hrs
  have hne : r ≠ s := (mem_offDiagPairs_iff r s).mp hrs
  rw [ricciLowerBoundEntry_eq_add_of_discrete hdisc hQ hne]
  exact add_nonneg (hQ.offDiag hne) (hQ.offDiag hne.symm)

/-- Under the discrete metric on a nontrivial finite metric space, every Markov generator `Q`
satisfies `0 ≤ minRicciCurvatureCTMC Q`. -/
theorem minRicciCurvatureCTMC_nonneg_of_discrete {S : Type*} [Fintype S] [Nontrivial S]
    [DecidableEq S] [MetricSpace S] (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1) {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) : 0 ≤ minRicciCurvatureCTMC Q :=
  (minRicciLowerBound_nonneg_of_discrete hdisc hQ).trans
    (minRicciLowerBound_le_minRicciCurvatureCTMC hQ)

/-- Under the discrete metric on a nontrivial finite metric space, every Markov generator `Q`
satisfies `linearRicciUpperBound Q = 0`. -/
theorem linearRicciUpperBound_eq_zero_of_discrete {S : Type*} [Fintype S] [Nontrivial S]
    [DecidableEq S] [MetricSpace S] (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1) {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) : linearRicciUpperBound Q = 0 := by
  rw [linearRicciUpperBound_def, max_eq_left_iff, neg_nonpos, Finset.le_inf'_iff]
  rintro ⟨r, s⟩ hrs
  have hne : r ≠ s := (mem_offDiagPairs_iff r s).mp hrs
  rw [hdisc hne, one_mul, ricciLowerBoundEntry_eq_add_of_discrete hdisc hQ hne]
  exact add_nonneg (hQ.offDiag hne) (hQ.offDiag hne.symm)

/-- Discrete-metric monotonicity: for probability distributions `p, q` and a Markov generator `Q`
on a nonempty finite pseudometric space with the discrete metric (`r ≠ s → dist r s = 1`), the
right derivative at `0` along `(0, ∞)` of
`u ↦ wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q))` is
nonpositive. -/
theorem derivWithin_wassersteinVec_exp_smul_nonpos_of_discrete {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [PseudoMetricSpace S] (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1)
    {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) :
    derivWithin
        (fun u : ℝ ↦
          wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)))
        (Set.Ioi 0) 0 ≤
      0 := by
  have hderiv := hasDerivWithinAt_wassersteinVec_exp_smul hp hq hQ
  have hslope : Tendsto
      (slope (fun u : ℝ ↦ wassersteinVec (p ᵥ* NormedSpace.exp (u • Q))
        (q ᵥ* NormedSpace.exp (u • Q))) 0)
      (𝓝[>] 0) (𝓝 (optimalPotentialsDerivSup p q (p ᵥ* Q) (q ᵥ* Q))) :=
    (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp hderiv
  rw [derivWithin_wassersteinVec_exp_smul_eq hp hq hQ]
  refine le_of_tendsto hslope (eventually_nhdsWithin_of_forall fun u (hu : (0 : ℝ) < u) ↦ ?_)
  have hpu := isProbDist_vecMul_exp_smul hp hQ hu.le
  have hqu := isProbDist_vecMul_exp_smul hq hQ hu.le
  have hWu : wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)) =
      tvDistVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)) :=
    wassersteinVec_eq_tvDistVec_of_discrete hdisc hpu.nonneg hqu.nonneg
      (hpu.sum_eq_one.trans hqu.sum_eq_one.symm)
  have hW0 : wassersteinVec (p ᵥ* NormedSpace.exp ((0 : ℝ) • Q))
      (q ᵥ* NormedSpace.exp ((0 : ℝ) • Q)) = tvDistVec p q := by
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one]
    exact wassersteinVec_eq_tvDistVec_of_discrete hdisc hp.nonneg hq.nonneg
      (hp.sum_eq_one.trans hq.sum_eq_one.symm)
  have htv : tvDistVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)) ≤
      tvDistVec p q := by
    simp only [tvDistVec_apply]
    exact mul_le_mul_of_nonneg_left
      (Matrix.sum_abs_vecMul_exp_smul_sub_le hQ hu.le p q) (by norm_num)
  rw [slope_def_field, sub_zero, hWu, hW0]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htv) hu.le

end DiscreteMetric

end Papers.arxiv_2512_16634
