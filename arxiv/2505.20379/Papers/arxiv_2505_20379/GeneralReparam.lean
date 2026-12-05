module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliran Sherzer, Yehezkel Resheff, Miklos
   Telek, "An Unconstrained Optimization Approach to Moment Fitting with Phase Type
   Distributions", arXiv:2505.20379, https://arxiv.org/abs/2505.20379. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2505_20379.PhaseTypeTransformations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# General Unconstrained Phase-Type Re-parametrization and Optimization Reduction

This module formalizes the general softmax-diagonal re-parametrization $\pi$ for continuous-time
Markovian phase-type ($\mathrm{PH}(n)$) distributions, its explicit right-inverse and exact image
characterization, boundary closure density, smoothness and local extremum pullback properties,
unconstrained moment-fitting infimum equivalence, and general differentiable property-matching
objectives under standard Lean axioms.

## Main declarations

- **General parameter domain and mapping $\pi$**:
  `generalParamDomain`, `mem_generalParamDomain_iff`, `isOpen_generalParamDomain`,
  `dense_generalParamDomain`, `matrixSoftmax`, `matrixSoftmax_apply`, `piAlpha`, `piT`, `piMap`,
  `piAlpha_pos`, `isProbVec_piAlpha`, `piT_apply_self`, `piT_apply_of_ne`, `sum_piT_row`,
  `sum_piT_row_neg`, `isSubgenerator_piT`, `det_piT_ne_zero`.
- **Right-inverse, exact image theorem, counterexamples, and closure density**:
  `piRightInv`, `IsInteriorMarkovianPH.piRightInv_mem_generalParamDomain`,
  `IsInteriorMarkovianPH.piMap_piRightInv`, `image_piMap_generalParamDomain`,
  `isPositiveMarkovianPH_of_mem_image_piMap`, `isMarkovianPH_of_mem_image_piMap`,
  `zeroRowSumCounterexampleAlpha`, `zeroRowSumCounterexampleT`,
  `isPositiveMarkovianPH_zeroRowSumCounterexample`, `zeroRowSumCounterexample_notMem_image_piMap`,
  `piRightInv_unshifted_diag_neg_fin_two`, `setOf_isMarkovianPH_fin_zero_eq_empty`,
  `IsMarkovianPH.mem_closure_image_piMap`, `tendsto_softmax_three_boundary`.
- **Smoothness and local extremum correspondence**:
  `contDiff_matrixSoftmax`, `contDiff_piAlpha`, `contDiff_piT`, `contDiff_piMap`,
  `differentiable_piMap`, `differentiableAt_comp_piMap`, `differentiableOn_comp_piMap`,
  `IsLocalMinOn.comp_piMap`, `IsLocalMaxOn.comp_piMap`, `IsLocalExtrOn.comp_piMap`,
  `shiftAlphaParam`, `IsInteriorMarkovianPH.infinite_preimage_generalParamDomain`,
  `IsInteriorMarkovianPH.infinite_isLocalMin_comp_piMap`,
  `IsInteriorMarkovianPH.infinite_isLocalExtr_comp_piMap`,
  `exists_spurious_boundary_max_comp_piMap_fin_one`.
- **Matrix-inverse smoothness, moment loss equivalence, and general property fitting**:
  `contDiffAt_matrix_inv`, `contDiffAt_phMatrixMoment`, `contDiffAt_momentFitLoss`,
  `differentiableAt_momentFitLoss`, `unconstrainedGeneralMomentLoss`,
  `contDiffOn_unconstrainedGeneralMomentLoss`, `differentiableOn_unconstrainedGeneralMomentLoss`,
  `sInf_unconstrainedGeneralMomentLoss_eq`, `generalPropertyLoss`,
  `unconstrainedGeneralPropertyLoss`, `generalPropertyLoss_phMatrixMoment`,
  `unconstrainedGeneralPropertyLoss_phMatrixMoment`,
  `differentiableOn_unconstrainedGeneralPropertyLoss`, `sInf_unconstrainedGeneralPropertyLoss_eq`.

## Source correspondence

- `arxiv.tex` (`arXiv:2505.20379v1`):
  - Section 4.1 (`\label{sec:general_representation}`, lines 361–435):
    `\label{eq:general-re-parmetrization}`, `\label{eq:parametrization-map}`, Proposition 1,
    boundary approximation, Corollaries 1–2, and `\label{eq:opt-unconstrained-genral}`.
  - Section 4.4 (`\label{sec:beyond_moms}`, lines 670–694):
    `\label{eq:opt-general-f-naive}` and `\label{eq:opt-general-f-params-pi}`.
-/

@[expose] public section

open Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2505_20379

/-! ### 1. General Re-parametrization Domain and Mapping $\pi$ -/

section Mapping

/-- The **general phase-type re-parametrization domain**
$\mathbb{R}^n \times (\mathbb{R} \setminus \{0\})^n \times \mathbb{R}^{n \times n}$. -/
def generalParamDomain (n : ℕ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  {p | ∀ i, p.2.1 i ≠ 0}

/-- Definitional expansion of `generalParamDomain`. -/
theorem generalParamDomain_def (n : ℕ) : generalParamDomain n = {p | ∀ i, p.2.1 i ≠ 0} := rfl

/-- Membership characterization for `generalParamDomain n`. -/
@[simp, grind =]
theorem mem_generalParamDomain_iff {n : ℕ}
    {p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} :
    p ∈ generalParamDomain n ↔ ∀ i, p.2.1 i ≠ 0 := Iff.rfl

/-- The canonical basepoint `(0, onesVec n, 0)` belongs to `generalParamDomain n`. -/
theorem zero_onesVec_zero_mem_generalParamDomain (n : ℕ) :
    ((0 : Fin n → ℝ), onesVec n, (0 : Matrix (Fin n) (Fin n) ℝ)) ∈ generalParamDomain n := by
  simp

/-- `generalParamDomain n` is nonempty for every `n : ℕ`. -/
theorem generalParamDomain_nonempty (n : ℕ) : (generalParamDomain n).Nonempty :=
  ⟨(0, onesVec n, 0), zero_onesVec_zero_mem_generalParamDomain n⟩

/-- `generalParamDomain n` is open in `(Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ`. -/
theorem isOpen_generalParamDomain (n : ℕ) : IsOpen (generalParamDomain n) := by
  have h_eq : generalParamDomain n =
      ⋂ i : Fin n, {p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | p.2.1 i ≠ 0} := by
    ext p; simp
  rw [h_eq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_ne_fun ((continuous_apply i).comp (continuous_fst.comp continuous_snd)) continuous_const

/-- `generalParamDomain n` is dense in `(Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ`. -/
theorem dense_generalParamDomain (n : ℕ) : Dense (generalParamDomain n) := by
  intro p
  let u : ℕ → (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ := fun k ↦
    (p.1, (fun i ↦ if p.2.1 i = 0 then ((k : ℝ) + 1)⁻¹ else p.2.1 i), p.2.2)
  have hu_mem : ∀ k : ℕ, u k ∈ generalParamDomain n := by
    intro k i
    dsimp [u]
    split_ifs with h0
    · positivity
    · exact h0
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu_lim : Tendsto u atTop (𝓝 p) := by
    rcases p with ⟨a, γ, Z⟩
    refine Tendsto.prodMk_nhds tendsto_const_nhds (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    dsimp [u]
    by_cases h0 : γ i = 0
    · simpa [h0] using hinv
    · simp [h0]
  exact mem_closure_of_tendsto hu_lim (Eventually.of_forall hu_mem)

/-- **Row-wise matrix softmax**: applies `(Finset.univ : Finset (Fin n)).softmax` to each row. -/
noncomputable def matrixSoftmax {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (Finset.univ : Finset (Fin n)).softmax (Z i) j

/-- Definitional expansion of `matrixSoftmax`. -/
theorem matrixSoftmax_def {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    matrixSoftmax Z = Matrix.of fun i j ↦ (Finset.univ : Finset (Fin n)).softmax (Z i) j := rfl

/-- Entrywise evaluation of `matrixSoftmax`. -/
@[simp, grind =]
theorem matrixSoftmax_apply {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixSoftmax Z i j = (Finset.univ : Finset (Fin n)).softmax (Z i) j := rfl

/-- Every entry of `matrixSoftmax Z` is strictly positive. -/
theorem matrixSoftmax_pos {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    0 < matrixSoftmax Z i j :=
  Finset.softmax_pos ⟨i, Finset.mem_univ i⟩ (Z i) j

/-- Every row of `matrixSoftmax Z` sums to `1`. -/
@[grind =]
theorem sum_matrixSoftmax_row {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, matrixSoftmax Z i j = 1 :=
  Finset.sum_softmax ⟨i, Finset.mem_univ i⟩ (Z i)

/-- **Initial distribution component $\pi_\alpha(a, \gamma, Z) = \mathrm{softmax}(a)$**. -/
noncomputable def piAlpha {n : ℕ} :
    (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ :=
  fun a _ _ ↦ (Finset.univ : Finset (Fin n)).softmax a

/-- Definitional expansion of `piAlpha`. -/
theorem piAlpha_def {n : ℕ} (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    piAlpha a γ Z = (Finset.univ : Finset (Fin n)).softmax a := rfl

/-- Coordinatewise evaluation of `piAlpha`. -/
@[simp, grind =]
theorem piAlpha_apply {n : ℕ} (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    piAlpha a γ Z i = (Finset.univ : Finset (Fin n)).softmax a i := rfl

/-- Every coordinate of `piAlpha a γ Z` is strictly positive. -/
theorem piAlpha_pos {n : ℕ} (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 < piAlpha a γ Z i :=
  Finset.softmax_pos ⟨i, Finset.mem_univ i⟩ a i

/-- For `0 < n`, `piAlpha a γ Z` is a valid probability vector (`IsProbVec`). -/
theorem isProbVec_piAlpha {n : ℕ} (hn : 0 < n) (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    IsProbVec (piAlpha a γ Z) :=
  isProbVec_iff.mpr ⟨fun i ↦ (piAlpha_pos a γ Z i).le,
    Finset.sum_softmax ⟨⟨0, hn⟩, Finset.mem_univ _⟩ a⟩

/-- **Subgenerator component $\pi_T(a, \gamma, Z)$**:
$\mathrm{diag}(\gamma^2) \cdot (\mathrm{softmax}(Z) - (I_n + \mathrm{softmax}(Z) \circ I_n))$. -/
noncomputable def piT {n : ℕ} :
    (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
  fun _ γ Z ↦
    Matrix.diagonal (fun i ↦ γ i ^ 2) *
      (matrixSoftmax Z - (1 + Matrix.hadamard (matrixSoftmax Z) 1))

/-- Definitional expansion of `piT`. -/
theorem piT_def {n : ℕ} (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    piT a γ Z = Matrix.diagonal (fun i ↦ γ i ^ 2) *
      (matrixSoftmax Z - (1 + Matrix.hadamard (matrixSoftmax Z) 1)) := rfl

/-- **Bundled general phase-type re-parametrization map**
$\pi(a, \gamma, Z) = (\pi_\alpha(a, \gamma, Z), \pi_T(a, \gamma, Z))$. -/
noncomputable def piMap {n : ℕ}
    (p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  (piAlpha p.1 p.2.1 p.2.2, piT p.1 p.2.1 p.2.2)

/-- Definitional expansion of `piMap`. -/
theorem piMap_def {n : ℕ} (p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    piMap p = (piAlpha p.1 p.2.1 p.2.2, piT p.1 p.2.1 p.2.2) := rfl

/-- First projection of `piMap`. -/
@[simp, grind =]
theorem piMap_fst {n : ℕ} (p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    (piMap p).1 = piAlpha p.1 p.2.1 p.2.2 := rfl

/-- Second projection of `piMap`. -/
@[simp, grind =]
theorem piMap_snd {n : ℕ} (p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    (piMap p).2 = piT p.1 p.2.1 p.2.2 := rfl

/-- **Diagonal entry formula**: `(piT a γ Z) i i = -(γ i ^ 2)`. -/
@[simp, grind =]
theorem piT_apply_self {n : ℕ} (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    piT a γ Z i i = -(γ i ^ 2) := by
  rw [piT_def, Matrix.diagonal_mul]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.hadamard_apply,
    mul_one]
  ring

/-- **Off-diagonal entry formula**: for `i ≠ j`,
`(piT a γ Z) i j = γ i ^ 2 * (Finset.univ : Finset (Fin n)).softmax (Z i) j`. -/
theorem piT_apply_of_ne {n : ℕ} (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    piT a γ Z i j = γ i ^ 2 * (Finset.univ : Finset (Fin n)).softmax (Z i) j := by
  rw [piT_def, Matrix.diagonal_mul]; simp [Matrix.one_apply_ne hij]

/-- Off-diagonal entries of `piT a γ Z` are nonnegative for arbitrary `a, γ, Z`. -/
theorem isMetzler_piT {n : ℕ} (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (piT a γ Z).IsMetzler :=
  Matrix.isMetzler_iff.mpr fun i j hij ↦ by
    rw [piT_apply_of_ne a γ Z hij]
    exact mul_nonneg (sq_nonneg (γ i)) ((Finset.univ : Finset (Fin n)).softmax_nonneg (Z i) j)

/-- When `γ i ≠ 0` and `i ≠ j`, `piT a γ Z i j` is strictly positive. -/
theorem piT_offDiag_pos {n : ℕ} (a : Fin n → ℝ) {γ : Fin n → ℝ}
    (Z : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hγ : γ i ≠ 0) (hij : i ≠ j) :
    0 < piT a γ Z i j := by
  rw [piT_apply_of_ne a γ Z hij]
  exact mul_pos (sq_pos_of_ne_zero hγ) (Finset.softmax_pos ⟨i, Finset.mem_univ i⟩ (Z i) j)

/-- **Exact row-sum formula**:
`∑ j, piT a γ Z i j = -(γ i ^ 2) * (Finset.univ : Finset (Fin n)).softmax (Z i) i`. -/
theorem sum_piT_row {n : ℕ} (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, piT a γ Z i j =
      -(γ i ^ 2) * (Finset.univ : Finset (Fin n)).softmax (Z i) i := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ piT a γ Z i j) (Finset.mem_univ i),
    piT_apply_self]
  have hoff : ∑ j ∈ Finset.univ.erase i, piT a γ Z i j =
      γ i ^ 2 * ∑ j ∈ Finset.univ.erase i, (Finset.univ : Finset (Fin n)).softmax (Z i) j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ piT_apply_of_ne a γ Z (Finset.ne_of_mem_erase hj).symm
  have hsoft_sum : (Finset.univ : Finset (Fin n)).softmax (Z i) i +
      ∑ j ∈ Finset.univ.erase i, (Finset.univ : Finset (Fin n)).softmax (Z i) j = 1 := by
    rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    exact Finset.sum_softmax hs (Z i)
  rw [hoff]
  linear_combination (γ i ^ 2) * hsoft_sum

/-- Row sums of `piT a γ Z` are nonpositive for all `a, γ, Z`. -/
theorem sum_piT_row_nonpos {n : ℕ} (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, piT a γ Z i j ≤ 0 := by
  rw [sum_piT_row]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (γ i)))
    ((Finset.univ : Finset (Fin n)).softmax_nonneg (Z i) i)

/-- **Strict row-sum negativity**: when `∀ i, γ i ≠ 0`, every row sum of `piT a γ Z` is `< 0`. -/
theorem sum_piT_row_neg {n : ℕ} (a : Fin n → ℝ) {γ : Fin n → ℝ}
    (Z : Matrix (Fin n) (Fin n) ℝ) (hγ : ∀ i, γ i ≠ 0) (i : Fin n) :
    ∑ j : Fin n, piT a γ Z i j < 0 := by
  rw [sum_piT_row]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero (hγ i)))
    (Finset.softmax_pos ⟨i, Finset.mem_univ i⟩ (Z i) i)

/-- Whenever `∀ i, γ i ≠ 0`, `piT a γ Z` has nonzero determinant. -/
theorem det_piT_ne_zero {n : ℕ} (a : Fin n → ℝ) {γ : Fin n → ℝ}
    (Z : Matrix (Fin n) (Fin n) ℝ) (hγ : ∀ i, γ i ≠ 0) :
    (piT a γ Z).det ≠ 0 :=
  det_ne_zero_of_isMetzler_of_row_sum_neg (isMetzler_piT a γ Z) (sum_piT_row_neg a Z hγ)

/-- Whenever `∀ i, γ i ≠ 0`, `piT a γ Z` is a valid subgenerator matrix (`IsSubgenerator`). -/
theorem isSubgenerator_piT {n : ℕ} (a : Fin n → ℝ) {γ : Fin n → ℝ}
    (Z : Matrix (Fin n) (Fin n) ℝ) (hγ : ∀ i, γ i ≠ 0) :
    IsSubgenerator (piT a γ Z) :=
  isSubgenerator_iff.mpr
    ⟨isMetzler_piT a γ Z, fun i ↦ (sum_piT_row_neg a Z hγ i).le, det_piT_ne_zero a Z hγ⟩

end Mapping

/-! ### 2. Explicit Right-Inverse, Exact Image Characterization, Counterexamples, and Density -/

section ImageAndClosure

/-- **Explicit right-inverse of $\pi$** on strictly interior Markovian PH representations:
$a_i = \log \alpha_i$, $\gamma_i = \sqrt{-T_{i,i}}$, $D = \mathrm{diag}((-T_{i,i})^{-1}) T$,
$d_i = 1 - \sum_{j \ne i} D_{i,j}$, $E = D + I_n + \mathrm{diag}(d)$, $Z_{i,j} = \log E_{i,j}$. -/
noncomputable def piRightInv {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (-T i i)⁻¹) * T
  let d : Fin n → ℝ := fun i ↦ 1 - ∑ j ∈ Finset.univ.erase i, D i j
  let E : Matrix (Fin n) (Fin n) ℝ := D + 1 + Matrix.diagonal d
  (fun i ↦ Real.log (α i), fun i ↦ Real.sqrt (-T i i), Matrix.of fun i j ↦ Real.log (E i j))

/-- Definitional expansion of `piRightInv`. -/
theorem piRightInv_def {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    piRightInv α T =
      let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (-T i i)⁻¹) * T
      let d : Fin n → ℝ := fun i ↦ 1 - ∑ j ∈ Finset.univ.erase i, D i j
      let E : Matrix (Fin n) (Fin n) ℝ := D + 1 + Matrix.diagonal d
      (fun i ↦ Real.log (α i), fun i ↦ Real.sqrt (-T i i),
        Matrix.of fun i j ↦ Real.log (E i j)) := rfl

/-- For `IsInteriorMarkovianPH α T`, `piRightInv α T` lies in `generalParamDomain n`. -/
theorem IsInteriorMarkovianPH.piRightInv_mem_generalParamDomain {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsInteriorMarkovianPH α T) :
    piRightInv α T ∈ generalParamDomain n :=
  mem_generalParamDomain_iff.mpr fun i ↦
    (Real.sqrt_pos.mpr (neg_pos.mpr (h.isSubgenerator.diag_neg i))).ne'

/-- **Right-inverse identity**: `IsInteriorMarkovianPH α T → piMap (piRightInv α T) = (α, T)`. -/
theorem IsInteriorMarkovianPH.piMap_piRightInv {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsInteriorMarkovianPH α T) :
    piMap (piRightInv α T) = (α, T) := by
  obtain ⟨hα_pos, hα_sum, hT_off, hT_row⟩ := isInteriorMarkovianPH_iff.mp h
  have hdiag_neg : ∀ i : Fin n, T i i < 0 := h.isSubgenerator.diag_neg
  refine Prod.ext (funext fun i ↦ ?_) (Matrix.ext fun i j ↦ ?_)
  · rw [piMap_fst, piRightInv_def, piAlpha_apply, Finset.softmax_apply]
    have hexp : ∀ k : Fin n, Real.exp (Real.log (α k)) = α k := fun k ↦ Real.exp_log (hα_pos k)
    simp_rw [hexp]; rw [hα_sum, div_one]
  · let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun k ↦ (-T k k)⁻¹) * T
    let d : Fin n → ℝ := fun k ↦ 1 - ∑ m ∈ Finset.univ.erase k, D k m
    let E : Matrix (Fin n) (Fin n) ℝ := D + 1 + Matrix.diagonal d
    let Z : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s ↦ Real.log (E r s)
    have hc_pos : 0 < -T i i := neg_pos.mpr (hdiag_neg i)
    have hsq : Real.sqrt (-T i i) ^ 2 = -T i i := Real.sq_sqrt hc_pos.le
    have hE_off : ∀ m : Fin n, i ≠ m → E i m = (-T i i)⁻¹ * T i m := fun m him ↦ by
      dsimp [E, D]
      simp [Matrix.diagonal_mul, Matrix.one_apply_ne him, Matrix.diagonal_apply_ne _ him]
    have hE_self : E i i = (-T i i)⁻¹ * (-∑ m : Fin n, T i m) := by
      have hD_ii : D i i = -1 := by
        dsimp [D]; rw [Matrix.diagonal_mul]
        calc (-T i i)⁻¹ * T i i = -((-T i i)⁻¹ * (-T i i)) := by ring
          _ = -1 := by rw [inv_mul_cancel₀ hc_pos.ne']
      have herase :
          ∑ m ∈ Finset.univ.erase i, D i m = (-T i i)⁻¹ * ∑ m ∈ Finset.univ.erase i, T i m := by
        dsimp [D]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ Matrix.diagonal_mul _ _ _ _
      have hsplit : T i i + ∑ m ∈ Finset.univ.erase i, T i m = ∑ m : Fin n, T i m :=
        Finset.add_sum_erase Finset.univ (fun m ↦ T i m) (Finset.mem_univ i)
      change D i i + (1 : Matrix (Fin n) (Fin n) ℝ) i i + Matrix.diagonal d i i = _
      rw [hD_ii, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]; dsimp [d]; rw [herase]
      calc -1 + 1 + (1 - (-T i i)⁻¹ * ∑ m ∈ Finset.univ.erase i, T i m)
          = (-T i i)⁻¹ * (-T i i) - (-T i i)⁻¹ * ∑ m ∈ Finset.univ.erase i, T i m := by
            rw [inv_mul_cancel₀ hc_pos.ne']; ring
        _ = (-T i i)⁻¹ * (-(T i i + ∑ m ∈ Finset.univ.erase i, T i m)) := by ring
        _ = (-T i i)⁻¹ * (-∑ m : Fin n, T i m) := by rw [hsplit]
    have hE_pos : ∀ m : Fin n, 0 < E i m := fun m ↦ by
      by_cases him : i = m
      · subst him; rw [hE_self]; exact mul_pos (inv_pos.mpr hc_pos) (neg_pos.mpr (hT_row i))
      · rw [hE_off m him]; exact mul_pos (inv_pos.mpr hc_pos) (hT_off i m him)
    have hE_sum : ∑ m : Fin n, E i m = 1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun m ↦ E i m) (Finset.mem_univ i)]
      have hoff_eq :
          ∑ m ∈ Finset.univ.erase i, E i m = (-T i i)⁻¹ * ∑ m ∈ Finset.univ.erase i, T i m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m hm ↦ hE_off m (Finset.ne_of_mem_erase hm).symm
      have hsplit : T i i + ∑ m ∈ Finset.univ.erase i, T i m = ∑ m : Fin n, T i m :=
        Finset.add_sum_erase Finset.univ (fun m ↦ T i m) (Finset.mem_univ i)
      rw [hE_self, hoff_eq]
      calc (-T i i)⁻¹ * (-∑ m : Fin n, T i m) + (-T i i)⁻¹ * ∑ m ∈ Finset.univ.erase i, T i m
          = (-T i i)⁻¹ * (-(T i i + ∑ m ∈ Finset.univ.erase i, T i m) +
              ∑ m ∈ Finset.univ.erase i, T i m) := by rw [hsplit]; ring
        _ = (-T i i)⁻¹ * (-T i i) := by ring
        _ = 1 := inv_mul_cancel₀ hc_pos.ne'
    change piT (fun k ↦ Real.log (α k)) (fun k ↦ Real.sqrt (-T k k)) Z i j = T i j
    by_cases hij : i = j
    · subst hij; rw [piT_apply_self, hsq, neg_neg]
    · rw [piT_apply_of_ne _ _ _ hij, hsq, Finset.softmax_apply]
      have hexp : ∀ m : Fin n, Real.exp (Z i m) = E i m := fun m ↦ Real.exp_log (hE_pos m)
      simp_rw [hexp]
      rw [hE_sum, div_one, hE_off j hij, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- For `0 < n`, every `p ∈ generalParamDomain n` maps to `IsInteriorMarkovianPH`. -/
theorem isInteriorMarkovianPH_piMap {n : ℕ} (hn : 0 < n)
    {p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ generalParamDomain n) :
    IsInteriorMarkovianPH (piMap p).1 (piMap p).2 := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [mem_generalParamDomain_iff] at hp
  exact isInteriorMarkovianPH_iff.mpr
    ⟨fun i ↦ piAlpha_pos p.1 p.2.1 p.2.2 i, Finset.sum_softmax hs p.1,
      fun i j hij ↦ piT_offDiag_pos p.1 p.2.2 (hp i) hij,
      fun i ↦ sum_piT_row_neg p.1 p.2.2 hp i⟩

/-- **Exact image characterization of $\pi$**: for `0 < n`,
`piMap '' generalParamDomain n = {q | IsInteriorMarkovianPH q.1 q.2}`. -/
theorem image_piMap_generalParamDomain {n : ℕ} (hn : 0 < n) :
    piMap '' generalParamDomain n = {q | IsInteriorMarkovianPH q.1 q.2} := by
  ext q
  exact ⟨by rintro ⟨p, hp, rfl⟩; exact isInteriorMarkovianPH_piMap hn hp,
    fun hq ↦ ⟨piRightInv q.1 q.2, hq.piRightInv_mem_generalParamDomain, hq.piMap_piRightInv⟩⟩

/-- For `0 < n`, every `q ∈ piMap '' generalParamDomain n` satisfies `IsPositiveMarkovianPH`. -/
theorem isPositiveMarkovianPH_of_mem_image_piMap {n : ℕ} (hn : 0 < n)
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hq : q ∈ piMap '' generalParamDomain n) :
    IsPositiveMarkovianPH q.1 q.2 := by
  rw [image_piMap_generalParamDomain hn] at hq; exact hq.isPositiveMarkovianPH

/-- For `0 < n`, every `q ∈ piMap '' generalParamDomain n` satisfies `IsMarkovianPH`. -/
theorem isMarkovianPH_of_mem_image_piMap {n : ℕ} (hn : 0 < n)
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hq : q ∈ piMap '' generalParamDomain n) :
    IsMarkovianPH q.1 q.2 := by
  rw [image_piMap_generalParamDomain hn] at hq; exact hq.isMarkovianPH

/-- **Zero-row-sum positive Markovian PH counterexample vector** $\alpha = [1/2, 1/2]$. -/
noncomputable def zeroRowSumCounterexampleAlpha : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Definitional expansion of `zeroRowSumCounterexampleAlpha`. -/
theorem zeroRowSumCounterexampleAlpha_def :
    zeroRowSumCounterexampleAlpha = ![(1 / 2 : ℝ), 1 / 2] := rfl

/-- **Zero-row-sum positive Markovian PH counterexample subgenerator**
$T = \begin{bmatrix} -2 & 1 \\ 1 & -1 \end{bmatrix}$. -/
def zeroRowSumCounterexampleT : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, 1], ![1, -1]]

/-- Definitional expansion of `zeroRowSumCounterexampleT`. -/
theorem zeroRowSumCounterexampleT_def :
    zeroRowSumCounterexampleT = Matrix.of ![![(-2 : ℝ), 1], ![1, -1]] := rfl

/-- `(zeroRowSumCounterexampleAlpha, zeroRowSumCounterexampleT)` has no zero entries. -/
theorem isPositiveMarkovianPH_zeroRowSumCounterexample :
    IsPositiveMarkovianPH zeroRowSumCounterexampleAlpha zeroRowSumCounterexampleT := by
  rw [isPositiveMarkovianPH_iff, isMarkovianPH_iff, isProbVec_iff, isSubgenerator_iff,
    Matrix.isMetzler_iff]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [zeroRowSumCounterexampleAlpha]
  · simp [Fin.sum_univ_two, zeroRowSumCounterexampleAlpha]; norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [zeroRowSumCounterexampleT]
  · intro i; fin_cases i <;> simp [Fin.sum_univ_two, zeroRowSumCounterexampleT]
  · rw [Matrix.det_fin_two]; norm_num [zeroRowSumCounterexampleT]
  · intro i; fin_cases i <;> norm_num [zeroRowSumCounterexampleAlpha]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [zeroRowSumCounterexampleT]

/-- `(zeroRowSumCounterexampleAlpha, zeroRowSumCounterexampleT)` lies outside
`piMap '' generalParamDomain 2` because row `1` sums to `0`. -/
theorem zeroRowSumCounterexample_notMem_image_piMap :
    (zeroRowSumCounterexampleAlpha, zeroRowSumCounterexampleT) ∉
      piMap '' generalParamDomain 2 := by
  rw [image_piMap_generalParamDomain (by decide)]
  intro hint
  have hrow1 : ∑ j : Fin 2, zeroRowSumCounterexampleT 1 j < 0 :=
    (isInteriorMarkovianPH_iff.mp hint).2.2.2 1
  have hrow1_zero : ∑ j : Fin 2, zeroRowSumCounterexampleT 1 j = 0 := by
    simp [Fin.sum_univ_two, zeroRowSumCounterexampleT]
  linarith

/-- On `Fin 2`, `piMap '' generalParamDomain 2 ⊂ {q | IsPositiveMarkovianPH q.1 q.2}`. -/
theorem image_piMap_ssubset_isPositiveMarkovianPH_fin_two :
    piMap '' generalParamDomain 2 ⊂
      {q : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ | IsPositiveMarkovianPH q.1 q.2} :=
  ssubset_iff_subset_not_subset.mpr ⟨fun _ hq ↦
    isPositiveMarkovianPH_of_mem_image_piMap (by decide) hq, fun hsub ↦
    zeroRowSumCounterexample_notMem_image_piMap
      (hsub isPositiveMarkovianPH_zeroRowSumCounterexample)⟩

/-- On `Fin 2`, `piMap '' generalParamDomain 2 ≠ {q | IsPositiveMarkovianPH q.1 q.2}`. -/
theorem image_piMap_ne_isPositiveMarkovianPH_fin_two :
    piMap '' generalParamDomain 2 ≠
      {q : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ | IsPositiveMarkovianPH q.1 q.2} :=
  image_piMap_ssubset_isPositiveMarkovianPH_fin_two.ne

/-- **Diagonal normalization witness on `Fin 2`**: on $T = [[-3, 1], [1, -3]]$, using
$d^{\mathrm{raw}}_i = -\sum_{j \ne i} D_{i,j}$ in $D + I_2 + \mathrm{diag}(d^{\mathrm{raw}})$
produces negative diagonal entry $-1/3 < 0$, confirming the shift $1 - \sum_{j \ne i} D_{i,j}$. -/
theorem piRightInv_unshifted_diag_neg_fin_two :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-3, 1], ![1, -3]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ (-T i i)⁻¹) * T
    let dRaw : Fin 2 → ℝ := fun i ↦ -∑ j ∈ Finset.univ.erase i, D i j
    let ERaw : Matrix (Fin 2) (Fin 2) ℝ := D + 1 + Matrix.diagonal dRaw
    IsInteriorMarkovianPH ![(1 / 2 : ℝ), 1 / 2] T ∧ ERaw 0 0 = -1 / 3 ∧ ERaw 0 0 < 0 := by
  dsimp only
  have hEq :
      (let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-3, 1], ![1, -3]]
       let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ (-T i i)⁻¹) * T
       let dRaw : Fin 2 → ℝ := fun i ↦ -∑ j ∈ Finset.univ.erase i, D i j
       (D + 1 + Matrix.diagonal dRaw) 0 0) = -1 / 3 := by
    simp [Matrix.diagonal_mul]; norm_num
  refine ⟨isInteriorMarkovianPH_iff.mpr ⟨?_, ?_, ?_, ?_⟩, hEq, by linarith⟩
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simp [Fin.sum_univ_two]

/-- **Empty-phase edge case ($n = 0$)**: `{q | IsMarkovianPH q.1 q.2}` on `Fin 0` is empty. -/
theorem setOf_isMarkovianPH_fin_zero_eq_empty :
    {q : (Fin 0 → ℝ) × Matrix (Fin 0) (Fin 0) ℝ | IsMarkovianPH q.1 q.2} = ∅ := by
  ext q
  simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
  exact fun hq ↦ Nat.lt_irrefl 0 hq.pos_n

/-- At `n = 0`, `piMap '' generalParamDomain 0` is nonempty and hence unequal to
`{q | IsInteriorMarkovianPH q.1 q.2}`. -/
theorem image_piMap_generalParamDomain_zero_ne_isInteriorMarkovianPH :
    (piMap '' generalParamDomain 0).Nonempty ∧
      piMap '' generalParamDomain 0 ≠
        {q : (Fin 0 → ℝ) × Matrix (Fin 0) (Fin 0) ℝ | IsInteriorMarkovianPH q.1 q.2} := by
  have hne : (piMap '' generalParamDomain 0).Nonempty :=
    (generalParamDomain_nonempty 0).image piMap
  refine ⟨hne, fun heq ↦ ?_⟩
  obtain ⟨q, hq⟩ := hne
  rw [heq] at hq
  exact Nat.lt_irrefl 0 hq.isMarkovianPH.pos_n

/-- **Boundary density theorem**: every Markovian PH representation `(α, T)` lies in
`closure (piMap '' generalParamDomain n)`. -/
theorem IsMarkovianPH.mem_closure_image_piMap {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) :
    (α, T) ∈ closure (piMap '' generalParamDomain n) := by
  have hn : 0 < n := h.pos_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let αSeq : ℕ → Fin n → ℝ := fun k i ↦
    (1 - ((k : ℝ) + 2)⁻¹) * α i + ((k : ℝ) + 2)⁻¹ * (n : ℝ)⁻¹
  let TSeq : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦
    Matrix.of fun i j ↦
      T i j + ((k : ℝ) + 1)⁻¹ - if i = j then ((n : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ else 0
  have hmem : ∀ k : ℕ, (αSeq k, TSeq k) ∈ piMap '' generalParamDomain n := by
    intro k
    rw [image_piMap_generalParamDomain hn, Set.mem_ofPred_eq, isInteriorMarkovianPH_iff]
    have hk2_ge : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk2_ge
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hterm1 : 0 ≤ (1 - ((k : ℝ) + 2)⁻¹) * α i :=
        mul_nonneg (sub_nonneg.mpr hinv_le) (h.isProbVec.nonneg i)
      have hterm2 : 0 < ((k : ℝ) + 2)⁻¹ * (n : ℝ)⁻¹ :=
        mul_pos (inv_pos.mpr hk2_pos) (inv_pos.mpr hn_pos)
      linarith
    · dsimp [αSeq]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, h.isProbVec.sum_eq_one, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_comm (n : ℝ), mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one]
      ring
    · intro i j hij
      dsimp [TSeq]; simp only [hij, ↓reduceIte, sub_zero]
      exact add_pos_of_nonneg_of_pos (h.isSubgenerator.isMetzler.offDiag hij)
        (inv_pos.mpr hk1_pos)
    · intro i
      dsimp [TSeq]
      have hsum_ite :
          (∑ j : Fin n, if i = j then ((n : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ else 0) =
            ((n : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ := by simp
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hsum_ite]
      linarith [h.isSubgenerator.row_sum_nonpos i, inv_pos.mpr hk1_pos]
  have hinv1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hinv2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_α : Tendsto αSeq atTop (𝓝 α) :=
    tendsto_pi_nhds.mpr fun i ↦ by
      simpa [αSeq] using ((tendsto_const_nhds (x := (1 : ℝ)).sub hinv2).mul_const (α i)).add
        (hinv2.mul_const (n : ℝ)⁻¹)
  have htend_T : Tendsto TSeq atTop (𝓝 T) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      by_cases hij : i = j
      · subst hij
        simpa [TSeq] using (tendsto_const_nhds (x := T i i).add hinv1).sub
          (hinv1.const_mul ((n : ℝ) + 1))
      · simpa [TSeq, hij] using tendsto_const_nhds (x := T i j).add hinv1
  exact mem_closure_of_tendsto (Tendsto.prodMk_nhds htend_α htend_T) (Eventually.of_forall hmem)

/-- **Three-phase boundary approximation limit**: as $M \to +\infty$,
$\mathrm{softmax}([M, 1, 1]) \to [1, 0, 0]$ in $\mathbb{R}^3$. -/
theorem tendsto_softmax_three_boundary :
    Tendsto (fun M : ℝ ↦ (Finset.univ : Finset (Fin 3)).softmax ![M, 1, 1])
      atTop (𝓝 ![1, 0, 0]) := by
  have hexp_neg : Tendsto (fun M : ℝ ↦ Real.exp (-M)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hden_lim : Tendsto (fun M : ℝ ↦ 1 + 2 * Real.exp 1 * Real.exp (-M)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).add (hexp_neg.const_mul (2 * Real.exp 1))
  have hsum_eq : ∀ M : ℝ, ∑ j : Fin 3, Real.exp ((![M, 1, 1] : Fin 3 → ℝ) j) =
      Real.exp M * (1 + 2 * Real.exp 1 * Real.exp (-M)) := fun M ↦ by
    rw [Fin.sum_univ_three]
    calc Real.exp M + Real.exp 1 + Real.exp 1
        = Real.exp M + 2 * Real.exp 1 * (Real.exp M * Real.exp (-M)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; ring
      _ = Real.exp M * (1 + 2 * Real.exp 1 * Real.exp (-M)) := by ring
  have h_off : ∀ (i : Fin 3), (∀ M : ℝ, (![M, 1, 1] : Fin 3 → ℝ) i = 1) →
      Tendsto (fun M : ℝ ↦ (Finset.univ : Finset (Fin 3)).softmax ![M, 1, 1] i) atTop (𝓝 0) := by
    intro i hi
    have heq : (fun M : ℝ ↦ (Finset.univ : Finset (Fin 3)).softmax ![M, 1, 1] i) =
        fun M ↦ (Real.exp 1 * Real.exp (-M)) * (1 + 2 * Real.exp 1 * Real.exp (-M))⁻¹ := by
      ext M; rw [Finset.softmax_apply, hi M, hsum_eq M, ← div_eq_mul_inv]
      calc Real.exp 1 / (Real.exp M * (1 + 2 * Real.exp 1 * Real.exp (-M)))
          = (Real.exp M * (Real.exp 1 * Real.exp (-M))) /
              (Real.exp M * (1 + 2 * Real.exp 1 * Real.exp (-M))) := by
            congr 1
            calc Real.exp 1 = Real.exp 1 * (Real.exp M * Real.exp (-M)) := by
                  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
              _ = Real.exp M * (Real.exp 1 * Real.exp (-M)) := by ring
        _ = (Real.exp 1 * Real.exp (-M)) / (1 + 2 * Real.exp 1 * Real.exp (-M)) :=
            mul_div_mul_left _ _ (Real.exp_ne_zero M)
    rw [heq]
    simpa using (hexp_neg.const_mul (Real.exp 1)).mul (hden_lim.inv₀ one_ne_zero)
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  fin_cases i
  · change Tendsto (fun M : ℝ ↦ (Finset.univ : Finset (Fin 3)).softmax ![M, 1, 1] 0) atTop (𝓝 1)
    have h0 : (fun M : ℝ ↦ (Finset.univ : Finset (Fin 3)).softmax ![M, 1, 1] 0) =
        fun M ↦ (1 + 2 * Real.exp 1 * Real.exp (-M))⁻¹ := by
      ext M; rw [Finset.softmax_apply, hsum_eq M]; simp only [Matrix.cons_val_zero]
      calc Real.exp M / (Real.exp M * (1 + 2 * Real.exp 1 * Real.exp (-M)))
          = (Real.exp M * 1) / (Real.exp M * (1 + 2 * Real.exp 1 * Real.exp (-M))) := by ring
        _ = 1 / (1 + 2 * Real.exp 1 * Real.exp (-M)) :=
            mul_div_mul_left 1 _ (Real.exp_ne_zero M)
        _ = (1 + 2 * Real.exp 1 * Real.exp (-M))⁻¹ := one_div _
    rw [h0]
    simpa using hden_lim.inv₀ one_ne_zero
  · exact h_off 1 fun _ ↦ rfl
  · exact h_off 2 fun _ ↦ rfl

end ImageAndClosure

/-! ### 3. Smoothness and Local Extremum Correspondence -/

section SmoothnessAndExtrema

private theorem contDiff_vec_entry {n : ℕ} (i : Fin n) :
    ContDiff ℝ ⊤ (fun v : Fin n → ℝ ↦ v i) :=
  contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i

private theorem contDiff_mat_entry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ ⊤ (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) :=
  contDiff_apply_apply ℝ i j

private theorem contDiff_mat_row {n : ℕ} (i : Fin n) :
    ContDiff ℝ ⊤ (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i) :=
  contDiff_apply ℝ (fun _ : Fin n ↦ Fin n → ℝ) i

private theorem contDiff_mat_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {Φ : E → Matrix (Fin n) (Fin n) ℝ} :
    ContDiff ℝ ⊤ Φ ↔ ∀ i j, ContDiff ℝ ⊤ (fun x ↦ Φ x i j) :=
  (contDiff_pi (𝕜 := ℝ) (F' := fun _ : Fin n ↦ Fin n → ℝ) (Φ := Φ)).trans
    (forall_congr' fun i ↦ contDiff_pi (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) (Φ := fun x ↦ Φ x i))

private theorem contDiffAt_mat_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {Φ : E → Matrix (Fin n) (Fin n) ℝ} {x : E} :
    ContDiffAt ℝ ⊤ Φ x ↔ ∀ i j, ContDiffAt ℝ ⊤ (fun y ↦ Φ y i j) x :=
  (contDiffAt_pi (𝕜 := ℝ) (F' := fun _ : Fin n ↦ Fin n → ℝ) (Φ := Φ)).trans
    (forall_congr' fun i ↦ contDiffAt_pi (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) (Φ := fun y ↦ Φ y i))

private theorem contDiff_univ_softmax {n : ℕ} :
    ContDiff ℝ ⊤ ((Finset.univ : Finset (Fin n)).softmax) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : (Finset.univ : Finset (Fin 0)).softmax = fun _ ↦ 0 :=
      funext fun v ↦ Finset.softmax_empty v
    rw [hemp]; exact contDiff_const
  · have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rw [contDiff_pi]; intro i
    have hfun : (fun v : Fin n → ℝ ↦ (Finset.univ : Finset (Fin n)).softmax v i) =
        fun v : Fin n → ℝ ↦ Real.exp (v i) / ∑ j : Fin n, Real.exp (v j) :=
      funext fun v ↦ Finset.softmax_apply Finset.univ v i
    rw [hfun]
    exact ((contDiff_vec_entry i).exp).div
      (ContDiff.sum fun j _ ↦ (contDiff_vec_entry j).exp)
      fun v ↦ (Finset.sum_exp_pos hs v).ne'

/-- `matrixSoftmax` is real-analytic (`ContDiff ℝ ⊤`) on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem contDiff_matrixSoftmax {n : ℕ} : ContDiff ℝ ⊤ (matrixSoftmax (n := n)) :=
  contDiff_mat_iff.mpr fun i j ↦
    (contDiff_vec_entry j).comp (contDiff_univ_softmax.comp (contDiff_mat_row i))

/-- The initial-distribution map `p ↦ piAlpha p.1 p.2.1 p.2.2` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_piAlpha {n : ℕ} :
    ContDiff ℝ ⊤
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        piAlpha p.1 p.2.1 p.2.2) :=
  contDiff_univ_softmax.comp contDiff_fst

/-- The subgenerator map `p ↦ piT p.1 p.2.1 p.2.2` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_piT {n : ℕ} :
    ContDiff ℝ ⊤
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        piT p.1 p.2.1 p.2.2) := by
  refine contDiff_mat_iff.mpr fun i j ↦ ?_
  have hγi : ContDiff ℝ ⊤
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ p.2.1 i ^ 2) :=
    ((contDiff_vec_entry i).comp (contDiff_fst.comp contDiff_snd)).pow 2
  by_cases hij : i = j
  · subst hij
    have hself : (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        piT p.1 p.2.1 p.2.2 i i) = fun p ↦ -(p.2.1 i ^ 2) :=
      funext fun p ↦ piT_apply_self p.1 p.2.1 p.2.2 i
    rw [hself]; exact hγi.neg
  · have hoff : (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        piT p.1 p.2.1 p.2.2 i j) =
        fun p ↦ p.2.1 i ^ 2 * (Finset.univ : Finset (Fin n)).softmax (p.2.2 i) j :=
      funext fun p ↦ piT_apply_of_ne p.1 p.2.1 p.2.2 hij
    rw [hoff]
    exact hγi.mul ((contDiff_vec_entry j).comp
      (contDiff_univ_softmax.comp ((contDiff_mat_row i).comp (contDiff_snd.comp contDiff_snd))))

/-- The bundled re-parametrization map `piMap` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_piMap {n : ℕ} : ContDiff ℝ ⊤ (piMap (n := n)) :=
  contDiff_piAlpha.prodMk contDiff_piT

/-- `piAlpha` is everywhere Fréchet differentiable over `ℝ`. -/
theorem differentiable_piAlpha {n : ℕ} :
    Differentiable ℝ
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        piAlpha p.1 p.2.1 p.2.2) :=
  contDiff_piAlpha.differentiable (by simp)

/-- `piT` is everywhere Fréchet differentiable over `ℝ`. -/
theorem differentiable_piT {n : ℕ} :
    Differentiable ℝ
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        piT p.1 p.2.1 p.2.2) :=
  contDiff_piT.differentiable (by simp)

/-- `piMap` is everywhere Fréchet differentiable over `ℝ`. -/
theorem differentiable_piMap {n : ℕ} : Differentiable ℝ (piMap (n := n)) :=
  contDiff_piMap.differentiable (by simp)

/-- `piMap` is continuous on the entire ambient parameter space. -/
theorem continuous_piMap {n : ℕ} : Continuous (piMap (n := n)) :=
  contDiff_piMap.continuous

/-- **Pointwise pullback smoothness**: if `f` is `ContDiffAt ℝ k` at `piMap p`, so is `f ∘ piMap`
at `p`. -/
theorem contDiffAt_comp_piMap {n : ℕ} {k : WithTop ℕ∞}
    {f : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    {p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hf : ContDiffAt ℝ k f (piMap p)) :
    ContDiffAt ℝ k (f ∘ piMap) p :=
  hf.comp p (contDiff_piMap.contDiffAt.of_le le_top)

/-- **Pointwise pullback differentiability**: if `f` is differentiable at `piMap p`, then
`f ∘ piMap` is differentiable at `p`. -/
theorem differentiableAt_comp_piMap {n : ℕ}
    {f : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    {p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hf : DifferentiableAt ℝ f (piMap p)) :
    DifferentiableAt ℝ (f ∘ piMap) p :=
  hf.comp p (differentiable_piMap p)

/-- **Domain-level pullback smoothness** onto `generalParamDomain n` for `0 < n`. -/
theorem contDiffOn_comp_piMap {n : ℕ} (hn : 0 < n) {k : WithTop ℕ∞}
    {f : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hf : ContDiffOn ℝ k f {q | IsInteriorMarkovianPH q.1 q.2}) :
    ContDiffOn ℝ k (f ∘ piMap) (generalParamDomain n) :=
  hf.comp (contDiff_piMap.contDiffOn.of_le le_top) fun _ hp ↦ isInteriorMarkovianPH_piMap hn hp

/-- **Domain-level pullback differentiability** onto `generalParamDomain n` for `0 < n`. -/
theorem differentiableOn_comp_piMap {n : ℕ} (hn : 0 < n)
    {f : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hf : DifferentiableOn ℝ f {q | IsInteriorMarkovianPH q.1 q.2}) :
    DifferentiableOn ℝ (f ∘ piMap) (generalParamDomain n) :=
  hf.comp differentiable_piMap.differentiableOn fun _ hp ↦ isInteriorMarkovianPH_piMap hn hp

/-- **Local minimum pullback**: every preimage `p ∈ generalParamDomain n` of a local minimum `q` on
`{r | IsInteriorMarkovianPH r.1 r.2}` is an unconstrained local minimum of `f ∘ piMap`. -/
theorem IsLocalMinOn.comp_piMap {n : ℕ}
    {f : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hf : IsLocalMinOn f {r | IsInteriorMarkovianPH r.1 r.2} q)
    {p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ generalParamDomain n) (hpq : piMap p = q) :
    IsLocalMin (f ∘ piMap) p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact eventually_of_mem univ_mem fun x _ ↦ by rw [Subsingleton.elim x p]
  · rw [← hpq] at hf
    have hsub : generalParamDomain n ⊆ piMap ⁻¹' {r | IsInteriorMarkovianPH r.1 r.2} :=
      fun _ hr ↦ isInteriorMarkovianPH_piMap hn hr
    exact (hf.comp_continuousOn hsub continuous_piMap.continuousOn hp).isLocalMin
      ((isOpen_generalParamDomain n).mem_nhds hp)

/-- **Local maximum pullback**: every preimage `p ∈ generalParamDomain n` of a local maximum `q` on
`{r | IsInteriorMarkovianPH r.1 r.2}` is an unconstrained local maximum of `f ∘ piMap`. -/
theorem IsLocalMaxOn.comp_piMap {n : ℕ}
    {f : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hf : IsLocalMaxOn f {r | IsInteriorMarkovianPH r.1 r.2} q)
    {p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ generalParamDomain n) (hpq : piMap p = q) :
    IsLocalMax (f ∘ piMap) p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact eventually_of_mem univ_mem fun x _ ↦ by rw [Subsingleton.elim x p]
  · rw [← hpq] at hf
    have hsub : generalParamDomain n ⊆ piMap ⁻¹' {r | IsInteriorMarkovianPH r.1 r.2} :=
      fun _ hr ↦ isInteriorMarkovianPH_piMap hn hr
    exact (hf.comp_continuousOn hsub continuous_piMap.continuousOn hp).isLocalMax
      ((isOpen_generalParamDomain n).mem_nhds hp)

/-- **Local extremum pullback**: every preimage `p ∈ generalParamDomain n` of a local extremum `q`
on `{r | IsInteriorMarkovianPH r.1 r.2}` is an unconstrained local extremum of `f ∘ piMap`. -/
theorem IsLocalExtrOn.comp_piMap {n : ℕ}
    {f : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hf : IsLocalExtrOn f {r | IsInteriorMarkovianPH r.1 r.2} q)
    {p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ generalParamDomain n) (hpq : piMap p = q) :
    IsLocalExtr (f ∘ piMap) p :=
  hf.elim (fun hmin ↦ (IsLocalMinOn.comp_piMap hmin hp hpq).isExtrFilter)
    fun hmax ↦ (IsLocalMaxOn.comp_piMap hmax hp hpq).isExtrFilter

/-- **Additive shift of the logit vector $a$** by `c • onesVec n`, preserving `piMap`. -/
def shiftAlphaParam {n : ℕ} (c : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  (p.1 + c • onesVec n, p.2.1, p.2.2)

/-- Definitional expansion of `shiftAlphaParam`. -/
theorem shiftAlphaParam_def {n : ℕ} (c : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    shiftAlphaParam c p = (p.1 + c • onesVec n, p.2.1, p.2.2) := rfl

/-- `shiftAlphaParam c p` belongs to `generalParamDomain n` iff `p` does. -/
@[grind =]
theorem mem_generalParamDomain_shiftAlphaParam_iff {n : ℕ} (c : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    shiftAlphaParam c p ∈ generalParamDomain n ↔ p ∈ generalParamDomain n := Iff.rfl

/-- `piMap` is invariant under `shiftAlphaParam c`. -/
@[simp, grind =]
theorem piMap_shiftAlphaParam {n : ℕ} (c : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    piMap (shiftAlphaParam c p) = piMap p := by
  have hshift : p.1 + c • onesVec n = fun j ↦ p.1 j + c := by ext j; simp
  rw [piMap_def, piMap_def, shiftAlphaParam_def]
  dsimp only
  rw [piAlpha_def, piAlpha_def, hshift, Finset.softmax_add_const, piT_def, piT_def]

/-- For `0 < n`, `c ↦ shiftAlphaParam c p` is injective. -/
theorem injective_shiftAlphaParam {n : ℕ} (hn : 0 < n)
    (p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    Function.Injective (fun c : ℝ ↦ shiftAlphaParam c p) := by
  intro c₁ c₂ h
  have hfst := congrFun (congrArg Prod.fst h) ⟨0, hn⟩
  simp only [shiftAlphaParam_def, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul,
    mul_one] at hfst
  linarith

/-- Every strictly interior Markovian PH representation `q` has infinitely many preimages in
`generalParamDomain n` under `piMap`. -/
theorem IsInteriorMarkovianPH.infinite_preimage_generalParamDomain {n : ℕ}
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hq : IsInteriorMarkovianPH q.1 q.2) :
    {p ∈ generalParamDomain n | piMap p = q}.Infinite :=
  Set.infinite_of_injective_forall_mem
    (injective_shiftAlphaParam hq.isMarkovianPH.pos_n (piRightInv q.1 q.2)) fun c ↦
    ⟨(mem_generalParamDomain_shiftAlphaParam_iff c _).mpr hq.piRightInv_mem_generalParamDomain,
      (piMap_shiftAlphaParam c _).trans hq.piMap_piRightInv⟩

/-- Every local minimum `q` on `{r | IsInteriorMarkovianPH r.1 r.2}` induces infinitely many
distinct unconstrained local minima of `f ∘ piMap` in `generalParamDomain n`. -/
theorem IsInteriorMarkovianPH.infinite_isLocalMin_comp_piMap {n : ℕ}
    {f : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hq : IsInteriorMarkovianPH q.1 q.2)
    (hf : IsLocalMinOn f {r | IsInteriorMarkovianPH r.1 r.2} q) :
    {p ∈ generalParamDomain n | piMap p = q ∧ IsLocalMin (f ∘ piMap) p}.Infinite := by
  refine Set.Infinite.mono ?_ hq.infinite_preimage_generalParamDomain
  rintro p ⟨hp, hpq⟩
  exact ⟨hp, hpq, IsLocalMinOn.comp_piMap hf hp hpq⟩

/-- Every local maximum `q` on `{r | IsInteriorMarkovianPH r.1 r.2}` induces infinitely many
distinct unconstrained local maxima of `f ∘ piMap` in `generalParamDomain n`. -/
theorem IsInteriorMarkovianPH.infinite_isLocalMax_comp_piMap {n : ℕ}
    {f : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hq : IsInteriorMarkovianPH q.1 q.2)
    (hf : IsLocalMaxOn f {r | IsInteriorMarkovianPH r.1 r.2} q) :
    {p ∈ generalParamDomain n | piMap p = q ∧ IsLocalMax (f ∘ piMap) p}.Infinite := by
  refine Set.Infinite.mono ?_ hq.infinite_preimage_generalParamDomain
  rintro p ⟨hp, hpq⟩
  exact ⟨hp, hpq, IsLocalMaxOn.comp_piMap hf hp hpq⟩

/-- Every local extremum `q` on `{r | IsInteriorMarkovianPH r.1 r.2}` induces infinitely many
distinct unconstrained local extrema of `f ∘ piMap` in `generalParamDomain n`. -/
theorem IsInteriorMarkovianPH.infinite_isLocalExtr_comp_piMap {n : ℕ}
    {f : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hq : IsInteriorMarkovianPH q.1 q.2)
    (hf : IsLocalExtrOn f {r | IsInteriorMarkovianPH r.1 r.2} q) :
    {p ∈ generalParamDomain n | piMap p = q ∧ IsLocalExtr (f ∘ piMap) p}.Infinite := by
  refine Set.Infinite.mono ?_ hq.infinite_preimage_generalParamDomain
  rintro p ⟨hp, hpq⟩
  exact ⟨hp, hpq, IsLocalExtrOn.comp_piMap hf hp hpq⟩

/-- **Non-reversibility at the excluded $\gamma = 0$ boundary on `Fin 1`**: $f(\alpha, T) = T_{0,0}$
has no local maximum on `{q | IsInteriorMarkovianPH q.1 q.2}`, while `f ∘ piMap` attains a global
(hence local) maximum at `p₀ = (0, 0, 0)` whose image fails `IsSubgenerator`. -/
theorem exists_spurious_boundary_max_comp_piMap_fin_one :
    ∃ (f : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ → ℝ)
      (p₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ),
      ContDiff ℝ ⊤ f ∧
      IsMaxOn (f ∘ piMap) univ p₀ ∧
      IsLocalMax (f ∘ piMap) p₀ ∧
      ¬IsSubgenerator (piMap p₀).2 ∧
      ∀ q ∈ {r : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ | IsInteriorMarkovianPH r.1 r.2},
        ¬IsLocalMaxOn f {r | IsInteriorMarkovianPH r.1 r.2} q := by
  let f : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun q ↦ q.2 0 0
  let p₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ := (0, 0, 0)
  have hmax_univ : IsMaxOn (f ∘ piMap) univ p₀ := by
    intro p _
    change piT p.1 p.2.1 p.2.2 0 0 ≤ piT 0 0 0 0 0
    rw [piT_apply_self, piT_apply_self]
    have hsq : 0 ≤ p.2.1 0 ^ 2 := sq_nonneg (p.2.1 0)
    simp only [Pi.zero_apply]
    linarith
  refine ⟨f, p₀, (contDiff_mat_entry 0 0).comp contDiff_snd, hmax_univ,
    hmax_univ.isLocalMax univ_mem, ?_, ?_⟩
  · intro hsub
    have hneg := hsub.diag_neg 0
    simp [p₀, piMap_snd, piT_apply_self] at hneg
  · intro q hq hmax
    have hmem :
        {r : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ | f r ≤ f q} ∈
          𝓝[{r | IsInteriorMarkovianPH r.1 r.2}] q := hmax
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    have hq_neg : q.2 0 0 < 0 := hq.isSubgenerator.diag_neg 0
    let ε : ℝ := min (δ / 2) (-q.2 0 0 / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos (neg_pos.mpr hq_neg))
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hε_lt_q : q.2 0 0 + ε < 0 := by linarith [min_le_right (δ / 2) (-q.2 0 0 / 2)]
    let q' : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ := (q.1, Matrix.of ![![q.2 0 0 + ε]])
    have hdist : dist q' q < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [q'] using hδ, ?_⟩
      rw [dist_eq_norm, Matrix.norm_lt_iff hδ]
      intro i j; fin_cases i; fin_cases j
      simpa [q', Real.norm_eq_abs, abs_of_pos hε_pos] using hε_lt_δ
    have hq'_mem : IsInteriorMarkovianPH q'.1 q'.2 := by
      obtain ⟨h1, h2, _, _⟩ := isInteriorMarkovianPH_iff.mp hq
      refine isInteriorMarkovianPH_iff.mpr ⟨h1, h2, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i; fin_cases j; exact absurd rfl hij
      · fin_cases i; simpa [q'] using hε_lt_q
    have hle : f q' ≤ f q := hball ⟨Metric.mem_ball.mpr hdist, hq'_mem⟩
    have hle' : q.2 0 0 + ε ≤ q.2 0 0 := by simpa [f, q'] using hle
    linarith

end SmoothnessAndExtrema

/-! ### 4. Matrix-Inverse Smoothness, Moment Loss Equivalence, and General Property Fitting -/

section OptimizationObjectives

private theorem contDiff_matrix_det {n : ℕ} :
    ContDiff ℝ ⊤ (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have hdet : (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A (σ i) i :=
    funext fun A ↦ Matrix.det_apply' A
  rw [hdet]
  exact ContDiff.sum fun σ _ ↦
    contDiff_const.mul (contDiff_prod fun i _ ↦ contDiff_mat_entry (σ i) i)

private theorem contDiff_matrix_adjugate {n : ℕ} :
    ContDiff ℝ ⊤ (Matrix.adjugate : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  refine contDiff_mat_iff.mpr fun i j ↦ ?_
  have hadj : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.adjugate i j) =
      fun A ↦ (A.updateRow j (Pi.single i 1)).det :=
    funext fun A ↦ Matrix.adjugate_apply A i j
  rw [hadj]
  refine contDiff_matrix_det.comp (contDiff_mat_iff.mpr fun r c ↦ ?_)
  by_cases hrj : r = j
  · subst hrj
    have hrow : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.updateRow r (Pi.single i 1) r c) =
        fun _ ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ) c :=
      funext fun A ↦ congrFun (Matrix.updateRow_self (M := A)) c
    rw [hrow]; exact contDiff_const
  · have hrow : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.updateRow j (Pi.single i 1) r c) =
        fun A ↦ A r c :=
      funext fun A ↦ congrFun (Matrix.updateRow_ne (M := A) hrj) c
    rw [hrow]; exact contDiff_mat_entry r c

/-- **Real-analyticity of matrix inversion via Cramer's rule**: at every `T` with `T.det ≠ 0`,
`Inv.inv` on `Matrix (Fin n) (Fin n) ℝ` is `ContDiffAt ℝ ⊤`. -/
theorem contDiffAt_matrix_inv {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.det ≠ 0) :
    ContDiffAt ℝ ⊤ (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) T := by
  refine contDiffAt_mat_iff.mpr fun i j ↦ ?_
  have hinv_ij : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹ i j) =
      fun A ↦ (A.det)⁻¹ * A.adjugate i j := by
    funext A; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv_ij]
  exact (contDiff_matrix_det.contDiffAt.fun_inv hT).mul
    (((contDiff_mat_entry i j).comp contDiff_matrix_adjugate).contDiffAt)

private theorem contDiff_matrix_mul {n : ℕ} :
    ContDiff ℝ ⊤ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2) := by
  refine contDiff_mat_iff.mpr fun i j ↦ ?_
  have hmul : (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ (p.1 * p.2) i j) =
      fun p ↦ ∑ k : Fin n, p.1 i k * p.2 k j := funext fun _ ↦ Matrix.mul_apply
  rw [hmul]
  exact ContDiff.sum fun k _ ↦
    ((contDiff_mat_entry i k).comp contDiff_fst).mul ((contDiff_mat_entry k j).comp contDiff_snd)

private theorem contDiff_matrix_pow {n : ℕ} :
    ∀ k : ℕ, ContDiff ℝ ⊤ (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A ^ k)
  | 0 => by
      have h0 : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A ^ 0) = fun _ ↦ 1 := funext pow_zero
      rw [h0]; exact contDiff_const
  | k + 1 => by
      have hsucc : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A ^ (k + 1)) = fun A ↦ A ^ k * A :=
        funext fun A ↦ pow_succ A k
      rw [hsucc]
      exact contDiff_matrix_mul.comp ((contDiff_matrix_pow k).prodMk contDiff_id)

private theorem contDiff_vecMul_dot_ones {n : ℕ} :
    ContDiff ℝ ⊤
      (fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ (q.1 ᵥ* q.2) ⬝ᵥ onesVec n) := by
  have hdot : (fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ (q.1 ᵥ* q.2) ⬝ᵥ onesVec n) =
      fun q ↦ ∑ j : Fin n, (∑ k : Fin n, q.1 k * q.2 k j) * onesVec n j := rfl
  rw [hdot]
  exact ContDiff.sum fun j _ ↦
    (ContDiff.sum fun k _ ↦
      ((contDiff_vec_entry k).comp contDiff_fst).mul
        ((contDiff_mat_entry k j).comp contDiff_snd)).mul contDiff_const

/-- At every `q = (α, T)` with `T.det ≠ 0`, `r ↦ phMatrixMoment r.1 r.2 k` is `ContDiffAt ℝ ⊤`. -/
theorem contDiffAt_phMatrixMoment {n : ℕ}
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hT : q.2.det ≠ 0) (k : ℕ) :
    ContDiffAt ℝ ⊤
      (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ phMatrixMoment r.1 r.2 k) q := by
  have hmom : (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ phMatrixMoment r.1 r.2 k) =
      fun r ↦ (k.factorial : ℝ) * (-1 : ℝ) ^ k * ((r.1 ᵥ* (r.2⁻¹ ^ k)) ⬝ᵥ onesVec n) :=
    funext fun r ↦ phMatrixMoment_def r.1 r.2 k
  rw [hmom]
  have hinv_pow :
      ContDiffAt ℝ ⊤ (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ r.2⁻¹ ^ k) q :=
    (contDiff_matrix_pow k).contDiffAt.comp q
      ((contDiffAt_matrix_inv hT).comp q contDiff_snd.contDiffAt)
  exact contDiffAt_const.mul
    (contDiff_vecMul_dot_ones.contDiffAt.comp q (contDiff_fst.contDiffAt.prodMk hinv_pow))

/-- At every `q = (α, T)` with `T.det ≠ 0`, `r ↦ phMatrixMoment r.1 r.2 k` is differentiable. -/
theorem differentiableAt_phMatrixMoment {n : ℕ}
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hT : q.2.det ≠ 0) (k : ℕ) :
    DifferentiableAt ℝ
      (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ phMatrixMoment r.1 r.2 k) q :=
  (contDiffAt_phMatrixMoment hT k).differentiableAt (by simp)

/-- **Smoothness of `momentFitLoss`** at every `q = (α, T)` with `T.det ≠ 0`. -/
theorem contDiffAt_momentFitLoss {n l : ℕ} (w m : Fin l → ℝ)
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hT : q.2.det ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ momentFitLoss w m r.1 r.2) q := by
  have hloss : (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ momentFitLoss w m r.1 r.2) =
      fun r ↦ ∑ k : Fin l, w k * (phMatrixMoment r.1 r.2 (k.val + 1) - m k) ^ 2 :=
    funext fun r ↦ momentFitLoss_def w m r.1 r.2
  rw [hloss]
  exact ContDiffAt.sum fun k _ ↦
    contDiffAt_const.mul (((contDiffAt_phMatrixMoment hT (k.val + 1)).sub contDiffAt_const).pow 2)

/-- **Differentiability of `momentFitLoss`** at every `q = (α, T)` with `T.det ≠ 0`. -/
theorem differentiableAt_momentFitLoss {n l : ℕ} (w m : Fin l → ℝ)
    {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hT : q.2.det ≠ 0) :
    DifferentiableAt ℝ
      (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ momentFitLoss w m r.1 r.2) q :=
  (contDiffAt_momentFitLoss w m hT).differentiableAt (by simp)

/-- At every Markovian PH `(α, T)`, `momentFitLoss w m` is `ContDiffAt ℝ ⊤`. -/
theorem IsMarkovianPH.contDiffAt_momentFitLoss {n l : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) (w m : Fin l → ℝ) :
    ContDiffAt ℝ ⊤
      (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ momentFitLoss w m r.1 r.2) (α, T) :=
  Papers.arxiv_2505_20379.contDiffAt_momentFitLoss w m (q := (α, T))
    h.isSubgenerator.det_ne_zero

/-- At every Markovian PH `(α, T)`, `momentFitLoss w m` is Fréchet differentiable. -/
theorem IsMarkovianPH.differentiableAt_momentFitLoss {n l : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) (w m : Fin l → ℝ) :
    DifferentiableAt ℝ
      (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ momentFitLoss w m r.1 r.2) (α, T) :=
  Papers.arxiv_2505_20379.differentiableAt_momentFitLoss w m (q := (α, T))
    h.isSubgenerator.det_ne_zero

/-- **Unconstrained general moment-fitting objective**
`momentFitLoss w m (piAlpha a γ Z) (piT a γ Z)`. -/
noncomputable def unconstrainedGeneralMomentLoss {n l : ℕ} (w m : Fin l → ℝ)
    (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  momentFitLoss w m (piAlpha a γ Z) (piT a γ Z)

/-- Definitional expansion of `unconstrainedGeneralMomentLoss`. -/
theorem unconstrainedGeneralMomentLoss_def {n l : ℕ} (w m : Fin l → ℝ)
    (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    unconstrainedGeneralMomentLoss w m a γ Z = momentFitLoss w m (piAlpha a γ Z) (piT a γ Z) := rfl

/-- `unconstrainedGeneralMomentLoss` equals the pullback of `momentFitLoss` along `piMap`. -/
theorem unconstrainedGeneralMomentLoss_eq_comp_piMap {n l : ℕ} (w m : Fin l → ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    unconstrainedGeneralMomentLoss w m p.1 p.2.1 p.2.2 =
      momentFitLoss w m (piMap p).1 (piMap p).2 := rfl

/-- For `0 < n`, every `p ∈ generalParamDomain n` maps via `piMap p` to a valid `IsMarkovianPH`. -/
theorem isMarkovianPH_piMap_of_mem_generalParamDomain {n : ℕ} (hn : 0 < n)
    {p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ generalParamDomain n) :
    IsMarkovianPH (piMap p).1 (piMap p).2 :=
  (isInteriorMarkovianPH_piMap hn hp).isMarkovianPH

/-- `unconstrainedGeneralMomentLoss w m` is real-analytic (`ContDiffOn ℝ ⊤`) on
`generalParamDomain n`. -/
theorem contDiffOn_unconstrainedGeneralMomentLoss {n l : ℕ} (w m : Fin l → ℝ) :
    ContDiffOn ℝ ⊤
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        unconstrainedGeneralMomentLoss w m p.1 p.2.1 p.2.2)
      (generalParamDomain n) := by
  intro p hp
  have hdet : (piMap p).2.det ≠ 0 :=
    det_piT_ne_zero p.1 p.2.2 (mem_generalParamDomain_iff.mp hp)
  exact ((contDiffAt_momentFitLoss w m hdet).comp p contDiff_piMap.contDiffAt).contDiffWithinAt

/-- `unconstrainedGeneralMomentLoss w m` is Fréchet differentiable on `generalParamDomain n`. -/
theorem differentiableOn_unconstrainedGeneralMomentLoss {n l : ℕ} (w m : Fin l → ℝ) :
    DifferentiableOn ℝ
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        unconstrainedGeneralMomentLoss w m p.1 p.2.1 p.2.2)
      (generalParamDomain n) :=
  (contDiffOn_unconstrainedGeneralMomentLoss w m).differentiableOn (by simp)

/-- **General constrained PH property-fitting objective** $\sum_k w_k (f_k(\alpha, T) - g_k)^2$. -/
def generalPropertyLoss {n l : ℕ} (w g : Fin l → ℝ)
    (f : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin l, w k * (f k α T - g k) ^ 2

/-- Definitional expansion of `generalPropertyLoss`. -/
theorem generalPropertyLoss_def {n l : ℕ} (w g : Fin l → ℝ)
    (f : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    generalPropertyLoss w g f α T = ∑ k : Fin l, w k * (f k α T - g k) ^ 2 := rfl

/-- At `l = 0` target properties, `generalPropertyLoss` vanishes identically. -/
@[simp, grind =]
theorem generalPropertyLoss_zero_targets {n : ℕ} (w g : Fin 0 → ℝ)
    (f : Fin 0 → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    generalPropertyLoss w g f α T = 0 := by simp [generalPropertyLoss]

/-- Nonnegativity of `generalPropertyLoss` when `∀ k, 0 ≤ w k`. -/
theorem generalPropertyLoss_nonneg {n l : ℕ} {w : Fin l → ℝ} (hw : ∀ k, 0 ≤ w k)
    (g : Fin l → ℝ) (f : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ generalPropertyLoss w g f α T :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)

/-- When `∀ k, 0 < w k`, `generalPropertyLoss w g f α T = 0 ↔ ∀ k, f k α T = g k`. -/
theorem generalPropertyLoss_eq_zero_iff {n l : ℕ} {w : Fin l → ℝ} (hw : ∀ k, 0 < w k)
    (g : Fin l → ℝ) (f : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    generalPropertyLoss w g f α T = 0 ↔ ∀ k : Fin l, f k α T = g k := by
  rw [generalPropertyLoss_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ mul_nonneg (hw k).le (sq_nonneg _))]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (h k (Finset.mem_univ k))).resolve_left (hw k).ne'))
  · rw [h k, sub_self, sq, mul_zero, mul_zero]

/-- **Unconstrained general PH property-fitting objective**
`generalPropertyLoss w g f (piAlpha a γ Z) (piT a γ Z)`. -/
noncomputable def unconstrainedGeneralPropertyLoss {n l : ℕ} (w g : Fin l → ℝ)
    (f : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  generalPropertyLoss w g f (piAlpha a γ Z) (piT a γ Z)

/-- Definitional expansion of `unconstrainedGeneralPropertyLoss`. -/
theorem unconstrainedGeneralPropertyLoss_def {n l : ℕ} (w g : Fin l → ℝ)
    (f : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    unconstrainedGeneralPropertyLoss w g f a γ Z =
      generalPropertyLoss w g f (piAlpha a γ Z) (piT a γ Z) := rfl

/-- `unconstrainedGeneralPropertyLoss` is the pullback of `generalPropertyLoss` along `piMap`. -/
theorem unconstrainedGeneralPropertyLoss_eq_comp_piMap {n l : ℕ} (w g : Fin l → ℝ)
    (f : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    unconstrainedGeneralPropertyLoss w g f p.1 p.2.1 p.2.2 =
      generalPropertyLoss w g f (piMap p).1 (piMap p).2 := rfl

/-- **Specialization to moment matching (constrained)**: recovers `momentFitLoss`. -/
@[simp, grind =]
theorem generalPropertyLoss_phMatrixMoment {n l : ℕ} (w m : Fin l → ℝ)
    (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    generalPropertyLoss w m (fun k α' T' ↦ phMatrixMoment α' T' (k.val + 1)) α T =
      momentFitLoss w m α T := by
  rw [generalPropertyLoss_def, momentFitLoss_def]

/-- **Specialization to moment matching (unconstrained)**: recovers
`unconstrainedGeneralMomentLoss`. -/
@[simp, grind =]
theorem unconstrainedGeneralPropertyLoss_phMatrixMoment {n l : ℕ} (w m : Fin l → ℝ)
    (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    unconstrainedGeneralPropertyLoss w m
        (fun k α' T' ↦ phMatrixMoment α' T' (k.val + 1)) a γ Z =
      unconstrainedGeneralMomentLoss w m a γ Z := by
  rw [unconstrainedGeneralPropertyLoss_def, unconstrainedGeneralMomentLoss_def,
    generalPropertyLoss_phMatrixMoment]

/-- If each `q ↦ f k q.1 q.2` is `DifferentiableOn ℝ` on `s`, so is `generalPropertyLoss w g f`. -/
theorem differentiableOn_generalPropertyLoss {n l : ℕ} (w g : Fin l → ℝ)
    {f : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {s : Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ)}
    (hf : ∀ k : Fin l, DifferentiableOn ℝ (fun q ↦ f k q.1 q.2) s) :
    DifferentiableOn ℝ (fun q ↦ generalPropertyLoss w g f q.1 q.2) s :=
  DifferentiableOn.fun_sum fun k _ ↦
    (((hf k).sub (differentiableOn_const (g k))).pow 2).const_mul (w k)

/-- **Differentiability of `unconstrainedGeneralPropertyLoss`** on `generalParamDomain n` for
`0 < n`. -/
theorem differentiableOn_unconstrainedGeneralPropertyLoss {n l : ℕ} (hn : 0 < n)
    (w g : Fin l → ℝ) {f : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hf : ∀ k : Fin l,
      DifferentiableOn ℝ (fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ f k q.1 q.2)
        {q | IsInteriorMarkovianPH q.1 q.2}) :
    DifferentiableOn ℝ
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        unconstrainedGeneralPropertyLoss w g f p.1 p.2.1 p.2.2)
      (generalParamDomain n) :=
  differentiableOn_comp_piMap hn (differentiableOn_generalPropertyLoss w g hf)

/-- `ContDiffOn ℝ r` of `unconstrainedGeneralPropertyLoss` on `generalParamDomain n` for `0 < n`. -/
theorem contDiffOn_unconstrainedGeneralPropertyLoss {n l : ℕ} (hn : 0 < n) {r : WithTop ℕ∞}
    (w g : Fin l → ℝ) {f : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hf : ∀ k : Fin l,
      ContDiffOn ℝ r (fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ f k q.1 q.2)
        {q | IsInteriorMarkovianPH q.1 q.2}) :
    ContDiffOn ℝ r
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        unconstrainedGeneralPropertyLoss w g f p.1 p.2.1 p.2.2)
      (generalParamDomain n) :=
  contDiffOn_comp_piMap hn <| ContDiffOn.sum fun k _ ↦
    contDiffOn_const.mul (((hf k).sub contDiffOn_const).pow 2)

/-- **Unconstrained vs. constrained infimum equality for general property matching**. -/
theorem sInf_unconstrainedGeneralPropertyLoss_eq {n l : ℕ} (hn : 0 < n)
    {w : Fin l → ℝ} (hw : ∀ k, 0 ≤ w k) (g : Fin l → ℝ)
    {f : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hf : ∀ (k : Fin l) (q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ),
      IsMarkovianPH q.1 q.2 → ContinuousAt (fun r ↦ f k r.1 r.2) q) :
    sInf ((fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
          unconstrainedGeneralPropertyLoss w g f p.1 p.2.1 p.2.2) ''
        generalParamDomain n) =
      sInf ((fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
          generalPropertyLoss w g f q.1 q.2) ''
        {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | IsMarkovianPH q.1 q.2}) := by
  let L : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun q ↦ generalPropertyLoss w g f q.1 q.2
  have himg :
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
          unconstrainedGeneralPropertyLoss w g f p.1 p.2.1 p.2.2) '' generalParamDomain n =
        L '' (piMap '' generalParamDomain n) := by
    rw [← Set.image_comp]; rfl
  rw [himg]
  have hsub : piMap '' generalParamDomain n ⊆ {q | IsMarkovianPH q.1 q.2} :=
    fun _ hq ↦ isMarkovianPH_of_mem_image_piMap hn hq
  have hne_int : (L '' (piMap '' generalParamDomain n)).Nonempty :=
    ((generalParamDomain_nonempty n).image piMap).image L
  have hne_ph : (L '' {q | IsMarkovianPH q.1 q.2}).Nonempty :=
    hne_int.mono (Set.image_mono hsub)
  have hbdd_ph : BddBelow (L '' {q | IsMarkovianPH q.1 q.2}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, -, rfl⟩
    exact generalPropertyLoss_nonneg hw g f q.1 q.2
  have hbdd_int : BddBelow (L '' (piMap '' generalParamDomain n)) :=
    hbdd_ph.mono (Set.image_mono hsub)
  refine le_antisymm ?_ (csInf_le_csInf hbdd_ph hne_int (Set.image_mono hsub))
  refine le_csInf hne_ph ?_
  rintro _ ⟨q, hq, rfl⟩
  have hL_eq : L = ∑ k : Fin l, fun r ↦ w k * (f k r.1 r.2 - g k) ^ 2 := by
    funext r; simp [L, generalPropertyLoss]
  have hL_cont : ContinuousAt L q := by
    rw [hL_eq]
    exact Finset.sum_induction _ (fun h ↦ ContinuousAt h q)
      (fun _ _ ha hb ↦ ha.add hb) continuousAt_const fun k _ ↦
        continuousAt_const.mul (((hf k q hq).sub continuousAt_const).pow 2)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hnhds : {r | dist (L r) (L q) < ε} ∈ 𝓝 q := Metric.tendsto_nhds.mp hL_cont ε hε
  obtain ⟨r, hr_dist, hr_mem⟩ :=
    (mem_closure_iff_nhds.mp hq.mem_closure_image_piMap) _ hnhds
  have hle_r : sInf (L '' (piMap '' generalParamDomain n)) ≤ L r :=
    csInf_le hbdd_int ⟨r, hr_mem, rfl⟩
  have hlt_r : L r < L q + ε := by
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hr_dist
    linarith [(abs_lt.mp hr_dist).2]
  exact hle_r.trans_lt hlt_r

/-- **Unconstrained vs. constrained moment-fitting infimum equality**: for `0 < n` and `0 ≤ w k`,
minimizing `unconstrainedGeneralMomentLoss w m` over `generalParamDomain n` achieves the exact same
infimum as minimizing `momentFitLoss w m` over `{q | IsMarkovianPH q.1 q.2}`. -/
theorem sInf_unconstrainedGeneralMomentLoss_eq {n l : ℕ} (hn : 0 < n)
    {w : Fin l → ℝ} (hw : ∀ k, 0 ≤ w k) (m : Fin l → ℝ) :
    sInf ((fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
          unconstrainedGeneralMomentLoss w m p.1 p.2.1 p.2.2) ''
        generalParamDomain n) =
      sInf ((fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
          momentFitLoss w m q.1 q.2) ''
        {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | IsMarkovianPH q.1 q.2}) := by
  have h := sInf_unconstrainedGeneralPropertyLoss_eq hn hw m
    (f := fun k α T ↦ phMatrixMoment α T (k.val + 1))
    fun k q hq ↦ (contDiffAt_phMatrixMoment hq.isSubgenerator.det_ne_zero (k.val + 1)).continuousAt
  simpa only [unconstrainedGeneralPropertyLoss_phMatrixMoment,
    generalPropertyLoss_phMatrixMoment] using h

end OptimizationObjectives

end Papers.arxiv_2505_20379
