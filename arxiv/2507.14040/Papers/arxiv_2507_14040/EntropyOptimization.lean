module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santos Gutierrez, Niccolo Zagli,
   Giulia Carigi, "Markov matrix perturbations to optimize dynamical and entropy functionals",
   arXiv:2507.14040, https://arxiv.org/abs/2507.14040. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2507_14040.LinearResponse
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Linear-Response Optimization of Shannon Entropy and Kullback–Leibler Divergence

Formalization of Sections 3.1–3.2 (`\label{eq:optimizations}`, lines 526–610) of `revised_arxiv.tex`
(`arXiv:2507.14040v2`), proved under standard Lean axioms:

1. **Perturbation constraints `(C1)–(C3)`**: squared Frobenius norm `frobeniusNormSq`, unit
   Frobenius constraint `SatisfiesC1`, zero-column-sum probability conservation `SatisfiesC2`,
   transition-support sparsity preservation `SatisfiesC3`, linear subspace `c2c3Subspace`, and
   preservation of `Matrix.colStochastic` under small admissible perturbations.
2. **Entropy linear response and Antown formula (Section 3.1)**: `shannonNegEntropy`, bridges to
   `InformationTheory.pmfShannonEntropyReal` and `InformationTheory.shannonEntropyReal`, exact
   first-order linear response along `u + ε • v₁` and `perturbedStationary M P u ε`
   (`\eqref{eq:max_entropy}`), quadratic `O(ε²)` remainder bounds, Antown optimizer
   `antownOptimalPert` (`\eqref{eq:antown_expect}`) with global uniqueness over `(C1)–(C3)`, and
   the finite-time `deflatedPowSum` optimization remark (lines 564–570).
3. **Kullback–Leibler divergence optimization and SVD (Section 3.2)**: vanishing first derivative,
   exact second derivative `∑_i v_{1,i}² / u_i`, cubic `O(|ε|³)` Taylor remainder for
   `InformationTheory.discreteKLDiv` (`\eqref{e10}`) and nonlinear steady-state limit, weighted
   `2`-norm identity `\eqref{eq:rel_entr}`, target-distribution KL expansions (Remark, lines
   608–610), Kronecker vectorization `klKroneckerMatrix`, and unconstrained / `(C1)–(C3)`
   subspace-projected singular-value optimality, plus a `Fin 2` non-vacuity witness.

## Main declarations

* `frobeniusNormSq`, `SatisfiesC1`, `SatisfiesC2`, `SatisfiesC3`, `c2c3Subspace`,
  `mem_colStochastic_add_smul_of_satisfiesC2_C3`
* `shannonNegEntropy`, `shannonNegEntropy_toReal_pmf`, `shannonNegEntropy_measureReal`,
  `shannonNegEntropy_le_zero`, `neg_log_card_le_shannonNegEntropy`,
  `hasDerivAt_shannonNegEntropy_line_of_sum_eq_zero`,
  `hasDerivAt_shannonNegEntropy_perturbedStationary_at_zero`, `shannonNegEntropy_line_sub_bounds`
* `antownColSupport`, `antownProj`, `antownOptimalPert`, `dotProduct_mulVec_eq_sum_antownProj_mul`,
  `antownOptimalPert_global_max`, `antownOptimalPert_global_min`,
  `hasDerivAt_shannonNegEntropy_pow_succ_at_zero`, `antownOptimalPert_deflatedPowSum_global_max`,
  `antownOptimalPert_deflatedPowSum_global_min`
* `hasDerivAt_discreteKLDiv_line_at_zero`, `hasDerivAt_deriv_discreteKLDiv_line_at_zero`,
  `abs_discreteKLDiv_line_sub_quad_le`, `tendsto_inv_sq_mul_discreteKLDiv_perturbedStationary`,
  `sqrtDiag`, `klQuadForm_eq_norm_inv_sqrtDiag_mulVec_sq`, `discreteKLDiv_line_target_decomp`,
  `abs_discreteKLDiv_target_sub_norm_sqrtDiag_target_le`, `klKroneckerMatrix`,
  `klKroneckerMatrix_mulVec_vec`, `svdTopPerturbation`, `svd_unconstrained_c1_optimal`,
  `kl_svd_unconstrained_c1_optimal`, `exists_orthonormalCols_basis_of_submodule`,
  `svdConstrainedTopPerturbation`, `svd_constrained_optimal`, `kl_svd_c1c2c3_optimal`,
  `finTwoEntropyOptWitness`

## Source correspondence

Corresponds to `arXiv:2507.14040v2` (`revised_arxiv.tex`),
Section 2 (`\label{assum:perturb}`, lines 362–375) and Section 3 (`\label{eq:optimizations}`,
lines 526–610):
* Lines 362–375 & 526–536 (`\eqref{eq:first_functional}`): constraints `(C1)–(C3)` and Markov
  admissibility.
* Lines 538–570 (`\label{subsec:entropy}`, `\eqref{eq:max_entropy}`, `\eqref{eq:antown_expect}`,
  Remark lines 564–570): entropy linear response, Antown optimizer, and finite-time optimization.
* Lines 572–610 (`\label{subsec:KL}`, `\eqref{e9}`–`\eqref{eq:sect_3.4_antown}`, Remark lines
  608–610): KL second-order Taylor bounds, target-distribution KL, and Kronecker SVD optimization.

## Implementation notes

* Section 3.1 lines 542–556 (`\eqref{eq:max_entropy}`): `H(u) = -∑_i u_i log(u_i)` has derivative
  `-(log u) · (G P u)` (`max_entropy_deriv_sign_counterexample` in `ErrataCounterexamples.lean`).
  We define `shannonNegEntropy u = ∑_i u_i log(u_i) = -H(u)` (bridged to
  `InformationTheory.pmfShannonEntropyReal`), proving its exact derivative `+(log u) · (G P u)`
  and both global maximization and minimization in `antownOptimalPert_global_max`/`_min`.
-/

public section

open Filter ProbabilityTheory
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2507_14040

/-! ### 1. Perturbation constraints `(C1)–(C3)` and Markov admissibility -/

section Constraints

variable {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]

/-- Entrywise squared Frobenius norm `∑ i, ∑ j, P i j ^ 2`. -/
def frobeniusNormSq (P : Matrix m n ℝ) : ℝ := ∑ i : m, ∑ j : n, P i j ^ 2
/-- Definitional equality for `frobeniusNormSq`. -/
theorem frobeniusNormSq_def (P : Matrix m n ℝ) :
    frobeniusNormSq P = ∑ i : m, ∑ j : n, P i j ^ 2 := by rfl
/-- `frobeniusNormSq P` is nonnegative. -/
theorem frobeniusNormSq_nonneg (P : Matrix m n ℝ) : 0 ≤ frobeniusNormSq P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
/-- `frobeniusNormSq 0 = 0`. -/
@[simp, grind =]
theorem frobeniusNormSq_zero : frobeniusNormSq (0 : Matrix m n ℝ) = 0 := by
  simp [frobeniusNormSq_def]
/-- `frobeniusNormSq P = 0` if and only if `P = 0`. -/
@[simp, grind =]
theorem frobeniusNormSq_eq_zero_iff {P : Matrix m n ℝ} : frobeniusNormSq P = 0 ↔ P = 0 := by
  rw [frobeniusNormSq_def]; refine ⟨fun h => ?_, fun h => by subst h; simp⟩
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg (P i j)).mp h
  ext i j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (P i k)).mp
    (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j))
/-- Negation preserves `frobeniusNormSq`. -/
@[simp, grind =]
theorem frobeniusNormSq_neg (P : Matrix m n ℝ) : frobeniusNormSq (-P) = frobeniusNormSq P := by
  simp [frobeniusNormSq_def]
/-- Quadratic homogeneity of `frobeniusNormSq` under scalar multiplication. -/
@[simp, grind =]
theorem frobeniusNormSq_smul (c : ℝ) (P : Matrix m n ℝ) :
    frobeniusNormSq (c • P) = c ^ 2 * frobeniusNormSq P := by
  simp only [frobeniusNormSq_def, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- `frobeniusNormSq P` equals the real Frobenius inner product `⟪P, P⟫_ℝ`. -/
theorem frobeniusNormSq_eq_inner (P : Matrix m n ℝ) : frobeniusNormSq P = ⟪P, P⟫_ℝ := by
  rw [frobeniusNormSq_def, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq (P i j)
open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- `frobeniusNormSq P` equals the squared Frobenius norm `‖P‖ ^ 2`. -/
theorem frobeniusNormSq_eq_norm_sq (P : Matrix m n ℝ) : frobeniusNormSq P = ‖P‖ ^ 2 := by
  rw [frobeniusNormSq_eq_inner, real_inner_self_eq_norm_sq]
open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `‖P‖ = √(frobeniusNormSq P)`. -/
theorem frobenius_norm_eq_sqrt (P : Matrix m n ℝ) : ‖P‖ = √(frobeniusNormSq P) := by
  rw [frobeniusNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg P)]
/-- Squared Euclidean norm of `P.vec` equals `frobeniusNormSq P`. -/
theorem norm_toLp_vec_sq (P : Matrix m n ℝ) : ‖WithLp.toLp 2 P.vec‖ ^ 2 = frobeniusNormSq P := by
  rw [EuclideanSpace.norm_sq_eq, frobeniusNormSq_def, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp [Matrix.vec, Real.norm_eq_abs, sq_abs]
/-- Constraint `(C1)`: unit Frobenius norm (`∑ i, ∑ j, P i j ^ 2 = 1`). -/
def SatisfiesC1 (P : Matrix m n ℝ) : Prop := ∑ i : m, ∑ j : n, P i j ^ 2 = 1
/-- Definitional equality for `SatisfiesC1`. -/
theorem satisfiesC1_def (P : Matrix m n ℝ) :
    SatisfiesC1 P = (∑ i : m, ∑ j : n, P i j ^ 2 = 1) := by rfl
/-- Characterization of `SatisfiesC1`. -/
@[simp, grind =]
theorem satisfiesC1_iff (P : Matrix m n ℝ) :
    SatisfiesC1 P ↔ ∑ i : m, ∑ j : n, P i j ^ 2 = 1 := Iff.rfl
/-- `SatisfiesC1 P` iff `frobeniusNormSq P = 1`. -/
theorem satisfiesC1_iff_frobeniusNormSq (P : Matrix m n ℝ) :
    SatisfiesC1 P ↔ frobeniusNormSq P = 1 := Iff.rfl
open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `SatisfiesC1 P` holds iff `‖P‖ = 1`. -/
theorem satisfiesC1_iff_frobenius_norm_eq_one (P : Matrix m n ℝ) : SatisfiesC1 P ↔ ‖P‖ = 1 := by
  rw [satisfiesC1_iff_frobeniusNormSq, frobeniusNormSq_eq_norm_sq]
  exact ⟨fun h => (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg P]),
    fun h => by rw [h, one_pow]⟩
open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- Under `Matrix.Norms.Frobenius`, `SatisfiesC1 P` holds iff `⟪P, P⟫_ℝ = 1`. -/
theorem satisfiesC1_iff_frobenius_inner_eq_one (P : Matrix m n ℝ) :
    SatisfiesC1 P ↔ ⟪P, P⟫_ℝ = 1 := by
  rw [satisfiesC1_iff_frobeniusNormSq, frobeniusNormSq_eq_inner]
/-- `SatisfiesC1 P` holds iff the vectorized matrix `WithLp.toLp 2 P.vec` has unit `ℓ₂` norm. -/
theorem satisfiesC1_iff_norm_toLp_vec (P : Matrix m n ℝ) :
    SatisfiesC1 P ↔ ‖WithLp.toLp 2 P.vec‖ = 1 := by
  rw [satisfiesC1_iff_frobeniusNormSq, ← norm_toLp_vec_sq]
  exact ⟨fun h => (sq_eq_one_iff.mp h).resolve_right
      (by linarith [norm_nonneg (WithLp.toLp 2 P.vec)]),
    fun h => by rw [h, one_pow]⟩
/-- Negation preserves `SatisfiesC1`. -/
theorem SatisfiesC1.neg {P : Matrix m n ℝ} (hP : SatisfiesC1 P) : SatisfiesC1 (-P) := by
  rw [satisfiesC1_iff_frobeniusNormSq, frobeniusNormSq_neg]; exact hP
/-- Constraint `(C2)`: `1ᵀ P = 0ᵀ` (every column of `P` sums to `0`). -/
def SatisfiesC2 (P : Matrix ι ι ℝ) : Prop := (1 : ι → ℝ) ᵥ* P = 0
/-- Definitional equality for `SatisfiesC2`. -/
theorem satisfiesC2_def (P : Matrix ι ι ℝ) : SatisfiesC2 P = ((1 : ι → ℝ) ᵥ* P = 0) := by rfl
/-- Characterization of `SatisfiesC2`. -/
@[simp, grind =]
theorem satisfiesC2_iff (P : Matrix ι ι ℝ) : SatisfiesC2 P ↔ (1 : ι → ℝ) ᵥ* P = 0 := Iff.rfl
/-- `SatisfiesC2 P` holds iff every column of `P` sums to `0`. -/
theorem satisfiesC2_iff_colSum_eq_zero (P : Matrix ι ι ℝ) :
    SatisfiesC2 P ↔ ∀ j : ι, ∑ i : ι, P i j = 0 := by
  rw [satisfiesC2_iff]
  exact ⟨fun h j => by simpa [Matrix.vecMul, dotProduct] using congrFun h j,
    one_vecMul_eq_zero_of_colSum_eq_zero⟩
/-- Column sums vanish under `SatisfiesC2`. -/
theorem SatisfiesC2.colSum_eq_zero {P : Matrix ι ι ℝ} (hP : SatisfiesC2 P) (j : ι) :
    ∑ i : ι, P i j = 0 := (satisfiesC2_iff_colSum_eq_zero P).mp hP j
/-- Under `SatisfiesC2 P`, `∑ i, (P *ᵥ x) i = 0` for every vector `x`. -/
theorem SatisfiesC2.sum_mulVec_eq_zero {P : Matrix ι ι ℝ} (hP : SatisfiesC2 P) (x : ι → ℝ) :
    ∑ i : ι, (P *ᵥ x) i = 0 := sum_mulVec_eq_zero_of_colSum_eq_zero hP.colSum_eq_zero x
omit [Fintype ι] in
/-- Constraint `(C3)`: sparsity preservation `M i j = 0 → P i j = 0`. -/
def SatisfiesC3 (M P : Matrix ι ι ℝ) : Prop := ∀ i j : ι, M i j = 0 → P i j = 0
omit [Fintype ι] in
/-- Definitional equality for `SatisfiesC3`. -/
theorem satisfiesC3_def (M P : Matrix ι ι ℝ) :
    SatisfiesC3 M P = ∀ i j : ι, M i j = 0 → P i j = 0 := by rfl
omit [Fintype ι] in
/-- Characterization of `SatisfiesC3`. -/
@[simp, grind =]
theorem satisfiesC3_iff (M P : Matrix ι ι ℝ) :
    SatisfiesC3 M P ↔ ∀ i j : ι, M i j = 0 → P i j = 0 := Iff.rfl
/-- Linear subspace of perturbation matrices satisfying `(C2)` and `(C3)`. -/
def c2c3Subspace (M : Matrix ι ι ℝ) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {P | SatisfiesC2 P ∧ SatisfiesC3 M P}
  zero_mem' := ⟨by simp [SatisfiesC2], fun _ _ _ => rfl⟩
  add_mem' {A B} hA hB := ⟨by rw [satisfiesC2_iff, Matrix.vecMul_add, hA.1, hB.1, add_zero],
    fun i j hM => by simp [hA.2 i j hM, hB.2 i j hM]⟩
  smul_mem' c {A} hA := ⟨by rw [satisfiesC2_iff, Matrix.vecMul_smul, hA.1, smul_zero],
    fun i j hM => by simp [hA.2 i j hM]⟩
/-- Membership characterization for `c2c3Subspace M`. -/
@[simp, grind =]
theorem mem_c2c3Subspace (M P : Matrix ι ι ℝ) :
    P ∈ c2c3Subspace M ↔ SatisfiesC2 P ∧ SatisfiesC3 M P := Iff.rfl
/-- Small perturbations satisfying `(C2)` and `(C3)` preserve `Matrix.colStochastic`. -/
theorem mem_colStochastic_add_smul_of_satisfiesC2_C3 [DecidableEq ι] {M P : Matrix ι ι ℝ} {ε : ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hC2 : SatisfiesC2 P) (hC3 : SatisfiesC3 M P)
    (hε : ∀ i j : ι, 0 < M i j → |ε * P i j| ≤ M i j) :
    M + ε • P ∈ Matrix.colStochastic ℝ ι := by
  refine Matrix.mem_colStochastic_iff_sum.mpr ⟨fun i j => ?_, fun j => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le (Matrix.nonneg_of_mem_colStochastic (i := i) (j := j) hM) with h0 | hpos
    · rw [← h0, hC3 i j h0.symm, mul_zero, add_zero]
    · linarith [(abs_le.mp (hε i j hpos)).1]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Matrix.sum_col_of_mem_colStochastic hM j, hC2.colSum_eq_zero j,
      mul_zero, add_zero]

end Constraints

/-! ### 2. Entropy linear response, Antown formula, and finite-time optimization -/
section EntropyLinearResponse
variable {ι : Type*} [Fintype ι]
/-- Negative Shannon entropy `∑ i, u i * Real.log (u i)`. -/
noncomputable def shannonNegEntropy (u : ι → ℝ) : ℝ := ∑ i : ι, u i * Real.log (u i)
/-- Definitional equality for `shannonNegEntropy`. -/
theorem shannonNegEntropy_def (u : ι → ℝ) :
    shannonNegEntropy u = ∑ i : ι, u i * Real.log (u i) := by rfl
/-- Bridge to `InformationTheory.pmfShannonEntropyReal`:
`shannonNegEntropy (fun i => (p i).toReal) = -InformationTheory.pmfShannonEntropyReal p`. -/
theorem shannonNegEntropy_toReal_pmf (p : PMF ι) :
    shannonNegEntropy (fun i => (p i).toReal) = -InformationTheory.pmfShannonEntropyReal p := by
  rw [shannonNegEntropy_def, InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [Real.negMulLog]
/-- Bridge to `InformationTheory.shannonEntropyReal` on a finite measurable space. -/
theorem shannonNegEntropy_measureReal [MeasurableSpace ι] (μ : MeasureTheory.Measure ι) :
    shannonNegEntropy (fun i => μ.real {i}) = -InformationTheory.shannonEntropyReal μ := by
  rw [shannonNegEntropy_def, InformationTheory.shannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [Real.negMulLog]
/-- On any probability distribution `u`, `shannonNegEntropy u ≤ 0`. -/
theorem shannonNegEntropy_le_zero {u : ι → ℝ} (hu_prob : IsProbDist u) :
    shannonNegEntropy u ≤ 0 := by
  rw [shannonNegEntropy_def]
  refine Finset.sum_nonpos fun i _ => ?_
  have hui_le : u i ≤ 1 := by
    rw [← hu_prob.sum_eq_one]
    exact Finset.single_le_sum (fun j _ => hu_prob.nonneg j) (Finset.mem_univ i)
  rcases eq_or_lt_of_le (hu_prob.nonneg i) with h0 | hpos
  · simp [← h0]
  · exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hui_le)
/-- On a nonempty finite space, the uniform distribution minimizes `shannonNegEntropy` at
`-Real.log (Fintype.card ι)` over all probability distributions. -/
theorem neg_log_card_le_shannonNegEntropy [Nonempty ι] {u : ι → ℝ} (hu_prob : IsProbDist u) :
    -Real.log (Fintype.card ι) ≤ shannonNegEntropy u := by
  let q : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hq_nn : ∀ i : ι, 0 ≤ q i := fun _ => inv_nonneg.mpr hcard_pos.le
  have hq_sum : ∑ i : ι, q i = 1 := by simp [q]
  have hq_ne : ∀ i : ι, q i = 0 → u i = 0 := fun _ h => absurd h (inv_ne_zero hcard_pos.ne')
  have hkl := InformationTheory.discreteKLDiv_nonneg hu_prob.nonneg hq_nn hu_prob.sum_eq_one
    hq_sum hq_ne
  rw [InformationTheory.discreteKLDiv_def] at hkl
  have hexpand : (∑ i : ι, if u i = 0 then 0 else u i * Real.log (u i / q i)) =
      shannonNegEntropy u + Real.log (Fintype.card ι) := by
    calc (∑ i : ι, if u i = 0 then 0 else u i * Real.log (u i / q i))
        = ∑ i : ι, (u i * Real.log (u i) + u i * Real.log (Fintype.card ι)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hui : u i = 0
          · simp [hui]
          · simp only [hui, ↓reduceIte, q, div_inv_eq_mul]
            rw [Real.log_mul hui hcard_pos.ne']; ring
      _ = shannonNegEntropy u + (∑ i : ι, u i) * Real.log (Fintype.card ι) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, shannonNegEntropy_def]
      _ = shannonNegEntropy u + Real.log (Fintype.card ι) := by rw [hu_prob.sum_eq_one, one_mul]
  linarith
/-- Mass conservation `∑ i, (genInv M u *ᵥ (P *ᵥ u)) i = 0` under `SatisfiesC2 P`. -/
theorem sum_genInv_mulVec_of_satisfiesC2 [DecidableEq ι] {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1) (hC2 : SatisfiesC2 P) :
    ∑ i : ι, (genInv M u *ᵥ (P *ᵥ u)) i = 0 :=
  sum_genInv_mulVec_eq_zero hMT hMu hu_sum hC2.colSum_eq_zero
/-- Finite-time mass conservation `∑ i, (deflatedPowSum M u t *ᵥ (P *ᵥ u)) i = 0` under
`SatisfiesC2 P` and column-stochastic `M`. -/
theorem sum_deflatedPowSum_mulVec_of_satisfiesC2 [DecidableEq ι] {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hC2 : SatisfiesC2 P) (t : ℕ) :
    ∑ i : ι, (deflatedPowSum M u t *ᵥ (P *ᵥ u)) i = 0 := by
  rw [deflatedPowSum_mulVec_of_colSum_eq_zero M P u t hC2.colSum_eq_zero, Matrix.sum_mulVec]
  simp_rw [Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hMs : M ^ s ∈ Matrix.colStochastic ℝ ι := Submonoid.pow_mem _ hM s
  calc ∑ i : ι, (M ^ s *ᵥ (P *ᵥ u)) i
      = ((1 : ι → ℝ) ᵥ* M ^ s) ⬝ᵥ (P *ᵥ u) := by
        simpa [dotProduct] using Matrix.dotProduct_mulVec 1 (M ^ s) (P *ᵥ u)
    _ = ∑ i : ι, (P *ᵥ u) i := by
        rw [Matrix.one_vecMul_of_mem_colStochastic hMs]; simp [dotProduct]
    _ = 0 := hC2.sum_mulVec_eq_zero u
/-- Exact directional derivative of `shannonNegEntropy (u + ε • v₁)` at `ε = 0`. -/
theorem hasDerivAt_shannonNegEntropy_line {u v₁ : ι → ℝ} (hu : ∀ i : ι, 0 < u i) :
    HasDerivAt (fun ε : ℝ => shannonNegEntropy (u + ε • v₁))
      (∑ i : ι, v₁ i * Real.log (u i) + ∑ i : ι, v₁ i) 0 := by
  have hd : ∀ i : ι, HasDerivAt
      (fun ε : ℝ => (u i + ε * v₁ i) * Real.log (u i + ε * v₁ i))
      (v₁ i * Real.log (u i) + v₁ i) 0 := fun i => by
    have hlin : HasDerivAt (fun ε : ℝ => u i + ε * v₁ i) (v₁ i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v₁ i)).const_add (u i)
    have hcomp : HasDerivAt (fun ε : ℝ => (u i + ε * v₁ i) * Real.log (u i + ε * v₁ i))
        ((Real.log (u i + 0 * v₁ i) + 1) * v₁ i) 0 :=
      (Real.hasDerivAt_mul_log (by simp [(hu i).ne'])).comp (0 : ℝ) hlin
    convert hcomp using 1; ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) => hd i
  rw [Finset.sum_add_distrib] at hsum
  simpa [shannonNegEntropy_def] using hsum
/-- When `∑ i, v₁ i = 0`, the derivative of `shannonNegEntropy (u + ε • v₁)` at `ε = 0` equals
`(fun i => Real.log (u i)) ⬝ᵥ v₁`. -/
theorem hasDerivAt_shannonNegEntropy_line_of_sum_eq_zero {u v₁ : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) (hv₁ : ∑ i : ι, v₁ i = 0) :
    HasDerivAt (fun ε : ℝ => shannonNegEntropy (u + ε • v₁))
      ((fun i => Real.log (u i)) ⬝ᵥ v₁) 0 := by
  have h := hasDerivAt_shannonNegEntropy_line (v₁ := v₁) hu
  rw [hv₁, add_zero] at h
  convert h using 1
  simp [dotProduct, mul_comm]
/-- Exact derivative of `ε ↦ shannonNegEntropy (perturbedStationary M P u ε)` at `ε = 0` equals
`(fun i => Real.log (u i)) ⬝ᵥ (genInv M u *ᵥ (P *ᵥ u))`. -/
theorem hasDerivAt_shannonNegEntropy_perturbedStationary_at_zero [DecidableEq ι]
    {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hM_col : ∀ j : ι, ∑ i : ι, M i j = 1)
    (hMu : M *ᵥ u = u) (hu : ∀ i : ι, 0 < u i) (hu_sum : ∑ i : ι, u i = 1)
    (hC2 : SatisfiesC2 P) :
    HasDerivAt (fun ε : ℝ => shannonNegEntropy (perturbedStationary M P u ε))
      ((fun i => Real.log (u i)) ⬝ᵥ (genInv M u *ᵥ (P *ᵥ u))) 0 := by
  have hv_deriv := hasDerivAt_perturbedStationary_at_zero hMT hM_col hMu hu_sum hC2.colSum_eq_zero
  have hv0 := perturbedStationary_zero (P := P) hMT hMu hu_sum
  set v₁ := genInv M u *ᵥ (P *ᵥ u)
  have hd : ∀ i : ι, HasDerivAt
      (fun ε : ℝ => perturbedStationary M P u ε i * Real.log (perturbedStationary M P u ε i))
      (Real.log (u i) * v₁ i + v₁ i) 0 := fun i => by
    have hvi : HasDerivAt (fun ε : ℝ => perturbedStationary M P u ε i) (v₁ i) 0 :=
      (hasDerivAt_pi.mp hv_deriv) i
    have hv0_i : perturbedStationary M P u 0 i = u i := congrFun hv0 i
    have hcomp : HasDerivAt
        (fun ε : ℝ => perturbedStationary M P u ε i * Real.log (perturbedStationary M P u ε i))
        ((Real.log (perturbedStationary M P u 0 i) + 1) * v₁ i) 0 :=
      (Real.hasDerivAt_mul_log (by rw [hv0_i]; exact (hu i).ne')).comp 0 hvi
    rw [hv0_i] at hcomp; convert hcomp using 1; ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) => hd i
  rw [Finset.sum_add_distrib, sum_genInv_mulVec_of_satisfiesC2 hMT hMu hu_sum hC2, add_zero] at hsum
  simpa [shannonNegEntropy_def, dotProduct] using hsum
private lemma mul_log_sub_linear_bounds {a t : ℝ} (ha : 0 < a) (hat : 0 < a + t) :
    0 ≤ (a + t) * Real.log (a + t) - a * Real.log a - t * (Real.log a + 1) ∧
      (a + t) * Real.log (a + t) - a * Real.log a - t * (Real.log a + 1) ≤ t ^ 2 / a := by
  have hrewrite : (a + t) * Real.log (a + t) - a * Real.log a - t * (Real.log a + 1) =
      (a + t) * Real.log ((a + t) / a) - t := by rw [Real.log_div hat.ne' ha.ne']; ring
  rw [hrewrite]
  refine ⟨?_, ?_⟩
  · have hlog_lo := Real.log_le_sub_one_of_pos (div_pos ha hat)
    rw [show Real.log (a / (a + t)) = -Real.log ((a + t) / a) by
      rw [← inv_div, Real.log_inv]] at hlog_lo
    have hmul := mul_le_mul_of_nonneg_left hlog_lo hat.le
    have hsimp : (a + t) * (a / (a + t) - 1) = -t := by field_simp [hat.ne']; ring
    linarith
  · have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hat ha)) hat.le
    have hsimp : (a + t) * ((a + t) / a - 1) - t = t ^ 2 / a := by field_simp [ha.ne']; ring
    linarith
/-- Two-sided sharp quadratic bounds for `shannonNegEntropy (u + ε • v₁)`. -/
theorem shannonNegEntropy_line_sub_bounds {u v₁ : ι → ℝ} {ε : ℝ}
    (hu : ∀ i : ι, 0 < u i) (hv₁ : ∑ i : ι, v₁ i = 0)
    (hpos : ∀ i : ι, 0 < u i + ε * v₁ i) :
    0 ≤ shannonNegEntropy (u + ε • v₁) - shannonNegEntropy u -
        ε * ((fun i => Real.log (u i)) ⬝ᵥ v₁) ∧
      shannonNegEntropy (u + ε • v₁) - shannonNegEntropy u -
        ε * ((fun i => Real.log (u i)) ⬝ᵥ v₁) ≤
        (∑ i : ι, v₁ i ^ 2 / u i) * ε ^ 2 := by
  have hdecomp : shannonNegEntropy (u + ε • v₁) - shannonNegEntropy u -
      ε * ((fun i => Real.log (u i)) ⬝ᵥ v₁) =
      ∑ i : ι, ((u i + ε * v₁ i) * Real.log (u i + ε * v₁ i) - u i * Real.log (u i) -
        (ε * v₁ i) * (Real.log (u i) + 1)) := by
    simp only [shannonNegEntropy_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [← sub_zero (∑ i : ι, _), ← mul_zero ε, ← hv₁, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hdecomp]
  refine ⟨Finset.sum_nonneg fun i _ => (mul_log_sub_linear_bounds (hu i) (hpos i)).1, ?_⟩
  calc ∑ i : ι, ((u i + ε * v₁ i) * Real.log (u i + ε * v₁ i) - u i * Real.log (u i) -
          (ε * v₁ i) * (Real.log (u i) + 1))
      ≤ ∑ i : ι, (ε * v₁ i) ^ 2 / u i :=
        Finset.sum_le_sum fun i _ => (mul_log_sub_linear_bounds (hu i) (hpos i)).2
    _ = (∑ i : ι, v₁ i ^ 2 / u i) * ε ^ 2 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring

/-- Quadratic `O(ε²)` absolute remainder bound for `shannonNegEntropy (u + ε • v₁)`. -/
theorem abs_shannonNegEntropy_line_sub_le {u v₁ : ι → ℝ} {ε : ℝ}
    (hu : ∀ i : ι, 0 < u i) (hv₁ : ∑ i : ι, v₁ i = 0)
    (hpos : ∀ i : ι, 0 < u i + ε * v₁ i) :
    |shannonNegEntropy (u + ε • v₁) - shannonNegEntropy u -
        ε * ((fun i => Real.log (u i)) ⬝ᵥ v₁)| ≤
      (∑ i : ι, v₁ i ^ 2 / u i) * ε ^ 2 := by
  obtain ⟨hlo, hhi⟩ := shannonNegEntropy_line_sub_bounds hu hv₁ hpos
  rwa [abs_of_nonneg hlo]

/-- Column positive-transition support `{ℓ : ι | 0 < M ℓ j}` of `M` in column `j`. -/
noncomputable def antownColSupport (M : Matrix ι ι ℝ) (j : ι) : Finset ι := by
  classical exact Finset.univ.filter fun ℓ => 0 < M ℓ j
/-- Definitional unfolding of `antownColSupport`. -/
theorem antownColSupport_def (M : Matrix ι ι ℝ) (j : ι) :
    antownColSupport M j = (by classical exact Finset.univ.filter fun ℓ => 0 < M ℓ j) := by
  rfl
/-- Membership in `antownColSupport M j` iff `0 < M ℓ j`. -/
@[simp, grind =]
theorem mem_antownColSupport (M : Matrix ι ι ℝ) (j ℓ : ι) :
    ℓ ∈ antownColSupport M j ↔ 0 < M ℓ j := by
  classical simp [antownColSupport]
/-- Every column of a column-stochastic matrix has nonempty positive support. -/
theorem antownColSupport_nonempty_of_mem_colStochastic [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ Matrix.colStochastic ℝ ι) (j : ι) :
    (antownColSupport M j).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∀ i : ι, M i j = 0 := fun i => by
    have hle : M i j ≤ 0 := not_lt.mp fun hpos => by
      have hi : i ∈ antownColSupport M j := (mem_antownColSupport M j i).mpr hpos
      simp [hemp] at hi
    exact le_antisymm hle (Matrix.nonneg_of_mem_colStochastic hM)
  have hsum := Matrix.sum_col_of_mem_colStochastic hM j
  simp [hzero] at hsum
/-- Unnormalized Antown gradient projection onto `(C2) ∩ (C3)` for the linear objective
`P ↦ f ⬝ᵥ (G *ᵥ (P *ᵥ u))`. -/
noncomputable def antownProj (M G : Matrix ι ι ℝ) (u f : ι → ℝ) : Matrix ι ι ℝ := by
  classical
  exact Matrix.of fun i j =>
    if 0 < M i j then u j * ((f ᵥ* G) i - ((antownColSupport M j).card : ℝ)⁻¹ *
      ∑ ℓ ∈ antownColSupport M j, (f ᵥ* G) ℓ)
    else 0
/-- Definitional equality for `antownProj`. -/
theorem antownProj_def (M G : Matrix ι ι ℝ) (u f : ι → ℝ) :
    antownProj M G u f = (by
      classical
      exact Matrix.of fun i j =>
        if 0 < M i j then u j * ((f ᵥ* G) i - ((antownColSupport M j).card : ℝ)⁻¹ *
          ∑ ℓ ∈ antownColSupport M j, (f ᵥ* G) ℓ)
        else 0) := by rfl
/-- Entrywise formula for `antownProj` on positive transitions `0 < M i j`. -/
theorem antownProj_apply_of_pos {M G : Matrix ι ι ℝ} {u f : ι → ℝ} {i j : ι} (h : 0 < M i j) :
    antownProj M G u f i j = u j * ((f ᵥ* G) i - ((antownColSupport M j).card : ℝ)⁻¹ *
      ∑ ℓ ∈ antownColSupport M j, (f ᵥ* G) ℓ) := by
  classical rw [antownProj_def]; simp [h]
/-- Entrywise vanishing of `antownProj` outside positive transitions `¬ 0 < M i j`. -/
theorem antownProj_apply_of_not_pos {M G : Matrix ι ι ℝ} {u f : ι → ℝ} {i j : ι}
    (h : ¬ 0 < M i j) : antownProj M G u f i j = 0 := by
  classical rw [antownProj_def]; simp [h]
/-- Antown Lagrange-multiplier perturbation formula, zeroed when `¬ 0 < M i j` so `(C3)` holds
globally. -/
noncomputable def antownOptimalPert (M G : Matrix ι ι ℝ) (u f : ι → ℝ) (ν : ℝ) : Matrix ι ι ℝ :=
  (1 / (2 * ν)) • antownProj M G u f
/-- Definitional equality for `antownOptimalPert`. -/
theorem antownOptimalPert_def (M G : Matrix ι ι ℝ) (u f : ι → ℝ) (ν : ℝ) :
    antownOptimalPert M G u f ν = (1 / (2 * ν)) • antownProj M G u f := by rfl
/-- Entrywise formula for `antownOptimalPert` on positive entries `0 < M i j`. -/
theorem antownOptimalPert_apply_of_pos {M G : Matrix ι ι ℝ} {u f : ι → ℝ} {ν : ℝ} {i j : ι}
    (h : 0 < M i j) :
    antownOptimalPert M G u f ν i j =
      (u j / (2 * ν)) * ((∑ k : ι, f k * G k i) -
        (1 / ((antownColSupport M j).card : ℝ)) *
          ∑ ℓ ∈ antownColSupport M j, ∑ k : ι, f k * G k ℓ) := by
  rw [antownOptimalPert_def, Matrix.smul_apply, smul_eq_mul, antownProj_apply_of_pos h]
  simp only [Matrix.vecMul, dotProduct, one_div]; ring
/-- Entrywise vanishing of `antownOptimalPert` when `¬ 0 < M i j`. -/
theorem antownOptimalPert_apply_of_not_pos {M G : Matrix ι ι ℝ} {u f : ι → ℝ} {ν : ℝ} {i j : ι}
    (h : ¬ 0 < M i j) : antownOptimalPert M G u f ν i j = 0 := by
  rw [antownOptimalPert_def, Matrix.smul_apply, smul_eq_mul, antownProj_apply_of_not_pos h,
    mul_zero]
/-- `antownProj` satisfies `(C3)` unconditionally. -/
theorem satisfiesC3_antownProj (M G : Matrix ι ι ℝ) (u f : ι → ℝ) :
    SatisfiesC3 M (antownProj M G u f) := fun _ _ h0 =>
  antownProj_apply_of_not_pos (by linarith)

/-- `antownProj` satisfies `(C2)` unconditionally. -/
theorem satisfiesC2_antownProj (M G : Matrix ι ι ℝ) (u f : ι → ℝ) :
    SatisfiesC2 (antownProj M G u f) := by
  classical
  rw [satisfiesC2_iff_colSum_eq_zero]
  intro j
  have hsum_filter : (∑ i : ι, antownProj M G u f i j) =
      ∑ i ∈ antownColSupport M j,
        u j * ((f ᵥ* G) i - ((antownColSupport M j).card : ℝ)⁻¹ *
          ∑ ℓ ∈ antownColSupport M j, (f ᵥ* G) ℓ) := by
    have hzero : ∀ i : ι, i ∉ antownColSupport M j → antownProj M G u f i j = 0 := fun i hi =>
      antownProj_apply_of_not_pos (by simpa [mem_antownColSupport] using hi)
    rw [← Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi]
    exact Finset.sum_congr rfl fun i hi =>
      antownProj_apply_of_pos ((mem_antownColSupport M j i).mp hi)
  rw [hsum_filter]
  rcases (antownColSupport M j).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · have hcard_ne : ((antownColSupport M j).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hne.card_pos.ne'
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul, sub_self, mul_zero]

/-- `antownOptimalPert` satisfies `(C2)` unconditionally. -/
theorem satisfiesC2_antownOptimalPert (M G : Matrix ι ι ℝ) (u f : ι → ℝ) (ν : ℝ) :
    SatisfiesC2 (antownOptimalPert M G u f ν) :=
  ((c2c3Subspace M).smul_mem (1 / (2 * ν))
    ⟨satisfiesC2_antownProj M G u f, satisfiesC3_antownProj M G u f⟩).1

/-- `antownOptimalPert` satisfies `(C3)` unconditionally. -/
theorem satisfiesC3_antownOptimalPert (M G : Matrix ι ι ℝ) (u f : ι → ℝ) (ν : ℝ) :
    SatisfiesC3 M (antownOptimalPert M G u f ν) :=
  ((c2c3Subspace M).smul_mem (1 / (2 * ν))
    ⟨satisfiesC2_antownProj M G u f, satisfiesC3_antownProj M G u f⟩).2

/-- When `antownProj M G u f ≠ 0` and `|ν| = √(frobeniusNormSq (antownProj M G u f)) / 2`,
`antownOptimalPert M G u f ν` satisfies `(C1)`. -/
theorem satisfiesC1_antownOptimalPert {M G : Matrix ι ι ℝ} {u f : ι → ℝ} {ν : ℝ}
    (hW : antownProj M G u f ≠ 0)
    (hν : |ν| = √(frobeniusNormSq (antownProj M G u f)) / 2) :
    SatisfiesC1 (antownOptimalPert M G u f ν) := by
  set W := antownProj M G u f
  have hW_pos : 0 < frobeniusNormSq W :=
    lt_of_le_of_ne (frobeniusNormSq_nonneg W)
      (Ne.symm (mt frobeniusNormSq_eq_zero_iff.mp hW))
  rw [satisfiesC1_iff_frobeniusNormSq, antownOptimalPert_def, frobeniusNormSq_smul]
  have h2ν_sq : (2 * ν) ^ 2 = frobeniusNormSq W := by
    calc (2 * ν) ^ 2 = (2 * |ν|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      _ = (√(frobeniusNormSq W)) ^ 2 := by rw [hν]; ring_nf
      _ = frobeniusNormSq W := Real.sq_sqrt hW_pos.le
  rw [one_div, inv_pow, h2ν_sq, inv_mul_cancel₀ hW_pos.ne']

/-- **Riesz / orthogonal-projection identity**: for any matrix `M` with nonnegative entries and any
perturbation `P` satisfying `(C2)` and `(C3)`, the linear objective `f ⬝ᵥ (G *ᵥ (P *ᵥ u))` equals
the Frobenius inner product `∑ i, ∑ j, antownProj M G u f i j * P i j`. -/
theorem dotProduct_mulVec_eq_sum_antownProj_mul {M G P : Matrix ι ι ℝ} {u f : ι → ℝ}
    (hM_nn : ∀ i j : ι, 0 ≤ M i j) (hC2 : SatisfiesC2 P) (hC3 : SatisfiesC3 M P) :
    f ⬝ᵥ (G *ᵥ (P *ᵥ u)) = ∑ i : ι, ∑ j : ι, antownProj M G u f i j * P i j := by
  classical
  have hP_supp : ∀ i j : ι, i ∉ antownColSupport M j → P i j = 0 := fun i j hi => by
    rw [mem_antownColSupport] at hi
    exact hC3 i j (le_antisymm (not_lt.mp hi) (hM_nn i j))
  have hcol_supp : ∀ j : ι, ∑ i ∈ antownColSupport M j, P i j = 0 := fun j => by
    rw [← hC2.colSum_eq_zero j]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hP_supp i j hi
  have hlhs : f ⬝ᵥ (G *ᵥ (P *ᵥ u)) = ∑ j : ι, ∑ i : ι, (u j * (f ᵥ* G) i) * P i j := by
    calc f ⬝ᵥ (G *ᵥ (P *ᵥ u))
        = (f ᵥ* G) ⬝ᵥ (P *ᵥ u) := Matrix.dotProduct_mulVec f G (P *ᵥ u)
      _ = ∑ i : ι, ∑ j : ι, ((f ᵥ* G) i * u j) * P i j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : ι, ∑ i : ι, (u j * (f ᵥ* G) i) * P i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hlhs]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (∑ i : ι, u j * (f ᵥ* G) i * P i j) =
      ∑ i ∈ antownColSupport M j, u j * (f ᵥ* G) i * P i j :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [hP_supp i j hi]).symm
  have h2 : (∑ i : ι, antownProj M G u f i j * P i j) =
      ∑ i ∈ antownColSupport M j,
        u j * ((f ᵥ* G) i - ((antownColSupport M j).card : ℝ)⁻¹ *
          ∑ ℓ ∈ antownColSupport M j, (f ᵥ* G) ℓ) * P i j := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm.trans
      (Finset.sum_congr rfl fun i hi => by
        rw [antownProj_apply_of_pos ((mem_antownColSupport M j i).mp hi)])
    simp [hP_supp i j hi]
  rw [h1, h2]
  set c := ((antownColSupport M j).card : ℝ)⁻¹ * ∑ ℓ ∈ antownColSupport M j, (f ᵥ* G) ℓ
  calc ∑ i ∈ antownColSupport M j, u j * (f ᵥ* G) i * P i j
      = (∑ i ∈ antownColSupport M j, u j * (f ᵥ* G) i * P i j) -
          (u j * c) * ∑ i ∈ antownColSupport M j, P i j := by
        rw [hcol_supp j, mul_zero, sub_zero]
    _ = ∑ i ∈ antownColSupport M j, u j * ((f ᵥ* G) i - c) * P i j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- **Global maximization of linear response**: when `antownProj M G u f ≠ 0` and
`ν = √(frobeniusNormSq (antownProj M G u f)) / 2 > 0`, `P* = antownOptimalPert M G u f ν`
satisfies `(C1)–(C3)`, attains `√(frobeniusNormSq (antownProj M G u f))`, and is the **unique**
global maximizer over `(C1)–(C3)`. -/
theorem antownOptimalPert_global_max {M G : Matrix ι ι ℝ} {u f : ι → ℝ}
    (hM_nn : ∀ i j : ι, 0 ≤ M i j) (hW : antownProj M G u f ≠ 0) :
    let s := √(frobeniusNormSq (antownProj M G u f))
    let P_opt := antownOptimalPert M G u f (s / 2)
    0 < s / 2 ∧
      SatisfiesC1 P_opt ∧ SatisfiesC2 P_opt ∧ SatisfiesC3 M P_opt ∧
      f ⬝ᵥ (G *ᵥ (P_opt *ᵥ u)) = s ∧
      ∀ P : Matrix ι ι ℝ, SatisfiesC1 P → SatisfiesC2 P → SatisfiesC3 M P →
        f ⬝ᵥ (G *ᵥ (P *ᵥ u)) ≤ s ∧ (f ⬝ᵥ (G *ᵥ (P *ᵥ u)) = s ↔ P = P_opt) := by
  set W := antownProj M G u f
  have hW_pos : 0 < frobeniusNormSq W :=
    lt_of_le_of_ne (frobeniusNormSq_nonneg W) (Ne.symm (mt frobeniusNormSq_eq_zero_iff.mp hW))
  set s := √(frobeniusNormSq W)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hW_pos
  set P_opt := antownOptimalPert M G u f (s / 2)
  have hP_eq : P_opt = s⁻¹ • W := by
    change antownOptimalPert M G u f (s / 2) = s⁻¹ • W
    rw [antownOptimalPert_def]; congr 1; field_simp [hs_pos.ne']
  have hC1_opt : SatisfiesC1 P_opt :=
    satisfiesC1_antownOptimalPert hW (by rw [abs_of_pos (half_pos hs_pos)])
  have hC2_opt : SatisfiesC2 P_opt := satisfiesC2_antownOptimalPert M G u f (s / 2)
  have hC3_opt : SatisfiesC3 M P_opt := satisfiesC3_antownOptimalPert M G u f (s / 2)
  have hval_opt : f ⬝ᵥ (G *ᵥ (P_opt *ᵥ u)) = s := by
    rw [dotProduct_mulVec_eq_sum_antownProj_mul hM_nn hC2_opt hC3_opt, hP_eq]
    have hsum : (∑ i : ι, ∑ j : ι, W i j * (s⁻¹ • W) i j) = s⁻¹ * frobeniusNormSq W := by
      simp only [Matrix.smul_apply, smul_eq_mul, frobeniusNormSq_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    change ∑ i : ι, ∑ j : ι, W i j * (s⁻¹ • W) i j = s
    rw [hsum, ← Real.sq_sqrt hW_pos.le, sq, inv_mul_cancel_left₀ hs_pos.ne']
  refine ⟨half_pos hs_pos, hC1_opt, hC2_opt, hC3_opt, hval_opt, fun P hC1 hC2 hC3 => ?_⟩
  have hid : frobeniusNormSq (P_opt - P) = 2 - (2 / s) * (f ⬝ᵥ (G *ᵥ (P *ᵥ u))) := by
    have hexp : frobeniusNormSq (P_opt - P) =
        frobeniusNormSq P_opt + frobeniusNormSq P -
          2 * ∑ i : ι, ∑ j : ι, P_opt i j * P i j := by
      simp only [frobeniusNormSq_def, Matrix.sub_apply]
      calc ∑ i : ι, ∑ j : ι, (P_opt i j - P i j) ^ 2
          = ∑ i : ι, (∑ j : ι, P_opt i j ^ 2 + ∑ j : ι, P i j ^ 2 -
              2 * ∑ j : ι, P_opt i j * P i j) :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : ι, ∑ j : ι, P_opt i j ^ 2) + (∑ i : ι, ∑ j : ι, P i j ^ 2) -
              2 * ∑ i : ι, ∑ j : ι, P_opt i j * P i j := by
            rw [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hinner : (∑ i : ι, ∑ j : ι, P_opt i j * P i j) = s⁻¹ * (f ⬝ᵥ (G *ᵥ (P *ᵥ u))) := by
      rw [dotProduct_mulVec_eq_sum_antownProj_mul hM_nn hC2 hC3, hP_eq]
      change ∑ i : ι, ∑ j : ι, (s⁻¹ • W) i j * P i j = s⁻¹ * ∑ i : ι, ∑ j : ι, W i j * P i j
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hexp, (satisfiesC1_iff_frobeniusNormSq P_opt).mp hC1_opt,
      (satisfiesC1_iff_frobeniusNormSq P).mp hC1, hinner]
    ring
  have hval_diff : s - f ⬝ᵥ (G *ᵥ (P *ᵥ u)) = (s / 2) * frobeniusNormSq (P_opt - P) := by
    rw [hid]; field_simp [hs_pos.ne']
  have hnn : 0 ≤ frobeniusNormSq (P_opt - P) := frobeniusNormSq_nonneg _
  refine ⟨by nlinarith, ?_⟩
  constructor
  · intro heq
    have hzero_sq : frobeniusNormSq (P_opt - P) = 0 := by nlinarith
    exact (sub_eq_zero.mp (frobeniusNormSq_eq_zero_iff.mp hzero_sq)).symm
  · rintro rfl; exact hval_opt

/-- **Global minimization of the linear response**: with negative multiplier
`ν = -√(frobeniusNormSq (antownProj M G u f)) / 2 < 0`, `P* = antownOptimalPert M G u f ν` is the
**unique** global minimizer of `P ↦ f ⬝ᵥ (G *ᵥ (P *ᵥ u))` over `(C1)–(C3)`. -/
theorem antownOptimalPert_global_min {M G : Matrix ι ι ℝ} {u f : ι → ℝ}
    (hM_nn : ∀ i j : ι, 0 ≤ M i j) (hW : antownProj M G u f ≠ 0) :
    let s := √(frobeniusNormSq (antownProj M G u f))
    let P_min := antownOptimalPert M G u f (-(s / 2))
    (-(s / 2) < 0) ∧
      SatisfiesC1 P_min ∧ SatisfiesC2 P_min ∧ SatisfiesC3 M P_min ∧
      f ⬝ᵥ (G *ᵥ (P_min *ᵥ u)) = -s ∧
      ∀ P : Matrix ι ι ℝ, SatisfiesC1 P → SatisfiesC2 P → SatisfiesC3 M P →
        -s ≤ f ⬝ᵥ (G *ᵥ (P *ᵥ u)) ∧ (f ⬝ᵥ (G *ᵥ (P *ᵥ u)) = -s ↔ P = P_min) := by
  obtain ⟨hs_pos, hC1_max, -, -, hval_max, hopt⟩ :=
    antownOptimalPert_global_max (G := G) (u := u) (f := f) hM_nn hW
  set s := √(frobeniusNormSq (antownProj M G u f))
  set P_max := antownOptimalPert M G u f (s / 2)
  set P_min := antownOptimalPert M G u f (-(s / 2))
  have hneg_eq : P_min = -P_max := by
    dsimp [P_min, P_max]
    rw [antownOptimalPert_def, antownOptimalPert_def, ← neg_smul]; congr 1; ring
  have hval_neg : ∀ Q : Matrix ι ι ℝ, f ⬝ᵥ (G *ᵥ ((-Q) *ᵥ u)) = -(f ⬝ᵥ (G *ᵥ (Q *ᵥ u))) :=
    fun Q => by simp [Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg]
  have hC1_min : SatisfiesC1 P_min := by rw [hneg_eq]; exact hC1_max.neg
  have hval_min : f ⬝ᵥ (G *ᵥ (P_min *ᵥ u)) = -s := by rw [hneg_eq, hval_neg, hval_max]
  refine ⟨neg_lt_zero.mpr hs_pos, hC1_min,
    satisfiesC2_antownOptimalPert M G u f (-(s / 2)),
    satisfiesC3_antownOptimalPert M G u f (-(s / 2)), hval_min, fun P hC1 hC2 hC3 => ?_⟩
  have hC2_neg : SatisfiesC2 (-P) := by rw [satisfiesC2_iff, Matrix.vecMul_neg, hC2, neg_zero]
  have hC3_neg : SatisfiesC3 M (-P) := fun i j hm => by simp [hC3 i j hm]
  obtain ⟨hle, heq_iff⟩ := hopt (-P) hC1.neg hC2_neg hC3_neg
  rw [hval_neg] at hle heq_iff
  refine ⟨by linarith, ⟨fun heq => ?_, fun heq => heq ▸ hval_min⟩⟩
  have h1 : -P = P_max := heq_iff.mp (by linarith)
  rw [← neg_neg P, h1]; exact hneg_eq.symm

/-- **Finite-time entropy linear response**: at any finite horizon `t : ℕ`,
`ε ↦ shannonNegEntropy (((M + ε • P) ^ (t + 1)) *ᵥ u)` has derivative
`(fun i => Real.log (u i)) ⬝ᵥ (deflatedPowSum M u t *ᵥ (P *ᵥ u))` at `ε = 0`. -/
theorem hasDerivAt_shannonNegEntropy_pow_succ_at_zero [DecidableEq ι] {M P : Matrix ι ι ℝ}
    {u : ι → ℝ} (hM : M ∈ Matrix.colStochastic ℝ ι) (hMu : M *ᵥ u = u)
    (hu : ∀ i : ι, 0 < u i) (hC2 : SatisfiesC2 P) (t : ℕ) :
    HasDerivAt (fun ε : ℝ => shannonNegEntropy (((M + ε • P) ^ (t + 1)) *ᵥ u))
      ((fun i => Real.log (u i)) ⬝ᵥ (deflatedPowSum M u t *ᵥ (P *ᵥ u))) 0 := by
  have hv_deriv := hasDerivAt_pow_succ_mulVec_at_zero M P hMu t
  rw [← deflatedPowSum_mulVec_of_colSum_eq_zero M P u t hC2.colSum_eq_zero] at hv_deriv
  have hv0 : ((M + (0 : ℝ) • P) ^ (t + 1)) *ᵥ u = u := by
    rw [zero_smul, add_zero]
    have hpow : ∀ n : ℕ, M ^ n *ᵥ u = u := fun n => by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hMu]
    exact hpow (t + 1)
  set v₁ := deflatedPowSum M u t *ᵥ (P *ᵥ u)
  have hd : ∀ i : ι, HasDerivAt
      (fun ε : ℝ => (((M + ε • P) ^ (t + 1)) *ᵥ u) i *
        Real.log ((((M + ε • P) ^ (t + 1)) *ᵥ u) i))
      (Real.log (u i) * v₁ i + v₁ i) 0 := fun i => by
    have hvi : HasDerivAt (fun ε : ℝ => (((M + ε • P) ^ (t + 1)) *ᵥ u) i) (v₁ i) 0 :=
      (hasDerivAt_pi.mp hv_deriv) i
    have hv0_i : (((M + (0 : ℝ) • P) ^ (t + 1)) *ᵥ u) i = u i := congrFun hv0 i
    have hcomp : HasDerivAt
        (fun ε : ℝ => (((M + ε • P) ^ (t + 1)) *ᵥ u) i *
          Real.log ((((M + ε • P) ^ (t + 1)) *ᵥ u) i))
        ((Real.log ((((M + (0 : ℝ) • P) ^ (t + 1)) *ᵥ u) i) + 1) * v₁ i) 0 :=
      (Real.hasDerivAt_mul_log (by rw [hv0_i]; exact (hu i).ne')).comp 0 hvi
    rw [hv0_i] at hcomp; convert hcomp using 1; ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) => hd i
  rw [Finset.sum_add_distrib, sum_deflatedPowSum_mulVec_of_satisfiesC2 hM hC2 t, add_zero] at hsum
  simpa [shannonNegEntropy_def, dotProduct] using hsum
/-- **Finite-time global maximization**: substituting `G = deflatedPowSum M u t` in
`antownOptimalPert` uniquely maximizes `f ⬝ᵥ (deflatedPowSum M u t *ᵥ (P *ᵥ u))` over
`(C1)–(C3)`. -/
theorem antownOptimalPert_deflatedPowSum_global_max [DecidableEq ι] {M : Matrix ι ι ℝ}
    {u f : ι → ℝ} {t : ℕ} (hM_nn : ∀ i j : ι, 0 ≤ M i j)
    (hW : antownProj M (deflatedPowSum M u t) u f ≠ 0) :
    let s := √(frobeniusNormSq (antownProj M (deflatedPowSum M u t) u f))
    let P_opt := antownOptimalPert M (deflatedPowSum M u t) u f (s / 2)
    SatisfiesC1 P_opt ∧ SatisfiesC2 P_opt ∧ SatisfiesC3 M P_opt ∧
      f ⬝ᵥ (deflatedPowSum M u t *ᵥ (P_opt *ᵥ u)) = s ∧
      ∀ P : Matrix ι ι ℝ, SatisfiesC1 P → SatisfiesC2 P → SatisfiesC3 M P →
        f ⬝ᵥ (deflatedPowSum M u t *ᵥ (P *ᵥ u)) ≤ s ∧
          (f ⬝ᵥ (deflatedPowSum M u t *ᵥ (P *ᵥ u)) = s ↔ P = P_opt) :=
  (antownOptimalPert_global_max (G := deflatedPowSum M u t) (u := u) (f := f) hM_nn hW).2
/-- **Finite-time global minimization**: substituting `G = deflatedPowSum M u t` with negative
multiplier uniquely minimizes `f ⬝ᵥ (deflatedPowSum M u t *ᵥ (P *ᵥ u))` over `(C1)–(C3)`. -/
theorem antownOptimalPert_deflatedPowSum_global_min [DecidableEq ι] {M : Matrix ι ι ℝ}
    {u f : ι → ℝ} {t : ℕ} (hM_nn : ∀ i j : ι, 0 ≤ M i j)
    (hW : antownProj M (deflatedPowSum M u t) u f ≠ 0) :
    let s := √(frobeniusNormSq (antownProj M (deflatedPowSum M u t) u f))
    let P_min := antownOptimalPert M (deflatedPowSum M u t) u f (-(s / 2))
    SatisfiesC1 P_min ∧ SatisfiesC2 P_min ∧ SatisfiesC3 M P_min ∧
      f ⬝ᵥ (deflatedPowSum M u t *ᵥ (P_min *ᵥ u)) = -s ∧
      ∀ P : Matrix ι ι ℝ, SatisfiesC1 P → SatisfiesC2 P → SatisfiesC3 M P →
        -s ≤ f ⬝ᵥ (deflatedPowSum M u t *ᵥ (P *ᵥ u)) ∧
          (f ⬝ᵥ (deflatedPowSum M u t *ᵥ (P *ᵥ u)) = -s ↔ P = P_min) :=
  (antownOptimalPert_global_min (G := deflatedPowSum M u t) (u := u) (f := f) hM_nn hW).2

end EntropyLinearResponse

/-! ### 3. Kullback–Leibler divergence, Taylor bounds, Kronecker & SVD -/
section KLOptimization
variable {ι : Type*} [Fintype ι]
private lemma hasDerivAt_kl_summand {a b w : ℝ} {ε : ℝ} (hw : 0 < w) (hab : 0 < a + ε * b) :
    HasDerivAt (fun t : ℝ => (a + t * b) * Real.log ((a + t * b) / w))
      (b * (Real.log ((a + ε * b) / w) + 1)) ε := by
  have hlin : HasDerivAt (fun t : ℝ => a + t * b) b ε := by
    simpa using ((hasDerivAt_id ε).mul_const b).const_add a
  have hdiv : HasDerivAt (fun t : ℝ => (a + t * b) / w) (b / w) ε := hlin.div_const w
  have hlog : HasDerivAt (fun t : ℝ => Real.log ((a + t * b) / w))
      (((a + ε * b) / w)⁻¹ * (b / w)) ε := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log (div_pos hab hw).ne').comp ε hdiv
  have hprod := hlin.mul hlog
  convert hprod using 1
  have hab' : a + b * ε ≠ 0 := by linarith
  rw [inv_div, mul_add, mul_one]; congr 1; field_simp [hab', hw.ne']
/-- First derivative of `ε ↦ InformationTheory.discreteKLDiv (u + ε • v₁) u` at `ε = 0` vanishes
whenever `∀ i, 0 < u i` and `∑ i, v₁ i = 0`. -/
theorem hasDerivAt_discreteKLDiv_line_at_zero {u v₁ : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) (hv₁ : ∑ i : ι, v₁ i = 0) :
    HasDerivAt (fun ε : ℝ => InformationTheory.discreteKLDiv (u + ε • v₁) u) 0 0 := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    hasDerivAt_kl_summand (a := u i) (b := v₁ i) (w := u i) (ε := 0) (hu i) (by simp [hu i])
  have hval : (∑ i : ι, v₁ i * (Real.log ((u i + 0 * v₁ i) / u i) + 1)) = 0 := by
    have hsimp : ∀ i : ι, v₁ i * (Real.log ((u i + 0 * v₁ i) / u i) + 1) = v₁ i := fun i => by
      simp [div_self (hu i).ne']
    simp_rw [hsimp, hv₁]
  rw [hval] at hsum; simpa [InformationTheory.discreteKLDiv_eq_sum] using hsum
/-- Second derivative at `ε = 0` of `ε ↦ InformationTheory.discreteKLDiv (u + ε • v₁) u` equals
`∑ i, v₁ i ^ 2 / u i`. -/
theorem hasDerivAt_deriv_discreteKLDiv_line_at_zero {u v₁ : ι → ℝ} (hu : ∀ i : ι, 0 < u i) :
    HasDerivAt (deriv fun ε : ℝ => InformationTheory.discreteKLDiv (u + ε • v₁) u)
      (∑ i : ι, v₁ i ^ 2 / u i) 0 := by
  have hev_pos : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i : ι, 0 < u i + ε * v₁ i := by
    rw [eventually_all]; intro i
    exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (lt_mem_nhds (by simpa using hu i))
  have hev_deriv : (deriv fun ε : ℝ => InformationTheory.discreteKLDiv (u + ε • v₁) u) =ᶠ[𝓝 0]
      fun ε : ℝ => ∑ i : ι, v₁ i * (Real.log ((u i + ε * v₁ i) / u i) + 1) := by
    filter_upwards [hev_pos] with ε hε
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      hasDerivAt_kl_summand (hu i) (hε i)
    simpa only [InformationTheory.discreteKLDiv_eq_sum, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] using hd.deriv
  have hd2 : HasDerivAt (fun ε : ℝ => ∑ i : ι, v₁ i * (Real.log ((u i + ε * v₁ i) / u i) + 1))
      (∑ i : ι, v₁ i ^ 2 / u i) 0 := by
    have hterm : ∀ i : ι, HasDerivAt
        (fun ε : ℝ => v₁ i * (Real.log ((u i + ε * v₁ i) / u i) + 1))
        (v₁ i ^ 2 / u i) 0 := fun i => by
      have hlin : HasDerivAt (fun ε : ℝ => (u i + ε * v₁ i) / u i) (v₁ i / u i) 0 := by
        simpa [div_eq_mul_inv] using
          (((hasDerivAt_id (0 : ℝ)).mul_const (v₁ i)).const_add (u i)).mul_const (u i)⁻¹
      have hlog : HasDerivAt (fun ε : ℝ => Real.log ((u i + ε * v₁ i) / u i) + 1)
          (((u i + 0 * v₁ i) / u i)⁻¹ * (v₁ i / u i)) 0 :=
        ((Real.hasDerivAt_log (by simp [div_self (hu i).ne'])).comp 0 hlin).add_const 1
      have hmul := hlog.const_mul (v₁ i)
      convert hmul using 1
      simp [div_self (hu i).ne']; ring
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
  exact hd2.congr_of_eventuallyEq hev_deriv

private lemma abs_one_add_mul_log_sub_quad_le {s δ : ℝ} (hδ_pos : 0 < δ) (_ : δ ≤ 1)
    (hs : δ ≤ 1 + s) : |(1 + s) * Real.log (1 + s) - s - s ^ 2 / 2| ≤ |s| ^ 3 / δ := by
  let I : Set ℝ := Set.uIcc 0 s
  have hconv : Convex ℝ I := convex_uIcc 0 s
  have hI_bounds : ∀ x ∈ I, δ ≤ 1 + x ∧ |x| ≤ |s| := fun x hx => by
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h0x, hxs⟩ | ⟨hsx, hx0⟩
    · exact ⟨by linarith, by rw [abs_of_nonneg h0x, abs_of_nonneg (h0x.trans hxs)]; exact hxs⟩
    · exact ⟨by linarith, by rw [abs_of_nonpos hx0, abs_of_nonpos (hsx.trans hx0)]; linarith⟩
  let φ' : ℝ → ℝ := fun x => Real.log (1 + x) - x
  have hφ'_deriv : ∀ x ∈ I, HasDerivWithinAt φ' (-x / (1 + x)) I x := fun x hx => by
    have hpos : 0 < 1 + x := lt_of_lt_of_le hδ_pos (hI_bounds x hx).1
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹ * 1) x :=
      (Real.hasDerivAt_log hpos.ne').comp x ((hasDerivAt_id x).const_add 1)
    have hd : HasDerivAt φ' ((1 + x)⁻¹ * 1 - 1) x := hlog.sub (hasDerivAt_id x)
    have heq : (1 + x)⁻¹ * 1 - 1 = -x / (1 + x) := by field_simp [hpos.ne']; ring
    exact heq ▸ hd.hasDerivWithinAt
  have hφ'_bound : ∀ x ∈ I, ‖-x / (1 + x)‖ ≤ |s| / δ := fun x hx => by
    obtain ⟨h1x, hxs⟩ := hI_bounds x hx
    have hpos : 0 < 1 + x := lt_of_lt_of_le hδ_pos h1x
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos]
    exact div_le_div₀ (abs_nonneg s) hxs hδ_pos h1x
  have hφ'_le : ∀ x ∈ I, ‖φ' x‖ ≤ |s| ^ 2 / δ := fun x hx => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ'_deriv hφ'_bound hconv
      Set.left_mem_uIcc hx
    have hφ'0 : φ' 0 = 0 := by simp [φ']
    rw [hφ'0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    calc ‖φ' x‖ ≤ |s| / δ * |x| := hmvt
      _ ≤ |s| / δ * |s| := mul_le_mul_of_nonneg_left (hI_bounds x hx).2
          (div_nonneg (abs_nonneg s) hδ_pos.le)
      _ = |s| ^ 2 / δ := by ring
  let φ : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x - x ^ 2 / 2
  have hφ_deriv : ∀ x ∈ I, HasDerivWithinAt φ (φ' x) I x := fun x hx => by
    have hpos : 0 < 1 + x := lt_of_lt_of_le hδ_pos (hI_bounds x hx).1
    have h1 : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y)) (Real.log (1 + x) + 1) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_mul_log hpos.ne').comp x ((hasDerivAt_id x).const_add 1)
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      convert ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
    have hd := (h1.sub (hasDerivAt_id x)).sub h2
    have heq : Real.log (1 + x) + 1 - 1 - x = φ' x := by simp [φ']
    exact heq ▸ hd.hasDerivWithinAt
  have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ'_le hconv
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt2
  exact hmvt2.trans_eq (by ring)

/-- **Second-order Taylor expansion of KL divergence with explicit `O(|ε|³)` bound**. -/
theorem abs_discreteKLDiv_line_sub_quad_le {u v₁ : ι → ℝ} {ε c : ℝ}
    (hu : ∀ i : ι, 0 < u i) (hv₁ : ∑ i : ι, v₁ i = 0)
    (hc_pos : 0 < c) (hc_le : c ≤ 1) (hlo : ∀ i : ι, c * u i ≤ u i + ε * v₁ i) :
    |InformationTheory.discreteKLDiv (u + ε • v₁) u -
        (ε ^ 2 / 2) * ∑ i : ι, v₁ i ^ 2 / u i| ≤
      (∑ i : ι, |v₁ i| ^ 3 / (c * u i ^ 2)) * |ε| ^ 3 := by
  have hdecomp : InformationTheory.discreteKLDiv (u + ε • v₁) u -
      (ε ^ 2 / 2) * ∑ i : ι, v₁ i ^ 2 / u i =
      ∑ i : ι, u i * ((1 + ε * v₁ i / u i) * Real.log (1 + ε * v₁ i / u i) -
        ε * v₁ i / u i - (ε * v₁ i / u i) ^ 2 / 2) := by
    rw [InformationTheory.discreteKLDiv_eq_sum]
    have hzero : ε * ∑ i : ι, v₁ i = 0 := by rw [hv₁, mul_zero]
    calc (∑ i : ι, (u i + ε * v₁ i) * Real.log ((u i + ε * v₁ i) / u i)) -
          (ε ^ 2 / 2) * ∑ i : ι, v₁ i ^ 2 / u i
        = (∑ i : ι, (u i + ε * v₁ i) * Real.log ((u i + ε * v₁ i) / u i)) -
            ε * (∑ i : ι, v₁ i) - (ε ^ 2 / 2) * ∑ i : ι, v₁ i ^ 2 / u i := by rw [hzero, sub_zero]
      _ = ∑ i : ι, ((u i + ε * v₁ i) * Real.log ((u i + ε * v₁ i) / u i) -
            ε * v₁ i - (ε ^ 2 / 2) * (v₁ i ^ 2 / u i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ = ∑ i : ι, u i * ((1 + ε * v₁ i / u i) * Real.log (1 + ε * v₁ i / u i) -
            ε * v₁ i / u i - (ε * v₁ i / u i) ^ 2 / 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hquot : (u i + ε * v₁ i) / u i = 1 + ε * v₁ i / u i := by field_simp [(hu i).ne']
          rw [hquot]; field_simp [(hu i).ne']
  rw [hdecomp]
  calc |∑ i : ι, u i * ((1 + ε * v₁ i / u i) * Real.log (1 + ε * v₁ i / u i) -
          ε * v₁ i / u i - (ε * v₁ i / u i) ^ 2 / 2)|
      ≤ ∑ i : ι, u i * |(1 + ε * v₁ i / u i) * Real.log (1 + ε * v₁ i / u i) -
          ε * v₁ i / u i - (ε * v₁ i / u i) ^ 2 / 2| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_pos (hu i)])
    _ ≤ ∑ i : ι, u i * (|ε * v₁ i / u i| ^ 3 / c) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hu i).le
        refine abs_one_add_mul_log_sub_quad_le hc_pos hc_le ?_
        have hdiv := (div_le_div_iff_of_pos_right (hu i)).mpr (hlo i)
        have h1 : c * u i / u i = c := mul_div_cancel_right₀ c (hu i).ne'
        have h2 : (u i + ε * v₁ i) / u i = 1 + ε * v₁ i / u i := by field_simp [(hu i).ne']
        rwa [h1, h2] at hdiv
    _ = (∑ i : ι, |v₁ i| ^ 3 / (c * u i ^ 2)) * |ε| ^ 3 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_div, abs_mul, abs_of_pos (hu i)]; field_simp [(hu i).ne', hc_pos.ne']

/-- Specialization of `abs_discreteKLDiv_line_sub_quad_le` on `|ε * v₁ i| ≤ u i / 2`
(`c = 1 / 2`). -/
theorem abs_discreteKLDiv_line_sub_quad_le_half {u v₁ : ι → ℝ} {ε : ℝ}
    (hu : ∀ i : ι, 0 < u i) (hv₁ : ∑ i : ι, v₁ i = 0)
    (hball : ∀ i : ι, |ε * v₁ i| ≤ u i / 2) :
    |InformationTheory.discreteKLDiv (u + ε • v₁) u -
        (ε ^ 2 / 2) * ∑ i : ι, v₁ i ^ 2 / u i| ≤
      (2 * ∑ i : ι, |v₁ i| ^ 3 / u i ^ 2) * |ε| ^ 3 := by
  have h := abs_discreteKLDiv_line_sub_quad_le (u := u) (v₁ := v₁) (ε := ε) (c := 1 / 2) hu hv₁
    (by norm_num) (by norm_num) fun i => by linarith [(abs_le.mp (hball i)).1]
  refine h.trans_eq ?_; congr 1
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- Exact nonlinear stationary KL response limit along `perturbedStationary M P u ε`. -/
theorem tendsto_inv_sq_mul_discreteKLDiv_perturbedStationary [DecidableEq ι]
    {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hM_col : ∀ j : ι, ∑ i : ι, M i j = 1)
    (hMu : M *ᵥ u = u) (hu : ∀ i : ι, 0 < u i) (hu_sum : ∑ i : ι, u i = 1)
    (hC2 : SatisfiesC2 P) :
    Tendsto
      (fun ε : ℝ => (ε ^ 2)⁻¹ *
        InformationTheory.discreteKLDiv (perturbedStationary M P u ε) u)
      (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * ∑ i : ι, (genInv M u *ᵥ (P *ᵥ u)) i ^ 2 / u i)) := by
  set v₁ := genInv M u *ᵥ (P *ᵥ u)
  let s : ℝ → ι → ℝ := slope (perturbedStationary M P u) 0
  have hv0 : perturbedStationary M P u 0 = u := perturbedStationary_zero hMT hMu hu_sum
  have hs_lim : Tendsto s (𝓝[≠] 0) (𝓝 v₁) :=
    hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_perturbedStationary_at_zero hMT hM_col hMu hu_sum hC2.colSum_eq_zero)
  let B : ℝ → Matrix ι ι ℝ := fun ε => 1 - (M + ε • P) + Matrix.of fun i (_ : ι) => u i
  have hB0_unit : IsUnit (B 0) := by
    simpa [B] using (isUnit_one_sub_add_constCol hMT hMu hu_sum).1
  have hB_cont : Continuous B :=
    (continuous_const.sub (continuous_const.add (continuous_id.smul continuous_const))).add
      continuous_const
  have hev_unit : ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (B ε) := by
    have hdet0 : (B 0).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hB0_unit)
    exact (hB_cont.matrix_det.continuousAt.eventually_ne hdet0).mono fun ε hne =>
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
  have hv_lim : Tendsto (perturbedStationary M P u) (𝓝[≠] 0) (𝓝 u) := by
    have hd := (hasDerivAt_perturbedStationary_at_zero hMT hM_col hMu hu_sum
      hC2.colSum_eq_zero).continuousAt
    have h0 := hd.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    rwa [hv0] at h0
  have hev_ball : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i : ι, (1 / 2 : ℝ) * u i ≤
      perturbedStationary M P u ε i := by
    rw [eventually_all]; intro i
    have hpi : Tendsto (fun ε : ℝ => perturbedStationary M P u ε i) (𝓝[≠] 0) (𝓝 (u i)) :=
      (tendsto_pi_nhds.mp hv_lim) i
    exact (hpi.eventually (lt_mem_nhds (by linarith [hu i]))).mono fun ε h => h.le
  have hquad_lim : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) * ∑ i : ι, s ε i ^ 2 / u i)
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) * ∑ i : ι, v₁ i ^ 2 / u i)) :=
    tendsto_const_nhds.mul <| tendsto_finsetSum Finset.univ fun i _ =>
      (((tendsto_pi_nhds.mp hs_lim) i).pow 2).div_const (u i)
  have herr_lim : Tendsto
      (fun ε : ℝ => (2 * ∑ i : ι, |s ε i| ^ 3 / u i ^ 2) * |ε|) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => 2 * ∑ i : ι, |s ε i| ^ 3 / u i ^ 2) (𝓝[≠] 0)
        (𝓝 (2 * ∑ i : ι, |v₁ i| ^ 3 / u i ^ 2)) :=
      tendsto_const_nhds.mul <| tendsto_finsetSum Finset.univ fun i _ =>
        ((((tendsto_pi_nhds.mp hs_lim) i).abs).pow 3).div_const (u i ^ 2)
    have h2 : Tendsto (fun ε : ℝ => |ε|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt abs (0 : ℝ) := continuous_abs.continuousAt
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h1.mul h2
  have hdiff_zero : Tendsto
      (fun ε : ℝ => (ε ^ 2)⁻¹ *
          InformationTheory.discreteKLDiv (perturbedStationary M P u ε) u -
        (1 / 2 : ℝ) * ∑ i : ι, s ε i ^ 2 / u i)
      (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ herr_lim
    filter_upwards [nhdsWithin_le_nhds hev_unit, hev_ball, self_mem_nhdsWithin] with ε hU hlo hε0
    have hv_eq : perturbedStationary M P u ε = u + ε • s ε := by
      ext i; simp [s, slope_def_module, hv0, smul_inv_smul₀ hε0]
    have hs_sum : ∑ i : ι, s ε i = 0 := by
      have hv_sum := (perturbedStationary_spec hM_col hC2.colSum_eq_zero hu_sum hU).1
      have hmul : ε * ∑ i : ι, s ε i = 0 := by
        rw [Finset.mul_sum]
        calc ∑ i : ι, ε * s ε i
            = ∑ i : ι, (perturbedStationary M P u ε i - u i) :=
              Finset.sum_congr rfl fun i _ => by
                have hi := congrFun hv_eq i
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi; linarith
          _ = 0 := by rw [Finset.sum_sub_distrib, hv_sum, hu_sum, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left hε0
    have hb := abs_discreteKLDiv_line_sub_quad_le (u := u) (v₁ := s ε) (ε := ε) (c := 1 / 2)
      hu hs_sum (by norm_num) (by norm_num) fun i => by
        have hi := congrFun hv_eq i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi; linarith [hlo i]
    rw [← hv_eq] at hb
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε0
    rw [Real.norm_eq_abs]
    have hscale : |(ε ^ 2)⁻¹ * InformationTheory.discreteKLDiv (perturbedStationary M P u ε) u -
        (1 / 2 : ℝ) * ∑ i : ι, s ε i ^ 2 / u i| =
        (ε ^ 2)⁻¹ * |InformationTheory.discreteKLDiv (perturbedStationary M P u ε) u -
          (ε ^ 2 / 2) * ∑ i : ι, s ε i ^ 2 / u i| := by
      rw [← abs_of_pos (inv_pos.mpr hε2_pos), ← abs_mul]; congr 1
      have h1 : (ε ^ 2)⁻¹ * (ε ^ 2 / 2) = (1 / 2 : ℝ) := by
        rw [← mul_div_assoc, inv_mul_cancel₀ hε2_pos.ne', one_div]
      rw [mul_sub, ← mul_assoc, h1, abs_of_pos (inv_pos.mpr hε2_pos)]
    rw [hscale]
    calc (ε ^ 2)⁻¹ * |InformationTheory.discreteKLDiv (perturbedStationary M P u ε) u -
            (ε ^ 2 / 2) * ∑ i : ι, s ε i ^ 2 / u i|
        ≤ (ε ^ 2)⁻¹ * ((∑ i : ι, |s ε i| ^ 3 / ((1 / 2 : ℝ) * u i ^ 2)) * |ε| ^ 3) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hε2_pos.le)
      _ = (2 * ∑ i : ι, |s ε i| ^ 3 / u i ^ 2) * |ε| := by
          have habs3 : |ε| ^ 3 = ε ^ 2 * |ε| := by rw [pow_succ, sq_abs]
          have hsum_eq : (∑ i : ι, |s ε i| ^ 3 / ((1 / 2 : ℝ) * u i ^ 2)) =
              2 * ∑ i : ι, |s ε i| ^ 3 / u i ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [habs3, hsum_eq]
          calc (ε ^ 2)⁻¹ * ((2 * ∑ i : ι, |s ε i| ^ 3 / u i ^ 2) * (ε ^ 2 * |ε|))
              = ((ε ^ 2)⁻¹ * ε ^ 2) * (2 * ∑ i : ι, |s ε i| ^ 3 / u i ^ 2) * |ε| := by ring
            _ = (2 * ∑ i : ι, |s ε i| ^ 3 / u i ^ 2) * |ε| := by
                rw [inv_mul_cancel₀ hε2_pos.ne', one_mul]
  simpa using hdiff_zero.add hquad_lim

/-- Diagonal square-root matrix `D = Matrix.diagonal (fun i => √(u i))`. -/
noncomputable def sqrtDiag [DecidableEq ι] (u : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i => √(u i)

omit [Fintype ι] in
/-- Definitional equality for `sqrtDiag`. -/
theorem sqrtDiag_def [DecidableEq ι] (u : ι → ℝ) :
    sqrtDiag u = Matrix.diagonal fun i => √(u i) := by rfl

omit [Fintype ι] in
/-- Diagonal entry formula for `sqrtDiag`. -/
@[simp, grind =]
theorem sqrtDiag_apply_self [DecidableEq ι] (u : ι → ℝ) (i : ι) :
    sqrtDiag u i i = √(u i) := by simp [sqrtDiag_def]

/-- Inverse of `sqrtDiag u` when `∀ i, 0 < u i`. -/
theorem inv_sqrtDiag [DecidableEq ι] {u : ι → ℝ} (hu : ∀ i : ι, 0 < u i) :
    (sqrtDiag u)⁻¹ = Matrix.diagonal fun i => (√(u i))⁻¹ := by
  rw [sqrtDiag_def]
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hu i)).ne']
  · simp [hij]

/-- Weighted `2`-norm identity `(1 / 2) ∑ i, v₁ i ^ 2 / u i = (1 / 2) ‖D⁻¹ v₁‖₂²`. -/
theorem half_sum_sq_div_eq_norm_inv_sqrtDiag_sq [DecidableEq ι] {u : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) (v₁ : ι → ℝ) :
    (1 / 2 : ℝ) * ∑ i : ι, v₁ i ^ 2 / u i =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((sqrtDiag u)⁻¹ *ᵥ v₁)‖ ^ 2 := by
  congr 1; rw [inv_sqrtDiag hu, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
  rw [mul_pow, inv_pow, Real.sq_sqrt (hu i).le, div_eq_inv_mul]

/-- Matrix weighted `2`-norm identity:
`(1 / 2) ∑_i (1 / u_i) (∑_j ∑_ℓ G_{iℓ} P_{ℓj} u_j)² = (1 / 2) ‖D⁻¹ G P u‖₂²`. -/
theorem klQuadForm_eq_norm_inv_sqrtDiag_mulVec_sq [DecidableEq ι] {G P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) :
    (1 / 2 : ℝ) * ∑ i : ι, (1 / u i) * (∑ j : ι, ∑ ℓ : ι, G i ℓ * P ℓ j * u j) ^ 2 =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((sqrtDiag u)⁻¹ *ᵥ (G *ᵥ (P *ᵥ u)))‖ ^ 2 := by
  rw [← half_sum_sq_div_eq_norm_inv_sqrtDiag_sq hu (G *ᵥ (P *ᵥ u))]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  have hentry : (G *ᵥ (P *ᵥ u)) i = ∑ j : ι, ∑ ℓ : ι, G i ℓ * P ℓ j * u j := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => by ring
  rw [hentry]; ring
/-- Exact decomposition of target KL divergence `D_KL(u + ε • v₁, w)`. -/
theorem discreteKLDiv_line_target_decomp {u w v₁ : ι → ℝ} {ε : ℝ}
    (hu : ∀ i : ι, 0 < u i) (hw : ∀ i : ι, 0 < w i) (hpos : ∀ i : ι, 0 < u i + ε * v₁ i) :
    InformationTheory.discreteKLDiv (u + ε • v₁) w =
      InformationTheory.discreteKLDiv u w + ε * ∑ i : ι, v₁ i * Real.log (u i / w i) +
        InformationTheory.discreteKLDiv (u + ε • v₁) u := by
  simp only [InformationTheory.discreteKLDiv_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hquot : (u i + ε * v₁ i) / w i = ((u i + ε * v₁ i) / u i) * (u i / w i) := by
    field_simp [(hu i).ne', (hw i).ne']
  rw [hquot, Real.log_mul (div_pos (hpos i) (hu i)).ne' (div_pos (hu i) (hw i)).ne']; ring
/-- First derivative at `ε = 0` of target KL divergence `ε ↦ D_KL(u + ε • v₁, w)`. -/
theorem hasDerivAt_discreteKLDiv_target_at_zero {u w v₁ : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) (hw : ∀ i : ι, 0 < w i) :
    HasDerivAt (fun ε : ℝ => InformationTheory.discreteKLDiv (u + ε • v₁) w)
      (∑ i : ι, v₁ i * (Real.log (u i / w i) + 1)) 0 := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    hasDerivAt_kl_summand (a := u i) (b := v₁ i) (w := w i) (ε := 0) (hw i) (by simp [hu i])
  simpa [InformationTheory.discreteKLDiv_eq_sum] using hsum
/-- Second-order Taylor bound around `ε = 0` for target KL divergence `D_KL(u + ε • v₁, w)`. -/
theorem abs_discreteKLDiv_target_sub_taylor_le {u w v₁ : ι → ℝ} {ε c : ℝ}
    (hu : ∀ i : ι, 0 < u i) (hw : ∀ i : ι, 0 < w i) (hv₁ : ∑ i : ι, v₁ i = 0)
    (hc_pos : 0 < c) (hc_le : c ≤ 1) (hlo : ∀ i : ι, c * u i ≤ u i + ε * v₁ i) :
    |InformationTheory.discreteKLDiv (u + ε • v₁) w -
        (InformationTheory.discreteKLDiv u w + ε * ∑ i : ι, v₁ i * Real.log (u i / w i) +
          (ε ^ 2 / 2) * ∑ i : ι, v₁ i ^ 2 / u i)| ≤
      (∑ i : ι, |v₁ i| ^ 3 / (c * u i ^ 2)) * |ε| ^ 3 := by
  have hpos : ∀ i : ι, 0 < u i + ε * v₁ i := fun i => lt_of_lt_of_le (mul_pos hc_pos (hu i)) (hlo i)
  rw [discreteKLDiv_line_target_decomp hu hw hpos]
  have hcancel : InformationTheory.discreteKLDiv u w + ε * ∑ i : ι, v₁ i * Real.log (u i / w i) +
      InformationTheory.discreteKLDiv (u + ε • v₁) u -
      (InformationTheory.discreteKLDiv u w + ε * ∑ i : ι, v₁ i * Real.log (u i / w i) +
        (ε ^ 2 / 2) * ∑ i : ι, v₁ i ^ 2 / u i) =
      InformationTheory.discreteKLDiv (u + ε • v₁) u - (ε ^ 2 / 2) * ∑ i : ι, v₁ i ^ 2 / u i := by
    ring
  rw [hcancel]; exact abs_discreteKLDiv_line_sub_quad_le hu hv₁ hc_pos hc_le hlo
/-- Expansion of target KL divergence `D_KL(u + ε • v₁, w)` around `w > 0` using `sqrtDiag w`. -/
theorem abs_discreteKLDiv_target_sub_norm_sqrtDiag_target_le [DecidableEq ι]
    {u w v₁ : ι → ℝ} {ε c : ℝ}
    (hw : ∀ i : ι, 0 < w i) (hu_sum : ∑ i : ι, u i = 1) (hw_sum : ∑ i : ι, w i = 1)
    (hv₁ : ∑ i : ι, v₁ i = 0) (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (hlo : ∀ i : ι, c * w i ≤ u i + ε * v₁ i) :
    |InformationTheory.discreteKLDiv (u + ε • v₁) w -
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((sqrtDiag w)⁻¹ *ᵥ ((u - w) + ε • v₁))‖ ^ 2| ≤
      ∑ i : ι, |(u i - w i) + ε * v₁ i| ^ 3 / (c * w i ^ 2) := by
  set δ : ι → ℝ := (u - w) + ε • v₁
  have hsum_δ : ∑ i : ι, δ i = 0 := by
    simp only [δ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum, hw_sum, hv₁, mul_zero, sub_self, add_zero]
  have hshift : u + ε • v₁ = w + (1 : ℝ) • δ := by ext i; simp [δ]; ring
  rw [hshift, ← half_sum_sq_div_eq_norm_inv_sqrtDiag_sq hw δ]
  have hb := abs_discreteKLDiv_line_sub_quad_le (u := w) (v₁ := δ) (ε := 1) (c := c)
    hw hsum_δ hc_pos hc_le fun i => by
      have hi := hlo i
      have heq : w i + 1 * δ i = u i + ε * v₁ i := by simp [δ]; ring
      linarith
  simpa [δ] using hb

/-- Direct Kronecker-product vectorization identity for `(uᵀ ⊗ [D⁻¹ G]) *ᵥ P.vec`. -/
theorem kronecker_unit_mulVec_vec_apply [DecidableEq ι] (G P : Matrix ι ι ℝ) (u : ι → ℝ) (i : ι) :
    (((Matrix.of fun (_ : Unit) (j : ι) => u j) ⊗ₖ ((sqrtDiag u)⁻¹ * G)) *ᵥ P.vec) ((), i) =
      ((sqrtDiag u)⁻¹ *ᵥ (G *ᵥ (P *ᵥ u))) i := by
  rw [Matrix.kronecker_mulVec_vec]
  simp only [Matrix.vec, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc ∑ j : ι, ∑ k : ι, ∑ ℓ : ι, (sqrtDiag u)⁻¹ i ℓ * G ℓ k * P k j * u j
      = ∑ j : ι, ∑ ℓ : ι, ∑ k : ι, (sqrtDiag u)⁻¹ i ℓ * G ℓ k * P k j * u j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ ℓ : ι, ∑ j : ι, ∑ k : ι, (sqrtDiag u)⁻¹ i ℓ * G ℓ k * P k j * u j := Finset.sum_comm
    _ = ∑ ℓ : ι, ∑ k : ι, ∑ j : ι, (sqrtDiag u)⁻¹ i ℓ * (G ℓ k * (P k j * u j)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
/-- Reindexed `ι × (ι × ι)` Kronecker matrix `A = uᵀ ⊗ [D⁻¹ G]` acting on `P.vec`. -/
noncomputable def klKroneckerMatrix [DecidableEq ι] (G : Matrix ι ι ℝ) (u : ι → ℝ) :
    Matrix ι (ι × ι) ℝ :=
  ((Matrix.of fun (_ : Unit) (j : ι) => u j) ⊗ₖ ((sqrtDiag u)⁻¹ * G)).submatrix
    (Equiv.punitProd ι).symm id
/-- Definitional equality for `klKroneckerMatrix`. -/
theorem klKroneckerMatrix_def [DecidableEq ι] (G : Matrix ι ι ℝ) (u : ι → ℝ) :
    klKroneckerMatrix G u =
      ((Matrix.of fun (_ : Unit) (j : ι) => u j) ⊗ₖ ((sqrtDiag u)⁻¹ * G)).submatrix
        (Equiv.punitProd ι).symm id := by rfl
/-- Entrywise formula for `klKroneckerMatrix`: `A i (j, ℓ) = u j * ((sqrtDiag u)⁻¹ * G) i ℓ`. -/
@[simp, grind =]
theorem klKroneckerMatrix_apply [DecidableEq ι] (G : Matrix ι ι ℝ) (u : ι → ℝ)
    (i : ι) (jℓ : ι × ι) :
    klKroneckerMatrix G u i jℓ = u jℓ.1 * ((sqrtDiag u)⁻¹ * G) i jℓ.2 := by
  simp [klKroneckerMatrix_def, Matrix.kroneckerMap_apply]
/-- **Kronecker vectorization identity**:
`klKroneckerMatrix G u *ᵥ P.vec = (sqrtDiag u)⁻¹ *ᵥ (G *ᵥ (P *ᵥ u))`. -/
theorem klKroneckerMatrix_mulVec_vec [DecidableEq ι] (G P : Matrix ι ι ℝ) (u : ι → ℝ) :
    klKroneckerMatrix G u *ᵥ P.vec = (sqrtDiag u)⁻¹ *ᵥ (G *ᵥ (P *ᵥ u)) := by
  ext i; rw [← kronecker_unit_mulVec_vec_apply G P u i]; simp [Matrix.mulVec, dotProduct]
/-- Top right singular perturbation matrix obtained from the leading right singular vector of
`A : Matrix ι (ι × ι) ℝ`. -/
noncomputable def svdTopPerturbation [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι (ι × ι) ℝ) : Matrix ι ι ℝ :=
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (ι × ι)) := by
    rw [finrank_euclideanSpace, Fintype.card_prod]
    exact Nat.mul_pos Fintype.card_pos Fintype.card_pos
  (Matrix.vecLinearEquiv ℝ ι ι).symm (A.toEuclideanLin.rightSingularBasis ⟨0, hpos⟩).ofLp
/-- Definitional unfolding of `svdTopPerturbation`. -/
theorem svdTopPerturbation_def [DecidableEq ι] [Nonempty ι] (A : Matrix ι (ι × ι) ℝ) :
    svdTopPerturbation A =
      (Matrix.vecLinearEquiv ℝ ι ι).symm
        (A.toEuclideanLin.rightSingularBasis
          ⟨0, by rw [finrank_euclideanSpace, Fintype.card_prod]
                 exact Nat.mul_pos Fintype.card_pos Fintype.card_pos⟩).ofLp := by rfl
/-- **Unconstrained `(C1)` SVD optimality** attaining `A.singularValue 0`. -/
theorem svd_unconstrained_c1_optimal [DecidableEq ι] [Nonempty ι] (A : Matrix ι (ι × ι) ℝ) :
    SatisfiesC1 (svdTopPerturbation A) ∧
      ‖WithLp.toLp 2 (A *ᵥ (svdTopPerturbation A).vec)‖ = A.singularValue 0 ∧
      ∀ P : Matrix ι ι ℝ, SatisfiesC1 P →
        ‖WithLp.toLp 2 (A *ᵥ P.vec)‖ ≤ A.singularValue 0 := by
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (ι × ι)) := by
    rw [finrank_euclideanSpace, Fintype.card_prod]
    exact Nat.mul_pos Fintype.card_pos Fintype.card_pos
  let idx₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (ι × ι))) := ⟨0, hpos⟩
  let v₀ : EuclideanSpace ℝ (ι × ι) := A.toEuclideanLin.rightSingularBasis idx₀
  have hvec : WithLp.toLp 2 (svdTopPerturbation A).vec = v₀ := by
    ext p; simp [svdTopPerturbation_def, v₀, idx₀]
  have hC1 : SatisfiesC1 (svdTopPerturbation A) := by
    rw [satisfiesC1_iff_norm_toLp_vec, hvec]
    exact A.toEuclideanLin.rightSingularBasis.orthonormal.1 idx₀
  have hatt : ‖WithLp.toLp 2 (A *ᵥ (svdTopPerturbation A).vec)‖ = A.singularValue 0 := by
    have happ : WithLp.toLp 2 (A *ᵥ (svdTopPerturbation A).vec) = A.toEuclideanLin v₀ := by
      rw [← hvec]; rfl
    rw [happ, A.toEuclideanLin.norm_apply_rightSingularBasis idx₀, Matrix.singularValue_def]
  refine ⟨hC1, hatt, fun P hP => ?_⟩
  have hP_norm : ‖WithLp.toLp 2 P.vec‖ = 1 := (satisfiesC1_iff_norm_toLp_vec P).mp hP
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm A (WithLp.toLp 2 P.vec)
  rwa [hP_norm, mul_one, ← Matrix.singularValue_zero_eq_spectralNorm] at hle

/-- Unconstrained `(C1)` SVD maximization of `(1 / 2) ∑ i, v₁_i² / u_i`. -/
theorem kl_svd_unconstrained_c1_optimal [DecidableEq ι] [Nonempty ι] (G : Matrix ι ι ℝ)
    {u : ι → ℝ} (hu : ∀ i : ι, 0 < u i) :
    let P_opt := svdTopPerturbation (klKroneckerMatrix G u)
    SatisfiesC1 P_opt ∧
      (1 / 2 : ℝ) * ∑ i : ι, (G *ᵥ (P_opt *ᵥ u)) i ^ 2 / u i =
        (1 / 2 : ℝ) * (klKroneckerMatrix G u).singularValue 0 ^ 2 ∧
      ∀ P : Matrix ι ι ℝ, SatisfiesC1 P →
        (1 / 2 : ℝ) * ∑ i : ι, (G *ᵥ (P *ᵥ u)) i ^ 2 / u i ≤
          (1 / 2 : ℝ) * (klKroneckerMatrix G u).singularValue 0 ^ 2 := by
  obtain ⟨hC1, hatt, hbound⟩ := svd_unconstrained_c1_optimal (klKroneckerMatrix G u)
  refine ⟨hC1, ?_, fun P hP => ?_⟩
  · rw [half_sum_sq_div_eq_norm_inv_sqrtDiag_sq hu, ← klKroneckerMatrix_mulVec_vec, hatt]
  · rw [half_sum_sq_div_eq_norm_inv_sqrtDiag_sq hu, ← klKroneckerMatrix_mulVec_vec]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hbound P hP) 2) (by norm_num)

open scoped InnerProductSpace in
/-- Every linear subspace `W : Submodule ℝ (Matrix ι ι ℝ)` admits an orthonormal-column basis
matrix `B : Matrix (ι × ι) (Fin (Module.finrank ℝ W)) ℝ` spanning `{P.vec | P ∈ W}`. -/
theorem exists_orthonormalCols_basis_of_submodule (W : Submodule ℝ (Matrix ι ι ℝ)) :
    ∃ B : Matrix (ι × ι) (Fin (Module.finrank ℝ W)) ℝ,
      B.IsOrthonormalCols ∧
      ∀ P : Matrix ι ι ℝ, P ∈ W ↔ ∃ z : Fin (Module.finrank ℝ W) → ℝ, P.vec = B *ᵥ z := by
  let φ : Matrix ι ι ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (ι × ι) :=
    (Matrix.vecLinearEquiv ℝ ι ι).trans (WithLp.linearEquiv 2 ℝ (ι × ι → ℝ)).symm
  let W_E : Submodule ℝ (EuclideanSpace ℝ (ι × ι)) := W.map φ.toLinearMap
  have hdim : Module.finrank ℝ W_E = Module.finrank ℝ W := φ.finrank_map_eq W
  let e : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W_E :=
    (stdOrthonormalBasis ℝ W_E).reindex (finCongr hdim)
  let B : Matrix (ι × ι) (Fin (Module.finrank ℝ W)) ℝ :=
    Matrix.of fun p k => ((e k : W_E) : EuclideanSpace ℝ (ι × ι)).ofLp p
  have hB_orth : B.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext k l
    have hkl : ⟪e k, e l⟫_ℝ = if k = l then 1 else 0 := by
      by_cases h : k = l
      · subst h
        rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn), real_inner_self_eq_norm_sq,
          e.orthonormal.1 k, one_pow]
      · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)]
        exact e.orthonormal.2 h
    have hinner : ⟪((e k : W_E) : EuclideanSpace ℝ (ι × ι)),
        ((e l : W_E) : EuclideanSpace ℝ (ι × ι))⟫_ℝ = (Bᵀ * B) k l := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply,
        star_trivial]
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [Matrix.one_apply, ← hinner, ← hkl]; rfl
  refine ⟨B, hB_orth, fun P => ?_⟩
  rw [show P ∈ W ↔ φ P ∈ W_E from ⟨fun h => ⟨P, h, rfl⟩, fun ⟨Q, hQ, heq⟩ => φ.injective heq ▸ hQ⟩]
  constructor
  · intro hPE
    let w : W_E := ⟨φ P, hPE⟩
    refine ⟨fun k => (e.repr w).ofLp k, ?_⟩
    have hsum := e.sum_repr w
    ext p
    have hp := congrArg (fun u : EuclideanSpace ℝ (ι × ι) => u.ofLp p) (congrArg Subtype.val hsum)
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp
    have hp' : P.vec p = ((w : EuclideanSpace ℝ (ι × ι))).ofLp p := by
      simp [w, φ, Matrix.vecLinearEquiv_apply]
    rw [hp', ← hp]; simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · rintro ⟨z, hz⟩
    have hsum_mem : (∑ k : Fin (Module.finrank ℝ W), z k • ((e k : W_E) :
        EuclideanSpace ℝ (ι × ι))) ∈ W_E :=
      Submodule.sum_mem W_E fun k _ => Submodule.smul_mem W_E (z k) (e k).2
    have heq : φ P = ∑ k : Fin (Module.finrank ℝ W), z k • ((e k : W_E) :
        EuclideanSpace ℝ (ι × ι)) := by
      ext p
      have hp := congrFun hz p
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hp' : (φ P).ofLp p = P.vec p := by simp [φ, Matrix.vecLinearEquiv_apply]
      rw [hp', hp]
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rwa [heq]

/-- Top constrained perturbation matrix `P*` with `P*.vec = B *ᵥ z₀`. -/
noncomputable def svdConstrainedTopPerturbation {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : Matrix ι (ι × ι) ℝ) (B : Matrix (ι × ι) κ ℝ) : Matrix ι ι ℝ :=
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ κ) := by
    rw [finrank_euclideanSpace]; exact Fintype.card_pos
  (Matrix.vecLinearEquiv ℝ ι ι).symm
    (B *ᵥ ((A * B).toEuclideanLin.rightSingularBasis ⟨0, hpos⟩).ofLp)
/-- Definitional unfolding of `svdConstrainedTopPerturbation`. -/
theorem svdConstrainedTopPerturbation_def {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : Matrix ι (ι × ι) ℝ) (B : Matrix (ι × ι) κ ℝ) :
    svdConstrainedTopPerturbation A B =
      (Matrix.vecLinearEquiv ℝ ι ι).symm
        (B *ᵥ ((A * B).toEuclideanLin.rightSingularBasis
          ⟨0, by rw [finrank_euclideanSpace]; exact Fintype.card_pos⟩).ofLp) := by rfl
/-- **Subspace-constrained SVD optimality** over `P.vec = B *ᵥ z` with `SatisfiesC1 P`. -/
theorem svd_constrained_optimal {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : Matrix ι (ι × ι) ℝ) {B : Matrix (ι × ι) κ ℝ} (hB : B.IsOrthonormalCols) :
    let P_opt := svdConstrainedTopPerturbation A B
    SatisfiesC1 P_opt ∧
      (∃ z : κ → ℝ, P_opt.vec = B *ᵥ z) ∧
      ‖WithLp.toLp 2 (A *ᵥ P_opt.vec)‖ = (A * B).singularValue 0 ∧
      ∀ P : Matrix ι ι ℝ, SatisfiesC1 P → (∃ z : κ → ℝ, P.vec = B *ᵥ z) →
        ‖WithLp.toLp 2 (A *ᵥ P.vec)‖ ≤ (A * B).singularValue 0 := by
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ κ) := by
    rw [finrank_euclideanSpace]; exact Fintype.card_pos
  let idx₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ κ)) := ⟨0, hpos⟩
  let z₀ : EuclideanSpace ℝ κ := (A * B).toEuclideanLin.rightSingularBasis idx₀
  set P_opt := svdConstrainedTopPerturbation A B
  have hvec_opt : P_opt.vec = B *ᵥ z₀.ofLp := by
    ext p; simp [P_opt, svdConstrainedTopPerturbation_def, z₀, idx₀]
  have hz₀_norm : ‖z₀‖ = 1 := (A * B).toEuclideanLin.rightSingularBasis.orthonormal.1 idx₀
  have hBz_norm : ∀ z : EuclideanSpace ℝ κ, ‖WithLp.toLp 2 (B *ᵥ z.ofLp)‖ = ‖z‖ :=
    fun z => hB.norm_toEuclideanLin z
  have hC1 : SatisfiesC1 P_opt := by
    rw [satisfiesC1_iff_norm_toLp_vec, hvec_opt, hBz_norm z₀, hz₀_norm]
  have hatt : ‖WithLp.toLp 2 (A *ᵥ P_opt.vec)‖ = (A * B).singularValue 0 := by
    rw [hvec_opt, Matrix.mulVec_mulVec]
    have happ : WithLp.toLp 2 ((A * B) *ᵥ z₀.ofLp) = (A * B).toEuclideanLin z₀ := rfl
    rw [happ, (A * B).toEuclideanLin.norm_apply_rightSingularBasis idx₀, Matrix.singularValue_def]
  refine ⟨hC1, ⟨z₀.ofLp, hvec_opt⟩, hatt, fun P hP ⟨z, hz⟩ => ?_⟩
  let zE : EuclideanSpace ℝ κ := WithLp.toLp 2 z
  have hz_norm : ‖zE‖ = 1 := by
    rw [← hBz_norm zE]
    change ‖WithLp.toLp 2 (B *ᵥ z)‖ = 1
    rw [← hz]; exact (satisfiesC1_iff_norm_toLp_vec P).mp hP
  rw [hz, Matrix.mulVec_mulVec]
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (A * B) zE
  rwa [hz_norm, mul_one, ← Matrix.singularValue_zero_eq_spectralNorm] at hle
/-- **Constrained `(C1)–(C3)` SVD maximization of KL divergence** via `klKroneckerMatrix`. -/
theorem kl_svd_c1c2c3_optimal [DecidableEq ι] (M G : Matrix ι ι ℝ) {u : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) (hdim : 0 < Module.finrank ℝ (c2c3Subspace M)) :
    ∃ B : Matrix (ι × ι) (Fin (Module.finrank ℝ (c2c3Subspace M))) ℝ,
      B.IsOrthonormalCols ∧
      (∀ P : Matrix ι ι ℝ, (SatisfiesC2 P ∧ SatisfiesC3 M P) ↔ ∃ z, P.vec = B *ᵥ z) ∧
      ∃ P_opt : Matrix ι ι ℝ,
        SatisfiesC1 P_opt ∧ SatisfiesC2 P_opt ∧ SatisfiesC3 M P_opt ∧
        (1 / 2 : ℝ) * ∑ i : ι, (G *ᵥ (P_opt *ᵥ u)) i ^ 2 / u i =
          (1 / 2 : ℝ) * (klKroneckerMatrix G u * B).singularValue 0 ^ 2 ∧
        ∀ P : Matrix ι ι ℝ, SatisfiesC1 P → SatisfiesC2 P → SatisfiesC3 M P →
          (1 / 2 : ℝ) * ∑ i : ι, (G *ᵥ (P *ᵥ u)) i ^ 2 / u i ≤
            (1 / 2 : ℝ) * (klKroneckerMatrix G u * B).singularValue 0 ^ 2 := by
  have _ : Nonempty (Fin (Module.finrank ℝ (c2c3Subspace M))) := Fin.pos_iff_nonempty.mp hdim
  obtain ⟨B, hB, hspan⟩ := exists_orthonormalCols_basis_of_submodule (c2c3Subspace M)
  have hspan' : ∀ P : Matrix ι ι ℝ, (SatisfiesC2 P ∧ SatisfiesC3 M P) ↔ ∃ z, P.vec = B *ᵥ z :=
    fun P => (mem_c2c3Subspace M P).symm.trans (hspan P)
  obtain ⟨hC1, hmem, hatt, hbound⟩ := svd_constrained_optimal (klKroneckerMatrix G u) hB
  set P_opt := svdConstrainedTopPerturbation (klKroneckerMatrix G u) B
  obtain ⟨hC2_opt, hC3_opt⟩ := (hspan' P_opt).mpr hmem
  refine ⟨B, hB, hspan', P_opt, hC1, hC2_opt, hC3_opt, ?_, fun P hC1P hC2P hC3P => ?_⟩
  · rw [half_sum_sq_div_eq_norm_inv_sqrtDiag_sq hu, ← klKroneckerMatrix_mulVec_vec, hatt]
  · rw [half_sum_sq_div_eq_norm_inv_sqrtDiag_sq hu, ← klKroneckerMatrix_mulVec_vec]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hbound P hC1P ((hspan' P).mp ⟨hC2P, hC3P⟩)) 2)
      (by norm_num)

end KLOptimization

/-! ### 4. Joint-satisfiability witness on `Fin 2` -/

section Witness

/-- Concrete `Fin 2` non-vacuity witness showing that on the primitive Markov chain
`M = ![![3/4, 1/2], ![1/4, 1/2]]` with stationary distribution `u = ![2/3, 1/3]`, all hypotheses of
both the Antown linear-response optimizer (`antownProj ≠ 0`) and the constrained SVD KL
optimizer (`0 < Module.finrank ℝ (c2c3Subspace M)`) hold simultaneously. -/
theorem finTwoEntropyOptWitness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 2], ![1 / 4, 1 / 2]]
    let u : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    M ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      IsProbDist u ∧
      (∀ i : Fin 2, 0 < u i) ∧
      M *ᵥ u = u ∧
      Mᵀ.IsUnichain ∧
      antownProj M (genInv M u) u (fun i => Real.log (u i)) ≠ 0 ∧
      0 < Module.finrank ℝ (c2c3Subspace M) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 2], ![1 / 4, 1 / 2]]
  set u : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  have hM_col : M ∈ Matrix.colStochastic ℝ (Fin 2) :=
    Matrix.mem_colStochastic_iff_sum.mpr
      ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [M],
       fun j => by fin_cases j <;> simp [M, Fin.sum_univ_two] <;> norm_num⟩
  have hu_pos : ∀ i : Fin 2, 0 < u i := fun i => by fin_cases i <;> norm_num [u]
  have hu_prob : IsProbDist u :=
    isProbDist_iff.mpr ⟨fun i => (hu_pos i).le, by simp [u, Fin.sum_univ_two]; norm_num⟩
  have hMu : M *ᵥ u = u := by
    ext i; fin_cases i <;> simp [M, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hτ : ergCoeff M < 1 := by
    rw [ergCoeff_eq_ergOpCoeff_of_colSum_eq_one (Matrix.sum_col_of_mem_colStochastic hM_col),
      ergOpCoeff_def]
    have hle : Finset.univ.sup' Finset.univ_nonempty
        (fun jk : Fin 2 × Fin 2 => ∑ i : Fin 2, |M i jk.1 - M i jk.2|) ≤ 1 / 2 := by
      refine Finset.sup'_le _ _ fun ⟨j, k⟩ _ => ?_
      fin_cases j <;> fin_cases k <;> simp [M, Fin.sum_univ_two] <;> norm_num
    linarith
  obtain ⟨-, -, ⟨hMT, -, -⟩⟩ := existsUnique_stationary_of_ergCoeff_lt_one hM_col hτ
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![1, 0]]
  have hP₀_C2 : SatisfiesC2 P₀ := by
    rw [satisfiesC2_iff_colSum_eq_zero]
    intro j; fin_cases j <;> simp [P₀, Fin.sum_univ_two]
  have hP₀_C3 : SatisfiesC3 M P₀ := fun i j hm => by
    exfalso; fin_cases i <;> fin_cases j <;> norm_num [M] at hm
  have hP₀_ne : (⟨P₀, hP₀_C2, hP₀_C3⟩ : c2c3Subspace M) ≠ 0 := by
    intro h
    have h00 := congrArg (fun A : c2c3Subspace M => (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    simp [P₀] at h00
  have hdim : 0 < Module.finrank ℝ (c2c3Subspace M) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨P₀, hP₀_C2, hP₀_C3⟩, hP₀_ne⟩
  have hW_ne : antownProj M (genInv M u) u (fun i => Real.log (u i)) ≠ 0 := by
    intro hW0
    have hdot := dotProduct_mulVec_eq_sum_antownProj_mul
      (G := genInv M u) (u := u) (f := fun i => Real.log (u i))
      (fun _ _ => Matrix.nonneg_of_mem_colStochastic hM_col) hP₀_C2 hP₀_C3
    rw [hW0] at hdot
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at hdot
    set v₁ := genInv M u *ᵥ (P₀ *ᵥ u)
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_add_constCol hMT hMu hu_prob.sum_eq_one).1
    have hBv₁ : (1 - M + Matrix.of fun i (_ : Fin 2) => u i) *ᵥ v₁ = P₀ *ᵥ u := by
      dsimp [v₁]
      rw [genInv_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hv₁_sum : ∑ i : Fin 2, v₁ i = 0 :=
      sum_genInv_mulVec_of_satisfiesC2 hMT hMu hu_prob.sum_eq_one hP₀_C2
    have h0 := congrFun hBv₁ 0
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, u, P₀] at h0 hv₁_sum
    norm_num at h0
    have hv₁_0 : v₁ 0 = -8 / 9 := by linarith
    have hv₁_1 : v₁ 1 = 8 / 9 := by linarith
    simp only [dotProduct, Fin.sum_univ_two] at hdot
    change Real.log (u 0) * v₁ 0 + Real.log (u 1) * v₁ 1 = 0 at hdot
    rw [hv₁_0, hv₁_1] at hdot
    have hlog_eq : Real.log (u 0) = Real.log (u 1) := by linarith
    exact absurd hlog_eq (Real.log_lt_log (by norm_num [u]) (by norm_num [u])).ne'
  exact ⟨hM_col, hu_prob, hu_pos, hMu, hMT, hW_ne, hdim⟩

end Witness

end Papers.arxiv_2507_14040
