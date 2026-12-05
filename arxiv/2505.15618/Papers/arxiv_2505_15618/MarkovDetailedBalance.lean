module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Papers.arxiv_2505_15618.HeatBaths
public import TauCeti.Probability.Kernel.Matrix.Invariance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Markov Processes, Generators, and Detailed Balance (`arXiv:2505.15618v1`)

Formalization of Sections 2.3 and 2.4 of Bernard Derrida, *Lecture notes on large deviations in
non-equilibrium diffusive systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms:

1. **Discrete- and continuous-time Markov processes** (Section 2.3): column-stochastic matrices
`IsColStochastic`, bridges to
   `Matrix.colStochastic` and `Matrix.rowStochastic.toKernel`, discrete Master-equation iteration,
   column-Markov generators `IsColMarkovGenerator`, diagonal-sum and forward-Euler `1 + τ • M`
   characterizations, bridge to `ProbabilityTheory.jumpRateMatrix`, and continuous-time Master
   equation propagation `NormedSpace.exp (t • M) *ᵥ p₀` with small-time generator limit.
2. **Detailed balance and two-bath non-equilibrium sums** (Section 2.4): `HasDetailedBalance`,
discrete and continuous Gibbs stationarity,
   reversibility bridges to `ProbabilityTheory.Kernel.IsReversible` and
   `ProbabilityTheory.IsJumpReversible`, a `Fin 2` two-bath witness breaking detailed balance at
   `β₁`, and a `Fin 3` two-bath witness breaking detailed balance for every energy function and
   every inverse temperature simultaneously.

## Main declarations

- Section 2.3: `IsColStochastic`, `mulVec_iter_eq_pow_mulVec`, `IsColMarkovGenerator`,
  `isColMarkovGenerator_iff_diag_eq_neg_sum_erase`,
  `isColMarkovGenerator_iff_exists_pos_forall_isColStochastic_one_add_smul`,
  `IsColMarkovGenerator.transpose_eq_jumpRateMatrix`, `hasDerivAt_exp_smul_mulVec`,
  `IsColMarkovGenerator.exp_smul_mulVec_nonneg`, `IsColMarkovGenerator.sum_exp_smul_mulVec`,
  `IsColMarkovGenerator.isColStochastic_exp_smul`, `tendsto_inv_smul_exp_smul_sub_one`.
- Section 2.4: `HasDetailedBalance`, `HasDetailedBalance.mulVec_gibbsProb_eq_self`,
  `HasDetailedBalance.mulVec_gibbsProb_eq_zero`, `HasDetailedBalance.exp_smul_mulVec_gibbsProb`,
  `hasDetailedBalance_iff_isReversible_toKernel`, `hasDetailedBalance_iff_isJumpReversible`,
  `exists_twoBath_nonEquilibrium_fin_two`, `exists_twoBath_no_detailedBalance_fin_three`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`) Sections 2.3–2.4
  (lines 310–369):
  - `\label{norm1}`, `\label{norm2}` (lines 315–346): `IsColStochastic`,
    `mulVec_iter_eq_pow_mulVec`, `IsColMarkovGenerator`,
    `isColMarkovGenerator_iff_diag_eq_neg_sum_erase`,
    `isColMarkovGenerator_iff_exists_pos_forall_isColStochastic_one_add_smul`,
    `hasDerivAt_exp_smul_mulVec`, `tendsto_inv_smul_exp_smul_sub_one`.
  - `\label{detailed}`, `\label{Mi}` (lines 349–369): `HasDetailedBalance`,
    `HasDetailedBalance.mulVec_gibbsProb_eq_self`, `HasDetailedBalance.mulVec_gibbsProb_eq_zero`,
    `HasDetailedBalance.exp_smul_mulVec_gibbsProb`, `exists_twoBath_nonEquilibrium_fin_two`,
    `exists_twoBath_no_detailedBalance_fin_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix Topology ENNReal NNReal

/-! ### Section 2.3: Discrete-Time and Continuous-Time Markov Processes -/

section ColumnMarkov

/-- A square real matrix `M : Matrix S S ℝ` is **column-stochastic** (`M c' c` is the transition
probability from `c` to `c'`) if every entry is nonnegative and every column sums to `1`. -/
def IsColStochastic {S : Type*} [Fintype S] (M : Matrix S S ℝ) : Prop :=
  M.IsEntrywiseNonneg ∧ ∀ c : S, ∑ c' : S, M c' c = 1

/-- Definitional expansion of `IsColStochastic`. -/
theorem isColStochastic_def {S : Type*} [Fintype S] (M : Matrix S S ℝ) :
    IsColStochastic M ↔ M.IsEntrywiseNonneg ∧ ∀ c : S, ∑ c' : S, M c' c = 1 := Iff.rfl

@[simp, grind =]
theorem isColStochastic_iff {S : Type*} [Fintype S] {M : Matrix S S ℝ} :
    IsColStochastic M ↔ (∀ c' c : S, 0 ≤ M c' c) ∧ ∀ c : S, ∑ c' : S, M c' c = 1 := Iff.rfl

/-- Column-stochastic matrices coincide with `Matrix.colStochastic ℝ S`. -/
theorem isColStochastic_iff_mem_colStochastic {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) : IsColStochastic M ↔ M ∈ Matrix.colStochastic ℝ S := by
  rw [isColStochastic_iff, Matrix.mem_colStochastic_iff_sum]

/-- Transposing a column-stochastic matrix yields a row-stochastic matrix over `ℝ≥0`. -/
noncomputable def IsColStochastic.toRowStochasticNNReal {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsColStochastic M) : Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of (fun c c' ↦ (⟨M c' c, hM.1 c' c⟩ : ℝ≥0)), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ NNReal.coe_nonneg _, fun c ↦ ?_⟩
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one]
    exact hM.2 c⟩

@[simp, grind =]
theorem IsColStochastic.coe_toRowStochasticNNReal_apply {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsColStochastic M) (c c' : S) :
    ((hM.toRowStochasticNNReal.val c c' : ℝ≥0) : ℝ) = M c' c := rfl

/-- Every entry of a column-stochastic matrix is nonnegative. -/
theorem IsColStochastic.entry_nonneg {S : Type*} [Fintype S] {M : Matrix S S ℝ}
    (hM : IsColStochastic M) (c' c : S) : 0 ≤ M c' c := hM.1 c' c

/-- Each column of a column-stochastic matrix sums to `1`. -/
theorem IsColStochastic.sum_col {S : Type*} [Fintype S] {M : Matrix S S ℝ}
    (hM : IsColStochastic M) (c : S) : ∑ c' : S, M c' c = 1 := hM.2 c

/-- Natural powers of a column-stochastic matrix remain column-stochastic. -/
theorem IsColStochastic.pow {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsColStochastic M) (t : ℕ) : IsColStochastic (M ^ t) := by
  rw [isColStochastic_iff_mem_colStochastic] at hM ⊢; exact pow_mem hM t

/-- Discrete Master-equation iteration: if `p (t + 1) = M *ᵥ p t` for all `t : ℕ`, then
`p t = (M ^ t) *ᵥ p 0` for all `t : ℕ`. -/
theorem mulVec_iter_eq_pow_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) {p : ℕ → S → ℝ} (hstep : ∀ t : ℕ, p (t + 1) = M *ᵥ p t) (t : ℕ) :
    p t = (M ^ t) *ᵥ p 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [hstep t, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Discrete Master-equation propagation `(M ^ t) *ᵥ p₀` preserves entrywise nonnegativity. -/
theorem IsColStochastic.pow_mulVec_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsColStochastic M) (t : ℕ) {p₀ : S → ℝ}
    (hp₀ : ∀ c, 0 ≤ p₀ c) (c : S) : 0 ≤ ((M ^ t) *ᵥ p₀) c :=
  (hM.pow t).1.mulVec_nonneg hp₀ c

/-- Discrete Master-equation propagation `(M ^ t) *ᵥ p₀` preserves total probability. -/
theorem IsColStochastic.sum_pow_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsColStochastic M) (t : ℕ) (p₀ : S → ℝ) :
    ∑ c : S, ((M ^ t) *ᵥ p₀) c = ∑ c : S, p₀ c :=
  Matrix.sum_mulVec_of_mem_colStochastic
    ((isColStochastic_iff_mem_colStochastic (M ^ t)).mp (hM.pow t))

/-- A square real matrix `M : Matrix S S ℝ` is a **column-Markov generator** (continuous-time
Master-equation rate matrix) if `M` is Metzler (`0 ≤ M c' c` for `c' ≠ c`) and every column sums
to `0`. -/
def IsColMarkovGenerator {S : Type*} [Fintype S] (M : Matrix S S ℝ) : Prop :=
  M.IsMetzler ∧ ∀ c : S, ∑ c' : S, M c' c = 0

/-- Definitional expansion of `IsColMarkovGenerator`. -/
theorem isColMarkovGenerator_def {S : Type*} [Fintype S] (M : Matrix S S ℝ) :
    IsColMarkovGenerator M ↔ M.IsMetzler ∧ ∀ c : S, ∑ c' : S, M c' c = 0 := Iff.rfl

@[simp, grind =]
theorem isColMarkovGenerator_iff {S : Type*} [Fintype S] {M : Matrix S S ℝ} :
    IsColMarkovGenerator M ↔ M.IsMetzler ∧ ∀ c : S, ∑ c' : S, M c' c = 0 := Iff.rfl

/-- Diagonal-sum characterization: `M` is a column-Markov generator iff `M` is Metzler and every
diagonal entry satisfies `M c c = -∑ c' ≠ c, M c' c`. -/
theorem isColMarkovGenerator_iff_diag_eq_neg_sum_erase {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) :
    IsColMarkovGenerator M ↔
      M.IsMetzler ∧ ∀ c : S, M c c = -∑ c' ∈ Finset.univ.erase c, M c' c := by
  refine and_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), add_eq_zero_iff_eq_neg]

/-- Forward-Euler small-step characterization: `M` is a column-Markov generator iff `1 + τ • M` is
column-stochastic for all sufficiently small `τ > 0`. -/
theorem isColMarkovGenerator_iff_exists_pos_forall_isColStochastic_one_add_smul
    {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S ℝ) :
    IsColMarkovGenerator M ↔
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Set.Ioo 0 τ₀, IsColStochastic (1 + τ • M) := by
  constructor
  · rintro ⟨hmetz, hcol⟩
    obtain ⟨τ₀, hτ₀, hnn⟩ :=
      (Matrix.isMetzler_iff_exists_pos_forall_one_add_smul_nonneg M).mp hmetz
    refine ⟨τ₀, hτ₀, fun τ hτ ↦ ⟨hnn τ hτ, fun c ↦ ?_⟩⟩
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcol c]
  · rintro ⟨τ₀, hτ₀, hstoch⟩
    have hmetz : M.IsMetzler :=
      (Matrix.isMetzler_iff_exists_pos_forall_one_add_smul_nonneg M).mpr
        ⟨τ₀, hτ₀, fun τ hτ ↦ (hstoch τ hτ).1⟩
    refine ⟨hmetz, fun c ↦ ?_⟩
    have hmem : τ₀ / 2 ∈ Set.Ioo 0 τ₀ := ⟨half_pos hτ₀, half_lt_self hτ₀⟩
    have hsum := (hstoch (τ₀ / 2) hmem).2 c
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum] at hsum
    have hmul : (τ₀ / 2) * ∑ c' : S, M c' c = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (half_pos hτ₀).ne'

/-- Zero matrix is a column-Markov generator. -/
theorem isColMarkovGenerator_zero {S : Type*} [Fintype S] :
    IsColMarkovGenerator (0 : Matrix S S ℝ) := ⟨Matrix.isMetzler_zero, fun _ ↦ by simp⟩

/-- Sum of two column-Markov generators is a column-Markov generator. -/
theorem IsColMarkovGenerator.add {S : Type*} [Fintype S] {M₁ M₂ : Matrix S S ℝ}
    (h₁ : IsColMarkovGenerator M₁) (h₂ : IsColMarkovGenerator M₂) :
    IsColMarkovGenerator (M₁ + M₂) :=
  ⟨h₁.1.add h₂.1, fun c ↦ by simp [Finset.sum_add_distrib, h₁.2 c, h₂.2 c]⟩

/-- Nonnegative scalar multiple of a column-Markov generator is a column-Markov generator. -/
theorem IsColMarkovGenerator.smul {S : Type*} [Fintype S] {c : ℝ} (hc : 0 ≤ c)
    {M : Matrix S S ℝ} (hM : IsColMarkovGenerator M) :
    IsColMarkovGenerator (c • M) :=
  ⟨hM.1.smul hc, fun x ↦ by simp [smul_eq_mul, ← Finset.mul_sum, hM.2 x]⟩

/-- Finite sum of column-Markov generators is a column-Markov generator. -/
theorem isColMarkovGenerator_sum {ι S : Type*} [Fintype S] {s : Finset ι}
    {f : ι → Matrix S S ℝ} (hf : ∀ k ∈ s, IsColMarkovGenerator (f k)) :
    IsColMarkovGenerator (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isColMarkovGenerator_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Every column-Markov generator transposed equals the row-conservative `jumpRateMatrix` of its
off-diagonal rates `q c c' = M c' c`. -/
theorem IsColMarkovGenerator.transpose_eq_jumpRateMatrix {S : Type*} [Fintype S]
    {M : Matrix S S ℝ} (hM : IsColMarkovGenerator M) :
    Mᵀ = jumpRateMatrix (fun c c' ↦ M c' c) := by
  classical
  ext c c'
  by_cases hcc' : c = c'
  · subst hcc'
    rw [Matrix.transpose_apply, jumpRateMatrix_diag]
    exact (isColMarkovGenerator_iff_diag_eq_neg_sum_erase M).mp hM |>.2 c
  · rw [Matrix.transpose_apply, jumpRateMatrix_of_ne _ hcc']

/-- Off-diagonal entries of `fun c c' ↦ M c' c` for a column-Markov generator satisfy
`HasNonnegOffDiag`. -/
theorem IsColMarkovGenerator.hasNonnegOffDiag_transpose {S : Type*} [Fintype S]
    {M : Matrix S S ℝ} (hM : IsColMarkovGenerator M) :
    HasNonnegOffDiag (fun c c' ↦ M c' c) :=
  fun _ _ hxy ↦ hM.1.offDiag hxy.symm

/-- Continuous-time Master equation differentiation: `t ↦ (NormedSpace.exp (t • M) *ᵥ p₀) c` has
derivative `(M *ᵥ (NormedSpace.exp (t • M) *ᵥ p₀)) c`. -/
theorem hasDerivAt_exp_smul_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (p₀ : S → ℝ) (t : ℝ) (c : S) :
    HasDerivAt (fun s ↦ (NormedSpace.exp (s • M) *ᵥ p₀) c)
      ((M *ᵥ (NormedSpace.exp (t • M) *ᵥ p₀)) c) t := by
  have hcomm : Commute (NormedSpace.exp (t • M)) M := ((Commute.refl M).smul_left t).exp_left
  have hterm : ∀ c' ∈ (Finset.univ : Finset S),
      HasDerivAt (fun s ↦ NormedSpace.exp (s • M) c c' * p₀ c')
        ((M * NormedSpace.exp (t • M)) c c' * p₀ c') t := fun c' _ ↦ by
    have hd := (Matrix.hasDerivAt_exp_smul_const_apply M t c c').mul_const (p₀ c')
    rwa [hcomm.eq] at hd
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  rw [Matrix.mulVec_mulVec]; rfl

/-- For `0 ≤ t`, `NormedSpace.exp (t • M) *ᵥ p₀` preserves entrywise nonnegativity whenever `M` is
a column-Markov generator. -/
theorem IsColMarkovGenerator.exp_smul_mulVec_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsColMarkovGenerator M) {t : ℝ} (ht : 0 ≤ t)
    {p₀ : S → ℝ} (hp₀ : ∀ c, 0 ≤ p₀ c) (c : S) :
    0 ≤ (NormedSpace.exp (t • M) *ᵥ p₀) c :=
  ((Matrix.isMetzler_iff_forall_exp_nonneg M).mp hM.1 t ht).mulVec_nonneg hp₀ c

/-- For any column-Markov generator `M`, `NormedSpace.exp (t • M) *ᵥ p₀` preserves total
probability `∑ c, (exp (t • M) *ᵥ p₀) c = ∑ c, p₀ c` for all `t : ℝ`. -/
theorem IsColMarkovGenerator.sum_exp_smul_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsColMarkovGenerator M) (t : ℝ) (p₀ : S → ℝ) :
    ∑ c : S, (NormedSpace.exp (t • M) *ᵥ p₀) c = ∑ c : S, p₀ c := by
  let Sfun : ℝ → ℝ := fun s ↦ ∑ c : S, (NormedSpace.exp (s • M) *ᵥ p₀) c
  have hderiv : ∀ s : ℝ, HasDerivAt Sfun 0 s := fun s ↦ by
    have hc : ∀ c ∈ (Finset.univ : Finset S),
        HasDerivAt (fun u ↦ (NormedSpace.exp (u • M) *ᵥ p₀) c)
          ((M *ᵥ (NormedSpace.exp (s • M) *ᵥ p₀)) c) s :=
      fun c _ ↦ hasDerivAt_exp_smul_mulVec M p₀ s c
    refine (HasDerivAt.fun_sum hc).congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun c' _ ↦ by rw [← Finset.sum_mul, hM.2 c', zero_mul]
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  simpa [Sfun, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using hconst

/-- `NormedSpace.exp (t • M)` is column-stochastic for all `t ≥ 0` whenever `M` is a column-Markov
generator. -/
theorem IsColMarkovGenerator.isColStochastic_exp_smul {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsColMarkovGenerator M) {t : ℝ} (ht : 0 ≤ t) :
    IsColStochastic (NormedSpace.exp (t • M)) := by
  refine ⟨(Matrix.isMetzler_iff_forall_exp_nonneg M).mp hM.1 t ht, fun c ↦ ?_⟩
  have hsum := hM.sum_exp_smul_mulVec t (Pi.single c 1)
  have hsingle : ∀ c' : S, (NormedSpace.exp (t • M) *ᵥ Pi.single c 1) c' =
      NormedSpace.exp (t • M) c' c := fun c' ↦ by rw [Matrix.mulVec_single_one]; rfl
  simpa [hsingle] using hsum

/-- Infinitesimal generator limit: `τ⁻¹ • (NormedSpace.exp (τ • M) - 1) → M` as `τ → 0`, `τ ≠ 0`. -/
theorem tendsto_inv_smul_exp_smul_sub_one {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ • (NormedSpace.exp (τ • M) - 1)) (𝓝[≠] 0) (𝓝 M) := by
  refine tendsto_pi_nhds.mpr fun c' ↦ tendsto_pi_nhds.mpr fun c ↦ ?_
  refine (Matrix.hasDerivAt_exp_smul_apply_zero M c' c).tendsto_slope_zero.congr fun τ ↦ ?_
  simp [zero_smul, NormedSpace.exp_zero, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]

end ColumnMarkov

/-! ### Section 2.4: Detailed Balance and Two-Bath Non-Equilibrium Sums -/

section DetailedBalance

/-- Detailed balance condition for a transition or rate matrix `M` with respect to an energy
function `E : S → ℝ` at inverse temperature `β : ℝ`:
`M c' c * exp (-β * E c) = M c c' * exp (-β * E c')` for all configurations `c, c'`. -/
def HasDetailedBalance {S : Type*} (M : Matrix S S ℝ) (E : S → ℝ) (β : ℝ) : Prop :=
  ∀ c c' : S, M c' c * Real.exp (-β * E c) = M c c' * Real.exp (-β * E c')

/-- Definitional expansion of `HasDetailedBalance`. -/
theorem hasDetailedBalance_def {S : Type*} (M : Matrix S S ℝ) (E : S → ℝ) (β : ℝ) :
    HasDetailedBalance M E β ↔
      ∀ c c' : S, M c' c * Real.exp (-β * E c) = M c c' * Real.exp (-β * E c') :=
  Iff.rfl

@[simp, grind =]
theorem hasDetailedBalance_iff {S : Type*} {M : Matrix S S ℝ} {E : S → ℝ} {β : ℝ} :
    HasDetailedBalance M E β ↔
      ∀ c c' : S, M c' c * Real.exp (-β * E c) = M c c' * Real.exp (-β * E c') :=
  Iff.rfl

/-- Detailed balance is closed under matrix addition. -/
theorem HasDetailedBalance.add {S : Type*} {M₁ M₂ : Matrix S S ℝ} {E : S → ℝ} {β : ℝ}
    (h₁ : HasDetailedBalance M₁ E β) (h₂ : HasDetailedBalance M₂ E β) :
    HasDetailedBalance (M₁ + M₂) E β :=
  fun c c' ↦ by simp only [Matrix.add_apply, add_mul, h₁ c c', h₂ c c']

/-- Detailed balance is closed under scalar multiplication. -/
theorem HasDetailedBalance.smul {S : Type*} {M : Matrix S S ℝ} {E : S → ℝ} {β : ℝ} (r : ℝ)
    (h : HasDetailedBalance M E β) :
    HasDetailedBalance (r • M) E β :=
  fun c c' ↦ by simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, h c c']

/-- **Discrete-time Gibbs stationarity**: if `M` is column-stochastic and satisfies detailed
balance with respect to `E` at `β`, then `M *ᵥ gibbsProb E β = gibbsProb E β`. -/
theorem HasDetailedBalance.mulVec_gibbsProb_eq_self {S : Type*} [Fintype S]
    {M : Matrix S S ℝ} {E : S → ℝ} {β : ℝ}
    (hcol : IsColStochastic M) (hdb : HasDetailedBalance M E β) :
    M *ᵥ gibbsProb E β = gibbsProb E β := by
  ext c'
  simp only [Matrix.mulVec, dotProduct, gibbsProb_def, gibbsWeight_def, mul_div_assoc',
    ← Finset.sum_div]
  congr 1
  calc ∑ c : S, M c' c * Real.exp (-β * E c)
      = ∑ c : S, M c c' * Real.exp (-β * E c') := Finset.sum_congr rfl fun c _ ↦ hdb c c'
    _ = (∑ c : S, M c c') * Real.exp (-β * E c') := (Finset.sum_mul _ _ _).symm
    _ = Real.exp (-β * E c') := by rw [hcol.sum_col c', one_mul]

/-- **Continuous-time Gibbs annihilation**: if `M` is a column-Markov generator satisfying detailed
balance with respect to `E` at `β`, then `M *ᵥ gibbsProb E β = 0`. -/
theorem HasDetailedBalance.mulVec_gibbsProb_eq_zero {S : Type*} [Fintype S]
    {M : Matrix S S ℝ} {E : S → ℝ} {β : ℝ}
    (hgen : IsColMarkovGenerator M) (hdb : HasDetailedBalance M E β) :
    M *ᵥ gibbsProb E β = 0 := by
  ext c'
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, gibbsProb_def, gibbsWeight_def,
    mul_div_assoc', ← Finset.sum_div]
  rw [div_eq_zero_iff]
  left
  calc ∑ c : S, M c' c * Real.exp (-β * E c)
      = ∑ c : S, M c c' * Real.exp (-β * E c') := Finset.sum_congr rfl fun c _ ↦ hdb c c'
    _ = (∑ c : S, M c c') * Real.exp (-β * E c') := (Finset.sum_mul _ _ _).symm
    _ = 0 := by rw [hgen.2 c', zero_mul]

/-- **Continuous-time Gibbs stationarity**: if `M` is a column-Markov generator satisfying detailed
balance with respect to `E` at `β`, then `NormedSpace.exp (t • M) *ᵥ gibbsProb E β = gibbsProb E β`
for all `t : ℝ`. -/
theorem HasDetailedBalance.exp_smul_mulVec_gibbsProb {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} {E : S → ℝ} {β : ℝ}
    (hgen : IsColMarkovGenerator M) (hdb : HasDetailedBalance M E β) (t : ℝ) :
    NormedSpace.exp (t • M) *ᵥ gibbsProb E β = gibbsProb E β := by
  let f : ℝ → S → ℝ := fun s ↦ NormedSpace.exp (s • M) *ᵥ gibbsProb E β
  have hcomm : ∀ s : ℝ, Commute (NormedSpace.exp (s • M)) M :=
    fun s ↦ ((Commute.refl M).smul_left s).exp_left
  have hderiv : ∀ s : ℝ, ∀ c : S, HasDerivAt (fun u ↦ f u c) 0 s := fun s c ↦ by
    have hd := hasDerivAt_exp_smul_mulVec M (gibbsProb E β) s c
    have hzero : (M *ᵥ (NormedSpace.exp (s • M) *ᵥ gibbsProb E β)) c = 0 := by
      rw [Matrix.mulVec_mulVec, ← (hcomm s).eq, ← Matrix.mulVec_mulVec,
        hdb.mulVec_gibbsProb_eq_zero hgen, Matrix.mulVec_zero, Pi.zero_apply]
    rwa [hzero] at hd
  ext c
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s c).differentiableAt) (fun s ↦ (hderiv s c).deriv) t 0
  simpa [f, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using hconst

/-- **Markov kernel reversibility bridge**: a column-stochastic matrix `M` satisfies
`HasDetailedBalance M E β` iff `Matrix.rowStochastic.toKernel hM.toRowStochasticNNReal` is
reversible with respect to `(gibbsPMF E β).toMeasure`. -/
theorem hasDetailedBalance_iff_isReversible_toKernel {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} (hM : IsColStochastic M) (E : S → ℝ) (β : ℝ) :
    HasDetailedBalance M E β ↔
      (Matrix.rowStochastic.toKernel hM.toRowStochasticNNReal).IsReversible
        (gibbsPMF E β).toMeasure := by
  rw [Matrix.rowStochastic.isReversible_toKernel_toMeasure_iff_isSymm_diagonal_mul,
    Matrix.IsSymm.ext_iff]
  have hZ0 : partitionFunction E β ≠ 0 := partitionFunction_ne_zero E β
  constructor
  · intro hdb c c'
    apply NNReal.coe_injective
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, NNReal.coe_mul, coe_toNNReal_gibbsPMF,
      IsColStochastic.coe_toRowStochasticNNReal_apply, gibbsProb_def, gibbsWeight_def]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (Real.exp _), mul_comm (Real.exp _),
      hdb c c']
  · intro hsymm c c'
    have hcoe := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (hsymm c c')
    have hdiag (a b : S) :
        (((Matrix.diagonal (fun x ↦ (gibbsPMF E β x).toNNReal) *
            hM.toRowStochasticNNReal.val) a b : ℝ≥0) : ℝ) =
          (Real.exp (-β * E a) / partitionFunction E β) * M b a := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, NNReal.coe_mul, coe_toNNReal_gibbsPMF,
        IsColStochastic.coe_toRowStochasticNNReal_apply, gibbsProb_def, gibbsWeight_def]
    rw [hdiag c c', hdiag c' c] at hcoe
    have hcoe' : (Real.exp (-β * E c') * M c c') / partitionFunction E β =
        (Real.exp (-β * E c) * M c' c) / partitionFunction E β := by
      simpa [div_mul_eq_mul_div] using hcoe
    have heq := mul_right_cancel₀ hZ0 ((div_eq_div_iff hZ0 hZ0).mp hcoe')
    simpa [mul_comm] using heq.symm

/-- **Jump-rate reversibility bridge**: a matrix `M` satisfies `HasDetailedBalance M E β` iff the
transposed jump rate kernel `fun c c' ↦ M c' c` satisfies `IsJumpReversible` with respect to
`(gibbsPMF E β).toMeasure`. -/
theorem hasDetailedBalance_iff_isJumpReversible {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : Matrix S S ℝ) (E : S → ℝ) (β : ℝ) :
    HasDetailedBalance M E β ↔
      IsJumpReversible (gibbsPMF E β).toMeasure (fun c c' ↦ M c' c) := by
  have hZ : partitionFunction E β ≠ 0 := partitionFunction_ne_zero E β
  have hpmf : ∀ c : S,
      ((gibbsPMF E β).toMeasure).real {c} = Real.exp (-β * E c) / partitionFunction E β := by
    intro c
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]
    simp [gibbsProb_def, gibbsWeight_def]
  simp only [hasDetailedBalance_iff, isJumpReversible_iff, hpmf]
  constructor
  · intro hdb c c' _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (Real.exp _), mul_comm (Real.exp _),
      hdb c c']
  · intro hrev c c'
    by_cases hcc' : c = c'
    · subst hcc'; rfl
    · have h := hrev hcc'
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hZ hZ] at h
      exact mul_right_cancel₀ hZ (by simpa [mul_comm, mul_left_comm, mul_assoc] using h)

/-- **Two-bath non-equilibrium witness on `Fin 2`**: for distinct inverse temperatures `β₁ ≠ β₂`,
there exist column-Markov generators `M₁, M₂` and an energy `E` satisfying detailed balance at `β₁`
and `β₂` respectively, such that `M₁ + M₂` is a column-Markov generator failing detailed balance at
`β₁` and failing to annihilate `gibbsProb E β₁`. -/
theorem exists_twoBath_nonEquilibrium_fin_two {β₁ β₂ : ℝ} (hβ : β₁ ≠ β₂) :
    ∃ (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (E : Fin 2 → ℝ),
      IsColMarkovGenerator M₁ ∧ IsColMarkovGenerator M₂ ∧
      HasDetailedBalance M₁ E β₁ ∧ HasDetailedBalance M₂ E β₂ ∧
      IsColMarkovGenerator (M₁ + M₂) ∧
      ¬ HasDetailedBalance (M₁ + M₂) E β₁ ∧
      (M₁ + M₂) *ᵥ gibbsProb E β₁ ≠ 0 := by
  let E : Fin 2 → ℝ := ![0, 1]
  let w₁ : ℝ := Real.exp (-β₁)
  let w₂ : ℝ := Real.exp (-β₂)
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-w₁), 1], ![w₁, -1]]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-w₂), 1], ![w₂, -1]]
  have hM₁_gen : IsColMarkovGenerator M₁ := by
    refine ⟨fun i j hij ↦ ?_, fun c ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij
      · exact zero_le_one
      · exact (Real.exp_pos (-β₁)).le
    · fin_cases c <;> simp [M₁, Fin.sum_univ_two]
  have hM₂_gen : IsColMarkovGenerator M₂ := by
    refine ⟨fun i j hij ↦ ?_, fun c ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij
      · exact zero_le_one
      · exact (Real.exp_pos (-β₂)).le
    · fin_cases c <;> simp [M₂, Fin.sum_univ_two]
  have hdb₁ : HasDetailedBalance M₁ E β₁ := fun c c' ↦ by
    fin_cases c <;> fin_cases c' <;> simp [M₁, E, w₁]
  have hdb₂ : HasDetailedBalance M₂ E β₂ := fun c c' ↦ by
    fin_cases c <;> fin_cases c' <;> simp [M₂, E, w₂]
  have hw_ne : w₁ ≠ w₂ := fun heq ↦ hβ (neg_inj.mp (Real.exp_injective heq))
  have hnot_db : ¬ HasDetailedBalance (M₁ + M₂) E β₁ := fun h ↦ by
    have h01 := h 0 1; simp [M₁, M₂, E] at h01
    exact hw_ne (by simp only [w₁, w₂]; linarith)
  have hnot_ann : (M₁ + M₂) *ᵥ gibbsProb E β₁ ≠ 0 := fun hzero ↦ by
    have h0 := congrFun hzero 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, gibbsProb_def,
      gibbsWeight_def, Matrix.add_apply, M₁, M₂, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, E] at h0
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_zero_iff] at h0
    have hnum := h0.resolve_right (partitionFunction_ne_zero E β₁)
    simp only [mul_zero, Real.exp_zero, mul_one] at hnum
    exact hw_ne (by simp only [w₁, w₂]; linarith)
  exact ⟨M₁, M₂, E, hM₁_gen, hM₂_gen, hdb₁, hdb₂, hM₁_gen.add hM₂_gen, hnot_db, hnot_ann⟩

/-- **Universal detailed-balance breakdown on `Fin 3`**: for distinct inverse temperatures
`β₁ ≠ β₂`, there exist an energy `E : Fin 3 → ℝ` and column-Markov generators `M₁, M₂` satisfying
detailed balance with respect to `E` at `β₁` and `β₂` respectively, such that `M₁ + M₂` fails
detailed balance for **every** energy function `E' : Fin 3 → ℝ` and **every** `β : ℝ`. -/
theorem exists_twoBath_no_detailedBalance_fin_three {β₁ β₂ : ℝ} (hβ : β₁ ≠ β₂) :
    ∃ (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ) (E : Fin 3 → ℝ),
      IsColMarkovGenerator M₁ ∧ IsColMarkovGenerator M₂ ∧
      HasDetailedBalance M₁ E β₁ ∧ HasDetailedBalance M₂ E β₂ ∧
      IsColMarkovGenerator (M₁ + M₂) ∧
      ∀ (E' : Fin 3 → ℝ) (β : ℝ), ¬ HasDetailedBalance (M₁ + M₂) E' β := by
  let E : Fin 3 → ℝ := ![0, 1, 0]
  let w₁ : ℝ := Real.exp (-β₁)
  let w₂ : ℝ := Real.exp (-β₂)
  let M₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-w₁), 1, 0], ![w₁, -1, 0], ![0, 0, 0]]
  let M₂ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-1, 0, 1], ![0, -1, w₂], ![1, 1, -(1 + w₂)]]
  have hw₁ : 0 ≤ w₁ := (Real.exp_pos (-β₁)).le
  have hw₂ : 0 ≤ w₂ := (Real.exp_pos (-β₂)).le
  have hM₁_gen : IsColMarkovGenerator M₁ := by
    refine ⟨fun i j hij ↦ ?_, fun c ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [M₁, hw₁] at hij ⊢
    · fin_cases c <;> simp [M₁, Fin.sum_univ_three]
  have hM₂_gen : IsColMarkovGenerator M₂ := by
    refine ⟨fun i j hij ↦ ?_, fun c ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [M₂, hw₂] at hij ⊢
    · fin_cases c <;> simp [M₂, Fin.sum_univ_three]
  have hdb₁ : HasDetailedBalance M₁ E β₁ := fun c c' ↦ by
    fin_cases c <;> fin_cases c' <;> simp [M₁, E, w₁]
  have hdb₂ : HasDetailedBalance M₂ E β₂ := fun c c' ↦ by
    fin_cases c <;> fin_cases c' <;> simp [M₂, E, w₂]
  have hw_ne : w₁ ≠ w₂ := fun heq ↦ hβ (neg_inj.mp (Real.exp_injective heq))
  refine ⟨M₁, M₂, E, hM₁_gen, hM₂_gen, hdb₁, hdb₂, hM₁_gen.add hM₂_gen, fun E' β h ↦ ?_⟩
  have h01 := h 0 1
  have h12 := h 1 2
  have h20 := h 2 0
  simp only [Matrix.add_apply, M₁, M₂, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, add_zero, zero_add, one_mul] at h01 h12 h20
  have heq : w₁ * Real.exp (-β * E' 0) = w₂ * Real.exp (-β * E' 0) :=
    h01.trans (h12.trans (by rw [h20]))
  exact hw_ne (mul_right_cancel₀ (Real.exp_pos (-β * E' 0)).ne' heq)

end DetailedBalance

end Papers.arxiv_2505_15618
