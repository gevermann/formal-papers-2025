module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis Rousseas, Haejoon Lee, Dimos V.
   Dimarogonas, Dimitra Panagou, "Feasibility Analysis and Constraint Selection in
   Optimization-Based Controllers", arXiv:2505.05502v2, https://arxiv.org/abs/2505.05502v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05502.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Constraint Feasibility Evaluation and Selection Algorithms (`arXiv:2505.05502`)

Formalization of Sections 3.2 and 4 of Panagiotis Rousseas, Haejoon Lee, Dimos V. Dimarogonas,
and Dimitra Panagou, *Feasibility Analysis and Constraint Selection in Optimization-Based
Controllers*, `arXiv:2505.05502` (`main.tex`, lines 584–966),
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2505.05502».compSign`, `Papers.«arxiv-2505.05502».flippedMatrix`,
  `Papers.«arxiv-2505.05502».flippedRHS`,
  `Papers.«arxiv-2505.05502».isFeasibleConfig_iff_lpStarFeasible`: Theorem 3, establishing
  equivalence between configuration feasibility `IsFeasibleConfig A B P` and feasibility of the
  configuration-masked polar-cone LP `lpStarFeasible N_A (reducedB N_A B) P`.
- `Papers.«arxiv-2505.05502».feasibilityCheck`,
  `Papers.«arxiv-2505.05502».isFeasibleConfig_iff_feasibilityCheck_isSome`: Algorithm 1
  (`FC(A, B, P)`).
- `Papers.«arxiv-2505.05502».addPositiveMultiplierConfig`,
  `Papers.«arxiv-2505.05502».isFeasibleConfig_addPositiveMultiplierConfig`,
  `Papers.«arxiv-2505.05502».isFeasibleConfig_nonnegRHSConfig`: Corollary 1 and the
  right-hand-side initialization $\nu = B$.
- `Papers.«arxiv-2505.05502».enforcedCount`, `Papers.«arxiv-2505.05502».icaLoop`,
  `Papers.«arxiv-2505.05502».iterativeConstraintAddition`,
  `Papers.«arxiv-2505.05502».isFeasibleConfig_iterativeConstraintAddition`,
  `Papers.«arxiv-2505.05502».le_iterativeConstraintAddition_of_isFeasibleConfig`,
  `Papers.«arxiv-2505.05502».iterativeConstraintAddition_fixedPoint`: Algorithm 2
  (`ICA(A, B, P^(0))`), its feasibility, monotonicity, and finite-step fixed-point termination.
- `Papers.«arxiv-2505.05502».localConfigurationSearch`,
  `Papers.«arxiv-2505.05502».isFeasibleConfig_localConfigurationSearch`,
  `Papers.«arxiv-2505.05502».le_localConfigurationSearch_of_isFeasibleConfig`: Algorithm 3
  (`LCS(A, B, P, P^-, ν^-, D)`) and its feasibility and monotonicity guarantees.

## Source correspondence

- `\label{thm:conf_eval}`, `\eqref{eq:polar_cone_B:star:4}`, `\eqref{eq:set_minus}`:
  `compSign`, `flippedMatrix`, `flippedRHS`,
  `admissibleSet_flipped_subset_configAdmissibleSet`, `isFeasibleConfig_iff_lpStarFeasible`.
- `\label{alg:feas_eval}` (`Feasibility Check FC`):
  `feasibilityCheck`, `feasibilityCheck_isSome_iff`, `feasibilityCheck_mem_lpStarSet_of_eq_some`,
  `isFeasibleConfig_iff_feasibilityCheck_isSome`.
- `\label{col:adding_cons}`, initialization (`main.tex` lines 817–824):
  `addPositiveMultiplierConfig`, `isConfig_addPositiveMultiplierConfig`,
  `le_addPositiveMultiplierConfig_of_mem_lpStarSet`, `mem_lpStarSet_addPositiveMultiplierConfig`,
  `isFeasibleConfig_addPositiveMultiplierConfig`, `mem_lpStarSet_nonnegRHSConfig`,
  `isFeasibleConfig_nonnegRHSConfig`.
- `\label{alg:iter}` (`Iterative Constraint Addition ICA`):
  `enforcedCount`, `enforcedCount_le`, `enforcedCount_lt_of_lt`, `icaLoop`,
  `iterativeConstraintAddition`, `isFeasibleConfig_iterativeConstraintAddition`,
  `le_iterativeConstraintAddition_of_isFeasibleConfig`, `iterativeConstraintAddition_fixedPoint`.
- `\label{alg:local_search}` (`Local Configuration Search LCS`):
  `localConfigurationSearch`, `isFeasibleConfig_localConfigurationSearch`,
  `le_localConfigurationSearch_of_isFeasibleConfig`, `hardConfig_le_localConfigurationSearch`.

## Formalization notes

- In Algorithm 3 (`LCS`, `\label{alg:local_search}`), the `FLAG = FALSE` branch writes $c_d$
  instead of $c_e$ when indexing the sorted enforced components $\nu_e$;
  `localConfigurationSearch` repairs this indexing typo by sorting the enforced soft
  constraint indices $\{j \in \mathrm{Fin}\,c \mid n_h \le j \land P^-_j = 1\}$ (preserving
  hard constraints per Remark 2 and Section 4.3). Additionally, in the `FLAG = TRUE` branch,
  failed candidate updates keep the last feasible multiplier vector $\nu^t$, and in the
  `FLAG = FALSE` branch, `FLAG2 = TRUE` returns the feasible configuration $P^t$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2505_05502

/-! ### Theorem 3: Configuration feasibility equivalence (`\label{thm:conf_eval}`) -/

section TheoremThree

variable {m c k : ℕ}

/-- Sign-flip vector encoding the complementary inequalities (`\eqref{eq:polar_cone_B:star:4}`):
`1` when constraint `i` is enforced (`P i = 1`) or `0 ≤ nu i`, and `-1` otherwise. -/
noncomputable def compSign (P nu : Fin c → ℝ) (i : Fin c) : ℝ :=
  if P i = 1 ∨ 0 ≤ nu i then 1 else -1

/-- Definitional unfolding of `compSign`. -/
lemma compSign_def (P nu : Fin c → ℝ) :
    compSign P nu = fun i ↦ if P i = 1 ∨ 0 ≤ nu i then 1 else -1 := by
  rfl

/-- Evaluation of `compSign` at index `i`. -/
@[simp]
lemma compSign_apply (P nu : Fin c → ℝ) (i : Fin c) :
    compSign P nu i = if P i = 1 ∨ 0 ≤ nu i then 1 else -1 := by
  rfl

/-- For an enforced constraint (`P i = 1`), `compSign P nu i = 1`. -/
lemma compSign_of_eq_one {P nu : Fin c → ℝ} {i : Fin c} (h : P i = 1) :
    compSign P nu i = 1 := by
  simp [h]

/-- For a nonnegative multiplier (`0 ≤ nu i`), `compSign P nu i = 1`. -/
lemma compSign_of_nonneg {P nu : Fin c → ℝ} {i : Fin c} (h : 0 ≤ nu i) :
    compSign P nu i = 1 := by
  simp [h]

private lemma compSign_mul_nonneg {P nu : Fin c → ℝ} {i : Fin c} (h : P i = 1 → 0 ≤ nu i) :
    0 ≤ compSign P nu i * nu i := by
  rw [compSign_apply]
  split_ifs with hcond
  · rcases hcond with h1 | h0
    · simpa using h h1
    · simpa using h0
  · have hneg : ¬ (0 ≤ nu i) := fun h0 ↦ hcond (Or.inr h0)
    linarith

/-- Complementary constraint matrix `A * diag(compSign P nu)` corresponding to flipping the
signs of columns with disregarded constraints and negative multipliers (`\eqref{eq:set_minus}`). -/
noncomputable def flippedMatrix (A : Matrix (Fin m) (Fin c) ℝ) (P nu : Fin c → ℝ) :
    Matrix (Fin m) (Fin c) ℝ :=
  A * Matrix.diagonal (compSign P nu)

/-- Definitional unfolding of `flippedMatrix`. -/
lemma flippedMatrix_def (A : Matrix (Fin m) (Fin c) ℝ) (P nu : Fin c → ℝ) :
    flippedMatrix A P nu = A * Matrix.diagonal (compSign P nu) := by
  rfl

/-- Entrywise evaluation of `flippedMatrix`. -/
lemma flippedMatrix_apply (A : Matrix (Fin m) (Fin c) ℝ) (P nu : Fin c → ℝ)
    (i : Fin m) (j : Fin c) :
    flippedMatrix A P nu i j = A i j * compSign P nu j := by
  rw [flippedMatrix_def, Matrix.mul_diagonal]

/-- Complementary right-hand side vector `diag(compSign P nu) *ᵥ B` (`\eqref{eq:set_minus}`). -/
noncomputable def flippedRHS (B P nu : Fin c → ℝ) : Fin c → ℝ :=
  Matrix.diagonal (compSign P nu) *ᵥ B

/-- Definitional unfolding of `flippedRHS`. -/
lemma flippedRHS_def (B P nu : Fin c → ℝ) :
    flippedRHS B P nu = Matrix.diagonal (compSign P nu) *ᵥ B := by
  rfl

/-- Entrywise evaluation of `flippedRHS`. -/
lemma flippedRHS_apply (B P nu : Fin c → ℝ) (i : Fin c) :
    flippedRHS B P nu i = compSign P nu i * B i := by
  rw [flippedRHS_def, Matrix.mulVec_diagonal]

/-- Any input satisfying the complementary inequality system (`\eqref{eq:set_minus}`) satisfies all
enforced constraints of a binary configuration `P`. -/
theorem admissibleSet_flipped_subset_configAdmissibleSet {A : Matrix (Fin m) (Fin c) ℝ}
    {B P nu : Fin c → ℝ} (hP : IsConfig P) :
    admissibleSet (flippedMatrix A P nu) (flippedRHS B P nu) ⊆ configAdmissibleSet A B P := by
  intro u hu
  rw [mem_admissibleSet_iff] at hu
  rw [mem_configAdmissibleSet_iff_of_isConfig hP]
  intro i hPi
  have hi := hu i
  have hrow : ((flippedMatrix A P nu)ᵀ *ᵥ u) i = compSign P nu i * (Aᵀ *ᵥ u) i := by
    rw [flippedMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rw [hrow, flippedRHS_apply, compSign_of_eq_one hPi, one_mul, one_mul] at hi
  exact hi

/-- **Theorem 3 (`\label{thm:conf_eval}`):** Under a nullspace basis `N_A` of `A`, a binary
configuration `P` is feasible (`IsFeasibleConfig A B P`) if and only if the configuration-masked
LP (`\eqref{eq:polar_cone_B:star}`) is feasible (`lpStarFeasible N_A (reducedB N_A B) P`). -/
theorem isFeasibleConfig_iff_lpStarFeasible {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} {B P : Fin c → ℝ}
    (hN : IsNullspaceBasis A N_A) (hP : IsConfig P) :
    IsFeasibleConfig A B P ↔ lpStarFeasible N_A (reducedB N_A B) P := by
  constructor
  · rintro ⟨_, u, hu⟩
    rw [mem_configAdmissibleSet_iff_of_isConfig hP] at hu
    rw [lpStarFeasible_def]
    refine ⟨B - Aᵀ *ᵥ u, (mem_lpStarSet_iff_of_isConfig hP).mpr ⟨?_, ?_⟩⟩
    · rw [Matrix.mulVec_sub, reducedB_def, Matrix.mulVec_mulVec,
        hN.transpose_mul_eq_zero, Matrix.zero_mulVec, sub_zero]
    · intro i hPi
      exact sub_nonneg.mpr (hu i hPi)
  · intro hlp
    rw [lpStarFeasible_def] at hlp
    obtain ⟨nu, hnu⟩ := hlp
    rw [mem_lpStarSet_iff_of_isConfig hP] at hnu
    rcases hnu with ⟨hnu_eq, hnu_nonneg⟩
    refine isFeasibleConfig_iff.mpr ⟨hP, ?_⟩
    have hex : ∃ u : Fin m → ℝ, (flippedMatrix A P nu)ᵀ *ᵥ u ≤ flippedRHS B P nu := by
      rw [Matrix.exists_mulVec_le_iff_not_exists_dual]
      rintro ⟨w, hw, hDw, hwd⟩
      have hAw : A *ᵥ (Matrix.diagonal (compSign P nu) *ᵥ w) = 0 := by
        rw [Matrix.mulVec_mulVec, ← flippedMatrix_def]
        simpa [Matrix.transpose_transpose] using hDw
      obtain ⟨mu, hmu⟩ := hN.mulVec_eq_zero_iff.mp hAw
      have hwB : w ⬝ᵥ flippedRHS B P nu = (Matrix.diagonal (compSign P nu) *ᵥ w) ⬝ᵥ B := by
        simp [flippedRHS_def, dotProduct, Matrix.mulVec_diagonal]
      have hwnu :
          w ⬝ᵥ (Matrix.diagonal (compSign P nu) *ᵥ nu) =
            (Matrix.diagonal (compSign P nu) *ᵥ w) ⬝ᵥ nu := by
        simp [dotProduct, Matrix.mulVec_diagonal]
      have hdot_eq : w ⬝ᵥ flippedRHS B P nu = w ⬝ᵥ (Matrix.diagonal (compSign P nu) *ᵥ nu) := by
        calc
          w ⬝ᵥ flippedRHS B P nu
              = (Matrix.diagonal (compSign P nu) *ᵥ w) ⬝ᵥ B := hwB
          _ = (N_A *ᵥ mu) ⬝ᵥ B := by rw [← hmu]
          _ = mu ⬝ᵥ (N_Aᵀ *ᵥ B) := by
            rw [← Matrix.transpose_transpose N_A, Matrix.mulVec_transpose,
              Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec]
          _ = mu ⬝ᵥ (N_Aᵀ *ᵥ nu) := by rw [← reducedB_def, ← hnu_eq]
          _ = (N_A *ᵥ mu) ⬝ᵥ nu := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          _ = (Matrix.diagonal (compSign P nu) *ᵥ w) ⬝ᵥ nu := by rw [hmu]
          _ = w ⬝ᵥ (Matrix.diagonal (compSign P nu) *ᵥ nu) := hwnu.symm
      have hnonneg : 0 ≤ w ⬝ᵥ (Matrix.diagonal (compSign P nu) *ᵥ nu) := by
        refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) ?_
        rw [Matrix.mulVec_diagonal]
        exact compSign_mul_nonneg (hnu_nonneg i)
      linarith
    obtain ⟨u, hu⟩ := hex
    exact ⟨u, admissibleSet_flipped_subset_configAdmissibleSet hP ((mem_admissibleSet_iff).mpr hu)⟩

end TheoremThree

/-! ### Algorithm 1: Feasibility Check (`\label{alg:feas_eval}`) -/

section FeasibilityCheck

variable {m c k : ℕ}

/-- **Algorithm 1 (`\label{alg:feas_eval}`, `FC(A, B, P)`):** Checks whether the
configuration-masked LP (`\eqref{eq:polar_cone_B:star}`) is feasible for `P`, returning `some nu`
with a feasible multiplier vector `nu ∈ lpStarSet N_A B_A P` when feasible and `none`
otherwise. -/
noncomputable def feasibilityCheck (N_A : Matrix (Fin c) (Fin k) ℝ)
    (B_A : Fin k → ℝ) (P : Fin c → ℝ) : Option (Fin c → ℝ) :=
  @dite _ (lpStarFeasible N_A B_A P) (Classical.propDecidable _)
    (fun h ↦ some (Classical.choose (Eq.mp (lpStarFeasible_def N_A B_A P) h)))
    (fun _ ↦ none)

/-- Definitional unfolding of `feasibilityCheck`. -/
lemma feasibilityCheck_def (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) (P : Fin c → ℝ) :
    feasibilityCheck N_A B_A P =
      @dite _ (lpStarFeasible N_A B_A P) (Classical.propDecidable _)
        (fun h ↦ some (Classical.choose (Eq.mp (lpStarFeasible_def N_A B_A P) h)))
        (fun _ ↦ none) := by
  rfl

/-- `feasibilityCheck N_A B_A P` returns `some _` if and only if `lpStarFeasible N_A B_A P`. -/
@[simp]
theorem feasibilityCheck_isSome_iff {N_A : Matrix (Fin c) (Fin k) ℝ} {B_A : Fin k → ℝ}
    {P : Fin c → ℝ} :
    (feasibilityCheck N_A B_A P).isSome ↔ lpStarFeasible N_A B_A P := by
  rw [feasibilityCheck_def]
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    exact h
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact h

/-- `feasibilityCheck N_A B_A P` returns `none` if and only if `¬ lpStarFeasible N_A B_A P`. -/
@[simp]
theorem feasibilityCheck_eq_none_iff {N_A : Matrix (Fin c) (Fin k) ℝ} {B_A : Fin k → ℝ}
    {P : Fin c → ℝ} :
    feasibilityCheck N_A B_A P = none ↔ ¬ lpStarFeasible N_A B_A P := by
  rw [feasibilityCheck_def]
  split_ifs with h
  · simp only [false_iff]
    exact not_not.mpr h
  · simp only [true_iff]
    exact h

/-- Any multiplier vector returned by `feasibilityCheck` lies in `lpStarSet N_A B_A P`. -/
theorem feasibilityCheck_mem_lpStarSet_of_eq_some {N_A : Matrix (Fin c) (Fin k) ℝ}
    {B_A : Fin k → ℝ} {P nu : Fin c → ℝ} (h : feasibilityCheck N_A B_A P = some nu) :
    nu ∈ lpStarSet N_A B_A P := by
  rw [feasibilityCheck_def] at h
  split_ifs at h with hfeas
  cases h
  exact Classical.choose_spec (Eq.mp (lpStarFeasible_def N_A B_A P) hfeas)

/-- Under a nullspace basis `N_A` of `A`, a binary configuration `P` is feasible if and only if
`feasibilityCheck N_A (reducedB N_A B) P` succeeds. -/
theorem isFeasibleConfig_iff_feasibilityCheck_isSome {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} {B P : Fin c → ℝ}
    (hN : IsNullspaceBasis A N_A) (hP : IsConfig P) :
    IsFeasibleConfig A B P ↔ (feasibilityCheck N_A (reducedB N_A B) P).isSome :=
  (isFeasibleConfig_iff_lpStarFeasible hN hP).trans feasibilityCheck_isSome_iff.symm

end FeasibilityCheck

/-! ### Corollary 1 and right-hand-side initialization -/

section AddingConstraints

variable {m c k : ℕ}

/-- Binary configuration enforcing every constraint with a nonnegative multiplier component
(`0 ≤ nu j`). -/
noncomputable def addPositiveMultiplierConfig (nu : Fin c → ℝ) : Fin c → ℝ :=
  fun j ↦ if 0 ≤ nu j then 1 else 0

/-- Definitional unfolding of `addPositiveMultiplierConfig`. -/
lemma addPositiveMultiplierConfig_def (nu : Fin c → ℝ) :
    addPositiveMultiplierConfig nu = fun j ↦ if 0 ≤ nu j then 1 else 0 := by
  rfl

/-- Evaluation of `addPositiveMultiplierConfig`. -/
@[simp]
lemma addPositiveMultiplierConfig_apply (nu : Fin c → ℝ) (j : Fin c) :
    addPositiveMultiplierConfig nu j = if 0 ≤ nu j then 1 else 0 := by
  rfl

/-- `addPositiveMultiplierConfig nu` is always a valid binary configuration. -/
theorem isConfig_addPositiveMultiplierConfig (nu : Fin c → ℝ) :
    IsConfig (addPositiveMultiplierConfig nu) := by
  rw [isConfig_iff]
  intro j
  rw [addPositiveMultiplierConfig_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- For any binary configuration `P` and `nu ∈ lpStarSet N_A B_A P`, the updated configuration
`addPositiveMultiplierConfig nu` enforces all constraints of `P` (`P ≤ ...`). -/
theorem le_addPositiveMultiplierConfig_of_mem_lpStarSet {N_A : Matrix (Fin c) (Fin k) ℝ}
    {B_A : Fin k → ℝ} {P nu : Fin c → ℝ} (hP : IsConfig P)
    (hnu : nu ∈ lpStarSet N_A B_A P) :
    P ≤ addPositiveMultiplierConfig nu := by
  intro j
  rw [addPositiveMultiplierConfig_apply]
  rcases isConfig_iff.mp hP j with h0 | h1
  · rw [h0]
    split_ifs <;> norm_num
  · have hnonneg : 0 ≤ nu j := ((mem_lpStarSet_iff_of_isConfig hP).mp hnu).2 j h1
    rw [h1, ite_eq_left_iff.mpr fun h ↦ absurd hnonneg h]

/-- Any `nu ∈ lpStarSet N_A B_A P` remains feasible in `lpStarSet N_A B_A` after updating the
configuration to `addPositiveMultiplierConfig nu`. -/
theorem mem_lpStarSet_addPositiveMultiplierConfig {N_A : Matrix (Fin c) (Fin k) ℝ}
    {B_A : Fin k → ℝ} {P nu : Fin c → ℝ} (hnu : nu ∈ lpStarSet N_A B_A P) :
    nu ∈ lpStarSet N_A B_A (addPositiveMultiplierConfig nu) := by
  rw [mem_lpStarSet_iff_of_isConfig (isConfig_addPositiveMultiplierConfig nu)]
  refine ⟨(mem_lpStarSet_iff.mp hnu).1, fun i hi ↦ ?_⟩
  rw [addPositiveMultiplierConfig_apply] at hi
  split_ifs at hi with h0
  · exact h0
  · norm_num at hi

/-- **Corollary 1 (`\label{col:adding_cons}`):** Given `nu ∈ lpStarSet N_A (reducedB N_A B) P`,
enforcing all constraints with `0 ≤ nu j` yields a feasible configuration. -/
theorem isFeasibleConfig_addPositiveMultiplierConfig {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} {B P nu : Fin c → ℝ} (hN : IsNullspaceBasis A N_A)
    (hnu : nu ∈ lpStarSet N_A (reducedB N_A B) P) :
    IsFeasibleConfig A B (addPositiveMultiplierConfig nu) :=
  (isFeasibleConfig_iff_lpStarFeasible hN (isConfig_addPositiveMultiplierConfig nu)).mpr
    ⟨nu, mem_lpStarSet_addPositiveMultiplierConfig hnu⟩

/-- Concrete witness for Corollary 1 (`isFeasibleConfig_addPositiveMultiplierConfig`):
for $A = [1, -1]$, nullspace basis $N_A = [1; 1]$, $B = (1, 1)$, initial configuration
$P = (1, 0)$, and feasible multiplier $\nu = (1/2, 3/2) \in \mathrm{lpStarSet}\,N_A\,B_A\,P$,
updating to `addPositiveMultiplierConfig nu` strictly enlarges $P$ to $(1, 1)$ while preserving
configuration feasibility. -/
theorem corollary1_addPositiveMultiplierConfig_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
    let N_A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let B : Fin 2 → ℝ := fun _ ↦ 1
    let P : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    let nu : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 2 else 3 / 2
    IsNullspaceBasis A N_A ∧
      IsConfig P ∧
      nu ∈ lpStarSet N_A (reducedB N_A B) P ∧
      P ≤ addPositiveMultiplierConfig nu ∧
      P ≠ addPositiveMultiplierConfig nu ∧
      IsFeasibleConfig A B (addPositiveMultiplierConfig nu) := by
  intro A N_A B P nu
  have hN : IsNullspaceBasis A N_A := by
    rw [isNullspaceBasis_iff]
    refine ⟨?_, fun mu₁ mu₂ h ↦ by
      ext i; fin_cases i; simpa [N_A, Matrix.mulVec, dotProduct] using congrFun h 0⟩
    ext lam
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨mu, rfl⟩
      ext i
      fin_cases i
      simp [A, N_A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro hlam
      have h0 := congrFun hlam 0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A,
        Matrix.of_apply, Pi.zero_apply] at h0
      norm_num at h0
      refine ⟨fun _ ↦ lam 0, ?_⟩
      ext i
      fin_cases i
      · simp [N_A, Matrix.mulVec, dotProduct]
      · simp [N_A, Matrix.mulVec, dotProduct]
        linarith
  have hP : IsConfig P := by
    rw [isConfig_iff]
    intro j
    fin_cases j <;> simp [P]
  have hnu : nu ∈ lpStarSet N_A (reducedB N_A B) P := by
    rw [mem_lpStarSet_iff_of_isConfig hP]
    refine ⟨?_, fun i _ ↦ by simp only [nu]; split_ifs <;> norm_num⟩
    ext i
    fin_cases i
    simp [reducedB_def, N_A, B, nu, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hle : P ≤ addPositiveMultiplierConfig nu :=
    le_addPositiveMultiplierConfig_of_mem_lpStarSet hP hnu
  have hne : P ≠ addPositiveMultiplierConfig nu := by
    intro heq
    have h1 := congrFun heq 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [P, nu, h10, ↓reduceIte, addPositiveMultiplierConfig_apply] at h1
    split_ifs at h1 with h3
    · norm_num at h1
    · norm_num at h3
  exact ⟨hN, hP, hnu, hle, hne, isFeasibleConfig_addPositiveMultiplierConfig hN hnu⟩

/-- Initialization (`main.tex`, lines 817–824): `B` always belongs to
`lpStarSet N_A (reducedB N_A B) (addPositiveMultiplierConfig B)`. -/
theorem mem_lpStarSet_nonnegRHSConfig (N_A : Matrix (Fin c) (Fin k) ℝ) (B : Fin c → ℝ) :
    B ∈ lpStarSet N_A (reducedB N_A B) (addPositiveMultiplierConfig B) := by
  rw [mem_lpStarSet_iff_of_isConfig (isConfig_addPositiveMultiplierConfig B)]
  refine ⟨(reducedB_def N_A B).symm, fun i hi ↦ ?_⟩
  rw [addPositiveMultiplierConfig_apply] at hi
  split_ifs at hi with h0
  · exact h0
  · norm_num at hi

/-- Initialization (`main.tex`, lines 817–824): enforcing all constraints with `0 ≤ B i` yields
a feasible configuration (`0` belongs to its admissible input set). -/
theorem isFeasibleConfig_nonnegRHSConfig (A : Matrix (Fin m) (Fin c) ℝ) (B : Fin c → ℝ) :
    IsFeasibleConfig A B (addPositiveMultiplierConfig B) := by
  refine isFeasibleConfig_iff.mpr ⟨isConfig_addPositiveMultiplierConfig B, 0, ?_⟩
  rw [mem_configAdmissibleSet_iff_of_isConfig (isConfig_addPositiveMultiplierConfig B)]
  intro i hi
  rw [addPositiveMultiplierConfig_apply] at hi
  split_ifs at hi with h0
  · simpa [Matrix.mulVec_zero] using h0
  · norm_num at hi

end AddingConstraints

/-! ### Algorithm 2: Iterative Constraint Addition (`\label{alg:iter}`) -/

section IterativeConstraintAddition

variable {m c k : ℕ}

/-- Number of enforced constraints (`P j = 1`) in a configuration `P`. -/
noncomputable def enforcedCount (P : Fin c → ℝ) : ℕ :=
  (Finset.univ.filter fun j ↦ P j = 1).card

/-- Definitional unfolding of `enforcedCount`. -/
lemma enforcedCount_def (P : Fin c → ℝ) :
    enforcedCount P = (Finset.univ.filter fun j ↦ P j = 1).card := by
  rfl

/-- At most `c` constraints can be enforced in `Fin c`. -/
theorem enforcedCount_le (P : Fin c → ℝ) : enforcedCount P ≤ c := by
  rw [enforcedCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin c)

/-- Strictly enlarging a binary configuration (`P ≤ Q` and `P ≠ Q`) strictly increases the
number of enforced constraints. -/
theorem enforcedCount_lt_of_lt {P Q : Fin c → ℝ} (hP : IsConfig P) (hQ : IsConfig Q)
    (hPQ : P ≤ Q) (hne : P ≠ Q) :
    enforcedCount P < enforcedCount Q := by
  have hsub :
      (Finset.univ.filter fun j ↦ P j = 1) ⊆ (Finset.univ.filter fun j ↦ Q j = 1) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, le_antisymm (hQ.le_one j) ?_⟩
    simpa [hj.2] using hPQ j
  have hex : ∃ j : Fin c, P j ≠ Q j := by
    by_contra hall
    apply hne
    ext j
    by_contra hj
    exact hall ⟨j, hj⟩
  obtain ⟨j₀, hj₀⟩ := hex
  have hlt : P j₀ < Q j₀ := lt_of_le_of_ne (hPQ j₀) hj₀
  have hP0 : P j₀ = 0 := by
    rcases isConfig_iff.mp hP j₀ with h0 | h1
    · exact h0
    · exfalso
      linarith [hQ.le_one j₀]
  have hQ1 : Q j₀ = 1 := by
    rcases isConfig_iff.mp hQ j₀ with h0 | h1
    · exfalso
      linarith
    · exact h1
  have hssub :
      (Finset.univ.filter fun j ↦ P j = 1) ⊂ (Finset.univ.filter fun j ↦ Q j = 1) := by
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hQ1⟩, ?_⟩
    simp [hP0]
  rw [enforcedCount_def, enforcedCount_def]
  exact Finset.card_lt_card hssub

private lemma all_eq_one_of_enforcedCount_eq {P : Fin c → ℝ}
    (hc : enforcedCount P = c) (j : Fin c) : P j = 1 := by
  rw [enforcedCount_def] at hc
  have hcard :
      (Finset.univ.filter fun i : Fin c ↦ P i = 1).card =
        (Finset.univ : Finset (Fin c)).card :=
    hc.trans (Finset.card_fin c).symm
  have huniv :
      (Finset.univ.filter fun i : Fin c ↦ P i = 1) = (Finset.univ : Finset (Fin c)) :=
    Finset.eq_univ_of_card _ hcard
  have hj : j ∈ Finset.univ.filter fun i : Fin c ↦ P i = 1 := by
    rw [huniv]
    exact Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

/-- Fuel-bounded inner loop of Algorithm 2 (`\label{alg:iter}`), repeatedly enforcing all
disregarded constraints with nonnegative multipliers until either all disregarded multipliers
are strictly negative or `fuel` reaches `0`. -/
noncomputable def icaLoop (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) :
    ℕ → (Fin c → ℝ) → (Fin c → ℝ) → (Fin c → ℝ) × (Fin c → ℝ)
  | 0, P, nu => (P, nu)
  | fuel + 1, P, nu =>
    @ite _ (∀ j, P j = 0 → nu j < 0) (Classical.propDecidable _)
      (P, nu)
      (let P' := addPositiveMultiplierConfig nu
       match feasibilityCheck N_A B_A P' with
       | some nu' => icaLoop N_A B_A fuel P' nu'
       | none => (P, nu))

private lemma icaLoop_spec (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) :
    ∀ (fuel : ℕ) (P nu : Fin c → ℝ),
      IsConfig P → nu ∈ lpStarSet N_A B_A P →
        let res := icaLoop N_A B_A fuel P nu
        IsConfig res.1 ∧ P ≤ res.1 ∧ res.2 ∈ lpStarSet N_A B_A res.1 ∧
          (c - enforcedCount P ≤ fuel → ∀ j, res.1 j = 0 → res.2 j < 0)
  | 0, P, nu, hP, hnu => by
    refine ⟨hP, le_rfl, hnu, fun hfuel j hj0 ↦ ?_⟩
    dsimp only [icaLoop] at hj0
    have hc_le : enforcedCount P ≤ c := enforcedCount_le P
    have hc_eq : enforcedCount P = c := by omega
    have hj1 := all_eq_one_of_enforcedCount_eq hc_eq j
    linarith
  | fuel + 1, P, nu, hP, hnu => by
    dsimp only [icaLoop]
    split_ifs with hfix
    · exact ⟨hP, le_rfl, hnu, fun _ ↦ hfix⟩
    · classical
      have hnot : ∃ j, P j = 0 ∧ 0 ≤ nu j := by
        by_contra hnone
        apply hfix
        intro j hj
        by_contra hge
        exact hnone ⟨j, hj, le_of_not_gt hge⟩
      obtain ⟨j₀, hj₀_eq, hj₀_nonneg⟩ := hnot
      set P' := addPositiveMultiplierConfig nu
      have hP' : IsConfig P' := isConfig_addPositiveMultiplierConfig nu
      have hPP' : P ≤ P' := le_addPositiveMultiplierConfig_of_mem_lpStarSet hP hnu
      have hne : P ≠ P' := by
        intro heq
        have h1 : P' j₀ = 1 := by
          simp [P', addPositiveMultiplierConfig_apply, hj₀_nonneg]
        have h01 : (0 : ℝ) = 1 := hj₀_eq.symm.trans ((congrFun heq j₀).trans h1)
        norm_num at h01
      have hmem' : nu ∈ lpStarSet N_A B_A P' := mem_lpStarSet_addPositiveMultiplierConfig hnu
      have hsome : (feasibilityCheck N_A B_A P').isSome :=
        feasibilityCheck_isSome_iff.mpr (lpStarFeasible_def N_A B_A P' ▸ ⟨nu, hmem'⟩)
      rcases Option.isSome_iff_exists.mp hsome with ⟨nu', hfc⟩
      rw [hfc]
      have hnu' : nu' ∈ lpStarSet N_A B_A P' := feasibilityCheck_mem_lpStarSet_of_eq_some hfc
      have hrec := icaLoop_spec N_A B_A fuel P' nu' hP' hnu'
      refine ⟨hrec.1, hPP'.trans hrec.2.1, hrec.2.2.1, fun hfuel ↦ ?_⟩
      have hcnt_lt : enforcedCount P < enforcedCount P' := enforcedCount_lt_of_lt hP hP' hPP' hne
      have hcnt_le : enforcedCount P' ≤ c := enforcedCount_le P'
      exact hrec.2.2.2 (by omega)

/-- **Algorithm 2 (`\label{alg:iter}`, `ICA(A, B, P₀)`):** Checks feasibility of `P₀` via
`feasibilityCheck`, falls back to the hard-constraint configuration `hardConfig c n_h` if `P₀` is
infeasible, and iteratively adds nonnegative-multiplier constraints for at most `c` steps. -/
noncomputable def iterativeConstraintAddition (N_A : Matrix (Fin c) (Fin k) ℝ)
    (B_A : Fin k → ℝ) (n_h : ℕ) (P₀ : Fin c → ℝ) :
    (Fin c → ℝ) × Option (Fin c → ℝ) :=
  match feasibilityCheck N_A B_A P₀ with
  | some nu₀ =>
    let res := icaLoop N_A B_A c P₀ nu₀
    (res.1, some res.2)
  | none =>
    match feasibilityCheck N_A B_A (hardConfig c n_h) with
    | some nu₀ =>
      let res := icaLoop N_A B_A c (hardConfig c n_h) nu₀
      (res.1, some res.2)
    | none => (hardConfig c n_h, none)

/-- Definitional unfolding of `iterativeConstraintAddition`. -/
lemma iterativeConstraintAddition_def (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ)
    (n_h : ℕ) (P₀ : Fin c → ℝ) :
    iterativeConstraintAddition N_A B_A n_h P₀ =
      match feasibilityCheck N_A B_A P₀ with
      | some nu₀ =>
        let res := icaLoop N_A B_A c P₀ nu₀
        (res.1, some res.2)
      | none =>
        match feasibilityCheck N_A B_A (hardConfig c n_h) with
        | some nu₀ =>
          let res := icaLoop N_A B_A c (hardConfig c n_h) nu₀
          (res.1, some res.2)
        | none => (hardConfig c n_h, none) := by
  rfl

/-- Under `HardConstraintsCompatible A B n_h` and `IsNullspaceBasis A N_A`,
`iterativeConstraintAddition` always succeeds and returns `(P_out, some nu_out)` with
`IsFeasibleConfig A B P_out` and `nu_out ∈ lpStarSet N_A (reducedB N_A B) P_out`. -/
theorem isFeasibleConfig_iterativeConstraintAddition {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} {B P₀ : Fin c → ℝ} {n_h : ℕ}
    (hN : IsNullspaceBasis A N_A) (hhard : HardConstraintsCompatible A B n_h)
    (hP₀ : IsConfig P₀) :
    ∃ P_out nu_out,
      iterativeConstraintAddition N_A (reducedB N_A B) n_h P₀ = (P_out, some nu_out) ∧
        IsFeasibleConfig A B P_out ∧ nu_out ∈ lpStarSet N_A (reducedB N_A B) P_out := by
  rw [iterativeConstraintAddition_def]
  cases hfc₀ : feasibilityCheck N_A (reducedB N_A B) P₀ with
  | some nu₀ =>
    have hnu₀ := feasibilityCheck_mem_lpStarSet_of_eq_some hfc₀
    have hspec := icaLoop_spec N_A (reducedB N_A B) c P₀ nu₀ hP₀ hnu₀
    refine ⟨(icaLoop N_A (reducedB N_A B) c P₀ nu₀).1,
      (icaLoop N_A (reducedB N_A B) c P₀ nu₀).2, rfl, ?_, hspec.2.2.1⟩
    exact (isFeasibleConfig_iff_lpStarFeasible hN hspec.1).mpr
      (lpStarFeasible_def _ _ _ ▸ ⟨_, hspec.2.2.1⟩)
  | none =>
    have hsome_hard : (feasibilityCheck N_A (reducedB N_A B) (hardConfig c n_h)).isSome :=
      (isFeasibleConfig_iff_feasibilityCheck_isSome hN (isConfig_hardConfig c n_h)).mp
        (hardConstraintsCompatible_iff.mp hhard)
    rcases Option.isSome_iff_exists.mp hsome_hard with ⟨nu₀, hfc_hard⟩
    rw [hfc_hard]
    have hnu₀ := feasibilityCheck_mem_lpStarSet_of_eq_some hfc_hard
    have hspec := icaLoop_spec N_A (reducedB N_A B) c (hardConfig c n_h) nu₀
      (isConfig_hardConfig c n_h) hnu₀
    refine ⟨(icaLoop N_A (reducedB N_A B) c (hardConfig c n_h) nu₀).1,
      (icaLoop N_A (reducedB N_A B) c (hardConfig c n_h) nu₀).2, rfl, ?_, hspec.2.2.1⟩
    exact (isFeasibleConfig_iff_lpStarFeasible hN hspec.1).mpr
      (lpStarFeasible_def _ _ _ ▸ ⟨_, hspec.2.2.1⟩)

/-- If the initial configuration `P₀` is already feasible, `iterativeConstraintAddition` returns a
larger configuration `P₀ ≤ P_out` whose admissible input set is contained in
`configAdmissibleSet A B P₀`. -/
theorem le_iterativeConstraintAddition_of_isFeasibleConfig {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} {B P₀ : Fin c → ℝ} {n_h : ℕ}
    (hN : IsNullspaceBasis A N_A) (hP₀ : IsFeasibleConfig A B P₀) :
    P₀ ≤ (iterativeConstraintAddition N_A (reducedB N_A B) n_h P₀).1 ∧
      configAdmissibleSet A B (iterativeConstraintAddition N_A (reducedB N_A B) n_h P₀).1 ⊆
        configAdmissibleSet A B P₀ := by
  have hP₀_cfg : IsConfig P₀ := (isFeasibleConfig_iff.mp hP₀).1
  have hsome : (feasibilityCheck N_A (reducedB N_A B) P₀).isSome :=
    (isFeasibleConfig_iff_feasibilityCheck_isSome hN hP₀_cfg).mp hP₀
  rcases Option.isSome_iff_exists.mp hsome with ⟨nu₀, hfc₀⟩
  have hnu₀ := feasibilityCheck_mem_lpStarSet_of_eq_some hfc₀
  have hspec := icaLoop_spec N_A (reducedB N_A B) c P₀ nu₀ hP₀_cfg hnu₀
  have hres :
      (iterativeConstraintAddition N_A (reducedB N_A B) n_h P₀).1 =
        (icaLoop N_A (reducedB N_A B) c P₀ nu₀).1 := by
    simp [iterativeConstraintAddition_def, hfc₀]
  rw [hres]
  exact ⟨hspec.2.1, configAdmissibleSet_anti hP₀_cfg hspec.1 hspec.2.1⟩

/-- Because `enforcedCount` increases strictly at every non-terminal step and is bounded by `c`,
when `iterativeConstraintAddition` returns `(P_out, some nu_out)` from a valid `IsConfig P₀`,
every disregarded constraint has strictly negative multiplier
(`∀ j, P_out j = 0 → nu_out j < 0`). -/
theorem iterativeConstraintAddition_fixedPoint {N_A : Matrix (Fin c) (Fin k) ℝ}
    {B_A : Fin k → ℝ} {n_h : ℕ} {P₀ P_out nu_out : Fin c → ℝ} (hP₀ : IsConfig P₀)
    (hres : iterativeConstraintAddition N_A B_A n_h P₀ = (P_out, some nu_out)) :
    ∀ j, P_out j = 0 → nu_out j < 0 := by
  rw [iterativeConstraintAddition_def] at hres
  cases hfc₀ : feasibilityCheck N_A B_A P₀ with
  | some nu₀ =>
    rw [hfc₀] at hres
    dsimp only at hres
    have hnu₀ := feasibilityCheck_mem_lpStarSet_of_eq_some hfc₀
    have hspec := icaLoop_spec N_A B_A c P₀ nu₀ hP₀ hnu₀
    have hP_eq : P_out = (icaLoop N_A B_A c P₀ nu₀).1 := (Prod.mk.inj hres).1.symm
    have hnu_eq : nu_out = (icaLoop N_A B_A c P₀ nu₀).2 :=
      (Option.some.inj (Prod.mk.inj hres).2).symm
    rw [hP_eq, hnu_eq]
    exact hspec.2.2.2 (Nat.sub_le c (enforcedCount P₀))
  | none =>
    rw [hfc₀] at hres
    cases hfc_h : feasibilityCheck N_A B_A (hardConfig c n_h) with
    | some nu₀ =>
      rw [hfc_h] at hres
      dsimp only at hres
      have hnu₀ := feasibilityCheck_mem_lpStarSet_of_eq_some hfc_h
      have hspec := icaLoop_spec N_A B_A c (hardConfig c n_h) nu₀
        (isConfig_hardConfig c n_h) hnu₀
      have hP_eq : P_out = (icaLoop N_A B_A c (hardConfig c n_h) nu₀).1 :=
        (Prod.mk.inj hres).1.symm
      have hnu_eq : nu_out = (icaLoop N_A B_A c (hardConfig c n_h) nu₀).2 :=
        (Option.some.inj (Prod.mk.inj hres).2).symm
      rw [hP_eq, hnu_eq]
      exact hspec.2.2.2 (Nat.sub_le c (enforcedCount (hardConfig c n_h)))
    | none =>
      rw [hfc_h] at hres
      cases (Prod.mk.inj hres).2

end IterativeConstraintAddition

/-! ### Algorithm 3: Local Configuration Search (`\label{alg:local_search}`) -/

section LocalConfigurationSearch

variable {m c k : ℕ}

private noncomputable def sortDescBy (nu : Fin c → ℝ) (s : Finset (Fin c)) : List (Fin c) :=
  let r : Fin c → Fin c → Prop := fun a b ↦ nu b < nu a ∨ (nu b = nu a ∧ a ≤ b)
  have htrans : IsTrans (Fin c) r := ⟨fun a b d hab hbd ↦ by
    rcases hab with h1 | ⟨h1, ha⟩ <;> rcases hbd with h2 | ⟨h2, hb⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h2.trans h1, le_trans ha hb⟩⟩
  have hanti : Std.Antisymm r := ⟨fun a b hab hba ↦ by
    rcases hab with h1 | ⟨_, ha⟩ <;> rcases hba with h2 | ⟨_, hb⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd h1 (by linarith)
    · exact absurd h2 (by linarith)
    · exact le_antisymm ha hb⟩
  have htot : Std.Total r := ⟨fun a b ↦ by
    rcases lt_trichotomy (nu a) (nu b) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq.symm, hab⟩)
      · exact Or.inr (Or.inr ⟨heq, hba⟩)
    · exact Or.inl (Or.inl hgt)⟩
  @Finset.sort (Fin c) s r (Classical.decRel r) htrans hanti htot

private noncomputable def sortAscBy (nu : Fin c → ℝ) (s : Finset (Fin c)) : List (Fin c) :=
  sortDescBy (-nu) s

private lemma isConfig_update_zero {P : Fin c → ℝ} (hP : IsConfig P) (idx : Fin c) :
    IsConfig (fun j ↦ if j = idx then 0 else P j) := by
  rw [isConfig_iff]
  intro j
  split_ifs
  · exact Or.inl rfl
  · exact isConfig_iff.mp hP j

private lemma isConfig_update_one {P : Fin c → ℝ} (hP : IsConfig P) (idx : Fin c) :
    IsConfig (fun j ↦ if j = idx then 1 else P j) := by
  rw [isConfig_iff]
  intro j
  split_ifs
  · exact Or.inr rfl
  · exact isConfig_iff.mp hP j

private noncomputable def lcsAddStep (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ)
    (state : (Fin c → ℝ) × (Fin c → ℝ)) (idx : Fin c) : (Fin c → ℝ) × (Fin c → ℝ) :=
  let P_try : Fin c → ℝ := fun j ↦ if j = idx then 1 else state.1 j
  match feasibilityCheck N_A B_A P_try with
  | some nu_try => (P_try, nu_try)
  | none => state

private lemma lcsAddStep_spec (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ)
    {state : (Fin c → ℝ) × (Fin c → ℝ)} (idx : Fin c)
    (hP : IsConfig state.1) (hnu : state.2 ∈ lpStarSet N_A B_A state.1) :
    let state' := lcsAddStep N_A B_A state idx
    IsConfig state'.1 ∧ state.1 ≤ state'.1 ∧ state'.2 ∈ lpStarSet N_A B_A state'.1 := by
  dsimp only [lcsAddStep]
  cases hfc : feasibilityCheck N_A B_A (fun j ↦ if j = idx then 1 else state.1 j) with
  | some nu_try =>
    refine ⟨isConfig_update_one hP idx, fun j ↦ ?_, feasibilityCheck_mem_lpStarSet_of_eq_some hfc⟩
    dsimp only
    split_ifs
    · exact hP.le_one j
    · exact le_rfl
  | none =>
    exact ⟨hP, le_rfl, hnu⟩

private noncomputable def lcsAddPass (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ)
    (state : (Fin c → ℝ) × (Fin c → ℝ)) : (Fin c → ℝ) × (Fin c → ℝ) :=
  let idxs := sortDescBy state.2 (Finset.univ.filter fun j : Fin c ↦ state.1 j = 0)
  idxs.foldl (lcsAddStep N_A B_A) state

private lemma lcsAddFold_spec (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) :
    ∀ (idxs : List (Fin c)) (state : (Fin c → ℝ) × (Fin c → ℝ)),
      IsConfig state.1 → state.2 ∈ lpStarSet N_A B_A state.1 →
        let state' := idxs.foldl (lcsAddStep N_A B_A) state
        IsConfig state'.1 ∧ state.1 ≤ state'.1 ∧ state'.2 ∈ lpStarSet N_A B_A state'.1
  | [], state, hP, hnu => ⟨hP, le_rfl, hnu⟩
  | idx :: rest, state, hP, hnu => by
    have hstep := lcsAddStep_spec N_A B_A idx hP hnu
    have hrec := lcsAddFold_spec N_A B_A rest (lcsAddStep N_A B_A state idx) hstep.1 hstep.2.2
    exact ⟨hrec.1, hstep.2.1.trans hrec.2.1, hrec.2.2⟩

private noncomputable def lcsAddPasses (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) :
    ℕ → (Fin c → ℝ) × (Fin c → ℝ) → (Fin c → ℝ) × (Fin c → ℝ)
  | 0, state => state
  | D + 1, state => lcsAddPasses N_A B_A D (lcsAddPass N_A B_A state)

private lemma lcsAddPasses_spec (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) :
    ∀ (D : ℕ) (state : (Fin c → ℝ) × (Fin c → ℝ)),
      IsConfig state.1 → state.2 ∈ lpStarSet N_A B_A state.1 →
        let state' := lcsAddPasses N_A B_A D state
        IsConfig state'.1 ∧ state.1 ≤ state'.1 ∧ state'.2 ∈ lpStarSet N_A B_A state'.1
  | 0, state, hP, hnu => ⟨hP, le_rfl, hnu⟩
  | D + 1, state, hP, hnu => by
    have hpass := lcsAddFold_spec N_A B_A
      (sortDescBy state.2 (Finset.univ.filter fun j : Fin c ↦ state.1 j = 0)) state hP hnu
    have hrec := lcsAddPasses_spec N_A B_A D (lcsAddPass N_A B_A state) hpass.1 hpass.2.2
    exact ⟨hrec.1, hpass.2.1.trans hrec.2.1, hrec.2.2⟩

private noncomputable def lcsDropStep (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ)
    (state : Bool × (Fin c → ℝ) × (Fin c → ℝ)) (idx : Fin c) :
    Bool × (Fin c → ℝ) × (Fin c → ℝ) :=
  if state.1 then
    state
  else
    let P_try : Fin c → ℝ := fun j ↦ if j = idx then 0 else state.2.1 j
    match feasibilityCheck N_A B_A P_try with
    | some nu_try => (true, P_try, nu_try)
    | none => (false, P_try, state.2.2)

private lemma lcsDropStep_spec (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) (n_h : ℕ)
    {state : Bool × (Fin c → ℝ) × (Fin c → ℝ)} {idx : Fin c} (hidx : n_h ≤ (idx : ℕ))
    (hP : IsConfig state.2.1)
    (hvalid : state.1 = true → state.2.2 ∈ lpStarSet N_A B_A state.2.1) :
    let state' := lcsDropStep N_A B_A state idx
    IsConfig state'.2.1 ∧
      (state'.1 = true → state'.2.2 ∈ lpStarSet N_A B_A state'.2.1) ∧
      (∀ j : Fin c, (j : ℕ) < n_h → state'.2.1 j = state.2.1 j) := by
  dsimp only [lcsDropStep]
  split_ifs with hfound
  · exact ⟨hP, hvalid, fun _ _ ↦ rfl⟩
  · have hhard_eq :
        ∀ j : Fin c, (j : ℕ) < n_h → (if j = idx then 0 else state.2.1 j) = state.2.1 j := by
      intro j hj
      split_ifs with hji
      · subst hji
        exact absurd hj (Nat.not_lt.mpr hidx)
      · rfl
    cases hfc : feasibilityCheck N_A B_A (fun j ↦ if j = idx then 0 else state.2.1 j) with
    | some nu_try =>
      exact ⟨isConfig_update_zero hP idx, fun _ ↦ feasibilityCheck_mem_lpStarSet_of_eq_some hfc,
        hhard_eq⟩
    | none =>
      exact ⟨isConfig_update_zero hP idx, fun h ↦ Bool.noConfusion h, hhard_eq⟩

private noncomputable def lcsDropPass (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ)
    (n_h : ℕ) (P_prev : Fin c → ℝ) (state : Bool × (Fin c → ℝ) × (Fin c → ℝ)) :
    Bool × (Fin c → ℝ) × (Fin c → ℝ) :=
  let idxs := sortAscBy state.2.2
    (Finset.univ.filter fun j : Fin c ↦ n_h ≤ (j : ℕ) ∧ P_prev j = 1)
  idxs.foldl (lcsDropStep N_A B_A) state

private lemma lcsDropFold_spec (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) (n_h : ℕ) :
    ∀ (idxs : List (Fin c)) (state : Bool × (Fin c → ℝ) × (Fin c → ℝ)),
      (∀ idx ∈ idxs, n_h ≤ (idx : ℕ)) →
      IsConfig state.2.1 →
      (state.1 = true → state.2.2 ∈ lpStarSet N_A B_A state.2.1) →
        let state' := idxs.foldl (lcsDropStep N_A B_A) state
        IsConfig state'.2.1 ∧
          (state'.1 = true → state'.2.2 ∈ lpStarSet N_A B_A state'.2.1) ∧
          (∀ j : Fin c, (j : ℕ) < n_h → state'.2.1 j = state.2.1 j)
  | [], state, _, hP, hvalid => ⟨hP, hvalid, fun _ _ ↦ rfl⟩
  | idx :: rest, state, hidxs, hP, hvalid => by
    have hidx : n_h ≤ (idx : ℕ) := hidxs idx (List.mem_cons_self)
    have hrest : ∀ i ∈ rest, n_h ≤ (i : ℕ) := fun i hi ↦ hidxs i (List.mem_cons_of_mem _ hi)
    have hstep := lcsDropStep_spec N_A B_A n_h hidx hP hvalid
    have hrec := lcsDropFold_spec N_A B_A n_h rest (lcsDropStep N_A B_A state idx)
      hrest hstep.1 hstep.2.1
    exact ⟨hrec.1, hrec.2.1, fun j hj ↦ (hrec.2.2 j hj).trans (hstep.2.2 j hj)⟩

private noncomputable def lcsDropPasses (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ)
    (n_h : ℕ) (P_prev : Fin c → ℝ) :
    ℕ → Bool × (Fin c → ℝ) × (Fin c → ℝ) → Bool × (Fin c → ℝ) × (Fin c → ℝ)
  | 0, state => state
  | D + 1, state => lcsDropPasses N_A B_A n_h P_prev D (lcsDropPass N_A B_A n_h P_prev state)

private lemma lcsDropPasses_spec (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ)
    (n_h : ℕ) (P_prev : Fin c → ℝ) :
    ∀ (D : ℕ) (state : Bool × (Fin c → ℝ) × (Fin c → ℝ)),
      IsConfig state.2.1 →
      (state.1 = true → state.2.2 ∈ lpStarSet N_A B_A state.2.1) →
        let state' := lcsDropPasses N_A B_A n_h P_prev D state
        IsConfig state'.2.1 ∧
          (state'.1 = true → state'.2.2 ∈ lpStarSet N_A B_A state'.2.1) ∧
          (∀ j : Fin c, (j : ℕ) < n_h → state'.2.1 j = state.2.1 j)
  | 0, state, hP, hvalid => ⟨hP, hvalid, fun _ _ ↦ rfl⟩
  | D + 1, state, hP, hvalid => by
    have hidxs :
        ∀ idx ∈ sortAscBy state.2.2
          (Finset.univ.filter fun j : Fin c ↦ n_h ≤ (j : ℕ) ∧ P_prev j = 1),
          n_h ≤ (idx : ℕ) := by
      intro idx hmem
      rw [sortAscBy, sortDescBy, Finset.mem_sort, Finset.mem_filter] at hmem
      exact hmem.2.1
    have hpass := lcsDropFold_spec N_A B_A n_h
      (sortAscBy state.2.2 (Finset.univ.filter fun j : Fin c ↦ n_h ≤ (j : ℕ) ∧ P_prev j = 1))
      state hidxs hP hvalid
    have hrec := lcsDropPasses_spec N_A B_A n_h P_prev D
      (lcsDropPass N_A B_A n_h P_prev state) hpass.1 hpass.2.1
    exact ⟨hrec.1, hrec.2.1, fun j hj ↦ (hrec.2.2 j hj).trans (hpass.2.2 j hj)⟩

/-- **Algorithm 3 (`\label{alg:local_search}`, `LCS(A, B, P, P^-, ν^-, D)`):** Starting from a
current configuration `P`, if `P` is feasible (`FLAG = TRUE`), runs `ICA` and then performs `D`
greedy passes attempting to enforce disregarded constraints sorted by descending multiplier; if `P`
is infeasible (`FLAG = FALSE`), performs `D` greedy passes removing soft enforced constraints
`n_h ≤ j` with `P_prev j = 1` sorted by ascending `nu_prev j` until feasibility is restored,
falling back to `ICA` initialized at `hardConfig c n_h` if none succeeds. -/
noncomputable def localConfigurationSearch (N_A : Matrix (Fin c) (Fin k) ℝ)
    (B_A : Fin k → ℝ) (n_h D : ℕ) (P P_prev nu_prev : Fin c → ℝ) : Fin c → ℝ :=
  match feasibilityCheck N_A B_A P with
  | some nu =>
    let icaRes := icaLoop N_A B_A c P nu
    (lcsAddPasses N_A B_A D icaRes).1
  | none =>
    let dropRes := lcsDropPasses N_A B_A n_h P_prev D (false, P, nu_prev)
    if dropRes.1 then
      dropRes.2.1
    else
      (iterativeConstraintAddition N_A B_A n_h (hardConfig c n_h)).1

/-- Under `IsNullspaceBasis A N_A`, `HardConstraintsCompatible A B n_h`, and `IsConfig P`,
`localConfigurationSearch` always returns a feasible configuration. -/
theorem isFeasibleConfig_localConfigurationSearch {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} {B P P_prev nu_prev : Fin c → ℝ} {n_h D : ℕ}
    (hN : IsNullspaceBasis A N_A) (hhard : HardConstraintsCompatible A B n_h)
    (hP : IsConfig P) :
    IsFeasibleConfig A B
      (localConfigurationSearch N_A (reducedB N_A B) n_h D P P_prev nu_prev) := by
  dsimp only [localConfigurationSearch]
  cases hfc : feasibilityCheck N_A (reducedB N_A B) P with
  | some nu =>
    have hnu := feasibilityCheck_mem_lpStarSet_of_eq_some hfc
    have hica := icaLoop_spec N_A (reducedB N_A B) c P nu hP hnu
    have hlcs := lcsAddPasses_spec N_A (reducedB N_A B) D (icaLoop N_A (reducedB N_A B) c P nu)
      hica.1 hica.2.2.1
    exact (isFeasibleConfig_iff_lpStarFeasible hN hlcs.1).mpr
      (lpStarFeasible_def _ _ _ ▸ ⟨_, hlcs.2.2⟩)
  | none =>
    have hdrop := lcsDropPasses_spec N_A (reducedB N_A B) n_h P_prev D (false, P, nu_prev)
      hP (fun h ↦ Bool.noConfusion h)
    split_ifs with hfound
    · exact (isFeasibleConfig_iff_lpStarFeasible hN hdrop.1).mpr
        (lpStarFeasible_def _ _ _ ▸ ⟨_, hdrop.2.1 hfound⟩)
    · obtain ⟨P_out, _, hres, hfeas, _⟩ := isFeasibleConfig_iterativeConstraintAddition hN hhard
        (isConfig_hardConfig c n_h)
      simpa [hres] using hfeas

/-- If `P` is already feasible, `localConfigurationSearch` returns a larger configuration
`P ≤ P_out` whose admissible input set is contained in `configAdmissibleSet A B P`. -/
theorem le_localConfigurationSearch_of_isFeasibleConfig {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} {B P P_prev nu_prev : Fin c → ℝ} {n_h D : ℕ}
    (hN : IsNullspaceBasis A N_A) (hP : IsFeasibleConfig A B P) :
    P ≤ localConfigurationSearch N_A (reducedB N_A B) n_h D P P_prev nu_prev ∧
      configAdmissibleSet A B
        (localConfigurationSearch N_A (reducedB N_A B) n_h D P P_prev nu_prev) ⊆
        configAdmissibleSet A B P := by
  have hP_cfg : IsConfig P := (isFeasibleConfig_iff.mp hP).1
  have hsome : (feasibilityCheck N_A (reducedB N_A B) P).isSome :=
    (isFeasibleConfig_iff_feasibilityCheck_isSome hN hP_cfg).mp hP
  rcases Option.isSome_iff_exists.mp hsome with ⟨nu, hfc⟩
  have hnu := feasibilityCheck_mem_lpStarSet_of_eq_some hfc
  have hica := icaLoop_spec N_A (reducedB N_A B) c P nu hP_cfg hnu
  have hlcs := lcsAddPasses_spec N_A (reducedB N_A B) D (icaLoop N_A (reducedB N_A B) c P nu)
    hica.1 hica.2.2.1
  have hle : P ≤ localConfigurationSearch N_A (reducedB N_A B) n_h D P P_prev nu_prev := by
    simpa [localConfigurationSearch, hfc] using hica.2.1.trans hlcs.2.1
  have hcfg :
      IsConfig (localConfigurationSearch N_A (reducedB N_A B) n_h D P P_prev nu_prev) := by
    simpa [localConfigurationSearch, hfc] using hlcs.1
  exact ⟨hle, configAdmissibleSet_anti hP_cfg hcfg hle⟩

/-- If `P` enforces all hard constraints (`hardConfig c n_h ≤ P`), then
`localConfigurationSearch` preserves all hard constraints (`hardConfig c n_h ≤ ...`). -/
theorem hardConfig_le_localConfigurationSearch {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} {B P P_prev nu_prev : Fin c → ℝ} {n_h D : ℕ}
    (hN : IsNullspaceBasis A N_A) (hhard : HardConstraintsCompatible A B n_h)
    (hP : IsConfig P) (hhard_le : hardConfig c n_h ≤ P) :
    hardConfig c n_h ≤ localConfigurationSearch N_A (reducedB N_A B) n_h D P P_prev nu_prev := by
  dsimp only [localConfigurationSearch]
  cases hfc : feasibilityCheck N_A (reducedB N_A B) P with
  | some nu =>
    have hnu := feasibilityCheck_mem_lpStarSet_of_eq_some hfc
    have hica := icaLoop_spec N_A (reducedB N_A B) c P nu hP hnu
    have hlcs := lcsAddPasses_spec N_A (reducedB N_A B) D (icaLoop N_A (reducedB N_A B) c P nu)
      hica.1 hica.2.2.1
    exact hhard_le.trans (hica.2.1.trans hlcs.2.1)
  | none =>
    dsimp only
    have hdrop := lcsDropPasses_spec N_A (reducedB N_A B) n_h P_prev D (false, P, nu_prev)
      hP (fun h ↦ Bool.noConfusion h)
    split_ifs with hfound
    · intro j
      by_cases hj : (j : ℕ) < n_h
      · rw [hdrop.2.2 j hj]
        exact hhard_le j
      · rw [hardConfig_apply_of_ge (not_lt.mp hj)]
        exact hdrop.1.nonneg j
    · exact (le_iterativeConstraintAddition_of_isFeasibleConfig hN
        (hardConstraintsCompatible_iff.mp hhard)).1

end LocalConfigurationSearch

end Papers.arxiv_2505_05502
