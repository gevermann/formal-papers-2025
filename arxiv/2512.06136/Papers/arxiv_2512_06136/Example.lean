module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhang Li, M. Kanat Camlibel,
   "Data-driven Synchronization for Network Systems with Noiseless Data", arXiv:2512.06136 (v1),
   https://arxiv.org/abs/2512.06136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06136.DataDrivenSync
public import Papers.arxiv_2512_06136.ExampleTopology
public import Papers.arxiv_2512_06136.ExampleDynamics

/-!
# Data-Driven Illustrative Example: Non-Identifiability and Gain Synthesis

This module formalizes the data-driven numerical simulation, rank and non-identifiability analysis,
explicit generalized right inverses, and end-to-end instantiation of the main data-driven
synchronization theorem for the four-agent illustrative example from Yongzhang Li and
M. Kanat Camlibel, *Data-driven Synchronization for Network Systems with Noiseless Data*
(`arXiv:2512.06136v1`), under standard Lean axioms.

Starting from the collected input-state trajectory (`exampleInputTraj`, `exampleStateTraj`) and
the resulting data matrices (`exampleUMinus`, `exampleXMinus`, `exampleXPlus`), we verify:

1. **Noiseless trajectory and data consistency**: `isTrajectoryOf_example` and
   `mem_dataConsistentSet_exampleTrue` confirm that `(exampleATrue, exampleBTrue)` generates the
   measured data and belongs to `dataConsistentSet exampleUMinus exampleXMinus exampleXPlus`.
2. **Explicit right inverses and gain recovery**: the three rational $4 \times 3$ right inverses
   `exampleXR1`, `exampleXR2`, `exampleXR3` (bundled as `exampleXR`) satisfy
   `isRightInverse_exampleXR`, certifying `hasFullRowRank_exampleXMinus`, the eigenvalue-indexed
   compatibility relation `compat_exampleXR`, exact recovery of `exampleK` via `dataDrivenGain`
   (`dataDrivenGain_example_eq`), and closed-loop modal Schur stability
   (`isSchurStable_exampleXPlus_mul_exampleXR`).
3. **Rank, non-identifiability, and inline block-transpose correction**:
   `not_hasFullRowRank_fromRows_example` shows that $\begin{bmatrix} X_- \\ U_- \end{bmatrix}$
   does not have full row rank (implying `not_subsingleton_dataConsistentSet_example` and
   `exists_ne_mem_dataConsistentSet_example`), while `hasFullRowRank_fromCols_transpose_example`
   documents that the literal horizontal block matrix $\begin{bmatrix} X_-^\top & U_-^\top
   \end{bmatrix}$ has full row rank $4$.
4. **Data-driven synchronization instantiation**: `isInformativeForSync_example`,
   `isSynchronized_example_dataDrivenGain`, and
   `forall_mem_dataConsistentSet_isSynchronized_example` certify synchronization for the true plant
   and for every data-consistent model pair $(A, B) \in \Sigma_{\mathcal{D}}$.

## Main declarations

- `Papers.«arxiv-2512.06136».exampleInputTraj`,
  `Papers.«arxiv-2512.06136».exampleStateTraj`,
  `Papers.«arxiv-2512.06136».exampleUMinus`,
  `Papers.«arxiv-2512.06136».exampleXMinus`,
  `Papers.«arxiv-2512.06136».exampleXPlus`,
  `Papers.«arxiv-2512.06136».isTrajectoryOf_example`,
  `Papers.«arxiv-2512.06136».mem_dataConsistentSet_exampleTrue`
- `Papers.«arxiv-2512.06136».exampleXR1`,
  `Papers.«arxiv-2512.06136».exampleXR2`,
  `Papers.«arxiv-2512.06136».exampleXR3`,
  `Papers.«arxiv-2512.06136».exampleXR`,
  `Papers.«arxiv-2512.06136».isRightInverse_exampleXR`,
  `Papers.«arxiv-2512.06136».hasFullRowRank_exampleXMinus`,
  `Papers.«arxiv-2512.06136».exampleUMinus_mul_exampleXR_eq`,
  `Papers.«arxiv-2512.06136».compat_exampleXR`,
  `Papers.«arxiv-2512.06136».dataDrivenGain_example_eq`,
  `Papers.«arxiv-2512.06136».exampleXPlus_mul_exampleXR_eq`,
  `Papers.«arxiv-2512.06136».isSchurStable_exampleXPlus_mul_exampleXR`
- `Papers.«arxiv-2512.06136».hasFullRowRank_fromCols_transpose_example`,
  `Papers.«arxiv-2512.06136».not_hasFullRowRank_fromRows_example`,
  `Papers.«arxiv-2512.06136».not_subsingleton_dataConsistentSet_example`,
  `Papers.«arxiv-2512.06136».exists_ne_mem_dataConsistentSet_example`
- `Papers.«arxiv-2512.06136».isInformativeForSync_example`,
  `Papers.«arxiv-2512.06136».isSynchronized_example_dataDrivenGain`,
  `Papers.«arxiv-2512.06136».forall_mem_dataConsistentSet_isSynchronized_example`

## Source correspondence

- Collected input-state trajectory and data matrices (`ifacconf.tex`, lines 433–443):
  `exampleInputTraj`, `exampleStateTraj`, `exampleUMinus`, `exampleXMinus`, `exampleXPlus`,
  `isTrajectoryOf_example`, `mem_dataConsistentSet_exampleTrue`.
- Explicit right inverses and compatibility (`ifacconf.tex`, lines 479–499):
  `exampleXR1`, `exampleXR2`, `exampleXR3`, `exampleXR`, `isRightInverse_exampleXR`,
  `hasFullRowRank_exampleXMinus`, `exampleUMinus_mul_exampleXR_eq`, `compat_exampleXR`.
- Rank, non-identifiability, and inline block-transpose correction (`ifacconf.tex`, line 478):
  `hasFullRowRank_fromCols_transpose_example`, `not_hasFullRowRank_fromRows_example`,
  `not_subsingleton_dataConsistentSet_example`, `exists_ne_mem_dataConsistentSet_example`.
- Data-driven informativity, gain construction, and network synchronization (`ifacconf.tex`,
  lines 520–528, instantiating the main data-driven synchronization theorem from lines 318–331):
  `dataDrivenGain_example_eq`, `exampleXPlus_mul_exampleXR_eq`,
  `isSchurStable_exampleXPlus_mul_exampleXR`, `isInformativeForSync_example`,
  `isSynchronized_example_dataDrivenGain`,
  `forall_mem_dataConsistentSet_isSynchronized_example`.

## Formalization notes

- **Inline block-transpose notation (`ifacconf.tex`, `arXiv:2512.06136v1`, line 478)**: In
  Section 4, the prose states that $\begin{bmatrix} X_-^\top & U_-^\top \end{bmatrix}$ does not
  have full row rank, omitting the outer transpose on
  $\begin{bmatrix} X_-^\top & U_-^\top \end{bmatrix}^\top = \begin{bmatrix} X_- \\ U_-
  \end{bmatrix}$. For the illustrative data matrices `(exampleUMinus, exampleXMinus)`, the
  horizontal $4 \times 5$ matrix $\begin{bmatrix} X_-^\top & U_-^\top \end{bmatrix}$ actually
  has full row rank $4$ (`hasFullRowRank_fromCols_transpose_example`, certified by an explicit
  $5 \times 4$ right inverse), whereas the vertically stacked $5 \times 4$ matrix
  $\begin{bmatrix} X_- \\ U_- \end{bmatrix}$ fails to have full row rank
  (`not_hasFullRowRank_fromRows_example`), yielding the stated non-identifiability of
  $(A_{\mathrm{true}}, B_{\mathrm{true}})$ (`not_subsingleton_dataConsistentSet_example`,
  `exists_ne_mem_dataConsistentSet_example`).
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2512_06136

/-! ### Collected Input-State Trajectory and Data Matrices -/

/-- Measured input sequence $(u(0), u(1), u(2), u(3))$ collected from a single agent in the
illustrative network example. -/
def exampleInputTraj : Fin 4 → Fin 2 → ℝ :=
  ![![1, -1], ![-1, 1], ![-1, 1], ![-1, 1]]

/-- Definitional formula for `exampleInputTraj`. -/
theorem exampleInputTraj_def :
    exampleInputTraj = ![![1, -1], ![-1, 1], ![-1, 1], ![-1, 1]] := by
  rfl

/-- Entrywise evaluation of `exampleInputTraj`. -/
@[simp, grind =]
theorem exampleInputTraj_apply (k : Fin 4) (i : Fin 2) :
    exampleInputTraj k i =
      (![![1, -1], ![-1, 1], ![-1, 1], ![-1, 1]] : Fin 4 → Fin 2 → ℝ) k i := by
  rfl

/-- Measured state sequence $(x(0), x(1), x(2), x(3), x(4))$ collected from a single agent in the
illustrative network example. -/
def exampleStateTraj : Fin 5 → Fin 3 → ℝ :=
  ![![1, 0, 1], ![1, 2, 0], ![3, 1, 1], ![4, 1, 2], ![5, 2, 3]]

/-- Definitional formula for `exampleStateTraj`. -/
theorem exampleStateTraj_def :
    exampleStateTraj = ![![1, 0, 1], ![1, 2, 0], ![3, 1, 1], ![4, 1, 2], ![5, 2, 3]] := by
  rfl

/-- Entrywise evaluation of `exampleStateTraj`. -/
@[simp, grind =]
theorem exampleStateTraj_apply (k : Fin 5) (i : Fin 3) :
    exampleStateTraj k i =
      (![![1, 0, 1], ![1, 2, 0], ![3, 1, 1], ![4, 1, 2], ![5, 2, 3]] :
        Fin 5 → Fin 3 → ℝ) k i := by
  rfl

/-- Input data matrix $U_- \in \mathbb{R}^{2 \times 4}$ formed from `exampleInputTraj`. -/
def exampleUMinus : Matrix (Fin 2) (Fin 4) ℝ :=
  inputDataMatrix exampleInputTraj

/-- Definitional formula for `exampleUMinus`. -/
theorem exampleUMinus_def : exampleUMinus = inputDataMatrix exampleInputTraj := by
  rfl

/-- Entrywise evaluation of `exampleUMinus`. -/
@[simp, grind =]
theorem exampleUMinus_apply (i : Fin 2) (k : Fin 4) :
    exampleUMinus i k = exampleInputTraj k i := by
  rw [exampleUMinus_def, inputDataMatrix_apply]

/-- Prior-state data matrix $X_- \in \mathbb{R}^{3 \times 4}$ formed from `exampleStateTraj`. -/
def exampleXMinus : Matrix (Fin 3) (Fin 4) ℝ :=
  priorStateMatrix exampleStateTraj

/-- Definitional formula for `exampleXMinus`. -/
theorem exampleXMinus_def : exampleXMinus = priorStateMatrix exampleStateTraj := by
  rfl

/-- Entrywise evaluation of `exampleXMinus`. -/
@[simp, grind =]
theorem exampleXMinus_apply (i : Fin 3) (k : Fin 4) :
    exampleXMinus i k = exampleStateTraj k.castSucc i := by
  rw [exampleXMinus_def, priorStateMatrix_apply]

/-- Next-state data matrix $X_+ \in \mathbb{R}^{3 \times 4}$ formed from `exampleStateTraj`. -/
def exampleXPlus : Matrix (Fin 3) (Fin 4) ℝ :=
  nextStateMatrix exampleStateTraj

/-- Definitional formula for `exampleXPlus`. -/
theorem exampleXPlus_def : exampleXPlus = nextStateMatrix exampleStateTraj := by
  rfl

/-- Entrywise evaluation of `exampleXPlus`. -/
@[simp, grind =]
theorem exampleXPlus_apply (i : Fin 3) (k : Fin 4) :
    exampleXPlus i k = exampleStateTraj k.succ i := by
  rw [exampleXPlus_def, nextStateMatrix_apply]

/-- The collected sequences `(exampleInputTraj, exampleStateTraj)` form a noiseless trajectory of
the true open-loop system `(exampleATrue, exampleBTrue)`. -/
theorem isTrajectoryOf_example :
    IsTrajectoryOf exampleATrue exampleBTrue exampleInputTraj exampleStateTraj := by
  rw [isTrajectoryOf_iff]
  intro k
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num

/-- The true plant `(exampleATrue, exampleBTrue)` belongs to the data-consistent set
$\Sigma_{\mathcal{D}}$ determined by `(exampleUMinus, exampleXMinus, exampleXPlus)`. -/
theorem mem_dataConsistentSet_exampleTrue :
    (exampleATrue, exampleBTrue) ∈
      dataConsistentSet exampleUMinus exampleXMinus exampleXPlus := by
  rw [exampleUMinus_def, exampleXMinus_def, exampleXPlus_def]
  exact isTrajectoryOf_example.mem_dataConsistentSet

/-! ### Explicit Right Inverses and Compatibility -/

/-- First explicit right inverse $(X_-^R)_1 \in \mathbb{R}^{4 \times 3}$ of `exampleXMinus`,
associated with the first non-synchronization eigenvalue $\lambda_1 = 1$. -/
def exampleXR1 : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of
    ![![5 / 12, 5 / 6, 29 / 36],
      ![-1 / 3, 2 / 3, 1 / 3],
      ![7 / 4, 1 / 6, -55 / 36],
      ![-13 / 12, -1 / 2, 31 / 36]]

/-- Definitional formula for `exampleXR1`. -/
theorem exampleXR1_def :
    exampleXR1 =
      Matrix.of
        ![![5 / 12, 5 / 6, 29 / 36],
          ![-1 / 3, 2 / 3, 1 / 3],
          ![7 / 4, 1 / 6, -55 / 36],
          ![-13 / 12, -1 / 2, 31 / 36]] := by
  rfl

/-- Entrywise evaluation of `exampleXR1`. -/
@[simp, grind =]
theorem exampleXR1_apply (i : Fin 4) (j : Fin 3) :
    exampleXR1 i j =
      (![![5 / 12, 5 / 6, 29 / 36],
        ![-1 / 3, 2 / 3, 1 / 3],
        ![7 / 4, 1 / 6, -55 / 36],
        ![-13 / 12, -1 / 2, 31 / 36]] : Fin 4 → Fin 3 → ℝ) i j := by
  rfl

/-- Second explicit right inverse $(X_-^R)_2 \in \mathbb{R}^{4 \times 3}$ of `exampleXMinus`,
associated with the second non-synchronization eigenvalue $\lambda_2 = 3$. -/
def exampleXR2 : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of
    ![![7 / 12, 11 / 6, 37 / 12],
      ![-1 / 3, 2 / 3, 1 / 3],
      ![23 / 12, 7 / 6, 3 / 4],
      ![-5 / 4, -3 / 2, -17 / 12]]

/-- Definitional formula for `exampleXR2`. -/
theorem exampleXR2_def :
    exampleXR2 =
      Matrix.of
        ![![7 / 12, 11 / 6, 37 / 12],
          ![-1 / 3, 2 / 3, 1 / 3],
          ![23 / 12, 7 / 6, 3 / 4],
          ![-5 / 4, -3 / 2, -17 / 12]] := by
  rfl

/-- Entrywise evaluation of `exampleXR2`. -/
@[simp, grind =]
theorem exampleXR2_apply (i : Fin 4) (j : Fin 3) :
    exampleXR2 i j =
      (![![7 / 12, 11 / 6, 37 / 12],
        ![-1 / 3, 2 / 3, 1 / 3],
        ![23 / 12, 7 / 6, 3 / 4],
        ![-5 / 4, -3 / 2, -17 / 12]] : Fin 4 → Fin 3 → ℝ) i j := by
  rfl

/-- Third explicit right inverse $(X_-^R)_3 \in \mathbb{R}^{4 \times 3}$ of `exampleXMinus`,
associated with the third non-synchronization eigenvalue $\lambda_3 = 4$. -/
def exampleXR3 : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of
    ![![2 / 3, 7 / 3, 38 / 9],
      ![-1 / 3, 2 / 3, 1 / 3],
      ![2, 5 / 3, 17 / 9],
      ![-4 / 3, -2, -23 / 9]]

/-- Definitional formula for `exampleXR3`. -/
theorem exampleXR3_def :
    exampleXR3 =
      Matrix.of
        ![![2 / 3, 7 / 3, 38 / 9],
          ![-1 / 3, 2 / 3, 1 / 3],
          ![2, 5 / 3, 17 / 9],
          ![-4 / 3, -2, -23 / 9]] := by
  rfl

/-- Entrywise evaluation of `exampleXR3`. -/
@[simp, grind =]
theorem exampleXR3_apply (i : Fin 4) (j : Fin 3) :
    exampleXR3 i j =
      (![![2 / 3, 7 / 3, 38 / 9],
        ![-1 / 3, 2 / 3, 1 / 3],
        ![2, 5 / 3, 17 / 9],
        ![-4 / 3, -2, -23 / 9]] : Fin 4 → Fin 3 → ℝ) i j := by
  rfl

/-- Indexed family `((X_-^R)_1, (X_-^R)_2, (X_-^R)_3)` of explicit right inverses of
`exampleXMinus`. -/
def exampleXR : Fin 3 → Matrix (Fin 4) (Fin 3) ℝ :=
  ![exampleXR1, exampleXR2, exampleXR3]

/-- Definitional formula for `exampleXR`. -/
theorem exampleXR_def : exampleXR = ![exampleXR1, exampleXR2, exampleXR3] := by
  rfl

/-- Evaluation of `exampleXR` at index `i : Fin 3`. -/
@[simp, grind =]
theorem exampleXR_apply (i : Fin 3) :
    exampleXR i =
      (![exampleXR1, exampleXR2, exampleXR3] : Fin 3 → Matrix (Fin 4) (Fin 3) ℝ) i := by
  rfl

/-- Each matrix `exampleXR i` for $i \in \{0, 1, 2\}$ is a right inverse of `exampleXMinus`. -/
theorem isRightInverse_exampleXR (i : Fin 3) : IsRightInverse exampleXMinus (exampleXR i) := by
  rw [isRightInverse_iff]
  fin_cases i <;>
  · ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- The prior-state data matrix `exampleXMinus` has full row rank $3$. -/
theorem hasFullRowRank_exampleXMinus : exampleXMinus.HasFullRowRank :=
  (hasFullRowRank_iff_exists_isRightInverse exampleXMinus).mpr
    ⟨exampleXR 0, isRightInverse_exampleXR 0⟩

/-- Multiplying the input data matrix `exampleUMinus` by each right inverse `exampleXR i`
produces `exampleEig i • exampleK`. -/
theorem exampleUMinus_mul_exampleXR_eq (i : Fin 3) :
    exampleUMinus * exampleXR i = exampleEig i • exampleK := by
  fin_cases i <;>
  · ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- The right-inverse family `exampleXR` satisfies the cross-eigenvalue compatibility equation
$U_- (\lambda_i (X_-^R)_j - \lambda_j (X_-^R)_i) = 0$ for all $i, j \in \{0, 1, 2\}$. -/
theorem compat_exampleXR (i j : Fin 3) :
    exampleUMinus * (exampleEig i • exampleXR j - exampleEig j • exampleXR i) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, exampleUMinus_mul_exampleXR_eq j,
    exampleUMinus_mul_exampleXR_eq i, smul_smul, smul_smul, mul_comm (exampleEig i), sub_self]

/-- The data-driven feedback gain constructed from `(exampleUMinus, exampleXR, exampleEig)` equals
the synchronizing gain `exampleK`. -/
theorem dataDrivenGain_example_eq :
    dataDrivenGain exampleUMinus exampleXR exampleEig = exampleK := by
  rw [dataDrivenGain_def, exampleUMinus_mul_exampleXR_eq 0]
  simp

/-- Multiplying `exampleXPlus` on the right by `exampleXR i` reproduces the modal closed-loop
matrix $A_{\mathrm{true}} + \lambda_i B_{\mathrm{true}} K$. -/
theorem exampleXPlus_mul_exampleXR_eq (i : Fin 3) :
    exampleXPlus * exampleXR i = exampleATrue + exampleEig i • (exampleBTrue * exampleK) := by
  have hcons : exampleXPlus = exampleATrue * exampleXMinus + exampleBTrue * exampleUMinus :=
    mem_dataConsistentSet_iff.mp mem_dataConsistentSet_exampleTrue
  have hinv : exampleXMinus * exampleXR i = 1 :=
    isRightInverse_iff.mp (isRightInverse_exampleXR i)
  calc
    exampleXPlus * exampleXR i =
        (exampleATrue * exampleXMinus + exampleBTrue * exampleUMinus) * exampleXR i := by
      rw [hcons]
    _ = exampleATrue * (exampleXMinus * exampleXR i) +
        exampleBTrue * (exampleUMinus * exampleXR i) := by
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = exampleATrue + exampleEig i • (exampleBTrue * exampleK) := by
      rw [hinv, exampleUMinus_mul_exampleXR_eq i, Matrix.mul_one, Matrix.mul_smul]

/-- For each $i \in \{0, 1, 2\}$, the matrix product `exampleXPlus * exampleXR i` is Schur
stable. -/
theorem isSchurStable_exampleXPlus_mul_exampleXR (i : Fin 3) :
    (exampleXPlus * exampleXR i).IsSchurStable := by
  rw [exampleXPlus_mul_exampleXR_eq i]
  exact isSchurStable_exampleATrue_add_smul_exampleK i

/-! ### Rank, Non-Identifiability, and Inline Block-Transpose Correction -/

/-- The $4 \times 5$ horizontal block matrix $\begin{bmatrix} X_-^\top & U_-^\top \end{bmatrix}$
formed from `(exampleXMinus, exampleUMinus)` has full row rank $4$, certified by an explicit
$5 \times 4$ rational right inverse. -/
theorem hasFullRowRank_fromCols_transpose_example :
    (Matrix.fromCols exampleXMinusᵀ exampleUMinusᵀ).HasFullRowRank := by
  rw [hasFullRowRank_iff_exists_isRightInverse]
  let Rtop : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of
      ![![1 / 3, -1 / 3, 5 / 3, -1],
        ![1 / 3, 2 / 3, -1 / 3, 0],
        ![-1 / 3, 1 / 3, -8 / 3, 2]]
  let Rbot : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 1, -1], ![0, 0, 0, 0]]
  refine ⟨Matrix.fromRows Rtop Rbot, ?_⟩
  rw [isRightInverse_iff, Matrix.fromCols_mul_fromRows]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rtop, Rbot, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    norm_num

/-- The $5 \times 4$ vertically stacked data matrix $\begin{bmatrix} X_- \\ U_- \end{bmatrix}$
formed from `(exampleXMinus, exampleUMinus)` does not have full row rank. -/
theorem not_hasFullRowRank_fromRows_example :
    ¬ (Matrix.fromRows exampleXMinus exampleUMinus).HasFullRowRank := by
  rw [hasFullRowRank_iff_rank_eq_card]
  have hle : (Matrix.fromRows exampleXMinus exampleUMinus).rank ≤ Fintype.card (Fin 4) :=
    Matrix.rank_le_card_width _
  have hcol : Fintype.card (Fin 4) = 4 := by decide
  have hrow : Fintype.card (Fin 3 ⊕ Fin 2) = 5 := by decide
  omega

/-- Because $\begin{bmatrix} X_- \\ U_- \end{bmatrix}$ fails to have full row rank, the
data-consistent set $\Sigma_{\mathcal{D}}$ is not a subsingleton, so $(A_{\mathrm{true}},
B_{\mathrm{true}})$ cannot be uniquely identified from the illustrative data. -/
theorem not_subsingleton_dataConsistentSet_example :
    ¬ (dataConsistentSet exampleUMinus exampleXMinus exampleXPlus).Subsingleton := by
  have hne : (dataConsistentSet exampleUMinus exampleXMinus exampleXPlus).Nonempty :=
    ⟨(exampleATrue, exampleBTrue), mem_dataConsistentSet_exampleTrue⟩
  rw [subsingleton_dataConsistentSet_iff (by decide) hne]
  exact not_hasFullRowRank_fromRows_example

/-- Explicit witness of non-identifiability: there exists a data-consistent pair $(A, B) \in
\Sigma_{\mathcal{D}}$ distinct from `(exampleATrue, exampleBTrue)`. -/
theorem exists_ne_mem_dataConsistentSet_example :
    ∃ AB ∈ dataConsistentSet exampleUMinus exampleXMinus exampleXPlus,
      AB ≠ (exampleATrue, exampleBTrue) := by
  let B' : Matrix (Fin 3) (Fin 2) ℝ :=
    exampleBTrue + Matrix.of ![![1, 1], ![0, 0], ![0, 0]]
  refine ⟨(exampleATrue, B'), ?_, ?_⟩
  · rw [mem_dataConsistentSet_iff]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [B', Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
  · intro h
    have h00 : B' 0 0 = exampleBTrue 0 0 := congrFun (congrFun (congrArg Prod.snd h) 0) 0
    simp [B'] at h00

/-! ### End-to-End Instantiation of Data-Driven Synchronization -/

/-- The collected data `(exampleUMinus, exampleXMinus, exampleXPlus)` are informative for
synchronizability with respect to the paw-graph Laplacian `exampleC` and synchronization
eigenvalue $\mu = 0$. -/
theorem isInformativeForSync_example :
    IsInformativeForSync exampleUMinus exampleXMinus exampleXPlus exampleC 0 := by
  rw [exampleUMinus_def, exampleXMinus_def, exampleXPlus_def,
    isInformativeForSync_trajectory_iff isInterconnectionTopology_exampleC
      range_exampleEig isTrajectoryOf_example,
    ← exampleUMinus_def, ← exampleXMinus_def, ← exampleXPlus_def]
  exact ⟨hasFullRowRank_exampleXMinus, exampleXR, isRightInverse_exampleXR,
    isSchurStable_exampleXPlus_mul_exampleXR, compat_exampleXR⟩

/-- The data-driven feedback gain `dataDrivenGain exampleUMinus exampleXR exampleEig` synchronizes
the true four-agent network `(exampleATrue, exampleBTrue, exampleC)`. -/
theorem isSynchronized_example_dataDrivenGain :
    IsSynchronized exampleATrue exampleBTrue exampleC
      (dataDrivenGain exampleUMinus exampleXR exampleEig) := by
  rw [exampleUMinus_def]
  exact isSynchronized_true_dataDrivenGain isInterconnectionTopology_exampleC range_exampleEig
    isTrajectoryOf_example
    (by rw [← exampleXMinus_def]; exact isRightInverse_exampleXR)
    (by rw [← exampleXPlus_def]; exact isSchurStable_exampleXPlus_mul_exampleXR)
    (by rw [← exampleUMinus_def]; exact compat_exampleXR)

/-- The data-driven synchronizing feedback gain `exampleK` synchronizes every agent model
$(A, B)$ consistent with the measured data `(exampleUMinus, exampleXMinus, exampleXPlus)` under
the interconnection topology `exampleC`. -/
theorem forall_mem_dataConsistentSet_isSynchronized_example :
    ∀ AB ∈ dataConsistentSet exampleUMinus exampleXMinus exampleXPlus,
      IsSynchronized AB.1 AB.2 exampleC exampleK := by
  intro AB hAB
  rw [← dataDrivenGain_example_eq]
  exact isSynchronized_dataDrivenGain isInterconnectionTopology_exampleC range_exampleEig
    isRightInverse_exampleXR isSchurStable_exampleXPlus_mul_exampleXR compat_exampleXR hAB

end Papers.arxiv_2512_06136
