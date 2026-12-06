module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Ding, Dongling Wang, "Random Greedy
   Fast Block Kaczmarz Method for Solving Large-Scale Nonlinear Systems", arXiv:2508.09596 (v1),
   https://arxiv.org/abs/2508.09596. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort

/-!
# Definitions for the Random Greedy Fast Block Kaczmarz (RGFBK) Method

This module formalizes the core carriers, constructions, and structural identities from
Sections 1 and 2 of Renjie Ding and Dongling Wang, *"Random Greedy Fast Block Kaczmarz Method for
Solving Large-Scale Nonlinear Systems"* (`arXiv:2508.09596v1`, `AML25.tex`).

## Main declarations

* `Papers.arxiv_2508_09596.subvector`, `Papers.arxiv_2508_09596.rowSubmatrix`:
  coordinate subvector $x_J \in \mathbb{R}^{|J|}$ and row submatrix
  $A_J \in \mathbb{R}^{|J| \times n}$ indexed by $J \subseteq [m]$.
* `Papers.arxiv_2508_09596.sigmaMax`, `Papers.arxiv_2508_09596.sigmaMin`,
  `Papers.arxiv_2508_09596.matrixCondNum`: largest singular value $\sigma_{\max}(A)$, smallest
  nonzero singular value $\sigma_{\min}(A)$, and spectral condition number
  $\kappa(A) = \sigma_{\max}(A) / \sigma_{\min}(A)$, together with upper and lower Euclidean stretch
  inequalities (`norm_toEuclideanLin_le_sigmaMax`,
  `sigmaMin_mul_norm_le_norm_toEuclideanLin_of_mem_orthKer`,
  `sigmaMin_mul_norm_le_norm_toEuclideanLin_of_rank_eq`).
* `Papers.arxiv_2508_09596.sampleSpace`, `Papers.arxiv_2508_09596.greedyBlock`,
  `Papers.arxiv_2508_09596.greedyRealizations`,
  `Papers.arxiv_2508_09596.stochasticGreedyCondNum`:
  uniform random sample space $\Omega^\alpha = \{J \subseteq [m] \mid |J| = \alpha\}$,
  deterministic greedy block selector $\mathcal{I}_k(J_k)$ picking the $\beta$ largest residual
  entries from $J_k$, realization family $\mathcal{I}^{\alpha, \beta}$, and the stochastic greedy
  condition number
  $\kappa_{\alpha, \beta}(A) = \max_{I \in \mathcal{I}^{\alpha, \beta}} \kappa(A_I)$.
* `Papers.arxiv_2508_09596.mul_norm_subvector_greedyBlock_sq_ge`,
  `Papers.arxiv_2508_09596.sum_sampleSpace_norm_subvector_sq`,
  `Papers.arxiv_2508_09596.expectation_norm_subvector_greedyBlock_sq_ge`:
  greedy block energy dominance
  $\|r_{\mathcal{I}_k(J_k)}\|_2^2 \ge \frac{\beta}{\alpha} \|r_{J_k}\|_2^2$,
  combinatorial double-counting identity over $\Omega^\alpha$, and expected squared residual bound
  $\frac{1}{\binom{m}{\alpha}} \sum_{J \in \Omega^\alpha} \|r_{\mathcal{I}_k(J)}\|_2^2 \ge
  \frac{\beta}{m} \|r\|_2^2$.
* `Papers.arxiv_2508_09596.jacobianMatrix`, `Papers.arxiv_2508_09596.blockJacobian`,
  `Papers.arxiv_2508_09596.weightedLinearResidual`, `Papers.arxiv_2508_09596.rgfbkStep`,
  `Papers.arxiv_2508_09596.rgfbkResidualStep`, `Papers.arxiv_2508_09596.sketchVector`:
  Jacobian matrix $F'(x)$, row-block Jacobian $F'_I(x)$, weighted linear residual objective,
  pseudoinverse-free RGFBK update step, minimum-norm characterization at $\gamma = 1$, and
  sketched Newton equivalence.

## Source correspondence

* `AML25.tex`, Section 1 (Lines 71–101):
  - Eq. (1) (Line 72) and Notation (Lines 96–101) -> `subvector`, `rowSubmatrix`,
    `sigmaMax`, `sigmaMin`, `matrixCondNum`
  - Eq. (5) (Line 99) -> `stochasticGreedyCondNum`
* `AML25.tex`, Section 2 (Lines 103–156):
  - Random greedy block rule (Lines 108–112) -> `sampleSpace`, `greedyBlock`, `greedyRealizations`
  - Eq. (6) (Line 118) -> `weightedLinearResidual`,
    `weightedLinearResidual_rgfbkStep_one`,
    `norm_rgfbkStep_one_sub_le_of_weightedLinearResidual_zero`
  - Eq. (7) (Line 125) and Algorithm 1 (Lines 130–147) ->
    `rgfbkStep`, `rgfbkResidualStep`
  - Sketching Newton interpretation (Lines 150–155) -> `sketchVector`,
    `rgfbkResidualStep_eq_sketched_step`

## Mathematical notes

In `AML25.tex` Line 125 (Eq. (7)), Line 142 (Algorithm 1), and Line 190
(statement of Lemma 2.1), the denominator of the update step is printed as
$\|F'_{\mathcal{I}_k}(x_k)^T \omega_k\|$ without an exponent $2$, whereas in the proof of
Lemma 2.1 (Lines 203–212) and in minimizing Eq. (6) (Line 118) the
squared norm $\|F'_{\mathcal{I}_k}(x_k)^T \omega_k\|_2^2$ is used. `rgfbkStep` uses the squared
Euclidean norm $\|F'_I(x)^T \omega\|_2^2$; see `README.md#formalization-notes`.
-/

public section

open scoped InnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2508_09596

/-! ### 1. Subvectors and Row Submatrices -/

section SubvectorAndSubmatrix

variable {m n : ℕ}

/-- The subvector $x_J \in \mathbb{R}^{|J|}$ (`EuclideanSpace ℝ J`) of $x \in \mathbb{R}^m$
restricted to an index subset $J \subseteq [m]$. -/
@[nolint defsWithUnderscore]
def subvector (x : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 (fun i : J ↦ x i.1)

/-- Definitional expansion of `subvector`. -/
theorem subvector_def (x : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) :
    subvector x J = WithLp.toLp 2 (fun i : J ↦ x i.1) := by rfl

@[simp]
theorem subvector_apply (x : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) (i : J) :
    subvector x J i = x i.1 := by rfl

@[simp]
theorem subvector_zero (J : Finset (Fin m)) :
    subvector (0 : EuclideanSpace ℝ (Fin m)) J = 0 := by
  ext i; rfl

@[simp]
theorem subvector_add (x y : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) :
    subvector (x + y) J = subvector x J + subvector y J := by
  ext i; rfl

@[simp]
theorem subvector_sub (x y : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) :
    subvector (x - y) J = subvector x J - subvector y J := by
  ext i; rfl

@[simp]
theorem subvector_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) :
    subvector (c • x) J = c • subvector x J := by
  ext i; rfl

/-- The squared Euclidean norm of a subvector $x_J$ equals the sum of squared coordinates over
$i \in J$. -/
theorem norm_subvector_sq_eq (x : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) :
    ‖subvector x J‖ ^ 2 = ∑ i ∈ J, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [subvector_apply, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_attach J (fun i ↦ (x i) ^ 2)

/-- The norm of a subvector never exceeds the norm of the full vector. -/
theorem norm_subvector_sq_le (x : EuclideanSpace ℝ (Fin m)) (J : Finset (Fin m)) :
    ‖subvector x J‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_subvector_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (x i)

/-- The row submatrix $A_J \in \mathbb{R}^{|J| \times n}$ of $A \in \mathbb{R}^{m \times n}$
indexed by rows in $J \subseteq [m]$. -/
@[nolint defsWithUnderscore]
def rowSubmatrix (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) : Matrix J (Fin n) ℝ :=
  A.submatrix Subtype.val id

/-- Definitional expansion of `rowSubmatrix`. -/
theorem rowSubmatrix_def (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    rowSubmatrix A J = A.submatrix Subtype.val id := by rfl

@[simp]
theorem rowSubmatrix_apply (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    (i : J) (j : Fin n) : rowSubmatrix A J i j = A i.1 j := by rfl

/-- Applying the Euclidean linear map of a row submatrix $A_J$ to $v \in \mathbb{R}^n$ coincides
with taking the $J$-subvector of $A v$. -/
@[simp]
theorem rowSubmatrix_toEuclideanLin_apply (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    (rowSubmatrix A J).toEuclideanLin v = subvector (A.toEuclideanLin v) J := by
  ext i
  rfl

end SubvectorAndSubmatrix

/-! ### 2. Singular Values, Condition Number, and Stretch Inequalities -/

section SingularValuesAndConditionNumber

variable {I : Type*} [Fintype I] {n : ℕ}

/-- The maximum singular value $\sigma_{\max}(A)$ of a real matrix $A$, defined as its Euclidean
spectral norm `Matrix.spectralNorm A` (which equals `A.singularValue 0`). -/
@[nolint defsWithUnderscore]
noncomputable def sigmaMax (A : Matrix I (Fin n) ℝ) : ℝ :=
  Matrix.spectralNorm A

/-- Definitional expansion of `sigmaMax`. -/
theorem sigmaMax_def (A : Matrix I (Fin n) ℝ) :
    sigmaMax A = Matrix.spectralNorm A := by rfl

/-- $\sigma_{\max}(A)$ coincides with the top singular value `A.singularValue 0`. -/
theorem sigmaMax_eq_singularValue_zero (A : Matrix I (Fin n) ℝ) :
    sigmaMax A = A.singularValue 0 :=
  (Matrix.singularValue_zero_eq_spectralNorm A).symm

theorem sigmaMax_nonneg (A : Matrix I (Fin n) ℝ) : 0 ≤ sigmaMax A :=
  Matrix.spectralNorm_nonneg A

@[simp]
theorem sigmaMax_zero : sigmaMax (0 : Matrix I (Fin n) ℝ) = 0 :=
  Matrix.spectralNorm_zero

theorem sigmaMax_pos_iff (A : Matrix I (Fin n) ℝ) : 0 < sigmaMax A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (sigmaMax_nonneg A), ne_comm, Ne, sigmaMax_def,
    Matrix.spectralNorm_eq_zero_iff]

/-- Upper operator-norm bound $\|A x\|_2 \le \sigma_{\max}(A) \|x\|_2$. -/
theorem norm_toEuclideanLin_le_sigmaMax (A : Matrix I (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ≤ sigmaMax A * ‖x‖ :=
  Matrix.norm_toEuclideanLin_le_spectralNorm A x

variable [DecidableEq I] in
/-- Upper operator-norm bound for the transposed matrix:
$\|A^T \omega\|_2 \le \sigma_{\max}(A) \|\omega\|_2$. -/
theorem norm_transpose_toEuclideanLin_le_sigmaMax (A : Matrix I (Fin n) ℝ)
    (ω : EuclideanSpace ℝ I) :
    ‖Aᵀ.toEuclideanLin ω‖ ≤ sigmaMax A * ‖ω‖ := by
  have h := Matrix.norm_toEuclideanLin_le_spectralNorm Aᵀ ω
  rwa [Matrix.spectralNorm_transpose] at h

variable [DecidableEq I] in
/-- Squared upper operator-norm bound for the transposed matrix:
$\|A^T \omega\|_2^2 \le \sigma_{\max}(A)^2 \|\omega\|_2^2$. -/
theorem norm_transpose_toEuclideanLin_sq_le_sigmaMax_sq (A : Matrix I (Fin n) ℝ)
    (ω : EuclideanSpace ℝ I) :
    ‖Aᵀ.toEuclideanLin ω‖ ^ 2 ≤ sigmaMax A ^ 2 * ‖ω‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_transpose_toEuclideanLin_le_sigmaMax A ω) 2

/-- The smallest nonzero singular value $\sigma_{\min}(A) = \sigma_{\mathrm{rank}(A) - 1}(A)$ of
$A$ (`AML25.tex` Line 96). -/
@[nolint defsWithUnderscore]
noncomputable def sigmaMin (A : Matrix I (Fin n) ℝ) : ℝ :=
  A.singularValue (A.rank - 1)

/-- Definitional expansion of `sigmaMin`. -/
theorem sigmaMin_def (A : Matrix I (Fin n) ℝ) :
    sigmaMin A = A.singularValue (A.rank - 1) := by rfl

theorem sigmaMin_nonneg (A : Matrix I (Fin n) ℝ) : 0 ≤ sigmaMin A :=
  Matrix.singularValue_nonneg A _

/-- When $A$ has positive rank ($\mathrm{rank}(A) \ge 1$), $\sigma_{\min}(A) > 0$. -/
theorem sigmaMin_pos_of_rank_pos {A : Matrix I (Fin n) ℝ} (hA : 0 < A.rank) :
    0 < sigmaMin A := by
  rw [sigmaMin_def]
  exact Matrix.singularValue_pos_of_lt_rank (Nat.sub_lt hA Nat.one_pos)

/-- $\sigma_{\min}(A) \le \sigma_{\max}(A)$ for every matrix $A$. -/
theorem sigmaMin_le_sigmaMax (A : Matrix I (Fin n) ℝ) :
    sigmaMin A ≤ sigmaMax A := by
  rw [sigmaMin_def, sigmaMax_eq_singularValue_zero]
  exact Matrix.singularValue_antitone A (Nat.zero_le _)

/-- On the orthogonal complement of $\ker(A)$ (equivalently $\mathrm{range}(A^T)$), $A$ stretches
every vector by at least its smallest nonzero singular value $\sigma_{\min}(A)$:
$\sigma_{\min}(A) \|x\|_2 \le \|A x\|_2$. -/
theorem sigmaMin_mul_norm_le_norm_toEuclideanLin_of_mem_orthKer
    (A : Matrix I (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    sigmaMin A * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  rw [sigmaMin_def, Matrix.singularValue_def]
  refine A.toEuclideanLin.singularValues_mul_norm_le_norm_apply
    (A.toEuclideanLin.rightSingularBasis.mem_spanIndices_iff.mpr fun i hi ↦ ?_)
  have hrank : A.rank ≤ (i : ℕ) := by
    simp only [Set.mem_ofPred_eq, not_le] at hi
    omega
  have hzero : A.toEuclideanLin.singularValues i = 0 :=
    (Matrix.singularValue_eq_zero_iff A i).mpr hrank
  have hker : A.toEuclideanLin.rightSingularBasis i ∈ LinearMap.ker A.toEuclideanLin :=
    LinearMap.mem_ker.mpr (A.toEuclideanLin.apply_rightSingularBasis_eq_zero_iff.mpr hzero)
  rw [OrthonormalBasis.repr_apply_apply]
  exact Submodule.inner_right_of_mem_orthogonal hker hx

/-- When $A$ has full column rank $\mathrm{rank}(A) = n$ (with $n \ge 1$), $A$ stretches every
vector $x \in \mathbb{R}^n$ by at least $\sigma_{\min}(A)$:
$\sigma_{\min}(A) \|x\|_2 \le \|A x\|_2$. -/
theorem sigmaMin_mul_norm_le_norm_toEuclideanLin_of_rank_eq
    {A : Matrix I (Fin n) ℝ} (hn : 1 ≤ n) (hrank : A.rank = n)
    (x : EuclideanSpace ℝ (Fin n)) :
    sigmaMin A * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  rw [sigmaMin_def, hrank]
  exact Matrix.singularValue_min_mul_norm_le_norm_apply hn A x

/-- Squared lower stretch bound on $(\ker A)^\perp$:
$\sigma_{\min}(A)^2 \|x\|_2^2 \le \|A x\|_2^2$. -/
theorem sigmaMin_sq_mul_norm_sq_le_of_mem_orthKer
    (A : Matrix I (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    sigmaMin A ^ 2 * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (sigmaMin_nonneg A) (norm_nonneg x))
    (sigmaMin_mul_norm_le_norm_toEuclideanLin_of_mem_orthKer A hx) 2

/-- Squared lower stretch bound when $\mathrm{rank}(A) = n$:
$\sigma_{\min}(A)^2 \|x\|_2^2 \le \|A x\|_2^2$. -/
theorem sigmaMin_sq_mul_norm_sq_le_of_rank_eq
    {A : Matrix I (Fin n) ℝ} (hn : 1 ≤ n) (hrank : A.rank = n)
    (x : EuclideanSpace ℝ (Fin n)) :
    sigmaMin A ^ 2 * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (sigmaMin_nonneg A) (norm_nonneg x))
    (sigmaMin_mul_norm_le_norm_toEuclideanLin_of_rank_eq hn hrank x) 2

/-- The condition number $\kappa(A) = \sigma_{\max}(A) / \sigma_{\min}(A)$ of a real matrix $A$
(`AML25.tex` Line 99). -/
@[nolint defsWithUnderscore]
noncomputable def matrixCondNum (A : Matrix I (Fin n) ℝ) : ℝ :=
  sigmaMax A / sigmaMin A

/-- Definitional expansion of `matrixCondNum`. -/
theorem matrixCondNum_def (A : Matrix I (Fin n) ℝ) :
    matrixCondNum A = sigmaMax A / sigmaMin A := by rfl

theorem matrixCondNum_nonneg (A : Matrix I (Fin n) ℝ) : 0 ≤ matrixCondNum A :=
  div_nonneg (sigmaMax_nonneg A) (sigmaMin_nonneg A)

/-- For any matrix of positive rank, $1 \le \kappa(A)$. -/
theorem one_le_matrixCondNum {A : Matrix I (Fin n) ℝ} (hA : 0 < A.rank) :
    1 ≤ matrixCondNum A :=
  (one_le_div (sigmaMin_pos_of_rank_pos hA)).mpr (sigmaMin_le_sigmaMax A)

end SingularValuesAndConditionNumber

/-! ### 3. Random Greedy Block Selection and Stochastic Greedy Condition Number -/

section RandomGreedySelection

variable {m n : ℕ}

/-- The sample space $\Omega^\alpha = \{J \subseteq [m] \mid |J| = \alpha\}$ of uniform random
subsets of $[m]$ of cardinality $\alpha$ (`AML25.tex` Line 108). -/
@[nolint defsWithUnderscore]
def sampleSpace (m α : ℕ) : Finset (Finset (Fin m)) :=
  Finset.powersetCard α (Finset.univ : Finset (Fin m))

/-- Definitional expansion of `sampleSpace`. -/
theorem sampleSpace_def (m α : ℕ) :
    sampleSpace m α = Finset.powersetCard α (Finset.univ : Finset (Fin m)) := by rfl

@[simp]
theorem mem_sampleSpace_iff {α : ℕ} {J : Finset (Fin m)} :
    J ∈ sampleSpace m α ↔ J.card = α := by
  simp [sampleSpace_def]

@[simp]
theorem card_sampleSpace (m α : ℕ) :
    (sampleSpace m α).card = Nat.choose m α := by
  simp [sampleSpace_def]

theorem sampleSpace_nonempty {α : ℕ} (hα : α ≤ m) :
    (sampleSpace m α).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, Ne, ← Finset.card_eq_zero, card_sampleSpace]
  exact (Nat.choose_pos hα).ne'

/-- Deterministic total order on `Fin m` sorting indices in descending order of residual magnitude
$|r_i|$, breaking ties by the canonical order on `Fin m`. -/
@[nolint defsWithUnderscore]
def residualDescLE (r : EuclideanSpace ℝ (Fin m)) (i j : Fin m) : Prop :=
  |r j| < |r i| ∨ (|r j| = |r i| ∧ i ≤ j)

/-- Definitional expansion of `residualDescLE`. -/
theorem residualDescLE_def (r : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    residualDescLE r i j ↔ |r j| < |r i| ∨ (|r j| = |r i| ∧ i ≤ j) := by rfl

/-- Decidable relation instance for `residualDescLE`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instDecidableRelResidualDescLE (r : EuclideanSpace ℝ (Fin m)) :
    DecidableRel (residualDescLE r) := by
  classical
  exact fun i j ↦ inferInstanceAs (Decidable (|r j| < |r i| ∨ (|r j| = |r i| ∧ i ≤ j)))

scoped instance instIsTransResidualDescLE (r : EuclideanSpace ℝ (Fin m)) :
    IsTrans (Fin m) (residualDescLE r) where
  trans a b c hab hbc := by
    rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hbc with hbc | ⟨hbc1, hbc2⟩
    · exact Or.inl (lt_trans hbc hab)
    · exact Or.inl (hbc1.trans_lt hab)
    · exact Or.inl (hab1 ▸ hbc)
    · exact Or.inr ⟨hbc1.trans hab1, le_trans hab2 hbc2⟩

scoped instance instAntisymmResidualDescLE (r : EuclideanSpace ℝ (Fin m)) :
    Std.Antisymm (residualDescLE r) where
  antisymm a b hab hba := by
    rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hba with hba | ⟨hba1, hba2⟩
    · exact False.elim (lt_asymm hab hba)
    · exact False.elim (ne_of_lt hab hba1.symm)
    · exact False.elim (ne_of_lt hba hab1.symm)
    · exact le_antisymm hab2 hba2

scoped instance instTotalResidualDescLE (r : EuclideanSpace ℝ (Fin m)) :
    Std.Total (residualDescLE r) where
  total a b := by
    rcases lt_trichotomy |r b| |r a| with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)

theorem abs_le_of_residualDescLE {r : EuclideanSpace ℝ (Fin m)} {i j : Fin m}
    (h : residualDescLE r i j) : |r j| ≤ |r i| := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- The deterministic greedy block $\mathcal{I}_k(J_k) \subseteq J_k$ selecting the $\beta$
indices of $J_k$ with the largest residual magnitudes $|r_i|$ (`AML25.tex` Line 108). -/
@[nolint defsWithUnderscore]
noncomputable def greedyBlock (r : EuclideanSpace ℝ (Fin m)) (β : ℕ) (J : Finset (Fin m)) :
    Finset (Fin m) :=
  ((J.sort (residualDescLE r)).take β).toFinset

/-- Definitional expansion of `greedyBlock`. -/
theorem greedyBlock_def (r : EuclideanSpace ℝ (Fin m)) (β : ℕ) (J : Finset (Fin m)) :
    greedyBlock r β J = ((J.sort (residualDescLE r)).take β).toFinset := by rfl

/-- The greedy block $\mathcal{I}_k(J)$ is a subset of $J$. -/
theorem greedyBlock_subset (r : EuclideanSpace ℝ (Fin m)) (β : ℕ) (J : Finset (Fin m)) :
    greedyBlock r β J ⊆ J := by
  intro i hi
  rw [greedyBlock_def, List.mem_toFinset] at hi
  exact (Finset.mem_sort (residualDescLE r)).mp (List.mem_of_mem_take hi)

/-- When $\beta \le |J|$, the greedy block $\mathcal{I}_k(J)$ has exact cardinality $\beta$. -/
theorem card_greedyBlock (r : EuclideanSpace ℝ (Fin m)) {β : ℕ} {J : Finset (Fin m)}
    (hβ : β ≤ J.card) : (greedyBlock r β J).card = β := by
  rw [greedyBlock_def, List.toFinset_card_of_nodup ((J.sort_nodup (residualDescLE r)).take),
    List.length_take, Finset.length_sort, Nat.min_eq_left hβ]

/-- Every index $i \in \mathcal{I}_k(J)$ selected by the greedy rule has residual magnitude at
least that of every unselected index $j \in J \setminus \mathcal{I}_k(J)$: $|r_j| \le |r_i|$. -/
theorem abs_le_of_mem_greedyBlock (r : EuclideanSpace ℝ (Fin m)) (β : ℕ) (J : Finset (Fin m))
    {i j : Fin m} (hi : i ∈ greedyBlock r β J) (hj : j ∈ J \ greedyBlock r β J) :
    |r j| ≤ |r i| := by
  rw [Finset.mem_sdiff] at hj
  have hdecomp : J.sort (residualDescLE r) =
      (J.sort (residualDescLE r)).take β ++ (J.sort (residualDescLE r)).drop β :=
    (List.take_append_drop β _).symm
  have hsorted : (J.sort (residualDescLE r)).Pairwise (residualDescLE r) :=
    J.pairwise_sort (residualDescLE r)
  rw [hdecomp, List.pairwise_append] at hsorted
  have hi_take : i ∈ (J.sort (residualDescLE r)).take β := by
    rwa [greedyBlock_def, List.mem_toFinset] at hi
  have hj_sort : j ∈ J.sort (residualDescLE r) := (Finset.mem_sort (residualDescLE r)).mpr hj.1
  rw [hdecomp, List.mem_append] at hj_sort
  rcases hj_sort with hj_take | hj_drop
  · exact False.elim (hj.2 (by rwa [greedyBlock_def, List.mem_toFinset]))
  · exact abs_le_of_residualDescLE (hsorted.2.2 i hi_take j hj_drop)

/-- **Greedy block energy dominance**: because $\mathcal{I}_k(J)$ selects the $\beta$ largest
residual components out of $J$, for any $J$ with $|J| = \alpha$ and $\beta \le \alpha$,
$\alpha \|r_{\mathcal{I}_k(J)}\|_2^2 \ge \beta \|r_J\|_2^2$. -/
theorem mul_norm_subvector_greedyBlock_sq_ge (r : EuclideanSpace ℝ (Fin m))
    {α β : ℕ} {J : Finset (Fin m)} (hJ : J.card = α) (hβ : β ≤ α) :
    (β : ℝ) * ‖subvector r J‖ ^ 2 ≤ (α : ℝ) * ‖subvector r (greedyBlock r β J)‖ ^ 2 := by
  set I := greedyBlock r β J
  have hIJ : I ⊆ J := greedyBlock_subset r β J
  have hIcard : I.card = β := card_greedyBlock r (hJ ▸ hβ)
  have hJIcard : (J \ I).card = α - β := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIJ, hIcard, hJ]
  have hsplit : ∑ j ∈ J, (r j) ^ 2 = ∑ i ∈ I, (r i) ^ 2 + ∑ j ∈ J \ I, (r j) ^ 2 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hIJ]
  have hcross : (I.card : ℝ) * ∑ j ∈ J \ I, (r j) ^ 2 ≤
      ((J \ I).card : ℝ) * ∑ i ∈ I, (r i) ^ 2 := by
    calc
      (I.card : ℝ) * ∑ j ∈ J \ I, (r j) ^ 2
        = ∑ i ∈ I, ∑ j ∈ J \ I, (r j) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I, ∑ j ∈ J \ I, (r i) ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
        rw [← sq_abs (r j), ← sq_abs (r i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_of_mem_greedyBlock r β J hi hj) 2
      _ = ((J \ I).card : ℝ) * ∑ i ∈ I, (r i) ^ 2 := by
        rw [Finset.sum_comm]
        simp [Finset.sum_const, nsmul_eq_mul]
  rw [norm_subvector_sq_eq, norm_subvector_sq_eq, hsplit, ← hIcard]
  have hαeq : (α : ℝ) = (I.card : ℝ) + ((J \ I).card : ℝ) := by
    rw [hIcard, hJIcard, ← Nat.cast_add, Nat.add_sub_of_le hβ]
  rw [hαeq]
  linarith

private lemma card_filter_mem_sampleSpace (i : Fin m) {α : ℕ} (hα : 1 ≤ α) :
    (Finset.filter (fun J : Finset (Fin m) ↦ i ∈ J) (sampleSpace m α)).card =
      Nat.choose (m - 1) (α - 1) := by
  have hbij : (Finset.filter (fun J : Finset (Fin m) ↦ i ∈ J) (sampleSpace m α)).card =
      (Finset.powersetCard (α - 1) (Finset.univ.erase i)).card := by
    refine Finset.card_bij (fun J _ ↦ J.erase i) (fun J hJ ↦ ?_) (fun J₁ hJ₁ J₂ hJ₂ hEq ↦ ?_)
      (fun K hK ↦ ?_)
    · rw [Finset.mem_filter, mem_sampleSpace_iff] at hJ
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase i (Finset.subset_univ J), by
        rw [Finset.card_erase_of_mem hJ.2, hJ.1]⟩
    · rw [Finset.mem_filter] at hJ₁ hJ₂
      rw [← Finset.insert_erase hJ₁.2, ← Finset.insert_erase hJ₂.2, hEq]
    · rw [Finset.mem_powersetCard, Finset.subset_erase] at hK
      refine ⟨insert i K, ?_, Finset.erase_insert hK.1.2⟩
      rw [Finset.mem_filter, mem_sampleSpace_iff]
      refine ⟨?_, Finset.mem_insert_self i K⟩
      rw [Finset.card_insert_of_notMem hK.1.2, hK.2, Nat.sub_add_cancel hα]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

private lemma mul_choose_pred_eq (m : ℕ) {α : ℕ} (hα : 1 ≤ α) :
    m * Nat.choose (m - 1) (α - 1) = α * Nat.choose m α := by
  rcases m with _ | m
  · rw [Nat.zero_mul, Nat.choose_eq_zero_of_lt (by omega), Nat.mul_zero]
  · rcases α with _ | α
    · omega
    · simp only [Nat.add_sub_cancel]
      have h := Nat.add_one_mul_choose_eq m α
      linarith

/-- **Combinatorial double-counting identity over $\Omega^\alpha$**: summing $\|r_J\|_2^2$ over all
$\binom{m}{\alpha}$ subsets $J \in \Omega^\alpha$ gives
$m \sum_{J \in \Omega^\alpha} \|r_J\|_2^2 = \alpha \binom{m}{\alpha} \|r\|_2^2$. -/
theorem sum_sampleSpace_norm_subvector_sq (r : EuclideanSpace ℝ (Fin m)) (α : ℕ) :
    (m : ℝ) * ∑ J ∈ sampleSpace m α, ‖subvector r J‖ ^ 2 =
      (α : ℝ) * (Nat.choose m α : ℝ) * ‖r‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · simp [sampleSpace_def, norm_subvector_sq_eq]
  · have hsum : ∑ J ∈ sampleSpace m α, ‖subvector r J‖ ^ 2 =
        (Nat.choose (m - 1) (α - 1) : ℝ) * ‖r‖ ^ 2 := by
      calc
        ∑ J ∈ sampleSpace m α, ‖subvector r J‖ ^ 2
          = ∑ J ∈ sampleSpace m α, ∑ i : Fin m, if i ∈ J then (r i) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [norm_subvector_sq_eq, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext i; simp
        _ = ∑ i : Fin m, ∑ J ∈ sampleSpace m α, if i ∈ J then (r i) ^ 2 else 0 :=
            Finset.sum_comm
        _ = ∑ i : Fin m,
              ((Finset.filter (fun J : Finset (Fin m) ↦ i ∈ J) (sampleSpace m α)).card : ℝ) *
                (r i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i : Fin m, (Nat.choose (m - 1) (α - 1) : ℝ) * (r i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [card_filter_mem_sampleSpace i hα]
        _ = (Nat.choose (m - 1) (α - 1) : ℝ) * ‖r‖ ^ 2 := by
            rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
            simp only [Real.norm_eq_abs, sq_abs]
    rw [hsum, ← mul_assoc]
    have hchoose : (m : ℝ) * (Nat.choose (m - 1) (α - 1) : ℝ) =
        (α : ℝ) * (Nat.choose m α : ℝ) := by
      exact_mod_cast mul_choose_pred_eq m hα
    rw [hchoose]

/-- **Random-greedy expected squared residual lower bound**: for $1 \le \beta \le \alpha \le m$,
averaging $\|r_{\mathcal{I}_k(J)}\|_2^2$ uniformly over $J \in \Omega^\alpha$ satisfies
$\frac{1}{\binom{m}{\alpha}} \sum_{J \in \Omega^\alpha} \|r_{\mathcal{I}_k(J)}\|_2^2 \ge
\frac{\beta}{m} \|r\|_2^2$. -/
theorem expectation_norm_subvector_greedyBlock_sq_ge (r : EuclideanSpace ℝ (Fin m))
    {α β : ℕ} (hβpos : 1 ≤ β) (hβα : β ≤ α) (hαm : α ≤ m) :
    (β : ℝ) / (m : ℝ) * ‖r‖ ^ 2 ≤
      (1 / (Nat.choose m α : ℝ)) *
        ∑ J ∈ sampleSpace m α, ‖subvector r (greedyBlock r β J)‖ ^ 2 := by
  have hαpos : 0 < (α : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hβpos hβα))
  have hmpos : 0 < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hβpos (le_trans hβα hαm)))
  have hchoose_pos : 0 < (Nat.choose m α : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hαm)
  have hsum_le : (β : ℝ) * ∑ J ∈ sampleSpace m α, ‖subvector r J‖ ^ 2 ≤
      (α : ℝ) * ∑ J ∈ sampleSpace m α, ‖subvector r (greedyBlock r β J)‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun J hJ ↦
      mul_norm_subvector_greedyBlock_sq_ge r (mem_sampleSpace_iff.mp hJ) hβα
  have hcomb := sum_sampleSpace_norm_subvector_sq r α
  rw [div_mul_eq_mul_div, one_div_mul_eq_div, div_le_div_iff₀ hmpos hchoose_pos]
  nlinarith

/-- The family $\mathcal{I}^{\alpha, \beta} = \{\mathcal{I}_k(J_k) \mid J_k \in \Omega^\alpha\}$
of all realizations of the random greedy index block (`AML25.tex` Line 110). -/
@[nolint defsWithUnderscore]
noncomputable def greedyRealizations (r : EuclideanSpace ℝ (Fin m)) (α β : ℕ) :
    Finset (Finset (Fin m)) :=
  (sampleSpace m α).image (greedyBlock r β)

/-- Definitional expansion of `greedyRealizations`. -/
theorem greedyRealizations_def (r : EuclideanSpace ℝ (Fin m)) (α β : ℕ) :
    greedyRealizations r α β = (sampleSpace m α).image (greedyBlock r β) := by rfl

theorem greedyBlock_mem_greedyRealizations (r : EuclideanSpace ℝ (Fin m)) {α β : ℕ}
    {J : Finset (Fin m)} (hJ : J ∈ sampleSpace m α) :
    greedyBlock r β J ∈ greedyRealizations r α β :=
  Finset.mem_image_of_mem (greedyBlock r β) hJ

theorem greedyRealizations_nonempty (r : EuclideanSpace ℝ (Fin m)) {α β : ℕ} (hα : α ≤ m) :
    (greedyRealizations r α β).Nonempty :=
  (sampleSpace_nonempty hα).image (greedyBlock r β)

/-- The **stochastic greedy condition number**
$\kappa_{\alpha, \beta}(A) := \max_{I \in \mathcal{I}^{\alpha, \beta}} \kappa(A_I)$
(`AML25.tex` Line 99, Eq. (5)). -/
@[nolint defsWithUnderscore]
noncomputable def stochasticGreedyCondNum (A : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (α β : ℕ) : ℝ :=
  if h : (greedyRealizations r α β).Nonempty then
    (greedyRealizations r α β).sup' h (fun I ↦ matrixCondNum (rowSubmatrix A I))
  else 0

/-- Definitional expansion of `stochasticGreedyCondNum` when $\alpha \le m$. -/
theorem stochasticGreedyCondNum_eq_sup' (A : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {α β : ℕ} (hα : α ≤ m) :
    stochasticGreedyCondNum A r α β =
      (greedyRealizations r α β).sup' (greedyRealizations_nonempty r hα)
        (fun I ↦ matrixCondNum (rowSubmatrix A I)) := by
  simp [stochasticGreedyCondNum, greedyRealizations_nonempty r hα]

/-- Every realized block $I \in \mathcal{I}^{\alpha, \beta}$ has condition number bounded above by
$\kappa_{\alpha, \beta}(A)$. -/
theorem matrixCondNum_le_stochasticGreedyCondNum (A : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {α β : ℕ} {I : Finset (Fin m)}
    (hI : I ∈ greedyRealizations r α β) :
    matrixCondNum (rowSubmatrix A I) ≤ stochasticGreedyCondNum A r α β := by
  have hne : (greedyRealizations r α β).Nonempty := ⟨I, hI⟩
  simp only [stochasticGreedyCondNum, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun K ↦ matrixCondNum (rowSubmatrix A K)) hI

theorem stochasticGreedyCondNum_nonneg (A : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (α β : ℕ) :
    0 ≤ stochasticGreedyCondNum A r α β := by
  by_cases h : (greedyRealizations r α β).Nonempty
  · obtain ⟨I, hI⟩ := h
    exact le_trans (matrixCondNum_nonneg _) (matrixCondNum_le_stochasticGreedyCondNum A r hI)
  · simp [stochasticGreedyCondNum, h]

end RandomGreedySelection

/-! ### 4. Jacobian Matrix, Weighted Linear Residual, and RGFBK Update Step -/

section RGFBKStep

variable {m n : ℕ}

/-- The Jacobian matrix $F'(x) \in \mathbb{R}^{m \times n}$ of a mapping
$F : \mathbb{R}^n \to \mathbb{R}^m$ at $x \in \mathbb{R}^n$, defined as the matrix representation
of the Fréchet derivative `fderiv ℝ F x`. -/
@[nolint defsWithUnderscore]
noncomputable def jacobianMatrix
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap

/-- Definitional expansion of `jacobianMatrix`. -/
theorem jacobianMatrix_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix F x = Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap := by rfl

@[simp]
theorem jacobianMatrix_toEuclideanLin
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix F x).toEuclideanLin = (fderiv ℝ F x).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

/-- The $i$-th row vector $F'_i(x)^T = \nabla F_i(x) \in \mathbb{R}^n$ of the Jacobian matrix
$F'(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def jacobianRow
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ jacobianMatrix F x i j)

/-- Definitional expansion of `jacobianRow`. -/
theorem jacobianRow_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    jacobianRow F x i = WithLp.toLp 2 (fun j : Fin n ↦ jacobianMatrix F x i j) := by rfl

/-- The inner product of the $i$-th Jacobian row $\nabla F_i(x)$ with $v \in \mathbb{R}^n$ equals
the $i$-th component of $F'(x) v$. -/
theorem inner_jacobianRow_eq_fderiv_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ⟪jacobianRow F x i, v⟫_ℝ = fderiv ℝ F x v i := by
  have h : (jacobianMatrix F x).toEuclideanLin v i = fderiv ℝ F x v i := by
    rw [jacobianMatrix_toEuclideanLin]; rfl
  rw [← h, PiLp.inner_apply]
  change ∑ j : Fin n, v j * jacobianMatrix F x i j = ∑ j : Fin n, jacobianMatrix F x i j * v j
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The row-block Jacobian submatrix $F'_I(x) \in \mathbb{R}^{|I| \times n}$ indexed by
$I \subseteq [m]$. -/
@[nolint defsWithUnderscore]
noncomputable def blockJacobian
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) : Matrix I (Fin n) ℝ :=
  rowSubmatrix (jacobianMatrix F x) I

/-- Definitional expansion of `blockJacobian`. -/
theorem blockJacobian_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    blockJacobian F x I = rowSubmatrix (jacobianMatrix F x) I := by rfl

@[simp]
theorem blockJacobian_toEuclideanLin_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    (blockJacobian F x I).toEuclideanLin v = subvector (fderiv ℝ F x v) I := by
  rw [blockJacobian_def, rowSubmatrix_toEuclideanLin_apply, jacobianMatrix_toEuclideanLin]
  rfl

/-- Adjoint relation for the transposed block Jacobian:
$\langle F'_I(x)^T \omega, v \rangle = \langle \omega, F'_I(x) v \rangle$. -/
theorem inner_blockJacobian_transpose_left
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) (ω : EuclideanSpace ℝ I) :
    ⟪(blockJacobian F x I)ᵀ.toEuclideanLin ω, v⟫_ℝ =
      ⟪ω, (blockJacobian F x I).toEuclideanLin v⟫_ℝ := by
  have hconj : (blockJacobian F x I)ᵀ = (blockJacobian F x I)ᴴ := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- The weighted linear residual objective function
$\|\omega^T (F_I(x_k) + F'_I(x_k)(y - x_k))\|_2^2 =
\langle \omega, F_I(x_k) + F'_I(x_k)(y - x_k) \rangle^2$ (`AML25.tex` Line 118,
Eq. (6)). -/
@[nolint defsWithUnderscore]
noncomputable def weightedLinearResidual
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m))
    (ω : EuclideanSpace ℝ I) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪ω, subvector (F x) I + (blockJacobian F x I).toEuclideanLin (y - x)⟫_ℝ ^ 2

/-- Definitional expansion of `weightedLinearResidual`. -/
theorem weightedLinearResidual_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m))
    (ω : EuclideanSpace ℝ I) (y : EuclideanSpace ℝ (Fin n)) :
    weightedLinearResidual F x I ω y =
      ⟪ω, subvector (F x) I + (blockJacobian F x I).toEuclideanLin (y - x)⟫_ℝ ^ 2 := by rfl

theorem weightedLinearResidual_nonneg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m))
    (ω : EuclideanSpace ℝ I) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedLinearResidual F x I ω y :=
  sq_nonneg _

/-- The **Random Greedy Fast Block Kaczmarz (RGFBK)** update step with general weight vector
$\omega_k \in \mathbb{R}^{|I|}$ and relaxation parameter $\gamma$:
$x_{k+1} = x_k - \gamma \frac{\omega_k^T F_I(x_k)}{\|F'_I(x_k)^T \omega_k\|_2^2}
F'_I(x_k)^T \omega_k$ (`AML25.tex` Line 125 / Line 203). -/
@[nolint defsWithUnderscore]
noncomputable def rgfbkStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m))
    (ω : EuclideanSpace ℝ I) : EuclideanSpace ℝ (Fin n) :=
  x - (γ * ⟪ω, subvector (F x) I⟫_ℝ / ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ ^ 2) •
    (blockJacobian F x I)ᵀ.toEuclideanLin ω

/-- Definitional expansion of `rgfbkStep`. -/
theorem rgfbkStep_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m))
    (ω : EuclideanSpace ℝ I) :
    rgfbkStep F γ x I ω =
      x - (γ * ⟪ω, subvector (F x) I⟫_ℝ / ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ ^ 2) •
        (blockJacobian F x I)ᵀ.toEuclideanLin ω := by rfl

/-- When the unrelaxed parameter $\gamma = 1$ is chosen and $F'_I(x)^T \omega \ne 0$, the update
`rgfbkStep F 1 x I ω` achieves zero weighted linear residual in Eq. (6)
(`AML25.tex` Lines 118–125). -/
theorem weightedLinearResidual_rgfbkStep_one
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) (ω : EuclideanSpace ℝ I)
    (hω : (blockJacobian F x I)ᵀ.toEuclideanLin ω ≠ 0) :
    weightedLinearResidual F x I ω (rgfbkStep F 1 x I ω) = 0 := by
  have hnorm : ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hω)
  rw [weightedLinearResidual_def, rgfbkStep_def, sub_sub_cancel_left, map_neg, map_smul,
    inner_add_right, inner_neg_right, inner_smul_right, ← inner_blockJacobian_transpose_left,
    real_inner_self_eq_norm_sq, one_mul, div_mul_cancel₀ _ hnorm, add_neg_cancel, sq, mul_zero]

/-- Furthermore, at $\gamma = 1$, `rgfbkStep F 1 x I ω` is the minimum-norm step among all
$y \in \mathbb{R}^n$ attaining zero weighted linear residual (`AML25.tex` Lines 118–125). -/
theorem norm_rgfbkStep_one_sub_le_of_weightedLinearResidual_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) (ω : EuclideanSpace ℝ I)
    (hy : weightedLinearResidual F x I ω y = 0) :
    ‖rgfbkStep F 1 x I ω - x‖ ≤ ‖y - x‖ := by
  by_cases hω : (blockJacobian F x I)ᵀ.toEuclideanLin ω = 0
  · simp [rgfbkStep_def, hω]
  · have hpos : 0 < ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ := norm_pos_iff.mpr hω
    have hlin : ⟪ω, subvector (F x) I⟫_ℝ =
        -⟪(blockJacobian F x I)ᵀ.toEuclideanLin ω, y - x⟫_ℝ := by
      have h0 : ⟪ω, subvector (F x) I + (blockJacobian F x I).toEuclideanLin (y - x)⟫_ℝ = 0 :=
        sq_eq_zero_iff.mp hy
      rw [inner_add_right, ← inner_blockJacobian_transpose_left] at h0
      linarith
    rw [rgfbkStep_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, one_mul,
      abs_div, abs_sq]
    have hdiv : |⟪ω, subvector (F x) I⟫_ℝ| / ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ ^ 2 *
        ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ =
        |⟪ω, subvector (F x) I⟫_ℝ| / ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ := by
      rw [sq, ← div_div, div_mul_cancel₀ _ hpos.ne']
    rw [hdiv, div_le_iff₀ hpos, hlin, abs_neg, mul_comm]
    exact abs_real_inner_le_norm _ _

/-- The residual-weighted RGFBK update step choosing $\omega_k = F_{\mathcal{I}_k}(x_k)$
(`AML25.tex` Lines 122, 140, 194, 229). -/
@[nolint defsWithUnderscore]
noncomputable def rgfbkResidualStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  rgfbkStep F γ x I (subvector (F x) I)

/-- Definitional expansion of `rgfbkResidualStep`. -/
theorem rgfbkResidualStep_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    rgfbkResidualStep F γ x I = rgfbkStep F γ x I (subvector (F x) I) := by rfl

/-- Explicit formula for `rgfbkResidualStep`:
$x_{k+1} = x_k - \gamma \frac{\|F_I(x_k)\|_2^2}{\|F'_I(x_k)^T F_I(x_k)\|_2^2}
F'_I(x_k)^T F_I(x_k)$. -/
theorem rgfbkResidualStep_eq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    rgfbkResidualStep F γ x I =
      x - (γ * ‖subvector (F x) I‖ ^ 2 /
        ‖(blockJacobian F x I)ᵀ.toEuclideanLin (subvector (F x) I)‖ ^ 2) •
        (blockJacobian F x I)ᵀ.toEuclideanLin (subvector (F x) I) := by
  rw [rgfbkResidualStep_def, rgfbkStep_def, real_inner_self_eq_norm_sq]

/-- The sketching vector $S_k \in \mathbb{R}^m$ with components $S_k^{(i)} = F_i(x_k)$ for
$i \in \mathcal{I}_k$ and $0$ otherwise (`AML25.tex` Lines 150–154). -/
@[nolint defsWithUnderscore]
def sketchVector (r : EuclideanSpace ℝ (Fin m)) (I : Finset (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ if i ∈ I then r i else 0)

/-- Definitional expansion of `sketchVector`. -/
theorem sketchVector_def (r : EuclideanSpace ℝ (Fin m)) (I : Finset (Fin m)) :
    sketchVector r I = WithLp.toLp 2 (fun i : Fin m ↦ if i ∈ I then r i else 0) := by rfl

@[simp]
theorem sketchVector_apply (r : EuclideanSpace ℝ (Fin m)) (I : Finset (Fin m)) (i : Fin m) :
    sketchVector r I i = if i ∈ I then r i else 0 := by rfl

/-- The inner product $\langle S_k, F(x_k) \rangle$ equals $\|F_{\mathcal{I}_k}(x_k)\|_2^2$. -/
theorem inner_sketchVector_self (r : EuclideanSpace ℝ (Fin m)) (I : Finset (Fin m)) :
    ⟪sketchVector r I, r⟫_ℝ = ‖subvector r I‖ ^ 2 := by
  rw [PiLp.inner_apply, norm_subvector_sq_eq]
  calc
    ∑ i : Fin m, r i * sketchVector r I i
      = ∑ i : Fin m, if i ∈ I then (r i) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sketchVector_apply]
        split_ifs <;> ring
    _ = ∑ i ∈ I, (r i) ^ 2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp

/-- Applying $F'(x_k)^T$ to the full sketch vector $S_k \in \mathbb{R}^m$ coincides with applying
the transposed block Jacobian $F'_{\mathcal{I}_k}(x_k)^T$ to $F_{\mathcal{I}_k}(x_k)$. -/
theorem jacobianMatrix_transpose_sketchVector
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    (jacobianMatrix F x)ᵀ.toEuclideanLin (sketchVector (F x) I) =
      (blockJacobian F x I)ᵀ.toEuclideanLin (subvector (F x) I) := by
  ext j
  change ∑ i : Fin m, jacobianMatrix F x i j * sketchVector (F x) I i =
    ∑ i : I, jacobianMatrix F x i.1 j * F x i.1
  calc
    ∑ i : Fin m, jacobianMatrix F x i j * sketchVector (F x) I i
      = ∑ i : Fin m, if i ∈ I then jacobianMatrix F x i j * F x i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sketchVector_apply]
        split_ifs <;> ring
    _ = ∑ i ∈ I, jacobianMatrix F x i j * F x i := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp
    _ = ∑ i : I, jacobianMatrix F x i.1 j * F x i.1 := (Finset.sum_attach I _).symm

/-- **Sketched Newton characterization of RGFBK** (`AML25.tex` Lines 150–155): the
residual-weighted update `rgfbkResidualStep` is identical to the sketched update with sketch
vector $S_k$. -/
theorem rgfbkResidualStep_eq_sketched_step
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    rgfbkResidualStep F γ x I =
      x - (γ * ⟪sketchVector (F x) I, F x⟫_ℝ /
        ‖(jacobianMatrix F x)ᵀ.toEuclideanLin (sketchVector (F x) I)‖ ^ 2) •
        (jacobianMatrix F x)ᵀ.toEuclideanLin (sketchVector (F x) I) := by
  rw [rgfbkResidualStep_eq, inner_sketchVector_self, jacobianMatrix_transpose_sketchVector]

end RGFBKStep

end Papers.arxiv_2508_09596
