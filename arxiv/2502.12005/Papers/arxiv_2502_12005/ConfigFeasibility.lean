module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis Rousseas, Dimitra Panagou,
   "Feasibility Evaluation of Quadratic Programs for Constrained Control", arXiv:2502.12005v2,
   https://arxiv.org/abs/2502.12005v2. Original paper copyright (c) 2025 Panagiotis Rousseas,
   Dimitra Panagou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12005.ConfigurationGraph
public import Papers.arxiv_2502_12005.DualityFeasibility

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Configuration-Modified Quadratic Programs, Dropped-Constraint Equivalence, and Dual LP Criterion

Formalization of configuration-modified primal quadratic programs, point-induced hard-admissible
configurations, the sign-restricted nullspace dual LP feasibility criterion, and dropped-constraint
minimizer equivalence (with sharp repairs and counterexamples) from `arXiv:2502.12005v2` under
standard Lean axioms.

## Main declarations

- **Modified primal QP and point-induced configurations**: `IsConfigPointFeasible`,
  `isConfigPointFeasible_iff_isPrimalFeasible`, `isConfigPointFeasible_iff_split`,
  `configFeasibleSet`, `configFeasibleSet_eq_primalFeasibleSet`, `convex_configFeasibleSet`,
  `isClosed_configFeasibleSet`, `configFeasibleSet_one`, `configFeasibleSet_subset_hardFeasibleSet`,
  `IsConfigFeasible`, `IsConfigMinimizer`, `existsUnique_isConfigMinimizer`,
  `exists_isConfigMinimizer_iff_isConfigFeasible`, `eq_of_isConfigMinimizer`, `pointConfig`,
  `isConfig_pointConfig`, `isConfigPointFeasible_pointConfig`, `isConfigFeasible_pointConfig`,
  `exists_hardAdmissible_isConfigFeasible_of_hardFeasible`,
  `exists_hardAdmissible_isConfigFeasible_iff_hardFeasible`.
- **Sign-restricted nullspace dual LP criterion**: `configNullCone`, `zero_mem_configNullCone`,
  `smul_mem_configNullCone`, `configNullCone_one`, `mem_configNullCone_iff_mul_nonneg`,
  `signMatrix_mulVec_mem_configNullCone_iff`, `dualLpObj_signMatrix_eq`,
  `mem_configNullCone_iff_signMatrix_mulVec_mem_nullCone`, `image_dualLpObj_configNullCone_eq`,
  `bddAbove_dualLpObj_configNullCone_iff_forall_nonpos`, `isConfigFeasible_iff_bddAbove_dualLp`,
  `bddAbove_dualLpObj_configNullCone_iff_exists_isMaxOn`,
  `isConfigFeasible_iff_exists_isMaxOn_dualLp`, `exists_isConfigMinimizer_iff_bddAbove_dualLp`.
- **Dropped-constraint subproblems, sharp repairs, and counterexamples**: `configSubFeasibleSet`,
  `IsConfigSubMinimizer`, `IsDroppedPrimalMinimizer`, `isConfigMinimizer_eq_subMinimizer_iff`,
  `isConfigMinimizer_eq_droppedMinimizer_iff`, `configFeasibleSet_eq_of_card_diff_eq_one`,
  `same_minimizer_of_card_diff_eq_one`, `same_droppedMinimizer_of_singleton`,
  `configFeasibleSet_eq_of_forall_flip_infeasible`, `same_minimizer_of_forall_flip_infeasible`,
  `same_droppedMinimizer_of_maximal_activeSet`, `exists_counterexample_lemma1_multi_drop`,
  `exists_counterexample_lemma1_neg_common`.

## Source correspondence (`arXiv:2502.12005v2`)

- Section III-B, Equation `(1*)`: `IsConfigPointFeasible`, `configFeasibleSet`,
  `IsConfigFeasible`, `IsConfigMinimizer`, `existsUnique_isConfigMinimizer`, `pointConfig`.
- Section III-B, Lemma 1 and Equations `(7)`–`(9)`: `configSubFeasibleSet`, `IsConfigSubMinimizer`,
  `IsDroppedPrimalMinimizer`, `isConfigMinimizer_eq_subMinimizer_iff`,
  `isConfigMinimizer_eq_droppedMinimizer_iff`, `same_minimizer_of_card_diff_eq_one`,
  `same_droppedMinimizer_of_singleton`, `same_minimizer_of_forall_flip_infeasible`,
  `same_droppedMinimizer_of_maximal_activeSet`, `exists_counterexample_lemma1_multi_drop`,
  `exists_counterexample_lemma1_neg_common`.
- Section III-B, Theorem 2 and Equations `(6*)`, `(10)`, `(11)`:
  `configNullCone`, `image_dualLpObj_configNullCone_eq`, `isConfigFeasible_iff_bddAbove_dualLp`,
  `isConfigFeasible_iff_exists_isMaxOn_dualLp`, `exists_isConfigMinimizer_iff_bddAbove_dualLp`.

## Formalization notes

In `arXiv:2502.12005v2` (Section III-B, Lemma 1), dropped-constraint minimizer equivalence is
stated for any infeasible/feasible pair differing on $\mathcal{C}_d \subseteq \mathcal{C}_s$. For
$|\mathcal{C}_d| \ge 2$, infeasibility of $P_{\mathrm{inf}}$ only forces at least one violation in
$\mathcal{C}_d$ at the dropped minimizer (Equation `(8)`); reversing a redundant index in
$\mathcal{C}_d$ can shift the minimizer (`exists_counterexample_lemma1_multi_drop`). When
$P_{\mathrm{inf}}, P_{\mathrm{feas}}$ share a disregarded index $j \in \mathcal{C}_c$
($P_j = -1$), dropping $\mathcal{C}_d$ from unsigned $(A, B)$ enforces $+1$ on $j$
(`exists_counterexample_lemma1_neg_common`), whereas retaining signs on $\mathcal{C}_c$
(`configSubFeasibleSet`) restores equality for $|\mathcal{C}_d| = 1$
(`same_minimizer_of_card_diff_eq_one`). Equivalence holds iff
$B_j \le (A^\top u^\star_{\mathrm{sub}})_j$ on $\mathcal{C}_d$
(`isConfigMinimizer_eq_subMinimizer_iff`, `isConfigMinimizer_eq_droppedMinimizer_iff`), and holds
whenever $|\mathcal{C}_d| = 1$ (`same_droppedMinimizer_of_singleton`) or every single-constraint
restoration from $\mathcal{C}_d$ is infeasible (`same_minimizer_of_forall_flip_infeasible`,
`same_droppedMinimizer_of_maximal_activeSet`). Notably, Theorem 2 (Equation `(6*)`) depends only
on Theorem 1 via $\mu = S(P)\lambda$.
-/

@[expose] public section

open Matrix Set

namespace Papers.arxiv_2502_12005

/-! ### Modified Primal Quadratic Program and Point-Induced Configurations -/

section ModifiedPrimalQP

private lemma transpose_mul_signMatrix_mulVec {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
     (P : Fin C → ℝ) (u : Fin m → ℝ) : (A * signMatrix P)ᵀ *ᵥ u = signMatrix P *ᵥ (Aᵀ *ᵥ u) := by
  rw [transpose_mul, signMatrix_transpose, mulVec_mulVec]
private lemma transpose_mulVec_apply_eq_col_dotProduct {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (u : Fin m → ℝ) (j : Fin C) : (Aᵀ *ᵥ u) j = A.col j ⬝ᵥ u := by simp [mulVec, dotProduct]

/-- Pointwise feasibility $S(P) A^\top u \le S(P) B$ for the configuration-modified QP. -/
def IsConfigPointFeasible {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ)
    (u : Fin m → ℝ) : Prop := ∀ j, (signMatrix P *ᵥ (Aᵀ *ᵥ u)) j ≤ (signMatrix P *ᵥ B) j
lemma isConfigPointFeasible_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ)
    (u : Fin m → ℝ) : IsConfigPointFeasible A B P u =
      (∀ j, (signMatrix P *ᵥ (Aᵀ *ᵥ u)) j ≤ (signMatrix P *ᵥ B) j) := rfl
@[simp, grind =] lemma isConfigPointFeasible_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B P : Fin C → ℝ} {u : Fin m → ℝ} : IsConfigPointFeasible A B P u ↔
      ∀ j, (signMatrix P *ᵥ (Aᵀ *ᵥ u)) j ≤ (signMatrix P *ᵥ B) j := Iff.rfl

/-- Vector-order form `IsConfigPointFeasible A B P u ↔ signMatrix P *ᵥ (Aᵀ *ᵥ u) ≤ ...`. -/
theorem isConfigPointFeasible_iff_le {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ} {B P : Fin C → ℝ}
    {u : Fin m → ℝ} :
    IsConfigPointFeasible A B P u ↔ signMatrix P *ᵥ (Aᵀ *ᵥ u) ≤ signMatrix P *ᵥ B := Iff.rfl

/-- Coordinatewise scalar-product characterization of `IsConfigPointFeasible`. -/
theorem isConfigPointFeasible_iff_mul_le {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ} {B P : Fin C → ℝ}
    {u : Fin m → ℝ} : IsConfigPointFeasible A B P u ↔ ∀ j, P j * (Aᵀ *ᵥ u) j ≤ P j * B j := by
  simp only [isConfigPointFeasible_iff, signMatrix_mulVec_apply]

/-- Bridge identifying `IsConfigPointFeasible` with `IsPrimalFeasible` on sign-scaled data. -/
theorem isConfigPointFeasible_iff_isPrimalFeasible {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B P : Fin C → ℝ} {u : Fin m → ℝ} : IsConfigPointFeasible A B P u ↔
      IsPrimalFeasible (A * signMatrix P) (signMatrix P *ᵥ B) u := by
  rw [isConfigPointFeasible_iff, isPrimalFeasible_iff, transpose_mul_signMatrix_mulVec]

/-- Under the all-ones configuration, `IsConfigPointFeasible` coincides with `IsPrimalFeasible`. -/
theorem isConfigPointFeasible_one_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ}
    {u : Fin m → ℝ} : IsConfigPointFeasible A B (fun _ ↦ 1) u ↔ IsPrimalFeasible A B u := by
  rw [isConfigPointFeasible_iff_isPrimalFeasible, signMatrix_one, Matrix.mul_one, Matrix.one_mulVec]

/-- Coordinatewise active/disregarded split of `IsConfigPointFeasible` for `P ∈ {-1, +1}^C`. -/
theorem isConfigPointFeasible_iff_split {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B P : Fin C → ℝ} {u : Fin m → ℝ} (hP : IsConfig P) :
    IsConfigPointFeasible A B P u ↔ ∀ j, (P j = 1 → (Aᵀ *ᵥ u) j ≤ B j) ∧
      (P j = -1 → IsDisregardedSatisfied (A.col j) (B j) u) := by
  rw [isConfigPointFeasible_iff_mul_le]; refine forall_congr' fun j ↦ ?_
  rw [isDisregardedSatisfied_iff, ← transpose_mulVec_apply_eq_col_dotProduct]
  rcases isConfig_iff.mp hP j with hj | hj <;> rw [hj]
  · exact ⟨fun h ↦ ⟨fun h1 ↦ by norm_num at h1, fun _ ↦ by linarith⟩, fun h ↦ by linarith [h.2 rfl]⟩
  · exact ⟨fun h ↦ ⟨fun _ ↦ by linarith, fun h1 ↦ by norm_num at h1⟩, fun h ↦ by linarith [h.1 rfl]⟩

/-- Feasible polyhedron $\{u \in \mathbb{R}^m \mid S(P) A^\top u \le S(P) B\}$. -/
def configFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) :
    Set (Fin m → ℝ) := {u | IsConfigPointFeasible A B P u}
lemma configFeasibleSet_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) :
    configFeasibleSet A B P = {u | IsConfigPointFeasible A B P u} := rfl
@[simp, grind =] lemma mem_configFeasibleSet_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B P : Fin C → ℝ} {u : Fin m → ℝ} :
    u ∈ configFeasibleSet A B P ↔ IsConfigPointFeasible A B P u := Iff.rfl

/-- Exact identification of `configFeasibleSet` with `primalFeasibleSet` on sign-scaled data. -/
theorem configFeasibleSet_eq_primalFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B P : Fin C → ℝ) :
    configFeasibleSet A B P = primalFeasibleSet (A * signMatrix P) (signMatrix P *ᵥ B) := by
  ext u; rw [mem_configFeasibleSet_iff, mem_primalFeasibleSet_iff,
    isConfigPointFeasible_iff_isPrimalFeasible]

/-- Convexity of the configuration feasible polyhedron `configFeasibleSet A B P`. -/
theorem convex_configFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) :
    Convex ℝ (configFeasibleSet A B P) :=
  configFeasibleSet_eq_primalFeasibleSet A B P ▸ convex_primalFeasibleSet _ _

/-- Closedness of the configuration feasible polyhedron `configFeasibleSet A B P`. -/
theorem isClosed_configFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) :
    IsClosed (configFeasibleSet A B P) :=
  configFeasibleSet_eq_primalFeasibleSet A B P ▸ isClosed_primalFeasibleSet _ _

/-- For the all-ones configuration, `configFeasibleSet` recovers `primalFeasibleSet A B`. -/
theorem configFeasibleSet_one {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) :
    configFeasibleSet A B (fun _ ↦ 1) = primalFeasibleSet A B := by
  rw [configFeasibleSet_eq_primalFeasibleSet, signMatrix_one, Matrix.mul_one, Matrix.one_mulVec]

/-- Every point feasible for a `Ch`-admissible configuration satisfies all hard constraints `Ch`. -/
theorem configFeasibleSet_subset_hardFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) {Ch : Finset (Fin C)} {P : Fin C → ℝ} (hAdm : IsHardAdmissible Ch P) :
    configFeasibleSet A B P ⊆ hardFeasibleSet A B Ch := fun _ hu j hj ↦ by
  have hle := (isConfigPointFeasible_iff_mul_le.mp (mem_configFeasibleSet_iff.mp hu)) j
  rwa [(isHardAdmissible_iff.mp hAdm).2 j hj, one_mul, one_mul] at hle

/-- Configuration feasibility predicate: `configFeasibleSet A B P` is nonempty. -/
def IsConfigFeasible {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) : Prop :=
  (configFeasibleSet A B P).Nonempty
lemma isConfigFeasible_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) :
    IsConfigFeasible A B P = (configFeasibleSet A B P).Nonempty := rfl
@[simp, grind =] lemma isConfigFeasible_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B P : Fin C → ℝ} : IsConfigFeasible A B P ↔ (configFeasibleSet A B P).Nonempty := Iff.rfl

/-- Existential characterization `IsConfigFeasible A B P ↔ ∃ u, IsConfigPointFeasible A B P u`. -/
theorem isConfigFeasible_iff_exists {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ} {B P : Fin C → ℝ} :
    IsConfigFeasible A B P ↔ ∃ u, IsConfigPointFeasible A B P u := Iff.rfl

/-- Bridge identifying `IsConfigFeasible` with nonemptiness of sign-scaled `primalFeasibleSet`. -/
theorem isConfigFeasible_iff_primalFeasibleSet_nonempty {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B P : Fin C → ℝ} : IsConfigFeasible A B P ↔
      (primalFeasibleSet (A * signMatrix P) (signMatrix P *ᵥ B)).Nonempty := by
  rw [isConfigFeasible_iff, configFeasibleSet_eq_primalFeasibleSet]

/-- Feasibility of the all-ones configuration coincides with nonemptiness of `primalFeasibleSet`. -/
theorem isConfigFeasible_one_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} :
    IsConfigFeasible A B (fun _ ↦ 1) ↔ (primalFeasibleSet A B).Nonempty := by
  rw [isConfigFeasible_iff, configFeasibleSet_one]

/-- Feasibility of any `Ch`-admissible configuration implies nonemptiness of `hardFeasibleSet`. -/
theorem hardFeasibleSet_nonempty_of_isConfigFeasible {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {Ch : Finset (Fin C)} {P : Fin C → ℝ} (hAdm : IsHardAdmissible Ch P)
    (hFeas : IsConfigFeasible A B P) : (hardFeasibleSet A B Ch).Nonempty :=
  hFeas.mono (configFeasibleSet_subset_hardFeasibleSet A B hAdm)

/-- Global minimizer predicate for $\min_{S(P) A^\top u \le S(P) B} \omega(u)$. -/
def IsConfigMinimizer {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) (uStar : Fin m → ℝ) : Prop :=
  IsPrimalMinimizer H F (A * signMatrix P) (signMatrix P *ᵥ B) uStar
lemma isConfigMinimizer_def {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) (uStar : Fin m → ℝ) :
    IsConfigMinimizer H F A B P uStar =
      IsPrimalMinimizer H F (A * signMatrix P) (signMatrix P *ᵥ B) uStar := rfl
@[simp, grind =] lemma isConfigMinimizer_iff {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ} {B P : Fin C → ℝ} {uStar : Fin m → ℝ} :
    IsConfigMinimizer H F A B P uStar ↔ IsConfigPointFeasible A B P uStar ∧
      ∀ u, IsConfigPointFeasible A B P u → primalCost H F uStar ≤ primalCost H F u := by
  rw [isConfigMinimizer_def, isPrimalMinimizer_iff, ← isConfigPointFeasible_iff_isPrimalFeasible]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by
    rw [← isConfigPointFeasible_iff_isPrimalFeasible]

/-- Set-membership form of `IsConfigMinimizer` on `configFeasibleSet A B P`. -/
theorem isConfigMinimizer_iff_mem_configFeasibleSet {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ} {B P : Fin C → ℝ} {uStar : Fin m → ℝ} :
    IsConfigMinimizer H F A B P uStar ↔ uStar ∈ configFeasibleSet A B P ∧
      ∀ u ∈ configFeasibleSet A B P, primalCost H F uStar ≤ primalCost H F u := by
  rw [isConfigMinimizer_iff]; simp only [mem_configFeasibleSet_iff]

/-- Under the all-ones configuration, `IsConfigMinimizer` coincides with `IsPrimalMinimizer`. -/
theorem isConfigMinimizer_one_iff {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} {F : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {uStar : Fin m → ℝ} :
    IsConfigMinimizer H F A B (fun _ ↦ 1) uStar ↔ IsPrimalMinimizer H F A B uStar := by
  rw [isConfigMinimizer_def, signMatrix_one, Matrix.mul_one, Matrix.one_mulVec]

/-- Uniqueness of the configuration-modified QP minimizer for positive definite `H`. -/
theorem eq_of_isConfigMinimizer {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} {F : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B P : Fin C → ℝ} {u₁ u₂ : Fin m → ℝ}
    (hH : H.PosDef) (h₁ : IsConfigMinimizer H F A B P u₁)
    (h₂ : IsConfigMinimizer H F A B P u₂) : u₁ = u₂ := by
  rw [isConfigMinimizer_def] at h₁ h₂; exact eq_of_isPrimalMinimizer hH h₁ h₂

/-- Existence and uniqueness of the modified-QP minimizer under `H.PosDef` and feasibility. -/
theorem existsUnique_isConfigMinimizer {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) {P : Fin C → ℝ}
    (hFeas : IsConfigFeasible A B P) : ∃! uStar, IsConfigMinimizer H F A B P uStar := by
  simp_rw [isConfigMinimizer_def]
  exact existsUnique_isPrimalMinimizer hH F (A * signMatrix P) (signMatrix P *ᵥ B)
    (isConfigFeasible_iff_primalFeasibleSet_nonempty.mp hFeas)

/-- Under `H.PosDef`, a modified-QP minimizer exists iff `IsConfigFeasible A B P`. -/
theorem exists_isConfigMinimizer_iff_isConfigFeasible {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) :
    (∃ uStar, IsConfigMinimizer H F A B P uStar) ↔ IsConfigFeasible A B P := by
  simp_rw [isConfigMinimizer_def]
  rw [exists_isPrimalMinimizer_iff_nonempty hH F, isConfigFeasible_iff_primalFeasibleSet_nonempty]

/-- Point-induced configuration assigning `+1` when `(Aᵀ *ᵥ u) j ≤ B j` and `-1` otherwise. -/
noncomputable def pointConfig {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (u : Fin m → ℝ) : Fin C → ℝ := fun j ↦ if (Aᵀ *ᵥ u) j ≤ B j then 1 else -1
lemma pointConfig_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (u : Fin m → ℝ) : pointConfig A B u = fun j ↦ if (Aᵀ *ᵥ u) j ≤ B j then 1 else -1 := rfl
@[simp, grind =] lemma pointConfig_apply {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) (u : Fin m → ℝ) (j : Fin C) :
    pointConfig A B u j = if (Aᵀ *ᵥ u) j ≤ B j then 1 else -1 := rfl

/-- `pointConfig A B u` is always a valid configuration in `{-1, +1}^C`. -/
theorem isConfig_pointConfig {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (u : Fin m → ℝ) : IsConfig (pointConfig A B u) := by
  rw [isConfig_iff]; intro j; rw [pointConfig_apply]; split_ifs <;> simp

/-- Every vector `u ∈ ℝ^m` is feasible for its induced configuration `pointConfig A B u`. -/
theorem isConfigPointFeasible_pointConfig {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) (u : Fin m → ℝ) : IsConfigPointFeasible A B (pointConfig A B u) u := by
  rw [isConfigPointFeasible_iff_mul_le]; intro j; rw [pointConfig_apply]; split_ifs <;> linarith

/-- The point-induced configuration `pointConfig A B u` is always feasible. -/
theorem isConfigFeasible_pointConfig {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (u : Fin m → ℝ) : IsConfigFeasible A B (pointConfig A B u) :=
  ⟨u, isConfigPointFeasible_pointConfig A B u⟩

/-- If `u` satisfies the hard constraints `Ch`, then `pointConfig A B u` is `Ch`-admissible. -/
theorem isHardAdmissible_pointConfig_of_mem_hardFeasibleSet {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Ch : Finset (Fin C)} {u : Fin m → ℝ}
    (hu : u ∈ hardFeasibleSet A B Ch) : IsHardAdmissible Ch (pointConfig A B u) :=
  isHardAdmissible_iff.mpr ⟨isConfig_pointConfig A B u, fun j hj ↦ by
    simp [pointConfig_apply, mem_hardFeasibleSet_iff.mp hu j hj]⟩

/-- Nonemptiness of `hardFeasibleSet A B Ch` yields a `Ch`-admissible feasible configuration. -/
theorem exists_hardAdmissible_isConfigFeasible_of_hardFeasible {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Ch : Finset (Fin C)}
    (hHard : (hardFeasibleSet A B Ch).Nonempty) :
    ∃ P, IsHardAdmissible Ch P ∧ IsConfigFeasible A B P :=
  let ⟨u, hu⟩ := hHard
  ⟨pointConfig A B u, isHardAdmissible_pointConfig_of_mem_hardFeasibleSet hu,
    isConfigFeasible_pointConfig A B u⟩

/-- A `Ch`-admissible feasible configuration exists iff `hardFeasibleSet A B Ch` is nonempty. -/
theorem exists_hardAdmissible_isConfigFeasible_iff_hardFeasible {m C : ℕ}
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (Ch : Finset (Fin C)) :
    (∃ P, IsHardAdmissible Ch P ∧ IsConfigFeasible A B P) ↔
      (hardFeasibleSet A B Ch).Nonempty :=
  ⟨fun ⟨_, hAdm, hFeas⟩ ↦ hardFeasibleSet_nonempty_of_isConfigFeasible hAdm hFeas,
    exists_hardAdmissible_isConfigFeasible_of_hardFeasible⟩

end ModifiedPrimalQP

/-! ### Sign-Restricted Nullspace Dual LP Criterion -/

section ConfigDualLP

/-- Sign-restricted nullspace cone $\Lambda(P) \subseteq \mathrm{null}(A)$ with coordinate bounds
$(-\infty, 0]$ when $P_j = -1$ and $[0, +\infty)$ when $P_j = 1$. -/
def configNullCone {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (P : Fin C → ℝ) : Set (Fin C → ℝ) :=
  {lam | A *ᵥ lam = 0 ∧ ∀ j, (P j = -1 → lam j ∈ Set.Iic 0) ∧ (P j = 1 → lam j ∈ Set.Ici 0)}
lemma configNullCone_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (P : Fin C → ℝ) :
    configNullCone A P = {lam | A *ᵥ lam = 0 ∧
      ∀ j, (P j = -1 → lam j ∈ Set.Iic 0) ∧ (P j = 1 → lam j ∈ Set.Ici 0)} := rfl
@[simp, grind =] lemma mem_configNullCone_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {P lam : Fin C → ℝ} : lam ∈ configNullCone A P ↔ A *ᵥ lam = 0 ∧
      ∀ j, (P j = -1 → lam j ∈ Set.Iic 0) ∧ (P j = 1 → lam j ∈ Set.Ici 0) := Iff.rfl

/-- The zero multiplier vector always belongs to `configNullCone A P`. -/
theorem zero_mem_configNullCone {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (P : Fin C → ℝ) :
    (0 : Fin C → ℝ) ∈ configNullCone A P := mem_configNullCone_iff.mpr
  ⟨mulVec_zero A, fun _ ↦ ⟨fun _ ↦ Set.mem_Iic.mpr le_rfl, fun _ ↦ Set.mem_Ici.mpr le_rfl⟩⟩

/-- `configNullCone A P` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_configNullCone {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ} {P : Fin C → ℝ}
    {t : ℝ} {lam : Fin C → ℝ} (ht : 0 ≤ t) (hlam : lam ∈ configNullCone A P) :
    t • lam ∈ configNullCone A P := by
  rw [mem_configNullCone_iff] at hlam ⊢
  refine ⟨by rw [mulVec_smul, hlam.1, smul_zero], fun j ↦ ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩⟩
  · exact Set.mem_Iic.mpr (mul_nonpos_of_nonneg_of_nonpos ht (Set.mem_Iic.mp ((hlam.2 j).1 hneg)))
  · exact Set.mem_Ici.mpr (mul_nonneg ht (Set.mem_Ici.mp ((hlam.2 j).2 hpos)))

/-- For the all-ones configuration, `configNullCone` coincides with `nullCone A`. -/
theorem configNullCone_one {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) :
    configNullCone A (fun _ ↦ 1) = nullCone A := by
  ext lam; rw [mem_configNullCone_iff, mem_nullCone_iff]
  exact and_congr_right fun _ ↦ ⟨fun h j ↦ Set.mem_Ici.mp ((h j).2 rfl),
    fun h j ↦ ⟨fun h1 ↦ by norm_num at h1, fun _ ↦ Set.mem_Ici.mpr (h j)⟩⟩

/-- For `P ∈ {-1, +1}^C`, `lam ∈ configNullCone A P ↔ A *ᵥ lam = 0 ∧ ∀ j, 0 ≤ P j * lam j`. -/
theorem mem_configNullCone_iff_mul_nonneg {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {P : Fin C → ℝ} (hP : IsConfig P) {lam : Fin C → ℝ} :
    lam ∈ configNullCone A P ↔ A *ᵥ lam = 0 ∧ ∀ j, 0 ≤ P j * lam j := by
  rw [mem_configNullCone_iff]; refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rcases isConfig_iff.mp hP j with hj | hj <;> rw [hj, Set.mem_Iic, Set.mem_Ici]
  · exact ⟨fun h ↦ by linarith [h.1 rfl], fun h ↦ ⟨fun _ ↦ by linarith, fun h1 ↦ by norm_num at h1⟩⟩
  · exact ⟨fun h ↦ by linarith [h.2 rfl], fun h ↦ ⟨fun h1 ↦ by norm_num at h1, fun _ ↦ by linarith⟩⟩

/-- Forward involutive cone correspondence (`\mu = S(P)\lambda`) for `P ∈ {-1, +1}^C`. -/
theorem signMatrix_mulVec_mem_configNullCone_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {P : Fin C → ℝ} (hP : IsConfig P) {lam : Fin C → ℝ} :
    signMatrix P *ᵥ lam ∈ configNullCone A P ↔ lam ∈ nullCone (A * signMatrix P) := by
  rw [mem_configNullCone_iff_mul_nonneg hP, mem_nullCone_iff, Matrix.mulVec_mulVec]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ by
    rw [signMatrix_mulVec_apply, ← mul_assoc, hP.mul_self_eq_one j, one_mul]; rfl

/-- Inverse involutive cone correspondence for `P ∈ {-1, +1}^C`. -/
theorem mem_configNullCone_iff_signMatrix_mulVec_mem_nullCone {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {P : Fin C → ℝ} (hP : IsConfig P) {mu : Fin C → ℝ} :
    mu ∈ configNullCone A P ↔ signMatrix P *ᵥ mu ∈ nullCone (A * signMatrix P) := by
  rw [← signMatrix_mulVec_mem_configNullCone_iff hP, signMatrix_mulVec_signMatrix hP]

/-- Self-adjointness `dualLpObj (signMatrix P *ᵥ B) lam = dualLpObj B (signMatrix P *ᵥ lam)`. -/
theorem dualLpObj_signMatrix_eq {C : ℕ} (B P lam : Fin C → ℝ) :
    dualLpObj (signMatrix P *ᵥ B) lam = dualLpObj B (signMatrix P *ᵥ lam) := by
  simp only [dualLpObj_def, dotProduct, signMatrix_mulVec_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Equality of objective value images on `configNullCone A P` and `nullCone (A * signMatrix P)`. -/
theorem image_dualLpObj_configNullCone_eq {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) {P : Fin C → ℝ} (hP : IsConfig P) :
    dualLpObj B '' configNullCone A P =
      dualLpObj (signMatrix P *ᵥ B) '' nullCone (A * signMatrix P) := by
  ext r; simp only [Set.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨mu, hmu, rfl⟩
    refine ⟨signMatrix P *ᵥ mu,
      (mem_configNullCone_iff_signMatrix_mulVec_mem_nullCone hP).mp hmu, ?_⟩
    rw [dualLpObj_signMatrix_eq, signMatrix_mulVec_signMatrix hP]
  · rintro ⟨lam, hlam, rfl⟩
    exact ⟨signMatrix P *ᵥ lam, (signMatrix_mulVec_mem_configNullCone_iff hP).mpr hlam,
      (dualLpObj_signMatrix_eq B P lam).symm⟩

/-- Cone boundedness equivalence: `dualLpObj B` is bounded above on `configNullCone A P` iff
`∀ lam ∈ configNullCone A P, dualLpObj B lam ≤ 0`. -/
theorem bddAbove_dualLpObj_configNullCone_iff_forall_nonpos {m C : ℕ}
    (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) :
    BddAbove (dualLpObj B '' configNullCone A P) ↔
      ∀ lam ∈ configNullCone A P, dualLpObj B lam ≤ 0 := by
  refine ⟨fun ⟨M, hM⟩ lam hlam ↦ ?_, fun h ↦ ⟨0, fun _ ⟨lam, hlam, hr⟩ ↦ hr ▸ h lam hlam⟩⟩
  by_contra hpos; push Not at hpos
  have hM_nn : 0 ≤ M := by
    have h0 := hM ⟨0, zero_mem_configNullCone A P, rfl⟩; rwa [dualLpObj_zero_right] at h0
  let t : ℝ := (M + 1) / dualLpObj B lam
  have hle := hM ⟨t • lam, smul_mem_configNullCone (div_nonneg (by linarith) hpos.le) hlam, rfl⟩
  rw [dualLpObj_smul, div_mul_cancel₀ _ hpos.ne'] at hle; linarith

/-- Attainment equivalence: `dualLpObj B` is bounded above on `configNullCone A P` iff it attains a
global maximum on `configNullCone A P`. -/
theorem bddAbove_dualLpObj_configNullCone_iff_exists_isMaxOn {m C : ℕ}
    (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) :
    BddAbove (dualLpObj B '' configNullCone A P) ↔
      ∃ lamStar ∈ configNullCone A P, IsMaxOn (dualLpObj B) (configNullCone A P) lamStar := by
  refine ⟨fun hbdd ↦ ⟨0, zero_mem_configNullCone A P, fun lam hlam ↦ ?_⟩,
    fun ⟨lamStar, _, hmax⟩ ↦ ⟨dualLpObj B lamStar, fun _ ⟨lam, hlam, hr⟩ ↦ hr ▸ hmax hlam⟩⟩
  change dualLpObj B lam ≤ dualLpObj B 0; rw [dualLpObj_zero_right]
  exact (bddAbove_dualLpObj_configNullCone_iff_forall_nonpos A B P).mp hbdd lam hlam

/-- **Sign-restricted nullspace dual LP criterion (boundedness form)**: `P ∈ {-1, +1}^C` is
feasible iff `dualLpObj B` is bounded above on `configNullCone A P`. -/
theorem isConfigFeasible_iff_bddAbove_dualLp {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) {P : Fin C → ℝ} (hP : IsConfig P) :
    IsConfigFeasible A B P ↔ BddAbove (dualLpObj B '' configNullCone A P) := by
  rw [isConfigFeasible_iff_primalFeasibleSet_nonempty, primalFeasible_iff_bddAbove_dualLp,
    image_dualLpObj_configNullCone_eq A B hP]

/-- **Sign-restricted nullspace dual LP criterion (Farkas form)**: `P ∈ {-1, +1}^C` is feasible iff
`dualLpObj B lam ≤ 0` for all `lam ∈ configNullCone A P`. -/
theorem isConfigFeasible_iff_forall_configNullCone_nonpos {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) {P : Fin C → ℝ} (hP : IsConfig P) :
    IsConfigFeasible A B P ↔ ∀ lam ∈ configNullCone A P, dualLpObj B lam ≤ 0 := by
  rw [isConfigFeasible_iff_bddAbove_dualLp A B hP,
    bddAbove_dualLpObj_configNullCone_iff_forall_nonpos]

/-- **Sign-restricted nullspace dual LP criterion (attained-maximum form)**: `P ∈ {-1, +1}^C` is
feasible iff `dualLpObj B` attains a global maximum on `configNullCone A P`. -/
theorem isConfigFeasible_iff_exists_isMaxOn_dualLp {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) {P : Fin C → ℝ} (hP : IsConfig P) :
    IsConfigFeasible A B P ↔
      ∃ lamStar ∈ configNullCone A P, IsMaxOn (dualLpObj B) (configNullCone A P) lamStar := by
  rw [isConfigFeasible_iff_bddAbove_dualLp A B hP,
    bddAbove_dualLpObj_configNullCone_iff_exists_isMaxOn]

/-- **Sign-restricted nullspace dual LP criterion (QP minimizer form)**: under `H.PosDef` and
`IsConfig P`, a modified-QP minimizer exists iff `dualLpObj B` is bounded above on
`configNullCone A P`. -/
theorem exists_isConfigMinimizer_iff_bddAbove_dualLp {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    {P : Fin C → ℝ} (hP : IsConfig P) : (∃ uStar, IsConfigMinimizer H F A B P uStar) ↔
      BddAbove (dualLpObj B '' configNullCone A P) := by
  rw [exists_isConfigMinimizer_iff_isConfigFeasible hH F A B P,
    isConfigFeasible_iff_bddAbove_dualLp A B hP]

end ConfigDualLP

/-! ### Dropped-Constraint Subproblems, Sharp Repaired Equivalences, and Counterexamples -/

section DroppedConstraintEquivalence

/-- Feasible polyhedron $\{u \in \mathbb{R}^m \mid \forall j \in Cc,\; (S(P) A^\top u)_j \le
(S(P) B)_j\}$ retaining only the constraint subset `Cc` under configuration `P`. -/
def configSubFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ)
    (Cc : Finset (Fin C)) : Set (Fin m → ℝ) :=
  {u | ∀ j ∈ Cc, (signMatrix P *ᵥ (Aᵀ *ᵥ u)) j ≤ (signMatrix P *ᵥ B) j}
lemma configSubFeasibleSet_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ)
    (Cc : Finset (Fin C)) : configSubFeasibleSet A B P Cc =
      {u | ∀ j ∈ Cc, (signMatrix P *ᵥ (Aᵀ *ᵥ u)) j ≤ (signMatrix P *ᵥ B) j} := rfl
@[simp, grind =] lemma mem_configSubFeasibleSet_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B P : Fin C → ℝ} {Cc : Finset (Fin C)} {u : Fin m → ℝ} :
    u ∈ configSubFeasibleSet A B P Cc ↔
      ∀ j ∈ Cc, (signMatrix P *ᵥ (Aᵀ *ᵥ u)) j ≤ (signMatrix P *ᵥ B) j := Iff.rfl

/-- Identification of `configSubFeasibleSet` with `hardFeasibleSet` on sign-scaled data. -/
theorem configSubFeasibleSet_eq_hardFeasibleSet_signMatrix {m C : ℕ}
    (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) (Cc : Finset (Fin C)) :
    configSubFeasibleSet A B P Cc =
      hardFeasibleSet (A * signMatrix P) (signMatrix P *ᵥ B) Cc := by
  ext u; rw [mem_configSubFeasibleSet_iff, mem_hardFeasibleSet_iff, transpose_mul_signMatrix_mulVec]

/-- Identification of `configSubFeasibleSet` with `primalFeasibleSet` on `Cc.orderEmbOfFin rfl`. -/
theorem configSubFeasibleSet_eq_primalFeasibleSet_submatrix {m C : ℕ}
    (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) (Cc : Finset (Fin C)) :
    configSubFeasibleSet A B P Cc =
      primalFeasibleSet ((A * signMatrix P).submatrix id (Cc.orderEmbOfFin rfl))
        (fun k ↦ (signMatrix P *ᵥ B) (Cc.orderEmbOfFin rfl k)) := by
  rw [configSubFeasibleSet_eq_hardFeasibleSet_signMatrix,
    hardFeasibleSet_eq_primalFeasibleSet_submatrix]

/-- Convexity of `configSubFeasibleSet A B P Cc`. -/
theorem convex_configSubFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ)
    (Cc : Finset (Fin C)) : Convex ℝ (configSubFeasibleSet A B P Cc) :=
  configSubFeasibleSet_eq_primalFeasibleSet_submatrix A B P Cc ▸ convex_primalFeasibleSet _ _

/-- Closedness of `configSubFeasibleSet A B P Cc`. -/
theorem isClosed_configSubFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ)
    (Cc : Finset (Fin C)) : IsClosed (configSubFeasibleSet A B P Cc) :=
  configSubFeasibleSet_eq_primalFeasibleSet_submatrix A B P Cc ▸ isClosed_primalFeasibleSet _ _

/-- Every point of `configFeasibleSet A B P` belongs to `configSubFeasibleSet A B P Cc`. -/
theorem configFeasibleSet_subset_configSubFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B P : Fin C → ℝ) (Cc : Finset (Fin C)) :
    configFeasibleSet A B P ⊆ configSubFeasibleSet A B P Cc := fun _ hu j _ ↦ hu j

/-- Congruence of `configSubFeasibleSet` when two configurations agree on `Cc`. -/
theorem configSubFeasibleSet_congr {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    {P₁ P₂ : Fin C → ℝ} {Cc : Finset (Fin C)} (hEq : ∀ j ∈ Cc, P₁ j = P₂ j) :
    configSubFeasibleSet A B P₁ Cc = configSubFeasibleSet A B P₂ Cc := by
  ext u; simp only [mem_configSubFeasibleSet_iff, signMatrix_mulVec_apply]
  exact ⟨fun h j hj ↦ hEq j hj ▸ h j hj, fun h j hj ↦ (hEq j hj).symm ▸ h j hj⟩

/-- When `P j = 1` on `Cc`, `configSubFeasibleSet A B P Cc` equals `hardFeasibleSet A B Cc`. -/
theorem configSubFeasibleSet_eq_hardFeasibleSet_of_eq_one {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) {P : Fin C → ℝ} {Cc : Finset (Fin C)} (hOne : ∀ j ∈ Cc, P j = 1) :
    configSubFeasibleSet A B P Cc = hardFeasibleSet A B Cc := by
  ext u; simp only [mem_configSubFeasibleSet_iff, mem_hardFeasibleSet_iff, signMatrix_mulVec_apply]
  exact ⟨fun h j hj ↦ by have hle := h j hj; rwa [hOne j hj, one_mul, one_mul] at hle,
    fun h j hj ↦ by rw [hOne j hj, one_mul, one_mul]; exact h j hj⟩

/-- When `P = 1` outside `Cd`, `configSubFeasibleSet` on `univ \ Cd` equals `hardFeasibleSet`. -/
theorem configSubFeasibleSet_sdiff_eq_hardFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) {P : Fin C → ℝ} {Cd : Finset (Fin C)} (hOne : ∀ j ∉ Cd, P j = 1) :
    configSubFeasibleSet A B P (Finset.univ \ Cd) = hardFeasibleSet A B (Finset.univ \ Cd) :=
  configSubFeasibleSet_eq_hardFeasibleSet_of_eq_one A B fun j hj ↦ hOne j (Finset.mem_sdiff.mp hj).2

/-- Global minimizer predicate for `primalCost H F` over `configSubFeasibleSet A B P Cc`. -/
def IsConfigSubMinimizer {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) (Cc : Finset (Fin C)) (uStar : Fin m → ℝ) :
    Prop := uStar ∈ configSubFeasibleSet A B P Cc ∧
      ∀ u ∈ configSubFeasibleSet A B P Cc, primalCost H F uStar ≤ primalCost H F u
lemma isConfigSubMinimizer_def {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) (Cc : Finset (Fin C)) (uStar : Fin m → ℝ) :
    IsConfigSubMinimizer H F A B P Cc uStar = (uStar ∈ configSubFeasibleSet A B P Cc ∧
      ∀ u ∈ configSubFeasibleSet A B P Cc, primalCost H F uStar ≤ primalCost H F u) := rfl
@[simp, grind =] lemma isConfigSubMinimizer_iff {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ} {B P : Fin C → ℝ} {Cc : Finset (Fin C)}
    {uStar : Fin m → ℝ} : IsConfigSubMinimizer H F A B P Cc uStar ↔
      uStar ∈ configSubFeasibleSet A B P Cc ∧
        ∀ u ∈ configSubFeasibleSet A B P Cc, primalCost H F uStar ≤ primalCost H F u := Iff.rfl

/-- Bridge between `IsConfigSubMinimizer` and `IsPrimalMinimizer` on the `Cc`-column submatrix. -/
theorem isConfigSubMinimizer_iff_isPrimalMinimizer_submatrix {m C : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B P : Fin C → ℝ} {Cc : Finset (Fin C)} {uStar : Fin m → ℝ} :
    IsConfigSubMinimizer H F A B P Cc uStar ↔
      IsPrimalMinimizer H F ((A * signMatrix P).submatrix id (Cc.orderEmbOfFin rfl))
        (fun k ↦ (signMatrix P *ᵥ B) (Cc.orderEmbOfFin rfl k)) uStar := by
  rw [isConfigSubMinimizer_iff, isPrimalMinimizer_iff,
    configSubFeasibleSet_eq_primalFeasibleSet_submatrix]; simp only [mem_primalFeasibleSet_iff]

/-- Uniqueness of `IsConfigSubMinimizer` for positive definite `H`. -/
theorem eq_of_isConfigSubMinimizer {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} {F : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B P : Fin C → ℝ} {Cc : Finset (Fin C)} {u₁ u₂ : Fin m → ℝ}
    (hH : H.PosDef) (h₁ : IsConfigSubMinimizer H F A B P Cc u₁)
    (h₂ : IsConfigSubMinimizer H F A B P Cc u₂) : u₁ = u₂ :=
  eq_of_isPrimalMinimizer hH (isConfigSubMinimizer_iff_isPrimalMinimizer_submatrix.mp h₁)
    (isConfigSubMinimizer_iff_isPrimalMinimizer_submatrix.mp h₂)

/-- Existence and uniqueness of `IsConfigSubMinimizer` under `H.PosDef` and nonemptiness. -/
theorem existsUnique_isConfigSubMinimizer {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B P : Fin C → ℝ) (Cc : Finset (Fin C))
    (hNe : (configSubFeasibleSet A B P Cc).Nonempty) :
    ∃! uStar, IsConfigSubMinimizer H F A B P Cc uStar := by
  simp_rw [isConfigSubMinimizer_iff_isPrimalMinimizer_submatrix]
  exact existsUnique_isPrimalMinimizer hH F _ _
    (configSubFeasibleSet_eq_primalFeasibleSet_submatrix A B P Cc ▸ hNe)

/-- Global minimizer predicate for the original QP with constraint subset `Cd` dropped from
`(A, B)`, minimizing `primalCost H F` over `hardFeasibleSet A B (Finset.univ \ Cd)`. -/
def IsDroppedPrimalMinimizer {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (Cd : Finset (Fin C)) (uStar : Fin m → ℝ) :
    Prop := uStar ∈ hardFeasibleSet A B (Finset.univ \ Cd) ∧
      ∀ u ∈ hardFeasibleSet A B (Finset.univ \ Cd), primalCost H F uStar ≤ primalCost H F u
lemma isDroppedPrimalMinimizer_def {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (Cd : Finset (Fin C)) (uStar : Fin m → ℝ) :
    IsDroppedPrimalMinimizer H F A B Cd uStar = (uStar ∈ hardFeasibleSet A B (Finset.univ \ Cd) ∧
      ∀ u ∈ hardFeasibleSet A B (Finset.univ \ Cd), primalCost H F uStar ≤ primalCost H F u) := rfl
@[simp, grind =] lemma isDroppedPrimalMinimizer_iff {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Cd : Finset (Fin C)}
    {uStar : Fin m → ℝ} : IsDroppedPrimalMinimizer H F A B Cd uStar ↔
      uStar ∈ hardFeasibleSet A B (Finset.univ \ Cd) ∧
        ∀ u ∈ hardFeasibleSet A B (Finset.univ \ Cd), primalCost H F uStar ≤ primalCost H F u :=
  Iff.rfl

/-- Equivalence between `IsDroppedPrimalMinimizer` and `IsPrimalMinimizer` on retained columns. -/
theorem isDroppedPrimalMinimizer_iff_isPrimalMinimizer_submatrix {m C : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ}
    {Cd : Finset (Fin C)} {uStar : Fin m → ℝ} : IsDroppedPrimalMinimizer H F A B Cd uStar ↔
      IsPrimalMinimizer H F (A.submatrix id ((Finset.univ \ Cd).orderEmbOfFin rfl))
        (fun k ↦ B ((Finset.univ \ Cd).orderEmbOfFin rfl k)) uStar := by
  rw [isDroppedPrimalMinimizer_iff, isPrimalMinimizer_iff,
    hardFeasibleSet_eq_primalFeasibleSet_submatrix]; simp only [mem_primalFeasibleSet_iff]

/-- Uniqueness of `IsDroppedPrimalMinimizer` for positive definite `H`. -/
theorem eq_of_isDroppedPrimalMinimizer {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} {F : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Cd : Finset (Fin C)} {u₁ u₂ : Fin m → ℝ}
    (hH : H.PosDef) (h₁ : IsDroppedPrimalMinimizer H F A B Cd u₁)
    (h₂ : IsDroppedPrimalMinimizer H F A B Cd u₂) : u₁ = u₂ :=
  eq_of_isPrimalMinimizer hH (isDroppedPrimalMinimizer_iff_isPrimalMinimizer_submatrix.mp h₁)
    (isDroppedPrimalMinimizer_iff_isPrimalMinimizer_submatrix.mp h₂)

/-- Existence and uniqueness of `IsDroppedPrimalMinimizer` under `H.PosDef` and nonemptiness. -/
theorem existsUnique_isDroppedPrimalMinimizer {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (Cd : Finset (Fin C)) (hNe : (hardFeasibleSet A B (Finset.univ \ Cd)).Nonempty) :
    ∃! uStar, IsDroppedPrimalMinimizer H F A B Cd uStar := by
  simp_rw [isDroppedPrimalMinimizer_iff_isPrimalMinimizer_submatrix]
  exact existsUnique_isPrimalMinimizer hH F _ _
    (hardFeasibleSet_eq_primalFeasibleSet_submatrix A B _ ▸ hNe)

/-- When `P = 1` outside `Cd`, `IsConfigSubMinimizer` on `univ \ Cd` matches
`IsDroppedPrimalMinimizer`. -/
theorem isConfigSubMinimizer_sdiff_iff_isDroppedPrimalMinimizer {m C : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B P : Fin C → ℝ} {Cd : Finset (Fin C)} (hOne : ∀ j ∉ Cd, P j = 1) {uStar : Fin m → ℝ} :
    IsConfigSubMinimizer H F A B P (Finset.univ \ Cd) uStar ↔
      IsDroppedPrimalMinimizer H F A B Cd uStar := by
  rw [isConfigSubMinimizer_iff, isDroppedPrimalMinimizer_iff,
    configSubFeasibleSet_sdiff_eq_hardFeasibleSet A B hOne]

private lemma mem_configFeasibleSet_iff_mem_sub_and_ge {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B PFeas : Fin C → ℝ} {Cd : Finset (Fin C)} (hNeg : ∀ j ∈ Cd, PFeas j = -1)
    {u : Fin m → ℝ} : u ∈ configFeasibleSet A B PFeas ↔
      u ∈ configSubFeasibleSet A B PFeas (Finset.univ \ Cd) ∧ ∀ j ∈ Cd, B j ≤ (Aᵀ *ᵥ u) j := by
  rw [mem_configFeasibleSet_iff, isConfigPointFeasible_iff_mul_le, mem_configSubFeasibleSet_iff]
  simp only [signMatrix_mulVec_apply]
  refine ⟨fun h ↦ ⟨fun j _ ↦ h j, fun j hj ↦ ?_⟩, fun ⟨hSub, hCd⟩ j ↦ ?_⟩
  · have hle := h j; rw [hNeg j hj] at hle; linarith
  · by_cases hj : j ∈ Cd
    · rw [hNeg j hj]; linarith [hCd j hj]
    · exact hSub j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)

/-- **Necessary and sufficient dropped-constraint minimizer criterion (subproblem form)**: under
`H.PosDef`, `IsConfigFeasible A B PFeas`, and `PFeas j = -1` on `Cd`, unique minimizers `uMod, uSub`
exist and satisfy `uMod = uSub ↔ ∀ j ∈ Cd, B j ≤ (Aᵀ *ᵥ uSub) j`. -/
theorem isConfigMinimizer_eq_subMinimizer_iff {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) {A : Matrix (Fin m) (Fin C) ℝ} {B PFeas : Fin C → ℝ}
    (hFeas : IsConfigFeasible A B PFeas) {Cd : Finset (Fin C)} (hNeg : ∀ j ∈ Cd, PFeas j = -1) :
    (∃! uMod, IsConfigMinimizer H F A B PFeas uMod) ∧
    (∃! uSub, IsConfigSubMinimizer H F A B PFeas (Finset.univ \ Cd) uSub) ∧
    ∀ uMod uSub, IsConfigMinimizer H F A B PFeas uMod →
      IsConfigSubMinimizer H F A B PFeas (Finset.univ \ Cd) uSub →
      ((uMod = uSub ↔ ∀ j ∈ Cd, B j ≤ (Aᵀ *ᵥ uSub) j) ∧
        (uMod = uSub ↔ IsConfigMinimizer H F A B PFeas uSub)) := by
  have hSubNe := hFeas.mono (configFeasibleSet_subset_configSubFeasibleSet A B PFeas
    (Finset.univ \ Cd))
  refine ⟨existsUnique_isConfigMinimizer hH F A B hFeas,
    existsUnique_isConfigSubMinimizer hH F A B PFeas (Finset.univ \ Cd) hSubNe,
    fun uMod uSub huMod huSub ↦ ?_⟩
  have hSubOpt : IsConfigMinimizer H F A B PFeas uSub ↔ ∀ j ∈ Cd, B j ≤ (Aᵀ *ᵥ uSub) j := by
    rw [isConfigMinimizer_iff_mem_configFeasibleSet, mem_configFeasibleSet_iff_mem_sub_and_ge hNeg]
    exact ⟨fun h ↦ h.1.2, fun hGe ↦ ⟨⟨huSub.1, hGe⟩, fun u hu ↦
      huSub.2 u (configFeasibleSet_subset_configSubFeasibleSet A B PFeas _ hu)⟩⟩
  have hEqOpt : uMod = uSub ↔ IsConfigMinimizer H F A B PFeas uSub :=
    ⟨fun hEq ↦ hEq ▸ huMod, fun huSubMod ↦ eq_of_isConfigMinimizer hH huMod huSubMod⟩
  exact ⟨hEqOpt.trans hSubOpt, hEqOpt⟩

/-- **Necessary and sufficient dropped-constraint minimizer criterion (dropped original QP form)**:
when `PFeas j = -1` on `Cd` and `PFeas j = 1` outside `Cd`, unique minimizers `uMod, uDrop` exist
and satisfy `uMod = uDrop ↔ ∀ j ∈ Cd, B j ≤ (Aᵀ *ᵥ uDrop) j`. -/
theorem isConfigMinimizer_eq_droppedMinimizer_iff {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) {A : Matrix (Fin m) (Fin C) ℝ} {B PFeas : Fin C → ℝ}
    (hFeas : IsConfigFeasible A B PFeas) {Cd : Finset (Fin C)} (hNeg : ∀ j ∈ Cd, PFeas j = -1)
    (hPos : ∀ j ∉ Cd, PFeas j = 1) :
    (∃! uMod, IsConfigMinimizer H F A B PFeas uMod) ∧
    (∃! uDrop, IsDroppedPrimalMinimizer H F A B Cd uDrop) ∧
    ∀ uMod uDrop, IsConfigMinimizer H F A B PFeas uMod →
      IsDroppedPrimalMinimizer H F A B Cd uDrop →
      ((uMod = uDrop ↔ ∀ j ∈ Cd, B j ≤ (Aᵀ *ᵥ uDrop) j) ∧
        (uMod = uDrop ↔ IsConfigMinimizer H F A B PFeas uDrop)) := by
  obtain ⟨huModEx, huSubEx, hEquiv⟩ := isConfigMinimizer_eq_subMinimizer_iff hH F hFeas hNeg
  have hDropEx : ∃! uDrop, IsDroppedPrimalMinimizer H F A B Cd uDrop := by
    simp_rw [← isConfigSubMinimizer_sdiff_iff_isDroppedPrimalMinimizer hPos]; exact huSubEx
  exact ⟨huModEx, hDropEx, fun uMod uDrop huMod huDrop ↦ hEquiv uMod uDrop huMod
    ((isConfigSubMinimizer_sdiff_iff_isDroppedPrimalMinimizer hPos).mpr huDrop)⟩

/-- **Single-constraint flip polyhedron equality**: if `PInf` is infeasible and `PFeas` flips a
single active index `j₀` (`PInf j₀ = 1`, `PFeas j₀ = -1`, `∀ j ≠ j₀, PFeas j = PInf j`), then
`configFeasibleSet A B PFeas = configSubFeasibleSet A B PFeas (Finset.univ \ {j₀})`. -/
theorem configFeasibleSet_eq_of_card_diff_eq_one {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) {PFeas PInf : Fin C → ℝ} {j₀ : Fin C}
    (hInfeas : ¬ IsConfigFeasible A B PInf) (hFeas_j₀ : PFeas j₀ = -1)
    (hInf_j₀ : PInf j₀ = 1) (hEq : ∀ j ≠ j₀, PFeas j = PInf j) :
    configFeasibleSet A B PFeas = configSubFeasibleSet A B PFeas (Finset.univ \ {j₀}) := by
  refine Set.Subset.antisymm
    (configFeasibleSet_subset_configSubFeasibleSet A B PFeas _) fun u hu ↦ ?_
  have hNeg : ∀ j ∈ ({j₀} : Finset (Fin C)), PFeas j = -1 :=
    fun j hj ↦ Finset.mem_singleton.mp hj ▸ hFeas_j₀
  rw [mem_configFeasibleSet_iff_mem_sub_and_ge hNeg]; refine ⟨hu, fun j hj ↦ ?_⟩
  rw [Finset.mem_singleton.mp hj]; by_contra hlt; push Not at hlt; apply hInfeas
  refine ⟨u, isConfigPointFeasible_iff_mul_le.mpr fun k ↦ ?_⟩
  by_cases hkj₀ : k = j₀
  · rw [hkj₀, hInf_j₀, one_mul, one_mul]; exact hlt.le
  · have hle := mem_configSubFeasibleSet_iff.mp hu k
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, Finset.notMem_singleton.mpr hkj₀⟩)
    rwa [signMatrix_mulVec_apply, signMatrix_mulVec_apply, hEq k hkj₀] at hle

/-- **Single-constraint flip minimizer equivalence**: under `H.PosDef`, if `PFeas` is feasible,
`PInf` is infeasible, and `PFeas, PInf` differ at `j₀` (`PFeas j₀ = -1`, `PInf j₀ = 1`), then
`IsConfigMinimizer` and `IsConfigSubMinimizer` on `Finset.univ \ {j₀}` share a unique minimizer. -/
theorem same_minimizer_of_card_diff_eq_one {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) {A : Matrix (Fin m) (Fin C) ℝ} {B PFeas PInf : Fin C → ℝ}
    {j₀ : Fin C} (hFeas : IsConfigFeasible A B PFeas) (hInfeas : ¬ IsConfigFeasible A B PInf)
    (hFeas_j₀ : PFeas j₀ = -1) (hInf_j₀ : PInf j₀ = 1) (hEq : ∀ j ≠ j₀, PFeas j = PInf j) :
    (∃! uStar, IsConfigMinimizer H F A B PFeas uStar) ∧
      ∀ uStar, IsConfigMinimizer H F A B PFeas uStar ↔
        IsConfigSubMinimizer H F A B PFeas (Finset.univ \ {j₀}) uStar :=
  ⟨existsUnique_isConfigMinimizer hH F A B hFeas, fun _ ↦ by
    rw [isConfigMinimizer_iff_mem_configFeasibleSet, isConfigSubMinimizer_iff,
      configFeasibleSet_eq_of_card_diff_eq_one A B hInfeas hFeas_j₀ hInf_j₀ hEq]⟩

/-- **Single-constraint drop from the all-ones configuration**: when `fun _ ↦ 1` is infeasible and
`flipConfig (fun _ ↦ 1) j₀` is feasible, `configFeasibleSet` equals
`hardFeasibleSet A B (Finset.univ \ {j₀})` and `IsConfigMinimizer` matches
`IsDroppedPrimalMinimizer` on `{j₀}`. -/
theorem same_droppedMinimizer_of_singleton {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {j₀ : Fin C}
    (hFeas : IsConfigFeasible A B (flipConfig (fun _ ↦ 1) j₀))
    (hInfeas : ¬ IsConfigFeasible A B (fun _ ↦ 1)) :
    configFeasibleSet A B (flipConfig (fun _ ↦ 1) j₀) =
      hardFeasibleSet A B (Finset.univ \ {j₀}) ∧
    (∃! uStar, IsConfigMinimizer H F A B (flipConfig (fun _ ↦ 1) j₀) uStar) ∧
    ∀ uStar, IsConfigMinimizer H F A B (flipConfig (fun _ ↦ 1) j₀) uStar ↔
      IsDroppedPrimalMinimizer H F A B {j₀} uStar := by
  have hFeas_j₀ : flipConfig (fun _ : Fin C ↦ (1 : ℝ)) j₀ j₀ = -1 := by simp
  have hEq : ∀ j ≠ j₀, flipConfig (fun _ : Fin C ↦ (1 : ℝ)) j₀ j = 1 :=
    fun j hj ↦ flipConfig_apply_ne _ hj
  have hPos : ∀ j ∉ ({j₀} : Finset (Fin C)), flipConfig (fun _ : Fin C ↦ (1 : ℝ)) j₀ j = 1 :=
    fun j hj ↦ hEq j (Finset.notMem_singleton.mp hj)
  have hSetEq : configFeasibleSet A B (flipConfig (fun _ ↦ 1) j₀) =
      hardFeasibleSet A B (Finset.univ \ {j₀}) := by
    rw [configFeasibleSet_eq_of_card_diff_eq_one A B hInfeas hFeas_j₀ rfl hEq,
      configSubFeasibleSet_sdiff_eq_hardFeasibleSet A B hPos]
  obtain ⟨hUnique, hIff⟩ := same_minimizer_of_card_diff_eq_one hH F hFeas hInfeas hFeas_j₀ rfl hEq
  exact ⟨hSetEq, hUnique, fun uStar ↦ (hIff uStar).trans
    (isConfigSubMinimizer_sdiff_iff_isDroppedPrimalMinimizer hPos)⟩

/-- **Minimal-restoration polyhedron equality**: if `PFeas j = -1` on `Cd` and restoring any single
`j ∈ Cd` to `+1` on top of `Finset.univ \ Cd` is infeasible, then `configFeasibleSet A B PFeas`
equals `configSubFeasibleSet A B PFeas (Finset.univ \ Cd)`. -/
theorem configFeasibleSet_eq_of_forall_flip_infeasible {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) {PFeas : Fin C → ℝ} {Cd : Finset (Fin C)} (hNeg : ∀ j ∈ Cd, PFeas j = -1)
    (hMinRest : ∀ j ∈ Cd,
      ¬ (configSubFeasibleSet A B (flipConfig PFeas j) (insert j (Finset.univ \ Cd))).Nonempty) :
    configFeasibleSet A B PFeas = configSubFeasibleSet A B PFeas (Finset.univ \ Cd) := by
  refine Set.Subset.antisymm
    (configFeasibleSet_subset_configSubFeasibleSet A B PFeas _) fun u hu ↦ ?_
  rw [mem_configFeasibleSet_iff_mem_sub_and_ge hNeg]; refine ⟨hu, fun j hj ↦ ?_⟩
  by_contra hlt; push Not at hlt; apply hMinRest j hj
  refine ⟨u, mem_configSubFeasibleSet_iff.mpr fun k hk ↦ ?_⟩
  rw [signMatrix_mulVec_apply, signMatrix_mulVec_apply]
  by_cases hkj : k = j
  · subst hkj; rw [flipConfig_apply_same, hNeg k hj, neg_neg, one_mul, one_mul]; exact hlt.le
  · have hle := mem_configSubFeasibleSet_iff.mp hu k ((Finset.mem_insert.mp hk).resolve_left hkj)
    rw [signMatrix_mulVec_apply, signMatrix_mulVec_apply] at hle
    rwa [flipConfig_apply_ne PFeas hkj]

/-- **Minimal-restoration minimizer equivalence**: under `H.PosDef`, if `PFeas` is feasible,
`PFeas j = -1` on `Cd`, and restoring any single `j ∈ Cd` on `Finset.univ \ Cd` is infeasible, then
`IsConfigMinimizer` and `IsConfigSubMinimizer` on `Finset.univ \ Cd` share a unique minimizer. -/
theorem same_minimizer_of_forall_flip_infeasible {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) {A : Matrix (Fin m) (Fin C) ℝ} {B PFeas : Fin C → ℝ}
    (hFeas : IsConfigFeasible A B PFeas) {Cd : Finset (Fin C)} (hNeg : ∀ j ∈ Cd, PFeas j = -1)
    (hMinRest : ∀ j ∈ Cd,
      ¬ (configSubFeasibleSet A B (flipConfig PFeas j) (insert j (Finset.univ \ Cd))).Nonempty) :
    (∃! uStar, IsConfigMinimizer H F A B PFeas uStar) ∧
      ∀ uStar, IsConfigMinimizer H F A B PFeas uStar ↔
        IsConfigSubMinimizer H F A B PFeas (Finset.univ \ Cd) uStar :=
  ⟨existsUnique_isConfigMinimizer hH F A B hFeas, fun _ ↦ by
    rw [isConfigMinimizer_iff_mem_configFeasibleSet, isConfigSubMinimizer_iff,
      configFeasibleSet_eq_of_forall_flip_infeasible A B hNeg hMinRest]⟩

/-- **Inclusion-maximal feasible active set equivalence**: for any inclusion-maximal feasible
active set `S` (`(hardFeasibleSet A B S).Nonempty` and
`∀ j ∉ S, ¬ (hardFeasibleSet A B (insert j S)).Nonempty`),
`configFeasibleSet A B (configOfActiveSet S) = hardFeasibleSet A B S` and under `H.PosDef` its
unique minimizer matches `IsDroppedPrimalMinimizer H F A B (Finset.univ \ S)`. -/
theorem same_droppedMinimizer_of_maximal_activeSet {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ}
    {S : Finset (Fin C)} (hS_ne : (hardFeasibleSet A B S).Nonempty)
    (hMax : ∀ j ∉ S, ¬ (hardFeasibleSet A B (insert j S)).Nonempty) :
    configFeasibleSet A B (configOfActiveSet S) = hardFeasibleSet A B S ∧
    IsConfigFeasible A B (configOfActiveSet S) ∧
    (∃! uStar, IsConfigMinimizer H F A B (configOfActiveSet S) uStar) ∧
    ∀ uStar, IsConfigMinimizer H F A B (configOfActiveSet S) uStar ↔
      IsDroppedPrimalMinimizer H F A B (Finset.univ \ S) uStar := by
  let Cd : Finset (Fin C) := Finset.univ \ S
  have hCompl : Finset.univ \ Cd = S := Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
  have hNeg : ∀ j ∈ Cd, configOfActiveSet S j = -1 :=
    fun j hj ↦ configOfActiveSet_apply_of_notMem (Finset.mem_sdiff.mp hj).2
  have hPos : ∀ j ∉ Cd, configOfActiveSet S j = 1 := fun j hj ↦
    configOfActiveSet_apply_of_mem (hCompl ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
  have hMinRest : ∀ j ∈ Cd, ¬ (configSubFeasibleSet A B (flipConfig (configOfActiveSet S) j)
      (insert j (Finset.univ \ Cd))).Nonempty := fun j hj ↦ by
    have hjNotS : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have hOneIns : ∀ k ∈ insert j S, flipConfig (configOfActiveSet S) j k = 1 := fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hkS
      · rw [flipConfig_apply_same, configOfActiveSet_apply_of_notMem hjNotS]; norm_num
      · have hkj : k ≠ j := by rintro rfl; exact hjNotS hkS
        rw [flipConfig_apply_ne _ hkj, configOfActiveSet_apply_of_mem hkS]
    rw [hCompl, configSubFeasibleSet_eq_hardFeasibleSet_of_eq_one A B hOneIns]
    exact hMax j hjNotS
  have hSetEq : configFeasibleSet A B (configOfActiveSet S) = hardFeasibleSet A B S := by
    rw [configFeasibleSet_eq_of_forall_flip_infeasible A B hNeg hMinRest,
      configSubFeasibleSet_sdiff_eq_hardFeasibleSet A B hPos, hCompl]
  have hFeas : IsConfigFeasible A B (configOfActiveSet S) :=
    isConfigFeasible_iff.mpr (hSetEq ▸ hS_ne)
  obtain ⟨hUnique, hIff⟩ := same_minimizer_of_forall_flip_infeasible hH F hFeas hNeg hMinRest
  exact ⟨hSetEq, hFeas, hUnique, fun uStar ↦ (hIff uStar).trans
    (isConfigSubMinimizer_sdiff_iff_isDroppedPrimalMinimizer hPos)⟩

/-! ### Compiling Counterexamples for Multi-Constraint Drops and Negative Common Signs -/

private def ceMatA : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ match j with | 0 => -1 | 1 => 1 | 2 => 1
private def multiDropRhsB : Fin 3 → ℝ | 0 => 0 | 1 => -1 | 2 => 1
private def negCommonRhsB : Fin 3 → ℝ | 0 => 0 | 1 => 1 | 2 => 0

private lemma primalCost_one_zero_fin_one (u : Fin 1 → ℝ) :
    primalCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 u = u 0 * u 0 := by
  rw [primalCost_def, one_mulVec, zero_dotProduct, add_zero]; simp [dotProduct]

private lemma isDroppedPrimalMinimizer_zero_of_mem {B : Fin 3 → ℝ} {Cd : Finset (Fin 3)}
    (h0 : (0 : Fin 1 → ℝ) ∈ hardFeasibleSet ceMatA B (Finset.univ \ Cd)) :
    IsDroppedPrimalMinimizer 1 0 ceMatA B Cd 0 := isDroppedPrimalMinimizer_iff.mpr ⟨h0, fun u _ ↦ by
  rw [primalCost_one_zero_fin_one, primalCost_one_zero_fin_one]; simpa using mul_self_nonneg (u 0)⟩

private lemma isConfigMinimizer_one_of_lower {B P : Fin 3 → ℝ}
    (hFeas1 : IsConfigPointFeasible ceMatA B P (fun _ ↦ 1))
    (hLower : ∀ u : Fin 1 → ℝ, IsConfigPointFeasible ceMatA B P u → 1 ≤ u 0) :
    IsConfigMinimizer 1 0 ceMatA B P (fun _ ↦ 1) := isConfigMinimizer_iff.mpr ⟨hFeas1, fun u hu ↦ by
  have hu1 := hLower u hu; rw [primalCost_one_zero_fin_one, primalCost_one_zero_fin_one]
  change (1 : ℝ) * 1 ≤ u 0 * u 0; nlinarith⟩

/-- **Multi-constraint drop counterexample (`|Cd| = 2`)**: on `m = 1, C = 3` (`H = 1`, `F = 0`,
`Ch = {0}`, `Cs = {1, 2}`), infeasible `PInf = fun _ ↦ 1` and feasible `Ch`-admissible `PFeas`
differing on `Cd = {1, 2} ⊆ Cs` yield distinct unique minimizers `uDrop = 0` and `uMod = 1`. -/
theorem exists_counterexample_lemma1_multi_drop :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Fin 1 → ℝ := 0
    H.PosDef ∧ ∃ (A : Matrix (Fin 1) (Fin 3) ℝ) (B PInf PFeas : Fin 3 → ℝ)
      (Ch Cs Cd : Finset (Fin 3)) (uDrop uMod : Fin 1 → ℝ),
      Disjoint Ch Cs ∧ Ch ∪ Cs = Finset.univ ∧ (hardFeasibleSet A B Ch).Nonempty ∧
      PInf = (fun _ ↦ 1) ∧ IsHardAdmissible Ch PInf ∧ ¬ IsConfigFeasible A B PInf ∧
      IsHardAdmissible Ch PFeas ∧ IsConfigFeasible A B PFeas ∧ Cd ⊆ Cs ∧ Cd.card = 2 ∧
      (∀ j ∈ Cd, PFeas j = -1 ∧ PInf j = 1) ∧ (∀ j ∉ Cd, PFeas j = PInf j) ∧
      IsDroppedPrimalMinimizer H F A B Cd uDrop ∧
      (∀ u, IsDroppedPrimalMinimizer H F A B Cd u → u = uDrop) ∧
      IsConfigMinimizer H F A B PFeas uMod ∧
      (∀ u, IsConfigMinimizer H F A B PFeas u → u = uMod) ∧ uDrop ≠ uMod := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1; let F : Fin 1 → ℝ := 0
  let Ch : Finset (Fin 3) := {0}; let Cs : Finset (Fin 3) := {1, 2}
  let PInf : Fin 3 → ℝ := fun _ ↦ 1; let PFeas : Fin 3 → ℝ := configOfActiveSet {0}
  let uDrop : Fin 1 → ℝ := 0; let uMod : Fin 1 → ℝ := fun _ ↦ 1
  have hH : H.PosDef := Matrix.PosDef.one
  have huDrop : IsDroppedPrimalMinimizer H F ceMatA multiDropRhsB Cs uDrop :=
    isDroppedPrimalMinimizer_zero_of_mem <| mem_hardFeasibleSet_iff.mpr fun j hj ↦ by
      fin_cases j <;> [simp [ceMatA, multiDropRhsB];
        exact False.elim ((Finset.mem_sdiff.mp hj).2 (by decide));
        exact False.elim ((Finset.mem_sdiff.mp hj).2 (by decide))]
  have hFeas1 : IsConfigPointFeasible ceMatA multiDropRhsB PFeas uMod :=
    isConfigPointFeasible_iff_mul_le.mpr fun j ↦ by
      fin_cases j <;> simp [PFeas, uMod, ceMatA, multiDropRhsB, mulVec, dotProduct]
  have huMod : IsConfigMinimizer H F ceMatA multiDropRhsB PFeas uMod :=
    isConfigMinimizer_one_of_lower hFeas1 fun u hu ↦ by
      have h2 := (isConfigPointFeasible_iff_mul_le.mp hu) 2
      simp only [PFeas, configOfActiveSet_apply, ceMatA, multiDropRhsB, mulVec, dotProduct,
        Fintype.sum_unique, transpose_apply, Matrix.of_apply] at h2
      norm_num at h2; linarith
  refine ⟨hH, ceMatA, multiDropRhsB, PInf, PFeas, Ch, Cs, Cs, uDrop, uMod,
    by decide, by decide, ⟨0, mem_hardFeasibleSet_iff.mpr fun j hj ↦ by
      rw [Finset.mem_singleton.mp hj]; simp [ceMatA, multiDropRhsB]⟩,
    rfl, isHardAdmissible_one Ch, ?_, isHardAdmissible_configOfActiveSet_iff.mpr Subset.rfl,
    ⟨uMod, hFeas1⟩, Subset.rfl, by decide, ?_, ?_, huDrop,
    fun _ hu ↦ eq_of_isDroppedPrimalMinimizer hH hu huDrop, huMod,
    fun _ hu ↦ eq_of_isConfigMinimizer hH hu huMod, fun hEq ↦ by
      have h0 := congr_fun hEq 0; norm_num [uDrop, uMod] at h0⟩
  · rintro ⟨u, hu⟩; rw [mem_configFeasibleSet_iff] at hu; dsimp only [PInf] at hu
    rw [isConfigPointFeasible_one_iff, isPrimalFeasible_iff] at hu
    have h0 := hu 0; have h1 := hu 1
    simp only [ceMatA, multiDropRhsB, mulVec, dotProduct, Fintype.sum_unique,
      transpose_apply, Matrix.of_apply] at h0 h1; linarith
  · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj2
    · simp [PFeas, PInf]
    · rw [Finset.mem_singleton.mp hj2]; simp [PFeas, PInf]
  · intro j hj; fin_cases j <;> [simp [PFeas, PInf]; exact False.elim (hj (by decide));
      exact False.elim (hj (by decide))]

/-- **Negative-common-sign counterexample (`|Cd| = 1`)**: on `m = 1, C = 3` (`H = 1`, `F = 0`,
`Ch = {0}`, `Cs = {1, 2}`, `Cd = {2}`), when infeasible `PInf` and feasible `PFeas` share
`PInf 1 = PFeas 1 = -1`, `IsConfigMinimizer` matches `IsConfigSubMinimizer` at `uMod = 1` whereas
`IsDroppedPrimalMinimizer` on unsigned `(A, B)` has unique minimizer `uDrop = 0 ≠ uMod`. -/
theorem exists_counterexample_lemma1_neg_common :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Fin 1 → ℝ := 0
    H.PosDef ∧ ∃ (A : Matrix (Fin 1) (Fin 3) ℝ) (B PInf PFeas : Fin 3 → ℝ)
      (Ch Cs Cd : Finset (Fin 3)) (uDrop uMod : Fin 1 → ℝ),
      Disjoint Ch Cs ∧ Ch ∪ Cs = Finset.univ ∧ (hardFeasibleSet A B Ch).Nonempty ∧
      IsHardAdmissible Ch PInf ∧ ¬ IsConfigFeasible A B PInf ∧
      IsHardAdmissible Ch PFeas ∧ IsConfigFeasible A B PFeas ∧ Cd ⊆ Cs ∧ Cd.card = 1 ∧
      (∀ j ∈ Cd, PFeas j = -1 ∧ PInf j = 1) ∧ (∀ j ∉ Cd, PFeas j = PInf j) ∧
      (∃ j ∈ Finset.univ \ Cd, PFeas j = -1 ∧ PInf j = -1) ∧
      IsDroppedPrimalMinimizer H F A B Cd uDrop ∧
      (∀ u, IsDroppedPrimalMinimizer H F A B Cd u → u = uDrop) ∧
      IsConfigMinimizer H F A B PFeas uMod ∧
      (∀ u, IsConfigMinimizer H F A B PFeas u → u = uMod) ∧
      IsConfigSubMinimizer H F A B PFeas (Finset.univ \ Cd) uMod ∧ uDrop ≠ uMod := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1; let F : Fin 1 → ℝ := 0
  let Ch : Finset (Fin 3) := {0}; let Cs : Finset (Fin 3) := {1, 2}; let Cd : Finset (Fin 3) := {2}
  let PInf : Fin 3 → ℝ := configOfActiveSet {0, 2}; let PFeas : Fin 3 → ℝ := configOfActiveSet {0}
  let uDrop : Fin 1 → ℝ := 0; let uMod : Fin 1 → ℝ := fun _ ↦ 1
  have hH : H.PosDef := Matrix.PosDef.one
  have hInfeas : ¬ IsConfigFeasible ceMatA negCommonRhsB PInf := by
    rintro ⟨u, hu⟩
    have h1 := (isConfigPointFeasible_iff_mul_le.mp hu) 1
    have h2 := (isConfigPointFeasible_iff_mul_le.mp hu) 2
    simp only [PInf, configOfActiveSet_apply, ceMatA, negCommonRhsB, mulVec, dotProduct,
      Fintype.sum_unique, transpose_apply, Matrix.of_apply] at h1 h2
    norm_num at h1 h2; linarith
  have huDrop : IsDroppedPrimalMinimizer H F ceMatA negCommonRhsB Cd uDrop :=
    isDroppedPrimalMinimizer_zero_of_mem <| mem_hardFeasibleSet_iff.mpr fun j _ ↦ by
      fin_cases j <;> simp [ceMatA, negCommonRhsB]
  have hFeas1 : IsConfigPointFeasible ceMatA negCommonRhsB PFeas uMod :=
    isConfigPointFeasible_iff_mul_le.mpr fun j ↦ by
      fin_cases j <;> simp [PFeas, uMod, ceMatA, negCommonRhsB, mulVec, dotProduct]
  have huMod : IsConfigMinimizer H F ceMatA negCommonRhsB PFeas uMod :=
    isConfigMinimizer_one_of_lower hFeas1 fun u hu ↦ by
      have h1 := (isConfigPointFeasible_iff_mul_le.mp hu) 1
      simp only [PFeas, configOfActiveSet_apply, ceMatA, negCommonRhsB, mulVec, dotProduct,
        Fintype.sum_unique, transpose_apply, Matrix.of_apply] at h1
      norm_num at h1; linarith
  have hEq : ∀ j ≠ (2 : Fin 3), PFeas j = PInf j := fun j hj ↦ by
    fin_cases j <;> [simp [PFeas, PInf]; simp [PFeas, PInf]; exact False.elim (hj rfl)]
  have huSub : IsConfigSubMinimizer H F ceMatA negCommonRhsB PFeas (Finset.univ \ Cd) uMod :=
    ((same_minimizer_of_card_diff_eq_one hH F ⟨uMod, hFeas1⟩ hInfeas (by simp [PFeas])
      (by simp [PInf]) hEq).2 uMod).mp huMod
  refine ⟨hH, ceMatA, negCommonRhsB, PInf, PFeas, Ch, Cs, Cd, uDrop, uMod,
    by decide, by decide, ⟨0, mem_hardFeasibleSet_iff.mpr fun j hj ↦ by
      rw [Finset.mem_singleton.mp hj]; simp [ceMatA, negCommonRhsB]⟩,
    isHardAdmissible_configOfActiveSet_iff.mpr (by decide), hInfeas,
    isHardAdmissible_configOfActiveSet_iff.mpr Subset.rfl, ⟨uMod, hFeas1⟩, by decide, by decide,
    fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp [PFeas, PInf],
    fun j hj ↦ hEq j (Finset.notMem_singleton.mp hj), ⟨1, by decide, by simp [PFeas],
    by simp [PInf]⟩, huDrop, fun _ hu ↦ eq_of_isDroppedPrimalMinimizer hH hu huDrop, huMod,
    fun _ hu ↦ eq_of_isConfigMinimizer hH hu huMod, huSub, fun hEq0 ↦ by
      have h0 := congr_fun hEq0 0; norm_num [uDrop, uMod] at h0⟩

end DroppedConstraintEquivalence

end Papers.arxiv_2502_12005
