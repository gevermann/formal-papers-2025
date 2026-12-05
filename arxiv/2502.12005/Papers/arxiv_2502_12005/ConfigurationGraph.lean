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

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constraint Configurations, Sign Matrices, and the Configuration Graph

This module formalizes constraint configurations and the configuration graph for linearly
constrained quadratic programs in Panagiotis Rousseas and Dimitra Panagou, *"Feasibility Evaluation
of Quadratic Programs for Constrained Control"* (`arXiv:2502.12005v2`), proved in Lean with
standard Lean axioms.

Given `C` linear inequality constraints `Aᵀ u ≤ B` on `u ∈ ℝ^m`, each constraint `j` is either
enforced (`p_j = +1`) or disregarded via its negated half-space (`p_j = -1`). The configuration
space `{-1, +1}^C` has cardinality `2^C`, carries the level functional `L(P)`, acts on constraints
via the diagonal involution `S(P) = diag(P)`, and forms a `C`-regular connected hypercube graph
under `‖P_i - P_j‖₁ = 2`.

## Main declarations

* `Papers.arxiv_2502_12005.IsDisregardedSatisfied`: disregarded scalar constraint `-āᵀ u ≤ -b̄`.
* `Papers.arxiv_2502_12005.IsConfig`, `configSpace`, `configFinset`: `{-1, +1}^C` (`card = 2^C`).
* `Papers.arxiv_2502_12005.configOfActiveSet`, `activeSetEquivConfig`: active-set bijection.
* `Papers.arxiv_2502_12005.configLevel`, `cast_configLevel_eq_sum_max`: level `L(P)`.
* `Papers.arxiv_2502_12005.signMatrix`: `S(P) = diag(P)` (`S(P) * S(P) = 1`, unit determinant).
* `Papers.arxiv_2502_12005.IsHardAdmissible`, `hardAdmissibleFinset`: Remark 3 (`2^(C - |Ch|)`).
* `Papers.arxiv_2502_12005.flipConfig`, `flipVertex`: single-coordinate flip and `±1` level step.
* `Papers.arxiv_2502_12005.configGraph`: `SimpleGraph ↥(configFinset C)` with `‖P - Q‖₁ = 2`,
  single-flip characterization, neighbor count `C` (`C`-regularity), and connectedness.

## Source correspondence (`arXiv:2502.12005v2`)

* Section III-B, Definition 1: `IsDisregardedSatisfied`, `isDisregardedSatisfied_iff`,
  `le_or_isDisregardedSatisfied`, `isDisregardedSatisfied_of_not_le`.
* Section III-B, `𝒫 = {-1, +1}^C` and `C_p = 2^C`: `IsConfig`, `configSpace`, `configFinset`,
  `card_configFinset`, `configOfActiveSet`, `activeSetEquivConfig`.
* Section III-B, Definition 2: `configLevel`, `cast_configLevel_eq_sum_max`, `configLevel_le`,
  `configLevel_eq_card_iff_eq_one`.
* Section III-B, sign matrix `S(P_i)` and Remark 3: `signMatrix`, `signMatrix_mul_self`,
  `IsHardAdmissible`, `card_filter_configFinset_hard`.
* Section IV-B, configuration graph `𝒢 = (𝒱, ℰ)`: `flipConfig`, `flipVertex`, `configGraph`,
  `configGraph_adj_iff_norm`, `configGraph_adj_iff_sum_abs`,
  `configGraph_adj_iff_card_diff_eq_one`, `configGraph_adj_iff_exists_flipVertex`,
  `ncard_neighborSet_configGraph`, `card_neighborSet_configGraph`, `degree_configGraph`,
  `isRegularOfDegree_configGraph`, `configLevel_step_of_adj`, `connected_configGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2502_12005

open scoped Matrix

/-! ### Disregarded scalar linear constraints -/

/-- A scalar linear constraint `āᵀ u ≤ b̄` on `u ∈ ℝ^m` is satisfied in its disregarded form when
the negated inequality `-(ā ⬝ᵥ u) ≤ -b̄` holds. -/
def IsDisregardedSatisfied {m : ℕ} (aBar : Fin m → ℝ) (bBar : ℝ) (u : Fin m → ℝ) : Prop :=
  -(aBar ⬝ᵥ u) ≤ -bBar

/-- Definitional unfolding of `IsDisregardedSatisfied`. -/
theorem isDisregardedSatisfied_def {m : ℕ} (aBar : Fin m → ℝ) (bBar : ℝ) (u : Fin m → ℝ) :
    IsDisregardedSatisfied aBar bBar u = (-(aBar ⬝ᵥ u) ≤ -bBar) := rfl

/-- Satisfaction of the disregarded constraint `-(ā ⬝ᵥ u) ≤ -b̄` is equivalent to `b̄ ≤ ā ⬝ᵥ u`. -/
@[simp, grind =]
theorem isDisregardedSatisfied_iff {m : ℕ} {aBar : Fin m → ℝ} {bBar : ℝ} {u : Fin m → ℝ} :
    IsDisregardedSatisfied aBar bBar u ↔ bBar ≤ aBar ⬝ᵥ u := neg_le_neg_iff

/-- Every input `u ∈ ℝ^m` satisfies either `ā ⬝ᵥ u ≤ b̄` or its disregarded counterpart. -/
theorem le_or_isDisregardedSatisfied {m : ℕ} (aBar : Fin m → ℝ) (bBar : ℝ) (u : Fin m → ℝ) :
    aBar ⬝ᵥ u ≤ bBar ∨ IsDisregardedSatisfied aBar bBar u :=
  (le_total (aBar ⬝ᵥ u) bBar).imp_right isDisregardedSatisfied_iff.mpr

/-- Strict violation of `ā ⬝ᵥ u ≤ b̄` implies satisfaction of the disregarded constraint. -/
theorem isDisregardedSatisfied_of_not_le {m : ℕ} {aBar : Fin m → ℝ} {bBar : ℝ} {u : Fin m → ℝ}
    (h : ¬ aBar ⬝ᵥ u ≤ bBar) : IsDisregardedSatisfied aBar bBar u :=
  isDisregardedSatisfied_iff.mpr (le_of_not_ge h)

/-! ### Configuration vectors and the finite configuration space `{-1, +1}^C` -/

/-- A vector `P : Fin C → ℝ` is a constraint configuration if every coordinate is `-1` or `1`. -/
def IsConfig {C : ℕ} (P : Fin C → ℝ) : Prop := ∀ j, P j = -1 ∨ P j = 1

/-- Definitional unfolding of `IsConfig`. -/
theorem isConfig_def {C : ℕ} (P : Fin C → ℝ) : IsConfig P = ∀ j, P j = -1 ∨ P j = 1 := rfl

/-- Coordinatewise characterization of `IsConfig`. -/
@[simp, grind =]
theorem isConfig_iff {C : ℕ} {P : Fin C → ℝ} : IsConfig P ↔ ∀ j, P j = -1 ∨ P j = 1 := Iff.rfl

/-- Each coordinate of a configuration squares to `1`. -/
theorem IsConfig.sq_eq_one {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) (j : Fin C) :
    P j ^ 2 = 1 := by rcases hP j with h | h <;> simp [h]

/-- Each coordinate of a configuration satisfies `P j * P j = 1`. -/
theorem IsConfig.mul_self_eq_one {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) (j : Fin C) :
    P j * P j = 1 := by rcases hP j with h | h <;> simp [h]

/-- Every coordinate of a configuration is nonzero. -/
theorem IsConfig.ne_zero {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) (j : Fin C) :
    P j ≠ 0 := by rcases hP j with h | h <;> norm_num [h]

/-- Every coordinate of a configuration has absolute value `1`. -/
theorem IsConfig.abs_eq_one {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) (j : Fin C) :
    |P j| = 1 := by rcases hP j with h | h <;> simp [h]

/-- For a configuration `P`, `P j = -1` holds iff `P j ≠ 1`. -/
theorem IsConfig.eq_neg_one_iff_ne_one {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) (j : Fin C) :
    P j = -1 ↔ P j ≠ 1 := by rcases hP j with h | h <;> norm_num [h]

/-- Positive part `max (P j) 0` of a configuration coordinate is the `{0, 1}` indicator of `1`. -/
theorem IsConfig.max_zero_eq_ite {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) (j : Fin C) :
    max (P j) 0 = if P j = 1 then 1 else 0 := by rcases hP j with h | h <;> norm_num [h]

/-- Coordinatewise absolute difference `|P j - Q j|` between configurations is `2` or `0`. -/
theorem IsConfig.abs_sub_eq_ite {C : ℕ} {P Q : Fin C → ℝ} (hP : IsConfig P) (hQ : IsConfig Q)
    (j : Fin C) : |P j - Q j| = if P j ≠ Q j then 2 else 0 := by
  rcases hP j with hp | hp <;> rcases hQ j with hq | hq <;> norm_num [hp, hq]

/-- The all-ones vector (all constraints enforced) is a valid configuration. -/
theorem isConfig_one {C : ℕ} : IsConfig (fun _ : Fin C ↦ (1 : ℝ)) := fun _ ↦ Or.inr rfl

/-- The all-minus-ones vector (all constraints disregarded) is a valid configuration. -/
theorem isConfig_neg_one {C : ℕ} : IsConfig (fun _ : Fin C ↦ (-1 : ℝ)) := fun _ ↦ Or.inl rfl

/-- Negating every coordinate of a configuration produces a configuration. -/
theorem IsConfig.neg {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) : IsConfig (-P) := fun j ↦ by
  rcases hP j with h | h
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simp [h])

/-- The configuration space `{-1, +1}^C` as a subset of `Fin C → ℝ`. -/
def configSpace (C : ℕ) : Set (Fin C → ℝ) := {P | IsConfig P}

/-- Definitional unfolding of `configSpace`. -/
theorem configSpace_def (C : ℕ) : configSpace C = {P | IsConfig P} := rfl

/-- Membership in `configSpace C` is equivalent to `IsConfig`. -/
@[simp, grind =]
theorem mem_configSpace_iff {C : ℕ} {P : Fin C → ℝ} : P ∈ configSpace C ↔ IsConfig P := Iff.rfl

/-- `configSpace C` coincides with `Set.pi Set.univ (fun _ ↦ {-1, 1})`. -/
theorem configSpace_eq_univ_pi (C : ℕ) :
    configSpace C = Set.pi Set.univ fun _ : Fin C ↦ ({-1, 1} : Set ℝ) := by
  ext P; simp [configSpace, IsConfig]

/-- The finite set of all `2^C` constraint configurations in `{-1, +1}^C`. -/
noncomputable def configFinset (C : ℕ) : Finset (Fin C → ℝ) :=
  Fintype.piFinset fun _ : Fin C ↦ ({-1, 1} : Finset ℝ)

/-- Definitional unfolding of `configFinset`. -/
theorem configFinset_def (C : ℕ) :
    configFinset C = Fintype.piFinset fun _ : Fin C ↦ ({-1, 1} : Finset ℝ) := rfl

/-- Membership in `configFinset C` is equivalent to `IsConfig`. -/
@[simp, grind =]
theorem mem_configFinset_iff {C : ℕ} {P : Fin C → ℝ} : P ∈ configFinset C ↔ IsConfig P := by
  simp [configFinset, IsConfig]

/-- Every element of the subtype `↥(configFinset C)` satisfies `IsConfig`. -/
theorem isConfig_coe {C : ℕ} (P : ↥(configFinset C)) : IsConfig P.1 := mem_configFinset_iff.mp P.2

/-- Coercing `configFinset C` to `Set (Fin C → ℝ)` recovers `configSpace C`. -/
@[simp]
theorem coe_configFinset (C : ℕ) : (configFinset C : Set (Fin C → ℝ)) = configSpace C := by
  ext P; simp

/-- The configuration space `configFinset C` has exact cardinality `2 ^ C`. -/
@[simp]
theorem card_configFinset (C : ℕ) : (configFinset C).card = 2 ^ C := by
  have hpair : ({-1, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num : (-1 : ℝ) ≠ 1)
  simp [configFinset, Fintype.card_piFinset, hpair]

/-- The configuration vertex type `↥(configFinset C)` has `Fintype.card` equal to `2 ^ C`. -/
theorem card_coe_configFinset (C : ℕ) : Fintype.card ↥(configFinset C) = 2 ^ C := by
  rw [Fintype.card_coe, card_configFinset]

/-- The configuration vertex type `↥(configFinset C)` is inhabited by the all-ones configuration. -/
noncomputable instance instNonemptyCoeConfigFinset (C : ℕ) : Nonempty ↥(configFinset C) :=
  ⟨⟨fun _ ↦ 1, mem_configFinset_iff.mpr isConfig_one⟩⟩

/-! ### Active constraint subsets and configuration bijection -/

/-- Configuration vector associated to an active constraint subset `S`: coordinates in `S` are `+1`
and coordinates outside `S` are `-1`. -/
noncomputable def configOfActiveSet {C : ℕ} (S : Finset (Fin C)) : Fin C → ℝ :=
  fun j ↦ if j ∈ S then 1 else -1

/-- Definitional unfolding of `configOfActiveSet`. -/
theorem configOfActiveSet_def {C : ℕ} (S : Finset (Fin C)) :
    configOfActiveSet S = fun j ↦ if j ∈ S then 1 else -1 := rfl

/-- Coordinate evaluation of `configOfActiveSet`. -/
@[simp, grind =]
theorem configOfActiveSet_apply {C : ℕ} (S : Finset (Fin C)) (j : Fin C) :
    configOfActiveSet S j = if j ∈ S then 1 else -1 := rfl

/-- Coordinate evaluation of `configOfActiveSet` on an active index `j ∈ S`. -/
theorem configOfActiveSet_apply_of_mem {C : ℕ} {S : Finset (Fin C)} {j : Fin C} (hj : j ∈ S) :
    configOfActiveSet S j = 1 := by simp [hj]

/-- Coordinate evaluation of `configOfActiveSet` on a disregarded index `j ∉ S`. -/
theorem configOfActiveSet_apply_of_notMem {C : ℕ} {S : Finset (Fin C)} {j : Fin C} (hj : j ∉ S) :
    configOfActiveSet S j = -1 := by simp [hj]

/-- `configOfActiveSet S` is always a valid configuration. -/
theorem isConfig_configOfActiveSet {C : ℕ} (S : Finset (Fin C)) :
    IsConfig (configOfActiveSet S) := fun j ↦ by by_cases hj : j ∈ S <;> simp [hj]

/-- `configOfActiveSet S` belongs to `configFinset C`. -/
theorem configOfActiveSet_mem_configFinset {C : ℕ} (S : Finset (Fin C)) :
    configOfActiveSet S ∈ configFinset C :=
  mem_configFinset_iff.mpr (isConfig_configOfActiveSet S)

/-- The set of active (non-disregarded) constraint indices `{j | P j = 1}` of `P`. -/
noncomputable def activeSetOfConfig {C : ℕ} (P : Fin C → ℝ) : Finset (Fin C) :=
  Finset.univ.filter fun j : Fin C ↦ P j = 1

/-- Definitional unfolding of `activeSetOfConfig`. -/
theorem activeSetOfConfig_def {C : ℕ} (P : Fin C → ℝ) :
    activeSetOfConfig P = Finset.univ.filter fun j : Fin C ↦ P j = 1 := rfl

/-- Membership in `activeSetOfConfig P` holds iff `P j = 1`. -/
@[simp, grind =]
theorem mem_activeSetOfConfig_iff {C : ℕ} {P : Fin C → ℝ} {j : Fin C} :
    j ∈ activeSetOfConfig P ↔ P j = 1 := by simp [activeSetOfConfig]

/-- Taking the active set of `configOfActiveSet S` recovers `S`. -/
@[simp]
theorem activeSetOfConfig_configOfActiveSet {C : ℕ} (S : Finset (Fin C)) :
    activeSetOfConfig (configOfActiveSet S) = S := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  ext j; by_cases hj : j ∈ S <;> simp [hj, hne]

/-- Reconstructing the configuration from `activeSetOfConfig P` recovers `P` when `IsConfig P`. -/
theorem configOfActiveSet_activeSetOfConfig {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) :
    configOfActiveSet (activeSetOfConfig P) = P := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  ext j; rcases hP j with h | h <;> simp [h, hne]

/-- Bijection between active constraint subsets `Finset (Fin C)` and `↥(configFinset C)`. -/
noncomputable def activeSetEquivConfig (C : ℕ) : Finset (Fin C) ≃ ↥(configFinset C) where
  toFun S := ⟨configOfActiveSet S, configOfActiveSet_mem_configFinset S⟩
  invFun P := activeSetOfConfig P.1
  left_inv := activeSetOfConfig_configOfActiveSet
  right_inv P := Subtype.ext (configOfActiveSet_activeSetOfConfig (isConfig_coe P))

/-- Forward evaluation of `activeSetEquivConfig`. -/
@[simp]
theorem coe_activeSetEquivConfig_apply {C : ℕ} (S : Finset (Fin C)) :
    ((activeSetEquivConfig C S : ↥(configFinset C)) : Fin C → ℝ) = configOfActiveSet S := rfl

/-- Inverse evaluation of `activeSetEquivConfig`. -/
@[simp]
theorem activeSetEquivConfig_symm_apply {C : ℕ} (P : ↥(configFinset C)) :
    (activeSetEquivConfig C).symm P = activeSetOfConfig P.1 := rfl

/-! ### Configuration level `L(P)` -/

/-- Level of a configuration `P`, counting non-disregarded constraints `{j | P j = 1}`. -/
noncomputable def configLevel {C : ℕ} (P : Fin C → ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin C ↦ P j = 1).card

/-- Definitional unfolding of `configLevel`. -/
theorem configLevel_def {C : ℕ} (P : Fin C → ℝ) :
    configLevel P = (Finset.univ.filter fun j : Fin C ↦ P j = 1).card := rfl

/-- For every configuration `P ∈ {-1, +1}^C`, its natural-number level `configLevel P` casts to
`∑ j, max (P j) 0` in `ℝ`. -/
theorem cast_configLevel_eq_sum_max {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) :
    (configLevel P : ℝ) = ∑ j : Fin C, max (P j) 0 := by
  have hsum : (∑ j : Fin C, max (P j) 0) = ∑ j : Fin C, if P j = 1 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ hP.max_zero_eq_ite j
  rw [hsum, Finset.sum_boole, configLevel_def]

/-- The configuration level is bounded above by the total number of constraints `C`. -/
theorem configLevel_le {C : ℕ} (P : Fin C → ℝ) : configLevel P ≤ C := by
  simpa [configLevel_def] using Finset.card_le_univ (Finset.univ.filter fun j : Fin C ↦ P j = 1)

/-- The all-ones configuration has maximal level `C`. -/
@[simp]
theorem configLevel_one (C : ℕ) : configLevel (fun _ : Fin C ↦ (1 : ℝ)) = C := by
  simp [configLevel_def]

/-- The all-minus-ones configuration has level `0`. -/
@[simp]
theorem configLevel_neg_one (C : ℕ) : configLevel (fun _ : Fin C ↦ (-1 : ℝ)) = 0 := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  simp [configLevel_def, hne]

/-- The level of `configOfActiveSet S` equals `S.card`. -/
@[simp]
theorem configLevel_configOfActiveSet {C : ℕ} (S : Finset (Fin C)) :
    configLevel (configOfActiveSet S) = S.card := by
  change (activeSetOfConfig (configOfActiveSet S)).card = S.card
  rw [activeSetOfConfig_configOfActiveSet]

/-- A configuration `P ∈ {-1, +1}^C` attains the maximal level `C` iff `P = fun _ ↦ 1`. -/
theorem configLevel_eq_card_iff_eq_one {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) :
    configLevel P = C ↔ P = fun _ ↦ 1 := by
  refine ⟨fun hcard ↦ ?_, fun h ↦ h ▸ configLevel_one C⟩
  rw [← configOfActiveSet_activeSetOfConfig hP]
  have huniv : activeSetOfConfig P = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [activeSetOfConfig_def, configLevel_def] using hcard)
  ext j; simp [huniv]

/-- A configuration `P ∈ {-1, +1}^C` has level `0` iff `P = fun _ ↦ -1`. -/
theorem configLevel_eq_zero_iff_eq_neg_one {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) :
    configLevel P = 0 ↔ P = fun _ ↦ -1 := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ configLevel_neg_one C⟩
  have hempty : (Finset.univ.filter fun j : Fin C ↦ P j = 1) = ∅ := Finset.card_eq_zero.mp hzero
  ext j
  exact (hP.eq_neg_one_iff_ne_one j).mpr fun h1 ↦
    Finset.notMem_empty j (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)

/-! ### Diagonal sign matrix `S(P) = diag(P)` -/

/-- Diagonal sign matrix `S(P) = diag(P) ∈ ℝ^{C × C}` flipping the signs of disregarded
constraints in the modified quadratic program. -/
def signMatrix {C : ℕ} (P : Fin C → ℝ) : Matrix (Fin C) (Fin C) ℝ := Matrix.diagonal P

/-- Definitional unfolding of `signMatrix`. -/
theorem signMatrix_def {C : ℕ} (P : Fin C → ℝ) : signMatrix P = Matrix.diagonal P := rfl

/-- Diagonal entry of `signMatrix P`. -/
@[simp, grind =]
theorem signMatrix_apply_same {C : ℕ} (P : Fin C → ℝ) (j : Fin C) :
    signMatrix P j j = P j := Matrix.diagonal_apply_eq P j

/-- Off-diagonal entry of `signMatrix P`. -/
@[simp, grind =]
theorem signMatrix_apply_ne {C : ℕ} (P : Fin C → ℝ) {i j : Fin C} (h : i ≠ j) :
    signMatrix P i j = 0 := Matrix.diagonal_apply_ne P h

/-- `signMatrix P` is symmetric (`(signMatrix P)ᵀ = signMatrix P`). -/
@[simp]
theorem signMatrix_transpose {C : ℕ} (P : Fin C → ℝ) : (signMatrix P)ᵀ = signMatrix P :=
  Matrix.diagonal_transpose P

/-- Coordinatewise action of `signMatrix P` on a vector `v ∈ ℝ^C`. -/
@[simp, grind =]
theorem signMatrix_mulVec_apply {C : ℕ} (P : Fin C → ℝ) (v : Fin C → ℝ) (j : Fin C) :
    (signMatrix P *ᵥ v) j = P j * v j := Matrix.mulVec_diagonal P v j

/-- The sign matrix of the all-ones configuration is the identity matrix. -/
@[simp]
theorem signMatrix_one (C : ℕ) : signMatrix (fun _ : Fin C ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one

/-- Product of two sign matrices is the sign matrix of the pointwise product. -/
theorem signMatrix_mul {C : ℕ} (P Q : Fin C → ℝ) :
    signMatrix P * signMatrix Q = signMatrix (fun j ↦ P j * Q j) :=
  Matrix.diagonal_mul_diagonal P Q

/-- For any configuration `P ∈ {-1, +1}^C`, `signMatrix P * signMatrix P = 1`. -/
theorem signMatrix_mul_self {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) :
    signMatrix P * signMatrix P = 1 := by
  have h1 : (fun j : Fin C ↦ P j * P j) = fun _ ↦ (1 : ℝ) := funext fun j ↦ hP.mul_self_eq_one j
  rw [signMatrix_mul, h1, signMatrix_one]

/-- Applying `signMatrix P` twice to any vector `v ∈ ℝ^C` recovers `v` when `IsConfig P`. -/
theorem signMatrix_mulVec_signMatrix {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P)
    (v : Fin C → ℝ) : signMatrix P *ᵥ (signMatrix P *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, signMatrix_mul_self hP, Matrix.one_mulVec]

/-- Determinant of `signMatrix P` equals `∏ j, P j`. -/
theorem det_signMatrix {C : ℕ} (P : Fin C → ℝ) : (signMatrix P).det = ∏ j : Fin C, P j :=
  Matrix.det_diagonal

/-- For any configuration `P ∈ {-1, +1}^C`, `(signMatrix P).det` is a unit in `ℝ`. -/
theorem isUnit_det_signMatrix {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) :
    IsUnit (signMatrix P).det := by
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  have habs : |(signMatrix P).det| = 1 := by
    rw [det_signMatrix, Finset.abs_prod]; simp [hP.abs_eq_one]
  rw [h0, abs_zero] at habs; norm_num at habs

/-- When `P j = 1`, row `j` of `S(P) Aᵀ u ≤ S(P) B` is equivalent to `(A ·, j) ⬝ᵥ u ≤ B j`. -/
theorem signMatrix_constraint_iff_of_eq_one {m C : ℕ} {P : Fin C → ℝ} {j : Fin C}
    (hj : P j = 1) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (u : Fin m → ℝ) :
    (signMatrix P *ᵥ (Aᵀ *ᵥ u)) j ≤ (signMatrix P *ᵥ B) j ↔ (fun k ↦ A k j) ⬝ᵥ u ≤ B j := by
  rw [signMatrix_mulVec_apply, signMatrix_mulVec_apply, hj, one_mul, one_mul]; rfl

/-- When `P j = -1`, row `j` of `S(P) Aᵀ u ≤ S(P) B` is equivalent to
`IsDisregardedSatisfied (fun k ↦ A k j) (B j) u`. -/
theorem signMatrix_constraint_iff_of_eq_neg_one {m C : ℕ} {P : Fin C → ℝ} {j : Fin C}
    (hj : P j = -1) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (u : Fin m → ℝ) :
    (signMatrix P *ᵥ (Aᵀ *ᵥ u)) j ≤ (signMatrix P *ᵥ B) j ↔
      IsDisregardedSatisfied (fun k ↦ A k j) (B j) u := by
  rw [signMatrix_mulVec_apply, signMatrix_mulVec_apply, hj, neg_one_mul, neg_one_mul,
    isDisregardedSatisfied_def]; rfl

/-! ### Hard-constraint admissibility -/

/-- A configuration `P` is admissible with respect to a hard-constraint index set `Ch` if `P` is a
configuration and every hard constraint `j ∈ Ch` has `P j = 1`. -/
def IsHardAdmissible {C : ℕ} (Ch : Finset (Fin C)) (P : Fin C → ℝ) : Prop :=
  IsConfig P ∧ ∀ j ∈ Ch, P j = 1

/-- Definitional unfolding of `IsHardAdmissible`. -/
theorem isHardAdmissible_def {C : ℕ} (Ch : Finset (Fin C)) (P : Fin C → ℝ) :
    IsHardAdmissible Ch P = (IsConfig P ∧ ∀ j ∈ Ch, P j = 1) := rfl

/-- Logical characterization of `IsHardAdmissible`. -/
@[simp, grind =]
theorem isHardAdmissible_iff {C : ℕ} {Ch : Finset (Fin C)} {P : Fin C → ℝ} :
    IsHardAdmissible Ch P ↔ IsConfig P ∧ ∀ j ∈ Ch, P j = 1 := Iff.rfl

/-- The all-ones configuration is hard-admissible for every hard-constraint index set `Ch`. -/
theorem isHardAdmissible_one {C : ℕ} (Ch : Finset (Fin C)) :
    IsHardAdmissible Ch (fun _ : Fin C ↦ (1 : ℝ)) := ⟨isConfig_one, fun _ _ ↦ rfl⟩

/-- `configOfActiveSet S` is hard-admissible with respect to `Ch` iff `Ch ⊆ S`. -/
theorem isHardAdmissible_configOfActiveSet_iff {C : ℕ} {Ch S : Finset (Fin C)} :
    IsHardAdmissible Ch (configOfActiveSet S) ↔ Ch ⊆ S := by
  refine ⟨fun ⟨_, hCh⟩ j hj ↦ ?_, fun hsub ↦ ⟨isConfig_configOfActiveSet S, fun j hj ↦
    configOfActiveSet_apply_of_mem (hsub hj)⟩⟩
  by_contra hnot
  have h1 := hCh j hj
  rw [configOfActiveSet_apply_of_notMem hnot] at h1; norm_num at h1

/-- Every `Ch`-admissible configuration has level at least `Ch.card`. -/
theorem IsHardAdmissible.card_le_configLevel {C : ℕ} {Ch : Finset (Fin C)} {P : Fin C → ℝ}
    (h : IsHardAdmissible Ch P) : Ch.card ≤ configLevel P :=
  Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.2 j hj⟩

/-- Finite set of all `Ch`-admissible configurations `{P ∈ configFinset C | ∀ j ∈ Ch, P j = 1}`. -/
noncomputable def hardAdmissibleFinset {C : ℕ} (Ch : Finset (Fin C)) : Finset (Fin C → ℝ) :=
  {P ∈ configFinset C | ∀ j ∈ Ch, P j = 1}

/-- Definitional unfolding of `hardAdmissibleFinset`. -/
theorem hardAdmissibleFinset_def {C : ℕ} (Ch : Finset (Fin C)) :
    hardAdmissibleFinset Ch = {P ∈ configFinset C | ∀ j ∈ Ch, P j = 1} := rfl

/-- Membership in `hardAdmissibleFinset Ch` is equivalent to `IsHardAdmissible Ch`. -/
@[simp, grind =]
theorem mem_hardAdmissibleFinset_iff {C : ℕ} {Ch : Finset (Fin C)} {P : Fin C → ℝ} :
    P ∈ hardAdmissibleFinset Ch ↔ IsHardAdmissible Ch P := by simp [hardAdmissibleFinset]

/-- The number of configurations in `configFinset C` keeping all hard constraints `Ch` active is
`2 ^ (C - Ch.card)`. -/
theorem card_filter_configFinset_hard {C : ℕ} (Ch : Finset (Fin C)) :
    ({P ∈ configFinset C | ∀ j ∈ Ch, P j = 1} : Finset (Fin C → ℝ)).card = 2 ^ (C - Ch.card) := by
  have hbij : ({P ∈ configFinset C | ∀ j ∈ Ch, P j = 1} : Finset (Fin C → ℝ)).card =
      (Finset.univ \ Ch).powerset.card := by
    refine Finset.card_bij (fun P _ ↦ activeSetOfConfig P \ Ch) ?_ ?_ ?_
    · intro P _
      refine Finset.mem_powerset.mpr fun j hj ↦ ?_
      rw [Finset.mem_sdiff] at hj ⊢; exact ⟨Finset.mem_univ j, hj.2⟩
    · intro P₁ hP₁ P₂ hP₂ heq
      rcases Finset.mem_filter.mp hP₁ with ⟨hcfg₁, hCh₁⟩
      rcases Finset.mem_filter.mp hP₂ with ⟨hcfg₂, hCh₂⟩
      have hsub₁ : Ch ⊆ activeSetOfConfig P₁ := fun j hj ↦ mem_activeSetOfConfig_iff.mpr (hCh₁ j hj)
      have hsub₂ : Ch ⊆ activeSetOfConfig P₂ := fun j hj ↦ mem_activeSetOfConfig_iff.mpr (hCh₂ j hj)
      have hact : activeSetOfConfig P₁ = activeSetOfConfig P₂ := by
        rw [← Finset.union_sdiff_of_subset hsub₁, heq, Finset.union_sdiff_of_subset hsub₂]
      rw [← configOfActiveSet_activeSetOfConfig (mem_configFinset_iff.mp hcfg₁), hact,
        configOfActiveSet_activeSetOfConfig (mem_configFinset_iff.mp hcfg₂)]
    · intro T hT
      have hTsub : T ⊆ Finset.univ \ Ch := Finset.mem_powerset.mp hT
      have hdisj : Disjoint T Ch :=
        Finset.disjoint_left.mpr fun j hjT hjCh ↦ (Finset.mem_sdiff.mp (hTsub hjT)).2 hjCh
      refine ⟨configOfActiveSet (Ch ∪ T), Finset.mem_filter.mpr
        ⟨configOfActiveSet_mem_configFinset _, fun j hj ↦
          configOfActiveSet_apply_of_mem (Finset.mem_union_left T hj)⟩, ?_⟩
      rw [activeSetOfConfig_configOfActiveSet, Finset.union_comm,
        Finset.union_sdiff_cancel_right hdisj]
  rw [hbij, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ Ch),
    Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `hardAdmissibleFinset Ch` equals `2 ^ (C - Ch.card)`. -/
@[simp]
theorem card_hardAdmissibleFinset {C : ℕ} (Ch : Finset (Fin C)) :
    (hardAdmissibleFinset Ch).card = 2 ^ (C - Ch.card) := card_filter_configFinset_hard Ch

/-! ### Single-coordinate flip on configurations and vertices -/

/-- Flipping constraint `j` of `P : Fin C → ℝ` negates `P j` and leaves other coordinates fixed. -/
noncomputable def flipConfig {C : ℕ} (P : Fin C → ℝ) (j : Fin C) : Fin C → ℝ :=
  Function.update P j (-P j)

/-- Definitional unfolding of `flipConfig`. -/
theorem flipConfig_def {C : ℕ} (P : Fin C → ℝ) (j : Fin C) :
    flipConfig P j = Function.update P j (-P j) := rfl

/-- Evaluating `flipConfig P j` at the flipped index `j` yields `-P j`. -/
@[simp, grind =]
theorem flipConfig_apply_same {C : ℕ} (P : Fin C → ℝ) (j : Fin C) :
    flipConfig P j j = -P j := by simp [flipConfig]

/-- Evaluating `flipConfig P j` at `k ≠ j` yields `P k`. -/
@[simp, grind =]
theorem flipConfig_apply_ne {C : ℕ} (P : Fin C → ℝ) {j k : Fin C} (h : k ≠ j) :
    flipConfig P j k = P k := by simp [flipConfig, h]

/-- Flipping a single coordinate preserves `IsConfig`. -/
theorem isConfig_flipConfig {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) (j : Fin C) :
    IsConfig (flipConfig P j) := fun k ↦ by
  by_cases h : k = j
  · subst h; rcases hP k with hk | hk <;> simp [hk]
  · simp [h, hP k]

/-- Flipping a soft constraint `j ∉ Ch` preserves `IsHardAdmissible Ch`. -/
theorem IsHardAdmissible.flipConfig {C : ℕ} {Ch : Finset (Fin C)} {P : Fin C → ℝ}
    (h : IsHardAdmissible Ch P) {j : Fin C} (hj : j ∉ Ch) :
    IsHardAdmissible Ch (flipConfig P j) := by
  refine ⟨isConfig_flipConfig h.1 j, fun k hk ↦ ?_⟩
  have hne : k ≠ j := by rintro rfl; exact hj hk
  rw [flipConfig_apply_ne P hne]; exact h.2 k hk

/-- Flipping the same coordinate `j` twice recovers `P`. -/
@[simp]
theorem flipConfig_flipConfig_same {C : ℕ} (P : Fin C → ℝ) (j : Fin C) :
    flipConfig (flipConfig P j) j = P := by ext k; by_cases h : k = j <;> simp [h]

/-- Single-coordinate flipping at `j` is an involution on `Fin C → ℝ`. -/
theorem flipConfig_involutive {C : ℕ} (j : Fin C) :
    Function.Involutive (fun P : Fin C → ℝ ↦ flipConfig P j) :=
  fun P ↦ flipConfig_flipConfig_same P j

/-- Flipping any coordinate of a configuration `P ∈ {-1, +1}^C` yields a distinct vector. -/
theorem flipConfig_ne_self {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) (j : Fin C) :
    flipConfig P j ≠ P := fun heq ↦ by
  have hj : flipConfig P j j = P j := congrFun heq j
  rw [flipConfig_apply_same] at hj; exact hP.ne_zero j (by linarith)

/-- For a fixed configuration `P ∈ {-1, +1}^C`, the map `j ↦ flipConfig P j` is injective. -/
theorem flipConfig_injective {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) :
    Function.Injective (flipConfig P) := fun i j hij ↦ by
  by_contra hne
  have hi : flipConfig P i i = flipConfig P j i := congrFun hij i
  rw [flipConfig_apply_same, flipConfig_apply_ne P hne] at hi
  exact hP.ne_zero i (by linarith)

/-- For `P ∈ {-1, +1}^C`, `P` and `flipConfig P j` differ exclusively at coordinate `j`. -/
theorem filter_ne_flipConfig {C : ℕ} {P : Fin C → ℝ} (hP : IsConfig P) (j : Fin C) :
    (Finset.univ.filter fun k : Fin C ↦ P k ≠ flipConfig P j k) = {j} := by
  ext k; by_cases hkj : k = j
  · subst hkj
    have hne : P k ≠ -P k := fun heq ↦ hP.ne_zero k (by linarith)
    simp [hne]
  · simp [hkj]

/-- Flipping a disregarded coordinate (`P j = -1`) increases `configLevel` by `1`. -/
theorem configLevel_flipConfig_of_eq_neg_one {C : ℕ} {P : Fin C → ℝ} {j : Fin C}
    (hj : P j = -1) : configLevel (flipConfig P j) = configLevel P + 1 := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  have hfilter : (Finset.univ.filter fun k : Fin C ↦ flipConfig P j k = 1) =
      insert j (Finset.univ.filter fun k : Fin C ↦ P k = 1) := by
    ext k; by_cases hkj : k = j
    · subst hkj; simp [hj]
    · simp [hkj]
  have hnotMem : j ∉ Finset.univ.filter fun k : Fin C ↦ P k = 1 := by simp [hj, hne]
  rw [configLevel_def, hfilter, Finset.card_insert_of_notMem hnotMem, configLevel_def]

/-- Flipping an active coordinate (`P j = 1`) decreases `configLevel` by `1`, expressed without
truncated subtraction as `configLevel (flipConfig P j) + 1 = configLevel P`. -/
theorem configLevel_flipConfig_of_eq_one {C : ℕ} {P : Fin C → ℝ} {j : Fin C}
    (hj : P j = 1) : configLevel (flipConfig P j) + 1 = configLevel P := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  have hfilter : (Finset.univ.filter fun k : Fin C ↦ flipConfig P j k = 1) =
      (Finset.univ.filter fun k : Fin C ↦ P k = 1).erase j := by
    ext k; by_cases hkj : k = j
    · subst hkj; simp [hj, hne]
    · simp [hkj]
  have hmem : j ∈ Finset.univ.filter fun k : Fin C ↦ P k = 1 := by simp [hj]
  rw [configLevel_def, hfilter, configLevel_def, Finset.card_erase_add_one hmem]

/-- Vertex-level single-coordinate flip on `↥(configFinset C)`. -/
noncomputable def flipVertex {C : ℕ} (P : ↥(configFinset C)) (j : Fin C) : ↥(configFinset C) :=
  ⟨flipConfig P.1 j, mem_configFinset_iff.mpr (isConfig_flipConfig (isConfig_coe P) j)⟩

/-- Definitional unfolding of `flipVertex`. -/
theorem flipVertex_def {C : ℕ} (P : ↥(configFinset C)) (j : Fin C) :
    flipVertex P j =
      ⟨flipConfig P.1 j, mem_configFinset_iff.mpr (isConfig_flipConfig (isConfig_coe P) j)⟩ := rfl

/-- Coercing `flipVertex P j` to `Fin C → ℝ` yields `flipConfig P.1 j`. -/
@[simp, grind =]
theorem coe_flipVertex {C : ℕ} (P : ↥(configFinset C)) (j : Fin C) :
    (flipVertex P j : Fin C → ℝ) = flipConfig P.1 j := rfl

/-- Flipping vertex coordinate `j` twice recovers `P`. -/
@[simp]
theorem flipVertex_flipVertex_same {C : ℕ} (P : ↥(configFinset C)) (j : Fin C) :
    flipVertex (flipVertex P j) j = P := Subtype.ext (flipConfig_flipConfig_same P.1 j)

/-- Vertex flipping at `j` is an involution on `↥(configFinset C)`. -/
theorem flipVertex_involutive {C : ℕ} (j : Fin C) :
    Function.Involutive (fun P : ↥(configFinset C) ↦ flipVertex P j) :=
  fun P ↦ flipVertex_flipVertex_same P j

/-- `flipVertex P j` is never equal to `P`. -/
theorem flipVertex_ne_self {C : ℕ} (P : ↥(configFinset C)) (j : Fin C) :
    flipVertex P j ≠ P := fun h ↦ flipConfig_ne_self (isConfig_coe P) j (congrArg Subtype.val h)

/-- For every vertex `P : ↥(configFinset C)`, the neighbor map `flipVertex P` is injective. -/
theorem flipVertex_injective {C : ℕ} (P : ↥(configFinset C)) :
    Function.Injective (flipVertex P) :=
  fun _ _ h ↦ flipConfig_injective (isConfig_coe P) (congrArg Subtype.val h)

/-! ### Configuration graph `𝒢 = (𝒱, ℰ)` under `ℓ¹` distance `2` -/

private theorem norm_toLp_one_sub_eq_sum_abs {C : ℕ} (P Q : Fin C → ℝ) :
    ‖WithLp.toLp 1 (P - Q)‖ = ∑ j : Fin C, |P j - Q j| := by
  rw [PiLp.norm_eq_of_L1]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]

/-- For configurations `P, Q ∈ {-1, +1}^C`, `∑ j, |P j - Q j|` is twice the Hamming distance. -/
theorem sum_abs_sub_eq_two_mul_card_diff {C : ℕ} {P Q : Fin C → ℝ} (hP : IsConfig P)
    (hQ : IsConfig Q) :
    (∑ j : Fin C, |P j - Q j|) =
      2 * ((Finset.univ.filter fun j : Fin C ↦ P j ≠ Q j).card : ℝ) := by
  calc
    (∑ j : Fin C, |P j - Q j|) = ∑ j : Fin C, if P j ≠ Q j then (2 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ hP.abs_sub_eq_ite hQ j
    _ = ∑ j : Fin C, (2 : ℝ) * (if P j ≠ Q j then 1 else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    _ = 2 * ((Finset.univ.filter fun j : Fin C ↦ P j ≠ Q j).card : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_boole]

/-- Configuration graph on `↥(configFinset C)` where two configuration vertices `P, Q` are
adjacent iff their `ℓ¹` distance satisfies `‖WithLp.toLp 1 (P.1 - Q.1)‖ = 2`. -/
def configGraph (C : ℕ) : SimpleGraph ↥(configFinset C) where
  Adj P Q := ‖WithLp.toLp 1 (P.1 - Q.1)‖ = 2
  symm := ⟨fun P Q h ↦ by
    have hneg : WithLp.toLp 1 (Q.1 - P.1) = -WithLp.toLp 1 (P.1 - Q.1) := by ext j; simp
    rw [hneg, norm_neg]; exact h⟩
  loopless := ⟨fun P h ↦ by simp at h⟩

/-- Definitional unfolding of adjacency in `configGraph C`. -/
theorem configGraph_adj_def {C : ℕ} (P Q : ↥(configFinset C)) :
    (configGraph C).Adj P Q = (‖WithLp.toLp 1 (P.1 - Q.1)‖ = 2) := rfl

/-- Adjacency in `configGraph C` holds iff `‖WithLp.toLp 1 (P.1 - Q.1)‖ = 2`. -/
theorem configGraph_adj_iff_norm {C : ℕ} {P Q : ↥(configFinset C)} :
    (configGraph C).Adj P Q ↔ ‖WithLp.toLp 1 (P.1 - Q.1)‖ = 2 := Iff.rfl

/-- Adjacency in `configGraph C` holds iff `∑ j, |P.1 j - Q.1 j| = 2`. -/
theorem configGraph_adj_iff_sum_abs {C : ℕ} {P Q : ↥(configFinset C)} :
    (configGraph C).Adj P Q ↔ (∑ j : Fin C, |P.1 j - Q.1 j|) = 2 := by
  rw [configGraph_adj_iff_norm, norm_toLp_one_sub_eq_sum_abs]

/-- Adjacency in `configGraph C` holds iff `P` and `Q` differ at exactly one constraint index. -/
theorem configGraph_adj_iff_card_diff_eq_one {C : ℕ} {P Q : ↥(configFinset C)} :
    (configGraph C).Adj P Q ↔
      (Finset.univ.filter fun j : Fin C ↦ P.1 j ≠ Q.1 j).card = 1 := by
  rw [configGraph_adj_iff_sum_abs,
    sum_abs_sub_eq_two_mul_card_diff (isConfig_coe P) (isConfig_coe Q)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcast :
        ((Finset.univ.filter fun j : Fin C ↦ P.1 j ≠ Q.1 j).card : ℝ) = ((1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.cast_injective hcast
  · rw [h]; norm_num

/-- Every vertex `P` is adjacent in `configGraph C` to `flipVertex P j`. -/
@[simp]
theorem configGraph_adj_flipVertex {C : ℕ} (P : ↥(configFinset C)) (j : Fin C) :
    (configGraph C).Adj P (flipVertex P j) := by
  rw [configGraph_adj_iff_card_diff_eq_one, coe_flipVertex,
    filter_ne_flipConfig (isConfig_coe P) j, Finset.card_singleton]

/-- Adjacency in `configGraph C` holds iff `Q` is obtained from `P` by flipping one coordinate. -/
theorem configGraph_adj_iff_exists_flipVertex {C : ℕ} {P Q : ↥(configFinset C)} :
    (configGraph C).Adj P Q ↔ ∃ j : Fin C, Q = flipVertex P j := by
  refine ⟨fun hadj ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ configGraph_adj_flipVertex P j⟩
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (configGraph_adj_iff_card_diff_eq_one.mp hadj)
  refine ⟨j, Subtype.ext (funext fun k ↦ ?_)⟩
  by_cases hkj : k = j
  · subst hkj
    have hk_mem : k ∈ Finset.univ.filter fun i : Fin C ↦ P.1 i ≠ Q.1 i := by
      rw [hj]; exact Finset.mem_singleton_self k
    have hne : P.1 k ≠ Q.1 k := (Finset.mem_filter.mp hk_mem).2
    rcases isConfig_coe P k with hp | hp <;> rcases isConfig_coe Q k with hq | hq
    · exact False.elim (hne (hp.trans hq.symm))
    · simp [hp, hq]
    · simp [hp, hq]
    · exact False.elim (hne (hp.trans hq.symm))
  · have hk_notMem : k ∉ Finset.univ.filter fun i : Fin C ↦ P.1 i ≠ Q.1 i := by
      rw [hj]; exact Finset.notMem_singleton.mpr hkj
    have heq : P.1 k = Q.1 k := by
      by_contra hne; exact hk_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
    simp [hkj, heq]

/-- Adjacency in `configGraph C` holds iff there is a unique `j` with `Q = flipVertex P j`. -/
theorem configGraph_adj_iff_existsUnique_flipVertex {C : ℕ} {P Q : ↥(configFinset C)} :
    (configGraph C).Adj P Q ↔ ∃! j : Fin C, Q = flipVertex P j := by
  rw [configGraph_adj_iff_exists_flipVertex]
  refine ⟨?_, fun ⟨j, hj, _⟩ ↦ ⟨j, hj⟩⟩
  rintro ⟨j, rfl⟩; exact ⟨j, rfl, fun k hk ↦ flipVertex_injective P hk.symm⟩

/-! ### Neighbor set, exact neighbor count `C`, and `C`-regularity -/

/-- The neighbor set of `P` in `configGraph C` is precisely `Set.range (flipVertex P)`. -/
theorem neighborSet_configGraph_eq_range_flipVertex {C : ℕ} (P : ↥(configFinset C)) :
    (configGraph C).neighborSet P = Set.range (flipVertex P) := by
  ext Q; simp [SimpleGraph.mem_neighborSet, configGraph_adj_iff_exists_flipVertex, eq_comm]

/-- Every vertex `P` in `configGraph C` has `((configGraph C).neighborSet P).ncard = C`. -/
@[simp]
theorem ncard_neighborSet_configGraph {C : ℕ} (P : ↥(configFinset C)) :
    ((configGraph C).neighborSet P).ncard = C := by
  rw [neighborSet_configGraph_eq_range_flipVertex,
    Set.ncard_range_of_injective (flipVertex_injective P), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Every vertex `P` in `configGraph C` has `Nat.card ((configGraph C).neighborSet P) = C`. -/
theorem card_neighborSet_configGraph {C : ℕ} (P : ↥(configFinset C)) :
    Nat.card ((configGraph C).neighborSet P) = C := by
  rw [Nat.card_coe_set_eq, ncard_neighborSet_configGraph]

/-- Every configuration vertex `P` in `configGraph C` has graph degree `C`. -/
@[simp]
theorem degree_configGraph {C : ℕ} [DecidableRel (configGraph C).Adj]
    (P : ↥(configFinset C)) : (configGraph C).degree P = C := by
  rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_configGraph]

/-- The configuration graph `configGraph C` is `C`-regular. -/
theorem isRegularOfDegree_configGraph (C : ℕ) [DecidableRel (configGraph C).Adj] :
    (configGraph C).IsRegularOfDegree C := fun P ↦ degree_configGraph P

/-! ### Level step along edges and connectedness -/

/-- Adjacent configurations in `configGraph C` differ in level by exactly `±1`. -/
theorem configLevel_step_of_adj {C : ℕ} {P Q : ↥(configFinset C)}
    (h : (configGraph C).Adj P Q) :
    configLevel Q.1 = configLevel P.1 + 1 ∨ configLevel P.1 = configLevel Q.1 + 1 := by
  obtain ⟨j, rfl⟩ := configGraph_adj_iff_exists_flipVertex.mp h
  rcases isConfig_coe P j with hj | hj
  · exact Or.inl (configLevel_flipConfig_of_eq_neg_one hj)
  · exact Or.inr (configLevel_flipConfig_of_eq_one hj).symm

/-- Flipping one differing coordinate `j` removes `j` from the differing-coordinate set. -/
private theorem filter_ne_flipVertex_eq_erase {C : ℕ} (P Q : ↥(configFinset C)) {j : Fin C}
    (hj : P.1 j ≠ Q.1 j) :
    (Finset.univ.filter fun k : Fin C ↦ (flipVertex P j).1 k ≠ Q.1 k) =
      (Finset.univ.filter fun k : Fin C ↦ P.1 k ≠ Q.1 k).erase j := by
  ext k; rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
  by_cases hkj : k = j
  · subst hkj
    have hneg : -P.1 k = Q.1 k := by
      rcases isConfig_coe P k with hp | hp <;> rcases isConfig_coe Q k with hq | hq
      · exact False.elim (hj (hp.trans hq.symm))
      · norm_num [hp, hq]
      · norm_num [hp, hq]
      · exact False.elim (hj (hp.trans hq.symm))
    simp [hneg]
  · simp [hkj]

/-- Inductive walk construction of exact Hamming length preserving all common coordinates. -/
private theorem exists_walk_of_card_diff {C : ℕ} :
    ∀ (d : ℕ) (P Q : ↥(configFinset C)),
      (Finset.univ.filter fun j : Fin C ↦ P.1 j ≠ Q.1 j).card = d →
      ∃ w : (configGraph C).Walk P Q,
        w.length = d ∧ ∀ R ∈ w.support, ∀ k : Fin C, P.1 k = Q.1 k → R.1 k = P.1 k
  | 0, P, Q, hd => by
    have hempty : (Finset.univ.filter fun j : Fin C ↦ P.1 j ≠ Q.1 j) = ∅ :=
      Finset.card_eq_zero.mp hd
    have hPQ : P = Q := Subtype.ext <| funext fun j ↦ by
      by_contra hne
      exact Finset.notMem_empty j (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    subst hPQ; refine ⟨SimpleGraph.Walk.nil, rfl, fun R hR _ _ ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hR; rw [hR]
  | d + 1, P, Q, hd => by
    obtain ⟨j, hj_mem⟩ := Finset.card_pos.mp (by omega : 0 <
      (Finset.univ.filter fun j : Fin C ↦ P.1 j ≠ Q.1 j).card)
    have hj_ne : P.1 j ≠ Q.1 j := (Finset.mem_filter.mp hj_mem).2
    let P' : ↥(configFinset C) := flipVertex P j
    have hcard' : (Finset.univ.filter fun k : Fin C ↦ P'.1 k ≠ Q.1 k).card = d := by
      rw [filter_ne_flipVertex_eq_erase P Q hj_ne, Finset.card_erase_of_mem hj_mem]; omega
    obtain ⟨w', hw'_len, hw'_supp⟩ := exists_walk_of_card_diff d P' Q hcard'
    refine ⟨SimpleGraph.Walk.cons (configGraph_adj_flipVertex P j) w', by simp [hw'_len], ?_⟩
    intro R hR k hPQk
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hR
    rcases hR with rfl | hR'
    · rfl
    · have hkj : k ≠ j := by rintro rfl; exact hj_ne hPQk
      have hP'k : P'.1 k = P.1 k := flipConfig_apply_ne P.1 hkj
      rw [hw'_supp R hR' k (hP'k.trans hPQk), hP'k]

/-- Between any two configuration vertices `P, Q : ↥(configFinset C)`, there is a walk in
`configGraph C` of length equal to their Hamming distance preserving all common coordinates. -/
theorem exists_walk_length_eq_card_diff {C : ℕ} (P Q : ↥(configFinset C)) :
    ∃ w : (configGraph C).Walk P Q,
      w.length = (Finset.univ.filter fun j : Fin C ↦ P.1 j ≠ Q.1 j).card ∧
        ∀ R ∈ w.support, ∀ k : Fin C, P.1 k = Q.1 k → R.1 k = P.1 k :=
  exists_walk_of_card_diff _ P Q rfl

/-- Between any two `Ch`-admissible vertices `P, Q`, there is a shortest-length walk in
`configGraph C` all of whose vertices remain `Ch`-admissible. -/
theorem exists_hardAdmissible_walk {C : ℕ} {Ch : Finset (Fin C)} {P Q : ↥(configFinset C)}
    (hP : IsHardAdmissible Ch P.1) (hQ : IsHardAdmissible Ch Q.1) :
    ∃ w : (configGraph C).Walk P Q,
      w.length = (Finset.univ.filter fun j : Fin C ↦ P.1 j ≠ Q.1 j).card ∧
        ∀ R ∈ w.support, IsHardAdmissible Ch R.1 := by
  obtain ⟨w, hw_len, hw_supp⟩ := exists_walk_length_eq_card_diff P Q
  refine ⟨w, hw_len, fun R hR ↦ ⟨isConfig_coe R, fun k hk ↦ ?_⟩⟩
  rw [hw_supp R hR k ((hP.2 k hk).trans (hQ.2 k hk).symm)]; exact hP.2 k hk

/-- Every pair of vertices `P, Q : ↥(configFinset C)` is mutually reachable in `configGraph C`. -/
theorem reachable_configGraph {C : ℕ} (P Q : ↥(configFinset C)) :
    (configGraph C).Reachable P Q :=
  let ⟨w, _, _⟩ := exists_walk_length_eq_card_diff P Q; ⟨w⟩

/-- `configGraph C` is preconnected for every `C : ℕ`. -/
theorem preconnected_configGraph (C : ℕ) : (configGraph C).Preconnected :=
  fun P Q ↦ reachable_configGraph P Q

/-- The configuration graph `configGraph C` is connected for every `C : ℕ`. -/
theorem connected_configGraph (C : ℕ) : (configGraph C).Connected where
  preconnected := preconnected_configGraph C

end Papers.arxiv_2502_12005
