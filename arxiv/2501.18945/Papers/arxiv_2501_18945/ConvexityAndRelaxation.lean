module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Joschka Boedecker, "Solving
   Inverse Problem for Multi-armed Bandits via Convex Optimization", arXiv:2501.18945 (v3),
   https://arxiv.org/abs/2501.18945. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18945.Model
public import Mathlib.Analysis.Convex.Function

import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Convexity Analysis and Convex Relaxation for Inverse Multi-Armed Bandits

Formalization of Sections 2.1 and 2.2 of Hao Zhu and Joschka Boedecker, *"Solving Inverse Problem
for Multi-armed Bandits via Convex Optimization"* (`arXiv:2501.18945v3`), proved under standard
Lean axioms.

## Main declarations

- `convexOn_logSumExp_sub_dotProduct`, `convexOn_imabObjective`: convexity of the single-step
  negative log-likelihood `x ↦ log ∑ᵢ exp(xᵢ) - yᵀ x` and of `imabObjective y` on `Set.univ`
  when every `y(t)` is a standard basis vector.
- `matrixTrajectoryLinearMap`, `convexOn_matrixObjective`, `convexOn_matrixObjective_on`:
  linearity of `G ↦ diag(G Ũ(·))` and convexity of `matrixObjective y u` on `Set.univ` and on
  any convex set.
- `kernelMatrix_not_affineOn_feasible`: non-affinity of `(α, β) ↦ F` on the feasible parameter
  domain `IsParamFeasible`.
- `imabObjective_not_convexOn_feasible`: non-convexity of the original IMAB objective
  `(α, β) ↦ imabObjective y (valueTrajectory α β u)` on the feasible parameter domain, proved
  via an explicit two-arm, two-step bandit instance.
- `ExpDecaySet`, `MonotoneDecaySet`, `convex_monotoneDecaySet`,
  `kernelMatrix_mem_expDecaySet`, `expDecaySet_subset_monotoneDecaySet`,
  `exists_monotoneDecaySet_not_mem_expDecaySet`: the exponential-decay feasible set `C` and its
  convex monotone-decay relaxation `D` (`C ⊆ D`, with strict inclusion for `n ≥ 3`).
- `exists_isParamFeasible_kernelMatrix_eq_of_lt_one`, `exists_expDecaySet_not_range_kernelMatrix`,
  `sInf_matrixObjective_image_kernelMatrix_eq_expDecaySet`: exact recovery of `G ∈ C` when
  `G_{i,0} > 0 → ηᵢ < 1`, boundary non-surjectivity at `ηᵢ = 1`, and equality of infima over
  `Image(kernelMatrix)` and `ExpDecaySet`.
- `relaxation_le_imabObjective`, `MultiMonotoneDecaySet`, `multiSubrewardMatrixObjective`,
  `convexOn_multiSubrewardMatrixObjective`, `multiSubreward_relaxation_le_objective`:
  relaxation lower bounds for Problem `(2.1)` and its multi-subreward extension `(1.6)`.

## Source correspondence

- `convexOn_logSumExp_sub_dotProduct`, `convexOn_imabObjective`:
  `main.tex`, Section 2.1 (displayed log-sum-exp form of `J` after Eq. `(2.4)`).
- `kernelMatrix_not_affineOn_feasible`, `imabObjective_not_convexOn_feasible`:
  `main.tex`, Section 2.1, Eq. `(2.5)`.
- `ExpDecaySet`, `MonotoneDecaySet`, `convex_monotoneDecaySet`,
  `expDecaySet_subset_monotoneDecaySet`, `relaxation_le_imabObjective`:
  `main.tex`, Section 2.2, Eqs. `(2.6)`, `(2.7)`, `(2.8)`, and `(2.9)`.
- `multiSubrewardMatrixObjective`, `convexOn_multiSubrewardMatrixObjective`,
  `multiSubreward_relaxation_le_objective`:
  `main.tex`, Section 2 (extending Problem `(1.6)` from Section 1.1).
-/

public section

namespace Papers.arxiv_2501_18945

open scoped Matrix

/-! ### Convexity of the negative log-likelihood and matrix-parameterized objective -/

private noncomputable def dotLinearMap {m : ℕ} (y : Fin m → ℝ) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun x := y ⬝ᵥ x
  map_add' x₁ x₂ := dotProduct_add y x₁ x₂
  map_smul' c x := by simp [dotProduct_smul]

private theorem convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (convexOn_const (0 : ℝ) hS : ConvexOn ℝ S (fun _ : E ↦ (0 : ℝ)))
  | @insert a s ha ih =>
    have hsum :
        (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convexity of the single-step negative log-likelihood `x ↦ log ∑ᵢ exp(xᵢ) - yᵀ x` on
`Set.univ` for any nonempty arm set (`[NeZero m]`). -/
theorem convexOn_logSumExp_sub_dotProduct {m : ℕ} [NeZero m] (y : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (fun x : Fin m → ℝ ↦ Finset.univ.logSumExp x - y ⬝ᵥ x) :=
  (Finset.convexOn_univ_logSumExp Finset.univ_nonempty).sub
    ((dotLinearMap y).concaveOn convex_univ)

/-- Convexity of the trajectory negative log-likelihood `imabObjective y : (Fin n → Fin m → ℝ) → ℝ`
on `Set.univ` whenever every `y(t)` is a standard basis vector. -/
theorem convexOn_imabObjective {m n : ℕ} {y : Fin n → Fin m → ℝ}
    (hy : ∀ t : Fin n, IsOneHotAction (y t)) :
    ConvexOn ℝ Set.univ (imabObjective y) := by
  have heq :
      imabObjective y =
        fun x : Fin n → Fin m → ℝ ↦ ∑ t : Fin n, (Finset.univ.logSumExp (x t) - y t ⬝ᵥ x t) := by
    ext x
    exact imabObjective_eq_sum_logSumExp_sub hy x
  rw [heq]
  refine convexOn_finset_sum convex_univ Finset.univ fun t _ ↦ ?_
  rcases isOneHotAction_iff.mp (hy t) with ⟨a, _⟩
  let _ : NeZero m := ⟨Nat.ne_of_gt (Fin.pos a)⟩
  let projT : (Fin n → Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin m → ℝ) t
  have hcomp :
      (fun x : Fin n → Fin m → ℝ ↦ Finset.univ.logSumExp (x t) - y t ⬝ᵥ x t) =
        (fun v : Fin m → ℝ ↦ Finset.univ.logSumExp v - y t ⬝ᵥ v) ∘ projT := rfl
  rw [hcomp]
  simpa using (convexOn_logSumExp_sub_dotProduct (y t)).comp_affineMap projT.toAffineMap

/-- The matrix-to-trajectory map `G ↦ diag(G Ũ(·))` as an `ℝ`-linear map. -/
def matrixTrajectoryLinearMap {m n : ℕ} (u : Fin n → Fin m → ℝ) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] (Fin n → Fin m → ℝ) where
  toFun G := matrixTrajectory G u
  map_add' G₁ G₂ := by
    ext t i
    simp [matrixTrajectory_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c G := by
    ext t i
    simp [matrixTrajectory_apply, mul_assoc, Finset.mul_sum]

@[simp]
lemma matrixTrajectoryLinearMap_apply {m n : ℕ} (u : Fin n → Fin m → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    matrixTrajectoryLinearMap u G = matrixTrajectory G u := by
  unfold matrixTrajectoryLinearMap; rfl

/-- Convexity of the matrix-parameterized objective `matrixObjective y u` on `Set.univ`. -/
theorem convexOn_matrixObjective {m n : ℕ} {y : Fin n → Fin m → ℝ}
    (hy : ∀ t : Fin n, IsOneHotAction (y t)) (u : Fin n → Fin m → ℝ) :
    ConvexOn ℝ Set.univ (matrixObjective y u) := by
  have hcomp : matrixObjective y u = imabObjective y ∘ matrixTrajectoryLinearMap u := by
    ext G
    rw [Function.comp_apply, matrixTrajectoryLinearMap_apply, matrixObjective_def]
  rw [hcomp]
  simpa using (convexOn_imabObjective hy).comp_affineMap
    (matrixTrajectoryLinearMap u).toAffineMap

/-- Convexity of `matrixObjective y u` on any convex subset `S` of `Matrix (Fin m) (Fin n) ℝ`. -/
theorem convexOn_matrixObjective_on {m n : ℕ} {y : Fin n → Fin m → ℝ}
    (hy : ∀ t : Fin n, IsOneHotAction (y t)) (u : Fin n → Fin m → ℝ)
    {S : Set (Matrix (Fin m) (Fin n) ℝ)} (hS : Convex ℝ S) :
    ConvexOn ℝ S (matrixObjective y u) :=
  (convexOn_matrixObjective hy u).subset (Set.subset_univ S) hS

/-! ### Non-affinity of `(α, β) ↦ F` and non-convexity of the original IMAB problem -/

/-- For any `[NeZero m] [NeZero n]`, the parameter-to-kernel transformation
`(α, β) ↦ kernelMatrix α β` is not affine on the feasible parameter domain `IsParamFeasible`. -/
theorem kernelMatrix_not_affineOn_feasible (m n : ℕ) [NeZero m] [NeZero n] :
    ∃ p₁ p₂ : (Fin m → ℝ) × (Fin m → ℝ),
      IsParamFeasible p₁.1 p₁.2 ∧ IsParamFeasible p₂.1 p₂.2 ∧
      kernelMatrix (n := n) ((1 / 2 : ℝ) • p₁.1 + (1 / 2 : ℝ) • p₂.1)
          ((1 / 2 : ℝ) • p₁.2 + (1 / 2 : ℝ) • p₂.2) ≠
        (1 / 2 : ℝ) • kernelMatrix (n := n) p₁.1 p₁.2 +
          (1 / 2 : ℝ) • kernelMatrix (n := n) p₂.1 p₂.2 := by
  refine ⟨(0, 0), (fun _ ↦ 1, fun _ ↦ 2), ?_, ?_, ?_⟩
  · rw [isParamFeasible_iff]
    exact ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ le_rfl⟩
  · rw [isParamFeasible_iff]
    exact ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ by norm_num⟩
  · intro heq
    let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hval := congrFun (congrFun heq i₀) j₀
    simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, kernelMatrix_apply, one_mul] at hval
    norm_num at hval

/-- There exist a two-arm, two-step bandit instance `(y, u)` with valid one-hot actions and two
feasible parameter pairs `p₁, p₂` for which the original IMAB objective
`p ↦ imabObjective y (valueTrajectory p.1 p.2 u)` violates midpoint convexity. -/
theorem imabObjective_not_convexOn_feasible :
    ∃ (y u : Fin 2 → Fin 2 → ℝ) (p₁ p₂ : (Fin 2 → ℝ) × (Fin 2 → ℝ)),
      (∀ t : Fin 2, IsOneHotAction (y t)) ∧
      IsParamFeasible p₁.1 p₁.2 ∧ IsParamFeasible p₂.1 p₂.2 ∧
      ¬ (imabObjective y
            (valueTrajectory ((1 / 2 : ℝ) • p₁.1 + (1 / 2 : ℝ) • p₂.1)
              ((1 / 2 : ℝ) • p₁.2 + (1 / 2 : ℝ) • p₂.2) u) ≤
          (1 / 2 : ℝ) * imabObjective y (valueTrajectory p₁.1 p₁.2 u) +
            (1 / 2 : ℝ) * imabObjective y (valueTrajectory p₂.1 p₂.2 u)) := by
  let y : Fin 2 → Fin 2 → ℝ := fun _ ↦ oneHotAction 2 1
  let u : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
  let p₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (0, fun _ ↦ 4)
  let p₂ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 1, 0)
  refine ⟨y, u, p₁, p₂, fun _ ↦ isOneHotAction_oneHotAction 2 1, ?_, ?_, ?_⟩
  · rw [isParamFeasible_iff]
    exact ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by norm_num⟩
  · rw [isParamFeasible_iff]
    exact ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ le_rfl⟩
  · have hy : ∀ t : Fin 2, IsOneHotAction (y t) := fun _ ↦ isOneHotAction_oneHotAction 2 1
    have hIic0 : (Finset.Iic (0 : Fin 2)) = {0} := by decide
    have hIic1 : (Finset.Iic (1 : Fin 2)) = {0, 1} := by decide
    have hJ1 : imabObjective y (valueTrajectory p₁.1 p₁.2 u) = 2 * Real.log 2 := by
      rw [imabObjective_eq_sum_logSumExp_sub hy, Fin.sum_univ_two]
      simp [y, u, p₁, Finset.logSumExp_def, valueTrajectory_apply]
      ring
    have hJ2 : imabObjective y (valueTrajectory p₂.1 p₂.2 u) = 2 * Real.log 2 := by
      rw [imabObjective_eq_sum_logSumExp_sub hy, Fin.sum_univ_two]
      simp [y, u, p₂, Finset.logSumExp_def, valueTrajectory_apply]
      ring
    have hJmid :
        imabObjective y
            (valueTrajectory ((1 / 2 : ℝ) • p₁.1 + (1 / 2 : ℝ) • p₂.1)
              ((1 / 2 : ℝ) • p₁.2 + (1 / 2 : ℝ) • p₂.2) u) =
          Real.log (Real.exp 1 + 1) + Real.log (Real.exp (1 / 2 : ℝ) + 1) := by
      rw [imabObjective_eq_sum_logSumExp_sub hy, Fin.sum_univ_two]
      simp [y, u, p₁, p₂, Finset.logSumExp_def, valueTrajectory_apply, hIic0, hIic1]
      norm_num
    have hlt1 : Real.log 2 < Real.log (Real.exp 1 + 1) := by
      refine Real.log_lt_log (by norm_num) ?_
      have hexp : (1 : ℝ) < Real.exp 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have hlt2 : Real.log 2 < Real.log (Real.exp (1 / 2 : ℝ) + 1) := by
      refine Real.log_lt_log (by norm_num) ?_
      have hexp : (1 : ℝ) < Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by norm_num)
      linarith
    rw [hJ1, hJ2, hJmid]
    linarith

/-! ### Exponential-decay set `C` and convex monotone-decay relaxation `D` -/

/-- Feasible matrix set `C` of Eqs. `(2.6)`–`(2.7)`: componentwise nonnegative matrices
`G ∈ ℝ^{m × n}` whose columns satisfy `g̃_{j+1} = diag(η) g̃_j` for some `0 ≤ η ≤ 1`. -/
def ExpDecaySet (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {G | (∀ i j, 0 ≤ G i j) ∧
    ∃ η : Fin m → ℝ, (∀ i, 0 ≤ η i ∧ η i ≤ 1) ∧
      ∀ i (j : ℕ) (hj : j + 1 < n), G i ⟨j + 1, hj⟩ = η i * G i ⟨j, Nat.lt_of_succ_lt hj⟩}

lemma expDecaySet_def (m n : ℕ) :
    ExpDecaySet m n =
      {G | (∀ i j, 0 ≤ G i j) ∧
        ∃ η : Fin m → ℝ, (∀ i, 0 ≤ η i ∧ η i ≤ 1) ∧
          ∀ i (j : ℕ) (hj : j + 1 < n),
            G i ⟨j + 1, hj⟩ = η i * G i ⟨j, Nat.lt_of_succ_lt hj⟩} := by
  unfold ExpDecaySet; rfl

lemma expDecaySet_iff {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} :
    G ∈ ExpDecaySet m n ↔
      (∀ i j, 0 ≤ G i j) ∧
        ∃ η : Fin m → ℝ, (∀ i, 0 ≤ η i ∧ η i ≤ 1) ∧
          ∀ i (j : ℕ) (hj : j + 1 < n),
            G i ⟨j + 1, hj⟩ = η i * G i ⟨j, Nat.lt_of_succ_lt hj⟩ :=
  Iff.rfl

/-- Convex-relaxed feasible matrix set `D` of Eqs. `(2.8)`–`(2.9)`: componentwise nonnegative
matrices `G ∈ ℝ^{m × n}` whose columns are componentwise non-increasing (`g̃₁ ≥ ... ≥ g̃ₙ`). -/
def MonotoneDecaySet (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {G | (∀ i j, 0 ≤ G i j) ∧
    ∀ i (j : ℕ) (hj : j + 1 < n), G i ⟨j + 1, hj⟩ ≤ G i ⟨j, Nat.lt_of_succ_lt hj⟩}

lemma monotoneDecaySet_def (m n : ℕ) :
    MonotoneDecaySet m n =
      {G | (∀ i j, 0 ≤ G i j) ∧
        ∀ i (j : ℕ) (hj : j + 1 < n), G i ⟨j + 1, hj⟩ ≤ G i ⟨j, Nat.lt_of_succ_lt hj⟩} := by
  unfold MonotoneDecaySet; rfl

lemma monotoneDecaySet_iff {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} :
    G ∈ MonotoneDecaySet m n ↔
      (∀ i j, 0 ≤ G i j) ∧
        ∀ i (j : ℕ) (hj : j + 1 < n), G i ⟨j + 1, hj⟩ ≤ G i ⟨j, Nat.lt_of_succ_lt hj⟩ :=
  Iff.rfl

/-- The relaxed feasible matrix set `MonotoneDecaySet m n` (`D` in Eqs. `(2.8)`–`(2.9)`) is
convex. -/
theorem convex_monotoneDecaySet (m n : ℕ) :
    Convex ℝ (MonotoneDecaySet m n) := by
  intro G₁ hG₁ G₂ hG₂ a b ha hb _
  rw [monotoneDecaySet_iff] at hG₁ hG₂ ⊢
  refine ⟨fun i j ↦ ?_, fun i j hj ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hG₁.1 i j)) (mul_nonneg hb (hG₂.1 i j))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hG₁.2 i j hj) ha)
      (mul_le_mul_of_nonneg_left (hG₂.2 i j hj) hb)

/-- Every feasible parameter pair `(α, β)` produces a kernel matrix `F = kernelMatrix α β` in
`ExpDecaySet m n` with decay factor `ηᵢ = 1 - αᵢ`. -/
theorem kernelMatrix_mem_expDecaySet {m n : ℕ} {α β : Fin m → ℝ}
    (hparam : IsParamFeasible α β) :
    kernelMatrix α β ∈ ExpDecaySet m n := by
  rw [isParamFeasible_iff] at hparam
  rw [expDecaySet_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ 1 - α i, fun i ↦ ?_, fun i j hj ↦ ?_⟩
  · rw [kernelMatrix_apply]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (hparam.1 i).2) j.1)
      (mul_nonneg (hparam.1 i).1 (hparam.2 i))
  · exact ⟨sub_nonneg.mpr (hparam.1 i).2, sub_le_self 1 (hparam.1 i).1⟩
  · simp only [kernelMatrix_apply, pow_succ', mul_assoc]

/-- Inclusion `C ⊆ D`: every exponentially decaying nonnegative matrix is componentwise
monotone decaying along each row. -/
theorem expDecaySet_subset_monotoneDecaySet (m n : ℕ) :
    ExpDecaySet m n ⊆ MonotoneDecaySet m n := by
  intro G hG
  rw [expDecaySet_iff] at hG
  rw [monotoneDecaySet_iff]
  rcases hG with ⟨hnonneg, η, hη01, hrec⟩
  refine ⟨hnonneg, fun i j hj ↦ ?_⟩
  rw [hrec i j hj]
  calc
    η i * G i ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1 * G i ⟨j, Nat.lt_of_succ_lt hj⟩ :=
      mul_le_mul_of_nonneg_right (hη01 i).2 (hnonneg i _)
    _ = G i ⟨j, Nat.lt_of_succ_lt hj⟩ := one_mul _

/-- Strict inclusion `C ⊊ D` whenever `m ≥ 1` and `n ≥ 3`: the step-decay matrix with entries
`1` in the first two columns and `0` thereafter belongs to `MonotoneDecaySet m n` but not
`ExpDecaySet m n`. -/
theorem exists_monotoneDecaySet_not_mem_expDecaySet (m n : ℕ) [NeZero m] (hn : 3 ≤ n) :
    ∃ G : Matrix (Fin m) (Fin n) ℝ, G ∈ MonotoneDecaySet m n ∧ G ∉ ExpDecaySet m n := by
  let G : Matrix (Fin m) (Fin n) ℝ := fun _ j ↦ if j.1 ≤ 1 then 1 else 0
  refine ⟨G, ?_, ?_⟩
  · rw [monotoneDecaySet_iff]
    refine ⟨fun _ j ↦ ?_, fun _ j hj ↦ ?_⟩
    · dsimp [G]
      split_ifs <;> norm_num
    · dsimp [G]
      by_cases hj1 : j + 1 ≤ 1
      · have hj0 : j ≤ 1 := by omega
        simp [hj1, hj0]
      · simp only [hj1, ↓reduceIte]
        split_ifs <;> norm_num
  · intro hG
    rw [expDecaySet_iff] at hG
    rcases hG with ⟨_, η, _, hrec⟩
    let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    have h01 := hrec i₀ 0 (by omega)
    have h12 := hrec i₀ 1 (by omega)
    dsimp [G] at h01 h12
    norm_num at h01 h12
    linarith

/-! ### Exact and asymptotic correspondence between `Image(kernelMatrix)` and `ExpDecaySet` -/

private lemma expDecay_entry_eq_pow {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    {η : Fin m → ℝ}
    (hrec : ∀ i (j : ℕ) (hj : j + 1 < n),
      G i ⟨j + 1, hj⟩ = η i * G i ⟨j, Nat.lt_of_succ_lt hj⟩)
    (i : Fin m) (j : ℕ) (hj : j < n) :
    G i ⟨j, hj⟩ = η i ^ j * G i ⟨0, Nat.zero_lt_of_lt hj⟩ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hrec i j hj, ih (Nat.lt_of_succ_lt hj), pow_succ', mul_assoc]

/-- Any `G ∈ ExpDecaySet m n` whose decay witness satisfies `ηᵢ < 1` whenever `G_{i,0} > 0`
lies in the exact range of `kernelMatrix` on `IsParamFeasible`. -/
theorem exists_isParamFeasible_kernelMatrix_eq_of_lt_one {m n : ℕ} (hn : 0 < n)
    {G : Matrix (Fin m) (Fin n) ℝ}
    (hnonneg : ∀ i j, 0 ≤ G i j)
    {η : Fin m → ℝ} (hη01 : ∀ i, 0 ≤ η i ∧ η i ≤ 1)
    (hrec : ∀ i (j : ℕ) (hj : j + 1 < n),
      G i ⟨j + 1, hj⟩ = η i * G i ⟨j, Nat.lt_of_succ_lt hj⟩)
    (hlt : ∀ i, 0 < G i ⟨0, hn⟩ → η i < 1) :
    ∃ α β : Fin m → ℝ, IsParamFeasible α β ∧ kernelMatrix α β = G := by
  classical
  let α : Fin m → ℝ := fun i ↦ if G i ⟨0, hn⟩ = 0 then 1 else 1 - η i
  let β : Fin m → ℝ := fun i ↦ if G i ⟨0, hn⟩ = 0 then 0 else G i ⟨0, hn⟩ / (1 - η i)
  refine ⟨α, β, ?_, ?_⟩
  · rw [isParamFeasible_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp [α]
      split_ifs with h0
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨sub_nonneg.mpr (hη01 i).2, sub_le_self 1 (hη01 i).1⟩
    · dsimp [β]
      split_ifs with h0
      · exact le_rfl
      · have hpos : 0 < G i ⟨0, hn⟩ := lt_of_le_of_ne (hnonneg i ⟨0, hn⟩) (Ne.symm h0)
        exact div_nonneg hpos.le (sub_nonneg.mpr (hη01 i).2)
  · ext i j
    rw [kernelMatrix_apply]
    dsimp [α, β]
    split_ifs with h0
    · simp [h0, expDecay_entry_eq_pow hrec i j.1 j.2]
    · have hpos : 0 < G i ⟨0, hn⟩ := lt_of_le_of_ne (hnonneg i ⟨0, hn⟩) (Ne.symm h0)
      have hne : 1 - η i ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hlt i hpos))
      have hsub : 1 - (1 - η i) = η i := sub_sub_cancel 1 (η i)
      rw [hsub, mul_div_cancel₀ _ hne, ← expDecay_entry_eq_pow hrec i j.1 j.2]

/-- Boundary distinction at `η = 1`: even for `m = 1, n = 2`, the constant matrix `G = 1` lies
in `ExpDecaySet 1 2` (with `η = 1`) yet is not in the exact image of `kernelMatrix` on
`IsParamFeasible`. -/
theorem exists_expDecaySet_not_range_kernelMatrix :
    ∃ G : Matrix (Fin 1) (Fin 2) ℝ,
      G ∈ ExpDecaySet 1 2 ∧ ¬ ∃ α β : Fin 1 → ℝ, IsParamFeasible α β ∧ kernelMatrix α β = G := by
  let G : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ 1
  refine ⟨G, ?_, ?_⟩
  · rw [expDecaySet_iff]
    refine ⟨fun _ _ ↦ zero_le_one, fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ j hj ↦ ?_⟩
    simp [G]
  · rintro ⟨α, β, _, hG⟩
    have h0 := congrFun (congrFun hG 0) 0
    have h1 := congrFun (congrFun hG 0) 1
    simp only [G, kernelMatrix_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_one,
      pow_one] at h0 h1
    rw [h0, mul_one] at h1
    have hα : α 0 = 0 := by linarith
    rw [hα, zero_mul] at h0
    exact zero_ne_one h0

private theorem continuous_finset_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_matrixObjective {m n : ℕ} {y : Fin n → Fin m → ℝ}
    (hy : ∀ t : Fin n, IsOneHotAction (y t)) (u : Fin n → Fin m → ℝ) :
    Continuous (matrixObjective y u) := by
  have heq :
      matrixObjective y u =
        fun G : Matrix (Fin m) (Fin n) ℝ ↦
          ∑ t : Fin n,
            (Real.log (∑ i : Fin m, Real.exp (matrixTrajectory G u t i)) -
              y t ⬝ᵥ matrixTrajectory G u t) := by
    ext G
    rw [matrixObjective_def, imabObjective_eq_sum_logSumExp_sub hy]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.logSumExp_def]
  rw [heq]
  refine continuous_finset_sum Finset.univ fun t _ ↦ ?_
  have htraj :
      ∀ i : Fin m, Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦ matrixTrajectory G u t i) := by
    intro i
    simp_rw [matrixTrajectory_apply]
    refine continuous_finset_sum Finset.univ fun j _ ↦ ?_
    have hij : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦ G i j) :=
      (continuous_apply j).comp (continuous_apply (A := fun _ : Fin m ↦ Fin n → ℝ) i)
    exact hij.mul continuous_const
  have hsum_pos : ∀ G : Matrix (Fin m) (Fin n) ℝ,
      ∑ i : Fin m, Real.exp (matrixTrajectory G u t i) ≠ 0 := by
    intro G
    rcases isOneHotAction_iff.mp (hy t) with ⟨a, _⟩
    let _ : Nonempty (Fin m) := ⟨a⟩
    exact (Finset.sum_exp_pos Finset.univ_nonempty (matrixTrajectory G u t)).ne'
  refine Continuous.sub ?_ ?_
  · refine continuous_iff_continuousAt.mpr fun G ↦ ?_
    exact (continuous_finset_sum Finset.univ fun i _ ↦
      Real.continuous_exp.comp (htraj i)).continuousAt.log (hsum_pos G)
  · simp_rw [dotProduct]
    exact continuous_finset_sum Finset.univ fun i _ ↦ continuous_const.mul (htraj i)

private lemma tendsto_inv_nat_add_two :
    Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h1
  simpa [one_div] using h2

private theorem exists_tendsto_kernelMatrix_of_mem_expDecaySet {m n : ℕ}
    {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ∈ ExpDecaySet m n) :
    ∃ seq : ℕ → Matrix (Fin m) (Fin n) ℝ,
      (∀ k : ℕ, ∃ α β : Fin m → ℝ, IsParamFeasible α β ∧ seq k = kernelMatrix α β) ∧
      Filter.Tendsto seq Filter.atTop (nhds G) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ ↦ kernelMatrix 0 0, fun _ ↦ ⟨0, 0, ?_, rfl⟩, ?_⟩
    · rw [isParamFeasible_iff]
      exact ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ le_rfl⟩
    · have hsub : kernelMatrix (0 : Fin m → ℝ) 0 = G := by
        ext i j
        exact Fin.elim0 j
      rw [hsub]
      exact tendsto_const_nhds
  · rw [expDecaySet_iff] at hG
    rcases hG with ⟨hnonneg, η, hη01, hrec⟩
    let α : ℕ → Fin m → ℝ := fun k i ↦
      if G i ⟨0, hn⟩ = 0 then 1 else max (1 - η i) (1 / ((k : ℝ) + 2))
    let β : ℕ → Fin m → ℝ := fun k i ↦
      if G i ⟨0, hn⟩ = 0 then 0 else G i ⟨0, hn⟩ / α k i
    refine ⟨fun k ↦ kernelMatrix (α k) (β k), fun k ↦ ⟨α k, β k, ?_, rfl⟩, ?_⟩
    · rw [isParamFeasible_iff]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp [α]
        split_ifs with h0
        · exact ⟨zero_le_one, le_rfl⟩
        · have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have hklt : 1 / ((k : ℝ) + 2) ≤ 1 := by
            rw [div_le_one hkpos]
            linarith [Nat.cast_nonneg (α := ℝ) k]
          exact ⟨le_trans (by positivity) (le_max_right _ _),
            max_le (sub_le_self 1 (hη01 i).1) hklt⟩
      · dsimp [β]
        split_ifs with h0
        · exact le_rfl
        · have hpos : 0 < G i ⟨0, hn⟩ := lt_of_le_of_ne (hnonneg i ⟨0, hn⟩) (Ne.symm h0)
          have hαpos : 0 < α k i := by
            dsimp [α]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
            exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
          exact div_nonneg hpos.le hαpos.le
    · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      by_cases h0 : G i ⟨0, hn⟩ = 0
      · have heq : ∀ k : ℕ, kernelMatrix (α k) (β k) i j = G i j := by
          intro k
          rw [kernelMatrix_apply]
          dsimp [α, β]
          simp [h0, expDecay_entry_eq_pow hrec i j.1 j.2]
        simp_rw [heq]
        exact tendsto_const_nhds
      · have heq : ∀ k : ℕ,
            kernelMatrix (α k) (β k) i j =
              (min (η i) (1 - 1 / ((k : ℝ) + 2))) ^ j.1 * G i ⟨0, hn⟩ := by
          intro k
          rw [kernelMatrix_apply]
          have hαpos : 0 < α k i := by
            dsimp [α]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
            exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
          have hprod : α k i * β k i = G i ⟨0, hn⟩ := by
            dsimp [β]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
            exact mul_div_cancel₀ _ hαpos.ne'
          have h1sub : 1 - α k i = min (η i) (1 - 1 / ((k : ℝ) + 2)) := by
            dsimp [α]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
            rcases le_total (1 - η i) (1 / ((k : ℝ) + 2)) with hle | hge
            · rw [max_eq_right hle, min_eq_right (by linarith)]
            · rw [max_eq_left hge, min_eq_left (by linarith)]
              ring
          rw [h1sub, hprod]
        simp_rw [heq]
        rw [expDecay_entry_eq_pow hrec i j.1 j.2]
        have hlim_sub :
            Filter.Tendsto (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub tendsto_inv_nat_add_two
        have hlim_min :
            Filter.Tendsto (fun k : ℕ ↦ min (η i) (1 - (1 : ℝ) / ((k : ℝ) + 2)))
              Filter.atTop (nhds (η i)) := by
          have hmin := (tendsto_const_nhds (x := η i)).min hlim_sub
          rwa [min_eq_left (hη01 i).2] at hmin
        exact (hlim_min.pow j.1).mul tendsto_const_nhds

/-- Although `Image(kernelMatrix)` on `IsParamFeasible` can differ from `ExpDecaySet m n` on the
boundary `ηᵢ = 1`, `Image(kernelMatrix)` is dense in `ExpDecaySet m n`, so the infimum of the
continuous objective `matrixObjective y u` over `Image(kernelMatrix)` equals its infimum over
`ExpDecaySet m n` (Problems `(2.4)` and `(2.6)` share the same optimal value). -/
theorem sInf_matrixObjective_image_kernelMatrix_eq_expDecaySet {m n : ℕ}
    {y : Fin n → Fin m → ℝ} (hy : ∀ t : Fin n, IsOneHotAction (y t))
    (u : Fin n → Fin m → ℝ) :
    sInf (matrixObjective y u ''
        {G : Matrix (Fin m) (Fin n) ℝ |
          ∃ α β : Fin m → ℝ, IsParamFeasible α β ∧ G = kernelMatrix α β}) =
      sInf (matrixObjective y u '' ExpDecaySet m n) := by
  let S : Set (Matrix (Fin m) (Fin n) ℝ) :=
    {G | ∃ α β : Fin m → ℝ, IsParamFeasible α β ∧ G = kernelMatrix α β}
  have hsub : S ⊆ ExpDecaySet m n := by
    rintro G ⟨α, β, hparam, rfl⟩
    exact kernelMatrix_mem_expDecaySet hparam
  have hbddD : BddBelow (matrixObjective y u '' ExpDecaySet m n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨G, _, rfl⟩
    rw [matrixObjective_def]
    exact imabObjective_nonneg hy _
  have hneS : (matrixObjective y u '' S).Nonempty := by
    refine ⟨matrixObjective y u (kernelMatrix 0 0), kernelMatrix 0 0, ⟨0, 0, ?_, rfl⟩, rfl⟩
    rw [isParamFeasible_iff]
    exact ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ le_rfl⟩
  refine le_antisymm ?_ (csInf_le_csInf hbddD hneS (Set.image_mono hsub))
  refine le_csInf (hneS.mono (Set.image_mono hsub)) ?_
  rintro _ ⟨G, hG, rfl⟩
  rcases exists_tendsto_kernelMatrix_of_mem_expDecaySet hG with ⟨seq, hseqS, hlimG⟩
  have hlimObj :
      Filter.Tendsto (fun k : ℕ ↦ matrixObjective y u (seq k)) Filter.atTop
        (nhds (matrixObjective y u G)) :=
    (continuous_matrixObjective hy u).continuousAt.tendsto.comp hlimG
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlimObj
    (Filter.Eventually.of_forall fun k ↦ ?_)
  exact csInf_le (hbddD.mono (Set.image_mono hsub)) ⟨seq k, hseqS k, rfl⟩

/-! ### Convex relaxation lower bound and multi-subreward extension -/

/-- Relaxation lower bound for Problem `(2.1)`: for any feasible parameter pair `(α, β)`, the
infimum of the convex relaxed problem `(2.9)` over `MonotoneDecaySet m n` is at most
`imabObjective y (valueTrajectory α β u)`. -/
theorem relaxation_le_imabObjective {m n : ℕ} {y : Fin n → Fin m → ℝ}
    (hy : ∀ t : Fin n, IsOneHotAction (y t)) (u : Fin n → Fin m → ℝ)
    {α β : Fin m → ℝ} (hparam : IsParamFeasible α β) :
    sInf (matrixObjective y u '' MonotoneDecaySet m n) ≤
      imabObjective y (valueTrajectory α β u) := by
  have hbdd : BddBelow (matrixObjective y u '' MonotoneDecaySet m n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨G, _, rfl⟩
    rw [matrixObjective_def]
    exact imabObjective_nonneg hy _
  have hmem : kernelMatrix α β ∈ MonotoneDecaySet m n :=
    expDecaySet_subset_monotoneDecaySet m n (kernelMatrix_mem_expDecaySet hparam)
  rw [imabObjective_trajectory_eq_matrix]
  exact csInf_le hbdd ⟨kernelMatrix α β, hmem, rfl⟩

/-- Matrix-parameterized multi-subreward negative log-likelihood objective for Problem `(1.6)`. -/
noncomputable def multiSubrewardMatrixObjective {m n k : ℕ} (y : Fin n → Fin m → ℝ)
    (w : Fin k → ℝ) (u : Fin k → Fin n → Fin m → ℝ)
    (G : Fin k → Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  imabObjective y (multiSubrewardMatrixTrajectory w G u)

lemma multiSubrewardMatrixObjective_def {m n k : ℕ} (y : Fin n → Fin m → ℝ)
    (w : Fin k → ℝ) (u : Fin k → Fin n → Fin m → ℝ)
    (G : Fin k → Matrix (Fin m) (Fin n) ℝ) :
    multiSubrewardMatrixObjective y w u G =
      imabObjective y (multiSubrewardMatrixTrajectory w G u) := by
  unfold multiSubrewardMatrixObjective; rfl

/-- The multi-subreward matrix trajectory `G ↦ ∑ᵣ wᵣ diag(G⁽ʳ⁾ Ũ⁽ʳ⁾(·))` as an `ℝ`-linear map. -/
def multiSubrewardMatrixTrajectoryLinearMap {m n k : ℕ} (w : Fin k → ℝ)
    (u : Fin k → Fin n → Fin m → ℝ) :
    (Fin k → Matrix (Fin m) (Fin n) ℝ) →ₗ[ℝ] (Fin n → Fin m → ℝ) where
  toFun G := multiSubrewardMatrixTrajectory w G u
  map_add' G₁ G₂ := by
    ext t i
    simp only [Pi.add_apply]
    rw [multiSubrewardMatrixTrajectory_def, multiSubrewardMatrixTrajectory_def,
      multiSubrewardMatrixTrajectory_def]
    simp only [Pi.add_apply, matrixTrajectory_apply, Matrix.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib]
  map_smul' c G := by
    ext t i
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [multiSubrewardMatrixTrajectory_def, multiSubrewardMatrixTrajectory_def]
    simp only [Pi.smul_apply, smul_eq_mul, matrixTrajectory_apply, Matrix.smul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

@[simp]
lemma multiSubrewardMatrixTrajectoryLinearMap_apply {m n k : ℕ} (w : Fin k → ℝ)
    (u : Fin k → Fin n → Fin m → ℝ) (G : Fin k → Matrix (Fin m) (Fin n) ℝ) :
    multiSubrewardMatrixTrajectoryLinearMap w u G = multiSubrewardMatrixTrajectory w G u := by
  unfold multiSubrewardMatrixTrajectoryLinearMap; rfl

/-- Convexity of `multiSubrewardMatrixObjective y w u` on `Set.univ`. -/
theorem convexOn_multiSubrewardMatrixObjective {m n k : ℕ} {y : Fin n → Fin m → ℝ}
    (hy : ∀ t : Fin n, IsOneHotAction (y t)) (w : Fin k → ℝ)
    (u : Fin k → Fin n → Fin m → ℝ) :
    ConvexOn ℝ Set.univ (multiSubrewardMatrixObjective y w u) := by
  have hcomp :
      multiSubrewardMatrixObjective y w u =
        imabObjective y ∘ multiSubrewardMatrixTrajectoryLinearMap w u := by
    ext G
    rw [Function.comp_apply, multiSubrewardMatrixTrajectoryLinearMap_apply,
      multiSubrewardMatrixObjective_def]
  rw [hcomp]
  simpa using (convexOn_imabObjective hy).comp_affineMap
    (multiSubrewardMatrixTrajectoryLinearMap w u).toAffineMap

/-- Product monotone-decay feasible set `∏_{r=1}^k D` for the multi-subreward relaxation. -/
def MultiMonotoneDecaySet (m n k : ℕ) : Set (Fin k → Matrix (Fin m) (Fin n) ℝ) :=
  {G | ∀ r : Fin k, G r ∈ MonotoneDecaySet m n}

lemma multiMonotoneDecaySet_def (m n k : ℕ) :
    MultiMonotoneDecaySet m n k = {G | ∀ r : Fin k, G r ∈ MonotoneDecaySet m n} := by
  unfold MultiMonotoneDecaySet; rfl

lemma multiMonotoneDecaySet_iff {m n k : ℕ} {G : Fin k → Matrix (Fin m) (Fin n) ℝ} :
    G ∈ MultiMonotoneDecaySet m n k ↔ ∀ r : Fin k, G r ∈ MonotoneDecaySet m n :=
  Iff.rfl

/-- Convexity of the product monotone-decay set `MultiMonotoneDecaySet m n k`. -/
theorem convex_multiMonotoneDecaySet (m n k : ℕ) :
    Convex ℝ (MultiMonotoneDecaySet m n k) := by
  intro G₁ hG₁ G₂ hG₂ a b ha hb hab r
  exact convex_monotoneDecaySet m n (hG₁ r) (hG₂ r) ha hb hab

/-- Convexity of `multiSubrewardMatrixObjective y w u` restricted to `MultiMonotoneDecaySet`. -/
theorem convexOn_multiSubrewardMatrixObjective_on_monotoneDecay {m n k : ℕ}
    {y : Fin n → Fin m → ℝ} (hy : ∀ t : Fin n, IsOneHotAction (y t))
    (w : Fin k → ℝ) (u : Fin k → Fin n → Fin m → ℝ) :
    ConvexOn ℝ (MultiMonotoneDecaySet m n k) (multiSubrewardMatrixObjective y w u) :=
  (convexOn_multiSubrewardMatrixObjective hy w u).subset
    (Set.subset_univ _) (convex_multiMonotoneDecaySet m n k)

/-- Relaxation lower bound for the multi-subreward IMAB formulation `(1.6)`. -/
theorem multiSubreward_relaxation_le_objective {m n k : ℕ} {y : Fin n → Fin m → ℝ}
    (hy : ∀ t : Fin n, IsOneHotAction (y t)) (w : Fin k → ℝ)
    (u : Fin k → Fin n → Fin m → ℝ) {α β : Fin k → Fin m → ℝ}
    (hparam : ∀ r : Fin k, IsParamFeasible (α r) (β r)) :
    sInf (multiSubrewardMatrixObjective y w u '' MultiMonotoneDecaySet m n k) ≤
      imabObjective y (multiSubrewardTrajectory w α β u) := by
  have hbdd : BddBelow (multiSubrewardMatrixObjective y w u '' MultiMonotoneDecaySet m n k) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨G, _, rfl⟩
    rw [multiSubrewardMatrixObjective_def]
    exact imabObjective_nonneg hy _
  have hmem : (fun r ↦ kernelMatrix (α r) (β r)) ∈ MultiMonotoneDecaySet m n k :=
    fun r ↦ expDecaySet_subset_monotoneDecaySet m n (kernelMatrix_mem_expDecaySet (hparam r))
  rw [multiSubrewardTrajectory_eq_matrix, ← multiSubrewardMatrixObjective_def]
  exact csInf_le hbdd ⟨fun r ↦ kernelMatrix (α r) (β r), hmem, rfl⟩

end Papers.arxiv_2501_18945
