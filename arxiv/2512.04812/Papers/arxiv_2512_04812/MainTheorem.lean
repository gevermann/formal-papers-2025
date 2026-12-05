module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prince Kanhya, Udit Raj, "Construction of
   the Nearest Nonnegative Hankel Matrix for a Prescribed Eigenpair", arXiv:2512.04812,
   https://arxiv.org/abs/2512.04812. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04812.ProblemSetup

/-!
# Nearest Nonnegative Hankel Matrix for a Prescribed Eigenpair: Main Theorem & Algorithm

This module formalizes the main theoretical results and the two-stage optimization algorithm from
Prince Kanhya and Udit Raj, *"Construction of the Nearest Nonnegative Hankel Matrix for a
Prescribed Eigenpair"* (`arXiv:2512.04812v1`), under standard Lean axioms:

1. **Feasibility equivalence** (`theorem_one_feasibility_iff`, `theorem_one_feasible_witness`):
   existence of an admissible entrywise nonnegative Hankel realization `H + ΔH` with
   `(H + ΔH) x = lam • x` is equivalent to `StageAFeasible H lam x`, and every feasible parameter
   vector `z` produces an exact realization via `perturbationMatrix n z`.
2. **Stage A optimality, convexity, existence, and uniqueness**
   (`theorem_one_stageA_realization`, `theorem_one_stageA_min_frobenius`,
   `theorem_one_stageA_norm_eq_sInf`, `theorem_one_stageA_convex`, `theorem_one_stageA_exists`,
   `theorem_one_stageA_unique_of_strictConvexOn`, `theorem_one_stageA_unique_of_posDef_ker`,
   `theorem_one_stageA_existsUnique`): convexity of the Stage A feasible set and objective,
   Frank–Wolfe attainment of global minimizers, minimal Frobenius-norm characterization, and both
   conditional and unconditional uniqueness of the optimal perturbation.
3. **Stage B correctness, residual minimization, existence, and uniqueness**
   (`theorem_one_stageB_convex`, `theorem_one_stageB_exists`, `theorem_one_stageB_optimality`,
   `theorem_one_stageB_unique_of_strictConvexOn`, `theorem_one_stageB_unique_of_posDef_on_diff`,
   `exists_stageBFeasible_diff_zero_quad_of_real`, `theorem_one_stageB_unique_of_kkt_active_face`,
   `theorem_one_stageB_unique_of_real_kkt_active_face`): convexity of Stage B, unconditional
   attainment of global minimizers, minimization of the Euclidean eigenpair residual among all
   entrywise nonnegative Hankel matrices, structural rank obstruction for real `x` (`n ≥ 2`), and
   uniqueness under strict convexity, positive definiteness on feasible differences, or active-face
   KKT positive definiteness.
4. **Relationship between Stage A and Stage B** (`theorem_one_stageA_implies_stageB`,
   `theorem_one_stageB_not_min_frobenius_in_general`): every Stage A minimizer attains zero
   residual and is a Stage B minimizer, whereas when Stage A is infeasible a Stage B minimizer
   need not minimize the Frobenius norm `‖ΔH‖_F`.
5. **Two-stage algorithm** (`twoStageNearestHankel`, `twoStageNearestHankel_def`,
   `twoStageNearestHankel_spec`): unified two-stage procedure selecting Stage A when exact
   realization is feasible and Stage B otherwise, together with full correctness and optimality
   guarantees in both branches.

## Main declarations

- `theorem_one_feasibility_iff`, `theorem_one_feasible_witness`.
- `theorem_one_stageA_realization`, `theorem_one_stageA_min_frobenius`,
  `theorem_one_stageA_norm_eq_sInf`, `theorem_one_stageA_convex`, `theorem_one_stageA_exists`,
  `theorem_one_stageA_unique_of_strictConvexOn`, `theorem_one_stageA_unique_of_posDef_ker`,
  `theorem_one_stageA_existsUnique`.
- `theorem_one_stageB_convex`, `theorem_one_stageB_exists`, `theorem_one_stageB_optimality`,
  `theorem_one_stageB_unique_of_strictConvexOn`, `theorem_one_stageB_unique_of_posDef_on_diff`,
  `exists_stageBFeasible_diff_zero_quad_of_real`, `theorem_one_stageB_unique_of_kkt_active_face`,
  `theorem_one_stageB_unique_of_real_kkt_active_face`.
- `theorem_one_stageA_implies_stageB`, `theorem_one_stageB_not_min_frobenius_in_general`.
- `twoStageNearestHankel`, `twoStageNearestHankel_def`, `twoStageNearestHankel_spec`.

## Source correspondence

- `main.tex`:
  - Section 4 (Main theorem & its proof: feasibility equivalence, Stage A optimality, Stage B
    correctness, and relationship of Stage A and Stage B): `theorem_one_feasibility_iff`,
    `theorem_one_feasible_witness`, `theorem_one_stageA_realization`,
    `theorem_one_stageA_min_frobenius`, `theorem_one_stageA_norm_eq_sInf`,
    `theorem_one_stageA_convex`, `theorem_one_stageA_exists`,
    `theorem_one_stageA_unique_of_strictConvexOn`, `theorem_one_stageA_unique_of_posDef_ker`,
    `theorem_one_stageA_existsUnique`, `theorem_one_stageB_convex`, `theorem_one_stageB_exists`,
    `theorem_one_stageB_optimality`, `theorem_one_stageB_unique_of_strictConvexOn`,
    `theorem_one_stageB_unique_of_posDef_on_diff`,
    `exists_stageBFeasible_diff_zero_quad_of_real`,
    `theorem_one_stageB_unique_of_kkt_active_face`,
    `theorem_one_stageB_unique_of_real_kkt_active_face`,
    `theorem_one_stageA_implies_stageB`, `theorem_one_stageB_not_min_frobenius_in_general`.
  - Section 4, Two-Stage Algorithm: `twoStageNearestHankel`,
    `twoStageNearestHankel_spec`.

## Formalization notes

- For general complex `x ∈ ℂⁿ`, the quadratic-form Hessian of the Stage B objective
  `‖C(x) z - r‖₂²` over `z ∈ ℝ^(2n-1)` is `Re(Cᴴ C)` (`stageBHessianReal x`) rather than `Cᵀ C`.
- For real `x ∈ ℝⁿ` with `n ≥ 2`, `C(x) ∈ ℝ^(n × (2n-1))` has rank at most `n < 2n - 1`, so
  `C(x)ᵀ C(x)` is never positive definite on differences of Stage B feasible vectors
  (`exists_stageBFeasible_diff_zero_quad_of_real`); uniqueness instead holds when `Re(Cᴴ C)` (or
  `C(x)ᵀ C(x)` for real `x`) is positive definite on the active-face critical cone of a KKT point
  (`theorem_one_stageB_unique_of_kkt_active_face`,
  `theorem_one_stageB_unique_of_real_kkt_active_face`). See `Papers/arxiv_2512_04812/README.md`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2512_04812

section PrivateHelpers

private lemma strictConvexOn_quad_of_pos_on_diff {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) {F : Set (ι → ℝ)} (hF : Convex ℝ F)
    (hpos : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → 0 < (u - v) ⬝ᵥ (M *ᵥ (u - v))) :
    StrictConvexOn ℝ F (fun z ↦ z ⬝ᵥ (M *ᵥ z)) := by
  refine ⟨hF, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hsym : ((2 : ℝ) • M).IsSymm := by
    ext i j
    simp [Matrix.transpose_apply, hM.apply i j]
  have hq (z : ι → ℝ) : Optimization.qpObj ((2 : ℝ) • M) 0 z = z ⬝ᵥ (M *ᵥ z) := by
    rw [Optimization.qpObj_def, zero_dotProduct, zero_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    ring
  have hcombo := Optimization.qpObj_combo_eq hsym 0 u v hab
  rw [hq, hq, hq] at hcombo
  have hquad_pos : 0 < (u - v) ⬝ᵥ (((2 : ℝ) • M) *ᵥ (u - v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (by norm_num) (hpos u hu v hv huv)
  have hterm : 0 < (1 / 2 : ℝ) * a * b * ((u - v) ⬝ᵥ (((2 : ℝ) • M) *ᵥ (u - v))) := by
    positivity
  simp only [smul_eq_mul]
  linarith

private lemma eq_of_strictConvexOn_add_linear_min {ι : Type*} [Fintype ι]
    {F : Set (ι → ℝ)} {q : (ι → ℝ) → ℝ} (hstrict : StrictConvexOn ℝ F q)
    (ℓ : ι → ℝ) (c₀ : ℝ) {z₁ z₂ : ι → ℝ} (hz₁ : z₁ ∈ F) (hz₂ : z₂ ∈ F)
    (hmin₁ : ∀ z ∈ F, q z₁ + ℓ ⬝ᵥ z₁ + c₀ ≤ q z + ℓ ⬝ᵥ z + c₀)
    (hmin₂ : ∀ z ∈ F, q z₂ + ℓ ⬝ᵥ z₂ + c₀ ≤ q z + ℓ ⬝ᵥ z + c₀) :
    z₁ = z₂ := by
  by_contra hne
  have hzm_mem : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ ∈ F :=
    hstrict.1 hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
  have hq_lt : q ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) <
      (1 / 2 : ℝ) * q z₁ + (1 / 2 : ℝ) * q z₂ := by
    simpa [smul_eq_mul] using
      hstrict.2 hz₁ hz₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hlin_eq : ℓ ⬝ᵥ ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) =
      (1 / 2 : ℝ) * (ℓ ⬝ᵥ z₁) + (1 / 2 : ℝ) * (ℓ ⬝ᵥ z₂) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hle_zm := hmin₁ _ hzm_mem
  have hle_12 := hmin₁ z₂ hz₂
  have hle_21 := hmin₂ z₁ hz₁
  linarith

end PrivateHelpers

/-! ### 1. Feasibility Equivalence -/

section FeasibilityEquivalence

/-- Feasibility equivalence for exact nonnegative Hankel eigenpair realization: for a Hankel
matrix `H`, there exists a perturbation `ΔH` such that `H + ΔH` is Hankel, entrywise
nonnegative, and realizes `(lam, x)` if and only if `StageAFeasible H lam x` holds. -/
theorem theorem_one_feasibility_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHankelMatrix) (lam : ℂ) (x : Fin n → ℂ) :
    (∃ ΔH : Matrix (Fin n) (Fin n) ℝ,
      (H + ΔH).IsHankelMatrix ∧ EntrywiseNonneg (H + ΔH) ∧
        (H + ΔH).map Complex.ofReal *ᵥ x = lam • x) ↔
      StageAFeasible H lam x := by
  rw [stageAFeasible_iff_exists_isExactRealization]
  refine ⟨?_, ?_⟩
  · rintro ⟨ΔH, hHhat, hnn, heig⟩
    have hΔ : ΔH.IsHankelMatrix := by
      have hsub : ((H + ΔH) - H).IsHankelMatrix :=
        fun i₁ i₂ j₁ j₂ hij ↦ by
          simp only [Matrix.sub_apply, hHhat i₁ i₂ j₁ j₂ hij, hH i₁ i₂ j₁ j₂ hij]
      simpa using hsub
    exact ⟨ΔH, hΔ, hnn, heig⟩
  · rintro ⟨ΔH, hΔ, hnn, heig⟩
    exact ⟨ΔH, hH.add hΔ, hnn, heig⟩

/-- Every Stage A feasible parameter vector `z` yields a Hankel perturbation
`ΔH = perturbationMatrix n z` such that `H + ΔH` is Hankel, entrywise nonnegative, and
satisfies `(H + ΔH) x = lam • x`. -/
theorem theorem_one_feasible_witness {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHankelMatrix) (lam : ℂ) (x : Fin n → ℂ)
    {z : Fin (2 * n - 1) → ℝ} (hz : IsStageAFeasible H lam x z) :
    (perturbationMatrix n z).IsHankelMatrix ∧
      (H + perturbationMatrix n z).IsHankelMatrix ∧
      EntrywiseNonneg (H + perturbationMatrix n z) ∧
      (H + perturbationMatrix n z).map Complex.ofReal *ᵥ x = lam • x := by
  have hreal : IsExactRealization H lam x (perturbationMatrix n z) :=
    (isStageAFeasible_iff_isExactRealization H lam x z).mp hz
  exact ⟨hreal.isHankel, hH.add hreal.isHankel, hreal.nonneg, hreal.eigenpair⟩

end FeasibilityEquivalence

/-! ### 2. Stage A Optimality, Convexity, Existence & Uniqueness -/

section StageAOptimality

/-- Every Stage A global minimizer `zStar` yields a Hankel perturbation
`ΔHStar = perturbationMatrix n zStar` such that `H + ΔHStar` is Hankel, entrywise nonnegative,
and satisfies `(H + ΔHStar) x = lam • x`. -/
theorem theorem_one_stageA_realization {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHankelMatrix) (lam : ℂ) (x : Fin n → ℂ)
    {zStar : Fin (2 * n - 1) → ℝ} (hz : IsStageAMinimizer H lam x zStar) :
    (perturbationMatrix n zStar).IsHankelMatrix ∧
      (H + perturbationMatrix n zStar).IsHankelMatrix ∧
      EntrywiseNonneg (H + perturbationMatrix n zStar) ∧
      (H + perturbationMatrix n zStar).map Complex.ofReal *ᵥ x = lam • x :=
  theorem_one_feasible_witness H hH lam x hz.feasible

/-- Every Stage A global minimizer `zStar` produces a perturbation `perturbationMatrix n zStar`
achieving the minimum Frobenius norm among all exact nonnegative Hankel realizations. -/
theorem theorem_one_stageA_min_frobenius {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℂ) (x : Fin n → ℂ)
    {zStar : Fin (2 * n - 1) → ℝ} (hz : IsStageAMinimizer H lam x zStar) :
    IsLeast
      { r : ℝ | ∃ ΔH : Matrix (Fin n) (Fin n) ℝ, IsExactRealization H lam x ΔH ∧ r = ‖ΔH‖ }
      ‖perturbationMatrix n zStar‖ := by
  refine ⟨⟨perturbationMatrix n zStar,
    (isStageAFeasible_iff_isExactRealization H lam x zStar).mp hz.feasible, rfl⟩, ?_⟩
  rintro _ ⟨ΔH, hΔ, rfl⟩
  obtain ⟨z, rfl⟩ := exists_perturbationMatrix_of_isHankelMatrix hΔ.isHankel
  have hz_feas : IsStageAFeasible H lam x z :=
    (isStageAFeasible_iff_isExactRealization H lam x z).mpr hΔ
  have hobj_le := hz.le_of_feasible hz_feas
  rw [stageAObj_eq_frobenius_norm_sq, stageAObj_eq_frobenius_norm_sq] at hobj_le
  nlinarith [norm_nonneg (perturbationMatrix n zStar), norm_nonneg (perturbationMatrix n z)]

/-- Infimum and pointwise lower-bound characterization of the minimal Frobenius norm achieved by a
Stage A minimizer `zStar`. -/
theorem theorem_one_stageA_norm_eq_sInf {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℂ) (x : Fin n → ℂ)
    {zStar : Fin (2 * n - 1) → ℝ} (hz : IsStageAMinimizer H lam x zStar) :
    ‖perturbationMatrix n zStar‖ =
        sInf { r : ℝ | ∃ ΔH : Matrix (Fin n) (Fin n) ℝ, IsExactRealization H lam x ΔH ∧ r = ‖ΔH‖ } ∧
      ∀ ΔH : Matrix (Fin n) (Fin n) ℝ,
        IsExactRealization H lam x ΔH → ‖perturbationMatrix n zStar‖ ≤ ‖ΔH‖ := by
  have hleast := theorem_one_stageA_min_frobenius H lam x hz
  exact ⟨hleast.csInf_eq.symm, fun ΔH hΔ ↦ hleast.2 ⟨ΔH, hΔ, rfl⟩⟩

/-- Convexity of the Stage A feasible set and of the Stage A objective `stageAObj n` over the
Stage A feasible set. -/
theorem theorem_one_stageA_convex {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) :
    Convex ℝ { z : Fin (2 * n - 1) → ℝ | IsStageAFeasible H lam x z } ∧
      ConvexOn ℝ { z : Fin (2 * n - 1) → ℝ | IsStageAFeasible H lam x z } (stageAObj n) := by
  have hset : { z : Fin (2 * n - 1) → ℝ | IsStageAFeasible H lam x z } =
      Optimization.qpFeasibleSet (stageAIneqMat x) (stageAIneqRhs H lam x) := by
    ext z
    exact isStageAFeasible_iff_isQPFeasible H lam x z
  have hconv_set : Convex ℝ { z : Fin (2 * n - 1) → ℝ | IsStageAFeasible H lam x z } := by
    rw [hset]
    exact Optimization.convex_qpFeasibleSet (stageAIneqMat x) (stageAIneqRhs H lam x)
  refine ⟨hconv_set, ?_⟩
  let Q : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℝ :=
    (2 : ℝ) • ((Matrix.hankelStructureMatrix n ℝ)ᵀ * Matrix.hankelStructureMatrix n ℝ)
  have hQ_psd : Q.PosSemidef :=
    (Matrix.posDef_transpose_hankelStructureMatrix_mul_self n).posSemidef.smul (by norm_num)
  have hobj : stageAObj n = Optimization.qpObj Q 0 := by
    ext z
    rw [Optimization.qpObj_def, zero_dotProduct, zero_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, stageAObj_eq_dotProduct_gram]
    ring
  rw [hobj]
  exact (Optimization.convexOn_qpObj_of_posSemidef hQ_psd 0).subset (Set.subset_univ _) hconv_set

/-- Existence of a Stage A global minimizer whenever `StageAFeasible H lam x` holds. -/
theorem theorem_one_stageA_exists {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℂ) (x : Fin n → ℂ) (hfeas : StageAFeasible H lam x) :
    ∃ zStar, IsStageAMinimizer H lam x zStar := by
  let Q : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℝ :=
    (2 : ℝ) • ((Matrix.hankelStructureMatrix n ℝ)ᵀ * Matrix.hankelStructureMatrix n ℝ)
  have hobj (z : Fin (2 * n - 1) → ℝ) : Optimization.qpObj Q 0 z = stageAObj n z := by
    rw [Optimization.qpObj_def, zero_dotProduct, zero_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, stageAObj_eq_dotProduct_gram]
    ring
  obtain ⟨z₀, hz₀⟩ := hfeas
  have hqp_feas : ∃ z, Optimization.IsQPFeasible (stageAIneqMat x) (stageAIneqRhs H lam x) z :=
    ⟨z₀, (isStageAFeasible_iff_isQPFeasible H lam x z₀).mp hz₀⟩
  have hbdd : BddBelow (Optimization.qpObj Q 0 ''
      Optimization.qpFeasibleSet (stageAIneqMat x) (stageAIneqRhs H lam x)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    rw [hobj z]
    exact stageAObj_nonneg n z
  obtain ⟨zStar, hzStar⟩ := Optimization.exists_isQPPrimalOpt_of_bddBelow
    Q 0 (stageAIneqMat x) (stageAIneqRhs H lam x) hqp_feas hbdd
  exact ⟨zStar, (isStageAMinimizer_iff_isQPPrimalOpt H lam x zStar).mpr hzStar⟩

/-- Uniqueness of the Stage A minimizer and perturbation matrix when `z ↦ z ⬝ᵥ ((Sᵀ * S) *ᵥ z)`
is strictly convex on the Stage A feasible set. -/
theorem theorem_one_stageA_unique_of_strictConvexOn {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℂ) (x : Fin n → ℂ)
    (hstrict : StrictConvexOn ℝ { z : Fin (2 * n - 1) → ℝ | IsStageAFeasible H lam x z }
      (fun z ↦ z ⬝ᵥ
        (((Matrix.hankelStructureMatrix n ℝ)ᵀ * Matrix.hankelStructureMatrix n ℝ) *ᵥ z)))
    {z₁ z₂ : Fin (2 * n - 1) → ℝ}
    (hz₁ : IsStageAMinimizer H lam x z₁) (hz₂ : IsStageAMinimizer H lam x z₂) :
    z₁ = z₂ ∧ perturbationMatrix n z₁ = perturbationMatrix n z₂ := by
  have heq : z₁ = z₂ := by
    refine eq_of_strictConvexOn_add_linear_min hstrict 0 0 hz₁.feasible hz₂.feasible
      (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · simpa [← stageAObj_eq_dotProduct_gram] using hz₁.le_of_feasible hz
    · simpa [← stageAObj_eq_dotProduct_gram] using hz₂.le_of_feasible hz
  exact ⟨heq, congrArg (perturbationMatrix n) heq⟩

/-- Uniqueness of the Stage A minimizer and perturbation matrix when `Sᵀ * S` is positive
definite on the kernel of the equality constraint matrix `constraintMatrix x`. -/
theorem theorem_one_stageA_unique_of_posDef_ker {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℂ) (x : Fin n → ℂ)
    (hker : ∀ d : Fin (2 * n - 1) → ℝ,
      constraintMatrix x *ᵥ (Complex.ofReal ∘ d) = 0 → d ≠ 0 →
      0 < d ⬝ᵥ
        (((Matrix.hankelStructureMatrix n ℝ)ᵀ * Matrix.hankelStructureMatrix n ℝ) *ᵥ d))
    {z₁ z₂ : Fin (2 * n - 1) → ℝ}
    (hz₁ : IsStageAMinimizer H lam x z₁) (hz₂ : IsStageAMinimizer H lam x z₂) :
    z₁ = z₂ ∧ perturbationMatrix n z₁ = perturbationMatrix n z₂ := by
  have hsym : ((Matrix.hankelStructureMatrix n ℝ)ᵀ * Matrix.hankelStructureMatrix n ℝ).IsSymm := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  have hstrict : StrictConvexOn ℝ { z : Fin (2 * n - 1) → ℝ | IsStageAFeasible H lam x z }
      (fun z ↦ z ⬝ᵥ
        (((Matrix.hankelStructureMatrix n ℝ)ᵀ * Matrix.hankelStructureMatrix n ℝ) *ᵥ z)) := by
    refine strictConvexOn_quad_of_pos_on_diff hsym (theorem_one_stageA_convex H lam x).1
      fun u hu v hv huv ↦ hker (u - v) ?_ (sub_ne_zero.mpr huv)
    have hcomp : Complex.ofReal ∘ (u - v) = (Complex.ofReal ∘ u) - (Complex.ofReal ∘ v) := by
      ext k
      simp [Complex.ofReal_sub]
    rw [hcomp, Matrix.mulVec_sub, hu.mulVec_eq, hv.mulVec_eq, sub_self]
  exact theorem_one_stageA_unique_of_strictConvexOn H lam x hstrict hz₁ hz₂

/-- Unconditional existence and uniqueness of the Stage A global minimizer whenever
`StageAFeasible H lam x` holds (using global positive definiteness of `Sᵀ * S`). -/
theorem theorem_one_stageA_existsUnique {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℂ) (x : Fin n → ℂ) (hfeas : StageAFeasible H lam x) :
    ∃! zStar, IsStageAMinimizer H lam x zStar := by
  obtain ⟨zStar, hzStar⟩ := theorem_one_stageA_exists H lam x hfeas
  refine ⟨zStar, hzStar, fun z hz ↦ ?_⟩
  have hker : ∀ d : Fin (2 * n - 1) → ℝ,
      constraintMatrix x *ᵥ (Complex.ofReal ∘ d) = 0 → d ≠ 0 →
      0 < d ⬝ᵥ
        (((Matrix.hankelStructureMatrix n ℝ)ᵀ * Matrix.hankelStructureMatrix n ℝ) *ᵥ d) :=
    fun d _ hd ↦ by
      simpa using
        (Matrix.posDef_transpose_hankelStructureMatrix_mul_self n).dotProduct_mulVec_pos hd
  exact (theorem_one_stageA_unique_of_posDef_ker H lam x hker hz hzStar).1

end StageAOptimality

/-! ### 3. Stage B Correctness, Residual Minimization, Existence & Uniqueness -/

section StageBOptimality

/-- Convexity of the Stage B feasible set and of the Stage B objective `stageBObj H lam x` over
the Stage B feasible set. -/
theorem theorem_one_stageB_convex {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) :
    Convex ℝ { z : Fin (2 * n - 1) → ℝ | IsStageBFeasible H z } ∧
      ConvexOn ℝ { z : Fin (2 * n - 1) → ℝ | IsStageBFeasible H z } (stageBObj H lam x) := by
  have hset : { z : Fin (2 * n - 1) → ℝ | IsStageBFeasible H z } =
      Optimization.qpFeasibleSet (stageBIneqMat n) (stageBIneqRhs H) := by
    ext z
    exact isStageBFeasible_iff_isQPFeasible H z
  have hconv_set : Convex ℝ { z : Fin (2 * n - 1) → ℝ | IsStageBFeasible H z } := by
    rw [hset]
    exact Optimization.convex_qpFeasibleSet (stageBIneqMat n) (stageBIneqRhs H)
  refine ⟨hconv_set, ?_⟩
  have hQ_psd : ((2 : ℝ) • stageBHessianReal x).PosSemidef :=
    (posSemidef_stageBHessianReal x).smul (by norm_num)
  have hobj : stageBObj H lam x =
      fun z ↦ Optimization.qpObj ((2 : ℝ) • stageBHessianReal x) (stageBLinearReal H lam x) z +
        ‖WithLp.toLp 2 (targetResidual H lam x)‖ ^ 2 := by
    ext z
    rw [stageBObj_eq_quad_add_linear, Optimization.qpObj_def, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hobj]
  have hconv_qp := (Optimization.convexOn_qpObj_of_posSemidef hQ_psd
    (stageBLinearReal H lam x)).subset (Set.subset_univ _) hconv_set
  exact hconv_qp.add_const _

/-- Unconditional existence of a Stage B global minimizer for every real Hankel matrix `H`. -/
theorem theorem_one_stageB_exists {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHankelMatrix) (lam : ℂ) (x : Fin n → ℂ) :
    ∃ zTilde, IsStageBMinimizer H lam x zTilde := by
  let Q : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℝ := (2 : ℝ) • stageBHessianReal x
  let g : Fin (2 * n - 1) → ℝ := stageBLinearReal H lam x
  let c₀ : ℝ := ‖WithLp.toLp 2 (targetResidual H lam x)‖ ^ 2
  have hobj (z : Fin (2 * n - 1) → ℝ) :
      stageBObj H lam x z = Optimization.qpObj Q g z + c₀ := by
    rw [stageBObj_eq_quad_add_linear, Optimization.qpObj_def, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    dsimp [Q, g, c₀]
    ring
  obtain ⟨z₀, hz₀⟩ := stageBFeasible_nonempty hH
  have hqp_feas : ∃ z, Optimization.IsQPFeasible (stageBIneqMat n) (stageBIneqRhs H) z :=
    ⟨z₀, (isStageBFeasible_iff_isQPFeasible H z₀).mp hz₀⟩
  have hbdd : BddBelow (Optimization.qpObj Q g ''
      Optimization.qpFeasibleSet (stageBIneqMat n) (stageBIneqRhs H)) := by
    refine ⟨-c₀, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    linarith [hobj z, stageBObj_nonneg H lam x z]
  obtain ⟨zTilde, hzTilde⟩ := Optimization.exists_isQPPrimalOpt_of_bddBelow
    Q g (stageBIneqMat n) (stageBIneqRhs H) hqp_feas hbdd
  exact ⟨zTilde, (isStageBMinimizer_iff_isQPPrimalOpt H lam x zTilde).mpr hzTilde⟩

/-- Every Stage B global minimizer `zTilde` produces a nonnegative Hankel matrix
`H + perturbationMatrix n zTilde` whose Euclidean eigenpair residual equals
`‖C(x) zTilde - r‖₂` and attains the minimum eigenpair residual among all entrywise nonnegative
Hankel matrices. -/
theorem theorem_one_stageB_optimality {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHankelMatrix) (lam : ℂ) (x : Fin n → ℂ)
    {zTilde : Fin (2 * n - 1) → ℝ} (hz : IsStageBMinimizer H lam x zTilde) :
    (H + perturbationMatrix n zTilde).IsHankelMatrix ∧
      EntrywiseNonneg (H + perturbationMatrix n zTilde) ∧
      eigenpairResidual (H + perturbationMatrix n zTilde) lam x =
        ‖WithLp.toLp 2 (constraintMatrix x *ᵥ (Complex.ofReal ∘ zTilde) - targetResidual H lam x)‖ ∧
      IsLeast
        { r : ℝ | ∃ H' : Matrix (Fin n) (Fin n) ℝ,
          H'.IsHankelMatrix ∧ EntrywiseNonneg H' ∧ r = eigenpairResidual H' lam x }
        (eigenpairResidual (H + perturbationMatrix n zTilde) lam x) := by
  have hHankel : (H + perturbationMatrix n zTilde).IsHankelMatrix :=
    hH.add (isHankelMatrix_perturbationMatrix n zTilde)
  have hnonneg : EntrywiseNonneg (H + perturbationMatrix n zTilde) :=
    (isStageBFeasible_iff_nonneg H zTilde).mp hz.feasible
  have hres_eq : eigenpairResidual (H + perturbationMatrix n zTilde) lam x =
      ‖WithLp.toLp 2
        (constraintMatrix x *ᵥ (Complex.ofReal ∘ zTilde) - targetResidual H lam x)‖ := by
    have hsq := stageBObj_eq_eigenpairResidual_sq H lam x zTilde
    rw [stageBObj_def] at hsq
    nlinarith [eigenpairResidual_nonneg (H + perturbationMatrix n zTilde) lam x,
      norm_nonneg (WithLp.toLp 2
        (constraintMatrix x *ᵥ (Complex.ofReal ∘ zTilde) - targetResidual H lam x))]
  refine ⟨hHankel, hnonneg, hres_eq, ⟨H + perturbationMatrix n zTilde, hHankel, hnonneg, rfl⟩, ?_⟩
  rintro _ ⟨H', hH', hnn', rfl⟩
  have hdiff_hankel : (H' - H).IsHankelMatrix :=
    fun i₁ i₂ j₁ j₂ hij ↦ by simp only [Matrix.sub_apply, hH' i₁ i₂ j₁ j₂ hij, hH i₁ i₂ j₁ j₂ hij]
  obtain ⟨z, hz_eq⟩ := exists_perturbationMatrix_of_isHankelMatrix hdiff_hankel
  have hH'_eq : H + perturbationMatrix n z = H' := by
    rw [hz_eq, add_sub_cancel]
  have hz_feas : IsStageBFeasible H z :=
    (isStageBFeasible_iff_nonneg H z).mpr (hH'_eq ▸ hnn')
  have hobj_le := hz.le_of_feasible hz_feas
  rw [stageBObj_eq_eigenpairResidual_sq, stageBObj_eq_eigenpairResidual_sq, hH'_eq] at hobj_le
  nlinarith [eigenpairResidual_nonneg (H + perturbationMatrix n zTilde) lam x,
    eigenpairResidual_nonneg H' lam x]

/-- Uniqueness of the Stage B minimizer and perturbation matrix when `z ↦ z ⬝ᵥ (stageBHessianReal x
*ᵥ z)` is strictly convex on the Stage B feasible set. -/
theorem theorem_one_stageB_unique_of_strictConvexOn {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℂ) (x : Fin n → ℂ)
    (hstrict : StrictConvexOn ℝ { z : Fin (2 * n - 1) → ℝ | IsStageBFeasible H z }
      (fun z ↦ z ⬝ᵥ (stageBHessianReal x *ᵥ z)))
    {z₁ z₂ : Fin (2 * n - 1) → ℝ}
    (hz₁ : IsStageBMinimizer H lam x z₁) (hz₂ : IsStageBMinimizer H lam x z₂) :
    z₁ = z₂ ∧ perturbationMatrix n z₁ = perturbationMatrix n z₂ := by
  have heq : z₁ = z₂ := by
    refine eq_of_strictConvexOn_add_linear_min hstrict (stageBLinearReal H lam x)
      (‖WithLp.toLp 2 (targetResidual H lam x)‖ ^ 2) hz₁.feasible hz₂.feasible
      (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · simpa [← stageBObj_eq_quad_add_linear] using hz₁.le_of_feasible hz
    · simpa [← stageBObj_eq_quad_add_linear] using hz₂.le_of_feasible hz
  exact ⟨heq, congrArg (perturbationMatrix n) heq⟩

/-- Uniqueness of the Stage B minimizer and perturbation matrix when `stageBHessianReal x` is
positive definite on nonzero differences of Stage B feasible vectors. -/
theorem theorem_one_stageB_unique_of_posDef_on_diff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℂ) (x : Fin n → ℂ)
    (hpos : ∀ z₁ z₂ : Fin (2 * n - 1) → ℝ,
      IsStageBFeasible H z₁ → IsStageBFeasible H z₂ → z₁ ≠ z₂ →
      0 < (z₂ - z₁) ⬝ᵥ (stageBHessianReal x *ᵥ (z₂ - z₁)))
    {z₁ z₂ : Fin (2 * n - 1) → ℝ}
    (hz₁ : IsStageBMinimizer H lam x z₁) (hz₂ : IsStageBMinimizer H lam x z₂) :
    z₁ = z₂ ∧ perturbationMatrix n z₁ = perturbationMatrix n z₂ := by
  have hsym : (stageBHessianReal x).IsSymm := by
    ext i j
    simp [mul_comm]
  have hstrict : StrictConvexOn ℝ { z : Fin (2 * n - 1) → ℝ | IsStageBFeasible H z }
      (fun z ↦ z ⬝ᵥ (stageBHessianReal x *ᵥ z)) :=
    strictConvexOn_quad_of_pos_on_diff hsym (theorem_one_stageB_convex H lam x).1
      fun u hu v hv huv ↦ hpos v u hv hu huv.symm
  exact theorem_one_stageB_unique_of_strictConvexOn H lam x hstrict hz₁ hz₂

/-- For every `n ≥ 2` and real vector `x : Fin n → ℝ`, the `n × (2n - 1)` matrix
`Matrix.hankelActionMatrix x` has a nontrivial kernel, so its Gram matrix
`C(x)ᵀ * C(x)` is never strictly positive definite on differences of Stage B feasible
vectors. -/
theorem exists_stageBFeasible_diff_zero_quad_of_real {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∃ z₁ z₂ : Fin (2 * n - 1) → ℝ,
      IsStageBFeasible H z₁ ∧ IsStageBFeasible H z₂ ∧ z₁ ≠ z₂ ∧
      (z₂ - z₁) ⬝ᵥ
        (((Matrix.hankelActionMatrix x)ᵀ * Matrix.hankelActionMatrix x) *ᵥ (z₂ - z₁)) = 0 := by
  let f : (Fin (2 * n - 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    Matrix.mulVecLin (Matrix.hankelActionMatrix x)
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨u, v, huv, hne⟩ := hnotinj
  let d : Fin (2 * n - 1) → ℝ := u - v
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_ker : Matrix.hankelActionMatrix x *ᵥ d = 0 := by
    change f d = 0
    simp [d, map_sub, huv]
  let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, |H i j|
  let z₁ : Fin (2 * n - 1) → ℝ := fun k ↦ M + max 0 (-d k)
  let z₂ : Fin (2 * n - 1) → ℝ := z₁ + d
  have hH_le (i j : Fin n) : |H i j| ≤ M := by
    have hrow : |H i j| ≤ ∑ j' : Fin n, |H i j'| :=
      Finset.single_le_sum (fun j' _ ↦ abs_nonneg (H i j')) (Finset.mem_univ j)
    have htot : ∑ j' : Fin n, |H i j'| ≤ M :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (H i' j'))
        (Finset.mem_univ i)
    exact le_trans hrow htot
  have hz₁_feas : IsStageBFeasible H z₁ := by
    rw [isStageBFeasible_iff_nonneg]
    intro i j
    rw [Matrix.add_apply, perturbationMatrix_apply]
    have hneg : -|H i j| ≤ H i j := neg_abs_le (H i j)
    have hM : |H i j| ≤ M := hH_le i j
    have hmax : 0 ≤ max (0 : ℝ) (-d ⟨i.val + j.val, by omega⟩) := le_max_left _ _
    dsimp [z₁]
    linarith
  have hz₂_feas : IsStageBFeasible H z₂ := by
    rw [isStageBFeasible_iff_nonneg]
    intro i j
    rw [Matrix.add_apply, perturbationMatrix_apply]
    have hneg : -|H i j| ≤ H i j := neg_abs_le (H i j)
    have hM : |H i j| ≤ M := hH_le i j
    have hmax : -d ⟨i.val + j.val, by omega⟩ ≤ max (0 : ℝ) (-d ⟨i.val + j.val, by omega⟩) :=
      le_max_right _ _
    dsimp [z₂, z₁]
    linarith
  have hdiff : z₂ - z₁ = d := add_sub_cancel_left z₁ d
  have hz_ne : z₁ ≠ z₂ := fun h ↦ hd_ne (by rw [← hdiff, h, sub_self])
  refine ⟨z₁, z₂, hz₁_feas, hz₂_feas, hz_ne, ?_⟩
  rw [hdiff, ← Matrix.mulVec_mulVec, hd_ker, Matrix.mulVec_zero, dotProduct_zero]

/-- Uniqueness of a Stage B minimizer `z₁` satisfying KKT conditions with multiplier `mu`
whenever `stageBHessianReal x` is positive definite on nonzero active-face directions `d`
(directions annihilated on all constraints with strictly positive multiplier `0 < mu p`). -/
theorem theorem_one_stageB_unique_of_kkt_active_face {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ)
    {z₁ : Fin (2 * n - 1) → ℝ} {mu : Fin (n * n) → ℝ}
    (hkkt : Optimization.IsQPKKT ((2 : ℝ) • stageBHessianReal x)
      (stageBLinearReal H lam x) (stageBIneqMat n) (stageBIneqRhs H) z₁ mu)
    (hpos : ∀ d : Fin (2 * n - 1) → ℝ,
      (∀ p : Fin (n * n), 0 < mu p → (Matrix.hankelStructureMatrix n ℝ *ᵥ d) p = 0) →
      d ≠ 0 → 0 < d ⬝ᵥ (stageBHessianReal x *ᵥ d))
    {z₂ : Fin (2 * n - 1) → ℝ} (hz₂ : IsStageBMinimizer H lam x z₂) :
    z₂ = z₁ ∧ perturbationMatrix n z₂ = perturbationMatrix n z₁ := by
  let Q : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℝ := (2 : ℝ) • stageBHessianReal x
  let g : Fin (2 * n - 1) → ℝ := stageBLinearReal H lam x
  let A : Matrix (Fin (n * n)) (Fin (2 * n - 1)) ℝ := stageBIneqMat n
  let b : Fin (n * n) → ℝ := stageBIneqRhs H
  have hH_psd : (stageBHessianReal x).PosSemidef := posSemidef_stageBHessianReal x
  have hQ_psd : Q.PosSemidef := hH_psd.smul (by norm_num)
  have hQ_symm : Q.IsSymm := hQ_psd.isHermitian
  have hz₁_opt : Optimization.IsQPPrimalOpt Q g A b z₁ :=
    Optimization.isQPPrimalOpt_of_isQPKKT hQ_psd hkkt
  have hz₂_opt : Optimization.IsQPPrimalOpt Q g A b z₂ :=
    (isStageBMinimizer_iff_isQPPrimalOpt H lam x z₂).mp hz₂
  have hobj_eq : Optimization.qpObj Q g z₂ = Optimization.qpObj Q g z₁ :=
    le_antisymm (hz₂_opt.le_of_feasible hz₁_opt.feasible)
      (hz₁_opt.le_of_feasible hz₂_opt.feasible)
  let d : Fin (2 * n - 1) → ℝ := z₂ - z₁
  have hsub := Optimization.qpObj_sub_eq hQ_symm g z₁ z₂
  rw [hobj_eq, sub_self] at hsub
  have hstat : g + Q *ᵥ z₁ = -(Aᵀ *ᵥ mu) :=
    eq_neg_of_add_eq_zero_left hkkt.stationarity
  have hlin_eq : (g + Q *ᵥ z₁) ⬝ᵥ d = ∑ p : Fin (n * n), mu p * (b p - (A *ᵥ z₂) p) := by
    have hcomp := Optimization.dotProduct_lam_sub_eq_zero_of_isQPKKT hkkt
    have hadj : (Aᵀ *ᵥ mu) ⬝ᵥ d = mu ⬝ᵥ (A *ᵥ d) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hvec : A *ᵥ d = (A *ᵥ z₂ - b) - (A *ᵥ z₁ - b) := by
      simp [d, Matrix.mulVec_sub]
    rw [hstat, neg_dotProduct, hadj, hvec, dotProduct_sub, hcomp, sub_zero, ← dotProduct_neg]
    simp [dotProduct, neg_sub]
  have hquad_eq : (1 / 2 : ℝ) * (d ⬝ᵥ (Q *ᵥ d)) = d ⬝ᵥ (stageBHessianReal x *ᵥ d) := by
    simp only [Q, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hsum_zero : (∑ p : Fin (n * n), mu p * (b p - (A *ᵥ z₂) p)) +
      d ⬝ᵥ (stageBHessianReal x *ᵥ d) = 0 := by
    linarith [hsub, hlin_eq, hquad_eq]
  have hterm_nonneg (p : Fin (n * n)) : 0 ≤ mu p * (b p - (A *ᵥ z₂) p) :=
    mul_nonneg (hkkt.lam_nonneg p) (sub_nonneg.mpr (hz₂_opt.feasible p))
  have hlin_nonneg : 0 ≤ ∑ p : Fin (n * n), mu p * (b p - (A *ᵥ z₂) p) :=
    Finset.sum_nonneg fun p _ ↦ hterm_nonneg p
  have hquad_nonneg : 0 ≤ d ⬝ᵥ (stageBHessianReal x *ᵥ d) := by
    rw [dotProduct_stageBHessianReal_eq_norm_sq]
    exact sq_nonneg _
  have hquad_zero : d ⬝ᵥ (stageBHessianReal x *ᵥ d) = 0 := by linarith
  have hlin_zero : ∑ p : Fin (n * n), mu p * (b p - (A *ᵥ z₂) p) = 0 := by linarith
  have hact : ∀ p : Fin (n * n), 0 < mu p → (Matrix.hankelStructureMatrix n ℝ *ᵥ d) p = 0 := by
    intro p hmu_pos
    have hmu_ne : mu p ≠ 0 := ne_of_gt hmu_pos
    have hp_term : mu p * (b p - (A *ᵥ z₂) p) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hterm_nonneg q).mp hlin_zero p
        (Finset.mem_univ p)
    have hAz₂ : (A *ᵥ z₂) p = b p := by
      have : b p - (A *ᵥ z₂) p = 0 := (mul_eq_zero.mp hp_term).resolve_left hmu_ne
      linarith
    have hAz₁ : (A *ᵥ z₁) p = b p := by
      have : (A *ᵥ z₁) p - b p = 0 := (mul_eq_zero.mp (hkkt.comp_slack p)).resolve_left hmu_ne
      linarith
    have hAd : (A *ᵥ d) p = 0 := by
      simp [d, Matrix.mulVec_sub, hAz₂, hAz₁]
    have hA_eq : (A *ᵥ d) p = -((Matrix.hankelStructureMatrix n ℝ *ᵥ d) p) := by
      change (-(Matrix.hankelStructureMatrix n ℝ) *ᵥ d) p = _
      rw [Matrix.neg_mulVec, Pi.neg_apply]
    linarith
  have hd_zero : d = 0 := by
    by_contra hd_ne
    have hlt := hpos d hact hd_ne
    linarith
  have heq : z₂ = z₁ := sub_eq_zero.mp hd_zero
  exact ⟨heq, congrArg (perturbationMatrix n) heq⟩

/-- Active-face uniqueness of a Stage B minimizer for a real eigenvector `x : Fin n → ℝ`:
if `z₁` satisfies the Stage B KKT conditions with multiplier `mu` and
`(Matrix.hankelActionMatrix x)ᵀ * Matrix.hankelActionMatrix x` is positive definite on
nonzero active-face directions, then `z₁` is the unique Stage B minimizer. -/
theorem theorem_one_stageB_unique_of_real_kkt_active_face {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℝ)
    {z₁ : Fin (2 * n - 1) → ℝ} {mu : Fin (n * n) → ℝ}
    (hkkt : Optimization.IsQPKKT ((2 : ℝ) • stageBHessianReal (Complex.ofReal ∘ x))
      (stageBLinearReal H lam (Complex.ofReal ∘ x)) (stageBIneqMat n) (stageBIneqRhs H) z₁ mu)
    (hpos : ∀ d : Fin (2 * n - 1) → ℝ,
      (∀ p : Fin (n * n), 0 < mu p → (Matrix.hankelStructureMatrix n ℝ *ᵥ d) p = 0) →
      d ≠ 0 →
      0 < d ⬝ᵥ (((Matrix.hankelActionMatrix x)ᵀ * Matrix.hankelActionMatrix x) *ᵥ d))
    {z₂ : Fin (2 * n - 1) → ℝ} (hz₂ : IsStageBMinimizer H lam (Complex.ofReal ∘ x) z₂) :
    z₂ = z₁ ∧ perturbationMatrix n z₂ = perturbationMatrix n z₁ := by
  simp_rw [← stageBHessianReal_eq_transpose_mul_of_real x] at hpos
  exact theorem_one_stageB_unique_of_kkt_active_face H lam (Complex.ofReal ∘ x) hkkt hpos hz₂

end StageBOptimality

/-! ### 4. Relationship Between Stage A and Stage B -/

section StageARelationship

/-- When Stage A is feasible, every Stage A minimizer `zStar` attains zero Stage B objective and
zero eigenpair residual, is itself a Stage B global minimizer, and minimizes `‖ΔH‖` among all
exact realizations. -/
theorem theorem_one_stageA_implies_stageB {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℂ) (x : Fin n → ℂ)
    {zStar : Fin (2 * n - 1) → ℝ} (hz : IsStageAMinimizer H lam x zStar) :
    stageBObj H lam x zStar = 0 ∧
      eigenpairResidual (H + perturbationMatrix n zStar) lam x = 0 ∧
      IsStageBMinimizer H lam x zStar ∧
      IsLeast
        { r : ℝ | ∃ ΔH : Matrix (Fin n) (Fin n) ℝ, IsExactRealization H lam x ΔH ∧ r = ‖ΔH‖ }
        ‖perturbationMatrix n zStar‖ := by
  have hobj_zero : stageBObj H lam x zStar = 0 := by
    rw [stageBObj_def, hz.feasible.mulVec_eq, sub_self]
    simp
  have hres_zero : eigenpairResidual (H + perturbationMatrix n zStar) lam x = 0 := by
    have hsq := stageBObj_eq_eigenpairResidual_sq H lam x zStar
    rw [hobj_zero] at hsq
    exact sq_eq_zero_iff.mp hsq.symm
  have hBmin : IsStageBMinimizer H lam x zStar :=
    ⟨hz.feasible.isStageBFeasible, fun z _ ↦ hobj_zero.symm ▸ stageBObj_nonneg H lam x z⟩
  exact ⟨hobj_zero, hres_zero, hBmin, theorem_one_stageA_min_frobenius H lam x hz⟩

/-- When Stage A is infeasible, a Stage B minimizer need not minimize the Frobenius norm `‖ΔH‖`
among admissible entrywise nonnegative Hankel perturbations: witnessed on `Fin 2` by `H = 1`,
`lam = -1`, `x = 1`, `zTilde = -1`, and `ΔH = 0`. -/
theorem theorem_one_stageB_not_min_frobenius_in_general :
    ∃ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ)
      (zTilde : Fin (2 * n - 1) → ℝ),
      H.IsHankelMatrix ∧ x ≠ 0 ∧ ¬ StageAFeasible H lam x ∧
      IsStageBMinimizer H lam x zTilde ∧
      ∃ ΔH : Matrix (Fin n) (Fin n) ℝ,
        ΔH.IsHankelMatrix ∧ EntrywiseNonneg (H + ΔH) ∧
        ‖ΔH‖ < ‖perturbationMatrix n zTilde‖ := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.hankelOfVec 2 (fun _ ↦ 1)
  let lam : ℂ := -1
  let x : Fin 2 → ℂ := fun _ ↦ 1
  let zTilde : Fin (2 * 2 - 1) → ℝ := fun _ ↦ -1
  have hH : H.IsHankelMatrix := Matrix.isHankelMatrix_hankelOfVec 2 (fun _ ↦ 1)
  have hx : x ≠ 0 := fun h0 ↦ by
    have hval : x 0 = 0 := congrFun h0 0
    norm_num [x] at hval
  have hobj_formula (z : Fin (2 * 2 - 1) → ℝ) :
      stageBObj H lam x z = (z 0 + z 1 + 3) ^ 2 + (z 1 + z 2 + 3) ^ 2 := by
    rw [stageBObj_eq_eigenpairResidual_sq, eigenpairResidual_def, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    have hcoord (i : Fin 2) :
        ‖((H + perturbationMatrix 2 z).map Complex.ofReal *ᵥ x - lam • x) i‖ ^ 2 =
          (z ⟨i.val, by omega⟩ + z ⟨i.val + 1, by omega⟩ + 3) ^ 2 := by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply,
        perturbationMatrix_apply, perturbationMatrix_apply]
      have hH0 : H i 0 = 1 := Matrix.hankelOfVec_apply 2 (fun _ ↦ 1) i 0
      have hH1 : H i 1 = 1 := Matrix.hankelOfVec_apply 2 (fun _ ↦ 1) i 1
      rw [hH0, hH1]
      simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, add_zero]
      have hsub : ((1 + z ⟨i.val, by omega⟩ : ℝ) : ℂ) * x 0 +
          ((1 + z ⟨i.val + 1, by omega⟩ : ℝ) : ℂ) * x 1 - lam * x i =
          ((z ⟨i.val, by omega⟩ + z ⟨i.val + 1, by omega⟩ + 3 : ℝ) : ℂ) := by
        simp only [x, lam]
        push_cast
        ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hcoord 0, hcoord 1]
    rfl
  have hlb (z : Fin (2 * 2 - 1) → ℝ) (hz : IsStageBFeasible H z) :
      2 ≤ stageBObj H lam x z := by
    have hnn := (isStageBFeasible_iff_nonneg H z).mp hz
    have h00 : 0 ≤ (H + perturbationMatrix 2 z) 0 0 := hnn 0 0
    have h01 : 0 ≤ (H + perturbationMatrix 2 z) 0 1 := hnn 0 1
    have h11 : 0 ≤ (H + perturbationMatrix 2 z) 1 1 := hnn 1 1
    simp only [H, Matrix.add_apply, Matrix.hankelOfVec_apply, perturbationMatrix_apply]
      at h00 h01 h11
    change 0 ≤ 1 + z 0 at h00
    change 0 ≤ 1 + z 1 at h01
    change 0 ≤ 1 + z 2 at h11
    have h1 : 1 ≤ z 0 + z 1 + 3 := by linarith
    have h2 : 1 ≤ z 1 + z 2 + 3 := by linarith
    rw [hobj_formula z]
    nlinarith
  have hzTilde_feas : IsStageBFeasible H zTilde := by
    rw [isStageBFeasible_iff_nonneg]
    intro i j
    simp [H, zTilde, Matrix.hankelOfVec_apply, perturbationMatrix_apply]
  have hzTilde_obj : stageBObj H lam x zTilde = 2 := by
    rw [hobj_formula zTilde]
    norm_num [zTilde]
  have hzTilde_min : IsStageBMinimizer H lam x zTilde :=
    ⟨hzTilde_feas, fun z hz ↦ hzTilde_obj.symm ▸ hlb z hz⟩
  have hnfeas : ¬ StageAFeasible H lam x := by
    rintro ⟨z, hz⟩
    have h2 : 2 ≤ stageBObj H lam x z := hlb z hz.isStageBFeasible
    have h0 : stageBObj H lam x z = 0 := by
      rw [stageBObj_def, hz.mulVec_eq, sub_self]
      simp
    linarith
  refine ⟨2, H, lam, x, zTilde, hH, hx, hnfeas, hzTilde_min, 0,
    Matrix.isHankelMatrix_zero, ?_, ?_⟩
  · intro i j
    simp [H, Matrix.hankelOfVec_apply]
  · rw [norm_zero, norm_pos_iff]
    intro hpert0
    have hent : perturbationMatrix 2 zTilde 0 0 = 0 := by rw [hpert0]; rfl
    rw [perturbationMatrix_apply] at hent
    norm_num [zTilde] at hent

end StageARelationship

/-! ### 5. Two-Stage Algorithm (`Algo:TwoStage`) -/

section TwoStageAlgorithm

/-- Two-stage algorithm for computing the nearest nonnegative Hankel matrix `H + ΔH` to `H` for
a target eigenpair `(lam, x)`:
- If Stage A is feasible (`StageAFeasible H lam x`), returns `(H + ΔH, ΔH, true)` where `ΔH` is
  the unique minimum-Frobenius-norm exact realization from Stage A.
- Otherwise, returns `(H + ΔH, ΔH, false)` where `ΔH` is a Stage B global minimizer minimizing
  the Euclidean eigenpair residual `‖(H + ΔH) x - lam • x‖₂`. -/
noncomputable def twoStageNearestHankel {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHankelMatrix) (lam : ℂ) (x : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × Bool := by
  classical
  exact if hfeas : StageAFeasible H lam x then
    let zStar := (theorem_one_stageA_exists H lam x hfeas).choose
    let ΔH := perturbationMatrix n zStar
    (H + ΔH, ΔH, true)
  else
    let zTilde := (theorem_one_stageB_exists H hH lam x).choose
    let ΔH := perturbationMatrix n zTilde
    (H + ΔH, ΔH, false)

/-- Definitional formula for `twoStageNearestHankel`. -/
theorem twoStageNearestHankel_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHankelMatrix) (lam : ℂ) (x : Fin n → ℂ) :
    twoStageNearestHankel H hH lam x =
      @dite _ (StageAFeasible H lam x) (Classical.propDecidable _)
        (fun hfeas ↦
          let zStar := (theorem_one_stageA_exists H lam x hfeas).choose
          let ΔH := perturbationMatrix n zStar
          (H + ΔH, ΔH, true))
        (fun _ ↦
          let zTilde := (theorem_one_stageB_exists H hH lam x).choose
          let ΔH := perturbationMatrix n zTilde
          (H + ΔH, ΔH, false)) := rfl

/-- Complete structural, optimality, and residual-minimization specification for
`twoStageNearestHankel H hH lam x` across both Stage A and Stage B branches. -/
theorem twoStageNearestHankel_spec {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHankelMatrix) (lam : ℂ) (x : Fin n → ℂ) :
    let res := twoStageNearestHankel H hH lam x
    let Hhat := res.1
    let ΔH := res.2.1
    let isStageA := res.2.2
    Hhat = H + ΔH ∧
      ΔH.IsHankelMatrix ∧
      Hhat.IsHankelMatrix ∧
      EntrywiseNonneg Hhat ∧
      (isStageA = true ↔ StageAFeasible H lam x) ∧
      IsLeast
        { r : ℝ | ∃ H' : Matrix (Fin n) (Fin n) ℝ,
          H'.IsHankelMatrix ∧ EntrywiseNonneg H' ∧ r = eigenpairResidual H' lam x }
        (eigenpairResidual Hhat lam x) ∧
      (StageAFeasible H lam x →
        isStageA = true ∧
          (∃ zStar : Fin (2 * n - 1) → ℝ,
            IsStageAMinimizer H lam x zStar ∧ ΔH = perturbationMatrix n zStar) ∧
          IsExactRealization H lam x ΔH ∧
          Hhat.map Complex.ofReal *ᵥ x = lam • x ∧
          eigenpairResidual Hhat lam x = 0 ∧
          IsLeast
            { r : ℝ | ∃ ΔH' : Matrix (Fin n) (Fin n) ℝ,
              IsExactRealization H lam x ΔH' ∧ r = ‖ΔH'‖ }
            ‖ΔH‖) ∧
      (¬ StageAFeasible H lam x →
        isStageA = false ∧
          ∃ zTilde : Fin (2 * n - 1) → ℝ,
            IsStageBMinimizer H lam x zTilde ∧ ΔH = perturbationMatrix n zTilde) := by
  classical
  rw [twoStageNearestHankel_def]
  split_ifs with hfeas
  · set zStar := (theorem_one_stageA_exists H lam x hfeas).choose
    have hzStar : IsStageAMinimizer H lam x zStar :=
      (theorem_one_stageA_exists H lam x hfeas).choose_spec
    have hreal := theorem_one_stageA_realization H hH lam x hzStar
    have himp := theorem_one_stageA_implies_stageB H lam x hzStar
    have hexact : IsExactRealization H lam x (perturbationMatrix n zStar) :=
      (isStageAFeasible_iff_isExactRealization H lam x zStar).mp hzStar.feasible
    have hleast_res : IsLeast
        { r : ℝ | ∃ H' : Matrix (Fin n) (Fin n) ℝ,
          H'.IsHankelMatrix ∧ EntrywiseNonneg H' ∧ r = eigenpairResidual H' lam x }
        (eigenpairResidual (H + perturbationMatrix n zStar) lam x) := by
      refine ⟨⟨H + perturbationMatrix n zStar, hreal.2.1, hreal.2.2.1, rfl⟩, ?_⟩
      rintro _ ⟨H', _, _, rfl⟩
      rw [himp.2.1]
      exact eigenpairResidual_nonneg H' lam x
    refine ⟨rfl, hreal.1, hreal.2.1, hreal.2.2.1, ⟨fun _ ↦ hfeas, fun _ ↦ rfl⟩, hleast_res,
      fun _ ↦ ⟨rfl, ⟨zStar, hzStar, rfl⟩, hexact, hreal.2.2.2, himp.2.1, himp.2.2.2⟩,
      fun hn ↦ False.elim (hn hfeas)⟩
  · set zTilde := (theorem_one_stageB_exists H hH lam x).choose
    have hzTilde : IsStageBMinimizer H lam x zTilde :=
      (theorem_one_stageB_exists H hH lam x).choose_spec
    have hopt := theorem_one_stageB_optimality H hH lam x hzTilde
    refine ⟨rfl, isHankelMatrix_perturbationMatrix n zTilde, hopt.1, hopt.2.1,
      ⟨fun h ↦ by simp at h, fun hf ↦ False.elim (hfeas hf)⟩, hopt.2.2.2,
      fun hf ↦ False.elim (hfeas hf), fun _ ↦ ⟨rfl, zTilde, hzTilde, rfl⟩⟩

end TwoStageAlgorithm

end Papers.arxiv_2512_04812
