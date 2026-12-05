module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Zhang, Peng Ding, "A stronger
   Sylvester's criterion for positive semidefinite matrices", arXiv:2501.00894 (v1),
   https://arxiv.org/abs/2501.00894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Optimization.MatrixCompletion.Basic
public import Papers.arxiv_2501_00894.InnerSaturated

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Positive Definite and Positive Semidefinite Matrix Completion

This module formalizes Section 3 of Mingrui Zhang and Peng Ding, *"A stronger Sylvester's
criterion for positive semidefinite matrices"* (`arXiv:2501.00894v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2501_00894.PartialSymmMatrix`,
  `Papers.arxiv_2501_00894.PartialSymmMatrix.obsGraph`,
  `Papers.arxiv_2501_00894.PartialSymmMatrix.IsPDCompletion`,
  `Papers.arxiv_2501_00894.PartialSymmMatrix.IsPSDCompletion`,
  `Papers.arxiv_2501_00894.convex_pdCompletions`,
  `Papers.arxiv_2501_00894.convex_psdCompletions`: partially observed symmetric matrices,
  associated observation graphs, PD/PSD completions, and convexity of completion sets.
* `Papers.arxiv_2501_00894.PartialSymmMatrix.deleteIndex`,
  `Papers.arxiv_2501_00894.PartialSymmMatrix.extendMissingDiag`,
  `Papers.arxiv_2501_00894.exists_pdCompletion_iff_delete_missing_diag`,
  `Papers.arxiv_2501_00894.exists_pdCompletion_iff_submatrices`,
  `Papers.arxiv_2501_00894.exists_psdCompletion_iff_submatrices`: missing-diagonal Schur
  reduction and recursive off-diagonal PD and PSD completion steps.
* `Papers.arxiv_2501_00894.example3Partial`,
  `Papers.arxiv_2501_00894.not_isChordal_example3ObsGraph`,
  `Papers.arxiv_2501_00894.example3Y`, `Papers.arxiv_2501_00894.example3Z`,
  `Papers.arxiv_2501_00894.det_consecutiveSubmatrix_example3Y`,
  `Papers.arxiv_2501_00894.det_example3Y`,
  `Papers.arxiv_2501_00894.det_consecutiveSubmatrix_example3Z`,
  `Papers.arxiv_2501_00894.det_example3Z`,
  `Papers.arxiv_2501_00894.det_example3Y_pos_iff`,
  `Papers.arxiv_2501_00894.det_example3Z_pos_iff`,
  `Papers.arxiv_2501_00894.not_example3_literal_intervals`,
  `Papers.arxiv_2501_00894.example3PDCompletion`,
  `Papers.arxiv_2501_00894.isPDCompletion_example3PDCompletion`,
  `Papers.arxiv_2501_00894.exists_isPDCompletion_example3Partial`: non-chordal `5 × 5`
  example, polynomial determinants, repaired conditional intervals, counterexample to the
  source's literal interval formulas, and explicit rational PD completion.

## Source correspondence

* `sylvester.tex` (`arXiv:2501.00894v1`):
  - Section 3 opening (lines 354–358) -> `PartialSymmMatrix`, `PartialSymmMatrix.obsGraph`,
    `PartialSymmMatrix.IsPDCompletion`, `PartialSymmMatrix.IsPSDCompletion`
  - Example 3 (lines 360–416) -> `example3Partial`, `not_isChordal_example3ObsGraph`,
    `example3Y`, `example3Z`, `det_consecutiveSubmatrix_example3Y`, `det_example3Y`,
    `det_consecutiveSubmatrix_example3Z`, `det_example3Z`, `det_example3Y_pos_iff`,
    `det_example3Z_pos_iff`, `not_example3_literal_intervals`, `example3PDCompletion`,
    `isPDCompletion_example3PDCompletion`, `exists_isPDCompletion_example3Partial`
  - Section 3.1 (, lines 418–428) -> `PartialSymmMatrix.deleteIndex`,
    `PartialSymmMatrix.extendMissingDiag`, `exists_pdCompletion_iff_delete_missing_diag`,
    `exists_pdCompletion_iff_submatrices`, `convex_pdCompletions`
  - Section 3.2 (lines 430–440) -> `exists_psdCompletion_iff_submatrices`,
    `convex_psdCompletions`

## Formalization Notes

* `sylvester.tex`, Example 3, line 398 (`Y`-interval for `x_2`)
  and line 407 (`Z`-interval for `x_2`): when solving `-0.64 x_2^2 + b(x_1) x_2 + c(x_1) > 0`
  via the quadratic formula `(-b ± √(b^2 - 4ac)) / (2a)` with `2a = -1.28 < 0`, dividing by
  `-1.28` reverses the sign of `-b` to `+b` and preserves the factor `2` in
  `√(b^2 - 4ac) = 2 √(d(x_1))`. Line 398 writes `(0.16 x_1 - 0.896 ± √(0.224(-x_1^2 + 0.96 x_1)))
  / 1.28` instead of `((-0.16 x_1 + 0.896) ± 2 √(0.224(-x_1^2 + 0.96 x_1))) / 1.28`, and
  line 407 writes `(-0.2 x_1 - 0.468 ± √(0.47(-x_1^2 + 1.08 x_1 - 0.17))) / 1.28` instead of
  `((0.2 x_1 + 0.468) ± 2 √(0.47(-x_1^2 + 1.08 x_1 - 0.17))) / 1.28`. Disproved at
  `(x_1, x_2) = (0.5, 0.5)` by `not_example3_literal_intervals` and repaired in
  `det_example3Y_pos_iff` and `det_example3Z_pos_iff`.
-/

public section

open scoped Finset Matrix BigOperators

namespace Papers.arxiv_2501_00894

/-! ### 1. Partially observed symmetric matrices and observation graphs -/

/-- A partially observed real symmetric `m × m` matrix, consisting of a symmetric observation
mask `obsMask` and values `values` symmetric on `obsMask`. -/
@[ext]
structure PartialSymmMatrix (m : ℕ) where
  /-- Set of observed index pairs. -/
  obsMask : Set (Fin m × Fin m)
  /-- Ambient matrix carrying the observed entries. -/
  values : Matrix (Fin m) (Fin m) ℝ
  /-- Symmetry of the observation mask. -/
  symm_obsMask : ∀ ⦃i j : Fin m⦄, (i, j) ∈ obsMask → (j, i) ∈ obsMask
  /-- Symmetry of the observed entries. -/
  symm_values : ∀ ⦃i j : Fin m⦄, (i, j) ∈ obsMask → values i j = values j i

/-- Construct a `PartialSymmMatrix m` from a symmetric matrix `M` and a symmetric observation mask
`Ω`. -/
def PartialSymmMatrix.ofMatrix {m : ℕ} (Ω : Set (Fin m × Fin m))
    (hΩ : ∀ ⦃i j : Fin m⦄, (i, j) ∈ Ω → (j, i) ∈ Ω) (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : M.IsSymm) : PartialSymmMatrix m where
  obsMask := Ω
  values := M
  symm_obsMask := hΩ
  symm_values i j _ := hM.apply j i

/-- Definitional unfolding of `PartialSymmMatrix.ofMatrix`. -/
theorem PartialSymmMatrix.ofMatrix_def {m : ℕ} (Ω : Set (Fin m × Fin m))
    (hΩ : ∀ ⦃i j : Fin m⦄, (i, j) ∈ Ω → (j, i) ∈ Ω) (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : M.IsSymm) :
    PartialSymmMatrix.ofMatrix Ω hΩ M hM = ⟨Ω, M, hΩ, fun i j _ ↦ hM.apply j i⟩ := by rfl

/-- Observation mask of `PartialSymmMatrix.ofMatrix`. -/
@[simp, grind =]
theorem PartialSymmMatrix.ofMatrix_obsMask {m : ℕ} (Ω : Set (Fin m × Fin m))
    (hΩ : ∀ ⦃i j : Fin m⦄, (i, j) ∈ Ω → (j, i) ∈ Ω) (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : M.IsSymm) :
    (PartialSymmMatrix.ofMatrix Ω hΩ M hM).obsMask = Ω := by rfl

/-- Ambient values of `PartialSymmMatrix.ofMatrix`. -/
@[simp, grind =]
theorem PartialSymmMatrix.ofMatrix_values {m : ℕ} (Ω : Set (Fin m × Fin m))
    (hΩ : ∀ ⦃i j : Fin m⦄, (i, j) ∈ Ω → (j, i) ∈ Ω) (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : M.IsSymm) :
    (PartialSymmMatrix.ofMatrix Ω hΩ M hM).values = M := by rfl

/-- The observation graph `G` on `Fin m` associated with a partially observed symmetric matrix
`P`, connecting distinct vertices `i ≠ j` whenever `(i, j) ∈ P.obsMask`. -/
def PartialSymmMatrix.obsGraph {m : ℕ} (P : PartialSymmMatrix m) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ (i, j) ∈ P.obsMask
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, P.symm_obsMask h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `PartialSymmMatrix.obsGraph`. -/
theorem PartialSymmMatrix.obsGraph_def {m : ℕ} (P : PartialSymmMatrix m) :
    P.obsGraph =
      { Adj := fun i j ↦ i ≠ j ∧ (i, j) ∈ P.obsMask
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, P.symm_obsMask h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `PartialSymmMatrix.obsGraph`. -/
@[simp, grind =]
theorem PartialSymmMatrix.obsGraph_adj {m : ℕ} (P : PartialSymmMatrix m) (i j : Fin m) :
    P.obsGraph.Adj i j ↔ i ≠ j ∧ (i, j) ∈ P.obsMask := Iff.rfl

/-- Predicate that a real `m × m` matrix `X` is a positive definite completion of `P`. -/
def PartialSymmMatrix.IsPDCompletion {m : ℕ} (P : PartialSymmMatrix m)
    (X : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  X.IsSymm ∧ X.PosDef ∧ Matrix.AgreesOnMask P.obsMask X P.values

/-- Definitional unfolding of `PartialSymmMatrix.IsPDCompletion`. -/
theorem PartialSymmMatrix.isPDCompletion_def {m : ℕ} (P : PartialSymmMatrix m)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    P.IsPDCompletion X ↔ X.IsSymm ∧ X.PosDef ∧ Matrix.AgreesOnMask P.obsMask X P.values :=
  Iff.rfl

/-- Logical characterization of `PartialSymmMatrix.IsPDCompletion`. -/
@[simp, grind =]
theorem PartialSymmMatrix.isPDCompletion_iff {m : ℕ} (P : PartialSymmMatrix m)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    P.IsPDCompletion X ↔ X.IsSymm ∧ X.PosDef ∧ Matrix.AgreesOnMask P.obsMask X P.values :=
  Iff.rfl

/-- Predicate that a real `m × m` matrix `X` is a positive semidefinite completion of `P`. -/
def PartialSymmMatrix.IsPSDCompletion {m : ℕ} (P : PartialSymmMatrix m)
    (X : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  X.IsSymm ∧ X.PosSemidef ∧ Matrix.AgreesOnMask P.obsMask X P.values

/-- Definitional unfolding of `PartialSymmMatrix.IsPSDCompletion`. -/
theorem PartialSymmMatrix.isPSDCompletion_def {m : ℕ} (P : PartialSymmMatrix m)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    P.IsPSDCompletion X ↔ X.IsSymm ∧ X.PosSemidef ∧ Matrix.AgreesOnMask P.obsMask X P.values :=
  Iff.rfl

/-- Logical characterization of `PartialSymmMatrix.IsPSDCompletion`. -/
@[simp, grind =]
theorem PartialSymmMatrix.isPSDCompletion_iff {m : ℕ} (P : PartialSymmMatrix m)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    P.IsPSDCompletion X ↔ X.IsSymm ∧ X.PosSemidef ∧ Matrix.AgreesOnMask P.obsMask X P.values :=
  Iff.rfl

/-- Every positive definite completion of `P` is a positive semidefinite completion of `P`. -/
theorem PartialSymmMatrix.IsPDCompletion.isPSDCompletion {m : ℕ} {P : PartialSymmMatrix m}
    {X : Matrix (Fin m) (Fin m) ℝ} (h : P.IsPDCompletion X) : P.IsPSDCompletion X :=
  ⟨h.1, h.2.1.posSemidef, h.2.2⟩

/-- The set of positive definite completions of any `PartialSymmMatrix m` is convex. -/
theorem convex_pdCompletions {m : ℕ} (P : PartialSymmMatrix m) :
    Convex ℝ {X : Matrix (Fin m) (Fin m) ℝ | P.IsPDCompletion X} := by
  rintro X hX Y hY a b ha hb hab
  rcases hX with ⟨hXs, hXpd, hXag⟩
  rcases hY with ⟨hYs, hYpd, hYag⟩
  have hsymm : (a • X + b • Y).IsSymm := by
    ext i j
    simp [hXs.apply i j, hYs.apply i j]
  refine ⟨hsymm, posDef_iff_isSymm_and_dotProduct_pos.mpr ⟨hsymm, fun c hc ↦ ?_⟩, ?_⟩
  · have hqX := (posDef_iff_isSymm_and_dotProduct_pos.mp hXpd).2 c hc
    have hqY := (posDef_iff_isSymm_and_dotProduct_pos.mp hYpd).2 c hc
    have hquad : c ⬝ᵥ (a • X + b • Y) *ᵥ c = a * (c ⬝ᵥ X *ᵥ c) + b * (c ⬝ᵥ Y *ᵥ c) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [hquad]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [zero_mul, zero_add, hb1, one_mul]
      exact hqY
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hqX) (mul_nonneg hb hqY.le)
  · intro i j hij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hXag i j hij, hYag i j hij]
    calc a * P.values i j + b * P.values i j = (a + b) * P.values i j := by ring
      _ = P.values i j := by rw [hab, one_mul]

/-- The set of positive semidefinite completions of any `PartialSymmMatrix m` is convex. -/
theorem convex_psdCompletions {m : ℕ} (P : PartialSymmMatrix m) :
    Convex ℝ {X : Matrix (Fin m) (Fin m) ℝ | P.IsPSDCompletion X} := by
  rintro X hX Y hY a b ha hb hab
  rcases hX with ⟨hXs, hXpsd, hXag⟩
  rcases hY with ⟨hYs, hYpsd, hYag⟩
  have hsymm : (a • X + b • Y).IsSymm := by
    ext i j
    simp [hXs.apply i j, hYs.apply i j]
  refine ⟨hsymm, posSemidef_iff_isSymm_and_dotProduct_nonneg.mpr ⟨hsymm, fun c ↦ ?_⟩, ?_⟩
  · have hqX := (posSemidef_iff_isSymm_and_dotProduct_nonneg.mp hXpsd).2 c
    have hqY := (posSemidef_iff_isSymm_and_dotProduct_nonneg.mp hYpsd).2 c
    have hquad : c ⬝ᵥ (a • X + b • Y) *ᵥ c = a * (c ⬝ᵥ X *ᵥ c) + b * (c ⬝ᵥ Y *ᵥ c) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [hquad]
    exact add_nonneg (mul_nonneg ha hqX) (mul_nonneg hb hqY)
  · intro i j hij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hXag i j hij, hYag i j hij]
    calc a * P.values i j + b * P.values i j = (a + b) * P.values i j := by ring
      _ = P.values i j := by rw [hab, one_mul]

/-! ### 2. Missing-diagonal reduction and recursive off-diagonal completion -/

/-- Delete row and column `i₀` from a partially observed `(n + 1) × (n + 1)` symmetric matrix. -/
def PartialSymmMatrix.deleteIndex {n : ℕ} (P : PartialSymmMatrix (n + 1)) (i₀ : Fin (n + 1)) :
    PartialSymmMatrix n where
  obsMask := {p : Fin n × Fin n | (i₀.succAbove p.1, i₀.succAbove p.2) ∈ P.obsMask}
  values := P.values.submatrix i₀.succAbove i₀.succAbove
  symm_obsMask _ _ h := P.symm_obsMask h
  symm_values _ _ h := P.symm_values h

/-- Definitional unfolding of `PartialSymmMatrix.deleteIndex`. -/
theorem PartialSymmMatrix.deleteIndex_def {n : ℕ} (P : PartialSymmMatrix (n + 1))
    (i₀ : Fin (n + 1)) :
    P.deleteIndex i₀ =
      { obsMask := {p : Fin n × Fin n | (i₀.succAbove p.1, i₀.succAbove p.2) ∈ P.obsMask}
        values := P.values.submatrix i₀.succAbove i₀.succAbove
        symm_obsMask := fun _ _ h ↦ P.symm_obsMask h
        symm_values := fun _ _ h ↦ P.symm_values h } := by rfl

/-- Observation mask membership for `PartialSymmMatrix.deleteIndex`. -/
@[simp, grind =]
theorem PartialSymmMatrix.deleteIndex_obsMask {n : ℕ} (P : PartialSymmMatrix (n + 1))
    (i₀ : Fin (n + 1)) (p : Fin n × Fin n) :
    p ∈ (P.deleteIndex i₀).obsMask ↔ (i₀.succAbove p.1, i₀.succAbove p.2) ∈ P.obsMask := Iff.rfl

/-- Ambient matrix values for `PartialSymmMatrix.deleteIndex`. -/
@[simp, grind =]
theorem PartialSymmMatrix.deleteIndex_values {n : ℕ} (P : PartialSymmMatrix (n + 1))
    (i₀ : Fin (n + 1)) (r s : Fin n) :
    (P.deleteIndex i₀).values r s = P.values (i₀.succAbove r) (i₀.succAbove s) := by rfl

/-- Equivalence `Fin n ⊕ Fin 1 ≃ Fin (n + 1)` inserting a single distinguished index `i₀`. -/
def insertIndexEquiv {n : ℕ} (i₀ : Fin (n + 1)) : Fin n ⊕ Fin 1 ≃ Fin (n + 1) where
  toFun
    | Sum.inl r => i₀.succAbove r
    | Sum.inr _ => i₀
  invFun k :=
    if hk : k.val < i₀.val then Sum.inl ⟨k.val, by omega⟩
    else if hk' : k.val = i₀.val then Sum.inr 0
    else Sum.inl ⟨k.val - 1, by omega⟩
  left_inv
    | Sum.inl r => by
        dsimp [Fin.succAbove]
        by_cases hr : r.castSucc < i₀
        · have hlt : r.val < i₀.val := Fin.lt_def.mp hr
          simp [hr, hlt]
        · have hge : i₀.val ≤ r.val := Nat.not_lt.mp fun h ↦ hr (Fin.lt_def.mpr h)
          simp [hr, show ¬ r.val + 1 < i₀.val by omega, show ¬ r.val + 1 = i₀.val by omega]
    | Sum.inr j => by
        rw [Subsingleton.elim j 0]
        simp
  right_inv k := by
    dsimp
    split_ifs with hk hk'
    · dsimp [Fin.succAbove]
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Fin.lt_def.mpr hk))]
    · exact Fin.ext hk'.symm
    · dsimp [Fin.succAbove]
      rw [ite_eq_right_iff.mpr fun hlt ↦ by
        have := Fin.lt_def.mp hlt; dsimp at this; omega]
      exact Fin.ext (by dsimp; omega)

/-- Definitional unfolding of `insertIndexEquiv`. -/
theorem insertIndexEquiv_def {n : ℕ} (i₀ : Fin (n + 1)) :
    insertIndexEquiv i₀ =
      { toFun := fun
          | Sum.inl r => i₀.succAbove r
          | Sum.inr _ => i₀
        invFun := fun k ↦
          if hk : k.val < i₀.val then Sum.inl ⟨k.val, by omega⟩
          else if hk' : k.val = i₀.val then Sum.inr 0
          else Sum.inl ⟨k.val - 1, by omega⟩
        left_inv := fun
          | Sum.inl r => by
              dsimp [Fin.succAbove]
              by_cases hr : r.castSucc < i₀
              · have hlt : r.val < i₀.val := Fin.lt_def.mp hr
                simp [hr, hlt]
              · have hge : i₀.val ≤ r.val := Nat.not_lt.mp fun h ↦ hr (Fin.lt_def.mpr h)
                simp [hr, show ¬ r.val + 1 < i₀.val by omega, show ¬ r.val + 1 = i₀.val by omega]
          | Sum.inr j => by
              rw [Subsingleton.elim j 0]
              simp
        right_inv := fun k ↦ by
          dsimp
          split_ifs with hk hk'
          · dsimp [Fin.succAbove]
            rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Fin.lt_def.mpr hk))]
          · exact Fin.ext hk'.symm
          · dsimp [Fin.succAbove]
            rw [ite_eq_right_iff.mpr fun hlt ↦ by
              have := Fin.lt_def.mp hlt; dsimp at this; omega]
            exact Fin.ext (by dsimp; omega) } := by rfl

/-- Given an `n × n` matrix `Y`, extend it to `(n + 1) × (n + 1)` by inserting row/column `i₀`
with observed off-diagonal entries from `P` (defaulting unobserved entries to `0`) and diagonal
entry `v ⬝ᵥ (Y⁻¹ *ᵥ v) + 1`. -/
noncomputable def PartialSymmMatrix.extendMissingDiag {n : ℕ} (P : PartialSymmMatrix (n + 1))
    (i₀ : Fin (n + 1)) (Y : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := by
  classical
  let v : Fin n → ℝ := fun r ↦
    if (i₀, i₀.succAbove r) ∈ P.obsMask then P.values i₀ (i₀.succAbove r) else 0
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun r _ ↦ v r
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ v ⬝ᵥ (Y⁻¹ *ᵥ v) + 1
  exact (Matrix.fromBlocks Y B Bᴴ D).submatrix
    (insertIndexEquiv i₀).symm (insertIndexEquiv i₀).symm

/-- Definitional unfolding of `PartialSymmMatrix.extendMissingDiag`. -/
theorem PartialSymmMatrix.extendMissingDiag_def {n : ℕ} (P : PartialSymmMatrix (n + 1))
    (i₀ : Fin (n + 1)) (Y : Matrix (Fin n) (Fin n) ℝ) :
    P.extendMissingDiag i₀ Y = by
      classical
      let v : Fin n → ℝ := fun r ↦
        if (i₀, i₀.succAbove r) ∈ P.obsMask then P.values i₀ (i₀.succAbove r) else 0
      let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun r _ ↦ v r
      let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ v ⬝ᵥ (Y⁻¹ *ᵥ v) + 1
      exact (Matrix.fromBlocks Y B Bᴴ D).submatrix
        (insertIndexEquiv i₀).symm (insertIndexEquiv i₀).symm := by rfl

/-- If `(i₀, i₀) ∉ P.obsMask` and `Y` is a PD completion of `P.deleteIndex i₀`, then
`P.extendMissingDiag i₀ Y` is a PD completion of `P`. -/
theorem PartialSymmMatrix.isPDCompletion_extendMissingDiag {n : ℕ}
    (P : PartialSymmMatrix (n + 1)) {i₀ : Fin (n + 1)} (hdiag : (i₀, i₀) ∉ P.obsMask)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : (P.deleteIndex i₀).IsPDCompletion Y) :
    P.IsPDCompletion (P.extendMissingDiag i₀ Y) := by
  classical
  rcases hY with ⟨hYs, hYpd, hYag⟩
  let v : Fin n → ℝ := fun r ↦
    if (i₀, i₀.succAbove r) ∈ P.obsMask then P.values i₀ (i₀.succAbove r) else 0
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun r _ ↦ v r
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ v ⬝ᵥ (Y⁻¹ *ᵥ v) + 1
  let M : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := Matrix.fromBlocks Y B Bᴴ D
  have hD_herm : D.IsHermitian := by
    ext i j
    simp [D]
  have hM_herm : M.IsHermitian :=
    Matrix.IsHermitian.fromBlocks (Matrix.isHermitian_iff_isSymm.mpr hYs) rfl hD_herm
  let _ : Invertible Y := hYpd.isUnit.invertible
  have hS_herm : (D - Bᴴ * Y⁻¹ * B).IsHermitian :=
    hD_herm.sub (Matrix.isHermitian_conjTranspose_mul_mul B hYpd.inv.isHermitian)
  have hS_pd : (D - Bᴴ * Y⁻¹ * B).PosDef := by
    refine posDef_iff_isSymm_and_dotProduct_pos.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mp hS_herm, fun c hc ↦ ?_⟩
    have hc0 : c 0 ≠ 0 := fun h0 ↦ hc (funext fun x ↦ Subsingleton.elim x 0 ▸ h0)
    have hS00 : (D - Bᴴ * Y⁻¹ * B) 0 0 = 1 := by
      simp only [Matrix.sub_apply, D, B, Matrix.of_apply, dotProduct, Matrix.mulVec,
        Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
      have hsum : ∑ j : Fin n, (∑ j_1 : Fin n, v j_1 * Y⁻¹ j_1 j) * v j =
          ∑ x : Fin n, v x * ∑ x_1 : Fin n, Y⁻¹ x x_1 * v x_1 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hsum]
      ring
    have hquad : c ⬝ᵥ (D - Bᴴ * Y⁻¹ * B) *ᵥ c = c 0 * ((D - Bᴴ * Y⁻¹ * B) 0 0 * c 0) := by
      simp [dotProduct, Matrix.mulVec]
    rw [hquad, hS00]
    nlinarith [sq_pos_of_ne_zero hc0]
  have hM_psd : M.PosSemidef := (Matrix.PosDef.fromBlocks₁₁ B D hYpd).mpr hS_pd.posSemidef
  have hM_det : 0 < M.det := by
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    exact mul_pos hYpd.det_pos hS_pd.det_pos
  have hM_pd : M.PosDef :=
    hM_psd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (IsUnit.mk0 _ hM_det.ne'))
  have hX_pd : (P.extendMissingDiag i₀ Y).PosDef :=
    hM_pd.submatrix (insertIndexEquiv i₀).symm.injective
  refine ⟨Matrix.isHermitian_iff_isSymm.mp hX_pd.isHermitian, hX_pd, fun i j hij ↦ ?_⟩
  have hX_apply : P.extendMissingDiag i₀ Y i j =
      M ((insertIndexEquiv i₀).symm i) ((insertIndexEquiv i₀).symm j) := rfl
  rw [hX_apply]
  rcases hi : (insertIndexEquiv i₀).symm i with r | a <;>
    rcases hj : (insertIndexEquiv i₀).symm j with s | b
  · have hi_eq : i = i₀.succAbove r := by
      have := congrArg (insertIndexEquiv i₀) hi
      rw [Equiv.apply_symm_apply] at this
      exact this
    have hj_eq : j = i₀.succAbove s := by
      have := congrArg (insertIndexEquiv i₀) hj
      rw [Equiv.apply_symm_apply] at this
      exact this
    rw [hi_eq, hj_eq] at hij ⊢
    exact hYag r s hij
  · have hi_eq : i = i₀.succAbove r := by
      have := congrArg (insertIndexEquiv i₀) hi
      rw [Equiv.apply_symm_apply] at this
      exact this
    have hj_eq : j = i₀ := by
      have := congrArg (insertIndexEquiv i₀) hj
      rw [Equiv.apply_symm_apply] at this
      exact this
    rw [hi_eq, hj_eq] at hij ⊢
    have hsym_mask : (i₀, i₀.succAbove r) ∈ P.obsMask := P.symm_obsMask hij
    simp only [M, Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply, v,
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hsym_mask)]
    exact (P.symm_values hij).symm
  · have hi_eq : i = i₀ := by
      have := congrArg (insertIndexEquiv i₀) hi
      rw [Equiv.apply_symm_apply] at this
      exact this
    have hj_eq : j = i₀.succAbove s := by
      have := congrArg (insertIndexEquiv i₀) hj
      rw [Equiv.apply_symm_apply] at this
      exact this
    rw [hi_eq, hj_eq] at hij ⊢
    simp only [M, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, star_trivial,
      B, Matrix.of_apply, v, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hij)]
  · have hi_eq : i = i₀ := by
      have := congrArg (insertIndexEquiv i₀) hi
      rw [Equiv.apply_symm_apply] at this
      exact this
    have hj_eq : j = i₀ := by
      have := congrArg (insertIndexEquiv i₀) hj
      rw [Equiv.apply_symm_apply] at this
      exact this
    rw [hi_eq, hj_eq] at hij
    exact False.elim (hdiag hij)

/-- **Missing-diagonal deletion reduction**: if `(i₀, i₀) ∉ P.obsMask`, then `P` admits a positive
definite completion if and only if its `(n × n)` principal submatrix `P.deleteIndex i₀` admits a
positive definite completion. -/
theorem exists_pdCompletion_iff_delete_missing_diag {n : ℕ} (P : PartialSymmMatrix (n + 1))
    {i₀ : Fin (n + 1)} (hdiag : (i₀, i₀) ∉ P.obsMask) :
    (∃ X, P.IsPDCompletion X) ↔ ∃ Y, (P.deleteIndex i₀).IsPDCompletion Y := by
  refine ⟨?_, fun ⟨Y, hY⟩ ↦ ⟨P.extendMissingDiag i₀ Y, P.isPDCompletion_extendMissingDiag hdiag hY⟩⟩
  rintro ⟨X, hXs, hXpd, hXag⟩
  refine ⟨X.submatrix i₀.succAbove i₀.succAbove, hXs.submatrix i₀.succAbove,
    hXpd.submatrix (fun _ _ h ↦ Fin.succAbove_right_injective h), fun r s hrs ↦ ?_⟩
  exact hXag (i₀.succAbove r) (i₀.succAbove s) hrs

private theorem detQuadA_lt_zero_of_upperLeft_posDef {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hm : 2 ≤ m) (h1 : (upperLeftSubmatrix X).PosDef) : detQuadA X < 0 := by
  by_cases hm2 : m = 2
  · rw [detQuadA_def, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hm2)]
    norm_num
  · have hA_eq : interiorSubmatrix X = lowerRightSubmatrix (upperLeftSubmatrix X) := by
      ext i j
      simp [interiorSubmatrix_apply, lowerRightSubmatrix_apply, upperLeftSubmatrix_apply]
    have hA_pd : (interiorSubmatrix X).PosDef := by
      rw [hA_eq]
      exact posDef_lowerRightSubmatrix h1
    exact detQuadA_lt_zero_of_interiorSubmatrix_posDef hm hA_pd

private theorem det_updateCornerSymm_vertex {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hm : 2 ≤ m)
    (hX : X.IsSymm) (ha : detQuadA X ≠ 0) :
    (updateCornerSymm X (-detQuadB X / (2 * detQuadA X))).det =
      -(detQuadB X ^ 2 - 4 * detQuadA X * detQuadC X) / (4 * detQuadA X) := by
  rw [det_updateCornerSymm_eq_quadratic hm hX]
  field_simp [ha]
  ring

private theorem agreesOnMask_updateCornerSymm {m : ℕ} (hm : 2 ≤ m) (P : PartialSymmMatrix m)
    (hmiss : (⟨0, by omega⟩, ⟨m - 1, by omega⟩) ∉ P.obsMask)
    {X : Matrix (Fin m) (Fin m) ℝ} (hag : Matrix.AgreesOnMask P.obsMask X P.values) (t : ℝ) :
    Matrix.AgreesOnMask P.obsMask (updateCornerSymm X t) P.values := by
  intro i j hij
  rw [updateCornerSymm_apply]
  split_ifs with hcorner
  · exfalso
    rcases hcorner with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp at hj1 ⊢; omega)
      exact hmiss (hi_eq ▸ hj_eq ▸ hij)
    · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp at hi1 ⊢; omega)
      have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      exact hmiss (P.symm_obsMask (hi_eq ▸ hj_eq ▸ hij))
  · exact hag i j hij

/-- **Recursive PD completion step**: when `(0, m - 1)` is unobserved (`2 ≤ m`), `P` has a PD
completion if and only if there exists a symmetric matrix `X` agreeing with `P.values` on
`P.obsMask` whose upper-left and lower-right `(m - 1) × (m - 1)` submatrices are both PD. -/
theorem exists_pdCompletion_iff_submatrices {m : ℕ} (hm : 2 ≤ m) (P : PartialSymmMatrix m)
    (hmiss : (⟨0, by omega⟩, ⟨m - 1, by omega⟩) ∉ P.obsMask) :
    (∃ X, P.IsPDCompletion X) ↔
      ∃ X : Matrix (Fin m) (Fin m) ℝ,
        X.IsSymm ∧ Matrix.AgreesOnMask P.obsMask X P.values ∧
        (upperLeftSubmatrix X).PosDef ∧ (lowerRightSubmatrix X).PosDef := by
  refine ⟨fun ⟨X, hXs, hXpd, hXag⟩ ↦
    ⟨X, hXs, hXag, posDef_upperLeftSubmatrix hXpd, posDef_lowerRightSubmatrix hXpd⟩, ?_⟩
  rintro ⟨X, hXs, hXag, h1, h2⟩
  have ha_neg : detQuadA X < 0 := detQuadA_lt_zero_of_upperLeft_posDef hm h1
  let t : ℝ := -detQuadB X / (2 * detQuadA X)
  let Y : Matrix (Fin m) (Fin m) ℝ := updateCornerSymm X t
  have hYs : Y.IsSymm := isSymm_updateCornerSymm hXs t
  have hY_det : 0 < Y.det := by
    change 0 < (updateCornerSymm X t).det
    rw [det_updateCornerSymm_vertex hm hXs ha_neg.ne, detQuad_discriminant hm hXs]
    exact div_pos_of_neg_of_neg
      (neg_lt_zero.mpr (mul_pos (mul_pos (by norm_num) h1.det_pos) h2.det_pos))
      (mul_neg_of_pos_of_neg (by norm_num) ha_neg)
  have hY_pd : Y.PosDef := by
    rw [sylvester_posDef_iff hYs]
    intro b hb1 hbm
    by_cases hbeq : b = m
    · subst hbeq
      rw [Matrix.leadingPrincipalMinor_def]
      simpa using hY_det
    · have hbm1 : b ≤ m - 1 := by omega
      rw [← leadingPrincipalMinor_upperLeftSubmatrix Y hbm1]
      have hY1 : upperLeftSubmatrix Y = upperLeftSubmatrix X :=
        upperLeftSubmatrix_updateCornerSymm X t
      rw [hY1]
      exact (sylvester_posDef_iff (isSymm_upperLeftSubmatrix hXs)).mp h1 b hb1 hbm1
  exact ⟨Y, hYs, hY_pd, agreesOnMask_updateCornerSymm hm P hmiss hXag t⟩

/-- **Recursive PSD completion step**: when `(0, m - 1)` is unobserved (`2 ≤ m`), `P` has a PSD
completion if and only if there exists a symmetric matrix `X` agreeing with `P.values` on
`P.obsMask` whose upper-left and lower-right `(m - 1) × (m - 1)` submatrices are both PSD. -/
theorem exists_psdCompletion_iff_submatrices {m : ℕ} (hm : 2 ≤ m) (P : PartialSymmMatrix m)
    (hmiss : (⟨0, by omega⟩, ⟨m - 1, by omega⟩) ∉ P.obsMask) :
    (∃ X, P.IsPSDCompletion X) ↔
      ∃ X : Matrix (Fin m) (Fin m) ℝ,
        X.IsSymm ∧ Matrix.AgreesOnMask P.obsMask X P.values ∧
        (upperLeftSubmatrix X).PosSemidef ∧ (lowerRightSubmatrix X).PosSemidef := by
  refine ⟨fun ⟨X, hXs, hXpsd, hXag⟩ ↦
    ⟨X, hXs, hXag, posSemidef_upperLeftSubmatrix hXpsd, posSemidef_lowerRightSubmatrix hXpsd⟩, ?_⟩
  rintro ⟨X, hXs, hXag, h1, h2⟩
  obtain ⟨I, hI⟩ := exists_isInnerSaturatedIndexSet X
  let M : Matrix (Fin #I) (Fin #I) ℝ := principalSubmatrix X I
  have hcardI : 2 ≤ #I := two_le_card_of_isInnerSaturatedIndexSet hm hI
  have hbI : borderIndices m ⊆ I := (isInnerSaturatedIndexSet_iff.mp hI).1
  have hMs : M.IsSymm := isSymm_principalSubmatrix hXs I
  have hM1 : (upperLeftSubmatrix M).PosSemidef :=
    posSemidef_upperLeftSubmatrix_principalSubmatrix hm hbI h1
  have hM2 : (lowerRightSubmatrix M).PosSemidef :=
    posSemidef_lowerRightSubmatrix_principalSubmatrix hm hbI h2
  have hMint_pd : (interiorSubmatrix M).PosDef :=
    posDef_interiorSubmatrix_principalSubmatrix_of_isInnerSaturatedIndexSet hm hXs hI
      (posSemidef_interiorSubmatrix_of_upperLeftSubmatrix h1)
  have haM_neg : detQuadA M < 0 := by
    by_cases hI2 : #I = 2
    · rw [detQuadA_def, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hI2)]
      norm_num
    · exact detQuadA_lt_zero_of_interiorSubmatrix_posDef hcardI hMint_pd
  let t : ℝ := -detQuadB M / (2 * detQuadA M)
  let Y : Matrix (Fin m) (Fin m) ℝ := updateCornerSymm X t
  have hYs : Y.IsSymm := isSymm_updateCornerSymm hXs t
  have hdetM_nonneg : 0 ≤ (updateCornerSymm M t).det := by
    rw [det_updateCornerSymm_vertex hcardI hMs haM_neg.ne, detQuad_discriminant hcardI hMs,
      ← neg_div_neg_eq, neg_neg, neg_mul_eq_mul_neg]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM1.det_nonneg) hM2.det_nonneg)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (neg_nonneg.mpr haM_neg.le))
  have hY_psd : Y.PosSemidef := by
    rw [posSemidef_iff_exists_innerSaturated_det_nonneg hYs]
    intro a b hab
    by_cases hb_lt : b.val + 1 < m
    · have hcs_psd : (consecutiveSubmatrix Y a b hab).PosSemidef := by
        rw [consecutiveSubmatrix_eq_consecutiveSubmatrix_upperLeftSubmatrix Y a b hab hb_lt,
          upperLeftSubmatrix_updateCornerSymm]
        exact posSemidef_consecutiveSubmatrix h1 _ _ _
      obtain ⟨I', hI'⟩ := exists_isInnerSaturatedIndexSet (consecutiveSubmatrix Y a b hab)
      exact ⟨I', hI', (posSemidef_principalSubmatrix hcs_psd I').det_nonneg⟩
    · by_cases ha_pos : 0 < a.val
      · have hcs_psd : (consecutiveSubmatrix Y a b hab).PosSemidef := by
          rw [consecutiveSubmatrix_eq_consecutiveSubmatrix_lowerRightSubmatrix Y a b hab ha_pos,
            lowerRightSubmatrix_updateCornerSymm]
          exact (Matrix.posSemidef_submatrix_equiv _).mpr (posSemidef_consecutiveSubmatrix h2 _ _ _)
        obtain ⟨I', hI'⟩ := exists_isInnerSaturatedIndexSet (consecutiveSubmatrix Y a b hab)
        exact ⟨I', hI', (posSemidef_principalSubmatrix hcs_psd I').det_nonneg⟩
      · have ha0 : a.val = 0 := by omega
        have hb1 : b.val = m - 1 := by have := b.isLt; omega
        have hlen : b.val - a.val + 1 = m := by omega
        let I' : Finset (Fin (b.val - a.val + 1)) := I.map (finCongr hlen).symm.toEmbedding
        have hcs : consecutiveSubmatrix Y a b hab =
            Y.submatrix (finCongr hlen) (finCongr hlen) := by
          ext i j
          simp only [consecutiveSubmatrix_apply, Matrix.submatrix_apply, finCongr_apply]
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        have hI'_sat : IsInnerSaturatedIndexSet (consecutiveSubmatrix Y a b hab) I' := by
          rw [hcs, isInnerSaturatedIndexSet_submatrix_finCongr]
          have hmap : I'.map (finCongr hlen).toEmbedding = I := by
            ext x; simp [I']
          rw [hmap]
          exact (isInnerSaturatedIndexSet_updateCornerSymm X t I).mpr hI
        refine ⟨I', hI'_sat, ?_⟩
        rw [det_principalSubmatrix, hcs]
        have hpm := Matrix.principalMinor_submatrix Y (finCongr hlen).toEmbedding I'
        change 0 ≤
          (Y.submatrix (finCongr hlen).toEmbedding (finCongr hlen).toEmbedding).principalMinor I'
        rw [hpm]
        have hmap : I'.map (finCongr hlen).toEmbedding = I := by
          ext x; simp [I']
        rw [hmap, ← det_principalSubmatrix,
          principalSubmatrix_updateCornerSymm_of_isInnerSaturatedIndexSet X t hm hI]
        exact hdetM_nonneg
  exact ⟨Y, hYs, hY_psd, agreesOnMask_updateCornerSymm hm P hmiss hXag t⟩

/-! ### 3. Example 3: non-chordal `5 × 5` completion and interval errata -/

/-- Observation mask of the `5 × 5` partial matrix in Example 3, omitting `(0, 4)`, `(1, 3)`,
`(2, 3)`, and their transposes. -/
def example3ObsMask : Set (Fin 5 × Fin 5) :=
  {p | p ≠ (0, 4) ∧ p ≠ (4, 0) ∧ p ≠ (1, 3) ∧ p ≠ (3, 1) ∧ p ≠ (2, 3) ∧ p ≠ (3, 2)}

/-- Definitional unfolding of `example3ObsMask`. -/
theorem example3ObsMask_def :
    example3ObsMask =
      {p | p ≠ (0, 4) ∧ p ≠ (4, 0) ∧ p ≠ (1, 3) ∧ p ≠ (3, 1) ∧ p ≠ (2, 3) ∧ p ≠ (3, 2)} := by
  rfl

/-- Membership characterization for `example3ObsMask`. -/
@[simp, grind =]
theorem mem_example3ObsMask (p : Fin 5 × Fin 5) :
    p ∈ example3ObsMask ↔
      p ≠ (0, 4) ∧ p ≠ (4, 0) ∧ p ≠ (1, 3) ∧ p ≠ (3, 1) ∧ p ≠ (2, 3) ∧ p ≠ (3, 2) :=
  Iff.rfl

/-- Observed entries matrix for Example 3 (with `0` in unobserved positions). -/
def example3Values : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0.8, 0.6, 0.8, 0;
     0.8, 1, 0.4, 0, 0.5;
     0.6, 0.4, 1, 0, 0.6;
     0.8, 0, 0, 1, 0.9;
     0, 0.5, 0.6, 0.9, 1]

/-- Definitional unfolding of `example3Values`. -/
theorem example3Values_def :
    example3Values =
      !![1, 0.8, 0.6, 0.8, 0;
         0.8, 1, 0.4, 0, 0.5;
         0.6, 0.4, 1, 0, 0.6;
         0.8, 0, 0, 1, 0.9;
         0, 0.5, 0.6, 0.9, 1] := by rfl

/-- Entrywise evaluation of `example3Values`. -/
@[simp, grind =]
theorem example3Values_apply (i j : Fin 5) :
    example3Values i j =
      (!![1, 0.8, 0.6, 0.8, 0;
          0.8, 1, 0.4, 0, 0.5;
          0.6, 0.4, 1, 0, 0.6;
          0.8, 0, 0, 1, 0.9;
          0, 0.5, 0.6, 0.9, 1] : Matrix (Fin 5) (Fin 5) ℝ) i j := by rfl

/-- The partially observed `5 × 5` symmetric matrix of Example 3. -/
def example3Partial : PartialSymmMatrix 5 where
  obsMask := example3ObsMask
  values := example3Values
  symm_obsMask i j := by
    fin_cases i <;> fin_cases j <;> simp [example3ObsMask]
  symm_values i j := by
    fin_cases i <;> fin_cases j <;> simp [example3Values]

/-- Definitional unfolding of `example3Partial`. -/
theorem example3Partial_def :
    example3Partial =
      { obsMask := example3ObsMask
        values := example3Values
        symm_obsMask := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [example3ObsMask]
        symm_values := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [example3Values] } := by
  rfl

/-- Adjacency of `0` and `3` in `example3Partial.obsGraph`. -/
theorem example3ObsGraph_adj_03 : example3Partial.obsGraph.Adj 0 3 := by
  simp [example3Partial, example3ObsMask]

/-- Adjacency of `3` and `4` in `example3Partial.obsGraph`. -/
theorem example3ObsGraph_adj_34 : example3Partial.obsGraph.Adj 3 4 := by
  simp [example3Partial, example3ObsMask]

/-- Adjacency of `4` and `1` in `example3Partial.obsGraph`. -/
theorem example3ObsGraph_adj_41 : example3Partial.obsGraph.Adj 4 1 := by
  simp [example3Partial, example3ObsMask]

/-- Adjacency of `1` and `0` in `example3Partial.obsGraph`. -/
theorem example3ObsGraph_adj_10 : example3Partial.obsGraph.Adj 1 0 := by
  simp [example3Partial, example3ObsMask]

/-- The induced 4-cycle `0 ~ 3 ~ 4 ~ 1 ~ 0` (1-based `(1, 4, 5, 2)`) in `example3Partial.obsGraph`.
-/
def example3Cycle : example3Partial.obsGraph.Walk 0 0 :=
  .cons example3ObsGraph_adj_03
    (.cons example3ObsGraph_adj_34
      (.cons example3ObsGraph_adj_41
        (.cons example3ObsGraph_adj_10 .nil)))

/-- Definitional unfolding of `example3Cycle`. -/
theorem example3Cycle_def :
    example3Cycle =
      .cons example3ObsGraph_adj_03
        (.cons example3ObsGraph_adj_34
          (.cons example3ObsGraph_adj_41
            (.cons example3ObsGraph_adj_10 .nil))) := by rfl

/-- `example3Cycle` is a simple cycle. -/
theorem isCycle_example3Cycle : example3Cycle.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, by simp [example3Cycle], by decide⟩
  simp [SimpleGraph.Walk.isTrail_def, example3Cycle]

/-- `example3Cycle` has length `4`. -/
theorem length_example3Cycle : example3Cycle.length = 4 := by
  simp [example3Cycle]

/-- `example3Cycle` is chordless in `example3Partial.obsGraph`. -/
theorem isChordless_example3Cycle : example3Cycle.IsChordless := by
  rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  simp only [example3Cycle, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil,
    or_false, Sym2.eq_iff] at hx hy ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [example3Partial, example3ObsMask]

/-- The observation graph of `example3Partial` is not chordal. -/
theorem not_isChordal_example3ObsGraph : ¬ example3Partial.obsGraph.IsChordal :=
  fun h ↦ h isCycle_example3Cycle (by simp [length_example3Cycle]) isChordless_example3Cycle

/-- Full `5 × 5` completion of `example3Partial` parameterized by missing entries `(x₁, x₂, x₃)`. -/
def example3Completed (x₁ x₂ x₃ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0.8, 0.6, 0.8, x₃;
     0.8, 1, 0.4, x₂, 0.5;
     0.6, 0.4, 1, x₁, 0.6;
     0.8, x₂, x₁, 1, 0.9;
     x₃, 0.5, 0.6, 0.9, 1]

/-- Definitional unfolding of `example3Completed`. -/
theorem example3Completed_def (x₁ x₂ x₃ : ℝ) :
    example3Completed x₁ x₂ x₃ =
      !![1, 0.8, 0.6, 0.8, x₃;
         0.8, 1, 0.4, x₂, 0.5;
         0.6, 0.4, 1, x₁, 0.6;
         0.8, x₂, x₁, 1, 0.9;
         x₃, 0.5, 0.6, 0.9, 1] := by rfl

/-- Entrywise evaluation of `example3Completed`. -/
@[simp, grind =]
theorem example3Completed_apply (x₁ x₂ x₃ : ℝ) (i j : Fin 5) :
    example3Completed x₁ x₂ x₃ i j =
      (!![1, 0.8, 0.6, 0.8, x₃;
          0.8, 1, 0.4, x₂, 0.5;
          0.6, 0.4, 1, x₁, 0.6;
          0.8, x₂, x₁, 1, 0.9;
          x₃, 0.5, 0.6, 0.9, 1] : Matrix (Fin 5) (Fin 5) ℝ) i j := by rfl

/-- `example3Completed x₁ x₂ x₃` is symmetric for all `x₁, x₂, x₃ : ℝ`. -/
theorem isSymm_example3Completed (x₁ x₂ x₃ : ℝ) : (example3Completed x₁ x₂ x₃).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example3Completed]

/-- `example3Completed x₁ x₂ x₃` agrees with `example3Partial.values` on `example3Partial.obsMask`.
-/
theorem agreesOnMask_example3Completed (x₁ x₂ x₃ : ℝ) :
    Matrix.AgreesOnMask example3Partial.obsMask (example3Completed x₁ x₂ x₃)
      example3Partial.values := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [example3Partial, example3ObsMask, example3Completed,
    example3Values]

/-- The `4 × 4` reindexed principal submatrix `Y = X_{{2,3,1,4},{2,3,1,4}}` in Example 3. -/
def example3Y (x₁ x₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0.4, 0.8, x₂;
     0.4, 1, 0.6, x₁;
     0.8, 0.6, 1, 0.8;
     x₂, x₁, 0.8, 1]

/-- Definitional unfolding of `example3Y`. -/
theorem example3Y_def (x₁ x₂ : ℝ) :
    example3Y x₁ x₂ =
      !![1, 0.4, 0.8, x₂;
         0.4, 1, 0.6, x₁;
         0.8, 0.6, 1, 0.8;
         x₂, x₁, 0.8, 1] := by rfl

/-- Entrywise evaluation of `example3Y`. -/
@[simp, grind =]
theorem example3Y_apply (x₁ x₂ : ℝ) (i j : Fin 4) :
    example3Y x₁ x₂ i j =
      (!![1, 0.4, 0.8, x₂;
          0.4, 1, 0.6, x₁;
          0.8, 0.6, 1, 0.8;
          x₂, x₁, 0.8, 1] : Matrix (Fin 4) (Fin 4) ℝ) i j := by rfl

/-- The `4 × 4` reindexed principal submatrix `Z = X_{{2,3,5,4},{2,3,5,4}}` in Example 3. -/
def example3Z (x₁ x₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0.4, 0.5, x₂;
     0.4, 1, 0.6, x₁;
     0.5, 0.6, 1, 0.9;
     x₂, x₁, 0.9, 1]

/-- Definitional unfolding of `example3Z`. -/
theorem example3Z_def (x₁ x₂ : ℝ) :
    example3Z x₁ x₂ =
      !![1, 0.4, 0.5, x₂;
         0.4, 1, 0.6, x₁;
         0.5, 0.6, 1, 0.9;
         x₂, x₁, 0.9, 1] := by rfl

/-- Entrywise evaluation of `example3Z`. -/
@[simp, grind =]
theorem example3Z_apply (x₁ x₂ : ℝ) (i j : Fin 4) :
    example3Z x₁ x₂ i j =
      (!![1, 0.4, 0.5, x₂;
          0.4, 1, 0.6, x₁;
          0.5, 0.6, 1, 0.9;
          x₂, x₁, 0.9, 1] : Matrix (Fin 4) (Fin 4) ℝ) i j := by rfl

/-- `example3Y x₁ x₂` is obtained from `example3Completed x₁ x₂ x₃` by permuting indices
`(1, 2, 0, 3)`. -/
theorem example3Y_eq_submatrix (x₁ x₂ x₃ : ℝ) :
    example3Y x₁ x₂ = (example3Completed x₁ x₂ x₃).submatrix ![1, 2, 0, 3] ![1, 2, 0, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example3Y, example3Completed]

/-- `example3Z x₁ x₂` is obtained from `example3Completed x₁ x₂ x₃` by permuting indices
`(1, 2, 4, 3)`. -/
theorem example3Z_eq_submatrix (x₁ x₂ x₃ : ℝ) :
    example3Z x₁ x₂ = (example3Completed x₁ x₂ x₃).submatrix ![1, 2, 4, 3] ![1, 2, 4, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example3Z, example3Completed]

private theorem det_fin4_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M.submatrix Fin.succ (0 : Fin 4).succAbove).det -
      M 0 1 * (M.submatrix Fin.succ (1 : Fin 4).succAbove).det +
      M 0 2 * (M.submatrix Fin.succ (2 : Fin 4).succAbove).det -
      M 0 3 * (M.submatrix Fin.succ (3 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [Fin.val_zero, Fin.val_one]
  ring

private theorem det_fin5_eq (M : Matrix (Fin 5) (Fin 5) ℝ) :
    M.det =
      M 0 0 * (M.submatrix Fin.succ (0 : Fin 5).succAbove).det -
      M 0 1 * (M.submatrix Fin.succ (1 : Fin 5).succAbove).det +
      M 0 2 * (M.submatrix Fin.succ (2 : Fin 5).succAbove).det -
      M 0 3 * (M.submatrix Fin.succ (3 : Fin 5).succAbove).det +
      M 0 4 * (M.submatrix Fin.succ (4 : Fin 5).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  norm_num [Fin.val_zero, Fin.val_one]
  ring

/-- Determinant of the `3 × 3` trailing consecutive submatrix `Y_{2:4, 2:4}` in Example 3. -/
theorem det_consecutiveSubmatrix_example3Y (x₁ x₂ : ℝ) :
    (consecutiveSubmatrix (example3Y x₁ x₂) 1 3 (by decide)).det = -x₁ ^ 2 + 0.96 * x₁ := by
  rw [Matrix.det_fin_three]
  simp [consecutiveSubmatrix_apply, example3Y]
  ring

/-- Determinant of `example3Y x₁ x₂` as a bivariate quadratic polynomial in `(x₁, x₂)`. -/
theorem det_example3Y (x₁ x₂ : ℝ) :
    (example3Y x₁ x₂).det =
      -0.36 * x₁ ^ 2 - 0.64 * x₂ ^ 2 - 0.16 * x₁ * x₂ + 0.448 * x₁ + 0.896 * x₂ - 0.3136 := by
  rw [det_fin4_eq, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three,
    Matrix.det_fin_three]
  simp [example3Y, Fin.succAbove]
  ring

/-- Determinant of the `3 × 3` trailing consecutive submatrix `Z_{2:4, 2:4}` in Example 3. -/
theorem det_consecutiveSubmatrix_example3Z (x₁ x₂ : ℝ) :
    (consecutiveSubmatrix (example3Z x₁ x₂) 1 3 (by decide)).det =
      -x₁ ^ 2 + 1.08 * x₁ - 0.17 := by
  rw [Matrix.det_fin_three]
  simp [consecutiveSubmatrix_apply, example3Z]
  ring

/-- Determinant of `example3Z x₁ x₂` as a bivariate quadratic polynomial in `(x₁, x₂)`. -/
theorem det_example3Z (x₁ x₂ : ℝ) :
    (example3Z x₁ x₂).det =
      -0.75 * x₁ ^ 2 - 0.64 * x₂ ^ 2 + 0.2 * x₁ * x₂ + 0.72 * x₁ + 0.468 * x₂ - 0.2104 := by
  rw [det_fin4_eq, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three,
    Matrix.det_fin_three]
  simp [example3Z, Fin.succAbove]
  ring

private theorem neg_quad_pos_iff {a b c d x : ℝ} (ha : a < 0) (hd : 0 < d)
    (hdisc : b ^ 2 - 4 * a * c = 4 * d) :
    0 < a * x ^ 2 + b * x + c ↔
      (b - 2 * Real.sqrt d) / (2 * (-a)) < x ∧ x < (b + 2 * Real.sqrt d) / (2 * (-a)) := by
  have ha2 : 0 < 2 * (-a) := by linarith
  have ha4 : 4 * a < 0 := by linarith
  have hsq : 4 * Real.sqrt d ^ 2 = 4 * d := by
    rw [Real.sq_sqrt hd.le]
  have hid : 4 * a * (a * x ^ 2 + b * x + c) =
      (2 * a * x + b - 2 * Real.sqrt d) * (2 * a * x + b + 2 * Real.sqrt d) := by
    linear_combination -hdisc + hsq
  have hlt_iff : 0 < a * x ^ 2 + b * x + c ↔ 4 * a * (a * x ^ 2 + b * x + c) < 0 :=
    ⟨fun h ↦ mul_neg_of_neg_of_pos ha4 h, fun h ↦ pos_of_mul_neg_right h ha4.le⟩
  rw [hlt_iff, hid, mul_neg_iff]
  have hs_pos : 0 < 2 * Real.sqrt d := mul_pos (by norm_num) (Real.sqrt_pos.mpr hd)
  refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ ↦ Or.inr ⟨?_, ?_⟩⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; linarith
    · rw [div_lt_iff₀ ha2, lt_div_iff₀ ha2]
      constructor <;> linarith
  · rw [div_lt_iff₀ ha2] at hlo
    linarith
  · rw [lt_div_iff₀ ha2] at hhi
    linarith

/-- Repaired exact positivity characterization for `det(Y_{2:4, 2:4}) > 0` and `det(Y) > 0` in
Example 3. -/
theorem det_example3Y_pos_iff (x₁ x₂ : ℝ) :
    (0 < (consecutiveSubmatrix (example3Y x₁ x₂) 1 3 (by decide)).det ∧
      0 < (example3Y x₁ x₂).det) ↔
      (0 < x₁ ∧ x₁ < 0.96) ∧
        ((-0.16 * x₁ + 0.896) - 2 * Real.sqrt (0.224 * (-x₁ ^ 2 + 0.96 * x₁))) / 1.28 < x₂ ∧
        x₂ < ((-0.16 * x₁ + 0.896) + 2 * Real.sqrt (0.224 * (-x₁ ^ 2 + 0.96 * x₁))) / 1.28 := by
  rw [det_consecutiveSubmatrix_example3Y, det_example3Y]
  have hx1_iff : 0 < -x₁ ^ 2 + 0.96 * x₁ ↔ 0 < x₁ ∧ x₁ < 0.96 := by
    have hfac : -x₁ ^ 2 + 0.96 * x₁ = x₁ * (0.96 - x₁) := by ring
    rw [hfac, mul_pos_iff]
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, sub_pos.mpr h2⟩⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, sub_pos.mp h2⟩
    · exfalso; linarith
  have hden : (2 : ℝ) * -(-0.64) = 1.28 := by norm_num
  refine ⟨fun ⟨h3, h4⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  · have hx1 := hx1_iff.mp h3
    refine ⟨hx1, ?_⟩
    have hquad : -0.36 * x₁ ^ 2 - 0.64 * x₂ ^ 2 - 0.16 * x₁ * x₂ + 0.448 * x₁ + 0.896 * x₂ -
        0.3136 =
        (-0.64) * x₂ ^ 2 + (-0.16 * x₁ + 0.896) * x₂ +
          (-0.36 * x₁ ^ 2 + 0.448 * x₁ - 0.3136) := by ring
    rw [hquad] at h4
    have hres := (neg_quad_pos_iff (a := -0.64) (b := -0.16 * x₁ + 0.896)
      (c := -0.36 * x₁ ^ 2 + 0.448 * x₁ - 0.3136) (d := 0.224 * (-x₁ ^ 2 + 0.96 * x₁))
      (by norm_num) (mul_pos (by norm_num) h3) (by ring)).mp h4
    rwa [hden] at hres
  · have h3 := hx1_iff.mpr hx1
    refine ⟨h3, ?_⟩
    have hquad : -0.36 * x₁ ^ 2 - 0.64 * x₂ ^ 2 - 0.16 * x₁ * x₂ + 0.448 * x₁ + 0.896 * x₂ -
        0.3136 =
        (-0.64) * x₂ ^ 2 + (-0.16 * x₁ + 0.896) * x₂ +
          (-0.36 * x₁ ^ 2 + 0.448 * x₁ - 0.3136) := by ring
    rw [hquad]
    refine (neg_quad_pos_iff (a := -0.64) (b := -0.16 * x₁ + 0.896)
      (c := -0.36 * x₁ ^ 2 + 0.448 * x₁ - 0.3136) (d := 0.224 * (-x₁ ^ 2 + 0.96 * x₁))
      (by norm_num) (mul_pos (by norm_num) h3) (by ring)).mpr ?_
    rwa [hden]

/-- Repaired exact positivity characterization for `det(Z_{2:4, 2:4}) > 0` and `det(Z) > 0` in
Example 3. -/
theorem det_example3Z_pos_iff (x₁ x₂ : ℝ) :
    (0 < (consecutiveSubmatrix (example3Z x₁ x₂) 1 3 (by decide)).det ∧
      0 < (example3Z x₁ x₂).det) ↔
      (0.54 - 0.08 * Real.sqrt 19 < x₁ ∧ x₁ < 0.54 + 0.08 * Real.sqrt 19) ∧
        ((0.2 * x₁ + 0.468) - 2 * Real.sqrt (0.47 * (-x₁ ^ 2 + 1.08 * x₁ - 0.17))) / 1.28 < x₂ ∧
        x₂ < ((0.2 * x₁ + 0.468) + 2 * Real.sqrt (0.47 * (-x₁ ^ 2 + 1.08 * x₁ - 0.17))) / 1.28 := by
  rw [det_consecutiveSubmatrix_example3Z, det_example3Z]
  have hx1_iff : 0 < -x₁ ^ 2 + 1.08 * x₁ - 0.17 ↔
      0.54 - 0.08 * Real.sqrt 19 < x₁ ∧ x₁ < 0.54 + 0.08 * Real.sqrt 19 := by
    have hq : -x₁ ^ 2 + 1.08 * x₁ - 0.17 = (-1) * x₁ ^ 2 + 1.08 * x₁ + (-0.17) := by ring
    rw [hq, neg_quad_pos_iff (a := -1) (b := 1.08) (c := -0.17) (d := 0.0064 * 19)
      (by norm_num) (by norm_num) (by norm_num)]
    have hsqrt : Real.sqrt (0.0064 * 19) = 0.08 * Real.sqrt 19 := by
      rw [show (0.0064 : ℝ) * 19 = 0.08 ^ 2 * 19 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    constructor <;> (intro ⟨h1, h2⟩; constructor <;> linarith)
  have hden : (2 : ℝ) * -(-0.64) = 1.28 := by norm_num
  refine ⟨fun ⟨h3, h4⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  · have hx1 := hx1_iff.mp h3
    refine ⟨hx1, ?_⟩
    have hquad : -0.75 * x₁ ^ 2 - 0.64 * x₂ ^ 2 + 0.2 * x₁ * x₂ + 0.72 * x₁ + 0.468 * x₂ -
        0.2104 =
        (-0.64) * x₂ ^ 2 + (0.2 * x₁ + 0.468) * x₂ +
          (-0.75 * x₁ ^ 2 + 0.72 * x₁ - 0.2104) := by ring
    rw [hquad] at h4
    have hres := (neg_quad_pos_iff (a := -0.64) (b := 0.2 * x₁ + 0.468)
      (c := -0.75 * x₁ ^ 2 + 0.72 * x₁ - 0.2104) (d := 0.47 * (-x₁ ^ 2 + 1.08 * x₁ - 0.17))
      (by norm_num) (mul_pos (by norm_num) h3) (by ring)).mp h4
    rwa [hden] at hres
  · have h3 := hx1_iff.mpr hx1
    refine ⟨h3, ?_⟩
    have hquad : -0.75 * x₁ ^ 2 - 0.64 * x₂ ^ 2 + 0.2 * x₁ * x₂ + 0.72 * x₁ + 0.468 * x₂ -
        0.2104 =
        (-0.64) * x₂ ^ 2 + (0.2 * x₁ + 0.468) * x₂ +
          (-0.75 * x₁ ^ 2 + 0.72 * x₁ - 0.2104) := by ring
    rw [hquad]
    refine (neg_quad_pos_iff (a := -0.64) (b := 0.2 * x₁ + 0.468)
      (c := -0.75 * x₁ ^ 2 + 0.72 * x₁ - 0.2104) (d := 0.47 * (-x₁ ^ 2 + 1.08 * x₁ - 0.17))
      (by norm_num) (mul_pos (by norm_num) h3) (by ring)).mpr ?_
    rwa [hden]

/-- **Counterexample to the literal conditional intervals in Example 3 (lines 398 & 407)**: at
`(x₁, x₂) = (0.5, 0.5)`, both `example3Y 0.5 0.5` and `example3Z 0.5 0.5` have strictly positive
determinants (and `x₁ = 0.5` lies in both feasible `x₁`-intervals), yet `x₂ = 0.5` lies outside
both literal intervals printed in lines 398 and 407, and every `x₂` inside the literal line-398
interval at `x₁ = 0.5` actually yields `det(example3Y 0.5 x₂) < 0`. -/
theorem not_example3_literal_intervals :
    0 < (example3Y 0.5 0.5).det ∧
    0 < (example3Z 0.5 0.5).det ∧
    ¬ (((0.16 * 0.5 - 0.896) - Real.sqrt (0.224 * (-0.5 ^ 2 + 0.96 * 0.5))) / 1.28 < (0.5 : ℝ) ∧
        (0.5 : ℝ) < ((0.16 * 0.5 - 0.896) + Real.sqrt (0.224 * (-0.5 ^ 2 + 0.96 * 0.5))) / 1.28) ∧
    ¬ (((-0.2 * 0.5 - 0.468) - Real.sqrt (0.47 * (-0.5 ^ 2 + 1.08 * 0.5 - 0.17))) / 1.28 <
          (0.5 : ℝ) ∧
        (0.5 : ℝ) <
          ((-0.2 * 0.5 - 0.468) + Real.sqrt (0.47 * (-0.5 ^ 2 + 1.08 * 0.5 - 0.17))) / 1.28) ∧
    ∀ x₂ : ℝ,
      ((0.16 * 0.5 - 0.896) - Real.sqrt (0.224 * (-0.5 ^ 2 + 0.96 * 0.5))) / 1.28 < x₂ →
      x₂ < ((0.16 * 0.5 - 0.896) + Real.sqrt (0.224 * (-0.5 ^ 2 + 0.96 * 0.5))) / 1.28 →
      (example3Y 0.5 x₂).det < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [det_example3Y]
    norm_num
  · rw [det_example3Z]
    norm_num
  · rintro ⟨_, hhi⟩
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1.28)] at hhi
    have hs_le : Real.sqrt (0.224 * (-0.5 ^ 2 + 0.96 * 0.5)) ≤ 1 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  · rintro ⟨_, hhi⟩
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1.28)] at hhi
    have hs_le : Real.sqrt (0.47 * (-0.5 ^ 2 + 1.08 * 0.5 - 0.17)) ≤ 1 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  · intro x₂ _ hhi
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1.28)] at hhi
    rw [det_example3Y]
    have hs_le : Real.sqrt (0.224 * (-0.5 ^ 2 + 0.96 * 0.5)) ≤ 0.3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hx2_neg : x₂ < 0 := by linarith
    nlinarith [sq_nonneg (x₂ - 0.6375)]

/-- Explicit positive definite completion of `example3Partial` with
`(x₁, x₂, x₃) = (0.5, 0.5, 0.77)`. -/
def example3PDCompletion : Matrix (Fin 5) (Fin 5) ℝ :=
  example3Completed 0.5 0.5 0.77

/-- Definitional unfolding of `example3PDCompletion`. -/
theorem example3PDCompletion_def :
    example3PDCompletion = example3Completed 0.5 0.5 0.77 := by rfl

private theorem det_example3PDCompletion_pos : 0 < example3PDCompletion.det := by
  rw [example3PDCompletion_def, det_fin5_eq, det_fin4_eq, det_fin4_eq, det_fin4_eq, det_fin4_eq,
    det_fin4_eq]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, example3Completed_apply,
    Fin.succAbove, Fin.succ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- `example3PDCompletion` is a positive definite completion of `example3Partial`. -/
theorem isPDCompletion_example3PDCompletion :
    example3Partial.IsPDCompletion example3PDCompletion := by
  have hsymm : example3PDCompletion.IsSymm := isSymm_example3Completed 0.5 0.5 0.77
  refine ⟨hsymm, (sylvester_posDef_iff hsymm).mpr ?_, agreesOnMask_example3Completed 0.5 0.5 0.77⟩
  intro b hb1 hbm
  interval_cases b
  · rw [example3PDCompletion_def, Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one]
    simp [example3Completed]
  · rw [example3PDCompletion_def, Matrix.leadingPrincipalMinor_def, Matrix.det_fin_two]
    simp [example3Completed]
    norm_num
  · rw [example3PDCompletion_def, Matrix.leadingPrincipalMinor_def, Matrix.det_fin_three]
    simp [example3Completed]
    norm_num
  · rw [example3PDCompletion_def, Matrix.leadingPrincipalMinor_def, det_fin4_eq,
      Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
    simp [example3Completed, Fin.succAbove]
    norm_num
  · rw [Matrix.leadingPrincipalMinor_def]
    simpa using det_example3PDCompletion_pos

/-- `example3Partial` admits a positive definite completion. -/
theorem exists_isPDCompletion_example3Partial : ∃ X, example3Partial.IsPDCompletion X :=
  ⟨example3PDCompletion, isPDCompletion_example3PDCompletion⟩

end Papers.arxiv_2501_00894
