module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Persistent homology of
   Morse decomposition in Markov chains based on combinatorial multivector fields",
   arXiv:2503.22308 (v1), https://arxiv.org/abs/2503.22308v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2503_22308.StabilityTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parametric Four-State Threshold-Crossing Complex and Topological Indices

Constructs the parametric $4 \times 4$ family `crossMatrix a00 a03`, the support-preserving
perturbation triples `(crossPerturbBase η, crossPerturbStoch η, crossPerturbSingle η)`, and the
closures, mouths, and `(H_1, Ind_1)` topological indices of the active cell clusters used to refute
the unguarded statements of `Lemma 1`, `Theorem 1`, and `Theorem 4` in `arXiv:2503.22308v1`.

## Main declarations
- `Papers.arxiv_2503_22308.crossMatrix`, `Papers.arxiv_2503_22308.crossPerturbBase`,
  `Papers.arxiv_2503_22308.crossPerturbStoch`, `Papers.arxiv_2503_22308.crossPerturbSingle`,
  `Papers.arxiv_2503_22308.crossPerturbBase_mem_rowStochastic`,
  `Papers.arxiv_2503_22308.crossPerturbStoch_mem_rowStochastic`,
  `Papers.arxiv_2503_22308.crossPerturbBase_support_iff_stoch`,
  `Papers.arxiv_2503_22308.crossPerturbBase_support_iff_single`,
  `Papers.arxiv_2503_22308.norm_crossPerturbBase_sub_stoch`.
- `Papers.arxiv_2503_22308.crossCellV`, `Papers.arxiv_2503_22308.crossEdge01`,
  `Papers.arxiv_2503_22308.crossEdge02`, `Papers.arxiv_2503_22308.crossEdge12`,
  `Papers.arxiv_2503_22308.crossEdge03`, `Papers.arxiv_2503_22308.crossCell_cases`.
- `Papers.arxiv_2503_22308.crossSetA`, `Papers.arxiv_2503_22308.crossSetB`,
  `Papers.arxiv_2503_22308.crossSetC`, `Papers.arxiv_2503_22308.crossSetE`,
  `Papers.arxiv_2503_22308.morseTopologicalIndex_crossSetA`,
  `Papers.arxiv_2503_22308.morseTopologicalIndex_crossSetB`,
  `Papers.arxiv_2503_22308.morseTopologicalIndex_crossSetC`,
  `Papers.arxiv_2503_22308.morseTopologicalIndex_crossSetE`,
  `Papers.arxiv_2503_22308.morseTopologicalIndex_crossUniv`.

## Source correspondence
- Section 1.2 (`main.tex:226–240`): `Theorem 1`.
- Section 4.2.3 (`main.tex:752–824`): `Theorem 4` and `Lemma 1`.

## Formalization Notes
Structural complex computations for `Papers/arxiv_2503_22308/ThresholdCounterexamples.lean` and
`README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2503_22308
open Relation Set Topology TopologicalSpace
open scoped Matrix Matrix.Norms.Elementwise

/-! ### Parametric four-state matrix family and support-preserving perturbations -/

section ParametricCrossMatrix

/-- Parametric $4 \times 4$ Markov matrix exhibiting a threshold-crossing topological index jump
between `a03 < 1 / 4` and `1 / 4 < a03`. -/
noncomputable def crossMatrix (a00 a03 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![a00, 1 / 10, 1 / 10, a03], ![1 / 10, 4 / 5, 1 / 10, 0],
    ![1 / 2, 1 / 2, 0, 0], ![1 / 4, 0, 0, 3 / 4]]

theorem crossMatrix_def (a00 a03 : ℝ) :
    crossMatrix a00 a03 = Matrix.of ![![a00, 1 / 10, 1 / 10, a03], ![1 / 10, 4 / 5, 1 / 10, 0],
      ![1 / 2, 1 / 2, 0, 0], ![1 / 4, 0, 0, 3 / 4]] := by rfl

/-- Base $4 \times 4$ row-stochastic matrix (`a₀₃ = 1 / 4 - η < 1 / 4 = a₃₀`) whose `(1, 1)`
cycle changes relative Conley index at `1 / 4 - η` before re-emerging at `1 / 4`. -/
noncomputable def crossPerturbBase (η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  crossMatrix (11 / 20 + η) (1 / 4 - η)

theorem crossPerturbBase_def (η : ℝ) :
    crossPerturbBase η = crossMatrix (11 / 20 + η) (1 / 4 - η) := by rfl

/-- Row-stochastic perturbation of `crossPerturbBase η` with identical nonzero support and
`‖crossPerturbBase η - crossPerturbStoch η‖ ≤ 2 * η`, shifting `(0, 3)` above `1 / 4`. -/
noncomputable def crossPerturbStoch (η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  crossMatrix (11 / 20 - η) (1 / 4 + η)

theorem crossPerturbStoch_def (η : ℝ) :
    crossPerturbStoch η = crossMatrix (11 / 20 - η) (1 / 4 + η) := by rfl

/-- Single-entry matrix perturbation of `crossPerturbBase η` changing only `(0, 3)` to
`1 / 4 + η` (identical nonzero support). -/
noncomputable def crossPerturbSingle (η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  crossMatrix (11 / 20 + η) (1 / 4 + η)

theorem crossPerturbSingle_def (η : ℝ) :
    crossPerturbSingle η = crossMatrix (11 / 20 + η) (1 / 4 + η) := by rfl

theorem crossPerturbBase_mem_rowStochastic {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 4) :
    crossPerturbBase η ∈ Matrix.rowStochastic ℝ (Fin 4) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [crossPerturbBase, crossMatrix] <;> linarith,
      fun i ↦ by
        fin_cases i <;>
          simp [crossPerturbBase, crossMatrix, Fin.sum_univ_four] <;> ring⟩

theorem crossPerturbStoch_mem_rowStochastic {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 11 / 20) :
    crossPerturbStoch η ∈ Matrix.rowStochastic ℝ (Fin 4) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [crossPerturbStoch, crossMatrix] <;> linarith,
      fun i ↦ by
        fin_cases i <;>
          simp [crossPerturbStoch, crossMatrix, Fin.sum_univ_four] <;> ring⟩

theorem crossPerturbBase_support_iff_stoch {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (i j : Fin 4) : crossPerturbBase η i j ≠ 0 ↔ crossPerturbStoch η i j ≠ 0 := by
  have h1 : 11 / 20 + η ≠ 0 := by linarith
  have h2 : 11 / 20 - η ≠ 0 := by linarith
  have h3 : (4 : ℝ)⁻¹ - η ≠ 0 := by linarith
  have h4 : (4 : ℝ)⁻¹ + η ≠ 0 := by linarith
  fin_cases i <;> fin_cases j <;>
    simp [crossPerturbBase, crossPerturbStoch, crossMatrix, h1, h2, h3, h4]

theorem crossPerturbBase_support_iff_single {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (i j : Fin 4) : crossPerturbBase η i j ≠ 0 ↔ crossPerturbSingle η i j ≠ 0 := by
  have h3 : (4 : ℝ)⁻¹ - η ≠ 0 := by linarith
  have h4 : (4 : ℝ)⁻¹ + η ≠ 0 := by linarith
  fin_cases i <;> fin_cases j <;>
    simp [crossPerturbBase, crossPerturbSingle, crossMatrix, h3, h4]

theorem norm_crossPerturbBase_sub_stoch {η : ℝ} (hη0 : 0 ≤ η) :
    ‖crossPerturbBase η - crossPerturbStoch η‖ ≤ 2 * η :=
  (matrix_norm_le_iff (by linarith)).mpr fun i j ↦ by
    have h1 : |η + η| ≤ 2 * η := by
      rw [show η + η = 2 * η by ring, abs_of_nonneg (by linarith)]
    have h2 : |(4 : ℝ)⁻¹ - η - ((4 : ℝ)⁻¹ + η)| ≤ 2 * η := by
      rw [show (4 : ℝ)⁻¹ - η - ((4 : ℝ)⁻¹ + η) = -(2 * η) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
    rw [Matrix.sub_apply]
    fin_cases i <;> fin_cases j <;>
      simp [crossPerturbBase, crossPerturbStoch, crossMatrix, h1, h2, hη0]

end ParametricCrossMatrix

/-! ### Cells, clusters, mouths, and topological indices of `crossMatrix` -/

section CrossCellComplexAndIndices

/-- Vertex cell `vertexCell (crossMatrix a00 a03) i`. -/
noncomputable abbrev crossCellV (a00 a03 : ℝ) (i : Fin 4) :
    MarkovCell (crossMatrix a00 a03) :=
  vertexCell (crossMatrix a00 a03) i

/-- Undirected edge cell `{0, 1}` in `MarkovCell (crossMatrix a00 a03)`. -/
noncomputable def crossEdge01 (a00 a03 : ℝ) : MarkovCell (crossMatrix a00 a03) :=
  edgeCell (crossMatrix a00 a03) (by decide : (0 : Fin 4) ≠ 1)
    (Or.inl (by norm_num [crossMatrix]))

theorem crossEdge01_def (a00 a03 : ℝ) :
    crossEdge01 a00 a03 = edgeCell (crossMatrix a00 a03) (by decide : (0 : Fin 4) ≠ 1)
      (Or.inl (by norm_num [crossMatrix])) := by rfl

/-- Undirected edge cell `{0, 2}` in `MarkovCell (crossMatrix a00 a03)`. -/
noncomputable def crossEdge02 (a00 a03 : ℝ) : MarkovCell (crossMatrix a00 a03) :=
  edgeCell (crossMatrix a00 a03) (by decide : (0 : Fin 4) ≠ 2)
    (Or.inl (by norm_num [crossMatrix]))

theorem crossEdge02_def (a00 a03 : ℝ) :
    crossEdge02 a00 a03 = edgeCell (crossMatrix a00 a03) (by decide : (0 : Fin 4) ≠ 2)
      (Or.inl (by norm_num [crossMatrix])) := by rfl

/-- Undirected edge cell `{1, 2}` in `MarkovCell (crossMatrix a00 a03)`. -/
noncomputable def crossEdge12 (a00 a03 : ℝ) : MarkovCell (crossMatrix a00 a03) :=
  edgeCell (crossMatrix a00 a03) (by decide : (1 : Fin 4) ≠ 2)
    (Or.inl (by norm_num [crossMatrix]))

theorem crossEdge12_def (a00 a03 : ℝ) :
    crossEdge12 a00 a03 = edgeCell (crossMatrix a00 a03) (by decide : (1 : Fin 4) ≠ 2)
      (Or.inl (by norm_num [crossMatrix])) := by rfl

/-- Undirected edge cell `{0, 3}` in `MarkovCell (crossMatrix a00 a03)` for `0 < a03`. -/
noncomputable def crossEdge03 (a00 a03 : ℝ) (ha : 0 < a03) :
    MarkovCell (crossMatrix a00 a03) :=
  edgeCell (crossMatrix a00 a03) (by decide : (0 : Fin 4) ≠ 3)
    (Or.inl (by simpa [crossMatrix] using ha))

theorem crossEdge03_def (a00 a03 : ℝ) (ha : 0 < a03) :
    crossEdge03 a00 a03 ha = edgeCell (crossMatrix a00 a03) (by decide : (0 : Fin 4) ≠ 3)
      (Or.inl (by simpa [crossMatrix] using ha)) := by rfl

@[simp] theorem crossEdge01_val (a00 a03 : ℝ) :
    (crossEdge01 a00 a03 : Finset (Fin 4)) = {0, 1} := by simp [crossEdge01]
@[simp] theorem crossEdge02_val (a00 a03 : ℝ) :
    (crossEdge02 a00 a03 : Finset (Fin 4)) = {0, 2} := by simp [crossEdge02]
@[simp] theorem crossEdge12_val (a00 a03 : ℝ) :
    (crossEdge12 a00 a03 : Finset (Fin 4)) = {1, 2} := by simp [crossEdge12]
@[simp] theorem crossEdge03_val (a00 a03 : ℝ) (ha : 0 < a03) :
    (crossEdge03 a00 a03 ha : Finset (Fin 4)) = {0, 3} := by simp [crossEdge03]

/-- Exhaustive 8-cell classification of `MarkovCell (crossMatrix a00 a03)` when `0 < a03`. -/
theorem crossCell_cases {a00 a03 : ℝ} (ha : 0 < a03)
    (c : MarkovCell (crossMatrix a00 a03)) :
    c = crossCellV a00 a03 0 ∨ c = crossCellV a00 a03 1 ∨ c = crossCellV a00 a03 2 ∨
      c = crossCellV a00 a03 3 ∨ c = crossEdge01 a00 a03 ∨ c = crossEdge02 a00 a03 ∨
      c = crossEdge12 a00 a03 ∨ c = crossEdge03 a00 a03 ha := by
  rcases markovCell_eq_vertex_or_edge c with ⟨i, rfl⟩ | ⟨i, j, hne, hpos, rfl⟩
  · fin_cases i <;> tauto
  · fin_cases i <;> fin_cases j <;> simp [crossMatrix] at hne hpos
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (edgeCell_symm _ _ _)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (edgeCell_symm _ _ _))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (edgeCell_symm _ _ _)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (edgeCell_symm _ _ _)))))))

/-- Five-cell cluster `{v₀, v₁, e₀₁, e₀₂, e₁₂}` appearing at `γ = 1 / 10` (and `γ = 1 / 4` when
`1 / 4 < a₀₃`). -/
noncomputable def crossSetA (a00 a03 : ℝ) : Set (MarkovCell (crossMatrix a00 a03)) :=
  {crossCellV a00 a03 0, crossCellV a00 a03 1, crossEdge01 a00 a03, crossEdge02 a00 a03,
    crossEdge12 a00 a03}

theorem crossSetA_def (a00 a03 : ℝ) :
    crossSetA a00 a03 = {crossCellV a00 a03 0, crossCellV a00 a03 1, crossEdge01 a00 a03,
      crossEdge02 a00 a03, crossEdge12 a00 a03} := by rfl

/-- Six-cell intermediate cluster `crossSetA ∪ {e₀₃}` at `a₀₃ < 1 / 4`. -/
noncomputable def crossSetB (a00 a03 : ℝ) (ha : 0 < a03) :
    Set (MarkovCell (crossMatrix a00 a03)) :=
  {crossCellV a00 a03 0, crossCellV a00 a03 1, crossEdge01 a00 a03, crossEdge02 a00 a03,
    crossEdge12 a00 a03, crossEdge03 a00 a03 ha}

theorem crossSetB_def (a00 a03 : ℝ) (ha : 0 < a03) :
    crossSetB a00 a03 ha = {crossCellV a00 a03 0, crossCellV a00 a03 1, crossEdge01 a00 a03,
      crossEdge02 a00 a03, crossEdge12 a00 a03, crossEdge03 a00 a03 ha} := by rfl

/-- Seven-cell cluster `crossSetA ∪ {v₃, e₀₃}` once both `(0, 3)` and `(3, 0)` have merged. -/
noncomputable def crossSetC (a00 a03 : ℝ) (ha : 0 < a03) :
    Set (MarkovCell (crossMatrix a00 a03)) :=
  {crossCellV a00 a03 0, crossCellV a00 a03 1, crossCellV a00 a03 3, crossEdge01 a00 a03,
    crossEdge02 a00 a03, crossEdge12 a00 a03, crossEdge03 a00 a03 ha}

theorem crossSetC_def (a00 a03 : ℝ) (ha : 0 < a03) :
    crossSetC a00 a03 ha = {crossCellV a00 a03 0, crossCellV a00 a03 1, crossCellV a00 a03 3,
      crossEdge01 a00 a03, crossEdge02 a00 a03, crossEdge12 a00 a03,
      crossEdge03 a00 a03 ha} := by rfl

/-- Two-cell exit cluster `{v₃, e₀₃}` occurring at `γ = 1 / 4` when `1 / 4 < a₀₃`. -/
noncomputable def crossSetE (a00 a03 : ℝ) (ha : 0 < a03) :
    Set (MarkovCell (crossMatrix a00 a03)) :=
  {crossCellV a00 a03 3, crossEdge03 a00 a03 ha}

theorem crossSetE_def (a00 a03 : ℝ) (ha : 0 < a03) :
    crossSetE a00 a03 ha = {crossCellV a00 a03 3, crossEdge03 a00 a03 ha} := by rfl

@[simp] theorem mem_crossSetA_iff {a00 a03 : ℝ} {x : MarkovCell (crossMatrix a00 a03)} :
    x ∈ crossSetA a00 a03 ↔ x = crossCellV a00 a03 0 ∨ x = crossCellV a00 a03 1 ∨
      x = crossEdge01 a00 a03 ∨ x = crossEdge02 a00 a03 ∨ x = crossEdge12 a00 a03 := by
  simp [crossSetA_def]

@[simp] theorem mem_crossSetB_iff {a00 a03 : ℝ} {ha : 0 < a03}
    {x : MarkovCell (crossMatrix a00 a03)} :
    x ∈ crossSetB a00 a03 ha ↔ x = crossCellV a00 a03 0 ∨ x = crossCellV a00 a03 1 ∨
      x = crossEdge01 a00 a03 ∨ x = crossEdge02 a00 a03 ∨ x = crossEdge12 a00 a03 ∨
      x = crossEdge03 a00 a03 ha := by
  simp [crossSetB_def]

@[simp] theorem mem_crossSetC_iff {a00 a03 : ℝ} {ha : 0 < a03}
    {x : MarkovCell (crossMatrix a00 a03)} :
    x ∈ crossSetC a00 a03 ha ↔ x = crossCellV a00 a03 0 ∨ x = crossCellV a00 a03 1 ∨
      x = crossCellV a00 a03 3 ∨ x = crossEdge01 a00 a03 ∨ x = crossEdge02 a00 a03 ∨
      x = crossEdge12 a00 a03 ∨ x = crossEdge03 a00 a03 ha := by
  simp [crossSetC_def]

@[simp] theorem mem_crossSetE_iff {a00 a03 : ℝ} {ha : 0 < a03}
    {x : MarkovCell (crossMatrix a00 a03)} :
    x ∈ crossSetE a00 a03 ha ↔ x = crossCellV a00 a03 3 ∨ x = crossEdge03 a00 a03 ha := by
  simp [crossSetE_def]

private lemma closure_crossSetA (a00 a03 : ℝ) (ha : 0 < a03) :
    closure (crossSetA a00 a03) =
      {crossCellV a00 a03 0, crossCellV a00 a03 1, crossCellV a00 a03 2,
        crossEdge01 a00 a03, crossEdge02 a00 a03, crossEdge12 a00 a03} := by
  have hle2 : crossCellV a00 a03 2 ≤ crossEdge02 a00 a03 := by
    simp [crossEdge02_def]
  ext x
  rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (subset_closure (by simp)) (by simp)
  · exact iff_of_true (subset_closure (by simp)) (by simp)
  · exact iff_of_true ((isLowerSet_closure_markovCell _ _) hle2 (subset_closure (by simp)))
      (by simp)
  · refine iff_of_false (fun hx ↦ ?_)
      (by simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
        crossEdge01_val, crossEdge02_val, crossEdge12_val]; decide)
    rw [closure_upperSet] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    simp only [mem_crossSetA_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [le_iff_subset, vertexCell_val, crossEdge01_val, crossEdge02_val,
        crossEdge12_val] at hxy; revert hxy; decide)
  · exact iff_of_true (subset_closure (by simp)) (by simp)
  · exact iff_of_true (subset_closure (by simp)) (by simp)
  · exact iff_of_true (subset_closure (by simp)) (by simp)
  · refine iff_of_false (fun hx ↦ ?_)
      (by simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
        crossEdge01_val, crossEdge02_val, crossEdge12_val, crossEdge03_val]; decide)
    rw [closure_upperSet] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    simp only [mem_crossSetA_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [le_iff_subset, vertexCell_val, crossEdge01_val, crossEdge02_val,
        crossEdge12_val, crossEdge03_val] at hxy; revert hxy; decide)

/-- Mouth of `crossSetA a00 a03` is the singleton vertex `{v₂}`. -/
theorem mouth_crossSetA (a00 a03 : ℝ) (ha : 0 < a03) :
    mouth (crossSetA a00 a03) = {crossCellV a00 a03 2} := by
  rw [mouth_def, closure_crossSetA a00 a03 ha]
  ext x
  rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_crossSetA_iff, Subtype.ext_iff,
      vertexCell_val, crossEdge01_val, crossEdge02_val, crossEdge12_val, crossEdge03_val]
     decide)

private lemma closure_crossSetB (a00 a03 : ℝ) (ha : 0 < a03) :
    closure (crossSetB a00 a03 ha) = univ := by
  have hle2 : crossCellV a00 a03 2 ≤ crossEdge02 a00 a03 := by simp [crossEdge02_def]
  have hle3 : crossCellV a00 a03 3 ≤ crossEdge03 a00 a03 ha := by simp [crossEdge03_def]
  ext x
  rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (subset_closure (by simp)) trivial
  · exact iff_of_true (subset_closure (by simp)) trivial
  · exact iff_of_true ((isLowerSet_closure_markovCell _ _) hle2 (subset_closure (by simp))) trivial
  · exact iff_of_true ((isLowerSet_closure_markovCell _ _) hle3 (subset_closure (by simp))) trivial
  · exact iff_of_true (subset_closure (by simp)) trivial
  · exact iff_of_true (subset_closure (by simp)) trivial
  · exact iff_of_true (subset_closure (by simp)) trivial
  · exact iff_of_true (subset_closure (by simp)) trivial

private lemma mouth_crossSetB (a00 a03 : ℝ) (ha : 0 < a03) :
    mouth (crossSetB a00 a03 ha) = {crossCellV a00 a03 2, crossCellV a00 a03 3} := by
  rw [mouth_def, closure_crossSetB a00 a03 ha]
  ext x
  rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff, mem_crossSetB_iff,
      Subtype.ext_iff, vertexCell_val, crossEdge01_val, crossEdge02_val, crossEdge12_val,
      crossEdge03_val, true_and]
     decide)

private lemma closure_crossSetC (a00 a03 : ℝ) (ha : 0 < a03) :
    closure (crossSetC a00 a03 ha) = univ := by
  have hle2 : crossCellV a00 a03 2 ≤ crossEdge02 a00 a03 := by simp [crossEdge02_def]
  ext x
  rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (subset_closure (by simp)) trivial
  · exact iff_of_true (subset_closure (by simp)) trivial
  · exact iff_of_true ((isLowerSet_closure_markovCell _ _) hle2 (subset_closure (by simp))) trivial
  · exact iff_of_true (subset_closure (by simp)) trivial
  · exact iff_of_true (subset_closure (by simp)) trivial
  · exact iff_of_true (subset_closure (by simp)) trivial
  · exact iff_of_true (subset_closure (by simp)) trivial
  · exact iff_of_true (subset_closure (by simp)) trivial

private lemma mouth_crossSetC (a00 a03 : ℝ) (ha : 0 < a03) :
    mouth (crossSetC a00 a03 ha) = {crossCellV a00 a03 2} := by
  rw [mouth_def, closure_crossSetC a00 a03 ha]
  ext x
  rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mem_sdiff, mem_univ, mem_singleton_iff, mem_crossSetC_iff, Subtype.ext_iff,
      vertexCell_val, crossEdge01_val, crossEdge02_val, crossEdge12_val, crossEdge03_val,
      true_and]
     decide)

private lemma closure_crossSetE (a00 a03 : ℝ) (ha : 0 < a03) :
    closure (crossSetE a00 a03 ha) =
      {crossCellV a00 a03 0, crossCellV a00 a03 3, crossEdge03 a00 a03 ha} := by
  have hle0 : crossCellV a00 a03 0 ≤ crossEdge03 a00 a03 ha := by simp [crossEdge03_def]
  ext x
  rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true ((isLowerSet_closure_markovCell _ _) hle0 (subset_closure (by simp)))
      (by simp)
  · refine iff_of_false (fun hx ↦ ?_)
      (by simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
        crossEdge03_val]; decide)
    rw [closure_upperSet] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    simp only [mem_crossSetE_iff] at hy
    rcases hy with rfl | rfl <;>
      (simp only [le_iff_subset, vertexCell_val, crossEdge03_val] at hxy; revert hxy; decide)
  · refine iff_of_false (fun hx ↦ ?_)
      (by simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
        crossEdge03_val]; decide)
    rw [closure_upperSet] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    simp only [mem_crossSetE_iff] at hy
    rcases hy with rfl | rfl <;>
      (simp only [le_iff_subset, vertexCell_val, crossEdge03_val] at hxy; revert hxy; decide)
  · exact iff_of_true (subset_closure (by simp)) (by simp)
  · refine iff_of_false (fun hx ↦ ?_)
      (by simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
        crossEdge01_val, crossEdge03_val]; decide)
    rw [closure_upperSet] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    simp only [mem_crossSetE_iff] at hy
    rcases hy with rfl | rfl <;>
      (simp only [le_iff_subset, vertexCell_val, crossEdge01_val, crossEdge03_val] at hxy
       revert hxy; decide)
  · refine iff_of_false (fun hx ↦ ?_)
      (by simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
        crossEdge02_val, crossEdge03_val]; decide)
    rw [closure_upperSet] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    simp only [mem_crossSetE_iff] at hy
    rcases hy with rfl | rfl <;>
      (simp only [le_iff_subset, vertexCell_val, crossEdge02_val, crossEdge03_val] at hxy
       revert hxy; decide)
  · refine iff_of_false (fun hx ↦ ?_)
      (by simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
        crossEdge12_val, crossEdge03_val]; decide)
    rw [closure_upperSet] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    simp only [mem_crossSetE_iff] at hy
    rcases hy with rfl | rfl <;>
      (simp only [le_iff_subset, vertexCell_val, crossEdge12_val, crossEdge03_val] at hxy
       revert hxy; decide)
  · exact iff_of_true (subset_closure (by simp)) (by simp)

private lemma mouth_crossSetE (a00 a03 : ℝ) (ha : 0 < a03) :
    mouth (crossSetE a00 a03 ha) = {crossCellV a00 a03 0} := by
  rw [mouth_def, closure_crossSetE a00 a03 ha]
  ext x
  rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_crossSetE_iff, Subtype.ext_iff,
      vertexCell_val, crossEdge01_val, crossEdge02_val, crossEdge12_val, crossEdge03_val]
     decide)

private lemma faceCount_zero_cross_of_closure_univ {a00 a03 : ℝ} (ha : 0 < a03)
    {M : Set (MarkovCell (crossMatrix a00 a03))} (hcl : closure M = univ) :
    (closurePreComplex (crossMatrix a00 a03) M).faceCount 0 = 4 := by
  rw [faceCount_zero_closurePreComplex_eq_cellVertexCount, hcl, cellVertexCount_def,
    show {x ∈ (univ : Set (MarkovCell (crossMatrix a00 a03))) | (x : Finset (Fin 4)).card = 1} =
      {crossCellV a00 a03 0, crossCellV a00 a03 1, crossCellV a00 a03 2,
        crossCellV a00 a03 3} by
      ext x; rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [mem_ofPred_eq, mem_univ, true_and, vertexCell_val, crossEdge01_val,
          crossEdge02_val, crossEdge12_val, crossEdge03_val, mem_insert_iff, mem_singleton_iff,
          Subtype.ext_iff]
         decide),
    ncard_insert_of_notMem (by
      simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val]
      decide),
    ncard_insert_of_notMem (by
      simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val]
      decide),
    ncard_pair (by
      simp only [ne_eq, Subtype.ext_iff, vertexCell_val]
      decide)]

private lemma cellEdgeCount_cross_of_mem {a00 a03 : ℝ} (ha : 0 < a03)
    {M : Set (MarkovCell (crossMatrix a00 a03))}
    (h1 : crossEdge01 a00 a03 ∈ M) (h2 : crossEdge02 a00 a03 ∈ M)
    (h3 : crossEdge12 a00 a03 ∈ M) (h4 : crossEdge03 a00 a03 ha ∈ M) :
    cellEdgeCount (crossMatrix a00 a03) M = 4 := by
  rw [cellEdgeCount_def,
    show {x ∈ M | (x : Finset (Fin 4)).card = 2} =
      {crossEdge01 a00 a03, crossEdge02 a00 a03, crossEdge12 a00 a03,
        crossEdge03 a00 a03 ha} by
      ext x; rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact iff_of_false (fun h ↦ absurd h.2 (by simp)) (by
          simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
            crossEdge01_val, crossEdge02_val, crossEdge12_val, crossEdge03_val]
          decide)
      · exact iff_of_false (fun h ↦ absurd h.2 (by simp)) (by
          simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
            crossEdge01_val, crossEdge02_val, crossEdge12_val, crossEdge03_val]
          decide)
      · exact iff_of_false (fun h ↦ absurd h.2 (by simp)) (by
          simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
            crossEdge01_val, crossEdge02_val, crossEdge12_val, crossEdge03_val]
          decide)
      · exact iff_of_false (fun h ↦ absurd h.2 (by simp)) (by
          simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
            crossEdge01_val, crossEdge02_val, crossEdge12_val, crossEdge03_val]
          decide)
      all_goals
        simp only [mem_ofPred_eq, h1, h2, h3, h4, true_and, crossEdge01_val,
          crossEdge02_val, crossEdge12_val, crossEdge03_val, mem_insert_iff, mem_singleton_iff,
          Subtype.ext_iff]
        decide,
    ncard_insert_of_notMem (by
      simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, crossEdge01_val,
        crossEdge02_val, crossEdge12_val, crossEdge03_val]
      decide),
    ncard_insert_of_notMem (by
      simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, crossEdge02_val,
        crossEdge12_val, crossEdge03_val]
      decide),
    ncard_pair (by
      simp only [ne_eq, Subtype.ext_iff, crossEdge12_val, crossEdge03_val]
      decide)]

/-- Topological index of `crossSetA a00 a03` is `(1, 1)`. -/
theorem morseTopologicalIndex_crossSetA (a00 a03 : ℝ) (ha : 0 < a03) :
    morseTopologicalIndex (crossMatrix a00 a03) (crossSetA a00 a03) = (1, 1) := by
  have hf0 : (closurePreComplex (crossMatrix a00 a03) (crossSetA a00 a03)).faceCount 0 = 3 := by
    rw [faceCount_zero_closurePreComplex_eq_cellVertexCount, closure_crossSetA a00 a03 ha,
      cellVertexCount_def,
      show {x ∈ ({crossCellV a00 a03 0, crossCellV a00 a03 1, crossCellV a00 a03 2,
          crossEdge01 a00 a03, crossEdge02 a00 a03, crossEdge12 a00 a03} : Set _) |
          (x : Finset (Fin 4)).card = 1} =
        {crossCellV a00 a03 0, crossCellV a00 a03 1, crossCellV a00 a03 2} by
      ext x; rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
          vertexCell_val, crossEdge01_val, crossEdge02_val, crossEdge12_val, crossEdge03_val]
         decide),
      ncard_insert_of_notMem (by simp [Subtype.ext_iff]),
      ncard_pair (by simp [Subtype.ext_iff])]
  have hv2 : cellVertexCount (crossMatrix a00 a03) (crossSetA a00 a03) = 2 := by
    rw [cellVertexCount_def,
      show {x ∈ crossSetA a00 a03 | (x : Finset (Fin 4)).card = 1} =
        {crossCellV a00 a03 0, crossCellV a00 a03 1} by
      ext x; rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [mem_ofPred_eq, mem_crossSetA_iff, mem_insert_iff, mem_singleton_iff,
          Subtype.ext_iff, vertexCell_val, crossEdge01_val, crossEdge02_val, crossEdge12_val,
          crossEdge03_val]
         decide),
      ncard_pair (by simp [Subtype.ext_iff])]
  have he3 : cellEdgeCount (crossMatrix a00 a03) (crossSetA a00 a03) = 3 := by
    rw [cellEdgeCount_def,
      show {x ∈ crossSetA a00 a03 | (x : Finset (Fin 4)).card = 2} =
        {crossEdge01 a00 a03, crossEdge02 a00 a03, crossEdge12 a00 a03} by
      ext x; rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [mem_ofPred_eq, mem_crossSetA_iff, mem_insert_iff, mem_singleton_iff,
          Subtype.ext_iff, vertexCell_val, crossEdge01_val, crossEdge02_val, crossEdge12_val,
          crossEdge03_val]
         decide),
      ncard_insert_of_notMem (by simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
        crossEdge01_val, crossEdge02_val, crossEdge12_val]; decide),
      ncard_pair (by simp only [ne_eq, Subtype.ext_iff, crossEdge02_val, crossEdge12_val]; decide)]
  have hb1 := bettiOne_closure_of_connected (M := crossSetA a00 a03) (i₀ := 0)
    (subset_closure (by simp)) fun i hi ↦ by
      fin_cases i
      · exact .refl
      · exact .single ⟨by decide, Or.inl (by norm_num [crossMatrix]),
          by rw [← edgeCell_symm]; simp [crossEdge01_def]⟩
      · exact .single ⟨by decide, Or.inl (by norm_num [crossMatrix]),
          by rw [← edgeCell_symm]; simp [crossEdge02_def]⟩
      · exfalso
        rw [closure_crossSetA a00 a03 ha] at hi
        simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
          crossEdge01_val, crossEdge02_val, crossEdge12_val] at hi
        revert hi; decide
  have hrel := relBettiOne_of_edge_anchored (M := crossSetA a00 a03) fun i hi ↦ by
    fin_cases i
    · exact ⟨2, by simp [mouth_crossSetA a00 a03 ha],
        .single ⟨by decide, Or.inl (by norm_num [crossMatrix]), by simp [crossEdge02_def]⟩⟩
    · exact ⟨2, by simp [mouth_crossSetA a00 a03 ha],
        .single ⟨by decide, Or.inl (by norm_num [crossMatrix]), by simp [crossEdge12_def]⟩⟩
    · exfalso
      simp only [mem_crossSetA_iff, Subtype.ext_iff, vertexCell_val, crossEdge01_val,
        crossEdge02_val, crossEdge12_val] at hi
      revert hi; decide
    · exfalso
      simp only [mem_crossSetA_iff, Subtype.ext_iff, vertexCell_val, crossEdge01_val,
        crossEdge02_val, crossEdge12_val] at hi
      revert hi; decide
  rw [hf0, he3] at hb1; rw [hv2, he3] at hrel
  exact Prod.ext (by omega) (by omega)

/-- Topological index of `crossSetB a00 a03 ha` is `(1, 2)`. -/
theorem morseTopologicalIndex_crossSetB (a00 a03 : ℝ) (ha : 0 < a03) :
    morseTopologicalIndex (crossMatrix a00 a03) (crossSetB a00 a03 ha) = (1, 2) := by
  have hf0 := faceCount_zero_cross_of_closure_univ ha (closure_crossSetB a00 a03 ha)
  have hv2 : cellVertexCount (crossMatrix a00 a03) (crossSetB a00 a03 ha) = 2 := by
    rw [cellVertexCount_def,
      show {x ∈ crossSetB a00 a03 ha | (x : Finset (Fin 4)).card = 1} =
        {crossCellV a00 a03 0, crossCellV a00 a03 1} by
      ext x; rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [mem_ofPred_eq, mem_crossSetB_iff, mem_insert_iff, mem_singleton_iff,
          Subtype.ext_iff, vertexCell_val, crossEdge01_val, crossEdge02_val, crossEdge12_val,
          crossEdge03_val]
         decide),
      ncard_pair (by simp [Subtype.ext_iff])]
  have he4 := cellEdgeCount_cross_of_mem ha (M := crossSetB a00 a03 ha)
    (by simp) (by simp) (by simp) (by simp)
  have hb1 := bettiOne_closure_of_connected (M := crossSetB a00 a03 ha) (i₀ := 0)
    (closure_crossSetB a00 a03 ha ▸ mem_univ _) fun i _ ↦ by
      fin_cases i
      · exact .refl
      · exact .single ⟨by decide, Or.inl (by norm_num [crossMatrix]),
          by rw [← edgeCell_symm]; simp [crossEdge01_def]⟩
      · exact .single ⟨by decide, Or.inl (by norm_num [crossMatrix]),
          by rw [← edgeCell_symm]; simp [crossEdge02_def]⟩
      · exact .single ⟨by decide, Or.inr (by simpa [crossMatrix] using ha),
          by rw [← edgeCell_symm]; simp [crossEdge03_def]⟩
  have hrel := relBettiOne_of_edge_anchored (M := crossSetB a00 a03 ha) fun i hi ↦ by
    fin_cases i
    · exact ⟨2, by simp [mouth_crossSetB a00 a03 ha],
        .single ⟨by decide, Or.inl (by norm_num [crossMatrix]), by simp [crossEdge02_def]⟩⟩
    · exact ⟨2, by simp [mouth_crossSetB a00 a03 ha],
        .single ⟨by decide, Or.inl (by norm_num [crossMatrix]), by simp [crossEdge12_def]⟩⟩
    · exfalso
      simp only [mem_crossSetB_iff, Subtype.ext_iff, vertexCell_val, crossEdge01_val,
        crossEdge02_val, crossEdge12_val, crossEdge03_val] at hi
      revert hi; decide
    · exfalso
      simp only [mem_crossSetB_iff, Subtype.ext_iff, vertexCell_val, crossEdge01_val,
        crossEdge02_val, crossEdge12_val, crossEdge03_val] at hi
      revert hi; decide
  rw [hf0, he4] at hb1; rw [hv2, he4] at hrel
  exact Prod.ext (by omega) (by omega)

/-- Topological index of `crossSetC a00 a03 ha` is `(1, 1)`. -/
theorem morseTopologicalIndex_crossSetC (a00 a03 : ℝ) (ha : 0 < a03) :
    morseTopologicalIndex (crossMatrix a00 a03) (crossSetC a00 a03 ha) = (1, 1) := by
  have hf0 := faceCount_zero_cross_of_closure_univ ha (closure_crossSetC a00 a03 ha)
  have hv3 : cellVertexCount (crossMatrix a00 a03) (crossSetC a00 a03 ha) = 3 := by
    rw [cellVertexCount_def,
      show {x ∈ crossSetC a00 a03 ha | (x : Finset (Fin 4)).card = 1} =
        {crossCellV a00 a03 0, crossCellV a00 a03 1, crossCellV a00 a03 3} by
      ext x; rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [mem_ofPred_eq, mem_crossSetC_iff, mem_insert_iff, mem_singleton_iff,
          Subtype.ext_iff, vertexCell_val, crossEdge01_val, crossEdge02_val, crossEdge12_val,
          crossEdge03_val]
         decide),
      ncard_insert_of_notMem (by simp [Subtype.ext_iff]),
      ncard_pair (by simp [Subtype.ext_iff])]
  have he4 := cellEdgeCount_cross_of_mem ha (M := crossSetC a00 a03 ha)
    (by simp) (by simp) (by simp) (by simp)
  have hb1 := bettiOne_closure_of_connected (M := crossSetC a00 a03 ha) (i₀ := 0)
    (closure_crossSetC a00 a03 ha ▸ mem_univ _) fun i _ ↦ by
      fin_cases i
      · exact .refl
      · exact .single ⟨by decide, Or.inl (by norm_num [crossMatrix]),
          by rw [← edgeCell_symm]; simp [crossEdge01_def]⟩
      · exact .single ⟨by decide, Or.inl (by norm_num [crossMatrix]),
          by rw [← edgeCell_symm]; simp [crossEdge02_def]⟩
      · exact .single ⟨by decide, Or.inr (by simpa [crossMatrix] using ha),
          by rw [← edgeCell_symm]; simp [crossEdge03_def]⟩
  have hrel := relBettiOne_of_edge_anchored (M := crossSetC a00 a03 ha) fun i hi ↦ by
    fin_cases i
    · exact ⟨2, by simp [mouth_crossSetC a00 a03 ha],
        .single ⟨by decide, Or.inl (by norm_num [crossMatrix]), by simp [crossEdge02_def]⟩⟩
    · exact ⟨2, by simp [mouth_crossSetC a00 a03 ha],
        .single ⟨by decide, Or.inl (by norm_num [crossMatrix]), by simp [crossEdge12_def]⟩⟩
    · exfalso
      simp only [mem_crossSetC_iff, Subtype.ext_iff, vertexCell_val, crossEdge01_val,
        crossEdge02_val, crossEdge12_val, crossEdge03_val] at hi
      revert hi; decide
    · exact ⟨2, by simp [mouth_crossSetC a00 a03 ha],
        ReflTransGen.trans (b := (0 : Fin 4))
          (.single ⟨by decide, Or.inr (by simpa [crossMatrix] using ha),
            by rw [← edgeCell_symm]; simp [crossEdge03_def]⟩)
          (.single ⟨by decide, Or.inl (by norm_num [crossMatrix]), by simp [crossEdge02_def]⟩)⟩
  rw [hf0, he4] at hb1; rw [hv3, he4] at hrel
  exact Prod.ext (by omega) (by omega)

/-- Topological index of `crossSetE a00 a03 ha` is `(0, 0)`. -/
theorem morseTopologicalIndex_crossSetE (a00 a03 : ℝ) (ha : 0 < a03) :
    morseTopologicalIndex (crossMatrix a00 a03) (crossSetE a00 a03 ha) = (0, 0) := by
  have hf0 : (closurePreComplex (crossMatrix a00 a03) (crossSetE a00 a03 ha)).faceCount 0 = 2 := by
    rw [faceCount_zero_closurePreComplex_eq_cellVertexCount, closure_crossSetE a00 a03 ha,
      cellVertexCount_def,
      show {x ∈ ({crossCellV a00 a03 0, crossCellV a00 a03 3, crossEdge03 a00 a03 ha} : Set _) |
          (x : Finset (Fin 4)).card = 1} =
        {crossCellV a00 a03 0, crossCellV a00 a03 3} by
      ext x; rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
          vertexCell_val, crossEdge01_val, crossEdge02_val, crossEdge12_val, crossEdge03_val]
         decide),
      ncard_pair (by simp [Subtype.ext_iff])]
  have hv1 : cellVertexCount (crossMatrix a00 a03) (crossSetE a00 a03 ha) = 1 := by
    rw [cellVertexCount_def,
      show {x ∈ crossSetE a00 a03 ha | (x : Finset (Fin 4)).card = 1} =
        {crossCellV a00 a03 3} by
      ext x; rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [mem_ofPred_eq, mem_crossSetE_iff, mem_singleton_iff, Subtype.ext_iff,
          vertexCell_val, crossEdge01_val, crossEdge02_val, crossEdge12_val, crossEdge03_val]
         decide),
      ncard_singleton]
  have he1 : cellEdgeCount (crossMatrix a00 a03) (crossSetE a00 a03 ha) = 1 := by
    rw [cellEdgeCount_def,
      show {x ∈ crossSetE a00 a03 ha | (x : Finset (Fin 4)).card = 2} =
        {crossEdge03 a00 a03 ha} by
      ext x; rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [mem_ofPred_eq, mem_crossSetE_iff, mem_singleton_iff, Subtype.ext_iff,
          vertexCell_val, crossEdge01_val, crossEdge02_val, crossEdge12_val, crossEdge03_val]
         decide),
      ncard_singleton]
  have hb1 := bettiOne_closure_of_connected (M := crossSetE a00 a03 ha) (i₀ := 3)
    (subset_closure (by simp)) fun i hi ↦ by
      fin_cases i
      · exact .single ⟨by decide, Or.inl (by simpa [crossMatrix] using ha),
          by simp [crossEdge03_def]⟩
      · exfalso; rw [closure_crossSetE a00 a03 ha] at hi
        simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
          crossEdge03_val] at hi
        revert hi; decide
      · exfalso; rw [closure_crossSetE a00 a03 ha] at hi
        simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
          crossEdge03_val] at hi
        revert hi; decide
      · exact .refl
  have hrel := relBettiOne_of_edge_anchored (M := crossSetE a00 a03 ha) fun i hi ↦ by
    fin_cases i
    · exfalso
      simp only [mem_crossSetE_iff, Subtype.ext_iff, vertexCell_val, crossEdge03_val] at hi
      revert hi; decide
    · exfalso
      simp only [mem_crossSetE_iff, Subtype.ext_iff, vertexCell_val, crossEdge03_val] at hi
      revert hi; decide
    · exfalso
      simp only [mem_crossSetE_iff, Subtype.ext_iff, vertexCell_val, crossEdge03_val] at hi
      revert hi; decide
    · exact ⟨0, by simp [mouth_crossSetE a00 a03 ha],
        .single ⟨by decide, Or.inr (by simpa [crossMatrix] using ha),
          by rw [← edgeCell_symm]; simp [crossEdge03_def]⟩⟩
  rw [hf0, he1] at hb1; rw [hv1, he1] at hrel
  exact Prod.ext (by omega) (by omega)

/-- Topological index of `Set.univ` for `crossMatrix a00 a03` (`0 < a03`) is `(1, 1)`. -/
theorem morseTopologicalIndex_crossUniv (a00 a03 : ℝ) (ha : 0 < a03) :
    morseTopologicalIndex (crossMatrix a00 a03) univ = (1, 1) := by
  have hf0 := faceCount_zero_cross_of_closure_univ (a00 := a00) ha
    (closure_univ (X := MarkovCell (crossMatrix a00 a03)))
  have he4 := cellEdgeCount_cross_of_mem (a00 := a00) ha (M := univ) (mem_univ _)
    (mem_univ _) (mem_univ _) (mem_univ _)
  have hb1 := bettiOne_closure_of_connected (M := (univ : Set (MarkovCell (crossMatrix a00 a03))))
    (i₀ := 0) ((closure_univ (X := MarkovCell (crossMatrix a00 a03))).symm ▸ mem_univ _)
    fun i _ ↦ by
      fin_cases i
      · exact .refl
      · exact .single ⟨by decide, Or.inl (by norm_num [crossMatrix]), mem_univ _⟩
      · exact .single ⟨by decide, Or.inl (by norm_num [crossMatrix]), mem_univ _⟩
      · exact .single ⟨by decide, Or.inr (by simpa [crossMatrix] using ha), mem_univ _⟩
  rw [hf0, he4] at hb1
  have h1 : (morseTopologicalIndex (crossMatrix a00 a03) univ).1 = 1 := by omega
  exact Prod.ext h1 ((morseTopologicalIndex_of_isClosed isClosed_univ).trans h1)

end CrossCellComplexAndIndices

end Papers.arxiv_2503_22308
