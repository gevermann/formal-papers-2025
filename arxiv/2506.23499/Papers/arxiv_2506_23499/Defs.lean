module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boris Y. Rubinstein, "Unbounded knapsack problem and double partitions", arXiv:2506.23499 (v1),
https://arxiv.org/abs/2506.23499v1. Original paper copyright (c) 2025 Boris Y. Rubinstein,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Enumerative.VectorPartition.CayleyReduction
public import PaperLib.Combinatorics.Enumerative.VectorPartition.ScalarPartition
public import PaperLib.Combinatorics.Enumerative.VectorPartition.SylvesterWave
public import PaperLib.Combinatorics.Enumerative.VectorPartition.VectorPartition

import Mathlib.Algebra.BigOperators.Fin

/-!
# Definitions for Unbounded Knapsack Problem and Double Partitions

Core definitions and `@[simp]` lemmas for Boris Y. Rubinstein, *"Unbounded knapsack problem and
double partitions"* (`arXiv:2506.23499v1`, `KnapsackV1.tex` lines 48–610 before `\end{document}`).
-/

public section

namespace Papers.arxiv_2506_23499

open PaperLib.Combinatorics Finset

section UKPDefs

/-- Slack-prepended UKP weights `(w₀, w₁, ..., w_m) = (1, w₁, ..., w_m)` (`\eqref{UKP2}`). -/
@[expose] def ukpWeights {m : ℕ} (w : Fin m → ℕ) : Fin (m + 1) → ℕ :=
  Fin.cons 1 w

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpWeights`. -/
theorem ukpWeights_def {m : ℕ} (w : Fin m → ℕ) :
    ukpWeights w = Fin.cons 1 w := rfl

/-- The slack variable `x₀` has weight `w₀ = 1`. -/
@[simp, grind =] theorem ukpWeights_zero {m : ℕ} (w : Fin m → ℕ) :
    ukpWeights w 0 = 1 := by
  simp [ukpWeights_def]

/-- For `i : Fin m`, the `(i.succ)`-th UKP weight is `w i`. -/
@[simp, grind =] theorem ukpWeights_succ {m : ℕ} (w : Fin m → ℕ) (i : Fin m) :
    ukpWeights w i.succ = w i := by
  simp [ukpWeights_def]

/-- Slack-prepended UKP values `(v₀, v₁, ..., v_m) = (0, v₁, ..., v_m)` (`\eqref{UKP2}`). -/
@[expose] def ukpValues {m : ℕ} (v : Fin m → ℕ) : Fin (m + 1) → ℕ :=
  Fin.cons 0 v

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpValues`. -/
theorem ukpValues_def {m : ℕ} (v : Fin m → ℕ) :
    ukpValues v = Fin.cons 0 v := rfl

/-- The slack variable `x₀` has value `v₀ = 0`. -/
@[simp, grind =] theorem ukpValues_zero {m : ℕ} (v : Fin m → ℕ) :
    ukpValues v 0 = 0 := by
  simp [ukpValues_def]

/-- For `i : Fin m`, the `(i.succ)`-th UKP value is `v i`. -/
@[simp, grind =] theorem ukpValues_succ {m : ℕ} (v : Fin m → ℕ) (i : Fin m) :
    ukpValues v i.succ = v i := by
  simp [ukpValues_def]

/-- The `2 × (m + 1)` generator matrix `D = [c₀, c₁, ..., c_m]` with `c_i = (w_i, v_i)^T` in `ℕ`. -/
@[expose] def ukpMatrix {m : ℕ} (w v : Fin m → ℕ) : Fin (m + 1) → Fin 2 → ℕ :=
  fun i ↦ ![ukpWeights w i, ukpValues v i]

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpMatrix`. -/
theorem ukpMatrix_def {m : ℕ} (w v : Fin m → ℕ) :
    ukpMatrix w v = fun i ↦ ![ukpWeights w i, ukpValues v i] := rfl

/-- First row entry of `ukpMatrix w v` is `ukpWeights w i`. -/
@[simp, grind =] theorem ukpMatrix_apply_zero {m : ℕ} (w v : Fin m → ℕ) (i : Fin (m + 1)) :
    ukpMatrix w v i 0 = ukpWeights w i := rfl

/-- Second row entry of `ukpMatrix w v` is `ukpValues v i`. -/
@[simp, grind =] theorem ukpMatrix_apply_one {m : ℕ} (w v : Fin m → ℕ) (i : Fin (m + 1)) :
    ukpMatrix w v i 1 = ukpValues v i := rfl

/-- Value-to-weight ratio `γ_i = v_i / w_i ∈ ℚ` (`\eqref{nocollinear}`). -/
@[expose] def ukpRatio {m : ℕ} (w v : Fin m → ℕ) (i : Fin (m + 1)) : ℚ :=
  (ukpValues v i : ℚ) / (ukpWeights w i : ℚ)

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpRatio`. -/
theorem ukpRatio_def {m : ℕ} (w v : Fin m → ℕ) (i : Fin (m + 1)) :
    ukpRatio w v i = (ukpValues v i : ℚ) / (ukpWeights w i : ℚ) := rfl

/-- At the slack index `0`, the value-to-weight ratio is `γ₀ = 0`. -/
@[simp, grind =] theorem ukpRatio_zero {m : ℕ} (w v : Fin m → ℕ) :
    ukpRatio w v 0 = 0 := by
  simp [ukpRatio_def]

/-- For `i : Fin m`, `ukpRatio w v i.succ = (v i : ℚ) / (w i : ℚ)`. -/
@[simp, grind =] theorem ukpRatio_succ {m : ℕ} (w v : Fin m → ℕ) (i : Fin m) :
    ukpRatio w v i.succ = (v i : ℚ) / (w i : ℚ) := by
  simp [ukpRatio_def]

/-- Optimal value `M(W) = max V` of the unbounded knapsack problem (`\eqref{UKPorig}`). -/
noncomputable def ukpOptValue {m : ℕ} (w v : Fin m → ℕ) (W : ℕ) : ℕ :=
  sSup {V : ℕ | ∃ x : Fin m → ℕ, (∑ i : Fin m, w i * x i ≤ W) ∧ ∑ i : Fin m, v i * x i = V}

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpOptValue`. -/
theorem ukpOptValue_def {m : ℕ} (w v : Fin m → ℕ) (W : ℕ) :
    ukpOptValue w v W =
      sSup {V : ℕ | ∃ x : Fin m → ℕ, (∑ i : Fin m, w i * x i ≤ W) ∧
        ∑ i : Fin m, v i * x i = V} := by rfl

end UKPDefs
section CayleyAndIntervalDefs

/-- The `i`-th generator column vector `c_i = (w_i, v_i)^T ∈ ℤ²` (`\eqref{UKP2vect}`). -/
@[expose] def ukpCol {m : ℕ} (w v : Fin m → ℕ) (i : Fin (m + 1)) : Fin 2 → ℤ :=
  ![(ukpWeights w i : ℤ), (ukpValues v i : ℤ)]

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpCol`. -/
theorem ukpCol_def {m : ℕ} (w v : Fin m → ℕ) (i : Fin (m + 1)) :
    ukpCol w v i = ![(ukpWeights w i : ℤ), (ukpValues v i : ℤ)] := rfl

/-- First coordinate of `ukpCol w v i` is `(ukpWeights w i : ℤ)`. -/
@[simp, grind =] theorem ukpCol_zero {m : ℕ} (w v : Fin m → ℕ) (i : Fin (m + 1)) :
    ukpCol w v i 0 = (ukpWeights w i : ℤ) := rfl

/-- Second coordinate of `ukpCol w v i` is `(ukpValues v i : ℤ)`. -/
@[simp, grind =] theorem ukpCol_one {m : ℕ} (w v : Fin m → ℕ) (i : Fin (m + 1)) :
    ukpCol w v i 1 = (ukpValues v i : ℤ) := rfl

/-- The normal vector `n_j = (v_j, -w_j)^T ∈ ℤ²` orthogonal to column `c_j` (`\eqref{n_j}`). -/
@[expose] def ukpNormal {m : ℕ} (w v : Fin m → ℕ) (j : Fin (m + 1)) : Fin 2 → ℤ :=
  ![(ukpValues v j : ℤ), -(ukpWeights w j : ℤ)]

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpNormal`. -/
theorem ukpNormal_def {m : ℕ} (w v : Fin m → ℕ) (j : Fin (m + 1)) :
    ukpNormal w v j = ![(ukpValues v j : ℤ), -(ukpWeights w j : ℤ)] := rfl

/-- First coordinate of `ukpNormal w v j` is `(ukpValues v j : ℤ)`. -/
@[simp, grind =] theorem ukpNormal_zero {m : ℕ} (w v : Fin m → ℕ) (j : Fin (m + 1)) :
    ukpNormal w v j 0 = (ukpValues v j : ℤ) := rfl

/-- Second coordinate of `ukpNormal w v j` is `-(ukpWeights w j : ℤ)`. -/
@[simp, grind =] theorem ukpNormal_one {m : ℕ} (w v : Fin m → ℕ) (j : Fin (m + 1)) :
    ukpNormal w v j 1 = -(ukpWeights w j : ℤ) := rfl

/-- Eliminated target `l_j = W v_j - V w_j` for the UKP double partition (`\eqref{elim_xj}`). -/
@[expose] def ukpTarget {m : ℕ} (w v : Fin m → ℕ) (W V : ℤ) (j : Fin (m + 1)) : ℤ :=
  cayleyTarget (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V j

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpTarget`. -/
theorem ukpTarget_def {m : ℕ} (w v : Fin m → ℕ) (W V : ℤ) (j : Fin (m + 1)) :
    ukpTarget w v W V j = W * (ukpValues v j : ℤ) - V * (ukpWeights w j : ℤ) :=
  cayleyTarget_def (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V j

/-- Eliminated scalar partition generator weights `d_{j,i} = w_i v_j - v_i w_j` (`i ≠ j`)
(`\eqref{elim_xj}`). -/
@[expose] def ukpElimWeights {m : ℕ} (w v : Fin m → ℕ) (j : Fin (m + 1))
    (i : {i : Fin (m + 1) // i ≠ j}) : ℤ :=
  cayleyElimWeights (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) j i

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpElimWeights`. -/
theorem ukpElimWeights_def {m : ℕ} (w v : Fin m → ℕ) (j : Fin (m + 1))
    (i : {i : Fin (m + 1) // i ≠ j}) :
    ukpElimWeights w v j i =
      (ukpWeights w i.1 : ℤ) * (ukpValues v j : ℤ) -
        (ukpValues v i.1 : ℤ) * (ukpWeights w j : ℤ) :=
  cayleyElimWeights_def (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) j i

/-- The `j`-th Cayley variable-elimination summand `W_j(s) = W(l_j, d_j)` for the UKP double
partition (`\eqref{CayleyRes}`). -/
noncomputable def ukpCayleyTerm {m : ℕ} (w v : Fin m → ℕ) (W V : ℤ) (j : Fin (m + 1)) : ℤ :=
  cayleyTerm (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V j

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpCayleyTerm`. -/
theorem ukpCayleyTerm_def {m : ℕ} (w v : Fin m → ℕ) (W V : ℤ) (j : Fin (m + 1)) :
    ukpCayleyTerm w v W V j =
      signedScalarPartitionCount (ukpElimWeights w v j) (ukpTarget w v W V j) := by
  classical
  change cayleyTerm (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V j =
    signedScalarPartitionCount (ukpElimWeights w v j) (ukpTarget w v W V j)
  rw [cayleyTerm_eq]
  rfl

/-- `ukpCayleyTerm` equals `Combinatorics.cayleyTerm` on the UKP weights and values. -/
theorem ukpCayleyTerm_eq_cayleyTerm {m : ℕ} (w v : Fin m → ℕ) (W V : ℤ) (j : Fin (m + 1)) :
    ukpCayleyTerm w v W V j =
      cayleyTerm (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V j := by rfl

/-- Integer floor threshold `v_j = ⌊W γ_j⌋ = (W * v_j) / w_j` (line 421). -/
@[expose] def ukpBound {m : ℕ} (w v : Fin m → ℕ) (W : ℕ) (j : Fin (m + 1)) : ℕ :=
  (W * ukpValues v j) / ukpWeights w j

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpBound`. -/
theorem ukpBound_def {m : ℕ} (w v : Fin m → ℕ) (W : ℕ) (j : Fin (m + 1)) :
    ukpBound w v W j = (W * ukpValues v j) / ukpWeights w j := rfl

/-- At the slack index `0`, `ukpBound w v W 0 = 0`. -/
@[simp, grind =] theorem ukpBound_zero {m : ℕ} (w v : Fin m → ℕ) (W : ℕ) :
    ukpBound w v W 0 = 0 := by
  simp [ukpBound_def]

/-- The `j`-th search subinterval `I_{j+1} = [v_j + 1, v_{j+1}]` indexed by `j : Fin m`
(line 471). -/
@[expose] def ukpInterval {m : ℕ} (w v : Fin m → ℕ) (W : ℕ) (j : Fin m) : Finset ℕ :=
  Finset.Icc (ukpBound w v W j.castSucc + 1) (ukpBound w v W j.succ)

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpInterval`. -/
theorem ukpInterval_def {m : ℕ} (w v : Fin m → ℕ) (W : ℕ) (j : Fin m) :
    ukpInterval w v W j = Finset.Icc (ukpBound w v W j.castSucc + 1) (ukpBound w v W j.succ) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2506_23499.ukpInterval`. -/
@[simp, grind =] theorem mem_ukpInterval {m : ℕ} (w v : Fin m → ℕ) (W : ℕ) (j : Fin m) (V : ℕ) :
    V ∈ ukpInterval w v W j ↔ ukpBound w v W j.castSucc < V ∧ V ≤ ukpBound w v W j.succ := by
  rw [ukpInterval_def, Finset.mem_Icc]
  omega

/-- The negative-generator shift `∑_{i > j} d_{j,i} ≤ 0` appearing in `W_j` (line 394). -/
@[expose] def ukpTailShift {m : ℕ} (w v : Fin m → ℕ) (j : Fin (m + 1)) : ℤ :=
  ∑ i ∈ univ.filter (fun i : {i : Fin (m + 1) // i ≠ j} ↦ j < i.1), ukpElimWeights w v j i

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpTailShift`. -/
theorem ukpTailShift_def {m : ℕ} (w v : Fin m → ℕ) (j : Fin (m + 1)) :
    ukpTailShift w v j =
      ∑ i ∈ univ.filter (fun i : {i : Fin (m + 1) // i ≠ j} ↦ j < i.1),
        ukpElimWeights w v j i := rfl

/-- At the last index `Fin.last m`, there are no indices `i > m`, so `ukpTailShift` is `0`. -/
@[simp, grind =] theorem ukpTailShift_last {m : ℕ} (w v : Fin m → ℕ) :
    ukpTailShift w v (Fin.last m) = 0 := by
  rw [ukpTailShift_def]
  have hempty : (univ.filter fun i : {i : Fin (m + 1) // i ≠ Fin.last m} ↦ Fin.last m < i.1) =
      ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨i, _⟩ _
    exact not_lt_of_ge (Fin.le_last i)
  rw [hempty, Finset.sum_empty]

/-- Active Cayley partial sum `∑_{k ≥ j+1} W_k(W, V)` on subinterval `I_{j+1}` (`j : Fin m`,
repairing `\eqref{Wpartial}`). -/
noncomputable def ukpPartialSum {m : ℕ} (w v : Fin m → ℕ) (W V : ℕ) (j : Fin m) : ℤ :=
  ∑ k ∈ univ.filter (fun k : Fin (m + 1) ↦ j.succ ≤ k), ukpCayleyTerm w v W V k

/-- Definitional unfolding of `Papers.arxiv_2506_23499.ukpPartialSum`. -/
theorem ukpPartialSum_def {m : ℕ} (w v : Fin m → ℕ) (W V : ℕ) (j : Fin m) :
    ukpPartialSum w v W V j =
      ∑ k ∈ univ.filter (fun k : Fin (m + 1) ↦ j.succ ≤ k), ukpCayleyTerm w v W V k := by rfl

end CayleyAndIntervalDefs
end Papers.arxiv_2506_23499
