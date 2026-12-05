module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Ravi Srivastava, "Bounds on
   Elliptic Sombor and Euler Sombor indices of join and corona product of graphs",
   arXiv:2502.06277, https://arxiv.org/abs/2502.06277. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06277.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elliptic Sombor and Euler Sombor Bounds for Graph Joins

Formalization of the graph-join theorems and regular-graph propositions from Bishal Sonar and Ravi
Srivastava, *"Bounds on Elliptic Sombor and Euler Sombor indices of join and corona product of
graphs"* (`arXiv:2502.06277`), together with counterexamples to printed statement discrepancies and
joint non-vacuity / strict-separation witnesses on connected non-regular graphs.

## Main declarations

- **Elliptic Sombor index of a join**:
  `Papers.arxiv_2502_06277.le_ellipticSomborIndex_join`,
  `Papers.arxiv_2502_06277.ellipticSomborIndex_join_le`,
  `Papers.arxiv_2502_06277.ellipticSomborIndex_join_bounds`,
  `Papers.arxiv_2502_06277.ellipticSomborIndex_join_eq_of_isRegularOfDegree`.
- **Euler Sombor index of a join**:
  `Papers.arxiv_2502_06277.le_eulerSomborIndex_join`,
  `Papers.arxiv_2502_06277.eulerSomborIndex_join_le`,
  `Papers.arxiv_2502_06277.eulerSomborIndex_join_bounds`,
  `Papers.arxiv_2502_06277.eulerSomborIndex_join_eq_of_isRegularOfDegree`.
- **Counterexamples to printed source discrepancies**:
  `Papers.arxiv_2502_06277.not_prop_after_thm1_printed`,
  `Papers.arxiv_2502_06277.not_thm2_printed_upper`,
  `Papers.arxiv_2502_06277.not_thm2_printed_lower`,
  `Papers.arxiv_2502_06277.not_prop_after_thm2_printed`.
- **Joint non-vacuity and strict separation witnesses**:
  `Papers.arxiv_2502_06277.ellipticSomborIndex_join_strict_witness`,
  `Papers.arxiv_2502_06277.eulerSomborIndex_join_strict_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (Join results):
- `\label{T1}` (`main.tex:106-110`): `le_ellipticSomborIndex_join`,
  `ellipticSomborIndex_join_le`, `ellipticSomborIndex_join_bounds`.
- Proposition after `\label{T1}` (`main.tex:126-128`):
  `ellipticSomborIndex_join_eq_of_isRegularOfDegree` (repaired) and
  `not_prop_after_thm1_printed` (counterexample to printed formula).
- `\label{T2}` (`main.tex:134-138`): `le_eulerSomborIndex_join`,
  `eulerSomborIndex_join_le`, `eulerSomborIndex_join_bounds` (repaired) and
  `not_thm2_printed_upper`, `not_thm2_printed_lower` (counterexamples to printed bounds).
- Proposition after `\label{T2}` (`main.tex:155-157`):
  `eulerSomborIndex_join_eq_of_isRegularOfDegree` (repaired to `G₁.join G₂`) and
  `not_prop_after_thm2_printed` (counterexample to printed `G₁.corona G₂` statement).

## Formalization Notes

See `README.md#formalization-notes` for counterexamples to:
1. Omission of the radical factor $\sqrt{(r_1 + n_2)^2 + (r_2 + n_1)^2}$ in the proposition
   after `\label{T1}`.
2. Corona-copied `n₁` and `1` terms in the printed bounds of `\label{T2}`.
3. Operation typo `G₁ ∘ G₂` in place of `G₁ + G₂` in the proposition after `\label{T2}`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2502_06277

/-! ### 1. Elliptic Sombor Index of Graph Joins -/

section JoinElliptic

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Lower bound for the elliptic Sombor index of the complete join `G₁.join G₂` in terms of
orders, edge counts, and minimum degrees. -/
theorem le_ellipticSomborIndex_join :
    2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 +
      2 * Real.sqrt 2 * (#G₂.edgeFinset : ℝ) * ((G₂.minDegree : ℝ) + Fintype.card V₁) ^ 2 +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        ((G₁.minDegree : ℝ) + Fintype.card V₂ + (G₂.minDegree : ℝ) + Fintype.card V₁) *
        Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 +
          ((G₂.minDegree : ℝ) + Fintype.card V₁) ^ 2) ≤
      ellipticSomborIndex (G₁.join G₂) := by
  have h := le_edgeDegreeSum_join_of_monotone G₁ G₂ ellipticSomborWeight_comm
    ellipticSomborWeight_mono
  rw [← ellipticSomborIndex_def] at h
  simpa only [ellipticSomborWeight_self, ellipticSomborWeight_def, Nat.cast_add, mul_assoc,
    mul_left_comm, mul_comm, add_assoc] using h

/-- Upper bound for the elliptic Sombor index of the complete join `G₁.join G₂` in terms of
orders, edge counts, and maximum degrees. -/
theorem ellipticSomborIndex_join_le :
    ellipticSomborIndex (G₁.join G₂) ≤
      2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 +
      2 * Real.sqrt 2 * (#G₂.edgeFinset : ℝ) * ((G₂.maxDegree : ℝ) + Fintype.card V₁) ^ 2 +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        ((G₁.maxDegree : ℝ) + Fintype.card V₂ + (G₂.maxDegree : ℝ) + Fintype.card V₁) *
        Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 +
          ((G₂.maxDegree : ℝ) + Fintype.card V₁) ^ 2) := by
  have h := edgeDegreeSum_join_le_of_monotone G₁ G₂ ellipticSomborWeight_comm
    ellipticSomborWeight_mono
  rw [← ellipticSomborIndex_def] at h
  simpa only [ellipticSomborWeight_self, ellipticSomborWeight_def, Nat.cast_add, mul_assoc,
    mul_left_comm, mul_comm, add_assoc] using h

/-- Two-sided degree bounds for the elliptic Sombor index of the complete join `G₁.join G₂`. -/
theorem ellipticSomborIndex_join_bounds :
    2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 +
      2 * Real.sqrt 2 * (#G₂.edgeFinset : ℝ) * ((G₂.minDegree : ℝ) + Fintype.card V₁) ^ 2 +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        ((G₁.minDegree : ℝ) + Fintype.card V₂ + (G₂.minDegree : ℝ) + Fintype.card V₁) *
        Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 +
          ((G₂.minDegree : ℝ) + Fintype.card V₁) ^ 2) ≤
      ellipticSomborIndex (G₁.join G₂) ∧
    ellipticSomborIndex (G₁.join G₂) ≤
      2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 +
      2 * Real.sqrt 2 * (#G₂.edgeFinset : ℝ) * ((G₂.maxDegree : ℝ) + Fintype.card V₁) ^ 2 +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        ((G₁.maxDegree : ℝ) + Fintype.card V₂ + (G₂.maxDegree : ℝ) + Fintype.card V₁) *
        Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 +
          ((G₂.maxDegree : ℝ) + Fintype.card V₁) ^ 2) :=
  ⟨le_ellipticSomborIndex_join G₁ G₂, ellipticSomborIndex_join_le G₁ G₂⟩

end JoinElliptic

section JoinEllipticRegular

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Exact formula for the elliptic Sombor index of `G₁.join G₂` when `G₁` is `r₁`-regular and
`G₂` is `r₂`-regular (including the cross-term radical factor omitted in the source printout). -/
theorem ellipticSomborIndex_join_eq_of_isRegularOfDegree
    {r₁ r₂ : ℕ} (h₁ : G₁.IsRegularOfDegree r₁) (h₂ : G₂.IsRegularOfDegree r₂) :
    ellipticSomborIndex (G₁.join G₂) =
      2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((r₁ : ℝ) + Fintype.card V₂) ^ 2 +
      2 * Real.sqrt 2 * (#G₂.edgeFinset : ℝ) * ((r₂ : ℝ) + Fintype.card V₁) ^ 2 +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        ((r₁ : ℝ) + (r₂ : ℝ) + Fintype.card V₁ + Fintype.card V₂) *
        Real.sqrt (((r₁ : ℝ) + Fintype.card V₂) ^ 2 + ((r₂ : ℝ) + Fintype.card V₁) ^ 2) := by
  have h := edgeDegreeSum_join_eq_of_isRegularOfDegree h₁ h₂ ellipticSomborWeight
    ellipticSomborWeight_comm
  rw [← ellipticSomborIndex_def, ellipticSomborWeight_self, ellipticSomborWeight_self,
    ellipticSomborWeight_def] at h
  rw [h]
  push_cast
  ring

end JoinEllipticRegular

/-! ### 2. Euler Sombor Index of Graph Joins -/

section JoinEuler

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Lower bound for the Euler Sombor index of the complete join `G₁.join G₂` in terms of
orders, edge counts, and minimum degrees. -/
theorem le_eulerSomborIndex_join :
    Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card V₂) +
      Real.sqrt 3 * (#G₂.edgeFinset : ℝ) * ((G₂.minDegree : ℝ) + Fintype.card V₁) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 +
          ((G₂.minDegree : ℝ) + Fintype.card V₁) ^ 2 +
          ((G₁.minDegree : ℝ) + Fintype.card V₂) * ((G₂.minDegree : ℝ) + Fintype.card V₁)) ≤
      eulerSomborIndex (G₁.join G₂) := by
  have h := le_edgeDegreeSum_join_of_monotone G₁ G₂ eulerSomborWeight_comm eulerSomborWeight_mono
  rw [← eulerSomborIndex_def] at h
  simpa only [eulerSomborWeight_self, eulerSomborWeight_def, Nat.cast_add, mul_assoc,
    mul_left_comm, mul_comm] using h

/-- Upper bound for the Euler Sombor index of the complete join `G₁.join G₂` in terms of
orders, edge counts, and maximum degrees. -/
theorem eulerSomborIndex_join_le :
    eulerSomborIndex (G₁.join G₂) ≤
      Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card V₂) +
      Real.sqrt 3 * (#G₂.edgeFinset : ℝ) * ((G₂.maxDegree : ℝ) + Fintype.card V₁) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 +
          ((G₂.maxDegree : ℝ) + Fintype.card V₁) ^ 2 +
          ((G₁.maxDegree : ℝ) + Fintype.card V₂) * ((G₂.maxDegree : ℝ) + Fintype.card V₁)) := by
  have h := edgeDegreeSum_join_le_of_monotone G₁ G₂ eulerSomborWeight_comm eulerSomborWeight_mono
  rw [← eulerSomborIndex_def] at h
  simpa only [eulerSomborWeight_self, eulerSomborWeight_def, Nat.cast_add, mul_assoc,
    mul_left_comm, mul_comm] using h

/-- Two-sided degree bounds for the Euler Sombor index of the complete join `G₁.join G₂`. -/
theorem eulerSomborIndex_join_bounds :
    Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card V₂) +
      Real.sqrt 3 * (#G₂.edgeFinset : ℝ) * ((G₂.minDegree : ℝ) + Fintype.card V₁) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 +
          ((G₂.minDegree : ℝ) + Fintype.card V₁) ^ 2 +
          ((G₁.minDegree : ℝ) + Fintype.card V₂) * ((G₂.minDegree : ℝ) + Fintype.card V₁)) ≤
      eulerSomborIndex (G₁.join G₂) ∧
    eulerSomborIndex (G₁.join G₂) ≤
      Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card V₂) +
      Real.sqrt 3 * (#G₂.edgeFinset : ℝ) * ((G₂.maxDegree : ℝ) + Fintype.card V₁) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 +
          ((G₂.maxDegree : ℝ) + Fintype.card V₁) ^ 2 +
          ((G₁.maxDegree : ℝ) + Fintype.card V₂) * ((G₂.maxDegree : ℝ) + Fintype.card V₁)) :=
  ⟨le_eulerSomborIndex_join G₁ G₂, eulerSomborIndex_join_le G₁ G₂⟩

end JoinEuler

section JoinEulerRegular

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Exact formula for the Euler Sombor index of `G₁.join G₂` when `G₁` is `r₁`-regular and
`G₂` is `r₂`-regular. -/
theorem eulerSomborIndex_join_eq_of_isRegularOfDegree
    {r₁ r₂ : ℕ} (h₁ : G₁.IsRegularOfDegree r₁) (h₂ : G₂.IsRegularOfDegree r₂) :
    eulerSomborIndex (G₁.join G₂) =
      Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((r₁ : ℝ) + Fintype.card V₂) +
      Real.sqrt 3 * (#G₂.edgeFinset : ℝ) * ((r₂ : ℝ) + Fintype.card V₁) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        Real.sqrt (((r₁ : ℝ) + Fintype.card V₂) ^ 2 + ((r₂ : ℝ) + Fintype.card V₁) ^ 2 +
          ((r₁ : ℝ) + Fintype.card V₂) * ((r₂ : ℝ) + Fintype.card V₁)) := by
  have h := edgeDegreeSum_join_eq_of_isRegularOfDegree h₁ h₂ eulerSomborWeight
    eulerSomborWeight_comm
  rw [← eulerSomborIndex_def, eulerSomborWeight_self, eulerSomborWeight_self,
    eulerSomborWeight_def] at h
  rw [h]
  push_cast
  ring

end JoinEulerRegular

/-! ### 3. Counterexamples to Printed Source Discrepancies -/

section Counterexamples

private lemma top_fin2_regular : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
  simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 2))

private lemma top_fin2_edges : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  decide

private lemma top_fin3_regular : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
  simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 3))

private lemma top_fin3_edges : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  decide

/-- Counterexample to the printed elliptic Sombor join formula for regular graphs (which omits the
cross-term radical factor): on connected `1`-regular graphs `K₂` and `K₂`, `ESO(K₂ + K₂) = 108√2`
whereas the printed formula yields `36√2 + 24`. -/
theorem not_prop_after_thm1_printed :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
      (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj) (r₁ r₂ : ℕ),
      G₁.Connected ∧ G₂.Connected ∧ Nontrivial V₁ ∧ Nontrivial V₂ ∧
      G₁.IsRegularOfDegree r₁ ∧ G₂.IsRegularOfDegree r₂ ∧
      ellipticSomborIndex (G₁.join G₂) ≠
        2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((r₁ : ℝ) + Fintype.card V₂) ^ 2 +
        2 * Real.sqrt 2 * (#G₂.edgeFinset : ℝ) * ((r₂ : ℝ) + Fintype.card V₁) ^ 2 +
        (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
          ((r₁ : ℝ) + (r₂ : ℝ) + Fintype.card V₁ + Fintype.card V₂) := by
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, ⊤, ⊤, inferInstance, inferInstance,
    1, 1, SimpleGraph.connected_top, SimpleGraph.connected_top, inferInstance, inferInstance,
    top_fin2_regular, top_fin2_regular, ?_⟩
  rw [ellipticSomborIndex_join_eq_of_isRegularOfDegree top_fin2_regular top_fin2_regular,
    top_fin2_edges, Fintype.card_fin]
  intro h
  norm_num at h

/-- Counterexample to the printed Euler Sombor join upper bound (which copies corona `n₁` and `1`
terms): on connected `1`-regular graphs `K₂` and `K₂`, `EU(K₂ + K₂) = 18√3` exceeds the printed
upper bound `7√3 + 4√19`. -/
theorem not_thm2_printed_upper :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
      (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj),
      G₁.Connected ∧ G₂.Connected ∧ Nontrivial V₁ ∧ Nontrivial V₂ ∧
      ¬ (eulerSomborIndex (G₁.join G₂) ≤
          Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card V₂) +
          Real.sqrt 3 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) *
            ((G₂.maxDegree : ℝ) + 1) +
          (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
            Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 +
              ((G₂.maxDegree : ℝ) + 1) ^ 2 +
              ((G₁.maxDegree : ℝ) + Fintype.card V₂) * ((G₂.maxDegree : ℝ) + 1))) := by
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, ⊤, ⊤, inferInstance, inferInstance,
    SimpleGraph.connected_top, SimpleGraph.connected_top, inferInstance, inferInstance, ?_⟩
  rw [eulerSomborIndex_join_eq_of_isRegularOfDegree top_fin2_regular top_fin2_regular,
    top_fin2_regular.maxDegree_eq, top_fin2_edges, Fintype.card_fin]
  intro h
  norm_num at h
  have h27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h27] at h
  have hle : 11 * Real.sqrt 3 ≤ 4 * Real.sqrt 19 := by linarith
  have hsq : (11 * Real.sqrt 3) ^ 2 ≤ (4 * Real.sqrt 19) ^ 2 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 19]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Counterexample to the printed Euler Sombor join lower bound (which copies corona `n₁` and `1`
terms): on connected regular graphs `K₂` and `K₃`, `EU(K₂ + K₃) = 40√3` is strictly smaller than
the printed lower bound `22√3 + 6√37`. -/
theorem not_thm2_printed_lower :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
      (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj),
      G₁.Connected ∧ G₂.Connected ∧ Nontrivial V₁ ∧ Nontrivial V₂ ∧
      ¬ (Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card V₂) +
          Real.sqrt 3 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) *
            ((G₂.minDegree : ℝ) + 1) +
          (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
            Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 +
              ((G₂.minDegree : ℝ) + 1) ^ 2 +
              ((G₁.minDegree : ℝ) + Fintype.card V₂) * ((G₂.minDegree : ℝ) + 1)) ≤
        eulerSomborIndex (G₁.join G₂)) := by
  refine ⟨Fin 2, Fin 3, inferInstance, inferInstance, ⊤, ⊤, inferInstance, inferInstance,
    SimpleGraph.connected_top, SimpleGraph.connected_top, inferInstance, inferInstance, ?_⟩
  rw [eulerSomborIndex_join_eq_of_isRegularOfDegree top_fin2_regular top_fin3_regular,
    top_fin2_regular.minDegree_eq, top_fin3_regular.minDegree_eq, top_fin2_edges, top_fin3_edges,
    Fintype.card_fin, Fintype.card_fin]
  intro h
  norm_num at h
  have h48 : Real.sqrt 48 = 4 * Real.sqrt 3 := by
    rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h48] at h
  have hle : 6 * Real.sqrt 37 ≤ 18 * Real.sqrt 3 := by linarith
  have hsq : (6 * Real.sqrt 37) ^ 2 ≤ (18 * Real.sqrt 3) ^ 2 := by
    nlinarith [Real.sqrt_nonneg 37, Real.sqrt_nonneg 3]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Counterexample to the printed corona-labeled Euler Sombor formula for regular graphs (which
writes `EU(G₁ ∘ G₂)` on the LHS with the join formula on the RHS): on `K₂` and `K₂`,
`EU(K₂ ∘ K₂) = 7√3 + 4√19` whereas the RHS evaluates to `18√3`. -/
theorem not_prop_after_thm2_printed :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂) (_ : DecidableEq V₁)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
      (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj) (r₁ r₂ : ℕ),
      G₁.Connected ∧ G₂.Connected ∧ Nontrivial V₁ ∧ Nontrivial V₂ ∧
      G₁.IsRegularOfDegree r₁ ∧ G₂.IsRegularOfDegree r₂ ∧
      eulerSomborIndex (G₁.corona G₂) ≠
        Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((r₁ : ℝ) + Fintype.card V₂) +
        Real.sqrt 3 * (#G₂.edgeFinset : ℝ) * ((r₂ : ℝ) + Fintype.card V₁) +
        (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
          Real.sqrt (((r₁ : ℝ) + Fintype.card V₂) ^ 2 + ((r₂ : ℝ) + Fintype.card V₁) ^ 2 +
            ((r₁ : ℝ) + Fintype.card V₂) * ((r₂ : ℝ) + Fintype.card V₁)) := by
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, ⊤, ⊤,
    inferInstance, inferInstance, 1, 1, SimpleGraph.connected_top, SimpleGraph.connected_top,
    inferInstance, inferInstance, top_fin2_regular, top_fin2_regular, ?_⟩
  have hc := edgeDegreeSum_corona_eq_of_isRegularOfDegree top_fin2_regular top_fin2_regular
    eulerSomborWeight eulerSomborWeight_comm
  rw [← eulerSomborIndex_def, eulerSomborWeight_self, eulerSomborWeight_self,
    eulerSomborWeight_def] at hc
  rw [hc, top_fin2_edges, Fintype.card_fin]
  intro h
  norm_num at h
  have h27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h27] at h
  have heq : 11 * Real.sqrt 3 = 4 * Real.sqrt 19 := by linarith
  have hsq : (11 * Real.sqrt 3) ^ 2 = (4 * Real.sqrt 19) ^ 2 := by rw [heq]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Counterexamples

/-! ### 4. Joint Non-Vacuity and Strict Separation Witnesses -/

section StrictWitnesses

private lemma pathGraph3_degree_zero : (SimpleGraph.pathGraph 3).degree 0 = 1 := by decide
private lemma pathGraph3_degree_one : (SimpleGraph.pathGraph 3).degree 1 = 2 := by decide
private lemma pathGraph3_degree_two : (SimpleGraph.pathGraph 3).degree 2 = 1 := by decide

private lemma pathGraph3_minDegree : (SimpleGraph.pathGraph 3).minDegree = 1 := by
  refine le_antisymm ?_ ?_
  · calc (SimpleGraph.pathGraph 3).minDegree
        ≤ (SimpleGraph.pathGraph 3).degree 0 := (SimpleGraph.pathGraph 3).minDegree_le_degree 0
      _ = 1 := pathGraph3_degree_zero
  · refine SimpleGraph.le_minDegree_of_forall_le_degree _ 1 fun v ↦ ?_
    fin_cases v <;> decide

private lemma pathGraph3_maxDegree : (SimpleGraph.pathGraph 3).maxDegree = 2 := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
    fin_cases v <;> decide
  · calc 2 = (SimpleGraph.pathGraph 3).degree 1 := pathGraph3_degree_one.symm
      _ ≤ (SimpleGraph.pathGraph 3).maxDegree := (SimpleGraph.pathGraph 3).degree_le_maxDegree 1

private lemma join_cross_sum_strict_lt {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hmono : ∀ x, Monotone (w x)) (hlt : w 3 4 < w 4 4) :
    (3 : ℝ) * (2 : ℝ) * w 3 4 <
      (∑ u : Fin 3, ∑ v : Fin 2,
        w ((SimpleGraph.pathGraph 3).degree u + 2)
          ((⊤ : SimpleGraph (Fin 2)).degree v + 3)) ∧
    (∑ u : Fin 3, ∑ v : Fin 2,
        w ((SimpleGraph.pathGraph 3).degree u + 2)
          ((⊤ : SimpleGraph (Fin 2)).degree v + 3)) <
      (3 : ℝ) * (2 : ℝ) * w 4 4 := by
  have htop : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := top_fin2_regular
  have hle_lo : ∀ u : Fin 3, ∀ v : Fin 2,
      w 3 4 ≤ w ((SimpleGraph.pathGraph 3).degree u + 2)
        ((⊤ : SimpleGraph (Fin 2)).degree v + 3) := by
    intro u v
    rw [htop v]
    refine hmono _ (le_refl 4) |>.trans ?_
    rw [hw 3 4, hw ((SimpleGraph.pathGraph 3).degree u + 2) 4]
    refine hmono 4 ?_
    have hmin := (SimpleGraph.pathGraph 3).minDegree_le_degree u
    rw [pathGraph3_minDegree] at hmin
    omega
  have hle_hi : ∀ u : Fin 3, ∀ v : Fin 2,
      w ((SimpleGraph.pathGraph 3).degree u + 2)
        ((⊤ : SimpleGraph (Fin 2)).degree v + 3) ≤ w 4 4 := by
    intro u v
    rw [htop v, hw _ 4, hw 4 4]
    refine hmono 4 ?_
    have hmax := (SimpleGraph.pathGraph 3).degree_le_maxDegree u
    rw [pathGraph3_maxDegree] at hmax
    omega
  constructor
  · calc (3 : ℝ) * (2 : ℝ) * w 3 4
        = ∑ _u : Fin 3, ∑ _v : Fin 2, w 3 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ < ∑ u : Fin 3, ∑ v : Fin 2,
            w ((SimpleGraph.pathGraph 3).degree u + 2)
              ((⊤ : SimpleGraph (Fin 2)).degree v + 3) := by
          refine Finset.sum_lt_sum (fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hle_lo u v)
            ⟨1, Finset.mem_univ _, Finset.sum_lt_sum (fun v _ ↦ hle_lo 1 v)
              ⟨0, Finset.mem_univ _, ?_⟩⟩
          simpa [pathGraph3_degree_one, htop 0] using hlt
  · calc ∑ u : Fin 3, ∑ v : Fin 2,
            w ((SimpleGraph.pathGraph 3).degree u + 2)
              ((⊤ : SimpleGraph (Fin 2)).degree v + 3)
        < ∑ _u : Fin 3, ∑ _v : Fin 2, w 4 4 := by
          refine Finset.sum_lt_sum (fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hle_hi u v)
            ⟨0, Finset.mem_univ _, Finset.sum_lt_sum (fun v _ ↦ hle_hi 0 v)
              ⟨0, Finset.mem_univ _, ?_⟩⟩
          simpa [pathGraph3_degree_zero, htop 0] using hlt
      _ = (3 : ℝ) * (2 : ℝ) * w 4 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

private lemma edge_sum_le_and_ge {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) (hmono : ∀ x, Monotone (w x))
    (hlt1 : (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.minDegree + Fintype.card V₂) (G₂.minDegree + Fintype.card V₁) <
      ∑ u : V₁, ∑ v : V₂, w (G₁.degree u + Fintype.card V₂) (G₂.degree v + Fintype.card V₁))
    (hlt2 : ∑ u : V₁, ∑ v : V₂, w (G₁.degree u + Fintype.card V₂) (G₂.degree v + Fintype.card V₁) <
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.maxDegree + Fintype.card V₂) (G₂.maxDegree + Fintype.card V₁)) :
    (#G₁.edgeFinset : ℝ) * w (G₁.minDegree + Fintype.card V₂) (G₁.minDegree + Fintype.card V₂) +
      (#G₂.edgeFinset : ℝ) * w (G₂.minDegree + Fintype.card V₁) (G₂.minDegree + Fintype.card V₁) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.minDegree + Fintype.card V₂) (G₂.minDegree + Fintype.card V₁) <
      (G₁.join G₂).edgeDegreeSum w hw ∧
    (G₁.join G₂).edgeDegreeSum w hw <
      (#G₁.edgeFinset : ℝ) * w (G₁.maxDegree + Fintype.card V₂) (G₁.maxDegree + Fintype.card V₂) +
      (#G₂.edgeFinset : ℝ) * w (G₂.maxDegree + Fintype.card V₁) (G₂.maxDegree + Fintype.card V₁) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.maxDegree + Fintype.card V₂) (G₂.maxDegree + Fintype.card V₁) := by
  have monoPair : ∀ {a₁ a₂ b₁ b₂ : ℕ}, a₁ ≤ a₂ → b₁ ≤ b₂ → w a₁ b₁ ≤ w a₂ b₂ :=
    fun {a₁ a₂ b₁ b₂} ha hb ↦ by
      calc w a₁ b₁ ≤ w a₁ b₂ := hmono a₁ hb
        _ = w b₂ a₁ := hw a₁ b₂
        _ ≤ w b₂ a₂ := hmono b₂ ha
        _ = w a₂ b₂ := hw b₂ a₂
  have h1lo : (#G₁.edgeFinset : ℝ) *
      w (G₁.minDegree + Fintype.card V₂) (G₁.minDegree + Fintype.card V₂) ≤
      ∑ e ∈ G₁.edgeFinset, Sym2.lift ⟨fun u v ↦
        w (G₁.degree u + Fintype.card V₂) (G₁.degree v + Fintype.card V₂),
        fun _ _ ↦ hw _ _⟩ e := by
    calc (#G₁.edgeFinset : ℝ) *
          w (G₁.minDegree + Fintype.card V₂) (G₁.minDegree + Fintype.card V₂)
        = ∑ _e ∈ G₁.edgeFinset,
            w (G₁.minDegree + Fintype.card V₂) (G₁.minDegree + Fintype.card V₂) := by
          simp [nsmul_eq_mul]
      _ ≤ ∑ e ∈ G₁.edgeFinset, Sym2.lift ⟨fun u v ↦
            w (G₁.degree u + Fintype.card V₂) (G₁.degree v + Fintype.card V₂),
            fun _ _ ↦ hw _ _⟩ e := Finset.sum_le_sum fun e _ ↦ by
          induction e using Sym2.ind with | _ u v =>
            exact monoPair (Nat.add_le_add_right (G₁.minDegree_le_degree u) _)
              (Nat.add_le_add_right (G₁.minDegree_le_degree v) _)
  have h2lo : (#G₂.edgeFinset : ℝ) *
      w (G₂.minDegree + Fintype.card V₁) (G₂.minDegree + Fintype.card V₁) ≤
      ∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
        w (G₂.degree u + Fintype.card V₁) (G₂.degree v + Fintype.card V₁),
        fun _ _ ↦ hw _ _⟩ e := by
    calc (#G₂.edgeFinset : ℝ) *
          w (G₂.minDegree + Fintype.card V₁) (G₂.minDegree + Fintype.card V₁)
        = ∑ _e ∈ G₂.edgeFinset,
            w (G₂.minDegree + Fintype.card V₁) (G₂.minDegree + Fintype.card V₁) := by
          simp [nsmul_eq_mul]
      _ ≤ ∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
            w (G₂.degree u + Fintype.card V₁) (G₂.degree v + Fintype.card V₁),
            fun _ _ ↦ hw _ _⟩ e := Finset.sum_le_sum fun e _ ↦ by
          induction e using Sym2.ind with | _ u v =>
            exact monoPair (Nat.add_le_add_right (G₂.minDegree_le_degree u) _)
              (Nat.add_le_add_right (G₂.minDegree_le_degree v) _)
  have h1hi : ∑ e ∈ G₁.edgeFinset, Sym2.lift ⟨fun u v ↦
      w (G₁.degree u + Fintype.card V₂) (G₁.degree v + Fintype.card V₂),
      fun _ _ ↦ hw _ _⟩ e ≤
      (#G₁.edgeFinset : ℝ) *
        w (G₁.maxDegree + Fintype.card V₂) (G₁.maxDegree + Fintype.card V₂) := by
    calc ∑ e ∈ G₁.edgeFinset, Sym2.lift ⟨fun u v ↦
          w (G₁.degree u + Fintype.card V₂) (G₁.degree v + Fintype.card V₂),
          fun _ _ ↦ hw _ _⟩ e
        ≤ ∑ _e ∈ G₁.edgeFinset,
            w (G₁.maxDegree + Fintype.card V₂) (G₁.maxDegree + Fintype.card V₂) :=
          Finset.sum_le_sum fun e _ ↦ by
            induction e using Sym2.ind with | _ u v =>
              exact monoPair (Nat.add_le_add_right (G₁.degree_le_maxDegree u) _)
                (Nat.add_le_add_right (G₁.degree_le_maxDegree v) _)
      _ = (#G₁.edgeFinset : ℝ) *
            w (G₁.maxDegree + Fintype.card V₂) (G₁.maxDegree + Fintype.card V₂) := by
          simp [nsmul_eq_mul]
  have h2hi : ∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
      w (G₂.degree u + Fintype.card V₁) (G₂.degree v + Fintype.card V₁),
      fun _ _ ↦ hw _ _⟩ e ≤
      (#G₂.edgeFinset : ℝ) *
        w (G₂.maxDegree + Fintype.card V₁) (G₂.maxDegree + Fintype.card V₁) := by
    calc ∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
          w (G₂.degree u + Fintype.card V₁) (G₂.degree v + Fintype.card V₁),
          fun _ _ ↦ hw _ _⟩ e
        ≤ ∑ _e ∈ G₂.edgeFinset,
            w (G₂.maxDegree + Fintype.card V₁) (G₂.maxDegree + Fintype.card V₁) :=
          Finset.sum_le_sum fun e _ ↦ by
            induction e using Sym2.ind with | _ u v =>
              exact monoPair (Nat.add_le_add_right (G₂.degree_le_maxDegree u) _)
                (Nat.add_le_add_right (G₂.degree_le_maxDegree v) _)
      _ = (#G₂.edgeFinset : ℝ) *
            w (G₂.maxDegree + Fintype.card V₁) (G₂.maxDegree + Fintype.card V₁) := by
          simp [nsmul_eq_mul]
  rw [edgeDegreeSum_join G₁ G₂ w hw]
  exact ⟨add_lt_add_of_le_of_lt (add_le_add h1lo h2lo) hlt1,
    add_lt_add_of_le_of_lt (add_le_add h1hi h2hi) hlt2⟩

/-- Joint non-vacuity and strict separation witness for the elliptic Sombor join bounds on the
connected non-regular graph `P₃` joined with `K₂`. -/
theorem ellipticSomborIndex_join_strict_witness :
    let G₁ := SimpleGraph.pathGraph 3
    let G₂ : SimpleGraph (Fin 2) := ⊤
    G₁.Connected ∧ G₂.Connected ∧
      2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card (Fin 2)) ^ 2 +
        2 * Real.sqrt 2 * (#G₂.edgeFinset : ℝ) * ((G₂.minDegree : ℝ) + Fintype.card (Fin 3)) ^ 2 +
        (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          ((G₁.minDegree : ℝ) + Fintype.card (Fin 2) + (G₂.minDegree : ℝ) +
            Fintype.card (Fin 3)) *
          Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card (Fin 2)) ^ 2 +
            ((G₂.minDegree : ℝ) + Fintype.card (Fin 3)) ^ 2) <
        ellipticSomborIndex (G₁.join G₂) ∧
      ellipticSomborIndex (G₁.join G₂) <
        2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card (Fin 2)) ^ 2 +
        2 * Real.sqrt 2 * (#G₂.edgeFinset : ℝ) * ((G₂.maxDegree : ℝ) + Fintype.card (Fin 3)) ^ 2 +
        (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          ((G₁.maxDegree : ℝ) + Fintype.card (Fin 2) + (G₂.maxDegree : ℝ) +
            Fintype.card (Fin 3)) *
          Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card (Fin 2)) ^ 2 +
            ((G₂.maxDegree : ℝ) + Fintype.card (Fin 3)) ^ 2) := by
  have hwlt : ellipticSomborWeight 3 4 < ellipticSomborWeight 4 4 := by
    rw [ellipticSomborWeight_def, ellipticSomborWeight_def]
    have h1 : (((3 : ℕ) : ℝ) + (4 : ℕ)) * Real.sqrt (((3 : ℕ) : ℝ) ^ 2 + (4 : ℕ) ^ 2) = 35 := by
      norm_num
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have h2 : (((4 : ℕ) : ℝ) + (4 : ℕ)) * Real.sqrt (((4 : ℕ) : ℝ) ^ 2 + (4 : ℕ) ^ 2) =
        32 * Real.sqrt 2 := by
      norm_num
      rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    rw [h1, h2]
    have hsq : (35 : ℝ) ^ 2 < (32 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  obtain ⟨hlt1, hlt2⟩ := join_cross_sum_strict_lt ellipticSomborWeight_comm
    ellipticSomborWeight_mono hwlt
  have hlt1' : (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
      ellipticSomborWeight ((SimpleGraph.pathGraph 3).minDegree + Fintype.card (Fin 2))
        ((⊤ : SimpleGraph (Fin 2)).minDegree + Fintype.card (Fin 3)) <
      ∑ u : Fin 3, ∑ v : Fin 2,
        ellipticSomborWeight ((SimpleGraph.pathGraph 3).degree u + Fintype.card (Fin 2))
          ((⊤ : SimpleGraph (Fin 2)).degree v + Fintype.card (Fin 3)) := by
    simpa [pathGraph3_minDegree, top_fin2_regular.minDegree_eq, Fintype.card_fin] using hlt1
  have hlt2' : ∑ u : Fin 3, ∑ v : Fin 2,
      ellipticSomborWeight ((SimpleGraph.pathGraph 3).degree u + Fintype.card (Fin 2))
        ((⊤ : SimpleGraph (Fin 2)).degree v + Fintype.card (Fin 3)) <
      (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
        ellipticSomborWeight ((SimpleGraph.pathGraph 3).maxDegree + Fintype.card (Fin 2))
          ((⊤ : SimpleGraph (Fin 2)).maxDegree + Fintype.card (Fin 3)) := by
    simpa [pathGraph3_maxDegree, top_fin2_regular.maxDegree_eq, Fintype.card_fin] using hlt2
  have hs := edge_sum_le_and_ge (SimpleGraph.pathGraph 3) (⊤ : SimpleGraph (Fin 2))
    ellipticSomborWeight_comm ellipticSomborWeight_mono hlt1' hlt2'
  rw [← ellipticSomborIndex_def] at hs
  refine ⟨SimpleGraph.connected_pathGraph_add_one 2, SimpleGraph.connected_top, ?_, ?_⟩
  · simpa only [ellipticSomborWeight_self, ellipticSomborWeight_def, Nat.cast_add, mul_assoc,
      mul_left_comm, mul_comm, add_assoc] using hs.1
  · simpa only [ellipticSomborWeight_self, ellipticSomborWeight_def, Nat.cast_add, mul_assoc,
      mul_left_comm, mul_comm, add_assoc] using hs.2

/-- Joint non-vacuity and strict separation witness for the Euler Sombor join bounds on the
connected non-regular graph `P₃` joined with `K₂`. -/
theorem eulerSomborIndex_join_strict_witness :
    let G₁ := SimpleGraph.pathGraph 3
    let G₂ : SimpleGraph (Fin 2) := ⊤
    G₁.Connected ∧ G₂.Connected ∧
      Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card (Fin 2)) +
        Real.sqrt 3 * (#G₂.edgeFinset : ℝ) * ((G₂.minDegree : ℝ) + Fintype.card (Fin 3)) +
        (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card (Fin 2)) ^ 2 +
            ((G₂.minDegree : ℝ) + Fintype.card (Fin 3)) ^ 2 +
            ((G₁.minDegree : ℝ) + Fintype.card (Fin 2)) *
              ((G₂.minDegree : ℝ) + Fintype.card (Fin 3))) <
        eulerSomborIndex (G₁.join G₂) ∧
      eulerSomborIndex (G₁.join G₂) <
        Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card (Fin 2)) +
        Real.sqrt 3 * (#G₂.edgeFinset : ℝ) * ((G₂.maxDegree : ℝ) + Fintype.card (Fin 3)) +
        (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card (Fin 2)) ^ 2 +
            ((G₂.maxDegree : ℝ) + Fintype.card (Fin 3)) ^ 2 +
            ((G₁.maxDegree : ℝ) + Fintype.card (Fin 2)) *
              ((G₂.maxDegree : ℝ) + Fintype.card (Fin 3))) := by
  have hwlt : eulerSomborWeight 3 4 < eulerSomborWeight 4 4 := by
    rw [eulerSomborWeight_def, eulerSomborWeight_def]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  obtain ⟨hlt1, hlt2⟩ := join_cross_sum_strict_lt eulerSomborWeight_comm
    eulerSomborWeight_mono hwlt
  have hlt1' : (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
      eulerSomborWeight ((SimpleGraph.pathGraph 3).minDegree + Fintype.card (Fin 2))
        ((⊤ : SimpleGraph (Fin 2)).minDegree + Fintype.card (Fin 3)) <
      ∑ u : Fin 3, ∑ v : Fin 2,
        eulerSomborWeight ((SimpleGraph.pathGraph 3).degree u + Fintype.card (Fin 2))
          ((⊤ : SimpleGraph (Fin 2)).degree v + Fintype.card (Fin 3)) := by
    simpa [pathGraph3_minDegree, top_fin2_regular.minDegree_eq, Fintype.card_fin] using hlt1
  have hlt2' : ∑ u : Fin 3, ∑ v : Fin 2,
      eulerSomborWeight ((SimpleGraph.pathGraph 3).degree u + Fintype.card (Fin 2))
        ((⊤ : SimpleGraph (Fin 2)).degree v + Fintype.card (Fin 3)) <
      (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
        eulerSomborWeight ((SimpleGraph.pathGraph 3).maxDegree + Fintype.card (Fin 2))
          ((⊤ : SimpleGraph (Fin 2)).maxDegree + Fintype.card (Fin 3)) := by
    simpa [pathGraph3_maxDegree, top_fin2_regular.maxDegree_eq, Fintype.card_fin] using hlt2
  have hs := edge_sum_le_and_ge (SimpleGraph.pathGraph 3) (⊤ : SimpleGraph (Fin 2))
    eulerSomborWeight_comm eulerSomborWeight_mono hlt1' hlt2'
  rw [← eulerSomborIndex_def] at hs
  refine ⟨SimpleGraph.connected_pathGraph_add_one 2, SimpleGraph.connected_top, ?_, ?_⟩
  · simpa only [eulerSomborWeight_self, eulerSomborWeight_def, Nat.cast_add, mul_assoc,
      mul_left_comm, mul_comm] using hs.1
  · simpa only [eulerSomborWeight_self, eulerSomborWeight_def, Nat.cast_add, mul_assoc,
      mul_left_comm, mul_comm] using hs.2

end StrictWitnesses

end Papers.arxiv_2502_06277
