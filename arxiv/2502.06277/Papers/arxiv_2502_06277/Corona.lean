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
# Elliptic Sombor and Euler Sombor Bounds for Corona Products

Formalization of the corona-product theorems and regular-graph propositions from Bishal Sonar and
Ravi Srivastava, *"Bounds on Elliptic Sombor and Euler Sombor indices of join and corona product of
graphs"* (`arXiv:2502.06277`), together with a counterexample to the printed elliptic Sombor regular
corona formula and joint non-vacuity / strict-separation witnesses on connected non-regular graphs.

## Main declarations

- **Elliptic Sombor index of a corona product**:
  `Papers.arxiv_2502_06277.le_ellipticSomborIndex_corona`,
  `Papers.arxiv_2502_06277.ellipticSomborIndex_corona_le`,
  `Papers.arxiv_2502_06277.ellipticSomborIndex_corona_bounds`,
  `Papers.arxiv_2502_06277.ellipticSomborIndex_corona_eq_of_isRegularOfDegree`.
- **Euler Sombor index of a corona product**:
  `Papers.arxiv_2502_06277.le_eulerSomborIndex_corona`,
  `Papers.arxiv_2502_06277.eulerSomborIndex_corona_le`,
  `Papers.arxiv_2502_06277.eulerSomborIndex_corona_bounds`,
  `Papers.arxiv_2502_06277.eulerSomborIndex_corona_eq_of_isRegularOfDegree`.
- **Counterexample to printed source discrepancy**:
  `Papers.arxiv_2502_06277.not_prop_after_thm3_printed`.
- **Joint non-vacuity and strict separation witnesses**:
  `Papers.arxiv_2502_06277.ellipticSomborIndex_corona_strict_witness`,
  `Papers.arxiv_2502_06277.eulerSomborIndex_corona_strict_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (Corona results):
- Theorem 3.5 (`main.tex:164-167`): `le_ellipticSomborIndex_corona`,
  `ellipticSomborIndex_corona_le`, `ellipticSomborIndex_corona_bounds`.
- Proposition 3.6 (`main.tex:185-187`):
  `ellipticSomborIndex_corona_eq_of_isRegularOfDegree` (repaired; includes the spoke-term
  radical factor $\sqrt{(r_1 + n_2)^2 + (r_2 + 1)^2}$) and
  `not_prop_after_thm3_printed` (counterexample to the printed formula; see
  `README.md#formalization-notes`).
- Theorem 3.7 (`main.tex:193-196`): `le_eulerSomborIndex_corona`,
  `eulerSomborIndex_corona_le`, `eulerSomborIndex_corona_bounds`.
- Proposition 3.8 (`main.tex:213-215`):
  `eulerSomborIndex_corona_eq_of_isRegularOfDegree`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2502_06277

/-! ### 1. Elliptic Sombor Index of Corona Products -/

section CoronaElliptic

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Lower bound for the elliptic Sombor index of the corona product `G₁.corona G₂` in terms of
orders, edge counts, and minimum degrees. -/
theorem le_ellipticSomborIndex_corona :
    2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 +
      2 * Real.sqrt 2 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) *
        ((G₂.minDegree : ℝ) + 1) ^ 2 +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        ((G₁.minDegree : ℝ) + Fintype.card V₂ + (G₂.minDegree : ℝ) + 1) *
        Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 + ((G₂.minDegree : ℝ) + 1) ^ 2) ≤
      ellipticSomborIndex (G₁.corona G₂) := by
  have h := le_edgeDegreeSum_corona_of_monotone G₁ G₂ ellipticSomborWeight_comm
    ellipticSomborWeight_mono
  rw [← ellipticSomborIndex_def] at h
  simpa only [ellipticSomborWeight_self, ellipticSomborWeight_def, Nat.cast_add, Nat.cast_one,
    mul_assoc, mul_left_comm, mul_comm, add_assoc] using h

/-- Upper bound for the elliptic Sombor index of the corona product `G₁.corona G₂` in terms of
orders, edge counts, and maximum degrees. -/
theorem ellipticSomborIndex_corona_le :
    ellipticSomborIndex (G₁.corona G₂) ≤
      2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 +
      2 * Real.sqrt 2 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) *
        ((G₂.maxDegree : ℝ) + 1) ^ 2 +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        ((G₁.maxDegree : ℝ) + Fintype.card V₂ + (G₂.maxDegree : ℝ) + 1) *
        Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 + ((G₂.maxDegree : ℝ) + 1) ^ 2) := by
  have h := edgeDegreeSum_corona_le_of_monotone G₁ G₂ ellipticSomborWeight_comm
    ellipticSomborWeight_mono
  rw [← ellipticSomborIndex_def] at h
  simpa only [ellipticSomborWeight_self, ellipticSomborWeight_def, Nat.cast_add, Nat.cast_one,
    mul_assoc, mul_left_comm, mul_comm, add_assoc] using h

/-- Two-sided degree bounds for the elliptic Sombor index of the corona product `G₁.corona G₂`.
-/
theorem ellipticSomborIndex_corona_bounds :
    2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 +
      2 * Real.sqrt 2 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) *
        ((G₂.minDegree : ℝ) + 1) ^ 2 +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        ((G₁.minDegree : ℝ) + Fintype.card V₂ + (G₂.minDegree : ℝ) + 1) *
        Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 + ((G₂.minDegree : ℝ) + 1) ^ 2) ≤
      ellipticSomborIndex (G₁.corona G₂) ∧
    ellipticSomborIndex (G₁.corona G₂) ≤
      2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 +
      2 * Real.sqrt 2 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) *
        ((G₂.maxDegree : ℝ) + 1) ^ 2 +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        ((G₁.maxDegree : ℝ) + Fintype.card V₂ + (G₂.maxDegree : ℝ) + 1) *
        Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 +
          ((G₂.maxDegree : ℝ) + 1) ^ 2) :=
  ⟨le_ellipticSomborIndex_corona G₁ G₂, ellipticSomborIndex_corona_le G₁ G₂⟩

end CoronaElliptic

section CoronaEllipticRegular

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Exact formula for the elliptic Sombor index of `G₁.corona G₂` when `G₁` is `r₁`-regular and
`G₂` is `r₂`-regular (including the spoke-term radical factor omitted in the source printout). -/
theorem ellipticSomborIndex_corona_eq_of_isRegularOfDegree
    {r₁ r₂ : ℕ} (h₁ : G₁.IsRegularOfDegree r₁) (h₂ : G₂.IsRegularOfDegree r₂) :
    ellipticSomborIndex (G₁.corona G₂) =
      2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((r₁ : ℝ) + Fintype.card V₂) ^ 2 +
      2 * Real.sqrt 2 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) * ((r₂ : ℝ) + 1) ^ 2 +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        ((r₁ : ℝ) + (r₂ : ℝ) + 1 + Fintype.card V₂) *
        Real.sqrt (((r₁ : ℝ) + Fintype.card V₂) ^ 2 + ((r₂ : ℝ) + 1) ^ 2) := by
  have h := edgeDegreeSum_corona_eq_of_isRegularOfDegree h₁ h₂ ellipticSomborWeight
    ellipticSomborWeight_comm
  rw [← ellipticSomborIndex_def, ellipticSomborWeight_self, ellipticSomborWeight_self,
    ellipticSomborWeight_def] at h
  rw [h]
  push_cast
  ring

end CoronaEllipticRegular

/-! ### 2. Euler Sombor Index of Corona Products -/

section CoronaEuler

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Lower bound for the Euler Sombor index of the corona product `G₁.corona G₂` in terms of
orders, edge counts, and minimum degrees. -/
theorem le_eulerSomborIndex_corona :
    Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card V₂) +
      Real.sqrt 3 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) * ((G₂.minDegree : ℝ) + 1) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 + ((G₂.minDegree : ℝ) + 1) ^ 2 +
          ((G₁.minDegree : ℝ) + Fintype.card V₂) * ((G₂.minDegree : ℝ) + 1)) ≤
      eulerSomborIndex (G₁.corona G₂) := by
  have h := le_edgeDegreeSum_corona_of_monotone G₁ G₂ eulerSomborWeight_comm eulerSomborWeight_mono
  rw [← eulerSomborIndex_def] at h
  simpa only [eulerSomborWeight_self, eulerSomborWeight_def, Nat.cast_add, Nat.cast_one,
    mul_assoc, mul_left_comm, mul_comm] using h

/-- Upper bound for the Euler Sombor index of the corona product `G₁.corona G₂` in terms of
orders, edge counts, and maximum degrees. -/
theorem eulerSomborIndex_corona_le :
    eulerSomborIndex (G₁.corona G₂) ≤
      Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card V₂) +
      Real.sqrt 3 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) * ((G₂.maxDegree : ℝ) + 1) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 + ((G₂.maxDegree : ℝ) + 1) ^ 2 +
          ((G₁.maxDegree : ℝ) + Fintype.card V₂) * ((G₂.maxDegree : ℝ) + 1)) := by
  have h := edgeDegreeSum_corona_le_of_monotone G₁ G₂ eulerSomborWeight_comm eulerSomborWeight_mono
  rw [← eulerSomborIndex_def] at h
  simpa only [eulerSomborWeight_self, eulerSomborWeight_def, Nat.cast_add, Nat.cast_one,
    mul_assoc, mul_left_comm, mul_comm] using h

/-- Two-sided degree bounds for the Euler Sombor index of the corona product `G₁.corona G₂`. -/
theorem eulerSomborIndex_corona_bounds :
    Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card V₂) +
      Real.sqrt 3 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) * ((G₂.minDegree : ℝ) + 1) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card V₂) ^ 2 + ((G₂.minDegree : ℝ) + 1) ^ 2 +
          ((G₁.minDegree : ℝ) + Fintype.card V₂) * ((G₂.minDegree : ℝ) + 1)) ≤
      eulerSomborIndex (G₁.corona G₂) ∧
    eulerSomborIndex (G₁.corona G₂) ≤
      Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card V₂) +
      Real.sqrt 3 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) * ((G₂.maxDegree : ℝ) + 1) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card V₂) ^ 2 + ((G₂.maxDegree : ℝ) + 1) ^ 2 +
          ((G₁.maxDegree : ℝ) + Fintype.card V₂) * ((G₂.maxDegree : ℝ) + 1)) :=
  ⟨le_eulerSomborIndex_corona G₁ G₂, eulerSomborIndex_corona_le G₁ G₂⟩

end CoronaEuler

section CoronaEulerRegular

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Exact formula for the Euler Sombor index of `G₁.corona G₂` when `G₁` is `r₁`-regular and
`G₂` is `r₂`-regular. -/
theorem eulerSomborIndex_corona_eq_of_isRegularOfDegree
    {r₁ r₂ : ℕ} (h₁ : G₁.IsRegularOfDegree r₁) (h₂ : G₂.IsRegularOfDegree r₂) :
    eulerSomborIndex (G₁.corona G₂) =
      Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((r₁ : ℝ) + Fintype.card V₂) +
      Real.sqrt 3 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) * ((r₂ : ℝ) + 1) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        Real.sqrt (((r₁ : ℝ) + Fintype.card V₂) ^ 2 + ((r₂ : ℝ) + 1) ^ 2 +
          ((r₁ : ℝ) + Fintype.card V₂) * ((r₂ : ℝ) + 1)) := by
  have h := edgeDegreeSum_corona_eq_of_isRegularOfDegree h₁ h₂ eulerSomborWeight
    eulerSomborWeight_comm
  rw [← eulerSomborIndex_def, eulerSomborWeight_self, eulerSomborWeight_self,
    eulerSomborWeight_def] at h
  rw [h]
  push_cast
  ring

end CoronaEulerRegular

/-! ### 3. Counterexample to Printed Source Discrepancy -/

section Counterexample

private lemma top_fin2_regular : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
  simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 2))

private lemma top_fin2_edges : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  decide

/-- Counterexample to the printed elliptic Sombor corona formula for regular graphs (which omits
the spoke-term radical factor): on connected `1`-regular graphs `K₂` and `K₂`,
`ESO(K₂ ∘ K₂) = 34√2 + 20√13` whereas the printed formula yields `34√2 + 20`. -/
theorem not_prop_after_thm3_printed :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂) (_ : DecidableEq V₁)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
      (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj) (r₁ r₂ : ℕ),
      G₁.Connected ∧ G₂.Connected ∧ Nontrivial V₁ ∧ Nontrivial V₂ ∧
      G₁.IsRegularOfDegree r₁ ∧ G₂.IsRegularOfDegree r₂ ∧
      ellipticSomborIndex (G₁.corona G₂) ≠
        2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((r₁ : ℝ) + Fintype.card V₂) ^ 2 +
        2 * Real.sqrt 2 * (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) * ((r₂ : ℝ) + 1) ^ 2 +
        (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
          ((r₁ : ℝ) + (r₂ : ℝ) + 1 + Fintype.card V₂) := by
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, ⊤, ⊤,
    inferInstance, inferInstance, 1, 1, SimpleGraph.connected_top, SimpleGraph.connected_top,
    inferInstance, inferInstance, top_fin2_regular, top_fin2_regular, ?_⟩
  rw [ellipticSomborIndex_corona_eq_of_isRegularOfDegree top_fin2_regular top_fin2_regular,
    top_fin2_edges, Fintype.card_fin]
  intro h
  norm_num at h

end Counterexample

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

private lemma corona_spoke_sum_strict_lt {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hmono : ∀ x, Monotone (w x)) (hlt : w 3 2 < w 4 2) :
    (3 : ℝ) * (2 : ℝ) * w 3 2 <
      (∑ u : Fin 3, ∑ v : Fin 2,
        w ((SimpleGraph.pathGraph 3).degree u + 2)
          ((⊤ : SimpleGraph (Fin 2)).degree v + 1)) ∧
    (∑ u : Fin 3, ∑ v : Fin 2,
        w ((SimpleGraph.pathGraph 3).degree u + 2)
          ((⊤ : SimpleGraph (Fin 2)).degree v + 1)) <
      (3 : ℝ) * (2 : ℝ) * w 4 2 := by
  have htop : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := top_fin2_regular
  have hle_lo : ∀ u : Fin 3, ∀ v : Fin 2,
      w 3 2 ≤ w ((SimpleGraph.pathGraph 3).degree u + 2)
        ((⊤ : SimpleGraph (Fin 2)).degree v + 1) := by
    intro u v
    rw [htop v, hw 3 2, hw ((SimpleGraph.pathGraph 3).degree u + 2) 2]
    refine hmono 2 ?_
    have hmin := (SimpleGraph.pathGraph 3).minDegree_le_degree u
    rw [pathGraph3_minDegree] at hmin
    omega
  have hle_hi : ∀ u : Fin 3, ∀ v : Fin 2,
      w ((SimpleGraph.pathGraph 3).degree u + 2)
        ((⊤ : SimpleGraph (Fin 2)).degree v + 1) ≤ w 4 2 := by
    intro u v
    rw [htop v, hw _ 2, hw 4 2]
    refine hmono 2 ?_
    have hmax := (SimpleGraph.pathGraph 3).degree_le_maxDegree u
    rw [pathGraph3_maxDegree] at hmax
    omega
  constructor
  · calc (3 : ℝ) * (2 : ℝ) * w 3 2
        = ∑ _u : Fin 3, ∑ _v : Fin 2, w 3 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ < ∑ u : Fin 3, ∑ v : Fin 2,
            w ((SimpleGraph.pathGraph 3).degree u + 2)
              ((⊤ : SimpleGraph (Fin 2)).degree v + 1) := by
          refine Finset.sum_lt_sum (fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hle_lo u v)
            ⟨1, Finset.mem_univ _, Finset.sum_lt_sum (fun v _ ↦ hle_lo 1 v)
              ⟨0, Finset.mem_univ _, ?_⟩⟩
          simpa [pathGraph3_degree_one, htop 0] using hlt
  · calc ∑ u : Fin 3, ∑ v : Fin 2,
            w ((SimpleGraph.pathGraph 3).degree u + 2)
              ((⊤ : SimpleGraph (Fin 2)).degree v + 1)
        < ∑ _u : Fin 3, ∑ _v : Fin 2, w 4 2 := by
          refine Finset.sum_lt_sum (fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hle_hi u v)
            ⟨0, Finset.mem_univ _, Finset.sum_lt_sum (fun v _ ↦ hle_hi 0 v)
              ⟨0, Finset.mem_univ _, ?_⟩⟩
          simpa [pathGraph3_degree_zero, htop 0] using hlt
      _ = (3 : ℝ) * (2 : ℝ) * w 4 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

private lemma corona_edge_sum_strict {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) (hmono : ∀ x, Monotone (w x))
    (hlt1 : (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.minDegree + Fintype.card V₂) (G₂.minDegree + 1) <
      ∑ u : V₁, ∑ v : V₂, w (G₁.degree u + Fintype.card V₂) (G₂.degree v + 1))
    (hlt2 : ∑ u : V₁, ∑ v : V₂, w (G₁.degree u + Fintype.card V₂) (G₂.degree v + 1) <
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.maxDegree + Fintype.card V₂) (G₂.maxDegree + 1)) :
    (#G₁.edgeFinset : ℝ) * w (G₁.minDegree + Fintype.card V₂) (G₁.minDegree + Fintype.card V₂) +
      (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) * w (G₂.minDegree + 1) (G₂.minDegree + 1) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.minDegree + Fintype.card V₂) (G₂.minDegree + 1) <
      (G₁.corona G₂).edgeDegreeSum w hw ∧
    (G₁.corona G₂).edgeDegreeSum w hw <
      (#G₁.edgeFinset : ℝ) * w (G₁.maxDegree + Fintype.card V₂) (G₁.maxDegree + Fintype.card V₂) +
      (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) * w (G₂.maxDegree + 1) (G₂.maxDegree + 1) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.maxDegree + Fintype.card V₂) (G₂.maxDegree + 1) := by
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
  have h2lo : (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) *
      w (G₂.minDegree + 1) (G₂.minDegree + 1) ≤
      (Fintype.card V₁ : ℝ) * ∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
        w (G₂.degree u + 1) (G₂.degree v + 1), fun _ _ ↦ hw _ _⟩ e := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc (#G₂.edgeFinset : ℝ) * w (G₂.minDegree + 1) (G₂.minDegree + 1)
        = ∑ _e ∈ G₂.edgeFinset, w (G₂.minDegree + 1) (G₂.minDegree + 1) := by simp [nsmul_eq_mul]
      _ ≤ ∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
            w (G₂.degree u + 1) (G₂.degree v + 1), fun _ _ ↦ hw _ _⟩ e :=
          Finset.sum_le_sum fun e _ ↦ by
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
  have h2hi : (Fintype.card V₁ : ℝ) * ∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
      w (G₂.degree u + 1) (G₂.degree v + 1), fun _ _ ↦ hw _ _⟩ e ≤
      (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) *
        w (G₂.maxDegree + 1) (G₂.maxDegree + 1) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
          w (G₂.degree u + 1) (G₂.degree v + 1), fun _ _ ↦ hw _ _⟩ e
        ≤ ∑ _e ∈ G₂.edgeFinset, w (G₂.maxDegree + 1) (G₂.maxDegree + 1) :=
          Finset.sum_le_sum fun e _ ↦ by
            induction e using Sym2.ind with | _ u v =>
              exact monoPair (Nat.add_le_add_right (G₂.degree_le_maxDegree u) _)
                (Nat.add_le_add_right (G₂.degree_le_maxDegree v) _)
      _ = (#G₂.edgeFinset : ℝ) * w (G₂.maxDegree + 1) (G₂.maxDegree + 1) := by
          simp [nsmul_eq_mul]
  rw [edgeDegreeSum_corona G₁ G₂ w hw]
  exact ⟨add_lt_add_of_le_of_lt (add_le_add h1lo h2lo) hlt1,
    add_lt_add_of_le_of_lt (add_le_add h1hi h2hi) hlt2⟩

/-- Joint non-vacuity and strict separation witness for the elliptic Sombor corona bounds on the
connected non-regular graph `P₃` with `K₂`. -/
theorem ellipticSomborIndex_corona_strict_witness :
    let G₁ := SimpleGraph.pathGraph 3
    let G₂ : SimpleGraph (Fin 2) := ⊤
    G₁.Connected ∧ G₂.Connected ∧
      2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card (Fin 2)) ^ 2 +
        2 * Real.sqrt 2 * (Fintype.card (Fin 3) : ℝ) * (#G₂.edgeFinset : ℝ) *
          ((G₂.minDegree : ℝ) + 1) ^ 2 +
        (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          ((G₁.minDegree : ℝ) + Fintype.card (Fin 2) + (G₂.minDegree : ℝ) + 1) *
          Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card (Fin 2)) ^ 2 +
            ((G₂.minDegree : ℝ) + 1) ^ 2) <
        ellipticSomborIndex (G₁.corona G₂) ∧
      ellipticSomborIndex (G₁.corona G₂) <
        2 * Real.sqrt 2 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card (Fin 2)) ^ 2 +
        2 * Real.sqrt 2 * (Fintype.card (Fin 3) : ℝ) * (#G₂.edgeFinset : ℝ) *
          ((G₂.maxDegree : ℝ) + 1) ^ 2 +
        (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          ((G₁.maxDegree : ℝ) + Fintype.card (Fin 2) + (G₂.maxDegree : ℝ) + 1) *
          Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card (Fin 2)) ^ 2 +
            ((G₂.maxDegree : ℝ) + 1) ^ 2) := by
  have hwlt : ellipticSomborWeight 3 2 < ellipticSomborWeight 4 2 := by
    rw [ellipticSomborWeight_def, ellipticSomborWeight_def]
    have h1 : (((3 : ℕ) : ℝ) + (2 : ℕ)) * Real.sqrt (((3 : ℕ) : ℝ) ^ 2 + (2 : ℕ) ^ 2) =
        5 * Real.sqrt 13 := by norm_num
    have h2 : (((4 : ℕ) : ℝ) + (2 : ℕ)) * Real.sqrt (((4 : ℕ) : ℝ) ^ 2 + (2 : ℕ) ^ 2) =
        6 * Real.sqrt 20 := by norm_num
    rw [h1, h2]
    have hsq : (5 * Real.sqrt 13) ^ 2 < (6 * Real.sqrt 20) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 13, Real.sqrt_nonneg 20]
  obtain ⟨hlt1, hlt2⟩ := corona_spoke_sum_strict_lt ellipticSomborWeight_comm
    ellipticSomborWeight_mono hwlt
  have hlt1' : (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
      ellipticSomborWeight ((SimpleGraph.pathGraph 3).minDegree + Fintype.card (Fin 2))
        ((⊤ : SimpleGraph (Fin 2)).minDegree + 1) <
      ∑ u : Fin 3, ∑ v : Fin 2,
        ellipticSomborWeight ((SimpleGraph.pathGraph 3).degree u + Fintype.card (Fin 2))
          ((⊤ : SimpleGraph (Fin 2)).degree v + 1) := by
    simpa [pathGraph3_minDegree, top_fin2_regular.minDegree_eq, Fintype.card_fin] using hlt1
  have hlt2' : ∑ u : Fin 3, ∑ v : Fin 2,
      ellipticSomborWeight ((SimpleGraph.pathGraph 3).degree u + Fintype.card (Fin 2))
        ((⊤ : SimpleGraph (Fin 2)).degree v + 1) <
      (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
        ellipticSomborWeight ((SimpleGraph.pathGraph 3).maxDegree + Fintype.card (Fin 2))
          ((⊤ : SimpleGraph (Fin 2)).maxDegree + 1) := by
    simpa [pathGraph3_maxDegree, top_fin2_regular.maxDegree_eq, Fintype.card_fin] using hlt2
  have hs := corona_edge_sum_strict (SimpleGraph.pathGraph 3) (⊤ : SimpleGraph (Fin 2))
    ellipticSomborWeight_comm ellipticSomborWeight_mono hlt1' hlt2'
  rw [← ellipticSomborIndex_def] at hs
  refine ⟨SimpleGraph.connected_pathGraph_add_one 2, SimpleGraph.connected_top, ?_, ?_⟩
  · simpa only [ellipticSomborWeight_self, ellipticSomborWeight_def, Nat.cast_add, Nat.cast_one,
      mul_assoc, mul_left_comm, mul_comm, add_assoc] using hs.1
  · simpa only [ellipticSomborWeight_self, ellipticSomborWeight_def, Nat.cast_add, Nat.cast_one,
      mul_assoc, mul_left_comm, mul_comm, add_assoc] using hs.2

/-- Joint non-vacuity and strict separation witness for the Euler Sombor corona bounds on the
connected non-regular graph `P₃` with `K₂`. -/
theorem eulerSomborIndex_corona_strict_witness :
    let G₁ := SimpleGraph.pathGraph 3
    let G₂ : SimpleGraph (Fin 2) := ⊤
    G₁.Connected ∧ G₂.Connected ∧
      Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.minDegree : ℝ) + Fintype.card (Fin 2)) +
        Real.sqrt 3 * (Fintype.card (Fin 3) : ℝ) * (#G₂.edgeFinset : ℝ) *
          ((G₂.minDegree : ℝ) + 1) +
        (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          Real.sqrt (((G₁.minDegree : ℝ) + Fintype.card (Fin 2)) ^ 2 +
            ((G₂.minDegree : ℝ) + 1) ^ 2 +
            ((G₁.minDegree : ℝ) + Fintype.card (Fin 2)) * ((G₂.minDegree : ℝ) + 1)) <
        eulerSomborIndex (G₁.corona G₂) ∧
      eulerSomborIndex (G₁.corona G₂) <
        Real.sqrt 3 * (#G₁.edgeFinset : ℝ) * ((G₁.maxDegree : ℝ) + Fintype.card (Fin 2)) +
        Real.sqrt 3 * (Fintype.card (Fin 3) : ℝ) * (#G₂.edgeFinset : ℝ) *
          ((G₂.maxDegree : ℝ) + 1) +
        (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          Real.sqrt (((G₁.maxDegree : ℝ) + Fintype.card (Fin 2)) ^ 2 +
            ((G₂.maxDegree : ℝ) + 1) ^ 2 +
            ((G₁.maxDegree : ℝ) + Fintype.card (Fin 2)) * ((G₂.maxDegree : ℝ) + 1)) := by
  have hwlt : eulerSomborWeight 3 2 < eulerSomborWeight 4 2 := by
    rw [eulerSomborWeight_def, eulerSomborWeight_def]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  obtain ⟨hlt1, hlt2⟩ := corona_spoke_sum_strict_lt eulerSomborWeight_comm
    eulerSomborWeight_mono hwlt
  have hlt1' : (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
      eulerSomborWeight ((SimpleGraph.pathGraph 3).minDegree + Fintype.card (Fin 2))
        ((⊤ : SimpleGraph (Fin 2)).minDegree + 1) <
      ∑ u : Fin 3, ∑ v : Fin 2,
        eulerSomborWeight ((SimpleGraph.pathGraph 3).degree u + Fintype.card (Fin 2))
          ((⊤ : SimpleGraph (Fin 2)).degree v + 1) := by
    simpa [pathGraph3_minDegree, top_fin2_regular.minDegree_eq, Fintype.card_fin] using hlt1
  have hlt2' : ∑ u : Fin 3, ∑ v : Fin 2,
      eulerSomborWeight ((SimpleGraph.pathGraph 3).degree u + Fintype.card (Fin 2))
        ((⊤ : SimpleGraph (Fin 2)).degree v + 1) <
      (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
        eulerSomborWeight ((SimpleGraph.pathGraph 3).maxDegree + Fintype.card (Fin 2))
          ((⊤ : SimpleGraph (Fin 2)).maxDegree + 1) := by
    simpa [pathGraph3_maxDegree, top_fin2_regular.maxDegree_eq, Fintype.card_fin] using hlt2
  have hs := corona_edge_sum_strict (SimpleGraph.pathGraph 3) (⊤ : SimpleGraph (Fin 2))
    eulerSomborWeight_comm eulerSomborWeight_mono hlt1' hlt2'
  rw [← eulerSomborIndex_def] at hs
  refine ⟨SimpleGraph.connected_pathGraph_add_one 2, SimpleGraph.connected_top, ?_, ?_⟩
  · simpa only [eulerSomborWeight_self, eulerSomborWeight_def, Nat.cast_add, Nat.cast_one,
      mul_assoc, mul_left_comm, mul_comm] using hs.1
  · simpa only [eulerSomborWeight_self, eulerSomborWeight_def, Nat.cast_add, Nat.cast_one,
      mul_assoc, mul_left_comm, mul_comm] using hs.2

end StrictWitnesses

end Papers.arxiv_2502_06277
