module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Linh Nguyen, Tuan K. Do,
   Tzu-Chieh Wei, Trung V. Phan, "Quantum Algorithm for Estimating Ollivier-Ricci Curvature",
   arXiv:2512.09822, https://arxiv.org/abs/2512.09822. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2512_09822.BalancedAlgorithm
public import Papers.arxiv_2512_09822.GeodesicAndTree
public import Papers.arxiv_2512_09822.InversionPower
public import Papers.arxiv_2512_09822.OptimalTransport

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples, Concrete Verification, and Joint Non-Vacuity Witnesses

This module provides:
1. **Counterexample #2** (`p3Graph`, `literal_kappa_ne_conditionNumber`): refutation on unit `P₃`
   of the literal condition-number formula `κ = min d_G(x_i,x_j)/d_G(x_k,x_q)` (`main.tex:213, 264`:
   `1/2 < 1` vs. true off-diagonal Eq. (3.1) condition number `16`).
2. **Counterexample #5** (`k4Graph`, `k4_minPosEigenvalue_ne_wasserstein`): refutation on unit `K₄`
   of recovering `W₁(x, y)` from the minimum positive eigenvalue of `Π D_P` when `W₁(x, y) = 0`
   (`main.tex:444, 527, 540`).
3. **Concrete `p = 3` Lemma 3.4 matrix verification** (`sumTensorDiagMatrix_fin3_eq`): matching
   Eqs. (3.18)–(3.23) (`main.tex:369-421`).
4. **Joint Non-Vacuity Witness #1** (`witnessTreeGraph`, `tree_quantum_wasserstein_nonvacuous`):
   5-vertex weighted tree (`p = 2, q = 1`, `W₁ = 8`, `κ(0, 1) = -3`) jointly inhabiting EVERY
   hypothesis of `tree_quantum_wasserstein_end_to_end`.
5. **Joint Non-Vacuity Witness #2** (`witnessBalancedGraph`,
   `balanced_quantum_wasserstein_nonvacuous`): 6-vertex weighted non-tree graph (`¬IsTree`,
   `p = q = 2`, `W₁ = 2 > 0`, `Δ_inv > 0`, non-eigenstate uniform `ψ₀` with `γ = 1/2`, `k_pm = 1`)
   jointly inhabiting EVERY hypothesis of `balanced_quantum_wasserstein_end_to_end`.

## Main definitions

* `p3Graph`, `k4Graph`, `witnessTreeGraph`, `witnessBalancedGraph`: concrete finite weighted
  graphs witnessing the counterexamples and non-vacuity theorems.

## Main results

* `literal_kappa_ne_conditionNumber`: Counterexample #2 (`main.tex:213, 264`).
* `k4_minPosEigenvalue_ne_wasserstein`: Counterexample #5 (`main.tex:444, 527, 540`).
* `sumTensorDiagMatrix_fin3_eq`: concrete `p = 3` Eq. (3.23) verification.
* `tree_quantum_wasserstein_nonvacuous`: joint non-vacuity of `tree_quantum_wasserstein_end_to_end`.
* `balanced_quantum_wasserstein_nonvacuous`: joint non-vacuity of
  `balanced_quantum_wasserstein_end_to_end`.
-/

public section

namespace Papers.arxiv_2512_09822

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open SimpleGraph Cslib.Quantum

/-! ### Private Shortest-Path Lower-Bound Helpers -/

private lemma le_vertexDist_of_le_weight {V : Type*} [Finite V] (W : WeightedGraph V)
    {c : ℝ} (hw : ∀ ⦃u v : V⦄, W.graph.Adj u v → c ≤ W.weight s(u, v))
    {u v : V} (hne : u ≠ v) : c ≤ vertexDist W.graph W.weight u v := by
  obtain ⟨p, -, hlen⟩ := exists_isPath_walkLength_eq_vertexDist
    (fun _ _ h ↦ W.weight_nonneg h) (W.connected u v)
  rw [← hlen]
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj p' =>
    rw [walkLength_cons]
    have hnn := walkLength_nonneg (G := W.graph) (w := W.weight)
      (fun _ _ h ↦ W.weight_nonneg h) p'
    linarith [hw hadj]

private lemma potential_le_walkLength {V : Type*} (W : WeightedGraph V)
    (φ : V → ℝ) (hφ : ∀ ⦃u v : V⦄, W.graph.Adj u v → φ v - φ u ≤ W.weight s(u, v))
    {u v : V} (p : W.graph.Walk u v) : φ v - φ u ≤ walkLength W.weight p := by
  induction p with
  | nil => simp
  | cons hadj p' ih =>
    rw [walkLength_cons]
    linarith [hφ hadj]

private lemma potential_le_vertexDist {V : Type*} [Finite V] (W : WeightedGraph V)
    (φ : V → ℝ) (hφ : ∀ ⦃u v : V⦄, W.graph.Adj u v → φ v - φ u ≤ W.weight s(u, v))
    (u v : V) : φ v - φ u ≤ vertexDist W.graph W.weight u v := by
  obtain ⟨p, -, hlen⟩ := exists_isPath_walkLength_eq_vertexDist
    (fun _ _ h ↦ W.weight_nonneg h) (W.connected u v)
  rw [← hlen]
  exact potential_le_walkLength W φ hφ p

/-! ### Part 1: Counterexample #2 on Unit `P₃` (`main.tex:213, 264`) -/

/-- Boolean adjacency predicate for the 3-vertex path `P₃` (`0 - 1 - 2`). -/
@[expose] def p3AdjBool (u v : Fin 3) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1)

/-- Simple graph `P₃` (`0 - 1 - 2`). -/
@[expose] def p3SimpleGraph : SimpleGraph (Fin 3) where
  Adj u v := p3AdjBool u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩

instance instDecidableRelP3SimpleGraph : DecidableRel p3SimpleGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (p3AdjBool a b = true))

theorem p3SimpleGraph_connected : p3SimpleGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin 3, p3SimpleGraph.Reachable 0 w from (h0 u).symm.trans (h0 v)
  intro w
  have h01 : p3SimpleGraph.Adj 0 1 := by decide
  have h12 : p3SimpleGraph.Adj 1 2 := by decide
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable

/-- Unit-weight 3-vertex path graph `P₃` (`0 - 1 - 2`, all edge weights `1`). -/
@[expose] def p3Graph : WeightedGraph (Fin 3) where
  graph := p3SimpleGraph
  weight := fun _ ↦ 1
  weight_pos := fun _ _ _ ↦ by norm_num
  connected := p3SimpleGraph_connected

instance instDecidableRelP3Graph : DecidableRel p3Graph.graph.Adj :=
  instDecidableRelP3SimpleGraph

/-- **Counterexample #2 (`main.tex:213, 264`)**: On unit-weight `P₃`, the literal off-diagonal
minimum ratio `min_{u ≠ v, w ≠ z} d_G(u,v) / d_G(w,z)` equals `1 / 2` (attained at `(0,1)` and
`(0,2)`), which is strictly less than `1` and unequal to the true off-diagonal condition number
`κ₄ = 16` of Eq. (3.1) (`geodesicFourthPowerMatrix p3Graph 16`). -/
theorem literal_kappa_ne_conditionNumber :
    vertexDist p3Graph.graph p3Graph.weight 0 1 = 1 ∧
    vertexDist p3Graph.graph p3Graph.weight 0 2 = 2 ∧
    vertexDist p3Graph.graph p3Graph.weight 0 1 /
      vertexDist p3Graph.graph p3Graph.weight 0 2 = 1 / 2 ∧
    (∀ u v : Fin 3, vertexDist p3Graph.graph p3Graph.weight u v ^ 4 ≤ 16) ∧
    (∀ u v : Fin 3, u ≠ v →
      (16 : ℝ)⁻¹ ≤ vertexDist p3Graph.graph p3Graph.weight u v ^ 4 / 16) ∧
    (1 / 2 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≠ 16 := by
  have h01_adj : p3Graph.graph.Adj 0 1 := by decide
  have h12_adj : p3Graph.graph.Adj 1 2 := by decide
  have hd01 : vertexDist p3Graph.graph p3Graph.weight 0 1 = 1 :=
    le_antisymm (vertexDist_adj_le (fun _ _ h ↦ p3Graph.weight_nonneg h) h01_adj)
      (le_vertexDist_of_le_weight p3Graph (fun _ _ _ ↦ le_rfl) (by decide))
  have hd12 : vertexDist p3Graph.graph p3Graph.weight 1 2 = 1 :=
    le_antisymm (vertexDist_adj_le (fun _ _ h ↦ p3Graph.weight_nonneg h) h12_adj)
      (le_vertexDist_of_le_weight p3Graph (fun _ _ _ ↦ le_rfl) (by decide))
  have hd02 : vertexDist p3Graph.graph p3Graph.weight 0 2 = 2 := by
    refine le_antisymm ?_ ?_
    · have hle := vertexDist_le (fun _ _ h ↦ p3Graph.weight_nonneg h)
        (Walk.cons h01_adj (Walk.cons h12_adj Walk.nil))
      rw [walkLength_cons, walkLength_cons, walkLength_nil] at hle
      change vertexDist p3Graph.graph p3Graph.weight 0 2 ≤ 1 + (1 + 0) at hle
      linarith
    · have hpot := potential_le_vertexDist p3Graph ![0, 1, 2] (fun u v h ↦ by
        fin_cases u <;> fin_cases v <;>
          first | exact absurd h (by decide) | (change _ ≤ (1 : ℝ); norm_num)) 0 2
      simpa using hpot
  have hhi : ∀ u v : Fin 3, vertexDist p3Graph.graph p3Graph.weight u v ^ 4 ≤ 16 := by
    intro u v
    have hnn : 0 ≤ vertexDist p3Graph.graph p3Graph.weight u v :=
      vertexDist_nonneg (fun _ _ h ↦ p3Graph.weight_nonneg h) u v
    have hd_le2 : vertexDist p3Graph.graph p3Graph.weight u v ≤ 2 := by
      fin_cases u <;> fin_cases v <;> dsimp
      · simp [vertexDist_self (fun _ _ h ↦ p3Graph.weight_nonneg h)]
      · linarith [hd01]
      · linarith [hd02]
      · rw [vertexDist_comm]; linarith [hd01]
      · simp [vertexDist_self (fun _ _ h ↦ p3Graph.weight_nonneg h)]
      · linarith [hd12]
      · rw [vertexDist_comm]; linarith [hd02]
      · rw [vertexDist_comm]; linarith [hd12]
      · simp [vertexDist_self (fun _ _ h ↦ p3Graph.weight_nonneg h)]
    have h4 : vertexDist p3Graph.graph p3Graph.weight u v ^ 4 ≤ 2 ^ 4 :=
      pow_le_pow_left₀ hnn hd_le2 4
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  have hlo : ∀ u v : Fin 3, u ≠ v →
      (16 : ℝ)⁻¹ ≤ vertexDist p3Graph.graph p3Graph.weight u v ^ 4 / 16 := by
    intro u v hne
    have h1 : 1 ≤ vertexDist p3Graph.graph p3Graph.weight u v :=
      le_vertexDist_of_le_weight p3Graph (fun _ _ _ ↦ le_rfl) hne
    have h4 : (1 : ℝ) ≤ vertexDist p3Graph.graph p3Graph.weight u v ^ 4 := by
      simpa using pow_le_pow_left₀ zero_le_one h1 4
    linarith
  refine ⟨hd01, hd02, ?_, hhi, hlo, by norm_num, by norm_num⟩
  rw [hd01, hd02]

/-! ### Part 2: Counterexample #5 on Unit `K₄` (`main.tex:444, 527, 540`) -/

/-- Complete simple graph `K₄` on `Fin 4`. -/
@[expose] def k4SimpleGraph : SimpleGraph (Fin 4) := ⊤

instance instDecidableRelK4SimpleGraph : DecidableRel k4SimpleGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b))

theorem k4SimpleGraph_connected : k4SimpleGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases h : u = v
  · subst h; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable h

/-- Unit-weight complete graph `K₄` on `Fin 4`. -/
@[expose] def k4Graph : WeightedGraph (Fin 4) where
  graph := k4SimpleGraph
  weight := fun _ ↦ 1
  weight_pos := fun _ _ _ ↦ by norm_num
  connected := k4SimpleGraph_connected

instance instDecidableRelK4Graph : DecidableRel k4Graph.graph.Adj :=
  instDecidableRelK4SimpleGraph

/-- Enumeration `{2, 3}` of `𝒩_0 \ {1}` in `K₄`. -/
def k4ExclX : Fin 2 ≃ exclNeighbors k4Graph.graph 0 1 where
  toFun
    | ⟨0, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩ => ⟨3, by decide⟩
  invFun u := if u.1 = 2 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv u := by
    rcases u with ⟨v, hv⟩
    fin_cases v <;> first | exact absurd hv (by decide) | rfl

/-- Enumeration `{2, 3}` of `𝒩_1 \ {0}` in `K₄`. -/
def k4ExclY : Fin 2 ≃ exclNeighbors k4Graph.graph 1 0 where
  toFun
    | ⟨0, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩ => ⟨3, by decide⟩
  invFun u := if u.1 = 2 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv u := by
    rcases u with ⟨v, hv⟩
    fin_cases v <;> first | exact absurd hv (by decide) | rfl

/-- **Counterexample #5 (`main.tex:444, 527, 540`)**: On unit-weight `K₄`, edge `(0, 1)` has
`p = q = 2`, common excluded neighbors `{2, 3}`, `W₁(0, 1) = 0`, and `γ(0, 1) = 1`.
Consequently, for every `β > 0`, the optimal permutation `f = id` has eigenvalue `0` (merged into
`ker(Π D_P)` with the non-injective indices), while EVERY positive eigenvalue of
`projectedSumMatrix k4Graph k4ExclX k4ExclY β` equals `(2 β)⁻¹ ≠ 0 = W₁(0, 1) / (2! β)`. -/
theorem k4_minPosEigenvalue_ne_wasserstein :
    edgeEarthMoverDist k4Graph 0 1 = 0 ∧
    ollivierRicci k4Graph 0 1 = 1 ∧
    ∀ β : ℝ, 0 < β →
      (∀ f : Fin 2 → Fin 2,
        projectedSumDiag k4Graph k4ExclX k4ExclY β f = 0 ∨
        projectedSumDiag k4Graph k4ExclX k4ExclY β f = (2 * β)⁻¹) ∧
      (∃ f : Fin 2 → Fin 2, projectedSumDiag k4Graph k4ExclX k4ExclY β f = (2 * β)⁻¹) ∧
      (2 * β)⁻¹ ≠ edgeEarthMoverDist k4Graph 0 1 / ((Nat.factorial 2 : ℝ) * β) := by
  have hd_ne : ∀ u v : Fin 4, u ≠ v → vertexDist k4Graph.graph k4Graph.weight u v = 1 :=
    fun u v hne ↦ le_antisymm
      (vertexDist_adj_le (fun _ _ h ↦ k4Graph.weight_nonneg h) hne)
      (le_vertexDist_of_le_weight k4Graph (fun _ _ _ ↦ le_rfl) hne)
  have hd_self : ∀ u : Fin 4, vertexDist k4Graph.graph k4Graph.weight u u = 0 :=
    fun u ↦ vertexDist_self (fun _ _ h ↦ k4Graph.weight_nonneg h) u
  have hW0 : edgeEarthMoverDist k4Graph 0 1 = 0 := by
    have : Nonempty (exclNeighbors k4Graph.graph 0 1) := ⟨k4ExclX 0⟩
    have : Nonempty (exclNeighbors k4Graph.graph 1 0) := ⟨k4ExclY 0⟩
    rw [edgeEarthMoverDist_eq_inf_perm k4Graph k4ExclX k4ExclY]
    refine le_antisymm ?_ ?_
    · have hle := Finset.inf'_le (s := Finset.univ)
        (f := fun π : Equiv.Perm (Fin 2) ↦
          ((2 : ℕ) : ℝ)⁻¹ *
            ∑ j : Fin 2, vertexDist k4Graph.graph k4Graph.weight (k4ExclX (π j)).1 (k4ExclY j).1)
        (Finset.mem_univ (1 : Equiv.Perm (Fin 2)))
      have h0 : ((2 : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin 2, vertexDist k4Graph.graph k4Graph.weight (k4ExclX j).1 (k4ExclY j).1 = 0 := by
        simp [Fin.sum_univ_two, k4ExclX, k4ExclY, hd_self]
      exact hle.trans (by simpa using h0.le)
    · rw [Finset.le_inf'_iff]
      intro π _
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
      exact vertexDist_nonneg (fun _ _ h ↦ k4Graph.weight_nonneg h) _ _
  have horc : ollivierRicci k4Graph 0 1 = 1 := by
    rw [ollivierRicci_eq_one_sub_div, hW0, zero_div, sub_zero]
  refine ⟨hW0, horc, fun β hβ ↦ ?_⟩
  have hswap_val : projectedSumDiag k4Graph k4ExclX k4ExclY β (Equiv.swap 0 1) = (2 * β)⁻¹ := by
    rw [projectedSumDiag_of_injective _ _ _ _ (Equiv.swap (0 : Fin 2) 1).injective]
    simp only [Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right, k4ExclX, k4ExclY,
      Equiv.coe_fn_mk, hd_ne 3 2 (by decide), hd_ne 2 3 (by decide)]
    have hfac : Nat.factorial 2 = 2 := by decide
    rw [hfac]; push_cast; field_simp [hβ.ne']; ring
  have hall : ∀ f : Fin 2 → Fin 2,
      projectedSumDiag k4Graph k4ExclX k4ExclY β f = 0 ∨
      projectedSumDiag k4Graph k4ExclX k4ExclY β f = (2 * β)⁻¹ := by
    intro f
    by_cases hf : Function.Injective f
    · have hne : f 0 ≠ f 1 := fun h ↦ absurd (hf h) (by decide)
      match h0_eq : f 0, h1_eq : f 1 with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (h0_eq.trans h1_eq.symm) hne
      | ⟨0, _⟩, ⟨1, _⟩ =>
        left
        rw [projectedSumDiag_of_injective _ _ _ _ hf]
        simp only [Fin.sum_univ_two, h0_eq, h1_eq, k4ExclX, k4ExclY, Equiv.coe_fn_mk, hd_self]
        ring
      | ⟨1, _⟩, ⟨0, _⟩ =>
        right
        rw [projectedSumDiag_of_injective _ _ _ _ hf]
        simp only [Fin.sum_univ_two, h0_eq, h1_eq, k4ExclX, k4ExclY, Equiv.coe_fn_mk,
          hd_ne 3 2 (by decide), hd_ne 2 3 (by decide)]
        have hfac : Nat.factorial 2 = 2 := by decide
        rw [hfac]; push_cast; field_simp [hβ.ne']; ring
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (h0_eq.trans h1_eq.symm) hne
    · left; exact projectedSumDiag_of_not_injective _ _ _ _ hf
  refine ⟨hall, ⟨Equiv.swap 0 1, hswap_val⟩, ?_⟩
  rw [hW0, zero_div]
  exact inv_ne_zero (by positivity)

/-! ### Part 3: Concrete `p = 3` Lemma 3.4 Matrix Verification (Eqs. (3.18)–(3.23)) -/

/-- Direct concrete verification of Eq. (3.23) (`main.tex:419-421`) for `p = 3`:
for any `3 × 3` distance matrix `d`, `sumTensorDiagMatrix d` is diagonal with `(f, f)` entry
`d (f 0) 0 + d (f 1) 1 + d (f 2) 2`. -/
theorem sumTensorDiagMatrix_fin3_eq (d : Fin 3 → Fin 3 → ℝ) (f g : Fin 3 → Fin 3) :
    sumTensorDiagMatrix d f g =
      if f = g then ((d (f 0) 0 + d (f 1) 1 + d (f 2) 2 : ℝ) : ℂ) else 0 := by
  rw [sumTensorDiagMatrix_eq_diagonal]
  by_cases hfg : f = g
  · subst hfg
    simp [Fin.sum_univ_three, add_assoc]
  · simp [hfg]

/-! ### Part 4: Joint Non-Vacuity Witness #1 (Tree Algorithm, Theorem 2.1 Part 1) -/

/-- Boolean adjacency predicate for the 5-vertex witness tree (`0-1, 0-2, 0-3, 1-4`). -/
@[expose] def treeAdjBool (u v : Fin 5) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 0 && v == 3) || (u == 3 && v == 0) ||
  (u == 1 && v == 4) || (u == 4 && v == 1)

/-- Underlying 5-vertex tree simple graph. -/
@[expose] def witnessTreeSimpleGraph : SimpleGraph (Fin 5) where
  Adj u v := treeAdjBool u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩

instance instDecidableRelWitnessTreeSimple : DecidableRel witnessTreeSimpleGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (treeAdjBool a b = true))

theorem witnessTreeSimpleGraph_connected : witnessTreeSimpleGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin 5, witnessTreeSimpleGraph.Reachable 0 w from (h0 u).symm.trans (h0 v)
  intro w
  have h01 : witnessTreeSimpleGraph.Adj 0 1 := by decide
  have h02 : witnessTreeSimpleGraph.Adj 0 2 := by decide
  have h03 : witnessTreeSimpleGraph.Adj 0 3 := by decide
  have h14 : witnessTreeSimpleGraph.Adj 1 4 := by decide
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h02.reachable
  · exact h03.reachable
  · exact h01.reachable.trans h14.reachable

/-- Symmetric edge-weight function on `witnessTreeGraph`. -/
@[expose] def witnessTreeWeightFn (u v : Fin 5) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 2
  else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1
  else if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then 3
  else if (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) then 4
  else 1

theorem witnessTreeWeightFn_symm (u v : Fin 5) :
    witnessTreeWeightFn u v = witnessTreeWeightFn v u := by
  fin_cases u <;> fin_cases v <;> simp [witnessTreeWeightFn]

/-- Concrete 5-vertex weighted tree (`0-1` wt `2`, `0-2` wt `1`, `0-3` wt `3`, `1-4` wt `4`)
with asymmetric neighborhoods `𝒩_0 \ {1} = {2, 3}` (`p = 2`) and `𝒩_1 \ {0} = {4}` (`q = 1`). -/
@[expose] def witnessTreeGraph : WeightedGraph (Fin 5) where
  graph := witnessTreeSimpleGraph
  weight := Sym2.lift ⟨witnessTreeWeightFn, witnessTreeWeightFn_symm⟩
  weight_pos := fun u v _ ↦ by
    change 0 < witnessTreeWeightFn u v
    fin_cases u <;> fin_cases v <;> simp [witnessTreeWeightFn]
  connected := witnessTreeSimpleGraph_connected

instance instDecidableRelWitnessTreeGraph : DecidableRel witnessTreeGraph.graph.Adj :=
  instDecidableRelWitnessTreeSimple

theorem witnessTreeGraph_isTree : witnessTreeGraph.graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨witnessTreeSimpleGraph_connected, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard : Fintype.card witnessTreeGraph.graph.edgeSet = 4 := by
    have heq : Fintype.card witnessTreeGraph.graph.edgeSet =
        witnessTreeGraph.graph.edgeFinset.card := by
      rw [← Set.toFinset_card]; rfl
    rw [heq]; decide
  omega

/-- Exact classical values on `witnessTreeGraph`: `W₁(0, 1) = 8` and `γ(0, 1) = -3`. -/
theorem witnessTreeGraph_values :
    edgeEarthMoverDist witnessTreeGraph 0 1 = 8 ∧
    ollivierRicci witnessTreeGraph 0 1 = -3 := by
  have : Nonempty (exclNeighbors witnessTreeGraph.graph 0 1) := ⟨⟨2, by decide⟩⟩
  have : Nonempty (exclNeighbors witnessTreeGraph.graph 1 0) := ⟨⟨4, by decide⟩⟩
  have hT := witnessTreeGraph_isTree
  have h01 : witnessTreeGraph.graph.Adj 0 1 := by decide
  have h02 : witnessTreeGraph.graph.Adj 0 2 := by decide
  have h03 : witnessTreeGraph.graph.Adj 0 3 := by decide
  have h14 : witnessTreeGraph.graph.Adj 1 4 := by decide
  have hd01 : vertexDist witnessTreeGraph.graph witnessTreeGraph.weight 0 1 = 2 := by
    rw [vertexDist_eq_weight_of_isTree witnessTreeGraph hT h01]
    change witnessTreeWeightFn 0 1 = 2; simp [witnessTreeWeightFn]
  have hd20 : vertexDist witnessTreeGraph.graph witnessTreeGraph.weight 2 0 = 1 := by
    rw [vertexDist_eq_weight_of_isTree witnessTreeGraph hT h02.symm]
    change witnessTreeWeightFn 2 0 = 1; simp [witnessTreeWeightFn]
  have hd30 : vertexDist witnessTreeGraph.graph witnessTreeGraph.weight 3 0 = 3 := by
    rw [vertexDist_eq_weight_of_isTree witnessTreeGraph hT h03.symm]
    change witnessTreeWeightFn 3 0 = 3; simp [witnessTreeWeightFn]
  have hd14 : vertexDist witnessTreeGraph.graph witnessTreeGraph.weight 1 4 = 4 := by
    rw [vertexDist_eq_weight_of_isTree witnessTreeGraph hT h14]
    change witnessTreeWeightFn 1 4 = 4; simp [witnessTreeWeightFn]
  let eX : Fin 2 ≃ exclNeighbors witnessTreeGraph.graph 0 1 :=
    { toFun
        | ⟨0, _⟩ => ⟨2, by decide⟩
        | ⟨1, _⟩ => ⟨3, by decide⟩
      invFun := fun u ↦ if u.1 = 2 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        fin_cases v <;> first | exact absurd hv (by decide) | rfl }
  let eY : Fin 1 ≃ exclNeighbors witnessTreeGraph.graph 1 0 :=
    { toFun := fun _ ↦ ⟨4, by decide⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        fin_cases v <;> first | exact absurd hv (by decide) | rfl }
  have hW : edgeEarthMoverDist witnessTreeGraph 0 1 = 8 := by
    rw [edgeEarthMoverDist_isTree witnessTreeGraph hT h01]
    rw [Fintype.card_congr eX.symm, Fintype.card_congr eY.symm,
      ← Equiv.sum_comp eX, ← Equiv.sum_comp eY]
    simp only [Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_one, eX, eY, Equiv.coe_fn_mk,
      hd20, hd30, hd01, hd14]
    norm_num
  refine ⟨hW, ?_⟩
  rw [ollivierRicci_eq_one_sub_div, hW, hd01]; norm_num

/-- **Joint Non-Vacuity Witness #1 (Theorem 2.1 Part 1)**: Every hypothesis of
`tree_quantum_wasserstein_end_to_end` is jointly inhabited on the non-degenerate 5-vertex weighted
tree `witnessTreeGraph` (`p = 2, q = 1`, `α_s = κ₄ = 12⁴`, `ε = 1`, `ε₀ = 0`, `U₄` the exact
Eq. (3.1) diagonal dilation), certifying recovery of `W₁(0, 1) = 8` to error `≤ 1`. -/
theorem tree_quantum_wasserstein_nonvacuous :
    let α_s : ℝ := (12 : ℝ) ^ 4
    let κ₄ : ℝ := (12 : ℝ) ^ 4
    let ε : ℝ := 1
    let U₄ := geodesicFourthPowerBlockEncoding witnessTreeGraph α_s
    let ε_d := ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))
    let a_d := ((0 : Fin 2), ((0 : Fin 2),
      ((0 : Fin (2 * posPowerM κ₄ ε_d + 1)), ((0 : Fin 2), (0 : Fin 2)))))
    let U_d := geodesicDistBlockEncoding (0 : Fin 2) κ₄ ε_d U₄
    let r_x := Complex.re (inner ℂ
      (tensorState (ket a_d) (treeNeighborState witnessTreeGraph.graph 0 1))
      (matCLM U_d (tensorState (ket a_d) (treeNeighborState witnessTreeGraph.graph 0 1))))
    let r_y := Complex.re (inner ℂ
      (tensorState (ket a_d) (treeNeighborState witnessTreeGraph.graph 1 0))
      (matCLM U_d (tensorState (ket a_d) (treeNeighborState witnessTreeGraph.graph 1 0))))
    let r_xy := Complex.re (inner ℂ
      (tensorState (ket a_d) (ket ((0 : Fin 5), (1 : Fin 5))))
      (matCLM U_d (tensorState (ket a_d) (ket ((0 : Fin 5), (1 : Fin 5))))))
    |(2 * α_s ^ (1 / 4 : ℝ)) * (r_x + r_y + r_xy) - 8| ≤ 1 := by
  intro α_s κ₄ ε U₄ ε_d a_d U_d r_x r_y r_xy
  have : Nonempty (exclNeighbors witnessTreeGraph.graph 0 1) := ⟨⟨2, by decide⟩⟩
  have : Nonempty (exclNeighbors witnessTreeGraph.graph 1 0) := ⟨⟨4, by decide⟩⟩
  have hT := witnessTreeGraph_isTree
  have h01 : witnessTreeGraph.graph.Adj 0 1 := by decide
  have h02 : witnessTreeGraph.graph.Adj 0 2 := by decide
  have h03 : witnessTreeGraph.graph.Adj 0 3 := by decide
  have h14 : witnessTreeGraph.graph.Adj 1 4 := by decide
  have hα : 0 < α_s := by positivity
  have hκ₄ : 1 ≤ κ₄ := by norm_num [κ₄]
  have hd0 : ∀ v : Fin 5, vertexDist witnessTreeGraph.graph witnessTreeGraph.weight 0 v ≤ 6 := by
    intro v
    fin_cases v <;> dsimp
    · simp [vertexDist_self (fun _ _ h ↦ witnessTreeGraph.weight_nonneg h)]
    · rw [vertexDist_eq_weight_of_isTree witnessTreeGraph hT h01]
      change witnessTreeWeightFn 0 1 ≤ 6; simp [witnessTreeWeightFn]; norm_num
    · rw [vertexDist_eq_weight_of_isTree witnessTreeGraph hT h02]
      change witnessTreeWeightFn 0 2 ≤ 6; simp [witnessTreeWeightFn]
    · rw [vertexDist_eq_weight_of_isTree witnessTreeGraph hT h03]
      change witnessTreeWeightFn 0 3 ≤ 6; simp [witnessTreeWeightFn]; norm_num
    · have hle := vertexDist_le (fun _ _ h ↦ witnessTreeGraph.weight_nonneg h)
        (Walk.cons h01 (Walk.cons h14 Walk.nil))
      rw [walkLength_cons, walkLength_cons, walkLength_nil] at hle
      have hw1 : witnessTreeGraph.weight s(0, 1) = 2 := by
        change witnessTreeWeightFn 0 1 = 2; simp [witnessTreeWeightFn]
      have hw2 : witnessTreeGraph.weight s(1, 4) = 4 := by
        change witnessTreeWeightFn 1 4 = 4; simp [witnessTreeWeightFn]
      linarith
  have hbound_hi : ∀ u v : Fin 5,
      vertexDist witnessTreeGraph.graph witnessTreeGraph.weight u v ^ 4 ≤ α_s := by
    intro u v
    have hnn := vertexDist_nonneg (fun _ _ h ↦ witnessTreeGraph.weight_nonneg h) u v
    have htri := vertexDist_triangle (fun _ _ h ↦ witnessTreeGraph.weight_nonneg h)
      (witnessTreeGraph.connected u 0) (witnessTreeGraph.connected 0 v)
    rw [vertexDist_comm u 0] at htri
    have hle : vertexDist witnessTreeGraph.graph witnessTreeGraph.weight u v ≤ 12 := by
      linarith [hd0 u, hd0 v]
    exact pow_le_pow_left₀ hnn hle 4
  have hbound_lo : ∀ u v : Fin 5, u ≠ v →
      κ₄⁻¹ ≤ vertexDist witnessTreeGraph.graph witnessTreeGraph.weight u v ^ 4 / α_s := by
    intro u v hne
    have h1 : 1 ≤ vertexDist witnessTreeGraph.graph witnessTreeGraph.weight u v :=
      le_vertexDist_of_le_weight witnessTreeGraph (fun a b _ ↦ by
        change 1 ≤ witnessTreeWeightFn a b
        fin_cases a <;> fin_cases b <;> simp [witnessTreeWeightFn]) hne
    have h4 : (1 : ℝ) ≤ vertexDist witnessTreeGraph.graph witnessTreeGraph.weight u v ^ 4 := by
      simpa using pow_le_pow_left₀ zero_le_one h1 4
    have hdiv : (1 : ℝ) / α_s ≤
        vertexDist witnessTreeGraph.graph witnessTreeGraph.weight u v ^ 4 / α_s :=
      div_le_div_of_nonneg_right h4 hα.le
    simpa [κ₄, α_s, one_div] using hdiv
  have hU₄ := (isExactBlockEncoding_geodesicFourthPower witnessTreeGraph hα hbound_hi).toApprox
  have hβ_val : 2 * α_s ^ (1 / 4 : ℝ) = 24 := by
    have hpow : ((12 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 12 := by
      rw [← Real.rpow_natCast (12 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    simp only [α_s, hpow]; norm_num
  have hε_small : ε_d ≤ 1 := by simp only [ε_d, ε, hβ_val]; norm_num
  have hε₀ : 6 * (posPowerM κ₄ ε_d : ℝ) * Real.sqrt 0 ≤ ε_d / 2 := by
    simp only [Real.sqrt_zero, mul_zero]; positivity
  have hres := tree_quantum_wasserstein_end_to_end witnessTreeGraph hT h01 hα hκ₄
    (by norm_num : (0 : ℝ) < ε) hbound_hi hbound_lo hU₄ hε_small hε₀
    (by rw [sub_self, abs_zero]; positivity)
    (by rw [sub_self, abs_zero]; positivity)
    (by rw [sub_self, abs_zero]; positivity)
  rwa [witnessTreeGraph_values.1] at hres

/-! ### Part 5: Joint Non-Vacuity Witness #2 (Balanced `p = q` Non-Tree, Theorem 2.1 Part 2) -/

/-- Boolean adjacency predicate for the 6-vertex non-tree witness graph. -/
@[expose] def balAdjBool (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 0 && v == 3) || (u == 3 && v == 0) ||
  (u == 1 && v == 4) || (u == 4 && v == 1) ||
  (u == 1 && v == 5) || (u == 5 && v == 1) ||
  (u == 2 && v == 4) || (u == 4 && v == 2) ||
  (u == 3 && v == 5) || (u == 5 && v == 3)

/-- Underlying 6-vertex non-tree simple graph containing the 4-cycle `0-2-4-1-0`. -/
@[expose] def witnessBalancedSimpleGraph : SimpleGraph (Fin 6) where
  Adj u v := balAdjBool u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩

instance instDecidableRelWitnessBalSimple :
    DecidableRel witnessBalancedSimpleGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (balAdjBool a b = true))

theorem witnessBalancedSimpleGraph_connected : witnessBalancedSimpleGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin 6, witnessBalancedSimpleGraph.Reachable 0 w from (h0 u).symm.trans (h0 v)
  intro w
  have h01 : witnessBalancedSimpleGraph.Adj 0 1 := by decide
  have h02 : witnessBalancedSimpleGraph.Adj 0 2 := by decide
  have h03 : witnessBalancedSimpleGraph.Adj 0 3 := by decide
  have h14 : witnessBalancedSimpleGraph.Adj 1 4 := by decide
  have h15 : witnessBalancedSimpleGraph.Adj 1 5 := by decide
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h02.reachable
  · exact h03.reachable
  · exact h01.reachable.trans h14.reachable
  · exact h01.reachable.trans h15.reachable

/-- Symmetric edge-weight function on `witnessBalancedGraph`. -/
@[expose] def witnessBalancedWeightFn (u v : Fin 6) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 2
  else if (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) then 3
  else 1

theorem witnessBalancedWeightFn_symm (u v : Fin 6) :
    witnessBalancedWeightFn u v = witnessBalancedWeightFn v u := by
  fin_cases u <;> fin_cases v <;> simp [witnessBalancedWeightFn]

/-- Concrete 6-vertex weighted non-tree graph (`0-1` wt `2`, `0-2, 0-3, 1-4, 1-5, 2-4` wt `1`,
`3-5` wt `3`) containing the 4-cycle `0-2-4-1-0`, with `p = q = 2`, `W₁(0, 1) = 2 > 0`, and
strict spectral gap `Δ_inv > 0`. -/
@[expose] def witnessBalancedGraph : WeightedGraph (Fin 6) where
  graph := witnessBalancedSimpleGraph
  weight := Sym2.lift ⟨witnessBalancedWeightFn, witnessBalancedWeightFn_symm⟩
  weight_pos := fun u v _ ↦ by
    change 0 < witnessBalancedWeightFn u v
    fin_cases u <;> fin_cases v <;> simp [witnessBalancedWeightFn]
  connected := witnessBalancedSimpleGraph_connected

instance instDecidableRelWitnessBalGraph : DecidableRel witnessBalancedGraph.graph.Adj :=
  instDecidableRelWitnessBalSimple

/-- `witnessBalancedGraph` is genuinely NOT a tree (it contains the 4-cycle `0-2-4-1-0`). -/
theorem witnessBalancedGraph_not_isTree : ¬witnessBalancedGraph.graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  intro ⟨_, hcard⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  have he : Fintype.card witnessBalancedGraph.graph.edgeSet = 7 := by
    have heq : Fintype.card witnessBalancedGraph.graph.edgeSet =
        witnessBalancedGraph.graph.edgeFinset.card := by
      rw [← Set.toFinset_card]; rfl
    rw [heq]; decide
  omega

/-- Enumeration `{2, 3}` of `𝒩_0 \ {1}` in `witnessBalancedGraph`. -/
def balExclX : Fin 2 ≃ exclNeighbors witnessBalancedGraph.graph 0 1 where
  toFun
    | ⟨0, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩ => ⟨3, by decide⟩
  invFun u := if u.1 = 2 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv u := by
    rcases u with ⟨v, hv⟩
    fin_cases v <;> first | exact absurd hv (by decide) | rfl

/-- Enumeration `{4, 5}` of `𝒩_1 \ {0}` in `witnessBalancedGraph`. -/
def balExclY : Fin 2 ≃ exclNeighbors witnessBalancedGraph.graph 1 0 where
  toFun
    | ⟨0, _⟩ => ⟨4, by decide⟩
    | ⟨1, _⟩ => ⟨5, by decide⟩
  invFun u := if u.1 = 4 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv u := by
    rcases u with ⟨v, hv⟩
    fin_cases v <;> first | exact absurd hv (by decide) | rfl

private theorem witnessBalancedGraph_pairDists :
    vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight 2 4 = 1 ∧
    vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight 2 5 = 3 ∧
    vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight 3 4 = 3 ∧
    vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight 3 5 = 3 := by
  have h02 : witnessBalancedGraph.graph.Adj 0 2 := by decide
  have h03 : witnessBalancedGraph.graph.Adj 0 3 := by decide
  have h14 : witnessBalancedGraph.graph.Adj 1 4 := by decide
  have h15 : witnessBalancedGraph.graph.Adj 1 5 := by decide
  have h24 : witnessBalancedGraph.graph.Adj 2 4 := by decide
  have h35 : witnessBalancedGraph.graph.Adj 3 5 := by decide
  have hw_check2 : ∀ ⦃u v : Fin 6⦄, witnessBalancedGraph.graph.Adj u v →
      (![1, 2, 0, 2, 1, 3] : Fin 6 → ℝ) v - (![1, 2, 0, 2, 1, 3] : Fin 6 → ℝ) u ≤
        witnessBalancedGraph.weight s(u, v) := by
    intro u v h
    change _ ≤ witnessBalancedWeightFn u v
    fin_cases u <;> fin_cases v <;>
      first | exact absurd h (by decide) | (dsimp [witnessBalancedWeightFn]; norm_num)
  have hw_check3 : ∀ ⦃u v : Fin 6⦄, witnessBalancedGraph.graph.Adj u v →
      (![1, 3, 2, 0, 3, 3] : Fin 6 → ℝ) v - (![1, 3, 2, 0, 3, 3] : Fin 6 → ℝ) u ≤
        witnessBalancedGraph.weight s(u, v) := by
    intro u v h
    change _ ≤ witnessBalancedWeightFn u v
    fin_cases u <;> fin_cases v <;>
      first | exact absurd h (by decide) | (dsimp [witnessBalancedWeightFn]; norm_num)
  have hd24 : vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight 2 4 = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := vertexDist_adj_le (fun _ _ h ↦ witnessBalancedGraph.weight_nonneg h) h24
      change _ ≤ witnessBalancedWeightFn 2 4 at hle
      simpa [witnessBalancedWeightFn] using hle
    · simpa using potential_le_vertexDist witnessBalancedGraph ![1, 2, 0, 2, 1, 3] hw_check2 2 4
  have hd25 : vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight 2 5 = 3 := by
    refine le_antisymm ?_ ?_
    · have hle := vertexDist_le (fun _ _ h ↦ witnessBalancedGraph.weight_nonneg h)
        (Walk.cons h24 (Walk.cons h14.symm (Walk.cons h15 Walk.nil)))
      rw [walkLength_cons, walkLength_cons, walkLength_cons, walkLength_nil] at hle
      have h1 : witnessBalancedGraph.weight s(2, 4) = 1 := by
        change witnessBalancedWeightFn 2 4 = 1; simp [witnessBalancedWeightFn]
      have h2 : witnessBalancedGraph.weight s(4, 1) = 1 := by
        change witnessBalancedWeightFn 4 1 = 1; simp [witnessBalancedWeightFn]
      have h3 : witnessBalancedGraph.weight s(1, 5) = 1 := by
        change witnessBalancedWeightFn 1 5 = 1; simp [witnessBalancedWeightFn]
      linarith
    · simpa using potential_le_vertexDist witnessBalancedGraph ![1, 2, 0, 2, 1, 3] hw_check2 2 5
  have hd34 : vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight 3 4 = 3 := by
    refine le_antisymm ?_ ?_
    · have hle := vertexDist_le (fun _ _ h ↦ witnessBalancedGraph.weight_nonneg h)
        (Walk.cons h03.symm (Walk.cons h02 (Walk.cons h24 Walk.nil)))
      rw [walkLength_cons, walkLength_cons, walkLength_cons, walkLength_nil] at hle
      have h1 : witnessBalancedGraph.weight s(3, 0) = 1 := by
        change witnessBalancedWeightFn 3 0 = 1; simp [witnessBalancedWeightFn]
      have h2 : witnessBalancedGraph.weight s(0, 2) = 1 := by
        change witnessBalancedWeightFn 0 2 = 1; simp [witnessBalancedWeightFn]
      have h3 : witnessBalancedGraph.weight s(2, 4) = 1 := by
        change witnessBalancedWeightFn 2 4 = 1; simp [witnessBalancedWeightFn]
      linarith
    · simpa using potential_le_vertexDist witnessBalancedGraph ![1, 3, 2, 0, 3, 3] hw_check3 3 4
  have hd35 : vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight 3 5 = 3 := by
    refine le_antisymm ?_ ?_
    · have hle := vertexDist_adj_le (fun _ _ h ↦ witnessBalancedGraph.weight_nonneg h) h35
      change _ ≤ witnessBalancedWeightFn 3 5 at hle
      simpa [witnessBalancedWeightFn] using hle
    · simpa using potential_le_vertexDist witnessBalancedGraph ![1, 3, 2, 0, 3, 3] hw_check3 3 5
  exact ⟨hd24, hd25, hd34, hd35⟩

/-- Exact Earth Mover distance on `witnessBalancedGraph`: `W₁(0, 1) = 2`. -/
theorem witnessBalancedGraph_earthMoverDist :
    edgeEarthMoverDist witnessBalancedGraph 0 1 = 2 := by
  have : Nonempty (exclNeighbors witnessBalancedGraph.graph 0 1) := ⟨balExclX 0⟩
  have : Nonempty (exclNeighbors witnessBalancedGraph.graph 1 0) := ⟨balExclY 0⟩
  obtain ⟨hd24, hd25, hd34, hd35⟩ := witnessBalancedGraph_pairDists
  rw [edgeEarthMoverDist_eq_inf_perm witnessBalancedGraph balExclX balExclY]
  refine le_antisymm ?_ ?_
  · have hle := Finset.inf'_le (s := Finset.univ)
      (f := fun π : Equiv.Perm (Fin 2) ↦
        ((2 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 2,
          vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight
            (balExclX (π j)).1 (balExclY j).1)
      (Finset.mem_univ (1 : Equiv.Perm (Fin 2)))
    have hval : ((2 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 2,
        vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight
          (balExclX j).1 (balExclY j).1 = 2 := by
      simp [Fin.sum_univ_two, balExclX, balExclY, hd24, hd35]; norm_num
    exact hle.trans (by simpa using hval.le)
  · rw [Finset.le_inf'_iff]
    intro π _
    have hne : π 0 ≠ π 1 := fun h ↦ absurd (π.injective h) (by decide)
    match h0 : π 0, h1 : π 1 with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (h0.trans h1.symm) hne
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp only [Fin.sum_univ_two, h0, h1, balExclX, balExclY, Equiv.coe_fn_mk, hd24, hd35]
      norm_num
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp only [Fin.sum_univ_two, h0, h1, balExclX, balExclY, Equiv.coe_fn_mk, hd25, hd34]
      norm_num
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (h0.trans h1.symm) hne

private lemma log_le_eight_mul_of_le_pow8 {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (h : x ≤ u ^ 8) :
    Real.log x ≤ 8 * u := by
  calc Real.log x ≤ Real.log (u ^ 8) := Real.log_le_log hx h
    _ = 8 * Real.log u := by rw [Real.log_pow]; norm_num
    _ ≤ 8 * (u - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) (by norm_num)
    _ ≤ 8 * u := by linarith

/-- **Joint Non-Vacuity Witness #2 (Theorem 2.1 Part 2)**: Every hypothesis of
`balanced_quantum_wasserstein_end_to_end` is jointly inhabited on the non-tree 6-vertex weighted
graph `witnessBalancedGraph` (`¬IsTree`, `p = q = 2`, `W₁(0, 1) = 2 > 0`, `α_s = κ₄ = 6⁴`,
`β = κ_A = 12`, `ε_inv = 2⁻¹²⁸`, `Δ_inv = (12 / (2 L)) / 3 > 0`, non-eigenstate uniform initial
state `ψ₀` with overlap `γ = 1 / 2`, `k_pm = 1`, `δ_meas = 0`), certifying both the scaled CKS
pseudoinverse block encoding and the Rayleigh-quotient error bound. -/
theorem balanced_quantum_wasserstein_nonvacuous :
    let α_s : ℝ := (6 : ℝ) ^ 4
    let κ₄ : ℝ := (6 : ℝ) ^ 4
    let β : ℝ := 2 * α_s ^ (1 / 4 : ℝ)
    let κ_A : ℝ := (Nat.factorial 2 : ℝ) * β / edgeEarthMoverDist witnessBalancedGraph 0 1
    let ε_inv : ℝ := (2 : ℝ)⁻¹ ^ 128
    let m_inv : ℕ := cksParamM κ_A ε_inv
    let ε_d : ℝ := min 1 ((ε_inv / (6 * ((2 * m_inv + 1 : ℕ) : ℝ))) ^ 2)
    let L : ℝ := cksNorm (cksParamB κ_A ε_inv) m_inv
    let Δ_inv : ℝ := κ_A / (2 * L) / 3
    let ψ₀ : EuclideanSpace ℂ (Fin 2 → Fin 2) := WithLp.toLp 2 fun _ ↦ ((2 : ℝ)⁻¹ : ℂ)
    let U₄ := geodesicFourthPowerBlockEncoding witnessBalancedGraph α_s
    let a_inv := balancedInvAncZero (0 : Fin 2) (0 : Fin 6) (1 : Fin 6) κ₄ ε_d κ_A ε_inv
    let U_inv := balancedInvBlockEncoding (0 : Fin 2) κ₄ ε_d κ_A ε_inv balExclX balExclY U₄
    let r_odd := Complex.re (inner ℂ (tensorState (ket (powAncZero a_inv 3)) ψ₀)
      (matCLM (powBlockEncoding U_inv 3) (tensorState (ket (powAncZero a_inv 3)) ψ₀)))
    let r_even := Complex.re (inner ℂ (tensorState (ket (powAncZero a_inv 2)) ψ₀)
      (matCLM (powBlockEncoding U_inv 2) (tensorState (ket (powAncZero a_inv 2)) ψ₀)))
    ¬witnessBalancedGraph.graph.IsTree ∧
    0 < Δ_inv ∧
    |r_odd / r_even - 24 / (2 * L * 2)| ≤
      4 * Real.exp (-2 * Δ_inv) + 4 * (3 * (ε_inv / 2)) / ((1 / 4 : ℝ) * (12 / (2 * L)) ^ 2) := by
  intro α_s κ₄ β κ_A ε_inv m_inv ε_d L Δ_inv ψ₀ U₄ a_inv U_inv r_odd r_even
  have hα : 0 < α_s := by positivity
  have hκ₄ : 1 ≤ κ₄ := by norm_num [κ₄]
  have hW : edgeEarthMoverDist witnessBalancedGraph 0 1 = 2 :=
    witnessBalancedGraph_earthMoverDist
  have hWpos : 0 < edgeEarthMoverDist witnessBalancedGraph 0 1 := by rw [hW]; norm_num
  have hβ_val : β = 12 := by
    have hpow : ((6 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 6 := by
      rw [← Real.rpow_natCast (6 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    simp only [β, α_s, hpow]; norm_num
  have hκA_val : κ_A = 12 := by
    have hfac : Nat.factorial 2 = 2 := by decide
    simp only [κ_A, hfac, hβ_val, hW]; norm_num
  have hεi0 : 0 < ε_inv := by positivity
  have hεi1 : ε_inv ≤ 1 := by
    dsimp [ε_inv]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hεd0 : 0 < ε_d := by
    dsimp [ε_d]
    exact lt_min zero_lt_one (sq_pos_of_pos (by positivity))
  have hεd1 : ε_d ≤ 1 := min_le_left _ _
  have hL_pos : 0 < L :=
    lt_of_lt_of_le zero_lt_one (cksNorm_bounds (one_le_cksParamB κ_A ε_inv) m_inv).1
  have hΔ_pos : 0 < Δ_inv := by simp only [Δ_inv, hκA_val]; positivity
  -- Distance bounds on `witnessBalancedGraph`
  have hd0 : ∀ v : Fin 6,
      vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight 0 v ≤ 3 := by
    have h01 : witnessBalancedGraph.graph.Adj 0 1 := by decide
    have h02 : witnessBalancedGraph.graph.Adj 0 2 := by decide
    have h03 : witnessBalancedGraph.graph.Adj 0 3 := by decide
    have h15 : witnessBalancedGraph.graph.Adj 1 5 := by decide
    have h24 : witnessBalancedGraph.graph.Adj 2 4 := by decide
    intro v
    fin_cases v <;> dsimp
    · simp [vertexDist_self (fun _ _ h ↦ witnessBalancedGraph.weight_nonneg h)]
    · have hle := vertexDist_adj_le (fun _ _ h ↦ witnessBalancedGraph.weight_nonneg h) h01
      change _ ≤ witnessBalancedWeightFn 0 1 at hle; simp [witnessBalancedWeightFn] at hle; linarith
    · have hle := vertexDist_adj_le (fun _ _ h ↦ witnessBalancedGraph.weight_nonneg h) h02
      change _ ≤ witnessBalancedWeightFn 0 2 at hle; simp [witnessBalancedWeightFn] at hle; linarith
    · have hle := vertexDist_adj_le (fun _ _ h ↦ witnessBalancedGraph.weight_nonneg h) h03
      change _ ≤ witnessBalancedWeightFn 0 3 at hle; simp [witnessBalancedWeightFn] at hle; linarith
    · have hle := vertexDist_le (fun _ _ h ↦ witnessBalancedGraph.weight_nonneg h)
        (Walk.cons h02 (Walk.cons h24 Walk.nil))
      rw [walkLength_cons, walkLength_cons, walkLength_nil] at hle
      have h1 : witnessBalancedGraph.weight s(0, 2) = 1 := by
        change witnessBalancedWeightFn 0 2 = 1; simp [witnessBalancedWeightFn]
      have h2 : witnessBalancedGraph.weight s(2, 4) = 1 := by
        change witnessBalancedWeightFn 2 4 = 1; simp [witnessBalancedWeightFn]
      linarith
    · have hle := vertexDist_le (fun _ _ h ↦ witnessBalancedGraph.weight_nonneg h)
        (Walk.cons h01 (Walk.cons h15 Walk.nil))
      rw [walkLength_cons, walkLength_cons, walkLength_nil] at hle
      have h1 : witnessBalancedGraph.weight s(0, 1) = 2 := by
        change witnessBalancedWeightFn 0 1 = 2; simp [witnessBalancedWeightFn]
      have h2 : witnessBalancedGraph.weight s(1, 5) = 1 := by
        change witnessBalancedWeightFn 1 5 = 1; simp [witnessBalancedWeightFn]
      linarith
  have hbound_hi : ∀ u v : Fin 6,
      vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight u v ^ 4 ≤ α_s := by
    intro u v
    have hnn := vertexDist_nonneg (fun _ _ h ↦ witnessBalancedGraph.weight_nonneg h) u v
    have htri := vertexDist_triangle (fun _ _ h ↦ witnessBalancedGraph.weight_nonneg h)
      (witnessBalancedGraph.connected u 0) (witnessBalancedGraph.connected 0 v)
    rw [vertexDist_comm u 0] at htri
    exact pow_le_pow_left₀ hnn (by linarith [hd0 u, hd0 v]) 4
  have hbound_lo : ∀ u v : Fin 6, u ≠ v →
      κ₄⁻¹ ≤ vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight u v ^ 4 / α_s := by
    intro u v hne
    have h1 : 1 ≤ vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight u v :=
      le_vertexDist_of_le_weight witnessBalancedGraph (fun a b _ ↦ by
        change 1 ≤ witnessBalancedWeightFn a b
        fin_cases a <;> fin_cases b <;> simp [witnessBalancedWeightFn]) hne
    have h4 : (1 : ℝ) ≤
        vertexDist witnessBalancedGraph.graph witnessBalancedGraph.weight u v ^ 4 := by
      simpa using pow_le_pow_left₀ zero_le_one h1 4
    have hdiv := div_le_div_of_nonneg_right h4 hα.le
    simpa [κ₄, α_s, one_div] using hdiv
  have hU₄ := (isExactBlockEncoding_geodesicFourthPower witnessBalancedGraph hα hbound_hi).toApprox
  have hε₀ : 6 * (posPowerM κ₄ ε_d : ℝ) * Real.sqrt 0 ≤ ε_d / 2 := by
    simp only [Real.sqrt_zero, mul_zero]; positivity
  have hεd_inv : 3 * ((2 * m_inv + 1 : ℕ) : ℝ) * Real.sqrt ε_d ≤ ε_inv / 2 := by
    have hsq : Real.sqrt ε_d ≤ ε_inv / (6 * ((2 * m_inv + 1 : ℕ) : ℝ)) := by
      have hle : ε_d ≤ (ε_inv / (6 * ((2 * m_inv + 1 : ℕ) : ℝ))) ^ 2 := min_le_right _ _
      calc Real.sqrt ε_d ≤ Real.sqrt ((ε_inv / (6 * ((2 * m_inv + 1 : ℕ) : ℝ))) ^ 2) :=
            Real.sqrt_le_sqrt hle
        _ = ε_inv / (6 * ((2 * m_inv + 1 : ℕ) : ℝ)) := Real.sqrt_sq (by positivity)
    have hm_pos : (0 : ℝ) < ((2 * m_inv + 1 : ℕ) : ℝ) := by positivity
    calc 3 * ((2 * m_inv + 1 : ℕ) : ℝ) * Real.sqrt ε_d
        ≤ 3 * ((2 * m_inv + 1 : ℕ) : ℝ) * (ε_inv / (6 * ((2 * m_inv + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ε_inv / 2 := by field_simp [hm_pos.ne']; ring
  -- Spectral gap on `witnessBalancedGraph`
  obtain ⟨hd24, hd25, hd34, hd35⟩ := witnessBalancedGraph_pairDists
  have hdiag_vals : ∀ f : Fin 2 → Fin 2,
      projectedSumDiag witnessBalancedGraph balExclX balExclY β f =
        if f = id then 1 / 12
        else if f = Equiv.swap 0 1 then 1 / 8
        else 0 := by
    intro f
    have hfac : Nat.factorial 2 = 2 := by decide
    by_cases hf : Function.Injective f
    · have hne : f 0 ≠ f 1 := fun h ↦ absurd (hf h) (by decide)
      match h0 : f 0, h1 : f 1 with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (h0.trans h1.symm) hne
      | ⟨0, _⟩, ⟨1, _⟩ =>
        have hid : f = id := funext fun i ↦ by fin_cases i <;> simp [h0, h1]
        subst hid
        rw [projectedSumDiag_of_injective _ _ _ _ Function.injective_id]
        simp only [↓reduceIte, Fin.sum_univ_two, id_eq, balExclX, balExclY, Equiv.coe_fn_mk,
          hd24, hd35, hfac, hβ_val]
        norm_num
      | ⟨1, _⟩, ⟨0, _⟩ =>
        have hsw : f = Equiv.swap 0 1 := funext fun i ↦ by fin_cases i <;> simp [h0, h1]
        have hsw_ne : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ≠ id := fun h ↦ by
          have := congrFun h 0; simp at this
        subst hsw
        rw [projectedSumDiag_of_injective _ _ _ _ (Equiv.swap (0 : Fin 2) 1).injective]
        simp only [hsw_ne, ↓reduceIte, Fin.sum_univ_two, Equiv.swap_apply_left,
          Equiv.swap_apply_right, balExclX, balExclY, Equiv.coe_fn_mk, hd25, hd34, hfac, hβ_val]
        norm_num
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (h0.trans h1.symm) hne
    · have hne1 : f ≠ id := fun h ↦ hf (h ▸ Function.injective_id)
      have hne2 : f ≠ Equiv.swap 0 1 := fun h ↦ hf (h ▸ (Equiv.swap (0 : Fin 2) 1).injective)
      rw [projectedSumDiag_of_not_injective _ _ _ _ hf]
      simp [hne1, hne2]
  have hgap : ∀ f : Fin 2 → Fin 2,
      (if projectedSumDiag witnessBalancedGraph balExclX balExclY β f = 0 then 0
        else (2 * L * projectedSumDiag witnessBalancedGraph balExclX balExclY β f)⁻¹) =
        κ_A / (2 * L) ∨
      (if projectedSumDiag witnessBalancedGraph balExclX balExclY β f = 0 then 0
        else (2 * L * projectedSumDiag witnessBalancedGraph balExclX balExclY β f)⁻¹) ≤
        κ_A / (2 * L) - Δ_inv := by
    intro f
    rw [hdiag_vals f]
    by_cases h1 : f = id
    · left
      simp only [h1, ↓reduceIte, show (1 / 12 : ℝ) ≠ 0 by norm_num, hκA_val]
      field_simp [hL_pos.ne']
    · by_cases h2 : f = Equiv.swap 0 1
      · right
        simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte, show (1 / 8 : ℝ) ≠ 0 by norm_num, Δ_inv, hκA_val]
        have h1' : (2 * L * (1 / 8))⁻¹ = 4 / L := by field_simp [hL_pos.ne']; ring
        have h2' : 12 / (2 * L) - 12 / (2 * L) / 3 = 4 / L := by field_simp [hL_pos.ne']; ring
        linarith
      · right
        simp only [h1, h2, ↓reduceIte, Δ_inv, hκA_val]
        have h2' : 12 / (2 * L) - 12 / (2 * L) / 3 = 4 / L := by field_simp [hL_pos.ne']; ring
        rw [h2']; positivity
  -- Initial state `ψ₀` norm and overlap `γ = 1 / 2`
  have hψ₀ : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [ψ₀]
      norm_num
    nlinarith [norm_nonneg ψ₀]
  have hoverlap : (1 / 2 : ℝ) ^ 2 ≤
      ∑ f ∈ Finset.univ.filter (fun f ↦
          projectedSumDiag witnessBalancedGraph balExclX balExclY β f =
            edgeEarthMoverDist witnessBalancedGraph 0 1 / ((Nat.factorial 2 : ℝ) * β)),
        ‖ψ₀.ofLp f‖ ^ 2 := by
    have hmem : (id : Fin 2 → Fin 2) ∈ Finset.univ.filter (fun f ↦
        projectedSumDiag witnessBalancedGraph balExclX balExclY β f =
          edgeEarthMoverDist witnessBalancedGraph 0 1 / ((Nat.factorial 2 : ℝ) * β)) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hfac : Nat.factorial 2 = 2 := by decide
      rw [hdiag_vals id]
      simp only [↓reduceIte, hW, hfac, hβ_val]
      norm_num
    have hle := Finset.single_le_sum (f := fun f : Fin 2 → Fin 2 ↦ ‖ψ₀.ofLp f‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem
    have hval : ‖ψ₀.ofLp id‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      simp [ψ₀]
    linarith
  -- Upper bound on `L ≤ 2 ^ 28` for `hδ_half`
  have hL_ub : L ≤ (2 : ℝ) ^ 28 := by
    have hb_ge1 : (1 : ℝ) ≤ (cksParamB κ_A ε_inv : ℝ) :=
      Nat.one_le_cast.mpr (one_le_cksParamB κ_A ε_inv)
    have hlog1 : Real.log (4 * κ_A / ε_inv) ≤ (2 : ℝ) ^ 20 := by
      have hle : 4 * κ_A / ε_inv ≤ ((2 : ℝ) ^ 17) ^ 8 := by
        simp only [hκA_val, ε_inv]; norm_num
      have h := log_le_eight_mul_of_le_pow8 (by rw [hκA_val]; positivity) (by norm_num) hle
      linarith
    have hb_ub : (cksParamB κ_A ε_inv : ℝ) ≤ (2 : ℝ) ^ 28 := by
      have hb := cksParamB_le (κ := κ_A) (by rw [hκA_val]; norm_num) hεi0 hεi1
      rw [hκA_val] at hb
      have hmul : (12 : ℝ) ^ 2 * Real.log (4 * 12 / ε_inv) ≤ (12 : ℝ) ^ 2 * (2 : ℝ) ^ 20 := by
        rw [hκA_val] at hlog1
        exact mul_le_mul_of_nonneg_left hlog1 (by norm_num)
      rw [hκA_val]
      have hnum : (12 : ℝ) ^ 2 * (2 : ℝ) ^ 20 + 1 ≤ (2 : ℝ) ^ 28 := by norm_num
      exact hb.trans ((add_le_add hmul le_rfl).trans hnum)
    have hlog2 : Real.log (16 * (cksParamB κ_A ε_inv : ℝ) / ε_inv) ≤ (2 : ℝ) ^ 23 := by
      have hle : 16 * (cksParamB κ_A ε_inv : ℝ) / ε_inv ≤ ((2 : ℝ) ^ 20) ^ 8 := by
        calc 16 * (cksParamB κ_A ε_inv : ℝ) / ε_inv
            ≤ 16 * (2 : ℝ) ^ 28 / ε_inv :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb_ub (by norm_num)) hεi0.le
          _ ≤ ((2 : ℝ) ^ 20) ^ 8 := by simp only [ε_inv]; norm_num
      have h := log_le_eight_mul_of_le_pow8 (by positivity) (by norm_num) hle
      linarith
    have hprod : (cksParamB κ_A ε_inv : ℝ) *
        Real.log (16 * (cksParamB κ_A ε_inv : ℝ) / ε_inv) ≤ ((2 : ℝ) ^ 26) ^ 2 := by
      have hlog2_nn : 0 ≤ Real.log (16 * (cksParamB κ_A ε_inv : ℝ) / ε_inv) :=
        Real.log_nonneg (by rw [one_le_div hεi0]; linarith)
      calc (cksParamB κ_A ε_inv : ℝ) * Real.log (16 * (cksParamB κ_A ε_inv : ℝ) / ε_inv)
          ≤ (2 : ℝ) ^ 28 * (2 : ℝ) ^ 23 :=
            mul_le_mul hb_ub hlog2 hlog2_nn (by positivity)
        _ ≤ ((2 : ℝ) ^ 26) ^ 2 := by norm_num
    have hm_ub : (m_inv : ℝ) ≤ (2 : ℝ) ^ 26 + 1 := by
      have hm : (m_inv : ℝ) ≤
          Real.sqrt ((cksParamB κ_A ε_inv : ℝ) *
            Real.log (16 * (cksParamB κ_A ε_inv : ℝ) / ε_inv)) + 1 := cksParamM_le κ_A ε_inv
      have hsq : Real.sqrt ((cksParamB κ_A ε_inv : ℝ) *
          Real.log (16 * (cksParamB κ_A ε_inv : ℝ) / ε_inv)) ≤ (2 : ℝ) ^ 26 := by
        calc Real.sqrt _ ≤ Real.sqrt (((2 : ℝ) ^ 26) ^ 2) := Real.sqrt_le_sqrt hprod
          _ = (2 : ℝ) ^ 26 := Real.sqrt_sq (by positivity)
      linarith
    have hL2 := (cksNorm_bounds (one_le_cksParamB κ_A ε_inv) m_inv).2
    linarith [show 2 * ((2 : ℝ) ^ 26 + 1 + 1) ≤ (2 : ℝ) ^ 28 by norm_num]
  have hδ_half : ((2 * 1 + 1 : ℕ) : ℝ) * (ε_inv / 2) + 0 ≤
      (1 / 2 : ℝ) ^ 2 * (κ_A / (2 * L)) ^ (2 * 1) / 2 := by
    rw [hκA_val]
    have hden_ub : (2 * L) ^ 2 ≤ ((2 : ℝ) ^ 29) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hdiv_lb : (12 : ℝ) ^ 2 / ((2 : ℝ) ^ 29) ^ 2 ≤ (12 / (2 * L)) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ub
    have hrhs_lb : (1 / 2 : ℝ) ^ 2 * ((12 : ℝ) ^ 2 / ((2 : ℝ) ^ 29) ^ 2) / 2 ≤
        (1 / 2 : ℝ) ^ 2 * (12 / (2 * L)) ^ 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_lb (by norm_num)) (by norm_num)
    have hnum : ((2 * 1 + 1 : ℕ) : ℝ) * (ε_inv / 2) + 0 ≤
        (1 / 2 : ℝ) ^ 2 * (12 ^ 2 / ((2 : ℝ) ^ 29) ^ 2) / 2 := by
      simp only [ε_inv]; norm_num
    exact hnum.trans hrhs_lb
  have hres := (balanced_quantum_wasserstein_end_to_end witnessBalancedGraph balExclX balExclY
    (r_odd := r_odd) (r_even := r_even)
    hα hκ₄ hεd0 hεd1 hεi0 hεi1 hbound_hi hbound_lo hWpos hU₄ hε₀ hεd_inv hΔ_pos.le hgap hψ₀
    (by norm_num : (0 : ℝ) < 1 / 2) hoverlap 1 le_rfl
    (by change |r_odd - r_odd| ≤ 0; rw [sub_self, abs_zero])
    (by change |r_even - r_even| ≤ 0; rw [sub_self, abs_zero])
    hδ_half).2
  refine ⟨witnessBalancedGraph_not_isTree, hΔ_pos, ?_⟩
  have hfac : Nat.factorial 2 = 2 := by decide
  have hlhs : (Nat.factorial 2 : ℝ) * β / (2 * L * edgeEarthMoverDist witnessBalancedGraph 0 1) =
      24 / (2 * L * 2) := by
    rw [hfac, hβ_val, hW]; norm_num
  have hrhs1 : (1 / 2 : ℝ)⁻¹ ^ 2 * Real.exp (-2 * ((1 : ℕ) : ℝ) * Δ_inv) =
      4 * Real.exp (-2 * Δ_inv) := by norm_num
  have hrhs2 : 4 * (((2 * 1 + 1 : ℕ) : ℝ) * (ε_inv / 2) + 0) /
        ((1 / 2 : ℝ) ^ 2 * (κ_A / (2 * L)) ^ (2 * 1)) =
      4 * (3 * (ε_inv / 2)) / ((1 / 4 : ℝ) * (12 / (2 * L)) ^ 2) := by
    rw [hκA_val]; norm_num
  have hres' : |r_odd / r_even - (Nat.factorial 2 : ℝ) * β /
        (2 * L * edgeEarthMoverDist witnessBalancedGraph 0 1)| ≤
      (1 / 2 : ℝ)⁻¹ ^ 2 * Real.exp (-2 * ((1 : ℕ) : ℝ) * Δ_inv) +
        4 * (((2 * 1 + 1 : ℕ) : ℝ) * (ε_inv / 2) + 0) /
          ((1 / 2 : ℝ) ^ 2 * (κ_A / (2 * L)) ^ (2 * 1)) := hres
  rwa [hlhs, hrhs1, hrhs2] at hres'

end Papers.arxiv_2512_09822
