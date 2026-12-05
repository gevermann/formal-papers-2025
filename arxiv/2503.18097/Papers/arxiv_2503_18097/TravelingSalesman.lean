/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Blanco, Miguel A. Pozo, Justo
   Puerto, Alberto Torrejon, "Linear, nested, and quadratic ordered measures: Computation and
   incorporation into optimization problems", arXiv:2503.18097,
   https://arxiv.org/abs/2503.18097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2503_18097.NestedMeasures
public import Papers.arxiv_2503_18097.QuadraticMeasures

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordered Traveling Salesman Problem

Formalization of Section 6.2 (`\label{sec:6}`, `\label{fig:tsp0}`) of `arXiv:2503.18097`,
integrating `lMeasure`, `nestedMeasure`, `meanAD`, `qMeasure`, and `combinedQMeasure` into the
Dantzig–Fulkerson–Johnson (DFJ) directed traveling salesman polytope:

1. **DFJ tour characterization**: `IsTSPTourArcs`, `tspNodeCost`, classical total weight identity
   `tsp_sum_eq_card_mul_lMeasure_mean`, exact single-cycle 1-factor characterization
   `isTSPTourArcs_iff_exists_singleCycle_perm`, and Hamilton-cycle equivalence
   `exists_isTSPTourArcs_iff_hasDirectedHamiltonCycle` bridging to
   `Digraph.HasDirectedHamiltonCycle`.
2. **Single-level ordered TSP embeddings**: exact `IsLeast` reformulations for `l1Obj`, `l2Obj`,
   `l3RepairedObj`, `IsN1RepairedFeasible`, `IsN2RepairedFeasible`, `meanADSOS1Obj`, `q0Obj`,
   `qLinearizedObj`, `combinedQObj`, and `combinedQLinearizedObj` (`isLeast_tsp_*_iff`).
3. **Asymmetric 4-node digraph separation (`completeLooplessFin4`, `tspFin4Weights`)**: exact
   global `IsLeast` optima for `ℓ-mean` (`13 / 4` on `0→1→2→3→0`), `ℓ-max` (`5` on `0→2→3→1→0`),
   and `variance` (`3` on `0→2→3→1→0`), plus negative DFJ subtour witness
   `not_isTSPTourArcs_subtour_fin4`.

## Main declarations

- **DFJ TSP predicates & equivalences**: `IsTSPTourArcs`, `isTSPTourArcs_def`,
  `isTSPTourArcs_iff`, `tspNodeCost`, `tspNodeCost_def`, `tspNodeCost_apply`,
  `tsp_sum_eq_card_mul_lMeasure_mean`, `isTSPTourArcs_iff_exists_singleCycle_perm`,
  `exists_isTSPTourArcs_iff_hasDirectedHamiltonCycle`.
- **Single-level TSP embeddings**: `isLeast_tsp_l1_iff`, `isLeast_tsp_l2_iff`,
  `isLeast_tsp_l3Repaired_iff`, `isLeast_tsp_n1Repaired_iff`, `isLeast_tsp_n2Repaired_iff`,
  `isLeast_tsp_meanAD_n1_iff`, `isLeast_tsp_q0_iff`, `isLeast_tsp_qLinearized_iff`,
  `isLeast_tsp_combinedQ_iff`, `isLeast_tsp_combinedQLinearized_iff`.
- **Complete `Fin 4` digraph separation**: `completeLooplessFin4`, `completeLooplessFin4_adj`,
  `tspFin4Weights`, `tspFin4Weights_def`, `isLeast_tspFin4_lMean`, `isLeast_tspFin4_lMax`,
  `isLeast_tspFin4_qVariance`, `not_isTSPTourArcs_subtour_fin4`.
- **8-node Euclidean TSP instance (`\label{fig:tsp0}`, `imgs/graph_tsp.tex`)**:
  `tspPaperCoords`, `tspPaperGraph`, `tspPaperWeights`, `tspPaper_tours_feasible`,
  `tspPaper_criterion_separation`.

## Source correspondence

Formalized from Victor Blanco, Miguel A. Pozo, Justo Puerto, Alberto Torrejon,
*Linear, nested, and quadratic ordered measures: Computation and incorporation into optimization
problems* (`arXiv:2503.18097`), Section 6.2 (`\label{fig:tsp0}`, `\label{fig:tsp_solsL}`–
`\label{fig:tsp_solsQ}`), inside `namespace Papers.«arxiv-2503.18097»`.
-/

@[expose] public section

namespace Papers.arxiv_2503_18097

open Finset

/-! ### 1. Traveling Salesman Problem (`\label{sec:6}`, Section 6.2) -/

section TravelingSalesman

/-- Dantzig–Fulkerson–Johnson feasibility predicate for directed TSP tour arc variables
`z : Fin n → Fin n → ℝ` on a digraph `D : Digraph (Fin n)`. -/
def IsTSPTourArcs {n : ℕ} (D : Digraph (Fin n)) (z : Fin n → Fin n → ℝ) : Prop :=
  (∀ u v, Optimization.IsBinary (z u v)) ∧
    (∀ u v, z u v = 1 → D.Adj u v) ∧
    (∀ u, ∑ v : Fin n, z u v = 1) ∧
    (∀ v, ∑ u : Fin n, z u v = 1) ∧
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      ∑ u ∈ S, ∑ v ∈ S, z u v ≤ (S.card : ℝ) - 1)

theorem isTSPTourArcs_def {n : ℕ} (D : Digraph (Fin n)) (z : Fin n → Fin n → ℝ) :
    IsTSPTourArcs D z =
      ((∀ u v, Optimization.IsBinary (z u v)) ∧
        (∀ u v, z u v = 1 → D.Adj u v) ∧
        (∀ u, ∑ v : Fin n, z u v = 1) ∧
        (∀ v, ∑ u : Fin n, z u v = 1) ∧
        (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
          ∑ u ∈ S, ∑ v ∈ S, z u v ≤ (S.card : ℝ) - 1)) :=
  rfl

@[simp, grind =]
theorem isTSPTourArcs_iff {n : ℕ} (D : Digraph (Fin n)) (z : Fin n → Fin n → ℝ) :
    IsTSPTourArcs D z ↔
      (∀ u v, Optimization.IsBinary (z u v)) ∧
        (∀ u v, z u v = 1 → D.Adj u v) ∧
        (∀ u, ∑ v : Fin n, z u v = 1) ∧
        (∀ v, ∑ u : Fin n, z u v = 1) ∧
        (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
          ∑ u ∈ S, ∑ v ∈ S, z u v ≤ (S.card : ℝ) - 1) :=
  Iff.rfl

/-- Outgoing arc cost `x_v = ∑ u, w v u * z v u` induced by a TSP arc vector `z`
(Section 6.2). -/
def tspNodeCost {n : ℕ} (w z : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun v ↦ ∑ u : Fin n, w v u * z v u

theorem tspNodeCost_def {n : ℕ} (w z : Fin n → Fin n → ℝ) :
    tspNodeCost w z = fun v ↦ ∑ u : Fin n, w v u * z v u :=
  rfl

@[simp, grind =]
theorem tspNodeCost_apply {n : ℕ} (w z : Fin n → Fin n → ℝ) (v : Fin n) :
    tspNodeCost w z v = ∑ u : Fin n, w v u * z v u :=
  rfl

/-- Classical total TSP tour weight equals `n * lMeasure (tspNodeCost w z) (meanWeights n)`. -/
theorem tsp_sum_eq_card_mul_lMeasure_mean {n : ℕ} [NeZero n] (w z : Fin n → Fin n → ℝ) :
    ∑ v : Fin n, tspNodeCost w z v = (n : ℝ) * lMeasure (tspNodeCost w z) (meanWeights n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [lMeasure_meanWeights, mul_div_cancel₀ _ hn]

private lemma permCycleList_toFinset_eq_univ_of_length {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {v₀ : V} (hlen : (Digraph.permCycleList σ v₀).length = Fintype.card V) :
    (Digraph.permCycleList σ v₀).toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup (Digraph.permCycleList_nodup σ v₀), hlen]

/-- Equivalence between DFJ tour arc variables `IsTSPTourArcs D z` and single-cycle directed
1-factor permutations `σ : Equiv.Perm (Fin n)` (`n ≠ 0`). -/
theorem isTSPTourArcs_iff_exists_singleCycle_perm {n : ℕ} [NeZero n] (D : Digraph (Fin n))
    (z : Fin n → Fin n → ℝ) :
    IsTSPTourArcs D z ↔
      ∃ σ : Equiv.Perm (Fin n),
        D.IsOneFactor σ ∧ (Digraph.permCycleList σ 0).length = n ∧
          ∀ u v, z u v = if v = σ u then 1 else 0 := by
  constructor
  · intro ⟨hbin, hadj, hout, hin, hsub⟩
    obtain ⟨σ, hZ, -⟩ :=
      existsUnique_permMatrix_of_isBinary_sum_eq_one hbin hin hout
    have hz_eq : ∀ u v, z u v = if v = σ u then 1 else 0 := fun u v ↦ by
      have h := congrFun (congrFun hZ u) v
      simpa only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply, Matrix.of_apply,
        Pi.single_apply] using h
    have hone : D.IsOneFactor σ := by
      rw [Digraph.isOneFactor_iff]
      intro u
      exact hadj u (σ u) (by simp [hz_eq u (σ u)])
    let C : List (Fin n) := Digraph.permCycleList σ 0
    have hnd : C.Nodup := Digraph.permCycleList_nodup σ 0
    have hle : C.length ≤ n := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact (Finset.card_le_univ C.toFinset).trans_eq (Fintype.card_fin n)
    have hnot_lt : ¬ C.length < n := by
      intro hlt
      let S : Finset (Fin n) := C.toFinset
      have hSne : S.Nonempty := ⟨0, List.mem_toFinset.mpr
        ((Digraph.mem_permCycleList_iff_sameCycle σ 0 0).mpr .rfl)⟩
      have hSnu : S ≠ Finset.univ := fun hEq ↦ by
        have hcard : S.card = n := by rw [hEq, Finset.card_univ, Fintype.card_fin]
        rw [List.toFinset_card_of_nodup hnd] at hcard
        omega
      have hcut := hsub S hSne hSnu
      have hSsum : ∑ u ∈ S, ∑ v ∈ S, z u v = (S.card : ℝ) := by
        calc ∑ u ∈ S, ∑ v ∈ S, z u v
            = ∑ u ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun u hu ↦ by
              have hsc : σ.SameCycle 0 u :=
                (Digraph.mem_permCycleList_iff_sameCycle σ 0 u).mp (List.mem_toFinset.mp hu)
              have hsu : σ u ∈ S := List.mem_toFinset.mpr
                ((Digraph.mem_permCycleList_iff_sameCycle σ 0 (σ u)).mpr
                  (hsc.trans ⟨1, by simp⟩))
              simp only [hz_eq, Finset.sum_ite_eq', hsu, ↓reduceIte]
          _ = (S.card : ℝ) := by simp
      linarith
    exact ⟨σ, hone, le_antisymm hle (not_lt.mp hnot_lt), hz_eq⟩
  · rintro ⟨σ, hone, hlen, hz_eq⟩
    rw [Digraph.isOneFactor_iff] at hone
    refine ⟨fun u v ↦ ?_, fun u v h1 ↦ ?_, fun u ↦ ?_, fun v ↦ ?_, fun S hSne hSnu ↦ ?_⟩
    · rw [hz_eq]; exact Optimization.isBinary_ite _
    · rw [hz_eq] at h1
      split_ifs at h1 with h
      · exact h ▸ hone u
      · norm_num at h1
    · simp only [hz_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [hz_eq]
      have heq : ∀ u : Fin n, (if v = σ u then (1 : ℝ) else 0) =
          if u = σ⁻¹ v then 1 else 0 := fun u ↦ by
        simp only [eq_comm, Equiv.Perm.eq_inv_iff_eq]
      simp_rw [heq, Finset.sum_ite_eq']
      simp
    · by_cases hall : ∀ u ∈ S, σ u ∈ S
      · obtain ⟨u₀, hu₀⟩ := hSne
        have huniv : (Digraph.permCycleList σ 0).toFinset = Finset.univ :=
          permCycleList_toFinset_eq_univ_of_length (by simpa using hlen)
        have hiter : ∀ k : ℕ, (σ^[k]) u₀ ∈ S := fun k ↦ by
          induction k with
          | zero => exact hu₀
          | succ k ih => simpa only [Function.iterate_succ_apply'] using hall _ ih
        have hS_univ : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun w ↦ by
          have h0u : σ.SameCycle 0 u₀ := (Digraph.mem_permCycleList_iff_sameCycle σ 0 u₀).mp
            (List.mem_toFinset.mp (huniv ▸ Finset.mem_univ u₀))
          have h0w : σ.SameCycle 0 w := (Digraph.mem_permCycleList_iff_sameCycle σ 0 w).mp
            (List.mem_toFinset.mp (huniv ▸ Finset.mem_univ w))
          obtain ⟨k, hk⟩ := (h0u.symm.trans h0w).exists_nat_pow_eq
          have hk' : (σ^[k]) u₀ = w := by rwa [← Equiv.Perm.coe_pow]
          exact hk' ▸ hiter k
        exact absurd hS_univ hSnu
      · push Not at hall
        obtain ⟨u₀, hu₀, hnot⟩ := hall
        have hrow : ∀ u ∈ S, ∑ v ∈ S, z u v ≤ 1 := fun u _ ↦ by
          simp only [hz_eq, Finset.sum_ite_eq']; split_ifs <;> norm_num
        have hu₀0 : ∑ v ∈ S, z u₀ v = 0 := by simp [hz_eq, hnot]
        have hsplit := Finset.add_sum_erase S (fun u ↦ ∑ v ∈ S, z u v) hu₀
        have hrest : ∑ u ∈ S.erase u₀, ∑ v ∈ S, z u v ≤ ((S.erase u₀).card : ℝ) := by
          calc ∑ u ∈ S.erase u₀, ∑ v ∈ S, z u v
              ≤ ∑ _ ∈ S.erase u₀, (1 : ℝ) := Finset.sum_le_sum fun u hu ↦
                hrow u (Finset.mem_of_mem_erase hu)
            _ = ((S.erase u₀).card : ℝ) := by simp
        rw [Finset.card_erase_of_mem hu₀, Nat.cast_sub (Finset.card_pos.mpr ⟨u₀, hu₀⟩),
          Nat.cast_one] at hrest
        linarith

/-- A finite digraph on `Fin n` (`n ≠ 0`) admits a DFJ feasible tour vector if and only if it
admits a directed Hamilton cycle (`Digraph.HasDirectedHamiltonCycle`). -/
theorem exists_isTSPTourArcs_iff_hasDirectedHamiltonCycle {n : ℕ} [NeZero n]
    (D : Digraph (Fin n)) :
    (∃ z, IsTSPTourArcs D z) ↔ D.HasDirectedHamiltonCycle := by
  rw [← Digraph.exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨σ, hone, hlen, -⟩ := (isTSPTourArcs_iff_exists_singleCycle_perm D z).mp hz
    exact ⟨Digraph.permCycleList σ 0, hone.isDirectedCycle_permCycleList 0,
      by simpa using hlen⟩
  · rintro ⟨C, hC, hlen⟩
    have hcard : C.length = n := by simpa using hlen
    have hnd : C.Nodup := hC.nodup
    let e : ZMod n ≃ Fin n :=
      Equiv.ofBijective (fun t : ZMod n ↦ C[t.val]'(by have := t.val_lt; omega))
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun t₁ t₂ heq ↦ by
          have hidx : (⟨t₁.val, by have := t₁.val_lt; omega⟩ : Fin C.length) =
              ⟨t₂.val, by have := t₂.val_lt; omega⟩ :=
            (List.nodup_iff_injective_getElem.mp hnd) heq
          exact ZMod.val_injective n (Fin.mk.inj hidx), by simp⟩)
    let σ : Equiv.Perm (Fin n) := (e.symm.trans (Equiv.addRight (1 : ZMod n))).trans e
    have hσ_adj : ∀ v : Fin n, D.Adj v (σ v) := fun v ↦ by
      change D.Adj v (e (e.symm v + 1))
      let t := e.symm v
      have hv : v = e t := (e.apply_symm_apply v).symm
      rw [hv]
      simp only [Equiv.symm_apply_apply]
      change D.Adj (C[t.val]'(by have := t.val_lt; omega))
        (C[(t + 1).val]'(by have := (t + 1).val_lt; omega))
      by_cases hlast : t.val + 1 < n
      · have hval : (t + 1).val = t.val + 1 := by
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Nat.mod_eq_of_lt hlast]
        simpa [hval] using
          List.isChain_iff_getElem.mp hC.isChain t.val (by have := t.val_lt; omega)
      · have hteq : t.val = C.length - 1 := by have := t.val_lt; omega
        have hval : (t + 1).val = 0 := by
          have htlt := t.val_lt
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
            show t.val + 1 = n by omega, Nat.mod_self]
        have h1 : C[t.val]'(by have := t.val_lt; omega) = C.getLast hC.ne_nil := by
          rw [List.getLast_eq_getElem]; congr 1
        have h2 : C[(t + 1).val]'(by have := (t + 1).val_lt; omega) = C.head hC.ne_nil := by
          rw [List.head_eq_getElem_zero]; congr 1
        rw [h1, h2]; exact hC.adj_getLast_head
    have hσ_iter : ∀ k : ℕ, (σ^[k]) 0 = e (e.symm 0 + (k : ZMod n)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        change e (e.symm (e (e.symm 0 + (k : ZMod n))) + 1) = _
        rw [e.symm_apply_apply]; push_cast; rw [add_assoc]
    have hσ_len : (Digraph.permCycleList σ 0).length = n := by
      have hnd0 := Digraph.permCycleList_nodup σ 0
      have hle0 : (Digraph.permCycleList σ 0).length ≤ n := by
        rw [← List.toFinset_card_of_nodup hnd0]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have hge0 : n ≤ (Digraph.permCycleList σ 0).length := by
        rw [← List.toFinset_card_of_nodup hnd0]
        refine (Fintype.card_fin n).symm.trans_le ?_
        rw [← Finset.card_univ]
        refine Finset.card_le_card fun w _ ↦ List.mem_toFinset.mpr ?_
        rw [Digraph.mem_permCycleList_iff_sameCycle]
        let diff : ZMod n := e.symm w - e.symm 0
        refine ⟨(diff.val : ℤ), ?_⟩
        rw [zpow_natCast, Equiv.Perm.coe_pow, hσ_iter]
        simp [diff]
      exact le_antisymm hle0 hge0
    refine ⟨fun u v ↦ if v = σ u then 1 else 0,
      (isTSPTourArcs_iff_exists_singleCycle_perm D _).mpr
        ⟨σ, (Digraph.isOneFactor_iff.mpr hσ_adj), hσ_len, fun _ _ ↦ rfl⟩⟩

section TSPEmbeddings

variable {n : ℕ} (D : Digraph (Fin n)) (w : Fin n → Fin n → ℝ) (lam : Fin n → ℝ)
  (M : Matrix (Fin n) (Fin n) ℝ) (ρ : (Fin n → ℝ) → ℝ → ℝ) (μ : ℝ)

/-- Assignment LP (`l1Obj`) embedding of ordered TSP (`lMeasure`). -/
theorem isLeast_tsp_l1_iff :
    IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ r = lMeasure (tspNodeCost w z) lam} μ ↔
      IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ ∃ Z,
        IsOrderAssignment (tspNodeCost w z) Z ∧ r = l1Obj (tspNodeCost w z) lam Z} μ :=
  isLeast_embedded_measure_iff {z | IsTSPTourArcs D z} (tspNodeCost w) (fun x ↦ lMeasure x lam)
    IsOrderAssignment (fun x Z ↦ l1Obj x lam Z) (fun x ↦ isLeast_l1Obj x lam) μ

/-- `k`-sum LP (`l2Obj`) embedding of ordered TSP (`lMeasure`). -/
theorem isLeast_tsp_l2_iff :
    IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ r = lMeasure (tspNodeCost w z) lam} μ ↔
      IsLeast {r | ∃ z, IsTSPTourArcs D z ∧
        ∃ v : (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ),
          IsL2Feasible (tspNodeCost w z) lam v.1 v.2.1 v.2.2 ∧
            r = l2Obj (tspNodeCost w z) lam v.1 v.2.1 v.2.2} μ :=
  isLeast_embedded_measure_iff {z | IsTSPTourArcs D z} (tspNodeCost w) (fun x ↦ lMeasure x lam)
    (fun x (v : (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      IsL2Feasible x lam v.1 v.2.1 v.2.2)
    (fun x (v : (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      l2Obj x lam v.1 v.2.1 v.2.2)
    (fun x ↦ by
      rcases isLeast_l2Obj x lam with ⟨⟨t, u, d, hfeas, heq⟩, hlb⟩
      exact ⟨⟨(t, u, d), hfeas, heq⟩, fun _ ⟨v, hv, hr⟩ ↦ hlb ⟨v.1, v.2.1, v.2.2, hv, hr⟩⟩) μ

/-- Repaired quantile LP (`l3RepairedObj`) embedding of ordered TSP (`lMeasure`). -/
theorem isLeast_tsp_l3Repaired_iff :
    IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ r = lMeasure (tspNodeCost w z) lam} μ ↔
      IsLeast {r | ∃ z, IsTSPTourArcs D z ∧
        ∃ v : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → ℝ),
          IsL3RepairedFeasible (tspNodeCost w z) lam v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
            r = l3RepairedObj (tspNodeCost w z) lam v.1 v.2.1 v.2.2.1} μ :=
  isLeast_embedded_measure_iff {z | IsTSPTourArcs D z} (tspNodeCost w) (fun x ↦ lMeasure x lam)
    (fun x (v : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ×
        (Fin n → Fin n → ℝ) × (Fin n → ℝ)) ↦
      IsL3RepairedFeasible x lam v.1 v.2.1 v.2.2.1 v.2.2.2)
    (fun x (v : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ×
        (Fin n → Fin n → ℝ) × (Fin n → ℝ)) ↦
      l3RepairedObj x lam v.1 v.2.1 v.2.2.1)
    (fun x ↦ by
      rcases isLeast_l3RepairedObj x lam with ⟨⟨u, v', γ, α, hfeas, heq⟩, hlb⟩
      exact ⟨⟨(u, v', α, γ), hfeas, heq⟩,
        fun _ ⟨v, hv, hr⟩ ↦ hlb ⟨v.1, v.2.1, v.2.2.2, v.2.2.1, hv, hr⟩⟩) μ

/-- Single-level `N_1` KKT embedding of nested ordered TSP (`nestedMeasure`). -/
theorem isLeast_tsp_n1Repaired_iff :
    IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ r = nestedMeasure (tspNodeCost w z) lam ρ} μ ↔
      IsLeast {r | ∃ z, IsTSPTourArcs D z ∧
        ∃ v : ℝ × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ),
          IsN1RepairedFeasible (tspNodeCost w z) lam v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
            r = ρ (tspNodeCost w z) v.1} μ :=
  isLeast_embedded_measure_iff {z | IsTSPTourArcs D z} (tspNodeCost w)
    (fun x ↦ nestedMeasure x lam ρ)
    (fun x (v : ℝ × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      IsN1RepairedFeasible x lam v.1 v.2.1 v.2.2.1 v.2.2.2)
    (fun x (v : ℝ × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦ ρ x v.1)
    (fun x ↦ by
      rcases isLeast_n1Repaired x lam ρ with ⟨⟨θ, t, u, d, hfeas, heq⟩, hlb⟩
      exact ⟨⟨(θ, t, u, d), hfeas, heq⟩,
        fun _ ⟨v, hv, hr⟩ ↦ hlb ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, hv, hr⟩⟩) μ

/-- Single-level `N_2` KKT embedding of nested ordered TSP (`nestedMeasure`). -/
theorem isLeast_tsp_n2Repaired_iff :
    IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ r = nestedMeasure (tspNodeCost w z) lam ρ} μ ↔
      IsLeast {r | ∃ z, IsTSPTourArcs D z ∧
        ∃ v : ℝ × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ×
          (Fin n → ℝ) × (Fin n → Fin n → ℝ),
          IsN2RepairedFeasible (tspNodeCost w z) lam v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 ∧
            r = ρ (tspNodeCost w z) v.1} μ :=
  isLeast_embedded_measure_iff {z | IsTSPTourArcs D z} (tspNodeCost w)
    (fun x ↦ nestedMeasure x lam ρ)
    (fun x (v : ℝ × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ×
        (Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      IsN2RepairedFeasible x lam v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2)
    (fun x (v : ℝ × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ×
        (Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦ ρ x v.1)
    (fun x ↦ by
      rcases isLeast_n2Repaired x lam ρ with ⟨⟨θ, u, v', γ, α, hfeas, heq⟩, hlb⟩
      exact ⟨⟨(θ, u, v', γ, α), hfeas, heq⟩,
        fun _ ⟨v, hv, hr⟩ ↦ hlb ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2, hv, hr⟩⟩) μ

/-- Single-level `N_1 + SOS1` embedding of `meanAD` TSP. -/
theorem isLeast_tsp_meanAD_n1_iff :
    IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ r = meanAD (tspNodeCost w z) lam} μ ↔
      IsLeast {r | ∃ z, IsTSPTourArcs D z ∧
        ∃ v : ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
          (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ),
          IsMeanADSOS1Feasible (tspNodeCost w z) v.1 v.2.1 v.2.2.1 ∧
            IsN1RepairedFeasible (tspNodeCost w z) lam v.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 ∧
            r = meanADSOS1Obj v.2.1 v.2.2.1} μ :=
  isLeast_embedded_measure_iff₂ {z | IsTSPTourArcs D z} (tspNodeCost w) (fun x ↦ meanAD x lam)
    (fun x (v : ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
        (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      IsMeanADSOS1Feasible x v.1 v.2.1 v.2.2.1)
    (fun x (v : ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
        (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      IsN1RepairedFeasible x lam v.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2)
    (fun _ (v : ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
        (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      meanADSOS1Obj v.2.1 v.2.2.1)
    (fun x ↦ by
      rcases isLeast_meanADSOS1_n1 x lam with ⟨⟨θ, rp, rn, t, u, d, h1, h2, heq⟩, hlb⟩
      exact ⟨⟨(θ, rp, rn, t, u, d), h1, h2, heq⟩, fun _ ⟨v, h1', h2', hr⟩ ↦
        hlb ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2, h1', h2', hr⟩⟩) μ

/-- Quadratic (`q0Obj`) embedding of `qMeasure` TSP. -/
theorem isLeast_tsp_q0_iff :
    IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ r = qMeasure (tspNodeCost w z) M} μ ↔
      IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ ∃ Z,
        IsOrderAssignment (tspNodeCost w z) Z ∧ r = q0Obj (tspNodeCost w z) M Z} μ :=
  isLeast_embedded_measure_iff {z | IsTSPTourArcs D z} (tspNodeCost w) (fun x ↦ qMeasure x M)
    IsOrderAssignment (fun x Z ↦ q0Obj x M Z) (fun x ↦ isLeast_q0Obj x M) μ

/-- McCormick-linearized (`qLinearizedObj`) MILP embedding of `qMeasure` TSP. -/
theorem isLeast_tsp_qLinearized_iff :
    IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ r = qMeasure (tspNodeCost w z) M} μ ↔
      IsLeast {r | ∃ z, IsTSPTourArcs D z ∧
        ∃ v : Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ),
          IsQLinearizedFeasible (tspNodeCost w z) v.1 v.2 ∧
            r = qLinearizedObj (tspNodeCost w z) M v.2} μ :=
  isLeast_embedded_measure_iff {z | IsTSPTourArcs D z} (tspNodeCost w) (fun x ↦ qMeasure x M)
    (fun x (v : Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ)) ↦
      IsQLinearizedFeasible x v.1 v.2)
    (fun x (v : Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ)) ↦
      qLinearizedObj x M v.2)
    (fun x ↦ by
      rcases isLeast_qLinearizedObj x M with ⟨⟨Z, Y, hzy, heq⟩, hlb⟩
      exact ⟨⟨(Z, Y), hzy, heq⟩, fun _ ⟨v, hv, hr⟩ ↦ hlb ⟨v.1, v.2, hv, hr⟩⟩) μ

/-- Combined linear–quadratic (`combinedQObj`) embedding of ordered TSP. -/
theorem isLeast_tsp_combinedQ_iff :
    IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ r = combinedQMeasure (tspNodeCost w z) lam M} μ ↔
      IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ ∃ Z,
        IsOrderAssignment (tspNodeCost w z) Z ∧
          r = combinedQObj (tspNodeCost w z) lam M Z} μ :=
  isLeast_embedded_measure_iff {z | IsTSPTourArcs D z} (tspNodeCost w)
    (fun x ↦ combinedQMeasure x lam M) IsOrderAssignment (fun x Z ↦ combinedQObj x lam M Z)
    (fun x ↦ isLeast_combinedQObj x lam M) μ

/-- Combined linear–quadratic (`combinedQLinearizedObj`) MILP embedding of ordered TSP. -/
theorem isLeast_tsp_combinedQLinearized_iff :
    IsLeast {r | ∃ z, IsTSPTourArcs D z ∧ r = combinedQMeasure (tspNodeCost w z) lam M} μ ↔
      IsLeast {r | ∃ z, IsTSPTourArcs D z ∧
        ∃ v : Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ),
          IsQLinearizedFeasible (tspNodeCost w z) v.1 v.2 ∧
            r = combinedQLinearizedObj (tspNodeCost w z) lam M v.1 v.2} μ :=
  isLeast_embedded_measure_iff {z | IsTSPTourArcs D z} (tspNodeCost w)
    (fun x ↦ combinedQMeasure x lam M)
    (fun x (v : Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ)) ↦
      IsQLinearizedFeasible x v.1 v.2)
    (fun x (v : Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ)) ↦
      combinedQLinearizedObj x lam M v.1 v.2)
    (fun x ↦ by
      rcases isLeast_combinedQLinearizedObj x lam M with ⟨⟨Z, Y, hzy, heq⟩, hlb⟩
      exact ⟨⟨(Z, Y), hzy, heq⟩, fun _ ⟨v, hv, hr⟩ ↦ hlb ⟨v.1, v.2, hv, hr⟩⟩) μ

end TSPEmbeddings

section TSPFin4Separation

/-- Complete loopless digraph on `Fin 4`. -/
def completeLooplessFin4 : Digraph (Fin 4) where
  Adj u v := u ≠ v

@[simp, grind =]
theorem completeLooplessFin4_adj (u v : Fin 4) : completeLooplessFin4.Adj u v ↔ u ≠ v :=
  Iff.rfl

/-- Asymmetric arc-cost matrix on `Fin 4` separating `ℓ-mean` (`13 / 4` on `0→1→2→3→0`) from
`ℓ-max` (`5` on `0→2→3→1→0`) and `variance` (`3` on `0→2→3→1→0`). -/
def tspFin4Weights : Fin 4 → Fin 4 → ℝ :=
  ![ ![0, 1, 5, 20],
     ![5, 0, 1, 20],
     ![20, 20, 0, 1],
     ![10, 5, 20, 0] ]

theorem tspFin4Weights_def :
    tspFin4Weights =
      ![ ![0, 1, 5, 20],
         ![5, 0, 1, 20],
         ![20, 20, 0, 1],
         ![10, 5, 20, 0] ] :=
  rfl

private lemma tsp_cost_of_perm {w z : Fin 4 → Fin 4 → ℝ}
    (σ : Equiv.Perm (Fin 4)) (hz : ∀ u v, z u v = if v = σ u then 1 else 0) (u : Fin 4) :
    tspNodeCost w z u = w u (σ u) := by
  rw [tspNodeCost_apply]
  calc ∑ v : Fin 4, w u v * z u v
      = ∑ v : Fin 4, (if v = σ u then w u v else 0) :=
        Finset.sum_congr rfl fun v _ ↦ by rw [hz]; by_cases h : v = σ u <;> simp [h]
    _ = w u (σ u) := by simp

private lemma tsp_fin4_singleCycle_cases {σ : Equiv.Perm (Fin 4)}
    (hone : completeLooplessFin4.IsOneFactor σ)
    (hlen : (Digraph.permCycleList σ 0).length = 4) :
    (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 0) ∨
    (σ 0 = 2 ∧ σ 2 = 3 ∧ σ 3 = 1 ∧ σ 1 = 0) ∨
    (σ 0 = 1 ∧ σ 1 = 3 ∧ σ 3 = 2 ∧ σ 2 = 0) ∨
    (σ 0 = 2 ∧ σ 2 = 1 ∧ σ 1 = 3 ∧ σ 3 = 0) ∨
    (σ 0 = 3 ∧ σ 3 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
    (σ 0 = 3 ∧ σ 3 = 2 ∧ σ 2 = 1 ∧ σ 1 = 0) := by
  rw [Digraph.isOneFactor_iff] at hone
  have h00 : σ 0 ≠ 0 := (hone 0).symm
  have h11 : σ 1 ≠ 1 := (hone 1).symm
  have h22 : σ 2 ≠ 2 := (hone 2).symm
  have h33 : σ 3 ≠ 3 := (hone 3).symm
  have hsub1 : ∀ {k : ℕ}, k ≠ 0 → k < 4 → (σ^[k]) 0 ≠ 0 := fun {k} hk0 hk4 heq ↦ by
    have h1 := Function.iterate_injOn_Iio_minimalPeriod
      (show 0 ∈ Set.Iio (Function.minimalPeriod σ 0) by
        rw [← Digraph.permCycleList_length, hlen]; simp)
      (show k ∈ Set.Iio (Function.minimalPeriod σ 0) by
        rw [← Digraph.permCycleList_length, hlen]; exact hk4)
      (by simpa using heq.symm)
    exact hk0 h1.symm
  have hne_02_0 : σ (σ 0) ≠ 0 := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
      hsub1 (k := 2) (by omega) (by omega)
  have hne_03_0 : σ (σ (σ 0)) ≠ 0 := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
      hsub1 (k := 3) (by omega) (by omega)
  have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x ↦ by
    fin_cases x <;> [exact .inl rfl; exact .inr (.inl rfl);
      exact .inr (.inr (.inl rfl)); exact .inr (.inr (.inr rfl))]
  rcases h4 (σ 0) with h0 | h0 | h0 | h0
  · contradiction
  · rcases h4 (σ 1) with h1 | h1 | h1 | h1
    · rw [h0, h1] at hne_02_0; contradiction
    · contradiction
    · have h2 : σ 2 ≠ 0 ∧ σ 2 ≠ 1 ∧ σ 2 ≠ 2 :=
        ⟨fun h ↦ by rw [h0, h1, h] at hne_03_0; contradiction,
          fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide), h22⟩
      have h3 : σ 3 = 0 := by
        rcases h4 (σ 3) with h3' | h3' | h3' | h3'
        · exact h3'
        · exact absurd (σ.injective (h3'.trans h0.symm)) (by decide)
        · exact absurd (σ.injective (h3'.trans h1.symm)) (by decide)
        · contradiction
      have h2_eq : σ 2 = 3 := by
        rcases h4 (σ 2) with h2' | h2' | h2' | h2'
        · exact absurd h2' h2.1
        · exact absurd (σ.injective (h2'.trans h0.symm)) (by decide)
        · exact absurd h2' h2.2.2
        · exact h2'
      exact .inl ⟨h0, h1, h2_eq, h3⟩
    · have h2 : σ 2 = 0 := by
        rcases h4 (σ 2) with h2' | h2' | h2' | h2'
        · exact h2'
        · exact absurd (σ.injective (h2'.trans h0.symm)) (by decide)
        · contradiction
        · exact absurd (σ.injective (h2'.trans h1.symm)) (by decide)
      have h3 : σ 3 = 2 := by
        rcases h4 (σ 3) with h3' | h3' | h3' | h3'
        · exact absurd (σ.injective (h3'.trans h2.symm)) (by decide)
        · exact absurd (σ.injective (h3'.trans h0.symm)) (by decide)
        · exact h3'
        · contradiction
      exact .inr (.inr (.inl ⟨h0, h1, h3, h2⟩))
  · rcases h4 (σ 2) with h2 | h2 | h2 | h2
    · rw [h0, h2] at hne_02_0; contradiction
    · have h1 : σ 1 = 3 := by
        rcases h4 (σ 1) with h1' | h1' | h1' | h1'
        · rw [h0, h2, h1'] at hne_03_0; contradiction
        · contradiction
        · exact absurd (σ.injective (h1'.trans h0.symm)) (by decide)
        · exact h1'
      have h3 : σ 3 = 0 := by
        rcases h4 (σ 3) with h3' | h3' | h3' | h3'
        · exact h3'
        · exact absurd (σ.injective (h3'.trans h2.symm)) (by decide)
        · exact absurd (σ.injective (h3'.trans h0.symm)) (by decide)
        · contradiction
      exact .inr (.inr (.inr (.inl ⟨h0, h2, h1, h3⟩)))
    · contradiction
    · have h3 : σ 3 = 1 := by
        rcases h4 (σ 3) with h3' | h3' | h3' | h3'
        · rw [h0, h2, h3'] at hne_03_0; contradiction
        · exact h3'
        · exact absurd (σ.injective (h3'.trans h0.symm)) (by decide)
        · contradiction
      have h1 : σ 1 = 0 := by
        rcases h4 (σ 1) with h1' | h1' | h1' | h1'
        · exact h1'
        · contradiction
        · exact absurd (σ.injective (h1'.trans h0.symm)) (by decide)
        · exact absurd (σ.injective (h1'.trans h2.symm)) (by decide)
      exact .inr (.inl ⟨h0, h2, h3, h1⟩)
  · rcases h4 (σ 3) with h3 | h3 | h3 | h3
    · rw [h0, h3] at hne_02_0; contradiction
    · have h1 : σ 1 = 2 := by
        rcases h4 (σ 1) with h1' | h1' | h1' | h1'
        · rw [h0, h3, h1'] at hne_03_0; contradiction
        · contradiction
        · exact h1'
        · exact absurd (σ.injective (h1'.trans h0.symm)) (by decide)
      have h2 : σ 2 = 0 := by
        rcases h4 (σ 2) with h2' | h2' | h2' | h2'
        · exact h2'
        · exact absurd (σ.injective (h2'.trans h3.symm)) (by decide)
        · contradiction
        · exact absurd (σ.injective (h2'.trans h0.symm)) (by decide)
      exact .inr (.inr (.inr (.inr (.inl ⟨h0, h3, h1, h2⟩))))
    · have h2 : σ 2 = 1 := by
        rcases h4 (σ 2) with h2' | h2' | h2' | h2'
        · rw [h0, h3, h2'] at hne_03_0; contradiction
        · exact h2'
        · contradiction
        · exact absurd (σ.injective (h2'.trans h0.symm)) (by decide)
      have h1 : σ 1 = 0 := by
        rcases h4 (σ 1) with h1' | h1' | h1' | h1'
        · exact h1'
        · contradiction
        · exact absurd (σ.injective (h1'.trans h3.symm)) (by decide)
        · exact absurd (σ.injective (h1'.trans h0.symm)) (by decide)
      exact .inr (.inr (.inr (.inr (.inr ⟨h0, h3, h2, h1⟩))))
    · contradiction

private def tspFin4MeanPerm : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 3, 0], ![3, 0, 1, 2], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

private def tspFin4MaxPerm : Equiv.Perm (Fin 4) :=
  ⟨![2, 0, 3, 1], ![1, 3, 0, 2], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

private lemma tspFin4Mean_feasible :
    IsTSPTourArcs completeLooplessFin4 (fun u v ↦ if v = tspFin4MeanPerm u then 1 else 0) := by
  rw [isTSPTourArcs_iff_exists_singleCycle_perm]
  refine ⟨tspFin4MeanPerm, Digraph.isOneFactor_iff.mpr fun v ↦ ?_, ?_, fun _ _ ↦ rfl⟩
  · simp only [completeLooplessFin4_adj]; fin_cases v <;> decide
  · have hnd := Digraph.permCycleList_nodup tspFin4MeanPerm 0
    have hle : (Digraph.permCycleList tspFin4MeanPerm 0).length ≤ 4 := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    have hge : 4 ≤ (Digraph.permCycleList tspFin4MeanPerm 0).length := by
      rw [← List.toFinset_card_of_nodup hnd]
      refine (Fintype.card_fin 4).symm.trans_le ?_
      rw [← Finset.card_univ]
      refine Finset.card_le_card fun w _ ↦ List.mem_toFinset.mpr ?_
      rw [Digraph.mem_permCycleList_iff_sameCycle]
      fin_cases w
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    exact le_antisymm hle hge

private lemma tspFin4Max_feasible :
    IsTSPTourArcs completeLooplessFin4 (fun u v ↦ if v = tspFin4MaxPerm u then 1 else 0) := by
  rw [isTSPTourArcs_iff_exists_singleCycle_perm]
  refine ⟨tspFin4MaxPerm, Digraph.isOneFactor_iff.mpr fun v ↦ ?_, ?_, fun _ _ ↦ rfl⟩
  · simp only [completeLooplessFin4_adj]; fin_cases v <;> decide
  · have hnd := Digraph.permCycleList_nodup tspFin4MaxPerm 0
    have hle : (Digraph.permCycleList tspFin4MaxPerm 0).length ≤ 4 := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    have hge : 4 ≤ (Digraph.permCycleList tspFin4MaxPerm 0).length := by
      rw [← List.toFinset_card_of_nodup hnd]
      refine (Fintype.card_fin 4).symm.trans_le ?_
      rw [← Finset.card_univ]
      refine Finset.card_le_card fun w _ ↦ List.mem_toFinset.mpr ?_
      rw [Digraph.mem_permCycleList_iff_sameCycle]
      fin_cases w
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    exact le_antisymm hle hge

/-- Global optimality of `ℓ-mean` (`13 / 4`) over all DFJ tours on `completeLooplessFin4`, attained
by the cycle `0 → 1 → 2 → 3 → 0`. -/
theorem isLeast_tspFin4_lMean :
    IsLeast {r | ∃ z, IsTSPTourArcs completeLooplessFin4 z ∧
      r = lMeasure (tspNodeCost tspFin4Weights z) (meanWeights 4)} (13 / 4) := by
  refine ⟨⟨fun u v ↦ if v = tspFin4MeanPerm u then 1 else 0, tspFin4Mean_feasible, ?_⟩, ?_⟩
  · rw [lMeasure_meanWeights, Fin.sum_univ_four]
    simp_rw [tsp_cost_of_perm tspFin4MeanPerm (fun _ _ ↦ rfl)]
    norm_num [tspFin4Weights, tspFin4MeanPerm]
  · rintro r ⟨z, hz, rfl⟩
    obtain ⟨σ, hone, hlen, hz_eq⟩ := (isTSPTourArcs_iff_exists_singleCycle_perm _ z).mp hz
    rw [lMeasure_meanWeights, Fin.sum_univ_four]
    simp_rw [tsp_cost_of_perm σ hz_eq]
    rcases tsp_fin4_singleCycle_cases hone hlen with
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h2, h3, h1⟩ | ⟨h0, h1, h3, h2⟩ | ⟨h0, h2, h1, h3⟩ |
      ⟨h0, h3, h1, h2⟩ | ⟨h0, h3, h2, h1⟩ <;>
      simp [h0, h1, h2, h3, tspFin4Weights] <;> norm_num

/-- Global optimality of `ℓ-max` (`5`) over all DFJ tours on `completeLooplessFin4`, attained
strictly differently by `0 → 2 → 3 → 1 → 0`. -/
theorem isLeast_tspFin4_lMax :
    IsLeast {r | ∃ z, IsTSPTourArcs completeLooplessFin4 z ∧
      r = lMeasure (tspNodeCost tspFin4Weights z) (maxWeights 4)} 5 := by
  refine ⟨⟨fun u v ↦ if v = tspFin4MaxPerm u then 1 else 0, tspFin4Max_feasible, ?_⟩, ?_⟩
  · rw [lMeasure_maxWeights]
    simp_rw [tsp_cost_of_perm tspFin4MaxPerm (fun _ _ ↦ rfl)]
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
    · have hle : tspFin4Weights 0 (tspFin4MaxPerm 0) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun u ↦ tspFin4Weights u (tspFin4MaxPerm u)) :=
        Finset.le_sup' (fun u ↦ tspFin4Weights u (tspFin4MaxPerm u)) (Finset.mem_univ 0)
      simpa [tspFin4Weights, tspFin4MaxPerm] using hle
    · fin_cases i <;> norm_num [tspFin4Weights, tspFin4MaxPerm]
  · rintro r ⟨z, hz, rfl⟩
    obtain ⟨σ, hone, hlen, hz_eq⟩ := (isTSPTourArcs_iff_exists_singleCycle_perm _ z).mp hz
    rw [lMeasure_maxWeights]
    simp_rw [tsp_cost_of_perm σ hz_eq]
    have hge : ∀ i : Fin 4, tspFin4Weights i (σ i) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun u ↦ tspFin4Weights u (σ u)) := fun i ↦
      Finset.le_sup' (fun u ↦ tspFin4Weights u (σ u)) (Finset.mem_univ i)
    rcases tsp_fin4_singleCycle_cases hone hlen with
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h2, h3, h1⟩ | ⟨h0, h1, h3, h2⟩ | ⟨h0, h2, h1, h3⟩ |
      ⟨h0, h3, h1, h2⟩ | ⟨h0, h3, h2, h1⟩
    · have hle := hge 3; rw [h3] at hle
      have hv : tspFin4Weights 3 0 = 10 := by simp [tspFin4Weights]
      linarith
    · have hle := hge 0; rw [h0] at hle
      have hv : tspFin4Weights 0 2 = 5 := by simp [tspFin4Weights]
      linarith
    · have hle := hge 1; rw [h1] at hle
      have hv : tspFin4Weights 1 3 = 20 := by simp [tspFin4Weights]
      linarith
    · have hle := hge 0; rw [h0] at hle
      have hv : tspFin4Weights 0 2 = 5 := by simp [tspFin4Weights]
      linarith
    · have hle := hge 0; rw [h0] at hle
      have hv : tspFin4Weights 0 3 = 20 := by simp [tspFin4Weights]
      linarith
    · have hle := hge 0; rw [h0] at hle
      have hv : tspFin4Weights 0 3 = 20 := by simp [tspFin4Weights]
      linarith

/-- Global optimality of variance (`qMeasure · (varianceMatrix 4) = 3`) over all DFJ tours on
`completeLooplessFin4`, attained strictly better on `0 → 2 → 3 → 1 → 0` than `243 / 16` on the
`ℓ-mean` optimum `0 → 1 → 2 → 3 → 0`. -/
theorem isLeast_tspFin4_qVariance :
    IsLeast {r | ∃ z, IsTSPTourArcs completeLooplessFin4 z ∧
      r = qMeasure (tspNodeCost tspFin4Weights z) (varianceMatrix 4)} 3 := by
  refine ⟨⟨fun u v ↦ if v = tspFin4MaxPerm u then 1 else 0, tspFin4Max_feasible, ?_⟩, ?_⟩
  · rw [← variance_eq_qMeasure, Fin.sum_univ_four, Fin.sum_univ_four]
    simp_rw [tsp_cost_of_perm tspFin4MaxPerm (fun _ _ ↦ rfl)]
    norm_num [tspFin4Weights, tspFin4MaxPerm]
  · rintro r ⟨z, hz, rfl⟩
    obtain ⟨σ, hone, hlen, hz_eq⟩ := (isTSPTourArcs_iff_exists_singleCycle_perm _ z).mp hz
    rw [← variance_eq_qMeasure, Fin.sum_univ_four, Fin.sum_univ_four]
    simp_rw [tsp_cost_of_perm σ hz_eq]
    rcases tsp_fin4_singleCycle_cases hone hlen with
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h2, h3, h1⟩ | ⟨h0, h1, h3, h2⟩ | ⟨h0, h2, h1, h3⟩ |
      ⟨h0, h3, h1, h2⟩ | ⟨h0, h3, h2, h1⟩ <;>
      simp [h0, h1, h2, h3, tspFin4Weights] <;> norm_num

/-- Negative DFJ witness: the disjoint two-cycle `0↔1, 2↔3` is infeasible for
`IsTSPTourArcs completeLooplessFin4`. -/
theorem not_isTSPTourArcs_subtour_fin4 :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    ¬ IsTSPTourArcs completeLooplessFin4 (fun u v ↦ if v = σ u then 1 else 0) := by
  intro σ h
  have hcut := h.2.2.2.2 ({0, 1} : Finset (Fin 4)) (by decide) (by decide)
  have h01 : σ 0 = 1 := by decide
  have h10 : σ 1 = 0 := by decide
  simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), h01, h10, Finset.card_pair
    (by decide : (0 : Fin 4) ≠ 1)] at hcut
  norm_num at hcut

end TSPFin4Separation

section TSPPaper8Node

/-- Plane coordinates `(x_u, y_u)` of the 8 vertices `1,…,8` (0-indexed `0,…,7`) from
Section 6.2 (`\label{fig:tsp0}`, `imgs/graph_tsp.tex`). -/
noncomputable def tspPaperCoords : Fin 8 → Fin 2 → ℝ :=
  ![ ![99964 / 1000, 29443 / 1000],
     ![8374 / 1000,  34100 / 1000],
     ![89791 / 1000, 18660 / 1000],
     ![60064 / 1000, 34381 / 1000],
     ![22225 / 1000, 50676 / 1000],
     ![17856 / 1000, 88361 / 1000],
     ![96902 / 1000, 50930 / 1000],
     ![55599 / 1000, 13246 / 1000] ]

theorem tspPaperCoords_def :
    tspPaperCoords =
      ![ ![99964 / 1000, 29443 / 1000],
         ![8374 / 1000,  34100 / 1000],
         ![89791 / 1000, 18660 / 1000],
         ![60064 / 1000, 34381 / 1000],
         ![22225 / 1000, 50676 / 1000],
         ![17856 / 1000, 88361 / 1000],
         ![96902 / 1000, 50930 / 1000],
         ![55599 / 1000, 13246 / 1000] ] := rfl

/-- Complete loopless digraph on `Fin 8` for the Section 6.2 TSP instance (`\label{fig:tsp0}`). -/
def tspPaperGraph : Digraph (Fin 8) where
  Adj u v := u ≠ v

@[simp, grind =]
theorem tspPaperGraph_adj (u v : Fin 8) : tspPaperGraph.Adj u v ↔ u ≠ v := Iff.rfl

/-- Euclidean arc-length weights on `tspPaperGraph` (`\label{sec:6}`, Section 6.2). -/
noncomputable def tspPaperWeights (u v : Fin 8) : ℝ :=
  Real.sqrt ((tspPaperCoords u 0 - tspPaperCoords v 0) ^ 2 +
    (tspPaperCoords u 1 - tspPaperCoords v 1) ^ 2)

theorem tspPaperWeights_def (u v : Fin 8) :
    tspPaperWeights u v = Real.sqrt ((tspPaperCoords u 0 - tspPaperCoords v 0) ^ 2 +
      (tspPaperCoords u 1 - tspPaperCoords v 1) ^ 2) := rfl

/-- Symmetry of Euclidean arc-length weights `tspPaperWeights`. -/
theorem tspPaperWeights_symm (u v : Fin 8) : tspPaperWeights u v = tspPaperWeights v u := by
  rw [tspPaperWeights_def, tspPaperWeights_def]; congr 1; ring

/-- Hamiltonian cycle `0 → 2 → 3 → 7 → 1 → 4 → 5 → 6 → 0` shown in `\label{fig:tsp_solsL}`
(`ℓ-mean`, `imgs/graph_tsp_L_MEAN.tex`). -/
def tspPaperLMeanPerm : Equiv.Perm (Fin 8) :=
  ⟨![2, 4, 3, 7, 5, 6, 0, 1], ![6, 7, 0, 2, 1, 4, 5, 3],
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

/-- Hamiltonian cycle `0 → 6 → 2 → 7 → 1 → 5 → 4 → 3 → 0` shown in `\label{fig:tsp_solsL}`
(`ℓ-max`, `imgs/graph_tsp_L_MAX.tex`). -/
def tspPaperLMaxPerm : Equiv.Perm (Fin 8) :=
  ⟨![6, 5, 7, 0, 3, 4, 2, 1], ![3, 7, 6, 4, 5, 1, 0, 2],
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

/-- Hamiltonian cycle `0 → 7 → 4 → 5 → 1 → 3 → 2 → 6 → 0` shown in `\label{fig:tsp_solsQ}`
(`QO-max`, `imgs/graph_tsp_Q_MAX.tex`). -/
def tspPaperQMaxPerm : Equiv.Perm (Fin 8) :=
  ⟨![7, 3, 6, 2, 5, 1, 0, 4], ![6, 5, 3, 1, 7, 4, 2, 0],
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

private lemma tspPaper_cost_of_perm {w z : Fin 8 → Fin 8 → ℝ}
    (σ : Equiv.Perm (Fin 8)) (hz : ∀ u v, z u v = if v = σ u then 1 else 0) (u : Fin 8) :
    tspNodeCost w z u = w u (σ u) := by
  rw [tspNodeCost_apply]
  calc ∑ v : Fin 8, w u v * z u v
      = ∑ v : Fin 8, (if v = σ u then w u v else 0) :=
        Finset.sum_congr rfl fun v _ ↦ by rw [hz]; by_cases h : v = σ u <;> simp [h]
    _ = w u (σ u) := by simp

private lemma tspPaper_sum_univ_eight (f : Fin 8 → ℝ) :
    ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) = _
  ring

private lemma tspPaperTour_feasible (σ : Equiv.Perm (Fin 8))
    (hone : ∀ v : Fin 8, σ v ≠ v) (hcyc : ∀ w : Fin 8, ∃ k : ℕ, (σ^[k]) 0 = w) :
    IsTSPTourArcs tspPaperGraph (fun u v ↦ if v = σ u then 1 else 0) := by
  rw [isTSPTourArcs_iff_exists_singleCycle_perm]
  refine ⟨σ, Digraph.isOneFactor_iff.mpr fun v ↦ (tspPaperGraph_adj v (σ v)).mpr (hone v).symm,
    ?_, fun _ _ ↦ rfl⟩
  have hnd := Digraph.permCycleList_nodup σ 0
  have hle : (Digraph.permCycleList σ 0).length ≤ 8 := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 8)
  have hge : 8 ≤ (Digraph.permCycleList σ 0).length := by
    rw [← List.toFinset_card_of_nodup hnd]
    refine (Fintype.card_fin 8).symm.trans_le ?_
    rw [← Finset.card_univ]
    refine Finset.card_le_card fun w _ ↦ List.mem_toFinset.mpr ?_
    rw [Digraph.mem_permCycleList_iff_sameCycle]
    obtain ⟨k, hk⟩ := hcyc w
    exact ⟨(k : ℤ), by rwa [zpow_natCast, Equiv.Perm.coe_pow]⟩
  exact le_antisymm hle hge

private lemma tspPaperWeights_ge {u v : Fin 8} {a : ℝ}
    (h : a ^ 2 ≤ (tspPaperCoords u 0 - tspPaperCoords v 0) ^ 2 +
      (tspPaperCoords u 1 - tspPaperCoords v 1) ^ 2) :
    a ≤ tspPaperWeights u v :=
  Real.le_sqrt_of_sq_le h

private lemma tspPaperWeights_le {u v : Fin 8} {b : ℝ} (hb : 0 ≤ b)
    (h : (tspPaperCoords u 0 - tspPaperCoords v 0) ^ 2 +
      (tspPaperCoords u 1 - tspPaperCoords v 1) ^ 2 ≤ b ^ 2) :
    tspPaperWeights u v ≤ b := by
  rw [tspPaperWeights_def, Real.sqrt_le_left hb]; exact h

private lemma sq_sub_bounds {x M lo hi mlo mhi : ℝ} (hxlo : lo ≤ x) (hxhi : x ≤ hi)
    (hmlo : mlo ≤ M) (hmhi : M ≤ mhi) (hle : hi ≤ mlo) :
    (mlo - hi) ^ 2 ≤ (x - M) ^ 2 ∧ (x - M) ^ 2 ≤ (mhi - lo) ^ 2 := by
  have h1 : 0 ≤ mlo - hi := sub_nonneg.mpr hle
  have h2 : mlo - hi ≤ M - x := by linarith
  have h3 : M - x ≤ mhi - lo := by linarith
  rw [show (x - M) ^ 2 = (M - x) ^ 2 by ring]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Feasibility of the three tours plotted in Figures `\ref{fig:tsp_solsL}` and
`\ref{fig:tsp_solsQ}` on `tspPaperGraph`, alongside infeasibility of the loopless 2-factor
`0↔2, 1↔4, 3↔7, 5↔6`. -/
theorem tspPaper_tours_feasible :
    let zLMean : Fin 8 → Fin 8 → ℝ := fun u v ↦ if v = tspPaperLMeanPerm u then 1 else 0
    let zLMax : Fin 8 → Fin 8 → ℝ := fun u v ↦ if v = tspPaperLMaxPerm u then 1 else 0
    let zQMax : Fin 8 → Fin 8 → ℝ := fun u v ↦ if v = tspPaperQMaxPerm u then 1 else 0
    let σBad : Equiv.Perm (Fin 8) :=
      Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 3 7 * Equiv.swap 5 6
    IsTSPTourArcs tspPaperGraph zLMean ∧ IsTSPTourArcs tspPaperGraph zLMax ∧
      IsTSPTourArcs tspPaperGraph zQMax ∧
      ¬ IsTSPTourArcs tspPaperGraph (fun u v ↦ if v = σBad u then 1 else 0) := by
  intro zLMean zLMax zQMax σBad
  refine ⟨tspPaperTour_feasible tspPaperLMeanPerm (fun v ↦ by fin_cases v <;> decide)
      (fun w ↦ by fin_cases w <;>
        first | exact ⟨0, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ |
          exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨3, rfl⟩),
    tspPaperTour_feasible tspPaperLMaxPerm (fun v ↦ by fin_cases v <;> decide)
      (fun w ↦ by fin_cases w <;>
        first | exact ⟨0, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨7, rfl⟩ |
          exact ⟨6, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨3, rfl⟩),
    tspPaperTour_feasible tspPaperQMaxPerm (fun v ↦ by fin_cases v <;> decide)
      (fun w ↦ by fin_cases w <;>
        first | exact ⟨0, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨5, rfl⟩ |
          exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨1, rfl⟩),
    fun h ↦ ?_⟩
  have hcut := h.2.2.2.2 ({0, 2} : Finset (Fin 8)) (by decide) (by decide)
  have h02 : σBad 0 = 2 := by decide
  have h20 : σBad 2 = 0 := by decide
  simp only [Finset.sum_pair (by decide : (0 : Fin 8) ≠ 2), h02, h20,
    Finset.card_pair (by decide : (0 : Fin 8) ≠ 2)] at hcut
  norm_num at hcut

private lemma tspPaper_wBounds (u v : Fin 8) (a b : ℝ) (hb : 0 ≤ b := by norm_num)
    (hlo : a ^ 2 ≤ (tspPaperCoords u 0 - tspPaperCoords v 0) ^ 2 +
      (tspPaperCoords u 1 - tspPaperCoords v 1) ^ 2 := by norm_num [tspPaperCoords])
    (hhi : (tspPaperCoords u 0 - tspPaperCoords v 0) ^ 2 +
      (tspPaperCoords u 1 - tspPaperCoords v 1) ^ 2 ≤ b ^ 2 := by norm_num [tspPaperCoords]) :
    a ≤ tspPaperWeights u v ∧ tspPaperWeights u v ≤ b :=
  ⟨tspPaperWeights_ge hlo, tspPaperWeights_le hb hhi⟩

private lemma tspPaper_edges_1 :
    ((148 / 10 : ℝ) ≤ tspPaperWeights 0 2 ∧ tspPaperWeights 0 2 ≤ 149 / 10) ∧
    ((216 / 10 : ℝ) ≤ tspPaperWeights 1 4 ∧ tspPaperWeights 1 4 ≤ 217 / 10) ∧
    ((336 / 10 : ℝ) ≤ tspPaperWeights 2 3 ∧ tspPaperWeights 2 3 ≤ 337 / 10) ∧
    ((216 / 10 : ℝ) ≤ tspPaperWeights 3 7 ∧ tspPaperWeights 3 7 ≤ 217 / 10) :=
  ⟨tspPaper_wBounds 0 2 (148 / 10) (149 / 10), tspPaper_wBounds 1 4 (216 / 10) (217 / 10),
   tspPaper_wBounds 2 3 (336 / 10) (337 / 10), tspPaper_wBounds 3 7 (216 / 10) (217 / 10)⟩

private lemma tspPaper_edges_2 :
    ((379 / 10 : ℝ) ≤ tspPaperWeights 4 5 ∧ tspPaperWeights 4 5 ≤ 380 / 10) ∧
    ((874 / 10 : ℝ) ≤ tspPaperWeights 5 6 ∧ tspPaperWeights 5 6 ≤ 875 / 10) ∧
    ((217 / 10 : ℝ) ≤ tspPaperWeights 6 0 ∧ tspPaperWeights 6 0 ≤ 218 / 10) ∧
    ((516 / 10 : ℝ) ≤ tspPaperWeights 7 1 ∧ tspPaperWeights 7 1 ≤ 517 / 10) :=
  ⟨tspPaper_wBounds 4 5 (379 / 10) (380 / 10), tspPaper_wBounds 5 6 (874 / 10) (875 / 10),
   tspPaper_wBounds 6 0 (217 / 10) (218 / 10), tspPaper_wBounds 7 1 (516 / 10) (517 / 10)⟩

private lemma tspPaper_edges_3 :
    ((550 / 10 : ℝ) ≤ tspPaperWeights 1 5 ∧ tspPaperWeights 1 5 ≤ 551 / 10) ∧
    ((346 / 10 : ℝ) ≤ tspPaperWeights 2 7 ∧ tspPaperWeights 2 7 ≤ 347 / 10) ∧
    ((402 / 10 : ℝ) ≤ tspPaperWeights 3 0 ∧ tspPaperWeights 3 0 ≤ 403 / 10) ∧
    ((411 / 10 : ℝ) ≤ tspPaperWeights 4 3 ∧ tspPaperWeights 4 3 ≤ 412 / 10) :=
  ⟨tspPaper_wBounds 1 5 (550 / 10) (551 / 10), tspPaper_wBounds 2 7 (346 / 10) (347 / 10),
   tspPaper_wBounds 3 0 (402 / 10) (403 / 10), tspPaper_wBounds 4 3 (411 / 10) (412 / 10)⟩

private lemma tspPaper_edges_4 :
    ((330 / 10 : ℝ) ≤ tspPaperWeights 6 2 ∧ tspPaperWeights 6 2 ≤ 331 / 10) ∧
    ((472 / 10 : ℝ) ≤ tspPaperWeights 0 7 ∧ tspPaperWeights 0 7 ≤ 473 / 10) ∧
    ((516 / 10 : ℝ) ≤ tspPaperWeights 1 3 ∧ tspPaperWeights 1 3 ≤ 517 / 10) ∧
    ((501 / 10 : ℝ) ≤ tspPaperWeights 7 4 ∧ tspPaperWeights 7 4 ≤ 502 / 10) :=
  ⟨tspPaper_wBounds 6 2 (330 / 10) (331 / 10), tspPaper_wBounds 0 7 (472 / 10) (473 / 10),
   tspPaper_wBounds 1 3 (516 / 10) (517 / 10), tspPaper_wBounds 7 4 (501 / 10) (502 / 10)⟩

/-- Strict 3-way criterion separation on the Section 6.2 8-node Euclidean TSP (`\label{fig:tsp0}`):
`zLMean` achieves strictly lower `ℓ-mean` than `zLMax` and `zQMax`; `zLMax` and `zQMax` achieve the
identical minimax leg `tspPaperWeights 1 5`, strictly below `zLMean`; and `zQMax` achieves strictly
lower `sqDevMatrix (maxWeights 8)` than both `zLMax` and `zLMean`. -/
theorem tspPaper_criterion_separation :
    let xLMean := tspNodeCost tspPaperWeights (fun u v ↦ if v = tspPaperLMeanPerm u then 1 else 0)
    let xLMax := tspNodeCost tspPaperWeights (fun u v ↦ if v = tspPaperLMaxPerm u then 1 else 0)
    let xQMax := tspNodeCost tspPaperWeights (fun u v ↦ if v = tspPaperQMaxPerm u then 1 else 0)
    lMeasure xLMean (meanWeights 8) < lMeasure xLMax (meanWeights 8) ∧
      lMeasure xLMax (meanWeights 8) < lMeasure xQMax (meanWeights 8) ∧
      lMeasure xLMax (maxWeights 8) = tspPaperWeights 1 5 ∧
      lMeasure xQMax (maxWeights 8) = tspPaperWeights 1 5 ∧
      lMeasure xLMax (maxWeights 8) < lMeasure xLMean (maxWeights 8) ∧
      qMeasure xQMax (sqDevMatrix (maxWeights 8)) <
        qMeasure xLMax (sqDevMatrix (maxWeights 8)) ∧
      qMeasure xQMax (sqDevMatrix (maxWeights 8)) <
        qMeasure xLMean (sqDevMatrix (maxWeights 8)) := by
  intro xLMean xLMax xQMax
  have hLM_apply : ∀ u : Fin 8, xLMean u = tspPaperWeights u (tspPaperLMeanPerm u) :=
    tspPaper_cost_of_perm tspPaperLMeanPerm (fun _ _ ↦ rfl)
  have hLX_apply : ∀ u : Fin 8, xLMax u = tspPaperWeights u (tspPaperLMaxPerm u) :=
    tspPaper_cost_of_perm tspPaperLMaxPerm (fun _ _ ↦ rfl)
  have hQX_apply : ∀ u : Fin 8, xQMax u = tspPaperWeights u (tspPaperQMaxPerm u) :=
    tspPaper_cost_of_perm tspPaperQMaxPerm (fun _ _ ↦ rfl)
  obtain ⟨w02, w14, w23, w37⟩ := tspPaper_edges_1
  obtain ⟨w45, w56, w60, w71⟩ := tspPaper_edges_2
  obtain ⟨w15, w27, w30, w43⟩ := tspPaper_edges_3
  obtain ⟨w62, w07, w13, w74⟩ := tspPaper_edges_4
  have w06 : tspPaperWeights 0 6 = tspPaperWeights 6 0 := tspPaperWeights_symm 0 6
  have w54 : tspPaperWeights 5 4 = tspPaperWeights 4 5 := tspPaperWeights_symm 5 4
  have w26 : tspPaperWeights 2 6 = tspPaperWeights 6 2 := tspPaperWeights_symm 2 6
  have w32 : tspPaperWeights 3 2 = tspPaperWeights 2 3 := tspPaperWeights_symm 3 2
  have w51 : tspPaperWeights 5 1 = tspPaperWeights 1 5 := tspPaperWeights_symm 5 1
  have hmean_lm : lMeasure xLMean (meanWeights 8) ≤ 291 / 8 := by
    rw [lMeasure_meanWeights, tspPaper_sum_univ_eight]
    simp only [hLM_apply, tspPaperLMeanPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linarith only [w02.2, w14.2, w23.2, w37.2, w45.2, w56.2, w60.2, w71.2]
  have hmean_lx_lo : (3151 / 80 : ℝ) ≤ lMeasure xLMax (meanWeights 8) := by
    rw [lMeasure_meanWeights, tspPaper_sum_univ_eight]
    simp only [hLX_apply, tspPaperLMaxPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linarith only [w06, w60.1, w15.1, w27.1, w30.1, w43.1, w54, w45.1, w62.1, w71.1]
  have hmean_lx_hi : lMeasure xLMax (meanWeights 8) ≤ 3159 / 80 := by
    rw [lMeasure_meanWeights, tspPaper_sum_univ_eight]
    simp only [hLX_apply, tspPaperLMaxPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linarith only [w06, w60.2, w15.2, w27.2, w30.2, w43.2, w54, w45.2, w62.2, w71.2]
  have hmean_qx_lo : (3301 / 80 : ℝ) ≤ lMeasure xQMax (meanWeights 8) := by
    rw [lMeasure_meanWeights, tspPaper_sum_univ_eight]
    simp only [hQX_apply, tspPaperQMaxPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linarith only [w07.1, w13.1, w26, w62.1, w32, w23.1, w45.1, w51, w15.1, w60.1, w74.1]
  have hmax_lx : lMeasure xLMax (maxWeights 8) = tspPaperWeights 1 5 := by
    rw [lMeasure_maxWeights]
    refine le_antisymm (Finset.sup'_le _ _ fun u _ ↦ ?_) ?_
    · rw [hLX_apply]
      fin_cases u
      · change tspPaperWeights 0 6 ≤ _; linarith only [w06, w60.2, w15.1]
      · change tspPaperWeights 1 5 ≤ _; exact le_rfl
      · change tspPaperWeights 2 7 ≤ _; linarith only [w27.2, w15.1]
      · change tspPaperWeights 3 0 ≤ _; linarith only [w30.2, w15.1]
      · change tspPaperWeights 4 3 ≤ _; linarith only [w43.2, w15.1]
      · change tspPaperWeights 5 4 ≤ _; linarith only [w54, w45.2, w15.1]
      · change tspPaperWeights 6 2 ≤ _; linarith only [w62.2, w15.1]
      · change tspPaperWeights 7 1 ≤ _; linarith only [w71.2, w15.1]
    · simpa only [hLX_apply, tspPaperLMaxPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] using
        Finset.le_sup' xLMax (Finset.mem_univ (1 : Fin 8))
  have hmax_qx : lMeasure xQMax (maxWeights 8) = tspPaperWeights 1 5 := by
    rw [lMeasure_maxWeights]
    refine le_antisymm (Finset.sup'_le _ _ fun u _ ↦ ?_) ?_
    · rw [hQX_apply]
      fin_cases u
      · change tspPaperWeights 0 7 ≤ _; linarith only [w07.2, w15.1]
      · change tspPaperWeights 1 3 ≤ _; linarith only [w13.2, w15.1]
      · change tspPaperWeights 2 6 ≤ _; linarith only [w26, w62.2, w15.1]
      · change tspPaperWeights 3 2 ≤ _; linarith only [w32, w23.2, w15.1]
      · change tspPaperWeights 4 5 ≤ _; linarith only [w45.2, w15.1]
      · change tspPaperWeights 5 1 ≤ _; exact w51.le
      · change tspPaperWeights 6 0 ≤ _; linarith only [w60.2, w15.1]
      · change tspPaperWeights 7 4 ≤ _; linarith only [w74.2, w15.1]
    · rw [← w51]
      simpa only [hQX_apply, tspPaperQMaxPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] using
        Finset.le_sup' xQMax (Finset.mem_univ (5 : Fin 8))
  have hmax_lt : tspPaperWeights 1 5 < lMeasure xLMean (maxWeights 8) := by
    rw [lMeasure_maxWeights]
    have hle : tspPaperWeights 5 6 ≤ Finset.univ.sup' Finset.univ_nonempty xLMean := by
      simpa only [hLM_apply, tspPaperLMeanPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] using
        Finset.le_sup' xLMean (Finset.mem_univ (5 : Fin 8))
    have hlt : tspPaperWeights 1 5 < tspPaperWeights 5 6 := by linarith only [w15.2, w56.1]
    exact hlt.trans_le hle
  have hsq_lx : (270036 / 100 : ℝ) ≤ qMeasure xLMax (sqDevMatrix (maxWeights 8)) := by
    rw [← sum_sub_lMeasure_sq_eq_qMeasure, tspPaper_sum_univ_eight, hmax_lx]
    simp only [hLX_apply, tspPaperLMaxPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, w06, w54, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have d0 := (sq_sub_bounds w60.1 w60.2 w15.1 w15.2 (by norm_num)).1
    have d2 := (sq_sub_bounds w27.1 w27.2 w15.1 w15.2 (by norm_num)).1
    have d3 := (sq_sub_bounds w30.1 w30.2 w15.1 w15.2 (by norm_num)).1
    have d4 := (sq_sub_bounds w43.1 w43.2 w15.1 w15.2 (by norm_num)).1
    have d5 := (sq_sub_bounds w45.1 w45.2 w15.1 w15.2 (by norm_num)).1
    have d6 := (sq_sub_bounds w62.1 w62.2 w15.1 w15.2 (by norm_num)).1
    have d7 := (sq_sub_bounds w71.1 w71.2 w15.1 w15.2 (by norm_num)).1
    linarith only [d0, d2, d3, d4, d5, d6, d7]
  have hsq_qx : qMeasure xQMax (sqDevMatrix (maxWeights 8)) ≤ 246172 / 100 := by
    rw [← sum_sub_lMeasure_sq_eq_qMeasure, tspPaper_sum_univ_eight, hmax_qx]
    simp only [hQX_apply, tspPaperQMaxPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, w26, w32, w51, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have d0 := (sq_sub_bounds w07.1 w07.2 w15.1 w15.2 (by norm_num)).2
    have d1 := (sq_sub_bounds w13.1 w13.2 w15.1 w15.2 (by norm_num)).2
    have d2 := (sq_sub_bounds w62.1 w62.2 w15.1 w15.2 (by norm_num)).2
    have d3 := (sq_sub_bounds w23.1 w23.2 w15.1 w15.2 (by norm_num)).2
    have d4 := (sq_sub_bounds w45.1 w45.2 w15.1 w15.2 (by norm_num)).2
    have d6 := (sq_sub_bounds w60.1 w60.2 w15.1 w15.2 (by norm_num)).2
    have d7 := (sq_sub_bounds w74.1 w74.2 w15.1 w15.2 (by norm_num)).2
    linarith only [d0, d1, d2, d3, d4, d6, d7]
  have hsq_lm : (4225 : ℝ) ≤ qMeasure xLMean (sqDevMatrix (maxWeights 8)) := by
    rw [← sum_sub_lMeasure_sq_eq_qMeasure]
    have hmem : (xLMean 1 - lMeasure xLMean (maxWeights 8)) ^ 2 ≤
        ∑ i : Fin 8, (xLMean i - lMeasure xLMean (maxWeights 8)) ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (xLMean i - lMeasure xLMean (maxWeights 8)))
        (Finset.mem_univ (1 : Fin 8))
    have hx1 : xLMean 1 ≤ 22 := by
      rw [hLM_apply]
      simp only [tspPaperLMeanPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith only [w14.2]
    have hm87 : 87 ≤ lMeasure xLMean (maxWeights 8) := by
      rw [lMeasure_maxWeights]
      have h5 : tspPaperWeights 5 6 ≤ Finset.univ.sup' Finset.univ_nonempty xLMean := by
        simpa only [hLM_apply, tspPaperLMeanPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] using
          Finset.le_sup' xLMean (Finset.mem_univ (5 : Fin 8))
      linarith only [h5, w56.1]
    have hdiff : (65 : ℝ) ≤ lMeasure xLMean (maxWeights 8) - xLMean 1 := by
      linarith only [hx1, hm87]
    have hsq1 : (4225 : ℝ) ≤ (xLMean 1 - lMeasure xLMean (maxWeights 8)) ^ 2 := by
      rw [show (xLMean 1 - lMeasure xLMean (maxWeights 8)) ^ 2 =
        (lMeasure xLMean (maxWeights 8) - xLMean 1) ^ 2 by ring]
      nlinarith only [hdiff]
    exact hsq1.trans hmem
  refine ⟨by linarith only [hmean_lm, hmean_lx_lo], by linarith only [hmean_lx_hi, hmean_qx_lo],
    hmax_lx, hmax_qx, hmax_lx ▸ hmax_lt, by linarith only [hsq_qx, hsq_lx],
    by linarith only [hsq_qx, hsq_lm]⟩

end TSPPaper8Node

end TravelingSalesman

end Papers.arxiv_2503_18097
