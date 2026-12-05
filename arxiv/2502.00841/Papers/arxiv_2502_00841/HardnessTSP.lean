module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Papers.arxiv_2502_00841.Examples
public import Papers.arxiv_2502_00841.HardnessPermClique
public import Papers.arxiv_2502_00841.HardnessTight
public import CslibFrontier.Computability.Complexity.FineGrained.GraphProblems
public import CslibFrontier.Computability.Complexity.Problems.TSP
import Papers.arxiv_2502_00841.BravermanMosselAlgDefs
import CslibFrontier.Computability.Complexity.FineGrained.Reduction
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of `O(log n)` Position-Enhancement for TSP (`arXiv:2502.00841`, Section 4.2)

This module formalizes Proposition 4 (`prop:tsphard`) from Section 4.2 of Bampis, Escoffier,
Fotakis, Patsilinakos, and Xefteris (`arXiv:2502.00841`): for any unbounded function `f : ℕ → ℝ`,
`f(n) log₂ n`-Position-Enhanced Traveling Salesperson Problem (TSP) is not solvable in polynomial
time under the Exponential Time Hypothesis (ETH).

## Main definitions

* `Papers.arxiv_2502_00841.tspDistFn`: `Fin n → Fin n → ℕ` distance function extracted from a
  `Cslib.Complexity.TSPInstance`.
* `Papers.arxiv_2502_00841.IsMetricTSPInstance`: symmetric metric predicate (`d u u = 0`,
  `d u v = d v u`, triangle inequality, `2 ≤ n`).
* `Papers.arxiv_2502_00841.PromiseTSP`: the `f(n) log₂ n`-position-enhanced promise set for TSP,
  consisting of metric instances admitting an optimal cyclic tour `σStar` with displacement
  `|σStar i - i| ≤ f(n) log₂ n`.
* `Papers.arxiv_2502_00841.padTSP`: cloning city `0` to `max n N` cities at mutual distance `0`
  (`arXiv:2502.00841` Section 4.2, proof of Proposition 4).
* `Papers.arxiv_2502_00841.hcToMetricTSP`: linear-size polynomial-time reduction from `HamCycle`
  to symmetric metric `TSP`.

## Main results

* `Papers.arxiv_2502_00841.tsp_mem_iff_cyclicTspObj`: 1:1 equivalence between
  `Cslib.Complexity.TSP` and `cyclicTspObj (tspDistFn x) σ ≤ x.bound`.
* `Papers.arxiv_2502_00841.padTSP_spec`: cloning city `0` preserves metricity and the optimal
  cyclic TSP cost while admitting an `n`-close optimal tour starting at city `0`.
* `Papers.arxiv_2502_00841.decidableInSubexpTime_hamCycle_of_posEnhancedTSP`: unconditional
  subexponential complexity transfer from polynomial-time `f(n) log₂ n`-Position-Enhanced TSP to
  `2^{o(|V| + |E|)}` `HamCycle`.
* `Papers.arxiv_2502_00841.prop_tsphard`, `Papers.arxiv_2502_00841.prop_tsphard_monotone`:
  Section 4.2 Proposition 4 (`prop:tsphard`) under ETH.
* `Papers.arxiv_2502_00841.nondegenerate_witness_tsp`: explicit `n = 4`, `σ ≠ 1` non-degenerate
  witness for `TSP` and `PromiseTSP`.
-/

namespace Papers.arxiv_2502_00841

open Cslib.Complexity Filter Turing.MultiTapeTM

public section

/-! ### Bridge Between `Cslib.Complexity.TSP` and `cyclicTspObj` -/

/-- Distance matrix `Fin n → Fin n → ℕ` extracted from a `Cslib.Complexity.TSPInstance`. -/
def tspDistFn (x : TSPInstance) (u v : Fin x.dist.length) : ℕ :=
  TSP.dist x.dist u.val v.val

/-- Symmetric metric predicate for a `TSPInstance` with at least `2` cities. -/
def IsMetricTSPInstance (x : TSPInstance) : Prop :=
  2 ≤ x.dist.length ∧
  (∀ u : Fin x.dist.length, tspDistFn x u u = 0) ∧
  (∀ u v : Fin x.dist.length, tspDistFn x u v = tspDistFn x v u) ∧
  (∀ u v w : Fin x.dist.length, tspDistFn x u w ≤ tspDistFn x u v + tspDistFn x v w)

private theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem dist_map_map {α β : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → ℕ)
    {i j : ℕ} (hi : i < l₁.length) (hj : j < l₂.length) :
    TSP.dist (l₁.map fun a ↦ l₂.map fun b ↦ f a b) i j = f l₁[i] l₂[j] := by
  dsimp only [TSP.dist]
  rw [getD_eq_getElem_of_lt (l₁.map fun a ↦ l₂.map fun b ↦ f a b) [] (by simp [hi]),
    List.getElem_map, getD_eq_getElem_of_lt (l₂.map fun b ↦ f l₁[i] b) 0 (by simp [hj]),
    List.getElem_map]

/-- Explicit 1:1 bridge between `Cslib.Complexity.TSP` and `cyclicTspObj` on `Fin x.dist.length`. -/
theorem tsp_mem_iff_cyclicTspObj (x : TSPInstance) :
    x ∈ TSP ↔ ∃ σ : Equiv.Perm (Fin x.dist.length), cyclicTspObj (tspDistFn x) σ ≤ x.bound := by
  set n := x.dist.length
  constructor
  · rintro ⟨p, hp, hlen⟩
    have hplen : p.length = n := by rw [hp.length_eq, List.length_range]
    have hnd : p.Nodup := hp.nodup_iff.mpr List.nodup_range
    have hlt : ∀ a ∈ p, a < n := fun a ha ↦ List.mem_range.mp (hp.subset ha)
    let f : Fin n → Fin n := fun i ↦ ⟨p[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have hval : p[i.val]'(by omega) = p[j.val]'(by omega) := congrArg Fin.val hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, ?_⟩
    suffices hEq : cyclicTspObj (tspDistFn x) σ = TSP.tourLength x.dist p by omega
    rw [cyclicTspObj_eq, TSP.tourLength_eq_sum]
    have hlen_list : ((List.range p.length).map fun k ↦
        TSP.dist x.dist ((p ++ p.take 1).getD k 0) ((p ++ p.take 1).getD (k + 1) 0)).sum =
        ∑ i : Fin n, TSP.dist x.dist ((p ++ p.take 1).getD i.val 0)
          ((p ++ p.take 1).getD (i.val + 1) 0) := by
      rw [← Fin.sum_univ_getElem]
      have hL : ((List.range p.length).map fun k ↦
          TSP.dist x.dist ((p ++ p.take 1).getD k 0) ((p ++ p.take 1).getD (k + 1) 0)).length =
          n := by simp [hplen]
      let e : Fin _ ≃ Fin n := finCongr hL
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e]
    rw [hlen_list]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hn_pos : 0 < n := Fin.pos i
    have hcur : (p ++ p.take 1).getD i.val 0 = (σ i).val := by
      rw [getD_eq_getElem_of_lt _ _ (by simp [hplen]; omega), List.getElem_append_left (by omega)]
      rfl
    have hnxt : (p ++ p.take 1).getD (i.val + 1) 0 =
        (σ ⟨(i.val + 1) % x.dist.length, Nat.mod_lt _ hn_pos⟩).val := by
      have hmod_lt : (i.val + 1) % x.dist.length < p.length := by
        rw [hplen]; exact Nat.mod_lt _ hn_pos
      by_cases hlt1 : i.val + 1 < x.dist.length
      · rw [getD_eq_getElem_of_lt _ _ (by simp [hplen]; omega),
          List.getElem_append_left (by omega)]
        change p[i.val + 1]'(by omega) = p[(i.val + 1) % x.dist.length]'hmod_lt
        congr 1; exact (Nat.mod_eq_of_lt hlt1).symm
      · have heq : i.val + 1 = x.dist.length := by omega
        have hmod : (i.val + 1) % x.dist.length = 0 := by rw [heq, Nat.mod_self]
        rw [getD_eq_getElem_of_lt _ _ (by simp [hplen]; omega),
          List.getElem_append_right (by omega)]
        have hsub : i.val + 1 - p.length = 0 := by omega
        simp only [hsub, List.getElem_take]
        change p[0]'(by omega) = p[(i.val + 1) % x.dist.length]'hmod_lt
        congr 1; exact hmod.symm
    simp only [tspDistFn, hcur, hnxt]
  · rintro ⟨σ, hle⟩
    let p : List ℕ := (List.finRange n).map fun i ↦ (σ i).val
    have hperm : p.Perm (List.range n) := by
      have hnd : p.Nodup := by
        refine (List.nodup_finRange n).map ?_
        intro i j hij
        exact σ.injective (Fin.ext hij)
      refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun k ↦ ?_
      simp only [p, List.mem_map, List.mem_finRange, true_and, List.mem_range]
      constructor
      · rintro ⟨i, rfl⟩; exact (σ i).isLt
      · intro hk; exact ⟨σ.symm ⟨k, hk⟩, by simp⟩
    refine ⟨p, hperm, ?_⟩
    suffices hEq : TSP.tourLength x.dist p = cyclicTspObj (tspDistFn x) σ by omega
    rw [TSP.tourLength_eq_sum, cyclicTspObj_eq]
    have hplen : p.length = n := by simp [p]
    have hlen_list : ((List.range p.length).map fun k ↦
        TSP.dist x.dist ((p ++ p.take 1).getD k 0) ((p ++ p.take 1).getD (k + 1) 0)).sum =
        ∑ i : Fin x.dist.length, TSP.dist x.dist ((p ++ p.take 1).getD i.val 0)
          ((p ++ p.take 1).getD (i.val + 1) 0) := by
      rw [← Fin.sum_univ_getElem]
      have hL : ((List.range p.length).map fun k ↦
          TSP.dist x.dist ((p ++ p.take 1).getD k 0) ((p ++ p.take 1).getD (k + 1) 0)).length =
          x.dist.length := by simp [hplen, n]
      let e : Fin _ ≃ Fin x.dist.length := finCongr hL
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e]
    rw [hlen_list]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hn_pos : 0 < x.dist.length := Fin.pos i
    have hcur : (p ++ p.take 1).getD i.val 0 = (σ i).val := by
      rw [getD_eq_getElem_of_lt _ _ (by simp [hplen, n]; omega),
        List.getElem_append_left (by omega)]
      simp [p]
    have hnxt : (p ++ p.take 1).getD (i.val + 1) 0 =
        (σ ⟨(i.val + 1) % x.dist.length, Nat.mod_lt _ hn_pos⟩).val := by
      by_cases hlt1 : i.val + 1 < x.dist.length
      · rw [getD_eq_getElem_of_lt _ _ (by simp [hplen, n]; omega),
          List.getElem_append_left (by omega)]
        simp [p, Nat.mod_eq_of_lt hlt1]
      · have heq : i.val + 1 = x.dist.length := by omega
        have hmod : (i.val + 1) % x.dist.length = 0 := by rw [heq, Nat.mod_self]
        rw [getD_eq_getElem_of_lt _ _ (by simp [hplen, n]; omega),
          List.getElem_append_right (by omega)]
        have hsub : i.val + 1 - p.length = 0 := by omega
        simp only [hsub, List.getElem_take]
        simp [p, hmod]
    simp only [tspDistFn, hcur, hnxt]

/-! ### `f(n) log₂ n`-Position-Enhanced TSP Promise & City-0 Cloning -/

/-- Promise set for `f(n) log₂ n`-Position-Enhanced TSP (`arXiv:2502.00841` Section 4.2,
Proposition 4): metric TSP instances admitting an optimal cyclic tour `σStar` with
`|σStar i - i| ≤ f(n) log₂ n` for every position `i`. -/
def PromiseTSP (f : ℕ → ℝ) : Set TSPInstance :=
  {x | IsMetricTSPInstance x ∧
    ∃ σStar : Equiv.Perm (Fin x.dist.length),
      IsOptimalMin (cyclicTspObj (tspDistFn x)) σStar ∧
      ∀ i : Fin x.dist.length,
        (Int.natAbs (((σStar i).val : ℤ) - (i.val : ℤ)) : ℝ) ≤
          f x.dist.length * Real.logb 2 (x.dist.length : ℝ)}

/-- City-0 cloning construction (`arXiv:2502.00841` Section 4.2, proof of Proposition 4):
clones city `0` into `max n N - n` dummy cities at distance `0` from city `0` and from each other,
preserving distances to all other cities. -/
def padTSP (x : TSPInstance) (N : ℕ) : TSPInstance :=
  let n := x.dist.length
  let M := max n N
  let D' := (List.range M).map fun a ↦
    (List.range M).map fun b ↦
      if ((decide (a = 0) || decide (n ≤ a)) && (decide (b = 0) || decide (n ≤ b))) then 0
      else TSP.dist x.dist (if a < n then a else 0) (if b < n then b else 0)
  ⟨D', x.bound⟩

private theorem padTSP_dist_length (x : TSPInstance) (N : ℕ) :
    (padTSP x N).dist.length = max x.dist.length N := by
  simp [padTSP]

private theorem padTSP_dist_eq (x : TSPInstance) (N : ℕ) {a b : ℕ}
    (ha : a < max x.dist.length N) (hb : b < max x.dist.length N) :
    TSP.dist (padTSP x N).dist a b =
      if (a = 0 ∨ x.dist.length ≤ a) ∧ (b = 0 ∨ x.dist.length ≤ b) then 0
      else TSP.dist x.dist (if a < x.dist.length then a else 0)
        (if b < x.dist.length then b else 0) := by
  unfold padTSP
  dsimp only
  rw [dist_map_map (List.range (max x.dist.length N)) (List.range (max x.dist.length N)) _
    (by simp [ha]) (by simp [hb]), List.getElem_range, List.getElem_range]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

/-- Cyclic rotation of a permutation on `Fin m` by offset `s`. -/
private noncomputable def rotatePerm {m : ℕ} (s : Fin m) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin m) :=
  let hm : 0 < m := Fin.pos s
  let rot : Equiv.Perm (Fin m) :=
    Equiv.ofBijective (fun i : Fin m ↦ ⟨(i.val + s.val) % m, Nat.mod_lt _ hm⟩)
      (Finite.injective_iff_bijective.mp fun i j hij ↦ by
        have hval : (i.val + s.val) % m = (j.val + s.val) % m := congrArg Fin.val hij
        have h1 : (i.val + s.val) % m = if i.val + s.val < m then i.val + s.val
            else i.val + s.val - m := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : (j.val + s.val) % m = if j.val + s.val < m then j.val + s.val
            else j.val + s.val - m := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hval
        split_ifs at hval <;> exact Fin.ext (by omega))
  rot.trans σ

private theorem cyclicTspObj_rotatePerm {m : ℕ} (d : Fin m → Fin m → ℕ)
    (s : Fin m) (σ : Equiv.Perm (Fin m)) :
    cyclicTspObj d (rotatePerm s σ) = cyclicTspObj d σ := by
  have hm : 0 < m := Fin.pos s
  let rot : Equiv.Perm (Fin m) :=
    Equiv.ofBijective (fun i : Fin m ↦ ⟨(i.val + s.val) % m, Nat.mod_lt _ hm⟩)
      (Finite.injective_iff_bijective.mp fun i j hij ↦ by
        have hval : (i.val + s.val) % m = (j.val + s.val) % m := congrArg Fin.val hij
        have h1 : (i.val + s.val) % m = if i.val + s.val < m then i.val + s.val
            else i.val + s.val - m := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : (j.val + s.val) % m = if j.val + s.val < m then j.val + s.val
            else j.val + s.val - m := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hval
        split_ifs at hval <;> exact Fin.ext (by omega))
  rw [cyclicTspObj_eq, cyclicTspObj_eq,
    ← Equiv.sum_comp rot (fun j : Fin m ↦ d (σ j) (σ ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : rotatePerm s σ i = σ (rot i) := rfl
  have h2 : rotatePerm s σ ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ =
      σ ⟨((rot i).val + 1) % m, Nat.mod_lt _ hm⟩ := by
    change σ ⟨((i.val + 1) % m + s.val) % m, _⟩ = σ ⟨((i.val + s.val) % m + 1) % m, _⟩
    congr 1; apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  rw [h1, h2]

/-- Core specification of `padTSP` (`arXiv:2502.00841` Section 4.2, proof of Proposition 4):
cloning city `0` into `N - n` dummy cities preserves metricity and the exact minimum cyclic TSP
cost, while extending any tour of `x` to an `n`-close tour of `padTSP x N` of the same cost. -/
theorem padTSP_spec (x : TSPInstance) {N : ℕ} (hx : IsMetricTSPInstance x)
    (hN : x.dist.length ≤ N) :
    IsMetricTSPInstance (padTSP x N) ∧
    (∀ σ : Equiv.Perm (Fin x.dist.length),
      ∃ σ' : Equiv.Perm (Fin (padTSP x N).dist.length),
        cyclicTspObj (tspDistFn (padTSP x N)) σ' = cyclicTspObj (tspDistFn x) σ ∧
        IsKClose x.dist.length σ') ∧
    (∀ τ : Equiv.Perm (Fin (padTSP x N).dist.length),
      ∃ σ : Equiv.Perm (Fin x.dist.length),
        cyclicTspObj (tspDistFn x) σ ≤ cyclicTspObj (tspDistFn (padTSP x N)) τ) := by
  obtain ⟨hn2, hdiag, hsymm, htri⟩ := hx
  set n := x.dist.length
  set M := (padTSP x N).dist.length
  have hMN : M = N := by dsimp only [M]; rw [padTSP_dist_length, max_eq_right hN]
  have hnM : n ≤ M := by omega
  have h0n : 0 < n := by omega
  have h0M : 0 < M := by omega
  let proj : Fin M → Fin n := fun a ↦ if ha : a.val < n then ⟨a.val, ha⟩ else ⟨0, h0n⟩
  have hdist_proj : ∀ a b : Fin M,
      tspDistFn (padTSP x N) a b = tspDistFn x (proj a) (proj b) := by
    intro a b
    have hpa_val : (proj a).val = if a.val < x.dist.length then a.val else 0 := by
      dsimp only [proj]; split_ifs <;> rfl
    have hpb_val : (proj b).val = if b.val < x.dist.length then b.val else 0 := by
      dsimp only [proj]; split_ifs <;> rfl
    dsimp only [tspDistFn]
    rw [padTSP_dist_eq x N (by rw [← padTSP_dist_length]; exact a.isLt)
      (by rw [← padTSP_dist_length]; exact b.isLt)]
    by_cases hcond : (a.val = 0 ∨ x.dist.length ≤ a.val) ∧ (b.val = 0 ∨ x.dist.length ≤ b.val)
    · simp only [hcond]
      have hpa : proj a = ⟨0, h0n⟩ := Fin.ext (by
        dsimp only; rw [hpa_val]; split_ifs <;> omega)
      have hpb : proj b = ⟨0, h0n⟩ := Fin.ext (by
        dsimp only; rw [hpb_val]; split_ifs <;> omega)
      rw [hpa, hpb]
      exact (hdiag ⟨0, h0n⟩).symm
    · simp only [hcond, ↓reduceIte, hpa_val, hpb_val]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by omega, fun u ↦ ?_, fun u v ↦ ?_, fun u v w ↦ ?_⟩
    · rw [hdist_proj]; exact hdiag (proj u)
    · rw [hdist_proj, hdist_proj]; exact hsymm (proj u) (proj v)
    · rw [hdist_proj, hdist_proj, hdist_proj]; exact htri (proj u) (proj v) (proj w)
  · intro σ
    let σ₀ : Equiv.Perm (Fin n) := rotatePerm (σ.symm ⟨0, h0n⟩) σ
    have hσ₀_0 : σ₀ ⟨0, h0n⟩ = ⟨0, h0n⟩ := by
      change σ ⟨(0 + (σ.symm ⟨0, h0n⟩).val) % n, _⟩ = ⟨0, h0n⟩
      have hmod : (0 + (σ.symm ⟨0, h0n⟩).val) % n = (σ.symm ⟨0, h0n⟩).val := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (σ.symm ⟨0, h0n⟩).isLt
      have hfin : (⟨(0 + (σ.symm ⟨0, h0n⟩).val) % n, Nat.mod_lt _ h0n⟩ : Fin n) =
          σ.symm ⟨0, h0n⟩ := Fin.ext hmod
      rw [hfin, Equiv.apply_symm_apply]
    let σ' : Equiv.Perm (Fin M) := extendPermId hnM σ₀
    refine ⟨σ', ?_, extendPermId_isKClose hnM σ₀⟩
    rw [← cyclicTspObj_rotatePerm (tspDistFn x) (σ.symm ⟨0, h0n⟩) σ]
    change cyclicTspObj (tspDistFn (padTSP x N)) σ' = cyclicTspObj (tspDistFn x) σ₀
    rw [cyclicTspObj_eq, cyclicTspObj_eq]
    have hterm_ge : ∀ i : Fin M, n ≤ i.val →
        tspDistFn (padTSP x N) (σ' i) (σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩) = 0 := by
      intro i hi
      rw [hdist_proj]
      have hpi : proj (σ' i) = ⟨0, h0n⟩ := by
        have hv : (σ' i).val = i.val := extendPermId_ge hnM σ₀ i hi
        have hnot : ¬(σ' i).val < n := by omega
        dsimp only [proj]; simp only [hnot, ↓reduceDIte]
      have hpn : proj (σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩) = ⟨0, h0n⟩ := by
        by_cases hlt1 : i.val + 1 < M
        · have hv : (σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩).val = i.val + 1 := by
            rw [extendPermId_ge hnM σ₀ _ (by simp [Nat.mod_eq_of_lt hlt1]; omega)]
            simp [Nat.mod_eq_of_lt hlt1]
          have hnot : ¬(σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩).val < n := by omega
          dsimp only [proj]; simp only [hnot, ↓reduceDIte]
        · have hmod : (i.val + 1) % M = 0 := by
            have : i.val + 1 = M := by omega
            rw [this, Nat.mod_self]
          have hv : (σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩).val = 0 := by
            rw [extendPermId_lt hnM σ₀ _ (by simp [hmod]; omega)]
            have h0eq : (⟨(i.val + 1) % M, by omega⟩ : Fin n) = ⟨0, h0n⟩ := Fin.ext hmod
            rw [h0eq, hσ₀_0]
          have hlt0 : (σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩).val < n := by omega
          dsimp only [proj]; simp only [hlt0, ↓reduceDIte]; exact Fin.ext hv
      rw [hpi, hpn]; exact hdiag ⟨0, h0n⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin M ↦ i.val < n)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun i hi ↦ (⟨i.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi⟩ : Fin n))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ heq; exact Fin.ext (by have hv := congrArg Fin.val heq; exact hv)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩,
          Fin.ext rfl⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hdist_proj]
        have hpi : proj (σ' i) = σ₀ ⟨i.val, hi⟩ := by
          have hv : (σ' i).val = (σ₀ ⟨i.val, hi⟩).val := extendPermId_lt hnM σ₀ i hi
          have hlt' : (σ' i).val < n := by omega
          dsimp only [proj]; simp only [hlt', ↓reduceDIte]; exact Fin.ext hv
        have hpn : proj (σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩) =
            σ₀ ⟨(i.val + 1) % n, Nat.mod_lt _ h0n⟩ := by
          by_cases hlt1 : i.val + 1 < n
          · have hmodM : (i.val + 1) % M = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hmodn : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt1
            have hv : (σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩).val =
                (σ₀ ⟨(i.val + 1) % n, Nat.mod_lt _ h0n⟩).val := by
              rw [extendPermId_lt hnM σ₀ _ (by simp [hmodM, hlt1])]
              congr 2; exact Fin.ext (by dsimp only; omega)
            have hlt' : (σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩).val < n := by omega
            dsimp only [proj]; simp only [hlt', ↓reduceDIte]; exact Fin.ext hv
          · have hieq : i.val + 1 = n := by omega
            have hmodn : (i.val + 1) % n = 0 := by rw [hieq, Nat.mod_self]
            have h0eq : (⟨(i.val + 1) % n, Nat.mod_lt _ h0n⟩ : Fin n) = ⟨0, h0n⟩ :=
              Fin.ext hmodn
            rw [h0eq, hσ₀_0]
            by_cases hnlt : n < M
            · have hmodM : (i.val + 1) % M = n := by rw [hieq, Nat.mod_eq_of_lt hnlt]
              have hv : (σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩).val = n := by
                rw [extendPermId_ge hnM σ₀ _ (by simp [hmodM])]
                exact hmodM
              have hnot : ¬(σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩).val < n := by omega
              dsimp only [proj]; simp only [hnot, ↓reduceDIte]
            · have hMn : i.val + 1 = M := by omega
              have hmodM : (i.val + 1) % M = 0 := by rw [hMn, Nat.mod_self]
              have hv : (σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩).val = 0 := by
                rw [extendPermId_lt hnM σ₀ _ (by simp [hmodM]; omega)]
                have hfin : (⟨(i.val + 1) % M, by omega⟩ : Fin n) = ⟨0, h0n⟩ := Fin.ext hmodM
                rw [hfin, hσ₀_0]
              have hlt0 : (σ' ⟨(i.val + 1) % M, Nat.mod_lt _ h0M⟩).val < n := by omega
              dsimp only [proj]; simp only [hlt0, ↓reduceDIte]; exact Fin.ext hv
        rw [hpi, hpn]
    · intro i _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hterm_ge i hnot
  · intro τ
    let τ₀ : Equiv.Perm (Fin M) := rotatePerm (τ.symm ⟨0, h0M⟩) τ
    have hτ₀_0 : τ₀ ⟨0, h0M⟩ = ⟨0, h0M⟩ := by
      change τ ⟨(0 + (τ.symm ⟨0, h0M⟩).val) % M, _⟩ = ⟨0, h0M⟩
      have hmod : (0 + (τ.symm ⟨0, h0M⟩).val) % M = (τ.symm ⟨0, h0M⟩).val := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (τ.symm ⟨0, h0M⟩).isLt
      have hfin : (⟨(0 + (τ.symm ⟨0, h0M⟩).val) % M, Nat.mod_lt _ h0M⟩ : Fin M) =
          τ.symm ⟨0, h0M⟩ := Fin.ext hmod
      rw [hfin, Equiv.apply_symm_apply]
    let σ : Equiv.Perm (Fin n) := sortByKey fun u : Fin n ↦ (τ₀.symm ⟨u.val, by omega⟩).val
    refine ⟨σ, ?_⟩
    rw [← cyclicTspObj_rotatePerm (tspDistFn (padTSP x N)) (τ.symm ⟨0, h0M⟩) τ]
    change cyclicTspObj (tspDistFn x) σ ≤ cyclicTspObj (tspDistFn (padTSP x N)) τ₀
    let pos : Fin n → Fin M := fun k ↦ τ₀.symm ⟨(σ k).val, by omega⟩
    have hpos_mono : ∀ k₁ k₂ : Fin n, k₁ < k₂ → pos k₁ < pos k₂ := by
      intro k₁ k₂ hlt
      have hle : (pos k₁).val ≤ (pos k₂).val :=
        sortByKey_mono (fun u : Fin n ↦ (τ₀.symm ⟨u.val, by omega⟩).val) hlt
      have hne : pos k₁ ≠ pos k₂ := fun heq ↦ by
        have h1 := τ₀.symm.injective heq
        have h2 : σ k₁ = σ k₂ := Fin.ext (by have hv := congrArg Fin.val h1; exact hv)
        exact hlt.ne (σ.injective h2)
      exact lt_of_le_of_ne hle hne
    have hpos_0 : pos ⟨0, h0n⟩ = ⟨0, h0M⟩ := by
      have h0_pos : τ₀.symm ⟨0, h0M⟩ = ⟨0, h0M⟩ := by
        have h := congrArg τ₀.symm hτ₀_0
        rw [Equiv.symm_apply_apply] at h
        exact h.symm
      by_contra hne
      have hlt : (⟨0, h0M⟩ : Fin M) < pos ⟨0, h0n⟩ :=
        Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv)
      let k₀ : Fin n := σ.symm ⟨0, h0n⟩
      have hpos_k₀ : pos k₀ = ⟨0, h0M⟩ := by
        dsimp only [pos, k₀]
        simp only [Equiv.apply_symm_apply]
        exact h0_pos
      have hk₀_pos : (⟨0, h0n⟩ : Fin n) < k₀ := by
        by_contra hle
        have hk0 : k₀.val = 0 := by
          have : ¬(0 < k₀.val) := hle
          omega
        have : k₀ = ⟨0, h0n⟩ := Fin.ext hk0
        rw [this] at hpos_k₀
        exact hne hpos_k₀
      have hlt' := hpos_mono ⟨0, h0n⟩ k₀ hk₀_pos
      rw [hpos_k₀] at hlt'
      exact lt_asymm hlt hlt'
    let nextEnd : Fin n → ℕ := fun k ↦
      if h : k.val + 1 < n then (pos ⟨k.val + 1, h⟩).val else M
    have hpos_lt_next : ∀ k : Fin n, (pos k).val < nextEnd k := by
      intro k
      dsimp only [nextEnd]
      split_ifs with h
      · exact hpos_mono k ⟨k.val + 1, h⟩ (show k.val < k.val + 1 by omega)
      · exact (pos k).isLt
    let I : Fin n → Finset (Fin M) := fun k ↦
      Finset.univ.filter fun r : Fin M ↦ (pos k).val ≤ r.val ∧ r.val < nextEnd k
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) I := by
      intro k₁ _ k₂ _ hne
      change Disjoint (I k₁) (I k₂)
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle_next : nextEnd k₁ ≤ (pos k₂).val := by
          have hk1 : k₁.val + 1 < n := by omega
          dsimp only [nextEnd]
          simp only [hk1, ↓reduceDIte]
          rcases eq_or_lt_of_le (show k₁.val + 1 ≤ k₂.val by omega) with heq | hlt'
          · have : (⟨k₁.val + 1, by omega⟩ : Fin n) = k₂ := Fin.ext heq
            rw [this]
          · exact le_of_lt (hpos_mono ⟨k₁.val + 1, by omega⟩ k₂ hlt')
        omega
      · have hle_next : nextEnd k₂ ≤ (pos k₁).val := by
          have hk2 : k₂.val + 1 < n := by omega
          dsimp only [nextEnd]
          simp only [hk2, ↓reduceDIte]
          rcases eq_or_lt_of_le (show k₂.val + 1 ≤ k₁.val by omega) with heq | hlt'
          · have : (⟨k₂.val + 1, by omega⟩ : Fin n) = k₁ := Fin.ext heq
            rw [this]
          · exact le_of_lt (hpos_mono ⟨k₂.val + 1, by omega⟩ k₁ hlt')
        omega
    have hbiUnion : (Finset.univ : Finset (Fin n)).biUnion I = Finset.univ := by
      ext r
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ (pos k).val ≤ r.val
      have hSne : S.Nonempty := ⟨⟨0, h0n⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpos_0]; exact Nat.zero_le _⟩⟩
      let k := S.max' hSne
      have hkS : k ∈ S := Finset.max'_mem S hSne
      have hk_le : (pos k).val ≤ r.val := (Finset.mem_filter.mp hkS).2
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_le, ?_⟩⟩
      dsimp only [nextEnd]
      split_ifs with h
      · by_contra hge
        push Not at hge
        have hmem : (⟨k.val + 1, h⟩ : Fin n) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        have hmax := Finset.le_max' S ⟨k.val + 1, h⟩ hmem
        change k.val + 1 ≤ k.val at hmax
        omega
      · exact r.isLt
    have hseg : ∀ k : Fin n,
        tspDistFn x (σ k) (σ ⟨(k.val + 1) % n, Nat.mod_lt _ h0n⟩) ≤
          ∑ r ∈ I k, tspDistFn (padTSP x N) (τ₀ r) (τ₀ ⟨(r.val + 1) % M, Nat.mod_lt _ h0M⟩) := by
      intro k
      have htele : ∀ m : ℕ,
          tspDistFn x (proj (τ₀ (pos k)))
            (proj (τ₀ ⟨((pos k).val + m) % M, Nat.mod_lt _ h0M⟩)) ≤
            ∑ t ∈ Finset.range m,
              tspDistFn x (proj (τ₀ ⟨((pos k).val + t) % M, Nat.mod_lt _ h0M⟩))
                (proj (τ₀ ⟨((pos k).val + (t + 1)) % M, Nat.mod_lt _ h0M⟩)) := by
        intro m
        induction m with
        | zero =>
          simp only [add_zero, Finset.range_zero, Finset.sum_empty]
          have hfin : (⟨(pos k).val % M, Nat.mod_lt _ h0M⟩ : Fin M) = pos k :=
            Fin.ext (Nat.mod_eq_of_lt (pos k).isLt)
          rw [hfin, hdiag]
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hstep := htri (proj (τ₀ (pos k)))
            (proj (τ₀ ⟨((pos k).val + m) % M, Nat.mod_lt _ h0M⟩))
            (proj (τ₀ ⟨((pos k).val + (m + 1)) % M, Nat.mod_lt _ h0M⟩))
          exact hstep.trans (Nat.add_le_add_right ih _)
      have hlen_le := hpos_lt_next k
      have hm_eq := htele (nextEnd k - (pos k).val)
      have hstart : proj (τ₀ (pos k)) = σ k := by
        dsimp only [pos]
        rw [Equiv.apply_symm_apply]
        have hlt' : (⟨(σ k).val, by omega⟩ : Fin M).val < n := (σ k).isLt
        dsimp only [proj]; simp only [hlt', ↓reduceDIte]
      have hend : proj (τ₀ ⟨((pos k).val + (nextEnd k - (pos k).val)) % M, Nat.mod_lt _ h0M⟩) =
          σ ⟨(k.val + 1) % n, Nat.mod_lt _ h0n⟩ := by
        have hfin_end : (⟨((pos k).val + (nextEnd k - (pos k).val)) % M, Nat.mod_lt _ h0M⟩ :
            Fin M) = pos ⟨(k.val + 1) % n, Nat.mod_lt _ h0n⟩ := by
          dsimp only [nextEnd]
          split_ifs with h
          · apply Fin.ext
            dsimp only
            have hltp : (pos k).val < (pos ⟨k.val + 1, h⟩).val :=
              hpos_mono k ⟨k.val + 1, h⟩ (show k.val < k.val + 1 by omega)
            have hadd : (pos k).val + ((pos ⟨k.val + 1, h⟩).val - (pos k).val) =
                (pos ⟨k.val + 1, h⟩).val := by omega
            rw [hadd, Nat.mod_eq_of_lt (pos ⟨k.val + 1, h⟩).isLt]
            congr 2; exact Fin.ext (Nat.mod_eq_of_lt h).symm
          · have hkeq : k.val + 1 = n := by omega
            have hmodn : (k.val + 1) % n = 0 := by rw [hkeq, Nat.mod_self]
            have h0eq : (⟨(k.val + 1) % n, Nat.mod_lt _ h0n⟩ : Fin n) = ⟨0, h0n⟩ :=
              Fin.ext hmodn
            rw [h0eq, hpos_0]
            apply Fin.ext
            dsimp only
            have hadd : (pos k).val + (M - (pos k).val) = M := by have := (pos k).isLt; omega
            rw [hadd, Nat.mod_self]
        rw [hfin_end]
        dsimp only [pos]
        rw [Equiv.apply_symm_apply]
        have hlt' : (⟨(σ ⟨(k.val + 1) % n, Nat.mod_lt _ h0n⟩).val, by omega⟩ : Fin M).val < n :=
          (σ _).isLt
        dsimp only [proj]; simp only [hlt', ↓reduceDIte]
      rw [hstart, hend] at hm_eq
      refine hm_eq.trans ?_
      have hneM : nextEnd k ≤ M := by
        dsimp only [nextEnd]; split_ifs with h
        · exact le_of_lt (pos ⟨k.val + 1, h⟩).isLt
        · exact le_rfl
      have hsum_eq : (∑ t ∈ Finset.range (nextEnd k - (pos k).val),
          tspDistFn x (proj (τ₀ ⟨((pos k).val + t) % M, Nat.mod_lt _ h0M⟩))
            (proj (τ₀ ⟨((pos k).val + (t + 1)) % M, Nat.mod_lt _ h0M⟩))) =
          ∑ r ∈ I k, tspDistFn (padTSP x N) (τ₀ r) (τ₀ ⟨(r.val + 1) % M, Nat.mod_lt _ h0M⟩) := by
        refine Finset.sum_bij (fun t ht ↦ (⟨(pos k).val + t, by
            rw [Finset.mem_range] at ht; omega⟩ : Fin M)) ?_ ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_range] at ht
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro t₁ _ t₂ _ heq
          have hv := congrArg Fin.val heq
          dsimp only at hv; omega
        · intro r hr
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨r.val - (pos k).val, Finset.mem_range.mpr (by omega),
            Fin.ext (by dsimp only; omega)⟩
        · intro t ht
          rw [Finset.mem_range] at ht
          rw [hdist_proj]
          have hf1 : (⟨((pos k).val + t) % M, Nat.mod_lt _ h0M⟩ : Fin M) =
              ⟨(pos k).val + t, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          have hf2 : (⟨((pos k).val + (t + 1)) % M, Nat.mod_lt _ h0M⟩ : Fin M) =
              ⟨(((pos k).val + t) + 1) % M, Nat.mod_lt _ h0M⟩ := Fin.ext (by ring_nf)
          rw [hf1, hf2]
      exact le_of_eq hsum_eq
    rw [cyclicTspObj_eq, cyclicTspObj_eq, ← hbiUnion, Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum fun k _ ↦ hseg k

/-- `padTSP` is computable in polynomial time when `N` is given in unary. -/
theorem computableInPolyTime_padTSP :
    ComputableInPolyTime (fun p : TSPInstance × ℕ ↦ padTSP p.1 p.2)
      (encPair encTSP encUnary) encTSP := by
  let encIn := encPair encTSP encUnary
  have hN : ComputableInPolyTime (fun p : TSPInstance × ℕ ↦ p.2) encIn encUnary :=
    ComputableInPolyTime.snd encTSP encUnary
  have hD : ComputableInPolyTime (fun p : TSPInstance × ℕ ↦ p.1.dist) encIn
      (encList (encList encNat)) := by fun_prop
  have hb : ComputableInPolyTime (fun p : TSPInstance × ℕ ↦ p.1.bound) encIn encNat := by
    fun_prop
  have hn : ComputableInPolyTime (fun p : TSPInstance × ℕ ↦ p.1.dist.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hD
  have hM : ComputableInPolyTime (fun p : TSPInstance × ℕ ↦ max p.1.dist.length p.2)
      encIn encUnary := ComputableInPolyTime.unary_max.comp (hn.prod hN)
  have hR : ComputableInPolyTime (fun p : TSPInstance × ℕ ↦ List.range (max p.1.dist.length p.2))
      encIn (encList encUnary) := ComputableInPolyTime.range.comp hM
  have hD' : ComputableInPolyTime (fun p : TSPInstance × ℕ ↦ (padTSP p.1 p.2).dist) encIn
      (encList (encList encNat)) := by
    unfold padTSP
    dsimp only
    refine ComputableInPolyTime.mapWithInput hR ?_
    let encA := encPair encIn encUnary
    refine ComputableInPolyTime.mapWithInput (hR.comp (ComputableInPolyTime.fst encIn encUnary)) ?_
    let encB := encPair encA encUnary
    have hpA : ComputableInPolyTime (fun q : ((TSPInstance × ℕ) × ℕ) × ℕ ↦ q.1) encB encA :=
      ComputableInPolyTime.fst encA encUnary
    have hpIn : ComputableInPolyTime (fun q : ((TSPInstance × ℕ) × ℕ) × ℕ ↦ q.1.1) encB encIn :=
      (ComputableInPolyTime.fst encIn encUnary).comp hpA
    have hpD : ComputableInPolyTime (fun q : ((TSPInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.1.dist)
        encB (encList (encList encNat)) := hD.comp hpIn
    have hpn : ComputableInPolyTime (fun q : ((TSPInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.1.dist.length)
        encB encUnary := hn.comp hpIn
    have hpa : ComputableInPolyTime (fun q : ((TSPInstance × ℕ) × ℕ) × ℕ ↦ q.1.2) encB encUnary :=
      (ComputableInPolyTime.snd encIn encUnary).comp hpA
    have hpb : ComputableInPolyTime (fun q : ((TSPInstance × ℕ) × ℕ) × ℕ ↦ q.2) encB encUnary :=
      ComputableInPolyTime.snd encA encUnary
    have hcond : ComputableInPolyTime
        (fun q : ((TSPInstance × ℕ) × ℕ) × ℕ ↦
          (decide (q.1.2 = 0) || decide (q.1.1.1.dist.length ≤ q.1.2)) &&
          (decide (q.2 = 0) || decide (q.1.1.1.dist.length ≤ q.2)))
        encB encBool :=
      ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.unary_eq' hpa (ComputableInPolyTime.const 0))
          (ComputableInPolyTime.unary_le' hpn hpa))
        (ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.unary_eq' hpb (ComputableInPolyTime.const 0))
          (ComputableInPolyTime.unary_le' hpn hpb))
    have ha' : ComputableInPolyTime
        (fun q : ((TSPInstance × ℕ) × ℕ) × ℕ ↦ if q.1.2 < q.1.1.1.dist.length then q.1.2 else 0)
        encB encUnary :=
      (ComputableInPolyTime.unary_lt' hpa hpn).ite_decide hpa (ComputableInPolyTime.const 0)
    have hb' : ComputableInPolyTime
        (fun q : ((TSPInstance × ℕ) × ℕ) × ℕ ↦ if q.2 < q.1.1.1.dist.length then q.2 else 0)
        encB encUnary :=
      (ComputableInPolyTime.unary_lt' hpb hpn).ite_decide hpb (ComputableInPolyTime.const 0)
    have hrow : ComputableInPolyTime
        (fun q : ((TSPInstance × ℕ) × ℕ) × ℕ ↦
          q.1.1.1.dist.getD (if q.1.2 < q.1.1.1.dist.length then q.1.2 else 0) [])
        encB (encList encNat) :=
      ComputableInPolyTime.listGetDWithInput hpD ha' []
    have hentry : ComputableInPolyTime
        (fun q : ((TSPInstance × ℕ) × ℕ) × ℕ ↦
          TSP.dist q.1.1.1.dist
            (if q.1.2 < q.1.1.1.dist.length then q.1.2 else 0)
            (if q.2 < q.1.1.1.dist.length then q.2 else 0))
        encB encNat :=
      ComputableInPolyTime.listGetDWithInput hrow hb' 0
    exact ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const 0) hentry
  have hmk : ComputableInPolyTime (fun p : TSPInstance × ℕ ↦
      (⟨(padTSP p.1 p.2).dist, p.1.bound⟩ : TSPInstance)) encIn encTSP :=
    encTSP_mk_polyTime hD' hb
  exact hmk

/-! ### Linear-Size Reduction `HamCycle → Metric TSP` & Proposition 4 (`prop:tsphard`) -/

/-- Linear-size polynomial-time reduction from `HamCycle` to symmetric metric `TSP` with diagonal
`0` and off-diagonal weights in `{1, 2}` (at least `2` cities on every input). -/
def hcToMetricTSP (G : Graph) : TSPInstance :=
  if G.distinctVertices.length < 3 then ⟨[[0, 2], [2, 0]], 0⟩
  else
    ⟨G.distinctVertices.map fun u ↦
      G.distinctVertices.map fun v ↦
        if decide (u ≤ v) && decide (v ≤ u) then 0 else if G.adjBool u v then 1 else 2,
     G.distinctVertices.length⟩

/-- Correctness, metricity, linear size, and polynomial-time computability of `hcToMetricTSP`. -/
theorem hcToMetricTSP_spec :
    ComputableInPolyTime hcToMetricTSP encGraph encTSP ∧
    (∀ G : Graph, IsMetricTSPInstance (hcToMetricTSP G)) ∧
    (∀ G : Graph, hcToMetricTSP G ∈ TSP ↔ G ∈ HamCycle) ∧
    (∀ G : Graph, (hcToMetricTSP G).dist.length ≤ G.vertices.length + G.edges.length + 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
      Graph.computableInPolyTime_distinctVertices
    have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hV
    have hrow : ComputableInPolyTime
        (fun p : Graph × ℕ ↦ p.1.distinctVertices.map fun v ↦
          if decide (p.2 ≤ v) && decide (v ≤ p.2) then 0 else if p.1.adjBool p.2 v then 1 else 2)
        (encPair encGraph encNat) (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput
        (hV.comp (ComputableInPolyTime.fst encGraph encNat)) ?_
      let encS := encPair (encPair encGraph encNat) encNat
      have hpG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1) encS encGraph :=
        (ComputableInPolyTime.fst encGraph encNat).comp (ComputableInPolyTime.fst _ encNat)
      have hpu : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2) encS encNat :=
        (ComputableInPolyTime.snd encGraph encNat).comp (ComputableInPolyTime.fst _ encNat)
      have hpv : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2) encS encNat :=
        ComputableInPolyTime.snd (encPair encGraph encNat) encNat
      have heq : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ ↦ decide (q.1.2 ≤ q.2) && decide (q.2 ≤ q.1.2)) encS encBool :=
        ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.binary_le' hpu hpv)
          (ComputableInPolyTime.binary_le' hpv hpu)
      have hadj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.adjBool q.1.2 q.2)
          encS encBool :=
        Graph.computableInPolyTime_adjBool.comp ((hpG.prod hpu).prod hpv)
      exact ComputableInPolyTime.ite' heq (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.ite' hadj (ComputableInPolyTime.const 1)
          (ComputableInPolyTime.const 2))
    unfold hcToMetricTSP
    exact (ComputableInPolyTime.unary_lt' hn (ComputableInPolyTime.const 3)).ite_decide
      (ComputableInPolyTime.const _)
      (encTSP_mk_polyTime (ComputableInPolyTime.mapWithInput hV hrow)
        (ComputableInPolyTime.unary_to_binary.comp hn))
  · intro G
    unfold hcToMetricTSP
    split_ifs with hlt
    · refine ⟨by decide, fun u ↦ ?_, fun u v ↦ ?_, fun u v w ↦ ?_⟩
      · fin_cases u <;> decide
      · fin_cases u <;> fin_cases v <;> decide
      · fin_cases u <;> fin_cases v <;> fin_cases w <;> decide
    · set V := G.distinctVertices
      have hnd : V.Nodup := G.nodup_distinctVertices
      have hentry : ∀ u v : Fin (V.map fun a ↦ V.map fun b ↦
          if decide (a ≤ b) && decide (b ≤ a) then 0 else if G.adjBool a b then 1 else 2).length,
          tspDistFn ⟨V.map fun a ↦ V.map fun b ↦
            if decide (a ≤ b) && decide (b ≤ a) then 0 else if G.adjBool a b then 1 else 2,
            V.length⟩ u v =
            if u = v then 0 else if G.adjBool (V[u.val]'(by simpa using u.isLt))
              (V[v.val]'(by simpa using v.isLt)) then 1 else 2 := by
        intro u v
        have hu : u.val < V.length := by simpa using u.isLt
        have hv : v.val < V.length := by simpa using v.isLt
        dsimp only [tspDistFn]
        rw [dist_map_map V V _ hu hv]
        have heq_iff : (decide (V[u.val] ≤ V[v.val]) && decide (V[v.val] ≤ V[u.val])) = true ↔
            u = v := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2⟩
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (le_antisymm h1 h2))
          · rintro rfl; exact ⟨le_rfl, le_rfl⟩
        by_cases huv : u = v
        · simp [huv]
        · have hfalse : (decide (V[u.val] ≤ V[v.val]) && decide (V[v.val] ≤ V[u.val])) = false :=
            Bool.eq_false_iff.mpr (fun h ↦ huv (heq_iff.mp h))
          simp [hfalse, huv]
      refine ⟨by simp; omega, fun u ↦ ?_, fun u v ↦ ?_, fun u v w ↦ ?_⟩
      · rw [hentry]; simp
      · rw [hentry, hentry]
        by_cases huv : u = v
        · subst huv; simp
        · have hvu : v ≠ u := Ne.symm huv
          simp only [huv, hvu, ↓reduceIte]
          have hsym : G.adjBool (V[u.val]'(by simpa using u.isLt))
              (V[v.val]'(by simpa using v.isLt)) =
              G.adjBool (V[v.val]'(by simpa using v.isLt))
              (V[u.val]'(by simpa using u.isLt)) := by
            rw [Bool.eq_iff_iff, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff]
            exact ⟨fun h ↦ G.toSimpleGraph.symm.symm _ _ h,
              fun h ↦ G.toSimpleGraph.symm.symm _ _ h⟩
          rw [hsym]
      · rw [hentry, hentry, hentry]
        by_cases huw : u = w
        · simp [huw]
        · by_cases huv : u = v
          · subst huv; simp [huw]
          · by_cases hvw : v = w
            · subst hvw; simp [huw]
            · simp only [huw, huv, hvw, ↓reduceIte]
              split_ifs <;> omega
  · intro G
    rw [← HamCycle.toTSP_mem_iff]
    unfold hcToMetricTSP HamCycle.toTSP
    split_ifs with hlt
    · constructor
      · rintro ⟨p, hp, hlen⟩
        have hcases : p = [0, 1] ∨ p = [1, 0] := by
          have h1 : p.length = 2 := by rw [hp.length_eq]; decide
          have h0mem : 0 ∈ p := hp.mem_iff.mpr (by decide)
          have h1mem : 1 ∈ p := hp.mem_iff.mpr (by decide)
          rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
          · simp at h1
          · simp at h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0mem h1mem
            rcases h0mem with rfl | rfl <;> rcases h1mem with h | h <;> simp_all
          · simp at h1
        rcases hcases with rfl | rfl <;> simp [TSP.tourLength, TSP.dist] at hlen
      · rintro ⟨p, hp, hlen⟩
        have hp1 : p = [0] := List.perm_singleton.mp hp
        subst hp1
        simp [TSP.tourLength, TSP.dist] at hlen
    · set V := G.distinctVertices
      have hnd : V.Nodup := G.nodup_distinctVertices
      have hsame : ∀ p : List ℕ, p.Perm (List.range V.length) →
          TSP.tourLength (V.map fun u ↦ V.map fun v ↦
            if decide (u ≤ v) && decide (v ≤ u) then 0 else if G.adjBool u v then 1 else 2) p =
          TSP.tourLength (V.map fun u ↦ V.map fun v ↦ if G.adjBool u v then 1 else 2) p := by
        intro p hp
        have hplen : p.length = V.length := by rw [hp.length_eq, List.length_range]
        have hpnd : p.Nodup := hp.nodup_iff.mpr List.nodup_range
        have hplt : ∀ a ∈ p, a < V.length := fun a ha ↦ List.mem_range.mp (hp.subset ha)
        rw [TSP.tourLength_eq_sum, TSP.tourLength_eq_sum]
        congr 1
        refine List.map_congr_left fun k hk ↦ ?_
        rw [List.mem_range] at hk
        set a := (p ++ p.take 1).getD k 0
        set b := (p ++ p.take 1).getD (k + 1) 0
        have ha : a < V.length := by
          dsimp only [a]
          rw [getD_eq_getElem_of_lt _ _ (by simp [hplen]; omega),
            List.getElem_append_left (by omega)]
          exact hplt _ (List.getElem_mem _)
        have hb : b < V.length := by
          dsimp only [b]
          by_cases hk1 : k + 1 < p.length
          · rw [getD_eq_getElem_of_lt _ _ (by simp [hplen]; omega),
              List.getElem_append_left hk1]
            exact hplt _ (List.getElem_mem _)
          · rw [getD_eq_getElem_of_lt _ _ (by simp [hplen]; omega),
              List.getElem_append_right (by omega)]
            have hsub : k + 1 - p.length = 0 := by omega
            simp only [hsub, List.getElem_take]
            exact hplt _ (List.getElem_mem (by omega))
        have hab : a ≠ b := by
          dsimp only [a, b]
          by_cases hk1 : k + 1 < p.length
          · rw [getD_eq_getElem_of_lt _ _ (by simp [hplen]; omega),
              List.getElem_append_left (by omega),
              getD_eq_getElem_of_lt _ _ (by simp [hplen]; omega),
              List.getElem_append_left hk1]
            intro heq
            have := (List.Nodup.getElem_inj_iff hpnd).mp heq
            omega
          · rw [getD_eq_getElem_of_lt _ _ (by simp [hplen]; omega),
              List.getElem_append_left (by omega),
              getD_eq_getElem_of_lt _ _ (by simp [hplen]; omega),
              List.getElem_append_right (by omega)]
            have hsub : k + 1 - p.length = 0 := by omega
            simp only [hsub, List.getElem_take]
            intro heq
            have := (List.Nodup.getElem_inj_iff hpnd).mp heq
            omega
        rw [dist_map_map V V _ ha hb, dist_map_map V V _ ha hb]
        have hVne : V[a] ≠ V[b] := fun heq ↦ hab ((List.Nodup.getElem_inj_iff hnd).mp heq)
        have hfalse : (decide (V[a] ≤ V[b]) && decide (V[b] ≤ V[a])) = false :=
          Bool.eq_false_iff.mpr fun h ↦ by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact hVne (le_antisymm h.1 h.2)
        simp [hfalse]
      simp only [TSP, Set.mem_ofPred_eq, List.length_map]
      exact exists_congr fun p ↦ and_congr_right fun hp ↦ by rw [hsame p hp]
  · intro G
    unfold hcToMetricTSP
    split_ifs
    · dsimp only [List.length]; omega
    · simp only [List.length_map]
      have h1 : G.distinctVertices.length ≤ G.vertices.length := by
        rw [Graph.length_distinctVertices]
        exact List.toFinset_card_le _
      omega

private theorem computableInPolyTime_congr_tsp {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTime f encA encB) (h : ∀ a, f a = g a) :
    ComputableInPolyTime g encA encB :=
  (funext h) ▸ hf

private theorem computableInPolyTime_hcToMetricTSP_len :
    ComputableInPolyTime (fun G : Graph ↦ (hcToMetricTSP G).dist.length) encGraph encUnary := by
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  refine computableInPolyTime_congr_tsp
    ((ComputableInPolyTime.unary_lt' hn (ComputableInPolyTime.const 3)).ite_decide
      (ComputableInPolyTime.const 2) hn) fun G ↦ ?_
  unfold hcToMetricTSP
  split_ifs <;> simp

private theorem computableInPolyTime_padHcTSP :
    ComputableInPolyTime (fun p : Graph × ℕ ↦ padTSP (hcToMetricTSP p.1) p.2)
      (encPair encGraph encUnary) encTSP := by
  have h1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ hcToMetricTSP p.1)
      (encPair encGraph encUnary) encTSP :=
    hcToMetricTSP_spec.1.comp (ComputableInPolyTime.fst encGraph encUnary)
  have h2 : ComputableInPolyTime (fun p : Graph × ℕ ↦ (hcToMetricTSP p.1, p.2))
      (encPair encGraph encUnary) (encPair encTSP encUnary) :=
    h1.prod (ComputableInPolyTime.snd encGraph encUnary)
  exact computableInPolyTime_congr_tsp (computableInPolyTime_padTSP.comp h2) fun _ ↦ rfl

/-- **Unconditional subexponential complexity transfer (`prop:tsphard`, Proposition 4)**:
for any unbounded function `f : ℕ → ℝ` (`Tendsto f atTop atTop`), if `f(n) log₂ n`-Position-Enhanced
TSP is solvable in polynomial time (even merely on the promise set `PromiseTSP f`), then `HamCycle`
is decidable in time `2^{o(|V| + |E|)}`. -/
theorem decidableInSubexpTime_hamCycle_of_posEnhancedTSP {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop)
    (hsol : SolvableInPolyTimeOn encTSP (PromiseTSP f) TSP) :
    DecidableInSubexpTime HamCycle encGraph (fun G ↦ G.vertices.length + G.edges.length) := by
  obtain ⟨alg, halg, hdec⟩ := solvableInPolyTimeOn_iff.mp hsol
  obtain ⟨_, hmet_hc, hiff_hc, hlin_hc⟩ := hcToMetricTSP_spec
  have hΨ : ComputableInPolyTime (fun p : Graph × ℕ ↦ alg (padTSP (hcToMetricTSP p.1) p.2))
      (encPair encGraph encUnary) encBool :=
    halg.comp computableInPolyTime_padHcTSP
  have hsub_hc : DecidableInSubexpTime HamCycle encGraph
      (fun G ↦ (hcToMetricTSP G).dist.length) := by
    refine decidableInSubexpTime_of_polyTime_pad_family hΨ
      computableInPolyTime_hcToMetricTSP_len fun M hM ↦ ?_
    obtain ⟨c₀, _, hc₀⟩ := exists_pad_offset_of_tendsto hf hM
    refine ⟨c₀, fun G ↦ ?_⟩
    set x := hcToMetricTSP G
    set N := 2 ^ (x.dist.length / M + c₀)
    obtain ⟨hxN, hdispR⟩ := hc₀ x.dist.length
    obtain ⟨hmet', hext, hres⟩ := padTSP_spec x (hmet_hc G) hxN
    have hn'_eq : (padTSP x N).dist.length = N := by
      rw [padTSP_dist_length, max_eq_right hxN]
    have hprom : padTSP x N ∈ PromiseTSP f := by
      have hne : (Finset.univ : Finset (Equiv.Perm (Fin x.dist.length))).Nonempty :=
        ⟨1, Finset.mem_univ 1⟩
      obtain ⟨σStar, _, hmin⟩ := Finset.exists_min_image Finset.univ
        (cyclicTspObj (tspDistFn x)) hne
      obtain ⟨σ', hval', hclose'⟩ := hext σStar
      refine ⟨hmet', σ', ?_, fun i ↦ ?_⟩
      · rw [isOptimalMin_iff]
        intro τ'
        obtain ⟨τ, hτ⟩ := hres τ'
        rw [hval']
        exact (hmin τ (Finset.mem_univ τ)).trans hτ
      · conv_rhs => rw [hn'_eq]
        exact (Nat.cast_le.mpr (hclose'.apply i)).trans hdispR
    have hiff_pad : x ∈ TSP ↔ padTSP x N ∈ TSP := by
      rw [tsp_mem_iff_cyclicTspObj, tsp_mem_iff_cyclicTspObj]
      constructor
      · rintro ⟨σ, hσ⟩
        obtain ⟨σ', hval', _⟩ := hext σ
        exact ⟨σ', hval'.symm ▸ hσ⟩
      · rintro ⟨τ, hτ⟩
        obtain ⟨σ, hσ⟩ := hres τ
        exact ⟨σ, hσ.trans hτ⟩
    exact (hiff_hc G).symm.trans (hiff_pad.trans (hdec (padTSP x N) hprom))
  exact hsub_hc.mono_measure (c := 2) fun G ↦ by
    have := hlin_hc G; omega

/-- **Section 4.2, Proposition 4 (`prop:tsphard`, general `Tendsto` form)**:
under ETH, for any unbounded function `f : ℕ → ℝ` (`Tendsto f atTop atTop`),
`f(n) log₂ n`-Position-Enhanced TSP is not solvable in polynomial time. -/
theorem prop_tsphard (hETH : ETH) {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ¬SolvableInPolyTimeOn encTSP (PromiseTSP f) TSP :=
  fun h ↦ hETH.not_decidableInSubexpTime_HamCycle
    (decidableInSubexpTime_hamCycle_of_posEnhancedTSP hf h)

/-- **Section 4.2, Proposition 4 (`prop:tsphard`, monotone unbounded form)**:
under ETH, for any unbounded increasing function `f : ℕ → ℝ`, `f(n) log₂ n`-Position-Enhanced
TSP is not solvable in polynomial time. -/
theorem prop_tsphard_monotone (hETH : ETH) {f : ℕ → ℝ} (hmono : Monotone f)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B ≤ f n) :
    ¬SolvableInPolyTimeOn encTSP (PromiseTSP f) TSP :=
  prop_tsphard hETH (tendsto_atTop_of_monotone_unbounded hmono hunb)

/-! ### Non-Degenerate Intended-Domain Witness (`n = 4`, `σ ≠ 1`) -/

/-- Explicit non-degenerate `n = 4` witness (`σ = Equiv.swap 0 2 ≠ 1`) for `IsMetricTSPInstance`,
`TSP`, and `PromiseTSP (fun n ↦ (n : ℝ))`. -/
theorem nondegenerate_witness_tsp :
    ∃ (x : TSPInstance) (σ : Equiv.Perm (Fin x.dist.length)),
      x.dist.length = 4 ∧ σ ≠ 1 ∧ IsMetricTSPInstance x ∧
      IsOptimalMin (cyclicTspObj (tspDistFn x)) σ ∧
      x ∈ TSP ∧ x ∈ PromiseTSP (fun n ↦ (n : ℝ)) := by
  let D : List (List ℕ) :=
    [[0, 1, 2, 1],
     [1, 0, 1, 2],
     [2, 1, 0, 1],
     [1, 2, 1, 0]]
  let x : TSPInstance := ⟨D, 4⟩
  let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  have hne : σ₀ ≠ 1 := by
    intro h
    have := congrArg (fun π : Equiv.Perm (Fin 4) ↦ π 0) h
    simp [σ₀] at this
  have hmet : IsMetricTSPInstance x := by
    refine ⟨by decide, fun u ↦ ?_, fun u v ↦ ?_, fun u v w ↦ ?_⟩
    · fin_cases u <;> decide
    · fin_cases u <;> fin_cases v <;> decide
    · fin_cases u <;> fin_cases v <;> fin_cases w <;> decide
  have hobj_ge : ∀ τ : Equiv.Perm (Fin 4), 4 ≤ cyclicTspObj (tspDistFn x) τ := by
    intro τ
    rw [cyclicTspObj_eq]
    have hstep : ∀ i : Fin 4,
        1 ≤ tspDistFn x (τ i) (τ ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) := by
      intro i
      have hne' : τ i ≠ τ ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := fun h ↦ by
        have hi := congrArg Fin.val (τ.injective h)
        dsimp only at hi
        omega
      have hge1 : ∀ u v : Fin 4, u ≠ v → 1 ≤ tspDistFn x u v := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp_all [tspDistFn, x, D, TSP.dist]
      exact hge1 _ _ hne'
    calc 4 = ∑ _i : Fin 4, (1 : ℕ) := by decide
      _ ≤ ∑ i : Fin 4, tspDistFn x (τ i) (τ ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) :=
        Finset.sum_le_sum fun i _ ↦ hstep i
  have hobj_eq : cyclicTspObj (tspDistFn x) σ₀ = 4 := by
    rw [cyclicTspObj_eq]
    decide
  have hopt : IsOptimalMin (cyclicTspObj (tspDistFn x)) σ₀ := by
    rw [isOptimalMin_iff]
    intro τ
    rw [hobj_eq]
    exact hobj_ge τ
  have hmem : x ∈ TSP := (tsp_mem_iff_cyclicTspObj x).mpr ⟨σ₀, by rw [hobj_eq]⟩
  have hprom : x ∈ PromiseTSP (fun n ↦ (n : ℝ)) := by
    refine ⟨hmet, σ₀, hopt, fun i ↦ ?_⟩
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    change (Int.natAbs (((σ₀ i).val : ℤ) - (i.val : ℤ)) : ℝ) ≤ (4 : ℝ) * Real.logb 2 (4 : ℝ)
    rw [hlog4]
    have hnat : Int.natAbs (((σ₀ i).val : ℤ) - (i.val : ℤ)) ≤ 8 := by
      fin_cases i <;> decide
    linarith [show (Int.natAbs (((σ₀ i).val : ℤ) - (i.val : ℤ)) : ℝ) ≤ 8 by exact_mod_cast hnat]
  exact ⟨x, σ₀, rfl, hne, hmet, hopt, hmem, hprom⟩

end

end Papers.arxiv_2502_00841
