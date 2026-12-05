module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Tactic.Ring

/-!
# Raw Parameter Coordinates for the Liquid Bin Model

This module formalizes the raw parameter set $P^{2N} \subseteq \mathbb{R}^N \times \mathbb{R}^N$ of
the $N$-rule liquid bin model (`arXiv:2504.00301`) under standard Lean axioms, together with its
step-distance, partial-sum, cumulative-rate, prefix-rate, and last-coordinate truncation
coordinates on $\mathrm{Fin}\,N \to \mathbb{R}$:

1. **Parameter set and subtype**: `paramSpace N` and `ParamSpace N`, consisting of pairs
   $(\underline{a}, \underline{p}) \in \mathbb{R}^N \times \mathbb{R}^N$ with strictly positive,
   strictly increasing locations $0 < a_1 < \dots < a_N$ and strictly positive addition rates
   $p_1, \dots, p_N > 0$.
2. **Step-distance and partial-sum coordinates**: `stepDist` ($d_i = a_i - a_{i-1}$ with $a_0 = 0$),
   `partialSumDist` ($a_i = d_1 + \dots + d_i$), their continuous linear equivalence `stepDistCLE`,
   and the positive-step characterization `mem_paramSpace_iff_stepDist`.
3. **Cumulative and prefix addition rates**: `cumRate` ($q_i = p_1 + \dots + p_i$) and `ℕ`-indexed
   prefix rates `prefixRate` ($q_0 = 0$).
4. **Vector truncation**: `initVec` ($\underline{s}^\dagger = (s_1, \dots, s_N)$) and its
   compatibility with `stepDist`, `partialSumDist`, `cumRate`, and `prefixRate`.

## Main declarations

- `Papers.arxiv_2504_00301.paramSpace`, `Papers.arxiv_2504_00301.ParamSpace`,
  `Papers.arxiv_2504_00301.mem_paramSpace_iff`
- `Papers.arxiv_2504_00301.stepDist`, `Papers.arxiv_2504_00301.partialSumDist`,
  `Papers.arxiv_2504_00301.stepDistCLE`, `Papers.arxiv_2504_00301.mem_paramSpace_iff_stepDist`
- `Papers.arxiv_2504_00301.cumRate`, `Papers.arxiv_2504_00301.prefixRate`
- `Papers.arxiv_2504_00301.initVec`

## Source correspondence

- `main.tex`:
  - `\label{subsec:LBMproperties}` (lines 184, 210): `paramSpace`, `ParamSpace`, `stepDist`,
    `partialSumDist`, `cumRate`, `prefixRate`.
  - `\label{lemma:continuityInParameterPN}` (line 1049): `initVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Function Set Topology

section ParamSpaceDef

/-- The parameter set $P^{2N} \subseteq \mathbb{R}^N \times \mathbb{R}^N$ of the liquid bin model,
consisting of pairs $(\underline{a}, \underline{p})$ with $0 < a_i$ for all $i$, $\underline{a}$
strictly increasing, and $0 < p_i$ for all $i$. -/
def paramSpace (N : ℕ) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  { ap | (∀ i : Fin N, 0 < ap.1 i) ∧ StrictMono ap.1 ∧ ∀ i : Fin N, 0 < ap.2 i }

/-- Definitional characterization of `paramSpace`. -/
theorem paramSpace_def (N : ℕ) :
    paramSpace N =
      { ap | (∀ i : Fin N, 0 < ap.1 i) ∧ StrictMono ap.1 ∧ ∀ i : Fin N, 0 < ap.2 i } := by rfl

@[simp, grind =]
theorem mem_paramSpace_iff {N : ℕ} {ap : (Fin N → ℝ) × (Fin N → ℝ)} :
    ap ∈ paramSpace N ↔
      (∀ i : Fin N, 0 < ap.1 i) ∧ StrictMono ap.1 ∧ ∀ i : Fin N, 0 < ap.2 i := by rfl

/-- Subtype carrier $P^{2N}$ for valid parameter pairs $(\underline{a}, \underline{p})$ of the
liquid bin model with $N$ rules. -/
abbrev ParamSpace (N : ℕ) : Type := ↥(paramSpace N)

end ParamSpaceDef

section StepAndPartialSumDist

/-- Consecutive step distances $d_i = a_i - a_{i-1}$ (with $a_0 = 0$) of a vector
$a : \mathrm{Fin}\,N \to \mathbb{R}$. -/
def stepDist {N : ℕ} (a : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i.val = 0 then a i else a i - a ⟨i.val - 1, by omega⟩

/-- Definitional formula for `stepDist`. -/
theorem stepDist_def {N : ℕ} (a : Fin N → ℝ) (i : Fin N) :
    stepDist a i = if i.val = 0 then a i else a i - a ⟨i.val - 1, by omega⟩ := by rfl

/-- When `i.val = 0`, `stepDist a i` equals `a i`. -/
theorem stepDist_of_val_eq_zero {N : ℕ} (a : Fin N → ℝ) {i : Fin N} (hi : i.val = 0) :
    stepDist a i = a i := by simp [stepDist, hi]

/-- When `i.val ≠ 0`, `stepDist a i` equals $a_i - a_{i-1}$. -/
theorem stepDist_of_val_ne_zero {N : ℕ} (a : Fin N → ℝ) {i : Fin N} (hi : i.val ≠ 0) :
    stepDist a i = a i - a ⟨i.val - 1, by omega⟩ := by simp [stepDist, hi]

/-- At index $0$ in $\mathrm{Fin}\,N$ ($0 < N$), `stepDist` equals $a_0$. -/
theorem stepDist_mk_zero {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) :
    stepDist a ⟨0, hN⟩ = a ⟨0, hN⟩ := by simp [stepDist]

/-- At successor index $k + 1 < N$, `stepDist` equals $a_{k+1} - a_k$. -/
theorem stepDist_mk_succ {N : ℕ} (a : Fin N → ℝ) (k : ℕ) (hk : k + 1 < N) :
    stepDist a ⟨k + 1, hk⟩ = a ⟨k + 1, hk⟩ - a ⟨k, Nat.lt_of_succ_lt hk⟩ := by simp [stepDist]

@[simp, grind =]
theorem stepDist_zero {N : ℕ} (a : Fin (N + 1) → ℝ) : stepDist a 0 = a 0 := by simp [stepDist]

@[simp, grind =]
theorem stepDist_succ {N : ℕ} (a : Fin (N + 1) → ℝ) (i : Fin N) :
    stepDist a i.succ = a i.succ - a i.castSucc := by simp [stepDist]; rfl

/-- Partial-sum reconstruction $a_i = \sum_{j \le i} d_j$ of locations from step distances. -/
def partialSumDist {N : ℕ} (d : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N with j ≤ i, d j

/-- Definitional formula for `partialSumDist`. -/
theorem partialSumDist_def {N : ℕ} (d : Fin N → ℝ) (i : Fin N) :
    partialSumDist d i = ∑ j : Fin N with j ≤ i, d j := by rfl

/-- At index $0$ in $\mathrm{Fin}\,N$ ($0 < N$), `partialSumDist` equals $d_0$. -/
theorem partialSumDist_mk_zero {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ) :
    partialSumDist d ⟨0, hN⟩ = d ⟨0, hN⟩ := by
  rw [partialSumDist_def, show ({j : Fin N | j ≤ ⟨0, hN⟩} : Finset (Fin N)) = {⟨0, hN⟩} by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.le_def]
    omega, Finset.sum_singleton]

/-- Recurrence $a_{k+1} = a_k + d_{k+1}$ for `partialSumDist` at $k + 1 < N$. -/
theorem partialSumDist_mk_succ {N : ℕ} (d : Fin N → ℝ) (k : ℕ) (hk : k + 1 < N) :
    partialSumDist d ⟨k + 1, hk⟩ =
      partialSumDist d ⟨k, Nat.lt_of_succ_lt hk⟩ + d ⟨k + 1, hk⟩ := by
  let hk' : k < N := Nat.lt_of_succ_lt hk
  have hset : ({j : Fin N | j ≤ ⟨k + 1, hk⟩} : Finset (Fin N)) =
      insert ⟨k + 1, hk⟩ ({j : Fin N | j ≤ ⟨k, hk'⟩} : Finset (Fin N)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.le_def]
    omega
  have hnot : (⟨k + 1, hk⟩ : Fin N) ∉ ({j : Fin N | j ≤ ⟨k, hk'⟩} : Finset (Fin N)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  rw [partialSumDist_def, partialSumDist_def, hset, Finset.sum_insert hnot, add_comm]

@[simp, grind =]
theorem partialSumDist_zero {N : ℕ} (d : Fin (N + 1) → ℝ) :
    partialSumDist d 0 = d 0 :=
  partialSumDist_mk_zero (Nat.zero_lt_succ N) d

@[simp, grind =]
theorem partialSumDist_succ {N : ℕ} (d : Fin (N + 1) → ℝ) (i : Fin N) :
    partialSumDist d i.succ = partialSumDist d i.castSucc + d i.succ :=
  partialSumDist_mk_succ d i.val (Nat.succ_lt_succ i.isLt)

private lemma partialSumDist_stepDist_mk {N : ℕ} (a : Fin N → ℝ) :
    ∀ (k : ℕ) (hk : k < N), partialSumDist (stepDist a) ⟨k, hk⟩ = a ⟨k, hk⟩
  | 0, hk => by rw [partialSumDist_mk_zero, stepDist_mk_zero]
  | k + 1, hk => by
    rw [partialSumDist_mk_succ, partialSumDist_stepDist_mk a k (Nat.lt_of_succ_lt hk),
      stepDist_mk_succ]
    ring

/-- Reconstructing locations from step distances recovers the original vector. -/
@[simp, grind =]
theorem partialSumDist_stepDist {N : ℕ} (a : Fin N → ℝ) :
    partialSumDist (stepDist a) = a :=
  funext fun i ↦ partialSumDist_stepDist_mk a i.val i.isLt

/-- Taking consecutive step distances of partial sums recovers the original step vector. -/
@[simp, grind =]
theorem stepDist_partialSumDist {N : ℕ} (d : Fin N → ℝ) :
    stepDist (partialSumDist d) = d := by
  ext ⟨k, hk⟩
  rcases k with _ | k
  · rw [stepDist_mk_zero, partialSumDist_mk_zero]
  · rw [stepDist_mk_succ, partialSumDist_mk_succ]
    ring

@[simp, grind =]
theorem stepDist_zero_vec {N : ℕ} : stepDist (0 : Fin N → ℝ) = 0 := by
  ext i; simp [stepDist]

@[simp, grind =]
theorem partialSumDist_zero_vec {N : ℕ} : partialSumDist (0 : Fin N → ℝ) = 0 := by
  ext i; simp [partialSumDist]

@[simp, grind =]
theorem stepDist_add {N : ℕ} (a b : Fin N → ℝ) :
    stepDist (a + b) = stepDist a + stepDist b := by
  ext i
  by_cases hi : i.val = 0 <;> simp [stepDist, hi, add_sub_add_comm]

@[simp, grind =]
theorem partialSumDist_add {N : ℕ} (d e : Fin N → ℝ) :
    partialSumDist (d + e) = partialSumDist d + partialSumDist e := by
  ext i; simp [partialSumDist, Finset.sum_add_distrib]

@[simp, grind =]
theorem stepDist_sub {N : ℕ} (a b : Fin N → ℝ) :
    stepDist (a - b) = stepDist a - stepDist b := by
  ext i
  by_cases hi : i.val = 0 <;> simp [stepDist, hi, sub_sub_sub_comm]

@[simp, grind =]
theorem partialSumDist_sub {N : ℕ} (d e : Fin N → ℝ) :
    partialSumDist (d - e) = partialSumDist d - partialSumDist e := by
  ext i; simp [partialSumDist, Finset.sum_sub_distrib]

@[simp, grind =]
theorem stepDist_smul {N : ℕ} (c : ℝ) (a : Fin N → ℝ) :
    stepDist (c • a) = c • stepDist a := by
  ext i
  by_cases hi : i.val = 0 <;> simp [stepDist, hi, mul_sub]

@[simp, grind =]
theorem partialSumDist_smul {N : ℕ} (c : ℝ) (d : Fin N → ℝ) :
    partialSumDist (c • d) = c • partialSumDist d := by
  ext i; simp [partialSumDist, ← Finset.mul_sum]

/-- Continuity of `stepDist` on $\mathbb{R}^N$. -/
theorem continuous_stepDist {N : ℕ} : Continuous (stepDist (N := N)) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i.val = 0
  · rw [funext fun a ↦ stepDist_of_val_eq_zero a hi]
    exact continuous_apply i
  · rw [funext fun a ↦ stepDist_of_val_ne_zero a hi]
    exact (continuous_apply i).sub (continuous_apply (⟨i.val - 1, by omega⟩ : Fin N))

/-- Continuity of `partialSumDist` on $\mathbb{R}^N$. -/
theorem continuous_partialSumDist {N : ℕ} : Continuous (partialSumDist (N := N)) :=
  continuous_pi fun _ ↦ continuous_finsetSum _ fun j _ ↦ continuous_apply j

/-- Continuous $\mathbb{R}$-linear equivalence between location vectors $\underline{a}$ and step
vectors $\underline{d}$ on $\mathbb{R}^N$. -/
def stepDistCLE (N : ℕ) : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) where
  toFun := stepDist
  map_add' := stepDist_add
  map_smul' := stepDist_smul
  invFun := partialSumDist
  left_inv := partialSumDist_stepDist
  right_inv := stepDist_partialSumDist
  continuous_toFun := continuous_stepDist
  continuous_invFun := continuous_partialSumDist

@[simp, grind =]
theorem stepDistCLE_apply (N : ℕ) (a : Fin N → ℝ) :
    stepDistCLE N a = stepDist a := by rfl

@[simp, grind =]
theorem stepDistCLE_symm_apply (N : ℕ) (d : Fin N → ℝ) :
    (stepDistCLE N).symm d = partialSumDist d := by rfl

/-- If every step $d_j$ is strictly positive, then every partial sum `partialSumDist d i` is
strictly positive. -/
theorem partialSumDist_pos {N : ℕ} {d : Fin N → ℝ} (hd : ∀ j, 0 < d j) (i : Fin N) :
    0 < partialSumDist d i :=
  Finset.sum_pos (fun j _ ↦ hd j) ⟨i, by simp⟩

/-- If every step $d_j$ is strictly positive, then `partialSumDist d` is strictly increasing. -/
theorem partialSumDist_strictMono {N : ℕ} {d : Fin N → ℝ} (hd : ∀ j, 0 < d j) :
    StrictMono (partialSumDist d) := fun i k hik ↦ by
  refine Finset.sum_lt_sum_of_subset
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans hik.le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩)
    (by simp [not_le.mpr hik])
    (hd k)
    (fun j _ _ ↦ (hd j).le)

/-- If $a$ has strictly positive, strictly increasing entries, then all step distances
`stepDist a i` are strictly positive. -/
theorem stepDist_pos_of_pos_of_strictMono {N : ℕ} {a : Fin N → ℝ} (ha : ∀ i, 0 < a i)
    (hmono : StrictMono a) (i : Fin N) : 0 < stepDist a i := by
  by_cases hi : i.val = 0
  · rw [stepDist_of_val_eq_zero a hi]; exact ha i
  · rw [stepDist_of_val_ne_zero a hi]
    exact sub_pos.mpr (hmono (show (⟨i.val - 1, by omega⟩ : Fin N) < i by
      rw [Fin.lt_def]; dsimp; omega))

/-- Characterization of positive strictly increasing vectors via strictly positive steps. -/
theorem pos_and_strictMono_iff_stepDist_pos {N : ℕ} {a : Fin N → ℝ} :
    ((∀ i, 0 < a i) ∧ StrictMono a) ↔ ∀ i, 0 < stepDist a i :=
  ⟨fun ⟨ha, hm⟩ ↦ stepDist_pos_of_pos_of_strictMono ha hm, fun hd ↦ by
    rw [← partialSumDist_stepDist a]
    exact ⟨partialSumDist_pos hd, partialSumDist_strictMono hd⟩⟩

/-- Membership in $P^{2N}$ is equivalent to strict positivity of all step distances $d_i$ and all
rates $p_i$. -/
theorem mem_paramSpace_iff_stepDist {N : ℕ} {ap : (Fin N → ℝ) × (Fin N → ℝ)} :
    ap ∈ paramSpace N ↔ (∀ i, 0 < stepDist ap.1 i) ∧ ∀ i, 0 < ap.2 i := by
  rw [mem_paramSpace_iff, ← and_assoc, pos_and_strictMono_iff_stepDist_pos]

end StepAndPartialSumDist

section CumulativeAndPrefixRates

/-- Cumulative addition rates $q_{i+1} = \sum_{j \le i} p_j$ on $\mathrm{Fin}\,N \to \mathbb{R}$. -/
def cumRate {N : ℕ} (p : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N with j ≤ i, p j

/-- Definitional formula for `cumRate`. -/
theorem cumRate_def {N : ℕ} (p : Fin N → ℝ) (i : Fin N) :
    cumRate p i = ∑ j : Fin N with j ≤ i, p j := by rfl

/-- `cumRate` agrees with `partialSumDist` as a linear operator on $\mathbb{R}^N$. -/
theorem cumRate_eq_partialSumDist {N : ℕ} (p : Fin N → ℝ) :
    cumRate p = partialSumDist p := by rfl

/-- Prefix addition rates $q_k = \sum_{j < k} p_j$ indexed by $k \in \mathbb{N}$ (so $q_0 = 0$ and
$q_{i+1} = \mathrm{cumRate}\,p\,i$ for $i \in \mathrm{Fin}\,N$). -/
def prefixRate {N : ℕ} (p : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin N with j.val < k, p j

/-- Definitional formula for `prefixRate`. -/
theorem prefixRate_def {N : ℕ} (p : Fin N → ℝ) (k : ℕ) :
    prefixRate p k = ∑ j : Fin N with j.val < k, p j := by rfl

@[simp, grind =]
theorem prefixRate_zero {N : ℕ} (p : Fin N → ℝ) : prefixRate p 0 = 0 := by simp [prefixRate]

@[simp, grind =]
theorem prefixRate_succ_eq_cumRate {N : ℕ} (p : Fin N → ℝ) (i : Fin N) :
    prefixRate p (i.val + 1) = cumRate p i := by
  rw [prefixRate_def, cumRate_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

/-- Step recurrence $q_{k+1} = q_k + p_k$ for `prefixRate` when $k < N$. -/
theorem prefixRate_succ {N : ℕ} (p : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    prefixRate p (k + 1) = prefixRate p k + p ⟨k, hk⟩ := by
  have hset : ({j : Fin N | j.val < k + 1} : Finset (Fin N)) =
      insert ⟨k, hk⟩ ({j : Fin N | j.val < k} : Finset (Fin N)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨k, hk⟩ : Fin N) ∉ ({j : Fin N | j.val < k} : Finset (Fin N)) := by simp
  rw [prefixRate_def, prefixRate_def, hset, Finset.sum_insert hnot, add_comm]

/-- Difference identity $q_{k+1} - q_k = p_k$ for `prefixRate` when $k < N$. -/
@[simp, grind =]
theorem prefixRate_succ_sub {N : ℕ} (p : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    prefixRate p (k + 1) - prefixRate p k = p ⟨k, hk⟩ := by
  rw [prefixRate_succ p hk, add_sub_cancel_left]

/-- Difference identity $\mathrm{cumRate}\,p\,i - q_i = p_i$ for $i \in \mathrm{Fin}\,N$. -/
theorem cumRate_sub_prefixRate {N : ℕ} (p : Fin N → ℝ) (i : Fin N) :
    cumRate p i - prefixRate p i.val = p i := by
  rw [← prefixRate_succ_eq_cumRate p i, prefixRate_succ_sub p i.isLt]

/-- For $N \le k$, `prefixRate p k` equals the full sum $\sum_j p_j$. -/
theorem prefixRate_of_le {N : ℕ} (p : Fin N → ℝ) {k : ℕ} (hk : N ≤ k) :
    prefixRate p k = ∑ j : Fin N, p j := by
  rw [prefixRate_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact j.isLt.trans_le hk

/-- At index $0$ in $\mathrm{Fin}\,N$ ($0 < N$), `cumRate` equals $p_0$. -/
theorem cumRate_mk_zero {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ) :
    cumRate p ⟨0, hN⟩ = p ⟨0, hN⟩ :=
  partialSumDist_mk_zero hN p

@[simp, grind =]
theorem cumRate_zero {N : ℕ} (p : Fin (N + 1) → ℝ) : cumRate p 0 = p 0 :=
  partialSumDist_zero p

@[simp, grind =]
theorem cumRate_succ {N : ℕ} (p : Fin (N + 1) → ℝ) (i : Fin N) :
    cumRate p i.succ = cumRate p i.castSucc + p i.succ :=
  partialSumDist_succ p i

/-- `cumRate p i` is strictly positive whenever $0 < p_j$ for all $j \le i$. -/
theorem cumRate_pos_of_le {N : ℕ} {p : Fin N → ℝ} {i : Fin N} (hp : ∀ j ≤ i, 0 < p j) :
    0 < cumRate p i :=
  Finset.sum_pos (fun j hj ↦ hp j (Finset.mem_filter.mp hj).2) ⟨i, by simp⟩

/-- `cumRate p i` is strictly positive whenever all rates $p_j$ are strictly positive. -/
theorem cumRate_pos {N : ℕ} {p : Fin N → ℝ} (hp : ∀ j, 0 < p j) (i : Fin N) :
    0 < cumRate p i :=
  cumRate_pos_of_le fun j _ ↦ hp j

/-- `cumRate p i` is strictly positive whenever $p_0 > 0$ and all rates $p_j \ge 0$ (covering
boundary extensions with $p_N = 0$). -/
theorem cumRate_pos_of_zero_pos {N : ℕ} {p : Fin N → ℝ} (hN : 0 < N) (hp0 : 0 < p ⟨0, hN⟩)
    (hp : ∀ j, 0 ≤ p j) (i : Fin N) : 0 < cumRate p i :=
  Finset.sum_pos' (fun j _ ↦ hp j)
    ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (Nat.zero_le _)⟩, hp0⟩

/-- `cumRate p` is nonnegative whenever all rates $p_j$ are nonnegative. -/
theorem cumRate_nonneg {N : ℕ} {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j) (i : Fin N) :
    0 ≤ cumRate p i :=
  Finset.sum_nonneg fun j _ ↦ hp j

/-- `cumRate p` is strictly increasing whenever all rates $p_j$ are strictly positive. -/
theorem cumRate_strictMono {N : ℕ} {p : Fin N → ℝ} (hp : ∀ j, 0 < p j) :
    StrictMono (cumRate p) :=
  partialSumDist_strictMono hp

/-- `cumRate p` is monotone nondecreasing whenever all rates $p_j$ are nonnegative. -/
theorem cumRate_mono {N : ℕ} {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j) :
    Monotone (cumRate p) := fun _ _ hik ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans hik)
    fun j _ _ ↦ hp j

/-- `prefixRate p` is nonnegative whenever all rates $p_j$ are nonnegative. -/
theorem prefixRate_nonneg {N : ℕ} {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j) (k : ℕ) :
    0 ≤ prefixRate p k :=
  Finset.sum_nonneg fun j _ ↦ hp j

/-- `prefixRate p` is monotone nondecreasing whenever all rates $p_j$ are nonnegative. -/
theorem prefixRate_mono {N : ℕ} {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j) :
    Monotone (prefixRate p) := fun _ _ hkl ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans_le hkl)
    fun j _ _ ↦ hp j

@[simp, grind =]
theorem cumRate_smul {N : ℕ} (c : ℝ) (p : Fin N → ℝ) :
    cumRate (c • p) = c • cumRate p :=
  partialSumDist_smul c p

@[simp, grind =]
theorem prefixRate_smul {N : ℕ} (c : ℝ) (p : Fin N → ℝ) (k : ℕ) :
    prefixRate (c • p) k = c * prefixRate p k := by
  simp [prefixRate, ← Finset.mul_sum]

/-- Continuity of `cumRate` on $\mathbb{R}^N$. -/
theorem continuous_cumRate {N : ℕ} : Continuous (cumRate (N := N)) :=
  continuous_partialSumDist

/-- Continuity of `prefixRate` in the rate vector $p \in \mathbb{R}^N$. -/
theorem continuous_prefixRate {N : ℕ} (k : ℕ) :
    Continuous (fun p : Fin N → ℝ ↦ prefixRate p k) :=
  continuous_finsetSum _ fun j _ ↦ continuous_apply j

end CumulativeAndPrefixRates

section TruncationInitVec

/-- Removal of the last entry $\underline{s}^\dagger = (s_1, \dots, s_N)$ of a vector
$v : \mathrm{Fin}\,(N + 1) \to \mathbb{R}$. -/
def initVec {N : ℕ} (v : Fin (N + 1) → ℝ) : Fin N → ℝ :=
  fun i ↦ v i.castSucc

/-- Definitional formula for `initVec`. -/
theorem initVec_def {N : ℕ} (v : Fin (N + 1) → ℝ) :
    initVec v = fun i ↦ v i.castSucc := by rfl

@[simp, grind =]
theorem initVec_apply {N : ℕ} (v : Fin (N + 1) → ℝ) (i : Fin N) :
    initVec v i = v i.castSucc := by rfl

/-- Continuity of `initVec`. -/
theorem continuous_initVec {N : ℕ} : Continuous (initVec (N := N)) :=
  continuous_pi fun i ↦ continuous_apply i.castSucc

@[simp, grind =]
theorem stepDist_initVec {N : ℕ} (v : Fin (N + 1) → ℝ) (i : Fin N) :
    stepDist (initVec v) i = stepDist v i.castSucc := by
  by_cases hi : i.val = 0
  · simp [stepDist, hi, Fin.val_castSucc]
  · simp only [stepDist, initVec_apply, Fin.val_castSucc, hi, ↓reduceIte, sub_right_inj]
    congr 1

@[simp, grind =]
theorem partialSumDist_initVec {N : ℕ} (d : Fin (N + 1) → ℝ) (i : Fin N) :
    partialSumDist (initVec d) i = partialSumDist d i.castSucc := by
  rw [partialSumDist_def, partialSumDist_def]
  refine Finset.sum_nbij (fun j : Fin N ↦ j.castSucc) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact Fin.castSucc_le_castSucc_iff.mpr hj
  · intro _ _ _ _ h; exact Fin.castSucc_inj.mp h
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.le_def, Fin.val_castSucc] at hj
    exact ⟨⟨j.val, hj.trans_lt i.isLt⟩,
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr hj⟩), rfl⟩

@[simp, grind =]
theorem cumRate_initVec {N : ℕ} (p : Fin (N + 1) → ℝ) (i : Fin N) :
    cumRate (initVec p) i = cumRate p i.castSucc :=
  partialSumDist_initVec p i

/-- For $k \le N$, `prefixRate (initVec p) k` agrees with `prefixRate p k`. -/
theorem prefixRate_initVec_of_le {N : ℕ} (p : Fin (N + 1) → ℝ) {k : ℕ} (hk : k ≤ N) :
    prefixRate (initVec p) k = prefixRate p k := by
  rw [prefixRate_def, prefixRate_def]
  refine Finset.sum_nbij (fun j : Fin N ↦ j.castSucc) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hj ⊢
    exact hj
  · intro _ _ _ _ h; exact Fin.castSucc_inj.mp h
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj.trans_le hk⟩, by simp [hj], rfl⟩

end TruncationInitVec

end Papers.arxiv_2504_00301

end
