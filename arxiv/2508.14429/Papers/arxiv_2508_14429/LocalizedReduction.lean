module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqiao Ouyang, "Morse-based Modular
   Homology for Evolving Simplicial Complexes", arXiv:2508.14429,
   https://arxiv.org/abs/2508.14429. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2508_14429.SimplicialHomology

import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Localized Boundary Reduction over `ZMod 2`, Periodic Recompression, and Complexity

This module formalizes the column-oriented `ZMod 2` boundary-matrix reduction with a
row-to-column low-pivot map, localized column updates, selective rank caching, periodic
recompression policy, and complexity bounds from Sections 2.2, 2.3, 2.5, and 2.6 of Anqiao Ouyang,
*Morse-based Modular Homology for Evolving Simplicial Complexes* (`arXiv:2508.14429`,
`main.tex:483`, `main.tex:527-577`, `main.tex:640-705`).

## Formalization note on localized column replacement (`main.tex:558-576`)

In Section 2.3 (`main.tex:570-576`), replacing only the modified columns `j ∈ R_k^C` in the
already-reduced matrix `M` and resolving only pivot conflicts can leave stale linear combinations
in unaffected columns `k ∉ R_k^C` that previously added a modified column `j ∈ R_k^C` during
reduction. We prove a concrete counterexample (`naive_localized_update_rank_mismatch`) on the
`3 × 3` boundary matrix `∂_1` of a triangle over `ZMod 2` where naive replacement drops the
reported rank from `2` to `1`. Tracking the invertible column-operation matrix `U` (`M = B * U`)
and resetting the `U`-dependency cone `S = dependencyClosure U R` restores exact rank maintenance
(`localizedUpdate_rank_eq_pivotCount`) while leaving every column `k ∉ S` untouched
(`localizedUpdate_col_eq_of_notMem`).

## Main definitions

* `lowRow`, `lowRowVal`, `IsColumnReduced`, `pivotCount`: row-to-column low-pivot invariants.
* `ReducedState`, `FullReducedState`: column-reduced matrix with invertible provenance `M = B * U`.
* `fullReduce`: full `ZMod 2` column reduction with exact operation count.
* `dependencyClosure`, `localizedUpdate`: exact dependency-cone localized column update.
* `naiveReplaceCol`: literal pivot-only replacement without dependency-cone reset.
* `localityRatio`, `shouldRecompress`: periodic recompression policy (`main.tex:527-543`).

## Main results

* `rank_eq_pivotCount_of_isColumnReduced`: `rank(M) = |dom(low)|` for column-reduced `M`.
* `fullReduce_rank_eq_pivotCount`, `fullReduce_ops_le`: exact rank and `O(N^3)` entry-operation
  bound (`main.tex:673-677`).
* `naive_localized_update_rank_mismatch`: counterexample on a 3-vertex triangle (`main.tex:575`).
* `localizedUpdate_rank_eq_pivotCount`, `localizedUpdate_col_eq_of_notMem`,
  `localizedUpdate_ops_le`: repaired localized update preserves exact rank, leaves columns outside
  `dependencyClosure U R` untouched, and performs at most `|S| · m` column additions.
* `selective_rank_invariance`, `selective_betti_invariance`: rank/Betti caching
  (`main.tex:644-649`).
* `localityRatio_mem_Icc`, `periodic_recompression_amortized_bound`: recompression ratio in `[0, 1]`
  and amortized rebuild overhead `≤ C_rebuild / M` (`main.tex:532`, `main.tex:698-702`).
* `assembly_cost_bounds`, `local_reduction_quadratic_bounds`: assembly and localized quadratic
  complexity envelopes (`main.tex:663`, `main.tex:686-695`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2508_14429

/-! ### Low-Pivot Map and Column-Reduced Matrices over `ZMod 2`
(`main.tex:483`, `main.tex:570-576`) -/

section LowPivot

variable {m n : ℕ}

/-- The lowest (maximum index) nonzero row of a `ZMod 2` column vector `v`, or `none` if `v = 0`
(`main.tex:483`, `main.tex:570`). -/
def lowRow (v : Fin m → ZMod 2) : Option (Fin m) :=
  let s := Finset.univ.filter fun r : Fin m => v r ≠ 0
  if h : s.Nonempty then some (s.max' h) else none

/-- Natural-number height of `lowRow v`: `0` when `v = 0` and `r.val + 1` when
`lowRow v = some r`. Used as the termination measure for `ZMod 2` column reduction. -/
def lowRowVal (v : Fin m → ZMod 2) : ℕ :=
  match lowRow v with
  | none => 0
  | some r => r.1 + 1

/-- `lowRow v = none` if and only if `v = 0`. -/
theorem lowRow_eq_none_iff (v : Fin m → ZMod 2) : lowRow v = none ↔ v = 0 := by
  unfold lowRow
  dsimp only
  split_ifs with h
  · constructor
    · intro h0; cases h0
    · intro hv
      obtain ⟨r, hr⟩ := h
      simp [hv] at hr
  · constructor
    · intro _
      funext r
      by_contra hne
      exact h ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩⟩
    · intro _; rfl

/-- `lowRow v = some r` if and only if `v r ≠ 0` and all strictly larger entries vanish. -/
theorem lowRow_eq_some_iff (v : Fin m → ZMod 2) (r : Fin m) :
    lowRow v = some r ↔ v r ≠ 0 ∧ ∀ r' : Fin m, r < r' → v r' = 0 := by
  unfold lowRow
  dsimp only
  split_ifs with h
  · constructor
    · intro heq
      have hmax : (Finset.univ.filter fun r : Fin m => v r ≠ 0).max' h = r := Option.some.inj heq
      have hmem : r ∈ Finset.univ.filter fun r : Fin m => v r ≠ 0 := by
        rw [← hmax]; exact Finset.max'_mem _ h
      refine ⟨(Finset.mem_filter.mp hmem).2, fun r' hr' => ?_⟩
      by_contra hne
      have hle : r' ≤ r := by
        rw [← hmax]
        exact Finset.le_max' _ r' (Finset.mem_filter.mpr ⟨Finset.mem_univ r', hne⟩)
      exact not_lt_of_ge hle hr'
    · rintro ⟨hr, hgt⟩
      congr 1
      apply le_antisymm
      · refine Finset.max'_le _ h r fun r' hr' => ?_
        by_contra hnot
        exact (Finset.mem_filter.mp hr').2 (hgt r' (lt_of_not_ge hnot))
      · exact Finset.le_max' _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
  · constructor
    · intro h0; cases h0
    · rintro ⟨hr, _⟩
      exact (h ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩).elim

/-- Any nonzero element of `ZMod 2` equals `1`. -/
private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (h rfl).elim
  · rfl

/-- In `ZMod 2`, adding two columns sharing the same lowest nonzero row strictly decreases
`lowRowVal`. -/
theorem lowRowVal_add_lt {v w : Fin m → ZMod 2} {r : Fin m}
    (hv : lowRow v = some r) (hw : lowRow w = some r) :
    lowRowVal (v + w) < lowRowVal v := by
  have hv' := (lowRow_eq_some_iff v r).mp hv
  have hw' := (lowRow_eq_some_iff w r).mp hw
  have hvr : v r = 1 := zmod2_eq_one_of_ne_zero hv'.1
  have hwr : w r = 1 := zmod2_eq_one_of_ne_zero hw'.1
  have hsumr : (v + w) r = 0 := by
    rw [Pi.add_apply, hvr, hwr]
    decide
  have hlowv : lowRowVal v = r.1 + 1 := by simp [lowRowVal, hv]
  rw [hlowv, lowRowVal]
  cases hvw : lowRow (v + w) with
  | none => simp
  | some r' =>
    have hr' := (lowRow_eq_some_iff (v + w) r').mp hvw
    have hlt : r' < r := by
      by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
      · exact hr'.1 hsumr
      · have : (v + w) r' = 0 := by rw [Pi.add_apply, hv'.2 r' hgt, hw'.2 r' hgt, add_zero]
        exact hr'.1 this
    exact Nat.add_lt_add_right hlt 1

/-- `lowRowVal v ≤ m` for every column `v : Fin m → ZMod 2`. -/
theorem lowRowVal_le (v : Fin m → ZMod 2) : lowRowVal v ≤ m := by
  rw [lowRowVal]
  cases lowRow v with
  | none => exact Nat.zero_le m
  | some r => exact r.2

/-- A matrix `M` over `ZMod 2` and a row-to-column map `low : Fin m → Option (Fin n)` are
**column-reduced** when `low r = some j` holds iff `r` is the lowest nonzero row of column `j`
(`main.tex:483`, `main.tex:570-575`). -/
def IsColumnReduced (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (low : Fin m → Option (Fin n)) : Prop :=
  ∀ r j, low r = some j ↔ lowRow (M.col j) = some r

/-- The number of assigned pivots `|dom(low)|` of a row-to-column low-pivot map `low`. -/
def pivotCount (low : Fin m → Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun r : Fin m => (low r).isSome).card

/-- Distinct nonzero columns of a column-reduced matrix have distinct lowest nonzero rows. -/
theorem lowRow_injective_of_isColumnReduced {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    {low : Fin m → Option (Fin n)} (hred : IsColumnReduced M low)
    {j₁ j₂ : Fin n} {r : Fin m}
    (h₁ : lowRow (M.col j₁) = some r) (h₂ : lowRow (M.col j₂) = some r) :
    j₁ = j₂ := by
  have hl₁ := (hred r j₁).mpr h₁
  have hl₂ := (hred r j₂).mpr h₂
  exact Option.some.inj (hl₁.symm.trans hl₂)

/-- The columns owning pivots in a column-reduced matrix over `ZMod 2` are linearly independent. -/
theorem linearIndependent_pivot_cols_of_isColumnReduced
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} {low : Fin m → Option (Fin n)}
    (hred : IsColumnReduced M low) :
    LinearIndependent (ZMod 2)
      (fun j : {j : Fin n // (lowRow (M.col j)).isSome} => M.col j.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  push Not at hne
  obtain ⟨j₀, hj₀⟩ := hne
  let active : Finset {j : Fin n // (lowRow (M.col j)).isSome} :=
    Finset.univ.filter fun j => c j ≠ 0
  have hact : active.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  let piv : {j : Fin n // (lowRow (M.col j)).isSome} → Fin m :=
    fun j => (lowRow (M.col j.1)).get j.2
  have hpiv_eq : ∀ j, lowRow (M.col j.1) = some (piv j) := fun j =>
    (Option.some_get j.2).symm
  obtain ⟨jmax, hjmax_mem, hjmax_le⟩ := active.exists_max_image piv hact
  have hcjmax : c jmax ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
  have heval := congrFun hsum (piv jmax)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsingle : ∑ j : {j : Fin n // (lowRow (M.col j)).isSome},
      c j * M.col j.1 (piv jmax) = c jmax * M.col jmax.1 (piv jmax) := by
    refine Finset.sum_eq_single jmax (fun j _ hjne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
    by_cases hcj : c j = 0
    · simp [hcj]
    · have hjmem : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
      have hle : piv j ≤ piv jmax := hjmax_le j hjmem
      have hne_piv : piv j ≠ piv jmax := by
        intro heq
        apply hjne
        apply Subtype.ext
        exact lowRow_injective_of_isColumnReduced hred (hpiv_eq j) (heq ▸ hpiv_eq jmax)
      have hlt : piv j < piv jmax := lt_of_le_of_ne hle hne_piv
      have hzero : M.col j.1 (piv jmax) = 0 :=
        ((lowRow_eq_some_iff (M.col j.1) (piv j)).mp (hpiv_eq j)).2 (piv jmax) hlt
      rw [hzero, mul_zero]
  rw [hsingle] at heval
  have hnz : M.col jmax.1 (piv jmax) ≠ 0 :=
    ((lowRow_eq_some_iff (M.col jmax.1) (piv jmax)).mp (hpiv_eq jmax)).1
  exact mul_ne_zero hcjmax hnz heval

/-- **Exact rank of a column-reduced matrix** (`main.tex:570-576`): if `M` is column-reduced with
low-pivot map `low`, then `rank(M) = |dom(low)|`. -/
theorem rank_eq_pivotCount_of_isColumnReduced
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} {low : Fin m → Option (Fin n)}
    (hred : IsColumnReduced M low) :
    M.rank = pivotCount low := by
  classical
  have hspan : Submodule.span (ZMod 2) (Set.range M.col) =
      Submodule.span (ZMod 2)
        (Set.range fun j : {j : Fin n // (lowRow (M.col j)).isSome} => M.col j.1) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      cases hlow : lowRow (M.col j) with
      | none =>
        rw [(lowRow_eq_none_iff _).mp hlow]
        exact Submodule.zero_mem _
      | some r =>
        have hsome : (lowRow (M.col j)).isSome := by simp [hlow]
        exact Submodule.subset_span ⟨⟨j, hsome⟩, rfl⟩
    · refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨j.1, rfl⟩
  have hli := linearIndependent_pivot_cols_of_isColumnReduced hred
  have hrk : M.rank = Fintype.card {j : Fin n // (lowRow (M.col j)).isSome} := by
    rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_span_eq_card hli]
  rw [hrk, pivotCount]
  have hequiv : {j : Fin n // (lowRow (M.col j)).isSome} ≃
      {r : Fin m // (low r).isSome} :=
    { toFun := fun j =>
        ⟨(lowRow (M.col j.1)).get j.2, by
          have hl := (hred ((lowRow (M.col j.1)).get j.2) j.1).mpr (Option.some_get j.2).symm
          simp [hl]⟩
      invFun := fun r =>
        ⟨(low r.1).get r.2, by
          have hl := (hred r.1 ((low r.1).get r.2)).mp (Option.some_get r.2).symm
          simp [hl]⟩
      left_inv := fun j => by
        apply Subtype.ext
        have hl := (hred ((lowRow (M.col j.1)).get j.2) j.1).mpr (Option.some_get j.2).symm
        simp [hl]
      right_inv := fun r => by
        apply Subtype.ext
        have hl := (hred r.1 ((low r.1).get r.2)).mp (Option.some_get r.2).symm
        simp [hl] }
  rw [Fintype.card_congr hequiv, Fintype.card_subtype]

/-! ### Full Column Reduction with Provenance Tracking (`M = B * U`) -/

/-- Partial column-reduction state on a subset `active ⊆ Fin n` of columns of `B`, maintaining:
1. `M.col k = B.mulVec (U.col k)` for `k ∈ active`;
2. `low` is an exact row-to-column pivot bijection for `active`;
3. every active provenance column `U.col k` is supported inside `active`;
4. the active provenance columns `{U.col k | k ∈ active}` are linearly independent. -/
structure ReducedState (B : Matrix (Fin m) (Fin n) (ZMod 2)) (active : Finset (Fin n)) where
  /-- Current reduced matrix. -/
  M : Matrix (Fin m) (Fin n) (ZMod 2)
  /-- Current column-operation provenance matrix. -/
  U : Matrix (Fin n) (Fin n) (ZMod 2)
  /-- Row-to-column low-pivot map over `active`. -/
  low : Fin m → Option (Fin n)
  /-- Every active reduced column is `B * U[:, k]`. -/
  col_eq : ∀ k ∈ active, M.col k = B.mulVec (U.col k)
  /-- Exact pivot correspondence restricted to `active`. -/
  pivot_iff : ∀ r k, low r = some k ↔ k ∈ active ∧ lowRow (M.col k) = some r
  /-- Active provenance columns only use columns in `active`. -/
  supp_U : ∀ k ∈ active, ∀ i ∉ active, U i k = 0
  /-- Active provenance columns are linearly independent. -/
  indep_U : LinearIndependent (ZMod 2) (fun k : {k : Fin n // k ∈ active} => U.col k.1)

/-- Complete column-reduction state for all columns of `B` (`active = Finset.univ`). -/
abbrev FullReducedState (B : Matrix (Fin m) (Fin n) (ZMod 2)) :=
  ReducedState B Finset.univ

/-- A `FullReducedState B` satisfies `M = B * U`. -/
theorem FullReducedState.eq_mul {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    (st : FullReducedState B) : st.M = B * st.U := by
  ext r k
  have hcol := congrFun (st.col_eq k (Finset.mem_univ k)) r
  simpa [Matrix.col_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct] using hcol

/-- A `FullReducedState B` is column-reduced (`IsColumnReduced st.M st.low`). -/
theorem FullReducedState.isColumnReduced {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    (st : FullReducedState B) : IsColumnReduced st.M st.low := by
  intro r k
  simpa using st.pivot_iff r k

/-- Cast a `ReducedState B s₁` along a finset equality `s₁ = s₂`. -/
private def ReducedState.cast {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    {s₁ s₂ : Finset (Fin n)} (st : ReducedState B s₁) (h : s₁ = s₂) :
    ReducedState B s₂ :=
  h ▸ st

private theorem ReducedState.cast_M {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    {s₁ s₂ : Finset (Fin n)} (st : ReducedState B s₁) (h : s₁ = s₂) :
    (st.cast h).M = st.M := by
  subst h
  rfl

/-- The provenance matrix `st.U` of a `FullReducedState B` has linearly independent columns,
hence is invertible (`IsUnit st.U.det`). -/
theorem FullReducedState.isUnit_det_U {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    (st : FullReducedState B) : IsUnit st.U.det := by
  have hli : LinearIndependent (ZMod 2) st.U.col := by
    let e : Fin n ≃ {k : Fin n // k ∈ (Finset.univ : Finset (Fin n))} :=
      (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _).symm
    exact st.indep_U.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det st.U).mp
    ((Matrix.linearIndependent_col_iff_isUnit (A := st.U)).mp hli)

/-- A `FullReducedState B` computes the exact rank of `B` via `pivotCount st.low`
(`main.tex:576`). -/
theorem FullReducedState.rank_eq_pivotCount {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    (st : FullReducedState B) : B.rank = pivotCount st.low := by
  rw [← rank_eq_pivotCount_of_isColumnReduced st.isColumnReduced, st.eq_mul]
  have hU := st.isUnit_det_U
  have hle1 : (B * st.U).rank ≤ B.rank := Matrix.rank_mul_le_left B st.U
  have hle2 : B.rank ≤ (B * st.U).rank := by
    have hinv : (B * st.U) * st.U⁻¹ = B := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv st.U hU, Matrix.mul_one]
    conv_lhs => rw [← hinv]
    exact Matrix.rank_mul_le_left (B * st.U) st.U⁻¹
  exact le_antisymm hle2 hle1

/-- Reduce a candidate column `(v, u)` against the already-reduced columns owned by `low`,
returning `(v', u', ops)` where `ops` counts the number of column additions performed. -/
private def reduceColAux (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (U : Matrix (Fin n) (Fin n) (ZMod 2)) (low : Fin m → Option (Fin n))
    (hlow : ∀ r k, low r = some k → lowRow (M.col k) = some r)
    (v : Fin m → ZMod 2) (u : Fin n → ZMod 2) :
    (Fin m → ZMod 2) × (Fin n → ZMod 2) × ℕ :=
  match hv : lowRow v with
  | none => (v, u, 0)
  | some r =>
    match hr : low r with
    | none => (v, u, 0)
    | some k =>
      have hdec : lowRowVal (v + M.col k) < lowRowVal v := lowRowVal_add_lt hv (hlow r k hr)
      let res := reduceColAux M U low hlow (v + M.col k) (u + U.col k)
      (res.1, res.2.1, res.2.2 + 1)
termination_by lowRowVal v

private theorem reduceColAux_spec {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    {active : Finset (Fin n)} (st : ReducedState B active)
    (v : Fin m → ZMod 2) (u : Fin n → ZMod 2)
    (hv : v = B.mulVec u)
    {j : Fin n} (hj : j ∉ active) (huj : u j = 1)
    (husupp : ∀ i ∉ insert j active, u i = 0) :
    let hlow : ∀ r k, st.low r = some k → lowRow (st.M.col k) = some r :=
      fun r k h => ((st.pivot_iff r k).mp h).2
    let res := reduceColAux st.M st.U st.low hlow v u
    res.1 = B.mulVec res.2.1 ∧
    res.2.1 j = 1 ∧
    (∀ i ∉ insert j active, res.2.1 i = 0) ∧
    (∀ r, lowRow res.1 = some r → st.low r = none) ∧
    res.2.2 ≤ lowRowVal v := by
  have hlow : ∀ r k, st.low r = some k → lowRow (st.M.col k) = some r :=
    fun r k h => ((st.pivot_iff r k).mp h).2
  dsimp only
  induction hval : lowRowVal v using Nat.strong_induction_on generalizing v u with
  | ind d ih =>
    rw [reduceColAux]
    split
    · rename_i hlv
      refine ⟨hv, huj, husupp, ?_, Nat.zero_le _⟩
      intro r hr
      rw [hlv] at hr
      cases hr
    · rename_i r hlv
      split
      · rename_i hlr
        refine ⟨hv, huj, husupp, fun r' hr' => ?_, Nat.zero_le _⟩
        rw [hlv] at hr'
        cases Option.some.inj hr'
        exact hlr
      · rename_i k hlr
        have hk_act : k ∈ active := ((st.pivot_iff r k).mp hlr).1
        have hlt : lowRowVal (v + st.M.col k) < d := by
          rw [← hval]
          exact lowRowVal_add_lt hlv (hlow r k hlr)
        have hv' : v + st.M.col k = B.mulVec (u + st.U.col k) := by
          rw [Matrix.mulVec_add, hv, st.col_eq k hk_act]
        have huj' : (u + st.U.col k) j = 1 := by
          rw [Pi.add_apply, Matrix.col_apply, st.supp_U k hk_act j hj, add_zero, huj]
        have husupp' : ∀ i ∉ insert j active, (u + st.U.col k) i = 0 := by
          intro i hi
          have hi_not_act : i ∉ active := fun ha => hi (Finset.mem_insert_of_mem ha)
          rw [Pi.add_apply, Matrix.col_apply, husupp i hi, st.supp_U k hk_act i hi_not_act,
            add_zero]
        have hrec := ih (lowRowVal (v + st.M.col k)) hlt (v + st.M.col k) (u + st.U.col k)
          hv' huj' husupp' rfl
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        dsimp only
        omega

/-- Insert and reduce a single column `j ∉ active` against an existing `ReducedState B active`,
leaving all columns in `active` untouched and performing at most `m` column additions. -/
private def insertReducedCol {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    {active : Finset (Fin n)} (st : ReducedState B active)
    (j : Fin n) (hj : j ∉ active) :
    ReducedState B (insert j active) × ℕ :=
  let hlow : ∀ r k, st.low r = some k → lowRow (st.M.col k) = some r :=
    fun r k h => ((st.pivot_iff r k).mp h).2
  let res := reduceColAux st.M st.U st.low hlow (B.col j) (Pi.single j 1)
  let M' : Matrix (Fin m) (Fin n) (ZMod 2) := fun r k => if k = j then res.1 r else st.M r k
  let U' : Matrix (Fin n) (Fin n) (ZMod 2) := fun i k => if k = j then res.2.1 i else st.U i k
  let low' : Fin m → Option (Fin n) := fun r =>
    if lowRow res.1 = some r then some j else st.low r
  have hspec := reduceColAux_spec st (B.col j) (Pi.single j 1)
    (by
      ext r
      simp [Matrix.col_apply, Matrix.mulVec, dotProduct, Pi.single_apply])
    hj (by simp) (fun i hi => by
      have hne : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j active)
      simp [Pi.single_eq_of_ne hne])
  have hMcol_j : M'.col j = res.1 := by ext r; change M' r j = res.1 r; simp [M']
  have hMcol_ne : ∀ k, k ≠ j → M'.col k = st.M.col k := fun k hk => by
    ext r; change M' r k = st.M r k; simp [M', hk]
  have hUcol_j : U'.col j = res.2.1 := by ext i; change U' i j = res.2.1 i; simp [U']
  have hUcol_ne : ∀ k, k ≠ j → U'.col k = st.U.col k := fun k hk => by
    ext i; change U' i k = st.U i k; simp [U', hk]
  ( { M := M'
      U := U'
      low := low'
      col_eq := fun k hk => by
        by_cases hkj : k = j
        · subst hkj; rw [hMcol_j, hUcol_j]; exact hspec.1
        · rw [hMcol_ne k hkj, hUcol_ne k hkj]
          exact st.col_eq k (Finset.mem_of_mem_insert_of_ne hk hkj)
      pivot_iff := fun r k => by
        dsimp only [low']
        split_ifs with hres
        · constructor
          · intro hkj
            cases Option.some.inj hkj
            exact ⟨Finset.mem_insert_self j active, by rw [hMcol_j]; exact hres⟩
          · rintro ⟨hk, hcol⟩
            by_cases hkj : k = j
            · rw [hkj]
            · have hk_act : k ∈ active := Finset.mem_of_mem_insert_of_ne hk hkj
              rw [hMcol_ne k hkj] at hcol
              have hst := (st.pivot_iff r k).mpr ⟨hk_act, hcol⟩
              have hnone := hspec.2.2.2.1 r hres
              rw [hnone] at hst
              cases hst
        · constructor
          · intro hst
            have ⟨hk_act, hcol⟩ := (st.pivot_iff r k).mp hst
            have hkj : k ≠ j := fun h => hj (h ▸ hk_act)
            exact ⟨Finset.mem_insert_of_mem hk_act, by rw [hMcol_ne k hkj]; exact hcol⟩
          · rintro ⟨hk, hcol⟩
            by_cases hkj : k = j
            · subst hkj
              rw [hMcol_j] at hcol
              exact (hres hcol).elim
            · have hk_act : k ∈ active := Finset.mem_of_mem_insert_of_ne hk hkj
              rw [hMcol_ne k hkj] at hcol
              exact (st.pivot_iff r k).mpr ⟨hk_act, hcol⟩
      supp_U := fun k hk i hi => by
        by_cases hkj : k = j
        · rw [hkj]
          change U'.col j i = 0
          rw [hUcol_j]
          exact hspec.2.2.1 i hi
        · change U'.col k i = 0
          rw [hUcol_ne k hkj]
          exact st.supp_U k (Finset.mem_of_mem_insert_of_ne hk hkj) i
            (fun ha => hi (Finset.mem_insert_of_mem ha))
      indep_U := by
        classical
        rw [Fintype.linearIndependent_iff]
        intro c hsum
        have hj_mem : j ∈ insert j active := Finset.mem_insert_self j active
        have hcj : c ⟨j, hj_mem⟩ = 0 := by
          have heval := congrFun hsum j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
          have hsingle : ∑ k : {k : Fin n // k ∈ insert j active}, c k * U'.col k.1 j =
              c ⟨j, hj_mem⟩ * U'.col j j := by
            refine Finset.sum_eq_single (⟨j, hj_mem⟩ : {k : Fin n // k ∈ insert j active})
              (fun k _ hkne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
            have hkj : k.1 ≠ j := fun h => hkne (Subtype.ext h)
            have hk_act : k.1 ∈ active := Finset.mem_of_mem_insert_of_ne k.2 hkj
            rw [hUcol_ne k.1 hkj, Matrix.col_apply, st.supp_U k.1 hk_act j hj, mul_zero]
          rw [hsingle, hUcol_j, hspec.2.1, mul_one] at heval
          exact heval
        have hact_sum : ∑ k : {k : Fin n // k ∈ active},
            c ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • st.U.col k.1 = 0 := by
          ext i
          have heval := congrFun hsum i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval ⊢
          rw [← heval]
          have hsplit :
              ∑ k : {k : Fin n // k ∈ insert j active}, c k * U'.col k.1 i =
                c ⟨j, hj_mem⟩ * U'.col j i +
                  ∑ k : {k : Fin n // k ∈ active},
                    c ⟨k.1, Finset.mem_insert_of_mem k.2⟩ * st.U.col k.1 i := by
            rw [← Finset.add_sum_erase _ _
              (Finset.mem_univ (⟨j, hj_mem⟩ : {k : Fin n // k ∈ insert j active}))]
            congr 1
            symm
            refine Finset.sum_bij
              (fun (k : {k : Fin n // k ∈ active}) _ =>
                (⟨k.1, Finset.mem_insert_of_mem k.2⟩ : {k : Fin n // k ∈ insert j active}))
              ?_ ?_ ?_ ?_
            · intro k _
              refine Finset.mem_erase.mpr ⟨fun h => hj (Subtype.mk.inj h ▸ k.2),
                Finset.mem_univ _⟩
            · intro a _ b _ h
              exact Subtype.ext (Subtype.mk.inj h)
            · intro k hk
              have hkj : k.1 ≠ j := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h)
              exact ⟨⟨k.1, Finset.mem_of_mem_insert_of_ne k.2 hkj⟩, Finset.mem_univ _, rfl⟩
            · intro k _
              have hkj : k.1 ≠ j := fun h => hj (h ▸ k.2)
              rw [hUcol_ne k.1 hkj]
          rw [hsplit, hcj, zero_mul, zero_add]
        have hact_zero := Fintype.linearIndependent_iff.mp st.indep_U _ hact_sum
        intro k
        by_cases hkj : k.1 = j
        · have : k = ⟨j, hj_mem⟩ := Subtype.ext hkj
          rw [this, hcj]
        · have hk_act : k.1 ∈ active := Finset.mem_of_mem_insert_of_ne k.2 hkj
          exact hact_zero ⟨k.1, hk_act⟩ },
    res.2.2 )

private theorem insertReducedCol_col_eq {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    {active : Finset (Fin n)} (st : ReducedState B active)
    (j : Fin n) (hj : j ∉ active) {k : Fin n} (hk : k ≠ j) :
    (insertReducedCol st j hj).1.M.col k = st.M.col k := by
  ext r
  change (if k = j then _ else st.M r k) = st.M r k
  simp [hk]

private theorem insertReducedCol_ops_le {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    {active : Finset (Fin n)} (st : ReducedState B active)
    (j : Fin n) (hj : j ∉ active) :
    (insertReducedCol st j hj).2 ≤ m := by
  dsimp only [insertReducedCol]
  have hspec := reduceColAux_spec st (B.col j) (Pi.single j 1)
    (by ext r; simp [Matrix.col_apply, Matrix.mulVec, dotProduct, Pi.single_apply])
    hj (by simp) (fun i hi => by
      have hne : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j active)
      simp [Pi.single_eq_of_ne hne])
  exact hspec.2.2.2.2.trans (lowRowVal_le _)

/-- Iteratively insert and reduce a duplicate-free list `L` of columns disjoint from `active`. -/
private def insertReducedCols {B : Matrix (Fin m) (Fin n) (ZMod 2)} :
    ∀ (L : List (Fin n)) (active : Finset (Fin n)) (_st : ReducedState B active)
      (_hnd : L.Nodup) (_hdisj : ∀ j ∈ L, j ∉ active),
      ReducedState B (L.toFinset ∪ active) × ℕ
  | [], active, st, _, _ => (st.cast (by simp), 0)
  | j :: L, active, st, hnd, hdisj =>
    have hj : j ∉ active := hdisj j (List.mem_cons_self ..)
    have hndL : L.Nodup := (List.nodup_cons.mp hnd).2
    have hjL : j ∉ L := (List.nodup_cons.mp hnd).1
    have hdisjL : ∀ k ∈ L, k ∉ insert j active := fun k hk hmem => by
      rcases Finset.mem_insert.mp hmem with rfl | hact
      · exact hjL hk
      · exact hdisj k (List.mem_cons_of_mem j hk) hact
    let step1 := insertReducedCol st j hj
    let rest := insertReducedCols L (insert j active) step1.1 hndL hdisjL
    have heq : L.toFinset ∪ insert j active = (j :: L).toFinset ∪ active := by
      ext x; simp [Finset.mem_insert]
    (rest.1.cast heq, step1.2 + rest.2)

private theorem insertReducedCols_col_eq {B : Matrix (Fin m) (Fin n) (ZMod 2)} :
    ∀ (L : List (Fin n)) (active : Finset (Fin n)) (st : ReducedState B active)
      (hnd : L.Nodup) (hdisj : ∀ j ∈ L, j ∉ active) {k : Fin n} (_hk : k ∉ L),
      (insertReducedCols L active st hnd hdisj).1.M.col k = st.M.col k
  | [], active, st, _, _, k, _ => by
    dsimp only [insertReducedCols]
    rw [ReducedState.cast_M]
  | j :: L, active, st, hnd, hdisj, k, hk => by
    have hkj : k ≠ j := fun h => hk (h ▸ List.mem_cons_self ..)
    have hkL : k ∉ L := fun h => hk (List.mem_cons_of_mem j h)
    dsimp only [insertReducedCols]
    rw [ReducedState.cast_M, insertReducedCols_col_eq L _ _ _ _ hkL,
      insertReducedCol_col_eq st j _ hkj]

private theorem insertReducedCols_ops_le {B : Matrix (Fin m) (Fin n) (ZMod 2)} :
    ∀ (L : List (Fin n)) (active : Finset (Fin n)) (st : ReducedState B active)
      (hnd : L.Nodup) (hdisj : ∀ j ∈ L, j ∉ active),
      (insertReducedCols L active st hnd hdisj).2 ≤ L.length * m
  | [], active, st, _, _ => by simp [insertReducedCols]
  | j :: L, active, st, hnd, hdisj => by
    have hj : j ∉ active := hdisj j (List.mem_cons_self ..)
    have hndL : L.Nodup := (List.nodup_cons.mp hnd).2
    have hjL : j ∉ L := (List.nodup_cons.mp hnd).1
    have hdisjL : ∀ k ∈ L, k ∉ insert j active := fun k hk hmem => by
      rcases Finset.mem_insert.mp hmem with rfl | hact
      · exact hjL hk
      · exact hdisj k (List.mem_cons_of_mem j hk) hact
    dsimp only [insertReducedCols]
    have h1 := insertReducedCol_ops_le st j hj
    have h2 := insertReducedCols_ops_le L (insert j active) (insertReducedCol st j hj).1 hndL hdisjL
    simp only [List.length_cons]
    linarith

/-- Empty initial `ReducedState B ∅`. -/
private def emptyReducedState (B : Matrix (Fin m) (Fin n) (ZMod 2)) : ReducedState B ∅ where
  M := 0
  U := 0
  low := fun _ => none
  col_eq _ hk := (Finset.notMem_empty _ hk).elim
  pivot_iff _ _ := by simp
  supp_U _ hk := (Finset.notMem_empty _ hk).elim
  indep_U := by
    rw [Fintype.linearIndependent_iff]
    intro _ _ k
    exact (Finset.notMem_empty _ k.2).elim

/-- **Full column reduction over `ZMod 2`** (`main.tex:483`, `main.tex:570`, `main.tex:673-677`):
produces a `FullReducedState B` together with the exact count of column additions performed. -/
def fullReduce (B : Matrix (Fin m) (Fin n) (ZMod 2)) : FullReducedState B × ℕ :=
  let L := List.finRange n
  have hnd : L.Nodup := List.nodup_finRange n
  have hdisj : ∀ j ∈ L, j ∉ (∅ : Finset (Fin n)) := fun _ _ => Finset.notMem_empty _
  let res := insertReducedCols L ∅ (emptyReducedState B) hnd hdisj
  have heq : L.toFinset ∪ ∅ = Finset.univ := by
    ext j; simp [L]
  (res.1.cast heq, res.2)

/-- `fullReduce B` computes the exact rank of `B` via `pivotCount`. -/
theorem fullReduce_rank_eq_pivotCount (B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    B.rank = pivotCount (fullReduce B).1.low :=
  (fullReduce B).1.rank_eq_pivotCount

/-- `fullReduce B` performs at most `n * m` column additions, hence at most `n * m^2 ≤ (max m n)^3`
field operations (`main.tex:673-677`). -/
theorem fullReduce_ops_le (B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (fullReduce B).2 ≤ n * m := by
  dsimp only [fullReduce]
  simpa [List.length_finRange] using
    insertReducedCols_ops_le (List.finRange n) ∅ (emptyReducedState B)
      (List.nodup_finRange n) (fun _ _ => Finset.notMem_empty _)

/-- Cubic worst-case entry-operation envelope `O(N^3)` for `fullReduce B` with `N = max m n`
(`main.tex:673-677`). -/
theorem fullReduce_entry_ops_le_cube (B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (fullReduce B).2 * m ≤ (max m n) ^ 3 := by
  have h1 := fullReduce_ops_le B
  have hm : m ≤ max m n := le_max_left m n
  have hn : n ≤ max m n := le_max_right m n
  calc
    (fullReduce B).2 * m ≤ (n * m) * m := Nat.mul_le_mul_right m h1
    _ ≤ (max m n * max m n) * max m n :=
      Nat.mul_le_mul (Nat.mul_le_mul hn hm) hm
    _ = (max m n) ^ 3 := by ring

/-! ### Case 1 Counterexample: Naive Pivot-Only Replacement Without Dependency Reset
(`main.tex:575`) -/

/-- Literal pivot-only replacement of column `j` in a reduced matrix `(M, low)` by `bNew`:
clears `j`'s pivot from `low`, reduces `bNew` against remaining pivots, updates column `j`, and
assigns its new pivot without resetting other columns whose reduced forms depended on column `j`
(`main.tex:575`). -/
def naiveReplaceCol (M : Matrix (Fin m) (Fin n) (ZMod 2)) (low : Fin m → Option (Fin n))
    (hlow : ∀ r k, low r = some k → lowRow (M.col k) = some r)
    (j : Fin n) (bNew : Fin m → ZMod 2) :
    Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → Option (Fin n)) :=
  let lowCleared : Fin m → Option (Fin n) := fun r =>
    if low r = some j then none else low r
  have hlowCleared : ∀ r k, lowCleared r = some k → lowRow (M.col k) = some r := by
    intro r k h
    dsimp only [lowCleared] at h
    by_cases hEq : low r = some j
    · simp [hEq] at h
    · simp only [hEq, ↓reduceIte] at h
      exact hlow r k h
  let res := reduceColAux M 0 lowCleared hlowCleared bNew 0
  let M' : Matrix (Fin m) (Fin n) (ZMod 2) := fun r k => if k = j then res.1 r else M r k
  let low' : Fin m → Option (Fin n) := fun r =>
    if lowRow res.1 = some r then some j else lowCleared r
  (M', low')

/-- Simplicial boundary matrix `∂_1` (over `ZMod 2`) of the 3-vertex triangle on `{0, 1, 2}`
with columns `e₀ = {0, 2}`, `e₁ = {1, 2}`, `e₂ = {0, 1}`. -/
def triangleBoundary₁ : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun r c =>
    match r, c with
    | 0, 0 => 1 | 1, 0 => 0 | 2, 0 => 1
    | 0, 1 => 0 | 1, 1 => 1 | 2, 1 => 1
    | 0, 2 => 1 | 1, 2 => 1 | 2, 2 => 0

/-- Updated boundary matrix `∂_1'` after deleting edge `e₀ = {0, 2}` (replacing column `0` with
the zero column); the remaining two edges `{1, 2}` and `{0, 1}` form a connected spanning path on
`{0, 1, 2}` of exact rank `2`. -/
def triangleBoundary₁Deleted : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun r c =>
    match r, c with
    | 0, 0 => 0 | 1, 0 => 0 | 2, 0 => 0
    | 0, 1 => 0 | 1, 1 => 1 | 2, 1 => 1
    | 0, 2 => 1 | 1, 2 => 1 | 2, 2 => 0

/-- Incidence characterization of `triangleBoundary₁`: column `0` is `{0, 2}`, column `1` is
`{1, 2}`, and column `2` is `{0, 1}`. -/
theorem triangleBoundary₁_eq_one_iff (r c : Fin 3) :
    triangleBoundary₁ r c = 1 ↔
      (c = 0 ∧ (r = 0 ∨ r = 2)) ∨ (c = 1 ∧ (r = 1 ∨ r = 2)) ∨ (c = 2 ∧ (r = 0 ∨ r = 1)) := by
  fin_cases r <;> fin_cases c <;> decide

/-- `triangleBoundary₁Deleted` agrees with `triangleBoundary₁` on all columns outside `{0}`. -/
theorem triangleBoundary₁Deleted_col_eq {j : Fin 3} (hj : j ∉ ({0} : Finset (Fin 3))) :
    triangleBoundary₁Deleted.col j = triangleBoundary₁.col j := by
  ext r
  fin_cases j
  · exact (hj (Finset.mem_singleton_self 0)).elim
  · fin_cases r <;> rfl
  · fin_cases r <;> rfl

/-- Column-reduced form of `triangleBoundary₁`: column `0` is `(1,0,1)`, column `1` reduces to
`(1,1,0)`, and column `2` reduces to `(0,0,0)`. -/
def triangleReducedM : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun r c =>
    match r, c with
    | 0, 0 => 1 | 1, 0 => 0 | 2, 0 => 1
    | 0, 1 => 1 | 1, 1 => 1 | 2, 1 => 0
    | 0, 2 => 0 | 1, 2 => 0 | 2, 2 => 0

/-- Low-pivot map of `triangleReducedM`: `low(2) = 0`, `low(1) = 1`, `low(0) = none`. -/
def triangleReducedLow : Fin 3 → Option (Fin 3)
  | 0 => none
  | 1 => some 1
  | 2 => some 0

/-- Invertible column-operation matrix `U` witnessing `triangleReducedM = triangleBoundary₁ * U`. -/
def triangleReducedU : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun r c =>
    match r, c with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

/-- Pivot invariant of `triangleReducedM` and `triangleReducedLow`. -/
theorem triangleReducedLow_spec :
    ∀ r k, triangleReducedLow r = some k → lowRow (triangleReducedM.col k) = some r :=
  fun r k h => by
    fin_cases r <;> fin_cases k <;> simp [triangleReducedLow] at h <;> decide

private theorem naiveReplaceCol_zero (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (low : Fin m → Option (Fin n))
    (hlow : ∀ r k, low r = some k → lowRow (M.col k) = some r) (j : Fin n) :
    naiveReplaceCol M low hlow j 0 =
      (fun r k => if k = j then 0 else M r k,
        fun r => if low r = some j then none else low r) := by
  have hz : lowRow (0 : Fin m → ZMod 2) = none := (lowRow_eq_none_iff 0).mpr rfl
  unfold naiveReplaceCol
  have haux :
      reduceColAux M 0 (fun r => if low r = some j then none else low r)
        (fun r k h => by
          by_cases hEq : low r = some j
          · simp [hEq] at h
          · simp only [hEq, ↓reduceIte] at h
            exact hlow r k h) 0 0 = (0, 0, 0) := by
    rw [reduceColAux]
    split
    · rfl
    · rename_i r hr
      rw [hz] at hr
      cases hr
  simp only [haux, hz, reduceCtorEq, ↓reduceIte, Pi.zero_apply]
  rfl

/-- **Counterexample to naive pivot-only localized column replacement (`main.tex:575`)**:
On the `3 × 3` simplicial boundary matrix `∂_1` of a triangle (`rank = 2`), deleting edge
`e₀ = {0, 2}` leaves a connected 2-edge path (`triangleBoundary₁Deleted`, true `rank = 2`),
yet `naiveReplaceCol` clears `low(2) = 0`, leaves the stale reduced columns `1` and `2` untouched,
and produces a column-reduced state with `pivotCount = 1 ≠ 2 = rank(triangleBoundary₁Deleted)`. -/
theorem naive_localized_update_rank_mismatch :
    triangleReducedM = triangleBoundary₁ * triangleReducedU ∧
    IsUnit triangleReducedU.det ∧
    IsColumnReduced triangleReducedM triangleReducedLow ∧
    triangleBoundary₁.rank = 2 ∧
    triangleBoundary₁Deleted.rank = 2 ∧
    let res := naiveReplaceCol triangleReducedM triangleReducedLow triangleReducedLow_spec 0 0
    IsColumnReduced res.1 res.2 ∧
    pivotCount res.2 = 1 ∧
    pivotCount res.2 ≠ triangleBoundary₁Deleted.rank := by
  have hmul : triangleReducedM = triangleBoundary₁ * triangleReducedU := by decide
  have hdet : triangleReducedU.det = 1 := by decide
  have hunit : IsUnit triangleReducedU.det := by rw [hdet]; exact isUnit_one
  have hred : IsColumnReduced triangleReducedM triangleReducedLow := by
    intro r j
    fin_cases r <;> fin_cases j <;> decide
  have hrank1 : triangleBoundary₁.rank = 2 := by
    have hpiv : pivotCount triangleReducedLow = 2 := by decide
    have hM : triangleReducedM.rank = 2 := by
      rw [rank_eq_pivotCount_of_isColumnReduced hred, hpiv]
    have hle1 : triangleReducedM.rank ≤ triangleBoundary₁.rank := by
      rw [hmul]; exact Matrix.rank_mul_le_left _ _
    have hle2 : triangleBoundary₁.rank ≤ triangleReducedM.rank := by
      have hinv : triangleReducedM * triangleReducedU⁻¹ = triangleBoundary₁ := by
        rw [hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
      conv_lhs => rw [← hinv]
      exact Matrix.rank_mul_le_left _ _
    omega
  have hrank2 : triangleBoundary₁Deleted.rank = 2 := by
    let lowDel : Fin 3 → Option (Fin 3) := fun r =>
      match r with
      | 0 => none
      | 1 => some 2
      | 2 => some 1
    have hredDel : IsColumnReduced triangleBoundary₁Deleted lowDel := by
      intro r j
      fin_cases r <;> fin_cases j <;> decide
    rw [rank_eq_pivotCount_of_isColumnReduced hredDel]
    decide
  have hnaive :=
    naiveReplaceCol_zero triangleReducedM triangleReducedLow triangleReducedLow_spec 0
  have hredNaive :
      IsColumnReduced
        (naiveReplaceCol triangleReducedM triangleReducedLow triangleReducedLow_spec 0 0).1
        (naiveReplaceCol triangleReducedM triangleReducedLow triangleReducedLow_spec 0 0).2 := by
    rw [hnaive]
    intro r j
    fin_cases r <;> fin_cases j <;> decide
  have hpivNaive :
      pivotCount
        (naiveReplaceCol triangleReducedM triangleReducedLow triangleReducedLow_spec 0 0).2 =
        1 := by
    rw [hnaive]
    decide
  refine ⟨hmul, hunit, hred, hrank1, hrank2, hredNaive, hpivNaive, by omega⟩

/-! ### Repaired Exact Localized Column Reduction via Dependency Cone (`main.tex:554-577`) -/

/-- One-step dependency expansion under provenance matrix `U`: adds every column `k` whose
reduced expression used some column `i ∈ S` (`U i k ≠ 0`). -/
def dependencyStep (U : Matrix (Fin n) (Fin n) (ZMod 2)) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ Finset.univ.filter fun k => ∃ i ∈ S, U i k ≠ 0

/-- Transitive **dependency cone** `dependencyClosure U R`: the smallest superset of `R` closed
under `U`-dependencies (`i ∈ S ∧ U i k ≠ 0 → k ∈ S`). -/
def dependencyClosure (U : Matrix (Fin n) (Fin n) (ZMod 2)) (R : Finset (Fin n)) : Finset (Fin n) :=
  (dependencyStep U)^[n] R

private theorem subset_dependencyStep (U : Matrix (Fin n) (Fin n) (ZMod 2)) (S : Finset (Fin n)) :
    S ⊆ dependencyStep U S :=
  Finset.subset_union_left

private theorem dependencyStep_mono (U : Matrix (Fin n) (Fin n) (ZMod 2))
    {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) :
    dependencyStep U S₁ ⊆ dependencyStep U S₂ := by
  intro k hk
  rcases Finset.mem_union.mp hk with h1 | h2
  · exact Finset.mem_union_left _ (h h1)
  · obtain ⟨i, hi, hui⟩ := (Finset.mem_filter.mp h2).2
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, i, h hi, hui⟩)

/-- `R ⊆ dependencyClosure U R`. -/
theorem subset_dependencyClosure (U : Matrix (Fin n) (Fin n) (ZMod 2)) (R : Finset (Fin n)) :
    R ⊆ dependencyClosure U R := by
  unfold dependencyClosure
  suffices ∀ t, R ⊆ (dependencyStep U)^[t] R from this n
  intro t
  induction t with
  | zero => exact Finset.Subset.rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_dependencyStep U _)

/-- `dependencyClosure U R` is a fixed point of `dependencyStep U`. -/
theorem dependencyStep_dependencyClosure (U : Matrix (Fin n) (Fin n) (ZMod 2))
    (R : Finset (Fin n)) :
    dependencyStep U (dependencyClosure U R) = dependencyClosure U R := by
  have hmono : ∀ t, (dependencyStep U)^[t] R ⊆ (dependencyStep U)^[t + 1] R := fun t => by
    rw [Function.iterate_succ_apply']
    exact subset_dependencyStep U _
  have hfix : ∀ t, (dependencyStep U)^[t + 1] R = (dependencyStep U)^[t] R →
      ∀ s, t ≤ s → (dependencyStep U)^[s] R = (dependencyStep U)^[t] R := by
    intro t ht s hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right t d),
        ← Function.iterate_succ_apply' (dependencyStep U) t R, ht]
  by_contra hne
  have hstrict :
      ∀ t ≤ n, ((dependencyStep U)^[t] R).card < ((dependencyStep U)^[t + 1] R).card := by
    intro t ht
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hmono t, fun heq => hne ?_⟩
    have h1 := hfix t heq.symm n ht
    have h2 := hfix t heq.symm (n + 1) (Nat.le_succ_of_le ht)
    rw [Function.iterate_succ_apply'] at h2
    simpa [dependencyClosure, h1] using h2
  have hcard : ∀ t ≤ n + 1, t ≤ ((dependencyStep U)^[t] R).card := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have h1 := ih (Nat.le_of_succ_le ht)
      have h2 := hstrict t (Nat.le_of_succ_le_succ ht)
      omega
  have hle : ((dependencyStep U)^[n + 1] R).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ ((dependencyStep U)^[n + 1] R)
  have hge := hcard (n + 1) le_rfl
  omega

/-- No column outside `dependencyClosure U R` depends on any column inside it. -/
theorem U_eq_zero_of_mem_dependencyClosure_of_notMem
    (U : Matrix (Fin n) (Fin n) (ZMod 2)) (R : Finset (Fin n))
    {i k : Fin n} (hi : i ∈ dependencyClosure U R) (hk : k ∉ dependencyClosure U R) :
    U i k = 0 := by
  by_contra hne
  have hmem : k ∈ dependencyStep U (dependencyClosure U R) :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, i, hi, hne⟩)
  rw [dependencyStep_dependencyClosure] at hmem
  exact hk hmem

/-- When no unaffected column `k ∉ R` depends on any `j ∈ R`, `dependencyClosure U R = R`. -/
theorem dependencyClosure_eq_self_of_closed (U : Matrix (Fin n) (Fin n) (ZMod 2))
    (R : Finset (Fin n)) (hclosed : ∀ i ∈ R, ∀ k ∉ R, U i k = 0) :
    dependencyClosure U R = R := by
  have hstep : dependencyStep U R = R := by
    ext k
    simp only [dependencyStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hk | ⟨i, hi, hui⟩)
      · exact hk
      · by_contra hnot
        exact hui (hclosed i hi k hnot)
    · exact Or.inl
  unfold dependencyClosure
  suffices ∀ t, (dependencyStep U)^[t] R = R from this n
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, hstep]

/-- Restrict a `FullReducedState B` to the untouched complement `keep = univ \ S` of a
dependency-closed set `S ⊇ R` for an updated matrix `B'` agreeing with `B` outside `R`. -/
private def restrictToKeep {B B' : Matrix (Fin m) (Fin n) (ZMod 2)}
    (st : FullReducedState B) (R : Finset (Fin n))
    (hagree : ∀ j ∉ R, B'.col j = B.col j) :
    ReducedState B' (Finset.univ \ dependencyClosure st.U R) :=
  let S := dependencyClosure st.U R
  let keep := Finset.univ \ S
  { M := st.M
    U := st.U
    low := fun r =>
      match st.low r with
      | none => none
      | some k => if k ∈ keep then some k else none
    col_eq := fun k hk => by
      have hkS : k ∉ S := (Finset.mem_sdiff.mp hk).2
      rw [st.col_eq k (Finset.mem_univ k)]
      ext r
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiR : i ∈ R
      · have hiS : i ∈ S := subset_dependencyClosure st.U R hiR
        rw [Matrix.col_apply, U_eq_zero_of_mem_dependencyClosure_of_notMem st.U R hiS hkS,
          mul_zero, mul_zero]
      · have hcol := congrFun (hagree i hiR) r
        simp only [Matrix.col_apply] at hcol
        rw [hcol]
    pivot_iff := fun r k => by
      cases hlr : st.low r with
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨_, hcol⟩
          have hst := (st.pivot_iff r k).mpr ⟨Finset.mem_univ k, hcol⟩
          rw [hlr] at hst
          cases hst
      | some k' =>
        dsimp only
        split_ifs with hk'
        · constructor
          · intro heq
            cases Option.some.inj heq
            exact ⟨hk', ((st.pivot_iff r k).mp hlr).2⟩
          · rintro ⟨_, hcol⟩
            have hst := (st.pivot_iff r k).mpr ⟨Finset.mem_univ k, hcol⟩
            rw [hlr] at hst
            exact hst
        · constructor
          · intro h; cases h
          · rintro ⟨hk_keep, hcol⟩
            have hst := (st.pivot_iff r k).mpr ⟨Finset.mem_univ k, hcol⟩
            rw [hlr] at hst
            cases Option.some.inj hst
            exact (hk' hk_keep).elim
    supp_U := fun k hk i hi => by
      have hkS : k ∉ S := (Finset.mem_sdiff.mp hk).2
      have hiS : i ∈ S := by
        by_contra hnot
        exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
      exact U_eq_zero_of_mem_dependencyClosure_of_notMem st.U R hiS hkS
    indep_U := by
      let emb : {k : Fin n // k ∈ keep} → {k : Fin n // k ∈ (Finset.univ : Finset (Fin n))} :=
        fun k => ⟨k.1, Finset.mem_univ k.1⟩
      exact st.indep_U.comp emb fun a b h => Subtype.ext (Subtype.mk.inj h) }

/-- **Repaired localized column update** (`main.tex:554-577`, `main.tex:651`): given a fully
reduced state `st` for `B` and an updated matrix `B'` agreeing with `B` outside `R`, resets ONLY
the dependency cone `S = dependencyClosure st.U R` and re-reduces `S` against the untouched
columns `keep = univ \ S`. Returns the updated `FullReducedState B'` and the number of column
additions performed. -/
noncomputable def localizedUpdate {B B' : Matrix (Fin m) (Fin n) (ZMod 2)}
    (st : FullReducedState B) (R : Finset (Fin n))
    (hagree : ∀ j ∉ R, B'.col j = B.col j) :
    FullReducedState B' × ℕ :=
  let S := dependencyClosure st.U R
  let keep := Finset.univ \ S
  let L := S.toList
  have hnd : L.Nodup := Finset.nodup_toList S
  have hdisj : ∀ j ∈ L, j ∉ keep := fun j hj hmem =>
    (Finset.mem_sdiff.mp hmem).2 (Finset.mem_toList.mp hj)
  let res := insertReducedCols L keep (restrictToKeep st R hagree) hnd hdisj
  have heq : L.toFinset ∪ keep = Finset.univ := by
    ext j
    simp only [L, keep, Finset.mem_union, List.mem_toFinset, Finset.mem_toList, Finset.mem_sdiff,
      Finset.mem_univ, true_and, iff_true]
    exact em (j ∈ S)
  (res.1.cast heq, res.2)

/-- `localizedUpdate` preserves exact rank: `rank(B') = pivotCount low'` (`main.tex:576`). -/
theorem localizedUpdate_rank_eq_pivotCount {B B' : Matrix (Fin m) (Fin n) (ZMod 2)}
    (st : FullReducedState B) (R : Finset (Fin n))
    (hagree : ∀ j ∉ R, B'.col j = B.col j) :
    B'.rank = pivotCount (localizedUpdate st R hagree).1.low :=
  (localizedUpdate st R hagree).1.rank_eq_pivotCount

/-- `localizedUpdate` leaves every column outside `dependencyClosure st.U R` completely
untouched (`main.tex:563`, `main.tex:576`, `main.tex:651`). -/
theorem localizedUpdate_col_eq_of_notMem {B B' : Matrix (Fin m) (Fin n) (ZMod 2)}
    (st : FullReducedState B) (R : Finset (Fin n))
    (hagree : ∀ j ∉ R, B'.col j = B.col j)
    {k : Fin n} (hk : k ∉ dependencyClosure st.U R) :
    (localizedUpdate st R hagree).1.M.col k = st.M.col k := by
  dsimp only [localizedUpdate]
  rw [ReducedState.cast_M]
  have hkL : k ∉ (dependencyClosure st.U R).toList := fun h => hk (Finset.mem_toList.mp h)
  simpa [restrictToKeep] using
    insertReducedCols_col_eq (dependencyClosure st.U R).toList
      (Finset.univ \ dependencyClosure st.U R) (restrictToKeep st R hagree)
      (Finset.nodup_toList _) (fun j hj hmem =>
        (Finset.mem_sdiff.mp hmem).2 (Finset.mem_toList.mp hj)) hkL

/-- `localizedUpdate` performs at most `|dependencyClosure st.U R| * m` column additions. -/
theorem localizedUpdate_ops_le {B B' : Matrix (Fin m) (Fin n) (ZMod 2)}
    (st : FullReducedState B) (R : Finset (Fin n))
    (hagree : ∀ j ∉ R, B'.col j = B.col j) :
    (localizedUpdate st R hagree).2 ≤ (dependencyClosure st.U R).card * m := by
  dsimp only [localizedUpdate]
  have h := insertReducedCols_ops_le (dependencyClosure st.U R).toList
    (Finset.univ \ dependencyClosure st.U R) (restrictToKeep st R hagree)
    (Finset.nodup_toList _) (fun j hj hmem =>
      (Finset.mem_sdiff.mp hmem).2 (Finset.mem_toList.mp hj))
  simpa [Finset.length_toList] using h

end LowPivot

/-! ### Selective Rank Caching (`main.tex:640-650`) -/

section SelectiveCaching

/-- If neither the row set (`R_{k-1}`) nor the column set (`R_k`) of a boundary matrix changes,
the matrix is identical and its cached rank is exact (`main.tex:646`). -/
theorem selective_rank_invariance {m n : ℕ} {B B' : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hcols : ∀ j : Fin n, B'.col j = B.col j) :
    B'.rank = B.rank := by
  have hEq : B' = B := by
    ext r j
    exact congrFun (hcols j) r
  rw [hEq]

/-- If the simplex counts in dimension `k` and the boundary ranks `r_k, r_{k+1}` are unchanged
(as happens when `R_{k-1} = R_k = R_{k+1} = ∅`), then the `k`-th Betti number is unchanged
(`main.tex:647-649`). -/
theorem selective_betti_invariance {n_k n_k' r_k r_k' r_succ r_succ' : ℕ}
    (hn : n_k' = n_k) (hr : r_k' = r_k) (hrs : r_succ' = r_succ) :
    n_k' - r_k' - r_succ' = n_k - r_k - r_succ := by
  rw [hn, hr, hrs]

end SelectiveCaching

/-! ### Periodic Recompression Policy & Complexity Envelopes
(`main.tex:527-543`, `main.tex:657-705`) -/

section RecompressionAndComplexity

/-- The locality ratio `ρ_t = (∑ |R_k^C(t)|) / max(1, ∑ |C_k^C(t)|)` (`main.tex:532`). -/
noncomputable def localityRatio (rTotal cTotal : ℕ) : ℝ :=
  (rTotal : ℝ) / ((max 1 cTotal : ℕ) : ℝ)

/-- The locality ratio satisfies `0 ≤ ρ_t ≤ 1` whenever the affected critical cells form a
subset of the critical cells (`rTotal ≤ cTotal`). -/
theorem localityRatio_mem_Icc {rTotal cTotal : ℕ} (hle : rTotal ≤ cTotal) :
    0 ≤ localityRatio rTotal cTotal ∧ localityRatio rTotal cTotal ≤ 1 := by
  unfold localityRatio
  have hpos : (0 : ℝ) < ((max 1 cTotal : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 cTotal))
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hpos]
  exact_mod_cast hle.trans (le_max_right 1 cTotal)

/-- Periodic recompression trigger predicate (`main.tex:534-539`): fires if (1) periodic
`t ≡ 0 (mod m)` (with `m > 0`), (2) locality `ρ_t ≥ τ`, or (3) gating validity fails. -/
def shouldRecompress (m : ℕ) (τ : ℝ) (t rTotal cTotal : ℕ) (gateValid : Bool) : Prop :=
  (0 < m ∧ t % m = 0) ∨ localityRatio rTotal cTotal ≥ τ ∨ gateValid = false

/-- Number of periodic rebuild events in steps `t ∈ {1, ..., T}` with period `M > 0` equals
`T / M` (`main.tex:698-702`). -/
theorem periodic_rebuild_count {M : ℕ} (hM : 0 < M) (T : ℕ) :
    ((Finset.Icc 1 T).filter fun t => t % M = 0).card = T / M := by
  have heq : (Finset.Icc 1 T).filter (fun t => t % M = 0) =
      (Finset.Icc 1 (T / M)).image (fun q => q * M) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, hT⟩, hmod⟩
      refine ⟨t / M, ⟨?_, Nat.div_le_div_right hT⟩, ?_⟩
      · by_contra h0
        have hzero : t / M = 0 := Nat.eq_zero_of_not_pos h0
        have hlt : t < M := (Nat.div_eq_zero_iff_lt hM).mp hzero
        have : t % M = t := Nat.mod_eq_of_lt hlt
        omega
      · have hdm := Nat.div_add_mod t M
        rw [hmod, add_zero, mul_comm] at hdm
        exact hdm
    · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, Nat.mul_mod_left q M⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · calc
          q * M ≤ (T / M) * M := Nat.mul_le_mul_right M hqle
          _ ≤ T := Nat.div_mul_le_self T M
  rw [heq, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right hM hab),
    Nat.card_Icc]
  exact Nat.add_sub_cancel_right (T / M) 1

/-- **Amortized periodic recompression overhead** (`main.tex:702`): over `T > 0` updates with
period `M > 0` and rebuild cost `C_rebuild ≥ 0`, the amortized periodic rebuild cost per update is
at most `C_rebuild / M`. -/
theorem periodic_recompression_amortized_bound {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    {C_rebuild : ℝ} (hC : 0 ≤ C_rebuild) :
    (((Finset.Icc 1 T).filter fun t => t % M = 0).card : ℝ) * C_rebuild / (T : ℝ) ≤
      C_rebuild / (M : ℝ) := by
  rw [periodic_rebuild_count hM T]
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hTr : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdiv : ((T / M : ℕ) : ℝ) * (M : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self T M
  rw [div_le_div_iff₀ hTr hMr]
  nlinarith

/-- **Boundary-matrix assembly face-count bounds** (`main.tex:663`):
for `K` of dimension `≤ d`, the total face-incidence count `∑_{k=1}^d n_k (k + 1)` satisfies
`2 (|K| - n_0) ≤ ∑_{k=1}^d n_k (k + 1) ≤ (d + 1) |K|`. -/
theorem assembly_cost_bounds {ι : Type*}
    (K : AbstractSimplicialComplex ι) (d : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 d, simplexCount K k) ≤
      ∑ k ∈ Finset.Icc 1 d, simplexCount K k * (k + 1) ∧
    ∑ k ∈ Finset.Icc 1 d, simplexCount K k * (k + 1) ≤
      (d + 1) * (∑ k ∈ Finset.range (d + 1), simplexCount K k) := by
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  · calc
      ∑ k ∈ Finset.Icc 1 d, simplexCount K k * (k + 1)
          ≤ ∑ k ∈ Finset.Icc 1 d, simplexCount K k * (d + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Finset.mem_Icc.mp hk).2 1)
      _ ≤ ∑ k ∈ Finset.range (d + 1), simplexCount K k * (d + 1) := by
            refine Finset.sum_le_sum_of_subset ?_
            intro k hk
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
      _ = (d + 1) * ∑ k ∈ Finset.range (d + 1), simplexCount K k := by
            rw [← Finset.sum_mul, mul_comm]

/-- **Localized quadratic complexity equivalence** (`main.tex:686-695`):
for any dimension count `d ≥ 1` and affected critical column counts `s : Fin d → ℕ` with
`sMax = max_k s_k`, `(sMax)^2 ≤ ∑_k s_k^2 ≤ d · (sMax)^2` (so `Θ(∑ s_k^2) = Θ(sMax^2)` for
constant `d ≤ 3`). -/
theorem local_reduction_quadratic_bounds {d : ℕ} (hd : 0 < d) (s : Fin d → ℕ) :
    (Finset.univ.sup s) ^ 2 ≤ ∑ k : Fin d, (s k) ^ 2 ∧
    ∑ k : Fin d, (s k) ^ 2 ≤ d * (Finset.univ.sup s) ^ 2 := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  constructor
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne s
    rw [hk₀]
    exact Finset.single_le_sum (f := fun k => (s k) ^ 2) (fun k _ => Nat.zero_le _)
      (Finset.mem_univ k₀)
  · calc
      ∑ k : Fin d, (s k) ^ 2
          ≤ ∑ _k : Fin d, (Finset.univ.sup s) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact Nat.pow_le_pow_left (Finset.le_sup (Finset.mem_univ k)) 2
      _ = d * (Finset.univ.sup s) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end RecompressionAndComplexity

end Papers.arxiv_2508_14429
