module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punit Kumar Yadav, K. Palpandi, "On Column
   sufficiency and Extended Horizontal Linear Complementarity Problem", arXiv:2504.20377,
   https://arxiv.org/abs/2504.20377. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.ColumnRepresentative
public import Papers.arxiv_2504_20377.ConeSufficiency

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Column Sufficiency, Solution Set Convexity, and Uniqueness for EHLCP

This module formalizes the two-matrix specializations, adjacent-pair X-column-sufficiency,
convexity of the solution set, nonsingular M-matrix solution uniqueness, and Z-matrix cone
convexity for the extended horizontal linear complementarity problem (`EHLCP`) from Punit Kumar
Yadav and K. Palpandi, *On Column sufficiency and Extended Horizontal Linear Complementarity
Problem* (`arXiv:2504.20377v1`, https://arxiv.org/abs/2504.20377):

1. **Pair specializations and adjacent X-column-sufficiency**: equivalence of
   `HasColumnSufficientW ![C₀, C₁]` with `Complementarity.IsXColumnSufficient C₀ C₁`
   (`hasColumnSufficientW_pair_iff_isXColumnSufficient`) and of `HasColumnSufficientW ![1, C]`
   with `Matrix.IsColumnSufficient C` (`hasColumnSufficientW_one_pair_iff_isColumnSufficient`),
   inheritance of `IsXColumnSufficient (C i.castSucc) (C i.succ)` for every adjacent pair of a
   `cS-W` tuple (`HasColumnSufficientW.isXColumnSufficient_pair`), and a `2 × 2` separation
   witness (`exists_hasColumnSufficientW_and_not_zero_pair_fin_two`) showing why adjacent
   inheritance requires Mangasarian–Pang's `x₀ * x₁ = 0` conclusion rather than
   `(x₀, x₁) = (0, 0)`.
2. **Convexity of the EHLCP solution set**: under `HasColumnSufficientW C` and strictly positive
   threshold vectors `d > 0`, `Complementarity.ehlcpSolSet C d q` is convex over `ℝ` for every `q`
   (`HasColumnSufficientW.convex_ehlcpSolSet`).
3. **Unique solvability for nonsingular M-matrices and positive data**: when
   `HasColumnSufficientW C` holds, `C 0` is a nonsingular M-matrix (equivalently an invertible
   Z-matrix with entrywise nonnegative inverse), `q > 0`, and `d > 0`, `ehlcpSolSet C d q`
   collapses to the singleton `{Fin.cons ((C 0)⁻¹ *ᵥ q) 0}`
   (`HasColumnSufficientW.ehlcpSolSet_eq_singleton_of_isNonsingularMMatrix`,
   `HasColumnSufficientW.existsUnique_isEHLCPSolution_of_isNonsingularMMatrix`,
   `HasColumnSufficientW.ehlcpSolSet_eq_singleton_of_isZMatrix_inv_nonneg`,
   `HasColumnSufficientW.existsUnique_isEHLCPSolution_of_isZMatrix_inv_nonneg`).
4. **Convexity from cone column sufficiency under Z-matrix normalization**: combining the Z-matrix
   upgrade with `convex_ehlcpSolSet` yields convexity of `ehlcpSolSet C d q` directly from
   `HasConeColumnSufficientW C` when `IsUnit (C 0)` and every `(C 0)⁻¹ * C i.succ` is a Z-matrix
   (`HasConeColumnSufficientW.convex_ehlcpSolSet_of_isZMatrix`).
5. **Non-degenerate `2 × 2` intended-domain witnesses**: an explicit non-singleton convex solution
   segment on `example44Tuple` (`m = 1`, `d = fun _ ↦ ![1, 1]`, `q = ![1 / 2, 0]`), and a joint
   witness on the non-diagonal Z-matrix triple `zMatrixConeWitness` exhibiting both unique
   solvability at `q = ![1, 1] > 0` (`Fin.cons ![1, 1] 0`) and a non-singleton convex solution
   segment at `q = -(zMatrixConeWitness 1 *ᵥ ![1, 1]) = ![-1, -1]`.

## Main declarations

* `hasColumnSufficientW_pair_iff_isXColumnSufficient`,
  `hasColumnSufficientW_one_pair_iff_isColumnSufficient`,
  `HasColumnSufficientW.isXColumnSufficient_pair`,
  `exists_hasColumnSufficientW_and_not_zero_pair_fin_two`.
* `HasColumnSufficientW.convex_ehlcpSolSet`.
* `HasColumnSufficientW.ehlcpSolSet_eq_singleton_of_isNonsingularMMatrix`,
  `HasColumnSufficientW.existsUnique_isEHLCPSolution_of_isNonsingularMMatrix`,
  `HasColumnSufficientW.ehlcpSolSet_eq_singleton_of_isZMatrix_inv_nonneg`,
  `HasColumnSufficientW.existsUnique_isEHLCPSolution_of_isZMatrix_inv_nonneg`.
* `HasConeColumnSufficientW.convex_ehlcpSolSet_of_isZMatrix`.
* `example44SolOne`, `example44SolTwo`, `example44SolOne_ne_example44SolTwo`,
  `mem_ehlcpSolSet_example44SolOne`, `mem_ehlcpSolSet_example44SolTwo`,
  `convex_ehlcpSolSet_example44Tuple`, `segment_mem_ehlcpSolSet_example44Tuple`,
  `exists_ne_mem_ehlcpSolSet_and_convex_example44Tuple`.
* `isNonsingularMMatrix_zMatrixConeWitness_zero`, `ehlcpSolSet_zMatrixConeWitness_pos`,
  `existsUnique_isEHLCPSolution_zMatrixConeWitness_pos`, `zMatrixWitnessNonposQ`,
  `zMatrixWitnessNonposQ_eq`, `zMatrixWitnessSolOne`, `zMatrixWitnessSolTwo`,
  `zMatrixWitnessSolOne_ne_zMatrixWitnessSolTwo`, `mem_ehlcpSolSet_zMatrixWitnessSolOne`,
  `mem_ehlcpSolSet_zMatrixWitnessSolTwo`, `convex_ehlcpSolSet_zMatrixConeWitness`,
  `segment_mem_ehlcpSolSet_zMatrixConeWitness`,
  `exists_ne_mem_ehlcpSolSet_and_convex_zMatrixConeWitness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.20377v1`).

* Section 3, remarks following Definition 5 (line 247):
  `hasColumnSufficientW_pair_iff_isXColumnSufficient`,
  `hasColumnSufficientW_one_pair_iff_isColumnSufficient`.
* Section 3, Proposition 3.1 (lines 250--262) and Section 1 (line 139):
  `HasColumnSufficientW.isXColumnSufficient_pair`,
  `exists_hasColumnSufficientW_and_not_zero_pair_fin_two`.
* Section 3, Theorem 3.2 (lines 264--331):
  `HasColumnSufficientW.convex_ehlcpSolSet`, `segment_mem_ehlcpSolSet_example44Tuple`,
  `exists_ne_mem_ehlcpSolSet_and_convex_example44Tuple`.
* Section 3, Theorem 3.3 (lines 334--357):
  `HasColumnSufficientW.ehlcpSolSet_eq_singleton_of_isNonsingularMMatrix`,
  `HasColumnSufficientW.existsUnique_isEHLCPSolution_of_isNonsingularMMatrix`,
  `HasColumnSufficientW.ehlcpSolSet_eq_singleton_of_isZMatrix_inv_nonneg`,
  `HasColumnSufficientW.existsUnique_isEHLCPSolution_of_isZMatrix_inv_nonneg`,
  `ehlcpSolSet_zMatrixConeWitness_pos`, `existsUnique_isEHLCPSolution_zMatrixConeWitness_pos`.
* Section 4, Corollary 4.6 (lines 517--519):
  `HasConeColumnSufficientW.convex_ehlcpSolSet_of_isZMatrix`,
  `convex_ehlcpSolSet_zMatrixConeWitness`, `segment_mem_ehlcpSolSet_zMatrixConeWitness`,
  `exists_ne_mem_ehlcpSolSet_and_convex_zMatrixConeWitness`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_20377

open Complementarity

/-! ### Two-Matrix Specializations and Adjacent-Pair X-Column-Sufficiency -/

section PairAndAdjacent

/-- A pair `![C₀, C₁]` of square matrices satisfies `HasColumnSufficientW` if and only if `(C₀, C₁)`
is X-column-sufficient. -/
theorem hasColumnSufficientW_pair_iff_isXColumnSufficient {ι : Type*} [Fintype ι]
    {C₀ C₁ : Matrix ι ι ℝ} :
    HasColumnSufficientW ![C₀, C₁] ↔ IsXColumnSufficient C₀ C₁ := by
  rw [hasColumnSufficientW_iff, isXColumnSufficient_iff]
  constructor
  · intro hC x₀ x₁ heq hle
    have hpair : ∀ i j : Fin 1, i < j → 0 ≤ (![x₀, x₁] : Fin 2 → ι → ℝ) i.succ * ![x₀, x₁] j.succ :=
      fun i j hij ↦ absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl i)
    have hlin : (![C₀, C₁] : Fin 2 → Matrix ι ι ℝ) 0 *ᵥ (![x₀, x₁] : Fin 2 → ι → ℝ) 0 =
        ∑ i : Fin 1, (![C₀, C₁] : Fin 2 → Matrix ι ι ℝ) i.succ *ᵥ ![x₀, x₁] i.succ := by
      simpa [Fin.sum_univ_one] using sub_eq_zero.mp heq
    have h0 : ∀ i : Fin 1, (![x₀, x₁] : Fin 2 → ι → ℝ) 0 * ![x₀, x₁] i.succ ≤ 0 := by
      intro i
      rw [Subsingleton.elim i 0]
      exact hle
    simpa using hC ![x₀, x₁] hpair hlin h0 0
  · rintro hX x - hlin h0 i
    rw [Subsingleton.elim i 0]
    have heq : C₀ *ᵥ x 0 - C₁ *ᵥ x 1 = 0 :=
      sub_eq_zero.mpr (by simpa [Fin.sum_univ_one] using hlin)
    have hle : x 0 * x 1 ≤ 0 := by simpa using h0 0
    simpa using hX (x 0) (x 1) heq hle

/-- A pair `![1, C]` satisfies `HasColumnSufficientW` if and only if `C` is column-sufficient. -/
theorem hasColumnSufficientW_one_pair_iff_isColumnSufficient {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℝ} :
    HasColumnSufficientW ![1, C] ↔ C.IsColumnSufficient :=
  hasColumnSufficientW_pair_iff_isXColumnSufficient.trans isXColumnSufficient_one_left_iff

/-- Every adjacent matrix pair `(C i.castSucc, C i.succ)` in a tuple `C` with the column
sufficient-`W` property is X-column-sufficient. -/
theorem HasColumnSufficientW.isXColumnSufficient_pair {k : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (k + 1) → Matrix ι ι ℝ} (hC : HasColumnSufficientW C) (i : Fin k) :
    IsXColumnSufficient (C i.castSucc) (C i.succ) := by
  rcases k with _ | m
  · exact Fin.elim0 i
  rw [isXColumnSufficient_iff]
  intro x₀ x₁ heq hle
  have hC' := hasColumnSufficientW_iff.mp hC
  cases i using Fin.cases with
  | zero =>
      let v : Fin (m + 2) → ι → ℝ := Fin.cons x₀ (Fin.cons x₁ 0)
      have hpair : ∀ a b : Fin (m + 1), a < b → 0 ≤ v a.succ * v b.succ := by
        intro a b hab
        cases b using Fin.cases with
        | zero => exact absurd hab (Fin.not_lt_zero a)
        | succ b' => simp [v]
      have hlin : C 0 *ᵥ v 0 = ∑ a : Fin (m + 1), C a.succ *ᵥ v a.succ := by
        rw [Fin.sum_univ_succ]
        simpa [v] using sub_eq_zero.mp heq
      have h0 : ∀ a : Fin (m + 1), v 0 * v a.succ ≤ 0 := by
        intro a
        cases a using Fin.cases with
        | zero => simpa [v] using hle
        | succ a' => simp [v]
      simpa [v] using hC' v hpair hlin h0 0
  | succ j =>
      have hj_lt : j.castSucc < j.succ := Fin.castSucc_lt_succ
      have hj_ne : j.castSucc ≠ j.succ := hj_lt.ne
      let u : Fin (m + 1) → ι → ℝ :=
        fun a ↦ if a = j.castSucc then x₀ else if a = j.succ then -x₁ else 0
      let v : Fin (m + 2) → ι → ℝ := Fin.cons 0 u
      have hu_cast : u j.castSucc = x₀ := by simp [u]
      have hu_succ : u j.succ = -x₁ := by simp [u, hj_ne.symm]
      have hu_other : ∀ a : Fin (m + 1), a ≠ j.castSucc → a ≠ j.succ → u a = 0 :=
        fun a h1 h2 ↦ by simp [u, h1, h2]
      have hpair : ∀ a b : Fin (m + 1), a < b → 0 ≤ v a.succ * v b.succ := by
        intro a b hab
        simp only [v, Fin.cons_succ]
        by_cases ha1 : a = j.castSucc
        · subst ha1
          by_cases hb2 : b = j.succ
          · subst hb2
            rw [hu_cast, hu_succ]
            intro r
            have hr : x₀ r * x₁ r ≤ 0 := hle r
            simp only [Pi.zero_apply, Pi.mul_apply, Pi.neg_apply]
            linarith
          · rw [hu_other b hab.ne' hb2, mul_zero]
        · by_cases ha2 : a = j.succ
          · subst ha2
            have hb1 : b ≠ j.castSucc := (lt_trans hj_lt hab).ne'
            rw [hu_other b hb1 hab.ne', mul_zero]
          · rw [hu_other a ha1 ha2, zero_mul]
      have hlin : C 0 *ᵥ v 0 = ∑ a : Fin (m + 1), C a.succ *ᵥ v a.succ := by
        simp only [v, Fin.cons_zero, Fin.cons_succ, Matrix.mulVec_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j.succ⟩)]
        have hrest : ∑ a ∈ (Finset.univ.erase j.castSucc).erase j.succ, C a.succ *ᵥ u a = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have ha2 : a ≠ j.succ := (Finset.mem_erase.mp ha).1
          have ha1 : a ≠ j.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          simp [hu_other a ha1 ha2]
        rw [hrest, add_zero, hu_cast, hu_succ, Matrix.mulVec_neg, ← sub_eq_add_neg,
          ← Fin.castSucc_succ, heq]
      have h0 : ∀ a : Fin (m + 1), v 0 * v a.succ ≤ 0 := fun a ↦ by simp [v]
      have hadj : u j.castSucc * u j.succ = 0 := by
        simpa [v, Fin.castSucc_succ] using hC' v hpair hlin h0 j.succ
      rw [hu_cast, hu_succ] at hadj
      ext r
      have hr : x₀ r * (-x₁ r) = 0 := by simpa [Pi.mul_apply] using congr_fun hadj r
      simp only [Pi.mul_apply, Pi.zero_apply]
      linear_combination -hr

/-- On `Fin 2`, the pair `C = ![1, 0]` satisfies `HasColumnSufficientW C` and
`IsXColumnSufficient (C 0) (C 1)`, yet `C 0 *ᵥ x₀ - C 1 *ᵥ x₁ = 0` and `x₀ * x₁ ≤ 0` do not force
`(x₀, x₁) = (0, 0)` (refuted by `x₀ = 0` and `x₁ = ![1, 1]`). -/
theorem exists_hasColumnSufficientW_and_not_zero_pair_fin_two :
    ∃ C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      HasColumnSufficientW C ∧ IsXColumnSufficient (C 0) (C 1) ∧
      ¬ ∀ x₀ x₁ : Fin 2 → ℝ, C 0 *ᵥ x₀ - C 1 *ᵥ x₁ = 0 → x₀ * x₁ ≤ 0 → (x₀, x₁) = (0, 0) := by
  let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, 0]
  have h0_cs : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsColumnSufficient := by
    rw [Matrix.isColumnSufficient_iff]
    intro x _
    simp
  have hC : HasColumnSufficientW C :=
    hasColumnSufficientW_one_pair_iff_isColumnSufficient.mpr h0_cs
  refine ⟨C, hC, hC.isXColumnSufficient_pair 0, fun hall ↦ ?_⟩
  have hpair := hall 0 ![(1 : ℝ), 1] (by simp [C]) (by simp)
  have h1 : (![(1 : ℝ), 1] : Fin 2 → ℝ) 0 = 0 := congr_fun (Prod.mk.inj hpair).2 0
  norm_num at h1

end PairAndAdjacent

/-! ### Convexity of the EHLCP Solution Set -/

section Convexity

private lemma ehlcp_apply_succ_le_d {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ}
    {x : Fin (m + 2) → ι → ℝ} (hx : IsEHLCPSolution C d q x) (j : Fin m) (r : ι) :
    x j.castSucc.succ r ≤ d j r := by
  have hstep := (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp ((isEHLCPSolution_iff.mp hx).2.2 j)).1 r
  simp only [Pi.zero_apply, Pi.sub_apply] at hstep
  linarith

private lemma ehlcp_apply_succ_eq_zero_of_lt {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ}
    {y : Fin (m + 2) → ι → ℝ} (hd : ∀ j r, 0 < d j r) (hy : IsEHLCPSolution C d q y)
    {i₀ : Fin m} {r : ι} (hlt : y i₀.castSucc.succ r < d i₀ r) :
    ∀ j : Fin (m + 1), i₀.castSucc < j → y j.succ r = 0 := by
  have hystep := (isEHLCPSolution_iff.mp hy).2.2
  intro j
  induction j using Fin.induction with
  | zero =>
      intro hlt0
      exact absurd hlt0 (Fin.not_lt_zero _)
  | succ j' ih =>
      intro hij
      have hmul : (d j' r - y j'.castSucc.succ r) * y j'.succ.succ r = 0 :=
        congr_fun (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hystep j')).2.2 r
      have hle : i₀ ≤ j' := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hij)
      rcases eq_or_lt_of_le hle with rfl | hlt_j'
      · exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlt.ne')
      · have hy0 : y j'.castSucc.succ r = 0 := ih (Fin.castSucc_lt_castSucc_iff.mpr hlt_j')
        rw [hy0, sub_zero] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (hd j' r).ne'

private lemma ehlcp_sub_succ_mul_nonneg_of_lt {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ}
    {u v : Fin (m + 2) → ι → ℝ} (hd : ∀ j r, 0 < d j r)
    (hu : IsEHLCPSolution C d q u) (hv : IsEHLCPSolution C d q v)
    {i j : Fin (m + 1)} (hij : i < j) {r : ι} (hlt : v i.succ r < u i.succ r) :
    0 ≤ (u i.succ r - v i.succ r) * (u j.succ r - v j.succ r) := by
  have hi_lt : i.1 < m := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)
  let i₀ : Fin m := ⟨i.1, hi_lt⟩
  have hi₀ : i₀.castSucc = i := Fin.ext rfl
  have hv_lt_d : v i₀.castSucc.succ r < d i₀ r := by
    have hud : u i₀.castSucc.succ r ≤ d i₀ r := ehlcp_apply_succ_le_d hu i₀ r
    rw [hi₀] at hud ⊢
    exact lt_of_lt_of_le hlt hud
  have hvj0 : v j.succ r = 0 :=
    ehlcp_apply_succ_eq_zero_of_lt hd hv hv_lt_d j (hi₀ ▸ hij)
  have huj_nn : 0 ≤ u j.succ r :=
    (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp ((hu.inf_eq_zero_forall hd).2 j)).2.1 r
  rw [hvj0, sub_zero]
  exact mul_nonneg (sub_nonneg.mpr hlt.le) huj_nn

private lemma ehlcp_sub_succ_mul_sub_succ_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ}
    {x y : Fin (m + 2) → ι → ℝ} (hd : ∀ j r, 0 < d j r)
    (hx : IsEHLCPSolution C d q x) (hy : IsEHLCPSolution C d q y)
    {i j : Fin (m + 1)} (hij : i < j) :
    0 ≤ (x i.succ - y i.succ) * (x j.succ - y j.succ) := by
  intro r
  simp only [Pi.zero_apply, Pi.mul_apply, Pi.sub_apply]
  rcases lt_trichotomy (x i.succ r) (y i.succ r) with hxy | heq | hyx
  · have hsymm := ehlcp_sub_succ_mul_nonneg_of_lt hd hy hx hij hxy
    linarith [show (y i.succ r - x i.succ r) * (y j.succ r - x j.succ r) =
      (x i.succ r - y i.succ r) * (x j.succ r - y j.succ r) by ring]
  · simp [heq]
  · exact ehlcp_sub_succ_mul_nonneg_of_lt hd hx hy hij hyx

private lemma ehlcp_cross_mul_eq_zero {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} (hC : HasColumnSufficientW C)
    {d : Fin m → ι → ℝ} {q : ι → ℝ} (hd : ∀ j r, 0 < d j r)
    {x y : Fin (m + 2) → ι → ℝ} (hx : IsEHLCPSolution C d q x) (hy : IsEHLCPSolution C d q y) :
    (x 0 * y 1 = 0 ∧ y 0 * x 1 = 0) ∧
      ∀ j : Fin m,
        (d j - y j.castSucc.succ) * x j.succ.succ = 0 ∧
        (d j - x j.castSucc.succ) * y j.succ.succ = 0 := by
  obtain ⟨hx_lin, hx_all⟩ := hx.inf_eq_zero_forall hd
  obtain ⟨hy_lin, hy_all⟩ := hy.inf_eq_zero_forall hd
  have hx0_nn : 0 ≤ x 0 := (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hx_all 0)).1
  have hy0_nn : 0 ≤ y 0 := (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hy_all 0)).1
  have hx_succ_nn : ∀ i : Fin (m + 1), 0 ≤ x i.succ :=
    fun i ↦ (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hx_all i)).2.1
  have hy_succ_nn : ∀ i : Fin (m + 1), 0 ≤ y i.succ :=
    fun i ↦ (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hy_all i)).2.1
  have hx0_mul : ∀ i : Fin (m + 1), x 0 * x i.succ = 0 :=
    fun i ↦ (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hx_all i)).2.2
  have hy0_mul : ∀ i : Fin (m + 1), y 0 * y i.succ = 0 :=
    fun i ↦ (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hy_all i)).2.2
  have hlin_sub : C 0 *ᵥ (x 0 - y 0) = ∑ i : Fin (m + 1), C i.succ *ᵥ (x i.succ - y i.succ) := by
    rw [Matrix.mulVec_sub, hx_lin, hy_lin, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Matrix.mulVec_sub (C i.succ) (x i.succ) (y i.succ)).symm
  have h0_sub : ∀ i : Fin (m + 1), (x 0 - y 0) * (x i.succ - y i.succ) ≤ 0 := by
    intro i r
    have hxr : x 0 r * x i.succ r = 0 := congr_fun (hx0_mul i) r
    have hyr : y 0 r * y i.succ r = 0 := congr_fun (hy0_mul i) r
    have h1 : 0 ≤ x 0 r * y i.succ r := mul_nonneg (hx0_nn r) (hy_succ_nn i r)
    have h2 : 0 ≤ y 0 r * x i.succ r := mul_nonneg (hy0_nn r) (hx_succ_nn i r)
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply]
    linarith [show (x 0 r - y 0 r) * (x i.succ r - y i.succ r) =
      x 0 r * x i.succ r + y 0 r * y i.succ r - x 0 r * y i.succ r - y 0 r * x i.succ r by ring]
  have hadj := (hasColumnSufficientW_iff.mp hC) (x - y)
    (fun i j hij ↦ ehlcp_sub_succ_mul_sub_succ_nonneg hd hx hy hij) hlin_sub h0_sub
  refine ⟨⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩
  · ext r
    have h01 : (x 0 r - y 0 r) * (x 1 r - y 1 r) = 0 := by
      simpa [Pi.mul_apply, Pi.sub_apply] using congr_fun (hadj 0) r
    have hxx : x 0 r * x 1 r = 0 := congr_fun (hx0_mul 0) r
    have hyy : y 0 r * y 1 r = 0 := congr_fun (hy0_mul 0) r
    have h1 : 0 ≤ x 0 r * y 1 r := mul_nonneg (hx0_nn r) (hy_succ_nn 0 r)
    have h2 : 0 ≤ y 0 r * x 1 r := mul_nonneg (hy0_nn r) (hx_succ_nn 0 r)
    simp only [Pi.mul_apply, Pi.zero_apply]
    linarith [show (x 0 r - y 0 r) * (x 1 r - y 1 r) =
      x 0 r * x 1 r + y 0 r * y 1 r - x 0 r * y 1 r - y 0 r * x 1 r by ring]
  · ext r
    have h01 : (x 0 r - y 0 r) * (x 1 r - y 1 r) = 0 := by
      simpa [Pi.mul_apply, Pi.sub_apply] using congr_fun (hadj 0) r
    have hxx : x 0 r * x 1 r = 0 := congr_fun (hx0_mul 0) r
    have hyy : y 0 r * y 1 r = 0 := congr_fun (hy0_mul 0) r
    have h1 : 0 ≤ x 0 r * y 1 r := mul_nonneg (hx0_nn r) (hy_succ_nn 0 r)
    have h2 : 0 ≤ y 0 r * x 1 r := mul_nonneg (hy0_nn r) (hx_succ_nn 0 r)
    simp only [Pi.mul_apply, Pi.zero_apply]
    linarith [show (x 0 r - y 0 r) * (x 1 r - y 1 r) =
      x 0 r * x 1 r + y 0 r * y 1 r - x 0 r * y 1 r - y 0 r * x 1 r by ring]
  · ext r
    have hj_adj : (x j.castSucc.succ r - y j.castSucc.succ r) *
        (x j.succ.succ r - y j.succ.succ r) = 0 := by
      simpa [Fin.castSucc_succ, Pi.mul_apply, Pi.sub_apply] using congr_fun (hadj j.succ) r
    have hxj := inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp ((isEHLCPSolution_iff.mp hx).2.2 j)
    have hyj := inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp ((isEHLCPSolution_iff.mp hy).2.2 j)
    have hdx : (d j r - x j.castSucc.succ r) * x j.succ.succ r = 0 := congr_fun hxj.2.2 r
    have hdy : (d j r - y j.castSucc.succ r) * y j.succ.succ r = 0 := congr_fun hyj.2.2 r
    have h1 : 0 ≤ (d j r - y j.castSucc.succ r) * x j.succ.succ r :=
      mul_nonneg (hyj.1 r) (hxj.2.1 r)
    have h2 : 0 ≤ (d j r - x j.castSucc.succ r) * y j.succ.succ r :=
      mul_nonneg (hxj.1 r) (hyj.2.1 r)
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply]
    linarith [show (x j.castSucc.succ r - y j.castSucc.succ r) *
        (x j.succ.succ r - y j.succ.succ r) =
      (d j r - y j.castSucc.succ r) * x j.succ.succ r +
        (d j r - x j.castSucc.succ r) * y j.succ.succ r -
        (d j r - x j.castSucc.succ r) * x j.succ.succ r -
        (d j r - y j.castSucc.succ r) * y j.succ.succ r by ring]
  · ext r
    have hj_adj : (x j.castSucc.succ r - y j.castSucc.succ r) *
        (x j.succ.succ r - y j.succ.succ r) = 0 := by
      simpa [Fin.castSucc_succ, Pi.mul_apply, Pi.sub_apply] using congr_fun (hadj j.succ) r
    have hxj := inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp ((isEHLCPSolution_iff.mp hx).2.2 j)
    have hyj := inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp ((isEHLCPSolution_iff.mp hy).2.2 j)
    have hdx : (d j r - x j.castSucc.succ r) * x j.succ.succ r = 0 := congr_fun hxj.2.2 r
    have hdy : (d j r - y j.castSucc.succ r) * y j.succ.succ r = 0 := congr_fun hyj.2.2 r
    have h1 : 0 ≤ (d j r - y j.castSucc.succ r) * x j.succ.succ r :=
      mul_nonneg (hyj.1 r) (hxj.2.1 r)
    have h2 : 0 ≤ (d j r - x j.castSucc.succ r) * y j.succ.succ r :=
      mul_nonneg (hxj.1 r) (hyj.2.1 r)
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply]
    linarith [show (x j.castSucc.succ r - y j.castSucc.succ r) *
        (x j.succ.succ r - y j.succ.succ r) =
      (d j r - y j.castSucc.succ r) * x j.succ.succ r +
        (d j r - x j.castSucc.succ r) * y j.succ.succ r -
        (d j r - x j.castSucc.succ r) * x j.succ.succ r -
        (d j r - y j.castSucc.succ r) * y j.succ.succ r by ring]

/-- **Convexity of the EHLCP solution set**: if a `(m + 2)`-tuple `C` of real square matrices has
the column sufficient-`W` property, then `ehlcpSolSet C d q` is convex over `ℝ` for every `q` and
every tuple `d` of strictly positive upper-bound vectors. -/
theorem HasColumnSufficientW.convex_ehlcpSolSet {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} (hC : HasColumnSufficientW C) (q : ι → ℝ)
    {d : Fin m → ι → ℝ} (hd : ∀ j r, 0 < d j r) :
    Convex ℝ (ehlcpSolSet C d q) := by
  intro x hx y hy a b ha hb hab
  rw [mem_ehlcpSolSet] at hx hy ⊢
  obtain ⟨⟨hxy01, hyx01⟩, hcross_d⟩ := ehlcp_cross_mul_eq_zero hC hd hx hy
  obtain ⟨hx_lin, hx01, hx_step⟩ := isEHLCPSolution_iff.mp hx
  obtain ⟨hy_lin, hy01, hy_step⟩ := isEHLCPSolution_iff.mp hy
  rw [isEHLCPSolution_iff]
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · change C 0 *ᵥ (a • x 0 + b • y 0) =
      q + ∑ i : Fin (m + 1), C i.succ *ᵥ (a • x i.succ + b • y i.succ)
    have hsum_smul :
        (∑ i : Fin (m + 1), C i.succ *ᵥ (a • x i.succ + b • y i.succ)) =
          a • (∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ) +
            b • (∑ i : Fin (m + 1), C i.succ *ᵥ y i.succ) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx_lin, hy_lin, hsum_smul,
      smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  · rw [inf_eq_zero_iff_nonneg_and_mul_eq_zero] at hx01 hy01 ⊢
    refine ⟨fun r ↦ add_nonneg (mul_nonneg ha (hx01.1 r)) (mul_nonneg hb (hy01.1 r)),
      fun r ↦ add_nonneg (mul_nonneg ha (hx01.2.1 r)) (mul_nonneg hb (hy01.2.1 r)), ?_⟩
    ext r
    have hxx : x 0 r * x 1 r = 0 := congr_fun hx01.2.2 r
    have hyy : y 0 r * y 1 r = 0 := congr_fun hy01.2.2 r
    have hxy : x 0 r * y 1 r = 0 := congr_fun hxy01 r
    have hyx : y 0 r * x 1 r = 0 := congr_fun hyx01 r
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination a ^ 2 * hxx + a * b * hxy + b * a * hyx + b ^ 2 * hyy
  · have hxj := inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hx_step j)
    have hyj := inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hy_step j)
    obtain ⟨hdy_x, hdx_y⟩ := hcross_d j
    rw [inf_eq_zero_iff_nonneg_and_mul_eq_zero]
    have hd_split : ∀ r, d j r - (a * x j.castSucc.succ r + b * y j.castSucc.succ r) =
        a * (d j r - x j.castSucc.succ r) + b * (d j r - y j.castSucc.succ r) := by
      intro r
      linear_combination d j r * hab.symm
    refine ⟨fun r ↦ ?_, fun r ↦ ?_, ?_⟩
    · simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hd_split r]
      exact add_nonneg (mul_nonneg ha (hxj.1 r)) (mul_nonneg hb (hyj.1 r))
    · exact add_nonneg (mul_nonneg ha (hxj.2.1 r)) (mul_nonneg hb (hyj.2.1 r))
    · ext r
      have hxx : (d j r - x j.castSucc.succ r) * x j.succ.succ r = 0 := congr_fun hxj.2.2 r
      have hyy : (d j r - y j.castSucc.succ r) * y j.succ.succ r = 0 := congr_fun hyj.2.2 r
      have hxy : (d j r - x j.castSucc.succ r) * y j.succ.succ r = 0 := congr_fun hdx_y r
      have hyx : (d j r - y j.castSucc.succ r) * x j.succ.succ r = 0 := congr_fun hdy_x r
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply,
        smul_eq_mul]
      rw [hd_split r]
      linear_combination a ^ 2 * hxx + a * b * hxy + b * a * hyx + b ^ 2 * hyy

end Convexity

/-! ### Unique Solvability for Nonsingular M-Matrices and Positive Data -/

section Uniqueness

/-- **Singleton EHLCP solution set for nonsingular M-matrices**: if `HasColumnSufficientW C` holds,
`C 0` is a nonsingular M-matrix, `q > 0`, and `d > 0`, then `ehlcpSolSet C d q` equals the
singleton `{Fin.cons ((C 0)⁻¹ *ᵥ q) 0}`. -/
theorem HasColumnSufficientW.ehlcpSolSet_eq_singleton_of_isNonsingularMMatrix
    {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Fin (m + 2) → Matrix ι ι ℝ}
    (hC : HasColumnSufficientW C) (hM : (C 0).IsNonsingularMMatrix)
    {q : ι → ℝ} (hq : ∀ r, 0 < q r) {d : Fin m → ι → ℝ} (hd : ∀ j r, 0 < d j r) :
    ehlcpSolSet C d q = {Fin.cons ((C 0)⁻¹ *ᵥ q) 0} := by
  let xStar : Fin (m + 2) → ι → ℝ := Fin.cons ((C 0)⁻¹ *ᵥ q) 0
  have hdet : IsUnit (C 0).det := ((C 0).isUnit_iff_isUnit_det).mp hM.isUnit
  have hx0_pos : ∀ r, 0 < ((C 0)⁻¹ *ᵥ q) r := hM.inv_mulVec_pos hq
  have hC0_inv_q : C 0 *ᵥ ((C 0)⁻¹ *ᵥ q) = q := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (C 0) hdet, Matrix.one_mulVec]
  ext y
  rw [mem_ehlcpSolSet, Set.mem_singleton_iff]
  constructor
  · intro hy
    obtain ⟨hy_lin, hy_all⟩ := hy.inf_eq_zero_forall hd
    have hy_succ_nn : ∀ i : Fin (m + 1), 0 ≤ y i.succ :=
      fun i ↦ (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hy_all i)).2.1
    have hy0_mul : ∀ i : Fin (m + 1), y 0 * y i.succ = 0 :=
      fun i ↦ (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hy_all i)).2.2
    let z : Fin (m + 2) → ι → ℝ := y - xStar
    have hz_succ : ∀ i : Fin (m + 1), z i.succ = y i.succ := fun i ↦ by simp [z, xStar]
    have hz_pair : ∀ i j : Fin (m + 1), i < j → 0 ≤ z i.succ * z j.succ :=
      fun i j _ r ↦ by
        rw [hz_succ, hz_succ]
        exact mul_nonneg (hy_succ_nn i r) (hy_succ_nn j r)
    have hz_lin : C 0 *ᵥ z 0 = ∑ i : Fin (m + 1), C i.succ *ᵥ z i.succ := by
      have hz0_eq : z 0 = y 0 - (C 0)⁻¹ *ᵥ q := by simp [z, xStar]
      rw [hz0_eq, Matrix.mulVec_sub, hC0_inv_q, hy_lin, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hz_succ]
    have hz0 : ∀ i : Fin (m + 1), z 0 * z i.succ ≤ 0 := by
      intro i r
      rw [hz_succ]
      have hyr : y 0 r * y i.succ r = 0 := congr_fun (hy0_mul i) r
      have hpos : 0 ≤ ((C 0)⁻¹ *ᵥ q) r * y i.succ r :=
        mul_nonneg (hx0_pos r).le (hy_succ_nn i r)
      simp only [z, xStar, Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, Fin.cons_zero]
      linarith [show (y 0 r - ((C 0)⁻¹ *ᵥ q) r) * y i.succ r =
        y 0 r * y i.succ r - ((C 0)⁻¹ *ᵥ q) r * y i.succ r by ring]
    have hadj0 := (hasColumnSufficientW_iff.mp hC) z hz_pair hz_lin hz0 0
    have hy1_zero : y (0 : Fin (m + 1)).succ = 0 := by
      ext r
      have hr0 : (y 0 r - ((C 0)⁻¹ *ᵥ q) r) * y (0 : Fin (m + 1)).succ r = 0 := by
        simpa [z, xStar, Pi.mul_apply, Pi.sub_apply] using congr_fun hadj0 r
      have hyr : y 0 r * y (0 : Fin (m + 1)).succ r = 0 := congr_fun (hy0_mul 0) r
      have hprod : ((C 0)⁻¹ *ᵥ q) r * y (0 : Fin (m + 1)).succ r = 0 := by
        linarith [show (y 0 r - ((C 0)⁻¹ *ᵥ q) r) * y (0 : Fin (m + 1)).succ r =
          y 0 r * y (0 : Fin (m + 1)).succ r -
            ((C 0)⁻¹ *ᵥ q) r * y (0 : Fin (m + 1)).succ r by ring]
      exact (mul_eq_zero.mp hprod).resolve_left (hx0_pos r).ne'
    have hy_succ_zero : ∀ i : Fin (m + 1), y i.succ = 0 := by
      intro i
      induction i using Fin.induction with
      | zero => exact hy1_zero
      | succ j ih =>
          have hstep :=
            (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp ((isEHLCPSolution_iff.mp hy).2.2 j)).2.2
          ext r
          have hr : (d j r - y j.castSucc.succ r) * y j.succ.succ r = 0 := congr_fun hstep r
          have ihr : y j.castSucc.succ r = 0 := congr_fun ih r
          rw [ihr, sub_zero] at hr
          exact (mul_eq_zero.mp hr).resolve_left (hd j r).ne'
    have hy0_eq : y 0 = (C 0)⁻¹ *ᵥ q := by
      have hC0y : C 0 *ᵥ y 0 = q := by
        rw [hy_lin, Finset.sum_eq_zero (fun i _ ↦ by simp [hy_succ_zero i]), add_zero]
      calc y 0
          = ((C 0)⁻¹ * C 0) *ᵥ y 0 := by rw [Matrix.nonsing_inv_mul (C 0) hdet, Matrix.one_mulVec]
        _ = (C 0)⁻¹ *ᵥ (C 0 *ᵥ y 0) := by rw [Matrix.mulVec_mulVec]
        _ = (C 0)⁻¹ *ᵥ q := by rw [hC0y]
    ext l r
    cases l using Fin.cases with
    | zero => simpa [xStar] using congr_fun hy0_eq r
    | succ i => simpa [xStar] using congr_fun (hy_succ_zero i) r
  · rintro rfl
    rw [isEHLCPSolution_iff]
    refine ⟨?_, ?_, fun j ↦ ?_⟩
    · simp [hC0_inv_q]
    · rw [inf_eq_zero_iff_nonneg_and_mul_eq_zero]
      exact ⟨fun r ↦ (hx0_pos r).le, le_rfl, by simp⟩
    · rw [inf_eq_zero_iff_nonneg_and_mul_eq_zero]
      exact ⟨fun r ↦ by simp [(hd j r).le], le_rfl, by simp⟩

/-- **Unique solvability of EHLCP for nonsingular M-matrices**: if `HasColumnSufficientW C` holds,
`C 0` is a nonsingular M-matrix, `q > 0`, and `d > 0`, then `EHLCP(C, d, q)` admits a unique
solution. -/
theorem HasColumnSufficientW.existsUnique_isEHLCPSolution_of_isNonsingularMMatrix
    {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Fin (m + 2) → Matrix ι ι ℝ}
    (hC : HasColumnSufficientW C) (hM : (C 0).IsNonsingularMMatrix)
    {q : ι → ℝ} (hq : ∀ r, 0 < q r) {d : Fin m → ι → ℝ} (hd : ∀ j r, 0 < d j r) :
    ∃! x : Fin (m + 2) → ι → ℝ, IsEHLCPSolution C d q x := by
  have hset := hC.ehlcpSolSet_eq_singleton_of_isNonsingularMMatrix hM hq hd
  refine ⟨Fin.cons ((C 0)⁻¹ *ᵥ q) 0, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [← mem_ehlcpSolSet, hset]
    exact Set.mem_singleton _
  · dsimp only at hy
    rw [← mem_ehlcpSolSet, hset] at hy
    exact Set.eq_of_mem_singleton hy

/-- Inverse-nonnegativity Z-matrix form of
`HasColumnSufficientW.ehlcpSolSet_eq_singleton_of_isNonsingularMMatrix`. -/
theorem HasColumnSufficientW.ehlcpSolSet_eq_singleton_of_isZMatrix_inv_nonneg
    {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Fin (m + 2) → Matrix ι ι ℝ}
    (hC : HasColumnSufficientW C) (hZ : (C 0).IsZMatrix) (hU : IsUnit (C 0))
    (hinv : (C 0)⁻¹.IsEntrywiseNonneg) {q : ι → ℝ} (hq : ∀ r, 0 < q r)
    {d : Fin m → ι → ℝ} (hd : ∀ j r, 0 < d j r) :
    ehlcpSolSet C d q = {Fin.cons ((C 0)⁻¹ *ᵥ q) 0} :=
  hC.ehlcpSolSet_eq_singleton_of_isNonsingularMMatrix
    (Matrix.isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg.mpr ⟨hZ, hU, hinv⟩) hq hd

/-- Inverse-nonnegativity Z-matrix form of
`HasColumnSufficientW.existsUnique_isEHLCPSolution_of_isNonsingularMMatrix`: if
`HasColumnSufficientW C` holds, `C 0` is an invertible Z-matrix with entrywise nonnegative inverse
`(C 0)⁻¹`, `q > 0`, and `d > 0`, then `EHLCP(C, d, q)` admits a unique solution. -/
theorem HasColumnSufficientW.existsUnique_isEHLCPSolution_of_isZMatrix_inv_nonneg
    {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Fin (m + 2) → Matrix ι ι ℝ}
    (hC : HasColumnSufficientW C) (hZ : (C 0).IsZMatrix) (hU : IsUnit (C 0))
    (hinv : (C 0)⁻¹.IsEntrywiseNonneg) {q : ι → ℝ} (hq : ∀ r, 0 < q r)
    {d : Fin m → ι → ℝ} (hd : ∀ j r, 0 < d j r) :
    ∃! x : Fin (m + 2) → ι → ℝ, IsEHLCPSolution C d q x :=
  hC.existsUnique_isEHLCPSolution_of_isNonsingularMMatrix
    (Matrix.isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg.mpr ⟨hZ, hU, hinv⟩) hq hd

end Uniqueness

/-! ### Convexity from Cone Column Sufficiency for Z-Matrices -/

section ConeZMatrixConvexity

/-- **Convexity of EHLCP under cone column sufficiency and Z-matrix normalization**: if `C 0` is
invertible, `(C 0)⁻¹ * C i.succ` is a Z-matrix for every `i : Fin (m + 1)`, and `C` satisfies
`HasConeColumnSufficientW`, then `ehlcpSolSet C d q` is convex over `ℝ` for every `q` and every
tuple `d > 0`. -/
theorem HasConeColumnSufficientW.convex_ehlcpSolSet_of_isZMatrix
    {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Fin (m + 2) → Matrix ι ι ℝ}
    (hC0 : IsUnit (C 0)) (hZ : ∀ i : Fin (m + 1), ((C 0)⁻¹ * C i.succ).IsZMatrix)
    (hcone : HasConeColumnSufficientW C) (q : ι → ℝ)
    {d : Fin m → ι → ℝ} (hd : ∀ j r, 0 < d j r) :
    Convex ℝ (ehlcpSolSet C d q) :=
  ((hasColumnSufficientW_iff_hasConeColumnSufficientW_of_isZMatrix hC0 hZ).mpr
    hcone).convex_ehlcpSolSet q hd

end ConeZMatrixConvexity

/-! ### Concrete Non-Degenerate Intended-Domain Joint Witnesses -/

section ConcreteWitnesses

private lemma isEHLCPSolution_fin_three_of_coords {C : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ}
    {d : Fin 1 → Fin 2 → ℝ} {q : Fin 2 → ℝ} {x : Fin 3 → Fin 2 → ℝ}
    (hlin : C 0 *ᵥ x 0 = q + (C 1 *ᵥ x 1 + C 2 *ᵥ x 2))
    (hx0 : ∀ r, 0 ≤ x 0 r) (hx1 : ∀ r, 0 ≤ x 1 r) (hmul01 : ∀ r, x 0 r * x 1 r = 0)
    (hd1 : ∀ r, 0 ≤ d 0 r - x 1 r) (hx2 : ∀ r, 0 ≤ x 2 r)
    (hmul12 : ∀ r, (d 0 r - x 1 r) * x 2 r = 0) :
    IsEHLCPSolution C d q x := by
  rw [isEHLCPSolution_iff]
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · simpa [Fin.sum_univ_two] using hlin
  · rw [inf_eq_zero_iff_nonneg_and_mul_eq_zero]
    exact ⟨hx0, hx1, funext hmul01⟩
  · rw [Subsingleton.elim j 0, inf_eq_zero_iff_nonneg_and_mul_eq_zero]
    exact ⟨hd1, hx2, funext hmul12⟩

/-- First EHLCP solution `![![1 / 2, 0], ![0, 0], ![0, 0]]` on `example44Tuple` with
`d = fun _ ↦ ![1, 1]` and `q = ![1 / 2, 0]`. -/
noncomputable def example44SolOne : Fin 3 → Fin 2 → ℝ :=
  ![![1 / 2, 0], ![0, 0], ![0, 0]]

/-- Definitional expansion of `example44SolOne`. -/
theorem example44SolOne_def :
    example44SolOne = ![![(1 / 2 : ℝ), 0], ![0, 0], ![0, 0]] :=
  rfl

/-- Second EHLCP solution `![![1, 0], ![0, 1 / 2], ![0, 0]]` on `example44Tuple` with
`d = fun _ ↦ ![1, 1]` and `q = ![1 / 2, 0]`. -/
noncomputable def example44SolTwo : Fin 3 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1 / 2], ![0, 0]]

/-- Definitional expansion of `example44SolTwo`. -/
theorem example44SolTwo_def :
    example44SolTwo = ![![(1 : ℝ), 0], ![0, 1 / 2], ![0, 0]] :=
  rfl

/-- The two solutions `example44SolOne` and `example44SolTwo` are distinct. -/
theorem example44SolOne_ne_example44SolTwo : example44SolOne ≠ example44SolTwo := by
  intro h
  have h00 : example44SolOne 0 0 = example44SolTwo 0 0 := congr_fun (congr_fun h 0) 0
  norm_num [example44SolOne_def, example44SolTwo_def] at h00

/-- `example44SolOne` belongs to `ehlcpSolSet example44Tuple (fun _ ↦ ![1, 1]) ![1 / 2, 0]`. -/
theorem mem_ehlcpSolSet_example44SolOne :
    example44SolOne ∈ ehlcpSolSet example44Tuple (fun _ ↦ ![1, 1]) ![1 / 2, 0] := by
  rw [mem_ehlcpSolSet]
  refine isEHLCPSolution_fin_three_of_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext r
    fin_cases r <;>
      norm_num [example44Tuple_def, example44Rot_def, example44SolOne_def, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
  · intro r; fin_cases r <;> norm_num [example44SolOne_def]
  · intro r; fin_cases r <;> norm_num [example44SolOne_def]
  · intro r; fin_cases r <;> norm_num [example44SolOne_def]
  · intro r; fin_cases r <;> norm_num [example44SolOne_def]
  · intro r; fin_cases r <;> norm_num [example44SolOne_def]
  · intro r; fin_cases r <;> norm_num [example44SolOne_def]

/-- `example44SolTwo` belongs to `ehlcpSolSet example44Tuple (fun _ ↦ ![1, 1]) ![1 / 2, 0]`. -/
theorem mem_ehlcpSolSet_example44SolTwo :
    example44SolTwo ∈ ehlcpSolSet example44Tuple (fun _ ↦ ![1, 1]) ![1 / 2, 0] := by
  rw [mem_ehlcpSolSet]
  refine isEHLCPSolution_fin_three_of_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext r
    fin_cases r <;>
      norm_num [example44Tuple_def, example44Rot_def, example44SolTwo_def, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  · intro r; fin_cases r <;> norm_num [example44SolTwo_def]
  · intro r; fin_cases r <;> norm_num [example44SolTwo_def]
  · intro r; fin_cases r <;> norm_num [example44SolTwo_def]
  · intro r; fin_cases r <;> norm_num [example44SolTwo_def]
  · intro r; fin_cases r <;> norm_num [example44SolTwo_def]
  · intro r; fin_cases r <;> norm_num [example44SolTwo_def]

/-- The EHLCP solution set `ehlcpSolSet example44Tuple (fun _ ↦ ![1, 1]) ![1 / 2, 0]` is convex. -/
theorem convex_ehlcpSolSet_example44Tuple :
    Convex ℝ (ehlcpSolSet example44Tuple (fun _ ↦ ![1, 1]) ![1 / 2, 0]) :=
  hasColumnSufficientW_example44Tuple.convex_ehlcpSolSet ![1 / 2, 0] fun _ r ↦ by
    fin_cases r <;> norm_num

/-- Every point `(1 - t) • example44SolOne + t • example44SolTwo` along the unit segment
`t ∈ [0, 1]` solves `EHLCP(example44Tuple, fun _ ↦ ![1, 1], ![1 / 2, 0])`. -/
theorem segment_mem_ehlcpSolSet_example44Tuple {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • example44SolOne + t • example44SolTwo ∈
      ehlcpSolSet example44Tuple (fun _ ↦ ![1, 1]) ![1 / 2, 0] :=
  convex_ehlcpSolSet_example44Tuple mem_ehlcpSolSet_example44SolOne mem_ehlcpSolSet_example44SolTwo
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Non-singleton convex solution-set witness on `example44Tuple` (`m = 1`): there exist two
distinct solutions inside the convex set
`ehlcpSolSet example44Tuple (fun _ ↦ ![1, 1]) ![1 / 2, 0]`. -/
theorem exists_ne_mem_ehlcpSolSet_and_convex_example44Tuple :
    ∃ x₁ x₂ : Fin 3 → Fin 2 → ℝ,
      x₁ ≠ x₂ ∧
      x₁ ∈ ehlcpSolSet example44Tuple (fun _ ↦ ![1, 1]) ![1 / 2, 0] ∧
      x₂ ∈ ehlcpSolSet example44Tuple (fun _ ↦ ![1, 1]) ![1 / 2, 0] ∧
      Convex ℝ (ehlcpSolSet example44Tuple (fun _ ↦ ![1, 1]) ![1 / 2, 0]) :=
  ⟨example44SolOne, example44SolTwo, example44SolOne_ne_example44SolTwo,
    mem_ehlcpSolSet_example44SolOne, mem_ehlcpSolSet_example44SolTwo,
    convex_ehlcpSolSet_example44Tuple⟩

/-- The non-diagonal leading matrix `zMatrixConeWitness 0 = [[2, -1], [-1, 2]]` is a nonsingular
M-matrix. -/
theorem isNonsingularMMatrix_zMatrixConeWitness_zero :
    (zMatrixConeWitness 0).IsNonsingularMMatrix := by
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨?_, Matrix.isPMatrix_of_forall_exists_mul_mulVec_pos fun x hx ↦ ?_⟩
  · rw [Matrix.isZMatrix_iff]
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp_all [zMatrixConeWitness_def, zMatrixWitnessC0_def]
  · by_contra hno
    push Not at hno
    have h0 : x 0 * (2 * x 0 - x 1) ≤ 0 := by
      simpa [zMatrixConeWitness_def, zMatrixWitnessC0_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, sub_eq_add_neg] using hno 0
    have h1 : x 1 * (-x 0 + 2 * x 1) ≤ 0 := by
      simpa [zMatrixConeWitness_def, zMatrixWitnessC0_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hno 1
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
    refine hx (funext fun r ↦ ?_)
    fin_cases r <;> simp [hx0, hx1]

/-- At positive data `q = ![1, 1]` and `d = fun _ ↦ ![1, 1]`, the solution set of
`EHLCP(zMatrixConeWitness, d, q)` is the singleton `{Fin.cons ![1, 1] 0}`. -/
theorem ehlcpSolSet_zMatrixConeWitness_pos :
    ehlcpSolSet zMatrixConeWitness (fun _ ↦ ![1, 1]) ![1, 1] = {Fin.cons ![1, 1] 0} := by
  have hset :=
    hasColumnSufficientW_zMatrixConeWitness.ehlcpSolSet_eq_singleton_of_isNonsingularMMatrix
      isNonsingularMMatrix_zMatrixConeWitness_zero
      (q := ![(1 : ℝ), 1]) (fun r ↦ by fin_cases r <;> norm_num)
      (d := fun _ : Fin 1 ↦ ![(1 : ℝ), 1]) (fun _ r ↦ by fin_cases r <;> norm_num)
  have hdet : IsUnit (zMatrixConeWitness 0).det :=
    ((zMatrixConeWitness 0).isUnit_iff_isUnit_det).mp isUnit_zMatrixConeWitness_zero
  have hmul : zMatrixConeWitness 0 *ᵥ ![(1 : ℝ), 1] = ![(1 : ℝ), 1] := by
    ext r
    fin_cases r <;>
      norm_num [zMatrixConeWitness_def, zMatrixWitnessC0_def, Matrix.mulVec, dotProduct]
  have hinv_q : (zMatrixConeWitness 0)⁻¹ *ᵥ ![(1 : ℝ), 1] = ![(1 : ℝ), 1] := by
    calc (zMatrixConeWitness 0)⁻¹ *ᵥ ![(1 : ℝ), 1]
        = (zMatrixConeWitness 0)⁻¹ *ᵥ (zMatrixConeWitness 0 *ᵥ ![(1 : ℝ), 1]) := by rw [hmul]
      _ = ((zMatrixConeWitness 0)⁻¹ * zMatrixConeWitness 0) *ᵥ ![(1 : ℝ), 1] := by
          rw [Matrix.mulVec_mulVec]
      _ = ![(1 : ℝ), 1] := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rwa [hinv_q] at hset

/-- At `q = ![1, 1] > 0` and `d = fun _ ↦ ![1, 1] > 0`, `EHLCP(zMatrixConeWitness, d, q)` has a
unique solution (`Fin.cons ![1, 1] 0`). -/
theorem existsUnique_isEHLCPSolution_zMatrixConeWitness_pos :
    ∃! x : Fin 3 → Fin 2 → ℝ, IsEHLCPSolution zMatrixConeWitness (fun _ ↦ ![1, 1]) ![1, 1] x :=
  hasColumnSufficientW_zMatrixConeWitness.existsUnique_isEHLCPSolution_of_isNonsingularMMatrix
    isNonsingularMMatrix_zMatrixConeWitness_zero
    (fun r ↦ by fin_cases r <;> norm_num) (fun _ r ↦ by fin_cases r <;> norm_num)

/-- Non-positive right-hand side `-(zMatrixConeWitness 1 *ᵥ ![1, 1])` unlocking the kernel of
`zMatrixWitnessZ2` along the upper bound `d 0 = ![1, 1]`. -/
def zMatrixWitnessNonposQ : Fin 2 → ℝ :=
  -(zMatrixConeWitness 1 *ᵥ ![1, 1])

/-- Definitional expansion of `zMatrixWitnessNonposQ`. -/
theorem zMatrixWitnessNonposQ_def :
    zMatrixWitnessNonposQ = -(zMatrixConeWitness 1 *ᵥ ![(1 : ℝ), 1]) :=
  rfl

/-- Explicit coordinate evaluation `zMatrixWitnessNonposQ = ![-1, -1]`. -/
theorem zMatrixWitnessNonposQ_eq : zMatrixWitnessNonposQ = ![-1, -1] := by
  ext r
  fin_cases r <;>
    norm_num [zMatrixWitnessNonposQ_def, zMatrixConeWitness_def, zMatrixWitnessC0_def,
      zMatrixWitnessZ1_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- First EHLCP solution `![![0, 0], ![1, 1], ![0, 0]]` on `zMatrixConeWitness` at
`zMatrixWitnessNonposQ`. -/
def zMatrixWitnessSolOne : Fin 3 → Fin 2 → ℝ :=
  ![![0, 0], ![1, 1], ![0, 0]]

/-- Definitional expansion of `zMatrixWitnessSolOne`. -/
theorem zMatrixWitnessSolOne_def :
    zMatrixWitnessSolOne = ![![(0 : ℝ), 0], ![1, 1], ![0, 0]] :=
  rfl

/-- Second EHLCP solution `![![0, 0], ![1, 1], ![1, 1]]` on `zMatrixConeWitness` at
`zMatrixWitnessNonposQ`. -/
def zMatrixWitnessSolTwo : Fin 3 → Fin 2 → ℝ :=
  ![![0, 0], ![1, 1], ![1, 1]]

/-- Definitional expansion of `zMatrixWitnessSolTwo`. -/
theorem zMatrixWitnessSolTwo_def :
    zMatrixWitnessSolTwo = ![![(0 : ℝ), 0], ![1, 1], ![1, 1]] :=
  rfl

/-- The two solutions `zMatrixWitnessSolOne` and `zMatrixWitnessSolTwo` are distinct. -/
theorem zMatrixWitnessSolOne_ne_zMatrixWitnessSolTwo :
    zMatrixWitnessSolOne ≠ zMatrixWitnessSolTwo := by
  intro h
  have h20 : zMatrixWitnessSolOne 2 0 = zMatrixWitnessSolTwo 2 0 := congr_fun (congr_fun h 2) 0
  norm_num [zMatrixWitnessSolOne_def, zMatrixWitnessSolTwo_def] at h20

/-- `zMatrixWitnessSolOne` solves
`EHLCP(zMatrixConeWitness, fun _ ↦ ![1, 1], zMatrixWitnessNonposQ)`. -/
theorem mem_ehlcpSolSet_zMatrixWitnessSolOne :
    zMatrixWitnessSolOne ∈
      ehlcpSolSet zMatrixConeWitness (fun _ ↦ ![1, 1]) zMatrixWitnessNonposQ := by
  rw [mem_ehlcpSolSet]
  refine isEHLCPSolution_fin_three_of_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext r
    fin_cases r <;>
      norm_num [zMatrixWitnessNonposQ_eq, zMatrixConeWitness_def, zMatrixWitnessC0_def,
        zMatrixWitnessZ1_def, zMatrixWitnessZ2_def, zMatrixWitnessSolOne_def, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro r; fin_cases r <;> norm_num [zMatrixWitnessSolOne_def]
  · intro r; fin_cases r <;> norm_num [zMatrixWitnessSolOne_def]
  · intro r; fin_cases r <;> norm_num [zMatrixWitnessSolOne_def]
  · intro r; fin_cases r <;> norm_num [zMatrixWitnessSolOne_def]
  · intro r; fin_cases r <;> norm_num [zMatrixWitnessSolOne_def]
  · intro r; fin_cases r <;> norm_num [zMatrixWitnessSolOne_def]

/-- `zMatrixWitnessSolTwo` solves
`EHLCP(zMatrixConeWitness, fun _ ↦ ![1, 1], zMatrixWitnessNonposQ)`. -/
theorem mem_ehlcpSolSet_zMatrixWitnessSolTwo :
    zMatrixWitnessSolTwo ∈
      ehlcpSolSet zMatrixConeWitness (fun _ ↦ ![1, 1]) zMatrixWitnessNonposQ := by
  rw [mem_ehlcpSolSet]
  refine isEHLCPSolution_fin_three_of_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext r
    fin_cases r <;>
      norm_num [zMatrixWitnessNonposQ_eq, zMatrixConeWitness_def, zMatrixWitnessC0_def,
        zMatrixWitnessZ1_def, zMatrixWitnessZ2_def, zMatrixWitnessSolTwo_def, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro r; fin_cases r <;> norm_num [zMatrixWitnessSolTwo_def]
  · intro r; fin_cases r <;> norm_num [zMatrixWitnessSolTwo_def]
  · intro r; fin_cases r <;> norm_num [zMatrixWitnessSolTwo_def]
  · intro r; fin_cases r <;> norm_num [zMatrixWitnessSolTwo_def]
  · intro r; fin_cases r <;> norm_num [zMatrixWitnessSolTwo_def]
  · intro r; fin_cases r <;> norm_num [zMatrixWitnessSolTwo_def]

/-- By `HasConeColumnSufficientW.convex_ehlcpSolSet_of_isZMatrix`, the solution set
`ehlcpSolSet zMatrixConeWitness (fun _ ↦ ![1, 1]) q` is convex for every `q : Fin 2 → ℝ`. -/
theorem convex_ehlcpSolSet_zMatrixConeWitness (q : Fin 2 → ℝ) :
    Convex ℝ (ehlcpSolSet zMatrixConeWitness (fun _ ↦ ![1, 1]) q) :=
  hasConeColumnSufficientW_zMatrixConeWitness.convex_ehlcpSolSet_of_isZMatrix
    isUnit_zMatrixConeWitness_zero isZMatrix_inv_zero_mul_zMatrixConeWitness q fun _ r ↦ by
      fin_cases r <;> norm_num

/-- Every convex combination `(1 - t) • zMatrixWitnessSolOne + t • zMatrixWitnessSolTwo` for
`t ∈ [0, 1]` solves `EHLCP(zMatrixConeWitness, fun _ ↦ ![1, 1], zMatrixWitnessNonposQ)`, witnessing
both non-uniqueness when `q > 0` is dropped and non-singleton convexity via cone column
sufficiency. -/
theorem segment_mem_ehlcpSolSet_zMatrixConeWitness {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • zMatrixWitnessSolOne + t • zMatrixWitnessSolTwo ∈
      ehlcpSolSet zMatrixConeWitness (fun _ ↦ ![1, 1]) zMatrixWitnessNonposQ :=
  (convex_ehlcpSolSet_zMatrixConeWitness zMatrixWitnessNonposQ)
    mem_ehlcpSolSet_zMatrixWitnessSolOne mem_ehlcpSolSet_zMatrixWitnessSolTwo
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Non-singleton convex solution-set witness on `zMatrixConeWitness`: at `zMatrixWitnessNonposQ`,
`ehlcpSolSet zMatrixConeWitness (fun _ ↦ ![1, 1]) zMatrixWitnessNonposQ` is convex and contains two
distinct solutions. -/
theorem exists_ne_mem_ehlcpSolSet_and_convex_zMatrixConeWitness :
    ∃ x₁ x₂ : Fin 3 → Fin 2 → ℝ,
      x₁ ≠ x₂ ∧
      x₁ ∈ ehlcpSolSet zMatrixConeWitness (fun _ ↦ ![1, 1]) zMatrixWitnessNonposQ ∧
      x₂ ∈ ehlcpSolSet zMatrixConeWitness (fun _ ↦ ![1, 1]) zMatrixWitnessNonposQ ∧
      Convex ℝ (ehlcpSolSet zMatrixConeWitness (fun _ ↦ ![1, 1]) zMatrixWitnessNonposQ) :=
  ⟨zMatrixWitnessSolOne, zMatrixWitnessSolTwo, zMatrixWitnessSolOne_ne_zMatrixWitnessSolTwo,
    mem_ehlcpSolSet_zMatrixWitnessSolOne, mem_ehlcpSolSet_zMatrixWitnessSolTwo,
    convex_ehlcpSolSet_zMatrixConeWitness zMatrixWitnessNonposQ⟩

end ConcreteWitnesses

end Papers.arxiv_2504_20377
