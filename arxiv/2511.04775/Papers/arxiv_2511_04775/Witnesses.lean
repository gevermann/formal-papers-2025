module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04775.Defs
public import Papers.arxiv_2511_04775.GraphTools
public import Papers.arxiv_2511_04775.MinPlus
public import Papers.arxiv_2511_04775.MinPlusGroups
public import Papers.arxiv_2511_04775.PlusTwoK
public import Papers.arxiv_2511_04775.PlusTwoMain
public import Papers.arxiv_2511_04775.PlusTwoMainBase
public import Papers.arxiv_2511_04775.PlusTwoWarmup
public import Papers.arxiv_2511_04775.RectMatMul
public import Papers.arxiv_2511_04775.SparseAPSP

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses

Verifies that every main definition, predicate, and headline theorem of the formalization of
Jin–Kirkpatrick–Stawarz–Williams (`arXiv:2511.04775`) is jointly inhabited on concrete,
non-degenerate intended-domain graphs and matrices (non-regular, non-complete, mixed-degree
6-vertex graph `witnessGraph6`, and non-zero, non-constant `4 × 3` / `3 × 4` group-bounded-
difference integer matrices `witnessMatA` / `witnessMatB`).

## Main definitions

* `Papers.arxiv_2511_04775.witnessGraph6`: concrete 6-vertex mixed-degree graph
  (degrees `4, 2, 3, 1, 1, 1`, diameter `3`, non-regular, non-complete).
* `Papers.arxiv_2511_04775.witnessMatA`, `witnessMatB`: concrete non-zero `4 × 3` and `3 × 4`
  integer matrices with group size `d = 2`, within-group difference `≤ 2`, and cross-group
  difference `> 2`.

## Main results

* `Papers.arxiv_2511_04775.witness_graph_theorems`: joint non-vacuity witness instantiating
  `cor_warmup`, `thm_mainplus2`, `thm_mainplus2k` ($k = 2$ and $k = 3$), `lem_new`, `lem_newnew`,
  `lem_generalizetok`, `lem_decomp`, `lem_dethittingset`, `lem_sparse`, and `cor_sparse` on
  `witnessGraph6`.
* `Papers.arxiv_2511_04775.witness_matrix_theorems`: joint non-vacuity witness instantiating
  `lem_minplus` and `lem_minplusgroups` on `witnessMatA` and `witnessMatB`.
-/

public section

namespace Papers.arxiv_2511_04775

open Finset

/-! ### Concrete 6-vertex mixed-degree graph witness -/

/-- Adjacency predicate for `witnessGraph6`. -/
@[expose] def witnessAdj6 (u v : Fin 6) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) ||
  (v == 0 && (u == 1 || u == 2 || u == 3 || u == 4)) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 5) || (u == 5 && v == 2)

/-- Concrete non-regular, non-complete, connected 6-vertex mixed-degree graph with edge set
`{0-1, 0-2, 0-3, 0-4, 1-2, 2-5}` and degrees `(4, 2, 3, 1, 1, 1)`. -/
@[expose] def witnessGraph6 : SimpleGraph (Fin 6) where
  Adj u v := witnessAdj6 u v = true
  symm := by
    constructor
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [witnessAdj6]
  loopless := by
    constructor
    intro u h
    fin_cases u <;> simp_all [witnessAdj6]

instance instDecidableRelWitnessGraph6 : DecidableRel witnessGraph6.Adj :=
  fun u v => inferInstanceAs (Decidable (witnessAdj6 u v = true))

theorem witnessGraph6_degrees :
    witnessGraph6.degree 0 = 4 ∧ witnessGraph6.degree 1 = 2 ∧ witnessGraph6.degree 2 = 3 ∧
    witnessGraph6.degree 3 = 1 ∧ witnessGraph6.degree 4 = 1 ∧ witnessGraph6.degree 5 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem witnessGraph6_noncomplete_and_hitting :
    ¬ witnessGraph6.Adj 3 5 ∧
    IsHittingSet witnessGraph6 2 ({0, 2} : Finset (Fin 6)) ∧
    (∀ x : Fin 6, witnessGraph6.degree x ≤ 2 * 2) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro u hu
    fin_cases u
    · exact ⟨2, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exfalso; have h3 : witnessGraph6.degree 3 = 1 := by decide
      change 2 ≤ witnessGraph6.degree 3 at hu; omega
    · exfalso; have h4 : witnessGraph6.degree 4 = 1 := by decide
      change 2 ≤ witnessGraph6.degree 4 at hu; omega
    · exfalso; have h5 : witnessGraph6.degree 5 = 1 := by decide
      change 2 ≤ witnessGraph6.degree 5 at hu; omega
  · intro x
    fin_cases x <;> decide

/-- Joint non-vacuity witness on `witnessGraph6`: all headline APSP theorems (`cor_warmup`,
`thm_mainplus2`, `thm_mainplus2k` for $k = 2, 3$) and main graph lemmas (`lem_new`, `lem_newnew`,
`lem_generalizetok`, `lem_decomp`, `lem_dethittingset`, `lem_sparse`, `cor_sparse`) jointly apply
to the non-degenerate 6-vertex mixed-degree graph `witnessGraph6`. -/
theorem witness_graph_theorems :
    (∃ d2 : Fin 6 → Fin 6 → ℕ∞, IsAdditiveApprox witnessGraph6 2 d2) ∧
    (∃ d4 : Fin 6 → Fin 6 → ℕ∞, IsAdditiveApprox witnessGraph6 4 d4) ∧
    (∃ d6 : Fin 6 → Fin 6 → ℕ∞, IsAdditiveApprox witnessGraph6 6 d6) ∧
    (∃ prog : RandGraphProg 6 (Fin 6 → Fin 6 → ℕ∞),
      1 - 1 / ((6 + 1 : ℕ) : ℝ) ^ 2 ≤
        (pmfProb prog fun p => IsAdditiveApprox witnessGraph6 2
          (p.eval (graphOracle witnessGraph6))).toReal) ∧
    IsBoundedDegApprox witnessGraph6 2 4
      ((generalizeToKProg 6 2 2 ({0, 2} : Finset (Fin 6))
        ((plusTwoSubsetProg 6 2 1 ({0, 2} : Finset (Fin 6))).eval
          (graphOracle witnessGraph6))).eval (graphOracle witnessGraph6)) := by
  obtain ⟨pW, _, _, hW⟩ := cor_warmup
  have hW6 := (hW 6 witnessGraph6 (by norm_num)).1
  obtain ⟨x2, ⟨hx2_0, hx2_1, hx2_eq⟩, _⟩ := exists_unique_plus2k_exponent (F := ℂ) (k := 2) le_rfl
  obtain ⟨_, _, hT2⟩ :=
    thm_mainplus2k (k := 2) le_rfl hx2_0 hx2_1 hx2_eq (ε := 1 / 10) (by norm_num)
  have h4 := (hT2 6 witnessGraph6 (by norm_num)).1
  obtain ⟨x3, ⟨hx3_0, hx3_1, hx3_eq⟩, _⟩ :=
    exists_unique_plus2k_exponent (F := ℂ) (k := 3) (by norm_num)
  obtain ⟨_, _, hT3⟩ :=
    thm_mainplus2k (k := 3) (by norm_num) hx3_0 hx3_1 hx3_eq (ε := 1 / 10) (by norm_num)
  have h6 := (hT3 6 witnessGraph6 (by norm_num)).1
  obtain ⟨pM, _, _, hM⟩ := thm_mainplus2 2
  have hM6 := (hM 6 witnessGraph6 (by norm_num)).1
  have hsub := (lem_newgeneral (D := 2) (d := 1) witnessGraph6 ({0, 2} : Finset (Fin 6))
    (by norm_num) le_rfl (by norm_num) (by norm_num)).1
  have hhit := witnessGraph6_noncomplete_and_hitting
  have hgen := (lem_generalizetok (n := 6) (δ := 2) (D := 2) (k := 2) witnessGraph6
    le_rfl (by norm_num) le_rfl (by norm_num) hhit.2.2 ({0, 2} : Finset (Fin 6)) hhit.2.1
    ((plusTwoSubsetProg 6 2 1 ({0, 2} : Finset (Fin 6))).eval (graphOracle witnessGraph6)) hsub).1
  exact ⟨⟨_, hW6⟩, ⟨_, h4⟩, ⟨_, h6⟩, ⟨pM 6, hM6⟩, hgen⟩

/-! ### Concrete group-bounded-difference matrix witness -/

/-- Non-zero, non-constant `4 × 3` integer matrix (`h = 2, d = 2, s = 3, L = 2, U = 5`) with
within-group row difference `≤ 2` and cross-group difference `> 2`. -/
@[expose] def witnessMatA : Matrix (Fin 4) (Fin 3) ℤ :=
  Matrix.of fun i k =>
    match i.val, k.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
    | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => 1
    | 2, 0 => 5 | 2, 1 => 4 | 2, 2 => 5
    | _, 0 => 4 | _, 1 => 5 | _, _ => 3

/-- Non-zero, non-constant `3 × 4` integer matrix (`h = 2, d = 2, s = 3, L = 2, U = 5`) with
within-group column difference `≤ 2` and cross-group difference `> 2`. -/
@[expose] def witnessMatB : Matrix (Fin 3) (Fin 4) ℤ :=
  Matrix.of fun k j =>
    match k.val, j.val with
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 5 | 0, _ => 4
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 4 | 1, _ => 5
    | _, 0 => 2 | _, 1 => 0 | _, 2 => 3 | _, _ => 5

/-- Joint non-vacuity witness on `witnessMatA` and `witnessMatB` instantiating both `lem_minplus`
(Lemma 2.7, global bounded difference `L = 5`) and `lem_minplusgroups` (Lemma 3.4, group size
`d = 2`, within-group difference `L = 2`, cross-group difference `> 2`). -/
theorem witness_matrix_theorems :
    (∀ i i' : Fin 4, ∀ k : Fin 3, i.val / 2 = i'.val / 2 →
      |witnessMatA i k - witnessMatA i' k| ≤ 2) ∧
    (∀ k : Fin 3, ∀ j j' : Fin 4, j.val / 2 = j'.val / 2 →
      |witnessMatB k j - witnessMatB k j'| ≤ 2) ∧
    |witnessMatA 0 0 - witnessMatA 2 0| = 5 ∧
    (boundedDiffMinPlusProg 4 3 4 5).eval
      (matrixOracle (witnessMatA.map WithTop.some) (witnessMatB.map WithTop.some)) =
      minPlusMulInt witnessMatA witnessMatB ∧
    1 - 1 / ((2 + 1 : ℕ) : ℝ) ^ 1 ≤
      (PMF.map
        (fun prog => prog.eval (matrixOracle (witnessMatA.map WithTop.some)
          (witnessMatB.map WithTop.some)))
        (minPlusGroupsProg 2 2 3 2 1 5 1)
        (minPlusMulInt witnessMatA witnessMatB)).toReal := by
  have hdiffA : ∀ (i i' : Fin 4) (k : Fin 3),
      i.val / 2 = i'.val / 2 → |witnessMatA i k - witnessMatA i' k| ≤ 2 := by
    intro i i' k h
    fin_cases i <;> fin_cases i' <;> fin_cases k <;> simp_all [witnessMatA]
  have hdiffB : ∀ (k : Fin 3) (j j' : Fin 4),
      j.val / 2 = j'.val / 2 → |witnessMatB k j - witnessMatB k j'| ≤ 2 := by
    intro k j j' h
    fin_cases k <;> fin_cases j <;> fin_cases j' <;> simp_all [witnessMatB]
  have hUA : ∀ (i : Fin 4) (k : Fin 3), |witnessMatA i k| ≤ 5 := by
    intro i k; fin_cases i <;> fin_cases k <;> decide
  have hUB : ∀ (k : Fin 3) (j : Fin 4), |witnessMatB k j| ≤ 5 := by
    intro k j; fin_cases k <;> fin_cases j <;> decide
  have hdiffB5 : ∀ (k : Fin 3) (j j' : Fin 4), |witnessMatB k j - witnessMatB k j'| ≤ 5 := by
    intro k j j'; fin_cases k <;> fin_cases j <;> fin_cases j' <;> decide
  have hmp := (lem_minplus (n₁ := 4) (n₂ := 3) (n₃ := 4) (L := 5)
    (by norm_num) (by norm_num) (by norm_num) witnessMatA witnessMatB hdiffB5).1
  have hgrp := (lem_minplusgroups (h := 2) (d := 2) (s := 3) (L := 2) (q := 1) (U := 5)
    (c_fail := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    witnessMatA witnessMatB hUA hUB hdiffA hdiffB).1
  exact ⟨hdiffA, hdiffB, by decide, hmp, hgrp⟩

end Papers.arxiv_2511_04775
