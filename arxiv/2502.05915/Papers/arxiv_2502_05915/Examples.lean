module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikuya Hamai, Hiroto Fujimaru, Shunsuke
   Inenaga, "Constant sensitivity on the CDAWGs", arXiv:2502.05915,
   https://arxiv.org/abs/2502.05915. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05915.Main
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Concrete Examples, Joint Non-Vacuity Witnesses, and Source-Formula Counterexamples

This module provides:

1. Concrete verification of Figure 1 (`fig:cdawg`) and non-degenerate joint non-vacuity witnesses
   for the main CDAWG sensitivity theorems and all edit-partition families
   ($\mathsf{N}_1, \mathsf{N}_2, \mathsf{N}_{3\mathrm{A}}, \mathsf{N}_{3\mathrm{B}},
   \mathsf{Q}_1, \mathsf{Q}_2$).
2. Verification of Example 1 (`ex:mr`) from `main.tex`
   (lines 557–566), including the refutation of the claim $\mathrm{bcabc} \in \mathsf{Q}_2$.
3. Machine-checked counterexamples for the literal insertion/substitution formulas of
   $P_{x_L}$ and $S_{x_L}$ (`main.tex`, lines 394–404, 721, 758, 979, 1001) and the empty-string
   membership $\varepsilon \in \mathsf{Q}_1$ (`main.tex`, line 368), referenced in
   `Papers/arxiv_2502_05915/README.md` (`## Formalization Notes`).

## Main definitions

* `fig1String`: the Figure 1 string $(\mathrm{ab})^2\mathrm{c}(\mathrm{ab})^2\mathrm{d}$ over
  `Fin 4`.
* `fig1SubEdit`: a concrete substitution edit on `fig1String`.
* `example1Edit`: the Example 1 deletion edit on the 40-character string over `Fin 4`.
* `paperLiteralP`, `paperLiteralS`: the literal $P_{x_G}$ and $S_{x_G}$ formulas from
  `main.tex` (lines 394–416).

## Main results

* `fig1_maxSubstrFinset`, `fig1_cdawgSize`: exact verification of Figure 1 ($\mathsf{e}(T) = 9$).
* `witness_main_theorems`, `witness_newN2`: non-degenerate joint witnesses for the main theorems
  and all repeat classes.
* `example1_dabcab_mem_Q1`, `example1_abcabc_mem_N1`, `example1_abcabcab_mem_N3A`,
  `example1_cabcabcdabcab_mem_N3B`, `example1_abcab_mem_Q2`, `example1_bcabc_not_mem_Q2`:
  complete analysis of Example 1.
* `counterexample_literal_U_not_max`, `counterexample_literal_S_not_substr`,
  `counterexample_literal_P_not_substr`, `counterexample_literal_H_not_max`,
  `counterexample_empty_in_Q1`: counterexamples documenting why the cut-based repair is needed.
-/

public section

namespace Papers.arxiv_2502_05915

open Cslib.Algorithms.Lean.EditDistance

/-! ### Private computation helpers over finite alphabets -/

private theorem leftExtFinset_eq_of_iff {k : ℕ} {T w : List (Fin k)} {s : Finset (Fin k)}
    (h : ∀ a : Fin k, a :: w <:+: T ↔ a ∈ s) : leftExtFinset T w = s := by
  ext a
  rw [mem_leftExtFinset, h]

private theorem rightExtFinset_eq_of_iff {k : ℕ} {T w : List (Fin k)} {s : Finset (Fin k)}
    (h : ∀ a : Fin k, w ++ [a] <:+: T ↔ a ∈ s) : rightExtFinset T w = s := by
  ext a
  rw [mem_rightExtFinset, h]

private theorem occPositions_eq_of_iff {k : ℕ} {T w : List (Fin k)} {s : Finset ℕ}
    (h : ∀ l : Fin (T.length + 1),
      (l.1 + w.length ≤ T.length ∧ T.extract l.1 (l.1 + w.length) = w) ↔ l.1 ∈ s)
    (hs : ∀ l ∈ s, l < T.length + 1) :
    occPositions T w = s := by
  ext l
  rw [mem_occPositions]
  by_cases hlt : l < T.length + 1
  · exact h ⟨l, hlt⟩
  · constructor
    · intro ⟨hle, _⟩; omega
    · intro hl; exact absurd (hs l hl) hlt

/-! ### Figure 1 (`fig:cdawg`) and non-degenerate joint witnesses -/

/-- The string $T = (\mathrm{ab})^2\mathrm{c}(\mathrm{ab})^2\mathrm{d}$ from Figure 1
(`fig:cdawg`, `main.tex` line 289), encoded over `Fin 4` with `a = 0, b = 1, c = 2, d = 3`. -/
def fig1String : List (Fin 4) :=
  [0, 1, 0, 1, 2, 0, 1, 0, 1, 3]

/-- Exact maximal substrings of Figure 1:
$\mathsf{M}(T) = \{\varepsilon, \mathrm{ab}, (\mathrm{ab})^2,
(\mathrm{ab})^2\mathrm{c}(\mathrm{ab})^2\mathrm{d}\}$. -/
theorem fig1_maxSubstrFinset :
    maxSubstrFinset fig1String = {[], [0, 1], [0, 1, 0, 1], fig1String} := by
  let fin4All : Finset (Fin 4) := {0, 1, 2, 3}
  have hL : ∀ w ∈ ({[], [0, 1], [0, 1, 0, 1], fig1String} : Finset (List (Fin 4))),
      IsMaximalSubstring fig1String w := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact isMaximalSubstring_nil fig1String
    · refine ⟨⟨by decide, Or.inl (by decide)⟩, ⟨by decide, Or.inr ?_⟩⟩
      rw [rightExtFinset_eq_of_iff (s := {0, 2, 3}) (by decide)]
      decide
    · refine ⟨⟨by decide, Or.inl (by decide)⟩, ⟨by decide, Or.inr ?_⟩⟩
      rw [rightExtFinset_eq_of_iff (s := {2, 3}) (by decide)]
      decide
    · exact isMaximalSubstring_self fig1String
  ext w
  rw [mem_maxSubstrFinset]
  constructor
  · intro hw
    obtain ⟨l, hl⟩ := isInfix_iff_occPositions_nonempty.mp hw.isInfix
    have hle := occPositions_le hl
    have heq := occPositions_eq_extract hl
    have hfin : l < 11 ∧ l + w.length < 11 := by
      simp only [fig1String, List.length_cons, List.length_nil] at hle
      omega
    have hpair : ∀ a b : Fin 11, a.1 ≤ b.1 →
        let u := fig1String.extract a.1 b.1
        (u <+: fig1String ∨ 2 ≤ (fin4All.filter (· :: u <:+: fig1String)).card) →
        (u <:+ fig1String ∨ 2 ≤ (fin4All.filter (u ++ [·] <:+: fig1String)).card) →
        u ∈ ({[], [0, 1], [0, 1, 0, 1], fig1String} : Finset (List (Fin 4))) := by
      decide
    have hall : ∀ c : Fin 4, c ∈ fin4All := by decide
    have hleft_eq : leftExtFinset fig1String w = fin4All.filter (· :: w <:+: fig1String) := by
      ext c
      rw [mem_leftExtFinset, Finset.mem_filter]
      simp [hall c]
    have hright_eq : rightExtFinset fig1String w = fin4All.filter (w ++ [·] <:+: fig1String) := by
      ext c
      rw [mem_rightExtFinset, Finset.mem_filter]
      simp [hall c]
    have hres := hpair ⟨l, hfin.1⟩ ⟨l + w.length, hfin.2⟩ (by dsimp only; omega)
    dsimp only at hres
    rw [heq] at hres
    exact hres (by simpa [hleft_eq] using hw.1.2) (by simpa [hright_eq] using hw.2.2)
  · exact hL w

/-- Exact CDAWG edge count for Figure 1: $\mathsf{e}(T) = 4 + 3 + 2 + 0 = 9$. -/
theorem fig1_cdawgSize : cdawgSize fig1String = 9 := by
  rw [cdawgSize_eq_sum, fig1_maxSubstrFinset]
  have h0 : outDeg fig1String [] = 4 := by
    rw [outDeg_eq_card, rightExtFinset_eq_of_iff (s := {0, 1, 2, 3}) (by decide)]; decide
  have h1 : outDeg fig1String [0, 1] = 3 := by
    rw [outDeg_eq_card, rightExtFinset_eq_of_iff (s := {0, 2, 3}) (by decide)]; decide
  have h2 : outDeg fig1String [0, 1, 0, 1] = 2 := by
    rw [outDeg_eq_card, rightExtFinset_eq_of_iff (s := {2, 3}) (by decide)]; decide
  have h3 : outDeg fig1String fig1String = 0 := outDeg_self fig1String
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, h2, h3]
  rfl

/-- Concrete single-character edit on `fig1String`
(substituting the unique `c = 2` with `d = 3`). -/
def fig1SubEdit : SingleEdit (Fin 4) :=
  ⟨[0, 1, 0, 1], [0, 1, 0, 1, 3], .sub 2 3 (by decide)⟩

/-- Joint non-vacuity witness for the main sensitivity theorems (`cdawgSize_le_of_editDist_eq_one`,
`theorem_cdawg_sensitivity_pointwise`, `theorem_cdawg_sensitivity`,
`theorem_cdawg_sensitivity_const`) on the non-degenerate Figure 1 string. -/
theorem witness_main_theorems :
    fig1String ≠ [] ∧
    fig1SubEdit.src = fig1String ∧
    fig1SubEdit.tgt ∈ editBall fig1String 1 ∧
    cdawgSize fig1String = 9 ∧
    cdawgSize fig1SubEdit.tgt ≤ 8 * cdawgSize fig1String + 4 ∧
    (cdawgSize fig1SubEdit.tgt : ℝ) / (cdawgSize fig1String : ℝ) ≤
      (8 * (cdawgSize fig1String : ℝ) + 4) / (cdawgSize fig1String : ℝ) ∧
    msIns (Fin 4) 10 ≤ 12 ∧ msDel (Fin 4) 10 ≤ 12 ∧ msSub (Fin 4) 10 ≤ 12 := by
  have hsrc : fig1SubEdit.src = fig1String := by
    rw [fig1SubEdit, SingleEdit.src_sub]; rfl
  have hne : fig1String ≠ [] := by decide
  have hed : fig1SubEdit.tgt ∈ editBall fig1String 1 := by
    rw [mem_editBall, editDist_unit_eq_one_comm, editDist_unit_eq_one_iff]
    exact ⟨fig1SubEdit, hsrc, rfl⟩
  have hconst := theorem_cdawg_sensitivity_const (α := Fin 4) (n := 10) (by omega)
  exact ⟨hne, hsrc, hed, fig1_cdawgSize, cdawgSize_le_of_editDist_eq_one hed,
    theorem_cdawg_sensitivity_pointwise hne hed, hconst.1, hconst.2.1, hconst.2.2⟩

/-- Non-degenerate witness for $\mathsf{N}_2$: substituting `2 ↦ 1` at the end of `[0, 1, 0, 2]`
places `[0, 1]` into $\mathsf{N}_2$. -/
theorem witness_newN2 :
    let E : SingleEdit (Fin 3) := ⟨[0, 1, 0], [], .sub 2 1 (by decide)⟩
    [0, 1] ∈ newN2 E := by
  intro E
  have hsrc : E.src = [0, 1, 0, 2] := by rw [SingleEdit.src_sub]; rfl
  have htgt : E.tgt = [0, 1, 0, 1] := by rw [SingleEdit.tgt_sub]; rfl
  rw [mem_newN2, mem_newMaxRepeats, hsrc, htgt]
  have hL_src : IsLeftMaximal ([0, 1, 0, 2] : List (Fin 3)) [0, 1] :=
    ⟨by decide, Or.inl (by decide)⟩
  have hnotR_src : ¬ IsRightMaximal ([0, 1, 0, 2] : List (Fin 3)) [0, 1] := by
    intro hR
    rcases hR.2 with hsuf | hcard
    · exact absurd hsuf (by decide)
    · rw [rightExtFinset_eq_of_iff (s := {0}) (by decide)] at hcard
      exact absurd hcard (by decide)
  have hL_tgt : IsLeftMaximal ([0, 1, 0, 1] : List (Fin 3)) [0, 1] :=
    ⟨by decide, Or.inl (by decide)⟩
  have hR_tgt : IsRightMaximal ([0, 1, 0, 1] : List (Fin 3)) [0, 1] :=
    ⟨by decide, Or.inl (by decide)⟩
  exact ⟨⟨⟨hL_tgt, hR_tgt⟩, fun h ↦ hnotR_src h.2, by decide⟩, hL_src⟩

/-! ### Example 1 (`ex:mr`, `main.tex` lines 557–566) -/

/-- The deletion edit from Example 1 (`ex:mr`):
$T = \mathrm{cabcabcdabca}\mathbf{d}\mathrm{bcabcdabcabdcabcabcabdabcab}$
with `T[13] = d` (0-indexed position `12`) deleted, encoded over `Fin 4`
(`a = 0, b = 1, c = 2, d = 3`). -/
def example1Edit : SingleEdit (Fin 4) :=
  ⟨[2, 0, 1, 2, 0, 1, 2, 3, 0, 1, 2, 0],
   [1, 2, 0, 1, 2, 3, 0, 1, 2, 0, 1, 3, 2, 0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 2, 0, 1],
   .del 3⟩

private def ex1Src : List (Fin 4) :=
  [2, 0, 1, 2, 0, 1, 2, 3, 0, 1, 2, 0, 3,
   1, 2, 0, 1, 2, 3, 0, 1, 2, 0, 1, 3, 2, 0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 2, 0, 1]

private def ex1Tgt : List (Fin 4) :=
  [2, 0, 1, 2, 0, 1, 2, 3, 0, 1, 2, 0,
   1, 2, 0, 1, 2, 3, 0, 1, 2, 0, 1, 3, 2, 0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 2, 0, 1]

private theorem example1Edit_src : example1Edit.src = ex1Src := by
  rw [example1Edit, SingleEdit.src_del]; rfl

private theorem example1Edit_tgt : example1Edit.tgt = ex1Tgt := by
  rw [example1Edit, SingleEdit.tgt_del]; rfl

private theorem example1Edit_leftCut : example1Edit.leftCut = 12 := by
  rw [example1Edit, SingleEdit.leftCut_eq]; rfl

private theorem example1Edit_rightCut : example1Edit.rightCut = 12 := by
  rw [example1Edit, SingleEdit.rightCut_del]; rfl

/-- Example 1 (`ex:mr`): $\mathrm{dabcab} \in \mathsf{Q}_1$. -/
theorem example1_dabcab_mem_Q1 :
    [3, 0, 1, 2, 0, 1] ∈ existingQ1 example1Edit := by
  rw [mem_existingQ1, mem_existingMaxRepeats, outDeg_eq_card, outDeg_eq_card,
    example1Edit_src, example1Edit_tgt]
  have hL_src : leftExtFinset ex1Src [3, 0, 1, 2, 0, 1] = {1, 2} :=
    leftExtFinset_eq_of_iff (by decide)
  have hR_src : rightExtFinset ex1Src [3, 0, 1, 2, 0, 1] = {3} :=
    rightExtFinset_eq_of_iff (by decide)
  have hL_tgt : leftExtFinset ex1Tgt [3, 0, 1, 2, 0, 1] = {1, 2} :=
    leftExtFinset_eq_of_iff (by decide)
  have hR_tgt : rightExtFinset ex1Tgt [3, 0, 1, 2, 0, 1] = {2, 3} :=
    rightExtFinset_eq_of_iff (by decide)
  refine ⟨⟨⟨⟨by decide, Or.inr (by rw [hL_tgt]; decide)⟩,
      ⟨by decide, Or.inl (by decide)⟩⟩,
    ⟨⟨by decide, Or.inr (by rw [hL_src]; decide)⟩,
      ⟨by decide, Or.inl (by decide)⟩⟩, by decide⟩, ?_⟩
  rw [hR_src, hR_tgt]
  decide

/-- Example 1 (`ex:mr`): $\mathrm{abcabc} \in \mathsf{N}_1$. -/
theorem example1_abcabc_mem_N1 :
    [0, 1, 2, 0, 1, 2] ∈ newN1 example1Edit := by
  rw [mem_newN1, mem_newMaxRepeats, example1Edit_src, example1Edit_tgt]
  have hL_src : leftExtFinset ex1Src [0, 1, 2, 0, 1, 2] = {2} :=
    leftExtFinset_eq_of_iff (by decide)
  have hR_src : rightExtFinset ex1Src [0, 1, 2, 0, 1, 2] = {0, 3} :=
    rightExtFinset_eq_of_iff (by decide)
  have hL_tgt : leftExtFinset ex1Tgt [0, 1, 2, 0, 1, 2] = {2, 3} :=
    leftExtFinset_eq_of_iff (by decide)
  have hR_tgt : rightExtFinset ex1Tgt [0, 1, 2, 0, 1, 2] = {0, 3} :=
    rightExtFinset_eq_of_iff (by decide)
  have hnotL_src : ¬ IsLeftMaximal ex1Src [0, 1, 2, 0, 1, 2] := by
    intro hL
    rcases hL.2 with hpref | hcard
    · exact absurd hpref (by decide)
    · rw [hL_src] at hcard; exact absurd hcard (by decide)
  exact ⟨⟨⟨⟨by decide, Or.inr (by rw [hL_tgt]; decide)⟩,
      ⟨by decide, Or.inr (by rw [hR_tgt]; decide)⟩⟩,
    fun h ↦ hnotL_src h.1, by decide⟩,
    ⟨by decide, Or.inr (by rw [hR_src]; decide)⟩⟩

/-- Example 1 (`ex:mr`): $\mathrm{abcabcab} \in \mathsf{N}_{3\mathrm{A}}$. -/
theorem example1_abcabcab_mem_N3A :
    [0, 1, 2, 0, 1, 2, 0, 1] ∈ newN3A example1Edit := by
  set w : List (Fin 4) := [0, 1, 2, 0, 1, 2, 0, 1]
  have hL_src : leftExtFinset ex1Src w = {2} := leftExtFinset_eq_of_iff (by decide)
  have hR_src : rightExtFinset ex1Src w = {3} := rightExtFinset_eq_of_iff (by decide)
  have hL_tgt : leftExtFinset ex1Tgt w = {2, 3} := leftExtFinset_eq_of_iff (by decide)
  have hR_tgt : rightExtFinset ex1Tgt w = {2, 3} := rightExtFinset_eq_of_iff (by decide)
  have hocc_tgt : occPositions ex1Tgt w = {8, 25} :=
    occPositions_eq_of_iff (by decide) (by decide)
  have hcross : paperCrossOccs example1Edit w = {8} := by
    ext l
    rw [mem_paperCrossOccs, example1Edit_tgt, example1Edit_leftCut, example1Edit_rightCut,
      hocc_tgt]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hlen : w.length = 8 := rfl
    constructor
    · rintro ⟨rfl | rfl, h1, h2⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, by omega, by omega⟩
  have htype1 :
      classifyCrossingType example1Edit.tgt w (paperCrossOccs example1Edit w) = .type1 := by
    rw [classifyCrossingType_eq_type1_iff, hcross]
    decide
  rw [mem_newN3A, mem_newN3, mem_newMaxRepeats, mem_newN3B]
  have hnotL_src : ¬ IsLeftMaximal ex1Src w := by
    intro hL
    rcases hL.2 with hpref | hcard
    · exact absurd hpref (by decide)
    · rw [hL_src] at hcard; exact absurd hcard (by decide)
  have hnotR_src : ¬ IsRightMaximal ex1Src w := by
    intro hR
    rcases hR.2 with hsuf | hcard
    · exact absurd hsuf (by decide)
    · rw [hR_src] at hcard; exact absurd hcard (by decide)
  refine ⟨?_, ?_⟩
  · rw [example1Edit_src, example1Edit_tgt]
    exact ⟨⟨⟨⟨by decide, Or.inr (by rw [hL_tgt]; decide)⟩,
        ⟨by decide, Or.inr (by rw [hR_tgt]; decide)⟩⟩,
      fun h ↦ hnotL_src h.1, by decide⟩, hnotR_src, hnotL_src⟩
  · intro hB
    have := hB.2.1
    rw [htype1] at this
    exact absurd this (by decide)

/-- Example 1 (`ex:mr`): $\mathrm{cabcabcdabcab} \in \mathsf{N}_{3\mathrm{B}}$. -/
theorem example1_cabcabcdabcab_mem_N3B :
    [2, 0, 1, 2, 0, 1, 2, 3, 0, 1, 2, 0, 1] ∈ newN3B example1Edit := by
  set w : List (Fin 4) := [2, 0, 1, 2, 0, 1, 2, 3, 0, 1, 2, 0, 1]
  have hocc_tgt : occPositions ex1Tgt w = {0, 10} :=
    occPositions_eq_of_iff (by decide) (by decide)
  have hcross : paperCrossOccs example1Edit w = {0, 10} := by
    ext l
    rw [mem_paperCrossOccs, example1Edit_tgt, example1Edit_leftCut, example1Edit_rightCut,
      hocc_tgt]
    have hlen : w.length = 13 := rfl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact And.left
    · intro h
      refine ⟨h, ?_, ?_⟩ <;> rcases h with rfl | rfl <;> omega
  have hR_tgt : rightExtFinset ex1Tgt w = {2, 3} := rightExtFinset_eq_of_iff (by decide)
  have hnot_src : ¬ (w <:+: ex1Src) := by decide
  have hL_on : isLeftMaxOn ex1Tgt (paperCrossOccs example1Edit w) :=
    Or.inl (by rw [hcross]; decide)
  have hR_on : isRightMaxOn ex1Tgt w (paperCrossOccs example1Edit w) := by
    right
    have h2 : (2 : Fin 4) ∈ rightExtsOf ex1Tgt w (paperCrossOccs example1Edit w) := by
      rw [mem_rightExtsOf]
      exact ⟨0, by rw [hcross]; decide, by decide⟩
    have h3 : (3 : Fin 4) ∈ rightExtsOf ex1Tgt w (paperCrossOccs example1Edit w) := by
      rw [mem_rightExtsOf]
      exact ⟨10, by rw [hcross]; decide, by decide⟩
    have hsub : ({2, 3} : Finset (Fin 4)) ⊆
        rightExtsOf ex1Tgt w (paperCrossOccs example1Edit w) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h2
      · exact h3
    exact le_trans (by decide) (Finset.card_le_card hsub)
  have htype5 : classifyCrossingType ex1Tgt w (paperCrossOccs example1Edit w) = .type5 := by
    rw [classifyCrossingType_eq_type5_iff]
    refine ⟨?_, hL_on, hR_on⟩
    rw [hcross]; decide
  have hsub_R : rightExtFinset ex1Tgt w ⊆
      rightExtsOf ex1Tgt w (paperCrossOccs example1Edit w) := by
    intro a ha
    rw [hR_tgt, Finset.mem_insert, Finset.mem_singleton] at ha
    rw [mem_rightExtsOf]
    rcases ha with rfl | rfl
    · exact ⟨0, by rw [hcross]; decide, by decide⟩
    · exact ⟨10, by rw [hcross]; decide, by decide⟩
  rw [mem_newN3B, mem_newN3, mem_newMaxRepeats, example1Edit_src, example1Edit_tgt]
  exact ⟨⟨⟨⟨⟨by decide, Or.inl (by decide)⟩,
      ⟨by decide, Or.inr (by rw [hR_tgt]; decide)⟩⟩,
    fun h ↦ hnot_src h.isInfix, by decide⟩,
    fun h ↦ hnot_src h.isInfix, fun h ↦ hnot_src h.isInfix⟩, htype5, hsub_R⟩

/-- Example 1 (`ex:mr`): genuine nonempty member $\mathrm{abcab} \in \mathsf{Q}_2$. -/
theorem example1_abcab_mem_Q2 :
    [0, 1, 2, 0, 1] ∈ existingQ2 example1Edit := by
  set w : List (Fin 4) := [0, 1, 2, 0, 1]
  have hL_src : leftExtFinset ex1Src w = {2, 3} := leftExtFinset_eq_of_iff (by decide)
  have hR_src : rightExtFinset ex1Src w = {2, 3} := rightExtFinset_eq_of_iff (by decide)
  have hL_tgt : leftExtFinset ex1Tgt w = {2, 3} := leftExtFinset_eq_of_iff (by decide)
  have hR_tgt : rightExtFinset ex1Tgt w = {2, 3} := rightExtFinset_eq_of_iff (by decide)
  rw [mem_existingQ2, mem_existingMaxRepeats, outDeg_eq_card, outDeg_eq_card,
    example1Edit_src, example1Edit_tgt]
  refine ⟨⟨⟨⟨by decide, Or.inr (by rw [hL_tgt]; decide)⟩,
      ⟨by decide, Or.inl (by decide)⟩⟩,
    ⟨⟨by decide, Or.inr (by rw [hL_src]; decide)⟩,
      ⟨by decide, Or.inl (by decide)⟩⟩, by decide⟩, ?_⟩
  rw [hR_src, hR_tgt]

/-- Refutation for Example 1 (`ex:mr`, `main.tex` line 564): contrary to the stated claim
$\mathrm{bcabc} \in \mathsf{Q}_2$, every occurrence of $\mathrm{bcabc}$ in $T'$ is preceded
exclusively by $\mathrm{a}$, so $\mathrm{bcabc} \notin \mathsf{LeftM}(T')$ and hence
$\mathrm{bcabc} \notin \mathsf{Q}_2$. -/
theorem example1_bcabc_not_mem_Q2 :
    [1, 2, 0, 1, 2] ∉ existingQ2 example1Edit := by
  intro hmem
  have hL : IsLeftMaximal example1Edit.tgt [1, 2, 0, 1, 2] :=
    (mem_existingMaxRepeats.mp (mem_existingQ2.mp hmem).1).1.1
  rw [example1Edit_tgt] at hL
  rcases hL.2 with hpref | hcard
  · exact absurd hpref (by decide)
  · have hleft : leftExtFinset ex1Tgt [1, 2, 0, 1, 2] = {0} :=
      leftExtFinset_eq_of_iff (by decide)
    rw [hleft] at hcard
    exact absurd hcard (by decide)

/-! ### Counterexamples to the literal insertion/substitution formulas (`## Formalization Notes`) -/

/-- Literal $P_{x_G}$ formula from `main.tex` lines 394–411 for a crossing occurrence of `x`
starting at 0-indexed position `l` in `E.tgt`:
on insertion/substitution, $T'[j'..i]$ (`E.tgt.extract l E.rightCut`) when touching from left
or containing $i$ (`l < E.rightCut`), and $\varepsilon$ when touching from right;
on deletion, $T'[j'..i-1]$ (`E.tgt.extract l E.leftCut`) when touching from left or containing $i$,
and $\varepsilon$ when touching from right. -/
def paperLiteralP {α : Type*} (E : SingleEdit α) (l : ℕ) : List α :=
  match E.kind with
  | .del _ => if l < E.leftCut then E.tgt.extract l E.leftCut else []
  | .ins _ | .sub _ _ _ => if l < E.rightCut then E.tgt.extract l E.rightCut else []

/-- Literal $S_{x_G}$ formula from `main.tex` lines 399–416 for a crossing occurrence of `x`
starting at 0-indexed position `l` in `E.tgt`:
on insertion/substitution, $\varepsilon$ when touching $i$ from left (`l + x.length = E.leftCut`),
and $T'[i..k']$ (`E.tgt.extract E.leftCut (l + x.length)`) when containing $i$ or touching from
right; on deletion, $\varepsilon$ when touching from left and
$T'[i..k']$ (`E.tgt.extract E.leftCut (l + x.length)`) otherwise. -/
def paperLiteralS {α : Type*} (E : SingleEdit α) (x : List α) (l : ℕ) : List α :=
  if l + x.length ≤ E.leftCut then [] else E.tgt.extract E.leftCut (l + x.length)

/-- Counterexample 1 (disproving literal Lemma 4 `lem:U_x`, `main.tex` line 758, under the literal
$S_{x_L}$ formula of line 402):
for $T = \mathrm{012}$ and insertion of `1` at position 0 ($T' = \mathrm{1012}$),
$x = \mathrm{1} \in \mathsf{N}_{3\mathrm{A}}$ has unique crossing occurrence $x_L = 0$ (Type (i)),
literal $S_{x_L} = \mathrm{1}$, and
$\mathsf{lexp}_T(S_{x_L}) = \mathrm{01} \notin \mathsf{M}(T)$. -/
theorem counterexample_literal_U_not_max :
    let E : SingleEdit (Fin 3) := ⟨[], [0, 1, 2], .ins 1⟩
    let x : List (Fin 3) := [1]
    x ∈ newN3A E ∧
    paperCrossOccs E x = {0} ∧
    paperLiteralS E x 0 = [1] ∧
    lexp E.src (paperLiteralS E x 0) = [0, 1] ∧
    lexp E.src (paperLiteralS E x 0) ∉ maxSubstrFinset E.src := by
  intro E x
  have hsrc : E.src = [0, 1, 2] := by rw [SingleEdit.src_ins]; rfl
  have htgt : E.tgt = [1, 0, 1, 2] := by rw [SingleEdit.tgt_ins]; rfl
  have hlc : E.leftCut = 0 := by rw [SingleEdit.leftCut_eq]; rfl
  have hrc : E.rightCut = 1 := by rw [SingleEdit.rightCut_ins]; rfl
  have hL_src : leftExtFinset ([0, 1, 2] : List (Fin 3)) x = {0} :=
    leftExtFinset_eq_of_iff (by decide)
  have hR_src : rightExtFinset ([0, 1, 2] : List (Fin 3)) x = {2} :=
    rightExtFinset_eq_of_iff (by decide)
  have hR_tgt : rightExtFinset ([1, 0, 1, 2] : List (Fin 3)) x = {0, 2} :=
    rightExtFinset_eq_of_iff (by decide)
  have hocc_tgt : occPositions ([1, 0, 1, 2] : List (Fin 3)) x = {0, 2} :=
    occPositions_eq_of_iff (by decide) (by decide)
  have hcross : paperCrossOccs E x = {0} := by
    ext l
    rw [mem_paperCrossOccs, htgt, hlc, hrc, hocc_tgt]
    have hlen : x.length = 1 := rfl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h1, h2⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, by omega, by omega⟩
  have htype1 : classifyCrossingType E.tgt x (paperCrossOccs E x) = .type1 := by
    rw [classifyCrossingType_eq_type1_iff, hcross]; decide
  have hnotL_src : ¬ IsLeftMaximal ([0, 1, 2] : List (Fin 3)) x := by
    intro hL
    rcases hL.2 with hpref | hcard
    · exact absurd hpref (by decide)
    · rw [hL_src] at hcard; exact absurd hcard (by decide)
  have hnotR_src : ¬ IsRightMaximal ([0, 1, 2] : List (Fin 3)) x := by
    intro hR
    rcases hR.2 with hsuf | hcard
    · exact absurd hsuf (by decide)
    · rw [hR_src] at hcard; exact absurd hcard (by decide)
  have hx_N3A : x ∈ newN3A E := by
    rw [mem_newN3A, mem_newN3, mem_newMaxRepeats, mem_newN3B]
    refine ⟨?_, ?_⟩
    · rw [hsrc, htgt]
      exact ⟨⟨⟨⟨by decide, Or.inl (by decide)⟩,
          ⟨by decide, Or.inr (by rw [hR_tgt]; decide)⟩⟩,
        fun h ↦ hnotL_src h.1, by decide⟩, hnotR_src, hnotL_src⟩
    · intro hB; have := hB.2.1; rw [htype1] at this; exact absurd this (by decide)
  have hlitS : paperLiteralS E x 0 = [1] := by
    unfold paperLiteralS
    rw [hlc, htgt]
    decide
  have hlexp : lexp ([0, 1, 2] : List (Fin 3)) [1] = [0, 1] := by
    have h01_L : IsLeftMaximal ([0, 1, 2] : List (Fin 3)) ([0] ++ [1]) :=
      ⟨by decide, Or.inl (by decide)⟩
    have hsuf1 : lexp ([0, 1, 2] : List (Fin 3)) [1] <:+ [0, 1] :=
      lexp_isSuffix_of_isLeftMaximal h01_L
    have hsuf2 : [1] <:+ lexp ([0, 1, 2] : List (Fin 3)) [1] := isSuffix_lexp (by decide)
    have hmax : IsLeftMaximal ([0, 1, 2] : List (Fin 3)) (lexp ([0, 1, 2] : List (Fin 3)) [1]) :=
      lexp_isLeftMaximal (by decide)
    rcases hsuf1 with ⟨u, hu⟩
    match u with
    | [] => exact hu
    | [_] =>
      have : lexp ([0, 1, 2] : List (Fin 3)) [1] = [1] := by
        cases h : lexp ([0, 1, 2] : List (Fin 3)) [1] with
        | nil => simp [h] at hu
        | cons a t =>
          simp only [h, List.cons_append, List.nil_append, List.cons.injEq] at hu
          rcases hu with ⟨_, rfl, rfl⟩
          rfl
      rw [this] at hmax
      exact absurd hmax hnotL_src
    | _ :: _ :: _ =>
      have h1 := congrArg List.length hu
      have hlen := hsuf2.length_le
      simp only [List.length_append, List.length_cons, List.length_nil] at h1 hlen
      omega
  have hnot_max : [0, 1] ∉ maxSubstrFinset ([0, 1, 2] : List (Fin 3)) := by
    rw [mem_maxSubstrFinset]
    intro hM
    rcases hM.2.2 with hsuf | hcard
    · exact absurd hsuf (by decide)
    · rw [rightExtFinset_eq_of_iff (s := {2}) (by decide)] at hcard
      exact absurd hcard (by decide)
  refine ⟨hx_N3A, hcross, hlitS, ?_, ?_⟩
  · rw [hlitS, hsrc, hlexp]
  · rw [hlitS, hsrc, hlexp]; exact hnot_max

/-- Counterexample 2 (disproving well-definedness of literal $U(x)$ in `main.tex` line 721 under
the literal $S_{x_L}$ formula of line 402):
for $T = \mathrm{0101}$ and insertion of `2` at position 1 ($T' = \mathrm{02101}$),
$x = \mathrm{1} \in \mathsf{N}_1$ has unique crossing occurrence $x_L = 2$ (touching the edited
position from the right), and literal $S_{x_L} = \mathrm{21}$ is not even a substring of $T$. -/
theorem counterexample_literal_S_not_substr :
    let E : SingleEdit (Fin 3) := ⟨[0], [1, 0, 1], .ins 2⟩
    let x : List (Fin 3) := [1]
    x ∈ newN1 E ∧
    paperCrossOccs E x = {2} ∧
    paperLiteralS E x 2 = [2, 1] ∧
    ¬ (paperLiteralS E x 2 <:+: E.src) := by
  intro E x
  have hsrc : E.src = [0, 1, 0, 1] := by rw [SingleEdit.src_ins]; rfl
  have htgt : E.tgt = [0, 2, 1, 0, 1] := by rw [SingleEdit.tgt_ins]; rfl
  have hlc : E.leftCut = 1 := by rw [SingleEdit.leftCut_eq]; rfl
  have hrc : E.rightCut = 2 := by rw [SingleEdit.rightCut_ins]; rfl
  have hL_src : leftExtFinset ([0, 1, 0, 1] : List (Fin 3)) x = {0} :=
    leftExtFinset_eq_of_iff (by decide)
  have hL_tgt : leftExtFinset ([0, 2, 1, 0, 1] : List (Fin 3)) x = {0, 2} :=
    leftExtFinset_eq_of_iff (by decide)
  have hnotL_src : ¬ IsLeftMaximal ([0, 1, 0, 1] : List (Fin 3)) x := by
    intro hL
    rcases hL.2 with hpref | hcard
    · exact absurd hpref (by decide)
    · rw [hL_src] at hcard; exact absurd hcard (by decide)
  have hx_N1 : x ∈ newN1 E := by
    rw [mem_newN1, mem_newMaxRepeats, hsrc, htgt]
    exact ⟨⟨⟨⟨by decide, Or.inr (by rw [hL_tgt]; decide)⟩,
        ⟨by decide, Or.inl (by decide)⟩⟩,
      fun h ↦ hnotL_src h.1, by decide⟩,
      ⟨by decide, Or.inl (by decide)⟩⟩
  have hocc_tgt : occPositions ([0, 2, 1, 0, 1] : List (Fin 3)) x = {2, 4} :=
    occPositions_eq_of_iff (by decide) (by decide)
  have hcross : paperCrossOccs E x = {2} := by
    ext l
    rw [mem_paperCrossOccs, htgt, hlc, hrc, hocc_tgt]
    have hlen : x.length = 1 := rfl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h1, h2⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, by omega, by omega⟩
  have hlitS : paperLiteralS E x 2 = [2, 1] := by
    unfold paperLiteralS
    rw [hlc, htgt]
    decide
  exact ⟨hx_N1, hcross, hlitS, by rw [hlitS, hsrc]; decide⟩

/-- Counterexample 3 (disproving well-definedness of literal $H(x)$ in `main.tex` line 979 under
the literal $P_{x_L}$ formula of line 396):
for $T = \mathrm{0}$ and insertion of `0` at position 1 ($T' = \mathrm{00}$),
$x = \mathrm{0} \in \mathsf{Q}_1$ has crossing occurrences $\{0, 1\}$ with $x_L = 0$ touching the
edited position from the left, and literal $P_{x_L} = \mathrm{00}$ is not a substring of $T$. -/
theorem counterexample_literal_P_not_substr :
    let E : SingleEdit (Fin 2) := ⟨[0], [], .ins 0⟩
    let x : List (Fin 2) := [0]
    x ∈ existingQ1 E ∧
    paperCrossOccs E x = {0, 1} ∧
    paperLiteralP E 0 = [0, 0] ∧
    ¬ (paperLiteralP E 0 <:+: E.src) := by
  intro E x
  have hsrc : E.src = [0] := by rw [SingleEdit.src_ins]; rfl
  have htgt : E.tgt = [0, 0] := by rw [SingleEdit.tgt_ins]; rfl
  have hlc : E.leftCut = 1 := by rw [SingleEdit.leftCut_eq]; rfl
  have hrc : E.rightCut = 2 := by rw [SingleEdit.rightCut_ins]; rfl
  have hR_src : rightExtFinset ([0] : List (Fin 2)) x = ∅ := rightExtFinset_eq_of_iff (by decide)
  have hR_tgt : rightExtFinset ([0, 0] : List (Fin 2)) x = {0} :=
    rightExtFinset_eq_of_iff (by decide)
  have hx_Q1 : x ∈ existingQ1 E := by
    rw [mem_existingQ1, mem_existingMaxRepeats, outDeg_eq_card, outDeg_eq_card,
      hsrc, htgt, hR_src, hR_tgt]
    exact ⟨⟨⟨⟨by decide, Or.inl (by decide)⟩, ⟨by decide, Or.inl (by decide)⟩⟩,
      isMaximalSubstring_self [0], by decide⟩, by decide⟩
  have hocc_tgt : occPositions ([0, 0] : List (Fin 2)) x = {0, 1} :=
    occPositions_eq_of_iff (by decide) (by decide)
  have hcross : paperCrossOccs E x = {0, 1} := by
    ext l
    rw [mem_paperCrossOccs, htgt, hlc, hrc, hocc_tgt]
    have hlen : x.length = 1 := rfl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by omega, by omega⟩
      · exact ⟨Or.inr rfl, by omega, by omega⟩
  have hlitP : paperLiteralP E 0 = [0, 0] := by
    unfold paperLiteralP
    change (if 0 < E.rightCut then E.tgt.extract 0 E.rightCut else []) = [0, 0]
    rw [hrc, htgt]
    decide
  exact ⟨hx_Q1, hcross, hlitP, by rw [hlitP, hsrc]; decide⟩

/-- Counterexample 4 (disproving literal Lemma 10 `lem:H_x_I_x`, `main.tex` line 1001, under the
literal $P_{x_L}$ formula of line 396):
for $T = \mathrm{010012}$ and substitution at position 4 (`1 ↦ 0`, $T' = \mathrm{010002}$),
$x = \mathrm{0} \in \mathsf{Q}_1$ has crossing occurrences $\{3, 4\}$ (Type (iii), with no longer
string in $\mathsf{N}_2 \cup \mathsf{Q}_1$ sharing $P_{x_L}$, so $H(x)$ is defined), literal
$P_{x_L} = \mathrm{00} \in \mathsf{Substr}(T)$, yet
$\mathsf{rexp}_T(P_{x_L}) = \mathrm{0012} \notin \mathsf{M}(T)$. -/
theorem counterexample_literal_H_not_max :
    let E : SingleEdit (Fin 3) := ⟨[0, 1, 0, 0], [2], .sub 1 0 (by decide)⟩
    let x : List (Fin 3) := [0]
    x ∈ existingQ1 E ∧
    paperCrossOccs E x = {3, 4} ∧
    classifyCrossingType E.tgt x (paperCrossOccs E x) = .type3 ∧
    (∀ y ∈ newN2 E ∪ existingQ1 E, x.length < y.length →
      ∀ l ∈ paperCrossOccs E y, paperLiteralP E l ≠ [0, 0]) ∧
    paperLiteralP E 3 = [0, 0] ∧
    paperLiteralP E 3 <:+: E.src ∧
    rexp E.src (paperLiteralP E 3) = [0, 0, 1, 2] ∧
    rexp E.src (paperLiteralP E 3) ∉ maxSubstrFinset E.src := by
  intro E x
  have hsrc : E.src = [0, 1, 0, 0, 1, 2] := by rw [SingleEdit.src_sub]; rfl
  have htgt : E.tgt = [0, 1, 0, 0, 0, 2] := by rw [SingleEdit.tgt_sub]; rfl
  have hlc : E.leftCut = 4 := by rw [SingleEdit.leftCut_eq]; rfl
  have hrc : E.rightCut = 5 := by rw [SingleEdit.rightCut_sub]; rfl
  have hR_src : rightExtFinset ([0, 1, 0, 0, 1, 2] : List (Fin 3)) x = {0, 1} :=
    rightExtFinset_eq_of_iff (by decide)
  have hR_tgt : rightExtFinset ([0, 1, 0, 0, 0, 2] : List (Fin 3)) x = {0, 1, 2} :=
    rightExtFinset_eq_of_iff (by decide)
  have hx_Q1 : x ∈ existingQ1 E := by
    rw [mem_existingQ1, mem_existingMaxRepeats, outDeg_eq_card, outDeg_eq_card,
      hsrc, htgt, hR_src, hR_tgt]
    refine ⟨⟨⟨⟨by decide, Or.inl (by decide)⟩,
        ⟨by decide, Or.inr (by rw [hR_tgt]; decide)⟩⟩,
      ⟨⟨by decide, Or.inl (by decide)⟩,
        ⟨by decide, Or.inr (by rw [hR_src]; decide)⟩⟩, by decide⟩, by decide⟩
  have hocc_tgt : occPositions ([0, 1, 0, 0, 0, 2] : List (Fin 3)) x = {0, 2, 3, 4} :=
    occPositions_eq_of_iff (by decide) (by decide)
  have hcross : paperCrossOccs E x = {3, 4} := by
    ext l
    rw [mem_paperCrossOccs, htgt, hlc, hrc, hocc_tgt]
    have hlen : x.length = 1 := rfl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h1, h2⟩
      · omega
      · omega
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, by omega⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega, by omega⟩
  have hnotL_on : ¬ isLeftMaxOn ([0, 1, 0, 0, 0, 2] : List (Fin 3)) (paperCrossOccs E x) := by
    rw [hcross]
    rintro (h0 | hcard)
    · exact absurd h0 (by decide)
    · have hle : leftExtsOf ([0, 1, 0, 0, 0, 2] : List (Fin 3)) {3, 4} ⊆ {0} := by
        intro a ha
        rw [mem_leftExtsOf] at ha
        rcases ha with ⟨l, hl, _, hget⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl ⊢
        rcases hl with rfl | rfl <;> exact (Option.some.inj (by simpa using hget)).symm
      have hc := Finset.card_le_card hle
      simp only [Finset.card_singleton] at hc
      omega
  have hR_on : isRightMaxOn ([0, 1, 0, 0, 0, 2] : List (Fin 3)) x (paperCrossOccs E x) := by
    right
    have h0 : (0 : Fin 3) ∈
        rightExtsOf ([0, 1, 0, 0, 0, 2] : List (Fin 3)) x (paperCrossOccs E x) := by
      rw [mem_rightExtsOf]; exact ⟨3, by rw [hcross]; decide, by decide⟩
    have h2 : (2 : Fin 3) ∈
        rightExtsOf ([0, 1, 0, 0, 0, 2] : List (Fin 3)) x (paperCrossOccs E x) := by
      rw [mem_rightExtsOf]; exact ⟨4, by rw [hcross]; decide, by decide⟩
    have hsub : ({0, 2} : Finset (Fin 3)) ⊆
        rightExtsOf ([0, 1, 0, 0, 0, 2] : List (Fin 3)) x (paperCrossOccs E x) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    exact le_trans (by decide) (Finset.card_le_card hsub)
  have htype3 : classifyCrossingType E.tgt x (paperCrossOccs E x) = .type3 := by
    rw [htgt]
    have h35 : classifyCrossingType ([0, 1, 0, 0, 0, 2] : List (Fin 3)) x (paperCrossOccs E x) =
        .type3 ∨
        classifyCrossingType ([0, 1, 0, 0, 0, 2] : List (Fin 3)) x (paperCrossOccs E x) =
        .type5 := by
      rw [classifyCrossingType_type35_iff]
      exact ⟨by rw [hcross]; decide, hR_on⟩
    have hnot5 : classifyCrossingType ([0, 1, 0, 0, 0, 2] : List (Fin 3)) x (paperCrossOccs E x) ≠
        .type5 := by
      rw [ne_eq, classifyCrossingType_eq_type5_iff]
      exact fun h ↦ hnotL_on h.2.1
    exact h35.resolve_right hnot5
  have hno_longer : ∀ y ∈ newN2 E ∪ existingQ1 E, x.length < y.length →
      ∀ l ∈ paperCrossOccs E y, paperLiteralP E l ≠ [0, 0] := by
    intro y hy hlen l hl hP
    have hyL : IsLeftMaximal ([0, 1, 0, 0, 1, 2] : List (Fin 3)) y := by
      rw [Finset.mem_union] at hy
      rcases hy with h2 | hq
      · simpa [hsrc] using (mem_newN2.mp h2).2
      · simpa [hsrc] using (mem_existingMaxRepeats.mp (mem_existingQ1.mp hq).1).2.1.1
    have hl_occ : l ∈ occPositions ([0, 1, 0, 0, 0, 2] : List (Fin 3)) y := by
      simpa [htgt] using (mem_paperCrossOccs.mp hl).1
    have hle := occPositions_le hl_occ
    have heq := occPositions_eq_extract hl_occ
    have hP' :
        (if l < 5 then ([0, 1, 0, 0, 0, 2] : List (Fin 3)).extract l 5 else []) = [0, 0] := by
      unfold paperLiteralP at hP
      change (if l < E.rightCut then E.tgt.extract l E.rightCut else []) = [0, 0] at hP
      rwa [hrc, htgt] at hP
    have hl3 : l = 3 := by
      by_cases hlt : l < 5
      · simp only [hlt, ↓reduceIte] at hP'
        have hlenP := congrArg List.length hP'
        simp only [List.extract_eq_take_drop, List.length_take, List.length_drop,
          List.length_cons, List.length_nil] at hlenP
        omega
      · simp [hlt] at hP'
    subst hl3
    have hxlen : x.length = 1 := rfl
    have hylen : y.length = 2 ∨ y.length = 3 := by
      simp only [List.length_cons, List.length_nil] at hle
      omega
    rcases hylen with h2 | h3
    · have hy_eq : y = [0, 0] := by
        rw [← heq, h2]; decide
      subst hy_eq
      rcases hyL.2 with hpref | hcard
      · exact absurd hpref (by decide)
      · rw [leftExtFinset_eq_of_iff (s := {1}) (by decide)] at hcard
        exact absurd hcard (by decide)
    · have hy_eq : y = [0, 0, 2] := by
        rw [← heq, h3]; decide
      subst hy_eq
      exact absurd hyL.isInfix (by decide)
  have hlitP : paperLiteralP E 3 = [0, 0] := by
    unfold paperLiteralP
    change (if 3 < E.rightCut then E.tgt.extract 3 E.rightCut else []) = [0, 0]
    rw [hrc, htgt]
    decide
  have hrexp : rexp ([0, 1, 0, 0, 1, 2] : List (Fin 3)) [0, 0] = [0, 0, 1, 2] := by
    have h_rmax : IsRightMaximal ([0, 1, 0, 0, 1, 2] : List (Fin 3)) ([0, 0] ++ [1, 2]) :=
      ⟨by decide, Or.inl (by decide)⟩
    have hp1 : rexp ([0, 1, 0, 0, 1, 2] : List (Fin 3)) [0, 0] <+: [0, 0, 1, 2] :=
      rexp_isPrefix_of_isRightMaximal h_rmax
    have hp2 : [0, 0] <+: rexp ([0, 1, 0, 0, 1, 2] : List (Fin 3)) [0, 0] :=
      isPrefix_rexp (by decide)
    have hmax : IsRightMaximal ([0, 1, 0, 0, 1, 2] : List (Fin 3))
        (rexp ([0, 1, 0, 0, 1, 2] : List (Fin 3)) [0, 0]) :=
      rexp_isRightMaximal (by decide)
    have hnot00 : ¬ IsRightMaximal ([0, 1, 0, 0, 1, 2] : List (Fin 3)) [0, 0] := by
      intro hR
      rcases hR.2 with hsuf | hcard
      · exact absurd hsuf (by decide)
      · rw [rightExtFinset_eq_of_iff (s := {1}) (by decide)] at hcard
        exact absurd hcard (by decide)
    have hnot001 : ¬ IsRightMaximal ([0, 1, 0, 0, 1, 2] : List (Fin 3)) [0, 0, 1] := by
      intro hR
      rcases hR.2 with hsuf | hcard
      · exact absurd hsuf (by decide)
      · rw [rightExtFinset_eq_of_iff (s := {2}) (by decide)] at hcard
        exact absurd hcard (by decide)
    rcases hp2 with ⟨t, ht⟩
    rw [← ht] at hp1 hmax
    match t with
    | [] => exact absurd hmax hnot00
    | [c] =>
      rcases hp1 with ⟨u, hu⟩
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu
      rcases hu with ⟨_, _, rfl, _⟩
      exact absurd hmax hnot001
    | [c, d] =>
      rcases hp1 with ⟨u, hu⟩
      have hulen := congrArg List.length hu
      simp only [List.length_append, List.length_cons, List.length_nil] at hulen
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu0
      rw [← ht]
      simpa using hu
    | _ :: _ :: _ :: _ =>
      have hlen := hp1.length_le
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
  have hnot_max : [0, 0, 1, 2] ∉ maxSubstrFinset ([0, 1, 0, 0, 1, 2] : List (Fin 3)) := by
    rw [mem_maxSubstrFinset]
    intro hM
    rcases hM.1.2 with hpref | hcard
    · exact absurd hpref (by decide)
    · rw [leftExtFinset_eq_of_iff (s := {1}) (by decide)] at hcard
      exact absurd hcard (by decide)
  exact ⟨hx_Q1, hcross, htype3, hno_longer, hlitP, by rw [hlitP, hsrc]; decide,
    by rw [hlitP, hsrc, hrexp], by rw [hlitP, hsrc, hrexp]; exact hnot_max⟩

/-- Counterexample 5 (empty string in $\mathsf{Q}_1$):
although Definition 1 (`main.tex`, line 368) restricts crossing occurrences to non-empty
substrings, $\varepsilon \in \mathsf{Q}_1$ occurs whenever a new character is introduced, as in
$T = \mathrm{0} \mapsto T' = \mathrm{10}$. -/
theorem counterexample_empty_in_Q1 :
    let E : SingleEdit (Fin 2) := ⟨[], [0], .ins 1⟩
    ([] : List (Fin 2)) ∈ existingQ1 E := by
  intro E
  have hsrc : E.src = [0] := by rw [SingleEdit.src_ins]; rfl
  have htgt : E.tgt = [1, 0] := by rw [SingleEdit.tgt_ins]; rfl
  have hR_src : rightExtFinset ([0] : List (Fin 2)) [] = {0} :=
    rightExtFinset_eq_of_iff (by decide)
  have hR_tgt : rightExtFinset ([1, 0] : List (Fin 2)) [] = {0, 1} :=
    rightExtFinset_eq_of_iff (by decide)
  rw [mem_existingQ1, mem_existingMaxRepeats, outDeg_eq_card, outDeg_eq_card,
    hsrc, htgt, hR_src, hR_tgt]
  exact ⟨⟨isMaximalSubstring_nil [1, 0], isMaximalSubstring_nil [0], by decide⟩, by decide⟩

end Papers.arxiv_2502_05915
