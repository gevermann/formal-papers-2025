module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cenzato, Francisco Olivares, Nicola
   Prezza, "Testing Suffixient Sets", arXiv:2506.08225, https://arxiv.org/abs/2506.08225.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08225.Algorithms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Intended-Domain Witnesses and Source-Discrepancy Counterexamples (`arXiv:2506.08225`)

This module provides:

1. **Unconditional non-degenerate intended-domain joint-hypothesis witnesses** satisfying
   `IsValidText T`, `EffectiveAlphabet T`, and `xs.Nodup` on concrete texts (`$ab`, `$baca`,
   `$abaab`), demonstrating positive and negative instances for `IsSuffixient`, `IsMinSuffixient`,
   `algQuadraticM`, `algLinearM`, `algCardinalityM`, and `algMinSufficiencyM`.
2. **Public compiling counterexamples** (under standard Lean axioms) documenting the seven
   edge-case / formula discrepancies in `main.tex` recorded in
   `Papers/arxiv_2506_08225/README.md` (`## Formalization Notes`):
   * `counterexample_nsv_sentinel_main_148` (`main.tex:148`)
   * `counterexample_bwt_formula_main_458` (`main.tex:458`)
   * `counterexample_text_bwt_formula_main_150` (`main.tex:150, 350, 418`)
   * `counterexample_sentinel_underflow_main_247` (`main.tex:184, 208–210, 247`)
   * `counterexample_alg1_line273_main_273` (`main.tex:273`)
   * `counterexample_alg1_unguarded_main_283` (`main.tex:276, 283`)
   * `counterexample_alg3_empty_main_393` (`main.tex:393, 410`)
-/

public section

namespace Papers.arxiv_2506_08225

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Concrete Texts and Verified Suffix/LCP/BWT/SLPR Computations -/

/-- Concrete valid text `$ab` (`[0, 1, 2] : List (Fin 3)`). -/
def textDollarAB : List (Fin 3) := [0, 1, 2]

/-- Concrete valid text `$aa` (`[0, 1, 1] : List (Fin 2)`). -/
def textDollarAA : List (Fin 2) := [0, 1, 1]

/-- Concrete valid text `$baca` (`[0, 2, 1, 3, 1] : List (Fin 4)`). -/
def textDollarBACA : List (Fin 4) := [0, 2, 1, 3, 1]

/-- Concrete valid text `$abaab` (`[0, 1, 2, 1, 1, 2] : List (Fin 3)`). -/
def textDollarABAAB : List (Fin 3) := [0, 1, 2, 1, 1, 2]

private theorem getD_eq_getElem_nw {α : Type*} (a : Array α) {i : ℕ} (d : α) (hi : i < a.size) :
    a.getD i d = a[i] := by
  simp only [Array.getD, hi, ↓reduceDIte]
  rfl

theorem isValidText_textDollarAB : IsValidText textDollarAB := by
  refine ⟨by decide, fun i hi hpos ↦ ?_⟩
  have h : i = 1 ∨ i = 2 := by simp [textDollarAB] at hi; omega
  rcases h with rfl | rfl <;> simp [textDollarAB]

theorem effectiveAlphabet_textDollarAB : EffectiveAlphabet textDollarAB := by
  rw [effectiveAlphabet_iff]
  intro c
  fin_cases c <;> simp [textDollarAB]

theorem isValidText_textDollarAA : IsValidText textDollarAA := by
  refine ⟨by decide, fun i hi hpos ↦ ?_⟩
  have h : i = 1 ∨ i = 2 := by simp [textDollarAA] at hi; omega
  rcases h with rfl | rfl <;> simp [textDollarAA]

theorem effectiveAlphabet_textDollarAA : EffectiveAlphabet textDollarAA := by
  rw [effectiveAlphabet_iff]
  intro c
  fin_cases c <;> simp [textDollarAA]

theorem isValidText_textDollarBACA : IsValidText textDollarBACA := by
  refine ⟨by decide, fun i hi hpos ↦ ?_⟩
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp [textDollarBACA] at hi; omega
  rcases h with rfl | rfl | rfl | rfl <;> simp [textDollarBACA]

theorem effectiveAlphabet_textDollarBACA : EffectiveAlphabet textDollarBACA := by
  rw [effectiveAlphabet_iff]
  intro c
  fin_cases c <;> simp [textDollarBACA]

theorem isValidText_textDollarABAAB : IsValidText textDollarABAAB := by
  refine ⟨by decide, fun i hi hpos ↦ ?_⟩
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp [textDollarABAAB] at hi; omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [textDollarABAAB]

theorem effectiveAlphabet_textDollarABAAB : EffectiveAlphabet textDollarABAAB := by
  rw [effectiveAlphabet_iff]
  intro c
  fin_cases c <;> simp [textDollarABAAB]

theorem saRev_textDollarAB : saRev textDollarAB = [2, 1, 0] := by
  have hsa : IsSuffixArray textDollarAB.reverse [2, 1, 0] := ⟨by decide, by decide⟩
  exact (isSuffixArray_saRev textDollarAB).unique hsa

theorem bwtRev_textDollarAB : bwtRev textDollarAB = [1, 2, 0] := by
  refine List.ext_getElem (by simp [textDollarAB]) fun i hi1 hi2 ↦ ?_
  have hi : i < textDollarAB.length := by simpa using hi1
  rw [getElem_bwtRev textDollarAB hi]
  simp only [saRev_textDollarAB]
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by simp [textDollarAB] at hi; omega
  rcases h with rfl | rfl | rfl <;> simp [textDollarAB]

theorem lcpRev_textDollarAB : lcpRev textDollarAB = [0, 0, 0] := by
  refine List.ext_getElem (by simp [textDollarAB]) fun i hi1 hi2 ↦ ?_
  have hi : i < textDollarAB.length := by simpa using hi1
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by simp [textDollarAB] at hi; omega
  rcases h with rfl | rfl | rfl
  · exact getElem_lcpRev_zero textDollarAB (by decide)
  · rw [getElem_lcpRev_of_pos textDollarAB (by decide) (by decide)]
    simp only [saRev_textDollarAB]; simp [textDollarAB, List.lcpLen_cons_cons]
  · rw [getElem_lcpRev_of_pos textDollarAB (by decide) (by decide)]
    simp only [saRev_textDollarAB]; simp [textDollarAB, List.lcpLen_cons_cons]

theorem saRev_textDollarAA : saRev textDollarAA = [2, 1, 0] := by
  have hsa : IsSuffixArray textDollarAA.reverse [2, 1, 0] := ⟨by decide, by decide⟩
  exact (isSuffixArray_saRev textDollarAA).unique hsa

theorem bwtRev_textDollarAA : bwtRev textDollarAA = [1, 1, 0] := by
  refine List.ext_getElem (by simp [textDollarAA]) fun i hi1 hi2 ↦ ?_
  have hi : i < textDollarAA.length := by simpa using hi1
  rw [getElem_bwtRev textDollarAA hi]
  simp only [saRev_textDollarAA]
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by simp [textDollarAA] at hi; omega
  rcases h with rfl | rfl | rfl <;> simp [textDollarAA]

theorem lcpRev_textDollarAA : lcpRev textDollarAA = [0, 0, 1] := by
  refine List.ext_getElem (by simp [textDollarAA]) fun i hi1 hi2 ↦ ?_
  have hi : i < textDollarAA.length := by simpa using hi1
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by simp [textDollarAA] at hi; omega
  rcases h with rfl | rfl | rfl
  · exact getElem_lcpRev_zero textDollarAA (by decide)
  · rw [getElem_lcpRev_of_pos textDollarAA (by decide) (by decide)]
    simp only [saRev_textDollarAA]; simp [textDollarAA, List.lcpLen_cons_cons]
  · rw [getElem_lcpRev_of_pos textDollarAA (by decide) (by decide)]
    simp only [saRev_textDollarAA]; simp [textDollarAA, List.lcpLen_cons_cons]

theorem saRev_textDollarBACA : saRev textDollarBACA = [4, 2, 0, 3, 1] := by
  have hsa : IsSuffixArray textDollarBACA.reverse [4, 2, 0, 3, 1] := ⟨by decide, by decide⟩
  exact (isSuffixArray_saRev textDollarBACA).unique hsa

theorem bwtRev_textDollarBACA : bwtRev textDollarBACA = [2, 3, 0, 1, 1] := by
  refine List.ext_getElem (by simp [textDollarBACA]) fun i hi1 hi2 ↦ ?_
  have hi : i < textDollarBACA.length := by simpa using hi1
  rw [getElem_bwtRev textDollarBACA hi]
  simp only [saRev_textDollarBACA]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp [textDollarBACA] at hi; omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [textDollarBACA]

theorem lcpRev_textDollarBACA : lcpRev textDollarBACA = [0, 0, 1, 0, 0] := by
  refine List.ext_getElem (by simp [textDollarBACA]) fun i hi1 hi2 ↦ ?_
  have hi : i < textDollarBACA.length := by simpa using hi1
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp [textDollarBACA] at hi; omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact getElem_lcpRev_zero textDollarBACA (by decide)
  · rw [getElem_lcpRev_of_pos textDollarBACA (by decide) (by decide)]
    simp only [saRev_textDollarBACA]; simp [textDollarBACA, List.lcpLen_cons_cons]
  · rw [getElem_lcpRev_of_pos textDollarBACA (by decide) (by decide)]
    simp only [saRev_textDollarBACA]; simp [textDollarBACA, List.lcpLen_cons_cons]
  · rw [getElem_lcpRev_of_pos textDollarBACA (by decide) (by decide)]
    simp only [saRev_textDollarBACA]; simp [textDollarBACA, List.lcpLen_cons_cons]
  · rw [getElem_lcpRev_of_pos textDollarBACA (by decide) (by decide)]
    simp only [saRev_textDollarBACA]; simp [textDollarBACA, List.lcpLen_cons_cons]

theorem saRev_textDollarABAAB : saRev textDollarABAAB = [5, 4, 1, 2, 3, 0] := by
  have hsa : IsSuffixArray textDollarABAAB.reverse [5, 4, 1, 2, 3, 0] := ⟨by decide, by decide⟩
  exact (isSuffixArray_saRev textDollarABAAB).unique hsa

theorem bwtRev_textDollarABAAB : bwtRev textDollarABAAB = [1, 2, 2, 1, 1, 0] := by
  refine List.ext_getElem (by simp [textDollarABAAB]) fun i hi1 hi2 ↦ ?_
  have hi : i < textDollarABAAB.length := by simpa using hi1
  rw [getElem_bwtRev textDollarABAAB hi]
  simp only [saRev_textDollarABAAB]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp [textDollarABAAB] at hi; omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [textDollarABAAB]

theorem lcpRev_textDollarABAAB : lcpRev textDollarABAAB = [0, 0, 1, 1, 0, 2] := by
  refine List.ext_getElem (by simp [textDollarABAAB]) fun i hi1 hi2 ↦ ?_
  have hi : i < textDollarABAAB.length := by simpa using hi1
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp [textDollarABAAB] at hi; omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact getElem_lcpRev_zero textDollarABAAB (by decide)
  · rw [getElem_lcpRev_of_pos textDollarABAAB (by decide) (by decide)]
    simp only [saRev_textDollarABAAB]; simp [textDollarABAAB, List.lcpLen_cons_cons]
  · rw [getElem_lcpRev_of_pos textDollarABAAB (by decide) (by decide)]
    simp only [saRev_textDollarABAAB]; simp [textDollarABAAB, List.lcpLen_cons_cons]
  · rw [getElem_lcpRev_of_pos textDollarABAAB (by decide) (by decide)]
    simp only [saRev_textDollarABAAB]; simp [textDollarABAAB, List.lcpLen_cons_cons]
  · rw [getElem_lcpRev_of_pos textDollarABAAB (by decide) (by decide)]
    simp only [saRev_textDollarABAAB]; simp [textDollarABAAB, List.lcpLen_cons_cons]
  · rw [getElem_lcpRev_of_pos textDollarABAAB (by decide) (by decide)]
    simp only [saRev_textDollarABAAB]; simp [textDollarABAAB, List.lcpLen_cons_cons]

/-! ## Non-Degenerate Intended-Domain Joint-Hypothesis Witnesses -/

private theorem nsv_eq_length_of_forall {l : List ℕ} {i : ℕ} (hi : i < l.length)
    (h : ∀ j, i < j → j < l.length → l.getD i 0 ≤ l.getD j 0) : nsv l i = (l.length : ℤ) := by
  have hle := nsv_le_length l i
  have hgt := self_lt_nsv l hi
  by_contra hne
  have hnn : 0 ≤ nsv l i := by omega
  lift nsv l i to ℕ using hnn with q hq
  have ⟨hiq, hqlt⟩ := nsv_spec_of_lt l (by omega) hq.symm
  have := h q hiq (by omega)
  omega

/-- On `$ab` (`[0, 1, 2]`), the full set `{0, 1, 2}` is a minimum-cardinality suffixient set,
whereas `{0, 1}` is not suffixient. -/
theorem witness_textDollarAB :
    let xsFull : List (Fin textDollarAB.length) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
    let xsSub : List (Fin textDollarAB.length) := [⟨0, by decide⟩, ⟨1, by decide⟩]
    IsValidText textDollarAB ∧ EffectiveAlphabet textDollarAB ∧
    xsFull.Nodup ∧ xsSub.Nodup ∧
    IsSuffixient textDollarAB xsFull.toFinset ∧
    IsMinSuffixient textDollarAB xsFull.toFinset ∧
    ¬ IsSuffixient textDollarAB xsSub.toFinset ∧
    (algLinearM textDollarAB xsFull).ret = true ∧
    (algCardinalityM textDollarAB xsFull).ret = true ∧
    (algMinSufficiencyM textDollarAB xsFull).ret = true ∧
    (algQuadraticM textDollarAB xsFull).ret = true ∧
    (algLinearM textDollarAB xsSub).ret = false ∧
    (algMinSufficiencyM textDollarAB xsSub).ret = false := by
  set xsFull : List (Fin textDollarAB.length) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  set xsSub : List (Fin textDollarAB.length) := [⟨0, by decide⟩, ⟨1, by decide⟩]
  have hV := isValidText_textDollarAB
  have hE := effectiveAlphabet_textDollarAB
  have hndF : xsFull.Nodup := by decide
  have hndS : xsSub.Nodup := by decide
  have hfull_eq : xsFull.toFinset = Finset.univ := by decide
  have hsufF : IsSuffixient textDollarAB xsFull.toFinset := by
    rw [hfull_eq]; exact isSuffixient_univ textDollarAB
  have hminF : IsMinSuffixient textDollarAB xsFull.toFinset := by
    rw [lem_def_smallest_suffixient hV hsufF]
    intro x _ y _ hxy
    left
    rw [getElem_bwtRev_bwtPos, getElem_bwtRev_bwtPos]
    fin_cases x <;> fin_cases y <;> simp [textDollarAB] at hxy ⊢
  have hnsufS : ¬ IsSuffixient textDollarAB xsSub.toFinset := by
    intro hsuf
    have hre2 : IsRightExtension textDollarAB [2] := by
      rw [isRightExtension_iff]
      refine ⟨2, (isCRightExtension_iff textDollarAB [2] 2).mpr ⟨[], ?_, rfl, ?_⟩⟩
      · rw [isRightMaximal_iff]
        exact ⟨⟨[], textDollarAB, rfl⟩,
          Or.inr ⟨0, 1, by decide, ⟨[], [1, 2], rfl⟩, ⟨[0], [2], rfl⟩⟩⟩
      · exact ⟨[0, 1], [], rfl⟩
    obtain ⟨x, hxS, hsuf2⟩ := (isSuffixient_iff textDollarAB xsSub.toFinset).mp hsuf [2] hre2
    have hmem : x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
      simpa [xsSub] using hxS
    rcases hmem with rfl | rfl
    · obtain ⟨p, hp⟩ := hsuf2
      have := congrArg List.getLast? hp
      simp [textDollarAB] at this
    · obtain ⟨p, hp⟩ := hsuf2
      have := congrArg List.getLast? hp
      simp [textDollarAB] at this
  refine ⟨hV, hE, hndF, hndS, hsufF, hminF, hnsufS,
    (algLinearM_iff hV xsFull).mpr hsufF,
    (algCardinalityM_iff hV hndF hsufF).mpr hminF,
    (algMinSufficiencyM_iff hV hndF).mpr hminF,
    (algQuadraticM_iff hV xsFull).mpr hsufF,
    ?_, ?_⟩
  · cases h : (algLinearM textDollarAB xsSub).ret
    · rfl
    · exact absurd ((algLinearM_iff hV xsSub).mp h) hnsufS
  · cases h : (algMinSufficiencyM textDollarAB xsSub).ret
    · rfl
    · exact absurd ((isMinSuffixient_iff _ _).mp ((algMinSufficiencyM_iff hV hndS).mp h)).1 hnsufS

/-- Non-degenerate witness on `$baca` (`[0, 2, 1, 3, 1]`, `n = 5`, `σ = 4`) demonstrating a
strictly redundant suffixient set (`xsFull`, size 5) versus a smaller minimum-cardinality
suffixient set (`xsMin = {0, 1, 3, 4}`, size 4). -/
theorem witness_textDollarBACA :
    let xsMin : List (Fin textDollarBACA.length) :=
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
    let xsFull : List (Fin textDollarBACA.length) :=
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
    IsValidText textDollarBACA ∧ EffectiveAlphabet textDollarBACA ∧
    xsMin.Nodup ∧ xsFull.Nodup ∧
    IsSuffixient textDollarBACA xsMin.toFinset ∧
    IsMinSuffixient textDollarBACA xsMin.toFinset ∧
    IsSuffixient textDollarBACA xsFull.toFinset ∧
    ¬ IsMinSuffixient textDollarBACA xsFull.toFinset ∧
    (algLinearM textDollarBACA xsMin).ret = true ∧
    (algCardinalityM textDollarBACA xsMin).ret = true ∧
    (algMinSufficiencyM textDollarBACA xsMin).ret = true ∧
    (algLinearM textDollarBACA xsFull).ret = true ∧
    (algCardinalityM textDollarBACA xsFull).ret = false ∧
    (algMinSufficiencyM textDollarBACA xsFull).ret = false := by
  set xsMin : List (Fin textDollarBACA.length) :=
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  set xsFull : List (Fin textDollarBACA.length) :=
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  have hV := isValidText_textDollarBACA
  have hE := effectiveAlphabet_textDollarBACA
  have hndM : xsMin.Nodup := by decide
  have hndF : xsFull.Nodup := by decide
  have hfull_eq : xsFull.toFinset = Finset.univ := by decide
  have hsufF : IsSuffixient textDollarBACA xsFull.toFinset := by
    rw [hfull_eq]; exact isSuffixient_univ textDollarBACA
  have hsufM : IsSuffixient textDollarBACA xsMin.toFinset := by
    rw [isSuffixient_iff]
    intro w hre
    obtain ⟨c, hcre⟩ := (isRightExtension_iff textDollarBACA w).mp hre
    obtain ⟨u, hrm, rfl, ⟨p0, s0, h0⟩⟩ := (isCRightExtension_iff textDollarBACA w c).mp hcre
    obtain ⟨_, hsuf_or_br⟩ := (isRightMaximal_iff textDollarBACA u).mp hrm
    have hu_cases : u = [] ∨ u = [1] := by
      rcases hsuf_or_br with ⟨pref, hpref⟩ | ⟨a, b, hab, ⟨p1, s1, h1⟩, ⟨p2, s2, h2⟩⟩
      · have hlen0 : p0.length + u.length + 1 ≤ 5 := by
          have := congrArg List.length h0; simp [textDollarBACA] at this; omega
        have hpref_len : pref.length + u.length = 5 := by
          have := congrArg List.length hpref; simp [textDollarBACA] at this; omega
        have hu_eq : u = textDollarBACA.drop pref.length := by
          rw [← hpref, List.drop_left]
        have hp_cases : pref.length = 1 ∨ pref.length = 2 ∨ pref.length = 3 ∨
            pref.length = 4 ∨ pref.length = 5 := by omega
        rcases hp_cases with hp | hp | hp | hp | hp
        · exfalso
          rw [hp] at hu_eq
          have : u = [2, 1, 3, 1] := by simpa [textDollarBACA] using hu_eq
          subst this
          have hp0 : p0 = [] ∧ s0 = [] := by
            have := congrArg List.length h0; simp [textDollarBACA] at this
            exact ⟨List.eq_nil_of_length_eq_zero (by omega),
              List.eq_nil_of_length_eq_zero (by omega)⟩
          rw [hp0.1, hp0.2] at h0
          simp [textDollarBACA] at h0
        · exfalso
          rw [hp] at hu_eq
          have : u = [1, 3, 1] := by simpa [textDollarBACA] using hu_eq
          subst this
          have hlen_p : p0.length = 0 ∨ p0.length = 1 := by omega
          rcases hlen_p with hp0 | hp0
          · have := congrArg (fun l ↦ l[0]?) h0
            rw [List.eq_nil_of_length_eq_zero hp0] at this; simp [textDollarBACA] at this
          · have := congrArg (fun l ↦ l[1]?) h0
            rw [List.append_assoc, List.getElem?_append_right (by omega)] at this
            simp [hp0, textDollarBACA] at this
        · exfalso
          rw [hp] at hu_eq
          have : u = [3, 1] := by simpa [textDollarBACA] using hu_eq
          subst this
          have hlen_p : p0.length = 0 ∨ p0.length = 1 ∨ p0.length = 2 := by omega
          rcases hlen_p with hp0 | hp0 | hp0
          · have := congrArg (fun l ↦ l[0]?) h0
            rw [List.eq_nil_of_length_eq_zero hp0] at this; simp [textDollarBACA] at this
          · have := congrArg (fun l ↦ l[1]?) h0
            rw [List.append_assoc, List.getElem?_append_right (by omega)] at this
            simp [hp0, textDollarBACA] at this
          · have := congrArg (fun l ↦ l[2]?) h0
            rw [List.append_assoc, List.getElem?_append_right (by omega)] at this
            simp [hp0, textDollarBACA] at this
        · right; rw [hp] at hu_eq; simpa [textDollarBACA] using hu_eq
        · left; rw [hp] at hu_eq; simpa [textDollarBACA] using hu_eq
      · cases u with
        | nil => exact Or.inl rfl
        | cons d u' =>
          exfalso
          have hlen1 : p1.length + (u'.length + 1) + 1 ≤ 5 := by
            have := congrArg List.length h1; simp [textDollarBACA] at this; omega
          have hlen2 : p2.length + (u'.length + 1) + 1 ≤ 5 := by
            have := congrArg List.length h2; simp [textDollarBACA] at this; omega
          have hd1 : textDollarBACA[p1.length]? = some d := by
            rw [← h1, List.append_assoc, List.getElem?_append_right (le_refl _)]
            simp
          have hd2 : textDollarBACA[p2.length]? = some d := by
            rw [← h2, List.append_assoc, List.getElem?_append_right (le_refl _)]
            simp
          have ha1 : textDollarBACA[p1.length + (d :: u').length]? = some a := by
            rw [← h1, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.append_assoc, List.getElem?_append_right (le_refl _)]
            simp
          have hb2 : textDollarBACA[p2.length + (d :: u').length]? = some b := by
            rw [← h2, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.append_assoc, List.getElem?_append_right (le_refl _)]
            simp
          have hp1_c : p1.length = 0 ∨ p1.length = 1 ∨ p1.length = 2 ∨ p1.length = 3 := by omega
          have hp2_c : p2.length = 0 ∨ p2.length = 1 ∨ p2.length = 2 ∨ p2.length = 3 := by omega
          have hp12 : p1.length = p2.length := by
            rcases hp1_c with h1' | h1' | h1' | h1' <;>
              rcases hp2_c with h2' | h2' | h2' | h2' <;>
              (rw [h1'] at hd1 ⊢; rw [h2'] at hd2 ⊢) <;>
              exact absurd (hd1.trans hd2.symm) (by decide)
          rw [hp12] at ha1
          exact hab (Option.some.inj (ha1.symm.trans hb2))
    rcases hu_cases with rfl | rfl
    · fin_cases c
      · exact ⟨⟨0, by decide⟩, by decide, ⟨[], by decide⟩⟩
      · exact ⟨⟨4, by decide⟩, by decide, ⟨[0, 2, 1, 3], by decide⟩⟩
      · exact ⟨⟨1, by decide⟩, by decide, ⟨[0], by decide⟩⟩
      · exact ⟨⟨3, by decide⟩, by decide, ⟨[0, 2, 1], by decide⟩⟩
    · have hc3 : c = 3 := by
        have hlen0 : p0.length ≤ 3 := by
          have := congrArg List.length h0; simp [textDollarBACA] at this; omega
        have hp_c : p0.length = 0 ∨ p0.length = 1 ∨ p0.length = 2 ∨ p0.length = 3 := by omega
        rcases hp_c with hp0 | hp0 | hp0 | hp0
        · have := congrArg (fun l ↦ l[0]?) h0
          rw [List.eq_nil_of_length_eq_zero hp0] at this; simp [textDollarBACA] at this
        · have := congrArg (fun l ↦ l[1]?) h0
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at this
          simp [hp0, textDollarBACA] at this
        · have := congrArg (fun l ↦ l[3]?) h0
          rw [List.append_assoc, List.getElem?_append_right (by omega), hp0] at this
          simpa [textDollarBACA] using this
        · have := congrArg (fun l ↦ l[3]?) h0
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at this
          simp [hp0, textDollarBACA] at this
      subst hc3
      exact ⟨⟨3, by decide⟩, by decide, ⟨[0, 2], by decide⟩⟩
  have hminM : IsMinSuffixient textDollarBACA xsMin.toFinset := by
    rw [lem_def_smallest_suffixient hV hsufM]
    intro x hx y hy hxy
    left
    rw [getElem_bwtRev_bwtPos, getElem_bwtRev_bwtPos]
    have hx' : x ∈ xsMin := List.mem_toFinset.mp hx
    have hy' : y ∈ xsMin := List.mem_toFinset.mp hy
    fin_cases x <;> fin_cases y <;>
      first | exact absurd hx' (by decide) | exact absurd hy' (by decide) |
        exact absurd rfl hxy | decide
  have hnminF : ¬ IsMinSuffixient textDollarBACA xsFull.toFinset := by
    intro hmin
    have hcard := ((isMinSuffixient_iff _ _).mp hmin).2 xsMin.toFinset hsufM
    have h1 : xsFull.toFinset.card = 5 := by decide
    have h2 : xsMin.toFinset.card = 4 := by decide
    omega
  refine ⟨hV, hE, hndM, hndF, hsufM, hminM, hsufF, hnminF,
    (algLinearM_iff hV xsMin).mpr hsufM,
    (algCardinalityM_iff hV hndM hsufM).mpr hminM,
    (algMinSufficiencyM_iff hV hndM).mpr hminM,
    (algLinearM_iff hV xsFull).mpr hsufF,
    ?_, ?_⟩
  · cases h : (algCardinalityM textDollarBACA xsFull).ret
    · rfl
    · exact absurd ((algCardinalityM_iff hV hndF hsufF).mp h) hnminF
  · cases h : (algMinSufficiencyM textDollarBACA xsFull).ret
    · rfl
    · exact absurd ((algMinSufficiencyM_iff hV hndF).mp h) hnminF

/-! ## Public Counterexamples for Source-Paper Discrepancies (`## Formalization Notes`) -/

/-- **Counterexample 1 (`NSV` sentinel, `main.tex:148`)**:
On `$ab` (`textDollarAB`, `n = 3`), `lcpRev = [0, 0, 0]`. Setting the `NSV` fallback sentinel to
`n - 1` (`1`-based `|A|`) instead of `n` (`1`-based `|A| + 1`) violates `i ∈ (PSV[i], NSV[i])` at
the last index `i = n - 1 = 2`, whereas our repaired `nsvRev` gives `nsvRev textDollarAB 2 = 3`
and satisfies `2 ∈ boxRev textDollarAB 2`. -/
theorem counterexample_nsv_sentinel_main_148 :
    IsValidText textDollarAB ∧ EffectiveAlphabet textDollarAB ∧
    (let n := textDollarAB.length
     let nsvLiteralLast : ℤ := (n - 1 : ℕ)
     ¬ ((n - 1 : ℕ) : ℤ) < nsvLiteralLast ∧
     nsvRev textDollarAB (n - 1) = (n : ℤ) ∧
     (n - 1) ∈ boxRev textDollarAB (n - 1)) := by
  refine ⟨isValidText_textDollarAB, effectiveAlphabet_textDollarAB, ?_⟩
  dsimp only
  have hnsv : nsvRev textDollarAB 2 = 3 := by
    rw [nsvRev_eq, lcpRev_textDollarAB]
    exact nsv_eq_length_of_forall (by decide) fun j hj1 hj2 ↦ by
      simp only [List.length_cons, List.length_nil] at hj2; omega
  have hbox : 2 ∈ boxRev textDollarAB 2 := by
    rw [boxRev_eq]
    exact self_mem_box (lcpRev textDollarAB) (by rw [lcpRev_textDollarAB]; decide)
  exact ⟨by decide, hnsv, hbox⟩

/-- **Counterexample 2 (`BWT` wrap-around condition, Appendix A, `main.tex:458`)**:
On `W = textDollarAB.reverse = [2, 1, 0]` (`ba$`), `SA(W) = [2, 1, 0]`. The literal formula in
Appendix A uses condition `i ∈ [2, n]` (`0`-based `1 ≤ i`) instead of `SA[i] > 1` (`0`-based
`SA[i] > 0`). At `i = 0`, `SA[0] = 2 > 0`, so the literal `otherwise` branch returns `W[2] = 0`
instead of the true cyclic predecessor `W[1] = 1 = (bwtRev textDollarAB)[0]`; and at `i = 2`,
`SA[2] = 0`, so `i ≥ 1` triggers the non-wrapping branch even though `SA[2]` has no preceding index
in `[0, n - 1]`. -/
theorem counterexample_bwt_formula_main_458 :
    IsValidText textDollarAB ∧ EffectiveAlphabet textDollarAB ∧
    (saRev textDollarAB)[0]'(by rw [saRev_textDollarAB]; decide) = 2 ∧
    (saRev textDollarAB)[2]'(by rw [saRev_textDollarAB]; decide) = 0 ∧
    textDollarAB.reverse[textDollarAB.reverse.length - 1]'(by decide) ≠
      (bwtRev textDollarAB)[0]'(by rw [bwtRev_textDollarAB]; decide) := by
  refine ⟨isValidText_textDollarAB, effectiveAlphabet_textDollarAB, ?_, ?_, ?_⟩
  · simp only [saRev_textDollarAB]; rfl
  · simp only [saRev_textDollarAB]; rfl
  · simp only [bwtRev_textDollarAB]; simp only [textDollarAB]; decide

/-- **Counterexample 3 (literal `text(i)` and `bwt(s)` formulas, `main.tex:150, 350, 418`)**:
On `$ab` (`textDollarAB`, `n = 3`), `saRev = [2, 1, 0]` and `bwtRev = [1, 2, 0]`.
In `0`-based indexing, the paper's literal formula `text_lit(i) = n - 1 - saRev[i]` (corresponding
to `1`-based `n - SAr[i] + 1`) gives `text_lit(0) = 0` with `T[0] = 0 ≠ 1 = bwtRev[0]`, violating
the prose specification `T[text(i)] = BWTr[i]`. Similarly, `bwt_lit(0) = SAr⁻¹[n - 1 - 0] = 0`
gives `bwtRev[0] = 1 ≠ 0 = T[0]`, whereas the repaired `textPos` and `bwtPos` satisfy
`T[textPos 0] = bwtRev[0]` and `bwtRev[bwtPos 0] = T[0]`. -/
theorem counterexample_text_bwt_formula_main_150 :
    IsValidText textDollarAB ∧ EffectiveAlphabet textDollarAB ∧
    textDollarAB.length - 1 - (saRev textDollarAB)[0]'(by rw [saRev_textDollarAB]; decide) = 0 ∧
    textDollarAB[textDollarAB.length - 1 -
        (saRev textDollarAB)[0]'(by rw [saRev_textDollarAB]; decide)]'(by
      simp only [saRev_textDollarAB]; decide) ≠
      (bwtRev textDollarAB)[0]'(by rw [bwtRev_textDollarAB]; decide) ∧
    (rankArray textDollarAB.length (saRev textDollarAB)).getD (textDollarAB.length - 1) 0 = 0 ∧
    (bwtRev textDollarAB)[0]'(by rw [bwtRev_textDollarAB]; decide) ≠
      textDollarAB[0]'(by decide) ∧
    (textPos textDollarAB ⟨0, by decide⟩).val = 1 ∧
    (bwtPos textDollarAB ⟨0, by decide⟩).val = 2 := by
  have htp0 : (textPos textDollarAB ⟨0, by decide⟩).val = 1 := by
    rw [val_textPos]
    simp only [saRev_textDollarAB]
    rfl
  have hbp0 : (bwtPos textDollarAB ⟨0, by decide⟩).val = 2 := by
    have h := getElem_saRev_bwtPos textDollarAB ⟨0, by decide⟩
    simp only [↓reduceIte, saRev_textDollarAB] at h
    set idx := bwtPos textDollarAB ⟨0, by decide⟩
    have h' : ([2, 1, 0] : List ℕ)[idx.val]'(by exact idx.isLt) = 0 := h
    have hlt : idx.val < 3 := idx.isLt
    have hcases : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by omega
    rcases hcases with hc | hc | hc
    · simp [hc] at h'
    · simp [hc] at h'
    · exact hc
  have hbl0 : (rankArray textDollarAB.length (saRev textDollarAB)).getD
      (textDollarAB.length - 1) 0 = 0 := by
    rw [saRev_textDollarAB]
    have hsz : (rankArray 3 [2, 1, 0]).size = 3 := size_rankArray 3 [2, 1, 0]
    have h1 : (rankArray 3 [2, 1, 0])[2]! = 0 :=
      getElem!_rankArray (n := 3) (sa := [2, 1, 0]) (by decide)
        (fun i hi ↦ by simp at hi; omega) (r := 0) (by decide)
    have hgd : (rankArray 3 [2, 1, 0]).getD 2 0 = (rankArray 3 [2, 1, 0])[2]! := by
      rw [getD_eq_getElem_nw _ _ (by omega), getElem!_pos _ 2 (by omega)]
    change (rankArray 3 [2, 1, 0]).getD 2 0 = 0
    rw [hgd, h1]
  refine ⟨isValidText_textDollarAB, effectiveAlphabet_textDollarAB, ?_, ?_, hbl0, ?_, htp0, hbp0⟩
  · simp only [saRev_textDollarAB]; rfl
  · simp only [saRev_textDollarAB, bwtRev_textDollarAB]; simp only [textDollarAB]; decide
  · simp only [bwtRev_textDollarAB]; simp only [textDollarAB]; decide

/-- **Counterexample 4 (sentinel `x = 1` / `0`-based `x = 0` underflow, `main.tex:184, 208, 247`)**:
On `$aa` (`textDollarAA`, `n = 3`), `bwtRev = [1, 1, 0]` and `lcpRev = [0, 0, 1]`. For the sentinel
position `x = 0` (`1`-based `1`), `bwtPos 0 = 2`, `slpr 2 = 2`, and `lcpRev[slpr (bwtPos 0)] = 1`,
so `x < lcpRev[slpr (bwtPos x)]` (in `1`-based indexing, `x - LCPr[SLPR[bwt(x)]] = 1 - 1 = 0`,
underflowing `[1, n]`). For every non-sentinel position `x > 0`, `lcpRev[slpr (bwtPos x)] ≤ x`
holds unconditionally (`corollary_slpr`). -/
theorem counterexample_sentinel_underflow_main_247 :
    IsValidText textDollarAA ∧ EffectiveAlphabet textDollarAA ∧
    (let x0 : Fin textDollarAA.length := ⟨0, by decide⟩
     (bwtPos textDollarAA x0).val = 2 ∧
     slpr textDollarAA (bwtPos textDollarAA x0).val = 2 ∧
     x0.val < (lcpRev textDollarAA)[slpr textDollarAA (bwtPos textDollarAA x0).val]'(by
       rw [length_lcpRev]; exact slpr_lt_length isValidText_textDollarAA (bwtPos _ _).isLt)) := by
  refine ⟨isValidText_textDollarAA, effectiveAlphabet_textDollarAA, ?_⟩
  let x0 : Fin textDollarAA.length := ⟨0, by decide⟩
  have hbp : (bwtPos textDollarAA x0).val = 2 := by
    have h := getElem_saRev_bwtPos textDollarAA x0
    simp only [x0, ↓reduceIte, saRev_textDollarAA] at h
    set idx := bwtPos textDollarAA x0
    have h' : ([2, 1, 0] : List ℕ)[idx.val]'(by exact idx.isLt) = 0 := h
    have hlt : idx.val < 3 := idx.isLt
    have hcases : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by omega
    rcases hcases with hc | hc | hc
    · simp [hc] at h'
    · simp [hc] at h'
    · exact hc
  have hab : IsABelow textDollarAA x0 0 := by
    refine ⟨by omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩
    · simp [hbp, bwtRev_textDollarAA]
    · have : k = 2 := by omega
      simp [this, hbp]
  have hsb : sbpr textDollarAA 2 = 2 := by
    have h := sbpr_eq_of_isABelow hab
    simp only [hbp, Nat.sub_zero] at h
    rw [h]
    have ⟨h1, h2, _, _⟩ := maxArgmin_spec (lcpRev textDollarAA) (le_refl 2)
    omega
  have hnb : ¬ ∃ b, IsBAbove textDollarAA x0 b := by
    rintro ⟨b, hb⟩; have := hb.add_one_lt; rw [hbp] at this; simp [textDollarAA] at this; omega
  have hsa : sapr textDollarAA 2 = 0 := by
    simpa only [hbp] using sapr_eq_zero_of_not_bAbove hnb
  have hslpr : slpr textDollarAA 2 = 2 := by
    rw [slpr_eq_maxArgmaxPair, hsb, hsa]
    exact maxArgmaxPair_eq_left_of_gt (lcpRev textDollarAA) (by simp [lcpRev_textDollarAA])
  refine ⟨hbp, by rw [hbp, hslpr], ?_⟩
  simp [x0, hbp, hslpr, lcpRev_textDollarAA]

private def maxArgminPair (lcp : Array ℕ) (a b : ℕ) : ℕ :=
  let la := lcp.getD a 0
  let lb := lcp.getD b 0
  if la < lb then a else if lb < la then b else max a b

private def alg1LitSbprGo {α : Type*} [DecidableEq α] (useLcp : Bool) (bwt : Array α)
    (lcp : Array ℕ) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, arr => arr
  | rem + 1, i, arr =>
    let arr' :=
      if hi : i < bwt.size then
        if h0 : 0 < i then
          if bwt[i - 1]'(by omega) ≠ bwt[i]'hi then
            arr.set! i (if useLcp then lcp.getD i 0 else i)
          else
            arr.set! i (maxArgminPair lcp (arr.getD (i - 1) 0) i)
        else arr
      else arr
    alg1LitSbprGo useLcp bwt lcp rem (i + 1) arr'

private def alg1LitSaprGo {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ) :
    ℕ → Array ℕ → Array ℕ
  | 0, arr => arr
  | k' + 1, arr =>
    let arr' :=
      if hk : k' + 1 < bwt.size then
        if bwt[k']'(by omega) ≠ bwt[k' + 1]'hk then
          arr.set! k' (k' + 1)
        else
          arr.set! k' (maxArgminPair lcp (k' + 1) (arr.getD (k' + 1) 0))
      else arr
    alg1LitSaprGo bwt lcp k' arr'

private def alg1Combine (lcp sb sa : Array ℕ) (n : ℕ) : Array ℕ :=
  Array.ofFn fun i : Fin n ↦
    let p := sb.getD i.val 0
    let q := sa.getD i.val 0
    let lp := lcp.getD p 0
    let lq := lcp.getD q 0
    if lp < lq then q else if lq < lp then p else max p q

/-- Literal Algorithm 1 (`main.tex:270–288`) with line 273 writing `SBPR[i] ← LCPr[i]` (`0`-based
indices; initial sentinel `0` corresponding to `1`-based `1`). -/
def alg1LiteralL273 {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ) : Array ℕ :=
  let n := bwt.size
  let sb := alg1LitSbprGo true bwt lcp (n - 1) 1 (Array.replicate n 0)
  let sa := alg1LitSaprGo bwt lcp (n - 1) (Array.replicate n 0)
  alg1Combine lcp sb sa n

/-- **Counterexample 5 (Algorithm 1 line 273, `main.tex:273`)**:
On `$aa` (`textDollarAA`, `bwtRev = [1, 1, 0]`, `lcpRev = [0, 0, 1]`), literal line 273 sets
`SBPR[2] ← LCPr[2] = 1` instead of `2`, causing `SLPR_lit[2] = 1 ≠ 2 = slpr textDollarAA 2`
(with `lcpRev[1] = 0 ≠ 1 = lcpRev[2]`). Our repaired `algSlprM` outputs
`2 = slpr textDollarAA 2`. -/
theorem counterexample_alg1_line273_main_273 :
    IsValidText textDollarAA ∧ EffectiveAlphabet textDollarAA ∧
    (alg1LiteralL273 (bwtRev textDollarAA).toArray
      (lcpRev textDollarAA).toArray).getD 2 0 = 1 ∧
    slpr textDollarAA 2 = 2 ∧
    (algSlprM (bwtRev textDollarAA).toArray
      (lcpRev textDollarAA).toArray).ret.getD 2 0 = 2 := by
  have hslpr2 : slpr textDollarAA 2 = 2 := by
    have ⟨hbp, hsl, _⟩ := counterexample_sentinel_underflow_main_247.2.2
    rwa [hbp] at hsl
  have hlit : (alg1LiteralL273 (bwtRev textDollarAA).toArray
      (lcpRev textDollarAA).toArray).getD 2 0 = 1 := by
    rw [bwtRev_textDollarAA, lcpRev_textDollarAA]
    rfl
  have hrep : (algSlprM (bwtRev textDollarAA).toArray
      (lcpRev textDollarAA).toArray).ret.getD 2 0 = 2 := by
    have hsz : (algSlprM (bwtRev textDollarAA).toArray
        (lcpRev textDollarAA).toArray).ret.size = 3 := by
      rw [size_algSlprM, List.size_toArray, length_bwtRev]; rfl
    rw [getD_eq_getElem_nw _ _ (by omega), getElem_algSlprM textDollarAA (by decide), hslpr2]
  exact ⟨isValidText_textDollarAA, effectiveAlphabet_textDollarAA, hlit, hslpr2, hrep⟩

/-- Algorithm 1 with line 273 repaired (`SBPR[i] ← i`), but keeping the `else` branches at lines
276 and 283 unguarded against overwriting first-run / last-run sentinels (`0` in `0`-based). -/
def alg1Unguarded {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ) : Array ℕ :=
  let n := bwt.size
  let sb := alg1LitSbprGo false bwt lcp (n - 1) 1 (Array.replicate n 0)
  let sa := alg1LitSaprGo bwt lcp (n - 1) (Array.replicate n 0)
  alg1Combine lcp sb sa n

/-- **Counterexample 6 (Algorithm 1 unguarded `else` branches, `main.tex:276, 283`)**:
On `$baca` (`textDollarBACA`, `bwtRev = [2, 3, 0, 1, 1]`, `lcpRev = [0, 0, 1, 0, 0]`), position
`i = 3` (`1`-based `4`) lies in the final `1`-run (`{3, 4}`) and is not `b`-above for any `b`, so
`sbpr 3 = 3`, `sapr 3 = 0`, and `slpr 3 = 3`. Without guarding the `else` branch at line 283,
`SAPR[3]` is overwritten with `max argmin lcp[{4, 0}] = 4`, producing `SLPR_unguarded[3] = 4 ≠ 3`.
Our guarded `algSlprM` returns the exact value `3 = slpr textDollarBACA 3`. -/
theorem counterexample_alg1_unguarded_main_283 :
    IsValidText textDollarBACA ∧ EffectiveAlphabet textDollarBACA ∧
    (alg1Unguarded (bwtRev textDollarBACA).toArray
      (lcpRev textDollarBACA).toArray).getD 3 0 = 4 ∧
    slpr textDollarBACA 3 = 3 ∧
    (algSlprM (bwtRev textDollarBACA).toArray
      (lcpRev textDollarBACA).toArray).ret.getD 3 0 = 3 := by
  let x3 : Fin textDollarBACA.length := textPos textDollarBACA ⟨3, by decide⟩
  have hbp3 : (bwtPos textDollarBACA x3).val = 3 := by simp [x3, bwtPos_textPos]
  have hab3 : IsABelow textDollarBACA x3 0 := by
    refine ⟨by omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩
    · simp [hbp3, bwtRev_textDollarBACA]
    · have : k = 3 := by omega
      simp [this, hbp3]
  have hsb3 : sbpr textDollarBACA 3 = 3 := by
    have h := sbpr_eq_of_isABelow hab3
    simp only [hbp3, Nat.sub_zero] at h
    rw [h]
    have ⟨h1, h2, _, _⟩ := maxArgmin_spec (lcpRev textDollarBACA) (le_refl 3)
    omega
  have hnb3 : ¬ ∃ b, IsBAbove textDollarBACA x3 b := by
    rintro ⟨b, hb⟩
    have hlt := hb.add_one_lt
    rw [hbp3] at hlt
    simp only [textDollarBACA, List.length_cons, List.length_nil] at hlt
    have hb0 : b = 0 := by omega
    subst hb0
    have hne := hb.break_ne
    simp [hbp3, bwtRev_textDollarBACA] at hne
  have hsa3 : sapr textDollarBACA 3 = 0 := by
    simpa only [hbp3] using sapr_eq_zero_of_not_bAbove hnb3
  have hslpr3 : slpr textDollarBACA 3 = 3 := by
    rw [slpr_eq_maxArgmaxPair, hsb3, hsa3]
    exact maxArgmaxPair_eq_max_of_eq (lcpRev textDollarBACA) (by simp [lcpRev_textDollarBACA])
  have hung : (alg1Unguarded (bwtRev textDollarBACA).toArray
      (lcpRev textDollarBACA).toArray).getD 3 0 = 4 := by
    rw [bwtRev_textDollarBACA, lcpRev_textDollarBACA]
    rfl
  have hrep : (algSlprM (bwtRev textDollarBACA).toArray
      (lcpRev textDollarBACA).toArray).ret.getD 3 0 = 3 := by
    have hsz : (algSlprM (bwtRev textDollarBACA).toArray
        (lcpRev textDollarBACA).toArray).ret.size = 5 := by
      rw [size_algSlprM, List.size_toArray, length_bwtRev]; rfl
    rw [getD_eq_getElem_nw _ _ (by omega), getElem_algSlprM textDollarBACA (by decide), hslpr3]
  exact ⟨isValidText_textDollarBACA, effectiveAlphabet_textDollarBACA, hung, hslpr3, hrep⟩

/-- **Counterexample 7 (Algorithm 3 precondition, `main.tex:393, 410`)**:
On `$ab` (`textDollarAB`) with empty set `xs = []` (`S = ∅`), Algorithm 3 (`algCardinalityM`)
vacuously checks zero adjacent bucket pairs and returns `true`, even though `∅` is not suffixient
(and hence not a minimum-cardinality suffixient set). Thus Lemma 6 (`main.tex:393`) holds for
Algorithm 3 under its input precondition `IsSuffixient T S` (`main.tex:410`), while the combined
`algMinSufficiencyM` (Algorithm 2 followed by Algorithm 3) rejects `∅` and solves Problem 2 for
arbitrary `S ⊆ [n]` in `O(n)` time and words. -/
theorem counterexample_alg3_empty_main_393 :
    IsValidText textDollarAB ∧ EffectiveAlphabet textDollarAB ∧
    (algCardinalityM textDollarAB ([] : List (Fin textDollarAB.length))).ret = true ∧
    ¬ IsSuffixient textDollarAB (∅ : Finset (Fin textDollarAB.length)) ∧
    ¬ IsMinSuffixient textDollarAB (∅ : Finset (Fin textDollarAB.length)) ∧
    (algMinSufficiencyM textDollarAB ([] : List (Fin textDollarAB.length))).ret = false := by
  have hV := isValidText_textDollarAB
  have hE := effectiveAlphabet_textDollarAB
  have hnsuf : ¬ IsSuffixient textDollarAB (∅ : Finset (Fin textDollarAB.length)) := by
    intro hsuf
    have h0 := (isSuffixient_iff_run_breaks hV ∅).mp hsuf
    exact Finset.notMem_empty (⟨0, by decide⟩ : Fin textDollarAB.length) h0.1
  have hnmin : ¬ IsMinSuffixient textDollarAB (∅ : Finset (Fin textDollarAB.length)) :=
    fun hmin ↦ hnsuf ((isMinSuffixient_iff _ _).mp hmin).1
  have hcard_true :
      (algCardinalityM textDollarAB ([] : List (Fin textDollarAB.length))).ret = true :=
    algCardinalityM_nil textDollarAB
  have hmin_false :
      (algMinSufficiencyM textDollarAB ([] : List (Fin textDollarAB.length))).ret = false := by
    cases h : (algMinSufficiencyM textDollarAB ([] : List (Fin textDollarAB.length))).ret
    · rfl
    · exact absurd ((algMinSufficiencyM_iff hV List.nodup_nil).mp h) (by simpa using hnmin)
  exact ⟨hV, hE, hcard_true, hnsuf, hnmin, hmin_false⟩

end Papers.arxiv_2506_08225
