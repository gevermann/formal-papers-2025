module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yasuyuki Ihara, "A Unified Column Generation and Elimination Method for Solving Large-Scale Set
Partitioning Problems", arXiv:2503.16652 (v1), https://arxiv.org/abs/2503.16652v1. Original paper
copyright (c) 2025 Yasuyuki Ihara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2503_16652.BoundedDualRMP

/-!
# Column Generation and Elimination Method (`Algorithm 2`)

Formalization under standard Lean axioms of the proposed Column Generation and Elimination
Method from Yasuyuki Ihara, *A Unified Column Generation and
Elimination Method for Solving Large-Scale Set Partitioning Problems* (`arXiv:2503.16652v1`).

## Main declarations

- **Unseen candidate columns `J \ L`, extremal reduced costs `α`, `β`, and selection sets**:
  `colGenEliUnseen`, `colGenEliUnseen_def`, `mem_colGenEliUnseen_iff`,
  `colGenEliUnseen_eq_empty_iff`, `colGenEliUnseen_nonempty_iff`,
  `colGenEliAlpha`, `colGenEliAlpha_le_of_notMem`, `exists_notMem_reducedCost_eq_colGenEliAlpha`,
  `colGenEliBeta`, `le_colGenEliBeta_of_mem`, `exists_mem_reducedCost_eq_colGenEliBeta`,
  `colGenEliGenCand`, `notMem_of_mem_colGenEliGenCand`, `disjoint_colGenEliGenCand`,
  `mem_colGenEliGenCand_iff_eq_colGenEliAlpha`, `colGenEliGenCand_eq_empty_iff`,
  `colGenEliGenCand_eq_empty_iff_colGenEliAlpha`,
  `colGenEliEliCand`, `colGenEliEliCand_subset`, `mem_colGenEliEliCand_iff_eq_colGenEliBeta`,
  `colGenEliEliCand_eq_empty_iff`, `colGenEliEliCand_eq_empty_iff_colGenEliBeta`,
  `isDRMP2Optimal_sdiff_colGenEliEliCand`, `drmp2OptVal_sdiff_colGenEliEliCand_eq`.
- **State update `(K, L)`, history invariant `K ⊆ L`, and termination potential**:
  `colGenEliUpdate`, `colGenEliUpdate_subset`, `subset_colGenEliUpdate_history`,
  `disjoint_colGenEliUpdate_eliminated`, `colGenEliPotential`, `colGenEliPotential_update_lt`.
- **Execution steps, termination, traces, Step 3 restoration, and Step 4 0-1 IP bounds**:
  `IsColGenEliStep`, `IsColGenEliTerminal`, `IsColGenEliTrace`,
  `IsColGenEliTrace.subset_history`, `IsColGenEliTrace.init_subset_history`,
  `IsColGenEliTrace.iter_bound`, `colGenEliStep3Cols`, `subset_colGenEliStep3Cols_right`,
  `IsColGenEliTrace.exists_isRestrictedSPPOptimal`,
  `IsColGenEliTrace.isSPPFeasible_extendByZero`,
  `IsColGenEliTrace.sppOptVal_le_restrictedSPPOptVal`,
  `IsColGenEliTrace.restrictedSPPOptVal_le_init`.
- **Canonical total solver and `Fin 2 × Fin 3` benchmark witnesses**:
  `colGenEliLoop`, `colGenEliFinalCols`, `colGenEliHistoryCols`, `colGenEliIterCount`,
  `colGenEliTraceSeq`, `exists_isColGenEliTrace`, `colGenEliIterCount_le`, `colGenEliSolve`,
  `isSPPFeasible_colGenEliSolve`, `dotProduct_colGenEliSolve_eq_restrictedSPPOptVal`,
  `sppOptVal_le_dotProduct_colGenEliSolve`, `dotProduct_colGenEliSolve_le_init`,
  `exists_isColGenEliTrace_genAndEli_fin2`, `exists_not_isColGenEliTerminal_fin2`.

## Source correspondence

Corresponds to Section 3 (`CGD_SPP_main.tex`, lines 164–234) of
`arXiv:2503.16652v1`:
- `\label{alg:ColGenEli}` Step 1: initialization `K ← K_ini`, `L ← K_ini` with
  `K_ini = binarySupport z`.
- `\label{alg:ColGenEli}` Steps 2a–2c: solving `DRMP2` on `K`, computing `α = min_{j ∈ J \ L}
  \widehat{c}_j`
  (`colGenEliAlpha`) and `β = max_{j ∈ K} \widehat{c}_j` (`colGenEliBeta`), forming
  `K_gen = {j ∈ J \ L | \widehat{c}_j = α ∧ \widehat{c}_j ≤ 0}` (`colGenEliGenCand`) and
  `K_eli = {j ∈ K | \widehat{c}_j = β ∧ \widehat{c}_j ≥ 1}` (`colGenEliEliCand`), and terminating
  when `K_gen = ∅ ∧ K_eli = ∅`.
- `\label{alg:ColGenEli}` Step 2d: state transition `K ← (K ∪ K_gen) \ K_eli`, `L ← L ∪ K_gen`
  (`colGenEliUpdate`), preserving `K ⊆ L` (`IsColGenEliTrace.subset_history`), preventing
  re-generation of eliminated columns (`disjoint_colGenEliUpdate_eliminated`), and guaranteeing
  termination within `2 |J| - |K_ini|` iterations (`IsColGenEliTrace.iter_bound`).
- `\label{alg:ColGenEli}` Steps 3–4: restoring `K ← K ∪ K_ini` (`colGenEliStep3Cols`) and solving
  the restricted 0-1 Set Partitioning Problem (`colGenEliSolve`,
  `isSPPFeasible_colGenEliSolve`, `dotProduct_colGenEliSolve_le_init`).

## Formalization Notes

- **Boundary cases `L = J` and `K = ∅` in Step 2b**: In `\label{alg:ColGenEli}`, Step 2b defines
  `α := min {\widehat{c}_j | j ∈ J \ L}` and `β := max {\widehat{c}_j | j ∈ K}` unconditionally
  before Step 2c handles `L = J` (and implicitly `K = ∅`). Here `colGenEliAlpha` and
  `colGenEliBeta` take explicit nonemptiness witnesses `h : (colGenEliUnseen L).Nonempty` and
  `h : K.Nonempty`, while `colGenEliGenCand` and `colGenEliEliCand` are total on all `L, K` and
  proved equivalent to the `α`/`β` formulas whenever the respective domains are nonempty.
- **Nondeterministic `DRMP2` optimum selection**: Step 2a selects an `\mathrm{argmax}` solution
  `\widehat{y}` of `\label{DRMP2}`, which need not be unique. All invariants, termination bounds,
  and Step 3–4 feasibility/objective guarantees are proved universally across every valid execution
  trace (`IsColGenEliTrace`), alongside a canonical total solver (`colGenEliSolve`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_16652

open Optimization

/-! ### Unseen columns `J \ L`, extremal reduced costs `α`, `β`, and candidate sets -/

section GenerationCandidates

variable {I J : Type*} [Fintype J]

/-- Unseen column set `J \ L` of columns not yet recorded in the history set `L : Finset J`. -/
noncomputable def colGenEliUnseen (L : Finset J) : Finset J :=
  @Finset.filter J (fun j ↦ j ∉ L) (Classical.decPred _) Finset.univ

lemma colGenEliUnseen_def (L : Finset J) :
    colGenEliUnseen L = @Finset.filter J (fun j ↦ j ∉ L) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_colGenEliUnseen_iff {L : Finset J} {j : J} :
    j ∈ colGenEliUnseen L ↔ j ∉ L := by
  simp [colGenEliUnseen]

/-- `colGenEliUnseen L` is empty if and only if `L = Finset.univ`. -/
theorem colGenEliUnseen_eq_empty_iff {L : Finset J} :
    colGenEliUnseen L = ∅ ↔ L = Finset.univ := by
  rw [Finset.eq_empty_iff_forall_notMem, Finset.eq_univ_iff_forall]
  simp

/-- `colGenEliUnseen L` is nonempty if and only if some column lies outside `L`. -/
theorem colGenEliUnseen_nonempty_iff {L : Finset J} :
    (colGenEliUnseen L).Nonempty ↔ ∃ j : J, j ∉ L := by
  simp [Finset.Nonempty]

variable [Fintype I]

/-- Minimum reduced cost `α := min {reducedCost A c y j | j ∈ J \ L}`, defined
whenever `colGenEliUnseen L` is nonempty. -/
noncomputable def colGenEliAlpha (A : Matrix I J ℝ) (c : J → ℝ) (L : Finset J) (y : I → ℝ)
    (h : (colGenEliUnseen L).Nonempty) : ℝ :=
  (colGenEliUnseen L).inf' h (reducedCost A c y)

/-- `colGenEliAlpha` bounds below `reducedCost A c y j` for every `j ∉ L`. -/
theorem colGenEliAlpha_le_of_notMem {A : Matrix I J ℝ} {c : J → ℝ} {L : Finset J} {y : I → ℝ}
    (h : (colGenEliUnseen L).Nonempty) {j : J} (hj : j ∉ L) :
    colGenEliAlpha A c L y h ≤ reducedCost A c y j :=
  Finset.inf'_le _ (mem_colGenEliUnseen_iff.mpr hj)

/-- Whenever `colGenEliUnseen L` is nonempty, some column `j ∉ L` attains `colGenEliAlpha`. -/
theorem exists_notMem_reducedCost_eq_colGenEliAlpha {A : Matrix I J ℝ} {c : J → ℝ} {L : Finset J}
    {y : I → ℝ} (h : (colGenEliUnseen L).Nonempty) :
    ∃ j ∉ L, reducedCost A c y j = colGenEliAlpha A c L y h := by
  obtain ⟨j, hjMem, hjEq⟩ := Finset.exists_mem_eq_inf' h (reducedCost A c y)
  exact ⟨j, mem_colGenEliUnseen_iff.mp hjMem, hjEq.symm⟩

/-- Candidate generation set `K_gen := {j ∈ J \ L | \widehat{c}_j = α ∧ \widehat{c}_j ≤ 0}`. -/
noncomputable def colGenEliGenCand (A : Matrix I J ℝ) (c : J → ℝ) (L : Finset J) (y : I → ℝ) :
    Finset J :=
  @Finset.filter J
    (fun j ↦ (∀ j' ∈ colGenEliUnseen L, reducedCost A c y j ≤ reducedCost A c y j') ∧
      reducedCost A c y j ≤ 0)
    (Classical.decPred _) (colGenEliUnseen L)

lemma colGenEliGenCand_def (A : Matrix I J ℝ) (c : J → ℝ) (L : Finset J) (y : I → ℝ) :
    colGenEliGenCand A c L y =
      @Finset.filter J
        (fun j ↦ (∀ j' ∈ colGenEliUnseen L, reducedCost A c y j ≤ reducedCost A c y j') ∧
          reducedCost A c y j ≤ 0)
        (Classical.decPred _) (colGenEliUnseen L) := rfl

@[simp, grind =]
lemma mem_colGenEliGenCand_iff {A : Matrix I J ℝ} {c : J → ℝ} {L : Finset J} {y : I → ℝ}
    {j : J} :
    j ∈ colGenEliGenCand A c L y ↔
      j ∉ L ∧ (∀ j' ∉ L, reducedCost A c y j ≤ reducedCost A c y j') ∧
        reducedCost A c y j ≤ 0 := by
  simp only [colGenEliGenCand_def, Finset.mem_filter, mem_colGenEliUnseen_iff]

/-- Every generated candidate column lies outside `L`. -/
theorem notMem_of_mem_colGenEliGenCand {A : Matrix I J ℝ} {c : J → ℝ} {L : Finset J} {y : I → ℝ}
    {j : J} (hj : j ∈ colGenEliGenCand A c L y) : j ∉ L :=
  (mem_colGenEliGenCand_iff.mp hj).1

/-- `L` and `colGenEliGenCand A c L y` are disjoint. -/
theorem disjoint_colGenEliGenCand (A : Matrix I J ℝ) (c : J → ℝ) (L : Finset J) (y : I → ℝ) :
    Disjoint L (colGenEliGenCand A c L y) :=
  Finset.disjoint_left.mpr fun _ hjL hjCand ↦ notMem_of_mem_colGenEliGenCand hjCand hjL

/-- Equivalence with the `α`-formulation whenever `colGenEliUnseen L` is
nonempty. -/
theorem mem_colGenEliGenCand_iff_eq_colGenEliAlpha {A : Matrix I J ℝ} {c : J → ℝ} {L : Finset J}
    {y : I → ℝ} (h : (colGenEliUnseen L).Nonempty) {j : J} :
    j ∈ colGenEliGenCand A c L y ↔
      j ∉ L ∧ reducedCost A c y j = colGenEliAlpha A c L y h ∧ reducedCost A c y j ≤ 0 := by
  rw [mem_colGenEliGenCand_iff]
  refine and_congr_right fun hjL ↦ and_congr_left fun _ ↦ ?_
  refine ⟨fun hMin ↦ le_antisymm ?_ (colGenEliAlpha_le_of_notMem h hjL), fun hEq j' hj' ↦ ?_⟩
  · obtain ⟨j₀, hj₀L, hj₀Eq⟩ := exists_notMem_reducedCost_eq_colGenEliAlpha (A := A) (c := c)
      (y := y) h
    rw [← hj₀Eq]
    exact hMin j₀ hj₀L
  · rw [hEq]
    exact colGenEliAlpha_le_of_notMem h hj'

/-- `colGenEliGenCand A c L y = ∅` if and only if every unseen column `j ∉ L` has strictly
positive reduced cost. -/
theorem colGenEliGenCand_eq_empty_iff {A : Matrix I J ℝ} {c : J → ℝ} {L : Finset J} {y : I → ℝ} :
    colGenEliGenCand A c L y = ∅ ↔ ∀ j ∉ L, 0 < reducedCost A c y j := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun hEmpty j hjL ↦ ?_, fun hPos j hjCand ↦ ?_⟩
  · by_contra hLe
    push Not at hLe
    obtain ⟨j₀, hj₀L, hj₀Eq⟩ := exists_notMem_reducedCost_eq_colGenEliAlpha (A := A) (c := c)
      (y := y) ⟨j, mem_colGenEliUnseen_iff.mpr hjL⟩
    have hGeAlpha := colGenEliAlpha_le_of_notMem (A := A) (c := c) (y := y)
      ⟨j, mem_colGenEliUnseen_iff.mpr hjL⟩ hjL
    have hj₀Cand : j₀ ∈ colGenEliGenCand A c L y :=
      (mem_colGenEliGenCand_iff_eq_colGenEliAlpha ⟨j, mem_colGenEliUnseen_iff.mpr hjL⟩).mpr
        ⟨hj₀L, hj₀Eq, by linarith⟩
    exact hEmpty j₀ hj₀Cand
  · obtain ⟨hjL, -, hjLe⟩ := mem_colGenEliGenCand_iff.mp hjCand
    linarith [hPos j hjL]

/-- Termination criterion for `K_gen` in Step 2c of `\label{alg:ColGenEli}`: `colGenEliGenCand`
is empty if and only if `L = Finset.univ` or `0 < colGenEliAlpha`. -/
theorem colGenEliGenCand_eq_empty_iff_colGenEliAlpha {A : Matrix I J ℝ} {c : J → ℝ}
    {L : Finset J} {y : I → ℝ} :
    colGenEliGenCand A c L y = ∅ ↔
      L = Finset.univ ∨ ∃ h : (colGenEliUnseen L).Nonempty, 0 < colGenEliAlpha A c L y h := by
  rw [colGenEliGenCand_eq_empty_iff]
  by_cases hNe : (colGenEliUnseen L).Nonempty
  · have hNotUniv : L ≠ Finset.univ := by
      intro hU
      have hEmp : colGenEliUnseen L = ∅ := colGenEliUnseen_eq_empty_iff.mpr hU
      rw [hEmp] at hNe
      simp at hNe
    refine ⟨fun hPos ↦ Or.inr ⟨hNe, ?_⟩, ?_⟩
    · obtain ⟨j₀, hj₀L, hj₀Eq⟩ := exists_notMem_reducedCost_eq_colGenEliAlpha (A := A) (c := c)
        (y := y) hNe
      rw [← hj₀Eq]
      exact hPos j₀ hj₀L
    · rintro (hU | ⟨_, hPos⟩)
      · exact False.elim (hNotUniv hU)
      · intro j hjL
        exact lt_of_lt_of_le hPos (colGenEliAlpha_le_of_notMem hNe hjL)
  · rw [Finset.not_nonempty_iff_eq_empty, colGenEliUnseen_eq_empty_iff] at hNe
    subst hNe
    simp

end GenerationCandidates

section EliminationCandidates

variable {I J : Type*} [Fintype I]

/-- Maximum reduced cost `β := max {reducedCost A c y j | j ∈ K}`, defined
whenever `K` is nonempty. -/
noncomputable def colGenEliBeta (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ)
    (h : K.Nonempty) : ℝ :=
  K.sup' h (reducedCost A c y)

/-- `colGenEliBeta` bounds above `reducedCost A c y j` for every `j ∈ K`. -/
theorem le_colGenEliBeta_of_mem {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ}
    (h : K.Nonempty) {j : J} (hj : j ∈ K) :
    reducedCost A c y j ≤ colGenEliBeta A c K y h :=
  Finset.le_sup' (reducedCost A c y) hj

/-- Whenever `K` is nonempty, some column `j ∈ K` attains `colGenEliBeta`. -/
theorem exists_mem_reducedCost_eq_colGenEliBeta {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} (h : K.Nonempty) :
    ∃ j ∈ K, reducedCost A c y j = colGenEliBeta A c K y h := by
  obtain ⟨j, hjMem, hjEq⟩ := Finset.exists_mem_eq_sup' h (reducedCost A c y)
  exact ⟨j, hjMem, hjEq.symm⟩

/-- Candidate elimination set `K_eli := {j ∈ K | \widehat{c}_j = β ∧ \widehat{c}_j ≥ 1}`. -/
noncomputable def colGenEliEliCand (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ) :
    Finset J :=
  @Finset.filter J
    (fun j ↦ (∀ j' ∈ K, reducedCost A c y j' ≤ reducedCost A c y j) ∧
      1 ≤ reducedCost A c y j)
    (Classical.decPred _) K

lemma colGenEliEliCand_def (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ) :
    colGenEliEliCand A c K y =
      @Finset.filter J
        (fun j ↦ (∀ j' ∈ K, reducedCost A c y j' ≤ reducedCost A c y j) ∧
          1 ≤ reducedCost A c y j)
        (Classical.decPred _) K := rfl

@[simp, grind =]
lemma mem_colGenEliEliCand_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ}
    {j : J} :
    j ∈ colGenEliEliCand A c K y ↔
      j ∈ K ∧ (∀ j' ∈ K, reducedCost A c y j' ≤ reducedCost A c y j) ∧
        1 ≤ reducedCost A c y j := by
  simp [colGenEliEliCand]

/-- Every elimination candidate belongs to `K`. -/
theorem colGenEliEliCand_subset (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ) :
    colGenEliEliCand A c K y ⊆ K :=
  fun _ hj ↦ (mem_colGenEliEliCand_iff.mp hj).1

/-- Equivalence with the `β`-formulation whenever `K` is nonempty. -/
theorem mem_colGenEliEliCand_iff_eq_colGenEliBeta {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} (h : K.Nonempty) {j : J} :
    j ∈ colGenEliEliCand A c K y ↔
      j ∈ K ∧ reducedCost A c y j = colGenEliBeta A c K y h ∧ 1 ≤ reducedCost A c y j := by
  rw [mem_colGenEliEliCand_iff]
  refine and_congr_right fun hjK ↦ and_congr_left fun _ ↦ ?_
  refine ⟨fun hMax ↦ le_antisymm (le_colGenEliBeta_of_mem h hjK) ?_, fun hEq j' hj' ↦ ?_⟩
  · obtain ⟨j₀, hj₀K, hj₀Eq⟩ := exists_mem_reducedCost_eq_colGenEliBeta (A := A) (c := c) (y := y) h
    rw [← hj₀Eq]
    exact hMax j₀ hj₀K
  · rw [hEq]
    exact le_colGenEliBeta_of_mem h hj'

/-- `colGenEliEliCand A c K y = ∅` if and only if every column `j ∈ K` satisfies
`reducedCost A c y j < 1`. -/
theorem colGenEliEliCand_eq_empty_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ} :
    colGenEliEliCand A c K y = ∅ ↔ ∀ j ∈ K, reducedCost A c y j < 1 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun hEmpty j hjK ↦ ?_, fun hLt j hjCand ↦ ?_⟩
  · by_contra hGe
    push Not at hGe
    obtain ⟨j₀, hj₀K, hj₀Eq⟩ := exists_mem_reducedCost_eq_colGenEliBeta (A := A) (c := c) (y := y)
      ⟨j, hjK⟩
    have hLeBeta := le_colGenEliBeta_of_mem (A := A) (c := c) (y := y) ⟨j, hjK⟩ hjK
    have hj₀Cand : j₀ ∈ colGenEliEliCand A c K y :=
      (mem_colGenEliEliCand_iff_eq_colGenEliBeta ⟨j, hjK⟩).mpr
        ⟨hj₀K, hj₀Eq, by linarith⟩
    exact hEmpty j₀ hj₀Cand
  · obtain ⟨hjK, -, hjGe⟩ := mem_colGenEliEliCand_iff.mp hjCand
    linarith [hLt j hjK]

/-- Termination criterion for `K_eli` in Step 2c of `\label{alg:ColGenEli}`: `colGenEliEliCand`
is empty if and only if `K = ∅` or `colGenEliBeta < 1`. -/
theorem colGenEliEliCand_eq_empty_iff_colGenEliBeta {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} :
    colGenEliEliCand A c K y = ∅ ↔
      K = ∅ ∨ ∃ h : K.Nonempty, colGenEliBeta A c K y h < 1 := by
  rw [colGenEliEliCand_eq_empty_iff]
  by_cases hNe : K.Nonempty
  · have hNotEmpty : K ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hNe
    refine ⟨fun hLt ↦ Or.inr ⟨hNe, ?_⟩, ?_⟩
    · obtain ⟨j₀, hj₀K, hj₀Eq⟩ := exists_mem_reducedCost_eq_colGenEliBeta (A := A) (c := c) (y := y)
        hNe
      rw [← hj₀Eq]
      exact hLt j₀ hj₀K
    · rintro (hE | ⟨_, hLt⟩)
      · exact False.elim (hNotEmpty hE)
      · intro j hjK
        exact lt_of_le_of_lt (le_colGenEliBeta_of_mem hNe hjK) hLt
  · rw [Finset.not_nonempty_iff_eq_empty] at hNe
    subst hNe
    simp

/-- Removing `colGenEliEliCand A c K y` preserves `DRMP2` optimality of `y` whenever `0 ≤ c j` for
all `j ∈ K`. -/
theorem isDRMP2Optimal_sdiff_colGenEliEliCand [DecidableEq J] {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hc : ∀ j ∈ K, 0 ≤ c j) (hy : IsDRMP2Optimal A c K y) :
    IsDRMP2Optimal A c (K \ colGenEliEliCand A c K y) y :=
  isDRMP2Optimal_sdiff_of_one_le_reducedCost hc hy fun _ hj ↦
    (mem_colGenEliEliCand_iff.mp hj).2.2

/-- Removing `colGenEliEliCand A c K y` preserves `drmp2OptVal A c K` whenever `0 ≤ c j` for all
`j ∈ K`. -/
theorem drmp2OptVal_sdiff_colGenEliEliCand_eq [DecidableEq J] {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hc : ∀ j ∈ K, 0 ≤ c j) (hy : IsDRMP2Optimal A c K y) :
    drmp2OptVal A c (K \ colGenEliEliCand A c K y) = drmp2OptVal A c K :=
  drmp2OptVal_sdiff_eq_of_one_le_reducedCost hc hy fun _ hj ↦
    (mem_colGenEliEliCand_iff.mp hj).2.2

end EliminationCandidates

/-! ### Step 2d state update `(K, L)`, history invariants, and termination potential -/

section StateUpdate

section UpdateOps

variable {J : Type*} [DecidableEq J]

/-- Step 2d state update of `\label{alg:ColGenEli}`:
`K ← (K ∪ K_gen) \ K_eli` and `L ← L ∪ K_gen`. -/
def colGenEliUpdate (K L Kgen Keli : Finset J) : Finset J × Finset J :=
  ((K ∪ Kgen) \ Keli, L ∪ Kgen)

lemma colGenEliUpdate_def (K L Kgen Keli : Finset J) :
    colGenEliUpdate K L Kgen Keli = ((K ∪ Kgen) \ Keli, L ∪ Kgen) := rfl

@[simp, grind =]
lemma colGenEliUpdate_fst (K L Kgen Keli : Finset J) :
    (colGenEliUpdate K L Kgen Keli).1 = (K ∪ Kgen) \ Keli := rfl

@[simp, grind =]
lemma colGenEliUpdate_snd (K L Kgen Keli : Finset J) :
    (colGenEliUpdate K L Kgen Keli).2 = L ∪ Kgen := rfl

/-- Step 2d preserves the inclusion `K ⊆ L` between active columns and history columns. -/
theorem colGenEliUpdate_subset {K L Kgen Keli : Finset J} (hSub : K ⊆ L) :
    (colGenEliUpdate K L Kgen Keli).1 ⊆ (colGenEliUpdate K L Kgen Keli).2 := by
  intro j hj
  rw [colGenEliUpdate_fst, Finset.mem_sdiff, Finset.mem_union] at hj
  rw [colGenEliUpdate_snd, Finset.mem_union]
  rcases hj.1 with hjK | hjGen
  · exact Or.inl (hSub hjK)
  · exact Or.inr hjGen

/-- Step 2d monotonically enlarges the history column set `L`. -/
theorem subset_colGenEliUpdate_history (K L Kgen Keli : Finset J) :
    L ⊆ (colGenEliUpdate K L Kgen Keli).2 :=
  Finset.subset_union_left

/-- Previously eliminated columns `L \ K` never re-enter the active column set under
`colGenEliUpdate` whenever `Disjoint L Kgen`. -/
theorem disjoint_colGenEliUpdate_eliminated {K L Kgen Keli : Finset J}
    (hDisj : Disjoint L Kgen) :
    Disjoint (colGenEliUpdate K L Kgen Keli).1 (L \ K) := by
  rw [Finset.disjoint_left]
  intro j hjNew hjElim
  rw [colGenEliUpdate_fst, Finset.mem_sdiff, Finset.mem_union] at hjNew
  rw [Finset.mem_sdiff] at hjElim
  rcases hjNew.1 with hjK | hjGen
  · exact hjElim.2 hjK
  · exact Finset.disjoint_left.mp hDisj hjElim.1 hjGen

end UpdateOps

section Potential

variable {J : Type*} [Fintype J]

/-- Lexicographic termination potential `(Fintype.card J + 1) * (Fintype.card J - L.card) + K.card`
for `\label{alg:ColGenEli}`. -/
def colGenEliPotential (K L : Finset J) : ℕ :=
  (Fintype.card J + 1) * (Fintype.card J - L.card) + K.card

lemma colGenEliPotential_def (K L : Finset J) :
    colGenEliPotential K L = (Fintype.card J + 1) * (Fintype.card J - L.card) + K.card := rfl

/-- Any non-terminal Step 2d update strictly decreases `colGenEliPotential`. -/
theorem colGenEliPotential_update_lt [DecidableEq J] {K L Kgen Keli : Finset J}
    (hDisj : Disjoint L Kgen) (hEliSub : Keli ⊆ K)
    (hProgress : Kgen.Nonempty ∨ Keli.Nonempty) :
    colGenEliPotential (colGenEliUpdate K L Kgen Keli).1
      (colGenEliUpdate K L Kgen Keli).2 < colGenEliPotential K L := by
  simp only [colGenEliPotential_def, colGenEliUpdate_fst, colGenEliUpdate_snd]
  have hLCard : (L ∪ Kgen).card = L.card + Kgen.card := Finset.card_union_of_disjoint hDisj
  have hLUniv : (L ∪ Kgen).card ≤ Fintype.card J := Finset.card_le_univ _
  have hKNewLe : ((K ∪ Kgen) \ Keli).card ≤ K.card + Kgen.card :=
    (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_union_le K Kgen)
  rcases hProgress with hGenNe | hEliNe
  · have hGenPos : 1 ≤ Kgen.card := Finset.card_pos.mpr hGenNe
    have hKNewUniv : ((K ∪ Kgen) \ Keli).card ≤ Fintype.card J := Finset.card_le_univ _
    have hKUniv : K.card ≤ Fintype.card J := Finset.card_le_univ _
    have hSub : Fintype.card J - (L ∪ Kgen).card + 1 ≤ Fintype.card J - L.card := by omega
    nlinarith
  · by_cases hGenNe : Kgen.Nonempty
    · have hGenPos : 1 ≤ Kgen.card := Finset.card_pos.mpr hGenNe
      have hKNewUniv : ((K ∪ Kgen) \ Keli).card ≤ Fintype.card J := Finset.card_le_univ _
      have hKUniv : K.card ≤ Fintype.card J := Finset.card_le_univ _
      have hSub : Fintype.card J - (L ∪ Kgen).card + 1 ≤ Fintype.card J - L.card := by omega
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hGenNe
      subst hGenNe
      simp only [Finset.union_empty]
      have hEliPos : 1 ≤ Keli.card := Finset.card_pos.mpr hEliNe
      have hEliLe : Keli.card ≤ K.card := Finset.card_le_card hEliSub
      rw [Finset.card_sdiff_of_subset hEliSub]
      omega

end Potential

end StateUpdate

/-! ### Execution traces, iteration bound, Step 3 restoration, and Step 4 0-1 IP bounds -/

section TraceAndBounds

section StepAndTerminal

variable {I J : Type*} [Fintype I]

/-- Single valid iteration (Steps 2a–2d) of Algorithm 2: there exists a
`DRMP2`-optimal dual vector `y` on `s.1` with at least one non-empty candidate set `K_gen` or
`K_eli` updating `s` to `s'`. -/
def IsColGenEliStep [Fintype J] [DecidableEq J] (A : Matrix I J ℝ) (c : J → ℝ)
    (s s' : Finset J × Finset J) : Prop :=
  ∃ y : I → ℝ, IsDRMP2Optimal A c s.1 y ∧
    ((colGenEliGenCand A c s.2 y).Nonempty ∨ (colGenEliEliCand A c s.1 y).Nonempty) ∧
    s' = colGenEliUpdate s.1 s.2 (colGenEliGenCand A c s.2 y) (colGenEliEliCand A c s.1 y)

lemma isColGenEliStep_def [Fintype J] [DecidableEq J] (A : Matrix I J ℝ) (c : J → ℝ)
    (s s' : Finset J × Finset J) :
    IsColGenEliStep A c s s' =
      (∃ y : I → ℝ, IsDRMP2Optimal A c s.1 y ∧
        ((colGenEliGenCand A c s.2 y).Nonempty ∨ (colGenEliEliCand A c s.1 y).Nonempty) ∧
        s' = colGenEliUpdate s.1 s.2 (colGenEliGenCand A c s.2 y) (colGenEliEliCand A c s.1 y)) :=
  rfl

@[simp, grind =]
lemma isColGenEliStep_iff [Fintype J] [DecidableEq J] {A : Matrix I J ℝ} {c : J → ℝ}
    {s s' : Finset J × Finset J} :
    IsColGenEliStep A c s s' ↔
      ∃ y : I → ℝ, IsDRMP2Optimal A c s.1 y ∧
        ((colGenEliGenCand A c s.2 y).Nonempty ∨ (colGenEliEliCand A c s.1 y).Nonempty) ∧
        s' = colGenEliUpdate s.1 s.2 (colGenEliGenCand A c s.2 y) (colGenEliEliCand A c s.1 y) :=
  Iff.rfl

/-- Termination predicate (Step 2c) of Algorithm 2: some
`DRMP2`-optimal dual vector `y` on `s.1` yields both `K_gen = ∅` and `K_eli = ∅`. -/
def IsColGenEliTerminal [Fintype J] (A : Matrix I J ℝ) (c : J → ℝ)
    (s : Finset J × Finset J) : Prop :=
  ∃ y : I → ℝ, IsDRMP2Optimal A c s.1 y ∧
    colGenEliGenCand A c s.2 y = ∅ ∧ colGenEliEliCand A c s.1 y = ∅

lemma isColGenEliTerminal_def [Fintype J] (A : Matrix I J ℝ) (c : J → ℝ)
    (s : Finset J × Finset J) :
    IsColGenEliTerminal A c s =
      (∃ y : I → ℝ, IsDRMP2Optimal A c s.1 y ∧
        colGenEliGenCand A c s.2 y = ∅ ∧ colGenEliEliCand A c s.1 y = ∅) := rfl

@[simp, grind =]
lemma isColGenEliTerminal_iff [Fintype J] {A : Matrix I J ℝ} {c : J → ℝ}
    {s : Finset J × Finset J} :
    IsColGenEliTerminal A c s ↔
      ∃ y : I → ℝ, IsDRMP2Optimal A c s.1 y ∧
        colGenEliGenCand A c s.2 y = ∅ ∧ colGenEliEliCand A c s.1 y = ∅ := Iff.rfl

end StepAndTerminal

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Complete `T`-step execution trace of Algorithm 2 initialized at
`(K_ini, K_ini)` with `K_ini = binarySupport z`. -/
def IsColGenEliTrace (A : Matrix I J ℝ) (c z : J → ℝ) (T : ℕ)
    (seq : ℕ → Finset J × Finset J) : Prop :=
  seq 0 = (binarySupport z, binarySupport z) ∧
    (∀ t < T, IsColGenEliStep A c (seq t) (seq (t + 1))) ∧
    IsColGenEliTerminal A c (seq T)

lemma isColGenEliTrace_def (A : Matrix I J ℝ) (c z : J → ℝ) (T : ℕ)
    (seq : ℕ → Finset J × Finset J) :
    IsColGenEliTrace A c z T seq =
      (seq 0 = (binarySupport z, binarySupport z) ∧
        (∀ t < T, IsColGenEliStep A c (seq t) (seq (t + 1))) ∧
        IsColGenEliTerminal A c (seq T)) := rfl

@[simp, grind =]
lemma isColGenEliTrace_iff {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J × Finset J} :
    IsColGenEliTrace A c z T seq ↔
      seq 0 = (binarySupport z, binarySupport z) ∧
        (∀ t < T, IsColGenEliStep A c (seq t) (seq (t + 1))) ∧
        IsColGenEliTerminal A c (seq T) := Iff.rfl

/-- Initial state equality `seq 0 = (binarySupport z, binarySupport z)`. -/
theorem IsColGenEliTrace.zero_eq {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J × Finset J} (hTr : IsColGenEliTrace A c z T seq) :
    seq 0 = (binarySupport z, binarySupport z) := hTr.1

/-- Single-step transition along an `IsColGenEliTrace`. -/
theorem IsColGenEliTrace.step {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J × Finset J} (hTr : IsColGenEliTrace A c z T seq) {t : ℕ} (ht : t < T) :
    IsColGenEliStep A c (seq t) (seq (t + 1)) := hTr.2.1 t ht

/-- Terminal condition at `seq T` along an `IsColGenEliTrace`. -/
theorem IsColGenEliTrace.terminal {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J × Finset J} (hTr : IsColGenEliTrace A c z T seq) :
    IsColGenEliTerminal A c (seq T) := hTr.2.2

/-- Active-in-history invariant `(seq t).1 ⊆ (seq t).2` (`K_t ⊆ L_t`) for all `t ≤ T`. -/
theorem IsColGenEliTrace.subset_history {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J × Finset J} (hTr : IsColGenEliTrace A c z T seq) {t : ℕ} (ht : t ≤ T) :
    (seq t).1 ⊆ (seq t).2 := by
  induction t with
  | zero => simp [hTr.zero_eq]
  | succ t ih =>
    obtain ⟨y, -, -, hEq⟩ := hTr.step (t := t) (by omega)
    rw [hEq]
    exact colGenEliUpdate_subset (ih (by omega))

/-- History monotonicity `binarySupport z ⊆ (seq t).2` (`K_ini ⊆ L_t`) for all `t ≤ T`. -/
theorem IsColGenEliTrace.init_subset_history {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J × Finset J} (hTr : IsColGenEliTrace A c z T seq) {t : ℕ} (ht : t ≤ T) :
    binarySupport z ⊆ (seq t).2 := by
  induction t with
  | zero => simp [hTr.zero_eq]
  | succ t ih =>
    obtain ⟨y, -, -, hEq⟩ := hTr.step (t := t) (by omega)
    rw [hEq]
    exact (ih (by omega)).trans (subset_colGenEliUpdate_history _ _ _ _)

private lemma trace_potential_step {A : Matrix I J ℝ} {c : J → ℝ} {s s' : Finset J × Finset J}
    (hSub : s.1 ⊆ s.2) (hStep : IsColGenEliStep A c s s') :
    2 * s.2.card - s.1.card + 1 ≤ 2 * s'.2.card - s'.1.card := by
  obtain ⟨y, -, hProg, hEq⟩ := hStep
  rw [hEq, colGenEliUpdate_fst, colGenEliUpdate_snd]
  have hLe : s.1.card ≤ s.2.card := Finset.card_le_card hSub
  have hDisj := disjoint_colGenEliGenCand A c s.2 y
  have hEliSub := colGenEliEliCand_subset A c s.1 y
  have hLCard : (s.2 ∪ colGenEliGenCand A c s.2 y).card =
      s.2.card + (colGenEliGenCand A c s.2 y).card :=
    Finset.card_union_of_disjoint hDisj
  have hKLe : ((s.1 ∪ colGenEliGenCand A c s.2 y) \ colGenEliEliCand A c s.1 y).card ≤
      s.1.card + (colGenEliGenCand A c s.2 y).card :=
    (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_union_le _ _)
  rcases hProg with hGenNe | hEliNe
  · have hGenPos : 1 ≤ (colGenEliGenCand A c s.2 y).card := Finset.card_pos.mpr hGenNe
    omega
  · by_cases hGenNe : (colGenEliGenCand A c s.2 y).Nonempty
    · have hGenPos : 1 ≤ (colGenEliGenCand A c s.2 y).card := Finset.card_pos.mpr hGenNe
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hGenNe
      rw [hGenNe, Finset.union_empty, Finset.union_empty, Finset.card_sdiff_of_subset hEliSub]
      have hEliPos : 1 ≤ (colGenEliEliCand A c s.1 y).card := Finset.card_pos.mpr hEliNe
      have hEliLe : (colGenEliEliCand A c s.1 y).card ≤ s.1.card := Finset.card_le_card hEliSub
      omega

/-- Finite iteration bound for Algorithm 2: any valid execution trace
terminates in at most `2 * Fintype.card J - (binarySupport z).card` iterations. -/
theorem IsColGenEliTrace.iter_bound {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J × Finset J} (hTr : IsColGenEliTrace A c z T seq) :
    T ≤ 2 * Fintype.card J - (binarySupport z).card := by
  have hGrow : ∀ t ≤ T, (binarySupport z).card + t ≤ 2 * (seq t).2.card - (seq t).1.card := by
    intro t ht
    induction t with
    | zero =>
      simp only [hTr.zero_eq, add_zero]
      omega
    | succ t ih =>
      have hStep := trace_potential_step (hTr.subset_history (by omega))
        (hTr.step (t := t) (by omega))
      have hPrev := ih (by omega)
      omega
  have hT := hGrow T le_rfl
  have hLUniv : (seq T).2.card ≤ Fintype.card J := Finset.card_le_univ _
  omega

/-- Step 3 column-restoration set `K ∪ binarySupport z` (`\label{alg:ColGenEli}` line 230). -/
noncomputable def colGenEliStep3Cols (z : J → ℝ) (K : Finset J) : Finset J :=
  K ∪ binarySupport z

lemma colGenEliStep3Cols_def (z : J → ℝ) (K : Finset J) :
    colGenEliStep3Cols z K = K ∪ binarySupport z := rfl

@[simp, grind =]
lemma colGenEliStep3Cols_apply (z : J → ℝ) (K : Finset J) :
    colGenEliStep3Cols z K = K ∪ binarySupport z := rfl

/-- `binarySupport z` is always contained in `colGenEliStep3Cols z K`. -/
theorem subset_colGenEliStep3Cols_right (z : J → ℝ) (K : Finset J) :
    binarySupport z ⊆ colGenEliStep3Cols z K :=
  Finset.subset_union_right

/-- Step 4 restricted 0-1 integer programming attainment (`\label{alg:ColGenEli}` line 231):
whenever `z` is feasible for the full 0-1 Set Partitioning Problem, Step 3 produces a column set
`K_fin := colGenEliStep3Cols z (seq T).1` admitting an optimal restricted binary solution `xK` with
objective value at most `c ⬝ᵥ z`. -/
theorem IsColGenEliTrace.exists_isRestrictedSPPOptimal {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J × Finset J} (_hTr : IsColGenEliTrace A c z T seq)
    (hz : IsSPPFeasible A z) :
    ∃ xK : colGenEliStep3Cols z (seq T).1 → ℝ,
      IsRestrictedSPPOptimal A c (colGenEliStep3Cols z (seq T).1) xK ∧
        restrictVec (colGenEliStep3Cols z (seq T).1) c ⬝ᵥ xK =
          restrictedSPPOptVal A c (colGenEliStep3Cols z (seq T).1) ∧
        restrictVec (colGenEliStep3Cols z (seq T).1) c ⬝ᵥ xK ≤ c ⬝ᵥ z := by
  obtain ⟨_, xK, hOpt, hVal, hLe⟩ :=
    exists_isRestrictedSPPOptimal_of_binarySupport_subset c hz
      (subset_colGenEliStep3Cols_right z (seq T).1)
  exact ⟨xK, hOpt, hVal, hLe⟩

/-- Step 4 global feasibility guarantee: extending any Step 4 restricted 0-1 optimal solution `xK`
by zero yields a globally feasible 0-1 Set Partitioning solution with objective
`restrictedSPPOptVal A c (colGenEliStep3Cols z (seq T).1)`. -/
theorem IsColGenEliTrace.isSPPFeasible_extendByZero {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J × Finset J} (_hTr : IsColGenEliTrace A c z T seq)
    {xK : colGenEliStep3Cols z (seq T).1 → ℝ}
    (hxK : IsRestrictedSPPOptimal A c (colGenEliStep3Cols z (seq T).1) xK) :
    IsSPPFeasible A (extendByZero (colGenEliStep3Cols z (seq T).1) xK) ∧
      c ⬝ᵥ extendByZero (colGenEliStep3Cols z (seq T).1) xK =
        restrictedSPPOptVal A c (colGenEliStep3Cols z (seq T).1) := by
  rw [isRestrictedSPPOptimal_def] at hxK
  exact ⟨isSPPFeasible_submatrixCols_iff.mp hxK.1,
    by rw [dotProduct_extendByZero, hxK.dotProduct_eq_sppOptVal]; rfl⟩

/-- Sandwich lower bound `sppOptVal A c ≤ restrictedSPPOptVal A c (colGenEliStep3Cols z (seq T).1)`
along any valid `IsColGenEliTrace` initialized from a feasible solution `z`. -/
theorem IsColGenEliTrace.sppOptVal_le_restrictedSPPOptVal {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J × Finset J} (_hTr : IsColGenEliTrace A c z T seq)
    (hz : IsSPPFeasible A z) :
    sppOptVal A c ≤ restrictedSPPOptVal A c (colGenEliStep3Cols z (seq T).1) :=
  Papers.arxiv_2503_16652.sppOptVal_le_restrictedSPPOptVal
    ⟨restrictVec _ z, (exists_isRestrictedSPPOptimal_of_binarySupport_subset 0 hz
      (subset_colGenEliStep3Cols_right z (seq T).1)).1⟩

/-- Sandwich upper bound `restrictedSPPOptVal A c (colGenEliStep3Cols z (seq T).1) ≤ c ⬝ᵥ z`:
Step 4 never worsens the initial feasible solution `z`. -/
theorem IsColGenEliTrace.restrictedSPPOptVal_le_init {A : Matrix I J ℝ} {c z : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J × Finset J} (_hTr : IsColGenEliTrace A c z T seq)
    (hz : IsSPPFeasible A z) :
    restrictedSPPOptVal A c (colGenEliStep3Cols z (seq T).1) ≤ c ⬝ᵥ z := by
  obtain ⟨_, xK, -, hVal, hLe⟩ :=
    exists_isRestrictedSPPOptimal_of_binarySupport_subset c hz
      (subset_colGenEliStep3Cols_right z (seq T).1)
  rwa [hVal] at hLe

end TraceAndBounds

/-! ### Canonical total solver for Algorithm 2 -/

section CanonicalSolver

variable {I J : Type*} [Fintype I] [DecidableEq J]

private lemma colGenEliPotential_step_lt [Fintype J] {A : Matrix I J ℝ} {c : J → ℝ}
    {s : Finset J × Finset J} {y : I → ℝ}
    (hProg : (colGenEliGenCand A c s.2 y).Nonempty ∨ (colGenEliEliCand A c s.1 y).Nonempty) :
    colGenEliPotential
        (colGenEliUpdate s.1 s.2 (colGenEliGenCand A c s.2 y) (colGenEliEliCand A c s.1 y)).1
        (colGenEliUpdate s.1 s.2 (colGenEliGenCand A c s.2 y) (colGenEliEliCand A c s.1 y)).2 <
      colGenEliPotential s.1 s.2 :=
  colGenEliPotential_update_lt (disjoint_colGenEliGenCand A c s.2 y)
    (colGenEliEliCand_subset A c s.1 y) hProg

/-- Well-founded recursive Column Generation and Elimination loop starting from state
`s = (K, L)`, returning `((K_loop, L_loop), T, seq)`. -/
noncomputable def colGenEliLoop [Fintype J] (A : Matrix I J ℝ) (c : J → ℝ)
    (s : Finset J × Finset J) :
    (Finset J × Finset J) × ℕ × (ℕ → Finset J × Finset J) :=
  @dite _ (∃ y : I → ℝ, IsDRMP2Optimal A c s.1 y) (Classical.propDecidable _)
    (fun hOpt ↦
      let y := Classical.choose hOpt
      let Kgen := colGenEliGenCand A c s.2 y
      let Keli := colGenEliEliCand A c s.1 y
      @dite _ (Kgen.Nonempty ∨ Keli.Nonempty) (Classical.propDecidable _)
        (fun _ ↦
          let res := colGenEliLoop A c (colGenEliUpdate s.1 s.2 Kgen Keli)
          (res.1, res.2.1 + 1, fun n ↦ match n with | 0 => s | t + 1 => res.2.2 t))
        (fun _ ↦ (s, 0, fun _ ↦ s)))
    (fun _ ↦ (s, 0, fun _ ↦ s))
termination_by colGenEliPotential s.1 s.2
decreasing_by
  apply colGenEliPotential_step_lt
  assumption

lemma colGenEliLoop_def [Fintype J] (A : Matrix I J ℝ) (c : J → ℝ) (s : Finset J × Finset J) :
    colGenEliLoop A c s =
      @dite _ (∃ y : I → ℝ, IsDRMP2Optimal A c s.1 y) (Classical.propDecidable _)
        (fun hOpt ↦
          let y := Classical.choose hOpt
          let Kgen := colGenEliGenCand A c s.2 y
          let Keli := colGenEliEliCand A c s.1 y
          @dite _ (Kgen.Nonempty ∨ Keli.Nonempty) (Classical.propDecidable _)
            (fun _ ↦
              let res := colGenEliLoop A c (colGenEliUpdate s.1 s.2 Kgen Keli)
              (res.1, res.2.1 + 1, fun n ↦ match n with | 0 => s | t + 1 => res.2.2 t))
            (fun _ ↦ (s, 0, fun _ ↦ s)))
        (fun _ ↦ (s, 0, fun _ ↦ s)) := by
  rw [colGenEliLoop]

private lemma colGenEliLoop_spec [Fintype J] {A : Matrix I J ℝ} {c : J → ℝ} (hc : ∀ j, 0 ≤ c j) :
    ∀ {m : ℕ} {s : Finset J × Finset J}, colGenEliPotential s.1 s.2 = m →
      (colGenEliLoop A c s).2.2 0 = s ∧
        (∀ t < (colGenEliLoop A c s).2.1,
          IsColGenEliStep A c ((colGenEliLoop A c s).2.2 t)
            ((colGenEliLoop A c s).2.2 (t + 1))) ∧
        IsColGenEliTerminal A c ((colGenEliLoop A c s).2.2 (colGenEliLoop A c s).2.1) ∧
        (colGenEliLoop A c s).2.2 (colGenEliLoop A c s).2.1 = (colGenEliLoop A c s).1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hm
    obtain ⟨y₀, hy₀, -⟩ := exists_isDRMP2Optimal (A := A) (c := c) (K := s.1) fun j _ ↦ hc j
    have hOpt : ∃ y : I → ℝ, IsDRMP2Optimal A c s.1 y := ⟨y₀, hy₀⟩
    let y := Classical.choose hOpt
    have hy : IsDRMP2Optimal A c s.1 y := Classical.choose_spec hOpt
    let Kgen := colGenEliGenCand A c s.2 y
    let Keli := colGenEliEliCand A c s.1 y
    have hStep1 : colGenEliLoop A c s =
        @dite _ (Kgen.Nonempty ∨ Keli.Nonempty) (Classical.propDecidable _)
          (fun hProg ↦
            let res := colGenEliLoop A c (colGenEliUpdate s.1 s.2 Kgen Keli)
            (res.1, res.2.1 + 1, fun n ↦ match n with | 0 => s | t + 1 => res.2.2 t))
          (fun _ ↦ (s, 0, fun _ ↦ s)) := by
      rw [colGenEliLoop_def]
      simp only [hOpt, ↓reduceDIte, y, Kgen, Keli]
    by_cases hProg : Kgen.Nonempty ∨ Keli.Nonempty
    · let s' := colGenEliUpdate s.1 s.2 Kgen Keli
      have hLoop : colGenEliLoop A c s =
          ((colGenEliLoop A c s').1, (colGenEliLoop A c s').2.1 + 1,
            fun n ↦ match n with | 0 => s | t + 1 => (colGenEliLoop A c s').2.2 t) := by
        rw [hStep1]
        simp only [hProg, ↓reduceDIte, s']
      have hDec : colGenEliPotential s'.1 s'.2 < m := by
        rw [← hm]
        exact colGenEliPotential_step_lt hProg
      obtain ⟨h0, hSteps, hTerm, hFin⟩ := ih (colGenEliPotential s'.1 s'.2) hDec rfl
      rw [hLoop]
      refine ⟨rfl, ?_, hTerm, hFin⟩
      intro t ht
      cases t with
      | zero =>
        change IsColGenEliStep A c s ((colGenEliLoop A c s').2.2 0)
        rw [h0]
        exact ⟨y, hy, hProg, rfl⟩
      | succ t =>
        exact hSteps t (Nat.lt_of_succ_lt_succ ht)
    · have hLoop : colGenEliLoop A c s = (s, 0, fun _ ↦ s) := by
        rw [hStep1]
        simp only [hProg, ↓reduceDIte]
      have hNotGen : ¬ Kgen.Nonempty := fun h ↦ hProg (Or.inl h)
      have hNotEli : ¬ Keli.Nonempty := fun h ↦ hProg (Or.inr h)
      have hGenEmp : Kgen = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNotGen
      have hEliEmp : Keli = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNotEli
      rw [hLoop]
      exact ⟨rfl, fun _ ht ↦ False.elim (Nat.not_lt_zero _ ht),
        ⟨y, hy, hGenEmp, hEliEmp⟩, rfl⟩

variable [Fintype J]

/-- Final column set `K ∪ binarySupport z` after Step 3 of Algorithm 2.
-/
noncomputable def colGenEliFinalCols (A : Matrix I J ℝ) (c z : J → ℝ) : Finset J :=
  colGenEliStep3Cols z (colGenEliLoop A c (binarySupport z, binarySupport z)).1.1

lemma colGenEliFinalCols_def (A : Matrix I J ℝ) (c z : J → ℝ) :
    colGenEliFinalCols A c z =
      colGenEliStep3Cols z (colGenEliLoop A c (binarySupport z, binarySupport z)).1.1 := rfl

/-- Total history column set `L` accumulated by `colGenEliLoop` starting from `binarySupport z`. -/
noncomputable def colGenEliHistoryCols (A : Matrix I J ℝ) (c z : J → ℝ) : Finset J :=
  (colGenEliLoop A c (binarySupport z, binarySupport z)).1.2

lemma colGenEliHistoryCols_def (A : Matrix I J ℝ) (c z : J → ℝ) :
    colGenEliHistoryCols A c z =
      (colGenEliLoop A c (binarySupport z, binarySupport z)).1.2 := rfl

/-- Total number of iterations executed by `colGenEliLoop` starting from `binarySupport z`. -/
noncomputable def colGenEliIterCount (A : Matrix I J ℝ) (c z : J → ℝ) : ℕ :=
  (colGenEliLoop A c (binarySupport z, binarySupport z)).2.1

lemma colGenEliIterCount_def (A : Matrix I J ℝ) (c z : J → ℝ) :
    colGenEliIterCount A c z =
      (colGenEliLoop A c (binarySupport z, binarySupport z)).2.1 := rfl

/-- Canonical state sequence `(K_t, L_t)` generated by `colGenEliLoop` starting from
`binarySupport z`. -/
noncomputable def colGenEliTraceSeq (A : Matrix I J ℝ) (c z : J → ℝ) :
    ℕ → Finset J × Finset J :=
  (colGenEliLoop A c (binarySupport z, binarySupport z)).2.2

lemma colGenEliTraceSeq_def (A : Matrix I J ℝ) (c z : J → ℝ) :
    colGenEliTraceSeq A c z =
      (colGenEliLoop A c (binarySupport z, binarySupport z)).2.2 := rfl

/-- Whenever `0 ≤ c j` for all `j`, `colGenEliTraceSeq A c z` forms a valid `IsColGenEliTrace` of
length `colGenEliIterCount A c z`. -/
theorem isColGenEliTrace_colGenEliTraceSeq {A : Matrix I J ℝ} {c : J → ℝ} (z : J → ℝ)
    (hc : ∀ j, 0 ≤ c j) :
    IsColGenEliTrace A c z (colGenEliIterCount A c z) (colGenEliTraceSeq A c z) := by
  obtain ⟨h0, hSteps, hTerm, -⟩ := colGenEliLoop_spec (A := A) hc rfl
  exact ⟨h0, hSteps, hTerm⟩

/-- At `colGenEliIterCount A c z`, `colGenEliTraceSeq A c z` equals the terminal loop state. -/
theorem colGenEliTraceSeq_colGenEliIterCount {A : Matrix I J ℝ} {c : J → ℝ} (z : J → ℝ)
    (hc : ∀ j, 0 ≤ c j) :
    colGenEliTraceSeq A c z (colGenEliIterCount A c z) =
      (colGenEliLoop A c (binarySupport z, binarySupport z)).1 :=
  (colGenEliLoop_spec (A := A) hc rfl).2.2.2

/-- Existence of a valid `IsColGenEliTrace` whenever `0 ≤ c j` for all `j`. -/
theorem exists_isColGenEliTrace {A : Matrix I J ℝ} {c : J → ℝ} (z : J → ℝ) (hc : ∀ j, 0 ≤ c j) :
    ∃ (T : ℕ) (seq : ℕ → Finset J × Finset J),
      IsColGenEliTrace A c z T seq ∧
        T = colGenEliIterCount A c z ∧
        colGenEliStep3Cols z (seq T).1 = colGenEliFinalCols A c z := by
  refine ⟨colGenEliIterCount A c z, colGenEliTraceSeq A c z,
    isColGenEliTrace_colGenEliTraceSeq z hc, rfl, ?_⟩
  rw [colGenEliTraceSeq_colGenEliIterCount z hc, colGenEliFinalCols_def]

/-- Canonical iteration bound: `colGenEliIterCount A c z ≤ 2 * Fintype.card J -
(binarySupport z).card` whenever `0 ≤ c j` for all `j`. -/
theorem colGenEliIterCount_le {A : Matrix I J ℝ} {c : J → ℝ} (z : J → ℝ) (hc : ∀ j, 0 ≤ c j) :
    colGenEliIterCount A c z ≤ 2 * Fintype.card J - (binarySupport z).card :=
  (isColGenEliTrace_colGenEliTraceSeq z hc).iter_bound

/-- `colGenEliFinalCols A c z` always contains `binarySupport z`. -/
theorem binarySupport_subset_colGenEliFinalCols (A : Matrix I J ℝ) (c z : J → ℝ) :
    binarySupport z ⊆ colGenEliFinalCols A c z :=
  subset_colGenEliStep3Cols_right z _

/-- Canonical output vector of Algorithm 2, zero-extending an optimal
solution of the Step 4 restricted 0-1 Set Partitioning Problem on `colGenEliFinalCols A c z`
(with fallback `z` outside the feasible domain). -/
noncomputable def colGenEliSolve (A : Matrix I J ℝ) (c z : J → ℝ) : J → ℝ :=
  @dite _ (∃ xK : colGenEliFinalCols A c z → ℝ,
      IsRestrictedSPPOptimal A c (colGenEliFinalCols A c z) xK) (Classical.propDecidable _)
    (fun hOpt ↦ extendByZero (colGenEliFinalCols A c z) (Classical.choose hOpt))
    (fun _ ↦ z)

lemma colGenEliSolve_def (A : Matrix I J ℝ) (c z : J → ℝ) :
    colGenEliSolve A c z =
      @dite _ (∃ xK : colGenEliFinalCols A c z → ℝ,
          IsRestrictedSPPOptimal A c (colGenEliFinalCols A c z) xK) (Classical.propDecidable _)
        (fun hOpt ↦ extendByZero (colGenEliFinalCols A c z) (Classical.choose hOpt))
        (fun _ ↦ z) := rfl

private lemma exists_restrictedOpt_colGenEliFinalCols {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) :
    ∃ xK : colGenEliFinalCols A c z → ℝ,
      IsRestrictedSPPOptimal A c (colGenEliFinalCols A c z) xK := by
  obtain ⟨_, xK, hOpt, -, -⟩ :=
    exists_isRestrictedSPPOptimal_of_binarySupport_subset c hz
      (binarySupport_subset_colGenEliFinalCols A c z)
  exact ⟨xK, hOpt⟩

/-- When `z` is SPP-feasible, `colGenEliSolve A c z` vanishes outside `colGenEliFinalCols A c z`.
-/
theorem colGenEliSolve_eq_zero_of_notMem {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) {j : J} (hj : j ∉ colGenEliFinalCols A c z) :
    colGenEliSolve A c z j = 0 := by
  have hOpt := exists_restrictedOpt_colGenEliFinalCols (c := c) hz
  rw [colGenEliSolve_def]
  simp only [hOpt, ↓reduceDIte]
  exact extendByZero_of_notMem _ hj

/-- When `z` is SPP-feasible, `colGenEliSolve A c z` is a feasible 0-1 Set Partitioning solution on
the full matrix `A`. -/
theorem isSPPFeasible_colGenEliSolve {A : Matrix I J ℝ} {c z : J → ℝ} (hz : IsSPPFeasible A z) :
    IsSPPFeasible A (colGenEliSolve A c z) := by
  have hOpt := exists_restrictedOpt_colGenEliFinalCols (c := c) hz
  rw [colGenEliSolve_def]
  simp only [hOpt, ↓reduceDIte]
  have hxK := Classical.choose_spec hOpt
  rw [isRestrictedSPPOptimal_def] at hxK
  exact isSPPFeasible_submatrixCols_iff.mp hxK.1

/-- When `z` is SPP-feasible, the objective value of `colGenEliSolve A c z` equals
`restrictedSPPOptVal A c (colGenEliFinalCols A c z)`. -/
theorem dotProduct_colGenEliSolve_eq_restrictedSPPOptVal {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) :
    c ⬝ᵥ colGenEliSolve A c z = restrictedSPPOptVal A c (colGenEliFinalCols A c z) := by
  have hOpt := exists_restrictedOpt_colGenEliFinalCols (c := c) hz
  rw [colGenEliSolve_def]
  simp only [hOpt, ↓reduceDIte, dotProduct_extendByZero]
  have hxK := Classical.choose_spec hOpt
  rw [hxK.dotProduct_eq_sppOptVal]
  rfl

/-- Lower bound `sppOptVal A c ≤ c ⬝ᵥ colGenEliSolve A c z` whenever `z` is SPP-feasible. -/
theorem sppOptVal_le_dotProduct_colGenEliSolve {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) :
    sppOptVal A c ≤ c ⬝ᵥ colGenEliSolve A c z :=
  sppOptVal_le_of_isSPPFeasible (isSPPFeasible_colGenEliSolve hz)

/-- Upper bound `c ⬝ᵥ colGenEliSolve A c z ≤ c ⬝ᵥ z`: Algorithm 2 never worsens the initial
feasible solution `z`. -/
theorem dotProduct_colGenEliSolve_le_init {A : Matrix I J ℝ} {c z : J → ℝ}
    (hz : IsSPPFeasible A z) :
    c ⬝ᵥ colGenEliSolve A c z ≤ c ⬝ᵥ z := by
  rw [dotProduct_colGenEliSolve_eq_restrictedSPPOptVal hz]
  obtain ⟨_, xK, -, hVal, hLe⟩ :=
    exists_isRestrictedSPPOptimal_of_binarySupport_subset c hz
      (binarySupport_subset_colGenEliFinalCols A c z)
  rwa [hVal] at hLe

end CanonicalSolver

/-! ### Concrete `Fin 2 × Fin 3` benchmark witnesses -/

section BenchmarkWitnesses

private def cgeBenchFamily : Fin 3 → Set (Fin 2)
  | 0 => {0}
  | 1 => {1}
  | 2 => {0, 1}

private noncomputable def cgeBenchCost : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1 / 4
  | 2 => 1 / 4

private lemma forall_fin3_cge {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) :
    P x := by
  fin_cases x <;> assumption

private lemma transpose_mulVec_cgeBench (y : Fin 2 → ℝ) (j : Fin 3) :
    ((incidenceMatrix cgeBenchFamily)ᵀ *ᵥ y) j =
      match j with | 0 => y 0 | 1 => y 1 | 2 => y 0 + y 1 := by
  rw [incidenceMatrix_transpose_mulVec, Fin.sum_univ_two]
  fin_cases j <;> simp [cgeBenchFamily]

private lemma isSPPFeasible_cgeBench_init :
    IsSPPFeasible (incidenceMatrix cgeBenchFamily)
      (indicatorVec ({0, 1} : Finset (Fin 3))) := by
  rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff_forall_existsUnique]
  intro i
  fin_cases i
  · refine ⟨0, ⟨by decide, by simp [cgeBenchFamily]⟩, ?_⟩
    rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [cgeBenchFamily] at hjK hiU ⊢
  · refine ⟨1, ⟨by decide, by simp [cgeBenchFamily]⟩, ?_⟩
    rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [cgeBenchFamily] at hjK hiU ⊢

private lemma isSPPFeasible_cgeBench_opt :
    IsSPPFeasible (incidenceMatrix cgeBenchFamily)
      (indicatorVec ({2} : Finset (Fin 3))) := by
  rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff_forall_existsUnique]
  intro i
  fin_cases i
  · refine ⟨2, ⟨by decide, by simp [cgeBenchFamily]⟩, ?_⟩
    rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [cgeBenchFamily] at hjK hiU ⊢
  · refine ⟨2, ⟨by decide, by simp [cgeBenchFamily]⟩, ?_⟩
    rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [cgeBenchFamily] at hjK hiU ⊢

private noncomputable def cgeBenchSeq : ℕ → Finset (Fin 3) × Finset (Fin 3)
  | 0 => ({0, 1}, {0, 1})
  | 1 => ({0, 1, 2}, {0, 1, 2})
  | _ => ({1, 2}, {0, 1, 2})

/-- Concrete `Fin 2 × Fin 3` witness for `IsColGenEliTrace` exercising BOTH column generation
(Step 0 adds column `2`) and column elimination (Step 1 removes column `0` with reduced cost `1`),
followed by Step 3 restoration and Step 4 recovery of the global optimum `{2}` of cost `1/4 < 5/4`.
-/
theorem exists_isColGenEliTrace_genAndEli_fin2 :
    ∃ (U : Fin 3 → Set (Fin 2)) (c z : Fin 3 → ℝ)
      (seq : ℕ → Finset (Fin 3) × Finset (Fin 3)),
      IsNormalizedCost c ∧ IsSPPFeasible (incidenceMatrix U) z ∧
        IsColGenEliTrace (incidenceMatrix U) c z 2 seq ∧
        (seq 1).1 \ (seq 2).1 = {0} ∧
        restrictedSPPOptVal (incidenceMatrix U) c (colGenEliStep3Cols z (seq 2).1) =
          sppOptVal (incidenceMatrix U) c ∧
        restrictedSPPOptVal (incidenceMatrix U) c (colGenEliStep3Cols z (seq 2).1) < c ⬝ᵥ z := by
  let A := incidenceMatrix cgeBenchFamily
  let c := cgeBenchCost
  let z := indicatorVec ({0, 1} : Finset (Fin 3))
  let y0 : Fin 2 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 1 / 4
  let y1 : Fin 2 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 1 / 4
  have hy0Opt : IsDRMP2Optimal A c {0, 1} y0 := by
    rw [isDRMP2Optimal_iff, isDRMP2Feasible_iff, isDRMP1Feasible_iff]
    refine ⟨⟨fun j hj ↦ ?_, fun i ↦ ?_⟩, fun y' hy' ↦ ?_⟩
    · fin_cases j <;> simp at hj <;> rw [transpose_mulVec_cgeBench] <;>
        norm_num [y0, c, cgeBenchCost]
    · fin_cases i <;> norm_num [y0]
    · have h0 := isDRMP1Feasible_iff.mp hy'.to_isDRMP1Feasible 0 (by decide)
      have h1 := isDRMP1Feasible_iff.mp hy'.to_isDRMP1Feasible 1 (by decide)
      rw [transpose_mulVec_cgeBench] at h0 h1
      simp only [Fin.sum_univ_two]
      norm_num [y0, c, cgeBenchCost] at h0 h1 ⊢
      linarith
  have hRC0 : ∀ k : Fin 3, reducedCost A c y0 k =
      match k with | 0 => 0 | 1 => 0 | 2 => -1 := fun k ↦ by
    rw [reducedCost_apply, transpose_mulVec_cgeBench]
    fin_cases k <;> norm_num [y0, c, cgeBenchCost]
  have hGen0 : colGenEliGenCand A c {0, 1} y0 = {2} := by
    refine Finset.ext (forall_fin3_cge (by simp) (by simp) ?_)
    rw [mem_colGenEliGenCand_iff]
    refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, forall_fin3_cge ?_ ?_ ?_, by
      rw [hRC0 2]; norm_num⟩⟩
    · intro h; exact False.elim (h (by decide))
    · intro h; exact False.elim (h (by decide))
    · intro _; exact le_rfl
  have hEli0 : colGenEliEliCand A c {0, 1} y0 = ∅ := colGenEliEliCand_eq_empty_iff.mpr fun j hj ↦ by
    fin_cases j <;> simp at hj <;> rw [hRC0] <;> norm_num
  have hy1Opt : IsDRMP2Optimal A c {0, 1, 2} y1 := by
    rw [isDRMP2Optimal_iff, isDRMP2Feasible_iff, isDRMP1Feasible_iff]
    refine ⟨⟨fun j hj ↦ ?_, fun i ↦ ?_⟩, fun y' hy' ↦ ?_⟩
    · fin_cases j <;> simp at hj <;> rw [transpose_mulVec_cgeBench] <;>
        norm_num [y1, c, cgeBenchCost]
    · fin_cases i <;> norm_num [y1]
    · have h2 := isDRMP1Feasible_iff.mp hy'.to_isDRMP1Feasible 2 (by decide)
      rw [transpose_mulVec_cgeBench] at h2
      simp only [Fin.sum_univ_two]
      norm_num [y1, c, cgeBenchCost] at h2 ⊢
      linarith
  have hRC1 : ∀ k : Fin 3, reducedCost A c y1 k =
      match k with | 0 => 1 | 1 => 0 | 2 => 0 := fun k ↦ by
    rw [reducedCost_apply, transpose_mulVec_cgeBench]
    fin_cases k <;> norm_num [y1, c, cgeBenchCost]
  have hGen1 : colGenEliGenCand A c {0, 1, 2} y1 = ∅ := by
    have hUniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
    rw [hUniv, colGenEliGenCand_eq_empty_iff]
    intro j hj
    exact False.elim (hj (Finset.mem_univ j))
  have hEli1 : colGenEliEliCand A c {0, 1, 2} y1 = {0} := by
    refine Finset.ext (forall_fin3_cge ?_ ?_ ?_)
    · rw [mem_colGenEliEliCand_iff]
      refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, forall_fin3_cge ?_ ?_ ?_, by
        rw [hRC1 0]⟩⟩
      · intro _; exact le_rfl
      · intro _; rw [hRC1 0, hRC1 1]; norm_num
      · intro _; rw [hRC1 0, hRC1 2]; norm_num
    · rw [mem_colGenEliEliCand_iff]
      exact ⟨fun h ↦ by linarith [h.2.2, hRC1 1], fun h ↦ by simp at h⟩
    · rw [mem_colGenEliEliCand_iff]
      exact ⟨fun h ↦ by linarith [h.2.2, hRC1 2], fun h ↦ by simp at h⟩
  have hy2Opt : IsDRMP2Optimal A c {1, 2} y1 := by
    have hSub : ({1, 2} : Finset (Fin 3)) = {0, 1, 2} \ colGenEliEliCand A c {0, 1, 2} y1 := by
      rw [hEli1]; decide
    rw [hSub]
    exact isDRMP2Optimal_sdiff_colGenEliEliCand (fun j _ ↦ by
      fin_cases j <;> norm_num [c, cgeBenchCost]) hy1Opt
  have hEli2 : colGenEliEliCand A c {1, 2} y1 = ∅ := colGenEliEliCand_eq_empty_iff.mpr fun j hj ↦ by
    fin_cases j <;> simp at hj <;> rw [hRC1] <;> norm_num
  have hTrace : IsColGenEliTrace A c z 2 cgeBenchSeq := by
    rw [isColGenEliTrace_iff]
    refine ⟨by simp [cgeBenchSeq, z], fun t ht ↦ ?_, ⟨y1, hy2Opt, hGen1, hEli2⟩⟩
    interval_cases t <;> simp only [cgeBenchSeq]
    · refine ⟨y0, hy0Opt, Or.inl (by rw [hGen0]; exact Finset.singleton_nonempty 2), ?_⟩
      rw [hGen0, hEli0]
      refine Prod.ext ?_ ?_ <;> ext j <;> simp
    · refine ⟨y1, hy1Opt, Or.inr (by rw [hEli1]; exact Finset.singleton_nonempty 0), ?_⟩
      rw [hGen1, hEli1]
      refine Prod.ext ?_ ?_ <;> (ext j; fin_cases j <;> simp)
  have hStep3Univ : colGenEliStep3Cols z (cgeBenchSeq 2).1 = Finset.univ := by
    simp only [colGenEliStep3Cols_apply, cgeBenchSeq, z, binarySupport_indicatorVec]
    decide
  refine ⟨cgeBenchFamily, c, z, cgeBenchSeq,
    fun j ↦ by fin_cases j <;> norm_num [c, cgeBenchCost],
    isSPPFeasible_cgeBench_init, hTrace,
    by simp only [cgeBenchSeq]; decide,
    by rw [hStep3Univ, restrictedSPPOptVal_univ], ?_⟩
  rw [hStep3Univ, restrictedSPPOptVal_univ]
  have hLe := sppOptVal_le_of_isSPPFeasible (c := c) isSPPFeasible_cgeBench_opt
  rw [dotProduct_indicatorVec] at hLe
  simp only [z, dotProduct_indicatorVec]
  have hSum2 : ∑ j ∈ ({2} : Finset (Fin 3)), c j = 1 / 4 := by norm_num [c, cgeBenchCost]
  have hSum01 : ∑ j ∈ ({0, 1} : Finset (Fin 3)), c j = 5 / 4 := by norm_num [c, cgeBenchCost]
  linarith

/-- Negative `Fin 2 × Fin 3` witness for `IsColGenEliTerminal`: at the initial state
`({0, 1}, {0, 1})`, every `DRMP2`-optimal dual vector admits a negative reduced cost on column `2`,
so `({0, 1}, {0, 1})` is not terminal. -/
theorem exists_not_isColGenEliTerminal_fin2 :
    ∃ (U : Fin 3 → Set (Fin 2)) (c z : Fin 3 → ℝ),
      IsNormalizedCost c ∧ IsSPPFeasible (incidenceMatrix U) z ∧
        ¬ IsColGenEliTerminal (incidenceMatrix U) c (binarySupport z, binarySupport z) := by
  let A := incidenceMatrix cgeBenchFamily
  let c := cgeBenchCost
  let z := indicatorVec ({0, 1} : Finset (Fin 3))
  let y0 : Fin 2 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 1 / 4
  have hy0Feas : IsDRMP2Feasible A c {0, 1} y0 := by
    rw [isDRMP2Feasible_iff, isDRMP1Feasible_iff]
    exact ⟨fun j hj ↦ by
      fin_cases j <;> simp at hj <;> rw [transpose_mulVec_cgeBench] <;>
        norm_num [y0, c, cgeBenchCost],
      fun i ↦ by fin_cases i <;> norm_num [y0]⟩
  refine ⟨cgeBenchFamily, c, z, fun j ↦ by fin_cases j <;> norm_num [c, cgeBenchCost],
    isSPPFeasible_cgeBench_init, ?_⟩
  rw [binarySupport_indicatorVec]
  rintro ⟨y, hyOpt, hGenEmp, -⟩
  have hSumGe : 5 / 4 ≤ y 0 + y 1 := by
    have h := hyOpt.sum_le hy0Feas
    simp only [Fin.sum_univ_two] at h
    norm_num [y0] at h
    linarith
  have h2 := colGenEliGenCand_eq_empty_iff.mp hGenEmp 2 (by decide)
  rw [reducedCost_apply, transpose_mulVec_cgeBench] at h2
  simp only [c, cgeBenchCost] at h2
  linarith

end BenchmarkWitnesses

end Papers.arxiv_2503_16652
