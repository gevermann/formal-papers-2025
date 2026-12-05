module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Troppens, Mathieu Besançon, St.
   Elmo Wilken, Sebastian Pokutta, "Mixed-Integer Optimization for Loopless Flux Distributions
   in Metabolic Networks", arXiv:2502.00807, https://arxiv.org/abs/2502.00807. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00807.CombinatorialBenders

/-!
# Cut Selection, Recursive Combinatorial Benders' Solver, and Enzyme-Constrained `ll-FBA`

This module continues `Papers.arxiv_2502_00807.CombinatorialBenders` and formalizes in Lean with
standard axioms the multi-cut generation and selection pipeline, finite-termination and total
solver guarantees, enzyme-constrained loopless FBA reduction, and concrete benchmark walkthroughs
from Troppens, Besançon, Wilken, and Pokutta, *Mixed-Integer Optimization for Loopless Flux
Distributions in Metabolic Networks* (`arXiv:2502.00807`):

1. **Multi-Cut `computeMIS` and Cut Selection**: `misPercentBudget`, extreme-point multi-cut search
   `computeMIS`, deduplication `selectDistinctCuts`, smallest-cardinality selection
   `selectSmallestCuts`, density filtering `cutDensity` / `selectDensityBoundedCuts`, and sharpness
   on `loopExampleS`.
2. **Finite Termination and Total Recursive Solver**: iterate-level finite termination within
   `2 ^ Fintype.card k` steps (`combinatorialBenders_finite_termination`) and total well-founded
   recursive solver `combinatorialBendersSolve` proved sound and complete for `0 < ε`, `0 < budget`.
3. **Enzyme-Constrained `ll-FBA` and Worked Benchmark Walkthroughs**: `IsEnzymeLooplessFeasible`,
   `enzymeLooplessFluxSet`, `IsEnzymeLooplessOptimal`, bound-tightening reduction under positive
   turnover numbers, two-iteration trace on `loopExampleS`, and zero-cut enzyme verification.

## Main declarations

- `Papers.arxiv_2502_00807.misPercentBudget`, `Papers.arxiv_2502_00807.computeMIS`,
  `Papers.arxiv_2502_00807.isMinimalInfeasibleSubsystem_of_mem_computeMIS`,
  `Papers.arxiv_2502_00807.computeMIS_eq_empty_iff_exists_isSubproblemFeasible`.
- `Papers.arxiv_2502_00807.selectDistinctCuts`, `Papers.arxiv_2502_00807.selectSmallestCuts`,
  `Papers.arxiv_2502_00807.cutDensity`, `Papers.arxiv_2502_00807.selectDensityBoundedCuts`.
- `Papers.arxiv_2502_00807.combinatorialBenders_finite_termination`,
  `Papers.arxiv_2502_00807.combinatorialBendersSolve`,
  `Papers.arxiv_2502_00807.combinatorialBendersSolve_eq_none_iff`,
  `Papers.arxiv_2502_00807.combinatorialBendersSolve_eq_some`.
- `Papers.arxiv_2502_00807.IsEnzymeLooplessFeasible`,
  `Papers.arxiv_2502_00807.enzymeLooplessFluxSet`,
  `Papers.arxiv_2502_00807.enzymeLooplessFluxSet_eq_looplessFluxSet`.

## Source correspondence

Source file `loopless_fluxes_with_mixed_integer_optimization.tex`
(`arXiv:2502.00807`, Section 3.2 lines 383–437, Section 4.2 lines 550–617, Section 5 lines
628–629, and Appendix B.2 lines 689–723):

- `\label{alg:CB}`, multi-cut MIS search, and `\label{section:appendix_cut_selection}` (lines
  383–436, 550–557, 689–723): `misPercentBudget`, `computeMIS`, `selectDistinctCuts`,
  `selectSmallestCuts`, `cutDensity`, `selectDensityBoundedCuts`,
  `combinatorialBenders_finite_termination`, `combinatorialBendersSolve`.
- Enzyme-constrained `ll-FBA` (lines 602–617, 628–629): `IsEnzymeLooplessFeasible`,
  `enzymeLooplessFluxSet`, `IsEnzymeLooplessOptimal`, `enzymeLooplessFluxSet_eq_looplessFluxSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_00807

open scoped Matrix

/-! ### 1. Multi-Cut `computeMIS` and Cut-Selection Operators -/

/-- Multi-cut per-iteration budget `MIS p%`: `max 1 ⌊(pct / 100) * numReactions⌋₊`. -/
noncomputable def misPercentBudget (numReactions : ℕ) (pct : ℝ) : ℕ :=
  max 1 ⌊(pct / 100) * (numReactions : ℝ)⌋₊
lemma misPercentBudget_def (numReactions : ℕ) (pct : ℝ) :
    misPercentBudget numReactions pct = max 1 ⌊(pct / 100) * (numReactions : ℝ)⌋₊ := rfl
@[simp, grind =] lemma misPercentBudget_apply (numReactions : ℕ) (pct : ℝ) :
    misPercentBudget numReactions pct = max 1 ⌊(pct / 100) * (numReactions : ℝ)⌋₊ := rfl

/-- `misPercentBudget numReactions pct` is always positive. -/
theorem misPercentBudget_pos (numReactions : ℕ) (pct : ℝ) :
    0 < misPercentBudget numReactions pct := by rw [misPercentBudget_apply]; omega

/-- Whenever `(pct / 100) * numReactions ≥ 1`, `misPercentBudget` equals the exact floor. -/
theorem misPercentBudget_eq_floor {numReactions : ℕ} {pct : ℝ}
    (hge : 1 ≤ (pct / 100) * (numReactions : ℝ)) :
    misPercentBudget numReactions pct = ⌊(pct / 100) * (numReactions : ℝ)⌋₊ := by
  rw [misPercentBudget_apply, max_eq_right]; exact Nat.le_floor (by exact_mod_cast hge)

/-- Extreme-point multi-cut MIS search (`compute_mis`): optimizes up to `budget` diversification
weights `misSearchWeight` at extreme points of `misDualPolyhedron S ι ε aMP` and collects the
deduplicated `Finset` of their `dualSupport`s. -/
noncomputable def computeMIS {m n k : Type*} [Finite m] [Fintype k] (S : Matrix m n ℝ)
    (ι : k ↪ n) (ε : ℝ) (aMP : k → ℝ) (budget : ℕ) : Finset (Finset k) :=
  let _ : DecidableEq k := Classical.decEq k
  @dite _ (misDualPolyhedron S ι ε aMP).Nonempty (Classical.propDecidable _)
    (fun hne ↦ (Finset.range budget).image fun t ↦
      dualSupport (Classical.choose (exists_mem_extremePoints_isMaxOn_misDualPolyhedron hne
        (@dite _ (t < Fintype.card k) (Nat.decLt t (Fintype.card k))
          (fun ht ↦ misSearchWeight ((Fintype.equivFin k).symm ⟨t, ht⟩)) (fun _ ↦ 0)))))
    (fun _ ↦ ∅)
lemma computeMIS_def {m n k : Type*} [Finite m] [Fintype k] (S : Matrix m n ℝ)
    (ι : k ↪ n) (ε : ℝ) (aMP : k → ℝ) (budget : ℕ) :
    computeMIS S ι ε aMP budget =
      let _ : DecidableEq k := Classical.decEq k
      @dite _ (misDualPolyhedron S ι ε aMP).Nonempty (Classical.propDecidable _)
        (fun hne ↦ (Finset.range budget).image fun t ↦
          dualSupport (Classical.choose (exists_mem_extremePoints_isMaxOn_misDualPolyhedron hne
            (@dite _ (t < Fintype.card k) (Nat.decLt t (Fintype.card k))
              (fun ht ↦ misSearchWeight ((Fintype.equivFin k).symm ⟨t, ht⟩)) (fun _ ↦ 0)))))
        (fun _ ↦ ∅) := rfl

/-- `computeMIS` returns at most `budget` minimal infeasible subsystems per iteration. -/
theorem card_computeMIS_le {m n k : Type*} [Finite m] [Fintype k] (S : Matrix m n ℝ)
    (ι : k ↪ n) (ε : ℝ) (aMP : k → ℝ) (budget : ℕ) :
    (computeMIS S ι ε aMP budget).card ≤ budget := by
  classical
  rw [computeMIS_def]; dsimp only; split_ifs with hne
  · exact Finset.card_image_le.trans (by rw [Finset.card_range])
  · simp

/-- For `0 < ε` and binary `aMP`, every subsystem in `computeMIS` is a minimal infeasible
subsystem of the thermodynamic subproblem. -/
theorem isMinimalInfeasibleSubsystem_of_mem_computeMIS {m n k : Type*} [Fintype m] [Fintype k]
    {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} (hε : 0 < ε) {aMP : k → ℝ}
    (ha : Optimization.IsBinaryVec aMP) {budget : ℕ} {C : Finset k}
    (hC : C ∈ computeMIS S ι ε aMP budget) : IsMinimalInfeasibleSubsystem S ι ε aMP C := by
  classical
  rw [computeMIS_def] at hC; dsimp only at hC; split_ifs at hC with hne
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hC
    exact isMinimalInfeasibleSubsystem_dualSupport_of_mem_extremePoints hε ha
      (Classical.choose_spec (exists_mem_extremePoints_isMaxOn_misDualPolyhedron hne
        (@dite _ (t < Fintype.card k) (Nat.decLt t (Fintype.card k))
          (fun ht ↦ misSearchWeight ((Fintype.equivFin k).symm ⟨t, ht⟩)) (fun _ ↦ 0)))).1
  · exact False.elim (Finset.notMem_empty C hC)

/-- **Exact feasibility characterization of `computeMIS`.** For `0 < ε`, binary `aMP`, and
`0 < budget`, `computeMIS S ι ε aMP budget = ∅` iff `IsSubproblemFeasible S ι ε aMP` is
satisfiable. -/
theorem computeMIS_eq_empty_iff_exists_isSubproblemFeasible {m n k : Type*}
    [Fintype m] [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n) {ε : ℝ} (hε : 0 < ε) {aMP : k → ℝ}
    (ha : Optimization.IsBinaryVec aMP) {budget : ℕ} (hbudget : 0 < budget) :
    computeMIS S ι ε aMP budget = ∅ ↔
      ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε aMP Δμ μ := by
  classical
  rw [computeMIS_def]; dsimp only; split_ifs with hne
  · have himg : ((Finset.range budget).image fun t ↦
        dualSupport (Classical.choose (exists_mem_extremePoints_isMaxOn_misDualPolyhedron hne
          (@dite _ (t < Fintype.card k) (Nat.decLt t (Fintype.card k))
            (fun ht ↦ misSearchWeight ((Fintype.equivFin k).symm ⟨t, ht⟩))
            (fun _ ↦ 0))))).Nonempty := (Finset.nonempty_range_iff.mpr hbudget.ne').image _
    exact ⟨fun hemp ↦ False.elim (himg.ne_empty hemp),
      fun hfeas ↦ False.elim (((infeasible_subproblem_iff_misDualPolyhedron_nonempty S ι hε ha).mpr
        hne) hfeas)⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    by_contra hinf
    exact hne ((infeasible_subproblem_iff_misDualPolyhedron_nonempty S ι hε ha).mp hinf)

/-- Cut-selection operator deduplicating a list of candidate subsystems into a `Finset`. -/
noncomputable def selectDistinctCuts {k : Type*} (Cs : List (Finset k)) : Finset (Finset k) :=
  let _ : DecidableEq k := Classical.decEq k; Cs.toFinset
lemma selectDistinctCuts_def {k : Type*} (Cs : List (Finset k)) :
    selectDistinctCuts Cs = (let _ : DecidableEq k := Classical.decEq k; Cs.toFinset) := rfl
@[simp, grind =] lemma mem_selectDistinctCuts_iff {k : Type*} {Cs : List (Finset k)}
    {C : Finset k} : C ∈ selectDistinctCuts Cs ↔ C ∈ Cs := by
  let _ : DecidableEq k := Classical.decEq k; exact List.mem_toFinset

/-- Every nonempty finite family of subsystems contains a subsystem of minimum cardinality. -/
lemma exists_min_card_mem_cuts {k : Type*} {R : Finset (Finset k)} (hR : R.Nonempty) :
    ∃ C₀ ∈ R, ∀ D ∈ R, C₀.card ≤ D.card := by
  let cards : Finset ℕ := R.image Finset.card
  obtain ⟨C₀, hC₀R, hC₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem cards (hR.image Finset.card))
  exact ⟨C₀, hC₀R,
    fun D hDR ↦ hC₀_eq ▸ Finset.min'_le cards D.card (Finset.mem_image_of_mem _ hDR)⟩

/-- Cut-selection operator greedily selecting up to `maxCuts` smallest-cardinality cuts. -/
noncomputable def selectSmallestCuts {k : Type*} (Cs : Finset (Finset k)) :
    ℕ → Finset (Finset k)
  | 0 => ∅
  | n + 1 =>
    let _ : DecidableEq k := Classical.decEq k
    let prev := selectSmallestCuts Cs n
    let rem := Cs \ prev
    @dite _ rem.Nonempty (Classical.propDecidable _)
      (fun h ↦ insert (Classical.choose (exists_min_card_mem_cuts h)) prev) (fun _ ↦ prev)
lemma selectSmallestCuts_zero {k : Type*} (Cs : Finset (Finset k)) :
    selectSmallestCuts Cs 0 = ∅ := rfl
private lemma selectSmallestCuts_succ {k : Type*} (Cs : Finset (Finset k)) (n : ℕ) :
    selectSmallestCuts Cs (n + 1) =
      let _ : DecidableEq k := Classical.decEq k
      let prev := selectSmallestCuts Cs n
      let rem := Cs \ prev
      @dite _ rem.Nonempty (Classical.propDecidable _)
        (fun h ↦ insert (Classical.choose (exists_min_card_mem_cuts h)) prev)
        (fun _ ↦ prev) := rfl

private theorem selectSmallestCuts_spec {k : Type*} (Cs : Finset (Finset k)) (maxCuts : ℕ) :
    selectSmallestCuts Cs maxCuts ⊆ Cs ∧
      (selectSmallestCuts Cs maxCuts).card = min maxCuts Cs.card ∧
      ∀ C₁ ∈ selectSmallestCuts Cs maxCuts, ∀ C₂ ∈ Cs,
        C₂ ∉ selectSmallestCuts Cs maxCuts → C₁.card ≤ C₂.card := by
  let _ : DecidableEq k := Classical.decEq k
  induction maxCuts with
  | zero =>
    exact ⟨Finset.empty_subset Cs, by simp [selectSmallestCuts_zero],
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | succ n ih =>
    rcases ih with ⟨hsub, hcard, hmin⟩
    rw [selectSmallestCuts_succ]; dsimp only; split_ifs with hrem
    · have hspec := Classical.choose_spec (exists_min_card_mem_cuts hrem)
      set c₀ := Classical.choose (exists_min_card_mem_cuts hrem)
      rcases Finset.mem_sdiff.mp hspec.1 with ⟨hc₀Cs, hc₀NotPrev⟩
      have hlt : (selectSmallestCuts Cs n).card < Cs.card :=
        Finset.card_lt_card (ssubset_of_subset_not_subset hsub fun h ↦ hc₀NotPrev (h hc₀Cs))
      have hnext_card := Finset.card_insert_of_notMem hc₀NotPrev
      refine ⟨Finset.insert_subset_iff.mpr ⟨hc₀Cs, hsub⟩, by omega,
        fun C₁ hC₁ C₂ hC₂Cs hC₂NotNext ↦ ?_⟩
      have hC₂NotPrev : C₂ ∉ selectSmallestCuts Cs n :=
        fun hp ↦ hC₂NotNext (Finset.mem_insert_of_mem hp)
      rcases Finset.mem_insert.mp hC₁ with rfl | hC₁Prev
      · exact hspec.2 C₂ (Finset.mem_sdiff.mpr ⟨hC₂Cs, hC₂NotPrev⟩)
      · exact hmin C₁ hC₁Prev C₂ hC₂Cs hC₂NotPrev
    · have hEq : selectSmallestCuts Cs n = Cs := Finset.Subset.antisymm hsub fun D hDCs ↦ by
        by_contra hNot; exact hrem ⟨D, Finset.mem_sdiff.mpr ⟨hDCs, hNot⟩⟩
      rw [hEq] at hcard ⊢
      exact ⟨Finset.Subset.refl Cs, by omega, fun _ _ _ hCs hNotCs ↦ False.elim (hNotCs hCs)⟩

/-- `selectSmallestCuts Cs maxCuts` is always a subset of `Cs`. -/
theorem selectSmallestCuts_subset {k : Type*} (Cs : Finset (Finset k)) (maxCuts : ℕ) :
    selectSmallestCuts Cs maxCuts ⊆ Cs := (selectSmallestCuts_spec Cs maxCuts).1

/-- `selectSmallestCuts Cs maxCuts` has exact cardinality `min maxCuts Cs.card`. -/
theorem card_selectSmallestCuts {k : Type*} (Cs : Finset (Finset k)) (maxCuts : ℕ) :
    (selectSmallestCuts Cs maxCuts).card = min maxCuts Cs.card :=
  (selectSmallestCuts_spec Cs maxCuts).2.1

/-- `selectSmallestCuts Cs maxCuts` returns at most `maxCuts` subsystems. -/
theorem card_selectSmallestCuts_le {k : Type*} (Cs : Finset (Finset k)) (maxCuts : ℕ) :
    (selectSmallestCuts Cs maxCuts).card ≤ maxCuts := by
  rw [card_selectSmallestCuts]; exact Nat.min_le_left maxCuts Cs.card

/-- Whenever `Cs` is nonempty and `0 < maxCuts`, `selectSmallestCuts Cs maxCuts` is nonempty. -/
theorem selectSmallestCuts_nonempty {k : Type*} {Cs : Finset (Finset k)} (hCs : Cs.Nonempty)
    {maxCuts : ℕ} (hmax : 0 < maxCuts) : (selectSmallestCuts Cs maxCuts).Nonempty := by
  rw [← Finset.card_pos, card_selectSmallestCuts]; exact lt_min hmax hCs.card_pos

/-- **Cardinality optimality of `selectSmallestCuts`.** Every selected cut has cardinality at most
every unselected cut in `Cs`. -/
theorem card_le_of_mem_selectSmallestCuts {k : Type*} {Cs : Finset (Finset k)} {maxCuts : ℕ}
    {C₁ C₂ : Finset k} (hC₁ : C₁ ∈ selectSmallestCuts Cs maxCuts) (hC₂ : C₂ ∈ Cs)
    (hNot : C₂ ∉ selectSmallestCuts Cs maxCuts) : C₁.card ≤ C₂.card :=
  (selectSmallestCuts_spec Cs maxCuts).2.2 C₁ hC₁ C₂ hC₂ hNot

/-- Relative density `|C| / |k|` of a subsystem cut `C : Finset k`. -/
noncomputable def cutDensity {k : Type*} [Fintype k] (C : Finset k) : ℝ :=
  (C.card : ℝ) / (Fintype.card k : ℝ)
lemma cutDensity_def {k : Type*} [Fintype k] (C : Finset k) :
    cutDensity C = (C.card : ℝ) / (Fintype.card k : ℝ) := rfl
@[simp, grind =] lemma cutDensity_apply {k : Type*} [Fintype k] (C : Finset k) :
    cutDensity C = (C.card : ℝ) / (Fintype.card k : ℝ) := rfl

/-- `cutDensity C` is nonnegative. -/
theorem cutDensity_nonneg {k : Type*} [Fintype k] (C : Finset k) : 0 ≤ cutDensity C :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `cutDensity C` is bounded above by `1`. -/
theorem cutDensity_le_one {k : Type*} [Fintype k] (C : Finset k) : cutDensity C ≤ 1 := by
  rw [cutDensity_apply]
  rcases Nat.eq_zero_or_pos (Fintype.card k) with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (by exact_mod_cast Finset.card_le_univ C)

/-- Cut-selection operator filtering `Cs` to cuts of relative density at most `ρ`. -/
noncomputable def selectDensityBoundedCuts {k : Type*} [Fintype k] (Cs : Finset (Finset k))
    (ρ : ℝ) : Finset (Finset k) :=
  @Finset.filter (Finset k) (fun C ↦ cutDensity C ≤ ρ) (Classical.decPred _) Cs
lemma selectDensityBoundedCuts_def {k : Type*} [Fintype k] (Cs : Finset (Finset k)) (ρ : ℝ) :
    selectDensityBoundedCuts Cs ρ =
      @Finset.filter (Finset k) (fun C ↦ cutDensity C ≤ ρ) (Classical.decPred _) Cs := rfl
@[simp, grind =] lemma mem_selectDensityBoundedCuts_iff {k : Type*} [Fintype k]
    {Cs : Finset (Finset k)} {ρ : ℝ} {C : Finset k} :
    C ∈ selectDensityBoundedCuts Cs ρ ↔ C ∈ Cs ∧ cutDensity C ≤ ρ :=
  @Finset.mem_filter (Finset k) (fun C ↦ cutDensity C ≤ ρ) (Classical.decPred _) Cs C

/-- `selectDensityBoundedCuts Cs ρ` is always a subset of `Cs`. -/
theorem selectDensityBoundedCuts_subset {k : Type*} [Fintype k] (Cs : Finset (Finset k)) (ρ : ℝ) :
    selectDensityBoundedCuts Cs ρ ⊆ Cs := fun _ h ↦ (mem_selectDensityBoundedCuts_iff.mp h).1

/-- Every cut retained by `selectDensityBoundedCuts Cs ρ` satisfies `cutDensity C ≤ ρ`. -/
theorem cutDensity_le_of_mem_selectDensityBoundedCuts {k : Type*} [Fintype k]
    {Cs : Finset (Finset k)} {ρ : ℝ} {C : Finset k} (hC : C ∈ selectDensityBoundedCuts Cs ρ) :
    cutDensity C ≤ ρ := (mem_selectDensityBoundedCuts_iff.mp hC).2

/-- Sharpness witness on `loopExampleS`: since the unique MIS of `loopExampleBadIndicator` is
`Finset.univ` (density `1`), any density cap `ρ < 1` (e.g. `ρ = 1/2`) discards every cut. -/
theorem selectDensityBoundedCuts_loopExample_univ_eq_empty :
    selectDensityBoundedCuts ({Finset.univ} : Finset (Finset (Fin 3))) (1 / 2) = ∅ := by
  ext C
  simp only [mem_selectDensityBoundedCuts_iff, Finset.mem_singleton, Finset.notMem_empty,
    iff_false, not_and]
  rintro rfl; norm_num [cutDensity]

/-! ### 2. Finite Termination and Total Recursive Combinatorial Benders' Solver -/

/-- Remaining unblocked binary indicator vectors satisfying all cuts in `cuts`. -/
def unblockedBinarySet {k : Type*} (cuts : Finset ((k → ℝ) × Finset k)) : Set (k → ℝ) :=
  {a | Optimization.IsBinaryVec a ∧ ∀ cut ∈ cuts, 1 ≤ cbCutLHS cut.1 cut.2 a}
lemma unblockedBinarySet_def {k : Type*} (cuts : Finset ((k → ℝ) × Finset k)) :
    unblockedBinarySet cuts =
      {a | Optimization.IsBinaryVec a ∧ ∀ cut ∈ cuts, 1 ≤ cbCutLHS cut.1 cut.2 a} := rfl
@[simp, grind =] lemma mem_unblockedBinarySet_iff {k : Type*}
    {cuts : Finset ((k → ℝ) × Finset k)} {a : k → ℝ} :
    a ∈ unblockedBinarySet cuts ↔
      Optimization.IsBinaryVec a ∧ ∀ cut ∈ cuts, 1 ≤ cbCutLHS cut.1 cut.2 a := Iff.rfl

/-- Appending any nonempty family `Cs` of cuts generated at an unblocked binary vector `a` strictly
decreases `(unblockedBinarySet cuts).ncard`. -/
lemma ncard_unblockedBinarySet_lt_of_add_cuts {k : Type*} [Finite k]
    [DecidableEq (k → ℝ)] [DecidableEq k] {cuts : Finset ((k → ℝ) × Finset k)} {a : k → ℝ}
    (ha : a ∈ unblockedBinarySet cuts) {Cs : Finset (Finset k)} (hCs : Cs.Nonempty) :
    (unblockedBinarySet (cuts ∪ Cs.image (fun C ↦ (a, C)))).ncard <
      (unblockedBinarySet cuts).ncard := by
  have hFin : (unblockedBinarySet cuts).Finite :=
    (Optimization.finite_isBinaryVec k).subset fun _ h ↦ h.1
  have hSub : unblockedBinarySet (cuts ∪ Cs.image (fun C ↦ (a, C))) ⊆ unblockedBinarySet cuts :=
    fun x ⟨hxBin, hxCuts⟩ ↦ ⟨hxBin, fun cut hmem ↦ hxCuts cut (Finset.mem_union_left _ hmem)⟩
  obtain ⟨C₀, hC₀⟩ := hCs
  have haNot : a ∉ unblockedBinarySet (cuts ∪ Cs.image (fun C ↦ (a, C))) := fun ⟨_, hcuts'⟩ ↦ by
    have hge := hcuts' (a, C₀) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hC₀))
    rw [cbCutLHS_self_eq_zero] at hge; linarith
  exact Set.ncard_lt_ncard (ssubset_of_subset_not_subset hSub fun h ↦ haNot (h ha)) hFin

section SolverSection

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- **Finite termination of the Combinatorial Benders' cutting-plane loop.** For any iterate
sequence `(cuts t, v t, a t)` solving the cut-augmented master problem where all accumulated cuts
are valid infeasible-subsystem cuts and every non-terminal step `s` adds at least one cut `(a s, C)`
present at all future steps `t > s`, non-terminal binary indicators `a t` are pairwise distinct,
there are at most `2 ^ Fintype.card k` non-terminal steps, and termination occurs at
`T ≤ 2 ^ Fintype.card k` at a global `ll-FBA` optimum. -/
theorem combinatorialBenders_finite_termination {S : Matrix m n ℝ} {ι : k ↪ n} {l u c : n → ℝ}
    {ε : ℝ} (cuts : ℕ → Finset ((k → ℝ) × Finset k)) (v : ℕ → n → ℝ) (a : ℕ → k → ℝ)
    (hValid : ∀ t, ∀ cut ∈ cuts t, Optimization.IsBinaryVec cut.1 ∧
      IsInfeasibleSubsystem S ι ε cut.1 cut.2)
    (hOpt : ∀ t, IsCutMasterOptimal S ι l u c (cuts t) (v t) (a t))
    (hStep : ∀ s t, s < t →
      (¬ ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε (a s) Δμ μ) →
        ∃ C : Finset k, (a s, C) ∈ cuts t) :
    let nonterm : Set ℕ :=
      {t | ¬ ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε (a t) Δμ μ}
    Set.InjOn a nonterm ∧ nonterm.Finite ∧ nonterm.ncard ≤ 2 ^ Fintype.card k ∧
      ∃ T ≤ 2 ^ Fintype.card k,
        (∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε (a T) Δμ μ ∧
          IsIndicatorFeasible S ι l u ε (v T) (a T) Δμ μ) ∧
          IsLooplessOptimal S ι l u c ε (v T) := by
  intro nonterm
  have haBin (t : ℕ) : Optimization.IsBinaryVec (a t) :=
    (isMasterIndicatorFeasible_iff.mp
      (isCutMasterFeasible_iff.mp (isCutMasterOptimal_iff.mp (hOpt t)).1).1).2.1
  have hInj : Set.InjOn a nonterm := fun s hs t ht hEq ↦ by
    rcases lt_trichotomy s t with hst | rfl | hts
    · obtain ⟨C, hC⟩ := hStep s t hst hs
      have hge := (isCutMasterFeasible_iff.mp (isCutMasterOptimal_iff.mp (hOpt t)).1).2 (a s, C) hC
      rw [← hEq, cbCutLHS_self_eq_zero] at hge; linarith
    · rfl
    · obtain ⟨C, hC⟩ := hStep t s hts ht
      have hge := (isCutMasterFeasible_iff.mp (isCutMasterOptimal_iff.mp (hOpt s)).1).2 (a t, C) hC
      rw [hEq, cbCutLHS_self_eq_zero] at hge; linarith
  have hBinFin := Optimization.finite_isBinaryVec k
  have hFin : nonterm.Finite := hBinFin.of_injOn (fun t _ ↦ haBin t) hInj
  have hCard : nonterm.ncard ≤ 2 ^ Fintype.card k :=
    (Set.ncard_le_ncard_of_injOn a (fun t _ ↦ haBin t) hInj hBinFin).trans
      (Optimization.ncard_isBinaryVec_le k)
  have hEx : ∃ T ≤ 2 ^ Fintype.card k,
      ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε (a T) Δμ μ := by
    by_contra hNo; push Not at hNo
    have hSub : (Finset.range (2 ^ Fintype.card k + 1) : Set ℕ) ⊆ nonterm := fun t ht ⟨Δμ, μ, hsp⟩ ↦
      hNo t (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp ht))) Δμ μ hsp
    have hLe := Set.ncard_le_ncard hSub hFin
    rw [Set.ncard_coe_finset, Finset.card_range] at hLe; omega
  obtain ⟨T, hTle, Δμ, μ, hsp⟩ := hEx
  have hTerm := isLooplessOptimal_of_isCutMasterOptimal_of_isSubproblemFeasible
    (hValid T) (hOpt T) hsp
  exact ⟨hInj, hFin, hCard, T, hTle, ⟨Δμ, μ, hsp, hTerm.1⟩, hTerm.2⟩

/-- Single-step functional of the well-founded Combinatorial Benders' recursion. -/
noncomputable def combinatorialBendersStep (S : Matrix m n ℝ) (ι : k ↪ n) (l u c : n → ℝ)
    (ε : ℝ) (budget : ℕ) (cuts : Finset ((k → ℝ) × Finset k))
    (rec : ∀ cuts' : Finset ((k → ℝ) × Finset k),
      (unblockedBinarySet cuts').ncard < (unblockedBinarySet cuts).ncard →
        Option ((n → ℝ) × (k → ℝ) × (k → ℝ) × (m → ℝ))) :
    Option ((n → ℝ) × (k → ℝ) × (k → ℝ) × (m → ℝ)) :=
  let _ : DecidableEq (k → ℝ) := Classical.decEq _
  let _ : DecidableEq k := Classical.decEq k
  @dite _ (cutMasterFluxSet S ι l u cuts).Nonempty (Classical.propDecidable _)
    (fun hmne ↦
      let hex := exists_isCutMasterOptimal_of_nonempty c hmne
      let v := Classical.choose hex
      let a := Classical.choose (Classical.choose_spec hex)
      let hopt := Classical.choose_spec (Classical.choose_spec hex)
      let Cs := computeMIS S ι ε a budget
      @dite _ Cs.Nonempty (Classical.propDecidable _)
        (fun hCs ↦
          let ha : a ∈ unblockedBinarySet cuts :=
            ⟨(isMasterIndicatorFeasible_iff.mp (isCutMasterFeasible_iff.mp
              (isCutMasterOptimal_iff.mp hopt).1).1).2.1,
             (isCutMasterFeasible_iff.mp (isCutMasterOptimal_iff.mp hopt).1).2⟩
          rec (cuts ∪ Cs.image (fun C ↦ (a, C)))
            (ncard_unblockedBinarySet_lt_of_add_cuts ha hCs))
        (fun _ ↦
          @dite _ (∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε a Δμ μ)
            (Classical.propDecidable _)
            (fun hsp ↦
              some (v, a, Classical.choose hsp, Classical.choose (Classical.choose_spec hsp)))
            (fun _ ↦ none)))
    (fun _ ↦ none)

/-- Recursive Combinatorial Benders' loop over an initial cut pool `cuts`. -/
noncomputable def combinatorialBendersLoop (S : Matrix m n ℝ) (ι : k ↪ n) (l u c : n → ℝ)
    (ε : ℝ) (budget : ℕ) (cuts : Finset ((k → ℝ) × Finset k)) :
    Option ((n → ℝ) × (k → ℝ) × (k → ℝ) × (m → ℝ)) :=
  WellFounded.fix
    (InvImage.wf (fun cs : Finset ((k → ℝ) × Finset k) ↦ (unblockedBinarySet cs).ncard)
      wellFounded_lt)
    (combinatorialBendersStep S ι l u c ε budget) cuts

/-- Total well-founded Combinatorial Benders' solver starting from an empty cut pool `cuts = ∅`. -/
noncomputable def combinatorialBendersSolve (S : Matrix m n ℝ) (ι : k ↪ n) (l u c : n → ℝ)
    (ε : ℝ) (budget : ℕ) : Option ((n → ℝ) × (k → ℝ) × (k → ℝ) × (m → ℝ)) :=
  combinatorialBendersLoop S ι l u c ε budget ∅
lemma combinatorialBendersSolve_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u c : n → ℝ)
    (ε : ℝ) (budget : ℕ) :
    combinatorialBendersSolve S ι l u c ε budget =
      combinatorialBendersLoop S ι l u c ε budget ∅ := rfl

/-- Joint soundness and completeness invariant of `combinatorialBendersLoop` under valid cuts. -/
private theorem combinatorialBendersLoop_spec {S : Matrix m n ℝ} {ι : k ↪ n} {l u c : n → ℝ}
    {ε : ℝ} (hε : 0 < ε) {budget : ℕ} (hbudget : 0 < budget)
    (cuts : Finset ((k → ℝ) × Finset k))
    (hValid : ∀ cut ∈ cuts, Optimization.IsBinaryVec cut.1 ∧
      IsInfeasibleSubsystem S ι ε cut.1 cut.2) :
    (combinatorialBendersLoop S ι l u c ε budget cuts = none ↔
      looplessFluxSet S ι l u ε = ∅) ∧
      ∀ v a Δμ μ,
        combinatorialBendersLoop S ι l u c ε budget cuts = some (v, a, Δμ, μ) →
          IsIndicatorFeasible S ι l u ε v a Δμ μ ∧ IsLooplessOptimal S ι l u c ε v := by
  let wf := InvImage.wf (fun cs : Finset ((k → ℝ) × Finset k) ↦ (unblockedBinarySet cs).ncard)
    wellFounded_lt
  induction cuts using wf.induction with
  | h cuts ih =>
    let _ : DecidableEq (k → ℝ) := Classical.decEq _
    let _ : DecidableEq k := Classical.decEq k
    unfold combinatorialBendersLoop; rw [WellFounded.fix_eq]; dsimp only [combinatorialBendersStep]
    split_ifs with hmne hCs hsp
    · set hex := exists_isCutMasterOptimal_of_nonempty c hmne
      set a := Classical.choose (Classical.choose_spec hex)
      have hopt : IsCutMasterOptimal S ι l u c cuts (Classical.choose hex) a :=
        Classical.choose_spec (Classical.choose_spec hex)
      have haBin := (isMasterIndicatorFeasible_iff.mp (isCutMasterFeasible_iff.mp
        (isCutMasterOptimal_iff.mp hopt).1).1).2.1
      have ha : a ∈ unblockedBinarySet cuts :=
        ⟨haBin, (isCutMasterFeasible_iff.mp (isCutMasterOptimal_iff.mp hopt).1).2⟩
      refine ih _ (ncard_unblockedBinarySet_lt_of_add_cuts ha hCs) fun cut hmem ↦ ?_
      rcases Finset.mem_union.mp hmem with hOld | hNew
      · exact hValid cut hOld
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hNew
        exact ⟨haBin, (isMinimalInfeasibleSubsystem_of_mem_computeMIS hε haBin hC).1⟩
    · set hex := exists_isCutMasterOptimal_of_nonempty c hmne
      have hopt := Classical.choose_spec (Classical.choose_spec hex)
      have hsp₀ := Classical.choose_spec (Classical.choose_spec hsp)
      have hRes := isLooplessOptimal_of_isCutMasterOptimal_of_isSubproblemFeasible hValid hopt hsp₀
      refine ⟨⟨False.elim, fun hemp ↦ ?_⟩, fun v' a' Δμ' μ' hEq ↦ ?_⟩
      · exact False.elim (Set.Nonempty.ne_empty ⟨_, (isLooplessOptimal_iff.mp hRes.2).1⟩ hemp)
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := Option.some.inj hEq; exact hRes
    · set hex := exists_isCutMasterOptimal_of_nonempty c hmne
      have hopt := Classical.choose_spec (Classical.choose_spec hex)
      have haBin := (isMasterIndicatorFeasible_iff.mp (isCutMasterFeasible_iff.mp
        (isCutMasterOptimal_iff.mp hopt).1).1).2.1
      exact False.elim (hsp ((computeMIS_eq_empty_iff_exists_isSubproblemFeasible
        S ι hε haBin hbudget).mp (Finset.not_nonempty_iff_eq_empty.mp hCs)))
    · have hemp : cutMasterFluxSet S ι l u cuts = ∅ := Set.not_nonempty_iff_eq_empty.mp hmne
      exact ⟨⟨fun _ ↦ looplessFluxSet_eq_empty_of_cutMasterFluxSet_eq_empty hValid hemp,
        fun _ ↦ rfl⟩, fun _ _ _ _ ↦ False.elim⟩

/-- **Infeasibility completeness and soundness of `combinatorialBendersSolve`.** For `0 < ε` and
`0 < budget`, `combinatorialBendersSolve` returns `none` iff `looplessFluxSet` is empty. -/
theorem combinatorialBendersSolve_eq_none_iff (S : Matrix m n ℝ) (ι : k ↪ n) (l u c : n → ℝ)
    {ε : ℝ} (hε : 0 < ε) {budget : ℕ} (hbudget : 0 < budget) :
    combinatorialBendersSolve S ι l u c ε budget = none ↔ looplessFluxSet S ι l u ε = ∅ :=
  (combinatorialBendersLoop_spec hε hbudget ∅
    fun _ h ↦ False.elim (Finset.notMem_empty _ h)).1

/-- **Optimality soundness of `combinatorialBendersSolve`.** For `0 < ε` and `0 < budget`, whenever
`combinatorialBendersSolve` returns `some (v, a, Δμ, μ)`, `(v, a, Δμ, μ)` is indicator-feasible and
`v` is globally optimal for `ll-FBA`. -/
theorem combinatorialBendersSolve_eq_some {S : Matrix m n ℝ} {ι : k ↪ n} {l u c : n → ℝ}
    {ε : ℝ} (hε : 0 < ε) {budget : ℕ} (hbudget : 0 < budget) {v : n → ℝ} {a Δμ : k → ℝ}
    {μ : m → ℝ} (h : combinatorialBendersSolve S ι l u c ε budget = some (v, a, Δμ, μ)) :
    IsIndicatorFeasible S ι l u ε v a Δμ μ ∧ IsLooplessOptimal S ι l u c ε v :=
  (combinatorialBendersLoop_spec hε hbudget ∅
    fun _ hm ↦ False.elim (Finset.notMem_empty _ hm)).2 v a Δμ μ h

end SolverSection

/-! ### 3. Enzyme-Constrained `ll-FBA` and Worked Benchmark Walkthroughs -/

section EnzymeLoopless

variable {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Enzyme-constrained loopless FBA feasibility combining `IsEnzymeFBAFeasible` and
`IsLooplessFeasible`. -/
def IsEnzymeLooplessFeasible (S : Matrix m n ℝ) (ι : k ↪ n) (l u kcat E : n → ℝ) (ε : ℝ)
    (v e : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ) : Prop :=
  IsEnzymeFBAFeasible S l u kcat E v e ∧ IsLooplessFeasible S ι l u ε v Δμ μ
lemma isEnzymeLooplessFeasible_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u kcat E : n → ℝ) (ε : ℝ)
    (v e : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ) :
    IsEnzymeLooplessFeasible S ι l u kcat E ε v e Δμ μ =
      (IsEnzymeFBAFeasible S l u kcat E v e ∧ IsLooplessFeasible S ι l u ε v Δμ μ) := rfl
@[simp, grind =] lemma isEnzymeLooplessFeasible_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u kcat E : n → ℝ} {ε : ℝ} {v e : n → ℝ} {Δμ : k → ℝ} {μ : m → ℝ} :
    IsEnzymeLooplessFeasible S ι l u kcat E ε v e Δμ μ ↔
      IsEnzymeFBAFeasible S l u kcat E v e ∧ IsLooplessFeasible S ι l u ε v Δμ μ := Iff.rfl

/-- Flux-space projection of enzyme-constrained `ll-FBA`. -/
def enzymeLooplessFluxSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u kcat E : n → ℝ) (ε : ℝ) :
    Set (n → ℝ) :=
  {v | ∃ (e : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ), IsEnzymeLooplessFeasible S ι l u kcat E ε v e Δμ μ}
lemma enzymeLooplessFluxSet_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u kcat E : n → ℝ) (ε : ℝ) :
    enzymeLooplessFluxSet S ι l u kcat E ε =
      {v | ∃ (e : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ),
        IsEnzymeLooplessFeasible S ι l u kcat E ε v e Δμ μ} := rfl
@[simp, grind =] lemma mem_enzymeLooplessFluxSet_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u kcat E : n → ℝ} {ε : ℝ} {v : n → ℝ} :
    v ∈ enzymeLooplessFluxSet S ι l u kcat E ε ↔
      ∃ (e : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ),
        IsEnzymeLooplessFeasible S ι l u kcat E ε v e Δμ μ := Iff.rfl

/-- Optimality of `v` for enzyme-constrained `ll-FBA` maximizing `c ⬝ᵥ w`. -/
def IsEnzymeLooplessOptimal (S : Matrix m n ℝ) (ι : k ↪ n) (l u kcat E c : n → ℝ) (ε : ℝ)
    (v : n → ℝ) : Prop :=
  v ∈ enzymeLooplessFluxSet S ι l u kcat E ε ∧
    IsMaxOn (fun w : n → ℝ ↦ c ⬝ᵥ w) (enzymeLooplessFluxSet S ι l u kcat E ε) v
lemma isEnzymeLooplessOptimal_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u kcat E c : n → ℝ) (ε : ℝ)
    (v : n → ℝ) :
    IsEnzymeLooplessOptimal S ι l u kcat E c ε v =
      (v ∈ enzymeLooplessFluxSet S ι l u kcat E ε ∧
        IsMaxOn (fun w : n → ℝ ↦ c ⬝ᵥ w) (enzymeLooplessFluxSet S ι l u kcat E ε) v) := rfl
@[simp, grind =] lemma isEnzymeLooplessOptimal_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u kcat E c : n → ℝ} {ε : ℝ} {v : n → ℝ} :
    IsEnzymeLooplessOptimal S ι l u kcat E c ε v ↔
      v ∈ enzymeLooplessFluxSet S ι l u kcat E ε ∧
        ∀ w ∈ enzymeLooplessFluxSet S ι l u kcat E ε, c ⬝ᵥ w ≤ c ⬝ᵥ v :=
  and_congr_right fun _ ↦ isMaxOn_iff

/-- Every enzyme-constrained loopless flux distribution belongs to `looplessFluxSet S ι l u ε`. -/
theorem enzymeLooplessFluxSet_subset_looplessFluxSet (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u kcat E : n → ℝ) (ε : ℝ) :
    enzymeLooplessFluxSet S ι l u kcat E ε ⊆ looplessFluxSet S ι l u ε :=
  fun _ ⟨_, Δμ, μ, _, hll⟩ ↦ ⟨Δμ, μ, hll⟩

/-- **Bound-tightening reduction of enzyme-constrained `ll-FBA`.** Under positive turnover numbers
`∀ j, 0 < kcat j`, `enzymeLooplessFluxSet` coincides with `looplessFluxSet` under tightened bounds
`max (l j) 0` and `min (u j) (kcat j * E j)`. -/
theorem enzymeLooplessFluxSet_eq_looplessFluxSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    {kcat : n → ℝ} (hkcat : ∀ j : n, 0 < kcat j) (E : n → ℝ) (ε : ℝ) :
    enzymeLooplessFluxSet S ι l u kcat E ε =
      looplessFluxSet S ι (fun j ↦ max (l j) 0) (fun j ↦ min (u j) (kcat j * E j)) ε := by
  ext v
  simp only [mem_enzymeLooplessFluxSet_iff, isEnzymeLooplessFeasible_iff, mem_looplessFluxSet_iff]
  constructor
  · rintro ⟨e, Δμ, μ, he, hll⟩
    have hfba' := (exists_isEnzymeFBAFeasible_iff S l u hkcat E v).mp ⟨e, he⟩
    rcases isLooplessFeasible_iff.mp hll with ⟨_, htc, hpot⟩
    exact ⟨Δμ, μ, isLooplessFeasible_iff.mpr ⟨hfba', htc, hpot⟩⟩
  · rintro ⟨Δμ, μ, hll'⟩
    rcases isLooplessFeasible_iff.mp hll' with ⟨hfba', htc, hpot⟩
    obtain ⟨e, he⟩ := (exists_isEnzymeFBAFeasible_iff S l u hkcat E v).mpr hfba'
    rcases isFBAFeasible_iff.mp hfba' with ⟨hSv, hl, hu⟩
    have hfba : IsFBAFeasible S l u v := isFBAFeasible_iff.mpr
      ⟨hSv, fun j ↦ (le_max_left _ _).trans (hl j), fun j ↦ (hu j).trans (min_le_left _ _)⟩
    exact ⟨e, Δμ, μ, he, isLooplessFeasible_iff.mpr ⟨hfba, htc, hpot⟩⟩

/-- Equivalence of enzyme-constrained `ll-FBA` optimality and `ll-FBA` optimality under tightened
bounds when `∀ j, 0 < kcat j`. -/
theorem isEnzymeLooplessOptimal_iff_isLooplessOptimal (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) {kcat : n → ℝ} (hkcat : ∀ j : n, 0 < kcat j) (E c : n → ℝ) (ε : ℝ)
    (v : n → ℝ) :
    IsEnzymeLooplessOptimal S ι l u kcat E c ε v ↔
      IsLooplessOptimal S ι (fun j ↦ max (l j) 0) (fun j ↦ min (u j) (kcat j * E j)) c ε v := by
  rw [isEnzymeLooplessOptimal_def, isLooplessOptimal_def,
    enzymeLooplessFluxSet_eq_looplessFluxSet S ι l u hkcat E ε]

end EnzymeLoopless

/-- **Iteration 0 on `loopExampleS`:** `(loopExampleFBAOpt, loopExampleBadIndicator)` solves the
uncut master problem with objective `40`, and `computeMIS` identifies `{Finset.univ}`. -/
theorem loopExample_combinatorialBenders_iter0 :
    IsMasterIndicatorOptimal loopExampleS loopExampleInternal loopExampleLower loopExampleUpper
      loopExampleObj loopExampleFBAOpt loopExampleBadIndicator ∧
      loopExampleObj ⬝ᵥ loopExampleFBAOpt = 40 ∧
      computeMIS loopExampleS loopExampleInternal 1 loopExampleBadIndicator 1 =
        {Finset.univ} := by
  refine ⟨isMasterIndicatorOptimal_iff_isFBAOptimal.mpr
    ⟨isMasterIndicatorFeasible_iff.mpr ⟨isFBAOptimal_loopExampleFBAOpt.1,
      isBinaryVec_loopExampleBadIndicator,
      fun i ↦ (loopExampleFBAOpt_indicator_compatible.2 i).1,
      fun i ↦ (loopExampleFBAOpt_indicator_compatible.2 i).2⟩, isFBAOptimal_loopExampleFBAOpt⟩,
    loopExampleObj_dotProduct_fbaOpt, ?_⟩
  classical
  rw [computeMIS_def]; dsimp only
  have hSing := misDualPolyhedron_loopExample_eq_singleton
  have hne : (misDualPolyhedron loopExampleS loopExampleInternal 1
      loopExampleBadIndicator).Nonempty := hSing ▸ Set.singleton_nonempty _
  have hc : (if h : (misDualPolyhedron loopExampleS loopExampleInternal 1
      loopExampleBadIndicator).Nonempty then
      (Finset.range 1).image fun t ↦ dualSupport (Classical.choose
        (exists_mem_extremePoints_isMaxOn_misDualPolyhedron h
          (@dite _ (t < Fintype.card (Fin 3)) (Nat.decLt t (Fintype.card (Fin 3)))
            (fun ht ↦ misSearchWeight ((Fintype.equivFin (Fin 3)).symm ⟨t, ht⟩))
            (fun _ ↦ 0)))) else ∅) = {Finset.univ} := by
    simp only [hne, ↓reduceDIte]
    have hmem : Classical.choose (exists_mem_extremePoints_isMaxOn_misDualPolyhedron hne
        (@dite _ (0 < Fintype.card (Fin 3)) (Nat.decLt 0 (Fintype.card (Fin 3)))
          (fun ht ↦ misSearchWeight ((Fintype.equivFin (Fin 3)).symm ⟨0, ht⟩))
          (fun _ ↦ 0))) = loopExampleMISVertex := by
      have hx := (Classical.choose_spec (exists_mem_extremePoints_isMaxOn_misDualPolyhedron hne
        (@dite _ (0 < Fintype.card (Fin 3)) (Nat.decLt 0 (Fintype.card (Fin 3)))
          (fun ht ↦ misSearchWeight ((Fintype.equivFin (Fin 3)).symm ⟨0, ht⟩))
          (fun _ ↦ 0)))).1.1
      rw [← Set.mem_singleton_iff, ← hSing]; exact hx
    ext C
    rw [Finset.mem_image, Finset.mem_singleton]
    refine ⟨?_, fun hC ↦ ⟨0, by simp, by rw [hC, hmem, dualSupport_loopExampleMISVertex]⟩⟩
    rintro ⟨t, ht, rfl⟩
    obtain rfl : t = 0 := Finset.mem_singleton.mp (by simpa using ht)
    rw [hmem, dualSupport_loopExampleMISVertex]
  simpa using hc

private lemma loopExampleS_row0 {w : Fin 5 → ℝ} (hSw : loopExampleS *ᵥ w = 0) :
    w 0 - w 1 - w 3 = 0 := by
  have h := congrFun hSw 0
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_five, loopExampleS_apply] at h
  norm_num at h; linarith

private lemma loopExampleS_row1 {w : Fin 5 → ℝ} (hSw : loopExampleS *ᵥ w = 0) :
    w 1 - w 2 = 0 := by
  have h := congrFun hSw 1
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_five, loopExampleS_apply] at h
  norm_num at h; linarith

private lemma loopExampleObj_dot {w : Fin 5 → ℝ} :
    loopExampleObj ⬝ᵥ w = w 1 + w 2 + w 3 := by
  simp only [dotProduct, Fin.sum_univ_five, loopExampleObj_apply]
  norm_num

/-- **Iteration 1 on `loopExampleS`:** adding `(loopExampleBadIndicator, Finset.univ)` makes
`(loopExampleLooplessOpt, ![1, 1, 1])` optimal with objective `20`, `computeMIS` returns `∅`, and
`loopExampleLooplessOpt` is globally optimal for `ll-FBA`. -/
theorem loopExample_combinatorialBenders_iter1 :
    IsCutMasterOptimal loopExampleS loopExampleInternal loopExampleLower loopExampleUpper
      loopExampleObj {(loopExampleBadIndicator, Finset.univ)} loopExampleLooplessOpt ![1, 1, 1] ∧
      computeMIS loopExampleS loopExampleInternal 1 ![1, 1, 1] 1 = ∅ ∧
      IsLooplessOptimal loopExampleS loopExampleInternal loopExampleLower loopExampleUpper
        loopExampleObj 1 loopExampleLooplessOpt := by
  have ha111 : Optimization.IsBinaryVec (![1, 1, 1] : Fin 3 → ℝ) :=
    Optimization.isBinaryVec_iff.mpr fun i ↦ by fin_cases i <;> exact Optimization.isBinary_one
  have hfbaL : IsFBAFeasible loopExampleS loopExampleLower loopExampleUpper
      loopExampleLooplessOpt :=
    (isLooplessFeasible_iff.mp
      isLooplessOptimal_loopExampleLooplessOpt.1.choose_spec.choose_spec).1
  have hfeas : IsCutMasterFeasible loopExampleS loopExampleInternal loopExampleLower
      loopExampleUpper {(loopExampleBadIndicator, Finset.univ)}
      loopExampleLooplessOpt ![1, 1, 1] := by
    refine isCutMasterFeasible_iff.mpr ⟨isMasterIndicatorFeasible_iff.mpr ⟨hfbaL, ha111,
      fun i _ ↦ ?_, fun i hi ↦ by fin_cases i <;> norm_num at hi⟩, fun cut hcut ↦ ?_⟩
    · fin_cases i <;> simp only [loopExampleInternal_apply, loopExampleLooplessOpt_apply] <;>
        norm_num
    · rw [Finset.mem_singleton.mp hcut]
      exact (one_le_noGoodCutLHS_iff_ne isBinaryVec_loopExampleBadIndicator ha111).mpr fun hEq ↦ by
        have h2 := congrFun hEq 2
        rw [loopExampleBadIndicator_apply] at h2
        norm_num at h2
  refine ⟨isCutMasterOptimal_iff.mpr ⟨hfeas, fun w a hwa ↦ ?_⟩,
    (computeMIS_eq_empty_iff_exists_isSubproblemFeasible loopExampleS loopExampleInternal
      zero_lt_one ha111 Nat.one_pos).mpr exists_isSubproblemFeasible_loopExample_loopless,
    isLooplessOptimal_loopExampleLooplessOpt⟩
  rw [loopExampleObj_dotProduct_looplessOpt]
  rcases isCutMasterFeasible_iff.mp hwa with ⟨hmp, hcuts⟩
  rcases isMasterIndicatorFeasible_iff.mp hmp with ⟨hfba, ha, hv1, hv0⟩
  rcases isFBAFeasible_iff.mp hfba with ⟨hSw, _, hwu⟩
  have hr0 := loopExampleS_row0 hSw
  have hr1 := loopExampleS_row1 hSw
  have hu0 : w 0 ≤ 10 := by
    have h0 := hwu 0; rw [loopExampleUpper_apply] at h0; norm_num at h0; exact h0
  rw [loopExampleObj_dot]
  have hne : a ≠ loopExampleBadIndicator :=
    (one_le_noGoodCutLHS_iff_ne isBinaryVec_loopExampleBadIndicator ha).mp
      (hcuts (loopExampleBadIndicator, Finset.univ) (Finset.mem_singleton_self _))
  rcases (Optimization.isBinary_iff (a 0)).mp (Optimization.isBinaryVec_iff.mp ha 0) with h0 | h0
  · have hw1 : w 1 ≤ 0 := hv0 0 h0; linarith
  · rcases (Optimization.isBinary_iff (a 1)).mp (Optimization.isBinaryVec_iff.mp ha 1) with h1 | h1
    · have hw2 : w 2 ≤ 0 := hv0 1 h1; linarith
    · rcases (Optimization.isBinary_iff (a 2)).mp (Optimization.isBinaryVec_iff.mp ha 2) with
        h2 | h2
      · exfalso; apply hne; ext i; rw [loopExampleBadIndicator_apply]
        fin_cases i <;> simp [h0, h1, h2]
      · have hw3 : 0 ≤ w 3 := hv1 2 h2; linarith

/-- **Zero-cut enzyme-constrained verification on `loopExampleS`:** under positive turnover
`kcat = 1` and `E = loopExampleUpper`, `loopExampleFBAOpt` is already excluded from the uncut
tightened master problem (`w 3 ≥ 0`), and `(loopExampleLooplessOpt, ![1, 1, 1])` is optimal at
Iteration 0 with zero Benders' cuts. -/
theorem loopExample_enzyme_zero_cuts :
    let lE : Fin 5 → ℝ := fun j ↦ max (loopExampleLower j) 0
    let uE : Fin 5 → ℝ := fun j ↦ min (loopExampleUpper j) (1 * loopExampleUpper j)
    loopExampleFBAOpt ∉ masterIndicatorFluxSet loopExampleS loopExampleInternal lE uE ∧
      IsMasterIndicatorOptimal loopExampleS loopExampleInternal lE uE loopExampleObj
        loopExampleLooplessOpt ![1, 1, 1] ∧
      IsEnzymeLooplessOptimal loopExampleS loopExampleInternal loopExampleLower loopExampleUpper
        (fun _ ↦ 1) loopExampleUpper loopExampleObj 1 loopExampleLooplessOpt := by
  intro lE uE
  have hkcat : ∀ j : Fin 5, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have ha111 : Optimization.IsBinaryVec (![1, 1, 1] : Fin 3 → ℝ) :=
    Optimization.isBinaryVec_iff.mpr fun i ↦ by fin_cases i <;> exact Optimization.isBinary_one
  have hL := isLooplessOptimal_loopExampleLooplessOpt.1.choose_spec.choose_spec
  have hfbaE : IsFBAFeasible loopExampleS lE uE loopExampleLooplessOpt := by
    refine isFBAFeasible_iff.mpr ⟨(isFBAFeasible_iff.mp (isLooplessFeasible_iff.mp hL).1).1,
      fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j <;> simp only [lE, loopExampleLower_apply, loopExampleLooplessOpt_apply] <;>
        norm_num
    · fin_cases j <;> simp only [uE, loopExampleUpper_apply, loopExampleLooplessOpt_apply] <;>
        norm_num
  have hmpL : IsMasterIndicatorFeasible loopExampleS loopExampleInternal lE uE
      loopExampleLooplessOpt ![1, 1, 1] := by
    refine isMasterIndicatorFeasible_iff.mpr ⟨hfbaE, ha111, fun i _ ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> simp only [loopExampleInternal_apply, loopExampleLooplessOpt_apply] <;>
        norm_num
    · fin_cases i <;> norm_num at hi
  have hfbaOptE : IsFBAOptimal loopExampleS lE uE loopExampleObj loopExampleLooplessOpt := by
    refine isFBAOptimal_iff.mpr ⟨mem_fbaFeasibleSet_iff.mpr hfbaE, fun w hw ↦ ?_⟩
    rcases isFBAFeasible_iff.mp (mem_fbaFeasibleSet_iff.mp hw) with ⟨hSw, hwl, hwu⟩
    have hr0 := loopExampleS_row0 hSw
    have hr1 := loopExampleS_row1 hSw
    have hu0 : w 0 ≤ 10 := by
      have h0 := hwu 0; simp only [uE, loopExampleUpper_apply] at h0; norm_num at h0; exact h0
    have hl3 : 0 ≤ w 3 := by
      have h3 := hwl 3; simp only [lE, loopExampleLower_apply] at h3; norm_num at h3; exact h3
    rw [loopExampleObj_dotProduct_looplessOpt, loopExampleObj_dot]; linarith
  refine ⟨fun ⟨_, hmp⟩ ↦ ?_, isMasterIndicatorOptimal_iff_isFBAOptimal.mpr ⟨hmpL, hfbaOptE⟩,
    (isEnzymeLooplessOptimal_iff_isLooplessOptimal _ _ _ _ hkcat _ _ _ _).mpr ?_⟩
  · have h3 := (isFBAFeasible_iff.mp (isMasterIndicatorFeasible_iff.mp hmp).1).2.1 3
    simp only [lE, loopExampleLower_apply, loopExampleFBAOpt_apply] at h3; norm_num at h3
  · refine isLooplessOptimal_iff.mpr ⟨⟨_, _, isLooplessFeasible_iff.mpr
      ⟨hfbaE, (isLooplessFeasible_iff.mp hL).2.1, (isLooplessFeasible_iff.mp hL).2.2⟩⟩,
      fun w hw ↦
        (isFBAOptimal_iff.mp hfbaOptE).2 w (looplessFluxSet_subset_fbaFeasibleSet _ _ _ _ _ hw)⟩

end Papers.arxiv_2502_00807
