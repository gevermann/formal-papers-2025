module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Horn Brorholt, Andreas Holck
   Høeg-Petersen, Peter Gjøl Jensen, Kim Guldstrand Larsen, Marius Mikučionis, Christian
   Schilling, Andrzej Wąsowski, "Uppaal Coshy: Automatic Synthesis of Compact Shields for
   Hybrid Systems", arXiv:2508.16345 (v1), https://arxiv.org/abs/2508.16345v1, DOI:
   https://doi.org/10.1007/978-3-032-09524-4_7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2508_16345.ShieldSynthesis
public import Papers.arxiv_2508_16345.DecisionTreeRegions

/-!
# The CAAP Partition-Coarsening Algorithm and End-to-End Compact Shield Synthesis

This module formalizes under standard Lean axioms the **CAAP** (*Coarsify Axis-Aligned
Partitionings*) region-expansion algorithm, its single-dimension aggressive repair operator,
statement/pseudocode discrepancies in `arXiv:2508.16345v1`, the repaired CAAP inner and outer
loops with full correctness guarantees, and the end-to-end continuous EMDP compact shield
synthesis pipeline:
1. **Maximal expansion vectors**: `IsMaximalExpansionVec`, `isLegalExpansion_initial_of_mem`,
   `exists_isMaximalExpansionVec`, `exists_nonunique_isMaximalExpansionVec`, and
   `exists_nonconvex_isLegalExpansion`.
2. **Aggressive 1D repair and pseudocode discrepancies**: `brokenRegions`, `repairAlongDim`,
   `disjoint_typoCandidate_of_nonneg`, `caapInnerNoReset`,
   `exists_counterexample_caapInnerNoReset_not_isMaximalExpansionVec`, and
   `exists_1d_repair_not_globally_optimal`.
3. **Repaired CAAP algorithm and invariants**: `caapExpandRegion`,
   `caapExpandRegion_isMaximalExpansionVec`, `IsValidResidualState`, `caapCoarsen`,
   `caapCompactTree`, `caapCoarsen_pairwise_disjoint`, `caapCoarsen_covers_domain`,
   `caapCoarsen_length_le`, `caapCoarsen_eval_eq`, and `caapCompactTree_equivalentOn`.
4. **End-to-end hybrid shield coarsening**: `isShield_of_equivalentOn`,
   `isShield_caapCompactTree_of_gridShield`, and `twoDimShieldExample_caap_strict_reduction`.

## Main declarations

* `Papers.arxiv_2508_16345.IsMaximalExpansionVec`, `exists_isMaximalExpansionVec`,
  `exists_nonunique_isMaximalExpansionVec`, `exists_nonconvex_isLegalExpansion`
* `Papers.arxiv_2508_16345.brokenRegions`, `repairAlongDim`, `caapInnerNoReset`,
  `exists_counterexample_caapInnerNoReset_not_isMaximalExpansionVec`,
  `exists_1d_repair_not_globally_optimal`
* `Papers.arxiv_2508_16345.caapExpandRegion`, `caapExpandRegion_isMaximalExpansionVec`,
  `IsValidResidualState`, `caapCoarsen`, `caapCompactTree`, `caapCompactTree_equivalentOn`
* `Papers.arxiv_2508_16345.isShield_caapCompactTree_of_gridShield`,
  `twoDimShieldExample_caap_strict_reduction`

## Source correspondence

* Definition 3 (`master.tex:748-758`) — `IsMaximalExpansionVec`,
  `isLegalExpansion_initial_of_mem`, `exists_isMaximalExpansionVec`,
  `exists_nonunique_isMaximalExpansionVec`, `exists_nonconvex_isLegalExpansion`.
* Algorithm 1 (`master.tex:760-865`, `maxparts_new.tex:110-117`) — `brokenRegions`,
  `repairAlongDim`, `caapInnerNoReset`, `caapExpandRegion`, `IsValidResidualState`,
  `caapCoarsen`, `caapCoarsen_length_le`.
* Appendix E (`master.tex:924-942`) and Section 4
  (`maxparts_new.tex:1-27`) — `caapCompactTree`, `caapCompactTree_equivalentOn`,
  `isShield_of_equivalentOn`, `isShield_caapCompactTree_of_gridShield`,
  `twoDimShieldExample_caap_strict_reduction`.

## Formalization Notes

* In `arXiv:2508.16345v1`, Appendix C (Algorithm 1, `master.tex:804, 824, 860`):
  1. Line 12 (`master.tex:804`) writes $\mathcal{R}' \gets (p^{\max}, p^{\max} + \Delta'_p)$
     instead of $(p^{\min}, p^{\min} + \Delta'_p)$ (cf. `master.tex:763`); as proved in
     `disjoint_typoCandidate_of_nonneg`, $(p^{\max}, p^{\max} + \Delta'_p)$ is disjoint from
     $(p^{\min}, p^{\max})$ whenever $\Delta'_p \ge 0$.
  2. Line 20 (`master.tex:824`) assigns $\Delta'_p \gets \Delta''_p$ instead of
     $\Delta_p \gets \Delta''_p$, overwriting successful `Repair` steps (`master.tex:802, 812`).
  3. Even with both fixes (`caapInnerNoReset`), never resetting permanently exhausted dimensions
     (`master.tex:814, 827`) after a later expansion in another dimension falsifies the
     postcondition claim on `master.tex:860` (*"When all dimensions have been exhausted,
     $\Delta_p$ adheres to Definition 3"*), as witnessed on a 2D `AxisDecisionTree` partition in
     `exists_counterexample_caapInnerNoReset_not_isMaximalExpansionVec`. Resetting exhausted
     dimensions whenever $\Delta_p$ increases (`caapExpandRegion`) restores maximality
     (`caapExpandRegion_isMaximalExpansionVec`).
-/

public section

namespace Papers.arxiv_2508_16345

/-! ### 1. Maximal Expansion Vectors: Existence, Non-Uniqueness, and Non-Convexity -/

section MaximalExpansionVec
variable {k : ℕ} {A : Type*}
/-- A vector `Δ ∈ ℤ^k` is a maximal legal expansion vector from `pMin` if `⟨pMin, pMin + Δ⟩`
satisfies all three expansion rules and incrementing `Δ` by `1` in any single coordinate `i`
violates at least one expansion rule. -/
def IsMaximalExpansionVec (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_orig P_fixed : Finset (IndexRegion k)) (pMin Δ : Fin k → ℤ) : Prop :=
  IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ⟩ ∧
    ∀ i : Fin k,
      ¬ IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Function.update Δ i (Δ i + 1)⟩
theorem isMaximalExpansionVec_def (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_orig P_fixed : Finset (IndexRegion k)) (pMin Δ : Fin k → ℤ) :
    IsMaximalExpansionVec M cellAction P_orig P_fixed pMin Δ =
      (IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ⟩ ∧
        ∀ i : Fin k, ¬ IsLegalExpansion M cellAction P_orig P_fixed
          ⟨pMin, pMin + Function.update Δ i (Δ i + 1)⟩) := by rfl
@[simp, grind =]
theorem isMaximalExpansionVec_iff {M : BoundsTable k} {cellAction : (Fin k → ℤ) → Set A}
    {P_orig P_fixed : Finset (IndexRegion k)} {pMin Δ : Fin k → ℤ} :
    IsMaximalExpansionVec M cellAction P_orig P_fixed pMin Δ ↔
      IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ⟩ ∧
        ∀ i : Fin k, ¬ IsLegalExpansion M cellAction P_orig P_fixed
          ⟨pMin, pMin + Function.update Δ i (Δ i + 1)⟩ := by rfl
/-- Decidability of `IsMaximalExpansionVec` when action-set equality is decidable. -/
instance instDecidableIsMaximalExpansionVec (M : BoundsTable k)
    (cellAction : (Fin k → ℤ) → Set A) [DecidableEq (Set A)]
    (P_orig P_fixed : Finset (IndexRegion k)) (pMin Δ : Fin k → ℤ) :
    Decidable (IsMaximalExpansionVec M cellAction P_orig P_fixed pMin Δ) :=
  inferInstanceAs (Decidable (IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ⟩ ∧
    ∀ i : Fin k, ¬ IsLegalExpansion M cellAction P_orig P_fixed
      ⟨pMin, pMin + Function.update Δ i (Δ i + 1)⟩))
/-- Computable decidability of `IsLegalExpansion` for finite action sets `Finset A`. -/
def decideIsLegalExpansionFinset [DecidableEq A] (M : BoundsTable k)
    (actFinset : (Fin k → ℤ) → Finset A) (P_orig P_fixed : Finset (IndexRegion k))
    (R' : IndexRegion k) :
    Decidable (IsLegalExpansion M (fun p ↦ (actFinset p : Set A)) P_orig P_fixed R') :=
  @instDecidableAnd _ _ (decideSatisfiesRule1Finset M actFinset R')
    (@instDecidableAnd _ _ (instDecidableSatisfiesRule2 P_fixed R')
      (instDecidableSatisfiesRule3 P_orig R'))
/-- Computable decidability of `IsMaximalExpansionVec` for finite action sets `Finset A`. -/
def decideIsMaximalExpansionVecFinset [DecidableEq A] (M : BoundsTable k)
    (actFinset : (Fin k → ℤ) → Finset A) (P_orig P_fixed : Finset (IndexRegion k))
    (pMin Δ : Fin k → ℤ) :
    Decidable (IsMaximalExpansionVec M (fun p ↦ (actFinset p : Set A)) P_orig P_fixed pMin Δ) :=
  let decNot : ∀ i : Fin k, Decidable (¬ IsLegalExpansion M (fun p ↦ (actFinset p : Set A))
      P_orig P_fixed ⟨pMin, pMin + Function.update Δ i (Δ i + 1)⟩) :=
    fun _ ↦ @instDecidableNot _ (decideIsLegalExpansionFinset M actFinset P_orig P_fixed _)
  @instDecidableAnd _ _ (decideIsLegalExpansionFinset M actFinset P_orig P_fixed _)
    (@Fintype.decidableForallFintype (Fin k) _ decNot _)
/-- Initial legality: if `P_orig` is pairwise cell-disjoint and `R₀ ∈ P_orig` satisfies Rules 1
and 2, then `Δ₀ := R₀.pMax - R₀.pMin` legally represents `R₀ = ⟨R₀.pMin, R₀.pMin + Δ₀⟩`. -/
theorem isLegalExpansion_initial_of_mem {M : BoundsTable k} {cellAction : (Fin k → ℤ) → Set A}
    {P_orig P_fixed : Finset (IndexRegion k)} {R₀ : IndexRegion k}
    (hdisj : (P_orig : Set (IndexRegion k)).PairwiseDisjoint IndexRegion.cells)
    (hmem : R₀ ∈ P_orig) (hR1 : SatisfiesRule1 M cellAction R₀) (hR2 : SatisfiesRule2 P_fixed R₀) :
    IsLegalExpansion M cellAction P_orig P_fixed ⟨R₀.pMin, R₀.pMin + (R₀.pMax - R₀.pMin)⟩ := by
  have heq : (⟨R₀.pMin, R₀.pMin + (R₀.pMax - R₀.pMin)⟩ : IndexRegion k) = R₀ := by ext i <;> simp
  rw [heq, isLegalExpansion_iff]; refine ⟨hR1, hR2, satisfiesRule3_iff.mpr fun R hR ↦ ?_⟩
  by_cases hRR₀ : R = R₀
  · subst hRR₀; exact Or.inl Set.sdiff_self
  · by_cases hval : R.IsValid
    · exact Or.inr (isRectangularCellSet_iff.mpr ⟨R, hval, (hdisj hR hmem hRR₀).sdiff_eq_left.symm⟩)
    · rw [R.cells_eq_empty_of_not_isValid hval, Set.empty_sdiff]; exact Or.inl rfl
private def slackToGridBound (M : BoundsTable k) (pMin Δ : Fin k → ℤ) : ℕ :=
  ∑ i : Fin k, ((M.size i : ℤ) - (pMin i + Δ i)).toNat
private lemma slackToGridBound_lt_of_increase {M : BoundsTable k} {pMin Δ Δ' : Fin k → ℤ}
    {d : Fin k} (hlt : Δ d < Δ' d) (heq : ∀ j, j ≠ d → Δ' j = Δ j)
    (hhi : pMin d + Δ' d ≤ (M.size d : ℤ)) :
    slackToGridBound M pMin Δ' < slackToGridBound M pMin Δ := by
  unfold slackToGridBound
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d),
    Finset.sum_congr rfl fun x hx ↦ by rw [heq x (Finset.ne_of_mem_erase hx)]]
  omega
/-- Existence of a maximal expansion vector: any legal expansion `Δ₀` can be extended
coordinatewise (`Δ₀ ≤ Δ`) to a vector satisfying `IsMaximalExpansionVec`. -/
theorem exists_isMaximalExpansionVec {M : BoundsTable k} {cellAction : (Fin k → ℤ) → Set A}
    {P_orig P_fixed : Finset (IndexRegion k)} {pMin Δ₀ : Fin k → ℤ}
    (h₀ : IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ₀⟩) :
    ∃ Δ : Fin k → ℤ, (∀ i, Δ₀ i ≤ Δ i) ∧
      IsMaximalExpansionVec M cellAction P_orig P_fixed pMin Δ := by
  classical
  induction hslack : slackToGridBound M pMin Δ₀ using Nat.strong_induction_on generalizing Δ₀ with
  | _ _ ih =>
    subst hslack
    by_cases hex : ∃ i : Fin k,
        IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Function.update Δ₀ i (Δ₀ i + 1)⟩
    · rcases hex with ⟨d, hd⟩
      have hhi : pMin d + Function.update Δ₀ d (Δ₀ d + 1) d ≤ (M.size d : ℤ) := by
        simpa [Pi.add_apply] using ((satisfiesRule1_iff.mp (isLegalExpansion_iff.mp hd).1).2.1 d).2
      obtain ⟨Δ, hle, hmax⟩ := ih _ (slackToGridBound_lt_of_increase (by simp)
        (fun j hj ↦ Function.update_of_ne hj _ _) hhi) hd rfl
      refine ⟨Δ, fun i ↦ ?_, hmax⟩
      rcases eq_or_ne i d with rfl | hi
      · have hdi := hle i; simp only [Function.update_self] at hdi; omega
      · have hdi := hle i; simp only [Function.update_of_ne hi] at hdi; exact hdi
    · push Not at hex; exact ⟨Δ₀, fun _ ↦ le_rfl, isMaximalExpansionVec_iff.mpr ⟨h₀, hex⟩⟩
end MaximalExpansionVec

section NonUniquenessAndNonConvexity
/-- 2D bounds table of grid dimensions `sz` with unit integer thresholds `z ↦ (z : ℝ)`. -/
def unitBounds2D (sz : Fin 2 → ℕ) : BoundsTable 2 where
  size := sz
  bound := fun _ z ↦ (z : ℝ)
  strictMono_bound := fun _ _ _ h ↦ Int.cast_lt.mpr h
@[simp, grind =] theorem unitBounds2D_size (sz : Fin 2 → ℕ) : (unitBounds2D sz).size = sz := by rfl
@[simp, grind =] theorem unitBounds2D_bound (sz : Fin 2 → ℕ) (i : Fin 2) (z : ℤ) :
    (unitBounds2D sz).bound i z = (z : ℝ) := by rfl
/-- The four unit index cells partitioning `[0, 2)²` in grid-index space. -/
def twoDimUnitCells : Finset (IndexRegion 2) :=
  {⟨![0, 0], ![1, 1]⟩, ⟨![1, 0], ![2, 1]⟩, ⟨![0, 1], ![1, 2]⟩, ⟨![1, 1], ![2, 2]⟩}
private def lShapeActFinset (p : Fin 2 → ℤ) : Finset Bool :=
  if p 0 = 1 ∧ p 1 = 1 then {false} else {true}
/-- Non-uniqueness of maximal expansion vectors: on a 2D $2 \times 2$ L-shaped homogeneous action
configuration around `![0, 0]`, both `![2, 1]` and `![1, 2]` satisfy `IsMaximalExpansionVec`. -/
theorem exists_nonunique_isMaximalExpansionVec :
    ∃ (M : BoundsTable 2) (cellAction : (Fin 2 → ℤ) → Set Bool)
      (P_orig P_fixed : Finset (IndexRegion 2)) (pMin Δ₁ Δ₂ : Fin 2 → ℤ),
      Δ₁ ≠ Δ₂ ∧ IsMaximalExpansionVec M cellAction P_orig P_fixed pMin Δ₁ ∧
      IsMaximalExpansionVec M cellAction P_orig P_fixed pMin Δ₂ := by
  refine ⟨unitBounds2D ![2, 2], fun p ↦ (lShapeActFinset p : Set Bool),
    twoDimUnitCells, ∅, ![0, 0], ![2, 1], ![1, 2],
    fun h ↦ by have h0 := congr_fun h 0; norm_num at h0,
    @of_decide_eq_true _ (decideIsMaximalExpansionVecFinset (unitBounds2D ![2, 2])
      lShapeActFinset twoDimUnitCells ∅ ![0, 0] ![2, 1]) (by decide),
    @of_decide_eq_true _ (decideIsMaximalExpansionVecFinset (unitBounds2D ![2, 2])
      lShapeActFinset twoDimUnitCells ∅ ![0, 0] ![1, 2]) (by decide)⟩
private def nonconvexOrigRegions : Finset (IndexRegion 2) :=
  {⟨![0, 0], ![1, 1]⟩, ⟨![0, 1], ![1, 2]⟩, ⟨![1, 0], ![3, 2]⟩}
private def constTrueFinset (_ : Fin 2 → ℤ) : Finset Bool := {true}
/-- Non-convexity of legal expansion vectors: there exist a 2D configuration and legal expansion
vectors `Δ₁ ≤ Δ₂` (`Δ₁ ≠ Δ₂`) such that `(Δ₁, Δ₂)` contains an intermediate integer vector `Δ'`
yet no intermediate integer vector `Δ₁ ≤ Δ' ≤ Δ₂` (`Δ' ≠ Δ₁`, `Δ' ≠ Δ₂`) is legal. -/
theorem exists_nonconvex_isLegalExpansion :
    ∃ (M : BoundsTable 2) (cellAction : (Fin 2 → ℤ) → Set Bool)
      (P_orig P_fixed : Finset (IndexRegion 2)) (pMin Δ₁ Δ₂ : Fin 2 → ℤ),
      (∀ i, Δ₁ i ≤ Δ₂ i) ∧ Δ₁ ≠ Δ₂ ∧
      IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ₁⟩ ∧
      IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ₂⟩ ∧
      (∃ Δ' : Fin 2 → ℤ, (∀ i, Δ₁ i ≤ Δ' i ∧ Δ' i ≤ Δ₂ i) ∧ Δ' ≠ Δ₁ ∧ Δ' ≠ Δ₂) ∧
      ∀ Δ' : Fin 2 → ℤ, (∀ i, Δ₁ i ≤ Δ' i ∧ Δ' i ≤ Δ₂ i) → Δ' ≠ Δ₁ → Δ' ≠ Δ₂ →
        ¬ IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ'⟩ := by
  refine ⟨unitBounds2D ![3, 2], fun p ↦ (constTrueFinset p : Set Bool),
    nonconvexOrigRegions, ∅, ![0, 0], ![1, 1], ![3, 1], fun i ↦ by fin_cases i <;> norm_num,
    fun h ↦ by have h0 := congr_fun h 0; norm_num at h0,
    @of_decide_eq_true _ (decideIsLegalExpansionFinset (unitBounds2D ![3, 2])
      constTrueFinset nonconvexOrigRegions ∅ ⟨![0, 0], ![0, 0] + ![1, 1]⟩) (by decide),
    @of_decide_eq_true _ (decideIsLegalExpansionFinset (unitBounds2D ![3, 2])
      constTrueFinset nonconvexOrigRegions ∅ ⟨![0, 0], ![0, 0] + ![3, 1]⟩) (by decide),
    ⟨![2, 1], fun i ↦ by fin_cases i <;> norm_num,
      fun h ↦ by have h0 := congr_fun h 0; norm_num at h0,
      fun h ↦ by have h0 := congr_fun h 0; norm_num at h0⟩,
    fun Δ' hbtw hne1 hne2 ↦ ?_⟩
  have h0 := hbtw 0; have h1 := hbtw 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  have hd1 : Δ' 1 = 1 := by omega
  have hd0 : Δ' 0 = 2 := by
    by_contra hnot; rcases (show Δ' 0 = 1 ∨ Δ' 0 = 3 by omega) with h10 | h30
    · apply hne1; ext i; fin_cases i <;> simp [h10, hd1]
    · apply hne2; ext i; fin_cases i <;> simp [h30, hd1]
  have heq : Δ' = ![2, 1] := by ext i; fin_cases i <;> simp [hd0, hd1]
  subst heq
  exact @of_decide_eq_false _ (decideIsLegalExpansionFinset (unitBounds2D ![3, 2])
    constTrueFinset nonconvexOrigRegions ∅ ⟨![0, 0], ![0, 0] + ![2, 1]⟩) (by decide)
end NonUniquenessAndNonConvexity

/-! ### 2. Aggressive 1D Repair and Appendix C Statement/Pseudocode Discrepancies -/

section RepairAndDiscrepancies
variable {k : ℕ} {A : Type*}
/-- Computable decidability of single-region Rule 3 compatibility between `R` and `R'`. -/
instance instDecidableRegionRule3 (R R' : IndexRegion k) :
    Decidable (R.cells \ R'.cells = ∅ ∨ IsRectangularCellSet (R.cells \ R'.cells)) :=
  decidable_of_iff (SatisfiesRule3 {R} R') (by simp [satisfiesRule3_iff])
/-- Subset of original regions `R ∈ P_orig` whose difference `R.cells \ R'.cells` is neither empty
nor rectangular (violating Expansion Rule 3 against candidate `R'`). -/
def brokenRegions (P_orig : Finset (IndexRegion k)) (R' : IndexRegion k) :
    Finset (IndexRegion k) :=
  P_orig.filter fun R ↦ ¬ (R.cells \ R'.cells = ∅ ∨ IsRectangularCellSet (R.cells \ R'.cells))
theorem brokenRegions_def (P_orig : Finset (IndexRegion k)) (R' : IndexRegion k) :
    brokenRegions P_orig R' = P_orig.filter
      fun R ↦ ¬ (R.cells \ R'.cells = ∅ ∨ IsRectangularCellSet (R.cells \ R'.cells)) := by rfl
@[simp, grind =] theorem mem_brokenRegions_iff {P_orig : Finset (IndexRegion k)}
    {R' R : IndexRegion k} : R ∈ brokenRegions P_orig R' ↔
      R ∈ P_orig ∧ ¬ (R.cells \ R'.cells = ∅ ∨ IsRectangularCellSet (R.cells \ R'.cells)) :=
  Finset.mem_filter
@[simp, grind =] theorem brokenRegions_eq_empty_iff {P_orig : Finset (IndexRegion k)}
    {R' : IndexRegion k} : brokenRegions P_orig R' = ∅ ↔ SatisfiesRule3 P_orig R' := by
  rw [brokenRegions_def, Finset.filter_eq_empty_iff, satisfiesRule3_iff]
  exact forall₂_congr fun _ _ ↦ not_not
/-- Iteratively advance candidate `Δcand` along dimension `d` to the largest upper bound
`R.pMax d - pMin d` among `R ∈ brokenRegions P_orig ⟨pMin, pMin + Δcand⟩` for up to `fuel`
steps whenever this strictly increases `Δcand d`. -/
def advanceRepairBound (P_orig : Finset (IndexRegion k)) (pMin : Fin k → ℤ) (d : Fin k) :
    ℕ → (Fin k → ℤ) → (Fin k → ℤ)
  | 0, Δcand => Δcand
  | fuel + 1, Δcand =>
    let B := brokenRegions P_orig ⟨pMin, pMin + Δcand⟩
    if hB : B.Nonempty then
      let nextVal := (B.image fun R ↦ R.pMax d).max' (hB.image _) - pMin d
      if Δcand d < nextVal then
        advanceRepairBound P_orig pMin d fuel (Function.update Δcand d nextVal)
      else Δcand
    else Δcand
private lemma advanceRepairBound_ge_and_other (P_orig : Finset (IndexRegion k))
    (pMin : Fin k → ℤ) (d : Fin k) (fuel : ℕ) (Δcand : Fin k → ℤ) :
    Δcand d ≤ advanceRepairBound P_orig pMin d fuel Δcand d ∧
      ∀ j, j ≠ d → advanceRepairBound P_orig pMin d fuel Δcand j = Δcand j := by
  induction fuel generalizing Δcand with
  | zero => exact ⟨le_rfl, fun _ _ ↦ rfl⟩
  | succ fuel ih =>
    simp only [advanceRepairBound]; split_ifs with hB hlt
    · obtain ⟨hle, hoth⟩ := ih (Function.update Δcand d _)
      exact ⟨le_trans (le_of_lt (by simpa using hlt)) hle,
        fun j hj ↦ by rw [hoth j hj, Function.update_of_ne hj]⟩
    · exact ⟨le_rfl, fun _ _ ↦ rfl⟩
    · exact ⟨le_rfl, fun _ _ ↦ rfl⟩
/-- Aggressive 1D `Repair` along dimension `d`: starting from `Function.update Δ d (Δ d + 1)`,
iteratively expands along `d` to the largest `R.pMax d` of any broken region (up to `M.size d`
steps) and returns `some Δ''` iff `Δ d < Δ'' d` and `⟨pMin, pMin + Δ''⟩` is a legal expansion. -/
noncomputable def repairAlongDim (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_orig P_fixed : Finset (IndexRegion k)) (pMin Δ : Fin k → ℤ) (d : Fin k) :
    Option (Fin k → ℤ) :=
  let Δ'' := advanceRepairBound P_orig pMin d (M.size d) (Function.update Δ d (Δ d + 1))
  @ite _ (Δ d < Δ'' d ∧ IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ''⟩)
    (Classical.propDecidable _) (some Δ'') none
/-- Computable counterpart of `repairAlongDim` for finite action sets `Finset A`. -/
def repairAlongDimFinset [DecidableEq A] (M : BoundsTable k)
    (actFinset : (Fin k → ℤ) → Finset A) (P_orig P_fixed : Finset (IndexRegion k))
    (pMin Δ : Fin k → ℤ) (d : Fin k) : Option (Fin k → ℤ) :=
  let Δ'' := advanceRepairBound P_orig pMin d (M.size d) (Function.update Δ d (Δ d + 1))
  let dec := @instDecidableAnd _ _ (inferInstanceAs (Decidable (Δ d < Δ'' d)))
    (decideIsLegalExpansionFinset M actFinset P_orig P_fixed ⟨pMin, pMin + Δ''⟩)
  @ite _ (Δ d < Δ'' d ∧
      IsLegalExpansion M (fun p ↦ (actFinset p : Set A)) P_orig P_fixed ⟨pMin, pMin + Δ''⟩)
    dec (some Δ'') none
theorem repairAlongDim_eq_repairAlongDimFinset [DecidableEq A] (M : BoundsTable k)
    (actFinset : (Fin k → ℤ) → Finset A) (P_orig P_fixed : Finset (IndexRegion k))
    (pMin Δ : Fin k → ℤ) (d : Fin k) :
    repairAlongDim M (fun p ↦ (actFinset p : Set A)) P_orig P_fixed pMin Δ d =
      repairAlongDimFinset M actFinset P_orig P_fixed pMin Δ d := by
  classical
  show repairAlongDim M (fun p ↦ (actFinset p : Set A)) P_orig P_fixed pMin Δ d =
    repairAlongDimFinset M actFinset P_orig P_fixed pMin Δ d
  unfold repairAlongDim repairAlongDimFinset; dsimp only; split_ifs <;> rfl
/-- Specification of `repairAlongDim`: `some Δ''` is returned iff `Δ''` equals the iterated 1D
bound jump along `d`, strictly exceeds `Δ d`, and yields a legal expansion. -/
theorem repairAlongDim_eq_some_iff {M : BoundsTable k} {cellAction : (Fin k → ℤ) → Set A}
    {P_orig P_fixed : Finset (IndexRegion k)} {pMin Δ Δ'' : Fin k → ℤ} {d : Fin k} :
    repairAlongDim M cellAction P_orig P_fixed pMin Δ d = some Δ'' ↔
      advanceRepairBound P_orig pMin d (M.size d) (Function.update Δ d (Δ d + 1)) = Δ'' ∧
        Δ d < Δ'' d ∧ IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ''⟩ := by
  classical unfold repairAlongDim; dsimp only; split_ifs with h
  · exact ⟨fun hs ↦ ⟨Option.some.inj hs, (Option.some.inj hs) ▸ h.1, (Option.some.inj hs) ▸ h.2⟩,
      fun ⟨heq, _, _⟩ ↦ congrArg some heq⟩
  · exact ⟨fun hs ↦ False.elim (by nomatch hs),
      fun ⟨heq, h1, h2⟩ ↦ False.elim (h ⟨heq ▸ h1, heq ▸ h2⟩)⟩
/-- Every successful `repairAlongDim` strictly increases coordinate `d`, preserves all coordinates
`j ≠ d`, and produces a legal expansion. -/
theorem repairAlongDim_spec {M : BoundsTable k} {cellAction : (Fin k → ℤ) → Set A}
    {P_orig P_fixed : Finset (IndexRegion k)} {pMin Δ Δ'' : Fin k → ℤ} {d : Fin k}
    (hrep : repairAlongDim M cellAction P_orig P_fixed pMin Δ d = some Δ'') :
    Δ d < Δ'' d ∧ (∀ j, j ≠ d → Δ'' j = Δ j) ∧
      IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ''⟩ := by
  obtain ⟨heq, hlt, hleg⟩ := repairAlongDim_eq_some_iff.mp hrep
  obtain ⟨_, hoth⟩ :=
    advanceRepairBound_ge_and_other P_orig pMin d (M.size d) (Function.update Δ d (Δ d + 1))
  exact ⟨hlt, fun j hj ↦ by rw [← heq, hoth j hj, Function.update_of_ne hj], hleg⟩
/-- For any valid region `R = ⟨pMin, pMax⟩` (`k ≥ 1`) and nonnegative `Δ'`, the shifted region
`⟨pMax, pMax + Δ'⟩` is disjoint from `R` (`R.cells \ ⟨pMax, pMax + Δ'⟩.cells = R.cells ≠ ∅`). -/
theorem disjoint_typoCandidate_of_nonneg [NeZero k] {R : IndexRegion k} (hR : R.IsValid)
    {Δ' : Fin k → ℤ} (hΔ' : ∀ i, 0 ≤ Δ' i) :
    R.cells.Nonempty ∧ Disjoint R.cells (⟨R.pMax, R.pMax + Δ'⟩ : IndexRegion k).cells ∧
      ∀ i, R.pMin i < R.pMax i + Δ' i := by
  refine ⟨⟨R.pMin, R.pMin_mem_cells hR⟩, Set.disjoint_left.mpr fun p hpR hpTypo ↦ ?_,
    fun i ↦ lt_of_lt_of_le (hR i) (by linarith [hΔ' i])⟩
  rw [IndexRegion.mem_cells_iff] at hpR hpTypo
  exact not_lt_of_ge (hpTypo ⟨0, NeZero.pos k⟩).1 (hpR ⟨0, NeZero.pos k⟩).2
private lemma notMem_of_sdiff_min {exhausted : Finset (Fin k)}
    (hex : (Finset.univ \ exhausted).Nonempty) :
    (Finset.univ \ exhausted).min' hex ∉ exhausted :=
  (Finset.mem_sdiff.mp (Finset.min'_mem _ hex)).2
private lemma card_lt_of_notMem {exhausted : Finset (Fin k)} {d : Fin k} (hd : d ∉ exhausted) :
    k - (insert d exhausted).card < k - exhausted.card := by
  have hle : (insert d exhausted).card ≤ k := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (insert d exhausted))
  rw [Finset.card_insert_of_notMem hd] at hle ⊢; omega
/-- Single-pass dimension-exhaustion inner loop with candidate origin `pMin` and `Δ ← Δ''` upon
successful `repairAlongDim`, retaining permanent dimension exhaustion without reset. -/
noncomputable def caapInnerNoReset (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_orig P_fixed : Finset (IndexRegion k)) (pMin Δ : Fin k → ℤ)
    (exhausted : Finset (Fin k)) : Fin k → ℤ :=
  if hex : (Finset.univ \ exhausted).Nonempty then
    let d := (Finset.univ \ exhausted).min' hex
    let Δ' := Function.update Δ d (Δ d + 1)
    let R' : IndexRegion k := ⟨pMin, pMin + Δ'⟩
    @dite _ (¬ SatisfiesRule1 M cellAction R' ∨ ¬ SatisfiesRule2 P_fixed R')
      (Classical.propDecidable _)
      (fun _ ↦
        have hterm : k - (insert d exhausted).card < k - exhausted.card :=
          card_lt_of_notMem (notMem_of_sdiff_min hex)
        caapInnerNoReset M cellAction P_orig P_fixed pMin Δ (insert d exhausted))
      (fun h12 ↦
        if ¬ SatisfiesRule3 P_orig R' then
          match hrep : repairAlongDim M cellAction P_orig P_fixed pMin Δ d with
          | some Δ'' =>
            have hterm : slackToGridBound M pMin Δ'' < slackToGridBound M pMin Δ := by
              obtain ⟨hlt, hoth, hleg⟩ := repairAlongDim_spec hrep
              exact slackToGridBound_lt_of_increase hlt hoth
                ((satisfiesRule1_iff.mp (isLegalExpansion_iff.mp hleg).1).2.1 d).2
            caapInnerNoReset M cellAction P_orig P_fixed pMin Δ'' exhausted
          | none =>
            have hterm : k - (insert d exhausted).card < k - exhausted.card :=
              card_lt_of_notMem (notMem_of_sdiff_min hex)
            caapInnerNoReset M cellAction P_orig P_fixed pMin Δ (insert d exhausted)
        else
          have hterm : slackToGridBound M pMin Δ' < slackToGridBound M pMin Δ := by
            push Not at h12
            have hlt : Δ d < Δ' d := by change Δ d < Function.update Δ d (Δ d + 1) d; simp
            exact slackToGridBound_lt_of_increase hlt (fun j hj ↦ Function.update_of_ne hj _ _)
              ((satisfiesRule1_iff.mp h12.1).2.1 d).2
          caapInnerNoReset M cellAction P_orig P_fixed pMin Δ' exhausted)
  else Δ
termination_by (slackToGridBound M pMin Δ, k - exhausted.card)
/-- Genuine 2D `AxisDecisionTree 2 Bool` inducing 4 leaf boxes over `[0, 2) × [0, 3)`:
`R₀₀ = [0, 1) × [0, 1)` (`{false}`), `R₀₁ = [0, 1) × [1, 2)` (`{true}`),
`R₀₂ = [0, 1) × [2, 3)` (`{true}`), and `R_right = [1, 2) × [0, 3)` (`{true}`). -/
def noResetCounterexampleTree : AxisDecisionTree 2 Bool :=
  .node 0 1 (.node 1 1 (.leaf {false}) (.node 1 2 (.leaf {true}) (.leaf {true}))) (.leaf {true})
private def noResetActFinset (p : Fin 2 → ℤ) : Finset Bool :=
  if p 0 < 1 ∧ p 1 < 1 then {false} else {true}
private lemma treeCellAction_noResetCounterexampleTree (p : Fin 2 → ℤ) :
    (unitBounds2D ![2, 3]).treeCellAction noResetCounterexampleTree p =
      (noResetActFinset p : Set Bool) := by
  rw [BoundsTable.treeCellAction_apply]; unfold noResetCounterexampleTree noResetActFinset
  by_cases h0 : p 0 < 1
  · have h0r : ((unitBounds2D ![2, 3]).stateAt p) 0 < 1 := by
      rw [BoundsTable.stateAt_apply, unitBounds2D_bound]; exact_mod_cast h0
    rw [AxisDecisionTree.eval_node_of_lt _ _ _ _ h0r]
    by_cases h1 : p 1 < 1
    · have h1r : ((unitBounds2D ![2, 3]).stateAt p) 1 < 1 := by
        rw [BoundsTable.stateAt_apply, unitBounds2D_bound]; exact_mod_cast h1
      rw [AxisDecisionTree.eval_node_of_lt _ _ _ _ h1r, AxisDecisionTree.eval_leaf]; simp [h0, h1]
    · have h1r : 1 ≤ ((unitBounds2D ![2, 3]).stateAt p) 1 := by
        rw [BoundsTable.stateAt_apply, unitBounds2D_bound]; exact_mod_cast not_lt.mp h1
      rw [AxisDecisionTree.eval_node_of_le _ _ _ _ h1r]
      by_cases h2 : p 1 < 2
      · have h2r : ((unitBounds2D ![2, 3]).stateAt p) 1 < 2 := by
          rw [BoundsTable.stateAt_apply, unitBounds2D_bound]; exact_mod_cast h2
        rw [AxisDecisionTree.eval_node_of_lt _ _ _ _ h2r, AxisDecisionTree.eval_leaf]; simp [h0, h1]
      · have h2r : 2 ≤ ((unitBounds2D ![2, 3]).stateAt p) 1 := by
          rw [BoundsTable.stateAt_apply, unitBounds2D_bound]; exact_mod_cast not_lt.mp h2
        rw [AxisDecisionTree.eval_node_of_le _ _ _ _ h2r, AxisDecisionTree.eval_leaf]; simp [h0, h1]
  · have h0r : 1 ≤ ((unitBounds2D ![2, 3]).stateAt p) 0 := by
      rw [BoundsTable.stateAt_apply, unitBounds2D_bound]; exact_mod_cast not_lt.mp h0
    rw [AxisDecisionTree.eval_node_of_le _ _ _ _ h0r, AxisDecisionTree.eval_leaf]; simp [h0]
/-- Counterexample to single-pass permanent dimension exhaustion: on the 4-leaf 2D decision tree
`noResetCounterexampleTree` over `[0, 2) × [0, 3)` with fixed `{R₀₀}` and starting region `R₀₁`,
`caapInnerNoReset` permanently exhausts `d = 0`, expands `d = 1` to `![1, 2]`, and returns
`![1, 2]`, which fails `IsMaximalExpansionVec` since incrementing `d = 0` to `![2, 2]` is legal. -/
theorem exists_counterexample_caapInnerNoReset_not_isMaximalExpansionVec :
    let M := unitBounds2D ![2, 3]; let T := noResetCounterexampleTree
    let R₀₀ : IndexRegion 2 := ⟨![0, 0], ![1, 1]⟩; let R₀₁ : IndexRegion 2 := ⟨![0, 1], ![1, 2]⟩
    let R₀₂ : IndexRegion 2 := ⟨![0, 2], ![1, 3]⟩; let R_right : IndexRegion 2 := ⟨![1, 0], ![2, 3]⟩
    let P_fixed : Finset (IndexRegion 2) := {R₀₀}
    let P_rem : Finset (IndexRegion 2) := {R₀₁, R₀₂, R_right}
    let pMin : Fin 2 → ℤ := R₀₁.pMin; let Δ₀ : Fin 2 → ℤ := R₀₁.pMax - R₀₁.pMin
    (T.leafBoxes (M.domainRegion.toStateBox M)).length = 4 ∧
      IsLegalExpansion M (M.treeCellAction T) P_rem P_fixed ⟨pMin, pMin + Δ₀⟩ ∧
      repairAlongDim M (M.treeCellAction T) P_rem P_fixed pMin Δ₀ 0 = none ∧
      caapInnerNoReset M (M.treeCellAction T) P_rem P_fixed pMin Δ₀ ∅ = ![1, 2] ∧
      IsLegalExpansion M (M.treeCellAction T) P_rem P_fixed
        ⟨pMin, pMin + Function.update (![1, 2] : Fin 2 → ℤ) 0 2⟩ ∧
      ¬ IsMaximalExpansionVec M (M.treeCellAction T) P_rem P_fixed pMin ![1, 2] := by
  intro M T R₀₀ R₀₁ R₀₂ R_right P_fixed P_rem pMin Δ₀
  let act : (Fin 2 → ℤ) → Set Bool := fun p ↦ (noResetActFinset p : Set Bool)
  have hact : M.treeCellAction T = act := funext treeCellAction_noResetCounterexampleTree
  have hpMin : pMin = ![0, 1] := rfl
  have hΔ₀ : Δ₀ = ![1, 1] := by ext i; fin_cases i <;> rfl
  have hleaves : (T.leafBoxes (M.domainRegion.toStateBox M)).length = 4 := by
    unfold T noResetCounterexampleTree
    rw [AxisDecisionTree.leafBoxes_node_of_lt_of_lt 0 1 _ _ (by simp [M]) (by simp [M]),
      AxisDecisionTree.leafBoxes_node_of_lt_of_lt 1 1 _ _ (by simp [M]) (by simp [M]),
      AxisDecisionTree.leafBoxes_node_of_lt_of_lt 1 2 _ _ (by simp) (by simp [M]; norm_num)]
    simp
  have hinit : IsLegalExpansion M (M.treeCellAction T) P_rem P_fixed ⟨pMin, pMin + Δ₀⟩ := by
    rw [hact, hpMin, hΔ₀]
    exact @of_decide_eq_true _ (decideIsLegalExpansionFinset (unitBounds2D ![2, 3])
      noResetActFinset {⟨![0, 1], ![1, 2]⟩, ⟨![0, 2], ![1, 3]⟩, ⟨![1, 0], ![2, 3]⟩}
      {⟨![0, 0], ![1, 1]⟩} ⟨![0, 1], ![0, 1] + ![1, 1]⟩) (by decide)
  have hrep0 : repairAlongDim M (M.treeCellAction T) P_rem P_fixed pMin Δ₀ 0 = none := by
    rw [hact, hpMin, hΔ₀, repairAlongDim_eq_repairAlongDimFinset]
    change repairAlongDimFinset (unitBounds2D ![2, 3]) noResetActFinset
      {⟨![0, 1], ![1, 2]⟩, ⟨![0, 2], ![1, 3]⟩, ⟨![1, 0], ![2, 3]⟩}
      {⟨![0, 0], ![1, 1]⟩} ![0, 1] ![1, 1] 0 = none
    decide
  have hrun : caapInnerNoReset M (M.treeCellAction T) P_rem P_fixed pMin Δ₀ ∅ = ![1, 2] := by
    rw [hact, hpMin, hΔ₀]
    have hex0 : (Finset.univ \ (∅ : Finset (Fin 2))).Nonempty := by decide
    have hd0 : (Finset.univ \ (∅ : Finset (Fin 2))).min' hex0 = 0 := by decide +revert
    have hupd0 : Function.update (![1, 1] : Fin 2 → ℤ) 0 ((![1, 1] : Fin 2 → ℤ) 0 + 1) =
        ![2, 1] := by ext i; fin_cases i <;> rfl
    rw [caapInnerNoReset]; simp only [hex0, ↓reduceDIte]; rw [hd0, hupd0]
    have h12_0' : ¬ (¬ SatisfiesRule1 M act ⟨![0, 1], ![0, 1] + ![2, 1]⟩ ∨
        ¬ SatisfiesRule2 P_fixed ⟨![0, 1], ![0, 1] + ![2, 1]⟩) := by
      push Not; exact ⟨@of_decide_eq_true _ (decideSatisfiesRule1Finset (unitBounds2D ![2, 3])
        noResetActFinset ⟨![0, 1], ![0, 1] + ![2, 1]⟩) (by decide),
        @of_decide_eq_true _ (instDecidableSatisfiesRule2 {⟨![0, 0], ![1, 1]⟩}
          ⟨![0, 1], ![0, 1] + ![2, 1]⟩) (by decide)⟩
    have h3_0 : ¬ SatisfiesRule3 P_rem ⟨![0, 1], ![0, 1] + ![2, 1]⟩ :=
      @of_decide_eq_false _ (instDecidableSatisfiesRule3
        {⟨![0, 1], ![1, 2]⟩, ⟨![0, 2], ![1, 3]⟩, ⟨![1, 0], ![2, 3]⟩}
        ⟨![0, 1], ![0, 1] + ![2, 1]⟩) (by decide)
    have hrep0' : repairAlongDim M act P_rem P_fixed ![0, 1] ![1, 1] 0 = none := by
      simpa [hact, hpMin, hΔ₀] using hrep0
    simp only [h12_0', ↓reduceDIte, h3_0, not_false_eq_true, ↓reduceIte]; rw [hrep0']
    have hex1 : (Finset.univ \ ({0} : Finset (Fin 2))).Nonempty := by decide
    have hd1 : (Finset.univ \ ({0} : Finset (Fin 2))).min' hex1 = 1 := by decide +revert
    have hupd1 : Function.update (![1, 1] : Fin 2 → ℤ) 1 ((![1, 1] : Fin 2 → ℤ) 1 + 1) =
        ![1, 2] := by ext i; fin_cases i <;> rfl
    have hins0 : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := rfl
    rw [hins0, caapInnerNoReset]; simp only [hex1, ↓reduceDIte]; rw [hd1, hupd1]
    have hleg12 : IsLegalExpansion M act P_rem P_fixed ⟨![0, 1], ![0, 1] + ![1, 2]⟩ :=
      @of_decide_eq_true _ (decideIsLegalExpansionFinset (unitBounds2D ![2, 3])
        noResetActFinset {⟨![0, 1], ![1, 2]⟩, ⟨![0, 2], ![1, 3]⟩, ⟨![1, 0], ![2, 3]⟩}
        {⟨![0, 0], ![1, 1]⟩} ⟨![0, 1], ![0, 1] + ![1, 2]⟩) (by decide)
    have h12_1 : ¬ (¬ SatisfiesRule1 M act ⟨![0, 1], ![0, 1] + ![1, 2]⟩ ∨
        ¬ SatisfiesRule2 P_fixed ⟨![0, 1], ![0, 1] + ![1, 2]⟩) := by
      push Not; exact ⟨(isLegalExpansion_iff.mp hleg12).1, (isLegalExpansion_iff.mp hleg12).2.1⟩
    have h3_1 : ¬ ¬ SatisfiesRule3 P_rem ⟨![0, 1], ![0, 1] + ![1, 2]⟩ :=
      not_not.mpr (isLegalExpansion_iff.mp hleg12).2.2
    simp only [h12_1, ↓reduceDIte, h3_1, ↓reduceIte]
    have hupd2 : Function.update (![1, 2] : Fin 2 → ℤ) 1 ((![1, 2] : Fin 2 → ℤ) 1 + 1) =
        ![1, 3] := by ext i; fin_cases i <;> rfl
    rw [caapInnerNoReset]; simp only [hex1, ↓reduceDIte]; rw [hd1, hupd2]
    have h12_2 : ¬ SatisfiesRule1 M act ⟨![0, 1], ![0, 1] + ![1, 3]⟩ ∨
        ¬ SatisfiesRule2 P_fixed ⟨![0, 1], ![0, 1] + ![1, 3]⟩ :=
      Or.inl (@of_decide_eq_false _ (decideSatisfiesRule1Finset (unitBounds2D ![2, 3])
        noResetActFinset ⟨![0, 1], ![0, 1] + ![1, 3]⟩) (by decide))
    simp only [h12_2, ↓reduceDIte]
    have hex_done : ¬ (Finset.univ \ insert (1 : Fin 2) ({0} : Finset (Fin 2))).Nonempty := by
      decide
    rw [caapInnerNoReset]; simp only [hex_done, ↓reduceDIte]
  have hleg22 : IsLegalExpansion M (M.treeCellAction T) P_rem P_fixed
      ⟨pMin, pMin + Function.update (![1, 2] : Fin 2 → ℤ) 0 2⟩ := by
    have hupd : Function.update (![1, 2] : Fin 2 → ℤ) 0 2 = ![2, 2] := by ext i; fin_cases i <;> rfl
    rw [hact, hpMin, hupd]
    exact @of_decide_eq_true _ (decideIsLegalExpansionFinset (unitBounds2D ![2, 3])
      noResetActFinset {⟨![0, 1], ![1, 2]⟩, ⟨![0, 2], ![1, 3]⟩, ⟨![1, 0], ![2, 3]⟩}
      {⟨![0, 0], ![1, 1]⟩} ⟨![0, 1], ![0, 1] + ![2, 2]⟩) (by decide)
  exact ⟨hleaves, hinit, hrep0, hrun, hleg22, fun hmax ↦ (isMaximalExpansionVec_iff.mp hmax).2 0
    hleg22⟩
private def twoDimJumpOrigRegions : Finset (IndexRegion 2) :=
  {⟨![1, 1], ![2, 3]⟩, ⟨![2, 0], ![4, 2]⟩, ⟨![3, 2], ![5, 4]⟩,
   ⟨![1, 3], ![3, 5]⟩, ⟨![2, 2], ![3, 3]⟩, ⟨![0, 0], ![2, 1]⟩,
   ⟨![4, 0], ![5, 2]⟩, ⟨![0, 1], ![1, 5]⟩, ⟨![3, 4], ![5, 5]⟩}
private def twoDimJumpFixedRegions : Finset (IndexRegion 2) :=
  {⟨![4, 2], ![5, 4]⟩, ⟨![1, 4], ![3, 5]⟩}
private lemma twoDimJumpOrigRegions_disjoint_dec :
    ∀ R₁ ∈ twoDimJumpOrigRegions, ∀ R₂ ∈ twoDimJumpOrigRegions,
      R₁ ≠ R₂ → ¬ (R₁.inter R₂).IsValid := by decide
/-- Suboptimality of single-dimension repair: there exist a 2D pairwise-disjoint partition `P_orig`
of `[0, 5)²` and fixed set `P_fixed` where `Δ₀ = ![1, 2]` from `pMin = ![1, 1]` satisfies
`IsMaximalExpansionVec` and `repairAlongDim` returns `none` in every dimension, yet the
simultaneous 2D jump `Δ* = ![3, 3]` (`Δ₀ 0 < Δ* 0` and `Δ₀ 1 < Δ* 1`) is legal. -/
theorem exists_1d_repair_not_globally_optimal :
    ∃ (M : BoundsTable 2) (cellAction : (Fin 2 → ℤ) → Set Bool)
      (P_orig P_fixed : Finset (IndexRegion 2)) (pMin Δ₀ Δstar : Fin 2 → ℤ),
      (P_orig : Set (IndexRegion 2)).PairwiseDisjoint IndexRegion.cells ∧
      IsMaximalExpansionVec M cellAction P_orig P_fixed pMin Δ₀ ∧
      (∀ d : Fin 2, repairAlongDim M cellAction P_orig P_fixed pMin Δ₀ d = none) ∧
      Δ₀ 0 < Δstar 0 ∧ Δ₀ 1 < Δstar 1 ∧
      IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δstar⟩ := by
  have hdisj : (twoDimJumpOrigRegions : Set (IndexRegion 2)).PairwiseDisjoint IndexRegion.cells :=
    fun R₁ h₁ R₂ h₂ hne ↦ (R₁.disjoint_cells_iff_not_inter_isValid R₂).mpr
      (twoDimJumpOrigRegions_disjoint_dec R₁ h₁ R₂ h₂ hne)
  refine ⟨unitBounds2D ![5, 5], fun p ↦ (constTrueFinset p : Set Bool),
    twoDimJumpOrigRegions, twoDimJumpFixedRegions, ![1, 1], ![1, 2], ![3, 3], hdisj,
    @of_decide_eq_true _ (decideIsMaximalExpansionVecFinset (unitBounds2D ![5, 5]) constTrueFinset
      twoDimJumpOrigRegions twoDimJumpFixedRegions ![1, 1] ![1, 2]) (by decide),
    fun d ↦ by rw [repairAlongDim_eq_repairAlongDimFinset]; fin_cases d <;> decide,
    by norm_num, by norm_num,
    @of_decide_eq_true _ (decideIsLegalExpansionFinset (unitBounds2D ![5, 5]) constTrueFinset
      twoDimJumpOrigRegions twoDimJumpFixedRegions ⟨![1, 1], ![1, 1] + ![3, 3]⟩) (by decide)⟩
end RepairAndDiscrepancies

/-! ### 3. Repaired CAAP Algorithm, Residual Invariants, and Coarsening Correctness -/

section RepairedCaapInner
variable {k : ℕ} {A : Type*}
/-- Repaired CAAP inner loop with dimension-exhaustion reset: whenever `Δ` strictly increases
(either directly or via `repairAlongDim`), `exhausted` is reset to `∅` so previously blocked
dimensions are reconsidered. -/
noncomputable def caapExpandRegionLoop (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_orig P_fixed : Finset (IndexRegion k)) (pMin Δ : Fin k → ℤ)
    (exhausted : Finset (Fin k)) : Fin k → ℤ :=
  if hex : (Finset.univ \ exhausted).Nonempty then
    let d := (Finset.univ \ exhausted).min' hex
    let Δ' := Function.update Δ d (Δ d + 1)
    let R' : IndexRegion k := ⟨pMin, pMin + Δ'⟩
    @dite _ (¬ SatisfiesRule1 M cellAction R' ∨ ¬ SatisfiesRule2 P_fixed R')
      (Classical.propDecidable _)
      (fun _ ↦
        have hterm : k - (insert d exhausted).card < k - exhausted.card :=
          card_lt_of_notMem (notMem_of_sdiff_min hex)
        caapExpandRegionLoop M cellAction P_orig P_fixed pMin Δ (insert d exhausted))
      (fun h12 ↦
        if ¬ SatisfiesRule3 P_orig R' then
          match hrep : repairAlongDim M cellAction P_orig P_fixed pMin Δ d with
          | some Δ'' =>
            have hterm : slackToGridBound M pMin Δ'' < slackToGridBound M pMin Δ := by
              obtain ⟨hlt, hoth, hleg⟩ := repairAlongDim_spec hrep
              exact slackToGridBound_lt_of_increase hlt hoth
                ((satisfiesRule1_iff.mp (isLegalExpansion_iff.mp hleg).1).2.1 d).2
            caapExpandRegionLoop M cellAction P_orig P_fixed pMin Δ'' ∅
          | none =>
            have hterm : k - (insert d exhausted).card < k - exhausted.card :=
              card_lt_of_notMem (notMem_of_sdiff_min hex)
            caapExpandRegionLoop M cellAction P_orig P_fixed pMin Δ (insert d exhausted)
        else
          have hterm : slackToGridBound M pMin Δ' < slackToGridBound M pMin Δ := by
            push Not at h12
            have hlt : Δ d < Δ' d := by change Δ d < Function.update Δ d (Δ d + 1) d; simp
            exact slackToGridBound_lt_of_increase hlt (fun j hj ↦ Function.update_of_ne hj _ _)
              ((satisfiesRule1_iff.mp h12.1).2.1 d).2
          caapExpandRegionLoop M cellAction P_orig P_fixed pMin Δ' ∅)
  else Δ
termination_by (slackToGridBound M pMin Δ, k - exhausted.card)
/-- Repaired CAAP region-expansion operator starting from `exhausted = ∅`. -/
noncomputable def caapExpandRegion (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_orig P_fixed : Finset (IndexRegion k)) (pMin Δ₀ : Fin k → ℤ) : Fin k → ℤ :=
  caapExpandRegionLoop M cellAction P_orig P_fixed pMin Δ₀ ∅
theorem caapExpandRegion_def (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_orig P_fixed : Finset (IndexRegion k)) (pMin Δ₀ : Fin k → ℤ) :
    caapExpandRegion M cellAction P_orig P_fixed pMin Δ₀ =
      caapExpandRegionLoop M cellAction P_orig P_fixed pMin Δ₀ ∅ := by rfl
private lemma caapExpandRegionLoop_ge (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_orig P_fixed : Finset (IndexRegion k)) (pMin Δ : Fin k → ℤ)
    (exhausted : Finset (Fin k)) :
    ∀ i, Δ i ≤ caapExpandRegionLoop M cellAction P_orig P_fixed pMin Δ exhausted i := by
  classical
  induction hmeas : (slackToGridBound M pMin Δ, k - exhausted.card) using
      WellFounded.induction (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf generalizing Δ exhausted with
  | _ _ ih =>
    subst hmeas; intro i; rw [caapExpandRegionLoop]; split_ifs with hex
    · dsimp only; split_ifs with h12 h3
      · exact ih _ (Prod.Lex.right _ (card_lt_of_notMem (notMem_of_sdiff_min hex)))
          Δ (insert _ exhausted) rfl i
      · set d := (Finset.univ \ exhausted).min' hex
        set Δ' := Function.update Δ d (Δ d + 1); push Not at h12
        have hlt : Δ d < Δ' d := by change Δ d < Function.update Δ d (Δ d + 1) d; simp
        have hslk := slackToGridBound_lt_of_increase hlt
          (fun j hj ↦ Function.update_of_ne hj _ _) ((satisfiesRule1_iff.mp h12.1).2.1 d).2
        have hrec := ih _ (Prod.Lex.left _ _ hslk) Δ' ∅ rfl i
        rcases eq_or_ne i d with rfl | hi
        · exact le_trans (le_of_lt hlt) hrec
        · have heq : Δ' i = Δ i := Function.update_of_ne hi _ _; rw [← heq]; exact hrec
      · set d := (Finset.univ \ exhausted).min' hex
        cases hrep : repairAlongDim M cellAction P_orig P_fixed pMin Δ d with
        | some Δ'' =>
          obtain ⟨hlt, hoth, hleg⟩ := repairAlongDim_spec hrep
          have hslk := slackToGridBound_lt_of_increase hlt hoth
            ((satisfiesRule1_iff.mp (isLegalExpansion_iff.mp hleg).1).2.1 d).2
          have hrec := ih _ (Prod.Lex.left _ _ hslk) Δ'' ∅ rfl i
          rcases eq_or_ne i d with rfl | hi
          · exact le_trans (le_of_lt hlt) hrec
          · rw [← hoth i hi]; exact hrec
        | none =>
          exact ih _ (Prod.Lex.right _ (card_lt_of_notMem (notMem_of_sdiff_min hex)))
            Δ (insert d exhausted) rfl i
    · exact le_rfl
/-- Unconditional coordinatewise lower bound: `caapExpandRegion` never shrinks `Δ₀`. -/
theorem caapExpandRegion_ge_init (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_orig P_fixed : Finset (IndexRegion k)) (pMin Δ₀ : Fin k → ℤ) (i : Fin k) :
    Δ₀ i ≤ caapExpandRegion M cellAction P_orig P_fixed pMin Δ₀ i :=
  caapExpandRegionLoop_ge M cellAction P_orig P_fixed pMin Δ₀ ∅ i
private lemma caapExpandRegionLoop_spec {M : BoundsTable k} {cellAction : (Fin k → ℤ) → Set A}
    {P_orig P_fixed : Finset (IndexRegion k)} {pMin Δ : Fin k → ℤ} {exhausted : Finset (Fin k)}
    (hleg : IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ⟩)
    (hexh : ∀ i ∈ exhausted,
      ¬ IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Function.update Δ i (Δ i + 1)⟩) :
    (∀ i, Δ i ≤ caapExpandRegionLoop M cellAction P_orig P_fixed pMin Δ exhausted i) ∧
      IsMaximalExpansionVec M cellAction P_orig P_fixed pMin
        (caapExpandRegionLoop M cellAction P_orig P_fixed pMin Δ exhausted) := by
  classical
  refine ⟨caapExpandRegionLoop_ge M cellAction P_orig P_fixed pMin Δ exhausted, ?_⟩
  induction hmeas : (slackToGridBound M pMin Δ, k - exhausted.card) using
      WellFounded.induction (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf generalizing Δ exhausted with
  | _ _ ih =>
    subst hmeas; rw [caapExpandRegionLoop]; split_ifs with hex
    · dsimp only; split_ifs with h12 h3
      · set d := (Finset.univ \ exhausted).min' hex
        have hnot_d : ¬ IsLegalExpansion M cellAction P_orig P_fixed
            ⟨pMin, pMin + Function.update Δ d (Δ d + 1)⟩ := fun hl ↦
          h12.elim (fun hr1 ↦ hr1 (isLegalExpansion_iff.mp hl).1)
            (fun hr2 ↦ hr2 (isLegalExpansion_iff.mp hl).2.1)
        refine ih _ (Prod.Lex.right _ (card_lt_of_notMem (notMem_of_sdiff_min hex)))
          hleg (fun i hi ↦ ?_) rfl
        rcases Finset.mem_insert.mp hi with rfl | hi' <;> [exact hnot_d; exact hexh i hi']
      · set d := (Finset.univ \ exhausted).min' hex
        set Δ' := Function.update Δ d (Δ d + 1); push Not at h12
        have hlt : Δ d < Δ' d := by change Δ d < Function.update Δ d (Δ d + 1) d; simp
        exact ih _ (Prod.Lex.left _ _ (slackToGridBound_lt_of_increase hlt
            (fun j hj ↦ Function.update_of_ne hj _ _) ((satisfiesRule1_iff.mp h12.1).2.1 d).2))
          (isLegalExpansion_iff.mpr ⟨h12.1, h12.2, h3⟩)
          (fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)) rfl
      · set d := (Finset.univ \ exhausted).min' hex
        cases hrep : repairAlongDim M cellAction P_orig P_fixed pMin Δ d with
        | some Δ'' =>
          obtain ⟨hlt, hoth, hleg''⟩ := repairAlongDim_spec hrep
          exact ih _ (Prod.Lex.left _ _ (slackToGridBound_lt_of_increase hlt hoth
              ((satisfiesRule1_iff.mp (isLegalExpansion_iff.mp hleg'').1).2.1 d).2))
            hleg'' (fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)) rfl
        | none =>
          refine ih _ (Prod.Lex.right _ (card_lt_of_notMem (notMem_of_sdiff_min hex)))
            hleg (fun i hi ↦ ?_) rfl
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact fun hl ↦ h3 (isLegalExpansion_iff.mp hl).2.2
          · exact hexh i hi'
    · refine isMaximalExpansionVec_iff.mpr ⟨hleg, fun i ↦ hexh i ?_⟩
      by_contra hni; exact hex ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩⟩
/-- Postcondition correctness of `caapExpandRegion`: for any legal initial vector `Δ₀`,
`caapExpandRegion` terminates and returns `Δ ≥ Δ₀` satisfying `IsMaximalExpansionVec`. -/
theorem caapExpandRegion_isMaximalExpansionVec {M : BoundsTable k}
    {cellAction : (Fin k → ℤ) → Set A} {P_orig P_fixed : Finset (IndexRegion k)}
    {pMin Δ₀ : Fin k → ℤ}
    (h₀ : IsLegalExpansion M cellAction P_orig P_fixed ⟨pMin, pMin + Δ₀⟩) :
    (∀ i, Δ₀ i ≤ caapExpandRegion M cellAction P_orig P_fixed pMin Δ₀ i) ∧
      IsMaximalExpansionVec M cellAction P_orig P_fixed pMin
        (caapExpandRegion M cellAction P_orig P_fixed pMin Δ₀) :=
  caapExpandRegionLoop_spec h₀ (fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem))
end RepairedCaapInner

section ResidualStateAndOuterLoop
variable {k : ℕ} {A : Type*}
/-- Outer-loop partition invariant for `(P_fixed, P_rem)`: every fixed and residual region is
valid, in-grid, and action-homogeneous (`SatisfiesRule1`), all fixed and residual regions are
mutually cell-disjoint, and their union equals `M.domainRegion.cells`. -/
structure IsValidResidualState (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_fixed P_rem : Finset (IndexRegion k)) : Prop where
  /-- Every fixed region is valid, in-grid, and has constant `cellAction`. -/
  rule1_fixed : ∀ R ∈ P_fixed, SatisfiesRule1 M cellAction R
  /-- Every residual region is valid, in-grid, and has constant `cellAction`. -/
  rule1_rem : ∀ R ∈ P_rem, SatisfiesRule1 M cellAction R
  /-- Fixed regions are pairwise cell-disjoint. -/
  disjoint_fixed : (P_fixed : Set (IndexRegion k)).PairwiseDisjoint IndexRegion.cells
  /-- Residual regions are pairwise cell-disjoint. -/
  disjoint_rem : (P_rem : Set (IndexRegion k)).PairwiseDisjoint IndexRegion.cells
  /-- Every fixed region is cell-disjoint from every residual region. -/
  disjoint_cross : ∀ Rf ∈ P_fixed, ∀ Rr ∈ P_rem, Disjoint Rf.cells Rr.cells
  /-- Fixed and residual regions together partition `M.domainRegion.cells`. -/
  union_eq_domain : (⋃ R ∈ P_fixed, R.cells) ∪ (⋃ R ∈ P_rem, R.cells) = M.domainRegion.cells
@[simp, grind =] theorem isValidResidualState_iff {M : BoundsTable k}
    {cellAction : (Fin k → ℤ) → Set A} {P_fixed P_rem : Finset (IndexRegion k)} :
    IsValidResidualState M cellAction P_fixed P_rem ↔
      (∀ R ∈ P_fixed, SatisfiesRule1 M cellAction R) ∧
      (∀ R ∈ P_rem, SatisfiesRule1 M cellAction R) ∧
      (P_fixed : Set (IndexRegion k)).PairwiseDisjoint IndexRegion.cells ∧
      (P_rem : Set (IndexRegion k)).PairwiseDisjoint IndexRegion.cells ∧
      (∀ Rf ∈ P_fixed, ∀ Rr ∈ P_rem, Disjoint Rf.cells Rr.cells) ∧
      (⋃ R ∈ P_fixed, R.cells) ∪ (⋃ R ∈ P_rem, R.cells) = M.domainRegion.cells :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
theorem isValidResidualState_def (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_fixed P_rem : Finset (IndexRegion k)) :
    IsValidResidualState M cellAction P_fixed P_rem ↔
      (∀ R ∈ P_fixed, SatisfiesRule1 M cellAction R) ∧
      (∀ R ∈ P_rem, SatisfiesRule1 M cellAction R) ∧
      (P_fixed : Set (IndexRegion k)).PairwiseDisjoint IndexRegion.cells ∧
      (P_rem : Set (IndexRegion k)).PairwiseDisjoint IndexRegion.cells ∧
      (∀ Rf ∈ P_fixed, ∀ Rr ∈ P_rem, Disjoint Rf.cells Rr.cells) ∧
      (⋃ R ∈ P_fixed, R.cells) ∪ (⋃ R ∈ P_rem, R.cells) = M.domainRegion.cells :=
  isValidResidualState_iff (M := M)
/-- Update the residual partition `P_rem` after fixing an expanded region `R_exp` by replacing each
`R ∈ P_rem` with `R.sdiffResidual R_exp` (dropping regions covered by `R_exp`). -/
def residualStep (P_rem : Finset (IndexRegion k)) (R_exp : IndexRegion k) :
    Finset (IndexRegion k) :=
  P_rem.biUnion fun R ↦ match R.sdiffResidual R_exp with | none => ∅ | some Q => {Q}
theorem residualStep_def (P_rem : Finset (IndexRegion k)) (R_exp : IndexRegion k) :
    residualStep P_rem R_exp =
      P_rem.biUnion fun R ↦ match R.sdiffResidual R_exp with | none => ∅ | some Q => {Q} := by rfl
@[simp, grind =] theorem mem_residualStep_iff {P_rem : Finset (IndexRegion k)}
    {R_exp Q : IndexRegion k} :
    Q ∈ residualStep P_rem R_exp ↔ ∃ R ∈ P_rem, R.sdiffResidual R_exp = some Q := by
  rw [residualStep_def, Finset.mem_biUnion]
  refine exists_congr fun R ↦ and_congr_right fun _ ↦ ?_
  cases R.sdiffResidual R_exp <;> simp [eq_comm]
/-- Whenever `Δ ≥ R₀.pMax - R₀.pMin`, `R₀` is covered by `⟨R₀.pMin, R₀.pMin + Δ⟩`, so
`R₀.sdiffResidual ⟨R₀.pMin, R₀.pMin + Δ⟩ = none`. -/
theorem sdiffResidual_eq_none_of_ge_init (R₀ : IndexRegion k) {Δ : Fin k → ℤ}
    (hΔ : ∀ i, R₀.pMax i - R₀.pMin i ≤ Δ i) :
    R₀.sdiffResidual ⟨R₀.pMin, R₀.pMin + Δ⟩ = none := by
  rw [IndexRegion.sdiffResidual_eq_none_iff]; intro p hp
  rw [IndexRegion.mem_cells_iff] at hp ⊢; intro i
  have hi := hΔ i; have hpi := hp i; exact ⟨hpi.1, by change p i < R₀.pMin i + Δ i; omega⟩
/-- Fixing `R_exp = ⟨R₀.pMin, R₀.pMin + Δ⟩` (`Δ ≥ R₀.pMax - R₀.pMin`) for `R₀ ∈ P_rem` strictly
decreases the cardinality of the residual region set `P_rem`. -/
theorem residualStep_card_lt {P_rem : Finset (IndexRegion k)} {R₀ : IndexRegion k}
    (hR₀ : R₀ ∈ P_rem) {Δ : Fin k → ℤ} (hΔ : ∀ i, R₀.pMax i - R₀.pMin i ≤ Δ i) :
    (residualStep P_rem ⟨R₀.pMin, R₀.pMin + Δ⟩).card < P_rem.card := by
  set R_exp : IndexRegion k := ⟨R₀.pMin, R₀.pMin + Δ⟩
  set f : IndexRegion k → Finset (IndexRegion k) := fun R ↦
    match R.sdiffResidual R_exp with | none => ∅ | some Q => {Q}
  have hfR₀ : f R₀ = ∅ := by simp [f, R_exp, sdiffResidual_eq_none_of_ge_init R₀ hΔ]
  have hfeq : residualStep P_rem R_exp = (P_rem.erase R₀).biUnion f := by
    change P_rem.biUnion f = (P_rem.erase R₀).biUnion f
    conv_lhs => rw [← Finset.insert_erase hR₀]
    rw [Finset.biUnion_insert, hfR₀, Finset.empty_union]
  have hle1 : ∀ R ∈ P_rem.erase R₀, (f R).card ≤ 1 := fun R _ ↦ by
    dsimp only [f]; cases R.sdiffResidual R_exp <;> simp
  rw [hfeq]; exact lt_of_le_of_lt
    (le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum hle1) (by simp)))
    (Finset.card_erase_lt_of_mem hR₀)
/-- Non-increase of total region count: adding `R_exp` to `P_fixed` and replacing `P_rem` by
`residualStep P_rem R_exp` never increases `P_fixed.card + P_rem.card`. -/
theorem card_insert_add_residualStep_card_le (P_fixed : Finset (IndexRegion k))
    {P_rem : Finset (IndexRegion k)} {R₀ : IndexRegion k} (hR₀ : R₀ ∈ P_rem)
    {Δ : Fin k → ℤ} (hΔ : ∀ i, R₀.pMax i - R₀.pMin i ≤ Δ i) :
    (insert ⟨R₀.pMin, R₀.pMin + Δ⟩ P_fixed).card +
      (residualStep P_rem ⟨R₀.pMin, R₀.pMin + Δ⟩).card ≤ P_fixed.card + P_rem.card := by
  have hins := Finset.card_insert_le (⟨R₀.pMin, R₀.pMin + Δ⟩ : IndexRegion k) P_fixed
  have hlt := residualStep_card_lt hR₀ hΔ; omega
/-- Single-step outer-loop invariant preservation: fixing a legal expansion
`R_exp = ⟨R₀.pMin, R₀.pMin + Δ⟩` of `R₀ ∈ P_rem` preserves `IsValidResidualState`. -/
theorem isValidResidualState_step {M : BoundsTable k} {cellAction : (Fin k → ℤ) → Set A}
    {P_fixed P_rem : Finset (IndexRegion k)}
    (hinv : IsValidResidualState M cellAction P_fixed P_rem)
    {R₀ : IndexRegion k} {Δ : Fin k → ℤ}
    (hleg : IsLegalExpansion M cellAction P_rem P_fixed ⟨R₀.pMin, R₀.pMin + Δ⟩) :
    IsValidResidualState M cellAction (insert ⟨R₀.pMin, R₀.pMin + Δ⟩ P_fixed)
      (residualStep P_rem ⟨R₀.pMin, R₀.pMin + Δ⟩) := by
  set R_exp : IndexRegion k := ⟨R₀.pMin, R₀.pMin + Δ⟩
  obtain ⟨hR1_exp, hR2_exp, hR3_exp⟩ := isLegalExpansion_iff.mp hleg
  have hQ_cells : ∀ {R Q : IndexRegion k}, R ∈ P_rem → R.sdiffResidual R_exp = some Q →
      Q.IsValid ∧ Q.cells = R.cells \ R_exp.cells := fun {R Q} hR hQ ↦
    ⟨IndexRegion.sdiffResidual_some_valid hQ,
      IndexRegion.sdiffResidual_some_cells_eq_sdiff hQ (satisfiesRule3_iff.mp hR3_exp R hR)⟩
  refine ⟨fun R hR ↦ ?_, fun Q hQ ↦ ?_, ?_, ?_, fun Rf hRf Q hQ ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.mp hR with rfl | hRf <;> [exact hR1_exp; exact hinv.rule1_fixed R hRf]
  · obtain ⟨R, hR, hsdiff⟩ := mem_residualStep_iff.mp hQ
    obtain ⟨hQval, hQeq⟩ := hQ_cells hR hsdiff
    obtain ⟨_, hRin, acts, hRacts⟩ := satisfiesRule1_iff.mp (hinv.rule1_rem R hR)
    have hsub : Q.cells ⊆ R.cells := hQeq ▸ Set.sdiff_subset
    have hb := (Q.cells_subset_iff_bounds hQval).mp hsub
    exact satisfiesRule1_iff.mpr ⟨hQval, IndexRegion.inGrid_iff.mpr fun i ↦
      ⟨le_trans (IndexRegion.inGrid_iff.mp hRin i).1 (hb i).1,
        le_trans (hb i).2 (IndexRegion.inGrid_iff.mp hRin i).2⟩,
      acts, fun p hp ↦ hRacts p (hsub hp)⟩
  · intro R₁ h₁ R₂ h₂ hne
    rcases Finset.mem_coe.mp h₁ |> Finset.mem_insert.mp with rfl | h₁f <;>
      rcases Finset.mem_coe.mp h₂ |> Finset.mem_insert.mp with rfl | h₂f
    · exact False.elim (hne rfl)
    · exact satisfiesRule2_iff.mp hR2_exp R₂ h₂f
    · exact (satisfiesRule2_iff.mp hR2_exp R₁ h₁f).symm
    · exact hinv.disjoint_fixed h₁f h₂f hne
  · intro Q₁ h₁ Q₂ h₂ hne
    obtain ⟨R₁, hR₁, hs₁⟩ := mem_residualStep_iff.mp (Finset.mem_coe.mp h₁)
    obtain ⟨R₂, hR₂, hs₂⟩ := mem_residualStep_iff.mp (Finset.mem_coe.mp h₂)
    have hRne : R₁ ≠ R₂ := fun heq ↦ by subst heq; rw [hs₁] at hs₂; exact hne (Option.some.inj hs₂)
    exact (hinv.disjoint_rem hR₁ hR₂ hRne).mono ((hQ_cells hR₁ hs₁).2 ▸ Set.sdiff_subset)
      ((hQ_cells hR₂ hs₂).2 ▸ Set.sdiff_subset)
  · obtain ⟨R, hR, hsdiff⟩ := mem_residualStep_iff.mp hQ; rw [(hQ_cells hR hsdiff).2]
    rcases Finset.mem_insert.mp hRf with rfl | hRf'
    · exact disjoint_sdiff_self_right
    · exact (hinv.disjoint_cross Rf hRf' R hR).mono_right Set.sdiff_subset
  · rw [← hinv.union_eq_domain]; ext p
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, mem_residualStep_iff]
    constructor
    · rintro (⟨Rf, rfl | hRf, hp⟩ | ⟨Q, ⟨R, hR, hsdiff⟩, hpQ⟩)
      · have hgrid := (satisfiesRule1_iff.mp hR1_exp).2.1
        rw [IndexRegion.mem_cells_iff] at hp
        have hp_dom : p ∈ M.domainRegion.cells := IndexRegion.mem_cells_iff.mpr fun i ↦ by
          rw [BoundsTable.domainRegion_pMin, BoundsTable.domainRegion_pMax, Pi.zero_apply]
          exact ⟨le_trans (IndexRegion.inGrid_iff.mp hgrid i).1 (hp i).1,
            lt_of_lt_of_le (hp i).2 (IndexRegion.inGrid_iff.mp hgrid i).2⟩
        rw [← hinv.union_eq_domain] at hp_dom
        simpa only [Set.mem_union, Set.mem_iUnion] using hp_dom
      · exact Or.inl ⟨Rf, hRf, hp⟩
      · rw [(hQ_cells hR hsdiff).2] at hpQ; exact Or.inr ⟨R, hR, hpQ.1⟩
    · rintro (⟨Rf, hRf, hp⟩ | ⟨R, hR, hpR⟩)
      · exact Or.inl ⟨Rf, Or.inr hRf, hp⟩
      · by_cases hp_exp : p ∈ R_exp.cells
        · exact Or.inl ⟨R_exp, Or.inl rfl, hp_exp⟩
        · cases hsdiff : R.sdiffResidual R_exp with
          | none => exact False.elim (hp_exp (((R.sdiffResidual_eq_none_iff R_exp).mp hsdiff) hpR))
          | some Q =>
            refine Or.inr ⟨Q, ⟨R, hR, hsdiff⟩, ?_⟩
            rw [(hQ_cells hR hsdiff).2]; exact ⟨hpR, hp_exp⟩
/-- Strict lexicographic order on grid index vectors `Fin k → ℤ`. -/
def LexLtCorner (p q : Fin k → ℤ) : Prop := ∃ i : Fin k, (∀ j < i, p j = q j) ∧ p i < q i
theorem lexLtCorner_def (p q : Fin k → ℤ) :
    LexLtCorner p q = ∃ i : Fin k, (∀ j < i, p j = q j) ∧ p i < q i := by rfl
@[simp, grind =] theorem lexLtCorner_iff {p q : Fin k → ℤ} :
    LexLtCorner p q ↔ ∃ i : Fin k, (∀ j < i, p j = q j) ∧ p i < q i := by rfl
private lemma lexLtCorner_irrefl (p : Fin k → ℤ) : ¬ LexLtCorner p p := by
  rintro ⟨i, _, hlt⟩; exact lt_irrefl _ hlt
private lemma lexLtCorner_trans {p q r : Fin k → ℤ}
    (hpq : LexLtCorner p q) (hqr : LexLtCorner q r) : LexLtCorner p r := by
  rcases hpq with ⟨i₁, heq₁, hlt₁⟩; rcases hqr with ⟨i₂, heq₂, hlt₂⟩
  rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
  · exact ⟨i₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j (lt_trans hj h12)), heq₂ i₁ h12 ▸ hlt₁⟩
  · exact ⟨i₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j hj), lt_trans hlt₁ hlt₂⟩
  · exact ⟨i₂, fun j hj ↦ (heq₁ j (lt_trans hj h21)).trans (heq₂ j hj), (heq₁ i₂ h21).symm ▸ hlt₂⟩
private lemma lexLtCorner_trichotomous (p q : Fin k → ℤ) :
    p = q ∨ LexLtCorner p q ∨ LexLtCorner q p := by
  by_cases hpq : p = q
  · exact Or.inl hpq
  · right
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ p i ≠ q i
    have hSne : S.Nonempty := by
      rcases Function.ne_iff.mp hpq with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := S.min' hSne
    have hi₀_ne : p i₀ ≠ q i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hprev : ∀ j < i₀, p j = q j := fun j hj ↦ by
      by_contra hjne
      exact not_lt_of_ge (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩)) hj
    rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
    · exact Or.inl ⟨i₀, hprev, hlt⟩
    · exact Or.inr ⟨i₀, fun j hj ↦ (hprev j hj).symm, hgt⟩
private def lexLtRegion (R₁ R₂ : IndexRegion k) : Prop :=
  LexLtCorner R₁.pMin R₂.pMin ∨ (R₁.pMin = R₂.pMin ∧ LexLtCorner R₁.pMax R₂.pMax)
private lemma lexLtRegion_trans {R₁ R₂ R₃ : IndexRegion k}
    (h12 : lexLtRegion R₁ R₂) (h23 : lexLtRegion R₂ R₃) : lexLtRegion R₁ R₃ := by
  rcases h12 with hm12 | ⟨he12, hx12⟩ <;> rcases h23 with hm23 | ⟨he23, hx23⟩
  · exact Or.inl (lexLtCorner_trans hm12 hm23)
  · exact Or.inl (he23 ▸ hm12)
  · exact Or.inl (he12.symm ▸ hm23)
  · exact Or.inr ⟨he12.trans he23, lexLtCorner_trans hx12 hx23⟩
private lemma lexLtRegion_trichotomous (R₁ R₂ : IndexRegion k) :
    R₁ = R₂ ∨ lexLtRegion R₁ R₂ ∨ lexLtRegion R₂ R₁ := by
  rcases lexLtCorner_trichotomous R₁.pMin R₂.pMin with hmin | hlt | hgt
  · rcases lexLtCorner_trichotomous R₁.pMax R₂.pMax with hmax | hlt' | hgt'
    · exact Or.inl (IndexRegion.ext hmin hmax)
    · exact Or.inr (Or.inl (Or.inr ⟨hmin, hlt'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hmin.symm, hgt'⟩))
  · exact Or.inr (Or.inl (Or.inl hlt))
  · exact Or.inr (Or.inr (Or.inl hgt))
private lemma exists_lexMin_region (P : Finset (IndexRegion k)) (hP : P.Nonempty) :
    ∃ R₀ ∈ P, ∀ R ∈ P, R₀ = R ∨ lexLtRegion R₀ R := by
  classical
  induction P using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hP)
  | @insert a s _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨b, hb, hmin⟩ := ih hs
      rcases lexLtRegion_trichotomous a b with rfl | hab | hba
      · exact ⟨a, Finset.mem_insert_self a s, fun R hR ↦ by
          rcases Finset.mem_insert.mp hR with rfl | hRs <;> [exact Or.inl rfl; exact hmin R hRs]⟩
      · refine ⟨a, Finset.mem_insert_self a s, fun R hR ↦ ?_⟩
        rcases Finset.mem_insert.mp hR with rfl | hRs
        · exact Or.inl rfl
        · exact (hmin R hRs).elim (fun h ↦ Or.inr (h ▸ hab))
            (fun hbR ↦ Or.inr (lexLtRegion_trans hab hbR))
      · refine ⟨b, Finset.mem_insert_of_mem hb, fun R hR ↦ ?_⟩
        rcases Finset.mem_insert.mp hR with rfl | hRs <;> [exact Or.inr hba; exact hmin R hRs]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨a, Finset.mem_singleton_self a, fun R hR ↦ Or.inl (Finset.mem_singleton.mp hR).symm⟩
/-- Deterministically select the region in `P_rem` with lexicographically smallest `pMin`
(breaking ties by `pMax`), prioritizing lower regions in the grid order. -/
noncomputable def chooseLowestRegion (P_rem : Finset (IndexRegion k)) (hrem : P_rem.Nonempty) :
    IndexRegion k := (exists_lexMin_region P_rem hrem).choose
theorem chooseLowestRegion_mem (P_rem : Finset (IndexRegion k)) (hrem : P_rem.Nonempty) :
    chooseLowestRegion P_rem hrem ∈ P_rem := (exists_lexMin_region P_rem hrem).choose_spec.1
/-- `chooseLowestRegion P_rem hrem` has lexicographically minimal `pMin` across `P_rem`. -/
theorem chooseLowestRegion_pMin_minimal (P_rem : Finset (IndexRegion k)) (hrem : P_rem.Nonempty)
    {R : IndexRegion k} (hR : R ∈ P_rem) :
    ¬ LexLtCorner R.pMin (chooseLowestRegion P_rem hrem).pMin := by
  intro hlt
  rcases (exists_lexMin_region P_rem hrem).choose_spec.2 R hR with heq | (hlt' | ⟨heq', _⟩)
  · exact lexLtCorner_irrefl R.pMin (heq ▸ hlt)
  · exact lexLtCorner_irrefl R.pMin (lexLtCorner_trans hlt hlt')
  · exact lexLtCorner_irrefl R.pMin (heq' ▸ hlt)
private lemma chooseLowestRegion_unique {P_rem : Finset (IndexRegion k)} (hrem : P_rem.Nonempty)
    {R₀ : IndexRegion k} (hmem : R₀ ∈ P_rem) (hmin : ∀ R ∈ P_rem, R₀ = R ∨ lexLtRegion R₀ R) :
    chooseLowestRegion P_rem hrem = R₀ := by
  let C := chooseLowestRegion P_rem hrem
  rcases (exists_lexMin_region P_rem hrem).choose_spec.2 R₀ hmem with heq | hlt1
  · exact heq
  · rcases hmin C (chooseLowestRegion_mem P_rem hrem) with heq | hlt2
    · exact heq.symm
    · exact (lexLtRegion_trans hlt1 hlt2).elim
        (fun hm ↦ False.elim (lexLtCorner_irrefl C.pMin hm))
        (fun ⟨_, hx⟩ ↦ False.elim (lexLtCorner_irrefl C.pMax hx))
/-- Outer loop of the repaired CAAP coarsening algorithm, terminating unconditionally by
`P_rem.card`. -/
noncomputable def caapCoarsenLoop (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_fixed P_rem : Finset (IndexRegion k)) : List (IndexRegion k × Set A) :=
  if hrem : P_rem.Nonempty then
    let R₀ := chooseLowestRegion P_rem hrem
    let Δ := caapExpandRegion M cellAction P_rem P_fixed R₀.pMin (R₀.pMax - R₀.pMin)
    let R_exp : IndexRegion k := ⟨R₀.pMin, R₀.pMin + Δ⟩
    (R_exp, cellAction R₀.pMin) ::
      caapCoarsenLoop M cellAction (insert R_exp P_fixed) (residualStep P_rem R_exp)
  else []
termination_by P_rem.card
decreasing_by
  exact residualStep_card_lt (chooseLowestRegion_mem P_rem hrem)
    (caapExpandRegion_ge_init M cellAction P_rem P_fixed _ _)
/-- Full CAAP partition-coarsening algorithm starting from `P_fixed = ∅` and initial partition
`P_init`. -/
noncomputable def caapCoarsen (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_init : Finset (IndexRegion k)) : List (IndexRegion k × Set A) :=
  caapCoarsenLoop M cellAction ∅ P_init
theorem caapCoarsen_def (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_init : Finset (IndexRegion k)) :
    caapCoarsen M cellAction P_init = caapCoarsenLoop M cellAction ∅ P_init := by rfl
/-- End-to-end CAAP decision-tree compaction composing `caapCoarsen` with
`regionsToDecisionTree M M.domainRegion`. -/
noncomputable def caapCompactTree (M : BoundsTable k) (T : AxisDecisionTree k A)
    (P_init : Finset (IndexRegion k)) : AxisDecisionTree k A :=
  regionsToDecisionTree M M.domainRegion (caapCoarsen M (M.treeCellAction T) P_init)
theorem caapCompactTree_def (M : BoundsTable k) (T : AxisDecisionTree k A)
    (P_init : Finset (IndexRegion k)) :
    caapCompactTree M T P_init =
      regionsToDecisionTree M M.domainRegion (caapCoarsen M (M.treeCellAction T) P_init) := by rfl
private lemma caapCoarsenLoop_length_le (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_fixed P_rem : Finset (IndexRegion k)) :
    (caapCoarsenLoop M cellAction P_fixed P_rem).length ≤ P_rem.card := by
  induction hcard : P_rem.card using Nat.strong_induction_on generalizing P_fixed P_rem with
  | _ _ ih =>
    subst hcard; rw [caapCoarsenLoop]; split_ifs with hrem
    · dsimp only [List.length_cons]
      set R₀ := chooseLowestRegion P_rem hrem
      set R_exp : IndexRegion k :=
        ⟨R₀.pMin, R₀.pMin + caapExpandRegion M cellAction P_rem P_fixed R₀.pMin (R₀.pMax - R₀.pMin)⟩
      have hlt : (residualStep P_rem R_exp).card < P_rem.card :=
        residualStep_card_lt (chooseLowestRegion_mem P_rem hrem)
          (caapExpandRegion_ge_init M cellAction P_rem P_fixed R₀.pMin _)
      have hrec := ih _ hlt (insert R_exp P_fixed) (residualStep P_rem R_exp) rfl
      omega
    · simp
/-- `caapCoarsen` never produces more regions than the initial partition `P_init`. -/
theorem caapCoarsen_length_le (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_init : Finset (IndexRegion k)) :
    (caapCoarsen M cellAction P_init).length ≤ P_init.card :=
  caapCoarsenLoop_length_le M cellAction ∅ P_init
private lemma caapCoarsenLoop_invariant {M : BoundsTable k} {cellAction : (Fin k → ℤ) → Set A}
    {P_fixed P_rem : Finset (IndexRegion k)}
    (hinv : IsValidResidualState M cellAction P_fixed P_rem) :
    let out := caapCoarsenLoop M cellAction P_fixed P_rem
    out.Pairwise (fun x y ↦ Disjoint x.1.cells y.1.cells) ∧
      (∀ x ∈ out, SatisfiesRule1 M cellAction x.1 ∧
        (∀ p ∈ x.1.cells, cellAction p = x.2) ∧ (∀ Rf ∈ P_fixed, Disjoint x.1.cells Rf.cells)) ∧
      (⋃ R ∈ P_fixed, R.cells) ∪ (⋃ x ∈ out, x.1.cells) = M.domainRegion.cells := by
  induction hcard : P_rem.card using Nat.strong_induction_on generalizing P_fixed P_rem with
  | _ _ ih =>
    subst hcard; dsimp only; rw [caapCoarsenLoop]; split_ifs with hrem
    · dsimp only
      set R₀ := chooseLowestRegion P_rem hrem
      have hR₀ : R₀ ∈ P_rem := chooseLowestRegion_mem P_rem hrem
      have hinit_leg : IsLegalExpansion M cellAction P_rem P_fixed
          ⟨R₀.pMin, R₀.pMin + (R₀.pMax - R₀.pMin)⟩ :=
        isLegalExpansion_initial_of_mem hinv.disjoint_rem hR₀ (hinv.rule1_rem R₀ hR₀)
          (satisfiesRule2_iff.mpr fun Rf hRf ↦ (hinv.disjoint_cross Rf hRf R₀ hR₀).symm)
      obtain ⟨hge, hmax⟩ := caapExpandRegion_isMaximalExpansionVec hinit_leg
      set Δ := caapExpandRegion M cellAction P_rem P_fixed R₀.pMin (R₀.pMax - R₀.pMin)
      set R_exp : IndexRegion k := ⟨R₀.pMin, R₀.pMin + Δ⟩
      have hleg_exp : IsLegalExpansion M cellAction P_rem P_fixed R_exp :=
        (isMaximalExpansionVec_iff.mp hmax).1
      obtain ⟨hR1_exp, hR2_exp, _⟩ := isLegalExpansion_iff.mp hleg_exp
      obtain ⟨hpair_tail, hmem_tail, hcov_tail⟩ :=
        ih _ (residualStep_card_lt hR₀ hge) (isValidResidualState_step hinv hleg_exp) rfl
      have hacts_exp : ∀ p ∈ R_exp.cells, cellAction p = cellAction R₀.pMin := by
        obtain ⟨hval_exp, _, acts, hacts⟩ := satisfiesRule1_iff.mp hR1_exp
        exact fun p hp ↦ (hacts p hp).trans (hacts R₀.pMin (R_exp.pMin_mem_cells hval_exp)).symm
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy ↦
          ((hmem_tail y hy).2.2 R_exp (Finset.mem_insert_self R_exp P_fixed)).symm, hpair_tail⟩,
        fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxt
        · exact ⟨hR1_exp, hacts_exp, fun Rf hRf ↦ satisfiesRule2_iff.mp hR2_exp Rf hRf⟩
        · obtain ⟨hr1, hact, hdisj⟩ := hmem_tail x hxt
          exact ⟨hr1, hact, fun Rf hRf ↦ hdisj Rf (Finset.mem_insert_of_mem hRf)⟩
      · rw [← hcov_tail]; ext p
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, List.mem_cons]
        constructor
        · rintro (⟨R, hRf, hp⟩ | ⟨x, rfl | hxt, hp⟩)
          · exact Or.inl ⟨R, Or.inr hRf, hp⟩
          · exact Or.inl ⟨R_exp, Or.inl rfl, hp⟩
          · exact Or.inr ⟨x, hxt, hp⟩
        · rintro (⟨R, rfl | hRf, hp⟩ | ⟨x, hxt, hp⟩)
          · exact Or.inr ⟨(R_exp, cellAction R₀.pMin), Or.inl rfl, hp⟩
          · exact Or.inl ⟨R, hRf, hp⟩
          · exact Or.inr ⟨x, Or.inr hxt, hp⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hrem] at hinv
      exact ⟨List.Pairwise.nil, fun _ hx ↦ by simp at hx, by simpa using hinv.union_eq_domain⟩
/-- Pairwise disjointness of all coarsened regions produced by `caapCoarsen`. -/
theorem caapCoarsen_pairwise_disjoint {M : BoundsTable k} {cellAction : (Fin k → ℤ) → Set A}
    {P_init : Finset (IndexRegion k)} (hinit : IsValidResidualState M cellAction ∅ P_init) :
    (caapCoarsen M cellAction P_init).Pairwise (fun x y ↦ Disjoint x.1.cells y.1.cells) :=
  (caapCoarsenLoop_invariant hinit).1
/-- Exact discrete domain coverage of `caapCoarsen`. -/
theorem caapCoarsen_covers_domain {M : BoundsTable k} {cellAction : (Fin k → ℤ) → Set A}
    {P_init : Finset (IndexRegion k)} (hinit : IsValidResidualState M cellAction ∅ P_init) :
    M.domainRegion.cells ⊆ ⋃ x ∈ caapCoarsen M cellAction P_init, x.1.cells := by
  have hunion := (caapCoarsenLoop_invariant hinit).2.2
  simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.empty_union] at hunion
  exact hunion.symm.subset
/-- Action preservation of `caapCoarsen`: every output pair `(R, acts)` is a valid in-grid region
on whose continuous box `T.eval` evaluates constantly to `acts`. -/
theorem caapCoarsen_eval_eq {M : BoundsTable k} {T : AxisDecisionTree k A}
    {P_init : Finset (IndexRegion k)} (hconst : M.TreeCellConstant T)
    (hinit : IsValidResidualState M (M.treeCellAction T) ∅ P_init)
    {x : IndexRegion k × Set A} (hx : x ∈ caapCoarsen M (M.treeCellAction T) P_init)
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ x.1.toStateSet M) : T.eval s = x.2 := by
  obtain ⟨hr1, hcell, _⟩ := (caapCoarsenLoop_invariant hinit).2.1 x hx
  obtain ⟨hval, _, acts, hacts⟩ := (satisfiesRule1_treeCellAction_iff hconst x.1).mp hr1
  have hpmin : x.1.pMin ∈ x.1.cells := x.1.pMin_mem_cells hval
  have hsmin : M.stateAt x.1.pMin ∈ x.1.toStateSet M :=
    (x.1.stateAt_mem_toStateSet_iff M x.1.pMin).mpr hpmin
  exact (hacts s hs).trans
    ((hacts (M.stateAt x.1.pMin) hsmin).symm.trans (by simpa using hcell x.1.pMin hpmin))
/-- Functionality equivalence of `caapCompactTree`: for any `AxisDecisionTree k A` compatible with
`(M, P_init)`, `caapCompactTree M T P_init` evaluates identically to `T` on
`M.domainRegion.toStateSet M`. -/
theorem caapCompactTree_equivalentOn {M : BoundsTable k} {T : AxisDecisionTree k A}
    {P_init : Finset (IndexRegion k)} (hconst : M.TreeCellConstant T)
    (hinit : IsValidResidualState M (M.treeCellAction T) ∅ P_init) :
    (caapCompactTree M T P_init).EquivalentOn T (M.domainRegion.toStateSet M) := by
  by_cases hdom : M.domainRegion.IsValid
  · exact regionsToDecisionTree_equivalentOn M M.domainRegion
      (caapCoarsen M (M.treeCellAction T) P_init) T hdom
      (IndexRegion.inGrid_iff.mpr fun _ ↦ by simp)
      (caapCoarsen_pairwise_disjoint hinit) (caapCoarsen_covers_domain hinit)
      (fun _ hx _ hs ↦ caapCoarsen_eval_eq hconst hinit hx hs)
  · rw [AxisDecisionTree.equivalentOn_iff]; intro s hs
    exact False.elim (hdom ((M.domainRegion.toStateSet_nonempty_iff_isValid M).mp ⟨s, hs⟩))
end ResidualStateAndOuterLoop

/-! ### 4. End-to-End Hybrid Shield Synthesis and CAAP Coarsening Pipeline -/

section EndToEndShieldCoarsening
/-- Shield preservation under domain equivalence: if `σ` is a shield for `(M_emdp, φ)`, `T`
represents `σ` on `M_emdp.states`, and `T'` is equivalent to `T` on `D ⊇ M_emdp.states`, then
`T'.eval` is a shield for `(M_emdp, φ)`. -/
theorem isShield_of_equivalentOn {k : ℕ} {A : Type*} [Fintype A] {M_emdp : EMDP k A}
    {φ : Set (ESpace k)} {σ : ESpace k → Set A} {T T' : AxisDecisionTree k A}
    {D : Set (ESpace k)} (hshield : M_emdp.IsShield φ σ)
    (htree : ∀ s ∈ M_emdp.states, T.eval s = σ s)
    (heq : T'.EquivalentOn T D) (hsub : M_emdp.states ⊆ D) :
    M_emdp.IsShield φ T'.eval :=
  EMDP.IsShield.of_subset (fun s hs ↦ by
    rw [(AxisDecisionTree.equivalentOn_iff.mp heq) s (hsub hs), htree s hs]) hshield
/-- End-to-end soundness of Uppaal Coshy's grid-shield + CAAP compaction pipeline: coarsening a
cell-constant decision tree `T` representing `inducedStrategy γ ω (mostPermissiveShield ...)` via
`caapCompactTree` yields a sound continuous shield for `(M_emdp, φ)`. -/
theorem isShield_caapCompactTree_of_gridShield {k : ℕ} {A : Type*} [Fintype A]
    {M_emdp : EMDP k A} {γ ω : ESpace k} {φ : Set (ESpace k)}
    {M : BoundsTable k} {T : AxisDecisionTree k A} {P_init : Finset (IndexRegion k)}
    (hγ : ∀ i : Fin k, 0 < γ i) (hω : ∀ s ∈ M_emdp.states, ∀ i : Fin k, ω i ≤ s i)
    (hdom : M_emdp.states ⊆ M.domainRegion.toStateSet M)
    (htree : ∀ s ∈ M_emdp.states,
      T.eval s = inducedStrategy γ ω (mostPermissiveShield M_emdp γ ω φ) s)
    (hconst : M.TreeCellConstant T)
    (hinit : IsValidResidualState M (M.treeCellAction T) ∅ P_init) :
    M_emdp.IsShield φ (caapCompactTree M T P_init).eval :=
  isShield_of_equivalentOn
    (isShield_inducedStrategy_mostPermissiveShield M_emdp φ hγ hω)
    htree (caapCompactTree_equivalentOn hconst hinit) hdom
private def box2D (a b : ℝ) : Set (ESpace 2) := {s | ∀ i : Fin 2, a ≤ s i ∧ s i ≤ b}
private lemma isCompact_box2D (a b : ℝ) : IsCompact (box2D a b) := by
  have himg : box2D a b = (WithLp.toLp 2) '' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc a b) := by
    ext s; exact ⟨fun hs ↦ ⟨WithLp.ofLp s, fun i _ ↦ hs i, rfl⟩, fun ⟨_, hx, rfl⟩ i ↦ hx i trivial⟩
  rw [himg]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
private lemma setIntegral_box2D_ite {a b : ℝ} (h0a : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2)
    (c : ℝ) : (∫ s' in box2D 0 2, if ∀ i : Fin 2, a ≤ s' i ∧ s' i ≤ b then c else 0) =
      (b - a) * (b - a) * c := by
  have hfn : (fun s' : ESpace 2 ↦ if ∀ i : Fin 2, a ≤ s' i ∧ s' i ≤ b then c else 0) =
      (box2D a b).indicator (fun _ ↦ c) := by ext s'; simp [Set.indicator, box2D]
  have hsub : box2D a b ⊆ box2D 0 2 := fun _ hs i ↦ ⟨h0a.trans (hs i).1, (hs i).2.trans hb2⟩
  have hmp : MeasureTheory.MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ))
      MeasureTheory.volume MeasureTheory.volume := PiLp.volume_preserving_ofLp (Fin 2)
  have hpre : box2D a b = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.Icc (fun _ ↦ a) (fun _ ↦ b) := by
    ext s; simp [box2D, Set.mem_Icc, Pi.le_def, forall_and]
  have hvol : MeasureTheory.volume.real (box2D a b) = (b - a) * (b - a) := by
    rw [MeasureTheory.Measure.real, hpre,
      hmp.measure_preimage isClosed_Icc.measurableSet.nullMeasurableSet,
      Real.volume_Icc_pi_toReal (fun _ ↦ hab)]
    simp; ring
  rw [hfn, MeasureTheory.setIntegral_indicator (isCompact_box2D a b).isClosed.measurableSet,
    Set.inter_eq_self_of_subset_right hsub, MeasureTheory.setIntegral_const, smul_eq_mul, hvol]
/-- Concrete 2D (`k = 2`), two-action (`A = Bool`) continuous EMDP on `[0, 2]²`: action `true`
transitions uniformly into `[0, 1/2]²`, while `false` transitions uniformly into `[5/4, 7/4]²`. -/
noncomputable def twoDimCaapEMDP : EMDP 2 Bool where
  states := box2D 0 2
  isClosed_states := (isCompact_box2D 0 2).isClosed
  isBounded_states := (isCompact_box2D 0 2).isBounded
  transitionDensity _ a s' :=
    if a then (if ∀ i : Fin 2, 0 ≤ s' i ∧ s' i ≤ 1 / 2 then 4 else 0)
    else (if ∀ i : Fin 2, 5 / 4 ≤ s' i ∧ s' i ≤ 7 / 4 then 4 else 0)
  transitionDensity_nonneg := by intro _ _ a _ _; cases a <;> · dsimp only; split_ifs <;> norm_num
  integral_transitionDensity_eq_one := by
    intro _ _ a; cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [setIntegral_box2D_ite (by norm_num) (by norm_num) (by norm_num)] <;> norm_num
@[simp, grind =] theorem mem_twoDimCaapEMDP_states_iff {s : ESpace 2} :
    s ∈ twoDimCaapEMDP.states ↔ ∀ i : Fin 2, 0 ≤ s i ∧ s i ≤ 2 := by rfl
private lemma row013_strictMono : StrictMono (![(0 : ℝ), 1, 3] : Fin 3 → ℝ) := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
/-- 2D bounds table over `[0, 3)²` with thresholds `(0, 1, 3)` covering `[0, 2]²`. -/
def twoDimShieldBounds : BoundsTable 2 :=
  BoundsTable.ofFinBounds (fun _ ↦ 2) (fun _ ↦ ![(0 : ℝ), 1, 3]) (fun _ ↦ row013_strictMono)
/-- Uncompressed 4-leaf grid decision tree for `twoDimCaapEMDP` under `φ = [0, 1]²`. -/
def twoDimGridShieldTree : AxisDecisionTree 2 Bool :=
  .node 0 1 (.node 1 1 (.leaf {true}) (.leaf ∅)) (.node 1 1 (.leaf ∅) (.leaf ∅))
private def twoDimShieldActFinset (p : Fin 2 → ℤ) : Finset Bool :=
  if p 0 < 1 ∧ p 1 < 1 then {true} else ∅
private lemma twoDimShieldBounds_bound (i : Fin 2) (m : Fin 3) :
    twoDimShieldBounds.bound i (m : ℤ) = ![(0 : ℝ), 1, 3] m :=
  BoundsTable.ofFinBounds_bound_coe (fun _ ↦ 2) (fun _ ↦ ![(0 : ℝ), 1, 3]) _ i m
private lemma eval_twoDimGridShieldTree (s : ESpace 2) :
    twoDimGridShieldTree.eval s = if s 0 < 1 ∧ s 1 < 1 then {true} else ∅ := by
  unfold twoDimGridShieldTree
  by_cases h0 : s 0 < 1 <;> by_cases h1 : s 1 < 1
  · rw [AxisDecisionTree.eval_node_of_lt _ _ _ _ h0,
      AxisDecisionTree.eval_node_of_lt _ _ _ _ h1, AxisDecisionTree.eval_leaf]; simp [h0, h1]
  · rw [AxisDecisionTree.eval_node_of_lt _ _ _ _ h0,
      AxisDecisionTree.eval_node_of_le _ _ _ _ (not_lt.mp h1)]; simp [h0, h1]
  · rw [AxisDecisionTree.eval_node_of_le _ _ _ _ (not_lt.mp h0),
      AxisDecisionTree.eval_node_of_lt _ _ _ _ h1, AxisDecisionTree.eval_leaf]; simp [h0]
  · rw [AxisDecisionTree.eval_node_of_le _ _ _ _ (not_lt.mp h0),
      AxisDecisionTree.eval_node_of_le _ _ _ _ (not_lt.mp h1)]; simp [h0]
private lemma treeCellAction_twoDimGridShieldTree (p : Fin 2 → ℤ) :
    twoDimShieldBounds.treeCellAction twoDimGridShieldTree p =
      (twoDimShieldActFinset p : Set Bool) := by
  have hlt : ∀ i : Fin 2, (twoDimShieldBounds.stateAt p) i < 1 ↔ p i < 1 := fun i ↦ by
    rw [BoundsTable.stateAt_apply, ← show twoDimShieldBounds.bound i (1 : Fin 3) = 1 from
      twoDimShieldBounds_bound i 1]
    exact (twoDimShieldBounds.strictMono_bound i).lt_iff_lt
  rw [BoundsTable.treeCellAction_apply, eval_twoDimGridShieldTree]
  unfold twoDimShieldActFinset; simp only [hlt 0, hlt 1]; split_ifs <;> simp
/-- End-to-end 2D continuous EMDP strict-reduction witness: on `twoDimCaapEMDP` over `[0, 2]²`
with safety specification `φ = [0, 1]²` and the 4-cell partition `twoDimUnitCells`, `caapCoarsen`
merges adjacent cells into strictly fewer regions (`length < 4`), and `caapCompactTree` is a
verified `EMDP.IsShield` admitting a safe infinite trajectory! -/
theorem twoDimShieldExample_caap_strict_reduction :
    let φ : Set (ESpace 2) := {s | ∀ i : Fin 2, 0 ≤ s i ∧ s i ≤ 1}
    let T_compact := caapCompactTree twoDimShieldBounds twoDimGridShieldTree twoDimUnitCells
    twoDimUnitCells.card = 4 ∧
      (caapCoarsen twoDimShieldBounds
        (twoDimShieldBounds.treeCellAction twoDimGridShieldTree) twoDimUnitCells).length <
        twoDimUnitCells.card ∧
      twoDimCaapEMDP.IsShield φ T_compact.eval ∧
      ∃ π : Trajectory (ESpace 2) Bool,
        π.state 0 ∈ φ ∩ twoDimCaapEMDP.states ∧
        twoDimCaapEMDP.IsOutcome T_compact.eval π ∧ π.IsSafe φ := by
  intro φ T_compact
  let γ : ESpace 2 := WithLp.toLp 2 (fun _ ↦ 1)
  let ω : ESpace 2 := 0
  let actF : (Fin 2 → ℤ) → Set Bool := fun p ↦ (twoDimShieldActFinset p : Set Bool)
  have hact_eq : twoDimShieldBounds.treeCellAction twoDimGridShieldTree = actF :=
    funext treeCellAction_twoDimGridShieldTree
  have hγ : ∀ i : Fin 2, 0 < γ i := fun _ ↦ by norm_num [γ]
  have hω : ∀ s ∈ twoDimCaapEMDP.states, ∀ i : Fin 2, ω i ≤ s i :=
    fun s hs i ↦ by simpa [ω] using (mem_twoDimCaapEMDP_states_iff.mp hs i).1
  have hdom : twoDimCaapEMDP.states ⊆
      twoDimShieldBounds.domainRegion.toStateSet twoDimShieldBounds := by
    intro s hs; rw [IndexRegion.mem_toStateSet_iff]; intro i
    have hsi := mem_twoDimCaapEMDP_states_iff.mp hs i
    have hsz : (twoDimShieldBounds.size i : ℤ) = 2 := rfl
    rw [BoundsTable.domainRegion_pMin, BoundsTable.domainRegion_pMax, Pi.zero_apply, hsz,
      show (0 : ℤ) = ((0 : Fin 3) : ℤ) from rfl, twoDimShieldBounds_bound i 0,
      show (2 : ℤ) = ((2 : Fin 3) : ℤ) from rfl, twoDimShieldBounds_bound i 2]
    exact ⟨by norm_num; linarith [hsi.1], by norm_num; linarith [hsi.2]⟩
  have hconst : twoDimShieldBounds.TreeCellConstant twoDimGridShieldTree := by
    rw [BoundsTable.treeCellConstant_iff]; intro p _ s hs
    rw [← BoundsTable.treeCellAction_apply, treeCellAction_twoDimGridShieldTree,
      eval_twoDimGridShieldTree]
    have hs_mem := IndexRegion.mem_toStateSet_iff.mp hs
    have hpmin : (IndexRegion.unitCell p).pMin = p :=
      IndexRegion.mem_unitCell_cells_iff.mp
        ((IndexRegion.unitCell p).pMin_mem_cells (IndexRegion.unitCell_isValid p))
    have hpmax : ∀ i : Fin 2, (IndexRegion.unitCell p).pMax i = p i + 1 := fun i ↦ by
      have hgt := IndexRegion.unitCell_isValid p i; rw [hpmin] at hgt; by_contra hne
      let q : Fin 2 → ℤ := Function.update p i ((IndexRegion.unitCell p).pMax i - 1)
      have hq : q ∈ (IndexRegion.unitCell p).cells := IndexRegion.mem_cells_iff.mpr fun j ↦ by
        rcases eq_or_ne j i with rfl | hj
        · simp [q, hpmin]; omega
        · have hjv := IndexRegion.unitCell_isValid p j; rw [hpmin] at hjv
          exact ⟨by simp [q, hj, hpmin], by simpa [q, hj] using hjv⟩
      have heq := congr_fun (IndexRegion.mem_unitCell_cells_iff.mp hq) i
      simp [q] at heq; omega
    have hiff : ∀ i : Fin 2, s i < 1 ↔ p i < 1 := fun i ↦ by
      have hlo : twoDimShieldBounds.bound i (p i) ≤ s i := by simpa [hpmin] using (hs_mem i).1
      have hhi : s i < twoDimShieldBounds.bound i (p i + 1) := by simpa [hpmax i] using (hs_mem i).2
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
      · by_contra hge
        have hb : 1 ≤ twoDimShieldBounds.bound i (p i) := by
          rw [← show twoDimShieldBounds.bound i (1 : Fin 3) = 1 from twoDimShieldBounds_bound i 1]
          exact (twoDimShieldBounds.strictMono_bound i).monotone (by omega)
        linarith
      · have hb : twoDimShieldBounds.bound i (p i + 1) ≤ 1 := by
          rw [← show twoDimShieldBounds.bound i (1 : Fin 3) = 1 from twoDimShieldBounds_bound i 1]
          exact (twoDimShieldBounds.strictMono_bound i).monotone (by omega)
        linarith
    unfold twoDimShieldActFinset; simp only [hiff 0, hiff 1]; split_ifs <;> simp
  let C₀₀ : Set (ESpace 2) := gridCell γ ω 0
  let s₀ : ESpace 2 := WithLp.toLp 2 ![(1 / 4 : ℝ), 1 / 4]
  have hs₀_C₀₀ : s₀ ∈ C₀₀ := mem_gridCell_iff.mpr fun i ↦ by fin_cases i <;> norm_num [s₀, ω, γ]
  have hs₀_M : s₀ ∈ twoDimCaapEMDP.states := fun i ↦ by fin_cases i <;> norm_num [s₀, box2D]
  have hC₀₀_grid : C₀₀ ∈ gridCells twoDimCaapEMDP.states γ ω :=
    mem_gridCells_iff.mpr ⟨⟨0, rfl⟩, ⟨s₀, hs₀_C₀₀, hs₀_M⟩⟩
  have hC₀₀_init : C₀₀ ∈ initSafeCells twoDimCaapEMDP.states γ ω φ :=
    mem_initSafeCells_iff.mpr ⟨hC₀₀_grid, fun s hs i ↦ by
      have hi := (mem_gridCell_iff.mp hs) i; norm_num [ω, γ] at hi; exact ⟨hi.1, hi.2.le⟩⟩
  have htrue_reach : ∀ C', cellReachable twoDimCaapEMDP γ ω C₀₀ true C' → C' = C₀₀ := by
    intro C' hr; rcases (cellReachable_iff.mp hr).2.2 with ⟨_, _, s', ⟨hs'C', _⟩, hpos⟩
    have hs'box : ∀ i : Fin 2, 0 ≤ s' i ∧ s' i ≤ 1 / 2 := by
      simp only [twoDimCaapEMDP, ↓reduceIte] at hpos
      split_ifs at hpos with hb <;> [exact hb; linarith]
    have hs'C₀₀ : s' ∈ C₀₀ := mem_gridCell_iff.mpr fun i ↦ by
      have hi := hs'box i; norm_num [ω, γ]; exact ⟨hi.1, by linarith [hi.2]⟩
    exact (eq_stateCell_of_mem_gridCells (cellReachable_iff.mp hr).2.1 hs'C').trans
      (eq_stateCell_of_mem_gridCell hs'C₀₀)
  have hC₀₀_safe : C₀₀ ∈ safeCells twoDimCaapEMDP γ ω φ := by
    refine subset_safeCells_of_postFixed twoDimCaapEMDP γ ω φ (fun C hC ↦ ?_)
      (Set.mem_singleton C₀₀)
    rw [Set.mem_singleton_iff] at hC; subst hC; rw [mem_safeStepOrderHom_iff]
    exact ⟨hC₀₀_init, hC₀₀_grid, true, fun C' _ hr ↦ Set.mem_singleton_iff.mpr (htrue_reach C' hr)⟩
  have hfalse_not : false ∉ mostPermissiveShield twoDimCaapEMDP γ ω φ C₀₀ := by
    intro hfalse
    let s₁ : ESpace 2 := WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]
    let C₁₁ : Set (ESpace 2) := gridCell γ ω ![1, 1]
    have hs₁_C₁₁ : s₁ ∈ C₁₁ := mem_gridCell_iff.mpr fun i ↦ by fin_cases i <;> norm_num [s₁, ω, γ]
    have hs₁_M : s₁ ∈ twoDimCaapEMDP.states := fun i ↦ by fin_cases i <;> norm_num [s₁, box2D]
    have hC₁₁_grid : C₁₁ ∈ gridCells twoDimCaapEMDP.states γ ω :=
      mem_gridCells_iff.mpr ⟨⟨![1, 1], rfl⟩, ⟨s₁, hs₁_C₁₁, hs₁_M⟩⟩
    have hreach11 : cellReachable twoDimCaapEMDP γ ω C₀₀ false C₁₁ := cellReachable_iff.mpr
      ⟨hC₀₀_grid, hC₁₁_grid, s₀, ⟨hs₀_C₀₀, hs₀_M⟩, s₁, ⟨hs₁_C₁₁, hs₁_M⟩, by
        simp only [twoDimCaapEMDP, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn fun i ↦ by fin_cases i <;> norm_num [s₁]))]
        norm_num⟩
    have hs₁_φ := (mem_initSafeCells_iff.mp (safeCells_subset_initSafeCells twoDimCaapEMDP γ ω φ
      ((mem_mostPermissiveShield_iff.mp hfalse).2 C₁₁ hC₁₁_grid hreach11))).2 hs₁_C₁₁ 0
    norm_num [s₁] at hs₁_φ
  have hC₀₀_mps : mostPermissiveShield twoDimCaapEMDP γ ω φ C₀₀ = {true} := by
    ext a; cases a <;> [simp [hfalse_not]; exact ⟨fun _ ↦ rfl, fun _ ↦
      mem_mostPermissiveShield_iff.mpr ⟨hC₀₀_safe, fun C' _ hr ↦ (htrue_reach C' hr) ▸ hC₀₀_safe⟩⟩]
  have hempty_of_ge1 : ∀ {s : ESpace 2} (i : Fin 2), 1 ≤ s i →
      mostPermissiveShield twoDimCaapEMDP γ ω φ (stateCell γ ω s) = ∅ := by
    intro s i h1; apply mostPermissiveShield_eq_empty_of_notMem
    apply notMem_safeCells_of_not_subset; intro hsub
    set p := cellIndex γ ω s with hp_def
    have hpi : 1 ≤ p i := by
      rw [hp_def, cellIndex_apply]; exact Nat.le_floor (by norm_num [γ, ω]; linarith)
    let q : ESpace 2 := WithLp.toLp 2 fun j ↦ (p j : ℝ) + 1 / 2
    have hq_mem : q ∈ stateCell γ ω s := by
      rw [stateCell_def, ← hp_def, mem_gridCell_iff]; intro j; norm_num [q, γ, ω]
    have hq_phi := (hsub hq_mem i).2
    have hpir : (1 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hpi
    have hqi : q i = (p i : ℝ) + 1 / 2 := rfl; linarith
  have htree : ∀ s ∈ twoDimCaapEMDP.states, twoDimGridShieldTree.eval s =
      inducedStrategy γ ω (mostPermissiveShield twoDimCaapEMDP γ ω φ) s := by
    intro s hs; rw [eval_twoDimGridShieldTree, inducedStrategy_apply]
    split_ifs with h01
    · have hsC : s ∈ C₀₀ := mem_gridCell_iff.mpr fun i ↦ by
        have hsi := mem_twoDimCaapEMDP_states_iff.mp hs i
        fin_cases i <;> norm_num [ω, γ] <;> [exact ⟨hsi.1, h01.1⟩; exact ⟨hsi.1, h01.2⟩]
      rw [eq_stateCell_of_mem_gridCell hsC, hC₀₀_mps]
    · symm
      by_cases h0 : s 0 < 1
      · exact hempty_of_ge1 1 (not_lt.mp fun h1 ↦ h01 ⟨h0, h1⟩)
      · exact hempty_of_ge1 0 (not_lt.mp h0)
  have hdec_r1 : ∀ R ∈ twoDimUnitCells, SatisfiesRule1 twoDimShieldBounds actF R :=
    @of_decide_eq_true _ (@Finset.decidableDforallFinset _ twoDimUnitCells _
      fun R _ ↦ decideSatisfiesRule1Finset twoDimShieldBounds twoDimShieldActFinset R) (by decide)
  have hinit : IsValidResidualState twoDimShieldBounds
      (twoDimShieldBounds.treeCellAction twoDimGridShieldTree) ∅ twoDimUnitCells := by
    rw [hact_eq]
    refine ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h), hdec_r1, by simp, ?_,
      fun _ h _ _ ↦ False.elim (Finset.notMem_empty _ h), ?_⟩
    · have hdec : ∀ A₁ ∈ twoDimUnitCells, ∀ A₂ ∈ twoDimUnitCells,
          A₁ ≠ A₂ → ¬ (A₁.inter A₂).IsValid := by decide
      exact fun R₁ h₁ R₂ h₂ hne ↦
        (R₁.disjoint_cells_iff_not_inter_isValid R₂).mpr (hdec R₁ h₁ R₂ h₂ hne)
    · ext p
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.empty_union,
        Set.mem_iUnion]
      constructor
      · rintro ⟨R, hR, hp⟩; rw [IndexRegion.mem_cells_iff] at hp ⊢; intro i
        have hin := IndexRegion.inGrid_iff.mp (satisfiesRule1_iff.mp (hdec_r1 R hR)).2.1 i
        rw [BoundsTable.domainRegion_pMin, BoundsTable.domainRegion_pMax, Pi.zero_apply]
        exact ⟨le_trans hin.1 (hp i).1, lt_of_lt_of_le (hp i).2 hin.2⟩
      · intro hp; rw [IndexRegion.mem_cells_iff] at hp
        have hp0 : p 0 = 0 ∨ p 0 = 1 := by have h := hp 0; simp [twoDimShieldBounds] at h; omega
        have hp1 : p 1 = 0 ∨ p 1 = 1 := by have h := hp 1; simp [twoDimShieldBounds] at h; omega
        have mk (a b : ℤ) (ha : p 0 = a) (hb : p 1 = b) : p ∈ (⟨![a, b], ![a + 1, b + 1]⟩ :
            IndexRegion 2).cells := IndexRegion.mem_cells_iff.mpr fun i ↦ by
          fin_cases i <;> simp [ha, hb]
        rcases hp0 with h0 | h0 <;> rcases hp1 with h1 | h1
        · exact ⟨⟨![0, 0], ![1, 1]⟩, by decide, mk 0 0 h0 h1⟩
        · exact ⟨⟨![0, 1], ![1, 2]⟩, by decide, mk 0 1 h0 h1⟩
        · exact ⟨⟨![1, 0], ![2, 1]⟩, by decide, mk 1 0 h0 h1⟩
        · exact ⟨⟨![1, 1], ![2, 2]⟩, by decide, mk 1 1 h0 h1⟩
  have hshield : twoDimCaapEMDP.IsShield φ T_compact.eval :=
    isShield_caapCompactTree_of_gridShield hγ hω hdom htree hconst hinit
  have hcard : twoDimUnitCells.card = 4 := by decide
  have hlt_len : (caapCoarsen twoDimShieldBounds
      (twoDimShieldBounds.treeCellAction twoDimGridShieldTree) twoDimUnitCells).length <
      twoDimUnitCells.card := by
    rw [hact_eq, hcard, caapCoarsen_def, caapCoarsenLoop]
    have hne0 : twoDimUnitCells.Nonempty := by decide
    simp only [hne0, ↓reduceDIte, List.length_cons]
    have hlow0 : chooseLowestRegion twoDimUnitCells hne0 = ⟨![0, 0], ![1, 1]⟩ := by
      apply chooseLowestRegion_unique hne0 (by decide)
      intro R hR; unfold twoDimUnitCells at hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp hR with rfl | hR
        · exact Or.inr (Or.inl ⟨0, fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj), by decide⟩)
        · rcases Finset.mem_insert.mp hR with rfl | hR
          · exact Or.inr (Or.inl ⟨1, fun j hj ↦ by fin_cases j <;> simp at hj ⊢, by decide⟩)
          · rw [Finset.mem_singleton.mp hR]
            exact Or.inr (Or.inl ⟨0, fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj), by decide⟩)
    have hsub0 : ((![1, 1] : Fin 2 → ℤ) - ![0, 0]) = ![1, 1] := by ext i; fin_cases i <;> rfl
    rw [hlow0]; dsimp only; rw [hsub0]
    have hleg0 : IsLegalExpansion twoDimShieldBounds actF twoDimUnitCells ∅
        ⟨![0, 0], ![0, 0] + ![1, 1]⟩ :=
      @of_decide_eq_true _ (decideIsLegalExpansionFinset twoDimShieldBounds
        twoDimShieldActFinset twoDimUnitCells ∅ ⟨![0, 0], ![0, 0] + ![1, 1]⟩) (by decide)
    have hΔ0 : caapExpandRegion twoDimShieldBounds actF twoDimUnitCells ∅ ![0, 0] ![1, 1] =
        ![1, 1] := by
      obtain ⟨hge, hmax⟩ := caapExpandRegion_isMaximalExpansionVec hleg0
      set Δ := caapExpandRegion twoDimShieldBounds actF twoDimUnitCells ∅ ![0, 0] ![1, 1]
      have hgrid := (satisfiesRule1_iff.mp (isLegalExpansion_iff.mp hmax.1).1).2.1
      have h0 : Δ 0 = 1 ∨ Δ 0 = 2 := by
        have hlo := hge 0; have hhi := (hgrid 0).2; simp [twoDimShieldBounds] at hlo hhi; omega
      have h1 : Δ 1 = 1 ∨ Δ 1 = 2 := by
        have hlo := hge 1; have hhi := (hgrid 1).2; simp [twoDimShieldBounds] at hlo hhi; omega
      have hbad (v : Fin 2 → ℤ) (hv : ¬ IsLegalExpansion twoDimShieldBounds actF twoDimUnitCells ∅
          ⟨![0, 0], ![0, 0] + v⟩) (heq : Δ = v) : Δ = ![1, 1] := False.elim (hv (heq ▸ hmax.1))
      rcases h0 with hd0 | hd0 <;> rcases h1 with hd1 | hd1
      · ext i; fin_cases i <;> simp [hd0, hd1]
      · exact hbad ![1, 2] (@of_decide_eq_false _ (decideIsLegalExpansionFinset twoDimShieldBounds
          twoDimShieldActFinset twoDimUnitCells ∅ ⟨![0, 0], ![0, 0] + ![1, 2]⟩) (by decide))
          (by ext i; fin_cases i <;> simp [hd0, hd1])
      · exact hbad ![2, 1] (@of_decide_eq_false _ (decideIsLegalExpansionFinset twoDimShieldBounds
          twoDimShieldActFinset twoDimUnitCells ∅ ⟨![0, 0], ![0, 0] + ![2, 1]⟩) (by decide))
          (by ext i; fin_cases i <;> simp [hd0, hd1])
      · exact hbad ![2, 2] (@of_decide_eq_false _ (decideIsLegalExpansionFinset twoDimShieldBounds
          twoDimShieldActFinset twoDimUnitCells ∅ ⟨![0, 0], ![0, 0] + ![2, 2]⟩) (by decide))
          (by ext i; fin_cases i <;> simp [hd0, hd1])
    rw [hΔ0]
    have hr0 : (⟨![0, 0], ![0, 0] + ![1, 1]⟩ : IndexRegion 2) = ⟨![0, 0], ![1, 1]⟩ := by decide
    have hins : ({⟨![0, 0], ![1, 1]⟩} : Finset (IndexRegion 2)) = insert ⟨![0, 0], ![1, 1]⟩ ∅ := rfl
    let P₁ : Finset (IndexRegion 2) := {⟨![0, 1], ![1, 2]⟩, ⟨![1, 0], ![2, 1]⟩, ⟨![1, 1], ![2, 2]⟩}
    have hres1 : residualStep twoDimUnitCells ⟨![0, 0], ![1, 1]⟩ = P₁ := by decide
    rw [hr0, ← hins, hres1, caapCoarsenLoop]
    have hne1 : P₁.Nonempty := by decide
    simp only [hne1, ↓reduceDIte, List.length_cons]
    have hlow1 : chooseLowestRegion P₁ hne1 = ⟨![0, 1], ![1, 2]⟩ := by
      apply chooseLowestRegion_unique hne1 (by decide)
      intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp hR with rfl | hR <;> [skip; rw [Finset.mem_singleton.mp hR]] <;>
          exact Or.inr (Or.inl ⟨0, fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj), by decide⟩)
    have hsub1 : ((![1, 2] : Fin 2 → ℤ) - ![0, 1]) = ![1, 1] := by ext i; fin_cases i <;> rfl
    rw [hlow1]; dsimp only; rw [hsub1]
    have hinit_leg1 : IsLegalExpansion twoDimShieldBounds actF P₁ {⟨![0, 0], ![1, 1]⟩}
        ⟨![0, 1], ![0, 1] + ![1, 1]⟩ :=
      @of_decide_eq_true _ (decideIsLegalExpansionFinset twoDimShieldBounds
        twoDimShieldActFinset P₁ {⟨![0, 0], ![1, 1]⟩} ⟨![0, 1], ![0, 1] + ![1, 1]⟩) (by decide)
    obtain ⟨hge1, hmax1⟩ := caapExpandRegion_isMaximalExpansionVec hinit_leg1
    set Δ₁ := caapExpandRegion twoDimShieldBounds actF P₁ {⟨![0, 0], ![1, 1]⟩} ![0, 1] ![1, 1]
    have hΔ₁_eq : Δ₁ = ![2, 1] := by
      have hgrid1 := (satisfiesRule1_iff.mp (isLegalExpansion_iff.mp hmax1.1).1).2.1
      have hhi0 : Δ₁ 0 ≤ 2 := by have := (hgrid1 0).2; simp [twoDimShieldBounds] at this; omega
      have hhi1 : Δ₁ 1 ≤ 1 := by have := (hgrid1 1).2; simp [twoDimShieldBounds] at this; omega
      have hd1_1 : Δ₁ 1 = 1 := by have := hge1 1; simp at this; omega
      have hd1_0 : Δ₁ 0 = 2 := by
        by_contra hne2
        have hd1_0_eq1 : Δ₁ 0 = 1 := by have := hge1 0; simp at this; omega
        have hΔ1_11 : Δ₁ = ![1, 1] := by ext i; fin_cases i <;> simp [hd1_0_eq1, hd1_1]
        have hnot11 : ¬ IsMaximalExpansionVec twoDimShieldBounds actF P₁ {⟨![0, 0], ![1, 1]⟩}
            ![0, 1] ![1, 1] :=
          @of_decide_eq_false _ (decideIsMaximalExpansionVecFinset twoDimShieldBounds
            twoDimShieldActFinset P₁ {⟨![0, 0], ![1, 1]⟩} ![0, 1] ![1, 1]) (by decide)
        exact hnot11 (hΔ1_11 ▸ hmax1)
      ext i; fin_cases i <;> simp [hd1_0, hd1_1]
    have hr1 : (⟨![0, 1], ![0, 1] + ![2, 1]⟩ : IndexRegion 2) = ⟨![0, 1], ![2, 2]⟩ := by decide
    rw [hΔ₁_eq, hr1]
    have hres2 : (residualStep P₁ ⟨![0, 1], ![2, 2]⟩).card = 1 := by decide
    have hlen_tail := caapCoarsenLoop_length_le twoDimShieldBounds actF
      (insert ⟨![0, 1], ![2, 2]⟩ {⟨![0, 0], ![1, 1]⟩}) (residualStep P₁ ⟨![0, 1], ![2, 2]⟩)
    omega
  have hs₀_phi : s₀ ∈ φ := fun i ↦ by fin_cases i <;> simp [s₀] <;> norm_num
  have hs₀_eval : T_compact.eval s₀ = {true} := by
    rw [(AxisDecisionTree.equivalentOn_iff.mp (caapCompactTree_equivalentOn hconst hinit))
      s₀ (hdom hs₀_M), eval_twoDimGridShieldTree,
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨by simp [s₀]; norm_num, by simp [s₀]; norm_num⟩)]
  let π : Trajectory (ESpace 2) Bool := ⟨fun _ ↦ s₀, fun _ ↦ true⟩
  have hπ_out : twoDimCaapEMDP.IsOutcome T_compact.eval π := by
    rw [EMDP.isOutcome_iff, EMDP.isRun_iff]
    refine ⟨fun _ ↦ ⟨hs₀_M, ?_⟩, fun _ ↦ by simp [π, hs₀_eval]⟩
    simp only [π, twoDimCaapEMDP, ↓reduceIte]
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn fun i ↦ by fin_cases i <;> norm_num [s₀]))]
    norm_num
  exact ⟨hcard, hlt_len, hshield,
    ⟨π, ⟨hs₀_phi, hs₀_M⟩, hπ_out, (EMDP.isShield_iff.mp hshield) π hπ_out⟩⟩
end EndToEndShieldCoarsening

attribute [nolint defsWithUnderscore]
  IsMaximalExpansionVec instDecidableIsMaximalExpansionVec decideIsLegalExpansionFinset
  decideIsMaximalExpansionVecFinset unitBounds2D twoDimUnitCells instDecidableRegionRule3
  brokenRegions advanceRepairBound repairAlongDim repairAlongDimFinset caapInnerNoReset
  noResetCounterexampleTree caapExpandRegionLoop caapExpandRegion residualStep LexLtCorner
  chooseLowestRegion caapCoarsenLoop caapCoarsen caapCompactTree twoDimCaapEMDP
  twoDimShieldBounds twoDimGridShieldTree

end Papers.arxiv_2508_16345
