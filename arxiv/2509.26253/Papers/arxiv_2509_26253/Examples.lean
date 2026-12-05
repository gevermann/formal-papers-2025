module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Floris-Jan Willemsen, Rob V. van
   Nieuwpoort, Ben van Werkhoven, "Efficient Construction of Large Search Spaces for
   Auto-Tuning", arXiv:2509.26253, https://arxiv.org/abs/2509.26253, DOI:
   https://doi.org/10.1145/3754598.3754601. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26253.Optimizations
public import Papers.arxiv_2509_26253.EvaluationCost
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Concrete Auto-Tuning Examples and Joint Non-Vacuity Witnesses

This module instantiates the general CSP, Algorithm 1, constraint-decomposition,
specific-constraint pruning, domain-preprocessing, and search-space representation theorems
on concrete non-degenerate auto-tuning instances from Willemsen, van Nieuwpoort, and
van Werkhoven (`arXiv:2509.26253`):

- **Hotspot thread-block example** (`main.tex` §2 lines 387, 411–414; Listing 3 lines 498–503):
  `32 ≤ block_size_x * block_size_y ≤ 1024`, verifying exact Algorithm 1 enumeration,
  forward-pruning speedup of `MinProd`/`MaxProd`, true parameter bounds, valid Hamming
  neighbors, and optimal configuration existence.
- **Parser pipeline decomposition example** (`main.tex` §4.2 line 563):
  `2 ≤ block_size_y ≤ 32 ≤ block_size_x * block_size_y ≤ 1024`, verifying
  `IsConstraintDecomposition`, identical `validSpace`, and strict `backtrackSteps` reduction.
- **Constraint-degree variable sorting witness** (`main.tex` §4.3.1 line 584, Algorithm 1
  line 594): `sortVariables` places more-constrained parameters first and strictly reduces
  `backtrackSteps` relative to the unsorted order.
- **`MinSum` / `MaxSum` domain preprocessing witness** (`main.tex` §4.3.2 line 630):
  preprocessing strictly shrinks `cartesianSpace` while preserving `validSpace`.
-/

public section

namespace Papers.arxiv_2509_26253

open Cslib.Logic.PL

/-! ### Hotspot Thread-Block Example (§2, Listing 2 & Listing 3) -/

/-- Tunable parameters for the 2D thread-block examples (`main.tex` §2 line 387, Listing 3
lines 498–503, and §4.2 line 563). -/
inductive BlockParam where
  /-- Thread block size along the x-axis (`block_size_x`). -/
  | blockSizeX
  /-- Thread block size along the y-axis (`block_size_y`). -/
  | blockSizeY
  deriving DecidableEq, Repr

/-- `Fintype` instance for `BlockParam`. -/
instance instFintypeBlockParam : Fintype BlockParam where
  elems := {.blockSizeX, .blockSizeY}
  complete := fun x ↦ by cases x <;> simp

/-- `Nonempty` instance for `BlockParam`. -/
instance instNonemptyBlockParam : Nonempty BlockParam := ⟨.blockSizeX⟩

/-- Relation symbols for the Hotspot and Parser-Pipeline examples. -/
inductive BlockRel where
  /-- Compound chained constraint `2 ≤ y ≤ 32 ∧ 32 ≤ x * y ≤ 1024` (`main.tex` line 563). -/
  | chainedParser
  /-- Unary lower bound `2 ≤ y`. -/
  | geTwo
  /-- Unary upper bound `y ≤ 32`. -/
  | le32
  /-- Binary minimum-product constraint `32 ≤ x * y` (`MinProd(32)`). -/
  | minProd32
  /-- Binary maximum-product constraint `x * y ≤ 1024` (`MaxProd(1024)`). -/
  | maxProd1024
  deriving DecidableEq, Repr

/-- Semantics for `BlockRel`. -/
@[expose]
def blockRelSem : BlockRel → List ℕ → Bool
  | .chainedParser, [y, x] =>
      decide (2 ≤ y ∧ y ≤ 32 ∧ 32 ≤ x * y ∧ x * y ≤ 1024)
  | .geTwo, [y] => decide (2 ≤ y)
  | .le32, [y] => decide (y ≤ 32)
  | .minProd32, [x, y] => decide (32 ≤ x * y)
  | .maxProd1024, [x, y] => decide (x * y ≤ 1024)
  | _, _ => false

/-- Concrete domain lists for the Hotspot thread-block example (`main.tex` Listing 3,
lines 499–500, powers of `2` with an out-of-range large value `2048` on `blockSizeX` and
small values down to `1` on `blockSizeY`). -/
@[expose]
def hotspotDomList : BlockParam → List ℕ
  | .blockSizeX => [1, 4, 16, 64, 2048]
  | .blockSizeY => [1, 4, 16, 32]

/-- Hotspot thread-block auto-tuning CSP (`main.tex` §2 line 387, Listing 3 lines 498–503):
`32 ≤ block_size_x * block_size_y ≤ 1024`. -/
def hotspotCSP : AutoTuningCSP BlockRel BlockParam ℕ where
  dom x := (hotspotDomList x).toFinset
  constraints :=
    [ ⟨.minProd32, [.blockSizeX, .blockSizeY]⟩,
      ⟨.maxProd1024, [.blockSizeX, .blockSizeY]⟩ ]
  sem := blockRelSem

/-- Joint non-vacuity and Algorithm 1 + `MinProd`/`MaxProd` forward-pruning speedup theorem on
the concrete Hotspot thread-block CSP (`main.tex` §2, §4.3.1, §4.3.2, §4.4):
1. Both `checkCompleteScopes` and the `MinProd`/`MaxProd`-augmented checker are sound partial
   checkers for `hotspotCSP`.
2. `backtrackSolveSorted` returns the exact `validSpace` with zero duplicates, strictly
   nonempty and strictly smaller than `cartesianSpace` (non-degenerate).
3. Forward pruning via `checkMinProd` and `checkMaxProd` strictly reduces `backtrackSteps`
   relative to generic complete-scope checking (pruning `blockSizeX = 2048` immediately).
4. `hotspotCSP` admits an optimal configuration maximizing `block_size_x * block_size_y`,
   strictly tightened `trueDomain`, and nontrivial valid Hamming-distance-`1` neighbors. -/
theorem hotspot_joint_nonvacuity_and_pruning_speedup :
    let π : List BlockParam := [.blockSizeX, .blockSizeY]
    let baseCheck := checkCompleteScopes hotspotCSP.sem hotspotCSP.constraints
    let domMin : BlockParam → ℕ := fun _ ↦ 1
    let domMax : BlockParam → ℕ := fun x ↦ match x with | .blockSizeX => 2048 | .blockSizeY => 32
    let prodCheck : PartialAssign BlockParam ℕ → Bool := fun A ↦
      baseCheck A &&
        checkMinProd domMax 32 [.blockSizeX, .blockSizeY] A &&
        checkMaxProd domMin 1024 [.blockSizeX, .blockSizeY] A
    IsSoundPartialChecker hotspotCSP baseCheck ∧
      IsSoundPartialChecker hotspotCSP prodCheck ∧
      (backtrackSolveSorted hotspotCSP.constraints π (fun x ↦ by cases x <;> simp [π])
          hotspotDomList prodCheck).toFinset = hotspotCSP.validSpace ∧
      (backtrackSolveSorted hotspotCSP.constraints π (fun x ↦ by cases x <;> simp [π])
          hotspotDomList prodCheck).Nodup ∧
      0 < hotspotCSP.validSpace.card ∧
      hotspotCSP.validSpace.card < hotspotCSP.cartesianSpace.card ∧
      backtrackSteps π hotspotDomList prodCheck [emptyAssign] <
        backtrackSteps π hotspotDomList baseCheck [emptyAssign] ∧
      (∃ vStar ∈ hotspotCSP.validSpace,
        ∀ v ∈ hotspotCSP.validSpace,
          v .blockSizeX * v .blockSizeY ≤ vStar .blockSizeX * vStar .blockSizeY) ∧
      trueDomain hotspotCSP .blockSizeX ⊂ hotspotCSP.dom .blockSizeX ∧
      (∃ σ ∈ hotspotCSP.validSpace, 1 < (validNeighbors hotspotCSP σ 1).card) := by
  intro π baseCheck domMin domMax prodCheck
  have hBase : IsSoundPartialChecker hotspotCSP baseCheck :=
    checkCompleteScopes_isSound hotspotCSP
  have hMinDom : ∀ x, ∀ v ∈ hotspotCSP.dom x, domMin x ≤ v := by
    intro x v hv
    cases x <;> simp only [hotspotCSP, hotspotDomList, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false] at hv <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
  have hMaxDom : ∀ x, ∀ v ∈ hotspotCSP.dom x, v ≤ domMax x := by
    intro x v hv
    cases x <;> simp only [hotspotCSP, hotspotDomList, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false] at hv <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
  have hMinEnf : ∀ σ : BlockParam → ℕ, hotspotCSP.IsValid σ →
      32 ≤ ([BlockParam.blockSizeX, BlockParam.blockSizeY].map σ).prod := by
    intro σ hVal
    have hc := hVal.eval_constraint (c := ⟨.minProd32, [.blockSizeX, .blockSizeY]⟩)
      (by simp [hotspotCSP])
    simp only [Constraint.eval, List.map_cons, List.map_nil, hotspotCSP, blockRelSem,
      decide_eq_true_eq] at hc
    simpa [List.prod_cons] using hc
  have hMaxEnf : ∀ σ : BlockParam → ℕ, hotspotCSP.IsValid σ →
      ([BlockParam.blockSizeX, BlockParam.blockSizeY].map σ).prod ≤ 1024 := by
    intro σ hVal
    have hc := hVal.eval_constraint (c := ⟨.maxProd1024, [.blockSizeX, .blockSizeY]⟩)
      (by simp [hotspotCSP])
    simp only [Constraint.eval, List.map_cons, List.map_nil, hotspotCSP, blockRelSem,
      decide_eq_true_eq] at hc
    simpa [List.prod_cons] using hc
  have hProd : IsSoundPartialChecker hotspotCSP prodCheck := by
    have h1 := hBase.strengthen (checkMinProd_sound hotspotCSP hMaxDom hMinEnf)
    exact h1.strengthen (checkMaxProd_sound hotspotCSP hMinDom hMaxEnf)
  have hcov : ∀ x : BlockParam, x ∈ π := fun x ↦ by cases x <;> simp [π]
  have hdom : ∀ x v, v ∈ hotspotDomList x ↔ v ∈ hotspotCSP.dom x := by
    intro x v
    simp [hotspotCSP]
  have hndDom : ∀ x, (hotspotDomList x).Nodup := fun x ↦ by cases x <;> decide
  have hEqValid := backtrackSolveSorted_toFinset_eq_validSpace hotspotCSP π hcov
    hotspotDomList hdom prodCheck hProd (Or.inl inferInstance)
  have hNodup :
      (backtrackSolveSorted hotspotCSP.constraints π hcov hotspotDomList prodCheck).Nodup :=
    backtrackSolveTotal_nodup _ _ hotspotDomList hndDom prodCheck
  let σ₀ : BlockParam → ℕ := fun x ↦ match x with | .blockSizeX => 16 | .blockSizeY => 4
  let σ₁ : BlockParam → ℕ := fun x ↦ match x with | .blockSizeX => 16 | .blockSizeY => 16
  let σBad : BlockParam → ℕ := fun x ↦ match x with | .blockSizeX => 2048 | .blockSizeY => 1
  have hσ₀ : σ₀ ∈ hotspotCSP.validSpace := by
    rw [AutoTuningCSP.mem_validSpace]
    refine ⟨fun x ↦ by cases x <;> decide, by decide⟩
  have hσ₁ : σ₁ ∈ hotspotCSP.validSpace := by
    rw [AutoTuningCSP.mem_validSpace]
    refine ⟨fun x ↦ by cases x <;> decide, by decide⟩
  have hσBadCart : σBad ∈ hotspotCSP.cartesianSpace := by
    rw [AutoTuningCSP.mem_cartesianSpace]
    intro x; cases x <;> decide
  have hσBadNotValid : σBad ∉ hotspotCSP.validSpace := by
    rw [AutoTuningCSP.mem_validSpace]
    rintro ⟨_, hEval⟩
    exact absurd hEval (by decide)
  have hNe : hotspotCSP.validSpace.Nonempty := ⟨σ₀, hσ₀⟩
  have hCardPos : 0 < hotspotCSP.validSpace.card := Finset.card_pos.mpr hNe
  have hCardLt : hotspotCSP.validSpace.card < hotspotCSP.cartesianSpace.card :=
    Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hotspotCSP.validSpace_subset_cartesianSpace,
        fun hEq ↦ hσBadNotValid (hEq ▸ hσBadCart)⟩)
  have hStepsLt :
      backtrackSteps π hotspotDomList prodCheck [emptyAssign] <
        backtrackSteps π hotspotDomList baseCheck [emptyAssign] := by
    refine backtrackSteps_lt_of_pruned π hotspotDomList
      (fun A hA ↦ by
        simp only [prodCheck, Bool.and_eq_true] at hA
        exact hA.1.1)
      Reachable.root
      (x := .blockSizeX)
      (nextUnassigned_cons_of_none (emptyAssign_apply BlockParam.blockSizeX))
      (v := 2048) (by decide)
      (by decide)
      (by decide)
  have hOpt := AutoTuningCSP.exists_optimal_config hotspotCSP
    (fun v ↦ v .blockSizeX * v .blockSizeY) hNe
  have hTrueSSub : trueDomain hotspotCSP .blockSizeX ⊂ hotspotCSP.dom .blockSizeX := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨trueDomain_subset_dom hotspotCSP .blockSizeX, ?_⟩
    intro hEq
    have h2048 : (2048 : ℕ) ∈ trueDomain hotspotCSP .blockSizeX := by
      rw [hEq]; decide
    rcases mem_trueDomain.mp h2048 with ⟨σ, hσ, hσx⟩
    have hVal := AutoTuningCSP.mem_validSpace_iff_isValid.mp hσ
    have hprod := hMaxEnf σ hVal
    have hy : 1 ≤ σ .blockSizeY := hMinDom .blockSizeY (σ .blockSizeY) (hVal.mem_dom .blockSizeY)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hσx] at hprod
    omega
  have hNbr : ∃ σ ∈ hotspotCSP.validSpace, 1 < (validNeighbors hotspotCSP σ 1).card := by
    refine ⟨σ₀, hσ₀, ?_⟩
    have h0mem : σ₀ ∈ validNeighbors hotspotCSP σ₀ 1 := self_mem_validNeighbors hσ₀ 1
    have h1mem : σ₁ ∈ validNeighbors hotspotCSP σ₀ 1 := by
      rw [mem_validNeighbors]
      refine ⟨hσ₁, ?_⟩
      have hhd : hammingDist σ₀ σ₁ = 1 := by
        simp only [hammingDist]
        have hfilt : (Finset.univ.filter fun i : BlockParam ↦ σ₀ i ≠ σ₁ i) = {.blockSizeY} := by
          ext i; cases i <;> decide
        rw [hfilt, Finset.card_singleton]
      omega
    have hne01 : σ₀ ≠ σ₁ := by
      intro hEq
      exact absurd (congrFun hEq .blockSizeY) (by decide)
    have hsub : ({σ₀, σ₁} : Finset (BlockParam → ℕ)) ⊆ validNeighbors hotspotCSP σ₀ 1 := by
      intro τ hτ
      rcases Finset.mem_insert.mp hτ with rfl | hτ
      · exact h0mem
      · exact (Finset.mem_singleton.mp hτ) ▸ h1mem
    have hcard2 : ({σ₀, σ₁} : Finset (BlockParam → ℕ)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne01]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    omega
  exact ⟨hBase, hProd, hEqValid, hNodup, hCardPos, hCardLt, hStepsLt, hOpt, hTrueSSub, hNbr⟩

/-! ### Parser Pipeline Constraint Decomposition Example (§4.2, line 563) -/

/-- Domain lists for the parser-pipeline chained-constraint example (`main.tex` §4.2,
line 563: `2 ≤ block_size_y ≤ 32 ≤ block_size_x * block_size_y ≤ 1024`). -/
@[expose]
def parserDomList : BlockParam → List ℕ
  | .blockSizeX => [1, 4, 16, 64]
  | .blockSizeY => [1, 2, 8, 32, 64]

/-- Compound constraint `2 ≤ y ≤ 32 ≤ x * y ≤ 1024` with scope `[blockSizeY, blockSizeX]`. -/
@[expose]
def parserCompoundConstraint : Constraint BlockRel BlockParam :=
  ⟨.chainedParser, [.blockSizeY, .blockSizeX]⟩

/-- Scope-refining decomposition produced by Step 2 of Figure 1 (`main.tex` §4.2, line 567):
splits the chained comparison into two unary constraints on `blockSizeY` and two binary
constraints on `[blockSizeX, blockSizeY]`. -/
@[expose]
def parserDecomp : Constraint BlockRel BlockParam → CSP BlockRel BlockParam
  | ⟨.chainedParser, [.blockSizeY, .blockSizeX]⟩ =>
      [ ⟨.geTwo, [.blockSizeY]⟩,
        ⟨.le32, [.blockSizeY]⟩,
        ⟨.minProd32, [.blockSizeX, .blockSizeY]⟩,
        ⟨.maxProd1024, [.blockSizeX, .blockSizeY]⟩ ]
  | c => [c]

/-- Compound auto-tuning CSP prior to parser decomposition (`main.tex` §4.2, line 563). -/
def parserCompoundCSP : AutoTuningCSP BlockRel BlockParam ℕ where
  dom x := (parserDomList x).toFinset
  constraints := [parserCompoundConstraint]
  sem := blockRelSem

/-- Parser-pipeline decomposition theorem (`main.tex` §4.2, lines 562–570):
1. `parserDecomp` is a genuine `IsConstraintDecomposition` of `parserCompoundConstraint`.
2. The decomposed CSP has the exact same `validSpace` as `parserCompoundCSP`.
3. Under ordering `[blockSizeY, blockSizeX]`, Algorithm 1 on the decomposed CSP executes
   strictly fewer `backtrackSteps` than on the compound CSP (pruning `blockSizeY = 1` and
   `blockSizeY = 64` immediately before branching on `blockSizeX`). -/
theorem parser_pipeline_decomposition_speedup :
    let π : List BlockParam := [.blockSizeY, .blockSizeX]
    let decompCSP := parserCompoundCSP.withConstraints
      (parserCompoundCSP.constraints.flatMap parserDecomp)
    IsConstraintDecomposition blockRelSem parserCompoundConstraint
        (parserDecomp parserCompoundConstraint) ∧
      decompCSP.validSpace = parserCompoundCSP.validSpace ∧
      backtrackSteps π parserDomList
        (checkCompleteScopes blockRelSem decompCSP.constraints) [emptyAssign] <
      backtrackSteps π parserDomList
        (checkCompleteScopes blockRelSem parserCompoundCSP.constraints) [emptyAssign] := by
  intro π decompCSP
  have hDecomp :
      IsConstraintDecomposition blockRelSem parserCompoundConstraint
        (parserDecomp parserCompoundConstraint) := by
    refine ⟨fun σ ↦ ?_, fun d hd x hx ↦ ?_⟩
    · simp only [parserDecomp, parserCompoundConstraint, CSP.eval, List.all_cons, List.all_nil,
        Bool.and_true, Constraint.eval, List.map_cons, List.map_nil, blockRelSem]
      by_cases h1 : 2 ≤ σ .blockSizeY <;>
        by_cases h2 : σ .blockSizeY ≤ 32 <;>
        by_cases h3 : 32 ≤ σ .blockSizeX * σ .blockSizeY <;>
        by_cases h4 : σ .blockSizeX * σ .blockSizeY ≤ 1024 <;>
        simp [h1, h2, h3, h4]
    · simp only [parserDecomp, parserCompoundConstraint, List.mem_cons, List.not_mem_nil,
        or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> cases x <;> decide
  have hAllDecomp : ∀ c ∈ parserCompoundCSP.constraints,
      IsConstraintDecomposition parserCompoundCSP.sem c (parserDecomp c) := by
    intro c hc
    simp only [parserCompoundCSP, List.mem_singleton] at hc
    subst hc
    exact hDecomp
  have hValidEq : decompCSP.validSpace = parserCompoundCSP.validSpace :=
    validSpace_flatMap_decomposition parserCompoundCSP parserDecomp hAllDecomp
  have hStepsLt :
      backtrackSteps π parserDomList
        (checkCompleteScopes blockRelSem decompCSP.constraints) [emptyAssign] <
      backtrackSteps π parserDomList
        (checkCompleteScopes blockRelSem parserCompoundCSP.constraints) [emptyAssign] := by
    refine backtrackSteps_lt_of_pruned π parserDomList
      (checkCompleteScopes_flatMap_decomposition_imp blockRelSem parserCompoundCSP.constraints
        parserDecomp hAllDecomp)
      Reachable.root
      (x := .blockSizeY)
      (nextUnassigned_cons_of_none (emptyAssign_apply BlockParam.blockSizeY))
      (v := 1) (by decide)
      (by decide)
      (by decide)
  exact ⟨hDecomp, hValidEq, hStepsLt⟩

/-! ### Variable-Sorting Speedup Witness (Algorithm 1 line 594, §4.3.1 line 584) -/

/-- Witness demonstrating that `sortVariables` (`SortVariables(X)` in Algorithm 1 line 594)
places more-constrained variables first and strictly reduces `backtrackSteps` compared to the
unsorted ordering `[blockSizeX, blockSizeY]` on the decomposed parser CSP, while preserving
the exact solution set (`12 < 13` search iterations). -/
theorem sortVariables_strict_speedup_witness :
    let F : CSP BlockRel BlockParam := parserDecomp parserCompoundConstraint
    let unsorted : List BlockParam := [.blockSizeX, .blockSizeY]
    let sorted : List BlockParam := sortVariables F unsorted
    constraintCount F .blockSizeX < constraintCount F .blockSizeY ∧
      sorted = [.blockSizeY, .blockSizeX] ∧
      backtrackSteps sorted parserDomList (checkCompleteScopes blockRelSem F) [emptyAssign] <
        backtrackSteps unsorted parserDomList
          (checkCompleteScopes blockRelSem F) [emptyAssign] := by
  intro F unsorted sorted
  have hDeg : constraintCount F .blockSizeX < constraintCount F .blockSizeY := by decide
  have hSorted : sorted = [.blockSizeY, .blockSizeX] := by
    have hPerm : sorted.Perm [.blockSizeX, .blockSizeY] := sortVariables_perm F unsorted
    have hPw : sorted.Pairwise (fun x y ↦ constraintCount F y ≤ constraintCount F x) :=
      sortVariables_pairwise F unsorted
    have hLen : sorted.length = 2 := by simpa using hPerm.length_eq
    rcases List.length_eq_two.mp hLen with ⟨a, b, hab⟩
    rw [hab] at hPerm hPw
    have hnd : ([a, b] : List BlockParam).Nodup := hPerm.nodup_iff.mpr (by decide)
    have hne : a ≠ b := by
      simp only [List.nodup_cons, List.mem_singleton] at hnd
      exact hnd.1
    have hge : constraintCount F b ≤ constraintCount F a := by
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hPw
      exact hPw.1
    cases a <;> cases b
    · exact absurd rfl hne
    · omega
    · exact hab
    · exact absurd rfl hne
  have hSteps :
      backtrackSteps sorted parserDomList (checkCompleteScopes blockRelSem F) [emptyAssign] <
        backtrackSteps unsorted parserDomList
          (checkCompleteScopes blockRelSem F) [emptyAssign] := by
    rw [hSorted,
      backtrackSteps_pair (by decide : BlockParam.blockSizeY ≠ BlockParam.blockSizeX),
      backtrackSteps_pair (by decide : BlockParam.blockSizeX ≠ BlockParam.blockSizeY)]
    decide
  exact ⟨hDeg, hSorted, hSteps⟩

/-! ### `MinSum` / `MaxSum` Domain Preprocessing Witness (§4.3.2 line 630) -/

/-- Relation symbols for the integer sum-constraint preprocessing witness. -/
inductive SumRel where
  /-- Enforces `0 ≤ x + y`. -/
  | minSum0
  /-- Enforces `x + y ≤ 4`. -/
  | maxSum4
  deriving DecidableEq

/-- Concrete 2-variable `ℤ`-valued CSP witnessing `MinSum`/`MaxSum` domain preprocessing
(`main.tex` §4.3.2, line 630): filtering `dom = {-5, 0, 2, 10}` via `checkMaxSum` strictly
reduces the Cartesian search space size (`16 → 9`) while preserving `validSpace` identically. -/
theorem maxSum_preprocessing_witness :
    let P : AutoTuningCSP SumRel (Fin 2) ℤ :=
      { dom := fun _ ↦ {-5, 0, 2, 10}
        constraints := [⟨.minSum0, [0, 1]⟩, ⟨.maxSum4, [0, 1]⟩]
        sem := fun r vals ↦
          match r, vals with
          | .minSum0, [a, b] => decide (0 ≤ a + b)
          | .maxSum4, [a, b] => decide (a + b ≤ 4)
          | _, _ => false }
    let P' := preprocessDomains P fun x v ↦
      checkMaxSum (fun _ ↦ (-5 : ℤ)) 4 [0, 1] (Function.update emptyAssign x (some v))
    P'.validSpace = P.validSpace ∧
      P'.cartesianSpace.card < P.cartesianSpace.card := by
  intro P P'
  have hMin : ∀ x : Fin 2, ∀ v ∈ P.dom x, (-5 : ℤ) ≤ v := by
    intro x v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, P] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  have hEnf : ∀ σ : Fin 2 → ℤ, P.IsValid σ → (([0, 1] : List (Fin 2)).map σ).sum ≤ 4 := by
    intro σ hVal
    have hc := hVal.eval_constraint (c := ⟨.maxSum4, [0, 1]⟩) (by simp [P])
    simp only [Constraint.eval, List.map_cons, List.map_nil, decide_eq_true_eq, P] at hc
    simpa [List.sum_cons] using hc
  have hEq : P'.validSpace = P.validSpace :=
    validSpace_preprocess_maxSum P hMin hEnf
  have hCardP : P.cartesianSpace.card = 16 := by
    rw [AutoTuningCSP.card_cartesianSpace]
    decide
  have hCardP' : P'.cartesianSpace.card = 9 := by
    rw [AutoTuningCSP.card_cartesianSpace]
    decide
  exact ⟨hEq, by omega⟩

end Papers.arxiv_2509_26253
