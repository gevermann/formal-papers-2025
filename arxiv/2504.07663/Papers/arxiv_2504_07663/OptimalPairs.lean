module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Armbruster, Lars Rohwedder,
   Stefan Weltge, Andreas Wiese, Ruilong Zhang, "Multiplicative assignment with upgrades",
   arXiv:2504.07663 (v1), https://arxiv.org/abs/2504.07663v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07663.LPRelaxation

/-!
# Multiplicative Assignment with Upgrades: Optimal Pairs, Simple Sets, and Clean Pairs

Formalizes optimal supplier-upgrade pairs `(A, B)`, simple upgrade subsets (removing upgraded
suppliers matched to zero-demand customers), the simplification procedure preserving LP optimality,
clean pairs (no strict interval containment in `A Δ B`), and the exchange proof that every simple
optimal pair is clean from Section 3 of Alexander Armbruster, Lars Rohwedder, Stefan Weltge,
Andreas Wiese, and Ruilong Zhang, *Multiplicative assignment with upgrades* (`arXiv:2504.07663v1`).

## Main declarations

* `Papers.arxiv_2504_07663.pairInterpCost`,
  `Papers.arxiv_2504_07663.optLPVal_le_pairInterpCost`: convex-combination objective
  `f_{A, B}(k')` interpolating between `cost(A)` and `cost(B)` and its LP upper-bound property.
* `Papers.arxiv_2504_07663.IsOptimalPair`,
  `Papers.arxiv_2504_07663.isOptimalPair_of_vertex_edge_matchings`: optimal pairs `(A, B)` with
  `|A| < k < |B|` achieving `optLPVal`.
* `Papers.arxiv_2504_07663.IsSimpleSet`,
  `Papers.arxiv_2504_07663.exists_simple_subset_eq_cost`,
  `Papers.arxiv_2504_07663.simplify_pair`: simple sets and simplification of optimal pairs.
* `Papers.arxiv_2504_07663.zeroDemandSimpleCounterexampleInst`,
  `Papers.arxiv_2504_07663.not_exists_allSuppliersPosDemand_of_zeroDemand`: counterexample to the
  unqualified wording of simplicity when a zero-demand customer is present.
* `Papers.arxiv_2504_07663.IsCleanPair`,
  `Papers.arxiv_2504_07663.IsCleanPair.mono_symmDiff`,
  `Papers.arxiv_2504_07663.isCleanPair_of_isOptimalPair_of_isSimpleSet`: clean pairs and proof
  that every simple optimal pair is clean.

## Source correspondence

* `main.tex`, Section 3 (`\label{secIntegrality}`, lines 432–567):
  * Optimal pair definition and lemma (lines 437–461): `pairInterpCost`, `IsOptimalPair`,
    `isOptimalPair_of_vertex_edge_matchings`.
  * Simple sets and `\label{lemSimplify}` (lines 463–507): `IsSimpleSet`,
    `exists_simple_subset_eq_cost`, `simplify_pair`.
  * Clean pairs and `\label{lemNice}` (lines 513–566): `IsCleanPair`,
    `isCleanPair_of_isOptimalPair_of_isSimpleSet`.

## Formalization Notes

* In `main.tex` (lines 469–470), the inline definition of a simple
  set `X ⊆ I` omits the word "upgraded" ("no supplier is assigned to a customer with zero demand"),
  whereas lines 464, 485, 539–541, and 874 require that no *upgraded* supplier `i ∈ X` is assigned
  to a customer with zero demand; when any customer has zero demand, every bijection `M : I ≃ J`
  assigns some supplier in `I` to that customer
  (`not_exists_allSuppliersPosDemand_of_zeroDemand`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_07663

open Finset Function

section OptimalSimpleClean

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- Convex-combination objective `f_{A, B}(k')` interpolating between `inst.cost A` and
`inst.cost B` at target cardinality `k'`. -/
noncomputable def pairInterpCost (inst : AssignmentInstance I J) (A B : Finset I) (k' : ℕ) : ℝ :=
  (((B.card : ℝ) - k') / ((B.card : ℝ) - A.card)) * inst.cost A +
  ((k' - (A.card : ℝ)) / ((B.card : ℝ) - A.card)) * inst.cost B

lemma pairInterpCost_def (inst : AssignmentInstance I J) (A B : Finset I) (k' : ℕ) :
    pairInterpCost inst A B k' =
      (((B.card : ℝ) - k') / ((B.card : ℝ) - A.card)) * inst.cost A +
      ((k' - (A.card : ℝ)) / ((B.card : ℝ) - A.card)) * inst.cost B := by
  rfl

/-- Whenever `|A| < k < |B|` in a balanced instance, the interpolated value
`pairInterpCost inst A B inst.k` upper-bounds `optLPVal inst`. -/
theorem optLPVal_le_pairInterpCost (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B : Finset I}
    (hAk : A.card < inst.k) (hkB : inst.k < B.card) :
    optLPVal inst ≤ pairInterpCost inst A B inst.k := by
  classical
  obtain ⟨M_A, hMA⟩ := inst.exists_matchingObj_eq_cost hcard A
  obtain ⟨M_B, hMB⟩ := inst.exists_matchingObj_eq_cost hcard B
  let lam : ℝ := ((B.card : ℝ) - inst.k) / ((B.card : ℝ) - A.card)
  have hden : (0 : ℝ) < (B.card : ℝ) - A.card := by
    have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hAk hkB)
    linarith
  have hlam_nn : 0 ≤ lam := div_nonneg (by
    have : (inst.k : ℝ) < B.card := Nat.cast_lt.mpr hkB
    linarith) hden.le
  have h1lam_eq : 1 - lam = ((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card) := by
    dsimp [lam]
    field_simp
    ring
  have h1lam_nn : 0 ≤ 1 - lam := by
    rw [h1lam_eq]
    exact div_nonneg (by
      have : (A.card : ℝ) < inst.k := Nat.cast_lt.mpr hAk
      linarith) hden.le
  let z := lam • chiMatching A M_A + (1 - lam) • chiMatching B M_B
  have hz_mem : z ∈ lpPolytope inst := by
    rw [mem_lpPolytope_iff]
    refine ⟨convex_matchingPolytope (chiMatching_mem_matchingPolytope A M_A)
      (chiMatching_mem_matchingPolytope B M_B) hlam_nn h1lam_nn (add_sub_cancel lam 1), ?_⟩
    rw [redWeight_add, redWeight_smul, redWeight_smul, redWeight_chiMatching,
      redWeight_chiMatching, h1lam_eq]
    dsimp [lam]
    have hcalc : ((B.card : ℝ) - inst.k) / ((B.card : ℝ) - A.card) * (A.card : ℝ) +
        ((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card) * (B.card : ℝ) = (inst.k : ℝ) := by
      field_simp
      ring
    linarith
  have hobj : lpObj inst z = pairInterpCost inst A B inst.k := by
    rw [lpObj_add, lpObj_smul, lpObj_smul, lpObj_chiMatching, lpObj_chiMatching, hMA, hMB,
      h1lam_eq, pairInterpCost_def]
  exact hobj ▸ optLPVal_le_of_mem_lpPolytope inst hz_mem

/-- A pair `(A, B)` of supplier subsets is an optimal pair if `|A| < k < |B|` and the optimal LP
value equals `pairInterpCost inst A B inst.k`. -/
def IsOptimalPair (inst : AssignmentInstance I J) (A B : Finset I) : Prop :=
  A.card < inst.k ∧ inst.k < B.card ∧ optLPVal inst = pairInterpCost inst A B inst.k

@[simp]
lemma isOptimalPair_iff (inst : AssignmentInstance I J) (A B : Finset I) :
    IsOptimalPair inst A B ↔
      A.card < inst.k ∧ inst.k < B.card ∧ optLPVal inst = pairInterpCost inst A B inst.k := by
  rfl

/-- Any pair `(A, B)` with `|A| < k < |B|` whose optimal matchings `M_A, M_B` form a convex
combination equal to an optimal LP solution `z` is an optimal pair. -/
theorem isOptimalPair_of_vertex_edge_matchings [DecidableEq J] (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {z : AssignEdge I J → ℝ}
    (hz_opt : IsOptimalLP inst z) {A B : Finset I} {M_A M_B : I ≃ J} {t : ℝ}
    (hAk : A.card < inst.k) (hkB : inst.k < B.card)
    (ht : t = ((B.card : ℝ) - inst.k) / ((B.card : ℝ) - A.card))
    (hzt : z = t • chiMatching A M_A + (1 - t) • chiMatching B M_B)
    (hMA : inst.matchingObj A M_A = inst.cost A) (hMB : inst.matchingObj B M_B = inst.cost B) :
    IsOptimalPair inst A B := by
  rw [isOptimalPair_iff]
  refine ⟨hAk, hkB, le_antisymm (optLPVal_le_pairInterpCost inst hcard hAk hkB) ?_⟩
  have hz_mem : z ∈ lpPolytope inst := ((isOptimalLP_iff inst z).mp hz_opt).1
  have hopt_eq : optLPVal inst = lpObj inst z :=
    ((isOptimalLP_iff_lpObj_eq_optLPVal inst hz_mem).mp hz_opt).symm
  rw [hopt_eq, hzt, lpObj_add, lpObj_smul, lpObj_smul, lpObj_chiMatching, lpObj_chiMatching,
    hMA, hMB]
  have h1t : 1 - t = ((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card) := by
    rw [ht]
    have hden : (B.card : ℝ) - A.card ≠ 0 := by
      have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hAk hkB)
      linarith
    field_simp
    ring
  rw [pairInterpCost_def, ← ht, ← h1t]

/-- A subset `X ⊆ I` is simple if in its canonical optimal matching `inst.optMatching hcard X`,
every upgraded supplier `i ∈ X` is assigned to a customer with strictly positive demand. -/
def IsSimpleSet (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) (X : Finset I) : Prop :=
  ∀ i ∈ X, 0 < inst.d (inst.optMatching hcard X i)

@[simp]
lemma isSimpleSet_iff (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) (X : Finset I) :
    IsSimpleSet inst hcard X ↔ ∀ i ∈ X, 0 < inst.d (inst.optMatching hcard X i) := by
  rfl

/-- Iteratively removing upgraded suppliers matched to zero-demand customers yields a simple subset
`X' ⊆ X` with `inst.cost X' = inst.cost X`. -/
theorem exists_simple_subset_eq_cost (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) (X : Finset I) :
    ∃ X' ⊆ X, IsSimpleSet inst hcard X' ∧ inst.cost X' = inst.cost X := by
  have haux : ∀ m : ℕ, ∀ S : Finset I, S.card ≤ m →
      ∃ S' ⊆ S, IsSimpleSet inst hcard S' ∧ inst.cost S' = inst.cost S := by
    intro m
    induction m with
    | zero =>
      intro S hS
      have hSE : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
      subst hSE
      exact ⟨∅, Finset.Subset.rfl, fun i hi ↦ absurd hi (Finset.notMem_empty i), rfl⟩
    | succ m ih =>
      intro S hS
      by_cases hsimp : IsSimpleSet inst hcard S
      · exact ⟨S, Finset.Subset.rfl, hsimp, rfl⟩
      · simp only [IsSimpleSet, not_forall, not_lt] at hsimp
        obtain ⟨i₀, hi₀, hd0⟩ := hsimp
        have hd_eq0 : inst.d (inst.optMatching hcard S i₀) = 0 :=
          le_antisymm hd0 (inst.d_nonneg _)
        let S₁ := S.erase i₀
        have hcost_eq : inst.cost S₁ = inst.cost S := by
          refine le_antisymm ?_ (inst.cost_mono hcard (Finset.erase_subset i₀ S))
          calc inst.cost S₁
              ≤ inst.matchingObj S₁ (inst.optMatching hcard S) := inst.cost_le S₁ _
            _ = inst.matchingObj S (inst.optMatching hcard S) := by
                rw [AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                by_cases hi : i = i₀
                · subst hi
                  simp [hd_eq0]
                · rw [AssignmentInstance.effCost_def, AssignmentInstance.effCost_def]
                  simp [S₁, hi]
            _ = inst.cost S := inst.matchingObj_optMatching hcard S
        have hcard₁ : S₁.card ≤ m := by
          rw [Finset.card_erase_of_mem hi₀]
          omega
        obtain ⟨S', hS'sub, hS'simp, hS'cost⟩ := ih S₁ hcard₁
        exact ⟨S', hS'sub.trans (Finset.erase_subset i₀ S), hS'simp, hS'cost.trans hcost_eq⟩
  exact haux X.card X le_rfl

/-- From any optimal pair `(A, B)`, removing upgraded suppliers assigned to zero-demand customers
produces simple subsets `A' ⊆ A` and `B' ⊆ B` such that either `(A', B')` is an optimal pair or
`chiMatching B' (inst.optMatching hcard B')` is an optimal integral extreme point of `P(k)`. -/
theorem simplify_pair [DecidableEq J] (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B : Finset I} (hopt : IsOptimalPair inst A B) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, IsSimpleSet inst hcard A' ∧ IsSimpleSet inst hcard B' ∧
      (IsOptimalPair inst A' B' ∨
        (chiMatching B' (inst.optMatching hcard B') ∈ Set.extremePoints ℝ (lpPolytope inst) ∧
          IsOptimalLP inst (chiMatching B' (inst.optMatching hcard B')))) := by
  obtain ⟨hAk, hkB, hAB_eq⟩ := hopt
  obtain ⟨A', hA'A, hA'simp, hA'cost⟩ := exists_simple_subset_eq_cost inst hcard A
  obtain ⟨B', hB'B, hB'simp, hB'cost⟩ := exists_simple_subset_eq_cost inst hcard B
  have hA'k : A'.card < inst.k := lt_of_le_of_lt (Finset.card_le_card hA'A) hAk
  have hcost_ge : inst.cost B ≤ inst.cost A := by
    have hopt_le : optLPVal inst ≤ inst.cost A' := optLPVal_le_cost inst hcard hA'k.le
    rw [hAB_eq, pairInterpCost_def, ← hA'cost, ← hB'cost] at hopt_le
    have hden : (0 : ℝ) < (B.card : ℝ) - A.card := by
      have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hAk hkB)
      linarith
    have hnum : (0 : ℝ) < (inst.k : ℝ) - A.card := by
      have : (A.card : ℝ) < inst.k := Nat.cast_lt.mpr hAk
      linarith
    have hmul : (((B.card : ℝ) - inst.k) / ((B.card : ℝ) - A.card) * inst.cost A' +
        ((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card) * inst.cost B') *
        ((B.card : ℝ) - A.card) ≤
        inst.cost A' * ((B.card : ℝ) - A.card) :=
      mul_le_mul_of_nonneg_right hopt_le hden.le
    have h1 : (((B.card : ℝ) - inst.k) / ((B.card : ℝ) - A.card) * inst.cost A' +
        ((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card) * inst.cost B') *
        ((B.card : ℝ) - A.card) =
        ((B.card : ℝ) - inst.k) * inst.cost A' + ((inst.k : ℝ) - A.card) * inst.cost B' := by
      field_simp
    rw [h1, hA'cost, hB'cost] at hmul
    nlinarith
  have hinterp_mono : ∀ X : Finset I, A'.card ≤ X.card → inst.k ≤ X.card → X.card ≤ B.card →
      inst.cost X = inst.cost B →
      pairInterpCost inst A' X inst.k ≤ pairInterpCost inst A B inst.k := by
    intro X hA'X hkX hXB hXcost
    have hAX : A.card < X.card := lt_of_lt_of_le hAk hkX
    have hden1 : (0 : ℝ) < (X.card : ℝ) - A'.card := by
      have : (A'.card : ℝ) < X.card := Nat.cast_lt.mpr (lt_of_lt_of_le hA'k hkX)
      linarith
    have hden2 : (0 : ℝ) < (X.card : ℝ) - A.card := by
      have : (A.card : ℝ) < X.card := Nat.cast_lt.mpr hAX
      linarith
    have hden3 : (0 : ℝ) < (B.card : ℝ) - A.card := by
      have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hAk hkB)
      linarith
    have hA'leA : (A'.card : ℝ) ≤ A.card := Nat.cast_le.mpr (Finset.card_le_card hA'A)
    have hXleB : (X.card : ℝ) ≤ B.card := Nat.cast_le.mpr hXB
    have hk_leX : (inst.k : ℝ) ≤ X.card := Nat.cast_le.mpr hkX
    have hA_ltk : (A.card : ℝ) < inst.k := Nat.cast_lt.mpr hAk
    have h1 : pairInterpCost inst A' X inst.k =
        inst.cost B + (((X.card : ℝ) - inst.k) / ((X.card : ℝ) - A'.card)) *
          (inst.cost A - inst.cost B) := by
      rw [pairInterpCost_def, hXcost, hA'cost]
      field_simp
      ring
    have h2 : pairInterpCost inst A X inst.k =
        inst.cost B + (((X.card : ℝ) - inst.k) / ((X.card : ℝ) - A.card)) *
          (inst.cost A - inst.cost B) := by
      rw [pairInterpCost_def, hXcost]
      field_simp
      ring
    have h3 : pairInterpCost inst A X inst.k =
        inst.cost A + (((inst.k : ℝ) - A.card) / ((X.card : ℝ) - A.card)) *
          (inst.cost B - inst.cost A) := by
      rw [pairInterpCost_def, hXcost]
      field_simp
      ring
    have h4 : pairInterpCost inst A B inst.k =
        inst.cost A + (((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card)) *
          (inst.cost B - inst.cost A) := by
      rw [pairInterpCost_def]
      field_simp
      ring
    have hstep1 : (((X.card : ℝ) - inst.k) / ((X.card : ℝ) - A'.card)) *
        (inst.cost A - inst.cost B) ≤
        (((X.card : ℝ) - inst.k) / ((X.card : ℝ) - A.card)) *
        (inst.cost A - inst.cost B) := by
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hcost_ge)
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hk_leX) hden2 (by linarith)
    have hstep2 : (((inst.k : ℝ) - A.card) / ((X.card : ℝ) - A.card)) *
        (inst.cost B - inst.cost A) ≤
        (((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card)) *
        (inst.cost B - inst.cost A) := by
      have hdiv : ((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card) ≤
          ((inst.k : ℝ) - A.card) / ((X.card : ℝ) - A.card) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hA_ltk.le) hden2 (by linarith)
      nlinarith
    linarith
  by_cases hkB' : inst.k < B'.card
  · refine ⟨A', hA'A, B', hB'B, hA'simp, hB'simp, Or.inl ⟨hA'k, hkB', le_antisymm
      (optLPVal_le_pairInterpCost inst hcard hA'k hkB') ?_⟩⟩
    rw [hAB_eq]
    exact hinterp_mono B' (hA'k.le.trans hkB'.le) hkB'.le (Finset.card_le_card hB'B) hB'cost
  · push Not at hkB'
    refine ⟨A', hA'A, B', hB'B, hA'simp, hB'simp, Or.inr ⟨?_, ?_⟩⟩
    · exact chiMatching_mem_extremePoints_lpPolytope inst B' (inst.optMatching hcard B') hkB'
    · have hzB'_mem : chiMatching B' (inst.optMatching hcard B') ∈ lpPolytope inst :=
        (chiMatching_mem_lpPolytope_iff inst B' (inst.optMatching hcard B')).mpr hkB'
      rw [isOptimalLP_iff_lpObj_eq_optLPVal inst hzB'_mem, lpObj_chiMatching,
        inst.matchingObj_optMatching]
      refine le_antisymm ?_ (optLPVal_le_cost inst hcard hkB')
      have hdiff_le : inst.k - B'.card ≤ (B \ B').card := by
        rw [Finset.card_sdiff_of_subset hB'B]
        exact Nat.sub_le_sub_right hkB.le B'.card
      obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hdiff_le
      let B'' := B' ∪ D
      have hB'B'' : B' ⊆ B'' := Finset.subset_union_left
      have hB''B : B'' ⊆ B :=
        Finset.union_subset hB'B (hDsub.trans (Finset.sdiff_subset))
      have hB''card : B''.card = inst.k := by
        have hdisj : Disjoint B' D :=
          Finset.disjoint_of_subset_right hDsub disjoint_sdiff_self_right
        rw [Finset.card_union_of_disjoint hdisj, hDcard, Nat.add_sub_of_le hkB']
      have hB''cost : inst.cost B'' = inst.cost B :=
        le_antisymm (hB'cost ▸ inst.cost_mono hcard hB'B'') (inst.cost_mono hcard hB''B)
      have hB''interp : pairInterpCost inst A' B'' inst.k = inst.cost B' := by
        rw [pairInterpCost_def, hB''cost, hB'cost, hB''card]
        have hden : (inst.k : ℝ) - A'.card ≠ 0 := by
          have : (A'.card : ℝ) < inst.k := Nat.cast_lt.mpr hA'k
          linarith
        field_simp
        ring
      rw [← hB''interp, hAB_eq]
      exact hinterp_mono B'' (hA'k.le.trans hB''card.ge) hB''card.ge
        (Finset.card_le_card hB''B) hB''cost

/-- A pair `(A, B)` of supplier subsets is clean if `symmDiff A B` contains no pair `i, i'` with
`b i < b i'` and `c i' < c i`. -/
def IsCleanPair (inst : AssignmentInstance I J) (A B : Finset I) : Prop :=
  ¬ ∃ i ∈ symmDiff A B, ∃ i' ∈ symmDiff A B, inst.b i < inst.b i' ∧ inst.c i' < inst.c i

@[simp]
lemma isCleanPair_iff (inst : AssignmentInstance I J) (A B : Finset I) :
    IsCleanPair inst A B ↔
      ¬ ∃ i ∈ symmDiff A B, ∃ i' ∈ symmDiff A B,
        inst.b i < inst.b i' ∧ inst.c i' < inst.c i := by
  rfl

/-- Cleanliness is preserved whenever the symmetric difference shrinks. -/
lemma IsCleanPair.mono_symmDiff {inst : AssignmentInstance I J} {A B A' B' : Finset I}
    (hclean : IsCleanPair inst A B) (hsub : symmDiff A' B' ⊆ symmDiff A B) :
    IsCleanPair inst A' B' := by
  rintro ⟨i, hi, i', hi', hb, hc⟩
  exact hclean ⟨i, hsub hi, i', hsub hi', hb, hc⟩

/-- Every optimal pair `(A, B)` in which both `A` and `B` are simple is clean. -/
theorem isCleanPair_of_isOptimalPair_of_isSimpleSet (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B : Finset I}
    (hopt : IsOptimalPair inst A B) (hA : IsSimpleSet inst hcard A)
    (hB : IsSimpleSet inst hcard B) :
    IsCleanPair inst A B := by
  classical
  rintro ⟨i, hi, i', hi', hb_lt, hc_lt⟩
  obtain ⟨hAk, hkB, hAB_eq⟩ := hopt
  let M_A := inst.optMatching hcard A
  let M_B := inst.optMatching hcard B
  have hMA_cost : inst.matchingObj A M_A = inst.cost A := inst.matchingObj_optMatching hcard A
  have hMB_cost : inst.matchingObj B M_B = inst.cost B := inst.matchingObj_optMatching hcard B
  let lam : ℝ := ((B.card : ℝ) - inst.k) / ((B.card : ℝ) - A.card)
  have hden : (0 : ℝ) < (B.card : ℝ) - A.card := by
    have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hAk hkB)
    linarith
  have hlam_pos : 0 < lam := div_pos (by
    have : (inst.k : ℝ) < B.card := Nat.cast_lt.mpr hkB
    linarith) hden
  have h1lam_eq : 1 - lam = ((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card) := by
    dsimp [lam]; field_simp; ring
  have h1lam_pos : 0 < 1 - lam := by
    rw [h1lam_eq]
    exact div_pos (by
      have : (A.card : ℝ) < inst.k := Nat.cast_lt.mpr hAk
      linarith) hden
  let z := lam • chiMatching A M_A + (1 - lam) • chiMatching B M_B
  have hz_mem : z ∈ lpPolytope inst := by
    rw [mem_lpPolytope_iff]
    refine ⟨convex_matchingPolytope (chiMatching_mem_matchingPolytope A M_A)
      (chiMatching_mem_matchingPolytope B M_B) hlam_pos.le h1lam_pos.le (add_sub_cancel lam 1), ?_⟩
    rw [redWeight_add, redWeight_smul, redWeight_smul, redWeight_chiMatching,
      redWeight_chiMatching, h1lam_eq]
    dsimp [lam]
    have hcalc : ((B.card : ℝ) - inst.k) / ((B.card : ℝ) - A.card) * (A.card : ℝ) +
        ((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card) * (B.card : ℝ) = (inst.k : ℝ) := by
      field_simp; ring
    linarith
  have hz_obj : lpObj inst z = optLPVal inst := by
    rw [hAB_eq, lpObj_add, lpObj_smul, lpObj_smul, lpObj_chiMatching, lpObj_chiMatching,
      hMA_cost, hMB_cost, h1lam_eq, pairInterpCost_def]
  obtain ⟨j, hj_blue⟩ : ∃ j : J, 0 < z (blueEdge i j) := by
    rcases Finset.mem_symmDiff.mp hi with ⟨hiA, hiB⟩ | ⟨hiB, hiA⟩
    · refine ⟨M_B i, ?_⟩
      have h1 : chiMatching B M_B (blueEdge i (M_B i)) = 1 := by
        simp [hiB]
      have h2 : 0 ≤ chiMatching A M_A (blueEdge i (M_B i)) :=
        (mem_matchingPolytope_iff.mp (chiMatching_mem_matchingPolytope A M_A)).1 _
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, mul_one]
      nlinarith
    · refine ⟨M_A i, ?_⟩
      have h1 : chiMatching A M_A (blueEdge i (M_A i)) = 1 := by
        simp [hiA]
      have h2 : 0 ≤ chiMatching B M_B (blueEdge i (M_A i)) :=
        (mem_matchingPolytope_iff.mp (chiMatching_mem_matchingPolytope B M_B)).1 _
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, mul_one]
      nlinarith
  obtain ⟨j', hj'_red, hj'_dem⟩ : ∃ j' : J, 0 < z (redEdge i' j') ∧ 0 < inst.d j' := by
    rcases Finset.mem_symmDiff.mp hi' with ⟨hi'A, hi'B⟩ | ⟨hi'B, hi'A⟩
    · refine ⟨M_A i', ?_, hA i' hi'A⟩
      have h1 : chiMatching A M_A (redEdge i' (M_A i')) = 1 := by
        simp [hi'A]
      have h2 : 0 ≤ chiMatching B M_B (redEdge i' (M_A i')) :=
        (mem_matchingPolytope_iff.mp (chiMatching_mem_matchingPolytope B M_B)).1 _
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, mul_one]
      nlinarith
    · refine ⟨M_B i', ?_, hB i' hi'B⟩
      have h1 : chiMatching B M_B (redEdge i' (M_B i')) = 1 := by
        simp [hi'B]
      have h2 : 0 ≤ chiMatching A M_A (redEdge i' (M_B i')) :=
        (mem_matchingPolytope_iff.mp (chiMatching_mem_matchingPolytope A M_A)).1 _
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, mul_one]
      nlinarith
  let ε : ℝ := min (z (blueEdge i j)) (z (redEdge i' j'))
  have hε_pos : 0 < ε := lt_min hj_blue hj'_red
  let δ : AssignEdge I J → ℝ := fun e ↦
    (if e = redEdge i j' then 1 else 0) -
    (if e = redEdge i' j' then 1 else 0) +
    (if e = blueEdge i' j then 1 else 0) -
    (if e = blueEdge i j then 1 else 0)
  let z' : AssignEdge I J → ℝ := z + ε • δ
  obtain ⟨hz_mp, hz_red⟩ := mem_lpPolytope_iff.mp hz_mem
  obtain ⟨hz_nn, hz_col, hz_row⟩ := mem_matchingPolytope_iff.mp hz_mp
  have hz'_mem : z' ∈ lpPolytope inst := by
    rw [mem_lpPolytope_iff, mem_matchingPolytope_iff]
    refine ⟨⟨fun e ↦ ?_, fun j₀ ↦ ?_, fun i₀ ↦ ?_⟩, ?_⟩
    · simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hze := hz_nn e
      have hε1 : ε ≤ z (redEdge i' j') := min_le_right _ _
      have hε2 : ε ≤ z (blueEdge i j) := min_le_left _ _
      by_cases he1 : e = redEdge i' j'
      · subst he1
        have hδ_ge : -1 ≤ δ (redEdge i' j') := by
          dsimp only [δ]; simp; split_ifs <;> norm_num
        nlinarith
      · by_cases he2 : e = blueEdge i j
        · subst he2
          have hδ_ge : -1 ≤ δ (blueEdge i j) := by
            dsimp only [δ]; simp; split_ifs <;> norm_num
          nlinarith
        · have hδ_ge : 0 ≤ δ e := by
            dsimp only [δ]; simp only [he1, he2, ↓reduceIte]; split_ifs <;> norm_num
          nlinarith
    · have hsplit : ∀ i₀ : I, z' (redEdge i₀ j₀) + z' (blueEdge i₀ j₀) =
          (z (redEdge i₀ j₀) + z (blueEdge i₀ j₀)) +
            ε * (δ (redEdge i₀ j₀) + δ (blueEdge i₀ j₀)) := by
        intro i₀; simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz_col j₀]
      have hδcol : ∑ i₀ : I, (δ (redEdge i₀ j₀) + δ (blueEdge i₀ j₀)) = 0 := by
        dsimp only [δ]
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_and]
      rw [hδcol, mul_zero, add_zero]
    · have hsplit : ∀ j₀ : J, z' (redEdge i₀ j₀) + z' (blueEdge i₀ j₀) =
          (z (redEdge i₀ j₀) + z (blueEdge i₀ j₀)) +
            ε * (δ (redEdge i₀ j₀) + δ (blueEdge i₀ j₀)) := by
        intro j₀; simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz_row i₀]
      have hδrow : ∑ j₀ : J, (δ (redEdge i₀ j₀) + δ (blueEdge i₀ j₀)) = 0 := by
        dsimp only [δ]
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_and]
      rw [hδrow, mul_zero, add_zero]
    · rw [redWeight_add, redWeight_smul]
      have hδred : redWeight δ = 0 := by
        rw [redWeight_def]
        dsimp only [δ]
        simp [Finset.sum_sub_distrib, ite_and]
      rw [hδred, mul_zero, add_zero]
      exact hz_red
  have hobj_lt : lpObj inst z' < lpObj inst z := by
    rw [lpObj_add, lpObj_smul]
    have hδobj : lpObj inst δ = (inst.b i - inst.b i') * inst.d j' +
        (inst.c i' - inst.c i) * inst.d j := by
      rw [lpObj_def]
      dsimp only [δ]
      simp [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_and]
      ring
    have h1 : (inst.b i - inst.b i') * inst.d j' < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hb_lt) hj'_dem
    have h2 : (inst.c i' - inst.c i) * inst.d j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc_lt.le) (inst.d_nonneg j)
    nlinarith
  have hle := optLPVal_le_of_mem_lpPolytope inst hz'_mem
  linarith

end OptimalSimpleClean

/-! ### Disproof witness for unqualified simplicity in the presence of zero-demand customers -/

section SimpleSetDisproof

/-- Balanced `2 × 2` instance with one zero-demand customer (`d = ![1, 0]`), as arises after
padding a rectangular instance with dummy customers. -/
def zeroDemandSimpleCounterexampleInst : AssignmentInstance (Fin 2) (Fin 2) where
  b := ![0, 1]
  c := ![1, 2]
  d := ![1, 0]
  k := 1
  b_nonneg := fun i ↦ by fin_cases i <;> norm_num
  b_le_c := fun i ↦ by fin_cases i <;> norm_num
  d_nonneg := fun j ↦ by fin_cases j <;> norm_num
  k_le_card := by decide

/-- In `zeroDemandSimpleCounterexampleInst`, no bijection `M : Fin 2 ≃ Fin 2` assigns every
supplier in `Fin 2` to a customer with strictly positive demand, showing that the simplicity
condition must be restricted to upgraded suppliers `i ∈ X` (`IsSimpleSet`). -/
theorem not_exists_allSuppliersPosDemand_of_zeroDemand :
    ¬ ∃ (X : Finset (Fin 2)),
      ∀ i : Fin 2,
        0 < zeroDemandSimpleCounterexampleInst.d
          (zeroDemandSimpleCounterexampleInst.optMatching rfl X i) := by
  rintro ⟨X, hpos⟩
  let M := zeroDemandSimpleCounterexampleInst.optMatching rfl X
  have h := hpos (M.symm 1)
  have happ : M (M.symm 1) = 1 := M.apply_symm_apply 1
  rw [happ] at h
  simp [zeroDemandSimpleCounterexampleInst] at h

end SimpleSetDisproof

end Papers.arxiv_2504_07663
