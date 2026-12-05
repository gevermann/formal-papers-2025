module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel Marcus, Frank Westers, Anne
   Nijsten, "Modelling Arbitrary Computations in the Symbolic Model using an Equational Theory
   for Bounded Binary Circuits", arXiv:2507.21731, https://arxiv.org/abs/2507.21731. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21731.Rewriting

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WellFounded

/-!
# Equational Systems `(Σ, B_k, Δ_k)` (`k = 0..3`), Repaired `Δ₃Repair`, Soundness, and Termination

This module defines the exact modulo-equation sets `B₀..B₃` and rewrite rule sets `Δ₀..Δ₃`
from Section 4.2 (Tables 1–6) and Appendix C (Listings 1–5) of arXiv:2507.21731, together with
the single-rule repaired extension `Δ₃Repair` for `L_3`.

## Main definitions

- `B₀`, `B₁`, `B₂`, `B₃`: empty, commutativity, and associativity-commutativity modulo equations.
- `Δ₀`, `Δ₁`, `Δ₂`, `Δ₃`: the rewrite rule sets of Tables 1, 3, 5, and 6 (Listings 2–5).
- `ruleNegComplDistr`, `Δ₃Repair`: the single missing complementary-negation distributivity rule
  and resulting repaired rule set for `L_3`.
- `Term.weight`: AC-invariant weight function used in the lexicographic termination measure
  `(Term.weight, Term.notCount)`.

## Main results

- `B0_subset_B1`, `B1_subset_B2`, `B2_subset_B3`, `Δ0_subset_Δ1`, `Δ1_subset_Δ2`, `Δ2_subset_Δ3`,
  `Δ3_subset_Δ3Repair`: inclusion hierarchy of modulo equations and rewrite rules.
- `isRegular_B0`..`isRegular_B3`, `isSortPreserving_B0`..`isSortPreserving_B3`,
  `usesTopSortVars_B0`..`usesTopSortVars_B3`: regularity, sort preservation, and top-sort
  variable properties of `B₀..B₃`.
- `isValidRuleSet_Δ0`..`isValidRuleSet_Δ3Repair`,
  `isSortDecreasing_Δ0`..`isSortDecreasing_Δ3Repair`: validity and sort-decreasingness
  of `Δ₀..Δ₃` and `Δ₃Repair`.
- `sound_E0`, `sound_E1`, `sound_E2`, `sound_E3`, `sound_E3Repair`: logical soundness of every
  system (`main.tex:346`).
- `terminating_E0`, `terminating_E1`, `terminating_E2`, `terminating_E3`,
  `terminating_E3Repair`: `B_k`-termination on the full order-sorted term algebra `Term β γ`.
-/

public section

namespace Papers.arxiv_2507_21731

universe u v

/-! ### Pattern Variables and Modulo Equations `B₀..B₃` -/

/-- Pattern bit variable `b₀`. -/
abbrev pb0 : Term ℕ ℕ := .bvar 0
/-- Pattern bit variable `b₁`. -/
abbrev pb1 : Term ℕ ℕ := .bvar 1
/-- Pattern bit variable `b₂`. -/
abbrev pb2 : Term ℕ ℕ := .bvar 2
/-- Pattern circuit variable `c₀`. -/
abbrev pc0 : Term ℕ ℕ := .cvar 0
/-- Pattern circuit variable `c₁`. -/
abbrev pc1 : Term ℕ ℕ := .cvar 1
/-- Pattern circuit variable `c₂`. -/
abbrev pc2 : Term ℕ ℕ := .cvar 2

/-- Commutativity of disjunction: `c₀ ∨ c₁ = c₁ ∨ c₀`. -/
@[expose, simps] def eqComm : Equation := ⟨.or pc0 pc1, .or pc1 pc0⟩

/-- Associativity of disjunction: `(c₀ ∨ c₁) ∨ c₂ = c₀ ∨ (c₁ ∨ c₂)`. -/
@[expose, simps] def eqAssoc : Equation := ⟨.or (.or pc0 pc1) pc2, .or pc0 (.or pc1 pc2)⟩

/-- Modulo equation set `B₀ = ∅` for `L_0` (`main.tex:371`). -/
@[expose] def B₀ : Set Equation := ∅

/-- Modulo equation set `B₁ = {comm}` for `L_1` (`main.tex:400`). -/
@[expose] def B₁ : Set Equation := {eqComm}

/-- Modulo equation set `B₂ = {comm, assoc}` for `L_2` (`main.tex:446`). -/
@[expose] def B₂ : Set Equation := {eqComm, eqAssoc}

/-- Modulo equation set `B₃ = B₂` for `L_3` (`main.tex:496`). -/
@[expose] def B₃ : Set Equation := B₂

/-! ### Rewrite Rules `Δ₀..Δ₃` and `Δ₃Repair` -/

/-- Double negation rule: `¬¬ c₀ → c₀` (Table 1 / Listing 2). -/
@[expose, simps] def ruleDoubleNeg : Equation := ⟨.not (.not pc0), pc0⟩

/-- Annihilation rule: `c₀ ∨ ⊤ → ⊤` (Table 3 / Listing 3). -/
@[expose, simps] def ruleAnnihilation : Equation := ⟨.or pc0 .top, .top⟩

/-- Identity rule: `c₀ ∨ ¬⊤ → c₀` (Table 3 / Listing 3). -/
@[expose, simps] def ruleIdentity : Equation := ⟨.or pc0 (.not .top), pc0⟩

/-- Idempotence (size 0): `b₀ ∨ b₀ → b₀` (Table 3 / Listing 3). -/
@[expose, simps] def ruleIdem0 : Equation := ⟨.or pb0 pb0, pb0⟩

/-- Complementation: `b₀ ∨ ¬b₀ → ⊤` (Table 3 / Listing 3). -/
@[expose, simps] def ruleCompl : Equation := ⟨.or pb0 (.not pb0), .top⟩

/-- DistrCompl: `¬(b₀ ∨ b₁) ∨ b₀ → b₀ ∨ ¬b₁` (Table 5 / Listing 4). -/
@[expose, simps] def ruleDistrCompl : Equation := ⟨.or (.not (.or pb0 pb1)) pb0, .or pb0 (.not pb1)⟩

/-- Absorption: `¬(b₀ ∨ b₁) ∨ ¬b₀ → ¬b₀` (Table 5 / Listing 4). -/
@[expose, simps] def ruleAbsorption : Equation := ⟨.or (.not (.or pb0 pb1)) (.not pb0), .not pb0⟩

/-- Absorption (dual): `¬(¬b₀ ∨ b₁) ∨ b₀ → b₀` (Table 5 / Listing 4). -/
@[expose, simps] def ruleAbsorptionDual : Equation :=
  ⟨.or (.not (.or (.not pb0) pb1)) pb0, pb0⟩

/-- Distributivity: `¬(b₀ ∨ ¬(b₁ ∨ b₂)) → ¬(b₀ ∨ ¬b₁) ∨ ¬(b₀ ∨ ¬b₂)` (Table 6 / Listing 5). -/
@[expose, simps] def ruleDistr : Equation :=
  ⟨.not (.or pb0 (.not (.or pb1 pb2))),
   .or (.not (.or pb0 (.not pb1))) (.not (.or pb0 (.not pb2)))⟩

/-- Distributivity (dual): `¬(¬(b₀ ∨ b₁) ∨ ¬(b₀ ∨ b₂)) → b₀ ∨ ¬(¬b₁ ∨ ¬b₂)`
(Table 6 / Listing 5). -/
@[expose, simps] def ruleDistrDual : Equation :=
  ⟨.not (.or (.not (.or pb0 pb1)) (.not (.or pb0 pb2))),
   .or pb0 (.not (.or (.not pb1) (.not pb2)))⟩

/-- Idempotence size 1: `¬(b₀ ∨ b₁) ∨ ¬(b₀ ∨ b₁) → ¬(b₀ ∨ b₁)` (Table 6 / Listing 5). -/
@[expose, simps] def ruleIdem1 : Equation :=
  ⟨.or (.not (.or pb0 pb1)) (.not (.or pb0 pb1)), .not (.or pb0 pb1)⟩

/-- Distributivity size 1: `¬(b₀ ∨ b₁) ∨ ¬(¬b₀ ∨ b₁) → ¬b₁` (Table 6 / Listing 5). -/
@[expose, simps] def ruleDistr1 : Equation :=
  ⟨.or (.not (.or pb0 pb1)) (.not (.or (.not pb0) pb1)), .not pb1⟩

/-- Distributivity size 2: `¬(b₀ ∨ b₁ ∨ b₂) ∨ b₀ → b₀ ∨ ¬(b₁ ∨ b₂)` (Table 6 / Listing 5). -/
@[expose, simps] def ruleDistr2 : Equation :=
  ⟨.or (.not (.or (.or pb0 pb1) pb2)) pb0, .or pb0 (.not (.or pb1 pb2))⟩

/-- Absorption size 2: `¬(b₀ ∨ b₁ ∨ b₂) ∨ ¬b₀ → ¬b₀` (Table 6 / Listing 5). -/
@[expose, simps] def ruleAbs2 : Equation :=
  ⟨.or (.not (.or (.or pb0 pb1) pb2)) (.not pb0), .not pb0⟩

/-- Absorption size 2 (dual): `¬(¬b₀ ∨ b₁ ∨ b₂) ∨ b₀ → b₀` (Table 6 / Listing 5). -/
@[expose, simps] def ruleAbs2Dual : Equation :=
  ⟨.or (.not (.or (.or (.not pb0) pb1) pb2)) pb0, pb0⟩

/-- Missing complementary-negation distributivity rule repairing `Δ₃` for `L_3`:
`¬(¬(b₀ ∨ b₁) ∨ ¬(¬b₀ ∨ b₂)) → ¬(b₀ ∨ ¬b₁) ∨ ¬(¬b₀ ∨ ¬b₂)`. -/
@[expose, simps] def ruleNegComplDistr : Equation :=
  ⟨.not (.or (.not (.or pb0 pb1)) (.not (.or (.not pb0) pb2))),
   .or (.not (.or pb0 (.not pb1))) (.not (.or (.not pb0) (.not pb2)))⟩

/-- Rewrite system `Δ₀` for `L_0` (Table 1 / Listing 2). -/
@[expose] def Δ₀ : Set Equation := {ruleDoubleNeg}

/-- Rewrite system `Δ₁` for `L_1` (Table 3 / Listing 3). -/
@[expose] def Δ₁ : Set Equation := Δ₀ ∪ {ruleAnnihilation, ruleIdentity, ruleIdem0, ruleCompl}

/-- Rewrite system `Δ₂` for `L_2` (Table 5 / Listing 4). -/
@[expose] def Δ₂ : Set Equation := Δ₁ ∪ {ruleDistrCompl, ruleAbsorption, ruleAbsorptionDual}

/-- Rewrite system `Δ₃` for `L_3` (Table 6 / Listing 5). -/
@[expose] def Δ₃ : Set Equation :=
  Δ₂ ∪ {ruleDistr, ruleDistrDual, ruleIdem1, ruleDistr1, ruleDistr2, ruleAbs2, ruleAbs2Dual}

/-- Single-rule repaired rewrite system `Δ₃Repair = Δ₃ ∪ {ruleNegComplDistr}` for `L_3`. -/
@[expose] def Δ₃Repair : Set Equation := Δ₃ ∪ {ruleNegComplDistr}

/-! ### Subset Relations -/

/-- `B₀ ⊆ B₁`. -/
theorem B0_subset_B1 : B₀ ⊆ B₁ := Set.empty_subset _
/-- `B₁ ⊆ B₂`. -/
theorem B1_subset_B2 : B₁ ⊆ B₂ := fun _ h => Or.inl h
/-- `B₂ ⊆ B₃`. -/
theorem B2_subset_B3 : B₂ ⊆ B₃ := subset_rfl
/-- `Δ₀ ⊆ Δ₁`. -/
theorem Δ0_subset_Δ1 : Δ₀ ⊆ Δ₁ := Set.subset_union_left
/-- `Δ₁ ⊆ Δ₂`. -/
theorem Δ1_subset_Δ2 : Δ₁ ⊆ Δ₂ := Set.subset_union_left
/-- `Δ₂ ⊆ Δ₃`. -/
theorem Δ2_subset_Δ3 : Δ₂ ⊆ Δ₃ := Set.subset_union_left
/-- `Δ₃ ⊆ Δ₃Repair`. -/
theorem Δ3_subset_Δ3Repair : Δ₃ ⊆ Δ₃Repair := Set.subset_union_left

/-! ### Decomposition Structural Properties of `B₀..B₃` and `Δ₀..Δ₃Repair` -/

/-- `B₂` (and hence `B₀`, `B₁`, `B₃`) is regular. -/
theorem isRegular_B2 : IsRegularSet B₂ := by
  rw [isRegularSet_iff]
  intro eq heq
  rcases heq with rfl | rfl
  · exact Equation.isRegular_mk (by simp [eqComm]) (by simp [eqComm, Finset.union_comm])
  · exact Equation.isRegular_mk (by simp [eqAssoc])
      (by simp only [eqAssoc, Term.cvars_or, Term.cvars_cvar]; decide)

/-- `B₀` is regular. -/
theorem isRegular_B0 : IsRegularSet B₀ := isRegular_B2.mono (Set.empty_subset _)
/-- `B₁` is regular. -/
theorem isRegular_B1 : IsRegularSet B₁ := isRegular_B2.mono B1_subset_B2
/-- `B₃` is regular. -/
theorem isRegular_B3 : IsRegularSet B₃ := isRegular_B2

/-- `B₂` (and hence `B₀`, `B₁`, `B₃`) is sort-preserving. -/
theorem isSortPreserving_B2 : IsSortPreservingSet B₂ := by
  rw [isSortPreservingSet_iff]
  intro eq heq
  rcases heq with rfl | rfl <;>
    exact Equation.isSortPreserving_mk (fun _ _ _ => by simp [eqComm, eqAssoc])

/-- `B₀` is sort-preserving. -/
theorem isSortPreserving_B0 : IsSortPreservingSet B₀ :=
  isSortPreserving_B2.mono (Set.empty_subset _)
/-- `B₁` is sort-preserving. -/
theorem isSortPreserving_B1 : IsSortPreservingSet B₁ :=
  isSortPreserving_B2.mono B1_subset_B2
/-- `B₃` is sort-preserving. -/
theorem isSortPreserving_B3 : IsSortPreservingSet B₃ := isSortPreserving_B2

/-- `B₂` (and hence `B₀`, `B₁`, `B₃`) uses only top-sort variables. -/
theorem usesTopSortVars_B2 : UsesTopSortVarsSet B₂ := by
  rw [usesTopSortVarsSet_iff]
  intro eq heq
  rcases heq with rfl | rfl <;>
    exact Equation.usesTopSortVars_mk (by simp [eqComm, eqAssoc]) (by simp [eqComm, eqAssoc])

/-- `B₀` uses only top-sort variables. -/
theorem usesTopSortVars_B0 : UsesTopSortVarsSet B₀ :=
  usesTopSortVars_B2.mono (Set.empty_subset _)
/-- `B₁` uses only top-sort variables. -/
theorem usesTopSortVars_B1 : UsesTopSortVarsSet B₁ :=
  usesTopSortVars_B2.mono B1_subset_B2
/-- `B₃` uses only top-sort variables. -/
theorem usesTopSortVars_B3 : UsesTopSortVarsSet B₃ := usesTopSortVars_B2

/-- Every rule in `Δ₃Repair` (and hence in `Δ₀`, `Δ₁`, `Δ₂`, `Δ₃`) is a valid rewrite rule. -/
theorem isValidRuleSet_Δ3Repair : IsValidRuleSet Δ₃Repair := by
  rw [isValidRuleSet_iff]
  intro eq heq
  rcases heq with (((((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl))) | rfl) <;>
  refine Equation.isValidRule_mk
    (by simp [ruleDoubleNeg, ruleAnnihilation, ruleIdentity, ruleIdem0, ruleCompl,
      ruleDistrCompl, ruleAbsorption, ruleAbsorptionDual, ruleDistr, ruleDistrDual,
      ruleIdem1, ruleDistr1, ruleDistr2, ruleAbs2, ruleAbs2Dual, ruleNegComplDistr])
    ?_ ?_ <;>
  simp [ruleDoubleNeg, ruleAnnihilation, ruleIdentity, ruleIdem0, ruleCompl,
    ruleDistrCompl, ruleAbsorption, ruleAbsorptionDual, ruleDistr, ruleDistrDual,
    ruleIdem1, ruleDistr1, ruleDistr2, ruleAbs2, ruleAbs2Dual, ruleNegComplDistr,
    Finset.subset_iff]

/-- `Δ₃` is a valid rewrite rule set. -/
theorem isValidRuleSet_Δ3 : IsValidRuleSet Δ₃ :=
  isValidRuleSet_Δ3Repair.mono Δ3_subset_Δ3Repair
/-- `Δ₂` is a valid rewrite rule set. -/
theorem isValidRuleSet_Δ2 : IsValidRuleSet Δ₂ :=
  isValidRuleSet_Δ3.mono Δ2_subset_Δ3
/-- `Δ₁` is a valid rewrite rule set. -/
theorem isValidRuleSet_Δ1 : IsValidRuleSet Δ₁ :=
  isValidRuleSet_Δ2.mono Δ1_subset_Δ2
/-- `Δ₀` is a valid rewrite rule set. -/
theorem isValidRuleSet_Δ0 : IsValidRuleSet Δ₀ :=
  isValidRuleSet_Δ1.mono Δ0_subset_Δ1

/-- Every rule in `Δ₃Repair` (and hence `Δ₀..Δ₃`) is sort-decreasing. -/
theorem isSortDecreasing_Δ3Repair : IsSortDecreasingSet Δ₃Repair := by
  rw [isSortDecreasingSet_iff]
  intro eq heq
  refine Equation.isSortDecreasing_mk (fun β γ σ s hs => ?_)
  rcases heq with (((((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl))) | rfl)
  · cases s with
    | bit =>
      rw [Term.hasSort_bit_iff] at hs ⊢
      simpa [ruleDoubleNeg] using hs
    | circuit => exact Term.hasSort_circuit _
  all_goals
    cases s with
    | bit =>
      rw [Term.hasSort_bit_iff] at hs
      simp [ruleAnnihilation, ruleIdentity, ruleIdem0, ruleCompl, ruleDistrCompl,
        ruleAbsorption, ruleAbsorptionDual, ruleDistr, ruleDistrDual, ruleIdem1,
        ruleDistr1, ruleDistr2, ruleAbs2, ruleAbs2Dual, ruleNegComplDistr] at hs
    | circuit => exact Term.hasSort_circuit _

/-- `Δ₃` is sort-decreasing. -/
theorem isSortDecreasing_Δ3 : IsSortDecreasingSet Δ₃ :=
  isSortDecreasing_Δ3Repair.mono Δ3_subset_Δ3Repair
/-- `Δ₂` is sort-decreasing. -/
theorem isSortDecreasing_Δ2 : IsSortDecreasingSet Δ₂ :=
  isSortDecreasing_Δ3.mono Δ2_subset_Δ3
/-- `Δ₁` is sort-decreasing. -/
theorem isSortDecreasing_Δ1 : IsSortDecreasingSet Δ₁ :=
  isSortDecreasing_Δ2.mono Δ1_subset_Δ2
/-- `Δ₀` is sort-decreasing. -/
theorem isSortDecreasing_Δ0 : IsSortDecreasingSet Δ₀ :=
  isSortDecreasing_Δ1.mono Δ0_subset_Δ1

/-! ### Logical Equivalence Preservation and Soundness (`main.tex:346`) -/

/-- Every equation in `B₂` preserves logical equivalence. -/
theorem preservesLogEquiv_B2 : ∀ eq ∈ B₂, eq.PreservesLogEquiv := by
  intro eq heq
  refine Equation.preservesLogEquiv_of_evalFull (fun vb vc => ?_)
  rcases heq with rfl | rfl
  · simp [eqComm, Bool.or_comm]
  · simp [eqAssoc, Bool.or_assoc]

/-- Every equation in `B₀` preserves logical equivalence. -/
theorem preservesLogEquiv_B0 : ∀ eq ∈ B₀, eq.PreservesLogEquiv := fun _ h => False.elim h
/-- Every equation in `B₁` preserves logical equivalence. -/
theorem preservesLogEquiv_B1 : ∀ eq ∈ B₁, eq.PreservesLogEquiv :=
  fun eq h => preservesLogEquiv_B2 eq (B1_subset_B2 h)
/-- Every equation in `B₃` preserves logical equivalence. -/
theorem preservesLogEquiv_B3 : ∀ eq ∈ B₃, eq.PreservesLogEquiv := preservesLogEquiv_B2

/-- Every rewrite rule in `Δ₃Repair` (and hence in `Δ₀..Δ₃`) preserves logical equivalence. -/
theorem preservesLogEquiv_Δ3Repair : ∀ eq ∈ Δ₃Repair, eq.PreservesLogEquiv := by
  intro eq heq
  refine Equation.preservesLogEquiv_of_evalFull (fun vb vc => ?_)
  rcases heq with (((((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl))) | rfl)
  · simp [ruleDoubleNeg]
  · simp [ruleAnnihilation]
  · simp [ruleIdentity]
  · simp [ruleIdem0]
  · simp [ruleCompl]
  · simp only [ruleDistrCompl, Term.evalFull_or, Term.evalFull_not, Term.evalFull_bvar]
    cases vb 0 <;> cases vb 1 <;> rfl
  · simp only [ruleAbsorption, Term.evalFull_or, Term.evalFull_not, Term.evalFull_bvar]
    cases vb 0 <;> cases vb 1 <;> rfl
  · simp only [ruleAbsorptionDual, Term.evalFull_or, Term.evalFull_not, Term.evalFull_bvar]
    cases vb 0 <;> cases vb 1 <;> rfl
  · simp only [ruleDistr, Term.evalFull_or, Term.evalFull_not, Term.evalFull_bvar]
    cases vb 0 <;> cases vb 1 <;> cases vb 2 <;> rfl
  · simp only [ruleDistrDual, Term.evalFull_or, Term.evalFull_not, Term.evalFull_bvar]
    cases vb 0 <;> cases vb 1 <;> cases vb 2 <;> rfl
  · simp only [ruleIdem1, Term.evalFull_or, Term.evalFull_not, Term.evalFull_bvar]
    cases vb 0 <;> cases vb 1 <;> rfl
  · simp only [ruleDistr1, Term.evalFull_or, Term.evalFull_not, Term.evalFull_bvar]
    cases vb 0 <;> cases vb 1 <;> rfl
  · simp only [ruleDistr2, Term.evalFull_or, Term.evalFull_not, Term.evalFull_bvar]
    cases vb 0 <;> cases vb 1 <;> cases vb 2 <;> rfl
  · simp only [ruleAbs2, Term.evalFull_or, Term.evalFull_not, Term.evalFull_bvar]
    cases vb 0 <;> cases vb 1 <;> cases vb 2 <;> rfl
  · simp only [ruleAbs2Dual, Term.evalFull_or, Term.evalFull_not, Term.evalFull_bvar]
    cases vb 0 <;> cases vb 1 <;> cases vb 2 <;> rfl
  · simp only [ruleNegComplDistr, Term.evalFull_or, Term.evalFull_not, Term.evalFull_bvar]
    cases vb 0 <;> cases vb 1 <;> cases vb 2 <;> rfl

/-- Every rule in `Δ₀` preserves logical equivalence. -/
theorem preservesLogEquiv_Δ0 : ∀ eq ∈ Δ₀, eq.PreservesLogEquiv :=
  fun eq h => preservesLogEquiv_Δ3Repair eq (Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Δ1_subset_Δ2
    (Δ0_subset_Δ1 h))))
/-- Every rule in `Δ₁` preserves logical equivalence. -/
theorem preservesLogEquiv_Δ1 : ∀ eq ∈ Δ₁, eq.PreservesLogEquiv :=
  fun eq h => preservesLogEquiv_Δ3Repair eq (Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Δ1_subset_Δ2 h)))
/-- Every rule in `Δ₂` preserves logical equivalence. -/
theorem preservesLogEquiv_Δ2 : ∀ eq ∈ Δ₂, eq.PreservesLogEquiv :=
  fun eq h => preservesLogEquiv_Δ3Repair eq (Δ3_subset_Δ3Repair (Δ2_subset_Δ3 h))
/-- Every rule in `Δ₃` preserves logical equivalence. -/
theorem preservesLogEquiv_Δ3 : ∀ eq ∈ Δ₃, eq.PreservesLogEquiv :=
  fun eq h => preservesLogEquiv_Δ3Repair eq (Δ3_subset_Δ3Repair h)

/-- Soundness of `(Σ, B₀, Δ₀)` on `L_0` (and in fact on all circuits). -/
theorem sound_E0 {β : Type u} (L : Set (BitCircuit β)) : IsSoundOn B₀ Δ₀ L :=
  isSoundOn_of_preservesLogEquiv preservesLogEquiv_B0 preservesLogEquiv_Δ0

/-- Soundness of `(Σ, B₁, Δ₁)` on any language `L`. -/
theorem sound_E1 {β : Type u} (L : Set (BitCircuit β)) : IsSoundOn B₁ Δ₁ L :=
  isSoundOn_of_preservesLogEquiv preservesLogEquiv_B1 preservesLogEquiv_Δ1

/-- Soundness of `(Σ, B₂, Δ₂)` on any language `L`. -/
theorem sound_E2 {β : Type u} (L : Set (BitCircuit β)) : IsSoundOn B₂ Δ₂ L :=
  isSoundOn_of_preservesLogEquiv preservesLogEquiv_B2 preservesLogEquiv_Δ2

/-- Soundness of `(Σ, B₃, Δ₃)` on any language `L`. -/
theorem sound_E3 {β : Type u} (L : Set (BitCircuit β)) : IsSoundOn B₃ Δ₃ L :=
  isSoundOn_of_preservesLogEquiv preservesLogEquiv_B3 preservesLogEquiv_Δ3

/-- Soundness of `(Σ, B₃, Δ₃Repair)` on any language `L`. -/
theorem sound_E3Repair {β : Type u} (L : Set (BitCircuit β)) : IsSoundOn B₃ Δ₃Repair L :=
  isSoundOn_of_preservesLogEquiv preservesLogEquiv_B3 preservesLogEquiv_Δ3Repair

/-! ### `B`-Termination via AC-Invariant Lexicographic Measure -/

namespace Term

variable {β : Type u} {γ : Type v}

/-- AC-invariant weight function for proving `B₂`-termination of `Δ₀..Δ₃` and `Δ₃Repair`:
every term of sort `bit` has weight `1`, circuit variables have weight `2`, disjunction
sums weights, and negation doubles the weight of non-bit circuits. -/
def weight : Term β γ → ℕ
  | .top => 1
  | .bvar _ => 1
  | .cvar _ => 2
  | .not t => if t.isBit then 1 else 2 * t.weight
  | .or t₁ t₂ => t₁.weight + t₂.weight

@[simp] theorem weight_top : (Term.top : Term β γ).weight = 1 := by rfl
@[simp] theorem weight_bvar (b : β) : (Term.bvar b : Term β γ).weight = 1 := by rfl
@[simp] theorem weight_cvar (c : γ) : (Term.cvar c : Term β γ).weight = 2 := by rfl
@[simp] theorem weight_or (t₁ t₂ : Term β γ) :
    (Term.or t₁ t₂).weight = t₁.weight + t₂.weight := by rfl

/-- Every term of sort `bit` has `weight = 1`. -/
theorem weight_of_bit {t : Term β γ} (h : t.leastSort = .bit) : t.weight = 1 := by
  induction t with
  | top | bvar _ => rfl
  | cvar _ => simp at h
  | not t _ =>
    rw [Term.leastSort_not] at h
    have hb : t.isBit = true := (Term.isBit_eq_true_iff t).mpr h
    simp [weight, hb]
  | or _ _ _ _ => simp at h

/-- Every non-bit term has `weight ≥ 2`. -/
theorem two_le_weight_of_circuit {t : Term β γ} (h : t.leastSort = .circuit) : 2 ≤ t.weight := by
  induction t with
  | top | bvar _ => simp at h
  | cvar _ => rw [weight_cvar]
  | not t ih =>
    rw [Term.leastSort_not] at h
    have hb : t.isBit = false := (Term.isBit_eq_false_iff t).mpr h
    have h2 := ih h
    simp only [weight, hb, Bool.false_eq_true, ↓reduceIte]
    omega
  | or t₁ t₂ _ _ =>
    have hpos : ∀ s : Term β γ, 1 ≤ s.weight := by
      intro s
      induction s with
      | top | bvar _ => simp
      | cvar _ => simp
      | not s ihs =>
        cases hs : s.isBit <;> simp only [weight, hs, Bool.false_eq_true, ↓reduceIte] <;> omega
      | or a b iha ihb => simp only [weight_or]; omega
    have h1 := hpos t₁
    have h2 := hpos t₂
    simp only [weight_or]
    omega

/-- Every term has `weight ≥ 1`. -/
theorem one_le_weight (t : Term β γ) : 1 ≤ t.weight := by
  cases h : t.leastSort
  · rw [weight_of_bit h]
  · have := two_le_weight_of_circuit h; omega

/-- `weight = 1` iff `leastSort = .bit`. -/
theorem weight_eq_one_iff (t : Term β γ) : t.weight = 1 ↔ t.leastSort = .bit := by
  cases h : t.leastSort
  · simp [weight_of_bit h]
  · have := two_le_weight_of_circuit h
    simp; omega

end Term

/-- AC-equivalence (`B₂`) preserves `leastSort`. -/
theorem leastSort_of_congrEquiv_B2 {β : Type u} {γ : Type v} {t₁ t₂ : Term β γ}
    (h : CongrEquiv B₂ t₁ t₂) : t₁.leastSort = t₂.leastSort := by
  induction h with
  | rule heq σ =>
    rcases heq with rfl | rfl <;> simp [eqComm, eqAssoc]
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | not _ ih => simpa using ih
  | or _ _ _ _ => simp

private theorem isBit_eq_of_leastSort_eq {β : Type u} {γ : Type v} {t₁ t₂ : Term β γ}
    (h : t₁.leastSort = t₂.leastSort) : t₁.isBit = t₂.isBit := by
  cases hs : t₁.leastSort
  · rw [(Term.isBit_eq_true_iff _).mpr hs, (Term.isBit_eq_true_iff _).mpr (h ▸ hs)]
  · rw [(Term.isBit_eq_false_iff _).mpr hs, (Term.isBit_eq_false_iff _).mpr (h ▸ hs)]

/-- AC-equivalence (`B₂`) preserves `Term.weight`. -/
theorem weight_of_congrEquiv_B2 {β : Type u} {γ : Type v} {t₁ t₂ : Term β γ}
    (h : CongrEquiv B₂ t₁ t₂) : t₁.weight = t₂.weight := by
  induction h with
  | rule heq σ =>
    rcases heq with rfl | rfl
    · simp [eqComm, Nat.add_comm]
    · simp [eqAssoc, Nat.add_assoc]
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | not h' ih =>
    have hb := isBit_eq_of_leastSort_eq (leastSort_of_congrEquiv_B2 h')
    simp only [Term.weight, hb, ih]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- AC-equivalence (`B₂`) preserves `Term.notCount`. -/
theorem notCount_of_congrEquiv_B2 {β : Type u} {γ : Type v} {t₁ t₂ : Term β γ}
    (h : CongrEquiv B₂ t₁ t₂) : t₁.notCount = t₂.notCount := by
  induction h with
  | rule heq σ =>
    rcases heq with rfl | rfl
    · simp [eqComm, Nat.add_comm]
    · simp [eqAssoc, Nat.add_assoc]
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | not _ ih => simp [ih]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- AC-equivalence (`B₂`) preserves circuit `size`. -/
theorem size_of_congrEquiv_B2 {β : Type u} {γ : Type v} {t₁ t₂ : Term β γ}
    (h : CongrEquiv B₂ t₁ t₂) : t₁.size = t₂.size := by
  induction h with
  | rule heq σ =>
    rcases heq with rfl | rfl
    · simp [eqComm, Nat.add_comm]
    · simp [eqAssoc]; omega
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | not _ ih => simpa using ih
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

private def termMeasure {β : Type u} {γ : Type v} (t : Term β γ) : ℕ ×ₗ ℕ :=
  toLex (t.weight, t.notCount)

private theorem weight_not_of_bit {β : Type u} {γ : Type v} {t : Term β γ}
    (h : t.leastSort = .bit) : (Term.not t).weight = 1 :=
  Term.weight_of_bit (by simpa using h)

private theorem weight_not_of_circuit {β : Type u} {γ : Type v} {t : Term β γ}
    (h : t.leastSort = .circuit) : (Term.not t).weight = 2 * t.weight := by
  have hb : t.isBit = false := (Term.isBit_eq_false_iff t).mpr h
  simp [Term.weight, hb]

private theorem step_Δ3Repair_measure_lt {β : Type u} {γ : Type v} {t₁ t₂ : Term β γ}
    (h : Step Δ₃Repair t₁ t₂) :
    t₂.weight < t₁.weight ∨
      (t₂.weight = t₁.weight ∧ t₂.leastSort = t₁.leastSort ∧ t₂.notCount < t₁.notCount) := by
  induction h with
  | rule heq σ =>
    have hb0 : (σ.bit 0).weight = 1 := Term.weight_of_bit (σ.bit_sort 0)
    have hb1 : (σ.bit 1).weight = 1 := Term.weight_of_bit (σ.bit_sort 1)
    have hb2 : (σ.bit 2).weight = 1 := Term.weight_of_bit (σ.bit_sort 2)
    have hnb0 : (Term.not (σ.bit 0)).weight = 1 := weight_not_of_bit (σ.bit_sort 0)
    have hnb1 : (Term.not (σ.bit 1)).weight = 1 := weight_not_of_bit (σ.bit_sort 1)
    have hnb2 : (Term.not (σ.bit 2)).weight = 1 := weight_not_of_bit (σ.bit_sort 2)
    have hc0 : 1 ≤ (σ.circ 0).weight := Term.one_le_weight (σ.circ 0)
    rcases heq with (((((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl))) | rfl)
    · -- ruleDoubleNeg
      cases hsort : (σ.circ 0).leastSort with
      | bit =>
        right
        have h1 : (σ.circ 0).weight = 1 := Term.weight_of_bit hsort
        have h2 : (Term.not (Term.not (σ.circ 0))).weight = 1 :=
          weight_not_of_bit (by simpa using hsort)
        refine ⟨?_, ?_, ?_⟩
        · simp [ruleDoubleNeg, h1, h2]
        · simp [ruleDoubleNeg]
        · simp [ruleDoubleNeg]; omega
      | circuit =>
        left
        have h2 := Term.two_le_weight_of_circuit hsort
        have hn1 : (Term.not (σ.circ 0)).weight = 2 * (σ.circ 0).weight :=
          weight_not_of_circuit hsort
        have hn2 : (Term.not (Term.not (σ.circ 0))).weight =
            2 * (Term.not (σ.circ 0)).weight :=
          weight_not_of_circuit (by simpa using hsort)
        simp only [ruleDoubleNeg, Subst.apply_not, Subst.apply_cvar, hn2, hn1]
        omega
    · -- ruleAnnihilation
      left; simp [ruleAnnihilation]; omega
    · -- ruleIdentity
      left; simp [ruleIdentity, Term.weight]
    · -- ruleIdem0
      left; simp [ruleIdem0, hb0]
    · -- ruleCompl
      left; simp [ruleCompl, hb0, hnb0]
    · -- ruleDistrCompl
      left
      simp [ruleDistrCompl, weight_not_of_circuit, hb0, hb1, hnb1]
    · -- ruleAbsorption
      left
      simp [ruleAbsorption, weight_not_of_circuit, hb0, hb1, hnb0]
    · -- ruleAbsorptionDual
      left
      simp [ruleAbsorptionDual, weight_not_of_circuit, hb0, hb1, hnb0]
    · -- ruleDistr
      left
      simp [ruleDistr, weight_not_of_circuit, hb0, hb1, hb2, hnb1, hnb2]
    · -- ruleDistrDual
      left
      simp [ruleDistrDual, weight_not_of_circuit, hb0, hb1, hb2, hnb1, hnb2]
    · -- ruleIdem1
      left
      simp [ruleIdem1, weight_not_of_circuit, hb0, hb1]
    · -- ruleDistr1
      left
      simp [ruleDistr1, weight_not_of_circuit, hb0, hb1, hnb0, hnb1]
    · -- ruleDistr2
      left
      simp [ruleDistr2, weight_not_of_circuit, hb0, hb1, hb2]
    · -- ruleAbs2
      left
      simp [ruleAbs2, weight_not_of_circuit, hb0, hb1, hb2, hnb0]
    · -- ruleAbs2Dual
      left
      simp [ruleAbs2Dual, weight_not_of_circuit, hb0, hb1, hb2, hnb0]
    · -- ruleNegComplDistr
      left
      simp [ruleNegComplDistr, weight_not_of_circuit, hb0, hb1, hb2, hnb0, hnb1, hnb2]
  | @not a b _ ih =>
    rcases ih with hlt | ⟨heq, hs, hnc⟩
    · left
      have h1 : 1 ≤ b.weight := Term.one_le_weight b
      have hc : a.leastSort = SortSym.circuit := by
        cases hs : a.leastSort
        · rw [Term.weight_of_bit hs] at hlt; omega
        · rfl
      rw [weight_not_of_circuit hc]
      cases hs2 : b.leastSort
      · rw [weight_not_of_bit hs2]; omega
      · rw [weight_not_of_circuit hs2]; omega
    · right
      have hb := isBit_eq_of_leastSort_eq hs
      refine ⟨by simp [Term.weight, hb, heq], by simpa using hs, by simp; omega⟩
  | orLeft _ ih =>
    rcases ih with hlt | ⟨heq, _, hnc⟩
    · left; simp only [Term.weight_or]; omega
    · right; exact ⟨by simp [heq], by simp, by simp; omega⟩
  | orRight _ ih =>
    rcases ih with hlt | ⟨heq, _, hnc⟩
    · left; simp only [Term.weight_or]; omega
    · right; exact ⟨by simp [heq], by simp, by simp; omega⟩

private theorem stepMod_Δ3Repair_measure_lt {β : Type u} {γ : Type v} {t₁ t₂ : Term β γ}
    (h : StepMod B₃ Δ₃Repair t₁ t₂) :
    termMeasure t₂ < termMeasure t₁ := by
  rcases (StepMod.exists_iff.mp h) with ⟨u, v, h₁u, huv, hv₂⟩
  have hw₁ : t₁.weight = u.weight := weight_of_congrEquiv_B2 h₁u
  have hw₂ : v.weight = t₂.weight := weight_of_congrEquiv_B2 hv₂
  have hn₁ : t₁.notCount = u.notCount := notCount_of_congrEquiv_B2 h₁u
  have hn₂ : v.notCount = t₂.notCount := notCount_of_congrEquiv_B2 hv₂
  rcases step_Δ3Repair_measure_lt huv with hlt | ⟨heq, _, hnc⟩
  · exact Prod.Lex.left _ _ (by omega)
  · have hw : t₂.weight = t₁.weight := by omega
    change Prod.Lex (· < ·) (· < ·) (t₂.weight, t₂.notCount) (t₁.weight, t₁.notCount)
    rw [hw]
    exact Prod.Lex.right t₁.weight (by omega)

/-- `(Σ, B₃, Δ₃Repair)` is `B₃`-terminating on the entire order-sorted term algebra `Term β γ`. -/
theorem terminating_E3Repair {β : Type u} {γ : Type v} :
    Relation.Terminating (StepMod (β := β) (γ := γ) B₃ Δ₃Repair) := by
  have hwf : WellFounded (fun a b : Term β γ => termMeasure a < termMeasure b) :=
    InvImage.wf termMeasure wellFounded_lt
  exact Subrelation.wf (fun h => stepMod_Δ3Repair_measure_lt h) hwf

/-- `(Σ, B₃, Δ₃)` is `B₃`-terminating on `Term β γ`. -/
theorem terminating_E3 {β : Type u} {γ : Type v} :
    Relation.Terminating (StepMod (β := β) (γ := γ) B₃ Δ₃) :=
  Relation.Terminating.of_le terminating_E3Repair
    (fun _ _ h => h.mono subset_rfl Δ3_subset_Δ3Repair)

/-- `(Σ, B₂, Δ₂)` is `B₂`-terminating on `Term β γ`. -/
theorem terminating_E2 {β : Type u} {γ : Type v} :
    Relation.Terminating (StepMod (β := β) (γ := γ) B₂ Δ₂) :=
  Relation.Terminating.of_le terminating_E3
    (fun _ _ h => h.mono B2_subset_B3 Δ2_subset_Δ3)

/-- `(Σ, B₁, Δ₁)` is `B₁`-terminating on `Term β γ`. -/
theorem terminating_E1 {β : Type u} {γ : Type v} :
    Relation.Terminating (StepMod (β := β) (γ := γ) B₁ Δ₁) :=
  Relation.Terminating.of_le terminating_E2
    (fun _ _ h => h.mono B1_subset_B2 Δ1_subset_Δ2)

/-- `(Σ, B₀, Δ₀)` is `B₀`-terminating on `Term β γ`. -/
theorem terminating_E0 {β : Type u} {γ : Type v} :
    Relation.Terminating (StepMod (β := β) (γ := γ) B₀ Δ₀) :=
  Relation.Terminating.of_le terminating_E1
    (fun _ _ h => h.mono B0_subset_B1 Δ0_subset_Δ1)

end Papers.arxiv_2507_21731

end
