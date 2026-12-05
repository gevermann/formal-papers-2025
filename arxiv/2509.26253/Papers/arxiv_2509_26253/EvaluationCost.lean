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

public import Papers.arxiv_2509_26253.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brute-Force Constraint Evaluation Cost Analysis (§5.3)

This module formalizes the analytical brute-force constraint evaluation model from Section 5.3
(`main.tex` line 819 and Table 2, lines 789–811) of Willemsen, van Nieuwpoort, and
van Werkhoven (`arXiv:2509.26253`), together with a formal verification and repair of the
evaluation-count formula stated on line 819.

## Main definitions

- `evalsUnderOrder`: exact number of sequential constraint checks executed for a failure set
  `F : Finset (Fin m)` under constraint ordering `π : Equiv.Perm (Fin m)`.
- `failedConstraints`, `invalidSpace`, `totalBruteForceEvals`: failure sets, invalid subspace
  `S_i`, and total brute-force evaluations across `P`.
- `bestCaseEvalCount`, `worstCaseEvalCount`, `correctedMidpointEvalFormula`,
  `paperAvgEvalFormula`: exact best-case, worst-case, corrected midpoint, and source-paper
  (`main.tex`:819) formulas.

## Main results

- `sum_evalsUnderOrder_mul_eq`, `avg_evalsUnderOrder_eq_of_nonempty`: over all `m!` constraint
  orderings `π : Equiv.Perm (Fin m)`, the exact average evaluation count for a configuration
  violating `k ≥ 1` constraints is `(m + 1) / (k + 1)` (and `m` when `k = 0`).
- `avg_totalBruteForceEvals_eq`: exact expected brute-force evaluation count across
  `P.cartesianSpace` over uniformly random constraint orderings, plus exact reduction to
  `correctedMidpointEvalFormula` when every invalid configuration violates one constraint.
- `midpoint_best_worst_eq_corrected`: the average of best-case and worst-case evaluations is
  `(|S_i| + |S_i| · |S_c|) / 2 + |S_v| · |S_c|`.
- `paperAvgEvalFormula_lt_corrected`, `dedispersion_paperFormula_lt_bestCase`,
  `paperAvgEvalFormula_lt_every_ordering_witness`: formalization-note counterexamples showing
  that `(|S_i| + |S_i| · |S_c|) / 2 + |S_v|` (`main.tex`:819) omits the factor `|S_c|` on
  `|S_v|`, producing values strictly below even the best-case minimum on Table 2's Dedispersion
  parameters (`33414 < 44532`) and on concrete `AutoTuningCSP` instances under every ordering.
-/

public section

namespace Papers.arxiv_2509_26253

open Cslib.Logic.PL

section SingleConfigCost

/-- Number of sequential constraint evaluations performed under constraint ordering
`π : Equiv.Perm (Fin m)` for a configuration violating the constraints in `F : Finset (Fin m)`:
evaluates `π 0, π 1, …` until the first failing constraint (inclusive), or all `m` constraints
if `F` is empty (`main.tex` §5.3, line 819). -/
def evalsUnderOrder {m : ℕ} (π : Equiv.Perm (Fin m)) (F : Finset (Fin m)) : ℕ :=
  if h : ∃ j : Fin m, π j ∈ F then
    ((Finset.univ.filter (fun j : Fin m ↦ π j ∈ F)).min'
      (by
        rcases h with ⟨j, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)).val + 1
  else
    m

/-- A valid configuration (`F = ∅`) evaluates all `m` constraints under every ordering `π`. -/
@[simp]
theorem evalsUnderOrder_empty {m : ℕ} (π : Equiv.Perm (Fin m)) :
    evalsUnderOrder π ∅ = m := by
  simp [evalsUnderOrder]

/-- An invalid configuration (`F.Nonempty`) evaluates at least `1` and at most `m` constraints
under every ordering `π`. -/
theorem evalsUnderOrder_bounds {m : ℕ} (π : Equiv.Perm (Fin m)) {F : Finset (Fin m)}
    (hF : F.Nonempty) :
    1 ≤ evalsUnderOrder π F ∧ evalsUnderOrder π F ≤ m := by
  rcases hF with ⟨c, hc⟩
  have hex : ∃ j : Fin m, π j ∈ F := ⟨π.symm c, by simpa using hc⟩
  simp only [evalsUnderOrder, hex, ↓reduceDIte]
  set j₀ : Fin m := (Finset.univ.filter (fun j : Fin m ↦ π j ∈ F)).min' _
  exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt j₀.isLt⟩

/-- Indicator characterization of `evalsUnderOrder` for a nonempty failure set `F`:
it equals `1` plus the number of passing constraints `c ∉ F` appearing before every failing
constraint in `F` under `π`. -/
theorem evalsUnderOrder_eq_one_add_card {m : ℕ} (π : Equiv.Perm (Fin m)) {F : Finset (Fin m)}
    (hF : F.Nonempty) :
    evalsUnderOrder π F =
      1 + ((Finset.univ \ F).filter (fun c ↦ ∀ f ∈ F, π.symm c < π.symm f)).card := by
  rcases hF with ⟨c₀, hc₀⟩
  have hex : ∃ j : Fin m, π j ∈ F := ⟨π.symm c₀, by simpa using hc₀⟩
  simp only [evalsUnderOrder, hex, ↓reduceDIte]
  set s := Finset.univ.filter (fun j : Fin m ↦ π j ∈ F)
  have hs : s.Nonempty := ⟨π.symm c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hc₀⟩⟩
  set j₀ : Fin m := s.min' hs
  have hcard :
      ((Finset.univ \ F).filter (fun c ↦ ∀ f ∈ F, π.symm c < π.symm f)).card = j₀.val := by
    have hbij :
        ((Finset.univ \ F).filter (fun c ↦ ∀ f ∈ F, π.symm c < π.symm f)).card =
          (Finset.univ.filter (fun j : Fin m ↦ j < j₀)).card := by
      refine Finset.card_bij (fun c _ ↦ π.symm c) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hc ⊢
        have hj₀mem : π j₀ ∈ F := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
        simpa using hc.2 (π j₀) hj₀mem
      · intro c₁ _ c₂ _ hEq
        exact π.symm.injective hEq
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨π j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro hmem
          have hle : j₀ ≤ j :=
            Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
          exact not_lt_of_ge hle hj
        · intro f hf
          have hle : j₀ ≤ π.symm f :=
            Finset.min'_le s (π.symm f)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hf⟩)
          simpa using lt_of_lt_of_le hj hle
    rw [hbij]
    have hltCard :
        (Finset.univ.filter (fun j : Fin m ↦ j < j₀)).card = (Finset.range j₀.val).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ hEq
        exact Fin.ext hEq
      · intro k hk
        have hklt : k < j₀.val := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_trans hklt j₀.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
    rw [hltCard, Finset.card_range]
  omega

/-- Symmetry lemma: for any `c ∉ F`, the fraction of permutations `π : Equiv.Perm (Fin m)` in
which `π c` precedes every `π f` (`f ∈ F`) is `1 / (F.card + 1)`. -/
theorem card_perm_precedes_mul {m : ℕ} {F : Finset (Fin m)} {c : Fin m} (hc : c ∉ F) :
    (F.card + 1) *
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ ∀ f ∈ F, π c < π f)).card =
      Nat.factorial m := by
  let S : Finset (Fin m) := insert c F
  let firstAt (a : Fin m) : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ ∀ b ∈ S, b ≠ a → π a < π b)
  have hAc : firstAt c =
      Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ ∀ f ∈ F, π c < π f) := by
    ext π
    simp only [firstAt, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h f hf
      exact h f (Or.inr hf) (fun hEq ↦ hc (hEq ▸ hf))
    · intro h b hb hne
      rcases hb with rfl | hf
      · exact absurd rfl hne
      · exact h b hf
  have hCardEq : ∀ a ∈ S, (firstAt a).card = (firstAt c).card := by
    intro a ha
    refine Finset.card_bij (fun π _ ↦ π * Equiv.swap a c) ?_ ?_ ?_
    · intro π hπ
      simp only [firstAt, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro b hb hbc
      have hswap_mem : Equiv.swap a c b ∈ S := by
        by_cases hba : b = a
        · subst hba
          simp [S]
        · rw [Equiv.swap_apply_of_ne_of_ne hba hbc]
          exact hb
      have hswap_ne : Equiv.swap a c b ≠ a := by
        intro hEq
        have hEq' : b = c := by
          have := congrArg (Equiv.swap a c) hEq
          simpa using this
        exact hbc hEq'
      simpa [Equiv.Perm.mul_apply] using hπ (Equiv.swap a c b) hswap_mem hswap_ne
    · intro π₁ _ π₂ _ hEq
      exact mul_right_cancel hEq
    · intro π hπ
      refine ⟨π * Equiv.swap a c, ?_, by simp [mul_assoc]⟩
      simp only [firstAt, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro b hb hba
      have hswap_mem : Equiv.swap a c b ∈ S := by
        by_cases hbc : b = c
        · subst hbc
          simpa using ha
        · rw [Equiv.swap_apply_of_ne_of_ne hba hbc]
          exact hb
      have hswap_ne : Equiv.swap a c b ≠ c := by
        intro hEq
        have hEq' : b = a := by
          have := congrArg (Equiv.swap a c) hEq
          simpa using this
        exact hba hEq'
      simpa [Equiv.Perm.mul_apply] using hπ (Equiv.swap a c b) hswap_mem hswap_ne
  have hDisj : (S : Set (Fin m)).PairwiseDisjoint firstAt := by
    intro a₁ ha₁ a₂ ha₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    simp only [firstAt, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hlt1 : π a₁ < π a₂ := h₁ a₂ ha₂ hne.symm
    have hlt2 : π a₂ < π a₁ := h₂ a₁ ha₁ hne
    exact lt_asymm hlt1 hlt2
  have hUnion : S.biUnion firstAt = Finset.univ := by
    ext π
    simp only [Finset.mem_biUnion, firstAt, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hS : S.Nonempty := ⟨c, Finset.mem_insert_self c F⟩
    have hImg : (S.image π).Nonempty := hS.image π
    have hminMem : (S.image π).min' hImg ∈ S.image π := Finset.min'_mem _ hImg
    rcases Finset.mem_image.mp hminMem with ⟨a, ha, hπa⟩
    refine ⟨a, ha, fun b hb hba ↦ ?_⟩
    have hle : π a ≤ π b := by
      rw [hπa]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem π hb)
    exact lt_of_le_of_ne hle (fun hEq ↦ hba (π.injective hEq).symm)
  have hTotal : (S.biUnion firstAt).card = Nat.factorial m := by
    rw [hUnion, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Finset.card_biUnion hDisj, Finset.sum_congr rfl hCardEq, Finset.sum_const, smul_eq_mul,
    Finset.card_insert_of_notMem hc, hAc] at hTotal
  exact hTotal

/-- Exact integer sum of `evalsUnderOrder π F` over all `m!` permutations `π : Equiv.Perm (Fin m)`
for a nonempty failure set `F`: `(F.card + 1) * ∑ π, evalsUnderOrder π F = (m + 1) * m!`. -/
theorem sum_evalsUnderOrder_mul_eq {m : ℕ} {F : Finset (Fin m)} (hF : F.Nonempty) :
    (F.card + 1) * (∑ π : Equiv.Perm (Fin m), evalsUnderOrder π F) =
      (m + 1) * Nat.factorial m := by
  have hRewrite :
      ∑ π : Equiv.Perm (Fin m), evalsUnderOrder π F =
        Nat.factorial m +
          ∑ c ∈ Finset.univ \ F,
            (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ ∀ f ∈ F, π c < π f)).card := by
    calc
      ∑ π : Equiv.Perm (Fin m), evalsUnderOrder π F
        = ∑ π : Equiv.Perm (Fin m),
            (1 + ((Finset.univ \ F).filter (fun c ↦ ∀ f ∈ F, π.symm c < π.symm f)).card) := by
          refine Finset.sum_congr rfl fun π _ ↦ evalsUnderOrder_eq_one_add_card π hF
      _ = (∑ _π : Equiv.Perm (Fin m), 1) +
            ∑ π : Equiv.Perm (Fin m),
              ((Finset.univ \ F).filter (fun c ↦ ∀ f ∈ F, π.symm c < π.symm f)).card :=
          Finset.sum_add_distrib
      _ = Nat.factorial m +
            ∑ π : Equiv.Perm (Fin m),
              ((Finset.univ \ F).filter (fun c ↦ ∀ f ∈ F, π c < π f)).card := by
          congr 1
          · simp [Fintype.card_perm]
          · refine Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))
              (fun π : Equiv.Perm (Fin m) ↦
                ((Finset.univ \ F).filter (fun c ↦ ∀ f ∈ F, π c < π f)).card)
      _ = Nat.factorial m +
            ∑ c ∈ Finset.univ \ F,
              (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ ∀ f ∈ F, π c < π f)).card := by
          congr 1
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
  rw [hRewrite, Nat.mul_add, Finset.mul_sum]
  have hInner :
      ∑ c ∈ Finset.univ \ F,
        (F.card + 1) *
          (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ ∀ f ∈ F, π c < π f)).card =
      (m - F.card) * Nat.factorial m := by
    have hEq :
        ∑ c ∈ Finset.univ \ F,
          (F.card + 1) *
            (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ ∀ f ∈ F, π c < π f)).card =
        ∑ _c ∈ Finset.univ \ F, Nat.factorial m := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      exact card_perm_precedes_mul (Finset.mem_sdiff.mp hc).2
    rw [hEq, Finset.sum_const, smul_eq_mul, Finset.card_sdiff]
    simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hInner]
  have hle : F.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ F
  rw [← Nat.add_mul]
  congr 1
  omega

/-- Exact expected number of sequential constraint evaluations over a uniformly random ordering
`π : Equiv.Perm (Fin m)` for a configuration violating `k = F.card ≥ 1` constraints:
equals `(m + 1) / (k + 1)`. -/
theorem avg_evalsUnderOrder_eq_of_nonempty {m : ℕ} {F : Finset (Fin m)} (hF : F.Nonempty) :
    (∑ π : Equiv.Perm (Fin m), (evalsUnderOrder π F : ℚ)) / (Nat.factorial m : ℚ) =
      (m + 1 : ℚ) / (F.card + 1 : ℚ) := by
  have hNat := sum_evalsUnderOrder_mul_eq hF
  have hQ : ((F.card + 1 : ℕ) : ℚ) * (∑ π : Equiv.Perm (Fin m), (evalsUnderOrder π F : ℚ)) =
      ((m + 1 : ℕ) : ℚ) * (Nat.factorial m : ℚ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hNat
  have hFactPos : (Nat.factorial m : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  have hCardPos : (F.card + 1 : ℚ) ≠ 0 := by positivity
  push_cast at hQ
  field_simp [hFactPos, hCardPos]
  linarith

/-- Exact expected number of sequential constraint evaluations for a valid configuration
(`F = ∅`): equals `m`. -/
theorem avg_evalsUnderOrder_empty (m : ℕ) :
    (∑ π : Equiv.Perm (Fin m), (evalsUnderOrder π (∅ : Finset (Fin m)) : ℚ)) /
      (Nat.factorial m : ℚ) = (m : ℚ) := by
  have hFactPos : (Nat.factorial m : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  simp only [evalsUnderOrder_empty, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hFactPos]

end SingleConfigCost

/-! ### Total Brute-Force Evaluations Across an Auto-Tuning Search Space -/

section SearchSpaceCost

variable {Rel V D : Type*}

/-- Indices of constraints in `P.constraints` violated by assignment `σ`. -/
def failedConstraints (P : AutoTuningCSP Rel V D) (σ : V → D) :
    Finset (Fin P.constraints.length) :=
  Finset.univ.filter (fun i ↦ (P.constraints[i]).eval P.sem σ = false)

/-- A configuration satisfies all constraints iff its failure set is empty. -/
theorem failedConstraints_eq_empty_iff (P : AutoTuningCSP Rel V D) (σ : V → D) :
    failedConstraints P σ = ∅ ↔ P.constraints.eval P.sem σ = true := by
  simp only [failedConstraints, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
    Bool.not_eq_false, CSP.eval, List.all_eq_true]
  constructor
  · intro h c hc
    rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
    exact @h ⟨i, hi⟩
  · intro h i
    exact h _ (List.getElem_mem i.isLt)

section FiniteSpaceCost

variable [Fintype V] [DecidableEq V]

/-- The set `S_i` of invalid configurations in the unconstrained Cartesian product
(`main.tex` §5.3, line 819). -/
def invalidSpace (P : AutoTuningCSP Rel V D) : Finset (V → D) :=
  P.cartesianSpace.filter (fun σ ↦ P.constraints.eval P.sem σ = false)

/-- Membership characterization for `invalidSpace`. -/
theorem mem_invalidSpace {P : AutoTuningCSP Rel V D} {σ : V → D} :
    σ ∈ invalidSpace P ↔
      (∀ x, σ x ∈ P.dom x) ∧ P.constraints.eval P.sem σ = false := by
  simp only [invalidSpace, Finset.mem_filter, AutoTuningCSP.mem_cartesianSpace]

/-- Every invalid configuration in `invalidSpace P` violates at least one constraint. -/
theorem failedConstraints_nonempty_of_mem_invalidSpace (P : AutoTuningCSP Rel V D)
    {σ : V → D} (hσ : σ ∈ invalidSpace P) :
    (failedConstraints P σ).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hTrue := (failedConstraints_eq_empty_iff P σ).mp hemp
  have hFalse := (mem_invalidSpace.mp hσ).2
  rw [hTrue] at hFalse
  cases hFalse

/-- Every valid configuration in `P.validSpace` has empty failure set. -/
theorem failedConstraints_eq_empty_of_mem_validSpace (P : AutoTuningCSP Rel V D)
    {σ : V → D} (hσ : σ ∈ P.validSpace) :
    failedConstraints P σ = ∅ :=
  (failedConstraints_eq_empty_iff P σ).mpr
    (AutoTuningCSP.mem_validSpace_iff_isValid.mp hσ).eval_eq_true

/-- Cardinality partition: `|S| = |S_v| + |S_i|`. -/
theorem card_cartesianSpace_eq_valid_add_invalid (P : AutoTuningCSP Rel V D) :
    P.cartesianSpace.card = P.validSpace.card + (invalidSpace P).card := by
  have hValid : P.validSpace = P.cartesianSpace.filter
      (fun σ ↦ P.constraints.eval P.sem σ = true) := by
    ext σ
    simp only [AutoTuningCSP.mem_validSpace, Finset.mem_filter, AutoTuningCSP.mem_cartesianSpace]
  have hInv : invalidSpace P = P.cartesianSpace.filter
      (fun σ ↦ ¬ P.constraints.eval P.sem σ = true) := by
    ext σ
    simp only [invalidSpace, Finset.mem_filter, Bool.not_eq_true]
  rw [hValid, hInv]
  simpa using (Finset.sum_filter_add_sum_filter_not P.cartesianSpace
    (fun σ ↦ P.constraints.eval P.sem σ = true) (fun _ ↦ (1 : ℕ))).symm

/-- Total number of constraint evaluations performed by brute-force search over `P` under
constraint ordering `π : Equiv.Perm (Fin P.constraints.length)`. -/
def totalBruteForceEvals (P : AutoTuningCSP Rel V D)
    (π : Equiv.Perm (Fin P.constraints.length)) : ℕ :=
  ∑ σ ∈ P.cartesianSpace, evalsUnderOrder π (failedConstraints P σ)

/-- Split `totalBruteForceEvals` into invalid and valid contributions: every valid configuration
in `P.validSpace` evaluates all `|S_c|` constraints. -/
theorem totalBruteForceEvals_eq_invalid_add_valid (P : AutoTuningCSP Rel V D)
    (π : Equiv.Perm (Fin P.constraints.length)) :
    totalBruteForceEvals P π =
      (∑ σ ∈ invalidSpace P, evalsUnderOrder π (failedConstraints P σ)) +
        P.validSpace.card * P.constraints.length := by
  have hValid : P.validSpace = P.cartesianSpace.filter
      (fun σ ↦ P.constraints.eval P.sem σ = true) := by
    ext σ
    simp only [AutoTuningCSP.mem_validSpace, Finset.mem_filter, AutoTuningCSP.mem_cartesianSpace]
  have hInv : invalidSpace P = P.cartesianSpace.filter
      (fun σ ↦ ¬ P.constraints.eval P.sem σ = true) := by
    ext σ
    simp only [invalidSpace, Finset.mem_filter, Bool.not_eq_true]
  rw [totalBruteForceEvals,
    ← Finset.sum_filter_add_sum_filter_not P.cartesianSpace
      (fun σ ↦ P.constraints.eval P.sem σ = true),
    ← hValid, ← hInv, Nat.add_comm]
  congr 1
  have hVal :
      ∑ σ ∈ P.validSpace, evalsUnderOrder π (failedConstraints P σ) =
        ∑ _σ ∈ P.validSpace, P.constraints.length := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [failedConstraints_eq_empty_of_mem_validSpace P hσ, evalsUnderOrder_empty]
  rw [hVal, Finset.sum_const, smul_eq_mul]

/-- Exact best-case lower bound on brute-force evaluations: for every constraint ordering `π`,
brute-force search performs at least `|S_i| + |S_v| · |S_c|` constraint evaluations. -/
theorem bestCase_le_totalBruteForceEvals (P : AutoTuningCSP Rel V D)
    (π : Equiv.Perm (Fin P.constraints.length)) :
    (invalidSpace P).card + P.validSpace.card * P.constraints.length ≤
      totalBruteForceEvals P π := by
  rw [totalBruteForceEvals_eq_invalid_add_valid P π]
  refine Nat.add_le_add_right ?_ _
  calc
    (invalidSpace P).card = ∑ _σ ∈ invalidSpace P, 1 := by simp
    _ ≤ ∑ σ ∈ invalidSpace P, evalsUnderOrder π (failedConstraints P σ) :=
        Finset.sum_le_sum fun σ hσ ↦
          (evalsUnderOrder_bounds π (failedConstraints_nonempty_of_mem_invalidSpace P hσ)).1

/-- Exact worst-case upper bound on brute-force evaluations: for every constraint ordering `π`,
brute-force search performs at most `|S| · |S_c|` constraint evaluations. -/
theorem totalBruteForceEvals_le_worstCase (P : AutoTuningCSP Rel V D)
    (π : Equiv.Perm (Fin P.constraints.length)) :
    totalBruteForceEvals P π ≤ P.cartesianSpace.card * P.constraints.length := by
  rw [totalBruteForceEvals_eq_invalid_add_valid P π, card_cartesianSpace_eq_valid_add_invalid P,
    Nat.add_mul, Nat.add_comm]
  refine Nat.add_le_add_left ?_ _
  calc
    ∑ σ ∈ invalidSpace P, evalsUnderOrder π (failedConstraints P σ)
      ≤ ∑ _σ ∈ invalidSpace P, P.constraints.length :=
        Finset.sum_le_sum fun σ hσ ↦
          (evalsUnderOrder_bounds π (failedConstraints_nonempty_of_mem_invalidSpace P hσ)).2
    _ = (invalidSpace P).card * P.constraints.length := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Exact expected brute-force evaluation count over all `|S_c|!` constraint orderings:
`∑_{σ ∈ S_i} (|S_c| + 1) / (k(σ) + 1) + |S_v| · |S_c|`, where `k(σ)` is the number of
constraints violated by `σ`. -/
theorem avg_totalBruteForceEvals_eq (P : AutoTuningCSP Rel V D) :
    (∑ π : Equiv.Perm (Fin P.constraints.length), (totalBruteForceEvals P π : ℚ)) /
      (Nat.factorial P.constraints.length : ℚ) =
    (∑ σ ∈ invalidSpace P,
      ((P.constraints.length + 1 : ℚ) / ((failedConstraints P σ).card + 1 : ℚ))) +
      (P.validSpace.card : ℚ) * (P.constraints.length : ℚ) := by
  have hFactPos : (Nat.factorial P.constraints.length : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero P.constraints.length
  have hSplit :
      ∑ π : Equiv.Perm (Fin P.constraints.length), (totalBruteForceEvals P π : ℚ) =
        (∑ σ ∈ invalidSpace P,
          ∑ π : Equiv.Perm (Fin P.constraints.length),
            (evalsUnderOrder π (failedConstraints P σ) : ℚ)) +
        (Nat.factorial P.constraints.length : ℚ) *
          ((P.validSpace.card : ℚ) * (P.constraints.length : ℚ)) := by
    calc
      ∑ π : Equiv.Perm (Fin P.constraints.length), (totalBruteForceEvals P π : ℚ)
        = ∑ π : Equiv.Perm (Fin P.constraints.length),
            ((∑ σ ∈ invalidSpace P, (evalsUnderOrder π (failedConstraints P σ) : ℚ)) +
              (P.validSpace.card : ℚ) * (P.constraints.length : ℚ)) := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          rw [totalBruteForceEvals_eq_invalid_add_valid P π]
          push_cast
          rfl
      _ = (∑ π : Equiv.Perm (Fin P.constraints.length),
            ∑ σ ∈ invalidSpace P, (evalsUnderOrder π (failedConstraints P σ) : ℚ)) +
          ∑ _π : Equiv.Perm (Fin P.constraints.length),
            ((P.validSpace.card : ℚ) * (P.constraints.length : ℚ)) :=
          Finset.sum_add_distrib
      _ = (∑ σ ∈ invalidSpace P,
            ∑ π : Equiv.Perm (Fin P.constraints.length),
              (evalsUnderOrder π (failedConstraints P σ) : ℚ)) +
          (Nat.factorial P.constraints.length : ℚ) *
            ((P.validSpace.card : ℚ) * (P.constraints.length : ℚ)) := by
          congr 1
          · exact Finset.sum_comm
          · simp [Finset.sum_const, Fintype.card_perm]
  rw [hSplit, add_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    exact avg_evalsUnderOrder_eq_of_nonempty (failedConstraints_nonempty_of_mem_invalidSpace P hσ)
  · field_simp [hFactPos]

end FiniteSpaceCost

end SearchSpaceCost

/-! ### Comparison with the Source-Paper Formula (`main.tex` §5.3, line 819) -/

section FormulaComparison

/-- Best-case minimum brute-force constraint evaluations: `|S_i| + |S_v| · |S_c|`. -/
@[expose]
def bestCaseEvalCount (si sv m : ℕ) : ℕ :=
  si + sv * m

/-- Worst-case maximum brute-force constraint evaluations: `|S_i| · |S_c| + |S_v| · |S_c|`. -/
@[expose]
def worstCaseEvalCount (si sv m : ℕ) : ℕ :=
  si * m + sv * m

/-- Corrected midpoint of best-case and worst-case brute-force evaluations:
`(|S_i| + |S_i| · |S_c|) / 2 + |S_v| · |S_c|`. -/
@[expose]
def correctedMidpointEvalFormula (si sv m : ℕ) : ℚ :=
  ((si + si * m : ℕ) : ℚ) / 2 + (sv : ℚ) * (m : ℚ)

/-- Formula written in `main.tex` §5.3 line 819: `(|S_i| + |S_i| · |S_c|) / 2 + |S_v|`
(omitting the factor `|S_c|` on `|S_v|`). -/
@[expose]
def paperAvgEvalFormula (si sv m : ℕ) : ℚ :=
  ((si + si * m : ℕ) : ℚ) / 2 + (sv : ℚ)

/-- The midpoint of `bestCaseEvalCount` and `worstCaseEvalCount` equals
`correctedMidpointEvalFormula`. -/
theorem midpoint_best_worst_eq_corrected (si sv m : ℕ) :
    ((bestCaseEvalCount si sv m + worstCaseEvalCount si sv m : ℕ) : ℚ) / 2 =
      correctedMidpointEvalFormula si sv m := by
  simp only [bestCaseEvalCount, worstCaseEvalCount, correctedMidpointEvalFormula]
  push_cast
  ring

/-- Exact discrepancy between the corrected midpoint formula and the `main.tex` line 819
formula: `|S_v| · (|S_c| - 1)`. -/
theorem corrected_sub_paperAvgEvalFormula (si sv m : ℕ) :
    correctedMidpointEvalFormula si sv m - paperAvgEvalFormula si sv m =
      (sv : ℚ) * ((m : ℚ) - 1) := by
  simp only [correctedMidpointEvalFormula, paperAvgEvalFormula]
  ring

/-- Whenever there is at least one valid configuration (`0 < sv`) and at least two constraints
(`2 ≤ m`), the `main.tex` line 819 formula strictly underestimates the midpoint formula. -/
theorem paperAvgEvalFormula_lt_corrected {si sv m : ℕ} (hsv : 0 < sv) (hm : 2 ≤ m) :
    paperAvgEvalFormula si sv m < correctedMidpointEvalFormula si sv m := by
  have hdiff := corrected_sub_paperAvgEvalFormula si sv m
  have hsvQ : (0 : ℚ) < (sv : ℚ) := by exact_mod_cast hsv
  have hmQ : (1 : ℚ) < (m : ℚ) := by
    have : (1 : ℕ) < m := by omega
    exact_mod_cast this
  have hpos : (0 : ℚ) < (sv : ℚ) * ((m : ℚ) - 1) := mul_pos hsvQ (sub_pos.mpr hmQ)
  linarith

/-- When every invalid configuration violates exactly one constraint, the exact expectation over
all `|S_c|!` constraint orderings equals `correctedMidpointEvalFormula`. -/
theorem avg_totalBruteForceEvals_eq_corrected_of_single_failure
    {Rel V D : Type*} [Fintype V] [DecidableEq V] (P : AutoTuningCSP Rel V D)
    (hSingle : ∀ σ ∈ invalidSpace P, (failedConstraints P σ).card = 1) :
    (∑ π : Equiv.Perm (Fin P.constraints.length), (totalBruteForceEvals P π : ℚ)) /
      (Nat.factorial P.constraints.length : ℚ) =
    correctedMidpointEvalFormula (invalidSpace P).card P.validSpace.card P.constraints.length := by
  rw [avg_totalBruteForceEvals_eq P]
  have hSum :
      ∑ σ ∈ invalidSpace P,
        ((P.constraints.length + 1 : ℚ) / ((failedConstraints P σ).card + 1 : ℚ)) =
      ((invalidSpace P).card : ℚ) * ((P.constraints.length + 1 : ℚ) / 2) := by
    have hEq :
        ∑ σ ∈ invalidSpace P,
          ((P.constraints.length + 1 : ℚ) / ((failedConstraints P σ).card + 1 : ℚ)) =
        ∑ _σ ∈ invalidSpace P, ((P.constraints.length + 1 : ℚ) / 2) := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [hSingle σ hσ]
      norm_num
    rw [hEq, Finset.sum_const, nsmul_eq_mul]
  rw [hSum, correctedMidpointEvalFormula]
  push_cast
  ring

/-- For any auto-tuning CSP, the exact expected brute-force evaluation count over uniformly
random constraint orderings never exceeds `correctedMidpointEvalFormula`. -/
theorem avg_totalBruteForceEvals_le_corrected
    {Rel V D : Type*} [Fintype V] [DecidableEq V] (P : AutoTuningCSP Rel V D) :
    (∑ π : Equiv.Perm (Fin P.constraints.length), (totalBruteForceEvals P π : ℚ)) /
      (Nat.factorial P.constraints.length : ℚ) ≤
    correctedMidpointEvalFormula (invalidSpace P).card P.validSpace.card P.constraints.length := by
  rw [avg_totalBruteForceEvals_eq P, correctedMidpointEvalFormula]
  have hSumLe :
      ∑ σ ∈ invalidSpace P,
        ((P.constraints.length + 1 : ℚ) / ((failedConstraints P σ).card + 1 : ℚ)) ≤
      ∑ _σ ∈ invalidSpace P, ((P.constraints.length + 1 : ℚ) / 2) := by
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    have hcard : 1 ≤ (failedConstraints P σ).card :=
      Finset.one_le_card.mpr (failedConstraints_nonempty_of_mem_invalidSpace P hσ)
    have hden : (2 : ℚ) ≤ ((failedConstraints P σ).card + 1 : ℚ) := by
      have : (2 : ℕ) ≤ (failedConstraints P σ).card + 1 := by omega
      exact_mod_cast this
    have hnum : (0 : ℚ) ≤ (P.constraints.length + 1 : ℚ) := by positivity
    exact div_le_div_of_nonneg_left hnum (by positivity) hden
  have hConst :
      ∑ _σ ∈ invalidSpace P, ((P.constraints.length + 1 : ℚ) / 2) =
        (((invalidSpace P).card + (invalidSpace P).card * P.constraints.length : ℕ) : ℚ) / 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  linarith

/-- Numerical counterexample from Table 2 (`main.tex` line 800, Dedispersion):
with `|S| = 22272`, `|S_v| = 11130`, `|S_i| = 11142`, and `|S_c| = 3`, the paper's line 819
formula evaluates to `33414`, which is strictly smaller than even the best-case minimum
`44532` (while the corrected midpoint is `55674`). -/
theorem dedispersion_paperFormula_lt_bestCase :
    paperAvgEvalFormula 11142 11130 3 = 33414 ∧
      bestCaseEvalCount 11142 11130 3 = 44532 ∧
      correctedMidpointEvalFormula 11142 11130 3 = 55674 ∧
      paperAvgEvalFormula 11142 11130 3 < (bestCaseEvalCount 11142 11130 3 : ℚ) := by
  norm_num [paperAvgEvalFormula, bestCaseEvalCount, correctedMidpointEvalFormula]

/-- Relation symbols for the concrete 2-variable evaluation-cost counterexample CSP. -/
inductive EvalCostWitnessRel where
  /-- Lower bound `1 ≤ a`. -/
  | geOne
  /-- Upper bound `a + b ≤ 3`. -/
  | sumLeThree
  deriving DecidableEq

/-- Concrete `AutoTuningCSP` counterexample to `main.tex` line 819: on a 2-variable auto-tuning
CSP with `3` constraints, `|S| = 4`, `|S_v| = 3`, `|S_i| = 1`, the paper's formula gives `5`,
whereas EVERY constraint ordering `π : Equiv.Perm (Fin 3)` requires at least `10` evaluations
(and the true uniform-ordering average is `11`). -/
theorem paperAvgEvalFormula_lt_every_ordering_witness :
    let P : AutoTuningCSP EvalCostWitnessRel (Fin 2) ℕ :=
      { dom := fun _ ↦ {1, 2}
        constraints :=
          [ ⟨.geOne, [0]⟩,
            ⟨.geOne, [1]⟩,
            ⟨.sumLeThree, [0, 1]⟩ ]
        sem := fun r vals ↦
          match r, vals with
          | .geOne, [a] => decide (1 ≤ a)
          | .sumLeThree, [a, b] => decide (a + b ≤ 3)
          | _, _ => false }
    P.validSpace.card = 3 ∧
      (invalidSpace P).card = 1 ∧
      paperAvgEvalFormula (invalidSpace P).card P.validSpace.card P.constraints.length = 5 ∧
      (∀ π : Equiv.Perm (Fin P.constraints.length),
        paperAvgEvalFormula (invalidSpace P).card P.validSpace.card P.constraints.length <
          (totalBruteForceEvals P π : ℚ)) := by
  intro P
  have hDomCard : P.cartesianSpace.card = 4 := by
    rw [AutoTuningCSP.card_cartesianSpace]
    decide
  have hValCard : P.validSpace.card = 3 := by
    let s1 : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 1
    let s2 : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 2
    let s3 : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 1
    have hSet : P.validSpace = {s1, s2, s3} := by
      ext σ
      simp only [AutoTuningCSP.mem_validSpace, Fin.forall_fin_two, CSP.eval, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, Constraint.eval, List.map_cons,
        List.map_nil, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton, P]
      constructor
      · rintro ⟨⟨h0, h1⟩, _, _, hsum⟩
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · left; funext i; fin_cases i <;> simp [s1, h0, h1]
        · right; left; funext i; fin_cases i <;> simp [s2, h0, h1]
        · right; right; funext i; fin_cases i <;> simp [s3, h0, h1]
        · omega
      · rintro (rfl | rfl | rfl) <;> simp [s1, s2, s3]
    rw [hSet]
    have h12 : s1 ≠ s2 := by intro h; exact absurd (congrFun h 1) (by decide)
    have h13 : s1 ≠ s3 := by intro h; exact absurd (congrFun h 0) (by decide)
    have h23 : s2 ≠ s3 := by intro h; exact absurd (congrFun h 0) (by decide)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hInvCard : (invalidSpace P).card = 1 := by
    have hpart := card_cartesianSpace_eq_valid_add_invalid P
    omega
  refine ⟨hValCard, hInvCard, ?_, ?_⟩
  · rw [hInvCard, hValCard]
    norm_num [paperAvgEvalFormula, P]
  · intro π
    have hBest := bestCase_le_totalBruteForceEvals P π
    rw [hInvCard, hValCard] at hBest ⊢
    have hBestQ : (10 : ℚ) ≤ (totalBruteForceEvals P π : ℚ) := by
      have h10 : 10 ≤ totalBruteForceEvals P π := by simpa [P] using hBest
      exact_mod_cast h10
    have hPaper : paperAvgEvalFormula 1 3 P.constraints.length = 5 := by
      norm_num [paperAvgEvalFormula, P]
    rw [hPaper]
    linarith

/-- Sharpness witness for multi-constraint violations: when an invalid configuration violates
`k = 2` of `m = 3` constraints, its exact expected evaluation count is `4 / 3 < 2 = (m + 1) / 2`,
strictly below the single-failure midpoint formula. -/
theorem multi_failure_expected_lt_midpoint_witness :
    let F : Finset (Fin 3) := {0, 1}
    (∑ π : Equiv.Perm (Fin 3), (evalsUnderOrder π F : ℚ)) / (Nat.factorial 3 : ℚ) = 4 / 3 ∧
      ((4 : ℚ) / 3) < ((1 + 3 : ℕ) : ℚ) / 2 := by
  intro F
  have hCard : F.card = 2 := by decide
  have hNe : F.Nonempty := ⟨0, by decide⟩
  rw [avg_evalsUnderOrder_eq_of_nonempty hNe, hCard]
  norm_num

end FormulaComparison

end Papers.arxiv_2509_26253
