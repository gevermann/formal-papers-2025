module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time 3-SAT Normal Form

Formalizes the 3-SAT normalization preprocessing used at the start of Section 2
of De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`, "Deciding if a DAG is
Interesting is Hard") on the canonical `Computability.ThreeSATInstance` carrier:

1. **Variable occurrence counts and normal-form predicate**: `occCount` counting clauses in which
   a variable appears, `IsNormalizedThreeSAT` requiring `1 ≤ Φ.numVars`, pairwise distinct variables
   in every clause, and at least one occurrence for every variable, and the double-counting identity
   `sum_occCount_of_isNormalized` ($\sum_{i} \ell_i = 3m$).
2. **Normal-form transformation**: `normalizeThreeSAT` introducing three auxiliary variables
   $d_1, d_2, d_3$ forced to `false` by seven clauses, one tautological coverage clause per
   original variable, and clause-level deduplication / tautology replacement.
3. **Correctness and polynomial-time computability**: `normalizeThreeSAT_isNormalized`,
   `normalizeThreeSAT_isSatisfiable_iff`, and `computableInPolyTime_normalizeThreeSAT` relative to
   the canonical prefix-free unary encoding `Computability.encodeThreeSAT`.

## Main declarations

- `Papers.arxiv_2503_13398.occCount`
- `Papers.arxiv_2503_13398.IsNormalizedThreeSAT`
- `Papers.arxiv_2503_13398.sum_occCount_of_isNormalized`
- `Papers.arxiv_2503_13398.normalizeThreeSAT`
- `Papers.arxiv_2503_13398.normalizeThreeSAT_isNormalized`
- `Papers.arxiv_2503_13398.normalizeThreeSAT_isSatisfiable_iff`
- `Papers.arxiv_2503_13398.computableInPolyTime_normalizeThreeSAT`

## Source correspondence

- `main.tex`:
  - Section 2 (`\section{Hardness of the IP Problem}`, `\label{thm:ip}` proof lines 260–262):
    reduction of general 3-SAT formulas to instances where every clause has three distinct
    variables, no clause contains complementary literals, and every variable occurs at least once
    with $\sum_{i=1}^n \ell_i = 3m$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

/-! ### Variable Occurrence Counts and Normalized 3-SAT Instances -/

/-- Number of clauses in `Φ.clauses` in which variable `i` appears (in slot 1, 2, or 3). -/
def occCount (Φ : ThreeSATInstance) (i : Fin Φ.numVars) : ℕ :=
  (Φ.clauses.filter fun c ↦ decide (c.1.1 = i ∨ c.2.1.1 = i ∨ c.2.2.1 = i)).length

/-- Normal-form predicate for 3-SAT instances: at least one variable, every clause has three
pairwise distinct variables, and every variable occurs in at least one clause. -/
def IsNormalizedThreeSAT (Φ : ThreeSATInstance) : Prop :=
  1 ≤ Φ.numVars ∧
    (∀ c ∈ Φ.clauses, c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1) ∧
    ∀ i : Fin Φ.numVars, 1 ≤ occCount Φ i

/-- Characterization of `IsNormalizedThreeSAT`. -/
@[simp, grind =]
lemma isNormalizedThreeSAT_iff {Φ : ThreeSATInstance} :
    IsNormalizedThreeSAT Φ ↔
      1 ≤ Φ.numVars ∧
        (∀ c ∈ Φ.clauses, c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1) ∧
        ∀ i : Fin Φ.numVars, 1 ≤ occCount Φ i := Iff.rfl

private lemma sum_clause_indicators {n : ℕ} {c : ThreeSATClause n}
    (hc : c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1) :
    (∑ i : Fin n, if c.1.1 = i ∨ c.2.1.1 = i ∨ c.2.2.1 = i then (1 : ℕ) else 0) = 3 := by
  rcases hc with ⟨h12, h13, h23⟩
  have hsplit : ∀ i : Fin n,
      (if c.1.1 = i ∨ c.2.1.1 = i ∨ c.2.2.1 = i then (1 : ℕ) else 0) =
        (if i = c.1.1 then 1 else 0) + (if i = c.2.1.1 then 1 else 0) +
          (if i = c.2.2.1 then 1 else 0) := fun i ↦ by
    by_cases hi1 : c.1.1 = i <;> by_cases hi2 : c.2.1.1 = i <;>
      by_cases hi3 : c.2.2.1 = i <;> simp_all [eq_comm]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ _ (fun _ ↦ (1 : ℕ)),
    Finset.mem_univ, ite_true]

private lemma sum_filter_clauses {n : ℕ} (cs : List (ThreeSATClause n))
    (hcs : ∀ c ∈ cs, c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1) :
    (∑ i : Fin n, (cs.filter fun c ↦ decide (c.1.1 = i ∨ c.2.1.1 = i ∨ c.2.2.1 = i)).length) =
      3 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    have hrest : ∀ c' ∈ cs, c'.1.1 ≠ c'.2.1.1 ∧ c'.1.1 ≠ c'.2.2.1 ∧ c'.2.1.1 ≠ c'.2.2.1 :=
      fun c' hc' ↦ hcs c' (List.mem_cons_of_mem c hc')
    simp only [List.filter_cons, List.length_cons]
    have hterm : ∀ i : Fin n,
        let P : ThreeSATClause n → Bool := fun d ↦ decide (d.1.1 = i ∨ d.2.1.1 = i ∨ d.2.2.1 = i)
        (if P c then c :: cs.filter P else cs.filter P).length =
          (if c.1.1 = i ∨ c.2.1.1 = i ∨ c.2.2.1 = i then 1 else 0) + (cs.filter P).length := by
      intro i
      by_cases hci : c.1.1 = i ∨ c.2.1.1 = i ∨ c.2.2.1 = i <;> simp [hci, Nat.add_comm]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [sum_clause_indicators hc, ih hrest]
    omega

/-- Double-counting identity for normalized 3-SAT instances: the sum of variable occurrence counts
equals `3 * Φ.clauses.length`. -/
theorem sum_occCount_of_isNormalized {Φ : ThreeSATInstance} (h : IsNormalizedThreeSAT Φ) :
    ∑ i : Fin Φ.numVars, occCount Φ i = 3 * Φ.clauses.length :=
  sum_filter_clauses Φ.clauses h.2.1

/-! ### Normal-Form Construction -/

/-- First auxiliary dummy variable `d₁ = n` in `Fin (n + 3)`. -/
def dummyVar1 (n : ℕ) : Fin (n + 3) := ⟨n, by omega⟩

/-- Second auxiliary dummy variable `d₂ = n + 1` in `Fin (n + 3)`. -/
def dummyVar2 (n : ℕ) : Fin (n + 3) := ⟨n + 1, by omega⟩

/-- Third auxiliary dummy variable `d₃ = n + 2` in `Fin (n + 3)`. -/
def dummyVar3 (n : ℕ) : Fin (n + 3) := ⟨n + 2, by omega⟩

/-- The seven Boolean triples `(p₁, p₂, p₃) ≠ (true, true, true)`. -/
def dummyTriples : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false)]

/-- The seven clauses over `(d₁, d₂, d₃)` forcing `d₁ = d₂ = d₃ = false`. -/
def dummyClauses (n : ℕ) : List (ThreeSATClause (n + 3)) :=
  dummyTriples.map fun p ↦ ((dummyVar1 n, p.1), (dummyVar2 n, p.2.1), (dummyVar3 n, p.2.2))

/-- The `n` tautological clauses `((i, true), (d₁, false), (d₂, true))` ensuring every original
variable `i : Fin n` occurs at least once. -/
def varCoverClauses (n : ℕ) : List (ThreeSATClause (n + 3)) :=
  (List.finRange n).map fun i ↦ ((Fin.castAdd 3 i, true), (dummyVar1 n, false), (dummyVar2 n, true))

/-- Boolean test for whether a 3-SAT clause contains complementary literals `(v, b)` and `(v, !b)`.
-/
def hasComplementaryLit {n : ℕ} (c : ThreeSATClause n) : Bool :=
  (decide (c.1.1 = c.2.1.1) && (c.1.2 != c.2.1.2)) ||
    (decide (c.1.1 = c.2.2.1) && (c.1.2 != c.2.2.2)) ||
    (decide (c.2.1.1 = c.2.2.1) && (c.2.1.2 != c.2.2.2))

/-- Normalize a single 3-SAT clause over `Fin n` into `Fin (n + 3)` with pairwise distinct
variables, replacing tautological clauses containing complementary literals by
`((d₁, false), (d₂, false), (d₃, false))` and deduplicating repeated variables via `(d₁, true)`
and `(d₂, true)`. -/
def normalizeClause (n : ℕ) (c : ThreeSATClause n) : ThreeSATClause (n + 3) :=
  if hasComplementaryLit c then
    ((dummyVar1 n, false), (dummyVar2 n, false), (dummyVar3 n, false))
  else
    let l1 : ThreeSATLiteral (n + 3) := (Fin.castAdd 3 c.1.1, c.1.2)
    let l2 : ThreeSATLiteral (n + 3) :=
      if c.2.1.1 = c.1.1 then (dummyVar1 n, true) else (Fin.castAdd 3 c.2.1.1, c.2.1.2)
    let l3 : ThreeSATLiteral (n + 3) :=
      if c.2.2.1 = c.1.1 ∨ c.2.2.1 = c.2.1.1 then (dummyVar2 n, true)
      else (Fin.castAdd 3 c.2.2.1, c.2.2.2)
    (l1, l2, l3)

/-- Polynomial-time normalization of a 3-SAT instance `Φ`: introduces three dummy variables
`d₁ = Φ.numVars`, `d₂ = Φ.numVars + 1`, `d₃ = Φ.numVars + 2`, prepends seven clauses forcing
`d₁ = d₂ = d₃ = false`, appends one tautological coverage clause per original variable, and
replaces each original clause either by `((d₁, false), (d₂, false), (d₃, false))` (if it contains
complementary literals) or by deduplicating repeated variables using `(d₁, true)` and `(d₂, true)`.
-/
def normalizeThreeSAT (Φ : ThreeSATInstance) : ThreeSATInstance where
  numVars := Φ.numVars + 3
  clauses :=
    dummyClauses Φ.numVars ++ varCoverClauses Φ.numVars ++
      Φ.clauses.map (normalizeClause Φ.numVars)

/-- `normalizeThreeSAT Φ` has `Φ.numVars + 3` variables. -/
@[simp, grind =]
lemma numVars_normalizeThreeSAT (Φ : ThreeSATInstance) :
    (normalizeThreeSAT Φ).numVars = Φ.numVars + 3 := rfl

/-- Clause list of `normalizeThreeSAT Φ`. -/
@[simp, grind =]
lemma clauses_normalizeThreeSAT (Φ : ThreeSATInstance) :
    (normalizeThreeSAT Φ).clauses =
      dummyClauses Φ.numVars ++ varCoverClauses Φ.numVars ++
        Φ.clauses.map (normalizeClause Φ.numVars) := rfl

/-- `normalizeThreeSAT Φ` has `7 + Φ.numVars + Φ.clauses.length` clauses. -/
lemma clauses_length_normalizeThreeSAT (Φ : ThreeSATInstance) :
    (normalizeThreeSAT Φ).clauses.length = 7 + Φ.numVars + Φ.clauses.length := by
  simp [dummyClauses, dummyTriples, varCoverClauses]
  omega

/-! ### Normal-Form Verification and Equisatisfiability -/

private lemma mem_dummyClauses_allFalse (n : ℕ) :
    ((dummyVar1 n, false), (dummyVar2 n, false), (dummyVar3 n, false)) ∈ dummyClauses n := by
  simp [dummyClauses, dummyTriples]

private lemma mem_varCoverClauses (n : ℕ) (i : Fin n) :
    ((Fin.castAdd 3 i, true), (dummyVar1 n, false), (dummyVar2 n, true)) ∈ varCoverClauses n :=
  List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

private lemma dummyClauses_distinct (n : ℕ) {c : ThreeSATClause (n + 3)} (hc : c ∈ dummyClauses n) :
    c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1 := by
  rcases List.mem_map.mp hc with ⟨p, _, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
    dsimp [dummyVar1, dummyVar2, dummyVar3] at hv <;> omega

private lemma varCoverClauses_distinct (n : ℕ) {c : ThreeSATClause (n + 3)}
    (hc : c ∈ varCoverClauses n) :
    c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1 := by
  rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
    dsimp [dummyVar1, dummyVar2] at hv <;> omega

private lemma normalizeClause_distinct (n : ℕ) (c : ThreeSATClause n) :
    (normalizeClause n c).1.1 ≠ (normalizeClause n c).2.1.1 ∧
      (normalizeClause n c).1.1 ≠ (normalizeClause n c).2.2.1 ∧
      (normalizeClause n c).2.1.1 ≠ (normalizeClause n c).2.2.1 := by
  unfold normalizeClause
  by_cases hcomp : hasComplementaryLit c = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcomp)]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
      dsimp [dummyVar1, dummyVar2, dummyVar3] at hv <;> omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcomp)]; dsimp only
    by_cases h21 : c.2.1.1 = c.1.1 <;> by_cases h3 : c.2.2.1 = c.1.1 ∨ c.2.2.1 = c.2.1.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h21), ite_eq_left_of_eq_true _ _ (eq_true h3)]
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
        dsimp [dummyVar1, dummyVar2] at hv <;> omega
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h21), ite_eq_right_of_eq_false _ _ (eq_false h3)]
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
        dsimp [dummyVar1, dummyVar2] at hv <;> omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h21), ite_eq_left_of_eq_true _ _ (eq_true h3)]
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
        dsimp [dummyVar1, dummyVar2] at hv <;> omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h21), ite_eq_right_of_eq_false _ _ (eq_false h3)]
      push Not at h3
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
        dsimp [dummyVar1] at hv
      · omega
      · exact h3.1 (Fin.ext hv.symm)
      · exact h3.2 (Fin.ext hv.symm)

private lemma mem_clauses_occCount_pos {Φ : ThreeSATInstance} {c : ThreeSATClause Φ.numVars}
    (hc : c ∈ Φ.clauses) {i : Fin Φ.numVars}
    (hi : c.1.1 = i ∨ c.2.1.1 = i ∨ c.2.2.1 = i) : 1 ≤ occCount Φ i := by
  rw [occCount, Nat.one_le_iff_ne_zero, ne_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro hnil
  have hfalse := hnil c hc
  simp [hi] at hfalse

/-- Every normalized 3-SAT instance `normalizeThreeSAT Φ` satisfies `IsNormalizedThreeSAT`. -/
theorem normalizeThreeSAT_isNormalized (Φ : ThreeSATInstance) :
    IsNormalizedThreeSAT (normalizeThreeSAT Φ) := by
  refine ⟨by simp, fun c hc ↦ ?_, fun v ↦ ?_⟩
  · rw [clauses_normalizeThreeSAT] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact dummyClauses_distinct Φ.numVars hc
      · exact varCoverClauses_distinct Φ.numVars hc
    · rcases List.mem_map.mp hc with ⟨c₀, _, rfl⟩
      exact normalizeClause_distinct Φ.numVars c₀
  · by_cases hv : v.1 < Φ.numVars
    · let i : Fin Φ.numVars := ⟨v.1, hv⟩
      have hmem : ((Fin.castAdd 3 i, true), (dummyVar1 Φ.numVars, false),
          (dummyVar2 Φ.numVars, true)) ∈ (normalizeThreeSAT Φ).clauses := by
        rw [clauses_normalizeThreeSAT]
        exact List.mem_append_left _ (List.mem_append_right _ (mem_varCoverClauses Φ.numVars i))
      exact mem_clauses_occCount_pos hmem (Or.inl (Fin.ext rfl))
    · have hmem : ((dummyVar1 Φ.numVars, false), (dummyVar2 Φ.numVars, false),
          (dummyVar3 Φ.numVars, false)) ∈ (normalizeThreeSAT Φ).clauses := by
        rw [clauses_normalizeThreeSAT]
        exact List.mem_append_left _ (List.mem_append_left _ (mem_dummyClauses_allFalse Φ.numVars))
      refine mem_clauses_occCount_pos hmem ?_
      have hcases : v.1 = Φ.numVars ∨ v.1 = Φ.numVars + 1 ∨ v.1 = Φ.numVars + 2 := by
        have hvlt : v.1 < Φ.numVars + 3 := v.2
        omega
      rcases hcases with h0 | h1 | h2
      · exact Or.inl (Fin.ext h0.symm)
      · exact Or.inr (Or.inl (Fin.ext h1.symm))
      · exact Or.inr (Or.inr (Fin.ext h2.symm))

private lemma dummyClauses_satisfies_iff (n : ℕ) (τ : Fin (n + 3) → Bool) :
    (∀ c ∈ dummyClauses n, c.Satisfies τ) ↔
      τ (dummyVar1 n) = false ∧ τ (dummyVar2 n) = false ∧ τ (dummyVar3 n) = false := by
  simp only [dummyClauses, dummyTriples, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ThreeSATClause.satisfies_iff]
  cases h1 : τ (dummyVar1 n) <;> cases h2 : τ (dummyVar2 n) <;>
    cases h3 : τ (dummyVar3 n) <;> decide

private lemma varCoverClauses_satisfies_of_dummy_false (n : ℕ) {τ : Fin (n + 3) → Bool}
    (hd1 : τ (dummyVar1 n) = false) {c : ThreeSATClause (n + 3)}
    (hc : c ∈ varCoverClauses n) : c.Satisfies τ := by
  rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
  exact Or.inr (Or.inl hd1)

private lemma hasComplementaryLit_iff {n : ℕ} (c : ThreeSATClause n) :
    hasComplementaryLit c = true ↔
      (c.1.1 = c.2.1.1 ∧ c.1.2 ≠ c.2.1.2) ∨
        (c.1.1 = c.2.2.1 ∧ c.1.2 ≠ c.2.2.2) ∨
        (c.2.1.1 = c.2.2.1 ∧ c.2.1.2 ≠ c.2.2.2) := by
  simp [hasComplementaryLit, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, or_assoc]

private lemma satisfies_of_hasComplementaryLit {n : ℕ} {c : ThreeSATClause n}
    (hcomp : hasComplementaryLit c = true) (σ : Fin n → Bool) : c.Satisfies σ := by
  rcases (hasComplementaryLit_iff c).mp hcomp with ⟨hv, hp⟩ | ⟨hv, hp⟩ | ⟨hv, hp⟩
  · simp only [ThreeSATClause.satisfies_iff, ← hv]
    cases hσ : σ c.1.1 <;> cases hb1 : c.1.2 <;> cases hb2 : c.2.1.2 <;> simp_all
  · simp only [ThreeSATClause.satisfies_iff, ← hv]
    cases hσ : σ c.1.1 <;> cases hb1 : c.1.2 <;> cases hb2 : c.2.2.2 <;> simp_all
  · simp only [ThreeSATClause.satisfies_iff, ← hv]
    cases hσ : σ c.2.1.1 <;> cases hb1 : c.2.1.2 <;> cases hb2 : c.2.2.2 <;> simp_all

private lemma normalizeClause_satisfies_iff {n : ℕ} {τ : Fin (n + 3) → Bool} {σ : Fin n → Bool}
    (hd1 : τ (dummyVar1 n) = false) (hd2 : τ (dummyVar2 n) = false)
    (hagree : ∀ i : Fin n, τ (Fin.castAdd 3 i) = σ i) (c : ThreeSATClause n) :
    (normalizeClause n c).Satisfies τ ↔ c.Satisfies σ := by
  unfold normalizeClause
  by_cases hcomp : hasComplementaryLit c = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcomp)]
    simp only [ThreeSATClause.satisfies_iff, hd1, true_or, true_iff]
    exact satisfies_of_hasComplementaryLit hcomp σ
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcomp)]; dsimp only
    have hnot := (hasComplementaryLit_iff c).not.mp hcomp
    push Not at hnot
    rcases hnot with ⟨h12, h13, h23⟩
    by_cases hv21 : c.2.1.1 = c.1.1 <;> by_cases hv3 : c.2.2.1 = c.1.1 ∨ c.2.2.1 = c.2.1.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hv21), ite_eq_left_of_eq_true _ _ (eq_true hv3)]
      have hp2 : c.2.1.2 = c.1.2 := (h12 hv21.symm).symm
      rcases hv3 with hv31 | hv32
      · have hp3 : c.2.2.2 = c.1.2 := (h13 hv31.symm).symm
        simp [hv21, hv31, hp2, hp3, hagree, hd1, hd2]
      · have hp3 : c.2.2.2 = c.1.2 := (h23 hv32.symm).symm.trans hp2
        simp [hv21, hv32, hp2, hp3, hagree, hd1, hd2]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hv21), ite_eq_right_of_eq_false _ _ (eq_false hv3)]
      have hp2 : c.2.1.2 = c.1.2 := (h12 hv21.symm).symm
      simp [hv21, hp2, hagree, hd1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv21), ite_eq_left_of_eq_true _ _ (eq_true hv3)]
      rcases hv3 with hv31 | hv32
      · have hp3 : c.2.2.2 = c.1.2 := (h13 hv31.symm).symm
        simp only [ThreeSATClause.satisfies_iff, hagree, hd2, hv31, hp3]
        tauto
      · have hp3 : c.2.2.2 = c.2.1.2 := (h23 hv32.symm).symm
        simp only [ThreeSATClause.satisfies_iff, hagree, hd2, hv32, hp3]
        tauto
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv21), ite_eq_right_of_eq_false _ _ (eq_false hv3)]
      simp [ThreeSATClause.satisfies_iff, hagree]

/-- `normalizeThreeSAT Φ` is satisfiable if and only if `Φ` is satisfiable. -/
theorem normalizeThreeSAT_isSatisfiable_iff (Φ : ThreeSATInstance) :
    (normalizeThreeSAT Φ).IsSatisfiable ↔ Φ.IsSatisfiable := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · have hdummy : ∀ c ∈ dummyClauses Φ.numVars, c.Satisfies τ := fun c hc ↦ by
      apply hτ; rw [clauses_normalizeThreeSAT]
      exact List.mem_append_left _ (List.mem_append_left _ hc)
    rcases (dummyClauses_satisfies_iff Φ.numVars τ).mp hdummy with ⟨hd1, hd2, _⟩
    refine ⟨fun i ↦ τ (Fin.castAdd 3 i), fun c hc ↦ ?_⟩
    have hc' : normalizeClause Φ.numVars c ∈ (normalizeThreeSAT Φ).clauses := by
      rw [clauses_normalizeThreeSAT]
      exact List.mem_append_right _ (List.mem_map_of_mem hc)
    exact (normalizeClause_satisfies_iff hd1 hd2 (fun _ ↦ rfl) c).mp (hτ _ hc')
  · let τ : Fin (Φ.numVars + 3) → Bool :=
      fun v ↦ if hv : v.1 < Φ.numVars then σ ⟨v.1, hv⟩ else false
    have hd1 : τ (dummyVar1 Φ.numVars) = false := by simp [τ, dummyVar1]
    have hd2 : τ (dummyVar2 Φ.numVars) = false := by simp [τ, dummyVar2]
    have hd3 : τ (dummyVar3 Φ.numVars) = false := by simp [τ, dummyVar3]
    have hagree : ∀ i : Fin Φ.numVars, τ (Fin.castAdd 3 i) = σ i := fun i ↦ by
      simp [τ, i.2]
    refine ⟨τ, fun c hc ↦ ?_⟩
    rw [clauses_normalizeThreeSAT] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact (dummyClauses_satisfies_iff Φ.numVars τ).mpr ⟨hd1, hd2, hd3⟩ c hc
      · exact varCoverClauses_satisfies_of_dummy_false Φ.numVars hd1 hc
    · rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
      exact (normalizeClause_satisfies_iff hd1 hd2 hagree c₀).mpr (hσ c₀ hc₀)

/-! ### Polynomial-Time Computability under `encodeThreeSAT` -/

section PolyTimeHelpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private def encodeClauseBits (v1 : ℕ) (p1 : Bool) (v2 : ℕ) (p2 : Bool)
    (v3 : ℕ) (p3 : Bool) : List Bool :=
  encodeUnaryNat v1 ++ encodeUnaryNat (cond p1 1 0) ++
    encodeUnaryNat v2 ++ encodeUnaryNat (cond p2 1 0) ++
    encodeUnaryNat v3 ++ encodeUnaryNat (cond p3 1 0)

private lemma poly_encodePol [Finite αΓ] {p : α → Bool}
    (hp : ComputableInPolyTime ea encodeBool p) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNat (cond (p x) 1 0)) :=
  (ComputableInPolyTime.ite hp (pconst [true, false]) (pconst [false])).of_eq fun x ↦ by
    cases p x <;> rfl

private lemma poly_encodeClause [Finite αΓ]
    {v1 v2 v3 : α → ℕ} {p1 p2 p3 : α → Bool}
    (hv1 : ComputableInPolyTime ea unaryUnit v1) (hp1 : ComputableInPolyTime ea encodeBool p1)
    (hv2 : ComputableInPolyTime ea unaryUnit v2) (hp2 : ComputableInPolyTime ea encodeBool p2)
    (hv3 : ComputableInPolyTime ea unaryUnit v3) (hp3 : ComputableInPolyTime ea encodeBool p3) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeClauseBits (v1 x) (p1 x) (v2 x) (p2 x) (v3 x) (p3 x)) :=
  papp (papp (papp (papp (papp (hv1.comp computableInPolyTime_encodeUnaryNat) (poly_encodePol hp1))
    (hv2.comp computableInPolyTime_encodeUnaryNat)) (poly_encodePol hp2))
    (hv3.comp computableInPolyTime_encodeUnaryNat)) (poly_encodePol hp3)

end PolyTimeHelpers

private lemma poly_dummyClausesBits :
    ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ (dummyClauses Φ.numVars).flatMap fun c ↦
        encodeClauseBits c.1.1.1 c.1.2 c.2.1.1.1 c.2.1.2 c.2.2.1.1 c.2.2.2) := by
  have hn0 : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.numVars) :=
    computableInPolyTime_numVars_threeSAT
  have hn1 : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.numVars + 1) :=
    padd hn0 (pconst 1)
  have hn2 : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.numVars + 2) :=
    padd hn0 (pconst 2)
  have mk (b1 b2 b3 : Bool) :=
    poly_encodeClause hn0 (pconst b1) hn1 (pconst b2) hn2 (pconst b3)
  refine (papp (papp (papp (papp (papp (papp (mk false false false) (mk false false true))
    (mk false true false)) (mk false true true)) (mk true false false))
    (mk true false true)) (mk true true false)).of_eq fun Φ ↦ ?_
  simp [dummyClauses, dummyTriples, dummyVar1, dummyVar2, dummyVar3, encodeClauseBits,
    List.append_assoc]

private lemma poly_varCoverClausesBits :
    ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ (varCoverClauses Φ.numVars).flatMap fun c ↦
        encodeClauseBits c.1.1.1 c.1.2 c.2.1.1.1 c.2.1.2 c.2.2.1.1 c.2.2.2) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ ↦ q.1.numVars) :=
    pfst.comp computableInPolyTime_numVars_threeSAT
  have hchunk := poly_encodeClause (ea := enc)
    psnd (pconst true) hn (pconst false) (padd hn (pconst 1)) (pconst true)
  refine (computableInPolyTime_numVars_threeSAT.build_flatMap_bool hchunk).of_eq fun Φ ↦ ?_
  have hrange : (List.finRange Φ.numVars).map Fin.val = List.range Φ.numVars :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [varCoverClauses, List.flatMap_map, ← hrange, List.flatMap_map]
  rfl

private def normClauseBitsAt (Φ : ThreeSATInstance) (j : ℕ) : List Bool :=
  let v1 := clauseLit1Var Φ j
  let p1 := clauseLit1Pol Φ j
  let v2 := clauseLit2Var Φ j
  let p2 := clauseLit2Pol Φ j
  let v3 := clauseLit3Var Φ j
  let p3 := clauseLit3Pol Φ j
  let n := Φ.numVars
  let isComp :=
    (decide (v1 = v2) && (p1 != p2)) || (decide (v1 = v3) && (p1 != p3)) ||
      (decide (v2 = v3) && (p2 != p3))
  let rep2 := decide (v2 = v1)
  let rep3 := decide (v3 = v1) || decide (v3 = v2)
  encodeClauseBits
    (if isComp then n else v1)
    (if isComp then false else p1)
    (if isComp then n + 1 else if rep2 then n else v2)
    (if isComp then false else if rep2 then true else p2)
    (if isComp then n + 2 else if rep3 then n + 1 else v3)
    (if isComp then false else if rep3 then true else p3)

private lemma poly_normClauseBitsAt :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) (id : List Bool → List Bool)
      (fun q ↦ normClauseBitsAt q.1 q.2) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hv1 := computableInPolyTime_clauseLit1Var
  have hp1 := computableInPolyTime_clauseLit1Pol
  have hv2 := computableInPolyTime_clauseLit2Var
  have hp2 := computableInPolyTime_clauseLit2Pol
  have hv3 := computableInPolyTime_clauseLit3Var
  have hp3 := computableInPolyTime_clauseLit3Pol
  have hn : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ ↦ q.1.numVars) :=
    pfst.comp computableInPolyTime_numVars_threeSAT
  have hn1 := padd hn (pconst 1)
  have hn2 := padd hn (pconst 2)
  have hcomp := (((peq hv1 hv2).and (hp1.beq_bool hp2).not).or
    ((peq hv1 hv3).and (hp1.beq_bool hp3).not)).or ((peq hv2 hv3).and (hp2.beq_bool hp3).not)
  have hrep2 := peq hv2 hv1
  have hrep3 := (peq hv3 hv1).or (peq hv3 hv2)
  exact poly_encodeClause
    (ComputableInPolyTime.ite hcomp hn hv1)
    (ComputableInPolyTime.ite hcomp (pconst false) hp1)
    (ComputableInPolyTime.ite hcomp hn1 (ComputableInPolyTime.ite hrep2 hn hv2))
    (ComputableInPolyTime.ite hcomp (pconst false)
      (ComputableInPolyTime.ite hrep2 (pconst true) hp2))
    (ComputableInPolyTime.ite hcomp hn2 (ComputableInPolyTime.ite hrep3 hn1 hv3))
    (ComputableInPolyTime.ite hcomp (pconst false)
      (ComputableInPolyTime.ite hrep3 (pconst true) hp3))

private lemma normClauseBitsAt_eq_of_lt {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length) :
    normClauseBitsAt Φ j =
      let c := normalizeClause Φ.numVars (Φ.clauses[j]'hj)
      encodeClauseBits c.1.1.1 c.1.2 c.2.1.1.1 c.2.1.2 c.2.2.1.1 c.2.2.2 := by
  dsimp only [normClauseBitsAt]
  simp only [clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
    clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj, Fin.val_eq_val]
  set c := Φ.clauses[j]'hj
  unfold normalizeClause hasComplementaryLit
  by_cases hcomp :
      ((decide (c.1.1 = c.2.1.1) && (c.1.2 != c.2.1.2)) ||
        (decide (c.1.1 = c.2.2.1) && (c.1.2 != c.2.2.2)) ||
        (decide (c.2.1.1 = c.2.2.1) && (c.2.1.2 != c.2.2.2))) = true
  · simp [hcomp, dummyVar1, dummyVar2, dummyVar3]
  · simp only [hcomp, Bool.false_eq_true, ↓reduceIte]
    by_cases h21 : c.2.1.1 = c.1.1 <;> by_cases h3 : c.2.2.1 = c.1.1 ∨ c.2.2.1 = c.2.1.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h21), ite_eq_left_of_eq_true _ _ (eq_true h3)]
      have hb3 : (decide (c.2.2.1 = c.1.1) || decide (c.2.2.1 = c.2.1.1)) = true := by simp [h3]
      simp only [decide_eq_true h21, hb3, ↓reduceIte]; rfl
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h21), ite_eq_right_of_eq_false _ _ (eq_false h3)]
      have hb3 : (decide (c.2.2.1 = c.1.1) || decide (c.2.2.1 = c.2.1.1)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; push Not at h3; exact h3
      simp only [decide_eq_true h21, hb3, Bool.false_eq_true, ↓reduceIte]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h21), ite_eq_left_of_eq_true _ _ (eq_true h3)]
      have hb3 : (decide (c.2.2.1 = c.1.1) || decide (c.2.2.1 = c.2.1.1)) = true := by simp [h3]
      simp only [decide_eq_false h21, hb3, Bool.false_eq_true, ↓reduceIte]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h21), ite_eq_right_of_eq_false _ _ (eq_false h3)]
      have hb3 : (decide (c.2.2.1 = c.1.1) || decide (c.2.2.1 = c.2.1.1)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; push Not at h3; exact h3
      simp only [decide_eq_false h21, hb3, Bool.false_eq_true, ↓reduceIte]; rfl

/-- `normalizeThreeSAT` is computable in polynomial time under `encodeThreeSAT`. -/
theorem computableInPolyTime_normalizeThreeSAT :
    ComputableInPolyTime encodeThreeSAT encodeThreeSAT normalizeThreeSAT := by
  have hhdr : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ encodeUnaryNat (Φ.numVars + 3)) :=
    (padd computableInPolyTime_numVars_threeSAT (pconst 3)).comp
      computableInPolyTime_encodeUnaryNat
  have hnorm := computableInPolyTime_numClauses_threeSAT.build_flatMap_bool poly_normClauseBitsAt
  refine (papp (papp (papp hhdr poly_dummyClausesBits) poly_varCoverClausesBits)
    hnorm).of_encode_eq fun Φ ↦ ?_
  rw [encodeThreeSAT_def]
  simp only [normalizeThreeSAT, List.flatMap_append, List.flatMap_map, List.append_assoc,
    encodeClauseBits]
  congr 3
  have hmap : Φ.clauses.map (fun c ↦
      let c' := normalizeClause Φ.numVars c
      encodeClauseBits c'.1.1.1 c'.1.2 c'.2.1.1.1 c'.2.1.2 c'.2.2.1.1 c'.2.2.2) =
      (List.range Φ.clauses.length).map (normClauseBitsAt Φ) := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [List.length_map] at hj
    simp [normClauseBitsAt_eq_of_lt hj, encodeClauseBits]
  have hcongr := congrArg List.flatten hmap
  simpa [List.flatMap_def, encodeClauseBits, List.append_assoc] using hcongr

end Papers.arxiv_2503_13398
