module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev, Dima Grigoriev, and Edward
   A. Hirsch, "Tropical Proof Systems: Between R(CP) and Resolution", lipics-stacs-2025-8, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.8. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Papers.lipics_stacs_2025_8.StaticSimulations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Static Simulation of Resolution in MP-NSR (Theorem 21)

This module formalizes **Theorem 21** from Section 6.1 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):

* **Theorem 21** (`theorem21_mpnsr_simulates_resWeak`, `theorem21_mpnsr_simulates_resolution`):
  `MP-NSR` polynomially simulates daglike Resolution (both in clause-with-weakening form `(5)–(6)`
  and bridged directly from `Cslib.Logic.PL.CNF.IsProof`), with degree bounded by proof width and
  polynomial step count and logarithmic coefficient bit-sizes.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section Theorem21

/-- Clause represented as a finite set of literals, matching disjunctions `A ∨ x` in Theorem 21. -/
abbrev FinClause (V : Type*) : Type _ := Finset (Literal V)

/-- Tropical monomial encoding `[A] = ∏_{ℓ ∈ A} X ℓ` of a finite-set clause `A`. -/
@[expose] noncomputable def finClauseMono {V : Type*} (A : FinClause V) : TropPoly (Literal V) :=
  ∏ l ∈ A, X l

/-- `(I)`-encoding `(C (ofRat 1), [A])` of a finite-set clause `A`. -/
@[expose] noncomputable def finClauseToI {V : Type*} (A : FinClause V) : TropIneq (Literal V) :=
  (C (ofRat 1), finClauseMono A)

theorem degTr_finClauseMono {V : Type*} (A : FinClause V) :
    degTr (finClauseMono A) ≤ A.card := by
  classical
  induction A using Finset.induction with
  | empty => simp [finClauseMono, degTr_def]
  | insert l s hl ih =>
    rw [finClauseMono, Finset.prod_insert hl, Finset.card_insert_of_notMem hl]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hl_deg : (X l : TropPoly (Literal V)).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp)
    have ih' : (∏ a ∈ s, X a : TropPoly (Literal V)).totalDegree ≤ s.card := ih
    omega

theorem finClauseMono_monom_eq {V : Type*} (A : FinClause V) :
    finClauseMono A = monomial (∑ l ∈ A, Finsupp.single l 1) (1 : TropVal) := by
  classical
  induction A using Finset.induction with
  | empty => simp [finClauseMono]
  | insert l s hl ih =>
    rw [finClauseMono, Finset.prod_insert hl, Finset.sum_insert hl, MvPolynomial.X]
    change monomial (Finsupp.single l 1) 1 * finClauseMono s = _
    rw [ih, monomial_mul_monomial, one_mul]

/-- Step kind of a daglike Resolution-with-weakening derivation `(5)–(6)` (Section 6.1). -/
inductive ResWeakStep (V : Type*)
  | res (A : FinClause V) (v : V) (hv1 : (v, true) ∉ A) (hv2 : (v, false) ∉ A)
  | weak (A : FinClause V) (l : Literal V) (hl : l ∉ A)

/-- Derived clause of a `ResWeakStep`. -/
def ResWeakStep.concl {V : Type*} [DecidableEq V] : ResWeakStep V → FinClause V
  | .res A _ _ _ => A
  | .weak A l _ => insert l A

/-- A valid daglike Resolution-with-weakening derivation from `φ`: steps listed earliest-first
`[s₀, s₁, ..., s_{k-1}]`, where every premise of step `i` is either in `φ` or derived by an
earlier step `j < i`. -/
def IsResWeakSeq {V : Type*} [DecidableEq V] (φ : List (FinClause V))
    (steps : List (ResWeakStep V)) : Prop :=
  ∀ (i : ℕ) (hi : i < steps.length),
    match steps[i] with
    | .res A v _ _ =>
        (insert (v, true) A ∈ φ ∨ ∃ (j : ℕ) (hj : j < i),
          (steps[j]'(hj.trans hi)).concl = insert (v, true) A) ∧
        (insert (v, false) A ∈ φ ∨ ∃ (j : ℕ) (hj : j < i),
          (steps[j]'(hj.trans hi)).concl = insert (v, false) A)
    | .weak A _ _ =>
        A ∈ φ ∨ ∃ (j : ℕ) (hj : j < i),
          (steps[j]'(hj.trans hi)).concl = A

private theorem clauseToI_eq_finClauseToI {V : Type*} [DecidableEq V] (c : Clause V)
    (hnd : c.Nodup) : clauseToI c = finClauseToI c.toFinset := by
  rw [clauseToI_def, finClauseToI, finClauseMono]
  congr 1
  induction c with
  | nil => simp
  | cons l t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
    have hnot : l ∉ t.toFinset := by simp [hnd.1]
    rw [Finset.prod_insert hnot, ih hnd.2]

private theorem isResWeakSeq_append_single {V : Type*} [DecidableEq V] (φ : List (FinClause V))
    {base : List (ResWeakStep V)} (hbase : IsResWeakSeq φ base) (step : ResWeakStep V)
    (hstep : match step with
      | .res A v _ _ =>
          (insert (v, true) A ∈ φ ∨
            ∃ (j : ℕ) (hj : j < base.length), base[j].concl = insert (v, true) A) ∧
          (insert (v, false) A ∈ φ ∨
            ∃ (j : ℕ) (hj : j < base.length), base[j].concl = insert (v, false) A)
      | .weak A _ _ =>
          A ∈ φ ∨ ∃ (j : ℕ) (hj : j < base.length), base[j].concl = A) :
    IsResWeakSeq φ (base ++ [step]) := by
  intro i hi
  by_cases hib : i < base.length
  · have heqi : (base ++ [step])[i] = base[i] := List.getElem_append_left hib
    have ho := hbase i hib
    rw [heqi]
    cases hst : base[i] with
    | res A v hv1 hv2 =>
      rw [hst] at ho
      refine ⟨?_, ?_⟩
      · rcases ho.1 with hmem | ⟨j, hj, hjc⟩
        · exact Or.inl hmem
        · exact Or.inr ⟨j, hj, by simpa [List.getElem_append_left (hj.trans hib)] using hjc⟩
      · rcases ho.2 with hmem | ⟨j, hj, hjc⟩
        · exact Or.inl hmem
        · exact Or.inr ⟨j, hj, by simpa [List.getElem_append_left (hj.trans hib)] using hjc⟩
    | weak A l hl =>
      rw [hst] at ho
      rcases ho with hmem | ⟨j, hj, hjc⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨j, hj, by simpa [List.getElem_append_left (hj.trans hib)] using hjc⟩
  · have hilast : i = base.length := by
      simp only [List.length_append, List.length_singleton] at hi
      omega
    have heqi : (base ++ [step])[i] = step := by simp [hilast]
    rw [heqi]
    cases step with
    | res A v hv1 hv2 =>
      dsimp only at hstep
      refine ⟨?_, ?_⟩
      · rcases hstep.1 with hmem | ⟨j, hj, hjc⟩
        · exact Or.inl hmem
        · exact Or.inr ⟨j, hilast ▸ hj, by simpa [List.getElem_append_left hj] using hjc⟩
      · rcases hstep.2 with hmem | ⟨j, hj, hjc⟩
        · exact Or.inl hmem
        · exact Or.inr ⟨j, hilast ▸ hj, by simpa [List.getElem_append_left hj] using hjc⟩
    | weak A l hl =>
      dsimp only at hstep
      rcases hstep with hmem | ⟨j, hj, hjc⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨j, hilast ▸ hj, by simpa [List.getElem_append_left hj] using hjc⟩

private theorem exists_weakening_chain {V : Type*} [DecidableEq V] (φ : List (FinClause V))
    {A B : FinClause V} (hAB : A ⊆ B) :
    ∀ k : ℕ, (B \ A).card = k →
    ∀ {base : List (ResWeakStep V)}, IsResWeakSeq φ base →
      (A ∈ φ ∨ ∃ (j : ℕ) (hj : j < base.length), base[j].concl = A) →
      ∃ ext : List (ResWeakStep V),
        ext.length ≤ k ∧
        IsResWeakSeq φ (base ++ ext) ∧
        (∀ s ∈ ext, s.concl.card ≤ B.card) ∧
        (B ∈ φ ∨ ∃ (j : ℕ) (hj : j < (base ++ ext).length), (base ++ ext)[j].concl = B) := by
  intro k
  induction k generalizing A with
  | zero =>
    intro hk base hbase hA
    have hBA : B \ A = ∅ := Finset.card_eq_zero.1 hk
    have heq : A = B := Finset.Subset.antisymm hAB (Finset.sdiff_eq_empty_iff_subset.1 hBA)
    subst heq
    exact ⟨[], by simp, by simpa using hbase, by simp, by simpa using hA⟩
  | succ k ih =>
    intro hk base hbase hA
    have hne : (B \ A).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨l, hl⟩ := hne
    obtain ⟨hlB, hlA⟩ := Finset.mem_sdiff.1 hl
    let A' := insert l A
    have hA'B : A' ⊆ B := Finset.insert_subset_iff.2 ⟨hlB, hAB⟩
    have hcard' : (B \ A').card = k := by
      have hsdiff : B \ A' = (B \ A).erase l := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, A']
        tauto
      rw [hsdiff, Finset.card_erase_of_mem hl, hk]
      omega
    let step1 : ResWeakStep V := .weak A l hlA
    let base1 := base ++ [step1]
    have hbase1 : IsResWeakSeq φ base1 := isResWeakSeq_append_single φ hbase step1 hA
    have hA'_in : A' ∈ φ ∨ ∃ (j : ℕ) (hj : j < base1.length), base1[j].concl = A' :=
      Or.inr ⟨base.length, by simp [base1], by simp [base1, step1, ResWeakStep.concl, A']⟩
    obtain ⟨ext', hlen', hseq', hcards', hfin'⟩ := ih hA'B hcard' hbase1 hA'_in
    have hseq'' : IsResWeakSeq φ (base ++ step1 :: ext') := by
      simpa [base1, List.append_assoc] using hseq'
    have hfin'' : B ∈ φ ∨ ∃ (j : ℕ) (hj : j < (base ++ step1 :: ext').length),
        (base ++ step1 :: ext')[j].concl = B := by
      rcases hfin' with hmem | ⟨j, hj, hjc⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨j, by simpa [base1, List.append_assoc] using hj,
          by simpa [base1, List.append_assoc] using hjc⟩
    refine ⟨step1 :: ext', by simp; omega, hseq'', ?_, hfin''⟩
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · simpa [step1, ResWeakStep.concl] using Finset.card_le_card hA'B
    · exact hcards' s hs

private theorem isResWeakSeq_take {V : Type*} [DecidableEq V] (φ : List (FinClause V))
    {steps : List (ResWeakStep V)} (hseq : IsResWeakSeq φ steps) (n : ℕ) :
    IsResWeakSeq φ (steps.take n) := by
  intro i hi
  have hi_len : i < steps.length :=
    lt_of_lt_of_le hi ((Nat.le_of_eq List.length_take).trans (min_le_right _ _))
  have hi_n : i < n :=
    lt_of_lt_of_le hi ((Nat.le_of_eq List.length_take).trans (min_le_left _ _))
  have heqi : (steps.take n)[i] = steps[i] := List.getElem_take
  rw [heqi]
  have horig := hseq i hi_len
  cases hst : steps[i] with
  | res A v hv1 hv2 =>
    rw [hst] at horig
    refine ⟨?_, ?_⟩
    · rcases horig.1 with hmem | ⟨j, hj, hjc⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨j, hj, by simpa [List.getElem_take] using hjc⟩
    · rcases horig.2 with hmem | ⟨j, hj, hjc⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨j, hj, by simpa [List.getElem_take] using hjc⟩
  | weak A l hl =>
    rw [hst] at horig
    rcases horig with hmem | ⟨j, hj, hjc⟩
    · exact Or.inl hmem
    · exact Or.inr ⟨j, hj, by simpa [List.getElem_take] using hjc⟩

private noncomputable def resWeakInitStep {V : Type*} (A : FinClause V) : AlgStep (Literal V) :=
  ⟨⟨(0 : WithTop ℚ), 0⟩, finClauseToI A⟩

private noncomputable def resWeakProofStep {V : Type*}
    (s : ℕ) (i : ℕ) (st : ResWeakStep V) : AlgStep (Literal V) :=
  let c : ℚ := ((i + 1 : ℚ) / (s + 1 : ℚ))
  match st with
  | .res A v _ _ => ⟨⟨(c : WithTop ℚ), ∑ l ∈ A, Finsupp.single l 1⟩, (X (v, true) +
    X (v, false), 1)⟩
  | .weak A l _ => ⟨⟨(c : WithTop ℚ), ∑ x ∈ A, Finsupp.single x 1⟩, (1, X l + X l.negate)⟩

private theorem tropTerm_zero_toPoly {V : Type*} :
    ({ coeff := (0 : WithTop ℚ), monom := 0 } : TropTerm V).toPoly = 1 := by
  simp [TropTerm.toPoly_def]

private theorem finClauseMono_insert {V : Type*} [DecidableEq V]
    (l : Literal V) {A : FinClause V} (hl : l ∉ A) :
    finClauseMono (insert l A) = X l * finClauseMono A := by
  simp [finClauseMono, Finset.prod_insert hl]

private theorem finClauseMono_ne_zero_monom {V : Type*} {A : FinClause V} (hA : A.Nonempty) :
    ∑ l ∈ A, Finsupp.single l (1 : ℕ) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := hA
  have hpos : 0 < (∑ x ∈ A, Finsupp.single x (1 : ℕ)) l := by
    induction A using Finset.induction with
    | empty => simp at hl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply]
      rcases Finset.mem_insert.1 hl with rfl | hls
      · simp
      · exact Nat.add_pos_right _ (ih hls)
  intro h0
  have hsum := congrArg (fun f : Literal V →₀ ℕ => f l) h0
  rw [hsum] at hpos
  simp at hpos

private theorem coeff_finClauseMono {V : Type*} [DecidableEq V] (A : FinClause V)
    (m : Literal V →₀ ℕ) :
    (finClauseMono A).coeff m = if m = ∑ l ∈ A, Finsupp.single l 1 then 1 else 0 := by
  rw [finClauseMono_monom_eq, MvPolynomial.coeff_monomial]
  simp [eq_comm]

private theorem resWeakInitStep_lhs_coeff {V : Type*} (A : FinClause V)
    (m : Literal V →₀ ℕ) :
    ((resWeakInitStep A).term.toPoly * (resWeakInitStep A).ineq.1).coeff m =
      @ite _ (m = 0) (Classical.propDecidable _) (ofRat 1) 0 := by
  classical
  simp only [resWeakInitStep, finClauseToI, tropTerm_zero_toPoly, one_mul, MvPolynomial.coeff_C]
  simp [eq_comm]

private theorem resWeakInitStep_rhs_coeff {V : Type*} [DecidableEq V] (A : FinClause V)
    (m : Literal V →₀ ℕ) :
    ((resWeakInitStep A).term.toPoly * (resWeakInitStep A).ineq.2).coeff m =
      if m = ∑ l ∈ A, Finsupp.single l 1 then ofRat 0 else 0 := by
  simp only [resWeakInitStep, finClauseToI, tropTerm_zero_toPoly, one_mul, coeff_finClauseMono]
  rfl

private theorem coeff_mul_monom_finClause {V : Type*} [DecidableEq V]
    (c : ℚ) (A : FinClause V) (l : Literal V) (hl : l ∉ A) (m : Literal V →₀ ℕ) :
    (({ coeff := (c : WithTop ℚ), monom := ∑ x ∈ A, Finsupp.single x 1 } :
        TropTerm (Literal V)).toPoly * X l).coeff m =
      if m = ∑ x ∈ insert l A, Finsupp.single x 1 then ofRat c else 0 := by
  have ht : ({ coeff := (c : WithTop ℚ), monom := ∑ x ∈ A, Finsupp.single x 1 } :
      TropTerm (Literal V)).toPoly =
      C (ofRat c) * finClauseMono A := by
    rw [TropTerm.toPoly_def, finClauseMono_monom_eq, C_mul_monomial, mul_one]
    rfl
  rw [ht, mul_assoc, ← mul_comm (X l) (finClauseMono A), ← finClauseMono_insert l hl,
    finClauseMono_monom_eq, C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  simp [eq_comm]

private theorem resWeakProofStep_lhs_coeff {V : Type*} [DecidableEq V]
    (s i : ℕ) (st : ResWeakStep V) (m : Literal V →₀ ℕ) :
    ((resWeakProofStep s i st).term.toPoly * (resWeakProofStep s i st).ineq.1).coeff m =
      let c : ℚ := ((i + 1 : ℚ) / (s + 1 : ℚ))
      match st with
      | .res A v _ _ =>
          if m = ∑ l ∈ insert (v, true) A, Finsupp.single l 1 ∨
             m = ∑ l ∈ insert (v, false) A, Finsupp.single l 1
          then ofRat c else 0
      | .weak A _ _ =>
          if m = ∑ l ∈ A, Finsupp.single l 1 then ofRat c else 0 := by
  classical
  cases st with
  | res A v hv1 hv2 =>
    dsimp only [resWeakProofStep]
    rw [mul_add, trop_coeff_add, coeff_mul_monom_finClause _ A _ hv1,
      coeff_mul_monom_finClause _ A _ hv2]
    change min (if m = ∑ l ∈ insert (v, true) A, Finsupp.single l 1 then ofRat _ else 0)
      (if m = ∑ l ∈ insert (v, false) A, Finsupp.single l 1 then ofRat _ else 0) = _
    by_cases h1 : m = ∑ l ∈ insert (v, true) A, Finsupp.single l 1 <;>
      by_cases h2 : m = ∑ l ∈ insert (v, false) A, Finsupp.single l 1
    · simp only [eq_true h1, eq_true h2, ↓reduceIte, or_self, min_self]
    · simp only [eq_true h1, eq_false h2, ↓reduceIte, true_or]
      exact min_eq_left (MinTropical.le_zero _)
    · simp only [eq_false h1, eq_true h2, ↓reduceIte, or_true]
      exact min_eq_right (MinTropical.le_zero _)
    · simp only [eq_false h1, eq_false h2, ↓reduceIte, or_self, min_self]
  | weak A l hl =>
    dsimp only [resWeakProofStep]
    rw [mul_one, TropTerm.toPoly_def, MvPolynomial.coeff_monomial]
    simp [eq_comm]; rfl

private theorem resWeakProofStep_rhs_coeff_le {V : Type*} [DecidableEq V]
    (s i : ℕ) (st : ResWeakStep V) :
    ((resWeakProofStep s i st).term.toPoly * (resWeakProofStep s i st).ineq.2).coeff
        (∑ l ∈ st.concl, Finsupp.single l 1) ≤
      ofRat ((i + 1 : ℚ) / (s + 1 : ℚ)) := by
  classical
  cases st with
  | res A v hv1 hv2 =>
    simp only [resWeakProofStep, ResWeakStep.concl, mul_one, TropTerm.toPoly_def,
      MvPolynomial.coeff_monomial, ↓reduceIte]
    rfl
  | weak A l hl =>
    dsimp only [resWeakProofStep, ResWeakStep.concl]
    rw [mul_add, trop_coeff_add]
    refine (min_le_left _ _).trans_eq ?_
    simp [coeff_mul_monom_finClause _ A l hl]

private theorem exists_mem_coeff_list_sum_trop {V : Type*} (l : List (TropPoly V)) (m : V →₀ ℕ)
    (hne : l.sum.coeff m ≠ 0) : ∃ p ∈ l, p.coeff m = l.sum.coeff m := by
  induction l with
  | nil => simp at hne
  | cons a t ih =>
    rw [List.sum_cons, trop_coeff_add] at hne ⊢
    change min (a.coeff m) (t.sum.coeff m) ≠ 0 at hne
    change ∃ p ∈ a :: t, p.coeff m = min (a.coeff m) (t.sum.coeff m)
    rcases le_total (a.coeff m) (t.sum.coeff m) with hle | hle
    · rw [min_eq_left hle]
      exact ⟨a, List.mem_cons_self, rfl⟩
    · rw [min_eq_right hle]
      have htne : t.sum.coeff m ≠ 0 := by
        intro h0
        have : min (a.coeff m) (t.sum.coeff m) = 0 := by rw [min_eq_right hle, h0]
        exact hne this
      obtain ⟨p, hp, hpeq⟩ := ih htne
      exact ⟨p, List.mem_cons_of_mem _ hp, hpeq⟩

private theorem list_sum_coeff_le_of_mem {V : Type*} {l : List (TropPoly V)} {p : TropPoly V}
    (hp : p ∈ l) (m : V →₀ ℕ) : l.sum.coeff m ≤ p.coeff m := by
  induction l with
  | nil => cases hp
  | cons a t ih =>
    rw [List.sum_cons, trop_coeff_add]
    rcases List.mem_cons.1 hp with rfl | hp
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hp)

private theorem finset_sum_single_degTr {V : Type*} (q : WithTop ℚ) (A : FinClause V) :
    ({ coeff := q, monom := ∑ l ∈ A, Finsupp.single l 1 } : TropTerm (Literal V)).degTr ≤
      A.card := by
  classical
  induction A using Finset.induction with
  | empty => simp [TropTerm.degTr_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    simp only [TropTerm.degTr_def] at ih ⊢
    rw [Finsupp.sum_add_index' (by simp) (by intros; simp), Finsupp.sum_single_index rfl]
    omega

private theorem initSteps_lhs_coeff_zero {V : Type*} (φ : List (FinClause V)) (hφ : φ ≠ []) :
    ((φ.map resWeakInitStep).map fun st : AlgStep (Literal V) =>
      st.term.toPoly * st.ineq.1).sum.coeff 0 = ofRat 1 := by
  induction φ with
  | nil => exact absurd rfl hφ
  | cons A t ih =>
    cases t with
    | nil => simp [resWeakInitStep_lhs_coeff]
    | cons B t' =>
      rw [List.map_cons, List.map_cons, List.sum_cons, trop_coeff_add]
      change min (((resWeakInitStep A).term.toPoly * (resWeakInitStep A).ineq.1).coeff 0)
        (((List.map resWeakInitStep (B :: t')).map fun st : AlgStep (Literal V) =>
          st.term.toPoly * st.ineq.1).sum.coeff 0) = ofRat 1
      rw [resWeakInitStep_lhs_coeff A 0, ih (List.cons_ne_nil _ _)]
      simp

/-- **Theorem 21 (FinClause / Res-with-weakening form)**: `MP-NSR` polynomially simulates daglike
Resolution with weakening `(5)–(6)` from Section 6.1. Every step has polynomial size, degree
bounded by the maximum clause size + 1, and coefficient bit-sizes `O(log s)`. -/
theorem theorem21_mpnsr_simulates_resWeak {V : Type*} [DecidableEq V]
    (φ : List (FinClause V)) (steps : List (ResWeakStep V))
    (hseq : IsResWeakSeq φ steps)
    (hbot : (∅ : FinClause V) ∈ φ ∨ ∃ (j : ℕ) (hj : j < steps.length), steps[j].concl = ∅)
    {w : ℕ} (hφw : ∀ A ∈ φ, A.card ≤ w) (hsw : ∀ st ∈ steps, st.concl.card ≤ w) :
    ∃ comb : AlgCombination (Literal V),
      IsMPNSRefutation (Finset.image finClauseToI φ.toFinset ∪ bool01Axioms V) comb ∧
      comb.size ≤ φ.length + steps.length ∧
      (∀ st ∈ comb.steps,
        st.term.degTr ≤ w + 1 ∧ degTr st.ineq.1 ≤ w + 1 ∧ degTr st.ineq.2 ≤ w + 1) ∧
      (∀ st ∈ comb.steps, ∀ c : ℚ, st.term.coeff = (c : WithTop ℚ) →
        ratBitSize c ≤ 2 * (steps.length + 1).size) := by
  classical
  by_cases hemp : (∅ : FinClause V) ∈ φ
  · let comb : AlgCombination (Literal V) := ⟨[resWeakInitStep ∅], by simp⟩
    refine ⟨comb, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro s hs
      simp only [comb, List.mem_singleton] at hs
      rw [hs]
      exact subset_mpnsSystem _ (Or.inl (Finset.mem_coe.2 (Finset.mem_image.2
        ⟨∅, List.mem_toFinset.2 hemp, rfl⟩)))
    · rw [strictSucc_iff]
      intro m hm
      have hm0 : m = 0 := by
        by_contra hne
        apply hm
        simp [comb, AlgCombination.lhs_def, resWeakInitStep_lhs_coeff, hne]
      subst hm0
      simp only [comb, AlgCombination.lhs_def, AlgCombination.rhs_def, List.map_singleton,
        List.sum_singleton, resWeakInitStep_lhs_coeff, resWeakInitStep_rhs_coeff, ↓reduceIte,
        Finset.sum_empty]
      exact ofRat_lt_ofRat.2 one_pos
    · simp [comb, AlgCombination.rhs_def, resWeakInitStep, finClauseToI, finClauseMono,
        tropTerm_zero_toPoly]
    · simp only [comb, AlgCombination.size_def, List.length_singleton]
      have hpos : 0 < φ.length := List.length_pos_of_mem hemp
      omega
    · intro s hs
      simp only [comb, List.mem_singleton] at hs
      rw [hs, resWeakInitStep, TropTerm.degTr_def, finClauseToI, finClauseMono]
      simp [degTr_def]
    · intro s hs c hc
      simp only [comb, List.mem_singleton] at hs
      rw [hs, resWeakInitStep] at hc
      obtain rfl : c = 0 := by exact_mod_cast (WithTop.coe_inj.1 hc.symm)
      have hsz_pos : 0 < (steps.length + 1).size := Nat.size_pos.2 (Nat.succ_pos _)
      simp only [ratBitSize_def, Rat.num_zero, Int.natAbs_zero, Nat.size_zero, Rat.den_zero,
        Nat.size_one]
      omega
  · have hex : ∃ n : ℕ, ∃ hn : n < steps.length, steps[n].concl = ∅ := by
      rcases hbot with hmem | ⟨j, hj, hconcl⟩
      · exact absurd hmem hemp
      · exact ⟨j, hj, hconcl⟩
    let k : ℕ := Nat.find hex
    have hk_spec : ∃ hk : k < steps.length, steps[k].concl = ∅ := Nat.find_spec hex
    let hk_len : k < steps.length := hk_spec.1
    let hk_concl : steps[k].concl = ∅ := hk_spec.2
    let steps' := steps.take (k + 1)
    have hsteps'_len : steps'.length = k + 1 := by
      simp [steps', List.length_take, Nat.min_eq_left (by omega : k + 1 ≤ steps.length)]
    have hseq' : IsResWeakSeq φ steps' := isResWeakSeq_take φ hseq (k + 1)
    have hne_prem : ∀ (i : ℕ) (hi : i < steps'.length),
        match steps'[i] with
        | .res _ _ _ _ => True
        | .weak A _ _ => A.Nonempty := by
      intro i hi
      cases hst : steps'[i] with
      | res A v hv1 hv2 => trivial
      | weak A l hl =>
        dsimp only
        rw [Finset.nonempty_iff_ne_empty]
        intro hA0
        have hi_seq := hseq' i hi
        rw [hst] at hi_seq
        rcases hi_seq with hmem | ⟨j, hj, hjc⟩
        · exact hemp (hA0 ▸ hmem)
        · have hj_lt : j < k := by
            rw [hsteps'_len] at hi
            omega
          have hj_len : j < steps.length := hj_lt.trans hk_len
          have hjc' : steps[j].concl = ∅ := by
            have hget : steps'[j]'(hj.trans hi) = steps[j] := List.getElem_take
            rw [← hget]
            exact hjc.trans hA0
          exact Nat.find_min hex hj_lt ⟨hj_len, hjc'⟩
    have hconcl_last : steps'[k]'(by rw [hsteps'_len]; omega) = steps[k] := List.getElem_take
    have hphi_ne : φ ≠ [] := by
      intro h0
      have hi0 := hseq' 0 (by rw [hsteps'_len]; omega)
      cases hst : steps'[0] with
      | res A v hv1 hv2 =>
        rw [hst] at hi0
        rcases hi0.1 with hmem | ⟨j, hj, _⟩
        · simp [h0] at hmem
        · omega
      | weak A l hl =>
        rw [hst] at hi0
        rcases hi0 with hmem | ⟨j, hj, _⟩
        · simp [h0] at hmem
        · omega
    let s : ℕ := steps'.length
    let initSteps : List (AlgStep (Literal V)) := φ.map resWeakInitStep
    let proofSteps : List (AlgStep (Literal V)) :=
      (List.finRange s).map fun i => resWeakProofStep s i.1 steps'[i.1]
    have hcomb_ne : initSteps ++ proofSteps ≠ [] := by
      intro h
      rw [List.append_eq_nil_iff, List.map_eq_nil_iff] at h
      exact hphi_ne h.1
    let comb : AlgCombination (Literal V) := ⟨initSteps ++ proofSteps, hcomb_ne⟩
    refine ⟨comb, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro st hst
      rw [List.mem_append] at hst
      rcases hst with hinit | hproof
      · rw [List.mem_map] at hinit
        obtain ⟨A, hA, rfl⟩ := hinit
        exact subset_mpnsSystem _ (Or.inl (Finset.mem_coe.2 (Finset.mem_image.2
          ⟨A, List.mem_toFinset.2 hA, rfl⟩)))
      · rw [List.mem_map] at hproof
        obtain ⟨i, _, rfl⟩ := hproof
        cases hst' : steps'[i.1] with
        | res A v hv1 hv2 =>
          exact subset_mpnsSystem _ (Or.inr ⟨v, Or.inr (Or.inr (Or.inl rfl))⟩)
        | weak A l hl =>
          exact subset_mpnsSystem _ (Or.inr (mem_bool01Axioms_le_add l))
    · rw [strictSucc_iff]
      intro m hm
      dsimp only [comb, AlgCombination.lhs_def, AlgCombination.rhs_def] at hm ⊢
      by_cases hm0 : m = 0
      · subst hm0
        have hproof0 :
            ∀ p ∈ proofSteps.map fun st : AlgStep (Literal V) => st.term.toPoly * st.ineq.1,
              p.coeff 0 = 0 := by
          intro p hp
          rw [List.mem_map] at hp
          obtain ⟨st, hst, rfl⟩ := hp
          rw [List.mem_map] at hst
          obtain ⟨i, _, rfl⟩ := hst
          have hne := hne_prem i.1 i.isLt
          cases hst' : steps'[i.1] with
          | res A v hv1 hv2 =>
            rw [resWeakProofStep_lhs_coeff]
            have h1 : (∑ l ∈ insert (v, true) A, Finsupp.single l (1 : ℕ)) ≠ 0 :=
              finClauseMono_ne_zero_monom (Finset.insert_nonempty _ _)
            have h2 : (∑ l ∈ insert (v, false) A, Finsupp.single l (1 : ℕ)) ≠ 0 :=
              finClauseMono_ne_zero_monom (Finset.insert_nonempty _ _)
            have hnot : ¬ (0 = ∑ l ∈ insert (v, true) A, Finsupp.single l 1 ∨
                0 = ∑ l ∈ insert (v, false) A, Finsupp.single l 1) := by
              rintro (h | h)
              · exact h1 h.symm
              · exact h2 h.symm
            simp [hnot]
          | weak A l hl =>
            rw [resWeakProofStep_lhs_coeff]
            rw [hst'] at hne
            have h1 : (∑ x ∈ A, Finsupp.single x (1 : ℕ)) ≠ 0 := finClauseMono_ne_zero_monom hne
            have hnot : (0 : Literal V →₀ ℕ) ≠ ∑ x ∈ A, Finsupp.single x 1 := fun h => h1 h.symm
            simp [hnot]
        have hlhs0 :
            ((initSteps ++ proofSteps).map fun st : AlgStep (Literal V) =>
              st.term.toPoly * st.ineq.1).sum.coeff 0 = ofRat 1 := by
          rw [List.map_append, List.sum_append, trop_coeff_add]
          have hpr_gen : ∀ l : List (AlgStep (Literal V)),
              (∀ p ∈ l.map fun st : AlgStep (Literal V) => st.term.toPoly * st.ineq.1,
                p.coeff 0 = 0) →
              (l.map fun st : AlgStep (Literal V) => st.term.toPoly * st.ineq.1).sum.coeff 0 =
                0 := by
            intro l hl
            induction l with
            | nil => simp
            | cons a t ih =>
              rw [List.map_cons, List.sum_cons, trop_coeff_add]
              have ha0 := hl _ (List.mem_map_of_mem List.mem_cons_self)
              have ht0 := ih fun p hp => by
                rw [List.mem_map] at hp
                obtain ⟨q, hq, rfl⟩ := hp
                exact hl _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hq))
              change min ((a.term.toPoly * a.ineq.1).coeff 0)
                ((t.map fun st : AlgStep (Literal V) => st.term.toPoly * st.ineq.1).sum.coeff 0) =
                0
              rw [ha0, ht0, min_self]
          have hpr := hpr_gen proofSteps hproof0
          have hinit_le : (initSteps.map fun st : AlgStep (Literal V) =>
              st.term.toPoly * st.ineq.1).sum.coeff 0 = ofRat 1 :=
            initSteps_lhs_coeff_zero φ hphi_ne
          change min
              ((initSteps.map fun st : AlgStep (Literal V) => st.term.toPoly * st.ineq.1).sum.coeff
                0)
              ((proofSteps.map fun st : AlgStep (Literal V) =>
                st.term.toPoly * st.ineq.1).sum.coeff 0) =
            ofRat 1
          rw [hinit_le, hpr]
          exact min_eq_left (MinTropical.le_zero _)
        change ((initSteps ++ proofSteps).map fun st : AlgStep (Literal V) =>
            st.term.toPoly * st.ineq.2).sum.coeff 0 <
          ((initSteps ++ proofSteps).map fun st : AlgStep (Literal V) =>
            st.term.toPoly * st.ineq.1).sum.coeff 0
        rw [hlhs0]
        let lastIdx : Fin s := ⟨k, by simp [s, hsteps'_len]⟩
        have hmem_last :
            (resWeakProofStep s k steps'[lastIdx.1]).term.toPoly *
              (resWeakProofStep s k steps'[lastIdx.1]).ineq.2 ∈
            (initSteps ++ proofSteps).map fun st : AlgStep (Literal V) =>
              st.term.toPoly * st.ineq.2 :=
          List.mem_map_of_mem
            (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange lastIdx)))
        have hle_last := list_sum_coeff_le_of_mem hmem_last 0
        have hconcl_last' : steps'[lastIdx.1].concl = ∅ := by
          dsimp only [lastIdx]
          rw [hconcl_last]
          exact hk_concl
        have hrhs_last := resWeakProofStep_rhs_coeff_le s k steps'[lastIdx.1]
        rw [hconcl_last', Finset.sum_empty] at hrhs_last
        have hlt_c : ofRat ((k + 1 : ℚ) / (s + 1 : ℚ)) < ofRat 1 := by
          rw [ofRat_lt_ofRat, div_lt_iff₀ (by exact_mod_cast Nat.succ_pos s), one_mul]
          have : k < s := by simp [s, hsteps'_len]
          exact_mod_cast (by omega : k + 1 < s + 1)
        exact (hle_last.trans hrhs_last).trans_lt hlt_c
      · change ((initSteps ++ proofSteps).map fun st : AlgStep (Literal V) =>
            st.term.toPoly * st.ineq.2).sum.coeff m <
          ((initSteps ++ proofSteps).map fun st : AlgStep (Literal V) =>
            st.term.toPoly * st.ineq.1).sum.coeff m
        obtain ⟨p, hp_mem, hp_eq⟩ := exists_mem_coeff_list_sum_trop
          ((initSteps ++ proofSteps).map fun st : AlgStep (Literal V) =>
            st.term.toPoly * st.ineq.1) m hm
        rw [← hp_eq]
        rw [List.mem_map] at hp_mem
        obtain ⟨st, hst_mem, rfl⟩ := hp_mem
        rw [List.mem_append] at hst_mem
        rcases hst_mem with hinit | hproof
        · rw [List.mem_map] at hinit
          obtain ⟨A, _, rfl⟩ := hinit
          exfalso
          have h0 : ((resWeakInitStep A).term.toPoly * (resWeakInitStep A).ineq.1).coeff m = 0 := by
            simp [resWeakInitStep_lhs_coeff, hm0]
          rw [h0] at hp_eq
          exact hm hp_eq.symm
        · rw [List.mem_map] at hproof
          obtain ⟨i, _, rfl⟩ := hproof
          have hne_val : ((resWeakProofStep s i.1 steps'[i.1]).term.toPoly *
              (resWeakProofStep s i.1 steps'[i.1]).ineq.1).coeff m ≠ 0 := by
            simpa [hp_eq] using hm
          have hprem : ∃ B : FinClause V,
              (B ∈ φ ∨ ∃ (j : ℕ) (hj : j < i.1), (steps'[j]'(hj.trans i.isLt)).concl = B) ∧
              m = ∑ l ∈ B, Finsupp.single l 1 ∧
              ((resWeakProofStep s i.1 steps'[i.1]).term.toPoly *
                (resWeakProofStep s i.1 steps'[i.1]).ineq.1).coeff m =
                ofRat ((i.1 + 1 : ℚ) / (s + 1 : ℚ)) := by
            have hi := hseq' i.1 i.isLt
            cases hst' : steps'[i.1] with
            | res A v hv1 hv2 =>
              rw [hst'] at hi
              rw [resWeakProofStep_lhs_coeff] at hne_val ⊢
              by_cases h1 : m = ∑ l ∈ insert (v, true) A, Finsupp.single l 1
              · refine ⟨insert (v, true) A, hi.1, h1, ?_⟩
                simp [h1]
              · by_cases h2 : m = ∑ l ∈ insert (v, false) A, Finsupp.single l 1
                · refine ⟨insert (v, false) A, hi.2, h2, ?_⟩
                  simp [h2]
                · simp [hst', h1, h2] at hne_val
            | weak A l hl =>
              rw [hst'] at hi
              rw [resWeakProofStep_lhs_coeff] at hne_val ⊢
              by_cases hmB : m = ∑ l ∈ A, Finsupp.single l 1
              · refine ⟨A, hi, hmB, ?_⟩
                simp [hmB]
              · simp [hst', hmB] at hne_val
          obtain ⟨B, hB_in, hmB, hval⟩ := hprem
          rw [hval]
          rcases hB_in with hBφ | ⟨j, hj_lt, hj_concl⟩
          · have hmemB : (resWeakInitStep B).term.toPoly * (resWeakInitStep B).ineq.2 ∈
                (initSteps ++ proofSteps).map fun st : AlgStep (Literal V) =>
                  st.term.toPoly * st.ineq.2 :=
              List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hBφ))
            have hle := list_sum_coeff_le_of_mem hmemB m
            rw [resWeakInitStep_rhs_coeff] at hle
            simp only [hmB, ↓reduceIte] at hle
            rw [← hmB] at hle
            have hlt : ofRat (0 : ℚ) < ofRat ((i.1 + 1 : ℚ) / (s + 1 : ℚ)) := by
              rw [ofRat_lt_ofRat]
              exact div_pos (by exact_mod_cast Nat.succ_pos i.1) (by exact_mod_cast Nat.succ_pos s)
            exact hle.trans_lt hlt
          · let jFin : Fin s := ⟨j, hj_lt.trans i.isLt⟩
            have hmemJ : (resWeakProofStep s jFin.1 steps'[jFin.1]).term.toPoly *
                (resWeakProofStep s jFin.1 steps'[jFin.1]).ineq.2 ∈
                (initSteps ++ proofSteps).map fun st : AlgStep (Literal V) =>
                  st.term.toPoly * st.ineq.2 :=
              List.mem_map_of_mem
                (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange jFin)))
            have hle := list_sum_coeff_le_of_mem hmemJ m
            have hrhs_j := resWeakProofStep_rhs_coeff_le s jFin.1 steps'[jFin.1]
            dsimp only [jFin] at hrhs_j
            rw [hj_concl, ← hmB] at hrhs_j
            have hlt : ofRat ((j + 1 : ℚ) / (s + 1 : ℚ)) <
                ofRat ((i.1 + 1 : ℚ) / (s + 1 : ℚ)) := by
              rw [ofRat_lt_ofRat]
              exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : j + 1 < i.1 + 1))
                (by exact_mod_cast Nat.succ_pos s)
            exact (hle.trans hrhs_j).trans_lt hlt
    · dsimp only [comb, AlgCombination.rhs_def]
      rw [MvPolynomial.mem_support_iff]
      intro hz0
      let lastIdx : Fin s := ⟨k, by simp [s, hsteps'_len]⟩
      have hmem_last : (resWeakProofStep s k steps'[lastIdx.1]).term.toPoly *
          (resWeakProofStep s k steps'[lastIdx.1]).ineq.2 ∈
          (initSteps ++ proofSteps).map fun st : AlgStep (Literal V) =>
            st.term.toPoly * st.ineq.2 :=
        List.mem_map_of_mem
          (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange lastIdx)))
      have hle_last := list_sum_coeff_le_of_mem hmem_last 0
      have hconcl_last' : steps'[lastIdx.1].concl = ∅ := by
        dsimp only [lastIdx]; rw [hconcl_last]; exact hk_concl
      have hrhs_last := resWeakProofStep_rhs_coeff_le s k steps'[lastIdx.1]
      rw [hconcl_last', Finset.sum_empty] at hrhs_last
      rw [hz0] at hle_last
      have hc0 := le_antisymm (MinTropical.le_zero (ofRat ((k + 1 : ℚ) / (s + 1 : ℚ))))
        (hle_last.trans hrhs_last)
      exact absurd hc0 (ofRat_ne_zero _)
    · simp only [comb, AlgCombination.size_def, List.length_append, initSteps, proofSteps,
        List.length_map, List.length_finRange]
      have hs_le : s ≤ steps.length := by simp [s, hsteps'_len]; omega
      omega
    · intro st hst
      rw [List.mem_append] at hst
      rcases hst with hinit | hproof
      · rw [List.mem_map] at hinit
        obtain ⟨A, hA, rfl⟩ := hinit
        have hAw := hφw A hA
        have hdegA : degTr (finClauseMono A) ≤ w + 1 := (degTr_finClauseMono A).trans (by omega)
        refine ⟨by simp [resWeakInitStep, TropTerm.degTr_def], ?_, hdegA⟩
        simp [resWeakInitStep, finClauseToI, degTr_def]
      · rw [List.mem_map] at hproof
        obtain ⟨i, _, rfl⟩ := hproof
        have hi_mem : steps'[i.1] ∈ steps := List.mem_of_mem_take (List.getElem_mem _)
        have hiw := hsw _ hi_mem
        cases hst' : steps'[i.1] with
        | res A v hv1 hv2 =>
          rw [hst'] at hiw
          simp only [resWeakProofStep, ResWeakStep.concl] at hiw ⊢
          have hdeg_term := (finset_sum_single_degTr
            (((i.1 + 1 : ℚ) / (s + 1 : ℚ)) : WithTop ℚ) A).trans (by omega : A.card ≤ w + 1)
          refine ⟨hdeg_term, ?_, ?_⟩
          · refine (MvPolynomial.totalDegree_add _ _).trans ?_
            have hX1 : (X (v, true) : TropPoly (Literal V)).totalDegree ≤ 1 := by
              rw [MvPolynomial.X]
              exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp)
            have hX2 : (X (v, false) : TropPoly (Literal V)).totalDegree ≤ 1 := by
              rw [MvPolynomial.X]
              exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp)
            exact max_le (hX1.trans (by omega)) (hX2.trans (by omega))
          · simp [degTr_def]
        | weak A l hl =>
          rw [hst'] at hiw
          simp only [resWeakProofStep, ResWeakStep.concl,
            Finset.card_insert_of_notMem hl] at hiw ⊢
          have hdeg_term := (finset_sum_single_degTr
            (((i.1 + 1 : ℚ) / (s + 1 : ℚ)) : WithTop ℚ) A).trans (by omega : A.card ≤ w + 1)
          refine ⟨hdeg_term, by simp [degTr_def], ?_⟩
          refine (MvPolynomial.totalDegree_add _ _).trans ?_
          have hX1 : (X l : TropPoly (Literal V)).totalDegree ≤ 1 := by
            rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp)
          have hX2 : (X l.negate : TropPoly (Literal V)).totalDegree ≤ 1 := by
            rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp)
          exact max_le (hX1.trans (by omega)) (hX2.trans (by omega))
    · intro st hst c hc
      rw [List.mem_append] at hst
      rcases hst with hinit | hproof
      · rw [List.mem_map] at hinit
        obtain ⟨A, _, rfl⟩ := hinit
        simp only [resWeakInitStep] at hc
        obtain rfl : c = 0 := by exact_mod_cast (WithTop.coe_inj.1 hc.symm)
        have hsz_pos : 0 < (steps.length + 1).size := Nat.size_pos.2 (Nat.succ_pos _)
        simp only [ratBitSize_def, Rat.num_zero, Int.natAbs_zero, Nat.size_zero, Rat.den_zero,
          Nat.size_one]
        omega
      · rw [List.mem_map] at hproof
        obtain ⟨i, _, rfl⟩ := hproof
        have hc_eq : c = ((i.1 + 1 : ℚ) / (s + 1 : ℚ)) := by
          cases hst' : steps'[i.1] <;> simp only [resWeakProofStep, hst'] at hc <;>
            exact_mod_cast (WithTop.coe_inj.1 hc.symm)
        rw [hc_eq]
        have hle_sz := ratBitSize_nonneg_nat_div (i.1 + 1) (s + 1) (Nat.succ_pos s)
        push_cast at hle_sz
        have hi_le : (i.1 + 1).size ≤ (steps.length + 1).size :=
          nat_size_mono (by have := i.isLt; simp only [s, hsteps'_len] at *; omega)
        have hs_le : (s + 1).size ≤ (steps.length + 1).size :=
          nat_size_mono (by simp only [s, hsteps'_len]; omega)
        omega

private theorem cnfProofToResWeak {V : Type*} [DecidableEq V] (φ : CNF V)
    {ls : List (Clause V)} (hproof : φ.IsProof ls) {w : ℕ} (hw : ∀ c ∈ ls, c.width ≤ w) :
    ∃ steps : List (ResWeakStep V),
      IsResWeakSeq (φ.map List.toFinset) steps ∧
      (∀ c ∈ ls, c.toFinset ∈ φ.map List.toFinset ∨
        ∃ (j : ℕ) (hj : j < steps.length), steps[j].concl = c.toFinset) ∧
      steps.length ≤ ls.length * (2 * w + 3) ∧
      (∀ st ∈ steps, st.concl.card ≤ w + 1) := by
  induction hproof with
  | nil =>
    exact ⟨[], fun _ hi => absurd hi (by simp), by simp, by simp, by simp⟩
  | @mem ls c h hc ih =>
    obtain ⟨steps, hseq, hls, hlen, hcard⟩ := ih fun d hd => hw d (List.mem_cons_of_mem _ hd)
    refine ⟨steps, hseq, fun d hd => ?_, hlen.trans (by simp [Nat.add_mul]), hcard⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact Or.inl (List.mem_map_of_mem hc)
    · exact hls d hd
  | @resolvent ls c₁ c₂ v h h₁ h₂ _ _ ih =>
    obtain ⟨steps, hseq, hls, hlen, hcard⟩ := ih fun d hd => hw d (List.mem_cons_of_mem _ hd)
    let R : FinClause V := (c₁.resolvent c₂ v).toFinset
    have hRw : R.card ≤ w := hw _ List.mem_cons_self
    let A₁ : FinClause V := c₁.toFinset
    let A₂ : FinClause V := c₂.toFinset
    have hA1 : A₁ ∈ φ.map List.toFinset ∨ ∃ (j : ℕ) (hj : j < steps.length), steps[j].concl = A₁ :=
      hls c₁ h₁
    have hA2 : A₂ ∈ φ.map List.toFinset ∨ ∃ (j : ℕ) (hj : j < steps.length), steps[j].concl = A₂ :=
      hls c₂ h₂
    by_cases hv1R : (v, true) ∈ R
    · have hsub : A₁ ⊆ R := by
        intro l hl
        by_cases hlv : l = (v, true)
        · exact hlv ▸ hv1R
        · exact List.mem_toFinset.2 (Clause.mem_resolvent.2
            (Or.inl ⟨List.mem_toFinset.1 hl, hlv⟩))
      obtain ⟨ext, hex_len, hex_seq, hex_card, hex_fin⟩ :=
        exists_weakening_chain (φ.map List.toFinset) hsub (R \ A₁).card rfl hseq hA1
      have hdiff_le : (R \ A₁).card ≤ w := (Finset.card_le_card Finset.sdiff_subset).trans hRw
      refine ⟨steps ++ ext, hex_seq, fun d hd => ?_, ?_, ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact hex_fin
        · rcases hls d hd with hmem | ⟨j, hj, hjc⟩
          · exact Or.inl hmem
          · exact Or.inr ⟨j, hj.trans_le (by simp),
            by simpa [List.getElem_append_left hj] using hjc⟩
      · calc (steps ++ ext).length = steps.length + ext.length := List.length_append
          _ ≤ ls.length * (2 * w + 3) + (R \ A₁).card := Nat.add_le_add hlen hex_len
          _ ≤ ls.length * (2 * w + 3) + (2 * w + 3) := Nat.add_le_add_left (by omega) _
          _ = (c₁.resolvent c₂ v :: ls).length * (2 * w + 3) := by
            simp only [List.length_cons]; ring
      · intro st hst
        rw [List.mem_append] at hst
        rcases hst with hs1 | hs2
        · exact hcard st hs1
        · exact (hex_card st hs2).trans (by omega)
    · by_cases hv2R : (v, false) ∈ R
      · have hsub : A₂ ⊆ R := by
          intro l hl
          by_cases hlv : l = (v, false)
          · exact hlv ▸ hv2R
          · exact List.mem_toFinset.2 (Clause.mem_resolvent.2
              (Or.inr ⟨List.mem_toFinset.1 hl, hlv⟩))
        obtain ⟨ext, hex_len, hex_seq, hex_card, hex_fin⟩ :=
          exists_weakening_chain (φ.map List.toFinset) hsub (R \ A₂).card rfl hseq hA2
        have hdiff_le : (R \ A₂).card ≤ w := (Finset.card_le_card Finset.sdiff_subset).trans hRw
        refine ⟨steps ++ ext, hex_seq, fun d hd => ?_, ?_, ?_⟩
        · rcases List.mem_cons.1 hd with rfl | hd
          · exact hex_fin
          · rcases hls d hd with hmem | ⟨j, hj, hjc⟩
            · exact Or.inl hmem
            · exact Or.inr ⟨j, hj.trans_le (by simp),
                by simpa [List.getElem_append_left hj] using hjc⟩
        · calc (steps ++ ext).length = steps.length + ext.length := List.length_append
            _ ≤ ls.length * (2 * w + 3) + (R \ A₂).card := Nat.add_le_add hlen hex_len
            _ ≤ ls.length * (2 * w + 3) + (2 * w + 3) := Nat.add_le_add_left (by omega) _
            _ = (c₁.resolvent c₂ v :: ls).length * (2 * w + 3) := by
              simp only [List.length_cons]; ring
        · intro st hst
          rw [List.mem_append] at hst
          rcases hst with hs1 | hs2
          · exact hcard st hs1
          · exact (hex_card st hs2).trans (by omega)
      · let B₁ : FinClause V := insert (v, true) R
        let B₂ : FinClause V := insert (v, false) R
        have hsub1 : A₁ ⊆ B₁ := by
          intro l hl
          by_cases hlv : l = (v, true)
          · exact hlv ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (Clause.mem_resolvent.2
              (Or.inl ⟨List.mem_toFinset.1 hl, hlv⟩)))
        obtain ⟨ext₁, hex1_len, hex1_seq, hex1_card, hex1_fin⟩ :=
          exists_weakening_chain (φ.map List.toFinset) hsub1 (B₁ \ A₁).card rfl hseq hA1
        have hA2_1 : A₂ ∈ φ.map List.toFinset ∨
            ∃ (j : ℕ) (hj : j < (steps ++ ext₁).length), (steps ++ ext₁)[j].concl = A₂ := by
          rcases hA2 with hmem | ⟨j, hj, hjc⟩
          · exact Or.inl hmem
          · exact Or.inr ⟨j, hj.trans_le (by simp),
            by simpa [List.getElem_append_left hj] using hjc⟩
        have hsub2 : A₂ ⊆ B₂ := by
          intro l hl
          by_cases hlv : l = (v, false)
          · exact hlv ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (Clause.mem_resolvent.2
              (Or.inr ⟨List.mem_toFinset.1 hl, hlv⟩)))
        obtain ⟨ext₂, hex2_len, hex2_seq, hex2_card, hex2_fin⟩ :=
          exists_weakening_chain (φ.map List.toFinset) hsub2 (B₂ \ A₂).card rfl hex1_seq hA2_1
        let base₂ := steps ++ ext₁ ++ ext₂
        let stepR : ResWeakStep V := .res R v hv1R hv2R
        have hB1_base2 : B₁ ∈ φ.map List.toFinset ∨
            ∃ (j : ℕ) (hj : j < base₂.length), base₂[j].concl = B₁ := by
          rcases hex1_fin with hmem | ⟨j, hj, hjc⟩
          · exact Or.inl hmem
          · exact Or.inr ⟨j, hj.trans_le (by simp [base₂]), by
              dsimp only [base₂]; rw [List.getElem_append_left hj]; exact hjc⟩
        have hex2_fin' : B₂ ∈ φ.map List.toFinset ∨
            ∃ (j : ℕ) (hj : j < base₂.length), base₂[j].concl = B₂ := by
          rcases hex2_fin with hmem | ⟨j, hj, hjc⟩
          · exact Or.inl hmem
          · exact Or.inr ⟨j, by simpa [base₂, List.append_assoc] using hj,
              by simpa [base₂, List.append_assoc] using hjc⟩
        have hex2_seq' : IsResWeakSeq (φ.map List.toFinset) base₂ := by
          simpa [base₂, List.append_assoc] using hex2_seq
        have hseq_fin := isResWeakSeq_append_single (φ.map List.toFinset) hex2_seq' stepR
          ⟨hB1_base2, hex2_fin'⟩
        have hB1_card : B₁.card ≤ w + 1 := (Finset.card_insert_le _ _).trans (by omega)
        have hB2_card : B₂.card ≤ w + 1 := (Finset.card_insert_le _ _).trans (by omega)
        have hd1 : (B₁ \ A₁).card ≤ w + 1 :=
          (Finset.card_le_card Finset.sdiff_subset).trans hB1_card
        have hd2 : (B₂ \ A₂).card ≤ w + 1 :=
          (Finset.card_le_card Finset.sdiff_subset).trans hB2_card
        refine ⟨base₂ ++ [stepR], hseq_fin, fun d hd => ?_, ?_, ?_⟩
        · rcases List.mem_cons.1 hd with rfl | hd
          · exact Or.inr ⟨base₂.length, by simp, by simp [stepR, ResWeakStep.concl, R]⟩
          · rcases hls d hd with hmem | ⟨j, hj, hjc⟩
            · exact Or.inl hmem
            · exact Or.inr ⟨j, hj.trans_le (by simp [base₂]), by
                have hj' : j < base₂.length := hj.trans_le (by simp [base₂])
                rw [List.getElem_append_left hj']
                have hj'' : j < (steps ++ ext₁).length := hj.trans_le (by simp)
                simpa [base₂, List.getElem_append_left hj'', List.getElem_append_left hj] using hjc⟩
        · calc (base₂ ++ [stepR]).length
              = steps.length + ext₁.length + ext₂.length + 1 := by simp [base₂, add_assoc]
            _ ≤ ls.length * (2 * w + 3) + (w + 1) + (w + 1) + 1 := by omega
            _ = (c₁.resolvent c₂ v :: ls).length * (2 * w + 3) := by
              simp only [List.length_cons]; ring
        · intro st hst
          simp only [base₂, List.mem_append, List.mem_singleton] at hst
          rcases hst with ((hs | hs) | hs) | rfl
          · exact hcard st hs
          · exact (hex1_card st hs).trans hB1_card
          · exact (hex2_card st hs).trans hB2_card
          · simp [stepR, ResWeakStep.concl]; omega

/-- **Theorem 21 (CNF.IsProof form)**: `MP-NSR` polynomially simulates daglike Resolution
(`Cslib.Logic.PL.CNF.IsProof`). Given any Resolution refutation `ls` of width `≤ w` for a
duplicate-free CNF `φ`, there is an `MP-NSR` refutation of `cnfToI φ ∪ bool01Axioms V` of size at
most `φ.length + ls.length * (2 * w + 3)`, degree `≤ w + 2`, and logarithmic coefficient
bit-sizes. -/
theorem theorem21_mpnsr_simulates_resolution {V : Type*} [DecidableEq V]
    {φ : CNF V} (hnd : ∀ c ∈ φ, c.Nodup)
    {ls : List (Clause V)} (hproof : φ.IsProof ls) (hbot : [] ∈ ls)
    {w : ℕ} (hφw : ∀ c ∈ φ, c.width ≤ w) (hlsw : ∀ c ∈ ls, c.width ≤ w) :
    ∃ comb : AlgCombination (Literal V),
      IsMPNSRefutation (cnfToI φ ∪ bool01Axioms V) comb ∧
      comb.size ≤ φ.length + ls.length * (2 * w + 3) ∧
      (∀ st ∈ comb.steps,
        st.term.degTr ≤ w + 2 ∧ degTr st.ineq.1 ≤ w + 2 ∧ degTr st.ineq.2 ≤ w + 2) ∧
      (∀ st ∈ comb.steps, ∀ c : ℚ, st.term.coeff = (c : WithTop ℚ) →
        ratBitSize c ≤ 2 * (ls.length * (2 * w + 3) + 1).size) := by
  classical
  obtain ⟨steps, hseq, hls, hlen, hcard⟩ := cnfProofToResWeak φ hproof hlsw
  have hbot' : (∅ : FinClause V) ∈ φ.map List.toFinset ∨
      ∃ (j : ℕ) (hj : j < steps.length), steps[j].concl = ∅ := by
    simpa using hls [] hbot
  have hφw' : ∀ A ∈ φ.map List.toFinset, A.card ≤ w + 1 := by
    intro A hA
    rw [List.mem_map] at hA
    obtain ⟨c, hc, rfl⟩ := hA
    exact (hφw c hc).trans (Nat.le_succ _)
  obtain ⟨comb, href, hsz, hdeg, hbit⟩ :=
    theorem21_mpnsr_simulates_resWeak (φ.map List.toFinset) steps hseq hbot' hφw' hcard
  have hS_sub :
      (↑((φ.map List.toFinset).toFinset.image finClauseToI) : Set (TropIneq (Literal V))) ∪
      bool01Axioms V ⊆ cnfToI φ ∪ bool01Axioms V := by
    rintro I (hI | hI)
    · rw [Finset.mem_coe, Finset.mem_image] at hI
      obtain ⟨A, hA, rfl⟩ := hI
      rw [List.mem_toFinset, List.mem_map] at hA
      obtain ⟨c, hc, rfl⟩ := hA
      refine Or.inl ⟨c, hc, ?_⟩
      exact (clauseToI_eq_finClauseToI c (hnd c hc)).symm
    · exact Or.inr hI
  refine ⟨comb, ⟨fun st hst => ?_, href.2.1, href.2.2⟩, ?_, ?_, ?_⟩
  · rcases href.1 st hst with (hax | h11) | ⟨J, hJ, hI⟩
    · exact Or.inl (Or.inl (hS_sub hax))
    · exact Or.inl (Or.inr h11)
    · exact Or.inr ⟨J, hS_sub hJ, hI⟩
  · simp only [List.length_map] at hsz
    exact hsz.trans (by omega)
  · intro st hst
    have hd := hdeg st hst
    omega
  · intro st hst c hc
    have hb := hbit st hst c hc
    have hsz_le : (steps.length + 1).size ≤ (ls.length * (2 * w + 3) + 1).size :=
      nat_size_mono (by omega)
    omega

end Theorem21

end Papers.lipics_stacs_2025_8
