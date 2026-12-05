module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Papers.arxiv_2505_20069.FregeComplete
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Clause Combinators and Unit-Propagation Simulation in Frege

This module builds polynomial-size Frege combinators for disjunctions, conjunctions, and clauses
represented via `clauseToProp`, and proves Lemma `lem:ATA` (`mainlncs.tex:1176`), translating
unit-propagation refutations `φ ∧ ¬C ⊢₁ ⊥` into short resolution + weakening and Frege derivations
of `C` from `φ`.

## Main definitions

- `Papers.arxiv_2505_20069.cnfSize`: syntactic size of a CNF formula.
- `Papers.arxiv_2505_20069.UPRefutes`: unit-propagation refutation `φ ⊢₁ ⊥`.
- `Papers.arxiv_2505_20069.clauseNegUnits`: negated unit clauses of a clause.

## Main results

- `Papers.arxiv_2505_20069.frege_clause_res`: linear-line Frege simulation of clause resolution.
- `Papers.arxiv_2505_20069.frege_clause_weaken`, `Papers.arxiv_2505_20069.frege_clause_taut`,
  `Papers.arxiv_2505_20069.frege_clause_subst_red`,
  `Papers.arxiv_2505_20069.frege_or_conj_intro`: clause & disjunction combinators.
- `Papers.arxiv_2505_20069.ata_resolution_subclause`,
  `Papers.arxiv_2505_20069.frege_of_ata`: Lemma `lem:ATA` (`mainlncs.tex:1176`).
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Tautology schemas -/

section ClauseCombinators

private theorem sch_or_left_swap :
    IsTautology (V := Fin 3)
      (.imp (.imp (.atom 1) (.or (.atom 2) (.atom 0)))
        (.imp (.or (.atom 0) (.atom 1)) (.or (.atom 2) (.atom 0)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_or_right_push :
    IsTautology (V := Fin 4)
      (.imp (.imp (.atom 1) (.or (.atom 2) (.atom 3)))
        (.imp (.or (.atom 0) (.atom 1)) (.or (.or (.atom 0) (.atom 2)) (.atom 3)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_or_falsum :
    IsTautology (V := Fin 1) (.imp .falsum (.or .falsum (.atom 0))) := by
  intro σ; simp

private theorem sch_res_or :
    IsTautology (V := Fin 3)
      (.imp (.or (.atom 0) (.atom 2))
        (.imp (.or (.atom 1) (Proposition.neg (.atom 2))) (.or (.atom 0) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool,
    Proposition.neg]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_or_append_step :
    IsTautology (V := Fin 4)
      (.imp (.imp (.or (.atom 1) (.atom 2)) (.atom 3))
        (.imp (.or (.or (.atom 0) (.atom 1)) (.atom 2)) (.or (.atom 0) (.atom 3)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_or_nil_left :
    IsTautology (V := Fin 1) (.imp (.or .falsum (.atom 0)) (.atom 0)) := by
  intro σ; simp

private theorem sch_or_map_step :
    IsTautology (V := Fin 4)
      (.imp (.imp (.atom 0) (.atom 2))
        (.imp (.imp (.atom 1) (.atom 3))
          (.imp (.or (.atom 0) (.atom 1)) (.or (.atom 2) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_imp_id : IsTautology (V := Fin 1) (.imp (.atom 0) (.atom 0)) := by
  intro σ; simp

private theorem sch_or_elim_step :
    IsTautology (V := Fin 3)
      (.imp (.imp (.atom 0) (.atom 2))
        (.imp (.imp (.atom 1) (.atom 2))
          (.imp (.or (.atom 0) (.atom 1)) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_falsum_imp : IsTautology (V := Fin 1) (.imp .falsum (.atom 0)) := by
  intro σ; simp

private theorem sch_or_intro_l :
    IsTautology (V := Fin 2) (.imp (.atom 0) (.or (.atom 0) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_or_intro_r :
    IsTautology (V := Fin 3)
      (.imp (.imp (.atom 0) (.atom 2)) (.imp (.atom 0) (.or (.atom 1) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_conj_distr :
    IsTautology (V := Fin 3)
      (.imp (.or (.atom 0) (.atom 1))
        (.imp (.or (.atom 0) (.atom 2)) (.or (.atom 0) (.and (.atom 1) (.atom 2))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_or_verum :
    IsTautology (V := Fin 1) (.or (.atom 0) Proposition.verum) := by
  intro σ; simp [Proposition.verum]

private theorem sch_taut_lem :
    IsTautology (V := Fin 1) (.or (.atom 0) (Proposition.neg (.atom 0))) := by
  intro σ
  simp only [Proposition.eval_or_bool, Proposition.neg, Proposition.eval_imp_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> rfl

private theorem sch_subst_drop_falsum :
    IsTautology (V := Fin 2)
      (.imp (.imp (.atom 0) (.atom 1))
        (.imp (.or .falsum (.atom 0)) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_subst_drop_neg_verum :
    IsTautology (V := Fin 2)
      (.imp (.imp (.atom 0) (.atom 1))
        (.imp (.or (Proposition.neg Proposition.verum) (.atom 0)) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.neg,
    Proposition.verum, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem propSize_propDisj_filter_le (p : Proposition V → Bool) (As : List (Proposition V)) :
    propSize (propDisj (As.filter p)) ≤ propSize (propDisj As) := by
  induction As with
  | nil => simp
  | cons X Xs ih =>
    cases h : p X <;> simp only [List.filter_cons, h, ↓reduceIte, Bool.false_eq_true,
      propDisj_cons, propSize_or] <;> omega

/-- Partitioning out all occurrences of a formula `P` from `propDisj As` into
`propDisj (As.filter (· ≠ P)) ∨ P` takes `O(|As|)` lines and `O(size(propDisj As) + size P)`
formula size. -/
theorem frege_disj_extract [DecidableEq V] :
    ∃ c B : ℕ, ∀ (Γ : List (Proposition V)) (As : List (Proposition V)) (P : Proposition V),
      FregeBounded Γ (.imp (propDisj As) (.or (propDisj (As.filter (· ≠ P))) P))
        (c * (As.length + 1)) (B * (propSize (propDisj As) + propSize P)) := by
  obtain ⟨n0, B0, h0⟩ := frege_taut1 _ sch_or_falsum
  obtain ⟨n1, B1, h1⟩ := frege_taut3 _ sch_or_left_swap
  obtain ⟨n2, B2, h2⟩ := frege_taut4 _ sch_or_right_push
  let c := max (max n0 (n1 + 1)) (n2 + 1)
  let B := max (max (max B0 B1) B2) 4
  have hc0 : n0 ≤ c := by omega
  have hc1 : n1 + 1 ≤ c := by omega
  have hc2 : n2 + 1 ≤ c := by omega
  have hB0 : B0 ≤ B := by omega
  have hB1 : B1 ≤ B := by omega
  have hB2 : B2 ≤ B := by omega
  have hB4 : 4 ≤ B := by omega
  refine ⟨c, B, fun Γ As P => ?_⟩
  induction As with
  | nil =>
    have h := h0 Γ P
    change FregeBounded Γ (.imp .falsum (.or .falsum P)) _ _ at h
    simp only [List.filter_nil, propDisj_nil, List.length_nil]
    refine h.mono (List.Subset.refl _) (by omega) ?_
    have hsz : propSize P ≤ propSize (.falsum : Proposition V) + propSize P := by omega
    calc propSize P * B0 ≤ propSize P * B := Nat.mul_le_mul_left _ hB0
      _ = B * propSize P := Nat.mul_comm _ _
      _ ≤ B * (propSize (.falsum : Proposition V) + propSize P) := Nat.mul_le_mul_left _ hsz
  | cons A As ih =>
    have hfilt_le := propSize_propDisj_filter_le (fun x => decide (x ≠ P)) As
    by_cases hAP : A = P
    · subst hAP
      have hstep := h1 Γ A (propDisj As) (propDisj (As.filter (· ≠ A)))
      change FregeBounded Γ
        (.imp (.imp (propDisj As) (.or (propDisj (As.filter (· ≠ A))) A))
          (.imp (.or A (propDisj As)) (.or (propDisj (As.filter (· ≠ A))) A))) _ _ at hstep
      have hmp := hstep.mp ih
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, propDisj_cons, List.length_cons]
      refine hmp.mono (List.Subset.refl _) (by nlinarith) ?_
      simp only [propSize_imp, propSize_or]
      refine max_le (max_le ?_ ?_) ?_
      · have hm : max (propSize A) (max (propSize (propDisj As))
            (propSize (propDisj (As.filter (· ≠ A))))) ≤
            propSize A + propSize (propDisj As) + 1 + propSize A := by omega
        calc _ ≤ (propSize A + propSize (propDisj As) + 1 + propSize A) * B :=
            Nat.mul_le_mul hm hB1
          _ = B * (propSize A + propSize (propDisj As) + 1 + propSize A) := Nat.mul_comm _ _
      · exact Nat.mul_le_mul_left B (by omega)
      · nlinarith [one_le_propSize A, one_le_propSize (propDisj As)]
    · have hstep := h2 Γ A (propDisj As) (propDisj (As.filter (· ≠ P))) P
      change FregeBounded Γ
        (.imp (.imp (propDisj As) (.or (propDisj (As.filter (· ≠ P))) P))
          (.imp (.or A (propDisj As)) (.or (.or A (propDisj (As.filter (· ≠ P)))) P))) _ _ at hstep
      have hmp := hstep.mp ih
      simp only [List.filter_cons, ne_eq, hAP, not_false_eq_true, decide_true, ↓reduceIte,
        propDisj_cons, List.length_cons]
      refine hmp.mono (List.Subset.refl _) (by nlinarith) ?_
      simp only [propSize_imp, propSize_or]
      refine max_le (max_le ?_ ?_) ?_
      · have hm : max (max (propSize A) (propSize (propDisj As)))
            (max (propSize (propDisj (As.filter (· ≠ P)))) (propSize P)) ≤
            propSize A + propSize (propDisj As) + 1 + propSize P := by omega
        calc _ ≤ (propSize A + propSize (propDisj As) + 1 + propSize P) * B :=
            Nat.mul_le_mul hm hB2
          _ = B * (propSize A + propSize (propDisj As) + 1 + propSize P) := Nat.mul_comm _ _
      · exact Nat.mul_le_mul_left B (by omega)
      · nlinarith [one_le_propSize A, one_le_propSize (propDisj As), one_le_propSize P]

/-- Reassociating `(propDisj As) ∨ (propDisj Bs) → propDisj (As ++ Bs)` takes `O(|As|)` lines. -/
theorem frege_disj_append_imp :
    ∃ c B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (As Bs : List (Proposition W)),
      FregeBounded Γ (.imp (.or (propDisj As) (propDisj Bs)) (propDisj (As ++ Bs)))
        (c * (As.length + 1)) (B * (propSize (propDisj As) + propSize (propDisj Bs))) := by
  obtain ⟨n0, B0, h0⟩ := frege_taut1 _ sch_or_nil_left
  obtain ⟨n1, B1, h1⟩ := frege_taut4 _ sch_or_append_step
  let c := max n0 (n1 + 1)
  let B := max (max B0 B1) 4
  have hc0 : n0 ≤ c := by omega
  have hc1 : n1 + 1 ≤ c := by omega
  have hB0 : B0 ≤ B := by omega
  have hB1 : B1 ≤ B := by omega
  have hB4 : 4 ≤ B := by omega
  refine ⟨c, B, fun Γ As Bs => ?_⟩
  induction As with
  | nil =>
    have h := h0 Γ (propDisj Bs)
    change FregeBounded Γ (.imp (.or .falsum (propDisj Bs)) (propDisj Bs)) _ _ at h
    simp only [propDisj_nil, List.nil_append, List.length_nil]
    refine h.mono (List.Subset.refl _) (by omega) ?_
    calc propSize (propDisj Bs) * B0 ≤ propSize (propDisj Bs) * B := Nat.mul_le_mul_left _ hB0
      _ = B * propSize (propDisj Bs) := Nat.mul_comm _ _
      _ ≤ B * (propSize .falsum + propSize (propDisj Bs)) := Nat.mul_le_mul_left _ (by omega)
  | cons A As ih =>
    have hstep := h1 Γ A (propDisj As) (propDisj Bs) (propDisj (As ++ Bs))
    change FregeBounded Γ
      (.imp (.imp (.or (propDisj As) (propDisj Bs)) (propDisj (As ++ Bs)))
        (.imp (.or (.or A (propDisj As)) (propDisj Bs)) (.or A (propDisj (As ++ Bs))))) _ _ at hstep
    have hmp := hstep.mp ih
    have hszApp : propSize (propDisj (As ++ Bs)) ≤
      propSize (propDisj As) + propSize (propDisj Bs) := by
      clear ih hstep hmp
      induction As with
      | nil => simp
      | cons X Xs ihX => simp only [List.cons_append, propDisj_cons, propSize_or]; omega
    simp only [List.cons_append, propDisj_cons, List.length_cons]
    refine hmp.mono (List.Subset.refl _) (by nlinarith) ?_
    simp only [propSize_imp, propSize_or]
    refine max_le (max_le ?_ ?_) ?_
    · have hm : max (max (propSize A) (propSize (propDisj As)))
          (max (propSize (propDisj Bs)) (propSize (propDisj (As ++ Bs)))) ≤
          propSize A + propSize (propDisj As) + 1 + propSize (propDisj Bs) := by omega
      calc _ ≤ (propSize A + propSize (propDisj As) + 1 + propSize (propDisj Bs)) * B :=
          Nat.mul_le_mul hm hB1
        _ = B * (propSize A + propSize (propDisj As) + 1 + propSize (propDisj Bs)) :=
          Nat.mul_comm _ _
    · exact Nat.mul_le_mul_left B (by omega)
    · nlinarith [one_le_propSize A, one_le_propSize (propDisj As), one_le_propSize (propDisj Bs)]

private theorem clauseToProp_eq_propDisj (c : Clause V) :
    clauseToProp c = propDisj (c.map litToProp) := by
  induction c with
  | nil => rw [clauseToProp_nil, List.map_nil, propDisj_nil]
  | cons l c ih => rw [clauseToProp_cons, List.map_cons, propDisj_cons, ih]

/-- **Linear-line Frege simulation of clause resolution**: from `clauseToProp c₁` and
`clauseToProp c₂`, derive `clauseToProp (c₁.resolvent c₂ v)` in `O(|c₁| + |c₂|)` lines and
`O(|c₁| + |c₂|)` max formula size. -/
theorem frege_clause_res [DecidableEq V] :
    ∃ c B : ℕ, ∀ (Γ : List (Proposition V)) (c₁ c₂ : Clause V) (v : V),
      clauseToProp c₁ ∈ Γ → clauseToProp c₂ ∈ Γ →
      FregeBounded Γ (clauseToProp (c₁.resolvent c₂ v))
        (c * (c₁.length + c₂.length + 1)) (B * (c₁.length + c₂.length + 1)) := by
  obtain ⟨cE, BE, hE⟩ := frege_disj_extract (V := V)
  obtain ⟨cA, BA, hA⟩ := frege_disj_append_imp
  obtain ⟨nR, BR, hR⟩ := frege_taut3 _ sch_res_or
  let c := 2 * cE + cA + nR + 10
  let B := 20 * (BE + BA + BR + 4)
  refine ⟨c, B, fun Γ c₁ c₂ v hc₁ hc₂ => ?_⟩
  have hfilter_eq (c' : Clause V) (b : Bool) :
      (c'.map litToProp).filter (· ≠ litToProp (v, b)) =
        (c'.filter (· ≠ (v, b))).map litToProp := by
    induction c' with
    | nil => rfl
    | cons l c' ih =>
      have hinj : litToProp l = litToProp (v, b) ↔ l = (v, b) := by
        obtain ⟨x, bx⟩ := l
        cases bx <;> cases b <;> simp [litToProp_true, litToProp_false, Proposition.neg]
      by_cases hlv : l = (v, b)
      · subst hlv
        simpa [List.filter_cons] using ih
      · have hne : litToProp l ≠ litToProp (v, b) := fun h => hlv (hinj.1 h)
        simpa [List.filter_cons, hlv, hne] using ih
  rw [clauseToProp_eq_propDisj] at hc₁ hc₂ ⊢
  have h1 := (hE Γ (c₁.map litToProp) (litToProp (v, true))).mp (FregeBounded.hyp hc₁)
  rw [hfilter_eq c₁ true, litToProp_true] at h1
  have h2 := (hE Γ (c₂.map litToProp) (litToProp (v, false))).mp (FregeBounded.hyp hc₂)
  rw [hfilter_eq c₂ false, litToProp_false] at h2
  have hR' := hR Γ (propDisj ((c₁.filter (· ≠ (v, true))).map litToProp))
    (propDisj ((c₂.filter (· ≠ (v, false))).map litToProp)) (.atom v)
  change FregeBounded Γ
    (.imp (.or (propDisj ((c₁.filter (· ≠ (v, true))).map litToProp)) (.atom v))
      (.imp (.or (propDisj ((c₂.filter (· ≠
        (v, false))).map litToProp)) (Proposition.neg (.atom v)))
        (.or (propDisj ((c₁.filter (· ≠ (v, true))).map litToProp))
          (propDisj ((c₂.filter (· ≠ (v, false))).map litToProp))))) _ _ at hR'
  have h3 := (hR'.mp h1).mp h2
  have h4 := (hA Γ ((c₁.filter (· ≠ (v, true))).map litToProp)
    ((c₂.filter (· ≠ (v, false))).map litToProp)).mp h3
  have happ : ((c₁.filter (· ≠ (v, true))).map litToProp) ++
      ((c₂.filter (· ≠ (v, false))).map litToProp) =
      (c₁.resolvent c₂ v).map litToProp := by
    simp [Clause.resolvent]
  rw [happ] at h4
  have hsz1 : propSize (propDisj (c₁.map litToProp)) ≤ 4 * c₁.length + 1 := by
    rw [← clauseToProp_eq_propDisj]; exact propSize_clauseToProp_le c₁
  have hsz2 : propSize (propDisj (c₂.map litToProp)) ≤ 4 * c₂.length + 1 := by
    rw [← clauseToProp_eq_propDisj]; exact propSize_clauseToProp_le c₂
  have hflen1 : (c₁.filter (· ≠ (v, true))).length ≤ c₁.length := List.length_filter_le _ _
  have hflen2 : (c₂.filter (· ≠ (v, false))).length ≤ c₂.length := List.length_filter_le _ _
  have hsz1f : propSize (propDisj ((c₁.filter (· ≠ (v, true))).map litToProp)) ≤
    4 * c₁.length + 1 := by
    rw [← clauseToProp_eq_propDisj]; exact (propSize_clauseToProp_le _).trans (by omega)
  have hsz2f : propSize (propDisj ((c₂.filter (· ≠ (v, false))).map litToProp)) ≤
    4 * c₂.length + 1 := by
    rw [← clauseToProp_eq_propDisj]; exact (propSize_clauseToProp_le _).trans (by omega)
  have hszRes : propSize (propDisj ((c₁.resolvent c₂ v).map litToProp)) ≤
      4 * (c₁.length + c₂.length) + 1 := by
    rw [← clauseToProp_eq_propDisj]
    exact (propSize_clauseToProp_le _).trans (by have := Clause.length_resolvent_le c₁ c₂ v; omega)
  refine h4.mono (List.Subset.refl _) ?_ ?_
  · simp only [List.length_map]; dsimp only [c]; nlinarith
  · simp only [propSize_or, propSize_imp, propSize_atom, propSize_bot]
    dsimp only [B]
    have hmaxR : max (propSize (propDisj ((c₁.filter (· ≠ (v, true))).map litToProp)))
        (max (propSize (propDisj ((c₂.filter (· ≠ (v, false))).map litToProp))) 1) ≤
        4 * (c₁.length + c₂.length) + 1 :=
      max_le (hsz1f.trans (by omega)) (max_le (hsz2f.trans (by omega)) (by omega))
    refine max_le (max_le ?_ (max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_)) ?_
    · nlinarith
    · nlinarith
    · refine max_le (max_le ?_ ?_) ?_ <;> nlinarith
    · nlinarith
    · refine max_le (max_le ?_ ?_) ?_ <;> nlinarith
    · nlinarith
    · nlinarith

private theorem propSize_le_propDisj_of_mem {W : Type*} {A : Proposition W}
    {As : List (Proposition W)} (h : A ∈ As) : propSize A ≤ propSize (propDisj As) := by
  induction As with
  | nil => simp at h
  | cons Y Ys ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · simp; omega
    · have := ih h'; simp; omega

/-- Membership implication `A → propDisj As` in `O(|As|)` lines. -/
theorem frege_disj_mem :
    ∃ c B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (A : Proposition W)
      (As : List (Proposition W)), A ∈ As →
      FregeBounded Γ (.imp A (propDisj As)) (c * (As.length + 1)) (B * propSize (propDisj As)) := by
  obtain ⟨nL, BL, hL⟩ := frege_taut2 _ sch_or_intro_l
  obtain ⟨nR, BR, hR⟩ := frege_taut3 _ sch_or_intro_r
  let c := max nL (nR + 1)
  let B := max (max BL BR) 4
  have hcL : nL ≤ c := by omega
  have hcR : nR + 1 ≤ c := by omega
  have hBL : BL ≤ B := by omega
  have hBR : BR ≤ B := by omega
  have hB4 : 4 ≤ B := by omega
  refine ⟨c, B, fun Γ A As hmem => ?_⟩
  induction As with
  | nil => simp at hmem
  | cons X Xs ih =>
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · have h := hL Γ A (propDisj Xs)
      change FregeBounded Γ (.imp A (.or A (propDisj Xs))) _ _ at h
      simp only [propDisj_cons, List.length_cons]
      refine h.mono (List.Subset.refl _) (by nlinarith) ?_
      have hm : max (propSize A) (propSize (propDisj Xs)) ≤ propSize (.or A (propDisj Xs)) := by
        simp; omega
      calc _ ≤ propSize (.or A (propDisj Xs)) * B := Nat.mul_le_mul hm hBL
        _ = B * propSize (.or A (propDisj Xs)) := Nat.mul_comm _ _
    · have hih := ih hmem'
      have hR' := hR Γ A X (propDisj Xs)
      change FregeBounded Γ (.imp (.imp A (propDisj Xs)) (.imp A (.or X (propDisj Xs)))) _ _ at hR'
      have hstep := hR'.mp hih
      have hszA : propSize A ≤ propSize (propDisj Xs) := propSize_le_propDisj_of_mem hmem'
      simp only [propDisj_cons, List.length_cons]
      refine hstep.mono (List.Subset.refl _) (by nlinarith) ?_
      simp only [propSize_imp, propSize_or]
      refine max_le (max_le ?_ ?_) ?_
      · have hm : max (propSize A) (max (propSize X) (propSize (propDisj Xs))) ≤
            propSize X + propSize (propDisj Xs) + 1 := by omega
        calc _ ≤ (propSize X + propSize (propDisj Xs) + 1) * B := Nat.mul_le_mul hm hBR
          _ = B * (propSize X + propSize (propDisj Xs) + 1) := Nat.mul_comm _ _
      · exact Nat.mul_le_mul_left B (by omega)
      · nlinarith [one_le_propSize X, one_le_propSize (propDisj Xs)]

/-- Map-over-disjunction combinator: given `Aᵢ → Bᵢ` for each pair in `pairs`, derive
`propDisj (pairs.map Prod.fst) → propDisj (pairs.map Prod.snd)`. -/
theorem frege_disj_map :
    ∃ c B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W))
      (pairs : List (Proposition W × Proposition W)) (l m : ℕ),
      (∀ p ∈ pairs, FregeBounded Γ (.imp p.1 p.2) l m) →
      FregeBounded Γ (.imp (propDisj (pairs.map Prod.fst)) (propDisj (pairs.map Prod.snd)))
        ((c + l) * (pairs.length + 1))
        (max m (B * (propSize (propDisj (pairs.map Prod.fst)) +
          propSize (propDisj (pairs.map Prod.snd))))) := by
  obtain ⟨n0, B0, h0⟩ := frege_taut1 _ sch_imp_id
  obtain ⟨nS, BS, hS⟩ := frege_taut4 _ sch_or_map_step
  let c := max n0 (nS + 2)
  let B := max (max B0 BS) 4
  have hc0 : n0 ≤ c := by omega
  have hcS : nS + 2 ≤ c := by omega
  have hB0 : B0 ≤ B := by omega
  have hBS : BS ≤ B := by omega
  have hB4 : 4 ≤ B := by omega
  refine ⟨c, B, fun Γ pairs l m hp => ?_⟩
  induction pairs with
  | nil =>
    have h := h0 Γ .falsum
    change FregeBounded Γ (.imp .falsum .falsum) _ _ at h
    simp only [List.map_nil, propDisj_nil, List.length_nil]
    refine h.mono (List.Subset.refl _) (by nlinarith) ?_
    refine le_trans ?_ (le_max_right _ _)
    simp only [propSize_falsum]
    nlinarith
  | cons p ps ih =>
    have hp0 := hp p List.mem_cons_self
    have hih := ih fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hS' := hS Γ p.1 (propDisj (ps.map Prod.fst)) p.2 (propDisj (ps.map Prod.snd))
    change FregeBounded Γ
      (.imp (.imp p.1 p.2) (.imp (.imp (propDisj (ps.map Prod.fst)) (propDisj (ps.map Prod.snd)))
        (.imp (.or p.1 (propDisj (ps.map Prod.fst))) (.or p.2 (propDisj (ps.map Prod.snd))))))
      _ _ at hS'
    have hstep := (hS'.mp hp0).mp hih
    simp only [List.map_cons, propDisj_cons, List.length_cons]
    refine hstep.mono (List.Subset.refl _) (by nlinarith) ?_
    simp only [propSize_imp, propSize_or]
    have hszP : propSize (propDisj (ps.map Prod.fst)) + propSize (propDisj (ps.map Prod.snd)) ≤
        propSize p.1 + propSize (propDisj (ps.map Prod.fst)) + 1 +
          (propSize p.2 + propSize (propDisj (ps.map Prod.snd)) + 1) := by omega
    refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      have hm : max (max (propSize p.1) (propSize (propDisj (ps.map Prod.fst))))
          (max (propSize p.2) (propSize (propDisj (ps.map Prod.snd)))) ≤
          propSize p.1 + propSize (propDisj (ps.map Prod.fst)) + 1 +
            (propSize p.2 + propSize (propDisj (ps.map Prod.snd)) + 1) := by omega
      calc _ ≤ _ * B := Nat.mul_le_mul hm hBS
        _ = B * _ := Nat.mul_comm _ _
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith [one_le_propSize p.1, one_le_propSize p.2,
        one_le_propSize (propDisj (ps.map Prod.fst)),
        one_le_propSize (propDisj (ps.map Prod.snd))]
    · exact max_le (le_max_left _ _) ((Nat.mul_le_mul_left B hszP).trans (le_max_right _ _))
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith [one_le_propSize p.1, one_le_propSize p.2,
        one_le_propSize (propDisj (ps.map Prod.fst)),
        one_le_propSize (propDisj (ps.map Prod.snd))]

/-- Disjunction elimination: given `A → C` for every `A ∈ As`, derive `propDisj As → C`. -/
theorem frege_disj_elim :
    ∃ c B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (As : List (Proposition W))
      (C : Proposition W) (l m : ℕ),
      (∀ A ∈ As, FregeBounded Γ (.imp A C) l m) →
      FregeBounded Γ (.imp (propDisj As) C) ((c + l) * (As.length + 1))
        (max m (B * (propSize (propDisj As) + propSize C))) := by
  obtain ⟨n0, B0, h0⟩ := frege_taut1 _ sch_falsum_imp
  obtain ⟨nS, BS, hS⟩ := frege_taut3 _ sch_or_elim_step
  let c := max n0 (nS + 2)
  let B := max (max B0 BS) 4
  have hc0 : n0 ≤ c := by omega
  have hcS : nS + 2 ≤ c := by omega
  have hB0 : B0 ≤ B := by omega
  have hBS : BS ≤ B := by omega
  have hB4 : 4 ≤ B := by omega
  refine ⟨c, B, fun Γ As C l m hAs => ?_⟩
  induction As with
  | nil =>
    have h := h0 Γ C
    change FregeBounded Γ (.imp .falsum C) _ _ at h
    simp only [propDisj_nil, List.length_nil]
    refine h.mono (List.Subset.refl _) (by nlinarith) ?_
    refine le_trans ?_ (le_max_right _ _)
    calc propSize C * B0 ≤ propSize C * B := Nat.mul_le_mul_left _ hB0
      _ = B * propSize C := Nat.mul_comm _ _
      _ ≤ B * (propSize .falsum + propSize C) := Nat.mul_le_mul_left _ (by omega)
  | cons A As ih =>
    have hA := hAs A List.mem_cons_self
    have hih := ih fun X hX => hAs X (List.mem_cons_of_mem _ hX)
    have hS' := hS Γ A (propDisj As) C
    change FregeBounded Γ
      (.imp (.imp A C) (.imp (.imp (propDisj As) C) (.imp (.or A (propDisj As)) C))) _ _ at hS'
    have hstep := (hS'.mp hA).mp hih
    simp only [propDisj_cons, List.length_cons]
    refine hstep.mono (List.Subset.refl _) (by nlinarith) ?_
    simp only [propSize_imp, propSize_or]
    refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      have hm : max (propSize A) (max (propSize (propDisj As)) (propSize C)) ≤
          propSize A + propSize (propDisj As) + 1 + propSize C := by omega
      calc _ ≤ _ * B := Nat.mul_le_mul hm hBS
        _ = B * _ := Nat.mul_comm _ _
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith [one_le_propSize A, one_le_propSize (propDisj As), one_le_propSize C]
    · exact max_le (le_max_left _ _)
        ((Nat.mul_le_mul_left B (by omega)).trans (le_max_right _ _))
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith [one_le_propSize A, one_le_propSize (propDisj As), one_le_propSize C]

/-- Disjunction weakening: if every element of `As` belongs to `Bs`, derive
`propDisj As → propDisj Bs` in `O(|As| * |Bs|)` lines. -/
theorem frege_disj_weaken :
    ∃ c B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (As Bs : List (Proposition W)),
      (∀ A ∈ As, A ∈ Bs) →
      FregeBounded Γ (.imp (propDisj As) (propDisj Bs))
        (c * (As.length + 1) * (Bs.length + 1))
        (B * (propSize (propDisj As) + propSize (propDisj Bs))) := by
  obtain ⟨cM, BM, hM⟩ := frege_disj_mem
  obtain ⟨cE, BE, hE⟩ := frege_disj_elim
  refine ⟨cE + cM, max BM BE, fun Γ As Bs hsub => ?_⟩
  have h := hE Γ As (propDisj Bs) (cM * (Bs.length + 1)) (BM * propSize (propDisj Bs))
    fun A hA => hM Γ A Bs (hsub A hA)
  refine h.mono (List.Subset.refl _) ?_ ?_
  · have h1 : cE + cM * (Bs.length + 1) ≤ (cE + cM) * (Bs.length + 1) := by nlinarith
    calc (cE + cM * (Bs.length + 1)) * (As.length + 1)
        ≤ (cE + cM) * (Bs.length + 1) * (As.length + 1) := Nat.mul_le_mul_right _ h1
      _ = (cE + cM) * (As.length + 1) * (Bs.length + 1) := Nat.mul_right_comm _ _ _
  · refine max_le ?_ ?_
    · calc BM * propSize (propDisj Bs) ≤ max BM BE * propSize (propDisj Bs) :=
          Nat.mul_le_mul_right _ (le_max_left _ _)
        _ ≤ max BM BE * (propSize (propDisj As) + propSize (propDisj Bs)) :=
          Nat.mul_le_mul_left _ (by omega)
    · exact Nat.mul_le_mul_right _ (le_max_right _ _)

/-- Clause weakening in `O(|c₁| * |c₂|)` lines. -/
theorem frege_clause_weaken :
    ∃ c B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (c₁ c₂ : Clause W),
      (∀ l ∈ c₁, l ∈ c₂) →
      FregeBounded Γ (.imp (clauseToProp c₁) (clauseToProp c₂))
        (c * (c₁.length + 1) * (c₂.length + 1))
        (B * (c₁.length + c₂.length + 1)) := by
  obtain ⟨cW, BW, hW⟩ := frege_disj_weaken
  refine ⟨cW, 4 * BW, fun Γ c₁ c₂ hsub => ?_⟩
  rw [clauseToProp_eq_propDisj c₁, clauseToProp_eq_propDisj c₂]
  have h := hW Γ (c₁.map litToProp) (c₂.map litToProp) fun A hA => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hA
    exact List.mem_map_of_mem (hsub l hl)
  refine h.mono (List.Subset.refl _) (by simp) ?_
  have h1 := propSize_clauseToProp_le c₁
  have h2 := propSize_clauseToProp_le c₂
  rw [clauseToProp_eq_propDisj] at h1 h2
  nlinarith

/-- Tautological clause derivation: if `(v, true) ∈ c` and `(v, false) ∈ c`, derive
`clauseToProp c` in `O(|c|)` lines. -/
theorem frege_clause_taut :
    ∃ c B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (c' : Clause W) (v : W),
      (v, true) ∈ c' → (v, false) ∈ c' →
      FregeBounded Γ (clauseToProp c') (c * (c'.length + 1)) (B * (c'.length + 1)) := by
  obtain ⟨cM, BM, hM⟩ := frege_disj_mem
  obtain ⟨nE, BE, hE⟩ := frege_taut3 _ sch_or_elim_step
  obtain ⟨nL, BL, hL⟩ := frege_taut1 _ sch_taut_lem
  refine ⟨2 * cM + nE + nL + 4, 8 * (BM + BE + BL + 2), fun Γ c' v ht hf => ?_⟩
  rw [clauseToProp_eq_propDisj]
  have h1 := hM Γ (.atom v) (c'.map litToProp)
    (List.mem_map.2 ⟨(v, true), ht, litToProp_true v⟩)
  have h2 := hM Γ (Proposition.neg (.atom v)) (c'.map litToProp)
    (List.mem_map.2 ⟨(v, false), hf, litToProp_false v⟩)
  have hE' := hE Γ (.atom v) (Proposition.neg (.atom v)) (propDisj (c'.map litToProp))
  change FregeBounded Γ
    (.imp (.imp (.atom v) (propDisj (c'.map litToProp)))
      (.imp (.imp (Proposition.neg (.atom v)) (propDisj (c'.map litToProp)))
        (.imp (.or (.atom v) (Proposition.neg (.atom v))) (propDisj (c'.map litToProp)))))
    _ _ at hE'
  have hL' := hL Γ (.atom v)
  change FregeBounded Γ (.or (.atom v) (Proposition.neg (.atom v))) _ _ at hL'
  have h3 := ((hE'.mp h1).mp h2).mp hL'
  have hsz := propSize_clauseToProp_le c'
  rw [clauseToProp_eq_propDisj] at hsz
  refine h3.mono (List.Subset.refl _) (by simp only [List.length_map]; nlinarith) ?_
  have hmaxE : max (propSize (.atom v))
      (max (propSize (Proposition.neg (.atom v))) (propSize (propDisj (c'.map litToProp)))) ≤
      4 * c'.length + 3 := by
    simp only [propSize_atom, propSize_neg]
    omega
  refine max_le (max_le (max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · nlinarith
  · nlinarith
  · simp only [propSize_atom, propSize_or, propSize_imp, propSize_bot]; nlinarith
  · nlinarith
  · simp only [propSize_atom, propSize_or, propSize_imp, propSize_bot]; nlinarith
  · simp only [propSize_atom]; nlinarith
  · nlinarith

/-- Distributing a formula `C` over a list conjunction `propConj As`: from `C ∨ A` for each
`A ∈ As`, derive `C ∨ propConj As`. -/
theorem frege_or_conj_intro :
    ∃ c B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (C : Proposition W)
      (As : List (Proposition W)) (l m : ℕ),
      (∀ A ∈ As, FregeBounded Γ (.or C A) l m) →
      FregeBounded Γ (.or C (propConj As)) ((c + l) * (As.length + 1))
        (max m (B * (propSize C + propSize (propConj As)))) := by
  obtain ⟨n0, B0, h0⟩ := frege_taut1 _ sch_or_verum
  obtain ⟨nD, BD, hD⟩ := frege_taut3 _ sch_conj_distr
  let c := max n0 (nD + 2)
  let B := max (max B0 BD) 4
  have hc0 : n0 ≤ c := by omega
  have hcD : nD + 2 ≤ c := by omega
  have hB0 : B0 ≤ B := by omega
  have hBD : BD ≤ B := by omega
  have hB4 : 4 ≤ B := by omega
  refine ⟨c, B, fun Γ C As l m hAs => ?_⟩
  induction As with
  | nil =>
    have h := h0 Γ C
    change FregeBounded Γ (.or C Proposition.verum) _ _ at h
    simp only [propConj_nil, List.length_nil]
    refine h.mono (List.Subset.refl _) (by nlinarith) ?_
    refine le_trans ?_ (le_max_right _ _)
    calc propSize C * B0 ≤ propSize C * B := Nat.mul_le_mul_left _ hB0
      _ = B * propSize C := Nat.mul_comm _ _
      _ ≤ B * (propSize C + propSize Proposition.verum) := Nat.mul_le_mul_left _ (by omega)
  | cons A As ih =>
    have hA := hAs A List.mem_cons_self
    have hih := ih fun X hX => hAs X (List.mem_cons_of_mem _ hX)
    have hD' := hD Γ C A (propConj As)
    change FregeBounded Γ
      (.imp (.or C A) (.imp (.or C (propConj As)) (.or C (.and A (propConj As))))) _ _ at hD'
    have hstep := (hD'.mp hA).mp hih
    simp only [propConj_cons, List.length_cons]
    refine hstep.mono (List.Subset.refl _) (by nlinarith) ?_
    simp only [propSize_or, propSize_and, propSize_imp]
    refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      have hm : max (propSize C) (max (propSize A) (propSize (propConj As))) ≤
          propSize C + (propSize A + propSize (propConj As) + 1) := by omega
      calc _ ≤ _ * B := Nat.mul_le_mul hm hBD
        _ = B * _ := Nat.mul_comm _ _
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith [one_le_propSize C, one_le_propSize A, one_le_propSize (propConj As)]
    · exact max_le (le_max_left _ _)
        ((Nat.mul_le_mul_left B (by omega)).trans (le_max_right _ _))
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith [one_le_propSize C, one_le_propSize A, one_le_propSize (propConj As)]

/-- Simplifying a substituted clause after `0-red` or `1-red`: if `(u, !b) ∉ c`, then
`propSubstVar u (boolToProp (!b)) (clauseToProp c)` implies `clauseToProp (c.filter (· ≠ (u, b)))`
in `O(|c|)` lines. -/
theorem frege_clause_subst_red [DecidableEq V] :
    ∃ c B : ℕ, ∀ (Γ : List (Proposition V)) (c' : Clause V) (u : V) (b : Bool),
      (u, !b) ∉ c' →
      FregeBounded Γ
        (.imp (propSubstVar u (boolToProp (!b)) (clauseToProp c'))
          (clauseToProp (c'.filter (· ≠ (u, b)))))
        (c * (c'.length + 1)) (B * (c'.length + 1)) := by
  obtain ⟨n0, B0, h0⟩ := frege_taut1 _ sch_imp_id
  obtain ⟨nF, BF, hF⟩ := frege_taut2 _ sch_subst_drop_falsum
  obtain ⟨nNV, BNV, hNV⟩ := frege_taut2 _ sch_subst_drop_neg_verum
  obtain ⟨nM, BM, hM⟩ := frege_taut4 _ sch_or_map_step
  let c := max (max n0 (max nF nNV + 1)) (nM + n0 + 2)
  let B := 16 * (B0 + BF + BNV + BM + 4)
  have hc0 : n0 ≤ c := by omega
  have hcF : nF + 1 ≤ c := by omega
  have hcNV : nNV + 1 ≤ c := by omega
  have hcM : nM + n0 + 2 ≤ c := by omega
  refine ⟨c, B, fun Γ c' u b hnot => ?_⟩
  induction c' with
  | nil =>
    have h := h0 Γ .falsum
    change FregeBounded Γ (.imp .falsum .falsum) _ _ at h
    simp only [List.filter_nil, clauseToProp_nil, propSubstVar_falsum, List.length_nil]
    refine h.mono (List.Subset.refl _) (by nlinarith) ?_
    simp only [propSize_falsum]; dsimp only [B]; nlinarith
  | cons l rest ih =>
    have hnot_rest : (u, !b) ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
    have hih := ih hnot_rest
    have hszSub : propSize (propSubstVar u (boolToProp (!b)) (clauseToProp rest)) ≤
        3 * (4 * rest.length + 1) :=
      (propSize_propSubstVar_bool_le u (!b) _).trans
        (Nat.mul_le_mul_left 3 (propSize_clauseToProp_le rest))
    have hflt : (rest.filter (· ≠ (u, b))).length ≤ rest.length := List.length_filter_le _ _
    have hszF : propSize (clauseToProp (rest.filter (· ≠ (u, b)))) ≤ 4 * rest.length + 1 :=
      calc propSize (clauseToProp (rest.filter (· ≠ (u, b))))
          ≤ 4 * (rest.filter (· ≠ (u, b))).length + 1 := propSize_clauseToProp_le _
        _ ≤ 4 * rest.length + 1 := by omega
    by_cases hlu : l = (u, b)
    · subst hlu
      simp only [clauseToProp_cons, propSubstVar_or, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      cases b
      · have hNV' := hNV Γ (propSubstVar u (boolToProp true) (clauseToProp rest))
          (clauseToProp (rest.filter (· ≠ (u, false))))
        change FregeBounded Γ
          (.imp (.imp (propSubstVar u (boolToProp true) (clauseToProp rest))
            (clauseToProp (rest.filter (· ≠ (u, false)))))
            (.imp (.or (Proposition.neg Proposition.verum)
              (propSubstVar u (boolToProp true) (clauseToProp rest)))
              (clauseToProp (rest.filter (· ≠ (u, false)))))) _ _ at hNV'
        have hstep := hNV'.mp hih
        simp only [Bool.not_false, litToProp_false, propSubstVar_neg, propSubstVar_atom,
          ↓reduceIte, boolToProp_true] at hstep hszSub ⊢
        refine hstep.mono (List.Subset.refl _) (by nlinarith) ?_
        simp only [propSize_imp, propSize_or, propSize_bot]
        dsimp only [B]
        have hm : max (propSize (propSubstVar u Proposition.verum (clauseToProp rest)))
            (propSize (clauseToProp (rest.filter (· ≠ (u, false))))) ≤
            12 * rest.length + 3 := by omega
        refine max_le (max_le ?_ ?_) ?_ <;> nlinarith
      · have hF' := hF Γ (propSubstVar u (boolToProp false) (clauseToProp rest))
          (clauseToProp (rest.filter (· ≠ (u, true))))
        change FregeBounded Γ
          (.imp (.imp (propSubstVar u (boolToProp false) (clauseToProp rest))
            (clauseToProp (rest.filter (· ≠ (u, true)))))
            (.imp (.or .falsum (propSubstVar u (boolToProp false) (clauseToProp rest)))
              (clauseToProp (rest.filter (· ≠ (u, true)))))) _ _ at hF'
        have hstep := hF'.mp hih
        simp only [Bool.not_true, litToProp_true, propSubstVar_atom, ↓reduceIte,
          boolToProp_false] at hstep hszSub ⊢
        refine hstep.mono (List.Subset.refl _) (by nlinarith) ?_
        simp only [propSize_imp, propSize_or, propSize_falsum]
        dsimp only [B]
        have hm : max (propSize (propSubstVar u .falsum (clauseToProp rest)))
            (propSize (clauseToProp (rest.filter (· ≠ (u, true))))) ≤
            12 * rest.length + 3 := by omega
        refine max_le (max_le ?_ ?_) ?_ <;> nlinarith
    · have hlvar : l.1 ≠ u := by
        intro h1
        obtain ⟨x, bx⟩ := l
        simp only at h1; subst h1
        cases bx <;> cases b
        · exact hlu rfl
        · exact hnot List.mem_cons_self
        · exact hnot List.mem_cons_self
        · exact hlu rfl
      have hlsubst : propSubstVar u (boolToProp (!b)) (litToProp l) = litToProp l :=
        propSubstVar_of_not_mem (by simp [hlvar.symm])
      simp only [clauseToProp_cons, propSubstVar_or, hlsubst, List.filter_cons, ne_eq, hlu,
        not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
      have hid := h0 Γ (litToProp l)
      change FregeBounded Γ (.imp (litToProp l) (litToProp l)) _ _ at hid
      have hM' := hM Γ (litToProp l) (propSubstVar u (boolToProp (!b)) (clauseToProp rest))
        (litToProp l) (clauseToProp (rest.filter (· ≠ (u, b))))
      change FregeBounded Γ
        (.imp (.imp (litToProp l) (litToProp l))
          (.imp (.imp (propSubstVar u (boolToProp (!b)) (clauseToProp rest))
            (clauseToProp (rest.filter (· ≠ (u, b)))))
            (.imp (.or (litToProp l) (propSubstVar u (boolToProp (!b)) (clauseToProp rest)))
              (.or (litToProp l) (clauseToProp (rest.filter (· ≠ (u, b)))))))) _ _ at hM'
      have hstep := (hM'.mp hid).mp hih
      have hszL := propSize_litToProp_le l
      refine hstep.mono (List.Subset.refl _) (by nlinarith) ?_
      simp only [propSize_imp, propSize_or]
      dsimp only [B]
      have hm4 : max (max (propSize (litToProp l))
          (propSize (propSubstVar u (boolToProp (!b)) (clauseToProp rest))))
          (max (propSize (litToProp l))
            (propSize (clauseToProp (rest.filter (· ≠ (u, b)))))) ≤
          12 * rest.length + 3 := by omega
      refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_ <;> nlinarith

end ClauseCombinators

/-! ### Unit propagation refutation (`φ ⊢₁ ⊥`) and Lemma `lem:ATA` (`mainlncs.tex:1176`) -/

/-- Syntactic size of a CNF formula: sum of `(c.length + 1)` over all clauses `c ∈ φ`. -/
@[expose] def cnfSize (φ : CNF V) : ℕ :=
  (φ.map (fun c => c.length + 1)).sum

theorem cnfSize_nil : cnfSize ([] : CNF V) = 0 := rfl

theorem cnfSize_cons (C : Clause V) (φ : CNF V) :
    cnfSize (C :: φ) = C.length + 1 + cnfSize φ := rfl

theorem cnfSize_eq_sum (φ : CNF V) : cnfSize φ = (φ.map (fun c => c.length + 1)).sum := rfl

theorem length_le_cnfSize (φ : CNF V) : φ.length ≤ cnfSize φ := by
  induction φ with
  | nil => simp [cnfSize]
  | cons c φ ih =>
    unfold cnfSize at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem clause_length_le_cnfSize {φ : CNF V} {c : Clause V} (hc : c ∈ φ) :
    c.length ≤ cnfSize φ := by
  induction φ with
  | nil => simp at hc
  | cons d φ ih =>
    unfold cnfSize at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hc with rfl | hc
    · omega
    · have := ih hc; omega

theorem numVars_le_cnfSize [DecidableEq V] (φ : CNF V) :
    φ.vars.toFinset.card ≤ cnfSize φ := by
  have h2 : (φ.map List.length).sum ≤ cnfSize φ := by
    induction φ with
    | nil => simp [cnfSize]
    | cons c φ ih =>
      unfold cnfSize at ih ⊢
      simp only [List.map_cons, List.sum_cons]
      omega
  have h1 : φ.vars.toFinset.card ≤ (φ.map List.length).sum := by
    rw [← CNF.length_vars]
    exact List.toFinset_card_le _
  exact h1.trans h2

/-- Unit propagation refutes `φ` (`φ ⊢₁ ⊥`) when the empty clause belongs to `φ.unitPropagate`. -/
@[expose] def UPRefutes [DecidableEq V] (φ : CNF V) : Prop :=
  [] ∈ φ.unitPropagate

instance [DecidableEq V] (φ : CNF V) : Decidable (UPRefutes φ) :=
  inferInstanceAs (Decidable ([] ∈ φ.unitPropagate))

theorem upRefutes_iff_mem_unitPropagate [DecidableEq V] {φ : CNF V} :
    UPRefutes φ ↔ [] ∈ φ.unitPropagate := Iff.rfl

/-- Negation of a clause `C` as a CNF of negated unit clauses `⋀_{l ∈ C} {¬l}`. -/
@[expose] def clauseNegUnits (C : Clause V) : CNF V :=
  C.map (fun l => [l.negate])

theorem clauseNegUnits_nil : clauseNegUnits ([] : Clause V) = [] := rfl

theorem clauseNegUnits_cons (l : Literal V) (C : Clause V) :
    clauseNegUnits (l :: C) = [l.negate] :: clauseNegUnits C := rfl

theorem clauseNegUnits_eq_map (C : Clause V) :
    clauseNegUnits C = C.map (fun l => [l.negate]) := rfl

/-- `φ.restrict v b` distributes over list append. -/
private theorem cnf_restrict_append [DecidableEq V] (φ ψ : CNF V) (v : V) (b : Bool) :
    (φ ++ ψ).restrict v b = φ.restrict v b ++ ψ.restrict v b := by
  simp [CNF.restrict]

/-- One step unfolding of `CNF.unitPropagate` when `findUnit? = none`. -/
private theorem unitPropagate_eq_of_findUnit?_none [DecidableEq V] {φ : CNF V}
    (h : φ.findUnit? = none) : φ.unitPropagate = φ := by
  unfold CNF.unitPropagate CNF.unitPropagateWithTrail
  cases hlen : φ.length with
  | zero => rfl
  | succ k => simp [CNF.unitPropagateWithTrailAux, h]

/-- Fuel independence of `unitPropagateWithTrailAux`. -/
private theorem unitPropagateWithTrailAux_eq [DecidableEq V] {n m : ℕ} {φ : CNF V}
    (hn : φ.length ≤ n) (hm : φ.length ≤ m) :
    CNF.unitPropagateWithTrailAux n φ = CNF.unitPropagateWithTrailAux m φ := by
  induction n generalizing m φ with
  | zero =>
    obtain rfl : φ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
    cases m <;> rfl
  | succ k ih =>
    cases hf : φ.findUnit? with
    | none =>
      cases m with
      | zero =>
        obtain rfl : φ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm)
        rfl
      | succ m' => simp [CNF.unitPropagateWithTrailAux, hf]
    | some l =>
      have hmem := CNF.mem_of_findUnit?_eq_some hf
      have hpos : 0 < φ.length := List.length_pos_of_mem hmem
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hlt : (φ.restrict l.1 l.2).length < φ.length :=
        CNF.length_restrict_lt hmem List.mem_cons_self
      simp only [CNF.unitPropagateWithTrailAux, hf]
      rw [ih (by omega) (by omega : (φ.restrict l.1 l.2).length ≤ m')]

/-- One step unfolding of `CNF.unitPropagate` when `findUnit? = some l`. -/
theorem unitPropagate_eq_of_findUnit?_some [DecidableEq V] {φ : CNF V} {l : Literal V}
    (h : φ.findUnit? = some l) :
    φ.unitPropagate = (φ.restrict l.1 l.2).unitPropagate := by
  have hmem := CNF.mem_of_findUnit?_eq_some h
  have hpos : 0 < φ.length := List.length_pos_of_mem hmem
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hlt : (φ.restrict l.1 l.2).length < φ.length :=
    CNF.length_restrict_lt hmem List.mem_cons_self
  unfold CNF.unitPropagate CNF.unitPropagateWithTrail
  rw [hk]
  simp only [CNF.unitPropagateWithTrailAux, h]
  rw [unitPropagateWithTrailAux_eq (by omega) le_rfl]

private def IsUPModel [DecidableEq V] (φ : CNF V) (M : Finset (Literal V)) : Prop :=
  (∀ l ∈ M, l.negate ∉ M) ∧
  ∀ C ∈ φ, (∃ l ∈ C, l ∈ M) ∨ 2 ≤ (C.filter (fun k => decide (k.negate ∉ M))).length

private theorem not_upRefutes_of_isUPModel [DecidableEq V] {φ : CNF V} {M : Finset (Literal V)}
    (hM : IsUPModel φ M) : ¬ UPRefutes φ := by
  induction φ using CNF.unitPropagate_ind with
  | base φ hnone =>
    intro hup
    rw [UPRefutes, unitPropagate_eq_of_findUnit?_none hnone] at hup
    rcases hM.2 [] hup with ⟨l, hl, _⟩ | hlen
    · exact absurd hl List.not_mem_nil
    · simp at hlen
  | step φ l hsome ih =>
    intro hup
    rw [UPRefutes, unitPropagate_eq_of_findUnit?_some hsome] at hup
    have hunit : [l] ∈ φ := CNF.mem_of_findUnit?_eq_some hsome
    have hlM : l ∈ M := by
      rcases hM.2 [l] hunit with ⟨k, hk, hkM⟩ | hlen
      · rwa [List.mem_singleton.1 hk] at hkM
      · have hle : ([l].filter (fun k => decide (k.negate ∉ M))).length ≤ ([l] : Clause V).length :=
          List.length_filter_le _ _
        simp only [List.length_singleton] at hle
        omega
    refine ih ⟨hM.1, fun C' hC' => ?_⟩ hup
    simp only [CNF.restrict, List.mem_map, List.mem_filter, decide_eq_true_eq] at hC'
    obtain ⟨C, ⟨hCφ, hlnotC⟩, rfl⟩ := hC'
    rcases hM.2 C hCφ with ⟨k, hkC, hkM⟩ | hlen
    · left
      have hkne : k ≠ l.negate := fun heq => hM.1 l hlM (heq ▸ hkM)
      refine ⟨k, List.mem_filter.2 ⟨hkC, ?_⟩, hkM⟩
      have hne_pair : k ≠ (l.1, !l.2) := by rcases l with ⟨v, b⟩; exact hkne
      simp [hne_pair]
    · right
      have hfeq : (C.filter (fun x : Literal V => decide (x ≠ (l.1, !l.2)))).filter
          (fun k : Literal V => decide (Std.Sat.Literal.negate k ∉ M)) =
          C.filter (fun k : Literal V => decide (Std.Sat.Literal.negate k ∉ M)) := by
        rw [List.filter_filter]
        refine List.filter_congr fun k _ => ?_
        by_cases hk : Std.Sat.Literal.negate k ∈ M
        · simp [hk]
        · have hne : k ≠ (l.1, !l.2) := by
            rintro rfl
            apply hk
            rcases l with ⟨v, b⟩
            cases b <;> simpa [Std.Sat.Literal.negate] using hlM
          simp [hk, hne]
      simpa only [hfeq] using hlen

private theorem exists_isUPModel_of_not_upRefutes [DecidableEq V] {φ : CNF V}
    (h : ¬ UPRefutes φ) : ∃ M : Finset (Literal V), IsUPModel φ M := by
  induction φ using CNF.unitPropagate_ind with
  | base φ hnone =>
    rw [UPRefutes, unitPropagate_eq_of_findUnit?_none hnone] at h
    refine ⟨∅, by simp, fun C hC => Or.inr ?_⟩
    have hne0 : C ≠ [] := fun heq => h (heq ▸ hC)
    have hne1 : C.length ≠ 1 := by
      intro h1
      obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 h1
      have hup1 : φ.unitPropagate = φ := unitPropagate_eq_of_findUnit?_none hnone
      have := CNF.length_ne_one_of_mem_unitPropagate (hup1 ▸ hC)
      simp at this
    have hlen : 2 ≤ C.length := by
      cases C with
      | nil => exact absurd rfl hne0
      | cons a rest =>
        cases rest with
        | nil => simp at hne1
        | cons b rest' => simp
    simpa using hlen
  | step φ l hsome ih =>
    rw [UPRefutes, unitPropagate_eq_of_findUnit?_some hsome] at h
    obtain ⟨M', hM'⟩ := ih h
    let M : Finset (Literal V) := insert l (M'.filter (fun k => k.1 ≠ l.1))
    refine ⟨M, ?_, fun C hC => ?_⟩
    · intro k hk hkn
      simp only [M, Finset.mem_insert, Finset.mem_filter] at hk hkn
      rcases hk with rfl | ⟨hkM', hkne⟩
      · rcases hkn with heq | ⟨_, hne⟩
        · rcases k with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate] at heq
        · simp [Std.Sat.Literal.negate] at hne
      · rcases hkn with heq | ⟨hknM', _⟩
        · have : k.1 = l.1 := by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq
          exact hkne this
        · exact hM'.1 k hkM' hknM'
    · by_cases hlC : l ∈ C
      · exact Or.inl ⟨l, hlC, Finset.mem_insert_self l _⟩
      · have hC' : C.filter (fun k => decide (k ≠ (l.1, !l.2))) ∈ φ.restrict l.1 l.2 := by
          simp only [CNF.restrict, List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨C, ⟨hC, by rcases l with ⟨v, b⟩; exact hlC⟩, rfl⟩
        rcases hM'.2 _ hC' with ⟨k, hk', hkM'⟩ | hlen
        · obtain ⟨hkC, hkne⟩ := List.mem_filter.1 hk'
          have hkv : k.1 ≠ l.1 := by
            intro hfst
            rcases k with ⟨vk, bk⟩; rcases l with ⟨vl, bl⟩
            dsimp only at hfst; subst hfst
            cases bl <;> cases bk <;> simp_all
          exact Or.inl ⟨k, hkC, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hkM', hkv⟩)⟩
        · right
          refine hlen.trans ?_
          rw [List.filter_filter]
          have hsub : ∀ k ∈ C,
              (decide (Std.Sat.Literal.negate k ∉ M') && decide (k ≠ (l.1, !l.2))) = true →
              decide (Std.Sat.Literal.negate k ∉ M) = true := fun k _ hk => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hk ⊢
            intro hknM
            simp only [M, Finset.mem_insert, Finset.mem_filter] at hknM
            rcases hknM with heq | ⟨hknM', _⟩
            · apply hk.2
              rcases k with ⟨vk, bk⟩; rcases l with ⟨vl, bl⟩
              simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at heq
              cases bl <;> cases bk <;> simp_all
            · exact hk.1 hknM'
          have hlen_le : ∀ (L : List (Literal V)) (p q : Literal V → Bool),
              (∀ a ∈ L, p a = true → q a = true) →
              (L.filter p).length ≤ (L.filter q).length := by
            intro L p q hpq
            induction L with
            | nil => simp
            | cons a rest ihc =>
              simp only [List.filter_cons]
              have hrest := ihc fun k hk => hpq k (List.mem_cons_of_mem _ hk)
              cases hp : p a
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases q a <;> simp <;> omega
              · have hq : q a = true := hpq a List.mem_cons_self hp
                simp only [hq, ↓reduceIte, List.length_cons]
                omega
          exact hlen_le C _ _ hsub

/-- Monotonicity of unit-propagation refutation (`φ ⊆ ψ → (φ ⊢₁ ⊥) → (ψ ⊢₁ ⊥)`). -/
theorem UPRefutes.mono [DecidableEq V] {φ ψ : CNF V} (h : UPRefutes φ) (hsub : φ ⊆ ψ) :
    UPRefutes ψ := by
  by_contra hnot
  obtain ⟨M, hM⟩ := exists_isUPModel_of_not_upRefutes hnot
  exact not_upRefutes_of_isUPModel ⟨hM.1, fun C hC => hM.2 C (hsub hC)⟩ h

/-- Lifting a resolution proof preserves its line count. -/
private theorem isProof_lift_length [DecidableEq V] {φ : CNF V} {ls' : List (Clause V)}
    {v : V} {b : Bool} (h : (φ.restrict v b).IsProof ls') :
    ∃ ls, φ.IsProof ls ∧ ls.length = ls'.length ∧
      (∀ c' ∈ ls', ∃ c ∈ ls, (∀ l ∈ c', l ∈ c) ∧ ∀ l ∈ c, l ∈ c' ∨ l = (v, !b)) := by
  induction h with
  | nil => exact ⟨[], .nil, rfl, by simp⟩
  | @mem ls' c' _ hc' ih =>
    obtain ⟨ls, h, hlen, hup⟩ := ih
    obtain ⟨d, hd, hsub, hsup⟩ := CNF.exists_of_mem_restrict hc'
    refine ⟨d :: ls, h.mem hd, by simp [hlen], List.forall_mem_cons.2
      ⟨⟨d, List.mem_cons_self, hsub, hsup⟩,
       fun e he => List.exists_mem_cons_of_exists (hup e he)⟩⟩
  | @resolvent ls' c₁' c₂' u _ h₁ h₂ hu₁ hu₂ ih =>
    obtain ⟨ls, h, hlen, hup⟩ := ih
    obtain ⟨d₁, hd₁, hsub₁, hsup₁⟩ := hup c₁' h₁
    obtain ⟨d₂, hd₂, hsub₂, hsup₂⟩ := hup c₂' h₂
    refine ⟨d₁.resolvent d₂ u :: ls, h.resolvent u hd₁ hd₂ (hsub₁ _ hu₁) (hsub₂ _ hu₂),
      by simp [hlen], List.forall_mem_cons.2
      ⟨⟨_, List.mem_cons_self, Clause.resolvent_subset_resolvent hsub₁ hsub₂,
        Clause.resolvent_subset_resolvent_or_eq hsup₁ hsup₂⟩,
       fun e he => List.exists_mem_cons_of_exists (hup e he)⟩⟩

/-- Restricting a list of unit clauses when `l.negate` is absent simply filters out `l`. -/
private theorem restrict_map_singleton_of_not_mem [DecidableEq V]
    (assumps : List (Literal V)) (l : Literal V) (hnot : l.negate ∉ assumps) :
    CNF.restrict (assumps.map (fun m => [m])) l.1 l.2 =
      (assumps.filter (· ≠ l)).map (fun m => [m]) := by
  induction assumps with
  | nil => rfl
  | cons m ms ih =>
    have hnot' : l.negate ∉ ms := fun h => hnot (List.mem_cons_of_mem _ h)
    have hm_ne_neg : m ≠ l.negate := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot_neg_eq : m ≠ (l.1, !l.2) := by
      obtain ⟨v, b⟩ := l
      exact hm_ne_neg
    change CNF.restrict ([m] :: ms.map (fun x => [x])) l.1 l.2 = _
    simp only [CNF.restrict, List.filter_cons, List.mem_singleton] at ih ⊢
    by_cases hml : m = l
    · subst hml
      have hpair : (m.1, m.2) = m := rfl
      simp only [hpair, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ne_eq]
      exact ih hnot'
    · have hpair : (l.1, l.2) ≠ m := Ne.symm hml
      simp only [hpair, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
        List.filter_cons, ne_eq, hnot_neg_eq, List.filter_nil, hml]
      exact congrArg ([m] :: ·) (ih hnot')

/-- **Lemma `lem:ATA` (`mainlncs.tex:1176`), clausal form**: if `φ ∧ assumps ⊢₁ ⊥`, then either
`assumps` contains a complementary pair `{l, ¬l}`, or there is a resolution proof from `φ` of a
subclause `c ⊆ assumps.map negate` of length at most `2 * (φ.length + assumps.length) + 1`. -/
theorem ata_resolution_subclause [DecidableEq V] (φ : CNF V) (assumps : List (Literal V))
    (h : UPRefutes (φ ++ assumps.map (fun l => [l]))) :
    (∃ v, (v, true) ∈ assumps ∧ (v, false) ∈ assumps) ∨
      ∃ ls c, φ.IsProof ls ∧ c ∈ ls ∧ (∀ l ∈ c, l ∈ assumps.map Std.Sat.Literal.negate) ∧
        ls.length ≤ 2 * (φ.length + assumps.length) + 1 := by
  induction hn : (φ ++ assumps.map (fun l => [l])).numVars using Nat.strong_induction_on
      generalizing φ assumps with
  | ind n ih =>
    cases hf : (φ ++ assumps.map (fun l => [l])).findUnit? with
    | none =>
      have hup := unitPropagate_eq_of_findUnit?_none hf
      rw [UPRefutes, hup, List.mem_append] at h
      rcases h with hφ | hass
      · exact Or.inr ⟨[[]], [], CNF.IsProof.nil.mem hφ, List.mem_cons_self, by simp, by simp⟩
      · obtain ⟨l, _, hl⟩ := List.mem_map.1 hass
        simp at hl
    | some l =>
      have hunit : [l] ∈ φ ++ assumps.map (fun m => [m]) := CNF.mem_of_findUnit?_eq_some hf
      have hlt : ((φ ++ assumps.map (fun m => [m])).restrict l.1 l.2).numVars < n := by
        rw [← hn]
        exact CNF.numVars_restrict_lt (CNF.mem_vars_of_findUnit?_eq_some hf)
      have hup' : UPRefutes ((φ ++ assumps.map (fun m => [m])).restrict l.1 l.2) := by
        unfold UPRefutes at h ⊢
        rwa [unitPropagate_eq_of_findUnit?_some hf] at h
      rw [cnf_restrict_append] at hup' hlt
      by_cases hneg : l.negate ∈ assumps
      · rcases List.mem_append.1 hunit with hφ | hass
        · refine Or.inr ⟨[[l]], [l], CNF.IsProof.nil.mem hφ, List.mem_cons_self, ?_, by simp⟩
          intro m hm
          rw [List.mem_singleton.1 hm]
          exact List.mem_map.2 ⟨l.negate, hneg, negate_negate l⟩
        · obtain ⟨m, hm, hml⟩ := List.mem_map.1 hass
          obtain rfl : m = l := by simpa using hml
          obtain ⟨v, b⟩ := m
          cases b
          · exact Or.inl ⟨v, hneg, hm⟩
          · exact Or.inl ⟨v, hm, hneg⟩
      · rw [restrict_map_singleton_of_not_mem assumps l hneg] at hup' hlt
        have hrec := ih _ hlt (φ.restrict l.1 l.2) (assumps.filter (· ≠ l)) hup' rfl
        rcases hrec with ⟨v, hv1, hv2⟩ | ⟨ls', c', hls', hc', hsub', hlen'⟩
        · exact Or.inl ⟨v, (List.mem_filter.1 hv1).1, (List.mem_filter.1 hv2).1⟩
        · obtain ⟨ls, hls, hlenEq, hup⟩ := isProof_lift_length hls'
          obtain ⟨d, hd, _, hd_sub⟩ := hup c' hc'
          have hlen_phi : (φ.restrict l.1 l.2).length ≤ φ.length := CNF.length_restrict_le φ l.1 l.2
          have hlen_ass : (assumps.filter (· ≠ l)).length ≤ assumps.length :=
            List.length_filter_le _ _
          rcases List.mem_append.1 hunit with hφ | hass
          · have hlt_phi : (φ.restrict l.1 l.2).length < φ.length :=
              CNF.length_restrict_lt hφ List.mem_cons_self
            by_cases hld : l.negate ∈ d
            · obtain ⟨v, b⟩ := l
              cases b
              · have hls1 : φ.IsProof ([(v, false)] :: ls) := hls.mem hφ
                have hls2 : φ.IsProof (d.resolvent [(v, false)] v :: [(v, false)] :: ls) :=
                  hls1.resolvent v (List.mem_cons_of_mem _ hd) List.mem_cons_self hld
                    List.mem_cons_self
                refine Or.inr ⟨_, d.resolvent [(v, false)] v, hls2, List.mem_cons_self, ?_, ?_⟩
                · intro m hm
                  rcases Clause.mem_resolvent.1 hm with ⟨hmd, hne⟩ | ⟨hm1, hne⟩
                  · have hmc' : m ∈ c' := (hd_sub m hmd).resolve_right hne
                    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hsub' m hmc')
                    exact List.mem_map.2 ⟨a, (List.mem_filter.1 ha).1, rfl⟩
                  · exact absurd (List.mem_singleton.1 hm1) hne
                · simp only [List.length_cons]; omega
              · have hls1 : φ.IsProof ([(v, true)] :: ls) := hls.mem hφ
                have hls2 : φ.IsProof (Clause.resolvent [(v, true)] d v :: [(v, true)] :: ls) :=
                  hls1.resolvent v List.mem_cons_self (List.mem_cons_of_mem _ hd)
                    List.mem_cons_self hld
                refine Or.inr ⟨_, Clause.resolvent [(v, true)] d v, hls2, List.mem_cons_self, ?_,
                  ?_⟩
                · intro m hm
                  rcases Clause.mem_resolvent.1 hm with ⟨hm1, hne⟩ | ⟨hmd, hne⟩
                  · exact absurd (List.mem_singleton.1 hm1) hne
                  · have hmc' : m ∈ c' := (hd_sub m hmd).resolve_right hne
                    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hsub' m hmc')
                    exact List.mem_map.2 ⟨a, (List.mem_filter.1 ha).1, rfl⟩
                · simp only [List.length_cons]; omega
            · refine Or.inr ⟨ls, d, hls, hd, ?_, by omega⟩
              intro m hm
              have hneg_eq : l.negate = (l.1, !l.2) := by cases l; rfl
              have hmc' : m ∈ c' :=
                (hd_sub m hm).resolve_right (fun heq => hld (hneg_eq ▸ heq ▸ hm))
              obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hsub' m hmc')
              exact List.mem_map.2 ⟨a, (List.mem_filter.1 ha).1, rfl⟩
          · obtain ⟨m, hm, hml⟩ := List.mem_map.1 hass
            have hml' : m = l := by simpa using hml
            subst hml'
            have hlt_ass : (assumps.filter (· ≠ m)).length < assumps.length :=
              List.length_filter_lt_length_iff_exists.2 ⟨m, hm, by simp⟩
            refine Or.inr ⟨ls, d, hls, hd, ?_, by omega⟩
            intro k hk
            rcases hd_sub k hk with hkc' | rfl
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hsub' k hkc')
              exact List.mem_map.2 ⟨a, (List.mem_filter.1 ha).1, rfl⟩
            · exact List.mem_map.2 ⟨m, hm, by cases m; rfl⟩

/-- Helper simulating a resolution proof in Frege while deduplicating each line to bound clause
length by `2 * S`. -/
private theorem frege_sim_resolution_dedup [DecidableEq V]
    {cR BR cW BW : ℕ}
    (hR : ∀ (Γ : List (Proposition V)) (c₁ c₂ : Clause V) (v : V),
      clauseToProp c₁ ∈ Γ → clauseToProp c₂ ∈ Γ →
      FregeBounded Γ (clauseToProp (c₁.resolvent c₂ v))
        (cR * (c₁.length + c₂.length + 1)) (BR * (c₁.length + c₂.length + 1)))
    (hW : ∀ (Γ : List (Proposition V)) (c₁ c₂ : Clause V),
      (∀ l ∈ c₁, l ∈ c₂) →
      FregeBounded Γ (.imp (clauseToProp c₁) (clauseToProp c₂))
        (cW * (c₁.length + 1) * (c₂.length + 1)) (BW * (c₁.length + c₂.length + 1)))
    {φ : CNF V} {ls : List (Clause V)} {S : ℕ} (hS1 : 1 ≤ S)
    (hS_vars : φ.vars.toFinset.card ≤ S) (hS_cnf : cnfSize φ ≤ S)
    (hls : φ.IsProof ls) :
    ∃ L, Frege.IsProof (φ.map clauseToProp) L ∧
      (∀ d ∈ ls, clauseToProp d.dedup ∈ L) ∧
      L.length ≤ (6 * cR + 15 * cW + 8) * S ^ 2 * ls.length ∧
      ∀ A ∈ L, propSize A ≤ (8 * BR + 8 * BW + 12) * S := by
  have hdedup_len : ∀ {ls' : List (Clause V)}, φ.IsProof ls' →
    ∀ d ∈ ls', d.dedup.length ≤ 2 * S := by
    intro ls' hp d hd
    have h1 : d.dedup.length = d.width := by rw [Clause.width, List.card_toFinset]
    rw [h1]
    exact (hp.width_le hd).trans (by omega)
  induction hls with
  | nil => exact ⟨[], .nil, by simp, by simp, by simp⟩
  | @mem ls d hprev hd ih =>
    obtain ⟨L, hL, hmem, hLlen, hLsz⟩ := ih
    have hd_len : d.length ≤ S := (clause_length_le_cnfSize hd).trans hS_cnf
    have hd_dlen : d.dedup.length ≤ 2 * S := hdedup_len (hprev.mem hd) d List.mem_cons_self
    have hw := (hW [clauseToProp d] d d.dedup (fun l hl => List.mem_dedup.2 hl)).mp
      (FregeBounded.hyp List.mem_cons_self)
    obtain ⟨M, hM, hMd, hMlen, hMsz⟩ := hw
    obtain ⟨M', hM', hM'mem, hM'sub, -, -⟩ :=
      (Frege.isProof_iff_lineProof.1 hM).comp (Frege.isProof_iff_lineProof.1 hL) fun x hx => by
        rw [List.mem_singleton.1 hx]
        exact Or.inl (List.mem_map_of_mem hd)
    refine ⟨M' ++ L, Frege.isProof_iff_lineProof.2 hM', ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hM'mem _ hMd
      · exact List.mem_append_right _ (hmem e he)
    · rw [List.length_append, List.length_cons]
      have hM_sub := hM'sub.length_le
      have hprod : (d.length + 1) * (d.dedup.length + 1) ≤ (2 * S) * (3 * S) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hM_le : M'.length ≤ cW * (6 * S ^ 2) + 2 := by
        calc M'.length ≤ M.length := hM_sub
          _ ≤ cW * (d.length + 1) * (d.dedup.length + 1) + 1 + 1 := hMlen
          _ = cW * ((d.length + 1) * (d.dedup.length + 1)) + 2 := by rw [Nat.mul_assoc]
          _ ≤ cW * ((2 * S) * (3 * S)) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hprod) 2
          _ = cW * (6 * S ^ 2) + 2 := by nlinarith
      nlinarith
    · intro A hA
      rcases List.mem_append.1 hA with hA | hA
      · have := hMsz A (hM'sub.subset hA)
        have hszd := propSize_clauseToProp_le d
        have hszdd := propSize_clauseToProp_le d.dedup
        have hmax : max (max (BW * (d.length + d.dedup.length + 1)) (propSize (clauseToProp d)))
            (propSize (clauseToProp d.dedup)) ≤ (8 * BR + 8 * BW + 12) * S := by
          refine max_le (max_le ?_ ?_) ?_ <;> nlinarith
        exact this.trans hmax
      · exact hLsz A hA
  | @resolvent ls c₁ c₂ v hprev h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨L, hL, hmem, hLlen, hLsz⟩ := ih
    have hc1_len : c₁.dedup.length ≤ 2 * S := hdedup_len hprev c₁ h₁
    have hc2_len : c₂.dedup.length ≤ 2 * S := hdedup_len hprev c₂ h₂
    have hres_dlen : (c₁.resolvent c₂ v).dedup.length ≤ 2 * S :=
      hdedup_len (hprev.resolvent v h₁ h₂ hv₁ hv₂) _ List.mem_cons_self
    have hstep1 := hR [clauseToProp c₁.dedup, clauseToProp c₂.dedup] c₁.dedup c₂.dedup v
      (by simp) (by simp)
    have hsub_res : ∀ l ∈ Clause.resolvent c₁.dedup c₂.dedup v, l ∈ (c₁.resolvent c₂ v).dedup := by
      intro l hl
      rw [List.mem_dedup, Clause.mem_resolvent]
      rcases Clause.mem_resolvent.1 hl with ⟨h1', hne⟩ | ⟨h2', hne⟩
      · exact Or.inl ⟨List.mem_dedup.1 h1', hne⟩
      · exact Or.inr ⟨List.mem_dedup.1 h2', hne⟩
    have hstep2 := (hW [clauseToProp c₁.dedup, clauseToProp c₂.dedup]
      (Clause.resolvent c₁.dedup c₂.dedup v) (c₁.resolvent c₂ v).dedup hsub_res).mp hstep1
    obtain ⟨M, hM, hMd, hMlen, hMsz⟩ := hstep2
    obtain ⟨M', hM', hM'mem, hM'sub, -, -⟩ :=
      (Frege.isProof_iff_lineProof.1 hM).comp (Frege.isProof_iff_lineProof.1 hL) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inr (hmem c₁ h₁)
        · exact Or.inr (hmem c₂ h₂)
    have hrlen : (Clause.resolvent c₁.dedup c₂.dedup v).length ≤ 4 * S :=
      (Clause.length_resolvent_le _ _ _).trans (by omega)
    refine ⟨M' ++ L, Frege.isProof_iff_lineProof.2 hM', ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hM'mem _ hMd
      · exact List.mem_append_right _ (hmem e he)
    · rw [List.length_append, List.length_cons]
      have hM_sub := hM'sub.length_le
      have hprod : ((Clause.resolvent c₁.dedup c₂.dedup v).length + 1) *
          ((c₁.resolvent c₂ v).dedup.length + 1) ≤ (5 * S) * (3 * S) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hM_le : M'.length ≤ cW * (15 * S ^ 2) + cR * (5 * S) + 1 := by
        calc M'.length ≤ M.length := hM_sub
          _ ≤ cW * ((Clause.resolvent c₁.dedup c₂.dedup v).length + 1) *
                ((c₁.resolvent c₂ v).dedup.length + 1) +
                cR * (c₁.dedup.length + c₂.dedup.length + 1) + 1 := hMlen
          _ = cW * (((Clause.resolvent c₁.dedup c₂.dedup v).length + 1) *
                ((c₁.resolvent c₂ v).dedup.length + 1)) +
                cR * (c₁.dedup.length + c₂.dedup.length + 1) + 1 := by rw [Nat.mul_assoc]
          _ ≤ cW * ((5 * S) * (3 * S)) + cR * (5 * S) + 1 := by
              have h1 := Nat.mul_le_mul_left cW hprod
              have h2 := Nat.mul_le_mul_left cR (by omega : c₁.dedup.length + c₂.dedup.length + 1 ≤
                5 * S)
              omega
          _ = cW * (15 * S ^ 2) + cR * (5 * S) + 1 := by nlinarith
      have hS2 : S ≤ S ^ 2 := by nlinarith
      nlinarith
    · intro A hA
      rcases List.mem_append.1 hA with hA | hA
      · have := hMsz A (hM'sub.subset hA)
        have hszd := propSize_clauseToProp_le (c₁.resolvent c₂ v).dedup
        have hmax : max (max (BW * ((Clause.resolvent c₁.dedup c₂.dedup v).length +
            (c₁.resolvent c₂ v).dedup.length + 1))
            (BR * (c₁.dedup.length + c₂.dedup.length + 1)))
            (propSize (clauseToProp (c₁.resolvent c₂ v).dedup)) ≤
            (8 * BR + 8 * BW + 12) * S := by
          refine max_le (max_le ?_ ?_) ?_ <;> nlinarith
        exact this.trans hmax
      · exact hLsz A hA

/-- **Lemma `lem:ATA` (`mainlncs.tex:1176`), Frege form**: if `φ ∧ ¬C ⊢₁ ⊥`, then `clauseToProp C`
has a polynomial-size Frege proof from `φ.map clauseToProp`. -/
theorem frege_of_ata [DecidableEq V] :
    ∃ c B : ℕ, ∀ (φ : CNF V) (C : Clause V),
      UPRefutes (φ ++ clauseNegUnits C) →
      FregeBounded (φ.map clauseToProp) (clauseToProp C)
        (c * (cnfSize φ + C.length + 1) ^ 3)
        (B * (cnfSize φ + C.length + 1)) := by
  obtain ⟨cT, BT, hT⟩ := frege_clause_taut
  obtain ⟨cW, BW, hW⟩ := frege_clause_weaken
  obtain ⟨cR, BR, hR⟩ := frege_clause_res (V := V)
  let c := 64 * (cT + cW + cR + 4)
  let B := 16 * (BT + BW + BR + 4)
  refine ⟨c, B, fun φ C hup => ?_⟩
  set S := cnfSize φ + C.length + 1
  have hS1 : 1 ≤ S := by omega
  have hS_phi : φ.length ≤ cnfSize φ := length_le_cnfSize φ
  have hS_vars : φ.vars.toFinset.card ≤ S := (numVars_le_cnfSize φ).trans (by omega)
  have hS_cnf : cnfSize φ ≤ S := by omega
  have hS_C : C.length + 1 ≤ S := by omega
  have hup_eq : φ ++ (C.map Std.Sat.Literal.negate).map (fun l => [l]) = φ ++ clauseNegUnits C := by
    simp [clauseNegUnits]
  have hres := ata_resolution_subclause φ (C.map Std.Sat.Literal.negate) (hup_eq ▸ hup)
  rcases hres with ⟨v, hv1, hv2⟩ | ⟨ls, cl, hls, hcl, hsub, hlen⟩
  · obtain ⟨l1, hl1, he1⟩ := List.mem_map.1 hv1
    obtain ⟨l2, hl2, he2⟩ := List.mem_map.1 hv2
    have h1 : (v, false) ∈ C := by
      have : l1 = (v, false) := by
        have := congrArg Std.Sat.Literal.negate he1
        simpa [Std.Sat.Literal.negate] using this
      exact this ▸ hl1
    have h2 : (v, true) ∈ C := by
      have : l2 = (v, true) := by
        have := congrArg Std.Sat.Literal.negate he2
        simpa [Std.Sat.Literal.negate] using this
      exact this ▸ hl2
    have ht := hT (φ.map clauseToProp) C v h2 h1
    refine ht.mono (List.Subset.refl _) ?_ ?_
    · have hS2 : S ≤ S ^ 2 := by nlinarith
      have hS3 : S ^ 2 ≤ S ^ 3 := by nlinarith
      dsimp only [c]; nlinarith
    · dsimp only [B]; nlinarith
  · obtain ⟨L, hL, hmem, hLlen, hLsz⟩ :=
      frege_sim_resolution_dedup hR (fun Γ c₁ c₂ h => hW Γ c₁ c₂ h) hS1 hS_vars hS_cnf hls
    have hcl_sub_C : ∀ l ∈ cl.dedup, l ∈ C := by
      intro l hl
      have := hsub l (List.mem_dedup.1 hl)
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 this
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
      simpa using hk
    have hcl_len : cl.dedup.length ≤ 2 * S := by
      have h1 : cl.dedup.length = cl.width := by rw [Clause.width, List.card_toFinset]
      rw [h1]; exact (hls.width_le hcl).trans (by omega)
    have hwC := (hW [clauseToProp cl.dedup] cl.dedup C hcl_sub_C).mp
      (FregeBounded.hyp List.mem_cons_self)
    obtain ⟨M, hM, hMC, hMlen, hMsz⟩ := hwC
    obtain ⟨M', hM', hM'mem, hM'sub, -, -⟩ :=
      (Frege.isProof_iff_lineProof.1 hM).comp (Frege.isProof_iff_lineProof.1 hL) fun x hx => by
        rw [List.mem_singleton.1 hx]
        exact Or.inr (hmem cl hcl)
    have hls_len : ls.length ≤ 2 * S + 1 := by
      simp only [List.length_map] at hlen; omega
    refine ⟨M' ++ L, Frege.isProof_iff_lineProof.2 hM', hM'mem _ hMC, ?_, ?_⟩
    · rw [List.length_append]
      have hM_sub := hM'sub.length_le
      have hS2 : S ≤ S ^ 2 := by nlinarith
      have hS3 : S ^ 2 ≤ S ^ 3 := by nlinarith
      dsimp only [c]
      have hL2 : L.length ≤ (6 * cR + 15 * cW + 8) * S ^ 2 * (2 * S + 1) :=
        hLlen.trans (Nat.mul_le_mul_left _ hls_len)
      have hprodC : (cl.dedup.length + 1) * (C.length + 1) ≤ (2 * S + 1) * S :=
        Nat.mul_le_mul (by omega) (by omega)
      have hM2 : M'.length ≤ cW * ((2 * S + 1) * S) + 2 := by
        calc M'.length ≤ M.length := hM_sub
          _ ≤ cW * (cl.dedup.length + 1) * (C.length + 1) + 1 + 1 := hMlen
          _ = cW * ((cl.dedup.length + 1) * (C.length + 1)) + 2 := by rw [Nat.mul_assoc]
          _ ≤ cW * ((2 * S + 1) * S) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hprodC) 2
      nlinarith
    · intro A hA
      rcases List.mem_append.1 hA with hA | hA
      · have := hMsz A (hM'sub.subset hA)
        have hszcl := propSize_clauseToProp_le cl.dedup
        have hszC := propSize_clauseToProp_le C
        have hmax : max (max (BW * (cl.dedup.length + C.length + 1))
            (propSize (clauseToProp cl.dedup)))
            (propSize (clauseToProp C)) ≤ B * S := by
          dsimp only [B]; refine max_le (max_le ?_ ?_) ?_ <;> nlinarith
        exact this.trans hmax
      · exact (hLsz A hA).trans (by dsimp only [B]; nlinarith)

end Papers.arxiv_2505_20069
