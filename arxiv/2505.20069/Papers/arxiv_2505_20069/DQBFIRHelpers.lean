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

public import Papers.arxiv_2505_20069.DQBFIR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frege Clause Combinators for `DQBF-IR-calc` Simulation

This module factors out the defining-clause extraction and disjunction-elimination Frege combinators
used in the proof of **Theorem 1** (`DQBFIRSim.lean`).

## Main definitions

- `Papers.arxiv_2505_20069.annDefClause`: defining clause `¬α ∨ (v, b) ∨ (x, !b)` for an
  annotated existential variable `(x, α)`.

## Main results

- `Papers.arxiv_2505_20069.frege_def_clauses_of_indExt`: linear-size extraction of defining
  clauses `¬α ∨ v ∨ ¬x` and `¬α ∨ ¬v ∨ x` from `indExtAndFormula α v [(x, true)]`.
- `Papers.arxiv_2505_20069.frege_clause_elim_sum`: disjunction elimination summing per-literal
  derivation line bounds.
- `Papers.arxiv_2505_20069.frege_lit_imp_of_clause`: implication `l → T` from a clause
  `D ⊆ (¬l :: T)`.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

private theorem sch_step_pos :
    IsTautology (Proposition.imp (.imp (.imp (.atom (1 : Fin 4)) (.atom 2)) (.atom 3))
      (.imp (.imp (.and (.atom 0) (.atom 1)) (.atom 2))
        (.or (Proposition.neg (.atom 0)) (.atom 3)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, Proposition.eval_or_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_step_neg :
    IsTautology (Proposition.imp (.imp (.imp (.atom (1 : Fin 4)) (.atom 2)) (.atom 3))
      (.imp (.imp (.and (Proposition.neg (.atom 0)) (.atom 1)) (.atom 2))
        (.or (.atom 0) (.atom 3)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, Proposition.eval_or_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_base_iff_pos :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 2)) (.and (.atom 1) Proposition.verum)))
      (.or (.atom 0) (.or (Proposition.neg (.atom 1)) .falsum))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_base_iff_neg :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 2)) (.and (.atom 1) Proposition.verum)))
      (.or (Proposition.neg (.atom 0)) (.or (.atom 1) .falsum))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_neg_lit_imp_pos :
    IsTautology (Proposition.imp (.or (Proposition.neg (.atom (0 : Fin 2))) (.atom 1))
      (.imp (.atom 0) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_neg_lit_imp_neg :
    IsTautology (Proposition.imp (.or (.atom (0 : Fin 2)) (.atom 1))
      (.imp (Proposition.neg (.atom 0)) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_falsum_imp_ir :
    IsTautology (Proposition.imp .falsum (.atom (0 : Fin 1))) := by
  intro σ; simp [Proposition.eval_imp_bool]

private theorem sch_or_elim_ir :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (.atom 2))
      (.imp (.imp (.atom 1) (.atom 2)) (.imp (.or (.atom 0) (.atom 1)) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

/-- Defining clause `¬α ∨ (v, b) ∨ (x, !b)` for annotated variable `(x, α)`. -/
@[expose] def annDefClause (α : List (Literal V)) (v x : V) (b : Bool) : Clause V :=
  α.map Std.Sat.Literal.negate ++ [(v, b), (x, !b)]

theorem annDefClause_eq_append (α : List (Literal V)) (v x : V) (b : Bool) :
    annDefClause α v x b = α.map Std.Sat.Literal.negate ++ [(v, b), (x, !b)] := rfl

/-- Extract both defining clauses `¬α ∨ v ∨ ¬x` and `¬α ∨ ¬v ∨ x` from
`indExtAndFormula α v [(x, true)]` in `O(|α| + 1)` lines and `O(|α| + 1)` formula size. -/
theorem frege_def_clauses_of_indExt :
    ∃ c B : ℕ, ∀ (Γ : List (Proposition V)) (α : List (Literal V)) (v x : V),
      indExtAndFormula α v [(x, true)] ∈ Γ →
      FregeBounded Γ (clauseToProp (annDefClause α v x true))
        (c * (α.length + 1)) (B * (α.length + 1)) ∧
      FregeBounded Γ (clauseToProp (annDefClause α v x false))
        (c * (α.length + 1)) (B * (α.length + 1)) := by
  obtain ⟨nP, BP, hP⟩ := frege_taut4 _ sch_step_pos
  obtain ⟨nN, BN, hN⟩ := frege_taut4 _ sch_step_neg
  obtain ⟨nBP, BBP, hBP⟩ := frege_taut2 _ sch_base_iff_pos
  obtain ⟨nBN, BBN, hBN⟩ := frege_taut2 _ sch_base_iff_neg
  let c := max (max nBP nBN) (max nP nN + 2) + 2
  let B := 32 * (BP + BN + BBP + BBN + 8)
  have hbuild : ∀ (b : Bool) (Γ : List (Proposition V)) (α : List (Literal V)) (v x : V),
      FregeBounded Γ
        (.imp (indExtAndFormula α v [(x, true)]) (clauseToProp (annDefClause α v x b)))
        (c * (α.length + 1)) (B * (α.length + 1)) := by
    intro b Γ α v x
    induction α with
    | nil =>
      cases b
      · have h := hBN Γ (.atom v) (.atom x)
        change FregeBounded Γ
          (.imp (.imp Proposition.verum (propIff (.atom v) (.and (.atom x) Proposition.verum)))
            (.or (Proposition.neg (.atom v)) (.or (.atom x) .falsum))) _ _ at h
        have hEq1 : indExtAndFormula [] v [(x, true)] =
            .imp Proposition.verum (propIff (.atom v) (.and (.atom x) Proposition.verum)) := by
          simp [indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_true]
        have hEq2 : clauseToProp (annDefClause [] v x false) =
            .or (Proposition.neg (.atom v)) (.or (.atom x) .falsum) := by
          simp [annDefClause, clauseToProp_cons, clauseToProp_nil, litToProp_true, litToProp_false]
        rw [hEq1, hEq2]
        refine h.mono (List.Subset.refl _)
          (by simp only [List.length_nil, zero_add, mul_one]; dsimp only [c]; omega) ?_
        simp only [propSize_atom, max_self, one_mul, List.length_nil, zero_add, mul_one]
        dsimp only [B]; omega
      · have h := hBP Γ (.atom v) (.atom x)
        change FregeBounded Γ
          (.imp (.imp Proposition.verum (propIff (.atom v) (.and (.atom x) Proposition.verum)))
            (.or (.atom v) (.or (Proposition.neg (.atom x)) .falsum))) _ _ at h
        have hEq1 : indExtAndFormula [] v [(x, true)] =
            .imp Proposition.verum (propIff (.atom v) (.and (.atom x) Proposition.verum)) := by
          simp [indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_true]
        have hEq2 : clauseToProp (annDefClause [] v x true) =
            .or (.atom v) (.or (Proposition.neg (.atom x)) .falsum) := by
          simp [annDefClause, clauseToProp_cons, clauseToProp_nil, litToProp_true, litToProp_false]
        rw [hEq1, hEq2]
        refine h.mono (List.Subset.refl _)
          (by simp only [List.length_nil, zero_add, mul_one]; dsimp only [c]; omega) ?_
        simp only [propSize_atom, max_self, one_mul, List.length_nil, zero_add, mul_one]
        dsimp only [B]; omega
    | cons l rest ih =>
      set Q := propIff (.atom v) (propConj ([(x, true)].map litToProp))
      set P := propConj (rest.map litToProp)
      set D := clauseToProp (annDefClause rest v x b)
      have hQsz : propSize Q ≤ 20 := by
        simp [Q, propIff_eq_and_imp, propConj_cons, propConj_nil, litToProp_true, propSize_and,
          propSize_imp,
          propSize_atom]
      have hPsz : propSize P ≤ 4 * rest.length + 3 := propSize_propConj_litToProp_le rest
      have hDsz : propSize D ≤ 4 * rest.length + 9 := by
        have h := propSize_clauseToProp_le (annDefClause rest v x b)
        simp only [annDefClause, List.length_append, List.length_map, List.length_cons,
          List.length_nil] at h
        exact h.trans (by omega)
      have hLHS : indExtAndFormula (l :: rest) v [(x, true)] =
          .imp (.and (litToProp l) P) Q := by
        simp [indExtAndFormula_eq_imp, P, Q, propConj_cons]
      have hRHS : clauseToProp (annDefClause (l :: rest) v x b) =
          .or (litToProp l.negate) D := by
        simp [annDefClause, D, clauseToProp_cons]
      rw [hLHS, hRHS]
      obtain ⟨u, bl⟩ := l
      cases bl
      · have hstep := (hN Γ (.atom u) P Q D).mp ih
        change FregeBounded Γ (.imp (.imp (.and (Proposition.neg (.atom u)) P) Q)
          (.or (.atom u) D)) _ _ at hstep
        simp only [litToProp_false, Std.Sat.Literal.negate, Bool.not_false, litToProp_true]
        refine hstep.mono (List.Subset.refl _)
          (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; dsimp only [c]; omega) ?_
        simp only [propSize_atom, List.length_cons]
        have hm4 : max (max 1 (propSize P)) (max (propSize Q) (propSize D)) ≤
            20 * (rest.length + 1) := by
          refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> omega
        have hBN_le : max (max 1 (propSize P)) (max (propSize Q) (propSize D)) * BN ≤
            B * (rest.length + 1 + 1) := by
          calc _ ≤ (20 * (rest.length + 1)) * BN := Nat.mul_le_mul_right BN hm4
            _ = (20 * BN) * (rest.length + 1) := by rw [Nat.mul_right_comm]
            _ ≤ B * (rest.length + 1 + 1) := Nat.mul_le_mul (by dsimp only [B]; omega) (by omega)
        have hB_mon : B * (rest.length + 1) ≤ B * (rest.length + 1 + 1) :=
          Nat.mul_le_mul_left B (by omega)
        have hsz_goal : propSize (.imp (.imp (.and (Proposition.neg (.atom u)) P) Q)
            (.or (.atom u) D)) ≤ B * (rest.length + 1 + 1) := by
          have h1 : propSize (.imp (.imp (.and (Proposition.neg (.atom u)) P) Q)
              (.or (.atom u) D)) ≤ 32 * (rest.length + 1 + 1) := by
            simp only [Proposition.neg, propSize_imp, propSize_and, propSize_or, propSize_atom,
              propSize_bot]
            omega
          exact h1.trans (Nat.mul_le_mul_right _ (by dsimp only [B]; omega))
        exact max_le (max_le hBN_le hB_mon) hsz_goal
      · have hstep := (hP Γ (.atom u) P Q D).mp ih
        change FregeBounded Γ (.imp (.imp (.and (.atom u) P) Q)
          (.or (Proposition.neg (.atom u)) D)) _ _ at hstep
        simp only [litToProp_true, Std.Sat.Literal.negate, Bool.not_true, litToProp_false]
        refine hstep.mono (List.Subset.refl _)
          (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; dsimp only [c]; omega) ?_
        simp only [propSize_atom, List.length_cons]
        have hm4 : max (max 1 (propSize P)) (max (propSize Q) (propSize D)) ≤
            20 * (rest.length + 1) := by
          refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> omega
        have hBP_le : max (max 1 (propSize P)) (max (propSize Q) (propSize D)) * BP ≤
            B * (rest.length + 1 + 1) := by
          calc _ ≤ (20 * (rest.length + 1)) * BP := Nat.mul_le_mul_right BP hm4
            _ = (20 * BP) * (rest.length + 1) := by rw [Nat.mul_right_comm]
            _ ≤ B * (rest.length + 1 + 1) := Nat.mul_le_mul (by dsimp only [B]; omega) (by omega)
        have hB_mon : B * (rest.length + 1) ≤ B * (rest.length + 1 + 1) :=
          Nat.mul_le_mul_left B (by omega)
        have hsz_goal : propSize (.imp (.imp (.and (.atom u) P) Q)
            (.or (Proposition.neg (.atom u)) D)) ≤ B * (rest.length + 1 + 1) := by
          have h1 : propSize (.imp (.imp (.and (.atom u) P) Q)
              (.or (Proposition.neg (.atom u)) D)) ≤ 32 * (rest.length + 1 + 1) := by
            simp only [Proposition.neg, propSize_imp, propSize_and, propSize_or, propSize_atom,
              propSize_bot]
            omega
          exact h1.trans (Nat.mul_le_mul_right _ (by dsimp only [B]; omega))
        exact max_le (max_le hBP_le hB_mon) hsz_goal
  refine ⟨c + 2, B + 20, fun Γ α v x hmem => ?_⟩
  have hszF : propSize (indExtAndFormula α v [(x, true)]) ≤ 10 * (α.length + 3) := by
    simpa using propSize_indExtAndFormula_le α v [(x, true)]
  have h1 := (hbuild true Γ α v x).mp (FregeBounded.hyp hmem)
  have h2 := (hbuild false Γ α v x).mp (FregeBounded.hyp hmem)
  have hszD1 : propSize (clauseToProp (annDefClause α v x true)) ≤ 4 * α.length + 9 := by
    have h := propSize_clauseToProp_le (annDefClause α v x true)
    simp only [annDefClause, List.length_append, List.length_map, List.length_cons,
      List.length_nil] at h
    exact h.trans (by omega)
  have hszD2 : propSize (clauseToProp (annDefClause α v x false)) ≤ 4 * α.length + 9 := by
    have h := propSize_clauseToProp_le (annDefClause α v x false)
    simp only [annDefClause, List.length_append, List.length_map, List.length_cons,
      List.length_nil] at h
    exact h.trans (by omega)
  have hstep_le : c * (α.length + 1) + 1 + 1 ≤ (c + 2) * (α.length + 1) := by
    rw [Nat.add_mul c 2]; omega
  have hB_le : B * (α.length + 1) ≤ (B + 20) * (α.length + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h30_le : 10 * (α.length + 3) ≤ (B + 20) * (α.length + 1) := by
    have h30 : 10 * (α.length + 3) ≤ 30 * (α.length + 1) := by omega
    exact h30.trans (Nat.mul_le_mul_right _ (by dsimp only [B]; omega))
  exact ⟨h1.mono (List.Subset.refl _) hstep_le
      (max_le (max_le hB_le (hszF.trans h30_le))
        (hszD1.trans ((by omega : 4 * α.length + 9 ≤ 10 * (α.length + 3)).trans h30_le))),
    h2.mono (List.Subset.refl _) hstep_le
      (max_le (max_le hB_le (hszF.trans h30_le))
        (hszD2.trans ((by omega : 4 * α.length + 9 ≤ 10 * (α.length + 3)).trans h30_le)))⟩

/-- Disjunction elimination summing per-element line bounds. -/
theorem frege_clause_elim_sum :
    ∃ c B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (D : Clause W)
      (C : Proposition W) (f : Literal W → ℕ) (m : ℕ),
      (∀ l ∈ D, FregeBounded Γ (.imp (litToProp l) C) (f l) m) →
      FregeBounded Γ (.imp (clauseToProp D) C)
        ((D.map (fun l => c + f l)).sum + c)
        (max m (B * (propSize (clauseToProp D) + propSize C))) := by
  obtain ⟨n0, B0, h0⟩ := frege_taut1 _ sch_falsum_imp_ir
  obtain ⟨nS, BS, hS⟩ := frege_taut3 _ sch_or_elim_ir
  let c := max n0 (nS + 2)
  let B := max (max B0 BS) 4
  have hc0 : n0 ≤ c := by omega
  have hcS : nS + 2 ≤ c := by omega
  have hB0 : B0 ≤ B := by omega
  have hBS : BS ≤ B := by omega
  have hB4 : 4 ≤ B := by omega
  refine ⟨c, B, fun Γ D C f m hD => ?_⟩
  induction D with
  | nil =>
    have h := h0 Γ C
    change FregeBounded Γ (.imp .falsum C) _ _ at h
    simp only [clauseToProp_nil, List.map_nil, List.sum_nil, zero_add]
    refine h.mono (List.Subset.refl _) (by omega) ?_
    refine le_trans ?_ (le_max_right _ _)
    calc propSize C * B0 ≤ propSize C * B := Nat.mul_le_mul_left _ hB0
      _ = B * propSize C := Nat.mul_comm _ _
      _ ≤ B * (propSize (.falsum : Proposition _) + propSize C) := Nat.mul_le_mul_left _ (by omega)
  | cons l rest ih =>
    have hl := hD l List.mem_cons_self
    have hih := ih fun x hx => hD x (List.mem_cons_of_mem _ hx)
    have hS' := hS Γ (litToProp l) (clauseToProp rest) C
    change FregeBounded Γ
      (.imp (.imp (litToProp l) C) (.imp (.imp (clauseToProp rest) C)
        (.imp (.or (litToProp l) (clauseToProp rest)) C))) _ _ at hS'
    have hstep := (hS'.mp hl).mp hih
    simp only [clauseToProp_cons, List.map_cons, List.sum_cons]
    refine hstep.mono (List.Subset.refl _) (by omega) ?_
    simp only [propSize_imp, propSize_or]
    refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      have hm : max (propSize (litToProp l)) (max (propSize (clauseToProp rest)) (propSize C)) ≤
          propSize (litToProp l) + propSize (clauseToProp rest) + 1 + propSize C := by omega
      calc _ ≤ _ * B := Nat.mul_le_mul hm hBS
        _ = B * _ := Nat.mul_comm _ _
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith [one_le_propSize (litToProp l), one_le_propSize (clauseToProp rest),
        one_le_propSize C]
    · exact max_le (le_max_left _ _)
        ((Nat.mul_le_mul_left B (by omega)).trans (le_max_right _ _))
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith [one_le_propSize (litToProp l), one_le_propSize (clauseToProp rest),
        one_le_propSize C]

/-- From a clause `D ∈ Γ` whose literals apart from `l.negate` all lie in `T`, derive
`litToProp l → clauseToProp T` in `O((|D| + 1) * (|T| + 1))` lines. -/
theorem frege_lit_imp_of_clause :
    ∃ c B : ℕ, ∀ (Γ : List (Proposition V)) (D T : Clause V) (l : Literal V),
      clauseToProp D ∈ Γ → (∀ m ∈ D, m = l.negate ∨ m ∈ T) →
      FregeBounded Γ (.imp (litToProp l) (clauseToProp T))
        (c * (D.length + 1) * (T.length + 1)) (B * (D.length + T.length + 1)) := by
  obtain ⟨cW, BW, hW⟩ := frege_clause_weaken
  obtain ⟨nP, BP, hP⟩ := frege_taut2 _ sch_neg_lit_imp_pos
  obtain ⟨nN, BN, hN⟩ := frege_taut2 _ sch_neg_lit_imp_neg
  let c := 2 * cW + max nP nN + 4
  let B := 16 * (BW + BP + BN + 4)
  refine ⟨c, B, fun Γ D T l hD hsub => ?_⟩
  have hw := (hW Γ D (l.negate :: T) fun m hm => by
    rcases hsub m hm with rfl | hT
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hT).mp (FregeBounded.hyp hD)
  have hszD := propSize_clauseToProp_le D
  have hszT := propSize_clauseToProp_le T
  obtain ⟨v, b⟩ := l
  cases b
  · have hN' := hN Γ (.atom v) (clauseToProp T)
    change FregeBounded Γ
      (.imp (.or (.atom v) (clauseToProp T)) (.imp (Proposition.neg (.atom v)) (clauseToProp T)))
      _ _ at hN'
    have hEq : clauseToProp (Std.Sat.Literal.negate (v, false) :: T) =
        .or (.atom v) (clauseToProp T) := by
      simp [Std.Sat.Literal.negate, clauseToProp_cons, litToProp_true]
    rw [hEq] at hw
    have hstep := hN'.mp hw
    simp only [litToProp_false]
    refine hstep.mono (List.Subset.refl _) ?_ ?_
    · simp only [List.length_cons]
      have h1 : cW * (D.length + 1) * (T.length + 1 + 1) ≤
          2 * cW * (D.length + 1) * (T.length + 1) := by
        have hT2 : T.length + 1 + 1 ≤ 2 * (T.length + 1) := by omega
        calc _ ≤ cW * (D.length + 1) * (2 * (T.length + 1)) := Nat.mul_le_mul_left _ hT2
          _ = 2 * cW * (D.length + 1) * (T.length + 1) := by ring
      have h2 : nN + 4 ≤ (max nP nN + 4) * (D.length + 1) * (T.length + 1) := by
        have hp : 1 ≤ (D.length + 1) * (T.length + 1) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        calc nN + 4 ≤ max nP nN + 4 := by omega
          _ ≤ (max nP nN + 4) * ((D.length + 1) * (T.length + 1)) := Nat.le_mul_of_pos_right _ hp
          _ = _ := by rw [Nat.mul_assoc]
      dsimp only [c]; simp only [Nat.add_mul] at *; omega
    · simp only [propSize_imp, propSize_or, propSize_atom, propSize_bot, List.length_cons]
      dsimp only [B]
      have hm : max 1 (propSize (clauseToProp T)) ≤ 4 * T.length + 1 := by omega
      refine max_le (max_le ?_ (max_le (max_le ?_ ?_) ?_)) ?_ <;> nlinarith
  · have hP' := hP Γ (.atom v) (clauseToProp T)
    change FregeBounded Γ
      (.imp (.or (Proposition.neg (.atom v)) (clauseToProp T)) (.imp (.atom v) (clauseToProp T)))
      _ _ at hP'
    have hEq : clauseToProp (Std.Sat.Literal.negate (v, true) :: T) =
        .or (Proposition.neg (.atom v)) (clauseToProp T) := by
      simp [Std.Sat.Literal.negate, clauseToProp_cons, litToProp_false]
    rw [hEq] at hw
    have hstep := hP'.mp hw
    simp only [litToProp_true]
    refine hstep.mono (List.Subset.refl _) ?_ ?_
    · simp only [List.length_cons]
      have h1 : cW * (D.length + 1) * (T.length + 1 + 1) ≤
          2 * cW * (D.length + 1) * (T.length + 1) := by
        have hT2 : T.length + 1 + 1 ≤ 2 * (T.length + 1) := by omega
        calc _ ≤ cW * (D.length + 1) * (2 * (T.length + 1)) := Nat.mul_le_mul_left _ hT2
          _ = 2 * cW * (D.length + 1) * (T.length + 1) := by ring
      have h2 : nP + 4 ≤ (max nP nN + 4) * (D.length + 1) * (T.length + 1) := by
        have hp : 1 ≤ (D.length + 1) * (T.length + 1) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        calc nP + 4 ≤ max nP nN + 4 := by omega
          _ ≤ (max nP nN + 4) * ((D.length + 1) * (T.length + 1)) := Nat.le_mul_of_pos_right _ hp
          _ = _ := by rw [Nat.mul_assoc]
      dsimp only [c]; simp only [Nat.add_mul] at *; omega
    · simp only [propSize_imp, propSize_or, propSize_atom, propSize_bot, List.length_cons]
      dsimp only [B]
      have hm : max 1 (propSize (clauseToProp T)) ≤ 4 * T.length + 1 := by omega
      refine max_le (max_le ?_ (max_le (max_le ?_ ?_) ?_)) ?_ <;> nlinarith

end Papers.arxiv_2505_20069
