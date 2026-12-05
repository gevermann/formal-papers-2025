module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.TransE
public import Papers.arxiv_2504_01733.ModelCheckingUEG
public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic

/-!
# PSPACE Completeness of Quantified Model Checking (Section 3.2)

This module completes Section 3.2 of Liang and Wáng (`arXiv:2504.01733`):
* Unconditional `PSPACEHard encMCInstance (ModelChecking m)` for every logic `m` with at least
  one quantifier (`⊞`, `⊟`, or `□`), via a direct 1-world reduction from `TQBFCNF`,
* Exact finite-skill-universe semantics (`FinSkillModels`) and collapse bisimulation for all
  `F`-free logics (`m.hasF = false`, 1 fresh skill) and for all `F`+`⊟` logics without `⊞`/`□`
  (`m.hasBoxPlus = false ∧ m.hasBoxReskill = false`, 0 fresh skills),
* Polynomial-time alternating game verifier (`IsGameVerifier`) giving `ModelChecking m ∈ PSPACE`
  and `PSPACEComplete encMCInstance (ModelChecking m)` (Lemma `thm:complexity-cua` and Theorem
  `lem:mc-lcua`),
* Exact compiling witnesses documenting why Algorithm 3's 1-fresh-skill bound fails when field
  knowledge `F_G` is combined with `⊞` or `□`, together with a linear-size faithful interpretation
  of the first-order theory of `(\wp(ℕ), ⊆)` into `ModelChecking` for both `L_{F\Box}` and
  `L_{F\boxplus}` on the fixed 1-world empty model `M₀`.
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Part 1: Unconditional `PSPACEHard` via 1-world `TQBFCNF` reduction -/

section TQBFCNFHardness

/-- List of bound variables in `x.rounds` in binder order `[x₁, y₁, x₂, y₂, ...]`. -/
@[expose] def prenexBinders (x : PrenexCNF) : List ℕ :=
  x.rounds.flatMap fun p => [p.1, p.2]

/-- Last binder index (0-based) of variable `v` in `binders`, eliminating shadowing. -/
@[expose] def lastBinderIdx (binders : List ℕ) (v : ℕ) : ℕ :=
  binders.length - 1 - binders.reverse.idxOf v

/-- Check whether every variable in `x.matrix` appears in `prenexBinders x`. -/
@[expose] def prenexIsClosed (x : PrenexCNF) : Bool :=
  let bs := prenexBinders x
  x.matrix.all fun c => c.all fun l => bs.elem l.1

/-- 1-world model for `TQBFCNF → ModelChecking`: `W = {0}`, `E = ∅`, `β = ∅`; for `boxMinus`,
each binder index `i < 2 * x.rounds.length` initially holds `{1}`, otherwise `C = ∅`. -/
@[expose] def qbfModel (mode : UEGQuantMode) (x : PrenexCNF) : FinModel where
  numWorlds := 0
  edges := []
  caps :=
    match mode with
    | .boxMinus => (List.range (2 * x.rounds.length)).map fun i => (i, [1])
    | _ => []
  vals := []

/-- Translate a CNF literal `(v, pos)` under renamed binder indices. -/
@[expose] def qbfLitIdx (binders : List ℕ) (l : ℕ × Bool) : Formula :=
  let idx := lastBinderIdx binders l.1
  if l.2 then .know idx .bot else .neg (.know idx .bot)

/-- Translate a CNF matrix under renamed binder indices. -/
@[expose] def qbfMatrixIdx (binders : List ℕ) (cnf : CNF ℕ) : Formula :=
  Formula.bigAnd (cnf.map fun c => Formula.bigOr (c.map (qbfLitIdx binders)))

/-- Wrap `body` with `n` alternating quantifier rounds on distinct agents `2*t, 2*t+1, ...`. -/
@[expose] def qbfWrapIdx (mode : UEGQuantMode) : ℕ → ℕ → Formula → Formula
  | _, 0, body => body
  | t, n + 1, body =>
    quantDia mode (2 * t) (quantBox mode (2 * t + 1) (qbfWrapIdx mode (t + 1) n body))

/-- Polynomial-time reduction from `TQBFCNF` to `ModelChecking`. -/
@[expose] def qbfToMC (mode : UEGQuantMode) (x : PrenexCNF) : MCInstance :=
  if prenexIsClosed x then
    (qbfModel mode x, 0,
      qbfWrapIdx mode 0 x.rounds.length (qbfMatrixIdx (prenexBinders x) x.matrix))
  else
    (qbfModel mode x, 0, .bot)

private theorem prenexBinders_length (x : PrenexCNF) :
    (prenexBinders x).length = 2 * x.rounds.length := by
  unfold prenexBinders
  induction x.rounds with
  | nil => simp
  | cons p ps ih => simp [ih]; omega

private theorem prenexIsClosed_iff (x : PrenexCNF) :
    prenexIsClosed x = true ↔ (QBF.rounds x.rounds (QBF.ofCNF x.matrix)).Closed := by
  unfold prenexIsClosed prenexBinders QBF.Closed
  simp only [List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  rw [Finset.eq_empty_iff_forall_notMem]
  have hfv : ∀ v, v ∈ (QBF.rounds x.rounds (QBF.ofCNF x.matrix)).freeVars ↔
      (∃ c ∈ x.matrix, ∃ l ∈ c, l.1 = v) ∧ ∀ p ∈ x.rounds, v ≠ p.1 ∧ v ≠ p.2 := by
    intro v
    induction x.rounds with
    | nil =>
      simp only [QBF.rounds, List.foldr_nil, QBF.mem_freeVars_ofCNF, CNF.vars, List.mem_map,
        List.mem_flatten, List.not_mem_nil, false_implies, forall_const, and_true]
      constructor
      · rintro ⟨l, ⟨c, hc, hl⟩, rfl⟩; exact ⟨c, hc, l, hl, rfl⟩
      · rintro ⟨c, hc, l, hl, rfl⟩; exact ⟨l, ⟨c, hc, hl⟩, rfl⟩
    | cons p ps ih =>
      simp only [QBF.rounds, List.foldr_cons, QBF.freeVars, Finset.mem_erase, List.mem_cons,
        forall_eq_or_imp] at ih ⊢
      rw [ih]; tauto
  simp_rw [hfv]
  constructor
  · intro h v ⟨⟨c, hc, l, hl, hv⟩, hnot⟩
    subst hv
    rcases h c hc l hl with ⟨p, hp, hpeq | hpeq⟩
    · exact (hnot p hp).1 hpeq
    · exact (hnot p hp).2 hpeq
  · intro h c hc l hl
    by_contra hno
    push Not at hno
    exact h l.1 ⟨⟨c, hc, l, hl, rfl⟩, hno⟩

private theorem idxOf_getElem_le_self {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), l.idxOf l[i] ≤ i := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ, List.idxOf_cons]
      split_ifs
      · omega
      · exact Nat.succ_le_succ (ih i (Nat.lt_of_succ_lt_succ hi))

private theorem lastBinderIdx_spec {bs : List ℕ} {v : ℕ} (hv : v ∈ bs) :
    lastBinderIdx bs v < bs.length ∧
    bs[lastBinderIdx bs v]'(by
      unfold lastBinderIdx
      have hpos : 0 < bs.length := List.length_pos_of_mem hv
      omega) = v ∧
    ∀ k (hk : k < bs.length), lastBinderIdx bs v < k → bs[k] ≠ v := by
  have hv_rev : v ∈ bs.reverse := List.mem_reverse.mpr hv
  have hidx : bs.reverse.idxOf v < bs.reverse.length := List.idxOf_lt_length_of_mem hv_rev
  have hrev_len : bs.reverse.length = bs.length := List.length_reverse
  have hlt : lastBinderIdx bs v < bs.length := by unfold lastBinderIdx; omega
  refine ⟨hlt, ?_, ?_⟩
  · have hget := List.getElem_idxOf hidx
    rw [List.getElem_reverse] at hget
    convert hget using 2
    unfold lastBinderIdx; omega
  · intro k hk hgt hEq
    have hrev_idx : bs.reverse[bs.length - 1 - k]'(by rw [hrev_len]; omega) = v := by
      rw [List.getElem_reverse]
      convert hEq using 2
      omega
    have hle : bs.reverse.idxOf v ≤ bs.length - 1 - k := by
      rw [← hrev_idx]
      exact idxOf_getElem_le_self bs.reverse _ _
    unfold lastBinderIdx at hgt
    omega

private theorem prenexBinders_getElem_even (rs : List (ℕ × ℕ)) (i : ℕ) (hi : i < rs.length) :
    (rs.flatMap fun p => [p.1, p.2])[2 * i]'(by
      have hlen : (rs.flatMap fun p => [p.1, p.2]).length = 2 * rs.length := by
        induction rs with | nil => simp | cons p ps _ih => simp; omega
      omega) = rs[i].1 := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hmul : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, hmul,
        List.getElem_cons_succ]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

private theorem prenexBinders_getElem_odd (rs : List (ℕ × ℕ)) (i : ℕ) (hi : i < rs.length) :
    (rs.flatMap fun p => [p.1, p.2])[2 * i + 1]'(by
      have hlen : (rs.flatMap fun p => [p.1, p.2]).length = 2 * rs.length := by
        induction rs with | nil => simp | cons p ps _ih => simp; omega
      omega) = rs[i].2 := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hmul : 2 * (i + 1) + 1 = (2 * i + 2) + 1 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, hmul,
        List.getElem_cons_succ]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

private theorem qbfWrapIdx_inLang (mode : UEGQuantMode) {m : LangMask} (hm : mode.mask.subset m)
    (t n : ℕ) {body : Formula} (hb : body.inLang m = true) :
    (qbfWrapIdx mode t n body).inLang m = true := by
  induction n generalizing t with
  | zero => exact hb
  | succ n ih => exact quantDia_inLang mode hm _ (quantBox_inLang mode hm _ (ih (t + 1)))

private theorem qbfMatrixIdx_inLang (m : LangMask) (bs : List ℕ) (cnf : CNF ℕ) :
    (qbfMatrixIdx bs cnf).inLang m = true := by
  refine Formula.inLang_bigAnd ?_
  intro φ hφ
  simp only [List.mem_map] at hφ
  rcases hφ with ⟨c, _, rfl⟩
  refine Formula.inLang_bigOr ?_
  intro ψ hψ
  simp only [List.mem_map] at hψ
  rcases hψ with ⟨⟨v, b⟩, _, rfl⟩
  cases b <;> rfl

private theorem models_qbfMatrixIdx_iff (mode : UEGQuantMode) (x : PrenexCNF) (C : ℕ → Set ℕ) :
    Models ((qbfModel mode x).toWeightedModel.withCap C) ⟨0, Nat.zero_lt_succ _⟩
        (qbfMatrixIdx (prenexBinders x) x.matrix) ↔
      CNF.eval (fun v => decide (C (lastBinderIdx (prenexBinders x) v) ≠ ∅)) x.matrix = true := by
  have hE0 : (qbfModel mode x).toWeightedModel.E ⟨0, Nat.zero_lt_succ _⟩
      ⟨0, Nat.zero_lt_succ _⟩ = ∅ := by
    ext s; simp [qbfModel, FinModel.edgeSkills_def]
  have hK : ∀ i, Models ((qbfModel mode x).toWeightedModel.withCap C) ⟨0, Nat.zero_lt_succ _⟩
      (.know i .bot) ↔ C i ≠ ∅ := by
    intro i
    simp only [Models_know, WeightedModel.withCap_E, WeightedModel.withCap_C, models_bot, imp_false]
    constructor
    · intro h h0; exact h ⟨0, Nat.zero_lt_succ _⟩ (by simp [h0])
    · intro hne u hu
      have hu0 : u = ⟨0, Nat.zero_lt_succ _⟩ :=
        Fin.ext (by
          have h0 : (qbfModel mode x).numWorlds = 0 := by cases mode <;> rfl
          have h : u.1 < 0 + 1 := h0 ▸ u.2
          omega)
      subst hu0; rw [hE0] at hu
      exact hne (Set.subset_empty_iff.mp hu)
  have hK0 : ∀ i, Models ((qbfModel mode x).toWeightedModel.withCap C) 0 (.know i .bot) ↔ C i ≠ ∅ :=
    fun i => hK i
  simp only [qbfMatrixIdx, models_bigAnd, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, CNF.eval, List.all_eq_true]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  simp only [models_bigOr, List.mem_map, exists_exists_and_eq_and, Clause.eval, List.any_eq_true]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  rcases l with ⟨v, b⟩
  cases b with
  | false =>
    change Models ((qbfModel mode x).toWeightedModel.withCap C) 0
      (.neg (.know (lastBinderIdx (prenexBinders x) v) .bot)) ↔ _
    rw [Models_neg, hK0]
    simp [Literal.eval]
  | true =>
    change Models ((qbfModel mode x).toWeightedModel.withCap C) 0
      (.know (lastBinderIdx (prenexBinders x) v) .bot) ↔ _
    rw [hK0]
    simp [Literal.eval]

/-- Initial skill set assigned to every quantifier agent `i` in `qbfModel mode x`. -/
private def initSkillSet (mode : UEGQuantMode) : Set ℕ :=
  match mode with
  | .boxMinus => {1}
  | _ => ∅

private theorem models_qbfWrapIdx_iff (mode : UEGQuantMode) (x : PrenexCNF)
    (hclosed : prenexIsClosed x = true) :
    ∀ (pre suf : List (ℕ × ℕ)) (_hsplit : pre ++ suf = x.rounds)
      (C : ℕ → Set ℕ) (σ : ℕ → Bool),
      (∀ v, v ∈ prenexBinders x → lastBinderIdx (prenexBinders x) v < 2 * pre.length →
        σ v = decide (C (lastBinderIdx (prenexBinders x) v) ≠ ∅)) →
      (∀ i, 2 * pre.length ≤ i → i < 2 * x.rounds.length → C i = initSkillSet mode) →
      (Models ((qbfModel mode x).toWeightedModel.withCap C) ⟨0, Nat.zero_lt_succ _⟩
          (qbfWrapIdx mode pre.length suf.length (qbfMatrixIdx (prenexBinders x) x.matrix)) ↔
        (QBF.rounds suf (QBF.ofCNF x.matrix)).eval σ = true) := by
  intro pre suf
  induction suf generalizing pre with
  | nil =>
    intro hsplit C σ hagree _
    have hpre_eq : pre = x.rounds := by simpa using hsplit
    simp only [qbfWrapIdx, List.length_nil, QBF.rounds, List.foldr_nil, QBF.eval_ofCNF]
    rw [models_qbfMatrixIdx_iff]
    simp only [CNF.eval, List.all_eq_true]
    refine forall_congr' fun c => imp_congr_right fun hc => ?_
    simp only [Clause.eval, List.any_eq_true]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    have hv : l.1 ∈ prenexBinders x := by
      unfold prenexIsClosed at hclosed
      simp only [List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hclosed
      exact hclosed c hc l hl
    have hlt : lastBinderIdx (prenexBinders x) l.1 < 2 * pre.length := by
      rw [hpre_eq, ← prenexBinders_length]
      exact (lastBinderIdx_spec hv).1
    simp only [Literal.eval]
    rw [← hagree l.1 hv hlt]
  | cons p rest ih =>
    rcases p with ⟨exV, allV⟩
    intro hsplit C σ hagree hinit
    let t := pre.length
    have hlen_lt : t < x.rounds.length := by
      have := congrArg List.length hsplit
      simp only [List.length_append, List.length_cons] at this
      omega
    have hsplit' : (pre ++ [(exV, allV)]) ++ rest = x.rounds := by
      simpa [List.append_assoc] using hsplit
    have hlen' : (pre ++ [(exV, allV)]).length = t + 1 := by simp [t]
    have hCex : C (2 * t) = initSkillSet mode := hinit (2 * t) le_rfl (by omega)
    have hCall : C (2 * t + 1) = initSkillSet mode := hinit (2 * t + 1) (by omega) (by omega)
    have hget_ex : (prenexBinders x)[2 * t]'(by rw [prenexBinders_length]; omega) = exV := by
      have h1 := prenexBinders_getElem_even x.rounds t hlen_lt
      have h2 : x.rounds[t] = (exV, allV) := by
        simp [← hsplit, t]
      simpa [prenexBinders, h2] using h1
    have hget_all : (prenexBinders x)[2 * t + 1]'(by rw [prenexBinders_length]; omega) = allV := by
      have h1 := prenexBinders_getElem_odd x.rounds t hlen_lt
      have h2 : x.rounds[t] = (exV, allV) := by
        simp [← hsplit, t]
      simpa [prenexBinders, h2] using h1
    have hstep_agree : ∀ (S₁ S₂ : Set ℕ),
        let C₂ := updAssign (updAssign C (2 * t) S₁) (2 * t + 1) S₂
        let σ₂ := Function.update (Function.update σ exV (decide (S₁ ≠ ∅))) allV (decide (S₂ ≠ ∅))
        ∀ v (hv : v ∈ prenexBinders x), lastBinderIdx (prenexBinders x) v < 2 * (t + 1) →
          σ₂ v = decide (C₂ (lastBinderIdx (prenexBinders x) v) ≠ ∅) := by
      intro S₁ S₂ C₂ σ₂ v hv hlt
      have hspec := lastBinderIdx_spec hv
      by_cases hall : lastBinderIdx (prenexBinders x) v = 2 * t + 1
      · have hveq : v = allV := by
          rw [← hspec.2.1]
          convert hget_all using 2
        subst hveq
        simp [σ₂, C₂, hall, updAssign_def]
      · have hv_ne_all : v ≠ allV := by
          intro hEq
          subst hEq
          exact hspec.2.2 (2 * t + 1) (by rw [prenexBinders_length]; omega) (by omega) hget_all
        by_cases hex : lastBinderIdx (prenexBinders x) v = 2 * t
        · have hveq : v = exV := by
            rw [← hspec.2.1]
            convert hget_ex using 2
          subst hveq
          simp [σ₂, C₂, hex, hv_ne_all, updAssign_def]
        · have hv_ne_ex : v ≠ exV := by
            intro hEq
            subst hEq
            exact hspec.2.2 (2 * t) (by rw [prenexBinders_length]; omega) (by omega) hget_ex
          have hlt0 : lastBinderIdx (prenexBinders x) v < 2 * t := by omega
          simp only [σ₂, C₂, Function.update_of_ne hv_ne_all, Function.update_of_ne hv_ne_ex,
            updAssign_def, hall, hex, ↓reduceIte]
          exact hagree v hv hlt0
    have hstep_init : ∀ (S₁ S₂ : Set ℕ) (i : ℕ),
        2 * (pre ++ [(exV, allV)]).length ≤ i → i < 2 * x.rounds.length →
        updAssign (updAssign C (2 * t) S₁) (2 * t + 1) S₂ i = initSkillSet mode := by
      intro S₁ S₂ i hi hlt
      rw [hlen'] at hi
      have hne1 : i ≠ 2 * t + 1 := by omega
      have hne0 : i ≠ 2 * t := by omega
      simpa [updAssign_def, hne1, hne0] using hinit i (by omega) hlt
    have hquant_ex : ∀ (j : ℕ) (C0 : ℕ → Set ℕ) (hC0 : C0 j = initSkillSet mode) (φ : Formula),
        Models ((qbfModel mode x).toWeightedModel.withCap C0) ⟨0, Nat.zero_lt_succ _⟩
          (quantDia mode j φ) ↔
        ∃ S : Set ℕ, (mode = .boxMinus → S ⊆ {1}) ∧
          Models ((qbfModel mode x).toWeightedModel.withCap (updAssign C0 j S))
            ⟨0, Nat.zero_lt_succ _⟩ φ := by
      intro j C0 hC0 φ
      have hdia : quantDia mode j φ = .neg (quantBox mode j (.neg φ)) := by cases mode <;> rfl
      rw [hdia, Models_neg]
      cases mode with
      | boxPlus =>
        simp only [initSkillSet] at hC0
        simp only [quantBox_boxPlus, Models_boxPlus, Models_neg, WeightedModel.withUpdUnion_def,
          WeightedModel.withCap_withCap, WeightedModel.withCap_C, not_forall, not_not,
          reduceCtorEq, false_implies, true_and]
        refine exists_congr fun S => ?_
        have heq : updUnion C0 j S = updAssign C0 j S := funext fun a => by
          simp only [updUnion_def, updAssign_def]; split_ifs with ha
          · subst ha; rw [hC0, Set.empty_union]
          · rfl
        rw [heq]
      | boxReskill =>
        simp [quantBox_boxReskill, Models_boxReskill, Models_neg, WeightedModel.withUpdAssign_def]
      | boxMinus =>
        simp only [initSkillSet] at hC0
        simp only [quantBox_boxMinus, Models_boxMinus, Models_neg, WeightedModel.withUpdDiff_def,
          WeightedModel.withCap_withCap, WeightedModel.withCap_C, not_forall, not_not, forall_const]
        constructor
        · rintro ⟨S, hS⟩
          refine ⟨C0 j \ S, by rw [hC0]; exact Set.sdiff_subset, ?_⟩
          have heq : updAssign C0 j (C0 j \ S) = updDiff C0 j S :=
            funext fun a => by simp only [updAssign_def, updDiff_def]
          rwa [heq]
        · rintro ⟨S, hS, hmod⟩
          refine ⟨{1} \ S, ?_⟩
          have heq : updDiff C0 j ({1} \ S) = updAssign C0 j S := funext fun a => by
            simp only [updDiff_def, updAssign_def]; split_ifs with ha
            · subst ha; rw [hC0]; ext s; simp only [Set.mem_sdiff, not_and, not_not]
              exact ⟨fun ⟨h1, h2⟩ => h2 h1, fun hs => ⟨hS hs, fun _ => hs⟩⟩
            · rfl
          rwa [heq]
    have hquant_all : ∀ (j : ℕ) (C0 : ℕ → Set ℕ) (hC0 : C0 j = initSkillSet mode) (φ : Formula),
        Models ((qbfModel mode x).toWeightedModel.withCap C0) ⟨0, Nat.zero_lt_succ _⟩
          (quantBox mode j φ) ↔
        ∀ S : Set ℕ, (mode = .boxMinus → S ⊆ {1}) →
          Models ((qbfModel mode x).toWeightedModel.withCap (updAssign C0 j S))
            ⟨0, Nat.zero_lt_succ _⟩ φ := by
      intro j C0 hC0 φ
      cases mode with
      | boxPlus =>
        simp only [initSkillSet] at hC0
        simp only [quantBox_boxPlus, Models_boxPlus, WeightedModel.withUpdUnion_def,
          WeightedModel.withCap_withCap, WeightedModel.withCap_C, reduceCtorEq, false_implies,
          forall_const]
        refine forall_congr' fun S => ?_
        have heq : updUnion C0 j S = updAssign C0 j S := funext fun a => by
          simp only [updUnion_def, updAssign_def]; split_ifs with ha
          · subst ha; rw [hC0, Set.empty_union]
          · rfl
        rw [heq]
      | boxReskill =>
        simp [quantBox_boxReskill, Models_boxReskill, WeightedModel.withUpdAssign_def]
      | boxMinus =>
        simp only [initSkillSet] at hC0
        simp only [quantBox_boxMinus, Models_boxMinus, WeightedModel.withUpdDiff_def,
          WeightedModel.withCap_C, forall_const]
        constructor
        · intro hall S hS
          have heq : updDiff C0 j ({1} \ S) = updAssign C0 j S := by
            funext a; simp only [updDiff_def, updAssign_def]; split_ifs with ha
            · subst ha; rw [hC0]; ext s; simp only [Set.mem_sdiff, not_and, not_not]
              exact ⟨fun ⟨h1, h2⟩ => h2 h1, fun hs => ⟨hS hs, fun _ => hs⟩⟩
            · rfl
          rw [← heq]; exact hall ({1} \ S)
        · intro hall S
          have heq : updDiff C0 j S = updAssign C0 j (C0 j \ S) := by
            funext a; simp only [updDiff_def, updAssign_def]
          rw [heq]; exact hall (C0 j \ S) (by rw [hC0]; exact Set.sdiff_subset)
    simp only [List.length_cons, qbfWrapIdx, QBF.rounds, List.foldr_cons, QBF.eval_ex,
      QBF.eval_all, Bool.or_eq_true, Bool.and_eq_true]
    rw [hquant_ex (2 * t) C hCex]
    constructor
    · rintro ⟨S₁, _, hbox⟩
      have hCall' : updAssign C (2 * t) S₁ (2 * t + 1) = initSkillSet mode := by
        simpa [updAssign_def] using hCall
      rw [hquant_all (2 * t + 1) _ hCall'] at hbox
      have hboth : ∀ b₂ : Bool,
          (QBF.rounds rest (QBF.ofCNF x.matrix)).eval
            (Function.update (Function.update σ exV (decide (S₁ ≠ ∅))) allV b₂) = true := by
        intro b₂
        let S₂ : Set ℕ := if b₂ then {1} else ∅
        have hS₂_sub : mode = .boxMinus → S₂ ⊆ {1} := by
          intro _; cases b₂ <;> simp [S₂]
        have hdec : decide (S₂ ≠ ∅) = b₂ := by cases b₂ <;> simp [S₂]
        have hm := hbox S₂ hS₂_sub
        rw [← hlen'] at hm
        have hih := (ih (pre ++ [(exV, allV)]) hsplit' _
          (Function.update (Function.update σ exV (decide (S₁ ≠ ∅))) allV (decide (S₂ ≠ ∅)))
          (by simpa [hlen'] using hstep_agree S₁ S₂) (hstep_init S₁ S₂)).mp hm
        rwa [hdec] at hih
      simp only [QBF.rounds] at hboth
      cases hb₁ : decide (S₁ ≠ ∅)
      · left; exact ⟨by simpa [hb₁] using hboth false, by simpa [hb₁] using hboth true⟩
      · right; exact ⟨by simpa [hb₁] using hboth false, by simpa [hb₁] using hboth true⟩
    · intro hqbf
      obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Bool, ∀ b₂ : Bool,
          (QBF.rounds rest (QBF.ofCNF x.matrix)).eval
            (Function.update (Function.update σ exV b₁) allV b₂) = true := by
        rcases hqbf with ⟨hf, ht⟩ | ⟨hf, ht⟩
        · exact ⟨false, fun b₂ => by cases b₂ <;> assumption⟩
        · exact ⟨true, fun b₂ => by cases b₂ <;> assumption⟩
      let S₁ : Set ℕ := if b₁ then {1} else ∅
      have hdec₁ : decide (S₁ ≠ ∅) = b₁ := by cases b₁ <;> simp [S₁]
      refine ⟨S₁, fun _ => by cases b₁ <;> simp [S₁], ?_⟩
      have hCall' : updAssign C (2 * t) S₁ (2 * t + 1) = initSkillSet mode := by
        simpa [updAssign_def] using hCall
      rw [hquant_all (2 * t + 1) _ hCall']
      intro S₂ _
      rw [← hlen']
      exact (ih (pre ++ [(exV, allV)]) hsplit' _
        (Function.update (Function.update σ exV (decide (S₁ ≠ ∅))) allV (decide (S₂ ≠ ∅)))
        (by simpa [hlen'] using hstep_agree S₁ S₂) (hstep_init S₁ S₂)).mpr
        (by rw [hdec₁]; exact hb₁ (decide (S₂ ≠ ∅)))

theorem qbfToMC_mem_iff (mode : UEGQuantMode) {m : LangMask} (hm : mode.mask.subset m)
    (x : PrenexCNF) :
    x ∈ TQBFCNF ↔ qbfToMC mode x ∈ ModelChecking m := by
  rw [mem_TQBFCNF, TQBF, Set.mem_ofPred_eq, qbfToMC]
  by_cases hcl : prenexIsClosed x = true
  · simp only [hcl, ↓reduceIte, mem_ModelChecking, Nat.zero_lt_succ, exists_true_left,
      qbfWrapIdx_inLang mode hm _ _ (qbfMatrixIdx_inLang m _ _), true_and]
    have hclosed : (QBF.rounds x.rounds (QBF.ofCNF x.matrix)).Closed :=
      (prenexIsClosed_iff x).mp hcl
    simp only [hclosed, true_and]
    have hinit : ∀ i, 2 * ([] : List (ℕ × ℕ)).length ≤ i → i < 2 * x.rounds.length →
        (qbfModel mode x).toWeightedModel.C i = initSkillSet mode := by
      intro i _ hlt
      cases mode with
      | boxPlus =>
        ext s; simp [qbfModel, initSkillSet, FinModel.capSkills_def]
      | boxReskill =>
        ext s; simp [qbfModel, initSkillSet, FinModel.capSkills_def]
      | boxMinus =>
        ext s
        simp only [qbfModel, initSkillSet, FinModel.toWeightedModel_C, FinModel.capSkills_def,
          Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_flatMap, List.mem_filter,
          List.mem_map, List.mem_range, beq_iff_eq]
        constructor
        · rintro ⟨⟨a, sks⟩, ⟨⟨j, _, hEq⟩, _⟩, hs⟩
          cases hEq
          simpa using hs
        · rintro rfl
          exact ⟨(i, [1]), ⟨⟨i, hlt, rfl⟩, rfl⟩, by simp⟩
    exact (models_qbfWrapIdx_iff mode x hcl [] x.rounds rfl
      (qbfModel mode x).toWeightedModel.C (fun _ => false)
      (fun _ _ hlt => by simp at hlt) hinit).symm
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte, mem_ModelChecking, models_bot, and_false,
      exists_false, iff_false, not_and]
    intro hclosed
    exact absurd ((prenexIsClosed_iff x).mpr hclosed) hcl

/-! ### Polynomial-time computability of `qbfToMC` -/

@[fun_prop]
private theorem computableInPolyTime_prenexBinders :
    ComputableInPolyTime prenexBinders encPrenexCNF (encList encNat) := by
  unfold prenexBinders
  polytime

@[fun_prop]
private theorem computableInPolyTime_prenexIsClosed :
    ComputableInPolyTime prenexIsClosed encPrenexCNF encBool := by
  unfold prenexIsClosed
  polytime

@[fun_prop]
private theorem computableInPolyTime_qbfModel (mode : UEGQuantMode) :
    ComputableInPolyTime (qbfModel mode) encPrenexCNF encFinModel := by
  unfold qbfModel
  cases mode <;> polytime

@[fun_prop]
private theorem computableInPolyTime_lastBinderIdx :
    ComputableInPolyTime (fun p : List ℕ × ℕ => lastBinderIdx p.1 p.2)
      (encPair (encList encNat) encNat) encNat := by
  unfold lastBinderIdx
  have h1 : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.length - 1 - p.1.reverse.idxOf p.2)
      (encPair (encList encNat) encNat) encUnary := by
    polytime
  exact ComputableInPolyTime.unary_to_binary.comp h1

@[fun_prop]
private theorem computableInPolyTime_qbfMatrixIdx :
    ComputableInPolyTime (fun x : PrenexCNF => qbfMatrixIdx (prenexBinders x) x.matrix)
      encPrenexCNF encFormula := by
  unfold qbfMatrixIdx qbfLitIdx
  polytime

private def modeQuantKind : UEGQuantMode → FormulaKind
  | .boxPlus => .boxPlus
  | .boxReskill => .boxReskill
  | .boxMinus => .boxMinus

private theorem qbfWrapIdx_tokens (mode : UEGQuantMode) (t n : ℕ) (body : Formula) :
    (qbfWrapIdx mode t n body).tokens =
      ((List.range n).flatMap fun r =>
        [(.neg, 0, []), (modeQuantKind mode, 2 * (t + r), []), (.neg, 0, []),
         (modeQuantKind mode, 2 * (t + r) + 1, [])]) ++ body.tokens := by
  induction n generalizing t with
  | zero => simp [qbfWrapIdx]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    have hih := ih (t + 1)
    have hmap : (fun a : ℕ => ([(.neg, 0, []), (modeQuantKind mode, 2 * (t + a.succ), []),
        (.neg, 0, []), (modeQuantKind mode, 2 * (t + a.succ) + 1, [])] : List FormulaToken)) =
        (fun r : ℕ => ([(.neg, 0, []), (modeQuantKind mode, 2 * ((t + 1) + r), []),
        (.neg, 0, []), (modeQuantKind mode, 2 * ((t + 1) + r) + 1, [])] : List FormulaToken)) := by
      funext r
      simp only [show t + r.succ = (t + 1) + r by omega]
    rw [hmap, ← hih]
    cases mode with
    | boxPlus => simp [qbfWrapIdx, quantDia_boxPlus, quantBox_boxPlus, modeQuantKind,
        Formula.diaPlus_def]
    | boxReskill => simp [qbfWrapIdx, quantDia_boxReskill, quantBox_boxReskill, modeQuantKind,
        Formula.diaReskill_def]
    | boxMinus => simp [qbfWrapIdx, quantDia_boxMinus, quantBox_boxMinus, modeQuantKind,
        Formula.diaMinus_def]

private theorem computableInPolyTime_qbfToMC (mode : UEGQuantMode) :
    ComputableInPolyTime (qbfToMC mode) encPrenexCNF encMCInstance := by
  unfold qbfToMC
  have hwrap : ComputableInPolyTime
      (fun x : PrenexCNF =>
        qbfWrapIdx mode 0 x.rounds.length (qbfMatrixIdx (prenexBinders x) x.matrix))
      encPrenexCNF encFormula := by
    refine computableInPolyTime_of_formulaTokens
      (l := fun x =>
        ((List.range x.rounds.length).flatMap fun r =>
          [(.neg, 0, []), (modeQuantKind mode, 2 * r, []), (.neg, 0, []),
           (modeQuantKind mode, 2 * r + 1, [])]) ++
        (qbfMatrixIdx (prenexBinders x) x.matrix).tokens)
      ?_ (fun x => by
        simpa only [Nat.zero_add] using qbfWrapIdx_tokens mode 0 x.rounds.length
          (qbfMatrixIdx (prenexBinders x) x.matrix))
    have h2r : ComputableInPolyTime (fun p : PrenexCNF × ℕ => 2 * p.2)
        (encPair encPrenexCNF encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime : ComputableInPolyTime
        (fun p : PrenexCNF × ℕ => 2 * p.2) (encPair encPrenexCNF encUnary) encUnary)
    have h2r1 : ComputableInPolyTime (fun p : PrenexCNF × ℕ => 2 * p.2 + 1)
        (encPair encPrenexCNF encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime : ComputableInPolyTime
        (fun p : PrenexCNF × ℕ => 2 * p.2 + 1) (encPair encPrenexCNF encUnary) encUnary)
    have hstep : ComputableInPolyTime (fun p : PrenexCNF × ℕ =>
        ([(.neg, 0, []), (modeQuantKind mode, 2 * p.2, []), (.neg, 0, []),
          (modeQuantKind mode, 2 * p.2 + 1, [])] : List FormulaToken))
        (encPair encPrenexCNF encUnary) (encList encFormulaToken) := by polytime
    have hpre : ComputableInPolyTime (fun x : PrenexCNF =>
        (List.range x.rounds.length).flatMap fun r =>
          [(.neg, 0, []), (modeQuantKind mode, 2 * r, []), (.neg, 0, []),
           (modeQuantKind mode, 2 * r + 1, [])])
        encPrenexCNF (encList encFormulaToken) :=
      ComputableInPolyTime.flatMapWithInput (by polytime) hstep
    have hmat : ComputableInPolyTime
        (fun x : PrenexCNF => (qbfMatrixIdx (prenexBinders x) x.matrix).tokens)
        encPrenexCNF (encList encFormulaToken) :=
      (by polytime : ComputableInPolyTime Formula.tokens encFormula
        (encList encFormulaToken)).comp computableInPolyTime_qbfMatrixIdx
    exact (ComputableInPolyTime.listAppend encFormulaToken).comp (hpre.prod hmat)
  have hT : ComputableInPolyTime (fun x : PrenexCNF =>
      (qbfModel mode x, (0 : ℕ),
        qbfWrapIdx mode 0 x.rounds.length (qbfMatrixIdx (prenexBinders x) x.matrix)))
      encPrenexCNF encMCInstance :=
    (computableInPolyTime_qbfModel mode).prod ((ComputableInPolyTime.const 0).prod hwrap)
  have hF : ComputableInPolyTime (fun x : PrenexCNF => (qbfModel mode x, (0 : ℕ), Formula.bot))
      encPrenexCNF encMCInstance :=
    (computableInPolyTime_qbfModel mode).prod
      ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const Formula.bot))
  exact ComputableInPolyTime.ite computableInPolyTime_prenexIsClosed hT hF

/-- **Unconditional `PSPACEHard`** for model checking of EVERY logic extending `L` with at least
one quantifier modality (`⊞`, `⊟`, or `□`), including `LFull`. -/
theorem modelChecking_pspaceHard {m : LangMask} (hm : m.hasQuantifier) :
    PSPACEHard encMCInstance (ModelChecking m) := by
  rcases hm with hplus | hminus | hreskill
  · exact TQBFCNF_pspaceHard.trans ⟨qbfToMC .boxPlus, computableInPolyTime_qbfToMC .boxPlus,
      qbfToMC_mem_iff .boxPlus
        (by simp [UEGQuantMode.mask_boxPlus, LangMask.subset_def, LangMask.LBoxPlus_def, hplus])⟩
  · exact TQBFCNF_pspaceHard.trans ⟨qbfToMC .boxMinus, computableInPolyTime_qbfToMC .boxMinus,
      qbfToMC_mem_iff .boxMinus
        (by simp [UEGQuantMode.mask_boxMinus, LangMask.subset_def, LangMask.LBoxMinus_def, hminus])⟩
  · exact TQBFCNF_pspaceHard.trans ⟨qbfToMC .boxReskill, computableInPolyTime_qbfToMC .boxReskill,
      qbfToMC_mem_iff .boxReskill (by
        simp [UEGQuantMode.mask_boxReskill, LangMask.subset_def, LangMask.LBoxReskill_def,
          hreskill])⟩

end TQBFCNFHardness

/-! ### Part 2: Finite-skill-universe semantics and collapse bisimulation -/

section FinSkillCollapse

/-- Language mask for all `F`-free Section-2 logics (`L_{CDE+-=≡\boxplus\boxminus\Box}`). -/
@[expose] def LangMask.LCDEFull : LangMask :=
  { hasC := true, hasD := true, hasE := true, hasF := false,
    hasUp := true, hasDown := true, hasReskill := true, hasLearn := true,
    hasBoxPlus := true, hasBoxMinus := true, hasBoxReskill := true, hasU := false }

/-- Language mask for all `⊞`/`□`-free Section-2 logics (`L_{CDEF+-=≡\boxminus}`). -/
@[expose] def LangMask.LCDEFBoxMinus : LangMask :=
  { hasC := true, hasD := true, hasE := true, hasF := true,
    hasUp := true, hasDown := true, hasReskill := true, hasLearn := true,
    hasBoxPlus := false, hasBoxMinus := true, hasBoxReskill := false, hasU := false }

/-- Quantifier semantics restricted to subsets `S ⊆ {s | s ∈ U}` of a finite skill universe `U`. -/
@[expose] def FinSkillModels (U : List ℕ) (M : FinModel) (C : ℕ → Set ℕ)
    (w : Fin (M.numWorlds + 1)) : Formula → Prop
  | .atom p => p ∈ M.toWeightedModel.val w
  | .neg ψ => ¬ FinSkillModels U M C w ψ
  | .imp ψ χ => FinSkillModels U M C w ψ → FinSkillModels U M C w χ
  | .know a ψ => ∀ u, C a ⊆ M.toWeightedModel.E w u → FinSkillModels U M C u ψ
  | .common G ψ =>
    ∀ u, (M.toWeightedModel.withCap C).GPath G w u → FinSkillModels U M C u ψ
  | .distrib G ψ =>
    ∀ u, (M.toWeightedModel.withCap C).groupUnionCap G ⊆ M.toWeightedModel.E w u →
      FinSkillModels U M C u ψ
  | .every G ψ =>
    ∀ a ∈ G.toList, ∀ u, C a ⊆ M.toWeightedModel.E w u → FinSkillModels U M C u ψ
  | .field G ψ =>
    ∀ u, (M.toWeightedModel.withCap C).groupInterCap G ⊆ M.toWeightedModel.E w u →
      FinSkillModels U M C u ψ
  | .upskill S a ψ => FinSkillModels U M (updUnion C a {s | s ∈ S}) w ψ
  | .downskill S a ψ => FinSkillModels U M (updDiff C a {s | s ∈ S}) w ψ
  | .reskill S a ψ => FinSkillModels U M (updAssign C a {s | s ∈ S}) w ψ
  | .learn b a ψ => FinSkillModels U M (updLearn C a b) w ψ
  | .boxPlus a ψ => ∀ S : Set ℕ, S ⊆ {s | s ∈ U} → FinSkillModels U M (updUnion C a S) w ψ
  | .boxMinus a ψ => ∀ S : Set ℕ, S ⊆ {s | s ∈ U} → FinSkillModels U M (updDiff C a S) w ψ
  | .boxReskill a ψ => ∀ S : Set ℕ, S ⊆ {s | s ∈ U} → FinSkillModels U M (updAssign C a S) w ψ
  | .univ ψ => ∀ u, FinSkillModels U M C u ψ

/-- Base finite skill universe `U₀` for `(M, φ)`: all skills in `M.edges`, `M.caps`, and `φ`. -/
@[expose] def baseSkills (M : FinModel) (φ : Formula) : List ℕ :=
  M.edges.flatMap (fun e => e.2.2) ++ M.caps.flatMap Prod.snd ++ φ.tokens.flatMap tokenSkills

/-- Fresh skill strictly above every element of `U₀`. -/
@[expose] def freshSkill (U₀ : List ℕ) : ℕ :=
  U₀.foldl max 0 + 1

theorem freshSkill_not_mem (U₀ : List ℕ) : freshSkill U₀ ∉ U₀ := by
  have hle : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      rcases ih (max acc a) with ⟨h1, h2⟩
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hl
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hl
  intro hmem
  have := (hle U₀ 0).2 (freshSkill U₀) hmem
  unfold freshSkill at this
  omega

/-- Single-fresh-skill collapse `π(X) = (X ∩ U₀) ∪ (if (X \ U₀).Nonempty then {s*} else ∅)`. -/
@[expose] noncomputable def collapseSet (U₀ : List ℕ) (sStar : ℕ) (X : Set ℕ) : Set ℕ :=
  (X ∩ {s | s ∈ U₀}) ∪ @ite _ (X \ {s | s ∈ U₀}).Nonempty (Classical.propDecidable _) {sStar} ∅

/-- Pointwise collapse of a capability function. -/
@[expose] noncomputable def collapseCap (U₀ : List ℕ) (sStar : ℕ) (C : ℕ → Set ℕ) : ℕ → Set ℕ :=
  fun a => collapseSet U₀ sStar (C a)

private theorem collapseSet_subset_edge {U₀ : List ℕ} {sStar : ℕ} (hs : sStar ∉ U₀)
    {E : Set ℕ} (hE : E ⊆ {s | s ∈ U₀}) (X : Set ℕ) :
    collapseSet U₀ sStar X ⊆ E ↔ X ⊆ E := by
  classical
  unfold collapseSet
  constructor
  · intro h s hsX
    by_cases hU : s ∈ U₀
    · exact h (Or.inl ⟨hsX, hU⟩)
    · exfalso
      have hne : (X \ {s | s ∈ U₀}).Nonempty := ⟨s, hsX, hU⟩
      have hstar : sStar ∈ E := h (Or.inr (by simp [hne]))
      exact hs (hE hstar)
  · intro h s hs'
    rcases hs' with ⟨hsX, _⟩ | hstar
    · exact h hsX
    · exfalso
      split_ifs at hstar with hne
      · rcases hne with ⟨t, htX, htU⟩
        exact htU (hE (h htX))
      · exact hstar

private theorem collapseSet_union {U₀ : List ℕ} {sStar : ℕ} (X Y : Set ℕ) :
    collapseSet U₀ sStar (X ∪ Y) = collapseSet U₀ sStar X ∪ collapseSet U₀ sStar Y := by
  classical
  unfold collapseSet
  ext s
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  by_cases hX : (X \ {s | s ∈ U₀}).Nonempty <;> by_cases hY : (Y \ {s | s ∈ U₀}).Nonempty
  · have hXY : ((X ∪ Y) \ {s | s ∈ U₀}).Nonempty := by
      rcases hX with ⟨t, htX, htU⟩; exact ⟨t, Or.inl htX, htU⟩
    simp only [hX, hY, hXY, ↓reduceIte]; tauto
  · have hXY : ((X ∪ Y) \ {s | s ∈ U₀}).Nonempty := by
      rcases hX with ⟨t, htX, htU⟩; exact ⟨t, Or.inl htX, htU⟩
    simp only [hX, hY, hXY, ↓reduceIte, Set.mem_empty_iff_false]; tauto
  · have hXY : ((X ∪ Y) \ {s | s ∈ U₀}).Nonempty := by
      rcases hY with ⟨t, htY, htU⟩; exact ⟨t, Or.inr htY, htU⟩
    simp only [hX, hY, hXY, ↓reduceIte, Set.mem_empty_iff_false]; tauto
  · have hXY : ¬ ((X ∪ Y) \ {s | s ∈ U₀}).Nonempty := by
      rintro ⟨t, htX | htY, htU⟩
      · exact hX ⟨t, htX, htU⟩
      · exact hY ⟨t, htY, htU⟩
    simp only [hX, hY, hXY, ↓reduceIte, Set.mem_empty_iff_false]; tauto

/-- `collapseSet` is the identity on subsets of `U₀`. -/
theorem collapseSet_of_subset {U₀ : List ℕ} {sStar : ℕ} {S : Set ℕ}
    (hS : S ⊆ {s | s ∈ U₀}) : collapseSet U₀ sStar S = S := by
  classical
  unfold collapseSet
  have hempty : ¬ (S \ {s | s ∈ U₀}).Nonempty := fun ⟨t, htS, htU⟩ => htU (hS htS)
  simp only [hempty, ↓reduceIte, Set.union_empty]; exact Set.inter_eq_left.mpr hS

private theorem collapseSet_diff_of_subset {U₀ : List ℕ} {sStar : ℕ} (hs : sStar ∉ U₀)
    (X : Set ℕ) {S : Set ℕ} (hS : S ⊆ {s | s ∈ U₀}) :
    collapseSet U₀ sStar (X \ S) = collapseSet U₀ sStar X \ S := by
  classical
  unfold collapseSet
  have hne_iff : ((X \ S) \ {s | s ∈ U₀}).Nonempty ↔ (X \ {s | s ∈ U₀}).Nonempty := by
    constructor
    · rintro ⟨t, ⟨htX, _⟩, htU⟩; exact ⟨t, htX, htU⟩
    · rintro ⟨t, htX, htU⟩; exact ⟨t, ⟨htX, fun htS => htU (hS htS)⟩, htU⟩
  have hstar_not_S : sStar ∉ S := fun h => hs (hS h)
  ext s
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, hne_iff]
  split_ifs with hne
  · simp only [Set.mem_singleton_iff]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | rfl)
      · exact ⟨Or.inl ⟨h1, h3⟩, h2⟩
      · exact ⟨Or.inr rfl, hstar_not_S⟩
    · rintro ⟨⟨h1, h3⟩ | rfl, h2⟩
      · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inr rfl
  · simp only [Set.mem_empty_iff_false, or_false]
    tauto

private theorem withCap_withUpdUnion {W : Type} (M : WeightedModel W) (C : ℕ → Set ℕ)
    (a : ℕ) (S : Set ℕ) :
    (M.withCap C).withUpdUnion a S = M.withCap (updUnion C a S) := rfl

private theorem withCap_withUpdDiff {W : Type} (M : WeightedModel W) (C : ℕ → Set ℕ)
    (a : ℕ) (S : Set ℕ) :
    (M.withCap C).withUpdDiff a S = M.withCap (updDiff C a S) := rfl

private theorem withCap_withUpdAssign {W : Type} (M : WeightedModel W) (C : ℕ → Set ℕ)
    (a : ℕ) (S : Set ℕ) :
    (M.withCap C).withUpdAssign a S = M.withCap (updAssign C a S) := rfl

private theorem withCap_withUpdLearn {W : Type} (M : WeightedModel W) (C : ℕ → Set ℕ)
    (a b : ℕ) :
    (M.withCap C).withUpdLearn a b = M.withCap (updLearn C a b) := rfl

/-- **Exact 1-fresh-skill collapse bisimulation for `L_{CDE+-=≡\boxplus\boxminus\Box}`**:
for any `F`-free formula `φ`, `Models M[C] w φ` iff
`FinSkillModels (s* :: U₀) M (collapseCap U₀ s* C) w φ`. -/
theorem models_iff_finSkillModels_noF {M : FinModel} {U₀ : List ℕ} {sStar : ℕ}
    (hs : sStar ∉ U₀)
    (hE : ∀ u v : Fin (M.numWorlds + 1), M.toWeightedModel.E u v ⊆ {s | s ∈ U₀})
    {φ : Formula} (hlang : φ.inLang LangMask.LCDEFull = true)
    (hsk : ∀ t ∈ φ.tokens, ∀ s ∈ tokenSkills t, s ∈ U₀) :
    ∀ (C : ℕ → Set ℕ) (w : Fin (M.numWorlds + 1)),
      Models (M.toWeightedModel.withCap C) w φ ↔
        FinSkillModels (sStar :: U₀) M (collapseCap U₀ sStar C) w φ := by
  classical
  induction φ with
  | atom p => intro _ _; rfl
  | neg ψ ih =>
    intro C w
    exact not_congr (ih hlang (fun t ht => hsk t (by simp [ht])) C w)
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at hlang
    intro C w
    exact imp_congr
      (ih₁ hlang.1 (fun t ht => hsk t (by simp [ht])) C w)
      (ih₂ hlang.2 (fun t ht => hsk t (by simp [ht])) C w)
  | know a ψ ih =>
    intro C w
    simp only [Models_know, FinSkillModels, WeightedModel.withCap_E, WeightedModel.withCap_C,
      collapseCap]
    refine forall_congr' fun u => imp_congr (collapseSet_subset_edge hs (hE w u) (C a)).symm ?_
    exact ih hlang (fun t ht => hsk t (by simp [ht])) C u
  | common G ψ ih =>
    simp only [Formula.inLang_common, LangMask.LCDEFull, Bool.true_and] at hlang
    intro C w
    have hstep : ∀ x y, (M.toWeightedModel.withCap C).gStep G x y ↔
        (M.toWeightedModel.withCap (collapseCap U₀ sStar C)).gStep G x y := fun x y => by
      simp only [WeightedModel.gStep_def, WeightedModel.withCap_E, WeightedModel.withCap_C,
        collapseCap]
      exact exists_congr fun a => and_congr_right fun _ =>
        (collapseSet_subset_edge hs (hE x y) (C a)).symm
    have hpath : ∀ x y, (M.toWeightedModel.withCap C).GPath G x y ↔
        (M.toWeightedModel.withCap (collapseCap U₀ sStar C)).GPath G x y := fun x y =>
      ⟨fun hp => Relation.TransGen.mono (fun u v huv => (hstep u v).mp huv) x y hp,
       fun hp => Relation.TransGen.mono (fun u v huv => (hstep u v).mpr huv) x y hp⟩
    simp only [Models_common, FinSkillModels]
    refine forall_congr' fun u => imp_congr (hpath w u) ?_
    exact ih hlang (fun t ht => hsk t (by simp [ht])) C u
  | distrib G ψ ih =>
    simp only [Formula.inLang_distrib, LangMask.LCDEFull, Bool.true_and] at hlang
    intro C w
    have hsub : ∀ u, (M.toWeightedModel.withCap C).groupUnionCap G ⊆ M.toWeightedModel.E w u ↔
        (M.toWeightedModel.withCap (collapseCap U₀ sStar C)).groupUnionCap G ⊆
          M.toWeightedModel.E w u := fun u => by
      simp only [WeightedModel.groupUnionCap_subset_iff, WeightedModel.withCap_C, collapseCap]
      exact forall_congr' fun a => imp_congr_right fun _ =>
        (collapseSet_subset_edge hs (hE w u) (C a)).symm
    simp only [Models_distrib, FinSkillModels]
    refine forall_congr' fun u => imp_congr (hsub u) ?_
    exact ih hlang (fun t ht => hsk t (by simp [ht])) C u
  | every G ψ ih =>
    simp only [Formula.inLang_every, LangMask.LCDEFull, Bool.true_and] at hlang
    intro C w
    simp only [Models_every, FinSkillModels, WeightedModel.withCap_E, WeightedModel.withCap_C,
      collapseCap]
    refine forall_congr' fun a => imp_congr_right fun _ => forall_congr' fun u =>
      imp_congr (collapseSet_subset_edge hs (hE w u) (C a)).symm ?_
    exact ih hlang (fun t ht => hsk t (by simp [ht])) C u
  | field _ _ _ => simp [LangMask.LCDEFull] at hlang
  | upskill S a ψ ih =>
    simp only [Formula.inLang_upskill, LangMask.LCDEFull, Bool.true_and] at hlang
    intro C w
    have hS : {s | s ∈ S} ⊆ {s | s ∈ U₀} := fun s hsS =>
      hsk (.upskill, a, S) (by simp) s (by simpa [tokenSkills_def] using hsS)
    have hcol : collapseCap U₀ sStar (updUnion C a {s | s ∈ S}) =
        updUnion (collapseCap U₀ sStar C) a {s | s ∈ S} := by
      funext x; simp only [collapseCap, updUnion_def]; split_ifs
      · rw [collapseSet_union, collapseSet_of_subset hS]
      · rfl
    simp only [Models_upskill, FinSkillModels, withCap_withUpdUnion]
    rw [ih hlang (fun t ht => hsk t (by simp [ht])) (updUnion C a {s | s ∈ S}) w,
      hcol]
  | downskill S a ψ ih =>
    simp only [Formula.inLang_downskill, LangMask.LCDEFull, Bool.true_and] at hlang
    intro C w
    have hS : {s | s ∈ S} ⊆ {s | s ∈ U₀} := fun s hsS =>
      hsk (.downskill, a, S) (by simp) s (by simpa [tokenSkills_def] using hsS)
    have hcol : collapseCap U₀ sStar (updDiff C a {s | s ∈ S}) =
        updDiff (collapseCap U₀ sStar C) a {s | s ∈ S} := by
      funext x; simp only [collapseCap, updDiff_def]; split_ifs
      · rw [collapseSet_diff_of_subset hs _ hS]
      · rfl
    simp only [Models_downskill, FinSkillModels, withCap_withUpdDiff]
    rw [ih hlang (fun t ht => hsk t (by simp [ht])) (updDiff C a {s | s ∈ S}) w,
      hcol]
  | reskill S a ψ ih =>
    simp only [Formula.inLang_reskill, LangMask.LCDEFull, Bool.true_and] at hlang
    intro C w
    have hS : {s | s ∈ S} ⊆ {s | s ∈ U₀} := fun s hsS =>
      hsk (.reskill, a, S) (by simp) s (by simpa [tokenSkills_def] using hsS)
    have hcol : collapseCap U₀ sStar (updAssign C a {s | s ∈ S}) =
        updAssign (collapseCap U₀ sStar C) a {s | s ∈ S} := by
      funext x; simp only [collapseCap, updAssign_def]; split_ifs
      · rw [collapseSet_of_subset hS]
      · rfl
    simp only [Models_reskill, FinSkillModels, withCap_withUpdAssign]
    rw [ih hlang (fun t ht => hsk t (by simp [ht])) (updAssign C a {s | s ∈ S}) w,
      hcol]
  | learn b a ψ ih =>
    simp only [Formula.inLang_learn, LangMask.LCDEFull, Bool.true_and] at hlang
    intro C w
    have hcol : collapseCap U₀ sStar (updLearn C a b) = updLearn (collapseCap U₀ sStar C) a b := by
      funext x; simp only [collapseCap, updLearn_def]; split_ifs <;> rfl
    simp only [Models_learn, FinSkillModels, withCap_withUpdLearn]
    rw [ih hlang (fun t ht => hsk t (by simp [ht])) (updLearn C a b) w, hcol]
  | boxPlus a ψ ih =>
    simp only [Formula.inLang_boxPlus, LangMask.LCDEFull, Bool.true_and] at hlang
    intro C w
    simp only [Models_boxPlus, FinSkillModels, withCap_withUpdUnion]
    constructor
    · intro h S hS
      have hcol : collapseCap U₀ sStar (updUnion C a S) =
          updUnion (collapseCap U₀ sStar C) a S := by
        funext x; simp only [collapseCap, updUnion_def]; split_ifs
        · rw [collapseSet_union]
          have hS_col : collapseSet U₀ sStar S = S := by
            unfold collapseSet
            ext t; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
            by_cases hstar : sStar ∈ S
            · have hne : (S \ {s | s ∈ U₀}).Nonempty := ⟨sStar, hstar, hs⟩
              simp only [hne, ↓reduceIte, Set.mem_singleton_iff]
              constructor
              · rintro (⟨h1, _⟩ | rfl)
                · exact h1
                · exact hstar
              · intro ht; rcases List.mem_cons.mp (hS ht) with rfl | hU
                · exact Or.inr rfl
                · exact Or.inl ⟨ht, hU⟩
            · have hne : ¬ (S \ {s | s ∈ U₀}).Nonempty := by
                rintro ⟨t, htS, htU⟩
                rcases List.mem_cons.mp (hS htS) with rfl | hU
                · exact hstar htS
                · exact htU hU
              simp only [hne, ↓reduceIte, Set.mem_empty_iff_false, or_false]
              exact ⟨fun ⟨h1, _⟩ => h1, fun ht => ⟨ht, by
                rcases List.mem_cons.mp (hS ht) with rfl | hU
                · exact absurd ht hstar
                · exact hU⟩⟩
          rw [hS_col]
        · rfl
      rw [← hcol, ← ih hlang (fun t ht => hsk t (by simp [ht]))]
      exact h S
    · intro h S
      rw [ih hlang (fun t ht => hsk t (by simp [ht]))]
      have hSsub : collapseSet U₀ sStar S ⊆ {s | s ∈ sStar :: U₀} := by
        intro t ht
        rcases ht with ⟨_, hU⟩ | hst
        · exact List.mem_cons_of_mem _ hU
        · split_ifs at hst with hne
          · simp only [Set.mem_singleton_iff] at hst; subst hst; exact List.mem_cons_self ..
          · exact hst.elim
      have hcol : collapseCap U₀ sStar (updUnion C a S) =
          updUnion (collapseCap U₀ sStar C) a (collapseSet U₀ sStar S) := by
        funext x; simp only [collapseCap, updUnion_def]; split_ifs
        · exact collapseSet_union (C a) S
        · rfl
      rw [hcol]
      exact h (collapseSet U₀ sStar S) hSsub
  | boxMinus a ψ ih =>
    simp only [Formula.inLang_boxMinus, LangMask.LCDEFull, Bool.true_and] at hlang
    intro C w
    simp only [Models_boxMinus, FinSkillModels, withCap_withUpdDiff]
    constructor
    · intro h S hS
      let S' : Set ℕ := (S ∩ {s | s ∈ U₀}) ∪ if sStar ∈ S then C a \ {s | s ∈ U₀} else ∅
      have hcol : collapseCap U₀ sStar (updDiff C a S') =
          updDiff (collapseCap U₀ sStar C) a S := by
        funext x; simp only [collapseCap, updDiff_def]; split_ifs with hx
        · unfold collapseSet
          ext t
          simp only [S', Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
          by_cases hst : sStar ∈ S
          · have hno : ¬ ((C a \ (S ∩ {s | s ∈ U₀} ∪ (C a \ {s | s ∈ U₀}))) \
                {s | s ∈ U₀}).Nonempty := by
              rintro ⟨z, ⟨hzC, hzNot⟩, hzU⟩
              exact hzNot (Or.inr ⟨hzC, hzU⟩)
            simp only [hst, ↓reduceIte, hno, Set.mem_empty_iff_false, or_false]
            constructor
            · rintro ⟨⟨htC, htNot⟩, htU⟩
              refine ⟨Or.inl ⟨htC, htU⟩, fun htS => htNot (Or.inl ⟨htS, htU⟩)⟩
            · rintro ⟨⟨htC, htU⟩ | hstar, htNotS⟩
              · refine ⟨⟨htC, ?_⟩, htU⟩
                rintro (⟨htS, _⟩ | ⟨_, htNotU⟩)
                · exact htNotS htS
                · exact htNotU htU
              · split_ifs at hstar with hne
                · simp only [Set.mem_singleton_iff] at hstar; subst hstar
                  exact absurd hst htNotS
                · exact hstar.elim
          · have hne_iff : ((C a \ (S ∩ {s | s ∈ U₀})) \ {s | s ∈ U₀}).Nonempty ↔
                (C a \ {s | s ∈ U₀}).Nonempty := by
              constructor
              · rintro ⟨z, ⟨hzC, _⟩, hzU⟩; exact ⟨z, hzC, hzU⟩
              · rintro ⟨z, hzC, hzU⟩; exact ⟨z, ⟨hzC, fun ⟨_, hzU'⟩ => hzU hzU'⟩, hzU⟩
            simp only [hst, ↓reduceIte, Set.union_empty, Set.mem_empty_iff_false, or_false, hne_iff]
            split_ifs with hne
            · simp only [Set.mem_singleton_iff]
              constructor
              · rintro (⟨⟨htC, htNot⟩, htU⟩ | rfl)
                · exact ⟨Or.inl ⟨htC, htU⟩, fun htS => htNot ⟨htS, htU⟩⟩
                · exact ⟨Or.inr rfl, hst⟩
              · rintro ⟨⟨htC, htU⟩ | rfl, htNotS⟩
                · exact Or.inl ⟨⟨htC, fun ⟨htS, _⟩ => htNotS htS⟩, htU⟩
                · exact Or.inr rfl
            · simp only [Set.mem_empty_iff_false, or_false]
              tauto
        · rfl
      rw [← hcol, ← ih hlang (fun t ht => hsk t (by simp [ht]))]
      exact h S'
    · intro h S
      rw [ih hlang (fun t ht => hsk t (by simp [ht]))]
      let T : Set ℕ := (S ∩ {s | s ∈ U₀}) ∪
        if ((C a \ S) \ {s | s ∈ U₀}).Nonempty then ∅ else {sStar}
      have hTsub : T ⊆ {s | s ∈ sStar :: U₀} := by
        intro t ht
        rcases ht with ⟨_, hU⟩ | hst
        · exact List.mem_cons_of_mem _ hU
        · split_ifs at hst
          · exact hst.elim
          · simp only [Set.mem_singleton_iff] at hst; subst hst; exact List.mem_cons_self ..
      have hcol : collapseCap U₀ sStar (updDiff C a S) =
          updDiff (collapseCap U₀ sStar C) a T := by
        funext x; simp only [collapseCap, updDiff_def]; split_ifs with hx
        · unfold collapseSet
          ext t
          simp only [T, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
          by_cases hne' : ((C a \ S) \ {s | s ∈ U₀}).Nonempty
          · have hne : (C a \ {s | s ∈ U₀}).Nonempty := by
              rcases hne' with ⟨z, ⟨hzC, _⟩, hzU⟩; exact ⟨z, hzC, hzU⟩
            simp only [hne', hne, ↓reduceIte, Set.mem_empty_iff_false, or_false,
              Set.mem_singleton_iff]
            constructor
            · rintro (⟨⟨htC, htNotS⟩, htU⟩ | rfl)
              · exact ⟨Or.inl ⟨htC, htU⟩, fun ⟨htS, _⟩ => htNotS htS⟩
              · exact ⟨Or.inr rfl, fun ⟨_, htU⟩ => hs htU⟩
            · rintro ⟨⟨htC, htU⟩ | rfl, htNot⟩
              · exact Or.inl ⟨⟨htC, fun htS => htNot ⟨htS, htU⟩⟩, htU⟩
              · exact Or.inr rfl
          · simp only [hne', ↓reduceIte, Set.mem_empty_iff_false, or_false]
            split_ifs with hne
            · simp only [Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨htC, htNotS⟩, htU⟩
                refine ⟨Or.inl ⟨htC, htU⟩, ?_⟩
                rintro (⟨htS, _⟩ | rfl)
                · exact htNotS htS
                · exact hs htU
              · rintro ⟨⟨htC, htU⟩ | rfl, htNot⟩
                · exact ⟨⟨htC, fun htS => htNot (Or.inl ⟨htS, htU⟩)⟩, htU⟩
                · exact absurd (Or.inr rfl) htNot
            · simp only [Set.mem_empty_iff_false, or_false, Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨htC, htNotS⟩, htU⟩
                refine ⟨⟨htC, htU⟩, ?_⟩
                rintro (⟨htS, _⟩ | rfl)
                · exact htNotS htS
                · exact hs htU
              · rintro ⟨⟨htC, htU⟩, htNot⟩
                exact ⟨⟨htC, fun htS => htNot (Or.inl ⟨htS, htU⟩)⟩, htU⟩
        · rfl
      rw [hcol]
      exact h T hTsub
  | boxReskill a ψ ih =>
    simp only [Formula.inLang_boxReskill, LangMask.LCDEFull, Bool.true_and] at hlang
    intro C w
    simp only [Models_boxReskill, FinSkillModels, withCap_withUpdAssign]
    constructor
    · intro h S hS
      have hS_col : collapseSet U₀ sStar S = S := by
        unfold collapseSet
        ext t; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hstar : sStar ∈ S
        · have hne : (S \ {s | s ∈ U₀}).Nonempty := ⟨sStar, hstar, hs⟩
          simp only [hne, ↓reduceIte, Set.mem_singleton_iff]
          constructor
          · rintro (⟨h1, _⟩ | rfl)
            · exact h1
            · exact hstar
          · intro ht; rcases List.mem_cons.mp (hS ht) with rfl | hU
            · exact Or.inr rfl
            · exact Or.inl ⟨ht, hU⟩
        · have hne : ¬ (S \ {s | s ∈ U₀}).Nonempty := by
            rintro ⟨t, htS, htU⟩
            rcases List.mem_cons.mp (hS htS) with rfl | hU
            · exact hstar htS
            · exact htU hU
          simp only [hne, ↓reduceIte, Set.mem_empty_iff_false, or_false]
          exact ⟨fun ⟨h1, _⟩ => h1, fun ht => ⟨ht, by
            rcases List.mem_cons.mp (hS ht) with rfl | hU
            · exact absurd ht hstar
            · exact hU⟩⟩
      have hcol : collapseCap U₀ sStar (updAssign C a S) =
          updAssign (collapseCap U₀ sStar C) a S := by
        funext x; simp only [collapseCap, updAssign_def]; split_ifs
        · exact hS_col
        · rfl
      rw [← hcol, ← ih hlang (fun t ht => hsk t (by simp [ht]))]
      exact h S
    · intro h S
      rw [ih hlang (fun t ht => hsk t (by simp [ht]))]
      have hSsub : collapseSet U₀ sStar S ⊆ {s | s ∈ sStar :: U₀} := by
        intro t ht
        rcases ht with ⟨_, hU⟩ | hst
        · exact List.mem_cons_of_mem _ hU
        · split_ifs at hst with hne
          · simp only [Set.mem_singleton_iff] at hst; subst hst; exact List.mem_cons_self ..
          · exact hst.elim
      have hcol : collapseCap U₀ sStar (updAssign C a S) =
          updAssign (collapseCap U₀ sStar C) a (collapseSet U₀ sStar S) := by
        funext x; simp only [collapseCap, updAssign_def]; split_ifs <;> rfl
      rw [hcol]
      exact h (collapseSet U₀ sStar S) hSsub
  | univ _ _ => simp [LangMask.LCDEFull] at hlang

/-- **Exact 0-fresh-skill equivalence for `L_{CDEF+-=≡\boxminus}`** (including `F_G`, without `⊞`
or `□`): since no operator can add skills outside `U₀`, `boxMinus` need only quantify over subsets
of `U₀`. -/
theorem models_iff_finSkillModels_boxMinus {M : FinModel} {U₀ : List ℕ}
    {φ : Formula} (hlang : φ.inLang LangMask.LCDEFBoxMinus = true)
    (hsk : ∀ t ∈ φ.tokens, ∀ s ∈ tokenSkills t, s ∈ U₀) :
    ∀ (C : ℕ → Set ℕ) (_hC : ∀ a, C a ⊆ {s | s ∈ U₀}) (w : Fin (M.numWorlds + 1)),
      Models (M.toWeightedModel.withCap C) w φ ↔ FinSkillModels U₀ M C w φ := by
  induction φ with
  | atom _ => intro _ _ _; rfl
  | neg ψ ih =>
    intro C hC w
    exact not_congr (ih hlang (fun t ht => hsk t (by simp [ht])) C hC w)
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at hlang
    intro C hC w
    exact imp_congr
      (ih₁ hlang.1 (fun t ht => hsk t (by simp [ht])) C hC w)
      (ih₂ hlang.2 (fun t ht => hsk t (by simp [ht])) C hC w)
  | know a ψ ih =>
    intro C hC w
    exact forall_congr' fun u => imp_congr_right fun _ =>
      ih hlang (fun t ht => hsk t (by simp [ht])) C hC u
  | common G ψ ih =>
    simp only [Formula.inLang_common, LangMask.LCDEFBoxMinus, Bool.true_and] at hlang
    intro C hC w
    exact forall_congr' fun u => imp_congr_right fun _ =>
      ih hlang (fun t ht => hsk t (by simp [ht])) C hC u
  | distrib G ψ ih =>
    simp only [Formula.inLang_distrib, LangMask.LCDEFBoxMinus, Bool.true_and] at hlang
    intro C hC w
    exact forall_congr' fun u => imp_congr_right fun _ =>
      ih hlang (fun t ht => hsk t (by simp [ht])) C hC u
  | every G ψ ih =>
    simp only [Formula.inLang_every, LangMask.LCDEFBoxMinus, Bool.true_and] at hlang
    intro C hC w
    exact forall_congr' fun a => imp_congr_right fun _ => forall_congr' fun u =>
      imp_congr_right fun _ => ih hlang (fun t ht => hsk t (by simp [ht])) C hC u
  | field G ψ ih =>
    simp only [Formula.inLang_field, LangMask.LCDEFBoxMinus, Bool.true_and] at hlang
    intro C hC w
    exact forall_congr' fun u => imp_congr_right fun _ =>
      ih hlang (fun t ht => hsk t (by simp [ht])) C hC u
  | upskill S a ψ ih =>
    simp only [Formula.inLang_upskill, LangMask.LCDEFBoxMinus, Bool.true_and] at hlang
    intro C hC w
    have hS : {s | s ∈ S} ⊆ {s | s ∈ U₀} := fun s hsS =>
      hsk (.upskill, a, S) (by simp) s (by simpa [tokenSkills_def] using hsS)
    have hC' : ∀ x, updUnion C a {s | s ∈ S} x ⊆ {s | s ∈ U₀} := fun x => by
      simp only [updUnion_def]; split_ifs
      · exact Set.union_subset (hC a) hS
      · exact hC x
    exact ih hlang (fun t ht => hsk t (by simp [ht])) _ hC' w
  | downskill S a ψ ih =>
    simp only [Formula.inLang_downskill, LangMask.LCDEFBoxMinus, Bool.true_and] at hlang
    intro C hC w
    have hC' : ∀ x, updDiff C a {s | s ∈ S} x ⊆ {s | s ∈ U₀} := fun x => by
      simp only [updDiff_def]; split_ifs
      · exact Set.sdiff_subset.trans (hC a)
      · exact hC x
    exact ih hlang (fun t ht => hsk t (by simp [ht])) _ hC' w
  | reskill S a ψ ih =>
    simp only [Formula.inLang_reskill, LangMask.LCDEFBoxMinus, Bool.true_and] at hlang
    intro C hC w
    have hS : {s | s ∈ S} ⊆ {s | s ∈ U₀} := fun s hsS =>
      hsk (.reskill, a, S) (by simp) s (by simpa [tokenSkills_def] using hsS)
    have hC' : ∀ x, updAssign C a {s | s ∈ S} x ⊆ {s | s ∈ U₀} := fun x => by
      simp only [updAssign_def]; split_ifs
      · exact hS
      · exact hC x
    exact ih hlang (fun t ht => hsk t (by simp [ht])) _ hC' w
  | learn b a ψ ih =>
    simp only [Formula.inLang_learn, LangMask.LCDEFBoxMinus, Bool.true_and] at hlang
    intro C hC w
    have hC' : ∀ x, updLearn C a b x ⊆ {s | s ∈ U₀} := fun x => by
      simp only [updLearn_def]; split_ifs
      · exact hC b
      · exact hC x
    exact ih hlang (fun t ht => hsk t (by simp [ht])) _ hC' w
  | boxMinus a ψ ih =>
    simp only [Formula.inLang_boxMinus, LangMask.LCDEFBoxMinus, Bool.true_and] at hlang
    intro C hC w
    simp only [Models_boxMinus, FinSkillModels, withCap_withUpdDiff]
    constructor
    · intro h S _
      have hC' : ∀ x, updDiff C a S x ⊆ {s | s ∈ U₀} := fun x => by
        simp only [updDiff_def]; split_ifs
        · exact Set.sdiff_subset.trans (hC a)
        · exact hC x
      rw [← ih hlang (fun t ht => hsk t (by simp [ht])) (updDiff C a S) hC']
      exact h S
    · intro h S
      have heq : updDiff C a S = updDiff C a (S ∩ {s | s ∈ U₀}) := by
        funext x; simp only [updDiff_def]; split_ifs with hx
        · ext s; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨hS, _⟩ => h2 hS⟩,
            fun ⟨h1, h2⟩ => ⟨h1, fun hS => h2 ⟨hS, hC a h1⟩⟩⟩
        · rfl
      have hC' : ∀ x, updDiff C a (S ∩ {s | s ∈ U₀}) x ⊆ {s | s ∈ U₀} := fun x => by
        simp only [updDiff_def]; split_ifs
        · exact Set.sdiff_subset.trans (hC a)
        · exact hC x
      rw [heq, ih hlang (fun t ht => hsk t (by simp [ht])) _ hC']
      exact h (S ∩ {s | s ∈ U₀}) Set.inter_subset_right
  | boxPlus _ _ _ | boxReskill _ _ _ | univ _ _ =>
    simp [LangMask.LCDEFBoxMinus] at hlang

end FinSkillCollapse

/-! ### Part 3: Compiling witnesses for Algorithm 3 and `F_G` combined with `⊞` / `□` -/

section FieldQuantifierWitnesses

/-- The 1-world empty finite model `M₀ = ({0}, E = ∅, C = ∅, β = ∅)`. -/
@[expose] def emptyOneWorldModel : FinModel := ⟨0, [], [], []⟩

private theorem emptyOneWorldModel_world_eq (u : Fin (emptyOneWorldModel.numWorlds + 1)) :
    u = ⟨0, Nat.zero_lt_succ _⟩ :=
  Fin.ext (by
    have h0 : emptyOneWorldModel.numWorlds = 0 := rfl
    have h : u.1 < 0 + 1 := h0 ▸ u.2
    omega)

private theorem emptyOneWorldModel_edge :
    emptyOneWorldModel.toWeightedModel.E ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ = ∅ := by
  ext s; simp [emptyOneWorldModel, FinModel.edgeSkills_def]

private theorem emptyOneWorldModel_cap (a : ℕ) : emptyOneWorldModel.toWeightedModel.C a = ∅ := by
  ext s; simp [emptyOneWorldModel, FinModel.capSkills_def]

private theorem finSkillModels_bot (U : List ℕ) (M : FinModel) (C : ℕ → Set ℕ)
    (w : Fin (M.numWorlds + 1)) : FinSkillModels U M C w .bot ↔ False := by
  simp [Formula.bot_def, FinSkillModels]

private theorem emptyOneWorld_know_bot_iff (C : ℕ → Set ℕ) (a : ℕ) :
    Models (emptyOneWorldModel.toWeightedModel.withCap C) ⟨0, Nat.zero_lt_succ _⟩ (.know a .bot) ↔
      C a ≠ ∅ := by
  simp only [Models_know, WeightedModel.withCap_E, WeightedModel.withCap_C, models_bot, imp_false]
  refine ⟨fun h h0 => h ⟨0, Nat.zero_lt_succ _⟩ (by simp [h0]), fun hne u hu => ?_⟩
  rw [emptyOneWorldModel_world_eq u, emptyOneWorldModel_edge] at hu
  exact hne (Set.subset_empty_iff.mp hu)

private theorem emptyOneWorld_field2_bot_iff (C : ℕ → Set ℕ) (a b : ℕ) :
    Models (emptyOneWorldModel.toWeightedModel.withCap C) ⟨0, Nat.zero_lt_succ _⟩
        (.field (a, [b]) .bot) ↔ (C a ∩ C b).Nonempty := by
  have hinter : (emptyOneWorldModel.toWeightedModel.withCap C).groupInterCap (a, [b]) =
      C a ∩ C b := by ext s; simp [WeightedModel.groupInterCap_def, AgentGroup.toList_def]
  simp only [Models_field, models_bot, imp_false, hinter]
  constructor
  · intro h; by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact h ⟨0, Nat.zero_lt_succ _⟩ (by rw [hemp]; exact Set.empty_subset _)
  · rintro ⟨s, hs⟩ u hu
    rw [emptyOneWorldModel_world_eq u] at hu
    have hu' : C a ∩ C b ⊆ emptyOneWorldModel.toWeightedModel.E ⟨0, Nat.zero_lt_succ _⟩
        ⟨0, Nat.zero_lt_succ _⟩ := hu
    rw [emptyOneWorldModel_edge] at hu'; exact hu' hs

/-- **Witness 1 (Algorithm 3 missing `φ.skills`)**: On `M₀ = ({0}, ∅, ∅, ∅)`, the `L_{+-⊞}`
formula `♢⁺_0 (K_0 ⊥ ∧ (-_{[0]})_0 ¬K_0 ⊥)` holds in genuine semantics (`S = {0}`), yet fails
when `⊞_0` is restricted to `S₂ = {1}` (`S₁ = ∅`, one fresh skill `1`). -/
theorem alg3_counterexample_missing_phi_skills :
    let φ : Formula :=
      Formula.diaPlus 0 (Formula.and (.know 0 .bot) (.downskill [0] 0 (.neg (.know 0 .bot))))
    Models emptyOneWorldModel.toWeightedModel ⟨0, Nat.zero_lt_succ _⟩ φ ∧
    ¬ FinSkillModels [1] emptyOneWorldModel emptyOneWorldModel.toWeightedModel.C
        ⟨0, Nat.zero_lt_succ _⟩ φ := by
  dsimp only; constructor
  · rw [models_diaPlus]; refine ⟨{0}, ?_⟩
    have hC : updUnion emptyOneWorldModel.toWeightedModel.C 0 {0} 0 = {0} := by
      simp only [updUnion_def, ↓reduceIte, emptyOneWorldModel_cap, Set.empty_union]
    change Models (emptyOneWorldModel.toWeightedModel.withCap
      (updUnion emptyOneWorldModel.toWeightedModel.C 0 {0})) ⟨0, Nat.zero_lt_succ _⟩
      (Formula.and (.know 0 .bot) (.downskill [0] 0 (.neg (.know 0 .bot))))
    rw [models_and]; constructor
    · rw [emptyOneWorld_know_bot_iff]; simp [hC]
    · change ¬ Models ((emptyOneWorldModel.toWeightedModel.withCap
        (updUnion emptyOneWorldModel.toWeightedModel.C 0 {0})).withUpdDiff 0 {s | s ∈ [0]})
        ⟨0, Nat.zero_lt_succ _⟩ (.know 0 .bot)
      rw [withCap_withUpdDiff, emptyOneWorld_know_bot_iff]; simp [updDiff_def, hC]
  · simp only [Formula.diaPlus_def, FinSkillModels, not_forall, not_not]
    rintro ⟨S, hS, hmod⟩
    simp only [Formula.and_def, FinSkillModels, not_imp, not_not] at hmod
    rcases hmod with ⟨hK, hdown⟩
    have hne : updUnion emptyOneWorldModel.toWeightedModel.C 0 S 0 ≠ ∅ := fun h0 =>
      (finSkillModels_bot [1] emptyOneWorldModel _ ⟨0, Nat.zero_lt_succ _⟩).mp
        (hK ⟨0, Nat.zero_lt_succ _⟩ (by simp [h0]))
    simp only [updUnion_def, ↓reduceIte, emptyOneWorldModel_cap, Set.empty_union] at hne
    obtain ⟨s, hs⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hs1 : s = 1 := by simpa using hS hs
    subst hs1; apply hdown; intro u hu
    rw [emptyOneWorldModel_world_eq u, emptyOneWorldModel_edge] at hu
    have h1 : (1 : ℕ) ∈
        updDiff (updUnion emptyOneWorldModel.toWeightedModel.C 0 S) 0 {s | s ∈ [0]} 0 := by
      simp [updDiff_def, updUnion_def, hs]
    exact False.elim (hu h1)

/-- **Witness 2 (Algorithm 3 fails on `L_{F\boxplus}` with 1 fresh skill)**: On `M₀ = ({0},∅,∅,∅)`,
the `L_{F\boxplus}` formula `♢⁺_0 ♢⁺_1 (K_0 ⊥ ∧ K_1 ⊥ ∧ ¬F_{\{0,1\}} ⊥)` holds in genuine
semantics (`S₀ = {0}, S₁ = {1}`), yet fails whenever quantifiers are restricted to any finite
skill list `U` of length `≤ 1`. -/
theorem alg3_counterexample_L_F_boxPlus :
    let φ : Formula :=
      Formula.diaPlus 0 (Formula.diaPlus 1
        (Formula.and (.know 0 .bot) (Formula.and (.know 1 .bot) (.neg (.field (0, [1]) .bot)))))
    Models emptyOneWorldModel.toWeightedModel ⟨0, Nat.zero_lt_succ _⟩ φ ∧
    ∀ U : List ℕ, U.length ≤ 1 →
      ¬ FinSkillModels U emptyOneWorldModel emptyOneWorldModel.toWeightedModel.C
          ⟨0, Nat.zero_lt_succ _⟩ φ := by
  dsimp only
  constructor
  · rw [models_diaPlus]; refine ⟨{0}, ?_⟩
    rw [models_diaPlus]; refine ⟨{1}, ?_⟩
    change Models (emptyOneWorldModel.toWeightedModel.withCap
      (updUnion (updUnion emptyOneWorldModel.toWeightedModel.C 0 {0}) 1 {1}))
      ⟨0, Nat.zero_lt_succ _⟩
      (Formula.and (.know 0 .bot) (Formula.and (.know 1 .bot) (.neg (.field (0, [1]) .bot))))
    rw [models_and, models_and, Models_neg, emptyOneWorld_know_bot_iff, emptyOneWorld_know_bot_iff,
      emptyOneWorld_field2_bot_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [updUnion_def, emptyOneWorldModel, FinModel.capSkills_def]
    · simp [updUnion_def, emptyOneWorldModel, FinModel.capSkills_def]
    · rintro ⟨s, hs0, hs1⟩
      simp [updUnion_def, emptyOneWorldModel, FinModel.capSkills_def] at hs0 hs1
      omega
  · intro U hU
    simp only [Formula.diaPlus_def, FinSkillModels, not_forall, not_not]
    rintro ⟨S₀, hS₀, S₁, hS₁, hmod⟩
    simp only [Formula.and_def, FinSkillModels, not_imp, not_not] at hmod
    rcases hmod with ⟨hK0, hK1, hnotF⟩
    have h0ne : S₀ ≠ ∅ := by
      intro h0
      exact (finSkillModels_bot U emptyOneWorldModel _ ⟨0, Nat.zero_lt_succ _⟩).mp
        (hK0 ⟨0, Nat.zero_lt_succ _⟩
          (by simp [updUnion_def, emptyOneWorldModel, FinModel.capSkills_def, h0]))
    have h1ne : S₁ ≠ ∅ := by
      intro h1
      exact (finSkillModels_bot U emptyOneWorldModel _ ⟨0, Nat.zero_lt_succ _⟩).mp
        (hK1 ⟨0, Nat.zero_lt_succ _⟩
          (by simp [updUnion_def, emptyOneWorldModel, FinModel.capSkills_def, h1]))
    obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr h0ne
    obtain ⟨s₁, hs₁⟩ := Set.nonempty_iff_ne_empty.mpr h1ne
    have hs₀U : s₀ ∈ U := hS₀ hs₀
    have hs₁U : s₁ ∈ U := hS₁ hs₁
    have hseq : s₀ = s₁ := by
      cases U with
      | nil => simp at hs₀U
      | cons x xs =>
        cases xs with
        | nil => simp at hs₀U hs₁U; omega
        | cons _ _ => simp at hU
    subst hseq
    apply hnotF
    intro u hu
    rw [emptyOneWorldModel_world_eq u, emptyOneWorldModel_edge] at hu
    have hmem : s₀ ∈ (emptyOneWorldModel.toWeightedModel.withCap
        (updUnion (updUnion emptyOneWorldModel.toWeightedModel.C 0 S₀) 1 S₁)).groupInterCap
        (0, [1]) := by
      intro a ha
      simp only [AgentGroup.toList_def, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;>
        simp [updUnion_def, hs₀, hs₁]
    exact False.elim (hu hmem)

/-- First-order formulas over the atomic Boolean algebra `(\wp(ℕ), ⊆)`. -/
inductive BAFormula where
  | subset (x y : ℕ)
  | neg (φ : BAFormula)
  | imp (φ ψ : BAFormula)
  | forallSet (x : ℕ) (φ : BAFormula)
  deriving DecidableEq, Repr

/-- Standard first-order satisfaction in `(\wp(ℕ), ⊆)` under assignment `ρ : ℕ → Set ℕ`. -/
@[expose] def BAFormula.eval (ρ : ℕ → Set ℕ) : BAFormula → Prop
  | .subset x y => ρ x ⊆ ρ y
  | .neg φ => ¬ φ.eval ρ
  | .imp φ ψ => φ.eval ρ → ψ.eval ρ
  | .forallSet x φ => ∀ S : Set ℕ, φ.eval (updAssign ρ x S)

/-- Linear-size translation of `Th(\wp(ℕ), ⊆)` into `L_{F\Box}` using auxiliary agent `aux`
strictly above all variables occurring in `φ`:
`x ⊆ y` translates to `□_{aux} (F_{\{aux, x\}} ⊥ → F_{\{aux, y\}} ⊥)`. -/
@[expose] def baToBoxReskill (aux : ℕ) : BAFormula → Formula
  | .subset x y => .boxReskill aux (.imp (.field (aux, [x]) .bot) (.field (aux, [y]) .bot))
  | .neg φ => .neg (baToBoxReskill aux φ)
  | .imp φ ψ => .imp (baToBoxReskill aux φ) (baToBoxReskill aux ψ)
  | .forallSet x φ => .boxReskill x (baToBoxReskill aux φ)

/-- Maximum variable index occurring in a `BAFormula`. -/
@[expose] def BAFormula.maxVar : BAFormula → ℕ
  | .subset x y => max x y
  | .neg φ => φ.maxVar
  | .imp φ ψ => max φ.maxVar ψ.maxVar
  | .forallSet x φ => max x φ.maxVar

/-- **Witness 3 (`Th(\wp(ℕ), ⊆)` faithfully interprets into `ModelChecking L_{F\Box}`)**:
On the fixed 1-world empty model `M₀`, every first-order sentence of `(\wp(ℕ), ⊆)` translates
linearly into an equivalent `L_{F\Box}` formula. (By Kozen 1980, `Th(\wp(ℕ), ⊆)` is
`STA(*, 2^{O(n)}, O(n))`-complete and in particular `NEXP`-hard under poly-time reductions.) -/
theorem baToBoxReskill_models_iff (φ : BAFormula) (aux : ℕ) (haux : φ.maxVar < aux)
    (ρ : ℕ → Set ℕ) :
    φ.eval ρ ↔
      Models (emptyOneWorldModel.toWeightedModel.withCap ρ) ⟨0, Nat.zero_lt_succ _⟩
        (baToBoxReskill aux φ) := by
  induction φ generalizing ρ with
  | subset x y =>
    have hx : x ≠ aux := by simp only [BAFormula.maxVar] at haux; omega
    have hy : y ≠ aux := by simp only [BAFormula.maxVar] at haux; omega
    simp only [BAFormula.eval, baToBoxReskill, Models_boxReskill, Models_imp, withCap_withUpdAssign]
    have hstep : ∀ S : Set ℕ,
        (Models (emptyOneWorldModel.toWeightedModel.withCap (updAssign ρ aux S))
          ⟨0, Nat.zero_lt_succ _⟩ (.field (aux, [x]) .bot) →
         Models (emptyOneWorldModel.toWeightedModel.withCap (updAssign ρ aux S))
          ⟨0, Nat.zero_lt_succ _⟩ (.field (aux, [y]) .bot)) ↔
        ((S ∩ ρ x).Nonempty → (S ∩ ρ y).Nonempty) := by
      intro S; rw [emptyOneWorld_field2_bot_iff, emptyOneWorld_field2_bot_iff]
      simp [updAssign_def, hx, hy]
    refine (?_ : ρ x ⊆ ρ y ↔ ∀ S : Set ℕ, (S ∩ ρ x).Nonempty → (S ∩ ρ y).Nonempty).trans
      (forall_congr' fun S => (hstep S).symm)
    refine ⟨fun hsub S ⟨s, hsS, hsx⟩ => ⟨s, hsS, hsub hsx⟩, fun h s hsx => ?_⟩
    rcases h {s} ⟨s, rfl, hsx⟩ with ⟨t, ht, hty⟩
    exact (Set.mem_singleton_iff.mp ht) ▸ hty
  | neg ψ ih => exact not_congr (ih haux ρ)
  | imp ψ χ ih₁ ih₂ =>
    simp only [BAFormula.maxVar, max_lt_iff] at haux; exact imp_congr (ih₁ haux.1 ρ) (ih₂ haux.2 ρ)
  | forallSet x ψ ih =>
    simp only [BAFormula.maxVar, max_lt_iff] at haux
    simp only [BAFormula.eval, baToBoxReskill, Models_boxReskill, withCap_withUpdAssign]
    exact forall_congr' fun S => ih haux.2 (updAssign ρ x S)

end FieldQuantifierWitnesses
end Papers.arxiv_2504_01733
