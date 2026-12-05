module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenji Saotome, Koji Nakazawa,
   "Admissibility of Substitution Rule in Cyclic-Proof Systems", arXiv:2510.14749,
   https://arxiv.org/abs/2510.14749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14749.LiftBase

/-!
# Single-Depth Lifting Step Construction (Lemma 5, Part 1)

This module constructs the lifted infinitary proof `stepInfProof` at depth `d + 1` from a
`LiftedState P d` (the core tree transformation in the proof of Lemma 5, `lemm: promega to prd`,
`main.tex:698-782`) of Kenji Saotome and Koji Nakazawa, *Admissibility of Substitution Rule in
Cyclic-Proof Systems* (`arXiv:2510.14749`).

## Main definitions

* `IsRewritten`: depth-`d` addresses that begin with a `(Subst)` rule and are lifted.
* `RewriteData` / `getRewriteData`: bundled substitution-application witness at a depth-`d` node.
* `stepPreProof` / `stepInfProof`: lifted infinitary pre-proof and proof at depth `d + 1`.

## Main results

* `rewriteData_θs_psc`: each lifted premise substitution belongs to `PSClosure Θ(P) FV(P)`.
* `stepPreProof_gtc`: preservation of the global trace condition under depth-`d` lifting.
-/

public section

namespace Papers.arxiv_2510_14749

open FirstOrder FirstOrder.Language

universe u v w

section LiftStepCore

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}
variable {P : CyclicProof S} {d : ℕ}

/-- A depth-`d` address `pref` is rewritten at step `d → d + 1` iff valid and using `(Subst)`. -/
@[expose]
def IsRewritten (st : LiftedState P d) (pref : List ℕ) : Prop :=
  pref.length = d ∧ ∃ hpref : st.inf.pre.valid pref,
    (S.asSubst (st.inf.pre.rule pref hpref)).isSome

theorem not_isSubstPremise_of_len_eq (st : LiftedState P d) (pref : List ℕ)
    (hlen : pref.length = d) : ¬ st.inf.pre.IsSubstPremise pref := by
  rw [InfPreProof.isSubstPremise_iff]
  rintro ⟨q, hq, i, heq, hsome⟩
  have hqlen : q.length < d := by
    have : pref.length = q.length + 1 := by simp [heq]
    omega
  have hns := (InfPreProof.noSubstBelow_iff _ _).mp st.no_subst q hq hqlen
  rw [hns] at hsome; simp at hsome

theorem isRewritten_take_lt_false (st : LiftedState P d) {q : List ℕ} (h : q.length < d) :
    ¬ IsRewritten st (q.take d) := by
  intro hrw; have := hrw.1; rw [List.length_take] at this; omega

/-- Bundled substitution-application witness at a rewritten depth-`d` address `pref`. -/
structure RewriteData (st : LiftedState P d) (pref : List ℕ)
    (hpref : st.inf.pre.valid pref) where
  /-- Maximal consecutive `(Subst)` chain starting at `pref`. -/
  chI : InfSubstChain st.inf.pre pref hpref
  /-- The chain has positive length since `pref` uses `(Subst)`. -/
  chI_pos : 0 < chI.len
  /-- Lifted non-`(Subst)` rule placed at `pref`. -/
  rNew : S.Rule
  /-- Per-premise substitutions pushed to depth `d + 1`. -/
  θs : Fin (st.inf.pre.arity (pref ++ List.replicate chI.len 0)
    (chI.valid_at chI.len (le_refl _))) → Subst L Var
  /-- `rNew` has the same rule kind as the original non-`(Subst)` rule at `top`. -/
  kind_eq : S.ruleKind rNew = S.ruleKind (st.inf.pre.rule (pref ++ List.replicate chI.len 0)
    (chI.valid_at chI.len (le_refl _)))
  /-- `rNew` is not a `(Subst)` rule. -/
  non_subst : S.asSubst rNew = none
  /-- Validity of the lifted rule instance. -/
  valid_new : S.ValidRule rNew
    (S.substSeq (st.inf.pre.seq (pref ++ List.replicate chI.len 0)
      (chI.valid_at chI.len (le_refl _))) chI.chainSubst)
    (fun i => S.substSeq (st.inf.pre.prems (pref ++ List.replicate chI.len 0)
      (chI.valid_at chI.len (le_refl _)) i) (θs i))
  /-- Each `θs i` lies in the local `PSClosure`. -/
  θs_psc : ∀ i, PSClosure {chI.chainSubst}
    (S.fv (st.inf.pre.prems (pref ++ List.replicate chI.len 0)
      (chI.valid_at chI.len (le_refl _)) i) ∪
     S.fv (st.inf.pre.seq (pref ++ List.replicate chI.len 0) (chI.valid_at chI.len (le_refl _))))
    (θs i)
  /-- Free-variable containment for lifted premises. -/
  θs_fv : ∀ i,
    S.fv (S.substSeq (st.inf.pre.prems (pref ++ List.replicate chI.len 0)
      (chI.valid_at chI.len (le_refl _)) i) (θs i)) ⊆
    S.fv (S.substSeq (st.inf.pre.seq (pref ++ List.replicate chI.len 0)
      (chI.valid_at chI.len (le_refl _))) chI.chainSubst) ∪
    S.fv (st.inf.pre.prems (pref ++ List.replicate chI.len 0)
      (chI.valid_at chI.len (le_refl _)) i) ∪
    S.fv (st.inf.pre.seq (pref ++ List.replicate chI.len 0) (chI.valid_at chI.len (le_refl _)))
  /-- Trace-step preservation under the lifted rule. -/
  trace_pres : ∀ i a b prog,
    S.TraceStep (st.inf.pre.rule (pref ++ List.replicate chI.len 0)
      (chI.valid_at chI.len (le_refl _)))
      (st.inf.pre.seq (pref ++ List.replicate chI.len 0) (chI.valid_at chI.len (le_refl _)))
      (st.inf.pre.prems (pref ++ List.replicate chI.len 0) (chI.valid_at chI.len (le_refl _)))
      i a b prog →
    S.TraceStep rNew
      (S.substSeq (st.inf.pre.seq (pref ++ List.replicate chI.len 0)
        (chI.valid_at chI.len (le_refl _))) chI.chainSubst)
      (fun j => S.substSeq (st.inf.pre.prems (pref ++ List.replicate chI.len 0)
        (chI.valid_at chI.len (le_refl _)) j) (θs j))
      i (S.substAtom a chI.chainSubst) (S.substAtom b (θs i)) prog

/-- Choose `RewriteData` at a rewritten depth-`d` address via `SatisfiesSubstApp`. -/
@[expose]
noncomputable def getRewriteData (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (pref : List ℕ) (hrw : IsRewritten st pref) :
    RewriteData st pref hrw.2.1 :=
  let hpref := hrw.2.1
  let chI := st.inf.getInfSubstChain pref hpref
  have hpos : 0 < chI.len := by
    by_contra h0
    have hlen0 : chI.len = 0 := by omega
    have hns := chI.end_non_subst
    simp only [hlen0, List.replicate_zero, List.append_nil] at hns
    have hsome := hrw.2.2; rw [hns] at hsome; simp at hsome
  let top := pref ++ List.replicate chI.len 0
  let htop := chI.valid_at chI.len (le_refl _)
  have hθ_psc : PSClosure P.pre.prsubst P.pre.fv chI.chainSubst :=
    chI.chainSubst_psClosure st.subst_sub hpos
  have hθ_at : chI.chainSubst.IsAtomic :=
    psClosure_isAtomic ((CyclicPreProof.allSubstAtomic_iff _).mp hAt) hθ_psc
  have hrv : S.ValidRule (st.inf.pre.rule top htop) (st.inf.pre.seq top htop)
      (st.inf.pre.prems top htop) := by
    have hpeq : st.inf.pre.prems top htop =
        fun i => st.inf.pre.seq (top ++ [i.val])
          ((st.inf.pre.valid_child top htop i.val).2 i.isLt) :=
      funext (InfPreProof.prems_apply st.inf.pre top htop)
    rw [hpeq]
    exact st.inf.pre.rule_valid top htop
  have hex := (CyclicSystem.satisfiesSubstApp_iff S).mp hSA
    (st.inf.pre.rule top htop) (st.inf.pre.seq top htop)
    (st.inf.pre.arity top htop) (st.inf.pre.prems top htop)
    chI.end_non_subst hrv chI.chainSubst hθ_at
  let rNew := Classical.choose hex
  have hr1 := Classical.choose_spec hex
  let θs := Classical.choose hr1
  have hr2 := Classical.choose_spec hr1
  { chI := chI, chI_pos := hpos, rNew := rNew, θs := θs
    kind_eq := hr2.1, non_subst := hr2.2.1, valid_new := hr2.2.2.1
    θs_psc := hr2.2.2.2.1, θs_fv := hr2.2.2.2.2.1, trace_pres := hr2.2.2.2.2.2 }

theorem rewriteData_θs_psc (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (pref : List ℕ) (hrw : IsRewritten st pref)
    (i : Fin (st.inf.pre.arity
      (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0)
      ((getRewriteData hSA hAt st pref hrw).chI.valid_at _ (le_refl _)))) :
    PSClosure P.pre.prsubst P.pre.fv ((getRewriteData hSA hAt st pref hrw).θs i) := by
  let rd := getRewriteData hSA hAt st pref hrw
  have hch_psc := rd.chI.chainSubst_psClosure st.subst_sub rd.chI_pos
  refine psClosure_idem ?_ ?_ (rd.θs_psc i)
  · intro θ hθ; rw [Set.mem_singleton_iff] at hθ; rwa [hθ]
  · intro x hx
    rcases Finset.mem_union.mp hx with h₁ | h₂
    · rw [InfPreProof.prems_apply] at h₁
      exact st.fv_sub _ _ h₁
    · exact st.fv_sub _ _ h₂

/-- Validity predicate for the lifted infinitary pre-proof at depth `d + 1`. -/
@[expose]
def stepValid (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) : Prop := by
  classical
  exact if hrw : IsRewritten st (q.take d) then
    let rd := getRewriteData hSA hAt st (q.take d) hrw
    let top := q.take d ++ List.replicate rd.chI.len 0
    let htop := rd.chI.valid_at rd.chI.len (le_refl _)
    match q.drop d with
    | [] => True
    | [j] => j < st.inf.pre.arity top htop
    | j :: 0 :: rest => j < st.inf.pre.arity top htop ∧ st.inf.pre.valid (top ++ [j] ++ rest)
    | _ :: (_ + 1) :: _ => False
  else
    st.inf.pre.valid q

theorem stepValid_of_not_rewritten (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q : List ℕ} (hrw : ¬ IsRewritten st (q.take d)) :
    stepValid hSA hAt st q ↔ st.inf.pre.valid q := by
  unfold stepValid; simp only [hrw, ↓reduceDIte]

theorem stepValid_rewritten_nil (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (htk : q.take d = pref)
    (hrw : IsRewritten st pref) (hdrop : q.drop d = []) :
    stepValid hSA hAt st q ↔ True := by
  subst htk; unfold stepValid; simp only [hrw, ↓reduceDIte, hdrop]

theorem stepValid_rewritten_one (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (htk : q.take d = pref)
    (hrw : IsRewritten st pref) {j : ℕ} (hdrop : q.drop d = [j]) :
    stepValid hSA hAt st q ↔
      j < st.inf.pre.arity
        (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0)
        ((getRewriteData hSA hAt st pref hrw).chI.valid_at _ (le_refl _)) := by
  subst htk; unfold stepValid; simp only [hrw, ↓reduceDIte, hdrop]

theorem stepValid_rewritten_two (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (htk : q.take d = pref)
    (hrw : IsRewritten st pref) {j : ℕ} {rest : List ℕ} (hdrop : q.drop d = j :: 0 :: rest) :
    stepValid hSA hAt st q ↔
      j < st.inf.pre.arity
        (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0)
        ((getRewriteData hSA hAt st pref hrw).chI.valid_at _ (le_refl _)) ∧
      st.inf.pre.valid
        (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0 ++ [j] ++ rest) := by
  subst htk; unfold stepValid; simp only [hrw, ↓reduceDIte, hdrop]

theorem stepValid_rewritten_bad (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (htk : q.take d = pref)
    (hrw : IsRewritten st pref) {j c : ℕ} {rest : List ℕ}
    (hdrop : q.drop d = j :: (c + 1) :: rest) :
    ¬ stepValid hSA hAt st q := by
  subst htk; unfold stepValid; simp only [hrw, ↓reduceDIte, hdrop, not_false_eq_true]

/-- Sequent labeling for the lifted infinitary pre-proof at depth `d + 1`. -/
noncomputable def stepSeq (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) (hq : stepValid hSA hAt st q) : S.Seq := by
  classical
  exact if hrw : IsRewritten st (q.take d) then
    let rd := getRewriteData hSA hAt st (q.take d) hrw
    let top := q.take d ++ List.replicate rd.chI.len 0
    let htop := rd.chI.valid_at rd.chI.len (le_refl _)
    match hdrop : q.drop d with
    | [] => st.inf.pre.seq (q.take d) hrw.2.1
    | [j] =>
      have hj : j < st.inf.pre.arity top htop :=
        (stepValid_rewritten_one hSA hAt st rfl hrw hdrop).mp hq
      S.substSeq (st.inf.pre.prems top htop ⟨j, hj⟩) (rd.θs ⟨j, hj⟩)
    | j :: 0 :: rest =>
      have hv : st.inf.pre.valid (top ++ [j] ++ rest) :=
        ((stepValid_rewritten_two hSA hAt st rfl hrw hdrop).mp hq).2
      st.inf.pre.seq (top ++ [j] ++ rest) hv
    | _ :: (_ + 1) :: _ => False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
  else
    st.inf.pre.seq q ((stepValid_of_not_rewritten hSA hAt st hrw).mp hq)

theorem stepSeq_of_not_rewritten (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q : List ℕ} (hq : stepValid hSA hAt st q)
    (hrw : ¬ IsRewritten st (q.take d)) :
    stepSeq hSA hAt st q hq =
      st.inf.pre.seq q ((stepValid_of_not_rewritten hSA hAt st hrw).mp hq) := by
  unfold stepSeq; simp only [hrw, ↓reduceDIte]

theorem stepSeq_rewritten_nil (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) (hdrop : q.drop d = []) :
    stepSeq hSA hAt st q hq = st.inf.pre.seq pref hrw.2.1 := by
  subst htk; unfold stepSeq; simp only [hrw, ↓reduceDIte]
  split
  · rfl
  · exfalso; simp_all
  · exfalso; simp_all
  · exfalso; simp_all

theorem stepSeq_rewritten_one (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) {j : ℕ} (hdrop : q.drop d = [j]) :
    stepSeq hSA hAt st q hq =
      S.substSeq
        (st.inf.pre.prems
          (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0)
          ((getRewriteData hSA hAt st pref hrw).chI.valid_at _ (le_refl _))
          ⟨j, (stepValid_rewritten_one hSA hAt st htk hrw hdrop).mp hq⟩)
        ((getRewriteData hSA hAt st pref hrw).θs
          ⟨j, (stepValid_rewritten_one hSA hAt st htk hrw hdrop).mp hq⟩) := by
  subst htk; unfold stepSeq; simp only [hrw, ↓reduceDIte]
  split
  · exfalso; simp_all
  · next j' h' =>
    have hj : j' = j := by rw [hdrop] at h'; exact (List.cons.inj h').1.symm
    subst hj; rfl
  · exfalso; simp_all
  · exfalso; simp_all

theorem stepSeq_rewritten_two (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) {j : ℕ} {rest : List ℕ}
    (hdrop : q.drop d = j :: 0 :: rest) :
    stepSeq hSA hAt st q hq =
      st.inf.pre.seq
        (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0 ++ [j] ++ rest)
        ((stepValid_rewritten_two hSA hAt st htk hrw hdrop).mp hq).2 := by
  subst htk; unfold stepSeq; simp only [hrw, ↓reduceDIte]
  split
  · exfalso; simp_all
  · exfalso; simp_all
  · next j' rest' h' =>
    rw [hdrop] at h'
    have hj : j' = j := (List.cons.inj h').1.symm
    have hr : rest' = rest := (List.cons.inj (List.cons.inj h').2).2.symm
    subst hj hr; rfl
  · exfalso; simp_all

/-- Inference-rule labeling for the lifted infinitary pre-proof at depth `d + 1`. -/
noncomputable def stepRule (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) (hq : stepValid hSA hAt st q) : S.Rule := by
  classical
  exact if hrw : IsRewritten st (q.take d) then
    let rd := getRewriteData hSA hAt st (q.take d) hrw
    let top := q.take d ++ List.replicate rd.chI.len 0
    let htop := rd.chI.valid_at rd.chI.len (le_refl _)
    match hdrop : q.drop d with
    | [] => rd.rNew
    | [j] =>
      have hj : j < st.inf.pre.arity top htop :=
        (stepValid_rewritten_one hSA hAt st rfl hrw hdrop).mp hq
      S.mkSubst (rd.θs ⟨j, hj⟩)
    | j :: 0 :: rest =>
      have hv : st.inf.pre.valid (top ++ [j] ++ rest) :=
        ((stepValid_rewritten_two hSA hAt st rfl hrw hdrop).mp hq).2
      st.inf.pre.rule (top ++ [j] ++ rest) hv
    | _ :: (_ + 1) :: _ => False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
  else
    st.inf.pre.rule q ((stepValid_of_not_rewritten hSA hAt st hrw).mp hq)

theorem stepRule_of_not_rewritten (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q : List ℕ} (hq : stepValid hSA hAt st q)
    (hrw : ¬ IsRewritten st (q.take d)) :
    stepRule hSA hAt st q hq =
      st.inf.pre.rule q ((stepValid_of_not_rewritten hSA hAt st hrw).mp hq) := by
  unfold stepRule; simp only [hrw, ↓reduceDIte]

theorem stepRule_rewritten_nil (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) (hdrop : q.drop d = []) :
    stepRule hSA hAt st q hq = (getRewriteData hSA hAt st pref hrw).rNew := by
  subst htk; unfold stepRule; simp only [hrw, ↓reduceDIte]
  split
  · rfl
  · exfalso; simp_all
  · exfalso; simp_all
  · exfalso; simp_all

theorem stepRule_rewritten_one (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) {j : ℕ} (hdrop : q.drop d = [j]) :
    stepRule hSA hAt st q hq =
      S.mkSubst ((getRewriteData hSA hAt st pref hrw).θs
        ⟨j, (stepValid_rewritten_one hSA hAt st htk hrw hdrop).mp hq⟩) := by
  subst htk; unfold stepRule; simp only [hrw, ↓reduceDIte]
  split
  · exfalso; simp_all
  · next j' h' =>
    have hj : j' = j := by rw [hdrop] at h'; exact (List.cons.inj h').1.symm
    subst hj; rfl
  · exfalso; simp_all
  · exfalso; simp_all

theorem stepRule_rewritten_two (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) {j : ℕ} {rest : List ℕ}
    (hdrop : q.drop d = j :: 0 :: rest) :
    stepRule hSA hAt st q hq =
      st.inf.pre.rule
        (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0 ++ [j] ++ rest)
        ((stepValid_rewritten_two hSA hAt st htk hrw hdrop).mp hq).2 := by
  subst htk; unfold stepRule; simp only [hrw, ↓reduceDIte]
  split
  · exfalso; simp_all
  · exfalso; simp_all
  · next j' rest' h' =>
    rw [hdrop] at h'
    have hj : j' = j := (List.cons.inj h').1.symm
    have hr : rest' = rest := (List.cons.inj (List.cons.inj h').2).2.symm
    subst hj hr; rfl
  · exfalso; simp_all

/-- Arity labeling for the lifted infinitary pre-proof at depth `d + 1`. -/
noncomputable def stepArity (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) (hq : stepValid hSA hAt st q) : ℕ := by
  classical
  exact if hrw : IsRewritten st (q.take d) then
    let rd := getRewriteData hSA hAt st (q.take d) hrw
    let top := q.take d ++ List.replicate rd.chI.len 0
    let htop := rd.chI.valid_at rd.chI.len (le_refl _)
    match hdrop : q.drop d with
    | [] => st.inf.pre.arity top htop
    | [_] => 1
    | j :: 0 :: rest =>
      have hv : st.inf.pre.valid (top ++ [j] ++ rest) :=
        ((stepValid_rewritten_two hSA hAt st rfl hrw hdrop).mp hq).2
      st.inf.pre.arity (top ++ [j] ++ rest) hv
    | _ :: (_ + 1) :: _ => False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
  else
    st.inf.pre.arity q ((stepValid_of_not_rewritten hSA hAt st hrw).mp hq)

theorem stepArity_of_not_rewritten (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q : List ℕ} (hq : stepValid hSA hAt st q)
    (hrw : ¬ IsRewritten st (q.take d)) :
    stepArity hSA hAt st q hq =
      st.inf.pre.arity q ((stepValid_of_not_rewritten hSA hAt st hrw).mp hq) := by
  unfold stepArity; simp only [hrw, ↓reduceDIte]

theorem stepArity_rewritten_nil (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) (hdrop : q.drop d = []) :
    stepArity hSA hAt st q hq =
      st.inf.pre.arity
        (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0)
        ((getRewriteData hSA hAt st pref hrw).chI.valid_at _ (le_refl _)) := by
  subst htk; unfold stepArity; simp only [hrw, ↓reduceDIte]
  split
  · rfl
  · exfalso; simp_all
  · exfalso; simp_all
  · exfalso; simp_all

theorem stepArity_rewritten_one (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) {j : ℕ} (hdrop : q.drop d = [j]) :
    stepArity hSA hAt st q hq = 1 := by
  subst htk; unfold stepArity; simp only [hrw, ↓reduceDIte]
  split
  · exfalso; simp_all
  · rfl
  · exfalso; simp_all
  · exfalso; simp_all

theorem stepArity_rewritten_two (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) {j : ℕ} {rest : List ℕ}
    (hdrop : q.drop d = j :: 0 :: rest) :
    stepArity hSA hAt st q hq =
      st.inf.pre.arity
        (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0 ++ [j] ++ rest)
        ((stepValid_rewritten_two hSA hAt st htk hrw hdrop).mp hq).2 := by
  subst htk; unfold stepArity; simp only [hrw, ↓reduceDIte]
  split
  · exfalso; simp_all
  · exfalso; simp_all
  · next j' rest' h' =>
    rw [hdrop] at h'
    have hj : j' = j := (List.cons.inj h').1.symm
    have hr : rest' = rest := (List.cons.inj (List.cons.inj h').2).2.symm
    subst hj hr; rfl
  · exfalso; simp_all

private theorem validRule_cast {n₁ n₂ : ℕ} (hn : n₁ = n₂) {r₁ r₂ : S.Rule} (hr : r₁ = r₂)
    {e₁ e₂ : S.Seq} (he : e₁ = e₂) {p₁ : Fin n₁ → S.Seq} {p₂ : Fin n₂ → S.Seq}
    (hp : ∀ i, p₁ i = p₂ (Fin.cast hn i)) (h : S.ValidRule r₂ e₂ p₂) :
    S.ValidRule r₁ e₁ p₁ := by
  subst hn hr he
  have : p₁ = p₂ := funext hp
  subst this
  exact h

/-- Build the lifted infinitary pre-proof at depth `d + 1` from `st : LiftedState P d`. -/
@[expose]
noncomputable def stepPreProof (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) : InfPreProof S where
  valid := stepValid hSA hAt st
  valid_root := by
    by_cases hrw : IsRewritten st (([] : List ℕ).take d)
    · exact (stepValid_rewritten_nil hSA hAt st rfl hrw List.drop_nil).mpr trivial
    · exact (stepValid_of_not_rewritten hSA hAt st hrw).mpr st.inf.pre.valid_root
  valid_parent q i h := by
    by_cases hlen : d ≤ q.length
    · have htk : (q ++ [i]).take d = q.take d := List.take_append_of_le_length hlen
      by_cases hrw : IsRewritten st (q.take d)
      · cases hdrop : q.drop d with
        | nil => exact (stepValid_rewritten_nil hSA hAt st rfl hrw hdrop).mpr trivial
        | cons j rest =>
          cases rest with
          | nil =>
            have hdrop' : (q ++ [i]).drop d = [j, i] := by
              rw [List.drop_append_of_le_length hlen, hdrop]; rfl
            cases i with
            | zero =>
              have h2 := (stepValid_rewritten_two hSA hAt st htk hrw hdrop').mp h
              exact (stepValid_rewritten_one hSA hAt st rfl hrw hdrop).mpr h2.1
            | succ c => exact False.elim (stepValid_rewritten_bad hSA hAt st htk hrw hdrop' h)
          | cons c rest' =>
            cases c with
            | zero =>
              have hdrop' : (q ++ [i]).drop d = j :: 0 :: (rest' ++ [i]) := by
                rw [List.drop_append_of_le_length hlen, hdrop]; rfl
              have h2 := (stepValid_rewritten_two hSA hAt st htk hrw hdrop').mp h
              have hv_par : st.inf.pre.valid
                  ((q.take d ++ List.replicate
                    (getRewriteData hSA hAt st (q.take d) hrw).chI.len 0 ++ [j] ++ rest') ++
                    [i]) := by
                simpa [List.append_assoc] using h2.2
              exact (stepValid_rewritten_two hSA hAt st rfl hrw hdrop).mpr
                ⟨h2.1, st.inf.pre.valid_parent _ i hv_par⟩
            | succ c =>
              have hdrop' : (q ++ [i]).drop d = j :: (c + 1) :: (rest' ++ [i]) := by
                rw [List.drop_append_of_le_length hlen, hdrop]; rfl
              exact False.elim (stepValid_rewritten_bad hSA hAt st htk hrw hdrop' h)
      · have hrw' : ¬ IsRewritten st ((q ++ [i]).take d) := by rwa [htk]
        exact (stepValid_of_not_rewritten hSA hAt st hrw).mpr
          (st.inf.pre.valid_parent q i ((stepValid_of_not_rewritten hSA hAt st hrw').mp h))
    · have hnot_q := isRewritten_take_lt_false st (by omega : q.length < d)
      rw [stepValid_of_not_rewritten hSA hAt st hnot_q]
      by_cases hqi : (q ++ [i]).length = d
      · by_cases hrw : IsRewritten st ((q ++ [i]).take d)
        · have htake : (q ++ [i]).take d = q ++ [i] := List.take_of_length_le hqi.le
          exact st.inf.pre.valid_parent q i (htake ▸ hrw.2.1)
        · exact st.inf.pre.valid_parent q i ((stepValid_of_not_rewritten hSA hAt st hrw).mp h)
      · have hnot_qi := isRewritten_take_lt_false st (q := q ++ [i]) (by simp at hqi ⊢; omega)
        exact st.inf.pre.valid_parent q i ((stepValid_of_not_rewritten hSA hAt st hnot_qi).mp h)
  seq := stepSeq hSA hAt st
  rule := stepRule hSA hAt st
  arity := stepArity hSA hAt st
  valid_child q hq i := by
    by_cases hlen : d ≤ q.length
    · have htk : (q ++ [i]).take d = q.take d := List.take_append_of_le_length hlen
      by_cases hrw : IsRewritten st (q.take d)
      · set rd := getRewriteData hSA hAt st (q.take d) hrw
        set top := q.take d ++ List.replicate rd.chI.len 0
        set htop := rd.chI.valid_at rd.chI.len (le_refl _)
        cases hdrop : q.drop d with
        | nil =>
          have hdrop' : (q ++ [i]).drop d = [i] := by
            rw [List.drop_append_of_le_length hlen, hdrop]; rfl
          rw [stepValid_rewritten_one hSA hAt st htk hrw hdrop',
            stepArity_rewritten_nil hSA hAt st hq rfl hrw hdrop]
        | cons j rest =>
          cases rest with
          | nil =>
            have hj : j < st.inf.pre.arity top htop :=
              (stepValid_rewritten_one hSA hAt st rfl hrw hdrop).mp hq
            rw [stepArity_rewritten_one hSA hAt st hq rfl hrw hdrop]
            have hdrop' : (q ++ [i]).drop d = [j, i] := by
              rw [List.drop_append_of_le_length hlen, hdrop]; rfl
            cases i with
            | zero =>
              rw [stepValid_rewritten_two hSA hAt st htk hrw hdrop']
              have hch : st.inf.pre.valid (top ++ [j] ++ []) := by
                simpa using (st.inf.pre.valid_child top htop j).2 hj
              exact ⟨fun _ => Nat.zero_lt_one, fun _ => ⟨hj, hch⟩⟩
            | succ c =>
              have hbad := stepValid_rewritten_bad hSA hAt st htk hrw hdrop'
              simp only [hbad, false_iff, not_lt, Nat.succ_le_succ_iff, Nat.zero_le]
          | cons c rest' =>
            cases c with
            | zero =>
              have h2 := (stepValid_rewritten_two hSA hAt st rfl hrw hdrop).mp hq
              have hdrop' : (q ++ [i]).drop d = j :: 0 :: (rest' ++ [i]) := by
                rw [List.drop_append_of_le_length hlen, hdrop]; rfl
              rw [stepValid_rewritten_two hSA hAt st htk hrw hdrop',
                stepArity_rewritten_two hSA hAt st hq rfl hrw hdrop]
              have hch_iff := st.inf.pre.valid_child (top ++ [j] ++ rest') h2.2 i
              simpa [top, rd, h2.1, List.append_assoc] using hch_iff
            | succ c => exact False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
      · have hrw' : ¬ IsRewritten st ((q ++ [i]).take d) := by rwa [htk]
        rw [stepValid_of_not_rewritten hSA hAt st hrw',
          stepArity_of_not_rewritten hSA hAt st hq hrw]
        exact st.inf.pre.valid_child q _ i
    · have hnot_q := isRewritten_take_lt_false st (by omega : q.length < d)
      rw [stepArity_of_not_rewritten hSA hAt st hq hnot_q]
      have hq_old : st.inf.pre.valid q := (stepValid_of_not_rewritten hSA hAt st hnot_q).mp hq
      by_cases hqi : (q ++ [i]).length = d
      · by_cases hrw : IsRewritten st ((q ++ [i]).take d)
        · have htake : (q ++ [i]).take d = q ++ [i] := List.take_of_length_le hqi.le
          have hdrop : (q ++ [i]).drop d = [] := List.drop_eq_nil_of_le hqi.le
          rw [stepValid_rewritten_nil hSA hAt st rfl hrw hdrop, true_iff]
          exact (st.inf.pre.valid_child q hq_old i).1 (htake ▸ hrw.2.1)
        · rw [stepValid_of_not_rewritten hSA hAt st hrw]
          exact st.inf.pre.valid_child q hq_old i
      · have hnot_qi := isRewritten_take_lt_false st (q := q ++ [i]) (by simp at hqi ⊢; omega)
        rw [stepValid_of_not_rewritten hSA hAt st hnot_qi]
        exact st.inf.pre.valid_child q hq_old i
  rule_valid q hq := by
    by_cases hrw : IsRewritten st (q.take d)
    · have hlen : d ≤ q.length := by have := hrw.1; rw [List.length_take] at this; omega
      set rd := getRewriteData hSA hAt st (q.take d) hrw
      set top := q.take d ++ List.replicate rd.chI.len 0
      set htop := rd.chI.valid_at rd.chI.len (le_refl _)
      cases hdrop : q.drop d with
      | nil =>
        have hrule_q := stepRule_rewritten_nil hSA hAt st hq rfl hrw hdrop
        have hseq_q : stepSeq hSA hAt st q hq =
            S.substSeq (st.inf.pre.seq top htop) rd.chI.chainSubst := by
          rw [stepSeq_rewritten_nil hSA hAt st hq rfl hrw hdrop]; exact rd.chI.seq_eq_chainSubst
        have har_q := stepArity_rewritten_nil hSA hAt st hq rfl hrw hdrop
        refine validRule_cast har_q hrule_q hseq_q (fun i => ?_) rd.valid_new
        have htk : (q ++ [i.val]).take d = q.take d := List.take_append_of_le_length hlen
        have hdr : (q ++ [i.val]).drop d = [i.val] := by
          rw [List.drop_append_of_le_length hlen, hdrop]; rfl
        rw [stepSeq_rewritten_one hSA hAt st _ htk hrw hdr]; rfl
      | cons j rest =>
        cases rest with
        | nil =>
          have hj : j < st.inf.pre.arity top htop :=
            (stepValid_rewritten_one hSA hAt st rfl hrw hdrop).mp hq
          have hrule_q := stepRule_rewritten_one hSA hAt st hq rfl hrw hdrop
          have hseq_q := stepSeq_rewritten_one hSA hAt st hq rfl hrw hdrop
          have har_q := stepArity_rewritten_one hSA hAt st hq rfl hrw hdrop
          rw [hrule_q, S.validRule_subst_iff (S.asSubst_mkSubst _)]
          refine ⟨har_q, ?_⟩
          rw [hseq_q, InfPreProof.prems_apply]
          have htk : (q ++ [0]).take d = q.take d := List.take_append_of_le_length hlen
          have hdr : (q ++ [0]).drop d = [j, 0] := by
            rw [List.drop_append_of_le_length hlen, hdrop]; rfl
          rw [stepSeq_rewritten_two hSA hAt st _ htk hrw hdr]
          simp only [List.append_nil]
        | cons c rest' =>
          cases c with
          | zero =>
            have hv : st.inf.pre.valid (top ++ [j] ++ rest') :=
              ((stepValid_rewritten_two hSA hAt st rfl hrw hdrop).mp hq).2
            have hrule_q := stepRule_rewritten_two hSA hAt st hq rfl hrw hdrop
            have hseq_q := stepSeq_rewritten_two hSA hAt st hq rfl hrw hdrop
            have har_q := stepArity_rewritten_two hSA hAt st hq rfl hrw hdrop
            refine validRule_cast har_q hrule_q hseq_q (fun i => ?_) (st.inf.pre.rule_valid _ hv)
            have htk : (q ++ [i.val]).take d = q.take d := List.take_append_of_le_length hlen
            have hdr : (q ++ [i.val]).drop d = j :: 0 :: (rest' ++ [i.val]) := by
              rw [List.drop_append_of_le_length hlen, hdrop]; rfl
            rw [stepSeq_rewritten_two hSA hAt st _ htk hrw hdr]
            simp only [top, rd, List.append_assoc, Fin.val_cast]
          | succ _ => exact False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
    · have hq_old := (stepValid_of_not_rewritten hSA hAt st hrw).mp hq
      have hrule_q := stepRule_of_not_rewritten hSA hAt st hq hrw
      have hseq_q := stepSeq_of_not_rewritten hSA hAt st hq hrw
      have har_q := stepArity_of_not_rewritten hSA hAt st hq hrw
      refine validRule_cast har_q hrule_q hseq_q (fun i => ?_) (st.inf.pre.rule_valid q hq_old)
      by_cases hlen : d ≤ q.length
      · have htk : (q ++ [i.val]).take d = q.take d := List.take_append_of_le_length hlen
        have hrw' : ¬ IsRewritten st ((q ++ [i.val]).take d) := by rwa [htk]
        rw [stepSeq_of_not_rewritten hSA hAt st _ hrw']; simp only [Fin.val_cast]
      · by_cases hqi : (q ++ [i.val]).length = d
        · by_cases hrw' : IsRewritten st ((q ++ [i.val]).take d)
          · have htk : (q ++ [i.val]).take d = q ++ [i.val] := List.take_of_length_le hqi.le
            have hdr : (q ++ [i.val]).drop d = [] := List.drop_eq_nil_of_le hqi.le
            rw [stepSeq_rewritten_nil hSA hAt st _ htk (htk ▸ hrw') hdr]
            simp only [Fin.val_cast]
          · rw [stepSeq_of_not_rewritten hSA hAt st _ hrw']; simp only [Fin.val_cast]
        · have hnot := isRewritten_take_lt_false st (q := q ++ [i.val]) (by simp at hqi ⊢; omega)
          rw [stepSeq_of_not_rewritten hSA hAt st _ hnot]; simp only [Fin.val_cast]

theorem stepPreProof_gtc (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) : (stepPreProof hSA hAt st).GlobalTraceCondition := by
  rw [InfPreProof.globalTraceCondition_iff]
  intro π
  let m₀ := d + 2
  apply InfPreProof.hasInfProgressingTrace_of_drop _ π m₀
  let π' := π.drop (stepPreProof hSA hAt st) m₀
  have hlen_node : ∀ k, (π.node k).length = (π.node 0).length + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [π.step k, List.length_append, List.length_singleton, ih]; omega
  have hlen_π' : ∀ k, d + 2 ≤ (π'.node k).length := by
    intro k
    rw [InfPreProof.InfPath.drop_node, hlen_node]
    omega
  have htake_eq : ∀ k, (π'.node k).take d = (π'.node 0).take d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [π'.step k, List.take_append_of_le_length (by have := hlen_π' k; omega), ih]
  set pref := (π'.node 0).take d
  by_cases hrw : IsRewritten st pref
  · set rd := getRewriteData hSA hAt st pref hrw
    set top := pref ++ List.replicate rd.chI.len 0
    set htop := rd.chI.valid_at rd.chI.len (le_refl _)
    have hdrop0_len : 2 ≤ ((π'.node 0).drop d).length := by
      rw [List.length_drop]; have := hlen_π' 0; omega
    have hdrop0 : ∃ j₀ rest₀, (π'.node 0).drop d = j₀ :: 0 :: rest₀ ∧
        j₀ < st.inf.pre.arity top htop ∧ st.inf.pre.valid (top ++ [j₀] ++ rest₀) := by
      cases hd0 : (π'.node 0).drop d with
      | nil => simp [hd0] at hdrop0_len
      | cons j₀ rest =>
        cases rest with
        | nil => simp [hd0] at hdrop0_len
        | cons c rest₀ =>
          cases c with
          | zero =>
            have h2 := (stepValid_rewritten_two hSA hAt st rfl hrw hd0).mp (π'.valid 0)
            exact ⟨j₀, rest₀, rfl, h2.1, h2.2⟩
          | succ c =>
            exact False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hd0 (π'.valid 0))
    rcases hdrop0 with ⟨j₀, rest₀, hdrop0_eq, hj₀, hval0⟩
    have hdrop_k : ∀ k, ∃ rest_k, (π'.node k).drop d = j₀ :: 0 :: rest_k ∧
        st.inf.pre.valid (top ++ [j₀] ++ rest_k) := by
      intro k
      induction k with
      | zero => exact ⟨rest₀, hdrop0_eq, hval0⟩
      | succ k ih =>
        rcases ih with ⟨rest_k, hdr_k, _⟩
        have hdr' : (π'.node (k + 1)).drop d = j₀ :: 0 :: (rest_k ++ [π'.dir k]) := by
          rw [π'.step k, List.drop_append_of_le_length (by have := hlen_π' k; omega), hdr_k]; rfl
        have h2 :=
          (stepValid_rewritten_two hSA hAt st (htake_eq (k + 1)) hrw hdr').mp (π'.valid (k + 1))
        exact ⟨rest_k ++ [π'.dir k], hdr', h2.2⟩
    let restFn : ℕ → List ℕ := fun k => Classical.choose (hdrop_k k)
    have hrestFn : ∀ k, (π'.node k).drop d = j₀ :: 0 :: restFn k ∧
        st.inf.pre.valid (top ++ [j₀] ++ restFn k) := fun k => Classical.choose_spec (hdrop_k k)
    have hrest_step : ∀ k, restFn (k + 1) = restFn k ++ [π'.dir k] := by
      intro k
      have h1 := (hrestFn (k + 1)).1
      have h2 : (π'.node (k + 1)).drop d = j₀ :: 0 :: (restFn k ++ [π'.dir k]) := by
        rw [π'.step k, List.drop_append_of_le_length (by have := hlen_π' k; omega), (hrestFn k).1]
        rfl
      exact (List.cons.inj (List.cons.inj (h1.symm.trans h2)).2).2
    let π_old : InfPreProof.InfPath st.inf.pre :=
      { node := fun k => top ++ [j₀] ++ restFn k
        valid := fun k => (hrestFn k).2
        dir := fun k => π'.dir k
        dir_lt := fun k => by
          have hlt := π'.dir_lt k
          change π'.dir k < stepArity hSA hAt st (π'.node k) (π'.valid k) at hlt
          rwa [stepArity_rewritten_two hSA hAt st (π'.valid k) (htake_eq k) hrw (hrestFn k).1]
            at hlt
        step := fun k => by rw [hrest_step k, ← List.append_assoc] }
    rcases (InfPreProof.hasInfProgressingTrace_iff _ _).mp
        ((InfPreProof.globalTraceCondition_iff _).mp st.inf.gtc π_old) with
      ⟨j, C, prog, hstep, hinf⟩
    rw [InfPreProof.hasInfProgressingTrace_iff]
    refine ⟨j, C, prog, ?_, hinf⟩
    intro k
    have htk := htake_eq (j + k)
    have hdr := (hrestFn (j + k)).1
    have hrule_eq : (stepPreProof hSA hAt st).rule (π'.node (j + k)) (π'.valid (j + k)) =
        st.inf.pre.rule (π_old.node (j + k)) (π_old.valid (j + k)) :=
      stepRule_rewritten_two hSA hAt st (π'.valid (j + k)) htk hrw hdr
    have hseq_eq : (stepPreProof hSA hAt st).seq (π'.node (j + k)) (π'.valid (j + k)) =
        st.inf.pre.seq (π_old.node (j + k)) (π_old.valid (j + k)) :=
      stepSeq_rewritten_two hSA hAt st (π'.valid (j + k)) htk hrw hdr
    have har_eq : (stepPreProof hSA hAt st).arity (π'.node (j + k)) (π'.valid (j + k)) =
        st.inf.pre.arity (π_old.node (j + k)) (π_old.valid (j + k)) :=
      stepArity_rewritten_two hSA hAt st (π'.valid (j + k)) htk hrw hdr
    refine traceStep_cast har_eq hrule_eq hseq_eq ?_ rfl rfl rfl (hstep k)
    intro i
    rw [InfPreProof.prems_apply, InfPreProof.prems_apply]
    have htk' : (π'.node (j + k) ++ [i.val]).take d = pref := by
      rw [List.take_append_of_le_length (by have := hlen_π' (j + k); omega), htk]
    have hdr' : (π'.node (j + k) ++ [i.val]).drop d = j₀ :: 0 :: (restFn (j + k) ++ [i.val]) := by
      rw [List.drop_append_of_le_length (by have := hlen_π' (j + k); omega), hdr]; rfl
    have hv_ch : stepValid hSA hAt st (π'.node (j + k) ++ [i.val]) :=
      ((stepPreProof hSA hAt st).valid_child _ (π'.valid (j + k)) i.val).2 i.isLt
    refine (stepSeq_rewritten_two hSA hAt st hv_ch htk' hrw hdr').trans ?_
    dsimp only [π_old, top, rd]; simp only [List.append_assoc, Fin.val_cast]
  · have hrw_k : ∀ k, ¬ IsRewritten st ((π'.node k).take d) := fun k => by
      rw [htake_eq k]; exact hrw
    have hvalid_old : ∀ k, st.inf.pre.valid (π'.node k) := fun k =>
      (stepValid_of_not_rewritten hSA hAt st (hrw_k k)).mp (π'.valid k)
    let π_old : InfPreProof.InfPath st.inf.pre :=
      { node := π'.node
        valid := hvalid_old
        dir := π'.dir
        dir_lt := fun k => by
          have hlt := π'.dir_lt k
          change π'.dir k < stepArity hSA hAt st (π'.node k) (π'.valid k) at hlt
          rwa [stepArity_of_not_rewritten hSA hAt st (π'.valid k) (hrw_k k)] at hlt
        step := π'.step }
    rcases (InfPreProof.hasInfProgressingTrace_iff _ _).mp
        ((InfPreProof.globalTraceCondition_iff _).mp st.inf.gtc π_old) with
      ⟨j, C, prog, hstep, hinf⟩
    rw [InfPreProof.hasInfProgressingTrace_iff]
    refine ⟨j, C, prog, ?_, hinf⟩
    intro k
    have hrule_eq : (stepPreProof hSA hAt st).rule (π'.node (j + k)) (π'.valid (j + k)) =
        st.inf.pre.rule (π_old.node (j + k)) (π_old.valid (j + k)) :=
      stepRule_of_not_rewritten hSA hAt st (π'.valid (j + k)) (hrw_k (j + k))
    have hseq_eq : (stepPreProof hSA hAt st).seq (π'.node (j + k)) (π'.valid (j + k)) =
        st.inf.pre.seq (π_old.node (j + k)) (π_old.valid (j + k)) :=
      stepSeq_of_not_rewritten hSA hAt st (π'.valid (j + k)) (hrw_k (j + k))
    have har_eq : (stepPreProof hSA hAt st).arity (π'.node (j + k)) (π'.valid (j + k)) =
        st.inf.pre.arity (π_old.node (j + k)) (π_old.valid (j + k)) :=
      stepArity_of_not_rewritten hSA hAt st (π'.valid (j + k)) (hrw_k (j + k))
    refine traceStep_cast har_eq hrule_eq hseq_eq ?_ rfl rfl rfl (hstep k)
    intro i
    rw [InfPreProof.prems_apply, InfPreProof.prems_apply]
    have htk' : (π'.node (j + k) ++ [i.val]).take d = pref := by
      rw [List.take_append_of_le_length (by have := hlen_π' (j + k); omega), htake_eq (j + k)]
    have hrw' : ¬ IsRewritten st ((π'.node (j + k) ++ [i.val]).take d) := by rwa [htk']
    have hv_ch : stepValid hSA hAt st (π'.node (j + k) ++ [i.val]) :=
      ((stepPreProof hSA hAt st).valid_child _ (π'.valid (j + k)) i.val).2 i.isLt
    refine (stepSeq_of_not_rewritten hSA hAt st hv_ch hrw').trans ?_
    dsimp only [π_old]; simp only [Fin.val_cast]

/-- Lifted infinitary proof at depth `d + 1`. -/
@[expose]
noncomputable def stepInfProof (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) : InfProof S where
  pre := stepPreProof hSA hAt st
  gtc := stepPreProof_gtc hSA hAt st

end LiftStepCore

end Papers.arxiv_2510_14749
