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

public import Papers.arxiv_2510_14749.LiftStep

/-!
# Lifting Atomic Substitutions to Arbitrary Depth (Lemma 5, Part 2)

This module proves the correspondence invariants for `stepInfProof` and completes the inductive
step `d → d + 1` of Lemma 5 (`lemm: promega to prd`, `main.tex:698-782`) of Kenji Saotome and
Koji Nakazawa, *Admissibility of Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`).

## Main definitions

* `liftedStateStep`: lifts every `(Subst)` at depth `d` up past its maximal `(Subst)` chain and
  preceding non-`(Subst)` rule `(R)` into depth `d + 1`.
* `liftedState`: recursive construction of `LiftedState P d` for any `d : ℕ`.

## Main results

* `lift_subst_to_depth`: Lemma 5 (`lemm: promega to prd`) for any atomic cyclic proof.
* `lift_subst_to_depth_nonempty_theta`: Lemma 5 with literal `PSClosure Θ(P) FV(P)` membership
  when `Θ(P).Nonempty`.
-/

public section

namespace Papers.arxiv_2510_14749

open FirstOrder FirstOrder.Language

universe u v w

section LiftStepCorr

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}
variable {P : CyclicProof S} {d : ℕ}

private noncomputable def stepF (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) (hq : stepValid hSA hAt st q) : Option (List ℕ) := by
  classical
  exact if hrw : IsRewritten st (q.take d) then
    let rd := getRewriteData hSA hAt st (q.take d) hrw
    let top := q.take d ++ List.replicate rd.chI.len 0
    let htop := rd.chI.valid_at rd.chI.len (le_refl _)
    match hdrop : q.drop d with
    | [] => st.f (q.take d) hrw.2.1
    | [j] =>
      have hj : j < st.inf.pre.arity top htop :=
        (stepValid_rewritten_one hSA hAt st rfl hrw hdrop).mp hq
      st.f (top ++ [j]) ((st.inf.pre.valid_child top htop j).2 hj)
    | _ :: 0 :: [] => none
    | j :: 0 :: (a :: rest) =>
      have hv : st.inf.pre.valid (top ++ [j] ++ (a :: rest)) :=
        ((stepValid_rewritten_two hSA hAt st rfl hrw hdrop).mp hq).2
      st.f (top ++ [j] ++ (a :: rest)) hv
    | _ :: (_ + 1) :: _ => False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
  else
    st.f q ((stepValid_of_not_rewritten hSA hAt st hrw).mp hq)

private theorem stepF_of_not_rewritten (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q : List ℕ} (hq : stepValid hSA hAt st q)
    (hrw : ¬ IsRewritten st (q.take d)) :
    stepF hSA hAt st q hq = st.f q ((stepValid_of_not_rewritten hSA hAt st hrw).mp hq) := by
  unfold stepF; simp only [hrw, ↓reduceDIte]

private theorem stepF_rewritten_nil (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) (hdrop : q.drop d = []) :
    stepF hSA hAt st q hq = st.f pref hrw.2.1 := by
  subst htk; unfold stepF; simp only [hrw, ↓reduceDIte]
  split
  · rfl
  · exfalso; simp_all
  · exfalso; simp_all
  · exfalso; simp_all
  · exfalso; simp_all

private theorem stepF_rewritten_one (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) {j : ℕ} (hdrop : q.drop d = [j]) :
    stepF hSA hAt st q hq =
      st.f (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0 ++ [j])
        ((st.inf.pre.valid_child _
          ((getRewriteData hSA hAt st pref hrw).chI.valid_at _ (le_refl _)) j).2
          ((stepValid_rewritten_one hSA hAt st htk hrw hdrop).mp hq)) := by
  subst htk; unfold stepF; simp only [hrw, ↓reduceDIte]
  split
  · exfalso; simp_all
  · next j' h' =>
    have hj : j' = j := by rw [hdrop] at h'; exact (List.cons.inj h').1.symm
    subst hj; rfl
  · exfalso; simp_all
  · exfalso; simp_all
  · exfalso; simp_all

private theorem stepF_rewritten_two_nil (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) {j : ℕ} (hdrop : q.drop d = [j, 0]) :
    stepF hSA hAt st q hq = none := by
  subst htk; unfold stepF; simp only [hrw, ↓reduceDIte]
  split
  · exfalso; simp_all
  · exfalso; simp_all
  · rfl
  · exfalso; simp_all
  · exfalso; simp_all

private theorem stepF_rewritten_two_cons (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) {j a : ℕ} {rest : List ℕ}
    (hdrop : q.drop d = j :: 0 :: a :: rest) :
    stepF hSA hAt st q hq =
      st.f (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0 ++
        [j] ++ (a :: rest))
        ((stepValid_rewritten_two hSA hAt st htk hrw hdrop).mp hq).2 := by
  subst htk; unfold stepF; simp only [hrw, ↓reduceDIte]
  split
  · exfalso; simp_all
  · exfalso; simp_all
  · exfalso; simp_all
  · next j' a' rest' h' =>
    rw [hdrop] at h'
    have hj : j' = j := (List.cons.inj h').1.symm
    have h2 := (List.cons.inj (List.cons.inj h').2).2
    have ha : a' = a := (List.cons.inj h2).1.symm
    have hr : rest' = rest := (List.cons.inj h2).2.symm
    subst hj ha hr; rfl
  · exfalso; simp_all

private noncomputable def stepSigma (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) (hq : stepValid hSA hAt st q) : Subst L Var := by
  classical
  exact if hrw : IsRewritten st (q.take d) then
    let rd := getRewriteData hSA hAt st (q.take d) hrw
    let top := q.take d ++ List.replicate rd.chI.len 0
    let htop := rd.chI.valid_at rd.chI.len (le_refl _)
    match hdrop : q.drop d with
    | [] => st.σ (q.take d) hrw.2.1
    | [j] =>
      have hj : j < st.inf.pre.arity top htop :=
        (stepValid_rewritten_one hSA hAt st rfl hrw hdrop).mp hq
      (st.σ (top ++ [j]) ((st.inf.pre.valid_child top htop j).2 hj)).comp (rd.θs ⟨j, hj⟩)
    | j :: 0 :: rest =>
      have hv : st.inf.pre.valid (top ++ [j] ++ rest) :=
        ((stepValid_rewritten_two hSA hAt st rfl hrw hdrop).mp hq).2
      st.σ (top ++ [j] ++ rest) hv
    | _ :: (_ + 1) :: _ => False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
  else
    st.σ q ((stepValid_of_not_rewritten hSA hAt st hrw).mp hq)

private theorem stepSigma_of_not_rewritten (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q : List ℕ} (hq : stepValid hSA hAt st q)
    (hrw : ¬ IsRewritten st (q.take d)) :
    stepSigma hSA hAt st q hq = st.σ q ((stepValid_of_not_rewritten hSA hAt st hrw).mp hq) := by
  unfold stepSigma; simp only [hrw, ↓reduceDIte]

private theorem stepSigma_rewritten_nil (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) (hdrop : q.drop d = []) :
    stepSigma hSA hAt st q hq = st.σ pref hrw.2.1 := by
  subst htk; unfold stepSigma; simp only [hrw, ↓reduceDIte]
  split
  · rfl
  · exfalso; simp_all
  · exfalso; simp_all
  · exfalso; simp_all

private theorem stepSigma_rewritten_one (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) {j : ℕ} (hdrop : q.drop d = [j]) :
    stepSigma hSA hAt st q hq =
      (st.σ (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0 ++ [j])
        ((st.inf.pre.valid_child _
          ((getRewriteData hSA hAt st pref hrw).chI.valid_at _ (le_refl _)) j).2
          ((stepValid_rewritten_one hSA hAt st htk hrw hdrop).mp hq))).comp
        ((getRewriteData hSA hAt st pref hrw).θs
          ⟨j, (stepValid_rewritten_one hSA hAt st htk hrw hdrop).mp hq⟩) := by
  subst htk; unfold stepSigma; simp only [hrw, ↓reduceDIte]
  split
  · exfalso; simp_all
  · next j' h' =>
    have hj : j' = j := by rw [hdrop] at h'; exact (List.cons.inj h').1.symm
    subst hj; rfl
  · exfalso; simp_all
  · exfalso; simp_all

private theorem stepSigma_rewritten_two (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) {q pref : List ℕ} (hq : stepValid hSA hAt st q)
    (htk : q.take d = pref) (hrw : IsRewritten st pref) {j : ℕ} {rest : List ℕ}
    (hdrop : q.drop d = j :: 0 :: rest) :
    stepSigma hSA hAt st q hq =
      st.σ (pref ++ List.replicate (getRewriteData hSA hAt st pref hrw).chI.len 0 ++ [j] ++ rest)
        ((stepValid_rewritten_two hSA hAt st htk hrw hdrop).mp hq).2 := by
  subst htk; unfold stepSigma; simp only [hrw, ↓reduceDIte]
  split
  · exfalso; simp_all
  · exfalso; simp_all
  · next j' rest' h' =>
    rw [hdrop] at h'
    have hj : j' = j := (List.cons.inj h').1.symm
    have hr : rest' = rest := (List.cons.inj (List.cons.inj h').2).2.symm
    subst hj hr; rfl
  · exfalso; simp_all

private theorem stepF_mem (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) (hq : (stepInfProof hSA hAt st).pre.valid q)
    (u : List ℕ) (hf : stepF hSA hAt st q hq = some u) :
    u ∈ P.pre.nodes ∧ P.pre.companion u = none := by
  by_cases hrw : IsRewritten st (q.take d)
  · cases hdrop : q.drop d with
    | nil =>
      rw [stepF_rewritten_nil hSA hAt st hq rfl hrw hdrop] at hf
      exact st.f_mem _ _ u hf
    | cons j rest =>
      cases rest with
      | nil =>
        rw [stepF_rewritten_one hSA hAt st hq rfl hrw hdrop] at hf
        exact st.f_mem _ _ u hf
      | cons c rest' =>
        cases c with
        | zero =>
          cases rest' with
          | nil => rw [stepF_rewritten_two_nil hSA hAt st hq rfl hrw hdrop] at hf; cases hf
          | cons a rest'' =>
            rw [stepF_rewritten_two_cons hSA hAt st hq rfl hrw hdrop] at hf
            exact st.f_mem _ _ u hf
        | succ _ => exact False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
  · rw [stepF_of_not_rewritten hSA hAt st hq hrw] at hf
    exact st.f_mem _ _ u hf

private theorem stepF_none_iff (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) (hq : (stepInfProof hSA hAt st).pre.valid q) :
    stepF hSA hAt st q hq = none ↔ (stepInfProof hSA hAt st).pre.IsSubstPremise q := by
  rw [InfPreProof.isSubstPremise_iff]
  by_cases hrw : IsRewritten st (q.take d)
  · have hlen : d ≤ q.length := by have := hrw.1; rw [List.length_take] at this; omega
    set rd := getRewriteData hSA hAt st (q.take d) hrw
    set top := q.take d ++ List.replicate rd.chI.len 0
    set htop := rd.chI.valid_at rd.chI.len (le_refl _)
    cases hdrop : q.drop d with
    | nil =>
      rw [stepF_rewritten_nil hSA hAt st hq rfl hrw hdrop]
      have hqeq : q = q.take d := by simpa [hdrop] using (List.take_append_drop d q).symm
      have hqlen : q.length = d := by rw [hqeq]; exact hrw.1
      constructor
      · intro hnone
        exact absurd ((st.f_none_iff _ _).mp hnone) (not_isSubstPremise_of_len_eq st _ hrw.1)
      · rintro ⟨par, hpar, i, heq, hsome⟩
        have hplen : par.length < d := by
          have : q.length = par.length + 1 := by simp [heq]
          omega
        have hnot_par := isRewritten_take_lt_false st hplen
        change (S.asSubst (stepRule hSA hAt st par hpar)).isSome = true at hsome
        rw [stepRule_of_not_rewritten hSA hAt st hpar hnot_par,
          (InfPreProof.noSubstBelow_iff _ _).mp st.no_subst par _ hplen] at hsome
        simp at hsome
    | cons j rest =>
      cases rest with
      | nil =>
        rw [stepF_rewritten_one hSA hAt st hq rfl hrw hdrop]
        have hnot_top : ¬ st.inf.pre.IsSubstPremise (top ++ [j]) := by
          rw [InfPreProof.isSubstPremise_iff]
          rintro ⟨par, hpar, i, heq, hsome⟩
          have hpt : par = top := List.append_inj_left' heq.symm rfl
          subst hpt; rw [rd.chI.end_non_subst] at hsome; simp at hsome
        constructor
        · intro hnone; exact absurd ((st.f_none_iff _ _).mp hnone) hnot_top
        · rintro ⟨par, hpar, i, heq, hsome⟩
          have hpar_eq : par = q.take d := by
            have hq_eq : q = q.take d ++ [j] := by
              simpa [hdrop] using (List.take_append_drop d q).symm
            exact List.append_inj_left' (heq.symm.trans hq_eq) rfl
          subst hpar_eq
          have htk : (q.take d).take d = q.take d := List.take_of_length_le hrw.1.le
          have hdr : (q.take d).drop d = [] := List.drop_eq_nil_of_le hrw.1.le
          change (S.asSubst (stepRule hSA hAt st (q.take d) hpar)).isSome = true at hsome
          rw [stepRule_rewritten_nil hSA hAt st hpar htk hrw hdr, rd.non_subst] at hsome
          simp at hsome
      | cons c rest' =>
        cases c with
        | zero =>
          cases rest' with
          | nil =>
            rw [stepF_rewritten_two_nil hSA hAt st hq rfl hrw hdrop, eq_self_iff_true, true_iff]
            have hj : j < st.inf.pre.arity top htop :=
              ((stepValid_rewritten_two hSA hAt st rfl hrw hdrop).mp hq).1
            have htk : (q.take d ++ [j]).take d = q.take d := by
              rw [List.take_append_of_le_length hrw.1.ge, List.take_of_length_le hrw.1.le]
            have hdr : (q.take d ++ [j]).drop d = [j] := by
              rw [List.drop_append_of_le_length hrw.1.ge,
                List.drop_eq_nil_of_le hrw.1.le]; rfl
            have hpar : stepValid hSA hAt st (q.take d ++ [j]) :=
              (stepValid_rewritten_one hSA hAt st htk hrw hdr).mpr hj
            refine ⟨q.take d ++ [j], hpar, 0, ?_, ?_⟩
            · simpa [hdrop, List.append_assoc] using (List.take_append_drop d q).symm
            · change (S.asSubst (stepRule hSA hAt st (q.take d ++ [j]) hpar)).isSome = true
              rw [stepRule_rewritten_one hSA hAt st hpar htk hrw hdr, S.asSubst_mkSubst]; rfl
          | cons a rest'' =>
            rw [stepF_rewritten_two_cons hSA hAt st hq rfl hrw hdrop]
            have h2 := (stepValid_rewritten_two hSA hAt st rfl hrw hdrop).mp hq
            rw [st.f_none_iff _ h2.2, InfPreProof.isSubstPremise_iff]
            have hq_eq : q = q.take d ++ (j :: 0 :: a :: rest'') := by
              simpa [hdrop] using (List.take_append_drop d q).symm
            rcases List.eq_nil_or_concat (a :: rest'') with hnil | ⟨init, last, hinit⟩
            · cases hnil
            rw [List.concat_eq_append] at hinit
            have htk : (q.take d ++ (j :: 0 :: init)).take d = q.take d := by
              rw [List.take_append_of_le_length hrw.1.ge, List.take_of_length_le hrw.1.le]
            have hdr : (q.take d ++ (j :: 0 :: init)).drop d = j :: 0 :: init := by
              rw [List.drop_append_of_le_length hrw.1.ge,
                List.drop_eq_nil_of_le hrw.1.le]; rfl
            constructor
            · rintro ⟨par, hpar, i, heq, hsome⟩
              have h1 : top ++ [j] ++ (a :: rest'') = (top ++ [j] ++ init) ++ [last] := by
                simp [hinit, List.append_assoc]
              have hpar_eq : par = top ++ [j] ++ init :=
                List.append_inj_left' (heq.symm.trans h1) rfl
              have hi_eq : i = last :=
                List.singleton_inj.mp (List.append_inj_right' (heq.symm.trans h1) rfl)
              subst hpar_eq hi_eq
              have hpar' : stepValid hSA hAt st (q.take d ++ (j :: 0 :: init)) :=
                (stepValid_rewritten_two hSA hAt st htk hrw hdr).mpr ⟨h2.1, hpar⟩
              refine ⟨q.take d ++ (j :: 0 :: init), hpar', i, ?_, ?_⟩
              · conv_lhs => rw [hq_eq, hinit]
                simp
              · change (S.asSubst (stepRule hSA hAt st _ hpar')).isSome = true
                rw [stepRule_rewritten_two hSA hAt st hpar' htk hrw hdr]; exact hsome
            · rintro ⟨par, hpar, i, heq, hsome⟩
              have h1 : q = (q.take d ++ (j :: 0 :: init)) ++ [last] := by
                conv_lhs => rw [hq_eq, hinit]
                simp
              have hpar_eq : par = q.take d ++ (j :: 0 :: init) :=
                List.append_inj_left' (heq.symm.trans h1) rfl
              have hi_eq : i = last :=
                List.singleton_inj.mp (List.append_inj_right' (heq.symm.trans h1) rfl)
              subst hpar_eq hi_eq
              have hpar_old : st.inf.pre.valid (top ++ [j] ++ init) :=
                ((stepValid_rewritten_two hSA hAt st htk hrw hdr).mp hpar).2
              refine ⟨top ++ [j] ++ init, hpar_old, i, ?_, ?_⟩
              · rw [hinit]; simp [top, rd]
              · change (S.asSubst (stepRule hSA hAt st _ hpar)).isSome = true at hsome
                rw [stepRule_rewritten_two hSA hAt st hpar htk hrw hdr] at hsome; exact hsome
        | succ _ => exact False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
  · rw [stepF_of_not_rewritten hSA hAt st hq hrw]
    have hq_old := (stepValid_of_not_rewritten hSA hAt st hrw).mp hq
    rw [st.f_none_iff q hq_old, InfPreProof.isSubstPremise_iff]
    constructor
    · rintro ⟨par, hpar, i, heq, hsome⟩
      have hnot_par : ¬ IsRewritten st (par.take d) := by
        intro hrw_p; apply hrw
        have hplen : d ≤ par.length := by have := hrw_p.1; rw [List.length_take] at this; omega
        rw [heq, List.take_append_of_le_length hplen]; exact hrw_p
      have hpar' : stepValid hSA hAt st par :=
        (stepValid_of_not_rewritten hSA hAt st hnot_par).mpr hpar
      refine ⟨par, hpar', i, heq, ?_⟩
      change (S.asSubst (stepRule hSA hAt st par hpar')).isSome = true
      rw [stepRule_of_not_rewritten hSA hAt st hpar' hnot_par]; exact hsome
    · rintro ⟨par, hpar, i, heq, hsome⟩
      have hnot_par : ¬ IsRewritten st (par.take d) := by
        intro hrw_p; apply hrw
        have hplen : d ≤ par.length := by have := hrw_p.1; rw [List.length_take] at this; omega
        rw [heq, List.take_append_of_le_length hplen]; exact hrw_p
      have hpar_old := (stepValid_of_not_rewritten hSA hAt st hnot_par).mp hpar
      refine ⟨par, hpar_old, i, heq, ?_⟩
      change (S.asSubst (stepRule hSA hAt st par hpar)).isSome = true at hsome
      rw [stepRule_of_not_rewritten hSA hAt st hpar hnot_par] at hsome; exact hsome

/-- Shared rule- and trace-correspondence obligation for `stepLiftedState`. -/
private abbrev StepRuleCorrProp (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) (hq : (stepInfProof hSA hAt st).pre.valid q)
    (u : List ℕ) (hf : stepF hSA hAt st q hq = some u) : Prop :=
  let P' := stepInfProof hSA hAt st
  let chI := P'.getInfSubstChain q hq
  let top := q ++ List.replicate chI.len 0
  let htop := chI.valid_at chI.len (le_refl _)
  let chP := P.getSubstBudChain u (stepF_mem hSA hAt st q hq u hf).1
  let v := chP.nodes (Fin.last chP.len)
  S.ruleKind (P'.pre.rule top htop) = S.ruleKind (P.pre.rule v) ∧
  ∃ har : P'.pre.arity top htop = P.pre.arity v,
    (∀ j : Fin (P'.pre.arity top htop),
      stepF hSA hAt st (top ++ [j.val]) ((P'.pre.valid_child top htop j.val).2 j.isLt) =
        some (P.pre.resolveBud (v ++ [j.val]))) ∧
    (∀ j : Fin (P'.pre.arity top htop), ∀ a_u a_v b_j prog,
      a_u ∈ S.antAtoms (P.pre.seq u) →
      a_u = S.substAtom a_v (chP.substFrom 0 (Nat.zero_le _)) →
      S.TraceStep (P.pre.rule v) (P.pre.seq v) (P.pre.prems v)
        (Fin.cast har j) a_v b_j prog →
      ∃ a_top,
        S.substAtom a_top chI.chainSubst = S.substAtom a_u (stepSigma hSA hAt st q hq) ∧
        S.TraceStep (P'.pre.rule top htop) (P'.pre.seq top htop) (P'.pre.prems top htop) j
          a_top (S.substAtom b_j (stepSigma hSA hAt st (top ++ [j.val])
            ((P'.pre.valid_child top htop j.val).2 j.isLt))) prog)

private theorem isRewritten_len_le {st : LiftedState P d} {q : List ℕ}
    (hrw : IsRewritten st (q.take d)) : d ≤ q.length := by
  have := hrw.1; rw [List.length_take] at this; omega

private theorem lift_trace_step
    {n₁ n₂ n₃ : ℕ} {r r₁ r₂ : S.Rule} {e e₁ e₂ : S.Seq}
    {prems : Fin n₃ → S.Seq} {prems₁ : Fin n₁ → S.Seq} {prems₂ : Fin n₂ → S.Seq}
    {θ₁ θ₂ σ₁ σ₂ τ₁ τ₂ : Subst L Var} {a_u a_v b_c : S.IndAtom} {prog : Bool}
    {h₁₂ : n₁ = n₂} {h₂₃ : n₂ = n₃} (c : Fin n₁)
    (htr : S.TraceStep r e prems (Fin.cast h₂₃ ⟨c.val, Nat.lt_of_lt_of_eq c.isLt h₁₂⟩)
        a_v b_c prog →
      ∃ a_top, S.substAtom a_top θ₂ = S.substAtom a_u σ₂ ∧
        S.TraceStep r₂ e₂ prems₂ ⟨c.val, Nat.lt_of_lt_of_eq c.isLt h₁₂⟩
          a_top (S.substAtom b_c τ₂) prog)
    (hrule : r₁ = r₂) (hseq : e₁ = e₂)
    (hprems : ∀ i : Fin n₁, prems₁ i = prems₂ (Fin.cast h₁₂ i))
    (hchain : ∀ a_top, S.substAtom a_top θ₂ = S.substAtom a_u σ₂ →
      S.substAtom a_top θ₁ = S.substAtom a_u σ₁)
    (hτ : τ₁ = τ₂)
    (hts : S.TraceStep r e prems (Fin.cast (h₁₂.trans h₂₃) c) a_v b_c prog) :
    ∃ a_top, S.substAtom a_top θ₁ = S.substAtom a_u σ₁ ∧
      S.TraceStep r₁ e₁ prems₁ c a_top (S.substAtom b_c τ₁) prog := by
  rcases htr (traceStep_cast rfl rfl rfl (fun _ => rfl) rfl rfl rfl hts) with
    ⟨a_top, ha_top_eq, hts_top⟩
  exact ⟨a_top, hchain a_top ha_top_eq,
    traceStep_cast h₁₂ hrule hseq hprems rfl rfl (by rw [hτ]) hts_top⟩

/-- Case 1 of `rule_corr`: `q` is a rewritten depth-`d` node (`q.drop d = []`). -/
private theorem step_rule_corr_rewritten (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) (hq : (stepInfProof hSA hAt st).pre.valid q)
    (u : List ℕ) (hf : stepF hSA hAt st q hq = some u)
    (hrw : IsRewritten st (q.take d)) (hdrop : q.drop d = []) :
    StepRuleCorrProp hSA hAt st q hq u hf := by
  dsimp only [StepRuleCorrProp]
  set P' := stepInfProof hSA hAt st
  have hlen := isRewritten_len_le hrw
  set rd := getRewriteData hSA hAt st (q.take d) hrw
  set top := q.take d ++ List.replicate rd.chI.len 0
  set htop := rd.chI.valid_at rd.chI.len (le_refl _)
  have hf_old : st.f (q.take d) hrw.2.1 = some u := by
    rwa [stepF_rewritten_nil hSA hAt st hq rfl hrw hdrop] at hf
  rcases st.rule_corr (q.take d) hrw.2.1 u hf_old with ⟨hkind_old, har_old, hf_ch_old, htr_old⟩
  have hrule_q : P'.pre.rule q hq = rd.rNew := stepRule_rewritten_nil hSA hAt st hq rfl hrw hdrop
  have hch0 : (P'.getInfSubstChain q hq).len = 0 := by
    let ch0 : InfSubstChain P'.pre q hq :=
      { len := 0
        valid_at := fun j hj => by
          have : j = 0 := Nat.eq_zero_of_le_zero hj; subst this; simpa using hq
        is_subst := fun j hj => absurd hj (Nat.not_lt_zero j)
        end_non_subst := by simpa [hrule_q] using rd.non_subst }
    exact (InfSubstChain.unique _ ch0).1
  have hch_id : (P'.getInfSubstChain q hq).chainSubst = Subst.id :=
    (P'.getInfSubstChain q hq).chainSubst_eq_id_of_len_zero hch0
  have htop_new : q ++ List.replicate (P'.getInfSubstChain q hq).len 0 = q := by simp [hch0]
  have har_q : P'.pre.arity q hq = st.inf.pre.arity top htop :=
    stepArity_rewritten_nil hSA hAt st hq rfl hrw hdrop
  have har_top_q : P'.pre.arity (q ++ List.replicate (P'.getInfSubstChain q hq).len 0)
      ((P'.getInfSubstChain q hq).valid_at _ (le_refl _)) = st.inf.pre.arity top htop := by
    have : ∀ q' (hq' : P'.pre.valid q'), q' = q → P'.pre.arity q' hq' = P'.pre.arity q hq := by
      rintro _ _ rfl; rfl
    rw [this _ _ htop_new, har_q]
  have har_eq : P'.pre.arity (q ++ List.replicate (P'.getInfSubstChain q hq).len 0)
      ((P'.getInfSubstChain q hq).valid_at _ (le_refl _)) =
      P.pre.arity ((P.getSubstBudChain u (stepF_mem hSA hAt st q hq u hf).1).nodes
        (Fin.last _)) := har_top_q.trans har_old
  refine ⟨?_, har_eq, ?_, ?_⟩
  · have : ∀ q' (hq' : P'.pre.valid q'), q' = q → P'.pre.rule q' hq' = P'.pre.rule q hq := by
      intro q' _ heq; subst q'; rfl
    rw [this _ _ htop_new, hrule_q, rd.kind_eq]; exact hkind_old
  · intro j
    have hj : j.val < st.inf.pre.arity top htop := Nat.lt_of_lt_of_eq j.isLt har_top_q
    have hstepF_ch : ∀ q' (_ : q' = q) (hj' : P'.pre.valid (q' ++ [j.val])),
        stepF hSA hAt st (q' ++ [j.val]) hj' =
          st.f (top ++ [j.val]) ((st.inf.pre.valid_child _ _ j.val).2 hj) := by
      intro q' heq hj'
      subst q'
      have htk : (q ++ [j.val]).take d = q.take d := List.take_append_of_le_length hlen
      have hdr : (q ++ [j.val]).drop d = [j.val] := by
        rw [List.drop_append_of_le_length hlen, hdrop]; rfl
      exact stepF_rewritten_one hSA hAt st hj' htk hrw hdr
    rw [hstepF_ch _ htop_new _]
    exact hf_ch_old ⟨j.val, hj⟩
  · intro j a_u a_v b_j prog hau hau_eq hts
    have hj : j.val < st.inf.pre.arity top htop := Nat.lt_of_lt_of_eq j.isLt har_top_q
    have hts_cast : S.TraceStep (P.pre.rule _) (P.pre.seq _) (P.pre.prems _)
        (Fin.cast har_old ⟨j.val, hj⟩) a_v b_j prog :=
      traceStep_cast rfl rfl rfl (fun _ => rfl) rfl rfl rfl hts
    rcases htr_old ⟨j.val, hj⟩ a_u a_v b_j prog hau hau_eq hts_cast with
      ⟨a_top, ha_top_eq, hts_top⟩
    have hts_new := rd.trace_pres ⟨j.val, hj⟩ _ _ _ hts_top
    have hσq : stepSigma hSA hAt st q hq = st.σ (q.take d) hrw.2.1 :=
      stepSigma_rewritten_nil hSA hAt st hq rfl hrw hdrop
    refine ⟨S.substAtom a_u (stepSigma hSA hAt st q hq), by rw [hch_id, S.substAtom_id], ?_⟩
    have ha_top_eq' : S.substAtom a_top rd.chI.chainSubst =
        S.substAtom a_u (stepSigma hSA hAt st q hq) := by rw [hσq]; exact ha_top_eq
    rw [ha_top_eq'] at hts_new
    have hseq_q : P'.pre.seq q hq = S.substSeq (st.inf.pre.seq top htop) rd.chI.chainSubst := by
      rw [show P'.pre.seq q hq = stepSeq hSA hAt st q hq from rfl,
        stepSeq_rewritten_nil hSA hAt st hq rfl hrw hdrop]
      exact rd.chI.seq_eq_chainSubst
    have hgo : ∀ q' (hq' : P'.pre.valid q') (_ : q' = q)
        (j' : Fin (P'.pre.arity q' hq')) (hj' : j'.val = j.val),
        S.TraceStep (P'.pre.rule q' hq') (P'.pre.seq q' hq') (P'.pre.prems q' hq') j'
          (S.substAtom a_u (stepSigma hSA hAt st q hq))
          (S.substAtom b_j (stepSigma hSA hAt st (q' ++ [j'.val])
            ((P'.pre.valid_child q' hq' j'.val).2 j'.isLt))) prog := by
      intro q' hq' heq j' hj'
      subst q'
      refine traceStep_cast har_q hrule_q hseq_q ?_ hj' rfl ?_ hts_new
      · intro i
        rw [InfPreProof.prems_apply]
        have htk : (q ++ [i.val]).take d = q.take d := List.take_append_of_le_length hlen
        have hdr : (q ++ [i.val]).drop d = [i.val] := by
          rw [List.drop_append_of_le_length hlen, hdrop]; rfl
        have hv_ch : stepValid hSA hAt st (q ++ [i.val]) :=
          (P'.pre.valid_child q hq' i.val).2 i.isLt
        exact stepSeq_rewritten_one hSA hAt st hv_ch htk hrw hdr
      · have htk : (q ++ [j'.val]).take d = q.take d := List.take_append_of_le_length hlen
        have hdr : (q ++ [j'.val]).drop d = [j'.val] := by
          rw [List.drop_append_of_le_length hlen, hdrop]; rfl
        have hv_ch : stepValid hSA hAt st (q ++ [j'.val]) :=
          (P'.pre.valid_child q hq' j'.val).2 j'.isLt
        rw [stepSigma_rewritten_one hSA hAt st hv_ch htk hrw hdr, S.substAtom_comp]
        dsimp only [rd]; simp only [hj']; rfl
    exact hgo _ _ htop_new j rfl

/-- Case 2 of `rule_corr`: `q` is a new depth-`d+1` `(Subst)` child (`q.drop d = [j]`). -/
private theorem step_rule_corr_child (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) (hq : (stepInfProof hSA hAt st).pre.valid q)
    (u : List ℕ) (hf : stepF hSA hAt st q hq = some u)
    (hrw : IsRewritten st (q.take d)) {j : ℕ} (hdrop : q.drop d = [j]) :
    StepRuleCorrProp hSA hAt st q hq u hf := by
  dsimp only [StepRuleCorrProp]
  set P' := stepInfProof hSA hAt st
  set rd := getRewriteData hSA hAt st (q.take d) hrw
  set top := q.take d ++ List.replicate rd.chI.len 0
  set htop := rd.chI.valid_at rd.chI.len (le_refl _)
  have hlen := isRewritten_len_le hrw
  have hj : j < st.inf.pre.arity top htop :=
    (stepValid_rewritten_one hSA hAt st rfl hrw hdrop).mp hq
  have hf_old : st.f (top ++ [j]) ((st.inf.pre.valid_child top htop j).2 hj) = some u := by
    rwa [stepF_rewritten_one hSA hAt st hq rfl hrw hdrop] at hf
  rcases st.rule_corr (top ++ [j]) ((st.inf.pre.valid_child top htop j).2 hj) u hf_old with
    ⟨hkind_old, har_old, hf_ch_old, htr_old⟩
  set chI_old := st.inf.getInfSubstChain (top ++ [j]) ((st.inf.pre.valid_child top htop j).2 hj)
  have hrep_tk : ∀ k, (q ++ List.replicate (k + 1) 0).take d = q.take d := fun k =>
    List.take_append_of_le_length hlen
  have hrep_dr : ∀ k, (q ++ List.replicate (k + 1) 0).drop d = j :: 0 :: List.replicate k 0 := by
    intro k; rw [List.drop_append_of_le_length hlen, hdrop]; rfl
  let ch_new : InfSubstChain P'.pre q hq :=
    { len := chI_old.len + 1
      valid_at := fun k hk => by
        cases k with
        | zero => simpa using hq
        | succ k' =>
          exact (stepValid_rewritten_two hSA hAt st (hrep_tk k') hrw (hrep_dr k')).mpr
            ⟨hj, chI_old.valid_at k' (by omega)⟩
      is_subst := fun k hk => by
        cases k with
        | zero =>
          have htk0 : (q ++ List.replicate 0 0).take d = q.take d := by simp
          have hdr0 : (q ++ List.replicate 0 0).drop d = [j] := by simp [hdrop]
          have hv0 : stepValid hSA hAt st (q ++ List.replicate 0 0) := by
            have hq' : stepValid hSA hAt st q := hq
            simpa using hq'
          change (S.asSubst (stepRule hSA hAt st _ hv0)).isSome = true
          rw [stepRule_rewritten_one hSA hAt st hv0 htk0 hrw hdr0, S.asSubst_mkSubst]; rfl
        | succ k' =>
          have hvk : stepValid hSA hAt st (q ++ List.replicate (k' + 1) 0) :=
            (stepValid_rewritten_two hSA hAt st (hrep_tk k') hrw (hrep_dr k')).mpr
              ⟨hj, chI_old.valid_at k' (by omega)⟩
          change (S.asSubst (stepRule hSA hAt st _ hvk)).isSome = true
          rw [stepRule_rewritten_two hSA hAt st hvk (hrep_tk k') hrw (hrep_dr k')]
          exact chI_old.is_subst k' (by omega)
      end_non_subst := by
        have hvend : stepValid hSA hAt st (q ++ List.replicate (chI_old.len + 1) 0) :=
          (stepValid_rewritten_two hSA hAt st (hrep_tk chI_old.len) hrw (hrep_dr chI_old.len)).mpr
            ⟨hj, chI_old.valid_at chI_old.len (le_refl _)⟩
        change S.asSubst (stepRule hSA hAt st _ hvend) = none
        rw [stepRule_rewritten_two hSA hAt st hvend (hrep_tk chI_old.len) hrw (hrep_dr chI_old.len)]
        exact chI_old.end_non_subst }
  have huniq := InfSubstChain.unique (P'.getInfSubstChain q hq) ch_new
  have hlen_ch : (P'.getInfSubstChain q hq).len = chI_old.len + 1 := huniq.1
  have hcs_eq : ch_new.chainSubst = chI_old.chainSubst.comp (rd.θs ⟨j, hj⟩) := by
    have hrule_q : S.asSubst (P'.pre.rule q hq) = some (rd.θs ⟨j, hj⟩) := by
      change S.asSubst (stepRule hSA hAt st q hq) = _
      rw [stepRule_rewritten_one hSA hAt st hq rfl hrw hdrop, S.asSubst_mkSubst]
    rw [ch_new.chainSubst_eq_tail_comp (Nat.succ_pos _) hrule_q]
    congr 1
    let ch_tail := ch_new.tail (Nat.succ_pos _)
    have htail_len : ch_tail.len = chI_old.len := by
      simp [ch_tail, ch_new]
    rw [ch_tail.chainSubst_eq_substFrom, chI_old.chainSubst_eq_substFrom]
    have hgo : ∀ m k (hk₁ : k ≤ ch_tail.len) (hk₂ : k ≤ chI_old.len),
        chI_old.len - k = m → ch_tail.substFrom k hk₁ = chI_old.substFrom k hk₂ := by
      intro m
      induction m with
      | zero =>
        intro k hk₁ hk₂ hdiff
        have hk' : k = chI_old.len := by omega
        subst hk'
        have h1 : ch_tail.substFrom chI_old.len hk₁ = ch_tail.substFrom ch_tail.len (le_refl _) :=
          by congr 1; exact htail_len.symm
        rw [h1, ch_tail.substFrom_end, chI_old.substFrom_end]
      | succ m ihm =>
        intro k hk₁ hk₂ hdiff
        have hlt₁ : k < ch_tail.len := by omega
        have hlt₂ : k < chI_old.len := by omega
        rw [ch_tail.substFrom_step hlt₁, chI_old.substFrom_step hlt₂,
          ihm (k + 1) hlt₁ hlt₂ (by omega)]
        congr 1
        have htk : ((q ++ [0]) ++ List.replicate k 0).take d = q.take d := by
          rw [List.append_assoc]; exact List.take_append_of_le_length hlen
        have hdr : ((q ++ [0]) ++ List.replicate k 0).drop d = j :: 0 :: List.replicate k 0 := by
          rw [List.append_assoc, List.drop_append_of_le_length hlen, hdrop]; rfl
        have hvk : stepValid hSA hAt st ((q ++ [0]) ++ List.replicate k 0) :=
          ch_tail.valid_at k hk₁
        change (S.asSubst (stepRule hSA hAt st _ hvk)).getD _ = _
        rw [stepRule_rewritten_two hSA hAt st hvk htk hrw hdr]
    exact hgo chI_old.len 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.sub_zero _)
  have hrep_eq : List.replicate (P'.getInfSubstChain q hq).len 0 =
      0 :: List.replicate chI_old.len 0 := by rw [hlen_ch]; rfl
  have htop_tk : (q ++ List.replicate (P'.getInfSubstChain q hq).len 0).take d = q.take d :=
    List.take_append_of_le_length hlen
  have htop_dr : (q ++ List.replicate (P'.getInfSubstChain q hq).len 0).drop d =
      j :: 0 :: List.replicate chI_old.len 0 := by
    rw [List.drop_append_of_le_length hlen, hdrop, hrep_eq]; rfl
  have hrule_top :
      P'.pre.rule (q ++ List.replicate (P'.getInfSubstChain q hq).len 0)
        ((P'.getInfSubstChain q hq).valid_at _ (le_refl _)) =
      st.inf.pre.rule (top ++ [j] ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)) :=
    stepRule_rewritten_two hSA hAt st _ htop_tk hrw htop_dr
  have hseq_top :
      P'.pre.seq (q ++ List.replicate (P'.getInfSubstChain q hq).len 0)
        ((P'.getInfSubstChain q hq).valid_at _ (le_refl _)) =
      st.inf.pre.seq (top ++ [j] ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)) :=
    stepSeq_rewritten_two hSA hAt st _ htop_tk hrw htop_dr
  have har_top :
      P'.pre.arity (q ++ List.replicate (P'.getInfSubstChain q hq).len 0)
        ((P'.getInfSubstChain q hq).valid_at _ (le_refl _)) =
      st.inf.pre.arity (top ++ [j] ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)) :=
    stepArity_rewritten_two hSA hAt st _ htop_tk hrw htop_dr
  refine ⟨by rw [hrule_top]; exact hkind_old, by rw [har_top]; exact har_old, ?_, ?_⟩
  · intro c
    have hc : c.val < st.inf.pre.arity (top ++ [j] ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)) := Nat.lt_of_lt_of_eq c.isLt har_top
    have htkc : ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [c.val]).take d =
        q.take d := by rw [List.append_assoc]; exact List.take_append_of_le_length hlen
    have hdrc : ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [c.val]).drop d =
        j :: 0 :: (List.replicate chI_old.len 0 ++ [c.val]) := by
      rw [List.append_assoc, List.drop_append_of_le_length hlen, hdrop]
      exact congrArg (fun l => j :: (l ++ [c.val])) hrep_eq
    rcases List.exists_cons_of_ne_nil
        (List.append_ne_nil_of_right_ne_nil (List.replicate chI_old.len 0)
          (List.cons_ne_nil c.val [])) with ⟨a, rest'', hcons⟩
    rw [hcons] at hdrc
    refine (stepF_rewritten_two_cons hSA hAt st _ htkc hrw hdrc).trans ?_
    simpa [top, rd, ← hcons, List.append_assoc] using hf_ch_old ⟨c.val, hc⟩
  · intro c a_u a_v b_c prog hau hau_eq hts
    have hc := Nat.lt_of_lt_of_eq c.isLt har_top
    refine lift_trace_step (h₁₂ := har_top) (h₂₃ := har_old) c
      (htr_old ⟨c.val, hc⟩ a_u a_v b_c prog hau hau_eq) hrule_top hseq_top ?_ ?_ ?_ hts
    · intro i
      rw [InfPreProof.prems_apply, InfPreProof.prems_apply]
      have htki : ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [i.val]).take d =
          q.take d := by rw [List.append_assoc]; exact List.take_append_of_le_length hlen
      have hdri : ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [i.val]).drop d =
          j :: 0 :: (List.replicate chI_old.len 0 ++ [i.val]) := by
        rw [List.append_assoc, List.drop_append_of_le_length hlen, hdrop]
        exact congrArg (fun l => j :: (l ++ [i.val])) hrep_eq
      have hvi : stepValid hSA hAt st
          ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [i.val]) :=
        (P'.pre.valid_child _ _ i.val).2 i.isLt
      refine (stepSeq_rewritten_two hSA hAt st hvi htki hrw hdri).trans ?_
      simp only [top, rd, chI_old, List.cons_append, List.append_assoc, Fin.val_cast]
    · intro a_top ha_top_eq
      rw [huniq.2, hcs_eq, ← S.substAtom_comp, ha_top_eq, S.substAtom_comp,
        stepSigma_rewritten_one hSA hAt st hq rfl hrw hdrop]
    · have htkc : ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [c.val]).take d =
          q.take d := by rw [List.append_assoc]; exact List.take_append_of_le_length hlen
      have hdrc : ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [c.val]).drop d =
          j :: 0 :: (List.replicate chI_old.len 0 ++ [c.val]) := by
        rw [List.append_assoc, List.drop_append_of_le_length hlen, hdrop]
        exact congrArg (fun l => j :: (l ++ [c.val])) hrep_eq
      refine (stepSigma_rewritten_two hSA hAt st
        ((P'.pre.valid_child _ _ c.val).2 c.isLt) htkc hrw hdrc).trans ?_
      simp only [top, rd, chI_old, List.cons_append, List.append_assoc]

/-- Case 3a of `rule_corr`: `q` is strictly inside a rewritten subtree. -/
private theorem step_rule_corr_deep (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) (hq : (stepInfProof hSA hAt st).pre.valid q)
    (u : List ℕ) (hf : stepF hSA hAt st q hq = some u)
    (hrw : IsRewritten st (q.take d)) {j a : ℕ} {rest'' : List ℕ}
    (hdrop : q.drop d = j :: 0 :: a :: rest'') :
    StepRuleCorrProp hSA hAt st q hq u hf := by
  dsimp only [StepRuleCorrProp]
  have h2 := (stepValid_rewritten_two hSA hAt st rfl hrw hdrop).mp hq
  set P' := stepInfProof hSA hAt st
  set rd := getRewriteData hSA hAt st (q.take d) hrw
  set top := q.take d ++ List.replicate rd.chI.len 0
  have hlen := isRewritten_len_le hrw
  have hj := h2.1
  have hv := h2.2
  have hf_old : st.f (top ++ [j] ++ (a :: rest'')) hv = some u := by
    rwa [stepF_rewritten_two_cons hSA hAt st hq rfl hrw hdrop] at hf
  rcases st.rule_corr (top ++ [j] ++ (a :: rest'')) hv u hf_old with
    ⟨hkind_old, har_old, hf_ch_old, htr_old⟩
  set chI_old := st.inf.getInfSubstChain (top ++ [j] ++ (a :: rest'')) hv
  have hrep_tk : ∀ k, (q ++ List.replicate k 0).take d = q.take d := fun k =>
    List.take_append_of_le_length hlen
  have hrep_dr : ∀ k, (q ++ List.replicate k 0).drop d =
      j :: 0 :: ((a :: rest'') ++ List.replicate k 0) := by
    intro k; rw [List.drop_append_of_le_length hlen, hdrop]; rfl
  let ch_new : InfSubstChain P'.pre q hq :=
    { len := chI_old.len
      valid_at := fun k hk =>
        (stepValid_rewritten_two hSA hAt st (hrep_tk k) hrw (hrep_dr k)).mpr
          ⟨hj, by simpa [top, rd, List.append_assoc] using chI_old.valid_at k hk⟩
      is_subst := fun k hk => by
        have hvk : stepValid hSA hAt st (q ++ List.replicate k 0) :=
          (stepValid_rewritten_two hSA hAt st (hrep_tk k) hrw (hrep_dr k)).mpr
            ⟨hj, by simpa [top, rd, List.append_assoc] using chI_old.valid_at k (le_of_lt hk)⟩
        change (S.asSubst (stepRule hSA hAt st _ hvk)).isSome = true
        rw [stepRule_rewritten_two hSA hAt st hvk (hrep_tk k) hrw (hrep_dr k)]
        simpa [top, rd, List.append_assoc] using chI_old.is_subst k hk
      end_non_subst := by
        have hvend : stepValid hSA hAt st (q ++ List.replicate chI_old.len 0) :=
          (stepValid_rewritten_two hSA hAt st (hrep_tk chI_old.len) hrw (hrep_dr chI_old.len)).mpr
            ⟨hj, by simpa [top, rd, List.append_assoc] using chI_old.valid_at _ (le_refl _)⟩
        change S.asSubst (stepRule hSA hAt st _ hvend) = none
        rw [stepRule_rewritten_two hSA hAt st hvend (hrep_tk chI_old.len) hrw (hrep_dr chI_old.len)]
        simpa [top, rd, List.append_assoc] using chI_old.end_non_subst }
  have huniq := InfSubstChain.unique (P'.getInfSubstChain q hq) ch_new
  have hlen_ch : (P'.getInfSubstChain q hq).len = chI_old.len := huniq.1
  have hcs_eq : ch_new.chainSubst = chI_old.chainSubst := by
    rw [ch_new.chainSubst_eq_substFrom, chI_old.chainSubst_eq_substFrom]
    have hgo : ∀ m k (hk : k ≤ chI_old.len), chI_old.len - k = m →
        ch_new.substFrom k hk = chI_old.substFrom k hk := by
      intro m
      induction m with
      | zero =>
        intro k hk hdiff
        have hk' : k = chI_old.len := by omega
        subst hk'
        rw [ch_new.substFrom_end, chI_old.substFrom_end]
      | succ m ihm =>
        intro k hk hdiff
        have hlt : k < chI_old.len := by omega
        rw [ch_new.substFrom_step hlt, chI_old.substFrom_step hlt, ihm (k + 1) hlt (by omega)]
        congr 1
        have hvk : stepValid hSA hAt st (q ++ List.replicate k 0) := ch_new.valid_at k hk
        change (S.asSubst (stepRule hSA hAt st _ hvk)).getD _ = _
        rw [stepRule_rewritten_two hSA hAt st hvk (hrep_tk k) hrw (hrep_dr k)]
        simp only [top, rd, List.append_assoc]
    exact hgo chI_old.len 0 (Nat.zero_le _) (Nat.sub_zero _)
  have hrep_eq : List.replicate (P'.getInfSubstChain q hq).len 0 =
      List.replicate chI_old.len 0 := by rw [hlen_ch]
  have htop_tk : (q ++ List.replicate (P'.getInfSubstChain q hq).len 0).take d = q.take d :=
    List.take_append_of_le_length hlen
  have htop_dr : (q ++ List.replicate (P'.getInfSubstChain q hq).len 0).drop d =
      j :: 0 :: ((a :: rest'') ++ List.replicate chI_old.len 0) := by
    rw [List.drop_append_of_le_length hlen, hdrop, hrep_eq]; rfl
  have hrule_top :
      P'.pre.rule (q ++ List.replicate (P'.getInfSubstChain q hq).len 0)
        ((P'.getInfSubstChain q hq).valid_at _ (le_refl _)) =
      st.inf.pre.rule ((top ++ [j] ++ (a :: rest'')) ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)) := by
    refine (stepRule_rewritten_two hSA hAt st _ htop_tk hrw htop_dr).trans ?_
    simp only [top, rd, List.append_assoc]
  have hseq_top :
      P'.pre.seq (q ++ List.replicate (P'.getInfSubstChain q hq).len 0)
        ((P'.getInfSubstChain q hq).valid_at _ (le_refl _)) =
      st.inf.pre.seq ((top ++ [j] ++ (a :: rest'')) ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)) := by
    refine (stepSeq_rewritten_two hSA hAt st _ htop_tk hrw htop_dr).trans ?_
    simp only [top, rd, List.append_assoc]
  have har_top :
      P'.pre.arity (q ++ List.replicate (P'.getInfSubstChain q hq).len 0)
        ((P'.getInfSubstChain q hq).valid_at _ (le_refl _)) =
      st.inf.pre.arity ((top ++ [j] ++ (a :: rest'')) ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)) := by
    refine (stepArity_rewritten_two hSA hAt st _ htop_tk hrw htop_dr).trans ?_
    simp only [top, rd, List.append_assoc]
  refine ⟨by rw [hrule_top]; exact hkind_old, by rw [har_top]; exact har_old, ?_, ?_⟩
  · intro c
    have hc : c.val < st.inf.pre.arity
        ((top ++ [j] ++ (a :: rest'')) ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)) := Nat.lt_of_lt_of_eq c.isLt har_top
    have htkc : ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [c.val]).take d =
        q.take d := by rw [List.append_assoc]; exact List.take_append_of_le_length hlen
    have hdrc : ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [c.val]).drop d =
        j :: 0 :: (a :: (rest'' ++ List.replicate chI_old.len 0 ++ [c.val])) := by
      rw [List.append_assoc, List.drop_append_of_le_length hlen, hdrop]
      simp only [List.cons_append, List.append_assoc]
      exact congrArg (fun l => j :: 0 :: a :: (rest'' ++ (l ++ [c.val]))) hrep_eq
    refine (stepF_rewritten_two_cons hSA hAt st _ htkc hrw hdrc).trans ?_
    simpa [top, rd, List.append_assoc] using hf_ch_old ⟨c.val, hc⟩
  · intro c a_u a_v b_c prog hau hau_eq hts
    have hc := Nat.lt_of_lt_of_eq c.isLt har_top
    refine lift_trace_step (h₁₂ := har_top) (h₂₃ := har_old) c
      (htr_old ⟨c.val, hc⟩ a_u a_v b_c prog hau hau_eq) hrule_top hseq_top ?_ ?_ ?_ hts
    · intro i
      rw [InfPreProof.prems_apply, InfPreProof.prems_apply]
      have htki : ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [i.val]).take d =
          q.take d := by rw [List.append_assoc]; exact List.take_append_of_le_length hlen
      have hdri : ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [i.val]).drop d =
          j :: 0 :: (a :: (rest'' ++ List.replicate chI_old.len 0 ++ [i.val])) := by
        rw [List.append_assoc, List.drop_append_of_le_length hlen, hdrop]
        simp only [List.cons_append, List.append_assoc]
        exact congrArg (fun l => j :: 0 :: a :: (rest'' ++ (l ++ [i.val]))) hrep_eq
      have hvi : stepValid hSA hAt st
          ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [i.val]) :=
        (P'.pre.valid_child _ _ i.val).2 i.isLt
      refine (stepSeq_rewritten_two hSA hAt st hvi htki hrw hdri).trans ?_
      simp only [top, rd, chI_old, List.cons_append, List.append_assoc, Fin.val_cast]
    · intro a_top ha_top_eq
      rw [huniq.2, hcs_eq, ha_top_eq, stepSigma_rewritten_two hSA hAt st hq rfl hrw hdrop]
    · have htkc : ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [c.val]).take d =
          q.take d := by rw [List.append_assoc]; exact List.take_append_of_le_length hlen
      have hdrc : ((q ++ List.replicate (P'.getInfSubstChain q hq).len 0) ++ [c.val]).drop d =
          j :: 0 :: (a :: (rest'' ++ List.replicate chI_old.len 0 ++ [c.val])) := by
        rw [List.append_assoc, List.drop_append_of_le_length hlen, hdrop]
        simp only [List.cons_append, List.append_assoc]
        exact congrArg (fun l => j :: 0 :: a :: (rest'' ++ (l ++ [c.val]))) hrep_eq
      refine (stepSigma_rewritten_two hSA hAt st
        ((P'.pre.valid_child _ _ c.val).2 c.isLt) htkc hrw hdrc).trans ?_
      simp only [top, rd, chI_old, List.cons_append, List.append_assoc]

/-- Case 3b of `rule_corr`: `q` is in the untouched region (`¬ IsRewritten st (q.take d)`). -/
private theorem step_rule_corr_untouched (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) (q : List ℕ) (hq : (stepInfProof hSA hAt st).pre.valid q)
    (u : List ℕ) (hf : stepF hSA hAt st q hq = some u)
    (hrw : ¬ IsRewritten st (q.take d)) :
    StepRuleCorrProp hSA hAt st q hq u hf := by
  dsimp only [StepRuleCorrProp]
  set P' := stepInfProof hSA hAt st
  have hq_old := (stepValid_of_not_rewritten hSA hAt st hrw).mp hq
  have hf_old : st.f q hq_old = some u := by
    rwa [stepF_of_not_rewritten hSA hAt st hq hrw] at hf
  rcases st.rule_corr q hq_old u hf_old with ⟨hkind_old, har_old, hf_ch_old, htr_old⟩
  set chI_old := st.inf.getInfSubstChain q hq_old
  have hnot_ext : ∀ k ≤ chI_old.len, ¬ IsRewritten st ((q ++ List.replicate k 0).take d) := by
    intro k hk
    by_cases hqd : q.length < d
    · have hns := (InfPreProof.noSubstBelow_iff _ _).mp st.no_subst q hq_old hqd
      have h0 : chI_old.len = 0 := by
        by_contra hpos; have hs := chI_old.is_subst 0 (by omega); simp [hns] at hs
      have hk0 : k = 0 := by omega
      subst hk0; simpa using hrw
    · rw [List.take_append_of_le_length (by omega)]; exact hrw
  let ch_new : InfSubstChain P'.pre q hq :=
    { len := chI_old.len
      valid_at := fun k hk =>
        (stepValid_of_not_rewritten hSA hAt st (hnot_ext k hk)).mpr (chI_old.valid_at k hk)
      is_subst := fun k hk => by
        have hvk : stepValid hSA hAt st (q ++ List.replicate k 0) :=
          (stepValid_of_not_rewritten hSA hAt st (hnot_ext k (le_of_lt hk))).mpr
            (chI_old.valid_at k (le_of_lt hk))
        change (S.asSubst (stepRule hSA hAt st _ hvk)).isSome = true
        rw [stepRule_of_not_rewritten hSA hAt st hvk (hnot_ext k (le_of_lt hk))]
        exact chI_old.is_subst k hk
      end_non_subst := by
        have hvend : stepValid hSA hAt st (q ++ List.replicate chI_old.len 0) :=
          (stepValid_of_not_rewritten hSA hAt st (hnot_ext chI_old.len (le_refl _))).mpr
            (chI_old.valid_at chI_old.len (le_refl _))
        change S.asSubst (stepRule hSA hAt st _ hvend) = none
        rw [stepRule_of_not_rewritten hSA hAt st hvend (hnot_ext chI_old.len (le_refl _))]
        exact chI_old.end_non_subst }
  have huniq := InfSubstChain.unique (P'.getInfSubstChain q hq) ch_new
  have hlen_ch : (P'.getInfSubstChain q hq).len = chI_old.len := huniq.1
  have hcs_eq : ch_new.chainSubst = chI_old.chainSubst := by
    rw [ch_new.chainSubst_eq_substFrom, chI_old.chainSubst_eq_substFrom]
    have hgo : ∀ m k (hk : k ≤ chI_old.len), chI_old.len - k = m →
        ch_new.substFrom k hk = chI_old.substFrom k hk := by
      intro m
      induction m with
      | zero =>
        intro k hk hdiff
        have hk' : k = chI_old.len := by omega
        subst hk'
        rw [ch_new.substFrom_end, chI_old.substFrom_end]
      | succ m ihm =>
        intro k hk hdiff
        have hlt : k < chI_old.len := by omega
        rw [ch_new.substFrom_step hlt, chI_old.substFrom_step hlt, ihm (k + 1) hlt (by omega)]
        congr 1
        have hvk : stepValid hSA hAt st (q ++ List.replicate k 0) := ch_new.valid_at k hk
        change (S.asSubst (stepRule hSA hAt st _ hvk)).getD _ = _
        rw [stepRule_of_not_rewritten hSA hAt st hvk (hnot_ext k (le_of_lt hlt))]
    exact hgo chI_old.len 0 (Nat.zero_le _) (Nat.sub_zero _)
  have hnot_top : ¬ IsRewritten st ((q ++ List.replicate chI_old.len 0).take d) :=
    hnot_ext chI_old.len (le_refl _)
  have htop_eq : q ++ List.replicate (P'.getInfSubstChain q hq).len 0 =
      q ++ List.replicate chI_old.len 0 := by rw [hlen_ch]
  have htop_base : ∀ (t : List ℕ) (ht : P'.pre.valid t),
      t = q ++ List.replicate chI_old.len 0 →
      P'.pre.rule t ht = st.inf.pre.rule (q ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)) ∧
      P'.pre.seq t ht = st.inf.pre.seq (q ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)) ∧
      P'.pre.arity t ht = st.inf.pre.arity (q ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)) := by
    rintro _ ht rfl
    exact ⟨stepRule_of_not_rewritten hSA hAt st ht hnot_top,
      stepSeq_of_not_rewritten hSA hAt st ht hnot_top,
      stepArity_of_not_rewritten hSA hAt st ht hnot_top⟩
  have htop_props := htop_base _ ((P'.getInfSubstChain q hq).valid_at _ (le_refl _)) htop_eq
  have hrule_top := htop_props.1
  have hseq_top := htop_props.2.1
  have har_top := htop_props.2.2
  have hchild_base : ∀ (t : List ℕ) (_ : t = q ++ List.replicate chI_old.len 0)
      (c : ℕ) (hc : c < st.inf.pre.arity (q ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)))
      (hvc : P'.pre.valid (t ++ [c])),
      stepF hSA hAt st (t ++ [c]) hvc =
        st.f ((q ++ List.replicate chI_old.len 0) ++ [c]) ((st.inf.pre.valid_child _ _ c).2 hc) ∧
      stepSigma hSA hAt st (t ++ [c]) hvc =
        st.σ ((q ++ List.replicate chI_old.len 0) ++ [c]) ((st.inf.pre.valid_child _ _ c).2 hc) ∧
      P'.pre.seq (t ++ [c]) hvc =
        st.inf.pre.seq ((q ++ List.replicate chI_old.len 0) ++ [c])
          ((st.inf.pre.valid_child _ _ c).2 hc) := by
    rintro _ rfl c hc hvc
    by_cases hrw_c : IsRewritten st (((q ++ List.replicate chI_old.len 0) ++ [c]).take d)
    · have hlt_top : (q ++ List.replicate chI_old.len 0).length < d := by
        by_contra hge
        rw [List.take_append_of_le_length (by omega)] at hrw_c
        exact hnot_top hrw_c
      have hlen_c : ((q ++ List.replicate chI_old.len 0) ++ [c]).length = d := by
        have h1 := hrw_c.1; rw [List.length_take] at h1; simp at h1 hlt_top ⊢; omega
      have htk : ((q ++ List.replicate chI_old.len 0) ++ [c]).take d =
          (q ++ List.replicate chI_old.len 0) ++ [c] := List.take_of_length_le hlen_c.le
      have hdr : ((q ++ List.replicate chI_old.len 0) ++ [c]).drop d = [] :=
        List.drop_eq_nil_of_le hlen_c.le
      have hrw_c' : IsRewritten st ((q ++ List.replicate chI_old.len 0) ++ [c]) := htk ▸ hrw_c
      exact ⟨stepF_rewritten_nil hSA hAt st hvc htk hrw_c' hdr,
        stepSigma_rewritten_nil hSA hAt st hvc htk hrw_c' hdr,
        stepSeq_rewritten_nil hSA hAt st hvc htk hrw_c' hdr⟩
    · exact ⟨stepF_of_not_rewritten hSA hAt st hvc hrw_c,
        stepSigma_of_not_rewritten hSA hAt st hvc hrw_c,
        stepSeq_of_not_rewritten hSA hAt st hvc hrw_c⟩
  refine ⟨by rw [hrule_top]; exact hkind_old, by rw [har_top]; exact har_old, ?_, ?_⟩
  · intro c
    have hc : c.val < st.inf.pre.arity (q ++ List.replicate chI_old.len 0)
        (chI_old.valid_at _ (le_refl _)) := Nat.lt_of_lt_of_eq c.isLt har_top
    rw [(hchild_base _ htop_eq c.val hc _).1]
    exact hf_ch_old ⟨c.val, hc⟩
  · intro c a_u a_v b_c prog hau hau_eq hts
    have hc := Nat.lt_of_lt_of_eq c.isLt har_top
    refine lift_trace_step (h₁₂ := har_top) (h₂₃ := har_old) c
      (htr_old ⟨c.val, hc⟩ a_u a_v b_c prog hau hau_eq) hrule_top hseq_top
      (fun i => by
        rw [InfPreProof.prems_apply, InfPreProof.prems_apply]
        exact (hchild_base _ htop_eq i.val (Nat.lt_of_lt_of_eq i.isLt har_top) _).2.2)
      (fun _ ha_top_eq => by
        rw [huniq.2, hcs_eq, ha_top_eq, stepSigma_of_not_rewritten hSA hAt st hq hrw])
      (hchild_base _ htop_eq c.val hc _).2.1 hts

/-- Complete inductive step `LiftedState P d → LiftedState P (d + 1)`. -/
noncomputable def liftedStateStep (hSA : S.SatisfiesSubstApp) (hAt : P.pre.AllSubstAtomic)
    (st : LiftedState P d) : LiftedState P (d + 1) where
  inf := stepInfProof hSA hAt st
  concl_eq := by
    rw [InfPreProof.conclusion_eq, ← st.concl_eq, InfPreProof.conclusion_eq]
    by_cases hrw : IsRewritten st (([] : List ℕ).take d)
    · have htk : ([] : List ℕ).take d = [] := List.take_nil
      exact stepSeq_rewritten_nil hSA hAt st _ htk (htk ▸ hrw) List.drop_nil
    · exact stepSeq_of_not_rewritten hSA hAt st _ hrw
  no_subst := (InfPreProof.noSubstBelow_iff _ _).mpr fun q hq hlt => by
    by_cases hqd : q.length < d
    · have hnot := isRewritten_take_lt_false st hqd
      change S.asSubst (stepRule hSA hAt st q hq) = none
      rw [stepRule_of_not_rewritten hSA hAt st hq hnot]
      exact (InfPreProof.noSubstBelow_iff _ _).mp st.no_subst q _ hqd
    · have hqeq : q.length = d := by omega
      have htk : q.take d = q := List.take_of_length_le hqeq.le
      have hdr : q.drop d = [] := List.drop_eq_nil_of_le hqeq.le
      by_cases hrw : IsRewritten st (q.take d)
      · change S.asSubst (stepRule hSA hAt st q hq) = none
        rw [stepRule_rewritten_nil hSA hAt st hq rfl hrw hdr]
        exact (getRewriteData hSA hAt st (q.take d) hrw).non_subst
      · change S.asSubst (stepRule hSA hAt st q hq) = none
        rw [stepRule_of_not_rewritten hSA hAt st hq hrw]
        have hq_old := (stepValid_of_not_rewritten hSA hAt st hrw).mp hq
        cases hs : S.asSubst (st.inf.pre.rule q hq_old) with
        | none => rfl
        | some θ => exfalso; apply hrw; rw [htk]; exact ⟨hqeq, hq_old, by simp [hs]⟩
  fv_sub q hq := by
    by_cases hrw : IsRewritten st (q.take d)
    · set rd := getRewriteData hSA hAt st (q.take d) hrw
      cases hdrop : q.drop d with
      | nil =>
        change S.fv (stepSeq hSA hAt st q hq) ⊆ P.pre.fv
        rw [stepSeq_rewritten_nil hSA hAt st hq rfl hrw hdrop]
        exact st.fv_sub _ _
      | cons j rest =>
        cases rest with
        | nil =>
          change S.fv (stepSeq hSA hAt st q hq) ⊆ P.pre.fv
          rw [stepSeq_rewritten_one hSA hAt st hq rfl hrw hdrop]
          intro x hx
          have hsub := rd.θs_fv ⟨j, (stepValid_rewritten_one hSA hAt st rfl hrw hdrop).mp hq⟩ hx
          rw [← rd.chI.seq_eq_chainSubst] at hsub
          rcases Finset.mem_union.mp hsub with h₁ | h₂
          · rcases Finset.mem_union.mp h₁ with h₁a | h₁b
            · exact st.fv_sub _ _ h₁a
            · rw [InfPreProof.prems_apply] at h₁b
              exact st.fv_sub _ _ h₁b
          · exact st.fv_sub _ _ h₂
        | cons c rest' =>
          cases c with
          | zero =>
            change S.fv (stepSeq hSA hAt st q hq) ⊆ P.pre.fv
            rw [stepSeq_rewritten_two hSA hAt st hq rfl hrw hdrop]
            exact st.fv_sub _ _
          | succ _ => exact False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
    · change S.fv (stepSeq hSA hAt st q hq) ⊆ P.pre.fv
      rw [stepSeq_of_not_rewritten hSA hAt st hq hrw]
      exact st.fv_sub _ _
  subst_sub q hq θ hsub := by
    by_cases hrw : IsRewritten st (q.take d)
    · set rd := getRewriteData hSA hAt st (q.take d) hrw
      cases hdrop : q.drop d with
      | nil =>
        change S.asSubst (stepRule hSA hAt st q hq) = some θ at hsub
        rw [stepRule_rewritten_nil hSA hAt st hq rfl hrw hdrop, rd.non_subst] at hsub
        cases hsub
      | cons j rest =>
        cases rest with
        | nil =>
          change S.asSubst (stepRule hSA hAt st q hq) = some θ at hsub
          rw [stepRule_rewritten_one hSA hAt st hq rfl hrw hdrop, S.asSubst_mkSubst] at hsub
          have hθ := Option.some.inj hsub
          subst hθ
          exact rewriteData_θs_psc hSA hAt st (q.take d) hrw
            ⟨j, (stepValid_rewritten_one hSA hAt st rfl hrw hdrop).mp hq⟩
        | cons c rest' =>
          cases c with
          | zero =>
            change S.asSubst (stepRule hSA hAt st q hq) = some θ at hsub
            rw [stepRule_rewritten_two hSA hAt st hq rfl hrw hdrop] at hsub
            exact st.subst_sub _ _ θ hsub
          | succ _ => exact False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
    · change S.asSubst (stepRule hSA hAt st q hq) = some θ at hsub
      rw [stepRule_of_not_rewritten hSA hAt st hq hrw] at hsub
      exact st.subst_sub _ _ θ hsub
  f := stepF hSA hAt st
  σ := stepSigma hSA hAt st
  f_root := by
    by_cases hrw : IsRewritten st (([] : List ℕ).take d)
    · have htk : ([] : List ℕ).take d = [] := List.take_nil
      exact (stepF_rewritten_nil hSA hAt st _ htk (htk ▸ hrw) List.drop_nil).trans st.f_root
    · exact (stepF_of_not_rewritten hSA hAt st _ hrw).trans st.f_root
  f_none_iff := stepF_none_iff hSA hAt st
  f_mem := stepF_mem hSA hAt st
  σ_mem q hq u hf := by
    by_cases hrw : IsRewritten st (q.take d)
    · cases hdrop : q.drop d with
      | nil =>
        rw [stepF_rewritten_nil hSA hAt st hq rfl hrw hdrop] at hf
        rw [stepSigma_rewritten_nil hSA hAt st hq rfl hrw hdrop]
        exact st.σ_mem _ _ u hf
      | cons j rest =>
        cases rest with
        | nil =>
          rw [stepF_rewritten_one hSA hAt st hq rfl hrw hdrop] at hf
          rw [stepSigma_rewritten_one hSA hAt st hq rfl hrw hdrop]
          have hj := (stepValid_rewritten_one hSA hAt st rfl hrw hdrop).mp hq
          have hθ_psc := rewriteData_θs_psc hSA hAt st (q.take d) hrw ⟨j, hj⟩
          rcases st.σ_mem _ _ u hf with ⟨hid, _⟩ | hσ_psc
          · rw [hid, Subst.id_comp]; exact Or.inr hθ_psc
          · exact Or.inr (.comp hσ_psc hθ_psc)
        | cons c rest' =>
          cases c with
          | zero =>
            cases rest' with
            | nil => rw [stepF_rewritten_two_nil hSA hAt st hq rfl hrw hdrop] at hf; cases hf
            | cons _ _ =>
              rw [stepF_rewritten_two_cons hSA hAt st hq rfl hrw hdrop] at hf
              rw [stepSigma_rewritten_two hSA hAt st hq rfl hrw hdrop]
              exact st.σ_mem _ _ u hf
          | succ _ => exact False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
    · rw [stepF_of_not_rewritten hSA hAt st hq hrw] at hf
      rw [stepSigma_of_not_rewritten hSA hAt st hq hrw]
      exact st.σ_mem _ _ u hf
  seq_eq q hq u hf := by
    by_cases hrw : IsRewritten st (q.take d)
    · cases hdrop : q.drop d with
      | nil =>
        rw [stepF_rewritten_nil hSA hAt st hq rfl hrw hdrop] at hf
        change stepSeq hSA hAt st q hq = _
        rw [stepSeq_rewritten_nil hSA hAt st hq rfl hrw hdrop,
          stepSigma_rewritten_nil hSA hAt st hq rfl hrw hdrop]
        exact st.seq_eq _ _ u hf
      | cons j rest =>
        cases rest with
        | nil =>
          rw [stepF_rewritten_one hSA hAt st hq rfl hrw hdrop] at hf
          change stepSeq hSA hAt st q hq = _
          rw [stepSeq_rewritten_one hSA hAt st hq rfl hrw hdrop,
            stepSigma_rewritten_one hSA hAt st hq rfl hrw hdrop,
            InfPreProof.prems_apply, st.seq_eq _ _ u hf, S.substSeq_comp]
        | cons c rest' =>
          cases c with
          | zero =>
            cases rest' with
            | nil => rw [stepF_rewritten_two_nil hSA hAt st hq rfl hrw hdrop] at hf; cases hf
            | cons _ _ =>
              rw [stepF_rewritten_two_cons hSA hAt st hq rfl hrw hdrop] at hf
              change stepSeq hSA hAt st q hq = _
              rw [stepSeq_rewritten_two hSA hAt st hq rfl hrw hdrop,
                stepSigma_rewritten_two hSA hAt st hq rfl hrw hdrop]
              exact st.seq_eq _ _ u hf
          | succ _ => exact False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
    · rw [stepF_of_not_rewritten hSA hAt st hq hrw] at hf
      change stepSeq hSA hAt st q hq = _
      rw [stepSeq_of_not_rewritten hSA hAt st hq hrw,
        stepSigma_of_not_rewritten hSA hAt st hq hrw]
      exact st.seq_eq _ _ u hf
  rule_corr q hq u hf := by
    by_cases hrw : IsRewritten st (q.take d)
    · cases hdrop : q.drop d with
      | nil => exact step_rule_corr_rewritten hSA hAt st q hq u hf hrw hdrop
      | cons j rest =>
        cases rest with
        | nil => exact step_rule_corr_child hSA hAt st q hq u hf hrw hdrop
        | cons c rest' =>
          cases c with
          | zero =>
            cases rest' with
            | nil =>
              rw [stepF_rewritten_two_nil hSA hAt st hq rfl hrw hdrop] at hf; cases hf
            | cons a rest'' =>
              exact step_rule_corr_deep hSA hAt st q hq u hf hrw hdrop
          | succ _ => exact False.elim (stepValid_rewritten_bad hSA hAt st rfl hrw hdrop hq)
    · exact step_rule_corr_untouched hSA hAt st q hq u hf hrw

end LiftStepCorr

section MainLemma5

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}

/-- Recursive construction of `LiftedState P d` for any depth `d : ℕ`. -/
noncomputable def liftedState (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) : (d : ℕ) → LiftedState P d
  | 0 => liftedStateZero P
  | d + 1 => liftedStateStep hSA hAt (liftedState hSA P hAt d)

/-- Lemma 5 (`lemm: promega to prd`, `main.tex:698-718`):
For every depth `d : ℕ` and atomic cyclic proof `P`, there exists an infinitary proof `Pr_d^ω`
containing no `(Subst)` rule until at least depth `d`, with `FV(Pr_d^ω) ⊆ FV(P)`,
`Θ(Pr_d^ω) ⊆ PSClosure Θ(P) FV(P)`, and a correspondence map `f_d^ω` preserving conclusions,
substitution instances (up to `Subst.id` when `Θ(P) = ∅`), rules, and traces. -/
theorem lift_subst_to_depth (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) (d : ℕ) : Nonempty (LiftedState P d) :=
  ⟨liftedState hSA P hAt d⟩

/-- Lemma 5 (`lemm: promega to prd`) with literal `PSClosure` membership whenever
`Θ(P).Nonempty` (ruling out the degenerate `Θ(P) = ∅` case where `PSClosure ∅ X = ∅`). -/
theorem lift_subst_to_depth_nonempty_theta (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) (hΘ : P.pre.prsubst.Nonempty) (d : ℕ) :
    ∃ st : LiftedState P d,
      ∀ p hp u, st.f p hp = some u →
        PSClosure P.pre.prsubst P.pre.fv (st.σ p hp) ∧
        st.inf.pre.seq p hp = S.substSeq (P.pre.seq u) (st.σ p hp) := by
  refine ⟨liftedState hSA P hAt d, fun p hp u hf => ?_⟩
  refine ⟨?_, (liftedState hSA P hAt d).seq_eq p hp u hf⟩
  rcases (liftedState hSA P hAt d).σ_mem p hp u hf with ⟨_, hempty⟩ | hpsc
  · exfalso
    rcases hΘ with ⟨θ, hθ⟩
    rw [hempty] at hθ
    exact hθ
  · exact hpsc

end MainLemma5

end Papers.arxiv_2510_14749
