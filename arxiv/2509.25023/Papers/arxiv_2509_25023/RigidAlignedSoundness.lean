module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Baumgartner, Temur Kutsia,
   "Generalization of Variadic Structures with Binders: A Tool for Structural Code Comparison",
   arXiv:2509.25023, https://arxiv.org/abs/2509.25023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25023.RigidSoundness

/-!
# Rigid Variadic Nominal Anti-Unification (`VNAU_R`): Rigid Soundness

This module formalizes rigid soundness (`vnaur_rigid_soundness`, Definition 3) for the `VNAU_R`
calculus of Section 5 of Baumgartner and Kutsia (`arXiv:2509.25023`).

## Main results

- `vnaur_rigid_soundness`: under a maximal rigidity function `R` (such as `rlcs`), every final
  `VNAU_R` derivation without blocked abstraction pairs produces an `A`-based `R`-generalization.
-/

public section

namespace Papers.arxiv_2509_25023

section VNAURAlignedSoundness

variable {Atom Func IVar HVar : Type*}

private theorem noConsecSusp_permActHedge (π : AtomPerm Atom) :
    ∀ w : Hedge Atom Func IVar HVar, NoConsecSusp w → NoConsecSusp (permActHedge π w) := by
  intro w
  induction w with
  | nil => intro _; simp
  | cons r₁ rest ih =>
    rcases rest with _ | ⟨r₂, rest'⟩
    · intro _; simp
    · intro hno
      rw [noConsecSusp_cons_cons] at hno
      simp only [permActHedge_cons, noConsecSusp_cons_cons]
      have hsusp : ∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
          (permActElem π r).isSuspension ↔ r.isSuspension := fun r ↦ by
        cases r with
        | hvar _ _ => simp
        | term t => cases t <;> simp
      exact ⟨fun ⟨a, b⟩ ↦ hno.1 ⟨(hsusp r₁).mp a, (hsusp r₂).mp b⟩,
        by simpa [permActHedge_cons] using ih hno.2⟩

private theorem stripSusp_permActHedge (π : AtomPerm Atom) :
    ∀ w : Hedge Atom Func IVar HVar,
      stripSusp (permActHedge π w) = (stripSusp w).map (permActTerm π) := by
  intro w
  induction w with
  | nil => simp
  | cons r rest ih =>
    cases r with
    | hvar _ _ => simp [ih]
    | term t => cases t <;> simp [ih]

private theorem isRAlignedWith_empty_props [DecidableEq Atom]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {Δ Δ' : FreshCtx Atom IVar HVar} {σ₁ σ₂ : Subst Atom Func IVar HVar}
    {s q w : Hedge Atom Func IVar HVar}
    (h : IsRAlignedWith A R Δ Δ' σ₁ σ₂ s q w)
    (hemp : ∀ al ∈ R.aligns (hseq s) (hseq q), al = []) :
    NoConsecSusp w ∧ stripSusp w = [] ∧ w.length ≤ 1 := by
  have hlen_le : ∀ u : Hedge Atom Func IVar HVar,
      NoConsecSusp u → stripSusp u = [] → u.length ≤ 1 := by
    intro u hno hstr
    rcases u with _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩
    · simp
    · simp
    · have hs1 : r₁.isSuspension := by
        cases r₁ with
        | hvar _ _ => trivial
        | term t => cases t with | ivar _ _ => trivial | _ => simp at hstr
      have hs2 : r₂.isSuspension := by
        have hstr' : stripSusp (r₂ :: rest) = [] := by
          cases r₁ with
          | hvar _ _ => simpa using hstr
          | term t => cases t with | ivar _ _ => simpa using hstr | _ => simp at hstr
        cases r₂ with
        | hvar _ _ => trivial
        | term t => cases t with | ivar _ _ => trivial | _ => simp at hstr'
      rw [noConsecSusp_cons_cons] at hno
      exact (hno.1 ⟨hs1, hs2⟩).elim
  cases h with
  | empty _ _ _ _ hno hstr _ _ => exact ⟨hno, hstr, hlen_le w hno hstr⟩
  | aligned _ _ _ al hal hno hlen _ _ _ _ =>
    have hal0 : al = [] := hemp al hal
    have hstr : stripSusp w = [] := List.eq_nil_of_length_eq_zero (by simp [hlen, hal0])
    exact ⟨hno, hstr, hlen_le w hno hstr⟩

private theorem singleton_rigid_align
    {R : RigidityFn Atom Func IVar HVar} (hmax : IsMaximalRigidity R)
    {r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)}
    (hhd : headElem r₁ = headElem r₂) (hrig : (headElem r₁).isRigid) :
    [(0, 0)] ∈ R.aligns (hseq [r₁]) (hseq [r₂]) := by
  have hmatch : HasRigidMatch (hseq [r₁]) (hseq [r₂]) :=
    hasRigidMatch_iff.mpr ⟨headElem r₁, by simp, by simp [hhd], hrig⟩
  rcases (isMaximalRigidity_iff.mp hmax).2 (hseq [r₁]) (hseq [r₂]) hmatch with ⟨al, hal, hne⟩
  have hval := isAlignment_iff.mp (R.valid (hseq [r₁]) (hseq [r₂]) al hal)
  rcases al with _ | ⟨p, rest⟩
  · exact (hne rfl).elim
  · rcases hval.2.2 p (List.mem_cons_self ..) with ⟨h1, h2, _, _⟩
    simp only [hseq_cons, hseq_nil, List.length_singleton, Nat.lt_one_iff] at h1 h2
    have hp : p = (0, 0) := Prod.ext h1 h2
    have hrest : rest = [] := by
      rcases rest with _ | ⟨q, _⟩
      · rfl
      · have hpw := hval.1
        simp only [List.map_cons, List.pairwise_cons] at hpw
        have hlt := hpw.1 q.1 (by simp)
        rcases hval.2.2 q (by simp) with ⟨hq1, _, _, _⟩
        simp only [hseq_cons, hseq_nil, List.length_singleton, Nat.lt_one_iff] at hq1
        omega
    subst hp; subst hrest; exact hal

private theorem flatMap_interleaved_props :
    ∀ (n : ℕ) (ps : List (Hedge Atom Func IVar HVar))
      (hlen : ps.length = 2 * n + 1),
      (∀ k (hk : k ≤ n), (ps[2 * k]'(by omega)).length ≤ 1 ∧
        stripSusp (ps[2 * k]'(by omega)) = []) →
      (∀ k (hk : k < n), ∃ t, ps[2 * k + 1]'(by omega) = [.term t] ∧
        ¬ (HedgeElem.term t).isSuspension) →
      NoConsecSusp (ps.flatMap id) ∧
      splitByRigid (ps.flatMap id) = ps ∧
      (stripSusp (ps.flatMap id)).length = n := by
  intro n
  induction n with
  | zero =>
    intro ps hlen hgap _
    rcases ps with _ | ⟨g₀, rest⟩; · simp at hlen
    have hr : rest = [] := by simpa using hlen
    subst hr
    rcases hgap 0 (le_refl 0) with ⟨hg_len, hg_str⟩
    simp only [Nat.mul_zero, List.getElem_cons_zero] at hg_len hg_str
    have hg_cases : g₀ = [] ∨ (∃ π X, g₀ = [.hvar π X]) ∨
        (∃ π x, g₀ = [.term (.ivar π x)]) := by
      rcases g₀ with _ | ⟨r, rest'⟩
      · exact Or.inl rfl
      · have hr' : rest' = [] := by simpa using hg_len
        subst hr'
        cases r with
        | hvar π X => exact Or.inr (Or.inl ⟨π, X, rfl⟩)
        | term t =>
          cases t with
          | ivar π x => exact Or.inr (Or.inr ⟨π, x, rfl⟩)
          | atom _ | abs _ _ | app _ _ => simp at hg_str
    rcases hg_cases with rfl | ⟨π, X, rfl⟩ | ⟨π, x, rfl⟩ <;>
      exact ⟨by simp, by simp [splitByRigid_eq_aux], by simp⟩
  | succ n ih =>
    intro ps hlen hgap hmatch
    rcases ps with _ | ⟨g₀, _ | ⟨m₀, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · rcases hgap 0 (Nat.zero_le _) with ⟨hg_len, hg_str⟩
      simp only [Nat.mul_zero, List.getElem_cons_zero] at hg_len hg_str
      rcases hmatch 0 (Nat.zero_lt_succ n) with ⟨t₀, hm₀, hnt₀⟩
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero] at hm₀
      subst hm₀
      rcases ih rest (by simp at hlen; omega)
        (fun k hk ↦ by
          have h := hgap (k + 1) (Nat.add_le_add_right hk 1)
          have hidx : 2 * (k + 1) = (2 * k) + 2 := by omega
          simpa only [hidx, List.getElem_cons_succ] using h)
        (fun k hk ↦ by
          have h := hmatch (k + 1) (Nat.add_lt_add_right hk 1)
          have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
          simpa only [hidx, List.getElem_cons_succ] using h) with
        ⟨hno_r, hsp_r, hstr_r⟩
      have hg_cases : g₀ = [] ∨ (∃ π X, g₀ = [.hvar π X]) ∨
          (∃ π x, g₀ = [.term (.ivar π x)]) := by
        rcases g₀ with _ | ⟨r, rest'⟩
        · exact Or.inl rfl
        · have hr' : rest' = [] := by simpa using hg_len
          subst hr'
          cases r with
          | hvar π X => exact Or.inr (Or.inl ⟨π, X, rfl⟩)
          | term t =>
            cases t with
            | ivar π x => exact Or.inr (Or.inr ⟨π, x, rfl⟩)
            | atom _ | abs _ _ | app _ _ => simp at hg_str
      have hcons_t : NoConsecSusp (.term t₀ :: rest.flatMap id) := by
        cases hrf : rest.flatMap id with
        | nil => simp
        | cons u us =>
          rw [noConsecSusp_cons_cons]
          exact ⟨fun ⟨h1, _⟩ ↦ hnt₀ h1, hrf ▸ hno_r⟩
      have hstrip_t :
          stripSusp (.term t₀ :: rest.flatMap id) = t₀ :: stripSusp (rest.flatMap id) := by
        cases t₀ with
        | ivar _ _ => exact (hnt₀ trivial).elim
        | atom _ | abs _ _ | app _ _ => simp
      have hsplit_t : ∀ acc, splitByRigidAux acc (.term t₀ :: rest.flatMap id) =
          acc :: [.term t₀] :: splitByRigid (rest.flatMap id) := fun acc ↦ by
        cases t₀ with
        | ivar _ _ => exact (hnt₀ trivial).elim
        | atom _ | abs _ _ | app _ _ => simp [splitByRigid_eq_aux]
      have hno_all : NoConsecSusp (g₀ ++ .term t₀ :: rest.flatMap id) := by
        rcases hg_cases with rfl | ⟨π, X, rfl⟩ | ⟨π, x, rfl⟩
        · simpa using hcons_t
        · simp only [List.singleton_append, noConsecSusp_cons_cons]
          exact ⟨fun ⟨_, h2⟩ ↦ hnt₀ h2, hcons_t⟩
        · simp only [List.singleton_append, noConsecSusp_cons_cons]
          exact ⟨fun ⟨_, h2⟩ ↦ hnt₀ h2, hcons_t⟩
      have hsp_all :
          splitByRigid (g₀ ++ .term t₀ :: rest.flatMap id) = g₀ :: [.term t₀] :: rest := by
        rcases hg_cases with rfl | ⟨π, X, rfl⟩ | ⟨π, x, rfl⟩
        · rw [List.nil_append, splitByRigid_eq_aux, hsplit_t [], hsp_r]
        · simp only [List.singleton_append, splitByRigid_eq_aux, splitByRigidAux_cons_hvar,
            List.nil_append]
          rw [hsplit_t, hsp_r]
        · simp only [List.singleton_append, splitByRigid_eq_aux, splitByRigidAux_cons_ivar,
            List.nil_append]
          rw [hsplit_t, hsp_r]
      have hstr_all : stripSusp (g₀ ++ .term t₀ :: rest.flatMap id) =
          t₀ :: stripSusp (rest.flatMap id) := by
        rw [stripSusp_append, hg_str, List.nil_append, hstrip_t]
      simp only [List.flatMap_cons, id_eq, List.singleton_append]
      exact ⟨hno_all, hsp_all, by rw [hstr_all, List.length_cons, hstr_r]⟩

/-- **Rigid Soundness of `VNAU_R`** (Section 5): under a maximal rigidity function `R` (such as
`rlcs`), every final `VNAU_R` derivation `{X : l ≜ r}; ∅; ∅; id ⟹⁺ ∅; S; Γ; σ` in which no
abstraction pair was forced into `Sol-T` by atom exhaustion computes an `A`-based
`R`-generalization `⟨Γ, Xσ⟩` of `⟨Δ, l⟩` and `⟨Δ, r⟩` (Definition 3). -/
public theorem vnaur_rigid_soundness [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    (hmax : IsMaximalRigidity R)
    {X : HVar} {l r : Hedge Atom Func IVar HVar}
    {S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
    {σ : Subst Atom Func IVar HVar}
    (hl : Hedge.IsBasedOn A l) (hr : Hedge.IsBasedOn A r)
    (hXl : Var.hvar X ∉ varsHedge l) (hXr : Var.hvar X ∉ varsHedge r)
    (hderiv : VNAURDerivPlus A R Δ (State.init X l r) ⟨∅, S, Γ, σ⟩)
    (hnoBlocked : ∀ e ∈ S, ¬ (∃ a t₁ b t₂,
      e.lhs = [.term (.abs a t₁)] ∧ e.rhs = [.term (.abs b t₂)])) :
    IsRGeneralization A R ⟨Δ, l⟩ ⟨Δ, r⟩ ⟨Γ, σ.hvarMap X⟩ := by
  classical
  -- Step 1: Forward invariant on reachable states.
  have hfwd : ∀ st, VNAURDerivStar A R Δ (State.init X l r) st →
      StateInv A Δ st ∧
        (∀ e ∈ st.S,
          (∃ a t₁ b t₂, e.lhs = [.term (.abs a t₁)] ∧ e.rhs = [.term (.abs b t₂)]) ∨
          ∀ al ∈ R.aligns (hseq e.lhs) (hseq e.rhs), al = []) := by
    intro st hst
    induction hst with
    | refl =>
      exact ⟨stateInv_init (Δ := Δ) hl hr hXl hXr, fun _ h ↦ by simp at h⟩
    | @tail st₁ st₂ _ hstep ih =>
      rcases ih with ⟨hinv₁, hS₁⟩
      rcases vnaur_step_invariant_and_theta hinv₁ hstep with ⟨hinv₂, _⟩
      refine ⟨hinv₂, ?_⟩
      cases hstep with
      | triT _ | triH _ | decT _ _ _ | decR _ _ _ _ _ _ _ _ | absT _ _ _ _ _ _ => exact hS₁
      | @solT P₀ S₀ S' Γ₀ σ₀ χ r₁ r₂ _ hcond hS' =>
        intro e he
        rcases (hS' e).mp he with rfl | he0
        · by_cases habs : ∃ a t₁ b t₂, r₁ = .term (.abs a t₁) ∧ r₂ = .term (.abs b t₂)
          · rcases habs with ⟨a, t₁, b, t₂, rfl, rfl⟩
            exact Or.inl ⟨a, t₁, b, t₂, rfl, rfl⟩
          · right
            intro al hal
            have hval := isAlignment_iff.mp (R.valid (hseq [r₁]) (hseq [r₂]) al hal)
            cases al with
            | nil => rfl
            | cons p _ =>
              rcases hval.2.2 p (List.mem_cons_self ..) with ⟨h1, h2, heq, hrig⟩
              simp only [hseq_cons, hseq_nil, List.length_singleton, Nat.lt_one_iff] at h1 h2
              have hp1 : p.1 = 0 := h1; have hp2 : p.2 = 0 := h2
              simp only [hp1, hp2, hseq_cons, hseq_nil, List.getElem_cons_zero] at heq hrig
              rcases solTCond_iff.mp hcond with ⟨hs1, _⟩ | hne | hba
              · cases r₁ with
                | hvar _ _ => simp at hrig
                | term t₁ =>
                  cases t₁ with
                  | ivar _ _ => simp at hrig
                  | _ => cases hs1
              · exact (hne heq).elim
              · rcases hba with ⟨a, t₁, b, t₂, rfl, rfl, _⟩
                exact (habs ⟨a, t₁, b, t₂, rfl, rfl⟩).elim
        · exact hS₁ e he0
      | @solR P₀ S₀ S' Γ₀ σ₀ X₀ s₀ q₀ _ hcond hS' =>
        intro e he
        rcases (hS' e).mp he with rfl | he0
        · exact Or.inr (solRCond_iff.mp hcond).2.2
        · exact hS₁ e he0
      | mer h₁ h₂ _ _ _ _ =>
        intro e he
        exact hS₁ e (Finset.mem_cons_of_mem (hb := h₂) he)
      | @narT P₀ S₀ Γ₀ σ₀ X₀ t₁ t₂ x hmem _ hx =>
        intro e he
        simp only [Finset.mem_cons] at he
        rcases he with rfl | he0
        · exact hS₁ ⟨.hvar X₀, [.term t₁], [.term t₂]⟩ (Finset.mem_cons_self (h := hmem) _ _)
        · exact hS₁ e (Finset.mem_cons_of_mem (hb := hmem) he0)
  -- Step 2: Backward propagation of `hnoBlocked` to every intermediate store `st.S`.
  let stF : State Atom Func IVar HVar := ⟨∅, S, Γ, σ⟩
  have hnoBlocked_back : ∀ st, VNAURDerivStar A R Δ st stF →
      ∀ e ∈ st.S, ¬ (∃ a t₁ b t₂,
        e.lhs = [.term (.abs a t₁)] ∧ e.rhs = [.term (.abs b t₂)]) := by
    intro st htoF
    induction htoF using Relation.ReflTransGen.head_induction_on with
    | refl => exact hnoBlocked
    | @head st₁ st₂ hstep _ ih =>
      cases hstep with
      | triT _ | triH _ | decT _ _ _ | decR _ _ _ _ _ _ _ _ | absT _ _ _ _ _ _ => exact ih
      | solT _ _ hS' => intro e he; exact ih e ((hS' e).mpr (Or.inr he))
      | solR _ _ hS' => intro e he; exact ih e ((hS' e).mpr (Or.inr he))
      | @mer P S₀ Γ₀ σ₀ e₁ e₂ π h₁ h₂ _ _ hl hr =>
        intro e he habs
        simp only [Finset.mem_cons] at he
        rcases he with rfl | he1
        · rcases habs with ⟨a, t₁, b, t₂, hL, hR⟩
          have he1L : ∃ a' t₁', e₁.lhs = [.term (.abs a' t₁')] := by
            rw [hL] at hl
            rcases h1eq : e₁.lhs with _ | ⟨r₁, rs₁⟩
            · rw [h1eq] at hl; have hlen := alphaEqHedge_length hl; simp at hlen
            · rw [h1eq] at hl
              have hrs : rs₁ = [] := by
                have hlen := alphaEqHedge_length hl; simpa using hlen
              subst hrs
              cases r₁ with
              | hvar _ _ =>
                simp only [permActHedge_cons, permActHedge_nil, permActElem_hvar,
                  alphaEqHedge_cons_cons] at hl
                have := alphaEqElem_isSuspension hl.1
                simp at this
              | term u₁ =>
                simp only [permActHedge_cons, permActHedge_nil, permActElem_term,
                  alphaEqHedge_cons_cons, alphaEqElem_term_term] at hl
                rcases alphaEqTerm_eq_abs (alphaEqTerm_symm hl.1) with ⟨_, _, heq, _, _⟩
                cases u₁ with
                | abs a' t₁' => exact ⟨a', t₁', rfl⟩
                | atom _ => simp only [permActTerm_atom] at heq; cases heq
                | ivar _ _ => simp only [permActTerm_ivar] at heq; cases heq
                | app _ _ => simp only [permActTerm_app] at heq; cases heq
          have he1R : ∃ b' t₂', e₁.rhs = [.term (.abs b' t₂')] := by
            rw [hR] at hr
            rcases h2eq : e₁.rhs with _ | ⟨r₂, rs₂⟩
            · rw [h2eq] at hr; have hlen := alphaEqHedge_length hr; simp at hlen
            · rw [h2eq] at hr
              have hrs : rs₂ = [] := by
                have hlen := alphaEqHedge_length hr; simpa using hlen
              subst hrs
              cases r₂ with
              | hvar _ _ =>
                simp only [permActHedge_cons, permActHedge_nil, permActElem_hvar,
                  alphaEqHedge_cons_cons] at hr
                have := alphaEqElem_isSuspension hr.1
                simp at this
              | term u₂ =>
                simp only [permActHedge_cons, permActHedge_nil, permActElem_term,
                  alphaEqHedge_cons_cons, alphaEqElem_term_term] at hr
                rcases alphaEqTerm_eq_abs (alphaEqTerm_symm hr.1) with ⟨_, _, heq, _, _⟩
                cases u₂ with
                | abs b' t₂' => exact ⟨b', t₂', rfl⟩
                | atom _ => simp only [permActTerm_atom] at heq; cases heq
                | ivar _ _ => simp only [permActTerm_ivar] at heq; cases heq
                | app _ _ => simp only [permActTerm_app] at heq; cases heq
          rcases he1L with ⟨a', t₁', h1'⟩
          rcases he1R with ⟨b', t₂', h2'⟩
          exact ih e₁ (Finset.mem_cons_self (h := h₁) _ _) ⟨a', t₁', b', t₂', h1', h2'⟩
        · exact ih e ((Finset.mem_cons (h := h₁)).mpr he1) habs
      | @narT P S₀ Γ₀ σ₀ X₀ t₁ t₂ x hmem _ hx =>
        intro e he habs
        simp only [Finset.mem_cons] at he
        rcases he with rfl | he0
        · exact ih ⟨.ivar x, [.term t₁], [.term t₂]⟩ (Finset.mem_cons_self (h := hx) _ _) habs
        · exact ih e (Finset.mem_cons_of_mem (hb := hx) he0) habs
  -- Step 3: Backward induction along `st ⟹* stF` constructing the suffix substitution `τ`
  -- witnessing `IsRAlignedWith` for every active AUP `e ∈ st.allAUPs`.
  rcases hfwd stF hderiv.to_reflTransGen with ⟨hinvF, _⟩
  let σL := sigmaL stF.allAUPs
  let σR := sigmaR stF.allAUPs
  have hback : ∀ st, VNAURDerivStar A R Δ (State.init X l r) st →
      VNAURDerivStar A R Δ st stF →
      ∃ τ : Subst Atom Func IVar HVar,
        σ = st.subst.comp τ ∧
        (∀ e ∈ st.allAUPs,
          IsRAlignedWith A R Δ Δ σL σR e.lhs e.rhs (τ.applyVar e.var)) ∧
        (∀ e ∈ st.allAUPs, ∀ t₁ t₂,
          e.lhs = [.term t₁] → e.rhs = [.term t₂] →
          headTerm t₁ = headTerm t₂ → (headTerm t₁).isRigid →
          ∃ t : Term Atom Func IVar HVar,
            τ.applyVar e.var = [.term t] ∧ ¬ (HedgeElem.term t).isSuspension) := by
    intro st hreach htoF
    induction htoF using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rcases hfwd stF hreach with ⟨hinv0, hS0⟩
      have hwsF : ∀ a ∈ stF.allAUPs, a.IsWellSorted := fun a ha ↦
        (State.mem_allAUPs_iff.mp ha).elim (hinv0.wellSortedP a) (hinv0.wellSortedS a)
      refine ⟨Subst.id, (Subst.comp_id σ).symm, ?_, ?_⟩
      · intro e he
        have heS : e ∈ S := by
          rcases State.mem_allAUPs_iff.mp he with h1 | h2
          · simp [stF] at h1
          · exact h2
        have hemp := (hS0 e heS).elim (fun h ↦ (hnoBlocked e heS h).elim) id
        have hL : σL.applyHedge (Hedge.ofVar 1 e.var) = e.lhs := by
          have := sigmaL_applyVar_of_mem hinv0.uniqueVars hwsF he
          cases hv : e.var <;> simpa [σL, hv] using this
        have hR : σR.applyHedge (Hedge.ofVar 1 e.var) = e.rhs := by
          have := sigmaR_applyVar_of_mem hinv0.uniqueVars hwsF he
          cases hv : e.var <;> simpa [σR, hv] using this
        have hno : NoConsecSusp (Hedge.ofVar (Atom := Atom) (Func := Func) 1 e.var) := by
          cases e.var <;> simp
        have hstr : stripSusp (Hedge.ofVar (Atom := Atom) (Func := Func) 1 e.var) = [] := by
          cases e.var <;> simp
        have hid :
            Subst.id.applyVar e.var = Hedge.ofVar (Atom := Atom) (Func := Func) 1 e.var := by
          cases e.var <;> simp
        rw [hid]
        exact IsRAlignedWith.empty e.lhs e.rhs (Hedge.ofVar 1 e.var) hemp hno hstr
          (hL ▸ alphaEqHedge_refl Δ _) (hR ▸ alphaEqHedge_refl Δ _)
      · intro e he t₁ t₂ hL hR hhd hrig
        have heS : e ∈ S := by
          rcases State.mem_allAUPs_iff.mp he with h1 | h2
          · simp [stF] at h1
          · exact h2
        have hemp := (hS0 e heS).elim (fun h ↦ (hnoBlocked e heS h).elim) id
        have hal := singleton_rigid_align hmax (r₁ := .term t₁) (r₂ := .term t₂)
          (by simpa using hhd) (by simpa using hrig)
        rw [← hL, ← hR] at hal
        exact (List.cons_ne_nil _ _ (hemp _ hal)).elim
    | @head st₁ st₂ hstep hrest ih =>
      rcases hfwd st₁ hreach with ⟨hinv₁, hS₁⟩
      have hnb₁ := hnoBlocked_back st₁ (Relation.ReflTransGen.head hstep hrest)
      rcases ih (hreach.tail hstep) with ⟨τ₂, hσ₂, hal₂, hsing₂⟩
      have happly_id : ∀ v, τ₂.applyHedge (Hedge.ofVar 1 v) = τ₂.applyVar v := fun v ↦ by
        cases v <;> simp
      cases hstep with
      | @triT P₀ S₀ Γ₀ σ₀ χ a hmem =>
        let e₀ : AUP Atom Func IVar HVar := ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩
        let θ : Subst Atom Func IVar HVar := Subst.singleVarTerm χ (.atom a)
        let τ₁ := θ.comp τ₂
        have hσ₁ : σ = σ₀.comp τ₁ := by rw [hσ₂, Subst.comp_assoc]
        have hτ₁_ne : ∀ e ∈ (State.mk (P₀.cons e₀ hmem) S₀ Γ₀ σ₀).allAUPs,
            e ≠ e₀ → e ∈ (State.mk P₀ S₀ Γ₀ (σ₀.comp θ)).allAUPs ∧
              τ₁.applyVar e.var = τ₂.applyVar e.var := by
          intro e he hne
          have hmem2 : e ∈ (State.mk P₀ S₀ Γ₀ (σ₀.comp θ)).allAUPs := by
            rcases State.mem_allAUPs_iff.mp he with hP | hS
            · simp only [Finset.mem_cons] at hP
              rcases hP with rfl | hP₀
              · exact (hne rfl).elim
              · exact State.mem_allAUPs_iff.mpr (Or.inl hP₀)
            · exact State.mem_allAUPs_iff.mpr (Or.inr hS)
          have hvne : e.var ≠ χ := fun h ↦
            hne (hinv₁.uniqueVars e he e₀
              (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_self (h := hmem) _ _))) h)
          refine ⟨hmem2, ?_⟩
          rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_ne hvne, happly_id]
        have hτ₁_e₀ : τ₁.applyVar χ = [.term (.atom a)] := by
          rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_self]; simp
        refine ⟨τ₁, hσ₁, ?_, ?_⟩
        · intro e he
          by_cases h : e = e₀
          · subst h
            rw [hτ₁_e₀]
            have hal0 := singleton_rigid_align hmax
              (r₁ := .term (.atom a)) (r₂ := .term (.atom a))
              rfl (by simp)
            refine IsRAlignedWith.aligned [.term (.atom a)] [.term (.atom a)] [.term (.atom a)]
              [(0, 0)] hal0 (by simp) (by simp)
              (fun k hk ↦ by
                have hk01 : k = 0 ∨ k = 1 := by simp at hk; omega
                rcases hk01 with rfl | rfl <;>
                  simp [splitByRigid_eq_aux, alignPieces_eq_aux])
              (fun k hk ↦ by
                have hk0 : k = 0 := by simp at hk; omega
                subst hk0
                exact ⟨by simp, by simp, by simp, by simp, by simp,
                  fun _ _ h ↦ by simp at h, fun _ _ h ↦ by simp at h⟩)
              (fun k hk _ _ _ _ _ _ h _ _ ↦ by
                have hk0 : k = 0 := by simp at hk; omega
                subst hk0; simp at h)
              (fun k hk _ _ _ _ _ _ _ _ h _ _ ↦ by
                have hk0 : k = 0 := by simp at hk; omega
                subst hk0; simp at h)
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hal₂ e hm2
        · intro e he t₁ t₂ hL hR hhd hrig
          by_cases h : e = e₀
          · subst h; exact ⟨.atom a, hτ₁_e₀, by simp⟩
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hsing₂ e hm2 t₁ t₂ hL hR hhd hrig
      | @triH P₀ S₀ Γ₀ σ₀ X₀ hmem =>
        let e₀ : AUP Atom Func IVar HVar := ⟨.hvar X₀, [], []⟩
        let θ : Subst Atom Func IVar HVar := Subst.singleHVar X₀ []
        let τ₁ := θ.comp τ₂
        have hσ₁ : σ = σ₀.comp τ₁ := by rw [hσ₂, Subst.comp_assoc]
        have hτ₁_ne : ∀ e ∈ (State.mk (P₀.cons e₀ hmem) S₀ Γ₀ σ₀).allAUPs,
            e ≠ e₀ → e ∈ (State.mk P₀ S₀ Γ₀ (σ₀.comp θ)).allAUPs ∧
              τ₁.applyVar e.var = τ₂.applyVar e.var := by
          intro e he hne
          have hmem2 : e ∈ (State.mk P₀ S₀ Γ₀ (σ₀.comp θ)).allAUPs := by
            rcases State.mem_allAUPs_iff.mp he with hP | hS
            · simp only [Finset.mem_cons] at hP
              rcases hP with rfl | hP₀
              · exact (hne rfl).elim
              · exact State.mem_allAUPs_iff.mpr (Or.inl hP₀)
            · exact State.mem_allAUPs_iff.mpr (Or.inr hS)
          have hvne : e.var ≠ .hvar X₀ := fun h ↦
            hne (hinv₁.uniqueVars e he e₀
              (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_self (h := hmem) _ _))) h)
          refine ⟨hmem2, ?_⟩
          rw [Subst.applyVar_comp]
          have hθv : θ.applyVar e.var = Hedge.ofVar 1 e.var := by
            cases hv : e.var with
            | ivar z => simp [θ]
            | hvar Z =>
              have hZX : Z ≠ X₀ := fun h ↦ hvne (hv.trans (congrArg Var.hvar h))
              simp [θ, hZX]
          rw [hθv, happly_id]
        have hτ₁_e₀ : τ₁.applyVar (.hvar X₀) = [] := by
          rw [Subst.applyVar_comp]; simp [θ]
        refine ⟨τ₁, hσ₁, ?_, ?_⟩
        · intro e he
          by_cases h : e = e₀
          · subst h
            rw [hτ₁_e₀]
            have hemp :
                ∀ al ∈ R.aligns (hseq ([] : Hedge Atom Func IVar HVar)) (hseq []), al = [] := by
              intro al hal
              have hv := isAlignment_iff.mp (R.valid _ _ al hal)
              cases al with
              | nil => rfl
              | cons p _ =>
                rcases hv.2.2 p (List.mem_cons_self ..) with ⟨h1, _, _, _⟩
                simp at h1
            exact IsRAlignedWith.empty [] [] [] hemp (by simp) (by simp) (by simp) (by simp)
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hal₂ e hm2
        · intro e he t₁ t₂ hL hR hhd hrig
          by_cases h : e = e₀
          · subst h; simp [e₀] at hL
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hsing₂ e hm2 t₁ t₂ hL hR hhd hrig
      | @decT P₀ S₀ Γ₀ σ₀ χ f s₀ q₀ Y hmem hfresh hY =>
        let e₀ : AUP Atom Func IVar HVar := ⟨χ, [.term (.app f s₀)], [.term (.app f q₀)]⟩
        let eY : AUP Atom Func IVar HVar := ⟨.hvar Y, s₀, q₀⟩
        let θ : Subst Atom Func IVar HVar := Subst.singleVarTerm χ (.app f [.hvar 1 Y])
        let τ₁ := θ.comp τ₂
        have hσ₁ : σ = σ₀.comp τ₁ := by rw [hσ₂, Subst.comp_assoc]
        have hτ₁_ne : ∀ e ∈ (State.mk (P₀.cons e₀ hmem) S₀ Γ₀ σ₀).allAUPs,
            e ≠ e₀ → e ∈ (State.mk (P₀.cons eY hY) S₀ Γ₀ (σ₀.comp θ)).allAUPs ∧
              τ₁.applyVar e.var = τ₂.applyVar e.var := by
          intro e he hne
          have hmem2 : e ∈ (State.mk (P₀.cons eY hY) S₀ Γ₀ (σ₀.comp θ)).allAUPs := by
            rcases State.mem_allAUPs_iff.mp he with hP | hS
            · simp only [Finset.mem_cons] at hP
              rcases hP with rfl | hP₀
              · exact (hne rfl).elim
              · exact State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_of_mem (hb := hY) hP₀))
            · exact State.mem_allAUPs_iff.mpr (Or.inr hS)
          have hvne : e.var ≠ χ := fun h ↦
            hne (hinv₁.uniqueVars e he e₀
              (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_self (h := hmem) _ _))) h)
          refine ⟨hmem2, ?_⟩
          rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_ne hvne, happly_id]
        have hτ₁_e₀ : τ₁.applyVar χ = [.term (.app f (τ₂.hvarMap Y))] := by
          rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_self]; simp
        have hrecY : IsRAlignedWith A R Δ Δ σL σR s₀ q₀ (τ₂.hvarMap Y) := by
          have hmY : eY ∈ (State.mk (P₀.cons eY hY) S₀ Γ₀ (σ₀.comp θ)).allAUPs :=
            State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_self (h := hY) _ _))
          simpa [eY] using hal₂ eY hmY
        rcases isRAlignedWith_alphaEq hrecY with ⟨heqL_Y, heqR_Y⟩
        refine ⟨τ₁, hσ₁, ?_, ?_⟩
        · intro e he
          by_cases h : e = e₀
          · subst h
            rw [hτ₁_e₀]
            have hal0 := singleton_rigid_align hmax
              (r₁ := .term (.app f s₀)) (r₂ := .term (.app f q₀))
              rfl (by simp)
            refine IsRAlignedWith.aligned [.term (.app f s₀)] [.term (.app f q₀)]
              [.term (.app f (τ₂.hvarMap Y))] [(0, 0)] hal0 (by simp) (by simp)
              (fun k hk ↦ by
                have hk01 : k = 0 ∨ k = 1 := by simp at hk; omega
                rcases hk01 with rfl | rfl <;>
                  simp [splitByRigid_eq_aux, alignPieces_eq_aux])
              (fun k hk ↦ by
                have hk0 : k = 0 := by simp at hk; omega
                subst hk0
                refine ⟨by simp, by simp, by simp,
                  by simpa using heqL_Y, by simpa using heqR_Y,
                  fun f' w_k hfw ↦ ?_, fun _ _ h ↦ by simp at h⟩
                simp only [stripSusp_cons_app, stripSusp_nil, List.getElem_cons_zero,
                  Term.app.injEq] at hfw
                rcases hfw with ⟨rfl, rfl⟩
                exact ⟨s₀, q₀, rfl, rfl⟩)
              (fun k hk _ _ f' w_k s_k q_k hfw hs_k hq_k ↦ by
                have hk0 : k = 0 := by simp at hk; omega
                subst hk0
                simp only [stripSusp_cons_app, stripSusp_nil, List.getElem_cons_zero,
                  Term.app.injEq] at hfw
                simp only [List.getElem_cons_zero] at hs_k hq_k
                rcases hfw with ⟨rfl, rfl⟩
                injection hs_k with hs_k'; injection hs_k' with _ hs_eq
                injection hq_k with hq_k'; injection hq_k' with _ hq_eq
                subst hs_eq; subst hq_eq
                exact hrecY)
              (fun k hk _ _ _ _ _ _ _ _ h _ _ ↦ by
                have hk0 : k = 0 := by simp at hk; omega
                subst hk0; simp at h)
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hal₂ e hm2
        · intro e he t₁ t₂ hL hR hhd hrig
          by_cases h : e = e₀
          · subst h; exact ⟨.app f (τ₂.hvarMap Y), hτ₁_e₀, by simp⟩
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hsing₂ e hm2 t₁ t₂ hL hR hhd hrig
      | @decR P₀ S₀ Γ₀ σ₀ X₀ s₀ q₀ al Ys P' hmem hnsing hal hne hlen hnodup hfresh hP' =>
        let e₀ : AUP Atom Func IVar HVar := ⟨.hvar X₀, s₀, q₀⟩
        let news := decRAUPs Ys al s₀ q₀
        let θ : Subst Atom Func IVar HVar := Subst.singleHVar X₀ (Ys.map (HedgeElem.hvar 1))
        let τ₁ := θ.comp τ₂
        have hσ₁ : σ = σ₀.comp τ₁ := by rw [hσ₂, Subst.comp_assoc]
        have hval := isAlignment_iff.mp (R.valid (hseq s₀) (hseq q₀) al hal)
        have hmax_al := isMaximalAlignment_iff.mp
          ((isMaximalRigidity_iff.mp hmax).1 (hseq s₀) (hseq q₀) al hal)
        have hbnd : ∀ p ∈ al, p.1 < s₀.length ∧ p.2 < q₀.length := fun p hp ↦ by
          rcases hval.2.2 p hp with ⟨h₁, h₂, _, _⟩
          exact ⟨by simpa using h₁, by simpa using h₂⟩
        have hτ₁_ne : ∀ e ∈ (State.mk (P₀.cons e₀ hmem) S₀ Γ₀ σ₀).allAUPs,
            e ≠ e₀ → e ∈ (State.mk P' S₀ Γ₀ (σ₀.comp θ)).allAUPs ∧
              τ₁.applyVar e.var = τ₂.applyVar e.var := by
          intro e he hne0
          have hmem2 : e ∈ (State.mk P' S₀ Γ₀ (σ₀.comp θ)).allAUPs := by
            rcases State.mem_allAUPs_iff.mp he with hP | hS
            · simp only [Finset.mem_cons] at hP
              rcases hP with rfl | hP₀
              · exact (hne0 rfl).elim
              · exact State.mem_allAUPs_iff.mpr (Or.inl ((hP' e).mpr (Or.inl hP₀)))
            · exact State.mem_allAUPs_iff.mpr (Or.inr hS)
          have hvne : e.var ≠ .hvar X₀ := fun h ↦
            hne0 (hinv₁.uniqueVars e he e₀
              (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_self (h := hmem) _ _))) h)
          refine ⟨hmem2, ?_⟩
          rw [Subst.applyVar_comp]
          have hθv : θ.applyVar e.var = Hedge.ofVar 1 e.var := by
            cases hv : e.var with
            | ivar z => simp [θ]
            | hvar Z =>
              have hZX : Z ≠ X₀ := fun h ↦ hvne (hv.trans (congrArg Var.hvar h))
              simp [θ, hZX]
          rw [hθv, happly_id]
        let ps := Ys.map τ₂.hvarMap
        have hτ₁_e₀ : τ₁.applyVar (.hvar X₀) = ps.flatMap id := by
          rw [Subst.applyVar_comp]
          simp only [θ, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte, ps]
          have haux : ∀ ys : List HVar,
              τ₂.applyHedge (ys.map (HedgeElem.hvar 1)) = (ys.map τ₂.hvarMap).flatMap id := by
            intro ys
            induction ys with
            | nil => simp
            | cons Y rest ihy => simp [ihy]
          exact haux Ys
        have hps_len : ps.length = 2 * al.length + 1 := by simp [ps, hlen]
        have hmem_news : ∀ m (hm : m < 2 * al.length + 1),
            ⟨.hvar (Ys[m]'(by omega)),
              ((alignPieces al s₀ q₀)[m]'(by rw [alignPieces_length]; exact hm)).1,
              ((alignPieces al s₀ q₀)[m]'(by rw [alignPieces_length]; exact hm)).2⟩ ∈
              (State.mk P' S₀ Γ₀ (σ₀.comp θ)).allAUPs := by
          intro m hm
          have hmn : m < news.length := by rw [decRAUPs_length hlen]; exact hm
          have heq := decRAUPs_getElem (s := s₀) (q := q₀) hlen m hm
          rw [← heq]
          exact State.mem_allAUPs_iff.mpr (Or.inl ((hP' _).mpr (Or.inr (List.getElem_mem hmn))))
        have hgap_props : ∀ k (hk : k ≤ al.length),
            (ps[2 * k]'(by omega)).length ≤ 1 ∧
            stripSusp (ps[2 * k]'(by omega)) = [] ∧
            AlphaEqHedge Δ (σL.applyHedge (ps[2 * k]'(by omega)))
              ((alignPieces al s₀ q₀)[2 * k]'(by rw [alignPieces_length]; omega)).1 ∧
            AlphaEqHedge Δ (σR.applyHedge (ps[2 * k]'(by omega)))
              ((alignPieces al s₀ q₀)[2 * k]'(by rw [alignPieces_length]; omega)).2 := by
          intro k hk
          have hm : 2 * k < 2 * al.length + 1 := by omega
          have hal_k := hal₂ _ (hmem_news (2 * k) hm)
          simp only [Subst.applyVar_hvar] at hal_k
          have hno_rig : ¬ HasRigidMatch
              (hseq ((alignPieces al s₀ q₀)[2 * k]'(by rw [alignPieces_length]; omega)).1)
              (hseq ((alignPieces al s₀ q₀)[2 * k]'(by rw [alignPieces_length]; omega)).2) := by
            have hm_map := alignPieces_map headElem al s₀ q₀
            have h1 :
                hseq ((alignPieces al s₀ q₀)[2 * k]'(by rw [alignPieces_length]; omega)).1 =
                ((alignPieces al (hseq s₀) (hseq q₀))[2 * k]'(by
                  rw [alignPieces_length]; omega)).1 := by
              simp [hseq_eq_map, hm_map]
            have h2 :
                hseq ((alignPieces al s₀ q₀)[2 * k]'(by rw [alignPieces_length]; omega)).2 =
                ((alignPieces al (hseq s₀) (hseq q₀))[2 * k]'(by
                  rw [alignPieces_length]; omega)).2 := by
              simp [hseq_eq_map, hm_map]
            rw [h1, h2]
            exact hmax_al.2 k hk
          have hemp_k : ∀ al' ∈ R.aligns
              (hseq ((alignPieces al s₀ q₀)[2 * k]'(by rw [alignPieces_length]; omega)).1)
              (hseq ((alignPieces al s₀ q₀)[2 * k]'(by rw [alignPieces_length]; omega)).2),
              al' = [] := by
            intro al' hal'
            cases al' with
            | nil => rfl
            | cons p _ =>
              rcases (isAlignment_iff.mp (R.valid _ _ _ hal')).2.2 p
                (List.mem_cons_self ..) with ⟨h1, h2, heq, hrig⟩
              exact (hno_rig (hasRigidMatch_iff.mpr
                ⟨_, List.getElem_mem h1, heq ▸ List.getElem_mem h2, hrig⟩)).elim
          rcases isRAlignedWith_empty_props hal_k hemp_k with ⟨_, hstr, hle⟩
          rcases isRAlignedWith_alphaEq hal_k with ⟨heqL, heqR⟩
          simpa [ps] using ⟨hle, hstr, heqL, heqR⟩
        have hmatch_props : ∀ k (hk : k < al.length),
            ∃ t : Term Atom Func IVar HVar,
              ps[2 * k + 1]'(by omega) = [.term t] ∧
              ¬ (HedgeElem.term t).isSuspension ∧
              IsRAlignedWith A R Δ Δ σL σR
                [s₀[al[k].1]'(hbnd al[k] (List.getElem_mem hk)).1]
                [q₀[al[k].2]'(hbnd al[k] (List.getElem_mem hk)).2]
                [.term t] := by
          intro k hk
          have hm : 2 * k + 1 < 2 * al.length + 1 := by omega
          have hmem_k := hmem_news (2 * k + 1) hm
          have hodd := alignPieces_getElem_odd al s₀ q₀ hbnd k hk
          rcases hval.2.2 al[k] (List.getElem_mem hk) with ⟨hi, hj, hhd_eq, hrig⟩
          simp only [hseq_eq_map, List.getElem_map] at hhd_eq hrig
          have ht1 : ∃ t₁, s₀[al[k].1]'(hbnd al[k] (List.getElem_mem hk)).1 = .term t₁ := by
            cases h1 : s₀[al[k].1]'(hbnd al[k] (List.getElem_mem hk)).1 with
            | hvar _ _ => rw [h1] at hrig; simp at hrig
            | term t₁ => exact ⟨t₁, rfl⟩
          have ht2 : ∃ t₂, q₀[al[k].2]'(hbnd al[k] (List.getElem_mem hk)).2 = .term t₂ := by
            cases h2 : q₀[al[k].2]'(hbnd al[k] (List.getElem_mem hk)).2 with
            | hvar _ _ =>
              rw [h2] at hhd_eq; rw [hhd_eq] at hrig; simp at hrig
            | term t₂ => exact ⟨t₂, rfl⟩
          rcases ht1 with ⟨t₁, ht₁⟩; rcases ht2 with ⟨t₂, ht₂⟩
          have hhd_t : headTerm t₁ = headTerm t₂ := by
            simpa [ht₁, ht₂] using hhd_eq
          have hrig_t : (headTerm t₁).isRigid := by simpa [ht₁] using hrig
          rcases hsing₂ _ hmem_k t₁ t₂ (by simp [hodd, ht₁]) (by simp [hodd, ht₂])
            hhd_t hrig_t with ⟨t, ht_eq, hnt⟩
          have hal_k := hal₂ _ hmem_k
          simp only [Subst.applyVar_hvar] at ht_eq hal_k
          rw [hodd, ht_eq] at hal_k
          exact ⟨t, by simpa [ps] using ht_eq, hnt, hal_k⟩
        rcases flatMap_interleaved_props al.length ps hps_len
            (fun k hk ↦ ⟨(hgap_props k hk).1, (hgap_props k hk).2.1⟩)
            (fun k hk ↦ by
              rcases hmatch_props k hk with ⟨t, ht, hnt, _⟩; exact ⟨t, ht, hnt⟩) with
          ⟨hno_w, hsp_w, hstr_len⟩
        have hget_eq : ∀ {l₁ l₂ : List (Hedge Atom Func IVar HVar)} (_ : l₁ = l₂)
            (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i]'h1 = l₂[i]'h2 := by
          rintro _ _ rfl _ _ _; rfl
        have hstr_get : ∀ k (hk : k < al.length),
            [.term ((stripSusp (ps.flatMap id))[k]'(by rw [hstr_len]; exact hk))] =
              ps[2 * k + 1]'(by omega) := fun k hk ↦ by
          have h1 := splitByRigidAux_odd_eq [] (ps.flatMap id) k (by rw [hstr_len]; exact hk)
          have h2 := hget_eq hsp_w (2 * k + 1)
            (by rw [splitByRigid_length, hstr_len]; omega) (by omega)
          have h3 : (splitByRigid (ps.flatMap id))[2 * k + 1]'(by
              rw [splitByRigid_length, hstr_len]; omega) =
              [.term ((stripSusp (ps.flatMap id))[k]'(by rw [hstr_len]; exact hk))] := by
            simpa [splitByRigid_eq_aux] using h1
          exact h3.symm.trans h2
        refine ⟨τ₁, hσ₁, ?_, ?_⟩
        · intro e he
          by_cases h : e = e₀
          · subst h
            rw [hτ₁_e₀]
            refine IsRAlignedWith.aligned s₀ q₀ (ps.flatMap id) al hal hno_w hstr_len
              (fun k hk ↦ by
                have hget := hget_eq hsp_w (2 * k)
                  (by rw [splitByRigid_length, hstr_len]; omega) (by omega)
                rw [hget]
                exact ⟨(hgap_props k hk).2.2.1, (hgap_props k hk).2.2.2⟩)
              ?_ ?_ ?_
            · intro k hk
              rcases hmatch_props k hk with ⟨t, ht_eq, hnt, hal_k⟩
              have ht_str : (stripSusp (ps.flatMap id))[k]'(by rw [hstr_len]; exact hk) = t := by
                have h1 := hstr_get k hk
                rw [ht_eq, List.cons.injEq, HedgeElem.term.injEq] at h1
                exact h1.1
              rcases isRAlignedWith_alphaEq hal_k with ⟨heqL, heqR⟩
              have hi := (hbnd al[k] (List.getElem_mem hk)).1
              have hj := (hbnd al[k] (List.getElem_mem hk)).2
              have hhd_t : headTerm t = headElem (s₀[al[k].1]'hi) := by
                have h1 := hseq_eq_of_alphaEq heqL
                simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyHedge_nil,
                  List.append_nil, hseq_cons, hseq_nil] at h1
                injection h1 with h1'
                cases t with
                | ivar _ _ => exact (hnt trivial).elim
                | atom _ | abs _ _ | app _ _ =>
                  simpa using h1'
              refine ⟨hi, hj, by rw [ht_str]; exact hhd_t,
                by rw [ht_str]; exact heqL, by rw [ht_str]; exact heqR, ?_, ?_⟩
              · intro f w_k hfw
                rw [ht_str] at hfw; subst hfw
                simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_app,
                  Subst.applyHedge_nil, List.append_nil] at heqL heqR
                have hL_app : ∃ s_k, s₀[al[k].1]'hi = .term (.app f s_k) := by
                  cases h1 : s₀[al[k].1]'hi with
                  | hvar _ _ => rw [h1] at heqL; simp at heqL
                  | term u₁ =>
                    rw [h1, alphaEqHedge_cons_cons, alphaEqElem_term_term] at heqL
                    rcases alphaEqTerm_eq_app heqL.1 with ⟨s_k, rfl, _⟩
                    exact ⟨s_k, rfl⟩
                have hR_app : ∃ q_k, q₀[al[k].2]'hj = .term (.app f q_k) := by
                  cases h2 : q₀[al[k].2]'hj with
                  | hvar _ _ => rw [h2] at heqR; simp at heqR
                  | term u₂ =>
                    rw [h2, alphaEqHedge_cons_cons, alphaEqElem_term_term] at heqR
                    rcases alphaEqTerm_eq_app heqR.1 with ⟨q_k, rfl, _⟩
                    exact ⟨q_k, rfl⟩
                rcases hL_app with ⟨s_k, hs_k⟩; rcases hR_app with ⟨q_k, hq_k⟩
                exact ⟨s_k, q_k, hs_k, hq_k⟩
              · intro a w_k haw
                rw [ht_str] at haw; subst haw
                simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_abs,
                  Subst.applyHedge_nil, List.append_nil] at heqL heqR
                have hL_abs : ∃ b s_k, s₀[al[k].1]'hi = .term (.abs b s_k) := by
                  cases h1 : s₀[al[k].1]'hi with
                  | hvar _ _ => rw [h1] at heqL; simp at heqL
                  | term u₁ =>
                    rw [h1, alphaEqHedge_cons_cons, alphaEqElem_term_term] at heqL
                    rcases alphaEqTerm_eq_abs heqL.1 with ⟨b, s_k, rfl, _, _⟩
                    exact ⟨b, s_k, rfl⟩
                have hR_abs : ∃ b' q_k, q₀[al[k].2]'hj = .term (.abs b' q_k) := by
                  cases h2 : q₀[al[k].2]'hj with
                  | hvar _ _ => rw [h2] at heqR; simp at heqR
                  | term u₂ =>
                    rw [h2, alphaEqHedge_cons_cons, alphaEqElem_term_term] at heqR
                    rcases alphaEqTerm_eq_abs heqR.1 with ⟨b', q_k, rfl, _, _⟩
                    exact ⟨b', q_k, rfl⟩
                rcases hL_abs with ⟨b, s_k, hs_k⟩; rcases hR_abs with ⟨b', q_k, hq_k⟩
                exact ⟨b, b', s_k, q_k, hs_k, hq_k⟩
            · intro k hk hi hj f w_k s_k q_k hfw hs_k hq_k
              rcases hmatch_props k hk with ⟨t, ht_eq, _, hal_k⟩
              have ht_str : (stripSusp (ps.flatMap id))[k]'(by rw [hstr_len]; exact hk) = t := by
                have h1 := hstr_get k hk
                rw [ht_eq, List.cons.injEq, HedgeElem.term.injEq] at h1
                exact h1.1
              rw [ht_str] at hfw; subst hfw
              rw [hs_k, hq_k] at hal_k
              cases hal_k with
              | empty _ _ _ _ _ hstr _ _ => simp at hstr
              | aligned _ _ _ al' hal' _ hlen' _ _ happ _ =>
                have hal'_eq : al' = [(0, 0)] := by
                  have hval' := isAlignment_iff.mp (R.valid _ _ al' hal')
                  rcases al' with _ | ⟨p, rest⟩
                  · simp at hlen'
                  · rcases hval'.2.2 p (List.mem_cons_self ..) with ⟨h1, h2, _, _⟩
                    simp only [hseq_cons, hseq_nil, List.length_singleton,
                      Nat.lt_one_iff] at h1 h2
                    have hp : p = (0, 0) := Prod.ext h1 h2
                    have hr : rest = [] := by
                      simp only [stripSusp_cons_app, stripSusp_nil, List.length_cons,
                        List.length_nil] at hlen'
                      exact List.eq_nil_of_length_eq_zero (by omega)
                    subst hp; subst hr; rfl
                subst hal'_eq
                exact happ 0 (by simp) (by simp) (by simp) f w_k s_k q_k (by simp) rfl rfl
            · intro k hk hi hj a b b' w_k s_k q_k haw hs_k hq_k
              rcases hmatch_props k hk with ⟨t, ht_eq, _, hal_k⟩
              have ht_str : (stripSusp (ps.flatMap id))[k]'(by rw [hstr_len]; exact hk) = t := by
                have h1 := hstr_get k hk
                rw [ht_eq, List.cons.injEq, HedgeElem.term.injEq] at h1
                exact h1.1
              rw [ht_str] at haw; subst haw
              rw [hs_k, hq_k] at hal_k
              cases hal_k with
              | empty _ _ _ _ _ hstr _ _ => simp at hstr
              | aligned _ _ _ al' hal' _ hlen' _ _ _ habs =>
                have hal'_eq : al' = [(0, 0)] := by
                  have hval' := isAlignment_iff.mp (R.valid _ _ al' hal')
                  rcases al' with _ | ⟨p, rest⟩
                  · simp at hlen'
                  · rcases hval'.2.2 p (List.mem_cons_self ..) with ⟨h1, h2, _, _⟩
                    simp only [hseq_cons, hseq_nil, List.length_singleton,
                      Nat.lt_one_iff] at h1 h2
                    have hp : p = (0, 0) := Prod.ext h1 h2
                    have hr : rest = [] := by
                      simp only [stripSusp_cons_abs, stripSusp_nil, List.length_cons,
                        List.length_nil] at hlen'
                      exact List.eq_nil_of_length_eq_zero (by omega)
                    subst hp; subst hr; rfl
                subst hal'_eq
                exact habs 0 (by simp) (by simp) (by simp) a b b' w_k s_k q_k (by simp) rfl rfl
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hal₂ e hm2
        · intro e he t₁ t₂ hL hR hhd hrig
          by_cases h : e = e₀
          · subst h
            exact (hnsing ⟨by simp [e₀] at hL; simp [hL], by simp [e₀] at hR; simp [hR]⟩).elim
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hsing₂ e hm2 t₁ t₂ hL hR hhd hrig
      | @absT P₀ S₀ Γ₀ σ₀ χ a b c t₁ t₂ y hmem hcA hfc₁ hfc₂ hfresh hy =>
        let e₀ : AUP Atom Func IVar HVar := ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩
        let ey : AUP Atom Func IVar HVar :=
          ⟨.ivar y, [.term (permActTerm (AtomPerm.swap c a) t₁)],
            [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩
        let θ : Subst Atom Func IVar HVar := Subst.singleVarTerm χ (.abs c (.ivar 1 y))
        let τ₁ := θ.comp τ₂
        have hσ₁ : σ = σ₀.comp τ₁ := by rw [hσ₂, Subst.comp_assoc]
        have hτ₁_ne : ∀ e ∈ (State.mk (P₀.cons e₀ hmem) S₀ Γ₀ σ₀).allAUPs,
            e ≠ e₀ → e ∈ (State.mk (P₀.cons ey hy) S₀ Γ₀ (σ₀.comp θ)).allAUPs ∧
              τ₁.applyVar e.var = τ₂.applyVar e.var := by
          intro e he hne
          have hmem2 : e ∈ (State.mk (P₀.cons ey hy) S₀ Γ₀ (σ₀.comp θ)).allAUPs := by
            rcases State.mem_allAUPs_iff.mp he with hP | hS
            · simp only [Finset.mem_cons] at hP
              rcases hP with rfl | hP₀
              · exact (hne rfl).elim
              · exact State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_of_mem (hb := hy) hP₀))
            · exact State.mem_allAUPs_iff.mpr (Or.inr hS)
          have hvne : e.var ≠ χ := fun h ↦
            hne (hinv₁.uniqueVars e he e₀
              (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_self (h := hmem) _ _))) h)
          refine ⟨hmem2, ?_⟩
          rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_ne hvne, happly_id]
        have hτ₁_e₀ : τ₁.applyVar χ = [.term (.abs c (τ₂.ivarMap y))] := by
          rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_self]; simp
        have hrecy : IsRAlignedWith A R Δ Δ σL σR
            [.term (permActTerm (AtomPerm.swap c a) t₁)]
            [.term (permActTerm (AtomPerm.swap c b) t₂)] [.term (τ₂.ivarMap y)] := by
          have hmy : ey ∈ (State.mk (P₀.cons ey hy) S₀ Γ₀ (σ₀.comp θ)).allAUPs :=
            State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_self (h := hy) _ _))
          simpa [ey] using hal₂ ey hmy
        rcases isRAlignedWith_alphaEq hrecy with ⟨heqL_y, heqR_y⟩
        simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyHedge_nil,
          List.append_nil, alphaEqHedge_cons_cons, alphaEqElem_term_term, alphaEqHedge_nil_nil,
          and_true] at heqL_y heqR_y
        have habsL : AlphaEqTerm Δ (.abs c (σL.applyTerm (τ₂.ivarMap y))) (.abs a t₁) :=
          (alphaEqTerm_abs_abs Δ c a _ t₁).mpr ⟨heqL_y, hfc₁⟩
        have habsR : AlphaEqTerm Δ (.abs c (σR.applyTerm (τ₂.ivarMap y))) (.abs b t₂) :=
          (alphaEqTerm_abs_abs Δ c b _ t₂).mpr ⟨heqR_y, hfc₂⟩
        refine ⟨τ₁, hσ₁, ?_, ?_⟩
        · intro e he
          by_cases h : e = e₀
          · subst h
            rw [hτ₁_e₀]
            have hal0 := singleton_rigid_align hmax
              (r₁ := .term (.abs a t₁)) (r₂ := .term (.abs b t₂))
              rfl (by simp)
            refine IsRAlignedWith.aligned [.term (.abs a t₁)] [.term (.abs b t₂)]
              [.term (.abs c (τ₂.ivarMap y))] [(0, 0)] hal0 (by simp) (by simp)
              (fun k hk ↦ by
                have hk01 : k = 0 ∨ k = 1 := by simp at hk; omega
                rcases hk01 with rfl | rfl <;>
                  simp [splitByRigid_eq_aux, alignPieces_eq_aux])
              (fun k hk ↦ by
                have hk0 : k = 0 := by simp at hk; omega
                subst hk0
                refine ⟨by simp, by simp, by simp,
                  by simpa using habsL, by simpa using habsR,
                  fun _ _ h ↦ by simp at h, fun a' w_k haw ↦ ?_⟩
                simp only [stripSusp_cons_abs, stripSusp_nil, List.getElem_cons_zero,
                  Term.abs.injEq] at haw
                exact ⟨a, b, t₁, t₂, rfl, rfl⟩)
              (fun k hk _ _ _ _ _ _ h _ _ ↦ by
                have hk0 : k = 0 := by simp at hk; omega
                subst hk0; simp at h)
              (fun k hk _ _ a' b₁ b₂ w_k s_k q_k haw hs_k hq_k ↦ by
                have hk0 : k = 0 := by simp at hk; omega
                subst hk0
                simp only [stripSusp_cons_abs, stripSusp_nil, List.getElem_cons_zero,
                  Term.abs.injEq] at haw
                simp only [List.getElem_cons_zero] at hs_k hq_k
                rcases haw with ⟨rfl, rfl⟩
                injection hs_k with hs_k'; injection hs_k' with hb1 hs_eq
                injection hq_k with hq_k'; injection hq_k' with hb2 hq_eq
                subst hb1; subst hs_eq; subst hb2; subst hq_eq
                exact hrecy)
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hal₂ e hm2
        · intro e he t₁' t₂' hL hR hhd hrig
          by_cases h : e = e₀
          · subst h; exact ⟨.abs c (τ₂.ivarMap y), hτ₁_e₀, by simp⟩
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hsing₂ e hm2 t₁' t₂' hL hR hhd hrig
      | @solT P₀ S₀ S' Γ₀ σ₀ χ r₁ r₂ hmem _ hS' =>
        have hsub : ∀ e ∈ (State.mk (P₀.cons ⟨χ, [r₁], [r₂]⟩ hmem) S₀ Γ₀ σ₀).allAUPs,
            e ∈ (State.mk P₀ S' (solFreshCtx A Δ χ [r₁] [r₂] ∪ Γ₀) σ₀).allAUPs := by
          intro e he
          rcases State.mem_allAUPs_iff.mp he with hP | hS
          · simp only [Finset.mem_cons] at hP
            rcases hP with rfl | hP₀
            · exact State.mem_allAUPs_iff.mpr (Or.inr ((hS' _).mpr (Or.inl rfl)))
            · exact State.mem_allAUPs_iff.mpr (Or.inl hP₀)
          · exact State.mem_allAUPs_iff.mpr (Or.inr ((hS' e).mpr (Or.inr hS)))
        exact ⟨τ₂, hσ₂, fun e he ↦ hal₂ e (hsub e he),
          fun e he ↦ hsing₂ e (hsub e he)⟩
      | @solR P₀ S₀ S' Γ₀ σ₀ X₀ s₀ q₀ hmem _ hS' =>
        have hsub : ∀ e ∈ (State.mk (P₀.cons ⟨.hvar X₀, s₀, q₀⟩ hmem) S₀ Γ₀ σ₀).allAUPs,
            e ∈ (State.mk P₀ S' (solFreshCtx A Δ (.hvar X₀) s₀ q₀ ∪ Γ₀) σ₀).allAUPs := by
          intro e he
          rcases State.mem_allAUPs_iff.mp he with hP | hS
          · simp only [Finset.mem_cons] at hP
            rcases hP with rfl | hP₀
            · exact State.mem_allAUPs_iff.mpr (Or.inr ((hS' _).mpr (Or.inl rfl)))
            · exact State.mem_allAUPs_iff.mpr (Or.inl hP₀)
          · exact State.mem_allAUPs_iff.mpr (Or.inr ((hS' e).mpr (Or.inr hS)))
        exact ⟨τ₂, hσ₂, fun e he ↦ hal₂ e (hsub e he),
          fun e he ↦ hsing₂ e (hsub e he)⟩
      | @mer P₀ S₀ Γ₀ σ₀ e₁ e₂ π h₁ h₂ hsort hπA hl hr =>
        let θ : Subst Atom Func IVar HVar := Subst.merSubst e₁.var e₂.var π
        let τ₁ := θ.comp τ₂
        have hσ₁ : σ = σ₀.comp τ₁ := by rw [hσ₂, Subst.comp_assoc]
        have hτ₁_ne : ∀ e ∈ (State.mk P₀ ((S₀.cons e₁ h₁).cons e₂ h₂) Γ₀ σ₀).allAUPs,
            e ≠ e₂ →
              e ∈ (State.mk P₀ (S₀.cons e₁ h₁) (instCtx Γ₀ θ) (σ₀.comp θ)).allAUPs ∧
              τ₁.applyVar e.var = τ₂.applyVar e.var := by
          intro e he hne
          have hmem2 : e ∈ (State.mk P₀ (S₀.cons e₁ h₁) (instCtx Γ₀ θ) (σ₀.comp θ)).allAUPs := by
            rcases State.mem_allAUPs_iff.mp he with hP | hS
            · exact State.mem_allAUPs_iff.mpr (Or.inl hP)
            · simp only [Finset.mem_cons] at hS
              rcases hS with rfl | hS₁
              · exact (hne rfl).elim
              · exact State.mem_allAUPs_iff.mpr (Or.inr ((Finset.mem_cons (h := h₁)).mpr hS₁))
          have hvne : e.var ≠ e₂.var := fun h ↦
            hne (hinv₁.uniqueVars e he e₂
              (State.mem_allAUPs_iff.mpr (Or.inr (Finset.mem_cons_self (h := h₂) _ _))) h)
          refine ⟨hmem2, ?_⟩
          rw [Subst.applyVar_comp, Subst.merSubst_applyVar_ne hvne, happly_id]
        have hτ₁_e₂ : τ₁.applyVar e₂.var = permActHedge π (τ₂.applyVar e₁.var) := by
          rw [Subst.applyVar_comp, Subst.merSubst_applyVar_self hsort]
          cases e₁.var <;> simp [Subst.applyTerm_ivar]
        have he1_mem : e₁ ∈ (State.mk P₀ (S₀.cons e₁ h₁) (instCtx Γ₀ θ) (σ₀.comp θ)).allAUPs :=
          State.mem_allAUPs_iff.mpr (Or.inr (Finset.mem_cons_self (h := h₁) _ _))
        have he1S : e₁ ∈ (State.mk P₀ ((S₀.cons e₁ h₁).cons e₂ h₂) Γ₀ σ₀).S :=
          Finset.mem_cons_of_mem (hb := h₂) (Finset.mem_cons_self (h := h₁) _ _)
        have he2S : e₂ ∈ (State.mk P₀ ((S₀.cons e₁ h₁).cons e₂ h₂) Γ₀ σ₀).S :=
          Finset.mem_cons_self (h := h₂) _ _
        have hemp1 := (hS₁ e₁ he1S).elim (fun h ↦ (hnb₁ e₁ he1S h).elim) id
        have hemp2 := (hS₁ e₂ he2S).elim (fun h ↦ (hnb₁ e₂ he2S h).elim) id
        have hal1 := hal₂ e₁ he1_mem
        rcases isRAlignedWith_empty_props hal1 hemp1 with ⟨hno1, hstr1, _⟩
        rcases isRAlignedWith_alphaEq hal1 with ⟨heqL1, heqR1⟩
        refine ⟨τ₁, hσ₁, ?_, ?_⟩
        · intro e he
          by_cases h : e = e₂
          · subst h
            rw [hτ₁_e₂]
            have hL2 :
                AlphaEqHedge Δ (σL.applyHedge (permActHedge π (τ₂.applyVar e₁.var))) e.lhs := by
              rw [Subst.applyHedge_permAct]
              exact alphaEqHedge_trans ((alphaEqHedge_permAct Δ π _ _).mpr heqL1) hl
            have hR2 :
                AlphaEqHedge Δ (σR.applyHedge (permActHedge π (τ₂.applyVar e₁.var))) e.rhs := by
              rw [Subst.applyHedge_permAct]
              exact alphaEqHedge_trans ((alphaEqHedge_permAct Δ π _ _).mpr heqR1) hr
            exact IsRAlignedWith.empty e.lhs e.rhs _ hemp2
              (noConsecSusp_permActHedge π _ hno1) (by rw [stripSusp_permActHedge, hstr1]; rfl)
              hL2 hR2
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hal₂ e hm2
        · intro e he t₁ t₂ hL hR hhd hrig
          by_cases h : e = e₂
          · subst h
            have hal_s := singleton_rigid_align hmax (r₁ := .term t₁) (r₂ := .term t₂)
              (by simpa using hhd) (by simpa using hrig)
            rw [← hL, ← hR] at hal_s
            exact (List.cons_ne_nil _ _ (hemp2 _ hal_s)).elim
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hsing₂ e hm2 t₁ t₂ hL hR hhd hrig
      | @narT P₀ S₀ Γ₀ σ₀ X₀ t₁ t₂ x hmem hfresh hx =>
        let e₀ : AUP Atom Func IVar HVar := ⟨.hvar X₀, [.term t₁], [.term t₂]⟩
        let ex : AUP Atom Func IVar HVar := ⟨.ivar x, [.term t₁], [.term t₂]⟩
        let θ : Subst Atom Func IVar HVar := Subst.singleHVar X₀ [.term (.ivar 1 x)]
        let τ₁ := θ.comp τ₂
        have hσ₁ : σ = σ₀.comp τ₁ := by rw [hσ₂, Subst.comp_assoc]
        have hτ₁_ne : ∀ e ∈ (State.mk P₀ (S₀.cons e₀ hmem) Γ₀ σ₀).allAUPs,
            e ≠ e₀ → e ∈ (State.mk P₀ (S₀.cons ex hx) (instCtx Γ₀ θ) (σ₀.comp θ)).allAUPs ∧
              τ₁.applyVar e.var = τ₂.applyVar e.var := by
          intro e he hne
          have hmem2 : e ∈ (State.mk P₀ (S₀.cons ex hx) (instCtx Γ₀ θ) (σ₀.comp θ)).allAUPs := by
            rcases State.mem_allAUPs_iff.mp he with hP | hS
            · exact State.mem_allAUPs_iff.mpr (Or.inl hP)
            · rcases Finset.mem_cons.mp (show e ∈ S₀.cons e₀ hmem from hS) with rfl | hS₀
              · exact (hne rfl).elim
              · exact State.mem_allAUPs_iff.mpr (Or.inr (Finset.mem_cons_of_mem (hb := hx) hS₀))
          have hvne : e.var ≠ .hvar X₀ := fun h ↦
            hne (hinv₁.uniqueVars e he e₀
              (State.mem_allAUPs_iff.mpr (Or.inr (Finset.mem_cons_self (h := hmem) _ _))) h)
          refine ⟨hmem2, ?_⟩
          rw [Subst.applyVar_comp]
          have hθv : θ.applyVar e.var = Hedge.ofVar 1 e.var := by
            cases hv : e.var with
            | ivar z => simp [θ]
            | hvar Z =>
              have hZX : Z ≠ X₀ := fun h ↦ hvne (hv.trans (congrArg Var.hvar h))
              simp [θ, hZX]
          rw [hθv, happly_id]
        have hτ₁_e₀ : τ₁.applyVar (.hvar X₀) = τ₂.applyVar (.ivar x) := by
          rw [Subst.applyVar_comp]; simp [θ]
        have hex_mem : ex ∈ (State.mk P₀ (S₀.cons ex hx) (instCtx Γ₀ θ) (σ₀.comp θ)).allAUPs :=
          State.mem_allAUPs_iff.mpr (Or.inr (Finset.mem_cons_self (h := hx) _ _))
        refine ⟨τ₁, hσ₁, ?_, ?_⟩
        · intro e he
          by_cases h : e = e₀
          · subst h; rw [hτ₁_e₀]; exact hal₂ ex hex_mem
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hal₂ e hm2
        · intro e he t₁' t₂' hL hR hhd hrig
          by_cases h : e = e₀
          · subst h; rw [hτ₁_e₀]; exact hsing₂ ex hex_mem t₁' t₂' hL hR hhd hrig
          · rcases hτ₁_ne e he h with ⟨hm2, heq⟩
            rw [heq]; exact hsing₂ e hm2 t₁' t₂' hL hR hhd hrig
  -- Step 4: Extract `IsRGeneralization` from `State.init X l r`.
  rcases hback (State.init X l r) Relation.ReflTransGen.refl hderiv.to_reflTransGen with
    ⟨τ, hστ, hal0, _⟩
  have hτ_eq : τ = σ := by rw [hστ, State.init_subst, Subst.id_comp]
  have hmem0 : ⟨.hvar X, l, r⟩ ∈ (State.init X l r).allAUPs :=
    State.mem_allAUPs_iff.mpr (Or.inl (by simp))
  have halX : IsRAlignedWith A R Δ Δ σL σR l r (σ.hvarMap X) := by
    have := hal0 ⟨.hvar X, l, r⟩ hmem0
    simpa [hτ_eq] using this
  rw [isRGeneralization_iff, TermInCtx.isBasedOn_iff]
  refine ⟨⟨hinvF.basedOnCtx,
      Hedge.isBasedOn_iff.mpr (by
        simpa using Subst.isBasedOn_applyVar hinvF.basedOnSubst (.hvar X))⟩,
    σL, σR, hinvF.freshL, hinvF.freshR, halX⟩

end VNAURAlignedSoundness

end Papers.arxiv_2509_25023
