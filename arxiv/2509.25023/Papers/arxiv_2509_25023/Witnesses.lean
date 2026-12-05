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

public import Papers.arxiv_2509_25023.Examples

/-!
# Source-Note Counterexamples and Headline Non-Vacuity Witnesses

This module collects:
1. Three compiling counterexamples under standard Lean axioms substantiating the
   `## Formalization Notes` items in `Papers/arxiv_2509_25023/README.md`.
2. Non-degenerate joint non-vacuity witnesses instantiating every headline theorem of
   Sections 4–6 (`vnau_termination`, `vnau_state_invariant`, `vnau_soundness`, `vnau_completeness`,
   `vnaur_termination`, `vnaur_soundness`, `vnaur_rigid_soundness`, `vnaur_completeness`,
   `vnaur_completeness_rlcs`, `vnaurx_termination`, `vnaurx_soundness`) on concrete nominal terms.

## Main results

- `literal_solT_completeness_counterexample`: counterexample to the literal `Sol-T` side condition
  (`main.tex:486`).
- `literal_lemma1_counterexample`: counterexample to literal Lemma 1 (`lem:state-invariant`,
  `main.tex:638-643`) without `StateInv` variable-disjointness.
- `literal_respects_renaming_counterexample`: counterexample to the literal source-context reading
  of "`σ` respects `∇`" (`main.tex:320-321`).
- `witness_vnau_headline`, `witness_vnaur_headline`, `witness_vnaurx_headline`: non-degenerate
  joint non-vacuity witnesses for all headline theorems.
-/

public section

namespace Papers.arxiv_2509_25023

section Witnesses

/-! ### Part 1: Public Counterexamples for `## Formalization Notes` -/

/-- **Counterexample to literal `Sol-T` (`main.tex:486`)**: for `A = {0, 1}`, `Δ = ∅`,
`l = [0.1]`, `r = [1.0]`, and `G = ⟨∅, [x₀]⟩`:
1. `l` and `r` are `A`-based;
2. `G` is an `A`-based generalization of `⟨Δ, l⟩` and `⟨Δ, r⟩`;
3. no atom `c ∈ A` is fresh for both `0.1` and `1.0` under `Δ` (so `Abs-T` cannot apply);
4. `LiteralSolTCond` (`main.tex:486`) is false for `(0.1, 1.0)` (so literal `Sol-T` cannot apply);
5. the repaired `SolTCond A Δ` holds, allowing `VNAU` to solve `{X : 0.1 ≜ 1.0}`. -/
public theorem literal_solT_completeness_counterexample :
    let A : Finset ℕ := {0, 1}
    let Δ : FreshCtx ℕ ℕ ℕ := ∅
    let t₁ : Term ℕ ℕ ℕ ℕ := .abs 0 (.atom 1)
    let t₂ : Term ℕ ℕ ℕ ℕ := .abs 1 (.atom 0)
    let G : TermInCtx ℕ ℕ ℕ ℕ := ⟨∅, [.term (.ivar 1 0)]⟩
    Hedge.IsBasedOn A [.term t₁] ∧
    Hedge.IsBasedOn A [.term t₂] ∧
    IsABasedGeneralization A ⟨Δ, [.term t₁]⟩ ⟨Δ, [.term t₂]⟩ G ∧
    (∀ c ∈ A, ¬ (FreshTerm Δ c t₁ ∧ FreshTerm Δ c t₂)) ∧
    ¬ LiteralSolTCond (.term t₁) (.term t₂) ∧
    SolTCond A Δ (.term t₁) (.term t₂) := by
  intro A Δ t₁ t₂ G
  have hl : Hedge.IsBasedOn A [.term t₁] := by
    rw [Hedge.isBasedOn_iff]
    intro a ha
    simpa [t₁, A] using ha
  have hr : Hedge.IsBasedOn A [.term t₂] := by
    rw [Hedge.isBasedOn_iff]
    intro a ha
    simpa [t₂, A, or_comm] using ha
  have hG : IsABasedGeneralization A ⟨Δ, [.term t₁]⟩ ⟨Δ, [.term t₂]⟩ G := by
    rw [isABasedGeneralization_iff, TermInCtx.isBasedOn_iff, isGeneralization_iff]
    refine ⟨⟨by simp [FreshCtx.isBasedOn_iff, G], by rw [Hedge.isBasedOn_iff]; simp [G]⟩, ?_, ?_⟩
    · rw [moreGeneral_iff]
      refine ⟨Subst.singleIVar 0 t₁, fun p hp ↦ by simp [G] at hp, ?_⟩
      simp [G, alphaEqHedge_refl]
    · rw [moreGeneral_iff]
      refine ⟨Subst.singleIVar 0 t₂, fun p hp ↦ by simp [G] at hp, ?_⟩
      simp [G, alphaEqHedge_refl]
  have hnoAbs : ∀ c ∈ A, ¬ (FreshTerm Δ c t₁ ∧ FreshTerm Δ c t₂) := by
    intro c hc ⟨h1, h2⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · simp [t₂] at h2
    · simp [t₁] at h1
  have hnotLit : ¬ LiteralSolTCond (.term t₁) (.term t₂) := by
    intro h
    rcases literalSolTCond_iff.mp h with ⟨hs1, _⟩ | hhd
    · simp [t₁] at hs1
    · exact hhd (by simp [t₁, t₂])
  have hsol : SolTCond A Δ (.term t₁) (.term t₂) :=
    solTCond_iff.mpr (Or.inr (Or.inr ⟨0, .atom 1, 1, .atom 0, rfl, rfl, hnoAbs⟩))
  exact ⟨hl, hr, hG, hnoAbs, hnotLit, hsol⟩

/-- **Counterexample to literal Lemma 1 (`lem:state-invariant`, `main.tex:638-643`)**:
on `A = {0, 1}`, `Δ = ∅`, `st₁ = ⟨{X₀ : 0 ≜ 0, X₁ : 0 ≜ 1}, ∅, ∅, {X₁ ↦ X₀}⟩`, every component
of `st₁` is `A`-based and every AUP `e ∈ st₁.P ∪ st₁.S` satisfies the literal hypothesis that
`⟨st₁.ctx, e.var·st₁.subst⟩` is an `A`-based generalization of `⟨Δ, e.lhs⟩` and `⟨Δ, e.rhs⟩`.
Yet applying the valid `VNAU` rule `Tri-T` to `X₀ : 0 ≜ 0` yields a state `st₂` in which
`⟨st₂.ctx, X₁·st₂.subst⟩ = ⟨∅, [0]⟩` is NOT a generalization of `⟨Δ, [0]⟩` and `⟨Δ, [1]⟩`,
demonstrating why the variable-disjointness invariants (`StateInv`) are needed in Lemma 1. -/
public theorem literal_lemma1_counterexample :
    let A : Finset ℕ := {0, 1}
    let Δ : FreshCtx ℕ ℕ ℕ := ∅
    let e₀ : AUP ℕ ℕ ℕ ℕ := ⟨.hvar 0, [.term (.atom 0)], [.term (.atom 0)]⟩
    let e₁ : AUP ℕ ℕ ℕ ℕ := ⟨.hvar 1, [.term (.atom 0)], [.term (.atom 1)]⟩
    have hne : e₀ ∉ ({e₁} : Finset (AUP ℕ ℕ ℕ ℕ)) := by simp [e₀, e₁]
    let σ₁ : Subst ℕ ℕ ℕ ℕ := Subst.singleHVar 1 [.hvar 1 0]
    let st₁ : State ℕ ℕ ℕ ℕ := ⟨({e₁} : Finset _).cons e₀ hne, ∅, ∅, σ₁⟩
    let st₂ : State ℕ ℕ ℕ ℕ :=
      ⟨{e₁}, ∅, ∅, σ₁.comp (Subst.singleVarTerm (.hvar 0) (.atom 0))⟩
    FreshCtx.IsBasedOn A Δ ∧
    FreshCtx.IsBasedOn A st₁.ctx ∧
    Subst.IsBasedOn A st₁.subst ∧
    (∀ e ∈ st₁.allAUPs, AUP.IsBasedOn A e) ∧
    (∀ e ∈ st₁.allAUPs,
      IsABasedGeneralization A ⟨Δ, e.lhs⟩ ⟨Δ, e.rhs⟩ ⟨st₁.ctx, st₁.subst.applyVar e.var⟩) ∧
    VNAUStep A Δ st₁ st₂ ∧
    ¬ IsGeneralization ⟨Δ, e₁.lhs⟩ ⟨Δ, e₁.rhs⟩ ⟨st₂.ctx, st₂.subst.applyVar e₁.var⟩ := by
  intro A Δ e₀ e₁ hne σ₁ st₁ st₂
  have hΔ : FreshCtx.IsBasedOn A Δ := by simp [FreshCtx.isBasedOn_iff, Δ]
  have hctx : FreshCtx.IsBasedOn A st₁.ctx := by simp [FreshCtx.isBasedOn_iff, st₁]
  have hσ₁ : Subst.IsBasedOn A st₁.subst := by
    apply Subst.isBasedOn_singleHVar
    simp
  have hAUPs : ∀ e ∈ st₁.allAUPs, AUP.IsBasedOn A e := by
    intro e he
    rcases State.mem_allAUPs_iff.mp he with hP | hS
    · simp only [st₁, Finset.mem_cons, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl
      · exact AUP.isBasedOn_iff.mpr ⟨by simp [A, e₀], by simp [A, e₀]⟩
      · exact AUP.isBasedOn_iff.mpr ⟨by simp [A, e₁], by simp [A, e₁]⟩
    · simp [st₁] at hS
  have hgen1 : ∀ e ∈ st₁.allAUPs,
      IsABasedGeneralization A ⟨Δ, e.lhs⟩ ⟨Δ, e.rhs⟩ ⟨st₁.ctx, st₁.subst.applyVar e.var⟩ := by
    intro e he
    rcases State.mem_allAUPs_iff.mp he with hP | hS
    · simp only [st₁, Finset.mem_cons, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl
      · rw [isABasedGeneralization_iff, TermInCtx.isBasedOn_iff, isGeneralization_iff]
        have hv : st₁.subst.applyVar e₀.var = [.hvar 1 0] := by simp [st₁, σ₁, e₀]
        rw [hv]
        refine ⟨⟨hctx, by rw [Hedge.isBasedOn_iff]; simp⟩, ?_, ?_⟩
        · rw [moreGeneral_iff]
          exact ⟨Subst.singleHVar 0 [.term (.atom 0)], fun p hp ↦ by simp [st₁] at hp,
            by simp [e₀, alphaEqHedge_refl]⟩
        · rw [moreGeneral_iff]
          exact ⟨Subst.singleHVar 0 [.term (.atom 0)], fun p hp ↦ by simp [st₁] at hp,
            by simp [e₀, alphaEqHedge_refl]⟩
      · rw [isABasedGeneralization_iff, TermInCtx.isBasedOn_iff, isGeneralization_iff]
        have hv : st₁.subst.applyVar e₁.var = [.hvar 1 0] := by simp [st₁, σ₁, e₁]
        rw [hv]
        refine ⟨⟨hctx, by rw [Hedge.isBasedOn_iff]; simp⟩, ?_, ?_⟩
        · rw [moreGeneral_iff]
          exact ⟨Subst.singleHVar 0 [.term (.atom 0)], fun p hp ↦ by simp [st₁] at hp,
            by simp [e₁, alphaEqHedge_refl]⟩
        · rw [moreGeneral_iff]
          exact ⟨Subst.singleHVar 0 [.term (.atom 1)], fun p hp ↦ by simp [st₁] at hp,
            by simp [e₁, alphaEqHedge_refl]⟩
    · simp [st₁] at hS
  have hstep : VNAUStep A Δ st₁ st₂ := VNAUStep.triT hne
  have hnotGen :
      ¬ IsGeneralization ⟨Δ, e₁.lhs⟩ ⟨Δ, e₁.rhs⟩ ⟨st₂.ctx, st₂.subst.applyVar e₁.var⟩ := by
    intro h
    rcases (isGeneralization_iff.mp h).2 with hmgR
    rcases moreGeneral_iff.mp hmgR with ⟨θ, _, heq⟩
    have hv : st₂.subst.applyVar e₁.var = [.term (.atom 0)] := by
      simp only [st₂, σ₁, e₁, Subst.applyVar_hvar, Subst.comp_hvarMap, Subst.singleHVar_hvarMap,
        ↓reduceIte, Subst.applyHedge_cons, Subst.applyElem_hvar, Subst.applyHedge_nil,
        List.append_nil, permActHedge_one]
      rw [← Subst.applyVar_hvar (Subst.singleVarTerm (.hvar 0) (.atom 0)) 0,
        Subst.singleVarTerm_applyVar_self]
    rw [hv] at heq
    simp [e₁] at heq
  exact ⟨hΔ, hctx, hσ₁, hAUPs, hgen1, hstep, hnotGen⟩

/-- **Counterexample to literal `σ respects ∇` (`main.tex:320-321`)**: for `Δ₁ = {(0, x₀)}`,
`Δ₂ = {(0, x₁)}`, `t₁ = [x₀]`, and `t₂ = [x₁]`:
1. `⟨Δ₁, t₁⟩ ≃ ⟨Δ₂, t₂⟩` holds under the standard target-context definition (`Δ₂ ⊢ a # χσ`);
2. no substitution `σ` satisfies the literal source-context condition `∀ (a, χ) ∈ Δ₁, Δ₁ ⊢ a # χσ`
   together with `Δ₂ ⊢ t₁σ ≈ t₂`. -/
public theorem literal_respects_renaming_counterexample :
    let Δ₁ : FreshCtx ℕ ℕ ℕ := {(0, .ivar 0)}
    let Δ₂ : FreshCtx ℕ ℕ ℕ := {(0, .ivar 1)}
    let t₁ : Hedge ℕ ℕ ℕ ℕ := [.term (.ivar 1 0)]
    let t₂ : Hedge ℕ ℕ ℕ ℕ := [.term (.ivar 1 1)]
    EquiGeneral ⟨Δ₁, t₁⟩ ⟨Δ₂, t₂⟩ ∧
    ¬ ∃ σ : Subst ℕ ℕ ℕ ℕ,
      (∀ p ∈ Δ₁, FreshHedge Δ₁ p.1 (σ.applyVar p.2)) ∧
      AlphaEqHedge Δ₂ (σ.applyHedge t₁) t₂ := by
  intro Δ₁ Δ₂ t₁ t₂
  refine ⟨equiGeneral_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [moreGeneral_iff]
    refine ⟨Subst.singleIVar 0 (.ivar 1 1), fun p hp ↦ ?_, by simp [t₁, t₂, alphaEqHedge_refl]⟩
    simp only [Δ₁, Finset.mem_singleton] at hp
    subst hp
    simp [Δ₂]
  · rw [moreGeneral_iff]
    refine ⟨Subst.singleIVar 1 (.ivar 1 0), fun p hp ↦ ?_, by simp [t₁, t₂, alphaEqHedge_refl]⟩
    simp only [Δ₂, Finset.mem_singleton] at hp
    subst hp
    simp [Δ₁]
  · rintro ⟨σ, hfr, heq⟩
    simp only [t₁, t₂, Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_ivar,
      permActTerm_one, Subst.applyHedge_nil, List.append_nil, alphaEqHedge_cons_cons,
      alphaEqElem_term_term, alphaEqHedge_nil_nil, and_true] at heq
    rcases alphaEqTerm_eq_ivar (alphaEqTerm_symm heq) with ⟨π, hσ0, hds⟩
    have hπ1 : π = 1 := by
      apply AtomPerm.ext_apply
      intro a
      by_contra hne
      have ha_ds : a ∈ AtomPerm.ds (1 : AtomPerm ℕ) π :=
        AtomPerm.mem_ds.mpr (by simpa using Ne.symm hne)
      have ha0 : a = 0 := by
        have hmem := hds a ha_ds
        simp only [Δ₂, Finset.mem_singleton, Prod.mk.injEq, and_true] at hmem
        exact hmem
      have hpa_ne : AtomPerm.apply π a ≠ a := by simpa using hne
      have hpa_ds : AtomPerm.apply π a ∈ AtomPerm.ds (1 : AtomPerm ℕ) π := by
        rw [AtomPerm.mem_ds]
        intro heq_pa
        have h1 : AtomPerm.apply π⁻¹ (AtomPerm.apply π a) =
            AtomPerm.apply π⁻¹ (AtomPerm.apply π (AtomPerm.apply π a)) :=
          congrArg (AtomPerm.apply π⁻¹) (by simpa using heq_pa)
        simp only [AtomPerm.apply_inv_apply] at h1
        exact hpa_ne h1.symm
      have hpa0 : AtomPerm.apply π a = 0 := by
        have hmem := hds (AtomPerm.apply π a) hpa_ds
        simp only [Δ₂, Finset.mem_singleton, Prod.mk.injEq, and_true] at hmem
        exact hmem
      exact hpa_ne (hpa0.trans ha0.symm)
    have h0 := hfr (0, .ivar 0) (by simp [Δ₁])
    simp only [Subst.applyVar_ivar, hσ0, hπ1, freshHedge_cons, freshElem_term, freshTerm_ivar,
      freshHedge_nil, and_true, inv_one, AtomPerm.apply_one, Δ₁, Finset.mem_singleton,
      Prod.mk.injEq, Var.ivar.injEq] at h0
    omega

/-! ### Part 2: Non-Degenerate Joint Non-Vacuity Witnesses for Headline Theorems -/

/-- Joint non-vacuity witness for the `VNAU` headline theorems (`vnau_termination`,
`vnau_state_invariant`, `vnau_soundness`, and `vnau_completeness`) on the non-trivial nominal
input `c.f(a, c)` and `b.f(b, c)` over `A = {a, b, c}`. -/
public theorem witness_vnau_headline :
    let A : Finset ℕ := {0, 1, 2}
    let Δ : FreshCtx ℕ ℕ ℕ := ∅
    let s : Hedge ℕ ℕ ℕ ℕ := [.term (.abs 2 (.app 0 [.term (.atom 0), .term (.atom 2)]))]
    let t : Hedge ℕ ℕ ℕ ℕ := [.term (.abs 1 (.app 0 [.term (.atom 1), .term (.atom 2)]))]
    let G : TermInCtx ℕ ℕ ℕ ℕ :=
      ⟨∅, [.term (.abs 1 (.app 0 [.hvar 1 5]))]⟩
    (Set.Finite {st' | VNAUDetStep A Δ (State.init 0 s t) st'} ∧
      ∀ st', VNAUStep A Δ (State.init 0 s t) st' →
        stateMeasure st' < stateMeasure (State.init 0 s t)) ∧
    (∃ st₁, VNAUStep A Δ (State.init 0 s t) st₁ ∧
      ∀ e, (e ∈ (State.init 0 s t).P ∨ e ∈ (State.init 0 s t).S ∨ e ∈ st₁.P ∨ e ∈ st₁.S) →
        IsABasedGeneralization A ⟨Δ, e.lhs⟩ ⟨Δ, e.rhs⟩ ⟨st₁.ctx, st₁.subst.applyVar e.var⟩) ∧
    (∃ S Γ σ, VNAUDerivPlus A Δ (State.init 0 s t) ⟨∅, S, Γ, σ⟩ ∧
      IsABasedGeneralization A ⟨Δ, s⟩ ⟨Δ, t⟩ ⟨Γ, σ.hvarMap 0⟩) ∧
    (∃ S Γ σ, VNAUDerivPlus A Δ (State.init 0 s t) ⟨∅, S, Γ, σ⟩ ∧
      IsFinalState A Δ ⟨∅, S, Γ, σ⟩ ∧ MoreGeneral G ⟨Γ, σ.hvarMap 0⟩) := by
  intro A Δ s t G
  have hterm := vnau_termination (A := A) (Δ := Δ) (State.init 0 s t)
  have hsA : Hedge.IsBasedOn A s := by
    rw [Hedge.isBasedOn_iff]; intro a ha; simp [s, A] at ha ⊢; tauto
  have htA : Hedge.IsBasedOn A t := by
    rw [Hedge.isBasedOn_iff]; intro a ha; simp [t, A] at ha ⊢; tauto
  rcases ex_simple_two_lggs_branch2 with ⟨_, S2, Γ2, σ2, hderiv2, _, _, _, hgen2⟩
  have hinv_wit : ∃ st₁, VNAUStep A Δ (State.init 0 s t) st₁ ∧
      ∀ e, (e ∈ (State.init 0 s t).P ∨ e ∈ (State.init 0 s t).S ∨ e ∈ st₁.P ∨ e ∈ st₁.S) →
        IsABasedGeneralization A ⟨Δ, e.lhs⟩ ⟨Δ, e.rhs⟩ ⟨st₁.ctx, st₁.subst.applyVar e.var⟩ := by
    have ⟨st₁, hstep⟩ : ∃ st₁, VNAUStep A Δ (State.init 0 s t) st₁ :=
      Relation.TransGen.head_induction_on hderiv2 (fun h ↦ ⟨_, h⟩) (fun h _ _ ↦ ⟨_, h⟩)
    have hinv := vnau_state_invariant
      (stateInv_init (Δ := Δ) hsA htA (by simp [s]) (by simp [t])) hstep
    exact ⟨st₁, hstep, hinv.2⟩
  have hG : IsABasedGeneralization A ⟨Δ, s⟩ ⟨Δ, t⟩ G := by
    rw [isABasedGeneralization_iff, TermInCtx.isBasedOn_iff, isGeneralization_iff]
    refine ⟨⟨by simp [FreshCtx.isBasedOn_iff, G], by
      rw [Hedge.isBasedOn_iff]; intro a ha; simp [G, A] at ha ⊢; omega⟩, ?_, ?_⟩
    · rw [moreGeneral_iff]
      refine ⟨Subst.singleHVar 5 [.term (.atom 0), .term (.atom 1)],
        fun p hp ↦ by simp [G] at hp, ?_⟩
      simp only [G, s, Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_abs,
        Subst.applyTerm_app, Subst.applyElem_hvar, Subst.singleHVar_hvarMap, ↓reduceIte,
        permActHedge_one, Subst.applyHedge_nil, List.append_nil, alphaEqHedge_cons_cons,
        alphaEqElem_term_term, alphaEqTerm_abs_abs, alphaEqHedge_nil_nil, and_true]
      refine ⟨?_, by simp⟩
      simp [AtomPerm.apply_swap_of_ne, alphaEqHedge_refl]
    · rw [moreGeneral_iff]
      refine ⟨Subst.singleHVar 5 [.term (.atom 1), .term (.atom 2)],
        fun p hp ↦ by simp [G] at hp, ?_⟩
      simp [G, t, alphaEqHedge_refl]
  have hcomp := vnau_completeness (X := 0) hsA htA (by simp [s]) (by simp [t]) hG
  exact ⟨⟨hterm.1, hterm.2⟩, hinv_wit, ⟨S2, Γ2, σ2, hderiv2, hgen2⟩, hcomp⟩

/-- Joint non-vacuity witness for the `VNAU_R` headline theorems (`vnaur_termination`,
`vnaur_soundness`, `vnaur_rigid_soundness`, `vnaur_completeness`, and
`vnaur_completeness_rlcs`) on the non-trivial nominal input `c.f(a, c)` and `b.f(b, c)` under
`R = rlcs`. -/
public theorem witness_vnaur_headline :
    let A : Finset ℕ := {0, 1, 2}
    let Δ : FreshCtx ℕ ℕ ℕ := ∅
    let s : Hedge ℕ ℕ ℕ ℕ := [.term (.abs 2 (.app 0 [.term (.atom 0), .term (.atom 2)]))]
    let t : Hedge ℕ ℕ ℕ ℕ := [.term (.abs 1 (.app 0 [.term (.atom 1), .term (.atom 2)]))]
    (Set.Finite {st' | VNAURDetStep A rlcs Δ (State.init 0 s t) st'} ∧
      ∀ st', VNAURStep A rlcs Δ (State.init 0 s t) st' →
        stateMeasure st' < stateMeasure (State.init 0 s t)) ∧
    (∃ S Γ σ, VNAURDerivPlus A rlcs Δ (State.init 0 s t) ⟨∅, S, Γ, σ⟩ ∧
      IsABasedGeneralization A ⟨Δ, s⟩ ⟨Δ, t⟩ ⟨Γ, σ.hvarMap 0⟩ ∧
      IsRGeneralization A rlcs ⟨Δ, s⟩ ⟨Δ, t⟩ ⟨Γ, σ.hvarMap 0⟩) ∧
    (∃ (G : TermInCtx ℕ ℕ ℕ ℕ), IsRGeneralization A rlcs ⟨Δ, s⟩ ⟨Δ, t⟩ G ∧
      ∃ S Γ σ, VNAURDerivPlus A rlcs Δ (State.init 0 s t) ⟨∅, S, Γ, σ⟩ ∧
        IsFinalStateR A rlcs Δ ⟨∅, S, Γ, σ⟩ ∧ MoreGeneral G ⟨Γ, σ.hvarMap 0⟩) := by
  intro A Δ s t
  have hterm := vnaur_termination (A := A) (R := rlcs) (Δ := Δ) (State.init 0 s t)
  have hsA : Hedge.IsBasedOn A s := by
    rw [Hedge.isBasedOn_iff]; intro a ha; simp [s, A] at ha ⊢; tauto
  have htA : Hedge.IsBasedOn A t := by
    rw [Hedge.isBasedOn_iff]; intro a ha; simp [t, A] at ha ⊢; tauto
  rcases ex_simple_two_lggs_branch1 with ⟨_, _, S1, Γ1, σ1, _, _, hderiv1, _, _, _, _, _, _, hRgen1⟩
  have hgen1 := vnaur_soundness hsA htA (by simp [s]) (by simp [t]) hderiv1
  have hcomp := vnaur_completeness_rlcs (X := 0) hsA htA (by simp [s]) (by simp [t]) hRgen1
  exact ⟨⟨hterm.1, hterm.2⟩, ⟨S1, Γ1, σ1, hderiv1, hgen1, hRgen1⟩,
    ⟨⟨Γ1, σ1.hvarMap 0⟩, hRgen1, hcomp⟩⟩

/-- Joint non-vacuity witness for the `VNAU_R^x̃` headline theorems (`vnaurx_termination` and
`vnaurx_soundness`) on `a.b.f(a, b)` and `a.b.f(b, a)` under `rlcsMinLen 2`. -/
public theorem witness_vnaurx_headline :
    let A : Finset ℕ := {0, 1}
    let Δ : FreshCtx ℕ ℕ ℕ := ∅
    let s : Hedge ℕ ℕ ℕ ℕ :=
      [.term (.abs 0 (.abs 1 (.app 0 [.term (.atom 0), .term (.atom 1)])))]
    let t : Hedge ℕ ℕ ℕ ℕ :=
      [.term (.abs 0 (.abs 1 (.app 0 [.term (.atom 1), .term (.atom 0)])))]
    let R : RigidityFn ℕ ℕ ℕ ℕ := rlcsMinLen 2
    (Set.Finite {st' | VNAURXDetStep A R Δ (State.init 0 s t) st'} ∧
      ∀ st', VNAURXStep A R Δ (State.init 0 s t) st' →
        stateMeasureX st' < stateMeasureX (State.init 0 s t)) ∧
    (∃ S Γ σ, VNAURXDerivPlus A R Δ (State.init 0 s t) ⟨∅, S, Γ, σ⟩ ∧
      IsABasedGeneralization A ⟨Δ, s⟩ ⟨Δ, t⟩ ⟨Γ, σ.hvarMap 0⟩) := by
  intro A Δ s t R
  have hterm := vnaurx_termination (A := A) (R := R) (Δ := Δ) (State.init 0 s t)
  rcases ex_sec6_narH with ⟨_, S, Γ, σ, hderiv, _, _, hgen, _, _⟩
  exact ⟨⟨hterm.1, hterm.2⟩, ⟨S, Γ, σ, hderiv, hgen⟩⟩

end Witnesses

end Papers.arxiv_2509_25023
