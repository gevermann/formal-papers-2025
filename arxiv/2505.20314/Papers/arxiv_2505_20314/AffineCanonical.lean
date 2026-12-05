module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Augusto Rizzi Salvadori, "$Δ$-Nets:
   Interaction-Based System for Optimal Parallel $λ$-Reduction", arXiv:2505.20314,
   https://arxiv.org/abs/2505.20314. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20314.AffineTree

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# $\Delta A$-Nets: Canonical Embedding, Uniqueness, and Pure-Canonicalization Completeness

This module connects the structural invariant `AffRootedNet` from `AffineTree` to canonical
$\Delta A$-nets (`translateTerm .A`, `phiQ .A`) and proves that every `PureCanonAStep`-normal
`AffRootedNet` with `LiveNoEra T` is canonical (Section 4, `main.tex:623-681`).

## Main definitions

- `IsDeadBVarTree`, `OnlyDeadBVars`, `wrapDeadBVars`: normal-form shape predicates for dead
  subtrees under pure $\Delta A$-canonicalization.

## Main results

- `affRootedNet_translateTerm_A`: every `translateTerm .A t` satisfies `AffRootedNet` for
  `toAffTerm t.term`.
- `netIso_of_affRootedNet`: any two `AffRootedNet` instances with the same `AffTerm` are isomorphic.
- `toNetQ_eq_phiQ_of_affRootedNet_toAffTerm`: any `AffRootedNet N (toAffTerm t.term)` equals
  `phiQ .A t` in `DeltaNetQ`.
- `affRootedNet_canonical_of_pureCanon_normal`: any `PureCanonAStep`-normal `AffRootedNet N T`
  with `LiveNoEra T` equals `phiQ .A (LambdaTerm.ofInLambda ...)` for `liveTerm T`.
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### `translateTerm .A` Satisfies `AffRootedNet` -/

private theorem splitBVars_fst_length (bs : List (ℕ × Port × ℕ)) :
    (splitBVars bs).1.length = (bs.filter fun e ↦ decide (e.1 = 0)).length := by
  induction bs with
  | nil => rfl
  | cons e tl ih =>
    rcases e with ⟨k, p, l⟩
    cases k with
    | zero => simp [ih]
    | succ m => simp [ih]

private theorem affNet_buildFrag_A {Var : Type u} {N : DeltaNet Var} :
    ∀ (u : Term Var) (l : ℕ) (tp : Port) (nxt : ℕ) (env : List Port),
      tp.1 < nxt → IsCalculusTerm .A u → Term.LcAt env.length u = true →
      (∀ p ∈ (buildFrag .A u l tp nxt).nodes, p.1 ∈ N.nodes ∧ N.kind p.1 = p.2) →
      (∀ e ∈ (buildFrag .A u l tp nxt).wires, N.mate e.1 = e.2 ∧ N.mate e.2 = e.1) →
      (∀ e ∈ (buildFrag .A u l tp nxt).bvars,
        ∃ p, env[e.1]? = some p ∧ N.mate e.2.1 = p) →
      AffNet N ((buildFrag .A u l tp nxt).nodes.map Prod.fst).toFinset tp env (toAffTerm u)
  | .bvar i, l, tp, nxt, env, _, _, _, _, _, hbv => by
    obtain ⟨p, hget, hm⟩ := hbv (i, tp, l) (by simp [buildFrag_bvar])
    simpa [buildFrag_bvar] using AffNet.bvar hget hm
  | .fvar x, l, tp, nxt, env, _, _, _, hnodes, hwires, _ => by
    have ⟨hn, hk⟩ := hnodes (nxt, .fvar x) (by simp [buildFrag_fvar])
    have hm := (hwires (tp, (nxt, 0)) (by simp [buildFrag_fvar])).1
    simpa [buildFrag_fvar] using AffNet.fvar hn hk hm
  | .app M Nterm, l, tp, nxt, env, _, ⟨hAM, hAN⟩, hlc, hnodes, hwires, hbv => by
    simp only [term_lcAt_app, Bool.and_eq_true] at hlc
    have hM_inv := buildFrag_inv .A M l (nxt, 0) (nxt + 1) (by dsimp; omega)
    have hN_inv := buildFrag_inv .A Nterm (l + 1) (nxt, 2)
      (buildFrag .A M l (nxt, 0) (nxt + 1)).next (by have := hM_inv.next_le; dsimp; omega)
    have ⟨hn, hk⟩ := hnodes (nxt, .fan) (by simp [buildFrag_app])
    have hm := (hwires (tp, (nxt, 1)) (by simp [buildFrag_app])).1
    have hM := affNet_buildFrag_A M l (nxt, 0) (nxt + 1) env (by dsimp; omega) hAM hlc.1
      (fun p hp ↦ hnodes p (by simp [buildFrag_app, hp]))
      (fun e he ↦ hwires e (by simp [buildFrag_app, he]))
      (fun e he ↦ hbv e (by simp [buildFrag_app, he]))
    have hN := affNet_buildFrag_A Nterm (l + 1) (nxt, 2)
      (buildFrag .A M l (nxt, 0) (nxt + 1)).next env (by have := hM_inv.next_le; dsimp; omega)
      hAN hlc.2
      (fun p hp ↦ hnodes p (by simp [buildFrag_app, hp]))
      (fun e he ↦ hwires e (by simp [buildFrag_app, he]))
      (fun e he ↦ hbv e (by simp [buildFrag_app, he]))
    have hSet : ((buildFrag .A (.app M Nterm) l tp nxt).nodes.map Prod.fst).toFinset =
        insert nxt (((buildFrag .A M l (nxt, 0) (nxt + 1)).nodes.map Prod.fst).toFinset ∪
          ((buildFrag .A Nterm (l + 1) (nxt, 2)
            (buildFrag .A M l (nxt, 0) (nxt + 1)).next).nodes.map Prod.fst).toFinset) := by
      simp [buildFrag_app]
    rw [hSet, toAffTerm_app]
    refine AffNet.app hn hk hm ?_ ?_ ?_ hM hN
    · simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
      intro p hp _; have := hM_inv.nodes_range p hp; omega
    · simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
      intro p hp _; have := hN_inv.nodes_range p hp; have := hM_inv.next_le; omega
    · rw [Finset.disjoint_left]
      intro v hvM hvN
      simp only [List.mem_toFinset, List.mem_map] at hvM hvN
      obtain ⟨p, hp, rfl⟩ := hvM
      obtain ⟨q, hq, hqp⟩ := hvN
      have := hM_inv.nodes_range p hp
      have := hN_inv.nodes_range q hq
      omega
  | .abs body, l, tp, nxt, env, _, ⟨hcnt, hAB⟩, hlc, hnodes, hwires, hbv => by
    have hB_inv := buildFrag_inv .A body l (nxt, 1) (nxt + 1) (by dsimp; omega)
    set rB := buildFrag .A body l (nxt, 1) (nxt + 1)
    have hlen_b0 : (splitBVars rB.bvars).1.length = countBVar 0 body := by
      rw [splitBVars_fst_length, hB_inv.bvars_count 0]
    have hle1 : countBVar 0 body ≤ 1 := hcnt
    by_cases h0 : countBVar 0 body = 0
    · have hb0 : (splitBVars rB.bvars).1 = [] := by
        cases h : (splitBVars rB.bvars).1 with
        | nil => rfl
        | cons _ _ => rw [h] at hlen_b0; simp [h0] at hlen_b0
      have hfrag_eq : buildFrag .A (.abs body) l tp nxt =
          ⟨rB.next + 1, (nxt, .fan) :: (rB.next, .eraser) :: rB.nodes,
            (tp, (nxt, 0)) :: ((nxt, 2), (rB.next, 0)) :: rB.wires, (splitBVars rB.bvars).2⟩ := by
        rw [buildFrag_abs]; dsimp only
        have hb0' : (splitBVars (buildFrag .A body l (nxt, 1) (nxt + 1)).bvars).1 = [] := hb0
        rw [hb0']
      rw [hfrag_eq] at hnodes hwires hbv ⊢
      have ⟨hn, hk⟩ := hnodes (nxt, .fan) List.mem_cons_self
      have ⟨hne, hke⟩ := hnodes (rB.next, .eraser) (List.mem_cons_of_mem _ List.mem_cons_self)
      have hm_top := (hwires (tp, (nxt, 0)) List.mem_cons_self).1
      have hm_e0 := (hwires ((nxt, 2), (rB.next, 0)) (List.mem_cons_of_mem _ List.mem_cons_self)).2
      have hB := affNet_buildFrag_A body l (nxt, 1) (nxt + 1) ((nxt, 2) :: env)
        (by dsimp; omega) hAB (by simpa [term_lcAt_abs] using hlc)
        (fun p hp ↦ hnodes p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
        (fun e he ↦ hwires e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
        (fun e he ↦ by
          rcases e with ⟨i, q, li⟩
          cases i with
          | zero =>
            have hmem : (q, li) ∈ (splitBVars rB.bvars).1 := splitBVars_mem_fst.2 he
            rw [hb0] at hmem; cases hmem
          | succ k =>
            exact hbv (k, q, li) (splitBVars_mem_snd.2 he))
      have hSet : (((nxt, AgentKind.fan) :: (rB.next, AgentKind.eraser) :: rB.nodes).map
          Prod.fst).toFinset =
          insert nxt (insert rB.next ((rB.nodes.map Prod.fst).toFinset ∪ ∅)) := by
        simp
      dsimp only; rw [hSet]
      simp only [toAffTerm_abs, h0, ↓reduceIte]
      have hcnt1 : countBVarAff 0 (.dead (toAffTerm body) (.bvar 0)) = 1 := by
        simp [countBVarAff_toAffTerm, h0]
      have hnxt_ne_e : nxt ≠ rB.next := by have := hB_inv.next_le; omega
      have hnxt_not_B : nxt ∉ (rB.nodes.map Prod.fst).toFinset := by
        simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
        intro p hp _; have := hB_inv.nodes_range p hp; omega
      have he_not_B : rB.next ∉ (rB.nodes.map Prod.fst).toFinset := by
        simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
        intro p hp _; have := hB_inv.nodes_range p hp; omega
      refine AffNet.abs hn hk hm_top (by simp [hnxt_ne_e, hnxt_not_B]) hcnt1 ?_
      exact AffNet.dead hne hke he_not_B (Finset.notMem_empty _) (Finset.disjoint_empty_right _)
        hB (AffNet.bvar (p := (nxt, 2)) rfl hm_e0)
    · have h1 : countBVar 0 body = 1 := by omega
      obtain ⟨⟨p₀, l₀⟩, hb0⟩ : ∃ e, (splitBVars rB.bvars).1 = [e] := by
        cases h : (splitBVars rB.bvars).1 with
        | nil => rw [h] at hlen_b0; simp [h1] at hlen_b0
        | cons a tl =>
          cases tl with
          | nil => exact ⟨a, rfl⟩
          | cons _ _ => rw [h] at hlen_b0; simp [h1] at hlen_b0
      have hfrag_eq : buildFrag .A (.abs body) l tp nxt =
          ⟨rB.next, (nxt, .fan) :: rB.nodes,
            (tp, (nxt, 0)) :: ((nxt, 2), p₀) :: rB.wires, (splitBVars rB.bvars).2⟩ := by
        rw [buildFrag_abs]; dsimp only
        have hb0' : (splitBVars (buildFrag .A body l (nxt, 1) (nxt + 1)).bvars).1 = [(p₀, l₀)] :=
          hb0
        rw [hb0']; simp [rB]
      rw [hfrag_eq] at hnodes hwires hbv ⊢
      have ⟨hn, hk⟩ := hnodes (nxt, .fan) List.mem_cons_self
      have hm_top := (hwires (tp, (nxt, 0)) List.mem_cons_self).1
      have hm_p0 := (hwires ((nxt, 2), p₀) (List.mem_cons_of_mem _ List.mem_cons_self)).2
      have hB := affNet_buildFrag_A body l (nxt, 1) (nxt + 1) ((nxt, 2) :: env)
        (by dsimp; omega) hAB (by simpa [term_lcAt_abs] using hlc)
        (fun p hp ↦ hnodes p (List.mem_cons_of_mem _ hp))
        (fun e he ↦ hwires e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
        (fun e he ↦ by
          rcases e with ⟨i, q, li⟩
          cases i with
          | zero =>
            have hmem : (q, li) ∈ (splitBVars rB.bvars).1 := splitBVars_mem_fst.2 he
            rw [hb0, List.mem_singleton, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩
            exact ⟨(nxt, 2), rfl, hm_p0⟩
          | succ k =>
            exact hbv (k, q, li) (splitBVars_mem_snd.2 he))
      have hSet : (((nxt, AgentKind.fan) :: rB.nodes).map Prod.fst).toFinset =
          insert nxt (rB.nodes.map Prod.fst).toFinset := by simp
      dsimp only; rw [hSet]
      simp only [toAffTerm_abs, h0, ↓reduceIte]
      refine AffNet.abs hn hk hm_top ?_ (by rw [countBVarAff_toAffTerm, h1]) hB
      simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
      intro p hp _; have := hB_inv.nodes_range p hp; omega

/-- Every translated $\lambda A$-term `translateTerm .A t` satisfies `AffRootedNet` for
`toAffTerm t.term`. -/
theorem affRootedNet_translateTerm_A {Var : Type u} [HasFresh Var] (t : LambdaTerm .A Var) :
    AffRootedNet (translateTerm .A t) (toAffTerm t.term) := by
  have hinv := buildFrag_inv .A t.term 0 (0, 0) 1 (by dsimp; omega)
  have hti := translateTerm_invariants .A t
  set res := buildFrag .A t.term 0 (0, 0) 1
  set N := translateTerm .A t
  have hlc0 : Term.LcAt 0 t.term = true := (Term.lcAt_iff_LC t.term).2 t.lc
  have h0_mem : 0 ∈ N.nodes := by simp [N, translateTerm_nodes]
  have h0_kind : N.kind 0 = .root := by simp [N, translateTerm_kind, List.find?]
  have h0_not : 0 ∉ (res.nodes.map Prod.fst).toFinset := by
    simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
    intro p hp _; have := hinv.nodes_range p hp; omega
  have hnodes_eq : N.nodes = insert 0 (res.nodes.map Prod.fst).toFinset := by
    simp [N, translateTerm_nodes, res]
  refine ⟨0, (res.nodes.map Prod.fst).toFinset, h0_mem, h0_kind, h0_not, hnodes_eq, rfl, ?_⟩
  refine affNet_buildFrag_A t.term 0 (0, 0) 1 [] (by dsimp; omega) t.kind hlc0 ?_ ?_ ?_
  · intro p hp
    have hmem : p ∈ (0, AgentKind.root) :: res.nodes := List.mem_cons_of_mem _ hp
    refine ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨p, hmem, rfl⟩), ?_⟩
    change (match ((0, AgentKind.root) :: res.nodes).find? (fun q ↦ q.1 = p.1) with
      | some (_, k) => k | none => .root) = p.2
    rw [find?_eq_some_of_mem_nodup hti.2.2.2 hmem]
  · intro e he
    exact ⟨listWiring_left res.wires hti.2.1 he, listWiring_right res.wires hti.2.1 he⟩
  · intro e he; rw [hti.1] at he; cases he

/-! ### Uniqueness up to Isomorphism (`netIso_of_affRootedNet`) -/

private theorem affNet_bijection {Var : Type u} {N₁ N₂ : DeltaNet Var}
    {V₁ V₂ : Finset ℕ} {e₁ e₂ : Port} {env₁ env₂ : List Port} {T : AffTerm Var}
    (ht₁ : AffNet N₁ V₁ e₁ env₁ T) (ht₂ : AffNet N₂ V₂ e₂ env₂ T)
    (hlen : env₁.length = env₂.length) (hnd₁ : env₁.Nodup)
    (he₁ : e₁.1 ∉ V₁) (he_nenv : e₁ ∉ env₁)
    (henv₁ : ∀ p ∈ env₁, p.1 ∉ V₁) :
    ∃ (f g : ℕ → ℕ),
      (∀ v ∈ V₁, f v ∈ V₂) ∧
      (∀ w ∈ V₂, g w ∈ V₁) ∧
      (∀ v ∈ V₁, g (f v) = v) ∧
      (∀ w ∈ V₂, f (g w) = w) ∧
      (∀ v ∈ V₁, N₁.kind v = N₂.kind (f v)) ∧
      ((N₁.mate e₁).1 ∈ V₁ → N₂.mate e₂ = (f (N₁.mate e₁).1, (N₁.mate e₁).2)) ∧
      (∀ v ∈ V₁, ∀ j < (N₁.kind v).numPorts,
        (N₁.mate (v, j) = e₁ → N₂.mate (f v, j) = e₂) ∧
        ((N₁.mate (v, j)).1 ∈ V₁ →
          N₂.mate (f v, j) = (f (N₁.mate (v, j)).1, (N₁.mate (v, j)).2))) ∧
      (∀ (k : ℕ) p₁ p₂, env₁[k]? = some p₁ → env₂[k]? = some p₂ →
        (N₁.mate e₁ = p₁ → N₂.mate e₂ = p₂) ∧
        (∀ v ∈ V₁, ∀ j < (N₁.kind v).numPorts, N₁.mate (v, j) = p₁ → N₂.mate (f v, j) = p₂)) := by
  induction ht₁ generalizing V₂ e₂ env₂ with
  | @bvar e₁ env₁ i p₁ hget₁ hm₁ =>
    cases ht₂ with
    | @bvar _ _ _ p₂ hget₂ hm₂ =>
      refine ⟨id, id, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
      intro k q₁ q₂ hq₁ hq₂
      refine ⟨fun hm ↦ ?_, by simp⟩
      have hqp : p₁ = q₁ := hm₁.symm.trans hm
      subst hqp
      have hik : i = k := by
        have hi : i < env₁.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget₁; cases hget₁
        have hk : k < env₁.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq₁; cases hq₁
        rw [List.getElem?_eq_getElem hi] at hget₁
        rw [List.getElem?_eq_getElem hk] at hq₁
        exact (List.Nodup.getElem_inj_iff hnd₁).1 (Option.some.inj (hget₁.trans hq₁.symm))
      subst hik
      have hq2 : p₂ = q₂ := Option.some.inj (hget₂.symm.trans hq₂)
      exact hm₂.trans hq2
  | @fvar e₁ env₁ x v₁ hv₁ hk₁ hm₁ =>
    cases ht₂ with
    | @fvar _ _ _ v₂ hv₂ hk₂ hm₂ =>
      refine ⟨fun _ ↦ v₂, fun _ ↦ v₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _; simp
      · intro _ _; simp
      · intro v hv; exact (Finset.mem_singleton.1 hv).symm
      · intro w hw; exact (Finset.mem_singleton.1 hw).symm
      · intro v hv; rw [Finset.mem_singleton.1 hv, hk₁, hk₂]
      · intro _; rw [hm₁, hm₂]
      · intro v hv j hj
        have hvv : v = v₁ := Finset.mem_singleton.1 hv
        subst v
        have hj0 : j = 0 := by rw [hk₁] at hj; simp at hj; omega
        subst hj0
        have hm10 : N₁.mate (v₁, 0) = e₁ := by rw [← hm₁, N₁.mate_involutive]
        have hm20 : N₂.mate (v₂, 0) = e₂ := by rw [← hm₂, N₂.mate_involutive]
        exact ⟨fun _ ↦ hm20, fun hmem ↦ by rw [hm10] at hmem; exact absurd hmem he₁⟩
      · intro k p₁ p₂ hp₁ _
        refine ⟨fun hme ↦ ?_, fun v hv j hj hmv ↦ ?_⟩
        · rw [hm₁] at hme
          have hp1v : p₁.1 = v₁ := (congrArg Prod.fst hme).symm
          exact False.elim (henv₁ p₁ (List.mem_of_getElem? hp₁)
            (by rw [hp1v]; exact Finset.mem_singleton_self v₁))
        · have hvv : v = v₁ := Finset.mem_singleton.1 hv; subst v
          have hj0 : j = 0 := by rw [hk₁] at hj; simp at hj; omega
          subst hj0
          have hm10 : N₁.mate (v₁, 0) = e₁ := by rw [← hm₁, N₁.mate_involutive]
          rw [hm10] at hmv; subst hmv
          exact absurd (List.mem_of_getElem? hp₁) he_nenv
  | @era e₁ env₁ ed₁ hed₁ hk₁ hm₁ =>
    cases ht₂ with
    | @era _ _ ed₂ hed₂ hk₂ hm₂ =>
      refine ⟨fun _ ↦ ed₂, fun _ ↦ ed₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _; simp
      · intro _ _; simp
      · intro v hv; exact (Finset.mem_singleton.1 hv).symm
      · intro w hw; exact (Finset.mem_singleton.1 hw).symm
      · intro v hv; rw [Finset.mem_singleton.1 hv, hk₁, hk₂]
      · intro _; rw [hm₁, hm₂]
      · intro v hv j hj
        have hvv : v = ed₁ := Finset.mem_singleton.1 hv
        subst v
        have hj0 : j = 0 := by rw [hk₁] at hj; simp at hj; omega
        subst hj0
        have hm10 : N₁.mate (ed₁, 0) = e₁ := by rw [← hm₁, N₁.mate_involutive]
        have hm20 : N₂.mate (ed₂, 0) = e₂ := by rw [← hm₂, N₂.mate_involutive]
        exact ⟨fun _ ↦ hm20, fun hmem ↦ by rw [hm10] at hmem; exact absurd hmem he₁⟩
      · intro k p₁ p₂ hp₁ _
        refine ⟨fun hme ↦ ?_, fun v hv j hj hmv ↦ ?_⟩
        · rw [hm₁] at hme
          have hp1v : p₁.1 = ed₁ := (congrArg Prod.fst hme).symm
          exact False.elim (henv₁ p₁ (List.mem_of_getElem? hp₁)
            (by rw [hp1v]; exact Finset.mem_singleton_self ed₁))
        · have hvv : v = ed₁ := Finset.mem_singleton.1 hv; subst v
          have hj0 : j = 0 := by rw [hk₁] at hj; simp at hj; omega
          subst hj0
          have hm10 : N₁.mate (ed₁, 0) = e₁ := by rw [← hm₁, N₁.mate_involutive]
          rw [hm10] at hmv; subst hmv
          exact absurd (List.mem_of_getElem? hp₁) he_nenv
  | @app e₁ env₁ M Nterm v₁ VM₁ VN₁ hv₁ hk₁ hm₁ hvM₁ hvN₁ hdisj₁ hM₁ hN₁ ihM ihN =>
    cases ht₂ with
    | @app _ _ _ _ v₂ VM₂ VN₂ hv₂ hk₂ hm₂ hvM₂ hvN₂ hdisj₂ hM₂ hN₂ =>
      have hv₁_nenv : ∀ j : ℕ, (v₁, j) ∉ env₁ := fun j hmem ↦
        henv₁ (v₁, j) hmem (Finset.mem_insert_self v₁ _)
      obtain ⟨fM, gM, hMf, hMg, hMgf, hMfg, hMk, hMe, hMv, hMenv⟩ :=
        ihM hM₂ hlen hnd₁ hvM₁ (hv₁_nenv 0)
          (fun p hp hpM ↦ henv₁ p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
      obtain ⟨fN, gN, hNf, hNg, hNgf, hNfg, hNk, hNe, hNv, hNenv⟩ :=
        ihN hN₂ hlen hnd₁ hvN₁ (hv₁_nenv 2)
          (fun p hp hpN ↦ henv₁ p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
      classical
      let f : ℕ → ℕ := fun x ↦ if x = v₁ then v₂ else if x ∈ VM₁ then fM x else fN x
      let g : ℕ → ℕ := fun y ↦ if y = v₂ then v₁ else if y ∈ VM₂ then gM y else gN y
      have hf_v : f v₁ = v₂ := by simp [f]
      have hf_M : ∀ x ∈ VM₁, f x = fM x := fun x hx ↦ by
        have hne : x ≠ v₁ := fun h ↦ hvM₁ (h ▸ hx)
        simp [f, hne, hx]
      have hf_N : ∀ x ∈ VN₁, f x = fN x := fun x hx ↦ by
        have hne : x ≠ v₁ := fun h ↦ hvN₁ (h ▸ hx)
        have hnM : x ∉ VM₁ := Finset.disjoint_right.1 hdisj₁ hx
        simp [f, hne, hnM]
      have hg_v : g v₂ = v₁ := by simp [g]
      have hg_M : ∀ y ∈ VM₂, g y = gM y := fun y hy ↦ by
        have hne : y ≠ v₂ := fun h ↦ hvM₂ (h ▸ hy)
        simp [g, hne, hy]
      have hg_N : ∀ y ∈ VN₂, g y = gN y := fun y hy ↦ by
        have hne : y ≠ v₂ := fun h ↦ hvN₂ (h ▸ hy)
        have hnM : y ∉ VM₂ := Finset.disjoint_right.1 hdisj₂ hy
        simp [g, hne, hnM]
      refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_union] at hv ⊢
        rcases hv with rfl | hM | hN
        · exact Or.inl hf_v
        · rw [hf_M v hM]; exact Or.inr (Or.inl (hMf v hM))
        · rw [hf_N v hN]; exact Or.inr (Or.inr (hNf v hN))
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_union] at hw ⊢
        rcases hw with rfl | hM | hN
        · exact Or.inl hg_v
        · rw [hg_M w hM]; exact Or.inr (Or.inl (hMg w hM))
        · rw [hg_N w hN]; exact Or.inr (Or.inr (hNg w hN))
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hM | hN
        · rw [hf_v, hg_v]
        · rw [hf_M v hM, hg_M _ (hMf v hM), hMgf v hM]
        · rw [hf_N v hN, hg_N _ (hNf v hN), hNgf v hN]
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_union] at hw
        rcases hw with rfl | hM | hN
        · rw [hg_v, hf_v]
        · rw [hg_M w hM, hf_M _ (hMg w hM), hMfg w hM]
        · rw [hg_N w hN, hf_N _ (hNg w hN), hNfg w hN]
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hM | hN
        · rw [hf_v, hk₁, hk₂]
        · rw [hf_M v hM]; exact hMk v hM
        · rw [hf_N v hN]; exact hNk v hN
      · intro _; rw [hm₁, hm₂, hf_v]
      · intro v hv j hj
        simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with hvv | hM | hN
        · subst v; rw [hf_v]
          have hj3 : j < 3 := by rw [hk₁] at hj; exact hj
          have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hc with rfl | rfl | rfl
          · constructor
            · intro h0
              rcases affNet_top_mate hM₁ with h1 | h2
              · rw [h0] at h1
                exact absurd (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)) he₁
              · rw [h0] at h2; exact absurd h2 he_nenv
            · intro hmem
              rcases affNet_top_mate hM₁ with h1 | h2
              · rw [hMe h1, hf_M _ h1]
              · exact absurd hmem (henv₁ _ h2)
          · have hm11 : N₁.mate (v₁, 1) = e₁ := by rw [← hm₁, N₁.mate_involutive]
            have hm21 : N₂.mate (v₂, 1) = e₂ := by rw [← hm₂, N₂.mate_involutive]
            exact ⟨fun _ ↦ hm21, fun hmem ↦ by rw [hm11] at hmem; exact absurd hmem he₁⟩
          · constructor
            · intro h2
              rcases affNet_top_mate hN₁ with h1 | h2'
              · rw [h2] at h1
                exact absurd (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1)) he₁
              · rw [h2] at h2'; exact absurd h2' he_nenv
            · intro hmem
              rcases affNet_top_mate hN₁ with h1 | h2
              · rw [hNe h1, hf_N _ h1]
              · exact absurd hmem (henv₁ _ h2)
        · rw [hf_M v hM]
          constructor
          · intro hm_e
            rcases affNet_mate_mem hM₁ (p := (v, j)) hM hj with h0 | h1 | h2
            · rw [hm_e] at h0
              exact absurd (by rw [congrArg Prod.fst h0]; exact Finset.mem_insert_self v₁ _) he₁
            · rw [hm_e] at h1
              exact absurd (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)) he₁
            · rw [hm_e] at h2; exact absurd h2 he_nenv
          · intro hmem
            rcases affNet_mate_mem hM₁ (p := (v, j)) hM hj with h0 | h1 | h2
            · rw [h0, (hMv v hM j hj).1 h0, hf_v]
            · rw [(hMv v hM j hj).2 h1, hf_M _ h1]
            · exact absurd hmem (henv₁ _ h2)
        · rw [hf_N v hN]
          constructor
          · intro hm_e
            rcases affNet_mate_mem hN₁ (p := (v, j)) hN hj with h0 | h1 | h2
            · rw [hm_e] at h0
              exact absurd (by rw [congrArg Prod.fst h0]; exact Finset.mem_insert_self v₁ _) he₁
            · rw [hm_e] at h1
              exact absurd (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1)) he₁
            · rw [hm_e] at h2; exact absurd h2 he_nenv
          · intro hmem
            rcases affNet_mate_mem hN₁ (p := (v, j)) hN hj with h0 | h1 | h2
            · rw [h0, (hNv v hN j hj).1 h0, hf_v]
            · rw [(hNv v hN j hj).2 h1, hf_N _ h1]
            · exact absurd hmem (henv₁ _ h2)
      · intro k p₁ p₂ hp₁ hp₂
        refine ⟨fun hme ↦ ?_, fun v hv j hj hmv ↦ ?_⟩
        · rw [hm₁] at hme
          have hp1v : p₁.1 = v₁ := (congrArg Prod.fst hme).symm
          exact False.elim (henv₁ p₁ (List.mem_of_getElem? hp₁)
            (by rw [hp1v]; exact Finset.mem_insert_self v₁ _))
        · simp only [Finset.mem_insert, Finset.mem_union] at hv
          rcases hv with hvv | hM | hN
          · subst v; rw [hf_v]
            have hj3 : j < 3 := by rw [hk₁] at hj; exact hj
            have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases hc with rfl | rfl | rfl
            · exact (hMenv k p₁ p₂ hp₁ hp₂).1 hmv
            · have hm11 : N₁.mate (v₁, 1) = e₁ := by rw [← hm₁, N₁.mate_involutive]
              rw [hm11] at hmv; subst hmv
              exact absurd (List.mem_of_getElem? hp₁) he_nenv
            · exact (hNenv k p₁ p₂ hp₁ hp₂).1 hmv
          · rw [hf_M v hM]; exact (hMenv k p₁ p₂ hp₁ hp₂).2 v hM j hj hmv
          · rw [hf_N v hN]; exact (hNenv k p₁ p₂ hp₁ hp₂).2 v hN j hj hmv
  | @abs e₁ env₁ body v₁ VB₁ hv₁ hk₁ hm₁ hvB₁ hcnt hB₁ ihB =>
    cases ht₂ with
    | @abs _ _ _ v₂ VB₂ hv₂ hk₂ hm₂ hvB₂ _ hB₂ =>
      have hv₁_nenv : ∀ j : ℕ, (v₁, j) ∉ env₁ := fun j hmem ↦
        henv₁ (v₁, j) hmem (Finset.mem_insert_self v₁ _)
      have hndB : ((v₁, 2) :: env₁).Nodup := List.nodup_cons.2 ⟨hv₁_nenv 2, hnd₁⟩
      obtain ⟨fB, gB, hBf, hBg, hBgf, hBfg, hBk, hBe, hBv, hBenv⟩ :=
        ihB hB₂ (by simp [hlen]) hndB hvB₁ (by simp [hv₁_nenv 1])
          (fun p hp hpB ↦ by
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hpe
            · exact hvB₁ hpB
            · exact henv₁ p hpe (Finset.mem_insert_of_mem hpB))
      classical
      let f : ℕ → ℕ := fun x ↦ if x = v₁ then v₂ else fB x
      let g : ℕ → ℕ := fun y ↦ if y = v₂ then v₁ else gB y
      have hf_v : f v₁ = v₂ := by simp [f]
      have hf_B : ∀ x ∈ VB₁, f x = fB x := fun x hx ↦ by
        have hne : x ≠ v₁ := fun h ↦ hvB₁ (h ▸ hx)
        simp [f, hne]
      have hg_v : g v₂ = v₁ := by simp [g]
      have hg_B : ∀ y ∈ VB₂, g y = gB y := fun y hy ↦ by
        have hne : y ≠ v₂ := fun h ↦ hvB₂ (h ▸ hy)
        simp [g, hne]
      refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hB
        · exact Or.inl hf_v
        · rw [hf_B v hB]; exact Or.inr (hBf v hB)
      · intro w hw; simp only [Finset.mem_insert] at hw ⊢
        rcases hw with rfl | hB
        · exact Or.inl hg_v
        · rw [hg_B w hB]; exact Or.inr (hBg w hB)
      · intro v hv; simp only [Finset.mem_insert] at hv
        rcases hv with rfl | hB
        · rw [hf_v, hg_v]
        · rw [hf_B v hB, hg_B _ (hBf v hB), hBgf v hB]
      · intro w hw; simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hB
        · rw [hg_v, hf_v]
        · rw [hg_B w hB, hf_B _ (hBg w hB), hBfg w hB]
      · intro v hv; simp only [Finset.mem_insert] at hv
        rcases hv with rfl | hB
        · rw [hf_v, hk₁, hk₂]
        · rw [hf_B v hB]; exact hBk v hB
      · intro _; rw [hm₁, hm₂, hf_v]
      · intro v hv j hj
        simp only [Finset.mem_insert] at hv
        rcases hv with hvv | hB
        · subst v; rw [hf_v]
          have hj3 : j < 3 := by rw [hk₁] at hj; exact hj
          have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hc with rfl | rfl | rfl
          · have hm10 : N₁.mate (v₁, 0) = e₁ := by rw [← hm₁, N₁.mate_involutive]
            have hm20 : N₂.mate (v₂, 0) = e₂ := by rw [← hm₂, N₂.mate_involutive]
            exact ⟨fun _ ↦ hm20, fun hmem ↦ by rw [hm10] at hmem; exact absurd hmem he₁⟩
          · constructor
            · intro h1
              rcases affNet_top_mate hB₁ with hmB | hmE
              · rw [h1] at hmB; exact absurd (Finset.mem_insert_of_mem hmB) he₁
              · simp only [List.mem_cons] at hmE
                rcases hmE with hm2 | hme
                · rw [h1] at hm2
                  exact absurd (by rw [congrArg Prod.fst hm2]; exact Finset.mem_insert_self v₁ _)
                    he₁
                · rw [h1] at hme; exact absurd hme he_nenv
            · intro hmem
              rcases affNet_top_mate hB₁ with hmB | hmE
              · rw [hBe hmB, hf_B _ hmB]
              · simp only [List.mem_cons] at hmE
                rcases hmE with hm2 | hme
                · rw [hm2, (hBenv 0 (v₁, 2) (v₂, 2) rfl rfl).1 hm2, hf_v]
                · exact absurd hmem (henv₁ _ hme)
          · obtain ⟨q, hq, hmq⟩ := affNet_bvar_port hB₁ hcnt rfl
            have hm12 : N₁.mate (v₁, 2) = q := by rw [← hmq, N₁.mate_involutive]
            constructor
            · intro hm_e
              rw [hm12] at hm_e; subst hm_e
              rcases hq with hq1 | hqB
              · exact absurd (by rw [congrArg Prod.fst hq1]; exact Finset.mem_insert_self v₁ _)
                  he₁
              · exact absurd (Finset.mem_insert_of_mem hqB) he₁
            · intro _
              rw [hm12]
              rcases hq with rfl | hqB
              · have hm21 : N₂.mate (v₂, 1) = (v₂, 2) :=
                  (hBenv 0 (v₁, 2) (v₂, 2) rfl rfl).1 hmq
                rw [hf_v, ← hm21, N₂.mate_involutive]
              · have hqL : N₁.livePort q := by
                  have h2L : N₁.livePort (v₁, 2) := ⟨hv₁, by simp [hk₁]⟩
                  rw [← hm12]; exact N₁.mate_live _ h2L.1 h2L.2
                have hm2q : N₂.mate (fB q.1, q.2) = (v₂, 2) :=
                  (hBenv 0 (v₁, 2) (v₂, 2) rfl rfl).2 q.1 hqB q.2 hqL.2 hmq
                rw [hf_B _ hqB, ← hm2q, N₂.mate_involutive]
        · rw [hf_B v hB]
          constructor
          · intro hm_e
            rcases affNet_mate_mem hB₁ (p := (v, j)) hB hj with h1 | h2 | h3
            · rw [hm_e] at h1
              exact absurd (by rw [congrArg Prod.fst h1]; exact Finset.mem_insert_self v₁ _) he₁
            · rw [hm_e] at h2; exact absurd (Finset.mem_insert_of_mem h2) he₁
            · simp only [List.mem_cons] at h3
              rcases h3 with h3 | h3
              · rw [hm_e] at h3
                exact absurd (by rw [congrArg Prod.fst h3]; exact Finset.mem_insert_self v₁ _) he₁
              · rw [hm_e] at h3; exact absurd h3 he_nenv
          · intro hmem
            rcases affNet_mate_mem hB₁ (p := (v, j)) hB hj with h1 | h2 | h3
            · rw [h1, (hBv v hB j hj).1 h1, hf_v]
            · rw [(hBv v hB j hj).2 h2, hf_B _ h2]
            · simp only [List.mem_cons] at h3
              rcases h3 with h3 | h3
              · rw [h3, (hBenv 0 (v₁, 2) (v₂, 2) rfl rfl).2 v hB j hj h3, hf_v]
              · exact absurd hmem (henv₁ _ h3)
      · intro k p₁ p₂ hp₁ hp₂
        refine ⟨fun hme ↦ ?_, fun v hv j hj hmv ↦ ?_⟩
        · rw [hm₁] at hme
          have hp1v : p₁.1 = v₁ := (congrArg Prod.fst hme).symm
          exact False.elim (henv₁ p₁ (List.mem_of_getElem? hp₁)
            (by rw [hp1v]; exact Finset.mem_insert_self v₁ _))
        · simp only [Finset.mem_insert] at hv
          rcases hv with hvv | hB
          · subst v; rw [hf_v]
            have hj3 : j < 3 := by rw [hk₁] at hj; exact hj
            have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases hc with rfl | rfl | rfl
            · have hm10 : N₁.mate (v₁, 0) = e₁ := by rw [← hm₁, N₁.mate_involutive]
              rw [hm10] at hmv; subst hmv
              exact absurd (List.mem_of_getElem? hp₁) he_nenv
            · exact (hBenv (k + 1) p₁ p₂ (by simpa using hp₁) (by simpa using hp₂)).1 hmv
            · obtain ⟨q, hq, hmq⟩ := affNet_bvar_port hB₁ hcnt rfl
              have hm12 : N₁.mate (v₁, 2) = q := by rw [← hmq, N₁.mate_involutive]
              rw [hm12] at hmv; subst hmv
              rcases hq with rfl | hqB
              · exact absurd (List.mem_of_getElem? hp₁) (hv₁_nenv 1)
              · exact absurd (Finset.mem_insert_of_mem hqB) (henv₁ _ (List.mem_of_getElem? hp₁))
          · rw [hf_B v hB]
            exact (hBenv (k + 1) p₁ p₂ (by simpa using hp₁) (by simpa using hp₂)).2 v hB j hj hmv
  | @dead e₁ env₁ body arg ed₁ VB₁ VA₁ hed₁ hk₁ hedB₁ hedA₁ hdisj₁ hB₁ hA₁ ihB ihA =>
    cases ht₂ with
    | @dead _ _ _ _ ed₂ VB₂ VA₂ hed₂ hk₂ hedB₂ hedA₂ hdisj₂ hB₂ hA₂ =>
      have hed₁_nenv : (ed₁, 0) ∉ env₁ := fun hmem ↦
        henv₁ (ed₁, 0) hmem (Finset.mem_insert_self ed₁ _)
      have he₁_not_B : e₁.1 ∉ VB₁ := fun h ↦
        he₁ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      obtain ⟨fB, gB, hBf, hBg, hBgf, hBfg, hBk, hBe, hBv, hBenv⟩ :=
        ihB hB₂ hlen hnd₁ he₁_not_B he_nenv
          (fun p hp hpB ↦ henv₁ p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
      obtain ⟨fA, gA, hAf, hAg, hAgf, hAfg, hAk, hAe, hAv, hAenv⟩ :=
        ihA hA₂ hlen hnd₁ hedA₁ hed₁_nenv
          (fun p hp hpA ↦ henv₁ p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
      classical
      let f : ℕ → ℕ := fun x ↦ if x = ed₁ then ed₂ else if x ∈ VB₁ then fB x else fA x
      let g : ℕ → ℕ := fun y ↦ if y = ed₂ then ed₁ else if y ∈ VB₂ then gB y else gA y
      have hf_e : f ed₁ = ed₂ := by simp [f]
      have hf_B : ∀ x ∈ VB₁, f x = fB x := fun x hx ↦ by
        have hne : x ≠ ed₁ := fun h ↦ hedB₁ (h ▸ hx)
        simp [f, hne, hx]
      have hf_A : ∀ x ∈ VA₁, f x = fA x := fun x hx ↦ by
        have hne : x ≠ ed₁ := fun h ↦ hedA₁ (h ▸ hx)
        have hnB : x ∉ VB₁ := Finset.disjoint_right.1 hdisj₁ hx
        simp [f, hne, hnB]
      have hg_e : g ed₂ = ed₁ := by simp [g]
      have hg_B : ∀ y ∈ VB₂, g y = gB y := fun y hy ↦ by
        have hne : y ≠ ed₂ := fun h ↦ hedB₂ (h ▸ hy)
        simp [g, hne, hy]
      have hg_A : ∀ y ∈ VA₂, g y = gA y := fun y hy ↦ by
        have hne : y ≠ ed₂ := fun h ↦ hedA₂ (h ▸ hy)
        have hnB : y ∉ VB₂ := Finset.disjoint_right.1 hdisj₂ hy
        simp [g, hne, hnB]
      refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_union] at hv ⊢
        rcases hv with rfl | hB | hA
        · exact Or.inl hf_e
        · rw [hf_B v hB]; exact Or.inr (Or.inl (hBf v hB))
        · rw [hf_A v hA]; exact Or.inr (Or.inr (hAf v hA))
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_union] at hw ⊢
        rcases hw with rfl | hB | hA
        · exact Or.inl hg_e
        · rw [hg_B w hB]; exact Or.inr (Or.inl (hBg w hB))
        · rw [hg_A w hA]; exact Or.inr (Or.inr (hAg w hA))
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hB | hA
        · rw [hf_e, hg_e]
        · rw [hf_B v hB, hg_B _ (hBf v hB), hBgf v hB]
        · rw [hf_A v hA, hg_A _ (hAf v hA), hAgf v hA]
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_union] at hw
        rcases hw with rfl | hB | hA
        · rw [hg_e, hf_e]
        · rw [hg_B w hB, hf_B _ (hBg w hB), hBfg w hB]
        · rw [hg_A w hA, hf_A _ (hAg w hA), hAfg w hA]
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hB | hA
        · rw [hf_e, hk₁, hk₂]
        · rw [hf_B v hB]; exact hBk v hB
        · rw [hf_A v hA]; exact hAk v hA
      · intro hmem
        rcases affNet_top_mate hB₁ with h1 | h2
        · rw [hBe h1, hf_B _ h1]
        · exact absurd hmem (henv₁ _ h2)
      · intro v hv j hj
        simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with hvv | hB | hA
        · subst v; rw [hf_e]
          have hj0 : j = 0 := by rw [hk₁] at hj; simp at hj; omega
          subst hj0
          constructor
          · intro h0
            rcases affNet_top_mate hA₁ with h1 | h2
            · rw [h0] at h1
              exact absurd (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1)) he₁
            · rw [h0] at h2; exact absurd h2 he_nenv
          · intro hmem
            rcases affNet_top_mate hA₁ with h1 | h2
            · rw [hAe h1, hf_A _ h1]
            · exact absurd hmem (henv₁ _ h2)
        · rw [hf_B v hB]
          constructor
          · intro hm_e; exact (hBv v hB j hj).1 hm_e
          · intro hmem
            rcases affNet_mate_mem hB₁ (p := (v, j)) hB hj with h0 | h1 | h2
            · rw [h0] at hmem; exact absurd hmem he₁
            · rw [(hBv v hB j hj).2 h1, hf_B _ h1]
            · exact absurd hmem (henv₁ _ h2)
        · rw [hf_A v hA]
          constructor
          · intro hm_e
            rcases affNet_mate_mem hA₁ (p := (v, j)) hA hj with h0 | h1 | h2
            · rw [hm_e] at h0
              exact absurd (by rw [congrArg Prod.fst h0]; exact Finset.mem_insert_self ed₁ _) he₁
            · rw [hm_e] at h1
              exact absurd (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1)) he₁
            · rw [hm_e] at h2; exact absurd h2 he_nenv
          · intro hmem
            rcases affNet_mate_mem hA₁ (p := (v, j)) hA hj with h0 | h1 | h2
            · rw [h0, (hAv v hA j hj).1 h0, hf_e]
            · rw [(hAv v hA j hj).2 h1, hf_A _ h1]
            · exact absurd hmem (henv₁ _ h2)
      · intro k p₁ p₂ hp₁ hp₂
        refine ⟨(hBenv k p₁ p₂ hp₁ hp₂).1, fun v hv j hj hmv ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with hvv | hB | hA
        · subst v; rw [hf_e]
          have hj0 : j = 0 := by rw [hk₁] at hj; simp at hj; omega
          subst hj0
          exact (hAenv k p₁ p₂ hp₁ hp₂).1 hmv
        · rw [hf_B v hB]; exact (hBenv k p₁ p₂ hp₁ hp₂).2 v hB j hj hmv
        · rw [hf_A v hA]; exact (hAenv k p₁ p₂ hp₁ hp₂).2 v hA j hj hmv

/-- Any two `AffRootedNet` instances encoding the same `AffTerm` are isomorphic (`NetIso`). -/
theorem netIso_of_affRootedNet {Var : Type u} {N₁ N₂ : DeltaNet Var} {T : AffTerm Var}
    (h₁ : AffRootedNet N₁ T) (h₂ : AffRootedNet N₂ T) : Nonempty (NetIso N₁ N₂) := by
  obtain ⟨r₁, V₁, hr₁, hkr₁, hrV₁, hnodes₁, hloops₁, ht₁⟩ := h₁
  obtain ⟨r₂, V₂, hr₂, hkr₂, hrV₂, hnodes₂, hloops₂, ht₂⟩ := h₂
  obtain ⟨f, g, hf, hg, hgf, hfg, hkind, hme, hmv, _⟩ :=
    affNet_bijection ht₁ ht₂ rfl List.nodup_nil hrV₁ (by simp) (by simp)
  let F : ℕ → ℕ := fun v ↦ if v = r₁ then r₂ else f v
  let G : ℕ → ℕ := fun w ↦ if w = r₂ then r₁ else g w
  have hFr : F r₁ = r₂ := by simp [F]
  have hFV : ∀ v ∈ V₁, F v = f v := fun v hv ↦ by
    have hne : v ≠ r₁ := fun h ↦ hrV₁ (h ▸ hv)
    simp [F, hne]
  have hGr : G r₂ = r₁ := by simp [G]
  have hGV : ∀ w ∈ V₂, G w = g w := fun w hw ↦ by
    have hne : w ≠ r₂ := fun h ↦ hrV₂ (h ▸ hw)
    simp [G, hne]
  refine ⟨{
    toFun := F
    invFun := G
    map_mem := fun v hv ↦ by
      rw [hnodes₁, Finset.mem_insert] at hv
      rw [hnodes₂, Finset.mem_insert]
      rcases hv with rfl | hV
      · exact Or.inl hFr
      · rw [hFV v hV]; exact Or.inr (hf v hV)
    inv_mem := fun w hw ↦ by
      rw [hnodes₂, Finset.mem_insert] at hw
      rw [hnodes₁, Finset.mem_insert]
      rcases hw with rfl | hV
      · exact Or.inl hGr
      · rw [hGV w hV]; exact Or.inr (hg w hV)
    left_inv := fun v hv ↦ by
      rw [hnodes₁, Finset.mem_insert] at hv
      rcases hv with rfl | hV
      · rw [hFr, hGr]
      · rw [hFV v hV, hGV _ (hf v hV), hgf v hV]
    right_inv := fun w hw ↦ by
      rw [hnodes₂, Finset.mem_insert] at hw
      rcases hw with rfl | hV
      · rw [hGr, hFr]
      · rw [hGV w hV, hFV _ (hg w hV), hfg w hV]
    map_kind := fun v hv ↦ by
      rw [hnodes₁, Finset.mem_insert] at hv
      rcases hv with rfl | hV
      · rw [hFr, hkr₁, hkr₂]
      · rw [hFV v hV]; exact (hkind v hV).symm
    map_mate := fun p hp ↦ by
      have hp1 : p.1 ∈ insert r₁ V₁ := hnodes₁ ▸ hp.1
      simp only [Finset.mem_insert] at hp1
      rcases hp1 with hpr | hpV
      · have hp2 : p.2 = 0 := by
          have h2 := hp.2; rw [hpr, hkr₁] at h2; simp at h2; omega
        have hpeq : p = (r₁, 0) := Prod.ext hpr hp2
        rw [hpeq, hFr]
        rcases affNet_top_mate ht₁ with hmem | hnil
        · rw [hme hmem, hFV _ hmem]
        · cases hnil
      · rw [hFV p.1 hpV]
        rcases affNet_mate_mem ht₁ hpV hp.2 with hm_r | hm_V | hnil
        · rw [hm_r, hFr]; exact (hmv p.1 hpV p.2 hp.2).1 hm_r
        · rw [hFV _ hm_V]; exact (hmv p.1 hpV p.2 hp.2).2 hm_V
        · cases hnil
    map_loops := hloops₁.trans hloops₂.symm }⟩

/-- Any `AffRootedNet N (toAffTerm t.term)` represents `phiQ .A t` in `DeltaNetQ`. -/
theorem toNetQ_eq_phiQ_of_affRootedNet_toAffTerm {Var : Type u} [HasFresh Var] {N : DeltaNet Var}
    {t : LambdaTerm .A Var} (h : AffRootedNet N (toAffTerm t.term)) :
    toNetQ N = phiQ .A t :=
  toNetQ_eq_iff.2 (netIso_of_affRootedNet h (affRootedNet_translateTerm_A t))

/-! ### Pure-Canonicalization Normal Forms Are Canonical -/

/-- Predicate recognizing dead subtrees built solely from bound variables and nested `dead` nodes.
-/
@[expose] def IsDeadBVarTree {Var : Type u} : AffTerm Var → Prop
  | .bvar _ => True
  | .dead b a => IsDeadBVarTree b ∧ IsDeadBVarTree a
  | _ => False

/-- Predicate stating that every dead argument in `T` is an `IsDeadBVarTree` and `T` has no `.era`.
-/
@[expose] def OnlyDeadBVars {Var : Type u} : AffTerm Var → Prop
  | .bvar _ => True
  | .fvar _ => True
  | .era => False
  | .app l r => OnlyDeadBVars l ∧ OnlyDeadBVars r
  | .abs b => OnlyDeadBVars b
  | .dead b a => OnlyDeadBVars b ∧ IsDeadBVarTree a

/-- Wrap a list of dead bound-variable occurrences around `body`. -/
@[expose] def wrapDeadBVars {Var : Type u} (body : AffTerm Var) : List ℕ → AffTerm Var
  | [] => body
  | i :: ds => .dead (wrapDeadBVars body ds) (.bvar i)

private theorem wrapDeadBVars_append {Var : Type u} (body : AffTerm Var) (ds₁ ds₂ : List ℕ) :
    wrapDeadBVars (wrapDeadBVars body ds₂) ds₁ = wrapDeadBVars body (ds₁ ++ ds₂) := by
  induction ds₁ with
  | nil => rfl
  | cons i tl ih => simp [wrapDeadBVars, ih]

private theorem countBVarAff_wrapDeadBVars {Var : Type u} (body : AffTerm Var) (ds : List ℕ)
    (k : ℕ) :
    countBVarAff k (wrapDeadBVars body ds) =
      countBVarAff k body + (ds.filter fun i ↦ decide (i = k)).length := by
  induction ds with
  | nil => simp [wrapDeadBVars]
  | cons i tl ih =>
    simp only [wrapDeadBVars, countBVarAff_dead, countBVarAff_bvar, ih, List.filter_cons]
    by_cases h : i = k
    · simp [h]; omega
    · simp [h]

private theorem affNet_dead_arg_isDeadBVarTree {Var : Type u} {N : DeltaNet Var}
    (hsys : InSystem .A N) (hnorm : Relation.Normal PureCanonAStep N)
    {V : Finset ℕ} {e : ℕ} {env : List Port} {arg : AffTerm Var}
    (he : e ∈ N.nodes) (hke : N.kind e = .eraser)
    (hA : AffNet N V (e, 0) env arg) : IsDeadBVarTree arg := by
  generalize hentry : (e, 0) = entry at hA
  induction hA generalizing e with
  | bvar => trivial
  | @fvar entry env x v hv hkv hm =>
    subst hentry
    have hne : v ≠ e := by intro h; subst h; rw [hkv] at hke; cases hke
    have hm' : N.mate (v, 0) = (e, 0) := by rw [← hm, N.mate_involutive]
    let N' := applySpec N (fvarEraSpec v e) (validSpec_fvarEraSpec hv he hne hkv hke hm')
    exact False.elim (hnorm ⟨N', .fvarEra, by decide, hsys, v, e, x, hv, he, hne, hkv, hke, hm',
      rfl⟩)
  | @era entry env e' he' hke' hm =>
    subst hentry
    have hne : e ≠ e' := by
      intro h; subst h
      exact N.mate_ne_self (e, 0) he (by simp [hke]) hm
    have hap : IsActivePair N e e' :=
      ⟨he, he', hne, by simp [hke], by simp [hke'], hm⟩
    let N' := applySpec N (annSpec e e' 0)
      (validSpec_annSpec hap (by simp [hke]) (by simp [hke']))
    exact False.elim (hnorm ⟨N', .eraAnn, by decide, hsys, e, e', hap, hke, hke', rfl⟩)
  | @app entry env M Nterm v VM VN hv hkv hm _ _ _ _ _ _ _ =>
    subst hentry
    have hne : v ≠ e := by intro h; subst h; rw [hkv] at hke; cases hke
    have hm' : N.mate (v, 1) = (e, 0) := by rw [← hm, N.mate_involutive]
    have hb0 : N.freshId ∉ N.nodes := N.freshId_add_not_mem 0
    have hb1 : N.freshId + 1 ∉ N.nodes := N.freshId_add_not_mem 1
    let N' := applySpec N (fanDecaySpec v e N.freshId)
      (validSpec_fanDecaySpec hv he hne hkv hke hm' hb0 hb1)
    exact False.elim (hnorm ⟨N', .fanDecay, by decide, hsys, v, e, N.freshId, hv, he, hne, hkv,
      hke, hm', hb0, hb1, rfl⟩)
  | @abs entry env body v VB hv hkv hm _ _ _ _ =>
    subst hentry
    have hne : v ≠ e := by intro h; subst h; rw [hkv] at hke; cases hke
    have hm' : N.mate (v, 0) = (e, 0) := by rw [← hm, N.mate_involutive]
    have hap : IsActivePair N v e :=
      ⟨hv, he, hne, by simp [hkv], by simp [hke], hm'⟩
    have hfr : ∀ k < 2, N.freshId + k ∉ N.nodes := fun k _ ↦ N.freshId_add_not_mem k
    let N' := applySpec N (bipartiteCommSpec v e N.freshId 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan))
      (validSpec_bipartiteCommSpec hap (by simpa using hfr)
        (by simp [hkv]) (by simp [hke])
        (fun _ _ ↦ rfl) (fun _ h ↦ by omega))
    exact False.elim (hnorm ⟨N', .fanEra, by decide, hsys, v, e, N.freshId, hap, hkv, hke, hfr,
      rfl⟩)
  | @dead entry env body arg' ed' VB VA hed' hked' _ _ _ _ _ ihB ihA =>
    exact ⟨ihB he hke hentry, ihA hed' hked' rfl⟩

/-- Every `PureCanonAStep`-normal `AffNet` with `LiveNoEra T` satisfies `OnlyDeadBVars T`. -/
theorem affNet_onlyDeadBVars_of_normal {Var : Type u} {N : DeltaNet Var}
    (hsys : InSystem .A N) (hnorm : Relation.Normal PureCanonAStep N)
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var}
    (h : AffNet N V entry env T) (hlive : LiveNoEra T) : OnlyDeadBVars T := by
  induction h with
  | bvar => trivial
  | fvar => trivial
  | era => exact False.elim hlive
  | app _ _ _ _ _ _ _ _ ihM ihN => exact ⟨ihM hlive.1, ihN hlive.2⟩
  | abs _ _ _ _ _ _ ihB => exact ihB hlive
  | dead he hk _ _ _ _ hA ihB _ =>
    exact ⟨ihB hlive, affNet_dead_arg_isDeadBVarTree hsys hnorm he hk hA⟩

private theorem affNet_wrap_map {Var : Type u} {N : DeltaNet Var}
    {entry : Port} {env : List Port} {X Y : AffTerm Var} {ds₂ : List ℕ}
    (f : ∀ {W : Finset ℕ}, AffNet N W entry env X → AffNet N W entry env (wrapDeadBVars Y ds₂)) :
    ∀ {ds₁ : List ℕ} {V : Finset ℕ},
      AffNet N V entry env (wrapDeadBVars X ds₁) →
      AffNet N V entry env (wrapDeadBVars Y (ds₁ ++ ds₂))
  | [], _, h => f h
  | i :: ds₁, _, h => by
    cases h with
    | dead he hk heB heA hdisj hB hA =>
      exact AffNet.dead he hk heB heA hdisj (affNet_wrap_map f hB) hA

private theorem affNet_flatten_dead_tree {Var : Type u} {N : DeltaNet Var}
    {entry : Port} {env : List Port} :
    ∀ {arg : AffTerm Var} {body : AffTerm Var} {V : Finset ℕ},
      IsDeadBVarTree arg → AffNet N V entry env (.dead body arg) →
      ∃ ds : List ℕ, AffNet N V entry env (wrapDeadBVars body ds) ∧
        ∀ k, countBVarAff k (wrapDeadBVars body ds) = countBVarAff k (.dead body arg)
  | .bvar i, body, _, _, h => ⟨[i], h, fun _ ↦ rfl⟩
  | .dead a₁ a₂, body, _, ⟨ht₁, ht₂⟩, h => by
    have hf := affNet_float_dead_arg h
    cases hf with
    | dead he hk heB heA hdisj hB hA =>
      obtain ⟨ds₂, hB', hcnt₂⟩ := affNet_flatten_dead_tree ht₂ hB
      have hmid : AffNet N _ entry env (.dead (wrapDeadBVars body ds₂) a₁) :=
        AffNet.dead he hk heB heA hdisj hB' hA
      obtain ⟨ds₁, hfin, hcnt₁⟩ := affNet_flatten_dead_tree ht₁ hmid
      refine ⟨ds₁ ++ ds₂, ?_, fun k ↦ ?_⟩
      · rwa [← wrapDeadBVars_append]
      · rw [← wrapDeadBVars_append, hcnt₁ k]
        simp only [countBVarAff_dead, hcnt₂ k]
        omega
  | .fvar _, _, _, ht, _ => False.elim ht
  | .era, _, _, ht, _ => False.elim ht
  | .app _ _, _, _, ht, _ => False.elim ht
  | .abs _, _, _, ht, _ => False.elim ht

private theorem affNet_float_app_left_wrap {Var : Type u} {N : DeltaNet Var}
    {entry : Port} {env : List Port} {M R : AffTerm Var} :
    ∀ {ds : List ℕ} {V : Finset ℕ},
      AffNet N V entry env (.app (wrapDeadBVars M ds) R) →
      AffNet N V entry env (wrapDeadBVars (.app M R) ds)
  | [], _, h => h
  | _ :: ds, _, h => by
    have hf := affNet_float_app_left h
    cases hf with
    | dead he hk heB heA hdisj hB hA =>
      exact AffNet.dead he hk heB heA hdisj (affNet_float_app_left_wrap hB) hA

private theorem affNet_float_app_right_wrap {Var : Type u} {N : DeltaNet Var}
    {entry : Port} {env : List Port} {M R : AffTerm Var} :
    ∀ {ds : List ℕ} {V : Finset ℕ},
      AffNet N V entry env (.app M (wrapDeadBVars R ds)) →
      AffNet N V entry env (wrapDeadBVars (.app M R) ds)
  | [], _, h => h
  | _ :: ds, _, h => by
    have hf := affNet_float_app_right h
    cases hf with
    | dead he hk heB heA hdisj hB hA =>
      exact AffNet.dead he hk heB heA hdisj (affNet_float_app_right_wrap hB) hA

private theorem affNet_wrap_comm_head_inv {Var : Type u} {N : DeltaNet Var}
    {entry : Port} {env : List Port} {body : AffTerm Var} {j : ℕ} :
    ∀ {ds : List ℕ} {V : Finset ℕ},
      AffNet N V entry env (.dead (wrapDeadBVars body ds) (.bvar j)) →
      AffNet N V entry env (wrapDeadBVars (.dead body (.bvar j)) ds)
  | [], _, h => h
  | _ :: ds, _, h => by
    have hc := affNet_dead_comm h
    cases hc with
    | dead he hk heB heA hdisj hB hA =>
      exact AffNet.dead he hk heB heA hdisj (affNet_wrap_comm_head_inv hB) hA

private theorem affNet_float_abs_wrap_nonzero {Var : Type u} {N : DeltaNet Var}
    {entry : Port} {env : List Port} {body : AffTerm Var} :
    ∀ {ds : List ℕ} {V : Finset ℕ},
      (∀ i ∈ ds, i ≠ 0) →
      AffNet N V entry env (.abs (wrapDeadBVars body ds)) →
      (∀ p ∈ env, p.1 ∉ V) →
      AffNet N V entry env (wrapDeadBVars (.abs body) (ds.map (· - 1)))
  | [], _, _, h, _ => h
  | i :: ds, _, hnz, h, henv => by
    have hi : i ≠ 0 := hnz i List.mem_cons_self
    have h0 : countBVarAff 0 (.bvar i : AffTerm Var) = 0 := by simp [hi]
    have hf := affNet_float_abs h h0 henv
    have hsub : dbSubstAff 0 (.era : AffTerm Var) (.bvar i) = .bvar (i - 1) := by
      have hpos : 0 < i := Nat.pos_of_ne_zero hi
      simp [hi, hpos]
    rw [hsub] at hf
    cases hf with
    | dead he hk heB heA hdisj hB hA =>
      have henvB : ∀ p ∈ env, p.1 ∉ _ := fun p hp hpB ↦
        henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB))
      exact AffNet.dead he hk heB heA hdisj
        (affNet_float_abs_wrap_nonzero (fun j hj ↦ hnz j (List.mem_cons_of_mem _ hj)) hB henvB) hA

private theorem count_filter_map_pred (ds : List ℕ) (hnz : ∀ i ∈ ds, i ≠ 0) (k : ℕ) :
    ((ds.map (· - 1)).filter fun i ↦ decide (i = k)).length =
      (ds.filter fun i ↦ decide (i = k + 1)).length := by
  induction ds with
  | nil => rfl
  | cons a tl ih =>
    have ha : a ≠ 0 := hnz a List.mem_cons_self
    have hiff : (a - 1 = k) ↔ (a = k + 1) := by omega
    simp only [List.map_cons, List.filter_cons]
    by_cases h : a = k + 1
    · simp [h, ih (fun j hj ↦ hnz j (List.mem_cons_of_mem _ hj))]
    · have h' : a - 1 ≠ k := fun h1 ↦ h (hiff.1 h1)
      simp [h, h', ih (fun j hj ↦ hnz j (List.mem_cons_of_mem _ hj))]

private theorem affNet_float_abs_wrap {Var : Type u} {N : DeltaNet Var}
    {entry : Port} {env : List Port} {body : AffTerm Var} :
    ∀ {ds : List ℕ} {V : Finset ℕ},
      AffNet N V entry env (.abs (wrapDeadBVars body ds)) →
      (∀ p ∈ env, p.1 ∉ V) →
      ∃ ds' : List ℕ,
        AffNet N V entry env
          (wrapDeadBVars (if countBVarAff 0 body = 0 then .abs (.dead body (.bvar 0))
            else .abs body) ds') ∧
        ∀ k, countBVarAff k
          (wrapDeadBVars (if countBVarAff 0 body = 0 then .abs (.dead body (.bvar 0))
            else .abs body) ds') =
          countBVarAff k (.abs (wrapDeadBVars body ds))
  | [], _, h, _ => by
    have h1 : countBVarAff 0 body = 1 := by
      cases h with | abs _ _ _ _ hcnt _ => exact hcnt
    have hne : countBVarAff 0 body ≠ 0 := by omega
    refine ⟨[], ?_, fun _ ↦ by simp [hne, wrapDeadBVars]⟩
    simpa [hne, wrapDeadBVars] using h
  | i :: ds, _, h, henv => by
    by_cases hi : i = 0
    · subst hi
      cases h with
      | abs hv hkv hmv hvB hcnt hB =>
        simp only [wrapDeadBVars, countBVarAff_dead, countBVarAff_bvar, ↓reduceIte] at hcnt
        have hwrap0 : countBVarAff 0 (wrapDeadBVars body ds) = 0 := by omega
        rw [countBVarAff_wrapDeadBVars] at hwrap0
        have hb0 : countBVarAff 0 body = 0 := by omega
        have hnz : ∀ j ∈ ds, j ≠ 0 := by
          intro j hj h0; subst h0
          have hmem : 0 ∈ ds.filter fun x ↦ decide (x = 0) :=
            List.mem_filter.2 ⟨hj, by simp⟩
          have hpos : 0 < (ds.filter fun x ↦ decide (x = 0)).length :=
            List.length_pos_of_mem hmem
          omega
        have hB' := affNet_wrap_comm_head_inv hB
        have hcnt' : countBVarAff 0 (wrapDeadBVars (.dead body (.bvar 0)) ds) = 1 := by
          rw [countBVarAff_wrapDeadBVars]
          have hfilt0 : (ds.filter fun x ↦ decide (x = 0)).length = 0 := by omega
          simp [hb0, hfilt0]
        have habs' : AffNet N _ entry env (.abs (wrapDeadBVars (.dead body (.bvar 0)) ds)) :=
          AffNet.abs hv hkv hmv hvB hcnt' hB'
        have hfin := affNet_float_abs_wrap_nonzero hnz habs' henv
        refine ⟨ds.map (· - 1), ?_, fun k ↦ ?_⟩
        · simpa [hb0] using hfin
        · simp only [hb0, ↓reduceIte, countBVarAff_wrapDeadBVars, countBVarAff_abs,
            countBVarAff_dead, countBVarAff_bvar, wrapDeadBVars, count_filter_map_pred ds hnz k]
          split_ifs <;> omega
    · have h0 : countBVarAff 0 (.bvar i : AffTerm Var) = 0 := by simp [hi]
      have hf := affNet_float_abs h h0 henv
      have hsub : dbSubstAff 0 (.era : AffTerm Var) (.bvar i) = .bvar (i - 1) := by
        have hpos : 0 < i := Nat.pos_of_ne_zero hi
        simp [hi, hpos]
      rw [hsub] at hf
      cases hf with
      | dead he hk heB heA hdisj hB hA =>
        have henvB : ∀ p ∈ env, p.1 ∉ _ := fun p hp hpB ↦
          henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB))
        obtain ⟨ds', hB', hcnt'⟩ := affNet_float_abs_wrap hB henvB
        refine ⟨(i - 1) :: ds', AffNet.dead he hk heB heA hdisj hB' hA, fun k ↦ ?_⟩
        simp only [wrapDeadBVars, countBVarAff_dead, countBVarAff_abs, countBVarAff_bvar, hcnt' k]
        have hiff : (i - 1 = k) ↔ (i = k + 1) := by omega
        by_cases hik : i = k + 1
        · simp [hik]
        · have hik' : i - 1 ≠ k := fun h1 ↦ hik (hiff.1 h1)
          simp [hik, hik']

/-- Every `AffNet` satisfying `OnlyDeadBVars T` can be re-expressed on the exact same net `N` and
node set `V` as `wrapDeadBVars (toAffTerm (liveTerm T)) ds` with identical `countBVarAff`. -/
theorem affNet_norm_of_onlyDeadBVars {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var}
    (h : AffNet N V entry env T) (honly : OnlyDeadBVars T)
    (henv : ∀ p ∈ env, p.1 ∉ V) :
    ∃ ds : List ℕ,
      AffNet N V entry env (wrapDeadBVars (toAffTerm (liveTerm T)) ds) ∧
      ∀ k, countBVarAff k (wrapDeadBVars (toAffTerm (liveTerm T)) ds) = countBVarAff k T := by
  induction h with
  | bvar hget hm => exact ⟨[], AffNet.bvar hget hm, fun _ ↦ rfl⟩
  | fvar hv hk hm => exact ⟨[], AffNet.fvar hv hk hm, fun _ ↦ rfl⟩
  | era => exact False.elim honly
  | @app entry env M Nterm v VM VN hv hk hm hvM hvN hdisj hM hN ihM ihN =>
    obtain ⟨dsM, hM', hcntM⟩ := ihM honly.1
      (fun p hp hpM ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
    obtain ⟨dsN, hN', hcntN⟩ := ihN honly.2
      (fun p hp hpN ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
    have happ : AffNet N _ entry env
        (.app (wrapDeadBVars (toAffTerm (liveTerm M)) dsM)
          (wrapDeadBVars (toAffTerm (liveTerm Nterm)) dsN)) :=
      AffNet.app hv hk hm hvM hvN hdisj hM' hN'
    have hfl := affNet_float_app_left_wrap happ
    have hfin := affNet_wrap_map (fun h' ↦ affNet_float_app_right_wrap h') hfl
    refine ⟨dsM ++ dsN, hfin, fun k ↦ ?_⟩
    simp only [liveTerm_app, toAffTerm_app, countBVarAff_wrapDeadBVars, countBVarAff_app,
      List.filter_append, List.length_append]
    have h1 := hcntM k; have h2 := hcntN k
    rw [countBVarAff_wrapDeadBVars] at h1 h2
    omega
  | @abs entry env body v VB hv hk hm hvB hcnt hB ihB =>
    have henvB : ∀ p ∈ (v, 2) :: env, p.1 ∉ VB := by
      intro p hp hpB
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hvB hpB
      · exact henv p hp' (Finset.mem_insert_of_mem hpB)
    obtain ⟨dsB, hB', hcntB⟩ := ihB honly henvB
    have hcntB0 : countBVarAff 0 (wrapDeadBVars (toAffTerm (liveTerm body)) dsB) = 1 := by
      rw [hcntB 0, hcnt]
    have habs : AffNet N _ entry env (.abs (wrapDeadBVars (toAffTerm (liveTerm body)) dsB)) :=
      AffNet.abs hv hk hm hvB hcntB0 hB'
    obtain ⟨ds', hfin, hcnt'⟩ := affNet_float_abs_wrap habs henv
    have hto :
        (if countBVarAff 0 (toAffTerm (liveTerm body)) = 0
          then AffTerm.abs (.dead (toAffTerm (liveTerm body)) (.bvar 0))
          else AffTerm.abs (toAffTerm (liveTerm body))) =
        toAffTerm (liveTerm (.abs body)) := by
      simp [toAffTerm_abs, countBVarAff_toAffTerm]
    rw [hto] at hfin hcnt'
    refine ⟨ds', hfin, fun k ↦ ?_⟩
    rw [hcnt' k]
    exact hcntB (k + 1)
  | @dead entry env body arg e VB VA he hk heB heA hdisj hB hA ihB _ =>
    obtain ⟨dsB, hB', hcntB⟩ := ihB honly.1
      (fun p hp hpB ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
    have hmid : AffNet N _ entry env
        (.dead (wrapDeadBVars (toAffTerm (liveTerm body)) dsB) arg) :=
      AffNet.dead he hk heB heA hdisj hB' hA
    obtain ⟨dsA, hfin, hcntA⟩ := affNet_flatten_dead_tree honly.2 hmid
    rw [wrapDeadBVars_append] at hfin hcntA
    refine ⟨dsA ++ dsB, hfin, fun k ↦ ?_⟩
    simp only [liveTerm_dead]
    rw [hcntA k]
    simp only [countBVarAff_dead, hcntB k]

/-- Every `PureCanonAStep`-normal `AffRootedNet N T` with `LiveNoEra T` is canonical:
`toNetQ N = phiQ .A (LambdaTerm.ofInLambda ...)` for `liveTerm T`. -/
theorem affRootedNet_canonical_of_pureCanon_normal {Var : Type u} [HasFresh Var]
    {N : DeltaNet Var} {T : AffTerm Var}
    (h : AffRootedNet N T) (hlive : LiveNoEra T)
    (hnorm : Relation.Normal PureCanonAStep N) :
    ∃ (hin : InLambda .A (liveTerm T)), toNetQ N = phiQ .A (LambdaTerm.ofInLambda hin) := by
  have hsys : InSystem .A N := inSystem_A_of_affRootedNet h
  obtain ⟨r, V, hr, hkr, hrV, hnodes, hloops, hnet⟩ := h
  have ⟨hA, hlc⟩ := affNet_liveTerm_inA hnet hlive
  have hin : InLambda .A (liveTerm T) := ⟨(Term.lcAt_iff_LC _).1 hlc, hA⟩
  have honly : OnlyDeadBVars T := affNet_onlyDeadBVars_of_normal hsys hnorm hnet hlive
  obtain ⟨ds, hwrap, _⟩ := affNet_norm_of_onlyDeadBVars hnet honly (by simp)
  have hds : ds = [] := by
    cases ds with
    | nil => rfl
    | cons i tl =>
      cases hwrap with
      | dead _ _ _ _ _ _ hA =>
        cases hA with
        | bvar hget _ => simp at hget
  subst hds
  have hroot : AffRootedNet N (toAffTerm (LambdaTerm.ofInLambda hin).term) :=
    ⟨r, V, hr, hkr, hrV, hnodes, hloops, hwrap⟩
  exact ⟨hin, toNetQ_eq_phiQ_of_affRootedNet_toAffTerm hroot⟩

end Papers.arxiv_2505_20314

end
