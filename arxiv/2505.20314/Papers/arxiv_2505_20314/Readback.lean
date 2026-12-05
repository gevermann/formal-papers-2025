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

public import Papers.arxiv_2505_20314.Translation

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Label-Free Readback, Definition 1 Bijection, and Canonical Active Pairs (`arXiv:2505.20314`)

This module formalizes label-free structural readback (`main.tex:606`), Definition 1
(`main.tex:459-469`), and the exact active-pair / $\beta$-redex correspondence on canonical nets.

## Main definitions

- `readbackGo`, `readback`, `readbackQ`, `termDepth`: label-free structural readback.
- `CanonicalNet`, `ProperCoreNet`, `phiEquiv`, `phiInv`: Definition 1 sets and bijection.

## Main results

- `readback_of_netIso`, `readback_translateTerm`, `phiQ_injective`.
- `canonical_imp_inSystemQ`, `canonical_imp_properCore`, `properCore_imp_inSystemQ`,
  `rootNodes_card_of_properCore`, `exists_inSystemQ_not_properCore`.
- `activePair_translateTerm_is_fan_fan`, `activePair_translateTerm_iff_hasRedex`,
  `normal_coreStepQ_phiQ_iff`.
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped

universe u

/-! ### Label-Free Structural Readback (`main.tex:606`) and Bijection $\phi_S$ (Definition 1) -/

/-- Fuel-bounded label-free structural readback starting from consumer port `entry` with enclosing
abstraction-fan stack `env` (`main.tex:606`). Follows fan principal ports as abstractions, fan
first auxiliary ports as applications, fan second auxiliary ports as bound variables in `env`,
free-variable nodes as `Term.fvar`, and auxiliary ports of fan-in replicators through their
principal ports. -/
@[expose] def readbackGo {Var : Type u} (N : DeltaNet Var) :
    ℕ → List ℕ → Port → Option (Term Var)
  | 0, _, _ => none
  | fuel + 1, env, entry =>
    let target := N.mate entry
    match N.kind target.1, target.2 with
    | .fvar x, 0 => some (.fvar x)
    | .fan, 0 => (readbackGo N fuel (target.1 :: env) (target.1, 1)).map Term.abs
    | .fan, 1 =>
      match readbackGo N fuel env (target.1, 0), readbackGo N fuel env (target.1, 2) with
      | some m, some n => some (.app m n)
      | _, _ => none
    | .fan, 2 => (env.idxOf? target.1).map Term.bvar
    | .replicator _ _, _ + 1 => readbackGo N fuel env (target.1, 0)
    | _, _ => none

/-- Label-free structural readback from the unique root node of a `DeltaNet` (`main.tex:606`). -/
@[expose] def readback {Var : Type u} (N : DeltaNet Var) : Option (Term Var) :=
  if h : N.rootNodes.card = 1 then
    let r := N.rootNodes.min' (Finset.card_pos.1 (by omega))
    readbackGo N (2 * N.nodes.card + 1) [] (r, 0)
  else
    none

private theorem idxOf?_map_injOn {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} {s : Set α} (hinj : s.InjOn f) :
    ∀ {xs : List α} {a : α}, (∀ x ∈ xs, x ∈ s) → a ∈ s →
      (xs.map f).idxOf? (f a) = xs.idxOf? a
  | [], _, _, _ => rfl
  | x :: tl, a, hxs, ha => by
    have hx : x ∈ s := hxs x List.mem_cons_self
    have htl : ∀ y ∈ tl, y ∈ s := fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)
    by_cases hxa : x = a
    · subst hxa
      simp [List.idxOf?, List.findIdx?_cons]
    · have hfne : f x ≠ f a := fun h ↦ hxa (hinj hx ha h)
      have hih := idxOf?_map_injOn hinj htl ha
      simp only [List.map_cons, List.idxOf?, List.findIdx?_cons, beq_iff_eq, hxa, hfne, ↓reduceIte]
      simpa [List.idxOf?] using congrArg (Option.map Nat.succ) hih

private theorem readbackGo_of_netIso {Var : Type u} {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂) :
    ∀ (fuel : ℕ) (env : List ℕ) (entry : Port),
      (∀ v ∈ env, v ∈ N₁.nodes) → N₁.livePort entry →
      readbackGo N₂ fuel (env.map e.toFun) (e.toFun entry.1, entry.2) =
        readbackGo N₁ fuel env entry
  | 0, _, _, _, _ => rfl
  | fuel + 1, env, entry, henv, hentry => by
    simp only [readbackGo]
    rw [e.map_mate entry hentry]
    have htL : N₁.livePort (N₁.mate entry) := N₁.mate_live entry hentry.1 hentry.2
    dsimp only
    rw [e.map_kind _ htL.1]
    cases hk : N₁.kind (N₁.mate entry).1 with
    | root => rfl
    | fvar x => cases (N₁.mate entry).2 <;> rfl
    | eraser => rfl
    | fan =>
      cases hidx : (N₁.mate entry).2 with
      | zero =>
        have hlive1 : N₁.livePort ((N₁.mate entry).1, 1) := ⟨htL.1, by simp [hk]⟩
        have hih := readbackGo_of_netIso e fuel ((N₁.mate entry).1 :: env) ((N₁.mate entry).1, 1)
          (fun v hv ↦ by
            simp only [List.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact htL.1
            · exact henv v hv') hlive1
        simp only [List.map_cons] at hih
        rw [hih]
        rfl
      | succ k =>
        cases k with
        | zero =>
          have hlive0 : N₁.livePort ((N₁.mate entry).1, 0) := ⟨htL.1, by simp [hk]⟩
          have hlive2 : N₁.livePort ((N₁.mate entry).1, 2) := ⟨htL.1, by simp [hk]⟩
          rw [readbackGo_of_netIso e fuel env _ henv hlive0,
            readbackGo_of_netIso e fuel env _ henv hlive2]
          rfl
        | succ m =>
          cases m with
          | zero =>
            have hinj : (N₁.nodes : Set ℕ).InjOn e.toFun := fun u hu v hv h ↦ e.injOn hu hv h
            rw [idxOf?_map_injOn hinj henv htL.1]
            rfl
          | succ _ => rfl
    | replicator lv ds =>
      cases (N₁.mate entry).2 with
      | zero => rfl
      | succ k =>
        dsimp only
        have hlive0 : N₁.livePort ((N₁.mate entry).1, 0) := ⟨htL.1, by simp [hk]⟩
        exact readbackGo_of_netIso e fuel env _ henv hlive0

/-- Label-free `readback` is invariant under net isomorphism (`main.tex:606`). -/
theorem readback_of_netIso {Var : Type u} {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂) :
    readback N₁ = readback N₂ := by
  have hrc := rootNodes_card_of_netIso e
  have hnc : N₁.nodes.card = N₂.nodes.card :=
    Finset.card_bij (fun v _ ↦ e.toFun v) (fun v hv ↦ e.map_mem v hv)
      (fun u hu v hv h ↦ e.injOn hu hv h)
      (fun w hw ↦ ⟨e.invFun w, e.inv_mem w hw, e.right_inv w hw⟩)
  unfold readback
  by_cases h1 : N₁.rootNodes.card = 1
  · have h2 : N₂.rootNodes.card = 1 := hrc ▸ h1
    simp only [h1, h2, ↓reduceDIte, hnc]
    set r₁ := N₁.rootNodes.min' (Finset.card_pos.1 (by omega))
    set r₂ := N₂.rootNodes.min' (Finset.card_pos.1 (by omega))
    have hr₁_mem : r₁ ∈ N₁.rootNodes := Finset.min'_mem _ _
    have hr₂_mem : r₂ ∈ N₂.rootNodes := Finset.min'_mem _ _
    have he_r₁ : e.toFun r₁ ∈ N₂.rootNodes := by
      simp only [DeltaNet.mem_rootNodes] at hr₁_mem ⊢
      exact ⟨e.map_mem _ hr₁_mem.1, by rw [e.map_kind _ hr₁_mem.1]; exact hr₁_mem.2⟩
    have hr₂_eq : r₂ = e.toFun r₁ := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h2
      have h1' : r₂ = x := by simpa [hx] using hr₂_mem
      have h2' : e.toFun r₁ = x := by simpa [hx] using he_r₁
      exact h1'.trans h2'.symm
    rw [hr₂_eq]
    have hlive : N₁.livePort (r₁, 0) := by
      simp only [DeltaNet.mem_rootNodes] at hr₁_mem
      refine ⟨hr₁_mem.1, ?_⟩
      cases h : N₁.kind r₁ <;> simp
    exact (readbackGo_of_netIso e (2 * N₂.nodes.card + 1) [] (r₁, 0) (fun _ h ↦ by cases h)
      hlive).symm
  · have h2 : N₂.rootNodes.card ≠ 1 := fun h ↦ h1 (hrc.trans h)
    simp [h1, h2]

/-- Label-free readback lifted to $\Delta$-nets modulo net isomorphism. -/
@[expose] def readbackQ {Var : Type u} : DeltaNetQ Var → Option (Term Var) :=
  Quotient.lift readback fun _ _ ⟨e⟩ ↦ readback_of_netIso e

@[simp] theorem readbackQ_toNetQ {Var : Type u} (N : DeltaNet Var) :
    readbackQ (toNetQ N) = readback N := rfl

/-- Syntactic readback depth of a $\lambda$-term, bounding the fuel needed by `readbackGo` on
canonical translations (at most 2 steps per bound variable through a fan-in replicator). -/
@[expose] def termDepth {Var : Type u} : Term Var → ℕ
  | .bvar _ => 2
  | .fvar _ => 1
  | .app M N => max (termDepth M) (termDepth N) + 1
  | .abs body => termDepth body + 1

private theorem termDepth_le_two_nodes_plus_two {Var : Type u} (S : Calculus) (t : Term Var)
    (l : ℕ) (topPort : Port) (nxt : ℕ) :
    termDepth t ≤ (buildFrag S t l topPort nxt).nodes.length + 2 := by
  induction t generalizing l topPort nxt with
  | bvar _ => simp [termDepth, buildFrag_bvar]
  | fvar _ => simp [termDepth, buildFrag_fvar]
  | app M N ihM ihN =>
    have h1 := ihM l (nxt, 0) (nxt + 1)
    have h2 := ihN (l + 1) (nxt, 2) (buildFrag S M l (nxt, 0) (nxt + 1)).next
    simp only [termDepth, buildFrag_app, List.length_cons, List.length_append]
    omega
  | abs body ihB =>
    have h1 := ihB l (nxt, 1) (nxt + 1)
    rw [buildFrag_abs]
    dsimp only
    simp only [termDepth]
    cases (splitBVars (buildFrag S body l (nxt, 1) (nxt + 1)).bvars).1 with
    | nil => dsimp only; simp only [List.length_cons]; omega
    | cons hd tl =>
      cases tl with
      | nil =>
        dsimp only
        rcases hd with ⟨p₀, l₀⟩
        split_ifs <;> simp only [List.length_cons] <;> omega
      | cons _ _ => dsimp only; simp only [List.length_cons]; omega

private theorem idxOf?_eq_some_of_getElem?_eq_some {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {i : ℕ} {a : α}, xs.Nodup → xs[i]? = some a → xs.idxOf? a = some i
  | [], _, _, _, h => by simp at h
  | x :: tl, 0, a, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [List.idxOf?, List.findIdx?_cons]
  | x :: tl, i + 1, a, hnd, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [List.nodup_cons] at hnd
    have ha_mem : a ∈ tl := List.mem_of_getElem? h
    have hxa : x ≠ a := fun heq ↦ hnd.1 (heq ▸ ha_mem)
    have hih := idxOf?_eq_some_of_getElem?_eq_some hnd.2 h
    simp only [List.idxOf?, List.findIdx?_cons, beq_iff_eq, hxa, ↓reduceIte]
    simpa [List.idxOf?] using congrArg (Option.map Nat.succ) hih

/-- Label-free `readback` recovers the exact $\lambda$-term from `translateTerm S t`
(`main.tex:461, 606`). -/
theorem readback_translateTerm {Var : Type u} [HasFresh Var] (S : Calculus)
    (t : LambdaTerm S Var) :
    readback (translateTerm S t) = some t.term := by
  have hroot := rootNodes_translateTerm S t
  have hti := translateTerm_invariants S t
  have hinv := buildFrag_inv S t.term 0 (0, 0) 1 (by dsimp; omega)
  set N := translateTerm S t
  set res := buildFrag S t.term 0 (0, 0) 1
  have hcard1 : N.rootNodes.card = 1 := by simp [hroot]
  have hmin : N.rootNodes.min' (Finset.card_pos.1 (by omega)) = 0 := by simp [hroot]
  unfold readback
  simp only [hcard1, ↓reduceDIte]
  rw [hmin]
  -- Stronger depth-fuel version of `readbackGo_buildFrag`:
  have hgo : ∀ (u : Term Var) (l : ℕ) (tp : Port) (nxt : ℕ) (env : List ℕ) (fuel : ℕ),
      tp.1 < nxt →
      (∀ p ∈ (buildFrag S u l tp nxt).nodes, N.kind p.1 = p.2) →
      (∀ e ∈ (buildFrag S u l tp nxt).wires, N.mate e.1 = e.2 ∧ N.mate e.2 = e.1) →
      env.Nodup →
      (∀ v ∈ env, v < nxt) →
      (∀ e ∈ (buildFrag S u l tp nxt).bvars,
        ∃ v, env[e.1]? = some v ∧
          (N.mate e.2.1 = (v, 2) ∧ N.kind v = .fan ∨
           ∃ r lv ds idx, N.mate e.2.1 = (r, idx + 1) ∧ N.kind r = .replicator lv ds ∧
             N.mate (r, 0) = (v, 2) ∧ N.kind v = .fan)) →
      termDepth u ≤ fuel →
      readbackGo N fuel env tp = some u := by
    intro u
    induction u with
    | bvar i =>
      intro l tp nxt env fuel _ _ _ hnd _ hbv hfuel
      obtain ⟨v, hget, hconn⟩ := hbv (i, tp, l) (by simp [buildFrag_bvar])
      have hidx : env.idxOf? v = some i := idxOf?_eq_some_of_getElem?_eq_some hnd hget
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by simp [termDepth] at hfuel; omega⟩
      rcases hconn with ⟨hm, hkf⟩ | ⟨r, lv, ds, idx, hm1, hkr, hm2, hkf⟩
      · simp [readbackGo, hm, hkf, hidx]
      · simp [readbackGo, hm1, hkr, hm2, hkf, hidx]
    | fvar x =>
      intro l tp nxt env fuel _ hnodes hwires _ _ _ hfuel
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp [termDepth] at hfuel; omega⟩
      have hkx : N.kind nxt = .fvar x := hnodes (nxt, .fvar x) (by simp [buildFrag_fvar])
      have hmx : N.mate tp = (nxt, 0) := (hwires (tp, (nxt, 0)) (by simp [buildFrag_fvar])).1
      simp [readbackGo, hmx, hkx]
    | app M Nterm ihM ihN =>
      intro l tp nxt env fuel htp hnodes hwires hnd henv hbv hfuel
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp [termDepth] at hfuel; omega⟩
      have hM_inv := buildFrag_inv S M l (nxt, 0) (nxt + 1) (by dsimp; omega)
      have hka : N.kind nxt = .fan := hnodes (nxt, .fan) (by simp [buildFrag_app])
      have hma : N.mate tp = (nxt, 1) := (hwires (tp, (nxt, 1)) (by simp [buildFrag_app])).1
      have hM := ihM l (nxt, 0) (nxt + 1) env f' (by dsimp; omega)
        (fun p hp ↦ hnodes p (by simp [buildFrag_app, hp]))
        (fun e he ↦ hwires e (by simp [buildFrag_app, he]))
        hnd (fun v hv ↦ by have := henv v hv; omega)
        (fun e he ↦ hbv e (by simp [buildFrag_app, he]))
        (by simp [termDepth] at hfuel; omega)
      have hN := ihN (l + 1) (nxt, 2) (buildFrag S M l (nxt, 0) (nxt + 1)).next env f'
        (by have := hM_inv.next_le; dsimp; omega)
        (fun p hp ↦ hnodes p (by simp [buildFrag_app, hp]))
        (fun e he ↦ hwires e (by simp [buildFrag_app, he]))
        hnd (fun v hv ↦ by have := henv v hv; have := hM_inv.next_le; omega)
        (fun e he ↦ hbv e (by simp [buildFrag_app, he]))
        (by simp [termDepth] at hfuel; omega)
      simp [readbackGo, hma, hka, hM, hN]
    | abs body ihB =>
      intro l tp nxt env fuel htp hnodes hwires hnd henv hbv hfuel
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp [termDepth] at hfuel; omega⟩
      set rB := buildFrag S body l (nxt, 1) (nxt + 1)
      set b0 := (splitBVars rB.bvars).1
      set outer := (splitBVars rB.bvars).2
      have hnd' : (nxt :: env).Nodup := List.nodup_cons.2
        ⟨fun h ↦ by have := henv nxt h; omega, hnd⟩
      have henv' : ∀ v ∈ nxt :: env, v < nxt + 1 := by
        intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hv'
        · omega
        · have := henv v hv'; omega
      have hcore :
          N.kind nxt = .fan ∧
          N.mate tp = (nxt, 0) ∧
          (∀ p ∈ rB.nodes, N.kind p.1 = p.2) ∧
          (∀ e ∈ rB.wires, N.mate e.1 = e.2 ∧ N.mate e.2 = e.1) ∧
          (∀ p l₀, (p, l₀) ∈ b0 →
            N.mate p = (nxt, 2) ∨
            ∃ r lv ds idx, N.mate p = (r, idx + 1) ∧ N.kind r = .replicator lv ds ∧
              N.mate (r, 0) = (nxt, 2)) := by
        rw [buildFrag_abs] at hnodes hwires
        dsimp only at hnodes hwires
        cases hb0 : (splitBVars rB.bvars).1 with
        | nil =>
          rw [hb0] at hnodes hwires; dsimp only at hnodes hwires
          refine ⟨hnodes _ List.mem_cons_self, (hwires _ List.mem_cons_self).1,
            fun p hp ↦ hnodes p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)),
            fun e he ↦ hwires e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)),
            fun _ _ h ↦ by change _ ∈ (splitBVars rB.bvars).1 at h; rw [hb0] at h; cases h⟩
        | cons hd tl =>
          cases tl with
          | nil =>
            rw [hb0] at hnodes hwires; dsimp only at hnodes hwires
            rcases hd with ⟨p₀, l₀⟩
            split_ifs at hnodes hwires with hwire
            · refine ⟨hnodes _ List.mem_cons_self, (hwires _ List.mem_cons_self).1,
                fun p hp ↦ hnodes p (List.mem_cons_of_mem _ hp),
                fun e he ↦ hwires e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)),
                fun p lp hp ↦ by
                  change (p, lp) ∈ (splitBVars rB.bvars).1 at hp
                  rw [hb0] at hp
                  simp only [List.mem_singleton, Prod.mk.injEq] at hp
                  rcases hp with ⟨rfl, rfl⟩
                  exact Or.inl (hwires _ (List.mem_cons_of_mem _ List.mem_cons_self)).2⟩
            · refine ⟨hnodes _ List.mem_cons_self, (hwires _ List.mem_cons_self).1,
                fun p hp ↦ hnodes p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)),
                fun e he ↦ hwires e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ he))),
                fun p lp hp ↦ by
                  change (p, lp) ∈ (splitBVars rB.bvars).1 at hp
                  rw [hb0] at hp
                  simp only [List.mem_singleton, Prod.mk.injEq] at hp
                  rcases hp with ⟨rfl, rfl⟩
                  exact Or.inr ⟨rB.next, l + 1, [(lp : ℤ) - ((l + 1 : ℕ) : ℤ)], 0,
                    (hwires _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      List.mem_cons_self))).2,
                    hnodes _ (List.mem_cons_of_mem _ List.mem_cons_self),
                    (hwires _ (List.mem_cons_of_mem _ List.mem_cons_self)).2⟩⟩
          | cons hd₂ tl₂ =>
            rw [hb0] at hnodes hwires; dsimp only at hnodes hwires
            have hrep_mem : ∀ (bs : List (Port × ℕ)) (st : ℕ) (p : Port) (lp : ℕ),
                (p, lp) ∈ bs → ∃ idx, ((rB.next, st + idx + 1), p) ∈ repAuxWires rB.next bs st := by
              intro bs
              induction bs with
              | nil => intro _ _ _ h; cases h
              | cons a rest ih =>
                rcases a with ⟨pa, la⟩
                intro st p lp hm
                simp only [List.mem_cons, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩ | hrest
                · exact ⟨0, by simp⟩
                · obtain ⟨j, hj⟩ := ih (st + 1) p lp hrest
                  exact ⟨j + 1, by
                    simp only [repAuxWires_cons, List.mem_cons]
                    right
                    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj⟩
            refine ⟨hnodes _ List.mem_cons_self, (hwires _ List.mem_cons_self).1,
              fun p hp ↦ hnodes p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)),
              fun e he ↦ hwires e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_right _ he))),
              fun p lp hp ↦ by
                change (p, lp) ∈ (splitBVars rB.bvars).1 at hp
                rw [hb0] at hp
                obtain ⟨idx, hidx⟩ := hrep_mem (hd :: hd₂ :: tl₂) 0 p lp hp
                have hidx' : ((rB.next, idx + 1), p) ∈ repAuxWires rB.next (hd :: hd₂ :: tl₂) 0 :=
                by
                  simpa using hidx
                exact Or.inr ⟨rB.next, l + 1, _, idx,
                  (hwires _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ hidx')))).2,
                  hnodes _ (List.mem_cons_of_mem _ List.mem_cons_self),
                  (hwires _ (List.mem_cons_of_mem _ List.mem_cons_self)).2⟩⟩
      obtain ⟨hka, hma, hnodesB, hwiresB, hb0_conn⟩ := hcore
      have hbvB : ∀ e ∈ rB.bvars, ∃ v, (nxt :: env)[e.1]? = some v ∧
          (N.mate e.2.1 = (v, 2) ∧ N.kind v = .fan ∨
           ∃ r lv ds idx, N.mate e.2.1 = (r, idx + 1) ∧ N.kind r = .replicator lv ds ∧
             N.mate (r, 0) = (v, 2) ∧ N.kind v = .fan) := by
        rintro ⟨i, p, li⟩ he
        cases i with
        | zero =>
          refine ⟨nxt, rfl, ?_⟩
          rcases hb0_conn p li (splitBVars_mem_fst.2 he) with hm | ⟨r, lv, ds, idx, h1, h2, h3⟩
          · exact Or.inl ⟨hm, hka⟩
          · exact Or.inr ⟨r, lv, ds, idx, h1, h2, h3, hka⟩
        | succ k =>
          have houter_mem : (k, p, li) ∈ (buildFrag S (.abs body) l tp nxt).bvars := by
            rw [buildFrag_abs]
            dsimp only
            have ho : (k, p, li) ∈ (splitBVars rB.bvars).2 := splitBVars_mem_snd.2 he
            cases (splitBVars (buildFrag S body l (nxt, 1) (nxt + 1)).bvars).1 with
            | nil => exact ho
            | cons hd tl =>
              cases tl with
              | nil => dsimp only; rcases hd with ⟨_, l₀⟩; split_ifs <;> exact ho
              | cons _ _ => exact ho
          exact hbv (k, p, li) houter_mem
      have hih := ihB l (nxt, 1) (nxt + 1) (nxt :: env) f'
        (by dsimp; omega) hnodesB hwiresB hnd' henv' hbvB (by simp [termDepth] at hfuel; omega)
      simp [readbackGo, hma, hka, hih]
  have hcard_eq : N.nodes.card = res.nodes.length + 1 := by
    change (((0, AgentKind.root) :: res.nodes).map Prod.fst).toFinset.card = res.nodes.length + 1
    rw [List.toFinset_card_of_nodup hti.2.2.2]
    simp
  have hdepth : termDepth t.term ≤ res.nodes.length + 2 :=
    termDepth_le_two_nodes_plus_two S t.term 0 (0, 0) 1
  refine hgo t.term 0 (0, 0) 1 [] (2 * N.nodes.card + 1) (by dsimp; omega) ?_ ?_ List.nodup_nil
    (fun _ h ↦ by cases h) (fun e he ↦ by rw [hti.1] at he; cases he) (by omega)
  · intro p hp
    have hmem : p ∈ (0, AgentKind.root) :: res.nodes := List.mem_cons_of_mem _ hp
    change (match ((0, AgentKind.root) :: res.nodes).find? (fun q ↦ q.1 = p.1) with
      | some (_, k) => k | none => .root) = p.2
    rw [find?_eq_some_of_mem_nodup hti.2.2.2 hmem]
  · intro e he
    exact ⟨listWiring_left res.wires hti.2.1 he, listWiring_right res.wires hti.2.1 he⟩

@[simp] theorem readbackQ_phiQ {Var : Type u} [HasFresh Var] (S : Calculus)
    (t : LambdaTerm S Var) :
    readbackQ (phiQ S t) = some t.term :=
  readback_translateTerm S t

/-- $\phi_S : \Lambda_S \to \Delta_S^c$ is injective up to net isomorphism
(Definition 1, `main.tex:461`). -/
theorem phiQ_injective {Var : Type u} [HasFresh Var] (S : Calculus) :
    Function.Injective (phiQ S (Var := Var)) := by
  intro t₁ t₂ h
  have hr := congrArg readbackQ h
  simp only [readbackQ_phiQ, Option.some.injEq] at hr
  exact LambdaTerm.ext hr

/-! ### Definition 1: Canonical Nets $\Delta_S^c$, Proper Core Nets $\Delta_S^p$, and Bijection -/

/-- Canonical $\Delta S$-nets $\Delta_S^c = \{\phi_S(t) \mid t \in \Lambda_S\}$
(Definition 1, `main.tex:463`). -/
@[expose] def CanonicalNet {Var : Type u} [HasFresh Var] (S : Calculus) (q : DeltaNetQ Var) :
    Prop :=
  ∃ t : LambdaTerm S Var, q = phiQ S t

/-- Proper $\Delta S$-nets reachable under core interactions:
$\{ q \mid \exists q_0 \in \Delta_S^c,\ q_0 \stackrel{\Delta^*}{\to} q \}$
(Definition 1, `main.tex:464`). -/
@[expose] def ProperCoreNet {Var : Type u} [HasFresh Var] (S : Calculus) (q : DeltaNetQ Var) :
    Prop :=
  ∃ q₀, CanonicalNet S q₀ ∧ Relation.ReflTransGen (CoreStepQ S) q₀ q

/-- Bijection $\phi_S : \Lambda_S \xrightarrow{\sim} \Delta_S^c$ (Definition 1, `main.tex:461`). -/
noncomputable def phiEquiv {Var : Type u} [HasFresh Var] (S : Calculus) :
    LambdaTerm S Var ≃ { q : DeltaNetQ Var // CanonicalNet S q } :=
  Equiv.ofBijective (fun t ↦ ⟨phiQ S t, ⟨t, rfl⟩⟩)
    ⟨fun _ _ h ↦ phiQ_injective S (Subtype.ext_iff.1 h),
     fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht.symm⟩⟩

/-- Inverse bijection $\phi_S^{-1} : \Delta_S^c \to \Lambda_S$ (Definition 1, `main.tex:461`). -/
noncomputable def phiInv {Var : Type u} [HasFresh Var] (S : Calculus) :
    { q : DeltaNetQ Var // CanonicalNet S q } → LambdaTerm S Var :=
  (phiEquiv S).symm

@[simp] theorem phiInv_phiEquiv {Var : Type u} [HasFresh Var] (S : Calculus)
    (t : LambdaTerm S Var) :
    phiInv S (phiEquiv S t) = t :=
  (phiEquiv S).symm_apply_apply t

@[simp] theorem phiEquiv_phiInv {Var : Type u} [HasFresh Var] (S : Calculus)
    (q : { q : DeltaNetQ Var // CanonicalNet S q }) :
    phiEquiv S (phiInv S q) = q :=
  (phiEquiv S).apply_symm_apply q

/-- Applying `phiQ S` to `phiInv S q` recovers `q.1`. -/
@[simp] theorem phiQ_phiInv {Var : Type u} [HasFresh Var] (S : Calculus)
    (q : { q : DeltaNetQ Var // CanonicalNet S q }) :
    phiQ S (phiInv S q) = q.1 :=
  congrArg Subtype.val (phiEquiv_phiInv S q)

/-- The underlying term of `phiInv S q` agrees with label-free `readbackQ q.1`. -/
theorem readbackQ_eq_some_phiInv {Var : Type u} [HasFresh Var] (S : Calculus)
    (q : { q : DeltaNetQ Var // CanonicalNet S q }) :
    readbackQ q.1 = some (phiInv S q).term := by
  have h := congrArg Subtype.val (phiEquiv_phiInv S q)
  change phiQ S (phiInv S q) = q.1 at h
  rw [← h, readbackQ_phiQ]

/-- $\Delta_S^c \subseteq \Delta_S$ (Definition 1). -/
theorem canonical_imp_inSystemQ {Var : Type u} [HasFresh Var] {S : Calculus} {q : DeltaNetQ Var}
    (h : CanonicalNet S q) : InSystemQ S q := by
  obtain ⟨t, rfl⟩ := h
  exact inSystem_translateTerm S t

/-- $\Delta_S^c \subseteq \Delta_S^p$ (Definition 1, `main.tex:467`). -/
theorem canonical_imp_properCore {Var : Type u} [HasFresh Var] {S : Calculus} {q : DeltaNetQ Var}
    (h : CanonicalNet S q) : ProperCoreNet S q :=
  ⟨q, h, Relation.ReflTransGen.refl⟩

/-- $\Delta_S^p \subseteq \Delta_S$ (Definition 1, `main.tex:467`). -/
theorem properCore_imp_inSystemQ {Var : Type u} [HasFresh Var] {S : Calculus} {q : DeltaNetQ Var}
    (h : ProperCoreNet S q) : InSystemQ S q := by
  obtain ⟨q₀, hc, hsteps⟩ := h
  induction hsteps with
  | refl => exact canonical_imp_inSystemQ hc
  | tail _ hstep _ => exact inSystemQ_of_coreStepQ hstep

/-- Every proper core $\Delta S$-net has exactly one root node. -/
theorem rootNodes_card_of_properCore {Var : Type u} [HasFresh Var] {S : Calculus}
    {N : DeltaNet Var}
    (h : ProperCoreNet S (toNetQ N)) : N.rootNodes.card = 1 := by
  obtain ⟨q₀, ⟨t, rfl⟩, hsteps⟩ := h
  have hinv : ∀ q₁ q₂ : DeltaNetQ Var, Relation.ReflTransGen (CoreStepQ S) q₁ q₂ →
      (∀ N₁, q₁ = toNetQ N₁ → N₁.rootNodes.card = 1) →
      ∀ N₂, q₂ = toNetQ N₂ → N₂.rootNodes.card = 1 := by
    intro q₁ q₂ hs
    induction hs with
    | refl => intro h1 N₂ h2; exact h1 N₂ h2
    | tail _ hstep ih =>
      intro h1 N₂ h2
      obtain ⟨M₁, M₂, hq1, hq2, hcs⟩ := hstep
      have hm1 := ih h1 M₁ hq1
      have hm2 : M₂.rootNodes.card = 1 := by rw [rootNodes_of_coreStep hcs]; exact hm1
      obtain ⟨e⟩ := toNetQ_eq_iff.1 (hq2.symm.trans h2)
      rw [← rootNodes_card_of_netIso e]; exact hm2
  refine hinv (phiQ S t) (toNetQ N) hsteps ?_ N rfl
  intro N₁ h1
  obtain ⟨e⟩ := toNetQ_eq_iff.1 h1
  rw [← rootNodes_card_of_netIso e, rootNodes_translateTerm]
  simp

/-- Strict inclusion $\Delta_S^p \subsetneq \Delta_S$ (Definition 1, `main.tex:467`): the empty net
belongs to $\Delta_S$ but is not proper because it lacks a root node. -/
theorem exists_inSystemQ_not_properCore {Var : Type u} [HasFresh Var] (S : Calculus) :
    ∃ q : DeltaNetQ Var, InSystemQ S q ∧ ¬ ProperCoreNet S q := by
  refine ⟨toNetQ (emptyNet Var), inSystem_emptyNet S, ?_⟩
  intro hp
  have h := rootNodes_card_of_properCore hp
  have h0 : (emptyNet Var).rootNodes = ∅ := rfl
  rw [h0] at h
  exact Nat.zero_ne_one h


/-! ### Exact Active-Pair / $\beta$-Redex Correspondence on Canonical Nets -/

private theorem exists_agent_principal_wire_iff {Var : Type u} (S : Calculus)
    {N : DeltaNet Var} :
    ∀ (u : Term Var) (l : ℕ) (tp : Port) (nxt : ℕ),
      tp.1 < nxt →
      (∀ p ∈ (buildFrag S u l tp nxt).nodes, N.kind p.1 = p.2) →
      ((∃ e ∈ (buildFrag S u l tp nxt).wires,
        e.1.2 = 0 ∧ e.2.2 = 0 ∧
        (N.kind e.1.1).isAgent = true ∧ (N.kind e.2.1).isAgent = true) ↔
       hasRedex u = true ∨ (tp.2 = 0 ∧ (N.kind tp.1).isAgent = true ∧ ∃ body, u = .abs body))
  | .bvar _, _, _, _, _, _ => by simp [buildFrag_bvar]
  | .fvar x, _, tp, nxt, _, hnodes => by
    have hk : N.kind nxt = .fvar x := hnodes (nxt, .fvar x) (by simp [buildFrag_fvar])
    simp [buildFrag_fvar, hk]
  | .app M Nterm, l, tp, nxt, htp, hnodes => by
    have hM_inv := buildFrag_inv S M l (nxt, 0) (nxt + 1) (by dsimp; omega)
    have hka : N.kind nxt = .fan := hnodes (nxt, .fan) (by simp [buildFrag_app])
    have ihM := exists_agent_principal_wire_iff S M l (nxt, 0) (nxt + 1) (by dsimp; omega)
      (fun p hp ↦ hnodes p (by simp [buildFrag_app, hp]))
    have ihN := exists_agent_principal_wire_iff S Nterm (l + 1) (nxt, 2)
      (buildFrag S M l (nxt, 0) (nxt + 1)).next (by have := hM_inv.next_le; dsimp; omega)
      (fun p hp ↦ hnodes p (by simp [buildFrag_app, hp]))
    have hM_simp : (∃ e ∈ (buildFrag S M l (nxt, 0) (nxt + 1)).wires,
        e.1.2 = 0 ∧ e.2.2 = 0 ∧
        (N.kind e.1.1).isAgent = true ∧ (N.kind e.2.1).isAgent = true) ↔
        hasRedex M = true ∨ ∃ body, M = .abs body := by
      simpa [hka] using ihM
    have hN_simp : (∃ e ∈ (buildFrag S Nterm (l + 1) (nxt, 2)
        (buildFrag S M l (nxt, 0) (nxt + 1)).next).wires,
        e.1.2 = 0 ∧ e.2.2 = 0 ∧
        (N.kind e.1.1).isAgent = true ∧ (N.kind e.2.1).isAgent = true) ↔
        hasRedex Nterm = true := by
      simpa using ihN
    have hr_app : hasRedex (Term.app M Nterm) = true ↔
        (hasRedex M = true ∨ ∃ body, M = .abs body) ∨ hasRedex Nterm = true := by
      cases M <;> simp
    simp [buildFrag_app, or_and_right, exists_or, hM_simp, hN_simp, hr_app]
  | .abs body, l, tp, nxt, htp, hnodes => by
    set rB := buildFrag S body l (nxt, 1) (nxt + 1)
    have hka : N.kind nxt = .fan := by
      rw [buildFrag_abs] at hnodes; dsimp only at hnodes
      cases hsplit : (splitBVars rB.bvars).1 with
      | nil => rw [hsplit] at hnodes; exact hnodes _ List.mem_cons_self
      | cons hd tl =>
        cases tl with
        | nil =>
          rw [hsplit] at hnodes; dsimp only at hnodes
          rcases hd with ⟨_, l₀⟩; split_ifs at hnodes <;> exact hnodes _ List.mem_cons_self
        | cons _ _ => rw [hsplit] at hnodes; exact hnodes _ List.mem_cons_self
    have hnodesB : ∀ p ∈ rB.nodes, N.kind p.1 = p.2 := by
      intro p hp
      rw [buildFrag_abs] at hnodes; dsimp only at hnodes
      cases hsplit : (splitBVars rB.bvars).1 with
      | nil =>
        rw [hsplit] at hnodes
        exact hnodes p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
      | cons hd tl =>
        cases tl with
        | nil =>
          rw [hsplit] at hnodes; dsimp only at hnodes
          rcases hd with ⟨_, l₀⟩
          split_ifs at hnodes
          · exact hnodes p (List.mem_cons_of_mem _ hp)
          · exact hnodes p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
        | cons _ _ =>
          rw [hsplit] at hnodes; exact hnodes p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    have ihB := exists_agent_principal_wire_iff S body l (nxt, 1) (nxt + 1) (by dsimp; omega)
      hnodesB
    have hB_simp : (∃ e ∈ rB.wires, e.1.2 = 0 ∧ e.2.2 = 0 ∧
        (N.kind e.1.1).isAgent = true ∧ (N.kind e.2.1).isAgent = true) ↔
        hasRedex body = true := by
      simpa using ihB
    have hrep_none : ∀ (r : ℕ) (bs : List (Port × ℕ)) (st : ℕ),
        ∀ e ∈ repAuxWires r bs st, e.1.2 ≠ 0 := by
      intro r bs
      induction bs with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro st e he
        rcases hd with ⟨p, lp⟩
        simp only [repAuxWires_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · simp
        · exact ih (st + 1) e he'
    have hwires_iff : (∃ e ∈ (buildFrag S (.abs body) l tp nxt).wires,
        e.1.2 = 0 ∧ e.2.2 = 0 ∧
        (N.kind e.1.1).isAgent = true ∧ (N.kind e.2.1).isAgent = true) ↔
        (tp.2 = 0 ∧ (N.kind tp.1).isAgent = true) ∨
        (∃ e ∈ rB.wires, e.1.2 = 0 ∧ e.2.2 = 0 ∧
          (N.kind e.1.1).isAgent = true ∧ (N.kind e.2.1).isAgent = true) := by
      rw [buildFrag_abs]; dsimp only
      cases (splitBVars (buildFrag S body l (nxt, 1) (nxt + 1)).bvars).1 with
      | nil =>
        dsimp only
        simp [rB, hka, or_and_right, exists_or]
      | cons hd tl =>
        cases tl with
        | nil =>
          dsimp only
          rcases hd with ⟨p₀, l₀⟩
          split_ifs <;> simp [rB, hka, or_and_right, exists_or]
        | cons hd₂ tl₂ =>
          dsimp only
          constructor
          · rintro ⟨e, he, h1, h2, ha1, ha2⟩
            simp only [List.mem_cons, List.mem_append] at he
            rcases he with rfl | rfl | heR | heB
            · exact Or.inl ⟨h1, ha1⟩
            · simp at h1
            · exact absurd h1 (hrep_none rB.next _ 0 e heR)
            · exact Or.inr ⟨e, heB, h1, h2, ha1, ha2⟩
          · rintro (⟨h1, ha1⟩ | ⟨e, heB, h1, h2, ha1, ha2⟩)
            · exact ⟨(tp, (nxt, 0)), List.mem_cons_self, h1, rfl, ha1, by simp [hka]⟩
            · exact ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
                heB)), h1, h2, ha1, ha2⟩
    rw [hwires_iff, hB_simp]
    simp only [hasRedex_abs, Term.abs.injEq, exists_eq', and_true, or_comm]

/-- Every active pair in a canonical net `translateTerm S t` is a fan–fan active pair. -/
theorem activePair_translateTerm_is_fan_fan {Var : Type u} [HasFresh Var] (S : Calculus)
    (t : LambdaTerm S Var) {a b : ℕ} (hap : IsActivePair (translateTerm S t) a b) :
    (translateTerm S t).kind a = .fan ∧ (translateTerm S t).kind b = .fan := by
  set N := translateTerm S t
  set res := buildFrag S t.term 0 (0, 0) 1
  have hti := translateTerm_invariants S t
  have hnodes : ∀ p ∈ res.nodes, N.kind p.1 = p.2 := fun p hp ↦ by
    have hmem : p ∈ (0, AgentKind.root) :: res.nodes := List.mem_cons_of_mem _ hp
    change (match ((0, AgentKind.root) :: res.nodes).find? (fun q ↦ q.1 = p.1) with
      | some (_, k) => k | none => .root) = p.2
    rw [find?_eq_some_of_mem_nodup hti.2.2.2 hmem]
  have hrep_none : ∀ (r : ℕ) (bs : List (Port × ℕ)) (st : ℕ),
      ∀ e ∈ repAuxWires r bs st, e.1.2 ≠ 0 := by
    intro r bs
    induction bs with
    | nil => intro _ _ h; cases h
    | cons hd tl ih =>
      intro st e he
      rcases hd with ⟨p, lp⟩
      simp only [repAuxWires_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · simp
      · exact ih (st + 1) e he'
  have hwire_fan : ∀ (u : Term Var) (l : ℕ) (tp : Port) (nxt : ℕ),
      (∀ p ∈ (buildFrag S u l tp nxt).nodes, N.kind p.1 = p.2) →
      (tp.2 = 0 ∧ (N.kind tp.1).isAgent = true → N.kind tp.1 = .fan) →
      ∀ e ∈ (buildFrag S u l tp nxt).wires,
        e.1.2 = 0 → e.2.2 = 0 →
        (N.kind e.1.1).isAgent = true → (N.kind e.2.1).isAgent = true →
        N.kind e.1.1 = .fan ∧ N.kind e.2.1 = .fan := by
    intro u
    induction u with
    | bvar _ => intro _ _ _ _ _ _ h; cases h
    | fvar x =>
      intro _ tp nxt hn _ e he _ _ _ ha2
      simp only [buildFrag_fvar, List.mem_singleton] at he; subst he
      have hk := hn (nxt, .fvar x) (by simp [buildFrag_fvar])
      simp [hk] at ha2
    | app M Nterm ihM ihN =>
      intro l tp nxt hn _ e he h1 h2 ha1 ha2
      have hka : N.kind nxt = .fan := hn (nxt, .fan) (by simp [buildFrag_app])
      simp only [buildFrag_app, List.mem_cons, List.mem_append] at he
      rcases he with rfl | heM | heN
      · simp at h2
      · exact ihM l (nxt, 0) (nxt + 1) (fun p hp ↦ hn p (by simp [buildFrag_app, hp]))
          (fun _ ↦ hka) e heM h1 h2 ha1 ha2
      · exact ihN (l + 1) (nxt, 2) (buildFrag S M l (nxt, 0) (nxt + 1)).next
          (fun p hp ↦ hn p (by simp [buildFrag_app, hp])) (fun h ↦ by simp at h) e heN h1 h2 ha1 ha2
    | abs body ihB =>
      intro l tp nxt hn htp e he h1 h2 ha1 ha2
      set rB := buildFrag S body l (nxt, 1) (nxt + 1)
      have hka : N.kind nxt = .fan := by
        rw [buildFrag_abs] at hn; dsimp only at hn
        cases hsplit : (splitBVars rB.bvars).1 with
        | nil => rw [hsplit] at hn; exact hn _ List.mem_cons_self
        | cons hd tl =>
          cases tl with
          | nil =>
            rw [hsplit] at hn; dsimp only at hn
            rcases hd with ⟨_, l₀⟩; split_ifs at hn <;> exact hn _ List.mem_cons_self
          | cons _ _ => rw [hsplit] at hn; exact hn _ List.mem_cons_self
      have hnodesB : ∀ p ∈ rB.nodes, N.kind p.1 = p.2 := by
        intro p hp
        rw [buildFrag_abs] at hn; dsimp only at hn
        cases hsplit : (splitBVars rB.bvars).1 with
        | nil => rw [hsplit] at hn; exact hn p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
        | cons hd tl =>
          cases tl with
          | nil =>
            rw [hsplit] at hn; dsimp only at hn
            rcases hd with ⟨_, l₀⟩
            split_ifs at hn
            · exact hn p (List.mem_cons_of_mem _ hp)
            · exact hn p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
          | cons _ _ =>
            rw [hsplit] at hn; exact hn p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
      have he_cases : e = (tp, (nxt, 0)) ∨ e ∈ rB.wires := by
        rw [buildFrag_abs] at he; dsimp only at he
        cases hsplit : (splitBVars rB.bvars).1 with
        | nil =>
          rw [hsplit] at he; dsimp only at he
          simp only [List.mem_cons] at he
          rcases he with rfl | rfl | heB
          · exact Or.inl rfl
          · simp at h1
          · exact Or.inr heB
        | cons hd tl =>
          cases tl with
          | nil =>
            rw [hsplit] at he; dsimp only at he
            rcases hd with ⟨_, l₀⟩
            split_ifs at he <;> simp only [List.mem_cons] at he
            · rcases he with rfl | rfl | heB
              · exact Or.inl rfl
              · simp at h1
              · exact Or.inr heB
            · rcases he with rfl | rfl | rfl | heB
              · exact Or.inl rfl
              · simp at h1
              · simp at h1
              · exact Or.inr heB
          | cons hd₂ tl₂ =>
            rw [hsplit] at he; dsimp only at he
            simp only [List.mem_cons, List.mem_append] at he
            rcases he with rfl | rfl | heR | heB
            · exact Or.inl rfl
            · simp at h1
            · exact absurd h1 (hrep_none rB.next _ 0 e heR)
            · exact Or.inr heB
      rcases he_cases with rfl | heB
      · exact ⟨htp ⟨h1, ha1⟩, hka⟩
      · exact ihB l (nxt, 1) (nxt + 1) hnodesB (fun h ↦ by simp at h) e heB h1 h2 ha1 ha2
  have hk0 : N.kind 0 = .root := by simp [N, translateTerm_kind, List.find?]
  have haL : N.livePort (a, 0) := ⟨hap.1, by cases N.kind a <;> simp⟩
  have hpMem : (a, 0) ∈ pairPorts res.wires :=
    (hti.2.2.1 (a, 0)).2 ⟨List.mem_toFinset.1 haL.1, haL.2⟩
  rcases mem_pairPorts_iff.1 hpMem with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hqb : q = (b, 0) := (listWiring_left res.wires hti.2.1 hq).symm.trans hap.2.2.2.2.2
    subst hqb
    exact hwire_fan t.term 0 (0, 0) 1 hnodes (fun h ↦ by simp [hk0] at h)
      ((a, 0), (b, 0)) hq rfl rfl hap.2.2.2.1 hap.2.2.2.2.1
  · have hqb : q = (b, 0) := (listWiring_right res.wires hti.2.1 hq).symm.trans hap.2.2.2.2.2
    subst hqb
    have h := hwire_fan t.term 0 (0, 0) 1 hnodes (fun h ↦ by simp [hk0] at h)
      ((b, 0), (a, 0)) hq rfl rfl hap.2.2.2.2.1 hap.2.2.2.1
    exact ⟨h.2, h.1⟩

/-- Exact correspondence between active pairs in $\phi_S(t)$ and syntactic $\beta$-redexes
in $t$. -/
theorem activePair_translateTerm_iff_hasRedex {Var : Type u} [HasFresh Var] (S : Calculus)
    (t : LambdaTerm S Var) :
    (∃ a b, IsActivePair (translateTerm S t) a b) ↔ hasRedex t.term = true := by
  set N := translateTerm S t
  set res := buildFrag S t.term 0 (0, 0) 1
  have hti := translateTerm_invariants S t
  have hnodes : ∀ p ∈ res.nodes, N.kind p.1 = p.2 := fun p hp ↦ by
    have hmem : p ∈ (0, AgentKind.root) :: res.nodes := List.mem_cons_of_mem _ hp
    change (match ((0, AgentKind.root) :: res.nodes).find? (fun q ↦ q.1 = p.1) with
      | some (_, k) => k | none => .root) = p.2
    rw [find?_eq_some_of_mem_nodup hti.2.2.2 hmem]
  have hk0 : N.kind 0 = .root := by simp [N, translateTerm_kind, List.find?]
  have hw_iff := exists_agent_principal_wire_iff S t.term 0 (0, 0) 1 (by dsimp; omega) hnodes
  simp only [hk0, AgentKind.isAgent_root, Bool.false_eq_true, false_and, and_false,
    or_false] at hw_iff
  rw [← hw_iff]
  constructor
  · rintro ⟨a, b, haN, hbN, hab, haA, hbA, hmate⟩
    have haL : N.livePort (a, 0) := ⟨haN, by cases N.kind a <;> simp⟩
    have hpMem : (a, 0) ∈ pairPorts res.wires :=
      (hti.2.2.1 (a, 0)).2 ⟨List.mem_toFinset.1 haL.1, haL.2⟩
    rcases mem_pairPorts_iff.1 hpMem with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hmq : N.mate (a, 0) = q := listWiring_left res.wires hti.2.1 hq
      have hqb : q = (b, 0) := hmq.symm.trans hmate
      subst hqb
      exact ⟨((a, 0), (b, 0)), hq, rfl, rfl, haA, hbA⟩
    · have hmq : N.mate (a, 0) = q := listWiring_right res.wires hti.2.1 hq
      have hqb : q = (b, 0) := hmq.symm.trans hmate
      subst hqb
      exact ⟨((b, 0), (a, 0)), hq, rfl, rfl, hbA, haA⟩
  · rintro ⟨⟨p, q⟩, hpq, hp0, hq0, hpA, hqA⟩
    have hpMem : p ∈ pairPorts res.wires := mem_pairPorts_iff.2 (Or.inl ⟨q, hpq⟩)
    have hqMem : q ∈ pairPorts res.wires := mem_pairPorts_iff.2 (Or.inr ⟨p, hpq⟩)
    have hpL := (hti.2.2.1 p).1 hpMem
    have hqL := (hti.2.2.1 q).1 hqMem
    have hmp : N.mate p = q := listWiring_left res.wires hti.2.1 hpq
    have hne : p ≠ q := fun h ↦
      N.mate_ne_self p (List.mem_toFinset.2 hpL.1) hpL.2 (hmp.trans h.symm)
    have hne1 : p.1 ≠ q.1 := fun h ↦ hne (Prod.ext h (hp0.trans hq0.symm))
    have hp_eq : (p.1, 0) = p := Prod.ext rfl hp0.symm
    have hq_eq : (q.1, 0) = q := Prod.ext rfl hq0.symm
    exact ⟨p.1, q.1, List.mem_toFinset.2 hpL.1, List.mem_toFinset.2 hqL.1, hne1, hpA, hqA,
      by rw [hp_eq, hq_eq]; exact hmp⟩

/-- A canonical net $\phi_S(t)$ is core-normal if and only if $t$ is $\beta$-normal
(for all $S \in \{L, A, I, K\}$). -/
theorem normal_coreStepQ_phiQ_iff {Var : Type u} [HasFresh Var] (S : Calculus)
    (t : LambdaTerm S Var) :
    Relation.Normal (CoreStepQ S) (phiQ S t) ↔ BetaNormal t.term := by
  rw [betaNormal_iff_hasRedex_false t.lc]
  constructor
  · intro hnorm
    by_contra hred
    have hrt : hasRedex t.term = true := by cases h : hasRedex t.term <;> simp_all
    obtain ⟨a, b, hap⟩ := (activePair_translateTerm_iff_hasRedex S t).2 hrt
    obtain ⟨hfa, hfb⟩ := activePair_translateTerm_is_fan_fan S t hap
    have hspec : coreSpec (translateTerm S t) a b (translateTerm S t).freshId =
        some (.fanAnn, annSpec a b 2) :=
      coreSpec_fan_fan hfa hfb
    have hstep : CoreStep S (translateTerm S t)
        (applySpec (translateTerm S t) (annSpec a b 2)
          (validSpec_coreSpec hap (fun k _ ↦ (translateTerm S t).freshId_add_not_mem k) hspec)) :=
      ⟨inSystem_translateTerm S t, a, b, (translateTerm S t).freshId, .fanAnn, annSpec a b 2,
        hap, fun k _ ↦ (translateTerm S t).freshId_add_not_mem k, hspec, rfl⟩
    exact hnorm ⟨_, translateTerm S t, _, rfl, rfl, hstep⟩
  · intro hnr ⟨q', N₁, N₂, hq1, _, _, a, b, _, _, _, hap, _, _, _⟩
    obtain ⟨e⟩ := toNetQ_eq_iff.1 hq1
    have hap0 : IsActivePair (translateTerm S t) (e.invFun a) (e.invFun b) :=
      ⟨e.inv_mem _ hap.1, e.inv_mem _ hap.2.1,
        fun h ↦ hap.2.2.1 (e.symm.injOn hap.1 hap.2.1 h),
        by have hk := e.map_kind _ (e.inv_mem _ hap.1); rw [e.right_inv _ hap.1] at hk
           rw [← hk]; exact hap.2.2.2.1,
        by have hk := e.map_kind _ (e.inv_mem _ hap.2.1); rw [e.right_inv _ hap.2.1] at hk
           rw [← hk]; exact hap.2.2.2.2.1,
        by have hm := e.symm.map_mate (a, 0) ⟨hap.1, by cases N₁.kind a <;> simp⟩
           simpa [hap.2.2.2.2.2] using hm⟩
    have ht := (activePair_translateTerm_iff_hasRedex S t).1 ⟨_, _, hap0⟩
    rw [hnr] at ht; cases ht

/-- When `N` has unique root `r` whose principal port connects directly to a free variable `x`,
`readback N = some (.fvar x)`. -/
theorem readback_eq_fvar {Var : Type u} {N : DeltaNet Var} {r v : ℕ} {x : Var}
    (hroots : N.rootNodes = {r}) (hmate : N.mate (r, 0) = (v, 0)) (hkind : N.kind v = .fvar x) :
    readback N = some (.fvar x) := by
  simp [readback, hroots, readbackGo, hmate, hkind]

end Papers.arxiv_2505_20314
