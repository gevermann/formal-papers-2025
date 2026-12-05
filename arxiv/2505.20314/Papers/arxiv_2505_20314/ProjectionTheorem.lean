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

public import Papers.arxiv_2505_20314.LinearNet
public import Papers.arxiv_2505_20314.AffineNet
public import Papers.arxiv_2505_20314.DeltaSystem

import Mathlib.Tactic.IntervalCases

/-!
# Projection Theorem Refutations, Sharp Repairs, and Non-Vacuity Witnesses (`arXiv:2505.20314`)

This module formalizes the three verified literal discrepancies in Section 4 of `arXiv:2505.20314`,
proves their sharp repairs strictly under standard Lean axioms, and provides unconditional
non-degenerate ground witnesses on `Var = ℕ`.

## Main results

- **Refutation 1 (Theorem 1 literal statement, `main.tex:851-858`)**:
  `range_normal_projection_subset_betaNormal`, `projection_theorem_literal_false_core`,
  `projection_theorem_literal_false` — for every $S \in \{L, A, I, K\}$, no normal-output
  normalizer $\Omega_S : \Delta_S^p \to \Delta_S^c$ satisfies
  $\mathrm{range}(\phi_S^{-1} \circ \Omega_S) = \Lambda_S$ because every output is $\beta$-normal,
  omitting $(\lambda x.\, x)(\lambda y.\, y) \in \Lambda_L \subseteq \Lambda_S$.
- **Sharp repairs of Theorem 1**: `projection_onto_normal_forms_L`,
  `projection_onto_normal_forms_A`, `pure_canonicalization_projection_L`,
  `pure_canonicalization_projection_A`, and `projection_closure_all` (`main.tex:857`).
- **Refutation 2 (Open-term normal form in literal $\Delta I$/$\Delta K$,
  `main.tex:782, 847-849`)**:
  `translateTerm_rep_zero_mate_is_fan`, `open_term_normal_not_canonical_IK` — for
  $S \in \{I, K\}$ and any free variable $f$, $\phi_S((\lambda x.\, x\, x)\, f)$ reduces in one
  fan annihilation to a proper, `DeltaStepQ S`-normal, non-canonical net.
- **Sharp repair of Refutation 2**: `open_term_repaired_with_fvRep` — one free-variable
  replication step (`fvRepSpec`) reduces that normal net directly to $\phi_S(f\, f) \in \Delta_S^c$.
- **Refutation 3 (Closed-term merge creating 1-port delta-0 replicator in $\Delta I$/$\Delta K$,
  `main.tex:596, 763, 777-778, 782, 847-849`)**:
  `closed_merge_unit_delta_zero_IK` — for $S \in \{I, K\}$, the closed term
  $\lambda f.\, \lambda z.\, f((\lambda x.\, x)\, z) \in \Lambda_L \subseteq \Lambda_S$ reduces in
  two literal $\Delta S$-steps (`fanAnn` + `unpairedRepMerge`) to a proper, `DeltaStepQ S`-normal,
  non-canonical net containing a 1-port delta-0 replicator.
- **Sharp repair of Refutation 3**: `closed_merge_repaired_with_elimUnitZero` — one
  `elimUnitZeroRepNet` step reduces that net directly to $\phi_S(\lambda f.\, \lambda z.\, f\, z)$.
- **Ground non-vacuity witnesses**: `nonvacuity_delta_L_linearRedex`,
  `nonvacuity_delta_A_kComb`, `nonvacuity_delta_I_omega_cycle`, `nonvacuity_all_three_refutations`.
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### Part 1: Refutation of Literal Theorem 1 (`main.tex:851-858`) and Sharp Repairs -/

/-- The linear $\beta$-redex $(\lambda x.\, x)(\lambda y.\, y)$ belongs to $\Lambda_S$ for every
$S \in \{L, A, I, K\}$. -/
theorem linearRedexTerm_inLambda {Var : Type u} [HasFresh Var] (S : Calculus) :
    InLambda S (linearRedexTerm (Var := Var)) := by
  cases S with
  | L => exact linearRedexTerm_inLambda_L
  | A => exact inLambda_L_imp_A linearRedexTerm_inLambda_L
  | I => exact inLambda_L_imp_I linearRedexTerm_inLambda_L
  | K => exact inLambda_A_imp_K (inLambda_L_imp_A linearRedexTerm_inLambda_L)

/-- Every normalizer returning `CoreStepQ S`-normal canonical nets maps strictly inside the subset
of $\beta$-normal $\lambda S$-terms. -/
theorem range_normal_projection_subset_betaNormal {Var : Type u} [HasFresh Var] {α : Type*}
    (S : Calculus) (Ω : α → { q : DeltaNetQ Var // CanonicalNet S q })
    (hnorm : ∀ a : α, Relation.Normal (CoreStepQ S) (Ω a).1) :
    Set.range (fun a ↦ phiInv S (Ω a)) ⊆ { t : LambdaTerm S Var | BetaNormal t.term } := by
  rintro t ⟨a, rfl⟩
  have hphi : phiQ S (phiInv S (Ω a)) = (Ω a).1 := phiQ_phiInv S (Ω a)
  exact (normal_coreStepQ_phiQ_iff S (phiInv S (Ω a))).1 (hphi.symm ▸ hnorm a)

/-- **Refutation 1 (core-system form, Theorem 1, `main.tex:851-858`)**: for every
$S \in \{L, A, I, K\}$ and every normalizer $\Omega_S : \Delta_S^{p,\mathrm{core}} \to \Delta_S^c$
returning `CoreStepQ S`-normal nets, $\mathrm{range}(\phi_S^{-1} \circ \Omega_S) \neq \Lambda_S$.
Witness: $(\lambda x.\, x)(\lambda y.\, y) \in \Lambda_L \subseteq \Lambda_S$ is not $\beta$-normal.
-/
theorem projection_theorem_literal_false_core {Var : Type u} [HasFresh Var] (S : Calculus)
    (Ω : { q : DeltaNetQ Var // ProperCoreNet S q } → { q : DeltaNetQ Var // CanonicalNet S q })
    (hnorm : ∀ q, Relation.Normal (CoreStepQ S) (Ω q).1) :
    Set.range (fun q ↦ phiInv S (Ω q)) ≠ Set.univ := by
  intro heq
  let tRed : LambdaTerm S Var := LambdaTerm.ofInLambda (linearRedexTerm_inLambda (Var := Var) S)
  have hmem : tRed ∈ Set.range (fun q ↦ phiInv S (Ω q)) := by rw [heq]; trivial
  have hbn : BetaNormal tRed.term := range_normal_projection_subset_betaNormal S Ω hnorm hmem
  exact linearRedexTerm_not_betaNormal (Var := Var) hbn

/-- **Refutation 1 (full literal $\Delta S$-Nets form, Theorem 1, `main.tex:851-858`)**: for every
$S \in \{L, A, I, K\}$ and every normalizer $\Omega_S : \Delta_S^p \to \Delta_S^c$ returning
`DeltaStepQ S`-normal nets, $\mathrm{range}(\phi_S^{-1} \circ \Omega_S) \neq \Lambda_S$. -/
theorem projection_theorem_literal_false {Var : Type u} [HasFresh Var] (S : Calculus)
    (Ω : { q : DeltaNetQ Var // ProperDeltaNet S q } → { q : DeltaNetQ Var // CanonicalNet S q })
    (hnorm : ∀ q, Relation.Normal (DeltaStepQ S) (Ω q).1) :
    Set.range (fun q ↦ phiInv S (Ω q)) ≠ Set.univ := by
  intro heq
  have hcore : ∀ q, Relation.Normal (CoreStepQ S) (Ω q).1 := fun q ⟨q', hstep⟩ ↦
    hnorm q ⟨q', coreStepQ_imp_deltaStepQ hstep⟩
  let tRed : LambdaTerm S Var := LambdaTerm.ofInLambda (linearRedexTerm_inLambda (Var := Var) S)
  have hmem : tRed ∈ Set.range (fun q ↦ phiInv S (Ω q)) := by rw [heq]; trivial
  have hbn : BetaNormal tRed.term := range_normal_projection_subset_betaNormal S Ω hcore hmem
  exact linearRedexTerm_not_betaNormal (Var := Var) hbn

/-- **Sharp repair 1a (Linear normal-form projection)**: the exact image of
$\phi_L^{-1} \circ \Omega_L$ is the set of $\beta$-normal $\lambda L$-terms. -/
theorem projection_onto_normal_forms_L {Var : Type u} [HasFresh Var] :
    Set.range (fun q : { q : DeltaNetQ Var // ProperCoreNet .L q } ↦ phiInv .L (omegaL q)) =
      { t : LambdaTerm .L Var | BetaNormal t.term } := by
  apply Set.Subset.antisymm
  · exact range_normal_projection_subset_betaNormal .L omegaL omegaL_normal
  · intro t hbn
    let q₀ : { q : DeltaNetQ Var // ProperCoreNet .L q } :=
      ⟨phiQ .L t, canonical_imp_properCore ⟨t, rfl⟩⟩
    have hnorm : Relation.Normal (CoreStepQ .L) (phiQ .L t) :=
      (normal_coreStepQ_phiQ_iff .L t).2 hbn
    have homega : omegaL q₀ = ⟨phiQ .L t, ⟨t, rfl⟩⟩ :=
      (omegaL_unique q₀ ⟨phiQ .L t, ⟨t, rfl⟩⟩ Relation.ReflTransGen.refl hnorm).symm
    refine ⟨q₀, ?_⟩
    apply phiQ_injective .L
    rw [phiQ_phiInv .L (omegaL q₀), homega]

private theorem normal_deltaAStepQ_phiQ_of_betaNormal {Var : Type u} [HasFresh Var]
    (t : LambdaTerm .A Var) (hbn : BetaNormal t.term) :
    Relation.Normal DeltaAStepQ (phiQ .A t) := by
  rintro ⟨q', N₁, N₂, h1, _, rk, hstep⟩
  by_cases hrk : rk = .fanAnn
  · subst hrk
    obtain ⟨hsys, a, b, hap, hka, hkb, rfl⟩ := hstep
    have hsp : coreSpec N₁ a b N₁.freshId = some (.fanAnn, annSpec a b 2) :=
      coreSpec_fan_fan hka hkb
    have hcs : CoreStep .A N₁ (applySpec N₁ (annSpec a b 2)
        (validSpec_coreSpec hap (fun k _ ↦ N₁.freshId_add_not_mem k) hsp)) :=
      ⟨hsys, a, b, N₁.freshId, .fanAnn, annSpec a b 2, hap,
        fun k _ ↦ N₁.freshId_add_not_mem k, hsp, rfl⟩
    exact (normal_coreStepQ_phiQ_iff .A t).2 hbn ⟨_, N₁, _, h1, rfl, hcs⟩
  · exact normal_pureCanonAStepQ_phiQ t ⟨toNetQ N₂, N₁, N₂, h1, rfl, rk, hrk, hstep⟩

/-- **Sharp repair 1b (Affine normal-form projection)**: the exact image of
$\phi_A^{-1} \circ \Omega_A$ is the set of $\beta$-normal $\lambda A$-terms. -/
theorem projection_onto_normal_forms_A {Var : Type u} [HasFresh Var] :
    Set.range (fun q : { q : DeltaNetQ Var // ProperDeltaANet q } ↦ phiInv .A (omegaA q)) =
      { t : LambdaTerm .A Var | BetaNormal t.term } := by
  apply Set.Subset.antisymm
  · exact range_normal_projection_subset_betaNormal .A omegaA
      (fun q ↦ normal_coreStepQ_A_of_normal_deltaAStepQ (omegaA_normal q))
  · intro t hbn
    let q₀ : { q : DeltaNetQ Var // ProperDeltaANet q } :=
      ⟨phiQ .A t, canonical_A_imp_properDeltaA ⟨t, rfl⟩⟩
    have hnorm : Relation.Normal DeltaAStepQ (phiQ .A t) :=
      normal_deltaAStepQ_phiQ_of_betaNormal t hbn
    have homega : omegaA q₀ = ⟨phiQ .A t, ⟨t, rfl⟩⟩ :=
      (omegaA_unique q₀ ⟨phiQ .A t, ⟨t, rfl⟩⟩ Relation.ReflTransGen.refl hnorm).symm
    refine ⟨q₀, ?_⟩
    apply phiQ_injective .A
    rw [phiQ_phiInv .A (omegaA q₀), homega]

/-- **Sharp repair 1c (Linear pure canonicalization onto all of $\Lambda_L$)**: because every proper
$\Delta L$-net is already canonical, $\phi_L^{-1}$ projects $\Delta_L^p$ onto all of $\Lambda_L$. -/
theorem pure_canonicalization_projection_L {Var : Type u} [HasFresh Var] :
    Set.range (fun q : { q : DeltaNetQ Var // ProperCoreNet .L q } ↦
      phiInv .L ⟨q.1, (properCoreNet_L_iff_canonical q.1).1 q.2⟩) = Set.univ := by
  ext t
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  refine ⟨⟨phiQ .L t, canonical_imp_properCore ⟨t, rfl⟩⟩, ?_⟩
  apply phiQ_injective .L
  exact phiQ_phiInv .L ⟨phiQ .L t, ⟨t, rfl⟩⟩

/-- **Sharp repair 1d (Affine pure canonicalization onto all of $\Lambda_A$)**: replacing $\Omega_A$
by the pure canonicalizer $\Psi_A$ (applying only canonicalization rules without $\beta$-redex
annihilation) recovers a surjection onto all of $\Lambda_A$. -/
theorem pure_canonicalization_projection_A {Var : Type u} [HasFresh Var] :
    Set.range (fun q : { q : DeltaNetQ Var // ProperDeltaANet q } ↦ phiInv .A (psiA q)) =
      Set.univ :=
  range_phiInv_psiA

/-- Valid closure clause of Theorem 1 (`main.tex:857`): for every $S \in \{L, A, I, K\}$,
$\Lambda_S$ is closed under $\beta$-reduction and $\Delta_S$ is closed under `DeltaStepQ S`. -/
theorem projection_closure_all {Var : Type u} [HasFresh Var] (S : Calculus) :
    (∀ t u : Term Var, InLambda S t → t ⭢βᶠ u → InLambda S u) ∧
    (∀ q₁ q₂ : DeltaNetQ Var, DeltaStepQ S q₁ q₂ → InSystemQ S q₂) :=
  ⟨fun _ _ ht hstep ↦ inLambda_of_fullBeta ht hstep, fun _ _ hstep ↦ inSystemQ_of_deltaStepQ hstep⟩

/-! ### Part 2: Refutation 2 — Open-Term Normal Form in Literal $\Delta I$/$\Delta K$ -/

private theorem buildFrag_rep_zero_wired_to_fan {Var : Type u} (S : Calculus) :
    ∀ (u : Term Var) (lv : ℕ) (top : Port) (nxt : ℕ) (r l : ℕ) (ds : List ℤ),
      (r, AgentKind.replicator l ds) ∈ (buildFrag S u lv top nxt).nodes →
      ∃ a : ℕ, (a, AgentKind.fan) ∈ (buildFrag S u lv top nxt).nodes ∧
        ((a, 2), (r, 0)) ∈ (buildFrag S u lv top nxt).wires
  | .bvar _, _, _, _, _, _, _, hp => by simp [buildFrag_bvar] at hp
  | .fvar _, _, _, _, _, _, _, hp => by simp [buildFrag_fvar] at hp
  | .app M N, lv, top, nxt, r, l, ds, hp => by
    simp only [buildFrag_app, List.mem_cons, List.mem_append, Prod.mk.injEq, reduceCtorEq,
      and_false, false_or] at hp
    rcases hp with hM | hN
    · obtain ⟨a, haN, haW⟩ := buildFrag_rep_zero_wired_to_fan S M lv (nxt, 0) (nxt + 1) r l ds hM
      exact ⟨a, List.mem_cons_of_mem _ (List.mem_append_left _ haN),
        List.mem_cons_of_mem _ (List.mem_append_left _ haW)⟩
    · obtain ⟨a, haN, haW⟩ :=
        buildFrag_rep_zero_wired_to_fan S N (lv + 1) (nxt, 2)
          (buildFrag S M lv (nxt, 0) (nxt + 1)).next r l ds hN
      exact ⟨a, List.mem_cons_of_mem _ (List.mem_append_right _ haN),
        List.mem_cons_of_mem _ (List.mem_append_right _ haW)⟩
  | .abs body, lv, top, nxt, r, l, ds, hp => by
    rw [buildFrag_abs] at hp ⊢
    dsimp only at hp ⊢
    cases hsp : (splitBVars (buildFrag S body lv (nxt, 1) (nxt + 1)).bvars).1 with
    | nil =>
      simp only [hsp] at hp ⊢
      simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hp
      obtain ⟨a, haN, haW⟩ := buildFrag_rep_zero_wired_to_fan S body lv (nxt, 1) (nxt + 1) r l ds hp
      exact ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ haN),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ haW)⟩
    | cons hd tl =>
      cases tl with
      | nil =>
        rcases hd with ⟨p₀, l₀⟩
        simp only [hsp] at hp ⊢
        split_ifs at hp ⊢ with hc
        · simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hp
          obtain ⟨a, haN, haW⟩ :=
            buildFrag_rep_zero_wired_to_fan S body lv (nxt, 1) (nxt + 1) r l ds hp
          exact ⟨a, List.mem_cons_of_mem _ haN,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ haW)⟩
        · simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hp
          rcases hp with ⟨rfl, _⟩ | hB
          · exact ⟨nxt, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
          · obtain ⟨a, haN, haW⟩ :=
              buildFrag_rep_zero_wired_to_fan S body lv (nxt, 1) (nxt + 1) r l ds hB
            exact ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ haN),
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ haW))⟩
      | cons hd₂ tl₂ =>
        simp only [hsp] at hp ⊢
        simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hp
        rcases hp with ⟨rfl, _⟩ | hB
        · exact ⟨nxt, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · obtain ⟨a, haN, haW⟩ :=
            buildFrag_rep_zero_wired_to_fan S body lv (nxt, 1) (nxt + 1) r l ds hB
          exact ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ haN),
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ haW))⟩

/-- Structural canonical-net invariant: in every canonical net `translateTerm S t`, the principal
port `(r, 0)` of any replicator node `r` is wired directly to port `2` of an abstraction `.fan`. -/
theorem translateTerm_rep_zero_mate_is_fan {Var : Type u} [HasFresh Var] (S : Calculus)
    (t : LambdaTerm S Var) {r l : ℕ} {ds : List ℤ}
    (hr : r ∈ (translateTerm S t).nodes)
    (hkr : (translateTerm S t).kind r = .replicator l ds) :
    (translateTerm S t).kind ((translateTerm S t).mate (r, 0)).1 = .fan := by
  have hti := translateTerm_invariants S t
  set res := buildFrag S t.term 0 (0, 0) 1
  simp only [translateTerm_nodes, List.mem_toFinset, List.mem_map] at hr
  obtain ⟨⟨w, k⟩, hwk, rfl⟩ := hr
  change (match ((0, AgentKind.root) :: res.nodes).find? (fun q ↦ q.1 = w) with
    | some (_, k') => k' | none => .root) = .replicator l ds at hkr
  rw [find?_eq_some_of_mem_nodup hti.2.2.2 hwk] at hkr
  subst hkr
  simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hwk
  obtain ⟨a, haN, haW⟩ := buildFrag_rep_zero_wired_to_fan S t.term 0 (0, 0) 1 w l ds hwk
  have hmate : (translateTerm S t).mate (w, 0) = (a, 2) :=
    listWiring_right res.wires hti.2.1 haW
  rw [hmate]
  change (match ((0, AgentKind.root) :: res.nodes).find? (fun q ↦ q.1 = a) with
    | some (_, k') => k' | none => .root) = .fan
  rw [find?_eq_some_of_mem_nodup hti.2.2.2 (List.mem_cons_of_mem _ haN)]

/-- The open term $(\lambda x.\, x\, x)\, f$ belongs to $\Lambda_S$ for $S \in \{I, K\}$. -/
@[expose] def openSelfAppTerm {Var : Type u} (f : Var) : Term Var :=
  Term.app selfAppTerm (Term.fvar f)

/-- `openSelfAppTerm f` lies in $\Lambda_S$ for $S \in \{I, K\}$. -/
theorem openSelfAppTerm_inLambda {Var : Type u} [HasFresh Var] {S : Calculus}
    (hS : S = .I ∨ S = .K) (f : Var) : InLambda S (openSelfAppTerm f) := by
  rcases hS with rfl | rfl
  · exact ⟨Term.LC.app (selfAppTerm_inLambda_I (Var := Var)).1 (Term.LC.fvar f),
      ⟨(selfAppTerm_inLambda_I (Var := Var)).2, trivial⟩⟩
  · exact inLambda_I_imp_K ⟨Term.LC.app (selfAppTerm_inLambda_I (Var := Var)).1 (Term.LC.fvar f),
      ⟨(selfAppTerm_inLambda_I (Var := Var)).2, trivial⟩⟩

/-- The self-applied free-variable term $f\, f$ lies in $\Lambda_S$ for all $S$. -/
theorem fvarAppSelf_inLambda {Var : Type u} (S : Calculus) (f : Var) :
    InLambda S (Term.app (Term.fvar f) (Term.fvar f)) := by
  refine ⟨Term.LC.app (Term.LC.fvar f) (Term.LC.fvar f), ?_⟩
  cases S <;> simp [isCalculusTerm_app_iff]

private theorem annSpec2_nodes_proj {Var : Type u} {N : DeltaNet Var} {a b : ℕ}
    (hv : ValidSpec N (annSpec a b 2)) :
    (applySpec N (annSpec a b 2) hv).nodes = N.nodes \ {a, b} := by
  simp [applySpec_nodes]

private theorem annSpec2_kind_proj {Var : Type u} {N : DeltaNet Var} {a b : ℕ}
    (hv : ValidSpec N (annSpec a b 2)) (v : ℕ) :
    (applySpec N (annSpec a b 2) hv).kind v = N.kind v := by
  simp [applySpec_kind]

private theorem annSpec2_loops_proj {Var : Type u} {N : DeltaNet Var} {a b : ℕ}
    (hv : ValidSpec N (annSpec a b 2)) :
    (applySpec N (annSpec a b 2) hv).loops =
      (glueOne (a, 2) (b, 2) (glueOne (a, 1) (b, 1)
        (unwireOne (a, 0) (b, 0) N.mate, N.loops))).2 := by
  simp [applySpec_loops, List.range_succ]

private theorem annSpec2_mate_proj {Var : Type u} {N : DeltaNet Var} {a b : ℕ}
    (hv : ValidSpec N (annSpec a b 2)) (p : Port) :
    (applySpec N (annSpec a b 2) hv).mate p =
      (glueOne (a, 2) (b, 2) (glueOne (a, 1) (b, 1)
        (unwireOne (a, 0) (b, 0) N.mate, N.loops))).1 p := by
  simp [applySpec_mate, unionWiring_eval, List.range_succ]

private theorem fvRepSpec2_nodes {Var : Type u} {N : DeltaNet Var} {fv r base : ℕ} {x : Var}
    {d0 d1 : ℤ} (hv : ValidSpec N (fvRepSpec fv r base x [d0, d1])) :
    (applySpec N (fvRepSpec fv r base x [d0, d1]) hv).nodes =
      (N.nodes \ {fv, r}) ∪ {base, base + 1} := by
  ext v
  simp only [applySpec_nodes, fvRepSpec_removed, fvRepSpec_addedNodes, List.length_cons,
    List.length_nil, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  have h0 : base + 0 = base := by omega
  rw [h0]; tauto

private theorem fvRepSpec2_kind {Var : Type u} {N : DeltaNet Var} {fv r base : ℕ} {x : Var}
    {d0 d1 : ℤ} (hv : ValidSpec N (fvRepSpec fv r base x [d0, d1])) (v : ℕ) :
    (applySpec N (fvRepSpec fv r base x [d0, d1]) hv).kind v =
      if v = base then .fvar x else if v = base + 1 then .fvar x else N.kind v := by
  simp only [applySpec_kind, fvRepSpec_addedNodes, List.length_cons, List.length_nil,
    List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.find?]
  have h0 : base + 0 = base := by omega
  rw [h0]
  by_cases h1 : v = base
  · subst h1; simp
  · by_cases h2 : v = base + 1
    · subst h2; simp
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private theorem fvRepSpec2_loops {Var : Type u} {N : DeltaNet Var} {fv r base : ℕ} {x : Var}
    {d0 d1 : ℤ} (hv : ValidSpec N (fvRepSpec fv r base x [d0, d1])) :
    (applySpec N (fvRepSpec fv r base x [d0, d1]) hv).loops = N.loops := by
  simp [applySpec_loops]

private theorem fvRepSpec2_mate {Var : Type u} {N : DeltaNet Var} {fv r base : ℕ} {x : Var}
    {d0 d1 : ℤ} (hv : ValidSpec N (fvRepSpec fv r base x [d0, d1])) (p : Port) :
    let sw := swapList [((r, 1), (base, 0)), ((r, 2), (base + 1, 0))]
    (applySpec N (fvRepSpec fv r base x [d0, d1]) hv).mate p =
      sw (unwireOne (fv, 0) (r, 0) N.mate (sw.symm p)) := by
  simp [applySpec_mate, unionWiring_eval, List.range_succ]

private structure OpenNormalState {Var : Type u} (f : Var) (N₁ : DeltaNet Var) : Prop where
  nodes : N₁.nodes = {0, 3, 4, 5}
  k0 : N₁.kind 0 = .root
  k3 : N₁.kind 3 = .fan
  k4 : N₁.kind 4 = .replicator 1 [-1, 0]
  k5 : N₁.kind 5 = .fvar f
  loops : N₁.loops = 0
  m00 : N₁.mate (0, 0) = (3, 1)
  m50 : N₁.mate (5, 0) = (4, 0)
  m30 : N₁.mate (3, 0) = (4, 1)
  m32 : N₁.mate (3, 2) = (4, 2)

private theorem open_term_step1_concrete {Var : Type u} [HasFresh Var] {S : Calculus}
    (hS : S = .I ∨ S = .K) (f : Var) :
    let t := LambdaTerm.ofInLambda (openSelfAppTerm_inLambda hS f)
    ∃ N₁ : DeltaNet Var, DeltaStep S (translateTerm S t) N₁ ∧ OpenNormalState f N₁ := by
  intro t
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : DeltaNet Var, N₀ = translateTerm S t := ⟨_, rfl⟩
  have hsys0 : InSystem S N₀ := hN₀ ▸ inSystem_translateTerm S t
  have h0_nodes : N₀.nodes = {0, 1, 2, 3, 4, 5} := by
    rw [hN₀]; ext v
    simp [translateTerm_nodes, buildFrag_app, buildFrag_abs, buildFrag_bvar, buildFrag_fvar, t,
      openSelfAppTerm, selfAppTerm_eq]; omega
  have hk0 : N₀.kind 0 = .root := by rw [hN₀]; simp [translateTerm_kind]
  have hk1 : N₀.kind 1 = .fan := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_app, buildFrag_abs, buildFrag_bvar,
      buildFrag_fvar, t, openSelfAppTerm, selfAppTerm_eq, List.find?]
  have hk2 : N₀.kind 2 = .fan := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_app, buildFrag_abs, buildFrag_bvar,
      buildFrag_fvar, t, openSelfAppTerm, selfAppTerm_eq, List.find?]
  have hk3 : N₀.kind 3 = .fan := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_app, buildFrag_abs, buildFrag_bvar,
      buildFrag_fvar, t, openSelfAppTerm, selfAppTerm_eq, List.find?]
  have hk4 : N₀.kind 4 = .replicator 1 [-1, 0] := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_app, buildFrag_abs, buildFrag_bvar,
      buildFrag_fvar, t, openSelfAppTerm, selfAppTerm_eq, List.find?]
  have hk5 : N₀.kind 5 = .fvar f := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_app, buildFrag_abs, buildFrag_bvar,
      buildFrag_fvar, t, openSelfAppTerm, selfAppTerm_eq, List.find?]
  have h0_loops : N₀.loops = 0 := by rw [hN₀]; rfl
  have hm0_00 : N₀.mate (0, 0) = (1, 1) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar,
      buildFrag_fvar, t, openSelfAppTerm, selfAppTerm_eq]
  have hm0_10 : N₀.mate (1, 0) = (2, 0) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar,
      buildFrag_fvar, t, openSelfAppTerm, selfAppTerm_eq]
  have hm0_12 : N₀.mate (1, 2) = (5, 0) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar,
      buildFrag_fvar, t, openSelfAppTerm, selfAppTerm_eq]
  have hm0_21 : N₀.mate (2, 1) = (3, 1) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar,
      buildFrag_fvar, t, openSelfAppTerm, selfAppTerm_eq]
  have hm0_22 : N₀.mate (2, 2) = (4, 0) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar,
      buildFrag_fvar, t, openSelfAppTerm, selfAppTerm_eq]
  have hm0_30 : N₀.mate (3, 0) = (4, 1) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar,
      buildFrag_fvar, t, openSelfAppTerm, selfAppTerm_eq]
  have hm0_32 : N₀.mate (3, 2) = (4, 2) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar,
      buildFrag_fvar, t, openSelfAppTerm, selfAppTerm_eq]
  have hm0_11 : N₀.mate (1, 1) = (0, 0) := by rw [← hm0_00, N₀.mate_involutive]
  have hap : IsActivePair N₀ 1 2 :=
    ⟨by rw [h0_nodes]; simp, by rw [h0_nodes]; simp, by omega,
     by simp [hk1], by simp [hk2], hm0_10⟩
  have hvs : ValidSpec N₀ (annSpec 1 2 2) :=
    validSpec_annSpec hap (by simp [hk1]) (by simp [hk2])
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : DeltaNet Var, N₁ = applySpec N₀ (annSpec 1 2 2) hvs := ⟨_, rfl⟩
  have hstep : DeltaStep S N₀ N₁ := ⟨.fanAnn, hsys0, trivial, 1, 2, hap, hk1, hk2, hN₁⟩
  rw [← hN₀]
  refine ⟨N₁, hstep, {
    nodes := by rw [hN₁, annSpec2_nodes_proj, h0_nodes]; ext v; simp; omega
    k0 := by rw [hN₁, annSpec2_kind_proj, hk0]
    k3 := by rw [hN₁, annSpec2_kind_proj, hk3]
    k4 := by rw [hN₁, annSpec2_kind_proj, hk4]
    k5 := by rw [hN₁, annSpec2_kind_proj, hk5]
    loops := by
      rw [hN₁, annSpec2_loops_proj]
      simp [glueOne_snd_eval, glueOne_fst_eval, unwireOne_eval, hm0_11, hm0_21, hm0_12, h0_loops]
    m00 := by
      rw [hN₁, annSpec2_mate_proj]
      simp [glueOne_fst_eval, unwireOne_eval, hm0_11, hm0_21, hm0_12, hm0_22]
    m50 := by
      rw [hN₁, annSpec2_mate_proj]
      simp [glueOne_fst_eval, unwireOne_eval, hm0_11, hm0_21, hm0_12, hm0_22]
    m30 := by
      rw [hN₁, annSpec2_mate_proj]
      simp [glueOne_fst_eval, unwireOne_eval, hm0_11, hm0_21, hm0_12, hm0_22, hm0_30]
    m32 := by
      rw [hN₁, annSpec2_mate_proj]
      simp [glueOne_fst_eval, unwireOne_eval, hm0_11, hm0_21, hm0_12, hm0_22, hm0_32]
  }⟩

private theorem openNormalState_normal {Var : Type u} {S : Calculus} {f : Var}
    {N₁ : DeltaNet Var} (h1 : OpenNormalState f N₁) :
    Relation.Normal (DeltaStepQ S) (toNetQ N₁) := by
  rintro ⟨q', M₁, M₂, hq, _, rk, _, _, hbody⟩
  obtain ⟨e⟩ := toNetQ_eq_iff.1 hq
  have hno_era : ∀ v ∈ M₁.nodes, M₁.kind v ≠ .eraser := by
    intro v hv hke
    have hu := e.inv_mem v hv
    have hk := e.map_kind (e.invFun v) hu
    rw [e.right_inv v hv, hke] at hk
    rw [h1.nodes] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h | h <;> rw [h] at hk
    · rw [h1.k0] at hk; cases hk
    · rw [h1.k3] at hk; cases hk
    · rw [h1.k4] at hk; cases hk
    · rw [h1.k5] at hk; cases hk
  have huniq_fan : ∀ v ∈ M₁.nodes, M₁.kind v = .fan → v = e.toFun 3 := by
    intro v hv hkf
    have hu := e.inv_mem v hv
    have hk := e.map_kind (e.invFun v) hu
    rw [e.right_inv v hv, hkf] at hk
    rw [h1.nodes] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h | h
    · rw [h, h1.k0] at hk; cases hk
    · rw [← e.right_inv v hv, h]
    · rw [h, h1.k4] at hk; cases hk
    · rw [h, h1.k5] at hk; cases hk
  have huniq_rep : ∀ v ∈ M₁.nodes, ∀ l ds, M₁.kind v = .replicator l ds → v = e.toFun 4 := by
    intro v hv l ds hkr
    have hu := e.inv_mem v hv
    have hk := e.map_kind (e.invFun v) hu
    rw [e.right_inv v hv, hkr] at hk
    rw [h1.nodes] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h | h
    · rw [h, h1.k0] at hk; cases hk
    · rw [h, h1.k3] at hk; cases hk
    · rw [← e.right_inv v hv, h]
    · rw [h, h1.k5] at hk; cases hk
  cases rk with
  | fanAnn =>
    obtain ⟨a, b, hap, hka, hkb, _⟩ := hbody
    exact hap.2.2.1 ((huniq_fan a hap.1 hka).trans (huniq_fan b hap.2.1 hkb).symm)
  | eraAnn =>
    obtain ⟨a, _, hap, hka, _, _⟩ := hbody
    exact hno_era a hap.1 hka
  | repAnn =>
    obtain ⟨a, b, l, ds, hap, hka, hkb, _⟩ := hbody
    exact hap.2.2.1 ((huniq_rep a hap.1 l ds hka).trans (huniq_rep b hap.2.1 l ds hkb).symm)
  | fanEra =>
    obtain ⟨_, e', _, hap, _, hke, _, _⟩ := hbody
    exact hno_era e' hap.2.1 hke
  | repEra =>
    obtain ⟨_, e', _, _, _, hap, _, hke, _, _⟩ := hbody
    exact hno_era e' hap.2.1 hke
  | fanRep =>
    obtain ⟨fa, r, _, l, ds, hap, hkfa, hkr, _, _⟩ := hbody
    have hfa := huniq_fan fa hap.1 hkfa
    have hr := huniq_rep r hap.2.1 l ds hkr
    have hm := e.map_mate (3, 0) ⟨by rw [h1.nodes]; simp, by simp [h1.k3]⟩
    rw [h1.m30] at hm
    have hm' := hap.2.2.2.2.2
    rw [hfa, hr, hm] at hm'
    have hport := congrArg Prod.snd hm'
    dsimp only at hport; omega
  | repRep =>
    obtain ⟨a, b, _, l₁, l₂, d₁, d₂, hap, hka, hkb, _, _, _, _⟩ := hbody
    exact hap.2.2.1 ((huniq_rep a hap.1 l₁ d₁ hka).trans (huniq_rep b hap.2.1 l₂ d₂ hkb).symm)
  | fanDecay =>
    obtain ⟨_, e', _, _, he', _, _, hke, _, _, _, _⟩ := hbody
    exact hno_era e' he' hke
  | fvarEra =>
    obtain ⟨_, e', _, _, he', _, _, hke, _, _⟩ := hbody
    exact hno_era e' he' hke
  | auxFanRep =>
    obtain ⟨fa, r, _, l, ds, hfa_m, hr_m, _, hkfa, hkr, hm_fr, _, _⟩ := hbody
    have hfa := huniq_fan fa hfa_m hkfa
    have hr := huniq_rep r hr_m l ds hkr
    have hm31 : N₁.mate (3, 1) = (0, 0) := by rw [← h1.m00, N₁.mate_involutive]
    have hm := e.map_mate (3, 1) ⟨by rw [h1.nodes]; simp, by simp [h1.k3]⟩
    rw [hm31] at hm
    rw [hfa, hr, hm] at hm_fr
    have h04 : e.toFun 0 = e.toFun 4 := congrArg Prod.fst hm_fr
    have h04' := e.injOn (by rw [h1.nodes]; simp) (by rw [h1.nodes]; simp) h04
    omega
  | unpairedRepMerge =>
    obtain ⟨a, b, _, _, lA, lB, dA, dB, ha, hb, hne, hka, hkb, _, _, _, _, _⟩ := hbody
    exact hne ((huniq_rep a ha lA dA hka).trans (huniq_rep b hb lB dB hkb).symm)
  | partialRepDecay =>
    obtain ⟨_, e', _, _, _, _, _, he', _, _, hke, _, _, _, _, _⟩ := hbody
    exact hno_era e' he' hke
  | completeRepDecay =>
    obtain ⟨r, eras, _, l, ds, hv, _⟩ := hbody
    have hr := huniq_rep r hv.r_mem l ds hv.r_kind
    have hk := e.map_kind 4 (by rw [h1.nodes]; simp)
    rw [← hr, hv.r_kind, h1.k4] at hk
    injection hk with _ hds
    have hlen : eras.length = 2 := by rw [hv.eras_len, hds]; rfl
    have he0 : eras[0]'(by omega) ∈ eras := List.getElem_mem (by omega)
    exact hno_era _ (hv.eras_kind _ he0).1 (hv.eras_kind _ he0).2

private theorem openNormalState_not_canonical {Var : Type u} [HasFresh Var] (S : Calculus)
    {f : Var} {N₁ : DeltaNet Var} (h1 : OpenNormalState f N₁) :
    ¬ CanonicalNet S (toNetQ N₁) := by
  rintro ⟨u, hu⟩
  obtain ⟨e⟩ := toNetQ_eq_iff.1 hu
  have h4_mem : 4 ∈ N₁.nodes := by rw [h1.nodes]; simp
  have h5_mem : 5 ∈ N₁.nodes := by rw [h1.nodes]; simp
  have hm40 : N₁.mate (4, 0) = (5, 0) := by rw [← h1.m50, N₁.mate_involutive]
  have hk4 : (translateTerm S u).kind (e.toFun 4) = .replicator 1 [-1, 0] := by
    rw [e.map_kind 4 h4_mem, h1.k4]
  have hm := e.map_mate (4, 0) ⟨h4_mem, by simp [h1.k4]⟩
  rw [hm40] at hm
  have hfan := translateTerm_rep_zero_mate_is_fan S u (e.map_mem 4 h4_mem) hk4
  rw [hm] at hfan
  dsimp only at hfan
  rw [e.map_kind 5 h5_mem, h1.k5] at hfan
  cases hfan

/-- **Refutation 2 (Open-term normal form in literal $\Delta I$ / $\Delta K$,
`main.tex:782, 847-849`)**: for $S \in \{I, K\}$ and any free variable $f$, the open term
$(\lambda x.\, x\, x)\, f \in \Lambda_S$ reduces via one literal `DeltaStepQ S` (`fanAnn`) to a
proper $\Delta S$-net that is normal under all 13 literal $\Delta S$-rules yet non-canonical. -/
theorem open_term_normal_not_canonical_IK {Var : Type u} [HasFresh Var] {S : Calculus}
    (hS : S = .I ∨ S = .K) (f : Var) :
    let t := LambdaTerm.ofInLambda (openSelfAppTerm_inLambda hS f)
    ∃ q : DeltaNetQ Var,
      DeltaStepQ S (phiQ S t) q ∧
      ProperDeltaNet S q ∧
      Relation.Normal (DeltaStepQ S) q ∧
      ¬ CanonicalNet S q := by
  intro t
  obtain ⟨N₁, hstep, h1⟩ := open_term_step1_concrete hS f
  have hstepQ : DeltaStepQ S (phiQ S t) (toNetQ N₁) := ⟨_, N₁, rfl, rfl, hstep⟩
  exact ⟨toNetQ N₁, hstepQ, ⟨phiQ S t, ⟨t, rfl⟩, Relation.ReflTransGen.single hstepQ⟩,
    openNormalState_normal h1, openNormalState_not_canonical S h1⟩

/-- **Sharp repair 2 (Free-variable replication restores canonicity)**: augmenting literal
$\Delta I$/$\Delta K$ with `fvRepSpec` reduces the stuck open-term normal form from
`open_term_normal_not_canonical_IK` in a single `RepairedDeltaStepQ S` step directly to
$\phi_S(f\, f) \in \Delta_S^c$. -/
theorem open_term_repaired_with_fvRep {Var : Type u} [HasFresh Var] {S : Calculus}
    (hS : S = .I ∨ S = .K) (f : Var) :
    let t := LambdaTerm.ofInLambda (openSelfAppTerm_inLambda hS f)
    let t' := LambdaTerm.ofInLambda (fvarAppSelf_inLambda (Var := Var) S f)
    ∃ q : DeltaNetQ Var,
      DeltaStepQ S (phiQ S t) q ∧
      ProperDeltaNet S q ∧
      Relation.Normal (DeltaStepQ S) q ∧
      ¬ CanonicalNet S q ∧
      RepairedDeltaStepQ S q (phiQ S t') := by
  intro t t'
  obtain ⟨N₁, hstep1, h1⟩ := open_term_step1_concrete hS f
  have hsys1 : InSystem S N₁ := inSystem_of_deltaStep hstep1
  have hfr : ∀ k < ([-1, 0] : List ℤ).length, 6 + k ∉ N₁.nodes := fun k hk ↦ by
    rw [h1.nodes]; simp; omega
  have hvs := validSpec_fvRepSpec (by rw [h1.nodes]; simp) (by rw [h1.nodes]; simp) (by omega)
    h1.k5 h1.k4 h1.m50 hfr
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : DeltaNet Var, N₂ = applySpec N₁ (fvRepSpec 5 4 6 f [-1, 0]) hvs :=
    ⟨_, rfl⟩
  have hrep : RepairedDeltaStep S N₁ N₂ :=
    Or.inr ⟨hsys1, hS, Or.inl ⟨5, 4, 6, 1, f, [-1, 0], by rw [h1.nodes]; simp,
      by rw [h1.nodes]; simp, by omega, h1.k5, h1.k4, h1.m50, hfr, hN₂⟩⟩
  have h2_nodes : N₂.nodes = {0, 3, 6, 7} := by
    rw [hN₂, fvRepSpec2_nodes, h1.nodes]; ext v; simp; omega
  have h2_k : N₂.kind 0 = .root ∧ N₂.kind 3 = .fan ∧ N₂.kind 6 = .fvar f ∧ N₂.kind 7 = .fvar f := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [hN₂, fvRepSpec2_kind]; simp [h1.k0, h1.k3]
  have h2_loops : N₂.loops = 0 := by rw [hN₂, fvRepSpec2_loops, h1.loops]
  have hm2_00 : N₂.mate (0, 0) = (3, 1) := by
    rw [hN₂, fvRepSpec2_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h1.m00]
  have hm2_30 : N₂.mate (3, 0) = (6, 0) := by
    rw [hN₂, fvRepSpec2_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h1.m30]
  have hm2_32 : N₂.mate (3, 2) = (7, 0) := by
    rw [hN₂, fvRepSpec2_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h1.m32]
  have hm2_31 : N₂.mate (3, 1) = (0, 0) := by rw [← hm2_00, N₂.mate_involutive]
  have hm2_60 : N₂.mate (6, 0) = (3, 0) := by rw [← hm2_30, N₂.mate_involutive]
  have hm2_70 : N₂.mate (7, 0) = (3, 2) := by rw [← hm2_32, N₂.mate_involutive]
  obtain ⟨Nt, hNt⟩ : ∃ Nt : DeltaNet Var, Nt = translateTerm S t' := ⟨_, rfl⟩
  have ht_nodes : Nt.nodes = {0, 1, 2, 3} := by
    rw [hNt]; ext v; simp [translateTerm_nodes, buildFrag_app, buildFrag_fvar, t']
  have ht_k : Nt.kind 0 = .root ∧ Nt.kind 1 = .fan ∧ Nt.kind 2 = .fvar f ∧ Nt.kind 3 = .fvar f := by
    refine ⟨by rw [hNt]; simp [translateTerm_kind], ?_, ?_, ?_⟩ <;>
      · rw [hNt]; simp [translateTerm_kind, buildFrag_app, buildFrag_fvar, t', List.find?]
  have ht_loops : Nt.loops = 0 := by rw [hNt]; rfl
  have hmt_00 : Nt.mate (0, 0) = (1, 1) := by
    rw [hNt]; simp [translateTerm_mate, buildFrag_app, buildFrag_fvar, t']
  have hmt_10 : Nt.mate (1, 0) = (2, 0) := by
    rw [hNt]; simp [translateTerm_mate, buildFrag_app, buildFrag_fvar, t']
  have hmt_12 : Nt.mate (1, 2) = (3, 0) := by
    rw [hNt]; simp [translateTerm_mate, buildFrag_app, buildFrag_fvar, t']
  have hmt_11 : Nt.mate (1, 1) = (0, 0) := by rw [← hmt_00, Nt.mate_involutive]
  have hmt_20 : Nt.mate (2, 0) = (1, 0) := by rw [← hmt_10, Nt.mate_involutive]
  have hmt_30 : Nt.mate (3, 0) = (1, 2) := by rw [← hmt_12, Nt.mate_involutive]
  let fwd : ℕ → ℕ := fun v ↦ match v with | 0 => 0 | 3 => 1 | 6 => 2 | 7 => 3 | _ => v
  let bwd : ℕ → ℕ := fun v ↦ match v with | 0 => 0 | 1 => 3 | 2 => 6 | 3 => 7 | _ => v
  have hiso : NetIso N₂ Nt := {
    toFun := fwd
    invFun := bwd
    map_mem := fun v hv ↦ by
      rw [h2_nodes] at hv; rw [ht_nodes]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [fwd]
    inv_mem := fun v hv ↦ by
      rw [ht_nodes] at hv; rw [h2_nodes]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [bwd]
    left_inv := fun v hv ↦ by
      rw [h2_nodes] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> rfl
    right_inv := fun v hv ↦ by
      rw [ht_nodes] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> rfl
    map_kind := fun v hv ↦ by
      rw [h2_nodes] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [fwd, h2_k, ht_k]
    map_mate := fun ⟨v, j⟩ ⟨hv, hj⟩ ↦ by
      rw [h2_nodes] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · simp only [h2_k.1, AgentKind.numPorts_root] at hj
        have hj0 : j = 0 := by omega
        subst hj0; simp [fwd, hm2_00, hmt_00]
      · simp only [h2_k.2.1, AgentKind.numPorts_fan] at hj; interval_cases j <;>
          simp [fwd, hm2_30, hm2_31, hm2_32, hmt_10, hmt_11, hmt_12]
      · simp only [h2_k.2.2.1, AgentKind.numPorts_fvar] at hj
        have hj0 : j = 0 := by omega
        subst hj0; simp [fwd, hm2_60, hmt_20]
      · simp only [h2_k.2.2.2, AgentKind.numPorts_fvar] at hj
        have hj0 : j = 0 := by omega
        subst hj0; simp [fwd, hm2_70, hmt_30]
    map_loops := by rw [ht_loops, h2_loops]
  }
  have hq2 : toNetQ N₂ = phiQ S t' := by
    change toNetQ N₂ = toNetQ (translateTerm S t')
    rw [← hNt]
    exact toNetQ_eq_iff.2 ⟨hiso⟩
  have hstepQ : DeltaStepQ S (phiQ S t) (toNetQ N₁) := ⟨_, N₁, rfl, rfl, hstep1⟩
  exact ⟨toNetQ N₁, hstepQ, ⟨phiQ S t, ⟨t, rfl⟩, Relation.ReflTransGen.single hstepQ⟩,
    openNormalState_normal h1, openNormalState_not_canonical S h1,
    ⟨N₁, N₂, rfl, hq2.symm, hrep⟩⟩

/-! ### Part 3: Refutation 3 — Closed-Term Merge Producing 1-Port Delta-0 Replicator -/

/-- Closed linear term $\lambda f.\, \lambda z.\, f((\lambda x.\, x)\, z) \in \Lambda_L \subseteq
\Lambda_S$. -/
@[expose] def closedMergeCounterTerm {Var : Type u} : Term Var :=
  Term.abs (Term.abs (Term.app (Term.bvar 1) (Term.app (Term.abs (Term.bvar 0)) (Term.bvar 0))))

/-- The $\beta$-normal form $\lambda f.\, \lambda z.\, f\, z \in \Lambda_L \subseteq \Lambda_S$ of
`closedMergeCounterTerm`. -/
@[expose] def closedMergeTargetTerm {Var : Type u} : Term Var :=
  Term.abs (Term.abs (Term.app (Term.bvar 1) (Term.bvar 0)))

/-- `closedMergeCounterTerm` lies in $\Lambda_S$ for every $S \in \{L, A, I, K\}$. -/
theorem closedMergeCounterTerm_inLambda {Var : Type u} [HasFresh Var] (S : Calculus) :
    InLambda S (closedMergeCounterTerm (Var := Var)) := by
  have hL : InLambda .L (closedMergeCounterTerm (Var := Var)) := by
    refine ⟨(Term.lcAt_iff_LC _).1 rfl, ?_⟩
    simp [closedMergeCounterTerm, isCalculusTerm_abs_iff, isCalculusTerm_app_iff]
  cases S with
  | L => exact hL
  | A => exact inLambda_L_imp_A hL
  | I => exact inLambda_L_imp_I hL
  | K => exact inLambda_A_imp_K (inLambda_L_imp_A hL)

/-- `closedMergeTargetTerm` lies in $\Lambda_S$ for every $S \in \{L, A, I, K\}$. -/
theorem closedMergeTargetTerm_inLambda {Var : Type u} [HasFresh Var] (S : Calculus) :
    InLambda S (closedMergeTargetTerm (Var := Var)) := by
  have hL : InLambda .L (closedMergeTargetTerm (Var := Var)) := by
    refine ⟨(Term.lcAt_iff_LC _).1 rfl, ?_⟩
    simp [closedMergeTargetTerm, isCalculusTerm_abs_iff, isCalculusTerm_app_iff]
  cases S with
  | L => exact hL
  | A => exact inLambda_L_imp_A hL
  | I => exact inLambda_L_imp_I hL
  | K => exact inLambda_A_imp_K (inLambda_L_imp_A hL)

private theorem merge11_nodes {Var : Type u} {N : DeltaNet Var} {a b base lA : ℕ} {dA0 dB0 : ℤ}
    (hv : ValidSpec N (unpairedRepMergeSpec a b 0 base lA [dA0] [dB0])) :
    (applySpec N (unpairedRepMergeSpec a b 0 base lA [dA0] [dB0]) hv).nodes =
      (N.nodes \ {a, b}) ∪ {base} := by
  ext v
  simp [applySpec_nodes]

private theorem merge11_kind {Var : Type u} {N : DeltaNet Var} {a b base lA : ℕ} {dA0 dB0 : ℤ}
    (hv : ValidSpec N (unpairedRepMergeSpec a b 0 base lA [dA0] [dB0])) (v : ℕ) :
    (applySpec N (unpairedRepMergeSpec a b 0 base lA [dA0] [dB0]) hv).kind v =
      if v = base then .replicator lA [dA0 + dB0] else N.kind v := by
  simp only [applySpec_kind, unpairedRepMergeSpec_addedNodes, mergedDeltas_eval, List.take_zero,
    List.getD_cons_zero, List.map_cons, List.map_nil, List.nil_append, List.drop_succ_cons,
    List.drop_zero, List.append_nil, List.find?]
  by_cases h : v = base
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem merge11_loops {Var : Type u} {N : DeltaNet Var} {a b base lA : ℕ} {dA0 dB0 : ℤ}
    (hv : ValidSpec N (unpairedRepMergeSpec a b 0 base lA [dA0] [dB0])) :
    (applySpec N (unpairedRepMergeSpec a b 0 base lA [dA0] [dB0]) hv).loops = N.loops := by
  simp [applySpec_loops]

private theorem merge11_mate {Var : Type u} {N : DeltaNet Var} {a b base lA : ℕ} {dA0 dB0 : ℤ}
    (hv : ValidSpec N (unpairedRepMergeSpec a b 0 base lA [dA0] [dB0])) (p : Port) :
    let sw := swapList [((a, 0), (base, 0)), ((b, 1), (base, 1))]
    (applySpec N (unpairedRepMergeSpec a b 0 base lA [dA0] [dB0]) hv).mate p =
      sw (unwireOne (a, 1) (b, 0) N.mate (sw.symm p)) := by
  simp [applySpec_mate, unionWiring_eval, List.range_succ]

private structure ClosedMergeState {Var : Type u} (N₂ : DeltaNet Var) : Prop where
  nodes : N₂.nodes = {0, 1, 2, 3, 8, 9}
  k0 : N₂.kind 0 = .root
  k1 : N₂.kind 1 = .fan
  k2 : N₂.kind 2 = .fan
  k3 : N₂.kind 3 = .fan
  k8 : N₂.kind 8 = .replicator 1 [-1]
  k9 : N₂.kind 9 = .replicator 1 [0]
  loops : N₂.loops = 0
  m00 : N₂.mate (0, 0) = (1, 0)
  m11 : N₂.mate (1, 1) = (2, 0)
  m12 : N₂.mate (1, 2) = (8, 0)
  m81 : N₂.mate (8, 1) = (3, 0)
  m21 : N₂.mate (2, 1) = (3, 1)
  m22 : N₂.mate (2, 2) = (9, 0)
  m91 : N₂.mate (9, 1) = (3, 2)

private theorem closed_merge_two_steps_concrete {Var : Type u} [HasFresh Var] {S : Calculus}
    (hS : S = .I ∨ S = .K) :
    let t₀ := LambdaTerm.ofInLambda (closedMergeCounterTerm_inLambda (Var := Var) S)
    ∃ N₁ N₂ : DeltaNet Var,
      DeltaStep S (translateTerm S t₀) N₁ ∧ DeltaStep S N₁ N₂ ∧ ClosedMergeState N₂ := by
  intro t₀
  have hneL : S ≠ .L := by rcases hS with rfl | rfl <;> simp
  have hneA : S ≠ .A := by rcases hS with rfl | rfl <;> simp
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : DeltaNet Var, N₀ = translateTerm S t₀ := ⟨_, rfl⟩
  have hsys0 : InSystem S N₀ := hN₀ ▸ inSystem_translateTerm S t₀
  have h0_nodes : N₀.nodes = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by
    rw [hN₀]; ext v
    simp [translateTerm_nodes, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA]; omega
  have hk0 : N₀.kind 0 = .root := by rw [hN₀]; simp [translateTerm_kind]
  have hk1 : N₀.kind 1 = .fan := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA, List.find?]
  have hk2 : N₀.kind 2 = .fan := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA, List.find?]
  have hk3 : N₀.kind 3 = .fan := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA, List.find?]
  have hk4 : N₀.kind 4 = .fan := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA, List.find?]
  have hk5 : N₀.kind 5 = .fan := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA, List.find?]
  have hk6 : N₀.kind 6 = .replicator 2 [-1] := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA, List.find?]
  have hk7 : N₀.kind 7 = .replicator 1 [1] := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA, List.find?]
  have hk8 : N₀.kind 8 = .replicator 1 [-1] := by
    rw [hN₀]; simp [translateTerm_kind, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA, List.find?]
  have h0_loops : N₀.loops = 0 := by rw [hN₀]; rfl
  have hm0_00 : N₀.mate (0, 0) = (1, 0) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA]
  have hm0_11 : N₀.mate (1, 1) = (2, 0) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA]
  have hm0_12 : N₀.mate (1, 2) = (8, 0) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA]
  have hm0_81 : N₀.mate (8, 1) = (3, 0) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA]
  have hm0_21 : N₀.mate (2, 1) = (3, 1) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA]
  have hm0_22 : N₀.mate (2, 2) = (7, 0) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA]
  have hm0_71 : N₀.mate (7, 1) = (4, 2) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA]
  have hm0_32 : N₀.mate (3, 2) = (4, 1) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA]
  have hm0_40 : N₀.mate (4, 0) = (5, 0) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA]
  have hm0_52 : N₀.mate (5, 2) = (6, 0) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA]
  have hm0_61 : N₀.mate (6, 1) = (5, 1) := by
    rw [hN₀]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₀,
      closedMergeCounterTerm, hneL, hneA]
  have hm0_41 : N₀.mate (4, 1) = (3, 2) := by rw [← hm0_32, N₀.mate_involutive]
  have hm0_42 : N₀.mate (4, 2) = (7, 1) := by rw [← hm0_71, N₀.mate_involutive]
  have hm0_51 : N₀.mate (5, 1) = (6, 1) := by rw [← hm0_61, N₀.mate_involutive]
  -- Step 1: fanAnn (4, 5)
  have hap1 : IsActivePair N₀ 4 5 :=
    ⟨by rw [h0_nodes]; simp, by rw [h0_nodes]; simp, by omega,
     by simp [hk4], by simp [hk5], hm0_40⟩
  have hvs1 : ValidSpec N₀ (annSpec 4 5 2) :=
    validSpec_annSpec hap1 (by simp [hk4]) (by simp [hk5])
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : DeltaNet Var, N₁ = applySpec N₀ (annSpec 4 5 2) hvs1 := ⟨_, rfl⟩
  have hstep1 : DeltaStep S N₀ N₁ := ⟨.fanAnn, hsys0, trivial, 4, 5, hap1, hk4, hk5, hN₁⟩
  have hsys1 : InSystem S N₁ := inSystem_of_deltaStep hstep1
  have h1_nodes : N₁.nodes = {0, 1, 2, 3, 6, 7, 8} := by
    rw [hN₁, annSpec2_nodes_proj, h0_nodes]; ext v; simp; omega
  have h1_kind : ∀ v, N₁.kind v = N₀.kind v := fun v ↦ by rw [hN₁, annSpec2_kind_proj]
  have h1_loops : N₁.loops = 0 := by
    rw [hN₁, annSpec2_loops_proj]
    simp [glueOne_snd_eval, glueOne_fst_eval, unwireOne_eval, hm0_41, hm0_51, hm0_42, h0_loops]
  have hm1_00 : N₁.mate (0, 0) = (1, 0) := by
    rw [hN₁, annSpec2_mate_proj]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_41, hm0_51, hm0_42, hm0_52, hm0_00]
  have hm1_11 : N₁.mate (1, 1) = (2, 0) := by
    rw [hN₁, annSpec2_mate_proj]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_41, hm0_51, hm0_42, hm0_52, hm0_11]
  have hm1_12 : N₁.mate (1, 2) = (8, 0) := by
    rw [hN₁, annSpec2_mate_proj]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_41, hm0_51, hm0_42, hm0_52, hm0_12]
  have hm1_81 : N₁.mate (8, 1) = (3, 0) := by
    rw [hN₁, annSpec2_mate_proj]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_41, hm0_51, hm0_42, hm0_52, hm0_81]
  have hm1_21 : N₁.mate (2, 1) = (3, 1) := by
    rw [hN₁, annSpec2_mate_proj]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_41, hm0_51, hm0_42, hm0_52, hm0_21]
  have hm1_22 : N₁.mate (2, 2) = (7, 0) := by
    rw [hN₁, annSpec2_mate_proj]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_41, hm0_51, hm0_42, hm0_52, hm0_22]
  have hm1_71 : N₁.mate (7, 1) = (6, 0) := by
    rw [hN₁, annSpec2_mate_proj]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_41, hm0_51, hm0_42, hm0_52]
  have hm1_61 : N₁.mate (6, 1) = (3, 2) := by
    rw [hN₁, annSpec2_mate_proj]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_41, hm0_51, hm0_42, hm0_52]
  clear hN₁ hvs1 hap1
  -- Step 2: unpairedRepMerge (7, 6) at idx = 0 with base = 9
  have hvs2 : ValidSpec N₁ (unpairedRepMergeSpec 7 6 0 9 1 [1] [-1]) :=
    validSpec_unpairedRepMergeSpec (by rw [h1_nodes]; simp) (by rw [h1_nodes]; simp)
      (by omega) (by rw [h1_kind, hk7]) (by rw [h1_kind, hk6]) (by simp) hm1_71
      (by rw [h1_nodes]; simp)
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : DeltaNet Var,
      N₂ = applySpec N₁ (unpairedRepMergeSpec 7 6 0 9 1 [1] [-1]) hvs2 := ⟨_, rfl⟩
  have hstep2 : DeltaStep S N₁ N₂ :=
    ⟨.unpairedRepMerge, hsys1, hS, 7, 6, 0, 9, 1, 2, [1], [-1],
      by rw [h1_nodes]; simp, by rw [h1_nodes]; simp, by omega,
      by rw [h1_kind, hk7], by rw [h1_kind, hk6], by simp, hm1_71, by simp,
      by rw [h1_nodes]; simp, hN₂⟩
  rw [← hN₀]
  refine ⟨N₁, N₂, hstep1, hstep2, {
    nodes := by rw [hN₂, merge11_nodes, h1_nodes]; ext v; simp; omega
    k0 := by rw [hN₂, merge11_kind]; simp [h1_kind, hk0]
    k1 := by rw [hN₂, merge11_kind]; simp [h1_kind, hk1]
    k2 := by rw [hN₂, merge11_kind]; simp [h1_kind, hk2]
    k3 := by rw [hN₂, merge11_kind]; simp [h1_kind, hk3]
    k8 := by rw [hN₂, merge11_kind]; simp [h1_kind, hk8]
    k9 := by rw [hN₂, merge11_kind]; simp
    loops := by rw [hN₂, merge11_loops, h1_loops]
    m00 := by rw [hN₂, merge11_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_00]
    m11 := by rw [hN₂, merge11_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_11]
    m12 := by rw [hN₂, merge11_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_12]
    m81 := by rw [hN₂, merge11_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_81]
    m21 := by rw [hN₂, merge11_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_21]
    m22 := by rw [hN₂, merge11_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_22]
    m91 := by rw [hN₂, merge11_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_61]
  }⟩

private theorem closedMergeState_normal {Var : Type u} {S : Calculus} {N₂ : DeltaNet Var}
    (h2 : ClosedMergeState N₂) : Relation.Normal (DeltaStepQ S) (toNetQ N₂) := by
  rintro ⟨q', M₁, M₂, hq, _, rk, _, _, hbody⟩
  obtain ⟨e⟩ := toNetQ_eq_iff.1 hq
  have hm10 : N₂.mate (1, 0) = (0, 0) := by rw [← h2.m00, N₂.mate_involutive]
  have hm20 : N₂.mate (2, 0) = (1, 1) := by rw [← h2.m11, N₂.mate_involutive]
  have hm80 : N₂.mate (8, 0) = (1, 2) := by rw [← h2.m12, N₂.mate_involutive]
  have hm30 : N₂.mate (3, 0) = (8, 1) := by rw [← h2.m81, N₂.mate_involutive]
  have hm31 : N₂.mate (3, 1) = (2, 1) := by rw [← h2.m21, N₂.mate_involutive]
  have hm90 : N₂.mate (9, 0) = (2, 2) := by rw [← h2.m22, N₂.mate_involutive]
  have hno_era : ∀ v ∈ M₁.nodes, M₁.kind v ≠ .eraser := by
    intro v hv hke
    have hu := e.inv_mem v hv
    have hk := e.map_kind (e.invFun v) hu
    rw [e.right_inv v hv, hke] at hk
    rw [h2.nodes] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h | h | h | h <;> rw [h] at hk
    · rw [h2.k0] at hk; cases hk
    · rw [h2.k1] at hk; cases hk
    · rw [h2.k2] at hk; cases hk
    · rw [h2.k3] at hk; cases hk
    · rw [h2.k8] at hk; cases hk
    · rw [h2.k9] at hk; cases hk
  have hno_ap : ∀ a b, ¬ IsActivePair M₁ a b := by
    intro a b hap
    have hu := e.inv_mem a hap.1
    have hka := e.map_kind (e.invFun a) hu
    rw [e.right_inv a hap.1] at hka
    have hm := e.map_mate (e.invFun a, 0)
      ⟨hu, by rw [← hka]; cases M₁.kind a <;> simp⟩
    rw [e.right_inv a hap.1, hap.2.2.2.2.2] at hm
    rw [h2.nodes] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h | h | h | h
    · rw [h, h2.k0] at hka
      have hag := hap.2.2.2.1; rw [hka] at hag; simp at hag
    · rw [h, hm10] at hm
      have hb0 : b = e.toFun 0 := congrArg Prod.fst hm
      have hkb := e.map_kind 0 (by rw [h2.nodes]; simp)
      rw [← hb0, h2.k0] at hkb
      have hag := hap.2.2.2.2.1; rw [hkb] at hag; simp at hag
    · rw [h, hm20] at hm; have := congrArg Prod.snd hm; dsimp only at this; omega
    · rw [h, hm30] at hm; have := congrArg Prod.snd hm; dsimp only at this; omega
    · rw [h, hm80] at hm; have := congrArg Prod.snd hm; dsimp only at this; omega
    · rw [h, hm90] at hm; have := congrArg Prod.snd hm; dsimp only at this; omega
  cases rk with
  | fanAnn => obtain ⟨a, b, hap, _, _, _⟩ := hbody; exact hno_ap a b hap
  | eraAnn => obtain ⟨a, b, hap, _, _, _⟩ := hbody; exact hno_ap a b hap
  | repAnn => obtain ⟨a, b, _, _, hap, _, _, _⟩ := hbody; exact hno_ap a b hap
  | fanEra => obtain ⟨a, b, _, hap, _, _, _, _⟩ := hbody; exact hno_ap a b hap
  | repEra => obtain ⟨a, b, _, _, _, hap, _, _, _, _⟩ := hbody; exact hno_ap a b hap
  | fanRep => obtain ⟨a, b, _, _, _, hap, _, _, _, _⟩ := hbody; exact hno_ap a b hap
  | repRep => obtain ⟨a, b, _, _, _, _, _, hap, _, _, _, _, _, _⟩ := hbody; exact hno_ap a b hap
  | fanDecay => obtain ⟨_, e', _, _, he', _, _, hke, _, _, _, _⟩ := hbody; exact hno_era e' he' hke
  | fvarEra => obtain ⟨_, e', _, _, he', _, _, hke, _, _⟩ := hbody; exact hno_era e' he' hke
  | partialRepDecay =>
    obtain ⟨_, e', _, _, _, _, _, he', _, _, hke, _, _, _, _, _⟩ := hbody
    exact hno_era e' he' hke
  | completeRepDecay =>
    obtain ⟨r, eras, _, l, ds, hv, _⟩ := hbody
    have hu := e.inv_mem r hv.r_mem
    have hk := e.map_kind (e.invFun r) hu
    rw [e.right_inv r hv.r_mem, hv.r_kind] at hk
    rw [h2.nodes] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    have hlen : eras.length = 1 := by
      rcases hu with h | h | h | h | h | h <;> rw [h] at hk
      · rw [h2.k0] at hk; cases hk
      · rw [h2.k1] at hk; cases hk
      · rw [h2.k2] at hk; cases hk
      · rw [h2.k3] at hk; cases hk
      · rw [h2.k8] at hk; injection hk with _ hds; rw [hv.eras_len, hds]; rfl
      · rw [h2.k9] at hk; injection hk with _ hds; rw [hv.eras_len, hds]; rfl
    have he0 : eras[0]'(by omega) ∈ eras := List.getElem_mem (by omega)
    exact hno_era _ (hv.eras_kind _ he0).1 (hv.eras_kind _ he0).2
  | auxFanRep =>
    obtain ⟨fa, r, _, l, ds, hfa, hr, _, hkfa, hkr, hm_fr, _, _⟩ := hbody
    have hu := e.inv_mem fa hfa
    have hku := e.map_kind (e.invFun fa) hu
    rw [e.right_inv fa hfa, hkfa] at hku
    have hm := e.map_mate (e.invFun fa, 1)
      ⟨hu, by rw [← hku]; simp⟩
    rw [e.right_inv fa hfa, hm_fr] at hm
    rw [h2.nodes] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h | h | h | h
    · rw [h, h2.k0] at hku; cases hku
    · rw [h, h2.m11] at hm
      have hr2 : r = e.toFun 2 := congrArg Prod.fst hm
      have hkr' := e.map_kind 2 (by rw [h2.nodes]; simp)
      rw [← hr2, hkr, h2.k2] at hkr'; cases hkr'
    · rw [h, h2.m21] at hm; have := congrArg Prod.snd hm; dsimp only at this; omega
    · rw [h, hm31] at hm; have := congrArg Prod.snd hm; dsimp only at this; omega
    · rw [h, h2.k8] at hku; cases hku
    · rw [h, h2.k9] at hku; cases hku
  | unpairedRepMerge =>
    obtain ⟨a, b, idx, _, lA, lB, dA, dB, ha, hb, _, hka, hkb, hidx, hm_ab, _, _, _⟩ := hbody
    have hu := e.inv_mem a ha
    have hku := e.map_kind (e.invFun a) hu
    rw [e.right_inv a ha, hka] at hku
    rw [h2.nodes] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h | h | h | h
    · rw [h, h2.k0] at hku; cases hku
    · rw [h, h2.k1] at hku; cases hku
    · rw [h, h2.k2] at hku; cases hku
    · rw [h, h2.k3] at hku; cases hku
    · rw [h, h2.k8] at hku; injection hku with _ hdA
      have hidx0 : idx = 0 := by
        rw [hdA] at hidx; simp only [List.length_cons, List.length_nil] at hidx; omega
      subst hidx0
      have hm := e.map_mate (8, 1) ⟨by rw [h2.nodes]; simp, by simp [h2.k8]⟩
      rw [h2.m81] at hm
      rw [← h, e.right_inv a ha, hm_ab] at hm
      have hb3 : b = e.toFun 3 := congrArg Prod.fst hm
      have hkb' := e.map_kind 3 (by rw [h2.nodes]; simp)
      rw [← hb3, hkb, h2.k3] at hkb'; cases hkb'
    · rw [h, h2.k9] at hku; injection hku with _ hdA
      have hidx0 : idx = 0 := by
        rw [hdA] at hidx; simp only [List.length_cons, List.length_nil] at hidx; omega
      subst hidx0
      have hm := e.map_mate (9, 1) ⟨by rw [h2.nodes]; simp, by simp [h2.k9]⟩
      rw [h2.m91] at hm
      rw [← h, e.right_inv a ha, hm_ab] at hm
      have := congrArg Prod.snd hm; dsimp only at this; omega

private theorem closedMergeState_not_canonical {Var : Type u} [HasFresh Var] (S : Calculus)
    {N₂ : DeltaNet Var} (h2 : ClosedMergeState N₂) : ¬ CanonicalNet S (toNetQ N₂) := by
  rintro ⟨u, hu⟩
  obtain ⟨e⟩ := toNetQ_eq_iff.1 hu
  have hk9 := e.map_kind 9 (by rw [h2.nodes]; simp)
  rw [h2.k9] at hk9
  exact translateTerm_no_unit_zero_rep S u hk9

/-- **Refutation 3 (Closed-term merge producing 1-port delta-0 replicator in literal
$\Delta I$ / $\Delta K$, `main.tex:596, 763, 777-778, 782, 847-849`)**: for $S \in \{I, K\}$, the
closed term $\lambda f.\, \lambda z.\, f((\lambda x.\, x)\, z) \in \Lambda_L \subseteq \Lambda_S$
reduces in two literal `DeltaStepQ S` steps (`fanAnn`, then `unpairedRepMerge`) to a proper,
`DeltaStepQ S`-normal, non-canonical net containing a 1-port delta-0 replicator. -/
theorem closed_merge_unit_delta_zero_IK {Var : Type u} [HasFresh Var] {S : Calculus}
    (hS : S = .I ∨ S = .K) :
    let t₀ := LambdaTerm.ofInLambda (closedMergeCounterTerm_inLambda (Var := Var) S)
    ∃ q : DeltaNetQ Var,
      Relation.RelatesInSteps (DeltaStepQ S) (phiQ S t₀) q 2 ∧
      ProperDeltaNet S q ∧
      Relation.Normal (DeltaStepQ S) q ∧
      ¬ CanonicalNet S q := by
  intro t₀
  obtain ⟨N₁, N₂, h1, h2, hs2⟩ := closed_merge_two_steps_concrete (Var := Var) hS
  have hq1 : DeltaStepQ S (phiQ S t₀) (toNetQ N₁) := ⟨_, N₁, rfl, rfl, h1⟩
  have hq2 : DeltaStepQ S (toNetQ N₁) (toNetQ N₂) := ⟨N₁, N₂, rfl, rfl, h2⟩
  have hsteps : Relation.RelatesInSteps (DeltaStepQ S) (phiQ S t₀) (toNetQ N₂) 2 :=
    Relation.RelatesInSteps.head _ (toNetQ N₁) _ 1 hq1
      (Relation.RelatesInSteps.head _ (toNetQ N₂) _ 0 hq2 (Relation.RelatesInSteps.refl _))
  have hrt : Relation.ReflTransGen (DeltaStepQ S) (phiQ S t₀) (toNetQ N₂) :=
    Relation.ReflTransGen.head hq1 (Relation.ReflTransGen.single hq2)
  exact ⟨toNetQ N₂, hsteps, ⟨phiQ S t₀, ⟨t₀, rfl⟩, hrt⟩,
    closedMergeState_normal hs2, closedMergeState_not_canonical S hs2⟩

/-- **Sharp repair 3 (Eliminating 1-port delta-0 replicators restores canonicity)**: augmenting
literal $\Delta I$/$\Delta K$ with `elimUnitZeroRepNet` reduces the closed-term normal form from
`closed_merge_unit_delta_zero_IK` in one `RepairedDeltaStepQ S` step directly to
$\phi_S(\lambda f.\, \lambda z.\, f\, z) \in \Delta_S^c$. -/
theorem closed_merge_repaired_with_elimUnitZero {Var : Type u} [HasFresh Var] {S : Calculus}
    (hS : S = .I ∨ S = .K) :
    let t₀ := LambdaTerm.ofInLambda (closedMergeCounterTerm_inLambda (Var := Var) S)
    let t₁ := LambdaTerm.ofInLambda (closedMergeTargetTerm_inLambda (Var := Var) S)
    ∃ q : DeltaNetQ Var,
      Relation.RelatesInSteps (DeltaStepQ S) (phiQ S t₀) q 2 ∧
      ProperDeltaNet S q ∧
      Relation.Normal (DeltaStepQ S) q ∧
      ¬ CanonicalNet S q ∧
      RepairedDeltaStepQ S q (phiQ S t₁) := by
  intro t₀ t₁
  have hneL : S ≠ .L := by rcases hS with rfl | rfl <;> simp
  have hneA : S ≠ .A := by rcases hS with rfl | rfl <;> simp
  obtain ⟨N₁, N₂, h1, h2, hs2⟩ := closed_merge_two_steps_concrete (Var := Var) hS
  have hsys2 : InSystem S N₂ := inSystem_of_deltaStep h2
  have hr9 : 9 ∈ N₂.nodes := by rw [hs2.nodes]; simp
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : DeltaNet Var, N₃ = elimUnitZeroRepNet N₂ hr9 hs2.k9 := ⟨_, rfl⟩
  have hrep : RepairedDeltaStep S N₂ N₃ :=
    Or.inr ⟨hsys2, hS, Or.inr ⟨9, 1, hr9, hs2.k9, hN₃⟩⟩
  have hm2_90 : N₂.mate (9, 0) = (2, 2) := by rw [← hs2.m22, N₂.mate_involutive]
  have h3_nodes : N₃.nodes = {0, 1, 2, 3, 8} := by
    rw [hN₃, elimUnitZeroRepNet_nodes, hs2.nodes]; ext v; simp; omega
  have h3_kind : ∀ v, N₃.kind v = N₂.kind v := fun v ↦ by rw [hN₃, elimUnitZeroRepNet_kind]
  have h3_loops : N₃.loops = 0 := by
    rw [hN₃, elimUnitZeroRepNet_loops]; simp [glueOne_snd_eval, hm2_90, hs2.loops]
  have hm3_00 : N₃.mate (0, 0) = (1, 0) := by
    rw [hN₃, elimUnitZeroRepNet_mate]; simp [glueOne_fst_eval, hm2_90, hs2.m91, hs2.m00]
  have hm3_11 : N₃.mate (1, 1) = (2, 0) := by
    rw [hN₃, elimUnitZeroRepNet_mate]; simp [glueOne_fst_eval, hm2_90, hs2.m91, hs2.m11]
  have hm3_12 : N₃.mate (1, 2) = (8, 0) := by
    rw [hN₃, elimUnitZeroRepNet_mate]; simp [glueOne_fst_eval, hm2_90, hs2.m91, hs2.m12]
  have hm3_81 : N₃.mate (8, 1) = (3, 0) := by
    rw [hN₃, elimUnitZeroRepNet_mate]; simp [glueOne_fst_eval, hm2_90, hs2.m91, hs2.m81]
  have hm3_21 : N₃.mate (2, 1) = (3, 1) := by
    rw [hN₃, elimUnitZeroRepNet_mate]; simp [glueOne_fst_eval, hm2_90, hs2.m91, hs2.m21]
  have hm3_22 : N₃.mate (2, 2) = (3, 2) := by
    rw [hN₃, elimUnitZeroRepNet_mate]; simp [glueOne_fst_eval, hm2_90, hs2.m91]
  have hm3_10 : N₃.mate (1, 0) = (0, 0) := by rw [← hm3_00, N₃.mate_involutive]
  have hm3_20 : N₃.mate (2, 0) = (1, 1) := by rw [← hm3_11, N₃.mate_involutive]
  have hm3_80 : N₃.mate (8, 0) = (1, 2) := by rw [← hm3_12, N₃.mate_involutive]
  have hm3_30 : N₃.mate (3, 0) = (8, 1) := by rw [← hm3_81, N₃.mate_involutive]
  have hm3_31 : N₃.mate (3, 1) = (2, 1) := by rw [← hm3_21, N₃.mate_involutive]
  have hm3_32 : N₃.mate (3, 2) = (2, 2) := by rw [← hm3_22, N₃.mate_involutive]
  obtain ⟨Nt, hNt⟩ : ∃ Nt : DeltaNet Var, Nt = translateTerm S t₁ := ⟨_, rfl⟩
  have ht_nodes : Nt.nodes = {0, 1, 2, 3, 4} := by
    rw [hNt]; ext v
    simp [translateTerm_nodes, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₁,
      closedMergeTargetTerm, hneL, hneA]; omega
  have ht_k : Nt.kind 0 = .root ∧ Nt.kind 1 = .fan ∧ Nt.kind 2 = .fan ∧ Nt.kind 3 = .fan ∧
      Nt.kind 4 = .replicator 1 [-1] := by
    refine ⟨by rw [hNt]; simp [translateTerm_kind], ?_, ?_, ?_, ?_⟩ <;>
      · rw [hNt]; simp [translateTerm_kind, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₁,
          closedMergeTargetTerm, hneL, hneA, List.find?]
  have ht_loops : Nt.loops = 0 := by rw [hNt]; rfl
  have hmt_00 : Nt.mate (0, 0) = (1, 0) := by
    rw [hNt]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₁,
      closedMergeTargetTerm, hneL, hneA]
  have hmt_11 : Nt.mate (1, 1) = (2, 0) := by
    rw [hNt]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₁,
      closedMergeTargetTerm, hneL, hneA]
  have hmt_12 : Nt.mate (1, 2) = (4, 0) := by
    rw [hNt]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₁,
      closedMergeTargetTerm, hneL, hneA]
  have hmt_41 : Nt.mate (4, 1) = (3, 0) := by
    rw [hNt]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₁,
      closedMergeTargetTerm, hneL, hneA]
  have hmt_21 : Nt.mate (2, 1) = (3, 1) := by
    rw [hNt]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₁,
      closedMergeTargetTerm, hneL, hneA]
  have hmt_22 : Nt.mate (2, 2) = (3, 2) := by
    rw [hNt]; simp [translateTerm_mate, buildFrag_abs, buildFrag_app, buildFrag_bvar, t₁,
      closedMergeTargetTerm, hneL, hneA]
  have hmt_10 : Nt.mate (1, 0) = (0, 0) := by rw [← hmt_00, Nt.mate_involutive]
  have hmt_20 : Nt.mate (2, 0) = (1, 1) := by rw [← hmt_11, Nt.mate_involutive]
  have hmt_40 : Nt.mate (4, 0) = (1, 2) := by rw [← hmt_12, Nt.mate_involutive]
  have hmt_30 : Nt.mate (3, 0) = (4, 1) := by rw [← hmt_41, Nt.mate_involutive]
  have hmt_31 : Nt.mate (3, 1) = (2, 1) := by rw [← hmt_21, Nt.mate_involutive]
  have hmt_32 : Nt.mate (3, 2) = (2, 2) := by rw [← hmt_22, Nt.mate_involutive]
  let fwd : ℕ → ℕ := fun v ↦ match v with | 8 => 4 | _ => v
  let bwd : ℕ → ℕ := fun v ↦ match v with | 4 => 8 | _ => v
  have hiso : NetIso N₃ Nt := {
    toFun := fwd
    invFun := bwd
    map_mem := fun v hv ↦ by
      rw [h3_nodes] at hv; rw [ht_nodes]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [fwd]
    inv_mem := fun v hv ↦ by
      rw [ht_nodes] at hv; rw [h3_nodes]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [bwd]
    left_inv := fun v hv ↦ by
      rw [h3_nodes] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> rfl
    right_inv := fun v hv ↦ by
      rw [ht_nodes] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> rfl
    map_kind := fun v hv ↦ by
      rw [h3_nodes] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        simp [fwd, h3_kind, hs2.k0, hs2.k1, hs2.k2, hs2.k3, hs2.k8, ht_k]
    map_mate := fun ⟨v, j⟩ ⟨hv, hj⟩ ↦ by
      rw [h3_nodes] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · simp only [h3_kind, hs2.k0, AgentKind.numPorts_root] at hj
        have hj0 : j = 0 := by omega
        subst hj0; simp [fwd, hm3_00, hmt_00]
      · simp only [h3_kind, hs2.k1, AgentKind.numPorts_fan] at hj; interval_cases j <;>
          simp [fwd, hm3_10, hm3_11, hm3_12, hmt_10, hmt_11, hmt_12]
      · simp only [h3_kind, hs2.k2, AgentKind.numPorts_fan] at hj; interval_cases j <;>
          simp [fwd, hm3_20, hm3_21, hm3_22, hmt_20, hmt_21, hmt_22]
      · simp only [h3_kind, hs2.k3, AgentKind.numPorts_fan] at hj; interval_cases j <;>
          simp [fwd, hm3_30, hm3_31, hm3_32, hmt_30, hmt_31, hmt_32]
      · simp only [h3_kind, hs2.k8, AgentKind.numPorts_replicator, List.length_cons,
          List.length_nil] at hj
        have hj2 : j < 2 := by omega
        interval_cases j <;> simp [fwd, hm3_80, hm3_81, hmt_40, hmt_41]
    map_loops := by rw [ht_loops, h3_loops]
  }
  have hq3 : toNetQ N₃ = phiQ S t₁ := by
    change toNetQ N₃ = toNetQ (translateTerm S t₁)
    rw [← hNt]
    exact toNetQ_eq_iff.2 ⟨hiso⟩
  have hq1 : DeltaStepQ S (phiQ S t₀) (toNetQ N₁) := ⟨_, N₁, rfl, rfl, h1⟩
  have hq2 : DeltaStepQ S (toNetQ N₁) (toNetQ N₂) := ⟨N₁, N₂, rfl, rfl, h2⟩
  have hsteps : Relation.RelatesInSteps (DeltaStepQ S) (phiQ S t₀) (toNetQ N₂) 2 :=
    Relation.RelatesInSteps.head _ (toNetQ N₁) _ 1 hq1
      (Relation.RelatesInSteps.head _ (toNetQ N₂) _ 0 hq2 (Relation.RelatesInSteps.refl _))
  have hrt : Relation.ReflTransGen (DeltaStepQ S) (phiQ S t₀) (toNetQ N₂) :=
    Relation.ReflTransGen.head hq1 (Relation.ReflTransGen.single hq2)
  exact ⟨toNetQ N₂, hsteps, ⟨phiQ S t₀, ⟨t₀, rfl⟩, hrt⟩, closedMergeState_normal hs2,
    closedMergeState_not_canonical S hs2, ⟨N₂, N₃, rfl, hq3.symm, hrep⟩⟩

/-! ### Part 4: Unconditional Non-Degenerate Ground Witnesses on `Var = ℕ` -/

/-- Unconditional ground witness on `Var = ℕ` for $\Delta L$-Nets: the linear redex
$(\lambda x.\, x)(\lambda y.\, y)$ reduces in one $\Delta L$-interaction to $\phi_L(\lambda x.\, x)$
and `omegaL` maps it to the distinct $\beta$-normal form $\lambda x.\, x$. -/
theorem nonvacuity_delta_L_linearRedex :
    let tRed : LambdaTerm .L ℕ := LambdaTerm.ofInLambda (linearRedexTerm_inLambda_L (Var := ℕ))
    let tId : LambdaTerm .L ℕ := LambdaTerm.ofInLambda (idTerm_inLambda_L (Var := ℕ))
    tRed ≠ tId ∧
    CoreStepQ .L (phiQ .L tRed) (phiQ .L tId) ∧
    phiInv .L (omegaL ⟨phiQ .L tRed, canonical_imp_properCore ⟨tRed, rfl⟩⟩) = tId := by
  intro tRed tId
  have hne : tRed ≠ tId := fun h ↦ by
    have ht : (linearRedexTerm (Var := ℕ)) = idTerm := congrArg LambdaTerm.term h
    simp [linearRedexTerm_eq, idTerm_eq] at ht
  have hstep : CoreStepQ .L (phiQ .L tRed) (phiQ .L tId) :=
    (coreStepQ_L_iff_fullBeta tRed (phiQ .L tId)).2 ⟨tId, linearRedexTerm_beta_step, rfl⟩
  have hbn : BetaNormal tId.term := by
    rintro ⟨u, hs⟩
    cases hs with
    | base hb => cases hb
    | @abs _ body' L hsub =>
      obtain ⟨x, hx⟩ := fresh_exists L
      have hsx : Term.fvar x ⭢βᶠ (body' ^ Term.fvar x) := by
        simpa [tId, idTerm_eq, term_open_eq_openRec, term_openRec_bvar] using hsub x hx
      cases hsx with | base hb => cases hb
  have hnorm : Relation.Normal (CoreStepQ .L) (phiQ .L tId) :=
    (normal_coreStepQ_phiQ_iff .L tId).2 hbn
  have homega : omegaL ⟨phiQ .L tRed, canonical_imp_properCore ⟨tRed, rfl⟩⟩ =
      ⟨phiQ .L tId, ⟨tId, rfl⟩⟩ :=
    (omegaL_unique ⟨phiQ .L tRed, canonical_imp_properCore ⟨tRed, rfl⟩⟩
      ⟨phiQ .L tId, ⟨tId, rfl⟩⟩ (Relation.ReflTransGen.single hstep) hnorm).symm
  refine ⟨hne, hstep, ?_⟩
  apply phiQ_injective .L
  rw [phiQ_phiInv .L, homega]

/-- Unconditional ground witness on `Var = ℕ` for $\Delta A$-Nets: the non-relevant affine term
$K = \lambda x.\, \lambda y.\, x \in \Lambda_A \setminus \Lambda_I$ is canonical, proper, fixed by
$\Psi_A$, and accompanied by a non-canonical proper core $\Delta A$-net. -/
theorem nonvacuity_delta_A_kComb :
    let tK : LambdaTerm .A ℕ := LambdaTerm.ofInLambda (kCombTerm_inLambda_A (Var := ℕ))
    ¬ InLambda .I tK.term ∧
    phiInv .A (psiA ⟨phiQ .A tK, canonical_A_imp_properDeltaA ⟨tK, rfl⟩⟩) = tK ∧
    ∃ q : DeltaNetQ ℕ, ProperCoreNet .A q ∧ ¬ CanonicalNet .A q := by
  intro tK
  refine ⟨kCombTerm_not_inLambda_I, ?_, ?_⟩
  · apply phiQ_injective .A
    rw [phiQ_phiInv .A, psiA_phiQ]
  · obtain ⟨q, hp, _, hnc⟩ := exists_properCore_A_not_canonical (Var := ℕ)
    exact ⟨q, hp, hnc⟩

/-- Unconditional ground witness on `Var = ℕ` for $\Delta I$-Nets: $\phi_I(\Omega)$ cycles back to
itself in 6 core steps and witnesses non-termination of core $\Delta I$-Nets. -/
theorem nonvacuity_delta_I_omega_cycle :
    let tΩ : LambdaTerm .I ℕ := LambdaTerm.ofInLambda (omegaTerm_inLambda_I (Var := ℕ))
    Relation.RelatesInSteps (CoreStepQ .I) (phiQ .I tΩ) (phiQ .I tΩ) 6 ∧
    ¬ Relation.Normalizable (CoreStepQ .I) (phiQ .I tΩ) ∧
    ¬ Relation.Terminating (CoreStepQ .I (Var := ℕ)) :=
  ⟨omega_six_step_cycle_core_I (Var := ℕ), omega_not_normalizable_core_I (Var := ℕ),
    not_terminating_coreStepQ_I (Var := ℕ)⟩

/-- Unconditional ground witness on `Var = ℕ` simultaneously inhabiting all three source-paper
refutations and their sharp repairs on non-degenerate terms and nets. -/
theorem nonvacuity_all_three_refutations :
    (Set.range (fun q : { q : DeltaNetQ ℕ // ProperCoreNet .L q } ↦ phiInv .L (omegaL q)) ≠
        Set.univ) ∧
    (∃ q : DeltaNetQ ℕ, ProperDeltaNet .I q ∧ Relation.Normal (DeltaStepQ .I) q ∧
        ¬ CanonicalNet .I q ∧
        RepairedDeltaStepQ .I q
          (phiQ .I (LambdaTerm.ofInLambda (fvarAppSelf_inLambda (Var := ℕ) .I 0)))) ∧
    (∃ q : DeltaNetQ ℕ, ProperDeltaNet .K q ∧ Relation.Normal (DeltaStepQ .K) q ∧
        ¬ CanonicalNet .K q ∧
        RepairedDeltaStepQ .K q
          (phiQ .K (LambdaTerm.ofInLambda (closedMergeTargetTerm_inLambda (Var := ℕ) .K)))) := by
  refine ⟨projection_theorem_literal_false_core (Var := ℕ) .L omegaL omegaL_normal, ?_, ?_⟩
  · obtain ⟨q, _, hprop, hnorm, hnc, hrep⟩ :=
      open_term_repaired_with_fvRep (Var := ℕ) (S := .I) (Or.inl rfl) 0
    exact ⟨q, hprop, hnorm, hnc, hrep⟩
  · obtain ⟨q, _, hprop, hnorm, hnc, hrep⟩ :=
      closed_merge_repaired_with_elimUnitZero (Var := ℕ) (S := .K) (Or.inr rfl)
    exact ⟨q, hprop, hnorm, hnc, hrep⟩

end Papers.arxiv_2505_20314
