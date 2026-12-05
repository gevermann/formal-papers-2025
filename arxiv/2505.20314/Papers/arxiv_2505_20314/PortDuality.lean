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

public import Papers.arxiv_2505_20314.Readback

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Port Polarity Duality in $\Delta$-Nets (`arXiv:2505.20314`)

This module formalizes the parent/child port polarity duality of Section 3 (`main.tex:607-615`):
every wire in a canonical or proper core $\Delta$-net connects a parent port to a child port,
all canonical replicators are fan-ins, and every fan–replicator commutation produces one fan-in
and one fan-out replicator.

## Main definitions

- `Polarity`, `Polarity.dual`, `NodeRole`, `NodeRole.matchesKind`, `NodeRole.portPolarity`.
- `HasPortDualityWith`, `HasPortDuality`.

## Main results

- `hasPortDuality_translateTerm`: canonical nets satisfy port polarity duality with all
  replicators being fan-ins (`main.tex:608, 611`).
- `hasPortDuality_applySpec`, `hasPortDuality_of_coreStep`, `hasPortDuality_of_properCore`:
  port polarity duality is preserved under core interactions (`main.tex:608`).
- `fanRep_produces_fanIn_and_fanOut`: every fan–replicator commutation yields one fan-in and
  one fan-out replicator (`main.tex:614`).
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped

universe u



/-- Port polarity in a $\Delta$-net (`main.tex:607-615`): every wire connects a parent port to
a child port. -/
inductive Polarity : Type
  /-- Parent port (pointing upward toward a consumer or variable owner). -/
  | parent
  /-- Child port (pointing downward toward a subterm or argument). -/
  | child
  deriving DecidableEq, Repr

/-- Opposite port polarity. -/
@[expose] def Polarity.dual : Polarity → Polarity
  | .parent => .child
  | .child => .parent

@[simp] theorem Polarity.dual_dual (p : Polarity) : p.dual.dual = p := by
  cases p <;> rfl

/-- Orientation role of a node in a $\Delta$-net, determining the polarity of each of its ports
without storing labels inside `AgentKind` (`main.tex:606-615`). -/
inductive NodeRole : Type
  /-- Interface root node: port `0` is a child port. -/
  | rootRole
  /-- Interface free-variable node: port `0` is a parent port. -/
  | fvarRole
  /-- Abstraction fan ($\lambda$): `(0 ↦ parent, 1 ↦ child, 2 ↦ parent)`. -/
  | lamRole
  /-- Application fan ($@$): `(0 ↦ child, 1 ↦ parent, 2 ↦ child)`. -/
  | appRole
  /-- Child-facing eraser (e.g., canonical unused-variable eraser): port `0 ↦ child`. -/
  | eraChild
  /-- Parent-facing eraser (created during erasure propagation): port `0 ↦ parent`. -/
  | eraParent
  /-- Fan-in replicator (canonical sharing): `0 ↦ child`, auxiliary ports `i + 1 ↦ parent`. -/
  | repIn
  /-- Fan-out replicator (created by fan–replicator commutation): `0 ↦ parent`, `i + 1 ↦ child`. -/
  | repOut
  deriving DecidableEq, Repr

/-- Compatibility between a node role and an `AgentKind`. -/
@[expose] def NodeRole.matchesKind {Var : Type u} : NodeRole → AgentKind Var → Prop
  | .rootRole, .root => True
  | .fvarRole, .fvar _ => True
  | .lamRole, .fan => True
  | .appRole, .fan => True
  | .eraChild, .eraser => True
  | .eraParent, .eraser => True
  | .repIn, .replicator _ _ => True
  | .repOut, .replicator _ _ => True
  | _, _ => False

/-- Polarity of port index `i` under node role `r` (`main.tex:592-614`). -/
@[expose] def NodeRole.portPolarity : NodeRole → ℕ → Polarity
  | .rootRole, _ => .child
  | .fvarRole, _ => .parent
  | .lamRole, 0 => .parent
  | .lamRole, 1 => .child
  | .lamRole, _ => .parent
  | .appRole, 0 => .child
  | .appRole, 1 => .parent
  | .appRole, _ => .child
  | .eraChild, _ => .child
  | .eraParent, _ => .parent
  | .repIn, 0 => .child
  | .repIn, _ => .parent
  | .repOut, 0 => .parent
  | .repOut, _ => .child

/-- Port polarity duality witness on a concrete `DeltaNet` (`main.tex:608`): every node carries a
compatible `NodeRole` and every wire connects a parent port to a child port. -/
@[expose] def HasPortDualityWith {Var : Type u} (N : DeltaNet Var) (role : ℕ → NodeRole) : Prop :=
  (∀ v ∈ N.nodes, (role v).matchesKind (N.kind v)) ∧
  (∀ p, N.livePort p →
    (role (N.mate p).1).portPolarity (N.mate p).2 = ((role p.1).portPolarity p.2).dual)

/-- Existence of a parent/child port polarity assignment on `N` (`main.tex:608`). -/
@[expose] def HasPortDuality {Var : Type u} (N : DeltaNet Var) : Prop :=
  ∃ role : ℕ → NodeRole, HasPortDualityWith N role


/-! ### Port Polarity Duality on Canonical and Proper Nets (`main.tex:607-615`) -/

/-- Node role assignment constructed along `buildFrag`: abstraction fans get `lamRole`,
application fans get `appRole`, erasers get `eraChild`, replicators get `repIn`
(`main.tex:607-611`). -/
private def buildRoles {Var : Type u} (S : Calculus) :
    Term Var → ℕ → Port → ℕ → List (ℕ × NodeRole)
  | .bvar _, _, _, _ => []
  | .fvar _, _, _, next => [(next, .fvarRole)]
  | .app M N, l, _, next =>
    let rM := buildFrag S M l (next, 0) (next + 1)
    (next, .appRole) ::
      (buildRoles S M l (next, 0) (next + 1) ++ buildRoles S N (l + 1) (next, 2) rM.next)
  | .abs body, l, _, next =>
    let rB := buildFrag S body l (next, 1) (next + 1)
    let b0 := (splitBVars rB.bvars).1
    let rRoles := buildRoles S body l (next, 1) (next + 1)
    match b0 with
    | [] => (next, .lamRole) :: (rB.next, .eraChild) :: rRoles
    | [(_, l₀)] =>
      if S = .L ∨ S = .A ∨ l₀ = l + 1 then (next, .lamRole) :: rRoles
      else (next, .lamRole) :: (rB.next, .repIn) :: rRoles
    | _ => (next, .lamRole) :: (rB.next, .repIn) :: rRoles

private theorem buildRoles_spec {Var : Type u} (S : Calculus) :
    ∀ (t : Term Var) (l : ℕ) (topPort : Port) (nxt : ℕ) (role : ℕ → NodeRole),
      (role topPort.1).portPolarity topPort.2 = .child →
      (∀ p ∈ buildRoles S t l topPort nxt, role p.1 = p.2) →
      (∀ p ∈ (buildFrag S t l topPort nxt).nodes, (role p.1).matchesKind p.2) ∧
      (∀ e ∈ (buildFrag S t l topPort nxt).wires,
        (role e.2.1).portPolarity e.2.2 = ((role e.1.1).portPolarity e.1.2).dual) ∧
      (∀ e ∈ (buildFrag S t l topPort nxt).bvars,
        (role e.2.1.1).portPolarity e.2.1.2 = .child)
  | .bvar _, _, _, _, _, htop, _ => by
    refine ⟨?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
    · intro e he; simp only [buildFrag_bvar, List.mem_singleton] at he; subst he; exact htop
  | .fvar x, _, topPort, nxt, role, htop, hroles => by
    have hr : role nxt = .fvarRole := hroles (nxt, .fvarRole) (by simp [buildRoles])
    refine ⟨?_, ?_, fun _ h ↦ by cases h⟩
    · intro p hp; simp only [buildFrag_fvar, List.mem_singleton] at hp; subst hp
      simp [hr, NodeRole.matchesKind]
    · intro e he; simp only [buildFrag_fvar, List.mem_singleton] at he; subst he
      dsimp only; rw [hr, htop]; rfl
  | .app M N, l, topPort, nxt, role, htop, hroles => by
    have hra : role nxt = .appRole := hroles (nxt, .appRole) (by simp [buildRoles])
    have hM := buildRoles_spec S M l (nxt, 0) (nxt + 1) role (by simp [hra, NodeRole.portPolarity])
      (fun p hp ↦ hroles p (by simp [buildRoles, hp]))
    have hN := buildRoles_spec S N (l + 1) (nxt, 2)
      (buildFrag S M l (nxt, 0) (nxt + 1)).next role (by simp [hra, NodeRole.portPolarity])
      (fun p hp ↦ hroles p (by simp [buildRoles, hp]))
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; simp only [buildFrag_app, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | h1 | h2
      · simp [hra, NodeRole.matchesKind]
      · exact hM.1 p h1
      · exact hN.1 p h2
    · intro e he; simp only [buildFrag_app, List.mem_cons, List.mem_append] at he
      rcases he with rfl | h1 | h2
      · dsimp only; rw [hra, htop]; rfl
      · exact hM.2.1 e h1
      · exact hN.2.1 e h2
    · intro e he; simp only [buildFrag_app, List.mem_append] at he
      rcases he with h1 | h2
      · exact hM.2.2 e h1
      · exact hN.2.2 e h2
  | .abs body, l, topPort, nxt, role, htop, hroles => by
    set rB := buildFrag S body l (nxt, 1) (nxt + 1)
    set b0 := (splitBVars rB.bvars).1
    set outer := (splitBVars rB.bvars).2
    have hbase : role nxt = .lamRole ∧
      (∀ p ∈ buildRoles S body l (nxt, 1) (nxt + 1), role p.1 = p.2) := by
      unfold buildRoles at hroles
      dsimp only at hroles
      cases hsplit : (splitBVars rB.bvars).1 with
      | nil =>
        rw [hsplit] at hroles; dsimp only at hroles
        exact ⟨hroles _ List.mem_cons_self,
          fun p hp ↦ hroles p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))⟩
      | cons hd tl =>
        cases tl with
        | nil =>
          rw [hsplit] at hroles; dsimp only at hroles
          rcases hd with ⟨_, l₀⟩
          split_ifs at hroles
          · exact ⟨hroles _ List.mem_cons_self, fun p hp ↦ hroles p (List.mem_cons_of_mem _ hp)⟩
          · exact ⟨hroles _ List.mem_cons_self,
              fun p hp ↦ hroles p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))⟩
        | cons _ _ =>
          rw [hsplit] at hroles; dsimp only at hroles
          exact ⟨hroles _ List.mem_cons_self,
            fun p hp ↦ hroles p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))⟩
    have hB := buildRoles_spec S body l (nxt, 1) (nxt + 1) role
      (by simp [hbase.1, NodeRole.portPolarity]) hbase.2
    have houter_pol : ∀ e ∈ outer, (role e.2.1.1).portPolarity e.2.1.2 = .child := by
      rintro ⟨k, p, le⟩ he
      exact hB.2.2 (k + 1, p, le) (splitBVars_mem_snd.1 he)
    have hb0_pol : ∀ e ∈ (splitBVars (buildFrag S body l (nxt, 1) (nxt + 1)).bvars).1,
        (role e.1.1).portPolarity e.1.2 = .child := by
      rintro ⟨p, le⟩ he
      exact hB.2.2 (0, p, le) (splitBVars_mem_fst.1 he)
    rw [buildFrag_abs]
    rw [buildRoles] at hroles
    dsimp only at hroles ⊢
    cases hb0 : (splitBVars (buildFrag S body l (nxt, 1) (nxt + 1)).bvars).1 with
    | nil =>
      rw [hb0] at hroles; dsimp only at hroles ⊢
      have hre : role (buildFrag S body l (nxt, 1) (nxt + 1)).next = .eraChild :=
        hroles _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨?_, ?_, houter_pol⟩
      · intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hpB
        · simp [hbase.1, NodeRole.matchesKind]
        · simp [hre, NodeRole.matchesKind]
        · exact hB.1 p hpB
      · intro e he; simp only [List.mem_cons] at he
        rcases he with rfl | rfl | heB
        · dsimp only; rw [hbase.1, htop]; rfl
        · simp [hbase.1, hre, NodeRole.portPolarity, Polarity.dual]
        · exact hB.2.1 e heB
    | cons hd tl =>
      cases tl with
      | nil =>
        rw [hb0] at hroles; dsimp only at hroles ⊢
        rcases hd with ⟨p₀, l₀⟩
        have hp₀_c : (role p₀.1).portPolarity p₀.2 = .child :=
          hb0_pol (p₀, l₀) (by rw [hb0]; simp)
        split_ifs with hwire
        · refine ⟨?_, ?_, houter_pol⟩
          · intro p hp; simp only [List.mem_cons] at hp
            rcases hp with rfl | hpB
            · simp [hbase.1, NodeRole.matchesKind]
            · exact hB.1 p hpB
          · intro e he; simp only [List.mem_cons] at he
            rcases he with rfl | rfl | heB
            · dsimp only; rw [hbase.1, htop]; rfl
            · dsimp only; rw [hbase.1, hp₀_c]; rfl
            · exact hB.2.1 e heB
        · have hrr : role (buildFrag S body l (nxt, 1) (nxt + 1)).next = .repIn := by
            simp only [hwire, ↓reduceIte] at hroles
            exact hroles _ (List.mem_cons_of_mem _ List.mem_cons_self)
          refine ⟨?_, ?_, houter_pol⟩
          · intro p hp; simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | hpB
            · simp [hbase.1, NodeRole.matchesKind]
            · simp [hrr, NodeRole.matchesKind]
            · exact hB.1 p hpB
          · intro e he; simp only [List.mem_cons] at he
            rcases he with rfl | rfl | rfl | heB
            · dsimp only; rw [hbase.1, htop]; rfl
            · simp [hbase.1, hrr, NodeRole.portPolarity, Polarity.dual]
            · dsimp only; rw [hrr, hp₀_c]; rfl
            · exact hB.2.1 e heB
      | cons hd₂ tl₂ =>
        rw [hb0] at hroles; dsimp only at hroles ⊢
        have hrr : role (buildFrag S body l (nxt, 1) (nxt + 1)).next = .repIn :=
          hroles _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hrep_pol : ∀ (bs : List (Port × ℕ)) (st : ℕ),
            (∀ e ∈ bs, (role e.1.1).portPolarity e.1.2 = .child) →
            ∀ e ∈ repAuxWires (buildFrag S body l (nxt, 1) (nxt + 1)).next bs st,
              (role e.2.1).portPolarity e.2.2 = ((role e.1.1).portPolarity e.1.2).dual := by
          intro bs
          induction bs with
          | nil => intro _ _ _ h; cases h
          | cons a rest ih =>
            intro st hab e he
            rcases a with ⟨pa, la⟩
            simp only [repAuxWires_cons, List.mem_cons] at he
            rcases he with rfl | he'
            · have hpa := hab (pa, la) List.mem_cons_self
              dsimp only; rw [hrr, hpa]; rfl
            · exact ih (st + 1) (fun x hx ↦ hab x (List.mem_cons_of_mem _ hx)) e he'
        refine ⟨?_, ?_, houter_pol⟩
        · intro p hp; simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | hpB
          · simp [hbase.1, NodeRole.matchesKind]
          · simp [hrr, NodeRole.matchesKind]
          · exact hB.1 p hpB
        · intro e he; simp only [List.mem_cons, List.mem_append] at he
          rcases he with rfl | rfl | heR | heB
          · dsimp only; rw [hbase.1, htop]; rfl
          · simp [hbase.1, hrr, NodeRole.portPolarity, Polarity.dual]
          · exact hrep_pol (hd :: hd₂ :: tl₂) 0 (by rw [← hb0]; exact hb0_pol) e heR
          · exact hB.2.1 e heB

private theorem buildRoles_fst_eq {Var : Type u} (S : Calculus) (t : Term Var)
    (l : ℕ) (topPort : Port) (nxt : ℕ) :
    (buildRoles S t l topPort nxt).map Prod.fst =
      (buildFrag S t l topPort nxt).nodes.map Prod.fst := by
  induction t generalizing l topPort nxt with
  | bvar _ => rfl
  | fvar _ => rfl
  | app M N ihM ihN =>
    simp [buildRoles, buildFrag_app, ihM, ihN]
  | abs body ihB =>
    rw [buildRoles, buildFrag_abs]
    dsimp only
    cases (splitBVars (buildFrag S body l (nxt, 1) (nxt + 1)).bvars).1 with
    | nil => simp [ihB]
    | cons hd tl =>
      cases tl with
      | nil =>
        dsimp only
        rcases hd with ⟨_, l₀⟩
        split_ifs <;> simp [ihB]
      | cons _ _ => simp [ihB]

/-- Every canonical net $\phi_S(t)$ satisfies port polarity duality, with all replicators being
fan-ins (`main.tex:608, 611`). -/
theorem hasPortDuality_translateTerm {Var : Type u} [HasFresh Var] (S : Calculus)
    (t : LambdaTerm S Var) :
    ∃ role : ℕ → NodeRole, HasPortDualityWith (translateTerm S t) role ∧
      (∀ v ∈ (translateTerm S t).nodes, role v ≠ .eraParent ∧ role v ≠ .repOut) := by
  set res := buildFrag S t.term 0 (0, 0) 1
  set roles := (0, NodeRole.rootRole) :: buildRoles S t.term 0 (0, 0) 1
  have hti := translateTerm_invariants S t
  have hfst : roles.map Prod.fst = ((0, AgentKind.root) :: res.nodes).map Prod.fst := by
    simp [roles, res, buildRoles_fst_eq]
  have hnd : (roles.map Prod.fst).Nodup := hfst ▸ hti.2.2.2
  let role : ℕ → NodeRole := fun v ↦
    match roles.find? (fun p ↦ p.1 = v) with
    | some (_, r) => r | none => .rootRole
  have hrole_mem : ∀ v r, (v, r) ∈ roles → role v = r := by
    intro v r hvr
    have hf : roles.find? (fun p ↦ p.1 = v) = some (v, r) := by
      have : ∀ (xs : List (ℕ × NodeRole)), (xs.map Prod.fst).Nodup → (v, r) ∈ xs →
          xs.find? (fun p ↦ p.1 = v) = some (v, r) := by
        intro xs hndX hmemX
        induction xs with
        | nil => cases hmemX
        | cons hd tl ih =>
          rcases hd with ⟨w, rw_⟩
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hndX
          simp only [List.mem_cons, Prod.mk.injEq] at hmemX
          rcases hmemX with ⟨rfl, rfl⟩ | hmem'
          · simp [List.find?]
          · have hne : w ≠ v := fun h ↦ hndX.1 ⟨(v, r), hmem', h.symm⟩
            simp only [List.find?, decide_eq_false hne]
            exact ih hndX.2 hmem'
      exact this roles hnd hvr
    simp [role, hf]
  have hspec := buildRoles_spec S t.term 0 (0, 0) 1 role
    (by rw [hrole_mem 0 .rootRole List.mem_cons_self]; rfl)
    (fun p hp ↦ hrole_mem p.1 p.2 (List.mem_cons_of_mem _ hp))
  have hno_bad : ∀ (u : Term Var) (l : ℕ) (tp : Port) (nxt : ℕ),
      ∀ p ∈ buildRoles S u l tp nxt, p.2 ≠ .eraParent ∧ p.2 ≠ .repOut := by
    intro u
    induction u with
    | bvar _ => intro _ _ _ _ h; cases h
    | fvar _ => intro _ _ _ p hp; simp only [buildRoles, List.mem_singleton] at hp; subst hp; simp
    | app M N ihM ihN =>
      intro l tp nxt p hp; simp only [buildRoles, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | h1 | h2
      · simp
      · exact ihM _ _ _ p h1
      · exact ihN _ _ _ p h2
    | abs body ihB =>
      intro l tp nxt p hp
      unfold buildRoles at hp; dsimp only at hp
      cases hsplit : (splitBVars (buildFrag S body l (nxt, 1) (nxt + 1)).bvars).1 with
      | nil =>
        rw [hsplit] at hp; dsimp only at hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hB
        · simp
        · simp
        · exact ihB _ _ _ p hB
      | cons hd tl =>
        cases tl with
        | nil =>
          rw [hsplit] at hp; dsimp only at hp
          rcases hd with ⟨_, l₀⟩
          split_ifs at hp <;> simp only [List.mem_cons] at hp
          · rcases hp with rfl | hB
            · simp
            · exact ihB _ _ _ p hB
          · rcases hp with rfl | rfl | hB
            · simp
            · simp
            · exact ihB _ _ _ p hB
        | cons _ _ =>
          rw [hsplit] at hp; dsimp only at hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | hB
          · simp
          · simp
          · exact ihB _ _ _ p hB
  refine ⟨role, ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    simp only [translateTerm_nodes, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨⟨w, k⟩, hwk, rfl⟩ := hv
    change (role w).matchesKind (match ((0, AgentKind.root) :: res.nodes).find?
      (fun q ↦ q.1 = w) with | some (_, k') => k' | none => .root)
    rw [find?_eq_some_of_mem_nodup hti.2.2.2 hwk]
    simp only [List.mem_cons, Prod.mk.injEq] at hwk
    rcases hwk with ⟨rfl, rfl⟩ | hnode
    · rw [hrole_mem 0 .rootRole List.mem_cons_self]; trivial
    · exact hspec.1 (w, k) hnode
  · intro p hp
    have hpm : p ∈ pairPorts res.wires := (hti.2.2.1 p).2 ⟨List.mem_toFinset.1 hp.1, hp.2⟩
    rcases mem_pairPorts_iff.1 hpm with ⟨q, hpq⟩ | ⟨q, hqp⟩
    · have hm : (translateTerm S t).mate p = q := listWiring_left res.wires hti.2.1 hpq
      rw [hm]
      exact hspec.2.1 (p, q) hpq
    · have hm : (translateTerm S t).mate p = q := listWiring_right res.wires hti.2.1 hqp
      rw [hm]
      have hd := hspec.2.1 (q, p) hqp
      rw [hd, Polarity.dual_dual]
  · intro v hv
    have hv_r : v ∈ roles.map Prod.fst := by
      rw [hfst]; exact List.mem_toFinset.1 hv
    rcases List.mem_map.1 hv_r with ⟨⟨w, r⟩, hwr, rfl⟩
    rw [hrole_mem w r hwr]
    simp only [roles, List.mem_cons] at hwr
    rcases hwr with h0 | hbody
    · cases h0; simp
    · exact hno_bad t.term 0 (0, 0) 1 (w, r) hbody

private theorem glueOne_preserves_pol {S : Finset Port} {m : Port → Port} {l : ℕ}
    {pol : Port → Polarity} {p q : Port}
    (hpol : ∀ x ∈ S, pol (m x) = (pol x).dual)
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) (hopp : pol q = (pol p).dual) :
    ∀ x ∈ (S.erase p).erase q, pol ((glueOne p q (m, l)).1 x) = (pol x).dual := by
  intro x hx
  simp only [Finset.mem_erase] at hx
  obtain ⟨hxq, hxp, hxS⟩ := hx
  by_cases hmq : m p = q
  · simp only [glueOne_fst_eval, hmq, ↓reduceIte, hxp, hxq, or_self]
    exact hpol x hxS
  · have hnot : ¬ (x = p ∨ x = q) := by rintro (rfl | rfl) <;> contradiction
    simp only [glueOne_fst_eval, hmq, ↓reduceIte, hnot]
    by_cases hxa : x = m p
    · subst hxa
      simp only [↓reduceIte]
      have h1 := hpol p hp
      have h2 := hpol q hq
      rw [h1, h2, hopp, Polarity.dual_dual]
    · by_cases hxb : x = m q
      · subst hxb
        simp only [hxa, ↓reduceIte]
        have h1 := hpol p hp
        have h2 := hpol q hq
        rw [h1, h2, hopp, Polarity.dual_dual]
      · simp only [hxa, hxb, ↓reduceIte]
        exact hpol x hxS

private theorem glueList_preserves_pol :
    ∀ (ps : List (Port × Port)) {S : Finset Port} {m : Port → Port} {l : ℕ}
      {pol : Port → Polarity},
      IsWiring S m → (pairPorts ps).Nodup → (∀ x ∈ pairPorts ps, x ∈ S) →
      (∀ x ∈ S, pol (m x) = (pol x).dual) →
      (∀ e ∈ ps, pol e.2 = (pol e.1).dual) →
      ∀ x ∈ S \ (pairPorts ps).toFinset, pol ((glueList ps (m, l)).1 x) = (pol x).dual
  | [], _, _, _, _, _, _, _, hpol, _, x, hx => by
    simp only [pairPorts_nil, List.toFinset_nil, Finset.sdiff_empty] at hx
    exact hpol x hx
  | (p, q) :: rest, S, m, l, pol, hw, hnd, hmem, hpol, hopp, x, hx => by
    simp only [pairPorts_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hpq, hp_r⟩, hq_r, hnd_r⟩ := hnd
    have hpS : p ∈ S := hmem p (by simp)
    have hqS : q ∈ S := hmem q (by simp)
    have hw1 := isWiring_glueOne hw hpS hqS hpq (l := l)
    have hpol1 := glueOne_preserves_pol (l := l) hpol hpS hqS hpq (hopp (p, q) List.mem_cons_self)
    have hmem' : ∀ y ∈ pairPorts rest, y ∈ (S.erase p).erase q := fun y hy ↦
      Finset.mem_erase.2 ⟨fun h ↦ hq_r (h ▸ hy),
        Finset.mem_erase.2 ⟨fun h ↦ hp_r (h ▸ hy), hmem y (by simp [hy])⟩⟩
    have hx' : x ∈ ((S.erase p).erase q) \ (pairPorts rest).toFinset := by
      simp only [Finset.mem_sdiff, Finset.mem_erase, pairPorts_cons, List.toFinset_cons,
        Finset.mem_insert, not_or] at hx ⊢
      tauto
    exact glueList_preserves_pol rest hw1 hnd_r hmem' hpol1
      (fun e he ↦ hopp e (List.mem_cons_of_mem _ he)) x hx'

/-- Port polarity duality is preserved by any `ValidSpec` whose glued pairs and internal wires
connect opposite polarities and whose boundary redirections preserve port polarity. -/
theorem hasPortDuality_applySpec {Var : Type u} {N : DeltaNet Var} {sp : LocalSpec Var}
    {role role' : ℕ → NodeRole} (hv : ValidSpec N sp) (hd : HasPortDualityWith N role)
    (hrole_old : ∀ v ∈ N.nodes \ sp.removed, role' v = role v)
    (hrole_add : ∀ p ∈ sp.addedNodes, (role' p.1).matchesKind p.2)
    (hglue_opp : ∀ e ∈ sp.gluePairs,
      (role e.2.1).portPolarity e.2.2 = ((role e.1.1).portPolarity e.1.2).dual)
    (hbmap_pres : ∀ e ∈ sp.boundaryMap,
      (role' e.2.1).portPolarity e.2.2 = (role e.1.1).portPolarity e.1.2)
    (hint_opp : ∀ e ∈ sp.internalWires,
      (role' e.2.1).portPolarity e.2.2 = ((role' e.1.1).portPolarity e.1.2).dual) :
    HasPortDualityWith (applySpec N sp hv) role' := by
  let pol : Port → Polarity := fun p ↦ (role p.1).portPolarity p.2
  let pol' : Port → Polarity := fun p ↦ (role' p.1).portPolarity p.2
  refine ⟨?_, ?_⟩
  · intro v hvMem
    simp only [applySpec_nodes, Finset.mem_union, List.mem_toFinset, List.mem_map] at hvMem
    rcases hvMem with hvOld | ⟨⟨w, kw⟩, hwk, rfl⟩
    · have hvN : v ∈ N.nodes := (Finset.mem_sdiff.1 hvOld).1
      have hnot : v ∉ sp.addedNodes.map Prod.fst := by
        intro hm; rcases List.mem_map.1 hm with ⟨⟨a, ka⟩, ha, rfl⟩
        exact hv.added_fresh (a, ka) ha hvN
      change (role' v).matchesKind (match sp.addedNodes.find? (fun p ↦ p.1 = v) with
        | some (_, k) => k | none => N.kind v)
      rw [find?_eq_none_of_not_mem hnot, hrole_old v hvOld]
      exact hd.1 v hvN
    · change (role' w).matchesKind (match sp.addedNodes.find? (fun p ↦ p.1 = w) with
        | some (_, k) => k | none => N.kind w)
      rw [find?_eq_some_of_mem_nodup hv.added_nodup hwk]
      exact hrole_add (w, kw) hwk
  · obtain ⟨u, v, hunw, huR, hvR, huL, hmu⟩ := hv.unwire_single
    have hwN : IsWiring N.portSet N.mate :=
      ⟨N.mate_involutive,
        fun p hp ↦
          let h := (N.mem_portSet_iff p).1 hp
          ⟨N.mate_ne_self p h.1 h.2, (N.mem_portSet_iff _).2 (N.mate_live p h.1 h.2)⟩,
        fun p hp ↦ N.mate_dead p (fun h ↦ hp ((N.mem_portSet_iff p).2 h))⟩
    have hw0 := isWiring_unwireOne hwN ((N.mem_portSet_iff u).2 huL) hmu
    have hpol0 : ∀ x ∈ (N.portSet.erase u).erase v, pol (unwireOne u v N.mate x) =
      (pol x).dual := by
      intro x hx
      simp only [Finset.mem_erase] at hx
      obtain ⟨hxv, hxu, hxN⟩ := hx
      have hnot : ¬ (x = u ∨ x = v) := by rintro (rfl | rfl) <;> contradiction
      simp only [unwireOne_eval, hnot, ↓reduceIte]
      exact hd.2 x ((N.mem_portSet_iff x).1 hxN)
    have hglue_mem : ∀ x ∈ pairPorts sp.gluePairs, x ∈ (N.portSet.erase u).erase v := by
      intro x hx
      obtain ⟨_, hxL, hxne⟩ := hv.glue_live x hx
      have hne := hxne (u, v) (by rw [hunw]; simp)
      exact Finset.mem_erase.2 ⟨hne.2, Finset.mem_erase.2 ⟨hne.1, (N.mem_portSet_iff x).2 hxL⟩⟩
    have hw1 := isWiring_glueList sp.gluePairs (l := N.loops) hw0 hv.glue_nodup hglue_mem
    have hpol1 := glueList_preserves_pol sp.gluePairs (l := N.loops) hw0 hv.glue_nodup hglue_mem
      hpol0 hglue_opp
    let S₁ := ((N.portSet.erase u).erase v) \ (pairPorts sp.gluePairs).toFinset
    let τ := swapList sp.boundaryMap
    have hτ_pol : ∀ x ∈ S₁, pol' (τ x) = pol x := by
      intro x hx
      simp only [S₁, Finset.mem_sdiff, Finset.mem_erase] at hx
      obtain ⟨⟨hxv, hxu, hxN⟩, hxng⟩ := hx
      have hxL := (N.mem_portSet_iff x).1 hxN
      by_cases hxb : x ∈ pairPorts sp.boundaryMap
      · rcases mem_pairPorts_iff.1 hxb with ⟨y, hxy⟩ | ⟨y, hyx⟩
        · rw [show τ x = y from swapList_left sp.boundaryMap hv.bmap_nodup hxy]
          exact hbmap_pres (x, y) hxy
        · obtain ⟨_, _, _, k, hxk, _⟩ := hv.bmap_sides (y, x) hyx
          exact absurd hxL.1 (hv.added_fresh (x.1, k) hxk)
      · rw [show τ x = x from swapList_apply_of_not_mem sp.boundaryMap hxb]
        have hxnr : x.1 ∉ sp.removed := by
          intro hxr
          rcases hv.removed_covered x hxr hxL with ⟨e, he, hxe⟩ | hxg | ⟨y, hxy⟩
          · rw [hunw] at he; simp only [List.mem_singleton] at he; subst he
            rcases hxe with rfl | rfl <;> contradiction
          · exact hxng (List.mem_toFinset.2 hxg)
          · exact hxb (mem_pairPorts_iff.2 (Or.inl ⟨y, hxy⟩))
        change (role' x.1).portPolarity x.2 = (role x.1).portPolarity x.2
        rw [hrole_old x.1 (Finset.mem_sdiff.2 ⟨hxL.1, hxnr⟩)]
    intro p hp
    change pol' ((applySpec N sp hv).mate p) = (pol' p).dual
    by_cases hpI : p ∈ (pairPorts sp.internalWires).toFinset
    · have hpIm : p ∈ pairPorts sp.internalWires := List.mem_toFinset.1 hpI
      have hm : (applySpec N sp hv).mate p = listWiring sp.internalWires p := by
        simp only [applySpec_mate, unionWiring_eval, hpI, ↓reduceIte]
      rw [hm]
      rcases mem_pairPorts_iff.1 hpIm with ⟨q, hpq⟩ | ⟨q, hqp⟩
      · rw [listWiring_left sp.internalWires hv.int_nodup hpq]
        exact hint_opp (p, q) hpq
      · rw [listWiring_right sp.internalWires hv.int_nodup hqp]
        have h := hint_opp (q, p) hqp
        change pol' q = (pol' p).dual
        dsimp only [pol']
        rw [h, Polarity.dual_dual]
    · have hpMap : τ.symm p ∈ S₁ := by
        -- Since `p` is live in `applySpec N sp hv` and not in `internalWires`, `p` comes from `S₁`
        -- via `τ`.
        have hne_self := (applySpec N sp hv).mate_ne_self p hp.1 hp.2
        have hdead2 : ∀ x ∉ S₁.map τ.toEmbedding,
            (conjWiring τ (glueList sp.gluePairs (unwireOne u v N.mate, N.loops))).1 x = x :=
          (isWiring_conjWiring (l := (glueList sp.gluePairs (unwireOne u v N.mate, N.loops)).2)
            τ hw1).2.2
        have hpM : p ∈ S₁.map τ.toEmbedding := by
          by_contra hnot
          have hfx := hdead2 p hnot
          have hm : (applySpec N sp hv).mate p = p := by
            simp only [applySpec_mate, hunw, List.foldl_cons, List.foldl_nil,
              unionWiring_eval, hpI, ↓reduceIte]
            exact hfx
          exact hne_self hm
        simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hpM
        obtain ⟨x, hxS₁, hxp⟩ := hpM
        have : τ.symm p = x := by rw [← hxp, Equiv.symm_apply_apply]
        rwa [this]
      have hm : (applySpec N sp hv).mate p =
          τ ((glueList sp.gluePairs (unwireOne u v N.mate, N.loops)).1 (τ.symm p)) := by
        simp only [applySpec_mate, hunw, List.foldl_cons, List.foldl_nil,
          unionWiring_eval, hpI, ↓reduceIte, conjWiring_fst, τ]
      rw [hm]
      have hmxS₁ : (glueList sp.gluePairs (unwireOne u v N.mate, N.loops)).1 (τ.symm p) ∈ S₁ :=
        (hw1.2.1 _ hpMap).2
      rw [hτ_pol _ hmxS₁, hpol1 _ hpMap, ← hτ_pol _ hpMap, Equiv.apply_symm_apply]

/-- Port polarity duality is preserved under every core $\Delta_S$-interaction (`main.tex:608`). -/
theorem hasPortDuality_of_coreStep {Var : Type u} {S : Calculus} {N N' : DeltaNet Var}
    (hstep : CoreStep S N N') (hd : HasPortDuality N) : HasPortDuality N' := by
  obtain ⟨role, hd⟩ := hd
  obtain ⟨_, a, b, base, rk, sp, hap, hfresh, hspec, rfl⟩ := hstep
  have haL : N.livePort (a, 0) :=
    ⟨hap.1, by cases h : N.kind a <;> simp⟩
  have hpol_ab : (role b).portPolarity 0 = ((role a).portPolarity 0).dual := by
    have h := hd.2 (a, 0) haL
    rwa [hap.2.2.2.2.2] at h
  have hra := hd.1 a hap.1
  have hrb := hd.1 b hap.2.1
  -- Helper for `annSpec`: keep the exact same `role`.
  have hann_case : ∀ n, sp = annSpec a b n →
      (∀ i < n, (role b).portPolarity (i + 1) = ((role a).portPolarity (i + 1)).dual) →
      HasPortDuality (applySpec N sp (validSpec_coreSpec hap hfresh hspec)) := by
    intro n hsp hopp
    refine ⟨role, hasPortDuality_applySpec _ hd (fun _ _ ↦ rfl) (by rw [hsp]; intro _ h; cases h)
      ?_ (by rw [hsp]; intro _ h; cases h) (by rw [hsp]; intro _ h; cases h)⟩
    rw [hsp]
    intro e he
    simp only [annSpec_gluePairs, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact hopp i hi
  -- Helper for `bipartiteCommSpec`: assign `rB i` to `base + i` and `rA j` to `base + n₁ + j`.
  have hbip_case : ∀ (n₁ n₂ : ℕ) (kB kA : ℕ → AgentKind Var) (rB rA : ℕ → NodeRole),
      sp = bipartiteCommSpec a b base n₁ n₂ kB kA →
      (∀ i < n₁, (rB i).matchesKind (kB i)) →
      (∀ j < n₂, (rA j).matchesKind (kA j)) →
      (∀ i < n₁, (rB i).portPolarity 0 = (role a).portPolarity (i + 1)) →
      (∀ j < n₂, (rA j).portPolarity 0 = (role b).portPolarity (j + 1)) →
      (∀ i < n₁, ∀ j < n₂, (rA j).portPolarity (i + 1) = ((rB i).portPolarity (j + 1)).dual) →
      HasPortDuality (applySpec N sp (validSpec_coreSpec hap hfresh hspec)) := by
    intro n₁ n₂ kB kA rB rA hsp hmB hmA hpB hpA hint
    let role' : ℕ → NodeRole := fun v ↦
      if base ≤ v ∧ v - base < n₁ then rB (v - base)
      else if base + n₁ ≤ v ∧ v - (base + n₁) < n₂ then rA (v - (base + n₁))
      else role v
    have hrB_eq : ∀ i < n₁, role' (base + i) = rB i := fun i hi ↦ by
      simp only [role', Nat.le_add_right, Nat.add_sub_cancel_left, hi, and_self, ↓reduceIte]
    have hrA_eq : ∀ j < n₂, role' (base + n₁ + j) = rA j := fun j hj ↦ by
      have h1 : ¬ (base ≤ base + n₁ + j ∧ base + n₁ + j - base < n₁) := by omega
      simp only [role', h1, ↓reduceIte, Nat.le_add_right, Nat.add_sub_cancel_left, hj, and_self]
    have hfresh_sub : ∀ k < n₁ + n₂, base + k ∉ N.nodes := by
      have hv := validSpec_coreSpec hap hfresh hspec
      intro k hk hmem
      have hadded := hv.added_fresh
      rw [hsp] at hadded
      by_cases hkn : k < n₁
      · exact hadded (base + k, kB k) (List.mem_append_left _
          (List.mem_map.2 ⟨k, List.mem_range.2 hkn, rfl⟩)) hmem
      · have hj : k - n₁ < n₂ := by omega
        have heq : base + n₁ + (k - n₁) = base + k := by omega
        exact hadded (base + n₁ + (k - n₁), kA (k - n₁)) (List.mem_append_right _
          (List.mem_map.2 ⟨k - n₁, List.mem_range.2 hj, rfl⟩)) (heq ▸ hmem)
    refine ⟨role', hasPortDuality_applySpec _ hd ?_ ?_ (by rw [hsp]; intro _ h; cases h) ?_ ?_⟩
    · intro v hvOld
      have hvN : v ∈ N.nodes := (Finset.mem_sdiff.1 hvOld).1
      have h1 : ¬ (base ≤ v ∧ v - base < n₁) := fun ⟨hge, hlt⟩ ↦
        hfresh_sub (v - base) (by omega)
          (by have h : base + (v - base) = v := by omega
              rw [h]; exact hvN)
      have h2 : ¬ (base + n₁ ≤ v ∧ v - (base + n₁) < n₂) := fun ⟨hge, hlt⟩ ↦
        hfresh_sub (n₁ + (v - (base + n₁))) (by omega)
          (by have h : base + (n₁ + (v - (base + n₁))) = v := by omega
              rw [h]; exact hvN)
      simp [role', h1, h2]
    · rw [hsp]
      intro p hp
      simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [hrB_eq i hi]; exact hmB i hi
      · rw [hrA_eq j hj]; exact hmA j hj
    · rw [hsp]
      intro e he
      simp only [bipartiteCommSpec_boundaryMap, List.mem_append, List.mem_map, List.mem_range] at he
      rcases he with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · dsimp only; rw [hrB_eq i hi]; exact hpB i hi
      · dsimp only; rw [hrA_eq j hj]; exact hpA j hj
    · rw [hsp]
      intro e he
      simp only [bipartiteCommSpec_internalWires, List.mem_flatMap, List.mem_map,
        List.mem_range] at he
      obtain ⟨i, hi, j, hj, rfl⟩ := he
      dsimp only; rw [hrB_eq i hi, hrA_eq j hj]; exact hint i hi j hj
  rcases coreSpec_eq_some_cases hspec with
    ⟨hka, hkb, rfl, rfl⟩ | ⟨hka, hkb, rfl, rfl⟩ | ⟨hka, hkb, rfl, rfl⟩ |
    ⟨l, d, hka, hkb, rfl, rfl⟩ | ⟨l, d, hka, hkb, rfl, rfl⟩ |
    ⟨l, d, hka, hkb, rfl, rfl⟩ | ⟨l₁, d₁, l₂, d₂, hka, hkb, _, _, rfl, rfl⟩
  · -- fan–fan annihilation
    rw [hka] at hra; rw [hkb] at hrb
    refine hann_case 2 rfl fun i hi ↦ ?_
    cases h1 : role a <;> cases h2 : role b <;>
      simp only [h1, h2, NodeRole.matchesKind, NodeRole.portPolarity, Polarity.dual]
        at hra hrb hpol_ab <;>
      first | contradiction |
        (have : i = 0 ∨ i = 1 := (by omega); rcases this with rfl | rfl <;> rfl)
  · -- eraser–eraser annihilation
    exact hann_case 0 rfl (fun _ h ↦ by omega)
  · -- fan–eraser erasure
    rw [hka] at hra; rw [hkb] at hrb
    cases h1 : role a <;> cases h2 : role b <;>
      simp only [h1, h2, NodeRole.matchesKind, NodeRole.portPolarity, Polarity.dual]
        at hra hrb hpol_ab <;>
      try contradiction
    · exact hbip_case 2 0 _ _ (fun i ↦ if i = 0 then .eraChild else .eraParent) (fun _ ↦ .lamRole)
        rfl (fun i _ ↦ by split_ifs <;> trivial) (fun _ h ↦ by omega)
        (fun i hi ↦ by
          rw [h1]
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> rfl)
        (fun _ h ↦ by omega) (fun _ _ _ h ↦ by omega)
    · exact hbip_case 2 0 _ _ (fun i ↦ if i = 0 then .eraParent else .eraChild) (fun _ ↦ .appRole)
        rfl (fun i _ ↦ by split_ifs <;> trivial) (fun _ h ↦ by omega)
        (fun i hi ↦ by
          rw [h1]
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> rfl)
        (fun _ h ↦ by omega) (fun _ _ _ h ↦ by omega)
  · -- replicator–eraser erasure
    rw [hka] at hra; rw [hkb] at hrb
    cases h1 : role a <;> cases h2 : role b <;>
      simp only [h1, h2, NodeRole.matchesKind, NodeRole.portPolarity, Polarity.dual]
        at hra hrb hpol_ab <;>
      try contradiction
    · exact hbip_case _ 0 _ _ (fun _ ↦ .eraParent) (fun _ ↦ .repIn)
        rfl (fun _ _ ↦ trivial) (fun _ h ↦ by omega)
        (fun _ _ ↦ by rw [h1]; rfl) (fun _ h ↦ by omega) (fun _ _ _ h ↦ by omega)
    · exact hbip_case _ 0 _ _ (fun _ ↦ .eraChild) (fun _ ↦ .repOut)
        rfl (fun _ _ ↦ trivial) (fun _ h ↦ by omega)
        (fun _ _ ↦ by rw [h1]; rfl) (fun _ h ↦ by omega) (fun _ _ _ h ↦ by omega)
  · -- fan–replicator commutation (`main.tex:614`: produces one fan-in and one fan-out!)
    rw [hka] at hra; rw [hkb] at hrb
    cases h1 : role a <;> cases h2 : role b <;>
      simp only [h1, h2, NodeRole.matchesKind, NodeRole.portPolarity, Polarity.dual]
        at hra hrb hpol_ab <;>
      try contradiction
    · exact hbip_case 2 _ _ _ (fun i ↦ if i = 0 then .repIn else .repOut) (fun _ ↦ .lamRole)
        rfl (fun i _ ↦ by split_ifs <;> trivial) (fun _ _ ↦ trivial)
        (fun i hi ↦ by
          rw [h1]
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> rfl)
        (fun _ _ ↦ by rw [h2]; rfl)
        (fun i hi _ _ ↦ by
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> rfl)
    · exact hbip_case 2 _ _ _ (fun i ↦ if i = 0 then .repOut else .repIn) (fun _ ↦ .appRole)
        rfl (fun i _ ↦ by split_ifs <;> trivial) (fun _ _ ↦ trivial)
        (fun i hi ↦ by
          rw [h1]
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> rfl)
        (fun _ _ ↦ by rw [h2]; rfl)
        (fun i hi _ _ ↦ by
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> rfl)
  · -- replicator–replicator annihilation
    rw [hka] at hra; rw [hkb] at hrb
    refine hann_case d.length rfl fun i _ ↦ ?_
    cases h1 : role a <;> cases h2 : role b <;>
      simp only [h1, h2, NodeRole.matchesKind, NodeRole.portPolarity, Polarity.dual]
        at hra hrb hpol_ab <;>
      first | contradiction | rfl
  · -- replicator–replicator commutation
    rw [hka] at hra; rw [hkb] at hrb
    cases h1 : role a <;> cases h2 : role b <;>
      simp only [h1, h2, NodeRole.matchesKind, NodeRole.portPolarity, Polarity.dual]
        at hra hrb hpol_ab <;>
      try contradiction
    · exact hbip_case d₁.length d₂.length _ _ (fun _ ↦ .repOut) (fun _ ↦ .repIn)
        rfl (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
        (fun _ _ ↦ by rw [h1]; rfl) (fun _ _ ↦ by rw [h2]; rfl) (fun _ _ _ _ ↦ rfl)
    · exact hbip_case d₁.length d₂.length _ _ (fun _ ↦ .repIn) (fun _ ↦ .repOut)
        rfl (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
        (fun _ _ ↦ by rw [h1]; rfl) (fun _ _ ↦ by rw [h2]; rfl) (fun _ _ _ _ ↦ rfl)

/-- Every proper core $\Delta S$-net satisfies port polarity duality (`main.tex:608`). -/
theorem hasPortDuality_of_properCore {Var : Type u} [HasFresh Var] {S : Calculus}
    {N : DeltaNet Var} (h : ProperCoreNet S (toNetQ N)) : HasPortDuality N := by
  have hiso : ∀ {N₁ N₂ : DeltaNet Var}, NetIso N₁ N₂ → HasPortDuality N₁ → HasPortDuality N₂ := by
    intro N₁ N₂ e ⟨role, hd⟩
    refine ⟨fun v ↦ role (e.invFun v), ?_, ?_⟩
    · intro v hv
      have hk := e.map_kind (e.invFun v) (e.inv_mem v hv)
      rw [e.right_inv v hv] at hk
      rw [hk]
      exact hd.1 _ (e.inv_mem v hv)
    · intro p hp
      have hp1 : N₁.livePort (e.invFun p.1, p.2) := by
        refine ⟨e.inv_mem p.1 hp.1, ?_⟩
        have hk := e.map_kind (e.invFun p.1) (e.inv_mem p.1 hp.1)
        rw [e.right_inv p.1 hp.1] at hk
        rw [← hk]; exact hp.2
      have hm := e.symm.map_mate p hp
      have h1 := hd.2 (e.invFun p.1, p.2) hp1
      have h2 : (e.invFun (N₂.mate p).1, (N₂.mate p).2) = N₁.mate (e.invFun p.1, p.2) := hm.symm
      have hfst := congrArg Prod.fst h2
      have hsnd := congrArg Prod.snd h2
      dsimp only at hfst hsnd ⊢
      rw [hfst, hsnd]
      exact h1
  obtain ⟨q₀, ⟨t, rfl⟩, hsteps⟩ := h
  have hlift : ∀ q₁ q₂ : DeltaNetQ Var, Relation.ReflTransGen (CoreStepQ S) q₁ q₂ →
      (∀ N₁, q₁ = toNetQ N₁ → HasPortDuality N₁) →
      ∀ N₂, q₂ = toNetQ N₂ → HasPortDuality N₂ := by
    intro q₁ q₂ hs
    induction hs with
    | refl => intro h1 N₂ h2; exact h1 N₂ h2
    | tail _ hstep ih =>
      intro h1 N₂ h2
      obtain ⟨M₁, M₂, hq1, hq2, hcs⟩ := hstep
      have hd1 := ih h1 M₁ hq1
      have hd2 := hasPortDuality_of_coreStep hcs hd1
      obtain ⟨e⟩ := toNetQ_eq_iff.1 (hq2.symm.trans h2)
      exact hiso e hd2
  refine hlift (phiQ S t) (toNetQ N) hsteps ?_ N rfl
  intro N₁ h1
  obtain ⟨e⟩ := toNetQ_eq_iff.1 h1
  obtain ⟨role, hd, _⟩ := hasPortDuality_translateTerm S t
  exact hiso e ⟨role, hd⟩

/-- Fan–replicator commutation on any polarity-dual net always produces one fan-in replicator and
one fan-out replicator (`main.tex:614`). -/
theorem fanRep_produces_fanIn_and_fanOut {Var : Type u} {N : DeltaNet Var}
    {a b base lv : ℕ} {ds : List ℤ} {role : ℕ → NodeRole}
    (hd : HasPortDualityWith N role) (hap : IsActivePair N a b)
    (hka : N.kind a = .fan) (hkb : N.kind b = .replicator lv ds)
    (hfresh : ∀ k, k < 2 + ds.length → base + k ∉ N.nodes) :
    let sp := bipartiteCommSpec a b base 2 ds.length
      (fun _ ↦ .replicator lv ds) (fun _ ↦ .fan)
    let hv : ValidSpec N sp := validSpec_bipartiteCommSpec hap hfresh
      (by simp [hka]) (by simp [hkb])
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    ∃ role' : ℕ → NodeRole, HasPortDualityWith (applySpec N sp hv) role' ∧
      ((role' base = .repIn ∧ role' (base + 1) = .repOut) ∨
       (role' base = .repOut ∧ role' (base + 1) = .repIn)) := by
  intro sp hv
  have hpol_ab : (role b).portPolarity 0 = ((role a).portPolarity 0).dual := by
    have h := hd.2 (a, 0) ⟨hap.1, by simp [hka]⟩
    rwa [hap.2.2.2.2.2] at h
  have hra := hd.1 a hap.1; rw [hka] at hra
  have hrb := hd.1 b hap.2.1; rw [hkb] at hrb
  have hbuild : ∀ (r0 r1 rF : NodeRole),
      (r0 = .repIn ∧ r1 = .repOut ∧ rF = .lamRole ∧ role a = .lamRole ∧ role b = .repIn) ∨
      (r0 = .repOut ∧ r1 = .repIn ∧ rF = .appRole ∧ role a = .appRole ∧ role b = .repOut) →
      ∃ role' : ℕ → NodeRole, HasPortDualityWith (applySpec N sp hv) role' ∧
        role' base = r0 ∧ role' (base + 1) = r1 := by
    intro r0 r1 rF hcase
    let role' : ℕ → NodeRole := fun v ↦
      if v = base then r0
      else if v = base + 1 then r1
      else if base + 2 ≤ v ∧ v - (base + 2) < ds.length then rF
      else role v
    refine ⟨role', hasPortDuality_applySpec hv hd ?_ ?_ (by intro _ h; cases h) ?_ ?_,
      by simp [role'], by simp [role']⟩
    · intro v hvOld
      have hvN : v ∈ N.nodes := (Finset.mem_sdiff.1 hvOld).1
      have h0 : v ≠ base := fun h ↦ hfresh 0 (by omega) (by simpa [h] using hvN)
      have h1 : v ≠ base + 1 := fun h ↦ hfresh 1 (by omega) (by simpa [h] using hvN)
      have h2 : ¬ (base + 2 ≤ v ∧ v - (base + 2) < ds.length) := fun ⟨hge, hlt⟩ ↦
        hfresh (2 + (v - (base + 2))) (by omega)
          (by have h : base + (2 + (v - (base + 2))) = v := by omega
              rw [h]; exact hvN)
      simp [role', h0, h1, h2]
    · intro p hp
      simp only [sp, bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map,
        List.mem_range] at hp
      rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> rcases hcase with ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _,
          _⟩ <;>
          simp [role', NodeRole.matchesKind]
      · have h0 : base + 2 + j ≠ base := by omega
        have h1 : base + 2 + j ≠ base + 1 := by omega
        rcases hcase with ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ <;>
          simp [role', h0, h1, hj, NodeRole.matchesKind]
    · intro e he
      simp only [sp, bipartiteCommSpec_boundaryMap, List.mem_append, List.mem_map,
        List.mem_range] at he
      rcases he with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;>
          rcases hcase with ⟨rfl, rfl, rfl, ha, hb⟩ | ⟨rfl, rfl, rfl, ha, hb⟩ <;>
          simp [role', ha, NodeRole.portPolarity]
      · have h0 : base + 2 + j ≠ base := by omega
        have h1 : base + 2 + j ≠ base + 1 := by omega
        rcases hcase with ⟨rfl, rfl, rfl, ha, hb⟩ | ⟨rfl, rfl, rfl, ha, hb⟩ <;>
          simp [role', h0, h1, hj, hb, NodeRole.portPolarity]
    · intro e he
      simp only [sp, bipartiteCommSpec_internalWires, List.mem_flatMap, List.mem_map,
        List.mem_range] at he
      obtain ⟨i, hi, j, hj, rfl⟩ := he
      have h0 : base + 2 + j ≠ base := by omega
      have h1 : base + 2 + j ≠ base + 1 := by omega
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;>
        rcases hcase with ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ <;>
        simp [role', h0, h1, hj, NodeRole.portPolarity, Polarity.dual]
  cases h1 : role a <;> cases h2 : role b <;>
    simp only [h1, h2, NodeRole.matchesKind, NodeRole.portPolarity, Polarity.dual]
      at hra hrb hpol_ab <;>
    try contradiction
  · obtain ⟨role', hd', h0, h1'⟩ := hbuild .repIn .repOut .lamRole
      (Or.inl ⟨rfl, rfl, rfl, h1, h2⟩)
    exact ⟨role', hd', Or.inl ⟨h0, h1'⟩⟩
  · obtain ⟨role', hd', h0, h1'⟩ := hbuild .repOut .repIn .appRole
      (Or.inr ⟨rfl, rfl, rfl, h1, h2⟩)
    exact ⟨role', hd', Or.inr ⟨h0, h1'⟩⟩


end Papers.arxiv_2505_20314
