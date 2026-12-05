module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.SubfunctionStructureClauses
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

/-!
# Topological Ordering and Neighbor Structure (Lemma 15)

This module develops two key ingredients for the structural analysis of once-appearance branching
programs (`IsOnceAppearance`) computing `gammaPrime n`:

1. **Path lifting across `restrictNodes`** (`reachesOn_tgt_of_restrictNodes`,
   `reachesOn_of_reachesOn_restrictNodes`, `exists_last_fixed_before_tgt`): bridges executions in a
   restricted program `restrictBP B fix` back to executions in `B`, isolating the chain of fixed
   query nodes contracted along any edge.
2. **Topological ordering of query nodes** (`qNode`, `topOrderEmb`, `posOf`, `topLabel`): orders
   all `3 * n` query nodes of an oaBP `B` computing `gammaPrime n` in strictly decreasing `Fin.val`
   index order (the canonical topological execution order of `BranchingProgram.Nodes`).
3. **Lemma 15** (`lemma15_neighbor_and_dagger`): establishes the neighbor mapping `π : Fin n →
   Fin n` pairing each `y_i` with an adjacent `x_{π i}` in the topological order, together with
   property `(†)`: whenever `x_{π i}` precedes both `y_i` and `z_i`, its `1`-edge does not lead to
   a constant-`true` node (and in particular not to `.sink true`).
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits

public section

/-! ### Path Lifting and Contraction Analysis for `restrictNodes` -/

section RestrictLift

/-- Target projection `(restrictNodes fix Q).2` is idempotent. -/
theorem restrictNodes_tgt_idem {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) (u : Fin n),
      (restrictNodes fix Q).2 ((restrictNodes fix Q).2 u) = (restrictNodes fix Q).2 u
  | _, .empty, u => u.elim0
  | _, .node Q step, u => by
    induction u using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [restrictNodes]
      | branch i next =>
        dsimp only [restrictNodes]
        cases hfix : fix i with
        | none => simp
        | some b =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          exact congrArg Fin.castSucc (restrictNodes_tgt_idem fix Q (next b))
    | cast u' =>
      cases step with
      | sink b =>
        dsimp only [restrictNodes]
        simp only [Fin.lastCases_castSucc]
        exact congrArg Fin.castSucc (restrictNodes_tgt_idem fix Q u')
      | branch i next =>
        dsimp only [restrictNodes]
        cases fix i <;> simp only [Fin.lastCases_castSucc] <;>
          exact congrArg Fin.castSucc (restrictNodes_tgt_idem fix Q u')

/-- Along any assignment `x` consistent with `fix`, node `u` reaches its restricted target
`(restrictNodes fix Q).2 u` in `Q` while querying only variables fixed by `fix`. -/
theorem reachesOn_tgt_of_restrictNodes {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) {x : ι → Bool}
      (_hx : ∀ i b, fix i = some b → x i = b) (u : Fin n),
      ReachesOn Q x u ((restrictNodes fix Q).2 u)
  | _, .empty, _, _, u => u.elim0
  | _, .node Q step, x, hx, u => by
    have hlift : ∀ {a b : Fin _}, ReachesOn Q x a b →
        ReachesOn (Q.node step) x a.castSucc b.castSucc := by
      intro a b hr
      induction hr with
      | refl _ => exact ReachesOn.refl _
      | step hst _ ih =>
        refine ReachesOn.step (by rw [nodesStepLt_node_castSucc]; exact hst) ?_
        exact ih
    induction u using Fin.lastCases with
    | last =>
      cases step with
      | sink _ =>
        rw [restrictNodes_node_sink]
        simp only [Fin.lastCases_last]
        exact ReachesOn.refl _
      | branch i next =>
        cases hfix : fix i with
        | none =>
          rw [restrictNodes_node_branch_none _ _ _ _ hfix]
          simp only [Fin.lastCases_last]
          exact ReachesOn.refl _
        | some b =>
          rw [restrictNodes_node_branch_some _ _ _ _ hfix]
          simp only [Fin.lastCases_last]
          have hxb : x i = b := hx i b hfix
          refine ReachesOn.step (nodesStepLt_node_last Q (.branch i next)) ?_
          rw [hxb]
          exact hlift (reachesOn_tgt_of_restrictNodes fix Q hx (next b))
    | cast u' =>
      cases step with
      | sink _ =>
        rw [restrictNodes_node_sink]
        simp only [Fin.lastCases_castSucc]
        exact hlift (reachesOn_tgt_of_restrictNodes fix Q hx u')
      | branch i next =>
        cases hfix : fix i with
        | none =>
          rw [restrictNodes_node_branch_none _ _ _ _ hfix]
          simp only [Fin.lastCases_castSucc]
          exact hlift (reachesOn_tgt_of_restrictNodes fix Q hx u')
        | some b =>
          rw [restrictNodes_node_branch_some _ _ _ _ hfix]
          simp only [Fin.lastCases_castSucc]
          exact hlift (reachesOn_tgt_of_restrictNodes fix Q hx u')

/-- Lifting a concrete execution path from `restrictNodes fix Q` back to `Q` on any assignment `x`
consistent with `fix`. -/
theorem reachesOn_of_reachesOn_restrictNodes {ι : Type*} (fix : ι → Option Bool)
    {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) {x : ι → Bool}
    (hx : ∀ i b, fix i = some b → x i = b) {u v : Fin n}
    (hr : ReachesOn (restrictNodes fix Q).1 x ((restrictNodes fix Q).2 u) v) :
    ReachesOn Q x u v := by
  have haux : ∀ {s t : Fin n}, ReachesOn (restrictNodes fix Q).1 x s t →
      (restrictNodes fix Q).2 s = s → ReachesOn Q x s t := by
    intro s t hst hs
    induction hst with
    | refl _ => exact ReachesOn.refl _
    | @step a w i next' hqa hnext ih =>
      obtain ⟨⟨next, hq⟩, _⟩ := queriesAt_restrictNodes fix Q a i ⟨next', hqa⟩
      obtain ⟨_, hbr⟩ := restrictNodes_branch_next fix Q hq hqa
      have hstep_tgt : (next' (x i)).castLE (Nat.le_of_lt a.isLt) =
          (restrictNodes fix Q).2 ((next (x i)).castLE (Nat.le_of_lt a.isLt)) := hbr (x i)
      have hmid : ReachesOn Q x ((next (x i)).castLE (Nat.le_of_lt a.isLt))
          ((next' (x i)).castLE (Nat.le_of_lt a.isLt)) := by
        rw [hstep_tgt]
        exact reachesOn_tgt_of_restrictNodes fix Q hx _
      have hidem : (restrictNodes fix Q).2 ((next' (x i)).castLE (Nat.le_of_lt a.isLt)) =
          (next' (x i)).castLE (Nat.le_of_lt a.isLt) := by
        rw [hstep_tgt]
        exact restrictNodes_tgt_idem fix Q _
      exact ReachesOn.step hq (reachesOn_trans hmid (ih hidem))
  exact reachesOn_trans (reachesOn_tgt_of_restrictNodes fix Q hx u)
    (haux hr (restrictNodes_tgt_idem fix Q u))

/-- Every sink node is fixed by `(restrictNodes fix Q).2`. -/
theorem restrictNodes_tgt_eq_self_of_sink {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) {v : Fin n} {b : Bool},
      nodesStepLt Q v = .sink b → (restrictNodes fix Q).2 v = v
  | _, .empty, v, _, _ => v.elim0
  | _, .node Q step, v, b, hs => by
    induction v using Fin.lastCases with
    | last =>
      rw [nodesStepLt_node_last] at hs
      subst hs
      rw [restrictNodes_node_sink]; simp
    | cast u =>
      rw [nodesStepLt_node_castSucc] at hs
      have ih := restrictNodes_tgt_eq_self_of_sink fix Q hs
      cases step with
      | sink b' => rw [restrictNodes_node_sink]; simp [ih]
      | branch j next =>
        cases hfix : fix j with
        | none => rw [restrictNodes_node_branch_none _ _ _ _ hfix]; simp [ih]
        | some a => rw [restrictNodes_node_branch_some _ _ _ _ hfix]; simp [ih]

/-- Sink nodes remain sinks with the same output value under `restrictNodes`. -/
theorem nodesStepLt_restrictNodes_of_sink {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) {v : Fin n} {b : Bool},
      nodesStepLt Q v = .sink b → nodesStepLt (restrictNodes fix Q).1 v = .sink b
  | _, .empty, v, _, _ => v.elim0
  | _, .node Q step, v, b, hs => by
    induction v using Fin.lastCases with
    | last =>
      rw [nodesStepLt_node_last] at hs
      subst hs
      rw [restrictNodes_node_sink, nodesStepLt_node_last]
    | cast u =>
      rw [nodesStepLt_node_castSucc] at hs
      have ih := nodesStepLt_restrictNodes_of_sink fix Q hs
      cases step with
      | sink b' => rw [restrictNodes_node_sink, nodesStepLt_node_castSucc]; exact ih
      | branch j next =>
        cases hfix : fix j with
        | none =>
          rw [restrictNodes_node_branch_none _ _ _ _ hfix, nodesStepLt_node_castSucc]; exact ih
        | some a =>
          rw [restrictNodes_node_branch_some _ _ _ _ hfix, nodesStepLt_node_castSucc]; exact ih

/-- If `nodesStepLt Q s = .branch i next` with `fix i = some b`, then `restrictNodes` maps `s`
and `(next b).castLE _` to the same target node. -/
theorem restrictNodes_tgt_step_eq {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) {s : Fin n} {i : ι} {b : Bool}
      {next : Bool → Fin s.1},
      nodesStepLt Q s = .branch i next → fix i = some b →
      (restrictNodes fix Q).2 s = (restrictNodes fix Q).2 ((next b).castLE (Nat.le_of_lt s.isLt))
  | _, .empty, s, _, _, _, _, _ => s.elim0
  | _, .node Q step, s, i, b, next, hq, hfix => by
    induction s using Fin.lastCases with
    | last =>
      rw [nodesStepLt_node_last] at hq
      subst hq
      have hc : (next b).castLE (Nat.le_of_lt (Fin.last _).isLt) = (next b).castSucc := Fin.ext rfl
      rw [hc]
      rw [restrictNodes_node_branch_some _ _ _ _ hfix]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    | cast s0 =>
      rw [nodesStepLt_node_castSucc] at hq
      have hsub := restrictNodes_tgt_step_eq fix Q hq hfix
      have hc : (next b).castLE (Nat.le_of_lt s0.castSucc.isLt) =
          ((next b).castLE (Nat.le_of_lt s0.isLt)).castSucc := Fin.ext rfl
      rw [hc]
      cases step with
      | sink b' =>
        rw [restrictNodes_node_sink]
        simp only [Fin.lastCases_castSucc]
        exact congrArg Fin.castSucc hsub
      | branch j next' =>
        cases hfixj : fix j with
        | none =>
          rw [restrictNodes_node_branch_none _ _ _ _ hfixj]
          simp only [Fin.lastCases_castSucc]
          exact congrArg Fin.castSucc hsub
        | some a =>
          rw [restrictNodes_node_branch_some _ _ _ _ hfixj]
          simp only [Fin.lastCases_castSucc]
          exact congrArg Fin.castSucc hsub

/-- If `(restrictNodes fix Q).2 c ≠ c`, then on any `x` consistent with `fix`, there is a last
node `u` along the contraction path from `c` to `t = (restrictNodes fix Q).2 c` such that `u`
queries a variable fixed by `fix`, `ReachesOn Q x c u`, and `u`'s `x`-edge goes directly to `t` in
`Q`. -/
theorem exists_last_fixed_before_tgt {ι : Type*} (fix : ι → Option Bool)
    {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) {x : ι → Bool}
    (hx : ∀ i b, fix i = some b → x i = b) {c : Fin n}
    (hne : (restrictNodes fix Q).2 c ≠ c) :
    ∃ (u : Fin n) (i : ι) (b : Bool) (next : Bool → Fin u.1),
      ReachesOn Q x c u ∧
      nodesStepLt Q u = .branch i next ∧
      fix i = some b ∧
      (next b).castLE (Nat.le_of_lt u.isLt) = (restrictNodes fix Q).2 c := by
  let t := (restrictNodes fix Q).2 c
  suffices h : ∀ (s : Fin n), (restrictNodes fix Q).2 s = t → s ≠ t →
      ∃ (u : Fin n) (i : ι) (b : Bool) (next : Bool → Fin u.1),
        ReachesOn Q x s u ∧
        nodesStepLt Q u = .branch i next ∧
        fix i = some b ∧
        (next b).castLE (Nat.le_of_lt u.isLt) = t from h c rfl hne.symm
  intro s
  induction hk : s.1 using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    subst hk
    intro hst hsne
    have hneq_self : (restrictNodes fix Q).2 s ≠ s := by rw [hst]; exact hsne.symm
    obtain ⟨i, b, next, hq, hfix⟩ := restrictNodes_tgt_ne_imp fix Q hneq_self
    have hxb : x i = b := hx i b hfix
    let s' := (next b).castLE (Nat.le_of_lt s.isLt)
    have hs'_tgt : (restrictNodes fix Q).2 s' = t := by
      rw [← restrictNodes_tgt_step_eq fix Q hq hfix, hst]
    by_cases hEq : s' = t
    · exact ⟨s, i, b, next, ReachesOn.refl s, hq, hfix, hEq⟩
    · obtain ⟨u, j, b', next', hr', hqu, hfix', hlast⟩ :=
        ih s'.1 (next b).isLt s' rfl hs'_tgt hEq
      have hr : ReachesOn Q x s u := by
        refine ReachesOn.step hq ?_
        rw [hxb]
        exact hr'
      exact ⟨u, j, b', next', hr, hqu, hfix', hlast⟩

/-- In `restrictNodes fix Q`, if `c` evaluates to `b` on `x` (consistent with `fix`) in `Q`,
it has the same value at `(restrictNodes fix Q).2 c` in the restricted program. -/
theorem eval_restrictNodes_tgt {ι : Type*} (fix : ι → Option Bool)
    {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) {x : ι → Bool}
    (hx : ∀ i b, fix i = some b → x i = b) (c : Fin n) :
    (restrictNodes fix Q).1.eval x ((restrictNodes fix Q).2 c) = Q.eval x c :=
  restrictNodes_eval fix Q c hx

end RestrictLift

/-! ### Topological Ordering of Query Nodes in an oaBP Computing `gammaPrime n` -/

section TopOrder

variable {n : ℕ}

/-- Every variable `var : Fin (3 * n)` has a query node in any oaBP `B` computing `gammaPrime n`. -/
theorem exists_queryNode_of_gammaPrime {B : BranchingProgram (Fin (3 * n)) Bool}
    (hf : ComputesGammaPrime n B.eval) (var : Fin (3 * n)) :
    ∃ u : Fin B.size, QueriesAt B.nodes u var := by
  have hn : 0 < n := by have := var.isLt; omega
  obtain ⟨u, _, hqu⟩ := mem_subVars.mp (mem_subVars_of_essentialAt (gammaPrime_essentialAt hn
    hf var))
  exact ⟨u, hqu⟩

/-- The unique query node of variable `var` in an oaBP `B` computing `gammaPrime n`. -/
@[expose] noncomputable def qNode (B : BranchingProgram (Fin (3 * n)) Bool)
    (hf : ComputesGammaPrime n B.eval) (var : Fin (3 * n)) : Fin B.size :=
  nodeOf B (exists_queryNode_of_gammaPrime hf) var

theorem queriesAt_qNode {B : BranchingProgram (Fin (3 * n)) Bool}
    (hf : ComputesGammaPrime n B.eval) (var : Fin (3 * n)) :
    QueriesAt B.nodes (qNode B hf var) var :=
  queriesAt_nodeOf B (exists_queryNode_of_gammaPrime hf) var

theorem qNode_eq_of_queriesAt {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval)
    {u : Fin B.size} {var : Fin (3 * n)} (hqu : QueriesAt B.nodes u var) :
    qNode B hf var = u :=
  nodeOf_eq_of_queriesAt B hoa (exists_queryNode_of_gammaPrime hf) hqu

theorem qNode_injective {B : BranchingProgram (Fin (3 * n)) Bool}
    (hf : ComputesGammaPrime n B.eval) :
    Function.Injective (qNode B hf) :=
  nodeOf_injective B (exists_queryNode_of_gammaPrime hf)

/-- The set of query nodes of `B` is precisely the image of `qNode B hf`, and has size `3 * n`. -/
theorem queryNodes_eq_image_qNode {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) :
    queryNodes B.nodes = Finset.univ.image (qNode B hf) := by
  ext u
  rw [mem_queryNodes_iff, Finset.mem_image]
  constructor
  · rintro ⟨var, hqu⟩
    exact ⟨var, Finset.mem_univ var, qNode_eq_of_queriesAt hoa hf hqu⟩
  · rintro ⟨var, _, rfl⟩
    exact ⟨var, queriesAt_qNode hf var⟩

theorem card_queryNodes_eq {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) :
    (queryNodes B.nodes).card = 3 * n := by
  rw [queryNodes_eq_image_qNode hoa hf,
    Finset.card_image_of_injective _ (qNode_injective hf), Finset.card_univ, Fintype.card_fin]

/-- The `k`-th query node of `B` in topological (strictly decreasing `Fin.val`) order:
`topNode 0` has the largest `Fin B.size` index and `topNode (3 * n - 1)` has the smallest. -/
@[expose] noncomputable def topNode (B : BranchingProgram (Fin (3 * n)) Bool)
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (k : Fin (3 * n)) :
    Fin B.size :=
  (queryNodes B.nodes).orderEmbOfFin (card_queryNodes_eq hoa hf) k.rev

theorem topNode_mem_queryNodes {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (k : Fin (3 * n)) :
    topNode B hoa hf k ∈ queryNodes B.nodes :=
  Finset.orderEmbOfFin_mem _ (card_queryNodes_eq hoa hf) k.rev

theorem topNode_lt_iff {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (k₁ k₂ : Fin (3 * n)) :
    (topNode B hoa hf k₂).1 < (topNode B hoa hf k₁).1 ↔ k₁.1 < k₂.1 := by
  have h := ((queryNodes B.nodes).orderEmbOfFin (card_queryNodes_eq hoa hf)).lt_iff_lt
    (a := k₂.rev) (b := k₁.rev)
  change (topNode B hoa hf k₂) < (topNode B hoa hf k₁) ↔ _ at h
  simp only [Fin.lt_def, Fin.val_rev] at h ⊢
  omega

theorem topNode_injective {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) :
    Function.Injective (topNode B hoa hf) := by
  intro k₁ k₂ h
  have h1 := ((queryNodes B.nodes).orderEmbOfFin (card_queryNodes_eq hoa hf)).injective h
  exact Fin.rev_injective h1

/-- The variable label at topological position `k : Fin (3 * n)`. -/
@[expose] noncomputable def topLabelFun (B : BranchingProgram (Fin (3 * n)) Bool)
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (k : Fin (3 * n)) :
    Fin (3 * n) :=
  ((mem_queryNodes_iff B.nodes).mp (topNode_mem_queryNodes hoa hf k)).choose

theorem queriesAt_topNode {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (k : Fin (3 * n)) :
    QueriesAt B.nodes (topNode B hoa hf k) (topLabelFun B hoa hf k) :=
  ((mem_queryNodes_iff B.nodes).mp (topNode_mem_queryNodes hoa hf k)).choose_spec

theorem qNode_topLabelFun {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (k : Fin (3 * n)) :
    qNode B hf (topLabelFun B hoa hf k) = topNode B hoa hf k :=
  qNode_eq_of_queriesAt hoa hf (queriesAt_topNode hoa hf k)

theorem topLabelFun_bijective {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) :
    Function.Bijective (topLabelFun B hoa hf) := by
  have hinj : Function.Injective (topLabelFun B hoa hf) := by
    intro k₁ k₂ h
    have h1 := queriesAt_topNode hoa hf k₁
    rw [h] at h1
    exact topNode_injective hoa hf (hoa _ _ _ h1 (queriesAt_topNode hoa hf k₂))
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- Bijection between topological positions `k : Fin (3 * n)` and variable indices
`var : Fin (3 * n)`. -/
@[expose] noncomputable def topLabel (B : BranchingProgram (Fin (3 * n)) Bool)
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) :
    Equiv.Perm (Fin (3 * n)) :=
  Equiv.ofBijective (topLabelFun B hoa hf) (topLabelFun_bijective hoa hf)

/-- Topological position `posOf var : Fin (3 * n)` of variable `var` (where `0` is earliest /
largest `Fin B.size` index). -/
@[expose] noncomputable def posOf (B : BranchingProgram (Fin (3 * n)) Bool)
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) :
    Equiv.Perm (Fin (3 * n)) :=
  (topLabel B hoa hf).symm

theorem qNode_topLabel {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (k : Fin (3 * n)) :
    qNode B hf (topLabel B hoa hf k) = topNode B hoa hf k :=
  qNode_topLabelFun hoa hf k

@[simp] theorem topLabel_posOf {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (var : Fin (3 * n)) :
    topLabel B hoa hf (posOf B hoa hf var) = var :=
  Equiv.apply_symm_apply _ var

theorem topNode_posOf {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (var : Fin (3 * n)) :
    topNode B hoa hf (posOf B hoa hf var) = qNode B hf var := by
  have h := qNode_topLabel hoa hf (posOf B hoa hf var)
  simpa using h.symm

theorem posOf_lt_iff {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (v₁ v₂ : Fin (3 * n)) :
    (posOf B hoa hf v₁).1 < (posOf B hoa hf v₂).1 ↔ (qNode B hf v₂).1 < (qNode B hf v₁).1 := by
  rw [← topNode_lt_iff hoa hf, topNode_posOf, topNode_posOf]

/-- Two variables `v₁` and `v₂` are immediate neighbors in the topological order (`posOf v₁ + 1 =
posOf v₂` or `posOf v₂ + 1 = posOf v₁`). -/
@[expose] def TopNeighbors (B : BranchingProgram (Fin (3 * n)) Bool)
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (v₁ v₂ : Fin (3 * n)) : Prop :=
  (posOf B hoa hf v₁).1 + 1 = (posOf B hoa hf v₂).1 ∨
  (posOf B hoa hf v₂).1 + 1 = (posOf B hoa hf v₁).1

theorem topNeighbors_iff {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (v₁ v₂ : Fin (3 * n)) :
    TopNeighbors B hoa hf v₁ v₂ ↔
      (posOf B hoa hf v₁).1 + 1 = (posOf B hoa hf v₂).1 ∨
      (posOf B hoa hf v₂).1 + 1 = (posOf B hoa hf v₁).1 :=
  Iff.rfl

/-- Criterion for immediate successor in `posOf`: `v₁` immediately precedes `v₂` iff
`qNode v₂ < qNode v₁` and no variable has its query node strictly between `qNode v₂` and
`qNode v₁`. -/
theorem posOf_succ_eq_iff {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) {v₁ v₂ : Fin (3 * n)} :
    (posOf B hoa hf v₁).1 + 1 = (posOf B hoa hf v₂).1 ↔
      (qNode B hf v₂).1 < (qNode B hf v₁).1 ∧
      ∀ v₃ : Fin (3 * n), ¬ ((qNode B hf v₂).1 < (qNode B hf v₃).1 ∧
        (qNode B hf v₃).1 < (qNode B hf v₁).1) := by
  constructor
  · intro h
    refine ⟨(posOf_lt_iff hoa hf v₁ v₂).mp (by omega), fun v₃ ⟨h1, h2⟩ => ?_⟩
    have p1 := (posOf_lt_iff hoa hf v₃ v₂).mpr h1
    have p2 := (posOf_lt_iff hoa hf v₁ v₃).mpr h2
    omega
  · rintro ⟨hlt, hno⟩
    have plt : (posOf B hoa hf v₁).1 < (posOf B hoa hf v₂).1 := (posOf_lt_iff hoa hf v₁ v₂).mpr hlt
    by_contra hne
    have hlt2 : (posOf B hoa hf v₁).1 + 1 < (posOf B hoa hf v₂).1 := by omega
    let k : Fin (3 * n) := ⟨(posOf B hoa hf v₁).1 + 1, by omega⟩
    let v₃ := topLabel B hoa hf k
    have hp3 : posOf B hoa hf v₃ = k := Equiv.symm_apply_apply _ k
    have h1 : (qNode B hf v₂).1 < (qNode B hf v₃).1 :=
      (posOf_lt_iff hoa hf v₃ v₂).mp (by rw [hp3]; exact hlt2)
    have h2 : (qNode B hf v₃).1 < (qNode B hf v₁).1 :=
      (posOf_lt_iff hoa hf v₁ v₃).mp (by rw [hp3]; exact Nat.lt_succ_self _)
    exact hno v₃ ⟨h1, h2⟩

end TopOrder

/-! ### Helper: Every `z`-Node Is Reached on `(1^n, 0^n, 0^n)` in `B₁` and `B` -/

section ZNodeReach

variable {n : ℕ}

/-- In `B₁ = restrictBP B (fixX n true)`, the input `(1^n, 0^n, 0^n)` reaches every `z`-query
node `qNode B hf (zIdx i)` (and hence lifts to `B`). -/
theorem reachesOn_onesX_zerosYZ_zNode {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) (i : Fin n) :
    let s0 : BitString (3 * n) := packXYZ' onesVec zerosVec zerosVec
    ReachesOn (restrictBP B (fixX n true)).nodes s0 (restrictBP B (fixX n true)).start
      (qNode B hf (zIdx i)) ∧
    ReachesOn B.nodes s0 B.start (qNode B hf (zIdx i)) := by
  intro s0
  let B1 := restrictBP B (fixX n true)
  have hoa1 : IsOnceAppearance B1 := isOnceAppearance_restrictBP B (fixX n true) hoa
  let uz := qNode B hf (zIdx i)
  have hquz_B : QueriesAt B.nodes uz (zIdx i) := queriesAt_qNode hf (zIdx i)
  have hfixz : fixX n true (zIdx i) = none := by simp
  have hquz_B1 : QueriesAt B1.nodes uz (zIdx i) :=
    (queriesAt_restrictNodes_iff (fixX n true) B.nodes uz (zIdx i)).mpr ⟨hquz_B, hfixz⟩
  have hreach1 : ReachesOn B1.nodes s0 B1.start uz := by
    by_contra hno
    let s1 := Function.update s0 (zIdx i) true
    have hsame : B1.eval s1 = B1.eval s0 := by
      suffices hs : ∀ (s : Fin B1.size), ¬ ReachesOn B1.nodes s0 s uz →
          B1.nodes.eval s1 s = B1.nodes.eval s0 s from hs B1.start hno
      intro s hs_no
      induction hk : s.1 using Nat.strong_induction_on generalizing s with
      | ind k ih =>
        subst hk
        rw [eval_eq_nodesStepLt B1.nodes s1 s, eval_eq_nodesStepLt B1.nodes s0 s]
        cases hst : nodesStepLt B1.nodes s with
        | sink _ => rfl
        | branch j next =>
          have hsne : s ≠ uz := fun h => hs_no (h ▸ ReachesOn.refl s)
          have hjne : j ≠ zIdx i := fun h =>
            hsne (hoa1 s uz j ⟨next, hst⟩ (h ▸ hquz_B1))
          have hxj : s1 j = s0 j := Function.update_of_ne hjne (v := true) s0
          have hno' :
              ¬ ReachesOn B1.nodes s0 ((next (s0 j)).castLE (Nat.le_of_lt s.isLt)) uz :=
            fun hr => hs_no (ReachesOn.step hst hr)
          simp only [hxj]
          exact ih _ (next (s0 j)).isLt _ hno' rfl
    have h0 : B1.eval s0 = false := by
      rw [eval_restrictX B true s0]
      have hg := gammaPrime_clause2 (unpackY' s0) (unpackZ' s0)
      have h1 : (fun _ : Fin n => true) = onesVec := rfl
      rw [h1, hf _ _ hg]
      simp [s0]
    have h1 : B1.eval s1 = true := by
      rw [eval_restrictX B true s1]
      have hg := gammaPrime_clause2 (unpackY' s1) (unpackZ' s1)
      have h1' : (fun _ : Fin n => true) = onesVec := rfl
      rw [h1', hf _ _ hg]
      exact decide_eq_true ⟨i, by simp [s1]⟩
    rw [h1, h0] at hsame
    cases hsame
  have hcons : ∀ k b, fixX n true k = some b → s0 k = b := by
    intro k b hk
    rcases eq_xIdx_or_yIdx_or_zIdx k with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [fixX_xIdx, Option.some.injEq] at hk
      subst hk; simp [s0]
    · simp at hk
    · simp at hk
  exact ⟨hreach1, reachesOn_of_reachesOn_restrictNodes (fixX n true) B.nodes hcons hreach1⟩

/-- Every `z`-node `qNode B hf (zIdx i)` is also reached in `B` on `(1^n, 0^n, e_j)` whenever
`(qNode B hf (zIdx j)).1 ≤ (qNode B hf (zIdx i)).1` (in particular, for `j = i`). -/
theorem reachesOn_onesX_unitZ_zNode {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) {i j : Fin n}
    (hle : (qNode B hf (zIdx j)).1 ≤ (qNode B hf (zIdx i)).1) :
    ReachesOn B.nodes (packXYZ' onesVec zerosVec (unitVec j)) B.start (qNode B hf (zIdx i)) := by
  have h0 := (reachesOn_onesX_zerosYZ_zNode hoa hf i).2
  refine reachesOn_of_eq_on_sub h0 fun u var hqu _ hlt => ?_
  rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · simp
  · simp
  · by_cases hrg : r = j
    · subst hrg
      have hu := qNode_eq_of_queriesAt hoa hf hqu
      omega
    · simp [hrg]

end ZNodeReach

/-! ### Lemma 15: Neighbor Mapping `π` and Property `(†)` -/

section Lemma15

variable {n : ℕ}

/-- In `B₀ = restrictBP B (fixX n false)`, every block `(a_r, b_r)` from `lemma13_restrictX_false`
is strictly ordered below earlier blocks, and no `y`/`z`-variable lies strictly between `a_r` and
`b_r`, nor strictly between `b_r` and `a_{r+1}` (or below `b_{n-1}`). -/
theorem blocks_no_yz_between {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval)
    {blocks : List (Fin n × Fin B.size × Fin B.size)}
    (_hnodup : (blocks.map Prod.fst).Nodup)
    (hmem : ∀ i : Fin n, i ∈ blocks.map Prod.fst)
    (hspec : ∀ idx (hidx : idx < blocks.length),
      let cur := blocks[idx]
      let tail? := if h2 : idx + 1 < blocks.length then some blocks[idx + 1].2.1 else none
      IsYZBlock (restrictBP B (fixX n false)) cur.1 cur.2.1 cur.2.2 tail?) :
    (∀ idx (hidx : idx < blocks.length),
      let cur := blocks[idx]
      (cur.2.1 = qNode B hf (yIdx cur.1) ∧ cur.2.2 = qNode B hf (zIdx cur.1)) ∨
      (cur.2.1 = qNode B hf (zIdx cur.1) ∧ cur.2.2 = qNode B hf (yIdx cur.1))) ∧
    (∀ idx₁ idx₂ (h1 : idx₁ < blocks.length) (h2 : idx₂ < blocks.length),
      idx₁ < idx₂ → blocks[idx₂].2.1.1 < blocks[idx₁].2.2.1) ∧
    (∀ idx (hidx : idx < blocks.length) (j : Fin n),
      let cur := blocks[idx]
      (¬ (cur.2.2.1 < (qNode B hf (yIdx j)).1 ∧ (qNode B hf (yIdx j)).1 < cur.2.1.1)) ∧
      (¬ (cur.2.2.1 < (qNode B hf (zIdx j)).1 ∧ (qNode B hf (zIdx j)).1 < cur.2.1.1))) ∧
    (∀ idx (hidx : idx < blocks.length) (h2 : idx + 1 < blocks.length) (j : Fin n),
      (¬ (blocks[idx + 1].2.1.1 < (qNode B hf (yIdx j)).1 ∧
          (qNode B hf (yIdx j)).1 < blocks[idx].2.2.1)) ∧
      (¬ (blocks[idx + 1].2.1.1 < (qNode B hf (zIdx j)).1 ∧
          (qNode B hf (zIdx j)).1 < blocks[idx].2.2.1))) ∧
    (∀ (hpos : 0 < blocks.length) (j : Fin n),
      (qNode B hf (yIdx j)).1 ≤ blocks[0].2.1.1 ∧
      (qNode B hf (zIdx j)).1 ≤ blocks[0].2.1.1 ∧
      blocks[blocks.length - 1].2.2.1 ≤ (qNode B hf (yIdx j)).1 ∧
      blocks[blocks.length - 1].2.2.1 ≤ (qNode B hf (zIdx j)).1) := by
  let B0 := restrictBP B (fixX n false)
  have hpair : ∀ idx (hidx : idx < blocks.length),
      let cur := blocks[idx]
      (cur.2.1 = qNode B hf (yIdx cur.1) ∧ cur.2.2 = qNode B hf (zIdx cur.1)) ∨
      (cur.2.1 = qNode B hf (zIdx cur.1) ∧ cur.2.2 = qNode B hf (yIdx cur.1)) := by
    intro idx hidx
    have hb := (hspec idx hidx).2.1
    rcases hb with ⟨hy, hz⟩ | ⟨hz, hy⟩
    · left
      exact ⟨(qNode_eq_of_queriesAt hoa hf (queriesAt_restrictNodes _ _ _ _ hy).1).symm,
        (qNode_eq_of_queriesAt hoa hf (queriesAt_restrictNodes _ _ _ _ hz).1).symm⟩
    · right
      exact ⟨(qNode_eq_of_queriesAt hoa hf (queriesAt_restrictNodes _ _ _ _ hz).1).symm,
        (qNode_eq_of_queriesAt hoa hf (queriesAt_restrictNodes _ _ _ _ hy).1).symm⟩
  have hstep_lt : ∀ idx (h2 : idx + 1 < blocks.length),
      blocks[idx + 1].2.1.1 < blocks[idx].2.2.1 := by
    intro idx h2
    have hidx : idx < blocks.length := by omega
    have hb := (hspec idx hidx).2.2.1
    obtain ⟨_, _, _, _, htail⟩ := hb
    simp only [h2, ↓reduceDIte] at htail
    exact htail.1
  have hlt_all : ∀ idx₁ idx₂ (h1 : idx₁ < blocks.length) (h2 : idx₂ < blocks.length),
      idx₁ < idx₂ → blocks[idx₂].2.1.1 < blocks[idx₁].2.2.1 := by
    intro idx₁ idx₂ h1 h2 hlt
    induction idx₂ with
    | zero => omega
    | succ k ih =>
      by_cases hEq : idx₁ = k
      · subst hEq; exact hstep_lt idx₁ h2
      · have hk : k < blocks.length := by omega
        have hprev := ih hk (by omega)
        have hba : blocks[k].2.2.1 < blocks[k].2.1.1 := (hspec k hk).1
        have hnext := hstep_lt k h2
        omega
  have hloc : ∀ j : Fin n, ∃ idx, ∃ hidx : idx < blocks.length, blocks[idx].1 = j := by
    intro j
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (hmem j)
    refine ⟨idx, by simpa using hidx, ?_⟩
    simpa using hget
  have hbound : ∀ (j : Fin n) (idx : ℕ) (hidx : idx < blocks.length),
      blocks[idx].1 = j →
      ((qNode B hf (yIdx j)).1 = blocks[idx].2.1.1 ∨ (qNode B hf (yIdx j)).1 = blocks[idx].2.2.1) ∧
      ((qNode B hf (zIdx j)).1 = blocks[idx].2.1.1 ∨
        (qNode B hf (zIdx j)).1 = blocks[idx].2.2.1) := by
    intro j idx hidx heq
    subst heq
    rcases hpair idx hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨.inl (congrArg Fin.val h1.symm), .inr (congrArg Fin.val h2.symm)⟩
    · exact ⟨.inr (congrArg Fin.val h2.symm), .inl (congrArg Fin.val h1.symm)⟩
  have h_order_node : ∀ (idx idx' : ℕ) (hidx : idx < blocks.length) (hidx' : idx' < blocks.length)
      (u : Fin B.size), (u.1 = blocks[idx'].2.1.1 ∨ u.1 = blocks[idx'].2.2.1) →
      (idx' < idx → blocks[idx].2.1.1 < u.1) ∧
      (idx < idx' → u.1 < blocks[idx].2.2.1) ∧
      (idx' = idx → u.1 = blocks[idx].2.1.1 ∨ u.1 = blocks[idx].2.2.1) := by
    intro idx idx' hidx hidx' u hu
    have hba' : blocks[idx'].2.2.1 < blocks[idx'].2.1.1 := (hspec idx' hidx').1
    refine ⟨fun hlt => ?_, fun hlt => ?_, fun heq => by subst heq; exact hu⟩
    · have h1 := hlt_all idx' idx hidx' hidx hlt
      rcases hu with hu | hu <;> omega
    · have h1 := hlt_all idx idx' hidx hidx' hlt
      rcases hu with hu | hu <;> omega
  refine ⟨hpair, hlt_all, ?_, ?_, ?_⟩
  · intro idx hidx j
    obtain ⟨idx', hidx', hj'⟩ := hloc j
    have ⟨hy, hz⟩ := hbound j idx' hidx' hj'
    constructor
    · rintro ⟨h1, h2⟩
      have ho := h_order_node idx idx' hidx hidx' (qNode B hf (yIdx j)) hy
      rcases lt_trichotomy idx' idx with hlt | rfl | hgt
      · have := ho.1 hlt; omega
      · rcases ho.2.2 rfl with h | h <;> omega
      · have := ho.2.1 hgt; omega
    · rintro ⟨h1, h2⟩
      have ho := h_order_node idx idx' hidx hidx' (qNode B hf (zIdx j)) hz
      rcases lt_trichotomy idx' idx with hlt | rfl | hgt
      · have := ho.1 hlt; omega
      · rcases ho.2.2 rfl with h | h <;> omega
      · have := ho.2.1 hgt; omega
  · intro idx hidx h2 j
    obtain ⟨idx', hidx', hj'⟩ := hloc j
    have ⟨hy, hz⟩ := hbound j idx' hidx' hj'
    constructor
    · rintro ⟨h1, h2'⟩
      rcases le_or_gt idx' idx with hle | hgt
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · have hba := (hspec idx' hidx).1
          rcases hy with hy | hy <;> omega
        · have := (h_order_node idx idx' hidx hidx' (qNode B hf (yIdx j)) hy).1 hlt
          have hba := (hspec idx hidx).1
          omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with hEq | hlt
        · have hy' : (qNode B hf (yIdx j)).1 = blocks[idx + 1].2.1.1 ∨
              (qNode B hf (yIdx j)).1 = blocks[idx + 1].2.2.1 := by
            simpa [← hEq, Nat.succ_eq_add_one] using hy
          have hba := (hspec (idx + 1) h2).1
          rcases hy' with hy' | hy' <;> omega
        · have := (h_order_node (idx + 1) idx' h2 hidx' (qNode B hf (yIdx j)) hy).2.1 hlt
          have hba := (hspec (idx + 1) h2).1
          omega
    · rintro ⟨h1, h2'⟩
      rcases le_or_gt idx' idx with hle | hgt
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · have hba := (hspec idx' hidx).1
          rcases hz with hz | hz <;> omega
        · have := (h_order_node idx idx' hidx hidx' (qNode B hf (zIdx j)) hz).1 hlt
          have hba := (hspec idx hidx).1
          omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with hEq | hlt
        · have hz' : (qNode B hf (zIdx j)).1 = blocks[idx + 1].2.1.1 ∨
              (qNode B hf (zIdx j)).1 = blocks[idx + 1].2.2.1 := by
            simpa [← hEq, Nat.succ_eq_add_one] using hz
          have hba := (hspec (idx + 1) h2).1
          rcases hz' with hz' | hz' <;> omega
        · have := (h_order_node (idx + 1) idx' h2 hidx' (qNode B hf (zIdx j)) hz).2.1 hlt
          have hba := (hspec (idx + 1) h2).1
          omega
  · intro hpos j
    obtain ⟨idx', hidx', hj'⟩ := hloc j
    have ⟨hy, hz⟩ := hbound j idx' hidx' hj'
    have hlast : blocks.length - 1 < blocks.length := by omega
    have hba0 := (hspec 0 hpos).1
    have hbal := (hspec (blocks.length - 1) hlast).1
    have h_le0 : ∀ u : Fin B.size,
        (u.1 = blocks[idx'].2.1.1 ∨ u.1 = blocks[idx'].2.2.1) → u.1 ≤ blocks[0].2.1.1 := by
      intro u hu
      rcases Nat.eq_zero_or_pos idx' with rfl | hgt
      · rcases hu with hu | hu <;> omega
      · have := (h_order_node 0 idx' hpos hidx' u hu).2.1 hgt; omega
    have h_gel : ∀ u : Fin B.size,
        (u.1 = blocks[idx'].2.1.1 ∨ u.1 = blocks[idx'].2.2.1) →
        blocks[blocks.length - 1].2.2.1 ≤ u.1 := by
      intro u hu
      by_cases hEq : idx' = blocks.length - 1
      · subst hEq; rcases hu with hu | hu <;> omega
      · have hlt : idx' < blocks.length - 1 := by omega
        have := (h_order_node (blocks.length - 1) idx' hlast hidx' u hu).1 hlt; omega
    exact ⟨h_le0 _ hy, h_le0 _ hz, h_gel _ hy, h_gel _ hz⟩

/-- Helper: if an `x`-node `ux` lies in the open interval `(lo, hi)` (where no `y`/`z`-node lies
in `(lo, hi)`), then choosing the extreme `x`-node in `(lo, hi)` yields an immediate neighbor of
the endpoint (`lo` or `hi`). -/
theorem exists_x_neighbor_above {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval)
    {v : Fin (3 * n)} {hi : ℕ}
    (hno_yz : ∀ j : Fin n,
      ¬ ((qNode B hf v).1 < (qNode B hf (yIdx j)).1 ∧ (qNode B hf (yIdx j)).1 < hi) ∧
      ¬ ((qNode B hf v).1 < (qNode B hf (zIdx j)).1 ∧ (qNode B hf (zIdx j)).1 < hi))
    (hex : ∃ k : Fin n, (qNode B hf v).1 < (qNode B hf (xIdx k)).1 ∧
      (qNode B hf (xIdx k)).1 < hi) :
    ∃ k : Fin n, (posOf B hoa hf (xIdx k)).1 + 1 = (posOf B hoa hf v).1 ∧
      (qNode B hf (xIdx k)).1 < hi := by
  let S : Finset (Fin n) := Finset.univ.filter fun k =>
    (qNode B hf v).1 < (qNode B hf (xIdx k)).1 ∧ (qNode B hf (xIdx k)).1 < hi
  have hne : S.Nonempty := by
    obtain ⟨k, hk1, hk2⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1, hk2⟩⟩
  obtain ⟨k0, hk0_mem, hk0_min⟩ := Finset.exists_min_image S (fun k => (qNode B hf (xIdx k)).1) hne
  have hk0_spec := (Finset.mem_filter.mp hk0_mem).2
  refine ⟨k0, (posOf_succ_eq_iff hoa hf).mpr ⟨hk0_spec.1, fun v₃ ⟨h1, h2⟩ => ?_⟩, hk0_spec.2⟩
  rcases eq_xIdx_or_yIdx_or_zIdx v₃ with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1, h2.trans hk0_spec.2⟩
    have := hk0_min j hjS
    omega
  · exact (hno_yz j).1 ⟨h1, h2.trans hk0_spec.2⟩
  · exact (hno_yz j).2 ⟨h1, h2.trans hk0_spec.2⟩

theorem exists_x_neighbor_below {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval)
    {v : Fin (3 * n)} {lo : ℕ}
    (hno_yz : ∀ j : Fin n,
      ¬ (lo < (qNode B hf (yIdx j)).1 ∧ (qNode B hf (yIdx j)).1 < (qNode B hf v).1) ∧
      ¬ (lo < (qNode B hf (zIdx j)).1 ∧ (qNode B hf (zIdx j)).1 < (qNode B hf v).1))
    (hex : ∃ k : Fin n, lo < (qNode B hf (xIdx k)).1 ∧
      (qNode B hf (xIdx k)).1 < (qNode B hf v).1) :
    ∃ k : Fin n, (posOf B hoa hf v).1 + 1 = (posOf B hoa hf (xIdx k)).1 ∧
      lo < (qNode B hf (xIdx k)).1 := by
  let S : Finset (Fin n) := Finset.univ.filter fun k =>
    lo < (qNode B hf (xIdx k)).1 ∧ (qNode B hf (xIdx k)).1 < (qNode B hf v).1
  have hne : S.Nonempty := by
    obtain ⟨k, hk1, hk2⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1, hk2⟩⟩
  obtain ⟨k0, hk0_mem, hk0_max⟩ := Finset.exists_max_image S (fun k => (qNode B hf (xIdx k)).1) hne
  have hk0_spec := (Finset.mem_filter.mp hk0_mem).2
  refine ⟨k0, (posOf_succ_eq_iff hoa hf).mpr ⟨hk0_spec.2, fun v₃ ⟨h1, h2⟩ => ?_⟩, hk0_spec.1⟩
  rcases eq_xIdx_or_yIdx_or_zIdx v₃ with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hk0_spec.1.trans h1, h2⟩
    have := hk0_max j hjS
    omega
  · exact (hno_yz j).1 ⟨hk0_spec.1.trans h1, h2⟩
  · exact (hno_yz j).2 ⟨hk0_spec.1.trans h1, h2⟩

/-- In `B₀`, on `w = packXYZ' zerosVec onesVec zerosVec` (`x = 0^n, y = 1^n, z = 0^n`), execution
starts at `blocks[0].2.1` and visits `blocks[idx].2.1` and (when `blocks[idx].2.1` queries `y`)
`blocks[idx].2.2`, hence visits `qNode B hf (zIdx blocks[idx].1)` for every `idx`. -/
theorem reachesOn_zerosX_onesY_zerosZ_blocks {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval)
    {blocks : List (Fin n × Fin B.size × Fin B.size)}
    (hstart : ∀ (hpos : 0 < blocks.length),
      (restrictBP B (fixX n false)).start = blocks[0].2.1)
    (hspec : ∀ idx (hidx : idx < blocks.length),
      let cur := blocks[idx]
      let tail? := if h2 : idx + 1 < blocks.length then some blocks[idx + 1].2.1 else none
      IsYZBlock (restrictBP B (fixX n false)) cur.1 cur.2.1 cur.2.2 tail?) :
    ∀ idx (hidx : idx < blocks.length),
      let w0 := packXYZ' zerosVec onesVec zerosVec
      ReachesOn (restrictBP B (fixX n false)).nodes w0 (restrictBP B (fixX n false)).start
        blocks[idx].2.1 ∧
      ReachesOn (restrictBP B (fixX n false)).nodes w0 (restrictBP B (fixX n false)).start
        (qNode B hf (zIdx blocks[idx].1)) := by
  let B0 := restrictBP B (fixX n false)
  let w0 : BitString (3 * n) := packXYZ' zerosVec onesVec zerosVec
  have hreach_first : ∀ idx (hidx : idx < blocks.length),
      ReachesOn B0.nodes w0 B0.start blocks[idx].2.1 := by
    intro idx
    induction idx with
    | zero =>
      intro hpos
      rw [hstart hpos]
      exact ReachesOn.refl _
    | succ k ih =>
      intro hk1
      have hk : k < blocks.length := by omega
      have hpre := ih hk
      have hb := hspec k hk
      obtain ⟨_, hvar_pair, ⟨varA, nextA, hstA, hA1, hA0⟩, ⟨varB, nextB, hstB, _, hB0⟩⟩ := hb
      simp only [hk1, ↓reduceDIte] at hA0 hB0
      rcases hvar_pair with ⟨hyA, hzB⟩ | ⟨hzA, _⟩
      · have hvarA : varA = yIdx blocks[k].1 := query_eq_of_queriesAt ⟨nextA, hstA⟩ hyA
        have hvarB : varB = zIdx blocks[k].1 := query_eq_of_queriesAt ⟨nextB, hstB⟩ hzB
        have hstep1 : ReachesOn B0.nodes w0 blocks[k].2.1 blocks[k].2.2 := by
          refine ReachesOn.step hstA ?_
          rw [hvarA]
          have hw : w0 (yIdx blocks[k].1) = true := by simp [w0]
          rw [hw, hA1]
          exact ReachesOn.refl _
        have hstep2 : ReachesOn B0.nodes w0 blocks[k].2.2 blocks[k + 1].2.1 := by
          refine ReachesOn.step hstB ?_
          rw [hvarB]
          have hw : w0 (zIdx blocks[k].1) = false := by simp [w0]
          rw [hw, hB0]
          exact ReachesOn.refl _
        exact reachesOn_trans (reachesOn_trans hpre hstep1) hstep2
      · have hvarA : varA = zIdx blocks[k].1 := query_eq_of_queriesAt ⟨nextA, hstA⟩ hzA
        have hstep1 : ReachesOn B0.nodes w0 blocks[k].2.1 blocks[k + 1].2.1 := by
          refine ReachesOn.step hstA ?_
          rw [hvarA]
          have hw : w0 (zIdx blocks[k].1) = false := by simp [w0]
          rw [hw, hA0.2]
          exact ReachesOn.refl _
        exact reachesOn_trans hpre hstep1
  intro idx hidx
  refine ⟨hreach_first idx hidx, ?_⟩
  have hb := hspec idx hidx
  obtain ⟨_, hvar_pair, ⟨varA, nextA, hstA, hA1, _⟩, _⟩ := hb
  rcases hvar_pair with ⟨hyA, hzB⟩ | ⟨hzA, _⟩
  · have hqB : qNode B hf (zIdx blocks[idx].1) = blocks[idx].2.2 :=
      qNode_eq_of_queriesAt hoa hf (queriesAt_restrictNodes _ _ _ _ hzB).1
    rw [hqB]
    have hvarA : varA = yIdx blocks[idx].1 := query_eq_of_queriesAt ⟨nextA, hstA⟩ hyA
    refine reachesOn_trans (hreach_first idx hidx) (ReachesOn.step hstA ?_)
    rw [hvarA]
    have hw : (w0 (yIdx blocks[idx].1)) = true := by simp [w0]
    have hw' : packXYZ' (zerosVec (n := n)) onesVec zerosVec (yIdx blocks[idx].1) = true := hw
    simpa [hw'] using (show ReachesOn B0.nodes w0 ((nextA true).castLE _) blocks[idx].2.2 from by
      rw [hA1]; exact ReachesOn.refl _)
  · have hqA : qNode B hf (zIdx blocks[idx].1) = blocks[idx].2.1 :=
      qNode_eq_of_queriesAt hoa hf (queriesAt_restrictNodes _ _ _ _ hzA).1
    rw [hqA]
    exact hreach_first idx hidx


end Lemma15

end

end Papers.lipics_itcs_2025_54
