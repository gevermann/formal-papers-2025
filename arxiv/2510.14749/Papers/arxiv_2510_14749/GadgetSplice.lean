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


public import Papers.arxiv_2510_14749.BridgeGadget
import Papers.arxiv_2510_14749.LiftBase
import Mathlib.Data.Finset.Max

/-!
# Splicing Finite Derivation Gadgets into Cyclic Proofs

This module defines `spliceBridgePreProof`, `spliceBridgeProof`, and the general strong-induction
driver `elim_composite_subst_of_gadgets`: given any `CyclicSystem` and a per-instance
`BridgeGadget` builder for composite `(Subst)` rules, repeatedly splicing gadgets into a
`CyclicProof` yields an equivalent `CyclicProof` whose `(Subst)` rules are all atomic, while
preserving the global trace condition and tracking all newly introduced rule kinds.
-/

namespace Papers.arxiv_2510_14749

open FirstOrder (Language)

public section

section SpliceBridge

universe u v w

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]

/-! ### Splicing a `BridgeGadget` into a `CyclicProof` -/

section Splice

variable {S : CyclicSystem L Var}

/-- Shift addresses strictly below `u ++ [0]` by replacing prefix `u ++ [0]` with `u ++ exit`. -/
private def shiftNode (u exit p : List ℕ) : List ℕ :=
  if (u ++ [0]) <+: p then u ++ exit ++ p.drop (u.length + 1) else p

/-- Left inverse to `shiftNode` on `P.nodes` (when `P.arity u = 1` and `exit ≠ []`). -/
private def unshiftNode (u exit q : List ℕ) : List ℕ :=
  if (u ++ exit) <+: q then u ++ [0] ++ q.drop (u.length + exit.length) else q

private theorem shiftNode_of_prefix (u exit rest : List ℕ) :
    shiftNode u exit (u ++ [0] ++ rest) = u ++ exit ++ rest := by
  unfold shiftNode
  have hp : (u ++ [0]) <+: u ++ [0] ++ rest := ⟨rest, rfl⟩
  simp only [hp, ↓reduceIte]
  have hlen : (u ++ [0]).length = u.length + 1 := by simp
  rw [← hlen, List.drop_left]

private theorem shiftNode_of_not_prefix (u exit p : List ℕ) (h : ¬ (u ++ [0]) <+: p) :
    shiftNode u exit p = p := by
  unfold shiftNode; simp only [h, ↓reduceIte]

private theorem shiftNode_nil (u exit : List ℕ) : shiftNode u exit [] = [] := by
  apply shiftNode_of_not_prefix
  rintro ⟨r, hr⟩
  have hlen := congrArg List.length hr
  simp at hlen

private theorem shiftNode_self (u exit : List ℕ) : shiftNode u exit u = u := by
  apply shiftNode_of_not_prefix
  rintro ⟨r, hr⟩
  have hlen := congrArg List.length hr
  simp at hlen

private theorem shiftNode_child_zero (u exit : List ℕ) :
    shiftNode u exit (u ++ [0]) = u ++ exit := by
  simpa using shiftNode_of_prefix u exit []

private theorem prefix_u0_of_prefix_u_ne (P : CyclicPreProof S) {u p : List ℕ}
    (hu : u ∈ P.nodes) (har : P.arity u = 1) (hp : p ∈ P.nodes) (hpfx : u <+: p) (hne : p ≠ u) :
    (u ++ [0]) <+: p := by
  rcases hpfx with ⟨r, rfl⟩
  cases r with
  | nil => exact absurd (by simp) hne
  | cons d r' =>
    have hch : u ++ [d] ∈ P.nodes :=
      P.mem_of_append (l₁ := u ++ [d]) (l₂ := r') (by simpa [List.append_assoc] using hp)
    have hlt := ((P.child_mem u hu d).mp hch).2
    have hd : d = 0 := by omega
    subst hd
    exact ⟨r', by simp [List.append_assoc]⟩

private theorem shiftNode_inj (P : CyclicPreProof S) {u exit : List ℕ}
    (hu : u ∈ P.nodes) (har : P.arity u = 1) (hexit : exit ≠ []) :
    ∀ p₁ ∈ P.nodes, ∀ p₂ ∈ P.nodes, shiftNode u exit p₁ = shiftNode u exit p₂ → p₁ = p₂ := by
  intro p₁ hp₁ p₂ hp₂ hEq
  by_cases h1 : (u ++ [0]) <+: p₁ <;> by_cases h2 : (u ++ [0]) <+: p₂
  · rcases h1 with ⟨r₁, rfl⟩; rcases h2 with ⟨r₂, rfl⟩
    rw [shiftNode_of_prefix, shiftNode_of_prefix] at hEq
    have hr : r₁ = r₂ := List.append_cancel_left hEq
    rw [hr]
  · rcases h1 with ⟨r₁, rfl⟩
    rw [shiftNode_of_prefix, shiftNode_of_not_prefix _ _ _ h2] at hEq
    have hpfx : u <+: p₂ := ⟨exit ++ r₁, by rw [← hEq, List.append_assoc]⟩
    have hne : p₂ ≠ u := by
      intro h; rw [h] at hEq
      have hlen := congrArg List.length hEq
      have hpos := List.length_pos_of_ne_nil hexit
      simp only [List.length_append] at hlen; omega
    exact absurd (prefix_u0_of_prefix_u_ne P hu har hp₂ hpfx hne) h2
  · rcases h2 with ⟨r₂, rfl⟩
    rw [shiftNode_of_not_prefix _ _ _ h1, shiftNode_of_prefix] at hEq
    have hpfx : u <+: p₁ := ⟨exit ++ r₂, by rw [hEq, List.append_assoc]⟩
    have hne : p₁ ≠ u := by
      intro h; rw [h] at hEq
      have hlen := congrArg List.length hEq
      have hpos := List.length_pos_of_ne_nil hexit
      simp only [List.length_append] at hlen; omega
    exact absurd (prefix_u0_of_prefix_u_ne P hu har hp₁ hpfx hne) h1
  · rw [shiftNode_of_not_prefix _ _ _ h1, shiftNode_of_not_prefix _ _ _ h2] at hEq
    exact hEq

private theorem unshiftNode_shiftNode (P : CyclicPreProof S) {u exit : List ℕ}
    (hu : u ∈ P.nodes) (har : P.arity u = 1) (hexit : exit ≠ [])
    {p : List ℕ} (hp : p ∈ P.nodes) :
    unshiftNode u exit (shiftNode u exit p) = p := by
  by_cases h : (u ++ [0]) <+: p
  · rcases h with ⟨r, rfl⟩
    rw [shiftNode_of_prefix]
    unfold unshiftNode
    have hpfx : (u ++ exit) <+: u ++ exit ++ r := ⟨r, rfl⟩
    simp only [hpfx, ↓reduceIte]
    have hlen : (u ++ exit).length = u.length + exit.length := List.length_append
    rw [← hlen, List.drop_left]
  · rw [shiftNode_of_not_prefix _ _ _ h]
    unfold unshiftNode
    have hnot : ¬ (u ++ exit) <+: p := by
      rintro ⟨r, rfl⟩
      have hpfx : u <+: u ++ exit ++ r := ⟨exit ++ r, by rw [List.append_assoc]⟩
      have hne : u ++ exit ++ r ≠ u := by
        intro hEq
        have hlen := congrArg List.length hEq
        have hpos := List.length_pos_of_ne_nil hexit
        simp only [List.length_append] at hlen; omega
      exact h (prefix_u0_of_prefix_u_ne P hu har hp hpfx hne)
    simp only [hnot, ↓reduceIte]

private theorem shiftNode_append_singleton {u exit p : List ℕ} (hne : p ≠ u) (i : ℕ) :
    shiftNode u exit (p ++ [i]) = shiftNode u exit p ++ [i] := by
  by_cases h : (u ++ [0]) <+: p
  · rcases h with ⟨r, rfl⟩
    rw [shiftNode_of_prefix, List.append_assoc, shiftNode_of_prefix, List.append_assoc]
    simp only [List.append_assoc]
  · have hnot : ¬ (u ++ [0]) <+: p ++ [i] := by
      rintro ⟨r, hr⟩
      cases r using List.reverseRecOn with
      | nil =>
        simp only [List.append_nil] at hr
        exact hne (List.append_inj_left' hr rfl).symm
      | append_singleton r' j =>
        rw [← List.append_assoc] at hr
        exact h ⟨r', List.append_inj_left' hr rfl⟩
    rw [shiftNode_of_not_prefix _ _ _ h, shiftNode_of_not_prefix _ _ _ hnot]

/-- Nodes of `P` that are active (non-bud) composite `(Subst)` applications. -/
noncomputable def compositeSubstNodes (P : CyclicPreProof S) : Finset (List ℕ) := by
  classical
  exact P.nodes.filter fun p =>
    P.companion p = none ∧ ∃ θ, S.asSubst (P.rule p) = some θ ∧ ¬ θ.IsAtomic

theorem allSubstAtomic_iff_compositeSubstNodes_eq_empty (P : CyclicPreProof S) :
    P.AllSubstAtomic ↔ compositeSubstNodes P = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem, CyclicPreProof.allSubstAtomic_iff]
  constructor
  · intro h p hp
    simp only [compositeSubstNodes, Finset.mem_filter] at hp
    rcases hp with ⟨hp_mem, hp_comp, θ, hθ, hnot⟩
    exact hnot (h θ ((CyclicPreProof.mem_prsubst_iff P θ).mpr ⟨p, hp_mem, hp_comp, hθ⟩))
  · intro h θ hθ
    rcases (CyclicPreProof.mem_prsubst_iff P θ).mp hθ with ⟨p, hp_mem, hp_comp, hrule⟩
    by_contra hnot
    exact h p (Finset.mem_filter.mpr ⟨hp_mem, hp_comp, θ, hrule, hnot⟩)

/-- Active gadget-node predicate: `q = u ++ g` for `g ∈ G.nodes` with `g ≠ G.exit`. -/
private def isGadgetActive {eTop eBot : S.Seq} {map : S.IndAtom → S.IndAtom}
    (u : List ℕ) (G : BridgeGadget S eTop eBot map) (q : List ℕ) : Prop :=
  u <+: q ∧ q.drop u.length ∈ G.nodes ∧ q.drop u.length ≠ G.exit

private theorem not_isGadgetActive_shiftNode {eTop eBot : S.Seq} {map : S.IndAtom → S.IndAtom}
    (P : CyclicPreProof S) {u : List ℕ} (hu : u ∈ P.nodes) (har : P.arity u = 1)
    (G : BridgeGadget S eTop eBot map) {p : List ℕ} (hp : p ∈ P.nodes) (hne : p ≠ u) :
    ¬ isGadgetActive u G (shiftNode u G.exit p) := by
  rintro ⟨hpfx, hg_mem, hg_ne⟩
  by_cases h0 : (u ++ [0]) <+: p
  · rcases h0 with ⟨r, rfl⟩
    rw [shiftNode_of_prefix] at hg_mem hg_ne
    rw [List.append_assoc, List.drop_left] at hg_mem hg_ne
    exact hg_ne (G.eq_exit_of_prefix hg_mem ⟨r, rfl⟩)
  · rw [shiftNode_of_not_prefix _ _ _ h0] at hpfx
    exact h0 (prefix_u0_of_prefix_u_ne P hu har hp hpfx hne)

private theorem isGadgetActive_u {eTop eBot : S.Seq} {map : S.IndAtom → S.IndAtom}
    (u : List ℕ) (G : BridgeGadget S eTop eBot map) :
    isGadgetActive u G u := by
  refine ⟨List.prefix_refl u, ?_, ?_⟩
  · simpa using G.root_mem
  · simpa using G.exit_ne_nil.symm

private theorem exists_orig_of_not_isGadgetActive {eTop eBot : S.Seq} {map : S.IndAtom → S.IndAtom}
    (P : CyclicPreProof S) {u : List ℕ} (hu : u ∈ P.nodes) (hcomp : P.companion u = none)
    (har : P.arity u = 1) (G : BridgeGadget S eTop eBot map) {q : List ℕ}
    (hq : q ∈ P.nodes.image (shiftNode u G.exit) ∪ G.nodes.image (u ++ ·))
    (hact : ¬ isGadgetActive u G q) :
    ∃ p ∈ P.nodes, p ≠ u ∧ q = shiftNode u G.exit p := by
  rcases Finset.mem_union.mp hq with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
    refine ⟨p, hp, ?_, rfl⟩
    intro hpu
    rw [hpu, shiftNode_self] at hact
    exact hact (isGadgetActive_u u G)
  · rcases Finset.mem_image.mp h2 with ⟨g, hg, rfl⟩
    have hge : g = G.exit := by
      by_contra hne
      exact hact ⟨⟨g, rfl⟩, by simpa using hg, by simpa using hne⟩
    subst hge
    have hu0 : u ++ [0] ∈ P.nodes := (P.child_mem u hu 0).mpr ⟨hcomp, by omega⟩
    refine ⟨u ++ [0], hu0, by simp, (shiftNode_child_zero u G.exit).symm⟩

/-- Splice a `BridgeGadget` `G` into a cyclic pre-proof `P` in place of a single `(Subst θ)` node
`u` (with `P.companion u = none`, `P.arity u = 1`, `P.seq u = S.substSeq (P.seq (u ++ [0])) θ`). -/
noncomputable def spliceBridgePreProof (P : CyclicPreProof S) (u : List ℕ)
    (hu : u ∈ P.nodes) (hcomp : P.companion u = none) (har : P.arity u = 1)
    {θ : Subst L Var} (G : BridgeGadget S (P.seq u) (P.seq (u ++ [0])) (fun a => S.substAtom a θ)) :
    CyclicPreProof S where
  nodes := P.nodes.image (shiftNode u G.exit) ∪ G.nodes.image (u ++ ·)
  root_mem :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨[], P.root_mem, shiftNode_nil u G.exit⟩)
  parent_mem q i hq := by
    rcases Finset.mem_union.mp hq with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨p, hp, hEq⟩
      by_cases h0 : (u ++ [0]) <+: p
      · rcases h0 with ⟨r, rfl⟩
        rw [shiftNode_of_prefix] at hEq
        cases r using List.reverseRecOn with
        | nil =>
          simp only [List.append_nil] at hEq
          cases hGe : G.exit using List.reverseRecOn with
          | nil => exact absurd hGe G.exit_ne_nil
          | append_singleton g' j =>
            rw [hGe, ← List.append_assoc] at hEq
            have hqEq := List.append_inj_left' hEq rfl
            rw [← hqEq]
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨g', G.parent_mem g' j (hGe ▸ G.exit_mem), rfl⟩)
        | append_singleton r' j =>
          rw [← List.append_assoc] at hEq
          have hqEq := List.append_inj_left' hEq rfl
          have hp' : u ++ [0] ++ r' ∈ P.nodes :=
            P.parent_mem (u ++ [0] ++ r') j (by simpa [List.append_assoc] using hp)
          rw [← hqEq]
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨u ++ [0] ++ r', hp', shiftNode_of_prefix u G.exit r'⟩)
      · rw [shiftNode_of_not_prefix _ _ _ h0] at hEq
        have hq_mem : q ∈ P.nodes := P.parent_mem q i (hEq ▸ hp)
        have hq0 : ¬ (u ++ [0]) <+: q := fun hq_pfx =>
          h0 (hEq ▸ hq_pfx.trans ⟨[i], rfl⟩)
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨q, hq_mem, shiftNode_of_not_prefix _ _ _ hq0⟩)
    · rcases Finset.mem_image.mp h2 with ⟨g, hg, hEq⟩
      cases g using List.reverseRecOn with
      | nil =>
        simp only [List.append_nil] at hEq
        have hq_mem : q ∈ P.nodes := P.parent_mem q i (hEq ▸ hu)
        have hq0 : ¬ (u ++ [0]) <+: q := by
          intro hq_pfx
          have hlen := hq_pfx.length_le
          have hlen2 := congrArg List.length hEq
          simp at hlen hlen2; omega
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨q, hq_mem, shiftNode_of_not_prefix _ _ _ hq0⟩)
      | append_singleton g' j =>
        rw [← List.append_assoc] at hEq
        have hqEq := List.append_inj_left' hEq rfl
        rw [← hqEq]
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨g', G.parent_mem g' j hg, rfl⟩)
  seq q := by
    classical exact if isGadgetActive u G q then G.seq (q.drop u.length)
      else P.seq (unshiftNode u G.exit q)
  companion q := by
    classical exact if isGadgetActive u G q then none
      else (P.companion (unshiftNode u G.exit q)).map (shiftNode u G.exit)
  rule q := by
    classical exact if isGadgetActive u G q then G.rule (q.drop u.length)
      else P.rule (unshiftNode u G.exit q)
  arity q := by
    classical exact if isGadgetActive u G q then G.arity (q.drop u.length)
      else P.arity (unshiftNode u G.exit q)
  child_mem q hq i := by
    classical
    by_cases hact : isGadgetActive u G q
    · rcases hact with ⟨⟨g, rfl⟩, hg_mem, hg_ne⟩
      rw [List.drop_left] at hg_mem hg_ne
      have hact' : isGadgetActive u G (u ++ g) :=
        ⟨⟨g, rfl⟩, by simpa using hg_mem, by simpa using hg_ne⟩
      simp only [hact', ↓reduceIte, List.drop_left, true_and]
      constructor
      · intro hch
        rcases Finset.mem_union.mp hch with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨p, hp, hEq⟩
          by_cases h0 : (u ++ [0]) <+: p
          · rcases h0 with ⟨r, rfl⟩
            rw [shiftNode_of_prefix, List.append_assoc, List.append_assoc] at hEq
            have hg_eq : G.exit ++ r = g ++ [i] := List.append_cancel_left hEq
            cases r using List.reverseRecOn with
            | nil =>
              simp only [List.append_nil] at hg_eq
              exact (G.child_mem g hg_mem hg_ne i).mp (hg_eq ▸ G.exit_mem)
            | append_singleton r' j =>
              rw [← List.append_assoc] at hg_eq
              have : G.exit ++ r' = g := List.append_inj_left' hg_eq rfl
              exact absurd (G.eq_exit_of_prefix hg_mem ⟨r', this⟩) hg_ne
          · rw [shiftNode_of_not_prefix _ _ _ h0, List.append_assoc] at hEq
            have hpfx : u <+: p := ⟨g ++ [i], hEq.symm⟩
            have hne : p ≠ u := by
              intro h; rw [h] at hEq
              have hlen := congrArg List.length hEq; simp at hlen
            exact absurd (prefix_u0_of_prefix_u_ne P hu har hp hpfx hne) h0
        · rcases Finset.mem_image.mp h2 with ⟨g', hg', hEq⟩
          rw [List.append_assoc] at hEq
          have : g' = g ++ [i] := List.append_cancel_left hEq
          exact (G.child_mem g hg_mem hg_ne i).mp (this ▸ hg')
      · intro hlt
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g ++ [i], ?_, by simp⟩)
        exact (G.child_mem g hg_mem hg_ne i).mpr hlt
    · rcases exists_orig_of_not_isGadgetActive P hu hcomp har G hq hact with ⟨p, hp, hp_ne, rfl⟩
      have hunsh : unshiftNode u G.exit (shiftNode u G.exit p) = p :=
        unshiftNode_shiftNode P hu har G.exit_ne_nil hp
      simp only [hact, ↓reduceIte, hunsh, Option.map_eq_none_iff]
      rw [← shiftNode_append_singleton hp_ne i]
      constructor
      · intro hch
        rcases Finset.mem_union.mp hch with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨p', hp', hEq⟩
          have hp'_eq : p' = p ++ [i] := by
            by_cases hp'0 : (u ++ [0]) <+: p' <;> by_cases hpi0 : (u ++ [0]) <+: p ++ [i]
            · rcases hp'0 with ⟨r₁, rfl⟩; rcases hpi0 with ⟨r₂, hpi⟩
              rw [← hpi, shiftNode_of_prefix, shiftNode_of_prefix] at hEq
              have : r₁ = r₂ := List.append_cancel_left hEq
              rw [← hpi, this]
            · rcases hp'0 with ⟨r₁, rfl⟩
              rw [shiftNode_of_prefix, shiftNode_of_not_prefix _ _ _ hpi0] at hEq
              -- Now `u ++ G.exit ++ r₁ = p ++ [i]`.
              cases r₁ using List.reverseRecOn with
              | nil =>
                simp only [List.append_nil] at hEq
                cases hGe : G.exit using List.reverseRecOn with
                | nil => exact absurd hGe G.exit_ne_nil
                | append_singleton g' j =>
                  rw [hGe, ← List.append_assoc] at hEq
                  have hp_eq := List.append_inj_left' hEq rfl
                  have hact_p : isGadgetActive u G (shiftNode u G.exit p) := by
                    rw [shiftNode_of_not_prefix _ _ _ (fun h => hpi0 (h.trans ⟨[i], rfl⟩)), ← hp_eq]
                    refine ⟨⟨g', rfl⟩, ?_, ?_⟩
                    · simpa using G.parent_mem g' j (hGe ▸ G.exit_mem)
                    · intro hEq'
                      rw [List.drop_left] at hEq'
                      have hlen := congrArg List.length hEq'
                      rw [hGe] at hlen; simp at hlen
                  exact absurd hact_p hact
              | append_singleton r₁' j =>
                rw [← List.append_assoc] at hEq
                have hp_eq := List.append_inj_left' hEq rfl
                have hnotp0 : ¬ (u ++ [0]) <+: p := fun h => hpi0 (h.trans ⟨[i], rfl⟩)
                have hpfx : u <+: p := ⟨G.exit ++ r₁', by rw [← hp_eq, List.append_assoc]⟩
                exact absurd (prefix_u0_of_prefix_u_ne P hu har hp hpfx hp_ne) hnotp0
            · rcases hpi0 with ⟨r₂, hpi⟩
              rw [shiftNode_of_not_prefix _ _ _ hp'0, ← hpi, shiftNode_of_prefix] at hEq
              have hpfx : u <+: p' := ⟨G.exit ++ r₂, by rw [hEq, List.append_assoc]⟩
              have hne' : p' ≠ u := by
                intro h; rw [h] at hEq
                have hlen := congrArg List.length hEq
                have hpos := List.length_pos_of_ne_nil G.exit_ne_nil
                simp only [List.length_append] at hlen; omega
              exact absurd (prefix_u0_of_prefix_u_ne P hu har hp' hpfx hne') hp'0
            · rw [shiftNode_of_not_prefix _ _ _ hp'0, shiftNode_of_not_prefix _ _ _ hpi0] at hEq
              exact hEq
          exact (P.child_mem p hp i).mp (hp'_eq ▸ hp')
        · rcases Finset.mem_image.mp h2 with ⟨g, hg, hEq⟩
          cases g using List.reverseRecOn with
          | nil =>
            simp only [List.append_nil] at hEq
            have hnotp : ¬ (u ++ [0]) <+: p ++ [i] := by
              rintro ⟨r, hr⟩
              rw [← hr, shiftNode_of_prefix] at hEq
              have hlen := congrArg List.length hEq
              have hpos := List.length_pos_of_ne_nil G.exit_ne_nil
              simp only [List.length_append] at hlen; omega
            rw [shiftNode_of_not_prefix _ _ _ hnotp] at hEq
            exact (P.child_mem p hp i).mp (hEq ▸ hu)
          | append_singleton g' j =>
            rw [shiftNode_append_singleton hp_ne i, ← List.append_assoc] at hEq
            have hqEq := List.append_inj_left' hEq rfl
            have hg'_mem : g' ∈ G.nodes := G.parent_mem g' j hg
            have hg'_ne : g' ≠ G.exit := fun h => G.exit_no_child j (h ▸ hg)
            have hact_q : isGadgetActive u G (shiftNode u G.exit p) := by
              rw [← hqEq]
              exact ⟨⟨g', rfl⟩, by simpa using hg'_mem, by simpa using hg'_ne⟩
            exact absurd hact_q hact
      · intro hspec
        have hch : p ++ [i] ∈ P.nodes := (P.child_mem p hp i).mpr hspec
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p ++ [i], hch, rfl⟩)
  companion_spec q hq c hc := by
    classical
    by_cases hact : isGadgetActive u G q
    · simp only [hact, ↓reduceIte] at hc; cases hc
    · simp only [hact, ↓reduceIte] at hc
      rcases exists_orig_of_not_isGadgetActive P hu hcomp har G hq hact with ⟨p, hp, _, rfl⟩
      have hunsh : unshiftNode u G.exit (shiftNode u G.exit p) = p :=
        unshiftNode_shiftNode P hu har G.exit_ne_nil hp
      rw [hunsh] at hc
      rcases Option.map_eq_some_iff.mp hc with ⟨c₀, hc₀, rfl⟩
      rcases P.companion_spec p hp c₀ hc₀ with ⟨hc₀_mem, hc₀_comp, hc₀_ar, hc₀_seq⟩
      have hcmem : shiftNode u G.exit c₀ ∈
          P.nodes.image (shiftNode u G.exit) ∪ G.nodes.image (u ++ ·) :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c₀, hc₀_mem, rfl⟩)
      by_cases hc₀_u : c₀ = u
      · rw [hc₀_u, shiftNode_self] at hcmem ⊢
        refine ⟨hcmem, ?_, ?_, ?_⟩
        · simp only [isGadgetActive_u u G, ↓reduceIte]
        · simp only [isGadgetActive_u u G, ↓reduceIte, List.drop_length]
          exact G.arity_root_pos
        · simp only [hact, isGadgetActive_u u G, ↓reduceIte, hunsh, List.drop_length]
          rw [G.root_seq]
          exact hc₀_u ▸ hc₀_seq
      · have hnotact_c : ¬ isGadgetActive u G (shiftNode u G.exit c₀) :=
          not_isGadgetActive_shiftNode P hu har G hc₀_mem hc₀_u
        have hunsh_c : unshiftNode u G.exit (shiftNode u G.exit c₀) = c₀ :=
          unshiftNode_shiftNode P hu har G.exit_ne_nil hc₀_mem
        refine ⟨hcmem, ?_, ?_, ?_⟩
        · simp only [hnotact_c, ↓reduceIte, hunsh_c, hc₀_comp, Option.map_none]
        · simp only [hnotact_c, ↓reduceIte, hunsh_c]; exact hc₀_ar
        · simp only [hact, hnotact_c, ↓reduceIte, hunsh, hunsh_c]; exact hc₀_seq
  rule_valid q hq hq_comp := by
    classical
    by_cases hact : isGadgetActive u G q
    · rcases hact with ⟨⟨g, rfl⟩, hg_mem, hg_ne⟩
      rw [List.drop_left] at hg_mem hg_ne
      have hact' : isGadgetActive u G (u ++ g) :=
        ⟨⟨g, rfl⟩, by simpa using hg_mem, by simpa using hg_ne⟩
      have har_eq : (if isGadgetActive u G (u ++ g)
          then G.arity ((u ++ g).drop u.length)
          else P.arity (unshiftNode u G.exit (u ++ g))) = G.arity g := by
        simp only [hact', ↓reduceIte, List.drop_left]
      refine validRule_cast har_eq
        (by simp only [hact', ↓reduceIte, List.drop_left])
        (by simp only [hact', ↓reduceIte, List.drop_left]) ?_ (G.rule_valid g hg_mem hg_ne)
      intro i
      have hi_lt : i.val < G.arity g := (Fin.cast har_eq i).isLt
      have hgi_mem : g ++ [i.val] ∈ G.nodes := (G.child_mem g hg_mem hg_ne i.val).mpr hi_lt
      by_cases hgi_exit : g ++ [i.val] = G.exit
      · have hnotact : ¬ isGadgetActive u G ((u ++ g) ++ [i.val]) := by
          rintro ⟨_, _, hne⟩
          rw [List.append_assoc, List.drop_left] at hne
          exact hne hgi_exit
        simp only [hnotact, ↓reduceIte]
        rw [List.append_assoc, hgi_exit]
        have hu0 : u ++ [0] ∈ P.nodes := (P.child_mem u hu 0).mpr ⟨hcomp, by omega⟩
        have hunsh_exit : unshiftNode u G.exit (u ++ G.exit) = u ++ [0] := by
          rw [← shiftNode_child_zero u G.exit]
          exact unshiftNode_shiftNode P hu har G.exit_ne_nil hu0
        rw [hunsh_exit]
        exact G.exit_seq.symm.trans (congrArg G.seq hgi_exit.symm)
      · have hact_i : isGadgetActive u G ((u ++ g) ++ [i.val]) := by
          refine ⟨⟨g ++ [i.val], by rw [List.append_assoc]⟩, ?_, ?_⟩
          · rw [List.append_assoc, List.drop_left]; exact hgi_mem
          · rw [List.append_assoc, List.drop_left]; exact hgi_exit
        simp only [hact_i, ↓reduceIte]
        rw [List.append_assoc, List.drop_left]; rfl
    · rcases exists_orig_of_not_isGadgetActive P hu hcomp har G hq hact with ⟨p, hp, hp_ne, rfl⟩
      have hunsh : unshiftNode u G.exit (shiftNode u G.exit p) = p :=
        unshiftNode_shiftNode P hu har G.exit_ne_nil hp
      simp only [hact, ↓reduceIte, hunsh, Option.map_eq_none_iff] at hq_comp
      have har_eq : (if isGadgetActive u G (shiftNode u G.exit p)
          then G.arity ((shiftNode u G.exit p).drop u.length)
          else P.arity (unshiftNode u G.exit (shiftNode u G.exit p))) = P.arity p := by
        simp only [hact, ↓reduceIte, hunsh]
      refine validRule_cast har_eq
        (by simp only [hact, ↓reduceIte, hunsh])
        (by simp only [hact, ↓reduceIte, hunsh]) ?_ (P.rule_valid p hp hq_comp)
      intro i
      have hi_lt : i.val < P.arity p := (Fin.cast har_eq i).isLt
      have hch_mem : p ++ [i.val] ∈ P.nodes := (P.child_mem p hp i.val).mpr ⟨hq_comp, hi_lt⟩
      rw [← shiftNode_append_singleton hp_ne i.val]
      by_cases hpi_u : p ++ [i.val] = u
      · rw [hpi_u, shiftNode_self]
        simp only [isGadgetActive_u u G, ↓reduceIte, List.drop_length]
        rw [G.root_seq]
        exact congrArg P.seq hpi_u.symm
      · have hna := not_isGadgetActive_shiftNode P hu har G hch_mem hpi_u
        simp only [hna, ↓reduceIte]
        rw [unshiftNode_shiftNode P hu har G.exit_ne_nil hch_mem]; rfl

/-- Gadget traversal lemma: any infinite path in `spliceBridgePreProof` visiting an active gadget
node `u ++ g` (`g ∈ G.nodes`, `g ≠ G.exit`) must follow `G.exit` step-by-step to `u ++ G.exit`. -/
private theorem splice_gadget_traversal (P : CyclicPreProof S) (u : List ℕ)
    (hu : u ∈ P.nodes) (hcomp : P.companion u = none) (har : P.arity u = 1)
    {θ : Subst L Var} (G : BridgeGadget S (P.seq u) (P.seq (u ++ [0])) (fun a => S.substAtom a θ))
    (π : CyclicPreProof.CyclicPath (spliceBridgePreProof P u hu hcomp har G)) :
    ∀ k g, g ∈ G.nodes → g ≠ G.exit → π.node k = u ++ g →
      g.length < G.exit.length ∧ g = G.exit.take g.length ∧
      ∀ r ≤ G.exit.length - g.length, π.node (k + r) = u ++ G.exit.take (g.length + r) := by
  let maxLen : ℕ := G.nodes.sup List.length
  have hle_max : ∀ g ∈ G.nodes, g.length ≤ maxLen := fun g hg => Finset.le_sup (f := List.length) hg
  suffices h : ∀ d k g, g ∈ G.nodes → g ≠ G.exit → maxLen - g.length ≤ d → π.node k = u ++ g →
      g.length < G.exit.length ∧ g = G.exit.take g.length ∧
      ∀ r ≤ G.exit.length - g.length, π.node (k + r) = u ++ G.exit.take (g.length + r) by
    intro k g hg hne hnode
    exact h (maxLen - g.length) k g hg hne (le_refl _) hnode
  intro d
  induction d with
  | zero =>
    intro k g hg hne hlen hnode
    have hact : isGadgetActive u G (u ++ g) := ⟨⟨g, rfl⟩, by simpa using hg, by simpa using hne⟩
    have hstep := π.step k
    rw [CyclicPreProof.cyclicStep_iff, hnode] at hstep
    have hcomp' : (spliceBridgePreProof P u hu hcomp har G).companion (u ++ g) = none := by
      simp only [spliceBridgePreProof, hact, ↓reduceIte]
    rcases hstep with hbad | ⟨_, ⟨i, hi_eq⟩⟩
    · rw [hcomp'] at hbad; cases hbad
    · have har' : (spliceBridgePreProof P u hu hcomp har G).arity (u ++ g) = G.arity g := by
        simp only [spliceBridgePreProof, hact, ↓reduceIte, List.drop_left]
      have hgi_mem : g ++ [i.val] ∈ G.nodes :=
        (G.child_mem g hg hne i.val).mpr ((Fin.cast har' i).isLt)
      have hgi_le : (g ++ [i.val]).length ≤ maxLen := hle_max _ hgi_mem
      have hg_ge : maxLen ≤ g.length := by omega
      simp at hgi_le; omega
  | succ d ih =>
    intro k g hg hne hlen hnode
    have hact : isGadgetActive u G (u ++ g) := ⟨⟨g, rfl⟩, by simpa using hg, by simpa using hne⟩
    have hstep := π.step k
    rw [CyclicPreProof.cyclicStep_iff, hnode] at hstep
    have hcomp' : (spliceBridgePreProof P u hu hcomp har G).companion (u ++ g) = none := by
      simp only [spliceBridgePreProof, hact, ↓reduceIte]
    rcases hstep with hbad | ⟨_, ⟨i, hi_eq⟩⟩
    · rw [hcomp'] at hbad; cases hbad
    · have har' : (spliceBridgePreProof P u hu hcomp har G).arity (u ++ g) = G.arity g := by
        simp only [spliceBridgePreProof, hact, ↓reduceIte, List.drop_left]
      have hgi_mem : g ++ [i.val] ∈ G.nodes :=
        (G.child_mem g hg hne i.val).mpr ((Fin.cast har' i).isLt)
      rw [List.append_assoc] at hi_eq
      by_cases hgi_exit : g ++ [i.val] = G.exit
      · have hlen_g : g.length + 1 = G.exit.length := by
          have := congrArg List.length hgi_exit; simpa using this
        have hg_take : g = G.exit.take g.length := by
          rw [← hgi_exit, List.take_left]
        refine ⟨by omega, hg_take, ?_⟩
        intro r hr
        have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with rfl | rfl
        · rw [Nat.add_zero, Nat.add_zero, ← hg_take]; exact hnode
        · rw [hi_eq, hgi_exit, hlen_g, List.take_length]
      · have hsub : maxLen - (g ++ [i.val]).length ≤ d := by
          have := hle_max _ hgi_mem; simp at this ⊢; omega
        rcases ih (k + 1) (g ++ [i.val]) hgi_mem hgi_exit hsub hi_eq with ⟨hlt, htake, hwalk⟩
        have hlen_g : g.length < G.exit.length := by simp at hlt; omega
        have hg_take : g = G.exit.take g.length := by
          have h1 := congrArg (List.take g.length) htake
          rw [List.take_left, List.take_take, Nat.min_eq_left (by simp)] at h1
          exact h1
        refine ⟨hlen_g, hg_take, ?_⟩
        intro r hr
        cases r with
        | zero => rw [Nat.add_zero, Nat.add_zero, ← hg_take]; exact hnode
        | succ r' =>
          have h := hwalk r' (by simp at hr ⊢; omega)
          have hk1 : k + (r' + 1) = (k + 1) + r' := by omega
          have hl1 : g.length + (r' + 1) = (g ++ [i.val]).length + r' := by simp; omega
          rw [hk1, hl1]
          exact h

/-- Splicing a `BridgeGadget` at a `(Subst θ)` node of a `CyclicProof` preserves the global trace
condition. -/
noncomputable def spliceBridgeProof (P : CyclicProof S) (u : List ℕ)
    (hu : u ∈ P.pre.nodes) (hcomp : P.pre.companion u = none)
    {θ : Subst L Var} (hrule : S.asSubst (P.pre.rule u) = some θ)
    (G : BridgeGadget S (P.pre.seq u) (P.pre.seq (u ++ [0])) (fun a => S.substAtom a θ)) :
    CyclicProof S where
  pre := spliceBridgePreProof P.pre u hu hcomp
    ((S.validRule_subst_iff hrule).mp (P.pre.rule_valid u hu hcomp)).1 G
  gtc := by
    classical
    have hsubst_val := (S.validRule_subst_iff hrule).mp (P.pre.rule_valid u hu hcomp)
    have har : P.pre.arity u = 1 := hsubst_val.1
    have hu0_mem : u ++ [0] ∈ P.pre.nodes := (P.pre.child_mem u hu 0).mpr ⟨hcomp, by omega⟩
    let P' := spliceBridgePreProof P.pre u hu hcomp har G
    rw [CyclicPreProof.globalTraceCondition_iff]
    intro π
    -- Find an initial step `k₀` where `π` is on a shifted original node (`p ∈ P.pre.nodes`).
    have hex_k0 : ∃ k₀, ∃ p ∈ P.pre.nodes, π.node k₀ = shiftNode u G.exit p := by
      by_cases hact0 : isGadgetActive u G (π.node 0)
      · rcases hact0 with ⟨⟨g, hg_eq⟩, hg_mem, hg_ne⟩
        rw [← hg_eq, List.drop_left] at hg_mem hg_ne
        rcases splice_gadget_traversal P.pre u hu hcomp har G π 0 g hg_mem hg_ne hg_eq.symm with
          ⟨hlt, _, hwalk⟩
        have hreach := hwalk (G.exit.length - g.length) (le_refl _)
        rw [Nat.zero_add, Nat.add_sub_of_le (le_of_lt hlt), List.take_length] at hreach
        exact ⟨G.exit.length - g.length, u ++ [0], hu0_mem,
          hreach.trans (shiftNode_child_zero u G.exit).symm⟩
      · rcases Finset.mem_union.mp (π.mem 0) with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨p, hp, hEq⟩
          exact ⟨0, p, hp, hEq.symm⟩
        · rcases Finset.mem_image.mp h2 with ⟨g, hg, hEq⟩
          have hge : g = G.exit := by
            by_contra hne
            exact hact0 ⟨⟨g, hEq⟩, by rw [← hEq, List.drop_left]; exact hg,
              by rw [← hEq, List.drop_left]; exact hne⟩
          subst hge
          exact ⟨0, u ++ [0], hu0_mem, hEq.symm.trans (shiftNode_child_zero u G.exit).symm⟩
    rcases hex_k0 with ⟨k₀, p₀, hp₀, hk₀_eq⟩
    -- Define the collapsed step positions `pos m` in `π` corresponding to original nodes.
    let pos : ℕ → ℕ := Nat.rec k₀ fun _ prev =>
      if π.node prev = u then prev + G.exit.length else prev + 1
    have hpos_zero : pos 0 = k₀ := rfl
    have hpos_succ : ∀ m, pos (m + 1) =
        if π.node (pos m) = u then pos m + G.exit.length else pos m + 1 := fun _ => rfl
    have hpos_lt : ∀ m, pos m < pos (m + 1) := by
      intro m
      rw [hpos_succ]
      split_ifs
      · have := List.length_pos_of_ne_nil G.exit_ne_nil; omega
      · omega
    have hpos_mono : ∀ {m₁ m₂}, m₁ ≤ m₂ → pos m₁ ≤ pos m₂ := by
      intro m₁ m₂ hle
      induction hle with
      | refl => exact le_refl _
      | step _ ih => exact le_trans ih (le_of_lt (hpos_lt _))
    -- Track the original node `orig m ∈ P.pre.nodes` at every collapsed position `pos m`.
    have horig_step : ∀ k (p : List ℕ), p ∈ P.pre.nodes → π.node k = shiftNode u G.exit p →
        ∃ p' ∈ P.pre.nodes, P.pre.CyclicStep p p' ∧
          π.node (if π.node k = u then k + G.exit.length else k + 1) = shiftNode u G.exit p' := by
      intro k p hp hEq
      by_cases hpu : p = u
      · rw [hpu, shiftNode_self] at hEq
        simp only [hEq, ↓reduceIte]
        rcases splice_gadget_traversal P.pre u hu hcomp har G π k [] G.root_mem
            G.exit_ne_nil.symm (by simpa using hEq) with ⟨_, _, hwalk⟩
        have hreach := hwalk G.exit.length (by simp)
        simp only [List.length_nil, Nat.zero_add, List.take_length] at hreach
        refine ⟨u ++ [0], hu0_mem, ?_, hreach.trans (shiftNode_child_zero u G.exit).symm⟩
        rw [hpu, CyclicPreProof.cyclicStep_iff]
        exact Or.inr ⟨hcomp, ⟨0, by omega⟩, rfl⟩
      · have hne_u : π.node k ≠ u := by
          rw [hEq]
          intro hbad
          have hbad' : shiftNode u G.exit p = shiftNode u G.exit u :=
            hbad.trans (shiftNode_self u G.exit).symm
          exact hpu (shiftNode_inj P.pre hu har G.exit_ne_nil p hp u hu hbad')
        simp only [hne_u, ↓reduceIte]
        have hnotact : ¬ isGadgetActive u G (shiftNode u G.exit p) :=
          not_isGadgetActive_shiftNode P.pre hu har G hp hpu
        have hunsh : unshiftNode u G.exit (shiftNode u G.exit p) = p :=
          unshiftNode_shiftNode P.pre hu har G.exit_ne_nil hp
        have hstep := π.step k
        rw [CyclicPreProof.cyclicStep_iff, hEq] at hstep
        simp only [spliceBridgePreProof, hnotact, ↓reduceIte, hunsh] at hstep
        rcases hstep with hbud | ⟨hcomp_p, ⟨i, hi_eq⟩⟩
        · rcases Option.map_eq_some_iff.mp hbud with ⟨c, hc, hc_eq⟩
          refine ⟨c, (P.pre.companion_spec p hp c hc).1, ?_, hc_eq.symm⟩
          rw [CyclicPreProof.cyclicStep_iff]; exact Or.inl hc
        · have hcp : P.pre.companion p = none := Option.map_eq_none_iff.mp hcomp_p
          have har_eq : (if isGadgetActive u G (shiftNode u G.exit p)
              then G.arity ((shiftNode u G.exit p).drop u.length)
              else P.pre.arity (unshiftNode u G.exit (shiftNode u G.exit p))) = P.pre.arity p := by
            simp only [hnotact, ↓reduceIte, hunsh]
          have hi_lt : i.val < P.pre.arity p := (Fin.cast har_eq i).isLt
          refine ⟨p ++ [i.val], (P.pre.child_mem p hp i.val).mpr ⟨hcp, hi_lt⟩, ?_, ?_⟩
          · rw [CyclicPreProof.cyclicStep_iff]; exact Or.inr ⟨hcp, ⟨i.val, hi_lt⟩, rfl⟩
          · rw [hi_eq, shiftNode_append_singleton hpu i.val]
    have hex_orig : ∀ m, ∃ p ∈ P.pre.nodes, π.node (pos m) = shiftNode u G.exit p := by
      intro m
      induction m with
      | zero => exact ⟨p₀, hp₀, hk₀_eq⟩
      | succ m ih =>
        rcases ih with ⟨p, hp, hEq⟩
        rcases horig_step (pos m) p hp hEq with ⟨p', hp', _, hEq'⟩
        exact ⟨p', hp', hEq'⟩
    let orig : ℕ → List ℕ := fun m => Classical.choose (hex_orig m)
    have horig_mem : ∀ m, orig m ∈ P.pre.nodes := fun m => (Classical.choose_spec (hex_orig m)).1
    have horig_eq : ∀ m, π.node (pos m) = shiftNode u G.exit (orig m) :=
      fun m => (Classical.choose_spec (hex_orig m)).2
    have horig_cycStep : ∀ m, P.pre.CyclicStep (orig m) (orig (m + 1)) := by
      intro m
      rcases horig_step (pos m) (orig m) (horig_mem m) (horig_eq m) with ⟨p', hp', hcs, hEq'⟩
      have heq_p' : orig (m + 1) = p' :=
        shiftNode_inj P.pre hu har G.exit_ne_nil (orig (m + 1)) (horig_mem (m + 1)) p' hp'
          ((horig_eq (m + 1)).symm.trans hEq')
      exact heq_p' ▸ hcs
    let π_orig : CyclicPreProof.CyclicPath P.pre :=
      { node := orig, mem := horig_mem, step := horig_cycStep }
    -- Apply `P.gtc` to `π_orig`.
    rcases (CyclicPreProof.hasInfProgressingTrace_iff _ _).mp
        ((CyclicPreProof.globalTraceCondition_iff _).mp P.gtc π_orig) with
      ⟨j₀, C, prog, htrace, hinf⟩
    -- For every `m`, when `orig (j₀ + m) = u`, extract the spine trace function `f_m`.
    have hex_spine : ∀ m, orig (j₀ + m) = u →
        ∃ f : Fin (G.exit.length + 1) → S.IndAtom,
          f ⟨0, Nat.zero_lt_succ _⟩ = C m ∧
          f ⟨G.exit.length, Nat.lt_succ_self _⟩ = C (m + 1) ∧
          ∀ (r : Fin G.exit.length),
            ∃ (hlt : G.exit[r.val] < G.arity (G.exit.take r.val)),
              S.TraceStep (G.rule (G.exit.take r.val)) (G.seq (G.exit.take r.val))
                (fun i => G.seq (G.exit.take r.val ++ [i.val]))
                ⟨G.exit[r.val], hlt⟩ (f ⟨r.val, by omega⟩) (f ⟨r.val + 1, by omega⟩) false := by
      intro m hmu
      have hts_m := htrace m
      rw [CyclicPreProof.cyclicStepTrace_iff] at hts_m
      dsimp only [π_orig] at hts_m
      rw [hmu] at hts_m
      rcases hts_m with ⟨hbad, _⟩ | ⟨_, ⟨i, hi_eq, hts_u⟩⟩
      · rw [hcomp] at hbad; cases hbad
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
        subst hi0
        have hts_u' : S.TraceStep (P.pre.rule u) (P.pre.seq u)
            (fun j : Fin (P.pre.arity u) => P.pre.seq (u ++ [j.val]))
            ⟨0, by rw [har]; omega⟩ (C m) (C (m + 1)) (prog m) :=
          traceStep_cast rfl rfl rfl (fun _ => (CyclicPreProof.prems_apply ..).symm) rfl rfl rfl
            hts_u
        have hts_sub := (S.traceStep_subst_iff hrule (P.pre.rule_valid u hu hcomp)).mp hts_u'
        rcases hts_sub with ⟨_, hC1_mem, hC0_eq⟩
        rcases G.spine_trace (C (m + 1)) hC1_mem with ⟨f, hf0, hfe, hfstep⟩
        exact ⟨f, hf0.trans hC0_eq.symm, hfe, hfstep⟩
    -- Unique interval decomposition for every `t : ℕ` relative to `pos j₀`.
    have hex_seg : ∀ t : ℕ, ∃ m : ℕ, pos (j₀ + m) ≤ pos j₀ + t ∧ pos j₀ + t < pos (j₀ + m + 1) := by
      intro t
      induction t with
      | zero => exact ⟨0, by simp, by simpa using hpos_lt j₀⟩
      | succ t ih =>
        rcases ih with ⟨m, hle, hlt⟩
        by_cases heq : pos j₀ + t + 1 = pos (j₀ + m + 1)
        · refine ⟨m + 1, ?_, ?_⟩
          · rw [← Nat.add_assoc, ← Nat.add_assoc, heq]
          · rw [← Nat.add_assoc, ← Nat.add_assoc, heq]; exact hpos_lt (j₀ + m + 1)
        · exact ⟨m, by omega, by omega⟩
    let segIdx (t : ℕ) : ℕ := Classical.choose (hex_seg t)
    have hseg_spec : ∀ t, pos (j₀ + segIdx t) ≤ pos j₀ + t ∧
        pos j₀ + t < pos (j₀ + segIdx t + 1) := fun t => Classical.choose_spec (hex_seg t)
    have hseg_unique : ∀ t m, pos (j₀ + m) ≤ pos j₀ + t → pos j₀ + t < pos (j₀ + m + 1) →
        segIdx t = m := by
      intro t m hle hlt
      rcases hseg_spec t with ⟨hle', hlt'⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have := hpos_mono (show j₀ + segIdx t + 1 ≤ j₀ + m by omega); omega
      · have := hpos_mono (show j₀ + m + 1 ≤ j₀ + segIdx t by omega); omega
    let C' : ℕ → S.IndAtom := fun t =>
      let m := segIdx t
      if hm : orig (j₀ + m) = u then
        let f := Classical.choose (hex_spine m hm)
        let r := pos j₀ + t - pos (j₀ + m)
        if hr : r < G.exit.length + 1 then f ⟨r, hr⟩ else C m
      else C m
    let prog' : ℕ → Bool := fun t =>
      let m := segIdx t
      if orig (j₀ + m) = u then false else prog m
    have hC'_at_pos : ∀ m, C' (pos (j₀ + m) - pos j₀) = C m := by
      intro m
      have hge := hpos_mono (Nat.le_add_right j₀ m)
      have hadd : pos j₀ + (pos (j₀ + m) - pos j₀) = pos (j₀ + m) := Nat.add_sub_of_le hge
      have hsm : segIdx (pos (j₀ + m) - pos j₀) = m :=
        hseg_unique _ m (by rw [hadd]) (by rw [hadd]; exact hpos_lt _)
      dsimp only [C']
      rw [hsm]
      by_cases hm : orig (j₀ + m) = u
      · simp only [hm, ↓reduceDIte]
        have hr0 : pos j₀ + (pos (j₀ + m) - pos j₀) - pos (j₀ + m) = 0 := by omega
        simp only [hr0, Nat.zero_lt_succ, ↓reduceDIte]
        exact (Classical.choose_spec (hex_spine m hm)).1
      · simp only [hm, ↓reduceDIte]
    rw [CyclicPreProof.hasInfProgressingTrace_iff]
    refine ⟨pos j₀, C', prog', ?_, ?_⟩
    · intro t
      set m := segIdx t with hm_def
      have hspec := hseg_spec t
      rw [← hm_def] at hspec
      rcases hspec with ⟨hle, hlt⟩
      by_cases hm : orig (j₀ + m) = u
      · -- Inside the gadget traversal from `u` to `u ++ G.exit`.
        have hnode_u : π.node (pos (j₀ + m)) = u := by
          rw [horig_eq (j₀ + m), hm, shiftNode_self]
        have hpos_m1 : pos (j₀ + m + 1) = pos (j₀ + m) + G.exit.length := by
          rw [hpos_succ]; simp only [hnode_u, ↓reduceIte]
        set r := pos j₀ + t - pos (j₀ + m) with hr_def
        have hr_lt : r < G.exit.length := by omega
        have hwalk_all := (splice_gadget_traversal P.pre u hu hcomp har G π (pos (j₀ + m)) []
          G.root_mem G.exit_ne_nil.symm (by simpa using hnode_u)).2.2
        have hnode_t : π.node (pos j₀ + t) = u ++ G.exit.take r := by
          have := hwalk_all r (by simp; omega)
          have hidx : pos (j₀ + m) + r = pos j₀ + t := by omega
          simpa [hidx] using this
        have hnode_t1 : π.node (pos j₀ + t + 1) = u ++ G.exit.take (r + 1) := by
          have := hwalk_all (r + 1) (by simp; omega)
          have hidx : pos (j₀ + m) + (r + 1) = pos j₀ + t + 1 := by omega
          simpa [hidx] using this
        have htake_mem : G.exit.take r ∈ G.nodes :=
          G.mem_of_append (l₂ := G.exit.drop r) (by simpa using G.exit_mem)
        have htake_ne : G.exit.take r ≠ G.exit := by
          intro hEq
          have hl := congrArg List.length hEq
          rw [List.length_take_of_le (by omega)] at hl; omega
        have hact_t : isGadgetActive u G (u ++ G.exit.take r) :=
          ⟨⟨_, rfl⟩, by simpa using htake_mem, by simpa using htake_ne⟩
        let f := Classical.choose (hex_spine m hm)
        have hf_spec := Classical.choose_spec (hex_spine m hm)
        rcases hf_spec.2.2 ⟨r, hr_lt⟩ with ⟨hget_lt, hts_r⟩
        have hC'_t : C' t = f ⟨r, by omega⟩ := by
          dsimp only [C']
          rw [← hm_def]; simp only [hm, ↓reduceDIte]
          rw [← hr_def]
          have hr' : r < G.exit.length + 1 := by omega
          simp only [hr', ↓reduceDIte]
          rfl
        have hC'_t1 : C' (t + 1) = f ⟨r + 1, by omega⟩ := by
          by_cases hlast : r + 1 = G.exit.length
          · have ht1_eq : t + 1 = pos (j₀ + (m + 1)) - pos j₀ := by
              have := hpos_mono (Nat.le_add_right j₀ (m + 1))
              rw [← Nat.add_assoc, hpos_m1] at this ⊢; omega
            rw [ht1_eq, hC'_at_pos (m + 1)]
            have hidx : (⟨r + 1, by omega⟩ : Fin (G.exit.length + 1)) =
                ⟨G.exit.length, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; exact hlast)
            rw [hidx]
            exact hf_spec.2.1.symm
          · have hseg_t1 : segIdx (t + 1) = m :=
              hseg_unique (t + 1) m (by omega) (by rw [hpos_m1]; omega)
            dsimp only [C']
            rw [hseg_t1]; simp only [hm, ↓reduceDIte]
            have hr1 : pos j₀ + (t + 1) - pos (j₀ + m) = r + 1 := by omega
            have hr1_lt : pos j₀ + (t + 1) - pos (j₀ + m) < G.exit.length + 1 := by omega
            simp only [hr1_lt, ↓reduceDIte]
            exact congrArg f (Fin.ext hr1)
        have hprog'_t : prog' t = false := by
          dsimp only [prog']
          rw [← hm_def]; simp only [hm, ↓reduceIte]
        rw [CyclicPreProof.cyclicStepTrace_iff, hnode_t, hnode_t1, hC'_t, hC'_t1, hprog'_t]
        refine Or.inr ⟨by simp only [spliceBridgePreProof, hact_t, ↓reduceIte], ?_⟩
        have har_eq : P'.arity (u ++ G.exit.take r) = G.arity (G.exit.take r) := by
          simp only [P', spliceBridgePreProof, hact_t, ↓reduceIte, List.drop_left]
        refine ⟨⟨G.exit[r], by rw [har_eq]; exact hget_lt⟩, ?_, ?_⟩
        · rw [List.take_succ_eq_append_getElem hr_lt, List.append_assoc]
        · have hrule_eq : P'.rule (u ++ G.exit.take r) = G.rule (G.exit.take r) := by
            simp only [P', spliceBridgePreProof, hact_t, ↓reduceIte, List.drop_left]
          have hseq_eq : P'.seq (u ++ G.exit.take r) = G.seq (G.exit.take r) := by
            simp only [P', spliceBridgePreProof, hact_t, ↓reduceIte, List.drop_left]
          refine traceStep_cast har_eq hrule_eq hseq_eq ?_ rfl rfl rfl hts_r
          intro i
          rw [CyclicPreProof.prems_apply]
          have hi_lt : i.val < G.arity (G.exit.take r) := (Fin.cast har_eq i).isLt
          have hgi_mem : G.exit.take r ++ [i.val] ∈ G.nodes :=
            (G.child_mem _ htake_mem htake_ne i.val).mpr hi_lt
          by_cases hgi_exit : G.exit.take r ++ [i.val] = G.exit
          · have hnotact : ¬ isGadgetActive u G ((u ++ G.exit.take r) ++ [i.val]) := by
              rintro ⟨_, _, hne⟩
              rw [List.append_assoc, List.drop_left] at hne; exact hne hgi_exit
            simp only [P', spliceBridgePreProof, hnotact, ↓reduceIte]
            rw [List.append_assoc, hgi_exit]
            have hunsh_e : unshiftNode u G.exit (u ++ G.exit) = u ++ [0] := by
              rw [← shiftNode_child_zero u G.exit]
              exact unshiftNode_shiftNode P.pre hu har G.exit_ne_nil hu0_mem
            rw [hunsh_e]
            exact G.exit_seq.symm.trans (congrArg G.seq hgi_exit.symm)
          · have hact_i : isGadgetActive u G ((u ++ G.exit.take r) ++ [i.val]) := by
              refine ⟨⟨G.exit.take r ++ [i.val], by rw [List.append_assoc]⟩, ?_, ?_⟩
              · rw [List.append_assoc, List.drop_left]; exact hgi_mem
              · rw [List.append_assoc, List.drop_left]; exact hgi_exit
            simp only [P', spliceBridgePreProof, hact_i, ↓reduceIte]
            rw [List.append_assoc, List.drop_left]; rfl
      · -- Regular 1-step original transition (not at `u`).
        have hnode_ne_u : π.node (pos (j₀ + m)) ≠ u := by
          rw [horig_eq (j₀ + m)]
          intro hbad
          have hbad' : shiftNode u G.exit (orig (j₀ + m)) = shiftNode u G.exit u :=
            hbad.trans (shiftNode_self u G.exit).symm
          exact hm (shiftNode_inj P.pre hu har G.exit_ne_nil _ (horig_mem (j₀ + m)) u hu hbad')
        have hpos_m1 : pos (j₀ + m + 1) = pos (j₀ + m) + 1 := by
          rw [hpos_succ]; simp only [hnode_ne_u, ↓reduceIte]
        have ht_eq : pos j₀ + t = pos (j₀ + m) := by omega
        have ht1_eq : pos j₀ + t + 1 = pos (j₀ + (m + 1)) := by
          rw [← Nat.add_assoc, hpos_m1]; omega
        have hC'_t : C' t = C m := by
          dsimp only [C']
          rw [← hm_def]; simp only [hm, ↓reduceDIte]
        have hC'_t1 : C' (t + 1) = C (m + 1) := by
          have : t + 1 = pos (j₀ + (m + 1)) - pos j₀ := by
            have := hpos_mono (Nat.le_add_right j₀ (m + 1)); omega
          rw [this, hC'_at_pos (m + 1)]
        have hprog'_t : prog' t = prog m := by
          dsimp only [prog']
          rw [← hm_def]; simp only [hm, ↓reduceIte]
        have hnotact : ¬ isGadgetActive u G (shiftNode u G.exit (orig (j₀ + m))) :=
          not_isGadgetActive_shiftNode P.pre hu har G (horig_mem (j₀ + m)) hm
        have hunsh : unshiftNode u G.exit (shiftNode u G.exit (orig (j₀ + m))) = orig (j₀ + m) :=
          unshiftNode_shiftNode P.pre hu har G.exit_ne_nil (horig_mem (j₀ + m))
        rw [ht1_eq, ht_eq, horig_eq (j₀ + m), horig_eq (j₀ + (m + 1)), hC'_t, hC'_t1, hprog'_t]
        have hts_m := htrace m
        rw [CyclicPreProof.cyclicStepTrace_iff] at hts_m ⊢
        dsimp only [π_orig] at hts_m
        have hidx1 : j₀ + m + 1 = j₀ + (m + 1) := by omega
        rw [hidx1] at hts_m
        rcases hts_m with ⟨hbud, hpf, ha_mem, hb_eq⟩ | ⟨hcomp_m, ⟨i, hi_eq, hts_orig⟩⟩
        · left
          refine ⟨?_, hpf, ?_, hb_eq⟩
          · simp only [spliceBridgePreProof, hnotact, ↓reduceIte, hunsh, hbud, Option.map_some]
          · simpa only [P', spliceBridgePreProof, hnotact, ↓reduceIte, hunsh] using ha_mem
        · right
          have hcomp' : P'.companion (shiftNode u G.exit (orig (j₀ + m))) = none := by
            simp only [P', spliceBridgePreProof, hnotact, ↓reduceIte, hunsh, hcomp_m,
              Option.map_none]
          have har_eq : P'.arity (shiftNode u G.exit (orig (j₀ + m))) =
              P.pre.arity (orig (j₀ + m)) := by
            simp only [P', spliceBridgePreProof, hnotact, ↓reduceIte, hunsh]
          refine ⟨hcomp', ⟨i.val, by rw [har_eq]; exact i.isLt⟩, ?_, ?_⟩
          · rw [hi_eq, shiftNode_append_singleton hm i.val]
          · have hrule_eq : P'.rule (shiftNode u G.exit (orig (j₀ + m))) =
                P.pre.rule (orig (j₀ + m)) := by
              simp only [P', spliceBridgePreProof, hnotact, ↓reduceIte, hunsh]
            have hseq_eq : P'.seq (shiftNode u G.exit (orig (j₀ + m))) =
                P.pre.seq (orig (j₀ + m)) := by
              simp only [P', spliceBridgePreProof, hnotact, ↓reduceIte, hunsh]
            refine traceStep_cast har_eq hrule_eq hseq_eq ?_ rfl rfl rfl hts_orig
            intro j
            rw [CyclicPreProof.prems_apply, CyclicPreProof.prems_apply,
              ← shiftNode_append_singleton hm j.val]
            have hj_lt : j.val < P.pre.arity (orig (j₀ + m)) := (Fin.cast har_eq j).isLt
            have hch_mem : orig (j₀ + m) ++ [j.val] ∈ P.pre.nodes :=
              (P.pre.child_mem _ (horig_mem (j₀ + m)) j.val).mpr ⟨hcomp_m, hj_lt⟩
            by_cases hju : orig (j₀ + m) ++ [j.val] = u
            · rw [hju, shiftNode_self]
              simp only [P', spliceBridgePreProof, isGadgetActive_u u G, ↓reduceIte,
                List.drop_length]
              rw [G.root_seq]
              exact congrArg P.pre.seq hju.symm
            · have hna := not_isGadgetActive_shiftNode P.pre hu har G hch_mem hju
              have hun := unshiftNode_shiftNode P.pre hu har G.exit_ne_nil hch_mem
              simp only [P', spliceBridgePreProof, hna, ↓reduceIte, hun]; rfl
    · -- Infinitely many progressing steps in `prog'`.
      intro N
      rcases hinf N with ⟨m, hmN, hprog_true⟩
      -- Note `orig (j₀ + m) ≠ u`, because `(Subst θ)` at `u` forces `prog m = false`.
      have hm_ne_u : orig (j₀ + m) ≠ u := by
        intro hmu
        have hts_m := htrace m
        rw [CyclicPreProof.cyclicStepTrace_iff] at hts_m
        dsimp only [π_orig] at hts_m
        rw [hmu] at hts_m
        rcases hts_m with ⟨hbad, _⟩ | ⟨_, ⟨i, _, hts_u⟩⟩
        · rw [hcomp] at hbad; cases hbad
        · have hts_u' : S.TraceStep (P.pre.rule u) (P.pre.seq u) (fun j => P.pre.seq (u ++ [j.val]))
              i (C m) (C (m + 1)) (prog m) :=
            traceStep_cast rfl rfl rfl (fun _ => (CyclicPreProof.prems_apply ..).symm) rfl rfl rfl
              hts_u
          have hfalse := ((S.traceStep_subst_iff hrule (P.pre.rule_valid u hu hcomp)).mp hts_u').1
          rw [hprog_true] at hfalse; cases hfalse
      have hpos_ge : ∀ k, pos j₀ + k ≤ pos (j₀ + k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hlt := hpos_lt (j₀ + k)
          have hassoc : j₀ + (k + 1) = j₀ + k + 1 := by omega
          rw [hassoc]; omega
      have hpos_m := hpos_ge m
      let t := pos (j₀ + m) - pos j₀
      have ht_ge : t ≥ N := by omega
      have hge0 := hpos_mono (Nat.le_add_right j₀ m)
      have hadd : pos j₀ + t = pos (j₀ + m) := Nat.add_sub_of_le hge0
      have hsm : segIdx t = m :=
        hseg_unique t m (by rw [hadd]) (by rw [hadd]; exact hpos_lt _)
      refine ⟨t, ht_ge, ?_⟩
      dsimp only [prog']
      rw [hsm]; simp only [hm_ne_u, ↓reduceIte]
      exact hprog_true

theorem spliceBridgeProof_conclusion (P : CyclicProof S) (u : List ℕ)
    (hu : u ∈ P.pre.nodes) (hcomp : P.pre.companion u = none)
    {θ : Subst L Var} (hrule : S.asSubst (P.pre.rule u) = some θ)
    (G : BridgeGadget S (P.pre.seq u) (P.pre.seq (u ++ [0])) (fun a => S.substAtom a θ)) :
    (spliceBridgeProof P u hu hcomp hrule G).pre.conclusion = P.pre.conclusion := by
  classical
  have har : P.pre.arity u = 1 :=
    ((S.validRule_subst_iff hrule).mp (P.pre.rule_valid u hu hcomp)).1
  rw [CyclicPreProof.conclusion_eq, CyclicPreProof.conclusion_eq]
  simp only [spliceBridgeProof, spliceBridgePreProof]
  by_cases hu0 : u = []
  · have hact : isGadgetActive u G [] := hu0 ▸ isGadgetActive_u [] G
    simp only [hact, ↓reduceIte]
    have hdrop : ([] : List ℕ).drop u.length = [] := List.drop_nil
    rw [hdrop, G.root_seq, hu0]
  · have hnotact : ¬ isGadgetActive u G [] := by
      rintro ⟨hpfx, _, _⟩
      exact hu0 (List.eq_nil_of_prefix_nil hpfx)
    have hunsh : unshiftNode u G.exit [] = [] := by
      have h1 := unshiftNode_shiftNode P.pre hu har G.exit_ne_nil P.pre.root_mem
      rwa [shiftNode_nil] at h1
    simp only [hnotact, ↓reduceIte, hunsh]

theorem spliceBridgeProof_composite_card_lt (P : CyclicProof S) (u : List ℕ)
    (hu : u ∈ P.pre.nodes) (hcomp : P.pre.companion u = none)
    {θ : Subst L Var} (hrule : S.asSubst (P.pre.rule u) = some θ) (hnotAt : ¬ θ.IsAtomic)
    (G : BridgeGadget S (P.pre.seq u) (P.pre.seq (u ++ [0])) (fun a => S.substAtom a θ)) :
    (compositeSubstNodes (spliceBridgeProof P u hu hcomp hrule G).pre).card <
      (compositeSubstNodes P.pre).card := by
  classical
  have har : P.pre.arity u = 1 :=
    ((S.validRule_subst_iff hrule).mp (P.pre.rule_valid u hu hcomp)).1
  have hu_comp : u ∈ compositeSubstNodes P.pre :=
    Finset.mem_filter.mpr ⟨hu, hcomp, θ, hrule, hnotAt⟩
  have hsub : compositeSubstNodes (spliceBridgeProof P u hu hcomp hrule G).pre ⊆
      ((compositeSubstNodes P.pre).erase u).image (shiftNode u G.exit) := by
    intro q hq
    simp only [compositeSubstNodes, Finset.mem_filter] at hq
    rcases hq with ⟨hq_mem, hq_comp, σ, hσ_rule, hσ_not⟩
    by_cases hact : isGadgetActive u G q
    · simp only [spliceBridgeProof, spliceBridgePreProof, hact, ↓reduceIte] at hσ_rule
      exact absurd (G.all_atomic (q.drop u.length) hact.2.1 hact.2.2 σ hσ_rule) hσ_not
    · rcases exists_orig_of_not_isGadgetActive P.pre hu hcomp har G hq_mem hact with
        ⟨p, hp, hp_ne, rfl⟩
      have hunsh := unshiftNode_shiftNode P.pre hu har G.exit_ne_nil hp
      simp only [spliceBridgeProof, spliceBridgePreProof, hact, ↓reduceIte, hunsh,
        Option.map_eq_none_iff] at hq_comp hσ_rule
      exact Finset.mem_image.mpr
        ⟨p, Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_filter.mpr ⟨hp, hq_comp, σ, hσ_rule, hσ_not⟩⟩,
          rfl⟩
  calc (compositeSubstNodes (spliceBridgeProof P u hu hcomp hrule G).pre).card
      ≤ (((compositeSubstNodes P.pre).erase u).image (shiftNode u G.exit)).card :=
        Finset.card_le_card hsub
    _ ≤ ((compositeSubstNodes P.pre).erase u).card := Finset.card_image_le
    _ < (compositeSubstNodes P.pre).card := Finset.card_erase_lt_of_mem hu_comp

theorem spliceBridgeProof_usedRules (P : CyclicProof S) (u : List ℕ)
    (hu : u ∈ P.pre.nodes) (hcomp : P.pre.companion u = none)
    {θ : Subst L Var} (hrule : S.asSubst (P.pre.rule u) = some θ)
    (G : BridgeGadget S (P.pre.seq u) (P.pre.seq (u ++ [0])) (fun a => S.substAtom a θ))
    {k : S.RuleKind} (hk : k ∈ (spliceBridgeProof P u hu hcomp hrule G).pre.usedRules) :
    k ∈ P.pre.usedRules ∨ ∃ g ∈ G.nodes, g ≠ G.exit ∧ S.ruleKind (G.rule g) = k := by
  classical
  have har : P.pre.arity u = 1 :=
    ((S.validRule_subst_iff hrule).mp (P.pre.rule_valid u hu hcomp)).1
  rcases (CyclicPreProof.mem_usedRules_iff _ _).mp hk with ⟨q, hq_mem, hq_comp, hq_kind⟩
  by_cases hact : isGadgetActive u G q
  · right
    simp only [spliceBridgeProof, spliceBridgePreProof, hact, ↓reduceIte] at hq_kind
    exact ⟨q.drop u.length, hact.2.1, hact.2.2, hq_kind⟩
  · left
    rcases exists_orig_of_not_isGadgetActive P.pre hu hcomp har G hq_mem hact with ⟨p, hp, _, rfl⟩
    have hunsh := unshiftNode_shiftNode P.pre hu har G.exit_ne_nil hp
    simp only [spliceBridgeProof, spliceBridgePreProof, hact, ↓reduceIte, hunsh,
      Option.map_eq_none_iff] at hq_comp hq_kind
    exact (CyclicPreProof.mem_usedRules_iff _ _).mpr ⟨p, hp, hq_comp, hq_kind⟩

/-- General composite-substitution elimination from a per-instance gadget constructor: repeatedly
splices gadgets into `P` until every remaining `(Subst)` node is atomic, tracking all newly
introduced rule kinds inside `K`. -/
theorem elim_composite_subst_of_gadgets (S : CyclicSystem L Var) (K : Set S.RuleKind)
    (mkGadget : ∀ (e : S.Seq) (θ : Subst L Var), ¬ θ.IsAtomic →
      ∃ G : BridgeGadget S (S.substSeq e θ) e (fun a => S.substAtom a θ),
        ∀ g ∈ G.nodes, g ≠ G.exit → S.ruleKind (G.rule g) ∈ K)
    (P : CyclicProof S) :
    ∃ Q : CyclicProof S,
      Q.pre.conclusion = P.pre.conclusion ∧
      Q.pre.AllSubstAtomic ∧
      Q.pre.usedRules ⊆ P.pre.usedRules ∪ K := by
  classical
  suffices h : ∀ n (P : CyclicProof S), (compositeSubstNodes P.pre).card ≤ n →
      ∃ Q : CyclicProof S,
        Q.pre.conclusion = P.pre.conclusion ∧
        Q.pre.AllSubstAtomic ∧
        Q.pre.usedRules ⊆ P.pre.usedRules ∪ K by
    exact h (compositeSubstNodes P.pre).card P (le_refl _)
  intro n
  induction n with
  | zero =>
    intro P hcard
    have hempty : compositeSubstNodes P.pre = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    exact ⟨P, rfl, (allSubstAtomic_iff_compositeSubstNodes_eq_empty P.pre).mpr hempty,
      Set.subset_union_left⟩
  | succ n ih =>
    intro P hcard
    by_cases hempty : compositeSubstNodes P.pre = ∅
    · exact ⟨P, rfl, (allSubstAtomic_iff_compositeSubstNodes_eq_empty P.pre).mpr hempty,
        Set.subset_union_left⟩
    · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨u, hu_filt⟩
      simp only [compositeSubstNodes, Finset.mem_filter] at hu_filt
      rcases hu_filt with ⟨hu_mem, hu_comp, θ, hrule, hnotAt⟩
      have hval := (S.validRule_subst_iff hrule).mp (P.pre.rule_valid u hu_mem hu_comp)
      rcases mkGadget (P.pre.seq (u ++ [0])) θ hnotAt with ⟨G₀, hG₀K⟩
      let G := G₀.congr hval.2.symm rfl (fun _ _ => rfl)
      let P' := spliceBridgeProof P u hu_mem hu_comp hrule G
      have hcard' : (compositeSubstNodes P'.pre).card ≤ n := by
        have hlt := spliceBridgeProof_composite_card_lt P u hu_mem hu_comp hrule hnotAt G
        dsimp only [P']
        omega
      rcases ih P' hcard' with ⟨Q, hQconcl, hQat, hQrules⟩
      refine ⟨Q, hQconcl.trans (spliceBridgeProof_conclusion P u hu_mem hu_comp hrule G), hQat, ?_⟩
      intro k hk
      rcases hQrules hk with hk' | hkK
      · rcases spliceBridgeProof_usedRules P u hu_mem hu_comp hrule G hk' with
          hkP | ⟨g, hg, hne, hgk⟩
        · exact Or.inl hkP
        · rw [BridgeGadget.congr_nodes] at hg
          rw [BridgeGadget.congr_exit] at hne
          rw [BridgeGadget.congr_rule] at hgk
          exact Or.inr (hgk ▸ hG₀K g hg hne)
      · exact Or.inr hkK

end Splice


end SpliceBridge

end

end Papers.arxiv_2510_14749
