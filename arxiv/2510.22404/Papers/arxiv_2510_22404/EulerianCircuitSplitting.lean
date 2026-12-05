module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Z. Q. Chen, S. Kitaev, X. Lang, A.
   Pyatkin, R. Tang, "Efficient k-mer Dataset Compression Using Eulerian Covers of de Bruijn
   Graphs and BWT", arXiv:2510.22404, https://arxiv.org/abs/2510.22404v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22404.DeBruijnEulerization

import Mathlib.Tactic.Linarith

/-!
# Eulerian Circuit Rotation and Edge-Identity Splitting (Algorithm 3)

This module formalizes Section 3.3 (Algorithm 3: splitting closed Eulerian circuits of the
Eulerized multigraph `G' = (V, E ∪ E')` at artificial edges `E'`):

1. **Zero consecutive artificial edges**: because `S⁺ ∩ S⁻ = ∅`, no two added arrows in
   `EulerizedArrow Q` can appear consecutively along any walk, and no added arrow is a self-loop.
2. **Cyclic tour rotation and edge-identity splitting (Algorithm 3)**: rotating each closed
   Eulerian circuit of `EulerizedArrow Q` that contains artificial edges so that it terminates at
   an artificial edge and splitting by edge identity (`Sum.inl` vs. `Sum.inr`) produces an
   Eulerian cover `T` of `Q` of size `c₀ + |E'|`, where `c₀` is the number of active components of
   `G'` containing no artificial edges.
3. **MCTR word-multiset existence**: spelling out `T` yields a word multiset `W` with
   `puff(W) = M`, `|W| = c₀ + |E'|`, and every word of length `≥ k`.

## Main declarations

- `Papers.arxiv_2510_22404.no_consecutive_addedArrows`,
  `Papers.arxiv_2510_22404.addedArrow_ne`
- `Papers.arxiv_2510_22404.IsBalancedActiveComponent`,
  `Papers.arxiv_2510_22404.balancedActiveComponentCount`
- `Papers.arxiv_2510_22404.exists_mctrEulerianCover`,
  `Papers.arxiv_2510_22404.exists_mctrWords`

## Source correspondence

- `compression-final.tex` (`arXiv:2510.22404`):
  - Section 3.3, Algorithm 3: `no_consecutive_addedArrows`,
    `exists_mctrEulerianCover`, `exists_mctrWords`.

## Source notes

- Algorithm 3 (, lines 19–35) splits the raw unrotated closed tour `P`
  produced by Hierholzer's loop from an arbitrary start vertex `u` and tests `(v_i, v_{i+1}) ∈ E'`
  by vertex pair rather than edge identity. Rotating `P` so it terminates at an artificial edge
  and splitting by edge identity (`Sum.inr`) avoids splitting an intact trail across the tour
  boundary and preserves real edges parallel to artificial edges.
-/

@[expose] public section

namespace Papers.arxiv_2510_22404

open Finset TauCeti Relation

section ZeroConsecutiveAddedArrows

variable {V : Type*} [Fintype V] (Q : V → V → Type*) [∀ x y, Fintype (Q x y)]

/-- Since `S⁺` and `S⁻` are vertex-disjoint (`disjoint_excessIn_excessOut`), no two artificial
arrows in `AddedArrow Q` can appear consecutively. -/
theorem no_consecutive_addedArrows {u v w : V}
    (e₁ : AddedArrow Q u v) (e₂ : AddedArrow Q v w) : False := by
  classical
  have hv_out : v ∈ excessOutList Q := by
    rw [← map_snd_addedEdgeList Q]
    exact List.mem_map.mpr
      ⟨(addedEdgeList Q)[e₁.1], List.getElem_mem e₁.1.2, (Prod.mk.inj e₁.2).2⟩
  have hv_in : v ∈ excessInList Q := by
    rw [← map_fst_addedEdgeList Q]
    exact List.mem_map.mpr
      ⟨(addedEdgeList Q)[e₂.1], List.getElem_mem e₂.1.2, (Prod.mk.inj e₂.2).1⟩
  exact disjoint_excessIn_excessOut Q v ⟨hv_in, hv_out⟩

/-- No artificial arrow in `AddedArrow Q` is a self-loop. -/
lemma addedArrow_ne {u v : V} (e : AddedArrow Q u v) : u ≠ v := by
  rintro rfl
  exact no_consecutive_addedArrows Q e e

end ZeroConsecutiveAddedArrows

section EulerizedCircuitSplitting

variable {V : Type*}

section WithGraph

variable [Fintype V] (Q : V → V → Type*) [∀ x y, Fintype (Q x y)]

private def splitWalkAtArt {u v : V}
    (p : TauCeti.ArrowWalk (EulerizedArrow Q) u v)
    (h : ∃ a ∈ p.arrows, a.2.2.isRight) :
    Σ (x y : V) (e : AddedArrow Q x y) (p₁ : TauCeti.ArrowWalk (EulerizedArrow Q) u x),
      { p₂ : TauCeti.ArrowWalk (EulerizedArrow Q) y v //
        p.arrows = p₁.arrows ++ [⟨x, y, .inr e⟩] ++ p₂.arrows } :=
  match v, p with
  | _, .nil _ => False.elim (by simp at h)
  | _, @Quiver.Path.cons _ ⟨EulerizedArrow Q⟩ _ x y q (.inr e) =>
    ⟨x, y, e, q, .nil y, by simp [TauCeti.ArrowWalk.arrows_cons]⟩
  | _, @Quiver.Path.cons _ ⟨EulerizedArrow Q⟩ _ x y q (.inl e₀) => by
    have hq : ∃ a ∈ TauCeti.ArrowWalk.arrows q, a.2.2.isRight := by
      obtain ⟨a, ha, hright⟩ := h
      rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact ⟨a, ha, hright⟩
      · simp at hright
    obtain ⟨x₀, y₀, e, q₁, q₂, hsplit⟩ := splitWalkAtArt q hq
    refine ⟨x₀, y₀, e, q₁, q₂.cons (.inl e₀), ?_⟩
    simp [TauCeti.ArrowWalk.arrows_cons, hsplit, List.append_assoc]

private def liftOrigWalk {u v : V}
    (p : TauCeti.ArrowWalk (EulerizedArrow Q) u v)
    (h : ∀ a ∈ p.arrows, a.2.2.isLeft) :
    { w : TauCeti.ArrowWalk Q u v //
      w.arrows.map (fun a ↦ ⟨a.1, a.2.1, .inl a.2.2⟩) = p.arrows } :=
  match v, p with
  | _, .nil _ => ⟨@Quiver.Path.nil V ⟨Q⟩ u, by simp⟩
  | _, @Quiver.Path.cons _ ⟨EulerizedArrow Q⟩ _ x y q (.inl e₀) => by
    have hq : ∀ a ∈ TauCeti.ArrowWalk.arrows q, a.2.2.isLeft := by
      intro a ha
      exact h a (by simp [TauCeti.ArrowWalk.arrows_cons, ha])
    obtain ⟨wq, hwq⟩ := liftOrigWalk q hq
    refine ⟨wq.cons e₀, ?_⟩
    simp [TauCeti.ArrowWalk.arrows_cons, hwq]
  | _, @Quiver.Path.cons _ ⟨EulerizedArrow Q⟩ _ x y q (.inr e) => by
    have hbad := h ⟨x, y, .inr e⟩ (by simp [TauCeti.ArrowWalk.arrows_cons])
    simp at hbad

/-- A walk in `EulerizedArrow Q` is valid for splitting if it does not start with an artificial
arrow and has no two consecutive artificial arrows. -/
private def ValidSplitWalk {u v : V} (p : TauCeti.ArrowWalk (EulerizedArrow Q) u v) : Prop :=
  match v, p with
  | _, .nil _ => True
  | _, .cons q (.inl _) => ValidSplitWalk q
  | _, .cons (.nil _) (.inr _) => False
  | _, .cons (.cons _ (.inr _)) (.inr _) => False
  | _, .cons (.cons q' (.inl _)) (.inr _) => ValidSplitWalk q'

private lemma validSplitWalk_of_start_addedArrow
    {x₀ u v : V} (e₀ : AddedArrow Q x₀ u)
    (p : TauCeti.ArrowWalk (EulerizedArrow Q) u v) : ValidSplitWalk Q p :=
  match v, p with
  | _, .nil _ => trivial
  | _, .cons q (.inl _) => validSplitWalk_of_start_addedArrow e₀ q
  | _, @Quiver.Path.cons _ ⟨EulerizedArrow Q⟩ _ _ _
      (@Quiver.Path.nil _ ⟨EulerizedArrow Q⟩ _) (.inr e₁) =>
    no_consecutive_addedArrows Q e₀ e₁
  | _, @Quiver.Path.cons _ ⟨EulerizedArrow Q⟩ _ _ _
      (@Quiver.Path.cons _ ⟨EulerizedArrow Q⟩ _ _ _ _ (.inr e₁)) (.inr e₂) =>
    no_consecutive_addedArrows Q e₁ e₂
  | _, @Quiver.Path.cons _ ⟨EulerizedArrow Q⟩ _ _ _
      (@Quiver.Path.cons _ ⟨EulerizedArrow Q⟩ _ _ _ q' (.inl _)) (.inr _) =>
    validSplitWalk_of_start_addedArrow e₀ q'

private lemma validSplitWalk_cons_inr
    {x₀ u v z : V} (e₀ : AddedArrow Q x₀ u) (e₁ : AddedArrow Q v z)
    (p : TauCeti.ArrowWalk (EulerizedArrow Q) u v) : ValidSplitWalk Q (p.cons (.inr e₁)) :=
  match v, p with
  | _, .nil _ => no_consecutive_addedArrows Q e₀ e₁
  | _, .cons _ (.inr e₂) => no_consecutive_addedArrows Q e₂ e₁
  | _, .cons q' (.inl _) => validSplitWalk_of_start_addedArrow Q e₀ q'

private def splitWalkAux {u v : V}
    (p : TauCeti.ArrowWalk (EulerizedArrow Q) u v) :
    List (Σ s t, TauCeti.ArrowWalk Q s t) × Option (Σ s, TauCeti.ArrowWalk Q s v) :=
  match v, p with
  | _, .nil _ => ([], none)
  | _, @Quiver.Path.cons _ ⟨EulerizedArrow Q⟩ _ x _ q e =>
    let res := splitWalkAux q
    match e with
    | .inl e₀ =>
      match res.2 with
      | none => (res.1, some ⟨x, (TauCeti.ArrowWalk.nil _).cons e₀⟩)
      | some ⟨s, w⟩ => (res.1, some ⟨s, w.cons e₀⟩)
    | .inr _ =>
      match res.2 with
      | none => (res.1, none)
      | some ⟨s, w⟩ => (res.1 ++ [⟨s, x, w⟩], none)

private def splitAuxArrows {v : V}
    (res : List (Σ s t, TauCeti.ArrowWalk Q s t) × Option (Σ s, TauCeti.ArrowWalk Q s v)) :
    List (Σ s t, Q s t) :=
  (res.1.flatMap fun w ↦ w.2.2.arrows) ++
    match res.2 with
    | none => []
    | some ⟨_, w⟩ => w.arrows

private def walkOrigArrows {u v : V}
    (p : TauCeti.ArrowWalk (EulerizedArrow Q) u v) : List (Σ s t, Q s t) :=
  p.arrows.filterMap fun a ↦
    match a.2.2 with
    | .inl e => some ⟨a.1, a.2.1, e⟩
    | .inr _ => none

private lemma splitWalkAux_arrows {u v : V}
    (p : TauCeti.ArrowWalk (EulerizedArrow Q) u v) :
    splitAuxArrows Q (splitWalkAux Q p) = walkOrigArrows Q p := by
  induction p with
  | nil => simp [splitWalkAux, splitAuxArrows, walkOrigArrows]
  | @cons x y q e ih =>
    dsimp only [splitAuxArrows, walkOrigArrows] at ih
    rcases e with e₀ | e_art
    · simp only [walkOrigArrows, TauCeti.ArrowWalk.arrows_cons, List.filterMap_append,
        List.filterMap_cons, List.filterMap_nil]
      dsimp only [splitWalkAux, splitAuxArrows]
      rcases hq2 : (splitWalkAux Q q).2 with _ | ⟨s, w⟩ <;> dsimp only
      · simp only [hq2, List.append_nil] at ih
        simp [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, ih]
      · simp only [hq2] at ih
        simp only [TauCeti.ArrowWalk.arrows_cons, ← List.append_assoc]
        exact congrArg (· ++ [⟨x, y, e₀⟩]) ih
    · simp only [walkOrigArrows, TauCeti.ArrowWalk.arrows_cons, List.filterMap_append,
        List.filterMap_cons, List.filterMap_nil, List.append_nil]
      dsimp only [splitWalkAux, splitAuxArrows]
      rcases hq2 : (splitWalkAux Q q).2 with _ | ⟨s, w⟩ <;> dsimp only
      · simp only [hq2, List.append_nil] at ih
        simp [ih]
      · simp only [hq2] at ih
        simp [ih]

private lemma splitWalkAux_pos_and_count {u v : V}
    (p : TauCeti.ArrowWalk (EulerizedArrow Q) u v) (hv : ValidSplitWalk Q p) :
    (∀ w ∈ (splitWalkAux Q p).1, 0 < w.2.2.arrows.length) ∧
      (∀ s w, (splitWalkAux Q p).2 = some ⟨s, w⟩ → 0 < w.arrows.length) ∧
      (splitWalkAux Q p).1.length = (p.arrows.filter fun a ↦ a.2.2.isRight).length ∧
      ((splitWalkAux Q p).2 = none ↔
        p.arrows = [] ∨ ∃ a, p.arrows.getLast? = some a ∧ a.2.2.isRight) := by
  induction p with
  | nil =>
    simp [splitWalkAux]
  | @cons x y q e ih =>
    rcases e with e₀ | e_art
    · obtain ⟨h1, h2, h3, _⟩ := ih hv
      dsimp only [splitWalkAux]
      rw [TauCeti.ArrowWalk.arrows_cons, List.filter_append, List.filter_cons]
      simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.append_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq, exists_eq_left']
      rcases hq2 : (splitWalkAux Q q).2 with _ | ⟨s, w⟩
      · refine ⟨h1, ?_, h3, ?_⟩
        · intro s' w' hsome
          obtain ⟨rfl, rfl⟩ := Option.some.inj hsome
          simp
        · simp
      · refine ⟨h1, ?_, h3, ?_⟩
        · intro s' w' hsome
          obtain ⟨rfl, rfl⟩ := Option.some.inj hsome
          have hw := h2 s w hq2
          simp [TauCeti.ArrowWalk.arrows_cons]
        · simp
    · rcases q with _ | @⟨_, z, q', e_prev⟩
      · exact False.elim hv
      · rcases e_prev with e₀ | e_prev_art
        · obtain ⟨h1, _, h3, _⟩ := ih hv
          dsimp only [splitWalkAux]
          rcases hq'2 : (splitWalkAux Q q').2 with _ | ⟨s, w⟩
          all_goals
            have h1' : ∀ w' ∈ (splitWalkAux Q q').1, 0 < w'.2.2.arrows.length := by
              simpa [splitWalkAux, hq'2] using h1
            have h3' : (splitWalkAux Q q').1.length =
                ((TauCeti.ArrowWalk.arrows q').filter fun a ↦ a.2.2.isRight).length := by
              simpa [splitWalkAux, hq'2, TauCeti.ArrowWalk.arrows_cons] using h3
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              TauCeti.ArrowWalk.length_arrows, reduceCtorEq, IsEmpty.forall_iff, implies_true,
              List.length_append, List.length_cons, List.length_nil, zero_add,
              TauCeti.ArrowWalk.arrows_cons, List.append_assoc, List.cons_append, List.nil_append,
              List.filter_append, Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true,
              List.filter_cons_of_neg, List.append_eq_nil_iff,
              TauCeti.ArrowWalk.arrows_eq_nil_iff, and_false, List.getLast?_append,
              List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or,
              Option.some.injEq, exists_eq_left', Sum.isRight_inr, or_true, and_true, true_and]
            refine ⟨?_, by rw [h3']; rfl⟩
            rintro w' (hw' | rfl)
            · simpa using h1' w' hw'
            · simp
        · exact False.elim hv

end WithGraph

end EulerizedCircuitSplitting

section MCTRCover

private def liftCompWalk {V : Type*} (R : V → V → Type*)
    (C : @Quiver.WeaklyConnectedComponent V ⟨R⟩)
    {u v : TauCeti.Quiver.ComponentVertex R C}
    (p : TauCeti.ArrowWalk (TauCeti.Quiver.ComponentHom R C) u v) :
    TauCeti.ArrowWalk R u.1 v.1 :=
  match v, p with
  | _, .nil _ => @Quiver.Path.nil V ⟨R⟩ u.1
  | _, .cons q e => @Quiver.Path.cons V ⟨R⟩ _ _ _ (liftCompWalk R C q) e

@[simp] private lemma arrows_liftCompWalk {V : Type*} (R : V → V → Type*)
    (C : @Quiver.WeaklyConnectedComponent V ⟨R⟩)
    {u v : TauCeti.Quiver.ComponentVertex R C}
    (p : TauCeti.ArrowWalk (TauCeti.Quiver.ComponentHom R C) u v) :
    (liftCompWalk R C p).arrows = p.arrows.map fun a ↦ ⟨a.1.1, a.2.1.1, a.2.2⟩ := by
  induction p with
  | nil => simp [liftCompWalk]
  | cons q e ih => simp [liftCompWalk, TauCeti.ArrowWalk.arrows_cons, ih]

variable {V : Type*} [Fintype V] (Q : V → V → Type*) [∀ x y, Fintype (Q x y)]

/-- A weakly connected component `C` of `EulerizedArrow Q` is a balanced active component of `Q` if
it contains at least one original arrow of `Q` and zero artificial arrows of `AddedArrow Q`. -/
def IsBalancedActiveComponent
    (C : @Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩) : Prop :=
  (∃ a : Σ x y, Q x y, @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ a.1 = C) ∧
    ∀ b : Σ x y, AddedArrow Q x y,
      @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ b.1 ≠ C

lemma isBalancedActiveComponent_def
    (C : @Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩) :
    IsBalancedActiveComponent Q C =
      ((∃ a : Σ x y, Q x y, @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ a.1 = C) ∧
        ∀ b : Σ x y, AddedArrow Q x y,
          @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ b.1 ≠ C) := rfl

/-- Number `c₀` of active components of `G' = (V, E ∪ E')` requiring zero artificial edges. -/
noncomputable def balancedActiveComponentCount : ℕ :=
  Nat.card { C : @Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩ //
    IsBalancedActiveComponent Q C }

lemma balancedActiveComponentCount_def :
    balancedActiveComponentCount Q =
      Nat.card { C : @Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩ //
        IsBalancedActiveComponent Q C } := rfl

private noncomputable instance instFintypeWCCEulerized :
    Fintype (@Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩) :=
  @Fintype.ofFinite _ (Quotient.finite _)

private noncomputable instance instDecidableHasArt
    (C : @Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩) :
    Decidable (∃ b : Σ x y, AddedArrow Q x y,
      @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ b.1 = C) :=
  Classical.dec _

private noncomputable instance instDecidableIsBalancedActive
    (C : @Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩) :
    Decidable (IsBalancedActiveComponent Q C) :=
  Classical.dec _

/-- **Algorithm 3 (Eulerian Cover Generation)**: splitting the Eulerian circuits of
`G' = (V, E ∪ E')` at artificial edges `E'` (after rotating any circuit with `≥ 1` artificial edge
to terminate at an artificial edge) produces an Eulerian cover `T` of `Q` with
`|T| = c₀ + |E'|`. -/
theorem exists_mctrEulerianCover :
    ∃ T : List (DirectedTrail Q),
      IsEulerianCover Q T ∧
        T.length = balancedActiveComponentCount Q + (addedEdgeList Q).length := by
  classical
  have hcomp_ex : ∀ C : @Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩,
      ∃ (trailsC : List (DirectedTrail Q)),
        (∀ t ∈ trailsC, 0 < t.walk.length) ∧
        (trailsC.flatMap fun t ↦ t.walk.arrows).Nodup ∧
        (∀ a : Σ x y, Q x y,
          (a ∈ trailsC.flatMap fun t ↦ t.walk.arrows) ↔
            @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ a.1 = C) ∧
        trailsC.length =
          (if IsBalancedActiveComponent Q C then 1 else 0) +
            #{b : Σ x y, AddedArrow Q x y |
              @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ b.1 = C} := by
    intro C
    obtain ⟨v₀, p, hp_nodup, hp_cov⟩ := isLocalEulerian_eulerizedArrow Q C
    let w : TauCeti.ArrowWalk (EulerizedArrow Q) v₀.1 v₀.1 :=
      liftCompWalk (EulerizedArrow Q) C p
    have hw_arrows : w.arrows =
        p.arrows.map fun a ↦ ⟨a.1.1, a.2.1.1, a.2.2⟩ :=
      arrows_liftCompWalk (EulerizedArrow Q) C p
    have hw_nodup : w.arrows.Nodup := by
      rw [hw_arrows]
      refine hp_nodup.map ?_
      rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩, e₁⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩, e₂⟩ h
      simp only [Sigma.mk.inj_iff] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    have hw_in_C : ∀ a ∈ w.arrows,
        @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ a.1 = C := by
      intro a ha
      rw [hw_arrows, List.mem_map] at ha
      obtain ⟨b, _, rfl⟩ := ha
      exact b.1.2
    have hw_has_Q : ∀ a : Σ x y, Q x y,
        ⟨a.1, a.2.1, .inl a.2.2⟩ ∈ w.arrows ↔
          @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ a.1 = C :=
      fun a ↦ ⟨fun ha ↦ hw_in_C _ ha, fun hC ↦ by
        rw [hw_arrows, List.mem_map]
        exact ⟨⟨⟨a.1, hC⟩, ⟨a.2.1,
          (TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom (.inl a.2.2)).symm.trans hC⟩,
          .inl a.2.2⟩, hp_cov _, rfl⟩⟩
    have hw_has_art : ∀ b : Σ x y, AddedArrow Q x y,
        ⟨b.1, b.2.1, .inr b.2.2⟩ ∈ w.arrows ↔
          @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ b.1 = C :=
      fun b ↦ ⟨fun ha ↦ hw_in_C _ ha, fun hC ↦ by
        rw [hw_arrows, List.mem_map]
        exact ⟨⟨⟨b.1, hC⟩, ⟨b.2.1,
          (TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom (.inr b.2.2)).symm.trans hC⟩,
          .inr b.2.2⟩, hp_cov _, rfl⟩⟩
    have hcard_art : (w.arrows.filter fun a ↦ a.2.2.isRight).length =
        #{b : Σ x y, AddedArrow Q x y |
          @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ b.1 = C} := by
      have hbij : #{b : Σ x y, AddedArrow Q x y |
          @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ b.1 = C} =
          ((w.arrows.filter fun a ↦ a.2.2.isRight).toFinset).card := by
        refine Finset.card_bij (fun b _ ↦ ⟨b.1, b.2.1, .inr b.2.2⟩)
          (fun b hb ↦ List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨(hw_has_art b).mpr (Finset.mem_filter.mp hb).2, rfl⟩)) ?_ ?_
        · rintro ⟨x₁, y₁, e₁⟩ _ ⟨x₂, y₂, e₂⟩ _ h
          obtain ⟨rfl, rfl, rfl⟩ := Sigma.mk.inj_iff.mp h; rfl
        · rintro ⟨x, y, e | e_art⟩ ha
          · simp at ha
          · exact ⟨⟨x, y, e_art⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (hw_has_art ⟨x, y, e_art⟩).mp
                (List.mem_filter.mp (List.mem_toFinset.mp ha)).1⟩, rfl⟩
      rw [hbij, List.toFinset_card_of_nodup (hw_nodup.filter _)]
    by_cases hart : ∃ a ∈ w.arrows, a.2.2.isRight
    · have hnot_bal_act : ¬ IsBalancedActiveComponent Q C := by
        rintro ⟨_, hno_art⟩
        obtain ⟨⟨x, y, e | e_art⟩, ha, hr⟩ := hart
        · simp at hr
        · exact hno_art ⟨x, y, e_art⟩ (hw_in_C _ ha)
      obtain ⟨x, y, e_art, p₁, p₂, hsplit⟩ := splitWalkAtArt Q w hart
      let w' : TauCeti.ArrowWalk (EulerizedArrow Q) y y :=
        (p₂.comp p₁).cons (.inr e_art)
      let a0 : Σ u v, EulerizedArrow Q u v := ⟨x, y, .inr e_art⟩
      have hw'_arrows : w'.arrows = p₂.arrows ++ p₁.arrows ++ [a0] := by
        simp [w', a0, TauCeti.ArrowWalk.arrows_cons]
      have hw'_perm : w'.arrows.Perm w.arrows := by
        rw [hw'_arrows, hsplit]
        have h1 : (p₂.arrows ++ p₁.arrows ++ [a0]).Perm ([a0] ++ (p₂.arrows ++ p₁.arrows)) :=
          List.perm_append_comm
        have h2 : ([a0] ++ (p₂.arrows ++ p₁.arrows)).Perm (p₁.arrows ++ ([a0] ++ p₂.arrows)) := by
          rw [← List.append_assoc]; exact List.perm_append_comm
        exact h1.trans (by simpa [a0, List.append_assoc] using h2)
      have hw'_nodup : w'.arrows.Nodup := hw'_perm.nodup_iff.mpr hw_nodup
      have hvalid : ValidSplitWalk Q w' :=
        validSplitWalk_cons_inr Q e_art e_art (p₂.comp p₁)
      obtain ⟨hpos_aux, _, hcnt_aux, hend_none⟩ := splitWalkAux_pos_and_count Q w' hvalid
      have hnone : (splitWalkAux Q w').2 = none :=
        hend_none.mpr (Or.inr ⟨a0, by simp [hw'_arrows, a0]⟩)
      have hflat_eq :
          ((splitWalkAux Q w').1.flatMap fun seg ↦ seg.2.2.arrows) = walkOrigArrows Q w' := by
        have h := splitWalkAux_arrows Q w'
        dsimp only [splitAuxArrows] at h
        rw [hnone] at h
        simpa using h
      have horig_nodup : (walkOrigArrows Q w').Nodup := by
        refine hw'_nodup.filterMap ?_
        rintro ⟨x₁, y₁, e₁ | e₁⟩ ⟨x₂, y₂, e₂ | e₂⟩ c h1 h2 <;>
          simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at h1 h2
        obtain ⟨rfl, rfl, rfl⟩ := Sigma.mk.inj_iff.mp (h1.trans h2.symm); rfl
      have hflat_nodup : ((splitWalkAux Q w').1.flatMap fun seg ↦ seg.2.2.arrows).Nodup :=
        hflat_eq ▸ horig_nodup
      let trailsC : List (DirectedTrail Q) :=
        (splitWalkAux Q w').1.attach.map fun ⟨seg, hseg⟩ ↦
          ⟨seg.1, seg.2.1, seg.2.2, (List.nodup_flatMap.mp hflat_nodup).1 seg hseg⟩
      have hflat_trails : (trailsC.flatMap fun t ↦ t.walk.arrows) = walkOrigArrows Q w' := by
        rw [← hflat_eq]
        dsimp only [trailsC]
        have hattach_flat : ∀ (L : List (Σ s t, TauCeti.ArrowWalk Q s t))
            (hL : ∀ seg ∈ L, seg.2.2.arrows.Nodup),
            ((L.attach.map fun ⟨seg, hseg⟩ ↦
              (⟨seg.1, seg.2.1, seg.2.2, hL seg hseg⟩ : DirectedTrail Q)).flatMap
              fun t ↦ t.walk.arrows) = L.flatMap fun seg ↦ seg.2.2.arrows := by
          intro L hL
          induction L with
          | nil => simp
          | cons seg L ih =>
            simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
              List.flatMap_cons]
            exact congrArg (seg.2.2.arrows ++ ·)
              (ih fun s hs ↦ hL s (List.mem_cons_of_mem _ hs))
        exact hattach_flat _ (List.nodup_flatMap.mp hflat_nodup).1
      refine ⟨trailsC, ?_, hflat_trails ▸ horig_nodup, ?_, ?_⟩
      · intro t ht
        obtain ⟨⟨seg, hseg⟩, _, rfl⟩ := List.mem_map.mp ht
        rw [← TauCeti.ArrowWalk.length_arrows]
        exact hpos_aux seg hseg
      · intro a
        rw [hflat_trails, walkOrigArrows, List.mem_filterMap, ← hw_has_Q a, ← hw'_perm.mem_iff]
        refine ⟨?_, fun ha ↦ ⟨⟨a.1, a.2.1, .inl a.2.2⟩, ha, rfl⟩⟩
        rintro ⟨⟨x₁, y₁, e₁ | e₁⟩, ha, h⟩
        · simp only [Option.some.injEq] at h; subst h; exact ha
        · simp at h
      · simp only [hnot_bal_act, ↓reduceIte, zero_add, ← hcard_art]
        dsimp only [trailsC]
        rw [List.length_map, List.length_attach, hcnt_aux, (hw'_perm.filter _).length_eq]
    · push Not at hart
      have hleft_all : ∀ a ∈ w.arrows, a.2.2.isLeft := fun a ha ↦ by
        have hnr := hart a ha
        cases hae : a.2.2 <;> simp [hae] at hnr ⊢
      have hno_art_C : ∀ b : Σ x y, AddedArrow Q x y,
          @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ b.1 ≠ C := fun b hC ↦ by
        have hnr := hart _ ((hw_has_art b).mpr hC)
        simp at hnr
      have hcard_art_zero :
          #{b : Σ x y, AddedArrow Q x y |
            @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ b.1 = C} = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b _ ↦ hno_art_C b)
      by_cases hemp : w.arrows = []
      · have hno_Q_C : ¬ ∃ a : Σ x y, Q x y,
            @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ a.1 = C := by
          rintro ⟨a, hC⟩
          have hmem := (hw_has_Q a).mpr hC
          rw [hemp] at hmem; simp at hmem
        have hnot_bal_act : ¬ IsBalancedActiveComponent Q C := fun h ↦ hno_Q_C h.1
        refine ⟨[], by simp, by simp, fun a ↦ ?_, by simp [hnot_bal_act, hcard_art_zero]⟩
        simp only [List.flatMap_nil, List.not_mem_nil, false_iff]
        exact fun hC ↦ hno_Q_C ⟨a, hC⟩
      · obtain ⟨wQ, hwQ⟩ := liftOrigWalk Q w hleft_all
        have hwQ_nodup : wQ.arrows.Nodup :=
          List.Nodup.of_map (fun a ↦ (⟨a.1, a.2.1, .inl a.2.2⟩ : Σ x y, EulerizedArrow Q x y))
            (hwQ ▸ hw_nodup)
        have hwQ_pos : 0 < wQ.arrows.length := by
          have hl := congrArg List.length hwQ
          rw [List.length_map] at hl
          have hne : 0 < w.arrows.length := List.length_pos_of_ne_nil hemp
          omega
        obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil wQ.arrows (List.ne_nil_of_length_pos hwQ_pos)
        have hbal_act : IsBalancedActiveComponent Q C :=
          ⟨⟨a₀, hw_in_C _ (hwQ ▸ List.mem_map_of_mem ha₀)⟩, hno_art_C⟩
        let t₀ : DirectedTrail Q := ⟨v₀.1, v₀.1, wQ, hwQ_nodup⟩
        refine ⟨[t₀], ?_, by simpa [t₀] using hwQ_nodup, ?_, by simp [hbal_act, hcard_art_zero]⟩
        · intro t ht
          rw [List.mem_singleton] at ht; subst ht
          rw [← TauCeti.ArrowWalk.length_arrows]; exact hwQ_pos
        · intro a
          simp only [t₀, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hw_has_Q a, ← hwQ,
            List.mem_map]
          refine ⟨fun ha ↦ ⟨a, ha, rfl⟩, ?_⟩
          rcases a with ⟨x₁, y₁, e₁⟩
          rintro ⟨⟨x₂, y₂, e₂⟩, hb, h⟩
          obtain ⟨rfl, rfl, rfl⟩ := Sigma.mk.inj_iff.mp h
          exact hb
  choose trailsOf htrails_pos htrails_nodup htrails_cov htrails_len using hcomp_ex
  let comps : List (@Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩) :=
    (Finset.univ : Finset (@Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩)).toList
  have hcomps_nodup : comps.Nodup := Finset.nodup_toList _
  let T : List (DirectedTrail Q) := comps.flatMap trailsOf
  have hflat_assoc : ∀ (L : List (@Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩)),
      ((L.flatMap trailsOf).flatMap fun t ↦ t.walk.arrows) =
        L.flatMap fun C ↦ (trailsOf C).flatMap fun t ↦ t.walk.arrows := by
    intro L
    induction L with
    | nil => simp
    | cons C L ih => simp [List.flatMap_append, ih]
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨C, _, htC⟩ := List.mem_flatMap.mp ht
    exact htrails_pos C t htC
  · dsimp only [T]
    rw [hflat_assoc]
    refine List.nodup_flatMap.mpr ⟨fun C _ ↦ htrails_nodup C, hcomps_nodup.imp ?_⟩
    intro C₁ C₂ hne a ha₁ ha₂
    exact hne (((htrails_cov C₁ a).mp ha₁).symm.trans ((htrails_cov C₂ a).mp ha₂))
  · intro a
    dsimp only [T]
    rw [hflat_assoc, List.mem_flatMap]
    exact ⟨@Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ a.1,
      Finset.mem_toList.mpr (Finset.mem_univ _), (htrails_cov _ a).mpr rfl⟩
  · dsimp only [T]
    rw [List.length_flatMap]
    simp_rw [htrails_len]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    change ∑ C : @Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩,
      ((if IsBalancedActiveComponent Q C then 1 else 0) +
        #{b : Σ x y, AddedArrow Q x y |
          @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ b.1 = C}) = _
    rw [Finset.sum_add_distrib]
    have hsum_bal : (∑ C : @Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩,
        if IsBalancedActiveComponent Q C then 1 else 0) = balancedActiveComponentCount Q := by
      simp [balancedActiveComponentCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsum_art : (∑ C : @Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩,
        #{b : Σ x y, AddedArrow Q x y |
          @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ b.1 = C}) =
        (addedEdgeList Q).length := by
      simp_rw [Finset.card_eq_sum_ones]
      rw [Finset.sum_fiberwise Finset.univ
        (fun b : Σ x y, AddedArrow Q x y ↦
          @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩ b.1)
        (fun _ ↦ (1 : ℕ))]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      refine (Fintype.card_congr ?_).trans (Fintype.card_fin _)
      exact
        { toFun := fun a ↦ a.2.2.1
          invFun := fun i ↦ ⟨(addedEdgeList Q)[i].1, (addedEdgeList Q)[i].2, ⟨i, rfl⟩⟩
          left_inv := fun ⟨u, v, ⟨i, hi⟩⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi; rfl
          right_inv := fun _ ↦ rfl }
    rw [hsum_bal, hsum_art]

/-- **Algorithms 2–3 + Walk Spelling**: for `1 ≤ k` and any `k`-mer multiset `M`, spelling out
the Eulerian cover of `dBG(M)` produced by `exists_mctrEulerianCover` yields a word multiset `W`
with `puff(W) = M`, `|W| = c₀ + |E'|`, and every word of length `≥ k`. -/
theorem exists_mctrWords {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (M : Multiset (DeBruijnVertex α k)) :
    ∃ W : Multiset (List α),
      puffMultiset k W = M ∧
        W.card = balancedActiveComponentCount (DBGArrow M) +
          (addedEdgeList (DBGArrow M)).length ∧
        ∀ w ∈ W, k ≤ w.length := by
  obtain ⟨T, hT, hlen⟩ := exists_mctrEulerianCover (DBGArrow M)
  obtain ⟨hpuff, hcard, hge⟩ := puffMultiset_spellEulerianCover hk hT
  exact ⟨_, hpuff, hcard.trans hlen, hge⟩

end MCTRCover

end Papers.arxiv_2510_22404
