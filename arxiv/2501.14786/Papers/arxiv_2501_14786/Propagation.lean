module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zzyv Zzyzek, "Punch Out Model Synthesis: A
   Stochastic Algorithm for Constraint Based Tiling Generation", arXiv:2501.14786,
   https://arxiv.org/abs/2501.14786. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2501_14786.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Constraint Propagation, Confluence, WFC, and Breakout Model Synthesis (BMS)

This module formalizes constraint propagation (`main.tex:207-218,
525-528`), Wave Function Collapse (`main.tex:312-316`, Table 1), infallible models
(`main.tex:400-405`), and Appendix A Algorithm 3: Breakout Model Synthesis (`alg:bms`,
`main.tex:1241-1277`).

## Main definitions

* `Papers.arxiv_2501_14786.propagateStep`, `propagate`: synchronous support-filtering constraint
  propagation iterated to its exact finite-lattice fixpoint.
* `Papers.arxiv_2501_14786.AsyncRemoveStep`: asynchronous single-tile removal relation modeling
  arbitrary propagation schedules (AC3/AC4).
* `Papers.arxiv_2501_14786.WfcStep`, `IsInfallible`: one-shot Wave Function Collapse transitions
  and Merrell's infallible model property.
* `Papers.arxiv_2501_14786.BmsState`, `bmsInit`, `softenRevert`, `BmsStep`: Algorithm 3
  (Breakout Model Synthesis) with region softening.

## Main results

* `propagate_isGreatest_arcConsistent`: `propagate C bc pinned S` is the unique greatest
  pinned-arc-consistent domain state `≤ S`.
* `asyncRemove_confluent`: every asynchronous removal sequence terminating in a
  pinned-arc-consistent state yields `propagate C bc pinned S` (order independence of AC3/AC4).
* `propagate_sound`: constraint propagation preserves every compatible valid CBTG realization.
* `wfc_soundness`, `wfc_ergodic`, `wfc_not_contradiction_resilient`,
  `infallible_wfc_reaches_resolved`: Table 1 properties of WFC and infallible models.
* `bms_soften_noncontradictory`: reverting any region `R` back to the initial AC snapshot `P` and
  re-propagating in Algorithm 3 (`main.tex:1265-1268`) is guaranteed never to contradict.
* `bms_soundness`, `bms_ergodic_from_initial`, `bms_contradiction_resilient`: soundness,
  ergodicity, and contradiction resilience of Breakout Model Synthesis (`alg:bms`, Table 1).
-/

public section

namespace Papers.arxiv_2501_14786

/-! ### Constraint propagation fixpoint and lattice optimality -/

/-- Total number of tile options remaining across all cells of a domain state. -/
def totalDomainSize {N : GridDims} {Tile : Type*} (S : DomainState N Tile) : ℕ :=
  ∑ c : Cell N, (S c).card

/-- `totalDomainSize S` is bounded by `Fintype.card (Cell N) * Fintype.card Tile`. -/
theorem totalDomainSize_le_card {N : GridDims} {Tile : Type*} [Fintype Tile]
    (S : DomainState N Tile) :
    totalDomainSize S ≤ Fintype.card (Cell N) * Fintype.card Tile := by
  unfold totalDomainSize
  calc
    ∑ c : Cell N, (S c).card ≤ ∑ _c : Cell N, Fintype.card Tile :=
      Finset.sum_le_sum fun c _ ↦ Finset.card_le_univ (S c)
    _ = Fintype.card (Cell N) * Fintype.card Tile := by
      simp [Finset.sum_const, Finset.card_univ]

/-- Strict decrease in a domain state strictly decreases `totalDomainSize`. -/
theorem totalDomainSize_lt_of_lt {N : GridDims} {Tile : Type*} {S₁ S₂ : DomainState N Tile}
    (hle : S₁ ≤ S₂) (hne : S₁ ≠ S₂) :
    totalDomainSize S₁ < totalDomainSize S₂ := by
  have hex : ∃ c : Cell N, S₁ c ⊂ S₂ c := by
    by_contra hall
    push Not at hall
    apply hne
    funext c
    exact le_antisymm (hle c) (by
      by_contra hnot
      exact hall c ⟨hle c, hnot⟩)
  obtain ⟨c₀, hc₀⟩ := hex
  exact Finset.sum_lt_sum (fun c _ ↦ Finset.card_le_card (hle c))
    ⟨c₀, Finset.mem_univ c₀, Finset.card_lt_card hc₀⟩

/-- One synchronous step of constraint propagation (`main.tex:211-215, 525-528`): remove all
unsupported tiles from every unpinned cell, leaving pinned cells unchanged. -/
def propagateStep {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    (S : DomainState N Tile) : DomainState N Tile :=
  fun c ↦ if c ∈ pinned then S c else (S c).filter (fun t ↦ IsSupported C bc S c t)

/-- Membership in `propagateStep C bc pinned S c`. -/
theorem mem_propagateStep_iff {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    (S : DomainState N Tile) (c : Cell N) (t : Tile) :
    t ∈ propagateStep C bc pinned S c ↔
      t ∈ S c ∧ (c ∈ pinned ∨ IsSupported C bc S c t) := by
  unfold propagateStep
  by_cases hc : c ∈ pinned
  · simp [hc]
  · simp [hc, Finset.mem_filter]

/-- `propagateStep` is deflationary (`propagateStep S ≤ S`). -/
theorem propagateStep_le {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    (S : DomainState N Tile) :
    propagateStep C bc pinned S ≤ S := by
  intro c t ht
  exact ((mem_propagateStep_iff C bc pinned S c t).mp ht).1

/-- `propagateStep` is monotone in the domain state. -/
theorem propagateStep_mono {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    {S₁ S₂ : DomainState N Tile} (hS : S₁ ≤ S₂) :
    propagateStep C bc pinned S₁ ≤ propagateStep C bc pinned S₂ := by
  intro c t ht
  rw [mem_propagateStep_iff] at ht ⊢
  refine ⟨hS c ht.1, ht.2.imp id fun hSup ↦ hSup.mono hS⟩

/-- Fixed points of `propagateStep` are precisely pinned-arc-consistent states. -/
theorem propagateStep_eq_self_iff {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    (S : DomainState N Tile) :
    propagateStep C bc pinned S = S ↔ IsPinnedArcConsistent C bc pinned S := by
  rw [isPinnedArcConsistent_iff]
  constructor
  · intro heq c hc t ht
    have hmem : t ∈ propagateStep C bc pinned S c := heq.symm ▸ ht
    rcases ((mem_propagateStep_iff C bc pinned S c t).mp hmem).2 with hpin | hSup
    · exact absurd hpin hc
    · exact hSup
  · intro hAC
    funext c
    apply Finset.ext
    intro t
    rw [mem_propagateStep_iff]
    constructor
    · exact And.left
    · intro ht
      refine ⟨ht, ?_⟩
      by_cases hc : c ∈ pinned
      · exact Or.inl hc
      · exact Or.inr (hAC c hc t ht)

private theorem iterate_le_of_deflationary {α : Type*} [PartialOrder α] {f : α → α}
    (hdefl : ∀ x, f x ≤ x) (n : ℕ) (x : α) : f^[n] x ≤ x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hdefl _).trans ih

private theorem iterate_mono_of_mono {α : Type*} [PartialOrder α] {f : α → α}
    (hmono : Monotone f) (n : ℕ) : Monotone (f^[n]) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
      intro x y hxy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono (ih hxy)

private theorem iterate_fixed_of_size_bound {N : GridDims} {Tile : Type*}
    {f : DomainState N Tile → DomainState N Tile}
    (hdefl : ∀ S, f S ≤ S) :
    ∀ k : ℕ, ∀ S : DomainState N Tile, totalDomainSize S ≤ k →
      f (f^[k] S) = f^[k] S := by
  intro k
  induction k with
  | zero =>
      intro S h0
      have hle := hdefl S
      by_contra hne
      have hlt := totalDomainSize_lt_of_lt hle hne
      omega
  | succ k ih =>
      intro S hle
      by_cases hfix : f S = S
      · have hit : ∀ m, f^[m] S = S := fun m ↦ Function.iterate_fixed hfix m
        rw [hit (k + 1), hfix]
      · have hlt : totalDomainSize (f S) < totalDomainSize S :=
          totalDomainSize_lt_of_lt (hdefl S) hfix
        rw [Function.iterate_succ_apply]
        exact ih (f S) (by omega)

/-- Full constraint propagation (`main.tex:214-215`): iterates `propagateStep` for
`|Cell N| * |Tile|` rounds, guaranteed to reach the greatest pinned-arc-consistent fixpoint. -/
def propagate {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    (S : DomainState N Tile) : DomainState N Tile :=
  (propagateStep C bc pinned)^[Fintype.card (Cell N) * Fintype.card Tile] S

/-- Constraint propagation never adds tiles (`propagate S ≤ S`). -/
theorem propagate_le {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    (S : DomainState N Tile) :
    propagate C bc pinned S ≤ S :=
  iterate_le_of_deflationary (propagateStep_le C bc pinned) _ S

/-- Constraint propagation is monotone in the input domain state. -/
theorem propagate_mono {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    {S₁ S₂ : DomainState N Tile} (hS : S₁ ≤ S₂) :
    propagate C bc pinned S₁ ≤ propagate C bc pinned S₂ :=
  iterate_mono_of_mono (fun _ _ h ↦ propagateStep_mono C bc pinned h) _ hS

/-- Constraint propagation always terminates in a pinned-arc-consistent state. -/
theorem propagate_isPinnedArcConsistent {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    (S : DomainState N Tile) :
    IsPinnedArcConsistent C bc pinned (propagate C bc pinned S) := by
  rw [← propagateStep_eq_self_iff]
  exact iterate_fixed_of_size_bound (propagateStep_le C bc pinned) _ S
    (totalDomainSize_le_card S)

/-- With no pinned cells, `propagate` produces an arc-consistent state. -/
theorem propagate_isArcConsistent {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (S : DomainState N Tile) :
    IsArcConsistent C bc (propagate C bc ∅ S) :=
  (isPinnedArcConsistent_empty_iff C bc _).mp (propagate_isPinnedArcConsistent C bc ∅ S)

/-- Any pinned-arc-consistent state is fixed by `propagate`. -/
theorem propagate_eq_self_of_isPinnedArcConsistent {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {S : DomainState N Tile} (hAC : IsPinnedArcConsistent C bc pinned S) :
    propagate C bc pinned S = S :=
  Function.iterate_fixed ((propagateStep_eq_self_iff C bc pinned S).mpr hAC) _

/-- `propagate` is idempotent. -/
theorem propagate_idempotent {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    (S : DomainState N Tile) :
    propagate C bc pinned (propagate C bc pinned S) = propagate C bc pinned S :=
  propagate_eq_self_of_isPinnedArcConsistent (propagate_isPinnedArcConsistent C bc pinned S)

/-- **Greatest pinned-arc-consistent sub-state theorem**: `propagate C bc pinned S` dominates every
pinned-arc-consistent state `T ≤ S`. -/
theorem propagate_isGreatest_arcConsistent {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {S T : DomainState N Tile} (hle : T ≤ S) (hAC : IsPinnedArcConsistent C bc pinned T) :
    T ≤ propagate C bc pinned S := by
  have hfix := propagate_eq_self_of_isPinnedArcConsistent hAC
  rw [← hfix]
  exact propagate_mono C bc pinned hle

/-- **Soundness of constraint propagation**: every valid CBTG realization compatible with `S`
remains compatible after constraint propagation. -/
theorem propagate_sound {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {S : DomainState N Tile} {σ : Cell N → Tile}
    (hVal : IsValidRealization C bc σ) (hComp : RealizationCompatible S σ) :
    RealizationCompatible (propagate C bc pinned S) σ := by
  rw [realizationCompatible_iff] at hComp ⊢
  have hle : singletonState σ ≤ S := fun c t ht ↦ by
    rw [mem_singletonState_iff] at ht
    subst ht
    exact hComp c
  have hAC : IsPinnedArcConsistent C bc pinned (singletonState σ) :=
    ((isPinnedArcConsistent_empty_iff C bc _).mpr
      (isArcConsistent_of_isResolved (isResolved_singletonState hVal))).mono_pinned
      (Finset.empty_subset pinned)
  have hsub := propagate_isGreatest_arcConsistent hle hAC
  intro c
  exact hsub c (Finset.mem_singleton_self (σ c))

/-- If constraint propagation yields a contradiction, no compatible valid realization exists. -/
theorem not_exists_realization_of_propagate_contradictory {N : GridDims} {Tile : Type*}
    [Fintype Tile] {C : TileConstraint Tile} {bc : BoundaryCond Tile}
    {pinned : Finset (Cell N)} {S : DomainState N Tile}
    (hContra : IsContradictory (propagate C bc pinned S)) :
    ¬ ∃ σ : Cell N → Tile, IsValidRealization C bc σ ∧ RealizationCompatible S σ := by
  rintro ⟨σ, hVal, hComp⟩
  obtain ⟨c, hc⟩ := isContradictory_iff.mp hContra
  have hmem := (realizationCompatible_iff.mp (propagate_sound (pinned := pinned) hVal hComp)) c
  rw [hc] at hmem
  exact Finset.notMem_empty (σ c) hmem

/-- Existence of a compatible valid realization guarantees non-contradictory propagation. -/
theorem not_isContradictory_propagate_of_realization {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {S : DomainState N Tile} {σ : Cell N → Tile}
    (hVal : IsValidRealization C bc σ) (hComp : RealizationCompatible S σ) :
    ¬ IsContradictory (propagate C bc pinned S) := fun hContra ↦
  not_exists_realization_of_propagate_contradictory hContra ⟨σ, hVal, hComp⟩

/-! ### Asynchronous single-tile propagation and confluence (AC3 / AC4) -/

/-- One asynchronous removal of a single unsupported tile at an unpinned cell
(`main.tex:211-215`), abstracting arbitrary queue orders in AC3 and AC4. -/
def AsyncRemoveStep {N : GridDims} {Tile : Type*} [DecidableEq Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    (S S' : DomainState N Tile) : Prop :=
  ∃ (c : Cell N) (t : Tile),
    c ∉ pinned ∧ t ∈ S c ∧ ¬ IsSupported C bc S c t ∧
    S' = Function.update S c ((S c).erase t)

/-- Each asynchronous removal step is deflationary. -/
theorem asyncRemoveStep_le {N : GridDims} {Tile : Type*} [DecidableEq Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {S S' : DomainState N Tile} (h : AsyncRemoveStep C bc pinned S S') : S' ≤ S := by
  rcases h with ⟨c, t, _, _, _, rfl⟩
  intro x u hu
  by_cases hx : x = c
  · subst hx
    rw [Function.update_self] at hu
    exact Finset.erase_subset t (S x) hu
  · rw [Function.update_of_ne hx] at hu
    exact hu

/-- Each asynchronous removal step strictly reduces `totalDomainSize`. -/
theorem totalDomainSize_lt_of_asyncRemoveStep {N : GridDims} {Tile : Type*} [DecidableEq Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {S S' : DomainState N Tile} (h : AsyncRemoveStep C bc pinned S S') :
    totalDomainSize S' < totalDomainSize S := by
  have hle := asyncRemoveStep_le h
  rcases h with ⟨c, t, _, ht, _, rfl⟩
  refine totalDomainSize_lt_of_lt hle fun heq ↦ ?_
  have hmem : t ∈ Function.update S c ((S c).erase t) c := heq.symm ▸ ht
  rw [Function.update_self] at hmem
  exact (Finset.notMem_erase t (S c)) hmem

/-- Asynchronous removal never removes any tile belonging to a pinned-arc-consistent sub-state. -/
theorem asyncRemoveStep_preserves_ge_arcConsistent {N : GridDims} {Tile : Type*} [DecidableEq Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {S S' T : DomainState N Tile} (hstep : AsyncRemoveStep C bc pinned S S')
    (hle : T ≤ S) (hAC : IsPinnedArcConsistent C bc pinned T) :
    T ≤ S' := by
  rcases hstep with ⟨c, t, hc, _, hnsup, rfl⟩
  intro x u hu
  by_cases hx : x = c
  · subst hx
    rw [Function.update_self, Finset.mem_erase]
    refine ⟨?_, hle x hu⟩
    rintro rfl
    exact hnsup (((isPinnedArcConsistent_iff.mp hAC) x hc u hu).mono hle)
  · rw [Function.update_of_ne hx]
    exact hle x hu

private theorem asyncRemove_le {N : GridDims} {Tile : Type*} [DecidableEq Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {S S' : DomainState N Tile}
    (hsteps : Relation.ReflTransGen (AsyncRemoveStep C bc pinned) S S') :
    S' ≤ S := by
  induction hsteps with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (asyncRemoveStep_le hstep).trans ih

private theorem asyncRemove_ge_arcConsistent {N : GridDims} {Tile : Type*} [DecidableEq Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {S S' T : DomainState N Tile}
    (hsteps : Relation.ReflTransGen (AsyncRemoveStep C bc pinned) S S')
    (hle : T ≤ S) (hAC : IsPinnedArcConsistent C bc pinned T) :
    T ≤ S' := by
  induction hsteps with
  | refl => exact hle
  | tail _ hstep ih => exact asyncRemoveStep_preserves_ge_arcConsistent hstep ih hAC

/-- **Confluence / Order independence of constraint propagation**: any finite sequence of
asynchronous single-tile removals from `S` that reaches a pinned-arc-consistent state `S'`
necessarily converges to `propagate C bc pinned S`. -/
theorem asyncRemove_confluent {N : GridDims} {Tile : Type*} [Fintype Tile] [DecidableEq Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {S S' : DomainState N Tile}
    (hsteps : Relation.ReflTransGen (AsyncRemoveStep C bc pinned) S S')
    (hAC : IsPinnedArcConsistent C bc pinned S') :
    S' = propagate C bc pinned S := by
  have hle : S' ≤ S := asyncRemove_le hsteps
  have hge : propagate C bc pinned S ≤ S' :=
    asyncRemove_ge_arcConsistent hsteps (propagate_le C bc pinned S)
      (propagate_isPinnedArcConsistent C bc pinned S)
  exact le_antisymm (propagate_isGreatest_arcConsistent hle hAC) hge

/-! ### Single-cell resolution, Wave Function Collapse (WFC), and infallible models -/

/-- Resolve cell `c` to the single tile `t` (`main.tex:657, 1262`). -/
@[expose] def resolveCell {N : GridDims} {Tile : Type*} (S : DomainState N Tile)
    (c : Cell N) (t : Tile) : DomainState N Tile :=
  Function.update S c {t}

/-- Evaluating `resolveCell S c t` at the resolved cell `c` yields `{t}`. -/
theorem resolveCell_self {N : GridDims} {Tile : Type*} (S : DomainState N Tile)
    (c : Cell N) (t : Tile) : resolveCell S c t c = {t} := by
  simp [resolveCell]

/-- Evaluating `resolveCell S c t` at any cell `x ≠ c` leaves `S x` unchanged. -/
theorem resolveCell_of_ne {N : GridDims} {Tile : Type*} (S : DomainState N Tile)
    (c : Cell N) (t : Tile) {x : Cell N} (hx : x ≠ c) : resolveCell S c t x = S x := by
  simp [resolveCell, hx]

/-- Resolving a cell to a tile already in its domain is deflationary. -/
theorem resolveCell_le {N : GridDims} {Tile : Type*} {S : DomainState N Tile}
    {c : Cell N} {t : Tile} (ht : t ∈ S c) :
    resolveCell S c t ≤ S := by
  intro x u hu
  by_cases hx : x = c
  · subst hx
    rw [resolveCell, Function.update_self, Finset.mem_singleton] at hu
    subst hu
    exact ht
  · rw [resolveCell, Function.update_of_ne hx] at hu
    exact hu

/-- One step of Wave Function Collapse (`main.tex:312-316`, Table 1): from a non-contradictory
state `S`, pick an unresolved cell `c` (`S c ≠ {t}`) and a tile `t ∈ S c`, resolve `c` to `{t}`,
and propagate constraints to arc consistency. -/
def WfcStep {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile)
    (S S' : DomainState N Tile) : Prop :=
  ¬ IsContradictory S ∧
  ∃ (c : Cell N) (t : Tile),
    t ∈ S c ∧ S c ≠ {t} ∧ S' = propagate C bc ∅ (resolveCell S c t)

/-- Semantic characterization of `WfcStep`. -/
theorem wfcStep_iff {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S S' : DomainState N Tile} :
    WfcStep C bc S S' ↔
      ¬ IsContradictory S ∧
      ∃ (c : Cell N) (t : Tile),
        t ∈ S c ∧ S c ≠ {t} ∧ S' = propagate C bc ∅ (resolveCell S c t) :=
  Iff.rfl

/-- Each WFC step strictly decreases `totalDomainSize`. -/
theorem totalDomainSize_lt_of_wfcStep {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S S' : DomainState N Tile}
    (h : WfcStep C bc S S') :
    totalDomainSize S' < totalDomainSize S := by
  rcases h with ⟨_, c, t, ht, hne, rfl⟩
  have hle₁ : resolveCell S c t ≤ S := resolveCell_le ht
  have hle₂ : propagate C bc ∅ (resolveCell S c t) ≤ resolveCell S c t :=
    propagate_le C bc ∅ _
  have hne' : resolveCell S c t ≠ S := by
    intro heq
    apply hne
    have hc := congrFun heq c
    rw [resolveCell, Function.update_self] at hc
    exact hc.symm
  exact lt_of_le_of_lt (Finset.sum_le_sum fun x _ ↦ Finset.card_le_card (hle₂ x))
    (totalDomainSize_lt_of_lt hle₁ hne')

private theorem wfc_le {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S₀ S : DomainState N Tile}
    (hsteps : Relation.ReflTransGen (WfcStep C bc) S₀ S) :
    S ≤ S₀ := by
  induction hsteps with
  | refl => exact le_rfl
  | tail _ hstep ih =>
      rcases hstep with ⟨_, c, t, ht, _, rfl⟩
      exact ((propagate_le C bc ∅ _).trans (resolveCell_le ht)).trans ih

private theorem wfc_preserves_isArcConsistent {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S₀ S : DomainState N Tile}
    (hAC₀ : IsArcConsistent C bc S₀)
    (hsteps : Relation.ReflTransGen (WfcStep C bc) S₀ S) :
    IsArcConsistent C bc S := by
  induction hsteps with
  | refl => exact hAC₀
  | tail _ hstep _ =>
      rcases hstep with ⟨_, c, t, _, _, rfl⟩
      exact propagate_isArcConsistent C bc _

/-- **WFC soundness**: any non-contradictory arc-consistent state reached by WFC in which every
cell holds a single tile is a valid CBTG realization compatible with the initial state. -/
theorem wfc_soundness {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S₀ S : DomainState N Tile}
    (hAC₀ : IsArcConsistent C bc S₀)
    (hsteps : Relation.ReflTransGen (WfcStep C bc) S₀ S)
    (hSingle : ∀ c : Cell N, ∃ t : Tile, S c = {t}) :
    ∃ σ : Cell N → Tile, IsValidRealization C bc σ ∧ S = singletonState σ ∧
      RealizationCompatible S₀ σ := by
  have hle : S ≤ S₀ := wfc_le hsteps
  have hAC : IsArcConsistent C bc S := wfc_preserves_isArcConsistent hAC₀ hsteps
  have hRes : IsResolved C bc S := isResolved_iff.mpr fun c ↦ by
    obtain ⟨t, ht⟩ := hSingle c
    exact isResolvedCell_iff.mpr
      ⟨t, ht, (isArcConsistent_iff.mp hAC) c t (ht ▸ Finset.mem_singleton_self t)⟩
  obtain ⟨σ, hVal, hEq⟩ := (isResolved_iff_exists_validRealization C bc S).mp hRes
  refine ⟨σ, hVal, hEq, realizationCompatible_iff.mpr fun c ↦ ?_⟩
  exact hle c (hEq ▸ Finset.mem_singleton_self (σ c))

/-- **WFC ergodicity** (Table 1, `main.tex:362, 373-376`): from any initial state `S₀` compatible
with a valid realization `σ`, WFC can reach `singletonState σ` in finitely many steps. -/
theorem wfc_ergodic {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile}
    {S₀ : DomainState N Tile} {σ : Cell N → Tile}
    (hVal : IsValidRealization C bc σ) (hComp : RealizationCompatible S₀ σ) :
    Relation.ReflTransGen (WfcStep C bc) (propagate C bc ∅ S₀) (singletonState σ) := by
  suffices h : ∀ k : ℕ, ∀ S : DomainState N Tile,
      RealizationCompatible S σ → IsArcConsistent C bc S → totalDomainSize S ≤ k →
      Relation.ReflTransGen (WfcStep C bc) S (singletonState σ) by
    exact h _ (propagate C bc ∅ S₀) (propagate_sound hVal hComp)
      (propagate_isArcConsistent C bc S₀) le_rfl
  intro k
  induction k with
  | zero =>
      intro S hCompS _ h0
      have hCompS' := realizationCompatible_iff.mp hCompS
      have hpos : ∀ c : Cell N, (S c).card = 0 := fun c ↦ by
        have hle : (S c).card ≤ ∑ x : Cell N, (S x).card :=
          Finset.single_le_sum (f := fun x ↦ (S x).card) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ c)
        change ∑ x : Cell N, (S x).card ≤ 0 at h0
        omega
      have hEq : S = singletonState σ := by
        funext c
        exfalso
        have hcard := Finset.card_pos.mpr ⟨σ c, hCompS' c⟩
        have hz := hpos c
        omega
      rw [hEq]
  | succ k ih =>
      intro S hCompS hACS hle
      have hCompS' := realizationCompatible_iff.mp hCompS
      by_cases hAll : ∀ c : Cell N, S c = {σ c}
      · have hEq : S = singletonState σ := funext hAll
        rw [hEq]
      · push Not at hAll
        obtain ⟨c, hc⟩ := hAll
        have hNotContra : ¬ IsContradictory S := by
          intro hC
          obtain ⟨x, hx⟩ := isContradictory_iff.mp hC
          have hmem := hCompS' x
          rw [hx] at hmem
          exact Finset.notMem_empty _ hmem
        let S₁ := propagate C bc ∅ (resolveCell S c (σ c))
        have hstep : WfcStep C bc S S₁ := ⟨hNotContra, c, σ c, hCompS' c, hc, rfl⟩
        have hComp₁ : RealizationCompatible S₁ σ := by
          refine propagate_sound hVal (realizationCompatible_iff.mpr fun x ↦ ?_)
          by_cases hx : x = c
          · subst hx; simp [resolveCell]
          · simp [resolveCell, hx, hCompS' x]
        have hlt := totalDomainSize_lt_of_wfcStep hstep
        exact Relation.ReflTransGen.head hstep
          (ih S₁ hComp₁ (propagate_isArcConsistent C bc _) (by omega))

/-- Merrell's *infallible* model property (`main.tex:400-405`): no WFC execution starting from the
initial arc-consistent state can ever encounter a contradiction. -/
def IsInfallible {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (N : GridDims) : Prop :=
  ∀ S : DomainState N Tile,
    Relation.ReflTransGen (WfcStep C bc) (propagate C bc ∅ (indeterminateState N Tile)) S →
    ¬ IsContradictory S

/-- Semantic characterization of `IsInfallible`. -/
theorem isInfallible_iff {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {N : GridDims} :
    IsInfallible C bc N ↔
      ∀ S : DomainState N Tile,
        Relation.ReflTransGen (WfcStep C bc) (propagate C bc ∅ (indeterminateState N Tile)) S →
        ¬ IsContradictory S :=
  Iff.rfl

/-- **Infallible models always resolve under one-shot WFC** (`main.tex:400-402`): if a model is
infallible, then from any reachable state `S`, greedy WFC steps reach a valid CBTG realization
without backtracking. -/
theorem infallible_wfc_reaches_resolved {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile}
    (hInf : IsInfallible C bc N) :
    ∃ S : DomainState N Tile,
      Relation.ReflTransGen (WfcStep C bc) (propagate C bc ∅ (indeterminateState N Tile)) S ∧
      IsResolved C bc S := by
  suffices h : ∀ k : ℕ, ∀ S : DomainState N Tile,
      Relation.ReflTransGen (WfcStep C bc) (propagate C bc ∅ (indeterminateState N Tile)) S →
      IsArcConsistent C bc S → totalDomainSize S ≤ k →
      ∃ S' : DomainState N Tile,
        Relation.ReflTransGen (WfcStep C bc) S S' ∧ IsResolved C bc S' by
    exact h _ _ Relation.ReflTransGen.refl (propagate_isArcConsistent C bc _) le_rfl
  intro k
  induction k with
  | zero =>
      intro S hreach hACS h0
      have hNotContra := hInf S hreach
      refine ⟨S, Relation.ReflTransGen.refl, isResolved_iff.mpr fun c ↦ ?_⟩
      exfalso
      have hne : (S c).Nonempty := not_isContradictory_iff.mp hNotContra c
      have hcard := Finset.card_pos.mpr hne
      have hle : (S c).card ≤ totalDomainSize S :=
        Finset.single_le_sum (f := fun x ↦ (S x).card) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ c)
      omega
  | succ k ih =>
      intro S hreach hACS hle
      have hNotContra := hInf S hreach
      by_cases hDone : ∀ c : Cell N, ∃ t : Tile, S c = {t}
      · refine ⟨S, Relation.ReflTransGen.refl, isResolved_iff.mpr fun c ↦ ?_⟩
        obtain ⟨t, ht⟩ := hDone c
        exact isResolvedCell_iff.mpr
          ⟨t, ht, (isArcConsistent_iff.mp hACS) c t (ht ▸ Finset.mem_singleton_self t)⟩
      · push Not at hDone
        obtain ⟨c, hc⟩ := hDone
        obtain ⟨t, ht⟩ := not_isContradictory_iff.mp hNotContra c
        have hne : S c ≠ {t} := fun heq ↦ hc t heq
        let S₁ := propagate C bc ∅ (resolveCell S c t)
        have hstep : WfcStep C bc S S₁ := ⟨hNotContra, c, t, ht, hne, rfl⟩
        have hlt := totalDomainSize_lt_of_wfcStep hstep
        obtain ⟨S', hsteps', hRes'⟩ :=
          ih S₁ (Relation.ReflTransGen.tail hreach hstep) (propagate_isArcConsistent C bc _)
            (by omega)
        exact ⟨S', Relation.ReflTransGen.head hstep hsteps', hRes'⟩

/-! ### Algorithm 3: Breakout Model Synthesis (BMS) (`alg:bms`, `main.tex:1241-1277`) -/

/-- State of Breakout Model Synthesis (Algorithm 3, `main.tex:1259-1274`): stores the initial
arc-consistent snapshot `P` and the current working domain state `B`. -/
@[ext]
structure BmsState (N : GridDims) (Tile : Type*) where
  /-- Saved initial arc-consistent state `P` (`main.tex:1259`). -/
  initial : DomainState N Tile
  /-- Current working block domain state `B`. -/
  current : DomainState N Tile

/-- Initialization phase of Algorithm 3 (`main.tex:1251-1259`): applies setup restrictions `S` and
propagates tile constraints `C`; returns `none` if initial arc consistency fails, otherwise saves
the initial AC state `P`. -/
def bmsInit {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (setup : SetupRestriction N Tile) :
    Option (BmsState N Tile) :=
  let P := propagate C bc setup.pinned setup.allowed
  if IsContradictory P then none else some ⟨P, P⟩

/-- Region softening (`main.tex:1267`): reverts cells in sub-region `R` back to the saved initial
arc-consistent snapshot `P`, preserving `B'` outside `R`. -/
@[expose] def softenRevert {N : GridDims} {Tile : Type*}
    (P B' : DomainState N Tile) (R : Finset (Cell N)) : DomainState N Tile :=
  fun c ↦ if c ∈ R then P c else B' c

/-- When `B' ≤ P`, softening region `R` back to `P` lies sandwiched between `B'` and `P`. -/
theorem softenRevert_between {N : GridDims} {Tile : Type*}
    {P B' : DomainState N Tile} (hle : B' ≤ P) (R : Finset (Cell N)) :
    B' ≤ softenRevert P B' R ∧ softenRevert P B' R ≤ P := by
  constructor
  · intro c t ht
    unfold softenRevert
    by_cases hc : c ∈ R
    · rw [ite_eq_left hc]; exact hle c ht
    · rw [ite_eq_right hc]; exact ht
  · intro c t ht
    unfold softenRevert at ht
    by_cases hc : c ∈ R
    · rw [ite_eq_left hc] at ht; exact ht
    · rw [ite_eq_right hc] at ht; exact hle c ht

/-- **Algorithm 3 Softening Safety Theorem** (`main.tex:1265-1268`): whenever the pre-step block
`B'` satisfies the BMS loop invariant (`B' ≤ P`, pinned arc consistent, non-contradictory) and `P`
is pinned arc consistent, reverting ANY soften region `R` back to `P` and re-propagating preserves
the loop invariant and **can never encounter a contradiction**. -/
theorem bms_soften_noncontradictory {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {P B' : DomainState N Tile}
    (hBP : B' ≤ P)
    (hAC_B : IsPinnedArcConsistent C bc pinned B')
    (hNC_B : ¬ IsContradictory B')
    (R : Finset (Cell N)) :
    let B_next := propagate C bc pinned (softenRevert P B' R)
    B' ≤ B_next ∧ B_next ≤ P ∧ IsPinnedArcConsistent C bc pinned B_next ∧
      ¬ IsContradictory B_next := by
  dsimp only
  obtain ⟨hlo, hhi⟩ := softenRevert_between hBP R
  have hge : B' ≤ propagate C bc pinned (softenRevert P B' R) :=
    propagate_isGreatest_arcConsistent hlo hAC_B
  have hle : propagate C bc pinned (softenRevert P B' R) ≤ P :=
    (propagate_le C bc pinned _).trans hhi
  have hAC : IsPinnedArcConsistent C bc pinned (propagate C bc pinned (softenRevert P B' R)) :=
    propagate_isPinnedArcConsistent C bc pinned _
  have hNC : ¬ IsContradictory (propagate C bc pinned (softenRevert P B' R)) := by
    intro hC
    obtain ⟨c, hc⟩ := isContradictory_iff.mp hC
    obtain ⟨t, ht⟩ := not_isContradictory_iff.mp hNC_B c
    have hmem := hge c ht
    rw [hc] at hmem
    exact Finset.notMem_empty t hmem
  exact ⟨hge, hle, hAC, hNC⟩

/-- One iteration of the Algorithm 3 (`alg:bms`, `main.tex:1260-1274`) `while` loop from working
state `B` to `B_next`, given saved initial AC state `P`. -/
inductive BmsStep {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    (P : DomainState N Tile) : DomainState N Tile → DomainState N Tile → Prop
  | /-- Resolution choice `(c, t)` succeeds without contradiction (`main.tex:1262-1263`). -/
    resolveOk {B : DomainState N Tile} (c : Cell N) (t : Tile)
      (hc : c ∉ pinned) (ht : t ∈ B c)
      (hNC : ¬ IsContradictory (propagate C bc pinned (resolveCell B c t))) :
      BmsStep C bc pinned P B (propagate C bc pinned (resolveCell B c t))
  | /-- Resolution choice `(c, t)` contradicts: revert to `B`, soften region `R` back to `P`,
    and re-propagate (`main.tex:1264-1269`). -/
    contradictionSoften {B : DomainState N Tile} (c : Cell N) (t : Tile)
      (hc : c ∉ pinned) (ht : t ∈ B c)
      (hContra : IsContradictory (propagate C bc pinned (resolveCell B c t)))
      (R : Finset (Cell N)) :
      BmsStep C bc pinned P B (propagate C bc pinned (softenRevert P B R))

/-- The BMS loop invariant (`B ≤ P`, pinned arc consistent, non-contradictory) is preserved by
every `BmsStep`. -/
theorem bmsStep_preserves_invariant {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {P B B_next : DomainState N Tile}
    (hBP : B ≤ P)
    (hAC_B : IsPinnedArcConsistent C bc pinned B)
    (hNC_B : ¬ IsContradictory B)
    (hstep : BmsStep C bc pinned P B B_next) :
    B_next ≤ P ∧ IsPinnedArcConsistent C bc pinned B_next ∧ ¬ IsContradictory B_next := by
  cases hstep with
  | resolveOk c t _ ht hNC =>
      refine ⟨((propagate_le C bc pinned _).trans (resolveCell_le ht)).trans hBP,
        propagate_isPinnedArcConsistent C bc pinned _, hNC⟩
  | contradictionSoften c t _ _ _ R =>
      obtain ⟨_, hle, hAC, hNC⟩ := bms_soften_noncontradictory hBP hAC_B hNC_B R
      exact ⟨hle, hAC, hNC⟩

private theorem bmsRun_preserves_invariant {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {P B₀ B : DomainState N Tile}
    (hBP₀ : B₀ ≤ P) (hAC₀ : IsPinnedArcConsistent C bc pinned B₀) (hNC₀ : ¬ IsContradictory B₀)
    (hRun : Relation.ReflTransGen (BmsStep C bc pinned P) B₀ B) :
    B ≤ P ∧ IsPinnedArcConsistent C bc pinned B ∧ ¬ IsContradictory B := by
  induction hRun with
  | refl => exact ⟨hBP₀, hAC₀, hNC₀⟩
  | tail _ hstep ih => exact bmsStep_preserves_invariant ih.1 ih.2.1 ih.2.2 hstep

/-- **Soundness of Breakout Model Synthesis (Algorithm 3)**: if `bmsInit` succeeds on setup
restrictions with no pinned cells and BMS reaches a state `B` with all cells singletons, then `B`
encodes a valid CBTG realization compatible with `setup.allowed`. -/
theorem bms_soundness {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile}
    {setup : SetupRestriction N Tile} (hUnpinned : setup.pinned = ∅)
    {st : BmsState N Tile} (hInit : bmsInit C bc setup = some st)
    {B : DomainState N Tile}
    (hRun : Relation.ReflTransGen (BmsStep C bc setup.pinned st.initial) st.current B)
    (hSingle : ∀ c : Cell N, ∃ t : Tile, B c = {t}) :
    ∃ σ : Cell N → Tile, IsValidRealization C bc σ ∧ B = singletonState σ ∧
      RealizationCompatible setup.allowed σ := by
  unfold bmsInit at hInit
  dsimp only at hInit
  split_ifs at hInit with hContra
  injection hInit with hst
  subst hst
  dsimp only at hRun
  have hAC_P : IsPinnedArcConsistent C bc setup.pinned
      (propagate C bc setup.pinned setup.allowed) :=
    propagate_isPinnedArcConsistent C bc setup.pinned setup.allowed
  have hInv := bmsRun_preserves_invariant le_rfl hAC_P hContra hRun
  have hAC : IsArcConsistent C bc B := by
    rw [hUnpinned] at hInv
    exact (isPinnedArcConsistent_empty_iff C bc B).mp hInv.2.1
  have hRes : IsResolved C bc B := isResolved_iff.mpr fun c ↦ by
    obtain ⟨t, ht⟩ := hSingle c
    exact isResolvedCell_iff.mpr
      ⟨t, ht, (isArcConsistent_iff.mp hAC) c t (ht ▸ Finset.mem_singleton_self t)⟩
  obtain ⟨σ, hVal, hEq⟩ := (isResolved_iff_exists_validRealization C bc B).mp hRes
  refine ⟨σ, hVal, hEq, realizationCompatible_iff.mpr fun c ↦ ?_⟩
  have hmem : σ c ∈ B c := hEq ▸ Finset.mem_singleton_self (σ c)
  exact propagate_le C bc setup.pinned setup.allowed c (hInv.1 c hmem)

/-- **BMS ergodicity** (Table 1, `main.tex:362`): from the initial AC state `P`, any valid
realization `σ` compatible with `P` is reachable via `BmsStep` transitions. -/
theorem bms_ergodic_from_initial {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile}
    {P : DomainState N Tile}
    {σ : Cell N → Tile} (hVal : IsValidRealization C bc σ) (hComp : RealizationCompatible P σ) :
    Relation.ReflTransGen (BmsStep C bc ∅ P) P (singletonState σ) := by
  suffices h : ∀ k : ℕ, ∀ B : DomainState N Tile,
      RealizationCompatible B σ → totalDomainSize B ≤ k →
      Relation.ReflTransGen (BmsStep C bc ∅ P) B (singletonState σ) by
    exact h _ P hComp le_rfl
  intro k
  induction k with
  | zero =>
      intro B hCompB h0
      have hCompB' := realizationCompatible_iff.mp hCompB
      have hEq : B = singletonState σ := by
        funext c
        exfalso
        have hcard := Finset.card_pos.mpr ⟨σ c, hCompB' c⟩
        have hle : (B c).card ≤ totalDomainSize B :=
          Finset.single_le_sum (f := fun x ↦ (B x).card) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ c)
        omega
      rw [hEq]
  | succ k ih =>
      intro B hCompB hle
      have hCompB' := realizationCompatible_iff.mp hCompB
      by_cases hAll : ∀ c : Cell N, B c = {σ c}
      · have hEq : B = singletonState σ := funext hAll
        rw [hEq]
      · push Not at hAll
        obtain ⟨c, hc⟩ := hAll
        have hCompRes : RealizationCompatible (resolveCell B c (σ c)) σ :=
          realizationCompatible_iff.mpr fun x ↦ by
            by_cases hx : x = c
            · subst hx; simp [resolveCell]
            · simp [resolveCell, hx, hCompB' x]
        let B₁ := propagate C bc ∅ (resolveCell B c (σ c))
        have hNC₁ : ¬ IsContradictory B₁ :=
          not_isContradictory_propagate_of_realization hVal hCompRes
        have hstep : BmsStep C bc ∅ P B B₁ :=
          BmsStep.resolveOk c (σ c) (Finset.notMem_empty c) (hCompB' c) hNC₁
        have hComp₁ : RealizationCompatible B₁ σ := propagate_sound hVal hCompRes
        have hle₁ : resolveCell B c (σ c) ≤ B := resolveCell_le (hCompB' c)
        have hne₁ : resolveCell B c (σ c) ≠ B := by
          intro heq
          apply hc
          have hcc := congrFun heq c
          rw [resolveCell, Function.update_self] at hcc
          exact hcc.symm
        have hlt : totalDomainSize B₁ < totalDomainSize B :=
          lt_of_le_of_lt
            (Finset.sum_le_sum fun x _ ↦ Finset.card_le_card (propagate_le C bc ∅ _ x))
            (totalDomainSize_lt_of_lt hle₁ hne₁)
        exact Relation.ReflTransGen.head hstep (ih B₁ hComp₁ (by omega))

/-- **BMS contradiction resilience** (Table 1, `main.tex:359, 370, 1264-1269`): even from an
arbitrary working state `B` where a resolution attempt `(c, t)` triggers a contradiction, BMS
can soften the entire block back to `P` and still reach any valid realization `σ` compatible with
`P`. -/
theorem bms_contradiction_resilient {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile}
    {P B : DomainState N Tile} (hAC_P : IsPinnedArcConsistent C bc ∅ P)
    (c : Cell N) (t : Tile) (ht : t ∈ B c)
    (hContra : IsContradictory (propagate C bc ∅ (resolveCell B c t)))
    {σ : Cell N → Tile} (hVal : IsValidRealization C bc σ) (hComp : RealizationCompatible P σ) :
    Relation.ReflTransGen (BmsStep C bc ∅ P) B (singletonState σ) := by
  have hsoft : softenRevert P B Finset.univ = P := by
    funext x
    simp [softenRevert]
  have hstep : BmsStep C bc ∅ P B P := by
    have h := BmsStep.contradictionSoften (C := C) (bc := bc) (pinned := ∅) (P := P)
      c t (Finset.notMem_empty c) ht hContra Finset.univ
    rwa [hsoft, propagate_eq_self_of_isPinnedArcConsistent hAC_P] at h
  exact Relation.ReflTransGen.head hstep (bms_ergodic_from_initial hVal hComp)

/-! ### Concrete 4-tile witness: WFC fails contradiction resilience while BMS recovers -/

/-- A 4-tile 2D constraint system (`Fin 4`) combining a self-compatible ground tile `0` with
three tiles `{1, 2, 3}` whose `+X` rule `(1 ↔ 2, 3 ↔ 3)` and `+Y` rule `(1 ↔ 1, 2 ↔ 3)` do not
commute around any `2 × 2` square. Every tile has full local support in `indeterminateState`,
yet only the constant-`0` realization exists on grids of size `≥ 2 × 2`. -/
def nonCommutingTileConstraint : TileConstraint (Fin 4) where
  allowed d t₁ t₂ :=
    match d with
    | .posX | .negX =>
        match t₁, t₂ with
        | 0, 0 => true
        | 1, 2 => true
        | 2, 1 => true
        | 3, 3 => true
        | _, _ => false
    | .posY | .negY =>
        match t₁, t₂ with
        | 0, 0 => true
        | 1, 1 => true
        | 2, 3 => true
        | 3, 2 => true
        | _, _ => false
    | .posZ | .negZ => decide (t₁ = t₂)
  symm d t₁ t₂ := by
    cases d <;> fin_cases t₁ <;> fin_cases t₂ <;> rfl

/-- `indeterminateState` is arc consistent for `nonCommutingTileConstraint` on any grid with
`free` boundary conditions. -/
theorem nonCommuting_indeterminate_isArcConsistent (N : GridDims) :
    IsArcConsistent nonCommutingTileConstraint BoundaryCond.free
      (indeterminateState N (Fin 4)) := by
  rw [isArcConsistent_iff]
  intro c t _ d
  rw [hasSupportFrom_free_iff]
  cases hnb : N.neighbor c d with
  | none => trivial
  | some c' =>
      cases d
      · fin_cases t
        · exact ⟨0, Finset.mem_univ _, rfl⟩
        · exact ⟨2, Finset.mem_univ _, rfl⟩
        · exact ⟨1, Finset.mem_univ _, rfl⟩
        · exact ⟨3, Finset.mem_univ _, rfl⟩
      · fin_cases t
        · exact ⟨0, Finset.mem_univ _, rfl⟩
        · exact ⟨2, Finset.mem_univ _, rfl⟩
        · exact ⟨1, Finset.mem_univ _, rfl⟩
        · exact ⟨3, Finset.mem_univ _, rfl⟩
      · fin_cases t
        · exact ⟨0, Finset.mem_univ _, rfl⟩
        · exact ⟨1, Finset.mem_univ _, rfl⟩
        · exact ⟨3, Finset.mem_univ _, rfl⟩
        · exact ⟨2, Finset.mem_univ _, rfl⟩
      · fin_cases t
        · exact ⟨0, Finset.mem_univ _, rfl⟩
        · exact ⟨1, Finset.mem_univ _, rfl⟩
        · exact ⟨3, Finset.mem_univ _, rfl⟩
        · exact ⟨2, Finset.mem_univ _, rfl⟩
      · exact ⟨t, Finset.mem_univ _, by simp [nonCommutingTileConstraint]⟩
      · exact ⟨t, Finset.mem_univ _, by simp [nonCommutingTileConstraint]⟩

/-- The constant-`0` assignment is a valid realization for `nonCommutingTileConstraint`. -/
theorem nonCommuting_constZero_valid (N : GridDims) :
    IsValidRealization nonCommutingTileConstraint BoundaryCond.free
      (fun _ : Cell N ↦ (0 : Fin 4)) := by
  rw [isValidRealization_free_iff]
  intro c d c' _
  cases d <;> rfl

/-- Under `nonCommutingTileConstraint`, tile `0` is compatible only with tile `0` in every
direction. -/
theorem nonCommuting_allowed_zero_iff (d : Dir) (t : Fin 4) :
    nonCommutingTileConstraint.allowed d 0 t = true ↔ t = 0 := by
  cases d <;> fin_cases t <;> decide

/-- Under `nonCommutingTileConstraint`, any valid `2 × 2` square of tiles `(a, b, c, d)` must
assign tile `0` to the bottom-left corner `a`. -/
theorem nonCommuting_square_eq_zero {a b c d : Fin 4}
    (hab : nonCommutingTileConstraint.allowed .posX a b = true)
    (hac : nonCommutingTileConstraint.allowed .posY a c = true)
    (hbd : nonCommutingTileConstraint.allowed .posY b d = true)
    (hcd : nonCommutingTileConstraint.allowed .posX c d = true) : a = 0 := by
  revert a b c d hab hac hbd hcd
  decide

/-- No valid realization of `nonCommutingTileConstraint` on `⟨2, 2, 1⟩` assigns tile `1` to
`(0, 0, 0)`. -/
theorem nonCommuting_not_valid_at_one (σ : Cell ⟨2, 2, 1⟩ → Fin 4)
    (hVal : IsValidRealization nonCommutingTileConstraint BoundaryCond.free σ) :
    σ (0, 0, 0) ≠ 1 := by
  have hVal' := isValidRealization_free_iff.mp hVal
  intro h00
  have h10_rel := hVal' (0, 0, 0) .posX (1, 0, 0) rfl
  have h01_rel := hVal' (0, 0, 0) .posY (0, 1, 0) rfl
  have h11_x := hVal' (0, 1, 0) .posX (1, 1, 0) rfl
  have h11_y := hVal' (1, 0, 0) .posY (1, 1, 0) rfl
  rw [h00] at h10_rel h01_rel
  have hRuleX1 : ∀ t : Fin 4, nonCommutingTileConstraint.allowed .posX 1 t = true → t = 2 := by
    decide
  have hRuleY1 : ∀ t : Fin 4, nonCommutingTileConstraint.allowed .posY 1 t = true → t = 1 := by
    decide
  have hRuleConflict : ∀ t : Fin 4,
      nonCommutingTileConstraint.allowed .posX 1 t = true →
      nonCommutingTileConstraint.allowed .posY 2 t = true → False := by
    decide
  have h10 : σ (1, 0, 0) = 2 := hRuleX1 _ h10_rel
  have h01 : σ (0, 1, 0) = 1 := hRuleY1 _ h01_rel
  rw [h01] at h11_x
  rw [h10] at h11_y
  exact hRuleConflict _ h11_x h11_y

/-- On `⟨2, 2, 1⟩`, resolving `(0, 0, 0)` to `1` and propagating produces a contradiction at
`(1, 1, 0)`. -/
theorem nonCommuting_resolve_one_contradictory :
    let S₀ := indeterminateState ⟨2, 2, 1⟩ (Fin 4)
    IsContradictory
      (propagate nonCommutingTileConstraint BoundaryCond.free ∅ (resolveCell S₀ (0, 0, 0) 1)) := by
  dsimp only
  let S₀ := indeterminateState ⟨2, 2, 1⟩ (Fin 4)
  let S₁ := propagate nonCommutingTileConstraint BoundaryCond.free ∅ (resolveCell S₀ (0, 0, 0) 1)
  have hAC : ∀ c, ∀ t ∈ S₁ c, IsSupported nonCommutingTileConstraint BoundaryCond.free S₁ c t :=
    isArcConsistent_iff.mp (propagate_isArcConsistent _ _ _)
  have hle : S₁ ≤ resolveCell S₀ (0, 0, 0) 1 := propagate_le _ _ _ _
  have h00_sub : S₁ (0, 0, 0) ⊆ {1} := by
    simpa [resolveCell] using hle (0, 0, 0)
  have hRuleX1 : ∀ t : Fin 4, nonCommutingTileConstraint.allowed .negX t 1 = true → t = 2 := by
    decide
  have hRuleY1 : ∀ t : Fin 4, nonCommutingTileConstraint.allowed .negY t 1 = true → t = 1 := by
    decide
  have hRuleConflict : ∀ t : Fin 4,
      nonCommutingTileConstraint.allowed .negX t 1 = true →
      nonCommutingTileConstraint.allowed .negY t 2 = true → False := by
    decide
  by_cases h00_emp : S₁ (0, 0, 0) = ∅
  · exact isContradictory_iff.mpr ⟨(0, 0, 0), h00_emp⟩
  · have h10_sub : S₁ (1, 0, 0) ⊆ {2} := by
      intro t ht
      have hsup := hAC (1, 0, 0) t ht .negX
      rw [hasSupportFrom_free_iff] at hsup
      have hnb : (⟨2, 2, 1⟩ : GridDims).neighbor (1, 0, 0) .negX = some (0, 0, 0) := rfl
      rw [hnb] at hsup
      rcases hsup with ⟨t', ht', hall⟩
      have ht'1 : t' = 1 := Finset.mem_singleton.mp (h00_sub ht')
      subst ht'1
      exact Finset.mem_singleton.mpr (hRuleX1 t hall)
    have h01_sub : S₁ (0, 1, 0) ⊆ {1} := by
      intro t ht
      have hsup := hAC (0, 1, 0) t ht .negY
      rw [hasSupportFrom_free_iff] at hsup
      have hnb : (⟨2, 2, 1⟩ : GridDims).neighbor (0, 1, 0) .negY = some (0, 0, 0) := rfl
      rw [hnb] at hsup
      rcases hsup with ⟨t', ht', hall⟩
      have ht'1 : t' = 1 := Finset.mem_singleton.mp (h00_sub ht')
      subst ht'1
      exact Finset.mem_singleton.mpr (hRuleY1 t hall)
    refine isContradictory_iff.mpr ⟨(1, 1, 0), Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_⟩
    have hsupX := hAC (1, 1, 0) t ht .negX
    have hsupY := hAC (1, 1, 0) t ht .negY
    rw [hasSupportFrom_free_iff] at hsupX hsupY
    have hnbX : (⟨2, 2, 1⟩ : GridDims).neighbor (1, 1, 0) .negX = some (0, 1, 0) := rfl
    have hnbY : (⟨2, 2, 1⟩ : GridDims).neighbor (1, 1, 0) .negY = some (1, 0, 0) := rfl
    rw [hnbX] at hsupX
    rw [hnbY] at hsupY
    rcases hsupX with ⟨tx, htx, hallX⟩
    rcases hsupY with ⟨ty, hty, hallY⟩
    have htx1 : tx = 1 := Finset.mem_singleton.mp (h01_sub htx)
    have hty2 : ty = 2 := Finset.mem_singleton.mp (h10_sub hty)
    subst htx1; subst hty2
    exact hRuleConflict t hallX hallY

/-- **WFC lacks contradiction resilience** (Table 1, `main.tex:316, 359, 370`): there exists a
solvable 2D CBTG instance where a single legal WFC step from the initial arc-consistent state
enters a contradictory state from which no further WFC step can proceed. -/
theorem wfc_not_contradiction_resilient :
    ∃ (S₁ : DomainState ⟨2, 2, 1⟩ (Fin 4)),
      CBTGSolvable nonCommutingTileConstraint BoundaryCond.free ⟨2, 2, 1⟩ ∧
      WfcStep nonCommutingTileConstraint BoundaryCond.free
        (propagate nonCommutingTileConstraint BoundaryCond.free ∅
          (indeterminateState ⟨2, 2, 1⟩ (Fin 4))) S₁ ∧
      IsContradictory S₁ ∧
      (∀ S₂, ¬ WfcStep nonCommutingTileConstraint BoundaryCond.free S₁ S₂) := by
  let S₀ := indeterminateState ⟨2, 2, 1⟩ (Fin 4)
  have hAC₀ : IsPinnedArcConsistent nonCommutingTileConstraint BoundaryCond.free ∅ S₀ :=
    (isPinnedArcConsistent_empty_iff _ _ _).mpr (nonCommuting_indeterminate_isArcConsistent _)
  have hprop₀ : propagate nonCommutingTileConstraint BoundaryCond.free ∅ S₀ = S₀ :=
    propagate_eq_self_of_isPinnedArcConsistent hAC₀
  let S₁ := propagate nonCommutingTileConstraint BoundaryCond.free ∅ (resolveCell S₀ (0, 0, 0) 1)
  have hNC₀ : ¬ IsContradictory S₀ := by
    intro hC
    obtain ⟨c, hc⟩ := isContradictory_iff.mp hC
    exact Finset.univ_nonempty.ne_empty hc
  have hne : S₀ (0, 0, 0) ≠ {1} := by
    intro heq
    have h0 : (0 : Fin 4) ∈ ({1} : Finset (Fin 4)) := heq ▸ Finset.mem_univ (0 : Fin 4)
    simp at h0
  refine ⟨S₁, cbtgSolvable_iff.mpr ⟨fun _ ↦ 0, nonCommuting_constZero_valid _⟩, ?_,
    nonCommuting_resolve_one_contradictory, fun S₂ hstep ↦
      hstep.1 nonCommuting_resolve_one_contradictory⟩
  rw [hprop₀]
  exact ⟨hNC₀, (0, 0, 0), 1, Finset.mem_univ 1, hne, rfl⟩

/-- **Joint non-vacuity witness for BMS contradiction resilience**: on the exact same solvable
2D `nonCommutingTileConstraint` instance where WFC fails, BMS catches the contradiction on
`((0, 0, 0), 1)`, softens back to `P`, and reaches the valid constant-`0` realization. -/
theorem bms_recovers_on_nonCommuting_witness :
    let P := propagate nonCommutingTileConstraint BoundaryCond.free ∅
      (indeterminateState ⟨2, 2, 1⟩ (Fin 4))
    Relation.ReflTransGen
      (BmsStep nonCommutingTileConstraint BoundaryCond.free ∅ P)
      P (singletonState (fun _ : Cell ⟨2, 2, 1⟩ ↦ (0 : Fin 4))) := by
  dsimp only
  let S₀ := indeterminateState ⟨2, 2, 1⟩ (Fin 4)
  have hAC₀ : IsPinnedArcConsistent nonCommutingTileConstraint BoundaryCond.free ∅ S₀ :=
    (isPinnedArcConsistent_empty_iff _ _ _).mpr (nonCommuting_indeterminate_isArcConsistent _)
  have hprop₀ : propagate nonCommutingTileConstraint BoundaryCond.free ∅ S₀ = S₀ :=
    propagate_eq_self_of_isPinnedArcConsistent hAC₀
  rw [hprop₀]
  exact bms_contradiction_resilient hAC₀ (0, 0, 0) 1 (Finset.mem_univ 1)
    nonCommuting_resolve_one_contradictory (nonCommuting_constZero_valid _)
    (realizationCompatible_iff.mpr fun _ ↦ Finset.mem_univ _)

end Papers.arxiv_2501_14786
