module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, "Logical GANs:
   Adversarial Learning through Ehrenfeucht Fraisse Games", arXiv:2510.22824 (v1),
   https://arxiv.org/abs/2510.22824v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22824.ExtensionProbe
public import Papers.arxiv_2510_22824.DigraphCaseStudy
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Approximate EF Round-Resilience, Exact Back-and-Forth Evaluation, and Logical Loss

This module formalizes Section 5.1 (*EF-Probe Simulator*, Algorithm 1) and Section 5.3
(*Logical Loss: EF Round-Resilience + Certificates*) of Mirco A. Mannucci,
*Logical GANs: Adversarial Learning through Ehrenfeucht--Fraïssé Games* (`arXiv:2510.22824v1`),
and connects them to the Section 7.4 digraph reliability case study. All results are proved under
standard Lean axioms.

## Source correspondence

- **Section 5.1, Algorithm 1** (`\label{alg:ef_distance}`, `main.tex:193-216`):
  concrete partial graph isomorphisms (`IsPartialGraphIso`, `CanExtendPair`,
  `isPartialGraphIso_iff_sameAtomicType`), budgeted round transition and pool iteration
  (`alg1MoveExtensions`, `alg1Step`, `alg1Pool`, `alg1RoundResilience`), unpruned Algorithm 1
  (`alg1UnprunedPool`, `alg1UnprunedRoundResilience`), soundness upper bound
  (`cappedRoundResilience_le_alg1UnprunedRoundResilience`), and strict approximation gap witness
  (`alg1UnprunedRoundResilience_strict_gap`) on a single-edge 3-vertex graph vs. $K_3$.
- **Exact finite back-and-forth minimax evaluator**: `bfWinningTuple`, `exactEFRoundResilience`,
  unconditional equivalence with pointed/unpointed EF games
  (`bfWinningTuple_iff_duplicatorWinsEFPointed`, `bfWinningTuple_zero_iff_duplicatorWinsEF`),
  and exact equality `exactEFRoundResilience_eq_cappedRoundResilience`.
- **Section 5.3, Logical Loss** (`\label{sec:logical-loss}`, `main.tex:221-247`):
  single-prototype normalized EF loss (`singlePrototypeEFLoss`), prototype-bank EF loss
  (`efPrototypeLoss`, `efPrototypeLoss_eq_zero_imp_extensionProbeWins`), and combined logical loss
  (`logicalLoss`, `logicalLoss_nonneg`, `logicalLoss_eq_zero_iff`,
  `logicalLoss_eq_zero_imp_extensionProbeWins`).
- **Concrete Section 5.3 × Section 7.4 instantiation**: exact resilience and EF loss between
  `Digraph.directedCycle n` and `bidirectedCycle m`
  (`cappedRoundResilience_directedCycle_bidirectedCycle`,
  `singlePrototypeEFLoss_directedCycle_bidirectedCycle`) and a concrete non-degenerate evaluation
  of `logicalLoss` with a 1-prototype bank (`logicalLoss_bidirectedCycle_three_eq_zero`,
  `logicalLoss_directedCycle_three_eq`, `logicalLoss_directedCycle_three_pos`).
-/

public section

namespace Papers.arxiv_2510_22824

open FirstOrder FirstOrder.Language
open scoped Papers.arxiv_2510_22824

universe u v w w'

/-! ### Shared Early-Break Loop Characterization -/

private noncomputable def earlyBreakMax (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | k' + 1 =>
    let r := earlyBreakMax P k'
    if r < k' then r
    else by classical exact if P (k' + 1) then k' + 1 else k'

private theorem earlyBreakMax_le (P : ℕ → Prop) (k : ℕ) : earlyBreakMax P k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k' ih => classical simp only [earlyBreakMax]; split_ifs <;> omega

private theorem le_earlyBreakMax_iff (P : ℕ → Prop) {r k : ℕ} (hrk : r ≤ k) :
    r ≤ earlyBreakMax P k ↔ ∀ j : ℕ, 1 ≤ j → j ≤ r → P j := by
  classical
  induction k generalizing r with
  | zero =>
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrk
    exact ⟨fun _ _ h1 h0 ↦ by omega, fun _ ↦ le_rfl⟩
  | succ k' ih =>
    have hle := earlyBreakMax_le P k'
    rcases Nat.of_le_succ hrk with hrk' | rfl
    · have haeq : r ≤ earlyBreakMax P (k' + 1) ↔ r ≤ earlyBreakMax P k' := by
        simp only [earlyBreakMax]; split_ifs <;> omega
      rw [haeq, ih hrk']
    · simp only [earlyBreakMax]
      split_ifs with hlt hP
      · refine ⟨fun h ↦ by omega, fun hall ↦ ?_⟩
        have := (ih le_rfl).mpr fun j h1 hj ↦ hall j h1 (Nat.le_succ_of_le hj); omega
      · refine ⟨fun _ j h1 hj ↦ ?_, fun _ ↦ le_rfl⟩
        rcases Nat.of_le_succ hj with hjk' | rfl
        · exact (ih le_rfl).mp (by omega) j h1 hjk'
        · exact hP
      · exact ⟨fun h ↦ by omega,
          fun hall ↦ False.elim (hP (hall (k' + 1) (Nat.succ_pos k') le_rfl))⟩

/-! ### Section 5.1: Partial Graph Isomorphisms and Concrete Algorithm 1 -/

section AlgorithmOne

variable {V W : Type*}

/-- A list of vertex pairs `f : List (V × W)` is a partial graph isomorphism between `G` and `H`
if it preserves equality and adjacency on all paired vertices in `f`. -/
def IsPartialGraphIso (G : SimpleGraph V) (H : SimpleGraph W) (f : List (V × W)) : Prop :=
  ∀ p ∈ f, ∀ q ∈ f, (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2)

/-- Definitional unfolding of `IsPartialGraphIso`. -/
theorem isPartialGraphIso_def (G : SimpleGraph V) (H : SimpleGraph W) (f : List (V × W)) :
    IsPartialGraphIso G H f =
      ∀ p ∈ f, ∀ q ∈ f, (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2) := by rfl

/-- Characterization of `IsPartialGraphIso`. -/
@[simp, grind =] theorem isPartialGraphIso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {f : List (V × W)} :
    IsPartialGraphIso G H f ↔
      ∀ p ∈ f, ∀ q ∈ f, (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2) := Iff.rfl

/-- The empty list is always a partial graph isomorphism. -/
theorem isPartialGraphIso_nil (G : SimpleGraph V) (H : SimpleGraph W) :
    IsPartialGraphIso G H [] := by simp

/-- Single-step equality- and adjacency-preservation check for extending `f` by `(x, y)`. -/
def CanExtendPair (G : SimpleGraph V) (H : SimpleGraph W)
    (f : List (V × W)) (x : V) (y : W) : Prop :=
  ∀ p ∈ f, (x = p.1 ↔ y = p.2) ∧ (G.Adj x p.1 ↔ H.Adj y p.2)

/-- Definitional unfolding of `CanExtendPair`. -/
theorem canExtendPair_def (G : SimpleGraph V) (H : SimpleGraph W)
    (f : List (V × W)) (x : V) (y : W) :
    CanExtendPair G H f x y =
      ∀ p ∈ f, (x = p.1 ↔ y = p.2) ∧ (G.Adj x p.1 ↔ H.Adj y p.2) := by rfl

/-- Characterization of `CanExtendPair`. -/
@[simp, grind =] theorem canExtendPair_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {f : List (V × W)} {x : V} {y : W} :
    CanExtendPair G H f x y ↔
      ∀ p ∈ f, (x = p.1 ↔ y = p.2) ∧ (G.Adj x p.1 ↔ H.Adj y p.2) := Iff.rfl

/-- Prepending `(x, y)` to `f` yields a partial graph isomorphism iff `f` is a partial graph
isomorphism and `(x, y)` satisfies `CanExtendPair G H f x y`. -/
theorem isPartialGraphIso_cons_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {f : List (V × W)} {x : V} {y : W} :
    IsPartialGraphIso G H ((x, y) :: f) ↔ IsPartialGraphIso G H f ∧ CanExtendPair G H f x y := by
  constructor
  · intro h
    exact ⟨fun p hp q hq ↦ h p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq),
      fun p hp ↦ h (x, y) List.mem_cons_self p (List.mem_cons_of_mem _ hp)⟩
  · rintro ⟨hf, hxy⟩ p hp q hq
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨by simp, iff_of_false (G.loopless.irrefl x) (H.loopless.irrefl y)⟩
    · exact hxy q hq'
    · have h := hxy p hp'
      exact ⟨by simpa [eq_comm] using h.1, by simpa [G.adj_comm, H.adj_comm] using h.2⟩
    · exact hf p hp' q hq'

/-- Extending a partial graph isomorphism `f` by a pair `(x, y)` satisfying `CanExtendPair` yields
a partial graph isomorphism. -/
theorem isPartialGraphIso_cons_of_canExtendPair {G : SimpleGraph V} {H : SimpleGraph W}
    {f : List (V × W)} {x : V} {y : W}
    (hf : IsPartialGraphIso G H f) (hxy : CanExtendPair G H f x y) :
    IsPartialGraphIso G H ((x, y) :: f) :=
  isPartialGraphIso_cons_iff.mpr ⟨hf, hxy⟩

private theorem sameAtomicType_simpleGraph_iff (G : SimpleGraph V) (H : SimpleGraph W)
    {n : ℕ} (a : Fin n → V) (b : Fin n → W) :
    @TauCeti.SameAtomicType Language.graph n V W G.structure H.structure _ a b ↔
      (∀ i j : Fin n, a i = a j ↔ b i = b j) ∧
        ∀ i j : Fin n, G.Adj (a i) (a j) ↔ H.Adj (b i) (b j) := by
  let : Language.graph.Structure V := G.structure
  let : Language.graph.Structure W := H.structure
  rw [TauCeti.sameAtomicType_iff a b]
  refine and_congr_right fun _ ↦ ⟨fun h i j ↦ h Language.adj ![i, j], fun h ↦ ?_⟩
  rintro _ ⟨⟩ idx; exact h (idx 0) (idx 1)

/-- A list of vertex pairs `f : List (V × W)` is a partial graph isomorphism between `G` and `H`
iff the coordinate tuples `(fun i ↦ (f.get i).1)` and `(fun i ↦ (f.get i).2)` have the same
atomic type in `Language.graph`. -/
theorem isPartialGraphIso_iff_sameAtomicType (G : SimpleGraph V) (H : SimpleGraph W)
    (f : List (V × W)) :
    IsPartialGraphIso G H f ↔
      @TauCeti.SameAtomicType Language.graph f.length V W G.structure H.structure _
        (fun i ↦ (f.get i).1) (fun i ↦ (f.get i).2) := by
  rw [isPartialGraphIso_iff, sameAtomicType_simpleGraph_iff]
  constructor
  · intro h
    exact ⟨fun i j ↦ (h _ (List.get_mem f i) _ (List.get_mem f j)).1,
      fun i j ↦ (h _ (List.get_mem f i) _ (List.get_mem f j)).2⟩
  · rintro ⟨heq, hadj⟩ p hp q hq
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq
    exact ⟨heq i j, hadj i j⟩

/-- Single Spoiler-move extensions of `f` in Algorithm 1: filters candidate matches from
`matchLeft`/`matchRight` by `CanExtendPair` and prepends each valid vertex pair to `f`. -/
noncomputable def alg1MoveExtensions (G : SimpleGraph V) (H : SimpleGraph W)
    (matchLeft : List (V × W) → V → Finset W) (matchRight : List (V × W) → W → Finset V)
    (f : List (V × W)) (m : V ⊕ W) : Finset (List (V × W)) := by
  classical
  exact match m with
  | Sum.inl x =>
      ((matchLeft f x).filter fun y ↦ CanExtendPair G H f x y).image fun y ↦ (x, y) :: f
  | Sum.inr y =>
      ((matchRight f y).filter fun x ↦ CanExtendPair G H f x y).image fun x ↦ (x, y) :: f

/-- One round of **Algorithm 1 (`Approximate EF Round-Resilience`)**:
for each partial map `f ∈ P`, each Spoiler move `m ∈ spoilerMoves f`, and each adjacency-preserving
candidate match from `matchLeft`/`matchRight`, adds the extended map to `P'`. -/
noncomputable def alg1Step (G : SimpleGraph V) (H : SimpleGraph W)
    (spoilerMoves : List (V × W) → Finset (V ⊕ W))
    (matchLeft : List (V × W) → V → Finset W)
    (matchRight : List (V × W) → W → Finset V)
    (P : Finset (List (V × W))) : Finset (List (V × W)) := by
  classical
  exact P.biUnion fun f ↦
    (spoilerMoves f).biUnion fun m ↦ alg1MoveExtensions G H matchLeft matchRight f m

/-- Membership characterization for `alg1Step`. -/
theorem mem_alg1Step_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {spoilerMoves : List (V × W) → Finset (V ⊕ W)}
    {matchLeft : List (V × W) → V → Finset W}
    {matchRight : List (V × W) → W → Finset V}
    {P : Finset (List (V × W))} {g : List (V × W)} :
    g ∈ alg1Step G H spoilerMoves matchLeft matchRight P ↔
      ∃ f ∈ P, ∃ x : V, ∃ y : W, g = (x, y) :: f ∧ CanExtendPair G H f x y ∧
        ((Sum.inl x ∈ spoilerMoves f ∧ y ∈ matchLeft f x) ∨
          (Sum.inr y ∈ spoilerMoves f ∧ x ∈ matchRight f y)) := by
  classical
  simp only [alg1Step, alg1MoveExtensions, Finset.mem_biUnion]
  constructor
  · rintro ⟨f, hfP, m, hm, hg⟩
    cases m with
    | inl x =>
      simp only [Finset.mem_image, Finset.mem_filter] at hg
      rcases hg with ⟨y, ⟨hym, hcan⟩, rfl⟩
      exact ⟨f, hfP, x, y, rfl, hcan, Or.inl ⟨hm, hym⟩⟩
    | inr y =>
      simp only [Finset.mem_image, Finset.mem_filter] at hg
      rcases hg with ⟨x, ⟨hxm, hcan⟩, rfl⟩
      exact ⟨f, hfP, x, y, rfl, hcan, Or.inr ⟨hm, hxm⟩⟩
  · rintro ⟨f, hfP, x, y, rfl, hcan, ⟨hmx, hym⟩ | ⟨hmy, hxm⟩⟩
    · refine ⟨f, hfP, Sum.inl x, hmx, ?_⟩
      simp only [Finset.mem_image, Finset.mem_filter]; exact ⟨y, ⟨hym, hcan⟩, rfl⟩
    · refine ⟨f, hfP, Sum.inr y, hmy, ?_⟩
      simp only [Finset.mem_image, Finset.mem_filter]; exact ⟨x, ⟨hxm, hcan⟩, rfl⟩

/-- Partial-map pool maintained by Algorithm 1 at round `r`, initialized to `{[]}` at round `0`
and updated by `alg1Step` at each round. -/
noncomputable def alg1Pool (G : SimpleGraph V) (H : SimpleGraph W)
    (spoilerMoves : List (V × W) → Finset (V ⊕ W))
    (matchLeft : List (V × W) → V → Finset W)
    (matchRight : List (V × W) → W → Finset V) : ℕ → Finset (List (V × W))
  | 0 => {[]}
  | r + 1 => alg1Step G H spoilerMoves matchLeft matchRight
      (alg1Pool G H spoilerMoves matchLeft matchRight r)

/-- At round `0`, `alg1Pool` is the singleton `{[]}` containing the empty partial map. -/
@[simp] theorem alg1Pool_zero (G : SimpleGraph V) (H : SimpleGraph W)
    (spoilerMoves : List (V × W) → Finset (V ⊕ W))
    (matchLeft : List (V × W) → V → Finset W)
    (matchRight : List (V × W) → W → Finset V) :
    alg1Pool G H spoilerMoves matchLeft matchRight 0 = {[]} := by rfl

/-- At round `r + 1`, `alg1Pool` applies `alg1Step` to the round-`r` pool. -/
@[simp] theorem alg1Pool_succ (G : SimpleGraph V) (H : SimpleGraph W)
    (spoilerMoves : List (V × W) → Finset (V ⊕ W))
    (matchLeft : List (V × W) → V → Finset W)
    (matchRight : List (V × W) → W → Finset V) (r : ℕ) :
    alg1Pool G H spoilerMoves matchLeft matchRight (r + 1) =
      alg1Step G H spoilerMoves matchLeft matchRight
        (alg1Pool G H spoilerMoves matchLeft matchRight r) := by rfl

/-- Every partial map surviving in `alg1Pool ... r` is a genuine partial graph isomorphism of
length `r`. -/
theorem isPartialGraphIso_of_mem_alg1Pool {G : SimpleGraph V} {H : SimpleGraph W}
    {spoilerMoves : List (V × W) → Finset (V ⊕ W)}
    {matchLeft : List (V × W) → V → Finset W}
    {matchRight : List (V × W) → W → Finset V} :
    ∀ {r : ℕ} {f : List (V × W)},
      f ∈ alg1Pool G H spoilerMoves matchLeft matchRight r →
      IsPartialGraphIso G H f ∧ f.length = r
  | 0, f, hf => by
    simp only [alg1Pool_zero, Finset.mem_singleton] at hf; subst hf
    exact ⟨isPartialGraphIso_nil G H, rfl⟩
  | r + 1, g, hg => by
    rw [alg1Pool_succ, mem_alg1Step_iff] at hg
    rcases hg with ⟨f, hf, x, y, rfl, hcan, _⟩
    have ⟨hiso, hlen⟩ := isPartialGraphIso_of_mem_alg1Pool hf
    exact ⟨isPartialGraphIso_cons_of_canExtendPair hiso hcan, by simp [hlen]⟩

/-- **Algorithm 1 (`Approximate EF Round-Resilience`)**: iterates rounds
`i = 1, ..., k`, returning `i - 1` on early break when `P' = ∅` and returning `k` otherwise. -/
noncomputable def alg1RoundResilience (G : SimpleGraph V) (H : SimpleGraph W)
    (spoilerMoves : List (V × W) → Finset (V ⊕ W))
    (matchLeft : List (V × W) → V → Finset W)
    (matchRight : List (V × W) → W → Finset V) (k : ℕ) : ℕ :=
  earlyBreakMax (fun j ↦ (alg1Pool G H spoilerMoves matchLeft matchRight j).Nonempty) k

/-- At depth cap `k = 0`, Algorithm 1 returns `0`. -/
@[simp] theorem alg1RoundResilience_zero (G : SimpleGraph V) (H : SimpleGraph W)
    (spoilerMoves : List (V × W) → Finset (V ⊕ W))
    (matchLeft : List (V × W) → V → Finset W)
    (matchRight : List (V × W) → W → Finset V) :
    alg1RoundResilience G H spoilerMoves matchLeft matchRight 0 = 0 := by rfl

/-- The approximate round-resilience returned by Algorithm 1 never exceeds the depth cap `k`. -/
theorem alg1RoundResilience_le (G : SimpleGraph V) (H : SimpleGraph W)
    (spoilerMoves : List (V × W) → Finset (V ⊕ W))
    (matchLeft : List (V × W) → V → Finset W)
    (matchRight : List (V × W) → W → Finset V) (k : ℕ) :
    alg1RoundResilience G H spoilerMoves matchLeft matchRight k ≤ k :=
  earlyBreakMax_le _ k

/-- Early-break characterization of Algorithm 1: for `r ≤ k`, Algorithm 1 returns at least `r` iff
the surviving partial-map pool `alg1Pool ... j` is nonempty at every round `1 ≤ j ≤ r`. -/
theorem le_alg1RoundResilience_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {spoilerMoves : List (V × W) → Finset (V ⊕ W)}
    {matchLeft : List (V × W) → V → Finset W}
    {matchRight : List (V × W) → W → Finset V} {r k : ℕ} (hrk : r ≤ k) :
    r ≤ alg1RoundResilience G H spoilerMoves matchLeft matchRight k ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ r →
        (alg1Pool G H spoilerMoves matchLeft matchRight j).Nonempty :=
  le_earlyBreakMax_iff _ hrk

/-- Algorithm 1 returns the full depth cap `k` iff the surviving pool is nonempty at every round
`1 ≤ j ≤ k`. -/
theorem alg1RoundResilience_eq_self_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {spoilerMoves : List (V × W) → Finset (V ⊕ W)}
    {matchLeft : List (V × W) → V → Finset W}
    {matchRight : List (V × W) → W → Finset V} (k : ℕ) :
    alg1RoundResilience G H spoilerMoves matchLeft matchRight k = k ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ k →
        (alg1Pool G H spoilerMoves matchLeft matchRight j).Nonempty := by
  rw [← le_alg1RoundResilience_iff (r := k) (k := k) le_rfl]
  exact ⟨fun h ↦ le_of_eq h.symm, fun h ↦
    le_antisymm (alg1RoundResilience_le G H spoilerMoves matchLeft matchRight k) h⟩

/-- Unpruned partial-map pool of Algorithm 1 exploring all Spoiler moves (`Finset.univ`) and all
candidate matches (`Finset.univ`) on finite graphs `G` and `H`. -/
noncomputable def alg1UnprunedPool [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : ℕ) : Finset (List (V × W)) :=
  alg1Pool G H (fun _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ) r

/-- Unpruned Algorithm 1 approximate EF round-resilience with full branching (`Finset.univ`). -/
noncomputable def alg1UnprunedRoundResilience [Fintype V] [Fintype W]
    (k : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  alg1RoundResilience G H (fun _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ) k

/-- Definitional unfolding of `alg1UnprunedPool`. -/
theorem alg1UnprunedPool_def [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : ℕ) :
    alg1UnprunedPool G H r =
      alg1Pool G H (fun _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ) r := by rfl

/-- Definitional unfolding of `alg1UnprunedRoundResilience`. -/
theorem alg1UnprunedRoundResilience_def [Fintype V] [Fintype W]
    (k : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) :
    alg1UnprunedRoundResilience k G H =
      alg1RoundResilience G H (fun _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ)
        (fun _ _ ↦ Finset.univ) k := by rfl

private theorem alg1UnprunedPool_nonempty_of_efStrategy [Fintype V] [Fintype W] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {j n : ℕ} {f : List (V × W)} {a : Fin n → V} {b : Fin n → W},
      f ∈ alg1UnprunedPool G H n →
      (∀ p ∈ f, ∃ i : Fin n, p = (a i, b i)) →
      @TauCeti.EFStrategy Language.graph _ V W G.structure H.structure j n a b →
      (alg1UnprunedPool G H (n + j)).Nonempty
  | 0, _, f, _, _, hf, _, _ => ⟨f, hf⟩
  | j + 1, n, f, a, b, hf, hcov, s => by
    cases s with
    | succ _ forth _ forth_cont _ =>
      let x : V := Classical.arbitrary V
      let y : W := forth x
      have hs' := forth_cont x
      have hat : @TauCeti.SameAtomicType Language.graph (n + 1) V W G.structure H.structure _
          (Fin.snoc a x) (Fin.snoc b y) := by
        cases hs' with | zero h => exact h | succ h _ _ _ _ => exact h
      have hrel := (sameAtomicType_simpleGraph_iff G H (Fin.snoc a x) (Fin.snoc b y)).mp hat
      have hcan : CanExtendPair G H f x y := fun p hp ↦ by
        obtain ⟨i, rfl⟩ := hcov p hp
        simpa [Fin.snoc_last, Fin.snoc_castSucc] using
          And.intro (hrel.1 (Fin.last n) (Fin.castSucc i)) (hrel.2 (Fin.last n) (Fin.castSucc i))
      have hmem : (x, y) :: f ∈ alg1UnprunedPool G H (n + 1) := by
        rw [alg1UnprunedPool_def, alg1Pool_succ, mem_alg1Step_iff]
        exact ⟨f, hf, x, y, rfl, hcan, Or.inl ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      have hcov' : ∀ p ∈ (x, y) :: f, ∃ i : Fin (n + 1),
          p = ((Fin.snoc a x : Fin (n + 1) → V) i, (Fin.snoc b y : Fin (n + 1) → W) i) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨Fin.last n, by simp [Fin.snoc_last]⟩
        · obtain ⟨i, rfl⟩ := hcov p hp'; exact ⟨Fin.castSucc i, by simp [Fin.snoc_castSucc]⟩
      have hres := alg1UnprunedPool_nonempty_of_efStrategy hmem hcov' hs'
      rwa [Nat.add_right_comm, Nat.add_assoc] at hres

/-- **Sound Upper Bound for Unpruned Algorithm 1**: on finite nonempty graphs `G` and `H`, the
exact depth-capped EF round-resilience is bounded above by `alg1UnprunedRoundResilience k G H`. -/
theorem cappedRoundResilience_le_alg1UnprunedRoundResilience [Fintype V] [Fintype W] [Nonempty V]
    (k : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) :
    @cappedRoundResilience Language.graph _ k V W G.structure H.structure ≤
      alg1UnprunedRoundResilience k G H := by
  let : Language.graph.Structure V := G.structure
  let : Language.graph.Structure W := H.structure
  rw [alg1UnprunedRoundResilience_def,
    le_alg1RoundResilience_iff (cappedRoundResilience_le (L := Language.graph) k)]
  intro j hj1 hjr
  have hwin : DuplicatorWinsEF Language.graph j V W :=
    (duplicatorWinsEF_of_cappedRoundResilience_pos (lt_of_lt_of_le hj1 hjr)).of_le hjr
  rcases duplicatorWinsEF_iff.mp hwin with ⟨s⟩
  have hmem0 : ([] : List (V × W)) ∈ alg1UnprunedPool G H 0 := by simp [alg1UnprunedPool_def]
  simpa [alg1UnprunedPool_def] using
    alg1UnprunedPool_nonempty_of_efStrategy hmem0 (fun _ hp ↦ by simp at hp) s

/-- Concrete 3-vertex graph with a single edge `{0, 1}` and isolated vertex `2`. -/
def singleEdgeGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

/-- Definitional unfolding of adjacency in `singleEdgeGraph3`. -/
@[simp] theorem singleEdgeGraph3_adj (u v : Fin 3) :
    singleEdgeGraph3.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := Iff.rfl

private theorem nonempty_efStrategy_one_simpleGraph [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Nonempty (@TauCeti.EFStrategy Language.graph _ V W G.structure H.structure
      1 0 Fin.elim0 Fin.elim0) := by
  have h0 : @TauCeti.SameAtomicType Language.graph 0 V W G.structure H.structure _
      Fin.elim0 Fin.elim0 := by
    rw [sameAtomicType_simpleGraph_iff]; exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have h1 : ∀ (x : V) (y : W),
      @TauCeti.SameAtomicType Language.graph 1 V W G.structure H.structure _
        (Fin.snoc (Fin.elim0 : Fin 0 → V) x) (Fin.snoc (Fin.elim0 : Fin 0 → W) y) := fun x y ↦ by
    rw [sameAtomicType_simpleGraph_iff]
    refine ⟨fun i j ↦ by fin_cases i; fin_cases j; simp, fun i j ↦ ?_⟩
    fin_cases i; fin_cases j; exact iff_of_false (G.loopless.irrefl x) (H.loopless.irrefl y)
  exact ⟨@TauCeti.EFStrategy.succ Language.graph _ V W G.structure H.structure 0 0
    Fin.elim0 Fin.elim0 h0 (fun _ ↦ Classical.arbitrary W) (fun _ ↦ Classical.arbitrary V)
    (fun x ↦ @TauCeti.EFStrategy.zero Language.graph _ V W G.structure H.structure 1 _ _
      (h1 x (Classical.arbitrary W)))
    (fun y ↦ @TauCeti.EFStrategy.zero Language.graph _ V W G.structure H.structure 1 _ _
      (h1 (Classical.arbitrary V) y))⟩

/-- At cap `k = 2`, the exact EF round-resilience between `singleEdgeGraph3` and `K_3` is `1`. -/
theorem cappedRoundResilience_singleEdgeGraph3_top :
    @cappedRoundResilience Language.graph _ 2 (Fin 3) (Fin 3)
      singleEdgeGraph3.structure (⊤ : SimpleGraph (Fin 3)).structure = 1 := by
  have hwin1 : @DuplicatorWinsEF Language.graph _ 1 (Fin 3) (Fin 3)
      singleEdgeGraph3.structure (⊤ : SimpleGraph (Fin 3)).structure :=
    (@duplicatorWinsEF_iff Language.graph _ (Fin 3) (Fin 3)
      singleEdgeGraph3.structure (⊤ : SimpleGraph (Fin 3)).structure 1).mpr
      (nonempty_efStrategy_one_simpleGraph singleEdgeGraph3 ⊤)
  have hwin0 : @DuplicatorWinsEF Language.graph _ 0 (Fin 3) (Fin 3)
      singleEdgeGraph3.structure (⊤ : SimpleGraph (Fin 3)).structure :=
    @DuplicatorWinsEF.zero_of_wins Language.graph _ (Fin 3) (Fin 3)
      singleEdgeGraph3.structure (⊤ : SimpleGraph (Fin 3)).structure 1 hwin1
  rw [@cappedRoundResilience_eq_iff Language.graph _ (Fin 3) (Fin 3)
    singleEdgeGraph3.structure (⊤ : SimpleGraph (Fin 3)).structure 1 2 hwin0 (by omega)]
  refine ⟨hwin1, fun _ hwin2 ↦ ?_⟩
  rcases (@duplicatorWinsEF_iff Language.graph _ (Fin 3) (Fin 3)
    singleEdgeGraph3.structure (⊤ : SimpleGraph (Fin 3)).structure 2).mp hwin2 with ⟨s⟩
  cases s with
  | succ _ forth _ forth_cont _ =>
    let y₁ : Fin 3 := forth 2
    cases forth_cont 2 with
    | succ _ _ back _ back_cont =>
      let y₂ : Fin 3 := if y₁ = 0 then 1 else 0
      have hne : y₁ ≠ y₂ := by
        dsimp [y₂]; split_ifs with h0
        · rw [h0]; decide
        · exact h0
      cases back_cont y₂ with
      | zero h2 =>
        have hrel := (sameAtomicType_simpleGraph_iff singleEdgeGraph3 ⊤ _ _).mp h2
        have hadjG : singleEdgeGraph3.Adj 2 (back y₂) := (hrel.2 0 1).mpr hne
        simp only [singleEdgeGraph3_adj] at hadjG
        rcases hadjG with ⟨h20, _⟩ | ⟨h21, _⟩
        · exact absurd h20 (by decide)
        · exact absurd h21 (by decide)

/-- At cap `k = 2`, unpruned Algorithm 1 returns `2` on `singleEdgeGraph3` and `K_3`, because it
unions partial-isomorphism extensions existentially across Spoiler moves. -/
theorem alg1UnprunedRoundResilience_singleEdgeGraph3_top :
    alg1UnprunedRoundResilience 2 singleEdgeGraph3 (⊤ : SimpleGraph (Fin 3)) = 2 := by
  rw [alg1UnprunedRoundResilience_def, alg1RoundResilience_eq_self_iff]
  have hmem1 : ([(0, 0)] : List (Fin 3 × Fin 3)) ∈
      alg1UnprunedPool singleEdgeGraph3 (⊤ : SimpleGraph (Fin 3)) 1 := by
    rw [alg1UnprunedPool_def, alg1Pool_succ, mem_alg1Step_iff]
    exact ⟨[], by simp, 0, 0, rfl, fun _ hp ↦ by simp at hp,
      Or.inl ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  have hmem2 : ([(1, 1), (0, 0)] : List (Fin 3 × Fin 3)) ∈
      alg1UnprunedPool singleEdgeGraph3 (⊤ : SimpleGraph (Fin 3)) 2 := by
    rw [alg1UnprunedPool_def, alg1Pool_succ, mem_alg1Step_iff]
    refine ⟨[(0, 0)], hmem1, 1, 1, rfl, fun p hp ↦ ?_,
      Or.inl ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Iff.rfl, by simp [singleEdgeGraph3_adj]⟩
  intro j hj1 hj2
  have hj : j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl
  · exact ⟨[(0, 0)], hmem1⟩
  · exact ⟨[(1, 1), (0, 0)], hmem2⟩

/-- **Strict Approximation Gap of Algorithm 1**: even without branching pruning, Algorithm 1 can
strictly overestimate exact EF round-resilience (`1 < 2`) because it existentially collects valid
extensions across Spoiler moves rather than taking a minimax over all Spoiler moves. -/
theorem alg1UnprunedRoundResilience_strict_gap :
    @cappedRoundResilience Language.graph _ 2 (Fin 3) (Fin 3)
      singleEdgeGraph3.structure (⊤ : SimpleGraph (Fin 3)).structure <
      alg1UnprunedRoundResilience 2 singleEdgeGraph3 (⊤ : SimpleGraph (Fin 3)) := by
  rw [cappedRoundResilience_singleEdgeGraph3_top, alg1UnprunedRoundResilience_singleEdgeGraph3_top]
  omega

end AlgorithmOne

/-! ### Exact Finite Back-and-Forth Minimax Evaluator -/

section ExactBackAndForth

variable {L : Language.{u, v}} [L.IsRelational]

/-- Concrete finite back-and-forth minimax winning relation on paired `n`-tuples `a : Fin n → M`
and `b : Fin n → N` for `r` remaining rounds. -/
def bfWinningTuple (L : Language.{u, v}) [L.IsRelational]
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    ℕ → ∀ {n : ℕ}, (Fin n → M) → (Fin n → N) → Prop
  | 0, _, a, b => TauCeti.SameAtomicType (L := L) a b
  | r + 1, _, a, b =>
      TauCeti.SameAtomicType (L := L) a b ∧
      (∀ x : M, ∃ y : N, bfWinningTuple L M N r (Fin.snoc a x) (Fin.snoc b y)) ∧
      (∀ y : N, ∃ x : M, bfWinningTuple L M N r (Fin.snoc a x) (Fin.snoc b y))

/-- At round `0`, `bfWinningTuple` is atomic-type agreement. -/
@[simp] theorem bfWinningTuple_zero {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    bfWinningTuple L M N 0 a b ↔ TauCeti.SameAtomicType (L := L) a b := Iff.rfl

/-- At round `r + 1`, `bfWinningTuple` unfolds to atomic-type agreement together with both forth
and back minimax extension conditions. -/
@[simp] theorem bfWinningTuple_succ {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (r : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    bfWinningTuple L M N (r + 1) a b ↔
      TauCeti.SameAtomicType (L := L) a b ∧
      (∀ x : M, ∃ y : N, bfWinningTuple L M N r (Fin.snoc a x) (Fin.snoc b y)) ∧
      (∀ y : N, ∃ x : M, bfWinningTuple L M N r (Fin.snoc a x) (Fin.snoc b y)) := Iff.rfl

/-- Unconditional equivalence between the concrete minimax evaluator `bfWinningTuple` and existence
of a pointed `r`-round Duplicator strategy `DuplicatorWinsEFPointed`. -/
theorem bfWinningTuple_iff_duplicatorWinsEFPointed {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {r n : ℕ} {a : Fin n → M} {b : Fin n → N},
      bfWinningTuple L M N r a b ↔ DuplicatorWinsEFPointed L r a b
  | 0, _, a, b => by
    rw [bfWinningTuple_zero, duplicatorWinsEFPointed_iff]
    exact ⟨fun h ↦ ⟨.zero h⟩, fun ⟨s⟩ ↦ by cases s; assumption⟩
  | r + 1, _, a, b => by
    rw [bfWinningTuple_succ, duplicatorWinsEFPointed_iff]
    constructor
    · rintro ⟨hat, hforth, hback⟩
      choose f hf using hforth
      choose g hg using hback
      have hfc : ∀ x : M, Nonempty (TauCeti.EFStrategy L r (Fin.snoc a x) (Fin.snoc b (f x))) :=
        fun x ↦ duplicatorWinsEFPointed_iff.mp
          (bfWinningTuple_iff_duplicatorWinsEFPointed.mp (hf x))
      have hgc : ∀ y : N, Nonempty (TauCeti.EFStrategy L r (Fin.snoc a (g y)) (Fin.snoc b y)) :=
        fun y ↦ duplicatorWinsEFPointed_iff.mp
          (bfWinningTuple_iff_duplicatorWinsEFPointed.mp (hg y))
      exact ⟨.succ hat f g (fun x ↦ Classical.choice (hfc x)) (fun y ↦ Classical.choice (hgc y))⟩
    · rintro ⟨s⟩
      cases s with
      | succ hat f g fc gc =>
        exact ⟨hat,
          fun x ↦ ⟨f x, bfWinningTuple_iff_duplicatorWinsEFPointed.mpr
            (duplicatorWinsEFPointed_iff.mpr ⟨fc x⟩)⟩,
          fun y ↦ ⟨g y, bfWinningTuple_iff_duplicatorWinsEFPointed.mpr
            (duplicatorWinsEFPointed_iff.mpr ⟨gc y⟩)⟩⟩

/-- Unconditional equivalence between `bfWinningTuple` on empty tuples and `DuplicatorWinsEF`. -/
theorem bfWinningTuple_zero_iff_duplicatorWinsEF {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r : ℕ} :
    bfWinningTuple L M N r (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      DuplicatorWinsEF L r M N := by
  rw [duplicatorWinsEF_eq_duplicatorWinsEFPointed]
  exact bfWinningTuple_iff_duplicatorWinsEFPointed

/-- Exact early-break round-resilience evaluator replacing Algorithm 1's existential pool check
with the exact minimax back-and-forth predicate `bfWinningTuple`. -/
noncomputable def exactEFRoundResilience (L : Language.{u, v}) [L.IsRelational]
    (k : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : ℕ :=
  earlyBreakMax
    (fun j ↦ bfWinningTuple L M N j (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) k

/-- At depth cap `k = 0`, `exactEFRoundResilience` returns `0`. -/
@[simp] theorem exactEFRoundResilience_zero (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : exactEFRoundResilience L 0 M N = 0 := by rfl

/-- `exactEFRoundResilience` never exceeds the depth cap `k`. -/
theorem exactEFRoundResilience_le (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : exactEFRoundResilience L k M N ≤ k :=
  earlyBreakMax_le _ k

/-- Early-break characterization of `exactEFRoundResilience`. -/
theorem le_exactEFRoundResilience_iff {r k : ℕ} (hrk : r ≤ k) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    r ≤ exactEFRoundResilience L k M N ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ r →
        bfWinningTuple L M N j (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) :=
  le_earlyBreakMax_iff _ hrk

/-- Unconditional exactness: `exactEFRoundResilience` agrees identically with
`cappedRoundResilience` for every depth cap `k` and pair of structures. -/
theorem exactEFRoundResilience_eq_cappedRoundResilience (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    exactEFRoundResilience L k M N = cappedRoundResilience L k M N := by
  refine le_antisymm ?_ ?_
  · have hle := exactEFRoundResilience_le (L := L) k M N
    rcases Nat.eq_zero_or_pos (exactEFRoundResilience L k M N) with hzero | hpos
    · omega
    · refine le_cappedRoundResilience hle ?_
      have hall := (le_exactEFRoundResilience_iff (L := L) hle M N).mp le_rfl
      exact bfWinningTuple_zero_iff_duplicatorWinsEF.mp
        (hall (exactEFRoundResilience L k M N) hpos le_rfl)
  · have hle : cappedRoundResilience L k M N ≤ k := cappedRoundResilience_le k
    rw [le_exactEFRoundResilience_iff (L := L) hle M N]
    intro j hj1 hjr
    exact bfWinningTuple_zero_iff_duplicatorWinsEF.mpr
      ((duplicatorWinsEF_of_cappedRoundResilience_pos (lt_of_lt_of_le hj1 hjr)).of_le hjr)

end ExactBackAndForth

/-! ### Section 5.3: Budgeted EF Prototype Loss and Combined Logical Loss -/

section LogicalLoss

variable {L : Language.{u, v}} [L.IsRelational]

/-- **Single-Prototype Normalized EF Loss**:
$\frac{k - r^*(G, B; k)}{k}$ for $k > 0$ (and $0$ at $k = 0$). -/
noncomputable def singlePrototypeEFLoss (L : Language.{u, v}) [L.IsRelational]
    (k : ℕ) (G : Type w) (B : Type w') [L.Structure G] [L.Structure B] : ℝ :=
  if k = 0 then 0 else ((k : ℝ) - (cappedRoundResilience L k G B : ℝ)) / (k : ℝ)

/-- Definitional unfolding of `singlePrototypeEFLoss`. -/
theorem singlePrototypeEFLoss_def (k : ℕ) (G : Type w) (B : Type w')
    [L.Structure G] [L.Structure B] :
    singlePrototypeEFLoss L k G B =
      if k = 0 then 0 else ((k : ℝ) - (cappedRoundResilience L k G B : ℝ)) / (k : ℝ) := by rfl

/-- At depth cap $k = 0$, `singlePrototypeEFLoss` is $0$. -/
@[simp] theorem singlePrototypeEFLoss_zero (G : Type w) (B : Type w')
    [L.Structure G] [L.Structure B] : singlePrototypeEFLoss L 0 G B = 0 := by rfl

/-- The single-prototype normalized EF loss is always nonnegative. -/
theorem singlePrototypeEFLoss_nonneg (k : ℕ) (G : Type w) (B : Type w')
    [L.Structure G] [L.Structure B] : 0 ≤ singlePrototypeEFLoss L k G B := by
  rw [singlePrototypeEFLoss_def]; split_ifs with hk
  · exact le_rfl
  · exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (cappedRoundResilience_le k)))
      (Nat.cast_nonneg k)

/-- The single-prototype normalized EF loss never exceeds $1$. -/
theorem singlePrototypeEFLoss_le_one (k : ℕ) (G : Type w) (B : Type w')
    [L.Structure G] [L.Structure B] : singlePrototypeEFLoss L k G B ≤ 1 := by
  rw [singlePrototypeEFLoss_def]; split_ifs with hk
  · exact zero_le_one
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)), sub_le_self_iff]
    exact Nat.cast_nonneg _

/-- On identical structures, the single-prototype normalized EF loss vanishes. -/
@[simp] theorem singlePrototypeEFLoss_refl (k : ℕ) (G : Type w) [L.Structure G] :
    singlePrototypeEFLoss L k G G = 0 := by simp [singlePrototypeEFLoss_def]

/-- For $k > 0$, the single-prototype normalized EF loss vanishes iff Duplicator wins
$EF_k(G, B)$. -/
theorem singlePrototypeEFLoss_eq_zero_iff {k : ℕ} (hk : 0 < k)
    (G : Type w) (B : Type w') [L.Structure G] [L.Structure B] :
    singlePrototypeEFLoss L k G B = 0 ↔ DuplicatorWinsEF L k G B := by
  have hkne : k ≠ 0 := Nat.ne_of_gt hk
  simp only [singlePrototypeEFLoss_def, hkne, ↓reduceIte]
  rw [div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr hkne), sub_eq_zero, eq_comm,
    Nat.cast_inj, cappedRoundResilience_eq_self_iff_of_pos hk]

/-- **Prototype-Bank EF Loss $\mathcal{L}_{\mathrm{EF}}(G)$**:
$\mathcal{L}_{\mathrm{EF}}(G) = \min_{i \le M} \frac{k - r^*(G, B_i; k)}{k}$ across a nonempty
finite bank of teacher prototypes `B : Fin (M + 1) → Type w'`. -/
noncomputable def efPrototypeLoss (L : Language.{u, v}) [L.IsRelational]
    (k : ℕ) {M : ℕ} (G : Type w) [L.Structure G]
    (B : Fin (M + 1) → Type w') [∀ i, L.Structure (B i)] : ℝ :=
  ((Finset.univ : Finset (Fin (M + 1))).image fun i ↦ singlePrototypeEFLoss L k G (B i)).min'
    (by simp)

/-- Definitional unfolding of `efPrototypeLoss`. -/
theorem efPrototypeLoss_def (k : ℕ) {M : ℕ} (G : Type w) [L.Structure G]
    (B : Fin (M + 1) → Type w') [∀ i, L.Structure (B i)] :
    efPrototypeLoss L k G B =
      ((Finset.univ : Finset (Fin (M + 1))).image fun i ↦ singlePrototypeEFLoss L k G (B i)).min'
        (by simp) := by rfl

/-- The prototype-bank EF loss is bounded above by the EF loss against each prototype `B i`. -/
theorem efPrototypeLoss_le_singlePrototypeEFLoss (k : ℕ) {M : ℕ} (G : Type w) [L.Structure G]
    (B : Fin (M + 1) → Type w') [∀ i, L.Structure (B i)] (i : Fin (M + 1)) :
    efPrototypeLoss L k G B ≤ singlePrototypeEFLoss L k G (B i) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- There exists a prototype `B i` in the bank achieving the minimum `efPrototypeLoss L k G B`. -/
theorem exists_singlePrototypeEFLoss_eq_efPrototypeLoss (k : ℕ) {M : ℕ}
    (G : Type w) [L.Structure G] (B : Fin (M + 1) → Type w') [∀ i, L.Structure (B i)] :
    ∃ i : Fin (M + 1), singlePrototypeEFLoss L k G (B i) = efPrototypeLoss L k G B := by
  have hmem := Finset.min'_mem
    ((Finset.univ : Finset (Fin (M + 1))).image fun i ↦ singlePrototypeEFLoss L k G (B i))
    (by simp)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem; exact ⟨i, hi⟩

/-- The prototype-bank EF loss $\mathcal{L}_{\mathrm{EF}}(G)$ is always nonnegative. -/
theorem efPrototypeLoss_nonneg (k : ℕ) {M : ℕ} (G : Type w) [L.Structure G]
    (B : Fin (M + 1) → Type w') [∀ i, L.Structure (B i)] :
    0 ≤ efPrototypeLoss L k G B := by
  rw [efPrototypeLoss_def, Finset.le_min'_iff]
  intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact singlePrototypeEFLoss_nonneg k G (B i)

/-- The prototype-bank EF loss $\mathcal{L}_{\mathrm{EF}}(G)$ never exceeds $1$. -/
theorem efPrototypeLoss_le_one (k : ℕ) {M : ℕ} (G : Type w) [L.Structure G]
    (B : Fin (M + 1) → Type w') [∀ i, L.Structure (B i)] :
    efPrototypeLoss L k G B ≤ 1 :=
  (efPrototypeLoss_le_singlePrototypeEFLoss k G B 0).trans (singlePrototypeEFLoss_le_one k G (B 0))

/-- For $k > 0$, the prototype-bank EF loss vanishes iff Duplicator wins $EF_k(G, B_i)$ against
at least one prototype $B_i$ in the bank. -/
theorem efPrototypeLoss_eq_zero_iff {k : ℕ} (hk : 0 < k) {M : ℕ}
    (G : Type w) [L.Structure G] (B : Fin (M + 1) → Type w') [∀ i, L.Structure (B i)] :
    efPrototypeLoss L k G B = 0 ↔ ∃ i : Fin (M + 1), DuplicatorWinsEF L k G (B i) := by
  constructor
  · intro hzero
    obtain ⟨i, hi⟩ := exists_singlePrototypeEFLoss_eq_efPrototypeLoss (L := L) k G B
    exact ⟨i, (singlePrototypeEFLoss_eq_zero_iff hk G (B i)).mp (by rw [hi, hzero])⟩
  · rintro ⟨i, hwin⟩
    have hle := efPrototypeLoss_le_singlePrototypeEFLoss (L := L) k G B i
    rw [(singlePrototypeEFLoss_eq_zero_iff hk G (B i)).mpr hwin] at hle
    exact le_antisymm hle (efPrototypeLoss_nonneg k G B)

/-- When every prototype `B i` models `T` and `0 < k`, vanishing prototype-bank EF loss implies
that `G` wins the Extension-Probe game $\mathrm{EP}_k(T)$. -/
theorem efPrototypeLoss_eq_zero_imp_extensionProbeWins {k : ℕ} (hk : 0 < k) {M : ℕ}
    {T : L.Theory} (G : Type w) [L.Structure G]
    (B : Fin (M + 1) → Type w) [∀ i, L.Structure (B i)]
    (hB : ∀ i : Fin (M + 1), (B i) ⊨ T) (hzero : efPrototypeLoss L k G B = 0) :
    ExtensionProbeWins L k T G := by
  obtain ⟨i, hwin⟩ := (efPrototypeLoss_eq_zero_iff hk G B).mp hzero
  exact extensionProbeWins_iff.mpr ⟨B i, inferInstance, hB i, hwin⟩

/-- **Combined Logical Loss $\mathcal{L}_{\mathrm{logical}}(G)$**:
$\mathcal{L}_{\mathrm{logical}}(G) = \lambda_{\mathrm{EF}} \mathcal{L}_{\mathrm{EF}}(G) +
\sum_{p \in \mathcal{P}} \lambda_p \mathcal{L}_p(G)$ combining the prototype-bank EF loss with
weighted structure-aware property-certificate penalties $\mathcal{L}_p(G)$. -/
noncomputable def logicalLoss (L : Language.{u, v}) [L.IsRelational]
    (k : ℕ) {M : ℕ} {P : Type*} [Fintype P] (G : Type w) [instG : L.Structure G]
    (B : Fin (M + 1) → Type w') [∀ i, L.Structure (B i)]
    (wEF : ℝ) (wCert : P → ℝ) (certLoss : P → (Σ V : Type w, L.Structure V) → ℝ) : ℝ :=
  wEF * efPrototypeLoss L k G B + ∑ p : P, wCert p * certLoss p ⟨G, instG⟩

/-- Definitional unfolding of `logicalLoss`. -/
theorem logicalLoss_def (k : ℕ) {M : ℕ} {P : Type*} [Fintype P] (G : Type w)
    [instG : L.Structure G] (B : Fin (M + 1) → Type w') [∀ i, L.Structure (B i)]
    (wEF : ℝ) (wCert : P → ℝ) (certLoss : P → (Σ V : Type w, L.Structure V) → ℝ) :
    logicalLoss L k G B wEF wCert certLoss =
      wEF * efPrototypeLoss L k G B + ∑ p : P, wCert p * certLoss p ⟨G, instG⟩ := by rfl

/-- When the EF weight, certificate weights, and certificate penalties are nonnegative,
`logicalLoss` is nonnegative. -/
theorem logicalLoss_nonneg (k : ℕ) {M : ℕ} {P : Type*} [Fintype P]
    (G : Type w) [instG : L.Structure G] (B : Fin (M + 1) → Type w') [∀ i, L.Structure (B i)]
    {wEF : ℝ} {wCert : P → ℝ} {certLoss : P → (Σ V : Type w, L.Structure V) → ℝ}
    (hwEF : 0 ≤ wEF) (hwCert : ∀ p : P, 0 ≤ wCert p)
    (hCert : ∀ p : P, 0 ≤ certLoss p ⟨G, instG⟩) :
    0 ≤ logicalLoss L k G B wEF wCert certLoss :=
  add_nonneg (mul_nonneg hwEF (efPrototypeLoss_nonneg k G B))
    (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hwCert p) (hCert p))

/-- For $k > 0$, positive loss weights, and nonnegative certificate penalties, `logicalLoss`
vanishes iff Duplicator wins $EF_k(G, B_i)$ against some prototype $B_i$ and all certificate
penalties vanish. -/
theorem logicalLoss_eq_zero_iff {k : ℕ} (hk : 0 < k) {M : ℕ} {P : Type*} [Fintype P]
    (G : Type w) [instG : L.Structure G] (B : Fin (M + 1) → Type w') [∀ i, L.Structure (B i)]
    {wEF : ℝ} {wCert : P → ℝ} {certLoss : P → (Σ V : Type w, L.Structure V) → ℝ}
    (hwEF : 0 < wEF) (hwCert : ∀ p : P, 0 < wCert p)
    (hCert : ∀ p : P, 0 ≤ certLoss p ⟨G, instG⟩) :
    logicalLoss L k G B wEF wCert certLoss = 0 ↔
      (∃ i : Fin (M + 1), DuplicatorWinsEF L k G (B i)) ∧
        ∀ p : P, certLoss p ⟨G, instG⟩ = 0 := by
  have h1 : 0 ≤ wEF * efPrototypeLoss L k G B :=
    mul_nonneg hwEF.le (efPrototypeLoss_nonneg k G B)
  have h2 : 0 ≤ ∑ p : P, wCert p * certLoss p ⟨G, instG⟩ :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hwCert p).le (hCert p)
  rw [logicalLoss_def, add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero,
    or_iff_right hwEF.ne', efPrototypeLoss_eq_zero_iff hk G B,
    Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ mul_nonneg (hwCert p).le (hCert p)]
  refine and_congr_right' ⟨fun h p ↦ ?_, fun h p _ ↦ by simp [h p]⟩
  exact (mul_eq_zero.mp (h p (Finset.mem_univ p))).resolve_left (hwCert p).ne'

/-- When every prototype `B i` models `T`, `0 < k`, `0 < wEF`, `0 < wCert p`, and
`0 ≤ certLoss p ⟨G, instG⟩`, vanishing `logicalLoss` implies both `ExtensionProbeWins L k T G`
and vanishing of all certificate penalties. -/
theorem logicalLoss_eq_zero_imp_extensionProbeWins {k : ℕ} (hk : 0 < k) {M : ℕ} {P : Type*}
    [Fintype P] {T : L.Theory} (G : Type w) [instG : L.Structure G]
    (B : Fin (M + 1) → Type w) [∀ i, L.Structure (B i)]
    {wEF : ℝ} {wCert : P → ℝ} {certLoss : P → (Σ V : Type w, L.Structure V) → ℝ}
    (hwEF : 0 < wEF) (hwCert : ∀ p : P, 0 < wCert p)
    (hCert : ∀ p : P, 0 ≤ certLoss p ⟨G, instG⟩)
    (hB : ∀ i : Fin (M + 1), (B i) ⊨ T)
    (hzero : logicalLoss L k G B wEF wCert certLoss = 0) :
    ExtensionProbeWins L k T G ∧ ∀ p : P, certLoss p ⟨G, instG⟩ = 0 := by
  obtain ⟨⟨i, hwin⟩, hcert0⟩ :=
    (logicalLoss_eq_zero_iff hk G B hwEF hwCert hCert).mp hzero
  exact ⟨extensionProbeWins_iff.mpr ⟨B i, inferInstance, hB i, hwin⟩, hcert0⟩

end LogicalLoss

/-! ### Concrete Instantiation on Section 7.4 Digraph Exemplars -/

section DigraphInstantiation

/-- At cap `k = 3`, the exact EF round-resilience between `Digraph.directedCycle n` and
`bidirectedCycle m` (`3 ≤ n`, `3 ≤ m`) is `1`. -/
theorem cappedRoundResilience_directedCycle_bidirectedCycle {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    @cappedRoundResilience Language.graph _ 3 (Fin n) (Fin m)
      (digraphStructure (Digraph.directedCycle n)) (digraphStructure (bidirectedCycle m)) = 1 := by
  have hwin1 : @DuplicatorWinsEF Language.graph _ 1 (Fin n) (Fin m)
      (digraphStructure (Digraph.directedCycle n)) (digraphStructure (bidirectedCycle m)) :=
    (@duplicatorWinsEF_iff Language.graph _ (Fin n) (Fin m)
      (digraphStructure (Digraph.directedCycle n)) (digraphStructure (bidirectedCycle m)) 1).mpr
      (nonempty_efStrategy_one_directedCycle_bidirectedCycle (by omega) (by omega))
  have hwin0 : @DuplicatorWinsEF Language.graph _ 0 (Fin n) (Fin m)
      (digraphStructure (Digraph.directedCycle n)) (digraphStructure (bidirectedCycle m)) :=
    @DuplicatorWinsEF.zero_of_wins Language.graph _ (Fin n) (Fin m)
      (digraphStructure (Digraph.directedCycle n)) (digraphStructure (bidirectedCycle m)) 1 hwin1
  rw [@cappedRoundResilience_eq_iff Language.graph _ (Fin n) (Fin m)
    (digraphStructure (Digraph.directedCycle n)) (digraphStructure (bidirectedCycle m))
    1 3 hwin0 (by omega)]
  refine ⟨hwin1, fun _ hwin2 ↦ ?_⟩
  exact (isEmpty_efStrategy_two_directedCycle_bidirectedCycle hn hm).false
    (Classical.choice ((@duplicatorWinsEF_iff Language.graph _ (Fin n) (Fin m)
      (digraphStructure (Digraph.directedCycle n)) (digraphStructure (bidirectedCycle m)) 2).mp
      hwin2))

/-- At cap `k = 3`, the single-prototype normalized EF loss between `Digraph.directedCycle n`
and `bidirectedCycle m` (`3 ≤ n`, `3 ≤ m`) equals `2 / 3`. -/
theorem singlePrototypeEFLoss_directedCycle_bidirectedCycle {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    @singlePrototypeEFLoss Language.graph _ 3 (Fin n) (Fin m)
      (digraphStructure (Digraph.directedCycle n))
      (digraphStructure (bidirectedCycle m)) = (2 : ℝ) / 3 := by
  rw [@singlePrototypeEFLoss_def Language.graph _ 3 (Fin n) (Fin m)
    (digraphStructure (Digraph.directedCycle n)) (digraphStructure (bidirectedCycle m)),
    cappedRoundResilience_directedCycle_bidirectedCycle hn hm]
  norm_num

/-- Extracts the canonical directed graph carried by a `Language.graph`-structure. -/
def structureToDigraph (S : Σ V : Type w, Language.graph.Structure V) : Digraph S.1 where
  Adj u v := @Structure.RelMap Language.graph S.1 S.2 2 Language.adj ![u, v]

/-- Applying `structureToDigraph` to `digraphStructure D` recovers `D` identically. -/
@[simp] theorem structureToDigraph_digraphStructure {V : Type w} (D : Digraph V) :
    structureToDigraph ⟨V, digraphStructure D⟩ = D := by rfl

/-- Concrete two-certificate reliability penalty on `Language.graph`-structures:
- index `0`: `0` if finite with `HasMinInOutDegreeTwo`, else `1`;
- index `1`: `1` if the digraph contains a directed bridge (`IsDirectedBridge`), else `0`. -/
noncomputable def digraphReliabilityCertLoss :
    Fin 2 → (Σ V : Type, Language.graph.Structure V) → ℝ
  | ⟨0, _⟩, S => by
      classical
      exact if ∃ h : Fintype S.1, @HasMinInOutDegreeTwo S.1 h (structureToDigraph S) then 0 else 1
  | ⟨1, _⟩, S => by
      classical
      exact if ∃ e : S.1 × S.1, IsDirectedBridge (structureToDigraph S) e then 1 else 0

/-- Both digraph reliability certificate penalties are nonnegative. -/
theorem digraphReliabilityCertLoss_nonneg (p : Fin 2)
    (S : Σ V : Type, Language.graph.Structure V) :
    0 ≤ digraphReliabilityCertLoss p S := by
  classical fin_cases p <;> dsimp [digraphReliabilityCertLoss] <;> split_ifs <;> norm_num

/-- On `bidirectedCycle 3`, both reliability certificate penalties vanish. -/
theorem digraphReliabilityCertLoss_bidirectedCycle_three (p : Fin 2) :
    digraphReliabilityCertLoss p ⟨Fin 3, digraphStructure (bidirectedCycle 3)⟩ = 0 := by
  classical
  fin_cases p
  · dsimp [digraphReliabilityCertLoss]; split_ifs with h
    · rfl
    · exact absurd ⟨inferInstance, hasMinInOutDegreeTwo_bidirectedCycle (by decide)⟩ h
  · dsimp [digraphReliabilityCertLoss]; split_ifs with h
    · rcases h with ⟨e, he⟩; exact absurd he (not_isDirectedBridge_bidirectedCycle (by decide) e)
    · rfl

/-- On `Digraph.directedCycle 3`, both reliability certificate penalties equal `1`. -/
theorem digraphReliabilityCertLoss_directedCycle_three (p : Fin 2) :
    digraphReliabilityCertLoss p ⟨Fin 3, digraphStructure (Digraph.directedCycle 3)⟩ = 1 := by
  classical
  fin_cases p
  · dsimp [digraphReliabilityCertLoss]; split_ifs with h
    · rcases h with ⟨hfin, hmin⟩
      rw [Subsingleton.elim hfin (Fin.fintype 3)] at hmin
      exact absurd hmin (not_hasMinInOutDegreeTwo_directedCycle (n := 3) (by decide))
    · rfl
  · dsimp [digraphReliabilityCertLoss]; split_ifs with h
    · rfl
    · refine absurd ⟨((0 : Fin 3), (1 : Fin 3)), ?_⟩ h
      exact isDirectedBridge_directedCycle (by decide) (by rw [Digraph.directedCycle_adj]; decide)

/-- Concrete zero-loss evaluation: with 1-prototype bank `B 0 = bidirectedCycle 3`, unit weights,
and `digraphReliabilityCertLoss` at depth cap `k = 3`, `bidirectedCycle 3` achieves loss `0`. -/
theorem logicalLoss_bidirectedCycle_three_eq_zero :
    @logicalLoss Language.graph _ 3 0 (Fin 2) _ (Fin 3) (digraphStructure (bidirectedCycle 3))
      (fun _ : Fin 1 ↦ Fin 3) (fun _ ↦ digraphStructure (bidirectedCycle 3))
      1 (fun _ ↦ 1) digraphReliabilityCertLoss = 0 := by
  let : Language.graph.Structure (Fin 3) := digraphStructure (bidirectedCycle 3)
  let : ∀ _ : Fin 1, Language.graph.Structure (Fin 3) :=
    fun _ ↦ digraphStructure (bidirectedCycle 3)
  rw [logicalLoss_eq_zero_iff (by omega : 0 < 3) (Fin 3) (fun _ : Fin 1 ↦ Fin 3)
    zero_lt_one (fun _ ↦ zero_lt_one) (fun p ↦ digraphReliabilityCertLoss_nonneg p _)]
  exact ⟨⟨0, DuplicatorWinsEF.refl 3 (Fin 3)⟩, digraphReliabilityCertLoss_bidirectedCycle_three⟩

/-- Concrete positive-loss evaluation: with 1-prototype bank `B 0 = bidirectedCycle 3`, unit
weights, and `digraphReliabilityCertLoss` at depth cap `k = 3`, `Digraph.directedCycle 3` incurs
logical loss `2 / 3 + 2 = 8 / 3`. -/
theorem logicalLoss_directedCycle_three_eq :
    @logicalLoss Language.graph _ 3 0 (Fin 2) _ (Fin 3)
      (digraphStructure (Digraph.directedCycle 3))
      (fun _ : Fin 1 ↦ Fin 3) (fun _ ↦ digraphStructure (bidirectedCycle 3))
      1 (fun _ ↦ 1) digraphReliabilityCertLoss = (8 : ℝ) / 3 := by
  have hef : @efPrototypeLoss Language.graph _ 3 0 (Fin 3)
      (digraphStructure (Digraph.directedCycle 3))
      (fun _ : Fin 1 ↦ Fin 3) (fun _ ↦ digraphStructure (bidirectedCycle 3)) = (2 : ℝ) / 3 := by
    obtain ⟨i, hi⟩ := @exists_singlePrototypeEFLoss_eq_efPrototypeLoss Language.graph _ 3 0
      (Fin 3) (digraphStructure (Digraph.directedCycle 3))
      (fun _ : Fin 1 ↦ Fin 3) (fun _ ↦ digraphStructure (bidirectedCycle 3))
    rw [← hi]
    exact singlePrototypeEFLoss_directedCycle_bidirectedCycle (n := 3) (m := 3)
      (by decide) (by decide)
  rw [@logicalLoss_def Language.graph _ 3 0 (Fin 2) _ (Fin 3)
    (digraphStructure (Digraph.directedCycle 3))
    (fun _ : Fin 1 ↦ Fin 3) (fun _ ↦ digraphStructure (bidirectedCycle 3)),
    hef, Fin.sum_univ_two,
    digraphReliabilityCertLoss_directedCycle_three 0,
    digraphReliabilityCertLoss_directedCycle_three 1]
  norm_num

/-- On the single-bridge exemplar `Digraph.directedCycle 3`, the combined logical loss is strictly
positive. -/
theorem logicalLoss_directedCycle_three_pos :
    0 < @logicalLoss Language.graph _ 3 0 (Fin 2) _ (Fin 3)
      (digraphStructure (Digraph.directedCycle 3))
      (fun _ : Fin 1 ↦ Fin 3) (fun _ ↦ digraphStructure (bidirectedCycle 3))
      1 (fun _ ↦ 1) digraphReliabilityCertLoss := by
  rw [logicalLoss_directedCycle_three_eq]; norm_num

end DigraphInstantiation

end Papers.arxiv_2510_22824
