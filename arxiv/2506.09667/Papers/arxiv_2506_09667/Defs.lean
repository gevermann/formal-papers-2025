module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Goedgebeur, Jorik Jooken, Michiel
   Provoost, Carol T. Zamfirescu, "On a conjecture of Faudree and Schelp", arXiv:2506.09667,
   https://arxiv.org/abs/2506.09667v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HamiltonianConnected
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.NumberTheory.Real.Irrational

/-!
# Core Definitions, Conjecture 1, Figure 1, and Open Questions (`arXiv:2506.09667`)

This module formalizes the path-order property $\mathfrak{P}_k$, the Faudree–Schelp Conjecture,
the smallest 8-vertex counterexamples of Figure 1, and the concluding open questions of
Jan Goedgebeur, Jorik Jooken, Michiel Provoost, and Carol T. Zamfirescu,
*On a conjecture of Faudree and Schelp* (`arXiv:2506.09667v1`), under standard Lean axioms:

1. **Path-order property $\mathfrak{P}_k$ and cycle consequences**: `HasPathOfOrder`,
   equivalence with `SimpleGraph.IsHamiltonianConnected` at `Fintype.card V`, and Thomassen's
   observation that $\mathfrak{P}_\ell$ (`3 ≤ ℓ`) forces every edge to lie on an `ℓ`-cycle and
   `ℓ ∈ G.cycleSpectrum`.
2. **Faudree–Schelp Conjecture**: `FaudreeSchelpConjectureFor` and `FaudreeSchelpConjecture`,
   together with equivalences to the $\mathfrak{P}_k$ formulation and integer bounds.
3. **Smallest 8-vertex counterexamples**: `fig1Graph b₁ b₂`.
4. **Concluding open questions**: `Question1`, `Question1Literal`, `question1Literal_true`, and
   `Question2`.

## Main declarations

* `Papers.arxiv_2506_09667.HasPathOfOrder`,
  `Papers.arxiv_2506_09667.hasPathOfOrder_card_iff_isHamiltonianConnected`,
  `Papers.arxiv_2506_09667.HasPathOfOrder.exists_isCycle_mem_edges`,
  `Papers.arxiv_2506_09667.HasPathOfOrder.mem_cycleSpectrum`.
* `Papers.arxiv_2506_09667.FaudreeSchelpConjectureFor`,
  `Papers.arxiv_2506_09667.FaudreeSchelpConjecture`.
* `Papers.arxiv_2506_09667.fig1Graph`.
* `Papers.arxiv_2506_09667.Question1Literal`,
  `Papers.arxiv_2506_09667.question1Literal_true`,
  `Papers.arxiv_2506_09667.Question1`, `Papers.arxiv_2506_09667.Question2`.

## Source correspondence

* Section 1 (`revision.tex:110-125`): `HasPathOfOrder`, `FaudreeSchelpConjectureFor`,
  `FaudreeSchelpConjecture`, `HasPathOfOrder.exists_isCycle_mem_edges`.
* Figure 1 (`\label{fig:smallest}`, `revision.tex:143-180`): `fig1Graph`.
* Section 4 (`\label{sec:conclusion}`, `revision.tex:2154-2163`):
  `HasPathOfOrder.mem_cycleSpectrum`, `Question1Literal`, `question1Literal_true`, `Question1`,
  `Question2`.

## Formalization Notes

* Section 4, first question (`revision.tex:2154-2156`, `arXiv:2506.09667v1`): allowing equal
  irrational endpoints `r₁ = r₂ ∈ [2/3, 1)` (such as `r₁ = r₂ = √2 / 2`) makes the integer range
  `r₁ * n ≤ k ≤ r₂ * n` empty for every `n ≥ 1`, rendering the unguarded literal statement
  `Question1Literal` vacuously true (`question1Literal_true`). `Question1` includes the
  non-emptiness condition `∀ M : ℕ, ∃ n ≥ M, ∃ k : ℕ, r₁ * n ≤ k ∧ k ≤ r₂ * n` (which holds
  whenever `r₁ < r₂` or `r₁ = r₂ ∈ ℚ`).
-/

public section

namespace Papers.arxiv_2506_09667

open Finset Function SimpleGraph

/-! ### 1. Property $\mathfrak{P}_k$, Cycle Consequences, and the Faudree–Schelp Conjecture -/

section PropertyP

variable {V W : Type*}

/-- A simple graph `G` has property $\mathfrak{P}_k$ (`HasPathOfOrder G k`) if for every pair of
distinct vertices `u ≠ v` in `G` there exists a simple `u`–`v` path with `k` vertices
(equivalently, of edge length `k - 1` when `1 ≤ k`). -/
def HasPathOfOrder (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧ p.support.length = k

/-- Definitional expansion of `HasPathOfOrder`. -/
theorem hasPathOfOrder_def (G : SimpleGraph V) (k : ℕ) :
    HasPathOfOrder G k =
      ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧ p.support.length = k := by rfl

@[simp]
theorem hasPathOfOrder_zero_iff {G : SimpleGraph V} :
    HasPathOfOrder G 0 ↔ Subsingleton V := by
  refine ⟨fun h ↦ ⟨fun u v ↦ ?_⟩, fun h u v huv ↦ (huv (Subsingleton.elim u v)).elim⟩
  by_contra huv
  obtain ⟨p, _, hlen⟩ := h huv
  have := p.length_support
  omega

@[simp]
theorem hasPathOfOrder_one_iff {G : SimpleGraph V} :
    HasPathOfOrder G 1 ↔ Subsingleton V := by
  refine ⟨fun h ↦ ⟨fun u v ↦ ?_⟩, fun h u v huv ↦ (huv (Subsingleton.elim u v)).elim⟩
  by_contra huv
  obtain ⟨p, _, hlen⟩ := h huv
  cases p with
  | nil => exact huv rfl
  | cons _ q =>
    have := q.length_support
    simp only [Walk.support_cons, List.length_cons] at hlen
    omega

/-- Edge-length characterization of `HasPathOfOrder G (k + 1)` for `k ≥ 0`. -/
theorem hasPathOfOrder_succ_iff {G : SimpleGraph V} {k : ℕ} :
    HasPathOfOrder G (k + 1) ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧ p.length = k := by
  simp only [HasPathOfOrder, Walk.length_support, Nat.add_right_cancel_iff]

/-- Spanning-subgraph monotonicity of `HasPathOfOrder`. -/
theorem HasPathOfOrder.mono {G H : SimpleGraph V} {k : ℕ} (hle : G ≤ H)
    (hG : HasPathOfOrder G k) : HasPathOfOrder H k := by
  intro u v huv
  obtain ⟨p, hp, hlen⟩ := hG huv
  exact ⟨p.mapLe hle, hp.mapLe hle, by rw [Walk.support_map, List.length_map, hlen]⟩

/-- Graph isomorphisms preserve and reflect `HasPathOfOrder`. -/
theorem hasPathOfOrder_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    HasPathOfOrder G k ↔ HasPathOfOrder H k := by
  refine ⟨fun hG u v huv ↦ ?_, fun hH u v huv ↦ ?_⟩
  · obtain ⟨p, hp, hlen⟩ := hG (e.symm.injective.ne huv)
    refine ⟨(p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v), ?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact hp.map e.injective
    · rw [Walk.support_copy, Walk.support_map, List.length_map, hlen]
  · obtain ⟨p, hp, hlen⟩ := hH (e.injective.ne huv)
    refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v), ?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact hp.map e.symm.injective
    · rw [Walk.support_copy, Walk.support_map, List.length_map, hlen]

/-- On a finite vertex type `V`, property $\mathfrak{P}_{|V|}$ holds if and only if `G` is
Hamiltonian-connected (`revision.tex:115`). -/
theorem hasPathOfOrder_card_iff_isHamiltonianConnected [Fintype V] {G : SimpleGraph V} :
    HasPathOfOrder G (Fintype.card V) ↔ G.IsHamiltonianConnected := by
  classical
  rw [SimpleGraph.isHamiltonianConnected_iff_walkIsHamiltonian]
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨p, hp, hlen⟩ := h huv
    refine ⟨p, (Walk.isHamiltonian_iff_isPath_and_length_eq).mpr ⟨hp, ?_⟩⟩
    have := p.length_support
    omega
  · obtain ⟨p, hp⟩ := h u v huv
    exact ⟨p, hp.isPath, hp.length_support⟩

private lemma end_start_notMem_edges_of_two_le {G : SimpleGraph V} :
    ∀ {u v : V} {p : G.Walk u v}, p.IsPath → 2 ≤ p.length → s(v, u) ∉ p.edges
  | _, _, Walk.nil, _, hlen => by simp at hlen
  | _, _, Walk.cons _ Walk.nil, _, hlen => by simp at hlen
  | u, v, Walk.cons _ (Walk.cons _ r), hp, _ => by
    intro hmem
    have hnd := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | heq | hrest
    · rcases Sym2.eq_iff.mp heq with ⟨hvu, _⟩ | ⟨hvw1, _⟩
      · exact hnd.1 (.inr (hvu ▸ Walk.end_mem_support r))
      · exact hnd.2.1 (hvw1 ▸ Walk.end_mem_support r)
    · rcases Sym2.eq_iff.mp heq with ⟨_, huw2⟩ | ⟨_, huw1⟩
      · exact hnd.1 (.inr (huw2 ▸ Walk.start_mem_support r))
      · exact hnd.1 (.inl huw1)
    · rw [Sym2.eq_swap] at hrest
      exact hnd.1 (.inr (Walk.fst_mem_support_of_mem_edges r hrest))

/-- For `3 ≤ ℓ`, if `G` satisfies $\mathfrak{P}_\ell`, then every edge of `G` is contained in a
simple cycle of length `ℓ` (`revision.tex:124`). -/
theorem HasPathOfOrder.exists_isCycle_mem_edges {G : SimpleGraph V} {ℓ : ℕ}
    (hP : HasPathOfOrder G ℓ) (hℓ : 3 ≤ ℓ) {u v : V} (hadj : G.Adj u v) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = ℓ ∧ s(u, v) ∈ c.edges := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
  obtain ⟨p, hp, hlen⟩ := (hasPathOfOrder_succ_iff.mp hP) hadj.symm.ne
  have hnotmem : s(u, v) ∉ p.edges :=
    end_start_notMem_edges_of_two_le hp (by omega)
  exact ⟨Walk.cons hadj p, (Walk.cons_isCycle_iff p hadj).mpr ⟨hp, hnotmem⟩,
    by simp [hlen], List.mem_cons_self⟩

/-- For `3 ≤ ℓ` on a nontrivial graph `G`, property $\mathfrak{P}_\ell$ implies
`ℓ ∈ G.cycleSpectrum` (`revision.tex:2160`). -/
theorem HasPathOfOrder.mem_cycleSpectrum [Nontrivial V] {G : SimpleGraph V} {ℓ : ℕ}
    (hP : HasPathOfOrder G ℓ) (hℓ : 3 ≤ ℓ) : ℓ ∈ G.cycleSpectrum := by
  rw [SimpleGraph.mem_cycleSpectrum_iff]
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
  obtain ⟨p, _, hlen⟩ := (hasPathOfOrder_succ_iff.mp hP) huv
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj _ =>
    obtain ⟨c, hc, hclen, _⟩ := hP.exists_isCycle_mem_edges (by omega) hadj
    exact ⟨u, c, hc, hclen⟩

/-- The Faudree–Schelp Conjecture specialized to a finite graph `G` (`revision.tex:111-113`): if
`G` is Hamiltonian-connected on `n = Fintype.card V` vertices, then every pair of distinct
vertices is joined by a simple path of length `k` for every integer `k` with
`n / 2 ≤ k ≤ n - 1`. -/
def FaudreeSchelpConjectureFor [Fintype V] (G : SimpleGraph V) : Prop :=
  G.IsHamiltonianConnected →
    ∀ k : ℕ, (Fintype.card V : ℝ) / 2 ≤ (k : ℝ) → (k : ℝ) ≤ (Fintype.card V : ℝ) - 1 →
      ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧ p.length = k

/-- Definitional expansion of `FaudreeSchelpConjectureFor`. -/
theorem faudreeSchelpConjectureFor_def [Fintype V] (G : SimpleGraph V) :
    FaudreeSchelpConjectureFor G =
      (G.IsHamiltonianConnected →
        ∀ k : ℕ, (Fintype.card V : ℝ) / 2 ≤ (k : ℝ) → (k : ℝ) ≤ (Fintype.card V : ℝ) - 1 →
          ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧ p.length = k) := by rfl

/-- Integer-arithmetic characterization of `FaudreeSchelpConjectureFor` avoiding real division. -/
theorem faudreeSchelpConjectureFor_iff_nat [Fintype V] {G : SimpleGraph V} :
    FaudreeSchelpConjectureFor G ↔
      (G.IsHamiltonianConnected →
        ∀ k : ℕ, Fintype.card V ≤ 2 * k → k + 1 ≤ Fintype.card V →
          HasPathOfOrder G (k + 1)) := by
  simp only [FaudreeSchelpConjectureFor, hasPathOfOrder_succ_iff]
  have h2pos : (0 : ℝ) < 2 := zero_lt_two
  refine ⟨fun h hhc k h1 h2 ↦ h hhc k ?_ ?_, fun h hhc k h1 h2 ↦ h hhc k ?_ ?_⟩
  · rw [div_le_iff₀ h2pos, mul_comm]
    exact_mod_cast h1
  · rw [le_sub_iff_add_le]
    exact_mod_cast h2
  · rw [div_le_iff₀ h2pos, mul_comm] at h1
    exact_mod_cast h1
  · rw [le_sub_iff_add_le] at h2
    exact_mod_cast h2

/-- Equivalence between `FaudreeSchelpConjectureFor` and the $\mathfrak{P}_k$ formulation on
`n / 2 + 1 ≤ k ≤ n` (`revision.tex:115`). -/
theorem faudreeSchelpConjectureFor_iff_hasPathOfOrder [Fintype V] {G : SimpleGraph V} :
    FaudreeSchelpConjectureFor G ↔
      (G.IsHamiltonianConnected →
        ∀ k : ℕ, (Fintype.card V : ℝ) / 2 + 1 ≤ (k : ℝ) → k ≤ Fintype.card V →
          HasPathOfOrder G k) := by
  rw [faudreeSchelpConjectureFor_iff_nat]
  have h2pos : (0 : ℝ) < 2 := zero_lt_two
  refine ⟨fun h hhc k hk1 hk2 ↦ ?_, fun h hhc k hk1 hk2 ↦ ?_⟩
  · have h0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) / 2 := div_nonneg (Nat.cast_nonneg _) h2pos.le
    have h1le : ((1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      simpa only [Nat.cast_one] using le_trans (le_add_of_nonneg_left h0) hk1
    have hk_pos : 1 ≤ k := Nat.cast_le.mp h1le
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    refine h hhc m ?_ hk2
    have hdiv : (Fintype.card V : ℝ) / 2 ≤ (m : ℝ) := by
      push_cast at hk1
      exact le_of_add_le_add_right hk1
    rw [div_le_iff₀ h2pos, mul_comm] at hdiv
    exact_mod_cast hdiv
  · refine h hhc (k + 1) ?_ hk2
    have hdiv : (Fintype.card V : ℝ) / 2 ≤ (k : ℝ) := by
      rw [div_le_iff₀ h2pos, mul_comm]
      exact_mod_cast hk1
    push_cast
    exact add_le_add hdiv le_rfl

/-- Graph isomorphisms preserve and reflect `FaudreeSchelpConjectureFor`. -/
theorem faudreeSchelpConjectureFor_iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    FaudreeSchelpConjectureFor G ↔ FaudreeSchelpConjectureFor H := by
  simp only [faudreeSchelpConjectureFor_iff_nat, Fintype.card_congr e.toEquiv,
    e.isHamiltonianConnected_iff, hasPathOfOrder_iff_of_iso e]

/-- **Conjecture 1 (Faudree and Schelp, 1976)** (`revision.tex:111-113`): every finite
Hamiltonian-connected graph `G` on `n` vertices has a simple `u`–`v` path of length `k` between
every pair of distinct vertices `u ≠ v` for every integer `k` with `n / 2 ≤ k ≤ n - 1`. -/
def FaudreeSchelpConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), FaudreeSchelpConjectureFor G

/-- Definitional expansion of `FaudreeSchelpConjecture`. -/
theorem faudreeSchelpConjecture_def :
    FaudreeSchelpConjecture =
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), FaudreeSchelpConjectureFor G := by rfl

/-- Universe-polymorphic equivalence for `FaudreeSchelpConjecture`. -/
theorem faudreeSchelpConjecture_iff_univ.{u} :
    FaudreeSchelpConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), FaudreeSchelpConjectureFor G := by
  refine ⟨fun h V _ G ↦ ?_, fun h V _ G ↦ ?_⟩
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let iso : G ≃g G.comap e.symm :=
      { toEquiv := e, map_rel_iff' := by simp [e.symm_apply_apply] }
    exact (faudreeSchelpConjectureFor_iff_of_iso iso).mpr (h _ _)
  · let e : V ≃ ULift.{u} (Fin (Fintype.card V)) := (Fintype.equivFin V).trans Equiv.ulift.symm
    let iso : G ≃g G.comap e.symm :=
      { toEquiv := e, map_rel_iff' := by simp [e.symm_apply_apply] }
    exact (faudreeSchelpConjectureFor_iff_of_iso iso).mpr (h _ _)

end PropertyP

/-! ### 2. Smallest 8-Vertex Counterexamples -/

/-- Explicit unordered edge list of the base 12-edge cubic planar graph in Figure 1
(`0..7` correspond to printed labels `1..8` in `revision.tex:148-170`). -/
@[expose] def fig1SolidPairs : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 3),
   (2, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)]

/-- Boolean adjacency predicate for the four 8-vertex graphs in Figure 1,
where `b₁` toggles dashed edge `(2, 7)` (labels `3`–`8`) and `b₂` toggles dashed edge `(3, 6)`
(labels `4`–`7`). -/
@[expose] def fig1Adj (b₁ b₂ : Bool) (u v : Fin 8) : Bool :=
  fig1SolidPairs.any (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) ||
    (b₁ && ((u == 2 && v == 7) || (u == 7 && v == 2))) ||
    (b₂ && ((u == 3 && v == 6) || (u == 6 && v == 3)))

/-- The 8-vertex graph family depicted in Figure 1 (`\label{fig:smallest}`,
`revision.tex:143-180`), parameterized by the presence `b₁` of dashed edge `2`–`7` (labels `3`–`8`)
and `b₂` of dashed edge `3`–`6` (labels `4`–`7`). -/
def fig1Graph (b₁ b₂ : Bool) : SimpleGraph (Fin 8) where
  Adj u v := fig1Adj b₁ b₂ u v = true
  symm := ⟨by intro u v; revert u v b₁ b₂; decide⟩
  loopless := ⟨by intro u; revert u b₁ b₂; decide⟩

@[simp]
theorem fig1Graph_adj (b₁ b₂ : Bool) (u v : Fin 8) :
    (fig1Graph b₁ b₂).Adj u v ↔ fig1Adj b₁ b₂ u v = true := by rfl

/-- Decidability of adjacency in `fig1Graph b₁ b₂`. -/
instance instDecidableRelFig1GraphAdj (b₁ b₂ : Bool) : DecidableRel (fig1Graph b₁ b₂).Adj :=
  fun u v ↦ decidable_of_iff (fig1Adj b₁ b₂ u v = true) (fig1Graph_adj b₁ b₂ u v).symm

/-- Monotonicity of `fig1Graph` in the two dashed-edge flags. -/
theorem fig1Graph_mono {b₁ b₁' b₂ b₂' : Bool} (h₁ : b₁ ≤ b₁') (h₂ : b₂ ≤ b₂') :
    fig1Graph b₁ b₂ ≤ fig1Graph b₁' b₂' := by
  intro u v; revert u v b₁ b₁' b₂ b₂'; decide

/-! ### 3. Concluding Open Questions -/

/-- Unguarded literal transcription of the first open question in Section 4
(`revision.tex:2154-2156`), allowing degenerate irrational points `r₁ = r₂ ∈ [2/3, 1)` for which
the interval `[r₁ * n, r₂ * n]` contains no integers `k` for any `n ≥ 1`. -/
def Question1Literal : Prop :=
  ∃ r₁ r₂ : ℝ, (2 : ℝ) / 3 ≤ r₁ ∧ r₁ ≤ r₂ ∧ r₂ < 1 ∧
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V → G.IsHamiltonianConnected →
        ∀ k : ℕ, r₁ * (Fintype.card V : ℝ) ≤ (k : ℝ) →
          (k : ℝ) ≤ r₂ * (Fintype.card V : ℝ) → HasPathOfOrder G k

/-- Definitional expansion of `Question1Literal`. -/
theorem question1Literal_def :
    Question1Literal =
      ∃ r₁ r₂ : ℝ, (2 : ℝ) / 3 ≤ r₁ ∧ r₁ ≤ r₂ ∧ r₂ < 1 ∧
        ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
          N ≤ Fintype.card V → G.IsHamiltonianConnected →
            ∀ k : ℕ, r₁ * (Fintype.card V : ℝ) ≤ (k : ℝ) →
              (k : ℝ) ≤ r₂ * (Fintype.card V : ℝ) → HasPathOfOrder G k := by rfl

/-- Choosing `r₁ = r₂ = √2 / 2 ∈ [2/3, 1)` and `N = 1` satisfies `Question1Literal` vacuously,
because `(√2 / 2) * n = k` has no integer solutions `(n, k)` with `n ≥ 1`. -/
theorem question1Literal_true : Question1Literal := by
  refine ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, ?_, le_rfl, ?_, 1, fun V _ G hN _ k hk1 hk2 ↦ ?_⟩
  · have h : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  · have h : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · exfalso
    have heq : Real.sqrt 2 / 2 * (Fintype.card V : ℝ) = (k : ℝ) := le_antisymm hk1 hk2
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let q : ℚ := (2 * k : ℚ) / (Fintype.card V : ℚ)
    have hrat : (q : ℝ) = Real.sqrt 2 := by
      simp only [q, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, div_eq_iff hn_ne]
      linarith
    exact irrational_sqrt_two ⟨q, hrat⟩

/-- **Question 1** (`revision.tex:2154-2156`, repaired against vacuous irrational `r₁ = r₂`): do
there exist real numbers `r₁, r₂` with `2 / 3 ≤ r₁ ≤ r₂ < 1` such that `[r₁ * n, r₂ * n]` contains
an integer `k` for arbitrarily large `n`, and an order threshold `N` such that every
Hamiltonian-connected graph `G` on `n ≥ N` vertices satisfies $\mathfrak{P}_k$ for all integers `k`
with `r₁ * n ≤ k ≤ r₂ * n`? -/
def Question1 : Prop :=
  ∃ r₁ r₂ : ℝ, (2 : ℝ) / 3 ≤ r₁ ∧ r₁ ≤ r₂ ∧ r₂ < 1 ∧
    (∀ M : ℕ, ∃ n ≥ M, ∃ k : ℕ, r₁ * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ r₂ * (n : ℝ)) ∧
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V → G.IsHamiltonianConnected →
        ∀ k : ℕ, r₁ * (Fintype.card V : ℝ) ≤ (k : ℝ) →
          (k : ℝ) ≤ r₂ * (Fintype.card V : ℝ) → HasPathOfOrder G k

/-- Definitional expansion of `Question1`. -/
theorem question1_def :
    Question1 =
      ∃ r₁ r₂ : ℝ, (2 : ℝ) / 3 ≤ r₁ ∧ r₁ ≤ r₂ ∧ r₂ < 1 ∧
        (∀ M : ℕ, ∃ n ≥ M, ∃ k : ℕ, r₁ * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ r₂ * (n : ℝ)) ∧
        ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
          N ≤ Fintype.card V → G.IsHamiltonianConnected →
            ∀ k : ℕ, r₁ * (Fintype.card V : ℝ) ≤ (k : ℝ) →
              (k : ℝ) ≤ r₂ * (Fintype.card V : ℝ) → HasPathOfOrder G k := by rfl

/-- **Question 2** (`revision.tex:2161-2163`): does there exist a finite Hamiltonian-connected
graph `G` on `n` vertices whose cycle spectrum misses some cycle length `ℓ ≥ 3` in the upper half
`n / 2 ≤ ℓ ≤ n - 1`? (Requiring `3 ≤ ℓ` excludes the trivial non-cycle lengths `ℓ ∈ {1, 2}` for
`n ∈ {2, 3, 4}`.) -/
def Question2 : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    G.IsHamiltonianConnected ∧
      ∃ ℓ : ℕ, 3 ≤ ℓ ∧ (Fintype.card V : ℝ) / 2 ≤ (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ (Fintype.card V : ℝ) - 1 ∧ ℓ ∉ G.cycleSpectrum

/-- Definitional expansion of `Question2`. -/
theorem question2_def :
    Question2 =
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        G.IsHamiltonianConnected ∧
          ∃ ℓ : ℕ, 3 ≤ ℓ ∧ (Fintype.card V : ℝ) / 2 ≤ (ℓ : ℝ) ∧
            (ℓ : ℝ) ≤ (Fintype.card V : ℝ) - 1 ∧ ℓ ∉ G.cycleSpectrum := by rfl

end Papers.arxiv_2506_09667
