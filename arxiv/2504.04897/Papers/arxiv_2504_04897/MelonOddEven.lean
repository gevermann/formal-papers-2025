module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Federico Corò, Giacomo
   Paesani, "The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs",
   arXiv:2504.04897, https://arxiv.org/abs/2504.04897. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04897.EternalVertexCover
public import Papers.arxiv_2504_04897.MelonCover

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Eternal Vertex Cover on Odd and Even Melon Graphs

This module formalizes Subsections 3.1 and 3.2 of T. Calamoneri, F. Corò, and G. Paesani,
*"The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs"*
(`arXiv:2504.04897`):

* **Lemma `lem:elem`** (`oddMelon_isElementaryBipartite`): every odd `k`-melon graph (`k ≥ 2`) is
  elementary bipartite.
* **Theorem `lem:odd`** (`oddMelon_evc_eq_vc`): for an odd `k`-melon graph (`k ≥ 2`),
  `evc(G) = vc(G) = |V(G)| / 2` and `{A, B}` is a minimum eternal vertex cover class.
* **Lemma `le:ciclo_pari`** (`evenTwoMelon_defend_swap` and general `evenPair_defend_swap`):
  swapping an internal and an external even path defends every edge of both paths.
* **Theorem `lem:evenmelon`** (`evenMelon_evc_eq_vc_add_one`): for an even `k`-melon graph
  (`k ≥ 3`), `evc(G) = vc(G) + 1` and `{U_i | i ∈ Fin k}` is a minimum eternal vertex cover class.
-/

public section

namespace Papers.arxiv_2504_04897

open SimpleGraph Set

/-! ### Helper: Perfect matching from an adjacency-preserving involution -/

private def perfectMatchingOfInvolution {V : Type*} {G : SimpleGraph V}
    (σ : V → V) (hinv : ∀ v, σ (σ v) = v) (hadj : ∀ v, G.Adj v (σ v)) : G.Subgraph where
  verts := Set.univ
  Adj u v := v = σ u
  adj_sub h := h ▸ hadj _
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun u v h ↦ by rw [h, hinv]⟩

private lemma isPerfectMatching_of_involution {V : Type*} {G : SimpleGraph V}
    (σ : V → V) (hinv : ∀ v, σ (σ v) = v) (hadj : ∀ v, G.Adj v (σ v)) :
    (perfectMatchingOfInvolution σ hinv hadj).IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.mpr fun v ↦ ⟨σ v, rfl, fun _ h ↦ h⟩

/-! ### Helper: Defense from an explicit bijection `U ≃ U'` -/

private lemma defends_of_equiv {V : Type*} {G : SimpleGraph V} {U U' : Set V} {v w : V}
    (hadj : G.Adj v w) (e : U ≃ U')
    (hmove : ∀ u : U, (e u).1 = u.1 ∨ G.Adj u.1 (e u).1)
    (hcross : ∃ u : U, (u.1 = v ∧ (e u).1 = w) ∨ (u.1 = w ∧ (e u).1 = v)) :
    Defends G U U' v w := by
  refine ⟨hadj, fun u ↦ (e u).1, Subtype.val_injective.comp e.injective, ?_, hmove, hcross⟩
  ext x
  simp only [Set.mem_range]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e u).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-! ### Subsection 3.1: Odd Melon Graphs (`lem:elem`, `lem:odd`) -/

section OddMelon

/-- The `A`-side of the canonical bipartition of an odd melon graph: `source` together with
all inner vertices `inner i j` with `Even j.1` (i.e. odd path indices `v_1, v_3, ...`). -/
def oddMelonPartA {k : ℕ} (len : Fin k → ℕ) : Set (MelonVert len) :=
  {v | match v with
    | .source => True
    | .sink => False
    | .inner _ j => Even j.1}

/-- The `B`-side of the canonical bipartition of an odd melon graph: `sink` together with
all inner vertices `inner i j` with `Odd j.1` (i.e. even path indices `v_2, v_4, ...`). -/
def oddMelonPartB {k : ℕ} (len : Fin k → ℕ) : Set (MelonVert len) :=
  {v | match v with
    | .source => False
    | .sink => True
    | .inner _ j => Odd j.1}

/-- The odd-perfect/odd-imperfect matching involution on an odd melon graph selecting path `i₀`
for the odd-perfect matching and all other paths for their odd-imperfect matchings. -/
private def oddMelonMatchFun {k : ℕ} {len : Fin k → ℕ} (hodd : IsOddMelonLengths len)
    (i₀ : Fin k) : MelonVert len → MelonVert len
  | .sink =>
    if h1 : len i₀ = 1 then .source
    else .inner i₀ ⟨0, by obtain ⟨r, hr⟩ := hodd i₀; omega⟩
  | .source =>
    if h1 : len i₀ = 1 then .sink
    else .inner i₀ ⟨len i₀ - 2, by obtain ⟨r, hr⟩ := hodd i₀; omega⟩
  | .inner i j =>
    if hi : i = i₀ then
      if hj : Even j.1 then
        if h0 : j.1 = 0 then .sink
        else .inner i ⟨j.1 - 1, by omega⟩
      else
        if hL : j.1 + 2 = len i then .source
        else .inner i ⟨j.1 + 1, by obtain ⟨r, hr⟩ := hodd i; omega⟩
    else
      if hj : Even j.1 then
        .inner i ⟨j.1 + 1, by
          obtain ⟨r, hr⟩ := hodd i
          obtain ⟨q, hq⟩ := hj
          omega⟩
      else
        .inner i ⟨j.1 - 1, by omega⟩

private lemma oddMelonMatchFun_involutive {k : ℕ} {len : Fin k → ℕ}
    (hodd : IsOddMelonLengths len) (i₀ : Fin k) (v : MelonVert len) :
    oddMelonMatchFun hodd i₀ (oddMelonMatchFun hodd i₀ v) = v := by
  cases v with
  | sink =>
    dsimp [oddMelonMatchFun]
    split_ifs
    · simp
    · simp
  | source =>
    dsimp [oddMelonMatchFun]
    split_ifs with h1
    · simp
    · obtain ⟨r, hr⟩ := hodd i₀
      have hne0 : ¬ Even (len i₀ - 2) := by
        rw [Nat.not_even_iff_odd]; exact ⟨r - 1, by omega⟩
      have hL : len i₀ - 2 + 2 = len i₀ := by omega
      simp [hne0, hL]
  | inner i j =>
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : Even j.1
      · by_cases h0 : j.1 = 0
        · have hne1 : len i ≠ 1 := by omega
          have hj0 : j = ⟨0, by obtain ⟨r, hr⟩ := hodd i; omega⟩ := Fin.ext h0
          rw [hj0]
          simp [oddMelonMatchFun, hne1]
        · obtain ⟨q, hq⟩ := hj
          have hje : Even j.1 := ⟨q, hq⟩
          have hodd_prev : ¬ Even (j.1 - 1) := by
            rw [Nat.not_even_iff_odd]; exact ⟨q - 1, by omega⟩
          have hneL : j.1 - 1 + 2 ≠ len i := by obtain ⟨r, hr⟩ := hodd i; omega
          simp only [oddMelonMatchFun, ↓reduceDIte, hje, h0, hodd_prev, hneL]
          exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
      · rw [Nat.not_even_iff_odd] at hj
        by_cases hL : j.1 + 2 = len i
        · have hne1 : len i ≠ 1 := by omega
          have hjL : j = ⟨len i - 2, by obtain ⟨r, hr⟩ := hodd i; omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hnot_ev : ¬ Even (len i - 2) := by
            rw [Nat.not_even_iff_odd]; obtain ⟨q, hq⟩ := hj; exact ⟨q, by omega⟩
          have hL' : len i - 2 + 2 = len i := by omega
          rw [hjL]
          simp [oddMelonMatchFun, hnot_ev, hL', hne1]
        · obtain ⟨q, hq⟩ := hj
          have hne_ev : ¬ Even j.1 := Nat.not_even_iff_odd.mpr ⟨q, hq⟩
          have hev_next : Even (j.1 + 1) := ⟨q + 1, by omega⟩
          have hne0 : j.1 + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [oddMelonMatchFun, ↓reduceDIte, hne_ev, hL, hev_next, hne0]
          exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
    · by_cases hj : Even j.1
      · obtain ⟨q, hq⟩ := hj
        have hje : Even j.1 := ⟨q, hq⟩
        have hodd_next : ¬ Even (j.1 + 1) := by
          rw [Nat.not_even_iff_odd]; exact ⟨q, by omega⟩
        simp only [oddMelonMatchFun, hi, ↓reduceDIte, hje, hodd_next]
        exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
      · rw [Nat.not_even_iff_odd] at hj
        obtain ⟨q, hq⟩ := hj
        have hne_ev : ¬ Even j.1 := Nat.not_even_iff_odd.mpr ⟨q, hq⟩
        have hev_prev : Even (j.1 - 1) := ⟨q, by omega⟩
        simp only [oddMelonMatchFun, hi, ↓reduceDIte, hne_ev, hev_prev]
        exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))

private lemma oddMelonMatchFun_adj {k : ℕ} {len : Fin k → ℕ}
    (hodd : IsOddMelonLengths len) (i₀ : Fin k) (v : MelonVert len) :
    (melonGraph len).Adj v (oddMelonMatchFun hodd i₀ v) := by
  cases v with
  | sink =>
    dsimp [oddMelonMatchFun]
    split_ifs with h1
    · exact (melonGraph_adj_sink_source len).mpr ⟨i₀, h1⟩
    · exact (melonGraph_adj_sink_inner len i₀ _).mpr rfl
  | source =>
    dsimp [oddMelonMatchFun]
    split_ifs with h1
    · exact ((melonGraph_adj_sink_source len).mpr ⟨i₀, h1⟩).symm
    · obtain ⟨r, hr⟩ := hodd i₀
      exact (melonGraph_adj_source_inner len i₀ _).mpr (by dsimp; omega)
  | inner i j =>
    dsimp [oddMelonMatchFun]
    split_ifs with hi hj h0 hL hj'
    · exact ((melonGraph_adj_sink_inner len i j).mpr h0).symm
    · exact (melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inr (by dsimp; omega)⟩
    · exact ((melonGraph_adj_source_inner len i j).mpr hL).symm
    · exact (melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl (by dsimp)⟩
    · exact (melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl (by dsimp)⟩
    · have hjpos : 1 ≤ j.1 := by
        have := Nat.not_even_iff_odd.mp hj'; obtain ⟨q, hq⟩ := this; omega
      exact (melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inr (by dsimp; omega)⟩

/-- **Lemma `lem:elem`**: every odd `k`-melon graph with `k ≥ 2` is elementary bipartite
with bipartition `(oddMelonPartA len, oddMelonPartB len)`. -/
theorem oddMelon_isElementaryBipartite {k : ℕ} (hk : 2 ≤ k) {len : Fin k → ℕ}
    (hodd : IsOddMelonLengths len) :
    IsElementaryBipartite (melonGraph len) (oddMelonPartA len) (oddMelonPartB len) := by
  have hpos : ∀ i : Fin k, 1 ≤ len i := fun i ↦ by obtain ⟨r, hr⟩ := hodd i; omega
  refine ⟨⟨?_, ?_⟩, ?_, ⟨.source, trivial⟩, ⟨.sink, trivial⟩,
    melonGraph_connected (by omega) hpos, ?_⟩
  · rw [Set.disjoint_left]
    intro v hA hB
    cases v with
    | source => exact hB
    | sink => exact hA
    | inner _ j => exact Nat.not_even_iff_odd.mpr hB hA
  · intro u v hadj
    cases u with
    | source =>
      cases v with
      | source => exact (hadj.ne rfl).elim
      | sink => exact Or.inl ⟨trivial, trivial⟩
      | inner i j =>
        have hj := (melonGraph_adj_source_inner len i j).mp hadj
        obtain ⟨r, hr⟩ := hodd i
        exact Or.inl ⟨trivial, ⟨r - 1, by omega⟩⟩
    | sink =>
      cases v with
      | source => exact Or.inr ⟨trivial, trivial⟩
      | sink => exact (hadj.ne rfl).elim
      | inner i j =>
        have hj := (melonGraph_adj_sink_inner len i j).mp hadj
        exact Or.inr ⟨trivial, ⟨0, by omega⟩⟩
    | inner i₁ j₁ =>
      cases v with
      | source =>
        have hj := (melonGraph_adj_source_inner len i₁ j₁).mp hadj.symm
        obtain ⟨r, hr⟩ := hodd i₁
        exact Or.inr ⟨⟨r - 1, by omega⟩, trivial⟩
      | sink =>
        have hj := (melonGraph_adj_sink_inner len i₁ j₁).mp hadj.symm
        exact Or.inl ⟨⟨0, by omega⟩, trivial⟩
      | inner i₂ j₂ =>
        obtain ⟨rfl, h | h⟩ := (melonGraph_adj_inner_inner len i₁ i₂ j₁ j₂).mp hadj
        · rcases Nat.even_or_odd j₁.1 with ⟨q, hq⟩ | ⟨q, hq⟩
          · exact Or.inl ⟨⟨q, hq⟩, ⟨q, by omega⟩⟩
          · exact Or.inr ⟨⟨q, hq⟩, ⟨q + 1, by omega⟩⟩
        · rcases Nat.even_or_odd j₂.1 with ⟨q, hq⟩ | ⟨q, hq⟩
          · exact Or.inr ⟨⟨q, by omega⟩, ⟨q, hq⟩⟩
          · exact Or.inl ⟨⟨q + 1, by omega⟩, ⟨q, hq⟩⟩
  · ext v
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    cases v with
    | source => exact Or.inl trivial
    | sink => exact Or.inr trivial
    | inner _ j => exact Nat.even_or_odd j.1
  · -- Every edge belongs to `perfectMatchingOfInvolution (oddMelonMatchFun hodd i₀)` for some `i₀`.
    intro u v hadj
    -- Helper: pick an index different from `i`.
    have exists_ne_idx : ∀ i : Fin k, ∃ i' : Fin k, i' ≠ i := fun i ↦
      if h0 : i.1 = 0 then
        ⟨⟨1, by omega⟩, fun h ↦ by have hv : (1 : ℕ) = i.1 := congrArg Fin.val h; omega⟩
      else ⟨⟨0, by omega⟩, fun h ↦ h0 (congrArg Fin.val h).symm⟩
    cases u with
    | sink =>
      cases v with
      | sink => exact (hadj.ne rfl).elim
      | source =>
        obtain ⟨i₀, hi₀⟩ := (melonGraph_adj_sink_source len).mp hadj
        refine ⟨perfectMatchingOfInvolution (oddMelonMatchFun hodd i₀)
          (oddMelonMatchFun_involutive hodd i₀) (oddMelonMatchFun_adj hodd i₀),
          isPerfectMatching_of_involution _ _ _, ?_⟩
        simp [perfectMatchingOfInvolution, oddMelonMatchFun, hi₀]
      | inner i j =>
        have hj0 := (melonGraph_adj_sink_inner len i j).mp hadj
        have hne1 : len i ≠ 1 := by omega
        refine ⟨perfectMatchingOfInvolution (oddMelonMatchFun hodd i)
          (oddMelonMatchFun_involutive hodd i) (oddMelonMatchFun_adj hodd i),
          isPerfectMatching_of_involution _ _ _, ?_⟩
        simp only [perfectMatchingOfInvolution, oddMelonMatchFun, hne1, ↓reduceDIte]
        exact congrArg (MelonVert.inner i) (Fin.ext hj0)
    | source =>
      cases v with
      | source => exact (hadj.ne rfl).elim
      | sink =>
        obtain ⟨i₀, hi₀⟩ := (melonGraph_adj_sink_source len).mp hadj.symm
        refine ⟨perfectMatchingOfInvolution (oddMelonMatchFun hodd i₀)
          (oddMelonMatchFun_involutive hodd i₀) (oddMelonMatchFun_adj hodd i₀),
          isPerfectMatching_of_involution _ _ _, ?_⟩
        simp [perfectMatchingOfInvolution, oddMelonMatchFun, hi₀]
      | inner i j =>
        have hjL := (melonGraph_adj_source_inner len i j).mp hadj
        have hne1 : len i ≠ 1 := by omega
        refine ⟨perfectMatchingOfInvolution (oddMelonMatchFun hodd i)
          (oddMelonMatchFun_involutive hodd i) (oddMelonMatchFun_adj hodd i),
          isPerfectMatching_of_involution _ _ _, ?_⟩
        simp only [perfectMatchingOfInvolution, oddMelonMatchFun, hne1, ↓reduceDIte]
        exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
    | inner i₁ j₁ =>
      cases v with
      | sink =>
        have hj0 := (melonGraph_adj_sink_inner len i₁ j₁).mp hadj.symm
        refine ⟨perfectMatchingOfInvolution (oddMelonMatchFun hodd i₁)
          (oddMelonMatchFun_involutive hodd i₁) (oddMelonMatchFun_adj hodd i₁),
          isPerfectMatching_of_involution _ _ _, ?_⟩
        simp [perfectMatchingOfInvolution, oddMelonMatchFun, hj0]
      | source =>
        have hjL := (melonGraph_adj_source_inner len i₁ j₁).mp hadj.symm
        obtain ⟨r, hr⟩ := hodd i₁
        have hne_ev : ¬ Even j₁.1 := by rw [Nat.not_even_iff_odd]; exact ⟨r - 1, by omega⟩
        refine ⟨perfectMatchingOfInvolution (oddMelonMatchFun hodd i₁)
          (oddMelonMatchFun_involutive hodd i₁) (oddMelonMatchFun_adj hodd i₁),
          isPerfectMatching_of_involution _ _ _, ?_⟩
        simp [perfectMatchingOfInvolution, oddMelonMatchFun, hne_ev, hjL]
      | inner i₂ j₂ =>
        obtain ⟨rfl, h | h⟩ := (melonGraph_adj_inner_inner len i₁ i₂ j₁ j₂).mp hadj
        · by_cases hj : Even j₁.1
          · -- Edge `v_{2r+1} v_{2r+2}` lies in the odd-imperfect matching of path `i₁`.
            obtain ⟨i₀, hi₀⟩ := exists_ne_idx i₁
            refine ⟨perfectMatchingOfInvolution (oddMelonMatchFun hodd i₀)
              (oddMelonMatchFun_involutive hodd i₀) (oddMelonMatchFun_adj hodd i₀),
              isPerfectMatching_of_involution _ _ _, ?_⟩
            simp only [perfectMatchingOfInvolution, oddMelonMatchFun, hi₀.symm, ↓reduceDIte, hj]
            exact congrArg (MelonVert.inner i₁) (Fin.ext h.symm)
          · -- Edge `v_{2r} v_{2r+1}` lies in the odd-perfect matching of path `i₁`.
            have hneL : j₁.1 + 2 ≠ len i₁ := by omega
            refine ⟨perfectMatchingOfInvolution (oddMelonMatchFun hodd i₁)
              (oddMelonMatchFun_involutive hodd i₁) (oddMelonMatchFun_adj hodd i₁),
              isPerfectMatching_of_involution _ _ _, ?_⟩
            simp only [perfectMatchingOfInvolution, oddMelonMatchFun, ↓reduceDIte, hj, hneL]
            exact congrArg (MelonVert.inner i₁) (Fin.ext h.symm)
        · by_cases hj : Even j₁.1
          · -- `j₂ + 1 = j₁` with `j₁` even: `v_{2r} v_{2r+1}` in odd-perfect matching of `i₁`.
            have hne0 : j₁.1 ≠ 0 := by omega
            refine ⟨perfectMatchingOfInvolution (oddMelonMatchFun hodd i₁)
              (oddMelonMatchFun_involutive hodd i₁) (oddMelonMatchFun_adj hodd i₁),
              isPerfectMatching_of_involution _ _ _, ?_⟩
            simp only [perfectMatchingOfInvolution, oddMelonMatchFun, ↓reduceDIte, hj, hne0]
            exact congrArg (MelonVert.inner i₁) (Fin.ext (by dsimp; omega))
          · -- `j₂ + 1 = j₁` with `j₁` odd: `v_{2r+1} v_{2r+2}` in odd-imperfect matching of `i₁`.
            obtain ⟨i₀, hi₀⟩ := exists_ne_idx i₁
            refine ⟨perfectMatchingOfInvolution (oddMelonMatchFun hodd i₀)
              (oddMelonMatchFun_involutive hodd i₀) (oddMelonMatchFun_adj hodd i₀),
              isPerfectMatching_of_involution _ _ _, ?_⟩
            simp only [perfectMatchingOfInvolution, oddMelonMatchFun, hi₀.symm, ↓reduceDIte, hj]
            exact congrArg (MelonVert.inner i₁) (Fin.ext (by dsimp; omega))

/-- **Theorem `lem:odd`**: for an odd `k`-melon graph (`k ≥ 2`, in particular `k ≥ 3`),
`evc(G) = vc(G) = |V(G)| / 2`, and `{oddMelonPartA len, oddMelonPartB len}` is a minimum eternal
vertex cover class of `G`. -/
theorem oddMelon_evc_eq_vc {k : ℕ} (hk : 2 ≤ k) {len : Fin k → ℕ}
    (hodd : IsOddMelonLengths len) :
    eternalVertexCoverNum (melonGraph len) = (melonGraph len).vertexCoverNum ∧
    (melonGraph len).vertexCoverNum = ((Nat.card (MelonVert len) / 2 : ℕ) : ℕ∞) ∧
    IsMinEternalVertexCoverClass (melonGraph len) {oddMelonPartA len, oddMelonPartB len} := by
  obtain ⟨h1, h2, _, h4⟩ :=
    elementary_evc_eq_vc_eq_half_card (oddMelon_isElementaryBipartite hk hodd)
  exact ⟨h1, h2, h4⟩

end OddMelon

/-! ### Subsection 3.2: Even Melon Graphs (`le:ciclo_pari`, `lem:evenmelon`) -/

section EvenMelon

/-- Forward shift on two distinct even paths `i₁ ≠ i₂` (turning `i₁` from internal to external
and `i₂` from external to internal, fixing `source` and all vertices outside `i₁, i₂`). -/
private def evenPairFwdFun {k : ℕ} {len : Fin k → ℕ} {i₁ i₂ : Fin k}
    (he₁ : Even (len i₁)) (hpos₁ : 1 ≤ len i₁) :
    MelonVert len → MelonVert len
  | .source => .source
  | .sink => .inner i₁ ⟨0, by obtain ⟨m, hm⟩ := he₁; omega⟩
  | .inner i j =>
    if hi1 : i = i₁ then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else if hi2 : i = i₂ then
      if h0 : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else .inner i j

/-- Inverse of `evenPairFwdFun` mapping `U'` back to `U`. -/
private def evenPairFwdInv {k : ℕ} {len : Fin k → ℕ} {i₁ i₂ : Fin k}
    (he₂ : Even (len i₂)) (hpos₂ : 1 ≤ len i₂) :
    MelonVert len → MelonVert len
  | .source => .source
  | .sink => .inner i₂ ⟨0, by obtain ⟨m, hm⟩ := he₂; omega⟩
  | .inner i j =>
    if hi1 : i = i₁ then
      if h0 : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else if hi2 : i = i₂ then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else .inner i j

/-- Backward shift on two distinct even paths `i₁ ≠ i₂` (turning `i₁` from internal to external
and `i₂` from external to internal, fixing `sink` and all vertices outside `i₁, i₂`). -/
private def evenPairBwdFun {k : ℕ} {len : Fin k → ℕ} {i₁ i₂ : Fin k}
    (he₁ : Even (len i₁)) (hpos₁ : 1 ≤ len i₁) :
    MelonVert len → MelonVert len
  | .sink => .sink
  | .source => .inner i₁ ⟨len i₁ - 2, by obtain ⟨m, hm⟩ := he₁; omega⟩
  | .inner i j =>
    if hi1 : i = i₁ then
      if h0 : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else if hi2 : i = i₂ then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else .inner i j

/-- Inverse of `evenPairBwdFun` mapping `U'` back to `U`. -/
private def evenPairBwdInv {k : ℕ} {len : Fin k → ℕ} {i₁ i₂ : Fin k}
    (he₂ : Even (len i₂)) (hpos₂ : 1 ≤ len i₂) :
    MelonVert len → MelonVert len
  | .sink => .sink
  | .source => .inner i₂ ⟨len i₂ - 2, by obtain ⟨m, hm⟩ := he₂; omega⟩
  | .inner i j =>
    if hi1 : i = i₁ then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else if hi2 : i = i₂ then
      if h0 : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else .inner i j

/-- **Reusable Even-Pair Swap Lemma**: inside any `k`-melon graph, suppose `i₁ ≠ i₂` are two
distinct even paths (`len ≥ 2`), `i₁` is internal and `i₂` is external w.r.t. `U`, `i₂` is
internal and `i₁` is external w.r.t. `U'`, and `U`, `U'` agree on all inner vertices of paths
`i ∉ {i₁, i₂}`. Then every edge of path `i₁` or path `i₂` can be defended shifting `U` to `U'`. -/
theorem evenPair_defend_swap {k : ℕ} {len : Fin k → ℕ} {U U' : Set (MelonVert len)}
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) (hpos₁ : 1 ≤ len i₁) (hpos₂ : 1 ≤ len i₂)
    (h1U : IsInternalPath len U i₁) (h2U : IsExternalPath len U i₂)
    (h1U' : IsExternalPath len U' i₁) (h2U' : IsInternalPath len U' i₂)
    (hother : ∀ i : Fin k, i ≠ i₁ → i ≠ i₂ →
      ∀ j : Fin (len i - 1), MelonVert.inner i j ∈ U ↔ MelonVert.inner i j ∈ U')
    {u v : MelonVert len} (hadj : (melonGraph len).Adj u v)
    (hon : (∃ j, u = .inner i₁ j ∨ v = .inner i₁ j) ∨
      (∃ j, u = .inner i₂ j ∨ v = .inner i₂ j)) :
    Defends (melonGraph len) U U' u v := by
  have he₁ : Even (len i₁) := h1U.1
  have he₂ : Even (len i₂) := h2U.1.1
  -- Build the forward bijection `eFwd : U ≃ U'`.
  have hFwd_mem : ∀ x ∈ U, evenPairFwdFun (i₁ := i₁) (i₂ := i₂) he₁ hpos₁ x ∈ U' := by
    intro x hx
    cases x with
    | source => exact h1U'.2.1
    | sink => exact (h1U'.1.2 _).mpr ⟨0, rfl⟩
    | inner i j =>
      dsimp [evenPairFwdFun]
      by_cases hi1 : i = i₁
      · subst hi1
        have hodd_j : Odd j.1 := (h1U.2.2.2 j).mp hx
        obtain ⟨m, hm⟩ := he₁; obtain ⟨q, hq⟩ := hodd_j
        have hlt : j.1 + 1 < len i - 1 := by omega
        simp only [↓reduceDIte, hlt]
        exact (h1U'.1.2 _).mpr ⟨q + 1, by dsimp; omega⟩
      · by_cases hi2 : i = i₂
        · subst hi2
          have hev_j : Even j.1 := (h2U.1.2 j).mp hx
          simp only [hi1]
          by_cases h0 : j.1 = 0
          · simp only [h0]; exact h2U'.2.2.1
          · simp only [h0]
            obtain ⟨q, hq⟩ := hev_j
            exact (h2U'.2.2.2 _).mpr ⟨q - 1, by dsimp; omega⟩
        · simp only [hi1, hi2]
          exact (hother i hi1 hi2 j).mp hx
  have hFwdInv_mem : ∀ y ∈ U', evenPairFwdInv (i₁ := i₁) (i₂ := i₂) he₂ hpos₂ y ∈ U := by
    intro y hy
    cases y with
    | source => exact h1U.2.1
    | sink => exact (h2U.1.2 _).mpr ⟨0, rfl⟩
    | inner i j =>
      dsimp [evenPairFwdInv]
      by_cases hi1 : i = i₁
      · subst hi1
        have hev_j : Even j.1 := (h1U'.1.2 j).mp hy
        by_cases h0 : j.1 = 0
        · simp only [h0]; exact h1U.2.2.1
        · simp only [h0]
          obtain ⟨q, hq⟩ := hev_j
          exact (h1U.2.2.2 _).mpr ⟨q - 1, by dsimp; omega⟩
      · by_cases hi2 : i = i₂
        · subst hi2
          have hodd_j : Odd j.1 := (h2U'.2.2.2 j).mp hy
          obtain ⟨m, hm⟩ := he₂; obtain ⟨q, hq⟩ := hodd_j
          have hlt : j.1 + 1 < len i - 1 := by omega
          simp only [hi1, ↓reduceDIte, hlt]
          exact (h2U.1.2 _).mpr ⟨q + 1, by dsimp; omega⟩
        · simp only [hi1, hi2]
          exact (hother i hi1 hi2 j).mpr hy
  let eFwd : U ≃ U' :=
    { toFun := fun x ↦ ⟨evenPairFwdFun (i₁ := i₁) (i₂ := i₂) he₁ hpos₁ x.1, hFwd_mem x.1 x.2⟩
      invFun := fun y ↦ ⟨evenPairFwdInv (i₁ := i₁) (i₂ := i₂) he₂ hpos₂ y.1, hFwdInv_mem y.1 y.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        cases x with
        | source => rfl
        | sink => simp [evenPairFwdFun, evenPairFwdInv]
        | inner i j =>
          by_cases hi1 : i = i₁
          · subst hi1
            have hodd_j : Odd j.1 := (h1U.2.2.2 j).mp hx
            obtain ⟨m, hm⟩ := he₁; obtain ⟨q, hq⟩ := hodd_j
            have hlt : j.1 + 1 < len i - 1 := by omega
            simp only [evenPairFwdFun, evenPairFwdInv, ↓reduceDIte, hlt, Nat.add_eq_zero_iff,
              one_ne_zero, and_false]
            exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
          · by_cases hi2 : i = i₂
            · subst hi2
              have hev_j : Even j.1 := (h2U.1.2 j).mp hx
              by_cases h0 : j.1 = 0
              · simp only [evenPairFwdFun, evenPairFwdInv, hi1, ↓reduceDIte, h0]
                exact congrArg (MelonVert.inner i) (Fin.ext h0.symm)
              · obtain ⟨m, hm⟩ := he₂; obtain ⟨q, hq⟩ := hev_j
                have hlt : j.1 - 1 + 1 < len i - 1 := by omega
                simp only [evenPairFwdFun, evenPairFwdInv, hi1, ↓reduceDIte, h0, hlt]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
            · simp [evenPairFwdFun, evenPairFwdInv, hi1, hi2]
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        cases y with
        | source => rfl
        | sink => simp [evenPairFwdFun, evenPairFwdInv, hne.symm]
        | inner i j =>
          by_cases hi1 : i = i₁
          · subst hi1
            have hev_j : Even j.1 := (h1U'.1.2 j).mp hy
            by_cases h0 : j.1 = 0
            · simp only [evenPairFwdFun, evenPairFwdInv, ↓reduceDIte, h0]
              exact congrArg (MelonVert.inner i) (Fin.ext h0.symm)
            · obtain ⟨m, hm⟩ := he₁; obtain ⟨q, hq⟩ := hev_j
              have hlt : j.1 - 1 + 1 < len i - 1 := by omega
              simp only [evenPairFwdFun, evenPairFwdInv, ↓reduceDIte, h0, hlt]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
          · by_cases hi2 : i = i₂
            · subst hi2
              have hodd_j : Odd j.1 := (h2U'.2.2.2 j).mp hy
              obtain ⟨m, hm⟩ := he₂; obtain ⟨q, hq⟩ := hodd_j
              have hlt : j.1 + 1 < len i - 1 := by omega
              simp only [evenPairFwdFun, evenPairFwdInv, hi1, ↓reduceDIte, hlt, Nat.add_eq_zero_iff,
                one_ne_zero, and_false]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
            · simp [evenPairFwdFun, evenPairFwdInv, hi1, hi2] }
  have heFwd_val (x : U) :
      (eFwd x).1 = evenPairFwdFun (i₁ := i₁) (i₂ := i₂) he₁ hpos₁ x.1 := rfl
  have hFwd_move : ∀ x : U, (eFwd x).1 = x.1 ∨ (melonGraph len).Adj x.1 (eFwd x).1 := by
    rintro ⟨x, hx⟩
    rw [heFwd_val]
    cases x with
    | source => exact Or.inl rfl
    | sink => exact Or.inr ((melonGraph_adj_sink_inner len i₁ _).mpr rfl)
    | inner i j =>
      dsimp only [evenPairFwdFun]
      by_cases hi1 : i = i₁
      · subst hi1
        have hodd_j : Odd j.1 := (h1U.2.2.2 j).mp hx
        obtain ⟨m, hm⟩ := he₁; obtain ⟨q, hq⟩ := hodd_j
        have hlt : j.1 + 1 < len i - 1 := by omega
        simp only [↓reduceDIte, hlt]
        exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl rfl⟩)
      · by_cases hi2 : i = i₂
        · subst hi2
          simp only [hi1, ↓reduceDIte]
          by_cases h0 : j.1 = 0
          · simp only [h0, ↓reduceDIte]
            exact Or.inr ((melonGraph_adj_sink_inner len i j).mpr h0).symm
          · simp only [h0, ↓reduceDIte]
            exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr
              ⟨rfl, Or.inr (by dsimp; omega)⟩)
        · simp only [hi1, hi2, ↓reduceDIte]; exact Or.inl trivial
  -- Build the backward bijection `eBwd : U ≃ U'`.
  have hBwd_mem : ∀ x ∈ U, evenPairBwdFun (i₁ := i₁) (i₂ := i₂) he₁ hpos₁ x ∈ U' := by
    intro x hx
    cases x with
    | sink => exact h1U'.2.2
    | source =>
      obtain ⟨m, hm⟩ := he₁
      exact (h1U'.1.2 _).mpr ⟨m - 1, by dsimp; omega⟩
    | inner i j =>
      dsimp [evenPairBwdFun]
      by_cases hi1 : i = i₁
      · subst hi1
        have hodd_j : Odd j.1 := (h1U.2.2.2 j).mp hx
        obtain ⟨q, hq⟩ := hodd_j
        have hne0 : j.1 ≠ 0 := by omega
        simp only [hne0]
        exact (h1U'.1.2 _).mpr ⟨q, by dsimp; omega⟩
      · by_cases hi2 : i = i₂
        · subst hi2
          have hev_j : Even j.1 := (h2U.1.2 j).mp hx
          simp only [hi1]
          by_cases hlt : j.1 + 1 < len i - 1
          · simp only [hlt, ↓reduceDIte]
            obtain ⟨q, hq⟩ := hev_j
            exact (h2U'.2.2.2 _).mpr ⟨q, by dsimp; omega⟩
          · simp only [hlt, ↓reduceDIte]; exact h2U'.2.1
        · simp only [hi1, hi2]
          exact (hother i hi1 hi2 j).mp hx
  have hBwdInv_mem : ∀ y ∈ U', evenPairBwdInv (i₁ := i₁) (i₂ := i₂) he₂ hpos₂ y ∈ U := by
    intro y hy
    cases y with
    | sink => exact h1U.2.2.1
    | source =>
      obtain ⟨m, hm⟩ := he₂
      exact (h2U.1.2 _).mpr ⟨m - 1, by dsimp; omega⟩
    | inner i j =>
      dsimp [evenPairBwdInv]
      by_cases hi1 : i = i₁
      · subst hi1
        have hev_j : Even j.1 := (h1U'.1.2 j).mp hy
        by_cases hlt : j.1 + 1 < len i - 1
        · simp only [hlt, ↓reduceDIte]
          obtain ⟨q, hq⟩ := hev_j
          exact (h1U.2.2.2 _).mpr ⟨q, by dsimp; omega⟩
        · simp only [hlt, ↓reduceDIte]; exact h1U.2.1
      · by_cases hi2 : i = i₂
        · subst hi2
          have hodd_j : Odd j.1 := (h2U'.2.2.2 j).mp hy
          obtain ⟨q, hq⟩ := hodd_j
          have hne0 : j.1 ≠ 0 := by omega
          simp only [hi1, hne0]
          exact (h2U.1.2 _).mpr ⟨q, by dsimp; omega⟩
        · simp only [hi1, hi2]
          exact (hother i hi1 hi2 j).mpr hy
  let eBwd : U ≃ U' :=
    { toFun := fun x ↦ ⟨evenPairBwdFun (i₁ := i₁) (i₂ := i₂) he₁ hpos₁ x.1, hBwd_mem x.1 x.2⟩
      invFun := fun y ↦ ⟨evenPairBwdInv (i₁ := i₁) (i₂ := i₂) he₂ hpos₂ y.1, hBwdInv_mem y.1 y.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        cases x with
        | sink => rfl
        | source =>
          obtain ⟨m, hm⟩ := he₁
          have hnot : ¬ (len i₁ - 2 + 1 < len i₁ - 1) := by omega
          simp [evenPairBwdFun, evenPairBwdInv, hnot]
        | inner i j =>
          by_cases hi1 : i = i₁
          · subst hi1
            have hodd_j : Odd j.1 := (h1U.2.2.2 j).mp hx
            obtain ⟨q, hq⟩ := hodd_j
            have hne0 : j.1 ≠ 0 := by omega
            have hlt : j.1 - 1 + 1 < len i - 1 := by omega
            simp only [evenPairBwdFun, evenPairBwdInv, ↓reduceDIte, hne0, hlt]
            exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
          · by_cases hi2 : i = i₂
            · subst hi2
              have hev_j : Even j.1 := (h2U.1.2 j).mp hx
              by_cases hlt : j.1 + 1 < len i - 1
              · simp only [evenPairBwdFun, evenPairBwdInv, hi1, ↓reduceDIte, hlt,
                  Nat.add_eq_zero_iff, one_ne_zero, and_false]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
              · obtain ⟨m, hm⟩ := he₂
                simp only [evenPairBwdFun, evenPairBwdInv, hi1, ↓reduceDIte, hlt]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
            · simp [evenPairBwdFun, evenPairBwdInv, hi1, hi2]
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        cases y with
        | sink => rfl
        | source =>
          obtain ⟨m, hm⟩ := he₂
          have hnot : ¬ (len i₂ - 2 + 1 < len i₂ - 1) := by omega
          simp [evenPairBwdFun, evenPairBwdInv, hne.symm, hnot]
        | inner i j =>
          by_cases hi1 : i = i₁
          · subst hi1
            have hev_j : Even j.1 := (h1U'.1.2 j).mp hy
            by_cases hlt : j.1 + 1 < len i - 1
            · simp only [evenPairBwdFun, evenPairBwdInv, ↓reduceDIte, hlt,
                Nat.add_eq_zero_iff, one_ne_zero, and_false]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
            · obtain ⟨m, hm⟩ := he₁
              simp only [evenPairBwdFun, evenPairBwdInv, ↓reduceDIte, hlt]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
          · by_cases hi2 : i = i₂
            · subst hi2
              have hodd_j : Odd j.1 := (h2U'.2.2.2 j).mp hy
              obtain ⟨q, hq⟩ := hodd_j
              have hne0 : j.1 ≠ 0 := by omega
              have hlt : j.1 - 1 + 1 < len i - 1 := by omega
              simp only [evenPairBwdFun, evenPairBwdInv, hi1, ↓reduceDIte, hne0, hlt]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
            · simp [evenPairBwdFun, evenPairBwdInv, hi1, hi2] }
  have heBwd_val (x : U) :
      (eBwd x).1 = evenPairBwdFun (i₁ := i₁) (i₂ := i₂) he₁ hpos₁ x.1 := rfl
  have hBwd_move : ∀ x : U, (eBwd x).1 = x.1 ∨ (melonGraph len).Adj x.1 (eBwd x).1 := by
    rintro ⟨x, hx⟩
    rw [heBwd_val]
    cases x with
    | sink => exact Or.inl rfl
    | source =>
      obtain ⟨m, hm⟩ := he₁
      exact Or.inr ((melonGraph_adj_source_inner len i₁ _).mpr (by dsimp; omega))
    | inner i j =>
      dsimp only [evenPairBwdFun]
      by_cases hi1 : i = i₁
      · subst hi1
        have hodd_j : Odd j.1 := (h1U.2.2.2 j).mp hx
        obtain ⟨q, hq⟩ := hodd_j
        have hne0 : j.1 ≠ 0 := by omega
        simp only [↓reduceDIte, hne0]
        exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inr (by dsimp; omega)⟩)
      · by_cases hi2 : i = i₂
        · subst hi2
          simp only [hi1, ↓reduceDIte]
          by_cases hlt : j.1 + 1 < len i - 1
          · simp only [hlt, ↓reduceDIte]
            exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl rfl⟩)
          · simp only [hlt, ↓reduceDIte]
            exact Or.inr ((melonGraph_adj_source_inner len i j).mpr (by omega)).symm
        · simp only [hi1, hi2, ↓reduceDIte]; exact Or.inl trivial
  -- Verify that every edge with an inner endpoint on `i₁` or `i₂` is crossed by `eFwd` or `eBwd`.
  have defend_inner_path1 : ∀ j : Fin (len i₁ - 1), ∀ w : MelonVert len,
      (melonGraph len).Adj (.inner i₁ j) w → Defends (melonGraph len) U U' (.inner i₁ j) w := by
    intro j w h
    cases w with
    | sink =>
      have hj0 := (melonGraph_adj_sink_inner len i₁ j).mp h.symm
      refine defends_of_equiv h eFwd hFwd_move ⟨⟨.sink, h1U.2.2.1⟩, Or.inr ⟨rfl, ?_⟩⟩
      rw [heFwd_val]
      exact congrArg (MelonVert.inner i₁) (Fin.ext hj0.symm)
    | source =>
      have hjL := (melonGraph_adj_source_inner len i₁ j).mp h.symm
      refine defends_of_equiv h eBwd hBwd_move ⟨⟨.source, h1U.2.1⟩, Or.inr ⟨rfl, ?_⟩⟩
      rw [heBwd_val]
      exact congrArg (MelonVert.inner i₁) (Fin.ext (by dsimp; omega))
    | inner i' j' =>
      obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len i₁ i' j j').mp h
      · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj'_odd : Odd j'.1 := ⟨q, by omega⟩
          have hj'_mem : MelonVert.inner i₁ j' ∈ U := (h1U.2.2.2 j').mpr hj'_odd
          refine defends_of_equiv h eBwd hBwd_move ⟨⟨.inner i₁ j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
          have hne0 : j'.1 ≠ 0 := by omega
          rw [heBwd_val]
          simp only [evenPairBwdFun, ↓reduceDIte, hne0]
          exact congrArg (MelonVert.inner i₁) (Fin.ext (by dsimp; omega))
        · have hj_mem : MelonVert.inner i₁ j ∈ U := (h1U.2.2.2 j).mpr ⟨q, hq⟩
          refine defends_of_equiv h eFwd hFwd_move ⟨⟨.inner i₁ j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
          have hlt : j.1 + 1 < len i₁ - 1 := by omega
          rw [heFwd_val]
          simp only [evenPairFwdFun, ↓reduceDIte, hlt]
          exact congrArg (MelonVert.inner i₁) (Fin.ext hstep)
      · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj'_odd : Odd j'.1 := ⟨q - 1, by omega⟩
          have hj'_mem : MelonVert.inner i₁ j' ∈ U := (h1U.2.2.2 j').mpr hj'_odd
          refine defends_of_equiv h eFwd hFwd_move ⟨⟨.inner i₁ j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
          have hlt : j'.1 + 1 < len i₁ - 1 := by omega
          rw [heFwd_val]
          simp only [evenPairFwdFun, ↓reduceDIte, hlt]
          exact congrArg (MelonVert.inner i₁) (Fin.ext hstep)
        · have hj_mem : MelonVert.inner i₁ j ∈ U := (h1U.2.2.2 j).mpr ⟨q, hq⟩
          refine defends_of_equiv h eBwd hBwd_move ⟨⟨.inner i₁ j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
          have hne0 : j.1 ≠ 0 := by omega
          rw [heBwd_val]
          simp only [evenPairBwdFun, ↓reduceDIte, hne0]
          exact congrArg (MelonVert.inner i₁) (Fin.ext (by dsimp; omega))
  have defend_inner_path2 : ∀ j : Fin (len i₂ - 1), ∀ w : MelonVert len,
      (melonGraph len).Adj (.inner i₂ j) w → Defends (melonGraph len) U U' (.inner i₂ j) w := by
    intro j w h
    cases w with
    | sink =>
      have hj0 := (melonGraph_adj_sink_inner len i₂ j).mp h.symm
      have hj_mem : MelonVert.inner i₂ j ∈ U := (h2U.1.2 j).mpr ⟨0, by omega⟩
      refine defends_of_equiv h eFwd hFwd_move ⟨⟨.inner i₂ j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
      rw [heFwd_val]
      simp [evenPairFwdFun, hne.symm, hj0]
    | source =>
      have hjL := (melonGraph_adj_source_inner len i₂ j).mp h.symm
      obtain ⟨m, hm⟩ := he₂
      have hj_mem : MelonVert.inner i₂ j ∈ U := (h2U.1.2 j).mpr ⟨m - 1, by omega⟩
      have hnot : ¬ (j.1 + 1 < len i₂ - 1) := by omega
      refine defends_of_equiv h eBwd hBwd_move ⟨⟨.inner i₂ j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
      rw [heBwd_val]
      simp [evenPairBwdFun, hne.symm, hnot]
    | inner i' j' =>
      obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len i₂ i' j j').mp h
      · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj_mem : MelonVert.inner i₂ j ∈ U := (h2U.1.2 j).mpr ⟨q, hq⟩
          have hlt : j.1 + 1 < len i₂ - 1 := by omega
          refine defends_of_equiv h eBwd hBwd_move ⟨⟨.inner i₂ j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [heBwd_val]
          simp only [evenPairBwdFun, hne.symm, ↓reduceDIte, hlt]
          exact congrArg (MelonVert.inner i₂) (Fin.ext hstep)
        · have hj'_mem : MelonVert.inner i₂ j' ∈ U := (h2U.1.2 j').mpr ⟨q + 1, by omega⟩
          have hne0 : j'.1 ≠ 0 := by omega
          refine defends_of_equiv h eFwd hFwd_move ⟨⟨.inner i₂ j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [heFwd_val]
          simp only [evenPairFwdFun, hne.symm, ↓reduceDIte, hne0]
          exact congrArg (MelonVert.inner i₂) (Fin.ext (by dsimp; omega))
      · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj_mem : MelonVert.inner i₂ j ∈ U := (h2U.1.2 j).mpr ⟨q, hq⟩
          have hne0 : j.1 ≠ 0 := by omega
          refine defends_of_equiv h eFwd hFwd_move ⟨⟨.inner i₂ j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [heFwd_val]
          simp only [evenPairFwdFun, hne.symm, ↓reduceDIte, hne0]
          exact congrArg (MelonVert.inner i₂) (Fin.ext (by dsimp; omega))
        · have hj'_mem : MelonVert.inner i₂ j' ∈ U := (h2U.1.2 j').mpr ⟨q, by omega⟩
          have hlt : j'.1 + 1 < len i₂ - 1 := by omega
          refine defends_of_equiv h eBwd hBwd_move ⟨⟨.inner i₂ j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [heBwd_val]
          simp only [evenPairBwdFun, hne.symm, ↓reduceDIte, hlt]
          exact congrArg (MelonVert.inner i₂) (Fin.ext hstep)
  rcases hon with ⟨j, rfl | rfl⟩ | ⟨j, rfl | rfl⟩
  · exact defend_inner_path1 j v hadj
  · exact (defend_inner_path1 j u hadj.symm).symm
  · exact defend_inner_path2 j v hadj
  · exact (defend_inner_path2 j u hadj.symm).symm

/-- **Lemma `le:ciclo_pari`**: in an even `2`-melon graph with paths `P` (`0`) and `P'` (`1`),
if `P` is internal and `P'` is external w.r.t. `U`, and `P'` is internal and `P` is external w.r.t.
`U'`, then every edge of `G` (in particular every single-guarded edge) can be defended by shifting
`U` to `U'` and vice versa. -/
theorem evenTwoMelon_defend_swap {len : Fin 2 → ℕ} (hpos : ∀ i : Fin 2, 1 ≤ len i)
    {U U' : Set (MelonVert len)}
    (h0U : IsInternalPath len U 0) (h1U : IsExternalPath len U 1)
    (h0U' : IsExternalPath len U' 0) (h1U' : IsInternalPath len U' 1)
    {u v : MelonVert len} (hadj : (melonGraph len).Adj u v) :
    Defends (melonGraph len) U U' u v ∧ Defends (melonGraph len) U' U u v := by
  have hno1 : ∀ i : Fin 2, len i ≠ 1 := fun i h1 ↦ by
    have hev : Even (len i) := by
      fin_cases i
      · exact h0U.1
      · exact h1U.1.1
    rw [h1] at hev; exact Nat.not_even_one hev
  have hon : (∃ j, u = .inner 0 j ∨ v = .inner 0 j) ∨ (∃ j, u = .inner 1 j ∨ v = .inner 1 j) := by
    cases u with
    | inner i j =>
      fin_cases i
      · exact Or.inl ⟨j, Or.inl rfl⟩
      · exact Or.inr ⟨j, Or.inl rfl⟩
    | source =>
      cases v with
      | inner i j =>
        fin_cases i
        · exact Or.inl ⟨j, Or.inr rfl⟩
        · exact Or.inr ⟨j, Or.inr rfl⟩
      | source => exact (hadj.ne rfl).elim
      | sink =>
        obtain ⟨i, hi⟩ := (melonGraph_adj_sink_source len).mp hadj.symm
        exact (hno1 i hi).elim
    | sink =>
      cases v with
      | inner i j =>
        fin_cases i
        · exact Or.inl ⟨j, Or.inr rfl⟩
        · exact Or.inr ⟨j, Or.inr rfl⟩
      | sink => exact (hadj.ne rfl).elim
      | source =>
        obtain ⟨i, hi⟩ := (melonGraph_adj_sink_source len).mp hadj
        exact (hno1 i hi).elim
  have hother : ∀ i : Fin 2, i ≠ 0 → i ≠ 1 → ∀ j : Fin (len i - 1),
      MelonVert.inner i j ∈ U ↔ MelonVert.inner i j ∈ U' := by
    intro i hi0 hi1; fin_cases i <;> simp at hi0 hi1
  refine ⟨evenPair_defend_swap (by decide) (hpos 0) (hpos 1) h0U h1U h0U' h1U' hother hadj hon,
    evenPair_defend_swap (by decide) (hpos 1) (hpos 0) h1U' h0U' h1U h0U
      (fun i hi1 hi0 j ↦ (hother i hi0 hi1 j).symm) hadj hon.symm⟩

/-- Configuration `U_i` for an even `k`-melon graph: path `i` is external and all other paths
`j ≠ i` are internal (with `source, sink ∈ U_i`). -/
def evenMelonConfig {k : ℕ} (len : Fin k → ℕ) (i₀ : Fin k) : Set (MelonVert len) :=
  {v | match v with
    | .source => True
    | .sink => True
    | .inner i j => if i = i₀ then Even j.1 else Odd j.1}

/-- **Theorem `lem:evenmelon`**: for an even `k`-melon graph with `k ≥ 3`,
`evc(G) = vc(G) + 1`, and `𝒰 = {evenMelonConfig len i | i : Fin k}` is a minimum eternal vertex
cover class of `G`. -/
theorem evenMelon_evc_eq_vc_add_one {k : ℕ} (hk : 3 ≤ k) {len : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ len i) (heven : IsEvenMelonLengths len) :
    eternalVertexCoverNum (melonGraph len) = (melonGraph len).vertexCoverNum + 1 ∧
    IsMinEternalVertexCoverClass (melonGraph len) (Set.range (evenMelonConfig len)) := by
  have heven_all : evenPathSet len = Finset.univ := by
    ext i; simp [heven i]
  have heven2 : 2 ≤ (evenPathSet len).card := by
    rw [heven_all, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨hvc_eq, hmin_struct⟩ := melonGraph_vc_of_two_le_even hk hpos heven2
  -- Lower bound `vc(G) + 1 ≤ evc(G)`: every minimum VC makes path `0` internal, so `inner 0 0 ∉ U`.
  let i0 : Fin k := ⟨0, by omega⟩
  have hlen0_ge2 : 2 ≤ len i0 := by obtain ⟨m, hm⟩ := heven i0; have := hpos i0; omega
  have hlb : (melonGraph len).vertexCoverNum + 1 ≤ eternalVertexCoverNum (melonGraph len) := by
    refine vertexCoverNum_add_one_le_eternalVertexCoverNum_of_fixed_edge
      (v := .sink) (w := .inner i0 ⟨0, by omega⟩)
      ((melonGraph_adj_sink_inner len i0 _).mpr rfl) fun U hU hUcard ↦ ?_
    have hint := (hmin_struct U hU (hvc_eq ▸ hUcard)).2.2 i0 (mem_evenPathSet.mpr (heven i0))
    intro hmem
    exact Nat.not_odd_zero ((hint.2.2.2 _).mp hmem)
  -- Each `evenMelonConfig len i₀` is a vertex cover of size `vc(G) + 1`.
  have hcfg_vc : ∀ i₀ : Fin k, (melonGraph len).IsVertexCover (evenMelonConfig len i₀) := by
    intro i₀ u v hadj
    cases u with
    | source => exact Or.inl trivial
    | sink => exact Or.inl trivial
    | inner i₁ j₁ =>
      cases v with
      | source => exact Or.inr trivial
      | sink => exact Or.inr trivial
      | inner i₂ j₂ =>
        obtain ⟨rfl, h | h⟩ := (melonGraph_adj_inner_inner len i₁ i₂ j₁ j₂).mp hadj
        · by_cases hi : i₁ = i₀
          · simp only [evenMelonConfig, Set.mem_ofPred_eq, hi, ↓reduceIte]
            rcases Nat.even_or_odd j₁.1 with he | ⟨q, hq⟩
            · exact Or.inl he
            · exact Or.inr ⟨q + 1, by omega⟩
          · simp only [evenMelonConfig, Set.mem_ofPred_eq, hi, ↓reduceIte]
            rcases Nat.even_or_odd j₁.1 with ⟨q, hq⟩ | ho
            · exact Or.inr ⟨q, by omega⟩
            · exact Or.inl ho
        · by_cases hi : i₁ = i₀
          · simp only [evenMelonConfig, Set.mem_ofPred_eq, hi, ↓reduceIte]
            rcases Nat.even_or_odd j₂.1 with he | ⟨q, hq⟩
            · exact Or.inr he
            · exact Or.inl ⟨q + 1, by omega⟩
          · simp only [evenMelonConfig, Set.mem_ofPred_eq, hi, ↓reduceIte]
            rcases Nat.even_or_odd j₂.1 with ⟨q, hq⟩ | ho
            · exact Or.inl ⟨q, by omega⟩
            · exact Or.inr ho
  have hcfg_card : ∀ i₀ : Fin k,
      (evenMelonConfig len i₀).encard = (melonGraph len).vertexCoverNum + 1 := by
    intro i₀
    rw [hvc_eq, ← (Set.toFinite _).cast_ncard_eq, ncard_melonVert_eq]
    have hs : MelonVert.source (len := len) ∈ evenMelonConfig len i₀ := trivial
    have ht : MelonVert.sink (len := len) ∈ evenMelonConfig len i₀ := trivial
    rw [terminalCard_of_mem_mem hs ht]
    have hsum : ∑ i : Fin k, pathInnerCard len (evenMelonConfig len i₀) i =
        melonInnerBase len + 1 := by
      have hterm : ∀ i : Fin k, pathInnerCard len (evenMelonConfig len i₀) i =
          (len i - 1) / 2 + if i = i₀ then 1 else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          have hext : IsExternalInner len (evenMelonConfig len i) i :=
            ⟨heven i, fun j ↦ by simp [evenMelonConfig]⟩
          rw [pathInnerCard_of_isExternalInner (hpos i) hext]
          simp only [↓reduceIte]
          obtain ⟨m, hm⟩ := heven i; have := hpos i; omega
        · have hint : IsInternalPath len (evenMelonConfig len i₀) i :=
            ⟨heven i, trivial, trivial, fun j ↦ by simp [evenMelonConfig, hi]⟩
          rw [pathInnerCard_of_isInternalPath (hpos i) hint]
          simp only [hi, ↓reduceIte]
          obtain ⟨m, hm⟩ := heven i; have := hpos i; omega
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsum]
    norm_cast
  -- Prove `Set.range (evenMelonConfig len)` is an eternal vertex cover class of size `vc(G) + 1`.
  have hclass : IsEternalVertexCoverClass (melonGraph len) (Set.range (evenMelonConfig len))
      ((melonGraph len).vertexCoverNum + 1) := by
    refine ⟨⟨evenMelonConfig len i0, i0, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨i₀, rfl⟩; exact ⟨hcfg_vc i₀, hcfg_card i₀⟩
    · rintro _ ⟨i₀, rfl⟩ u v hadj
      have hno1 : ∀ i : Fin k, len i ≠ 1 := fun i h1 ↦ by
        have := heven i; rw [h1] at this; exact Nat.not_even_one this
      have hex_inner : ∃ i j, u = .inner i j ∨ v = .inner i j := by
        cases u with
        | inner i j => exact ⟨i, j, Or.inl rfl⟩
        | source =>
          cases v with
          | inner i j => exact ⟨i, j, Or.inr rfl⟩
          | source => exact (hadj.ne rfl).elim
          | sink =>
            obtain ⟨i, hi⟩ := (melonGraph_adj_sink_source len).mp hadj.symm
            exact (hno1 i hi).elim
        | sink =>
          cases v with
          | inner i j => exact ⟨i, j, Or.inr rfl⟩
          | sink => exact (hadj.ne rfl).elim
          | source =>
            obtain ⟨i, hi⟩ := (melonGraph_adj_sink_source len).mp hadj
            exact (hno1 i hi).elim
      obtain ⟨j_idx, j_pos, hj_eq⟩ := hex_inner
      -- Choose an internal path `i₁ ≠ i₀` to swap with `i₀`.
      let i₁ : Fin k :=
        if j_idx = i₀ then
          if i₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        else j_idx
      have hi₁_ne : i₁ ≠ i₀ := by
        dsimp [i₁]
        split_ifs with h1 h2
        · intro h; have hv : (1 : ℕ) = i₀.1 := congrArg Fin.val h; omega
        · intro h; exact h2 (congrArg Fin.val h).symm
        · exact h1
      have hon : (∃ j, u = .inner i₁ j ∨ v = .inner i₁ j) ∨
          (∃ j, u = .inner i₀ j ∨ v = .inner i₀ j) := by
        by_cases hj : j_idx = i₀
        · subst hj; exact Or.inr ⟨j_pos, hj_eq⟩
        · have : i₁ = j_idx := by simp [i₁, hj]
          rw [this]; exact Or.inl ⟨j_pos, hj_eq⟩
      refine ⟨evenMelonConfig len i₁, ⟨i₁, rfl⟩,
        evenPair_defend_swap hi₁_ne (hpos i₁) (hpos i₀) ?_ ?_ ?_ ?_ ?_ hadj hon⟩
      · exact ⟨heven i₁, trivial, trivial, fun j ↦ by simp [evenMelonConfig, hi₁_ne]⟩
      · exact ⟨⟨heven i₀, fun j ↦ by simp [evenMelonConfig]⟩, trivial, trivial⟩
      · exact ⟨⟨heven i₁, fun j ↦ by simp [evenMelonConfig]⟩, trivial, trivial⟩
      · exact ⟨heven i₀, trivial, trivial, fun j ↦ by simp [evenMelonConfig, hi₁_ne.symm]⟩
      · intro i hi1 hi0 j; simp [evenMelonConfig, hi1, hi0]
  have hevc_eq : eternalVertexCoverNum (melonGraph len) = (melonGraph len).vertexCoverNum + 1 :=
    le_antisymm hclass.eternalVertexCoverNum_le hlb
  refine ⟨hevc_eq, ?_⟩
  rw [isMinEternalVertexCoverClass_iff, hevc_eq]
  exact hclass

end EvenMelon

end Papers.arxiv_2504_04897
