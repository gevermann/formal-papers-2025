module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kalinowski, Monika Pilśniak,
   Magdalena Prorok, "Distinguishing symmetric digraphs by proper arc-colourings of type I",
   arXiv:2506.13979, https://arxiv.org/abs/2506.13979, DOI:
   https://doi.org/10.1016/j.disc.2025.114816. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ArcColoring
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Distinguishing Type I Arc-Colourings of Special Symmetric Digraph Families

This module formalizes the special-family exact evaluations and maximum-degree-at-most-two base
cases for distinguishing proper arc-colourings of type I on symmetric digraphs
(`SimpleGraph.toDigraph`), proved under standard Lean axioms:

1. **Poljak–Rödl bridge and basic monotonicity (`poljak_rodl`,
   `typeIArcChromaticIndex_le_distTypeIArcChromaticIndex`)**:
   The type I arc-chromatic index formula via central binomial coefficients and the lower bound
   `χ'_{1,2} ≤ χ'_{D_{1,2}}` on connected finite simple graphs.
2. **Complete symmetric digraphs (`isDistinguishingArcColoring_of_isTypeI_completeGraph`,
   `distTypeIArcChromaticIndex_completeGraph`)**:
   Every proper arc-colouring of type I of a complete symmetric digraph is automatically
   distinguishing, yielding equality `χ'_{D_{1,2}}(K_n) = χ'_{1,2}(K_n)`.
3. **Symmetric paths and cycles (`distTypeIArcChromaticIndex_pathGraph_even`,
   `distTypeIArcChromaticIndex_pathGraph_odd`, `distTypeIArcChromaticIndex_cycleGraph`)**:
   Exact evaluations `χ'_{D_{1,2}}(P_{2k}) = 2`, `χ'_{D_{1,2}}(P_{2k+1}) = 3` (`k ≥ 1`), and
   `χ'_{D_{1,2}}(C_n) = 3` (`n ≥ 3`), together with `χ'_{1,2}(C_n) = 3` for odd cycles.
4. **Connected graphs with `Δ(G) ≤ 2` (`distTypeIArcChromaticIndex_eq_two_of_maxDegree_eq_one`,
   `distTypeIArcChromaticIndex_le_of_maxDegree_le_two`)**:
   Classification of finite connected simple graphs of maximum degree at most `2` into paths and
   cycles, establishing `χ'_{D_{1,2}}(G) ≤ ⌈2√Δ(G)⌉` for all `Δ(G) ≤ 2`.
5. **Ceiling-square-root inequalities and symmetric stars
   (`le_div_two_mul_sub_div_two_ceil_two_sqrt`, `sub_one_mul_lt_of_ceil_two_sqrt`,
   `distTypeIArcChromaticIndex_completeBipartiteGraph_one`,
   `distTypeIArcChromaticIndex_starGraph`)**:
   Exact evaluation `χ'_{D_{1,2}}(K_{1,Δ}) = ⌈2√Δ⌉` and unbounded separation from
   `χ'_{1,2}(K_{1,Δ}) = 2`.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2506_13979

/-! ### 1. Isomorphism Transport, Poljak–Rödl Formula, and Basic Lower Bound -/

private def toDigraphIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.toDigraph.Iso H.toDigraph where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.toDigraph_adj]
    exact e.map_rel_iff

/-- Graph isomorphisms preserve the type I arc-chromatic index of the associated symmetric
digraph. -/
theorem typeIArcChromaticIndex_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.toDigraph.typeIArcChromaticIndex = H.toDigraph.typeIArcChromaticIndex :=
  (toDigraphIso e).typeIArcChromaticIndex_eq

/-- Graph isomorphisms preserve the distinguishing type I arc-chromatic index of the associated
symmetric digraph. -/
theorem distTypeIArcChromaticIndex_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.toDigraph.distTypeIArcChromaticIndex = H.toDigraph.distTypeIArcChromaticIndex :=
  (toDigraphIso e).distTypeIArcChromaticIndex_eq

private lemma not_typeIArcColorable_of_adj_of_lt_two {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) {m : ℕ} (hm : m < 2) : ¬ G.toDigraph.TypeIArcColorable m := by
  have huv' : G.toDigraph.Adj u v := huv
  have hvu' : G.toDigraph.Adj v u := huv.symm
  interval_cases m
  · rw [Digraph.typeIArcColorable_zero_iff]
    exact fun h ↦ h.false ⟨(u, v), huv'⟩
  · rw [Digraph.typeIArcColorable_iff]
    rintro ⟨c, hc⟩
    rw [Digraph.isTypeIArcColoring_iff] at hc
    exact hc huv' hvu' (Subsingleton.elim _ _)

private lemma not_distTypeIArcColorable_of_adj_of_lt_two {V : Type*} {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) {m : ℕ} (hm : m < 2) :
    ¬ G.toDigraph.DistTypeIArcColorable m :=
  fun h ↦ not_typeIArcColorable_of_adj_of_lt_two huv hm h.typeIArcColorable

/-- Poljak–Rödl formula for the type I arc-chromatic index of a finite symmetric digraph in terms
of the chromatic number of the underlying simple graph and central binomial coefficients. -/
theorem poljak_rodl {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.toDigraph.typeIArcChromaticIndex =
      sInf {k : ℕ | G.chromaticNumber ≤ (k.choose (k / 2) : ℕ∞)} :=
  G.typeIArcChromaticIndex_toDigraph

/-- For any connected simple graph on a finite vertex type, the type I arc-chromatic index of its
symmetric digraph does not exceed its distinguishing type I arc-chromatic index. -/
theorem typeIArcChromaticIndex_le_distTypeIArcChromaticIndex {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.Connected) :
    G.toDigraph.typeIArcChromaticIndex ≤ G.toDigraph.distTypeIArcChromaticIndex :=
  hG.typeIArcChromaticIndex_toDigraph_le_distTypeIArcChromaticIndex

/-! ### 2. Complete Symmetric Digraphs -/

/-- Every proper arc-colouring of type I of a complete symmetric digraph is distinguishing: if an
automorphism `φ` moved a vertex `u` to `v = φ u ≠ u`, the consecutive arcs `(u, v)` and
`(v, φ v)` would share a colour. -/
theorem isDistinguishingArcColoring_of_isTypeI_completeGraph {V α : Type*}
    (c : (completeGraph V).toDigraph.arcSet → α)
    (hc : (completeGraph V).toDigraph.IsTypeIArcColoring c) :
    (completeGraph V).toDigraph.IsDistinguishingArcColoring c := by
  rw [Digraph.isDistinguishingArcColoring_iff]
  intro φ hφ
  ext u
  rw [RelIso.refl_apply]
  by_contra hne
  have huv : (completeGraph V).toDigraph.Adj u (φ u) := Ne.symm hne
  have hvw : (completeGraph V).toDigraph.Adj (φ u) (φ (φ u)) := φ.map_rel_iff.mpr huv
  rw [Digraph.arcColoringPreservedBy_iff] at hφ
  rw [Digraph.isTypeIArcColoring_iff] at hc
  exact hc huv hvw (hφ huv).symm

/-- On any vertex type `V`, the distinguishing type I arc-chromatic index of `(completeGraph V)`
equals its type I arc-chromatic index. -/
theorem distTypeIArcChromaticIndex_completeGraph_eq_typeIArcChromaticIndex (V : Type*) :
    (completeGraph V).toDigraph.distTypeIArcChromaticIndex =
      (completeGraph V).toDigraph.typeIArcChromaticIndex := by
  have hiff : ∀ k : ℕ, (completeGraph V).toDigraph.DistTypeIArcColorable k ↔
      (completeGraph V).toDigraph.TypeIArcColorable k := by
    intro k
    rw [Digraph.distTypeIArcColorable_iff, Digraph.typeIArcColorable_iff]
    exact ⟨fun ⟨c, hc, _⟩ ↦ ⟨c, hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨c, hc, isDistinguishingArcColoring_of_isTypeI_completeGraph c hc⟩⟩
  have heq : (completeGraph V).toDigraph.edistTypeIArcChromaticIndex =
      (completeGraph V).toDigraph.etypeIArcChromaticIndex := by
    simp only [Digraph.edistTypeIArcChromaticIndex_def, Digraph.etypeIArcChromaticIndex_def,
      Set.mem_ofPred_eq, hiff]
  simpa only [Digraph.distTypeIArcChromaticIndex_def,
    Digraph.typeIArcChromaticIndex_def] using congrArg ENat.toNat heq

/-- On any `Fintype` vertex set `V`, the distinguishing and ordinary type I arc-chromatic indices
of `(completeGraph V).toDigraph` coincide and equal
`sInf {k : ℕ | Fintype.card V ≤ k.choose (k / 2)}`. -/
theorem distTypeIArcChromaticIndex_completeGraph_of_fintype (V : Type*) [Fintype V] :
    (completeGraph V).toDigraph.distTypeIArcChromaticIndex =
        (completeGraph V).toDigraph.typeIArcChromaticIndex ∧
      (completeGraph V).toDigraph.typeIArcChromaticIndex =
        sInf {k : ℕ | Fintype.card V ≤ k.choose (k / 2)} := by
  refine ⟨distTypeIArcChromaticIndex_completeGraph_eq_typeIArcChromaticIndex V, ?_⟩
  rw [(completeGraph V).typeIArcChromaticIndex_toDigraph]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, SimpleGraph.chromaticNumber_top, Nat.cast_le]

/-- On `completeGraph (Fin n)`, the distinguishing and ordinary type I arc-chromatic indices
coincide and equal `sInf {k : ℕ | n ≤ k.choose (k / 2)}`. -/
theorem distTypeIArcChromaticIndex_completeGraph (n : ℕ) :
    (completeGraph (Fin n)).toDigraph.distTypeIArcChromaticIndex =
        (completeGraph (Fin n)).toDigraph.typeIArcChromaticIndex ∧
      (completeGraph (Fin n)).toDigraph.typeIArcChromaticIndex =
        sInf {k : ℕ | n ≤ k.choose (k / 2)} := by
  simpa [Fintype.card_fin] using distTypeIArcChromaticIndex_completeGraph_of_fintype (Fin n)

/-! ### 3. Symmetric Paths and Cycles -/

private lemma distTypeIArcChromaticIndex_eq_zero_of_subsingleton {V : Type*} [Subsingleton V]
    (G : SimpleGraph V) : G.toDigraph.distTypeIArcChromaticIndex = 0 := by
  have h0 : G.toDigraph.DistTypeIArcColorable 0 := by
    rw [Digraph.distTypeIArcColorable_zero_iff]
    refine ⟨⟨fun e ↦ ?_⟩, inferInstance⟩
    exact e.2.ne (Subsingleton.elim e.1.1 e.1.2)
  exact Nat.eq_zero_of_le_zero
    ((Digraph.distTypeIArcChromaticIndex_le_iff ⟨0, h0⟩).mpr h0)

/-- The empty path `pathGraph 0` has distinguishing type I arc-chromatic index `0`. -/
theorem distTypeIArcChromaticIndex_pathGraph_zero :
    (pathGraph 0).toDigraph.distTypeIArcChromaticIndex = 0 :=
  distTypeIArcChromaticIndex_eq_zero_of_subsingleton (pathGraph 0)

/-- The trivial one-vertex path `pathGraph 1` has distinguishing type I arc-chromatic index
`0`. -/
theorem distTypeIArcChromaticIndex_pathGraph_one :
    (pathGraph 1).toDigraph.distTypeIArcChromaticIndex = 0 :=
  distTypeIArcChromaticIndex_eq_zero_of_subsingleton (pathGraph 1)

private lemma pathGraph_iso_zero_val_or {m : ℕ} (hm : 2 ≤ m)
    (φ : (pathGraph m).toDigraph.Iso (pathGraph m).toDigraph) :
    (φ ⟨0, by omega⟩).val = 0 ∨ (φ ⟨0, by omega⟩).val = m - 1 := by
  set x₀ := φ ⟨0, by omega⟩
  by_contra h
  let a : Fin m := ⟨x₀.val - 1, by omega⟩
  let b : Fin m := ⟨x₀.val + 1, by omega⟩
  have ha : (pathGraph m).toDigraph.Adj x₀ a := by
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj]; dsimp [a]; omega
  have hb : (pathGraph m).toDigraph.Adj x₀ b := by
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj]; dsimp [b]; omega
  have ha' : (pathGraph m).Adj ⟨0, by omega⟩ (φ.symm a) := by
    simpa [x₀, SimpleGraph.toDigraph_adj] using φ.symm.map_rel_iff.mpr ha
  have hb' : (pathGraph m).Adj ⟨0, by omega⟩ (φ.symm b) := by
    simpa [x₀, SimpleGraph.toDigraph_adj] using φ.symm.map_rel_iff.mpr hb
  rw [SimpleGraph.pathGraph_adj] at ha' hb'
  have hab_symm : φ.symm a = φ.symm b := by ext; dsimp at ha' hb'; omega
  have hab : a.val = b.val := congrArg Fin.val (φ.symm.injective hab_symm)
  dsimp [a, b] at hab
  omega

private lemma pathGraph_iso_eq_refl_or_rev {m : ℕ} (hm : 2 ≤ m)
    (φ : (pathGraph m).toDigraph.Iso (pathGraph m).toDigraph) :
    (∀ i : Fin m, φ i = i) ∨ (∀ i : Fin m, (φ i).val = m - 1 - i.val) := by
  rcases pathGraph_iso_zero_val_or hm φ with h0 | hm1
  · left
    suffices ∀ k : ℕ, (hk : k < m) → (φ ⟨k, hk⟩).val = k by
      intro i; ext; exact this i.val i.isLt
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      match k with
      | 0 => exact h0
      | 1 =>
        have hadj : (pathGraph m).toDigraph.Adj ⟨0, by omega⟩ ⟨1, hk⟩ := by
          rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj]; simp
        have hmap := φ.map_rel_iff.mpr hadj
        rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj] at hmap
        have h0' : (φ ⟨0, by omega⟩).val = 0 := h0
        omega
      | k + 2 =>
        have hk0 := ih k (by omega) (by omega)
        have hk1 := ih (k + 1) (by omega) (by omega)
        have hadj : (pathGraph m).toDigraph.Adj ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ := by
          rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj]; simp
        have hmap := φ.map_rel_iff.mpr hadj
        rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj] at hmap
        rcases hmap with hstep | hback
        · omega
        · exfalso
          have heq : φ ⟨k + 2, hk⟩ = φ ⟨k, by omega⟩ := by ext; omega
          have hidx := congrArg Fin.val (φ.injective heq)
          dsimp at hidx; omega
  · right
    suffices ∀ k : ℕ, (hk : k < m) → (φ ⟨k, hk⟩).val = m - 1 - k by
      intro i; exact this i.val i.isLt
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      match k with
      | 0 => simpa using hm1
      | 1 =>
        have hadj : (pathGraph m).toDigraph.Adj ⟨0, by omega⟩ ⟨1, hk⟩ := by
          rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj]; simp
        have hmap := φ.map_rel_iff.mpr hadj
        rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj] at hmap
        have h0' : (φ ⟨0, by omega⟩).val = m - 1 := hm1
        have hlt : (φ ⟨1, hk⟩).val < m := (φ ⟨1, hk⟩).isLt
        omega
      | k + 2 =>
        have hk0 := ih k (by omega) (by omega)
        have hk1 := ih (k + 1) (by omega) (by omega)
        have hadj : (pathGraph m).toDigraph.Adj ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ := by
          rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj]; simp
        have hmap := φ.map_rel_iff.mpr hadj
        rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj] at hmap
        rcases hmap with hback | hstep
        · exfalso
          have heq : φ ⟨k + 2, hk⟩ = φ ⟨k, by omega⟩ := by ext; omega
          have hidx := congrArg Fin.val (φ.injective heq)
          dsimp at hidx; omega
        · omega

private lemma pathGraph_two_coloring_forced {m : ℕ} (hm : 2 ≤ m)
    {c : (pathGraph m).toDigraph.arcSet → Fin 2}
    (hc : (pathGraph m).toDigraph.IsTypeIArcColoring c) :
    ∃ α : ℕ, α < 2 ∧
      ∀ ⦃u v : Fin m⦄ (huv : (pathGraph m).toDigraph.Adj u v),
        (c ⟨(u, v), huv⟩).val = (α + u.val) % 2 := by
  let u₀ : Fin m := ⟨0, by omega⟩
  let u₁ : Fin m := ⟨1, by omega⟩
  have h01 : (pathGraph m).toDigraph.Adj u₀ u₁ := by
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj]; simp [u₀, u₁]
  refine ⟨(c ⟨(u₀, u₁), h01⟩).val, (c _).isLt, ?_⟩
  set α := (c ⟨(u₀, u₁), h01⟩).val
  have hα : α < 2 := (c _).isLt
  rw [Digraph.isTypeIArcColoring_iff] at hc
  have hind : ∀ i : ℕ, (hi : i + 1 < m) →
      (∀ h : (pathGraph m).toDigraph.Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩,
        (c ⟨(⟨i, by omega⟩, ⟨i + 1, hi⟩), h⟩).val = (α + i) % 2) ∧
      (∀ h : (pathGraph m).toDigraph.Adj ⟨i + 1, hi⟩ ⟨i, by omega⟩,
        (c ⟨(⟨i + 1, hi⟩, ⟨i, by omega⟩), h⟩).val = (α + (i + 1)) % 2) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨fun _ ↦ ?_, fun h10 ↦ ?_⟩
      · change α = (α + 0) % 2; omega
      · have hne : α ≠ (c ⟨(⟨0 + 1, hi⟩, ⟨0, by omega⟩), h10⟩).val :=
          Fin.val_ne_of_ne (hc h01 h10)
        have hlt := (c ⟨(⟨0 + 1, hi⟩, ⟨0, by omega⟩), h10⟩).isLt
        omega
    | succ i ih =>
      intro hi
      have hi' : i + 1 < m := by omega
      have hprev : (pathGraph m).toDigraph.Adj ⟨i, by omega⟩ ⟨i + 1, hi'⟩ := by
        rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj]; simp
      have hp_val := (ih hi').1 hprev
      have hfwd : ∀ h : (pathGraph m).toDigraph.Adj ⟨i + 1, hi'⟩ ⟨i + 1 + 1, hi⟩,
          (c ⟨(⟨i + 1, hi'⟩, ⟨i + 1 + 1, hi⟩), h⟩).val = (α + (i + 1)) % 2 := by
        intro h
        have hne := Fin.val_ne_of_ne (hc hprev h)
        rw [hp_val] at hne
        have hlt := (c ⟨(⟨i + 1, hi'⟩, ⟨i + 1 + 1, hi⟩), h⟩).isLt
        omega
      refine ⟨hfwd, fun hbwd ↦ ?_⟩
      have h12 : (pathGraph m).toDigraph.Adj ⟨i + 1, hi'⟩ ⟨i + 1 + 1, hi⟩ := by
        rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj]; simp
      have h12_val := hfwd h12
      have hne := Fin.val_ne_of_ne (hc h12 hbwd)
      rw [h12_val] at hne
      have hlt := (c ⟨(⟨i + 1 + 1, hi⟩, ⟨i + 1, hi'⟩), hbwd⟩).isLt
      omega
  intro u v huv
  have huv_adj : u.val + 1 = v.val ∨ v.val + 1 = u.val := by
    simpa [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj] using huv
  rcases huv_adj with h1 | h2
  · have hu : u.val + 1 < m := by omega
    have heq : (⟨u.val + 1, hu⟩ : Fin m) = v := by ext; exact h1
    subst heq
    exact (hind u.val hu).1 huv
  · have hv : v.val + 1 < m := by omega
    have heq : (⟨v.val + 1, hv⟩ : Fin m) = u := by ext; exact h2
    subst heq
    exact (hind v.val hv).2 huv

/-- For every `k ≥ 1`, the symmetric path `(pathGraph (2 * k)).toDigraph` of even order has
distinguishing type I arc-chromatic index `2`. -/
theorem distTypeIArcChromaticIndex_pathGraph_even {k : ℕ} (hk : 1 ≤ k) :
    (pathGraph (2 * k)).toDigraph.distTypeIArcChromaticIndex = 2 := by
  have hconn : (pathGraph (2 * k)).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  rw [Digraph.distTypeIArcChromaticIndex_eq_iff hconn.exists_distTypeIArcColorable_toDigraph]
  let u₀ : Fin (2 * k) := ⟨0, by omega⟩
  let u₁ : Fin (2 * k) := ⟨1, by omega⟩
  have h01 : (pathGraph (2 * k)).Adj u₀ u₁ := by
    rw [SimpleGraph.pathGraph_adj]; simp [u₀, u₁]
  refine ⟨?_, fun m hm ↦ not_distTypeIArcColorable_of_adj_of_lt_two h01 hm⟩
  rw [Digraph.distTypeIArcColorable_iff]
  let col : Fin (2 * k) → Fin 2 := fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩
  let c : (pathGraph (2 * k)).toDigraph.arcSet → Fin 2 := fun e ↦ col e.1.2
  refine ⟨c, ?_, ?_⟩
  · refine (pathGraph (2 * k)).toDigraph_isTypeIArcColoring_of_mem_sdiff
      (fun v ↦ {col v}) fun u v huv ↦ ?_
    rw [mem_sdiff, mem_singleton, mem_singleton]
    rw [SimpleGraph.pathGraph_adj] at huv
    refine ⟨rfl, fun heq ↦ ?_⟩
    have hval : v.val % 2 = u.val % 2 := congrArg Fin.val heq
    omega
  · rw [Digraph.isDistinguishingArcColoring_iff]
    intro φ hφ
    rcases pathGraph_iso_eq_refl_or_rev (by omega) φ with hid | hrev
    · exact RelIso.ext hid
    · exfalso
      rw [Digraph.arcColoringPreservedBy_iff] at hφ
      have heq : (φ u₁).val % 2 = 1 % 2 := congrArg Fin.val (hφ (u := u₀) (v := u₁) h01)
      have hrev1 : (φ u₁).val = 2 * k - 1 - 1 := hrev u₁
      rw [hrev1] at heq
      omega

private lemma val_ite_two_mod {P : Prop} [Decidable P] (x : ℕ) :
    (if P then (2 : Fin 3) else ⟨x % 2, by omega⟩).val = if P then 2 else x % 2 := by
  split_ifs <;> rfl

/-- For every `k ≥ 1`, the symmetric path `(pathGraph (2 * k + 1)).toDigraph` of odd order at
least `3` has distinguishing type I arc-chromatic index `3`. -/
theorem distTypeIArcChromaticIndex_pathGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    (pathGraph (2 * k + 1)).toDigraph.distTypeIArcChromaticIndex = 3 := by
  have hconn : (pathGraph (2 * k + 1)).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  rw [Digraph.distTypeIArcChromaticIndex_eq_iff hconn.exists_distTypeIArcColorable_toDigraph]
  let u₀ : Fin (2 * k + 1) := ⟨0, by omega⟩
  let u₁ : Fin (2 * k + 1) := ⟨1, by omega⟩
  have h01 : (pathGraph (2 * k + 1)).Adj u₀ u₁ := by
    rw [SimpleGraph.pathGraph_adj]; simp [u₀, u₁]
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [Digraph.distTypeIArcColorable_iff]
    let c : (pathGraph (2 * k + 1)).toDigraph.arcSet → Fin 3 := fun e ↦
      if e.1.1.val = 0 ∧ e.1.2.val = 1 then 2 else ⟨e.1.2.val % 2, by omega⟩
    refine ⟨c, ?_, ?_⟩
    · rw [Digraph.isTypeIArcColoring_iff]
      intro u v w huv hvw heq
      have huv' : u.val + 1 = v.val ∨ v.val + 1 = u.val := by
        simpa [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj] using huv
      have hvw' : v.val + 1 = w.val ∨ w.val + 1 = v.val := by
        simpa [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj] using hvw
      have hval := congrArg Fin.val heq
      dsimp [c] at hval
      rw [val_ite_two_mod, val_ite_two_mod] at hval
      split_ifs at hval <;> omega
    · rw [Digraph.isDistinguishingArcColoring_iff]
      intro φ hφ
      rw [Digraph.arcColoringPreservedBy_iff] at hφ
      have heq : (if (φ u₀).val = 0 ∧ (φ u₁).val = 1 then 2 else (φ u₁).val % 2) = 2 := by
        have hraw := congrArg Fin.val (hφ (u := u₀) (v := u₁) h01)
        simpa [c, val_ite_two_mod, u₀, u₁] using hraw
      have hφ0 : (φ u₀).val = 0 := by
        split_ifs at heq with h
        · exact h.1
        · omega
      rcases pathGraph_iso_eq_refl_or_rev (by omega) φ with hid | hrev
      · exact RelIso.ext hid
      · exfalso
        have h0 : (φ u₀).val = 2 * k + 1 - 1 - 0 := hrev u₀
        omega
  · by_cases hm2 : m < 2
    · exact not_distTypeIArcColorable_of_adj_of_lt_two h01 hm2
    · have hm_eq : m = 2 := by omega
      subst hm_eq
      rw [Digraph.distTypeIArcColorable_iff]
      rintro ⟨c, hc, hd⟩
      obtain ⟨α, _, hforced⟩ := pathGraph_two_coloring_forced (by omega) hc
      let revIso : (pathGraph (2 * k + 1)).toDigraph.Iso (pathGraph (2 * k + 1)).toDigraph :=
        toDigraphIso (TauCeti.pathGraphRevIso (2 * k + 1))
      have hpres : (pathGraph (2 * k + 1)).toDigraph.ArcColoringPreservedBy c revIso := by
        rw [Digraph.arcColoringPreservedBy_iff]
        intro u v huv
        ext
        rw [hforced (revIso.map_rel_iff.mpr huv), hforced huv]
        have hu : (revIso u).val = 2 * k - u.val := by
          simp [revIso, toDigraphIso, TauCeti.pathGraphRevIso_apply, Fin.rev]
        have hlt := u.isLt
        rw [hu]
        omega
      rw [Digraph.isDistinguishingArcColoring_iff] at hd
      have hid := congrArg (fun f : (pathGraph (2 * k + 1)).toDigraph.Iso _ ↦
        (f u₀).val) (hd revIso hpres)
      simp [revIso, toDigraphIso, TauCeti.pathGraphRevIso_apply, Fin.rev, u₀] at hid
      omega

private lemma fin_sub_val_eq_one {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (h : (a - b).val = 1) :
    b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = n - 1) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.sub_def] at h
  dsimp only at h
  by_cases hle : b.val ≤ a.val
  · have hrew : (n - b.val + a.val) % n = a.val - b.val := by
      have hsum : n - b.val + a.val = n + (a.val - b.val) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hrew] at h
    omega
  · have hrew : (n - b.val + a.val) % n = n - b.val + a.val := Nat.mod_eq_of_lt (by omega)
    rw [hrew] at h
    omega

private lemma cycleGraph_adj_val_cases {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (huv : (cycleGraph n).Adj u v) :
    u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = 0) := by
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h1 | h2
  · rcases fin_sub_val_eq_one hn h1 with h | ⟨hu, hv⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))
  · rcases fin_sub_val_eq_one hn h2 with h | ⟨hv, hu⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨hu, hv⟩))

private lemma cycleGraph_iso_eq_refl_of_fix_zero_one {n : ℕ} (hn : 3 ≤ n)
    (φ : (cycleGraph n).toDigraph.Iso (cycleGraph n).toDigraph)
    (h0 : (φ ⟨0, by omega⟩).val = 0) (h1 : (φ ⟨1, by omega⟩).val = 1) :
    φ = RelIso.refl _ := by
  suffices ∀ r : ℕ, (hr : r < n) → (φ ⟨r, hr⟩).val = r by
    ext i
    exact this i.val i.isLt
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rcases r with _ | _ | r
    · exact h0
    · exact h1
    · set x : Fin n := ⟨r, by omega⟩
      set y : Fin n := ⟨r + 1, by omega⟩
      set z : Fin n := ⟨r + 2, hr⟩
      have hx : (φ x).val = r := ih r (by omega) (by omega)
      have hy : (φ y).val = r + 1 := ih (r + 1) (by omega) (by omega)
      have hyz : (cycleGraph n).Adj y z :=
        SimpleGraph.pathGraph_le_cycleGraph (by rw [SimpleGraph.pathGraph_adj]; left; rfl)
      have hmap : (cycleGraph n).Adj (φ y) (φ z) := by
        simpa [SimpleGraph.toDigraph_adj] using φ.map_rel_iff.mpr hyz
      have hcases := cycleGraph_adj_val_cases hn hmap
      have hne_zx : (φ z).val ≠ r := by
        intro heq
        have hφ_eq : φ z = φ x := Fin.ext (heq.trans hx.symm)
        have hzx := congrArg Fin.val (φ.injective hφ_eq)
        dsimp [x, z] at hzx
        omega
      rcases hcases with hstep | hback | ⟨hy0, _⟩ | ⟨_, hz0⟩ <;> omega

private lemma cycleGraph_even_two_coloring_forced {k : ℕ} (hk : 2 ≤ k)
    {c : (cycleGraph (2 * k)).toDigraph.arcSet → Fin 2}
    (hc : (cycleGraph (2 * k)).toDigraph.IsTypeIArcColoring c) :
    ∃ α : ℕ, α < 2 ∧
      ∀ ⦃u v : Fin (2 * k)⦄ (huv : (cycleGraph (2 * k)).toDigraph.Adj u v),
        (c ⟨(u, v), huv⟩).val = (α + u.val) % 2 := by
  let cPath : (pathGraph (2 * k)).toDigraph.arcSet → Fin 2 := fun e ↦
    c ⟨e.1, SimpleGraph.pathGraph_le_cycleGraph e.2⟩
  have hcPath : (pathGraph (2 * k)).toDigraph.IsTypeIArcColoring cPath := by
    rw [Digraph.isTypeIArcColoring_iff] at hc ⊢
    intro u v w huv hvw
    exact hc (SimpleGraph.pathGraph_le_cycleGraph huv)
      (SimpleGraph.pathGraph_le_cycleGraph hvw)
  obtain ⟨α, hα, hforced⟩ := pathGraph_two_coloring_forced (by omega) hcPath
  refine ⟨α, hα, fun u v huv ↦ ?_⟩
  by_cases hp : (pathGraph (2 * k)).Adj u v
  · exact hforced hp
  · rw [Digraph.isTypeIArcColoring_iff] at hc
    rw [SimpleGraph.pathGraph_adj] at hp
    rcases cycleGraph_adj_val_cases (by omega) huv with h1 | h2 | ⟨hu0, _⟩ | ⟨hum, _⟩
    · exact absurd (Or.inl h1) hp
    · exact absurd (Or.inr h2) hp
    · have h10_p : (pathGraph (2 * k)).Adj ⟨1, by omega⟩ u := by
        rw [SimpleGraph.pathGraph_adj]; right; dsimp; omega
      have h10_val : (c ⟨(⟨1, by omega⟩, u), SimpleGraph.pathGraph_le_cycleGraph h10_p⟩).val =
          (α + 1) % 2 := hforced h10_p
      have hne := Fin.val_ne_of_ne (hc (SimpleGraph.pathGraph_le_cycleGraph h10_p) huv)
      rw [h10_val] at hne
      have hlt := (c ⟨(u, v), huv⟩).isLt
      omega
    · have hprev_p : (pathGraph (2 * k)).Adj ⟨2 * k - 2, by omega⟩ u := by
        rw [SimpleGraph.pathGraph_adj]; left; dsimp; omega
      have hprev_val :
          (c ⟨(⟨2 * k - 2, by omega⟩, u), SimpleGraph.pathGraph_le_cycleGraph hprev_p⟩).val =
          (α + (2 * k - 2)) % 2 := hforced hprev_p
      have hne := Fin.val_ne_of_ne (hc (SimpleGraph.pathGraph_le_cycleGraph hprev_p) huv)
      rw [hprev_val] at hne
      have hlt := (c ⟨(u, v), huv⟩).isLt
      omega

/-- For every odd `n ≥ 3`, the symmetric cycle `(cycleGraph n).toDigraph` has ordinary type I
arc-chromatic index `3`. -/
theorem typeIArcChromaticIndex_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hOdd : Odd n) :
    (cycleGraph n).toDigraph.typeIArcChromaticIndex = 3 := by
  rw [Digraph.typeIArcChromaticIndex_eq_iff (cycleGraph n).exists_typeIArcColorable_toDigraph]
  have hχ : (cycleGraph n).chromaticNumber = 3 :=
    SimpleGraph.chromaticNumber_cycleGraph_of_odd n (by omega) hOdd
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [SimpleGraph.typeIArcColorable_toDigraph_iff,
      ← SimpleGraph.chromaticNumber_le_iff_colorable, hχ]
    decide
  · rw [SimpleGraph.typeIArcColorable_toDigraph_iff,
      ← SimpleGraph.chromaticNumber_le_iff_colorable, hχ]
    interval_cases m <;> decide

/-- For every `n ≥ 3`, the symmetric cycle `(cycleGraph n).toDigraph` has distinguishing type I
arc-chromatic index `3`. -/
theorem distTypeIArcChromaticIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).toDigraph.distTypeIArcChromaticIndex = 3 := by
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact SimpleGraph.connected_cycleGraph_add_one
  rw [Digraph.distTypeIArcChromaticIndex_eq_iff hconn.exists_distTypeIArcColorable_toDigraph]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 2 ≤ k := by omega
    let u₀ : Fin (2 * k) := ⟨0, by omega⟩
    let u₁ : Fin (2 * k) := ⟨1, by omega⟩
    have h01 : (cycleGraph (2 * k)).Adj u₀ u₁ :=
      SimpleGraph.pathGraph_le_cycleGraph (by rw [SimpleGraph.pathGraph_adj]; left; rfl)
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [Digraph.distTypeIArcColorable_iff]
      let c : (cycleGraph (2 * k)).toDigraph.arcSet → Fin 3 := fun e ↦
        if e.1.1.val = 0 ∧ e.1.2.val = 1 then 2 else ⟨e.1.2.val % 2, by omega⟩
      have hadj_mod : ∀ x y : Fin (2 * k), (cycleGraph (2 * k)).Adj x y →
          x.val % 2 ≠ y.val % 2 := by
        intro x y hxy
        rcases cycleGraph_adj_val_cases (by omega) hxy with h1 | h2 | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          omega
      refine ⟨c, ?_, ?_⟩
      · rw [Digraph.isTypeIArcColoring_iff]
        intro u v w huv hvw heq
        have hmod := hadj_mod v w hvw
        have hval := congrArg Fin.val heq
        dsimp [c] at hval
        rw [val_ite_two_mod, val_ite_two_mod] at hval
        split_ifs at hval <;> omega
      · rw [Digraph.isDistinguishingArcColoring_iff]
        intro φ hφ
        rw [Digraph.arcColoringPreservedBy_iff] at hφ
        have heq := congrArg Fin.val (hφ (u := u₀) (v := u₁) h01)
        dsimp [c] at heq
        rw [val_ite_two_mod, val_ite_two_mod] at heq
        dsimp [u₀, u₁] at heq
        have hfix : (φ u₀).val = 0 ∧ (φ u₁).val = 1 := by
          split_ifs at heq with h
          · exact h
          · omega
        exact cycleGraph_iso_eq_refl_of_fix_zero_one (by omega) φ hfix.1 hfix.2
    · by_cases hm2 : m < 2
      · exact not_distTypeIArcColorable_of_adj_of_lt_two h01 hm2
      · have hm_eq : m = 2 := by omega
        subst hm_eq
        rw [Digraph.distTypeIArcColorable_iff]
        rintro ⟨c, hc, hd⟩
        obtain ⟨α, _, hforced⟩ := cycleGraph_even_two_coloring_forced hk hc
        have : NeZero (2 * k) := ⟨by omega⟩
        let r₂ : Fin (2 * k) := ⟨2, by omega⟩
        let rot : (cycleGraph (2 * k)).toDigraph.Iso (cycleGraph (2 * k)).toDigraph :=
          { toEquiv := Equiv.addRight r₂
            map_rel_iff' := by
              intro a b
              simp only [SimpleGraph.toDigraph_adj, SimpleGraph.cycleGraph_adj',
                Equiv.coe_addRight, add_sub_add_right_eq_sub] }
        have hpres : (cycleGraph (2 * k)).toDigraph.ArcColoringPreservedBy c rot := by
          rw [Digraph.arcColoringPreservedBy_iff]
          intro u v huv
          ext
          rw [hforced (rot.map_rel_iff.mpr huv), hforced huv]
          have hmod : (rot u).val % 2 = u.val % 2 := by
            change (u + r₂).val % 2 = u.val % 2
            rw [Fin.add_def, Nat.mod_mod_of_dvd _ ⟨k, rfl⟩]
            change (u.val + 2) % 2 = u.val % 2
            omega
          omega
        rw [Digraph.isDistinguishingArcColoring_iff] at hd
        have hid := congrArg (fun f : (cycleGraph (2 * k)).toDigraph.Iso _ ↦ (f u₀).val)
          (hd rot hpres)
        change (rot u₀).val = 0 at hid
        have hrot0 : (rot u₀).val = 2 := by
          change (u₀ + r₂).val = 2
          rw [Fin.add_def]
          change (0 + 2) % (2 * k) = 2
          exact Nat.mod_eq_of_lt (by omega)
        omega
  · have hk : 1 ≤ k := by omega
    let u₀ : Fin (2 * k + 1) := ⟨0, by omega⟩
    let u₁ : Fin (2 * k + 1) := ⟨1, by omega⟩
    have h01 : (cycleGraph (2 * k + 1)).Adj u₀ u₁ :=
      SimpleGraph.pathGraph_le_cycleGraph (by rw [SimpleGraph.pathGraph_adj]; left; rfl)
    have h10 : (cycleGraph (2 * k + 1)).Adj u₁ u₀ := h01.symm
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [Digraph.distTypeIArcColorable_iff]
      let col : Fin (2 * k + 1) → Fin 3 := fun v ↦
        if v.val = 0 then 2 else ⟨v.val % 2, by omega⟩
      let c : (cycleGraph (2 * k + 1)).toDigraph.arcSet → Fin 3 := fun e ↦ col e.1.2
      refine ⟨c, ?_, ?_⟩
      · refine (cycleGraph (2 * k + 1)).toDigraph_isTypeIArcColoring_of_mem_sdiff
          (fun v ↦ {col v}) fun u v huv ↦ ?_
        rw [mem_sdiff, mem_singleton, mem_singleton]
        refine ⟨rfl, fun heq ↦ ?_⟩
        have hne : u ≠ v := huv.ne
        have hval := congrArg Fin.val heq
        dsimp [col] at hval
        rw [val_ite_two_mod, val_ite_two_mod] at hval
        by_cases hv0 : v.val = 0 <;> by_cases hu0 : u.val = 0
        · exact hne (Fin.ext (hu0.trans hv0.symm))
        · simp only [hv0, hu0, ↓reduceIte] at hval; omega
        · simp only [hv0, hu0, ↓reduceIte] at hval; omega
        · simp only [hv0, hu0, ↓reduceIte] at hval
          rcases cycleGraph_adj_val_cases (by omega) huv with h1 | h2 | ⟨hu, _⟩ | ⟨_, hv⟩ <;>
            omega
      · rw [Digraph.isDistinguishingArcColoring_iff]
        intro φ hφ
        rw [Digraph.arcColoringPreservedBy_iff] at hφ
        have heq0 : (if (φ u₀).val = 0 then 2 else (φ u₀).val % 2) = 2 := by
          have hraw := congrArg Fin.val (hφ h10)
          simpa [c, col, val_ite_two_mod, u₀] using hraw
        have hφ0_val : (φ u₀).val = 0 := by
          split_ifs at heq0 with h
          · exact h
          · omega
        have hφ0 : φ u₀ = u₀ := Fin.ext hφ0_val
        have hmap01 : (cycleGraph (2 * k + 1)).Adj u₀ (φ u₁) := by
          have := φ.map_rel_iff.mpr h01
          simpa [SimpleGraph.toDigraph_adj, hφ0] using this
        have hφ1_cases : (φ u₁).val = 1 ∨ (φ u₁).val = 2 * k := by
          rcases cycleGraph_adj_val_cases (by omega) hmap01 with h1 | h2 | ⟨_, hv⟩ | ⟨hu, _⟩ <;>
            dsimp [u₀] at * <;> omega
        have heq1 : (if (φ u₁).val = 0 then 2 else (φ u₁).val % 2) = 1 := by
          have hraw := congrArg Fin.val (hφ h01)
          simpa [c, col, val_ite_two_mod, u₁] using hraw
        have hφ1_val : (φ u₁).val = 1 := by
          rcases hφ1_cases with hpos | hneg
          · exact hpos
          · exfalso
            rw [hneg] at heq1
            split_ifs at heq1 <;> omega
        exact cycleGraph_iso_eq_refl_of_fix_zero_one (by omega) φ hφ0_val hφ1_val
    · intro hd_m
      have htype := typeIArcChromaticIndex_cycleGraph_of_odd hn ⟨k, rfl⟩
      have hle := (Digraph.typeIArcChromaticIndex_le_iff
        (cycleGraph (2 * k + 1)).exists_typeIArcColorable_toDigraph).mpr hd_m.typeIArcColorable
      omega

/-- On every odd cycle of order `n ≥ 3`, the distinguishing type I arc-chromatic index equals the
ordinary type I arc-chromatic index (`3`). -/
theorem distTypeIArcChromaticIndex_cycleGraph_eq_typeIArcChromaticIndex_of_odd {n : ℕ}
    (hn : 3 ≤ n) (hOdd : Odd n) :
    (cycleGraph n).toDigraph.distTypeIArcChromaticIndex =
      (cycleGraph n).toDigraph.typeIArcChromaticIndex :=
  (distTypeIArcChromaticIndex_cycleGraph hn).trans
    (typeIArcChromaticIndex_cycleGraph_of_odd hn hOdd).symm

/-! ### 4. Classification and Upper Bound for Connected Graphs with `Δ(G) ≤ 2` -/

private lemma nonempty_iso_pathGraph_or_cycleGraph_of_maxDegree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hΔ : G.maxDegree ≤ 2) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
      (3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
  classical
  have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ (G.degree_le_maxDegree v).trans hΔ
  by_cases hacyc : G.IsAcyclic
  · exact Or.inl ((⟨hG, hacyc⟩ : G.IsTree).nonempty_iso_pathGraph_of_degree_le_two hdeg)
  · right
    have hex_cyc : ∃ (v : V) (p : G.Walk v v), p.IsCycle := by
      by_contra! hall
      exact hacyc fun v p hp ↦ hall v p hp
    obtain ⟨v, p, hp⟩ := hex_cyc
    have hn : 3 ≤ p.length := hp.three_le_length
    obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff (G := G) (n := p.length)
      (by omega)).mpr ⟨v, p, hp, rfl⟩
    generalize p.length = n at hn f
    have hnbhd : ∀ i : Fin n,
        f.toHom '' (cycleGraph n).neighborSet i = G.neighborSet (f.toHom i) := by
      intro i
      have hsub : f.toHom '' (cycleGraph n).neighborSet i ⊆ G.neighborSet (f.toHom i) := by
        rintro _ ⟨j, hj, rfl⟩
        exact f.toHom.map_rel hj
      have hcard_cyc : ((cycleGraph n).neighborSet i).ncard = 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        rw [SimpleGraph.ncard_neighborSet, SimpleGraph.cycleGraph_degree_three_le]
      have hcard_im : (f.toHom '' (cycleGraph n).neighborSet i).ncard = 2 := by
        rw [Set.ncard_image_of_injective _ f.injective, hcard_cyc]
      have hcard_G : (G.neighborSet (f.toHom i)).ncard ≤ 2 := by
        rw [SimpleGraph.ncard_neighborSet]
        exact hdeg (f.toHom i)
      exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    have hsurj : Surjective f.toHom := by
      intro x
      by_contra hx
      obtain ⟨d, -, ⟨i, hi⟩, hd2⟩ :=
        ((hG.preconnected (f.toHom ⟨0, by omega⟩) x).some).exists_boundary_dart
          (Set.range f.toHom) ⟨⟨0, by omega⟩, rfl⟩ hx
      have hmem : d.snd ∈ G.neighborSet (f.toHom i) := by rw [hi]; exact d.adj
      rw [← hnbhd i] at hmem
      obtain ⟨j, -, hj⟩ := hmem
      exact hd2 ⟨j, hj⟩
    let iso : cycleGraph n ≃g G :=
      { toEquiv := Equiv.ofBijective f.toHom ⟨f.injective, hsurj⟩
        map_rel_iff' := by
          intro i j
          change G.Adj (f.toHom i) (f.toHom j) ↔ (cycleGraph n).Adj i j
          rw [← mem_neighborSet, ← hnbhd i, f.injective.mem_set_image, mem_neighborSet] }
    have hcard : n = Fintype.card V := by
      rw [← Fintype.card_fin n]
      exact Fintype.card_congr iso.toEquiv
    subst hcard
    exact ⟨hn, ⟨iso.symm⟩⟩

private lemma two_le_maxDegree_of_iso_has_two_neighbors {V W : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} (e : G ≃g H)
    {w a b : W} (hab : a ≠ b) (ha : H.Adj w a) (hb : H.Adj w b) :
    2 ≤ G.maxDegree := by
  classical
  have ha' : e.symm a ∈ G.neighborFinset (e.symm w) := by
    rw [mem_neighborFinset]; exact e.symm.map_rel_iff.mpr ha
  have hb' : e.symm b ∈ G.neighborFinset (e.symm w) := by
    rw [mem_neighborFinset]; exact e.symm.map_rel_iff.mpr hb
  have hcard : 1 < #(G.neighborFinset (e.symm w)) :=
    Finset.one_lt_card_iff.mpr ⟨e.symm a, e.symm b, ha', hb', e.symm.injective.ne hab⟩
  have hdeg : 2 ≤ G.degree (e.symm w) := hcard
  exact hdeg.trans (G.degree_le_maxDegree (e.symm w))

private lemma distTypeIArcChromaticIndex_pathGraph_le_three (n : ℕ) :
    (pathGraph n).toDigraph.distTypeIArcChromaticIndex ≤ 3 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · simp [distTypeIArcChromaticIndex_pathGraph_zero]
    · rw [distTypeIArcChromaticIndex_pathGraph_even (by omega)]
      omega
  · rcases k with _ | k
    · simp [distTypeIArcChromaticIndex_pathGraph_one]
    · rw [distTypeIArcChromaticIndex_pathGraph_odd (by omega)]

/-- Every finite connected simple graph of maximum degree `1` is isomorphic to `K_2` and therefore
has distinguishing type I arc-chromatic index `2`. -/
theorem distTypeIArcChromaticIndex_eq_two_of_maxDegree_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hΔ : G.maxDegree = 1) :
    G.toDigraph.distTypeIArcChromaticIndex = 2 := by
  have : Nonempty V := hG.nonempty
  rcases nonempty_iso_pathGraph_or_cycleGraph_of_maxDegree_le_two hG (by omega) with
    ⟨⟨e⟩⟩ | ⟨hn, ⟨e⟩⟩
  · set n := Fintype.card V
    have hn_pos : 0 < n := Fintype.card_pos_iff.mpr hG.nonempty
    have hn_ne_one : n ≠ 1 := by
      intro h1
      obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.le
      have h0 : G.degree v = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_neighborFinset] at hw
        exact hw.ne (Subsingleton.elim v w)
      omega
    have hn_lt_three : n < 3 := by
      by_contra hge
      have h2 := two_le_maxDegree_of_iso_has_two_neighbors e
        (w := ⟨1, by omega⟩) (a := ⟨0, by omega⟩) (b := ⟨2, by omega⟩)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by rw [SimpleGraph.pathGraph_adj]; simp)
        (by rw [SimpleGraph.pathGraph_adj]; simp)
      omega
    have hn2 : n = 2 := by omega
    rw [distTypeIArcChromaticIndex_congr e, hn2]
    exact distTypeIArcChromaticIndex_pathGraph_even (k := 1) le_rfl
  · exfalso
    let w₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
    let a₁ : Fin (Fintype.card V) := ⟨1, by omega⟩
    let b₂ : Fin (Fintype.card V) := ⟨2, by omega⟩
    have ha : (cycleGraph (Fintype.card V)).Adj a₁ w₀ :=
      SimpleGraph.pathGraph_le_cycleGraph (by rw [SimpleGraph.pathGraph_adj]; right; rfl)
    have hb : (cycleGraph (Fintype.card V)).Adj a₁ b₂ :=
      SimpleGraph.pathGraph_le_cycleGraph (by rw [SimpleGraph.pathGraph_adj]; left; rfl)
    have hne : w₀ ≠ b₂ := by
      intro h; have := congrArg Fin.val h; dsimp [w₀, b₂] at this; omega
    have h2 := two_le_maxDegree_of_iso_has_two_neighbors e hne ha hb
    omega

private lemma ceil_two_mul_sqrt_two : ⌈2 * Real.sqrt (2 : ℝ)⌉₊ = 3 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  push_cast
  constructor
  · have hlt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · have hsq : (2 * Real.sqrt (2 : ℝ)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
      have : (2 * Real.sqrt (2 : ℝ)) ^ 2 = 8 := by
        calc
          (2 * Real.sqrt (2 : ℝ)) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
          _ = 8 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]

/-- For every finite connected simple graph `G` of maximum degree `Δ(G) ≤ 2`, the distinguishing
type I arc-chromatic index satisfies `χ'_{D_{1,2}}(G) ≤ ⌈2√Δ(G)⌉`. -/
theorem distTypeIArcChromaticIndex_le_of_maxDegree_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hΔ : G.maxDegree ≤ 2) :
    G.toDigraph.distTypeIArcChromaticIndex ≤ ⌈2 * Real.sqrt G.maxDegree⌉₊ := by
  set d := G.maxDegree with hd
  interval_cases d
  · have hsub : Subsingleton V := by
      refine ⟨fun x y ↦ ?_⟩
      by_contra hxy
      obtain ⟨p⟩ := hG.preconnected x y
      match p with
      | .nil => exact hxy rfl
      | .cons hadj _ =>
        have hpos : 0 < G.degree x := by
          rw [SimpleGraph.degree, Finset.card_pos]
          exact ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩
        have hle := G.degree_le_maxDegree x
        omega
    rw [distTypeIArcChromaticIndex_eq_zero_of_subsingleton G]
    simp
  · rw [distTypeIArcChromaticIndex_eq_two_of_maxDegree_eq_one G hG hd.symm]
    norm_num
  · simp only [Nat.cast_ofNat, ceil_two_mul_sqrt_two]
    rcases nonempty_iso_pathGraph_or_cycleGraph_of_maxDegree_le_two hG hd.symm.le with
      ⟨⟨e⟩⟩ | ⟨hn, ⟨e⟩⟩
    · rw [distTypeIArcChromaticIndex_congr e]
      exact distTypeIArcChromaticIndex_pathGraph_le_three (Fintype.card V)
    · rw [distTypeIArcChromaticIndex_congr e, distTypeIArcChromaticIndex_cycleGraph hn]

/-! ### 5. Ceiling-Square-Root Arithmetic and Symmetric Stars `K_{1,Δ}` -/

/-- For every `Δ : ℕ` and `k = ⌈2√Δ⌉`, the product `⌊k / 2⌋ * ⌈k / 2⌉` is at least `Δ`. -/
theorem le_div_two_mul_sub_div_two_ceil_two_sqrt (Δ : ℕ) :
    Δ ≤ (⌈2 * Real.sqrt Δ⌉₊ / 2) * (⌈2 * Real.sqrt Δ⌉₊ - ⌈2 * Real.sqrt Δ⌉₊ / 2) := by
  set k := ⌈2 * Real.sqrt Δ⌉₊
  have hle : 2 * Real.sqrt Δ ≤ (k : ℝ) := Nat.le_ceil _
  have hsq_real : (4 * Δ : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hnn : 0 ≤ 2 * Real.sqrt Δ := by positivity
    calc
      (4 * Δ : ℝ) = (2 * Real.sqrt Δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]
        ring
      _ ≤ (k : ℝ) ^ 2 := sq_le_sq' (by linarith) hle
  have hsq : 4 * Δ ≤ k * k := by
    have : (4 * Δ : ℕ) ≤ k ^ 2 := by exact_mod_cast hsq_real
    simpa [sq] using this
  rcases Nat.even_or_odd' k with ⟨r, hr | hr⟩ <;> rw [hr] at hsq ⊢
  · have hd : 2 * r / 2 = r := by omega
    have hs : 2 * r - r = r := by omega
    rw [hd, hs]
    nlinarith
  · have hd : (2 * r + 1) / 2 = r := by omega
    have hs : 2 * r + 1 - r = r + 1 := by omega
    rw [hd, hs]
    nlinarith

/-- Companion strict lower-step inequality for `k = ⌈2√Δ⌉` when `1 ≤ Δ`:
`(⌊k / 2⌋ - 1) * ⌈k / 2⌉ < Δ`. -/
theorem sub_one_mul_lt_of_ceil_two_sqrt {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (⌈2 * Real.sqrt Δ⌉₊ / 2 - 1) * (⌈2 * Real.sqrt Δ⌉₊ - ⌈2 * Real.sqrt Δ⌉₊ / 2) < Δ := by
  set k := ⌈2 * Real.sqrt Δ⌉₊
  have h1_le : (1 : ℝ) ≤ Real.sqrt Δ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hΔ)
  have hk_ge_two : 2 ≤ k := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) := by
      have hle := Nat.le_ceil (2 * Real.sqrt Δ)
      linarith
    exact_mod_cast h2
  have hk_lt : (k : ℝ) < 2 * Real.sqrt Δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkm1_lt : ((k - 1 : ℕ) : ℝ) < 2 * Real.sqrt Δ := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hsq_lt_real : (((k - 1) ^ 2 : ℕ) : ℝ) < 4 * (Δ : ℝ) := by
    push_cast
    calc
      ((k - 1 : ℕ) : ℝ) ^ 2 < (2 * Real.sqrt Δ) ^ 2 := by
        have hnn : 0 ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      _ = 4 * (Δ : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]
        ring
  have hsq_lt : (k - 1) * (k - 1) < 4 * Δ := by
    have : (k - 1) ^ 2 < 4 * Δ := by exact_mod_cast hsq_lt_real
    simpa [sq] using this
  rcases Nat.even_or_odd' k with ⟨r, hr | hr⟩ <;> rw [hr] at hk_ge_two hsq_lt ⊢
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hd : 2 * (m + 1) / 2 = m + 1 := by omega
    have hs : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hd]
    rw [hs] at hsq_lt
    simp only [add_tsub_cancel_right]
    have hsub : 2 * (m + 1) - (m + 1) = m + 1 := by omega
    rw [hsub]
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hd : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
    have hs : 2 * (m + 1) + 1 - 1 = 2 * m + 2 := by omega
    rw [hd]
    rw [hs] at hsq_lt
    simp only [add_tsub_cancel_right]
    have hsub : 2 * (m + 1) + 1 - (m + 1) = m + 2 := by omega
    rw [hsub]
    nlinarith

private lemma connected_completeBipartiteGraph_one (Δ : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin Δ)).Connected where
  preconnected u v := by
    have reach0 : ∀ x : Fin 1 ⊕ Fin Δ,
        (completeBipartiteGraph (Fin 1) (Fin Δ)).Reachable (Sum.inl 0) x := by
      rintro (x | j)
      · rw [Subsingleton.elim x 0]
      · exact SimpleGraph.Adj.reachable (by simp)
    exact (reach0 u).symm.trans (reach0 v)
  nonempty := ⟨Sum.inl 0⟩

/-- For every `Δ ≥ 1`, the symmetric star `(completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph` has
ordinary type I arc-chromatic index `2`. -/
theorem typeIArcChromaticIndex_completeBipartiteGraph_one {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.typeIArcChromaticIndex = 2 := by
  let G := completeBipartiteGraph (Fin 1) (Fin Δ)
  rw [Digraph.typeIArcChromaticIndex_eq_iff G.exists_typeIArcColorable_toDigraph]
  have hadj0 : G.Adj (Sum.inl 0) (Sum.inr ⟨0, hΔ⟩) := by simp [G]
  refine ⟨?_, fun m hm ↦ not_typeIArcColorable_of_adj_of_lt_two hadj0 hm⟩
  rw [Digraph.typeIArcColorable_iff]
  let col : Fin 1 ⊕ Fin Δ → Fin 2 := fun v ↦ if v.isLeft then 0 else 1
  refine ⟨fun e ↦ col e.1.2, G.toDigraph_isTypeIArcColoring_of_mem_sdiff
    (fun v ↦ {col v}) fun u v huv ↦ ?_⟩
  rw [mem_sdiff, mem_singleton, mem_singleton]
  refine ⟨rfl, ?_⟩
  rcases u with u | u <;> rcases v with v | v <;> simp [G, col] at huv ⊢

/-- For every `Δ : ℕ`, the symmetric star `(completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph` has
distinguishing type I arc-chromatic index `⌈2√Δ⌉`. -/
theorem distTypeIArcChromaticIndex_completeBipartiteGraph_one (Δ : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.distTypeIArcChromaticIndex =
      ⌈2 * Real.sqrt Δ⌉₊ := by
  rcases Δ with _ | _ | d
  · simp [distTypeIArcChromaticIndex_eq_zero_of_subsingleton]
  · let iso : completeBipartiteGraph (Fin 1) (Fin 1) ≃g completeGraph (Fin 2) :=
      { toEquiv :=
          { toFun := fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr _ => 1
            invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
            left_inv := fun s ↦ by
              rcases s with x | y
              · simp [Subsingleton.elim x 0]
              · simp [Subsingleton.elim y 0]
            right_inv := fun i ↦ by fin_cases i <;> rfl }
        map_rel_iff' := by
          rintro (a | a) (b | b) <;> simp [completeGraph] }
    rw [distTypeIArcChromaticIndex_congr iso,
      Digraph.distTypeIArcChromaticIndex_completeGraph_fin_two]
    norm_num
  · set Δ := d + 2
    have hΔ2 : 2 ≤ Δ := by omega
    let G := completeBipartiteGraph (Fin 1) (Fin Δ)
    have hconn : G.Connected := connected_completeBipartiteGraph_one Δ
    set k := ⌈2 * Real.sqrt Δ⌉₊
    have hk_pos : 1 ≤ k := by
      have hpos : 0 < 2 * Real.sqrt Δ := by
        have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
        positivity
      exact Nat.ceil_pos.mpr hpos
    rw [Digraph.distTypeIArcChromaticIndex_eq_iff hconn.exists_distTypeIArcColorable_toDigraph]
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [Digraph.distTypeIArcColorable_iff]
      set a := k - k / 2
      set b := k / 2
      have hab : Δ ≤ a * b := by
        rw [mul_comm]
        exact le_div_two_mul_sub_div_two_ceil_two_sqrt Δ
      let emb : Fin Δ → Fin a × Fin b := fun j ↦
        finProdFinEquiv.symm ⟨j.val, lt_of_lt_of_le j.isLt hab⟩
      have hemb_inj : Injective emb := by
        intro j₁ j₂ heq
        have h := congrArg (fun x ↦ (finProdFinEquiv x).val) heq
        dsimp [emb] at h
        simp only [Equiv.apply_symm_apply] at h
        exact Fin.ext h
      let outCol : Fin Δ → Fin k := fun j ↦ ⟨(emb j).1.val, by omega⟩
      let inCol : Fin Δ → Fin k := fun j ↦ ⟨a + (emb j).2.val, by omega⟩
      let c : G.toDigraph.arcSet → Fin k := fun e ↦
        match e.1.1, e.1.2 with
        | Sum.inl _, Sum.inr j => outCol j
        | Sum.inr j, Sum.inl _ => inCol j
        | Sum.inl _, Sum.inl _ => ⟨0, by omega⟩
        | Sum.inr _, Sum.inr _ => ⟨0, by omega⟩
      refine ⟨c, ?_, ?_⟩
      · rw [Digraph.isTypeIArcColoring_iff]
        intro u v w huv hvw heq
        have hval := congrArg Fin.val heq
        rcases u with u | j₁ <;> rcases v with v | j₂ <;> rcases w with w | j₃
        · simp [G, SimpleGraph.toDigraph_adj] at huv
        · simp [G, SimpleGraph.toDigraph_adj] at huv
        · dsimp [c, outCol, inCol] at hval
          have := (emb j₂).1.isLt
          omega
        · simp [G, SimpleGraph.toDigraph_adj] at hvw
        · simp [G, SimpleGraph.toDigraph_adj] at hvw
        · dsimp [c, outCol, inCol] at hval
          have := (emb j₁).1.isLt
          have := (emb j₃).1.isLt
          omega
        · simp [G, SimpleGraph.toDigraph_adj] at huv
        · simp [G, SimpleGraph.toDigraph_adj] at huv
      · rw [Digraph.isDistinguishingArcColoring_iff]
        intro φ hφ
        rw [Digraph.arcColoringPreservedBy_iff] at hφ
        have hfix0 : φ (Sum.inl 0) = Sum.inl 0 := by
          rcases h0 : φ (Sum.inl 0) with x | j₀
          · rw [Subsingleton.elim x 0]
          · exfalso
            let r₀ : Fin Δ := ⟨0, by omega⟩
            let r₁ : Fin Δ := ⟨1, by omega⟩
            have hadj0 : G.toDigraph.Adj (Sum.inl 0) (Sum.inr r₀) := by
              simp [G, SimpleGraph.toDigraph_adj]
            have hadj1 : G.toDigraph.Adj (Sum.inl 0) (Sum.inr r₁) := by
              simp [G, SimpleGraph.toDigraph_adj]
            have hm0 : G.Adj (Sum.inr j₀) (φ (Sum.inr r₀)) := by
              have := φ.map_rel_iff.mpr hadj0
              simpa [G, SimpleGraph.toDigraph_adj, h0] using this
            have hm1 : G.Adj (Sum.inr j₀) (φ (Sum.inr r₁)) := by
              have := φ.map_rel_iff.mpr hadj1
              simpa [G, SimpleGraph.toDigraph_adj, h0] using this
            have eq_inl : ∀ z : Fin 1 ⊕ Fin Δ, G.Adj (Sum.inr j₀) z → z = Sum.inl 0 := by
              rintro (z | z) hz
              · simp [Subsingleton.elim z 0]
              · simp [G] at hz
            have heq01 : φ (Sum.inr r₀) = φ (Sum.inr r₁) :=
              (eq_inl _ hm0).trans (eq_inl _ hm1).symm
            have hr := Sum.inr.inj (φ.injective heq01)
            have hne01 : r₀ ≠ r₁ := by
              intro h; have := congrArg Fin.val h; simp [r₀, r₁] at this
            exact hne01 hr
        ext u
        rw [RelIso.refl_apply]
        rcases u with x | j
        · rw [Subsingleton.elim x 0, hfix0]
        · have hadj_out : G.toDigraph.Adj (Sum.inl 0) (Sum.inr j) := by
            simp [G, SimpleGraph.toDigraph_adj]
          have hadj_in : G.toDigraph.Adj (Sum.inr j) (Sum.inl 0) := by
            simp [G, SimpleGraph.toDigraph_adj]
          have hmap_out : G.Adj (Sum.inl 0) (φ (Sum.inr j)) := by
            have := φ.map_rel_iff.mpr hadj_out
            simpa [G, SimpleGraph.toDigraph_adj, hfix0] using this
          rcases hj' : φ (Sum.inr j) with y | j'
          · rw [hj'] at hmap_out
            simp [G] at hmap_out
          · have hout := congrArg Fin.val (hφ hadj_out)
            have hin := congrArg Fin.val (hφ hadj_in)
            have h1 : (emb j').1 = (emb j).1 := by
              ext
              have hval_out :
                  (c ⟨(φ (Sum.inl 0), φ (Sum.inr j)), φ.map_rel_iff.mpr hadj_out⟩).val =
                  (outCol j').val := by
                simp [hfix0, hj', c]
              have hrhs : (c ⟨(Sum.inl 0, Sum.inr j), hadj_out⟩).val = (outCol j).val := rfl
              rw [hval_out, hrhs] at hout
              exact hout
            have h2 : (emb j').2 = (emb j).2 := by
              ext
              have hval_in :
                  (c ⟨(φ (Sum.inr j), φ (Sum.inl 0)), φ.map_rel_iff.mpr hadj_in⟩).val =
                  (inCol j').val := by
                simp [hfix0, hj', c]
              have hrhs : (c ⟨(Sum.inr j, Sum.inl 0), hadj_in⟩).val = (inCol j).val := rfl
              rw [hval_in, hrhs] at hin
              dsimp [inCol] at hin
              omega
            have hemb : emb j' = emb j := Prod.ext h1 h2
            rw [hemb_inj hemb]
    · rw [Digraph.distTypeIArcColorable_iff]
      rintro ⟨c, hc, hd⟩
      let outFn : Fin Δ → Fin m := fun j ↦
        c ⟨(Sum.inl 0, Sum.inr j), by simp [G, SimpleGraph.toDigraph_adj]⟩
      let inFn : Fin Δ → Fin m := fun j ↦
        c ⟨(Sum.inr j, Sum.inl 0), by simp [G, SimpleGraph.toDigraph_adj]⟩
      let Out : Finset (Fin m) := Finset.univ.image outFn
      let In : Finset (Fin m) := Finset.univ.image inFn
      have hdisj : Disjoint Out In := by
        rw [Finset.disjoint_left]
        intro x hxOut hxIn
        obtain ⟨j₂, -, rfl⟩ := mem_image.mp hxOut
        obtain ⟨j₁, -, heq⟩ := mem_image.mp hxIn
        rw [Digraph.isTypeIArcColoring_iff] at hc
        exact hc (u := Sum.inr j₁) (v := Sum.inl 0) (w := Sum.inr j₂)
          (by simp [G, SimpleGraph.toDigraph_adj])
          (by simp [G, SimpleGraph.toDigraph_adj]) heq
      have hsum_le : #Out + #In ≤ m := by
        rw [← card_union_of_disjoint hdisj]
        exact (card_le_univ _).trans (by simp)
      let pairFn : Fin Δ → Fin m × Fin m := fun j ↦ (outFn j, inFn j)
      have hpair_inj : Injective pairFn := by
        intro j₁ j₂ hp
        by_contra hne
        have hout_eq : outFn j₁ = outFn j₂ := (Prod.mk.inj hp).1
        have hin_eq : inFn j₁ = inFn j₂ := (Prod.mk.inj hp).2
        let swEquiv : Fin 1 ⊕ Fin Δ ≃ Fin 1 ⊕ Fin Δ :=
          { toFun := fun s ↦ match s with
              | Sum.inl x => Sum.inl x
              | Sum.inr j => Sum.inr (Equiv.swap j₁ j₂ j)
            invFun := fun s ↦ match s with
              | Sum.inl x => Sum.inl x
              | Sum.inr j => Sum.inr (Equiv.swap j₁ j₂ j)
            left_inv := by rintro (x | j) <;> simp
            right_inv := by rintro (x | j) <;> simp }
        let swapIso : G.toDigraph.Iso G.toDigraph :=
          { toEquiv := swEquiv
            map_rel_iff' := by
              rintro (a | a) (b | b) <;> simp [swEquiv, G, SimpleGraph.toDigraph_adj] }
        have hpres : G.toDigraph.ArcColoringPreservedBy c swapIso := by
          rw [Digraph.arcColoringPreservedBy_iff]
          intro u v huv
          rcases u with x | j <;> rcases v with y | j'
          · simp [G, SimpleGraph.toDigraph_adj] at huv
          · have hx0 : x = 0 := Subsingleton.elim x 0
            subst hx0
            by_cases hj1 : j' = j₁
            · subst hj1
              simpa [swapIso, swEquiv, outFn] using hout_eq.symm
            · by_cases hj2 : j' = j₂
              · subst hj2
                simpa [swapIso, swEquiv, outFn] using hout_eq
              · have hsw : Equiv.swap j₁ j₂ j' = j' := Equiv.swap_apply_of_ne_of_ne hj1 hj2
                congr 1
                ext <;> simp [swapIso, swEquiv, hsw]
          · have hy0 : y = 0 := Subsingleton.elim y 0
            subst hy0
            by_cases hj1 : j = j₁
            · subst hj1
              simpa [swapIso, swEquiv, inFn] using hin_eq.symm
            · by_cases hj2 : j = j₂
              · subst hj2
                simpa [swapIso, swEquiv, inFn] using hin_eq
              · have hsw : Equiv.swap j₁ j₂ j = j := Equiv.swap_apply_of_ne_of_ne hj1 hj2
                congr 1
                ext <;> simp [swapIso, swEquiv, hsw]
          · simp [G, SimpleGraph.toDigraph_adj] at huv
        rw [Digraph.isDistinguishingArcColoring_iff] at hd
        have hid := congrArg (fun f : G.toDigraph.Iso G.toDigraph ↦ f (Sum.inr j₁))
          (hd swapIso hpres)
        simp [swapIso, swEquiv] at hid
        exact hne hid.symm
      have hsub_prod : Finset.univ.image pairFn ⊆ Out ×ˢ In := by
        intro p hp
        obtain ⟨j, -, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ j), mem_image_of_mem _ (mem_univ j)⟩
      have hΔ_le_prod : Δ ≤ #Out * #In := by
        calc
          Δ = #(Finset.univ : Finset (Fin Δ)) := by simp
          _ = #(Finset.univ.image pairFn) := (card_image_of_injective _ hpair_inj).symm
          _ ≤ #(Out ×ˢ In) := card_le_card hsub_prod
          _ = #Out * #In := card_product Out In
      have h4Δ_le : 4 * Δ ≤ m * m := by
        zify at hsum_le hΔ_le_prod ⊢
        nlinarith [sq_nonneg ((#Out : ℤ) - (#In : ℤ)),
          Int.natCast_nonneg #Out, Int.natCast_nonneg #In]
      have h4Δ_real : (4 * Δ : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (4 * Δ : ℕ) ≤ m ^ 2 := by simpa [sq] using h4Δ_le
        exact_mod_cast this
      have h2sqrt_le : 2 * Real.sqrt Δ ≤ (m : ℝ) := by
        have hsq_eq : (2 * Real.sqrt Δ) ^ 2 = (4 * Δ : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]
          ring
        nlinarith [Real.sqrt_nonneg Δ]
      have hk_le_m : k ≤ m := Nat.ceil_le.mpr h2sqrt_le
      omega

/-- The gap between the distinguishing and ordinary type I arc-chromatic indices on symmetric
stars can be made arbitrarily large. -/
theorem exists_arbitrary_gap_distTypeI_sub_typeI (M : ℕ) :
    ∃ Δ : ℕ, 1 ≤ Δ ∧
      M ≤ (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.distTypeIArcChromaticIndex -
        (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.typeIArcChromaticIndex := by
  have h1 : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow 2 (M + 1) (by omega)
  refine ⟨(M + 1) ^ 2, h1, ?_⟩
  rw [distTypeIArcChromaticIndex_completeBipartiteGraph_one,
    typeIArcChromaticIndex_completeBipartiteGraph_one h1]
  have hsqrt : Real.sqrt (((M + 1) ^ 2 : ℕ) : ℝ) = (M + 1 : ℝ) := by
    push_cast
    exact Real.sqrt_sq (by positivity)
  have hceil : ⌈2 * Real.sqrt (((M + 1) ^ 2 : ℕ) : ℝ)⌉₊ = 2 * (M + 1) := by
    rw [hsqrt]
    exact_mod_cast Nat.ceil_natCast (2 * (M + 1))
  omega

private noncomputable def starGraphIsoCompleteBipartite {V : Type*} [Fintype V] (r : V) :
    SimpleGraph.starGraph r ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1)) := by
  classical
  let eSub : V ≃ Fin 1 ⊕ {v : V // v ≠ r} :=
    { toFun := fun x ↦ if h : x = r then Sum.inl 0 else Sum.inr ⟨x, h⟩
      invFun := fun s ↦ match s with | Sum.inl _ => r | Sum.inr v => v.1
      left_inv := fun x ↦ by dsimp; split_ifs with h <;> simp [h]
      right_inv := by
        rintro (i | ⟨v, hv⟩)
        · simp [Subsingleton.elim i 0]
        · simp [hv] }
  let iso1 : SimpleGraph.starGraph r ≃g completeBipartiteGraph (Fin 1) {v : V // v ≠ r} :=
    { toEquiv := eSub
      map_rel_iff' := by
        intro x y
        rw [SimpleGraph.starGraph_adj]
        by_cases hx : x = r <;> by_cases hy : y = r <;> simp [eSub, hx, hy, Ne.symm] }
  have hcard : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by
    have hsum := Fintype.card_congr eSub
    simp only [Fintype.card_sum, Fintype.card_fin] at hsum
    omega
  let eFin : {v : V // v ≠ r} ≃ Fin (Fintype.card V - 1) :=
    (Fintype.equivFin {v : V // v ≠ r}).trans (finCongr hcard)
  exact iso1.trans (SimpleGraph.completeBipartiteGraphCongr (Equiv.refl (Fin 1)) eFin)

/-- On any finite vertex set `V` with center `r : V`, the symmetric star
`(SimpleGraph.starGraph r).toDigraph` has distinguishing type I arc-chromatic index
`⌈2√(Fintype.card V - 1)⌉`. -/
theorem distTypeIArcChromaticIndex_starGraph {V : Type*} [Fintype V] (r : V) :
    (SimpleGraph.starGraph r).toDigraph.distTypeIArcChromaticIndex =
      ⌈2 * Real.sqrt (Fintype.card V - 1 : ℕ)⌉₊ := by
  rw [distTypeIArcChromaticIndex_congr (starGraphIsoCompleteBipartite r),
    distTypeIArcChromaticIndex_completeBipartiteGraph_one]

/-- On `Option (Fin Δ)` with center `none`, the symmetric star has distinguishing type I
arc-chromatic index `⌈2√Δ⌉`. -/
theorem distTypeIArcChromaticIndex_starGraph_option (Δ : ℕ) :
    (SimpleGraph.starGraph (none : Option (Fin Δ))).toDigraph.distTypeIArcChromaticIndex =
      ⌈2 * Real.sqrt Δ⌉₊ := by
  rw [distTypeIArcChromaticIndex_starGraph]
  simp

/-- On `Option (Fin Δ)` (`1 ≤ Δ`) with center `none`, the symmetric star has ordinary type I
arc-chromatic index `2`. -/
theorem typeIArcChromaticIndex_starGraph_option {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (SimpleGraph.starGraph (none : Option (Fin Δ))).toDigraph.typeIArcChromaticIndex = 2 := by
  rw [typeIArcChromaticIndex_congr (starGraphIsoCompleteBipartite (none : Option (Fin Δ)))]
  have hcard : Fintype.card (Option (Fin Δ)) - 1 = Δ := by simp
  rw [hcard]
  exact typeIArcChromaticIndex_completeBipartiteGraph_one hΔ

end Papers.arxiv_2506_13979
