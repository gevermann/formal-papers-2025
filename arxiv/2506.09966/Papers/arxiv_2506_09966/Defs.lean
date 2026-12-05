module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Balcázar, "Tight Paths and Tight
   Pairs in Weighted Directed Graphs", arXiv:2506.09966, https://arxiv.org/abs/2506.09966.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Order.WithBot
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Tight Paths in Weighted Directed Graphs (Section 1)

This module formalizes Section 1 ("The general problem") of José Luis Balcázar,
*Tight Paths and Tight Pairs in Weighted Directed Graphs* (`arXiv:2506.09966`).

## Main definitions

* `Papers.arxiv_2506_09966.WeightedDigraph`: a directed graph extending Mathlib's `Digraph V`
  equipped with strictly positive real edge costs `cost : V → V → ℝ`.
* `Papers.arxiv_2506_09966.WeightedDigraph.Walk`: directed paths (walks, not necessarily
  simple) via `TauCeti.ArrowWalk G.toDigraph.AdjHom`.
* `Papers.arxiv_2506_09966.WeightedDigraph.pathCost`: additive edge-cost sum of a path via
  `Quiver.Path.addWeightOfEPs`.
* `Papers.arxiv_2506_09966.WeightedDigraph.IsSubpath` and
  `Papers.arxiv_2506_09966.WeightedDigraph.IsProperSubpath`: contiguous subpaths and proper
  subpaths (`main.tex` L67–70).
* `Papers.arxiv_2506_09966.WeightedDigraph.IsTightPath`: tight paths for a threshold `γ : ℝ`
  (Definition 1, `main.tex` L76–90).
* `Papers.arxiv_2506_09966.WeightedDigraph.minPredCost`: minimum incoming edge cost `d₀` into a
  root vertex in `WithTop ℝ`, returning `⊤` (`∞`) when no predecessor exists (`main.tex` L790–792).

## Main results

* `Papers.arxiv_2506_09966.WeightedDigraph.exists_tightPath_mem`: Proposition 4
  (`\label{p:vcover}`, `main.tex` L129–140): in a finite weighted directed graph, every vertex
  belongs to at least one tight path for any threshold `γ ≥ 0`.
* `Papers.arxiv_2506_09966.WeightedDigraph.isTightPath_iff_forall_properSubpath`: Proposition 5
  (`\label{p:extendpath}`, `main.tex` L147–166): a path `p` is tight iff `d(p) ≤ γ` and every
  path having `p` as a proper subpath has cost strictly greater than `γ`.
-/

public section

namespace Papers.arxiv_2506_09966

open TauCeti

/-- A directed graph on vertex type `V` equipped with strictly positive real edge costs.
Corresponds to $G = (V, E, d)$ with $d : E \to \mathbb{R}^+$ in Section 1 of `arXiv:2506.09966`. -/
@[ext]
structure WeightedDigraph (V : Type*) extends Digraph V where
  /-- Edge cost (distance) function. Only values on pairs satisfying `Adj u v` are meaningful. -/
  cost : V → V → ℝ
  /-- Every directed edge has strictly positive cost. -/
  cost_pos : ∀ ⦃u v : V⦄, Adj u v → 0 < cost u v

namespace WeightedDigraph

variable {V : Type*} (G : WeightedDigraph V)

/-- Directed walks (called *paths* in `arXiv:2506.09966`, not required to be simple) from `u` to
`v` in `G`, represented via `TauCeti.ArrowWalk` over `G.toDigraph.AdjHom`. -/
abbrev Walk (u v : V) : Type _ :=
  ArrowWalk G.toDigraph.AdjHom u v

/-- The vertex-sequence length $k \ge 1$ of a path (`main.tex` L65–67), equal to the number of
edges plus one. -/
def vertexLength {u v : V} (p : G.Walk u v) : ℕ :=
  p.vertices.length

@[simp]
theorem vertexLength_eq {u v : V} (p : G.Walk u v) :
    G.vertexLength p = p.length + 1 :=
  @Quiver.Path.vertices_length V ⟨G.toDigraph.AdjHom⟩ u v p

/-- Prepend a single directed edge `(u, v)` to the beginning of a walk from `v` to `w`. -/
def prepend {u v w : V} (h : G.Adj u v) (p : G.Walk v w) : G.Walk u w :=
  ((ArrowWalk.nil u).cons ⟨h⟩).comp p

@[simp]
theorem vertices_prepend {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (G.prepend h p).vertices = u :: p.vertices :=
  ArrowWalk.vertices_nil_cons_comp (Q := G.toDigraph.AdjHom) ⟨h⟩ p

@[simp]
theorem length_prepend {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (G.prepend h p).length = p.length + 1 := by
  have hlen : (G.prepend h p).length = 1 + p.length :=
    @Quiver.Path.length_comp V ⟨G.toDigraph.AdjHom⟩ u v ((ArrowWalk.nil u).cons ⟨h⟩) w p
  omega

/-- The edge-count length of a concatenated walk is the sum of the lengths. -/
theorem length_comp {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.comp q).length = p.length + q.length :=
  @Quiver.Path.length_comp V ⟨G.toDigraph.AdjHom⟩ u v p w q

/-- The additive cost $d(p) = \sum_{1 \le i < k} d(u_i, u_{i+1})$ of a path `p` (`main.tex`
L72–74), defined via `Quiver.Path.addWeightOfEPs`. -/
def pathCost {u v : V} (p : G.Walk u v) : ℝ :=
  @Quiver.Path.addWeightOfEPs V ⟨G.toDigraph.AdjHom⟩ ℝ _ G.cost u v p

@[simp]
theorem pathCost_nil (u : V) : G.pathCost (ArrowWalk.nil u) = 0 :=
  @Quiver.Path.addWeightOfEPs_nil V ⟨G.toDigraph.AdjHom⟩ ℝ _ G.cost u

@[simp]
theorem pathCost_cons {u v w : V} (p : G.Walk u v) (e : G.toDigraph.AdjHom v w) :
    G.pathCost (p.cons e) = G.pathCost p + G.cost v w :=
  @Quiver.Path.addWeightOfEPs_cons V ⟨G.toDigraph.AdjHom⟩ ℝ _ G.cost u v w p e

@[simp]
theorem pathCost_comp {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    G.pathCost (p.comp q) = G.pathCost p + G.pathCost q :=
  @Quiver.Path.addWeightOfEPs_comp V ⟨G.toDigraph.AdjHom⟩ ℝ _ G.cost u v w p q

@[simp]
theorem pathCost_prepend {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    G.pathCost (G.prepend h p) = G.cost u v + G.pathCost p := by
  simp [prepend]

/-- Every path in a weighted directed graph with positive edge costs has nonnegative cost. -/
theorem pathCost_nonneg {u v : V} (p : G.Walk u v) : 0 ≤ G.pathCost p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [pathCost_cons]
    linarith [G.cost_pos e.down]

/-- Every path traversing at least one edge has strictly positive cost. -/
theorem pathCost_pos_of_length_pos {u v : V} (p : G.Walk u v) (hp : 0 < p.length) :
    0 < G.pathCost p := by
  cases p with
  | nil => simp at hp
  | cons p e =>
    rw [pathCost_cons]
    linarith [G.pathCost_nonneg p, G.cost_pos e.down]

/-- A path `p` is a *subpath* of `q` if `q` decomposes as `q₁.comp p |>.comp q₂` (`main.tex`
L67–68). -/
def IsSubpath {s t u v : V} (p : G.Walk s t) (q : G.Walk u v) : Prop :=
  ∃ (q₁ : G.Walk u s) (q₂ : G.Walk t v), q = (q₁.comp p).comp q₂

/-- A path `p` is a *proper subpath* of `q` if `p` is a subpath of `q` with strictly fewer edges
(`main.tex` L68–70). -/
def IsProperSubpath {s t u v : V} (p : G.Walk s t) (q : G.Walk u v) : Prop :=
  G.IsSubpath p q ∧ p.length < q.length

/-- Subpath inclusion is equivalent to contiguous infix inclusion of vertex lists (`main.tex`
L67–68). -/
theorem isSubpath_iff_vertices_infix {s t u v : V} (p : G.Walk s t) (q : G.Walk u v) :
    G.IsSubpath p q ↔ p.vertices <:+: q.vertices := by
  constructor
  · rintro ⟨q₁, q₂, rfl⟩
    refine ⟨q₁.vertices.dropLast, q₂.vertices.tail, ?_⟩
    have hq₂ne : q₂.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨G.toDigraph.AdjHom⟩ t v q₂
    have hq₂head : q₂.vertices = t :: q₂.vertices.tail := by
      conv_lhs => rw [← List.cons_head_tail hq₂ne]
      rw [@Quiver.Path.vertices_head_eq V ⟨G.toDigraph.AdjHom⟩ t v q₂ hq₂ne]
    have hcomp1 := ArrowWalk.vertices_comp q₁ p
    have hcomp2 := ArrowWalk.vertices_comp (q₁.comp p) q₂
    have hdrop : (q₁.comp p).vertices.dropLast ++ [t] = (q₁.comp p).vertices :=
      @Quiver.Path.dropLast_append_end_eq V ⟨G.toDigraph.AdjHom⟩ u t (q₁.comp p)
    calc
      q₁.vertices.dropLast ++ p.vertices ++ q₂.vertices.tail
          = (q₁.comp p).vertices ++ q₂.vertices.tail := by rw [hcomp1]
      _ = (q₁.comp p).vertices.dropLast ++ [t] ++ q₂.vertices.tail := by rw [hdrop]
      _ = (q₁.comp p).vertices.dropLast ++ (t :: q₂.vertices.tail) := by
            rw [List.append_assoc, List.singleton_append]
      _ = (q₁.comp p).vertices.dropLast ++ q₂.vertices := by rw [← hq₂head]
      _ = ((q₁.comp p).comp q₂).vertices := hcomp2.symm
  · rintro ⟨l₁, l₂, hl⟩
    let _ : Quiver V := ⟨G.toDigraph.AdjHom⟩
    have hqlen : q.vertices.length = q.length + 1 :=
      @Quiver.Path.vertices_length V ⟨G.toDigraph.AdjHom⟩ u v q
    have hplen : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨G.toDigraph.AdjHom⟩ s t p
    have hl1_le : l₁.length ≤ q.length := by
      have hlen := congrArg List.length hl
      simp only [List.length_append, hqlen, hplen] at hlen
      omega
    obtain ⟨x, q₁, qrest, hq_eq, hq₁_len⟩ :=
      @Quiver.Path.exists_eq_comp_of_le_length V ⟨G.toDigraph.AdjHom⟩ u v q l₁.length hl1_le
    have hqrest_len : p.length ≤ qrest.length := by
      have hlen := congrArg List.length hl
      have hlen2 : q.length = q₁.length + qrest.length := by
        rw [hq_eq]
        exact @Quiver.Path.length_comp V ⟨G.toDigraph.AdjHom⟩ u x q₁ v qrest
      simp only [List.length_append, hqlen, hplen] at hlen
      omega
    obtain ⟨y, p', q₂, hqrest_eq, hp'_len⟩ :=
      @Quiver.Path.exists_eq_comp_of_le_length V ⟨G.toDigraph.AdjHom⟩ x v qrest p.length hqrest_len
    have hverts : q.vertices =
        (ArrowWalk.vertices q₁).dropLast ++ ArrowWalk.vertices p' ++
          (ArrowWalk.vertices q₂).tail := by
      have hq₂ne : ArrowWalk.vertices q₂ ≠ [] :=
        @Quiver.Path.vertices_ne_nil V ⟨G.toDigraph.AdjHom⟩ y v q₂
      have hq₂head : ArrowWalk.vertices q₂ = y :: (ArrowWalk.vertices q₂).tail := by
        conv_lhs => rw [← List.cons_head_tail hq₂ne]
        rw [@Quiver.Path.vertices_head_eq V ⟨G.toDigraph.AdjHom⟩ y v q₂ hq₂ne]
      have hdrop : (ArrowWalk.vertices (ArrowWalk.comp q₁ p')).dropLast ++ [y] =
          ArrowWalk.vertices (ArrowWalk.comp q₁ p') :=
        @Quiver.Path.dropLast_append_end_eq V ⟨G.toDigraph.AdjHom⟩ u y (ArrowWalk.comp q₁ p')
      have hassoc : ArrowWalk.comp q₁ (ArrowWalk.comp p' q₂) =
          ArrowWalk.comp (ArrowWalk.comp q₁ p') q₂ :=
        (@Quiver.Path.comp_assoc V ⟨G.toDigraph.AdjHom⟩ u x y v q₁ p' q₂).symm
      have hq' : q = ArrowWalk.comp (ArrowWalk.comp q₁ p') q₂ := by
        rw [hq_eq, hqrest_eq]
        exact hassoc
      calc
        q.vertices = (ArrowWalk.vertices (ArrowWalk.comp q₁ p')).dropLast ++
            ArrowWalk.vertices q₂ := by rw [hq', ArrowWalk.vertices_comp]
        _ = (ArrowWalk.vertices (ArrowWalk.comp q₁ p')).dropLast ++
            (y :: (ArrowWalk.vertices q₂).tail) := congrArg (_ ++ ·) hq₂head
        _ = (ArrowWalk.vertices (ArrowWalk.comp q₁ p')).dropLast ++ [y] ++
            (ArrowWalk.vertices q₂).tail := by rw [← List.singleton_append, ← List.append_assoc]
        _ = ArrowWalk.vertices (ArrowWalk.comp q₁ p') ++
            (ArrowWalk.vertices q₂).tail := by rw [hdrop]
        _ = (ArrowWalk.vertices q₁).dropLast ++ ArrowWalk.vertices p' ++
            (ArrowWalk.vertices q₂).tail := by rw [ArrowWalk.vertices_comp]
    have hdrop_len : (ArrowWalk.vertices q₁).dropLast.length = l₁.length := by
      rw [List.length_dropLast, @Quiver.Path.vertices_length V ⟨G.toDigraph.AdjHom⟩ u x q₁,
        hq₁_len]
      omega
    have hp'_vlen : (ArrowWalk.vertices p').length = p.vertices.length := by
      rw [@Quiver.Path.vertices_length V ⟨G.toDigraph.AdjHom⟩ x y p', hplen, hp'_len]
    have h1 : l₁ ++ (p.vertices ++ l₂) =
        (ArrowWalk.vertices q₁).dropLast ++
          (ArrowWalk.vertices p' ++ (ArrowWalk.vertices q₂).tail) := by
      rw [← List.append_assoc, ← List.append_assoc, hl, hverts]
    have htail_eq : p.vertices ++ l₂ =
        ArrowWalk.vertices p' ++ (ArrowWalk.vertices q₂).tail :=
      (List.append_inj h1 hdrop_len.symm).2
    have hpv_eq : p.vertices = ArrowWalk.vertices p' :=
      (List.append_inj htail_eq hp'_vlen.symm).1
    have hxs : x = s := by
      have hhead := congrArg List.head? hpv_eq
      rw [@Quiver.Path.vertices_head? V ⟨G.toDigraph.AdjHom⟩ s t p,
        @Quiver.Path.vertices_head? V ⟨G.toDigraph.AdjHom⟩ x y p'] at hhead
      exact (Option.some.inj hhead).symm
    have hyt : y = t := by
      have hlast := congrArg List.getLast? hpv_eq
      rw [ArrowWalk.vertices_getLast? p, ArrowWalk.vertices_getLast? p'] at hlast
      exact (Option.some.inj hlast).symm
    subst hxs; subst hyt
    have hp_eq : p' = p := ArrowWalk.vertices_injective hpv_eq.symm
    subst hp_eq
    refine ⟨q₁, q₂, ?_⟩
    rw [hq_eq, hqrest_eq]
    exact (@Quiver.Path.comp_assoc V ⟨G.toDigraph.AdjHom⟩ u x y v q₁ p' q₂).symm

/-- Proper subpath inclusion is equivalent to strict contiguous infix inclusion of vertex lists
(`main.tex` L68–70). -/
theorem isProperSubpath_iff_vertices_strict_infix {s t u v : V} (p : G.Walk s t) (q : G.Walk u v) :
    G.IsProperSubpath p q ↔ p.vertices <:+: q.vertices ∧ p.vertices ≠ q.vertices := by
  rw [IsProperSubpath, G.isSubpath_iff_vertices_infix]
  refine and_congr_right fun hinfix ↦ ⟨fun hlt heq ↦ ?_, fun hne ↦ ?_⟩
  · have hlen := congrArg List.length heq
    have hplen : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨G.toDigraph.AdjHom⟩ s t p
    have hqlen : q.vertices.length = q.length + 1 :=
      @Quiver.Path.vertices_length V ⟨G.toDigraph.AdjHom⟩ u v q
    omega
  · obtain ⟨l₁, l₂, hl⟩ := hinfix
    have hlen := congrArg List.length hl
    have hplen : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨G.toDigraph.AdjHom⟩ s t p
    have hqlen : q.vertices.length = q.length + 1 :=
      @Quiver.Path.vertices_length V ⟨G.toDigraph.AdjHom⟩ u v q
    rw [List.length_append, List.length_append, hplen, hqlen] at hlen
    by_contra hnot
    have hl12 : l₁.length = 0 ∧ l₂.length = 0 := by omega
    rw [List.length_eq_zero_iff, List.length_eq_zero_iff] at hl12
    rcases hl12 with ⟨rfl, rfl⟩
    simp only [List.nil_append, List.append_nil] at hl
    exact hne hl

/-- **Definition 1 (`d:tightpath`, `main.tex` L76–90)**: A path `p` from `u` to `v` is *tight*
for threshold `γ` if `d(p) ≤ γ` and every one-edge extension of `p` at either end exceeds `γ`. -/
def IsTightPath (γ : ℝ) {u v : V} (p : G.Walk u v) : Prop :=
  G.pathCost p ≤ γ ∧
    (∀ u₀, G.Adj u₀ u → γ < G.cost u₀ u + G.pathCost p) ∧
    (∀ v₁, G.Adj v v₁ → γ < G.pathCost p + G.cost v v₁)

/-- Characterization of `IsTightPath` in terms of path cost and one-edge extensions. -/
theorem isTightPath_iff (γ : ℝ) {u v : V} (p : G.Walk u v) :
    G.IsTightPath γ p ↔
      G.pathCost p ≤ γ ∧
      (∀ u₀, G.Adj u₀ u → γ < G.cost u₀ u + G.pathCost p) ∧
      (∀ v₁, G.Adj v v₁ → γ < G.pathCost p + G.cost v v₁) :=
  Iff.rfl

/-- `IsTightPath` expressed literally via one-edge left (`prepend`) and right (`cons`) path
extensions (`main.tex` L85–87). -/
theorem isTightPath_iff_extensions (γ : ℝ) {u v : V} (p : G.Walk u v) :
    G.IsTightPath γ p ↔
      G.pathCost p ≤ γ ∧
      (∀ u₀ (h : G.Adj u₀ u), γ < G.pathCost (G.prepend h p)) ∧
      (∀ v₁ (h : G.Adj v v₁), γ < G.pathCost (p.cons ⟨h⟩)) := by
  simp only [IsTightPath, pathCost_prepend, pathCost_cons]

/-- **Proposition 5 (`p:extendpath`, `main.tex` L147–166)**: A path `p` in a graph with positive
edge costs is tight for threshold `γ` if and only if `d(p) ≤ γ` and every path `p'` having `p` as
a proper subpath satisfies `d(p') > γ`. -/
theorem isTightPath_iff_forall_properSubpath (γ : ℝ) {u v : V} (p : G.Walk u v) :
    G.IsTightPath γ p ↔
      G.pathCost p ≤ γ ∧ ∀ s t (p' : G.Walk s t), G.IsProperSubpath p p' → γ < G.pathCost p' := by
  constructor
  · rintro ⟨hcost, hleft, hright⟩
    refine ⟨hcost, fun s t p' ⟨⟨q₁, q₂, hp'⟩, hlt⟩ ↦ ?_⟩
    subst hp'
    have hlen : ((q₁.comp p).comp q₂).length = q₁.length + p.length + q₂.length := by
      rw [G.length_comp, G.length_comp]
    have hpos : 0 < q₁.length ∨ 0 < q₂.length := by omega
    rcases hpos with hq₁ | hq₂
    · cases q₁ with
      | nil => simp at hq₁
      | @cons u₀ _ q₁' e =>
        have h1 : γ < G.cost u₀ u + G.pathCost p := hleft u₀ e.down
        have h2 : 0 ≤ G.pathCost q₁' := G.pathCost_nonneg q₁'
        have h3 : 0 ≤ G.pathCost q₂ := G.pathCost_nonneg q₂
        rw [pathCost_comp, pathCost_comp, pathCost_cons]
        linarith
    · obtain ⟨v₁, e, q₂', hq₂_eq⟩ :
          ∃ (v₁ : V) (e : G.toDigraph.AdjHom v v₁) (q₂' : G.Walk v₁ t),
            q₂ = ((ArrowWalk.nil v).cons e).comp q₂' := by
        obtain ⟨v₁, r₁, r₂, hr_eq, hr₁_len⟩ :=
          @Quiver.Path.exists_eq_comp_of_le_length V ⟨G.toDigraph.AdjHom⟩ v t q₂ 1 hq₂
        cases r₁ with
        | nil => simp at hr₁_len
        | cons r₁' e =>
          cases r₁' with
          | nil => exact ⟨v₁, e, r₂, hr_eq⟩
          | cons _ _ => simp at hr₁_len
      rw [hq₂_eq, pathCost_comp, pathCost_comp, pathCost_comp, pathCost_cons, pathCost_nil]
      have h1 : γ < G.pathCost p + G.cost v v₁ := hright v₁ e.down
      have h2 : 0 ≤ G.pathCost q₁ := G.pathCost_nonneg q₁
      have h3 : 0 ≤ G.pathCost q₂' := G.pathCost_nonneg q₂'
      linarith
  · rintro ⟨hcost, hprop⟩
    refine ⟨hcost, fun u₀ h ↦ ?_, fun v₁ h ↦ ?_⟩
    · have hsub : G.IsProperSubpath p (G.prepend h p) := by
        refine ⟨⟨(ArrowWalk.nil u₀).cons ⟨h⟩, ArrowWalk.nil v, ?_⟩, ?_⟩
        · simp [prepend]
        · simp
      simpa [pathCost_prepend] using hprop u₀ v (G.prepend h p) hsub
    · have hsub : G.IsProperSubpath p (p.cons ⟨h⟩) := by
        refine ⟨⟨ArrowWalk.nil u, (ArrowWalk.nil v).cons ⟨h⟩, ?_⟩, ?_⟩
        · simp [ArrowWalk.comp, Quiver.Path.comp_cons]
        · simp
      simpa [pathCost_cons] using hprop u v₁ (p.cons ⟨h⟩) hsub

/-- Every finite weighted directed graph has a strictly positive uniform lower bound on all edge
costs. -/
theorem exists_pos_le_cost [Finite V] :
    ∃ m : ℝ, 0 < m ∧ ∀ ⦃u v : V⦄, G.Adj u v → m ≤ G.cost u v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let edges : Finset (V × V) := Finset.univ.filter fun e ↦ G.Adj e.1 e.2
  by_cases hne : edges.Nonempty
  · let costs : Finset ℝ := edges.image fun e ↦ G.cost e.1 e.2
    have hcosts : costs.Nonempty := hne.image _
    refine ⟨costs.min' hcosts, ?_, fun u v huv ↦ ?_⟩
    · obtain ⟨e, he, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem costs hcosts)
      rw [← hmin]
      exact G.cost_pos (Finset.mem_filter.mp he).2
    · exact Finset.min'_le costs _ (Finset.mem_image.mpr ⟨(u, v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩)
  · refine ⟨1, one_pos, fun u v huv ↦ ?_⟩
    exfalso
    exact hne ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩

/-- If every edge has cost at least `m`, then `p.length * m ≤ G.pathCost p`. -/
theorem length_mul_le_pathCost {m : ℝ} (hm : ∀ ⦃u v : V⦄, G.Adj u v → m ≤ G.cost u v)
    {u v : V} (p : G.Walk u v) :
    (p.length : ℝ) * m ≤ G.pathCost p := by
  induction p with
  | nil => simp
  | @cons x y p e ih =>
    change G.Walk u x at p
    change G.toDigraph.AdjHom x y at e
    have hlen : ((ArrowWalk.cons p e).length : ℝ) = (p.length : ℝ) + 1 := by
      simp
    rw [hlen, pathCost_cons]
    linarith [hm e.down]

/-- **Proposition 4 (`p:vcover`, `main.tex` L129–140)**: In a finite weighted directed graph with
threshold `γ ≥ 0`, every vertex belongs to at least one tight path. -/
theorem exists_tightPath_mem [Finite V] {γ : ℝ} (hγ : 0 ≤ γ) (u : V) :
    ∃ s t, ∃ p : G.Walk s t, u ∈ p.vertices ∧ G.IsTightPath γ p := by
  obtain ⟨m, hm_pos, hm_le⟩ := G.exists_pos_le_cost
  -- Induct on the remaining edge budget `⌊(γ - d(p)) / m⌋` starting from the length-1 path `(u)`.
  suffices h : ∀ (k : ℕ) {s t : V} (p : G.Walk s t),
      u ∈ p.vertices → G.pathCost p ≤ γ → Nat.floor ((γ - G.pathCost p) / m) ≤ k →
      ∃ s' t', ∃ p' : G.Walk s' t', u ∈ p'.vertices ∧ G.IsTightPath γ p' by
    exact h (Nat.floor (γ / m)) (ArrowWalk.nil u) (by simp) (by simpa using hγ) (by simp)
  intro k
  induction k with
  | zero =>
    intro s t p hu hcost hfl
    have hlt : γ - G.pathCost p < m := by
      have hdiv : (γ - G.pathCost p) / m < 1 := by
        have h0 : Nat.floor ((γ - G.pathCost p) / m) = 0 := Nat.eq_zero_of_le_zero hfl
        exact (Nat.floor_eq_zero.mp h0)
      exact (div_lt_one hm_pos).mp hdiv
    refine ⟨s, t, p, hu, hcost, fun u₀ h ↦ ?_, fun v₁ h ↦ ?_⟩
    · linarith [hm_le h]
    · linarith [hm_le h]
  | succ k ih =>
    intro s t p hu hcost hfl
    by_cases htight : G.IsTightPath γ p
    · exact ⟨s, t, p, hu, htight⟩
    · simp only [IsTightPath, not_and_or, not_forall, not_lt] at htight
      rcases htight with hnotle | ⟨u₀, hu₀, hle⟩ | ⟨v₁, hv₁, hle⟩
      · exact absurd hcost hnotle
      · have hstep : (γ - G.pathCost (G.prepend hu₀ p)) / m ≤ (γ - G.pathCost p) / m - 1 := by
          rw [pathCost_prepend]
          have h1 : γ - (G.cost u₀ s + G.pathCost p) ≤ γ - G.pathCost p - m := by
            linarith [hm_le hu₀]
          have h2 : (γ - (G.cost u₀ s + G.pathCost p)) / m ≤ (γ - G.pathCost p - m) / m :=
            div_le_div_of_nonneg_right h1 hm_pos.le
          have h3 : (γ - G.pathCost p - m) / m = (γ - G.pathCost p) / m - 1 := by
            rw [sub_div, div_self hm_pos.ne']
          linarith
        have hfl' : Nat.floor ((γ - G.pathCost (G.prepend hu₀ p)) / m) ≤ k := by
          have hnn : 0 ≤ (γ - G.pathCost (G.prepend hu₀ p)) / m :=
            div_nonneg (by rw [pathCost_prepend]; linarith) hm_pos.le
          have h1 : (Nat.floor ((γ - G.pathCost (G.prepend hu₀ p)) / m) : ℝ) + 1 ≤
              (γ - G.pathCost p) / m := by
            linarith [Nat.floor_le hnn]
          have h2 : Nat.floor ((γ - G.pathCost (G.prepend hu₀ p)) / m) + 1 ≤
              Nat.floor ((γ - G.pathCost p) / m) :=
            Nat.le_floor (by push_cast; exact h1)
          omega
        exact ih (G.prepend hu₀ p) (by simp [hu]) (by rw [pathCost_prepend]; exact hle) hfl'
      · have hstep : (γ - G.pathCost (p.cons ⟨hv₁⟩)) / m ≤ (γ - G.pathCost p) / m - 1 := by
          rw [pathCost_cons]
          have h1 : γ - (G.pathCost p + G.cost t v₁) ≤ γ - G.pathCost p - m := by
            linarith [hm_le hv₁]
          have h2 : (γ - (G.pathCost p + G.cost t v₁)) / m ≤ (γ - G.pathCost p - m) / m :=
            div_le_div_of_nonneg_right h1 hm_pos.le
          have h3 : (γ - G.pathCost p - m) / m = (γ - G.pathCost p) / m - 1 := by
            rw [sub_div, div_self hm_pos.ne']
          linarith
        have hfl' : Nat.floor ((γ - G.pathCost (p.cons ⟨hv₁⟩)) / m) ≤ k := by
          have hnn : 0 ≤ (γ - G.pathCost (p.cons ⟨hv₁⟩)) / m :=
            div_nonneg (by rw [pathCost_cons]; linarith) hm_pos.le
          have h1 : (Nat.floor ((γ - G.pathCost (p.cons ⟨hv₁⟩)) / m) : ℝ) + 1 ≤
              (γ - G.pathCost p) / m := by
            linarith [Nat.floor_le hnn]
          have h2 : Nat.floor ((γ - G.pathCost (p.cons ⟨hv₁⟩)) / m) + 1 ≤
              Nat.floor ((γ - G.pathCost p) / m) :=
            Nat.le_floor (by push_cast; exact h1)
          omega
        exact ih (p.cons ⟨hv₁⟩)
          (by rw [ArrowWalk.vertices_cons, List.concat_eq_append]; exact List.mem_append_left _ hu)
          (by rw [pathCost_cons]; exact hle) hfl'

/-- Minimum incoming edge cost $d_0$ into `root` in `WithTop ℝ`, equal to `⊤` (`∞`) when `root`
has no immediate predecessor (`main.tex` L790–792, L1056–1058, L1113–1115). -/
def minPredCost [Fintype V] [DecidableRel G.Adj] (root : V) : WithTop ℝ :=
  (Finset.univ.filter fun u ↦ G.Adj u root).inf fun u ↦ (G.cost u root : WithTop ℝ)

/-- Checking `d₀ + d > γ` in `WithTop ℝ` is equivalent to every predecessor `u` of `root` giving
`d(u, root) + d > γ` (`main.tex` L816–821). -/
theorem lt_minPredCost_add_iff [Fintype V] [DecidableRel G.Adj] (root : V) (d γ : ℝ) :
    (γ : WithTop ℝ) < G.minPredCost root + (d : WithTop ℝ) ↔
      ∀ u, G.Adj u root → γ < G.cost u root + d := by
  unfold minPredCost
  set preds := Finset.univ.filter fun u ↦ G.Adj u root
  by_cases hne : preds.Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ :=
      Finset.exists_mem_eq_inf preds hne (fun u ↦ (G.cost u root : WithTop ℝ))
    rw [hmin]
    constructor
    · intro hlt u hu
      have hle : (G.cost u₀ root : WithTop ℝ) ≤ (G.cost u root : WithTop ℝ) := by
        rw [← hmin]
        exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      have hle' : G.cost u₀ root ≤ G.cost u root := WithTop.coe_le_coe.mp hle
      have hlt' : γ < G.cost u₀ root + d := by
        rw [← WithTop.coe_add, WithTop.coe_lt_coe] at hlt
        exact hlt
      linarith
    · intro hall
      have hlt' : γ < G.cost u₀ root + d := hall u₀ (Finset.mem_filter.mp hu₀).2
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      exact hlt'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.inf_empty, WithTop.top_add]
    constructor
    · intro _ u hu
      exfalso
      exact hne ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    · intro _
      exact WithTop.coe_lt_top γ

end WeightedDigraph

end Papers.arxiv_2506_09966
