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
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Negative Edge Costs and the Nonpositive-Cycle Conjecture (Subsection 5.3)

This module formalizes Subsection 5.3 ("Future work") of José Luis Balcázar, *Tight Paths and
Tight Pairs in Weighted Directed Graphs* (`arXiv:2506.09966`, `main.tex` L1384–1407), including:

1. A concrete counterexample showing Proposition 5 (`p:extendpath`) fails when negative edge
   costs are permitted (`main.tex` L1392–1396).
2. A proof of the author's Subsection 5.3 conjecture (`main.tex` L1403–1407): on a finite
   directed graph with arbitrary real edge costs and threshold `γ ≥ 0`, Algorithm 2 fails to
   terminate (from some root vertex, the bookkeeping tree of prefix-`γ`-bounded walks is
   unbounded) if and only if the graph contains a directed cycle of nonpositive total weight.

## Main definitions

* `Papers.arxiv_2506_09966.RealWeightedDigraph`: a directed graph extending Mathlib's
  `Digraph V` with arbitrary real edge costs `cost : V → V → ℝ`.
* `Papers.arxiv_2506_09966.RealWeightedDigraph.IsPrefixBounded`: walks whose every prefix has
  cost at most `γ` (matching the walks explored by Algorithm 2).

## Main results

* `Papers.arxiv_2506_09966.RealWeightedDigraph.`
  `exists_nonpos_cycle_iff_unbounded_prefixBounded_walks`:
  proof of the Subsection 5.3 nonpositive-cycle termination conjecture (`main.tex` L1403–1407).
* `Papers.arxiv_2506_09966.negCost_counterexample_extendpath`: counterexample to Proposition 5
  when negative edge costs are allowed (`main.tex` L1392–1396).
-/

public section

namespace Papers.arxiv_2506_09966

open TauCeti

/-- A directed graph with arbitrary real edge costs (possibly zero or negative), as considered in
Subsection 5.3 ("Future work", `main.tex` L1392–1407). -/
@[ext]
structure RealWeightedDigraph (V : Type*) extends Digraph V where
  /-- Arbitrary real edge cost function. -/
  cost : V → V → ℝ

namespace RealWeightedDigraph

variable {V : Type*} (G : RealWeightedDigraph V)

/-- Walks in a real-weighted directed graph. -/
abbrev Walk (u v : V) : Type _ :=
  ArrowWalk G.toDigraph.AdjHom u v

/-- Additive path cost in a real-weighted directed graph. -/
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

private theorem length_comp {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.comp q).length = p.length + q.length :=
  @Quiver.Path.length_comp V ⟨G.toDigraph.AdjHom⟩ u v p w q

private theorem vertices_length {u v : V} (p : G.Walk u v) :
    p.vertices.length = p.length + 1 :=
  @Quiver.Path.vertices_length V ⟨G.toDigraph.AdjHom⟩ u v p

private theorem dropLast_append_end {u v : V} (p : G.Walk u v) :
    p.vertices.dropLast ++ [v] = p.vertices :=
  @Quiver.Path.dropLast_append_end_eq V ⟨G.toDigraph.AdjHom⟩ u v p

private theorem exists_eq_comp_of_le_length {u v : V} (p : G.Walk u v) {n : ℕ}
    (hn : n ≤ p.length) :
    ∃ (x : V) (p₁ : G.Walk u x) (p₂ : G.Walk x v), p = p₁.comp p₂ ∧ p₁.length = n :=
  @Quiver.Path.exists_eq_comp_of_le_length V ⟨G.toDigraph.AdjHom⟩ u v p n hn

private theorem exists_eq_comp_and_length_eq_of_lt_length {u v : V} (p : G.Walk u v) (n : ℕ)
    (hn : n < p.vertices.length) :
    ∃ (x : V) (p₁ : G.Walk u x) (p₂ : G.Walk x v),
      p = p₁.comp p₂ ∧ p₁.length = n ∧ x = p.vertices[n] :=
  @Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length V ⟨G.toDigraph.AdjHom⟩ u v p n hn

/-- Two decompositions of the same walk whose prefixes have the same length have the same
midpoint and identical prefixes. -/
private theorem prefix_eq_of_comp_eq {u v x y : V}
    {p₁ : G.Walk u x} {p₂ : G.Walk x v} {q₁ : G.Walk u y} {q₂ : G.Walk y v}
    (hcomp : p₁.comp p₂ = q₁.comp q₂) (hlen : p₁.length = q₁.length) :
    ∃ hxy : x = y, p₁ = hxy ▸ q₁ := by
  have hveq : p₁.vertices.dropLast ++ p₂.vertices = q₁.vertices.dropLast ++ q₂.vertices := by
    rw [← ArrowWalk.vertices_comp p₁ p₂, ← ArrowWalk.vertices_comp q₁ q₂, hcomp]
  have hdlen : p₁.vertices.dropLast.length = q₁.vertices.dropLast.length := by
    rw [List.length_dropLast, List.length_dropLast, G.vertices_length p₁,
      G.vertices_length q₁, hlen]
  have hdrop := (List.append_inj hveq hdlen).1
  have hrest := (List.append_inj hveq hdlen).2
  have hxy : x = y := by
    have hh := congrArg List.head? hrest
    rw [@Quiver.Path.vertices_head? V ⟨G.toDigraph.AdjHom⟩ x v p₂,
      @Quiver.Path.vertices_head? V ⟨G.toDigraph.AdjHom⟩ y v q₂] at hh
    exact Option.some.inj hh
  subst hxy
  refine ⟨rfl, ArrowWalk.vertices_injective ?_⟩
  dsimp only
  rw [← G.dropLast_append_end p₁, ← G.dropLast_append_end q₁, hdrop]

private theorem prefix_pathCost_eq_of_comp_eq {u v x y : V}
    {p₁ : G.Walk u x} {p₂ : G.Walk x v} {q₁ : G.Walk u y} {q₂ : G.Walk y v}
    (hcomp : p₁.comp p₂ = q₁.comp q₂) (hlen : p₁.length = q₁.length) :
    G.pathCost p₁ = G.pathCost q₁ := by
  obtain ⟨hxy, hpq⟩ := G.prefix_eq_of_comp_eq hcomp hlen
  subst hxy
  exact congrArg G.pathCost hpq

/-- A walk `p` is *prefix-`γ`-bounded* if every prefix of `p` has cost at most `γ` — these are
precisely the walks entered into the bookkeeping tree of Algorithm 2 (`main.tex` L799–804,
L1403–1407). -/
def IsPrefixBounded (γ : ℝ) {u v : V} (p : G.Walk u v) : Prop :=
  ∀ w (q : G.Walk u w) (r : G.Walk w v), p = q.comp r → G.pathCost q ≤ γ

private theorem isPrefixBounded_comp_self_pow {r : V} {c : G.Walk r r} {γ : ℝ} (hγ : 0 ≤ γ)
    (hc_le : G.pathCost c ≤ 0) (hc_pref : G.IsPrefixBounded 0 c) :
    ∀ n : ℕ, ∃ p : G.Walk r r,
      p.length = n * c.length ∧ G.pathCost p ≤ 0 ∧ G.IsPrefixBounded γ p := by
  intro n
  induction n with
  | zero =>
    refine ⟨ArrowWalk.nil r, by simp, by simp, fun w q s hq ↦ ?_⟩
    have hq0 : q.length = 0 :=
      @Quiver.Path.nil_of_comp_eq_nil_left V ⟨G.toDigraph.AdjHom⟩ r w q s hq.symm
    have hwr : r = w := @Quiver.Path.eq_of_length_zero V ⟨G.toDigraph.AdjHom⟩ r w q hq0
    subst hwr
    have hqnil : q = ArrowWalk.nil r :=
      (@Quiver.Path.length_eq_zero_iff V ⟨G.toDigraph.AdjHom⟩ r q).mp hq0
    subst hqnil
    simpa using hγ
  | succ n ih =>
    obtain ⟨p, hplen, hpcost, hppref⟩ := ih
    refine ⟨p.comp c, ?_, ?_, ?_⟩
    · rw [G.length_comp, hplen, Nat.succ_mul]
    · rw [pathCost_comp]; linarith
    · intro w q s hqs
      have hlen_eq : p.length + c.length = q.length + s.length := by
        rw [← G.length_comp p c, ← G.length_comp q s, hqs]
      by_cases hle : q.length ≤ p.length
      · obtain ⟨x, p₁, p₂, hp_eq, hp₁_len⟩ := G.exists_eq_comp_of_le_length p hle
        have hcomp_eq : q.comp s = p₁.comp (p₂.comp c) := by
          rw [← hqs, hp_eq]
          exact @Quiver.Path.comp_assoc V ⟨G.toDigraph.AdjHom⟩ r x r r p₁ p₂ c
        obtain ⟨hwx, hqp₁⟩ := G.prefix_eq_of_comp_eq hcomp_eq hp₁_len.symm
        subst hwx
        dsimp only at hqp₁
        rw [hqp₁]
        exact hppref w p₁ p₂ hp_eq
      · have hle' : q.length - p.length ≤ c.length := by omega
        obtain ⟨x, c₁, c₂, hc_eq, hc₁_len⟩ := G.exists_eq_comp_of_le_length c hle'
        have hcomp_eq : q.comp s = (p.comp c₁).comp c₂ := by
          rw [← hqs, hc_eq]
          exact (@Quiver.Path.comp_assoc V ⟨G.toDigraph.AdjHom⟩ r r x r p c₁ c₂).symm
        have hlen_pc1 : q.length = (p.comp c₁).length := by
          rw [G.length_comp p c₁, hc₁_len]; omega
        obtain ⟨hwx, hqpc⟩ := G.prefix_eq_of_comp_eq hcomp_eq hlen_pc1
        subst hwx
        dsimp only at hqpc
        rw [hqpc, pathCost_comp]
        linarith [hc_pref w c₁ c₂ hc_eq]

private theorem exists_prefix_bounded_cyclic_shift {u : V} (c : G.Walk u u)
    (hc_pos : 0 < c.length) (hc_le : G.pathCost c ≤ 0) :
    ∃ (r : V) (c' : G.Walk r r),
      0 < c'.length ∧ G.pathCost c' ≤ 0 ∧ G.IsPrefixBounded 0 c' := by
  let prefCost : Fin (c.length + 1) → ℝ := fun k ↦
    let h := G.exists_eq_comp_of_le_length c (Nat.le_of_lt_succ k.2)
    G.pathCost h.choose_spec.choose
  have hne : (Finset.univ : Finset (Fin (c.length + 1))).Nonempty :=
    ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, -, hk₀_max⟩ := Finset.exists_max_image Finset.univ prefCost hne
  have hspec₀ := (G.exists_eq_comp_of_le_length c (Nat.le_of_lt_succ k₀.2)).choose_spec
  set r := (G.exists_eq_comp_of_le_length c (Nat.le_of_lt_succ k₀.2)).choose
  set c₁ : G.Walk u r := hspec₀.choose
  set c₂ : G.Walk r u := hspec₀.choose_spec.choose
  have hc_split : c = c₁.comp c₂ := hspec₀.choose_spec.choose_spec.1
  have hpref_max : ∀ w (q : G.Walk u w) (s : G.Walk w u), c = q.comp s →
      G.pathCost q ≤ G.pathCost c₁ := by
    intro w q s hqs
    have hq_le : q.length ≤ c.length := by
      have h1 := congrArg ArrowWalk.length hqs
      rw [G.length_comp q s] at h1
      omega
    let k : Fin (c.length + 1) := ⟨q.length, Nat.lt_succ_of_le hq_le⟩
    have hmax : prefCost k ≤ prefCost k₀ := hk₀_max k (Finset.mem_univ k)
    have hk_spec := (G.exists_eq_comp_of_le_length c (Nat.le_of_lt_succ k.2)).choose_spec
    set w' := (G.exists_eq_comp_of_le_length c (Nat.le_of_lt_succ k.2)).choose
    set q' : G.Walk u w' := hk_spec.choose
    set s' : G.Walk w' u := hk_spec.choose_spec.choose
    have hqs' : c = q'.comp s' := hk_spec.choose_spec.choose_spec.1
    have hq'_len : q'.length = q.length := hk_spec.choose_spec.choose_spec.2
    have hcost_eq : G.pathCost q = G.pathCost q' :=
      G.prefix_pathCost_eq_of_comp_eq (hqs.symm.trans hqs') hq'_len.symm
    rw [hcost_eq]
    exact hmax
  refine ⟨r, c₂.comp c₁, ?_, ?_, ?_⟩
  · have h1 := G.length_comp c₁ c₂
    have h2 := G.length_comp c₂ c₁
    have h3 := congrArg ArrowWalk.length hc_split
    omega
  · have hc_cost : G.pathCost c = G.pathCost c₁ + G.pathCost c₂ := by
      rw [hc_split, pathCost_comp]
    rw [pathCost_comp]
    linarith
  · intro w q s hqs
    have hlen_eq : c₂.length + c₁.length = q.length + s.length := by
      rw [← G.length_comp c₂ c₁, ← G.length_comp q s, hqs]
    by_cases hle : q.length ≤ c₂.length
    · obtain ⟨x, a, b, hc2_eq, ha_len⟩ := G.exists_eq_comp_of_le_length c₂ hle
      have hcomp_eq : q.comp s = a.comp (b.comp c₁) := by
        rw [← hqs, hc2_eq]
        exact @Quiver.Path.comp_assoc V ⟨G.toDigraph.AdjHom⟩ r x u r a b c₁
      obtain ⟨hwx, hqa⟩ := G.prefix_eq_of_comp_eq hcomp_eq ha_len.symm
      subst hwx
      dsimp only at hqa
      have hsplit' : c = (c₁.comp a).comp b := by
        rw [hc_split, hc2_eq]
        exact (@Quiver.Path.comp_assoc V ⟨G.toDigraph.AdjHom⟩ u r w u c₁ a b).symm
      have hle_max := hpref_max w (c₁.comp a) b hsplit'
      rw [pathCost_comp] at hle_max
      rw [hqa]
      linarith
    · have hle' : q.length - c₂.length ≤ c₁.length := by omega
      obtain ⟨x, a, b, hc1_eq, ha_len⟩ := G.exists_eq_comp_of_le_length c₁ hle'
      have hcomp_eq : q.comp s = (c₂.comp a).comp b := by
        rw [← hqs, hc1_eq]
        exact (@Quiver.Path.comp_assoc V ⟨G.toDigraph.AdjHom⟩ r u x r c₂ a b).symm
      have hlen_c2a : q.length = (c₂.comp a).length := by
        rw [G.length_comp c₂ a, ha_len]; omega
      obtain ⟨hwx, hqca⟩ := G.prefix_eq_of_comp_eq hcomp_eq hlen_c2a
      subst hwx
      dsimp only at hqca
      have hsplit' : c = a.comp (b.comp c₂) := by
        rw [hc_split, hc1_eq]
        exact @Quiver.Path.comp_assoc V ⟨G.toDigraph.AdjHom⟩ u w r u a b c₂
      have hle_max := hpref_max w a (b.comp c₂) hsplit'
      have hc_cost : G.pathCost c = G.pathCost c₁ + G.pathCost c₂ := by
        rw [hc_split, pathCost_comp]
      rw [hqca, pathCost_comp]
      linarith

private theorem exists_short_closed_subwalk [Fintype V] {u v : V} (p : G.Walk u v)
    (hnd : ¬ p.vertices.Nodup) :
    ∃ (x : V) (p₁ : G.Walk u x) (c : G.Walk x x) (p₂ : G.Walk x v),
      p = (p₁.comp c).comp p₂ ∧ 0 < c.length ∧ c.length ≤ Fintype.card V := by
  have hij : ∃ (i j : ℕ) (hi : i < p.vertices.length) (hj : j < p.vertices.length),
      i < j ∧ p.vertices[i] = p.vertices[j] := by
    by_contra hall
    apply hnd
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hall ⟨a.1, b.1, a.2, b.2, hlt, hab⟩
    · exact hall ⟨b.1, a.1, b.2, a.2, hgt, hab.symm⟩
  classical
  let pairs : Finset (Fin p.vertices.length × Fin p.vertices.length) :=
    Finset.univ.filter fun ab ↦ ab.1.1 < ab.2.1 ∧ p.vertices[ab.1.1] = p.vertices[ab.2.1]
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨i, j, hi, hj, hlt, heq⟩ := hij
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩⟩
  obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
    Finset.exists_min_image pairs (fun ab ↦ ab.2.1 - ab.1.1) hpairs_ne
  obtain ⟨-, hab_lt, hab_eq⟩ := Finset.mem_filter.mp hab_mem
  dsimp only at hab_lt hab_eq hab_min
  have hdiff_le : b.1 - a.1 ≤ Fintype.card V := by
    have hinj : Function.Injective (fun k : Fin (b.1 - a.1) ↦
        p.vertices[a.1 + k.1]'(by omega)) := by
      intro k₁ k₂ hk
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hmem' : (⟨a.1 + k₁.1, by omega⟩, ⟨a.1 + k₂.1, by omega⟩) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hk⟩
        have hmin := hab_min _ hmem'
        dsimp only at hmin
        omega
      · have hmem' : (⟨a.1 + k₂.1, by omega⟩, ⟨a.1 + k₁.1, by omega⟩) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hk.symm⟩
        have hmin := hab_min _ hmem'
        dsimp only at hmin
        omega
    simpa using Fintype.card_le_of_injective _ hinj
  have hvlen := G.vertices_length p
  obtain ⟨va, p₁, prest, hp₁_eq, hp₁_len, hva⟩ :=
    G.exists_eq_comp_and_length_eq_of_lt_length p a.1 a.2
  have hprest_vlen := G.vertices_length prest
  have hcomp_len : p.length = p₁.length + prest.length := by
    rw [hp₁_eq, G.length_comp]
  have hba_lt : b.1 - a.1 < prest.vertices.length := by omega
  obtain ⟨vb, c, p₂, hprest_eq, hc_len, hvb⟩ :=
    G.exists_eq_comp_and_length_eq_of_lt_length prest (b.1 - a.1) hba_lt
  have hvab : va = vb := by
    have hp_verts : p.vertices = p₁.vertices.dropLast ++ prest.vertices := by
      rw [hp₁_eq]
      exact ArrowWalk.vertices_comp p₁ prest
    have hdrop_len : p₁.vertices.dropLast.length = a.1 := by
      rw [List.length_dropLast, G.vertices_length p₁, hp₁_len]
      omega
    have hpb : p.vertices[b.1] = prest.vertices[b.1 - a.1] := by
      simp only [hp_verts]
      rw [List.getElem_append_right (by omega)]
      congr 1
      omega
    rw [hva, hvb, hab_eq, hpb]
  subst hvab
  refine ⟨va, p₁, c, p₂, ?_, by omega, by omega⟩
  rw [hp₁_eq, hprest_eq]
  exact (@Quiver.Path.comp_assoc V ⟨G.toDigraph.AdjHom⟩ u va va v p₁ c p₂).symm

/-- **Subsection 5.3 Future Work Conjecture (`main.tex` L1403–1407)**: On a finite real-weighted
directed graph (possibly having zero or negative edge weights) and threshold `γ ≥ 0`, there exists
a directed cycle of nonpositive total weight if and only if from some root vertex there exist
arbitrarily long prefix-`γ`-bounded walks (i.e., Algorithm 2 fails to terminate). -/
theorem exists_nonpos_cycle_iff_unbounded_prefixBounded_walks [Finite V] {γ : ℝ} (hγ : 0 ≤ γ) :
    (∃ u : V, ∃ c : G.Walk u u, 0 < c.length ∧ G.pathCost c ≤ 0) ↔
      ∃ root : V, ∀ n : ℕ, ∃ v : V, ∃ p : G.Walk root v,
        n ≤ p.length ∧ G.IsPrefixBounded γ p := by
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨u, c, hc_pos, hc_le⟩
    obtain ⟨r, c', hc'_pos, hc'_le, hc'_pref⟩ :=
      G.exists_prefix_bounded_cyclic_shift c hc_pos hc_le
    refine ⟨r, fun n ↦ ?_⟩
    obtain ⟨p, hplen, -, hppref⟩ := G.isPrefixBounded_comp_self_pow hγ hc'_le hc'_pref n
    refine ⟨r, p, ?_, hppref⟩
    have : n * 1 ≤ n * c'.length := Nat.mul_le_mul_left n hc'_pos
    omega
  · intro hunb
    by_contra hno
    push Not at hno
    classical
    let shortLists : Finset (List V) :=
      (Finset.range (Fintype.card V + 2)).biUnion fun k ↦
        (Finset.univ : Finset (Fin k → V)).image List.ofFn
    have hmem_short : ∀ {u v : V} (p : G.Walk u v), p.length ≤ Fintype.card V →
        p.vertices ∈ shortLists := by
      intro u v p hplen
      have hvlen := G.vertices_length p
      rw [Finset.mem_biUnion]
      refine ⟨p.vertices.length, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ?_⟩
      exact ⟨fun i ↦ p.vertices[i.1]'i.2, Finset.mem_univ _, List.ofFn_getElem⟩
    let listCost : List V → ℝ := fun l ↦ (l.zip l.tail |>.map fun e ↦ G.cost e.1 e.2).sum
    have hlistCost_eq : ∀ {u v : V} (p : G.Walk u v), listCost p.vertices = G.pathCost p := by
      intro u v p
      induction p with
      | nil => simp [listCost]
      | @cons x y q e ih =>
        change G.Walk u x at q
        change G.toDigraph.AdjHom x y at e
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, pathCost_cons, ← ih]
        have hne : q.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨G.toDigraph.AdjHom⟩ u x q
        have hlast : q.vertices.getLast hne = x :=
          @Quiver.Path.vertices_getLast V ⟨G.toDigraph.AdjHom⟩ u x q hne
        suffices haux : ∀ (l : List V) (hl : l ≠ []),
            listCost (l ++ [y]) = listCost l + G.cost (l.getLast hl) y by
          rw [haux q.vertices hne, hlast]
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons a t iht =>
          intro _
          cases t with
          | nil => simp [listCost]
          | cons b t' =>
            have h1 := iht (List.cons_ne_nil b t')
            simp only [listCost, List.cons_append, List.tail_cons, List.zip_cons_cons,
              List.map_cons, List.sum_cons, List.getLast_cons (List.cons_ne_nil b t')] at h1 ⊢
            linarith
    let closedLists : Finset (List V) := shortLists.filter fun l ↦
      ∃ (u : V) (c : G.Walk u u), c.vertices = l ∧ 0 < c.length
    have hcMin : ∃ cMin : ℝ, 0 < cMin ∧
        ∀ (u : V) (c : G.Walk u u), 0 < c.length → c.length ≤ Fintype.card V →
          cMin ≤ G.pathCost c := by
      by_cases hne : closedLists.Nonempty
      · obtain ⟨l₀, hl₀, hl₀_min⟩ := Finset.exists_min_image closedLists listCost hne
        obtain ⟨-, u₀, c₀, rfl, hc₀_pos⟩ := Finset.mem_filter.mp hl₀
        refine ⟨listCost c₀.vertices, ?_, fun u c hc_pos hc_le ↦ ?_⟩
        · rw [hlistCost_eq c₀]
          exact hno u₀ c₀ hc₀_pos
        · rw [← hlistCost_eq c]
          exact hl₀_min c.vertices (Finset.mem_filter.mpr
            ⟨hmem_short c hc_le, u, c, rfl, hc_pos⟩)
      · refine ⟨1, one_pos, fun u c hc_pos hc_le ↦ ?_⟩
        exfalso
        exact hne ⟨c.vertices, Finset.mem_filter.mpr ⟨hmem_short c hc_le, u, c, rfl, hc_pos⟩⟩
    obtain ⟨cMin, hcMin_pos, hcMin_le⟩ := hcMin
    let simpleLists : Finset (List V) := shortLists.filter fun l ↦
      ∃ (u v : V) (p : G.Walk u v), p.vertices = l
    have hwMin : ∃ wMin : ℝ,
        ∀ (u v : V) (p : G.Walk u v), p.vertices.Nodup → wMin ≤ G.pathCost p := by
      by_cases hne : simpleLists.Nonempty
      · obtain ⟨l₀, -, hl₀_min⟩ := Finset.exists_min_image simpleLists listCost hne
        refine ⟨listCost l₀, fun u v p hnd ↦ ?_⟩
        have hplen : p.length ≤ Fintype.card V := by
          have hvlen := G.vertices_length p
          have hcard : p.vertices.length ≤ Fintype.card V := hnd.length_le_card
          omega
        rw [← hlistCost_eq p]
        exact hl₀_min p.vertices (Finset.mem_filter.mpr ⟨hmem_short p hplen, u, v, p, rfl⟩)
      · refine ⟨0, fun u v p hnd ↦ ?_⟩
        exfalso
        have hvlen := G.vertices_length p
        have hcard : p.vertices.length ≤ Fintype.card V := hnd.length_le_card
        exact hne ⟨p.vertices, Finset.mem_filter.mpr ⟨hmem_short p (by omega), u, v, p, rfl⟩⟩
    obtain ⟨wMin, hwMin_le⟩ := hwMin
    have hbound : ∀ (n : ℕ) {u v : V} (p : G.Walk u v), p.length = n →
        (p.length : ℝ) * cMin ≤
          (Fintype.card V : ℝ) * (G.pathCost p - wMin) + (Fintype.card V : ℝ) * cMin := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u v p hplen
        by_cases hnd : p.vertices.Nodup
        · have hvlen := G.vertices_length p
          have hcard : p.vertices.length ≤ Fintype.card V := hnd.length_le_card
          have hle1 : (p.length : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr (by omega)
          have hle2 : 0 ≤ G.pathCost p - wMin := sub_nonneg.mpr (hwMin_le u v p hnd)
          have hmul1 : (p.length : ℝ) * cMin ≤ (Fintype.card V : ℝ) * cMin :=
            mul_le_mul_of_nonneg_right hle1 hcMin_pos.le
          have hmul2 : 0 ≤ (Fintype.card V : ℝ) * (G.pathCost p - wMin) :=
            mul_nonneg (Nat.cast_nonneg _) hle2
          linarith
        · obtain ⟨x, p₁, c, p₂, hp_eq, hc_pos, hc_le⟩ := G.exists_short_closed_subwalk p hnd
          let p' : G.Walk u v := p₁.comp p₂
          have hlen_p : p.length = p'.length + c.length := by
            have h1 := congrArg ArrowWalk.length hp_eq
            have h2 := G.length_comp (p₁.comp c) p₂
            have h3 := G.length_comp p₁ c
            have h4 : p'.length = p₁.length + p₂.length := G.length_comp p₁ p₂
            omega
          have hcost_p : G.pathCost p = G.pathCost p' + G.pathCost c := by
            rw [hp_eq, pathCost_comp, pathCost_comp, pathCost_comp]
            ring
          have hih := ih p'.length (by omega) p' rfl
          have hc_cost : cMin ≤ G.pathCost c := hcMin_le x c hc_pos hc_le
          have hclen_r : (c.length : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hc_le
          have hstep1 : (c.length : ℝ) * cMin ≤ (Fintype.card V : ℝ) * cMin :=
            mul_le_mul_of_nonneg_right hclen_r hcMin_pos.le
          have hstep2 : (Fintype.card V : ℝ) * cMin ≤ (Fintype.card V : ℝ) * G.pathCost c :=
            mul_le_mul_of_nonneg_left hc_cost (Nat.cast_nonneg _)
          have hlen_cast : (p.length : ℝ) = (p'.length : ℝ) + (c.length : ℝ) := by
            exact_mod_cast hlen_p
          rw [hlen_cast, hcost_p]
          linarith
    obtain ⟨root, hroot⟩ := hunb
    let N : ℕ := Nat.floor (((Fintype.card V : ℝ) * (γ - wMin) + (Fintype.card V : ℝ) * cMin) /
      cMin) + 1
    obtain ⟨v, p, hp_len, hp_pref⟩ := hroot N
    have hp_cost : G.pathCost p ≤ γ := hp_pref v p (ArrowWalk.nil v) (by simp [ArrowWalk.comp])
    have hb := hbound p.length p rfl
    have hdiv : (p.length : ℝ) ≤
        ((Fintype.card V : ℝ) * (γ - wMin) + (Fintype.card V : ℝ) * cMin) / cMin := by
      rw [le_div_iff₀ hcMin_pos]
      have hcard_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hN_gt : ((Fintype.card V : ℝ) * (γ - wMin) + (Fintype.card V : ℝ) * cMin) / cMin <
        (N : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one _
    have hplen_r : (N : ℝ) ≤ (p.length : ℝ) := Nat.cast_le.mpr hp_len
    linarith

end RealWeightedDigraph

/-- **Subsection 5.3 negative-cost warning (`main.tex` L1392–1396)**: When negative edge costs are
allowed, Proposition 5 (`p:extendpath`) fails: on `Fin 3` with edges `(0, 1)` of cost `2` and
`(1, 2)` of cost `-2` and threshold `γ = 1`, the length-1 path `(0)` has cost `0 ≤ 1` and cannot
be extended by one edge within `1`, yet its proper superpath `(0, 1, 2)` has cost `0 ≤ 1`. -/
theorem negCost_counterexample_extendpath :
    let G : RealWeightedDigraph (Fin 3) :=
      { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
        cost := fun u v ↦ if u = 0 ∧ v = 1 then 2 else -2 }
    let p : G.Walk 0 0 := ArrowWalk.nil 0
    let p' : G.Walk 0 2 :=
      ((ArrowWalk.nil 0).cons (x := 1) ⟨Or.inl ⟨rfl, rfl⟩⟩).cons (x := 2) ⟨Or.inr ⟨rfl, rfl⟩⟩
    G.pathCost p ≤ 1 ∧
      (∀ u₀, G.Adj u₀ 0 → 1 < G.cost u₀ 0 + G.pathCost p) ∧
      (∀ v₁, G.Adj 0 v₁ → 1 < G.pathCost p + G.cost 0 v₁) ∧
      (∃ (q₁ : G.Walk 0 0) (q₂ : G.Walk 0 2), p' = (q₁.comp p).comp q₂ ∧ p.length < p'.length) ∧
      G.pathCost p' ≤ 1 := by
  dsimp only
  refine ⟨by norm_num, fun u₀ hu₀ ↦ ?_, fun v₁ hv₁ ↦ ?_, ?_, ?_⟩
  · exfalso; rcases hu₀ with ⟨_, h⟩ | ⟨_, h⟩ <;> revert h <;> decide
  · rcases hv₁ with ⟨_, rfl⟩ | ⟨h, _⟩
    · norm_num
    · exfalso; revert h; decide
  · refine ⟨ArrowWalk.nil 0,
      ((ArrowWalk.nil 0).cons (x := 1) ⟨Or.inl ⟨rfl, rfl⟩⟩).cons (x := 2) ⟨Or.inr ⟨rfl, rfl⟩⟩,
      by simp [ArrowWalk.comp], by simp⟩
  · simp only [RealWeightedDigraph.pathCost_cons, RealWeightedDigraph.pathCost_nil]
    norm_num

end Papers.arxiv_2506_09966
