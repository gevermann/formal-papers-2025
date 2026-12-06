module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Dvořák, Dušan Knop, Michal Opler,
   Jan Pokorný, Ondřej Suchý, Krisztina Szilágyi, "Density of Traceable Graphs",
   arXiv:2506.22269v1, https://arxiv.org/abs/2506.22269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Preliminaries for Density of Traceable Graphs

This module establishes the shared preliminary tools for the formalization of
*Density of Traceable Graphs* (`arXiv:2506.22269v1`):

1. **Turán's Theorem (`turan_edge_bound`)**: any $K_{p+1}$-free finite simple graph on $n$ vertices
   ($p \ge 1$) has at most $(1 - 1/p) \cdot n^2 / 2$ edges, deduced from Mathlib's
   `SimpleGraph.CliqueFree.card_edgeFinset_le` and `SimpleGraph.mul_turanNumber_le`.
2. **Jensen's Inequality (`jensen_sum` and convex specializations)**: general finite Jensen bound
   from `ConvexOn.map_sum_le`, specialized to $x \mapsto x(x-1)/2$, $x \mapsto x^2$,
   $x \mapsto x \log_b x$ ($b > 1$), and $x \mapsto x^q$ ($q \ge 1$).
3. **Traceable Graph Edge & Path-Splitting Tools**: `card_sub_one_le_card_edgeFinset`,
   maximal contiguous color-runs `contiguousRuns` of a Hamiltonian path (powers neighborhood
   diversity, cographs, modular-width, shrub-depth, and distance-to-$\Pi$ reductions).

## Main declarations

- `Papers.arxiv_2506_22269.turan_edge_bound`
- `Papers.arxiv_2506_22269.jensen_sum`,
  `Papers.arxiv_2506_22269.jensen_half_mul_pred`,
  `Papers.arxiv_2506_22269.jensen_sq`,
  `Papers.arxiv_2506_22269.jensen_mul_logb`,
  `Papers.arxiv_2506_22269.jensen_rpow`
- `Papers.arxiv_2506_22269.card_sub_one_le_card_edgeFinset_of_hasHamiltonianPath`,
  `Papers.arxiv_2506_22269.hasHamiltonianPath_induce_of_isChain`,
  `Papers.arxiv_2506_22269.contiguousRuns`,
  `Papers.arxiv_2506_22269.list_isChain_ne_count_bool`

## Source correspondence

- `main.tex` (`sec:preliminaries`, L212–260): Turán's theorem
  (L217–219) and Jensen's inequality (L221–224), plus Hamiltonian-path splitting infrastructure
  used across Section 3 (`Results`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_22269

open Finset SimpleGraph

/-! ### 1. Turán's Theorem -/

section Turan

/-- Any `K_{p+1}`-free finite simple graph `G` on `n` vertices (`p ≥ 1`) has at most
`(1 - 1 / p) * n^2 / 2` edges (`arXiv:2506.22269v1`, Preliminaries). -/
theorem turan_edge_bound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : ℕ} (hp : 1 ≤ p) (hcf : G.CliqueFree (p + 1)) :
    (G.edgeFinset.card : ℝ) ≤ (1 - 1 / (p : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 := by
  have h1 : G.edgeFinset.card ≤ turanNumber (Fintype.card V) p := hcf.card_edgeFinset_le
  have h2 : 2 * p * turanNumber (Fintype.card V) p ≤ (p - 1) * (Fintype.card V) ^ 2 :=
    mul_turanNumber_le
  have hmul : 2 * p * G.edgeFinset.card ≤ (p - 1) * (Fintype.card V) ^ 2 :=
    (Nat.mul_le_mul_left (2 * p) h1).trans h2
  have hmulR :
      (2 : ℝ) * (p : ℝ) * (G.edgeFinset.card : ℝ) ≤
        ((p : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 := by
    have hcast : ((2 * p * G.edgeFinset.card : ℕ) : ℝ) ≤
        (((p - 1) * (Fintype.card V) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hmul
    simpa [Nat.cast_sub hp] using hcast
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hdiv :
      (G.edgeFinset.card : ℝ) ≤ (((p : ℝ) - 1) / (p : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hmul' : (G.edgeFinset.card : ℝ) * 2 ≤
        (((p : ℝ) - 1) / (p : ℝ)) * (Fintype.card V : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpR]
      linarith
    exact hmul'
  have hsimp : ((p : ℝ) - 1) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
    field_simp
  rwa [hsimp] at hdiv

end Turan

/-! ### 2. Jensen's Inequality and Convex Specializations -/

section Jensen

/-- Uniform-weight finite Jensen inequality (`arXiv:2506.22269v1`, Preliminaries): for any convex
function `φ` on a convex set `s`, nonempty finite index set `t`, and points `x i ∈ s`,
`ℓ * φ ((∑ i ∈ t, x i) / ℓ) ≤ ∑ i ∈ t, φ (x i)`. -/
theorem jensen_sum {ι : Type*} (t : Finset ι) (ht : t.Nonempty) (φ : ℝ → ℝ) (s : Set ℝ)
    (hφ : ConvexOn ℝ s φ) (x : ι → ℝ) (hx : ∀ i ∈ t, x i ∈ s) :
    (t.card : ℝ) * φ ((∑ i ∈ t, x i) / (t.card : ℝ)) ≤ ∑ i ∈ t, φ (x i) := by
  have hpos : (0 : ℝ) < (t.card : ℝ) := by exact_mod_cast ht.card_pos
  have hw₀ : ∀ i ∈ t, (0 : ℝ) ≤ 1 / (t.card : ℝ) := fun _ _ ↦ by positivity
  have hw₁ : ∑ _i ∈ t, (1 : ℝ) / (t.card : ℝ) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hpos.ne']
  have hj := hφ.map_sum_le hw₀ hw₁ hx
  simp only [smul_eq_mul, one_div] at hj
  have harg : (∑ i ∈ t, (t.card : ℝ)⁻¹ * x i) = (∑ i ∈ t, x i) / (t.card : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  have hrhs : (∑ i ∈ t, (t.card : ℝ)⁻¹ * φ (x i)) = (∑ i ∈ t, φ (x i)) / (t.card : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rw [harg, hrhs, le_div_iff₀ hpos, mul_comm] at hj
  exact hj

private lemma convexOn_half_mul_pred :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ x * (x - 1) / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hsq : 0 ≤ a * (1 - a) * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- Jensen's inequality for `x ↦ x * (x - 1) / 2` on `ℝ`. -/
theorem jensen_half_mul_pred {ι : Type*} (t : Finset ι) (ht : t.Nonempty) (x : ι → ℝ) :
    (t.card : ℝ) *
        (((∑ i ∈ t, x i) / (t.card : ℝ)) * (((∑ i ∈ t, x i) / (t.card : ℝ)) - 1) / 2) ≤
      ∑ i ∈ t, x i * (x i - 1) / 2 :=
  jensen_sum t ht (fun y ↦ y * (y - 1) / 2) Set.univ convexOn_half_mul_pred x
    fun _ _ ↦ Set.mem_univ _

/-- Jensen's inequality for `x ↦ x ^ 2` on `ℝ`. -/
theorem jensen_sq {ι : Type*} (t : Finset ι) (ht : t.Nonempty) (x : ι → ℝ) :
    (t.card : ℝ) * ((∑ i ∈ t, x i) / (t.card : ℝ)) ^ 2 ≤ ∑ i ∈ t, (x i) ^ 2 :=
  jensen_sum t ht (fun y ↦ y ^ 2) Set.univ (Even.convexOn_pow (by decide)) x
    fun _ _ ↦ Set.mem_univ _

/-- Jensen's inequality for `x ↦ x * Real.logb b x` on `[0, ∞)` when `1 < b`. -/
theorem jensen_mul_logb {ι : Type*} {b : ℝ} (hb : 1 < b) (t : Finset ι) (ht : t.Nonempty)
    (x : ι → ℝ) (hx : ∀ i ∈ t, 0 ≤ x i) :
    (t.card : ℝ) *
        (((∑ i ∈ t, x i) / (t.card : ℝ)) *
          Real.logb b ((∑ i ∈ t, x i) / (t.card : ℝ))) ≤
      ∑ i ∈ t, x i * Real.logb b (x i) := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ ↦ y * Real.logb b y) := by
    have heq : (fun y : ℝ ↦ y * Real.logb b y) = fun y ↦ (Real.log b)⁻¹ * (y * Real.log y) := by
      ext y
      simp only [Real.logb]
      ring
    rw [heq]
    exact Real.convexOn_mul_log.smul (by positivity)
  exact jensen_sum t ht (fun y ↦ y * Real.logb b y) (Set.Ici 0) hconv x hx

/-- Jensen's inequality for `x ↦ x ^ q` on `[0, ∞)` when `1 ≤ q`. -/
theorem jensen_rpow {ι : Type*} {q : ℝ} (hq : 1 ≤ q) (t : Finset ι) (ht : t.Nonempty)
    (x : ι → ℝ) (hx : ∀ i ∈ t, 0 ≤ x i) :
    (t.card : ℝ) * ((∑ i ∈ t, x i) / (t.card : ℝ)) ^ q ≤ ∑ i ∈ t, (x i) ^ q :=
  jensen_sum t ht (fun y ↦ y ^ q) (Set.Ici 0) (convexOn_rpow hq) x hx

end Jensen

/-! ### 3. Traceable Graph Edges and Hamiltonian Path Splitting -/

section WalkSplitting

/-- Any traceable finite simple graph on `n` vertices has at least `n - 1` edges. -/
theorem card_sub_one_le_card_edgeFinset_of_hasHamiltonianPath {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.HasHamiltonianPath) :
    Fintype.card V - 1 ≤ G.edgeFinset.card := by
  obtain ⟨u, v, p, hp⟩ := hG
  have hnd : p.edges.Nodup := hp.isPath.isTrail.edges_nodup
  have hsub : p.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    rw [mem_edgeFinset]
    exact p.edges_subset_edgeSet he
  have hcard : p.edges.toFinset.card = Fintype.card V - 1 := by
    rw [List.toFinset_card_of_nodup hnd, Walk.length_edges, hp.length_eq]
  exact hcard ▸ Finset.card_le_card hsub

/-- A nonempty duplicate-free vertex list chained by `G.Adj` induces a Hamiltonian path on the
induced subgraph on its vertex finset. -/
theorem hasHamiltonianPath_induce_of_isChain {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (l : List V) (hne : l ≠ []) (hnd : l.Nodup) (hchain : l.IsChain G.Adj) :
    (G.induce (l.toFinset : Set V)).HasHamiltonianPath := by
  let S : Set V := (l.toFinset : Set V)
  let l' : List S := l.pmap (fun x hx ↦ ⟨x, List.mem_toFinset.mpr hx⟩) fun _ hx ↦ hx
  have hne' : l' ≠ [] := by
    cases l with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp [l']
  have hmap : l'.map Subtype.val = l := by
    simp [l']
  have hchain' : l'.IsChain (G.induce S).Adj := by
    have haux : ∀ (m : List S), (m.map Subtype.val).IsChain G.Adj → m.IsChain (G.induce S).Adj := by
      intro m hm
      induction m with
      | nil => exact .nil
      | cons a tl ih =>
        cases tl with
        | nil => exact .singleton a
        | cons b tl' =>
          simp only [List.map_cons, List.isChain_cons_cons] at hm
          rw [List.isChain_cons_cons]
          exact ⟨hm.1, ih hm.2⟩
    exact haux l' (hmap ▸ hchain)
  have hnd' : l'.Nodup := by
    have haux : l'.map Subtype.val |>.Nodup := hmap ▸ hnd
    exact List.Nodup.of_map Subtype.val haux
  let p := Walk.ofSupport l' hne' hchain'
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact hnd'
  refine ⟨l'.head hne', l'.getLast hne', p, hp_path.isHamiltonian_of_mem fun ⟨x, hx⟩ ↦ ?_⟩
  rw [Walk.support_ofSupport]
  have hx' : x ∈ l := List.mem_toFinset.mp hx
  exact List.mem_pmap.mpr ⟨x, hx', rfl⟩

/-- Split a nonempty list `l` into maximal contiguous constant-color blocks `(c v, blk)`. -/
@[nolint defsWithUnderscore]
def contiguousRuns {V α : Type*} [DecidableEq α] (c : V → α) : List V → List (α × List V)
  | [] => []
  | [v] => [(c v, [v])]
  | u :: v :: t =>
    match contiguousRuns c (v :: t) with
    | [] => [(c u, [u])]
    | (a, blk) :: rest =>
      if c u = a then (a, u :: blk) :: rest
      else (c u, [u]) :: (a, blk) :: rest

@[simp]
theorem contiguousRuns_nil {V α : Type*} [DecidableEq α] (c : V → α) :
    contiguousRuns c [] = [] := by rfl

@[simp]
theorem contiguousRuns_singleton {V α : Type*} [DecidableEq α] (c : V → α) (v : V) :
    contiguousRuns c [v] = [(c v, [v])] := by rfl

theorem contiguousRuns_ne_nil {V α : Type*} [DecidableEq α] (c : V → α)
    {l : List V} (hl : l ≠ []) : contiguousRuns c l ≠ [] := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons u t =>
    cases t with
    | nil => simp [contiguousRuns]
    | cons v t' =>
      dsimp [contiguousRuns]
      cases h : contiguousRuns c (v :: t') with
      | nil => simp
      | cons hd rest =>
        rcases hd with ⟨a, blk⟩
        dsimp only
        split_ifs <;> simp

theorem contiguousRuns_flatten {V α : Type*} [DecidableEq α] (c : V → α) (l : List V) :
    ((contiguousRuns c l).map Prod.snd).flatten = l := by
  match l with
  | [] => rfl
  | [v] => rfl
  | u :: v :: t =>
    have ih := contiguousRuns_flatten c (v :: t)
    dsimp [contiguousRuns]
    cases h : contiguousRuns c (v :: t) with
    | nil => exact absurd h (contiguousRuns_ne_nil c (List.cons_ne_nil v t))
    | cons hd rest =>
      rcases hd with ⟨a, blk⟩
      rw [h, List.map_cons, List.flatten_cons] at ih
      dsimp only
      split_ifs <;> simp [ih]

theorem contiguousRuns_mem_spec {V α : Type*} [DecidableEq α] (c : V → α) (l : List V) :
    ∀ p ∈ contiguousRuns c l, p.2 ≠ [] ∧ ∀ x ∈ p.2, c x = p.1 := by
  match l with
  | [] => simp [contiguousRuns]
  | [v] => simp [contiguousRuns]
  | u :: v :: t =>
    have ih := contiguousRuns_mem_spec c (v :: t)
    dsimp [contiguousRuns]
    cases h : contiguousRuns c (v :: t) with
    | nil => exact absurd h (contiguousRuns_ne_nil c (List.cons_ne_nil v t))
    | cons hd rest =>
      rcases hd with ⟨a, blk⟩
      rw [h] at ih
      have hhd := ih (a, blk) List.mem_cons_self
      dsimp only
      split_ifs with hcu
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · refine ⟨List.cons_ne_nil u blk, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hcu
          · exact hhd.2 x hx'
        · exact ih p (List.mem_cons_of_mem _ hp')
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · simp
        · exact ih p hp'

theorem contiguousRuns_isChain_ne {V α : Type*} [DecidableEq α] (c : V → α) (l : List V) :
    (contiguousRuns c l).IsChain (fun p q ↦ p.1 ≠ q.1) := by
  match l with
  | [] => exact .nil
  | [v] => exact .singleton _
  | u :: v :: t =>
    have ih := contiguousRuns_isChain_ne c (v :: t)
    dsimp [contiguousRuns]
    cases h : contiguousRuns c (v :: t) with
    | nil => exact absurd h (contiguousRuns_ne_nil c (List.cons_ne_nil v t))
    | cons hd rest =>
      rcases hd with ⟨a, blk⟩
      rw [h] at ih
      dsimp only
      split_ifs with hcu
      · cases ih with
        | singleton => exact .singleton _
        | cons_cons hrel htail => exact .cons_cons hrel htail
      · exact List.isChain_cons_cons.mpr ⟨hcu, ih⟩

private theorem isChain_of_flatten_eq {V : Type*} {R : V → V → Prop} :
    ∀ (blocks : List (List V)),
      (∀ b ∈ blocks, b ≠ []) → blocks.flatten.IsChain R →
      (∀ b ∈ blocks, b.IsChain R) ∧
      blocks.IsChain (fun b₁ b₂ ↦ ∃ h₁ : b₁ ≠ [], ∃ h₂ : b₂ ≠ [], R (b₁.getLast h₁) (b₂.head h₂))
  | [], _, _ => ⟨by simp, .nil⟩
  | b :: bs, hne, hl => by
    have hb_ne : b ≠ [] := hne b List.mem_cons_self
    rcases bs with _ | ⟨b₂, bs'⟩
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hl
      exact ⟨fun x hx ↦ (List.mem_singleton.mp hx) ▸ hl, .singleton b⟩
    · have hb₂_ne : b₂ ≠ [] := hne b₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hl' : (b ++ (b₂ :: bs').flatten).IsChain R := by simpa [List.flatten_cons] using hl
      have hsplit := List.isChain_append.mp hl'
      have hb : b.IsChain R := hsplit.1
      have hsub : (b₂ :: bs').flatten.IsChain R := hsplit.2.1
      have hrec := isChain_of_flatten_eq (b₂ :: bs')
        (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)) hsub
      refine ⟨fun x hx ↦ ?_, List.isChain_cons_cons.mpr ⟨?_, hrec.2⟩⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hb
        · exact hrec.1 x hx'
      · have hhead : (b₂ :: bs').flatten.head? = some (b₂.head hb₂_ne) := by
          rcases List.exists_cons_of_ne_nil hb₂_ne with ⟨hd, tl, hbeq⟩
          simp [hbeq, List.flatten_cons]
        have hrel := hsplit.2.2 (b.getLast hb_ne) (List.getLast?_eq_some_getLast hb_ne)
          (b₂.head hb₂_ne) hhead
        exact ⟨hb_ne, hb₂_ne, hrel⟩

private theorem nodup_of_flatten {V : Type*} :
    ∀ (blocks : List (List V)), blocks.flatten.Nodup →
      (∀ b ∈ blocks, b.Nodup) ∧
      blocks.Pairwise (fun b₁ b₂ ↦ List.Disjoint b₁ b₂)
  | [], _ => ⟨by simp, .nil⟩
  | b :: bs, hnd => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hrec := nodup_of_flatten bs hnd.2.1
    refine ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun b' hb' ↦ ?_, hrec.2⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hnd.1
      · exact hrec.1 x hx'
    · intro v hvb hvb'
      exact hnd.2.2 v hvb v (List.mem_flatten.mpr ⟨b', hb', hvb'⟩) rfl

theorem contiguousRuns_blocks_isChain {V α : Type*} [DecidableEq α] (c : V → α)
    {G : SimpleGraph V} {l : List V} (hchain : l.IsChain G.Adj) :
    (∀ p ∈ contiguousRuns c l, p.2.IsChain G.Adj) ∧
    (contiguousRuns c l).IsChain
      (fun p q ↦ ∃ h₁ : p.2 ≠ [], ∃ h₂ : q.2 ≠ [], G.Adj (p.2.getLast h₁) (q.2.head h₂)) := by
  let blocks := (contiguousRuns c l).map Prod.snd
  have hne : ∀ b ∈ blocks, b ≠ [] := by
    rintro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact (contiguousRuns_mem_spec c l p hp).1
  have hflat : blocks.flatten.IsChain G.Adj := by
    rwa [contiguousRuns_flatten]
  obtain ⟨h1, h2⟩ := isChain_of_flatten_eq blocks hne hflat
  refine ⟨fun p hp ↦ h1 p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩), ?_⟩
  exact (List.isChain_map Prod.snd).mp h2

theorem contiguousRuns_blocks_nodup {V α : Type*} [DecidableEq α] (c : V → α)
    {l : List V} (hnd : l.Nodup) :
    (∀ p ∈ contiguousRuns c l, p.2.Nodup) ∧
    (contiguousRuns c l).Pairwise (fun p q ↦ List.Disjoint p.2 q.2) := by
  let blocks := (contiguousRuns c l).map Prod.snd
  have hflat : blocks.flatten.Nodup := by
    rwa [contiguousRuns_flatten]
  obtain ⟨h1, h2⟩ := nodup_of_flatten blocks hflat
  refine ⟨fun p hp ↦ h1 p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩), ?_⟩
  exact (List.pairwise_map).mp h2

theorem contiguousRuns_blocks_disjoint_fin {V α : Type*} [DecidableEq V] [DecidableEq α]
    (c : V → α) {l : List V} (hnd : l.Nodup) :
    Pairwise (fun i j : Fin (contiguousRuns c l).length ↦
      Disjoint ((contiguousRuns c l)[i].2.toFinset) ((contiguousRuns c l)[j].2.toFinset)) := by
  intro i j hij
  have hpw := (contiguousRuns_blocks_nodup c hnd).2
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [List.mem_toFinset] at hvi hvj
  rcases hij.lt_or_gt with hlt | hlt
  · exact (List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hlt) hvi hvj
  · exact (List.pairwise_iff_getElem.mp hpw j.val i.val j.isLt i.isLt hlt) hvj hvi

theorem mem_biUnion_contiguousRuns_iff {V α : Type*} [DecidableEq V] [DecidableEq α]
    (c : V → α) (l : List V) (v : V) :
    v ∈ Finset.univ.biUnion (fun i : Fin (contiguousRuns c l).length ↦
      (contiguousRuns c l)[i].2.toFinset) ↔ v ∈ l := by
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi⟩
    rw [← contiguousRuns_flatten c l, List.mem_flatten]
    exact ⟨(contiguousRuns c l)[i].2, List.mem_map.mpr ⟨_, List.getElem_mem i.isLt, rfl⟩, hi⟩
  · intro hv
    rw [← contiguousRuns_flatten c l, List.mem_flatten] at hv
    obtain ⟨b, hb, hvb⟩ := hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨i, hi⟩, hvb⟩

private theorem list_isChain_ne_count_bool_aux :
    ∀ (a : Bool) (t : List Bool), (a :: t).IsChain (· ≠ ·) →
      (a :: t).count (!a) ≤ (a :: t).count a ∧ (a :: t).count a ≤ (a :: t).count (!a) + 1
  | a, [], _ => by cases a <;> simp
  | a, b :: t, h => by
    rw [List.isChain_cons_cons] at h
    have ih := list_isChain_ne_count_bool_aux b t h.2
    have hba : b = !a := by cases a <;> cases b <;> simp_all
    subst hba
    simp only [Bool.not_not] at ih
    cases a <;> simp at ih ⊢ <;> omega

theorem list_isChain_ne_count_bool :
    ∀ (l : List Bool), l.IsChain (· ≠ ·) →
      l.count false ≤ l.count true + 1 ∧ l.count true ≤ l.count false + 1
  | [], _ => by simp
  | a :: t, h => by
    have haux := list_isChain_ne_count_bool_aux a t h
    cases a <;> simp only [Bool.not_false, Bool.not_true] at haux <;> omega

end WalkSplitting

end Papers.arxiv_2506_22269
