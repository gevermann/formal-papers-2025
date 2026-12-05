module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Wang, Fanhui Meng, Xiao Ma,
   "Systematic Bernoulli Generator Matrix Codes", arXiv:2504.13731 (v1),
   https://arxiv.org/abs/2504.13731. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases

/-!
# Bipartite Graph Assortativity for Systematic BGM Codes

Formalization of Section VI-A and Section VI-B of Wang, Meng, and Ma,
"Systematic Bernoulli Generator Matrix Codes" (`arXiv:2504.13731v1`), covering bipartite Tanner
graphs of binary generator matrices $\mathbf{G} \in \mathbb{F}_2^{k \times m}$, assortativity
coefficients, configuration-model degree correlation kernels, and the undirected-edge erratum.

## Main declarations

* `bgmBipartiteGraph`, `bgmBipartiteGraph_isBipartiteWith`, `bgmBipartiteGraph_degree_inl`,
  `bgmBipartiteGraph_degree_inr`, `bgmBipartiteGraph_card_edgeFinset`: Tanner graph on
  `Fin k ⊕ Fin m` of `G : Matrix (Fin k) (Fin m) (ZMod 2)`.
* `degreeCount`, `degreeDist`, `avgDegree`, `excessDegreeDist`, `jointDegreeDist`,
  `excessDegreeMean`, `excessDegreeVar`, `assortativityCoeff`: Newman's assortativity metrics.
* `assortativityCoeff_mem_Icc`: universal bound `-1 ≤ r ∧ r ≤ 1`.
* `assortativityCoeff_biregular_bipartite_eq_neg_one`, `assortativityCoeff_completeBipartite_bgm`,
  `assortativityCoeff_p4BgmMatrix_lt_zero`, `assortativityCoeff_neutralBgmMatrix_eq_zero`,
  `assortativityCoeff_assortativeBgmMatrix_eq_one`: unbalanced biregular disassortativity and
  `k = m` BGM witnesses for `r < 0`, `r = 0`, `r > 0`.
* `configModelWeight`, `configModelProb`, `configModelPosKernel`: configuration-model kernels
  (`\label{eq:JointDegDist}`, Algorithm 1).
* `naiveUndirectedAssortativity_path3_gt_one`: Section VI-A counterexample on `path3Graph`.

## Source correspondence & errata

Corresponds to Section VI-A (lines 845–875) and Section VI-B (lines
876–985, Algorithm 1). In Section VI-A eq. (50), normalizing
symmetric undirected endpoint-ordered edge counts by `|E|` rather than oriented darts by `2|E|`
breaks normalization (`sum = 2`) and yields `r = 7 > 1` on `P_3` (`r = -1` under darts).
-/

@[expose] public section

namespace Papers.arxiv_2504_13731

open Finset SimpleGraph

/-! ### 1. Tanner / Normal Bipartite Graph of a BGM Matrix -/

/-- Tanner bipartite graph on `Fin k ⊕ Fin m` associated with `G : Matrix (Fin k) (Fin m) (ZMod 2)`.
Variable node `Sum.inl i` and check node `Sum.inr j` are adjacent iff `G i j ≠ 0`. -/
def bgmBipartiteGraph {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    SimpleGraph (Fin k ⊕ Fin m) where
  Adj u v := match u, v with
    | .inl i, .inr j => G i j ≠ 0
    | .inr j, .inl i => G i j ≠ 0
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

/-- Decidable adjacency instance for `bgmBipartiteGraph`. -/
instance instDecidableRelBgmBipartiteGraphAdj {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    DecidableRel (bgmBipartiteGraph G).Adj
  | .inl i, .inr j => inferInstanceAs (Decidable (G i j ≠ 0))
  | .inr j, .inl i => inferInstanceAs (Decidable (G i j ≠ 0))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- Variable node `Sum.inl i` and check node `Sum.inr j` are adjacent iff `G i j ≠ 0`. -/
@[simp] theorem bgmBipartiteGraph_adj_inl_inr {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (i : Fin k) (j : Fin m) : (bgmBipartiteGraph G).Adj (.inl i) (.inr j) ↔ G i j ≠ 0 := Iff.rfl

/-- Check node `Sum.inr j` and variable node `Sum.inl i` are adjacent iff `G i j ≠ 0`. -/
@[simp] theorem bgmBipartiteGraph_adj_inr_inl {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (j : Fin m) (i : Fin k) : (bgmBipartiteGraph G).Adj (.inr j) (.inl i) ↔ G i j ≠ 0 := Iff.rfl

/-- No two variable nodes are adjacent in `bgmBipartiteGraph G`. -/
@[simp] theorem not_bgmBipartiteGraph_adj_inl_inl {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (i₁ i₂ : Fin k) : ¬ (bgmBipartiteGraph G).Adj (.inl i₁) (.inl i₂) := id

/-- No two check nodes are adjacent in `bgmBipartiteGraph G`. -/
@[simp] theorem not_bgmBipartiteGraph_adj_inr_inr {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (j₁ j₂ : Fin m) : ¬ (bgmBipartiteGraph G).Adj (.inr j₁) (.inr j₂) := id

/-- `bgmBipartiteGraph G` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem bgmBipartiteGraph_isBipartiteWith {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (bgmBipartiteGraph G).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  mem_of_adj u v huv := by
    cases u <;> cases v <;> simp at huv
    · exact Or.inl ⟨Set.mem_range_self _, Set.mem_range_self _⟩
    · exact Or.inr ⟨Set.mem_range_self _, Set.mem_range_self _⟩

/-- `bgmBipartiteGraph G` is a bipartite simple graph. -/
theorem bgmBipartiteGraph_isBipartite {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (bgmBipartiteGraph G).IsBipartite := (bgmBipartiteGraph_isBipartiteWith G).isBipartite

/-- Degree of variable node `Sum.inl i` equals the row-`i` Hamming weight of `G`. -/
theorem bgmBipartiteGraph_degree_inl {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (i : Fin k) :
    (bgmBipartiteGraph G).degree (.inl i) = (Finset.univ.filter fun j ↦ G i j ≠ 0).card := by
  rw [← card_neighborFinset_eq_degree, eq_comm]
  refine Finset.card_bij (fun j _ ↦ Sum.inr j) (fun _ hj ↦ by simpa using hj)
    (fun _ _ _ _ h ↦ Sum.inr.inj h) fun v hv ↦ ?_
  cases v with | inl _ => simp at hv | inr j => exact ⟨j, by simpa using hv, rfl⟩

/-- Degree of check node `Sum.inr j` equals the column-`j` Hamming weight of `G`. -/
theorem bgmBipartiteGraph_degree_inr {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (j : Fin m) :
    (bgmBipartiteGraph G).degree (.inr j) = (Finset.univ.filter fun i ↦ G i j ≠ 0).card := by
  rw [← card_neighborFinset_eq_degree, eq_comm]
  refine Finset.card_bij (fun i _ ↦ Sum.inl i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ Sum.inl.inj h) fun v hv ↦ ?_
  cases v with | inl i => exact ⟨i, by simpa using hv, rfl⟩ | inr _ => simp at hv

/-- Sum of `f` over oriented darts of `bgmBipartiteGraph G` grouped by nonzero entries of `G`. -/
lemma sum_bgmBipartiteGraph_dart {k m : ℕ} {M : Type*} [AddCommMonoid M]
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (f : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → M) :
    ∑ d : (bgmBipartiteGraph G).Dart, f d.toProd.1 d.toProd.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin m ↦ G p.1 p.2 ≠ 0),
        (f (.inl p.1) (.inr p.2) + f (.inr p.2) (.inl p.1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun d : (bgmBipartiteGraph G).Dart ↦ d.toProd.1.isLeft)]
  have hL :
      ∑ d ∈ Finset.univ.filter (fun d : (bgmBipartiteGraph G).Dart ↦ d.toProd.1.isLeft),
          f d.toProd.1 d.toProd.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin m ↦ G p.1 p.2 ≠ 0),
          f (.inl p.1) (.inr p.2) := by
    refine (Finset.sum_bij (fun p hp ↦ ⟨(.inl p.1, .inr p.2), (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ ?_) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)).symm
    · have hp := congrArg SimpleGraph.Dart.toProd h
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at hp; exact Prod.ext hp.1 hp.2
    · rcases d with ⟨⟨u, v⟩, hadj⟩; simp only [mem_filter, mem_univ, true_and] at hd
      cases u with
      | inl i =>
        cases v with
        | inl _ => simp at hadj
        | inr j => exact ⟨(i, j), by simpa using hadj, rfl⟩
      | inr _ => simp at hd
  have hR :
      ∑ d ∈ Finset.univ.filter (fun d : (bgmBipartiteGraph G).Dart ↦ ¬ d.toProd.1.isLeft),
          f d.toProd.1 d.toProd.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin m ↦ G p.1 p.2 ≠ 0),
          f (.inr p.2) (.inl p.1) := by
    refine (Finset.sum_bij (fun p hp ↦ ⟨(.inr p.2, .inl p.1), (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ ?_) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)).symm
    · have hp := congrArg SimpleGraph.Dart.toProd h
      simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at hp; exact Prod.ext hp.2 hp.1
    · rcases d with ⟨⟨u, v⟩, hadj⟩; simp only [mem_filter, mem_univ, true_and] at hd
      cases u with
      | inl _ => simp at hd
      | inr j =>
        cases v with
        | inl i => exact ⟨(i, j), by simpa using hadj, rfl⟩
        | inr _ => simp at hadj
  rw [hL, hR, Finset.sum_add_distrib]

/-- The edge count of `bgmBipartiteGraph G` equals the number of nonzero entries of `G`. -/
theorem bgmBipartiteGraph_card_edgeFinset {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (bgmBipartiteGraph G).edgeFinset.card =
      ((Finset.univ : Finset (Fin k × Fin m)).filter fun p ↦ G p.1 p.2 ≠ 0).card := by
  have hcard : Fintype.card (bgmBipartiteGraph G).Dart =
      2 * ((Finset.univ : Finset (Fin k × Fin m)).filter fun p ↦ G p.1 p.2 ≠ 0).card := by
    rw [Fintype.card_eq_sum_ones, sum_bgmBipartiteGraph_dart G (fun _ _ ↦ (1 : ℕ))]
    simp [Nat.mul_comm]
  rw [(bgmBipartiteGraph G).dart_card_eq_twice_card_edges] at hcard
  exact Nat.mul_left_cancel zero_lt_two hcard

/-! ### 2. Degree, Excess Degree, Joint Degree Distributions & Assortativity -/

section NetworkAssortativity

variable {V : Type*} (Γ : SimpleGraph V) [Fintype V] [DecidableRel Γ.Adj]

/-- The number $N_j$ of vertices of degree `j` in `Γ`. -/
def degreeCount (j : ℕ) : ℕ := (Finset.univ.filter fun v : V ↦ Γ.degree v = j).card

/-- The degree distribution $p_j = N_j / N$ of `Γ` (Section VI-A, eq. (49)). -/
noncomputable def degreeDist (j : ℕ) : ℝ := (degreeCount Γ j : ℝ) / (Fintype.card V : ℝ)

/-- The average vertex degree $\sum_{j'} j' p_{j'}$ of `Γ`. -/
noncomputable def avgDegree : ℝ :=
  ∑ j ∈ Finset.range (Fintype.card V + 1), (j : ℝ) * degreeDist Γ j

/-- Nonnegativity of `degreeDist Γ j`. -/
theorem degreeDist_nonneg (j : ℕ) : 0 ≤ degreeDist Γ j := by unfold degreeDist; positivity

/-- Every vertex has degree `< Fintype.card V`, so `degreeDist Γ j = 0` for `j ≥ Fintype.card V`. -/
theorem degreeDist_eq_zero_of_gt {j : ℕ} (hj : Fintype.card V ≤ j) : degreeDist Γ j = 0 := by
  have hcount : degreeCount Γ j = 0 := by
    rw [degreeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun v _ hdeg ↦ absurd (hdeg ▸ Γ.degree_lt_card_verts v) (not_lt_of_ge hj)
  simp [degreeDist, hcount]

/-- The degree distribution sums to `1` whenever `V` is nonempty. -/
theorem sum_degreeDist_eq_one [Nonempty V] :
    ∑ j ∈ Finset.range (Fintype.card V + 1), degreeDist Γ j = 1 := by
  have hsum : ∑ j ∈ Finset.range (Fintype.card V + 1), degreeCount Γ j = Fintype.card V := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun v ↦ Γ.degree v)
      (s := Finset.univ) (t := Finset.range (Fintype.card V + 1)) fun v _ ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_lt (Γ.degree_lt_card_verts v))).symm
  simp_rw [degreeDist, ← Finset.sum_div]
  rw [← Nat.cast_sum, hsum]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Handshaking identity for `avgDegree`: $\sum_j j p_j = 2|E| / |V|$. -/
theorem avgDegree_eq_two_mul_card_edgeFinset_div :
    avgDegree Γ = 2 * (Γ.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  have hsum :
      ∑ j ∈ Finset.range (Fintype.card V + 1), j * degreeCount Γ j = ∑ v : V, Γ.degree v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v ↦ Γ.degree v)
      (s := (Finset.univ : Finset V)) (t := Finset.range (Fintype.card V + 1))
      (fun v _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_lt (Γ.degree_lt_card_verts v)))
      (fun v ↦ Γ.degree v)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2]
    simp [degreeCount, mul_comm]
  have hcast : (∑ j ∈ Finset.range (Fintype.card V + 1), (j : ℝ) * (degreeCount Γ j : ℝ)) =
      2 * (Γ.edgeFinset.card : ℝ) := by exact_mod_cast hsum.trans Γ.sum_degrees_eq_twice_card_edges
  simp_rw [avgDegree, degreeDist, mul_div_assoc', ← Finset.sum_div, hcast]

/-- The excess degree distribution $q_j = j p_j / \sum_{j'} j' p_{j'}$ (Section VI-A, eq. (51)). -/
noncomputable def excessDegreeDist (j : ℕ) : ℝ := ((j : ℝ) * degreeDist Γ j) / avgDegree Γ

/-- Nonnegativity of `excessDegreeDist Γ j`. -/
theorem excessDegreeDist_nonneg (j : ℕ) : 0 ≤ excessDegreeDist Γ j := by
  unfold excessDegreeDist
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg j) (degreeDist_nonneg Γ j))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg i) (degreeDist_nonneg Γ i))

private lemma dart_fst_degree_card (j : ℕ) :
    (Finset.univ.filter fun d : Γ.Dart ↦ Γ.degree d.toProd.1 = j).card = j * degreeCount Γ j := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun d : Γ.Dart ↦ d.toProd.1)
    (t := Finset.univ.filter fun v : V ↦ Γ.degree v = j)]
  · have hfib (v : V) (hv : Γ.degree v = j) :
        ((Finset.univ.filter fun d : Γ.Dart ↦ Γ.degree d.toProd.1 = j).filter
          fun d : Γ.Dart ↦ d.toProd.1 = v).card = j := by
      rw [Finset.filter_comm]
      have heq : (Finset.univ.filter fun d : Γ.Dart ↦ d.toProd.1 = v).filter
          (fun d : Γ.Dart ↦ Γ.degree d.toProd.1 = j) =
          Finset.univ.filter fun d : Γ.Dart ↦ d.toProd.1 = v := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro hfst; rw [hfst, hv]
      have hcard : (Finset.univ.filter fun d : Γ.Dart ↦ d.toProd.1 = v).card = Γ.degree v := by
        convert Γ.dart_fst_fiber_card_eq_degree v
      rw [heq, hcard, hv]
    rw [Finset.sum_congr rfl fun v hv ↦ hfib v (Finset.mem_filter.mp hv).2]
    simp [degreeCount, mul_comm]
  · intro d hd; simpa using hd

private lemma nonempty_verts_of_edgeFinset_nonempty (hE : Γ.edgeFinset.Nonempty) : Nonempty V := by
  obtain ⟨e, _⟩ := hE; exact ⟨e.out.1⟩

private lemma card_dart_pos_of_edgeFinset_nonempty (hE : Γ.edgeFinset.Nonempty) :
    (0 : ℝ) < (Fintype.card Γ.Dart : ℝ) := by
  rw [Γ.dart_card_eq_twice_card_edges]
  exact Nat.cast_pos.mpr (Nat.mul_pos zero_lt_two (Finset.card_pos.mpr hE))

/-- When `Γ.edgeFinset.Nonempty`, `excessDegreeDist Γ j` equals the dart-fraction of degree `j`. -/
theorem excessDegreeDist_eq_dart_count (hE : Γ.edgeFinset.Nonempty) (j : ℕ) :
    excessDegreeDist Γ j =
      ((Finset.univ.filter fun d : Γ.Dart ↦ Γ.degree d.toProd.1 = j).card : ℝ) /
        (2 * (Γ.edgeFinset.card : ℝ)) := by
  have : Nonempty V := nonempty_verts_of_edgeFinset_nonempty Γ hE
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hEne : (Γ.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
  rw [excessDegreeDist, degreeDist, avgDegree_eq_two_mul_card_edgeFinset_div, dart_fst_degree_card]
  push_cast; field_simp

/-- The excess degree distribution sums to `1` when `Γ.edgeFinset.Nonempty`. -/
theorem sum_excessDegreeDist_eq_one (hE : Γ.edgeFinset.Nonempty) :
    ∑ j ∈ Finset.range (Fintype.card V + 1), excessDegreeDist Γ j = 1 := by
  have : Nonempty V := nonempty_verts_of_edgeFinset_nonempty Γ hE
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hEpos : (0 : ℝ) < (Γ.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have havg : avgDegree Γ ≠ 0 := by rw [avgDegree_eq_two_mul_card_edgeFinset_div]; positivity
  simp_rw [excessDegreeDist, ← Finset.sum_div]
  exact div_self havg

/-- Newman's oriented-edge (dart) joint degree distribution $e_{ij}$ (Section VI-A, eq. (50)). -/
noncomputable def jointDegreeDist (i j : ℕ) : ℝ :=
  ((Finset.univ.filter fun d : Γ.Dart ↦
    Γ.degree d.toProd.1 = i ∧ Γ.degree d.toProd.2 = j).card : ℝ) / (Fintype.card Γ.Dart : ℝ)

/-- Nonnegativity of `jointDegreeDist Γ i j`. -/
theorem jointDegreeDist_nonneg (i j : ℕ) : 0 ≤ jointDegreeDist Γ i j := by
  unfold jointDegreeDist; positivity

/-- Symmetry `e_{ij} = e_{ji}` of `jointDegreeDist`. -/
theorem jointDegreeDist_symm (i j : ℕ) : jointDegreeDist Γ i j = jointDegreeDist Γ j i := by
  unfold jointDegreeDist; congr 2
  refine Finset.card_bij (fun d _ ↦ d.symm) (fun _ hd ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun d hd ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hd ⊢; exact ⟨hd.2, hd.1⟩
  · simpa using congrArg SimpleGraph.Dart.symm h
  · simp only [mem_filter, mem_univ, true_and] at hd
    exact ⟨d.symm, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hd.2, hd.1⟩,
      SimpleGraph.Dart.symm_symm d⟩

/-- The mean $\mu_q = \sum_j j q_j$ of the excess degree distribution. -/
noncomputable def excessDegreeMean : ℝ :=
  ∑ j ∈ Finset.range (Fintype.card V + 1), (j : ℝ) * excessDegreeDist Γ j

/-- The variance $\sigma_q^2 = \sum_j j^2 q_j - (\sum_j j q_j)^2$ (Section VI-A, line 869). -/
noncomputable def excessDegreeVar : ℝ :=
  (∑ j ∈ Finset.range (Fintype.card V + 1), (j : ℝ) ^ 2 * excessDegreeDist Γ j) -
    (excessDegreeMean Γ) ^ 2

private lemma empty_edge_stats (hE : ¬ Γ.edgeFinset.Nonempty) :
    Fintype.card Γ.Dart = 0 ∧ avgDegree Γ = 0 ∧ (∀ j, excessDegreeDist Γ j = 0) ∧
      excessDegreeMean Γ = 0 ∧ excessDegreeVar Γ = 0 := by
  rw [Finset.not_nonempty_iff_eq_empty] at hE
  have hD : Fintype.card Γ.Dart = 0 := by rw [Γ.dart_card_eq_twice_card_edges, hE]; simp
  have havg : avgDegree Γ = 0 := by rw [avgDegree_eq_two_mul_card_edgeFinset_div, hE]; simp
  have hq : ∀ j, excessDegreeDist Γ j = 0 := fun j ↦ by simp [excessDegreeDist, havg]
  exact ⟨hD, havg, hq, by simp [excessDegreeMean, hq],
    by simp [excessDegreeVar, excessDegreeMean, hq]⟩

/-- Marginal identity $\sum_j e_{ij} = q_i$. -/
theorem sum_jointDegreeDist_right (i : ℕ) :
    ∑ j ∈ Finset.range (Fintype.card V + 1), jointDegreeDist Γ i j = excessDegreeDist Γ i := by
  by_cases hE : Γ.edgeFinset.Nonempty
  · have hfib :
        ∑ j ∈ Finset.range (Fintype.card V + 1), (Finset.univ.filter fun d : Γ.Dart ↦
            Γ.degree d.toProd.1 = i ∧ Γ.degree d.toProd.2 = j).card =
          (Finset.univ.filter fun d : Γ.Dart ↦ Γ.degree d.toProd.1 = i).card := by
      have hrw (j : ℕ) : (Finset.univ.filter fun d : Γ.Dart ↦
          Γ.degree d.toProd.1 = i ∧ Γ.degree d.toProd.2 = j).card =
          ((Finset.univ.filter fun d : Γ.Dart ↦ Γ.degree d.toProd.1 = i).filter
            fun d : Γ.Dart ↦ Γ.degree d.toProd.2 = j).card := by
        congr 1; ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp_rw [hrw]
      exact (Finset.card_eq_sum_card_fiberwise (f := fun d : Γ.Dart ↦ Γ.degree d.toProd.2)
        (s := Finset.univ.filter fun d : Γ.Dart ↦ Γ.degree d.toProd.1 = i)
        (t := Finset.range (Fintype.card V + 1)) fun d _ ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_lt (Γ.degree_lt_card_verts d.toProd.2))).symm
    have hD2 : (2 * (Γ.edgeFinset.card : ℝ)) = (Fintype.card Γ.Dart : ℝ) := by
      exact_mod_cast Γ.dart_card_eq_twice_card_edges.symm
    rw [excessDegreeDist_eq_dart_count Γ hE, hD2]; simp_rw [jointDegreeDist, ← Finset.sum_div]
    rw [← Nat.cast_sum, hfib]
  · obtain ⟨hD, _, hq, _, _⟩ := empty_edge_stats Γ hE; simp [jointDegreeDist, hD, hq]

/-- The joint degree distribution sums to `1` when `Γ.edgeFinset.Nonempty`. -/
theorem sum_jointDegreeDist_eq_one (hE : Γ.edgeFinset.Nonempty) :
    ∑ i ∈ Finset.range (Fintype.card V + 1),
      ∑ j ∈ Finset.range (Fintype.card V + 1), jointDegreeDist Γ i j = 1 := by
  simp_rw [sum_jointDegreeDist_right]; exact sum_excessDegreeDist_eq_one Γ hE

/-- Bilinear degree product identity over oriented darts:
$\sum_{i,j} i j \, e_{ij} = \frac{1}{|D|} \sum_{d \in D} \deg(d_1)\deg(d_2)$. -/
theorem sum_mul_jointDegreeDist_eq_dart_prod :
    ∑ i ∈ Finset.range (Fintype.card V + 1),
      ∑ j ∈ Finset.range (Fintype.card V + 1), (i : ℝ) * (j : ℝ) * jointDegreeDist Γ i j =
      (∑ d : Γ.Dart, (Γ.degree d.toProd.1 : ℝ) * (Γ.degree d.toProd.2 : ℝ)) /
        (Fintype.card Γ.Dart : ℝ) := by
  let R := Finset.range (Fintype.card V + 1)
  have hmap : ∀ d ∈ (Finset.univ : Finset Γ.Dart),
      (Γ.degree d.toProd.1, Γ.degree d.toProd.2) ∈ R ×ˢ R := fun d _ ↦ Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (Γ.degree_lt_card_verts d.toProd.1)),
     Finset.mem_range.mpr (Nat.lt_succ_of_lt (Γ.degree_lt_card_verts d.toProd.2))⟩
  have hsum :
      ∑ i ∈ Finset.range (Fintype.card V + 1), ∑ j ∈ Finset.range (Fintype.card V + 1),
          (i : ℝ) * (j : ℝ) * ((Finset.univ.filter fun d : Γ.Dart ↦
            Γ.degree d.toProd.1 = i ∧ Γ.degree d.toProd.2 = j).card : ℝ) =
        ∑ d : Γ.Dart, (Γ.degree d.toProd.1 : ℝ) * (Γ.degree d.toProd.2 : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := R ×ˢ R) hmap
      (fun d : Γ.Dart ↦ (Γ.degree d.toProd.1 : ℝ) * (Γ.degree d.toProd.2 : ℝ)),
      Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr :
        ∑ d ∈ Finset.univ.filter (fun d : Γ.Dart ↦ (Γ.degree d.toProd.1, Γ.degree d.toProd.2) =
            (i, j)), (Γ.degree d.toProd.1 : ℝ) * (Γ.degree d.toProd.2 : ℝ) =
          ∑ _d ∈ Finset.univ.filter (fun d : Γ.Dart ↦
            Γ.degree d.toProd.1 = i ∧ Γ.degree d.toProd.2 = j), (i : ℝ) * (j : ℝ) := by
      refine Finset.sum_congr (by ext d; simp [Prod.ext_iff]) fun d hd ↦ ?_
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hd).2; rw [h1, h2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [jointDegreeDist, mul_div_assoc', ← Finset.sum_div, hsum]

private lemma sum_dart_fst_degree_div_eq (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (Fintype.card V + 1), f j * excessDegreeDist Γ j =
      (∑ d : Γ.Dart, f (Γ.degree d.toProd.1)) / (Fintype.card Γ.Dart : ℝ) := by
  by_cases hE : Γ.edgeFinset.Nonempty
  · have hmap : ∀ d ∈ (Finset.univ : Finset Γ.Dart),
        Γ.degree d.toProd.1 ∈ Finset.range (Fintype.card V + 1) :=
      fun d _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_lt (Γ.degree_lt_card_verts d.toProd.1))
    have hsum :
        ∑ j ∈ Finset.range (Fintype.card V + 1),
            f j * ((Finset.univ.filter fun d : Γ.Dart ↦ Γ.degree d.toProd.1 = j).card : ℝ) =
          ∑ d : Γ.Dart, f (Γ.degree d.toProd.1) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap (fun d : Γ.Dart ↦ f (Γ.degree d.toProd.1))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2],
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hD2 : (2 * (Γ.edgeFinset.card : ℝ)) = (Fintype.card Γ.Dart : ℝ) := by
      exact_mod_cast Γ.dart_card_eq_twice_card_edges.symm
    simp_rw [excessDegreeDist_eq_dart_count Γ hE, hD2, mul_div_assoc', ← Finset.sum_div, hsum]
  · obtain ⟨hD, _, hq, _, _⟩ := empty_edge_stats Γ hE; simp [hq, hD]

private lemma sum_dart_snd_eq_sum_dart_fst (f : ℕ → ℝ) :
    ∑ d : Γ.Dart, f (Γ.degree d.toProd.2) = ∑ d : Γ.Dart, f (Γ.degree d.toProd.1) :=
  Fintype.sum_bijective SimpleGraph.Dart.symm SimpleGraph.Dart.symm_involutive.bijective
    (fun d ↦ f (Γ.degree d.toProd.2)) (fun d ↦ f (Γ.degree d.toProd.1)) fun _ ↦ rfl

/-- Variance identity over oriented darts:
$\sigma_q^2 = \frac{1}{|D|} \sum_{d \in D} (\deg(d_1) - \mu_q)^2$ when `Γ.edgeFinset.Nonempty`. -/
theorem excessDegreeVar_eq_dart_variance (hE : Γ.edgeFinset.Nonempty) :
    excessDegreeVar Γ =
      (∑ d : Γ.Dart, ((Γ.degree d.toProd.1 : ℝ) - excessDegreeMean Γ) ^ 2) /
        (Fintype.card Γ.Dart : ℝ) := by
  have hDne : (Fintype.card Γ.Dart : ℝ) ≠ 0 := (card_dart_pos_of_edgeFinset_nonempty Γ hE).ne'
  have h1 : excessDegreeMean Γ =
      (∑ d : Γ.Dart, (Γ.degree d.toProd.1 : ℝ)) / (Fintype.card Γ.Dart : ℝ) :=
    sum_dart_fst_degree_div_eq Γ (fun j ↦ (j : ℝ))
  have h2 := sum_dart_fst_degree_div_eq Γ (fun j ↦ (j : ℝ) ^ 2)
  have hexp : ∑ d : Γ.Dart, ((Γ.degree d.toProd.1 : ℝ) - excessDegreeMean Γ) ^ 2 =
      (∑ d : Γ.Dart, (Γ.degree d.toProd.1 : ℝ) ^ 2) -
        2 * excessDegreeMean Γ * (∑ d : Γ.Dart, (Γ.degree d.toProd.1 : ℝ)) +
        (Fintype.card Γ.Dart : ℝ) * (excessDegreeMean Γ) ^ 2 := by
    have hterm (d : Γ.Dart) : ((Γ.degree d.toProd.1 : ℝ) - excessDegreeMean Γ) ^ 2 =
        (Γ.degree d.toProd.1 : ℝ) ^ 2 - 2 * excessDegreeMean Γ * (Γ.degree d.toProd.1 : ℝ) +
          (excessDegreeMean Γ) ^ 2 := by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [excessDegreeVar, h2, hexp, h1]; field_simp; ring

/-- Nonnegativity of `excessDegreeVar Γ`. -/
theorem excessDegreeVar_nonneg : 0 ≤ excessDegreeVar Γ := by
  by_cases hE : Γ.edgeFinset.Nonempty
  · rw [excessDegreeVar_eq_dart_variance Γ hE]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  · rw [(empty_edge_stats Γ hE).2.2.2.2]

/-- The assortativity coefficient $r = \frac{1}{\sigma_q^2} \sum_{i,j} i j (e_{ij} - q_i q_j)$
(Section VI-A, eq. (52)). -/
noncomputable def assortativityCoeff : ℝ :=
  (∑ i ∈ Finset.range (Fintype.card V + 1),
    ∑ j ∈ Finset.range (Fintype.card V + 1),
      (i : ℝ) * (j : ℝ) * (jointDegreeDist Γ i j - excessDegreeDist Γ i * excessDegreeDist Γ j)) /
    excessDegreeVar Γ

private lemma assortativity_num_eq_dart_cov :
    ∑ i ∈ Finset.range (Fintype.card V + 1),
      ∑ j ∈ Finset.range (Fintype.card V + 1),
        (i : ℝ) * (j : ℝ) *
          (jointDegreeDist Γ i j - excessDegreeDist Γ i * excessDegreeDist Γ j) =
      (∑ d : Γ.Dart, ((Γ.degree d.toProd.1 : ℝ) - excessDegreeMean Γ) *
          ((Γ.degree d.toProd.2 : ℝ) - excessDegreeMean Γ)) / (Fintype.card Γ.Dart : ℝ) := by
  have hsub (i j : ℕ) : (i : ℝ) * (j : ℝ) *
      (jointDegreeDist Γ i j - excessDegreeDist Γ i * excessDegreeDist Γ j) =
      (i : ℝ) * (j : ℝ) * jointDegreeDist Γ i j -
        ((i : ℝ) * excessDegreeDist Γ i) * ((j : ℝ) * excessDegreeDist Γ j) := by ring
  simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
  rw [← sq, show ∑ i ∈ Finset.range (Fintype.card V + 1), (i : ℝ) * excessDegreeDist Γ i =
    excessDegreeMean Γ from rfl, sum_mul_jointDegreeDist_eq_dart_prod]
  by_cases hE : Γ.edgeFinset.Nonempty
  · have hDne := (card_dart_pos_of_edgeFinset_nonempty Γ hE).ne'
    have h1 : excessDegreeMean Γ =
        (∑ d : Γ.Dart, (Γ.degree d.toProd.1 : ℝ)) / (Fintype.card Γ.Dart : ℝ) :=
      sum_dart_fst_degree_div_eq Γ (fun j ↦ (j : ℝ))
    have h2 := sum_dart_snd_eq_sum_dart_fst Γ (fun j ↦ (j : ℝ))
    have hexp :
        ∑ d : Γ.Dart, ((Γ.degree d.toProd.1 : ℝ) - excessDegreeMean Γ) *
            ((Γ.degree d.toProd.2 : ℝ) - excessDegreeMean Γ) =
          (∑ d : Γ.Dart, (Γ.degree d.toProd.1 : ℝ) * (Γ.degree d.toProd.2 : ℝ)) -
            excessDegreeMean Γ * (∑ d : Γ.Dart, (Γ.degree d.toProd.2 : ℝ)) -
            excessDegreeMean Γ * (∑ d : Γ.Dart, (Γ.degree d.toProd.1 : ℝ)) +
            (Fintype.card Γ.Dart : ℝ) * (excessDegreeMean Γ) ^ 2 := by
      have hterm (d : Γ.Dart) : ((Γ.degree d.toProd.1 : ℝ) - excessDegreeMean Γ) *
          ((Γ.degree d.toProd.2 : ℝ) - excessDegreeMean Γ) =
          (Γ.degree d.toProd.1 : ℝ) * (Γ.degree d.toProd.2 : ℝ) -
            excessDegreeMean Γ * (Γ.degree d.toProd.2 : ℝ) -
            excessDegreeMean Γ * (Γ.degree d.toProd.1 : ℝ) + (excessDegreeMean Γ) ^ 2 := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, h2, h1]; field_simp; ring
  · obtain ⟨hD, _, _, hmean, _⟩ := empty_edge_stats Γ hE; simp [hD, hmean]

/-- Range bound (Section VI-A, line 871): for every finite simple graph `Γ`,
`-1 ≤ assortativityCoeff Γ ∧ assortativityCoeff Γ ≤ 1`. -/
theorem assortativityCoeff_mem_Icc : assortativityCoeff Γ ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hvar : excessDegreeVar Γ = 0
  · simp [assortativityCoeff, hvar]
  · have hvarpos : 0 < excessDegreeVar Γ := lt_of_le_of_ne (excessDegreeVar_nonneg Γ) (Ne.symm hvar)
    have hE : Γ.edgeFinset.Nonempty := by
      by_contra hne; exact hvar (empty_edge_stats Γ hne).2.2.2.2
    have hDpos := card_dart_pos_of_edgeFinset_nonempty Γ hE
    let A (d : Γ.Dart) : ℝ := (Γ.degree d.toProd.1 : ℝ) - excessDegreeMean Γ
    let B (d : Γ.Dart) : ℝ := (Γ.degree d.toProd.2 : ℝ) - excessDegreeMean Γ
    have hA : ∑ d : Γ.Dart, A d ^ 2 = (Fintype.card Γ.Dart : ℝ) * excessDegreeVar Γ := by
      rw [excessDegreeVar_eq_dart_variance Γ hE, mul_div_cancel₀ _ hDpos.ne']
    have hB : ∑ d : Γ.Dart, B d ^ 2 = (Fintype.card Γ.Dart : ℝ) * excessDegreeVar Γ :=
      (sum_dart_snd_eq_sum_dart_fst Γ (fun n ↦ ((n : ℝ) - excessDegreeMean Γ) ^ 2)).trans hA
    have hpos : 0 ≤ ∑ d : Γ.Dart, (A d + B d) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hneg : 0 ≤ ∑ d : Γ.Dart, (A d - B d) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp_pos : ∑ d : Γ.Dart, (A d + B d) ^ 2 =
        2 * (Fintype.card Γ.Dart : ℝ) * excessDegreeVar Γ + 2 * ∑ d : Γ.Dart, A d * B d := by
      simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; rw [hA, hB]; ring
    have hexp_neg : ∑ d : Γ.Dart, (A d - B d) ^ 2 =
        2 * (Fintype.card Γ.Dart : ℝ) * excessDegreeVar Γ - 2 * ∑ d : Γ.Dart, A d * B d := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hA, hB]; ring
    have hcoeff : assortativityCoeff Γ =
        (∑ d : Γ.Dart, A d * B d) / ((Fintype.card Γ.Dart : ℝ) * excessDegreeVar Γ) := by
      rw [assortativityCoeff, assortativity_num_eq_dart_cov, div_div]
    rw [Set.mem_Icc, hcoeff, le_div_iff₀ (mul_pos hDpos hvarpos),
      div_le_iff₀ (mul_pos hDpos hvarpos)]
    constructor <;> linarith

/-- Inherent disassortativity of unbalanced biregular bipartite graphs (Section VI-B, lines
896–897): if `Γ` is bipartite with parts `A, B`, has at least one edge, every non-isolated
vertex in `A` has degree `d₁`, every non-isolated vertex in `B` has degree `d₂`, and `d₁ ≠ d₂`,
then `0 < excessDegreeVar Γ` and `assortativityCoeff Γ = -1`. -/
theorem assortativityCoeff_biregular_bipartite_eq_neg_one
    {A B : Set V} (hbip : Γ.IsBipartiteWith A B) (hE : Γ.edgeFinset.Nonempty) {d₁ d₂ : ℕ}
    (hA : ∀ v ∈ A, 0 < Γ.degree v → Γ.degree v = d₁)
    (hB : ∀ v ∈ B, 0 < Γ.degree v → Γ.degree v = d₂) (hne : d₁ ≠ d₂) :
    0 < excessDegreeVar Γ ∧ assortativityCoeff Γ = -1 := by
  have hDpos := card_dart_pos_of_edgeFinset_nonempty Γ hE
  have hdeg_pair : ∀ d : Γ.Dart,
      (Γ.degree d.toProd.1 = d₁ ∧ Γ.degree d.toProd.2 = d₂) ∨
        (Γ.degree d.toProd.1 = d₂ ∧ Γ.degree d.toProd.2 = d₁) := fun d ↦
    (hbip.mem_of_adj d.adj).elim
      (fun ⟨ha, hb⟩ ↦ Or.inl ⟨hA _ ha d.adj.degree_pos_left, hB _ hb d.adj.degree_pos_right⟩)
      (fun ⟨hb, ha⟩ ↦ Or.inr ⟨hB _ hb d.adj.degree_pos_left, hA _ ha d.adj.degree_pos_right⟩)
  have hmean : excessDegreeMean Γ = ((d₁ : ℝ) + (d₂ : ℝ)) / 2 := by
    have h1 := sum_dart_fst_degree_div_eq Γ (fun j ↦ (j : ℝ))
    have h2 := sum_dart_snd_eq_sum_dart_fst Γ (fun j ↦ (j : ℝ))
    have htot : 2 * ∑ d : Γ.Dart, (Γ.degree d.toProd.1 : ℝ) =
        (Fintype.card Γ.Dart : ℝ) * ((d₁ : ℝ) + (d₂ : ℝ)) := by
      rw [two_mul]; nth_rw 2 [← h2]; rw [← Finset.sum_add_distrib]
      calc
        ∑ d : Γ.Dart, ((Γ.degree d.toProd.1 : ℝ) + (Γ.degree d.toProd.2 : ℝ))
            = ∑ _d : Γ.Dart, ((d₁ : ℝ) + (d₂ : ℝ)) := Finset.sum_congr rfl fun d _ ↦ by
              rcases hdeg_pair d with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; (rw [ha, hb, add_comm])]
        _ = (Fintype.card Γ.Dart : ℝ) * ((d₁ : ℝ) + (d₂ : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show excessDegreeMean Γ = _ from h1, div_eq_iff hDpos.ne']; linarith
  have hsq (d : Γ.Dart) :
      ((Γ.degree d.toProd.1 : ℝ) - excessDegreeMean Γ) ^ 2 = (((d₁ : ℝ) - (d₂ : ℝ)) / 2) ^ 2 := by
    rw [hmean]; rcases hdeg_pair d with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> ring
  have hprod (d : Γ.Dart) : ((Γ.degree d.toProd.1 : ℝ) - excessDegreeMean Γ) *
      ((Γ.degree d.toProd.2 : ℝ) - excessDegreeMean Γ) = -((((d₁ : ℝ) - (d₂ : ℝ)) / 2) ^ 2) := by
    rw [hmean]; rcases hdeg_pair d with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  have hvar : excessDegreeVar Γ = (((d₁ : ℝ) - (d₂ : ℝ)) / 2) ^ 2 := by
    rw [excessDegreeVar_eq_dart_variance Γ hE]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hDpos.ne'
  have hvarpos : 0 < excessDegreeVar Γ := hvar ▸ sq_pos_of_ne_zero fun h0 ↦
    hne (Nat.cast_injective (by linarith : (d₁ : ℝ) = (d₂ : ℝ)))
  refine ⟨hvarpos, ?_⟩
  rw [assortativityCoeff, assortativity_num_eq_dart_cov]
  simp_rw [hprod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hDpos.ne', ← hvar, neg_div, div_self hvarpos.ne']

end NetworkAssortativity

/-! ### 3. Concrete BGM Bipartite Witnesses (`r < 0`, `r = 0`, `r > 0`) -/

/-- All-ones `k × m` binary matrix over `ZMod 2`. -/
def allOnesMatrix (k m : ℕ) : Matrix (Fin k) (Fin m) (ZMod 2) := Matrix.of fun _ _ ↦ 1

/-- Complete bipartite BGM codes with `k ≠ m` are strictly disassortative (`r = -1 < 0`). -/
theorem assortativityCoeff_completeBipartite_bgm {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hne : k ≠ m) :
    0 < excessDegreeVar (bgmBipartiteGraph (allOnesMatrix k m)) ∧
      assortativityCoeff (bgmBipartiteGraph (allOnesMatrix k m)) = -1 := by
  let G := allOnesMatrix k m
  have hE : (bgmBipartiteGraph G).edgeFinset.Nonempty := ⟨s(.inl ⟨0, hk⟩, .inr ⟨0, hm⟩), by
    rw [mem_edgeFinset, mem_edgeSet, bgmBipartiteGraph_adj_inl_inr]; simp [G, allOnesMatrix]⟩
  refine assortativityCoeff_biregular_bipartite_eq_neg_one (bgmBipartiteGraph G)
    (bgmBipartiteGraph_isBipartiteWith G) hE (d₁ := m) (d₂ := k) ?_ ?_ hne.symm
  · rintro _ ⟨i, rfl⟩ _
    rw [bgmBipartiteGraph_degree_inl]
    have hfilt : (Finset.univ.filter fun j : Fin m ↦ G i j ≠ 0) = Finset.univ := by
      ext j; simp [G, allOnesMatrix]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · rintro _ ⟨j, rfl⟩ _
    rw [bgmBipartiteGraph_degree_inr]
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ G i j ≠ 0) = Finset.univ := by
      ext i; simp [G, allOnesMatrix]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]

private lemma bgm_assortativity_eval {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (S : Finset (Fin k × Fin m))
    (hS : Finset.univ.filter (fun p : Fin k × Fin m ↦ G p.1 p.2 ≠ 0) = S)
    (hS_ne : S.Nonempty) (μ σ2 cov : ℝ)
    (hμ : (∑ p ∈ S, (((bgmBipartiteGraph G).degree (.inl p.1) : ℝ) +
        ((bgmBipartiteGraph G).degree (.inr p.2) : ℝ))) / (2 * (S.card : ℝ)) = μ)
    (hσ2 : (∑ p ∈ S, ((((bgmBipartiteGraph G).degree (.inl p.1) : ℝ) - μ) ^ 2 +
        (((bgmBipartiteGraph G).degree (.inr p.2) : ℝ) - μ) ^ 2)) / (2 * (S.card : ℝ)) = σ2)
    (hcov : (∑ p ∈ S, ((((bgmBipartiteGraph G).degree (.inl p.1) : ℝ) - μ) *
        (((bgmBipartiteGraph G).degree (.inr p.2) : ℝ) - μ) +
        (((bgmBipartiteGraph G).degree (.inr p.2) : ℝ) - μ) *
        (((bgmBipartiteGraph G).degree (.inl p.1) : ℝ) - μ))) / (2 * (S.card : ℝ)) = cov) :
    excessDegreeVar (bgmBipartiteGraph G) = σ2 ∧
      assortativityCoeff (bgmBipartiteGraph G) = cov / σ2 := by
  let Γ := bgmBipartiteGraph G
  have hedge : Γ.edgeFinset.card = S.card := by rw [bgmBipartiteGraph_card_edgeFinset, hS]
  have hE : Γ.edgeFinset.Nonempty := Finset.card_pos.mp (hedge ▸ Finset.card_pos.mpr hS_ne)
  have hD : (Fintype.card Γ.Dart : ℝ) = 2 * (S.card : ℝ) := by
    rw [Γ.dart_card_eq_twice_card_edges, hedge]; push_cast; rfl
  have hmean : excessDegreeMean Γ = μ := by
    rw [excessDegreeMean,
      show ∑ j ∈ Finset.range (Fintype.card (Fin k ⊕ Fin m) + 1), (j : ℝ) * excessDegreeDist Γ j =
        (∑ d : Γ.Dart, (Γ.degree d.toProd.1 : ℝ)) / (Fintype.card Γ.Dart : ℝ) from
          sum_dart_fst_degree_div_eq Γ (fun j ↦ (j : ℝ)),
      sum_bgmBipartiteGraph_dart G (fun u _ ↦ (Γ.degree u : ℝ)), hS, hD, hμ]
  have hvar : excessDegreeVar Γ = σ2 := by
    rw [excessDegreeVar_eq_dart_variance Γ hE,
      sum_bgmBipartiteGraph_dart G (fun u _ ↦ ((Γ.degree u : ℝ) - excessDegreeMean Γ) ^ 2),
      hS, hD, hmean, hσ2]
  have hnum : (∑ d : Γ.Dart, ((Γ.degree d.toProd.1 : ℝ) - excessDegreeMean Γ) *
        ((Γ.degree d.toProd.2 : ℝ) - excessDegreeMean Γ)) / (Fintype.card Γ.Dart : ℝ) = cov := by
    rw [sum_bgmBipartiteGraph_dart G (fun u v ↦
      ((Γ.degree u : ℝ) - excessDegreeMean Γ) * ((Γ.degree v : ℝ) - excessDegreeMean Γ)),
      hS, hD, hmean, hcov]
  refine ⟨hvar, ?_⟩
  rw [assortativityCoeff, assortativity_num_eq_dart_cov, hnum, hvar]

/-- Square `2 × 2` generator matrix realizing `P_4` with `r = -1/2 < 0` (no isolated nodes). -/
def p4BgmMatrix : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 0 ∨ j = 0 then 1 else 0

/-- The `2 × 2` BGM bipartite graph of `p4BgmMatrix` is disassortative (`r = -1/2 < 0`). -/
theorem assortativityCoeff_p4BgmMatrix_lt_zero :
    assortativityCoeff (bgmBipartiteGraph p4BgmMatrix) = -1 / 2 ∧
      assortativityCoeff (bgmBipartiteGraph p4BgmMatrix) < 0 := by
  have hd : (bgmBipartiteGraph p4BgmMatrix).degree (.inl 0) = 2 ∧
      (bgmBipartiteGraph p4BgmMatrix).degree (.inl 1) = 1 ∧
      (bgmBipartiteGraph p4BgmMatrix).degree (.inr 0) = 2 ∧
      (bgmBipartiteGraph p4BgmMatrix).degree (.inr 1) = 1 := by
    simp only [bgmBipartiteGraph_degree_inl, bgmBipartiteGraph_degree_inr]; decide
  have heval := bgm_assortativity_eval p4BgmMatrix {(0, 0), (0, 1), (1, 0)} (by decide)
    ⟨(0, 0), by simp⟩ (5 / 3) (2 / 9) (-1 / 9)
    (by simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]; norm_num)
    (by simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]; norm_num)
    (by simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]; norm_num)
  have hr : assortativityCoeff (bgmBipartiteGraph p4BgmMatrix) = -1 / 2 := by
    rw [heval.2]; norm_num
  exact ⟨hr, by linarith⟩

/-- Square `3 × 3` generator matrix (disjoint union of `K_{1,1}` and `P_4`) realizing a
non-degenerate neutral (`r = 0`, `σ_q^2 > 0`) bipartite graph. -/
def neutralBgmMatrix : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ (j = 1 ∨ j = 2)) then 1 else 0

/-- `bgmBipartiteGraph neutralBgmMatrix` has positive excess-degree variance and `r = 0`. -/
theorem assortativityCoeff_neutralBgmMatrix_eq_zero :
    0 < excessDegreeVar (bgmBipartiteGraph neutralBgmMatrix) ∧
      assortativityCoeff (bgmBipartiteGraph neutralBgmMatrix) = 0 := by
  have hd : (bgmBipartiteGraph neutralBgmMatrix).degree (.inl 0) = 1 ∧
      (bgmBipartiteGraph neutralBgmMatrix).degree (.inl 1) = 1 ∧
      (bgmBipartiteGraph neutralBgmMatrix).degree (.inl 2) = 2 ∧
      (bgmBipartiteGraph neutralBgmMatrix).degree (.inr 0) = 1 ∧
      (bgmBipartiteGraph neutralBgmMatrix).degree (.inr 1) = 2 ∧
      (bgmBipartiteGraph neutralBgmMatrix).degree (.inr 2) = 1 := by
    simp only [bgmBipartiteGraph_degree_inl, bgmBipartiteGraph_degree_inr]; decide
  have heval := bgm_assortativity_eval neutralBgmMatrix {(0, 0), (1, 1), (2, 1), (2, 2)}
    (by decide) ⟨(0, 0), by simp⟩ (3 / 2) (1 / 4) 0
    (by simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]; norm_num)
    (by simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]; norm_num)
    (by simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]; norm_num)
  exact ⟨by rw [heval.1]; norm_num, by rw [heval.2]; norm_num⟩

/-- Square `3 × 3` generator matrix (`K_{1,1} ⊔ K_{2,2}`) realizing an assortative (`r = 1`)
bipartite graph. -/
def assortativeBgmMatrix : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i ≠ 0 ∧ j ≠ 0) then 1 else 0

/-- `bgmBipartiteGraph assortativeBgmMatrix` is strictly assortative (`r = 1 > 0`). -/
theorem assortativityCoeff_assortativeBgmMatrix_eq_one :
    0 < excessDegreeVar (bgmBipartiteGraph assortativeBgmMatrix) ∧
      assortativityCoeff (bgmBipartiteGraph assortativeBgmMatrix) = 1 := by
  have hd : (bgmBipartiteGraph assortativeBgmMatrix).degree (.inl 0) = 1 ∧
      (bgmBipartiteGraph assortativeBgmMatrix).degree (.inl 1) = 2 ∧
      (bgmBipartiteGraph assortativeBgmMatrix).degree (.inl 2) = 2 ∧
      (bgmBipartiteGraph assortativeBgmMatrix).degree (.inr 0) = 1 ∧
      (bgmBipartiteGraph assortativeBgmMatrix).degree (.inr 1) = 2 ∧
      (bgmBipartiteGraph assortativeBgmMatrix).degree (.inr 2) = 2 := by
    simp only [bgmBipartiteGraph_degree_inl, bgmBipartiteGraph_degree_inr]; decide
  have heval := bgm_assortativity_eval assortativeBgmMatrix
    {(0, 0), (1, 1), (1, 2), (2, 1), (2, 2)} (by decide)
    ⟨(0, 0), by simp⟩ (9 / 5) (4 / 25) (4 / 25)
    (by simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]; norm_num)
    (by simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]; norm_num)
    (by simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]; norm_num)
  exact ⟨by rw [heval.1]; norm_num, by rw [heval.2]; norm_num⟩

/-! ### 4. Bipartite Graph Configuration Model Kernel & Errata Counterexample -/

/-- Unnormalized edge-connection weight $|(k_v - \bar{k}_v) - (k_c - \bar{k}_c)|^a$ from the
bipartite graph configuration model (Section VI-B, eq. (53)). -/
noncomputable def configModelWeight (avgKv avgKc a : ℝ) (kv kc : ℕ) : ℝ :=
  |((kv : ℝ) - avgKv) - ((kc : ℝ) - avgKc)| ^ a

/-- Normalized configuration-model probability $P(k_v, k_c, a) = w(k_v, k_c, a) / Z$
for target assortativity $r^* < 0$ (Section VI-B, eq. (53)). -/
noncomputable def configModelProb (avgKv avgKc Z a : ℝ) (kv kc : ℕ) : ℝ :=
  configModelWeight avgKv avgKc a kv kc / Z

/-- Complementary kernel $1 - P(k_v, k_c, a)$ used in Algorithm 1 (line 946) when $r^* > 0$. -/
noncomputable def configModelPosKernel (avgKv avgKc Z a : ℝ) (kv kc : ℕ) : ℝ :=
  1 - configModelProb avgKv avgKc Z a kv kc

/-- Nonnegativity of `configModelWeight`. -/
theorem configModelWeight_nonneg (avgKv avgKc a : ℝ) (kv kc : ℕ) :
    0 ≤ configModelWeight avgKv avgKc a kv kc := Real.rpow_nonneg (abs_nonneg _) a

/-- Nonnegativity of `configModelProb` when `0 ≤ Z`. -/
theorem configModelProb_nonneg {avgKv avgKc Z a : ℝ} (hZ : 0 ≤ Z) (kv kc : ℕ) :
    0 ≤ configModelProb avgKv avgKc Z a kv kc :=
  div_nonneg (configModelWeight_nonneg avgKv avgKc a kv kc) hZ

/-- Each entry of `configModelProb` is at most `1` when `Z > 0` equals the total weight. -/
theorem configModelProb_le_one {ι : Type*} (S : Finset ι) (kv kc : ι → ℕ)
    {avgKv avgKc Z a : ℝ} (hZpos : 0 < Z)
    (hZ : Z = ∑ x ∈ S, configModelWeight avgKv avgKc a (kv x) (kc x))
    {x : ι} (hx : x ∈ S) : configModelProb avgKv avgKc Z a (kv x) (kc x) ≤ 1 := by
  rw [configModelProb, div_le_one hZpos, hZ]
  exact Finset.single_le_sum (fun y _ ↦ configModelWeight_nonneg avgKv avgKc a (kv y) (kc y)) hx

/-- The configuration-model probabilities normalize to `1` when `Z > 0` equals the total weight. -/
theorem sum_configModelProb_eq_one {ι : Type*} (S : Finset ι) (kv kc : ι → ℕ)
    {avgKv avgKc Z a : ℝ} (hZpos : 0 < Z)
    (hZ : Z = ∑ x ∈ S, configModelWeight avgKv avgKc a (kv x) (kc x)) :
    ∑ x ∈ S, configModelProb avgKv avgKc Z a (kv x) (kc x) = 1 := by
  simp_rw [configModelProb, ← Finset.sum_div, ← hZ]; exact div_self hZpos.ne'

/-- Every value of `configModelPosKernel` on `S` lies in `[0, 1]` when `Z > 0` is total weight. -/
theorem configModelPosKernel_mem_Icc {ι : Type*} (S : Finset ι) (kv kc : ι → ℕ)
    {avgKv avgKc Z a : ℝ} (hZpos : 0 < Z)
    (hZ : Z = ∑ x ∈ S, configModelWeight avgKv avgKc a (kv x) (kc x))
    {x : ι} (hx : x ∈ S) :
    configModelPosKernel avgKv avgKc Z a (kv x) (kc x) ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := configModelProb_nonneg hZpos.le (avgKv := avgKv) (avgKc := avgKc) (a := a)
    (kv x) (kc x)
  have h1 := configModelProb_le_one S kv kc hZpos hZ hx
  rw [Set.mem_Icc, configModelPosKernel]; constructor <;> linarith

/-- The 3-vertex path graph `P_3` on `Fin 3` with edges `{0, 1}` and `{1, 2}`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidable adjacency instance for `path3Graph`. -/
instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj :=
  inferInstanceAs (DecidableRel fun u v : Fin 3 ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))

/-- The `1 × 2` all-ones BGM bipartite graph is isomorphic to `path3Graph`. -/
def bgmBipartiteGraphOneTwoIsoPath3 :
    bgmBipartiteGraph (allOnesMatrix 1 2) ≃g path3Graph where
  toFun | .inl 0 => 1 | .inr 0 => 0 | .inr 1 => 2
  invFun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1
  left_inv x := by
    rcases x with i | j
    · fin_cases i; rfl
    · fin_cases j <;> rfl
  right_inv y := by fin_cases y <;> rfl
  map_rel_iff' {u v} := by
    rcases u with i | j <;> rcases v with i' | j'
    · fin_cases i; fin_cases i'; simp [path3Graph]
    · fin_cases i; fin_cases j' <;> simp [allOnesMatrix, path3Graph]
    · fin_cases j <;> fin_cases i' <;> simp [allOnesMatrix, path3Graph]
    · fin_cases j <;> fin_cases j' <;> simp [path3Graph]

/-- Undirected edge-count joint degree distribution $e_{ij}^{\mathrm{naive}} = M_{ij}/M$,
normalizing undirected edges with endpoint degrees `i, j` by `|E|` instead of `2|E|`. -/
noncomputable def naiveUndirectedJointDist {V : Type*} (Γ : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel Γ.Adj] (i j : ℕ) : ℝ :=
  ((Γ.edgeFinset.filter fun e ↦
    ∃ u v : V, e = s(u, v) ∧ Γ.degree u = i ∧ Γ.degree v = j).card : ℝ) /
    (Γ.edgeFinset.card : ℝ)

/-- Naive assortativity coefficient using `naiveUndirectedJointDist`. -/
noncomputable def naiveUndirectedAssortativity {V : Type*} (Γ : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel Γ.Adj] : ℝ :=
  (∑ i ∈ Finset.range (Fintype.card V + 1), ∑ j ∈ Finset.range (Fintype.card V + 1),
    (i : ℝ) * (j : ℝ) *
      (naiveUndirectedJointDist Γ i j - excessDegreeDist Γ i * excessDegreeDist Γ j)) /
    excessDegreeVar Γ

/-- Source discrepancy counterexample (Section VI-A, eq. (50) vs. line 871): on `path3Graph`,
`naiveUndirectedJointDist` sums to `2 ≠ 1` and `naiveUndirectedAssortativity` evaluates to
`7 > 1`, whereas Newman's dart-based `assortativityCoeff path3Graph = -1 ∈ [-1, 1]`. -/
theorem naiveUndirectedAssortativity_path3_gt_one :
    (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, naiveUndirectedJointDist path3Graph i j = 2) ∧
      naiveUndirectedAssortativity path3Graph = 7 ∧
      1 < naiveUndirectedAssortativity path3Graph ∧
      assortativityCoeff path3Graph = -1 := by
  have hdeg_fn : ∀ v : Fin 3, path3Graph.degree v = if v = 1 then 2 else 1 := by decide
  have hedge : path3Graph.edgeFinset.card = 2 := by decide
  have hE : path3Graph.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hbip : path3Graph.IsBipartiteWith ({1} : Set (Fin 3)) ({0, 2} : Set (Fin 3)) := by
    refine ⟨Set.disjoint_left.mpr fun v hv ↦ by simp_all, fun u v huv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [path3Graph] at huv ⊢
  have hassort : assortativityCoeff path3Graph = -1 := by
    refine (assortativityCoeff_biregular_bipartite_eq_neg_one path3Graph hbip hE
      (d₁ := 2) (d₂ := 1) ?_ ?_ (by decide)).2
    · intro v hv _; simp only [Set.mem_singleton_iff] at hv; rw [hv, hdeg_fn 1]; decide
    · intro v hv _; rcases hv with rfl | rfl <;> rw [hdeg_fn] <;> decide
  have he_set : path3Graph.edgeFinset = {s(0, 1), s(1, 2)} := by decide
  have hnaive_mem (e : Sym2 (Fin 3)) (he : e ∈ path3Graph.edgeFinset) (i j : ℕ) :
      (∃ u v : Fin 3, e = s(u, v) ∧ path3Graph.degree u = i ∧ path3Graph.degree v = j) ↔
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
    rw [he_set] at he; simp only [mem_insert, mem_singleton] at he
    constructor
    · rintro ⟨u, v, huv, hu, hv⟩; rw [hdeg_fn] at hu hv
      rcases he with rfl | rfl <;> fin_cases u <;> fin_cases v <;>
        first | (exfalso; revert huv; decide) | (norm_num at hu hv; tauto)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases he with rfl | rfl
      · exact ⟨0, 1, rfl, by decide, by decide⟩
      · exact ⟨2, 1, Sym2.eq_swap, by decide, by decide⟩
      · exact ⟨1, 0, Sym2.eq_swap, by decide, by decide⟩
      · exact ⟨1, 2, rfl, by decide, by decide⟩
  have hnaive_dist (i j : ℕ) :
      naiveUndirectedJointDist path3Graph i j =
        if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 : ℝ) else 0 := by
    have hf_card : ∀ {dp : DecidablePred fun e : Sym2 (Fin 3) ↦
        ∃ u v : Fin 3, e = s(u, v) ∧ path3Graph.degree u = i ∧ path3Graph.degree v = j},
        (@Finset.filter _ _ dp path3Graph.edgeFinset).card =
          if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2 else 0 := by
      intro dp
      by_cases h : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      · simp only [h, ↓reduceIte]; rw [← hedge]; congr 1
        exact Finset.filter_eq_self.mpr fun e he ↦ (hnaive_mem e he i j).mpr h
      · simp only [h, ↓reduceIte]; rw [← Finset.card_empty (α := Sym2 (Fin 3))]; congr 1
        exact Finset.filter_eq_empty_iff.mpr fun e he ↦ mt (hnaive_mem e he i j).mp h
    rw [naiveUndirectedJointDist, hf_card, hedge]
    split_ifs <;> norm_num
  have hsum_naive :
      ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, naiveUndirectedJointDist path3Graph i j = 2 := by
    simp_rw [hnaive_dist]; norm_num [Finset.sum_range_succ]
  have hq : excessDegreeDist path3Graph 0 = 0 ∧ excessDegreeDist path3Graph 1 = 1 / 2 ∧
      excessDegreeDist path3Graph 2 = 1 / 2 ∧ excessDegreeDist path3Graph 3 = 0 := by
    simp_rw [excessDegreeDist_eq_dart_count path3Graph hE, hedge]
    have hc : (Finset.univ.filter fun d : path3Graph.Dart ↦ path3Graph.degree d.toProd.1 = 0).card =
        0 ∧ (Finset.univ.filter fun d : path3Graph.Dart ↦ path3Graph.degree d.toProd.1 = 1).card =
        2 ∧ (Finset.univ.filter fun d : path3Graph.Dart ↦ path3Graph.degree d.toProd.1 = 2).card =
        2 ∧ (Finset.univ.filter fun d : path3Graph.Dart ↦ path3Graph.degree d.toProd.1 = 3).card =
        0 := by decide
    simp [hc]
  have hmean : excessDegreeMean path3Graph = 3 / 2 := by
    rw [excessDegreeMean, show Fintype.card (Fin 3) + 1 = 4 by decide]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]; norm_num
  have hvar : excessDegreeVar path3Graph = 1 / 4 := by
    rw [excessDegreeVar, show Fintype.card (Fin 3) + 1 = 4 by decide]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, hmean]; norm_num
  have hnaive_r : naiveUndirectedAssortativity path3Graph = 7 := by
    rw [naiveUndirectedAssortativity, show Fintype.card (Fin 3) + 1 = 4 by decide]
    simp_rw [hnaive_dist, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, hvar]; norm_num
  exact ⟨hsum_naive, hnaive_r, by linarith, hassort⟩

end Papers.arxiv_2504_13731
