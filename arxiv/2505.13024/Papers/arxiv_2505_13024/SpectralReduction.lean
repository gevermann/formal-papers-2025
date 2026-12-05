module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Emilio Allem, Carlos Hoppen, João
   Lazzarin, Lucas Siviero Sibemberg, Fernando Colman Tura, "The minimum number of distinct
   eigenvalues of a threshold graph is at most $4$", arXiv:2505.13024,
   https://arxiv.org/abs/2505.13024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition

import PaperLib.LinearAlgebra.Matrix.EquitablePartition

/-!
# Spectral Reduction of Uniform Weighted Threshold Graphs

This module formalizes Sections 3 and 4 of Allem, Hoppen, Lazzarin, Sibemberg, and Tura,
*The minimum number of distinct eigenvalues of a threshold graph is at most 4*
(`arXiv:2505.13024`): weighted simple graph matrices (`SimpleGraph.weightedMatrix`), uniform and
unit-bag weighted threshold matrices (`SimpleGraph.uniformThresholdMatrix`,
`SimpleGraph.unitThresholdMatrix`, `SimpleGraph.thresholdBagUnitIso`), bag-size spectral reduction
(`SimpleGraph.reducedThresholdGraph`, `SimpleGraph.reducedThresholdMatrix`), the mod-`4`
four-eigenvalue specialization (`SimpleGraph.fourEigenVertexWeight`,
`SimpleGraph.fourEigenIntraWeight`, `SimpleGraph.fourEigenUnitWeight`), single-step leaf-relocation
reduction (`SimpleGraph.stepUnitVertexWeight`, `SimpleGraph.stepUnitInterWeight`), and an explicit
`9`-vertex `0² 1³ 0² 1²` non-vacuity benchmark.

## Main declarations

* `SimpleGraph.weightedMatrix`, `SimpleGraph.isSymm_weightedMatrix`,
  `SimpleGraph.weightedMatrix_mem_symmPattern_iff`,
  `SimpleGraph.exists_weightedMatrix_eq_of_mem_symmPattern`
* `SimpleGraph.uniformThresholdEdgeWeight`, `SimpleGraph.uniformThresholdMatrix`,
  `SimpleGraph.uniformThresholdMatrix_eq_weightedMatrix`,
  `SimpleGraph.isSymm_uniformThresholdMatrix`,
  `SimpleGraph.uniformThresholdMatrix_mem_symmPattern_iff`, `SimpleGraph.unitThresholdMatrix`,
  `SimpleGraph.isSymm_unitThresholdMatrix`, `SimpleGraph.unitThresholdMatrix_mem_symmPattern_iff`,
  `SimpleGraph.thresholdBagUnitIso`, `SimpleGraph.reindex_uniformThresholdMatrix_one`,
  `SimpleGraph.reindex_symm_unitThresholdMatrix`, `SimpleGraph.charpoly_uniformThresholdMatrix_one`,
  `SimpleGraph.roots_charpoly_uniformThresholdMatrix_one`,
  `SimpleGraph.spectrum_uniformThresholdMatrix_one`,
  `SimpleGraph.uniformThresholdMatrix_one_mem_symmPattern_iff`
* `SimpleGraph.reducedVertexWeight`, `SimpleGraph.reducedInterWeight`,
  `SimpleGraph.isolatedVertexWeight`, `SimpleGraph.reducedThresholdGraph`,
  `SimpleGraph.reducedThresholdMatrix`,
  `SimpleGraph.charpoly_uniformThresholdMatrix_eq_reducedThresholdMatrix`,
  `SimpleGraph.roots_charpoly_uniformThresholdMatrix_eq_reducedThresholdMatrix`,
  `SimpleGraph.roots_charpoly_uniformThresholdMatrix_eq_unit`,
  `SimpleGraph.spectrum_uniformThresholdMatrix_eq_reducedThresholdMatrix`,
  `SimpleGraph.reducedThresholdMatrix_mem_symmPattern`
* `SimpleGraph.fourEigenVertexWeight`, `SimpleGraph.fourEigenIntraWeight`,
  `SimpleGraph.fourEigenUnitWeight`, `SimpleGraph.fourEigenZeroIsoCount`,
  `SimpleGraph.fourEigenLambdaIsoCount`, `SimpleGraph.charpoly_fourEigenUniformThresholdMatrix`,
  `SimpleGraph.roots_charpoly_fourEigenUniformThresholdMatrix`,
  `SimpleGraph.roots_charpoly_fourEigenUniformThresholdMatrix_bag`,
  `SimpleGraph.spectrum_fourEigenUniformThresholdMatrix_subset`,
  `SimpleGraph.spectrum_fourEigenUniformThresholdMatrix_subset_bag`
* `SimpleGraph.effectiveFirstEdgeWeight`, `SimpleGraph.stepUnitVertexWeight`,
  `SimpleGraph.stepUnitInterWeight`, `SimpleGraph.charpoly_unitThresholdMatrix_step`,
  `SimpleGraph.roots_charpoly_unitThresholdMatrix_step`,
  `SimpleGraph.spectrum_unitThresholdMatrix_step`,
  `SimpleGraph.charpoly_unitThresholdMatrix_step_of_zero`,
  `SimpleGraph.roots_charpoly_unitThresholdMatrix_step_of_zero`,
  `SimpleGraph.spectrum_unitThresholdMatrix_step_of_zero`,
  `SimpleGraph.charpoly_uniformThresholdMatrix_one_step`,
  `SimpleGraph.roots_charpoly_uniformThresholdMatrix_one_step`,
  `SimpleGraph.spectrum_uniformThresholdMatrix_one_step`,
  `SimpleGraph.stepUnitThresholdMatrix_mem_symmPattern`,
  `SimpleGraph.uniformThresholdMatrix_one_step_mem_symmPattern`,
  `SimpleGraph.exists_mem_symmPattern_thresholdBagGraph_fourBag_benchmark`

## Source correspondence

`main.tex`:
* Section 3 (`\label{sec:uniform}`, Definition 3.1): `weightedMatrix`,
  `weightedMatrix_mem_symmPattern_iff`, `exists_weightedMatrix_eq_of_mem_symmPattern`,
  `uniformThresholdMatrix`, `uniformThresholdMatrix_eq_weightedMatrix`,
  `uniformThresholdMatrix_mem_symmPattern_iff`, `unitThresholdMatrix`, `thresholdBagUnitIso`.
* Theorem 4.1 (`\label{thm:red}`): `reducedVertexWeight`, `reducedInterWeight`,
  `isolatedVertexWeight`, `reducedThresholdGraph`, `reducedThresholdMatrix`,
  `charpoly_uniformThresholdMatrix_eq_reducedThresholdMatrix`,
  `roots_charpoly_uniformThresholdMatrix_eq_reducedThresholdMatrix`,
  `roots_charpoly_uniformThresholdMatrix_eq_unit`,
  `spectrum_uniformThresholdMatrix_eq_reducedThresholdMatrix`,
  `reducedThresholdMatrix_mem_symmPattern`.
* Corollary 4.3 (`\label{reduced_graph}`): `fourEigenVertexWeight`, `fourEigenIntraWeight`,
  `fourEigenUnitWeight`, `fourEigenZeroIsoCount`, `fourEigenLambdaIsoCount`,
  `charpoly_fourEigenUniformThresholdMatrix`, `roots_charpoly_fourEigenUniformThresholdMatrix`,
  `roots_charpoly_fourEigenUniformThresholdMatrix_bag`,
  `spectrum_fourEigenUniformThresholdMatrix_subset`,
  `spectrum_fourEigenUniformThresholdMatrix_subset_bag`.
* Lemma 4.4 (`\label{key}`, Footnote 2): `effectiveFirstEdgeWeight`, `stepUnitVertexWeight`,
  `stepUnitInterWeight`, `charpoly_unitThresholdMatrix_step`,
  `roots_charpoly_unitThresholdMatrix_step`, `spectrum_unitThresholdMatrix_step`,
  `charpoly_unitThresholdMatrix_step_of_zero`, `roots_charpoly_unitThresholdMatrix_step_of_zero`,
  `spectrum_unitThresholdMatrix_step_of_zero`, `charpoly_uniformThresholdMatrix_one_step`,
  `roots_charpoly_uniformThresholdMatrix_one_step`, `spectrum_uniformThresholdMatrix_one_step`,
  `stepUnitThresholdMatrix_mem_symmPattern`, `uniformThresholdMatrix_one_step_mem_symmPattern`.
* Benchmark (`\label{binary}`, `\label{example_reduction}`):
  `exists_mem_symmPattern_thresholdBagGraph_fourBag_benchmark`.
-/

@[expose] public section

open Polynomial SimpleGraph

namespace Papers.arxiv_2505_13024

/-! ### 1. Weighted Simple Graphs -/

section WeightedGraph
variable {V : Type*}

/-- Real matrix of a simple graph `G` with vertex weights `p : V → ℝ` and edge weights
`ε : G.edgeSet → ℝ`: `p u` on the diagonal, `ε ⟨s(u, v), ...⟩` on edges, and `0` otherwise. -/
noncomputable def weightedMatrix (G : SimpleGraph V) (p : V → ℝ) (ε : G.edgeSet → ℝ) :
    Matrix V V ℝ := by
  classical
  exact Matrix.of fun u v ↦
    if u = v then p u else if h : G.Adj u v then ε ⟨s(u, v), G.mem_edgeSet.mpr h⟩ else 0

theorem weightedMatrix_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (ε : G.edgeSet → ℝ) :
    weightedMatrix G p ε = Matrix.of fun u v ↦
      if u = v then p u else if h : G.Adj u v then ε ⟨s(u, v), G.mem_edgeSet.mpr h⟩ else 0 := by
  ext u v; unfold weightedMatrix
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v <;> simp [huv, hadj]

@[simp, grind =] theorem weightedMatrix_apply_self (G : SimpleGraph V) (p : V → ℝ)
    (ε : G.edgeSet → ℝ) (u : V) : weightedMatrix G p ε u u = p u := by
  unfold weightedMatrix; simp

@[grind =] theorem weightedMatrix_apply_of_adj (G : SimpleGraph V) (p : V → ℝ) (ε : G.edgeSet → ℝ)
    {u v : V} (h : G.Adj u v) :
    weightedMatrix G p ε u v = ε ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := by
  unfold weightedMatrix; simp [G.ne_of_adj h, h]

@[grind =] theorem weightedMatrix_apply_of_not_adj (G : SimpleGraph V) (p : V → ℝ)
    (ε : G.edgeSet → ℝ) {u v : V} (hne : u ≠ v) (h : ¬ G.Adj u v) :
    weightedMatrix G p ε u v = 0 := by
  unfold weightedMatrix; simp [hne, h]

/-- Every weighted graph matrix `weightedMatrix G p ε` is symmetric. -/
theorem isSymm_weightedMatrix (G : SimpleGraph V) (p : V → ℝ) (ε : G.edgeSet → ℝ) :
    (weightedMatrix G p ε).IsSymm := by
  refine Matrix.IsSymm.ext fun u v ↦ ?_
  rcases eq_or_ne u v with rfl | hne
  · rfl
  · by_cases hadj : G.Adj u v
    · rw [weightedMatrix_apply_of_adj G p ε hadj.symm, weightedMatrix_apply_of_adj G p ε hadj]
      exact congrArg ε (Subtype.ext Sym2.eq_swap)
    · rw [weightedMatrix_apply_of_not_adj G p ε hne.symm (fun h ↦ hadj h.symm),
        weightedMatrix_apply_of_not_adj G p ε hne hadj]

/-- `weightedMatrix G p ε` belongs to `G.symmPattern ℝ` iff every edge receives nonzero weight. -/
@[grind =] theorem weightedMatrix_mem_symmPattern_iff (G : SimpleGraph V) (p : V → ℝ)
    (ε : G.edgeSet → ℝ) :
    weightedMatrix G p ε ∈ G.symmPattern ℝ ↔ ∀ e : G.edgeSet, ε e ≠ 0 := by
  rw [mem_symmPattern_iff]
  refine ⟨fun ⟨_, hpat⟩ ⟨s, hs⟩ ↦ ?_, fun hε ↦ ⟨isSymm_weightedMatrix G p ε, fun u v hne ↦ ?_⟩⟩
  · induction s using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp hs
      have hnz : weightedMatrix G p ε u v ≠ 0 := (hpat u v (G.ne_of_adj hadj)).mpr hadj
      rwa [weightedMatrix_apply_of_adj G p ε hadj] at hnz
  · by_cases hadj : G.Adj u v
    · rw [weightedMatrix_apply_of_adj G p ε hadj]
      exact ⟨fun _ ↦ hadj, fun _ ↦ hε ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩⟩
    · rw [weightedMatrix_apply_of_not_adj G p ε hne hadj]; simp [hadj]

/-- Every matrix `M ∈ G.symmPattern ℝ` arises as `weightedMatrix G p ε` with nonzero edge weights.
-/
theorem exists_weightedMatrix_eq_of_mem_symmPattern {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : M ∈ G.symmPattern ℝ) :
    ∃ (p : V → ℝ) (ε : G.edgeSet → ℝ), (∀ e, ε e ≠ 0) ∧ weightedMatrix G p ε = M := by
  have hmem := (mem_symmPattern_iff G ℝ).mp hM
  let ε : G.edgeSet → ℝ := fun e ↦
    Sym2.lift ⟨fun u v ↦ M u v, fun u v ↦ (hmem.1.apply u v).symm⟩ e.1
  refine ⟨fun u ↦ M u u, ε, fun ⟨s, hs⟩ ↦ ?_, ?_⟩
  · induction s using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp hs
      exact (hmem.2 u v (G.ne_of_adj hadj)).mpr hadj
  · ext u v
    rcases eq_or_ne u v with rfl | hne
    · simp
    · by_cases hadj : G.Adj u v
      · simp [weightedMatrix_apply_of_adj G _ _ hadj, ε]
      · rw [weightedMatrix_apply_of_not_adj G _ _ hne hadj]
        exact (not_ne_iff.mp ((hmem.2 u v hne).not.mpr hadj)).symm

end WeightedGraph

/-! ### 2. Uniform and Unit-Bag Weighted Threshold Matrices -/

section UniformAndUnitThreshold
variable {r : ℕ}

/-- Edge-weight function on `(thresholdBagGraph startJoin a).edgeSet` assigning `εIntra i` inside
bag `i` and `εInter i j` (`i < j`) between bags `i` and `j`. -/
def uniformThresholdEdgeWeight (startJoin : Bool) (a : Fin r → ℕ)
    (εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ)
    (e : (thresholdBagGraph startJoin a).edgeSet) : ℝ :=
  Sym2.lift
    ⟨fun u v ↦ if u.1 = v.1 then εIntra u.1 else if u.1 < v.1 then εInter u.1 v.1
        else εInter v.1 u.1,
      fun u v ↦ by
        rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
        · simp [hlt.ne, hlt.ne', hlt, asymm hlt]
        · simp [heq]
        · simp [hgt.ne, hgt.ne', hgt, asymm hgt]⟩ e.1

theorem uniformThresholdEdgeWeight_def (startJoin : Bool) (a : Fin r → ℕ)
    (εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ)
    (e : (thresholdBagGraph startJoin a).edgeSet) :
    uniformThresholdEdgeWeight startJoin a εIntra εInter e =
      Sym2.lift
        ⟨fun u v ↦ if u.1 = v.1 then εIntra u.1 else if u.1 < v.1 then εInter u.1 v.1
            else εInter v.1 u.1,
          fun u v ↦ by
            rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
            · simp [hlt.ne, hlt.ne', hlt, asymm hlt]
            · simp [heq]
            · simp [hgt.ne, hgt.ne', hgt, asymm hgt]⟩ e.1 := rfl

@[simp, grind =] theorem uniformThresholdEdgeWeight_same (startJoin : Bool) (a : Fin r → ℕ)
    (εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) {i : Fin r} {x y : Fin (a i)}
    (hs : s(⟨i, x⟩, ⟨i, y⟩) ∈ (thresholdBagGraph startJoin a).edgeSet) :
    uniformThresholdEdgeWeight startJoin a εIntra εInter ⟨s(⟨i, x⟩, ⟨i, y⟩), hs⟩ = εIntra i := by
  simp [uniformThresholdEdgeWeight_def]

@[simp, grind =] theorem uniformThresholdEdgeWeight_of_lt (startJoin : Bool) (a : Fin r → ℕ)
    (εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) {i j : Fin r} {x : Fin (a i)}
    {y : Fin (a j)} (hij : i < j)
    (hs : s(⟨i, x⟩, ⟨j, y⟩) ∈ (thresholdBagGraph startJoin a).edgeSet) :
    uniformThresholdEdgeWeight startJoin a εIntra εInter ⟨s(⟨i, x⟩, ⟨j, y⟩), hs⟩ =
      εInter i j := by
  simp [uniformThresholdEdgeWeight_def, hij.ne, hij]

/-- Symmetric matrix of a uniform weighted threshold graph on `Σ i : Fin r, Fin (a i)` with initial
bag parity `startJoin`, vertex weights `p`, intra-bag weights `εIntra`, and inter-bag weights
`εInter`. -/
def uniformThresholdMatrix (startJoin : Bool) (a : Fin r → ℕ)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    Matrix (Σ i : Fin r, Fin (a i)) (Σ i : Fin r, Fin (a i)) ℝ :=
  Matrix.of fun u v ↦
    if u = v then p u.1
    else if u.1 = v.1 then if thresholdBagType startJoin u.1.val then εIntra u.1 else 0
    else if u.1 < v.1 then if thresholdBagType startJoin v.1.val then εInter u.1 v.1 else 0
    else if thresholdBagType startJoin u.1.val then εInter v.1 u.1 else 0

theorem uniformThresholdMatrix_def (startJoin : Bool) (a : Fin r → ℕ)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    uniformThresholdMatrix startJoin a p εIntra εInter =
      Matrix.of fun u v ↦
        if u = v then p u.1
        else if u.1 = v.1 then if thresholdBagType startJoin u.1.val then εIntra u.1 else 0
        else if u.1 < v.1 then if thresholdBagType startJoin v.1.val then εInter u.1 v.1 else 0
        else if thresholdBagType startJoin u.1.val then εInter v.1 u.1 else 0 := rfl

@[simp, grind =] theorem uniformThresholdMatrix_apply_self (startJoin : Bool) (a : Fin r → ℕ)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) (u : Σ i : Fin r, Fin (a i)) :
    uniformThresholdMatrix startJoin a p εIntra εInter u u = p u.1 := by
  simp [uniformThresholdMatrix_def]

@[grind =] theorem uniformThresholdMatrix_apply_same_of_ne (startJoin : Bool) (a : Fin r → ℕ)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) {i : Fin r} {x y : Fin (a i)}
    (hxy : x ≠ y) :
    uniformThresholdMatrix startJoin a p εIntra εInter ⟨i, x⟩ ⟨i, y⟩ =
      if thresholdBagType startJoin i.val then εIntra i else 0 := by
  have hne : (⟨i, x⟩ : Σ k : Fin r, Fin (a k)) ≠ ⟨i, y⟩ :=
    fun h ↦ hxy (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  simp [uniformThresholdMatrix_def, hne]

@[grind =] theorem uniformThresholdMatrix_apply_of_lt (startJoin : Bool) (a : Fin r → ℕ)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ)
    {u v : Σ i : Fin r, Fin (a i)} (h : u.1 < v.1) :
    uniformThresholdMatrix startJoin a p εIntra εInter u v =
      if thresholdBagType startJoin v.1.val then εInter u.1 v.1 else 0 := by
  have hne : u ≠ v := fun heq ↦ h.ne (congrArg Sigma.fst heq)
  simp [uniformThresholdMatrix_def, hne, h.ne, h]

@[grind =] theorem uniformThresholdMatrix_apply_of_gt (startJoin : Bool) (a : Fin r → ℕ)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ)
    {u v : Σ i : Fin r, Fin (a i)} (h : v.1 < u.1) :
    uniformThresholdMatrix startJoin a p εIntra εInter u v =
      if thresholdBagType startJoin u.1.val then εInter v.1 u.1 else 0 := by
  have hne : u ≠ v := fun heq ↦ h.ne' (congrArg Sigma.fst heq)
  simp [uniformThresholdMatrix_def, hne, h.ne', asymm h]

/-- `uniformThresholdMatrix` coincides with `(thresholdBagGraph startJoin a).weightedMatrix`. -/
theorem uniformThresholdMatrix_eq_weightedMatrix (startJoin : Bool) (a : Fin r → ℕ)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    uniformThresholdMatrix startJoin a p εIntra εInter =
      weightedMatrix (thresholdBagGraph startJoin a) (fun u ↦ p u.1)
        (uniformThresholdEdgeWeight startJoin a εIntra εInter) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [uniformThresholdMatrix_apply_of_lt startJoin a p εIntra εInter hij]
    have hne : (⟨i, x⟩ : Σ k : Fin r, Fin (a k)) ≠ ⟨j, y⟩ := fun h ↦ hij.ne (congrArg Sigma.fst h)
    by_cases hbag : thresholdBagType startJoin j.val = true
    · simp [hbag, weightedMatrix_apply_of_adj _ _ _ ((thresholdBagGraph_adj_of_lt hij).mpr hbag),
        hij]
    · simp [hbag, weightedMatrix_apply_of_not_adj _ _ _ hne
        ((thresholdBagGraph_adj_of_lt hij).not.mpr hbag)]
  · rcases eq_or_ne x y with rfl | hxy
    · simp
    · rw [uniformThresholdMatrix_apply_same_of_ne startJoin a p εIntra εInter hxy]
      have hne : (⟨i, x⟩ : Σ k : Fin r, Fin (a k)) ≠ ⟨i, y⟩ :=
        fun h ↦ hxy (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      by_cases hbag : thresholdBagType startJoin i.val = true
      · simp [hbag, weightedMatrix_apply_of_adj _ _ _ (thresholdBagGraph_adj_same.mpr ⟨hxy, hbag⟩)]
      · have hnadj : ¬ (thresholdBagGraph startJoin a).Adj ⟨i, x⟩ ⟨i, y⟩ :=
          fun hadj ↦ hbag (thresholdBagGraph_adj_same.mp hadj).2
        simp [hbag, weightedMatrix_apply_of_not_adj _ _ _ hne hnadj]
  · rw [uniformThresholdMatrix_apply_of_gt startJoin a p εIntra εInter hji]
    have hne : (⟨i, x⟩ : Σ k : Fin r, Fin (a k)) ≠ ⟨j, y⟩ :=
      fun h ↦ hji.ne' (congrArg Sigma.fst h)
    by_cases hbag : thresholdBagType startJoin i.val = true
    · have hadj := (thresholdBagGraph_adj_of_lt (x := y) (y := x) hji).mpr hbag
      rw [weightedMatrix_apply_of_adj _ _ _ hadj.symm]
      simp [hbag, uniformThresholdEdgeWeight_def, hji.ne', asymm hji]
    · have hnadj : ¬ (thresholdBagGraph startJoin a).Adj ⟨i, x⟩ ⟨j, y⟩ :=
        fun hadj ↦ hbag ((thresholdBagGraph_adj_of_lt hji).mp hadj.symm)
      simp [hbag, weightedMatrix_apply_of_not_adj _ _ _ hne hnadj]

/-- Every uniform threshold matrix is symmetric. -/
theorem isSymm_uniformThresholdMatrix (startJoin : Bool) (a : Fin r → ℕ)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    (uniformThresholdMatrix startJoin a p εIntra εInter).IsSymm := by
  rw [uniformThresholdMatrix_eq_weightedMatrix]; exact isSymm_weightedMatrix _ _ _

/-- When `∀ i, 1 ≤ a i`, `uniformThresholdMatrix` lies in `(thresholdBagGraph startJoin a)`'s
`symmPattern ℝ` iff all intra-bag weights on `⊗`-bags of size `≥ 2` and all inter-bag weights into
`⊗`-bags are nonzero. -/
@[grind =] theorem uniformThresholdMatrix_mem_symmPattern_iff {startJoin : Bool} {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) {p εIntra : Fin r → ℝ} {εInter : Fin r → Fin r → ℝ} :
    uniformThresholdMatrix startJoin a p εIntra εInter ∈
        (thresholdBagGraph startJoin a).symmPattern ℝ ↔
      (∀ i : Fin r, 2 ≤ a i → thresholdBagType startJoin i.val = true → εIntra i ≠ 0) ∧
        (∀ i j : Fin r, i < j → thresholdBagType startJoin j.val = true → εInter i j ≠ 0) := by
  rw [uniformThresholdMatrix_eq_weightedMatrix, weightedMatrix_mem_symmPattern_iff]
  refine ⟨fun h ↦ ⟨fun i h2 hbag ↦ ?_, fun i j hij hbag ↦ ?_⟩, fun ⟨hIntra, hInter⟩ ⟨s, hs⟩ ↦ ?_⟩
  · let x : Fin (a i) := ⟨0, by omega⟩; let y : Fin (a i) := ⟨1, by omega⟩
    have hxy : x ≠ y := Fin.ne_of_val_ne Nat.zero_ne_one
    have hadj := (thresholdBagGraph_adj_same (a := a)).mpr ⟨hxy, hbag⟩
    simpa using h ⟨s(⟨i, x⟩, ⟨i, y⟩), (thresholdBagGraph startJoin a).mem_edgeSet.mpr hadj⟩
  · let x : Fin (a i) := ⟨0, ha i⟩; let y : Fin (a j) := ⟨0, ha j⟩
    have hadj := (thresholdBagGraph_adj_of_lt (x := x) (y := y) hij).mpr hbag
    simpa [hij] using h ⟨s(⟨i, x⟩, ⟨j, y⟩), (thresholdBagGraph startJoin a).mem_edgeSet.mpr hadj⟩
  · induction s using Sym2.ind with | _ u v =>
      rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
      have hadj := (thresholdBagGraph startJoin a).mem_edgeSet.mp hs
      rcases lt_trichotomy i j with hij | rfl | hji
      · simpa [hij] using hInter i j hij ((thresholdBagGraph_adj_of_lt hij).mp hadj)
      · obtain ⟨hxy, hbag⟩ := thresholdBagGraph_adj_same.mp hadj
        have h2 : 2 ≤ a i := by have := x.2; have := y.2; have := Fin.val_ne_of_ne hxy; omega
        simpa using hIntra i h2 hbag
      · have hbag := (thresholdBagGraph_adj_of_lt hji).mp hadj.symm
        simpa [uniformThresholdEdgeWeight_def, hji.ne', asymm hji] using hInter j i hji hbag

/-- Symmetric `Fin r × Fin r` matrix of a unit-bag weighted threshold graph. -/
def unitThresholdMatrix (startJoin : Bool) (p : Fin r → ℝ)
    (εInter : Fin r → Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    if i = j then p i
    else if i < j then if thresholdBagType startJoin j.val then εInter i j else 0
    else if thresholdBagType startJoin i.val then εInter j i else 0

theorem unitThresholdMatrix_def (startJoin : Bool) (p : Fin r → ℝ)
    (εInter : Fin r → Fin r → ℝ) :
    unitThresholdMatrix startJoin p εInter =
      Matrix.of fun i j ↦
        if i = j then p i
        else if i < j then if thresholdBagType startJoin j.val then εInter i j else 0
        else if thresholdBagType startJoin i.val then εInter j i else 0 := rfl

@[simp, grind =] theorem unitThresholdMatrix_apply_self (startJoin : Bool) (p : Fin r → ℝ)
    (εInter : Fin r → Fin r → ℝ) (i : Fin r) :
    unitThresholdMatrix startJoin p εInter i i = p i := by
  simp [unitThresholdMatrix_def]

@[grind =] theorem unitThresholdMatrix_apply_of_lt (startJoin : Bool) (p : Fin r → ℝ)
    (εInter : Fin r → Fin r → ℝ) {i j : Fin r} (hij : i < j) :
    unitThresholdMatrix startJoin p εInter i j =
      if thresholdBagType startJoin j.val then εInter i j else 0 := by
  simp [unitThresholdMatrix_def, hij.ne, hij]

@[grind =] theorem unitThresholdMatrix_apply_of_gt (startJoin : Bool) (p : Fin r → ℝ)
    (εInter : Fin r → Fin r → ℝ) {i j : Fin r} (hji : j < i) :
    unitThresholdMatrix startJoin p εInter i j =
      if thresholdBagType startJoin i.val then εInter j i else 0 := by
  simp [unitThresholdMatrix_def, hji.ne', asymm hji]

/-- Every `unitThresholdMatrix` is symmetric. -/
theorem isSymm_unitThresholdMatrix (startJoin : Bool) (p : Fin r → ℝ)
    (εInter : Fin r → Fin r → ℝ) :
    (unitThresholdMatrix startJoin p εInter).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [unitThresholdMatrix_apply_of_gt startJoin p εInter hij,
      unitThresholdMatrix_apply_of_lt startJoin p εInter hij]
  · rfl
  · rw [unitThresholdMatrix_apply_of_lt startJoin p εInter hji,
      unitThresholdMatrix_apply_of_gt startJoin p εInter hji]

/-- `unitThresholdMatrix startJoin p εInter` lies in `(thresholdSeqGraph ...).symmPattern ℝ` iff
`εInter i j ≠ 0` whenever `i < j` and bag `j` has `⊗` type. -/
@[grind =] theorem unitThresholdMatrix_mem_symmPattern_iff {startJoin : Bool} {p : Fin r → ℝ}
    {εInter : Fin r → Fin r → ℝ} :
    unitThresholdMatrix startJoin p εInter ∈
        (thresholdSeqGraph (fun i : Fin r ↦ thresholdBagType startJoin i.val)).symmPattern ℝ ↔
      ∀ i j : Fin r, i < j → thresholdBagType startJoin j.val = true → εInter i j ≠ 0 := by
  rw [mem_symmPattern_iff]
  refine ⟨fun ⟨_, hpat⟩ i j hij hbag ↦ ?_,
    fun hInter ↦ ⟨isSymm_unitThresholdMatrix startJoin p εInter, fun i j hne ↦ ?_⟩⟩
  · have hadj : (thresholdSeqGraph (fun k : Fin r ↦ thresholdBagType startJoin k.val)).Adj i j :=
      (thresholdSeqGraph_adj_of_lt hij).mpr hbag
    have hnz := (hpat i j hij.ne).mpr hadj
    rw [unitThresholdMatrix_apply_of_lt startJoin p εInter hij] at hnz
    simpa [hbag] using hnz
  · rcases lt_or_gt_of_ne hne with hij | hji
    · rw [unitThresholdMatrix_apply_of_lt startJoin p εInter hij, thresholdSeqGraph_adj_of_lt hij]
      by_cases hbag : thresholdBagType startJoin j.val = true <;>
        simp [hbag, hInter i j hij]
    · rw [unitThresholdMatrix_apply_of_gt startJoin p εInter hji, adj_comm,
        thresholdSeqGraph_adj_of_lt hji]
      by_cases hbag : thresholdBagType startJoin i.val = true <;>
        simp [hbag, hInter j i hji]

/-- Canonical graph isomorphism between `thresholdBagGraph startJoin (fun _ : Fin r ↦ 1)` and
`thresholdSeqGraph (fun i : Fin r ↦ thresholdBagType startJoin i.val)`. -/
def thresholdBagUnitIso (startJoin : Bool) (r : ℕ) :
    thresholdBagGraph startJoin (fun _ : Fin r ↦ 1) ≃g
      thresholdSeqGraph (fun i : Fin r ↦ thresholdBagType startJoin i.val) where
  toEquiv :=
    { toFun := fun u ↦ u.1, invFun := fun i ↦ ⟨i, 0⟩,
      left_inv := fun ⟨_, x⟩ ↦ by fin_cases x; rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' {u v} := by
    rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩; fin_cases x; fin_cases y
    simp [thresholdBagGraph_adj, thresholdSeqGraph_adj]

@[simp, grind =] theorem thresholdBagUnitIso_apply (startJoin : Bool) (r : ℕ)
    (u : Σ _ : Fin r, Fin 1) : thresholdBagUnitIso startJoin r u = u.1 := rfl

@[simp, grind =] theorem thresholdBagUnitIso_symm_apply (startJoin : Bool) (r : ℕ) (i : Fin r) :
    (thresholdBagUnitIso startJoin r).symm i = ⟨i, 0⟩ := rfl

/-- Reindexing a unit-bag `uniformThresholdMatrix` along `thresholdBagUnitIso` yields
`unitThresholdMatrix`. -/
theorem reindex_uniformThresholdMatrix_one (startJoin : Bool)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    (uniformThresholdMatrix startJoin (fun _ : Fin r ↦ 1) p εIntra εInter).reindex
        (thresholdBagUnitIso startJoin r).toEquiv
        (thresholdBagUnitIso startJoin r).toEquiv =
      unitThresholdMatrix startJoin p εInter := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  change uniformThresholdMatrix startJoin (fun _ : Fin r ↦ 1) p εIntra εInter ⟨i, 0⟩ ⟨j, 0⟩ = _
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [uniformThresholdMatrix_apply_of_lt _ _ _ _ _ hij, unitThresholdMatrix_apply_of_lt _ _ _ hij]
  · simp
  · rw [uniformThresholdMatrix_apply_of_gt _ _ _ _ _ hji, unitThresholdMatrix_apply_of_gt _ _ _ hji]

/-- Reindexing `unitThresholdMatrix` along `(thresholdBagUnitIso startJoin r).symm` recovers any
unit-bag `uniformThresholdMatrix`. -/
theorem reindex_symm_unitThresholdMatrix (startJoin : Bool)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    (unitThresholdMatrix startJoin p εInter).reindex
        (thresholdBagUnitIso startJoin r).symm.toEquiv
        (thresholdBagUnitIso startJoin r).symm.toEquiv =
      uniformThresholdMatrix startJoin (fun _ : Fin r ↦ 1) p εIntra εInter := by
  rw [← reindex_uniformThresholdMatrix_one startJoin p εIntra εInter]
  ext ⟨i, x⟩ ⟨j, y⟩; fin_cases x; fin_cases y; rfl

/-- Characteristic polynomial invariance between unit-bag `uniformThresholdMatrix` and
`unitThresholdMatrix`. -/
@[simp] theorem charpoly_uniformThresholdMatrix_one (startJoin : Bool)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    (uniformThresholdMatrix startJoin (fun _ : Fin r ↦ 1) p εIntra εInter).charpoly =
      (unitThresholdMatrix startJoin p εInter).charpoly := by
  rw [← reindex_uniformThresholdMatrix_one startJoin p εIntra εInter, Matrix.charpoly_reindex]

/-- Root-multiset invariance between unit-bag `uniformThresholdMatrix` and `unitThresholdMatrix`.
-/
theorem roots_charpoly_uniformThresholdMatrix_one (startJoin : Bool)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    (uniformThresholdMatrix startJoin (fun _ : Fin r ↦ 1) p εIntra εInter).charpoly.roots =
      (unitThresholdMatrix startJoin p εInter).charpoly.roots := by
  rw [charpoly_uniformThresholdMatrix_one]

/-- Operator-spectrum invariance between unit-bag `uniformThresholdMatrix` and
`unitThresholdMatrix`. -/
@[simp] theorem spectrum_uniformThresholdMatrix_one (startJoin : Bool)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    spectrum ℝ (uniformThresholdMatrix startJoin (fun _ : Fin r ↦ 1) p εIntra εInter).mulVecLin =
      spectrum ℝ (unitThresholdMatrix startJoin p εInter).mulVecLin := by
  rw [← reindex_uniformThresholdMatrix_one startJoin p εIntra εInter,
    Matrix.spectrum_mulVecLin_reindex]

/-- Pattern-membership equivalence between unit-bag `uniformThresholdMatrix` and
`unitThresholdMatrix`. -/
@[grind =] theorem uniformThresholdMatrix_one_mem_symmPattern_iff {startJoin : Bool}
    {p εIntra : Fin r → ℝ} {εInter : Fin r → Fin r → ℝ} :
    uniformThresholdMatrix startJoin (fun _ : Fin r ↦ 1) p εIntra εInter ∈
        (thresholdBagGraph startJoin (fun _ : Fin r ↦ 1)).symmPattern ℝ ↔
      unitThresholdMatrix startJoin p εInter ∈
        (thresholdSeqGraph (fun i : Fin r ↦ thresholdBagType startJoin i.val)).symmPattern ℝ := by
  rw [← reindex_uniformThresholdMatrix_one startJoin p εIntra εInter]
  exact (reindex_mem_symmPattern_iff ℝ (thresholdBagUnitIso startJoin r)).symm

end UniformAndUnitThreshold

/-! ### 3. Spectral Reduction of Uniform Weighted Threshold Graphs -/

section SpectralReductionTheorem
variable {r : ℕ}

/-- Reduced vertex weight `p'_i = p_i + (a_i - 1) ε_i` on singleton bag `i`. -/
def reducedVertexWeight (a : Fin r → ℕ) (p εIntra : Fin r → ℝ) (i : Fin r) : ℝ :=
  p i + ((a i - 1 : ℕ) : ℝ) * εIntra i

theorem reducedVertexWeight_def (a : Fin r → ℕ) (p εIntra : Fin r → ℝ) (i : Fin r) :
    reducedVertexWeight a p εIntra i = p i + ((a i - 1 : ℕ) : ℝ) * εIntra i := rfl

@[simp, grind =] theorem reducedVertexWeight_apply (a : Fin r → ℕ) (p εIntra : Fin r → ℝ)
    (i : Fin r) : reducedVertexWeight a p εIntra i = p i + ((a i - 1 : ℕ) : ℝ) * εIntra i := rfl

/-- Real-subtraction form of `reducedVertexWeight` when `1 ≤ a i`. -/
theorem reducedVertexWeight_eq_of_one_le {a : Fin r → ℕ} {i : Fin r} (ha : 1 ≤ a i)
    (p εIntra : Fin r → ℝ) :
    reducedVertexWeight a p εIntra i = p i + ((a i : ℝ) - 1) * εIntra i := by
  rw [reducedVertexWeight_def, Nat.cast_sub ha, Nat.cast_one]

/-- Reduced inter-bag edge weight `ε'_{i, j} = √(a_i · a_j) · ε_{i, j}` between singleton bags. -/
noncomputable def reducedInterWeight (a : Fin r → ℕ) (εInter : Fin r → Fin r → ℝ)
    (i j : Fin r) : ℝ :=
  Real.sqrt ((a i : ℝ) * (a j : ℝ)) * εInter i j

theorem reducedInterWeight_def (a : Fin r → ℕ) (εInter : Fin r → Fin r → ℝ) (i j : Fin r) :
    reducedInterWeight a εInter i j = Real.sqrt ((a i : ℝ) * (a j : ℝ)) * εInter i j := rfl

@[simp, grind =] theorem reducedInterWeight_apply (a : Fin r → ℕ) (εInter : Fin r → Fin r → ℝ)
    (i j : Fin r) :
    reducedInterWeight a εInter i j = Real.sqrt ((a i : ℝ) * (a j : ℝ)) * εInter i j := rfl

/-- Vertex weight `p_i - ε_i` on each of the `a_i - 1` isolated vertices extracted from bag `i`. -/
def isolatedVertexWeight (a : Fin r → ℕ) (p εIntra : Fin r → ℝ)
    (u : Σ i : Fin r, Fin (a i - 1)) : ℝ :=
  p u.1 - εIntra u.1

theorem isolatedVertexWeight_def (a : Fin r → ℕ) (p εIntra : Fin r → ℝ)
    (u : Σ i : Fin r, Fin (a i - 1)) :
    isolatedVertexWeight a p εIntra u = p u.1 - εIntra u.1 := rfl

@[simp, grind =] theorem isolatedVertexWeight_apply (a : Fin r → ℕ) (p εIntra : Fin r → ℝ)
    (u : Σ i : Fin r, Fin (a i - 1)) :
    isolatedVertexWeight a p εIntra u = p u.1 - εIntra u.1 := rfl

/-- Disjoint union of the `r`-bag unit threshold graph and `∑ i, (a i - 1)` isolated vertices. -/
def reducedThresholdGraph (startJoin : Bool) (a : Fin r → ℕ) :
    SimpleGraph ((Σ _ : Fin r, Fin 1) ⊕ (Σ i : Fin r, Fin (a i - 1))) :=
  thresholdBagGraph startJoin (fun _ : Fin r ↦ 1) ⊕g
    (⊥ : SimpleGraph (Σ i : Fin r, Fin (a i - 1)))

theorem reducedThresholdGraph_def (startJoin : Bool) (a : Fin r → ℕ) :
    reducedThresholdGraph startJoin a =
      (thresholdBagGraph startJoin (fun _ : Fin r ↦ 1) ⊕g
        (⊥ : SimpleGraph (Σ i : Fin r, Fin (a i - 1)))) := rfl

/-- Block-diagonal matrix of `reducedThresholdGraph`, pairing the unit-bag reduced matrix with the
diagonal matrix of isolated vertex weights. -/
noncomputable def reducedThresholdMatrix (startJoin : Bool) (a : Fin r → ℕ)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    Matrix ((Σ _ : Fin r, Fin 1) ⊕ (Σ i : Fin r, Fin (a i - 1)))
      ((Σ _ : Fin r, Fin 1) ⊕ (Σ i : Fin r, Fin (a i - 1))) ℝ :=
  Matrix.fromBlocks
    (uniformThresholdMatrix startJoin (fun _ : Fin r ↦ 1)
      (reducedVertexWeight a p εIntra) 0 (reducedInterWeight a εInter))
    0 0
    (Matrix.diagonal (isolatedVertexWeight a p εIntra))

theorem reducedThresholdMatrix_def (startJoin : Bool) (a : Fin r → ℕ)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    reducedThresholdMatrix startJoin a p εIntra εInter =
      Matrix.fromBlocks
        (uniformThresholdMatrix startJoin (fun _ : Fin r ↦ 1)
          (reducedVertexWeight a p εIntra) 0 (reducedInterWeight a εInter))
        0 0
        (Matrix.diagonal (isolatedVertexWeight a p εIntra)) := rfl

private lemma uniformThresholdMatrix_eq_shiftedBlockEquitableMatrix
    {startJoin : Bool} {a : Fin r → ℕ} {p εIntra : Fin r → ℝ} {εInter : Fin r → Fin r → ℝ}
    (hIntra : ∀ i : Fin r, thresholdBagType startJoin i.val = false → εIntra i = 0) :
    uniformThresholdMatrix startJoin a p εIntra εInter =
      Matrix.shiftedBlockEquitableMatrix a p εIntra (unitThresholdMatrix startJoin 0 εInter) := by
  ext ⟨i, x⟩ ⟨j, y⟩; rw [Matrix.shiftedBlockEquitableMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : (⟨i, x⟩ : Σ k : Fin r, Fin (a k)) ≠ ⟨j, y⟩ := fun h ↦ hij.ne (congrArg Sigma.fst h)
    rw [uniformThresholdMatrix_apply_of_lt _ _ _ _ _ hij]
    simp [hne, hij.ne, unitThresholdMatrix_apply_of_lt _ _ _ hij]
  · rcases eq_or_ne x y with rfl | hxy
    · simp
    · have hne : (⟨i, x⟩ : Σ k : Fin r, Fin (a k)) ≠ ⟨i, y⟩ :=
        fun h ↦ hxy (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      rw [uniformThresholdMatrix_apply_same_of_ne _ _ _ _ _ hxy]
      cases hbag : thresholdBagType startJoin i.val <;> simp [hne, hIntra, hbag]
  · have hne : (⟨i, x⟩ : Σ k : Fin r, Fin (a k)) ≠ ⟨j, y⟩ :=
      fun h ↦ hji.ne' (congrArg Sigma.fst h)
    rw [uniformThresholdMatrix_apply_of_gt _ _ _ _ _ hji]
    simp [hne, hji.ne', unitThresholdMatrix_apply_of_gt _ _ _ hji]

private lemma card_filter_sigma_fst (a : Fin r → ℕ) (i : Fin r) :
    (Finset.univ.filter (fun u : Σ k : Fin r, Fin (a k) ↦ u.1 = i)).card = a i := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sqrt_mul_nat_div_sqrt {x y : ℕ} (hy : 1 ≤ y) (z : ℝ) :
    Real.sqrt (x : ℝ) * ((y : ℝ) * z) / Real.sqrt (y : ℝ) =
      Real.sqrt ((x : ℝ) * (y : ℝ)) * z := by
  have hsy : Real.sqrt (y : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hy)).ne'
  rw [div_eq_iff hsy, Real.sqrt_mul (Nat.cast_nonneg x),
    show Real.sqrt (x : ℝ) * Real.sqrt (y : ℝ) * z * Real.sqrt (y : ℝ) =
      Real.sqrt (x : ℝ) * ((Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ)) * z) by ring,
    Real.mul_self_sqrt (Nat.cast_nonneg y)]

private lemma symmetrizedEquitableQuotient_eq_unitThresholdMatrix
    (startJoin : Bool) {a : Fin r → ℕ} (ha : ∀ i : Fin r, 1 ≤ a i)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    Matrix.symmetrizedEquitableQuotient (Sigma.fst : (Σ k : Fin r, Fin (a k)) → Fin r)
        (Matrix.shiftedBlockEquitableQuotient a p εIntra
          (unitThresholdMatrix startJoin 0 εInter)) =
      unitThresholdMatrix startJoin (reducedVertexWeight a p εIntra)
        (reducedInterWeight a εInter) := by
  ext i j
  rw [Matrix.symmetrizedEquitableQuotient_apply, Matrix.shiftedBlockEquitableQuotient_apply,
    card_filter_sigma_fst, card_filter_sigma_fst]
  have hsj : Real.sqrt (a j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha j))).ne'
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, ↓reduceIte, unitThresholdMatrix_apply_of_lt _ _ _ hij,
      sqrt_mul_nat_div_sqrt (ha j)]
    by_cases hbag : thresholdBagType startJoin j.val = true <;> simp [hbag]
  · simp [mul_div_cancel_left₀ _ hsj]
  · simp only [hji.ne', ↓reduceIte, unitThresholdMatrix_apply_of_gt _ _ _ hji,
      sqrt_mul_nat_div_sqrt (ha j), mul_comm (a i : ℝ) (a j : ℝ)]
    by_cases hbag : thresholdBagType startJoin i.val = true <;> simp [hbag]

private lemma charpoly_shiftedQuotient_eq_unitThresholdMatrix
    (startJoin : Bool) {a : Fin r → ℕ} (ha : ∀ i : Fin r, 1 ≤ a i)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ) :
    (Matrix.shiftedBlockEquitableQuotient a p εIntra
        (unitThresholdMatrix startJoin 0 εInter)).charpoly =
      (unitThresholdMatrix startJoin (reducedVertexWeight a p εIntra)
        (reducedInterWeight a εInter)).charpoly := by
  have hsurj : Function.Surjective (Sigma.fst : (Σ k : Fin r, Fin (a k)) → Fin r) :=
    fun i ↦ ⟨⟨i, ⟨0, ha i⟩⟩, rfl⟩
  rw [← Matrix.charpoly_symmetrizedEquitableQuotient hsurj,
    symmetrizedEquitableQuotient_eq_unitThresholdMatrix startJoin ha p εIntra εInter]

/-- **Spectral reduction (characteristic polynomial)**: under `∀ i, 1 ≤ a i` and zero intra-bag
weights on `∪`-bags, `uniformThresholdMatrix` and `reducedThresholdMatrix` have equal
characteristic polynomials. -/
theorem charpoly_uniformThresholdMatrix_eq_reducedThresholdMatrix
    (startJoin : Bool) {a : Fin r → ℕ} (ha : ∀ i : Fin r, 1 ≤ a i)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ)
    (hIntra : ∀ i : Fin r, thresholdBagType startJoin i.val = false → εIntra i = 0) :
    (uniformThresholdMatrix startJoin a p εIntra εInter).charpoly =
      (reducedThresholdMatrix startJoin a p εIntra εInter).charpoly := by
  rw [uniformThresholdMatrix_eq_shiftedBlockEquitableMatrix hIntra,
    Matrix.charpoly_shiftedBlockEquitableMatrix a ha p εIntra,
    charpoly_shiftedQuotient_eq_unitThresholdMatrix startJoin ha p εIntra εInter,
    reducedThresholdMatrix_def, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_uniformThresholdMatrix_one, Matrix.charpoly_diagonal, Fintype.prod_sigma]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by simp [Finset.prod_const]

/-- **Spectral reduction (root multiset)**: under `∀ i, 1 ≤ a i` and zero `∪`-bag intra-bag weights,
`uniformThresholdMatrix` and `reducedThresholdMatrix` have equal characteristic root multisets. -/
theorem roots_charpoly_uniformThresholdMatrix_eq_reducedThresholdMatrix
    (startJoin : Bool) {a : Fin r → ℕ} (ha : ∀ i : Fin r, 1 ≤ a i)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ)
    (hIntra : ∀ i : Fin r, thresholdBagType startJoin i.val = false → εIntra i = 0) :
    (uniformThresholdMatrix startJoin a p εIntra εInter).charpoly.roots =
      (reducedThresholdMatrix startJoin a p εIntra εInter).charpoly.roots := by
  rw [charpoly_uniformThresholdMatrix_eq_reducedThresholdMatrix startJoin ha p εIntra εInter hIntra]

/-- Explicit root-multiset decomposition of `uniformThresholdMatrix` into the roots of the `r × r`
reduced `unitThresholdMatrix` plus `a i - 1` copies of `p i - εIntra i` for each bag `i`. -/
theorem roots_charpoly_uniformThresholdMatrix_eq_unit
    (startJoin : Bool) {a : Fin r → ℕ} (ha : ∀ i : Fin r, 1 ≤ a i)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ)
    (hIntra : ∀ i : Fin r, thresholdBagType startJoin i.val = false → εIntra i = 0) :
    (uniformThresholdMatrix startJoin a p εIntra εInter).charpoly.roots =
      (unitThresholdMatrix startJoin (reducedVertexWeight a p εIntra)
          (reducedInterWeight a εInter)).charpoly.roots +
        ∑ i : Fin r, Multiset.replicate (a i - 1) (p i - εIntra i) := by
  rw [uniformThresholdMatrix_eq_shiftedBlockEquitableMatrix hIntra,
    Matrix.roots_charpoly_shiftedBlockEquitableMatrix a ha p εIntra,
    charpoly_shiftedQuotient_eq_unitThresholdMatrix startJoin ha p εIntra εInter]

/-- **Spectral reduction (operator spectrum)**: under `∀ i, 1 ≤ a i` and zero `∪`-bag intra-bag
weights, `uniformThresholdMatrix` and `reducedThresholdMatrix` have equal real operator spectra. -/
theorem spectrum_uniformThresholdMatrix_eq_reducedThresholdMatrix
    (startJoin : Bool) {a : Fin r → ℕ} (ha : ∀ i : Fin r, 1 ≤ a i)
    (p εIntra : Fin r → ℝ) (εInter : Fin r → Fin r → ℝ)
    (hIntra : ∀ i : Fin r, thresholdBagType startJoin i.val = false → εIntra i = 0) :
    spectrum ℝ (uniformThresholdMatrix startJoin a p εIntra εInter).mulVecLin =
      spectrum ℝ (reducedThresholdMatrix startJoin a p εIntra εInter).mulVecLin := by
  ext μ
  simp only [Matrix.mem_spectrum_real_mulVecLin_iff_isRoot_charpoly,
    charpoly_uniformThresholdMatrix_eq_reducedThresholdMatrix startJoin ha p εIntra εInter hIntra]

/-- Pattern preservation under spectral reduction when `∀ i, 1 ≤ a i`. -/
theorem reducedThresholdMatrix_mem_symmPattern {startJoin : Bool} {a : Fin r → ℕ}
    (ha : ∀ i : Fin r, 1 ≤ a i) {p εIntra : Fin r → ℝ} {εInter : Fin r → Fin r → ℝ}
    (hM : uniformThresholdMatrix startJoin a p εIntra εInter ∈
      (thresholdBagGraph startJoin a).symmPattern ℝ) :
    reducedThresholdMatrix startJoin a p εIntra εInter ∈
      (reducedThresholdGraph startJoin a).symmPattern ℝ := by
  rw [reducedThresholdMatrix_def, reducedThresholdGraph_def,
    fromBlocks_zero_mem_symmPattern_sum_iff, uniformThresholdMatrix_one_mem_symmPattern_iff,
    unitThresholdMatrix_mem_symmPattern_iff, mem_symmPattern_bot_iff]
  have hInter := ((uniformThresholdMatrix_mem_symmPattern_iff ha).mp hM).2
  refine ⟨fun i j hij hbag ↦ ?_, fun _ _ hne ↦ Matrix.diagonal_apply_ne _ hne⟩
  rw [reducedInterWeight_apply]
  exact mul_ne_zero
    (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (ha i)) (Nat.cast_pos.mpr (ha j)))).ne'
    (hInter i j hij hbag)

end SpectralReductionTheorem

/-! ### 4. Mod-`4` Four-Eigenvalue Weight Specialization -/

section FourEigenReduction
variable {r : ℕ}

/-- Mod-`4` vertex weights on a standard (`startJoin = false`) `r`-bag threshold graph. -/
noncomputable def fourEigenVertexWeight (a : Fin r → ℕ) (lam : ℝ) (i : Fin r) : ℝ :=
  if i.val % 4 = 0 then 0
  else if i.val % 4 = 1 then lam * ((a i : ℝ) - 1) / (a i : ℝ)
  else if i.val % 4 = 2 then lam
  else lam / (a i : ℝ)

theorem fourEigenVertexWeight_def (a : Fin r → ℕ) (lam : ℝ) (i : Fin r) :
    fourEigenVertexWeight a lam i =
      if i.val % 4 = 0 then 0
      else if i.val % 4 = 1 then lam * ((a i : ℝ) - 1) / (a i : ℝ)
      else if i.val % 4 = 2 then lam
      else lam / (a i : ℝ) := rfl

/-- Mod-`4` intra-bag edge weights on a standard (`startJoin = false`) `r`-bag threshold graph. -/
noncomputable def fourEigenIntraWeight (a : Fin r → ℕ) (lam : ℝ) (i : Fin r) : ℝ :=
  if i.val % 4 = 1 then -lam / (a i : ℝ) else if i.val % 4 = 3 then lam / (a i : ℝ) else 0

theorem fourEigenIntraWeight_def (a : Fin r → ℕ) (lam : ℝ) (i : Fin r) :
    fourEigenIntraWeight a lam i =
      if i.val % 4 = 1 then -lam / (a i : ℝ)
      else if i.val % 4 = 3 then lam / (a i : ℝ) else 0 := rfl

/-- Reduced singleton-bag vertex weights `p^{(1)}_i` for `T₁`: `0` when `i.val % 4 ∈ {0, 1}` and
`lam` when `i.val % 4 ∈ {2, 3}`. -/
def fourEigenUnitWeight (lam : ℝ) (i : Fin r) : ℝ :=
  if i.val % 4 = 0 ∨ i.val % 4 = 1 then 0 else lam

theorem fourEigenUnitWeight_def (lam : ℝ) (i : Fin r) :
    fourEigenUnitWeight lam i = if i.val % 4 = 0 ∨ i.val % 4 = 1 then 0 else lam := rfl

@[simp, grind =] theorem fourEigenUnitWeight_apply (lam : ℝ) (i : Fin r) :
    fourEigenUnitWeight lam i = if i.val % 4 = 0 ∨ i.val % 4 = 1 then 0 else lam := rfl

/-- Count of isolated vertices receiving weight `0` under the mod-`4` reduction. -/
def fourEigenZeroIsoCount (a : Fin r → ℕ) : ℕ :=
  ∑ i : Fin r with i.val % 4 = 0 ∨ i.val % 4 = 3, (a i - 1)

theorem fourEigenZeroIsoCount_def (a : Fin r → ℕ) :
    fourEigenZeroIsoCount a = ∑ i : Fin r with i.val % 4 = 0 ∨ i.val % 4 = 3, (a i - 1) := rfl

/-- Count of isolated vertices receiving weight `lam` under the mod-`4` reduction. -/
def fourEigenLambdaIsoCount (a : Fin r → ℕ) : ℕ :=
  ∑ i : Fin r with i.val % 4 = 1 ∨ i.val % 4 = 2, (a i - 1)

theorem fourEigenLambdaIsoCount_def (a : Fin r → ℕ) :
    fourEigenLambdaIsoCount a = ∑ i : Fin r with i.val % 4 = 1 ∨ i.val % 4 = 2, (a i - 1) := rfl

/-- `fourEigenIntraWeight` vanishes on every `∪`-bag (`thresholdBagType false i.val = false`). -/
theorem fourEigenIntraWeight_eq_zero_of_bagType_false (a : Fin r → ℕ) (lam : ℝ)
    {i : Fin r} (hbag : thresholdBagType false i.val = false) :
    fourEigenIntraWeight a lam i = 0 := by
  have hnot : ¬ thresholdBagType false i.val = true := by simp [hbag]
  rw [thresholdBagType_false_eq_true_iff] at hnot
  have h1 : i.val % 4 ≠ 1 := by omega
  have h3 : i.val % 4 ≠ 3 := by omega
  simp [fourEigenIntraWeight_def, h1, h3]

/-- When `∀ i, 1 ≤ a i` and `lam ≠ 0`, `fourEigenIntraWeight` is nonzero on every `⊗`-bag. -/
theorem fourEigenIntraWeight_ne_zero_of_bagType_true {a : Fin r → ℕ}
    (ha : ∀ i : Fin r, 1 ≤ a i) {lam : ℝ} (hlam : lam ≠ 0) {i : Fin r}
    (hbag : thresholdBagType false i.val = true) :
    fourEigenIntraWeight a lam i ≠ 0 := by
  have hodd : i.val % 2 = 1 := thresholdBagType_false_eq_true_iff.mp hbag
  have hai : (a i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha i; omega)
  rcases (by omega : i.val % 4 = 1 ∨ i.val % 4 = 3) with h1 | h3
  · simp [fourEigenIntraWeight_def, h1, div_ne_zero (neg_ne_zero.mpr hlam) hai]
  · simp [fourEigenIntraWeight_def, h3, div_ne_zero hlam hai]

/-- Pattern membership criterion under the mod-`4` weights when `∀ i, 1 ≤ a i` and `lam ≠ 0`. -/
@[grind =] theorem fourEigenUniformThresholdMatrix_mem_symmPattern_iff {a : Fin r → ℕ}
    (ha : ∀ i : Fin r, 1 ≤ a i) {lam : ℝ} (hlam : lam ≠ 0) {εInter : Fin r → Fin r → ℝ} :
    uniformThresholdMatrix false a (fourEigenVertexWeight a lam) (fourEigenIntraWeight a lam)
        εInter ∈ (thresholdBagGraph false a).symmPattern ℝ ↔
      ∀ i j : Fin r, i < j → thresholdBagType false j.val = true → εInter i j ≠ 0 := by
  rw [uniformThresholdMatrix_mem_symmPattern_iff ha]
  exact and_iff_right fun i _ hbag ↦ fourEigenIntraWeight_ne_zero_of_bagType_true ha hlam hbag

/-- Under `∀ i, 1 ≤ a i`, reducing the mod-`4` weights yields `fourEigenUnitWeight`. -/
@[simp] theorem reducedVertexWeight_fourEigen {a : Fin r → ℕ} (ha : ∀ i : Fin r, 1 ≤ a i)
    (lam : ℝ) :
    reducedVertexWeight a (fourEigenVertexWeight a lam) (fourEigenIntraWeight a lam) =
      fourEigenUnitWeight lam := by
  ext i
  rw [reducedVertexWeight_eq_of_one_le (ha i), fourEigenVertexWeight_def, fourEigenIntraWeight_def,
    fourEigenUnitWeight_def]
  have hai : (a i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha i; omega)
  rcases (by omega : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3) with
      h0 | h1 | h2 | h3
  · simp [h0]
  · simp only [h1, Nat.one_ne_zero, ↓reduceIte, or_true]; field_simp; ring
  · simp [h2]
  · simp only [h3, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, or_self]; field_simp; ring

/-- Under `∀ i, 1 ≤ a i`, `fourEigenVertexWeight a lam i - fourEigenIntraWeight a lam i` equals `0`
for `i.val % 4 ∈ {0, 3}` and `lam` for `i.val % 4 ∈ {1, 2}`. -/
theorem fourEigenVertexWeight_sub_fourEigenIntraWeight {a : Fin r → ℕ}
    (ha : ∀ i : Fin r, 1 ≤ a i) (lam : ℝ) (i : Fin r) :
    fourEigenVertexWeight a lam i - fourEigenIntraWeight a lam i =
      if i.val % 4 = 0 ∨ i.val % 4 = 3 then 0 else lam := by
  rw [fourEigenVertexWeight_def, fourEigenIntraWeight_def]
  have hai : (a i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha i; omega)
  rcases (by omega : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3) with
      h0 | h1 | h2 | h3
  · simp [h0]
  · simp only [h1, Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte, or_self]; field_simp; ring
  · simp [h2]
  · simp [h3]

private lemma filter_not_mod_zero_or_three (r : ℕ) :
    Finset.univ.filter (fun i : Fin r ↦ ¬ (i.val % 4 = 0 ∨ i.val % 4 = 3)) =
      Finset.univ.filter (fun i : Fin r ↦ i.val % 4 = 1 ∨ i.val % 4 = 2) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma prod_pow_eq_pow_sum {M ι : Type*} [CommMonoid M] (s : Finset ι) (f : ι → ℕ)
    (x : M) : ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.prod_insert hnot, Finset.sum_insert hnot, ih, pow_add]

private lemma sum_replicate_eq {α ι : Type*} (s : Finset ι) (f : ι → ℕ) (x : α) :
    ∑ i ∈ s, Multiset.replicate (f i) x = Multiset.replicate (∑ i ∈ s, f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih, Multiset.replicate_add]

/-- Characteristic polynomial factorization under the mod-`4` weights (`∀ i, 1 ≤ a i`). -/
theorem charpoly_fourEigenUniformThresholdMatrix {a : Fin r → ℕ}
    (ha : ∀ i : Fin r, 1 ≤ a i) (lam : ℝ) (εInter : Fin r → Fin r → ℝ) :
    (uniformThresholdMatrix false a (fourEigenVertexWeight a lam) (fourEigenIntraWeight a lam)
        εInter).charpoly =
      (unitThresholdMatrix false (fourEigenUnitWeight lam)
          (reducedInterWeight a εInter)).charpoly *
        Polynomial.X ^ fourEigenZeroIsoCount a *
        (Polynomial.X - Polynomial.C lam) ^ fourEigenLambdaIsoCount a := by
  rw [charpoly_uniformThresholdMatrix_eq_reducedThresholdMatrix false ha _ _ εInter
      (fun i hbag ↦ fourEigenIntraWeight_eq_zero_of_bagType_false a lam hbag),
    reducedThresholdMatrix_def, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_uniformThresholdMatrix_one, reducedVertexWeight_fourEigen ha,
    Matrix.charpoly_diagonal, Fintype.prod_sigma, mul_assoc]
  congr 1; simp only [isolatedVertexWeight_apply]
  have hfactors :
      ∏ x : Fin r, ∏ _y : Fin (a x - 1),
          (Polynomial.X - Polynomial.C
            (fourEigenVertexWeight a lam x - fourEigenIntraWeight a lam x)) =
        ∏ x : Fin r,
          (if x.val % 4 = 0 ∨ x.val % 4 = 3 then Polynomial.X
            else Polynomial.X - Polynomial.C lam) ^ (a x - 1) := by
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      fourEigenVertexWeight_sub_fourEigenIntraWeight ha lam x]
    by_cases hx : x.val % 4 = 0 ∨ x.val % 4 = 3 <;> simp [hx]
  rw [hfactors, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun x : Fin r ↦ x.val % 4 = 0 ∨ x.val % 4 = 3), filter_not_mod_zero_or_three]
  congr 1
  · rw [fourEigenZeroIsoCount_def, ← prod_pow_eq_pow_sum _ (fun x : Fin r ↦ a x - 1)]
    exact Finset.prod_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
  · rw [fourEigenLambdaIsoCount_def, ← prod_pow_eq_pow_sum _ (fun x : Fin r ↦ a x - 1)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hnot : ¬ (x.val % 4 = 0 ∨ x.val % 4 = 3) := by
      have := (Finset.mem_filter.mp hx).2; omega
    simp [hnot]

/-- **Mod-`4` spectral reduction (root multiset, unit-matrix form)**: under `∀ i, 1 ≤ a i`, the
root multiset decomposes into the roots of `T₁` plus `fourEigenZeroIsoCount a` zeros and
`fourEigenLambdaIsoCount a` copies of `lam`. -/
theorem roots_charpoly_fourEigenUniformThresholdMatrix {a : Fin r → ℕ}
    (ha : ∀ i : Fin r, 1 ≤ a i) (lam : ℝ) (εInter : Fin r → Fin r → ℝ) :
    (uniformThresholdMatrix false a (fourEigenVertexWeight a lam) (fourEigenIntraWeight a lam)
        εInter).charpoly.roots =
      (unitThresholdMatrix false (fourEigenUnitWeight lam)
          (reducedInterWeight a εInter)).charpoly.roots +
        Multiset.replicate (fourEigenZeroIsoCount a) 0 +
        Multiset.replicate (fourEigenLambdaIsoCount a) lam := by
  rw [roots_charpoly_uniformThresholdMatrix_eq_unit false ha _ _ εInter
      (fun i hbag ↦ fourEigenIntraWeight_eq_zero_of_bagType_false a lam hbag),
    reducedVertexWeight_fourEigen ha, add_assoc]
  congr 1
  have hcongr :
      ∑ i : Fin r, Multiset.replicate (a i - 1)
          (fourEigenVertexWeight a lam i - fourEigenIntraWeight a lam i) =
        ∑ i : Fin r, Multiset.replicate (a i - 1)
          (if i.val % 4 = 0 ∨ i.val % 4 = 3 then (0 : ℝ) else lam) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [fourEigenVertexWeight_sub_fourEigenIntraWeight ha lam i]
  rw [hcongr, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin r ↦ i.val % 4 = 0 ∨ i.val % 4 = 3), filter_not_mod_zero_or_three]
  congr 1
  · rw [fourEigenZeroIsoCount_def, ← sum_replicate_eq _ (fun i : Fin r ↦ a i - 1) (0 : ℝ)]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  · rw [fourEigenLambdaIsoCount_def, ← sum_replicate_eq _ (fun i : Fin r ↦ a i - 1) lam]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hnot : ¬ (i.val % 4 = 0 ∨ i.val % 4 = 3) := by
      have := (Finset.mem_filter.mp hi).2; omega
    simp [hnot]

/-- **Mod-`4` spectral reduction (root multiset, bag-representation form `T₁`)**. -/
theorem roots_charpoly_fourEigenUniformThresholdMatrix_bag {a : Fin r → ℕ}
    (ha : ∀ i : Fin r, 1 ≤ a i) (lam : ℝ) (εInter : Fin r → Fin r → ℝ) :
    (uniformThresholdMatrix false a (fourEigenVertexWeight a lam) (fourEigenIntraWeight a lam)
        εInter).charpoly.roots =
      (uniformThresholdMatrix false (fun _ : Fin r ↦ 1) (fourEigenUnitWeight lam) 0
          (reducedInterWeight a εInter)).charpoly.roots +
        Multiset.replicate (fourEigenZeroIsoCount a) 0 +
        Multiset.replicate (fourEigenLambdaIsoCount a) lam := by
  rw [roots_charpoly_uniformThresholdMatrix_one]
  exact roots_charpoly_fourEigenUniformThresholdMatrix ha lam εInter

/-- **Mod-`4` operator-spectrum inclusion (unit-matrix form)**: every real eigenvalue lies in the
spectrum of `T₁` or in `{0, lam}`. -/
theorem spectrum_fourEigenUniformThresholdMatrix_subset {a : Fin r → ℕ}
    (ha : ∀ i : Fin r, 1 ≤ a i) (lam : ℝ) (εInter : Fin r → Fin r → ℝ) :
    spectrum ℝ (uniformThresholdMatrix false a (fourEigenVertexWeight a lam)
        (fourEigenIntraWeight a lam) εInter).mulVecLin ⊆
      spectrum ℝ (unitThresholdMatrix false (fourEigenUnitWeight lam)
          (reducedInterWeight a εInter)).mulVecLin ∪ {0, lam} := by
  intro μ hμ
  rw [Matrix.spectrum_real_mulVecLin_eq, Matrix.mem_spectrum_iff_mem_roots_charpoly,
    roots_charpoly_fourEigenUniformThresholdMatrix ha lam εInter, Multiset.mem_add,
    Multiset.mem_add] at hμ
  rcases hμ with (hT | h0) | h1
  · left; rwa [Matrix.spectrum_real_mulVecLin_eq, Matrix.mem_spectrum_iff_mem_roots_charpoly]
  · right; simp [(Multiset.mem_replicate.mp h0).2]
  · right; simp [(Multiset.mem_replicate.mp h1).2]

/-- **Mod-`4` operator-spectrum inclusion (bag-representation form `T₁`)**. -/
theorem spectrum_fourEigenUniformThresholdMatrix_subset_bag {a : Fin r → ℕ}
    (ha : ∀ i : Fin r, 1 ≤ a i) (lam : ℝ) (εInter : Fin r → Fin r → ℝ) :
    spectrum ℝ (uniformThresholdMatrix false a (fourEigenVertexWeight a lam)
        (fourEigenIntraWeight a lam) εInter).mulVecLin ⊆
      spectrum ℝ (uniformThresholdMatrix false (fun _ : Fin r ↦ 1) (fourEigenUnitWeight lam) 0
          (reducedInterWeight a εInter)).mulVecLin ∪ {0, lam} := by
  rw [spectrum_uniformThresholdMatrix_one]
  exact spectrum_fourEigenUniformThresholdMatrix_subset ha lam εInter

end FourEigenReduction

/-! ### 5. Single-Step Leaf-Relocation Reduction of Unit Threshold Matrices -/

section StepReduction
variable {m : ℕ}

/-- Effective edge weight between singleton bags `0` and `1`: `εInter 0 1` when bag `1` has `⊗`
type, and `0` when bag `1` has `∪` type. -/
def effectiveFirstEdgeWeight (startJoin : Bool) (εInter : Fin (m + 2) → Fin (m + 2) → ℝ) : ℝ :=
  if thresholdBagType startJoin 1 then εInter 0 1 else 0

theorem effectiveFirstEdgeWeight_def (startJoin : Bool)
    (εInter : Fin (m + 2) → Fin (m + 2) → ℝ) :
    effectiveFirstEdgeWeight startJoin εInter =
      if thresholdBagType startJoin 1 then εInter 0 1 else 0 := rfl

@[simp, grind =] theorem effectiveFirstEdgeWeight_false (εInter : Fin (m + 2) → Fin (m + 2) → ℝ) :
    effectiveFirstEdgeWeight false εInter = εInter 0 1 := by simp [effectiveFirstEdgeWeight_def]

@[simp, grind =] theorem effectiveFirstEdgeWeight_true (εInter : Fin (m + 2) → Fin (m + 2) → ℝ) :
    effectiveFirstEdgeWeight true εInter = 0 := by
  have hnot : ¬ thresholdBagType true 1 = true := by
    rw [thresholdBagType_true_eq_true_iff]; omega
  simp [effectiveFirstEdgeWeight_def, hnot]

/-- Under `thresholdBagType startJoin 1 = false → εInter 0 1 = 0`, `effectiveFirstEdgeWeight`
equals `εInter 0 1`. -/
theorem effectiveFirstEdgeWeight_eq_of_zero {startJoin : Bool}
    {εInter : Fin (m + 2) → Fin (m + 2) → ℝ}
    (h01 : thresholdBagType startJoin 1 = false → εInter 0 1 = 0) :
    effectiveFirstEdgeWeight startJoin εInter = εInter 0 1 := by
  rw [effectiveFirstEdgeWeight_def]
  cases hbag : thresholdBagType startJoin 1
  · exact (h01 hbag).symm
  · rfl

/-- Reduced vertex weights on `Fin (m + 1)` after relocating vertex `0` into bag `1`. -/
def stepUnitVertexWeight (startJoin : Bool) (p : Fin (m + 2) → ℝ)
    (εInter : Fin (m + 2) → Fin (m + 2) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (p 0 + effectiveFirstEdgeWeight startJoin εInter) (fun s : Fin m ↦ p s.succ.succ)

theorem stepUnitVertexWeight_def (startJoin : Bool) (p : Fin (m + 2) → ℝ)
    (εInter : Fin (m + 2) → Fin (m + 2) → ℝ) :
    stepUnitVertexWeight startJoin p εInter =
      Fin.cons (p 0 + effectiveFirstEdgeWeight startJoin εInter)
        (fun s : Fin m ↦ p s.succ.succ) := rfl

@[simp, grind =] theorem stepUnitVertexWeight_zero (startJoin : Bool) (p : Fin (m + 2) → ℝ)
    (εInter : Fin (m + 2) → Fin (m + 2) → ℝ) :
    stepUnitVertexWeight startJoin p εInter 0 = p 0 + effectiveFirstEdgeWeight startJoin εInter :=
  rfl

@[simp, grind =] theorem stepUnitVertexWeight_succ (startJoin : Bool) (p : Fin (m + 2) → ℝ)
    (εInter : Fin (m + 2) → Fin (m + 2) → ℝ) (s : Fin m) :
    stepUnitVertexWeight startJoin p εInter s.succ = p s.succ.succ := by
  simp [stepUnitVertexWeight_def]

/-- Reduced inter-bag weights on `Fin (m + 1)` after relocating vertex `0` into bag `1`. -/
noncomputable def stepUnitInterWeight
    (εInter : Fin (m + 2) → Fin (m + 2) → ℝ) : Fin (m + 1) → Fin (m + 1) → ℝ :=
  Fin.cases
    (Fin.cases 0 (fun t : Fin m ↦ Real.sqrt 2 * εInter 1 t.succ.succ))
    (fun s : Fin m ↦ Fin.cases 0 (fun t : Fin m ↦ εInter s.succ.succ t.succ.succ))

theorem stepUnitInterWeight_def (εInter : Fin (m + 2) → Fin (m + 2) → ℝ) :
    stepUnitInterWeight εInter =
      Fin.cases
        (Fin.cases 0 (fun t : Fin m ↦ Real.sqrt 2 * εInter 1 t.succ.succ))
        (fun s : Fin m ↦ Fin.cases 0 (fun t : Fin m ↦ εInter s.succ.succ t.succ.succ)) := rfl

@[simp, grind =] theorem stepUnitInterWeight_zero_right (εInter : Fin (m + 2) → Fin (m + 2) → ℝ)
    (i : Fin (m + 1)) : stepUnitInterWeight εInter i 0 = 0 := by
  refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [stepUnitInterWeight_def]

@[simp, grind =] theorem stepUnitInterWeight_zero_succ (εInter : Fin (m + 2) → Fin (m + 2) → ℝ)
    (t : Fin m) : stepUnitInterWeight εInter 0 t.succ = Real.sqrt 2 * εInter 1 t.succ.succ := by
  simp [stepUnitInterWeight_def]

@[simp, grind =] theorem stepUnitInterWeight_succ_succ (εInter : Fin (m + 2) → Fin (m + 2) → ℝ)
    (s t : Fin m) : stepUnitInterWeight εInter s.succ t.succ = εInter s.succ.succ t.succ.succ := by
  simp [stepUnitInterWeight_def]

private def stepRelocateBagSizes (m : ℕ) : Fin (m + 1) → ℕ := Fin.cons 2 (fun _ : Fin m ↦ 1)

private def stepRelocateEquiv (m : ℕ) :
    Fin (m + 2) ≃ Σ s : Fin (m + 1), Fin (stepRelocateBagSizes m s) where
  toFun := Fin.cases ⟨0, ⟨0, Nat.zero_lt_two⟩⟩
    (Fin.cases ⟨0, ⟨1, Nat.one_lt_two⟩⟩ (fun t : Fin m ↦ ⟨t.succ, ⟨0, Nat.zero_lt_one⟩⟩))
  invFun u := Fin.cases (motive := fun s ↦ Fin (stepRelocateBagSizes m s) → Fin (m + 2))
    (fun x ↦ if x.val = 0 then 0 else 1) (fun t _ ↦ t.succ.succ) u.1 u.2
  left_inv k := Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) k
  right_inv := by
    rintro ⟨s, x⟩; revert x; refine Fin.cases (fun x ↦ ?_) (fun _ x ↦ ?_) s
    · change Fin (2 : ℕ) at x; fin_cases x <;> rfl
    · change Fin (1 : ℕ) at x; fin_cases x; rfl

private lemma stepRelocateEquiv_zero (m : ℕ) :
    stepRelocateEquiv m 0 = ⟨0, ⟨0, Nat.zero_lt_two⟩⟩ := rfl

private lemma stepRelocateEquiv_one (m : ℕ) :
    stepRelocateEquiv m 1 = ⟨0, ⟨1, Nat.one_lt_two⟩⟩ := by
  change stepRelocateEquiv m (0 : Fin (m + 1)).succ = _; rfl

private lemma stepRelocateEquiv_succ_succ (t : Fin m) :
    stepRelocateEquiv m t.succ.succ = ⟨t.succ, ⟨0, Nat.zero_lt_one⟩⟩ := rfl

private lemma fin_add_two_cases {P : Fin (m + 2) → Prop}
    (h0 : P 0) (h1 : P 1) (hs : ∀ t : Fin m, P t.succ.succ) (i : Fin (m + 2)) : P i := by
  refine Fin.cases h0 (fun j ↦ Fin.cases ?_ hs j) i; simpa only [Fin.succ_zero_eq_one] using h1

private lemma thresholdBagType_not_eq_succ (startJoin : Bool) (i : ℕ) :
    thresholdBagType (!startJoin) i = thresholdBagType startJoin (i + 1) :=
  ((thresholdBagType_succ startJoin i).trans (not_thresholdBagType startJoin i)).symm

private def stepMergedInterWeight
    (εInter : Fin (m + 2) → Fin (m + 2) → ℝ) : Fin (m + 1) → Fin (m + 1) → ℝ :=
  Fin.cases
    (Fin.cases 0 (fun t : Fin m ↦ εInter 1 t.succ.succ))
    (fun s : Fin m ↦ Fin.cases 0 (fun t : Fin m ↦ εInter s.succ.succ t.succ.succ))

private lemma reindex_stepMergedUniformMatrix (startJoin : Bool)
    {p : Fin (m + 2) → ℝ} {εInter : Fin (m + 2) → Fin (m + 2) → ℝ}
    (hp : p 0 = p 1)
    (hε : ∀ j : Fin (m + 2), 1 < j.val → thresholdBagType startJoin j.val = true →
      εInter 0 j = εInter 1 j) :
    (uniformThresholdMatrix (!startJoin) (stepRelocateBagSizes m)
        (Fin.cons (p 0) (fun t : Fin m ↦ p t.succ.succ))
        (Fin.cons (effectiveFirstEdgeWeight startJoin εInter) (fun _ : Fin m ↦ 0))
        (stepMergedInterWeight εInter)).reindex
      (stepRelocateEquiv m).symm (stepRelocateEquiv m).symm =
      unitThresholdMatrix startJoin p εInter := by
  let M := uniformThresholdMatrix (!startJoin) (stepRelocateBagSizes m)
    (Fin.cons (p 0) (fun t : Fin m ↦ p t.succ.succ))
    (Fin.cons (effectiveFirstEdgeWeight startJoin εInter) (fun _ : Fin m ↦ 0))
    (stepMergedInterWeight εInter)
  let U := unitThresholdMatrix startJoin p εInter
  have hMs (x y) : M x y = M y x := (isSymm_uniformThresholdMatrix _ _ _ _ _).apply y x
  have hUs (x y) : U x y = U y x := (isSymm_unitThresholdMatrix _ _ _).apply y x
  have hMlt {s : Fin (m + 1)} (x : Fin (stepRelocateBagSizes m s)) {t : Fin m}
      (hst : s < t.succ) :
      M ⟨s, x⟩ ⟨t.succ, ⟨0, Nat.zero_lt_one⟩⟩ =
        if thresholdBagType startJoin t.succ.succ.val then
          stepMergedInterWeight εInter s t.succ else 0 := by
    have hlt : (⟨s, x⟩ : Σ k, Fin (stepRelocateBagSizes m k)).1 <
        (⟨t.succ, ⟨0, Nat.zero_lt_one⟩⟩ : Σ k, Fin (stepRelocateBagSizes m k)).1 := hst
    dsimp only [M]
    rw [uniformThresholdMatrix_apply_of_lt _ _ _ _ _ hlt, thresholdBagType_not_eq_succ,
      ← Fin.val_succ]
  have h01 : M (stepRelocateEquiv m 0) (stepRelocateEquiv m 1) = U 0 1 := by
    rw [stepRelocateEquiv_zero, stepRelocateEquiv_one]
    have hxy : (⟨0, Nat.zero_lt_two⟩ : Fin (stepRelocateBagSizes m 0)) ≠ ⟨1, Nat.one_lt_two⟩ :=
      Fin.ne_of_val_ne Nat.zero_ne_one
    have hval1 : (1 : Fin (m + 2)).val = 1 := by
      change ((0 : Fin (m + 1)).succ).val = 1; simp
    dsimp only [M, U]
    rw [uniformThresholdMatrix_apply_same_of_ne _ _ _ _ _ hxy,
      unitThresholdMatrix_apply_of_lt _ _ _ (by simp : (0 : Fin (m + 2)) < 1), Fin.val_zero,
      thresholdBagType_not_eq_succ, Fin.cons_zero, effectiveFirstEdgeWeight_def, hval1]
    cases thresholdBagType startJoin 1 <;> simp
  have h0t (t : Fin m) :
      M (stepRelocateEquiv m 0) (stepRelocateEquiv m t.succ.succ) = U 0 t.succ.succ := by
    rw [stepRelocateEquiv_zero, stepRelocateEquiv_succ_succ, hMlt _ (Fin.succ_pos t)]
    dsimp only [U, stepMergedInterWeight]
    rw [unitThresholdMatrix_apply_of_lt _ _ _ (Fin.succ_pos t.succ)]
    split_ifs with hb
    · exact (hε t.succ.succ (by simp) hb).symm
    · rfl
  have h1t (t : Fin m) :
      M (stepRelocateEquiv m 1) (stepRelocateEquiv m t.succ.succ) = U 1 t.succ.succ := by
    rw [stepRelocateEquiv_one, stepRelocateEquiv_succ_succ, hMlt _ (Fin.succ_pos t)]
    have hlt1 : (1 : Fin (m + 2)) < t.succ.succ := by
      rw [← Fin.succ_zero_eq_one]; exact Fin.succ_lt_succ_iff.mpr (Fin.succ_pos t)
    dsimp only [U, stepMergedInterWeight]; rw [unitThresholdMatrix_apply_of_lt _ _ _ hlt1]; rfl
  have hst (s t : Fin m) (hlt : s < t) :
      M (stepRelocateEquiv m s.succ.succ) (stepRelocateEquiv m t.succ.succ) =
        U s.succ.succ t.succ.succ := by
    rw [stepRelocateEquiv_succ_succ, stepRelocateEquiv_succ_succ,
      hMlt _ (Fin.succ_lt_succ_iff.mpr hlt)]
    dsimp only [U, stepMergedInterWeight]
    rw [unitThresholdMatrix_apply_of_lt _ _ _
      (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hlt))]
    rfl
  ext i j; change M (stepRelocateEquiv m i) (stepRelocateEquiv m j) = U i j
  refine fin_add_two_cases
    (P := fun i ↦ M (stepRelocateEquiv m i) (stepRelocateEquiv m j) = U i j)
    ?_ ?_ (fun s ↦ ?_) i
  · exact fin_add_two_cases
      (P := fun j ↦ M (stepRelocateEquiv m 0) (stepRelocateEquiv m j) = U 0 j)
      (by simp [M, U, stepRelocateEquiv_zero]) h01 h0t j
  · refine fin_add_two_cases
      (P := fun j ↦ M (stepRelocateEquiv m 1) (stepRelocateEquiv m j) = U 1 j)
      ?_ (by simp [M, U, stepRelocateEquiv_one, hp]) h1t j
    rw [hMs, hUs]; exact h01
  · refine fin_add_two_cases
      (P := fun j ↦ M (stepRelocateEquiv m s.succ.succ) (stepRelocateEquiv m j) = U s.succ.succ j)
      ?_ ?_ (fun t ↦ ?_) j
    · rw [hMs, hUs]; exact h0t s
    · rw [hMs, hUs]; exact h1t s
    · rcases lt_trichotomy s t with hlt | rfl | hgt
      · exact hst s t hlt
      · simp [M, U, stepRelocateEquiv_succ_succ]
      · rw [hMs, hUs]; exact hst t s hgt

/-- **Single-step unit-bag spectral reduction (characteristic polynomial)**: when `p 0 = p 1` and
bags `0` and `1` agree on edges toward all later `⊗`-bags, relocating vertex `0` into bag `1`
peels off `X - C (p 0 - effectiveFirstEdgeWeight startJoin εInter)`. -/
theorem charpoly_unitThresholdMatrix_step (startJoin : Bool)
    {p : Fin (m + 2) → ℝ} {εInter : Fin (m + 2) → Fin (m + 2) → ℝ} (hp : p 0 = p 1)
    (hε : ∀ j : Fin (m + 2), 1 < j.val → thresholdBagType startJoin j.val = true →
      εInter 0 j = εInter 1 j) :
    (unitThresholdMatrix startJoin p εInter).charpoly =
      (unitThresholdMatrix (!startJoin) (stepUnitVertexWeight startJoin p εInter)
          (stepUnitInterWeight εInter)).charpoly *
        (Polynomial.X - Polynomial.C (p 0 - effectiveFirstEdgeWeight startJoin εInter)) := by
  have ha : ∀ s : Fin (m + 1), 1 ≤ stepRelocateBagSizes m s :=
    Fin.cases (by simp [stepRelocateBagSizes]) (fun _ ↦ by simp [stepRelocateBagSizes])
  have hIntra : ∀ s : Fin (m + 1), thresholdBagType (!startJoin) s.val = false →
      (Fin.cons (effectiveFirstEdgeWeight startJoin εInter) (fun _ : Fin m ↦ 0) :
        Fin (m + 1) → ℝ) s = 0 := by
    refine Fin.cases (fun hbag ↦ ?_) (fun _ _ ↦ rfl)
    rw [Fin.val_zero, thresholdBagType_not_eq_succ] at hbag
    simp [effectiveFirstEdgeWeight_def, hbag]
  have hpRed :
      reducedVertexWeight (stepRelocateBagSizes m)
          (Fin.cons (p 0) (fun t : Fin m ↦ p t.succ.succ))
          (Fin.cons (effectiveFirstEdgeWeight startJoin εInter) (fun _ : Fin m ↦ 0)) =
        stepUnitVertexWeight startJoin p εInter := by
    ext s; refine Fin.cases ?_ (fun _ ↦ ?_) s <;> simp [stepRelocateBagSizes]
  have hεRed :
      reducedInterWeight (stepRelocateBagSizes m) (stepMergedInterWeight εInter) =
        stepUnitInterWeight εInter := by
    ext i j; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
      simp [stepRelocateBagSizes, stepMergedInterWeight]
  rw [← reindex_stepMergedUniformMatrix startJoin hp hε, Matrix.charpoly_reindex,
    charpoly_uniformThresholdMatrix_eq_reducedThresholdMatrix (!startJoin) ha _ _ _ hIntra,
    reducedThresholdMatrix_def, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_uniformThresholdMatrix_one, hpRed, hεRed, Matrix.charpoly_diagonal,
    Fintype.prod_sigma]
  congr 1; simp only [isolatedVertexWeight_apply]
  rw [Fin.prod_univ_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h0 : stepRelocateBagSizes m 0 - 1 = 1 := rfl
  have hs (s : Fin m) : stepRelocateBagSizes m s.succ - 1 = 0 := rfl
  rw [h0, pow_one, Fin.cons_zero, Fin.cons_zero, Finset.prod_eq_one (fun s _ ↦ by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hs, pow_zero]), mul_one]

/-- **Single-step unit-bag spectral reduction (root multiset)**. -/
theorem roots_charpoly_unitThresholdMatrix_step (startJoin : Bool)
    {p : Fin (m + 2) → ℝ} {εInter : Fin (m + 2) → Fin (m + 2) → ℝ} (hp : p 0 = p 1)
    (hε : ∀ j : Fin (m + 2), 1 < j.val → thresholdBagType startJoin j.val = true →
      εInter 0 j = εInter 1 j) :
    (unitThresholdMatrix startJoin p εInter).charpoly.roots =
      (unitThresholdMatrix (!startJoin) (stepUnitVertexWeight startJoin p εInter)
          (stepUnitInterWeight εInter)).charpoly.roots +
        {p 0 - effectiveFirstEdgeWeight startJoin εInter} := by
  have hne := mul_ne_zero
    (Matrix.charpoly_monic (unitThresholdMatrix (!startJoin)
      (stepUnitVertexWeight startJoin p εInter) (stepUnitInterWeight εInter))).ne_zero
    (Polynomial.monic_X_sub_C (p 0 - effectiveFirstEdgeWeight startJoin εInter)).ne_zero
  rw [charpoly_unitThresholdMatrix_step startJoin hp hε, Polynomial.roots_mul hne,
    Polynomial.roots_X_sub_C]

/-- **Single-step unit-bag spectral reduction (operator spectrum)**. -/
theorem spectrum_unitThresholdMatrix_step (startJoin : Bool)
    {p : Fin (m + 2) → ℝ} {εInter : Fin (m + 2) → Fin (m + 2) → ℝ} (hp : p 0 = p 1)
    (hε : ∀ j : Fin (m + 2), 1 < j.val → thresholdBagType startJoin j.val = true →
      εInter 0 j = εInter 1 j) :
    spectrum ℝ (unitThresholdMatrix startJoin p εInter).mulVecLin =
      insert (p 0 - effectiveFirstEdgeWeight startJoin εInter)
        (spectrum ℝ (unitThresholdMatrix (!startJoin) (stepUnitVertexWeight startJoin p εInter)
          (stepUnitInterWeight εInter)).mulVecLin) := by
  ext μ
  simp only [Matrix.mem_spectrum_real_mulVecLin_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_unitThresholdMatrix_step startJoin hp hε, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, or_comm]

/-- Characteristic-polynomial step reduction under
`thresholdBagType startJoin 1 = false → εInter 0 1 = 0`. -/
theorem charpoly_unitThresholdMatrix_step_of_zero (startJoin : Bool)
    {p : Fin (m + 2) → ℝ} {εInter : Fin (m + 2) → Fin (m + 2) → ℝ} (hp : p 0 = p 1)
    (hε : ∀ j : Fin (m + 2), 1 < j.val → thresholdBagType startJoin j.val = true →
      εInter 0 j = εInter 1 j)
    (h01 : thresholdBagType startJoin 1 = false → εInter 0 1 = 0) :
    (unitThresholdMatrix startJoin p εInter).charpoly =
      (unitThresholdMatrix (!startJoin) (stepUnitVertexWeight startJoin p εInter)
          (stepUnitInterWeight εInter)).charpoly *
        (Polynomial.X - Polynomial.C (p 0 - εInter 0 1)) := by
  rw [charpoly_unitThresholdMatrix_step startJoin hp hε, effectiveFirstEdgeWeight_eq_of_zero h01]

/-- Root-multiset step reduction under `thresholdBagType startJoin 1 = false → εInter 0 1 = 0`. -/
theorem roots_charpoly_unitThresholdMatrix_step_of_zero (startJoin : Bool)
    {p : Fin (m + 2) → ℝ} {εInter : Fin (m + 2) → Fin (m + 2) → ℝ} (hp : p 0 = p 1)
    (hε : ∀ j : Fin (m + 2), 1 < j.val → thresholdBagType startJoin j.val = true →
      εInter 0 j = εInter 1 j)
    (h01 : thresholdBagType startJoin 1 = false → εInter 0 1 = 0) :
    (unitThresholdMatrix startJoin p εInter).charpoly.roots =
      (unitThresholdMatrix (!startJoin) (stepUnitVertexWeight startJoin p εInter)
          (stepUnitInterWeight εInter)).charpoly.roots +
        {p 0 - εInter 0 1} := by
  rw [roots_charpoly_unitThresholdMatrix_step startJoin hp hε,
    effectiveFirstEdgeWeight_eq_of_zero h01]

/-- Operator-spectrum step reduction under
`thresholdBagType startJoin 1 = false → εInter 0 1 = 0`. -/
theorem spectrum_unitThresholdMatrix_step_of_zero (startJoin : Bool)
    {p : Fin (m + 2) → ℝ} {εInter : Fin (m + 2) → Fin (m + 2) → ℝ} (hp : p 0 = p 1)
    (hε : ∀ j : Fin (m + 2), 1 < j.val → thresholdBagType startJoin j.val = true →
      εInter 0 j = εInter 1 j)
    (h01 : thresholdBagType startJoin 1 = false → εInter 0 1 = 0) :
    spectrum ℝ (unitThresholdMatrix startJoin p εInter).mulVecLin =
      insert (p 0 - εInter 0 1)
        (spectrum ℝ (unitThresholdMatrix (!startJoin) (stepUnitVertexWeight startJoin p εInter)
          (stepUnitInterWeight εInter)).mulVecLin) := by
  rw [spectrum_unitThresholdMatrix_step startJoin hp hε, effectiveFirstEdgeWeight_eq_of_zero h01]

/-- Bag-representation (`uniformThresholdMatrix ... (fun _ ↦ 1)`) form of
`charpoly_unitThresholdMatrix_step`. -/
theorem charpoly_uniformThresholdMatrix_one_step (startJoin : Bool)
    {p εIntra : Fin (m + 2) → ℝ} {εInter : Fin (m + 2) → Fin (m + 2) → ℝ} (hp : p 0 = p 1)
    (hε : ∀ j : Fin (m + 2), 1 < j.val → thresholdBagType startJoin j.val = true →
      εInter 0 j = εInter 1 j) :
    (uniformThresholdMatrix startJoin (fun _ : Fin (m + 2) ↦ 1) p εIntra εInter).charpoly =
      (uniformThresholdMatrix (!startJoin) (fun _ : Fin (m + 1) ↦ 1)
          (stepUnitVertexWeight startJoin p εInter) 0 (stepUnitInterWeight εInter)).charpoly *
        (Polynomial.X - Polynomial.C (p 0 - effectiveFirstEdgeWeight startJoin εInter)) := by
  rw [charpoly_uniformThresholdMatrix_one, charpoly_uniformThresholdMatrix_one]
  exact charpoly_unitThresholdMatrix_step startJoin hp hε

/-- Bag-representation (`uniformThresholdMatrix ... (fun _ ↦ 1)`) form of
`roots_charpoly_unitThresholdMatrix_step`. -/
theorem roots_charpoly_uniformThresholdMatrix_one_step (startJoin : Bool)
    {p εIntra : Fin (m + 2) → ℝ} {εInter : Fin (m + 2) → Fin (m + 2) → ℝ} (hp : p 0 = p 1)
    (hε : ∀ j : Fin (m + 2), 1 < j.val → thresholdBagType startJoin j.val = true →
      εInter 0 j = εInter 1 j) :
    (uniformThresholdMatrix startJoin (fun _ : Fin (m + 2) ↦ 1) p εIntra εInter).charpoly.roots =
      (uniformThresholdMatrix (!startJoin) (fun _ : Fin (m + 1) ↦ 1)
          (stepUnitVertexWeight startJoin p εInter) 0
          (stepUnitInterWeight εInter)).charpoly.roots +
        {p 0 - effectiveFirstEdgeWeight startJoin εInter} := by
  rw [roots_charpoly_uniformThresholdMatrix_one, roots_charpoly_uniformThresholdMatrix_one]
  exact roots_charpoly_unitThresholdMatrix_step startJoin hp hε

/-- Bag-representation (`uniformThresholdMatrix ... (fun _ ↦ 1)`) form of
`spectrum_unitThresholdMatrix_step`. -/
theorem spectrum_uniformThresholdMatrix_one_step (startJoin : Bool)
    {p εIntra : Fin (m + 2) → ℝ} {εInter : Fin (m + 2) → Fin (m + 2) → ℝ} (hp : p 0 = p 1)
    (hε : ∀ j : Fin (m + 2), 1 < j.val → thresholdBagType startJoin j.val = true →
      εInter 0 j = εInter 1 j) :
    spectrum ℝ (uniformThresholdMatrix startJoin (fun _ : Fin (m + 2) ↦ 1)
        p εIntra εInter).mulVecLin =
      insert (p 0 - effectiveFirstEdgeWeight startJoin εInter)
        (spectrum ℝ (uniformThresholdMatrix (!startJoin) (fun _ : Fin (m + 1) ↦ 1)
          (stepUnitVertexWeight startJoin p εInter) 0 (stepUnitInterWeight εInter)).mulVecLin) := by
  rw [spectrum_uniformThresholdMatrix_one, spectrum_uniformThresholdMatrix_one]
  exact spectrum_unitThresholdMatrix_step startJoin hp hε

/-- Pattern preservation under single-step reduction on `unitThresholdMatrix`. -/
theorem stepUnitThresholdMatrix_mem_symmPattern {startJoin : Bool}
    {p : Fin (m + 2) → ℝ} {εInter : Fin (m + 2) → Fin (m + 2) → ℝ}
    (hM : unitThresholdMatrix startJoin p εInter ∈
      (thresholdSeqGraph (fun i : Fin (m + 2) ↦ thresholdBagType startJoin i.val)).symmPattern ℝ) :
    unitThresholdMatrix (!startJoin) (stepUnitVertexWeight startJoin p εInter)
        (stepUnitInterWeight εInter) ∈
      (thresholdSeqGraph
        (fun i : Fin (m + 1) ↦ thresholdBagType (!startJoin) i.val)).symmPattern ℝ := by
  rw [unitThresholdMatrix_mem_symmPattern_iff] at hM ⊢
  intro i j hij hbag
  revert hij hbag
  refine Fin.cases (fun h _ ↦ absurd h (Fin.not_lt_zero i)) (fun t hij' hbag ↦ ?_) j
  have hbag' : thresholdBagType startJoin t.succ.succ.val = true := by
    rwa [Fin.val_succ, ← thresholdBagType_not_eq_succ]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  revert hij'
  refine Fin.cases (fun _ ↦ ?_) (fun s hs ↦ ?_) i
  · rw [stepUnitInterWeight_zero_succ]
    have hlt1 : (1 : Fin (m + 2)) < t.succ.succ := by
      rw [← Fin.succ_zero_eq_one]; exact Fin.succ_lt_succ_iff.mpr (Fin.succ_pos t)
    exact mul_ne_zero hs2 (hM 1 t.succ.succ hlt1 hbag')
  · rw [stepUnitInterWeight_succ_succ]
    exact hM s.succ.succ t.succ.succ (Fin.succ_lt_succ_iff.mpr hs) hbag'

/-- Bag-representation pattern preservation counterpart of
`stepUnitThresholdMatrix_mem_symmPattern`. -/
theorem uniformThresholdMatrix_one_step_mem_symmPattern {startJoin : Bool}
    {p εIntra : Fin (m + 2) → ℝ} {εInter : Fin (m + 2) → Fin (m + 2) → ℝ}
    (hM : uniformThresholdMatrix startJoin (fun _ : Fin (m + 2) ↦ 1) p εIntra εInter ∈
      (thresholdBagGraph startJoin (fun _ : Fin (m + 2) ↦ 1)).symmPattern ℝ) :
    uniformThresholdMatrix (!startJoin) (fun _ : Fin (m + 1) ↦ 1)
        (stepUnitVertexWeight startJoin p εInter) 0 (stepUnitInterWeight εInter) ∈
      (thresholdBagGraph (!startJoin) (fun _ : Fin (m + 1) ↦ 1)).symmPattern ℝ := by
  rw [uniformThresholdMatrix_one_mem_symmPattern_iff] at hM ⊢
  exact stepUnitThresholdMatrix_mem_symmPattern hM

end StepReduction

/-! ### 6. Intended-Domain Non-Vacuity Benchmark (`0² 1³ 0² 1²`) -/

section Benchmark

private noncomputable def benchmarkInterWeight (i j : Fin 4) : ℝ :=
  (if i = 0 ∧ j = 1 then (1 : ℝ)
    else if (i = 0 ∨ i = 1) ∧ j = 3 then -(1 / 2 : ℝ)
    else if i = 2 ∧ j = 3 then -Real.sqrt 2 / 2
    else 0) / Real.sqrt (((![2, 3, 2, 2] : Fin 4 → ℕ) i : ℝ) * ((![2, 3, 2, 2] : Fin 4 → ℕ) j : ℝ))

/-- Joint non-vacuity and exact eigenvalue benchmark on the `9`-vertex `4`-bag threshold graph
`0² 1³ 0² 1²`, exhibiting `M ∈ (thresholdBagGraph false ![2, 3, 2, 2]).symmPattern ℝ` with exact
root multiset `{-1, 0, 0, 0, 1, 1, 1, 1, 2}` and operator spectrum `{-1, 0, 1, 2}`. -/
theorem exists_mem_symmPattern_thresholdBagGraph_fourBag_benchmark :
    ∃ M ∈ (thresholdBagGraph false ![2, 3, 2, 2]).symmPattern ℝ,
      M.charpoly.roots = {-1, 0, 0, 0, 1, 1, 1, 1, 2} ∧
        spectrum ℝ M.mulVecLin = {-1, 0, 1, 2} := by
  let bags : Fin 4 → ℕ := ![2, 3, 2, 2]
  have ha : ∀ i : Fin 4, 1 ≤ bags i := fun i ↦ by fin_cases i <;> decide
  let w₁ : Fin 4 → Fin 4 → ℝ := reducedInterWeight bags benchmarkInterWeight
  have hw1_eq (i j : Fin 4) : w₁ i j = if i = 0 ∧ j = 1 then (1 : ℝ)
      else if (i = 0 ∨ i = 1) ∧ j = 3 then -(1 / 2 : ℝ)
      else if i = 2 ∧ j = 3 then -Real.sqrt 2 / 2 else 0 :=
    mul_div_cancel₀ _
      (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (ha i)) (Nat.cast_pos.mpr (ha j)))).ne'
  have hpat : uniformThresholdMatrix false bags (fourEigenVertexWeight bags 1)
      (fourEigenIntraWeight bags 1) benchmarkInterWeight ∈
      (thresholdBagGraph false bags).symmPattern ℝ := by
    rw [fourEigenUniformThresholdMatrix_mem_symmPattern_iff ha one_ne_zero]
    intro i j hij hbag
    refine div_ne_zero ?_
      (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (ha i)) (Nat.cast_pos.mpr (ha j)))).ne'
    fin_cases i <;> fin_cases j <;> simp_all
  let p₁ : Fin 4 → ℝ := fourEigenUnitWeight 1
  have hp1 : p₁ 0 = p₁ 1 := rfl
  have hw1 : ∀ j : Fin 4, 1 < j.val → thresholdBagType false j.val = true → w₁ 0 j = w₁ 1 j := by
    intro j hj hbag; rw [hw1_eq, hw1_eq]; fin_cases j <;> simp_all
  let p₂ : Fin 3 → ℝ := stepUnitVertexWeight false p₁ w₁
  let w₂ : Fin 3 → Fin 3 → ℝ := stepUnitInterWeight w₁
  have hp2_0 : p₂ 0 = 1 := by simp [p₂, p₁, hw1_eq 0 1]
  have hp2_1 : p₂ 1 = 1 := by
    change stepUnitVertexWeight false p₁ w₁ (Fin.succ 0) = 1
    rw [stepUnitVertexWeight_succ]; simp [p₁]
  have hw2 : ∀ j : Fin 3, 1 < j.val → thresholdBagType true j.val = true → w₂ 0 j = w₂ 1 j := by
    intro j hj _; fin_cases j
    · simp at hj
    · simp at hj
    · change stepUnitInterWeight w₁ 0 (Fin.succ 1) =
        stepUnitInterWeight w₁ (Fin.succ 0) (Fin.succ 1)
      rw [stepUnitInterWeight_zero_succ, stepUnitInterWeight_succ_succ]
      change Real.sqrt 2 * w₁ 1 3 = w₁ 2 3
      rw [hw1_eq 1 3, hw1_eq 2 3]; norm_num; ring
  let p₃ : Fin 2 → ℝ := stepUnitVertexWeight true p₂ w₂
  let w₃ : Fin 2 → Fin 2 → ℝ := stepUnitInterWeight w₂
  have hp3_0 : p₃ 0 = 1 := by simp [p₃, hp2_0]
  have hp3_1 : p₃ 1 = 1 := by
    change stepUnitVertexWeight true p₂ w₂ (Fin.succ 0) = 1
    rw [stepUnitVertexWeight_succ]
    change stepUnitVertexWeight false p₁ w₁ (Fin.succ 1) = 1
    rw [stepUnitVertexWeight_succ]; simp [p₁]
  have hw3 : ∀ j : Fin 2, 1 < j.val → thresholdBagType false j.val = true → w₃ 0 j = w₃ 1 j := by
    intro j hj; omega
  have hw3_01 : w₃ 0 1 = -1 := by
    change stepUnitInterWeight w₂ 0 (Fin.succ 0) = -1
    rw [stepUnitInterWeight_zero_succ]
    change Real.sqrt 2 * stepUnitInterWeight w₁ (Fin.succ 0) (Fin.succ 1) = -1
    rw [stepUnitInterWeight_succ_succ]; change Real.sqrt 2 * w₁ 2 3 = -1
    rw [hw1_eq 2 3]; norm_num
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  let p₄ : Fin 1 → ℝ := stepUnitVertexWeight false p₃ w₃
  let w₄ : Fin 1 → Fin 1 → ℝ := stepUnitInterWeight w₃
  have hp4_0 : p₄ 0 = 0 := by simp [p₄, hp3_0, hw3_01]
  have hroots4 : (unitThresholdMatrix true p₄ w₄).charpoly.roots = {0} := by
    have hdiag : unitThresholdMatrix true p₄ w₄ = Matrix.diagonal (fun _ : Fin 1 ↦ (0 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [hp4_0]
    rw [hdiag, Matrix.charpoly_diagonal]; simp
  have hroots1 : (unitThresholdMatrix false p₁ w₁).charpoly.roots = {-1, 0, 1, 2} := by
    rw [roots_charpoly_unitThresholdMatrix_step false hp1 hw1]
    change (unitThresholdMatrix true p₂ w₂).charpoly.roots + _ = _
    rw [roots_charpoly_unitThresholdMatrix_step true (hp2_0.trans hp2_1.symm) hw2]
    change (unitThresholdMatrix false p₃ w₃).charpoly.roots + _ + _ = _
    rw [roots_charpoly_unitThresholdMatrix_step false (hp3_0.trans hp3_1.symm) hw3]
    change (unitThresholdMatrix true p₄ w₄).charpoly.roots + _ + _ + _ = _
    rw [hroots4]
    have hv1 : p₁ 0 - effectiveFirstEdgeWeight false w₁ = -1 := by simp [p₁, hw1_eq 0 1]
    have hv2 : p₂ 0 - effectiveFirstEdgeWeight true w₂ = 1 := by simp [hp2_0]
    have hv3 : p₃ 0 - effectiveFirstEdgeWeight false w₃ = 2 := by simp [hp3_0, hw3_01]; norm_num
    rw [hv1, hv2, hv3]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hz : fourEigenZeroIsoCount bags = 2 := by decide
  have hl : fourEigenLambdaIsoCount bags = 3 := by decide
  let M := uniformThresholdMatrix false bags
    (fourEigenVertexWeight bags 1) (fourEigenIntraWeight bags 1) benchmarkInterWeight
  have hrootsM : M.charpoly.roots = {-1, 0, 0, 0, 1, 1, 1, 1, 2} := by
    rw [roots_charpoly_fourEigenUniformThresholdMatrix ha 1 benchmarkInterWeight, hz, hl]
    change (unitThresholdMatrix false p₁ w₁).charpoly.roots + _ + _ = _
    rw [hroots1]
    simp only [Multiset.insert_eq_cons, Multiset.replicate_succ, Multiset.replicate_zero,
      ← Multiset.singleton_add, add_zero]
    ac_rfl
  refine ⟨M, hpat, hrootsM, ?_⟩
  ext μ
  rw [Matrix.spectrum_real_mulVecLin_eq, Matrix.mem_spectrum_iff_mem_roots_charpoly, hrootsM]
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end Benchmark

end Papers.arxiv_2505_13024
