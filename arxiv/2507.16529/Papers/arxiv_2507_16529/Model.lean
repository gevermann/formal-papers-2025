module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, and Urbashi Mitra, "Bayesian causal
discovery: Posterior concentration and optimal detection", arXiv:2507.16529,
https://arxiv.org/abs/2507.16529. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_16529/README.md. -/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bayesian Linear Causal Models: DAG Space, Nilpotency, and Identifiability

Formalization of the linear Gaussian structural equation model (SEM), DAG parameterization,
nilpotency, unipotent invertibility, Peters–Bühlmann equal-variance identifiability, and causal
minimality from Section 2.1 of Lungu, Shaska, Kontoyiannis, and Mitra (`arXiv:2507.16529`).

## Main declarations

- **DAG space & matrix parameterization**: `CausalDAG`, `CausalDAG.EdgeIdx`,
  `CausalDAG.ParentIdx`, `CausalDAG.edgeCount`, `CausalDAG.parentCount`,
  `CausalDAG.sigmaParentIdxEquivEdgeIdx`, `CausalDAG.weightSpaceEquiv`, `CausalDAG.adjMatrix`,
  `CausalDAG.semMatrix`, `CausalDAG.parentVec`, `CausalDAG.weightMatrix`, `CausalDAG.IsMaximal`,
  `CausalDAG.isMaximal_iff_forall_adj_or_adj_symm`,
  `CausalDAG.not_isMaximal_iff_exists_single_edge_super`, `CausalDAG.two_le_card_of_two_le`.
- **Nilpotency & unipotent invertibility**: `pow_card_eq_zero_of_supported`,
  `isNilpotent_of_supported`, `isUnit_one_sub_of_supported`,
  `inv_one_sub_eq_geom_sum_of_supported`, `det_one_sub_eq_one_of_supported`,
  `CausalDAG.inv_one_sub_adjMatrix_apply_eq_natCast`.
- **Gaussian SEM law & identifiability**: `semCov`, `semLaw`, `posDef_semCov`, `det_semCov`,
  `map_inv_one_sub_multivariateGaussian_eq_semLaw`, `hasLaw_sem_solution`, `sem_solution_eq`,
  `eq_of_semLaw_eq`, `IsCausallyMinimal`, `isCausallyMinimal_iff_forall_ne_zero`.

## Source correspondence

- `\label{sec:intro}` (Section 2.1): `CausalDAG`, `CausalDAG.adjMatrix`,
  `CausalDAG.semMatrix`, `CausalDAG.parentVec`, `CausalDAG.weightMatrix`,
  `semLaw`, `eq_of_semLaw_eq`, `IsCausallyMinimal`, `isCausallyMinimal_iff_forall_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_16529

noncomputable section

open Digraph MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. DAG Space $\mathcal{G}_d$ and Matrix Parameterization -/

/-- The finite space of directed acyclic graphs (DAGs) on `Fin d` vertices. -/
abbrev CausalDAG (d : ℕ) : Type := {D : Digraph (Fin d) // D.IsAcyclic}

namespace CausalDAG

section Basic

variable {d : ℕ}

/-- Scoped `Fintype` instance on `CausalDAG d`. -/
scoped instance instFintype (d : ℕ) : Fintype (CausalDAG d) := by classical exact Subtype.fintype _
/-- Scoped `DecidableEq` instance on `CausalDAG d`. -/
scoped instance instDecidableEq (d : ℕ) : DecidableEq (CausalDAG d) := Classical.decEq _
/-- Scoped `Inhabited` instance on `CausalDAG d` (empty DAG). -/
scoped instance instInhabited (d : ℕ) : Inhabited (CausalDAG d) := ⟨⟨⊥, isAcyclic_bot⟩⟩
/-- Scoped `Bot` instance on `CausalDAG d` (empty DAG). -/
scoped instance instBot (d : ℕ) : Bot (CausalDAG d) := ⟨⟨⊥, isAcyclic_bot⟩⟩
/-- Scoped `OrderBot` instance on `CausalDAG d`. -/
scoped instance instOrderBot (d : ℕ) : OrderBot (CausalDAG d) where
  bot := ⊥
  bot_le _ _ _ h := False.elim h

/-- Extensionality for `CausalDAG d` in terms of directed adjacency. -/
@[scoped ext]
theorem ext {D₁ D₂ : CausalDAG d} (h : ∀ i j, D₁.1.Adj i j ↔ D₂.1.Adj i j) : D₁ = D₂ :=
  Subtype.ext (Digraph.ext (funext₂ fun i j ↦ propext (h i j)))

/-- Spanning-subdigraph inclusion characterization on `CausalDAG d`. -/
theorem le_iff {D₁ D₂ : CausalDAG d} : D₁ ≤ D₂ ↔ ∀ i j, D₁.1.Adj i j → D₂.1.Adj i j :=
  ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h _ _ hij⟩

/-- Strict spanning-subdigraph inclusion characterization on `CausalDAG d`. -/
theorem lt_iff {D₁ D₂ : CausalDAG d} :
    D₁ < D₂ ↔ D₁ ≤ D₂ ∧ ∃ i j, ¬ D₁.1.Adj i j ∧ D₂.1.Adj i j := by
  rw [lt_iff_le_and_ne]
  refine and_congr_right fun hle ↦ ⟨fun hne ↦ ?_, fun ⟨i, j, h1, h2⟩ heq ↦ h1 (heq ▸ h2)⟩
  by_contra hnone
  push Not at hnone
  exact hne (ext fun i j ↦ ⟨fun h ↦ hle h, fun h ↦ by by_contra h1; exact hnone i j h1 h⟩)

/-- The finite universe `Finset.univ : Finset (CausalDAG d)` is nonempty for every `d`. -/
theorem univ_nonempty (d : ℕ) : (Finset.univ : Finset (CausalDAG d)).Nonempty :=
  ⟨default, Finset.mem_univ _⟩

/-- The type of directed edges of `D`, indexed as `(child, parent)` pairs `(j, i)` with
`D.1.Adj i j` to match the row-child, column-parent matrix convention. -/
abbrev EdgeIdx (D : CausalDAG d) : Type := {e : Fin d × Fin d // D.1.Adj e.2 e.1}

/-- The type of parent vertices of `j` in `D`. -/
abbrev ParentIdx (D : CausalDAG d) (j : Fin d) : Type := {i : Fin d // D.1.Adj i j}

/-- Scoped `Fintype` instance on `D.EdgeIdx`. -/
scoped instance instFintypeEdgeIdx (D : CausalDAG d) : Fintype D.EdgeIdx := by
  classical exact Subtype.fintype _

/-- Scoped `Fintype` instance on `D.ParentIdx j`. -/
scoped instance instFintypeParentIdx (D : CausalDAG d) (j : Fin d) : Fintype (D.ParentIdx j) := by
  classical exact Subtype.fintype _

/-- The number of directed edges of `D`. -/
def edgeCount (D : CausalDAG d) : ℕ := D.1.arcCount

/-- Definitional equality for `CausalDAG.edgeCount`. -/
lemma edgeCount_def (D : CausalDAG d) : D.edgeCount = D.1.arcCount := rfl

/-- The number of parents of vertex `j` in `D`. -/
def parentCount (D : CausalDAG d) (j : Fin d) : ℕ := D.1.inDegree j

/-- Definitional equality for `CausalDAG.parentCount`. -/
lemma parentCount_def (D : CausalDAG d) (j : Fin d) : D.parentCount j = D.1.inDegree j := rfl

/-- `D.parentCount j` equals the cardinality of `D.ParentIdx j`. -/
theorem parentCount_eq_card_parentIdx (D : CausalDAG d) (j : Fin d) :
    D.parentCount j = Fintype.card (D.ParentIdx j) := by
  classical
  rw [parentCount_def, D.1.inDegree_eq_card_filter, Fintype.card_subtype]

/-- Summing `D.parentCount j` over all vertices recovers `D.edgeCount`. -/
theorem sum_parentCount_eq_edgeCount (D : CausalDAG d) :
    ∑ j : Fin d, D.parentCount j = D.edgeCount :=
  D.1.sum_inDegree_eq_arcCount

/-- The cardinality of `D.EdgeIdx` equals `D.edgeCount`. -/
theorem card_edgeIdx_eq_edgeCount (D : CausalDAG d) : Fintype.card D.EdgeIdx = D.edgeCount := by
  classical
  rw [edgeCount_def, D.1.arcCount_eq_card_filter, Fintype.card_subtype]
  refine Finset.card_bij (fun e _ ↦ (e.2, e.1)) (fun e he ↦ ?_) (fun a _ b _ h ↦ ?_)
    (fun p hp ↦ ⟨(p.2, p.1), by simpa using hp, rfl⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he
  · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- Canonical bijection between node-grouped parent indices `(j : Fin d) × D.ParentIdx j` and
global edge indices `D.EdgeIdx`. -/
def sigmaParentIdxEquivEdgeIdx (D : CausalDAG d) : (Σ j : Fin d, D.ParentIdx j) ≃ D.EdgeIdx where
  toFun p := ⟨(p.1, p.2.1), p.2.2⟩
  invFun e := ⟨e.1.1, ⟨e.1.2, e.2⟩⟩
  left_inv p := by rcases p with ⟨j, ⟨i, h⟩⟩; rfl
  right_inv e := by rcases e with ⟨⟨j, i⟩, h⟩; rfl

@[simp]
theorem sigmaParentIdxEquivEdgeIdx_apply (D : CausalDAG d) (p : Σ j : Fin d, D.ParentIdx j) :
    D.sigmaParentIdxEquivEdgeIdx p = ⟨(p.1, p.2.1), p.2.2⟩ := rfl

@[simp]
theorem sigmaParentIdxEquivEdgeIdx_symm_apply (D : CausalDAG d) (e : D.EdgeIdx) :
    D.sigmaParentIdxEquivEdgeIdx.symm e = ⟨e.1.1, ⟨e.1.2, e.2⟩⟩ := rfl

/-- Canonical equivalence between node-wise edge weights and global edge weights on `D`. -/
def weightSpaceEquiv (D : CausalDAG d) :
    ((j : Fin d) → D.ParentIdx j → ℝ) ≃ (D.EdgeIdx → ℝ) where
  toFun w e := w e.1.1 ⟨e.1.2, e.2⟩
  invFun g j p := g ⟨(j, p.1), p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem weightSpaceEquiv_apply (D : CausalDAG d) (w : ∀ j, D.ParentIdx j → ℝ) (e : D.EdgeIdx) :
    D.weightSpaceEquiv w e = w e.1.1 ⟨e.1.2, e.2⟩ := rfl

@[simp]
theorem weightSpaceEquiv_symm_apply (D : CausalDAG d) (g : D.EdgeIdx → ℝ) (j : Fin d)
    (p : D.ParentIdx j) :
    D.weightSpaceEquiv.symm g j p = g ⟨(j, p.1), p.2⟩ := rfl

/-- The `(0, 1)`-adjacency matrix `S` of `D`, where `S j i = 1` iff `i → j` in `D`. -/
def adjMatrix (D : CausalDAG d) : Matrix (Fin d) (Fin d) ℝ := by
  classical exact Matrix.of fun j i ↦ if D.1.Adj i j then 1 else 0

/-- Definitional equality for `CausalDAG.adjMatrix`. -/
lemma adjMatrix_def (D : CausalDAG d) [DecidableRel D.1.Adj] :
    D.adjMatrix = Matrix.of fun j i ↦ if D.1.Adj i j then 1 else 0 := by
  classical ext j i; simp only [adjMatrix, Matrix.of_apply]; split_ifs <;> rfl

/-- Entry evaluation of `CausalDAG.adjMatrix`. -/
@[simp]
theorem adjMatrix_apply (D : CausalDAG d) [DecidableRel D.1.Adj] (j i : Fin d) :
    D.adjMatrix j i = if D.1.Adj i j then 1 else 0 := by
  rw [adjMatrix_def, Matrix.of_apply]

theorem adjMatrix_apply_of_adj {D : CausalDAG d} {j i : Fin d} (h : D.1.Adj i j) :
    D.adjMatrix j i = 1 := by classical simp [adjMatrix, h]

theorem adjMatrix_apply_of_not_adj {D : CausalDAG d} {j i : Fin d} (h : ¬ D.1.Adj i j) :
    D.adjMatrix j i = 0 := by classical simp [adjMatrix, h]

theorem adjMatrix_ne_zero_iff {D : CausalDAG d} {j i : Fin d} :
    D.adjMatrix j i ≠ 0 ↔ D.1.Adj i j := by
  classical
  simp only [adjMatrix, Matrix.of_apply, ne_eq]
  split_ifs with h <;> simp [h]

/-- The weighted structural equation matrix `m(S, w)` associated to `D` and parent weights `w`,
having entry `w j ⟨i, h⟩` at `(j, i)` whenever `D.1.Adj i j` and `0` otherwise. -/
def semMatrix (D : CausalDAG d) (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := by
  classical exact Matrix.of fun j i ↦ if h : D.1.Adj i j then w j ⟨i, h⟩ else 0

/-- Definitional equality for `CausalDAG.semMatrix`. -/
lemma semMatrix_def (D : CausalDAG d) (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    D.semMatrix w = by
      classical exact Matrix.of fun j i ↦ if h : D.1.Adj i j then w j ⟨i, h⟩ else 0 := rfl

@[simp]
theorem semMatrix_apply_of_adj {D : CausalDAG d} (w : ∀ j : Fin d, D.ParentIdx j → ℝ)
    {j i : Fin d} (h : D.1.Adj i j) : D.semMatrix w j i = w j ⟨i, h⟩ := by
  classical simp [semMatrix_def, h]

@[simp]
theorem semMatrix_apply_of_not_adj {D : CausalDAG d} (w : ∀ j : Fin d, D.ParentIdx j → ℝ)
    {j i : Fin d} (h : ¬ D.1.Adj i j) : D.semMatrix w j i = 0 := by
  classical simp [semMatrix_def, h]

/-- Setting all edge weights to `1` recovers `D.adjMatrix`. -/
@[simp]
theorem semMatrix_ones (D : CausalDAG d) : D.semMatrix (fun _ _ ↦ 1) = D.adjMatrix := by
  classical
  ext j i
  by_cases h : D.1.Adj i j
  · rw [semMatrix_apply_of_adj _ h, adjMatrix_apply_of_adj h]
  · rw [semMatrix_apply_of_not_adj _ h, adjMatrix_apply_of_not_adj h]

/-- Every nonzero entry of `D.semMatrix w` is supported on an arc of `D`. -/
theorem semMatrix_supported (D : CausalDAG d) (w : ∀ j : Fin d, D.ParentIdx j → ℝ)
    {j i : Fin d} (h : D.semMatrix w j i ≠ 0) : D.1.Adj i j := by
  by_contra hnot
  exact h (semMatrix_apply_of_not_adj w hnot)

/-- The map `w ↦ D.semMatrix w` is injective on weights. -/
theorem semMatrix_injective (D : CausalDAG d) : Function.Injective D.semMatrix := by
  intro w₁ w₂ heq
  funext j p
  have h := congrFun (congrFun heq j) p.1
  rwa [semMatrix_apply_of_adj w₁ p.2, semMatrix_apply_of_adj w₂ p.2] at h

/-- Every matrix supported on the arcs of `D` arises as `D.semMatrix w` for a unique weight
assignment `w`. -/
theorem exists_semMatrix_eq_of_supported {D : CausalDAG d} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) : ∃ w, D.semMatrix w = A := by
  refine ⟨fun j p ↦ A j p.1, ?_⟩
  ext j i
  by_cases hij : D.1.Adj i j
  · exact semMatrix_apply_of_adj _ hij
  · rw [semMatrix_apply_of_not_adj _ hij]
    by_contra hne
    exact hij (hA j i (Ne.symm hne))

/-- The parent subvector `P_j(S, x)` consisting of coordinates `x i` with `D.1.Adj i j`. -/
def parentVec (D : CausalDAG d) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (D.ParentIdx j) :=
  WithLp.toLp 2 fun p : D.ParentIdx j ↦ x p.1

/-- Definitional equality for `CausalDAG.parentVec`. -/
lemma parentVec_def (D : CausalDAG d) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    D.parentVec j x = WithLp.toLp 2 fun p : D.ParentIdx j ↦ x p.1 := rfl

/-- Coordinate evaluation of `CausalDAG.parentVec`. -/
@[simp, grind =]
theorem parentVec_apply (D : CausalDAG d) (j : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (p : D.ParentIdx j) : D.parentVec j x p = x p.1 := rfl

@[fun_prop]
theorem continuous_parentVec (D : CausalDAG d) (j : Fin d) : Continuous (D.parentVec j) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ EuclideanSpace.proj p.1 |>.continuous)

@[fun_prop]
theorem measurable_parentVec (D : CausalDAG d) (j : Fin d) : Measurable (D.parentVec j) :=
  (D.continuous_parentVec j).measurable

/-- The block-row weight matrix `M(S, x)` whose `j`-th row places `P_j(S, x)ᵀ` in the `j`-th
parent block and `0` elsewhere. -/
def weightMatrix (D : CausalDAG d) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Σ j : Fin d, D.ParentIdx j) ℝ :=
  Matrix.of fun j c ↦ if c.1 = j then x c.2.1 else 0

/-- Definitional equality for `CausalDAG.weightMatrix`. -/
lemma weightMatrix_def (D : CausalDAG d) (x : EuclideanSpace ℝ (Fin d)) :
    D.weightMatrix x = Matrix.of fun j c ↦ if c.1 = j then x c.2.1 else 0 := rfl

/-- Entry evaluation of `CausalDAG.weightMatrix`. -/
@[simp, grind =]
theorem weightMatrix_apply (D : CausalDAG d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (c : Σ k : Fin d, D.ParentIdx k) :
    D.weightMatrix x j c = if c.1 = j then x c.2.1 else 0 := rfl

/-- Coordinate form of `m(S, w) *ᵥ x`: the `j`-th coordinate equals `∑ p, w j p * x p.1`. -/
theorem semMatrix_mulVec_apply (D : CausalDAG d) (w : ∀ j : Fin d, D.ParentIdx j → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ((D.semMatrix w).mulVec x.ofLp) j = ∑ p : D.ParentIdx j, w j p * x p.1 := by
  classical
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.filter fun i : Fin d ↦ D.1.Adj i j))]
  · refine Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.mp hi).2⟩ : D.ParentIdx j))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun p _ ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
      fun i hi ↦ ?_
    rw [semMatrix_apply_of_adj w (Finset.mem_filter.mp hi).2]
  · intro i _ hi
    rw [Finset.mem_filter, not_and] at hi
    rw [semMatrix_apply_of_not_adj w (hi (Finset.mem_univ i)), zero_mul]

/-- Linear-map coordinate form of `m(S, w) x` as the inner product `⟪w(j), P_j(S, x)⟫`. -/
theorem semMatrix_toEuclideanLin_apply (D : CausalDAG d) (w : ∀ j : Fin d, D.ParentIdx j → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ((D.semMatrix w).toEuclideanLin x) j = ⟪WithLp.toLp 2 (w j), D.parentVec j x⟫ := by
  have hmul : ((D.semMatrix w).toEuclideanLin x).ofLp = (D.semMatrix w).mulVec x.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (D.semMatrix w) x
  change ((D.semMatrix w).toEuclideanLin x).ofLp j = _
  rw [hmul, semMatrix_mulVec_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, parentVec_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by
    change w j p * x.ofLp p.1 = x.ofLp p.1 * w j p
    ring

/-- Matrix identity `m(S, w) x = M(S, x) w` in vector coordinates. -/
theorem semMatrix_mulVec_eq_weightMatrix_mulVec (D : CausalDAG d)
    (w : ∀ j : Fin d, D.ParentIdx j → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (D.semMatrix w).mulVec x.ofLp = (D.weightMatrix x).mulVec (fun c ↦ w c.1 c.2) := by
  ext j
  rw [semMatrix_mulVec_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sigma (f := fun c : Σ k : Fin d, D.ParentIdx k ↦ D.weightMatrix x j c * w c.1 c.2)]
  have hsum : ∀ k : Fin d, k ≠ j →
      ∑ p : D.ParentIdx k, D.weightMatrix x j ⟨k, p⟩ * w k p = 0 := fun k hk ↦
    Finset.sum_eq_zero fun p _ ↦ by simp [weightMatrix_apply, hk]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ hsum k hk) (fun h ↦ (h (Finset.mem_univ j)).elim)]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [weightMatrix_apply, mul_comm]

/-- Linear-map form of `m(S, w) x = M(S, x) w` on `EuclideanSpace ℝ (Fin d)`. -/
theorem semMatrix_toEuclideanLin_eq_weightMatrix (D : CausalDAG d)
    (w : ∀ j : Fin d, D.ParentIdx j → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (D.semMatrix w).toEuclideanLin x =
      (D.weightMatrix x).toEuclideanLin (WithLp.toLp 2 fun c ↦ w c.1 c.2) := by
  ext j
  have h1 : ((D.semMatrix w).toEuclideanLin x).ofLp = (D.semMatrix w).mulVec x.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (D.semMatrix w) x
  have h2 : ((D.weightMatrix x).toEuclideanLin (WithLp.toLp 2 fun c ↦ w c.1 c.2)).ofLp =
      (D.weightMatrix x).mulVec (fun c ↦ w c.1 c.2) := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (D.weightMatrix x) (WithLp.toLp 2 fun c ↦ w c.1 c.2)
  change ((D.semMatrix w).toEuclideanLin x).ofLp j =
    ((D.weightMatrix x).toEuclideanLin (WithLp.toLp 2 fun c ↦ w c.1 c.2)).ofLp j
  rw [h1, h2, semMatrix_mulVec_eq_weightMatrix_mulVec]

/-- A DAG `D : CausalDAG d` is maximal if no distinct DAG strictly contains `D`. -/
def IsMaximal (D : CausalDAG d) : Prop := ∀ D' : CausalDAG d, D ≤ D' → D = D'

/-- Definitional equality for `CausalDAG.IsMaximal`. -/
lemma isMaximal_def (D : CausalDAG d) : D.IsMaximal = ∀ D' : CausalDAG d, D ≤ D' → D = D' := rfl

/-- Characterization of `CausalDAG.IsMaximal`. -/
@[grind =]
theorem isMaximal_iff {D : CausalDAG d} : D.IsMaximal ↔ ∀ D' : CausalDAG d, D ≤ D' → D = D' :=
  .rfl

/-- A DAG `D` is maximal if and only if every pair of distinct vertices is connected by a directed
arc in at least one direction (equivalently, `D` is a transitive tournament). -/
theorem isMaximal_iff_forall_adj_or_adj_symm {D : CausalDAG d} :
    D.IsMaximal ↔ ∀ i j : Fin d, i ≠ j → D.1.Adj i j ∨ D.1.Adj j i := by
  constructor
  · intro hmax i j hij
    obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp D.2
    let Dtop : Digraph (Fin d) := ⟨fun u v ↦ σ u < σ v⟩
    have htop_acyc : Dtop.IsAcyclic :=
      isAcyclic_iff_exists_equiv_fin.mpr ⟨σ.trans (Equiv.cast (by simp)), fun u v huv ↦ huv⟩
    have hle : D ≤ ⟨Dtop, htop_acyc⟩ := fun u v huv ↦ hσ huv
    have heq := hmax ⟨Dtop, htop_acyc⟩ hle
    have hij' : σ i ≠ σ j := σ.injective.ne hij
    rcases lt_or_gt_of_ne hij' with hlt | hgt
    · exact .inl (heq ▸ hlt)
    · exact .inr (heq ▸ hgt)
  · intro hall D' hle
    by_contra hne
    obtain ⟨u, v, hnot, huv'⟩ := (lt_iff.mp (lt_of_le_of_ne hle hne)).2
    have hne_uv : u ≠ v := D'.2.isLoopless.ne_of_adj huv'
    have hvu : D.1.Adj v u := (hall u v hne_uv).resolve_left hnot
    exact D'.2.isOriented.not_adj_symm huv' (hle hvu)

private lemma isAcyclic_sup_singleEdge {D : Digraph (Fin d)} (hD : D.IsAcyclic)
    {k j : Fin d} (hno : ¬ Relation.ReflTransGen D.Adj j k) :
    (D ⊔ ⟨fun a b ↦ a = k ∧ b = j⟩).IsAcyclic := by
  let E : Digraph (Fin d) := ⟨fun a b ↦ a = k ∧ b = j⟩
  have hsplit : ∀ {x y : Fin d}, Relation.TransGen (D ⊔ E).Adj x y →
      Relation.TransGen D.Adj x y ∨
        (Relation.ReflTransGen D.Adj x k ∧ Relation.ReflTransGen D.Adj j y) := by
    intro x y hxy
    induction hxy with
    | single hadj =>
      rcases hadj with hadj | ⟨rfl, rfl⟩
      · exact .inl (.single hadj)
      · exact .inr ⟨.refl, .refl⟩
    | tail _ hadj ih =>
      rcases ih with hxz | ⟨hxk, hjz⟩
      · rcases hadj with hadj | ⟨rfl, rfl⟩
        · exact .inl (hxz.tail hadj)
        · exact .inr ⟨hxz.to_reflTransGen, .refl⟩
      · rcases hadj with hadj | ⟨rfl, rfl⟩
        · exact .inr ⟨hxk, hjz.tail hadj⟩
        · exact .inr ⟨hxk, .refl⟩
  intro w hww
  rcases hsplit hww with hww' | ⟨hwk, hjw⟩
  · exact hD w hww'
  · exact hno (hjw.trans hwk)

private lemma edgeCount_add_singleEdge {D : CausalDAG d} {k j : Fin d} (hnot : ¬ D.1.Adj k j)
    {D' : CausalDAG d} (hD' : ∀ a b, D'.1.Adj a b ↔ D.1.Adj a b ∨ (a = k ∧ b = j)) :
    D'.edgeCount = D.edgeCount + 1 := by
  classical
  have heq : D'.1 = D.1 ⊔ ⟨fun a b ↦ a = k ∧ b = j⟩ :=
    Digraph.ext (funext₂ fun a b ↦ propext (hD' a b))
  let E : Digraph (Fin d) := ⟨fun a b ↦ a = k ∧ b = j⟩
  have hdisj : Disjoint D.1 E := by
    rw [disjoint_iff]
    ext a b
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false, E]
    rintro ⟨hab, rfl, rfl⟩
    exact hnot hab
  have hE : E.arcCount = 1 := by
    rw [E.arcCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun p : Fin d × Fin d ↦ E.Adj p.1 p.2) = {(k, j)} := by
      ext ⟨a, b⟩
      simp [E]
    rw [hfilt, Finset.card_singleton]
  rw [edgeCount_def, edgeCount_def, heq, Digraph.arcCount_sup_of_disjoint hdisj, hE]

private lemma add_singleEdge_spec (D : CausalDAG d) {k j : Fin d} (hne : k ≠ j)
    (hnot : ¬ D.1.Adj k j) (hno : ¬ Relation.ReflTransGen D.1.Adj j k) :
    ∃ D' : CausalDAG d, k ≠ j ∧ ¬ D.1.Adj k j ∧
      (∀ a b, D'.1.Adj a b ↔ D.1.Adj a b ∨ (a = k ∧ b = j)) ∧
      D ≤ D' ∧ D ≠ D' ∧ D'.edgeCount = D.edgeCount + 1 := by
  refine ⟨⟨D.1 ⊔ ⟨fun a b ↦ a = k ∧ b = j⟩, isAcyclic_sup_singleEdge D.2 hno⟩,
    hne, hnot, fun _ _ ↦ Iff.rfl, fun _ _ hab ↦ .inl hab, ?_,
    edgeCount_add_singleEdge hnot (fun _ _ ↦ Iff.rfl)⟩
  intro heq
  have hsub : D.1 = D.1 ⊔ ⟨fun a b ↦ a = k ∧ b = j⟩ := congrArg Subtype.val heq
  have hadj : (D.1 ⊔ ⟨fun a b ↦ a = k ∧ b = j⟩).Adj k j := .inr ⟨rfl, rfl⟩
  rw [← hsub] at hadj
  exact hnot hadj

/-- Any non-maximal DAG admits a single-edge acyclic extension obtained by adding an arc `(k, j)`.
-/
theorem exists_addEdge_of_not_isMaximal {D : CausalDAG d} (h : ¬ D.IsMaximal) :
    ∃ (k j : Fin d) (D' : CausalDAG d), k ≠ j ∧ ¬ D.1.Adj k j ∧
      (∀ a b, D'.1.Adj a b ↔ D.1.Adj a b ∨ (a = k ∧ b = j)) ∧
      D ≤ D' ∧ D ≠ D' ∧ D'.edgeCount = D.edgeCount + 1 := by
  rw [isMaximal_iff_forall_adj_or_adj_symm] at h
  push Not at h
  obtain ⟨u, v, huv, hnuv, hnvu⟩ := h
  by_cases hreach : Relation.ReflTransGen D.1.Adj v u
  · have hno : ¬ Relation.ReflTransGen D.1.Adj u v := fun huv_r ↦
      huv (D.2.eq_of_reflTransGen huv_r hreach)
    obtain ⟨D', hrest⟩ := add_singleEdge_spec D huv.symm hnvu hno
    exact ⟨v, u, D', hrest⟩
  · obtain ⟨D', hrest⟩ := add_singleEdge_spec D huv hnuv hreach
    exact ⟨u, v, D', hrest⟩

/-- A DAG is non-maximal if and only if it has a strict acyclic supergraph with one additional
edge. -/
theorem not_isMaximal_iff_exists_single_edge_super {D : CausalDAG d} :
    ¬ D.IsMaximal ↔ ∃ D' : CausalDAG d, D ≤ D' ∧ D ≠ D' ∧ D'.edgeCount = D.edgeCount + 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨D', hle, hne, _⟩ hmax ↦ hne (hmax D' hle)⟩
  obtain ⟨_, _, D', _, _, _, hle, hne, hcnt⟩ := exists_addEdge_of_not_isMaximal h
  exact ⟨D', hle, hne, hcnt⟩

/-- Whenever `2 ≤ d`, there are at least two distinct DAGs in `CausalDAG d`. -/
theorem two_le_card_of_two_le {d : ℕ} (hd : 2 ≤ d) : 2 ≤ Fintype.card (CausalDAG d) := by
  let v0 : Fin d := ⟨0, by omega⟩
  let v1 : Fin d := ⟨1, by omega⟩
  have hv01 : v0 ≠ v1 := by simp [Fin.ext_iff, v0, v1]
  let D1 : CausalDAG d :=
    ⟨⊥ ⊔ ⟨fun a b ↦ a = v0 ∧ b = v1⟩, isAcyclic_sup_singleEdge isAcyclic_bot (by
      intro hr
      obtain h | h := Relation.reflTransGen_iff_eq_or_transGen.mp hr
      · exact hv01 h
      · obtain ⟨_, -, hadj⟩ := Relation.TransGen.tail'_iff.mp h
        exact hadj)⟩
  have hne : (⊥ : CausalDAG d) ≠ D1 := by
    intro heq
    have hsub : (⊥ : Digraph (Fin d)) = (⊥ : Digraph (Fin d)) ⊔ ⟨fun a b ↦ a = v0 ∧ b = v1⟩ :=
      congrArg Subtype.val heq
    have hadj : D1.1.Adj v0 v1 := .inr ⟨rfl, rfl⟩
    rw [show D1.1 = (⊥ : Digraph (Fin d)) ⊔ ⟨fun a b ↦ a = v0 ∧ b = v1⟩ from rfl, ← hsub] at hadj
    exact hadj
  exact Fintype.one_lt_card_iff.mpr ⟨⊥, D1, hne⟩

end Basic

end CausalDAG

open scoped CausalDAG

/-! ### 2. Nilpotency, Unipotent Invertibility, and Determinant One -/

section Nilpotency

private lemma reindex_revPerm_strictUpper_of_supported {d : ℕ} {R : Type*} [Semiring R]
    {D : CausalDAG d} {A : Matrix (Fin d) (Fin d) R}
    (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) :
    ∃ τ : Equiv.Perm (Fin d),
      (A.reindex τ τ).IsUpperTriangular ∧ ∀ a : Fin d, (A.reindex τ τ) a a = 0 := by
  classical
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp D.2
  let cIso : Fin (Fintype.card (Fin d)) ≃o Fin d := Fin.castOrderIso (Fintype.card_fin d)
  let σ' : Equiv.Perm (Fin d) := σ.trans cIso.toEquiv
  let τ : Equiv.Perm (Fin d) := σ'.trans Fin.revPerm
  have hσ' : ∀ {u v : Fin d}, D.1.Adj u v → σ' u < σ' v := fun {u v} huv ↦ by
    change cIso (σ u) < cIso (σ v)
    exact cIso.lt_iff_lt.mpr (hσ huv)
  refine ⟨τ, ?_, ?_⟩
  · intro a b hba
    by_contra hne
    have hadj : D.1.Adj (τ.symm b) (τ.symm a) := hA _ _ hne
    have hlt_rev : Fin.rev (σ' (τ.symm a)) < Fin.rev (σ' (τ.symm b)) :=
      Fin.rev_lt_rev.mpr (hσ' hadj)
    have hlt : a < b := by simpa [τ] using hlt_rev
    exact lt_asymm hlt hba
  · intro a
    by_contra hne
    have hadj : D.1.Adj (τ.symm a) (τ.symm a) := hA _ _ hne
    exact D.2.isLoopless.not_adj_self _ hadj

/-- Any matrix supported on the arcs of a DAG `D : CausalDAG d` satisfies `A ^ d = 0`. -/
theorem pow_card_eq_zero_of_supported {d : ℕ} {R : Type*} [Semiring R] {D : CausalDAG d}
    {A : Matrix (Fin d) (Fin d) R} (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) : A ^ d = 0 := by
  obtain ⟨τ, htri, hdiag⟩ := reindex_revPerm_strictUpper_of_supported hA
  let re : Matrix (Fin d) (Fin d) R ≃+* Matrix (Fin d) (Fin d) R :=
    Matrix.reindexRingEquiv R τ
  apply re.injective
  rw [map_pow, map_zero]
  have hpow := Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero htri hdiag
  rw [Fintype.card_fin] at hpow
  exact hpow

/-- Any matrix supported on a DAG `D : CausalDAG d` is nilpotent. -/
theorem isNilpotent_of_supported {d : ℕ} {R : Type*} [Ring R] {D : CausalDAG d}
    {A : Matrix (Fin d) (Fin d) R} (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) : IsNilpotent A :=
  ⟨d, pow_card_eq_zero_of_supported hA⟩

private lemma one_sub_mul_geom_sum_eq {α : Type*} [Ring α] (a : α) (n : ℕ) :
    (1 - a) * ∑ k ∈ Finset.range n, a ^ k = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    noncomm_ring

private lemma geom_sum_mul_one_sub_eq {α : Type*} [Ring α] (a : α) (n : ℕ) :
    (∑ k ∈ Finset.range n, a ^ k) * (1 - a) = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    noncomm_ring

/-- Right geometric-series inverse identity for `1 - A` when `A` is DAG-supported. -/
theorem one_sub_mul_geom_sum_of_supported {d : ℕ} {R : Type*} [Ring R] {D : CausalDAG d}
    {A : Matrix (Fin d) (Fin d) R} (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) :
    (1 - A) * ∑ k ∈ Finset.range d, A ^ k = 1 := by
  rw [one_sub_mul_geom_sum_eq, pow_card_eq_zero_of_supported hA, sub_zero]

/-- Left geometric-series inverse identity for `1 - A` when `A` is DAG-supported. -/
theorem geom_sum_mul_one_sub_of_supported {d : ℕ} {R : Type*} [Ring R] {D : CausalDAG d}
    {A : Matrix (Fin d) (Fin d) R} (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) :
    (∑ k ∈ Finset.range d, A ^ k) * (1 - A) = 1 := by
  rw [geom_sum_mul_one_sub_eq, pow_card_eq_zero_of_supported hA, sub_zero]

/-- For any matrix `A` supported on a DAG `D : CausalDAG d`, `1 - A` is a unit. -/
theorem isUnit_one_sub_of_supported {d : ℕ} {R : Type*} [Ring R] {D : CausalDAG d}
    {A : Matrix (Fin d) (Fin d) R} (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) : IsUnit (1 - A) :=
  ⟨⟨1 - A, ∑ k ∈ Finset.range d, A ^ k,
    one_sub_mul_geom_sum_of_supported hA, geom_sum_mul_one_sub_of_supported hA⟩, rfl⟩

/-- Explicit Neumann-series formula `(1 - A)⁻¹ = ∑ k ∈ Finset.range d, A ^ k` for DAG-supported
matrices. -/
theorem inv_one_sub_eq_geom_sum_of_supported {d : ℕ} {R : Type*} [CommRing R] {D : CausalDAG d}
    {A : Matrix (Fin d) (Fin d) R} (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) :
    (1 - A)⁻¹ = ∑ k ∈ Finset.range d, A ^ k :=
  Matrix.inv_eq_right_inv (one_sub_mul_geom_sum_of_supported hA)

/-- Determinant-1 identity `(1 - A).det = 1` for any DAG-supported matrix `A`. -/
theorem det_one_sub_eq_one_of_supported {d : ℕ} {R : Type*} [CommRing R] {D : CausalDAG d}
    {A : Matrix (Fin d) (Fin d) R} (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) :
    (1 - A).det = 1 := by
  obtain ⟨τ, htri, hdiag⟩ := reindex_revPerm_strictUpper_of_supported hA
  have hunitri : ((1 : Matrix (Fin d) (Fin d) R) - A.reindex τ τ).IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨Matrix.blockTriangular_one.sub htri, fun a ↦ ?_⟩
    have hda := hdiag a
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hda
    simp [hda]
  have hreindex : (1 - A).reindex τ τ = (1 : Matrix (Fin d) (Fin d) R) - A.reindex τ τ := by
    ext i j; simp [Matrix.one_apply]
  rw [← Matrix.det_reindex_self τ (1 - A), hreindex]
  exact hunitri.det_eq_one

/-- Determinant-1 identity `((1 - A)⁻¹).det = 1` for any DAG-supported matrix `A`. -/
theorem det_inv_one_sub_eq_one_of_supported {d : ℕ} {R : Type*} [CommRing R] {D : CausalDAG d}
    {A : Matrix (Fin d) (Fin d) R} (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) :
    ((1 - A)⁻¹).det = 1 := by
  have hmul : (1 - A) * (1 - A)⁻¹ = 1 := by
    rw [inv_one_sub_eq_geom_sum_of_supported hA, one_sub_mul_geom_sum_of_supported hA]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, det_one_sub_eq_one_of_supported hA, Matrix.det_one, one_mul] at hdet
  exact hdet

namespace CausalDAG

variable {d : ℕ} (D : CausalDAG d)

theorem adjMatrix_pow_card : D.adjMatrix ^ d = 0 :=
  pow_card_eq_zero_of_supported (D := D) fun _ _ h ↦ adjMatrix_ne_zero_iff.mp h
theorem isNilpotent_adjMatrix : IsNilpotent D.adjMatrix :=
  isNilpotent_of_supported (D := D) fun _ _ h ↦ adjMatrix_ne_zero_iff.mp h
theorem isUnit_one_sub_adjMatrix : IsUnit (1 - D.adjMatrix) :=
  isUnit_one_sub_of_supported (D := D) fun _ _ h ↦ adjMatrix_ne_zero_iff.mp h
theorem inv_one_sub_adjMatrix : (1 - D.adjMatrix)⁻¹ = ∑ k ∈ Finset.range d, D.adjMatrix ^ k :=
  inv_one_sub_eq_geom_sum_of_supported (D := D) fun _ _ h ↦ adjMatrix_ne_zero_iff.mp h
theorem det_one_sub_adjMatrix : (1 - D.adjMatrix).det = 1 :=
  det_one_sub_eq_one_of_supported (D := D) fun _ _ h ↦ adjMatrix_ne_zero_iff.mp h

/-- Every entry of `(1 - D.adjMatrix)⁻¹` is a nonnegative integer (counting directed paths). -/
theorem inv_one_sub_adjMatrix_apply_eq_natCast (j i : Fin d) :
    ∃ m : ℕ, (1 - D.adjMatrix)⁻¹ j i = (m : ℝ) := by
  have hpow : ∀ k : ℕ, ∀ a b : Fin d, ∃ m : ℕ, (D.adjMatrix ^ k) a b = (m : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro a b
      by_cases hab : a = b
      · subst hab; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Matrix.one_apply_ne hab]⟩
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      choose f hf using fun c ↦ ih a c
      have hterm : ∀ c : Fin d, ∃ m : ℕ, (D.adjMatrix ^ k) a c * D.adjMatrix c b = (m : ℝ) := by
        intro c
        by_cases hbc : D.1.Adj b c
        · exact ⟨f c, by rw [hf c, adjMatrix_apply_of_adj hbc, mul_one]⟩
        · exact ⟨0, by rw [adjMatrix_apply_of_not_adj hbc, mul_zero, Nat.cast_zero]⟩
      choose g hg using hterm
      exact ⟨∑ c : Fin d, g c, by simp only [Nat.cast_sum, hg]⟩
  rw [D.inv_one_sub_adjMatrix, Matrix.sum_apply]
  choose s hs using fun k ↦ hpow k j i
  exact ⟨∑ k ∈ Finset.range d, s k, by simp only [Nat.cast_sum, hs]⟩

/-- Every entry of `(1 - D.adjMatrix)⁻¹` is nonnegative. -/
theorem inv_one_sub_adjMatrix_apply_nonneg (j i : Fin d) : 0 ≤ (1 - D.adjMatrix)⁻¹ j i := by
  obtain ⟨m, hm⟩ := D.inv_one_sub_adjMatrix_apply_eq_natCast j i
  rw [hm]; exact Nat.cast_nonneg m

theorem semMatrix_pow_card (w : ∀ j : Fin d, D.ParentIdx j → ℝ) : D.semMatrix w ^ d = 0 :=
  pow_card_eq_zero_of_supported (D := D) fun _ _ h ↦ D.semMatrix_supported w h
theorem isNilpotent_semMatrix (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    IsNilpotent (D.semMatrix w) :=
  isNilpotent_of_supported (D := D) fun _ _ h ↦ D.semMatrix_supported w h
theorem isUnit_one_sub_semMatrix (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    IsUnit (1 - D.semMatrix w) :=
  isUnit_one_sub_of_supported (D := D) fun _ _ h ↦ D.semMatrix_supported w h
theorem inv_one_sub_semMatrix (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    (1 - D.semMatrix w)⁻¹ = ∑ k ∈ Finset.range d, D.semMatrix w ^ k :=
  inv_one_sub_eq_geom_sum_of_supported (D := D) fun _ _ h ↦ D.semMatrix_supported w h
theorem det_one_sub_semMatrix (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    (1 - D.semMatrix w).det = 1 :=
  det_one_sub_eq_one_of_supported (D := D) fun _ _ h ↦ D.semMatrix_supported w h

end CausalDAG

end Nilpotency

/-! ### 3. Equivariant Gaussian SEM Law and Peters–Bühlmann Identifiability -/

section GaussianSEM

variable {d : ℕ}

/-- The covariance matrix `σ ^ 2 • ((1 - A)⁻¹ * ((1 - A)⁻¹)ᵀ)` of the equivariant Gaussian
structural equation model `X = A X + ε` with `ε ~ N(0, σ ^ 2 I)`. -/
def semCov (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (σ ^ 2) • ((1 - A)⁻¹ * ((1 - A)⁻¹)ᵀ)

/-- Definitional equality for `semCov`. -/
lemma semCov_def (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    semCov A σ = (σ ^ 2) • ((1 - A)⁻¹ * ((1 - A)⁻¹)ᵀ) := rfl

/-- The induced Gaussian law `N(0, semCov A σ)` on `EuclideanSpace ℝ (Fin d)`. -/
def semLaw (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 (semCov A σ)

/-- Definitional equality for `semLaw`. -/
lemma semLaw_def (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    semLaw A σ = multivariateGaussian 0 (semCov A σ) := rfl

/-- For a DAG-supported matrix `A` and `0 < σ`, `semCov A σ` is positive definite. -/
theorem posDef_semCov {D : CausalDAG d} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) {σ : ℝ} (hσ : 0 < σ) : (semCov A σ).PosDef := by
  have hdet : IsUnit (1 - A).det := by
    rw [det_one_sub_eq_one_of_supported hA]; exact isUnit_one
  have hunit : IsUnit (1 - A)⁻¹ :=
    ⟨⟨(1 - A)⁻¹, 1 - A, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet⟩, rfl⟩
  have hinj : Function.Injective ((1 - A)⁻¹).vecMul := Matrix.vecMul_injective_of_isUnit hunit
  have hgram : ((1 - A)⁻¹ * ((1 - A)⁻¹)ᵀ).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self _ hinj
  exact hgram.smul (sq_pos_of_pos hσ)

/-- Determinant of `semCov A σ` for a DAG-supported matrix `A`. -/
theorem det_semCov {D : CausalDAG d} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) (σ : ℝ) : (semCov A σ).det = σ ^ (2 * d) := by
  rw [semCov_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose,
    det_inv_one_sub_eq_one_of_supported hA, mul_one, mul_one, ← pow_mul]

/-- For a DAG-supported matrix `A` and `0 < σ`, `(semCov A σ).det` is strictly positive. -/
theorem det_semCov_pos {D : CausalDAG d} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) {σ : ℝ} (hσ : 0 < σ) : 0 < (semCov A σ).det := by
  rw [det_semCov hA]
  positivity

/-- Precision matrix `(semCov A σ)⁻¹ = (σ ^ 2)⁻¹ • ((1 - A)ᵀ * (1 - A))` for a DAG-supported
matrix `A` and `σ ≠ 0`. -/
theorem inv_semCov {D : CausalDAG d} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) {σ : ℝ} (hσ : σ ≠ 0) :
    (semCov A σ)⁻¹ = (σ ^ 2)⁻¹ • ((1 - A)ᵀ * (1 - A)) := by
  apply Matrix.inv_eq_right_inv
  have hdet : IsUnit (1 - A).det := by
    rw [det_one_sub_eq_one_of_supported hA]; exact isUnit_one
  have hmul : (1 - A)⁻¹ * (1 - A) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hmulT : ((1 - A)⁻¹)ᵀ * (1 - A)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.transpose_one]
  rw [semCov_def, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 hσ), one_smul]
  calc ((1 - A)⁻¹ * ((1 - A)⁻¹)ᵀ) * ((1 - A)ᵀ * (1 - A))
      = (1 - A)⁻¹ * (((1 - A)⁻¹)ᵀ * (1 - A)ᵀ) * (1 - A) := by simp only [Matrix.mul_assoc]
    _ = (1 - A)⁻¹ * (1 - A) := by rw [hmulT, Matrix.mul_one]
    _ = 1 := hmul

/-- Pushforward of `N(0, σ ^ 2 I)` by `(1 - A)⁻¹` equals `semLaw A σ`. -/
theorem map_inv_one_sub_multivariateGaussian_eq_semLaw (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
        ((1 - A)⁻¹).toEuclideanLin = semLaw A σ := by
  have hS : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have h := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) hS ((1 - A)⁻¹) 0
  simpa only [add_zero, map_zero, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, semCov_def,
    semLaw_def] using h

/-- If `ε ~ N(0, σ ^ 2 I)` on a probability space `P`, then `X = (1 - A)⁻¹ ε` has law `semLaw A σ`.
-/
theorem hasLaw_sem_solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → EuclideanSpace ℝ (Fin d)} (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (hε : HasLaw ε (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P) :
    HasLaw (fun ω ↦ ((1 - A)⁻¹).toEuclideanLin (ε ω)) (semLaw A σ) P := by
  have hT : Measurable (((1 - A)⁻¹).toEuclideanLin :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hmap : HasLaw (((1 - A)⁻¹).toEuclideanLin :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (semLaw A σ)
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    rw [← map_inv_one_sub_multivariateGaussian_eq_semLaw A σ]
    exact hasLaw_map hT.aemeasurable
  exact hmap.fun_comp hε

/-- For any DAG-supported matrix `A` and vector `ε`, `X = (1 - A)⁻¹ ε` solves `X = A X + ε`
pointwise. -/
theorem sem_solution_eq {D : CausalDAG d} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j) (ε : EuclideanSpace ℝ (Fin d)) :
    ((1 - A)⁻¹).toEuclideanLin ε = A.toEuclideanLin (((1 - A)⁻¹).toEuclideanLin ε) + ε := by
  have hdet : IsUnit (1 - A).det := by
    rw [det_one_sub_eq_one_of_supported hA]; exact isUnit_one
  have hmul : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have happ : (1 - A).toEuclideanLin (((1 - A)⁻¹).toEuclideanLin ε) = ε := by
    have hcomp := congrFun (congrArg DFunLike.coe
      (Matrix.toLpLin_mul_same (p := 2) (1 - A) (1 - A)⁻¹)) ε
    simpa [hmul] using hcomp.symm
  rw [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply] at happ
  exact eq_add_of_sub_eq' happ

private lemma eq_of_one_sub_transpose_mul_eq_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V],
      Fintype.card V = n →
      ∀ {D₁ D₂ : Digraph V}, D₁.IsAcyclic → D₂.IsAcyclic →
      ∀ {A₁ A₂ : Matrix V V ℝ},
        (∀ j i, A₁ j i ≠ 0 → D₁.Adj i j) →
        (∀ j i, A₂ j i ≠ 0 → D₂.Adj i j) →
        (1 - A₁)ᵀ * (1 - A₁) = (1 - A₂)ᵀ * (1 - A₂) →
        A₁ = A₂ := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hcard D₁ D₂ _ _ A₁ A₂ _ _ _
    let _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact Subsingleton.elim A₁ A₂
  | succ n ih =>
    intro V _ _ hcard D₁ D₂ hD₁ hD₂ A₁ A₂ hA₁ hA₂ heq
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨s, hs⟩ := hD₁.exists_isSink
    have hcol1 : ∀ k : V, A₁ k s = 0 := fun k ↦ by
      by_contra hne
      exact hs.not_adj k (hA₁ k s hne)
    have h1ss : ((1 - A₁)ᵀ * (1 - A₁) : Matrix V V ℝ) s s = 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single s]
      · simp [hcol1 s]
      · intro k _ hks
        simp [Matrix.one_apply_ne hks, hcol1 k]
      · exact fun h ↦ (h (Finset.mem_univ s)).elim
    have hA2ss : A₂ s s = 0 := by
      by_contra hne
      exact hD₂.isLoopless.not_adj_self s (hA₂ s s hne)
    have h2ss : ((1 - A₂)ᵀ * (1 - A₂) : Matrix V V ℝ) s s =
        1 + ∑ k ∈ Finset.univ.erase s, (A₂ k s) ^ 2 := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply_eq, hA2ss, sub_zero,
        mul_one]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hks : k ≠ s := (Finset.mem_erase.mp hk).1
      simp [Matrix.one_apply_ne hks, sq]
    have hsum0 : ∑ k ∈ Finset.univ.erase s, (A₂ k s) ^ 2 = 0 := by
      have hss := congrFun (congrFun heq s) s
      change ((1 - A₁)ᵀ * (1 - A₁) : Matrix V V ℝ) s s =
        ((1 - A₂)ᵀ * (1 - A₂) : Matrix V V ℝ) s s at hss
      rw [h1ss, h2ss] at hss
      linarith
    have hcol2 : ∀ k : V, A₂ k s = 0 := fun k ↦ by
      by_cases hks : k = s
      · subst hks; exact hA2ss
      · have hmem : k ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hks, Finset.mem_univ k⟩
        have hsq : (A₂ k s) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 k hmem
        exact sq_eq_zero_iff.mp hsq
    have hrow_s : ∀ i : V, A₁ s i = A₂ s i := fun i ↦ by
      by_cases his : i = s
      · rw [his, hcol1 s, hcol2 s]
      · have hoff (A : Matrix V V ℝ) (hcol : ∀ k, A k s = 0) :
            ((1 - A)ᵀ * (1 - A) : Matrix V V ℝ) i s = -A s i := by
          rw [Matrix.mul_apply, Finset.sum_eq_single s]
          · simp [Matrix.one_apply_ne (Ne.symm his), hcol s]
          · intro k _ hks; simp [Matrix.one_apply_ne hks, hcol k]
          · exact fun h ↦ (h (Finset.mem_univ s)).elim
        have his' := congrFun (congrFun heq i) s
        change ((1 - A₁)ᵀ * (1 - A₁) : Matrix V V ℝ) i s =
          ((1 - A₂)ᵀ * (1 - A₂) : Matrix V V ℝ) i s at his'
        rw [hoff A₁ hcol1, hoff A₂ hcol2] at his'
        linarith
    let V' := {v : V // v ≠ s}
    have hcard' : Fintype.card V' = n := by
      change Fintype.card {v : V // ¬ v = s} = n
      have huniq : Fintype.card {v : V // v = s} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, huniq, hcard]
      simp
    let B₁ : Matrix V' V' ℝ := A₁.submatrix Subtype.val Subtype.val
    let B₂ : Matrix V' V' ℝ := A₂.submatrix Subtype.val Subtype.val
    have hB₁ : ∀ j i, B₁ j i ≠ 0 → (D₁.induce {v | v ≠ s}).Adj i j := fun j i hne ↦
      induce_adj.mpr (hA₁ j.1 i.1 hne)
    have hB₂ : ∀ j i, B₂ j i ≠ 0 → (D₂.induce {v | v ≠ s}).Adj i j := fun j i hne ↦
      induce_adj.mpr (hA₂ j.1 i.1 hne)
    have hBeq : (1 - B₁)ᵀ * (1 - B₁) = (1 - B₂)ᵀ * (1 - B₂) := by
      ext u v
      have huv := congrFun (congrFun heq u.1) v.1
      have hsplit (A : Matrix V V ℝ) :
          ((1 - A)ᵀ * (1 - A) : Matrix V V ℝ) u.1 v.1 =
            ((1 - A.submatrix Subtype.val Subtype.val)ᵀ *
              (1 - A.submatrix Subtype.val Subtype.val) : Matrix V' V' ℝ) u v +
              A s u.1 * A s v.1 := by
        rw [Matrix.mul_apply, Matrix.mul_apply,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), add_comm]
        congr 1
        · refine (Finset.sum_bij (fun (k : V') _ ↦ k.1)
            (fun (k : V') _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩)
            (fun a _ b _ h ↦ Subtype.ext h)
            (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
            fun k _ ↦ ?_).symm
          have hcoe : ∀ x y : V', (x = y) ↔ ((x : V) = y) := fun _ _ ↦ Subtype.ext_iff
          simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
            Matrix.one_apply, hcoe]
        · simp [Matrix.one_apply_ne u.2.symm, Matrix.one_apply_ne v.2.symm]
      change ((1 - A₁)ᵀ * (1 - A₁) : Matrix V V ℝ) u.1 v.1 =
        ((1 - A₂)ᵀ * (1 - A₂) : Matrix V V ℝ) u.1 v.1 at huv
      change ((1 - B₁)ᵀ * (1 - B₁) : Matrix V' V' ℝ) u v =
        ((1 - B₂)ᵀ * (1 - B₂) : Matrix V' V' ℝ) u v
      rw [hsplit A₁, hsplit A₂, hrow_s u.1, hrow_s v.1] at huv
      linarith
    have hB12 : B₁ = B₂ :=
      ih hcard' (hD₁.induce {v | v ≠ s}) (hD₂.induce {v | v ≠ s}) hB₁ hB₂ hBeq
    ext j i
    by_cases hjs : j = s
    · subst hjs; exact hrow_s i
    · by_cases his : i = s
      · subst his; rw [hcol1 j, hcol2 j]
      · exact congrFun (congrFun hB12 ⟨j, hjs⟩) ⟨i, his⟩

/-- **Peters–Bühlmann equal-variance identifiability**: if two DAG-supported matrices `A₁, A₂`
induce the same Gaussian SEM law `semLaw A₁ σ = semLaw A₂ σ` at some noise level `0 < σ`, then
`A₁ = A₂`. -/
theorem eq_of_semLaw_eq {D₁ D₂ : CausalDAG d} {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ}
    (hA₁ : ∀ j i, A₁ j i ≠ 0 → D₁.1.Adj i j) (hA₂ : ∀ j i, A₂ j i ≠ 0 → D₂.1.Adj i j)
    {σ : ℝ} (hσ : 0 < σ) (hlaw : semLaw A₁ σ = semLaw A₂ σ) : A₁ = A₂ := by
  have hcov₁ : covMatrix (semLaw A₁ σ) = semCov A₁ σ :=
    covMatrix_multivariateGaussian 0 (posDef_semCov hA₁ hσ).posSemidef
  have hcov₂ : covMatrix (semLaw A₂ σ) = semCov A₂ σ :=
    covMatrix_multivariateGaussian 0 (posDef_semCov hA₂ hσ).posSemidef
  have hcov : semCov A₁ σ = semCov A₂ σ := by
    rw [← hcov₁, ← hcov₂, hlaw]
  have hinv := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M⁻¹) hcov
  rw [inv_semCov hA₁ hσ.ne', inv_semCov hA₂ hσ.ne'] at hinv
  have hmul : (1 - A₁)ᵀ * (1 - A₁) = (1 - A₂)ᵀ * (1 - A₂) :=
    smul_right_injective _ (inv_ne_zero (pow_ne_zero 2 hσ.ne')) hinv
  exact eq_of_one_sub_transpose_mul_eq_aux d (Fintype.card_fin d) D₁.2 D₂.2 hA₁ hA₂ hmul

/-- Weighted SEM identifiability corollary: equality of `semLaw (D₁.semMatrix w₁) σ` and
`semLaw (D₂.semMatrix w₂) σ` implies `D₁.semMatrix w₁ = D₂.semMatrix w₂`. -/
theorem semMatrix_eq_of_semLaw_eq {D₁ D₂ : CausalDAG d}
    {w₁ : ∀ j, D₁.ParentIdx j → ℝ} {w₂ : ∀ j, D₂.ParentIdx j → ℝ}
    {σ : ℝ} (hσ : 0 < σ)
    (hlaw : semLaw (D₁.semMatrix w₁) σ = semLaw (D₂.semMatrix w₂) σ) :
    D₁.semMatrix w₁ = D₂.semMatrix w₂ :=
  eq_of_semLaw_eq (fun _ _ h ↦ D₁.semMatrix_supported w₁ h)
    (fun _ _ h ↦ D₂.semMatrix_supported w₂ h) hσ hlaw

/-- Causal minimality: `(D, w)` is causally minimal if no strict sub-DAG `D' < D` with any edge
weights `w'` induces the same SEM distribution `semLaw (D.semMatrix w) σ`. -/
def IsCausallyMinimal (D : CausalDAG d) (w : ∀ j : Fin d, D.ParentIdx j → ℝ) (σ : ℝ) : Prop :=
  ∀ (D' : CausalDAG d), D' < D → ∀ w', semLaw (D'.semMatrix w') σ ≠ semLaw (D.semMatrix w) σ

/-- Definitional equality for `IsCausallyMinimal`. -/
lemma isCausallyMinimal_def (D : CausalDAG d) (w : ∀ j : Fin d, D.ParentIdx j → ℝ) (σ : ℝ) :
    IsCausallyMinimal D w σ =
      ∀ (D' : CausalDAG d), D' < D → ∀ w',
        semLaw (D'.semMatrix w') σ ≠ semLaw (D.semMatrix w) σ := rfl

/-- For `0 < σ`, `(D, w)` is causally minimal if and only if every edge weight of `D` is nonzero.
-/
theorem isCausallyMinimal_iff_forall_ne_zero {D : CausalDAG d}
    {w : ∀ j : Fin d, D.ParentIdx j → ℝ} {σ : ℝ} (hσ : 0 < σ) :
    IsCausallyMinimal D w σ ↔ ∀ j (p : D.ParentIdx j), w j p ≠ 0 := by
  constructor
  · intro hmin j p
    by_contra hz
    let D' : CausalDAG d :=
      ⟨⟨fun a b ↦ D.1.Adj a b ∧ ¬ (a = p.1 ∧ b = j)⟩,
        D.2.anti (fun _ _ hab ↦ hab.1)⟩
    have hlt : D' < D := CausalDAG.lt_iff.mpr
      ⟨fun _ _ hab ↦ hab.1, p.1, j, fun hbad ↦ hbad.2 ⟨rfl, rfl⟩, p.2⟩
    let w' : ∀ k, D'.ParentIdx k → ℝ := fun k q ↦ w k ⟨q.1, q.2.1⟩
    have hmat : D'.semMatrix w' = D.semMatrix w := by
      ext k i
      by_cases hki : D'.1.Adj i k
      · rw [CausalDAG.semMatrix_apply_of_adj w' hki,
          CausalDAG.semMatrix_apply_of_adj w hki.1]
      · rw [CausalDAG.semMatrix_apply_of_not_adj w' hki]
        by_cases hDki : D.1.Adj i k
        · have heq : i = p.1 ∧ k = j := by
            by_contra hnot
            exact hki ⟨hDki, hnot⟩
          rcases heq with ⟨rfl, rfl⟩
          rw [CausalDAG.semMatrix_apply_of_adj w p.2, hz]
        · rw [CausalDAG.semMatrix_apply_of_not_adj w hDki]
    exact hmin D' hlt w' (congrArg (fun M ↦ semLaw M σ) hmat)
  · intro hne D' hlt w' hlaw
    have hmat := semMatrix_eq_of_semLaw_eq hσ hlaw
    obtain ⟨_, i, j, hnot, hij⟩ := CausalDAG.lt_iff.mp hlt
    have hent := congrFun (congrFun hmat j) i
    rw [CausalDAG.semMatrix_apply_of_not_adj w' hnot,
      CausalDAG.semMatrix_apply_of_adj w hij] at hent
    exact hne j ⟨i, hij⟩ hent.symm

/-- The binary model with all edge weights equal to `1` is always causally minimal for `0 < σ`.
-/
theorem isCausallyMinimal_ones (D : CausalDAG d) {σ : ℝ} (hσ : 0 < σ) :
    IsCausallyMinimal D (fun _ _ ↦ 1) σ :=
  (isCausallyMinimal_iff_forall_ne_zero hσ).mpr fun _ _ ↦ one_ne_zero

end GaussianSEM

end

end Papers.arxiv_2507_16529
