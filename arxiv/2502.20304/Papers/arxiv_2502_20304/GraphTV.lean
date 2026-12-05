module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Michael Solomon, Rosemary Renaut,
   Matthias Chung, "Fast $\ell_1$-Regularized EEG Source Localization Using Variable
   Projection", arXiv:2502.20304 (v1), https://arxiv.org/abs/2502.20304v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Graph Total Variation, Generalized Elastic Net Objective, and ADMM Splitting for EEG

Formalization of Sections 1 and 2 of Solomon, Renaut, and Chung (`arXiv:2502.20304v1`):
variational EEG least-squares fidelity, temporal and spatial graph total-variation operators,
convexity of the generalized elastic net objective, and scaled ADMM soft-thresholding optimality.

## Main declarations

- `sum_col_norm_sq_eq_frobenius_sq`, `sum_mulVecLin_norm_sq_eq_frobenius_sq`
- `temporalDiffMatrix`, `mul_temporalDiffMatrix_apply`, `frobenius_sq_mul_temporalDiffMatrix`
- `WeightedEdgeGraph`, `sourceSelectorMatrix`, `targetSelectorMatrix`, `edgeWeightMatrix`,
  `graphTVMatrix`, `graphTVMatrix_mul_apply`, `graphTVNorm`, `matrixL11Norm`,
  `matrixL11Norm_graphTVMatrix_mul`, `edgeWeightMatrix_eq_one_of_weight_eq_one`,
  `graphTVMatrix_eq_sub_of_weight_eq_one`, `simpleGraphWeightedEdges`, `grid2DSimpleGraph`,
  `grid2DWeightedGraph`, `grid2DVertexTV`, `sum_simpleGraph_neighbor_tv_eq_two_mul_graphTVNorm`,
  `sum_grid2DVertexTV_eq_two_mul_graphTVNorm`
- `eegElasticNetObj`, `convexOn_eegElasticNetObj`
- `scaledAugLagrangian`, `coe_scaledAugLagrangian_eq_admmAugLagrangian`, `eegAugLagrangian`,
  `eegXUpdateObj`, `isMinOn_eegAugLagrangian_x_iff`, `matrixSoftThreshold`,
  `matrixSoftThreshold_eq_softThreshold`, `eegAugLagrangian_y_min_iff_eq_matrixSoftThreshold`

## Source correspondence

Corresponds to Sections 1–2 of `mainarxiv.tex`
(`arXiv:2502.20304v1`): Section 1 least-squares formulation; Section 2 generalized elastic net
objective, `D₁`, `graphTV` operator `D₂ = W (P₁ - P₂)`, 2D grid illustration, and ADMM
splitting with entrywise soft-thresholding shrinkage.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2502_20304

/-! ### 1. Least-squares EEG fidelity and Frobenius norm identity -/

section LeastSquares

/-- Squared Frobenius norm of a real matrix as the double sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {p T : ℕ} (M : Matrix (Fin p) (Fin T) ℝ) :
    ‖M‖ ^ 2 = ∑ k : Fin p, ∑ t : Fin T, M k t ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel two_ne_zero, Real.rpow_one]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- Least-squares EEG data-fidelity equivalence: summing squared Euclidean column residuals
`L x_t - b_t` over `t : Fin T` equals `‖L * X - B‖ ^ 2`. -/
theorem sum_col_norm_sq_eq_frobenius_sq {p n T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin T) ℝ) (B : Matrix (Fin p) (Fin T) ℝ) :
    ∑ t : Fin T, ‖WithLp.toLp 2 (fun k ↦ (L * X) k t - B k t)‖ ^ 2 = ‖L * X - B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

/-- Columnwise linear-map formulation of the least-squares EEG objective via `L.mulVecLin`. -/
theorem sum_mulVecLin_norm_sq_eq_frobenius_sq {p n T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin T) ℝ) (B : Matrix (Fin p) (Fin T) ℝ) :
    ∑ t : Fin T, ‖WithLp.toLp 2 (fun k ↦ L.mulVecLin (fun j ↦ X j t) k - B k t)‖ ^ 2 =
      ‖L * X - B‖ ^ 2 := by
  rw [← sum_col_norm_sq_eq_frobenius_sq L X B]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1

end LeastSquares

/-! ### 2. Temporal finite-difference operator `D₁` -/

section TemporalDifference

/-- Temporal finite-difference matrix `D₁ : Matrix (Fin T) (Fin (T - 1)) ℝ`. -/
def temporalDiffMatrix (T : ℕ) : Matrix (Fin T) (Fin (T - 1)) ℝ :=
  Matrix.of fun t s ↦ if (t : ℕ) = s then 1 else if (t : ℕ) = s + 1 then -1 else 0

/-- Entrywise evaluation of `temporalDiffMatrix`. -/
@[simp, grind =]
theorem temporalDiffMatrix_apply (T : ℕ) (t : Fin T) (s : Fin (T - 1)) :
    temporalDiffMatrix T t s =
      if (t : ℕ) = s then 1 else if (t : ℕ) = s + 1 then -1 else 0 := rfl

/-- Entrywise action of right-multiplying `X` by `temporalDiffMatrix T`. -/
theorem mul_temporalDiffMatrix_apply {n T : ℕ}
    (X : Matrix (Fin n) (Fin T) ℝ) (i : Fin n) (s : Fin (T - 1)) :
    (X * temporalDiffMatrix T) i s =
      X i ⟨s, Nat.lt_of_lt_pred s.isLt⟩ - X i ⟨s + 1, Nat.add_lt_of_lt_sub s.isLt⟩ := by
  let t₀ : Fin T := ⟨s, Nat.lt_of_lt_pred s.isLt⟩
  let t₁ : Fin T := ⟨s + 1, Nat.add_lt_of_lt_sub s.isLt⟩
  have hne : t₀ ≠ t₁ := Fin.ne_of_val_ne (by dsimp [t₀, t₁]; omega)
  rw [Matrix.mul_apply]
  have hpoint : ∀ t : Fin T, X i t * temporalDiffMatrix T t s =
      (if t = t₀ then X i t₀ else 0) + (if t = t₁ then -X i t₁ else 0) := fun t ↦ by
    rcases eq_or_ne t t₀ with rfl | ht₀
    · have h0 : (t₀ : ℕ) = s := rfl; simp [temporalDiffMatrix_apply, h0, hne]
    · rcases eq_or_ne t t₁ with rfl | ht₁
      · have h1 : (t₁ : ℕ) = s + 1 := rfl; simp [temporalDiffMatrix_apply, h1, ht₀]
      · have hns : (t : ℕ) ≠ s := fun h ↦ ht₀ (Fin.ext h)
        have hns1 : (t : ℕ) ≠ s + 1 := fun h ↦ ht₁ (Fin.ext h)
        simp [temporalDiffMatrix_apply, hns, hns1, ht₀, ht₁]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

/-- Squared Frobenius norm of `X * temporalDiffMatrix T` as a sum of squared differences. -/
theorem frobenius_sq_mul_temporalDiffMatrix {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) :
    ‖X * temporalDiffMatrix T‖ ^ 2 =
      ∑ s : Fin (T - 1), ∑ i : Fin n,
        (X i ⟨s, Nat.lt_of_lt_pred s.isLt⟩ - X i ⟨s + 1, Nat.add_lt_of_lt_sub s.isLt⟩) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_temporalDiffMatrix_apply]

end TemporalDifference

/-! ### 3. Weighted edge graphs, `graphTV` operator `D₂`, and 2D 4-neighbor grid -/

section GraphTV

/-- Weighted edge list on `n` vertices and `m` edges with `src`, `dst`, and `weight`. -/
@[ext]
structure WeightedEdgeGraph (n m : ℕ) where
  /-- Source vertex index of each edge. -/
  src : Fin m → Fin n
  /-- Target vertex index of each edge. -/
  dst : Fin m → Fin n
  /-- Scalar weight of each edge. -/
  weight : Fin m → ℝ

/-- Source-vertex row-selection matrix `P₁ : Matrix (Fin m) (Fin n) ℝ`. -/
def sourceSelectorMatrix {n m : ℕ} (G : WeightedEdgeGraph n m) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun e i ↦ if i = G.src e then 1 else 0

/-- Target-vertex row-selection matrix `P₂ : Matrix (Fin m) (Fin n) ℝ`. -/
def targetSelectorMatrix {n m : ℕ} (G : WeightedEdgeGraph n m) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun e i ↦ if i = G.dst e then 1 else 0

/-- Diagonal edge-weight matrix `W = \mathrm{diag}(w) : Matrix (Fin m) (Fin m) ℝ`. -/
def edgeWeightMatrix {n m : ℕ} (G : WeightedEdgeGraph n m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal G.weight

/-- Spatial graph total-variation operator `D₂ = W (P₁ - P₂) : Matrix (Fin m) (Fin n) ℝ`. -/
def graphTVMatrix {n m : ℕ} (G : WeightedEdgeGraph n m) : Matrix (Fin m) (Fin n) ℝ :=
  edgeWeightMatrix G * (sourceSelectorMatrix G - targetSelectorMatrix G)

/-- Entrywise evaluation of `sourceSelectorMatrix`. -/
@[simp, grind =]
theorem sourceSelectorMatrix_apply {n m : ℕ} (G : WeightedEdgeGraph n m) (e : Fin m) (i : Fin n) :
    sourceSelectorMatrix G e i = if i = G.src e then 1 else 0 := rfl

/-- Entrywise evaluation of `targetSelectorMatrix`. -/
@[simp, grind =]
theorem targetSelectorMatrix_apply {n m : ℕ} (G : WeightedEdgeGraph n m) (e : Fin m) (i : Fin n) :
    targetSelectorMatrix G e i = if i = G.dst e then 1 else 0 := rfl

/-- Entrywise evaluation of `edgeWeightMatrix`. -/
@[simp, grind =]
theorem edgeWeightMatrix_apply {n m : ℕ} (G : WeightedEdgeGraph n m) (e e' : Fin m) :
    edgeWeightMatrix G e e' = if e = e' then G.weight e else 0 := by
  simp [edgeWeightMatrix, Matrix.diagonal_apply]

/-- Left multiplication by `sourceSelectorMatrix G` selects row `G.src e` of `X`. -/
@[simp, grind =]
theorem sourceSelectorMatrix_mul_apply {n m T : ℕ} (G : WeightedEdgeGraph n m)
    (X : Matrix (Fin n) (Fin T) ℝ) (e : Fin m) (t : Fin T) :
    (sourceSelectorMatrix G * X) e t = X (G.src e) t := by
  rw [Matrix.mul_apply]
  simp_rw [sourceSelectorMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Left multiplication by `targetSelectorMatrix G` selects row `G.dst e` of `X`. -/
@[simp, grind =]
theorem targetSelectorMatrix_mul_apply {n m T : ℕ} (G : WeightedEdgeGraph n m)
    (X : Matrix (Fin n) (Fin T) ℝ) (e : Fin m) (t : Fin T) :
    (targetSelectorMatrix G * X) e t = X (G.dst e) t := by
  rw [Matrix.mul_apply]
  simp_rw [targetSelectorMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Entrywise action of `graphTVMatrix G` on `X`. -/
theorem graphTVMatrix_mul_apply {n m T : ℕ} (G : WeightedEdgeGraph n m)
    (X : Matrix (Fin n) (Fin T) ℝ) (e : Fin m) (t : Fin T) :
    (graphTVMatrix G * X) e t = G.weight e * (X (G.src e) t - X (G.dst e) t) := by
  rw [graphTVMatrix, Matrix.mul_assoc, Matrix.sub_mul, edgeWeightMatrix, Matrix.diagonal_mul,
    Matrix.sub_apply, sourceSelectorMatrix_mul_apply, targetSelectorMatrix_mul_apply]

/-- Spatial graph total-variation seminorm `‖\mathrm{graphTV}(G)‖₁` on a vertex signal `x`. -/
def graphTVNorm {n m : ℕ} (G : WeightedEdgeGraph n m) (x : Fin n → ℝ) : ℝ :=
  ∑ e : Fin m, |G.weight e * (x (G.src e) - x (G.dst e))|

/-- Matrix entrywise `ℓ_{1,1}` norm `‖M‖_{1,1} = ∑ e, ∑ t, |M e t|`. -/
def matrixL11Norm {m T : ℕ} (M : Matrix (Fin m) (Fin T) ℝ) : ℝ :=
  ∑ e : Fin m, ∑ t : Fin T, |M e t|

/-- Equivalence between `‖D₂ X‖_{1,1}` and the temporal sum of spatial `graphTVNorm` values. -/
theorem matrixL11Norm_graphTVMatrix_mul {n m T : ℕ} (G : WeightedEdgeGraph n m)
    (X : Matrix (Fin n) (Fin T) ℝ) :
    matrixL11Norm (graphTVMatrix G * X) = ∑ t : Fin T, graphTVNorm G (fun i ↦ X i t) := by
  rw [matrixL11Norm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  rw [graphTVMatrix_mul_apply]

/-- Unweighted specialization: when `G.weight = fun _ ↦ 1`, `edgeWeightMatrix G = 1`. -/
theorem edgeWeightMatrix_eq_one_of_weight_eq_one {n m : ℕ} {G : WeightedEdgeGraph n m}
    (hw : G.weight = fun _ ↦ 1) : edgeWeightMatrix G = 1 := by
  rw [edgeWeightMatrix, hw, Matrix.diagonal_one]

/-- Unweighted specialization: when `G.weight = fun _ ↦ 1`,
`graphTVMatrix G = sourceSelectorMatrix G - targetSelectorMatrix G`. -/
theorem graphTVMatrix_eq_sub_of_weight_eq_one {n m : ℕ} {G : WeightedEdgeGraph n m}
    (hw : G.weight = fun _ ↦ 1) :
    graphTVMatrix G = sourceSelectorMatrix G - targetSelectorMatrix G := by
  simp [graphTVMatrix, edgeWeightMatrix_eq_one_of_weight_eq_one hw]

/-- Canonical ordered pair `(min p.1 p.2, max p.1 p.2)` on `Fin n × Fin n`. -/
def orientPair {n : ℕ} (p : Fin n × Fin n) : Fin n × Fin n :=
  if p.1 ≤ p.2 then (p.1, p.2) else (p.2, p.1)

/-- Symmetry of `orientPair`. -/
lemma orientPair_symm {n : ℕ} (u v : Fin n) : orientPair (u, v) = orientPair (v, u) := by
  simp only [orientPair]
  split_ifs with h1 h2 h2
  · exact Prod.ext (le_antisymm h1 h2) (le_antisymm h1 h2).symm
  · rfl
  · rfl
  · exact absurd (le_total u v) (not_or.mpr ⟨h1, h2⟩)

/-- Canonical ordered endpoint pair for an unordered pair `s : Sym2 (Fin n)`. -/
def sym2Endpoints {n : ℕ} : Sym2 (Fin n) → Fin n × Fin n :=
  Sym2.lift ⟨fun u v ↦ orientPair (u, v), orientPair_symm⟩

private lemma sym2Endpoints_mk {n : ℕ} (u v : Fin n) :
    sym2Endpoints s(u, v) = orientPair (u, v) :=
  Sym2.lift_mk ⟨fun u v ↦ orientPair (u, v), orientPair_symm⟩ u v

/-- Construct a `WeightedEdgeGraph` from `G : SimpleGraph (Fin n)` and weight function `w`. -/
noncomputable def simpleGraphWeightedEdges {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → Fin n → ℝ) : WeightedEdgeGraph n G.edgeFinset.card where
  src e := (sym2Endpoints (G.edgeFinset.equivFin.symm e).1).1
  dst e := (sym2Endpoints (G.edgeFinset.equivFin.symm e).1).2
  weight e := (fun uv ↦ w uv.1 uv.2) (sym2Endpoints (G.edgeFinset.equivFin.symm e).1)

/-- Vertex-neighborhood TV sum identity for a `SimpleGraph` with symmetric weights. -/
theorem sum_simpleGraph_neighbor_tv_eq_two_mul_graphTVNorm {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {w : Fin n → Fin n → ℝ} (hw : ∀ u v, G.Adj u v → w u v = w v u) (x : Fin n → ℝ) :
    ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, |w u v * (x u - x v)| =
      2 * graphTVNorm (simpleGraphWeightedEdges G w) x := by
  let f : Fin n → Fin n → ℝ := fun u v ↦ |w u v * (x u - x v)|
  have hf_symm : ∀ u v, G.Adj u v → f u v = f v u := fun u v hadj ↦ by
    dsimp only [f]; rw [hw u v hadj, ← abs_neg, ← mul_neg, neg_sub]
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ G.Adj p.1 p.2)
  have hsum_S : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, f u v = ∑ p ∈ S, f p.1 p.2 := by
    have h1 : ∀ u : Fin n, ∑ v ∈ G.neighborFinset u, f u v =
        ∑ v : Fin n, if G.Adj u v then f u v else 0 := fun u ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun v ↦ ?_) fun _ _ ↦ rfl
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact (and_iff_right (Finset.mem_univ v)).symm
    simp_rw [h1]
    rw [← Fintype.sum_prod_type
      (f := fun p : Fin n × Fin n ↦ if G.Adj p.1 p.2 then f p.1 p.2 else 0)]
    dsimp only [S]
    rw [Finset.sum_filter]
  let S₁ : Finset (Fin n × Fin n) := S.filter (fun p ↦ p.1 < p.2)
  let S₂ : Finset (Fin n × Fin n) := S.filter (fun p ↦ ¬ (p.1 < p.2))
  have hpart : ∑ p ∈ S, f p.1 p.2 = (∑ p ∈ S₁, f p.1 p.2) + (∑ p ∈ S₂, f p.1 p.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 < p.2)]
  have hS₂_eq : ∑ p ∈ S₂, f p.1 p.2 = ∑ p ∈ S₁, f p.1 p.2 := by
    refine Finset.sum_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpS, hnot⟩
      have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hpS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩,
        lt_of_le_of_ne (not_lt.mp hnot) (G.ne_of_adj hadj).symm⟩
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
      have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hpS).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, not_lt.mpr hlt.le⟩
    · intro _ _; ext <;> rfl
    · intro _ _; ext <;> rfl
    · intro p hp; exact hf_symm p.1 p.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hS₁_eq : ∑ p ∈ S₁, f p.1 p.2 = graphTVNorm (simpleGraphWeightedEdges G w) x := by
    rw [graphTVNorm, eq_comm]
    refine Finset.sum_bij' (fun e _ ↦ sym2Endpoints (G.edgeFinset.equivFin.symm e).1)
      (fun p hp ↦ G.edgeFinset.equivFin ⟨s(p.1, p.2),
        G.mem_edgeFinset.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro e _; obtain ⟨s, hs⟩ := G.edgeFinset.equivFin.symm e
      induction s using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeFinset.mp hs
        rw [sym2Endpoints_mk, orientPair]; split_ifs with hle
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩,
            lt_of_le_of_ne hle (G.ne_of_adj hadj)⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, not_le.mp hle⟩
    · intro _ _; exact Finset.mem_univ _
    · intro e _; rcases he : G.edgeFinset.equivFin.symm e with ⟨s, hs⟩
      have hs_eq : s((sym2Endpoints s).1, (sym2Endpoints s).2) = s := by
        induction s using Sym2.ind with
        | _ u v => rw [sym2Endpoints_mk, orientPair]; split_ifs <;> simp [Sym2.eq_swap]
      have hsub : (⟨s((sym2Endpoints s).1, (sym2Endpoints s).2),
          G.mem_edgeFinset.mpr (by rw [hs_eq]; exact G.mem_edgeFinset.mp hs)⟩ : G.edgeFinset) =
          ⟨s, hs⟩ := Subtype.ext hs_eq
      rw [hsub, ← he, G.edgeFinset.equivFin.apply_symm_apply]
    · intro _ hp
      rw [G.edgeFinset.equivFin.symm_apply_apply, sym2Endpoints_mk, orientPair,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hp).2.le h)]
    · intro e _; rfl
  rw [hsum_S, hpart, hS₂_eq, hS₁_eq, two_mul]

/-- Unweighted 2D 4-neighbor grid graph on `H × W` pixels. -/
def grid2DWeightedGraph (H W : ℕ) :
    WeightedEdgeGraph (H * W) (H * (W - 1) + (H - 1) * W) where
  src e := match finSumFinEquiv.symm e with
    | Sum.inl eH =>
        let ij := finProdFinEquiv.symm eH
        finProdFinEquiv (ij.1, ⟨ij.2.1, Nat.lt_of_lt_pred ij.2.isLt⟩)
    | Sum.inr eV =>
        let ij := finProdFinEquiv.symm eV
        finProdFinEquiv (⟨ij.1.1, Nat.lt_of_lt_pred ij.1.isLt⟩, ij.2)
  dst e := match finSumFinEquiv.symm e with
    | Sum.inl eH =>
        let ij := finProdFinEquiv.symm eH
        finProdFinEquiv (ij.1, ⟨ij.2.1 + 1, Nat.add_lt_of_lt_sub ij.2.isLt⟩)
    | Sum.inr eV =>
        let ij := finProdFinEquiv.symm eV
        finProdFinEquiv (⟨ij.1.1 + 1, Nat.add_lt_of_lt_sub ij.1.isLt⟩, ij.2)
  weight _ := 1

/-- 4-neighbor `SimpleGraph` on `Fin (H * W)` identifying `Fin (H * W)` with `Fin H × Fin W`. -/
def grid2DSimpleGraph (H W : ℕ) : SimpleGraph (Fin (H * W)) where
  Adj u v :=
    ((finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1 ∧
      ((finProdFinEquiv.symm u).2.1 + 1 = (finProdFinEquiv.symm v).2.1 ∨
        (finProdFinEquiv.symm v).2.1 + 1 = (finProdFinEquiv.symm u).2.1)) ∨
    ((finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 ∧
      ((finProdFinEquiv.symm u).1.1 + 1 = (finProdFinEquiv.symm v).1.1 ∨
        (finProdFinEquiv.symm v).1.1 + 1 = (finProdFinEquiv.symm u).1.1))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> omega⟩

instance instDecidableRelGrid2DSimpleGraphAdj (H W : ℕ) :
    DecidableRel (grid2DSimpleGraph H W).Adj := fun u v ↦
  inferInstanceAs (Decidable
    (((finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1 ∧
      ((finProdFinEquiv.symm u).2.1 + 1 = (finProdFinEquiv.symm v).2.1 ∨
        (finProdFinEquiv.symm v).2.1 + 1 = (finProdFinEquiv.symm u).2.1)) ∨
    ((finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 ∧
      ((finProdFinEquiv.symm u).1.1 + 1 = (finProdFinEquiv.symm v).1.1 ∨
        (finProdFinEquiv.symm v).1.1 + 1 = (finProdFinEquiv.symm u).1.1))))

/-- Local 4-neighbor pixel total variation `‖\mathrm{TV}(x_{ij})‖₁` at pixel `(i, j)`. -/
def grid2DVertexTV (H W : ℕ) (x : Fin H × Fin W → ℝ) (i : Fin H) (j : Fin W) : ℝ :=
  (if h : i.1 + 1 < H then |x (i, j) - x (⟨i.1 + 1, h⟩, j)| else 0) +
  (if h : 0 < i.1 then |x (i, j) - x (⟨i.1 - 1, by omega⟩, j)| else 0) +
  (if h : j.1 + 1 < W then |x (i, j) - x (i, ⟨j.1 + 1, h⟩)| else 0) +
  (if h : 0 < j.1 then |x (i, j) - x (i, ⟨j.1 - 1, by omega⟩)| else 0)

/-- At any interior pixel `(i, j)`, `grid2DVertexTV` reduces to the 4-neighbor difference sum. -/
theorem grid2DVertexTV_interior {H W : ℕ} (x : Fin H × Fin W → ℝ) {i : Fin H} {j : Fin W}
    (hi0 : 0 < i.1) (hi1 : i.1 + 1 < H) (hj0 : 0 < j.1) (hj1 : j.1 + 1 < W) :
    grid2DVertexTV H W x i j =
      |x (i, j) - x (⟨i.1 + 1, hi1⟩, j)| + |x (i, j) - x (⟨i.1 - 1, by omega⟩, j)| +
      |x (i, j) - x (i, ⟨j.1 + 1, hj1⟩)| + |x (i, j) - x (i, ⟨j.1 - 1, by omega⟩)| := by
  simp [grid2DVertexTV, hi0, hi1, hj0, hj1]

private lemma sum_dite_fin_lt_pred {N : ℕ} (f : ∀ k : Fin N, k.1 + 1 < N → ℝ) :
    (∑ k : Fin N, if h : k.1 + 1 < N then f k h else 0) =
      ∑ k : Fin (N - 1), f ⟨k.1, Nat.lt_of_lt_pred k.isLt⟩ (Nat.add_lt_of_lt_sub k.isLt) := by
  have hite : ∀ k : Fin N, (if h : k.1 + 1 < N then f k h else 0) =
      if k.1 + 1 < N then (if h : k.1 + 1 < N then f k h else 0) else 0 := fun k ↦ by
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun k _ ↦ hite k, ← Finset.sum_filter, eq_comm]
  refine Finset.sum_bij' (fun k _ ↦ (⟨k.1, Nat.lt_of_lt_pred k.isLt⟩ : Fin N))
    (fun k hk ↦ (⟨k.1, Nat.lt_sub_of_add_lt (Finset.mem_filter.mp hk).2⟩ : Fin (N - 1)))
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.add_lt_of_lt_sub k.isLt⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun k _ ↦ ?_)
  dsimp only; split_ifs with h
  · rfl
  · exact absurd (Nat.add_lt_of_lt_sub k.isLt) h

private lemma sum_dite_fin_pos {N : ℕ} (g : ∀ k : Fin N, 0 < k.1 → ℝ) :
    (∑ k : Fin N, if h : 0 < k.1 then g k h else 0) =
      ∑ k : Fin (N - 1), g ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ (Nat.succ_pos k.1) := by
  have hite : ∀ k : Fin N, (if h : 0 < k.1 then g k h else 0) =
      if 0 < k.1 then (if h : 0 < k.1 then g k h else 0) else 0 := fun k ↦ by
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun k _ ↦ hite k, ← Finset.sum_filter, eq_comm]
  refine Finset.sum_bij' (fun k _ ↦ (⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin N))
    (fun k hk ↦ (⟨k.1 - 1, by
      have h1 := (Finset.mem_filter.mp hk).2; have h2 := k.isLt; omega⟩ : Fin (N - 1)))
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos k.1⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k _ ↦ Fin.ext (by dsimp only; exact Nat.add_sub_cancel k.1 1))
    (fun k hk ↦ Fin.ext (by
      have h1 := (Finset.mem_filter.mp hk).2; dsimp only; exact Nat.sub_add_cancel h1))
    (fun k _ ↦ ?_)
  dsimp only; split_ifs with h
  · rfl
  · exact absurd (Nat.succ_pos k.1) h

/-- Vertex-neighborhood TV sum identity for `grid2DWeightedGraph`. -/
theorem sum_grid2DVertexTV_eq_two_mul_graphTVNorm (H W : ℕ) (x : Fin H × Fin W → ℝ) :
    ∑ i : Fin H, ∑ j : Fin W, grid2DVertexTV H W x i j =
      2 * graphTVNorm (grid2DWeightedGraph H W) (fun k ↦ x (finProdFinEquiv.symm k)) := by
  have hnorm : graphTVNorm (grid2DWeightedGraph H W) (fun k ↦ x (finProdFinEquiv.symm k)) =
      (∑ i : Fin H, ∑ j : Fin (W - 1),
        |x (i, ⟨j.1, Nat.lt_of_lt_pred j.isLt⟩) -
          x (i, ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩)|) +
      (∑ i : Fin (H - 1), ∑ j : Fin W,
        |x (⟨i.1, Nat.lt_of_lt_pred i.isLt⟩, j) -
          x (⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩, j)|) := by
    rw [graphTVNorm]; dsimp only [grid2DWeightedGraph]; simp_rw [one_mul]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    congr 1 <;> rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type] <;>
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
  have h1 : (∑ i : Fin H, ∑ j : Fin W,
      if h : i.1 + 1 < H then |x (i, j) - x (⟨i.1 + 1, h⟩, j)| else 0) =
      ∑ i : Fin (H - 1), ∑ j : Fin W, |x (⟨i.1, Nat.lt_of_lt_pred i.isLt⟩, j) -
        x (⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩, j)| := by
    rw [Finset.sum_comm]; rw [eq_comm, Finset.sum_comm, eq_comm]
    exact Finset.sum_congr rfl fun j _ ↦
      sum_dite_fin_lt_pred (fun i hi ↦ |x (i, j) - x (⟨i.1 + 1, hi⟩, j)|)
  have h2 : (∑ i : Fin H, ∑ j : Fin W,
      if h : 0 < i.1 then |x (i, j) - x (⟨i.1 - 1, by omega⟩, j)| else 0) =
      ∑ i : Fin (H - 1), ∑ j : Fin W, |x (⟨i.1, Nat.lt_of_lt_pred i.isLt⟩, j) -
        x (⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩, j)| := by
    rw [Finset.sum_comm]; rw [eq_comm, Finset.sum_comm, eq_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_dite_fin_pos (fun i hi ↦ |x (i, j) - x (⟨i.1 - 1, by omega⟩, j)|)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_sub_comm]; rfl
  have h3 : (∑ i : Fin H, ∑ j : Fin W,
      if h : j.1 + 1 < W then |x (i, j) - x (i, ⟨j.1 + 1, h⟩)| else 0) =
      ∑ i : Fin H, ∑ j : Fin (W - 1), |x (i, ⟨j.1, Nat.lt_of_lt_pred j.isLt⟩) -
        x (i, ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩)| :=
    Finset.sum_congr rfl fun i _ ↦
      sum_dite_fin_lt_pred (fun j hj ↦ |x (i, j) - x (i, ⟨j.1 + 1, hj⟩)|)
  have h4 : (∑ i : Fin H, ∑ j : Fin W,
      if h : 0 < j.1 then |x (i, j) - x (i, ⟨j.1 - 1, by omega⟩)| else 0) =
      ∑ i : Fin H, ∑ j : Fin (W - 1), |x (i, ⟨j.1, Nat.lt_of_lt_pred j.isLt⟩) -
        x (i, ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩)| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_dite_fin_pos (fun j hj ↦ |x (i, j) - x (i, ⟨j.1 - 1, by omega⟩)|)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_sub_comm]; rfl
  simp_rw [grid2DVertexTV, Finset.sum_add_distrib]; rw [h1, h2, h3, h4, hnorm]; ring

private lemma sum_prod_eq_dite_add {A B : ℕ} (i₀ : ℕ) (j₀ : Fin B) (f : Fin A → Fin B → ℝ) :
    (∑ i : Fin A, ∑ j : Fin B, if (i : ℕ) = i₀ ∧ j = j₀ then f i j else 0) =
      if h : i₀ < A then f ⟨i₀, h⟩ j₀ else 0 := by
  have hrow : ∀ i : Fin A, (∑ j : Fin B, if (i : ℕ) = i₀ ∧ j = j₀ then f i j else 0) =
      if (i : ℕ) = i₀ then f i j₀ else 0 := fun i ↦ by
    by_cases hi : (i : ℕ) = i₀ <;> simp [hi, Finset.sum_ite_eq']
  simp_rw [hrow]; split_ifs with h
  · have heq : ∀ i : Fin A, (if (i : ℕ) = i₀ then f i j₀ else 0) =
        if i = ⟨i₀, h⟩ then f i j₀ else 0 := fun i ↦ by
      congr 1; exact propext (Iff.intro (fun h1 ↦ Fin.ext h1) (fun h1 ↦ by rw [h1]))
    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr (fun hik ↦ absurd (hik ▸ i.isLt) h)

private lemma sum_prod_eq_dite_sub {A B : ℕ} {i₀ : ℕ} (hi₀ : i₀ < A) (j₀ : Fin B)
    (f : Fin A → Fin B → ℝ) :
    (∑ i : Fin A, ∑ j : Fin B, if (i : ℕ) + 1 = i₀ ∧ j = j₀ then f i j else 0) =
      if h : 0 < i₀ then f ⟨i₀ - 1, by omega⟩ j₀ else 0 := by
  have hrow : ∀ i : Fin A, (∑ j : Fin B, if (i : ℕ) + 1 = i₀ ∧ j = j₀ then f i j else 0) =
      if (i : ℕ) + 1 = i₀ then f i j₀ else 0 := fun i ↦ by
    by_cases hi : (i : ℕ) + 1 = i₀ <;> simp [hi, Finset.sum_ite_eq']
  simp_rw [hrow]; split_ifs with h
  · have hlt : i₀ - 1 < A := Nat.lt_of_le_of_lt (Nat.sub_le i₀ 1) hi₀
    have heq : ∀ i : Fin A, (if (i : ℕ) + 1 = i₀ then f i j₀ else 0) =
        if i = ⟨i₀ - 1, hlt⟩ then f i j₀ else 0 := fun i ↦ by
      congr 1
      exact propext (Iff.intro (fun h1 ↦ Fin.ext (by dsimp only; omega))
        (fun h1 ↦ by rw [h1]; dsimp only; exact Nat.sub_add_cancel h))
    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr (fun hik ↦ by omega)

private lemma ite_or4 {P₁ P₂ P₃ P₄ : Prop} [Decidable P₁] [Decidable P₂]
    [Decidable P₃] [Decidable P₄] (h12 : ¬ (P₁ ∧ P₂)) (h13 : ¬ (P₁ ∧ P₃))
    (h14 : ¬ (P₁ ∧ P₄)) (h23 : ¬ (P₂ ∧ P₃)) (h24 : ¬ (P₂ ∧ P₄)) (h34 : ¬ (P₃ ∧ P₄)) (x : ℝ) :
    (if P₁ ∨ P₂ ∨ P₃ ∨ P₄ then x else 0) =
      (if P₁ then x else 0) + (if P₂ then x else 0) +
      (if P₃ then x else 0) + (if P₄ then x else 0) := by
  by_cases a : P₁ <;> by_cases b : P₂ <;> by_cases c : P₃ <;> by_cases d : P₄ <;> simp_all

/-- Equivalence between `grid2DVertexTV` and the `SimpleGraph.neighborFinset` sum of
`grid2DSimpleGraph H W` at pixel `(i, j)`. -/
theorem grid2DVertexTV_eq_sum_neighborFinset (H W : ℕ) (y : Fin (H * W) → ℝ)
    (i : Fin H) (j : Fin W) :
    ∑ v ∈ (grid2DSimpleGraph H W).neighborFinset (finProdFinEquiv (i, j)),
        |y (finProdFinEquiv (i, j)) - y v| =
      grid2DVertexTV H W (fun p ↦ y (finProdFinEquiv p)) i j := by
  let x : Fin H × Fin W → ℝ := fun p ↦ y (finProdFinEquiv p)
  let f : Fin H → Fin W → ℝ := fun i' j' ↦ |x (i, j) - x (i', j')|
  have hfilter :
      (∑ v ∈ (grid2DSimpleGraph H W).neighborFinset (finProdFinEquiv (i, j)),
        |y (finProdFinEquiv (i, j)) - y v|) =
      ∑ i' : Fin H, ∑ j' : Fin W,
        if (grid2DSimpleGraph H W).Adj (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j'))
        then f i' j' else 0 := by
    have h1 : (∑ v ∈ (grid2DSimpleGraph H W).neighborFinset (finProdFinEquiv (i, j)),
        |y (finProdFinEquiv (i, j)) - y v|) =
        ∑ v : Fin (H * W), if (grid2DSimpleGraph H W).Adj (finProdFinEquiv (i, j)) v
          then |y (finProdFinEquiv (i, j)) - y v| else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun v ↦ ?_) fun _ _ ↦ rfl
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact (and_iff_right (Finset.mem_univ v)).symm
    rw [h1, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hsplit : ∀ (i' : Fin H) (j' : Fin W),
      (if (grid2DSimpleGraph H W).Adj (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j'))
        then f i' j' else 0) =
      (if (i' : ℕ) = i.1 + 1 ∧ j' = j then f i' j' else 0) +
      (if (i' : ℕ) + 1 = i.1 ∧ j' = j then f i' j' else 0) +
      (if i' = i ∧ (j' : ℕ) = j.1 + 1 then f i' j' else 0) +
      (if i' = i ∧ (j' : ℕ) + 1 = j.1 then f i' j' else 0) := fun i' j' ↦ by
    have hadj_iff :
        (grid2DSimpleGraph H W).Adj (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) ↔
        ((i' : ℕ) = i.1 + 1 ∧ j' = j) ∨ ((i' : ℕ) + 1 = i.1 ∧ j' = j) ∨
        (i' = i ∧ (j' : ℕ) = j.1 + 1) ∨ (i' = i ∧ (j' : ℕ) + 1 = j.1) := by
      dsimp only [grid2DSimpleGraph]; simp only [Equiv.symm_apply_apply, Fin.ext_iff]; tauto
    simp_rw [hadj_iff]
    exact ite_or4 (fun ⟨a, b⟩ ↦ by omega)
      (fun ⟨a, b⟩ ↦ by have := congrArg Fin.val b.1; omega)
      (fun ⟨a, b⟩ ↦ by have := congrArg Fin.val b.1; omega)
      (fun ⟨a, b⟩ ↦ by have := congrArg Fin.val b.1; omega)
      (fun ⟨a, b⟩ ↦ by have := congrArg Fin.val b.1; omega)
      (fun ⟨a, b⟩ ↦ by omega) (f i' j')
  rw [hfilter]; simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_prod_eq_dite_add (i.1 + 1) j f, sum_prod_eq_dite_sub i.isLt j f,
    Finset.sum_comm (f := fun (i' : Fin H) (j' : Fin W) ↦
      if i' = i ∧ (j' : ℕ) = j.1 + 1 then f i' j' else 0),
    Finset.sum_comm (f := fun (i' : Fin H) (j' : Fin W) ↦
      if i' = i ∧ (j' : ℕ) + 1 = j.1 then f i' j' else 0)]
  have s3 : (∑ j' : Fin W, ∑ i' : Fin H, if i' = i ∧ (j' : ℕ) = j.1 + 1 then f i' j' else 0) =
      if h : j.1 + 1 < W then f i ⟨j.1 + 1, h⟩ else 0 := by
    have hswap : ∀ (j' : Fin W) (i' : Fin H),
        (i' = i ∧ (j' : ℕ) = j.1 + 1) ↔ ((j' : ℕ) = j.1 + 1 ∧ i' = i) := fun _ _ ↦ and_comm
    simp_rw [hswap]
    exact sum_prod_eq_dite_add (j.1 + 1) i (fun (j' : Fin W) (i' : Fin H) ↦ f i' j')
  have s4 : (∑ j' : Fin W, ∑ i' : Fin H, if i' = i ∧ (j' : ℕ) + 1 = j.1 then f i' j' else 0) =
      if h : 0 < j.1 then f i ⟨j.1 - 1, by omega⟩ else 0 := by
    have hswap : ∀ (j' : Fin W) (i' : Fin H),
        (i' = i ∧ (j' : ℕ) + 1 = j.1) ↔ ((j' : ℕ) + 1 = j.1 ∧ i' = i) := fun _ _ ↦ and_comm
    simp_rw [hswap]
    exact sum_prod_eq_dite_sub j.isLt i (fun (j' : Fin W) (i' : Fin H) ↦ f i' j')
  rw [s3, s4, grid2DVertexTV]

/-- `SimpleGraph` vertex-neighborhood TV sum identity for `grid2DSimpleGraph` and
`grid2DWeightedGraph`. -/
theorem sum_grid2DSimpleGraph_neighbor_tv_eq_two_mul_graphTVNorm
    (H W : ℕ) (y : Fin (H * W) → ℝ) :
    ∑ u : Fin (H * W), ∑ v ∈ (grid2DSimpleGraph H W).neighborFinset u, |y u - y v| =
      2 * graphTVNorm (grid2DWeightedGraph H W) y := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have h1 : (∑ i : Fin H, ∑ j : Fin W,
      ∑ v ∈ (grid2DSimpleGraph H W).neighborFinset (finProdFinEquiv (i, j)),
        |y (finProdFinEquiv (i, j)) - y v|) =
      ∑ i : Fin H, ∑ j : Fin W, grid2DVertexTV H W (fun p ↦ y (finProdFinEquiv p)) i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      grid2DVertexTV_eq_sum_neighborFinset H W y i j
  rw [h1, sum_grid2DVertexTV_eq_two_mul_graphTVNorm]; simp only [Equiv.apply_symm_apply]

end GraphTV

/-! ### 4. Generalized elastic net objective and convexity -/

section ElasticNetObjective

/-- Generalized elastic net EEG source-localization objective
`(1 / 2) * ‖L * X - B‖ ^ 2 + (lam ^ 2 / 2) * ‖X * D₁‖ ^ 2 + mu * ‖D₂ * X‖_{1,1}`. -/
noncomputable def eegElasticNetObj {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) (lam mu : ℝ) (X : Matrix (Fin n) (Fin T) ℝ) : ℝ :=
  (1 / 2) * ‖L * X - B‖ ^ 2 + (lam ^ 2 / 2) * ‖X * temporalDiffMatrix T‖ ^ 2 +
    mu * matrixL11Norm (graphTVMatrix G * X)

/-- Expansion of `eegElasticNetObj` in terms of columnwise data residuals, temporal finite
differences, and spatial `graphTVNorm` penalties. -/
theorem eegElasticNetObj_eq_sum {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) (lam mu : ℝ) (X : Matrix (Fin n) (Fin T) ℝ) :
    eegElasticNetObj L B G lam mu X =
      (1 / 2) * (∑ t : Fin T, ‖WithLp.toLp 2 (fun k ↦ (L * X) k t - B k t)‖ ^ 2) +
      (lam ^ 2 / 2) * (∑ s : Fin (T - 1), ∑ i : Fin n,
        (X i ⟨s, Nat.lt_of_lt_pred s.isLt⟩ -
          X i ⟨s + 1, Nat.add_lt_of_lt_sub s.isLt⟩) ^ 2) +
      mu * (∑ t : Fin T, graphTVNorm G (fun i ↦ X i t)) := by
  rw [eegElasticNetObj, sum_col_norm_sq_eq_frobenius_sq,
    frobenius_sq_mul_temporalDiffMatrix, matrixL11Norm_graphTVMatrix_mul]

private lemma convexOn_linear_frobenius_sq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℕ} (T : E →ₗ[ℝ] Matrix (Fin a) (Fin b) ℝ) (C : Matrix (Fin a) (Fin b) ℝ) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖T x - C‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hsum ↦ ?_⟩
  simp only [smul_eq_mul, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hlin : (T (α • x + β • y) - C) i j = α * (T x - C) i j + β * (T y - C) i j := by
    simp only [map_add, map_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hC : C i j = (α + β) * C i j := by rw [hsum, one_mul]
    linarith
  rw [hlin]
  have hdiff : α * (T x - C) i j ^ 2 + β * (T y - C) i j ^ 2 -
      (α * (T x - C) i j + β * (T y - C) i j) ^ 2 =
      α * β * ((T x - C) i j - (T y - C) i j) ^ 2 := by
    have hα' : α - α ^ 2 = α * β := by nlinarith
    have hβ' : β - β ^ 2 = α * β := by nlinarith
    ring_nf; linear_combination (T x - C) i j ^ 2 * hα' + (T y - C) i j ^ 2 * hβ'
  have hnn : 0 ≤ α * β * ((T x - C) i j - (T y - C) i j) ^ 2 := by positivity
  linarith

private lemma convexOn_linear_matrixL11Norm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℕ} (T : E →ₗ[ℝ] Matrix (Fin a) (Fin b) ℝ) :
    ConvexOn ℝ Set.univ (fun x : E ↦ matrixL11Norm (T x)) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ _ ↦ ?_⟩
  simp only [smul_eq_mul, matrixL11Norm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hlin : T (α • x + β • y) i j = α * T x i j + β * T y i j := by
    simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : |α * T x i j| = α * |T x i j| := by rw [abs_mul, abs_of_nonneg hα]
  have h2 : |β * T y i j| = β * |T y i j| := by rw [abs_mul, abs_of_nonneg hβ]
  rw [hlin, ← h1, ← h2]
  exact abs_add_le (α * T x i j) (β * T y i j)

/-- Convexity of `eegElasticNetObj` on `Set.univ` whenever `0 ≤ mu`. -/
theorem convexOn_eegElasticNetObj {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) (lam : ℝ) {mu : ℝ} (hmu : 0 ≤ mu) :
    ConvexOn ℝ Set.univ (eegElasticNetObj L B G lam mu) := by
  let T₁ : Matrix (Fin n) (Fin T) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin T) ℝ :=
    { toFun := fun X ↦ L * X, map_add' := Matrix.mul_add L, map_smul' := Matrix.mul_smul L }
  let T₂ : Matrix (Fin n) (Fin T) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin (T - 1)) ℝ :=
    { toFun := fun X ↦ X * temporalDiffMatrix T
      map_add' := fun X Y ↦ Matrix.add_mul X Y (temporalDiffMatrix T)
      map_smul' := fun c X ↦ Matrix.smul_mul c X (temporalDiffMatrix T) }
  let T₃ : Matrix (Fin n) (Fin T) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin T) ℝ :=
    { toFun := fun X ↦ graphTVMatrix G * X
      map_add' := Matrix.mul_add (graphTVMatrix G)
      map_smul' := Matrix.mul_smul (graphTVMatrix G) }
  have hc₁ : ConvexOn ℝ Set.univ
      (fun X : Matrix (Fin n) (Fin T) ℝ ↦ (1 / 2 : ℝ) * ‖L * X - B‖ ^ 2) :=
    (convexOn_linear_frobenius_sq T₁ B).smul (by positivity)
  have hc₂_raw := (convexOn_linear_frobenius_sq T₂ (0 : Matrix (Fin n) (Fin (T - 1)) ℝ)).smul
    (by positivity : 0 ≤ lam ^ 2 / 2)
  have hc₂_eq :
      (fun X : Matrix (Fin n) (Fin T) ℝ ↦ (lam ^ 2 / 2) * ‖X * temporalDiffMatrix T‖ ^ 2) =
      fun X : Matrix (Fin n) (Fin T) ℝ ↦ (lam ^ 2 / 2) * ‖T₂ X - 0‖ ^ 2 :=
    funext fun X ↦ by rw [sub_zero]; rfl
  have hc₂ : ConvexOn ℝ Set.univ
      (fun X : Matrix (Fin n) (Fin T) ℝ ↦ (lam ^ 2 / 2) * ‖X * temporalDiffMatrix T‖ ^ 2) := by
    rw [hc₂_eq]; exact hc₂_raw
  have hc₃ : ConvexOn ℝ Set.univ
      (fun X : Matrix (Fin n) (Fin T) ℝ ↦ mu * matrixL11Norm (graphTVMatrix G * X)) :=
    (convexOn_linear_matrixL11Norm T₃).smul hmu
  have hsum_eq : eegElasticNetObj L B G lam mu = fun X ↦
      ((1 / 2 : ℝ) * ‖L * X - B‖ ^ 2 + (lam ^ 2 / 2) * ‖X * temporalDiffMatrix T‖ ^ 2) +
        mu * matrixL11Norm (graphTVMatrix G * X) := funext fun _ ↦ rfl
  rw [hsum_eq]; exact (hc₁.add hc₂).add hc₃

end ElasticNetObjective

/-! ### 5. Scaled ADMM splitting, EEG augmented Lagrangian, and soft thresholding -/

section ADMMSplitting

/-- Scaled-dual augmented Lagrangian
`q(x) + r(y) + (eta ^ 2 / 2) * ‖Q x + R y - v + c‖ ^ 2 - (eta ^ 2 / 2) * ‖c‖ ^ 2`. -/
noncomputable def scaledAugLagrangian {H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    (q : H₁ → ℝ) (r : H₂ → ℝ) (Q : H₁ →L[ℝ] H₃) (R : H₂ →L[ℝ] H₃)
    (v : H₃) (eta : ℝ) (x : H₁) (y : H₂) (c : H₃) : ℝ :=
  q x + r y + (eta ^ 2 / 2) * ‖Q x + R y - v + c‖ ^ 2 - (eta ^ 2 / 2) * ‖c‖ ^ 2

/-- Exact equivalence between `scaledAugLagrangian` and `ADMM.admmAugLagrangian`. -/
theorem coe_scaledAugLagrangian_eq_admmAugLagrangian {H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    (q : H₁ → ℝ) (r : H₂ → ℝ) (Q : H₁ →L[ℝ] H₃) (R : H₂ →L[ℝ] H₃)
    (v : H₃) (eta : ℝ) (x : H₁) (y : H₂) (c : H₃) :
    (scaledAugLagrangian q r Q R v eta x y c : EReal) =
      ADMM.admmAugLagrangian (fun u ↦ (q u : EReal)) (fun w ↦ (r w : EReal))
        Q R v (eta ^ 2) x y (eta ^ 2 • c) := by
  rw [ADMM.admmAugLagrangian_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  rw [scaledAugLagrangian, norm_add_sq_real, real_inner_smul_left, real_inner_comm c]; ring

/-- Minimizing `scaledAugLagrangian` in `x` is equivalent to `ADMM.IsAdmmXMin`. -/
theorem isMinOn_scaledAugLagrangian_x_iff_isAdmmXMin {H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    (q : H₁ → ℝ) (r : H₂ → ℝ) (Q : H₁ →L[ℝ] H₃) (R : H₂ →L[ℝ] H₃)
    (v : H₃) (eta : ℝ) (x : H₁) (y : H₂) (c : H₃) :
    IsMinOn (fun u ↦ scaledAugLagrangian q r Q R v eta u y c) Set.univ x ↔
      ADMM.IsAdmmXMin q Q R v (eta ^ 2) y (eta ^ 2 • c) x := by
  rw [ADMM.isAdmmXMin_iff_augLagrangian (g := fun w ↦ (r w : EReal))
    (EReal.coe_ne_bot (r y)) (EReal.coe_ne_top (r y)), isMinOn_univ_iff]
  refine forall_congr' fun u ↦ ?_
  rw [← coe_scaledAugLagrangian_eq_admmAugLagrangian,
    ← coe_scaledAugLagrangian_eq_admmAugLagrangian, EReal.coe_le_coe_iff]

/-- Minimizing `scaledAugLagrangian` in `y` is equivalent to `ADMM.IsAdmmZMin`. -/
theorem isMinOn_scaledAugLagrangian_y_iff_isAdmmZMin {H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    (q : H₁ → ℝ) (r : H₂ → ℝ) (Q : H₁ →L[ℝ] H₃) (R : H₂ →L[ℝ] H₃)
    (v : H₃) (eta : ℝ) (x : H₁) (y : H₂) (c : H₃) :
    IsMinOn (fun w ↦ scaledAugLagrangian q r Q R v eta x w c) Set.univ y ↔
      ADMM.IsAdmmZMin (fun w ↦ (r w : EReal)) Q R v (eta ^ 2) x (eta ^ 2 • c) y := by
  rw [ADMM.isAdmmZMin_iff_augLagrangian (f := fun u ↦ (q u : EReal))
    (EReal.coe_ne_bot (q x)) (EReal.coe_ne_top (q x)), isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  rw [← coe_scaledAugLagrangian_eq_admmAugLagrangian,
    ← coe_scaledAugLagrangian_eq_admmAugLagrangian, EReal.coe_le_coe_iff]

/-- Augmented Lagrangian for the EEG generalized elastic net problem. -/
noncomputable def eegAugLagrangian {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) (lam mu eta : ℝ)
    (X : Matrix (Fin n) (Fin T) ℝ) (Y C : Matrix (Fin m) (Fin T) ℝ) : ℝ :=
  (1 / 2) * ‖L * X - B‖ ^ 2 + (lam ^ 2 / 2) * ‖X * temporalDiffMatrix T‖ ^ 2 +
    mu * matrixL11Norm Y + (eta ^ 2 / 2) * ‖graphTVMatrix G * X - Y + C‖ ^ 2 -
    (eta ^ 2 / 2) * ‖C‖ ^ 2

/-- Least-squares `X`-update objective in ADMM for the EEG augmented Lagrangian. -/
noncomputable def eegXUpdateObj {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) (lam eta : ℝ)
    (Y C : Matrix (Fin m) (Fin T) ℝ) (X : Matrix (Fin n) (Fin T) ℝ) : ℝ :=
  (1 / 2) * ‖L * X - B‖ ^ 2 + (lam ^ 2 / 2) * ‖X * temporalDiffMatrix T‖ ^ 2 +
    (eta ^ 2 / 2) * ‖graphTVMatrix G * X - Y + C‖ ^ 2

/-- Relation between `eegAugLagrangian` and `eegXUpdateObj` separating `X`-independent terms. -/
theorem eegAugLagrangian_eq_eegXUpdateObj_add {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) (lam mu eta : ℝ)
    (X : Matrix (Fin n) (Fin T) ℝ) (Y C : Matrix (Fin m) (Fin T) ℝ) :
    eegAugLagrangian L B G lam mu eta X Y C =
      eegXUpdateObj L B G lam eta Y C X + (mu * matrixL11Norm Y - (eta ^ 2 / 2) * ‖C‖ ^ 2) := by
  rw [eegAugLagrangian, eegXUpdateObj]; ring

/-- Equivalence of minimizing `X ↦ eegAugLagrangian L B G lam mu eta X Y C` with minimizing
`eegXUpdateObj L B G lam eta Y C`. -/
theorem isMinOn_eegAugLagrangian_x_iff {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) (lam mu eta : ℝ)
    (X : Matrix (Fin n) (Fin T) ℝ) (Y C : Matrix (Fin m) (Fin T) ℝ) :
    IsMinOn (fun X' ↦ eegAugLagrangian L B G lam mu eta X' Y C) Set.univ X ↔
      IsMinOn (eegXUpdateObj L B G lam eta Y C) Set.univ X := by
  simp only [isMinOn_univ_iff]
  refine forall_congr' fun X' ↦ ?_
  rw [eegAugLagrangian_eq_eegXUpdateObj_add, eegAugLagrangian_eq_eegXUpdateObj_add]
  exact add_le_add_iff_right _

/-- Entrywise matrix soft-thresholding operator
`S_τ(M)_{e,t} = \mathrm{sign}(M_{e,t}) \max(|M_{e,t}| - τ, 0)`. -/
noncomputable def matrixSoftThreshold {m T : ℕ} (τ : ℝ) (M : Matrix (Fin m) (Fin T) ℝ) :
    Matrix (Fin m) (Fin T) ℝ :=
  fun e t ↦ Real.sign (M e t) * max (|M e t| - τ) 0

/-- Entrywise evaluation of `matrixSoftThreshold`. -/
@[simp, grind =]
theorem matrixSoftThreshold_apply {m T : ℕ} (τ : ℝ) (M : Matrix (Fin m) (Fin T) ℝ)
    (e : Fin m) (t : Fin T) :
    matrixSoftThreshold τ M e t = Real.sign (M e t) * max (|M e t| - τ) 0 := rfl

/-- For nonnegative threshold `0 ≤ τ`, `matrixSoftThreshold τ M e t` equals
`Real.softThreshold τ (M e t)`. -/
theorem matrixSoftThreshold_eq_softThreshold {m T : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (M : Matrix (Fin m) (Fin T) ℝ) (e : Fin m) (t : Fin T) :
    matrixSoftThreshold τ M e t = Real.softThreshold τ (M e t) := by
  rw [matrixSoftThreshold_apply, Real.softThreshold_def]
  rcases lt_trichotomy (M e t) 0 with hneg | hzero | hpos
  · have hmax : max (M e t - τ) 0 = 0 := max_eq_right (by linarith)
    rw [Real.sign_of_neg hneg, abs_of_neg hneg, hmax]; ring
  · rw [hzero, Real.sign_zero, zero_mul, neg_zero, sub_self]
  · have hmax : max (-M e t - τ) 0 = 0 := max_eq_right (by linarith)
    rw [Real.sign_of_pos hpos, abs_of_pos hpos, hmax]; ring

private lemma eegAugLagrangian_eq_proximal_sum {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) (lam mu : ℝ) {eta : ℝ} (hη : eta ≠ 0)
    (X : Matrix (Fin n) (Fin T) ℝ) (Y C : Matrix (Fin m) (Fin T) ℝ) :
    eegAugLagrangian L B G lam mu eta X Y C =
      ((1 / 2) * ‖L * X - B‖ ^ 2 + (lam ^ 2 / 2) * ‖X * temporalDiffMatrix T‖ ^ 2 -
        (eta ^ 2 / 2) * ‖C‖ ^ 2) +
      eta ^ 2 * ∑ e : Fin m, ∑ t : Fin T,
        ((1 / 2) * ((graphTVMatrix G * X + C) e t - Y e t) ^ 2 +
          (mu / eta ^ 2) * |Y e t|) := by
  rw [eegAugLagrangian, matrixL11Norm,
    frobenius_norm_sq_eq_sum_sq (graphTVMatrix G * X - Y + C)]
  have hterm : ∀ (e : Fin m) (t : Fin T),
      mu * |Y e t| + (eta ^ 2 / 2) * (graphTVMatrix G * X - Y + C) e t ^ 2 =
        eta ^ 2 * ((1 / 2) * ((graphTVMatrix G * X + C) e t - Y e t) ^ 2 +
          (mu / eta ^ 2) * |Y e t|) := fun e t ↦ by
    have hη2 : eta ^ 2 ≠ 0 := pow_ne_zero 2 hη
    have hentry : (graphTVMatrix G * X - Y + C) e t = (graphTVMatrix G * X + C) e t - Y e t := by
      simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    have hcancel : eta ^ 2 * ((mu / eta ^ 2) * |Y e t|) = mu * |Y e t| := by
      rw [← mul_assoc, mul_div_cancel₀ mu hη2]
    rw [hentry, mul_add, hcancel]; ring
  have hsum : mu * (∑ e : Fin m, ∑ t : Fin T, |Y e t|) +
      (eta ^ 2 / 2) * (∑ e : Fin m, ∑ t : Fin T, (graphTVMatrix G * X - Y + C) e t ^ 2) =
      eta ^ 2 * ∑ e : Fin m, ∑ t : Fin T,
        ((1 / 2) * ((graphTVMatrix G * X + C) e t - Y e t) ^ 2 +
          (mu / eta ^ 2) * |Y e t|) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ hterm e t
  linarith

/-- Unique global optimality of `matrixSoftThreshold` for the `Y`-subproblem of
`eegAugLagrangian`. -/
theorem eegAugLagrangian_y_min_iff_eq_matrixSoftThreshold {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) (lam : ℝ) {mu eta : ℝ} (hmu : 0 ≤ mu) (hη : eta ≠ 0)
    (X : Matrix (Fin n) (Fin T) ℝ) (Y C : Matrix (Fin m) (Fin T) ℝ) :
    (∀ Y' : Matrix (Fin m) (Fin T) ℝ,
        eegAugLagrangian L B G lam mu eta X Y C ≤
          eegAugLagrangian L B G lam mu eta X Y' C) ↔
      Y = matrixSoftThreshold (mu / eta ^ 2) (graphTVMatrix G * X + C) := by
  set M : Matrix (Fin m) (Fin T) ℝ := graphTVMatrix G * X + C
  set τ : ℝ := mu / eta ^ 2
  have hτ : 0 ≤ τ := div_nonneg hmu (sq_nonneg eta)
  have hη2_pos : 0 < eta ^ 2 := sq_pos_of_ne_zero hη
  constructor
  · intro hmin; ext e₀ t₀
    rw [matrixSoftThreshold_eq_softThreshold hτ M e₀ t₀,
      ← Real.proximal_le_forall_iff_eq_softThreshold hτ (M e₀ t₀) (Y e₀ t₀)]
    intro θ
    let Y' : Matrix (Fin m) (Fin T) ℝ := fun e t ↦ if e = e₀ ∧ t = t₀ then θ else Y e t
    have hle := hmin Y'
    rw [eegAugLagrangian_eq_proximal_sum L B G lam mu hη X Y C,
      eegAugLagrangian_eq_proximal_sum L B G lam mu hη X Y' C] at hle
    have hsum_le :
        (∑ e : Fin m, ∑ t : Fin T, ((1 / 2) * (M e t - Y e t) ^ 2 + τ * |Y e t|)) ≤
        (∑ e : Fin m, ∑ t : Fin T, ((1 / 2) * (M e t - Y' e t) ^ 2 + τ * |Y' e t|)) :=
      le_of_mul_le_mul_left (by linarith) hη2_pos
    let q : Fin m → Fin T → ℝ := fun e t ↦ (1 / 2) * (M e t - Y e t) ^ 2 + τ * |Y e t|
    let q' : Fin m → Fin T → ℝ := fun e t ↦ (1 / 2) * (M e t - Y' e t) ^ 2 + τ * |Y' e t|
    have hdiff_sum : (∑ e : Fin m, ∑ t : Fin T, q' e t) - (∑ e : Fin m, ∑ t : Fin T, q e t) =
        q' e₀ t₀ - q e₀ t₀ := by
      rw [← Finset.sum_sub_distrib]
      have hrow : ∀ e : Fin m, (∑ t : Fin T, q' e t) - (∑ t : Fin T, q e t) =
          if e = e₀ then q' e₀ t₀ - q e₀ t₀ else 0 := fun e ↦ by
        rw [← Finset.sum_sub_distrib]
        by_cases he : e = e₀
        · subst he; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          refine Finset.sum_eq_single t₀ (fun t _ ht ↦ ?_) (fun ht ↦ absurd (Finset.mem_univ t₀) ht)
          have hY : Y' e t = Y e t := ite_eq_right_iff.mpr (fun h ↦ absurd h.2 ht)
          simp [q, q', hY]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he)]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          have hY : Y' e t = Y e t := ite_eq_right_iff.mpr (fun h ↦ absurd h.1 he)
          simp [q, q', hY]
      simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hq_le : q e₀ t₀ ≤ q' e₀ t₀ := by
      have h0 : 0 ≤ (∑ e : Fin m, ∑ t : Fin T, q' e t) - (∑ e : Fin m, ∑ t : Fin T, q e t) :=
        sub_nonneg.mpr hsum_le
      rw [hdiff_sum] at h0; exact sub_nonneg.mp h0
    have hY'₀ : Y' e₀ t₀ = θ := ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)
    simpa [q, q', hY'₀] using hq_le
  · rintro rfl Y'
    rw [eegAugLagrangian_eq_proximal_sum L B G lam mu hη X _ C,
      eegAugLagrangian_eq_proximal_sum L B G lam mu hη X Y' C]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hη2_pos.le) _
    refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    rw [matrixSoftThreshold_eq_softThreshold hτ M e t]
    exact (Real.proximal_le_forall_iff_eq_softThreshold hτ (M e t)
      (Real.softThreshold τ (M e t))).mpr rfl (Y' e t)

/-- `IsMinOn` formulation of unique global optimality of `matrixSoftThreshold` for `Y`. -/
theorem isMinOn_eegAugLagrangian_y_iff {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) (lam : ℝ) {mu eta : ℝ} (hmu : 0 ≤ mu) (hη : eta ≠ 0)
    (X : Matrix (Fin n) (Fin T) ℝ) (Y C : Matrix (Fin m) (Fin T) ℝ) :
    IsMinOn (fun Y' ↦ eegAugLagrangian L B G lam mu eta X Y' C) Set.univ Y ↔
      Y = matrixSoftThreshold (mu / eta ^ 2) (graphTVMatrix G * X + C) := by
  rw [isMinOn_univ_iff]
  exact eegAugLagrangian_y_min_iff_eq_matrixSoftThreshold L B G lam hmu hη X Y C

end ADMMSplitting

/-! ### 6. Non-vacuity and benchmark witnesses -/

section BenchmarkWitnesses

/-- Non-vacuity witness on a 2-node, 1-edge weighted graph over 2 time steps. -/
theorem two_node_benchmark_witness :
    let G : WeightedEdgeGraph 2 1 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2⟩
    let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 2 else 0
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 3 else 1
    graphTVMatrix G * X =
        (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if (j : ℕ) = 0 then (4 : ℝ) else 0) ∧
      eegElasticNetObj L B G 1 1 X = 10 := by
  intro G L B X
  have hD₂ : graphTVMatrix G * X =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if (j : ℕ) = 0 then (4 : ℝ) else 0 := by
    rw [← Matrix.ext_iff]
    refine Fin.forall_fin_one.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      · rw [graphTVMatrix_mul_apply]; dsimp only [G, X, Matrix.of_apply]; norm_num
  refine ⟨hD₂, ?_⟩
  rw [eegElasticNetObj_eq_sum]
  have h1 : (∑ t : Fin 2, ‖WithLp.toLp 2 (fun k ↦ (L * X) k t - B k t)‖ ^ 2) = 8 := by
    rw [Fin.sum_univ_two]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [L, X, B]
  have h2 : (∑ s : Fin (2 - 1), ∑ i : Fin 2,
      (X i ⟨s, Nat.lt_of_lt_pred s.isLt⟩ -
        X i ⟨s + 1, Nat.add_lt_of_lt_sub s.isLt⟩) ^ 2) = 4 := by
    rw [Fin.sum_univ_one, Fin.sum_univ_two]; dsimp only [X, Matrix.of_apply]; norm_num
  have h3 : (∑ t : Fin 2, graphTVNorm G (fun i ↦ X i t)) = 4 := by
    rw [Fin.sum_univ_two, graphTVNorm, graphTVNorm, Fin.sum_univ_one]
    dsimp only [G, X, Matrix.of_apply]; norm_num
  rw [h1, h2, h3]; norm_num

/-- Non-vacuity witness for `grid2DWeightedGraph 2 2` (`4` vertices, `4` edges). -/
theorem grid2D_two_by_two_benchmark_witness :
    let x : Fin 2 × Fin 2 → ℝ := fun p ↦ (p.1 : ℝ) + 2 * (p.2 : ℝ)
    graphTVNorm (grid2DWeightedGraph 2 2) (fun k ↦ x (finProdFinEquiv.symm k)) = 6 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, grid2DVertexTV 2 2 x i j) = 12 := by
  intro x
  have hsum := sum_grid2DVertexTV_eq_two_mul_graphTVNorm 2 2 x
  have htv : graphTVNorm (grid2DWeightedGraph 2 2) (fun k ↦ x (finProdFinEquiv.symm k)) = 6 := by
    rw [graphTVNorm]; dsimp only [grid2DWeightedGraph]; simp_rw [one_mul]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
      ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp [x]; norm_num
  refine ⟨htv, ?_⟩
  rw [hsum, htv]; norm_num

end BenchmarkWitnesses

end Papers.arxiv_2502_20304
