module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Nadezda Sukhorukova,
   "Nonsmooth Optimisation and neural networks", arXiv:2503.01860,
   https://arxiv.org/abs/2503.01860. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Quasidifferential.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Problem Formulation, Deviation Functions, and Quasiconvexity

Formalization of the discrete uniform-approximation neural network problem, augmented feature
vectors, single-piece deviation and maximal deviation functionals, active maximal-deviation index
sets, Leaky ReLU activation properties, and quasiconvexity of the single-piece uniform loss from
Peiris and Sukhorukova (`arXiv:2503.01860`, Sections 4–5).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_01860.augFeature`: augmented feature vector `(1, T)^T ∈ ℝ^{d+1}` with
  coordinate lemmas `augFeature_zero`, `augFeature_succ`, and inner-product expansion
  `inner_augFeature`.
- `Papers.arxiv_2503_01860.multiPieceApprox`, `Papers.arxiv_2503_01860.multiPieceUniformError`:
  `n`-piece single-hidden-layer approximation and its discrete uniform approximation error.
- `Papers.arxiv_2503_01860.deviation`, `Papers.arxiv_2503_01860.maxDeviation`: single-piece
  (`n = 1, a = 1`) signed deviation `δ(W, T_j)` and maximal absolute deviation `Δ(W)`, together with
  `maxDeviation_nonneg`, `abs_deviation_le_maxDeviation`, `maxDeviation_le_iff`,
  `maxDeviation_eq_sup'`, and `maxDeviation_eq_max_pos_neg`.
- `Papers.arxiv_2503_01860.activeMaxSet`, `Papers.arxiv_2503_01860.posActiveStrictSet`,
  `Papers.arxiv_2503_01860.negActiveStrictSet`, `Papers.arxiv_2503_01860.posActiveSet`,
  `Papers.arxiv_2503_01860.negActiveSet`: active index sets where maximal deviation is attained,
  with membership characterizations, strict-positivity equivalences, disjointness, and union
  identities.
- `Papers.arxiv_2503_01860.leakyRelu`, `Papers.arxiv_2503_01860.leakyRelu_smul_of_nonneg`,
  `Papers.arxiv_2503_01860.strictMono_leakyRelu`: Leaky ReLU activation, positive homogeneity,
  and strict monotonicity for `0 < α`.
- `Papers.arxiv_2503_01860.quasiconvexOn_maxDeviation_of_strictMono`: quasiconvexity of
  `W ↦ maxDeviation σ T f W` on `Set.univ` for every strictly increasing activation `σ`.
-/

public section

namespace Papers.arxiv_2503_01860

open scoped RealInnerProductSpace

/-! ### Augmented Feature Vectors -/

/-- Augmented feature vector `E = (1, t)^T ∈ ℝ^{d+1}` prepending the bias coordinate `1` to
`t ∈ ℝ^d`. -/
noncomputable def augFeature {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons (1 : ℝ) (WithLp.ofLp t))

/-- Definitional unfolding of `augFeature`. -/
theorem augFeature_def {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) :
    augFeature t = WithLp.toLp 2 (Fin.cons (1 : ℝ) (WithLp.ofLp t)) := by
  unfold augFeature; rfl

/-- The bias (zeroth) coordinate of `augFeature t` equals `1`. -/
@[simp, grind =]
theorem augFeature_zero {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) :
    augFeature t 0 = 1 := by
  unfold augFeature; rfl

/-- The `i.succ` coordinate of `augFeature t` equals `t i`. -/
@[simp, grind =]
theorem augFeature_succ {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    augFeature t i.succ = t i := by
  unfold augFeature; rfl

/-- Inner product of a combined parameter vector `W = (w₀, w)^T ∈ ℝ^{d+1}` with `augFeature t`
expands as `w₀ + ∑ i, w_i * t_i`. -/
theorem inner_augFeature {d : ℕ} (W : EuclideanSpace ℝ (Fin (d + 1)))
    (t : EuclideanSpace ℝ (Fin d)) :
    ⟪W, augFeature t⟫ = W 0 + ∑ i : Fin d, W i.succ * t i := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp [inner, mul_comm]

/-! ### Multi-Piece Discrete Uniform Approximation Problem -/

/-- `n`-piece neural network approximation `x ↦ ∑ i, a_i * σ (⟪w_i, x⟫ + w₀_i)` on `ℝ^d`. -/
noncomputable def multiPieceApprox {n d : ℕ} (σ : ℝ → ℝ) (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, a i * σ (⟪w i, x⟫ + w₀ i)

/-- Definitional unfolding of `multiPieceApprox`. -/
theorem multiPieceApprox_def {n d : ℕ} (σ : ℝ → ℝ) (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin n → ℝ) :
    multiPieceApprox σ a w w₀ = fun x ↦ ∑ i : Fin n, a i * σ (⟪w i, x⟫ + w₀ i) := by
  unfold multiPieceApprox; rfl

/-- Evaluation formula for `multiPieceApprox`. -/
@[simp, grind =]
theorem multiPieceApprox_apply {n d : ℕ} (σ : ℝ → ℝ) (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    multiPieceApprox σ a w w₀ x = ∑ i : Fin n, a i * σ (⟪w i, x⟫ + w₀ i) := by
  unfold multiPieceApprox; rfl

/-- Discrete uniform (Chebyshev) approximation error
`sup_{j} |∑ i, a_i * σ (⟪w_i, T_j⟫ + w₀_i) - f_j|` over dataset points `T : Fin N → ℝ^d`. -/
noncomputable def multiPieceUniformError {N n d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ) (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin n → ℝ) : ℝ :=
  sSup (Set.range fun j : Fin N ↦ |multiPieceApprox σ a w w₀ (T j) - f j|)

/-- Definitional unfolding of `multiPieceUniformError`. -/
theorem multiPieceUniformError_def {N n d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ) (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin n → ℝ) :
    multiPieceUniformError σ T f a w w₀ =
      sSup (Set.range fun j : Fin N ↦ |multiPieceApprox σ a w w₀ (T j) - f j|) := by
  unfold multiPieceUniformError; rfl

/-- Evaluation formula for `multiPieceUniformError`. -/
theorem multiPieceUniformError_apply {N n d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ) (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin n → ℝ) :
    multiPieceUniformError σ T f a w w₀ =
      sSup (Set.range fun j : Fin N ↦ |multiPieceApprox σ a w w₀ (T j) - f j|) := by
  unfold multiPieceUniformError; rfl

/-- The discrete uniform approximation error is always nonnegative. -/
theorem multiPieceUniformError_nonneg {N n d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ) (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin n → ℝ) :
    0 ≤ multiPieceUniformError σ T f a w w₀ := by
  rw [multiPieceUniformError_def]
  exact Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)

/-! ### Single-Piece Deviation Function and Maximal Absolute Deviation -/

/-- Single-piece (`n = 1, a = 1`) signed deviation `δ(W, T_j) = σ ⟪W, E_j⟫ - f_j` at sample
index `j : Fin N`. -/
noncomputable def deviation {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin N) : ℝ :=
  σ ⟪W, augFeature (T j)⟫ - f j

/-- Definitional unfolding of `deviation`. -/
theorem deviation_def {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) :
    deviation σ T f W = fun j ↦ σ ⟪W, augFeature (T j)⟫ - f j := by
  unfold deviation; rfl

/-- Evaluation formula for `deviation`. -/
@[simp, grind =]
theorem deviation_apply {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin N) :
    deviation σ T f W j = σ ⟪W, augFeature (T j)⟫ - f j := by
  unfold deviation; rfl

/-- Maximal absolute deviation `Δ(W) = sup_{j : Fin N} |δ(W, T_j)|` for single-piece
approximation with combined weight vector `W ∈ ℝ^{d+1}`. -/
noncomputable def maxDeviation {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  sSup (Set.range fun j : Fin N ↦ |deviation σ T f W j|)

/-- Definitional unfolding of `maxDeviation`. -/
theorem maxDeviation_def {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) :
    maxDeviation σ T f W = sSup (Set.range fun j : Fin N ↦ |deviation σ T f W j|) := by
  unfold maxDeviation; rfl

/-- Single-piece (`n = 1, a = 1`) approximation with bias `W 0` and weights `i ↦ W i.succ`
agrees with `σ ⟪W, augFeature x⟫`. -/
theorem multiPieceApprox_one_eq_inner_augFeature {d : ℕ} (σ : ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) (x : EuclideanSpace ℝ (Fin d)) :
    multiPieceApprox σ (fun _ : Fin 1 ↦ 1)
      (fun _ : Fin 1 ↦ WithLp.toLp 2 fun i : Fin d ↦ W i.succ)
      (fun _ : Fin 1 ↦ W 0) x = σ ⟪W, augFeature x⟫ := by
  rw [multiPieceApprox_apply, Finset.univ_unique, Finset.sum_singleton, one_mul,
    inner_augFeature, add_comm]
  congr 1
  rw [PiLp.inner_apply]
  simp [inner, mul_comm]

/-- `maxDeviation` coincides with `multiPieceUniformError` in the single-piece case `n = 1`,
`a = 1`. -/
theorem maxDeviation_eq_multiPieceUniformError_one {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    maxDeviation σ T f W =
      multiPieceUniformError σ T f (fun _ : Fin 1 ↦ 1)
        (fun _ : Fin 1 ↦ WithLp.toLp 2 fun i : Fin d ↦ W i.succ)
        (fun _ : Fin 1 ↦ W 0) := by
  rw [maxDeviation_def, multiPieceUniformError_def]
  simp only [deviation_apply, multiPieceApprox_one_eq_inner_augFeature]

/-- The maximal absolute deviation `maxDeviation σ T f W` is always nonnegative. -/
theorem maxDeviation_nonneg {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) :
    0 ≤ maxDeviation σ T f W := by
  rw [maxDeviation_def]
  exact Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)

/-- Every sample's absolute deviation is bounded above by `maxDeviation σ T f W`. -/
theorem abs_deviation_le_maxDeviation {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin N) :
    |deviation σ T f W j| ≤ maxDeviation σ T f W := by
  rw [maxDeviation_def]
  exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self j)

/-- For `0 ≤ L`, `maxDeviation σ T f W ≤ L` holds if and only if `|deviation σ T f W j| ≤ L` for
every sample index `j : Fin N`. -/
theorem maxDeviation_le_iff {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) {L : ℝ} (hL : 0 ≤ L) :
    maxDeviation σ T f W ≤ L ↔ ∀ j : Fin N, |deviation σ T f W j| ≤ L := by
  refine ⟨fun h j ↦ (abs_deviation_le_maxDeviation σ T f W j).trans h, fun h ↦ ?_⟩
  rw [maxDeviation_def]
  exact Real.sSup_le (Set.forall_mem_range.mpr h) hL

/-- When `0 < N`, `maxDeviation σ T f W` equals the finite supremum `Finset.univ.sup'` of the
absolute deviations. -/
theorem maxDeviation_eq_sup' {N d : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    maxDeviation σ T f W =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun j ↦ |deviation σ T f W j| := by
  let g : Fin N → ℝ := fun j ↦ |deviation σ T f W j|
  have hle : ∀ j : Fin N, g j ≤ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ g :=
    fun j ↦ Finset.le_sup' (f := g) (Finset.mem_univ j)
  have hnonneg : 0 ≤ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ g :=
    (abs_nonneg (deviation σ T f W ⟨0, hN⟩)).trans (hle ⟨0, hN⟩)
  rw [maxDeviation_def]
  refine le_antisymm ?_ ?_
  · exact Real.sSup_le (Set.forall_mem_range.mpr hle) hnonneg
  · exact Finset.sup'_le _ _ fun j _ ↦
      le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self j)

/-- Equivalent minimax formulation of `maxDeviation` as the supremum over `j` of
`max (deviation σ T f W j) (-deviation σ T f W j)`. -/
theorem maxDeviation_eq_max_pos_neg {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    maxDeviation σ T f W =
      sSup (Set.range fun j : Fin N ↦ max (deviation σ T f W j) (-deviation σ T f W j)) := by
  rw [maxDeviation_def]
  simp only [abs_eq_max_neg]

/-! ### Active Maximal-Deviation Index Sets -/

/-- Index set of all sample points attaining the maximal absolute deviation `maxDeviation`. -/
noncomputable def activeMaxSet {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j ↦ |deviation σ T f W j| = maxDeviation σ T f W

/-- Definitional unfolding of `activeMaxSet`. -/
theorem activeMaxSet_def {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) :
    activeMaxSet σ T f W =
      @Finset.filter (Fin N) (fun j ↦ |deviation σ T f W j| = maxDeviation σ T f W)
        (Classical.decPred _) Finset.univ := by
  unfold activeMaxSet; rfl

/-- Membership characterization for `activeMaxSet`. -/
@[simp, grind =]
theorem mem_activeMaxSet_iff {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin N) :
    j ∈ activeMaxSet σ T f W ↔ |deviation σ T f W j| = maxDeviation σ T f W := by
  unfold activeMaxSet
  simp

/-- Index set `ℙ(W)` of maximal absolute deviation points with nonnegative signed deviation
`0 ≤ δ(W, T_j)`. -/
noncomputable def posActiveStrictSet {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j ↦
    |deviation σ T f W j| = maxDeviation σ T f W ∧ 0 ≤ deviation σ T f W j

/-- Definitional unfolding of `posActiveStrictSet`. -/
theorem posActiveStrictSet_def {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    posActiveStrictSet σ T f W = @Finset.filter (Fin N)
      (fun j ↦ |deviation σ T f W j| = maxDeviation σ T f W ∧ 0 ≤ deviation σ T f W j)
      (Classical.decPred _) Finset.univ := by
  unfold posActiveStrictSet; ext j; simp

/-- Membership characterization for `posActiveStrictSet`. -/
@[simp, grind =]
theorem mem_posActiveStrictSet_iff {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin N) :
    j ∈ posActiveStrictSet σ T f W ↔
      |deviation σ T f W j| = maxDeviation σ T f W ∧ 0 ≤ deviation σ T f W j := by
  unfold posActiveStrictSet
  simp

/-- Index set `ℕ(W)` of maximal absolute deviation points with strictly negative signed deviation
`δ(W, T_j) < 0`. -/
noncomputable def negActiveStrictSet {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j ↦
    |deviation σ T f W j| = maxDeviation σ T f W ∧ deviation σ T f W j < 0

/-- Definitional unfolding of `negActiveStrictSet`. -/
theorem negActiveStrictSet_def {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    negActiveStrictSet σ T f W = @Finset.filter (Fin N)
      (fun j ↦ |deviation σ T f W j| = maxDeviation σ T f W ∧ deviation σ T f W j < 0)
      (Classical.decPred _) Finset.univ := by
  unfold negActiveStrictSet; ext j; simp

/-- Membership characterization for `negActiveStrictSet`. -/
@[simp, grind =]
theorem mem_negActiveStrictSet_iff {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin N) :
    j ∈ negActiveStrictSet σ T f W ↔
      |deviation σ T f W j| = maxDeviation σ T f W ∧ deviation σ T f W j < 0 := by
  unfold negActiveStrictSet
  simp

/-- Active positive-branch index set `𝓡(W) = {j | δ(W, T_j) = Δ(W)}`. -/
noncomputable def posActiveSet {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j ↦ deviation σ T f W j = maxDeviation σ T f W

/-- Definitional unfolding of `posActiveSet`. -/
theorem posActiveSet_def {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    posActiveSet σ T f W =
      @Finset.filter (Fin N) (fun j ↦ deviation σ T f W j = maxDeviation σ T f W)
        (Classical.decPred _) Finset.univ := by
  unfold posActiveSet; rfl

/-- Membership characterization for `posActiveSet`. -/
@[simp, grind =]
theorem mem_posActiveSet_iff {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin N) :
    j ∈ posActiveSet σ T f W ↔ deviation σ T f W j = maxDeviation σ T f W := by
  unfold posActiveSet
  simp

/-- Active negative-branch index set `𝒬(W) = {j | -δ(W, T_j) = Δ(W)}`. -/
noncomputable def negActiveSet {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j ↦ -deviation σ T f W j = maxDeviation σ T f W

/-- Definitional unfolding of `negActiveSet`. -/
theorem negActiveSet_def {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    negActiveSet σ T f W =
      @Finset.filter (Fin N) (fun j ↦ -deviation σ T f W j = maxDeviation σ T f W)
        (Classical.decPred _) Finset.univ := by
  unfold negActiveSet; rfl

/-- Membership characterization for `negActiveSet`. -/
@[simp, grind =]
theorem mem_negActiveSet_iff {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin N) :
    j ∈ negActiveSet σ T f W ↔ -deviation σ T f W j = maxDeviation σ T f W := by
  unfold negActiveSet
  simp

/-- When `0 < maxDeviation σ T f W`, `posActiveSet` coincides with `posActiveStrictSet`. -/
theorem posActiveSet_eq_posActiveStrictSet_of_pos {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) (hpos : 0 < maxDeviation σ T f W) :
    posActiveSet σ T f W = posActiveStrictSet σ T f W := by
  ext j
  simp only [mem_posActiveSet_iff, mem_posActiveStrictSet_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h0 : 0 ≤ deviation σ T f W j := h.symm ▸ hpos.le
    exact ⟨by rw [abs_of_nonneg h0, h], h0⟩
  · rwa [abs_of_nonneg h2] at h1

/-- When `0 < maxDeviation σ T f W`, `negActiveSet` coincides with `negActiveStrictSet`. -/
theorem negActiveSet_eq_negActiveStrictSet_of_pos {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) (hpos : 0 < maxDeviation σ T f W) :
    negActiveSet σ T f W = negActiveStrictSet σ T f W := by
  ext j
  simp only [mem_negActiveSet_iff, mem_negActiveStrictSet_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h0 : deviation σ T f W j < 0 := by linarith
    exact ⟨by rw [abs_of_neg h0, h], h0⟩
  · rwa [abs_of_neg h2] at h1

/-- When `0 < maxDeviation σ T f W`, `posActiveSet` and `negActiveSet` are disjoint. -/
theorem disjoint_posActiveSet_negActiveSet_of_pos {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) (hpos : 0 < maxDeviation σ T f W) :
    Disjoint (posActiveSet σ T f W) (negActiveSet σ T f W) := by
  refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
  simp only [mem_posActiveSet_iff, mem_negActiveSet_iff] at hj1 hj2
  linarith

/-- The union of `posActiveSet` and `negActiveSet` equals `activeMaxSet`. -/
theorem posActiveSet_union_negActiveSet {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    posActiveSet σ T f W ∪ negActiveSet σ T f W = activeMaxSet σ T f W := by
  ext j
  simp only [Finset.mem_union, mem_posActiveSet_iff, mem_negActiveSet_iff, mem_activeMaxSet_iff]
  rcases le_or_gt 0 (deviation σ T f W j) with h0 | h0
  · rw [abs_of_nonneg h0]
    constructor
    · rintro (h | h) <;> linarith [maxDeviation_nonneg σ T f W]
    · exact Or.inl
  · rw [abs_of_neg h0]
    constructor
    · rintro (h | h) <;> linarith [maxDeviation_nonneg σ T f W]
    · exact Or.inr

/-- `posActiveStrictSet` and `negActiveStrictSet` are unconditionally disjoint. -/
theorem disjoint_posActiveStrictSet_negActiveStrictSet {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    Disjoint (posActiveStrictSet σ T f W) (negActiveStrictSet σ T f W) := by
  refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
  simp only [mem_posActiveStrictSet_iff, mem_negActiveStrictSet_iff] at hj1 hj2
  linarith [hj1.2, hj2.2]

/-- The union of `posActiveStrictSet` and `negActiveStrictSet` equals `activeMaxSet`. -/
theorem posActiveStrictSet_union_negActiveStrictSet {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    posActiveStrictSet σ T f W ∪ negActiveStrictSet σ T f W = activeMaxSet σ T f W := by
  ext j
  simp only [Finset.mem_union, mem_posActiveStrictSet_iff, mem_negActiveStrictSet_iff,
    mem_activeMaxSet_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases le_or_gt 0 (deviation σ T f W j) with h0 | h0
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h, h0⟩

/-! ### Leaky ReLU Activation and Quasiconvexity -/

/-- Leaky ReLU activation function `σ(x) = max (α * x) x` with leakage slope `α : ℝ`. -/
def leakyRelu (α x : ℝ) : ℝ := max (α * x) x

/-- Definitional unfolding of `leakyRelu α`. -/
theorem leakyRelu_def (α : ℝ) : leakyRelu α = fun x ↦ max (α * x) x := by
  unfold leakyRelu; rfl

/-- Evaluation formula for `leakyRelu`. -/
@[simp, grind =]
theorem leakyRelu_apply (α x : ℝ) : leakyRelu α x = max (α * x) x := by
  unfold leakyRelu; rfl

/-- Positive homogeneity of `leakyRelu α`: for `0 ≤ c`,
`leakyRelu α (c • x) = c • leakyRelu α x`. -/
theorem leakyRelu_smul_of_nonneg (α : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    leakyRelu α (c • x) = c • leakyRelu α x := by
  simp only [leakyRelu_apply, smul_eq_mul]
  rcases le_total (α * x) x with h | h
  · have h1 : c * (α * x) ≤ c * x := mul_le_mul_of_nonneg_left h hc
    rw [max_eq_right h, max_eq_right (by linarith)]
  · have h1 : c * x ≤ c * (α * x) := mul_le_mul_of_nonneg_left h hc
    rw [max_eq_left h, max_eq_left (by linarith), mul_left_comm]

/-- Multiplicative form of positive homogeneity of `leakyRelu α` for `0 ≤ c`. -/
theorem leakyRelu_mul_of_nonneg (α : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    leakyRelu α (c * x) = c * leakyRelu α x :=
  leakyRelu_smul_of_nonneg α hc x

/-- For `0 < α`, `leakyRelu α` is strictly increasing on `ℝ`. -/
theorem strictMono_leakyRelu {α : ℝ} (hα : 0 < α) : StrictMono (leakyRelu α) := by
  intro x y hxy
  simp only [leakyRelu_apply]
  exact max_lt_max (mul_lt_mul_of_pos_left hxy hα) hxy

/-- For any strictly increasing activation function `σ : ℝ → ℝ`, the single-piece uniform
approximation objective `W ↦ maxDeviation σ T f W` is quasiconvex on `Set.univ`. -/
theorem quasiconvexOn_maxDeviation_of_strictMono {N d : ℕ} {σ : ℝ → ℝ} (hσ : StrictMono σ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ) :
    QuasiconvexOn ℝ Set.univ (maxDeviation σ T f) := by
  refine quasiconvexOn_iff_le_max.mpr ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  set L := max (maxDeviation σ T f W₁) (maxDeviation σ T f W₂)
  have hL : 0 ≤ L := (maxDeviation_nonneg σ T f W₁).trans (le_max_left _ _)
  refine (maxDeviation_le_iff σ T f (a • W₁ + b • W₂) hL).mpr fun j ↦ ?_
  have h1 : |deviation σ T f W₁ j| ≤ L :=
    (abs_deviation_le_maxDeviation σ T f W₁ j).trans (le_max_left _ _)
  have h2 : |deviation σ T f W₂ j| ≤ L :=
    (abs_deviation_le_maxDeviation σ T f W₂ j).trans (le_max_right _ _)
  rw [deviation_apply, abs_le] at h1 h2 ⊢
  set E := augFeature (T j)
  have hlin : ⟪a • W₁ + b • W₂, E⟫ = a * ⟪W₁, E⟫ + b * ⟪W₂, E⟫ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  set m := min ⟪W₁, E⟫ ⟪W₂, E⟫
  set M := max ⟪W₁, E⟫ ⟪W₂, E⟫
  have hm_eq : m = a * m + b * m := by
    calc m = (a + b) * m := by rw [hab, one_mul]
      _ = a * m + b * m := add_mul a b m
  have hM_eq : a * M + b * M = M := by
    calc a * M + b * M = (a + b) * M := (add_mul a b M).symm
      _ = M := by rw [hab, one_mul]
  have hmin : m ≤ ⟪a • W₁ + b • W₂, E⟫ := by
    rw [hlin]
    have ha1 : a * m ≤ a * ⟪W₁, E⟫ := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
    have hb1 : b * m ≤ b * ⟪W₂, E⟫ := mul_le_mul_of_nonneg_left (min_le_right _ _) hb
    linarith
  have hmax : ⟪a • W₁ + b • W₂, E⟫ ≤ M := by
    rw [hlin]
    have ha1 : a * ⟪W₁, E⟫ ≤ a * M := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have hb1 : b * ⟪W₂, E⟫ ≤ b * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hb
    linarith
  have hσ_min : min (σ ⟪W₁, E⟫) (σ ⟪W₂, E⟫) ≤ σ ⟪a • W₁ + b • W₂, E⟫ := by
    rcases le_total ⟪W₁, E⟫ ⟪W₂, E⟫ with hle | hle
    · exact (min_le_left _ _).trans (hσ.monotone ((min_eq_left hle).symm.trans_le hmin))
    · exact (min_le_right _ _).trans (hσ.monotone ((min_eq_right hle).symm.trans_le hmin))
  have hσ_max : σ ⟪a • W₁ + b • W₂, E⟫ ≤ max (σ ⟪W₁, E⟫) (σ ⟪W₂, E⟫) := by
    rcases le_total ⟪W₁, E⟫ ⟪W₂, E⟫ with hle | hle
    · exact (hσ.monotone (hmax.trans_eq (max_eq_right hle))).trans (le_max_right _ _)
    · exact (hσ.monotone (hmax.trans_eq (max_eq_left hle))).trans (le_max_left _ _)
  have hlow : -L ≤ min (σ ⟪W₁, E⟫) (σ ⟪W₂, E⟫) - f j := by
    rcases le_total (σ ⟪W₁, E⟫) (σ ⟪W₂, E⟫) with hle | hle
    · rw [min_eq_left hle]; exact h1.1
    · rw [min_eq_right hle]; exact h2.1
  have hhigh : max (σ ⟪W₁, E⟫) (σ ⟪W₂, E⟫) - f j ≤ L := by
    rcases le_total (σ ⟪W₁, E⟫) (σ ⟪W₂, E⟫) with hle | hle
    · rw [max_eq_right hle]; exact h2.2
    · rw [max_eq_left hle]; exact h1.2
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2503_01860
