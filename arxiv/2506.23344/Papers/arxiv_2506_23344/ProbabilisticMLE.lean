module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Difeng Cai, Paulina Sepúlveda,
   "Data-Driven Self-Supervised Learning for the Discovery of Solution Singularity for Partial
   Differential Equations", arXiv:2506.23344 (v1), https://arxiv.org/abs/2506.23344v1. Original
   paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Multilinear.PiezoelectricTensor.SphereMax
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Baseline Probabilistic Formulation and Maximum Likelihood Singularity Detection

Formalizes Sections 2–3 of Difeng Cai and Paulina Sepúlveda, *Data-Driven Self-Supervised Learning
for the Discovery of Solution Singularity for Partial Differential Equations*
(`arXiv:2506.23344v1`), proved under standard Lean axioms:
1. **Singularity sets, root invariance, data batches, and linear basis ansatz**:
   `singularitySet Ω F = closure Ω ∩ {x | F x = 0}`, closedness/compactness, nonzero-scalar and
   positive-power root invariance, Type II batch unions (`mergeBatches`, `mergeTailBatches`),
   linear ansatz `detectionFun φ c`, zero-vector pathology, antipodal invariance, and Euclidean
   unit-sphere characterizations.
2. **Conditional Gaussian model, pseudo-labeled likelihoods, and quadratic losses**:
   `condGaussianDensity` bridged to `ProbabilityTheory.gaussianPDFReal`, normalization over `ℝ`,
   pseudo-labeled likelihoods (`type1Likelihood`, `type2Likelihood`) and losses (`type1Loss`,
   `type2Loss`, `unweightedLoss`), and equivalence between MLE and quadratic loss minimization.
3. **Gram matrices, spectral optimality, and exact noiseless singularity recovery**:
   symmetric positive semidefinite Gram matrices (`unweightedGramMatrix`, `type1GramMatrix`,
   `type2GramMatrix`), minimum-eigenvalue characterizations via `Matrix.IsSymm.minEigenvalue`,
   global optimizer existence, noiseless recovery up to sign, and a planar circle witness.

## Main declarations

In `namespace Papers.arxiv_2506_23344`:
* `singularitySet`, `isClosed_singularitySet`, `isCompact_singularitySet`,
  `singularitySet_const_mul`, `singularitySet_pow`, `mergeBatches`, `mergeTailBatches`,
  `mergeTailBatches_subset_mergeBatches`, `mergeBatches_eq_union_mergeTailBatches`.
* `detectionFun`, `detectionFun_eq_inner`, `singularitySet_detectionFun_zero`,
  `singularitySet_detectionFun_neg`, `mem_unitSphere_iff_inner_eq_one`,
  `mem_unitSphere_iff_sum_sq_eq_one`, `mem_unitSphere_iff_mem_unitDotSphere`.
* `condGaussianDensity`, `condGaussianDensity_eq_gaussianPDFReal`,
  `integral_condGaussianDensity_eq_one`, `log_condGaussianDensity_zero`, `type1Likelihood`,
  `type2Likelihood`, `type1Loss`, `type2Loss`, `unweightedLoss`,
  `isMaxOn_type1Likelihood_iff_isMinOn_type1Loss`, `isMaxOn_type1Likelihood_unitSphere_iff`,
  `argmax_type1Likelihood_eq_argmin_type1Loss`, `isMinOn_type1Loss_iff_isMinOn_unweightedLoss`,
  `isMaxOn_type2Likelihood_iff_isMinOn_type2Loss`, `isMaxOn_type2Likelihood_unitSphere_iff`,
  `argmax_type2Likelihood_eq_argmin_type2Loss`, `type2Loss_const_eq_type1Loss_mergeBatches`.
* `unweightedGramMatrix`, `type1GramMatrix`, `type2GramMatrix`,
  `isLeast_image_unweightedLoss_unitSphere`, `isLeast_image_type1Loss_unitSphere`,
  `isLeast_image_type2Loss_unitSphere`, `exists_isMinOn_unweightedLoss`,
  `exists_isMinOn_type1Loss`, `exists_isMinOn_type2Loss`, `exists_isMaxOn_type1Likelihood`,
  `exists_isMaxOn_type2Likelihood`, `isMinOn_type1Loss_of_subset_singularitySet`,
  `noiseless_recovery_of_isMaxOn_type1Likelihood`,
  `exists_planar_circle_noiseless_recovery_witness`.

## Source correspondence

Anchored to `draft.tex` (`arXiv:2506.23344v1`):
* Section 2 (, lines 157–246): `singularitySet`, Remark 2.1, Type II batches
  ( line 603), and linear ansatz `\eqref{eq:f}` (`detectionFun`).
* Section 3 (, lines 249–393): Gaussian density `\eqref{eq:Gaussian}`,
  MLE objectives `\eqref{eq:MLE1}`–`\eqref{eq:L1L2}`, Theorem 3.1, and
  Algorithm 1 (, Gram matrices, spectral minima, noiseless recovery, and planar
  circle witness for `\eqref{eq:examples}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace NNReal
open Function MeasureTheory Matrix PaperLib

namespace Papers.arxiv_2506_23344

/-! ### Singularity Sets and Root-Set Invariance -/

section SingularitySet

variable {d : ℕ}

/-- The **singularity set** `𝒮 = {x ∈ closure Ω | F x = 0}` of `F` on `Ω ⊆ ℝ^d`. -/
def singularitySet (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  closure Ω ∩ {x | F x = 0}
theorem singularitySet_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) : singularitySet Ω F = closure Ω ∩ {x | F x = 0} := rfl
@[simp, grind =] theorem mem_singularitySet_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ singularitySet Ω F ↔ x ∈ closure Ω ∧ F x = 0 := Iff.rfl

/-- Every point of `singularitySet Ω F` belongs to `closure Ω`. -/
theorem singularitySet_subset_closure (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) : singularitySet Ω F ⊆ closure Ω := Set.inter_subset_left

/-- If `F` is continuous on `closure Ω`, then `singularitySet Ω F` is closed. -/
theorem isClosed_singularitySet {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContinuousOn F (closure Ω)) :
    IsClosed (singularitySet Ω F) :=
  hF.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton

/-- If `Ω` is bounded and `F` is continuous on `closure Ω`, then `singularitySet Ω F` is compact. -/
theorem isCompact_singularitySet {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : Bornology.IsBounded Ω)
    (hF : ContinuousOn F (closure Ω)) : IsCompact (singularitySet Ω F) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_singularitySet hF)
    (hΩ.closure.subset (singularitySet_subset_closure Ω F))

/-- Scaling a defining function `F` by `α ≠ 0` leaves `singularitySet Ω F` unchanged. -/
theorem singularitySet_const_mul (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) {α : ℝ} (hα : α ≠ 0) :
    singularitySet Ω (fun x ↦ α * F x) = singularitySet Ω F := by ext x; simp [mul_eq_zero, hα]

/-- Raising a defining function `F` to any power `m ≠ 0` leaves `singularitySet Ω F` unchanged. -/
theorem singularitySet_pow (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) {m : ℕ} (hm : m ≠ 0) :
    singularitySet Ω (fun x ↦ F x ^ m) = singularitySet Ω F := by ext x; simp [pow_eq_zero_iff hm]

end SingularitySet

/-! ### Adaptive-Mesh Data Batches -/

section Batches

variable {α : Type*} [DecidableEq α] {R : ℕ}

/-- Full union `⋃_{i=0}^R X^{(i)}` of `R + 1` node batches `batches : Fin (R + 1) → Finset α`. -/
def mergeBatches (batches : Fin (R + 1) → Finset α) : Finset α := Finset.univ.biUnion batches
theorem mergeBatches_def (batches : Fin (R + 1) → Finset α) :
    mergeBatches batches = Finset.univ.biUnion batches := rfl
@[simp, grind =] theorem mem_mergeBatches_iff {batches : Fin (R + 1) → Finset α} {x : α} :
    x ∈ mergeBatches batches ↔ ∃ i : Fin (R + 1), x ∈ batches i := by simp [mergeBatches_def]

/-- Tail union `⋃_{i=1}^R X^{(i)}` of newly refined node batches excluding `X^{(0)}`. -/
def mergeTailBatches (batches : Fin (R + 1) → Finset α) : Finset α :=
  (Finset.univ.filter (fun i : Fin (R + 1) ↦ 0 < i.val)).biUnion batches
theorem mergeTailBatches_def (batches : Fin (R + 1) → Finset α) :
    mergeTailBatches batches =
      (Finset.univ.filter (fun i : Fin (R + 1) ↦ 0 < i.val)).biUnion batches := rfl
@[simp, grind =] theorem mem_mergeTailBatches_iff {batches : Fin (R + 1) → Finset α} {x : α} :
    x ∈ mergeTailBatches batches ↔ ∃ i : Fin (R + 1), 0 < i.val ∧ x ∈ batches i := by
  simp [mergeTailBatches_def]

/-- `mergeTailBatches batches` is a subset of `mergeBatches batches`. -/
theorem mergeTailBatches_subset_mergeBatches (batches : Fin (R + 1) → Finset α) :
    mergeTailBatches batches ⊆ mergeBatches batches := fun _ hx ↦
  let ⟨i, _, hxi⟩ := mem_mergeTailBatches_iff.mp hx; mem_mergeBatches_iff.mpr ⟨i, hxi⟩

/-- Decomposition `mergeBatches batches = batches 0 ∪ mergeTailBatches batches`. -/
theorem mergeBatches_eq_union_mergeTailBatches (batches : Fin (R + 1) → Finset α) :
    mergeBatches batches = batches 0 ∪ mergeTailBatches batches := by
  ext x; simp only [mem_mergeBatches_iff, Finset.mem_union, mem_mergeTailBatches_iff]
  refine ⟨fun ⟨i, hxi⟩ ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have h0 : i = 0 := Fin.ext hi0; exact Or.inl (h0 ▸ hxi)
    · exact Or.inr ⟨i, hipos, hxi⟩
  · rintro (hx0 | ⟨i, _, hxi⟩); exacts [⟨0, hx0⟩, ⟨i, hxi⟩]

end Batches

/-! ### Linear Basis Detection Ansatz and Unit-Sphere Constraints -/

section DetectionAnsatz

variable {d k : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Linear basis singularity detection ansatz `f(x) = ∑_{i=1}^k c_i φ_i(x)`. -/
noncomputable def detectionFun (c : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin k, c.ofLp i * φ i x
theorem detectionFun_def (c : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    detectionFun φ c x = ∑ i : Fin k, c.ofLp i * φ i x := rfl
@[simp, grind =] theorem detectionFun_zero (x : EuclideanSpace ℝ (Fin d)) :
    detectionFun φ 0 x = 0 := by simp [detectionFun_def]
@[simp, grind =] theorem detectionFun_neg (c : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : detectionFun φ (-c) x = -detectionFun φ c x := by
  simp [detectionFun_def, Finset.sum_neg_distrib]

/-- Linearity of `detectionFun` under coefficient addition. -/
theorem detectionFun_add (c₁ c₂ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    detectionFun φ (c₁ + c₂) x = detectionFun φ c₁ x + detectionFun φ c₂ x := by
  simp [detectionFun_def, add_mul, Finset.sum_add_distrib]

/-- Linearity of `detectionFun` under scalar multiplication. -/
theorem detectionFun_smul (α : ℝ) (c : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    detectionFun φ (α • c) x = α * detectionFun φ c x := by
  change ∑ i : Fin k, (α * c.ofLp i) * φ i x = α * ∑ i : Fin k, c.ofLp i * φ i x
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_assoc α (c.ofLp i) (φ i x)

/-- Euclidean inner-product representation `f(x) = ⟪c, Φ(x)⟫_ℝ` of `detectionFun`. -/
theorem detectionFun_eq_inner (c : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    detectionFun φ c x = ⟪c, WithLp.toLp 2 (fun i ↦ φ i x)⟫_ℝ := by
  rw [detectionFun_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [dotProduct, mul_comm]

end DetectionAnsatz

section AnsatzProperties

variable {d k : ℕ}

/-- Trivial zero-coefficient pathology: `detectionFun φ 0` predicts all of `closure Ω` as
singular. -/
theorem singularitySet_detectionFun_zero (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    singularitySet Ω (detectionFun φ 0) = closure Ω := by ext x; simp

/-- Antipodal invariance: `-c` and `c` determine the exact same singularity set on `Ω`. -/
theorem singularitySet_detectionFun_neg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin k)) :
    singularitySet Ω (detectionFun φ (-c)) = singularitySet Ω (detectionFun φ c) := by ext x; simp

/-- Inner-product characterization `⟪c, c⟫_ℝ = 1` of the Euclidean unit sphere `‖c‖ = 1`. -/
theorem mem_unitSphere_iff_inner_eq_one {c : EuclideanSpace ℝ (Fin k)} :
    c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↔ ⟪c, c⟫_ℝ = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, real_inner_self_eq_norm_sq]
  exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg c]⟩

/-- Coordinate sum-of-squares characterization of `Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1`.
-/
theorem mem_unitSphere_iff_sum_sq_eq_one {c : EuclideanSpace ℝ (Fin k)} :
    c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↔ ∑ i : Fin k, c.ofLp i ^ 2 = 1 := by
  rw [mem_unitSphere_iff_inner_eq_one, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]

/-- Bridge between `Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1` and
`Matrix.unitDotSphere (Fin k)`. -/
theorem mem_unitSphere_iff_mem_unitDotSphere {c : EuclideanSpace ℝ (Fin k)} :
    c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↔
      c.ofLp ∈ Matrix.unitDotSphere (Fin k) :=
  Matrix.toLp_mem_sphere_iff_mem_unitDotSphere

end AnsatzProperties

/-! ### Conditional Gaussian Observation Model, Likelihoods, and Quadratic Losses -/

section GaussianMLE

variable {d k R : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Conditional Gaussian density `p(y | x; c) = (1 / √(2 π σ²)) * exp (-(f_c(x) - y)² / (2 σ²))`. -/
noncomputable def condGaussianDensity (σ : ℝ) (c : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi * σ ^ 2) * Real.exp (-(detectionFun φ c x - y) ^ 2 / (2 * σ ^ 2))
theorem condGaussianDensity_def (σ : ℝ) (c : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    condGaussianDensity φ σ c x y =
      1 / Real.sqrt (2 * Real.pi * σ ^ 2) *
        Real.exp (-(detectionFun φ c x - y) ^ 2 / (2 * σ ^ 2)) := rfl

/-- Exact bridge identifying `condGaussianDensity φ σ c x y` with
`ProbabilityTheory.gaussianPDFReal` of mean `detectionFun φ c x` and variance `σ²`. -/
theorem condGaussianDensity_eq_gaussianPDFReal (σ : ℝ) (c : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    condGaussianDensity φ σ c x y =
      ProbabilityTheory.gaussianPDFReal (detectionFun φ c x) ⟨σ ^ 2, sq_nonneg σ⟩ y := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [condGaussianDensity_def,
    congrFun (ProbabilityTheory.gaussianPDFReal_def (detectionFun φ c x) v) y, one_div]
  have hsq : -(detectionFun φ c x - y) ^ 2 = -(y - detectionFun φ c x) ^ 2 := by ring
  rw [hsq]; rfl

private lemma var_nnreal_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ pow_ne_zero 2 hσ (congrArg NNReal.toReal h)

/-- Strict positivity of `condGaussianDensity` for `σ ≠ 0`. -/
theorem condGaussianDensity_pos {σ : ℝ} (hσ : σ ≠ 0) (c : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : 0 < condGaussianDensity φ σ c x y := by
  rw [condGaussianDensity_eq_gaussianPDFReal]
  exact ProbabilityTheory.gaussianPDFReal_pos _ _ _ (var_nnreal_ne_zero hσ)
/-- Nonnegativity of `condGaussianDensity`. -/
theorem condGaussianDensity_nonneg (σ : ℝ) (c : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : 0 ≤ condGaussianDensity φ σ c x y := by
  rw [condGaussianDensity_eq_gaussianPDFReal]; exact ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
/-- For `σ ≠ 0`, `condGaussianDensity φ σ c x` integrates to `1` over `ℝ`. -/
theorem integral_condGaussianDensity_eq_one {σ : ℝ} (hσ : σ ≠ 0) (c : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : ∫ y, condGaussianDensity φ σ c x y = 1 := by
  simp_rw [condGaussianDensity_eq_gaussianPDFReal]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one _ (var_nnreal_ne_zero hσ)

/-- Log-density formula at pseudo-label `y = 0` for `σ ≠ 0`. -/
theorem log_condGaussianDensity_zero {σ : ℝ} (hσ : σ ≠ 0) (c : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (condGaussianDensity φ σ c x 0) =
      -Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) - detectionFun φ c x ^ 2 / (2 * σ ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero hσ))
  rw [condGaussianDensity_def, sub_zero, one_div,
    Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
  ring

/-- Pseudo-labeled Type I likelihood `p(0 | X; c) = ∏_{x ∈ X} p(0 | x; c)`. -/
noncomputable def type1Likelihood (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) : ℝ := ∏ x ∈ X, condGaussianDensity φ σ c x 0
theorem type1Likelihood_def (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) :
    type1Likelihood φ σ X c = ∏ x ∈ X, condGaussianDensity φ σ c x 0 := rfl
/-- Pseudo-labeled Type II likelihood `∏_{i=0}^R ∏_{x ∈ X^{(i)}} p_i(0 | x; c)`. -/
noncomputable def type2Likelihood (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∏ i : Fin (R + 1), ∏ x ∈ batches i, condGaussianDensity φ (σ i) c x 0
theorem type2Likelihood_def (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    type2Likelihood φ σ batches c =
      ∏ i : Fin (R + 1), ∏ x ∈ batches i, condGaussianDensity φ (σ i) c x 0 := rfl
/-- Type I quadratic loss `L_1(c) = ∑_{x ∈ X} f_c(x)² / (2 σ²)`. -/
noncomputable def type1Loss (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) : ℝ := ∑ x ∈ X, detectionFun φ c x ^ 2 / (2 * σ ^ 2)
theorem type1Loss_def (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) :
    type1Loss φ σ X c = ∑ x ∈ X, detectionFun φ c x ^ 2 / (2 * σ ^ 2) := rfl
/-- Type II batch-weighted quadratic loss `L_2(c) = ∑_{i=0}^R ∑_{x ∈ X^{(i)}} f_c(x)² / (2 σ_i²)`.
-/
noncomputable def type2Loss (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i : Fin (R + 1), ∑ x ∈ batches i, detectionFun φ c x ^ 2 / (2 * (σ i) ^ 2)
theorem type2Loss_def (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    type2Loss φ σ batches c =
      ∑ i : Fin (R + 1), ∑ x ∈ batches i, detectionFun φ c x ^ 2 / (2 * (σ i) ^ 2) := rfl
/-- Unweighted sum-of-squares loss `∑_{x ∈ X} f_c(x)²`. -/
noncomputable def unweightedLoss (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) : ℝ := ∑ x ∈ X, detectionFun φ c x ^ 2
theorem unweightedLoss_def (X : Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    unweightedLoss φ X c = ∑ x ∈ X, detectionFun φ c x ^ 2 := rfl

@[simp, grind =] theorem unweightedLoss_zero (X : Finset (EuclideanSpace ℝ (Fin d))) :
    unweightedLoss φ X 0 = 0 := by simp [unweightedLoss_def]
@[simp, grind =] theorem type1Loss_zero (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    type1Loss φ σ X 0 = 0 := by simp [type1Loss_def]
@[simp, grind =] theorem type2Loss_zero (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) :
    type2Loss φ σ batches 0 = 0 := by simp [type2Loss_def]
/-- Nonnegativity of `unweightedLoss`. -/
theorem unweightedLoss_nonneg (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) : 0 ≤ unweightedLoss φ X c :=
  Finset.sum_nonneg fun x _ ↦ sq_nonneg (detectionFun φ c x)
/-- Nonnegativity of `type1Loss`. -/
theorem type1Loss_nonneg (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) : 0 ≤ type1Loss φ σ X c :=
  Finset.sum_nonneg fun _ _ ↦ by positivity
/-- Nonnegativity of `type2Loss`. -/
theorem type2Loss_nonneg (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    0 ≤ type2Loss φ σ batches c :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
@[simp, grind =] theorem unweightedLoss_neg (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) : unweightedLoss φ X (-c) = unweightedLoss φ X c := by
  simp [unweightedLoss_def]
@[simp, grind =] theorem type1Loss_neg (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) : type1Loss φ σ X (-c) = type1Loss φ σ X c := by
  simp [type1Loss_def]
@[simp, grind =] theorem type2Loss_neg (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    type2Loss φ σ batches (-c) = type2Loss φ σ batches c := by simp [type2Loss_def]
@[simp, grind =] theorem type1Likelihood_neg (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) : type1Likelihood φ σ X (-c) = type1Likelihood φ σ X c := by
  simp [type1Likelihood_def, condGaussianDensity_def]
@[simp, grind =] theorem type2Likelihood_neg (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    type2Likelihood φ σ batches (-c) = type2Likelihood φ σ batches c := by
  simp [type2Likelihood_def, condGaussianDensity_def]

/-- Factorization `L_1(c) = (1 / (2 σ²)) * unweightedLoss φ X c`. -/
theorem type1Loss_eq_div_mul_unweightedLoss (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) :
    type1Loss φ σ X c = 1 / (2 * σ ^ 2) * unweightedLoss φ X c := by
  rw [type1Loss_def, unweightedLoss_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Strict positivity of `type1Likelihood` for `σ ≠ 0`. -/
theorem type1Likelihood_pos {σ : ℝ} (hσ : σ ≠ 0) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) : 0 < type1Likelihood φ σ X c :=
  Finset.prod_pos fun x _ ↦ condGaussianDensity_pos φ hσ c x 0

/-- Strict positivity of `type2Likelihood` when `∀ i, σ i ≠ 0`. -/
theorem type2Likelihood_pos {σ : Fin (R + 1) → ℝ} (hσ : ∀ i, σ i ≠ 0)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    0 < type2Likelihood φ σ batches c :=
  Finset.prod_pos fun i _ ↦ type1Likelihood_pos φ (hσ i) (batches i) c

/-- Exponential factorization `p(0 | X; c) = (1 / √(2 π σ²))^{|X|} * exp (-L_1(c))`. -/
theorem type1Likelihood_eq_const_mul_exp_neg_type1Loss (σ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    type1Likelihood φ σ X c =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) ^ X.card * Real.exp (-type1Loss φ σ X c) := by
  have hterm : ∀ x : EuclideanSpace ℝ (Fin d), condGaussianDensity φ σ c x 0 =
      1 / Real.sqrt (2 * Real.pi * σ ^ 2) * Real.exp (-(detectionFun φ c x ^ 2 / (2 * σ ^ 2))) :=
    fun x ↦ by rw [condGaussianDensity_def, sub_zero, neg_div]
  simp_rw [type1Likelihood_def, hterm, Finset.prod_mul_distrib, Finset.prod_const,
    ← Real.exp_sum, Finset.sum_neg_distrib, type1Loss_def]

/-- Exact log-likelihood identity for Type I data (`σ ≠ 0`). -/
theorem log_type1Likelihood_eq {σ : ℝ} (hσ : σ ≠ 0) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) :
    Real.log (type1Likelihood φ σ X c) =
      -(X.card : ℝ) * Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) - type1Loss φ σ X c := by
  rw [type1Likelihood_def, Real.log_prod fun x _ ↦ (condGaussianDensity_pos φ hσ c x 0).ne']
  simp_rw [log_condGaussianDensity_zero φ hσ c, sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_neg_distrib, type1Loss_def]
  ring

/-- Exponential factorization of `type2Likelihood` in terms of `type2Loss`. -/
theorem type2Likelihood_eq_const_mul_exp_neg_type2Loss (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    type2Likelihood φ σ batches c =
      (∏ i : Fin (R + 1), (1 / Real.sqrt (2 * Real.pi * (σ i) ^ 2)) ^ (batches i).card) *
        Real.exp (-type2Loss φ σ batches c) := by
  change (∏ i : Fin (R + 1), type1Likelihood φ (σ i) (batches i) c) = _
  simp_rw [type1Likelihood_eq_const_mul_exp_neg_type1Loss, Finset.prod_mul_distrib,
    ← Real.exp_sum, Finset.sum_neg_distrib]
  rfl

/-- Exact log-likelihood identity for Type II batch data (`∀ i, σ i ≠ 0`). -/
theorem log_type2Likelihood_eq {σ : Fin (R + 1) → ℝ} (hσ : ∀ i, σ i ≠ 0)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    Real.log (type2Likelihood φ σ batches c) =
      -(∑ i : Fin (R + 1), ((batches i).card : ℝ) *
          Real.log (Real.sqrt (2 * Real.pi * (σ i) ^ 2))) -
        type2Loss φ σ batches c := by
  change Real.log (∏ i : Fin (R + 1), type1Likelihood φ (σ i) (batches i) c) = _
  rw [Real.log_prod fun i _ ↦ (type1Likelihood_pos φ (hσ i) (batches i) c).ne']
  simp_rw [log_type1Likelihood_eq φ (hσ _) (batches _) c, sub_eq_add_neg,
    Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  rfl

/-! ### Equivalence of Maximum Likelihood and Constrained Quadratic Loss Minimization -/

/-- For `σ ≠ 0` and any constraint set `S`, maximizing `type1Likelihood` on `S` is equivalent to
minimizing `type1Loss` on `S`. -/
theorem isMaxOn_type1Likelihood_iff_isMinOn_type1Loss {σ : ℝ} (hσ : σ ≠ 0)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (S : Set (EuclideanSpace ℝ (Fin k)))
    (c : EuclideanSpace ℝ (Fin k)) :
    IsMaxOn (type1Likelihood φ σ X) S c ↔ IsMinOn (type1Loss φ σ X) S c := by
  have hK : 0 < (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) ^ X.card := by
    have := mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero hσ); positivity
  simp only [isMaxOn_iff, isMinOn_iff, type1Likelihood_eq_const_mul_exp_neg_type1Loss,
    mul_le_mul_iff_right₀ hK, Real.exp_le_exp, neg_le_neg_iff]
/-- Unit-sphere specialization of Type I MLE equivalence for `σ ≠ 0`. -/
theorem isMaxOn_type1Likelihood_unitSphere_iff {σ : ℝ} (hσ : σ ≠ 0)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    IsMaxOn (type1Likelihood φ σ X) (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) c ↔
      IsMinOn (type1Loss φ σ X) (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) c :=
  isMaxOn_type1Likelihood_iff_isMinOn_type1Loss φ hσ X _ c
/-- Equality of the unit-sphere argmax set of `type1Likelihood` and argmin set of `type1Loss`. -/
theorem argmax_type1Likelihood_eq_argmin_type1Loss {σ : ℝ} (hσ : σ ≠ 0)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    {c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
      IsMaxOn (type1Likelihood φ σ X) (Metric.sphere 0 1) c} =
    {c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
      IsMinOn (type1Loss φ σ X) (Metric.sphere 0 1) c} :=
  Set.ext fun c ↦ and_congr_right fun _ ↦ isMaxOn_type1Likelihood_unitSphere_iff φ hσ X c

/-- For `σ ≠ 0`, minimizing `type1Loss φ σ X` on `S` is equivalent to minimizing
`unweightedLoss φ X` on `S`, so `σ` drops out of Type I optimization. -/
theorem isMinOn_type1Loss_iff_isMinOn_unweightedLoss {σ : ℝ} (hσ : σ ≠ 0)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (S : Set (EuclideanSpace ℝ (Fin k)))
    (c : EuclideanSpace ℝ (Fin k)) :
    IsMinOn (type1Loss φ σ X) S c ↔ IsMinOn (unweightedLoss φ X) S c := by
  have hpos : 0 < 1 / (2 * σ ^ 2) := one_div_pos.mpr (mul_pos two_pos (sq_pos_of_ne_zero hσ))
  simp only [isMinOn_iff, type1Loss_eq_div_mul_unweightedLoss, mul_le_mul_iff_right₀ hpos]

/-- For `∀ i, σ i ≠ 0` and any constraint set `S`, maximizing `type2Likelihood` on `S` is
equivalent to minimizing `type2Loss` on `S`. -/
theorem isMaxOn_type2Likelihood_iff_isMinOn_type2Loss {σ : Fin (R + 1) → ℝ} (hσ : ∀ i, σ i ≠ 0)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d)))
    (S : Set (EuclideanSpace ℝ (Fin k))) (c : EuclideanSpace ℝ (Fin k)) :
    IsMaxOn (type2Likelihood φ σ batches) S c ↔ IsMinOn (type2Loss φ σ batches) S c := by
  have hK : 0 < ∏ i : Fin (R + 1),
      (1 / Real.sqrt (2 * Real.pi * (σ i) ^ 2)) ^ (batches i).card :=
    Finset.prod_pos fun i _ ↦ by
      have := mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero (hσ i)); positivity
  simp only [isMaxOn_iff, isMinOn_iff, type2Likelihood_eq_const_mul_exp_neg_type2Loss,
    mul_le_mul_iff_right₀ hK, Real.exp_le_exp, neg_le_neg_iff]
/-- Unit-sphere specialization of Type II batch MLE equivalence when `∀ i, σ i ≠ 0`. -/
theorem isMaxOn_type2Likelihood_unitSphere_iff {σ : Fin (R + 1) → ℝ} (hσ : ∀ i, σ i ≠ 0)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    IsMaxOn (type2Likelihood φ σ batches) (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) c ↔
      IsMinOn (type2Loss φ σ batches) (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) c :=
  isMaxOn_type2Likelihood_iff_isMinOn_type2Loss φ hσ batches _ c
/-- Equality of the unit-sphere argmax set of `type2Likelihood` and argmin set of `type2Loss`. -/
theorem argmax_type2Likelihood_eq_argmin_type2Loss {σ : Fin (R + 1) → ℝ} (hσ : ∀ i, σ i ≠ 0)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) :
    {c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
      IsMaxOn (type2Likelihood φ σ batches) (Metric.sphere 0 1) c} =
    {c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
      IsMinOn (type2Loss φ σ batches) (Metric.sphere 0 1) c} :=
  Set.ext fun c ↦ and_congr_right fun _ ↦ isMaxOn_type2Likelihood_unitSphere_iff φ hσ batches c

end GaussianMLE

/-- For pairwise disjoint batches sharing a constant noise scale `σ`, `type2Loss` coincides with
`type1Loss` on `mergeBatches batches`. -/
theorem type2Loss_const_eq_type1Loss_mergeBatches {d k R : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))] (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    {batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    (hdisj : Pairwise (Disjoint on batches)) (c : EuclideanSpace ℝ (Fin k)) :
    type2Loss φ (fun _ ↦ σ) batches c = type1Loss φ σ (mergeBatches batches) c := by
  rw [type1Loss_def, mergeBatches_def, Finset.sum_biUnion (fun _ _ _ _ hij ↦ hdisj hij),
    type2Loss_def]

/-! ### Gram Matrices, Spectral Optimality, and Exact Noiseless Recovery -/

section GramMatrices

variable {d k R : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Unweighted empirical Gram matrix `G_{ij} = ∑_{x ∈ X} φ_i(x) φ_j(x)`. -/
noncomputable def unweightedGramMatrix (X : Finset (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ∑ x ∈ X, φ i x * φ j x
theorem unweightedGramMatrix_def (X : Finset (EuclideanSpace ℝ (Fin d))) :
    unweightedGramMatrix φ X = Matrix.of fun i j ↦ ∑ x ∈ X, φ i x * φ j x := rfl
@[simp, grind =] theorem unweightedGramMatrix_apply (X : Finset (EuclideanSpace ℝ (Fin d)))
    (i j : Fin k) : unweightedGramMatrix φ X i j = ∑ x ∈ X, φ i x * φ j x := rfl

/-- Type I Gram matrix `(G_1)_{ij} = ∑_{x ∈ X} φ_i(x) φ_j(x) / (2 σ²)`. -/
noncomputable def type1GramMatrix (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ∑ x ∈ X, φ i x * φ j x / (2 * σ ^ 2)
theorem type1GramMatrix_def (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    type1GramMatrix φ σ X = Matrix.of fun i j ↦ ∑ x ∈ X, φ i x * φ j x / (2 * σ ^ 2) := rfl
@[simp, grind =] theorem type1GramMatrix_apply (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (i j : Fin k) : type1GramMatrix φ σ X i j = ∑ x ∈ X, φ i x * φ j x / (2 * σ ^ 2) := rfl

/-- Type II batch-weighted Gram matrix
`(G_2)_{ij} = ∑_{r=0}^R ∑_{x ∈ X^{(r)}} φ_i(x) φ_j(x) / (2 σ_r²)`. -/
noncomputable def type2GramMatrix (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ ∑ r : Fin (R + 1), ∑ x ∈ batches r, φ i x * φ j x / (2 * (σ r) ^ 2)
theorem type2GramMatrix_def (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) : type2GramMatrix φ σ batches =
    Matrix.of fun i j ↦ ∑ r : Fin (R + 1), ∑ x ∈ batches r, φ i x * φ j x / (2 * (σ r) ^ 2) := rfl
@[simp, grind =] theorem type2GramMatrix_apply (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) (i j : Fin k) :
    type2GramMatrix φ σ batches i j =
      ∑ r : Fin (R + 1), ∑ x ∈ batches r, φ i x * φ j x / (2 * (σ r) ^ 2) := rfl

/-- Quadratic-form representation `unweightedLoss φ X c = c ⬝ᵥ (G *ᵥ c)`. -/
theorem unweightedLoss_eq_dotProduct_mulVec (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) :
    unweightedLoss φ X c = c.ofLp ⬝ᵥ (unweightedGramMatrix φ X *ᵥ c.ofLp) := by
  rw [unweightedLoss_def]
  simp only [dotProduct, mulVec, unweightedGramMatrix_apply, detectionFun_def, sq,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Quadratic-form representation `type1Loss φ σ X c = c ⬝ᵥ (G_1 *ᵥ c)`. -/
theorem type1Loss_eq_dotProduct_mulVec (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) :
    type1Loss φ σ X c = c.ofLp ⬝ᵥ (type1GramMatrix φ σ X *ᵥ c.ofLp) := by
  rw [type1Loss_eq_div_mul_unweightedLoss, unweightedLoss_eq_dotProduct_mulVec]
  simp only [dotProduct, mulVec, unweightedGramMatrix_apply, type1GramMatrix_apply,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Quadratic-form representation `type2Loss φ σ batches c = c ⬝ᵥ (G_2 *ᵥ c)`. -/
theorem type2Loss_eq_dotProduct_mulVec (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin k)) :
    type2Loss φ σ batches c = c.ofLp ⬝ᵥ (type2GramMatrix φ σ batches *ᵥ c.ofLp) := by
  change (∑ r : Fin (R + 1), type1Loss φ (σ r) (batches r) c) = _
  simp_rw [type1Loss_eq_dotProduct_mulVec]
  simp only [dotProduct, mulVec, type1GramMatrix_apply, type2GramMatrix_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Symmetry of `unweightedGramMatrix`. -/
theorem isSymm_unweightedGramMatrix (X : Finset (EuclideanSpace ℝ (Fin d))) :
    (unweightedGramMatrix φ X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ Finset.sum_congr rfl fun x _ ↦ mul_comm (φ j x) (φ i x)
/-- Symmetry of `type1GramMatrix`. -/
theorem isSymm_type1GramMatrix (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    (type1GramMatrix φ σ X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ Finset.sum_congr rfl fun x _ ↦ by rw [mul_comm (φ j x) (φ i x)]
/-- Symmetry of `type2GramMatrix`. -/
theorem isSymm_type2GramMatrix (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) :
    (type2GramMatrix φ σ batches).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [type2GramMatrix_apply]
    exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun x _ ↦ by rw [mul_comm (φ j x) (φ i x)]

private lemma posSemidef_of_quad_nonneg {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsSymm)
    {L : EuclideanSpace ℝ (Fin k) → ℝ} (hL : ∀ c, L c = c.ofLp ⬝ᵥ (M *ᵥ c.ofLp))
    (hnn : ∀ c, 0 ≤ L c) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hM) fun v ↦ ?_
  rw [star_trivial]
  exact (hL (WithLp.toLp 2 v)).symm ▸ hnn (WithLp.toLp 2 v)

/-- Positive semidefiniteness of `unweightedGramMatrix`. -/
theorem posSemidef_unweightedGramMatrix (X : Finset (EuclideanSpace ℝ (Fin d))) :
    (unweightedGramMatrix φ X).PosSemidef :=
  posSemidef_of_quad_nonneg (isSymm_unweightedGramMatrix φ X)
    (unweightedLoss_eq_dotProduct_mulVec φ X) (unweightedLoss_nonneg φ X)
/-- Positive semidefiniteness of `type1GramMatrix`. -/
theorem posSemidef_type1GramMatrix (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    (type1GramMatrix φ σ X).PosSemidef :=
  posSemidef_of_quad_nonneg (isSymm_type1GramMatrix φ σ X)
    (type1Loss_eq_dotProduct_mulVec φ σ X) (type1Loss_nonneg φ σ X)
/-- Positive semidefiniteness of `type2GramMatrix`. -/
theorem posSemidef_type2GramMatrix (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) :
    (type2GramMatrix φ σ batches).PosSemidef :=
  posSemidef_of_quad_nonneg (isSymm_type2GramMatrix φ σ batches)
    (type2Loss_eq_dotProduct_mulVec φ σ batches) (type2Loss_nonneg φ σ batches)

end GramMatrices

section SpectralOptimality

variable {d k R : ℕ} [NeZero k] (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)

private lemma image_unitSphere_eq_image_unitDotSphere {k' : ℕ}
    {L : EuclideanSpace ℝ (Fin k') → ℝ} {M : Matrix (Fin k') (Fin k') ℝ}
    (hL : ∀ c : EuclideanSpace ℝ (Fin k'), L c = c.ofLp ⬝ᵥ (M *ᵥ c.ofLp)) :
    L '' Metric.sphere (0 : EuclideanSpace ℝ (Fin k')) 1 =
      (fun v : Fin k' → ℝ ↦ v ⬝ᵥ (M *ᵥ v)) '' Matrix.unitDotSphere (Fin k') := by
  ext y
  exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c.ofLp, mem_unitSphere_iff_mem_unitDotSphere.mp hc, (hL c).symm.trans h⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨WithLp.toLp 2 v, Matrix.toLp_mem_sphere_iff_mem_unitDotSphere.mpr hv,
      (hL (WithLp.toLp 2 v)).trans h⟩⟩

/-- On `[NeZero k]`, the minimum of `unweightedLoss φ X` on `Metric.sphere 0 1` is attained and
equals `(isSymm_unweightedGramMatrix φ X).minEigenvalue`. -/
theorem isLeast_image_unweightedLoss_unitSphere (X : Finset (EuclideanSpace ℝ (Fin d))) :
    IsLeast (unweightedLoss φ X '' Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
      (isSymm_unweightedGramMatrix φ X).minEigenvalue := by
  rw [image_unitSphere_eq_image_unitDotSphere (unweightedLoss_eq_dotProduct_mulVec φ X)]
  exact PaperLib.Matrix.IsSymm.isLeast_image_dotProduct_mulVec_unitDotSphere
    (isSymm_unweightedGramMatrix φ X)
/-- On `[NeZero k]`, the minimum of `type1Loss φ σ X` on `Metric.sphere 0 1` is attained and equals
`(isSymm_type1GramMatrix φ σ X).minEigenvalue`. -/
theorem isLeast_image_type1Loss_unitSphere (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    IsLeast (type1Loss φ σ X '' Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
      (isSymm_type1GramMatrix φ σ X).minEigenvalue := by
  rw [image_unitSphere_eq_image_unitDotSphere (type1Loss_eq_dotProduct_mulVec φ σ X)]
  exact PaperLib.Matrix.IsSymm.isLeast_image_dotProduct_mulVec_unitDotSphere
    (isSymm_type1GramMatrix φ σ X)
/-- On `[NeZero k]`, the minimum of `type2Loss φ σ batches` on `Metric.sphere 0 1` is attained and
equals `(isSymm_type2GramMatrix φ σ batches).minEigenvalue`. -/
theorem isLeast_image_type2Loss_unitSphere (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) :
    IsLeast (type2Loss φ σ batches '' Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
      (isSymm_type2GramMatrix φ σ batches).minEigenvalue := by
  rw [image_unitSphere_eq_image_unitDotSphere (type2Loss_eq_dotProduct_mulVec φ σ batches)]
  exact PaperLib.Matrix.IsSymm.isLeast_image_dotProduct_mulVec_unitDotSphere
    (isSymm_type2GramMatrix φ σ batches)

private lemma exists_isMinOn_of_isLeast {β : Type*} {L : β → ℝ} {S : Set β} {m : ℝ}
    (h : IsLeast (L '' S) m) : ∃ c ∈ S, IsMinOn L S c :=
  let ⟨c, hc, hval⟩ := h.1; ⟨c, hc, fun x hx ↦ hval.symm ▸ h.2 ⟨x, hx, rfl⟩⟩

/-- Global unit-sphere minimizer existence for `unweightedLoss` when `[NeZero k]`. -/
theorem exists_isMinOn_unweightedLoss (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      IsMinOn (unweightedLoss φ X) (Metric.sphere 0 1) c :=
  exists_isMinOn_of_isLeast (isLeast_image_unweightedLoss_unitSphere φ X)
/-- Global unit-sphere minimizer existence for `type1Loss` when `[NeZero k]`. -/
theorem exists_isMinOn_type1Loss (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      IsMinOn (type1Loss φ σ X) (Metric.sphere 0 1) c :=
  exists_isMinOn_of_isLeast (isLeast_image_type1Loss_unitSphere φ σ X)
/-- Global unit-sphere minimizer existence for `type2Loss` when `[NeZero k]`. -/
theorem exists_isMinOn_type2Loss (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      IsMinOn (type2Loss φ σ batches) (Metric.sphere 0 1) c :=
  exists_isMinOn_of_isLeast (isLeast_image_type2Loss_unitSphere φ σ batches)
/-- Global unit-sphere MLE maximizer existence for `type1Likelihood` when `[NeZero k]` and
`σ ≠ 0`. -/
theorem exists_isMaxOn_type1Likelihood {σ : ℝ} (hσ : σ ≠ 0)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      IsMaxOn (type1Likelihood φ σ X) (Metric.sphere 0 1) c :=
  let ⟨c, hc, hmin⟩ := exists_isMinOn_type1Loss φ σ X
  ⟨c, hc, (isMaxOn_type1Likelihood_unitSphere_iff φ hσ X c).mpr hmin⟩
/-- Global unit-sphere MLE maximizer existence for `type2Likelihood` when `[NeZero k]` and
`∀ i, σ i ≠ 0`. -/
theorem exists_isMaxOn_type2Likelihood {σ : Fin (R + 1) → ℝ} (hσ : ∀ i, σ i ≠ 0)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      IsMaxOn (type2Likelihood φ σ batches) (Metric.sphere 0 1) c :=
  let ⟨c, hc, hmin⟩ := exists_isMinOn_type2Loss φ σ batches
  ⟨c, hc, (isMaxOn_type2Likelihood_unitSphere_iff φ hσ batches c).mpr hmin⟩

end SpectralOptimality

/-! ### Exact Noiseless Singularity Recovery and Planar Witness -/

section NoiselessRecovery

variable {d k : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- If `X ⊆ singularitySet Ω (detectionFun φ c_*)` with `c_* ∈ Metric.sphere 0 1` and `σ ≠ 0`,
then `c_*` achieves zero `type1Loss`, globally minimizes `type1Loss` on the unit sphere, and
globally maximizes `type1Likelihood` on the unit sphere. -/
theorem isMinOn_type1Loss_of_subset_singularitySet {σ : ℝ} (hσ : σ ≠ 0)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {cStar : EuclideanSpace ℝ (Fin k)}
    (hcStar : cStar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (hX : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ singularitySet Ω (detectionFun φ cStar)) :
    cStar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ∧
      type1Loss φ σ X cStar = 0 ∧
      IsMinOn (type1Loss φ σ X) (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) cStar ∧
      IsMaxOn (type1Likelihood φ σ X) (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) cStar := by
  have hzero : type1Loss φ σ X cStar = 0 :=
    (type1Loss_def φ σ X cStar).trans <| Finset.sum_eq_zero fun x hx ↦ by
      simp [(mem_singularitySet_iff.mp (hX hx)).2]
  have hmin : IsMinOn (type1Loss φ σ X) (Metric.sphere 0 1) cStar :=
    fun c _ ↦ hzero ▸ type1Loss_nonneg φ σ X c
  exact ⟨hcStar, hzero, hmin, (isMaxOn_type1Likelihood_unitSphere_iff φ hσ X cStar).mpr hmin⟩

/-- **Exact Noiseless Singularity Recovery**: if `F_* = detectionFun φ c_*` with
`c_* ∈ Metric.sphere 0 1`, `X ⊆ singularitySet Ω F_*`, and every coefficient vector vanishing on
`X` is a scalar multiple of `c_*`, then for any `σ ≠ 0` every unit-sphere maximizer `c` of
`type1Likelihood φ σ X` satisfies `c = c_* ∨ c = -c_*` and recovers `singularitySet Ω F_*`. -/
theorem noiseless_recovery_of_isMaxOn_type1Likelihood {σ : ℝ} (hσ : σ ≠ 0)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {cStar c : EuclideanSpace ℝ (Fin k)}
    (hcStar : cStar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (hX : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ singularitySet Ω (detectionFun φ cStar))
    (hspan : ∀ c' : EuclideanSpace ℝ (Fin k),
      (∀ x ∈ X, detectionFun φ c' x = 0) → ∃ α : ℝ, c' = α • cStar)
    (hc : c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (hmax : IsMaxOn (type1Likelihood φ σ X) (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) c) :
    (c = cStar ∨ c = -cStar) ∧
      singularitySet Ω (detectionFun φ c) = singularitySet Ω (detectionFun φ cStar) := by
  have hmin := (isMaxOn_type1Likelihood_unitSphere_iff φ hσ X c).mp hmax
  have hstar_zero := (isMinOn_type1Loss_of_subset_singularitySet φ Ω hσ hcStar hX).2.1
  have hc_zero := le_antisymm (hstar_zero ▸ hmin hcStar) (type1Loss_nonneg φ σ X c)
  have hall_zero : ∀ x ∈ X, detectionFun φ c x = 0 := fun x hx ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by positivity).mp
      (type1Loss_def φ σ X c ▸ hc_zero) x hx
    exact sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp hterm).resolve_right (mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ)))
  obtain ⟨α, hα⟩ := hspan c hall_zero
  have hnorm_c : ‖c‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hc
  have hnorm_star : ‖cStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hcStar
  have habs : |α| = 1 := by rwa [hα, norm_smul, Real.norm_eq_abs, hnorm_star, mul_one] at hnorm_c
  have hpm : c = cStar ∨ c = -cStar := by
    rcases abs_eq (zero_le_one' ℝ) |>.mp habs with rfl | rfl
    · exact Or.inl (by simpa using hα)
    · exact Or.inr (by simpa using hα)
  exact ⟨hpm, hpm.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ singularitySet_detectionFun_neg Ω φ cStar)⟩

end NoiselessRecovery

/-- Concrete planar witness (`d = 2`, `k = 3`) on `Ω = (-1, 1)²` with monomial basis
`φ = (x₀², x₁², 1)` and interior circle `x₀² + x₁² - 1/4 = 0` sampled at `(1/2, 0)`, `(0, 1/2)`,
and `(3/10, 4/10)`: the singularity set is compact, all hypotheses of
`noiseless_recovery_of_isMaxOn_type1Likelihood` hold jointly, and for every `σ ≠ 0` a unit-sphere
MLE maximizer exists and recovers the exact circle singularity set. -/
theorem exists_planar_circle_noiseless_recovery_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (cStar : EuclideanSpace ℝ (Fin 3)) (X : Finset (EuclideanSpace ℝ (Fin 2))),
      Ω = {x | x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Ioo (-1 : ℝ) 1} ∧
      Bornology.IsBounded Ω ∧ cStar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      singularitySet Ω (detectionFun φ cStar) =
        singularitySet Ω (fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4) ∧
      IsCompact (singularitySet Ω (detectionFun φ cStar)) ∧ X.card = 3 ∧
      (X : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω ∧
      (X : Set (EuclideanSpace ℝ (Fin 2))) ⊆ singularitySet Ω (detectionFun φ cStar) ∧
      (∀ c : EuclideanSpace ℝ (Fin 3),
        (∀ x ∈ X, detectionFun φ c x = 0) → ∃ α : ℝ, c = α • cStar) ∧
      ∀ {σ : ℝ}, σ ≠ 0 →
        (∃ c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          IsMaxOn (type1Likelihood φ σ X) (Metric.sphere 0 1) c) ∧
        ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          IsMaxOn (type1Likelihood φ σ X) (Metric.sphere 0 1) c →
            (c = cStar ∨ c = -cStar) ∧
              singularitySet Ω (detectionFun φ c) =
                singularitySet Ω (fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4) := by
  classical
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Ioo (-1 : ℝ) 1}
  let φ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun | 0 => fun x ↦ x.ofLp 0 ^ 2 | 1 => fun x ↦ x.ofLp 1 ^ 2 | 2 => fun _ ↦ 1
  let vRaw : Fin 3 → ℝ := fun | 0 => 4 | 1 => 4 | 2 => -1
  let cStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ((Real.sqrt (vRaw ⬝ᵥ vRaw))⁻¹ • vRaw)
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ) / 2, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2]
  let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ) / 10, 4 / 10]
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {p₁, p₂, p₃}
  have hv_dot : vRaw ⬝ᵥ vRaw = 33 := by simp [vRaw, dotProduct, Fin.sum_univ_three]; norm_num
  have hv_ne : vRaw ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [vRaw] at this
  have hcStar : cStar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Matrix.toLp_mem_sphere_iff_mem_unitDotSphere.mpr
      (Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hv_ne)
  have hsqrt_pos : 0 < Real.sqrt 33 := Real.sqrt_pos.mpr (by norm_num)
  have hf_star : detectionFun φ cStar =
      fun x ↦ 4 * (Real.sqrt 33)⁻¹ * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4) := by
    ext x; change ∑ i : Fin 3, ((Real.sqrt (vRaw ⬝ᵥ vRaw))⁻¹ * vRaw i) * φ i x = _
    rw [hv_dot, Fin.sum_univ_three]; dsimp only [vRaw, φ]; ring
  have hsing_eq : singularitySet Ω (detectionFun φ cStar) =
      singularitySet Ω (fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4) :=
    hf_star ▸ singularitySet_const_mul Ω _ (mul_ne_zero (by norm_num) (inv_ne_zero hsqrt_pos.ne'))
  have hΩ_bdd : Bornology.IsBounded Ω := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun x ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ 2 ^ 2; nlinarith
  have hcomp : IsCompact (singularitySet Ω (detectionFun φ cStar)) := by
    rw [hsing_eq]
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 :=
      PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 :=
      PiLp.continuous_apply 2 _ 1
    exact isCompact_singularitySet hΩ_bdd
      (((hc0.pow 2).add (hc1.pow 2)).sub continuous_const).continuousOn
  have hp12 : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h; norm_num [p₁, p₂] at this
  have hp13 : p₁ ≠ p₃ := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h; norm_num [p₁, p₃] at this
  have hp23 : p₂ ≠ p₃ := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h; norm_num [p₂, p₃] at this
  have hX_Ω : (X : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω := by
    intro x hx; simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [Ω, p₁, p₂, p₃, Set.mem_Ioo] <;> norm_num
  have hX_sing : (X : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      singularitySet Ω (detectionFun φ cStar) := by
    rw [hsing_eq]; intro x hx; refine mem_singularitySet_iff.mpr ⟨subset_closure (hX_Ω hx), ?_⟩
    simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [p₁, p₂, p₃] <;> norm_num
  have hspan : ∀ c : EuclideanSpace ℝ (Fin 3),
      (∀ x ∈ X, detectionFun φ c x = 0) → ∃ α : ℝ, c = α • cStar := by
    intro c hc0
    have hp₁_eq := hc0 p₁ (by simp [X]); have hp₂_eq := hc0 p₂ (by simp [X])
    rw [detectionFun_def, Fin.sum_univ_three] at hp₁_eq hp₂_eq
    dsimp only [φ, p₁, p₂] at hp₁_eq hp₂_eq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp₁_eq hp₂_eq
    norm_num at hp₁_eq hp₂_eq
    refine ⟨-c.ofLp 2 * Real.sqrt 33, ?_⟩
    ext i
    change c.ofLp i = -c.ofLp 2 * Real.sqrt 33 * ((Real.sqrt (vRaw ⬝ᵥ vRaw))⁻¹ * vRaw i)
    rw [hv_dot, ← mul_assoc, mul_assoc (-c.ofLp 2), mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vRaw] <;> linarith
  refine ⟨Ω, φ, cStar, X, rfl, hΩ_bdd, hcStar, hsing_eq, hcomp, by simp [X, hp12, hp13, hp23],
    hX_Ω, hX_sing, hspan, fun {σ} hσ ↦ ⟨exists_isMaxOn_type1Likelihood φ hσ X, fun c hc hmax ↦ ?_⟩⟩
  have hrec := noiseless_recovery_of_isMaxOn_type1Likelihood φ Ω hσ hcStar hX_sing hspan hc hmax
  exact ⟨hrec.1, hrec.2.trans hsing_eq⟩

end Papers.arxiv_2506_23344
