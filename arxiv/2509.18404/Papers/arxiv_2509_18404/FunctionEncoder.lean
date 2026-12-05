module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingjian Li, Kelvin Kan, Deepanshu Verma,
   Krishna Kumar, Stanley Osher, and Ján Drgoňa, "Zero-Shot Transferable Solution Method for
   Parametric Optimal Control Problems", arXiv:2509.18404 (2026-03-11),
   https://arxiv.org/abs/2509.18404. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18404.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization
public import PaperLib.Analysis.InnerProductSpace.Tikhonov
public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Algebra.Order.Star.Real

/-!
# Function Encoder Basis Representation, Least-Squares Coefficients, and Tikhonov Regularization

This module formalizes the mathematical framework of Function Encoders (FEs) for representing and
adapting control policies in real inner product and Hilbert spaces:

1. **Linear basis expansion & neural network realizations**: `FunctionEncoder.linearComb`,
   `FunctionEncoder.feEval`, `FunctionEncoder.controlFE`, `FunctionEncoder.annBasisRealize`,
   `FunctionEncoder.annStateTimeBasis`, and `FunctionEncoder.multiHeadBasisNet` (assembled via
   `NeuralNetwork.ANN.parallelizeConstInOut`), together with block-extraction realization.
2. **Hilbert-space least squares & closed-form Gram solution**: `FunctionEncoder.hilbertLSLoss`,
   `FunctionEncoder.synthesisCLM`, `FunctionEncoder.gramMatrix`, `FunctionEncoder.rhsVector`, and
   `FunctionEncoder.gramCoeffs`, bridged directly to `ContinuousLinearMap.IsLeastSquaresSol`,
   Pythagorean residual splitting, unique solvability under linear independence, and the
   minimum-norm Moore--Penrose solution without linear independence.
3. **Tikhonov regularization**: `FunctionEncoder.tikhonovLSLoss`,
   `FunctionEncoder.tikhonovGramMatrix`, and `FunctionEncoder.tikhonovGramCoeffs`, proving
   unconditional positive definiteness for `0 < lam`, bridging to
   `ContinuousLinearMap.tikhonovMinimizer`, and proving convergence as `lam → 0⁺` under linear
   independence.
4. **Empirical least squares & control specialization**: `FunctionEncoder.featureMatrix`,
   `FunctionEncoder.empiricalGram`, `FunctionEncoder.empiricalRHS`,
   `FunctionEncoder.empiricalLSLoss`, `FunctionEncoder.empiricalTikhonovLSLoss`,
   `FunctionEncoder.empiricalTikhonovCoeffs`, and `FunctionEncoder.empiricalControlLSLoss`.

## Main declarations

- `FunctionEncoder.linearComb`, `FunctionEncoder.feEval`, `FunctionEncoder.controlFE`,
  `FunctionEncoder.annBasisRealize`, `FunctionEncoder.continuous_annBasisRealize`,
  `FunctionEncoder.annStateTimeBasis`, `FunctionEncoder.continuous_annStateTimeBasis`,
  `FunctionEncoder.multiHeadBasisNet`, `FunctionEncoder.multiHeadBasisNet_realize_block`.
- `FunctionEncoder.hilbertLSLoss`, `FunctionEncoder.synthesisCLM`,
  `FunctionEncoder.gramMatrix`, `FunctionEncoder.posSemidef_gramMatrix`,
  `FunctionEncoder.posDef_gramMatrix_iff_linearIndependent`, `FunctionEncoder.rhsVector`,
  `FunctionEncoder.gramCoeffs`, `FunctionEncoder.isMinOn_hilbertLSLoss_iff_isLeastSquaresSol`,
  `FunctionEncoder.isLeastSquaresSol_synthesisCLM_iff_normal_eq`,
  `FunctionEncoder.hilbertLSLoss_sub_eq_of_normal_eq`,
  `FunctionEncoder.isMinOn_hilbertLSLoss_iff_eq_gramCoeffs`,
  `FunctionEncoder.existsUnique_isMinOn_hilbertLSLoss`,
  `FunctionEncoder.isMinOn_hilbertLSLoss_moorePenroseInverse`,
  `FunctionEncoder.existsUnique_minNorm_isMinOn_hilbertLSLoss`.
- `FunctionEncoder.tikhonovLSLoss`, `FunctionEncoder.tikhonovGramMatrix`,
  `FunctionEncoder.tikhonovGramCoeffs`, `FunctionEncoder.posDef_tikhonovGramMatrix`,
  `FunctionEncoder.tikhonovMinimizer_synthesisCLM_eq`,
  `FunctionEncoder.isMinOn_tikhonovLSLoss_iff_eq_tikhonovGramCoeffs`,
  `FunctionEncoder.existsUnique_isMinOn_tikhonovLSLoss`,
  `FunctionEncoder.tendsto_tikhonovGramCoeffs_nhdsWithin_zero`.
- `FunctionEncoder.featureMatrix`, `FunctionEncoder.empiricalGram`,
  `FunctionEncoder.empiricalRHS`, `FunctionEncoder.empiricalLSLoss`,
  `FunctionEncoder.empiricalGram_eq_average_transpose_mul`,
  `FunctionEncoder.empiricalRHS_eq_average_transpose_mulVec`,
  `FunctionEncoder.posSemidef_empiricalGram`,
  `FunctionEncoder.isMinOn_empiricalLSLoss_iff_normal_eq`,
  `FunctionEncoder.isMinOn_empiricalLSLoss_iff_eq_inv_mulVec`,
  `FunctionEncoder.existsUnique_isMinOn_empiricalLSLoss`,
  `FunctionEncoder.empiricalTikhonovLSLoss`, `FunctionEncoder.empiricalTikhonovCoeffs`,
  `FunctionEncoder.posDef_empiricalTikhonovGram`,
  `FunctionEncoder.isMinOn_empiricalTikhonovLSLoss_iff_eq_empiricalTikhonovCoeffs`,
  `FunctionEncoder.existsUnique_isMinOn_empiricalTikhonovLSLoss`,
  `FunctionEncoder.empiricalLSLoss_sub_eq_of_normal_eq`,
  `FunctionEncoder.empiricalControlLSLoss`, `FunctionEncoder.empiricalControlLSLoss_eq_controlFE`,
  `FunctionEncoder.isMinOn_empiricalControlLSLoss_iff_normal_eq`,
  `FunctionEncoder.isMinOn_empiricalControlLSLoss_iff_eq_inv_mulVec`,
  `FunctionEncoder.exists_gramCoeffs_and_tikhonovGramMatrix_witness`.

## Source correspondence

From `arxiv-ver.tex`:
- `\eqref{eq:fe_formulation}` (L167): `linearComb`, `feEval`.
- `\eqref{eq:ls_problem}`, `\eqref{eq:ls_solution}` (L173-195): `hilbertLSLoss`,
  `synthesisCLM`, `gramMatrix`, `rhsVector`, `gramCoeffs`, and normal-equation equivalences.
- Tikhonov regularization (L196-197): `tikhonovLSLoss`, `tikhonovGramMatrix`,
  `tikhonovGramCoeffs`, `posDef_tikhonovGramMatrix`, `tikhonovMinimizer_synthesisCLM_eq`,
  `tendsto_tikhonovGramCoeffs_nhdsWithin_zero`.
- `\eqref{eq:control_fe}` (L224) and multi-head MLP basis realization (L351):
  `controlFE`, `annBasisRealize`, `annStateTimeBasis`, `multiHeadBasisNet`.
- `\eqref{eq:c_min}` (L230-232) and Appendix sample average equations (L703-719):
  `featureMatrix`, `empiricalGram`, `empiricalRHS`, `empiricalLSLoss`,
  `empiricalGram_eq_average_transpose_mul`, `empiricalRHS_eq_average_transpose_mulVec`,
  `empiricalControlLSLoss`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2509_18404

namespace FunctionEncoder

/-! ### Linear Basis Expansion & Neural Network Realizations -/

section LinearBasisAndNeuralNets

section LinearComb

variable {ℋ : Type*} [AddCommMonoid ℋ] [Module ℝ ℋ] {p : ℕ}

/-- Linear combination `∑ j : Fin p, c j • φ j` of `p` basis elements in a real vector space. -/
def linearComb (φ : Fin p → ℋ) (c : Fin p → ℝ) : ℋ :=
  ∑ j : Fin p, c j • φ j

/-- Definitional expansion of `FunctionEncoder.linearComb`. -/
lemma linearComb_def (φ : Fin p → ℋ) :
    linearComb φ = fun c ↦ ∑ j : Fin p, c j • φ j := rfl

/-- Pointwise evaluation of `FunctionEncoder.linearComb`. -/
@[simp, grind =]
lemma linearComb_apply (φ : Fin p → ℋ) (c : Fin p → ℝ) :
    linearComb φ c = ∑ j : Fin p, c j • φ j := rfl

/-- The linear combination with zero coefficients vanishes. -/
lemma linearComb_zero (φ : Fin p → ℋ) : linearComb φ 0 = 0 := by
  simp

/-- Additivity of `linearComb` in the coefficient vector. -/
lemma linearComb_add (φ : Fin p → ℋ) (c₁ c₂ : Fin p → ℝ) :
    linearComb φ (c₁ + c₂) = linearComb φ c₁ + linearComb φ c₂ := by
  simp only [linearComb_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `linearComb` in the coefficient vector. -/
lemma linearComb_smul (φ : Fin p → ℋ) (r : ℝ) (c : Fin p → ℝ) :
    linearComb φ (r • c) = r • linearComb φ c := by
  simp only [linearComb_apply, Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]

/-- Evaluating `linearComb` at a standard basis coefficient vector `Pi.single j r`. -/
lemma linearComb_single (φ : Fin p → ℋ) (j : Fin p) (r : ℝ) :
    linearComb φ (Pi.single j r) = r • φ j := by
  simp [Pi.single_apply]

end LinearComb

section LinearCombGroup

variable {ℋ : Type*} [AddCommGroup ℋ] [Module ℝ ℋ] {p : ℕ}

/-- Negation of `linearComb` in the coefficient vector. -/
lemma linearComb_neg (φ : Fin p → ℋ) (c : Fin p → ℝ) :
    linearComb φ (-c) = -linearComb φ c := by
  simp only [linearComb_apply, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- Subtracting two linear combinations corresponds to subtracting coefficient vectors. -/
lemma linearComb_sub (φ : Fin p → ℋ) (c₁ c₂ : Fin p → ℝ) :
    linearComb φ (c₁ - c₂) = linearComb φ c₁ - linearComb φ c₂ := by
  rw [sub_eq_add_neg, linearComb_add, linearComb_neg, sub_eq_add_neg]

end LinearCombGroup

section FunctionEvaluations

/-- Pointwise evaluation of a function-encoder linear combination `(x : X) ↦ ∑ j, c j • φ j x`. -/
def feEval {X V : Type*} [AddCommMonoid V] [Module ℝ V] {p : ℕ}
    (φ : Fin p → X → V) (c : Fin p → ℝ) (x : X) : V :=
  ∑ j : Fin p, c j • φ j x

/-- Definitional expansion of `FunctionEncoder.feEval`. -/
lemma feEval_def {X V : Type*} [AddCommMonoid V] [Module ℝ V] {p : ℕ}
    (φ : Fin p → X → V) (c : Fin p → ℝ) :
    feEval φ c = fun x ↦ ∑ j : Fin p, c j • φ j x := rfl

/-- Pointwise evaluation of `FunctionEncoder.feEval`. -/
@[simp, grind =]
lemma feEval_apply {X V : Type*} [AddCommMonoid V] [Module ℝ V] {p : ℕ}
    (φ : Fin p → X → V) (c : Fin p → ℝ) (x : X) :
    feEval φ c x = ∑ j : Fin p, c j • φ j x := rfl

/-- `feEval φ c` coincides with `linearComb φ c` in the function space `X → V`. -/
lemma feEval_eq_linearComb {X V : Type*} [AddCommMonoid V] [Module ℝ V] {p : ℕ}
    (φ : Fin p → X → V) (c : Fin p → ℝ) :
    feEval φ c = linearComb φ c := by
  ext x
  simp

/-- Function-encoder control policy `(x, t) ↦ ∑ j, c j • φ j x t`. -/
def controlFE {X T U : Type*} [AddCommMonoid U] [Module ℝ U] {p : ℕ}
    (φ : Fin p → X → T → U) (c : Fin p → ℝ) (x : X) (t : T) : U :=
  ∑ j : Fin p, c j • φ j x t

/-- Definitional expansion of `FunctionEncoder.controlFE`. -/
lemma controlFE_def {X T U : Type*} [AddCommMonoid U] [Module ℝ U] {p : ℕ}
    (φ : Fin p → X → T → U) (c : Fin p → ℝ) :
    controlFE φ c = fun x t ↦ ∑ j : Fin p, c j • φ j x t := rfl

/-- Pointwise evaluation of `FunctionEncoder.controlFE`. -/
@[simp, grind =]
lemma controlFE_apply {X T U : Type*} [AddCommMonoid U] [Module ℝ U] {p : ℕ}
    (φ : Fin p → X → T → U) (c : Fin p → ℝ) (x : X) (t : T) :
    controlFE φ c x t = ∑ j : Fin p, c j • φ j x t := rfl

/-- Expresses `controlFE` as `feEval` on the product state-time domain `X × T`. -/
lemma controlFE_eq_feEval {X T U : Type*} [AddCommMonoid U] [Module ℝ U] {p : ℕ}
    (φ : Fin p → X → T → U) (c : Fin p → ℝ) (x : X) (t : T) :
    controlFE φ c x t = feEval (fun j (q : X × T) ↦ φ j q.1 q.2) c (x, t) := rfl

end FunctionEvaluations

section NeuralNetRealizations

/-- Realizes each neural network in `nets : Fin p → NeuralNetwork.ANN` as a basis map
`EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` along common input/output dimensions. -/
def annBasisRealize {p d m : ℕ} (nets : Fin p → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = d) (hout : ∀ j, (nets j).outDim = m)
    (j : Fin p) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 ((nets j).realizeAt a (hin j) (hout j) x.ofLp)

/-- Definitional expansion of `FunctionEncoder.annBasisRealize`. -/
lemma annBasisRealize_def {p d m : ℕ} (nets : Fin p → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = d) (hout : ∀ j, (nets j).outDim = m)
    (j : Fin p) (x : EuclideanSpace ℝ (Fin d)) :
    annBasisRealize nets a hin hout j x =
      WithLp.toLp 2 ((nets j).realizeAt a (hin j) (hout j) x.ofLp) := rfl

/-- Coordinate-space view of `FunctionEncoder.annBasisRealize`. -/
@[simp, grind =]
lemma ofLp_annBasisRealize {p d m : ℕ} (nets : Fin p → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = d) (hout : ∀ j, (nets j).outDim = m)
    (j : Fin p) (x : EuclideanSpace ℝ (Fin d)) :
    (annBasisRealize nets a hin hout j x).ofLp =
      (nets j).realizeAt a (hin j) (hout j) x.ofLp := rfl

/-- Continuity of `annBasisRealize nets a hin hout j` for every continuous activation `a`. -/
theorem continuous_annBasisRealize {p d m : ℕ} (nets : Fin p → NeuralNetwork.ANN)
    {a : ℝ → ℝ} (ha : Continuous a)
    (hin : ∀ j, (nets j).inDim = d) (hout : ∀ j, (nets j).outDim = m) (j : Fin p) :
    Continuous (annBasisRealize nets a hin hout j) :=
  (PiLp.continuous_toLp 2 _).comp
    (((nets j).continuous_realizeAt ha (hin j) (hout j)).comp (PiLp.continuous_ofLp 2 _))

/-- State-time neural network basis function `(x, t) ↦ φ_j(packStateTime x t)` for feedback
control parameterization on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
def annStateTimeBasis {p n m : ℕ} (nets : Fin p → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = n + 1) (hout : ∀ j, (nets j).outDim = m)
    (j : Fin p) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  annBasisRealize nets a hin hout j (OptimalControl.packStateTime x t)

/-- Definitional expansion of `FunctionEncoder.annStateTimeBasis`. -/
lemma annStateTimeBasis_def {p n m : ℕ} (nets : Fin p → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = n + 1) (hout : ∀ j, (nets j).outDim = m) (j : Fin p) :
    annStateTimeBasis nets a hin hout j =
      fun x t ↦ annBasisRealize nets a hin hout j (OptimalControl.packStateTime x t) := rfl

/-- Pointwise evaluation of `FunctionEncoder.annStateTimeBasis`. -/
@[simp, grind =]
lemma annStateTimeBasis_apply {p n m : ℕ} (nets : Fin p → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = n + 1) (hout : ∀ j, (nets j).outDim = m)
    (j : Fin p) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    annStateTimeBasis nets a hin hout j x t =
      annBasisRealize nets a hin hout j (OptimalControl.packStateTime x t) := rfl

/-- Joint continuity in `(x, t)` of `annStateTimeBasis nets a hin hout j` for continuous `a`. -/
theorem continuous_annStateTimeBasis {p n m : ℕ} (nets : Fin p → NeuralNetwork.ANN)
    {a : ℝ → ℝ} (ha : Continuous a)
    (hin : ∀ j, (nets j).inDim = n + 1) (hout : ∀ j, (nets j).outDim = m) (j : Fin p) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      annStateTimeBasis nets a hin hout j q.1 q.2) :=
  (continuous_annBasisRealize nets ha hin hout j).comp OptimalControl.continuous_packStateTime

/-- Bundles `p` equal-depth, homogeneous-endpoint basis networks `nets : Fin p → NeuralNetwork.ANN`
into a single multi-head ANN via `NeuralNetwork.ANN.parallelizeConstInOut`. -/
def multiHeadBasisNet {p L d m : ℕ} (nets : Fin p → NeuralNetwork.ANN)
    (hL : ∀ j, (nets j).length = L)
    (hin : ∀ j, (nets j).inDim = d)
    (hout : ∀ j, (nets j).outDim = m) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.parallelizeConstInOut L d m nets hL hin hout

/-- Definitional expansion of `FunctionEncoder.multiHeadBasisNet`. -/
lemma multiHeadBasisNet_def {p L d m : ℕ} (nets : Fin p → NeuralNetwork.ANN)
    (hL : ∀ j, (nets j).length = L)
    (hin : ∀ j, (nets j).inDim = d)
    (hout : ∀ j, (nets j).outDim = m) :
    multiHeadBasisNet nets hL hin hout =
      NeuralNetwork.ANN.parallelizeConstInOut L d m nets hL hin hout := rfl

@[simp, grind =]
lemma inDim_multiHeadBasisNet {p L d m : ℕ} (nets : Fin p → NeuralNetwork.ANN)
    (hL : ∀ j, (nets j).length = L)
    (hin : ∀ j, (nets j).inDim = d)
    (hout : ∀ j, (nets j).outDim = m) :
    (multiHeadBasisNet nets hL hin hout).inDim = p * d :=
  NeuralNetwork.ANN.inDim_parallelizeConstInOut L d m nets hL hin hout

@[simp, grind =]
lemma outDim_multiHeadBasisNet {p L d m : ℕ} (nets : Fin p → NeuralNetwork.ANN)
    (hL : ∀ j, (nets j).length = L)
    (hin : ∀ j, (nets j).inDim = d)
    (hout : ∀ j, (nets j).outDim = m) :
    (multiHeadBasisNet nets hL hin hout).outDim = p * m :=
  NeuralNetwork.ANN.outDim_parallelizeConstInOut L d m nets hL hin hout

/-- Depth of `multiHeadBasisNet nets hL hin hout` when `1 ≤ L`. -/
theorem length_multiHeadBasisNet {p L d m : ℕ} (hpos : 1 ≤ L)
    (nets : Fin p → NeuralNetwork.ANN)
    (hL : ∀ j, (nets j).length = L)
    (hin : ∀ j, (nets j).inDim = d)
    (hout : ∀ j, (nets j).outDim = m) :
    (multiHeadBasisNet nets hL hin hout).length = L :=
  NeuralNetwork.ANN.length_parallelizeConstInOut hpos d m nets hL hin hout

/-- Evaluating `multiHeadBasisNet` on `p` copies of `x.ofLp` recovers `annBasisRealize` on block
`j`. -/
theorem multiHeadBasisNet_realize_block {p L d m : ℕ} (nets : Fin p → NeuralNetwork.ANN)
    (hL : ∀ j, (nets j).length = L)
    (hin : ∀ j, (nets j).inDim = d)
    (hout : ∀ j, (nets j).outDim = m)
    (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin p) :
    WithLp.toLp 2 (NeuralNetwork.blockVec
      ((multiHeadBasisNet nets hL hin hout).realize a
        (NeuralNetwork.concatVec fun _ : Fin p ↦ x.ofLp)) j) =
      annBasisRealize nets a hin hout j x := by
  change WithLp.toLp 2 (NeuralNetwork.blockVec
    ((NeuralNetwork.ANN.parallelizeConstInOut L d m nets hL hin hout).realize a
      (NeuralNetwork.concatVec fun _ : Fin p ↦ x.ofLp)) j) = _
  rw [NeuralNetwork.ANN.realize_parallelizeConstInOut, NeuralNetwork.blockVec_concatVec]
  rfl

/-- Function-encoder evaluation over `annBasisRealize` equals the `c`-weighted sum of the output
blocks of `multiHeadBasisNet`. -/
theorem feEval_annBasisRealize_eq_sum_blockVec {p L d m : ℕ}
    (nets : Fin p → NeuralNetwork.ANN)
    (hL : ∀ j, (nets j).length = L)
    (hin : ∀ j, (nets j).inDim = d)
    (hout : ∀ j, (nets j).outDim = m)
    (a : ℝ → ℝ) (c : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    feEval (annBasisRealize nets a hin hout) c x =
      ∑ j : Fin p, c j • WithLp.toLp 2 (NeuralNetwork.blockVec
        ((multiHeadBasisNet nets hL hin hout).realize a
          (NeuralNetwork.concatVec fun _ : Fin p ↦ x.ofLp)) j) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [multiHeadBasisNet_realize_block]

end NeuralNetRealizations

end LinearBasisAndNeuralNets

/-! ### Hilbert-Space Least-Squares Problem & Closed-Form Gram Solution -/

section HilbertLeastSquares

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] {p : ℕ}

/-- Least-squares objective `‖h - linearComb φ c‖ ^ 2` for projecting `h : ℋ` onto the span of
`φ : Fin p → ℋ`. -/
noncomputable def hilbertLSLoss (φ : Fin p → ℋ) (h : ℋ) (c : Fin p → ℝ) : ℝ :=
  ‖h - linearComb φ c‖ ^ 2

/-- Definitional expansion of `FunctionEncoder.hilbertLSLoss`. -/
lemma hilbertLSLoss_def (φ : Fin p → ℋ) (h : ℋ) :
    hilbertLSLoss φ h = fun c ↦ ‖h - linearComb φ c‖ ^ 2 := rfl

/-- Pointwise evaluation of `FunctionEncoder.hilbertLSLoss`. -/
@[simp, grind =]
lemma hilbertLSLoss_apply (φ : Fin p → ℋ) (h : ℋ) (c : Fin p → ℝ) :
    hilbertLSLoss φ h c = ‖h - linearComb φ c‖ ^ 2 := rfl

/-- Nonnegativity of `hilbertLSLoss`. -/
lemma hilbertLSLoss_nonneg (φ : Fin p → ℋ) (h : ℋ) (c : Fin p → ℝ) :
    0 ≤ hilbertLSLoss φ h c :=
  sq_nonneg _

/-- Synthesis operator `EuclideanSpace ℝ (Fin p) →L[ℝ] ℋ` mapping `c ↦ ∑ j, c j • φ j`. -/
noncomputable def synthesisCLM (φ : Fin p → ℋ) : EuclideanSpace ℝ (Fin p) →L[ℝ] ℋ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ linearComb φ c.ofLp
      map_add' := fun c₁ c₂ ↦ linearComb_add φ c₁.ofLp c₂.ofLp
      map_smul' := fun r c ↦ linearComb_smul φ r c.ofLp }

/-- Pointwise evaluation of `FunctionEncoder.synthesisCLM`. -/
@[simp, grind =]
lemma synthesisCLM_apply (φ : Fin p → ℋ) (c : EuclideanSpace ℝ (Fin p)) :
    synthesisCLM φ c = linearComb φ c.ofLp := rfl

/-- Evaluation of `synthesisCLM φ` on `WithLp.toLp 2 c`. -/
lemma synthesisCLM_toLp (φ : Fin p → ℋ) (c : Fin p → ℝ) :
    synthesisCLM φ (WithLp.toLp 2 c) = linearComb φ c := rfl

/-- Evaluating `synthesisCLM φ` on the `j`-th standard basis vector yields `φ j`. -/
lemma synthesisCLM_single (φ : Fin p → ℋ) (j : Fin p) :
    synthesisCLM φ (EuclideanSpace.single j 1) = φ j := by
  rw [synthesisCLM_apply, EuclideanSpace.single, PiLp.ofLp_single, linearComb_single, one_smul]

/-- Injectivity of the synthesis operator is equivalent to linear independence of `φ`. -/
theorem synthesisCLM_injective_iff (φ : Fin p → ℋ) :
    Function.Injective (synthesisCLM φ) ↔ LinearIndependent ℝ φ := by
  rw [injective_iff_map_eq_zero (synthesisCLM φ), Fintype.linearIndependent_iff]
  constructor
  · intro h c hc
    have hc0 : WithLp.toLp 2 c = 0 := h (WithLp.toLp 2 c) (by simpa [linearComb_apply] using hc)
    intro j
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ x.ofLp j) hc0
  · intro h c hc
    have hc0 := h c.ofLp (by simpa [linearComb_apply] using hc)
    exact WithLp.ofLp_injective 2 (funext hc0)

/-- The `p × p` Gram matrix `(⟪φ i, φ j⟫_ℝ)_{i, j}` of the basis `φ : Fin p → ℋ`. -/
noncomputable def gramMatrix (φ : Fin p → ℋ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.gram ℝ φ

/-- Definitional expansion of `FunctionEncoder.gramMatrix`. -/
lemma gramMatrix_def (φ : Fin p → ℋ) : gramMatrix φ = Matrix.gram ℝ φ := rfl

/-- Entry formula `(gramMatrix φ) i j = ⟪φ i, φ j⟫_ℝ`. -/
@[simp, grind =]
lemma gramMatrix_apply (φ : Fin p → ℋ) (i j : Fin p) :
    gramMatrix φ i j = ⟪φ i, φ j⟫_ℝ := rfl

/-- The Gram matrix is symmetric (Hermitian over `ℝ`). -/
lemma isHermitian_gramMatrix (φ : Fin p → ℋ) : (gramMatrix φ).IsHermitian :=
  Matrix.isHermitian_gram ℝ φ

/-- The Gram matrix is positive semidefinite. -/
theorem posSemidef_gramMatrix (φ : Fin p → ℋ) : (gramMatrix φ).PosSemidef :=
  Matrix.posSemidef_gram ℝ φ

/-- Positive definiteness of `gramMatrix φ` is equivalent to linear independence of `φ`. -/
theorem posDef_gramMatrix_iff_linearIndependent (φ : Fin p → ℋ) :
    (gramMatrix φ).PosDef ↔ LinearIndependent ℝ φ :=
  Matrix.posDef_gram_iff_linearIndependent

/-- Quadratic-form identity `c₁ ⬝ᵥ gramMatrix φ *ᵥ c₂ = ⟪linearComb φ c₁, linearComb φ c₂⟫_ℝ`. -/
lemma dotProduct_gramMatrix_mulVec (φ : Fin p → ℋ) (c₁ c₂ : Fin p → ℝ) :
    c₁ ⬝ᵥ gramMatrix φ *ᵥ c₂ = ⟪linearComb φ c₁, linearComb φ c₂⟫_ℝ := by
  simpa only [star_trivial, gramMatrix_def, linearComb_apply] using
    Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) φ c₁ c₂

/-- Squared-norm identity `‖linearComb φ c‖ ^ 2 = c ⬝ᵥ gramMatrix φ *ᵥ c`. -/
lemma norm_sq_linearComb_eq_dotProduct_gramMatrix (φ : Fin p → ℋ) (c : Fin p → ℝ) :
    ‖linearComb φ c‖ ^ 2 = c ⬝ᵥ gramMatrix φ *ᵥ c := by
  rw [← real_inner_self_eq_norm_sq, dotProduct_gramMatrix_mulVec]

/-- Right-hand side correlation vector `(⟪h, φ j⟫_ℝ)_j` for the normal equations. -/
noncomputable def rhsVector (φ : Fin p → ℋ) (h : ℋ) : Fin p → ℝ :=
  fun j ↦ ⟪h, φ j⟫_ℝ

/-- Definitional expansion of `FunctionEncoder.rhsVector`. -/
lemma rhsVector_def (φ : Fin p → ℋ) (h : ℋ) :
    rhsVector φ h = fun j ↦ ⟪h, φ j⟫_ℝ := rfl

/-- Coordinate evaluation `(rhsVector φ h) j = ⟪h, φ j⟫_ℝ`. -/
@[simp, grind =]
lemma rhsVector_apply (φ : Fin p → ℋ) (h : ℋ) (j : Fin p) :
    rhsVector φ h j = ⟪h, φ j⟫_ℝ := rfl

/-- Applying `rhsVector φ` to `linearComb φ c` yields `gramMatrix φ *ᵥ c`. -/
lemma rhsVector_linearComb (φ : Fin p → ℋ) (c : Fin p → ℝ) :
    rhsVector φ (linearComb φ c) = gramMatrix φ *ᵥ c := by
  ext j
  rw [rhsVector_apply, linearComb_apply, sum_inner, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, conj_trivial, real_inner_comm, gramMatrix_apply, mul_comm]

/-- Closed-form Gram least-squares coefficient formula `(gramMatrix φ)⁻¹ *ᵥ rhsVector φ h`. -/
noncomputable def gramCoeffs (φ : Fin p → ℋ) (h : ℋ) : Fin p → ℝ :=
  (gramMatrix φ)⁻¹ *ᵥ rhsVector φ h

/-- Definitional expansion of `FunctionEncoder.gramCoeffs`. -/
lemma gramCoeffs_def (φ : Fin p → ℋ) (h : ℋ) :
    gramCoeffs φ h = (gramMatrix φ)⁻¹ *ᵥ rhsVector φ h := rfl

/-- When `gramMatrix φ` is positive definite, `gramCoeffs φ h` solves the normal equations. -/
theorem gramMatrix_mulVec_gramCoeffs_of_posDef (φ : Fin p → ℋ)
    (hG : (gramMatrix φ).PosDef) (h : ℋ) :
    gramMatrix φ *ᵥ gramCoeffs φ h = rhsVector φ h := by
  rw [gramCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit), Matrix.one_mulVec]

/-- When `φ` is linearly independent, `gramCoeffs φ h` solves the normal equations. -/
theorem gramMatrix_mulVec_gramCoeffs_of_linearIndependent (φ : Fin p → ℋ)
    (hli : LinearIndependent ℝ φ) (h : ℋ) :
    gramMatrix φ *ᵥ gramCoeffs φ h = rhsVector φ h :=
  gramMatrix_mulVec_gramCoeffs_of_posDef φ
    ((posDef_gramMatrix_iff_linearIndependent φ).mpr hli) h

/-- Minimizers of `hilbertLSLoss φ h` coincide with `ContinuousLinearMap.IsLeastSquaresSol` of
`synthesisCLM φ` for target `h`. -/
theorem isMinOn_hilbertLSLoss_iff_isLeastSquaresSol (φ : Fin p → ℋ) (h : ℋ) (c : Fin p → ℝ) :
    IsMinOn (hilbertLSLoss φ h) Set.univ c ↔
      ContinuousLinearMap.IsLeastSquaresSol (synthesisCLM φ) h (WithLp.toLp 2 c) := by
  rw [isMinOn_univ_iff, ContinuousLinearMap.isLeastSquaresSol_iff_sq]
  constructor
  · intro hc x
    simpa only [hilbertLSLoss_apply, synthesisCLM_apply, norm_sub_rev] using hc x.ofLp
  · intro hx c'
    simpa only [hilbertLSLoss_apply, synthesisCLM_apply, norm_sub_rev] using
      hx (WithLp.toLp 2 c')

/-- Least-squares optimality for `synthesisCLM φ` is equivalent to the Gram normal equation
`gramMatrix φ *ᵥ c = rhsVector φ h`. -/
theorem isLeastSquaresSol_synthesisCLM_iff_normal_eq (φ : Fin p → ℋ) (h : ℋ) (c : Fin p → ℝ) :
    ContinuousLinearMap.IsLeastSquaresSol (synthesisCLM φ) h (WithLp.toLp 2 c) ↔
      gramMatrix φ *ᵥ c = rhsVector φ h := by
  rw [ContinuousLinearMap.isLeastSquaresSol_iff_inner_apply_eq_zero]
  constructor
  · intro horth
    ext j
    have hj := horth (EuclideanSpace.single j 1)
    rw [synthesisCLM_single, synthesisCLM_toLp, inner_sub_right] at hj
    rw [← rhsVector_linearComb, rhsVector_apply, rhsVector_apply, real_inner_comm (φ j),
      real_inner_comm (φ j)]
    exact sub_eq_zero.mp hj
  · intro hnorm u
    rw [← rhsVector_linearComb] at hnorm
    rw [synthesisCLM_apply, synthesisCLM_toLp, linearComb_apply, sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_left, inner_sub_right]
    have hj := congrFun hnorm j
    rw [rhsVector_apply, rhsVector_apply] at hj
    rw [real_inner_comm (linearComb φ c) (φ j), real_inner_comm h (φ j), hj, sub_self, mul_zero]

/-- Minimizers of `hilbertLSLoss φ h` are characterized by the Gram normal equations. -/
theorem isMinOn_hilbertLSLoss_iff_normal_eq (φ : Fin p → ℋ) (h : ℋ) (c : Fin p → ℝ) :
    IsMinOn (hilbertLSLoss φ h) Set.univ c ↔ gramMatrix φ *ᵥ c = rhsVector φ h :=
  (isMinOn_hilbertLSLoss_iff_isLeastSquaresSol φ h c).trans
    (isLeastSquaresSol_synthesisCLM_iff_normal_eq φ h c)

/-- **Pythagorean excess identity**: if `cStar` satisfies the normal equation
`gramMatrix φ *ᵥ cStar = rhsVector φ h`, then
`hilbertLSLoss φ h c - hilbertLSLoss φ h cStar = ‖linearComb φ (c - cStar)‖ ^ 2`. -/
theorem hilbertLSLoss_sub_eq_of_normal_eq (φ : Fin p → ℋ) (h : ℋ) {cStar : Fin p → ℝ}
    (hstar : gramMatrix φ *ᵥ cStar = rhsVector φ h) (c : Fin p → ℝ) :
    hilbertLSLoss φ h c - hilbertLSLoss φ h cStar = ‖linearComb φ (c - cStar)‖ ^ 2 := by
  have hsol : ContinuousLinearMap.IsLeastSquaresSol (synthesisCLM φ) h (WithLp.toLp 2 cStar) :=
    (isLeastSquaresSol_synthesisCLM_iff_normal_eq φ h cStar).mpr hstar
  have hpyth := ContinuousLinearMap.norm_apply_sub_sq_eq_add_of_isLeastSquaresSol hsol
    (WithLp.toLp 2 c)
  have hdiff : (synthesisCLM φ) (WithLp.toLp 2 c - WithLp.toLp 2 cStar) =
      linearComb φ (c - cStar) := by
    rw [← WithLp.toLp_sub, synthesisCLM_toLp]
  rw [hilbertLSLoss_apply, hilbertLSLoss_apply, norm_sub_rev h (linearComb φ c),
    norm_sub_rev h (linearComb φ cStar), ← synthesisCLM_toLp φ c, ← synthesisCLM_toLp φ cStar,
    hpyth, hdiff, add_sub_cancel_right]

/-- Under linear independence of `φ`, `c` minimizes `hilbertLSLoss φ h` iff `c = gramCoeffs φ h`. -/
theorem isMinOn_hilbertLSLoss_iff_eq_gramCoeffs (φ : Fin p → ℋ)
    (hli : LinearIndependent ℝ φ) (h : ℋ) (c : Fin p → ℝ) :
    IsMinOn (hilbertLSLoss φ h) Set.univ c ↔ c = gramCoeffs φ h := by
  rw [isMinOn_hilbertLSLoss_iff_normal_eq]
  have hG : (gramMatrix φ).PosDef := (posDef_gramMatrix_iff_linearIndependent φ).mpr hli
  constructor
  · intro hc
    exact hG.mulVec_injective (hc.trans (gramMatrix_mulVec_gramCoeffs_of_posDef φ hG h).symm)
  · rintro rfl
    exact gramMatrix_mulVec_gramCoeffs_of_posDef φ hG h

/-- Existence and uniqueness of the global minimizer of `hilbertLSLoss φ h` under linear
independence of `φ`. -/
theorem existsUnique_isMinOn_hilbertLSLoss (φ : Fin p → ℋ)
    (hli : LinearIndependent ℝ φ) (h : ℋ) :
    ∃! c : Fin p → ℝ, IsMinOn (hilbertLSLoss φ h) Set.univ c := by
  refine ⟨gramCoeffs φ h, (isMinOn_hilbertLSLoss_iff_eq_gramCoeffs φ hli h _).mpr rfl,
    fun c hc ↦ (isMinOn_hilbertLSLoss_iff_eq_gramCoeffs φ hli h c).mp hc⟩

/-- **Minimum-norm least-squares solution without linear independence (finite-dimensional `ℋ`)**:
the Moore--Penrose pseudoinverse `(synthesisCLM φ).toLinearMap.moorePenroseInverse h` gives a global
minimizer of `hilbertLSLoss φ h` with minimal Euclidean `ℓ²`-norm among all minimizers. -/
theorem isMinOn_hilbertLSLoss_moorePenroseInverse [FiniteDimensional ℝ ℋ]
    (φ : Fin p → ℋ) (h : ℋ) :
    IsMinOn (hilbertLSLoss φ h) Set.univ
        (((synthesisCLM φ).toLinearMap.moorePenroseInverse h).ofLp) ∧
      ∀ c : Fin p → ℝ, IsMinOn (hilbertLSLoss φ h) Set.univ c →
        ∑ j : Fin p, (((synthesisCLM φ).toLinearMap.moorePenroseInverse h).ofLp j) ^ 2 ≤
          ∑ j : Fin p, (c j) ^ 2 := by
  set cMP : EuclideanSpace ℝ (Fin p) := (synthesisCLM φ).toLinearMap.moorePenroseInverse h
  have hMP_sol : ContinuousLinearMap.IsLeastSquaresSol (synthesisCLM φ) h cMP :=
    ContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse (synthesisCLM φ) h
  refine ⟨(isMinOn_hilbertLSLoss_iff_isLeastSquaresSol φ h cMP.ofLp).mpr hMP_sol, fun c hc ↦ ?_⟩
  have hsol : ContinuousLinearMap.IsLeastSquaresSol (synthesisCLM φ) h (WithLp.toLp 2 c) :=
    (isMinOn_hilbertLSLoss_iff_isLeastSquaresSol φ h c).mp hc
  have hnorm : ‖cMP‖ ≤ ‖WithLp.toLp 2 c‖ :=
    ContinuousLinearMap.norm_moorePenroseInverse_le_of_isLeastSquaresSol hsol
  have hsq : ‖cMP‖ ^ 2 ≤ ‖WithLp.toLp 2 c‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
  simpa only [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp] using hsq

/-- **Minimum-norm least-squares solution without linear independence (general `ℋ`)**:
for any basis `φ : Fin p → ℋ` in an arbitrary real inner product space `ℋ`, there exists a unique
global minimizer of `hilbertLSLoss φ h` of minimal `ℓ²`-norm. -/
theorem existsUnique_minNorm_isMinOn_hilbertLSLoss (φ : Fin p → ℋ) (h : ℋ) :
    ∃! cStar : Fin p → ℝ,
      IsMinOn (hilbertLSLoss φ h) Set.univ cStar ∧
        ∀ c : Fin p → ℝ, IsMinOn (hilbertLSLoss φ h) Set.univ c →
          ∑ j : Fin p, (cStar j) ^ 2 ≤ ∑ j : Fin p, (c j) ^ 2 := by
  set S : Submodule ℝ ℋ := Submodule.span ℝ (Set.range φ)
  have hfin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  have hcomp : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let hS : S := S.orthogonalProjectionOnto h
  let L0 : EuclideanSpace ℝ (Fin p) →L[ℝ] S :=
    (synthesisCLM φ).codRestrict S fun c ↦ by
      rw [synthesisCLM_apply, linearComb_apply]
      exact Submodule.sum_mem S fun j _ ↦
        Submodule.smul_mem S _ (Submodule.subset_span ⟨j, rfl⟩)
  have hsplit : ∀ c : Fin p → ℝ,
      hilbertLSLoss φ h c = ‖h - (hS : ℋ)‖ ^ 2 + ‖L0 (WithLp.toLp 2 c) - hS‖ ^ 2 := by
    intro c
    have hc_mem : linearComb φ c ∈ S := by
      rw [linearComb_apply]
      exact Submodule.sum_mem S fun j _ ↦
        Submodule.smul_mem S _ (Submodule.subset_span ⟨j, rfl⟩)
    have horth : ⟪h - (hS : ℋ), (hS : ℋ) - linearComb φ c⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero h _ (S.sub_mem hS.property hc_mem)
    have hdecomp : h - linearComb φ c = (h - (hS : ℋ)) + ((hS : ℋ) - linearComb φ c) := by abel
    have hnorm_sub : ‖(hS : ℋ) - linearComb φ c‖ = ‖L0 (WithLp.toLp 2 c) - hS‖ := by
      rw [norm_sub_rev (hS : ℋ)]
      rfl
    rw [hilbertLSLoss_apply, hdecomp, norm_add_sq_real, horth, mul_zero, add_zero, hnorm_sub]
  have hmin_iff : ∀ c : Fin p → ℝ,
      IsMinOn (hilbertLSLoss φ h) Set.univ c ↔
        ContinuousLinearMap.IsLeastSquaresSol L0 hS (WithLp.toLp 2 c) := by
    intro c
    rw [isMinOn_univ_iff, ContinuousLinearMap.isLeastSquaresSol_iff_sq]
    constructor
    · intro hc x
      have hcx := hc x.ofLp
      rw [hsplit c, hsplit x.ofLp] at hcx
      simpa using hcx
    · intro hx c'
      rw [hsplit c, hsplit c']
      exact add_le_add_right (hx (WithLp.toLp 2 c')) _
  obtain ⟨xStar, ⟨hxStar_sol, hxStar_min⟩, hxStar_uniq⟩ :=
    ContinuousLinearMap.existsUnique_minNorm_isLeastSquaresSol L0 hS
  refine ⟨xStar.ofLp, ⟨(hmin_iff xStar.ofLp).mpr hxStar_sol, fun c hc ↦ ?_⟩, ?_⟩
  · have hnorm : ‖xStar‖ ≤ ‖WithLp.toLp 2 c‖ :=
      hxStar_min (WithLp.toLp 2 c) ((hmin_iff c).mp hc)
    have hsq : ‖xStar‖ ^ 2 ≤ ‖WithLp.toLp 2 c‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
    simpa only [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp] using hsq
  · intro c ⟨hc_sol, hc_min⟩
    have huniq : WithLp.toLp 2 c = xStar := by
      refine hxStar_uniq (WithLp.toLp 2 c) ⟨(hmin_iff c).mp hc_sol, fun x hx ↦ ?_⟩
      have hsq : ∑ j : Fin p, (c j) ^ 2 ≤ ∑ j : Fin p, (x.ofLp j) ^ 2 :=
        hc_min x.ofLp ((hmin_iff x.ofLp).mpr hx)
      have hsq' : ‖WithLp.toLp 2 c‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        simpa only [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp] using hsq
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq'
    simpa using congrArg WithLp.ofLp huniq

end HilbertLeastSquares

/-! ### Tikhonov Regularization -/

section TikhonovRegularization

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] {p : ℕ}

/-- Tikhonov-regularized least-squares objective
`‖h - linearComb φ c‖ ^ 2 + lam * ∑ j : Fin p, (c j) ^ 2`. -/
noncomputable def tikhonovLSLoss (φ : Fin p → ℋ) (h : ℋ) (lam : ℝ) (c : Fin p → ℝ) : ℝ :=
  ‖h - linearComb φ c‖ ^ 2 + lam * ∑ j : Fin p, (c j) ^ 2

/-- Definitional expansion of `FunctionEncoder.tikhonovLSLoss`. -/
lemma tikhonovLSLoss_def (φ : Fin p → ℋ) (h : ℋ) (lam : ℝ) :
    tikhonovLSLoss φ h lam = fun c ↦ ‖h - linearComb φ c‖ ^ 2 + lam * ∑ j : Fin p, (c j) ^ 2 :=
  rfl

/-- Pointwise evaluation of `FunctionEncoder.tikhonovLSLoss`. -/
@[simp, grind =]
lemma tikhonovLSLoss_apply (φ : Fin p → ℋ) (h : ℋ) (lam : ℝ) (c : Fin p → ℝ) :
    tikhonovLSLoss φ h lam c = ‖h - linearComb φ c‖ ^ 2 + lam * ∑ j : Fin p, (c j) ^ 2 :=
  rfl

/-- Relates `tikhonovLSLoss` to `ContinuousLinearMap.tikhonovFunctional` of `synthesisCLM φ`
with zero prior. -/
theorem tikhonovLSLoss_eq_tikhonovFunctional (φ : Fin p → ℋ) (h : ℋ) (lam : ℝ) (c : Fin p → ℝ) :
    tikhonovLSLoss φ h lam c =
      (synthesisCLM φ).tikhonovFunctional h 0 lam (WithLp.toLp 2 c) := by
  rw [ContinuousLinearMap.tikhonovFunctional_def, sub_zero, EuclideanSpace.real_norm_sq_eq,
    synthesisCLM_toLp, norm_sub_rev (linearComb φ c) h]
  rfl

/-- Tikhonov-regularized Gram matrix `gramMatrix φ + lam • 1`. -/
noncomputable def tikhonovGramMatrix (φ : Fin p → ℋ) (lam : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  gramMatrix φ + lam • 1

/-- Definitional expansion of `FunctionEncoder.tikhonovGramMatrix`. -/
lemma tikhonovGramMatrix_def (φ : Fin p → ℋ) (lam : ℝ) :
    tikhonovGramMatrix φ lam = gramMatrix φ + lam • 1 := rfl

/-- Entry formula for `FunctionEncoder.tikhonovGramMatrix`. -/
@[simp, grind =]
lemma tikhonovGramMatrix_apply (φ : Fin p → ℋ) (lam : ℝ) (i j : Fin p) :
    tikhonovGramMatrix φ lam i j = gramMatrix φ i j + lam * (1 : Matrix (Fin p) (Fin p) ℝ) i j :=
  rfl

/-- For every `0 < lam`, `tikhonovGramMatrix φ lam` is positive definite without requiring linear
independence of `φ`. -/
theorem posDef_tikhonovGramMatrix (φ : Fin p → ℋ) {lam : ℝ} (hlam : 0 < lam) :
    (tikhonovGramMatrix φ lam).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_gramMatrix φ) (Matrix.PosDef.one.smul hlam)

/-- Closed-form Tikhonov-regularized least-squares coefficients
`(tikhonovGramMatrix φ lam)⁻¹ *ᵥ rhsVector φ h`. -/
noncomputable def tikhonovGramCoeffs (φ : Fin p → ℋ) (lam : ℝ) (h : ℋ) : Fin p → ℝ :=
  (tikhonovGramMatrix φ lam)⁻¹ *ᵥ rhsVector φ h

/-- Definitional expansion of `FunctionEncoder.tikhonovGramCoeffs`. -/
lemma tikhonovGramCoeffs_def (φ : Fin p → ℋ) (lam : ℝ) (h : ℋ) :
    tikhonovGramCoeffs φ lam h = (tikhonovGramMatrix φ lam)⁻¹ *ᵥ rhsVector φ h := rfl

/-- For `0 < lam`, `tikhonovGramCoeffs φ lam h` solves the regularized normal equations. -/
theorem tikhonovGramMatrix_mulVec_tikhonovGramCoeffs (φ : Fin p → ℋ) {lam : ℝ} (hlam : 0 < lam)
    (h : ℋ) :
    tikhonovGramMatrix φ lam *ᵥ tikhonovGramCoeffs φ lam h = rhsVector φ h := by
  have hPD := posDef_tikhonovGramMatrix φ hlam
  rw [tikhonovGramCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit), Matrix.one_mulVec]

/-- The Hilbert-space `ContinuousLinearMap.tikhonovMinimizer` of `synthesisCLM φ` equals
`WithLp.toLp 2 (tikhonovGramCoeffs φ lam h)`. -/
theorem tikhonovMinimizer_synthesisCLM_eq (φ : Fin p → ℋ) {lam : ℝ} (hlam : 0 < lam) (h : ℋ) :
    (synthesisCLM φ).tikhonovMinimizer hlam h 0 =
      WithLp.toLp 2 (tikhonovGramCoeffs φ lam h) := by
  symm
  refine (synthesisCLM φ).eq_tikhonovMinimizer_of_variational hlam fun v ↦ ?_
  have hnorm := congrFun (tikhonovGramMatrix_mulVec_tikhonovGramCoeffs φ hlam h)
  rw [synthesisCLM_toLp, synthesisCLM_apply, linearComb_apply (φ := φ) (c := v.ofLp),
    inner_sum, sub_zero, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial]
  change (∑ j : Fin p, ⟪linearComb φ (tikhonovGramCoeffs φ lam h) - h, v.ofLp j • φ j⟫_ℝ) +
      lam * ∑ j : Fin p, v.ofLp j * tikhonovGramCoeffs φ lam h j = 0
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_smul_right, inner_sub_left]
  have hj := hnorm j
  rw [tikhonovGramMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← rhsVector_linearComb, rhsVector_apply,
    rhsVector_apply] at hj
  have hsub : ⟪linearComb φ (tikhonovGramCoeffs φ lam h), φ j⟫_ℝ - ⟪h, φ j⟫_ℝ +
      lam * tikhonovGramCoeffs φ lam h j = 0 := by
    linarith
  calc v.ofLp j * (⟪linearComb φ (tikhonovGramCoeffs φ lam h), φ j⟫_ℝ - ⟪h, φ j⟫_ℝ) +
        lam * (v.ofLp j * tikhonovGramCoeffs φ lam h j)
      = v.ofLp j * (⟪linearComb φ (tikhonovGramCoeffs φ lam h), φ j⟫_ℝ - ⟪h, φ j⟫_ℝ +
          lam * tikhonovGramCoeffs φ lam h j) := by ring
    _ = 0 := by rw [hsub, mul_zero]

/-- **Exact quadratic excess identity for Tikhonov regularization**. -/
theorem tikhonovLSLoss_sub_eq (φ : Fin p → ℋ) {lam : ℝ} (hlam : 0 < lam) (h : ℋ)
    (c : Fin p → ℝ) :
    tikhonovLSLoss φ h lam c - tikhonovLSLoss φ h lam (tikhonovGramCoeffs φ lam h) =
      ‖linearComb φ (c - tikhonovGramCoeffs φ lam h)‖ ^ 2 +
        lam * ∑ j : Fin p, (c j - tikhonovGramCoeffs φ lam h j) ^ 2 := by
  have hex := (synthesisCLM φ).tikhonovFunctional_sub_tikhonovMinimizer hlam h 0 (WithLp.toLp 2 c)
  rw [tikhonovMinimizer_synthesisCLM_eq φ hlam h, ← tikhonovLSLoss_eq_tikhonovFunctional,
    ← tikhonovLSLoss_eq_tikhonovFunctional, ← WithLp.toLp_sub, synthesisCLM_toLp,
    EuclideanSpace.real_norm_sq_eq] at hex
  simpa using hex

/-- For `0 < lam`, `c` minimizes `tikhonovLSLoss φ h lam` iff `c = tikhonovGramCoeffs φ lam h`. -/
theorem isMinOn_tikhonovLSLoss_iff_eq_tikhonovGramCoeffs (φ : Fin p → ℋ)
    {lam : ℝ} (hlam : 0 < lam) (h : ℋ) (c : Fin p → ℝ) :
    IsMinOn (tikhonovLSLoss φ h lam) Set.univ c ↔ c = tikhonovGramCoeffs φ lam h := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hc
    by_contra hne
    have hlt := (synthesisCLM φ).tikhonovFunctional_lt_of_ne_tikhonovMinimizer hlam h 0
      (u := WithLp.toLp 2 c) (by
        rw [tikhonovMinimizer_synthesisCLM_eq φ hlam h]
        intro heq
        exact hne (by simpa using congrArg WithLp.ofLp heq))
    rw [tikhonovMinimizer_synthesisCLM_eq φ hlam h, ← tikhonovLSLoss_eq_tikhonovFunctional,
      ← tikhonovLSLoss_eq_tikhonovFunctional] at hlt
    exact not_lt_of_ge (hc (tikhonovGramCoeffs φ lam h)) hlt
  · rintro rfl c'
    have hle := (synthesisCLM φ).tikhonovFunctional_tikhonovMinimizer_le hlam h 0 (WithLp.toLp 2 c')
    rwa [tikhonovMinimizer_synthesisCLM_eq φ hlam h, ← tikhonovLSLoss_eq_tikhonovFunctional,
      ← tikhonovLSLoss_eq_tikhonovFunctional] at hle

/-- Existence and uniqueness of the global minimizer of `tikhonovLSLoss φ h lam` for every
`0 < lam`, without requiring linear independence of `φ`. -/
theorem existsUnique_isMinOn_tikhonovLSLoss (φ : Fin p → ℋ) {lam : ℝ} (hlam : 0 < lam) (h : ℋ) :
    ∃! c : Fin p → ℝ, IsMinOn (tikhonovLSLoss φ h lam) Set.univ c := by
  refine ⟨tikhonovGramCoeffs φ lam h,
    (isMinOn_tikhonovLSLoss_iff_eq_tikhonovGramCoeffs φ hlam h _).mpr rfl,
    fun c hc ↦ (isMinOn_tikhonovLSLoss_iff_eq_tikhonovGramCoeffs φ hlam h c).mp hc⟩

/-- **Zero-regularization limit**: when `φ` is linearly independent, `tikhonovGramCoeffs φ lam h`
converges to `gramCoeffs φ h` as `lam → 0⁺`. -/
theorem tendsto_tikhonovGramCoeffs_nhdsWithin_zero (φ : Fin p → ℋ)
    (hli : LinearIndependent ℝ φ) (h : ℋ) :
    Tendsto (fun lam : ℝ ↦ tikhonovGramCoeffs φ lam h) (𝓝[>] (0 : ℝ)) (𝓝 (gramCoeffs φ h)) := by
  let hProj : ℋ := linearComb φ (gramCoeffs φ h)
  have hrhs_eq : rhsVector φ hProj = rhsVector φ h := by
    change rhsVector φ (linearComb φ (gramCoeffs φ h)) = rhsVector φ h
    rw [rhsVector_linearComb, gramMatrix_mulVec_gramCoeffs_of_linearIndependent φ hli h]
  have hcoeffs_eq : ∀ lam : ℝ, tikhonovGramCoeffs φ lam h = tikhonovGramCoeffs φ lam hProj := by
    intro lam
    rw [tikhonovGramCoeffs_def, tikhonovGramCoeffs_def, hrhs_eq]
  have hbounded : ∃ c > (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin p), c * ‖w‖ ≤ ‖synthesisCLM φ w‖ := by
    cases p with
    | zero =>
      refine ⟨1, zero_lt_one, fun w ↦ ?_⟩
      have hw0 : w = 0 := Subsingleton.elim w 0
      simp [hw0]
    | succ p' =>
      have hG : (gramMatrix φ).PosDef := (posDef_gramMatrix_iff_linearIndependent φ).mpr hli
      have hμ : 0 < hG.isHermitian.minEigenvalue := hG.minEigenvalue_pos
      refine ⟨Real.sqrt hG.isHermitian.minEigenvalue, Real.sqrt_pos.mpr hμ, fun w ↦ ?_⟩
      have hquad := hG.isHermitian.minEigenvalue_mul_dotProduct_le w.ofLp
      have hnorm_w : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [dotProduct, sq]
      have hnorm_L : w.ofLp ⬝ᵥ gramMatrix φ *ᵥ w.ofLp = ‖synthesisCLM φ w‖ ^ 2 := by
        rw [dotProduct_gramMatrix_mulVec, real_inner_self_eq_norm_sq, synthesisCLM_apply]
      rw [hnorm_w, hnorm_L] at hquad
      have hsq : (Real.sqrt hG.isHermitian.minEigenvalue * ‖w‖) ^ 2 ≤ ‖synthesisCLM φ w‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hμ.le]
        exact hquad
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  obtain ⟨c, hc, hbound⟩ := hbounded
  have htend_euclid := (synthesisCLM φ).tendsto_tikhonovMinimizer_of_bounded_below hc hbound
    (y := hProj) (uStar := WithLp.toLp 2 (gramCoeffs φ h)) (synthesisCLM_toLp φ _) 0
  have htend_ofLp : Tendsto
      (fun lam : ℝ ↦ (if hlam : 0 < lam then
        (synthesisCLM φ).tikhonovMinimizer hlam hProj 0 else WithLp.toLp 2 (gramCoeffs φ h)).ofLp)
      (𝓝[>] (0 : ℝ)) (𝓝 (gramCoeffs φ h)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).continuousAt.tendsto.comp htend_euclid
  refine htend_ofLp.congr' ?_
  refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun lam (hlam : 0 < lam) ↦ ?_)
  dsimp only
  rw [dite_eq_left hlam, tikhonovMinimizer_synthesisCLM_eq φ hlam hProj, WithLp.ofLp_toLp,
    ← hcoeffs_eq lam]

end TikhonovRegularization

/-! ### Empirical Least-Squares Loss, Sample Gram Matrix & Control Specialization -/

section EmpiricalLeastSquares

variable {Z : Type*} {p m M : ℕ}

/-- Feature matrix `Φ(z) ∈ ℝ^{m × p}` whose `j`-th column is `(φ j z).ofLp`. -/
def featureMatrix (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Z) :
    Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun k j ↦ (φ j z).ofLp k

/-- Definitional expansion of `FunctionEncoder.featureMatrix`. -/
lemma featureMatrix_def (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Z) :
    featureMatrix φ z = Matrix.of fun k j ↦ (φ j z).ofLp k := rfl

/-- Entry formula `featureMatrix φ z k j = (φ j z).ofLp k`. -/
@[simp, grind =]
lemma featureMatrix_apply (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Z)
    (k : Fin m) (j : Fin p) :
    featureMatrix φ z k j = (φ j z).ofLp k := rfl

/-- Sample-average empirical Gram matrix
`(M : ℝ)⁻¹ • (∑ i : Fin M, ⟪φ j (z i), φ k (z i)⟫_ℝ)_{j, k}`. -/
noncomputable def empiricalGram (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z) :
    Matrix (Fin p) (Fin p) ℝ :=
  (M : ℝ)⁻¹ • Matrix.of fun j k ↦ ∑ i : Fin M, ⟪φ j (z i), φ k (z i)⟫_ℝ

/-- Definitional expansion of `FunctionEncoder.empiricalGram`. -/
lemma empiricalGram_def (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z) :
    empiricalGram φ z =
      (M : ℝ)⁻¹ • Matrix.of fun j k ↦ ∑ i : Fin M, ⟪φ j (z i), φ k (z i)⟫_ℝ := rfl

/-- Entry formula for `FunctionEncoder.empiricalGram`. -/
@[simp, grind =]
lemma empiricalGram_apply (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (j k : Fin p) :
    empiricalGram φ z j k = (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪φ j (z i), φ k (z i)⟫_ℝ := rfl

/-- Sample-average right-hand side vector `((M : ℝ)⁻¹ * ∑ i, ⟪φ j (z i), u i⟫_ℝ)_j`. -/
noncomputable def empiricalRHS (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) : Fin p → ℝ :=
  fun j ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪φ j (z i), u i⟫_ℝ

/-- Definitional expansion of `FunctionEncoder.empiricalRHS`. -/
lemma empiricalRHS_def (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    empiricalRHS φ z u = fun j ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪φ j (z i), u i⟫_ℝ := rfl

/-- Coordinate evaluation of `FunctionEncoder.empiricalRHS`. -/
@[simp, grind =]
lemma empiricalRHS_apply (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) (j : Fin p) :
    empiricalRHS φ z u j = (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪φ j (z i), u i⟫_ℝ := rfl

/-- Empirical mean-squared least-squares loss
`(M : ℝ)⁻¹ * ∑ i : Fin M, ‖u i - ∑ j : Fin p, c j • φ j (z i)‖ ^ 2`. -/
noncomputable def empiricalLSLoss (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) (c : Fin p → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, ‖u i - ∑ j : Fin p, c j • φ j (z i)‖ ^ 2

/-- Definitional expansion of `FunctionEncoder.empiricalLSLoss`. -/
lemma empiricalLSLoss_def (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    empiricalLSLoss φ z u =
      fun c ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, ‖u i - ∑ j : Fin p, c j • φ j (z i)‖ ^ 2 := rfl

/-- Pointwise evaluation of `FunctionEncoder.empiricalLSLoss`. -/
@[simp, grind =]
lemma empiricalLSLoss_apply (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) (c : Fin p → ℝ) :
    empiricalLSLoss φ z u c =
      (M : ℝ)⁻¹ * ∑ i : Fin M, ‖u i - ∑ j : Fin p, c j • φ j (z i)‖ ^ 2 := rfl

/-- Expresses `empiricalGram φ z` as the sample average `(M : ℝ)⁻¹ • ∑ i, Φ(z i)ᵀ * Φ(z i)`. -/
theorem empiricalGram_eq_average_transpose_mul
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z) :
    empiricalGram φ z =
      (M : ℝ)⁻¹ • ∑ i : Fin M, (featureMatrix φ (z i))ᵀ * featureMatrix φ (z i) := by
  ext j k
  rw [empiricalGram_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 1
  simp_rw [Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  simp [mul_comm]

/-- Expresses `empiricalRHS φ z u` as `(M : ℝ)⁻¹ • ∑ i, Φ(z i)ᵀ *ᵥ u i`. -/
theorem empiricalRHS_eq_average_transpose_mulVec
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    empiricalRHS φ z u =
      (M : ℝ)⁻¹ • ∑ i : Fin M, (featureMatrix φ (z i))ᵀ *ᵥ (u i).ofLp := by
  ext j
  rw [empiricalRHS_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The empirical Gram matrix `empiricalGram φ z` is positive semidefinite. -/
theorem posSemidef_empiricalGram (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z) :
    (empiricalGram φ z).PosSemidef := by
  rw [empiricalGram_eq_average_transpose_mul]
  refine (Matrix.posSemidef_sum _ fun i _ ↦ ?_).smul (by positivity)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (featureMatrix φ (z i))

section EmpiricalBridge

private def empBasis (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z) :
    Fin p → PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin m)) :=
  fun j ↦ WithLp.toLp 2 (fun i ↦ φ j (z i))

private lemma empBasis_linearComb_ofLp (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (z : Fin M → Z) (c : Fin p → ℝ) (i : Fin M) :
    (linearComb (empBasis φ z) c).ofLp i = ∑ j : Fin p, c j • φ j (z i) := by
  rw [linearComb_apply]
  change ((WithLp.linearEquiv 2 ℝ (Fin M → EuclideanSpace ℝ (Fin m)))
    (∑ j : Fin p, c j • empBasis φ z j)) i = _
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]
  rfl

private lemma gramMatrix_empBasis (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z) :
    empiricalGram φ z = (M : ℝ)⁻¹ • gramMatrix (empBasis φ z) := by
  ext j k
  rw [empiricalGram_apply, Matrix.smul_apply, smul_eq_mul, gramMatrix_apply, PiLp.inner_apply]
  rfl

private lemma rhsVector_empBasis (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    empiricalRHS φ z u = (M : ℝ)⁻¹ • rhsVector (empBasis φ z) (WithLp.toLp 2 u) := by
  ext j
  rw [empiricalRHS_apply, Pi.smul_apply, smul_eq_mul, rhsVector_apply, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (real_inner_comm (φ j (z i)) (u i)).symm

private lemma empiricalLSLoss_eq_hilbertLSLoss (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (z : Fin M → Z) (u : Fin M → EuclideanSpace ℝ (Fin m)) (c : Fin p → ℝ) :
    empiricalLSLoss φ z u c =
      (M : ℝ)⁻¹ * hilbertLSLoss (empBasis φ z) (WithLp.toLp 2 u) c := by
  rw [empiricalLSLoss_apply, hilbertLSLoss_apply, PiLp.norm_sq_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.sub_apply, WithLp.ofLp_toLp, empBasis_linearComb_ofLp]

end EmpiricalBridge

/-- For `0 < M`, `c` minimizes `empiricalLSLoss φ z u` iff it satisfies the sample normal equation
`empiricalGram φ z *ᵥ c = empiricalRHS φ z u`. -/
theorem isMinOn_empiricalLSLoss_iff_normal_eq (hM : 0 < M)
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) (c : Fin p → ℝ) :
    IsMinOn (empiricalLSLoss φ z u) Set.univ c ↔
      empiricalGram φ z *ᵥ c = empiricalRHS φ z u := by
  have hMinv : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hM)
  have hmin : IsMinOn (empiricalLSLoss φ z u) Set.univ c ↔
      IsMinOn (hilbertLSLoss (empBasis φ z) (WithLp.toLp 2 u)) Set.univ c := by
    simp only [isMinOn_univ_iff, empiricalLSLoss_eq_hilbertLSLoss]
    exact forall_congr' fun c' ↦ mul_le_mul_iff_right₀ hMinv
  rw [hmin, isMinOn_hilbertLSLoss_iff_normal_eq, gramMatrix_empBasis, rhsVector_empBasis,
    Matrix.smul_mulVec]
  constructor
  · intro hc
    rw [hc]
  · intro hc
    exact smul_right_injective (Fin p → ℝ) hMinv.ne' hc

/-- **Pythagorean excess identity for empirical least squares**: if `0 < M` and
`empiricalGram φ z *ᵥ cStar = empiricalRHS φ z u`, then
`empiricalLSLoss φ z u c - empiricalLSLoss φ z u cStar` equals the mean-squared prediction
difference `(M : ℝ)⁻¹ * ∑ i : Fin M, ‖∑ j : Fin p, (c j - cStar j) • φ j (z i)‖ ^ 2`. -/
theorem empiricalLSLoss_sub_eq_of_normal_eq (hM : 0 < M)
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) {cStar : Fin p → ℝ}
    (hstar : empiricalGram φ z *ᵥ cStar = empiricalRHS φ z u) (c : Fin p → ℝ) :
    empiricalLSLoss φ z u c - empiricalLSLoss φ z u cStar =
      (M : ℝ)⁻¹ * ∑ i : Fin M, ‖∑ j : Fin p, (c j - cStar j) • φ j (z i)‖ ^ 2 := by
  have hMinv : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
  have hstar' : gramMatrix (empBasis φ z) *ᵥ cStar =
      rhsVector (empBasis φ z) (WithLp.toLp 2 u) := by
    rw [gramMatrix_empBasis, rhsVector_empBasis, Matrix.smul_mulVec] at hstar
    exact smul_right_injective (Fin p → ℝ) hMinv hstar
  have hex := hilbertLSLoss_sub_eq_of_normal_eq (empBasis φ z) (WithLp.toLp 2 u) hstar' c
  rw [empiricalLSLoss_eq_hilbertLSLoss, empiricalLSLoss_eq_hilbertLSLoss, ← mul_sub, hex,
    PiLp.norm_sq_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [empBasis_linearComb_ofLp]
  simp only [Pi.sub_apply]

/-- When `0 < M` and `empiricalGram φ z` is positive definite, `c` minimizes `empiricalLSLoss` iff
`c = (empiricalGram φ z)⁻¹ *ᵥ empiricalRHS φ z u`. -/
theorem isMinOn_empiricalLSLoss_iff_eq_inv_mulVec (hM : 0 < M)
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (hPD : (empiricalGram φ z).PosDef)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) (c : Fin p → ℝ) :
    IsMinOn (empiricalLSLoss φ z u) Set.univ c ↔
      c = (empiricalGram φ z)⁻¹ *ᵥ empiricalRHS φ z u := by
  rw [isMinOn_empiricalLSLoss_iff_normal_eq hM]
  have hsolve : empiricalGram φ z *ᵥ ((empiricalGram φ z)⁻¹ *ᵥ empiricalRHS φ z u) =
      empiricalRHS φ z u := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit),
      Matrix.one_mulVec]
  constructor
  · intro hc
    exact hPD.mulVec_injective (hc.trans hsolve.symm)
  · rintro rfl
    exact hsolve

/-- Existence and uniqueness of the empirical least-squares minimizer when `0 < M` and
`empiricalGram φ z` is positive definite. -/
theorem existsUnique_isMinOn_empiricalLSLoss (hM : 0 < M)
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (hPD : (empiricalGram φ z).PosDef)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    ∃! c : Fin p → ℝ, IsMinOn (empiricalLSLoss φ z u) Set.univ c := by
  refine ⟨(empiricalGram φ z)⁻¹ *ᵥ empiricalRHS φ z u,
    (isMinOn_empiricalLSLoss_iff_eq_inv_mulVec hM φ z hPD u _).mpr rfl,
    fun c hc ↦ (isMinOn_empiricalLSLoss_iff_eq_inv_mulVec hM φ z hPD u c).mp hc⟩

/-- Tikhonov-regularized empirical least-squares loss
`empiricalLSLoss φ z u c + lam * ∑ j : Fin p, (c j) ^ 2`. -/
noncomputable def empiricalTikhonovLSLoss (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (z : Fin M → Z) (u : Fin M → EuclideanSpace ℝ (Fin m)) (lam : ℝ) (c : Fin p → ℝ) : ℝ :=
  empiricalLSLoss φ z u c + lam * ∑ j : Fin p, (c j) ^ 2

/-- Definitional expansion of `FunctionEncoder.empiricalTikhonovLSLoss`. -/
lemma empiricalTikhonovLSLoss_def (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (z : Fin M → Z) (u : Fin M → EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    empiricalTikhonovLSLoss φ z u lam =
      fun c ↦ empiricalLSLoss φ z u c + lam * ∑ j : Fin p, (c j) ^ 2 := rfl

/-- Pointwise evaluation of `FunctionEncoder.empiricalTikhonovLSLoss`. -/
@[simp, grind =]
lemma empiricalTikhonovLSLoss_apply (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (z : Fin M → Z) (u : Fin M → EuclideanSpace ℝ (Fin m)) (lam : ℝ) (c : Fin p → ℝ) :
    empiricalTikhonovLSLoss φ z u lam c =
      empiricalLSLoss φ z u c + lam * ∑ j : Fin p, (c j) ^ 2 := rfl

/-- Closed-form Tikhonov-regularized empirical least-squares coefficients
`(empiricalGram φ z + lam • 1)⁻¹ *ᵥ empiricalRHS φ z u`. -/
noncomputable def empiricalTikhonovCoeffs (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (z : Fin M → Z) (lam : ℝ) (u : Fin M → EuclideanSpace ℝ (Fin m)) : Fin p → ℝ :=
  (empiricalGram φ z + lam • 1)⁻¹ *ᵥ empiricalRHS φ z u

/-- Definitional expansion of `FunctionEncoder.empiricalTikhonovCoeffs`. -/
lemma empiricalTikhonovCoeffs_def (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (z : Fin M → Z) (lam : ℝ) (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    empiricalTikhonovCoeffs φ z lam u =
      (empiricalGram φ z + lam • 1)⁻¹ *ᵥ empiricalRHS φ z u := rfl

/-- For every `0 < lam`, `empiricalGram φ z + lam • 1` is positive definite. -/
theorem posDef_empiricalTikhonovGram (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (z : Fin M → Z) {lam : ℝ} (hlam : 0 < lam) :
    (empiricalGram φ z + lam • 1).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_empiricalGram φ z) (Matrix.PosDef.one.smul hlam)

/-- For `0 < lam` and `0 < M`, `c` minimizes `empiricalTikhonovLSLoss φ z u lam` iff
`c = empiricalTikhonovCoeffs φ z lam u`. -/
theorem isMinOn_empiricalTikhonovLSLoss_iff_eq_empiricalTikhonovCoeffs
    {lam : ℝ} (hlam : 0 < lam) (hM : 0 < M)
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) (c : Fin p → ℝ) :
    IsMinOn (empiricalTikhonovLSLoss φ z u lam) Set.univ c ↔
      c = empiricalTikhonovCoeffs φ z lam u := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMinv : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr hMpos
  have hlam' : 0 < (M : ℝ) * lam := mul_pos hMpos hlam
  have hloss : ∀ c' : Fin p → ℝ, empiricalTikhonovLSLoss φ z u lam c' =
      (M : ℝ)⁻¹ * tikhonovLSLoss (empBasis φ z) (WithLp.toLp 2 u) ((M : ℝ) * lam) c' := by
    intro c'
    rw [empiricalTikhonovLSLoss_apply, empiricalLSLoss_eq_hilbertLSLoss, hilbertLSLoss_apply,
      tikhonovLSLoss_apply, mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]
  have hgram : empiricalGram φ z + lam • (1 : Matrix (Fin p) (Fin p) ℝ) =
      (M : ℝ)⁻¹ • tikhonovGramMatrix (empBasis φ z) ((M : ℝ) * lam) := by
    rw [gramMatrix_empBasis, tikhonovGramMatrix_def, smul_add, smul_smul, ← mul_assoc,
      inv_mul_cancel₀ hMpos.ne', one_mul]
  have hPD_emp := posDef_empiricalTikhonovGram φ z hlam
  have hPD_hilb := posDef_tikhonovGramMatrix (empBasis φ z) hlam'
  have hcoeffs : empiricalTikhonovCoeffs φ z lam u =
      tikhonovGramCoeffs (empBasis φ z) ((M : ℝ) * lam) (WithLp.toLp 2 u) := by
    refine hPD_emp.mulVec_injective ?_
    rw [empiricalTikhonovCoeffs_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPD_emp.isUnit),
      Matrix.one_mulVec, hgram, Matrix.smul_mulVec,
      tikhonovGramMatrix_mulVec_tikhonovGramCoeffs (empBasis φ z) hlam', ← rhsVector_empBasis]
  have hmin : IsMinOn (empiricalTikhonovLSLoss φ z u lam) Set.univ c ↔
      IsMinOn (tikhonovLSLoss (empBasis φ z) (WithLp.toLp 2 u) ((M : ℝ) * lam)) Set.univ c := by
    simp only [isMinOn_univ_iff, hloss]
    exact forall_congr' fun c' ↦ mul_le_mul_iff_right₀ hMinv
  rw [hmin, isMinOn_tikhonovLSLoss_iff_eq_tikhonovGramCoeffs (empBasis φ z) hlam', hcoeffs]

/-- Existence and uniqueness of the Tikhonov-regularized empirical least-squares minimizer for
`0 < lam` and `0 < M`. -/
theorem existsUnique_isMinOn_empiricalTikhonovLSLoss {lam : ℝ} (hlam : 0 < lam) (hM : 0 < M)
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (z : Fin M → Z)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    ∃! c : Fin p → ℝ, IsMinOn (empiricalTikhonovLSLoss φ z u lam) Set.univ c := by
  refine ⟨empiricalTikhonovCoeffs φ z lam u,
    (isMinOn_empiricalTikhonovLSLoss_iff_eq_empiricalTikhonovCoeffs hlam hM φ z u _).mpr rfl,
    fun c hc ↦ (isMinOn_empiricalTikhonovLSLoss_iff_eq_empiricalTikhonovCoeffs hlam hM φ z u c).mp
      hc⟩

section ControlEmpiricalLoss

variable {n : ℕ}

/-- Empirical least-squares loss `C(c, 𝒟)` for feedback control policies evaluated at state-time
samples `(x i, t i)` via `OptimalControl.packStateTime`. -/
noncomputable def empiricalControlLSLoss
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) (c : Fin p → ℝ) : ℝ :=
  empiricalLSLoss φ (fun i ↦ OptimalControl.packStateTime (x i) (t i)) u c

/-- Definitional expansion of `FunctionEncoder.empiricalControlLSLoss`. -/
lemma empiricalControlLSLoss_def
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    empiricalControlLSLoss φ x t u =
      empiricalLSLoss φ (fun i ↦ OptimalControl.packStateTime (x i) (t i)) u := rfl

/-- Pointwise evaluation of `FunctionEncoder.empiricalControlLSLoss`. -/
@[simp, grind =]
lemma empiricalControlLSLoss_apply
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) (c : Fin p → ℝ) :
    empiricalControlLSLoss φ x t u c =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖u i - ∑ j : Fin p, c j • φ j (OptimalControl.packStateTime (x i) (t i))‖ ^ 2 := rfl

/-- Expresses `empiricalControlLSLoss` directly in terms of `controlFE`. -/
theorem empiricalControlLSLoss_eq_controlFE
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) (c : Fin p → ℝ) :
    empiricalControlLSLoss φ x t u c =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖u i - controlFE (fun j x' t' ↦ φ j (OptimalControl.packStateTime x' t')) c
          (x i) (t i)‖ ^ 2 := rfl

/-- For `0 < M`, `c` minimizes `empiricalControlLSLoss φ x t u` iff it solves the state-time
sample normal equation. -/
theorem isMinOn_empiricalControlLSLoss_iff_normal_eq (hM : 0 < M)
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) (c : Fin p → ℝ) :
    IsMinOn (empiricalControlLSLoss φ x t u) Set.univ c ↔
      empiricalGram φ (fun i ↦ OptimalControl.packStateTime (x i) (t i)) *ᵥ c =
        empiricalRHS φ (fun i ↦ OptimalControl.packStateTime (x i) (t i)) u :=
  isMinOn_empiricalLSLoss_iff_normal_eq hM φ
    (fun i ↦ OptimalControl.packStateTime (x i) (t i)) u c

/-- Closed-form unique solution characterization for `empiricalControlLSLoss` when `0 < M` and the
state-time empirical Gram matrix is positive definite. -/
theorem isMinOn_empiricalControlLSLoss_iff_eq_inv_mulVec (hM : 0 < M)
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (hPD : (empiricalGram φ (fun i ↦ OptimalControl.packStateTime (x i) (t i))).PosDef)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) (c : Fin p → ℝ) :
    IsMinOn (empiricalControlLSLoss φ x t u) Set.univ c ↔
      c = (empiricalGram φ (fun i ↦ OptimalControl.packStateTime (x i) (t i)))⁻¹ *ᵥ
        empiricalRHS φ (fun i ↦ OptimalControl.packStateTime (x i) (t i)) u :=
  isMinOn_empiricalLSLoss_iff_eq_inv_mulVec hM φ
    (fun i ↦ OptimalControl.packStateTime (x i) (t i)) hPD u c

end ControlEmpiricalLoss

end EmpiricalLeastSquares

/-! ### Concrete Non-Vacuity & Regularization Contrast Witness -/

section Witness

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness showing both (1) exact coefficient recovery and
Gram positive definiteness for an orthonormal basis `{e₀, e₁}`, and (2) Tikhonov regularization
restoring positive definiteness for a linearly dependent basis `{e₀, e₀}` whose unregularized Gram
matrix is singular. -/
theorem exists_gramCoeffs_and_tikhonovGramMatrix_witness :
    ∃ (φIndep φDep : Fin 2 → EuclideanSpace ℝ (Fin 2)) (h : EuclideanSpace ℝ (Fin 2)),
      LinearIndependent ℝ φIndep ∧
      (gramMatrix φIndep).PosDef ∧
      gramCoeffs φIndep h = ![3, -2] ∧
      ¬ LinearIndependent ℝ φDep ∧
      ¬ (gramMatrix φDep).PosDef ∧
      (tikhonovGramMatrix φDep 1).PosDef := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let φIndep : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁]
  let φDep : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₀]
  let h : EuclideanSpace ℝ (Fin 2) := !₂[3, -2]
  have hG_one : gramMatrix φIndep = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [φIndep, e₀, e₁, gramMatrix_apply, PiLp.inner_apply, Fin.sum_univ_two,
          RCLike.inner_apply, conj_trivial, Matrix.one_apply]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hPD : (gramMatrix φIndep).PosDef := by
    rw [hG_one]
    exact Matrix.PosDef.one
  have hli : LinearIndependent ℝ φIndep :=
    (posDef_gramMatrix_iff_linearIndependent φIndep).mp hPD
  have hcoeffs : gramCoeffs φIndep h = ![3, -2] := by
    rw [gramCoeffs_def, hG_one, inv_one, Matrix.one_mulVec]
    ext j
    fin_cases j <;>
      · simp only [φIndep, e₀, e₁, h, rhsVector_apply, PiLp.inner_apply, Fin.sum_univ_two,
          RCLike.inner_apply, conj_trivial]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdep : ¬ LinearIndependent ℝ φDep := by
    rw [Fintype.linearIndependent_iff]
    intro hlin
    have h0 : ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i • φDep i = 0 := by
      rw [Fin.sum_univ_two]
      simp [φDep, e₀]
    have h1 := hlin ![1, -1] h0 0
    norm_num at h1
  have hnotPD : ¬ (gramMatrix φDep).PosDef := by
    rw [posDef_gramMatrix_iff_linearIndependent]
    exact hdep
  exact ⟨φIndep, φDep, h, hli, hPD, hcoeffs, hdep, hnotPD,
    posDef_tikhonovGramMatrix φDep zero_lt_one⟩

end Witness

end FunctionEncoder

end Papers.arxiv_2509_18404
