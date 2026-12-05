module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan DeBoskey, Parham Oveissi, Venkat
   Narayanaswamy, Ankit Goel, "An In-situ Solid Fuel Ramjet Thrust Monitoring and Regulation
   Framework Using Neural Networks and Adaptive Control", arXiv:2506.08157,
   https://arxiv.org/abs/2506.08157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Papers.arxiv_2506_08157.SFRJModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# In-Situ Thrust Estimation Artificial Neural Network (`arXiv:2506.08157`)

Formalization of Section 2.2 (`Thrust Estimation using Artificial Neural Networks`) of DeBoskey,
Oveissi, Narayanaswamy, and Goel, *An In-situ Solid Fuel Ramjet Thrust Monitoring and Regulation
Framework Using Neural Networks and Adaptive Control* (`arXiv:2506.08157`).

## Main declarations

- **TikZ architecture on canonical `NeuralNetwork.ANN`**:
  `thrustInputVec` (`(r_0, P_{t4}, X_{CO}, H)`), `thrustANN`
  (`NeuralNetwork.ANN.singleHiddenLayer` with 4 inputs, 20 hidden neurons, 1 output, and 121
  trainable scalar parameters), `thrustANN_dims`, `thrustANN_paramCount`, `evalThrustANN`
  (using `Real.sigmoid`), and `evalThrustANN_eq`.
- **Smoothness and open-loop compact-domain Cybenko approximation**:
  `contDiff_thrustANN_realize`, `openLoopInputBox`, `isCompact_openLoopInputBox`,
  `exists_thrustANN_approx_compact` (specialized from
  `NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact` on `EuclideanSpace ℝ (Fin 4)` for
  affine-readout networks), and `exists_allLayerSigmoidANN_approx_compact` (universal approximation
  for all-layer sigmoid networks on normalized targets in $[\delta, 1 - \delta] \subset (0, 1)$).
- **Mean-squared error loss (Eq. `(9)`) and sigmoid activation (Eq. `(10)`)**:
  `mseLoss_eq_dataLoss` (bridging Eq. `(9)` directly to `NeuralNetwork.dataLoss`), `mseLoss_nonneg`,
  `mseLoss_eq_zero_iff`, `sigmoid_eq_paper` (Eq. `(10)`), `evalThrustANN_mem_Ioo`, and
  `evalThrustANN_mem_Icc` (normalized `[0, 1]` range under all-layer sigmoid activation).
- **Synthetic dataset generation & Table 3 hyperparameter grid**:
  `gridPointsPerAxis`, `syntheticDatasetSize` (`50 ^ 3 = 125000`), `trainingSampleCount`
  (`100000`), `testingSampleCount` (`25000`), `dataset_split_count`, `sensitivityNodeGrid`,
  `sensitivityBatchGrid`, `sensitivityNodeGrid_strictMono`, `sensitivityBatchGrid_strictMono`,
  `ActivationChoice`, `selectedANNConfig`, and `thrustANN_witness`.

## Source correspondence

From `main_2025_01_29.tex` (Section 2.2):

- Figure `\label{NN_diagram}` (`4-20-1` architecture, Case NNA): `thrustInputVec`,
  `thrustANN`, `thrustANN_inDim`, `thrustANN_outDim`, `thrustANN_dims`, `thrustANN_paramCount`,
  `evalThrustANN`, `evalThrustANN_eq`, `contDiff_thrustANN_realize`.
- Equation `(9)` (`MSE = \frac{1}{n} \sum_{i=1}^n (y_i - \hat{y}_i)^2`):
  `mseLoss_eq_dataLoss`, `mseLoss_nonneg`, `mseLoss_eq_zero_iff`.
- Equation `(10)` ($\sigma(\zeta) = 1 / (1 + e^{-\zeta})$): `sigmoid_eq_paper`,
  `sigmoid_mem_Ioo`, `evalThrustANN_mem_Ioo`, `evalThrustANN_mem_Icc`.
- Universal function approximation (`Section 1` citation & Section 2.2):
  `openLoopInputBox`, `isCompact_openLoopInputBox`, `exists_thrustANN_approx_compact`,
  `exists_allLayerSigmoidANN_approx_compact`.
- Synthetic dataset (`50` points/axis, `125,000` total, `80% / 20%`) and
  Table `\label{sensitivity}`: `dataset_split_count`, `sensitivityNodeGrid`,
  `sensitivityBatchGrid`, `sensitivityNodeGrid_strictMono`, `sensitivityBatchGrid_strictMono`,
  `ActivationChoice`, `selectedANNConfig`, `thrustANN_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_08157

open NeuralNetwork

/-! ### 1. Feedforward 4-20-1 Neural Network Architecture -/

section Architecture

/-- Ordered 4-component sensor input vector `[r_0, P_{t4}, X_{CO}, H]` in `Fin 4 → ℝ` matching
Figure `\label{NN_diagram}` (`main_2025_01_29.tex:228–239`): cowl radius `r0`, total combustor
pressure `pt4`, exhaust carbon monoxide mole fraction `xCO`, and altitude `altitudeKm`. -/
def thrustInputVec (r0 pt4 xCO altitudeKm : ℝ) : Fin 4 → ℝ :=
  ![r0, pt4, xCO, altitudeKm]

lemma thrustInputVec_def (r0 pt4 xCO altitudeKm : ℝ) :
    thrustInputVec r0 pt4 xCO altitudeKm = ![r0, pt4, xCO, altitudeKm] := rfl

@[simp, grind =]
lemma thrustInputVec_zero (r0 pt4 xCO altitudeKm : ℝ) :
    thrustInputVec r0 pt4 xCO altitudeKm 0 = r0 := rfl

@[simp, grind =]
lemma thrustInputVec_one (r0 pt4 xCO altitudeKm : ℝ) :
    thrustInputVec r0 pt4 xCO altitudeKm 1 = pt4 := rfl

@[simp, grind =]
lemma thrustInputVec_two (r0 pt4 xCO altitudeKm : ℝ) :
    thrustInputVec r0 pt4 xCO altitudeKm 2 = xCO := rfl

@[simp, grind =]
lemma thrustInputVec_three (r0 pt4 xCO altitudeKm : ℝ) :
    thrustInputVec r0 pt4 xCO altitudeKm 3 = altitudeKm := rfl

/-- Canonical `4-20-1` single-hidden-layer feedforward neural network built on
`NeuralNetwork.ANN.singleHiddenLayer`, corresponding to Figure `\label{NN_diagram}`. -/
def thrustANN (W₁ : Matrix (Fin 20) (Fin 4) ℝ) (b₁ w₂ : Fin 20 → ℝ) (b₂ : ℝ) : ANN :=
  ANN.singleHiddenLayer W₁ b₁ w₂ b₂

lemma thrustANN_def (W₁ : Matrix (Fin 20) (Fin 4) ℝ) (b₁ w₂ : Fin 20 → ℝ) (b₂ : ℝ) :
    thrustANN W₁ b₁ w₂ b₂ = ANN.singleHiddenLayer W₁ b₁ w₂ b₂ := rfl

@[simp, grind =]
theorem thrustANN_inDim (W₁ : Matrix (Fin 20) (Fin 4) ℝ) (b₁ w₂ : Fin 20 → ℝ) (b₂ : ℝ) :
    (thrustANN W₁ b₁ w₂ b₂).inDim = 4 := rfl

@[simp, grind =]
theorem thrustANN_outDim (W₁ : Matrix (Fin 20) (Fin 4) ℝ) (b₁ w₂ : Fin 20 → ℝ) (b₂ : ℝ) :
    (thrustANN W₁ b₁ w₂ b₂).outDim = 1 := rfl

@[simp, grind =]
theorem thrustANN_dims (W₁ : Matrix (Fin 20) (Fin 4) ℝ) (b₁ w₂ : Fin 20 → ℝ) (b₂ : ℝ) :
    (thrustANN W₁ b₁ w₂ b₂).dims = [4, 20, 1] := rfl

@[simp, grind =]
theorem thrustANN_paramCount (W₁ : Matrix (Fin 20) (Fin 4) ℝ) (b₁ w₂ : Fin 20 → ℝ) (b₂ : ℝ) :
    (thrustANN W₁ b₁ w₂ b₂).paramCount = 121 := by
  rw [thrustANN_def, ANN.paramCount_singleHiddenLayer]

/-- Scalar predicted thrust output $\hat{T}$ evaluated by `thrustANN` using logistic sigmoid
activation on all layers (corresponding to Eq. `(10)` applied on hidden and output nodes). -/
noncomputable def evalThrustANN (W₁ : Matrix (Fin 20) (Fin 4) ℝ) (b₁ w₂ : Fin 20 → ℝ) (b₂ : ℝ)
    (r0 pt4 xCO altitudeKm : ℝ) : ℝ :=
  Real.sigmoid ((thrustANN W₁ b₁ w₂ b₂).realizeAt (m := 4) (n := 1) Real.sigmoid rfl rfl
    (thrustInputVec r0 pt4 xCO altitudeKm) 0)

lemma evalThrustANN_def (W₁ : Matrix (Fin 20) (Fin 4) ℝ) (b₁ w₂ : Fin 20 → ℝ) (b₂ : ℝ)
    (r0 pt4 xCO altitudeKm : ℝ) :
    evalThrustANN W₁ b₁ w₂ b₂ r0 pt4 xCO altitudeKm =
      Real.sigmoid ((thrustANN W₁ b₁ w₂ b₂).realizeAt (m := 4) (n := 1) Real.sigmoid rfl rfl
        (thrustInputVec r0 pt4 xCO altitudeKm) 0) := rfl

/-- Explicit sum-over-20-neurons formula for `evalThrustANN`. -/
theorem evalThrustANN_eq (W₁ : Matrix (Fin 20) (Fin 4) ℝ) (b₁ w₂ : Fin 20 → ℝ) (b₂ : ℝ)
    (r0 pt4 xCO altitudeKm : ℝ) :
    evalThrustANN W₁ b₁ w₂ b₂ r0 pt4 xCO altitudeKm =
      Real.sigmoid (∑ k : Fin 20, w₂ k *
        Real.sigmoid ((W₁.mulVec (thrustInputVec r0 pt4 xCO altitudeKm)) k + b₁ k) + b₂) := by
  change Real.sigmoid ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realize Real.sigmoid
    (thrustInputVec r0 pt4 xCO altitudeKm) 0) = _
  rw [ANN.realize_singleHiddenLayer]

/-- Smoothness (`C^n` for every regularity order `n`) of the `4-20-1` hidden-layer realization on
`Fin 4 → ℝ` under `Real.sigmoid`. -/
theorem contDiff_thrustANN_realize (W₁ : Matrix (Fin 20) (Fin 4) ℝ) (b₁ w₂ : Fin 20 → ℝ)
    (b₂ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k ((thrustANN W₁ b₁ w₂ b₂).realize Real.sigmoid) :=
  ANN.contDiff_realize_sigmoid (thrustANN W₁ b₁ w₂ b₂)

end Architecture

/-! ### 2. Sigmoid Formula, Mean-Squared Error Loss, and Universal Approximation (Eqs. (9)–(10)) -/

section LossAndApproximation

/-- Equivalence between `Mathlib`'s `Real.sigmoid` and the explicit paper formula
$\sigma(\zeta) = \frac{1}{1 + e^{-\zeta}}$ in Eq. `(10)`. -/
theorem sigmoid_eq_paper (ζ : ℝ) : Real.sigmoid ζ = 1 / (1 + Real.exp (-ζ)) := by
  rw [Real.sigmoid_def, one_div]

/-- Normalization guarantee for Eq. `(10)`: every output of `Real.sigmoid` lies strictly in
$(0, 1) \subseteq [0, 1]$. -/
theorem sigmoid_mem_Ioo (ζ : ℝ) : Real.sigmoid ζ ∈ Set.Ioo 0 1 :=
  ⟨Real.sigmoid_pos ζ, Real.sigmoid_lt_one ζ⟩

/-- `evalThrustANN` always outputs normalized predictions strictly inside `(0, 1)`. -/
theorem evalThrustANN_mem_Ioo (W₁ : Matrix (Fin 20) (Fin 4) ℝ) (b₁ w₂ : Fin 20 → ℝ) (b₂ : ℝ)
    (r0 pt4 xCO altitudeKm : ℝ) :
    evalThrustANN W₁ b₁ w₂ b₂ r0 pt4 xCO altitudeKm ∈ Set.Ioo 0 1 :=
  sigmoid_mem_Ioo _

/-- `evalThrustANN` outputs normalized predictions inside `[0, 1]` (`main_2025_01_29.tex:281`). -/
theorem evalThrustANN_mem_Icc (W₁ : Matrix (Fin 20) (Fin 4) ℝ) (b₁ w₂ : Fin 20 → ℝ) (b₂ : ℝ)
    (r0 pt4 xCO altitudeKm : ℝ) :
    evalThrustANN W₁ b₁ w₂ b₂ r0 pt4 xCO altitudeKm ∈ Set.Icc 0 1 :=
  Set.Ioo_subset_Icc_self (evalThrustANN_mem_Ioo W₁ b₁ w₂ b₂ r0 pt4 xCO altitudeKm)

/-- Equivalence between the scalar sample mean-squared error formula in Eq. `(9)`
(`MSE = \frac{1}{n} \sum_{i=1}^n (y_i - \hat{y}_i)^2`) and `NeuralNetwork.dataLoss` on a finite
sample type `ι`. -/
theorem mseLoss_eq_dataLoss {ι X : Type*} [Fintype ι] (x : ι → X) (y yHat : ι → ℝ)
    (fHat : X → ℝ) (hHat : ∀ i, fHat (x i) = yHat i) :
    (∑ i : ι, (y i - yHat i) ^ 2) / (Fintype.card ι : ℝ) = dataLoss x y fHat := by
  rw [dataLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hHat i, Real.norm_eq_abs, sq_abs]
  ring

/-- Nonnegativity of the ANN training/testing MSE loss (`NeuralNetwork.dataLoss`). -/
theorem mseLoss_nonneg {ι X : Type*} [Fintype ι] (x : ι → X) (y : ι → ℝ) (fHat : X → ℝ) :
    0 ≤ dataLoss x y fHat :=
  dataLoss_nonneg x y fHat

/-- On a nonempty finite dataset (`[Nonempty ι]`), zero MSE loss characterizes exact prediction on
every sample. -/
theorem mseLoss_eq_zero_iff {ι X : Type*} [Fintype ι] [Nonempty ι] (x : ι → X) (y : ι → ℝ)
    (fHat : X → ℝ) : dataLoss x y fHat = 0 ↔ ∀ i, fHat (x i) = y i :=
  dataLoss_eq_zero_iff x y fHat

/-- Compact Euclidean operating box `[47.88, 59.28] × [pMin, pMax] × [xMin, xMax] × [10, 40]`
(ordering `(r_0, P_{t4}, X_{CO}, H)` inside `EuclideanSpace ℝ (Fin 4)`). -/
def openLoopInputBox (pt4Min pt4Max xcoMin xcoMax : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | x.ofLp 0 ∈ Set.Icc nominalGeometry.r0Min nominalGeometry.r0Max ∧
    x.ofLp 1 ∈ Set.Icc pt4Min pt4Max ∧
    x.ofLp 2 ∈ Set.Icc xcoMin xcoMax ∧
    x.ofLp 3 ∈ Set.Icc 10 40}

/-- Compactness of `openLoopInputBox` in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isCompact_openLoopInputBox (pt4Min pt4Max xcoMin xcoMax : ℝ) :
    IsCompact (openLoopInputBox pt4Min pt4Max xcoMin xcoMax) := by
  let b : Fin 4 → Set ℝ := ![Set.Icc nominalGeometry.r0Min nominalGeometry.r0Max,
    Set.Icc pt4Min pt4Max, Set.Icc xcoMin xcoMax, Set.Icc 10 40]
  have hpi : IsCompact (Set.univ.pi b) := isCompact_univ_pi fun i ↦ by
    fin_cases i <;> exact isCompact_Icc
  have himg : openLoopInputBox pt4Min pt4Max xcoMin xcoMax =
      (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4)) '' Set.univ.pi b := by
    ext x
    simp only [openLoopInputBox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_true_left, b]
    constructor
    · intro ⟨h0, h1, h2, h3⟩
      refine ⟨x.ofLp, fun i ↦ ?_, rfl⟩
      fin_cases i <;> assumption
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy 0, hy 1, hy 2, hy 3⟩
  rw [himg]
  exact hpi.image (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ))

/-- **Universal approximation of SFRJ thrust on compact in-situ operating boxes**: any continuous
thrust map `f` on `openLoopInputBox pt4Min pt4Max xcoMin xcoMax` can be uniformly approximated
within any `ε > 0` by a `Real.sigmoid`-activated `NeuralNetwork.ANN.singleHiddenLayer` network
from `PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal`. -/
theorem exists_thrustANN_approx_compact (pt4Min pt4Max xcoMin xcoMax : ℝ)
    {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : ContinuousOn f (openLoopInputBox pt4Min pt4Max xcoMin xcoMax))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 4) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ x ∈ openLoopInputBox pt4Min pt4Max xcoMin xcoMax,
        |(ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x -
          f x| < ε :=
  exists_singleHiddenLayer_sigmoid_approx_compact
    (isCompact_openLoopInputBox pt4Min pt4Max xcoMin xcoMax) hf hε

private lemma sigmoid_lip_le_one_of_lt {u v : ℝ} (huv : u < v) :
    |Real.sigmoid u - Real.sigmoid v| ≤ |u - v| := by
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope Real.sigmoid huv
    (fun x _ ↦ (Real.hasDerivAt_sigmoid x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (Real.hasDerivAt_sigmoid x).differentiableAt.differentiableWithinAt)
  have hpos : 0 < deriv Real.sigmoid c := Real.deriv_sigmoid_pos c
  have hle : deriv Real.sigmoid c ≤ 1 := by linarith [Real.deriv_sigmoid_le_quarter c]
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hdiff : Real.sigmoid v - Real.sigmoid u = deriv Real.sigmoid c * (v - u) :=
    (div_eq_iff hvu.ne').mp hc.symm
  rw [abs_sub_comm, hdiff, abs_mul, abs_of_pos hpos, abs_sub_comm u v, abs_of_pos hvu]
  nlinarith

private lemma sigmoid_lip_le_one (u v : ℝ) :
    |Real.sigmoid u - Real.sigmoid v| ≤ |u - v| := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact sigmoid_lip_le_one_of_lt huv
  · simp
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact sigmoid_lip_le_one_of_lt hvu

private lemma sigmoid_log_div_one_sub {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Real.sigmoid (Real.log (y / (1 - y))) = y := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have hdiv : 0 < y / (1 - y) := div_pos hy0 h1y
  rw [sigmoid_eq_paper, Real.exp_neg, Real.exp_log hdiv, inv_div]
  have hsum : 1 + (1 - y) / y = 1 / y := by
    rw [one_add_div hy0.ne', add_sub_cancel]
  rw [hsum, one_div_one_div]

/-- **Universal approximation for all-layer sigmoid networks on normalized targets**: any
continuous normalized thrust function `f` on `openLoopInputBox` taking values in `[δ, 1 - δ]`
(`0 < δ`) is uniformly approximated within any `ε > 0` by a single-hidden-layer network with
`Real.sigmoid` applied on both hidden and output layers. -/
theorem exists_allLayerSigmoidANN_approx_compact (pt4Min pt4Max xcoMin xcoMax : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : ContinuousOn f (openLoopInputBox pt4Min pt4Max xcoMin xcoMax))
    (hf_range : ∀ x ∈ openLoopInputBox pt4Min pt4Max xcoMin xcoMax, f x ∈ Set.Icc δ (1 - δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 4) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ x ∈ openLoopInputBox pt4Min pt4Max xcoMin xcoMax,
        |Real.sigmoid
            ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x) -
          f x| < ε := by
  let K := openLoopInputBox pt4Min pt4Max xcoMin xcoMax
  have h1mf : ∀ x ∈ K, 1 - f x ≠ 0 := fun x hx ↦ by
    have := (hf_range x hx).2
    linarith
  have hdiv_ne : ∀ x ∈ K, f x / (1 - f x) ≠ 0 := fun x hx ↦
    div_ne_zero (lt_of_lt_of_le hδ (hf_range x hx).1).ne' (h1mf x hx)
  have hg : ContinuousOn (fun x ↦ Real.log (f x / (1 - f x))) K :=
    (hf.div (continuousOn_const.sub hf) h1mf).log hdiv_ne
  obtain ⟨N, W₁, b₁, w₂, b₂, happrox⟩ :=
    exists_thrustANN_approx_compact pt4Min pt4Max xcoMin xcoMax hg hε
  refine ⟨N, W₁, b₁, w₂, b₂, fun x hx ↦ ?_⟩
  have hfx0 : 0 < f x := lt_of_lt_of_le hδ (hf_range x hx).1
  have hfx1 : f x < 1 := by linarith [(hf_range x hx).2]
  have hsid := sigmoid_log_div_one_sub hfx0 hfx1
  calc
    |Real.sigmoid
        ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x) -
      f x|
      = |Real.sigmoid
            ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x) -
          Real.sigmoid (Real.log (f x / (1 - f x)))| := by rw [hsid]
    _ ≤ |(ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x -
          Real.log (f x / (1 - f x))| := sigmoid_lip_le_one _ _
    _ < ε := happrox x hx

end LossAndApproximation

/-! ### 3. Synthetic Dataset Dimensions and Table 3 Hyperparameter Sensitivity Study -/

section DatasetAndSensitivity

/-- Number of discrete grid points sampled along each of the 3 independent variables
(`H ∈ [10, 40] km`, `r_0 ∈ [47.88, 59.28] mm`, `r_3 ∈ [59.2, 68.6] mm`). -/
def gridPointsPerAxis : ℕ := 50

/-- Total synthetic thrust simulation measurements (`50 ^ 3 = 125000`). -/
def syntheticDatasetSize : ℕ := gridPointsPerAxis ^ 3

/-- Number of training samples (`80%` of `125,000`). -/
def trainingSampleCount : ℕ := 100000

/-- Number of testing samples (`20%` of `125,000`). -/
def testingSampleCount : ℕ := 25000

/-- Exact `125,000` sample count and `80% / 20%` train-test partition identities. -/
theorem dataset_split_count :
    syntheticDatasetSize = 125000 ∧
      trainingSampleCount + testingSampleCount = syntheticDatasetSize ∧
      5 * trainingSampleCount = 4 * syntheticDatasetSize ∧
      5 * testingSampleCount = syntheticDatasetSize := by
  simp only [gridPointsPerAxis, syntheticDatasetSize, trainingSampleCount, testingSampleCount]
  norm_num

/-- Activation functions evaluated in Table 3. -/
inductive ActivationChoice
  | sigmoid
  | tanh
  | relu
  | leakyRelu
  deriving DecidableEq, Repr

/-- Hidden-layer node counts `[5, 10, 20, 40]` evaluated in Table 3 Cases A–D. -/
def sensitivityNodeGrid : Fin 4 → ℕ
  | 0 => 5
  | 1 => 10
  | 2 => 20
  | 3 => 40

/-- Training batch sizes `[25, 50, 100, 200]` evaluated in Table 3 Cases A–D. -/
def sensitivityBatchGrid : Fin 4 → ℕ
  | 0 => 25
  | 1 => 50
  | 2 => 100
  | 3 => 200

/-- Strict monotonicity of Table 3's hidden-node counts `[5, 10, 20, 40]`. -/
theorem sensitivityNodeGrid_strictMono : StrictMono sensitivityNodeGrid := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [sensitivityNodeGrid]

/-- Strict monotonicity of Table 3's training batch sizes `[25, 50, 100, 200]`. -/
theorem sensitivityBatchGrid_strictMono : StrictMono sensitivityBatchGrid := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [sensitivityBatchGrid]

/-- Hyperparameter tuple selected after the Table 3 sensitivity study (Section 2.2):
20 hidden nodes (`Case C`), `sigmoid` activation (`Case A`), batch size `100` (`Case C`),
and `100` training epochs. -/
def selectedANNConfig : ℕ × ActivationChoice × ℕ × ℕ :=
  (sensitivityNodeGrid 2, ActivationChoice.sigmoid, sensitivityBatchGrid 2, 100)

theorem selectedANNConfig_eq :
    selectedANNConfig = (20, ActivationChoice.sigmoid, 100, 100) := rfl

/-- Non-degenerate intended-domain witness instantiating the `4-20-1` `thrustANN` at nominal cruise
measurements `(r_0 = 53.58, P_{t4} = 500000, X_{CO} = 0.02, H = 30)`: verifies inclusion in the
compact operating box, positive parameter count `121`, and normalized prediction strictly in
`(0, 1)`. -/
theorem thrustANN_witness :
    let W₁ : Matrix (Fin 20) (Fin 4) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let b₁ : Fin 20 → ℝ := fun _ ↦ 0
    let w₂ : Fin 20 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let b₂ : ℝ := 0
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (thrustInputVec 53.58 500000 0.02 30)
    x ∈ openLoopInputBox 100000 800000 0 0.1 ∧
      (thrustANN W₁ b₁ w₂ b₂).paramCount = 121 ∧
      evalThrustANN W₁ b₁ w₂ b₂ 53.58 500000 0.02 30 ∈ Set.Ioo 0 1 := by
  intro W₁ b₁ w₂ b₂ x
  refine ⟨?_, thrustANN_paramCount W₁ b₁ w₂ b₂, evalThrustANN_mem_Ioo W₁ b₁ w₂ b₂ _ _ _ _⟩
  simp only [openLoopInputBox, Set.mem_ofPred_eq, x, thrustInputVec_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, nominalGeometry_r0Min, nominalGeometry_r0Max, Set.mem_Icc]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change 0 ≤ (![53.58, 500000, 0.02, 30] : Fin 4 → ℝ) 2
    norm_num
  · change (![53.58, 500000, 0.02, 30] : Fin 4 → ℝ) 2 ≤ 0.1
    norm_num
  · change 10 ≤ (![53.58, 500000, 0.02, 30] : Fin 4 → ℝ) 3
    norm_num
  · change (![53.58, 500000, 0.02, 30] : Fin 4 → ℝ) 3 ≤ 40
    norm_num

end DatasetAndSensitivity

end Papers.arxiv_2506_08157
