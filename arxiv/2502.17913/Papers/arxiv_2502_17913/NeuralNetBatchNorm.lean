module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris Dannemann, Gero Junike, "Batch
   normalization does not improve initialization", arXiv:2502.17913 (v1),
   https://arxiv.org/abs/2502.17913. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Neural Networks and Batch Normalization

Formalization of Section 2 ("Neural networks and batch normalization") of
Joris Dannemann and Gero Junike, *Batch normalization does not improve initialization*
(`arXiv:2502.17913v1`).

## Main declarations

- `ActivationFunction`, `identityActivation`, `sigmoidActivation`, `tanhActivation`,
  `reluActivation`: activation functions and standard examples.
- `Neuron`, `Neuron.eval`, `Neuron.linear`: single neuron with weights, bias, and activation.
- `Layer`, `Layer.eval`, `Layer.ofWeightMatrix`: neural network layer and linear matrix special
  case bridging to `NeuralNetwork.AffineLayer`.
- `FeedforwardNN`, `FeedforwardNN.eval`, `empiricalMSELoss`: multi-layer feedforward neural
  network composition and empirical mean squared error loss.
- `batchRowMean`, `batchRowStd`, `batchNormTransform`: per-channel batch mean, standard
  deviation, and batch normalization transform together with moment and positive-scale invariance
  properties.

## Source correspondence

- `NN_BA_v6.tex:118-124`: `ActivationFunction` and standard examples.
- `NN_BA_v6.tex:126-133`: `Neuron` and `Neuron.eval`.
- `NN_BA_v6.tex:135-148` (`\label{defn1}`): `Layer`, `Layer.eval`, and linear layer example.
- `NN_BA_v6.tex:150-172` (`\label{defn2}`): `FeedforwardNN`, `FeedforwardNN.eval`, and
  `empiricalMSELoss`.
- `NN_BA_v6.tex:181-208` (`\label{defn3}`): `batchRowMean`, `batchRowStd`, and
  `batchNormTransform`.
-/

public section

namespace Papers.arxiv_2502_17913

/-! ### Activation functions -/

/-- An activation function is a scalar map `ℝ → ℝ`. -/
abbrev ActivationFunction : Type := ℝ → ℝ

/-- The identity activation function `x ↦ x`. -/
def identityActivation : ActivationFunction := id

@[simp]
lemma identityActivation_apply (x : ℝ) : identityActivation x = x := by
  unfold identityActivation
  rfl

/-- The logistic sigmoid activation function `x ↦ 1 / (1 + exp (-x))`. -/
noncomputable def sigmoidActivation : ActivationFunction := Real.sigmoid

lemma sigmoidActivation_apply (x : ℝ) :
    sigmoidActivation x = 1 / (1 + Real.exp (-x)) := by
  unfold sigmoidActivation
  rw [Real.sigmoid_def, one_div]

/-- The hyperbolic tangent activation function `x ↦ tanh x`. -/
noncomputable def tanhActivation : ActivationFunction := Real.tanh

lemma tanhActivation_apply (x : ℝ) :
    tanhActivation x = (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by
  unfold tanhActivation
  exact Real.tanh_eq x

/-- The rectified linear unit (ReLU) activation function `x ↦ max x 0`. -/
def reluActivation : ActivationFunction := NeuralNetwork.relu

lemma reluActivation_apply (x : ℝ) : reluActivation x = max x 0 := by
  unfold reluActivation
  exact NeuralNetwork.relu_def x

/-! ### Neurons, layers, and neural networks -/

/-- A neuron with `k` inputs, weight vector `weights ∈ ℝ^k`, scalar `bias`, and scalar
`activation` function. -/
@[ext]
structure Neuron (k : ℕ) where
  /-- Weight vector `w ∈ ℝ^k`. -/
  weights : EuclideanSpace ℝ (Fin k)
  /-- Scalar bias `b ∈ ℝ`. -/
  bias : ℝ
  /-- Activation function `g : ℝ → ℝ`. -/
  activation : ActivationFunction

/-- Evaluation `x ↦ g(⟨w, x⟩ + b)` of a neuron on an input vector `x ∈ ℝ^k`. -/
noncomputable def Neuron.eval {k : ℕ} (h : Neuron k) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  h.activation (inner ℝ h.weights x + h.bias)

lemma Neuron.eval_def {k : ℕ} (h : Neuron k) (x : EuclideanSpace ℝ (Fin k)) :
    h.eval x = h.activation (inner ℝ h.weights x + h.bias) := by
  unfold Neuron.eval
  rfl

@[simp]
lemma Neuron.eval_apply {k : ℕ} (h : Neuron k) (x : EuclideanSpace ℝ (Fin k)) :
    h.eval x = h.activation (inner ℝ h.weights x + h.bias) := by
  unfold Neuron.eval
  rfl

/-- A linear neuron with identity activation and zero bias. -/
def Neuron.linear {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) : Neuron k where
  weights := w
  bias := 0
  activation := identityActivation

@[simp]
lemma Neuron.linear_weights {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) :
    (Neuron.linear w).weights = w := by
  unfold Neuron.linear
  rfl

@[simp]
lemma Neuron.linear_bias {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) :
    (Neuron.linear w).bias = 0 := by
  unfold Neuron.linear
  rfl

@[simp]
lemma Neuron.linear_activation {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) :
    (Neuron.linear w).activation = identityActivation := by
  unfold Neuron.linear
  rfl

theorem Neuron.linear_eval {k : ℕ} (w x : EuclideanSpace ℝ (Fin k)) :
    (Neuron.linear w).eval x = inner ℝ w x := by
  simp

/-- A layer of `n` neurons, each taking `k` inputs. -/
abbrev Layer (k n : ℕ) : Type := Fin n → Neuron k

/-- Evaluation `x ↦ (h_1(x), ..., h_n(x))^⊤` of a layer of `n` neurons on `x ∈ ℝ^k`. -/
noncomputable def Layer.eval {k n : ℕ} (f : Layer k n) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (f i).eval x

lemma Layer.eval_def {k n : ℕ} (f : Layer k n) (x : EuclideanSpace ℝ (Fin k)) :
    Layer.eval f x = WithLp.toLp 2 fun i ↦ (f i).eval x := by
  unfold Layer.eval
  rfl

@[simp]
lemma Layer.eval_apply {k n : ℕ} (f : Layer k n) (x : EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    (Layer.eval f x).ofLp i = (f i).eval x := by
  unfold Layer.eval
  rfl

/-- Construct a linear zero-bias layer from a weight matrix `W ∈ ℝ^{n × k}` whose rows are the
neuron weight vectors. -/
def Layer.ofWeightMatrix {k n : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) : Layer k n :=
  fun i ↦ Neuron.linear (WithLp.toLp 2 (W i))

theorem Layer.eval_ofWeightMatrix_apply {k n : ℕ} (W : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    (Layer.eval (Layer.ofWeightMatrix W) x).ofLp i = (W.mulVec x.ofLp) i := by
  simp [Layer.ofWeightMatrix, Neuron.linear, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.mulVec, dotProduct, mul_comm]

theorem Layer.ofLp_eval_ofWeightMatrix {k n : ℕ} (W : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    (Layer.eval (Layer.ofWeightMatrix W) x).ofLp =
      (NeuralNetwork.AffineLayer.mk W 0).eval x.ofLp := by
  ext i
  rw [Layer.eval_ofWeightMatrix_apply, NeuralNetwork.AffineLayer.eval_apply]
  simp

/-- A feedforward neural network of `L ≥ 1` compatible layers mapping `ℝ^p` to `ℝ^n`. -/
inductive FeedforwardNN : ℕ → ℕ → Type where
  /-- A single-layer neural network. -/
  | single {p n : ℕ} (layer : Layer p n) : FeedforwardNN p n
  /-- Prepend a layer `head : ℝ^p → ℝ^k` to a network `tail : ℝ^k → ℝ^n`. -/
  | cons {p k n : ℕ} (head : Layer p k) (tail : FeedforwardNN k n) : FeedforwardNN p n

/-- Number of layers `L` of a feedforward neural network. -/
def FeedforwardNN.depth {p n : ℕ} : FeedforwardNN p n → ℕ
  | .single _ => 1
  | .cons _ tail => tail.depth + 1

/-- Evaluation `φ_Θ : ℝ^p → ℝ^n` of a feedforward neural network by layer composition. -/
noncomputable def FeedforwardNN.eval {p n : ℕ} :
    FeedforwardNN p n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)
  | .single layer => Layer.eval layer
  | .cons head tail => fun x ↦ tail.eval (Layer.eval head x)

@[simp]
lemma FeedforwardNN.eval_single {p n : ℕ} (layer : Layer p n)
    (x : EuclideanSpace ℝ (Fin p)) :
    (FeedforwardNN.single layer).eval x = Layer.eval layer x := by
  unfold FeedforwardNN.eval
  rfl

@[simp]
lemma FeedforwardNN.eval_cons {p k n : ℕ} (head : Layer p k) (tail : FeedforwardNN k n)
    (x : EuclideanSpace ℝ (Fin p)) :
    (FeedforwardNN.cons head tail).eval x = tail.eval (Layer.eval head x) := by
  cases tail <;> rfl

/-- Empirical mean squared error loss `(1 / N) ∑_{i=1}^N (φ(x^{(i)}) - y^{(i)})^2` on a sample
set of size `N`. -/
noncomputable def empiricalMSELoss {p N : ℕ} (φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (samples : Fin N → EuclideanSpace ℝ (Fin p) × ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (φ (samples i).1 - (samples i).2) ^ 2

lemma empiricalMSELoss_def {p N : ℕ} (φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (samples : Fin N → EuclideanSpace ℝ (Fin p) × ℝ) :
    empiricalMSELoss φ samples =
      (1 / (N : ℝ)) * ∑ i : Fin N, (φ (samples i).1 - (samples i).2) ^ 2 := by
  unfold empiricalMSELoss
  rfl

theorem empiricalMSELoss_nonneg {p N : ℕ} (φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (samples : Fin N → EuclideanSpace ℝ (Fin p) × ℝ) :
    0 ≤ empiricalMSELoss φ samples := by
  rw [empiricalMSELoss_def]
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-! ### Batch normalization transform -/

/-- Batch mean `μ_j = (1 / M) ∑_{m=1}^M z_{jm}` of row `j` of a layer activation matrix
`Z ∈ ℝ^{n × M}`. -/
noncomputable def batchRowMean {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ) (j : Fin n) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, Z j m

lemma batchRowMean_def {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ) (j : Fin n) :
    batchRowMean Z j = (1 / (M : ℝ)) * ∑ m : Fin M, Z j m := by
  unfold batchRowMean
  rfl

/-- Batch standard deviation `σ_j = √((1 / M) ∑_{m=1}^M (z_{jm} - μ_j)^2)` of row `j` of a
layer activation matrix `Z ∈ ℝ^{n × M}`. -/
noncomputable def batchRowStd {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ) (j : Fin n) : ℝ :=
  Real.sqrt ((1 / (M : ℝ)) * ∑ m : Fin M, (Z j m - batchRowMean Z j) ^ 2)

lemma batchRowStd_def {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ) (j : Fin n) :
    batchRowStd Z j =
      Real.sqrt ((1 / (M : ℝ)) * ∑ m : Fin M, (Z j m - batchRowMean Z j) ^ 2) := by
  unfold batchRowStd
  rfl

/-- Batch normalization transform `Ẑ ∈ ℝ^{n × M}` with per-channel scale parameters `γ` and
shift parameters `β`, given entrywise by `γ_j * ((z_{jm} - μ_j) / σ_j) + β_j`. -/
noncomputable def batchNormTransform {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ)
    (γ β : Fin n → ℝ) : Matrix (Fin n) (Fin M) ℝ :=
  Matrix.of fun j m ↦ γ j * ((Z j m - batchRowMean Z j) / batchRowStd Z j) + β j

lemma batchNormTransform_def {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ) (γ β : Fin n → ℝ) :
    batchNormTransform Z γ β =
      Matrix.of fun j m ↦ γ j * ((Z j m - batchRowMean Z j) / batchRowStd Z j) + β j := by
  unfold batchNormTransform
  rfl

@[simp]
lemma batchNormTransform_apply {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ) (γ β : Fin n → ℝ)
    (j : Fin n) (m : Fin M) :
    batchNormTransform Z γ β j m =
      γ j * ((Z j m - batchRowMean Z j) / batchRowStd Z j) + β j := by
  unfold batchNormTransform
  rfl

theorem batchRowStd_nonneg {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ) (j : Fin n) :
    0 ≤ batchRowStd Z j :=
  Real.sqrt_nonneg _

theorem batchRowStd_sq {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ) (j : Fin n) :
    (batchRowStd Z j) ^ 2 = (1 / (M : ℝ)) * ∑ m : Fin M, (Z j m - batchRowMean Z j) ^ 2 := by
  rw [batchRowStd_def]
  refine Real.sq_sqrt ?_
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun m _ ↦ sq_nonneg _

theorem batchRowMean_smul {n M : ℕ} (c : ℝ) (Z : Matrix (Fin n) (Fin M) ℝ) (j : Fin n) :
    batchRowMean (c • Z) j = c * batchRowMean Z j := by
  simp only [batchRowMean_def, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem batchRowStd_smul_of_nonneg {n M : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (Z : Matrix (Fin n) (Fin M) ℝ) (j : Fin n) :
    batchRowStd (c • Z) j = c * batchRowStd Z j := by
  rw [batchRowStd_def, batchRowStd_def]
  have hsum :
      (1 / (M : ℝ)) * ∑ m : Fin M, ((c • Z) j m - batchRowMean (c • Z) j) ^ 2 =
        c ^ 2 * ((1 / (M : ℝ)) * ∑ m : Fin M, (Z j m - batchRowMean Z j) ^ 2) := by
    have hterm :
        ∀ m : Fin M, ((c • Z) j m - batchRowMean (c • Z) j) ^ 2 =
          c ^ 2 * (Z j m - batchRowMean Z j) ^ 2 := by
      intro m
      rw [Matrix.smul_apply, smul_eq_mul, batchRowMean_smul]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem batchNormTransform_smul_of_pos {n M : ℕ} {c : ℝ} (hc : 0 < c)
    (Z : Matrix (Fin n) (Fin M) ℝ) (γ β : Fin n → ℝ) :
    batchNormTransform (c • Z) γ β = batchNormTransform Z γ β := by
  ext j m
  simp only [batchNormTransform_apply, Matrix.smul_apply, smul_eq_mul, batchRowMean_smul,
    batchRowStd_smul_of_nonneg hc.le]
  have hc0 : c ≠ 0 := hc.ne'
  have hdiv : (c * Z j m - c * batchRowMean Z j) / (c * batchRowStd Z j) =
      (Z j m - batchRowMean Z j) / batchRowStd Z j := by
    have hnum : c * Z j m - c * batchRowMean Z j = c * (Z j m - batchRowMean Z j) := by ring
    rw [hnum, mul_div_mul_left _ _ hc0]
  rw [hdiv]

theorem batchRowMean_batchNormTransform {n M : ℕ} (hM : 0 < M)
    (Z : Matrix (Fin n) (Fin M) ℝ) (γ β : Fin n → ℝ) (j : Fin n) :
    batchRowMean (batchNormTransform Z γ β) j = β j := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [batchRowMean_def]
  simp only [batchNormTransform_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcent : ∑ m : Fin M, (Z j m - batchRowMean Z j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, batchRowMean_def]
    field_simp [hM0]
    ring
  have hscaled :
      ∑ m : Fin M, γ j * ((Z j m - batchRowMean Z j) / batchRowStd Z j) = 0 := by
    simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    rw [← Finset.mul_sum, hcent, mul_zero, zero_mul]
  rw [hscaled, zero_add]
  field_simp [hM0]

theorem batchRowStd_batchNormTransform {n M : ℕ} (hM : 0 < M)
    (Z : Matrix (Fin n) (Fin M) ℝ) (γ β : Fin n → ℝ) {j : Fin n}
    (hσ : batchRowStd Z j ≠ 0) :
    batchRowStd (batchNormTransform Z γ β) j = |γ j| := by
  rw [batchRowStd_def]
  have hterm :
      ∀ m : Fin M,
        (batchNormTransform Z γ β j m - batchRowMean (batchNormTransform Z γ β) j) ^ 2 =
          (γ j / batchRowStd Z j) ^ 2 * (Z j m - batchRowMean Z j) ^ 2 := by
    intro m
    rw [batchNormTransform_apply, batchRowMean_batchNormTransform hM]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsq :
      (1 / (M : ℝ)) *
          ((γ j / batchRowStd Z j) ^ 2 * ∑ m : Fin M, (Z j m - batchRowMean Z j) ^ 2) =
        (γ j) ^ 2 := by
    have hvar :
        (1 / (M : ℝ)) * ∑ m : Fin M, (Z j m - batchRowMean Z j) ^ 2 = (batchRowStd Z j) ^ 2 :=
      (batchRowStd_sq Z j).symm
    calc
      (1 / (M : ℝ)) *
          ((γ j / batchRowStd Z j) ^ 2 * ∑ m : Fin M, (Z j m - batchRowMean Z j) ^ 2) =
          (γ j / batchRowStd Z j) ^ 2 *
            ((1 / (M : ℝ)) * ∑ m : Fin M, (Z j m - batchRowMean Z j) ^ 2) := by ring
      _ = (γ j / batchRowStd Z j) ^ 2 * (batchRowStd Z j) ^ 2 := by rw [hvar]
      _ = (γ j) ^ 2 := by field_simp [hσ]
  rw [hsq, Real.sqrt_sq_eq_abs]

end Papers.arxiv_2502_17913
