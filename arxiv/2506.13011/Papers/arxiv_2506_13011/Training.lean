module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfan Shakhesi, Alexander Katriniok, W. P.
   M. H. Heemels, "Counterexample-Guided Synthesis of Robust Discrete-Time Control Barrier
   Functions", arXiv:2506.13011 (v1), https://arxiv.org/abs/2506.13011, DOI:
   https://doi.org/10.1109/LCSYS.2025.3578971. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2506_13011.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Candidate R-DTCBF Training, Loss Optimality, and CEGIS Updates

This module formalizes the neural-network control policy parameterization, activation functions,
composite training loss, zero-loss sample validity theorem, and counterexample-guided sample set
updates for robust discrete-time control barrier function (R-DTCBF) synthesis.

## Main declarations
- `relu`, `hardtanh`, `hardtanh_eq_piecewise`, `hardtanh_mem_Icc`: rectified linear unit and
  hard hyperbolic tangent activations.
- `NNLayer`, `applyAffineLayer`, `NNPolicyNet`, `evalNNHidden`, `nnPolicy`,
  `nnPolicy_mem_boxSet`: feedforward ReLU-Hardtanh neural network policy parameterization and
  universal input-box admissibility.
- `sigmoidNegOffset`, `sigmoidThreshold`, `sigmoidThreshold_pos`,
  `sigmoidNegOffset_lt_zero_iff`: offset sigmoid activation $\Gamma(z)$ used in $\mathcal{L}_2$.
- `loss1`, `loss2`, `loss3Area`, `loss3Init`, `loss4`, `loss5`, `totalLoss`, `totalLossInit`:
  training loss components $\mathcal{L}_1, \dots, \mathcal{L}_5$ and weighted sums $\mathcal{L}$.
- `theorem_zero_loss_valid_on_samples`, `theorem_zero_lossInit_valid_on_samples`: zero-loss
  global optimality guarantees on the sampled sets $\mathcal{X}_s$, $\mathcal{X}_u$, and
  $\mathcal{X}_I$.
- `cegisAddSafetyCounterexample`, `cegisAddRDTCBFCounterexample`,
  `cegis_safety_counterexample_eliminated`, `cegis_rdtcbf_counterexample_eliminated`:
  counterexample-guided sample augmentation and elimination properties.

## Source correspondence
- `Sections/Train-RDCBFs.tex:12-38` (`eq:parameterized-gamma`): neural network control policy
  $\pi(x; \kappa)$, $\mathrm{ReLU}$, $\mathrm{Hardtanh}$, and linear $\gamma(r) = \gamma_0 r$.
- `Sections/Train-RDCBFs.tex:44-88`: loss terms $\mathcal{L}_1, \mathcal{L}_2, \mathcal{L}_3,
  \mathcal{L}_4, \mathcal{L}_5$, offset sigmoid $\Gamma(z)$, and total weighted loss $\mathcal{L}$.
- `Sections/Train-RDCBFs.tex:89-100`: Theorem on zero-loss candidate R-DTCBF satisfaction on
  sampled sets $\mathcal{X}_s$ and $\mathcal{X}_u$.
- `Sections/Algorithm-Overall.tex:1-20` (`algorithm:counter-example`): counterexample-guided
  sample augmentation $\mathcal{X}_u \gets \mathcal{X}_u \cup \{x_{\mathrm{ce},\mathrm{safety}}\}$
  and $\mathcal{X}_s \gets \mathcal{X}_s \cup \{x_{\mathrm{ce},\mathrm{R\text{-}DTCBF}}\}$.
-/

public section

namespace Papers.arxiv_2506_13011

open Finset

noncomputable section

/-! ### Activation Functions -/

/-- Rectified linear unit $\mathrm{ReLU}(y) = \max(0, y)$. -/
@[expose]
def relu (y : ℝ) : ℝ := max 0 y

@[simp]
lemma relu_apply (y : ℝ) : relu y = max 0 y := rfl

lemma relu_nonneg (y : ℝ) : 0 ≤ relu y := le_max_left 0 y

lemma relu_eq_zero_iff (y : ℝ) : relu y = 0 ↔ y ≤ 0 := max_eq_left_iff

lemma relu_pos_iff (y : ℝ) : 0 < relu y ↔ 0 < y :=
  lt_max_iff.trans (by simp)

lemma relu_of_pos {y : ℝ} (hy : 0 < y) : relu y = y :=
  max_eq_right (le_of_lt hy)

lemma relu_of_nonneg {y : ℝ} (hy : 0 ≤ y) : relu y = y :=
  max_eq_right hy

lemma relu_of_nonpos {y : ℝ} (hy : y ≤ 0) : relu y = 0 :=
  max_eq_left hy

/-- Hard hyperbolic tangent activation $\mathrm{Hardtanh}(u, u_{\min}, u_{\max}) =
\max(u_{\min}, \min(u_{\max}, u))$ clamping $u$ to $[u_{\min}, u_{\max}]$. -/
@[expose]
def hardtanh (u u_min u_max : ℝ) : ℝ := max u_min (min u_max u)

@[simp]
lemma hardtanh_apply (u u_min u_max : ℝ) :
    hardtanh u u_min u_max = max u_min (min u_max u) := rfl

/-- Piecewise characterization of $\mathrm{Hardtanh}(u, u_{\min}, u_{\max})$ when
$u_{\min} \le u_{\max}$. -/
theorem hardtanh_eq_piecewise {u u_min u_max : ℝ} (hle : u_min ≤ u_max) :
    hardtanh u u_min u_max =
      if u_max ≤ u then u_max else if u_min ≤ u then u else u_min := by
  simp only [hardtanh_apply]
  split_ifs with hmax hmin
  · rw [min_eq_left hmax, max_eq_right hle]
  · rw [min_eq_right (le_of_not_ge hmax), max_eq_right hmin]
  · rw [min_eq_right (le_of_not_ge hmax), max_eq_left (le_of_not_ge hmin)]

/-- For $u_{\min} \le u_{\max}$, $\mathrm{Hardtanh}(u, u_{\min}, u_{\max}) \in [u_{\min}, u_{\max}]$
for every $u \in \mathbb{R}$. -/
theorem hardtanh_mem_Icc {u u_min u_max : ℝ} (hle : u_min ≤ u_max) :
    u_min ≤ hardtanh u u_min u_max ∧ hardtanh u u_min u_max ≤ u_max :=
  ⟨le_max_left u_min (min u_max u), max_le hle (min_le_left u_max u)⟩

/-! ### Neural Network Control Policy Parameterization -/

/-- Affine layer parameters $(W, b)$ mapping $\mathbb{R}^{d_{\mathrm{in}}} \to
\mathbb{R}^{d_{\mathrm{out}}}$. -/
structure NNLayer (d_in d_out : ℕ) where
  /-- Weight matrix $W \in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$. -/
  weight : Matrix (Fin d_out) (Fin d_in) ℝ
  /-- Bias vector $b \in \mathbb{R}^{d_{\mathrm{out}}}$. -/
  bias : Fin d_out → ℝ

/-- Evaluate an affine layer $y \mapsto W y + b$. -/
@[expose]
def applyAffineLayer {d_in d_out : ℕ} (L : NNLayer d_in d_out) (y : Fin d_in → ℝ) :
    Fin d_out → ℝ :=
  fun i ↦ (∑ j : Fin d_in, L.weight i j * y j) + L.bias i

@[simp]
lemma applyAffineLayer_apply {d_in d_out : ℕ} (L : NNLayer d_in d_out) (y : Fin d_in → ℝ)
    (i : Fin d_out) :
    applyAffineLayer L y i = (∑ j : Fin d_in, L.weight i j * y j) + L.bias i := rfl

/-- Feedforward neural network parameterizing a control policy from $\mathbb{R}^{d_{\mathrm{in}}}$
to $\mathbb{R}^{d_{\mathrm{out}}}$ with one or more affine layers. -/
inductive NNPolicyNet : ℕ → ℕ → Type where
  /-- Final affine output layer $W^{(l)} y^{(l-1)} + b^{(l)}$. -/
  | output {d_in d_out : ℕ} (L : NNLayer d_in d_out) : NNPolicyNet d_in d_out
  /-- Hidden affine layer followed by element-wise $\mathrm{ReLU}$ and the remaining network. -/
  | hidden {d_in d_mid d_out : ℕ} (L : NNLayer d_in d_mid) (rest : NNPolicyNet d_mid d_out) :
      NNPolicyNet d_in d_out

/-- Forward pass through all hidden $\mathrm{ReLU}$ layers and the final affine layer, prior to
the output $\mathrm{Hardtanh}$ activation. -/
@[expose]
def evalNNHidden : {d_in d_out : ℕ} → NNPolicyNet d_in d_out → (Fin d_in → ℝ) → (Fin d_out → ℝ)
  | _, _, .output L, y => applyAffineLayer L y
  | _, _, .hidden L rest, y => evalNNHidden rest (fun i ↦ relu (applyAffineLayer L y i))

@[simp]
lemma evalNNHidden_output {d_in d_out : ℕ} (L : NNLayer d_in d_out) (y : Fin d_in → ℝ) :
    evalNNHidden (.output L) y = applyAffineLayer L y := rfl

@[simp]
lemma evalNNHidden_hidden {d_in d_mid d_out : ℕ} (L : NNLayer d_in d_mid)
    (rest : NNPolicyNet d_mid d_out) (y : Fin d_in → ℝ) :
    evalNNHidden (.hidden L rest) y =
      evalNNHidden rest (fun i ↦ relu (applyAffineLayer L y i)) := rfl

/-- Parameterized neural-network control policy $\pi(x; \kappa)$ obtained by applying
coordinate-wise $\mathrm{Hardtanh}(\cdot, u_{\min, i}, u_{\max, i})$ to the network output. -/
@[expose]
def nnPolicy {n m : ℕ} (net : NNPolicyNet n m)
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ hardtanh (evalNNHidden net x i) (u_min i) (u_max i)

@[simp]
lemma nnPolicy_apply {n m : ℕ} (net : NNPolicyNet n m)
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    nnPolicy net u_min u_max x i =
      hardtanh (evalNNHidden net x i) (u_min i) (u_max i) := rfl

/-- Every neural-network policy $\pi(\cdot; \kappa)$ with $\mathrm{Hardtanh}$ output activation
takes values in the coordinate box $[u_{\min}, u_{\max}]$ at all states $x \in \mathbb{R}^n$. -/
theorem nnPolicy_mem_boxSet {n m : ℕ} (net : NNPolicyNet n m)
    {u_min u_max : EuclideanSpace ℝ (Fin m)} (hle : ∀ i : Fin m, u_min i ≤ u_max i)
    (x : EuclideanSpace ℝ (Fin n)) :
    nnPolicy net u_min u_max x ∈ boxSet u_min u_max := by
  rw [mem_boxSet]
  intro i
  rw [nnPolicy_apply]
  exact hardtanh_mem_Icc (hle i)

/-- Under Standing Assumption `ControlAdmissibleBox U u_min u_max`, the neural-network control
policy $\pi(x; \kappa)$ is admissible ($\pi(x; \kappa) \in \mathbb{U}$) for all
$x \in \mathbb{R}^n$. -/
theorem nnPolicy_mem_of_controlAdmissibleBox {n m : ℕ} (net : NNPolicyNet n m)
    {U : Set (EuclideanSpace ℝ (Fin m))} {u_min u_max : EuclideanSpace ℝ (Fin m)}
    (hadm : ControlAdmissibleBox U u_min u_max) (x : EuclideanSpace ℝ (Fin n)) :
    nnPolicy net u_min u_max x ∈ U := by
  rw [hadm.2]
  exact nnPolicy_mem_boxSet net hadm.1 x

/-! ### Offset Sigmoid Activation $\Gamma(z)$ -/

/-- Shifted negated logistic sigmoid $\Gamma(z) = -\frac{1}{1 + e^{-c_1 z}} + c_2$ used in
the R-DTCBF constraint loss $\mathcal{L}_2$. -/
@[expose]
def sigmoidNegOffset (c₁ c₂ z : ℝ) : ℝ :=
  -1 / (1 + Real.exp (-c₁ * z)) + c₂

@[simp]
lemma sigmoidNegOffset_apply (c₁ c₂ z : ℝ) :
    sigmoidNegOffset c₁ c₂ z = -1 / (1 + Real.exp (-c₁ * z)) + c₂ := rfl

/-- Positive threshold magnitude $\zeta = \frac{1}{c_1} \ln\left(\frac{1 - c_2}{c_2}\right)$
such that $\Gamma(z) < 0 \iff z > -\zeta$. -/
@[expose]
def sigmoidThreshold (c₁ c₂ : ℝ) : ℝ :=
  Real.log ((1 - c₂) / c₂) / c₁

lemma sigmoidThreshold_def (c₁ c₂ : ℝ) :
    sigmoidThreshold c₁ c₂ = Real.log ((1 - c₂) / c₂) / c₁ := rfl

/-- When $c_1 > 0$ and $0 < c_2 < \frac{1}{2}$, the threshold magnitude $\zeta$ is strictly
positive. -/
theorem sigmoidThreshold_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂)
    (hc₂_lt : c₂ < 1 / 2) :
    0 < sigmoidThreshold c₁ c₂ := by
  rw [sigmoidThreshold_def]
  apply div_pos _ hc₁
  apply Real.log_pos
  exact (one_lt_div hc₂_pos).mpr (by linarith)

/-- Exact sign characterization of $\Gamma(z)$: for $c_1 > 0$ and $0 < c_2 < 1$,
$\Gamma(z) < 0 \iff -\zeta < z$. -/
theorem sigmoidNegOffset_lt_zero_iff {c₁ c₂ z : ℝ} (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂)
    (hc₂_lt_one : c₂ < 1) :
    sigmoidNegOffset c₁ c₂ z < 0 ↔ -sigmoidThreshold c₁ c₂ < z := by
  have hD : 0 < 1 + Real.exp (-c₁ * z) := by positivity
  have hratio : 0 < (1 - c₂) / c₂ := div_pos (by linarith) hc₂_pos
  rw [sigmoidNegOffset_apply, sigmoidThreshold_def]
  have h1 : -1 / (1 + Real.exp (-c₁ * z)) + c₂ < 0 ↔ c₂ < 1 / (1 + Real.exp (-c₁ * z)) := by
    rw [neg_div, neg_add_lt_iff_lt_add, add_zero]
  rw [h1, lt_div_iff₀ hD]
  have h2 : c₂ * (1 + Real.exp (-c₁ * z)) < 1 ↔ Real.exp (-c₁ * z) < (1 - c₂) / c₂ := by
    rw [lt_div_iff₀ hc₂_pos]
    constructor <;> intro h <;> nlinarith
  rw [h2, ← Real.lt_log_iff_exp_lt hratio]
  constructor
  · intro hlog
    rw [neg_mul] at hlog
    have hneg : -Real.log ((1 - c₂) / c₂) < z * c₁ := by
      rw [mul_comm]
      exact neg_lt.mp hlog
    have hdiv : -Real.log ((1 - c₂) / c₂) / c₁ < z := (div_lt_iff₀ hc₁).mpr hneg
    rwa [neg_div] at hdiv
  · intro hz
    rw [← neg_div] at hz
    have hneg : -Real.log ((1 - c₂) / c₂) < z * c₁ := (div_lt_iff₀ hc₁).mp hz
    rw [mul_comm] at hneg
    rw [neg_mul]
    exact neg_lt.mp hneg

/-- Non-negativity characterization of $\Gamma(z)$: for $c_1 > 0$ and $0 < c_2 < 1$,
$\Gamma(z) \ge 0 \iff z \le -\zeta$. -/
theorem sigmoidNegOffset_nonneg_iff {c₁ c₂ z : ℝ} (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂)
    (hc₂_lt_one : c₂ < 1) :
    0 ≤ sigmoidNegOffset c₁ c₂ z ↔ z ≤ -sigmoidThreshold c₁ c₂ := by
  rw [← not_lt, sigmoidNegOffset_lt_zero_iff hc₁ hc₂_pos hc₂_lt_one, not_lt]

/-- For $c_1 > 0$, $0 < c_2 < \frac{1}{2}$, and $z \ge 0$, $\Gamma(z) < 0$. -/
theorem sigmoidNegOffset_lt_zero_of_nonneg {c₁ c₂ z : ℝ} (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂)
    (hc₂_lt : c₂ < 1 / 2) (hz : 0 ≤ z) :
    sigmoidNegOffset c₁ c₂ z < 0 := by
  rw [sigmoidNegOffset_lt_zero_iff hc₁ hc₂_pos (by linarith)]
  have hζ : 0 < sigmoidThreshold c₁ c₂ := sigmoidThreshold_pos hc₁ hc₂_pos hc₂_lt
  linarith

/-! ### Loss Functions $\mathcal{L}_1, \dots, \mathcal{L}_5$ and Total Loss $\mathcal{L}$ -/

/-- Gradient-norm Lipschitz regularization loss $\mathcal{L}_1(\mathcal{X}_s; \vartheta)$
enforcing $\|\nabla_x h(x; \vartheta)\| \le \widetilde{L}_h$ on sampled states with
$h(x; \vartheta) > -\eta$. -/
def loss1 {n n_θ : ℕ}
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n_θ))
    (η L_tilde_h : ℝ)
    (X_s : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∑ x ∈ X_s, relu (relu (h θ x + η) * (‖fderiv ℝ (h θ) x‖ - L_tilde_h))

/-- R-DTCBF margin loss $\mathcal{L}_2(\mathcal{X}_s; \vartheta, \gamma_0, \kappa)$ enforcing
$\mathcal{H}(x, \pi(x; \kappa); \vartheta, \gamma_0) \ge \widetilde{L}_h w_{\max}$ on
$\mathcal{C}_\zeta = \{x \mid h(x; \vartheta) > -\zeta\}$. -/
def loss2 {n m n_θ : ℕ} {K : Type*}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n_θ))
    (γ₀ : ℝ)
    (π : K → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (κ : K)
    (c₁ c₂ L_tilde_h w_max : ℝ)
    (X_s : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∑ x ∈ X_s,
    relu (sigmoidNegOffset c₁ c₂ (h θ x) *
      (rdtcbfOperator f (h θ) (linearClassK γ₀) x (π κ x) - L_tilde_h * w_max))

/-- Zero-superlevel set volume/area loss $\mathcal{L}_3(\vartheta) =
\mathrm{ReLU}(-\phi(\vartheta) + \phi_0)$ enforcing $\phi(\vartheta) \ge \phi_0$. -/
def loss3Area {n_θ : ℕ}
    (ϕ : EuclideanSpace ℝ (Fin n_θ) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n_θ))
    (ϕ₀ : ℝ) : ℝ :=
  relu (-ϕ θ + ϕ₀)

/-- Initial-set inclusion loss $\mathcal{L}_3(\mathcal{X}_I; \vartheta) =
\sum_{x \in \mathcal{X}_I} \mathrm{ReLU}(-h(x; \vartheta))$ enforcing $h(x; \vartheta) \ge 0$ on
$\mathcal{X}_I$. -/
def loss3Init {n n_θ : ℕ}
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n_θ))
    (X_I : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∑ x ∈ X_I, relu (-h θ x)

/-- Unsafe-sample separation loss $\mathcal{L}_4(\mathcal{X}_u; \vartheta) =
\sum_{x \in \mathcal{X}_u} \mathrm{ReLU}(h(x; \vartheta) + \delta)$ enforcing
$h(x; \vartheta) \le -\delta < 0$ on $\mathcal{X}_u$. -/
def loss4 {n n_θ : ℕ}
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n_θ))
    (δ : ℝ)
    (X_u : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∑ x ∈ X_u, relu (h θ x + δ)

/-- Linear comparison parameter bound loss $\mathcal{L}_5(\gamma_0) =
\mathrm{ReLU}(-\gamma_0 + \gamma_{0,\min}) + \mathrm{ReLU}(\gamma_0 - \gamma_{0,\max})$. -/
def loss5 (γ₀ γ₀_min γ₀_max : ℝ) : ℝ :=
  relu (-γ₀ + γ₀_min) + relu (γ₀ - γ₀_max)

/-- Composite weighted loss $\mathcal{L}(\mathcal{X}_s, \mathcal{X}_u; \vartheta, \gamma_0,
\kappa)$ using the area term $\mathcal{L}_3(\vartheta)$. -/
def totalLoss {n m n_θ : ℕ} {K : Type*}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin n_θ) → ℝ)
    (π : K → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (α₁ α₂ α₃ α₄ α₅ η δ ϕ₀ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max : ℝ)
    (X_s X_u : Finset (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n_θ))
    (γ₀ : ℝ)
    (κ : K) : ℝ :=
  α₁ * loss1 h θ η L_tilde_h X_s +
    α₂ * loss2 f h θ γ₀ π κ c₁ c₂ L_tilde_h w_max X_s +
    α₃ * loss3Area ϕ θ ϕ₀ +
    α₄ * loss4 h θ δ X_u +
    α₅ * loss5 γ₀ γ₀_min γ₀_max

/-- Composite weighted loss using the initial-set inclusion term
$\mathcal{L}_3(\mathcal{X}_I; \vartheta)$. -/
def totalLossInit {n m n_θ : ℕ} {K : Type*}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (π : K → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (α₁ α₂ α₃ α₄ α₅ η δ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max : ℝ)
    (X_s X_u X_I : Finset (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n_θ))
    (γ₀ : ℝ)
    (κ : K) : ℝ :=
  α₁ * loss1 h θ η L_tilde_h X_s +
    α₂ * loss2 f h θ γ₀ π κ c₁ c₂ L_tilde_h w_max X_s +
    α₃ * loss3Init h θ X_I +
    α₄ * loss4 h θ δ X_u +
    α₅ * loss5 γ₀ γ₀_min γ₀_max

lemma loss1_nonneg {n n_θ : ℕ}
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n_θ)) (η L_tilde_h : ℝ)
    (X_s : Finset (EuclideanSpace ℝ (Fin n))) :
    0 ≤ loss1 h θ η L_tilde_h X_s :=
  Finset.sum_nonneg fun _ _ ↦ relu_nonneg _

lemma loss2_nonneg {n m n_θ : ℕ} {K : Type*}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n_θ)) (γ₀ : ℝ)
    (π : K → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (κ : K)
    (c₁ c₂ L_tilde_h w_max : ℝ) (X_s : Finset (EuclideanSpace ℝ (Fin n))) :
    0 ≤ loss2 f h θ γ₀ π κ c₁ c₂ L_tilde_h w_max X_s :=
  Finset.sum_nonneg fun _ _ ↦ relu_nonneg _

lemma loss3Area_nonneg {n_θ : ℕ}
    (ϕ : EuclideanSpace ℝ (Fin n_θ) → ℝ) (θ : EuclideanSpace ℝ (Fin n_θ)) (ϕ₀ : ℝ) :
    0 ≤ loss3Area ϕ θ ϕ₀ :=
  relu_nonneg _

lemma loss3Init_nonneg {n n_θ : ℕ}
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n_θ)) (X_I : Finset (EuclideanSpace ℝ (Fin n))) :
    0 ≤ loss3Init h θ X_I :=
  Finset.sum_nonneg fun _ _ ↦ relu_nonneg _

lemma loss4_nonneg {n n_θ : ℕ}
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n_θ)) (δ : ℝ) (X_u : Finset (EuclideanSpace ℝ (Fin n))) :
    0 ≤ loss4 h θ δ X_u :=
  Finset.sum_nonneg fun _ _ ↦ relu_nonneg _

lemma loss5_nonneg (γ₀ γ₀_min γ₀_max : ℝ) :
    0 ≤ loss5 γ₀ γ₀_min γ₀_max :=
  add_nonneg (relu_nonneg _) (relu_nonneg _)

theorem totalLoss_nonneg {n m n_θ : ℕ} {K : Type*}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin n_θ) → ℝ)
    (π : K → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {α₁ α₂ α₃ α₄ α₅ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) (hα₄ : 0 ≤ α₄) (hα₅ : 0 ≤ α₅)
    (η δ ϕ₀ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max : ℝ)
    (X_s X_u : Finset (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n_θ)) (γ₀ : ℝ) (κ : K) :
    0 ≤ totalLoss f h ϕ π α₁ α₂ α₃ α₄ α₅ η δ ϕ₀ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max
      X_s X_u θ γ₀ κ := by
  unfold totalLoss
  have h1 := mul_nonneg hα₁ (loss1_nonneg h θ η L_tilde_h X_s)
  have h2 := mul_nonneg hα₂ (loss2_nonneg f h θ γ₀ π κ c₁ c₂ L_tilde_h w_max X_s)
  have h3 := mul_nonneg hα₃ (loss3Area_nonneg ϕ θ ϕ₀)
  have h4 := mul_nonneg hα₄ (loss4_nonneg h θ δ X_u)
  have h5 := mul_nonneg hα₅ (loss5_nonneg γ₀ γ₀_min γ₀_max)
  linarith

theorem totalLossInit_nonneg {n m n_θ : ℕ} {K : Type*}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (π : K → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {α₁ α₂ α₃ α₄ α₅ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) (hα₄ : 0 ≤ α₄) (hα₅ : 0 ≤ α₅)
    (η δ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max : ℝ)
    (X_s X_u X_I : Finset (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n_θ)) (γ₀ : ℝ) (κ : K) :
    0 ≤ totalLossInit f h π α₁ α₂ α₃ α₄ α₅ η δ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max
      X_s X_u X_I θ γ₀ κ := by
  unfold totalLossInit
  have h1 := mul_nonneg hα₁ (loss1_nonneg h θ η L_tilde_h X_s)
  have h2 := mul_nonneg hα₂ (loss2_nonneg f h θ γ₀ π κ c₁ c₂ L_tilde_h w_max X_s)
  have h3 := mul_nonneg hα₃ (loss3Init_nonneg h θ X_I)
  have h4 := mul_nonneg hα₄ (loss4_nonneg h θ δ X_u)
  have h5 := mul_nonneg hα₅ (loss5_nonneg γ₀ γ₀_min γ₀_max)
  linarith

/-! ### Component-Level Zero-Loss Implications and Theorem 1 -/

private lemma loss1_eq_zero_imp {n n_θ : ℕ}
    {h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n_θ)} {η L_tilde_h : ℝ}
    {X_s : Finset (EuclideanSpace ℝ (Fin n))}
    (hη : 0 < η) (hL1 : loss1 h θ η L_tilde_h X_s = 0) :
    ∀ x ∈ X_s, 0 ≤ h θ x → ‖fderiv ℝ (h θ) x‖ ≤ L_tilde_h := by
  rw [loss1, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ relu_nonneg _)] at hL1
  intro x hx hnonneg
  have hterm : relu (h θ x + η) * (‖fderiv ℝ (h θ) x‖ - L_tilde_h) ≤ 0 :=
    (relu_eq_zero_iff _).mp (hL1 x hx)
  have hpos : 0 < relu (h θ x + η) := (relu_pos_iff _).mpr (by linarith)
  nlinarith

private lemma loss2_eq_zero_imp {n m n_θ : ℕ} {K : Type*}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n_θ)} {γ₀ : ℝ}
    {π : K → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {κ : K}
    {c₁ c₂ L_tilde_h w_max : ℝ}
    {X_s : Finset (EuclideanSpace ℝ (Fin n))}
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_lt : c₂ < 1 / 2)
    (hL2 : loss2 f h θ γ₀ π κ c₁ c₂ L_tilde_h w_max X_s = 0) :
    ∀ x ∈ X_s, 0 ≤ h θ x →
      L_tilde_h * w_max ≤ rdtcbfOperator f (h θ) (linearClassK γ₀) x (π κ x) := by
  rw [loss2, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ relu_nonneg _)] at hL2
  intro x hx hnonneg
  have hterm :
      sigmoidNegOffset c₁ c₂ (h θ x) *
        (rdtcbfOperator f (h θ) (linearClassK γ₀) x (π κ x) - L_tilde_h * w_max) ≤ 0 :=
    (relu_eq_zero_iff _).mp (hL2 x hx)
  have hneg : sigmoidNegOffset c₁ c₂ (h θ x) < 0 :=
    sigmoidNegOffset_lt_zero_of_nonneg hc₁ hc₂_pos hc₂_lt hnonneg
  nlinarith

private lemma loss3Area_eq_zero_imp {n_θ : ℕ}
    {ϕ : EuclideanSpace ℝ (Fin n_θ) → ℝ} {θ : EuclideanSpace ℝ (Fin n_θ)} {ϕ₀ : ℝ}
    (hL3 : loss3Area ϕ θ ϕ₀ = 0) :
    ϕ₀ ≤ ϕ θ := by
  have : -ϕ θ + ϕ₀ ≤ 0 := (relu_eq_zero_iff _).mp hL3
  linarith

private lemma loss3Init_eq_zero_imp {n n_θ : ℕ}
    {h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n_θ)} {X_I : Finset (EuclideanSpace ℝ (Fin n))}
    (hL3 : loss3Init h θ X_I = 0) :
    ∀ x ∈ X_I, 0 ≤ h θ x := by
  rw [loss3Init, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ relu_nonneg _)] at hL3
  intro x hx
  have : -h θ x ≤ 0 := (relu_eq_zero_iff _).mp (hL3 x hx)
  linarith

private lemma loss4_eq_zero_imp {n n_θ : ℕ}
    {h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n_θ)} {δ : ℝ} {X_u : Finset (EuclideanSpace ℝ (Fin n))}
    (hδ : 0 < δ) (hL4 : loss4 h θ δ X_u = 0) :
    ∀ x ∈ X_u, h θ x ≤ -δ ∧ h θ x < 0 := by
  rw [loss4, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ relu_nonneg _)] at hL4
  intro x hx
  have hle : h θ x + δ ≤ 0 := (relu_eq_zero_iff _).mp (hL4 x hx)
  exact ⟨by linarith, by linarith⟩

private lemma loss5_eq_zero_imp {γ₀ γ₀_min γ₀_max : ℝ}
    (hγ_min : 0 < γ₀_min) (hγ_max : γ₀_max ≤ 1)
    (hL5 : loss5 γ₀ γ₀_min γ₀_max = 0) :
    (γ₀_min ≤ γ₀ ∧ γ₀ ≤ γ₀_max) ∧ IsClassKInftyLeId (linearClassK γ₀) := by
  have hdef : loss5 γ₀ γ₀_min γ₀_max = relu (-γ₀ + γ₀_min) + relu (γ₀ - γ₀_max) := rfl
  have h1 : 0 ≤ relu (-γ₀ + γ₀_min) := relu_nonneg _
  have h2 : 0 ≤ relu (γ₀ - γ₀_max) := relu_nonneg _
  have hlo : -γ₀ + γ₀_min ≤ 0 := (relu_eq_zero_iff _).mp (by linarith)
  have hhi : γ₀ - γ₀_max ≤ 0 := (relu_eq_zero_iff _).mp (by linarith)
  have hbounds : γ₀_min ≤ γ₀ ∧ γ₀ ≤ γ₀_max := ⟨by linarith, by linarith⟩
  exact ⟨hbounds, isClassKInftyLeId_linearClassK (by linarith) (by linarith)⟩

/-- **Zero-Loss Sample Validity (Area Variant)**: if all loss weights $\alpha_1, \dots, \alpha_5 >
0$, hyperparameters satisfy $\eta > 0$, $\delta > 0$, $0 < \gamma_{0,\min}$,
$\gamma_{0,\max} \le 1$, $c_1 > 0$, $0 < c_2 < \frac{1}{2}$, and the composite loss
$\mathcal{L}(\mathcal{X}_s, \mathcal{X}_u; \vartheta, \gamma_0, \kappa) = 0$, then:
1. $\gamma_0 \in [\gamma_{0,\min}, \gamma_{0,\max}]$ and $\gamma(r) = \gamma_0 r$ belongs to
   $\mathcal{K}_\infty^{\le \mathrm{id}}$;
2. for all $x \in \mathcal{X}_s$ with $h(x; \vartheta) \ge 0$,
   $\mathcal{H}(x, \pi(x; \kappa); \vartheta, \gamma_0) \ge \widetilde{L}_h w_{\max}$;
3. for all $x \in \mathcal{X}_s$ with $h(x; \vartheta) \ge 0$,
   $\|\nabla_x h(x; \vartheta)\| \le \widetilde{L}_h$;
4. for all $x \in \mathcal{X}_u$, $h(x; \vartheta) \le -\delta < 0$;
5. $\phi(\vartheta) \ge \phi_0$. -/
theorem theorem_zero_loss_valid_on_samples {n m n_θ : ℕ} {K : Type*}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin n_θ) → ℝ)
    (π : K → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {α₁ α₂ α₃ α₄ α₅ η δ ϕ₀ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄) (hα₅ : 0 < α₅)
    (hη : 0 < η) (hδ : 0 < δ)
    (hγ_min : 0 < γ₀_min) (hγ_max : γ₀_max ≤ 1)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_lt : c₂ < 1 / 2)
    (X_s X_u : Finset (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n_θ)) (γ₀ : ℝ) (κ : K)
    (hzero : totalLoss f h ϕ π α₁ α₂ α₃ α₄ α₅ η δ ϕ₀ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max
      X_s X_u θ γ₀ κ = 0) :
    ((γ₀_min ≤ γ₀ ∧ γ₀ ≤ γ₀_max) ∧ IsClassKInftyLeId (linearClassK γ₀)) ∧
      (∀ x ∈ X_s, 0 ≤ h θ x →
        L_tilde_h * w_max ≤ rdtcbfOperator f (h θ) (linearClassK γ₀) x (π κ x)) ∧
      (∀ x ∈ X_s, 0 ≤ h θ x → ‖fderiv ℝ (h θ) x‖ ≤ L_tilde_h) ∧
      (∀ x ∈ X_u, h θ x ≤ -δ ∧ h θ x < 0) ∧
      ϕ₀ ≤ ϕ θ := by
  unfold totalLoss at hzero
  have ht1 := mul_nonneg (le_of_lt hα₁) (loss1_nonneg h θ η L_tilde_h X_s)
  have ht2 := mul_nonneg (le_of_lt hα₂) (loss2_nonneg f h θ γ₀ π κ c₁ c₂ L_tilde_h w_max X_s)
  have ht3 := mul_nonneg (le_of_lt hα₃) (loss3Area_nonneg ϕ θ ϕ₀)
  have ht4 := mul_nonneg (le_of_lt hα₄) (loss4_nonneg h θ δ X_u)
  have ht5 := mul_nonneg (le_of_lt hα₅) (loss5_nonneg γ₀ γ₀_min γ₀_max)
  have hL1 : loss1 h θ η L_tilde_h X_s = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hα₁)
  have hL2 : loss2 f h θ γ₀ π κ c₁ c₂ L_tilde_h w_max X_s = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hα₂)
  have hL3 : loss3Area ϕ θ ϕ₀ = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hα₃)
  have hL4 : loss4 h θ δ X_u = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hα₄)
  have hL5 : loss5 γ₀ γ₀_min γ₀_max = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hα₅)
  exact ⟨loss5_eq_zero_imp hγ_min hγ_max hL5,
    loss2_eq_zero_imp hc₁ hc₂_pos hc₂_lt hL2,
    loss1_eq_zero_imp hη hL1,
    loss4_eq_zero_imp hδ hL4,
    loss3Area_eq_zero_imp hL3⟩

/-- **Zero-Loss Sample Validity (Initial-Set Variant)**: replacing the area loss
$\mathcal{L}_3(\vartheta)$ with $\mathcal{L}_3(\mathcal{X}_I; \vartheta) =
\sum_{x \in \mathcal{X}_I} \mathrm{ReLU}(-h(x; \vartheta))$, a zero composite loss additionally
implies $h(x; \vartheta) \ge 0$ (i.e. $x \in \mathcal{C}$) for all $x \in \mathcal{X}_I$. -/
theorem theorem_zero_lossInit_valid_on_samples {n m n_θ : ℕ} {K : Type*}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (π : K → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {α₁ α₂ α₃ α₄ α₅ η δ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄) (hα₅ : 0 < α₅)
    (hη : 0 < η) (hδ : 0 < δ)
    (hγ_min : 0 < γ₀_min) (hγ_max : γ₀_max ≤ 1)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_lt : c₂ < 1 / 2)
    (X_s X_u X_I : Finset (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n_θ)) (γ₀ : ℝ) (κ : K)
    (hzero : totalLossInit f h π α₁ α₂ α₃ α₄ α₅ η δ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max
      X_s X_u X_I θ γ₀ κ = 0) :
    ((γ₀_min ≤ γ₀ ∧ γ₀ ≤ γ₀_max) ∧ IsClassKInftyLeId (linearClassK γ₀)) ∧
      (∀ x ∈ X_s, 0 ≤ h θ x →
        L_tilde_h * w_max ≤ rdtcbfOperator f (h θ) (linearClassK γ₀) x (π κ x)) ∧
      (∀ x ∈ X_s, 0 ≤ h θ x → ‖fderiv ℝ (h θ) x‖ ≤ L_tilde_h) ∧
      (∀ x ∈ X_u, h θ x ≤ -δ ∧ h θ x < 0) ∧
      (∀ x ∈ X_I, 0 ≤ h θ x) := by
  unfold totalLossInit at hzero
  have ht1 := mul_nonneg (le_of_lt hα₁) (loss1_nonneg h θ η L_tilde_h X_s)
  have ht2 := mul_nonneg (le_of_lt hα₂) (loss2_nonneg f h θ γ₀ π κ c₁ c₂ L_tilde_h w_max X_s)
  have ht3 := mul_nonneg (le_of_lt hα₃) (loss3Init_nonneg h θ X_I)
  have ht4 := mul_nonneg (le_of_lt hα₄) (loss4_nonneg h θ δ X_u)
  have ht5 := mul_nonneg (le_of_lt hα₅) (loss5_nonneg γ₀ γ₀_min γ₀_max)
  have hL1 : loss1 h θ η L_tilde_h X_s = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hα₁)
  have hL2 : loss2 f h θ γ₀ π κ c₁ c₂ L_tilde_h w_max X_s = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hα₂)
  have hL3 : loss3Init h θ X_I = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hα₃)
  have hL4 : loss4 h θ δ X_u = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hα₄)
  have hL5 : loss5 γ₀ γ₀_min γ₀_max = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hα₅)
  exact ⟨loss5_eq_zero_imp hγ_min hγ_max hL5,
    loss2_eq_zero_imp hc₁ hc₂_pos hc₂_lt hL2,
    loss1_eq_zero_imp hη hL1,
    loss4_eq_zero_imp hδ hL4,
    loss3Init_eq_zero_imp hL3⟩

/-! ### Counterexample-Guided Sample Updates -/

/-- Counterexample-guided update of the unsafe sample set
$\mathcal{X}_u \gets \mathcal{X}_u \cup \{x_{\mathrm{ce},\mathrm{safety}}\}$. -/
def cegisAddSafetyCounterexample {n : ℕ}
    (X_u : Finset (EuclideanSpace ℝ (Fin n)))
    (x_ce : EuclideanSpace ℝ (Fin n)) : Finset (EuclideanSpace ℝ (Fin n)) :=
  insert x_ce X_u

/-- Counterexample-guided update of the safe sample set
$\mathcal{X}_s \gets \mathcal{X}_s \cup \{x_{\mathrm{ce},\mathrm{R\text{-}DTCBF}}\}$. -/
def cegisAddRDTCBFCounterexample {n : ℕ}
    (X_s : Finset (EuclideanSpace ℝ (Fin n)))
    (x_ce : EuclideanSpace ℝ (Fin n)) : Finset (EuclideanSpace ℝ (Fin n)) :=
  insert x_ce X_s

lemma subset_cegisAddSafetyCounterexample {n : ℕ}
    (X_u : Finset (EuclideanSpace ℝ (Fin n))) (x_ce : EuclideanSpace ℝ (Fin n)) :
    X_u ⊆ cegisAddSafetyCounterexample X_u x_ce :=
  Finset.subset_insert x_ce X_u

lemma mem_cegisAddSafetyCounterexample_self {n : ℕ}
    (X_u : Finset (EuclideanSpace ℝ (Fin n))) (x_ce : EuclideanSpace ℝ (Fin n)) :
    x_ce ∈ cegisAddSafetyCounterexample X_u x_ce :=
  Finset.mem_insert_self x_ce X_u

lemma subset_cegisAddRDTCBFCounterexample {n : ℕ}
    (X_s : Finset (EuclideanSpace ℝ (Fin n))) (x_ce : EuclideanSpace ℝ (Fin n)) :
    X_s ⊆ cegisAddRDTCBFCounterexample X_s x_ce :=
  Finset.subset_insert x_ce X_s

lemma mem_cegisAddRDTCBFCounterexample_self {n : ℕ}
    (X_s : Finset (EuclideanSpace ℝ (Fin n))) (x_ce : EuclideanSpace ℝ (Fin n)) :
    x_ce ∈ cegisAddRDTCBFCounterexample X_s x_ce :=
  Finset.mem_insert_self x_ce X_s

/-- **Safety Counterexample Elimination**: if a safety counterexample $x_{\mathrm{ce}}$ is
added to $\mathcal{X}_u$, then any subsequent candidate $(\vartheta', \gamma_0', \kappa')$
achieving zero composite loss satisfies $h(x_{\mathrm{ce}}; \vartheta') \le -\delta < 0$,
removing $x_{\mathrm{ce}}$ from the zero-superlevel set $\mathcal{C}(\vartheta')$. -/
theorem cegis_safety_counterexample_eliminated {n m n_θ : ℕ} {K : Type*}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin n_θ) → ℝ)
    (π : K → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {α₁ α₂ α₃ α₄ α₅ η δ ϕ₀ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄) (hα₅ : 0 < α₅)
    (hη : 0 < η) (hδ : 0 < δ)
    (hγ_min : 0 < γ₀_min) (hγ_max : γ₀_max ≤ 1)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_lt : c₂ < 1 / 2)
    (X_s X_u : Finset (EuclideanSpace ℝ (Fin n)))
    (θ' : EuclideanSpace ℝ (Fin n_θ)) (γ₀' : ℝ) (κ' : K)
    {x_ce : EuclideanSpace ℝ (Fin n)}
    (hzero' : totalLoss f h ϕ π α₁ α₂ α₃ α₄ α₅ η δ ϕ₀ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max
      X_s (cegisAddSafetyCounterexample X_u x_ce) θ' γ₀' κ' = 0) :
    h θ' x_ce ≤ -δ ∧ x_ce ∉ zeroSuperlevelSet (h θ') := by
  have hvalid :=
    theorem_zero_loss_valid_on_samples f h ϕ π hα₁ hα₂ hα₃ hα₄ hα₅ hη hδ hγ_min hγ_max
      hc₁ hc₂_pos hc₂_lt X_s (cegisAddSafetyCounterexample X_u x_ce) θ' γ₀' κ' hzero'
  obtain ⟨hle, hlt⟩ := hvalid.2.2.2.1 x_ce (mem_cegisAddSafetyCounterexample_self X_u x_ce)
  exact ⟨hle, not_le.mpr hlt⟩

/-- **R-DTCBF Counterexample Elimination**: if an R-DTCBF counterexample $x_{\mathrm{ce}}$ is
added to $\mathcal{X}_s$, then for any subsequent zero-loss candidate
$(\vartheta', \gamma_0', \kappa')$ with $x_{\mathrm{ce}} \in \mathcal{C}(\vartheta')$, both the
gradient bound $\|\nabla_x h(x_{\mathrm{ce}}; \vartheta')\| \le \widetilde{L}_h$ and the
nominal R-DTCBF margin $\mathcal{H}(x_{\mathrm{ce}}, \pi(x_{\mathrm{ce}}; \kappa'); \vartheta',
\gamma_0') \ge \widetilde{L}_h w_{\max}$ hold at $x_{\mathrm{ce}}$. -/
theorem cegis_rdtcbf_counterexample_eliminated {n m n_θ : ℕ} {K : Type*}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n_θ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin n_θ) → ℝ)
    (π : K → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {α₁ α₂ α₃ α₄ α₅ η δ ϕ₀ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄) (hα₅ : 0 < α₅)
    (hη : 0 < η) (hδ : 0 < δ)
    (hγ_min : 0 < γ₀_min) (hγ_max : γ₀_max ≤ 1)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_lt : c₂ < 1 / 2)
    (X_s X_u : Finset (EuclideanSpace ℝ (Fin n)))
    (θ' : EuclideanSpace ℝ (Fin n_θ)) (γ₀' : ℝ) (κ' : K)
    {x_ce : EuclideanSpace ℝ (Fin n)}
    (hzero' : totalLoss f h ϕ π α₁ α₂ α₃ α₄ α₅ η δ ϕ₀ γ₀_min γ₀_max c₁ c₂ L_tilde_h w_max
      (cegisAddRDTCBFCounterexample X_s x_ce) X_u θ' γ₀' κ' = 0)
    (hce' : x_ce ∈ zeroSuperlevelSet (h θ')) :
    L_tilde_h * w_max ≤ rdtcbfOperator f (h θ') (linearClassK γ₀') x_ce (π κ' x_ce) ∧
      ‖fderiv ℝ (h θ') x_ce‖ ≤ L_tilde_h := by
  have hvalid :=
    theorem_zero_loss_valid_on_samples f h ϕ π hα₁ hα₂ hα₃ hα₄ hα₅ hη hδ hγ_min hγ_max
      hc₁ hc₂_pos hc₂_lt (cegisAddRDTCBFCounterexample X_s x_ce) X_u θ' γ₀' κ' hzero'
  have hx_mem := mem_cegisAddRDTCBFCounterexample_self X_s x_ce
  have hx_nonneg : 0 ≤ h θ' x_ce := mem_zeroSuperlevelSet.mp hce'
  exact ⟨hvalid.2.1 x_ce hx_mem hx_nonneg, hvalid.2.2.1 x_ce hx_mem hx_nonneg⟩

end

end Papers.arxiv_2506_13011
