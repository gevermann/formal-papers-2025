module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finley Devlin, Jaron Sanders, "Dropout
   Neural Network Training Viewed from a Percolation Perspective", arXiv:2512.13853 (v3),
   https://arxiv.org/abs/2512.13853v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.ParameterSpace
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Deep Feedforward Neural Networks, Connectivity Digraphs, and Dropout SGD

This module formalizes Sections 2.1–2.2
and the foundational input-independence theorem Lemma 4.7 of Finley
Devlin and Jaron Sanders, *Dropout Neural Network Training Viewed from a Percolation Perspective*
(`arXiv:2512.13853v3`).

## Main declarations

- `Papers.arxiv_2512_13853.Architecture`, `Papers.arxiv_2512_13853.constWidthArch`,
  `Papers.arxiv_2512_13853.IsDeep`, `Papers.arxiv_2512_13853.IsShallow`: feedforward neural
  network architectures with $L$ hidden layers ($L + 2$ total layers) and layerwise activations.
- `Papers.arxiv_2512_13853.NetworkParams`, `Papers.arxiv_2512_13853.hadamard`,
  `Papers.arxiv_2512_13853.IsBinaryFilter`, `Papers.arxiv_2512_13853.toEuclidean`,
  `Papers.arxiv_2512_13853.toEuclideanCLM`, `Papers.arxiv_2512_13853.paramNorm`,
  `Papers.arxiv_2512_13853.paramNorm_hadamard_le`, `Papers.arxiv_2512_13853.paramGrad`,
  `Papers.arxiv_2512_13853.hadamard_paramGrad_comp`: parameter space $\mathcal{W}$ built directly
  on `NeuralNetwork.AffineLayer`, Hadamard filtering $f \odot w$, Euclidean norm contraction under
  $\{0, 1\}$-valued filters, Riesz gradient $\nabla R$, and the self-adjoint Hadamard chain rule
  $f \odot \nabla \Phi(f \odot w) = \nabla_w [\Phi(f \odot w)]$.
- `Papers.arxiv_2512_13853.layerMap`, `Papers.arxiv_2512_13853.evalUpTo`,
  `Papers.arxiv_2512_13853.eval`: single-layer evaluation via `NeuralNetwork.multidimAct` and
  `NeuralNetwork.AffineLayer.eval`, prefix evaluation $F_\ell(x, w)$, and full feedforward
  evaluation $F(x, w)$.
- `Papers.arxiv_2512_13853.Neuron`, `Papers.arxiv_2512_13853.connectivityDigraph`,
  `Papers.arxiv_2512_13853.IsReachableAt`,
  `Papers.arxiv_2512_13853.isReachableAt_iff_reflTransGen`,
  `Papers.arxiv_2512_13853.connectedOutputs`: neural network connectivity digraph
  $G(F(\cdot, w))$ on `Digraph` and reachable output set $\mathcal{C}(G(F(\cdot, w)))$.
- `eval_eq_eval_zero_of_connectedOutputs_empty`: Lemma 4.7, proving that if
  $\mathcal{C}(G(F(\cdot, w))) = \emptyset$, then
  $F(x, w) = F(0, w)$ for all $x \in \mathcal{X}$.
- `Papers.arxiv_2512_13853.HasBoundedSecondMoment`,
  `Papers.arxiv_2512_13853.IsUnbiasedGradientEstimator`,
  `Papers.arxiv_2512_13853.IsSGDStepSize`, `Papers.arxiv_2512_13853.IsSGDProcess`,
  `Papers.arxiv_2512_13853.sgdStep`, `Papers.arxiv_2512_13853.sgdIter`,
  `Papers.arxiv_2512_13853.dropoutSgdStep`, `Papers.arxiv_2512_13853.dropoutSgdIter`,
  `Papers.arxiv_2512_13853.HasZeroUpdatesOnNoPath`,
  `Papers.arxiv_2512_13853.HasZeroUpdatesOnNoPathAE`,
  `Papers.arxiv_2512_13853.pathEvent`:
  stochastic gradient descent, Assumptions 2.4–2.5, dropout SGD, and Assumption 4.2.

## Source correspondence

- `background.tex`:
  `\label{chapter:preliminaries}`, `\label{def:2:dropout_sgd}`.
- `breakdown_dropout.tex`:
  `\label{ass:4:zero_updates}`, `\label{lemma:4:no_path}`.
- `remaining_proofs.tex`:
  proof of `\label{lemma:4:no_path}` (lines 527–560).

## Formalization notes

- **`background.tex:54` (`\label{def:2:NN_connec}`, Definition 2.2) & `fig:2:nncongraph`**:
  The edge criterion printed as `[A_\ell]_{ij} \neq 0` has a layer-index shift (no $A_0$ exists
  at $\ell = 0$) and reversed matrix indices relative to matrix multiplication $A_{\ell + 1} x$,
  where row $j$ of $A_{\ell + 1}$ receives column $i$ from layer $\ell$ (used in the proof of
  `\label{lemma:4:no_path}`, `remaining_proofs.tex:536,542`). Here `connectivityDigraph` uses the
  intended condition `(w ℓ).weight j i ≠ 0` ($[A_{\ell + 1}]_{j, i} \neq 0$); see
  `Papers/arxiv_2512_13853/README.md` (`## Formalization Notes`) and
  `Papers/arxiv_2512_13853/Errata.lean`.
-/

public section

namespace Papers.arxiv_2512_13853

open scoped BigOperators
open MeasureTheory Filter NeuralNetwork

/-! ### Section 2.1: Deep Feedforward Neural Networks and Parameter Space -/

/-- Architecture of a feedforward neural network with $L$ hidden layers ($L + 2$ total layers
indexed $0, \dots, L + 1$), specifying the number of neurons $W_\ell$ in each layer and the real
activation function $\sigma_\ell : \mathbb{R} \to \mathbb{R}$ at each non-input layer. -/
structure Architecture (L : ℕ) where
  /-- Layer width profile $\ell \mapsto W_\ell$ for $\ell \in \{0, \dots, L + 1\}$. -/
  width : Fin (L + 2) → ℕ
  /-- Activation function $\sigma_\ell : \mathbb{R} \to \mathbb{R}$ for each non-input layer
  $\ell \in \{1, \dots, L + 1\}$. -/
  activation : Fin (L + 1) → ℝ → ℝ

/-- Constant-width feedforward architecture with $L$ hidden layers and width $W_\ell = W$ across
all layers $\ell \in \{0, \dots, L + 1\}$. -/
abbrev constWidthArch (L W : ℕ) (σ : Fin (L + 1) → ℝ → ℝ) : Architecture L where
  width _ := W
  activation := σ

@[simp]
lemma constWidthArch_width (L W : ℕ) (σ : Fin (L + 1) → ℝ → ℝ) (ℓ : Fin (L + 2)) :
    (constWidthArch L W σ).width ℓ = W := by
  rfl

@[simp]
lemma constWidthArch_activation (L W : ℕ) (σ : Fin (L + 1) → ℝ → ℝ) (ℓ : Fin (L + 1)) :
    (constWidthArch L W σ).activation ℓ = σ ℓ := by
  rfl

/-- A feedforward neural network with $L$ hidden layers is deep if $L > 1$. -/
def IsDeep (L : ℕ) : Prop :=
  1 < L

@[simp]
lemma isDeep_iff (L : ℕ) : IsDeep L ↔ 1 < L := by
  rfl

/-- A feedforward neural network with $L$ hidden layers is shallow if $L = 1$. -/
def IsShallow (L : ℕ) : Prop :=
  L = 1

@[simp]
lemma isShallow_iff (L : ℕ) : IsShallow L ↔ L = 1 := by
  rfl

/-- Full parameter space $\mathcal{W} = \mathcal{W}_1 \times \dots \times \mathcal{W}_{L + 1}$ of a
feedforward neural network with architecture `arch`, represented as a tuple of canonical
`NeuralNetwork.AffineLayer` layers. -/
abbrev NetworkParams {L : ℕ} (arch : Architecture L) : Type :=
  ∀ ℓ : Fin (L + 1), AffineLayer (arch.width ℓ.castSucc) (arch.width ℓ.succ)

/-- Componentwise Hadamard product $f \odot w$ on the full parameter space $\mathcal{W}$. -/
def hadamard {L : ℕ} {arch : Architecture L} (f w : NetworkParams arch) : NetworkParams arch :=
  fun ℓ ↦ (f ℓ).hadamard (w ℓ)

lemma hadamard_def {L : ℕ} {arch : Architecture L} (f w : NetworkParams arch) :
    hadamard f w = fun ℓ ↦ (f ℓ).hadamard (w ℓ) := by
  rfl

@[simp]
lemma hadamard_apply {L : ℕ} {arch : Architecture L} (f w : NetworkParams arch)
    (ℓ : Fin (L + 1)) :
    hadamard f w ℓ = (f ℓ).hadamard (w ℓ) := by
  rfl

lemma hadamard_apply_weight {L : ℕ} {arch : Architecture L} (f w : NetworkParams arch)
    (ℓ : Fin (L + 1)) (j : Fin (arch.width ℓ.succ)) (i : Fin (arch.width ℓ.castSucc)) :
    (hadamard f w ℓ).weight j i = (f ℓ).weight j i * (w ℓ).weight j i := by
  simp [hadamard]

lemma hadamard_apply_bias {L : ℕ} {arch : Architecture L} (f w : NetworkParams arch)
    (ℓ : Fin (L + 1)) (j : Fin (arch.width ℓ.succ)) :
    (hadamard f w ℓ).bias j = (f ℓ).bias j * (w ℓ).bias j := by
  simp [hadamard]

@[simp]
lemma hadamard_zero_right {L : ℕ} {arch : Architecture L} (f : NetworkParams arch) :
    hadamard f 0 = 0 := by
  ext ℓ j i <;> simp

@[simp]
lemma hadamard_zero_left {L : ℕ} {arch : Architecture L} (w : NetworkParams arch) :
    hadamard 0 w = 0 := by
  ext ℓ j i <;> simp

lemma hadamard_comm {L : ℕ} {arch : Architecture L} (f w : NetworkParams arch) :
    hadamard f w = hadamard w f := by
  ext ℓ j i <;> simp [mul_comm]

lemma hadamard_assoc {L : ℕ} {arch : Architecture L} (a b c : NetworkParams arch) :
    hadamard (hadamard a b) c = hadamard a (hadamard b c) := by
  ext ℓ j i <;> simp [mul_assoc]

lemma hadamard_smul_right {L : ℕ} {arch : Architecture L} (c : ℝ) (f w : NetworkParams arch) :
    hadamard f (c • w) = c • hadamard f w := by
  ext ℓ j i <;> simp [mul_left_comm]

lemma hadamard_add_right {L : ℕ} {arch : Architecture L} (f u v : NetworkParams arch) :
    hadamard f (u + v) = hadamard f u + hadamard f v := by
  ext ℓ j i <;> simp [mul_add]

/-- Joint continuity of componentwise Hadamard multiplication on `NetworkParams arch`. -/
theorem continuous_hadamard {L : ℕ} {arch : Architecture L} :
    Continuous (fun p : NetworkParams arch × NetworkParams arch ↦ hadamard p.1 p.2) := by
  refine continuous_pi fun ℓ ↦ ?_
  have hPair : Continuous fun p : NetworkParams arch × NetworkParams arch ↦ (p.1 ℓ, p.2 ℓ) :=
    ((continuous_apply ℓ).comp continuous_fst).prodMk ((continuous_apply ℓ).comp continuous_snd)
  exact AffineLayer.continuous_hadamard.comp hPair

/-- Continuous linear map $w \mapsto f \odot w$ induced by a fixed filter vector $f$. -/
def hadamardCLM {L : ℕ} {arch : Architecture L} (f : NetworkParams arch) :
    NetworkParams arch →L[ℝ] NetworkParams arch where
  toFun := hadamard f
  map_add' := hadamard_add_right f
  map_smul' c w := hadamard_smul_right c f w
  cont := continuous_hadamard.comp (continuous_const.prodMk continuous_id)

@[simp]
lemma hadamardCLM_apply {L : ℕ} {arch : Architecture L} (f w : NetworkParams arch) :
    hadamardCLM f w = hadamard f w := by
  rfl

/-- A parameter vector $f \in \mathcal{W}$ is a $\{0, 1\}$-valued filter vector if every weight and
bias entry belongs to $\{0, 1\}$. -/
def IsBinaryFilter {L : ℕ} {arch : Architecture L} (f : NetworkParams arch) : Prop :=
  (∀ ℓ j i, (f ℓ).weight j i = 0 ∨ (f ℓ).weight j i = 1) ∧
    (∀ ℓ j, (f ℓ).bias j = 0 ∨ (f ℓ).bias j = 1)

@[simp]
lemma isBinaryFilter_iff {L : ℕ} {arch : Architecture L} (f : NetworkParams arch) :
    IsBinaryFilter f ↔
      (∀ ℓ j i, (f ℓ).weight j i = 0 ∨ (f ℓ).weight j i = 1) ∧
        (∀ ℓ j, (f ℓ).bias j = 0 ∨ (f ℓ).bias j = 1) := by
  rfl

lemma isBinaryFilter_zero {L : ℕ} {arch : Architecture L} :
    IsBinaryFilter (0 : NetworkParams arch) :=
  ⟨fun _ _ _ ↦ Or.inl rfl, fun _ _ ↦ Or.inl rfl⟩

lemma isClosed_isBinaryFilter {L : ℕ} (arch : Architecture L) :
    IsClosed { f : NetworkParams arch | IsBinaryFilter f } := by
  have hEq : { f : NetworkParams arch | IsBinaryFilter f } =
      (⋂ (ℓ : Fin (L + 1)) (j : Fin (arch.width ℓ.succ)) (i : Fin (arch.width ℓ.castSucc)),
        { f : NetworkParams arch | (f ℓ).weight j i = 0 } ∪
          { f : NetworkParams arch | (f ℓ).weight j i = 1 }) ∩
      (⋂ (ℓ : Fin (L + 1)) (j : Fin (arch.width ℓ.succ)),
        { f : NetworkParams arch | (f ℓ).bias j = 0 } ∪
          { f : NetworkParams arch | (f ℓ).bias j = 1 }) := by
    ext f
    simp [IsBinaryFilter]
  rw [hEq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun ℓ ↦ isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ ?_
    have hc : Continuous (fun f : NetworkParams arch ↦ (f ℓ).weight j i) :=
      (continuous_apply i).comp
        ((continuous_apply j).comp (AffineLayer.continuous_weight.comp (continuous_apply ℓ)))
    exact (isClosed_eq hc continuous_const).union (isClosed_eq hc continuous_const)
  · refine isClosed_iInter fun ℓ ↦ isClosed_iInter fun j ↦ ?_
    have hc : Continuous (fun f : NetworkParams arch ↦ (f ℓ).bias j) :=
      (continuous_apply j).comp (AffineLayer.continuous_bias.comp (continuous_apply ℓ))
    exact (isClosed_eq hc continuous_const).union (isClosed_eq hc continuous_const)

lemma measurableSet_isBinaryFilter {L : ℕ} (arch : Architecture L) :
    MeasurableSet { f : NetworkParams arch | IsBinaryFilter f } :=
  (isClosed_isBinaryFilter arch).measurableSet

/-- Flat coordinate index type for the parameter space $\mathcal{W}$ of a feedforward network. -/
abbrev ParamIndex {L : ℕ} (arch : Architecture L) : Type :=
  Σ ℓ : Fin (L + 1),
    (Fin (arch.width ℓ.succ) × Fin (arch.width ℓ.castSucc)) ⊕ Fin (arch.width ℓ.succ)

/-- Canonical linear equivalence between `NetworkParams arch` and the finite-dimensional Euclidean
space `EuclideanSpace ℝ (ParamIndex arch)`. -/
noncomputable def toEuclidean {L : ℕ} (arch : Architecture L) :
    NetworkParams arch ≃ₗ[ℝ] EuclideanSpace ℝ (ParamIndex arch) where
  toFun w := (WithLp.equiv 2 (ParamIndex arch → ℝ)).symm fun idx ↦
    match idx with
    | ⟨ℓ, Sum.inl (j, i)⟩ => (w ℓ).weight j i
    | ⟨ℓ, Sum.inr j⟩ => (w ℓ).bias j
  invFun v ℓ :=
    { weight := fun j i ↦ WithLp.equiv 2 (ParamIndex arch → ℝ) v ⟨ℓ, Sum.inl (j, i)⟩
      bias := fun j ↦ WithLp.equiv 2 (ParamIndex arch → ℝ) v ⟨ℓ, Sum.inr j⟩ }
  map_add' _ _ := by
    ext ⟨ℓ, x⟩
    cases x <;> rfl
  map_smul' _ _ := by
    ext ⟨ℓ, x⟩
    cases x <;> rfl
  left_inv _ := by
    ext ℓ j i <;> rfl
  right_inv _ := by
    ext ⟨ℓ, x⟩
    cases x <;> rfl

@[simp]
lemma toEuclidean_ofLp_inl {L : ℕ} (arch : Architecture L) (w : NetworkParams arch)
    (ℓ : Fin (L + 1)) (j : Fin (arch.width ℓ.succ)) (i : Fin (arch.width ℓ.castSucc)) :
    (toEuclidean arch w).ofLp ⟨ℓ, Sum.inl (j, i)⟩ = (w ℓ).weight j i := by
  rfl

@[simp]
lemma toEuclidean_ofLp_inr {L : ℕ} (arch : Architecture L) (w : NetworkParams arch)
    (ℓ : Fin (L + 1)) (j : Fin (arch.width ℓ.succ)) :
    (toEuclidean arch w).ofLp ⟨ℓ, Sum.inr j⟩ = (w ℓ).bias j := by
  rfl

/-- Continuous linear equivalence between `NetworkParams arch` and
`EuclideanSpace ℝ (ParamIndex arch)`. -/
noncomputable def toEuclideanCLM {L : ℕ} (arch : Architecture L) :
    NetworkParams arch ≃L[ℝ] EuclideanSpace ℝ (ParamIndex arch) where
  toLinearEquiv := toEuclidean arch
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : ParamIndex arch ↦ ℝ)).comp (continuous_pi ?_)
    rintro ⟨ℓ, ⟨j, i⟩ | j⟩
    · exact (continuous_apply i).comp
        ((continuous_apply j).comp (AffineLayer.continuous_weight.comp (continuous_apply ℓ)))
    · exact (continuous_apply j).comp (AffineLayer.continuous_bias.comp (continuous_apply ℓ))
  continuous_invFun := by
    refine continuous_pi fun ℓ ↦ AffineLayer.continuous_mk ?_ ?_
    · refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
      exact (continuous_apply ⟨ℓ, Sum.inl (j, i)⟩).comp
        (PiLp.continuous_ofLp 2 (fun _ : ParamIndex arch ↦ ℝ))
    · refine continuous_pi fun j ↦ ?_
      exact (continuous_apply ⟨ℓ, Sum.inr j⟩).comp
        (PiLp.continuous_ofLp 2 (fun _ : ParamIndex arch ↦ ℝ))

@[simp]
lemma coe_toEuclideanCLM {L : ℕ} (arch : Architecture L) :
    ⇑(toEuclideanCLM arch) = ⇑(toEuclidean arch) := by
  rfl

@[simp]
lemma coe_toEuclideanCLM_symm {L : ℕ} (arch : Architecture L) :
    ⇑(toEuclideanCLM arch).symm = ⇑(toEuclidean arch).symm := by
  rfl

/-- Euclidean ($L^2$) norm $\lVert w \rVert$ on the parameter space $\mathcal{W}$. -/
noncomputable def paramNorm {L : ℕ} {arch : Architecture L} (w : NetworkParams arch) : ℝ :=
  ‖toEuclidean arch w‖

lemma paramNorm_def {L : ℕ} {arch : Architecture L} (w : NetworkParams arch) :
    paramNorm w = ‖toEuclidean arch w‖ := by
  rfl

/-- Continuity of the Euclidean parameter norm `paramNorm`. -/
theorem continuous_paramNorm {L : ℕ} {arch : Architecture L} :
    Continuous (paramNorm (arch := arch)) :=
  continuous_norm.comp (toEuclideanCLM arch).continuous

/-- Borel measurability of the Euclidean parameter norm `paramNorm`. -/
theorem measurable_paramNorm {L : ℕ} {arch : Architecture L} :
    Measurable (paramNorm (arch := arch)) :=
  continuous_paramNorm.measurable

@[simp]
lemma paramNorm_zero {L : ℕ} {arch : Architecture L} :
    paramNorm (0 : NetworkParams arch) = 0 := by
  simp [paramNorm]

lemma paramNorm_nonneg {L : ℕ} {arch : Architecture L} (w : NetworkParams arch) :
    0 ≤ paramNorm w :=
  norm_nonneg _

lemma paramNorm_smul {L : ℕ} {arch : Architecture L} (c : ℝ) (w : NetworkParams arch) :
    paramNorm (c • w) = |c| * paramNorm w := by
  simp [paramNorm, norm_smul]

lemma paramNorm_neg {L : ℕ} {arch : Architecture L} (w : NetworkParams arch) :
    paramNorm (-w) = paramNorm w := by
  simp [paramNorm]

lemma paramNorm_add_le {L : ℕ} {arch : Architecture L} (u v : NetworkParams arch) :
    paramNorm (u + v) ≤ paramNorm u + paramNorm v := by
  simpa [paramNorm, map_add] using norm_add_le (toEuclidean arch u) (toEuclidean arch v)

lemma paramNorm_sub_le {L : ℕ} {arch : Architecture L} (u v : NetworkParams arch) :
    paramNorm (u - v) ≤ paramNorm u + paramNorm v := by
  simpa [paramNorm, map_sub] using norm_sub_le (toEuclidean arch u) (toEuclidean arch v)

lemma paramNorm_sum_le {L : ℕ} {arch : Architecture L} {ι : Type*} (s : Finset ι)
    (v : ι → NetworkParams arch) :
    paramNorm (∑ t ∈ s, v t) ≤ ∑ t ∈ s, paramNorm (v t) := by
  simpa [paramNorm, map_sum] using norm_sum_le s fun t ↦ toEuclidean arch (v t)

/-- Filtering a parameter vector by a $\{0, 1\}$-valued filter does not increase its Euclidean
norm: $\lVert f \odot v \rVert \le \lVert v \rVert$. -/
theorem paramNorm_hadamard_le {L : ℕ} {arch : Architecture L} {f : NetworkParams arch}
    (hf : IsBinaryFilter f) (v : NetworkParams arch) :
    paramNorm (hadamard f v) ≤ paramNorm v := by
  rw [paramNorm, paramNorm, ← Real.sqrt_sq (norm_nonneg (toEuclidean arch (hadamard f v))),
    ← Real.sqrt_sq (norm_nonneg (toEuclidean arch v))]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  rcases idx with ⟨ℓ, ⟨j, i⟩ | j⟩
  · simp only [toEuclidean_ofLp_inl, hadamard_apply_weight]
    rcases hf.1 ℓ j i with h0 | h1
    · rw [h0, zero_mul, norm_zero, sq, zero_mul]
      positivity
    · rw [h1, one_mul]
  · simp only [toEuclidean_ofLp_inr, hadamard_apply_bias]
    rcases hf.2 ℓ j with h0 | h1
    · rw [h0, zero_mul, norm_zero, sq, zero_mul]
      positivity
    · rw [h1, one_mul]

/-- Euclidean Riesz gradient $\nabla R(w) \in \mathcal{W}$ of a scalar objective
$R : \mathcal{W} \to \mathbb{R}$, computed via the Fréchet derivative on
`EuclideanSpace ℝ (ParamIndex arch)`. -/
noncomputable def paramGrad {L : ℕ} (arch : Architecture L)
    (R : NetworkParams arch → ℝ) (w : NetworkParams arch) : NetworkParams arch :=
  (toEuclidean arch).symm
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (ParamIndex arch))).symm
      (fderiv ℝ (R ∘ (toEuclideanCLM arch).symm) (toEuclidean arch w)))

lemma paramGrad_def {L : ℕ} (arch : Architecture L)
    (R : NetworkParams arch → ℝ) (w : NetworkParams arch) :
    paramGrad arch R w =
      (toEuclidean arch).symm
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (ParamIndex arch))).symm
          (fderiv ℝ (R ∘ (toEuclideanCLM arch).symm) (toEuclidean arch w))) := by
  rfl

/-- The Euclidean parameter gradient of a constant scalar function vanishes identically. -/
@[simp]
theorem paramGrad_const {L : ℕ} (arch : Architecture L) (c : ℝ) (w : NetworkParams arch) :
    paramGrad arch (fun _ ↦ c) w = 0 := by
  unfold paramGrad
  have hConst : ((fun _ : NetworkParams arch ↦ c) ∘ ⇑(toEuclideanCLM arch).symm) = fun _ ↦ c := rfl
  rw [hConst, fderiv_const_apply]
  simp

private lemma inner_toEuclidean_hadamard {L : ℕ} {arch : Architecture L}
    (f u v : NetworkParams arch) :
    inner ℝ (toEuclidean arch (hadamard f u)) (toEuclidean arch v) =
      inner ℝ (toEuclidean arch u) (toEuclidean arch (hadamard f v)) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rcases idx with ⟨ℓ, ⟨j, i⟩ | j⟩ <;> simp <;> ring

/-- Self-adjoint Hadamard chain rule for `paramGrad`: if $\Phi : \mathcal{W} \to \mathbb{R}$ is
Fréchet differentiable at $f \odot w$ (transported to `EuclideanSpace`), then
$f \odot \nabla \Phi(f \odot w) = \nabla_w [\Phi(f \odot w)]$. -/
theorem hadamard_paramGrad_comp {L : ℕ} (arch : Architecture L)
    (f w : NetworkParams arch) {Φ : NetworkParams arch → ℝ}
    (hΦ : DifferentiableAt ℝ (Φ ∘ (toEuclideanCLM arch).symm) (toEuclidean arch (hadamard f w))) :
    hadamard f (paramGrad arch Φ (hadamard f w)) =
      paramGrad arch (fun w' ↦ Φ (hadamard f w')) w := by
  let Df : EuclideanSpace ℝ (ParamIndex arch) →L[ℝ] EuclideanSpace ℝ (ParamIndex arch) :=
    (toEuclideanCLM arch).toContinuousLinearMap.comp
      ((hadamardCLM f).comp (toEuclideanCLM arch).symm.toContinuousLinearMap)
  have hDf_apply : ∀ w' : NetworkParams arch, Df (toEuclidean arch w') =
      toEuclidean arch (hadamard f w') := fun w' ↦ by
    simp [Df]
  have hCompEq : ((fun w' ↦ Φ (hadamard f w')) ∘ (toEuclideanCLM arch).symm) =
      (Φ ∘ (toEuclideanCLM arch).symm) ∘ Df := by
    ext y
    simp [Df]
  have hDiffPoint : DifferentiableAt ℝ (Φ ∘ (toEuclideanCLM arch).symm)
      (Df (toEuclidean arch w)) := by
    rwa [hDf_apply w]
  have hFDeriv :
      fderiv ℝ ((fun w' ↦ Φ (hadamard f w')) ∘ (toEuclideanCLM arch).symm) (toEuclidean arch w) =
        (fderiv ℝ (Φ ∘ (toEuclideanCLM arch).symm) (toEuclidean arch (hadamard f w))).comp Df := by
    rw [hCompEq, fderiv_comp (toEuclidean arch w) hDiffPoint Df.differentiableAt,
      Df.fderiv, hDf_apply w]
  set gradU : EuclideanSpace ℝ (ParamIndex arch) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (ParamIndex arch))).symm
      (fderiv ℝ (Φ ∘ (toEuclideanCLM arch).symm) (toEuclidean arch (hadamard f w)))
  have hDualEq :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (ParamIndex arch))
        (toEuclidean arch (hadamard f ((toEuclidean arch).symm gradU))) =
        (fderiv ℝ (Φ ∘ (toEuclideanCLM arch).symm)
          (toEuclidean arch (hadamard f w))).comp Df := by
    ext y
    rw [InnerProductSpace.toDual_apply_apply]
    have hSym := inner_toEuclidean_hadamard f ((toEuclidean arch).symm gradU)
      ((toEuclidean arch).symm y)
    simp only [LinearEquiv.apply_symm_apply] at hSym
    rw [hSym]
    have hDfY : toEuclidean arch (hadamard f ((toEuclidean arch).symm y)) = Df y := by
      simp [Df]
    rw [hDfY, ← InnerProductSpace.toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [paramGrad, paramGrad, hFDeriv, ← hDualEq, LinearIsometryEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-! ### Section 2.1: Feedforward Network Evaluation -/

/-- Single-layer neural network map $\sigma_\ell \circ S_\ell : \mathbb{R}^{W_{\ell - 1}} \to
\mathbb{R}^{W_\ell}$ built from `NeuralNetwork.multidimAct` and `NeuralNetwork.AffineLayer.eval`. -/
def layerMap {W_in W_out : ℕ} (σ : ℝ → ℝ) (p : AffineLayer W_in W_out) (x : Fin W_in → ℝ) :
    Fin W_out → ℝ :=
  multidimAct σ (p.eval x)

lemma layerMap_def {W_in W_out : ℕ} (σ : ℝ → ℝ) (p : AffineLayer W_in W_out)
    (x : Fin W_in → ℝ) :
    layerMap σ p x = multidimAct σ (p.eval x) := by
  rfl

@[simp]
lemma layerMap_apply {W_in W_out : ℕ} (σ : ℝ → ℝ) (p : AffineLayer W_in W_out)
    (x : Fin W_in → ℝ) (j : Fin W_out) :
    layerMap σ p x j = σ ((∑ i : Fin W_in, p.weight j i * x i) + p.bias j) := by
  rfl

/-- Partial evaluation $F_\ell(x, w)$ of a deep feedforward neural network up to layer
$\ell \in \{0, \dots, L + 1\}$. -/
def evalUpTo {L : ℕ} (arch : Architecture L) (w : NetworkParams arch) :
    (ℓ : Fin (L + 2)) → (Fin (arch.width 0) → ℝ) → (Fin (arch.width ℓ) → ℝ) :=
  Fin.induction
    (fun x ↦ x)
    (fun ℓ prev x ↦ layerMap (arch.activation ℓ) (w ℓ) (prev x))

@[simp]
lemma evalUpTo_zero {L : ℕ} (arch : Architecture L) (w : NetworkParams arch)
    (x : Fin (arch.width 0) → ℝ) :
    evalUpTo arch w 0 x = x := by
  rfl

@[simp]
lemma evalUpTo_succ {L : ℕ} (arch : Architecture L) (w : NetworkParams arch)
    (ℓ : Fin (L + 1)) (x : Fin (arch.width 0) → ℝ) :
    evalUpTo arch w ℓ.succ x =
      layerMap (arch.activation ℓ) (w ℓ) (evalUpTo arch w ℓ.castSucc x) := by
  unfold evalUpTo
  rw [Fin.induction_succ]

/-- Deep feedforward neural network model
$F(x, w) = (\sigma_{L + 1} \circ S_{L + 1} \circ \dots \circ \sigma_1 \circ S_1)(x)$. -/
def eval {L : ℕ} (arch : Architecture L) (w : NetworkParams arch)
    (x : Fin (arch.width 0) → ℝ) : Fin (arch.width (Fin.last (L + 1))) → ℝ :=
  evalUpTo arch w (Fin.last (L + 1)) x

lemma eval_def {L : ℕ} (arch : Architecture L) (w : NetworkParams arch)
    (x : Fin (arch.width 0) → ℝ) :
    eval arch w x = evalUpTo arch w (Fin.last (L + 1)) x := by
  rfl

/-! ### Section 2.1 & Lemma 4.7: Connectivity Digraph and Input Independence -/

/-- A neuron $(i, \ell)$ in a feedforward neural network with architecture `arch`, consisting of a
layer index $\ell \in \{0, \dots, L + 1\}$ and a neuron index $i \in \{1, \dots, W_\ell\}$. -/
abbrev Neuron {L : ℕ} (arch : Architecture L) : Type :=
  Σ ℓ : Fin (L + 2), Fin (arch.width ℓ)

/-- Canonical neural network connectivity digraph $G(F(\cdot, w)) = (V, E)$, with vertex type
`Neuron arch` and a directed edge from neuron $i$ in
layer $\ell$ to neuron $j$ in layer $\ell + 1$ whenever $[A_{\ell + 1}]_{j, i} \neq 0$. -/
def connectivityDigraph {L : ℕ} (arch : Architecture L) (w : NetworkParams arch) :
    Digraph (Neuron arch) where
  Adj u v :=
    ∃ (ℓ : Fin (L + 1)) (i : Fin (arch.width ℓ.castSucc)) (j : Fin (arch.width ℓ.succ)),
      u = ⟨ℓ.castSucc, i⟩ ∧ v = ⟨ℓ.succ, j⟩ ∧ (w ℓ).weight j i ≠ 0

@[simp]
lemma connectivityDigraph_adj {L : ℕ} (arch : Architecture L) (w : NetworkParams arch)
    (u v : Neuron arch) :
    (connectivityDigraph arch w).Adj u v ↔
      ∃ (ℓ : Fin (L + 1)) (i : Fin (arch.width ℓ.castSucc)) (j : Fin (arch.width ℓ.succ)),
        u = ⟨ℓ.castSucc, i⟩ ∧ v = ⟨ℓ.succ, j⟩ ∧ (w ℓ).weight j i ≠ 0 := by
  rfl

/-- Reachability predicate $\mathcal{C}_\ell$ for neurons in layer $\ell \in \{0, \dots, L + 1\}$:
a neuron $(j, \ell)$ is reachable from the input layer $\ell = 0$ in $G(F(\cdot, w))$ if and only if
there is a directed path of non-zero weights from some input neuron $(i_0, 0)$ to $(j, \ell)$. -/
def IsReachableAt {L : ℕ} (arch : Architecture L) (w : NetworkParams arch) :
    (ℓ : Fin (L + 2)) → Fin (arch.width ℓ) → Prop :=
  Fin.induction
    (fun _ ↦ True)
    (fun ℓ prev j ↦ ∃ i : Fin (arch.width ℓ.castSucc), prev i ∧ (w ℓ).weight j i ≠ 0)

@[simp]
lemma isReachableAt_zero {L : ℕ} (arch : Architecture L) (w : NetworkParams arch)
    (i : Fin (arch.width 0)) :
    IsReachableAt arch w 0 i := by
  trivial

@[simp]
lemma isReachableAt_succ {L : ℕ} (arch : Architecture L) (w : NetworkParams arch)
    (ℓ : Fin (L + 1)) (j : Fin (arch.width ℓ.succ)) :
    IsReachableAt arch w ℓ.succ j ↔
      ∃ i : Fin (arch.width ℓ.castSucc),
        IsReachableAt arch w ℓ.castSucc i ∧ (w ℓ).weight j i ≠ 0 := by
  unfold IsReachableAt
  rw [Fin.induction_succ]

/-- Layerwise `IsReachableAt` agrees identically with directed-walk reachability
`Relation.ReflTransGen (connectivityDigraph arch w).Adj` from the input layer $\ell = 0$. -/
theorem isReachableAt_iff_reflTransGen {L : ℕ} (arch : Architecture L) (w : NetworkParams arch) :
    ∀ (ℓ : Fin (L + 2)) (j : Fin (arch.width ℓ)),
      IsReachableAt arch w ℓ j ↔
        ∃ i₀ : Fin (arch.width 0),
          Relation.ReflTransGen (connectivityDigraph arch w).Adj ⟨0, i₀⟩ ⟨ℓ, j⟩ := by
  refine Fin.induction ?_ ?_
  · intro j
    simp only [isReachableAt_zero, true_iff]
    exact ⟨j, Relation.ReflTransGen.refl⟩
  · intro ℓ ih j
    rw [isReachableAt_succ]
    constructor
    · rintro ⟨i, hi, hne⟩
      rcases (ih i).mp hi with ⟨i₀, hWalk⟩
      exact ⟨i₀, hWalk.tail ⟨ℓ, i, j, rfl, rfl, hne⟩⟩
    · rintro ⟨i₀, hWalk⟩
      rcases hWalk.cases_tail with hEq | ⟨u, hPrev, hEdge⟩
      · have hFst : ℓ.succ = 0 := congrArg Sigma.fst hEq
        exact False.elim (Fin.succ_ne_zero ℓ hFst)
      · rcases hEdge with ⟨ℓ', i', j', rfl, hTarget, hne⟩
        have hFst : ℓ'.succ = ℓ.succ := congrArg Sigma.fst hTarget.symm
        have hℓ : ℓ' = ℓ := Fin.succ_inj.mp hFst
        subst hℓ
        have hj : j' = j := eq_of_heq (Sigma.ext_iff.mp hTarget.symm).2
        subst hj
        exact ⟨i', (ih i').mpr ⟨i₀, hPrev⟩, hne⟩

lemma isOpen_isReachableAt {L : ℕ} (arch : Architecture L) :
    ∀ (ℓ : Fin (L + 2)) (j : Fin (arch.width ℓ)),
      IsOpen { w : NetworkParams arch | IsReachableAt arch w ℓ j } := by
  refine Fin.induction ?_ ?_
  · intro j
    have hUniv : { w : NetworkParams arch | IsReachableAt arch w 0 j } = Set.univ := by
      ext w
      simp
    rw [hUniv]
    exact isOpen_univ
  · intro ℓ ih j
    have hEq : { w : NetworkParams arch | IsReachableAt arch w ℓ.succ j } =
        ⋃ i : Fin (arch.width ℓ.castSucc),
          { w : NetworkParams arch | IsReachableAt arch w ℓ.castSucc i } ∩
            { w : NetworkParams arch | (w ℓ).weight j i ≠ 0 } := by
      ext w
      simp
    rw [hEq]
    refine isOpen_iUnion fun i ↦ (ih i).inter ?_
    exact isOpen_ne.preimage
      ((continuous_apply i).comp
        ((continuous_apply j).comp (AffineLayer.continuous_weight.comp (continuous_apply ℓ))))

/-- Set $\mathcal{C}(G(F(\cdot, w)))$ of output-layer neurons reachable from the input layer in the
connectivity graph $G(F(\cdot, w))$. -/
noncomputable def connectedOutputs {L : ℕ} (arch : Architecture L) (w : NetworkParams arch) :
    Finset (Fin (arch.width (Fin.last (L + 1)))) :=
  by
    classical
    exact Finset.univ.filter (IsReachableAt arch w (Fin.last (L + 1)))

@[simp]
lemma mem_connectedOutputs {L : ℕ} (arch : Architecture L) (w : NetworkParams arch)
    (j : Fin (arch.width (Fin.last (L + 1)))) :
    j ∈ connectedOutputs arch w ↔ IsReachableAt arch w (Fin.last (L + 1)) j := by
  classical
  simp [connectedOutputs]

@[simp]
lemma connectedOutputs_zero {L : ℕ} (arch : Architecture L) :
    connectedOutputs arch 0 = ∅ := by
  ext j
  simp only [Finset.notMem_empty, iff_false, mem_connectedOutputs]
  change ¬ IsReachableAt arch 0 (Fin.last L).succ j
  rw [isReachableAt_succ]
  simp

lemma connectedOutputs_eq_empty_iff {L : ℕ} (arch : Architecture L) (w : NetworkParams arch) :
    connectedOutputs arch w = ∅ ↔
      ∀ j : Fin (arch.width (Fin.last (L + 1))),
        ¬ IsReachableAt arch w (Fin.last (L + 1)) j := by
  simp [Finset.eq_empty_iff_forall_notMem]

lemma isOpen_connectedOutputs_nonempty {L : ℕ} (arch : Architecture L) :
    IsOpen { w : NetworkParams arch | (connectedOutputs arch w).Nonempty } := by
  have hEq : { w : NetworkParams arch | (connectedOutputs arch w).Nonempty } =
      ⋃ j : Fin (arch.width (Fin.last (L + 1))),
        { w : NetworkParams arch | IsReachableAt arch w (Fin.last (L + 1)) j } := by
    ext w
    simp [Finset.Nonempty]
  rw [hEq]
  exact isOpen_iUnion fun j ↦ isOpen_isReachableAt arch (Fin.last (L + 1)) j

lemma measurableSet_connectedOutputs_nonempty {L : ℕ} (arch : Architecture L) :
    MeasurableSet { w : NetworkParams arch | (connectedOutputs arch w).Nonempty } :=
  (isOpen_connectedOutputs_nonempty arch).measurableSet

/-- Reachability at every layer is preserved upwards when replacing $f \odot w$ by $f$. -/
lemma isReachableAt_of_hadamard_left {L : ℕ} {arch : Architecture L}
    (f w : NetworkParams arch) :
    ∀ (ℓ : Fin (L + 2)) (j : Fin (arch.width ℓ)),
      IsReachableAt arch (hadamard f w) ℓ j → IsReachableAt arch f ℓ j := by
  refine Fin.induction ?_ ?_
  · intro j _
    simp
  · intro ℓ ih j h
    rw [isReachableAt_succ] at h ⊢
    rcases h with ⟨i, hi, hne⟩
    refine ⟨i, ih i hi, ?_⟩
    intro hf0
    apply hne
    simp [hf0]

/-- Reachability at every layer is preserved upwards when replacing $f \odot w$ by $w$. -/
lemma isReachableAt_of_hadamard_right {L : ℕ} {arch : Architecture L}
    (f w : NetworkParams arch) :
    ∀ (ℓ : Fin (L + 2)) (j : Fin (arch.width ℓ)),
      IsReachableAt arch (hadamard f w) ℓ j → IsReachableAt arch w ℓ j := by
  refine Fin.induction ?_ ?_
  · intro j _
    simp
  · intro ℓ ih j h
    rw [isReachableAt_succ] at h ⊢
    rcases h with ⟨i, hi, hne⟩
    refine ⟨i, ih i hi, ?_⟩
    intro hw0
    apply hne
    simp [hw0]

/-- The set of connected outputs of the filtered network $F(\cdot, f \odot w)$ is contained in the
set of connected outputs of the filter graph $G(F(\cdot, f))$. -/
lemma connectedOutputs_hadamard_subset_left {L : ℕ} {arch : Architecture L}
    (f w : NetworkParams arch) :
    connectedOutputs arch (hadamard f w) ⊆ connectedOutputs arch f := by
  intro j hj
  rw [mem_connectedOutputs] at hj ⊢
  exact isReachableAt_of_hadamard_left f w (Fin.last (L + 1)) j hj

/-- If the filter graph $G(F(\cdot, f))$ has no input-to-output path, then the filtered network
$G(F(\cdot, f \odot w))$ also has no input-to-output path for any parameter vector $w$. -/
lemma connectedOutputs_hadamard_eq_empty_of_left {L : ℕ} {arch : Architecture L}
    {f : NetworkParams arch} (hf : connectedOutputs arch f = ∅) (w : NetworkParams arch) :
    connectedOutputs arch (hadamard f w) = ∅ :=
  Finset.subset_empty.mp (hf ▸ connectedOutputs_hadamard_subset_left f w)

/-- Layerwise input invariance for disconnected neurons: at any
neuron $(k, \ell)$ not reachable from the input layer in $G(F(\cdot, w))$, the $\ell$-th layer
activation $[F_\ell(x, w)]_k$ equals $[F_\ell(0, w)]_k$ for every input $x$. -/
lemma evalUpTo_eq_evalUpTo_zero_of_not_isReachableAt {L : ℕ} (arch : Architecture L)
    (w : NetworkParams arch) (x : Fin (arch.width 0) → ℝ) :
    ∀ (ℓ : Fin (L + 2)) (k : Fin (arch.width ℓ)),
      ¬ IsReachableAt arch w ℓ k →
        evalUpTo arch w ℓ x k = evalUpTo arch w ℓ 0 k := by
  refine Fin.induction ?_ ?_
  · intro k hk
    exact False.elim (hk (isReachableAt_zero arch w k))
  · intro ℓ ih k hk
    rw [isReachableAt_succ] at hk
    push Not at hk
    simp only [evalUpTo_succ, layerMap_apply]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : IsReachableAt arch w ℓ.castSucc i
    · have hw0 : (w ℓ).weight k i = 0 := hk i hi
      simp [hw0]
    · rw [ih i hi]

/-- If there is no path from the input layer to the output layer in the connectivity graph
$G(F(\cdot, w))$ (i.e., $\mathcal{C}(G(F(\cdot, w))) = \emptyset$), then the feedforward neural
network output is constant with respect to the input: $F(x, w) = F(0, w)$ for all
$x \in \mathcal{X}$. -/
theorem eval_eq_eval_zero_of_connectedOutputs_empty {L : ℕ} (arch : Architecture L)
    (w : NetworkParams arch) (hC : connectedOutputs arch w = ∅)
    (x : Fin (arch.width 0) → ℝ) :
    eval arch w x = eval arch w 0 := by
  ext k
  rw [connectedOutputs_eq_empty_iff] at hC
  exact evalUpTo_eq_evalUpTo_zero_of_not_isReachableAt arch w x (Fin.last (L + 1)) k (hC k)

/-! ### Section 2.2: Stochastic Gradient Descent and Dropout SGD -/

/-- Uniform second-moment bound
$\sup_{t \in \mathbb{N}} \mathbb{E}[\lVert g(w, \xi_t) \rVert^2] < \infty$ on the stochastic
gradient estimates. -/
def HasBoundedSecondMoment {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g : NetworkParams arch → Ξ → NetworkParams arch)
    (ξ : ℕ → Ω → Ξ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℕ) (w : NetworkParams arch),
    Integrable (fun ω ↦ paramNorm (g w (ξ t ω)) ^ 2) μ ∧
      ∫ ω, paramNorm (g w (ξ t ω)) ^ 2 ∂μ ≤ M

@[simp]
lemma hasBoundedSecondMoment_iff {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (g : NetworkParams arch → Ξ → NetworkParams arch)
    (ξ : ℕ → Ω → Ξ) :
    HasBoundedSecondMoment μ g ξ ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℕ) (w : NetworkParams arch),
        Integrable (fun ω ↦ paramNorm (g w (ξ t ω)) ^ 2) μ ∧
          ∫ ω, paramNorm (g w (ξ t ω)) ^ 2 ∂μ ≤ M := by
  rfl

/-- Unbiasedness of the stochastic gradient estimates $\mathbb{E}[g(w, \xi_t)] = \nabla R(w)$ for
all $t \in \mathbb{N}$. -/
def IsUnbiasedGradientEstimator {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (g : NetworkParams arch → Ξ → NetworkParams arch)
    (ξ : ℕ → Ω → Ξ) (R : NetworkParams arch → ℝ) : Prop :=
  ∀ (t : ℕ) (w : NetworkParams arch),
    Integrable (fun ω ↦ toEuclidean arch (g w (ξ t ω))) μ ∧
      ∫ ω, toEuclidean arch (g w (ξ t ω)) ∂μ = toEuclidean arch (paramGrad arch R w)

@[simp]
lemma isUnbiasedGradientEstimator_iff {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (g : NetworkParams arch → Ξ → NetworkParams arch)
    (ξ : ℕ → Ω → Ξ) (R : NetworkParams arch → ℝ) :
    IsUnbiasedGradientEstimator μ g ξ R ↔
      ∀ (t : ℕ) (w : NetworkParams arch),
        Integrable (fun ω ↦ toEuclidean arch (g w (ξ t ω))) μ ∧
          ∫ ω, toEuclidean arch (g w (ξ t ω)) ∂μ = toEuclidean arch (paramGrad arch R w) := by
  rfl

/-- Standard stochastic approximation learning rate conditions
$\sum_{t = 0}^\infty \alpha_t = \infty$, $\alpha_t \ge 0$ for all $t \in \mathbb{N}$, and
$\alpha_t \to 0$ as $t \to \infty$. -/
structure IsSGDStepSize (α : ℕ → ℝ) : Prop where
  /-- Learning rates are nonnegative at every step. -/
  nonneg : ∀ t : ℕ, 0 ≤ α t
  /-- The series of learning rates diverges: $\sum_{t = 0}^\infty \alpha_t = \infty$. -/
  not_summable : ¬ Summable α
  /-- Learning rates decay to zero: $\alpha_t \to 0$ as $t \to \infty$. -/
  tendsto_zero : Tendsto α atTop (nhds 0)

/-- Single step of stochastic gradient descent:
$w_{t + 1} = w_t - \alpha_t g(w_t, \xi_t)$. -/
def sgdStep {L : ℕ} {arch : Architecture L} (α_t : ℝ)
    (g_t : NetworkParams arch → NetworkParams arch) (w : NetworkParams arch) :
    NetworkParams arch :=
  w - α_t • g_t w

@[simp]
lemma sgdStep_apply {L : ℕ} {arch : Architecture L} (α_t : ℝ)
    (g_t : NetworkParams arch → NetworkParams arch) (w : NetworkParams arch) :
    sgdStep α_t g_t w = w - α_t • g_t w := by
  rfl

/-- Iterates $w_t$ of stochastic gradient descent. -/
def sgdIter {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*} (w₀ : NetworkParams arch)
    (α : ℕ → ℝ) (g : NetworkParams arch → Ξ → NetworkParams arch) (ξ : ℕ → Ω → Ξ) :
    ℕ → Ω → NetworkParams arch
  | 0, _ => w₀
  | t + 1, ω => sgdStep (α t) (fun w ↦ g w (ξ t ω)) (sgdIter w₀ α g ξ t ω)

@[simp]
lemma sgdIter_zero {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*} (w₀ : NetworkParams arch)
    (α : ℕ → ℝ) (g : NetworkParams arch → Ξ → NetworkParams arch) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    sgdIter w₀ α g ξ 0 ω = w₀ := by
  rfl

@[simp]
lemma sgdIter_succ {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*} (w₀ : NetworkParams arch)
    (α : ℕ → ℝ) (g : NetworkParams arch → Ξ → NetworkParams arch) (ξ : ℕ → Ω → Ξ)
    (t : ℕ) (ω : Ω) :
    sgdIter w₀ α g ξ (t + 1) ω =
      sgdIter w₀ α g ξ t ω - α t • g (sgdIter w₀ α g ξ t ω) (ξ t ω) := by
  rfl

/-- Stochastic gradient descent process conditions for an objective $R : \mathcal{W} \to
\mathbb{R}$. -/
structure IsSGDProcess {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (α : ℕ → ℝ) (g : NetworkParams arch → Ξ → NetworkParams arch)
    (ξ : ℕ → Ω → Ξ) (R : NetworkParams arch → ℝ) : Prop where
  /-- Objective differentiability over parameter space. -/
  differentiable : Differentiable ℝ (R ∘ (toEuclideanCLM arch).symm)
  /-- Uniform second-moment bound. -/
  bounded_second_moment : HasBoundedSecondMoment μ g ξ
  /-- Unbiased gradient estimates. -/
  unbiased : IsUnbiasedGradientEstimator μ g ξ R
  /-- Learning rate schedule. -/
  step_size : IsSGDStepSize α

/-- Single step of dropout SGD:
$w_{t + 1} = w_t - \alpha_t f_t \odot g(f_t \odot w_t, \xi_t)$. -/
def dropoutSgdStep {L : ℕ} {arch : Architecture L} (α_t : ℝ) (f_t : NetworkParams arch)
    (g_t : NetworkParams arch → NetworkParams arch) (w : NetworkParams arch) :
    NetworkParams arch :=
  w - α_t • hadamard f_t (g_t (hadamard f_t w))

@[simp]
lemma dropoutSgdStep_apply {L : ℕ} {arch : Architecture L} (α_t : ℝ) (f_t : NetworkParams arch)
    (g_t : NetworkParams arch → NetworkParams arch) (w : NetworkParams arch) :
    dropoutSgdStep α_t f_t g_t w = w - α_t • hadamard f_t (g_t (hadamard f_t w)) := by
  rfl

/-- Iterates $w_t$ of dropout SGD:
$w_{t + 1} = w_t - \alpha_t f_t \odot g(f_t \odot w_t, \xi_t)$. -/
def dropoutSgdIter {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*} (w₀ : NetworkParams arch)
    (α : ℕ → ℝ) (f : ℕ → Ω → NetworkParams arch)
    (g : NetworkParams arch → Ξ → NetworkParams arch) (ξ : ℕ → Ω → Ξ) :
    ℕ → Ω → NetworkParams arch
  | 0, _ => w₀
  | t + 1, ω =>
      dropoutSgdStep (α t) (f t ω) (fun w ↦ g w (ξ t ω)) (dropoutSgdIter w₀ α f g ξ t ω)

@[simp]
lemma dropoutSgdIter_zero {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    (w₀ : NetworkParams arch) (α : ℕ → ℝ) (f : ℕ → Ω → NetworkParams arch)
    (g : NetworkParams arch → Ξ → NetworkParams arch) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    dropoutSgdIter w₀ α f g ξ 0 ω = w₀ := by
  rfl

@[simp]
lemma dropoutSgdIter_succ {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    (w₀ : NetworkParams arch) (α : ℕ → ℝ) (f : ℕ → Ω → NetworkParams arch)
    (g : NetworkParams arch → Ξ → NetworkParams arch) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    dropoutSgdIter w₀ α f g ξ (t + 1) ω =
      dropoutSgdIter w₀ α f g ξ t ω -
        α t • hadamard (f t ω)
          (g (hadamard (f t ω) (dropoutSgdIter w₀ α f g ξ t ω)) (ξ t ω)) := by
  rfl

/-- Telescoping representation of the total parameter displacement $w_T - w_0$ over $T$ steps of
dropout SGD. -/
lemma dropoutSgdIter_sub_init {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    (w₀ : NetworkParams arch) (α : ℕ → ℝ) (f : ℕ → Ω → NetworkParams arch)
    (g : NetworkParams arch → Ξ → NetworkParams arch) (ξ : ℕ → Ω → Ξ) (T : ℕ) (ω : Ω) :
    dropoutSgdIter w₀ α f g ξ T ω - w₀ =
      -∑ t ∈ Finset.range T,
        α t • hadamard (f t ω)
          (g (hadamard (f t ω) (dropoutSgdIter w₀ α f g ξ t ω)) (ξ t ω)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [dropoutSgdIter_succ, sub_right_comm, ih, Finset.sum_range_succ, neg_add]
    rfl

/-- Samplewise triangle-inequality upper bound on $\lVert w_T - w_0 \rVert$ for dropout SGD with
nonnegative learning rates (`remaining_proofs.tex` lines 456–464). -/
lemma paramNorm_dropoutSgdIter_sub_init_le {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    (w₀ : NetworkParams arch) (α : ℕ → ℝ) (hα : ∀ t, 0 ≤ α t)
    (f : ℕ → Ω → NetworkParams arch)
    (g : NetworkParams arch → Ξ → NetworkParams arch) (ξ : ℕ → Ω → Ξ) (T : ℕ) (ω : Ω) :
    paramNorm (dropoutSgdIter w₀ α f g ξ T ω - w₀) ≤
      ∑ t ∈ Finset.range T,
        α t * paramNorm (hadamard (f t ω)
          (g (hadamard (f t ω) (dropoutSgdIter w₀ α f g ξ t ω)) (ξ t ω))) := by
  rw [dropoutSgdIter_sub_init, paramNorm_neg]
  refine (paramNorm_sum_le (Finset.range T) _).trans ?_
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [paramNorm_smul, abs_of_nonneg (hα t)]

/-- Zero-update condition on disconnected filter realizations: if a
filter realization $f(\omega)$ leaves no input-to-output path in $G(F(\cdot, f(\omega)))$, then the
filtered update vanishes: $f(\omega) \odot g(f(\omega) \odot w, z) = 0$ for all $w \in \mathcal{W}$
and $z \in \Xi$. -/
def HasZeroUpdatesOnNoPath {Ω Ξ : Type*} {L : ℕ} (arch : Architecture L)
    (f : Ω → NetworkParams arch) (g : NetworkParams arch → Ξ → NetworkParams arch) : Prop :=
  ∀ (ω : Ω), connectedOutputs arch (f ω) = ∅ →
    ∀ (w : NetworkParams arch) (z : Ξ), hadamard (f ω) (g (hadamard (f ω) w) z) = 0

@[simp]
lemma hasZeroUpdatesOnNoPath_iff {Ω Ξ : Type*} {L : ℕ} (arch : Architecture L)
    (f : Ω → NetworkParams arch) (g : NetworkParams arch → Ξ → NetworkParams arch) :
    HasZeroUpdatesOnNoPath arch f g ↔
      ∀ (ω : Ω), connectedOutputs arch (f ω) = ∅ →
        ∀ (w : NetworkParams arch) (z : Ξ), hadamard (f ω) (g (hadamard (f ω) w) z) = 0 := by
  rfl

/-- Almost-sure zero-update condition on disconnected filter realizations
(`\label{ass:4:zero_updates}` in `arXiv:2512.13853v3`): almost surely, whenever $f(\omega)$ leaves
no input-to-output path in $G(F(\cdot, f(\omega)))$, the filtered update vanishes for every
$w \in \mathcal{W}$: $f(\omega) \odot g(f(\omega) \odot w, \xi(\omega)) = 0$. -/
def HasZeroUpdatesOnNoPathAE {Ω Ξ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (arch : Architecture L) (f : Ω → NetworkParams arch)
    (g : NetworkParams arch → Ξ → NetworkParams arch) (ξ : Ω → Ξ) : Prop :=
  ∀ᵐ ω ∂μ, connectedOutputs arch (f ω) = ∅ →
    ∀ (w : NetworkParams arch), hadamard (f ω) (g (hadamard (f ω) w) (ξ ω)) = 0

lemma hasZeroUpdatesOnNoPathAE_iff {Ω Ξ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (arch : Architecture L) (f : Ω → NetworkParams arch)
    (g : NetworkParams arch → Ξ → NetworkParams arch) (ξ : Ω → Ξ) :
    HasZeroUpdatesOnNoPathAE μ arch f g ξ ↔
      ∀ᵐ ω ∂μ, connectedOutputs arch (f ω) = ∅ →
        ∀ (w : NetworkParams arch), hadamard (f ω) (g (hadamard (f ω) w) (ξ ω)) = 0 := by
  rfl

lemma HasZeroUpdatesOnNoPath.ae {Ω Ξ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    {arch : Architecture L} {f : Ω → NetworkParams arch}
    {g : NetworkParams arch → Ξ → NetworkParams arch}
    (h : HasZeroUpdatesOnNoPath arch f g) (ξ : Ω → Ξ) :
    HasZeroUpdatesOnNoPathAE μ arch f g ξ :=
  Filter.Eventually.of_forall fun ω hEmpty w ↦ h ω hEmpty w (ξ ω)

/-- Percolation event $E = \{ \omega : \lvert \mathcal{C}(G(F(\cdot, f(\omega)))) \rvert > 0 \}$
that at least one input-to-output path survives the dropout filter $f$. -/
def pathEvent {Ω : Type*} {L : ℕ} (arch : Architecture L) (f : Ω → NetworkParams arch) :
    Set Ω :=
  { ω : Ω | (connectedOutputs arch (f ω)).Nonempty }

lemma pathEvent_def {Ω : Type*} {L : ℕ} (arch : Architecture L) (f : Ω → NetworkParams arch) :
    pathEvent arch f = { ω : Ω | (connectedOutputs arch (f ω)).Nonempty } := by
  rfl

@[simp]
lemma mem_pathEvent {Ω : Type*} {L : ℕ} (arch : Architecture L) (f : Ω → NetworkParams arch)
    (ω : Ω) :
    ω ∈ pathEvent arch f ↔ (connectedOutputs arch (f ω)).Nonempty := by
  rfl

lemma measurableSet_pathEvent {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} (arch : Architecture L)
    {f : Ω → NetworkParams arch} (hf : Measurable f) :
    MeasurableSet (pathEvent arch f) :=
  (measurableSet_connectedOutputs_nonempty arch).preimage hf

end Papers.arxiv_2512_13853
