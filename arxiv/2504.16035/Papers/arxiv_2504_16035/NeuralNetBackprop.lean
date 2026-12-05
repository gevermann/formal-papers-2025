module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Zhang, Wandi Ding, Huaiping Zhu,
   "Universal differential equations for optimal control problems and its application on cancer
   therapy", arXiv:2504.16035, https://arxiv.org/abs/2504.16035. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Feedforward Neural Networks, Backpropagation, and UDE Sensitivity Gradients

Formalization of Section 2 of
Wenjing Zhang, Wandi Ding, and Huaiping Zhu, *Universal differential equations for optimal control
problems and its application on cancer therapy* (`arXiv:2504.16035`):

- Element-wise (Hadamard) product on `Fin n → ℝ`, diagonal activation-derivative matrices
  `D^{(l)} = diag(σ'(z^{(l)}_i))`, and softmax classification output layer (`\eqref{eqn_NN1}`).
- Layer-by-layer forward propagation of pre-activations `z^{(l)} = W^{(l)} a^{(l-1)} + b^{(l)}`
  and activations `a^{(l)} = σ(z^{(l)})` on `NeuralNetwork.ANNChain` and `NeuralNetwork.ANN`.
- Dataset mean-squared-error loss (`\eqref{eqn_NN2}`), gradient descent step (`\eqref{eqn_NN4}`),
  first-order Taylor descent (`\eqref{eqn_NN3}`), and interior local-minimizer stationarity
  (`\eqref{eqn_NN5}`).
- Backward error propagation recursion
  `\delta^{(l)} = (W^{(l+1)})^T \delta^{(l+1)} \odot \sigma'(z^{(l)})` (`\eqref{eqn_NN6}`–
  `\eqref{eqn_NN7}`), closed-form matrix-product expansion, parameter gradients (`\eqref{eqn_NN8}`),
  and exact chain-rule verification for smooth loss functions.
- Universal differential equation (UDE) trajectory MSE loss (`\eqref{eqn_NN10}`–`\eqref{eqn_NN12}`)
  and sensitivity terminal adjoint error (`\eqref{eqn_NN13}`–`\eqref{eqn_NN14}`).

## Main declarations

- `Papers.arxiv_2504_16035.hadamardProd`, `Papers.arxiv_2504_16035.diagActDeriv`,
  `Papers.arxiv_2504_16035.softmax`: element-wise product, diagonal Jacobian matrix, and softmax.
- `Papers.arxiv_2504_16035.forwardTrace`, `Papers.arxiv_2504_16035.realizeWithFinalAct`:
  forward-pass state trace and final-activated network evaluation (`\eqref{eqn_NN1}`).
- `Papers.arxiv_2504_16035.datasetMseLoss`, `Papers.arxiv_2504_16035.gradientDescentStep`,
  `Papers.arxiv_2504_16035.fderiv_eq_zero_of_isLocalMin`: training objective and first-order
  optimality (`\eqref{eqn_NN2}`–`\eqref{eqn_NN5}`).
- `Papers.arxiv_2504_16035.backpropStep`, `Papers.arxiv_2504_16035.backpropStep_eq_diagMul`,
  `Papers.arxiv_2504_16035.weightGrad`, `Papers.arxiv_2504_16035.biasGrad`,
  `Papers.arxiv_2504_16035.singleLayer_hasFDerivAt_loss`: backpropagation equations and chain rule
  (`\eqref{eqn_NN6}`–`\eqref{eqn_NN8}`).
- `Papers.arxiv_2504_16035.IsUDESolution`, `Papers.arxiv_2504_16035.trajectoryMseLoss`,
  `Papers.arxiv_2504_16035.udeTerminalError`: UDE trajectory loss and sensitivity error
  (`\eqref{eqn_NN10}`–`\eqref{eqn_NN14}`).

## Source correspondence

- `A_OP_Mar2025.tex`:
  - `\label{deepNN}`, `\eqref{eqn_NN1}`: `hadamardProd`, `softmax`, `forwardTrace`,
    `realizeWithFinalAct`.
  - `\label{TrainNN}`, `\eqref{eqn_NN2}`–`\eqref{eqn_NN8}`: `datasetMseLoss`,
    `gradientDescentStep`, `taylor_descent_of_hasFDerivAt`, `fderiv_eq_zero_of_isLocalMin`,
    `diagActDeriv`, `backpropStep`, `backpropStep_eq_diagMul`, `weightGrad`, `biasGrad`,
    `singleLayer_hasFDerivAt_loss`.
  - `\label{defineUDE}`, `\eqref{eqn_NN10}`–`\eqref{eqn_NN14}`: `IsUDESolution`,
    `trajectoryMseLoss`, `udeTerminalError`.

## Formalization notes

- In Eq. (9) (Section 2.2), the compiled source prints the layer index range as `l = L-1, ..., 1`,
  whereas weight matrices `W^{(l)}` and bias vectors `b^{(l)}` are indexed by `l = 2, ..., L`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16035

open NeuralNetwork

/-! ### Element-wise (Hadamard) product, diagonal derivative matrix, and softmax -/

section ElementwiseAndSoftmax

/-- Element-wise (Hadamard) product `(x ⊙ y)_i = x_i * y_i` on `Fin n → ℝ`. -/
def hadamardProd {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i * y i

lemma hadamardProd_def {n : ℕ} (x y : Fin n → ℝ) :
    hadamardProd x y = fun i ↦ x i * y i := rfl

@[simp, grind =]
lemma hadamardProd_apply {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    hadamardProd x y i = x i * y i := rfl

lemma hadamardProd_comm {n : ℕ} (x y : Fin n → ℝ) :
    hadamardProd x y = hadamardProd y x := by
  ext i; exact mul_comm (x i) (y i)

lemma hadamardProd_assoc {n : ℕ} (x y z : Fin n → ℝ) :
    hadamardProd (hadamardProd x y) z = hadamardProd x (hadamardProd y z) := by
  ext i; exact mul_assoc (x i) (y i) (z i)

lemma hadamardProd_add_left {n : ℕ} (x y z : Fin n → ℝ) :
    hadamardProd (x + y) z = hadamardProd x z + hadamardProd y z := by
  ext i; exact add_mul (x i) (y i) (z i)

lemma hadamardProd_add_right {n : ℕ} (x y z : Fin n → ℝ) :
    hadamardProd x (y + z) = hadamardProd x y + hadamardProd x z := by
  ext i; exact mul_add (x i) (y i) (z i)

/-- Euclidean inner product symmetry with respect to element-wise multiplication:
`∑ i, x i * (hadamardProd y z i) = ∑ i, (hadamardProd y x i) * z i`. -/
lemma dot_hadamardProd_right {n : ℕ} (x y z : Fin n → ℝ) :
    ∑ i : Fin n, x i * hadamardProd y z i = ∑ i : Fin n, hadamardProd y x i * z i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hadamardProd_apply]; ring

/-- Diagonal Jacobian matrix `D^{(l)} = diag(σ'(z^{(l)}_i)) ∈ ℝ^{n × n}` (`\eqref{eqn_NN7}`). -/
def diagActDeriv (σ' : ℝ → ℝ) {n : ℕ} (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ σ' (z i)

lemma diagActDeriv_def (σ' : ℝ → ℝ) {n : ℕ} (z : Fin n → ℝ) :
    diagActDeriv σ' z = Matrix.diagonal fun i ↦ σ' (z i) := rfl

@[simp, grind =]
lemma diagActDeriv_mulVec (σ' : ℝ → ℝ) {n : ℕ} (z v : Fin n → ℝ) :
    (diagActDeriv σ' z).mulVec v = hadamardProd v (multidimAct σ' z) := by
  ext i
  simp [diagActDeriv, Matrix.mulVec_diagonal, hadamardProd_apply, multidimAct_apply, mul_comm]

/-- Softmax classification output function `softmax(z)_j = exp(z_j) / ∑_i exp(z_i)`. -/
noncomputable def softmax {n : ℕ} (z : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ Real.exp (z j) / ∑ i : Fin n, Real.exp (z i)

lemma softmax_def {n : ℕ} (z : Fin n → ℝ) :
    softmax z = fun j ↦ Real.exp (z j) / ∑ i : Fin n, Real.exp (z i) := rfl

@[simp, grind =]
lemma softmax_apply {n : ℕ} (z : Fin n → ℝ) (j : Fin n) :
    softmax z j = Real.exp (z j) / ∑ i : Fin n, Real.exp (z i) := rfl

/-- Every softmax probability component is strictly positive when `Nonempty (Fin n)`. -/
theorem softmax_pos {n : ℕ} [Nonempty (Fin n)] (z : Fin n → ℝ) (j : Fin n) :
    0 < softmax z j := by
  rw [softmax_apply]
  refine div_pos (Real.exp_pos _) ?_
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos (z i)) Finset.univ_nonempty

/-- Softmax outputs sum to `1` when `Nonempty (Fin n)`. -/
theorem sum_softmax_eq_one {n : ℕ} [Nonempty (Fin n)] (z : Fin n → ℝ) :
    ∑ j : Fin n, softmax z j = 1 := by
  have hden : ∑ i : Fin n, Real.exp (z i) ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ Real.exp_pos (z i)) Finset.univ_nonempty).ne'
  simp only [softmax_apply, ← Finset.sum_div]
  exact div_self hden

/-- Every softmax component lies in `(0, 1)` when `2 ≤ n`. -/
theorem softmax_lt_one {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℝ) (j : Fin n) :
    softmax z j < 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hden_pos : 0 < ∑ i : Fin n, Real.exp (z i) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos (z i)) Finset.univ_nonempty
  rw [softmax_apply, div_lt_one hden_pos]
  let k : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hjk : k ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [k] at hval
    have hjlt : j.val < n := j.isLt
    rcases (by omega : j.val + 1 < n ∨ j.val + 1 = n) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [heq, Nat.mod_self] at hval; omega
  have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ k⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ Real.exp (z i))
    (Finset.mem_univ j)
  have hrest_pos : 0 < ∑ i ∈ Finset.univ.erase j, Real.exp (z i) :=
    Finset.sum_pos' (fun i _ ↦ (Real.exp_pos _).le) ⟨k, hk_mem, Real.exp_pos _⟩
  linarith

end ElementwiseAndSoftmax

/-! ### Forward propagation with hidden and final activations (`\eqref{eqn_NN1}`) -/

section ForwardPropagation

/-- Forward propagation through an `ANNChain` with hidden activation `σ` and final-layer
activation `σ_out`, realizing `a^{(L)} = σ_out(W^{(L)} a^{(L-1)} + b^{(L)})` (`\eqref{eqn_NN1}`). -/
def realizeChainWithFinalAct (σ σ_out : ℝ → ℝ) :
    {m n : ℕ} → ANNChain m n → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, .single L, x => multidimAct σ_out (L.eval x)
  | _, _, .cons L rest, x =>
    realizeChainWithFinalAct σ σ_out rest (multidimAct σ (L.eval x))

@[simp, grind =]
lemma realizeChainWithFinalAct_single (σ σ_out : ℝ → ℝ) {m n : ℕ}
    (L : AffineLayer m n) (x : Fin m → ℝ) :
    realizeChainWithFinalAct σ σ_out (.single L) x = multidimAct σ_out (L.eval x) := rfl

@[simp, grind =]
lemma realizeChainWithFinalAct_cons (σ σ_out : ℝ → ℝ) {m k n : ℕ}
    (L : AffineLayer m k) (rest : ANNChain k n) (x : Fin m → ℝ) :
    realizeChainWithFinalAct σ σ_out (.cons L rest) x =
      realizeChainWithFinalAct σ σ_out rest (multidimAct σ (L.eval x)) := rfl

/-- When the final activation is `id`, `realizeChainWithFinalAct σ id` agrees identically with
`ANNChain.realize σ`. -/
theorem realizeChainWithFinalAct_id_eq_realize (σ : ℝ → ℝ) :
    {m n : ℕ} → (c : ANNChain m n) → (x : Fin m → ℝ) →
      realizeChainWithFinalAct σ id c x = c.realize σ x
  | _, _, .single _, _ => rfl
  | _, _, .cons _ rest, _ => realizeChainWithFinalAct_id_eq_realize σ rest _

/-- Realization of a bundled `NeuralNetwork.ANN` with hidden activation `σ` and final activation
`σ_out` (`\eqref{eqn_NN1}`). -/
def realizeWithFinalAct (net : ANN) (σ σ_out : ℝ → ℝ) (x : Fin net.inDim → ℝ) :
    Fin net.outDim → ℝ :=
  realizeChainWithFinalAct σ σ_out net.chain x

lemma realizeWithFinalAct_def (net : ANN) (σ σ_out : ℝ → ℝ) (x : Fin net.inDim → ℝ) :
    realizeWithFinalAct net σ σ_out x = realizeChainWithFinalAct σ σ_out net.chain x := rfl

theorem realizeWithFinalAct_id_eq_realize (net : ANN) (σ : ℝ → ℝ) (x : Fin net.inDim → ℝ) :
    realizeWithFinalAct net σ id x = net.realize σ x :=
  realizeChainWithFinalAct_id_eq_realize σ net.chain x

/-- Continuity of `realizeChainWithFinalAct` when both `σ` and `σ_out` are continuous. -/
theorem continuous_realizeChainWithFinalAct {σ σ_out : ℝ → ℝ}
    (hσ : Continuous σ) (hσ_out : Continuous σ_out) :
    {m n : ℕ} → (c : ANNChain m n) → Continuous (realizeChainWithFinalAct σ σ_out c)
  | _, _, .single L => (continuous_multidimAct hσ_out).comp L.continuous_eval
  | _, _, .cons L rest =>
    (continuous_realizeChainWithFinalAct hσ hσ_out rest).comp
      ((continuous_multidimAct hσ).comp L.continuous_eval)

/-- Continuity of `realizeWithFinalAct` for continuous hidden and final activations. -/
theorem continuous_realizeWithFinalAct (net : ANN) {σ σ_out : ℝ → ℝ}
    (hσ : Continuous σ) (hσ_out : Continuous σ_out) :
    Continuous (realizeWithFinalAct net σ σ_out) :=
  continuous_realizeChainWithFinalAct hσ hσ_out net.chain

end ForwardPropagation

/-! ### Dataset MSE loss, gradient descent, and stationarity (`\eqref{eqn_NN2}`–`\eqref{eqn_NN5}`)
-/

section TrainingLossAndDescent

/-- Per-sample squared Euclidean error `‖y_i - ŷ_i‖_2^2 = ∑_j (y_{i,j} - ŷ_{i,j})^2`
(`\eqref{eqn_NN2}`). -/
def sampleSquaredError {d : ℕ} (y yHat : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (y j - yHat j) ^ 2

lemma sampleSquaredError_def {d : ℕ} (y yHat : Fin d → ℝ) :
    sampleSquaredError y yHat = ∑ j : Fin d, (y j - yHat j) ^ 2 := rfl

lemma sampleSquaredError_nonneg {d : ℕ} (y yHat : Fin d → ℝ) :
    0 ≤ sampleSquaredError y yHat :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma sampleSquaredError_eq_zero_iff {d : ℕ} (y yHat : Fin d → ℝ) :
    sampleSquaredError y yHat = 0 ↔ y = yHat := by
  rw [sampleSquaredError, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h; ext j; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j)))
  · intro h j _; simp [h]

/-- Dataset mean-squared-error loss `ℒ = (1 / N) ∑_{i=1}^N ‖y^{(i)} - a^{(L)}(x^{(i)})‖^2`
(`\eqref{eqn_NN2}`). Guarded for `0 < N`. -/
noncomputable def datasetMseLoss {N d : ℕ} (y yHat : Fin N → Fin d → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, sampleSquaredError (y i) (yHat i)

lemma datasetMseLoss_def {N d : ℕ} (y yHat : Fin N → Fin d → ℝ) :
    datasetMseLoss y yHat = (1 / (N : ℝ)) * ∑ i : Fin N, sampleSquaredError (y i) (yHat i) := rfl

/-- Nonnegativity of `datasetMseLoss` (`\eqref{eqn_NN2}`). -/
theorem datasetMseLoss_nonneg {N d : ℕ} (y yHat : Fin N → Fin d → ℝ) :
    0 ≤ datasetMseLoss y yHat := by
  rw [datasetMseLoss]
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun i _ ↦ sampleSquaredError_nonneg (y i) (yHat i)

/-- For `0 < N`, `datasetMseLoss y yHat = 0` iff predictions match targets on every sample. -/
theorem datasetMseLoss_eq_zero_iff {N d : ℕ} (hN : 0 < N) (y yHat : Fin N → Fin d → ℝ) :
    datasetMseLoss y yHat = 0 ↔ ∀ i : Fin N, y i = yHat i := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [datasetMseLoss, mul_eq_zero, one_div, inv_eq_zero]
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  simp only [hNne, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sampleSquaredError_nonneg (y i) (yHat i)]
  simp only [Finset.mem_univ, forall_true_left, sampleSquaredError_eq_zero_iff]

/-- Gradient descent parameter update `p ↦ p - η • g` (`\eqref{eqn_NN4}`). -/
def gradientDescentStep {E : Type*} [Sub E] [SMul ℝ E] (p : E) (η : ℝ) (g : E) : E :=
  p - η • g

lemma gradientDescentStep_def {E : Type*} [Sub E] [SMul ℝ E] (p : E) (η : ℝ) (g : E) :
    gradientDescentStep p η g = p - η • g := rfl

/-- First-order Taylor decrease along a descent direction (`\eqref{eqn_NN3}`–`\eqref{eqn_NN4}`):
if `ℒ` has Fréchet derivative `D` at `p` and `D v > 0`, then for all sufficiently small step sizes
`η > 0`, `ℒ (p - η • v) < ℒ p`. -/
theorem exists_step_lt_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {D : E →L[ℝ] ℝ} {p v : E}
    (hL : HasFDerivAt L D p) (hv : 0 < D v) :
    ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ → L (gradientDescentStep p η v) < L p := by
  have hline : HasDerivAt (fun t : ℝ ↦ L (p - t • v)) (-(D v)) 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ p - t • v) (-v) 0 :=
      ((hasDerivAt_const (0 : ℝ) p).sub ((hasDerivAt_id (0 : ℝ)).smul_const v)).congr_deriv
        (by simp)
    have hLp : HasFDerivAt L D (p - (0 : ℝ) • v) := by simpa using hL
    have hcomp : HasDerivAt (fun t : ℝ ↦ L (p - t • v)) (-(D v)) 0 := by
      simpa [Function.comp_def, map_neg] using hLp.comp_hasDerivAt (0 : ℝ) hpath
    exact hcomp
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (L (p - t • v) - L p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(D v))) := by
    rw [hasDerivAt_iff_tendsto_slope] at hline
    have hle : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {(0 : ℝ)}ᶜ :=
      nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht
    refine (hline.mono_left hle).congr fun t ↦ ?_
    simp only [slope_def_field, sub_zero, zero_smul, div_eq_inv_mul]
  have hneg : -(D v) < 0 := neg_lt_zero.mpr hv
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t⁻¹ * (L (p - t • v) - L p) < 0 :=
    hslope.eventually (gt_mem_nhds hneg)
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
  obtain ⟨η₀, hη₀, hball⟩ := hev
  refine ⟨η₀, hη₀, fun η hηpos hηlt ↦ ?_⟩
  have hmem : η ∈ Metric.ball (0 : ℝ) η₀ ∩ Set.Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hηpos]; exact hηlt, hηpos⟩
  have hprod := hball hmem
  rw [gradientDescentStep]
  have hdiff : L (p - η • v) - L p < 0 := by
    have hmul := mul_lt_mul_of_pos_left hprod hηpos
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hηpos.ne', one_mul] at hmul
    exact hmul
  linarith

/-- First-order necessary condition at an interior local minimizer `p*` (`\eqref{eqn_NN5}`):
the Fréchet derivative of `ℒ` vanishes at `p*`. -/
theorem fderiv_eq_zero_of_isLocalMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {pStar : E} (hmin : IsLocalMin L pStar) :
    fderiv ℝ L pStar = 0 :=
  hmin.fderiv_eq_zero

end TrainingLossAndDescent

/-! ### Backpropagation recursion and parameter gradients (`\eqref{eqn_NN6}`–`\eqref{eqn_NN8}`)
-/

section Backpropagation

/-- One backward error propagation step
`\delta^{(l)} = (W^{(l+1)})^T \delta^{(l+1)} \odot \sigma'(z^{(l)})` (`\eqref{eqn_NN7}`). -/
def backpropStep {n_l n_next : ℕ} (W_next : Matrix (Fin n_next) (Fin n_l) ℝ)
    (δ_next : Fin n_next → ℝ) (σ' : ℝ → ℝ) (z_l : Fin n_l → ℝ) : Fin n_l → ℝ :=
  hadamardProd (W_next.transpose.mulVec δ_next) (multidimAct σ' z_l)

lemma backpropStep_def {n_l n_next : ℕ} (W_next : Matrix (Fin n_next) (Fin n_l) ℝ)
    (δ_next : Fin n_next → ℝ) (σ' : ℝ → ℝ) (z_l : Fin n_l → ℝ) :
    backpropStep W_next δ_next σ' z_l =
      hadamardProd (W_next.transpose.mulVec δ_next) (multidimAct σ' z_l) := rfl

/-- Matrix-product identity `\delta^{(l)} = D^{(l)} (W^{(l+1)})^T \delta^{(l+1)}`
(`\eqref{eqn_NN7}`). -/
theorem backpropStep_eq_diagMul {n_l n_next : ℕ} (W_next : Matrix (Fin n_next) (Fin n_l) ℝ)
    (δ_next : Fin n_next → ℝ) (σ' : ℝ → ℝ) (z_l : Fin n_l → ℝ) :
    backpropStep W_next δ_next σ' z_l =
      (diagActDeriv σ' z_l * W_next.transpose).mulVec δ_next := by
  rw [backpropStep, ← Matrix.mulVec_mulVec, diagActDeriv_mulVec]

/-- Two-step backward product expansion
`\delta^{(l)} = D^{(l)} (W^{(l+1)})^T D^{(l+1)} (W^{(l+2)})^T \delta^{(l+2)}`
(`\eqref{eqn_NN7}`). -/
theorem backpropStep_two_eq_diagMul {n₁ n₂ n₃ : ℕ}
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (W₃ : Matrix (Fin n₃) (Fin n₂) ℝ)
    (δ₃ : Fin n₃ → ℝ) (σ' : ℝ → ℝ) (z₁ : Fin n₁ → ℝ) (z₂ : Fin n₂ → ℝ) :
    backpropStep W₂ (backpropStep W₃ δ₃ σ' z₂) σ' z₁ =
      (diagActDeriv σ' z₁ * W₂.transpose * diagActDeriv σ' z₂ * W₃.transpose).mulVec δ₃ := by
  simp only [backpropStep_eq_diagMul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Weight gradient matrix `\partial ℒ / \partial W^{(l)}_{jk} = \delta^{(l)}_j a^{(l-1)}_k`
(`\eqref{eqn_NN8}`). -/
def weightGrad {n_in n_out : ℕ} (δ : Fin n_out → ℝ) (a_prev : Fin n_in → ℝ) :
    Matrix (Fin n_out) (Fin n_in) ℝ :=
  Matrix.of fun j k ↦ δ j * a_prev k

@[simp, grind =]
lemma weightGrad_apply {n_in n_out : ℕ} (δ : Fin n_out → ℝ) (a_prev : Fin n_in → ℝ)
    (j : Fin n_out) (k : Fin n_in) :
    weightGrad δ a_prev j k = δ j * a_prev k := rfl

/-- Bias gradient vector `\partial ℒ / \partial b^{(l)}_j = \delta^{(l)}_j` (`\eqref{eqn_NN8}`). -/
def biasGrad {n_out : ℕ} (δ : Fin n_out → ℝ) : Fin n_out → ℝ :=
  δ

@[simp, grind =]
lemma biasGrad_apply {n_out : ℕ} (δ : Fin n_out → ℝ) (j : Fin n_out) :
    biasGrad δ j = δ j := rfl

/-- Exact backpropagation chain rule for a single layer `a = σ.(W x + b)` composed with a smooth
scalar objective `Φ : (Fin n_out → ℝ) → ℝ`: if `Φ` has gradient vector `g_a` at `a` and `σ` has
derivative `σ' (z_j)` at each pre-activation component `z_j = (W x + b)_j`, then the directional
derivative of `(W, b) ↦ Φ(σ.(W x + b))` along `(ΔW, Δb)` equals
`∑ j, ∑ k, weightGrad δ x j k * ΔW j k + ∑ j, biasGrad δ j * Δb j`,
where `δ = hadamardProd g_a (multidimAct σ' z)` (`\eqref{eqn_NN6}`, `\eqref{eqn_NN8}`). -/
theorem singleLayer_directional_deriv_eq_backprop {n_in n_out : ℕ}
    {Φ : (Fin n_out → ℝ) → ℝ} {W ΔW : Matrix (Fin n_out) (Fin n_in) ℝ}
    {b Δb : Fin n_out → ℝ} {x : Fin n_in → ℝ}
    {σ σ' : ℝ → ℝ} {g_a : Fin n_out → ℝ}
    (hΦ : HasFDerivAt Φ
      (∑ j : Fin n_out,
        g_a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n_out ↦ ℝ) j)
      (multidimAct σ (W.mulVec x + b)))
    (hσ : ∀ j : Fin n_out, HasDerivAt σ (σ' ((W.mulVec x + b) j)) ((W.mulVec x + b) j)) :
    HasDerivAt (fun t : ℝ ↦ Φ (multidimAct σ ((W + t • ΔW).mulVec x + (b + t • Δb))))
      (∑ j : Fin n_out, ∑ k : Fin n_in,
        weightGrad (hadamardProd g_a (multidimAct σ' (W.mulVec x + b))) x j k * ΔW j k +
        ∑ j : Fin n_out, biasGrad (hadamardProd g_a (multidimAct σ' (W.mulVec x + b))) j * Δb j)
      0 := by
  let z : Fin n_out → ℝ := W.mulVec x + b
  let dz : Fin n_out → ℝ := ΔW.mulVec x + Δb
  have hz_path : ∀ t : ℝ, (W + t • ΔW).mulVec x + (b + t • Δb) = z + t • dz := by
    intro t
    ext j
    simp only [z, dz, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    ring
  have hact_deriv : HasDerivAt (fun t : ℝ ↦ multidimAct σ (z + t • dz))
      (hadamardProd (multidimAct σ' z) dz) 0 := by
    rw [hasDerivAt_pi]
    intro j
    have hlin : HasDerivAt (fun t : ℝ ↦ z j + t * dz j) (dz j) 0 :=
      ((hasDerivAt_const (0 : ℝ) (z j)).add ((hasDerivAt_id (0 : ℝ)).mul_const (dz j))).congr_deriv
        (by simp)
    have hσj : HasDerivAt σ (σ' (z j)) (z j + (0 : ℝ) * dz j) := by
      simpa [z] using hσ j
    have hcomp := hσj.comp (0 : ℝ) hlin
    simpa [Function.comp_def, multidimAct_apply, hadamardProd_apply, mul_comm] using hcomp
  have hΦz : HasFDerivAt Φ
      (∑ j : Fin n_out,
        g_a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n_out ↦ ℝ) j)
      (multidimAct σ (z + (0 : ℝ) • dz)) := by
    simpa [z] using hΦ
  have hcomp : HasDerivAt (fun t : ℝ ↦ Φ (multidimAct σ (z + t • dz))) _ 0 :=
    hΦz.comp_hasDerivAt (0 : ℝ) hact_deriv
  have hcongr : (fun t : ℝ ↦ Φ (multidimAct σ ((W + t • ΔW).mulVec x + (b + t • Δb)))) =
      (fun t : ℝ ↦ Φ (multidimAct σ (z + t • dz))) := by
    ext t; rw [hz_path t]
  rw [hcongr]
  refine hcomp.congr_deriv ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    hadamardProd_apply, multidimAct_apply, weightGrad_apply, biasGrad_apply, dz, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, z, mul_add, Finset.mul_sum, mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end Backpropagation

/-! ### Universal differential equations and sensitivity error
(`\eqref{eqn_NN10}`–`\eqref{eqn_NN14}`) -/

section UniversalDifferentialEquations

/-- Trajectory `yHat : ℝ → (Fin n → ℝ)` solves the Universal Differential Equation (UDE)
`dŷ/dt = g(ŷ, t, q, u(ŷ, t, p))` on `I` (`\eqref{eqn_NN10}`). -/
def IsUDESolution {n m : ℕ} {Q P : Type*}
    (g : (Fin n → ℝ) → ℝ → Q → (Fin m → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → ℝ → P → (Fin m → ℝ))
    (q : Q) (p : P) (I : Set ℝ) (yHat : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt yHat (g (yHat t) t q (u (yHat t) t p)) t

lemma isUDESolution_def {n m : ℕ} {Q P : Type*}
    (g : (Fin n → ℝ) → ℝ → Q → (Fin m → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → ℝ → P → (Fin m → ℝ))
    (q : Q) (p : P) (I : Set ℝ) (yHat : ℝ → Fin n → ℝ) :
    IsUDESolution g u q p I yHat ↔
      ∀ t ∈ I, HasDerivAt yHat (g (yHat t) t q (u (yHat t) t p)) t :=
  Iff.rfl

/-- UDE trajectory mean-squared-error loss across `N` observation times `{t^{(i)}}_{i=1}^N`
(`\eqref{eqn_NN12}`). -/
noncomputable def trajectoryMseLoss {N n : ℕ} {P : Type*}
    (tObs : Fin N → ℝ) (yObs : Fin N → Fin n → ℝ)
    (yHat : ℝ → P → Fin n → ℝ) (p : P) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, sampleSquaredError (yObs i) (yHat (tObs i) p)

lemma trajectoryMseLoss_def {N n : ℕ} {P : Type*}
    (tObs : Fin N → ℝ) (yObs : Fin N → Fin n → ℝ)
    (yHat : ℝ → P → Fin n → ℝ) (p : P) :
    trajectoryMseLoss tObs yObs yHat p =
      (1 / (N : ℝ)) * ∑ i : Fin N, sampleSquaredError (yObs i) (yHat (tObs i) p) := rfl

/-- UDE last-layer sensitivity error `\delta^{(L)} = (dL/dŷ · ∂ŷ/∂u) ⊙ σ'(z^{(L)})`
(`\eqref{eqn_NN13}`–`\eqref{eqn_NN14}`). -/
def udeTerminalError {n m : ℕ}
    (dLdy : Fin n → ℝ) (dydU : Matrix (Fin n) (Fin m) ℝ)
    (σ' : ℝ → ℝ) (z_L : Fin m → ℝ) : Fin m → ℝ :=
  hadamardProd (dydU.transpose.mulVec dLdy) (multidimAct σ' z_L)

lemma udeTerminalError_def {n m : ℕ}
    (dLdy : Fin n → ℝ) (dydU : Matrix (Fin n) (Fin m) ℝ)
    (σ' : ℝ → ℝ) (z_L : Fin m → ℝ) :
    udeTerminalError dLdy dydU σ' z_L =
      hadamardProd (dydU.transpose.mulVec dLdy) (multidimAct σ' z_L) := rfl

/-- Matrix-product form `\delta^{(L)} = D^{(L)} (∂ŷ/∂u)^T (dL/dŷ)` of UDE terminal error
(`\eqref{eqn_NN14}`). -/
theorem udeTerminalError_eq_diagMul {n m : ℕ}
    (dLdy : Fin n → ℝ) (dydU : Matrix (Fin n) (Fin m) ℝ)
    (σ' : ℝ → ℝ) (z_L : Fin m → ℝ) :
    udeTerminalError dLdy dydU σ' z_L =
      (diagActDeriv σ' z_L * dydU.transpose).mulVec dLdy := by
  rw [udeTerminalError, ← Matrix.mulVec_mulVec, diagActDeriv_mulVec]

end UniversalDifferentialEquations

end Papers.arxiv_2504_16035
