module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristian F. Nino, Omkar Sudhir Patil, Christopher D. Petersen, Sean Phillips, and Warren E. Dixon,
"Collaborative Spacecraft Servicing under Partial Feedback using Lyapunov-based Deep Neural
Networks", arXiv:2501.04160 (v1), https://arxiv.org/abs/2501.04160. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Papers.arxiv_2501_04160.SpacecraftDynamics
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Layer Lyapunov-Based Deep Neural Networks, Backpropagation, and Taylor Remainder

This module formalizes Section 2.2 and Section 4.1 of `arXiv:2501.04160v1`:

- Multi-layer feedforward deep neural network architecture `LbDNN` (`eq:DNN`), stacked parameter
  index type `LbDNNParamIdx`, total parameter count `LbDNN.paramCount`, and recursive evaluation
  `LbDNN.eval`.
- Backpropagation weight derivative `LbDNN.hasFDerivAt_eval_weight` (`eq:DNN Gradient`) and
  higher-order smoothness `LbDNN.contDiff_eval`.
- First-order Lagrange Taylor remainder `LbDNN.taylorRem`, exact Taylor expansion
  `LbDNN.eval_eq_taylor`, and quadratic remainder bound `LbDNN.norm_taylorRem_le`
  (`eq:TaylorApproximation`).
- Universal function approximation on compact sets `exists_lbDNN_approx_compact` (`eq:LbDNN`) and
  ideal weight bound `IdealWeightsBounded` (`Assumption 3`).

## Main declarations

- `LbDNN`, `LbDNN.layerDim`, `LbDNNParamIdx`, `LbDNN.paramCount`, `LbDNN.paramCount_eq_sum`,
  `LbDNN.weightMat`, `LbDNN.augmentLayer`, `LbDNN.stageEval`, `LbDNN.eval`,
  `LbDNN.stageEval_succ`, `LbDNN.singleHiddenNet`, `LbDNN.eval_one_hidden`
- `LbDNN.contDiff_eval`, `LbDNN.contDiff_eval_weight`
- `LbDNN.taylorRem`, `LbDNN.eval_eq_taylor`, `LbDNN.norm_taylorRem_le`
- `LbDNN.stageFDeriv`, `LbDNN.stageFDeriv_succ`, `LbDNN.hasFDerivAt_eval_weight`
- `exists_lbDNN_approx_compact`, `IdealWeightsBounded`

## Source correspondence

- Section 2.2 (`\label{eq:DNN}`, `\label{eq:DNN Gradient}`): `LbDNN`, `LbDNNParamIdx`,
  `LbDNN.paramCount`, `LbDNN.eval`, `LbDNN.stageEval_succ`, `LbDNN.hasFDerivAt_eval_weight`.
- Section 4.1 (`\label{eq:Omega}`, `\label{eq:LbDNN}`, `\label{eq: parameter estimation error}`,
  `\label{eq:TaylorApproximation}`, `Assumption 3` `\label{Asp: DNN Bounds}`):
  `LbDNN.taylorRem`, `LbDNN.eval_eq_taylor`, `LbDNN.norm_taylorRem_le`,
  `exists_lbDNN_approx_compact`, `IdealWeightsBounded`.

Here `LbDNNParamIdx` indexes all `k + 1` layer transitions `j ∈ {0, ..., k}` matching the total
parameter count `p = ∑_{j=0}^k (L_j + 1) L_{j+1}`, and `LbDNN.norm_taylorRem_le` uses the exact
second Fréchet derivative `iteratedFDeriv ℝ 2` taking values in `EuclideanSpace ℝ (Fin net.outDim)`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_04160

/-! ### 1. Multi-Layer Lb-DNN Architecture, Backpropagation Jacobian, Taylor Remainder & UAT -/

section DeepNeuralNetwork

/-- Fully-connected feedforward Lyapunov-based deep neural network (Lb-DNN) architecture with
`numHidden` hidden layers (`eq:DNN`). -/
structure LbDNN where
  /-- Number of hidden layers `k`. -/
  numHidden : ℕ
  /-- Input dimension `L_0`. -/
  inDim : ℕ
  /-- Output dimension `L_{k+1}`. -/
  outDim : ℕ
  /-- Width `L_{j+1}` of each hidden layer `j : Fin numHidden`. -/
  hiddenDim : Fin numHidden → ℕ
  /-- Scalar activation function `\varsigma : ℝ → ℝ`. -/
  act : ℝ → ℝ

namespace LbDNN

/-- Width `L_m` at layer index `m : Fin (net.numHidden + 2)`, where `0` is the input layer,
`1, ..., numHidden` are hidden layers, and `numHidden + 1` is the output layer. -/
def layerDim (net : LbDNN) (m : Fin (net.numHidden + 2)) : ℕ :=
  if _h0 : (m : ℕ) = 0 then net.inDim
  else if _hk : (m : ℕ) ≤ net.numHidden then net.hiddenDim ⟨(m : ℕ) - 1, by omega⟩
  else net.outDim

@[simp, grind =]
lemma layerDim_zero (net : LbDNN) : net.layerDim 0 = net.inDim := by
  simp [layerDim]

@[simp, grind =]
lemma layerDim_succ_castSucc (net : LbDNN) (j : Fin net.numHidden) :
    net.layerDim ⟨(j : ℕ) + 1, by omega⟩ = net.hiddenDim j := by
  simp [layerDim, j.isLt]

@[simp, grind =]
lemma layerDim_last (net : LbDNN) :
    net.layerDim ⟨net.numHidden + 1, Nat.lt_succ_self _⟩ = net.outDim := by
  simp [layerDim]

end LbDNN

/-- Index type for all scalar weights and biases `V_{j+1} ∈ ℝ^{L_j^a × L_{j+1}}` across stages
`j ∈ {0, ..., k}` of an `LbDNN`. -/
abbrev LbDNNParamIdx (net : LbDNN) :=
  Σ j : Fin (net.numHidden + 1),
    Fin (net.layerDim j.castSucc + 1) × Fin (net.layerDim j.succ)

namespace LbDNN

/-- Total scalar parameter count `p = \sum_{j=0}^k (L_j + 1) L_{j+1}` (`main.tex` line 301). -/
def paramCount (net : LbDNN) : ℕ :=
  Fintype.card (LbDNNParamIdx net)

lemma paramCount_eq_sum (net : LbDNN) :
    net.paramCount =
      ∑ j : Fin (net.numHidden + 1), (net.layerDim j.castSucc + 1) * net.layerDim j.succ := by
  simp [paramCount, Fintype.card_sigma, Fintype.card_prod]

/-- Extract the `(L_j + 1) × L_{j+1}` weight-and-bias matrix `V_{j+1}` at stage `j` from parameter
vector `θ`. -/
def weightMat (net : LbDNN) (θ : EuclideanSpace ℝ (LbDNNParamIdx net))
    (j : Fin (net.numHidden + 1)) :
    Matrix (Fin (net.layerDim j.castSucc + 1)) (Fin (net.layerDim j.succ)) ℝ :=
  Matrix.of fun a b ↦ θ ⟨j, a, b⟩

@[simp, grind =]
lemma weightMat_apply (net : LbDNN) (θ : EuclideanSpace ℝ (LbDNNParamIdx net))
    (j : Fin (net.numHidden + 1)) (a : Fin (net.layerDim j.castSucc + 1))
    (b : Fin (net.layerDim j.succ)) :
    net.weightMat θ j a b = θ ⟨j, a, b⟩ := rfl

/-- Augmented layer output `\phi_j(y) = [\varsigma(y_1), ..., \varsigma(y_{L_j}), 1]^T` for hidden
layers (`m ≥ 1`) or `[\kappa_1, ..., \kappa_{L_0}, 1]^T` for the input layer (`m = 0`). -/
def augmentLayer (act : ℝ → ℝ) {d : ℕ} (applyAct : Bool) (v : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc (if applyAct then fun i ↦ act (v i) else v) 1

@[simp, grind =]
lemma augmentLayer_castSucc (act : ℝ → ℝ) {d : ℕ} (applyAct : Bool) (v : Fin d → ℝ) (i : Fin d) :
    augmentLayer act applyAct v i.castSucc = if applyAct then act (v i) else v i := by
  cases applyAct <;> simp [augmentLayer]

@[simp, grind =]
lemma augmentLayer_last (act : ℝ → ℝ) {d : ℕ} (applyAct : Bool) (v : Fin d → ℝ) :
    augmentLayer act applyAct v (Fin.last d) = 1 := by
  simp [augmentLayer]

/-- Recursive layer pre-activation vector `\varphi_{m-1}` at depth `m ≤ net.numHidden + 1`
(`eq:DNN`). -/
def stageEval (net : LbDNN) (κ : Fin net.inDim → ℝ)
    (θ : EuclideanSpace ℝ (LbDNNParamIdx net)) :
    (m : ℕ) → (hm : m ≤ net.numHidden + 1) →
      (Fin (net.layerDim ⟨m, Nat.lt_succ_of_le hm⟩) → ℝ)
  | 0, _ => fun i ↦ κ (i.cast net.layerDim_zero)
  | j + 1, hj =>
    let hj' : j ≤ net.numHidden + 1 := Nat.le_of_succ_le hj
    let jFin : Fin (net.numHidden + 1) := ⟨j, hj⟩
    let prev := stageEval net κ θ j hj'
    let aug := augmentLayer net.act (decide (0 < j)) prev
    (net.weightMat θ jFin)ᵀ *ᵥ aug

/-- Multi-layer Lb-DNN evaluation `\Phi(\kappa, \theta) = \varphi_k` (`eq:DNN`). -/
def eval (net : LbDNN) (κ : EuclideanSpace ℝ (Fin net.inDim))
    (θ : EuclideanSpace ℝ (LbDNNParamIdx net)) : EuclideanSpace ℝ (Fin net.outDim) :=
  WithLp.toLp 2 (fun i ↦
    net.stageEval κ.ofLp θ (net.numHidden + 1) le_rfl (i.cast net.layerDim_last.symm))

lemma eval_apply (net : LbDNN) (κ : EuclideanSpace ℝ (Fin net.inDim))
    (θ : EuclideanSpace ℝ (LbDNNParamIdx net)) (i : Fin net.outDim) :
    net.eval κ θ i =
      net.stageEval κ.ofLp θ (net.numHidden + 1) le_rfl (i.cast net.layerDim_last.symm) := rfl

lemma eval_zero_hidden (net : LbDNN) (h0 : net.numHidden = 0)
    (κ : EuclideanSpace ℝ (Fin net.inDim)) (θ : EuclideanSpace ℝ (LbDNNParamIdx net))
    (i : Fin net.outDim) :
    net.eval κ θ i =
      ∑ a : Fin (net.layerDim (0 : Fin (net.numHidden + 1)).castSucc + 1),
        augmentLayer net.act false
          (fun j ↦ κ.ofLp (j.cast net.layerDim_zero)) a *
          θ ⟨(0 : Fin (net.numHidden + 1)), a,
            (i.cast net.layerDim_last.symm).cast (by simp [h0])⟩ := by
  rcases net with ⟨nh, iD, oD, hD, aF⟩
  dsimp only at h0 ⊢
  subst h0
  simp only [eval, stageEval, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    weightMat_apply, Fin.zero_eta]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm]
  rfl

/-- Recursive unfolding of `stageEval` at stage `j + 1` (`eq:DNN`). -/
theorem stageEval_succ (net : LbDNN) (κ : Fin net.inDim → ℝ)
    (θ : EuclideanSpace ℝ (LbDNNParamIdx net)) (j : ℕ) (hj : j + 1 ≤ net.numHidden + 1) :
    net.stageEval κ θ (j + 1) hj =
      (net.weightMat θ ⟨j, hj⟩)ᵀ *ᵥ
        augmentLayer net.act (decide (0 < j)) (net.stageEval κ θ j (Nat.le_of_succ_le hj)) := rfl

/-- Canonical single-hidden-layer `LbDNN` architecture (`ℝ^dIn → ℝ^N → ℝ^dOut`). -/
def singleHiddenNet (dIn N dOut : ℕ) (act : ℝ → ℝ) : LbDNN where
  numHidden := 1
  inDim := dIn
  outDim := dOut
  hiddenDim := fun _ ↦ N
  act := act

@[simp]
lemma singleHiddenNet_outDim (dIn N dOut : ℕ) (act : ℝ → ℝ) :
    (singleHiddenNet dIn N dOut act).outDim = dOut := rfl

/-- Explicit single-hidden-layer (`numHidden = 1`) coordinate evaluation of `LbDNN.eval`. -/
theorem eval_one_hidden (dIn N dOut : ℕ) (act : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin dIn))
    (θ : EuclideanSpace ℝ (LbDNNParamIdx (singleHiddenNet dIn N dOut act)))
    (r : Fin dOut) :
    (singleHiddenNet dIn N dOut act).eval κ θ r =
      ∑ m : Fin N,
        θ ⟨⟨1, Nat.one_lt_two⟩, m.castSucc, r⟩ *
          act ((∑ j : Fin dIn, θ ⟨⟨0, Nat.zero_lt_two⟩, j.castSucc, m⟩ * κ j) +
            θ ⟨⟨0, Nat.zero_lt_two⟩, Fin.last dIn, m⟩) +
      θ ⟨⟨1, Nat.one_lt_two⟩, Fin.last N, r⟩ := by
  change
    (∑ a : Fin (N + 1),
      (singleHiddenNet dIn N dOut act).weightMat θ ⟨1, Nat.one_lt_two⟩ a r *
        augmentLayer act true
          (fun i : Fin N ↦
            ∑ b : Fin (dIn + 1),
              (singleHiddenNet dIn N dOut act).weightMat θ ⟨0, Nat.zero_lt_two⟩ b i *
                augmentLayer act false (fun k : Fin dIn ↦ κ k) b) a) = _
  rw [Fin.sum_univ_castSucc]
  simp only [augmentLayer_last, mul_one, augmentLayer_castSucc, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [augmentLayer_last, mul_one, augmentLayer_castSucc, Bool.false_eq_true]
  rfl

private lemma contDiff_stageEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (net : LbDNN) {n : WithTop ℕ∞} (hact : ContDiff ℝ n net.act)
    (κ : E → Fin net.inDim → ℝ) (hκ : ∀ i, ContDiff ℝ n (fun x ↦ κ x i))
    (θ : E → EuclideanSpace ℝ (LbDNNParamIdx net))
    (hθ : ContDiff ℝ n θ) :
    ∀ (m : ℕ) (hm : m ≤ net.numHidden + 1) (b : Fin (net.layerDim ⟨m, Nat.lt_succ_of_le hm⟩)),
      ContDiff ℝ n (fun x ↦ net.stageEval (κ x) (θ x) m hm b) := by
  intro m
  induction m with
  | zero =>
    intro hm b
    simpa [stageEval] using hκ (b.cast net.layerDim_zero)
  | succ j ih =>
    intro hm b
    simp only [stageEval, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, weightMat_apply]
    refine ContDiff.sum fun a _ ↦ ContDiff.mul ?_ ?_
    · refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · simpa [augmentLayer_last] using contDiff_const (𝕜 := ℝ) (E := E) (c := (1 : ℝ))
      · simp only [augmentLayer, Fin.snoc_castSucc]
        by_cases hj0 : 0 < j
        · simp only [decide_eq_true hj0, ↓reduceIte]
          exact hact.comp (ih (Nat.le_of_succ_le hm) i)
        · simp only [decide_eq_false hj0, Bool.false_eq_true, ↓reduceIte]
          exact ih (Nat.le_of_succ_le hm) i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨⟨j, hm⟩, a, b⟩ : LbDNNParamIdx net)).contDiff.comp hθ

/-- Smoothness (`ContDiff ℝ n`) of `LbDNN.eval` jointly in input `κ` and parameter vector `θ`
whenever the scalar activation function `net.act` is `ContDiff ℝ n`. -/
theorem contDiff_eval (net : LbDNN) {n : WithTop ℕ∞} (hact : ContDiff ℝ n net.act) :
    ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin net.inDim) × EuclideanSpace ℝ (LbDNNParamIdx net) ↦
        net.eval p.1 p.2) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp ?_
  refine contDiff_pi.mpr fun i ↦ ?_
  exact contDiff_stageEval net hact
    (fun p : EuclideanSpace ℝ (Fin net.inDim) × EuclideanSpace ℝ (LbDNNParamIdx net) ↦ p.1.ofLp)
    (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst)
    (fun p : EuclideanSpace ℝ (Fin net.inDim) × EuclideanSpace ℝ (LbDNNParamIdx net) ↦ p.2)
    contDiff_snd (net.numHidden + 1) le_rfl (i.cast net.layerDim_last.symm)

/-- Smoothness of `θ ↦ net.eval κ θ` for fixed input `κ` when `net.act` is `ContDiff ℝ n`. -/
theorem contDiff_eval_weight (net : LbDNN) {n : WithTop ℕ∞} (hact : ContDiff ℝ n net.act)
    (κ : EuclideanSpace ℝ (Fin net.inDim)) :
    ContDiff ℝ n (fun θ : EuclideanSpace ℝ (LbDNNParamIdx net) ↦ net.eval κ θ) :=
  (net.contDiff_eval hact).comp (contDiff_const.prodMk contDiff_id)

/-- First-order Taylor remainder `R_1(\tilde{\theta}, \kappa) = \Phi(\kappa, \theta^*) -
\Phi(\kappa, \hat{\theta}) - D_\theta \Phi(\kappa, \hat{\theta})(\theta^* - \hat{\theta})`
(`eq:TaylorApproximation`). -/
noncomputable def taylorRem (net : LbDNN) (κ : EuclideanSpace ℝ (Fin net.inDim))
    (θstar θhat : EuclideanSpace ℝ (LbDNNParamIdx net)) : EuclideanSpace ℝ (Fin net.outDim) :=
  net.eval κ θstar - net.eval κ θhat -
    fderiv ℝ (fun θ ↦ net.eval κ θ) θhat (θstar - θhat)

/-- Exact first-order Taylor expansion identity (`eq:TaylorApproximation`):
`\Phi(\kappa, \theta^*) = \Phi(\kappa, \hat{\theta}) + D_\theta \Phi(\kappa, \hat{\theta})
(\theta^* - \hat{\theta}) + R_1(\tilde{\theta}, \kappa)`. -/
theorem eval_eq_taylor (net : LbDNN) (κ : EuclideanSpace ℝ (Fin net.inDim))
    (θstar θhat : EuclideanSpace ℝ (LbDNNParamIdx net)) :
    net.eval κ θstar = net.eval κ θhat +
      fderiv ℝ (fun θ ↦ net.eval κ θ) θhat (θstar - θhat) +
      net.taylorRem κ θstar θhat := by
  simp [taylorRem]

/-- Quadratic Lagrange remainder bound (`main.tex` line 613): if `net.act` is `C^2` and
`\Vert D^2_\theta \Phi(\kappa, \theta) \Vert \le M` along the segment between `\hat{\theta}` and
`\theta^*` (in particular on any closed ball containing both), then
`\Vert R_1(\tilde{\theta}, \kappa) \Vert \le \frac{M}{2} \Vert \theta^* - \hat{\theta} \Vert ^ 2`.
-/
theorem norm_taylorRem_le (net : LbDNN) (hact : ContDiff ℝ 2 net.act)
    (κ : EuclideanSpace ℝ (Fin net.inDim))
    {θstar θhat : EuclideanSpace ℝ (LbDNNParamIdx net)} {R M : ℝ}
    (hθstar : ‖θstar‖ ≤ R) (hθhat : ‖θhat‖ ≤ R)
    (hM : ∀ θ : EuclideanSpace ℝ (LbDNNParamIdx net), ‖θ‖ ≤ R →
      ‖iteratedFDeriv ℝ 2 (fun θ' ↦ net.eval κ θ') θ‖ ≤ M) :
    ‖net.taylorRem κ θstar θhat‖ ≤ (M / 2) * ‖θstar - θhat‖ ^ 2 := by
  set y := θstar - θhat
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (1 + 1) (fun θ ↦ net.eval κ θ) (θhat + t • y) := fun t _ ↦
    ((net.contDiff_eval_weight hact κ).of_le (by norm_num)).contDiffAt
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv hf
  have hsum :
      (∑ k ∈ Finset.range (1 + 1),
        (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k (fun θ ↦ net.eval κ θ) θhat (fun _ ↦ y)) =
      net.eval κ θhat + fderiv ℝ (fun θ ↦ net.eval κ θ) θhat y := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply,
      Nat.factorial_one, iteratedFDeriv_one_apply]
  have hrem_eq : net.taylorRem κ θstar θhat =
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 1 • iteratedFDeriv ℝ 2 (fun θ ↦ net.eval κ θ) (θhat + t • y) (fun _ ↦ y) := by
    have hxy : θhat + y = θstar := add_sub_cancel θhat θstar
    have h2 : (1 + 1 : ℕ) = 2 := rfl
    rw [hxy, hsum, h2] at htaylor
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at htaylor
    rw [taylorRem, htaylor]
    dsimp [y]
    abel
  rw [hrem_eq]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖θhat + t • y‖ ≤ R := fun t ht ↦ by
    have hrew : θhat + t • y = (1 - t) • θhat + t • θstar := by
      dsimp [y]
      module
    rw [hrew]
    calc
      ‖(1 - t) • θhat + t • θstar‖
          ≤ ‖(1 - t) • θhat‖ + ‖t • θstar‖ := norm_add_le _ _
      _ = |1 - t| * ‖θhat‖ + |t| * ‖θstar‖ := by simp [norm_smul]
      _ = (1 - t) * ‖θhat‖ + t * ‖θstar‖ := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * R + t * R := add_le_add
          (mul_le_mul_of_nonneg_left hθhat (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hθstar ht.1)
      _ = R := by ring
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(1 - t) ^ 1 • iteratedFDeriv ℝ 2 (fun θ ↦ net.eval κ θ) (θhat + t • y) (fun _ ↦ y)‖ ≤
        (1 - t) * (M * ‖y‖ ^ 2) := fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [pow_one, norm_smul, Real.norm_of_nonneg h1t]
    refine mul_le_mul_of_nonneg_left ?_ h1t
    have hop := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 2 (fun θ ↦ net.eval κ θ) (θhat + t • y)) (fun _ : Fin 2 ↦ y)
    have hprod : (∏ _i : Fin 2, ‖y‖) = ‖y‖ ^ 2 := by simp [sq]
    rw [hprod] at hop
    exact hop.trans (mul_le_mul_of_nonneg_right (hM _ (hseg t ht_icc)) (sq_nonneg _))
  have hint_norm :
      ‖∫ t in (0 : ℝ)..1,
          (1 - t) ^ 1 • iteratedFDeriv ℝ 2 (fun θ ↦ net.eval κ θ) (θhat + t • y) (fun _ ↦ y)‖ ≤
        ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖y‖ ^ 2) :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ hbound t (by rwa [Set.uIoc_of_le zero_le_one]))
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
  have hint_val : (∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖y‖ ^ 2)) = (M / 2) * ‖y‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const]
    have h1t : (∫ t in (0 : ℝ)..1, (1 - t)) = (1 / 2 : ℝ) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s - s * s / 2) (1 - t) t := fun t _ ↦ by
        have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
          (hasDerivAt_id t).mul (hasDerivAt_id t)
        refine ((hasDerivAt_id t).sub (hsq.div_const 2)).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
      norm_num
    rw [h1t]
    ring
  exact hint_norm.trans_eq hint_val

/-- Backpropagation stage Jacobian (`eq:DNN Gradient` helper): directional derivative of
`θ ↦ stageEval net κ θ m hm` along `δθ`. -/
noncomputable def stageFDeriv (net : LbDNN) (κ : Fin net.inDim → ℝ)
    (θ δθ : EuclideanSpace ℝ (LbDNNParamIdx net)) :
    (m : ℕ) → (hm : m ≤ net.numHidden + 1) →
      (Fin (net.layerDim ⟨m, Nat.lt_succ_of_le hm⟩) → ℝ)
  | 0, _ => 0
  | j + 1, hj =>
    let hj' : j ≤ net.numHidden + 1 := Nat.le_of_succ_le hj
    let jFin : Fin (net.numHidden + 1) := ⟨j, hj⟩
    let prev := stageEval net κ θ j hj'
    let dprev := stageFDeriv net κ θ δθ j hj'
    let aug := augmentLayer net.act (decide (0 < j)) prev
    let daug : Fin (net.layerDim jFin.castSucc + 1) → ℝ :=
      Fin.snoc (if 0 < j then fun i ↦ deriv net.act (prev i) * dprev i else dprev) 0
    (net.weightMat δθ jFin)ᵀ *ᵥ aug + (net.weightMat θ jFin)ᵀ *ᵥ daug

/-- Recursive unfolding of `stageFDeriv` at stage `j + 1` (`eq:DNN Gradient`). -/
theorem stageFDeriv_succ (net : LbDNN) (κ : Fin net.inDim → ℝ)
    (θ δθ : EuclideanSpace ℝ (LbDNNParamIdx net)) (j : ℕ) (hj : j + 1 ≤ net.numHidden + 1) :
    net.stageFDeriv κ θ δθ (j + 1) hj =
      (net.weightMat δθ ⟨j, hj⟩)ᵀ *ᵥ
          augmentLayer net.act (decide (0 < j)) (net.stageEval κ θ j (Nat.le_of_succ_le hj)) +
        (net.weightMat θ ⟨j, hj⟩)ᵀ *ᵥ
          (Fin.snoc (α := fun _ ↦ ℝ)
            (if 0 < j then
              fun i ↦ deriv net.act (net.stageEval κ θ j (Nat.le_of_succ_le hj) i) *
                net.stageFDeriv κ θ δθ j (Nat.le_of_succ_le hj) i
            else net.stageFDeriv κ θ δθ j (Nat.le_of_succ_le hj)) 0) := rfl

private lemma exists_hasFDerivAt_stageEval_coord (net : LbDNN)
    (hact : Differentiable ℝ net.act) (κ : Fin net.inDim → ℝ)
    (θ : EuclideanSpace ℝ (LbDNNParamIdx net)) :
    ∀ (m : ℕ) (hm : m ≤ net.numHidden + 1)
      (b : Fin (net.layerDim ⟨m, Nat.lt_succ_of_le hm⟩)),
      ∃ L : EuclideanSpace ℝ (LbDNNParamIdx net) →L[ℝ] ℝ,
        HasFDerivAt (fun θ' ↦ net.stageEval κ θ' m hm b) L θ ∧
          ∀ δθ, L δθ = net.stageFDeriv κ θ δθ m hm b := by
  intro m
  induction m with
  | zero =>
    intro hm b
    refine ⟨0, ?_, fun _ ↦ rfl⟩
    simpa [stageEval] using hasFDerivAt_const (κ (b.cast net.layerDim_zero)) θ
  | succ j ih =>
    intro hm b
    choose L hL hLeq using fun i ↦ ih (Nat.le_of_succ_le hm) i
    let daugL : Fin (net.layerDim (⟨j, hm⟩ : Fin (net.numHidden + 1)).castSucc + 1) →
        (EuclideanSpace ℝ (LbDNNParamIdx net) →L[ℝ] ℝ) := fun a ↦
      Fin.lastCases 0 (fun i ↦
        if decide (0 < j) = true then
          deriv net.act (net.stageEval κ θ j (Nat.le_of_succ_le hm) i) • L i
        else L i) a
    have hterm :
        ∀ a : Fin (net.layerDim (⟨j, hm⟩ : Fin (net.numHidden + 1)).castSucc + 1),
          HasFDerivAt
            (fun θ' ↦
              augmentLayer net.act (decide (0 < j))
                (net.stageEval κ θ' j (Nat.le_of_succ_le hm)) a *
              θ' ⟨⟨j, hm⟩, a, b⟩)
            (augmentLayer net.act (decide (0 < j))
                (net.stageEval κ θ j (Nat.le_of_succ_le hm)) a •
                (EuclideanSpace.proj (𝕜 := ℝ) (⟨⟨j, hm⟩, a, b⟩ : LbDNNParamIdx net)) +
              θ ⟨⟨j, hm⟩, a, b⟩ • daugL a) θ := fun a ↦ by
      have hw : HasFDerivAt
          (fun θ' : EuclideanSpace ℝ (LbDNNParamIdx net) ↦ θ' ⟨⟨j, hm⟩, a, b⟩)
          (EuclideanSpace.proj (𝕜 := ℝ) (⟨⟨j, hm⟩, a, b⟩ : LbDNNParamIdx net)) θ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨⟨j, hm⟩, a, b⟩ : LbDNNParamIdx net)).hasFDerivAt
      have haug : HasFDerivAt
          (fun θ' ↦ augmentLayer net.act (decide (0 < j))
            (net.stageEval κ θ' j (Nat.le_of_succ_le hm)) a)
          (daugL a) θ := by
        cases a using Fin.lastCases with
        | last =>
          simpa [daugL, augmentLayer_last] using
            hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ
        | cast i =>
          simp only [daugL, Fin.lastCases_castSucc, augmentLayer, Fin.snoc_castSucc]
          by_cases hj0 : 0 < j
          · simp only [decide_eq_true hj0, ↓reduceIte]
            exact (hact.differentiableAt.hasDerivAt).comp_hasFDerivAt θ (hL i)
          · simp only [decide_eq_false hj0, Bool.false_eq_true, ↓reduceIte]
            exact hL i
      exact haug.mul hw
    have hstage_eq : (fun θ' ↦ net.stageEval κ θ' (j + 1) hm b) =
        fun θ' ↦ ∑ a, augmentLayer net.act (decide (0 < j))
          (net.stageEval κ θ' j (Nat.le_of_succ_le hm)) a * θ' ⟨⟨j, hm⟩, a, b⟩ := by
      ext θ'
      simp [stageEval, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, weightMat_apply]
    rw [hstage_eq]
    refine ⟨_, HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hterm a, fun δθ ↦ ?_⟩
    simp only [stageFDeriv, add_apply, sum_apply, FunLike.coe_smul, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
      weightMat_apply]
    rw [Finset.sum_add_distrib]
    congr 1
    refine congrArg
      (Finset.sum (M := ℝ) (Finset.univ :
        Finset (Fin (net.layerDim (⟨j, hm⟩ : Fin (net.numHidden + 1)).castSucc + 1))))
      (funext fun a ↦ ?_)
    cases a using Fin.lastCases with
    | last =>
      dsimp [daugL]
      simp
    | cast i =>
      dsimp [daugL]
      simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc]
      by_cases hj0 : 0 < j <;> simp [hj0, hLeq i] <;> ring

/-- Backpropagation weight derivative theorem (`eq:DNN Gradient`): for any differentiable
activation function `net.act`, `θ ↦ net.eval κ θ` is Fréchet differentiable with explicit
backpropagation directional derivative `stageFDeriv`. -/
theorem hasFDerivAt_eval_weight (net : LbDNN) (hact : Differentiable ℝ net.act)
    (κ : EuclideanSpace ℝ (Fin net.inDim))
    (θ : EuclideanSpace ℝ (LbDNNParamIdx net)) :
    DifferentiableAt ℝ (fun θ' ↦ net.eval κ θ') θ ∧
      ∀ δθ i, fderiv ℝ (fun θ' ↦ net.eval κ θ') θ δθ i =
        net.stageFDeriv κ.ofLp θ δθ (net.numHidden + 1) le_rfl
          (i.cast net.layerDim_last.symm) := by
  have hcoord : ∀ i : Fin net.outDim,
      DifferentiableAt ℝ (fun θ' ↦ net.eval κ θ' i) θ := fun i ↦
    (exists_hasFDerivAt_stageEval_coord net hact κ.ofLp θ (net.numHidden + 1) le_rfl
      (i.cast net.layerDim_last.symm)).choose_spec.1.differentiableAt
  have hpi : DifferentiableAt ℝ (fun θ' ↦ fun i : Fin net.outDim ↦ net.eval κ θ' i) θ :=
    differentiableAt_pi.mpr hcoord
  have hdiff : DifferentiableAt ℝ (fun θ' ↦ net.eval κ θ') θ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin net.outDim ↦ ℝ)).symm.toContinuousLinearMap
      |>.differentiableAt.comp θ hpi
  refine ⟨hdiff, fun δθ i ↦ ?_⟩
  obtain ⟨L, hL, hLeq⟩ := exists_hasFDerivAt_stageEval_coord net hact κ.ofLp θ
    (net.numHidden + 1) le_rfl (i.cast net.layerDim_last.symm)
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp θ hdiff.hasFDerivAt
  have heq := hL.unique hproj
  exact (congrArg (fun M ↦ M δθ) heq).symm.trans (hLeq δθ)

/-- Universal function approximation on compact sets (`eq:LbDNN`, `main.tex` line 570):
given any continuous function `h : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3)`,
compact radius `Υ > 0`, and tolerance `εBar > 0`, there exist a 1-hidden-layer `Real.sigmoid`
Lb-DNN `net` (`numHidden = 1`) and ideal parameters `θstar` such that
`\Vert \Phi(\kappa, \theta^*) - h(\kappa) \Vert < \overline{\varepsilon}` for all
`\Vert \kappa \Vert \le \Upsilon`. -/
theorem exists_lbDNN_approx_compact
    (h : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (hh : Continuous h) {Υ εBar : ℝ} (hε : 0 < εBar) :
    ∃ (hiddenWidth : ℕ)
      (θstar : EuclideanSpace ℝ
        (LbDNNParamIdx (singleHiddenNet 6 hiddenWidth 3 Real.sigmoid))),
      ∀ κ : EuclideanSpace ℝ (Fin 6), ‖κ‖ ≤ Υ →
        let out : EuclideanSpace ℝ (Fin 3) :=
          (singleHiddenNet 6 hiddenWidth 3 Real.sigmoid).eval κ θstar
        ‖out - h κ‖ < εBar := by
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) Υ) :=
    isCompact_closedBall 0 Υ
  have hcoord : ∀ r : Fin 3, ContinuousOn (fun κ : EuclideanSpace ℝ (Fin 6) ↦ h κ r)
      (Metric.closedBall 0 Υ) := fun r ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp hh).continuousOn
  obtain ⟨N0, W10, b10, w20, b20, h0⟩ :=
    NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK (hcoord 0) (half_pos hε)
  obtain ⟨N1, W11, b11, w21, b21, h1⟩ :=
    NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK (hcoord 1) (half_pos hε)
  obtain ⟨N2, W12, b12, w22, b22, h2⟩ :=
    NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK (hcoord 2) (half_pos hε)
  let Ntot : ℕ := N0 + N1 + N2
  let net : LbDNN := singleHiddenNet 6 Ntot 3 Real.sigmoid
  let hidW : Fin Ntot → Fin 6 → ℝ := fun m j ↦
    if hm0 : (m : ℕ) < N0 then W10 ⟨m, hm0⟩ j
    else if hm1 : (m : ℕ) < N0 + N1 then W11 ⟨m - N0, by omega⟩ j
    else W12 ⟨m - (N0 + N1), by omega⟩ j
  let hidB : Fin Ntot → ℝ := fun m ↦
    if hm0 : (m : ℕ) < N0 then b10 ⟨m, hm0⟩
    else if hm1 : (m : ℕ) < N0 + N1 then b11 ⟨m - N0, by omega⟩
    else b12 ⟨m - (N0 + N1), by omega⟩
  let outW : Fin 3 → Fin Ntot → ℝ := fun r m ↦
    match r with
    | 0 => if hm0 : (m : ℕ) < N0 then w20 ⟨m, hm0⟩ else 0
    | 1 => if hm0 : (m : ℕ) < N0 then 0
           else if hm1 : (m : ℕ) < N0 + N1 then w21 ⟨m - N0, by omega⟩ else 0
    | 2 => if _hm01 : (m : ℕ) < N0 + N1 then 0 else w22 ⟨m - (N0 + N1), by omega⟩
  let outB : Fin 3 → ℝ := ![b20, b21, b22]
  let θstar : EuclideanSpace ℝ (LbDNNParamIdx net) :=
    WithLp.toLp 2 fun idx : LbDNNParamIdx net ↦
      match idx with
      | ⟨⟨0, _⟩, a, m⟩ => Fin.lastCases (hidB m) (fun j ↦ hidW m j) a
      | ⟨⟨1, _⟩, m, r⟩ => Fin.lastCases (outB r) (fun m' ↦ outW r m') m
  refine ⟨Ntot, θstar, fun κ hκ ↦ ?_⟩
  dsimp only
  have hκ_mem : κ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) Υ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hκ
  have heval_coord : ∀ r : Fin 3,
      net.eval κ θstar r =
        match r with
        | 0 => (NeuralNetwork.ANN.singleHiddenLayer W10 b10 w20 b20).realizeEuclidScalar
            Real.sigmoid rfl rfl κ
        | 1 => (NeuralNetwork.ANN.singleHiddenLayer W11 b11 w21 b21).realizeEuclidScalar
            Real.sigmoid rfl rfl κ
        | 2 => (NeuralNetwork.ANN.singleHiddenLayer W12 b12 w22 b22).realizeEuclidScalar
            Real.sigmoid rfl rfl κ := by
    intro r
    rw [eval_one_hidden 6 Ntot 3 Real.sigmoid κ θstar r]
    have hout_r :
        (∑ m : Fin Ntot,
            θstar ⟨⟨1, Nat.one_lt_two⟩, m.castSucc, r⟩ *
              Real.sigmoid ((∑ j : Fin 6, θstar ⟨⟨0, Nat.zero_lt_two⟩, j.castSucc, m⟩ * κ j) +
                θstar ⟨⟨0, Nat.zero_lt_two⟩, Fin.last 6, m⟩)) +
          θstar ⟨⟨1, Nat.one_lt_two⟩, Fin.last Ntot, r⟩ =
          (∑ m : Fin Ntot, outW r m * Real.sigmoid ((∑ j : Fin 6, hidW m j * κ j) + hidB m)) +
            outB r := by
      have h0c : ∀ (j : Fin 6) (m : Fin Ntot),
          θstar ⟨⟨0, Nat.zero_lt_two⟩, j.castSucc, m⟩ = hidW m j := fun j m ↦ by
        simp only [θstar]
        exact Fin.lastCases_castSucc j
      have h0l : ∀ (m : Fin Ntot),
          θstar ⟨⟨0, Nat.zero_lt_two⟩, Fin.last 6, m⟩ = hidB m := fun m ↦ by
        simp only [θstar]
        exact Fin.lastCases_last
      have h1c : ∀ (m : Fin Ntot) (r : Fin 3),
          θstar ⟨⟨1, Nat.one_lt_two⟩, m.castSucc, r⟩ = outW r m := fun m r ↦ by
        simp only [θstar]
        exact Fin.lastCases_castSucc m
      have h1l : ∀ (r : Fin 3),
          θstar ⟨⟨1, Nat.one_lt_two⟩, Fin.last Ntot, r⟩ = outB r := fun r ↦ by
        simp only [θstar]
        exact Fin.lastCases_last
      simp_rw [h1c, h1l, h0c, h0l]
    rw [hout_r]
    have hsplit : ∀ f : Fin Ntot → ℝ,
        ∑ m : Fin Ntot, f m =
          (∑ m : Fin N0, f ⟨m, by omega⟩) +
          (∑ m : Fin N1, f ⟨N0 + m, by omega⟩) +
          (∑ m : Fin N2, f ⟨N0 + N1 + m, by omega⟩) := fun f ↦ by
      let e1 : Fin N0 ⊕ Fin N1 ≃ Fin (N0 + N1) := finSumFinEquiv
      let e2 : Fin (N0 + N1) ⊕ Fin N2 ≃ Fin Ntot := finSumFinEquiv
      rw [← Equiv.sum_comp e2, Fintype.sum_sum_type, ← Equiv.sum_comp e1, Fintype.sum_sum_type]
      congr 1
    rw [hsplit]
    fin_cases r
    · simp only [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer, Matrix.mulVec,
        dotProduct]
      have s0 : (∑ m : Fin N0, outW 0 ⟨m, by omega⟩ *
          Real.sigmoid
            ((∑ j : Fin 6, hidW ⟨m, by omega⟩ j * κ j) + hidB ⟨m, by omega⟩)) =
          ∑ m : Fin N0, w20 m * Real.sigmoid ((∑ j : Fin 6, W10 m j * κ.ofLp j) + b10 m) :=
        Finset.sum_congr rfl fun m _ ↦ by simp [outW, hidW, hidB, m.isLt]
      have s1 : (∑ m : Fin N1, outW 0 ⟨N0 + m, by omega⟩ *
          Real.sigmoid
            ((∑ j : Fin 6, hidW ⟨N0 + m, by omega⟩ j * κ j) + hidB ⟨N0 + m, by omega⟩)) =
          0 := Finset.sum_eq_zero fun m _ ↦ by
        have hlt : ¬ (N0 + (m : ℕ) < N0) := by omega
        simp [outW, hlt]
      have s2 : (∑ m : Fin N2, outW 0 ⟨N0 + N1 + m, by omega⟩ *
          Real.sigmoid ((∑ j : Fin 6, hidW ⟨N0 + N1 + m, by omega⟩ j * κ j) +
            hidB ⟨N0 + N1 + m, by omega⟩)) = 0 := Finset.sum_eq_zero fun m _ ↦ by
        have hlt : ¬ (N0 + N1 + (m : ℕ) < N0) := by omega
        simp [outW, hlt]
      rw [s0, s1, s2, add_zero, add_zero]
      rfl
    · simp only [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer, Matrix.mulVec,
        dotProduct]
      have s0 : (∑ m : Fin N0, outW 1 ⟨m, by omega⟩ *
          Real.sigmoid
            ((∑ j : Fin 6, hidW ⟨m, by omega⟩ j * κ j) + hidB ⟨m, by omega⟩)) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by simp [outW, m.isLt]
      have s1 : (∑ m : Fin N1, outW 1 ⟨N0 + m, by omega⟩ *
          Real.sigmoid
            ((∑ j : Fin 6, hidW ⟨N0 + m, by omega⟩ j * κ j) + hidB ⟨N0 + m, by omega⟩)) =
          ∑ m : Fin N1, w21 m * Real.sigmoid ((∑ j : Fin 6, W11 m j * κ.ofLp j) + b11 m) :=
        Finset.sum_congr rfl fun m _ ↦ by
          have hlt0 : ¬ (N0 + (m : ℕ) < N0) := by omega
          have hlt1 : N0 + (m : ℕ) < N0 + N1 := by omega
          have hsub : N0 + (m : ℕ) - N0 = m := Nat.add_sub_cancel_left N0 m
          simp [outW, hidW, hidB, hlt0, hlt1, hsub]
      have s2 : (∑ m : Fin N2, outW 1 ⟨N0 + N1 + m, by omega⟩ *
          Real.sigmoid ((∑ j : Fin 6, hidW ⟨N0 + N1 + m, by omega⟩ j * κ j) +
            hidB ⟨N0 + N1 + m, by omega⟩)) = 0 := Finset.sum_eq_zero fun m _ ↦ by
        have hlt0 : ¬ (N0 + N1 + (m : ℕ) < N0) := by omega
        have hlt1 : ¬ (N0 + N1 + (m : ℕ) < N0 + N1) := by omega
        simp [outW, hlt0, hlt1]
      rw [s0, s1, s2, zero_add, add_zero]
      rfl
    · simp only [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer, Matrix.mulVec,
        dotProduct]
      have s0 : (∑ m : Fin N0, outW 2 ⟨m, by omega⟩ *
          Real.sigmoid
            ((∑ j : Fin 6, hidW ⟨m, by omega⟩ j * κ j) + hidB ⟨m, by omega⟩)) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by
          have hlt : (m : ℕ) < N0 + N1 := by omega
          simp [outW, hlt]
      have s1 : (∑ m : Fin N1, outW 2 ⟨N0 + m, by omega⟩ *
          Real.sigmoid
            ((∑ j : Fin 6, hidW ⟨N0 + m, by omega⟩ j * κ j) + hidB ⟨N0 + m, by omega⟩)) =
          0 := Finset.sum_eq_zero fun m _ ↦ by
        have hlt : N0 + (m : ℕ) < N0 + N1 := by omega
        simp [outW, hlt]
      have s2 : (∑ m : Fin N2, outW 2 ⟨N0 + N1 + m, by omega⟩ *
          Real.sigmoid ((∑ j : Fin 6, hidW ⟨N0 + N1 + m, by omega⟩ j * κ j) +
            hidB ⟨N0 + N1 + m, by omega⟩)) =
          ∑ m : Fin N2, w22 m * Real.sigmoid ((∑ j : Fin 6, W12 m j * κ.ofLp j) + b12 m) :=
        Finset.sum_congr rfl fun m _ ↦ by
          have hlt0 : ¬ (N0 + N1 + (m : ℕ) < N0) := by omega
          have hlt1 : ¬ (N0 + N1 + (m : ℕ) < N0 + N1) := by omega
          have hsub : N0 + N1 + (m : ℕ) - (N0 + N1) = m := Nat.add_sub_cancel_left (N0 + N1) m
          simp [outW, hidW, hidB, hlt0, hlt1, hsub]
      rw [s0, s1, s2, zero_add, zero_add]
      rfl
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have e0 : |net.eval κ θstar (0 : Fin 3) - h κ (0 : Fin 3)| < εBar / 2 := by
    rw [heval_coord 0]; exact h0 κ hκ_mem
  have e1 : |net.eval κ θstar (1 : Fin 3) - h κ (1 : Fin 3)| < εBar / 2 := by
    rw [heval_coord 1]; exact h1 κ hκ_mem
  have e2 : |net.eval κ θstar (2 : Fin 3) - h κ (2 : Fin 3)| < εBar / 2 := by
    rw [heval_coord 2]; exact h2 κ hκ_mem
  have sq0 : (net.eval κ θstar (0 : Fin 3) - h κ (0 : Fin 3)) ^ 2 < (εBar / 2) ^ 2 := by
    nlinarith [abs_nonneg (net.eval κ θstar (0 : Fin 3) - h κ (0 : Fin 3)),
      sq_abs (net.eval κ θstar (0 : Fin 3) - h κ (0 : Fin 3))]
  have sq1 : (net.eval κ θstar (1 : Fin 3) - h κ (1 : Fin 3)) ^ 2 < (εBar / 2) ^ 2 := by
    nlinarith [abs_nonneg (net.eval κ θstar (1 : Fin 3) - h κ (1 : Fin 3)),
      sq_abs (net.eval κ θstar (1 : Fin 3) - h κ (1 : Fin 3))]
  have sq2 : (net.eval κ θstar (2 : Fin 3) - h κ (2 : Fin 3)) ^ 2 < (εBar / 2) ^ 2 := by
    nlinarith [abs_nonneg (net.eval κ θstar (2 : Fin 3) - h κ (2 : Fin 3)),
      sq_abs (net.eval κ θstar (2 : Fin 3) - h κ (2 : Fin 3))]
  change (net.eval κ θstar (0 : Fin 3) - h κ (0 : Fin 3)) ^ 2 +
      (net.eval κ θstar (1 : Fin 3) - h κ (1 : Fin 3)) ^ 2 +
      (net.eval κ θstar (2 : Fin 3) - h κ (2 : Fin 3)) ^ 2 <
    εBar ^ 2
  nlinarith

end LbDNN

/-- Assumption 3 (`\label{Asp: DNN Bounds}`): there exists a known positive constant
`\overline{\theta} > 0` bounding `\max_{i \in V} \Vert \theta_i^* \Vert \le \overline{\theta}`. -/
def IdealWeightsBounded {N p : ℕ} (θbar : ℝ) (θstar : Fin N → EuclideanSpace ℝ (Fin p)) : Prop :=
  0 < θbar ∧ ∀ i : Fin N, ‖θstar i‖ ≤ θbar

end DeepNeuralNetwork

end Papers.arxiv_2501_04160
