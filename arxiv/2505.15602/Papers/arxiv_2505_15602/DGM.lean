module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cheridito, Jean-Loup Dupret,
   Donatien Hainaut, "Deep Learning for Continuous-Time Stochastic Control with Jumps",
   arXiv:2505.15602 (v3), https://arxiv.org/abs/2505.15602. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2505_15602.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Deep Galerkin Method (DGM) Neural Network Architecture, Activations, and $C^2$ Regularity

Formalization of the Deep Galerkin Method (DGM) recurrent highway neural network architecture,
classical feedforward neural networks, value and control network parameterizations, concrete smooth
activations, and $C^k$ / $C^2$ / jump-diffusion test-space regularity from Patrick Cheridito,
Jean-Loup Dupret, and Donatien Hainaut, *"Deep Learning for Continuous-Time Stochastic Control with
Jumps"* (`arXiv:2505.15602v3`), proved under standard Lean axioms.

## Main declarations

* Coordinatewise operations and space-time embedding: `dgmMapActivation`, `dgmHadamard`, `dgmOne`,
  `dgmAffine`, `dgmSpaceTimeVec`.
* DGM layer weights, gates, and skip-connected recurrence: `DgmLayerWeights`, `dgmInitialLayer`,
  `dgmGateZ`, `dgmGateG`, `dgmGateR`, `dgmGateH`, `dgmLayerStep`, `dgmHiddenState`,
  `dgmMarkovLayerStep`, `dgmMarkovHiddenState`, `dgmNetworkEval`, `dgmNetworkEvalWithOutAct`.
* Space-time value, control, and classical feedforward networks: `DgmValueWeights`, `dgmValueNet`,
  `DgmControlWeights`, `dgmControlNet`, `MlpWeights`, `mlpHiddenState`, `mlpControlNet`.
* Arbitrary-order $C^k$, $C^2$, measurability, and jump-control regularity bridges:
  `contDiff_dgmHiddenState`, `contDiff_two_dgmHiddenState`, `contDiff_dgmMarkovHiddenState`,
  `contDiff_dgmValueNet`, `contDiff_two_dgmValueNet`, `contDiffOn_two_dgmValueNet`,
  `contDiff_dgmControlNet`, `contDiff_two_dgmControlNet`, `measurable_dgmControlNet`,
  `contDiff_mlpControlNet`, `contDiff_two_mlpControlNet`, `isInJumpCtrlSpace_dgmValueNet`,
  `isInJumpCtrlSpace_dgmValueNet_of_bounded_out`, `isInJumpCtrlSpace_dgmValueNet_of_bounded_jump`,
  `isInJumpCtrlSpace_dgmValueNet_tanh_softplus`.
* Concrete canonical activations (`Real.tanh`, `Real.softplus`, `Real.sigmoid`) and range/regularity
  properties: `contDiff_dgmTanh`, `contDiff_two_dgmTanh`, `tanh_mem_Ioo`, `contDiff_softplus`,
  `contDiff_two_softplus`, `dgmValueNet_softplus_pos`, `contDiff_two_dgmValueNet_tanh_softplus`,
  `contDiff_dgmMapActivation_softplus`, `contDiff_two_dgmMapActivation_softplus`,
  `dgmMapActivation_softplus_mem_posOrthant`, `contDiff_two_dgmControlNet_tanh_softplus`,
  `dgmControlNet_softplus_mem_posOrthant`, `contDiff_two_mlpControlNet_tanh_softplus`,
  `mlpControlNet_softplus_mem_posOrthant`, `sigmoid_mem_Ioo`, `contDiff_sigmoid`,
  `contDiff_two_sigmoid`, `contDiff_two_dgmMapActivation_sigmoid`,
  `dgmMapActivation_sigmoid_mem_openCube`, `dgmControlNet_sigmoid_mem_openCube`,
  `mlpControlNet_sigmoid_mem_openCube`.

## Source correspondence

* `GPI2.tex`:
  * Appendix B (`\label{dgm}`, Figure `\label{U_S process}`, `Figs/DGM_bird.png`, lines 786–823):
    `DgmLayerWeights`, `dgmInitialLayer`, `dgmGateZ`, `dgmGateG` (evaluated at initial encoding
    $S^1$ across all layers $\ell = 1, \ldots, L$), `dgmGateR`, `dgmGateH`, `dgmLayerStep`,
    `dgmHiddenState`, `DgmValueWeights`, `dgmValueNet`, `DgmControlWeights`, `dgmControlNet`,
    `contDiff_two_dgmTanh`, `contDiff_two_softplus`, `contDiff_two_dgmValueNet_tanh_softplus`,
    `contDiff_two_dgmControlNet_tanh_id`, `contDiff_two_dgmControlNet_tanh_softplus`,
    `dgmControlNet_softplus_mem_posOrthant` (in `v3`, line 815 uses identity for
    $\sigma_{\alpha_{\mathrm{out}}}$ in Example 5.1 `\label{Sec:LQR}` and `softplus` in Example 5.2
    `\label{exo2}` for $A = \mathbb{R}_+^{n+1}$, replacing the earlier `sigmoid` choice).
  * Section 2 (`\label{Section2}`, Footnote 4, line 269): `contDiff_two_dgmValueNet`,
    `contDiffOn_two_dgmValueNet`, `measurable_dgmControlNet`, `isInJumpCtrlSpace_dgmValueNet`,
    `isInJumpCtrlSpace_dgmValueNet_of_bounded_out`,
    `isInJumpCtrlSpace_dgmValueNet_of_bounded_jump`, `isInJumpCtrlSpace_dgmValueNet_tanh_softplus`.
  * Appendix D.1 (`\label{optcv}`, lines 1073–1074): `MlpWeights`, `mlpHiddenState`,
    `mlpControlNet`, `contDiff_two_mlpControlNet`, `contDiff_dgmMapActivation_softplus`,
    `contDiff_two_dgmMapActivation_softplus`, `dgmMapActivation_softplus_mem_posOrthant`,
    `contDiff_two_mlpControlNet_tanh_softplus`, `mlpControlNet_softplus_mem_posOrthant` (4-hidden-
    layer feedforward NN with `softplus` output activation for $A = \mathbb{R}_+^{n+1}$; general
    bounded-cube `Real.sigmoid` theorems `sigmoid_mem_Ioo` through
    `mlpControlNet_sigmoid_mem_openCube` are retained for bounded cube action sets $A = (0, 1)^m$).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15602

open Filter MeasureTheory ProbabilityTheory Topology

/-! ### Coordinatewise operations and space-time vector embedding -/

section VectorOps

variable {d dIn N n m : ℕ}

/-- Coordinatewise application of a scalar activation function $\sigma : \mathbb{R} \to \mathbb{R}$
on `EuclideanSpace ℝ (Fin N)`. -/
def dgmMapActivation (σAct : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ σAct (v i)

theorem dgmMapActivation_def (σAct : ℝ → ℝ) :
    dgmMapActivation (N := N) σAct = fun v ↦ WithLp.toLp 2 fun i ↦ σAct (v i) := by
  ext v i; rw [dgmMapActivation]

@[simp, grind =]
theorem dgmMapActivation_apply (σAct : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    dgmMapActivation σAct v i = σAct (v i) := by rw [dgmMapActivation]

/-- Coordinatewise application of the identity scalar map acts as the identity. -/
@[simp, grind =]
theorem dgmMapActivation_id (v : EuclideanSpace ℝ (Fin N)) : dgmMapActivation id v = v := by
  ext i; simp

/-- Coordinatewise Hadamard product $u \odot v$ on `EuclideanSpace ℝ (Fin N)`. -/
def dgmHadamard (u v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ u i * v i

theorem dgmHadamard_def :
    dgmHadamard (N := N) = fun u v ↦ WithLp.toLp 2 fun i ↦ u i * v i := by
  ext u v i; rw [dgmHadamard]

@[simp, grind =]
theorem dgmHadamard_apply (u v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    dgmHadamard u v i = u i * v i := by rw [dgmHadamard]

/-- The all-ones vector $1 \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ N)$ appearing in
the highway gate complement $1 - G^\ell$. -/
def dgmOne (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

theorem dgmOne_def (N : ℕ) : dgmOne N = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by
  ext i; rw [dgmOne]

@[simp, grind =]
theorem dgmOne_apply (N : ℕ) (i : Fin N) : dgmOne N i = 1 := by rw [dgmOne]

/-- Commutativity of the coordinatewise Hadamard product. -/
theorem dgmHadamard_comm (u v : EuclideanSpace ℝ (Fin N)) :
    dgmHadamard u v = dgmHadamard v u := by ext i; simp [mul_comm]

/-- Associativity of the coordinatewise Hadamard product. -/
theorem dgmHadamard_assoc (u v w : EuclideanSpace ℝ (Fin N)) :
    dgmHadamard (dgmHadamard u v) w = dgmHadamard u (dgmHadamard v w) := by ext i; simp [mul_assoc]

/-- Left distributivity of the Hadamard product over vector addition. -/
theorem dgmHadamard_add_left (u v w : EuclideanSpace ℝ (Fin N)) :
    dgmHadamard (u + v) w = dgmHadamard u w + dgmHadamard v w := by ext i; simp [add_mul]

/-- Right distributivity of the Hadamard product over vector addition. -/
theorem dgmHadamard_add_right (u v w : EuclideanSpace ℝ (Fin N)) :
    dgmHadamard u (v + w) = dgmHadamard u v + dgmHadamard u w := by ext i; simp [mul_add]

@[simp, grind =]
theorem dgmHadamard_one_left (v : EuclideanSpace ℝ (Fin N)) : dgmHadamard (dgmOne N) v = v := by
  ext i; simp

@[simp, grind =]
theorem dgmHadamard_one_right (v : EuclideanSpace ℝ (Fin N)) : dgmHadamard v (dgmOne N) = v := by
  ext i; simp

@[simp, grind =]
theorem dgmHadamard_zero_left (v : EuclideanSpace ℝ (Fin N)) : dgmHadamard 0 v = 0 := by
  ext i; simp

@[simp, grind =]
theorem dgmHadamard_zero_right (v : EuclideanSpace ℝ (Fin N)) : dgmHadamard v 0 = 0 := by
  ext i; simp

/-- Highway gate partition-of-unity identity $(1 - g) \odot v + g \odot v = v$. -/
@[simp, grind =]
theorem dgmHadamard_one_sub_add_cancel (g v : EuclideanSpace ℝ (Fin N)) :
    dgmHadamard (dgmOne N - g) v + dgmHadamard g v = v := by ext i; simp [sub_mul]

/-- Continuous affine transformation $W v + b$ between Euclidean spaces. -/
def dgmAffine (W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin N) :=
  W v + b

theorem dgmAffine_def (W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) : dgmAffine W b = fun v ↦ W v + b := by
  ext v i; rw [dgmAffine]

@[simp, grind =]
theorem dgmAffine_apply (W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin n)) :
    dgmAffine W b v = W v + b := by rw [dgmAffine]

/-- Continuous linear embedding packing `(t, x) : ℝ × EuclideanSpace ℝ (Fin d)` into
`EuclideanSpace ℝ (Fin (d + 1))` with coordinate `0` equal to `t` and `j.succ` equal to `x j`. -/
def dgmSpaceTimeVec (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      Fin.cases (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))
        (fun j ↦ (EuclideanSpace.proj j).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) i)

theorem dgmSpaceTimeVec_def (d : ℕ) :
    dgmSpaceTimeVec d =
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          Fin.cases (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))
            (fun j ↦ (EuclideanSpace.proj j).comp
              (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) i) := by
  rw [dgmSpaceTimeVec]

@[simp, grind =]
theorem dgmSpaceTimeVec_apply_zero (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    dgmSpaceTimeVec d p 0 = p.1 := by rw [dgmSpaceTimeVec]; rfl

@[simp, grind =]
theorem dgmSpaceTimeVec_apply_succ (p : ℝ × EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    dgmSpaceTimeVec d p j.succ = p.2 j := by rw [dgmSpaceTimeVec]; rfl

/-- Explicit `Fin.cons` representation of `dgmSpaceTimeVec d (t, x)`. -/
theorem dgmSpaceTimeVec_eq_cons (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dgmSpaceTimeVec d (t, x) = WithLp.toLp 2 (Fin.cons t fun j ↦ x j) := by
  ext i; cases i using Fin.cases <;> simp

/-- Injectivity of the space-time linear embedding `dgmSpaceTimeVec d`. -/
theorem dgmSpaceTimeVec_injective (d : ℕ) : Function.Injective (dgmSpaceTimeVec d) := by
  intro p q hpq
  ext
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0) hpq
  · rename_i j
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v j.succ) hpq

end VectorOps

/-! ### Deep Galerkin Method recurrent highway layers and value/control networks -/

section Architecture

variable {d dIn N m : ℕ}

/-- Initial DGM dense encoding layer $S^1(u) := \sigma_V(W^1 u + b^1)$. -/
def dgmInitialLayer (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin N) :=
  dgmMapActivation σV (W₁ u + b₁)

theorem dgmInitialLayer_def (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) :
    dgmInitialLayer σV W₁ b₁ = fun u ↦ dgmMapActivation σV (W₁ u + b₁) := by
  ext u i; rw [dgmInitialLayer]

@[simp, grind =]
theorem dgmInitialLayer_apply (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin dIn)) :
    dgmInitialLayer σV W₁ b₁ u = dgmMapActivation σV (W₁ u + b₁) := by rw [dgmInitialLayer]

/-- Weight operators and bias vectors of a single Deep Galerkin Method recurrent highway layer
$\ell$ with input dimension `dIn` and hidden width `N`:
$(U^{z,\ell}, W^{z,\ell}, b^{z,\ell},\ U^{g,\ell}, W^{g,\ell}, b^{g,\ell},\
U^{r,\ell}, W^{r,\ell}, b^{r,\ell},\ U^{h,\ell}, W^{h,\ell}, b^{h,\ell})$. -/
@[ext]
structure DgmLayerWeights (dIn N : ℕ) where
  /-- Input weight operator $U^{z,\ell}$ for the update gate $Z^\ell$. -/
  Uz : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Hidden-state weight operator $W^{z,\ell}$ for the update gate $Z^\ell$. -/
  Wz : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Bias vector $b^{z,\ell}$ for the update gate $Z^\ell$. -/
  bz : EuclideanSpace ℝ (Fin N)
  /-- Input weight operator $U^{g,\ell}$ for the highway gate $G^\ell$. -/
  Ug : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Skip-connection weight operator $W^{g,\ell}$ for the highway gate $G^\ell$. -/
  Wg : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Bias vector $b^{g,\ell}$ for the highway gate $G^\ell$. -/
  bg : EuclideanSpace ℝ (Fin N)
  /-- Input weight operator $U^{r,\ell}$ for the reset gate $R^\ell$. -/
  Ur : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Hidden-state weight operator $W^{r,\ell}$ for the reset gate $R^\ell$. -/
  Wr : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Bias vector $b^{r,\ell}$ for the reset gate $R^\ell$. -/
  br : EuclideanSpace ℝ (Fin N)
  /-- Input weight operator $U^{h,\ell}$ for the candidate hidden state $H^\ell$. -/
  Uh : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Hidden-state weight operator $W^{h,\ell}$ for the candidate hidden state $H^\ell$. -/
  Wh : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Bias vector $b^{h,\ell}$ for the candidate hidden state $H^\ell$. -/
  bh : EuclideanSpace ℝ (Fin N)

/-- Zero-initialized DGM recurrent highway layer weights. -/
instance instInhabitedDgmLayerWeights : Inhabited (DgmLayerWeights dIn N) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- DGM update gate $Z^\ell(u, S^\ell) := \sigma_V(U^{z,\ell} u + W^{z,\ell} S^\ell + b^{z,\ell})$.
-/
def dgmGateZ (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) (S : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  dgmMapActivation σV (layer.Uz u + layer.Wz S + layer.bz)

theorem dgmGateZ_def (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N) :
    dgmGateZ σV layer = fun u S ↦ dgmMapActivation σV (layer.Uz u + layer.Wz S + layer.bz) := by
  ext u S i; rw [dgmGateZ]

@[simp, grind =]
theorem dgmGateZ_apply (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) (S : EuclideanSpace ℝ (Fin N)) :
    dgmGateZ σV layer u S = dgmMapActivation σV (layer.Uz u + layer.Wz S + layer.bz) := by
  rw [dgmGateZ]

/-- DGM highway gate $G^\ell(u, S^1) := \sigma_V(U^{g,\ell} u + W^{g,\ell} S^1 + b^{g,\ell})$. -/
def dgmGateG (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) (S₁ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  dgmMapActivation σV (layer.Ug u + layer.Wg S₁ + layer.bg)

theorem dgmGateG_def (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N) :
    dgmGateG σV layer = fun u S₁ ↦ dgmMapActivation σV (layer.Ug u + layer.Wg S₁ + layer.bg) := by
  ext u S₁ i; rw [dgmGateG]

@[simp, grind =]
theorem dgmGateG_apply (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) (S₁ : EuclideanSpace ℝ (Fin N)) :
    dgmGateG σV layer u S₁ = dgmMapActivation σV (layer.Ug u + layer.Wg S₁ + layer.bg) := by
  rw [dgmGateG]

/-- DGM reset gate $R^\ell(u, S^\ell) := \sigma_V(U^{r,\ell} u + W^{r,\ell} S^\ell + b^{r,\ell})$.
-/
def dgmGateR (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) (S : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  dgmMapActivation σV (layer.Ur u + layer.Wr S + layer.br)

theorem dgmGateR_def (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N) :
    dgmGateR σV layer = fun u S ↦ dgmMapActivation σV (layer.Ur u + layer.Wr S + layer.br) := by
  ext u S i; rw [dgmGateR]

@[simp, grind =]
theorem dgmGateR_apply (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) (S : EuclideanSpace ℝ (Fin N)) :
    dgmGateR σV layer u S = dgmMapActivation σV (layer.Ur u + layer.Wr S + layer.br) := by
  rw [dgmGateR]

/-- DGM candidate hidden state
$H^\ell(u, S^\ell) := \sigma_V(U^{h,\ell} u + W^{h,\ell}(S^\ell \odot R^\ell(u, S^\ell)) +
b^{h,\ell})$. -/
def dgmGateH (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) (S : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  dgmMapActivation σV (layer.Uh u + layer.Wh (dgmHadamard S (dgmGateR σV layer u S)) + layer.bh)

theorem dgmGateH_def (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N) :
    dgmGateH σV layer = fun u S ↦
      dgmMapActivation σV
        (layer.Uh u + layer.Wh (dgmHadamard S (dgmGateR σV layer u S)) + layer.bh) := by
  ext u S i; rw [dgmGateH]

@[simp, grind =]
theorem dgmGateH_apply (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) (S : EuclideanSpace ℝ (Fin N)) :
    dgmGateH σV layer u S =
      dgmMapActivation σV
        (layer.Uh u + layer.Wh (dgmHadamard S (dgmGateR σV layer u S)) + layer.bh) := by
  rw [dgmGateH]

/-- Single DGM recurrent highway layer transition with skip connection from the initial encoding
$S^1$ into the highway gate $G^\ell$:
$S^{\ell+1}(u, S^1, S^\ell) := (1 - G^\ell(u, S^1)) \odot H^\ell(u, S^\ell) +
Z^\ell(u, S^\ell) \odot S^\ell$. -/
def dgmLayerStep (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) (S₁ S : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  dgmHadamard (dgmOne N - dgmGateG σV layer u S₁) (dgmGateH σV layer u S) +
    dgmHadamard (dgmGateZ σV layer u S) S

theorem dgmLayerStep_def (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N) :
    dgmLayerStep σV layer = fun u S₁ S ↦
      dgmHadamard (dgmOne N - dgmGateG σV layer u S₁) (dgmGateH σV layer u S) +
        dgmHadamard (dgmGateZ σV layer u S) S := by
  ext u S₁ S i; rw [dgmLayerStep]

@[simp, grind =]
theorem dgmLayerStep_apply (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) (S₁ S : EuclideanSpace ℝ (Fin N)) :
    dgmLayerStep σV layer u S₁ S =
      dgmHadamard (dgmOne N - dgmGateG σV layer u S₁) (dgmGateH σV layer u S) +
        dgmHadamard (dgmGateZ σV layer u S) S := by rw [dgmLayerStep]

/-- Multi-layer DGM hidden state $S^{L+1}(u)$ obtained by folding $L$ recurrent highway layers
starting from $S^1(u) = \sigma_V(W^1 u + b^1)$, feeding $S^1(u)$ into every highway gate $G^\ell$
and the running state $S^\ell(u)$ into $Z^\ell$, $R^\ell$, and $H^\ell$. -/
def dgmHiddenState (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (u : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin N) :=
  let S₁ := dgmInitialLayer σV W₁ b₁ u
  layers.foldl (fun S layer ↦ dgmLayerStep σV layer u S₁ S) S₁

theorem dgmHiddenState_def (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N)) :
    dgmHiddenState σV W₁ b₁ layers = fun u ↦
      let S₁ := dgmInitialLayer σV W₁ b₁ u
      layers.foldl (fun S layer ↦ dgmLayerStep σV layer u S₁ S) S₁ := by
  ext u i; rw [dgmHiddenState]

theorem dgmHiddenState_apply (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (u : EuclideanSpace ℝ (Fin dIn)) :
    dgmHiddenState σV W₁ b₁ layers u =
      layers.foldl (fun S layer ↦ dgmLayerStep σV layer u (dgmInitialLayer σV W₁ b₁ u) S)
        (dgmInitialLayer σV W₁ b₁ u) := by rw [dgmHiddenState]

@[simp, grind =]
theorem dgmHiddenState_nil (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin dIn)) :
    dgmHiddenState σV W₁ b₁ [] u = dgmInitialLayer σV W₁ b₁ u := by rw [dgmHiddenState]; rfl

@[simp, grind =]
theorem dgmHiddenState_concat (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (layer : DgmLayerWeights dIn N) (u : EuclideanSpace ℝ (Fin dIn)) :
    dgmHiddenState σV W₁ b₁ (layers ++ [layer]) u =
      dgmLayerStep σV layer u (dgmInitialLayer σV W₁ b₁ u)
        (dgmHiddenState σV W₁ b₁ layers u) := by simp [dgmHiddenState_apply]

/-- Markovian highway-layer transition variant in which $G^\ell$ receives the current layer state
$S^\ell$ rather than the initial encoding $S^1$. -/
def dgmMarkovLayerStep (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) (S : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  dgmLayerStep σV layer u S S

theorem dgmMarkovLayerStep_def (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N) :
    dgmMarkovLayerStep σV layer = fun u S ↦ dgmLayerStep σV layer u S S := by
  ext u S i; rw [dgmMarkovLayerStep]

@[simp, grind =]
theorem dgmMarkovLayerStep_apply (σV : ℝ → ℝ) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) (S : EuclideanSpace ℝ (Fin N)) :
    dgmMarkovLayerStep σV layer u S = dgmLayerStep σV layer u S S := by rw [dgmMarkovLayerStep]

/-- Multi-layer Markovian DGM hidden state variant in which every highway gate $G^\ell$ is
evaluated at the current state $S^\ell$. -/
def dgmMarkovHiddenState (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (u : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin N) :=
  layers.foldl (fun S layer ↦ dgmMarkovLayerStep σV layer u S) (dgmInitialLayer σV W₁ b₁ u)

theorem dgmMarkovHiddenState_def (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N)) :
    dgmMarkovHiddenState σV W₁ b₁ layers = fun u ↦
      layers.foldl (fun S layer ↦ dgmMarkovLayerStep σV layer u S)
        (dgmInitialLayer σV W₁ b₁ u) := by
  ext u i; rw [dgmMarkovHiddenState]

theorem dgmMarkovHiddenState_apply (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (u : EuclideanSpace ℝ (Fin dIn)) :
    dgmMarkovHiddenState σV W₁ b₁ layers u =
      layers.foldl (fun S layer ↦ dgmMarkovLayerStep σV layer u S)
        (dgmInitialLayer σV W₁ b₁ u) := by rw [dgmMarkovHiddenState]

@[simp, grind =]
theorem dgmMarkovHiddenState_nil (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin dIn)) :
    dgmMarkovHiddenState σV W₁ b₁ [] u = dgmInitialLayer σV W₁ b₁ u := by
  rw [dgmMarkovHiddenState]; rfl

@[simp, grind =]
theorem dgmMarkovHiddenState_concat (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (layer : DgmLayerWeights dIn N) (u : EuclideanSpace ℝ (Fin dIn)) :
    dgmMarkovHiddenState σV W₁ b₁ (layers ++ [layer]) u =
      dgmMarkovLayerStep σV layer u (dgmMarkovHiddenState σV W₁ b₁ layers u) := by
  simp [dgmMarkovHiddenState_apply]

/-- For a single recurrent layer ($L = 1$), the $S^1$-skip and Markovian DGM hidden states coincide
identically since $S^\ell = S^1$ at $\ell = 1$. -/
theorem dgmMarkovHiddenState_singleton (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layer : DgmLayerWeights dIn N)
    (u : EuclideanSpace ℝ (Fin dIn)) :
    dgmMarkovHiddenState σV W₁ b₁ [layer] u = dgmHiddenState σV W₁ b₁ [layer] u := by
  rw [dgmMarkovHiddenState_apply, dgmHiddenState_apply]; rfl

/-- General Euclidean-input DGM scalar readout $W S^{L+1}(u) + b$. -/
def dgmNetworkEval (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (WOut : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (bOut : ℝ) (u : EuclideanSpace ℝ (Fin dIn)) : ℝ :=
  WOut (dgmHiddenState σV W₁ b₁ layers u) + bOut

theorem dgmNetworkEval_def (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (WOut : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (bOut : ℝ) :
    dgmNetworkEval σV W₁ b₁ layers WOut bOut = fun u ↦
      WOut (dgmHiddenState σV W₁ b₁ layers u) + bOut := by
  ext u; rw [dgmNetworkEval]

@[simp, grind =]
theorem dgmNetworkEval_apply (σV : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (WOut : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (bOut : ℝ) (u : EuclideanSpace ℝ (Fin dIn)) :
    dgmNetworkEval σV W₁ b₁ layers WOut bOut u =
      WOut (dgmHiddenState σV W₁ b₁ layers u) + bOut := by rw [dgmNetworkEval]

/-- General Euclidean-input DGM evaluation composed with a scalar output activation
$\sigma_{\mathrm{out}}(W S^{L+1}(u) + b)$. -/
def dgmNetworkEvalWithOutAct (σV σOut : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (WOut : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (bOut : ℝ) (u : EuclideanSpace ℝ (Fin dIn)) : ℝ :=
  σOut (dgmNetworkEval σV W₁ b₁ layers WOut bOut u)

theorem dgmNetworkEvalWithOutAct_def (σV σOut : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (WOut : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (bOut : ℝ) :
    dgmNetworkEvalWithOutAct σV σOut W₁ b₁ layers WOut bOut = fun u ↦
      σOut (dgmNetworkEval σV W₁ b₁ layers WOut bOut u) := by
  ext u; rw [dgmNetworkEvalWithOutAct]

@[simp, grind =]
theorem dgmNetworkEvalWithOutAct_apply (σV σOut : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (WOut : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (bOut : ℝ) (u : EuclideanSpace ℝ (Fin dIn)) :
    dgmNetworkEvalWithOutAct σV σOut W₁ b₁ layers WOut bOut u =
      σOut (dgmNetworkEval σV W₁ b₁ layers WOut bOut u) := by rw [dgmNetworkEvalWithOutAct]

/-- Complete weight tuple $\theta = (W^1, b^1, (\text{layer}_\ell)_{\ell=1}^L, W, b)$ of a
space-time DGM value neural network $V_\theta : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ with
spatial dimension `d` and hidden width `N`. -/
@[ext]
structure DgmValueWeights (d N : ℕ) where
  /-- Initial dense-layer weight operator $W^1$ acting on embedded space-time $(t, x)$. -/
  W1 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Initial dense-layer bias vector $b^1$. -/
  b1 : EuclideanSpace ℝ (Fin N)
  /-- List of $L$ recurrent DGM highway layer weight tuples (producing $L + 1$ hidden layers). -/
  layers : List (DgmLayerWeights (d + 1) N)
  /-- Output dense-layer linear functional $W$. -/
  W : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ
  /-- Output dense-layer scalar bias $b$. -/
  b : ℝ

/-- Zero-initialized space-time DGM value network weights. -/
instance instInhabitedDgmValueWeights : Inhabited (DgmValueWeights d N) :=
  ⟨⟨0, 0, [], 0, 0⟩⟩

/-- Space-time DGM value network evaluation
$V_\theta(t, x) := \sigma_{V_{\mathrm{out}}}(W \cdot S^{L+1}(t, x) + b)$ on
`ℝ × EuclideanSpace ℝ (Fin d)`. -/
def dgmValueNet (σV σOut : ℝ → ℝ) (θ : DgmValueWeights d N)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  σOut (θ.W (dgmHiddenState σV θ.W1 θ.b1 θ.layers (dgmSpaceTimeVec d p)) + θ.b)

theorem dgmValueNet_def (σV σOut : ℝ → ℝ) (θ : DgmValueWeights d N) :
    dgmValueNet σV σOut θ = fun p ↦
      σOut (θ.W (dgmHiddenState σV θ.W1 θ.b1 θ.layers (dgmSpaceTimeVec d p)) + θ.b) := by
  ext p; rw [dgmValueNet]

@[simp, grind =]
theorem dgmValueNet_apply (σV σOut : ℝ → ℝ) (θ : DgmValueWeights d N)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    dgmValueNet σV σOut θ p =
      σOut (θ.W (dgmHiddenState σV θ.W1 θ.b1 θ.layers (dgmSpaceTimeVec d p)) + θ.b) := by
  rw [dgmValueNet]

/-- Complete weight tuple $\phi = (W^1_\alpha, b^1_\alpha, (\text{layer}_\ell)_{\ell=1}^L,
W_\alpha, b_\alpha)$ of a space-time DGM feedback control neural network
$\alpha_\phi : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^m$. -/
@[ext]
structure DgmControlWeights (d N m : ℕ) where
  /-- Initial dense-layer weight operator $W^1_\alpha$ acting on embedded space-time $(t, x)$. -/
  W1 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Initial dense-layer bias vector $b^1_\alpha$. -/
  b1 : EuclideanSpace ℝ (Fin N)
  /-- List of $L$ recurrent DGM highway layer weight tuples. -/
  layers : List (DgmLayerWeights (d + 1) N)
  /-- Output dense-layer weight operator $W_\alpha$ into control dimension `m`. -/
  WAlpha : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m)
  /-- Output dense-layer control bias vector $b_\alpha$. -/
  bAlpha : EuclideanSpace ℝ (Fin m)

/-- Zero-initialized space-time DGM control network weights. -/
instance instInhabitedDgmControlWeights : Inhabited (DgmControlWeights d N m) :=
  ⟨⟨0, 0, [], 0, 0⟩⟩

/-- Space-time DGM vector control network evaluation
$\alpha_\phi(t, x) := \sigma_{\alpha_{\mathrm{out}}}(W_\alpha \cdot S^{L+1}(t, x) + b_\alpha)$
into `EuclideanSpace ℝ (Fin m)`. -/
def dgmControlNet (σAlpha : ℝ → ℝ)
    (σAlphaOut : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ϕ : DgmControlWeights d N m) (p : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  σAlphaOut (ϕ.WAlpha (dgmHiddenState σAlpha ϕ.W1 ϕ.b1 ϕ.layers (dgmSpaceTimeVec d p)) + ϕ.bAlpha)

theorem dgmControlNet_def (σAlpha : ℝ → ℝ)
    (σAlphaOut : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ϕ : DgmControlWeights d N m) :
    dgmControlNet σAlpha σAlphaOut ϕ = fun p ↦
      σAlphaOut (ϕ.WAlpha (dgmHiddenState σAlpha ϕ.W1 ϕ.b1 ϕ.layers (dgmSpaceTimeVec d p)) +
        ϕ.bAlpha) := by
  ext p i; rw [dgmControlNet]

@[simp, grind =]
theorem dgmControlNet_apply (σAlpha : ℝ → ℝ)
    (σAlphaOut : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ϕ : DgmControlWeights d N m) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    dgmControlNet σAlpha σAlphaOut ϕ p =
      σAlphaOut (ϕ.WAlpha (dgmHiddenState σAlpha ϕ.W1 ϕ.b1 ϕ.layers (dgmSpaceTimeVec d p)) +
        ϕ.bAlpha) := by rw [dgmControlNet]

/-- Weight operator and bias vector of a single hidden dense layer in a classical feedforward
multilayer perceptron of hidden width `N`. -/
@[ext]
structure MlpLayerWeights (N : ℕ) where
  /-- Hidden dense-layer weight operator $W^{\ell+1}$. -/
  W : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Hidden dense-layer bias vector $b^{\ell+1}$. -/
  b : EuclideanSpace ℝ (Fin N)

/-- Zero-initialized hidden dense-layer weights. -/
instance instInhabitedMlpLayerWeights : Inhabited (MlpLayerWeights N) := ⟨⟨0, 0⟩⟩

/-- Single hidden-layer transition $h \mapsto \sigma(W^{\ell+1} h + b^{\ell+1})$ of a classical
feedforward neural network. -/
def mlpLayerStep (σAct : ℝ → ℝ) (layer : MlpLayerWeights N)
    (h : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  dgmMapActivation σAct (layer.W h + layer.b)

theorem mlpLayerStep_def (σAct : ℝ → ℝ) (layer : MlpLayerWeights N) :
    mlpLayerStep σAct layer = fun h ↦ dgmMapActivation σAct (layer.W h + layer.b) := by
  ext h i; rw [mlpLayerStep]

@[simp, grind =]
theorem mlpLayerStep_apply (σAct : ℝ → ℝ) (layer : MlpLayerWeights N)
    (h : EuclideanSpace ℝ (Fin N)) :
    mlpLayerStep σAct layer h = dgmMapActivation σAct (layer.W h + layer.b) := by
  rw [mlpLayerStep]

/-- Multi-layer feedforward hidden state obtained by applying `layers.length` dense hidden layers on
top of the initial encoding $\sigma(W^1 u + b^1)$, producing `layers.length + 1` hidden layers of
width `N`. -/
def mlpHiddenState (σAct : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (MlpLayerWeights N))
    (u : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin N) :=
  layers.foldl (fun h layer ↦ mlpLayerStep σAct layer h) (dgmInitialLayer σAct W₁ b₁ u)

theorem mlpHiddenState_def (σAct : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (MlpLayerWeights N)) :
    mlpHiddenState σAct W₁ b₁ layers = fun u ↦
      layers.foldl (fun h layer ↦ mlpLayerStep σAct layer h) (dgmInitialLayer σAct W₁ b₁ u) := by
  ext u i; rw [mlpHiddenState]

theorem mlpHiddenState_apply (σAct : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (MlpLayerWeights N))
    (u : EuclideanSpace ℝ (Fin dIn)) :
    mlpHiddenState σAct W₁ b₁ layers u =
      layers.foldl (fun h layer ↦ mlpLayerStep σAct layer h) (dgmInitialLayer σAct W₁ b₁ u) := by
  rw [mlpHiddenState]

@[simp, grind =]
theorem mlpHiddenState_nil (σAct : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin dIn)) :
    mlpHiddenState σAct W₁ b₁ [] u = dgmInitialLayer σAct W₁ b₁ u := by
  rw [mlpHiddenState]; rfl

@[simp, grind =]
theorem mlpHiddenState_concat (σAct : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (MlpLayerWeights N))
    (layer : MlpLayerWeights N) (u : EuclideanSpace ℝ (Fin dIn)) :
    mlpHiddenState σAct W₁ b₁ (layers ++ [layer]) u =
      mlpLayerStep σAct layer (mlpHiddenState σAct W₁ b₁ layers u) := by
  simp [mlpHiddenState_apply]

/-- Complete weight tuple of a classical space-time feedforward neural network mapping
$\mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^m$ with hidden width `N`. -/
@[ext]
structure MlpWeights (d N m : ℕ) where
  /-- Initial dense-layer weight operator $W^1$ acting on embedded space-time $(t, x)$. -/
  W1 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Initial dense-layer bias vector $b^1$. -/
  b1 : EuclideanSpace ℝ (Fin N)
  /-- List of subsequent dense hidden-layer weight tuples. -/
  layers : List (MlpLayerWeights N)
  /-- Output dense-layer weight operator $W_{\mathrm{out}}$ into target dimension `m`. -/
  WOut : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m)
  /-- Output dense-layer bias vector $b_{\mathrm{out}}$. -/
  bOut : EuclideanSpace ℝ (Fin m)

/-- Zero-initialized classical feedforward network weights. -/
instance instInhabitedMlpWeights : Inhabited (MlpWeights d N m) := ⟨⟨0, 0, [], 0, 0⟩⟩

/-- Space-time classical feedforward control network evaluation
$\alpha_\phi(t, x) := \sigma_{\alpha_{\mathrm{out}}}(W_{\mathrm{out}} h^{L+1}(t, x) +
b_{\mathrm{out}})$ into `EuclideanSpace ℝ (Fin m)`. -/
def mlpControlNet (σAlpha : ℝ → ℝ)
    (σAlphaOut : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ϕ : MlpWeights d N m) (p : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  σAlphaOut (ϕ.WOut (mlpHiddenState σAlpha ϕ.W1 ϕ.b1 ϕ.layers (dgmSpaceTimeVec d p)) + ϕ.bOut)

theorem mlpControlNet_def (σAlpha : ℝ → ℝ)
    (σAlphaOut : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ϕ : MlpWeights d N m) :
    mlpControlNet σAlpha σAlphaOut ϕ = fun p ↦
      σAlphaOut (ϕ.WOut (mlpHiddenState σAlpha ϕ.W1 ϕ.b1 ϕ.layers (dgmSpaceTimeVec d p)) +
        ϕ.bOut) := by
  ext p i; rw [mlpControlNet]

@[simp, grind =]
theorem mlpControlNet_apply (σAlpha : ℝ → ℝ)
    (σAlphaOut : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ϕ : MlpWeights d N m) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    mlpControlNet σAlpha σAlphaOut ϕ p =
      σAlphaOut (ϕ.WOut (mlpHiddenState σAlpha ϕ.W1 ϕ.b1 ϕ.layers (dgmSpaceTimeVec d p)) +
        ϕ.bOut) := by
  rw [mlpControlNet]

end Architecture

/-! ### Arbitrary-order $C^k$, $C^2$, measurability, and `IsInJumpCtrlSpace` regularity -/

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d dIn N n m : ℕ} {k : WithTop ℕ∞}

private lemma contDiff_euclideanSpace_iff {f : E → EuclideanSpace ℝ (Fin N)} :
    ContDiff ℝ k f ↔ ∀ i : Fin N, ContDiff ℝ k (fun x ↦ f x i) := by
  constructor
  · intro hf i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf
  · intro hf
    exact (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp (contDiff_pi.mpr hf)

/-- Coordinatewise application of a $C^k$ scalar activation on `EuclideanSpace ℝ (Fin N)` is $C^k$.
-/
theorem contDiff_dgmMapActivation {σAct : ℝ → ℝ} (hσ : ContDiff ℝ k σAct) :
    ContDiff ℝ k (dgmMapActivation (N := N) σAct) := by
  rw [contDiff_euclideanSpace_iff]
  exact fun i ↦ hσ.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Composition of `dgmMapActivation σAct` with a $C^k$ vector-valued map is $C^k$. -/
theorem ContDiff.dgmMapActivation {σAct : ℝ → ℝ} {f : E → EuclideanSpace ℝ (Fin N)}
    (hσ : ContDiff ℝ k σAct) (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun x ↦ dgmMapActivation σAct (f x)) :=
  (contDiff_dgmMapActivation hσ).comp hf

/-- Coordinatewise Hadamard product of two $C^k$ maps into `EuclideanSpace ℝ (Fin N)` is $C^k$. -/
theorem contDiff_dgmHadamard {f g : E → EuclideanSpace ℝ (Fin N)}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x ↦ dgmHadamard (f x) (g x)) := by
  rw [contDiff_euclideanSpace_iff]
  exact fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg)

/-- An affine map `dgmAffine W b` between Euclidean spaces is $C^k$ for every smoothness order $k$.
-/
theorem contDiff_dgmAffine (W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) : ContDiff ℝ k (dgmAffine W b) :=
  W.contDiff.add contDiff_const

/-- The space-time vector embedding `dgmSpaceTimeVec d` is $C^k$ for every smoothness order $k$. -/
theorem contDiff_dgmSpaceTimeVec (d : ℕ) : ContDiff ℝ k (dgmSpaceTimeVec d) :=
  (dgmSpaceTimeVec d).contDiff

/-- The initial DGM encoding layer $u \mapsto S^1(u) = \sigma_V(W^1 u + b^1)$ is $C^k$ whenever
$\sigma_V$ is $C^k$. -/
theorem contDiff_dgmInitialLayer {σV : ℝ → ℝ}
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (hσV : ContDiff ℝ k σV) :
    ContDiff ℝ k (dgmInitialLayer σV W₁ b₁) := by
  rw [dgmInitialLayer_def]
  exact (contDiff_dgmMapActivation hσV).comp (W₁.contDiff.add contDiff_const)

/-- For a $C^k$ activation $\sigma_V$ and $C^k$ hidden state map $S$, the update gate
$u \mapsto Z^\ell(u, S(u))$ is $C^k$. -/
theorem contDiff_dgmGateZ {σV : ℝ → ℝ} (layer : DgmLayerWeights dIn N)
    {S : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin N)}
    (hσV : ContDiff ℝ k σV) (hS : ContDiff ℝ k S) :
    ContDiff ℝ k (fun u ↦ dgmGateZ σV layer u (S u)) :=
  (contDiff_dgmMapActivation hσV).comp
    ((layer.Uz.contDiff.add (layer.Wz.contDiff.comp hS)).add contDiff_const)

/-- For a $C^k$ activation $\sigma_V$ and $C^k$ skip state map $S_1$, the highway gate
$u \mapsto G^\ell(u, S_1(u))$ is $C^k$. -/
theorem contDiff_dgmGateG {σV : ℝ → ℝ} (layer : DgmLayerWeights dIn N)
    {S₁ : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin N)}
    (hσV : ContDiff ℝ k σV) (hS₁ : ContDiff ℝ k S₁) :
    ContDiff ℝ k (fun u ↦ dgmGateG σV layer u (S₁ u)) :=
  (contDiff_dgmMapActivation hσV).comp
    ((layer.Ug.contDiff.add (layer.Wg.contDiff.comp hS₁)).add contDiff_const)

/-- For a $C^k$ activation $\sigma_V$ and $C^k$ hidden state map $S$, the reset gate
$u \mapsto R^\ell(u, S(u))$ is $C^k$. -/
theorem contDiff_dgmGateR {σV : ℝ → ℝ} (layer : DgmLayerWeights dIn N)
    {S : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin N)}
    (hσV : ContDiff ℝ k σV) (hS : ContDiff ℝ k S) :
    ContDiff ℝ k (fun u ↦ dgmGateR σV layer u (S u)) :=
  (contDiff_dgmMapActivation hσV).comp
    ((layer.Ur.contDiff.add (layer.Wr.contDiff.comp hS)).add contDiff_const)

/-- For a $C^k$ activation $\sigma_V$ and $C^k$ hidden state map $S$, the candidate gate
$u \mapsto H^\ell(u, S(u))$ is $C^k$. -/
theorem contDiff_dgmGateH {σV : ℝ → ℝ} (layer : DgmLayerWeights dIn N)
    {S : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin N)}
    (hσV : ContDiff ℝ k σV) (hS : ContDiff ℝ k S) :
    ContDiff ℝ k (fun u ↦ dgmGateH σV layer u (S u)) :=
  (contDiff_dgmMapActivation hσV).comp
    ((layer.Uh.contDiff.add
      (layer.Wh.contDiff.comp (contDiff_dgmHadamard hS (contDiff_dgmGateR layer hσV hS)))).add
      contDiff_const)

/-- Each skip-connected DGM recurrent highway layer preserves $C^k$ smoothness whenever $\sigma_V$,
the initial skip encoding $S_1$, and the incoming state $S$ are $C^k$. -/
theorem contDiff_dgmLayerStep {σV : ℝ → ℝ} (layer : DgmLayerWeights dIn N)
    {S₁ S : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin N)}
    (hσV : ContDiff ℝ k σV) (hS₁ : ContDiff ℝ k S₁) (hS : ContDiff ℝ k S) :
    ContDiff ℝ k (fun u ↦ dgmLayerStep σV layer u (S₁ u) (S u)) := by
  have hEq : (fun u ↦ dgmLayerStep σV layer u (S₁ u) (S u)) = fun u ↦
      dgmHadamard (dgmOne N - dgmGateG σV layer u (S₁ u)) (dgmGateH σV layer u (S u)) +
        dgmHadamard (dgmGateZ σV layer u (S u)) (S u) := by
    ext u i; rw [dgmLayerStep_apply]
  rw [hEq]
  exact (contDiff_dgmHadamard (contDiff_const.sub (contDiff_dgmGateG layer hσV hS₁))
    (contDiff_dgmGateH layer hσV hS)).add
    (contDiff_dgmHadamard (contDiff_dgmGateZ layer hσV hS) hS)

private lemma contDiff_foldl_dgmLayerStep {σV : ℝ → ℝ}
    (layers : List (DgmLayerWeights dIn N))
    {S₁ S₀ : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin N)}
    (hσV : ContDiff ℝ k σV) (hS₁ : ContDiff ℝ k S₁) (hS₀ : ContDiff ℝ k S₀) :
    ContDiff ℝ k (fun u ↦
      layers.foldl (fun S layer ↦ dgmLayerStep σV layer u (S₁ u) S) (S₀ u)) := by
  induction layers generalizing S₀ with
  | nil => exact hS₀
  | cons layer rest ih => exact ih (contDiff_dgmLayerStep layer hσV hS₁ hS₀)

/-- By induction over any list of recurrent highway layers, the skip-connected DGM hidden state
$u \mapsto S^{L+1}(u)$ is $C^k$ whenever the scalar activation $\sigma_V$ is $C^k$. -/
theorem contDiff_dgmHiddenState {σV : ℝ → ℝ}
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (hσV : ContDiff ℝ k σV) : ContDiff ℝ k (dgmHiddenState σV W₁ b₁ layers) := by
  rw [dgmHiddenState_def]
  have hInit := contDiff_dgmInitialLayer W₁ b₁ hσV
  exact contDiff_foldl_dgmLayerStep layers hσV hInit hInit

/-- Twice continuously differentiable scalar activation $\sigma_V$ ensures $C^2$ smoothness of the
multi-layer DGM hidden state $S^{L+1}$. -/
theorem contDiff_two_dgmHiddenState {σV : ℝ → ℝ}
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (hσV : ContDiff ℝ 2 σV) : ContDiff ℝ 2 (dgmHiddenState σV W₁ b₁ layers) :=
  contDiff_dgmHiddenState W₁ b₁ layers hσV

private lemma contDiff_foldl_dgmMarkovLayerStep {σV : ℝ → ℝ}
    (layers : List (DgmLayerWeights dIn N))
    {S₀ : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin N)}
    (hσV : ContDiff ℝ k σV) (hS₀ : ContDiff ℝ k S₀) :
    ContDiff ℝ k (fun u ↦
      layers.foldl (fun S layer ↦ dgmMarkovLayerStep σV layer u S) (S₀ u)) := by
  induction layers generalizing S₀ with
  | nil => exact hS₀
  | cons layer rest ih =>
    have hStep : ContDiff ℝ k (fun u ↦ dgmMarkovLayerStep σV layer u (S₀ u)) :=
      contDiff_dgmLayerStep layer hσV hS₀ hS₀
    exact ih hStep

/-- The Markovian DGM hidden state variant $u \mapsto S^{L+1}_{\mathrm{Markov}}(u)$ is also $C^k$
whenever $\sigma_V$ is $C^k$. -/
theorem contDiff_dgmMarkovHiddenState {σV : ℝ → ℝ}
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (hσV : ContDiff ℝ k σV) : ContDiff ℝ k (dgmMarkovHiddenState σV W₁ b₁ layers) := by
  rw [dgmMarkovHiddenState_def]
  exact contDiff_foldl_dgmMarkovLayerStep layers hσV (contDiff_dgmInitialLayer W₁ b₁ hσV)

/-- Twice continuously differentiable scalar activation $\sigma_V$ ensures $C^2$ smoothness of the
Markovian DGM hidden state variant. -/
theorem contDiff_two_dgmMarkovHiddenState {σV : ℝ → ℝ}
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (hσV : ContDiff ℝ 2 σV) : ContDiff ℝ 2 (dgmMarkovHiddenState σV W₁ b₁ layers) :=
  contDiff_dgmMarkovHiddenState W₁ b₁ layers hσV

/-- Smoothness of order $k$ for the Euclidean-input DGM scalar readout `dgmNetworkEval`. -/
theorem contDiff_dgmNetworkEval {σV : ℝ → ℝ}
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (WOut : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (bOut : ℝ) (hσV : ContDiff ℝ k σV) :
    ContDiff ℝ k (dgmNetworkEval σV W₁ b₁ layers WOut bOut) := by
  rw [dgmNetworkEval_def]
  exact (WOut.contDiff.comp (contDiff_dgmHiddenState W₁ b₁ layers hσV)).add contDiff_const

/-- $C^2$ smoothness of `dgmNetworkEval` under a $C^2$ hidden activation $\sigma_V$. -/
theorem contDiff_two_dgmNetworkEval {σV : ℝ → ℝ}
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (WOut : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (bOut : ℝ) (hσV : ContDiff ℝ 2 σV) :
    ContDiff ℝ 2 (dgmNetworkEval σV W₁ b₁ layers WOut bOut) :=
  contDiff_dgmNetworkEval W₁ b₁ layers WOut bOut hσV

/-- Smoothness of order $k$ for `dgmNetworkEvalWithOutAct` under $C^k$ activations $\sigma_V$ and
$\sigma_{\mathrm{out}}$. -/
theorem contDiff_dgmNetworkEvalWithOutAct {σV σOut : ℝ → ℝ}
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (WOut : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (bOut : ℝ)
    (hσV : ContDiff ℝ k σV) (hσOut : ContDiff ℝ k σOut) :
    ContDiff ℝ k (dgmNetworkEvalWithOutAct σV σOut W₁ b₁ layers WOut bOut) := by
  rw [dgmNetworkEvalWithOutAct_def]
  exact hσOut.comp (contDiff_dgmNetworkEval W₁ b₁ layers WOut bOut hσV)

/-- $C^2$ smoothness of `dgmNetworkEvalWithOutAct` under $C^2$ activations $\sigma_V$ and
$\sigma_{\mathrm{out}}$. -/
theorem contDiff_two_dgmNetworkEvalWithOutAct {σV σOut : ℝ → ℝ}
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (DgmLayerWeights dIn N))
    (WOut : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (bOut : ℝ)
    (hσV : ContDiff ℝ 2 σV) (hσOut : ContDiff ℝ 2 σOut) :
    ContDiff ℝ 2 (dgmNetworkEvalWithOutAct σV σOut W₁ b₁ layers WOut bOut) :=
  contDiff_dgmNetworkEvalWithOutAct W₁ b₁ layers WOut bOut hσV hσOut

/-- If $\sigma_V$ and $\sigma_{V_{\mathrm{out}}}$ are $C^k$, then the space-time DGM value network
$V_\theta$ is $C^k$ on the entire space-time product space. -/
theorem contDiff_dgmValueNet {σV σOut : ℝ → ℝ}
    (hσV : ContDiff ℝ k σV) (hσOut : ContDiff ℝ k σOut) (θ : DgmValueWeights d N) :
    ContDiff ℝ k (dgmValueNet σV σOut θ) := by
  rw [dgmValueNet_def]
  exact hσOut.comp
    ((θ.W.contDiff.comp
      ((contDiff_dgmHiddenState θ.W1 θ.b1 θ.layers hσV).comp (dgmSpaceTimeVec d).contDiff)).add
      contDiff_const)

/-- Taking twice continuously differentiable hidden and output activations ensures that the
space-time DGM value network $V_\theta$ is globally $C^2$. -/
theorem contDiff_two_dgmValueNet {σV σOut : ℝ → ℝ}
    (hσV : ContDiff ℝ 2 σV) (hσOut : ContDiff ℝ 2 σOut) (θ : DgmValueWeights d N) :
    ContDiff ℝ 2 (dgmValueNet σV σOut θ) :=
  contDiff_dgmValueNet hσV hσOut θ

/-- Restriction of a $C^2$-activated space-time DGM value network $V_\theta$ to any cylinder
$[0, T] \times D$ belongs to $C^2([0, T] \times D)$. -/
theorem contDiffOn_two_dgmValueNet {σV σOut : ℝ → ℝ}
    (hσV : ContDiff ℝ 2 σV) (hσOut : ContDiff ℝ 2 σOut) (θ : DgmValueWeights d N)
    (T : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) :
    ContDiffOn ℝ 2 (dgmValueNet σV σOut θ) (Set.Icc 0 T ×ˢ D) :=
  (contDiff_two_dgmValueNet hσV hσOut θ).contDiffOn

/-- If $\sigma_\alpha : \mathbb{R} \to \mathbb{R}$ and the output map
$\sigma_{\alpha_{\mathrm{out}}} : \mathbb{R}^m \to \mathbb{R}^m$ are $C^k$, then the space-time DGM
control network $\alpha_\phi$ is $C^k$. -/
theorem contDiff_dgmControlNet {σAlpha : ℝ → ℝ}
    {σAlphaOut : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hσAlpha : ContDiff ℝ k σAlpha) (hσAlphaOut : ContDiff ℝ k σAlphaOut)
    (ϕ : DgmControlWeights d N m) : ContDiff ℝ k (dgmControlNet σAlpha σAlphaOut ϕ) := by
  rw [dgmControlNet_def]
  exact hσAlphaOut.comp
    ((ϕ.WAlpha.contDiff.comp
      ((contDiff_dgmHiddenState ϕ.W1 ϕ.b1 ϕ.layers hσAlpha).comp
        (dgmSpaceTimeVec d).contDiff)).add contDiff_const)

/-- Taking twice continuously differentiable activations $\sigma_\alpha$ and
$\sigma_{\alpha_{\mathrm{out}}}$ ensures that the space-time DGM control network $\alpha_\phi$ is
globally $C^2$. -/
theorem contDiff_two_dgmControlNet {σAlpha : ℝ → ℝ}
    {σAlphaOut : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hσAlpha : ContDiff ℝ 2 σAlpha) (hσAlphaOut : ContDiff ℝ 2 σAlphaOut)
    (ϕ : DgmControlWeights d N m) : ContDiff ℝ 2 (dgmControlNet σAlpha σAlphaOut ϕ) :=
  contDiff_dgmControlNet hσAlpha hσAlphaOut ϕ

/-- Every $C^k$ space-time DGM control network $\alpha_\phi$ is Borel measurable on
`ℝ × EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_dgmControlNet {σAlpha : ℝ → ℝ}
    {σAlphaOut : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hσAlpha : ContDiff ℝ k σAlpha) (hσAlphaOut : ContDiff ℝ k σAlphaOut)
    (ϕ : DgmControlWeights d N m) : Measurable (dgmControlNet σAlpha σAlphaOut ϕ) :=
  (contDiff_dgmControlNet hσAlpha hσAlphaOut ϕ).continuous.measurable

/-- Each dense hidden layer in a classical feedforward network is $C^k$ whenever $\sigma$ is $C^k$.
-/
theorem contDiff_mlpLayerStep {σAct : ℝ → ℝ} (layer : MlpLayerWeights N)
    (hσ : ContDiff ℝ k σAct) : ContDiff ℝ k (mlpLayerStep σAct layer) := by
  rw [mlpLayerStep_def]
  exact (contDiff_dgmMapActivation hσ).comp (layer.W.contDiff.add contDiff_const)

private lemma contDiff_foldl_mlpLayerStep {σAct : ℝ → ℝ}
    (layers : List (MlpLayerWeights N))
    {h₀ : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin N)}
    (hσ : ContDiff ℝ k σAct) (hh₀ : ContDiff ℝ k h₀) :
    ContDiff ℝ k (fun u ↦ layers.foldl (fun h layer ↦ mlpLayerStep σAct layer h) (h₀ u)) := by
  induction layers generalizing h₀ with
  | nil => exact hh₀
  | cons layer rest ih => exact ih ((contDiff_mlpLayerStep layer hσ).comp hh₀)

/-- Multi-layer feedforward hidden state `mlpHiddenState` is $C^k$ whenever $\sigma$ is $C^k$. -/
theorem contDiff_mlpHiddenState {σAct : ℝ → ℝ}
    (W₁ : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b₁ : EuclideanSpace ℝ (Fin N)) (layers : List (MlpLayerWeights N))
    (hσ : ContDiff ℝ k σAct) : ContDiff ℝ k (mlpHiddenState σAct W₁ b₁ layers) := by
  rw [mlpHiddenState_def]
  exact contDiff_foldl_mlpLayerStep layers hσ (contDiff_dgmInitialLayer W₁ b₁ hσ)

/-- If $\sigma_\alpha$ and $\sigma_{\alpha_{\mathrm{out}}}$ are $C^k$, then the classical
feedforward control network `mlpControlNet` is $C^k$. -/
theorem contDiff_mlpControlNet {σAlpha : ℝ → ℝ}
    {σAlphaOut : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hσAlpha : ContDiff ℝ k σAlpha) (hσAlphaOut : ContDiff ℝ k σAlphaOut)
    (ϕ : MlpWeights d N m) : ContDiff ℝ k (mlpControlNet σAlpha σAlphaOut ϕ) := by
  rw [mlpControlNet_def]
  exact hσAlphaOut.comp
    ((ϕ.WOut.contDiff.comp
      ((contDiff_mlpHiddenState ϕ.W1 ϕ.b1 ϕ.layers hσAlpha).comp
        (dgmSpaceTimeVec d).contDiff)).add contDiff_const)

/-- Twice continuously differentiable activations ensure global $C^2$ smoothness of
`mlpControlNet`. -/
theorem contDiff_two_mlpControlNet {σAlpha : ℝ → ℝ}
    {σAlphaOut : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hσAlpha : ContDiff ℝ 2 σAlpha) (hσAlphaOut : ContDiff ℝ 2 σAlphaOut)
    (ϕ : MlpWeights d N m) : ContDiff ℝ 2 (mlpControlNet σAlpha σAlphaOut ϕ) :=
  contDiff_mlpControlNet hσAlpha hσAlphaOut ϕ

/-- Every $C^k$ space-time feedforward control network `mlpControlNet` is Borel measurable on
`ℝ × EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_mlpControlNet {σAlpha : ℝ → ℝ}
    {σAlphaOut : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hσAlpha : ContDiff ℝ k σAlpha) (hσAlphaOut : ContDiff ℝ k σAlphaOut)
    (ϕ : MlpWeights d N m) : Measurable (mlpControlNet σAlpha σAlphaOut ϕ) :=
  (contDiff_mlpControlNet hσAlpha hσAlphaOut ϕ).continuous.measurable

/-- A space-time DGM value network $V_\theta$ with $C^2$ activations $\sigma_V$ and
$\sigma_{\mathrm{out}}$ belongs to the jump-control regularity space `IsInJumpCtrlSpace μZ T D U γ`
whenever its jump increments are `μZ`-integrable on `[0, T) × D × U`. -/
theorem isInJumpCtrlSpace_dgmValueNet {A Z : Type*} [MeasurableSpace Z]
    (μZ : Measure Z) (T : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    {σV σOut : ℝ → ℝ} (hσV : ContDiff ℝ 2 σV) (hσOut : ContDiff ℝ 2 σOut)
    (θ : DgmValueWeights d N)
    (hInt : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, ∀ a ∈ U,
      Integrable (fun z ↦ jumpCtrlJumpDiff γ (dgmValueNet σV σOut θ) t x z a) μZ) :
    IsInJumpCtrlSpace μZ T D U γ (dgmValueNet σV σOut θ) :=
  isInJumpCtrlSpace_of_contDiff μZ T D U γ (contDiff_two_dgmValueNet hσV hσOut θ) hInt

/-- Under a finite jump measure `μZ` (in particular any probability measure), measurable jump sizes
`z ↦ γ t x z a`, and a bounded $C^2$ output activation $\sigma_{\mathrm{out}}$, the DGM value
network $V_\theta$ belongs to `IsInJumpCtrlSpace μZ T D U γ` unconditionally. -/
theorem isInJumpCtrlSpace_dgmValueNet_of_bounded_out {A Z : Type*} [MeasurableSpace Z]
    (μZ : Measure Z) [IsFiniteMeasure μZ]
    (T : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    {σV σOut : ℝ → ℝ} (hσV : ContDiff ℝ 2 σV) (hσOut : ContDiff ℝ 2 σOut)
    (hBdd : ∃ C : ℝ, ∀ u : ℝ, |σOut u| ≤ C)
    (hγ : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, ∀ a ∈ U, Measurable (fun z ↦ γ t x z a))
    (θ : DgmValueWeights d N) :
    IsInJumpCtrlSpace μZ T D U γ (dgmValueNet σV σOut θ) := by
  rcases hBdd with ⟨C, hC⟩
  have hv : Continuous (dgmValueNet σV σOut θ) :=
    (contDiff_two_dgmValueNet hσV hσOut θ).continuous
  refine isInJumpCtrlSpace_dgmValueNet μZ T D U γ hσV hσOut θ fun t ht x hx a ha ↦ ?_
  have hMeas : Measurable (fun z ↦ jumpCtrlJumpDiff γ (dgmValueNet σV σOut θ) t x z a) := by
    have hEq : (fun z ↦ jumpCtrlJumpDiff γ (dgmValueNet σV σOut θ) t x z a) =
        fun z ↦ dgmValueNet σV σOut θ (t, x + γ t x z a) - dgmValueNet σV σOut θ (t, x) := by
      ext z; rw [jumpCtrlJumpDiff_apply]
    rw [hEq]
    exact (hv.measurable.comp
      (measurable_const.prodMk (measurable_const.add (hγ t ht x hx a ha)))).sub measurable_const
  refine Integrable.of_bound hMeas.aestronglyMeasurable (2 * C)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [jumpCtrlJumpDiff_apply, dgmValueNet_apply, dgmValueNet_apply, Real.norm_eq_abs]
  have h1 := hC (θ.W (dgmHiddenState σV θ.W1 θ.b1 θ.layers
    (dgmSpaceTimeVec d (t, x + γ t x z a))) + θ.b)
  have h2 := hC (θ.W (dgmHiddenState σV θ.W1 θ.b1 θ.layers (dgmSpaceTimeVec d (t, x))) + θ.b)
  calc
    |σOut (θ.W (dgmHiddenState σV θ.W1 θ.b1 θ.layers
        (dgmSpaceTimeVec d (t, x + γ t x z a))) + θ.b) -
      σOut (θ.W (dgmHiddenState σV θ.W1 θ.b1 θ.layers (dgmSpaceTimeVec d (t, x))) + θ.b)|
      ≤ |σOut (θ.W (dgmHiddenState σV θ.W1 θ.b1 θ.layers
          (dgmSpaceTimeVec d (t, x + γ t x z a))) + θ.b)| +
        |σOut (θ.W (dgmHiddenState σV θ.W1 θ.b1 θ.layers (dgmSpaceTimeVec d (t, x))) + θ.b)| :=
          abs_sub _ _
    _ ≤ C + C := add_le_add h1 h2
    _ = 2 * C := by ring

/-- Under a finite jump measure `μZ` (in particular any probability measure) and pointwise
$\mu_Z$-almost-everywhere bounded measurable jump sizes `z ↦ γ t x z a`, every $C^2$-activated DGM
value network $V_\theta$ (including unbounded output activations such as softplus or linear
readouts) belongs to `IsInJumpCtrlSpace μZ T D U γ` by compactness of closed balls in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isInJumpCtrlSpace_dgmValueNet_of_bounded_jump {A Z : Type*} [MeasurableSpace Z]
    (μZ : Measure Z) [IsFiniteMeasure μZ]
    (T : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    {σV σOut : ℝ → ℝ} (hσV : ContDiff ℝ 2 σV) (hσOut : ContDiff ℝ 2 σOut)
    (hγMeas : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, ∀ a ∈ U, Measurable (fun z ↦ γ t x z a))
    (hγBdd : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, ∀ a ∈ U,
      ∃ R : ℝ, ∀ᵐ z ∂μZ, ‖γ t x z a‖ ≤ R)
    (θ : DgmValueWeights d N) :
    IsInJumpCtrlSpace μZ T D U γ (dgmValueNet σV σOut θ) := by
  have hv : Continuous (dgmValueNet σV σOut θ) :=
    (contDiff_two_dgmValueNet hσV hσOut θ).continuous
  refine isInJumpCtrlSpace_dgmValueNet μZ T D U γ hσV hσOut θ fun t ht x hx a ha ↦ ?_
  rcases hγBdd t ht x hx a ha with ⟨R, hR⟩
  have hSliceCont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ dgmValueNet σV σOut θ (t, y)) :=
    hv.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
    hSliceCont.continuousOn
  have hMeas : Measurable (fun z ↦ jumpCtrlJumpDiff γ (dgmValueNet σV σOut θ) t x z a) := by
    have hEq : (fun z ↦ jumpCtrlJumpDiff γ (dgmValueNet σV σOut θ) t x z a) =
        fun z ↦ dgmValueNet σV σOut θ (t, x + γ t x z a) - dgmValueNet σV σOut θ (t, x) := by
      ext z; rw [jumpCtrlJumpDiff_apply]
    rw [hEq]
    exact (hv.measurable.comp
      (measurable_const.prodMk (measurable_const.add (hγMeas t ht x hx a ha)))).sub
      measurable_const
  refine Integrable.of_bound hMeas.aestronglyMeasurable
    (M + ‖dgmValueNet σV σOut θ (t, x)‖) ?_
  filter_upwards [hR] with z hz
  rw [jumpCtrlJumpDiff_apply]
  have hMem : x + γ t x z a ∈ Metric.closedBall x R := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hz
  calc
    ‖dgmValueNet σV σOut θ (t, x + γ t x z a) - dgmValueNet σV σOut θ (t, x)‖
      ≤ ‖dgmValueNet σV σOut θ (t, x + γ t x z a)‖ + ‖dgmValueNet σV σOut θ (t, x)‖ :=
        norm_sub_le _ _
    _ ≤ M + ‖dgmValueNet σV σOut θ (t, x)‖ := add_le_add (hM (x + γ t x z a) hMem) le_rfl

end Smoothness

/-! ### Concrete activations (`Real.tanh`, `Real.softplus`, `Real.sigmoid`) and range bounds -/

section ConcreteActivations

variable {d N m : ℕ} {k : WithTop ℕ∞}

/-- Hyperbolic tangent `Real.tanh` is $C^k$ of every smoothness order $k$. -/
theorem contDiff_dgmTanh : ContDiff ℝ k Real.tanh := Real.contDiff_tanh

/-- Hyperbolic tangent `Real.tanh` is twice continuously differentiable on $\mathbb{R}$. -/
theorem contDiff_two_dgmTanh : ContDiff ℝ 2 Real.tanh := Real.contDiff_tanh

/-- Hyperbolic tangent maps every real input strictly into $(-1, 1)$. -/
theorem tanh_mem_Ioo (u : ℝ) : Real.tanh u ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨Real.neg_one_lt_tanh u, Real.tanh_lt_one u⟩

/-- Coordinatewise `Real.tanh` maps every Euclidean vector into $(-1, 1)^N$. -/
theorem dgmMapActivation_tanh_mem_Ioo (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    dgmMapActivation Real.tanh v i ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [dgmMapActivation_apply]; exact tanh_mem_Ioo (v i)

/-- Canonical `Real.softplus` activation $u \mapsto \log(1 + e^u)$ is $C^k$ of every smoothness
order $k$ on $\mathbb{R}$. -/
theorem contDiff_softplus : ContDiff ℝ k Real.softplus := by
  have hEq : Real.softplus = fun u ↦ Real.log (1 + Real.exp u) := by
    ext u; exact Real.softplus_def u
  rw [hEq, contDiff_iff_contDiffAt]
  intro u
  have hInner : ContDiffAt ℝ k (fun r : ℝ ↦ 1 + Real.exp r) u :=
    (contDiff_const.add Real.contDiff_exp).contDiffAt
  have hNe : (1 : ℝ) + Real.exp u ≠ 0 := by linarith [Real.exp_pos u]
  exact (Real.contDiffAt_log.mpr hNe).comp u hInner

/-- Canonical `Real.softplus` is twice continuously differentiable on $\mathbb{R}$. -/
theorem contDiff_two_softplus : ContDiff ℝ 2 Real.softplus := contDiff_softplus

/-- Every space-time DGM value network equipped with `Real.softplus` output activation takes
strictly positive values everywhere on $\mathbb{R} \times \mathbb{R}^d$. -/
theorem dgmValueNet_softplus_pos (σV : ℝ → ℝ) (θ : DgmValueWeights d N)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : 0 < dgmValueNet σV Real.softplus θ p := by
  rw [dgmValueNet_apply]; exact Real.softplus_pos _

/-- The canonical value-network activation pair ($\sigma_V = \tanh$,
$\sigma_{V_{\mathrm{out}}} = \mathrm{softplus}$) yields a globally $C^2$ space-time value network
$V_\theta$ for every depth $L$ and hidden width $N$. -/
theorem contDiff_two_dgmValueNet_tanh_softplus (θ : DgmValueWeights d N) :
    ContDiff ℝ 2 (dgmValueNet Real.tanh Real.softplus θ) :=
  contDiff_two_dgmValueNet contDiff_two_dgmTanh contDiff_two_softplus θ

/-- Under a finite jump measure `μZ` and almost-everywhere bounded measurable jump sizes, the
canonical `tanh`–`Real.softplus` DGM value network belongs to `IsInJumpCtrlSpace μZ T D U γ`. -/
theorem isInJumpCtrlSpace_dgmValueNet_tanh_softplus {A Z : Type*} [MeasurableSpace Z]
    (μZ : Measure Z) [IsFiniteMeasure μZ]
    (T : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (hγMeas : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, ∀ a ∈ U, Measurable (fun z ↦ γ t x z a))
    (hγBdd : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, ∀ a ∈ U,
      ∃ R : ℝ, ∀ᵐ z ∂μZ, ‖γ t x z a‖ ≤ R)
    (θ : DgmValueWeights d N) :
    IsInJumpCtrlSpace μZ T D U γ (dgmValueNet Real.tanh Real.softplus θ) :=
  isInJumpCtrlSpace_dgmValueNet_of_bounded_jump μZ T D U γ
    contDiff_two_dgmTanh contDiff_two_softplus hγMeas hγBdd θ

/-- Canonical `Real.sigmoid` maps every real input strictly into the open unit interval $(0, 1)$. -/
theorem sigmoid_mem_Ioo (u : ℝ) : Real.sigmoid u ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos u, Real.sigmoid_lt_one u⟩

private lemma abs_sigmoid_le_one (u : ℝ) : |Real.sigmoid u| ≤ 1 := by
  rw [abs_of_pos (Real.sigmoid_pos u)]; exact Real.sigmoid_le_one u

/-- Canonical `Real.sigmoid` is $C^k$ of every smoothness order $k$ on $\mathbb{R}$. -/
theorem contDiff_sigmoid : ContDiff ℝ k Real.sigmoid := by
  have hEq : Real.sigmoid = fun u ↦ (1 + Real.exp (-u))⁻¹ := by
    ext u; exact Real.sigmoid_def u
  rw [hEq]
  exact (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv fun u ↦ by
    dsimp; linarith [Real.exp_pos (-u)]

/-- Canonical `Real.sigmoid` is twice continuously differentiable on $\mathbb{R}$. -/
theorem contDiff_two_sigmoid : ContDiff ℝ 2 Real.sigmoid := contDiff_sigmoid

/-- Under a finite jump measure `μZ` and measurable jump sizes (even with unbounded jump norms), a
`tanh`–`Real.sigmoid` DGM value network belongs to `IsInJumpCtrlSpace μZ T D U γ`. -/
theorem isInJumpCtrlSpace_dgmValueNet_tanh_sigmoid {A Z : Type*} [MeasurableSpace Z]
    (μZ : Measure Z) [IsFiniteMeasure μZ]
    (T : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (hγ : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, ∀ a ∈ U, Measurable (fun z ↦ γ t x z a))
    (θ : DgmValueWeights d N) :
    IsInJumpCtrlSpace μZ T D U γ (dgmValueNet Real.tanh Real.sigmoid θ) :=
  isInJumpCtrlSpace_dgmValueNet_of_bounded_out μZ T D U γ
    contDiff_two_dgmTanh contDiff_two_sigmoid ⟨1, abs_sigmoid_le_one⟩ hγ θ

/-- Coordinatewise `dgmMapActivation Real.sigmoid` on `EuclideanSpace ℝ (Fin m)` is $C^k$ of every
smoothness order $k$. -/
theorem contDiff_dgmMapActivation_sigmoid :
    ContDiff ℝ k (dgmMapActivation (N := m) Real.sigmoid) :=
  contDiff_dgmMapActivation contDiff_sigmoid

/-- Coordinatewise `dgmMapActivation Real.sigmoid` on `EuclideanSpace ℝ (Fin m)` is $C^2$. -/
theorem contDiff_two_dgmMapActivation_sigmoid :
    ContDiff ℝ 2 (dgmMapActivation (N := m) Real.sigmoid) :=
  contDiff_dgmMapActivation contDiff_two_sigmoid

/-- Coordinatewise `Real.sigmoid` maps `EuclideanSpace ℝ (Fin m)` into the open unit hypercube
$\{a \in \mathbb{R}^m \mid \forall i,\, a_i \in (0, 1)\}$. -/
theorem dgmMapActivation_sigmoid_mem_openCube (v : EuclideanSpace ℝ (Fin m)) :
    dgmMapActivation Real.sigmoid v ∈
      {a : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i ∈ Set.Ioo (0 : ℝ) 1} := fun i ↦ by
  rw [dgmMapActivation_apply]; exact sigmoid_mem_Ioo (v i)

/-- The canonical unconstrained control-network activation pair ($\sigma_\alpha = \tanh$ and linear
identity readout $\sigma_{\alpha_{\mathrm{out}}} = \mathrm{id}$) yields a globally $C^2$ space-time
DGM control network $\alpha_\phi$. -/
theorem contDiff_two_dgmControlNet_tanh_id (ϕ : DgmControlWeights d N m) :
    ContDiff ℝ 2 (dgmControlNet Real.tanh id ϕ) :=
  contDiff_two_dgmControlNet contDiff_two_dgmTanh contDiff_id ϕ

/-- The bounded-cube DGM control-network activation pair ($\sigma_\alpha = \tanh$ and
coordinatewise `Real.sigmoid` readout) yields a globally $C^2$ control network $\alpha_\phi$. -/
theorem contDiff_two_dgmControlNet_tanh_sigmoid (ϕ : DgmControlWeights d N m) :
    ContDiff ℝ 2 (dgmControlNet Real.tanh (dgmMapActivation Real.sigmoid) ϕ) :=
  contDiff_two_dgmControlNet contDiff_two_dgmTanh contDiff_two_dgmMapActivation_sigmoid ϕ

/-- Every space-time DGM control network with coordinatewise `Real.sigmoid` output activation takes
values strictly inside the open hypercube $(0, 1)^m$. -/
theorem dgmControlNet_sigmoid_mem_openCube (σAlpha : ℝ → ℝ) (ϕ : DgmControlWeights d N m)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    dgmControlNet σAlpha (dgmMapActivation Real.sigmoid) ϕ p ∈
      {a : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i ∈ Set.Ioo (0 : ℝ) 1} := by
  rw [dgmControlNet_apply]; exact dgmMapActivation_sigmoid_mem_openCube _

/-- The bounded-cube classical feedforward control network with $\sigma_\alpha = \tanh$ and
coordinatewise `Real.sigmoid` output activation is globally $C^2$. -/
theorem contDiff_two_mlpControlNet_tanh_sigmoid (ϕ : MlpWeights d N m) :
    ContDiff ℝ 2 (mlpControlNet Real.tanh (dgmMapActivation Real.sigmoid) ϕ) :=
  contDiff_two_mlpControlNet contDiff_two_dgmTanh contDiff_two_dgmMapActivation_sigmoid ϕ

/-- Every classical space-time feedforward control network with coordinatewise `Real.sigmoid` output
activation takes values strictly inside the open hypercube $(0, 1)^m$. -/
theorem mlpControlNet_sigmoid_mem_openCube (σAlpha : ℝ → ℝ) (ϕ : MlpWeights d N m)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    mlpControlNet σAlpha (dgmMapActivation Real.sigmoid) ϕ p ∈
      {a : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i ∈ Set.Ioo (0 : ℝ) 1} := by
  rw [mlpControlNet_apply]; exact dgmMapActivation_sigmoid_mem_openCube _

/-- Coordinatewise `dgmMapActivation Real.softplus` on `EuclideanSpace ℝ (Fin m)` is $C^k$ of
every smoothness order $k$. -/
theorem contDiff_dgmMapActivation_softplus :
    ContDiff ℝ k (dgmMapActivation (N := m) Real.softplus) :=
  contDiff_dgmMapActivation contDiff_softplus

/-- Coordinatewise `dgmMapActivation Real.softplus` on `EuclideanSpace ℝ (Fin m)` is $C^2$. -/
theorem contDiff_two_dgmMapActivation_softplus :
    ContDiff ℝ 2 (dgmMapActivation (N := m) Real.softplus) :=
  contDiff_dgmMapActivation contDiff_two_softplus

/-- Coordinatewise `Real.softplus` maps `EuclideanSpace ℝ (Fin m)` strictly into the open positive
orthant $\{a \in \mathbb{R}^m \mid \forall i,\, 0 < a_i\}$. -/
theorem dgmMapActivation_softplus_mem_posOrthant (v : EuclideanSpace ℝ (Fin m)) :
    dgmMapActivation Real.softplus v ∈
      {a : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 < a i} := fun i ↦ by
  rw [dgmMapActivation_apply]; exact Real.softplus_pos (v i)

/-- The positive-orthant DGM control-network activation pair ($\sigma_\alpha = \tanh$ and
coordinatewise `Real.softplus` readout) yields a globally $C^2$ control network $\alpha_\phi$. -/
theorem contDiff_two_dgmControlNet_tanh_softplus (ϕ : DgmControlWeights d N m) :
    ContDiff ℝ 2 (dgmControlNet Real.tanh (dgmMapActivation Real.softplus) ϕ) :=
  contDiff_two_dgmControlNet contDiff_two_dgmTanh contDiff_two_dgmMapActivation_softplus ϕ

/-- Every space-time DGM control network with coordinatewise `Real.softplus` output activation
takes values strictly inside the open positive orthant
$\{a \in \mathbb{R}^m \mid \forall i,\, 0 < a_i\}$. -/
theorem dgmControlNet_softplus_mem_posOrthant (σAlpha : ℝ → ℝ) (ϕ : DgmControlWeights d N m)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    dgmControlNet σAlpha (dgmMapActivation Real.softplus) ϕ p ∈
      {a : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 < a i} := by
  rw [dgmControlNet_apply]; exact dgmMapActivation_softplus_mem_posOrthant _

/-- The positive-orthant classical feedforward control network with $\sigma_\alpha = \tanh$ and
coordinatewise `Real.softplus` output activation is globally $C^2$. -/
theorem contDiff_two_mlpControlNet_tanh_softplus (ϕ : MlpWeights d N m) :
    ContDiff ℝ 2 (mlpControlNet Real.tanh (dgmMapActivation Real.softplus) ϕ) :=
  contDiff_two_mlpControlNet contDiff_two_dgmTanh contDiff_two_dgmMapActivation_softplus ϕ

/-- Every classical space-time feedforward control network with coordinatewise `Real.softplus`
output activation takes values strictly inside the open positive orthant
$\{a \in \mathbb{R}^m \mid \forall i,\, 0 < a_i\}$. -/
theorem mlpControlNet_softplus_mem_posOrthant (σAlpha : ℝ → ℝ) (ϕ : MlpWeights d N m)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    mlpControlNet σAlpha (dgmMapActivation Real.softplus) ϕ p ∈
      {a : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 < a i} := by
  rw [mlpControlNet_apply]; exact dgmMapActivation_softplus_mem_posOrthant _

end ConcreteActivations

end Papers.arxiv_2505_15602

end
