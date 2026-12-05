module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anran Li, John P. Swensen, Mehdi
   Hosseinzadeh, "Provably-Stable Neural Network-Based Control of Nonlinear Systems",
   arXiv:2502.00248, https://arxiv.org/abs/2502.00248, DOI:
   https://doi.org/10.1016/j.engappai.2024.109252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2502_00248.OneStepStability

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Neural-Network Training Dataset and NN-Based Predictive Control

Offline grid training dataset construction, canonical feedforward `NeuralNetwork.ANN` controller
realizations, continuity and compact-domain boundedness of neural-network outputs, and closed-loop
Lyapunov stability and tracking-error convergence under bounded approximation errors. All results
hold under standard Lean axioms.

## Main declarations

- `TrainingSample`, `IsOptimalTrainingSample`, `trainingGridDataset`, `ncard_trainingGridDataset`.
- `annControlInput`, `annLyapunovMatrix`, `annClosedLoopStep`, `continuous_annControlInput`,
  `continuous_annLyapunovMatrix`, `bddAbove_annControlInput_of_isCompact`,
  `bddAbove_annLyapunovMatrix_of_isCompact`.
- `supDeltaUNorm`, `supDeltaPNorm`, `nnMinTheta`, `nnErrorThreshold`, `nnControl_deltaV_step`,
  `nnControl_stability_and_convergence`, `nnControl_stability_and_convergence_const_P`,
  `nnControl_ultimate_bound_explicit`, `annControl_stability_and_convergence`.
- `nnErrorThreshold_tendsto_zero`, `tendsto_nnErrorThreshold_atTop`, `nnErrorThreshold_ideal`.

## Source correspondence

- `main.tex:447-489`: `TrainingSample`,
  `IsOptimalTrainingSample`, `trainingGridDataset`, `ncard_trainingGridDataset`,
  `annControlInput`, `annLyapunovMatrix`.
- `main.tex:513-665` (`\label{theorem:NNControl}`, `\eqref{eq:vartheta}`): `annClosedLoopStep`,
  `supDeltaUNorm`, `supDeltaPNorm`, `nnMinTheta`, `nnErrorThreshold`, `nnControl_deltaV_step`,
  `nnControl_stability_and_convergence`, `annControl_stability_and_convergence`,
  `nnErrorThreshold_tendsto_zero`, `tendsto_nnErrorThreshold_atTop`, `nnErrorThreshold_ideal`.

## Formalization Notes

See `README.md#formalization-notes` for the cross-step optimality feasibility condition.
-/

namespace Papers.arxiv_2502_00248

open Filter Topology
open scoped Matrix

public section

/-! ### Offline Grid Training Dataset and Feedforward `NeuralNetwork.ANN` Controller -/

/-- Labeled training tuple $(x^i, r^i, u^i, P^i)$ pairing state and reference with targets. -/
@[ext]
structure TrainingSample (n p m : ℕ) where
  /-- Sampled state vector $x^i \in \mathbb{R}^n$. -/
  x : Fin n → ℝ
  /-- Sampled desired reference signal $r^i \in \mathbb{R}^m$. -/
  r : Fin m → ℝ
  /-- Target control input $u^i \in \mathbb{R}^p$. -/
  u : Fin p → ℝ
  /-- Target Lyapunov weighting matrix $P^i \in \mathbb{R}^{n \times n}$. -/
  P : Matrix (Fin n) (Fin n) ℝ

/-- Optimality predicate for a labeled training sample $(x^i, r^i, u^i, P^i)$ on $\mathcal{X}$. -/
def IsOptimalTrainingSample {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (θ : ℝ) (s : TrainingSample n p m) : Prop :=
  s.x ∈ 𝒳 ∧ ∃ xr ur, IsSteadyStateAdmissible sys 𝒳 s.r xr ur ∧
    IsOneStepOptimal Qx Qu xr ur (sys.jacobianAt s.x) (sys.inputMatrixAt s.x) θ s.x s.u s.P

/-- Unfolding lemma for `IsOptimalTrainingSample`. -/
@[simp] theorem isOptimalTrainingSample_iff {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (θ : ℝ) (s : TrainingSample n p m) : IsOptimalTrainingSample sys 𝒳 Qx Qu θ s ↔
      s.x ∈ 𝒳 ∧ ∃ xr ur, IsSteadyStateAdmissible sys 𝒳 s.r xr ur ∧
        IsOneStepOptimal Qx Qu xr ur (sys.jacobianAt s.x) (sys.inputMatrixAt s.x) θ s.x s.u s.P :=
  by rw [IsOptimalTrainingSample]

/-- Grid training dataset $\mathbb{D}_{\mathrm{training}}$ over $N_x \times N_r$ sample cells. -/
def trainingGridDataset {n p m Nx Nr : ℕ} (xGrid : Fin Nx → Fin n → ℝ)
    (rGrid : Fin Nr → Fin m → ℝ) (uSol : Fin Nx → Fin Nr → Fin p → ℝ)
    (PSol : Fin Nx → Fin Nr → Matrix (Fin n) (Fin n) ℝ) : Set (TrainingSample n p m) :=
  Set.range fun ij : Fin Nx × Fin Nr ↦ ⟨xGrid ij.1, rGrid ij.2, uSol ij.1 ij.2, PSol ij.1 ij.2⟩

/-- Unapplied definitional equation for `trainingGridDataset`. -/
theorem trainingGridDataset_def {n p m Nx Nr : ℕ} (xGrid : Fin Nx → Fin n → ℝ)
    (rGrid : Fin Nr → Fin m → ℝ) (uSol : Fin Nx → Fin Nr → Fin p → ℝ)
    (PSol : Fin Nx → Fin Nr → Matrix (Fin n) (Fin n) ℝ) :
    trainingGridDataset xGrid rGrid uSol PSol = Set.range fun ij : Fin Nx × Fin Nr ↦
      ⟨xGrid ij.1, rGrid ij.2, uSol ij.1 ij.2, PSol ij.1 ij.2⟩ := by rw [trainingGridDataset]

/-- Exact cardinality $|\mathbb{D}_{\mathrm{training}}| = N_x \cdot N_r$ for injective grids. -/
theorem ncard_trainingGridDataset {n p m Nx Nr : ℕ}
    {xGrid : Fin Nx → Fin n → ℝ} {rGrid : Fin Nr → Fin m → ℝ}
    (hx : Function.Injective xGrid) (hr : Function.Injective rGrid)
    (uSol : Fin Nx → Fin Nr → Fin p → ℝ) (PSol : Fin Nx → Fin Nr → Matrix (Fin n) (Fin n) ℝ) :
    (trainingGridDataset xGrid rGrid uSol PSol).ncard = Nx * Nr := by
  rw [trainingGridDataset_def, Set.ncard_range_of_injective fun _ _ h ↦
    Prod.ext (hx (congrArg TrainingSample.x h)) (hr (congrArg TrainingSample.r h))]; simp

/-- Control-input realization $\hat{u}(x, r) \in \mathbb{R}^p$ from the first $p$ outputs. -/
noncomputable def annControlInput (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {n p m : ℕ}
    (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n) (x : Fin n → ℝ) (r : Fin m → ℝ) :
    Fin p → ℝ := fun i ↦ Φ.realizeAt a hin hout (Fin.append x r) (Fin.castAdd (n * n) i)

/-- Unapplied definitional equation for `annControlInput`. -/
theorem annControlInput_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {n p m : ℕ}
    (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n) : annControlInput Φ a hin hout =
      fun x r i ↦ Φ.realizeAt a hin hout (Fin.append x r) (Fin.castAdd (n * n) i) := by
  ext x r i; rw [annControlInput]

/-- Coordinate evaluation equation for `annControlInput`. -/
@[simp] theorem annControlInput_apply (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {n p m : ℕ}
    (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n)
    (x : Fin n → ℝ) (r : Fin m → ℝ) (i : Fin p) : annControlInput Φ a hin hout x r i =
      Φ.realizeAt a hin hout (Fin.append x r) (Fin.castAdd (n * n) i) := by rw [annControlInput]

/-- Lyapunov-matrix realization $\hat{P}(x, r) \in \mathbb{R}^{n \times n}$ from `Φ`. -/
noncomputable def annLyapunovMatrix (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {n p m : ℕ}
    (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n) (x : Fin n → ℝ) (r : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
  Φ.realizeAt a hin hout (Fin.append x r) (Fin.natAdd p (finProdFinEquiv (i, j)))

/-- Unapplied definitional equation for `annLyapunovMatrix`. -/
theorem annLyapunovMatrix_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {n p m : ℕ}
    (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n) : annLyapunovMatrix Φ a hin hout =
      fun x r ↦ Matrix.of fun i j ↦
        Φ.realizeAt a hin hout (Fin.append x r) (Fin.natAdd p (finProdFinEquiv (i, j))) := by
  ext x r i j; rw [annLyapunovMatrix]

/-- Entrywise evaluation equation for `annLyapunovMatrix`. -/
@[simp] theorem annLyapunovMatrix_apply (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {n p m : ℕ}
    (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n)
    (x : Fin n → ℝ) (r : Fin m → ℝ) (i j : Fin n) : annLyapunovMatrix Φ a hin hout x r i j =
      Φ.realizeAt a hin hout (Fin.append x r) (Fin.natAdd p (finProdFinEquiv (i, j))) := by
  rw [annLyapunovMatrix, Matrix.of_apply]

private theorem continuous_finAppend_uncurry (n m : ℕ) :
    Continuous (fun xr : (Fin n → ℝ) × (Fin m → ℝ) ↦ Fin.append xr.1 xr.2) := by
  refine continuous_pi fun k ↦ k.addCases (fun i ↦ ?_) (fun j ↦ ?_)
  · simpa only [Fin.append_left, Function.comp_def] using (continuous_apply i).comp continuous_fst
  · simpa only [Fin.append_right, Function.comp_def] using
      (continuous_apply j).comp continuous_snd

/-- Joint continuity of `(x, r) ↦ annControlInput Φ a hin hout x r` for continuous `a`. -/
theorem continuous_uncurry_annControlInput (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    {n p m : ℕ} (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n) :
    Continuous (fun xr : (Fin n → ℝ) × (Fin m → ℝ) ↦ annControlInput Φ a hin hout xr.1 xr.2) := by
  refine continuous_pi fun i ↦ ?_
  simpa only [annControlInput_apply, Function.comp_def] using
    (continuous_apply (Fin.castAdd (n * n) i)).comp
      ((Φ.continuous_realizeAt ha hin hout).comp (continuous_finAppend_uncurry n m))

/-- Continuity of `x ↦ annControlInput Φ a hin hout x r` at fixed `r` for continuous `a`. -/
theorem continuous_annControlInput (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    {n p m : ℕ} (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n) (r : Fin m → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ annControlInput Φ a hin hout x r) :=
  (continuous_uncurry_annControlInput Φ ha hin hout).comp (continuous_id.prodMk continuous_const)

/-- Joint continuity of `(x, r) ↦ annLyapunovMatrix Φ a hin hout x r` for continuous `a`. -/
theorem continuous_uncurry_annLyapunovMatrix (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Continuous a) {n p m : ℕ} (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n) :
    Continuous
      (fun xr : (Fin n → ℝ) × (Fin m → ℝ) ↦ annLyapunovMatrix Φ a hin hout xr.1 xr.2) := by
  refine continuous_matrix fun i j ↦ ?_
  simpa only [annLyapunovMatrix_apply, Function.comp_def] using
    (continuous_apply (Fin.natAdd p (finProdFinEquiv (i, j)))).comp
      ((Φ.continuous_realizeAt ha hin hout).comp (continuous_finAppend_uncurry n m))

/-- Continuity of `x ↦ annLyapunovMatrix Φ a hin hout x r` at fixed `r` for continuous `a`. -/
theorem continuous_annLyapunovMatrix (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    {n p m : ℕ} (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n) (r : Fin m → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ annLyapunovMatrix Φ a hin hout x r) :=
  (continuous_uncurry_annLyapunovMatrix Φ ha hin hout).comp
    (continuous_id.prodMk continuous_const)

/-- Boundedness of the `NeuralNetwork.ANN` control output norm on compact $\mathcal{X}$. -/
theorem bddAbove_annControlInput_of_isCompact (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Continuous a) {n p m : ℕ} (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n)
    {𝒳 : Set (Fin n → ℝ)} (h𝒳 : IsCompact 𝒳) (r : Fin m → ℝ) :
    BddAbove ((fun x ↦ euclidNorm (annControlInput Φ a hin hout x r)) '' 𝒳) := by
  have he : Continuous (euclidNorm (n := p)) := by
    rw [euclidNorm_def]; exact continuous_norm.comp (PiLp.continuous_toLp 2 _)
  exact h𝒳.bddAbove_image (he.comp (continuous_annControlInput Φ ha hin hout r)).continuousOn

/-- Boundedness of the `NeuralNetwork.ANN` Lyapunov-matrix norm on compact $\mathcal{X}$. -/
theorem bddAbove_annLyapunovMatrix_of_isCompact (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Continuous a) {n p m : ℕ} (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n)
    {𝒳 : Set (Fin n → ℝ)} (h𝒳 : IsCompact 𝒳) (r : Fin m → ℝ) :
    BddAbove ((fun x ↦ matrixOpNorm (annLyapunovMatrix Φ a hin hout x r)) '' 𝒳) := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨fun M ↦ (Matrix.toLpLin 2 2 M).toContinuousLinearMap, fun _ _ ↦ by ext v; simp⟩,
      fun _ _ ↦ by ext v; simp⟩
  have hm : Continuous (matrixOpNorm (m := n) (n := n)) := by
    rw [matrixOpNorm_def]; exact continuous_norm.comp L.continuous_of_finiteDimensional
  exact h𝒳.bddAbove_image (hm.comp (continuous_annLyapunovMatrix Φ ha hin hout r)).continuousOn

/-- Closed-loop one-step transition $x \mapsto f(x) + g(x) \hat{u}(x, r)$ under `Φ`. -/
noncomputable def annClosedLoopStep {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n)
    (r : Fin m → ℝ) (x : Fin n → ℝ) : Fin n → ℝ := sys.step x (annControlInput Φ a hin hout x r)

/-- Unapplied definitional equation for `annClosedLoopStep`. -/
theorem annClosedLoopStep_def {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n) :
    annClosedLoopStep sys Φ a hin hout =
      fun r x ↦ sys.step x (annControlInput Φ a hin hout x r) := by
  ext r x i; rw [annClosedLoopStep]

/-- Evaluation equation for `annClosedLoopStep`. -/
@[simp] theorem annClosedLoopStep_apply {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n)
    (r : Fin m → ℝ) (x : Fin n → ℝ) : annClosedLoopStep sys Φ a hin hout r x =
      sys.step x (annControlInput Φ a hin hout x r) := by rw [annClosedLoopStep]

/-! ### Neural-Network Error Suprema, Decay Threshold, and Error Bound Formula -/

/-- Trajectory-wide supremum $\bar{\Delta u} = \sup_{t \ge 0} \Vert \Delta u(t) \Vert$. -/
noncomputable def supDeltaUNorm {p : ℕ} (deltaU : ℕ → Fin p → ℝ) : ℝ := ⨆ t, euclidNorm (deltaU t)

/-- Definitional equation for `supDeltaUNorm`. -/
theorem supDeltaUNorm_def {p : ℕ} (deltaU : ℕ → Fin p → ℝ) :
    supDeltaUNorm deltaU = ⨆ t : ℕ, euclidNorm (deltaU t) := by rw [supDeltaUNorm]

/-- Non-negativity of `supDeltaUNorm`. -/
theorem supDeltaUNorm_nonneg {p : ℕ} (deltaU : ℕ → Fin p → ℝ) : 0 ≤ supDeltaUNorm deltaU := by
  rw [supDeltaUNorm_def]; exact Real.iSup_nonneg fun t ↦ euclidNorm_nonneg (deltaU t)

/-- Pointwise upper bound $\Vert \Delta u(t) \Vert \le \bar{\Delta u}$ for bounded `deltaU`. -/
theorem le_supDeltaUNorm {p : ℕ} {deltaU : ℕ → Fin p → ℝ}
    (hbdd : BddAbove (Set.range fun t : ℕ ↦ euclidNorm (deltaU t))) (t : ℕ) :
    euclidNorm (deltaU t) ≤ supDeltaUNorm deltaU := by
  rw [supDeltaUNorm_def]; exact le_ciSup hbdd t

/-- Value of `supDeltaUNorm` on a constant input-error sequence. -/
@[simp] theorem supDeltaUNorm_const {p : ℕ} (du : Fin p → ℝ) :
    supDeltaUNorm (fun _ : ℕ ↦ du) = euclidNorm du := by rw [supDeltaUNorm_def, ciSup_const]

/-- Trajectory-wide supremum $\bar{\Delta P} = \sup_{t \ge 0} \Vert \Delta P(t) \Vert$. -/
noncomputable def supDeltaPNorm {n : ℕ} (deltaP : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨆ t : ℕ, matrixOpNorm (deltaP t)

/-- Definitional equation for `supDeltaPNorm`. -/
theorem supDeltaPNorm_def {n : ℕ} (deltaP : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    supDeltaPNorm deltaP = ⨆ t : ℕ, matrixOpNorm (deltaP t) := by rw [supDeltaPNorm]

/-- Non-negativity of `supDeltaPNorm`. -/
theorem supDeltaPNorm_nonneg {n : ℕ} (deltaP : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ supDeltaPNorm deltaP := by
  rw [supDeltaPNorm_def]; exact Real.iSup_nonneg fun t ↦ matrixOpNorm_nonneg (deltaP t)

/-- Pointwise upper bound $\Vert \Delta P(t) \Vert \le \bar{\Delta P}$ for bounded `deltaP`. -/
theorem le_supDeltaPNorm {n : ℕ} {deltaP : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hbdd : BddAbove (Set.range fun t : ℕ ↦ matrixOpNorm (deltaP t))) (t : ℕ) :
    matrixOpNorm (deltaP t) ≤ supDeltaPNorm deltaP := by
  rw [supDeltaPNorm_def]; exact le_ciSup hbdd t

/-- Value of `supDeltaPNorm` on a constant matrix-error sequence. -/
@[simp] theorem supDeltaPNorm_const {n : ℕ} (dP : Matrix (Fin n) (Fin n) ℝ) :
    supDeltaPNorm (fun _ : ℕ ↦ dP) = matrixOpNorm dP := by rw [supDeltaPNorm_def, ciSup_const]

/-- Minimum decay parameter threshold required under NN approximation errors. -/
noncomputable def nnMinTheta (lamMinBar lamMaxBar deltaPBar muG deltaUBar : ℝ) : ℝ :=
  Real.sqrt deltaPBar + Real.sqrt deltaPBar * Real.sqrt lamMaxBar / Real.sqrt lamMinBar +
    (Real.sqrt lamMaxBar + Real.sqrt deltaPBar) * muG * deltaUBar

/-- Unapplied definitional equation for `nnMinTheta`. -/
theorem nnMinTheta_def : nnMinTheta = fun lamMinBar lamMaxBar deltaPBar muG deltaUBar ↦
    Real.sqrt deltaPBar + Real.sqrt deltaPBar * Real.sqrt lamMaxBar / Real.sqrt lamMinBar +
      (Real.sqrt lamMaxBar + Real.sqrt deltaPBar) * muG * deltaUBar := by
  ext lamMinBar lamMaxBar deltaPBar muG deltaUBar; rw [nnMinTheta]

/-- Evaluation equation for `nnMinTheta`. -/
@[simp] theorem nnMinTheta_apply (lamMinBar lamMaxBar deltaPBar muG deltaUBar : ℝ) :
    nnMinTheta lamMinBar lamMaxBar deltaPBar muG deltaUBar =
      Real.sqrt deltaPBar + Real.sqrt deltaPBar * Real.sqrt lamMaxBar / Real.sqrt lamMinBar +
        (Real.sqrt lamMaxBar + Real.sqrt deltaPBar) * muG * deltaUBar := by rw [nnMinTheta]

/-- Non-negativity of `nnMinTheta` when $\mu_g \ge 0$ and $\bar{\Delta u} \ge 0$. -/
theorem nnMinTheta_nonneg (lamMinBar lamMaxBar deltaPBar : ℝ) {muG deltaUBar : ℝ}
    (hμg : 0 ≤ muG) (hdu : 0 ≤ deltaUBar) :
    0 ≤ nnMinTheta lamMinBar lamMaxBar deltaPBar muG deltaUBar := by
  rw [nnMinTheta_apply]; positivity

/-- Vanishing of `nnMinTheta` when $\bar{\Delta P} = 0$ and $\bar{\Delta u} = 0$. -/
theorem nnMinTheta_zero (lamMinBar lamMaxBar muG : ℝ) :
    nnMinTheta lamMinBar lamMaxBar 0 muG 0 = 0 := by rw [nnMinTheta_apply]; simp

/-- Tracking-error drift threshold $\vartheta$ for neural-network predictive control. -/
noncomputable def nnErrorThreshold
    (lamMinBar lamMaxBar delta deltaPBar muG gXrNorm deltaUBar θ : ℝ) : ℝ :=
  (3 * Real.sqrt lamMaxBar * delta + Real.sqrt deltaPBar * delta +
      (Real.sqrt lamMaxBar + Real.sqrt deltaPBar) * gXrNorm * deltaUBar) /
    (θ - nnMinTheta lamMinBar lamMaxBar deltaPBar muG deltaUBar)

/-- Unapplied definitional equation for `nnErrorThreshold`. -/
theorem nnErrorThreshold_def :
    nnErrorThreshold = fun lamMinBar lamMaxBar delta deltaPBar muG gXrNorm deltaUBar θ ↦
      (3 * Real.sqrt lamMaxBar * delta + Real.sqrt deltaPBar * delta +
          (Real.sqrt lamMaxBar + Real.sqrt deltaPBar) * gXrNorm * deltaUBar) /
        (θ - nnMinTheta lamMinBar lamMaxBar deltaPBar muG deltaUBar) := by
  ext lamMinBar lamMaxBar delta deltaPBar muG gXrNorm deltaUBar θ; rw [nnErrorThreshold]

/-- Evaluation equation for `nnErrorThreshold`. -/
@[simp] theorem nnErrorThreshold_apply
    (lamMinBar lamMaxBar delta deltaPBar muG gXrNorm deltaUBar θ : ℝ) :
    nnErrorThreshold lamMinBar lamMaxBar delta deltaPBar muG gXrNorm deltaUBar θ =
      (3 * Real.sqrt lamMaxBar * delta + Real.sqrt deltaPBar * delta +
          (Real.sqrt lamMaxBar + Real.sqrt deltaPBar) * gXrNorm * deltaUBar) /
        (θ - nnMinTheta lamMinBar lamMaxBar deltaPBar muG deltaUBar) := by rw [nnErrorThreshold]

/-! ### Perturbed One-Step Lyapunov Difference Bound -/

private theorem euclidNorm_input_perturbation_le {n p m : ℕ} {sys : AffineNonlinearSystem n p m}
    {𝒳 : Set (Fin n → ℝ)} {xr x_t : Fin n → ℝ} {du : Fin p → ℝ} {μf μg deltaUBar : ℝ}
    (hlip : HasLipschitzDynamics sys 𝒳 μf μg) (hx_t : x_t ∈ 𝒳) (hxr : xr ∈ 𝒳)
    (hu_bnd : euclidNorm du ≤ deltaUBar) : euclidNorm (sys.g x_t *ᵥ du) ≤
      μg * deltaUBar * euclidNorm (x_t - xr) + matrixOpNorm (sys.g xr) * deltaUBar := by
  obtain ⟨_, hμg0, _, hg_lip⟩ := (hasLipschitzDynamics_iff sys 𝒳 μf μg).mp hlip
  have htri : euclidNorm (sys.g x_t *ᵥ du) ≤
      euclidNorm ((sys.g x_t - sys.g xr) *ᵥ du) + euclidNorm (sys.g xr *ᵥ du) := by
    rw [show sys.g x_t *ᵥ du = (sys.g x_t - sys.g xr) *ᵥ du + sys.g xr *ᵥ du by
      rw [Matrix.sub_mulVec, sub_add_cancel]]; exact euclidNorm_add_le _ _
  linarith [euclidNorm_mulVec_le (sys.g x_t - sys.g xr) du, euclidNorm_mulVec_le (sys.g xr) du,
    mul_le_mul (hg_lip x_t hx_t xr hxr) hu_bnd (euclidNorm_nonneg du)
      (mul_nonneg hμg0 (euclidNorm_nonneg _)),
    mul_le_mul_of_nonneg_left hu_bnd (matrixOpNorm_nonneg (sys.g xr))]

private theorem euclidNorm_ideal_step_sub_le {n p m : ℕ} [NeZero n]
    {sys : AffineNonlinearSystem n p m} {𝒳 : Set (Fin n → ℝ)} {xr x_t : Fin n → ℝ}
    {u_t : Fin p → ℝ} {P_t : Matrix (Fin n) (Fin n) ℝ} {δ θ lamMinBar lamMaxBar : ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 δ) (hθ : 0 < θ) (hx_t : x_t ∈ 𝒳)
    (hfeas_t : IsOneStepFeasible (sys.jacobianAt x_t) (sys.inputMatrixAt x_t) xr θ x_t u_t P_t)
    (hlam_min : 0 < lamMinBar ∧ lamMinBar ≤ lambdaMin hfeas_t.posDef)
    (hlam_max_t : lambdaMax hfeas_t.posDef ≤ lamMaxBar) : euclidNorm (sys.step x_t u_t - xr) ≤
      δ + (Real.sqrt lamMaxBar / Real.sqrt lamMinBar) * euclidNorm (x_t - xr) := by
  have hP_t : P_t.PosDef := hfeas_t.posDef
  obtain ⟨_, _, hlin_bnd⟩ := (hasLinearizationErrorBound_iff sys 𝒳 δ).mp hlin
  have hfeas_ineq := ((isOneStepFeasible_iff _ _ _ _ _ _ _).mp hfeas_t).2
  rw [sys.inputMatrixAt_apply, lyapunovFun_apply, lyapunovFun_apply] at hfeas_ineq
  have hlow := le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlam_min.2)
    (euclidNorm_nonneg _)) (sqrt_lambdaMin_mul_euclidNorm_le_quadNorm hP_t
      (sys.jacobianAt x_t *ᵥ x_t + sys.g x_t *ᵥ u_t - xr))
  have hhigh := le_trans (quadNorm_le_sqrt_lambdaMax_mul_euclidNorm hP_t (x_t - xr))
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlam_max_t) (euclidNorm_nonneg _))
  have hlin_step : euclidNorm (sys.jacobianAt x_t *ᵥ x_t + sys.g x_t *ᵥ u_t - xr) ≤
      (Real.sqrt lamMaxBar / Real.sqrt lamMinBar) * euclidNorm (x_t - xr) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hlam_min.1)]
    nlinarith [euclidNorm_nonneg (x_t - xr)]
  have htri : euclidNorm (sys.step x_t u_t - xr) ≤
      euclidNorm (sys.f x_t - sys.jacobianAt x_t *ᵥ x_t) +
        euclidNorm (sys.jacobianAt x_t *ᵥ x_t + sys.g x_t *ᵥ u_t - xr) := by
    rw [show sys.step x_t u_t - xr = (sys.f x_t - sys.jacobianAt x_t *ᵥ x_t) +
      (sys.jacobianAt x_t *ᵥ x_t + sys.g x_t *ᵥ u_t - xr) by rw [sys.step_apply]; abel]
    exact euclidNorm_add_le _ _
  linarith [hlin_bnd x_t hx_t]

private theorem nnControl_unperturbed_step_le {n p m : ℕ} [NeZero n]
    {sys : AffineNonlinearSystem n p m} {𝒳 : Set (Fin n → ℝ)}
    {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin p) (Fin p) ℝ}
    {xr : Fin n → ℝ} {ur : Fin p → ℝ} {δ θ lamMaxBar : ℝ} {x : ℕ → Fin n → ℝ}
    {uStar deltaU : ℕ → Fin p → ℝ} {PStar : ℕ → Matrix (Fin n) (Fin n) ℝ} {t : ℕ}
    (hlin : HasLinearizationErrorBound sys 𝒳 δ) (hx_t : x t ∈ 𝒳)
    (hx_step : x (t + 1) = sys.step (x t) (uStar t + deltaU t))
    (hopt_t : IsOneStepOptimal Qx Qu xr ur (sys.jacobianAt (x t)) (sys.inputMatrixAt (x t))
      θ (x t) (uStar t) (PStar t))
    (hopt_t1 : IsOneStepOptimal Qx Qu xr ur (sys.jacobianAt (x (t + 1)))
      (sys.inputMatrixAt (x (t + 1))) θ (x (t + 1)) (uStar (t + 1)) (PStar (t + 1)))
    (hcross : IsOneStepFeasible (sys.jacobianAt (x (t + 1))) (sys.inputMatrixAt (x (t + 1)))
      xr θ (x (t + 1)) (uStar (t + 1)) (PStar t))
    (hlam_max_t : lambdaMax hopt_t.posDef ≤ lamMaxBar) :
    lyapunovFun xr (PStar (t + 1)) (x (t + 1)) - lyapunovFun xr (PStar t) (x t) ≤
      Real.sqrt lamMaxBar * δ - θ * euclidNorm (x t - xr) +
        Real.sqrt lamMaxBar * euclidNorm (sys.g (x t) *ᵥ deltaU t) := by
  have hPt : (PStar t).PosDef := hopt_t.posDef
  obtain ⟨_, _, herr_all⟩ := (hasLinearizationErrorBound_iff sys 𝒳 δ).mp hlin
  let r_lin : Fin n → ℝ := sys.f (x t) - sys.jacobianAt (x t) *ᵥ x t
  let z_pred : Fin n → ℝ := sys.jacobianAt (x t) *ᵥ x t + sys.g (x t) *ᵥ uStar t - xr
  let z_du : Fin n → ℝ := sys.g (x t) *ᵥ deltaU t
  have hcost_cmp := ((isOneStepOptimal_iff Qx Qu xr ur (sys.jacobianAt (x (t + 1)))
    (sys.inputMatrixAt (x (t + 1))) θ (x (t + 1)) (uStar (t + 1)) (PStar (t + 1))).mp hopt_t1).2
    (uStar (t + 1)) (PStar t) hcross
  rw [oneStepCost_apply, oneStepCost_apply] at hcost_cmp
  have hdv5 : lyapunovFun xr (PStar (t + 1)) (x (t + 1)) ≤ lyapunovFun xr (PStar t) (x (t + 1)) :=
    by nlinarith [lyapunovFun_nonneg xr (PStar (t + 1)) (x (t + 1)),
      lyapunovFun_nonneg xr (PStar t) (x (t + 1))]
  have htri_Pt : lyapunovFun xr (PStar t) (x (t + 1)) ≤
      quadNorm (PStar t) r_lin + quadNorm (PStar t) z_pred + quadNorm (PStar t) z_du := by
    rw [lyapunovFun_apply, show x (t + 1) - xr = (r_lin + z_pred) + z_du by
      rw [hx_step, sys.step_apply, Matrix.mulVec_add]; simp only [r_lin, z_pred, z_du]; abel]
    linarith [quadNorm_add_le_of_posDef hPt (r_lin + z_pred) z_du,
      quadNorm_add_le_of_posDef hPt r_lin z_pred]
  have herr_Pt := le_trans (quadNorm_le_sqrt_lambdaMax_mul_euclidNorm hPt r_lin)
    (mul_le_mul (Real.sqrt_le_sqrt hlam_max_t) (herr_all (x t) hx_t)
      (euclidNorm_nonneg r_lin) (Real.sqrt_nonneg _))
  have hdu_Pt := le_trans (quadNorm_le_sqrt_lambdaMax_mul_euclidNorm hPt z_du)
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlam_max_t) (euclidNorm_nonneg z_du))
  have hdesc_t := (isOneStepFeasible_iff _ _ _ _ _ _ _).mp hopt_t.isOneStepFeasible |>.2
  rw [AffineNonlinearSystem.inputMatrixAt_apply, lyapunovFun_apply] at hdesc_t; linarith

/-- One-step upper bound on the perturbed Lyapunov difference $\Delta V(t)$ under bounded
neural-network approximation errors $\Delta u(t)$ and $\Delta P(t)$. -/
theorem nnControl_deltaV_step {n p m : ℕ} [NeZero n] {sys : AffineNonlinearSystem n p m}
    {𝒳 : Set (Fin n → ℝ)} {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin p) (Fin p) ℝ}
    {r : Fin m → ℝ} {xr : Fin n → ℝ} {ur : Fin p → ℝ} {δ μf μg θ : ℝ} {x : ℕ → Fin n → ℝ}
    {uStar deltaU : ℕ → Fin p → ℝ} {PStar deltaP : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 δ) (hlip : HasLipschitzDynamics sys 𝒳 μf μg)
    (hss : IsSteadyStateAdmissible sys 𝒳 r xr ur) (hθ : 0 < θ) (hx_mem : ∀ k : ℕ, x k ∈ 𝒳)
    (hx_step : ∀ k : ℕ, x (k + 1) = sys.step (x k) (uStar k + deltaU k))
    (hopt : ∀ k : ℕ, IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (x k)) (sys.inputMatrixAt (x k)) θ (x k) (uStar k) (PStar k))
    (hcross : ∀ k : ℕ, IsOneStepFeasible (sys.jacobianAt (x (k + 1)))
      (sys.inputMatrixAt (x (k + 1))) xr θ (x (k + 1)) (uStar (k + 1)) (PStar k))
    (hbdd_max : BddAbove (Set.range fun k : ℕ ↦ lambdaMax (hopt k).posDef))
    (hpos_min : 0 < infLambdaMin (fun k : ℕ ↦ (hopt k).posDef))
    (hbdd_du : BddAbove (Set.range fun k : ℕ ↦ euclidNorm (deltaU k)))
    (hbdd_dP : BddAbove (Set.range fun k : ℕ ↦ matrixOpNorm (deltaP k))) (t : ℕ) :
    lyapunovFun xr (PStar (t + 1) + deltaP (t + 1)) (x (t + 1)) -
        lyapunovFun xr (PStar t + deltaP t) (x t) ≤
      (3 * Real.sqrt (supLambdaMax fun k : ℕ ↦ (hopt k).posDef) * δ +
          Real.sqrt (supDeltaPNorm deltaP) * δ +
          (Real.sqrt (supLambdaMax fun k : ℕ ↦ (hopt k).posDef) +
              Real.sqrt (supDeltaPNorm deltaP)) *
            matrixOpNorm (sys.g xr) * supDeltaUNorm deltaU) -
        (θ - nnMinTheta (infLambdaMin fun k : ℕ ↦ (hopt k).posDef)
          (supLambdaMax fun k : ℕ ↦ (hopt k).posDef)
          (supDeltaPNorm deltaP) μg (supDeltaUNorm deltaU)) * euclidNorm (x t - xr) := by
  let hP : ∀ k : ℕ, (PStar k).PosDef := fun k ↦ (hopt k).posDef
  let lMin : ℝ := infLambdaMin hP; let lMax : ℝ := supLambdaMax hP
  let du : ℝ := supDeltaUNorm deltaU; let dP : ℝ := supDeltaPNorm deltaP
  have hδ0 : 0 ≤ δ := ((hasLinearizationErrorBound_iff sys 𝒳 δ).mp hlin).1
  have hxr : xr ∈ 𝒳 := ((isSteadyStateAdmissible_iff sys 𝒳 r xr ur).mp hss).1
  let z₁ : Fin n → ℝ := sys.step (x t) (uStar t) - xr
  let z₂ : Fin n → ℝ := sys.g (x t) *ᵥ deltaU t
  have hnext_mat : lyapunovFun xr (PStar (t + 1) + deltaP (t + 1)) (x (t + 1)) ≤
      lyapunovFun xr (PStar (t + 1)) (x (t + 1)) +
        quadNorm (deltaP (t + 1)) (x (t + 1) - xr) := by
    rw [lyapunovFun_apply, lyapunovFun_apply]; exact quadNorm_add_matrix_le _ _ _
  have hnext_dP : quadNorm (deltaP (t + 1)) (x (t + 1) - xr) ≤
      Real.sqrt dP * euclidNorm z₁ + Real.sqrt dP * euclidNorm z₂ := by
    rw [show x (t + 1) - xr = z₁ + z₂ by
      rw [hx_step t, sys.step_apply, Matrix.mulVec_add]; simp only [z₁, z₂, sys.step_apply]; abel,
      ← mul_add]
    exact le_trans (quadNorm_le_sqrt_opNorm_mul_euclidNorm _ _)
      (mul_le_mul (Real.sqrt_le_sqrt (le_supDeltaPNorm hbdd_dP (t + 1))) (euclidNorm_add_le z₁ z₂)
        (euclidNorm_nonneg _) (Real.sqrt_nonneg _))
  have hcurr_low : lyapunovFun xr (PStar t) (x t) - Real.sqrt dP * euclidNorm (x t - xr) ≤
      lyapunovFun xr (PStar t + deltaP t) (x t) := by
    have hdP_t := le_trans (quadNorm_le_sqrt_opNorm_mul_euclidNorm (deltaP t) (x t - xr))
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_supDeltaPNorm hbdd_dP t))
        (euclidNorm_nonneg _))
    rw [lyapunovFun_apply, lyapunovFun_apply]
    linarith [sub_quadNorm_matrix_le (PStar t) (deltaP t) (x t - xr)]
  have hunpert := nnControl_unperturbed_step_le hlin (hx_mem t) (hx_step t)
    (hopt t) (hopt (t + 1)) (hcross t) (le_supLambdaMax hP hbdd_max t)
  have h4 := mul_le_mul_of_nonneg_left
    (euclidNorm_input_perturbation_le hlip (hx_mem t) hxr (le_supDeltaUNorm hbdd_du t))
    (add_nonneg (Real.sqrt_nonneg lMax) (Real.sqrt_nonneg dP))
  have h5 := mul_le_mul_of_nonneg_left
    (euclidNorm_ideal_step_sub_le hlin hθ (hx_mem t) (hopt t).isOneStepFeasible
      ⟨hpos_min, infLambdaMin_le hP t⟩ (le_supLambdaMax hP hbdd_max t)) (Real.sqrt_nonneg dP)
  rw [nnMinTheta_apply]
  linarith [mul_nonneg (Real.sqrt_nonneg lMax) hδ0,
    show (Real.sqrt lMax + Real.sqrt dP) *
        (μg * du * euclidNorm (x t - xr) + matrixOpNorm (sys.g xr) * du) =
      (Real.sqrt lMax + Real.sqrt dP) * μg * du * euclidNorm (x t - xr) +
        (Real.sqrt lMax + Real.sqrt dP) * matrixOpNorm (sys.g xr) * du by ring,
    show Real.sqrt dP * (δ + (Real.sqrt lMax / Real.sqrt lMin) * euclidNorm (x t - xr)) =
      Real.sqrt dP * δ +
        (Real.sqrt dP * Real.sqrt lMax / Real.sqrt lMin) * euclidNorm (x t - xr) by ring]

/-! ### Closed-Loop Stability and Ultimate Boundedness under NN Control -/

private theorem perturbed_lyapunov_sandwich {n : ℕ} [NeZero n]
    {xr x_t : Fin n → ℝ} {P_t dP_t : Matrix (Fin n) (Fin n) ℝ}
    {lamMinBar lamMaxBar deltaPBar : ℝ} (hP_t : P_t.PosDef)
    (hlam_min : lamMinBar ≤ lambdaMin hP_t) (hlam_max : lambdaMax hP_t ≤ lamMaxBar)
    (hdP : matrixOpNorm dP_t ≤ deltaPBar) :
    (Real.sqrt lamMinBar - Real.sqrt deltaPBar) * euclidNorm (x_t - xr) ≤
        lyapunovFun xr (P_t + dP_t) x_t ∧
      lyapunovFun xr (P_t + dP_t) x_t ≤
        (Real.sqrt lamMaxBar + Real.sqrt deltaPBar) * euclidNorm (x_t - xr) := by
  rw [lyapunovFun_apply]
  have hdP_norm := le_trans (quadNorm_le_sqrt_opNorm_mul_euclidNorm dP_t (x_t - xr))
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdP) (euclidNorm_nonneg _))
  have hP_low := le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlam_min)
    (euclidNorm_nonneg _)) (sqrt_lambdaMin_mul_euclidNorm_le_quadNorm hP_t (x_t - xr))
  have hP_high := le_trans (quadNorm_le_sqrt_lambdaMax_mul_euclidNorm hP_t (x_t - xr))
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlam_max) (euclidNorm_nonneg _))
  exact ⟨by linarith [sub_quadNorm_matrix_le P_t dP_t (x_t - xr)],
    by linarith [quadNorm_add_matrix_le P_t dP_t (x_t - xr)]⟩

private theorem nnControl_theta_pos {n p m : ℕ}
    {sys : AffineNonlinearSystem n p m} {𝒳 : Set (Fin n → ℝ)} {μf μg θ lamMinBar lamMaxBar : ℝ}
    {deltaU : ℕ → Fin p → ℝ} {deltaP : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hlip : HasLipschitzDynamics sys 𝒳 μf μg)
    (hθ : nnMinTheta lamMinBar lamMaxBar (supDeltaPNorm deltaP) μg (supDeltaUNorm deltaU) < θ) :
    0 < θ :=
  lt_of_le_of_lt (nnMinTheta_nonneg lamMinBar lamMaxBar (supDeltaPNorm deltaP)
    ((hasLipschitzDynamics_iff sys 𝒳 μf μg).mp hlip).2.1 (supDeltaUNorm_nonneg deltaU)) hθ

/-- Closed-loop stability and tracking-error boundedness under bounded NN approximation errors. -/
theorem nnControl_stability_and_convergence {n p m : ℕ} [NeZero n]
    {sys : AffineNonlinearSystem n p m} {𝒳 : Set (Fin n → ℝ)}
    {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin p) (Fin p) ℝ}
    {r : Fin m → ℝ} {xr : Fin n → ℝ} {ur : Fin p → ℝ} {δ μf μg θ : ℝ} {x : ℕ → Fin n → ℝ}
    {uStar deltaU : ℕ → Fin p → ℝ} {PStar deltaP : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 δ) (hlip : HasLipschitzDynamics sys 𝒳 μf μg)
    (hss : IsSteadyStateAdmissible sys 𝒳 r xr ur) (hx_mem : ∀ t : ℕ, x t ∈ 𝒳)
    (hx_step : ∀ t : ℕ, x (t + 1) = sys.step (x t) (uStar t + deltaU t))
    (hopt : ∀ t : ℕ, IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (x t)) (sys.inputMatrixAt (x t)) θ (x t) (uStar t) (PStar t))
    (hcross : ∀ t : ℕ, IsOneStepFeasible (sys.jacobianAt (x (t + 1)))
      (sys.inputMatrixAt (x (t + 1))) xr θ (x (t + 1)) (uStar (t + 1)) (PStar t))
    (hbdd_max : BddAbove (Set.range fun k : ℕ ↦ lambdaMax (hopt k).posDef))
    (hpos_min : 0 < infLambdaMin (fun k : ℕ ↦ (hopt k).posDef))
    (hbdd_du : BddAbove (Set.range fun t : ℕ ↦ euclidNorm (deltaU t)))
    (hbdd_dP : BddAbove (Set.range fun t : ℕ ↦ matrixOpNorm (deltaP t)))
    (hθ : nnMinTheta (infLambdaMin fun k : ℕ ↦ (hopt k).posDef)
      (supLambdaMax fun k : ℕ ↦ (hopt k).posDef) (supDeltaPNorm deltaP) μg
      (supDeltaUNorm deltaU) < θ) :
    (∀ t : ℕ, nnErrorThreshold (infLambdaMin fun k : ℕ ↦ (hopt k).posDef)
          (supLambdaMax fun k : ℕ ↦ (hopt k).posDef) δ (supDeltaPNorm deltaP) μg
          (matrixOpNorm (sys.g xr)) (supDeltaUNorm deltaU) θ < euclidNorm (x t - xr) →
      lyapunovFun xr (PStar (t + 1) + deltaP (t + 1)) (x (t + 1)) -
        lyapunovFun xr (PStar t + deltaP t) (x t) < 0) ∧
      (∃ M : ℝ, ∀ t : ℕ, euclidNorm (x t - xr) ≤ M) ∧
      (∃ ϑ : ℝ, 0 < ϑ ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t → euclidNorm (x t - xr) ≤ ϑ) := by
  have hθ_pos : 0 < θ := nnControl_theta_pos hlip hθ
  have hδ0 : 0 ≤ δ := ((hasLinearizationErrorBound_iff sys 𝒳 δ).mp hlin).1
  have hμg0 : 0 ≤ μg := ((hasLipschitzDynamics_iff sys 𝒳 μf μg).mp hlip).2.1
  have hxr : xr ∈ 𝒳 := ((isSteadyStateAdmissible_iff sys 𝒳 r xr ur).mp hss).1
  let hP : ∀ k : ℕ, (PStar k).PosDef := fun k ↦ (hopt k).posDef
  let lMin : ℝ := infLambdaMin hP; let lMax : ℝ := supLambdaMax hP
  let duBar : ℝ := supDeltaUNorm deltaU; let dPBar : ℝ := supDeltaPNorm deltaP
  have hdu0 : 0 ≤ duBar := supDeltaUNorm_nonneg deltaU
  refine ⟨fun t hgt ↦ ?_, ?_⟩
  · have hdv := nnControl_deltaV_step hlin hlip hss hθ_pos hx_mem hx_step hopt hcross
      hbdd_max hpos_min hbdd_du hbdd_dP t
    rw [nnErrorThreshold_apply, div_lt_iff₀ (by linarith)] at hgt; linarith
  · let V₀ : ℕ → ℝ := fun t ↦ lyapunovFun xr (PStar t) (x t)
    have hsMax : 0 < Real.sqrt lMax := Real.sqrt_pos.mpr (supLambdaMax_pos hP hbdd_max)
    have hsMin : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hpos_min
    let c₀ : ℝ := θ - Real.sqrt lMax * μg * duBar
    have hc₀ : 0 < c₀ := by
      rw [nnMinTheta_apply] at hθ
      have h2 : 0 ≤ Real.sqrt dPBar * Real.sqrt lMax / Real.sqrt lMin := by positivity
      linarith [Real.sqrt_nonneg dPBar, show 0 ≤ Real.sqrt dPBar * μg * duBar by positivity]
    let b₀ : ℝ := Real.sqrt lMax * δ + Real.sqrt lMax * matrixOpNorm (sys.g xr) * duBar
    have hb₀ : 0 ≤ b₀ := by have := matrixOpNorm_nonneg (sys.g xr); positivity
    let α : ℝ := min (1 / 2) (c₀ / Real.sqrt lMax)
    have hα0 : 0 < α := lt_min (by norm_num) (div_pos hc₀ hsMax)
    have hstep_V₀ : ∀ t : ℕ, V₀ (t + 1) - V₀ t ≤ b₀ - α * V₀ t := fun t ↦ by
      have hunpert := nnControl_unperturbed_step_le hlin (hx_mem t) (hx_step t)
        (hopt t) (hopt (t + 1)) (hcross t) (le_supLambdaMax hP hbdd_max t)
      have hdu_mul := mul_le_mul_of_nonneg_left
        (euclidNorm_input_perturbation_le hlip (hx_mem t) hxr (le_supDeltaUNorm hbdd_du t))
        (le_of_lt hsMax)
      have hV_up : V₀ t ≤ Real.sqrt lMax * euclidNorm (x t - xr) := by
        change lyapunovFun xr (PStar t) (x t) ≤ _; rw [lyapunovFun_apply]
        exact le_trans (quadNorm_le_sqrt_lambdaMax_mul_euclidNorm (hP t) (x t - xr))
          (mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (le_supLambdaMax hP hbdd_max t)) (euclidNorm_nonneg _))
      have hαV : α * V₀ t ≤ c₀ * euclidNorm (x t - xr) :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (lyapunovFun_nonneg xr _ (x t)))
          (le_trans (mul_le_mul_of_nonneg_left hV_up (le_of_lt (div_pos hc₀ hsMax)))
            (le_of_eq (by rw [← mul_assoc, div_mul_cancel₀ c₀ (ne_of_gt hsMax)])))
      change V₀ (t + 1) - V₀ t ≤ b₀ - α * V₀ t
      linarith [show Real.sqrt lMax *
          (μg * duBar * euclidNorm (x t - xr) + matrixOpNorm (sys.g xr) * duBar) =
        Real.sqrt lMax * μg * duBar * euclidNorm (x t - xr) +
          Real.sqrt lMax * matrixOpNorm (sys.g xr) * duBar by ring]
    have hV_low : ∀ t : ℕ, Real.sqrt lMin * euclidNorm (x t - xr) ≤ V₀ t := fun t ↦ by
      change _ ≤ lyapunovFun xr (PStar t) (x t); rw [lyapunovFun_apply]
      exact le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (infLambdaMin_le hP t))
        (euclidNorm_nonneg _)) (sqrt_lambdaMin_mul_euclidNorm_le_quadNorm (hP t) (x t - xr))
    obtain ⟨hbnd, hult⟩ := discrete_lyapunov_ultimate_bound (lyapunovFun_nonneg xr _ (x 0))
      hα0 (lt_of_le_of_lt (min_le_left _ _) (by norm_num)) hb₀ hstep_V₀
    obtain ⟨T, hT⟩ := hult 1 zero_lt_one
    exact ⟨⟨(V₀ 0 + b₀ / α) / Real.sqrt lMin,
        fun t ↦ (le_div_iff₀' hsMin).mpr (le_trans (hV_low t) (hbnd t))⟩,
      ⟨(b₀ / α + 1) / Real.sqrt lMin, div_pos (by positivity) hsMin, T,
        fun t ht ↦ (le_div_iff₀' hsMin).mpr (le_trans (hV_low t) (hT t ht))⟩⟩

/-- Closed-loop neural-network stability and ultimate convergence for constant $P^\ast(t) = P$. -/
theorem nnControl_stability_and_convergence_const_P {n p m : ℕ} [NeZero n]
    {sys : AffineNonlinearSystem n p m} {𝒳 : Set (Fin n → ℝ)}
    {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin p) (Fin p) ℝ}
    {r : Fin m → ℝ} {xr : Fin n → ℝ} {ur : Fin p → ℝ} {δ μf μg θ : ℝ} {x : ℕ → Fin n → ℝ}
    {uStar deltaU : ℕ → Fin p → ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {deltaP : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 δ) (hlip : HasLipschitzDynamics sys 𝒳 μf μg)
    (hss : IsSteadyStateAdmissible sys 𝒳 r xr ur) (hx_mem : ∀ t : ℕ, x t ∈ 𝒳)
    (hx_step : ∀ t : ℕ, x (t + 1) = sys.step (x t) (uStar t + deltaU t))
    (hopt : ∀ t : ℕ, IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (x t)) (sys.inputMatrixAt (x t)) θ (x t) (uStar t) P)
    (hbdd_du : BddAbove (Set.range fun t : ℕ ↦ euclidNorm (deltaU t)))
    (hbdd_dP : BddAbove (Set.range fun t : ℕ ↦ matrixOpNorm (deltaP t)))
    (hθ : nnMinTheta (lambdaMin (hopt 0).posDef) (lambdaMax (hopt 0).posDef)
      (supDeltaPNorm deltaP) μg (supDeltaUNorm deltaU) < θ) :
    (∃ M : ℝ, ∀ t : ℕ, euclidNorm (x t - xr) ≤ M) ∧
      (∃ ϑ : ℝ, 0 < ϑ ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t → euclidNorm (x t - xr) ≤ ϑ) := by
  have hP0 : P.PosDef := (hopt 0).posDef
  have hmin := infLambdaMin_const hP0; have hmax := supLambdaMax_const hP0
  exact (nnControl_stability_and_convergence hlin hlip hss hx_mem hx_step hopt
    (fun t ↦ (hopt (t + 1)).isOneStepFeasible)
    ⟨lambdaMax hP0, Set.forall_mem_range.mpr fun _ ↦ le_rfl⟩
    (hmin ▸ lambdaMin_pos hP0) hbdd_du hbdd_dP (by rwa [hmin, hmax])).2

/-- Quantitative ultimate tracking-error bound in terms of `nnErrorThreshold`. -/
theorem nnControl_ultimate_bound_explicit {n p m : ℕ} [NeZero n]
    {sys : AffineNonlinearSystem n p m} {𝒳 : Set (Fin n → ℝ)}
    {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin p) (Fin p) ℝ}
    {r : Fin m → ℝ} {xr : Fin n → ℝ} {ur : Fin p → ℝ} {δ μf μg θ : ℝ} {x : ℕ → Fin n → ℝ}
    {uStar deltaU : ℕ → Fin p → ℝ} {PStar deltaP : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 δ) (hlip : HasLipschitzDynamics sys 𝒳 μf μg)
    (hss : IsSteadyStateAdmissible sys 𝒳 r xr ur) (hx_mem : ∀ t : ℕ, x t ∈ 𝒳)
    (hx_step : ∀ t : ℕ, x (t + 1) = sys.step (x t) (uStar t + deltaU t))
    (hopt : ∀ t : ℕ, IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (x t)) (sys.inputMatrixAt (x t)) θ (x t) (uStar t) (PStar t))
    (hcross : ∀ t : ℕ, IsOneStepFeasible (sys.jacobianAt (x (t + 1)))
      (sys.inputMatrixAt (x (t + 1))) xr θ (x (t + 1)) (uStar (t + 1)) (PStar t))
    (hbdd_max : BddAbove (Set.range fun k : ℕ ↦ lambdaMax (hopt k).posDef))
    (hpos_min : 0 < infLambdaMin (fun k : ℕ ↦ (hopt k).posDef))
    (hbdd_du : BddAbove (Set.range fun t : ℕ ↦ euclidNorm (deltaU t)))
    (hbdd_dP : BddAbove (Set.range fun t : ℕ ↦ matrixOpNorm (deltaP t)))
    (hdP_lt : supDeltaPNorm deltaP < infLambdaMin (fun k : ℕ ↦ (hopt k).posDef))
    (hθ_low : nnMinTheta (infLambdaMin fun k : ℕ ↦ (hopt k).posDef)
      (supLambdaMax fun k : ℕ ↦ (hopt k).posDef) (supDeltaPNorm deltaP) μg
      (supDeltaUNorm deltaU) < θ)
    (hθ_high : θ - nnMinTheta (infLambdaMin fun k : ℕ ↦ (hopt k).posDef)
          (supLambdaMax fun k : ℕ ↦ (hopt k).posDef) (supDeltaPNorm deltaP) μg
          (supDeltaUNorm deltaU) <
        Real.sqrt (supLambdaMax fun k : ℕ ↦ (hopt k).posDef) + Real.sqrt (supDeltaPNorm deltaP))
    {ε : ℝ} (hε : 0 < ε) : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → euclidNorm (x t - xr) ≤
      ((Real.sqrt (supLambdaMax fun k : ℕ ↦ (hopt k).posDef) + Real.sqrt (supDeltaPNorm deltaP)) /
          (Real.sqrt (infLambdaMin fun k : ℕ ↦ (hopt k).posDef) -
            Real.sqrt (supDeltaPNorm deltaP))) *
        nnErrorThreshold (infLambdaMin fun k : ℕ ↦ (hopt k).posDef)
          (supLambdaMax fun k : ℕ ↦ (hopt k).posDef) δ (supDeltaPNorm deltaP) μg
          (matrixOpNorm (sys.g xr)) (supDeltaUNorm deltaU) θ + ε := by
  let hP : ∀ k : ℕ, (PStar k).PosDef := fun k ↦ (hopt k).posDef
  let lMin : ℝ := infLambdaMin hP; let lMax : ℝ := supLambdaMax hP
  let du : ℝ := supDeltaUNorm deltaU; let dP : ℝ := supDeltaPNorm deltaP
  have hδ0 : 0 ≤ δ := ((hasLinearizationErrorBound_iff sys 𝒳 δ).mp hlin).1
  have hdu0 : 0 ≤ du := supDeltaUNorm_nonneg deltaU
  have hθ_pos : 0 < θ := nnControl_theta_pos hlip hθ_low
  let Vhat : ℕ → ℝ := fun t ↦ lyapunovFun xr (PStar t + deltaP t) (x t)
  let γMin : ℝ := Real.sqrt lMin - Real.sqrt dP; let γMax : ℝ := Real.sqrt lMax + Real.sqrt dP
  have hγMin : 0 < γMin := by linarith [Real.sqrt_lt_sqrt (supDeltaPNorm_nonneg deltaP) hdP_lt]
  have hγMax : 0 < γMax := by
    linarith [Real.sqrt_pos.mpr (supLambdaMax_pos hP hbdd_max), Real.sqrt_nonneg dP]
  have hsand : ∀ t : ℕ,
      γMin * euclidNorm (x t - xr) ≤ Vhat t ∧ Vhat t ≤ γMax * euclidNorm (x t - xr) :=
    fun t ↦ perturbed_lyapunov_sandwich (hP t) (infLambdaMin_le hP t)
      (le_supLambdaMax hP hbdd_max t) (le_supDeltaPNorm hbdd_dP t)
  let b : ℝ := 3 * Real.sqrt lMax * δ + Real.sqrt dP * δ +
    (Real.sqrt lMax + Real.sqrt dP) * matrixOpNorm (sys.g xr) * du
  let c : ℝ := θ - nnMinTheta lMin lMax dP μg du; have hc : 0 < c := by linarith
  have hb : 0 ≤ b := by have := matrixOpNorm_nonneg (sys.g xr); positivity
  let α : ℝ := c / γMax; have hα0 : 0 < α := div_pos hc hγMax
  have hstep_Vhat : ∀ t : ℕ, Vhat (t + 1) - Vhat t ≤ b - α * Vhat t := fun t ↦ by
    have hdv := nnControl_deltaV_step hlin hlip hss hθ_pos hx_mem hx_step hopt hcross
      hbdd_max hpos_min hbdd_du hbdd_dP t
    have hαV : α * Vhat t ≤ c * euclidNorm (x t - xr) :=
      le_trans (mul_le_mul_of_nonneg_left (hsand t).2 (le_of_lt hα0))
        (le_of_eq (by rw [← mul_assoc, div_mul_cancel₀ c (ne_of_gt hγMax)]))
    change Vhat (t + 1) - Vhat t ≤ b - c * euclidNorm (x t - xr) at hdv; linarith
  obtain ⟨_, hult⟩ := discrete_lyapunov_ultimate_bound (lyapunovFun_nonneg xr _ (x 0)) hα0
    ((div_lt_one hγMax).mpr hθ_high) hb hstep_Vhat
  obtain ⟨T, hT⟩ := hult (γMin * ε) (mul_pos hγMin hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hrew : (b / α + γMin * ε) / γMin =
      (γMax / γMin) * nnErrorThreshold lMin lMax δ dP μg (matrixOpNorm (sys.g xr)) du θ + ε := by
    rw [nnErrorThreshold_apply]
    change (b / (c / γMax) + γMin * ε) / γMin = (γMax / γMin) * (b / c) + ε
    field_simp [ne_of_gt hγMin, ne_of_gt hγMax, ne_of_gt hc]
  rw [← hrew, le_div_iff₀ hγMin, mul_comm]; exact le_trans (hsand t).1 (hT t ht)

/-- Closed-loop stability and convergence under the feedforward `NeuralNetwork.ANN` controller. -/
theorem annControl_stability_and_convergence {n p m : ℕ} [NeZero n]
    {sys : AffineNonlinearSystem n p m} {𝒳 : Set (Fin n → ℝ)}
    {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin p) (Fin p) ℝ}
    {Φ : NeuralNetwork.ANN} {a : ℝ → ℝ} {hin : Φ.inDim = n + m} {hout : Φ.outDim = p + n * n}
    {r : Fin m → ℝ} {xr : Fin n → ℝ} {ur : Fin p → ℝ} {δ μf μg θ : ℝ}
    {x : ℕ → Fin n → ℝ} {uStar : ℕ → Fin p → ℝ} {PStar : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 δ) (hlip : HasLipschitzDynamics sys 𝒳 μf μg)
    (hss : IsSteadyStateAdmissible sys 𝒳 r xr ur) (hx_mem : ∀ t : ℕ, x t ∈ 𝒳)
    (hx_step : ∀ t : ℕ, x (t + 1) = annClosedLoopStep sys Φ a hin hout r (x t))
    (hopt : ∀ t : ℕ, IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (x t)) (sys.inputMatrixAt (x t)) θ (x t) (uStar t) (PStar t))
    (hcross : ∀ t : ℕ, IsOneStepFeasible (sys.jacobianAt (x (t + 1)))
      (sys.inputMatrixAt (x (t + 1))) xr θ (x (t + 1)) (uStar (t + 1)) (PStar t))
    (hbdd_max : BddAbove (Set.range fun k : ℕ ↦ lambdaMax (hopt k).posDef))
    (hpos_min : 0 < infLambdaMin (fun k : ℕ ↦ (hopt k).posDef))
    (hbdd_du : BddAbove (Set.range fun t : ℕ ↦
      euclidNorm (annControlInput Φ a hin hout (x t) r - uStar t)))
    (hbdd_dP : BddAbove (Set.range fun t : ℕ ↦
      matrixOpNorm (annLyapunovMatrix Φ a hin hout (x t) r - PStar t)))
    (hθ : nnMinTheta (infLambdaMin fun k : ℕ ↦ (hopt k).posDef)
      (supLambdaMax fun k : ℕ ↦ (hopt k).posDef)
      (supDeltaPNorm fun t : ℕ ↦ annLyapunovMatrix Φ a hin hout (x t) r - PStar t) μg
      (supDeltaUNorm fun t : ℕ ↦ annControlInput Φ a hin hout (x t) r - uStar t) < θ) :
    (∀ t : ℕ, nnErrorThreshold (infLambdaMin fun k : ℕ ↦ (hopt k).posDef)
          (supLambdaMax fun k : ℕ ↦ (hopt k).posDef)
          δ (supDeltaPNorm fun k : ℕ ↦ annLyapunovMatrix Φ a hin hout (x k) r - PStar k) μg
          (matrixOpNorm (sys.g xr))
          (supDeltaUNorm fun k : ℕ ↦ annControlInput Φ a hin hout (x k) r - uStar k) θ <
        euclidNorm (x t - xr) →
      lyapunovFun xr (annLyapunovMatrix Φ a hin hout (x (t + 1)) r) (x (t + 1)) -
        lyapunovFun xr (annLyapunovMatrix Φ a hin hout (x t) r) (x t) < 0) ∧
      (∃ M : ℝ, ∀ t : ℕ, euclidNorm (x t - xr) ≤ M) ∧
      (∃ ϑ : ℝ, 0 < ϑ ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t → euclidNorm (x t - xr) ≤ ϑ) := by
  have hx_step' : ∀ t : ℕ, x (t + 1) =
      sys.step (x t) (uStar t + (annControlInput Φ a hin hout (x t) r - uStar t)) := fun t ↦ by
    rw [add_sub_cancel, ← annClosedLoopStep_apply, hx_step t]
  obtain ⟨hdec, hbnd, hult⟩ := nnControl_stability_and_convergence hlin hlip hss hx_mem hx_step'
    hopt hcross hbdd_max hpos_min hbdd_du hbdd_dP hθ
  exact ⟨fun t hgt ↦ by have ht := hdec t hgt; rwa [add_sub_cancel, add_sub_cancel] at ht,
    hbnd, hult⟩

/-! ### Asymptotic Smallness and Ideal-NN Recovery of the Error Threshold -/

/-- Topological limit $\lim_{\theta \to \infty} \vartheta(\theta) = 0$ for `nnErrorThreshold`. -/
theorem tendsto_nnErrorThreshold_atTop
    (lamMinBar lamMaxBar δ deltaPBar μg gXrNorm deltaUBar : ℝ) :
    Tendsto (nnErrorThreshold lamMinBar lamMaxBar δ deltaPBar μg gXrNorm deltaUBar) atTop (𝓝 0) :=
  by
  rw [Metric.tendsto_atTop]; intro ε hε
  let num : ℝ := 3 * Real.sqrt lamMaxBar * δ + Real.sqrt deltaPBar * δ +
    (Real.sqrt lamMaxBar + Real.sqrt deltaPBar) * gXrNorm * deltaUBar
  let θ₀ : ℝ := nnMinTheta lamMinBar lamMaxBar deltaPBar μg deltaUBar
  refine ⟨θ₀ + |num| / ε + 1, fun θ hθ ↦ ?_⟩
  have hden : 0 < θ - θ₀ := by linarith [div_nonneg (abs_nonneg num) (le_of_lt hε)]
  rw [Real.dist_eq, sub_zero, nnErrorThreshold_apply]
  change |num / (θ - θ₀)| < ε; rw [abs_div, abs_of_pos hden, div_lt_iff₀ hden, mul_comm]
  linarith [mul_lt_mul_of_pos_right (show |num| / ε < θ - θ₀ by linarith) hε,
    div_mul_cancel₀ |num| (ne_of_gt hε)]

/-- Arbitrary smallness of `nnErrorThreshold` for sufficiently large $\theta$. -/
theorem nnErrorThreshold_tendsto_zero (lamMinBar lamMaxBar δ deltaPBar μg gXrNorm deltaUBar : ℝ)
    (hnum : 0 ≤ 3 * Real.sqrt lamMaxBar * δ + Real.sqrt deltaPBar * δ +
      (Real.sqrt lamMaxBar + Real.sqrt deltaPBar) * gXrNorm * deltaUBar) {ε : ℝ} (hε : 0 < ε) :
    ∃ Θ : ℝ, nnMinTheta lamMinBar lamMaxBar deltaPBar μg deltaUBar < Θ ∧ ∀ θ : ℝ, Θ ≤ θ →
      0 ≤ nnErrorThreshold lamMinBar lamMaxBar δ deltaPBar μg gXrNorm deltaUBar θ ∧
        nnErrorThreshold lamMinBar lamMaxBar δ deltaPBar μg gXrNorm deltaUBar θ < ε := by
  obtain ⟨Θ₁, hΘ₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_nnErrorThreshold_atTop lamMinBar lamMaxBar δ deltaPBar μg gXrNorm deltaUBar) ε hε
  let θ₀ : ℝ := nnMinTheta lamMinBar lamMaxBar deltaPBar μg deltaUBar
  refine ⟨max Θ₁ (θ₀ + 1), lt_of_lt_of_le (by linarith) (le_max_right _ _), fun θ hθ ↦ ?_⟩
  have hdist := hΘ₁ θ (le_trans (le_max_left _ _) hθ); rw [Real.dist_eq, sub_zero] at hdist
  rw [nnErrorThreshold_apply]
  exact ⟨div_nonneg hnum (by linarith [le_max_right Θ₁ (θ₀ + 1)]),
    lt_of_le_of_lt (le_abs_self _) hdist⟩

/-- Ideal-NN recovery $\vartheta = \sigma$ when $\bar{\Delta u} = 0$ and $\bar{\Delta P} = 0$. -/
theorem nnErrorThreshold_ideal (lamMinBar lamMaxBar δ μg gXrNorm θ : ℝ) :
    nnErrorThreshold lamMinBar lamMaxBar δ 0 μg gXrNorm 0 θ =
      oneStepErrorThreshold lamMaxBar δ θ := by
  rw [nnErrorThreshold_apply, nnMinTheta_zero, oneStepErrorThreshold_apply]; simp

end
end Papers.arxiv_2502_00248
