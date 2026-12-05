module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Liverani, Enrique Zuazua, "HYCO:
   Hybrid-Cooperative Learning for Data-Driven PDE Modeling", arXiv:2509.14123,
   https://arxiv.org/abs/2509.14123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2509_14123.Preliminaries

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Real
import Mathlib.Topology.Sequences

/-!
# Measure-Relaxed Shallow ReLU Networks and Weak-Star Total-Variation Strategy Balls

This module formalizes the finite-neuron shallow ReLU surrogate, its non-convex $\ell^1$-sparsity
regularized empirical loss, the convex Radon signed-measure relaxation over a compact neuron
parameter domain $K \subset \mathbb{R}^{d+1}$, the exact Dirac atomic embedding of finite shallow
networks, the weak-$*$ compact metrizable total-variation strategy ball $\mathcal{A}_R$, weak-$*$ to
strong-$L^2(\Omega)$ continuity of the relaxed predictor operator on bounded open domains, and
convexity and weak-$*$ lower semicontinuity of the relaxed synthetic loss introduced in Liverani
and Zuazua, *HYCO: Hybrid-Cooperative Learning for Data-Driven PDE Modeling* (`arXiv:2509.14123`).
All results in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_14123.neuronWeight`, `Papers.arxiv_2509_14123.neuronBias`,
  `Papers.arxiv_2509_14123.packNeuronParam`: coordinate projections and packing isomorphism
  between $\mathbb{R}^d \times \mathbb{R}$ and $\mathbb{R}^{d+1}$ with Euclidean norm identities.
- `Papers.arxiv_2509_14123.shallowReLUNetwork`,
  `Papers.arxiv_2509_14123.shallowSparsityRegLoss`,
  `Papers.arxiv_2509_14123.not_convexOn_shallowSparsityRegLoss`: $P$-neuron shallow ReLU
  predictor, its $\ell^1$-regularized empirical loss, and an explicit non-convexity proof valid for
  every regularization parameter $\lambda \in \mathbb{R}$.
- `Papers.arxiv_2509_14123.reluFeatureMap`,
  `Papers.arxiv_2509_14123.relaxedReLUPredictor`,
  `Papers.arxiv_2509_14123.relaxedReLUPredictorL2`: continuous neuron feature map on $K$,
  Jordan-decomposition integral predictor $\tilde{u}_\mu$ on `MeasureTheory.RadonSignedMeasure K`,
  duality identity on compact $K$, spatial Lipschitz continuity, and bounded linear operator into
  $L^2(\Omega)$ on bounded open sets $\Omega \subset \mathbb{R}^d$.
- `Papers.arxiv_2509_14123.atomicNeuronMeasure`,
  `Papers.arxiv_2509_14123.relaxedReLUPredictor_atomicNeuronMeasure`,
  `Papers.arxiv_2509_14123.norm_atomicNeuronMeasure_le`,
  `Papers.arxiv_2509_14123.norm_atomicNeuronMeasure_eq_of_injective`: weighted Dirac atomic
  measure representation of shallow ReLU networks and total-variation norm bounds and exactness on
  distinct neuron parameters.
- `Papers.arxiv_2509_14123.radonTVBall`, `Papers.arxiv_2509_14123.weakStarDualBall`,
  `Papers.arxiv_2509_14123.weakStarToRadon`, `Papers.arxiv_2509_14123.radonToWeakStar`,
  `Papers.arxiv_2509_14123.isCompact_weakStarDualBall`,
  `Papers.arxiv_2509_14123.metrizableSpace_weakStarDualBall`,
  `Papers.arxiv_2509_14123.continuousOn_relaxedReLUPredictorL2_weakStar`: total-variation closed
  ball $\mathcal{A}_R$, its weak-$*$ dual model in `WeakDual ℝ C(K, ℝ)` via the Riesz–Markov
  isometry, Banach–Alaoglu compactness, metrizability via separability of $C(K, \mathbb{R})$, and
  weak-$*$ to strong-$L^2(\Omega)$ continuity by dominated convergence.
- `Papers.arxiv_2509_14123.relaxedSyntheticLoss`,
  `Papers.arxiv_2509_14123.convexOn_relaxedSyntheticLoss`,
  `Papers.arxiv_2509_14123.relaxedSyntheticLoss_atomicNeuronMeasure_le`,
  `Papers.arxiv_2509_14123.relaxedSyntheticLoss_atomicNeuronMeasure_eq_of_injective`,
  `Papers.arxiv_2509_14123.lowerSemicontinuous_relaxedSyntheticLoss_weakStar`: convex relaxed
  synthetic loss $\mathcal{L}_{\mathrm{syn}}(\mu)$, atomic relaxation comparison, and weak-$*$
  lower semicontinuity.

## Source correspondence

Anchored to Section 8 of `HYCO_NEW.tex` (`arXiv:2509.14123`):

- Shallow $P$-neuron ReLU surrogate (Eq. (8.2)): `neuronWeight`,
  `neuronBias`, `packNeuronParam`, `shallowReLUNetwork`, `continuous_shallowReLUNetwork`.
- Non-convex $\ell^1$-regularized shallow empirical loss (Eq. (8.3)):
  `shallowSparsityRegLoss`, `shallowSparsityRegLoss_nonneg`,
  `not_convexOn_shallowSparsityRegLoss`.
- Measure-relaxed ReLU predictor and Dirac embedding (Eq. (8.4)): `reluFeatureMap`,
  `relaxedReLUPredictor`, `relaxedReLUPredictor_eq_toContinuousMapDual`,
  `continuous_relaxedReLUPredictor`, `relaxedReLUPredictorL2`, `atomicNeuronMeasure`,
  `relaxedReLUPredictor_atomicNeuronMeasure`, `norm_atomicNeuronMeasure_le`,
  `norm_atomicNeuronMeasure_eq_of_injective`.
- Admissible measure ball $\mathcal{A}_R$, weak-$*$ compactness/metrizability, weak-$*$ to
  strong-$L^2(\Omega)$ continuity, and convex relaxed synthetic loss (Eq. (8.5) and proof of
  Theorem 8.3): `radonTVBall`, `weakStarDualBall`, `weakStarToRadon`, `radonToWeakStar`,
  `isCompact_weakStarDualBall`, `metrizableSpace_weakStarDualBall`,
  `lowerSemicontinuous_norm_weakStarToRadon`, `continuousOn_relaxedReLUPredictorL2_weakStar`,
  `relaxedSyntheticLoss`, `convexOn_relaxedSyntheticLoss`,
  `lowerSemicontinuous_relaxedSyntheticLoss_weakStar`.
-/

public section

namespace Papers.arxiv_2509_14123

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

private theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert j t hjt ih =>
      simp_rw [Finset.sum_insert hjt]
      exact (hf j (Finset.mem_insert_self j t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Neuron Parameter Coordinates in $\mathbb{R}^{d+1}$ and Shallow ReLU Networks -/

section ShallowNetwork

/-- Extracts the input weight vector $a \in \mathbb{R}^d$ from a packed neuron parameter
$\theta = (a, b) \in \mathbb{R}^{d+1}$. -/
def neuronWeight {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ θ i.castSucc

theorem neuronWeight_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    neuronWeight θ = WithLp.toLp 2 fun i : Fin d ↦ θ i.castSucc := by rfl

@[simp, grind =]
theorem neuronWeight_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    neuronWeight θ i = θ i.castSucc := by rfl

/-- Extracts the scalar bias $b \in \mathbb{R}$ from a packed neuron parameter
$\theta = (a, b) \in \mathbb{R}^{d+1}$. -/
def neuronBias {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  θ (Fin.last d)

theorem neuronBias_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    neuronBias θ = θ (Fin.last d) := by rfl

/-- Packs an input weight vector $a \in \mathbb{R}^d$ and scalar bias $b \in \mathbb{R}$ into a
single neuron parameter vector $\theta = (a, b) \in \mathbb{R}^{d+1}$. -/
def packNeuronParam {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp a) b)

theorem packNeuronParam_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    packNeuronParam a b = WithLp.toLp 2 (Fin.snoc (WithLp.ofLp a) b) := by rfl

@[simp]
theorem packNeuronParam_apply_castSucc {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (i : Fin d) :
    packNeuronParam a b i.castSucc = a i :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) b a.ofLp i

@[simp]
theorem packNeuronParam_apply_last {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    packNeuronParam a b (Fin.last d) = b :=
  Fin.snoc_last (α := fun _ ↦ ℝ) b a.ofLp

@[simp]
theorem neuronWeight_packNeuronParam {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    neuronWeight (packNeuronParam a b) = a := by
  ext i
  simp

@[simp]
theorem neuronBias_packNeuronParam {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    neuronBias (packNeuronParam a b) = b := by
  rw [neuronBias_def, packNeuronParam_apply_last]

@[simp]
theorem packNeuronParam_neuronWeight_neuronBias {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    packNeuronParam (neuronWeight θ) (neuronBias θ) = θ := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [packNeuronParam_apply_last, neuronBias_def]
  · intro j
    rw [packNeuronParam_apply_castSucc, neuronWeight_apply]

/-- Pythagorean decomposition $\|\theta\|^2 = \|\mathrm{neuronWeight}(\theta)\|^2 +
\mathrm{neuronBias}(\theta)^2$ on $\mathbb{R}^{d+1}$. -/
theorem norm_sq_eq_norm_neuronWeight_sq_add_neuronBias_sq {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖θ‖ ^ 2 = ‖neuronWeight θ‖ ^ 2 + neuronBias θ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [neuronBias_def, Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm of a packed neuron parameter: $\|(a, b)\|^2 = \|a\|^2 + b^2$. -/
theorem norm_packNeuronParam_sq {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ‖packNeuronParam a b‖ ^ 2 = ‖a‖ ^ 2 + b ^ 2 := by
  rw [norm_sq_eq_norm_neuronWeight_sq_add_neuronBias_sq, neuronWeight_packNeuronParam,
    neuronBias_packNeuronParam]

/-- The extracted weight vector has Euclidean norm at most $\|\theta\|$. -/
theorem norm_neuronWeight_le {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖neuronWeight θ‖ ≤ ‖θ‖ := by
  have hsq : ‖neuronWeight θ‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [norm_sq_eq_norm_neuronWeight_sq_add_neuronBias_sq]
    linarith [sq_nonneg (neuronBias θ)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The extracted bias has absolute value at most $\|\theta\|$. -/
theorem abs_neuronBias_le {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    |neuronBias θ| ≤ ‖θ‖ := by
  have hsq : |neuronBias θ| ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [sq_abs, norm_sq_eq_norm_neuronWeight_sq_add_neuronBias_sq]
    linarith [sq_nonneg ‖neuronWeight θ‖]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate projection `neuronWeight` is continuous from $\mathbb{R}^{d+1}$ to $\mathbb{R}^d$. -/
theorem continuous_neuronWeight {d : ℕ} :
    Continuous (neuronWeight (d := d)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)

/-- Coordinate projection `neuronBias` is continuous from $\mathbb{R}^{d+1}$ to $\mathbb{R}$. -/
theorem continuous_neuronBias {d : ℕ} :
    Continuous (neuronBias (d := d)) :=
  PiLp.continuous_apply 2 _ (Fin.last d)

/-- Packing `(a, b) ↦ packNeuronParam a b` is continuous on $\mathbb{R}^d \times \mathbb{R}$. -/
theorem continuous_packNeuronParam {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ packNeuronParam p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.lastCases ?_ ?_ i
  · change Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Fin.snoc (α := fun _ ↦ ℝ) p.1.ofLp p.2 (Fin.last d))
    simp_rw [Fin.snoc_last]
    exact continuous_snd
  · intro j
    change Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Fin.snoc (α := fun _ ↦ ℝ) p.1.ofLp p.2 j.castSucc)
    simp_rw [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply 2 _ j).comp continuous_fst

/-- Shallow $P$-neuron ReLU surrogate $u_{\mathrm{syn}}(x) = \sum_{j=1}^P w_j \sigma(\langle a_j,
x\rangle + b_j)$ on $\mathbb{R}^d$. -/
def shallowReLUNetwork {d P : ℕ} (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin P, w j * reluActivation (⟪a j, x⟫ + b j)

theorem shallowReLUNetwork_def {d P : ℕ} (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    shallowReLUNetwork w a b x = ∑ j : Fin P, w j * reluActivation (⟪a j, x⟫ + b j) := by rfl

@[simp, grind =]
theorem shallowReLUNetwork_apply {d P : ℕ} (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    shallowReLUNetwork w a b x = ∑ j : Fin P, w j * reluActivation (⟪a j, x⟫ + b j) := by rfl

/-- Every shallow $P$-neuron ReLU network defines a continuous function on $\mathbb{R}^d$. -/
theorem continuous_shallowReLUNetwork {d P : ℕ} (w : Fin P → ℝ)
    (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ) :
    Continuous (shallowReLUNetwork w a b) :=
  continuous_sum_finset _ fun _ _ ↦
    continuous_const.mul
      (continuous_reluActivation.comp ((continuous_const.inner continuous_id).add continuous_const))

/-- Sparsity-regularized empirical loss
$\lambda \sum_{j=1}^P |w_j| + \frac{1}{M} \sum_{i=1}^M \|u_{\mathrm{syn}}(x_i) - u^\star_i\|^2$
associated with a shallow $P$-neuron ReLU network. -/
def shallowSparsityRegLoss {d P M : ℕ} (lam : ℝ) (xObs : Fin M → EuclideanSpace ℝ (Fin d))
    (uStar : Fin M → ℝ) (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) : ℝ :=
  lam * (∑ j : Fin P, |w j|) +
    (M : ℝ)⁻¹ * ∑ i : Fin M, ‖shallowReLUNetwork w a b (xObs i) - uStar i‖ ^ 2

theorem shallowSparsityRegLoss_def {d P M : ℕ} (lam : ℝ) (xObs : Fin M → EuclideanSpace ℝ (Fin d))
    (uStar : Fin M → ℝ) (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) :
    shallowSparsityRegLoss lam xObs uStar w a b =
      lam * (∑ j : Fin P, |w j|) +
        (M : ℝ)⁻¹ * ∑ i : Fin M, ‖shallowReLUNetwork w a b (xObs i) - uStar i‖ ^ 2 := by rfl

@[simp, grind =]
theorem shallowSparsityRegLoss_apply {d P M : ℕ} (lam : ℝ)
    (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStar : Fin M → ℝ) (w : Fin P → ℝ)
    (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ) :
    shallowSparsityRegLoss lam xObs uStar w a b =
      lam * (∑ j : Fin P, |w j|) +
        (M : ℝ)⁻¹ * ∑ i : Fin M, ‖shallowReLUNetwork w a b (xObs i) - uStar i‖ ^ 2 := by rfl

/-- When observations come from a field $u^\star : \mathbb{R}^d \to \mathbb{R}$, the empirical
term of `shallowSparsityRegLoss` coincides with `dataDiscrepancyError`. -/
theorem shallowSparsityRegLoss_eq_add_dataDiscrepancyError {d P M : ℕ} (lam : ℝ)
    (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStarFn : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ) :
    shallowSparsityRegLoss lam xObs (fun i ↦ uStarFn (xObs i)) w a b =
      lam * (∑ j : Fin P, |w j|) + dataDiscrepancyError xObs (shallowReLUNetwork w a b) uStarFn :=
  by rfl

/-- For any nonnegative regularization weight $\lambda \ge 0$, `shallowSparsityRegLoss` is
nonnegative. -/
theorem shallowSparsityRegLoss_nonneg {d P M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStar : Fin M → ℝ) (w : Fin P → ℝ)
    (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ) :
    0 ≤ shallowSparsityRegLoss lam xObs uStar w a b :=
  add_nonneg
    (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- The joint parameter-to-loss functional of a shallow ReLU network is non-convex: for every
$\lambda \in \mathbb{R}$ with $d = P = M = 1$, $x_0 = e_0$, and $u^\star_0 = 2$, the parameter
tuples $(w, a, b) = (2, 1, 0)$ and $(1, 2, 0)$ interpolate the datum with losses $2\lambda$ and
$\lambda$, whereas their midpoint $(3/2, 3/2, 0)$ incurs loss $\frac{3}{2}\lambda + \frac{1}{16} >
\frac{3}{2}\lambda$. -/
theorem not_convexOn_shallowSparsityRegLoss (lam : ℝ) :
    ¬ ConvexOn ℝ Set.univ
      (fun p : (Fin 1 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → ℝ) ↦
        shallowSparsityRegLoss lam (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (1 : ℝ))
          (fun _ : Fin 1 ↦ (2 : ℝ)) p.1 p.2.1 p.2.2) := by
  intro hconv
  let xObs : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  let uStar : Fin 1 → ℝ := fun _ ↦ (2 : ℝ)
  let p₁ : (Fin 1 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → ℝ) :=
    (fun _ ↦ (2 : ℝ), fun _ ↦ EuclideanSpace.single 0 (1 : ℝ), fun _ ↦ (0 : ℝ))
  let p₂ : (Fin 1 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → ℝ) :=
    (fun _ ↦ (1 : ℝ), fun _ ↦ EuclideanSpace.single 0 (2 : ℝ), fun _ ↦ (0 : ℝ))
  have hineq := hconv.2 (mem_univ p₁) (mem_univ p₂) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hinner_single (c : ℝ) :
      ⟪(EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 1)),
        (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))⟫ = c := by
    simp [EuclideanSpace.inner_single_left]
  have hmid_vec :
      (1 / 2 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) +
        (1 / 2 : ℝ) • (EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 1)) =
        EuclideanSpace.single 0 (3 / 2 : ℝ) := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp
    norm_num
  have hval₁ : shallowSparsityRegLoss lam xObs uStar p₁.1 p₁.2.1 p₁.2.2 = 2 * lam := by
    simp [shallowSparsityRegLoss, shallowReLUNetwork, xObs, uStar, p₁]
    ring
  have hval₂ : shallowSparsityRegLoss lam xObs uStar p₂.1 p₂.2.1 p₂.2.2 = lam := by
    simp [shallowSparsityRegLoss, shallowReLUNetwork, xObs, uStar, p₂, hinner_single]
  have hval_mid :
      shallowSparsityRegLoss lam xObs uStar ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1
          ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2.1
          ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2.2 =
        (3 / 2 : ℝ) * lam + 1 / 16 := by
    simp only [shallowSparsityRegLoss_apply, shallowReLUNetwork_apply, Fintype.sum_unique, xObs,
      uStar, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, p₁, p₂, hmid_vec, hinner_single, reluActivation_apply, Real.norm_eq_abs, sq_abs]
    norm_num
    ring
  change shallowSparsityRegLoss lam xObs uStar ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1
      ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2.1
      ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2.2 ≤
    (1 / 2 : ℝ) * shallowSparsityRegLoss lam xObs uStar p₁.1 p₁.2.1 p₁.2.2 +
      (1 / 2 : ℝ) * shallowSparsityRegLoss lam xObs uStar p₂.1 p₂.2.1 p₂.2.2 at hineq
  rw [hval_mid, hval₁, hval₂] at hineq
  linarith

end ShallowNetwork

/-! ### 2. Measure-Relaxed ReLU Predictor and Atomic Dirac Embedding -/

section MeasureRelaxation

/-- Continuous ReLU feature map $\theta = (a, b) \mapsto \sigma(\langle a, x\rangle + b)$ on a
parameter subset $K \subset \mathbb{R}^{d+1}$ for fixed spatial evaluation point
$x \in \mathbb{R}^d$. -/
def reluFeatureMap {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (x : EuclideanSpace ℝ (Fin d)) : C(K, ℝ) where
  toFun θ := reluActivation
    (⟪neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1))), x⟫ +
      neuronBias (θ : EuclideanSpace ℝ (Fin (d + 1))))
  continuous_toFun :=
    continuous_reluActivation.comp
      (((continuous_neuronWeight.comp continuous_subtype_val).inner continuous_const).add
        (continuous_neuronBias.comp continuous_subtype_val))

theorem reluFeatureMap_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (x : EuclideanSpace ℝ (Fin d)) :
    reluFeatureMap K x =
      ⟨fun θ : K ↦ reluActivation
          (⟪neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1))), x⟫ +
            neuronBias (θ : EuclideanSpace ℝ (Fin (d + 1)))),
        continuous_reluActivation.comp
          (((continuous_neuronWeight.comp continuous_subtype_val).inner continuous_const).add
            (continuous_neuronBias.comp continuous_subtype_val))⟩ := by rfl

@[simp, grind =]
theorem reluFeatureMap_apply {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (x : EuclideanSpace ℝ (Fin d)) (θ : K) :
    reluFeatureMap K x θ =
      reluActivation
        (⟪neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1))), x⟫ +
          neuronBias (θ : EuclideanSpace ℝ (Fin (d + 1)))) := by rfl

theorem reluFeatureMap_packNeuronParam {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (x a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (h : packNeuronParam a b ∈ K) :
    reluFeatureMap K x ⟨packNeuronParam a b, h⟩ = reluActivation (⟪a, x⟫ + b) := by
  simp

/-- Pointwise linear growth bound $|\sigma(\langle a, x\rangle + b)| \le \|\theta\| (\|x\| + 1)$
for every parameter $\theta \in K$ and input $x \in \mathbb{R}^d$. -/
theorem abs_reluFeatureMap_apply_le {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (x : EuclideanSpace ℝ (Fin d)) (θ : K) :
    |reluFeatureMap K x θ| ≤ ‖(θ : EuclideanSpace ℝ (Fin (d + 1)))‖ * (‖x‖ + 1) := by
  have h0 : reluActivation (0 : ℝ) = 0 := by simp
  have hlip := lipschitzWith_one_reluActivation.dist_le_mul
    (⟪neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1))), x⟫ +
      neuronBias (θ : EuclideanSpace ℝ (Fin (d + 1)))) 0
  rw [NNReal.coe_one, one_mul, h0, Real.dist_0_eq_abs, Real.dist_0_eq_abs] at hlip
  calc |reluFeatureMap K x θ|
      ≤ |⟪neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1))), x⟫ +
          neuronBias (θ : EuclideanSpace ℝ (Fin (d + 1)))| := hlip
    _ ≤ |⟪neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1))), x⟫| +
          |neuronBias (θ : EuclideanSpace ℝ (Fin (d + 1)))| := abs_add_le _ _
    _ ≤ ‖neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1)))‖ * ‖x‖ +
          ‖(θ : EuclideanSpace ℝ (Fin (d + 1)))‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_neuronBias_le _)
    _ ≤ ‖(θ : EuclideanSpace ℝ (Fin (d + 1)))‖ * ‖x‖ +
          ‖(θ : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
        linarith [mul_le_mul_of_nonneg_right
          (norm_neuronWeight_le (θ : EuclideanSpace ℝ (Fin (d + 1)))) (norm_nonneg x)]
    _ = ‖(θ : EuclideanSpace ℝ (Fin (d + 1)))‖ * (‖x‖ + 1) := by ring

/-- Pointwise spatial increment bound $|\sigma(\langle a, x\rangle + b) -
\sigma(\langle a, y\rangle + b)| \le \|\theta\| \|x - y\|$. -/
theorem abs_reluFeatureMap_sub_le {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (x y : EuclideanSpace ℝ (Fin d)) (θ : K) :
    |reluFeatureMap K x θ - reluFeatureMap K y θ| ≤
      ‖(θ : EuclideanSpace ℝ (Fin (d + 1)))‖ * ‖x - y‖ := by
  have hlip := lipschitzWith_one_reluActivation.dist_le_mul
    (⟪neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1))), x⟫ +
      neuronBias (θ : EuclideanSpace ℝ (Fin (d + 1))))
    (⟪neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1))), y⟫ +
      neuronBias (θ : EuclideanSpace ℝ (Fin (d + 1))))
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
  have hsub :
      (⟪neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1))), x⟫ +
          neuronBias (θ : EuclideanSpace ℝ (Fin (d + 1)))) -
        (⟪neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1))), y⟫ +
          neuronBias (θ : EuclideanSpace ℝ (Fin (d + 1)))) =
        ⟪neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1))), x - y⟫ := by
    rw [inner_sub_right]
    ring
  calc |reluFeatureMap K x θ - reluFeatureMap K y θ|
      ≤ |⟪neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1))), x - y⟫| := by
        simpa [hsub] using hlip
    _ ≤ ‖neuronWeight (θ : EuclideanSpace ℝ (Fin (d + 1)))‖ * ‖x - y‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖(θ : EuclideanSpace ℝ (Fin (d + 1)))‖ * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (norm_neuronWeight_le _) (norm_nonneg _)

/-- On a compact neuron parameter set $K \subset \mathbb{R}^{d+1}$, the supremum norm of
`reluFeatureMap K x` grows at most linearly in $\|x\|$. -/
theorem exists_norm_reluFeatureMap_le {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖reluFeatureMap K x‖ ≤ B * (‖x‖ + 1) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨B, hBpos, hB⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨B, hBpos.le, fun x ↦ ?_⟩
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro θ
  rw [Real.norm_eq_abs]
  exact (abs_reluFeatureMap_apply_le K x θ).trans
    (mul_le_mul_of_nonneg_right (hB θ.1 θ.2) (by positivity))

/-- On a compact neuron parameter set $K \subset \mathbb{R}^{d+1}$, the map
$x \mapsto \mathrm{reluFeatureMap}(K, x) \in C(K, \mathbb{R})$ is globally Lipschitz. -/
theorem exists_lipschitzWith_reluFeatureMap {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] :
    ∃ L : NNReal, LipschitzWith L (reluFeatureMap K) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨B, hBpos, hB⟩ := hK.isBounded.exists_pos_norm_le
  let Bnn : ℝ≥0 := ⟨B, hBpos.le⟩
  refine ⟨Bnn, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  change dist (reluFeatureMap K x) (reluFeatureMap K y) ≤ B * dist x y
  rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
  intro θ
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  exact (abs_reluFeatureMap_sub_le K x y θ).trans
    (mul_le_mul_of_nonneg_right (hB θ.1 θ.2) (norm_nonneg _))

/-- Measure-relaxed ReLU predictor
$\tilde{u}_\mu(x) := \int_K \sigma(\langle a, x\rangle + b)\,d\mu^+(a,b) -
\int_K \sigma(\langle a, x\rangle + b)\,d\mu^-(a,b)$ defined via Jordan decomposition on
`MeasureTheory.RadonSignedMeasure K`. -/
def relaxedReLUPredictor {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (μ : MeasureTheory.RadonSignedMeasure K) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ θ : K, reluFeatureMap K x θ ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
    ∫ θ : K, reluFeatureMap K x θ ∂μ.toSignedMeasure.toJordanDecomposition.negPart

theorem relaxedReLUPredictor_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (μ : MeasureTheory.RadonSignedMeasure K) (x : EuclideanSpace ℝ (Fin d)) :
    relaxedReLUPredictor K μ x =
      ∫ θ : K, reluFeatureMap K x θ ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ θ : K, reluFeatureMap K x θ ∂μ.toSignedMeasure.toJordanDecomposition.negPart := by rfl

/-- When $K \subset \mathbb{R}^{d+1}$ is compact, `relaxedReLUPredictor K μ x` coincides with the
continuous dual pairing `μ.toContinuousMapDual (reluFeatureMap K x)`. -/
theorem relaxedReLUPredictor_eq_toContinuousMapDual {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K]
    (μ : MeasureTheory.RadonSignedMeasure K) (x : EuclideanSpace ℝ (Fin d)) :
    relaxedReLUPredictor K μ x = μ.toContinuousMapDual (reluFeatureMap K x) := by
  rw [relaxedReLUPredictor_def, RadonSignedMeasure.toContinuousMapDual_apply]

@[simp]
theorem relaxedReLUPredictor_zero {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (x : EuclideanSpace ℝ (Fin d)) :
    relaxedReLUPredictor K 0 x = 0 := by
  rw [relaxedReLUPredictor_def, RadonSignedMeasure.toSignedMeasure_zero,
    SignedMeasure.toJordanDecomposition_zero]
  simp

@[simp]
theorem relaxedReLUPredictor_dirac {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (θ : K) (x : EuclideanSpace ℝ (Fin d)) :
    relaxedReLUPredictor K (RadonSignedMeasure.dirac θ) x = reluFeatureMap K x θ := by
  have hjd : (Measure.dirac θ).toSignedMeasure.toJordanDecomposition =
      ⟨Measure.dirac θ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  rw [relaxedReLUPredictor_def, RadonSignedMeasure.dirac_def, RadonSignedMeasure.ofMeasure_def,
    RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hjd]
  simp [integral_dirac]

theorem relaxedReLUPredictor_add {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsCompact K) (μ ν : MeasureTheory.RadonSignedMeasure K)
    (x : EuclideanSpace ℝ (Fin d)) :
    relaxedReLUPredictor K (μ + ν) x =
      relaxedReLUPredictor K μ x + relaxedReLUPredictor K ν x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  simp [relaxedReLUPredictor_eq_toContinuousMapDual, map_add]

theorem relaxedReLUPredictor_sub {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsCompact K) (μ ν : MeasureTheory.RadonSignedMeasure K)
    (x : EuclideanSpace ℝ (Fin d)) :
    relaxedReLUPredictor K (μ - ν) x =
      relaxedReLUPredictor K μ x - relaxedReLUPredictor K ν x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  simp [relaxedReLUPredictor_eq_toContinuousMapDual, map_sub]

theorem relaxedReLUPredictor_neg {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsCompact K) (μ : MeasureTheory.RadonSignedMeasure K)
    (x : EuclideanSpace ℝ (Fin d)) :
    relaxedReLUPredictor K (-μ) x = -relaxedReLUPredictor K μ x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  simp [relaxedReLUPredictor_eq_toContinuousMapDual, map_neg]

theorem relaxedReLUPredictor_smul {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsCompact K) (c : ℝ) (μ : MeasureTheory.RadonSignedMeasure K)
    (x : EuclideanSpace ℝ (Fin d)) :
    relaxedReLUPredictor K (c • μ) x = c * relaxedReLUPredictor K μ x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  simp [relaxedReLUPredictor_eq_toContinuousMapDual, map_smul]

theorem relaxedReLUPredictor_sum {d : ℕ} {ι : Type*} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsCompact K) (s : Finset ι) (μ : ι → MeasureTheory.RadonSignedMeasure K)
    (x : EuclideanSpace ℝ (Fin d)) :
    relaxedReLUPredictor K (∑ i ∈ s, μ i) x = ∑ i ∈ s, relaxedReLUPredictor K (μ i) x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  simp [relaxedReLUPredictor_eq_toContinuousMapDual, map_sum]

/-- Pointwise dual-norm bound
$|\tilde{u}_\mu(x)| \le \|\mu\|_{TV} \|\mathrm{reluFeatureMap}(K, x)\|$ on compact $K$. -/
theorem abs_relaxedReLUPredictor_le {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] (μ : MeasureTheory.RadonSignedMeasure K) (x : EuclideanSpace ℝ (Fin d)) :
    |relaxedReLUPredictor K μ x| ≤ ‖μ‖ * ‖reluFeatureMap K x‖ := by
  rw [relaxedReLUPredictor_eq_toContinuousMapDual, ← Real.norm_eq_abs]
  exact ((μ.toContinuousMapDual).le_opNorm (reluFeatureMap K x)).trans_eq
    (by rw [LinearIsometry.norm_map])

/-- Uniform linear-growth bound in $(x, \mu)$ on compact $K$: there exists $B \ge 0$ such that
$|\tilde{u}_\mu(x)| \le B (\|x\| + 1) \|\mu\|_{TV}$ for all $\mu$ and $x$. -/
theorem exists_abs_relaxedReLUPredictor_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (μ : MeasureTheory.RadonSignedMeasure K) (x : EuclideanSpace ℝ (Fin d)),
      |relaxedReLUPredictor K μ x| ≤ B * (‖x‖ + 1) * ‖μ‖ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨B, hB0, hB⟩ := exists_norm_reluFeatureMap_le K
  refine ⟨B, hB0, fun μ x ↦ ?_⟩
  calc |relaxedReLUPredictor K μ x|
      ≤ ‖μ‖ * ‖reluFeatureMap K x‖ := abs_relaxedReLUPredictor_le K μ x
    _ ≤ ‖μ‖ * (B * (‖x‖ + 1)) := mul_le_mul_of_nonneg_left (hB x) (norm_nonneg μ)
    _ = B * (‖x‖ + 1) * ‖μ‖ := by ring

/-- For compact $K \subset \mathbb{R}^{d+1}$ and any $\mu \in \mathcal{M}(K)$, the spatial
prediction $x \mapsto \tilde{u}_\mu(x)$ is globally Lipschitz. -/
theorem exists_lipschitzWith_relaxedReLUPredictor {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    ∃ L : NNReal, LipschitzWith L (relaxedReLUPredictor K μ) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨L, hL⟩ := exists_lipschitzWith_reluFeatureMap K
  have heq : relaxedReLUPredictor K μ = fun x ↦ μ.toContinuousMapDual (reluFeatureMap K x) :=
    funext (relaxedReLUPredictor_eq_toContinuousMapDual K μ)
  rw [heq]
  exact ⟨_, (μ.toContinuousMapDual : StrongDual ℝ C(K, ℝ)).lipschitzWith.comp hL⟩

/-- For compact $K \subset \mathbb{R}^{d+1}$ and any $\mu \in \mathcal{M}(K)$, the relaxed ReLU
predictor $x \mapsto \tilde{u}_\mu(x)$ is continuous on $\mathbb{R}^d$. -/
theorem continuous_relaxedReLUPredictor {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsCompact K) (μ : MeasureTheory.RadonSignedMeasure K) :
    Continuous (relaxedReLUPredictor K μ) :=
  let ⟨_, hL⟩ := exists_lipschitzWith_relaxedReLUPredictor hK μ
  hL.continuous

private theorem memLp_relaxedReLUPredictor_restrict {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    MemLp (relaxedReLUPredictor K μ) 2
      (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  obtain ⟨B, hB0, hB⟩ := exists_abs_relaxedReLUPredictor_le hK
  obtain ⟨RΩ, _, hRΩ⟩ := hΩ_bdd.exists_pos_norm_le
  refine MemLp.of_bound (continuous_relaxedReLUPredictor hK μ).aestronglyMeasurable
    (B * (RΩ + 1) * ‖μ‖) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  exact (hB μ x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith [hRΩ x hx]) hB0) (norm_nonneg μ))

private def relaxedReLUPredictorL2LinearMap {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (hK : IsCompact K) :
    MeasureTheory.RadonSignedMeasure K →ₗ[ℝ]
      MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun μ := (memLp_relaxedReLUPredictor_restrict Ω hΩ_bdd hK μ).toLp (relaxedReLUPredictor K μ)
  map_add' μ₁ μ₂ := by
    ext1
    filter_upwards [(memLp_relaxedReLUPredictor_restrict Ω hΩ_bdd hK (μ₁ + μ₂)).coeFn_toLp,
      Lp.coeFn_add
        ((memLp_relaxedReLUPredictor_restrict Ω hΩ_bdd hK μ₁).toLp (relaxedReLUPredictor K μ₁))
        ((memLp_relaxedReLUPredictor_restrict Ω hΩ_bdd hK μ₂).toLp (relaxedReLUPredictor K μ₂)),
      (memLp_relaxedReLUPredictor_restrict Ω hΩ_bdd hK μ₁).coeFn_toLp,
      (memLp_relaxedReLUPredictor_restrict Ω hΩ_bdd hK μ₂).coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, relaxedReLUPredictor_add hK]
  map_smul' c μ := by
    ext1
    filter_upwards [(memLp_relaxedReLUPredictor_restrict Ω hΩ_bdd hK (c • μ)).coeFn_toLp,
      Lp.coeFn_smul c
        ((memLp_relaxedReLUPredictor_restrict Ω hΩ_bdd hK μ).toLp (relaxedReLUPredictor K μ)),
      (memLp_relaxedReLUPredictor_restrict Ω hΩ_bdd hK μ).coeFn_toLp] with x h₁ h₂ h₃
    simp only [RingHom.id_apply]
    rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃, relaxedReLUPredictor_smul hK]

private theorem exists_norm_relaxedReLUPredictorL2LinearMap_le {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ μ : MeasureTheory.RadonSignedMeasure K,
      ‖relaxedReLUPredictorL2LinearMap Ω hΩ_bdd K hK μ‖ ≤ C * ‖μ‖ := by
  let ν := MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hΩ_bdd.measure_lt_top⟩
  obtain ⟨B, hB0, hB⟩ := exists_abs_relaxedReLUPredictor_le hK
  obtain ⟨RΩ, hRΩpos, hRΩ⟩ := hΩ_bdd.exists_pos_norm_le
  let C₀ : ℝ := B * (RΩ + 1)
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀ * Real.sqrt (ν.real Set.univ), fun μ ↦ ?_⟩
  let g := relaxedReLUPredictorL2LinearMap Ω hΩ_bdd K hK μ
  have hcoe : (g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[ν] relaxedReLUPredictor K μ :=
    (memLp_relaxedReLUPredictor_restrict Ω hΩ_bdd hK μ).coeFn_toLp
  have hsq : ‖g‖ ^ 2 ≤ (C₀ * Real.sqrt (ν.real Set.univ) * ‖μ‖) ^ 2 := by
    have hnorm_sq : ‖g‖ ^ 2 = ∫ x, ‖relaxedReLUPredictor K μ x‖ ^ 2 ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hcoe.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, real_inner_self_eq_norm_sq]
    have hae_bd : ∀ᵐ x ∂ν, ‖relaxedReLUPredictor K μ x‖ ^ 2 ≤ (C₀ * ‖μ‖) ^ 2 := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hpt : |relaxedReLUPredictor K μ x| ≤ C₀ * ‖μ‖ :=
        (hB μ x).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [hRΩ x hx]) hB0) (norm_nonneg μ))
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
    have hint_f : Integrable (fun x ↦ ‖relaxedReLUPredictor K μ x‖ ^ 2) ν :=
      ((L2.integrable_inner (𝕜 := ℝ) g g).congr
        (hcoe.mono fun x hx ↦ by dsimp only; rw [hx, real_inner_self_eq_norm_sq]))
    rw [hnorm_sq]
    calc ∫ x, ‖relaxedReLUPredictor K μ x‖ ^ 2 ∂ν
        ≤ ∫ _x, (C₀ * ‖μ‖) ^ 2 ∂ν := integral_mono_ae hint_f (integrable_const _) hae_bd
      _ = ν.real Set.univ * (C₀ * ‖μ‖) ^ 2 := by rw [integral_const, smul_eq_mul]
      _ = (C₀ * Real.sqrt (ν.real Set.univ) * ‖μ‖) ^ 2 := by
        conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg]
        ring
  exact (sq_le_sq₀ (norm_nonneg g) (by positivity)).mp hsq

/-- Bounded linear operator $\mu \mapsto \tilde{u}_\mu|_{L^2(\Omega)}$ from
`MeasureTheory.RadonSignedMeasure K` into $L^2(\Omega)$ on any bounded open domain
$\Omega \subset \mathbb{R}^d$ and compact parameter set $K \subset \mathbb{R}^{d+1}$. -/
def relaxedReLUPredictorL2 {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (hK : IsCompact K) :
    MeasureTheory.RadonSignedMeasure K →L[ℝ]
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (relaxedReLUPredictorL2LinearMap Ω hΩ_bdd K hK).mkContinuous
    (exists_norm_relaxedReLUPredictorL2LinearMap_le Ω hΩ_bdd K hK).choose
    (exists_norm_relaxedReLUPredictorL2LinearMap_le Ω hΩ_bdd K hK).choose_spec

/-- Almost-everywhere evaluation identity for `relaxedReLUPredictorL2` on $\Omega$. -/
theorem relaxedReLUPredictorL2_ae_eq {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (hK : IsCompact K)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    (relaxedReLUPredictorL2 Ω hΩ_bdd K hK μ : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      relaxedReLUPredictor K μ := by
  rw [relaxedReLUPredictorL2, LinearMap.mkContinuous_apply, relaxedReLUPredictorL2LinearMap]
  exact (memLp_relaxedReLUPredictor_restrict Ω hΩ_bdd hK μ).coeFn_toLp

/-- Squared $L^2(\Omega)$ norm identity for `relaxedReLUPredictorL2`. -/
theorem norm_relaxedReLUPredictorL2_sq_eq_integral {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (hK : IsCompact K)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    ‖relaxedReLUPredictorL2 Ω hΩ_bdd K hK μ‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖relaxedReLUPredictor K μ x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ((relaxedReLUPredictorL2_ae_eq Ω hΩ_bdd K hK μ).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, real_inner_self_eq_norm_sq]

/-- Atomic signed Radon measure $\mu = \sum_{j=1}^P w_j \delta_{(a_j, b_j)}$ embedding a shallow
$P$-neuron ReLU network whose neuron parameters $(a_j, b_j)$ lie in $K$. -/
def atomicNeuronMeasure {d P : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (hmem : ∀ j : Fin P, packNeuronParam (a j) (b j) ∈ K) :
    MeasureTheory.RadonSignedMeasure K :=
  ∑ j : Fin P, w j • MeasureTheory.RadonSignedMeasure.dirac ⟨packNeuronParam (a j) (b j), hmem j⟩

theorem atomicNeuronMeasure_def {d P : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (hmem : ∀ j : Fin P, packNeuronParam (a j) (b j) ∈ K) :
    atomicNeuronMeasure K w a b hmem =
      ∑ j : Fin P,
        w j • MeasureTheory.RadonSignedMeasure.dirac ⟨packNeuronParam (a j) (b j), hmem j⟩ := by rfl

private theorem integrable_variation_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (z : α) (f : α → ℝ) :
    (RadonSignedMeasure.dirac z).toSignedMeasure.Integrable f := by
  have hjd : (Measure.dirac z).toSignedMeasure.toJordanDecomposition =
      ⟨Measure.dirac z, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  change Integrable f (RadonSignedMeasure.dirac z).toSignedMeasure.variation
  rw [← SignedMeasure.totalVariation_eq_variation, RadonSignedMeasure.dirac_def,
    RadonSignedMeasure.ofMeasure_def, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure,
    SignedMeasure.totalVariation, hjd, add_zero]
  exact integrable_dirac (by simp)

private theorem integrable_variation_finset_sum_smul_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (w : ι → ℝ) (z : ι → α) (f : α → ℝ) :
    let μ := (∑ j ∈ s, w j • RadonSignedMeasure.dirac (z j)).toSignedMeasure
    μ.Integrable f ∧
      (∫ x, f x ∂μ.toJordanDecomposition.posPart - ∫ x, f x ∂μ.toJordanDecomposition.negPart) =
        ∑ j ∈ s, w j * f (z j) := by
  classical
  dsimp only
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨?_, ?_⟩
      · change Integrable f (0 : SignedMeasure α).variation
        simp
      · simp [SignedMeasure.toJordanDecomposition_zero]
  | @insert j s hjs ih =>
      rcases ih with ⟨hInt_s, hVal_s⟩
      let μ₁ := w j • RadonSignedMeasure.dirac (z j)
      let μ₂ := ∑ i ∈ s, w i • RadonSignedMeasure.dirac (z i)
      have hInt_d : (RadonSignedMeasure.dirac (z j)).toSignedMeasure.Integrable f :=
        integrable_variation_dirac (z j) f
      have hInt₁ : μ₁.toSignedMeasure.Integrable f := by
        change Integrable f (w j • (RadonSignedMeasure.dirac (z j)).toSignedMeasure).variation
        rw [VectorMeasure.variation_smul]
        exact hInt_d.smul_measure ENNReal.coe_ne_top
      have hInt₁₂ : (μ₁ + μ₂).toSignedMeasure.Integrable f :=
        Integrable.mono_measure (hInt₁.add_measure hInt_s) VectorMeasure.variation_add_le
      refine ⟨by simpa [Finset.sum_insert hjs, μ₁, μ₂] using hInt₁₂, ?_⟩
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
      change ∫ x, f x ∂(μ₁ + μ₂).toSignedMeasure.toJordanDecomposition.posPart -
          ∫ x, f x ∂(μ₁ + μ₂).toSignedMeasure.toJordanDecomposition.negPart =
        w j * f (z j) + ∑ i ∈ s, w i * f (z i)
      rw [← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hInt₁₂,
        RadonSignedMeasure.toSignedMeasure_add,
        VectorMeasure.integral_add_vectorMeasure hInt₁ hInt_s]
      have h₁ : ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ₁.toSignedMeasure] = w j * f (z j) := by
        rw [RadonSignedMeasure.toSignedMeasure_smul,
          VectorMeasure.integral_smul_vectorMeasure_mul,
          VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hInt_d]
        have hjd : (Measure.dirac (z j)).toSignedMeasure.toJordanDecomposition =
            ⟨Measure.dirac (z j), 0, Measure.MutuallySingular.zero_right⟩ :=
          SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
        rw [RadonSignedMeasure.dirac_def, RadonSignedMeasure.ofMeasure_def,
          RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hjd]
        simp [integral_dirac]
      rw [h₁, VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hInt_s, hVal_s]

/-- Evaluating `relaxedReLUPredictor` on the atomic signed measure `atomicNeuronMeasure` reproduces
`shallowReLUNetwork` identically at every input $x \in \mathbb{R}^d$. -/
@[simp]
theorem relaxedReLUPredictor_atomicNeuronMeasure {d P : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (w : Fin P → ℝ)
    (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (hmem : ∀ j : Fin P, packNeuronParam (a j) (b j) ∈ K) (x : EuclideanSpace ℝ (Fin d)) :
    relaxedReLUPredictor K (atomicNeuronMeasure K w a b hmem) x =
      shallowReLUNetwork w a b x := by
  have h := (integrable_variation_finset_sum_smul_dirac Finset.univ w
    (fun j ↦ (⟨packNeuronParam (a j) (b j), hmem j⟩ : K))
    (reluFeatureMap K x)).2
  rw [relaxedReLUPredictor_def, atomicNeuronMeasure_def, h, shallowReLUNetwork_def]
  simp

/-- The total-variation norm of `atomicNeuronMeasure` is bounded above by the $\ell^1$ norm of the
output weights $\sum_{j=1}^P |w_j|$. -/
theorem norm_atomicNeuronMeasure_le {d P : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (hmem : ∀ j : Fin P, packNeuronParam (a j) (b j) ∈ K) :
    ‖atomicNeuronMeasure K w a b hmem‖ ≤ ∑ j : Fin P, |w j| := by
  calc ‖atomicNeuronMeasure K w a b hmem‖
      ≤ ∑ j : Fin P,
          ‖w j • RadonSignedMeasure.dirac (⟨packNeuronParam (a j) (b j), hmem j⟩ : K)‖ :=
        norm_sum_le _ _
    _ = ∑ j : Fin P, |w j| := by simp [norm_smul]

private theorem finset_sum_radon_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (u : ι → RadonSignedMeasure α) (A : Set α) :
    (∑ j ∈ s, u j) A = ∑ j ∈ s, u j A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs,
      RadonSignedMeasure.add_apply, ih]

/-- When the packed neuron parameters $j \mapsto (a_j, b_j)$ are pairwise distinct, the
total-variation norm of `atomicNeuronMeasure` equals $\sum_{j=1}^P |w_j|$ exactly. -/
theorem norm_atomicNeuronMeasure_eq_of_injective {d P : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (w : Fin P → ℝ)
    (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (hmem : ∀ j : Fin P, packNeuronParam (a j) (b j) ∈ K)
    (hinj : Function.Injective (fun j : Fin P ↦ packNeuronParam (a j) (b j))) :
    ‖atomicNeuronMeasure K w a b hmem‖ = ∑ j : Fin P, |w j| := by
  refine le_antisymm (norm_atomicNeuronMeasure_le K w a b hmem) ?_
  let μ := atomicNeuronMeasure K w a b hmem
  let z : Fin P → K := fun j ↦ ⟨packNeuronParam (a j) (b j), hmem j⟩
  have hz_inj : Function.Injective z := fun i j hij ↦ hinj (congrArg Subtype.val hij)
  have hsingle_val (i : Fin P) : μ {z i} = w i := by
    change (∑ j : Fin P, w j • RadonSignedMeasure.dirac (z j)) {z i} = w i
    rw [finset_sum_radon_apply]
    have hterm (j : Fin P) :
        (w j • RadonSignedMeasure.dirac (z j)) {z i} = if j = i then w i else 0 := by
      rw [RadonSignedMeasure.smul_apply,
        RadonSignedMeasure.dirac_apply (z j) (measurableSet_singleton (z i))]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : z j ≠ z i := fun h ↦ hji (hz_inj h)
        simp [hji, hne]
    simp [hterm]
  have habs_le (i : Fin P) : |w i| ≤ μ.toSignedMeasure.totalVariation.real {z i} := by
    have h1 : μ {z i} ≤ |μ| {z i} :=
      RadonSignedMeasure.le_iff.mp (le_abs_self μ) {z i} (measurableSet_singleton (z i))
    have h2 : (-μ) {z i} ≤ |μ| {z i} :=
      RadonSignedMeasure.le_iff.mp (neg_le_abs μ) {z i} (measurableSet_singleton (z i))
    rw [RadonSignedMeasure.neg_apply] at h2
    have h3 : |μ {z i}| ≤ |μ| {z i} := abs_le.mpr ⟨by linarith, h1⟩
    rwa [hsingle_val i, RadonSignedMeasure.abs_eq_totalVariation μ,
      RadonSignedMeasure.ofMeasure_apply (measurableSet_singleton (z i))] at h3
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin P)))
      (fun i : Fin P ↦ ({z i} : Set K)) := fun i _ j _ hij ↦
    Set.disjoint_singleton.mpr fun h ↦ hij (hz_inj h)
  calc ∑ i : Fin P, |w i|
      ≤ ∑ i : Fin P, μ.toSignedMeasure.totalVariation.real {z i} :=
        Finset.sum_le_sum fun i _ ↦ habs_le i
    _ = μ.toSignedMeasure.totalVariation.real (⋃ i ∈ (Finset.univ : Finset (Fin P)), {z i}) :=
        (measureReal_biUnion_finset hdisj fun i _ ↦ measurableSet_singleton (z i)).symm
    _ ≤ μ.toSignedMeasure.totalVariation.real Set.univ :=
        measureReal_mono (subset_univ _)
    _ = ‖μ‖ := by rfl

end MeasureRelaxation

/-! ### 3. Total-Variation Strategy Ball $\mathcal{A}_R$, Weak-$*$ Topology, and Relaxed Loss -/

section WeakStarAndRelaxedLoss

/-- Admissible total-variation ball $\mathcal{A}_R := \{\mu \in \mathcal{M}(K) : \|\mu\|_{TV} \le
R\}$ in `MeasureTheory.RadonSignedMeasure K`. -/
def radonTVBall {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (R : ℝ) :
    Set (MeasureTheory.RadonSignedMeasure K) :=
  Metric.closedBall 0 R

theorem radonTVBall_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (R : ℝ) :
    radonTVBall K R = Metric.closedBall 0 R := by rfl

@[simp, grind =]
theorem mem_radonTVBall_iff {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (R : ℝ)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    μ ∈ radonTVBall K R ↔ ‖μ‖ ≤ R :=
  mem_closedBall_zero_iff

theorem nonempty_radonTVBall {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) {R : ℝ}
    (hR : 0 ≤ R) :
    (radonTVBall K R).Nonempty :=
  ⟨0, by simp [hR]⟩

theorem convex_radonTVBall {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (R : ℝ) :
    Convex ℝ (radonTVBall K R) :=
  convex_closedBall 0 R

theorem isClosed_radonTVBall {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (R : ℝ) :
    IsClosed (radonTVBall K R) :=
  Metric.isClosed_closedBall

/-- Weak-$*$ model of the admissible strategy ball $\mathcal{A}_R$ in `WeakDual ℝ C(K, ℝ)` for a
compact parameter set $K \subset \mathbb{R}^{d+1}$. -/
def weakStarDualBall {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K]
    (R : ℝ) : Set (WeakDual ℝ C(K, ℝ)) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) R

theorem weakStarDualBall_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K]
    (R : ℝ) :
    weakStarDualBall K R =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) R := by rfl

@[simp, grind =]
theorem mem_weakStarDualBall_iff {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] (R : ℝ) (φ : WeakDual ℝ C(K, ℝ)) :
    φ ∈ weakStarDualBall K R ↔ ‖WeakDual.toStrongDual φ‖ ≤ R := by
  rw [weakStarDualBall_def, mem_preimage, mem_closedBall_zero_iff]

/-- Linear isomorphism from `WeakDual ℝ C(K, ℝ)` onto `MeasureTheory.RadonSignedMeasure K` induced
by `MeasureTheory.signedRieszMarkovEquiv`. -/
def weakStarToRadon {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] :
    WeakDual ℝ C(K, ℝ) →ₗ[ℝ] MeasureTheory.RadonSignedMeasure K :=
  (MeasureTheory.signedRieszMarkovEquiv (K := K)).toLinearMap.comp
    WeakDual.toStrongDual.toLinearMap

theorem weakStarToRadon_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] :
    weakStarToRadon K =
      (MeasureTheory.signedRieszMarkovEquiv (K := K)).toLinearMap.comp
        WeakDual.toStrongDual.toLinearMap := by rfl

/-- Inverse linear isomorphism from `MeasureTheory.RadonSignedMeasure K` onto
`WeakDual ℝ C(K, ℝ)`. -/
def radonToWeakStar {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] :
    MeasureTheory.RadonSignedMeasure K →ₗ[ℝ] WeakDual ℝ C(K, ℝ) :=
  WeakDual.toStrongDual.symm.toLinearMap.comp
    (MeasureTheory.signedRieszMarkovEquiv (K := K)).symm.toLinearMap

theorem radonToWeakStar_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] :
    radonToWeakStar K =
      WeakDual.toStrongDual.symm.toLinearMap.comp
        (MeasureTheory.signedRieszMarkovEquiv (K := K)).symm.toLinearMap := by rfl

@[simp]
theorem weakStarToRadon_radonToWeakStar {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] (μ : MeasureTheory.RadonSignedMeasure K) :
    weakStarToRadon K (radonToWeakStar K μ) = μ := by
  simp [weakStarToRadon_def, radonToWeakStar_def]

@[simp]
theorem radonToWeakStar_weakStarToRadon {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] (φ : WeakDual ℝ C(K, ℝ)) :
    radonToWeakStar K (weakStarToRadon K φ) = φ := by
  simp [weakStarToRadon_def, radonToWeakStar_def]

@[simp]
theorem radonToWeakStar_apply_apply {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] (μ : MeasureTheory.RadonSignedMeasure K) (f : C(K, ℝ)) :
    radonToWeakStar K μ f = μ.toContinuousMapDual f := by
  change WeakDual.toStrongDual.symm (signedRieszMarkovEquiv.symm μ) f = μ.toContinuousMapDual f
  rw [← WeakDual.toStrongDual_apply, LinearEquiv.apply_symm_apply,
    signedRieszMarkovEquiv_symm_apply]

theorem bijective_weakStarToRadon {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] :
    Function.Bijective (weakStarToRadon K) :=
  ⟨fun _ _ h ↦ by simpa using congrArg (radonToWeakStar K) h,
    fun μ ↦ ⟨radonToWeakStar K μ, weakStarToRadon_radonToWeakStar K μ⟩⟩

theorem bijective_radonToWeakStar {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] :
    Function.Bijective (radonToWeakStar K) :=
  ⟨fun _ _ h ↦ by simpa using congrArg (weakStarToRadon K) h,
    fun φ ↦ ⟨weakStarToRadon K φ, radonToWeakStar_weakStarToRadon K φ⟩⟩

@[simp]
theorem norm_weakStarToRadon {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K]
    (φ : WeakDual ℝ C(K, ℝ)) :
    ‖weakStarToRadon K φ‖ = ‖WeakDual.toStrongDual φ‖ :=
  (MeasureTheory.signedRieszMarkovEquiv (K := K)).norm_map (WeakDual.toStrongDual φ)

@[simp]
theorem norm_toStrongDual_radonToWeakStar {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] (μ : MeasureTheory.RadonSignedMeasure K) :
    ‖WeakDual.toStrongDual (radonToWeakStar K μ)‖ = ‖μ‖ := by
  have h := norm_weakStarToRadon K (radonToWeakStar K μ)
  rw [weakStarToRadon_radonToWeakStar] at h
  exact h.symm

theorem mem_weakStarDualBall_iff_weakStarToRadon {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] (R : ℝ)
    (φ : WeakDual ℝ C(K, ℝ)) :
    φ ∈ weakStarDualBall K R ↔ weakStarToRadon K φ ∈ radonTVBall K R := by
  rw [mem_weakStarDualBall_iff, mem_radonTVBall_iff, norm_weakStarToRadon]

theorem mem_radonTVBall_iff_radonToWeakStar {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] (R : ℝ)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    μ ∈ radonTVBall K R ↔ radonToWeakStar K μ ∈ weakStarDualBall K R := by
  rw [mem_radonTVBall_iff, mem_weakStarDualBall_iff, norm_toStrongDual_radonToWeakStar]

/-- `weakStarToRadon K` maps `weakStarDualBall K R` bijectively onto `radonTVBall K R`. -/
theorem image_weakStarToRadon_weakStarDualBall {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] (R : ℝ) :
    weakStarToRadon K '' weakStarDualBall K R = radonTVBall K R := by
  ext μ
  refine ⟨?_, fun hμ ↦ ⟨radonToWeakStar K μ,
    (mem_radonTVBall_iff_radonToWeakStar K R μ).mp hμ, weakStarToRadon_radonToWeakStar K μ⟩⟩
  rintro ⟨φ, hφ, rfl⟩
  exact (mem_weakStarDualBall_iff_weakStarToRadon K R φ).mp hφ

/-- `radonToWeakStar K` maps `radonTVBall K R` bijectively onto `weakStarDualBall K R`. -/
theorem image_radonToWeakStar_radonTVBall {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] (R : ℝ) :
    radonToWeakStar K '' radonTVBall K R = weakStarDualBall K R := by
  ext φ
  refine ⟨?_, fun hφ ↦ ⟨weakStarToRadon K φ,
    (mem_weakStarDualBall_iff_weakStarToRadon K R φ).mp hφ, radonToWeakStar_weakStarToRadon K φ⟩⟩
  rintro ⟨μ, hμ, rfl⟩
  exact (mem_radonTVBall_iff_radonToWeakStar K R μ).mp hμ

@[simp]
theorem relaxedReLUPredictor_weakStarToRadon {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] (φ : WeakDual ℝ C(K, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    relaxedReLUPredictor K (weakStarToRadon K φ) x = φ (reluFeatureMap K x) := by
  rw [relaxedReLUPredictor_eq_toContinuousMapDual, ← signedRieszMarkovEquiv_symm_apply]
  change signedRieszMarkovEquiv.symm (signedRieszMarkovEquiv (WeakDual.toStrongDual φ))
      (reluFeatureMap K x) = φ (reluFeatureMap K x)
  rw [LinearIsometryEquiv.symm_apply_apply, WeakDual.toStrongDual_apply]

/-- For $R \ge 0$, `weakStarDualBall K R` is nonempty. -/
theorem nonempty_weakStarDualBall {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] {R : ℝ} (hR : 0 ≤ R) :
    (weakStarDualBall K R).Nonempty :=
  ⟨0, by simp [hR]⟩

/-- `weakStarDualBall K R` is convex in `WeakDual ℝ C(K, ℝ)`. -/
theorem convex_weakStarDualBall {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K]
    (R : ℝ) :
    Convex ℝ (weakStarDualBall K R) :=
  (convex_closedBall (0 : StrongDual ℝ C(K, ℝ)) R).linear_preimage
    WeakDual.toStrongDual.toLinearMap

/-- By the Banach–Alaoglu theorem, `weakStarDualBall K R` is weak-$*$ compact. -/
theorem isCompact_weakStarDualBall {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] (R : ℝ) :
    IsCompact (weakStarDualBall K R) :=
  WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(K, ℝ)) R

/-- Since $K \subset \mathbb{R}^{d+1}$ is a compact metric space, $C(K, \mathbb{R})$ is separable
and `weakStarDualBall K R` is metrizable in the weak-$*$ subspace topology. -/
theorem metrizableSpace_weakStarDualBall {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    [CompactSpace K] (R : ℝ) :
    TopologicalSpace.MetrizableSpace (weakStarDualBall K R) := by
  have : CompactSpace (weakStarDualBall K R) :=
    isCompact_iff_compactSpace.mp (isCompact_weakStarDualBall K R)
  let seq := TopologicalSpace.denseSeq C(K, ℝ)
  have hdense : DenseRange seq := TopologicalSpace.denseRange_denseSeq C(K, ℝ)
  let f : weakStarDualBall K R → (ℕ → ℝ) := fun φ n ↦ φ.1 (seq n)
  have hf_cont : Continuous f :=
    continuous_pi fun n ↦ (WeakDual.eval_continuous (seq n)).comp continuous_subtype_val
  have hf_inj : Function.Injective f := by
    intro φ₁ φ₂ h
    refine Subtype.ext (DFunLike.ext _ _ fun x ↦ ?_)
    have hfun : ∀ y ∈ Set.range seq,
        (WeakDual.toStrongDual φ₁.1) y = (WeakDual.toStrongDual φ₂.1) y := by
      rintro y ⟨n, rfl⟩
      exact congrFun h n
    exact congrFun ((WeakDual.toStrongDual φ₁.1).continuous.ext_on hdense
      (WeakDual.toStrongDual φ₂.1).continuous hfun) x
  exact (hf_cont.isClosedEmbedding hf_inj).isEmbedding.metrizableSpace

/-- Pointwise weak-$*$ continuity of $\varphi \mapsto \tilde{u}_{\mu(\varphi)}(x)$ at every
$x \in \mathbb{R}^d$. -/
theorem continuous_relaxedReLUPredictor_weakStar {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun φ : WeakDual ℝ C(K, ℝ) ↦ relaxedReLUPredictor K (weakStarToRadon K φ) x) := by
  simpa only [relaxedReLUPredictor_weakStarToRadon] using
    WeakDual.eval_continuous (reluFeatureMap K x)

/-- The total-variation norm $\varphi \mapsto \|\mathrm{weakStarToRadon}(K, \varphi)\|_{TV}$ is
weak-$*$ lower semicontinuous on `WeakDual ℝ C(K, ℝ)`. -/
theorem lowerSemicontinuous_norm_weakStarToRadon {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] :
    LowerSemicontinuous (fun φ : WeakDual ℝ C(K, ℝ) ↦ ‖weakStarToRadon K φ‖) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  have heq : (fun φ : WeakDual ℝ C(K, ℝ) ↦ ‖weakStarToRadon K φ‖) ⁻¹' Iic r =
      weakStarDualBall K r := by
    ext φ
    simp [mem_weakStarDualBall_iff]
  rw [heq]
  exact (isCompact_weakStarDualBall K r).isClosed

/-- Weak-$*$ to strong-$L^2(\Omega)$ continuity on bounded strategy balls: on
`weakStarDualBall K R`, the map $\varphi \mapsto \tilde{u}_{\mu(\varphi)}|_{L^2(\Omega)}$ is
continuous from the weak-$*$ topology into the norm topology of $L^2(\Omega)$ for every bounded
open domain $\Omega \subset \mathbb{R}^d$. -/
theorem continuousOn_relaxedReLUPredictorL2_weakStar {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] (R : ℝ) :
    ContinuousOn
      (fun φ : WeakDual ℝ C(K, ℝ) ↦
        relaxedReLUPredictorL2 Ω hΩ_bdd K (isCompact_iff_compactSpace.mpr inferInstance)
          (weakStarToRadon K φ))
      (weakStarDualBall K R) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let ν := MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hΩ_bdd.measure_lt_top⟩
  let S := weakStarDualBall K R
  have : TopologicalSpace.MetrizableSpace S := metrizableSpace_weakStarDualBall K R
  let F : WeakDual ℝ C(K, ℝ) → MeasureTheory.Lp ℝ 2 ν :=
    fun φ ↦ relaxedReLUPredictorL2 Ω hΩ_bdd K hK (weakStarToRadon K φ)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u φ₀ hu
  have hu_val : Tendsto (fun n ↦ (u n : WeakDual ℝ C(K, ℝ))) atTop
      (𝓝 (φ₀ : WeakDual ℝ C(K, ℝ))) :=
    continuous_subtype_val.tendsto φ₀ |>.comp hu
  obtain ⟨B, hB0, hB⟩ := exists_abs_relaxedReLUPredictor_le hK
  obtain ⟨RΩ, _, hRΩ⟩ := hΩ_bdd.exists_pos_norm_le
  let Mbd : ℝ := B * (RΩ + 1) * (2 * max R 0)
  have hnorm_sq (n : ℕ) :
      ‖F (u n) - F φ₀‖ ^ 2 =
        ∫ x,
          ‖relaxedReLUPredictor K (weakStarToRadon K ((u n : WeakDual ℝ C(K, ℝ)) - φ₀)) x‖ ^ 2
          ∂ν := by
    have hlin : F (u n) - F φ₀ =
        relaxedReLUPredictorL2 Ω hΩ_bdd K hK
          (weakStarToRadon K ((u n : WeakDual ℝ C(K, ℝ)) - φ₀)) := by
      simp [F, map_sub]
    rw [hlin, norm_relaxedReLUPredictorL2_sq_eq_integral]
  have hconv_sq : Tendsto (fun n ↦ ‖F (u n) - F φ₀‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    have hzero : (0 : ℝ) = ∫ _x : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂ν := by simp
    rw [hzero]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ Mbd ^ 2)
      (fun n ↦ ((continuous_relaxedReLUPredictor hK _).norm.pow 2).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hR_le (ψ : S) : ‖weakStarToRadon K (ψ : WeakDual ℝ C(K, ℝ))‖ ≤ max R 0 := by
        rw [norm_weakStarToRadon]
        exact ((mem_weakStarDualBall_iff K R ψ.1).mp ψ.2).trans (le_max_left R 0)
      have hμ_le : ‖weakStarToRadon K ((u n : WeakDual ℝ C(K, ℝ)) - φ₀)‖ ≤ 2 * max R 0 := by
        rw [map_sub]
        calc ‖weakStarToRadon K (u n) - weakStarToRadon K φ₀‖
            ≤ ‖weakStarToRadon K (u n)‖ + ‖weakStarToRadon K φ₀‖ := norm_sub_le _ _
          _ ≤ max R 0 + max R 0 := add_le_add (hR_le (u n)) (hR_le φ₀)
          _ = 2 * max R 0 := by ring
      have hpt :
          |relaxedReLUPredictor K (weakStarToRadon K ((u n : WeakDual ℝ C(K, ℝ)) - φ₀)) x| ≤
            Mbd :=
        (hB _ x).trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hRΩ x hx]) hB0)
          hμ_le (norm_nonneg _) (by positivity))
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
    · refine ae_of_all _ fun x ↦ ?_
      have hpt_tendsto :
          Tendsto (fun n ↦
              relaxedReLUPredictor K (weakStarToRadon K ((u n : WeakDual ℝ C(K, ℝ)) - φ₀)) x)
            atTop (𝓝 0) := by
        simp_rw [relaxedReLUPredictor_weakStarToRadon, ← WeakDual.toStrongDual_apply, map_sub,
          sub_apply, WeakDual.toStrongDual_apply]
        rw [← sub_self ((φ₀ : WeakDual ℝ C(K, ℝ)) (reluFeatureMap K x))]
        exact (((WeakDual.eval_continuous (reluFeatureMap K x)).tendsto
          (φ₀ : WeakDual ℝ C(K, ℝ))).comp hu_val).sub_const
          ((φ₀ : WeakDual ℝ C(K, ℝ)) (reluFeatureMap K x))
      simpa using (hpt_tendsto.norm.pow 2)
  have hconv_norm : Tendsto (fun n ↦ ‖F (u n) - F φ₀‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hconv_sq
    simpa [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hconv_norm

/-- Measure-relaxed synthetic loss functional
$\mathcal{L}_{\mathrm{syn}}(\mu) := \lambda \|\mu\|_{TV} +
\frac{1}{M} \sum_{i=1}^M \|\tilde{u}_\mu(x_i) - u^\star_i\|^2$ on
`MeasureTheory.RadonSignedMeasure K`. -/
def relaxedSyntheticLoss {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (lam : ℝ) (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStar : Fin M → ℝ)
    (μ : MeasureTheory.RadonSignedMeasure K) : ℝ :=
  lam * ‖μ‖ + (M : ℝ)⁻¹ * ∑ i : Fin M, ‖relaxedReLUPredictor K μ (xObs i) - uStar i‖ ^ 2

theorem relaxedSyntheticLoss_def {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (lam : ℝ) (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStar : Fin M → ℝ)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedSyntheticLoss K lam xObs uStar μ =
      lam * ‖μ‖ +
        (M : ℝ)⁻¹ * ∑ i : Fin M, ‖relaxedReLUPredictor K μ (xObs i) - uStar i‖ ^ 2 := by rfl

@[simp, grind =]
theorem relaxedSyntheticLoss_apply {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (lam : ℝ) (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStar : Fin M → ℝ)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedSyntheticLoss K lam xObs uStar μ =
      lam * ‖μ‖ +
        (M : ℝ)⁻¹ * ∑ i : Fin M, ‖relaxedReLUPredictor K μ (xObs i) - uStar i‖ ^ 2 := by rfl

/-- When observations come from a field $u^\star : \mathbb{R}^d \to \mathbb{R}$, the empirical
term of `relaxedSyntheticLoss` coincides with `dataDiscrepancyError`. -/
theorem relaxedSyntheticLoss_eq_add_dataDiscrepancyError {d M : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (lam : ℝ)
    (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStarFn : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedSyntheticLoss K lam xObs (fun i ↦ uStarFn (xObs i)) μ =
      lam * ‖μ‖ + dataDiscrepancyError xObs (relaxedReLUPredictor K μ) uStarFn := by rfl

/-- For $\lambda \ge 0$, `relaxedSyntheticLoss` is nonnegative everywhere. -/
theorem relaxedSyntheticLoss_nonneg {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d + 1))))
    {lam : ℝ} (hlam : 0 ≤ lam) (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStar : Fin M → ℝ)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    0 ≤ relaxedSyntheticLoss K lam xObs uStar μ :=
  add_nonneg (mul_nonneg hlam (norm_nonneg μ))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private theorem sq_affine_convex_ineq {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ‖(a * u + b * v) - c‖ ^ 2 ≤ a * ‖u - c‖ ^ 2 + b * ‖v - c‖ ^ 2 := by
  simp only [Real.norm_eq_abs, sq_abs]
  have hb_eq : b = 1 - a := by linarith
  have hid :
      a * (u - c) ^ 2 + b * (v - c) ^ 2 - ((a * u + b * v) - c) ^ 2 =
        a * b * (u - v) ^ 2 := by
    rw [hb_eq]
    ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

/-- For $\lambda \ge 0$ and compact $K \subset \mathbb{R}^{d+1}$, `relaxedSyntheticLoss` is convex
on `MeasureTheory.RadonSignedMeasure K`. -/
theorem convexOn_relaxedSyntheticLoss {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsCompact K) {lam : ℝ} (hlam : 0 ≤ lam)
    (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStar : Fin M → ℝ) :
    ConvexOn ℝ Set.univ (relaxedSyntheticLoss K lam xObs uStar) := by
  refine ⟨convex_univ, fun μ _ ν _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, relaxedSyntheticLoss_apply, relaxedReLUPredictor_add hK,
    relaxedReLUPredictor_smul hK]
  have hnorm : lam * ‖a • μ + b • ν‖ ≤ a * (lam * ‖μ‖) + b * (lam * ‖ν‖) := by
    have htri : ‖a • μ + b • ν‖ ≤ a * ‖μ‖ + b * ‖ν‖ := by
      calc ‖a • μ + b • ν‖
          ≤ ‖a • μ‖ + ‖b • ν‖ := norm_add_le _ _
        _ = a * ‖μ‖ + b * ‖ν‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc lam * ‖a • μ + b • ν‖
        ≤ lam * (a * ‖μ‖ + b * ‖ν‖) := mul_le_mul_of_nonneg_left htri hlam
      _ = a * (lam * ‖μ‖) + b * (lam * ‖ν‖) := by ring
  have hsum :
      ∑ i : Fin M, ‖(a * relaxedReLUPredictor K μ (xObs i) +
          b * relaxedReLUPredictor K ν (xObs i)) - uStar i‖ ^ 2 ≤
        a * (∑ i : Fin M, ‖relaxedReLUPredictor K μ (xObs i) - uStar i‖ ^ 2) +
          b * (∑ i : Fin M, ‖relaxedReLUPredictor K ν (xObs i) - uStar i‖ ^ 2) := by
    calc ∑ i : Fin M, ‖(a * relaxedReLUPredictor K μ (xObs i) +
            b * relaxedReLUPredictor K ν (xObs i)) - uStar i‖ ^ 2
        ≤ ∑ i : Fin M, (a * ‖relaxedReLUPredictor K μ (xObs i) - uStar i‖ ^ 2 +
            b * ‖relaxedReLUPredictor K ν (xObs i) - uStar i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ sq_affine_convex_ineq ha hb hab
      _ = a * (∑ i : Fin M, ‖relaxedReLUPredictor K μ (xObs i) - uStar i‖ ^ 2) +
            b * (∑ i : Fin M, ‖relaxedReLUPredictor K ν (xObs i) - uStar i‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hdata := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg M))
  linarith

/-- Convexity of `relaxedSyntheticLoss` restricted to the admissible ball `radonTVBall K R`. -/
theorem convexOn_radonTVBall_relaxedSyntheticLoss {d M : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) {lam : ℝ} (hlam : 0 ≤ lam)
    (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStar : Fin M → ℝ) (R : ℝ) :
    ConvexOn ℝ (radonTVBall K R) (relaxedSyntheticLoss K lam xObs uStar) :=
  (convexOn_relaxedSyntheticLoss hK hlam xObs uStar).subset (subset_univ _)
    (convex_radonTVBall K R)

/-- Convexity of the weak-$*$ pullback $\varphi \mapsto \mathcal{L}_{\mathrm{syn}}(\mu(\varphi))$
on `WeakDual ℝ C(K, ℝ)`. -/
theorem convexOn_relaxedSyntheticLoss_weakStar {d M : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] {lam : ℝ} (hlam : 0 ≤ lam)
    (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStar : Fin M → ℝ) :
    ConvexOn ℝ Set.univ
      (fun φ : WeakDual ℝ C(K, ℝ) ↦
        relaxedSyntheticLoss K lam xObs uStar (weakStarToRadon K φ)) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  exact (convexOn_relaxedSyntheticLoss hK hlam xObs uStar).comp_linearMap (weakStarToRadon K)

/-- For $\lambda \ge 0$, the relaxed synthetic loss evaluated at `atomicNeuronMeasure` is bounded
above by the finite-neuron sparsity-regularized loss `shallowSparsityRegLoss`. -/
theorem relaxedSyntheticLoss_atomicNeuronMeasure_le {d P M : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) {lam : ℝ} (hlam : 0 ≤ lam)
    (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStar : Fin M → ℝ) (w : Fin P → ℝ)
    (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (hmem : ∀ j : Fin P, packNeuronParam (a j) (b j) ∈ K) :
    relaxedSyntheticLoss K lam xObs uStar (atomicNeuronMeasure K w a b hmem) ≤
      shallowSparsityRegLoss lam xObs uStar w a b := by
  simp only [relaxedSyntheticLoss_apply, shallowSparsityRegLoss_apply,
    relaxedReLUPredictor_atomicNeuronMeasure]
  linarith [mul_le_mul_of_nonneg_left (norm_atomicNeuronMeasure_le K w a b hmem) hlam]

/-- When the neuron parameters $j \mapsto (a_j, b_j)$ are pairwise distinct, `relaxedSyntheticLoss`
on `atomicNeuronMeasure` equals `shallowSparsityRegLoss` identically. -/
theorem relaxedSyntheticLoss_atomicNeuronMeasure_eq_of_injective {d P M : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (lam : ℝ)
    (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStar : Fin M → ℝ) (w : Fin P → ℝ)
    (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (hmem : ∀ j : Fin P, packNeuronParam (a j) (b j) ∈ K)
    (hinj : Function.Injective (fun j : Fin P ↦ packNeuronParam (a j) (b j))) :
    relaxedSyntheticLoss K lam xObs uStar (atomicNeuronMeasure K w a b hmem) =
      shallowSparsityRegLoss lam xObs uStar w a b := by
  simp only [relaxedSyntheticLoss_apply, shallowSparsityRegLoss_apply,
    relaxedReLUPredictor_atomicNeuronMeasure,
    norm_atomicNeuronMeasure_eq_of_injective K w a b hmem hinj]

/-- Weak-$*$ lower semicontinuity of $\varphi \mapsto \mathcal{L}_{\mathrm{syn}}(\mu(\varphi))$ on
`WeakDual ℝ C(K, ℝ)` for $\lambda \ge 0$ and compact $K \subset \mathbb{R}^{d+1}$. -/
theorem lowerSemicontinuous_relaxedSyntheticLoss_weakStar {d M : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] {lam : ℝ} (hlam : 0 ≤ lam)
    (xObs : Fin M → EuclideanSpace ℝ (Fin d)) (uStar : Fin M → ℝ) :
    LowerSemicontinuous
      (fun φ : WeakDual ℝ C(K, ℝ) ↦
        relaxedSyntheticLoss K lam xObs uStar (weakStarToRadon K φ)) := by
  have h1 : LowerSemicontinuous (fun φ : WeakDual ℝ C(K, ℝ) ↦ lam * ‖weakStarToRadon K φ‖) := by
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · simpa only [zero_mul] using continuous_const.lowerSemicontinuous
    · rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro r
      have heq :
          (fun φ : WeakDual ℝ C(K, ℝ) ↦ lam * ‖weakStarToRadon K φ‖) ⁻¹' Iic r =
            weakStarDualBall K (r / lam) := by
        ext φ
        simp [mem_weakStarDualBall_iff, le_div_iff₀' hlam_pos]
      rw [heq]
      exact (isCompact_weakStarDualBall K (r / lam)).isClosed
  have h2 : Continuous (fun φ : WeakDual ℝ C(K, ℝ) ↦
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖relaxedReLUPredictor K (weakStarToRadon K φ) (xObs i) - uStar i‖ ^ 2) :=
    continuous_const.mul (continuous_sum_finset _ fun i _ ↦
      (((continuous_relaxedReLUPredictor_weakStar K (xObs i)).sub continuous_const).norm).pow 2)
  exact h1.add h2.lowerSemicontinuous

end WeakStarAndRelaxedLoss

end

end Papers.arxiv_2509_14123
