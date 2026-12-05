module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhrom G. Oripov, Andrew Dienstfrey, Adam
   N. McCaughan, Sonia M. Buckley, "Scaling of hardware-compatible perturbative training
   algorithms", arXiv:2501.15403 (v1), https://arxiv.org/abs/2501.15403v1, DOI:
   https://doi.org/10.1063/5.0258271. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Empirical Loss, Perturbative Gradients, and Node Perturbation

This module formalizes Section 2.1 ("Weight and Node Perturbation") of Bakhrom G. Oripov, Andrew
Dienstfrey, Adam N. McCaughan, and Sonia M. Buckley, *Scaling of hardware-compatible perturbative
training algorithms* (`arXiv:2501.15403v1`) under standard Lean axioms.

## Main declarations

- **Empirical loss**: `Papers.arxiv_2501_15403.empiricalLoss`, `empiricalLoss_def`,
  `empiricalLoss_apply`, `empiricalLoss_nonneg`, `empiricalLoss_eq_zero_iff`,
  `hasFDerivAt_empiricalLoss`, `fderiv_empiricalLoss`, `hasFDerivAt_empiricalLoss_weight`,
  `fderiv_empiricalLoss_weight`.
- **Coordinate partial derivatives and Euclidean gradients**:
  `Papers.arxiv_2501_15403.coordDeriv`, `Papers.arxiv_2501_15403.gradVec`,
  `coordDeriv_eq_of_hasFDerivAt`, `hasFDerivAt_apply_eq_inner_gradVec`,
  `coordDeriv_empiricalLoss`, `gradVec_empiricalLoss`, `gradVec_empiricalLoss_weight`.
- **Weight perturbation**: `Papers.arxiv_2501_15403.weightPerturbedLoss`,
  `weightPerturbedLoss_zero`, `coordDeriv_weightPerturbedLoss`,
  `coordDeriv_weightPerturbedLoss_zero`, `gradVec_weightPerturbedLoss`,
  `gradVec_weightPerturbedLoss_zero`, `gradVec_weightPerturbedEmpiricalLoss_zero`.
- **Node perturbation and multi-layer chain rule**:
  `Papers.arxiv_2501_15403.nodePreActivation`, `Papers.arxiv_2501_15403.nodePostActivation`,
  `nodePostActivation_zero`, `nodePerturbation_bias_deriv`, `nodePerturbation_weight_deriv`,
  `nodePerturbation_empiricalLoss_bias_deriv`, `nodePerturbation_empiricalLoss_weight_deriv`,
  `Papers.arxiv_2501_15403.appendChainWithAct`,
  `Papers.arxiv_2501_15403.splitChainPerturbedLoss`, `splitChainPerturbedLoss_zero`,
  `differentiable_annChain_realize`, `annChain_nodePerturbation_bias_deriv`,
  `annChain_nodePerturbation_weight_deriv`, `exists_nodePerturbation_witness`.
- **Benchmark CNN+Dense parameter and activation counts**:
  `Papers.arxiv_2501_15403.conv2dParamCount`, `Papers.arxiv_2501_15403.conv2dActCount`,
  `Papers.arxiv_2501_15403.denseLayerParamCount`,
  `Papers.arxiv_2501_15403.cnnDenseTotalParams`, `Papers.arxiv_2501_15403.cnnDenseTotalActs`,
  `cnnDenseTotalParams_eq`, `cnnDenseTotalActs_eq`, `cnnDenseTotalParams_48`,
  `cnnDenseTotalActs_48`, `cnnDenseLayer1Acts_gt_params`.

## Source correspondence

From `main.tex` (`arXiv:2501.15403v1`, Section 2.1):

- `\label{def:Loss}`: `empiricalLoss`, `empiricalLoss_def`, `empiricalLoss_apply`,
  `empiricalLoss_nonneg`, `empiricalLoss_eq_zero_iff`, `hasFDerivAt_empiricalLoss`,
  `fderiv_empiricalLoss`.
- `\label{def:gradW}` and `\label{def:gradC}`: `coordDeriv`, `gradVec`,
  `coordDeriv_eq_of_hasFDerivAt`, `hasFDerivAt_apply_eq_inner_gradVec`,
  `coordDeriv_empiricalLoss`, `gradVec_empiricalLoss`, `gradVec_empiricalLoss_weight`.
- `\label{def:weightPerturbation}`: `weightPerturbedLoss`, `weightPerturbedLoss_zero`,
  `coordDeriv_weightPerturbedLoss`, `coordDeriv_weightPerturbedLoss_zero`,
  `gradVec_weightPerturbedLoss`, `gradVec_weightPerturbedLoss_zero`,
  `gradVec_weightPerturbedEmpiricalLoss_zero`.
- `\label{def:nodePerturbation}`, and `\label{eqn:nodeMultiply}`:
  `nodePreActivation`, `nodePostActivation`, `nodePostActivation_zero`,
  `nodePerturbation_bias_deriv`, `nodePerturbation_weight_deriv`,
  `nodePerturbation_empiricalLoss_bias_deriv`, `nodePerturbation_empiricalLoss_weight_deriv`,
  `splitChainPerturbedLoss`, `annChain_nodePerturbation_bias_deriv`,
  `annChain_nodePerturbation_weight_deriv`, `exists_nodePerturbation_witness`.
- `\label{numparams}`: `cnnDenseTotalParams`, `cnnDenseTotalActs`, `cnnDenseTotalParams_eq`,
  `cnnDenseTotalActs_eq`, `cnnDenseTotalParams_48`, `cnnDenseTotalActs_48`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_15403

/-! ### Empirical Loss Function -/

section EmpiricalLoss

/-- Empirical loss `C(W, Θ) = (1 / T) * ∑ t : Fin T, ρ (f (x t) W Θ) (y t)` averaged over `T`
labeled training examples `(x t, y t)`. -/
noncomputable def empiricalLoss {T : ℕ} {X Y WType ΘType : Type*}
    (ρ : Y → Y → ℝ) (f : X → WType → ΘType → Y)
    (x : Fin T → X) (y : Fin T → Y) (W : WType) (Θ : ΘType) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, ρ (f (x t) W Θ) (y t)

/-- Definitional unfolding of `empiricalLoss` as a function of weights and perturbations. -/
lemma empiricalLoss_def {T : ℕ} {X Y WType ΘType : Type*}
    (ρ : Y → Y → ℝ) (f : X → WType → ΘType → Y)
    (x : Fin T → X) (y : Fin T → Y) :
    empiricalLoss ρ f x y = fun W Θ ↦ (1 / (T : ℝ)) * ∑ t : Fin T, ρ (f (x t) W Θ) (y t) :=
  rfl

/-- Pointwise evaluation formula for `empiricalLoss`. -/
@[simp, grind =]
lemma empiricalLoss_apply {T : ℕ} {X Y WType ΘType : Type*}
    (ρ : Y → Y → ℝ) (f : X → WType → ΘType → Y)
    (x : Fin T → X) (y : Fin T → Y) (W : WType) (Θ : ΘType) :
    empiricalLoss ρ f x y W Θ = (1 / (T : ℝ)) * ∑ t : Fin T, ρ (f (x t) W Θ) (y t) :=
  rfl

/-- Nonnegativity of `empiricalLoss` when every sample residual is nonnegative. -/
theorem empiricalLoss_nonneg {T : ℕ} {X Y WType ΘType : Type*}
    (ρ : Y → Y → ℝ) (f : X → WType → ΘType → Y)
    (x : Fin T → X) (y : Fin T → Y) (W : WType) (Θ : ΘType)
    (hρ : ∀ t : Fin T, 0 ≤ ρ (f (x t) W Θ) (y t)) :
    0 ≤ empiricalLoss ρ f x y W Θ := by
  rw [empiricalLoss_apply]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦ hρ t)

/-- For nonempty batches (`[NeZero T]`), `empiricalLoss` vanishes iff every residual vanishes. -/
theorem empiricalLoss_eq_zero_iff {T : ℕ} [NeZero T] {X Y WType ΘType : Type*}
    (ρ : Y → Y → ℝ) (f : X → WType → ΘType → Y)
    (x : Fin T → X) (y : Fin T → Y) (W : WType) (Θ : ΘType)
    (hρ : ∀ t : Fin T, 0 ≤ ρ (f (x t) W Θ) (y t)) :
    empiricalLoss ρ f x y W Θ = 0 ↔ ∀ t : Fin T, ρ (f (x t) W Θ) (y t) = 0 := by
  have hT : (1 / (T : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_pos.mpr (NeZero.pos T)).ne'
  rw [empiricalLoss_apply, mul_eq_zero, or_iff_right hT,
    Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ hρ t]
  simp

/-- Fréchet differentiability of `Θ ↦ empiricalLoss ρ f x y W Θ`. -/
theorem hasFDerivAt_empiricalLoss {T : ℕ} {X Y WType E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Y → Y → ℝ) (f : X → WType → E → Y)
    (x : Fin T → X) (y : Fin T → Y) (W : WType) (Θ : E)
    (L : Fin T → E →L[ℝ] ℝ)
    (hL : ∀ t : Fin T, HasFDerivAt (fun Θ' ↦ ρ (f (x t) W Θ') (y t)) (L t) Θ) :
    HasFDerivAt (fun Θ' ↦ empiricalLoss ρ f x y W Θ')
      ((1 / (T : ℝ)) • ∑ t : Fin T, L t) Θ := by
  simpa [empiricalLoss_apply] using
    (HasFDerivAt.fun_sum fun t _ ↦ hL t).const_mul (1 / (T : ℝ))

/-- Fréchet derivative formula for `Θ ↦ empiricalLoss ρ f x y W Θ`. -/
theorem fderiv_empiricalLoss {T : ℕ} {X Y WType E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Y → Y → ℝ) (f : X → WType → E → Y)
    (x : Fin T → X) (y : Fin T → Y) (W : WType) (Θ : E)
    (hf : ∀ t : Fin T, DifferentiableAt ℝ (fun Θ' ↦ ρ (f (x t) W Θ') (y t)) Θ) :
    fderiv ℝ (fun Θ' ↦ empiricalLoss ρ f x y W Θ') Θ =
      (1 / (T : ℝ)) • ∑ t : Fin T, fderiv ℝ (fun Θ' ↦ ρ (f (x t) W Θ') (y t)) Θ :=
  (hasFDerivAt_empiricalLoss ρ f x y W Θ _ (fun t ↦ (hf t).hasFDerivAt)).fderiv

/-- Fréchet differentiability of `W ↦ empiricalLoss ρ f x y W Θ`. -/
theorem hasFDerivAt_empiricalLoss_weight {T : ℕ} {X Y E ΘType : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Y → Y → ℝ) (f : X → E → ΘType → Y)
    (x : Fin T → X) (y : Fin T → Y) (W : E) (Θ : ΘType)
    (L : Fin T → E →L[ℝ] ℝ)
    (hL : ∀ t : Fin T, HasFDerivAt (fun W' ↦ ρ (f (x t) W' Θ) (y t)) (L t) W) :
    HasFDerivAt (fun W' ↦ empiricalLoss ρ f x y W' Θ)
      ((1 / (T : ℝ)) • ∑ t : Fin T, L t) W :=
  hasFDerivAt_empiricalLoss ρ (fun xt Θ' W' ↦ f xt W' Θ') x y Θ W L hL

/-- Fréchet derivative formula for `W ↦ empiricalLoss ρ f x y W Θ`. -/
theorem fderiv_empiricalLoss_weight {T : ℕ} {X Y E ΘType : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Y → Y → ℝ) (f : X → E → ΘType → Y)
    (x : Fin T → X) (y : Fin T → Y) (W : E) (Θ : ΘType)
    (hf : ∀ t : Fin T, DifferentiableAt ℝ (fun W' ↦ ρ (f (x t) W' Θ) (y t)) W) :
    fderiv ℝ (fun W' ↦ empiricalLoss ρ f x y W' Θ) W =
      (1 / (T : ℝ)) • ∑ t : Fin T, fderiv ℝ (fun W' ↦ ρ (f (x t) W' Θ) (y t)) W :=
  fderiv_empiricalLoss ρ (fun xt Θ' W' ↦ f xt W' Θ') x y Θ W hf

end EmpiricalLoss

/-! ### Coordinate Partial Derivatives and Euclidean Gradients -/

section Gradient

/-- Coordinatewise partial derivative `∂g/∂θ_i` of `g : (Fin K → ℝ) → ℝ` at `θ`. -/
noncomputable def coordDeriv {K : ℕ} (g : (Fin K → ℝ) → ℝ) (θ : Fin K → ℝ) (i : Fin K) : ℝ :=
  deriv (fun s ↦ g (Function.update θ i s)) (θ i)

/-- Definitional unfolding of `coordDeriv`. -/
lemma coordDeriv_def {K : ℕ} (g : (Fin K → ℝ) → ℝ) (θ : Fin K → ℝ) (i : Fin K) :
    coordDeriv g θ i = deriv (fun s ↦ g (Function.update θ i s)) (θ i) :=
  rfl

/-- Evaluation formula for `coordDeriv`. -/
@[simp, grind =]
lemma coordDeriv_apply {K : ℕ} (g : (Fin K → ℝ) → ℝ) (θ : Fin K → ℝ) (i : Fin K) :
    coordDeriv g θ i = deriv (fun s ↦ g (Function.update θ i s)) (θ i) :=
  rfl

/-- Euclidean gradient `∇g(θ) ∈ EuclideanSpace ℝ (Fin K)` of `g` at `θ`. -/
noncomputable def gradVec {K : ℕ} (g : (Fin K → ℝ) → ℝ) (θ : Fin K → ℝ) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun i ↦ coordDeriv g θ i)

/-- Definitional unfolding of `gradVec`. -/
lemma gradVec_def {K : ℕ} (g : (Fin K → ℝ) → ℝ) (θ : Fin K → ℝ) :
    gradVec g θ = WithLp.toLp 2 (fun i ↦ coordDeriv g θ i) :=
  rfl

/-- Coordinatewise evaluation of `gradVec`. -/
@[simp, grind =]
lemma gradVec_apply {K : ℕ} (g : (Fin K → ℝ) → ℝ) (θ : Fin K → ℝ) (i : Fin K) :
    gradVec g θ i = coordDeriv g θ i :=
  rfl

private lemma update_eq_add_smul_single {K : ℕ} (θ : Fin K → ℝ) (i : Fin K) (s : ℝ) :
    Function.update θ i s = θ + (s - θ i) • Pi.single i (1 : ℝ) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma pi_eq_sum_smul_single {K : ℕ} (v : Fin K → ℝ) :
    v = ∑ i : Fin K, v i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Coordinate partial derivative `coordDeriv g θ i` equals `L (Pi.single i 1)`. -/
theorem coordDeriv_eq_of_hasFDerivAt {K : ℕ} {g : (Fin K → ℝ) → ℝ}
    {L : (Fin K → ℝ) →L[ℝ] ℝ} {θ : Fin K → ℝ}
    (hg : HasFDerivAt g L θ) (i : Fin K) :
    coordDeriv g θ i = L (Pi.single i 1) := by
  have hline : HasDerivAt (Function.update θ i) (Pi.single i (1 : ℝ)) (θ i) := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - θ i) 1 (θ i) :=
      (hasDerivAt_id (θ i)).sub_const (θ i)
    have h1 : HasDerivAt (fun s : ℝ ↦ θ + (s - θ i) • Pi.single i (1 : ℝ))
        ((1 : ℝ) • Pi.single i (1 : ℝ)) (θ i) :=
      (hsub.smul_const (Pi.single i (1 : ℝ))).const_add θ
    have heq : (fun s : ℝ ↦ θ + (s - θ i) • Pi.single i (1 : ℝ)) = Function.update θ i :=
      funext fun s ↦ (update_eq_add_smul_single θ i s).symm
    rw [heq, one_smul] at h1
    exact h1
  have h0 : Function.update θ i (θ i) = θ := Function.update_eq_self i θ
  exact ((h0 ▸ hg).comp_hasDerivAt (θ i) hline).deriv

/-- Fréchet derivative `L v` equals the inner product with `gradVec g θ`. -/
theorem hasFDerivAt_apply_eq_inner_gradVec {K : ℕ} {g : (Fin K → ℝ) → ℝ}
    {L : (Fin K → ℝ) →L[ℝ] ℝ} {θ : Fin K → ℝ}
    (hg : HasFDerivAt g L θ) (v : Fin K → ℝ) :
    L v = inner ℝ (gradVec g θ) (WithLp.toLp 2 v) := by
  conv_lhs => rw [pi_eq_sum_smul_single v]
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul, ← coordDeriv_eq_of_hasFDerivAt hg]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v i * coordDeriv g θ i = inner ℝ (coordDeriv g θ i) (v i)
  simp [RCLike.inner_apply]

/-- Coordinatewise partial derivative of the empirical loss with respect to `θ_i`. -/
theorem coordDeriv_empiricalLoss {T K : ℕ} {X Y WType : Type*}
    (ρ : Y → Y → ℝ) (f : X → WType → (Fin K → ℝ) → Y)
    (x : Fin T → X) (y : Fin T → Y) (W : WType) (Θ : Fin K → ℝ)
    (hf : ∀ t : Fin T, DifferentiableAt ℝ (fun Θ' ↦ ρ (f (x t) W Θ') (y t)) Θ)
    (i : Fin K) :
    coordDeriv (fun Θ' ↦ empiricalLoss ρ f x y W Θ') Θ i =
      (1 / (T : ℝ)) * ∑ t : Fin T, coordDeriv (fun Θ' ↦ ρ (f (x t) W Θ') (y t)) Θ i := by
  have hloss : HasFDerivAt (fun Θ' ↦ empiricalLoss ρ f x y W Θ')
      ((1 / (T : ℝ)) • ∑ t : Fin T, fderiv ℝ (fun Θ' ↦ ρ (f (x t) W Θ') (y t)) Θ) Θ :=
    hasFDerivAt_empiricalLoss ρ f x y W Θ
      (fun t ↦ fderiv ℝ (fun Θ' ↦ ρ (f (x t) W Θ') (y t)) Θ)
      (fun t ↦ (hf t).hasFDerivAt)
  rw [coordDeriv_eq_of_hasFDerivAt hloss i]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact (coordDeriv_eq_of_hasFDerivAt (hf t).hasFDerivAt i).symm

/-- Euclidean gradient of the empirical loss with respect to perturbation parameters `Θ`. -/
theorem gradVec_empiricalLoss {T K : ℕ} {X Y WType : Type*}
    (ρ : Y → Y → ℝ) (f : X → WType → (Fin K → ℝ) → Y)
    (x : Fin T → X) (y : Fin T → Y) (W : WType) (Θ : Fin K → ℝ)
    (hf : ∀ t : Fin T, DifferentiableAt ℝ (fun Θ' ↦ ρ (f (x t) W Θ') (y t)) Θ) :
    gradVec (fun Θ' ↦ empiricalLoss ρ f x y W Θ') Θ =
      (1 / (T : ℝ)) • ∑ t : Fin T, gradVec (fun Θ' ↦ ρ (f (x t) W Θ') (y t)) Θ := by
  ext i
  change coordDeriv (fun Θ' ↦ empiricalLoss ρ f x y W Θ') Θ i =
    ((1 / (T : ℝ)) • ∑ t : Fin T, gradVec (fun Θ' ↦ ρ (f (x t) W Θ') (y t)) Θ) i
  have hsum : ∀ s : Finset (Fin T),
      (∑ t ∈ s, gradVec (fun Θ' ↦ ρ (f (x t) W Θ') (y t)) Θ) i =
        ∑ t ∈ s, coordDeriv (fun Θ' ↦ ρ (f (x t) W Θ') (y t)) Θ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [PiLp.smul_apply, smul_eq_mul, hsum Finset.univ]
  exact coordDeriv_empiricalLoss ρ f x y W Θ hf i

/-- Euclidean gradient of the empirical loss with respect to weight parameters `W`. -/
theorem gradVec_empiricalLoss_weight {T N : ℕ} {X Y ΘType : Type*}
    (ρ : Y → Y → ℝ) (f : X → (Fin N → ℝ) → ΘType → Y)
    (x : Fin T → X) (y : Fin T → Y) (W : Fin N → ℝ) (Θ : ΘType)
    (hf : ∀ t : Fin T, DifferentiableAt ℝ (fun W' ↦ ρ (f (x t) W' Θ) (y t)) W) :
    gradVec (fun W' ↦ empiricalLoss ρ f x y W' Θ) W =
      (1 / (T : ℝ)) • ∑ t : Fin T, gradVec (fun W' ↦ ρ (f (x t) W' Θ) (y t)) W :=
  gradVec_empiricalLoss ρ (fun xt Θ' W' ↦ f xt W' Θ') x y Θ W hf

end Gradient

/-! ### Weight Perturbation -/

section WeightPerturbation

/-- Weight-perturbed loss `C(W₀ + Θ)` where perturbations `Θ` are added to baseline `W₀`. -/
def weightPerturbedLoss {N : ℕ} (C : (Fin N → ℝ) → ℝ) (W₀ Θ : Fin N → ℝ) : ℝ :=
  C (W₀ + Θ)

/-- Definitional unfolding of `weightPerturbedLoss`. -/
lemma weightPerturbedLoss_def {N : ℕ} (C : (Fin N → ℝ) → ℝ) (W₀ : Fin N → ℝ) :
    weightPerturbedLoss C W₀ = fun Θ ↦ C (W₀ + Θ) :=
  rfl

/-- Pointwise evaluation formula for `weightPerturbedLoss`. -/
@[simp, grind =]
lemma weightPerturbedLoss_apply {N : ℕ} (C : (Fin N → ℝ) → ℝ) (W₀ Θ : Fin N → ℝ) :
    weightPerturbedLoss C W₀ Θ = C (W₀ + Θ) :=
  rfl

/-- At zero perturbation `Θ = 0`, `weightPerturbedLoss` recovers the baseline loss `C W₀`. -/
theorem weightPerturbedLoss_zero {N : ℕ} (C : (Fin N → ℝ) → ℝ) (W₀ : Fin N → ℝ) :
    weightPerturbedLoss C W₀ 0 = C W₀ := by
  simp [weightPerturbedLoss]

private lemma add_update_eq {N : ℕ} (W₀ Θ : Fin N → ℝ) (i : Fin N) (s : ℝ) :
    W₀ + Function.update Θ i s = Function.update (W₀ + Θ) i (W₀ i + s) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma deriv_comp_const_add_self (φ : ℝ → ℝ) (a x : ℝ) :
    deriv (fun s ↦ φ (a + s)) x = deriv φ (a + x) := by
  by_cases h : DifferentiableAt ℝ φ (a + x)
  · have hlin : HasDerivAt (fun s : ℝ ↦ a + s) 1 x := (hasDerivAt_id x).const_add a
    simpa [Function.comp_def] using (h.hasDerivAt.comp x hlin).deriv
  · have h' : ¬ DifferentiableAt ℝ (fun s ↦ φ (a + s)) x := by
      intro hx
      have hsub : DifferentiableAt ℝ (fun u : ℝ ↦ u - a) (a + x) :=
        differentiableAt_id.sub_const a
      have hx' : DifferentiableAt ℝ (fun s ↦ φ (a + s)) ((fun u : ℝ ↦ u - a) (a + x)) := by
        simpa [add_sub_cancel_left] using hx
      have hcomp := hx'.comp (a + x) hsub
      have heq : ((fun s ↦ φ (a + s)) ∘ fun u ↦ u - a) = φ := by
        ext u; simp
      rw [heq] at hcomp
      exact h hcomp
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h']

/-- Coordinate partial derivative of `weightPerturbedLoss C W₀` at `Θ` equals that of `C`. -/
theorem coordDeriv_weightPerturbedLoss {N : ℕ} (C : (Fin N → ℝ) → ℝ)
    (W₀ Θ : Fin N → ℝ) (i : Fin N) :
    coordDeriv (weightPerturbedLoss C W₀) Θ i = coordDeriv C (W₀ + Θ) i := by
  simp only [coordDeriv_apply, weightPerturbedLoss_apply, add_update_eq]
  simpa [Pi.add_apply] using
    deriv_comp_const_add_self (fun u ↦ C (Function.update (W₀ + Θ) i u)) (W₀ i) (Θ i)

/-- At `Θ = 0`, coordinate partial derivatives of `weightPerturbedLoss C W₀` equal those of `C`. -/
theorem coordDeriv_weightPerturbedLoss_zero {N : ℕ} (C : (Fin N → ℝ) → ℝ)
    (W₀ : Fin N → ℝ) (i : Fin N) :
    coordDeriv (weightPerturbedLoss C W₀) 0 i = coordDeriv C W₀ i := by
  simpa using coordDeriv_weightPerturbedLoss C W₀ 0 i

/-- Perturbation gradient of `weightPerturbedLoss C W₀` at `Θ` equals `gradVec C (W₀ + Θ)`. -/
theorem gradVec_weightPerturbedLoss {N : ℕ} (C : (Fin N → ℝ) → ℝ)
    (W₀ Θ : Fin N → ℝ) :
    gradVec (weightPerturbedLoss C W₀) Θ = gradVec C (W₀ + Θ) := by
  ext i
  exact coordDeriv_weightPerturbedLoss C W₀ Θ i

/-- Identity of perturbation and weight gradients `∇_Θ C = ∇_W C` at `Θ = 0`. -/
theorem gradVec_weightPerturbedLoss_zero {N : ℕ} (C : (Fin N → ℝ) → ℝ) (W₀ : Fin N → ℝ) :
    gradVec (weightPerturbedLoss C W₀) 0 = gradVec C W₀ := by
  ext i
  exact coordDeriv_weightPerturbedLoss_zero C W₀ i

/-- Empirical-loss specialization of `∇_Θ C = ∇_W C` at `Θ = 0` under weight perturbation. -/
theorem gradVec_weightPerturbedEmpiricalLoss_zero {T N : ℕ} {X Y : Type*}
    (ρ : Y → Y → ℝ) (f : X → (Fin N → ℝ) → (Fin N → ℝ) → Y)
    (x : Fin T → X) (y : Fin T → Y) (W₀ : Fin N → ℝ) :
    gradVec (weightPerturbedLoss (fun W ↦ empiricalLoss ρ f x y W 0) W₀) 0 =
      gradVec (fun W ↦ empiricalLoss ρ f x y W 0) W₀ :=
  gradVec_weightPerturbedLoss_zero (fun W ↦ empiricalLoss ρ f x y W 0) W₀

end WeightPerturbation

/-! ### Node Perturbation and Single-Layer Backpropagation Rule -/

section NodePerturbation

/-- Perturbed pre-activation `W *ᵥ x + b + Θ` of an affine layer with node perturbation `Θ`. -/
def nodePreActivation {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (x : Fin m → ℝ) (Θ : Fin n → ℝ) : Fin n → ℝ :=
  W.mulVec x + b + Θ

/-- Definitional unfolding of `nodePreActivation`. -/
lemma nodePreActivation_def {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (x : Fin m → ℝ) (Θ : Fin n → ℝ) :
    nodePreActivation W b x Θ = W.mulVec x + b + Θ :=
  rfl

/-- Coordinatewise evaluation of `nodePreActivation`. -/
@[simp, grind =]
lemma nodePreActivation_apply {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (x : Fin m → ℝ) (Θ : Fin n → ℝ) (i : Fin n) :
    nodePreActivation W b x Θ i = (W.mulVec x) i + b i + Θ i :=
  rfl

/-- At `Θ = 0`, `nodePreActivation` equals the unperturbed affine evaluation `W *ᵥ x + b`. -/
@[simp, grind =]
theorem nodePreActivation_zero {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (x : Fin m → ℝ) :
    nodePreActivation W b x 0 = W.mulVec x + b :=
  add_zero _

/-- Perturbed post-activation `σ(W *ᵥ x + b + Θ)` via `NeuralNetwork.multidimAct`. -/
def nodePostActivation (σ : ℝ → ℝ) {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (x : Fin m → ℝ) (Θ : Fin n → ℝ) : Fin n → ℝ :=
  NeuralNetwork.multidimAct σ (W.mulVec x + b + Θ)

/-- Definitional unfolding of `nodePostActivation`. -/
lemma nodePostActivation_def (σ : ℝ → ℝ) {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (x : Fin m → ℝ) (Θ : Fin n → ℝ) :
    nodePostActivation σ W b x Θ = NeuralNetwork.multidimAct σ (W.mulVec x + b + Θ) :=
  rfl

/-- Coordinatewise evaluation of `nodePostActivation`. -/
@[simp, grind =]
lemma nodePostActivation_apply (σ : ℝ → ℝ) {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (x : Fin m → ℝ) (Θ : Fin n → ℝ) (i : Fin n) :
    nodePostActivation σ W b x Θ i = σ ((W.mulVec x) i + b i + Θ i) :=
  rfl

/-- At `Θ = 0`, `nodePostActivation` equals `NeuralNetwork.multidimAct σ (W *ᵥ x + b)`. -/
@[simp, grind =]
theorem nodePostActivation_zero (σ : ℝ → ℝ) {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (x : Fin m → ℝ) :
    nodePostActivation σ W b x 0 = NeuralNetwork.multidimAct σ (W.mulVec x + b) := by
  simp [nodePostActivation]

private def nodeSlice {n : ℕ} (L : (Fin n → ℝ) → ℝ) (σ : ℝ → ℝ)
    (z₀ : Fin n → ℝ) (k : Fin n) (u : ℝ) : ℝ :=
  L (Function.update (NeuralNetwork.multidimAct σ z₀) k (σ u))

private lemma nodePostActivation_pert_eq {m n : ℕ} (L : (Fin n → ℝ) → ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ) (k : Fin n) (s : ℝ) :
    L (nodePostActivation σ W b x (Function.update 0 k s)) =
      nodeSlice L σ (W.mulVec x + b) k ((W.mulVec x + b) k + s) := by
  unfold nodeSlice nodePostActivation
  congr 1
  ext i
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

private lemma nodePostActivation_bias_eq {m n : ℕ} (L : (Fin n → ℝ) → ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ) (k : Fin n) (s : ℝ) :
    L (nodePostActivation σ W (Function.update b k s) x 0) =
      nodeSlice L σ (W.mulVec x + b) k ((W.mulVec x) k + s) := by
  unfold nodeSlice nodePostActivation
  congr 1
  ext i
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

private lemma mulVec_update_entry {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin m → ℝ) (k : Fin n) (j : Fin m) (s : ℝ) :
    (Matrix.updateRow W k (Function.update (W k) j s)).mulVec x =
      Function.update (W.mulVec x) k ((W.mulVec x) k + (s - W k j) * x j) := by
  ext i
  by_cases hi : i = k
  · subst hi
    simp only [Matrix.mulVec, dotProduct, Matrix.updateRow_self, Function.update_self]
    have hsum1 : ∑ j' : Fin m, Function.update (W i) j s j' * x j' =
        s * x j + ∑ j' ∈ Finset.univ.erase j, W i j' * x j' := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j' hj' ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
    have hsum2 : ∑ j' : Fin m, W i j' * x j' =
        W i j * x j + ∑ j' ∈ Finset.univ.erase j, W i j' * x j' :=
      (Finset.add_sum_erase Finset.univ (fun j' ↦ W i j' * x j') (Finset.mem_univ j)).symm
    rw [hsum1, hsum2]
    ring
  · simp [Matrix.mulVec, dotProduct, Matrix.updateRow_ne hi, Function.update_of_ne hi]

private lemma nodePostActivation_weight_eq {m n : ℕ} (L : (Fin n → ℝ) → ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ)
    (k : Fin n) (j : Fin m) (s : ℝ) :
    L (nodePostActivation σ (Matrix.updateRow W k (Function.update (W k) j s)) b x 0) =
      nodeSlice L σ (W.mulVec x + b) k ((W.mulVec x + b) k + (s - W k j) * x j) := by
  unfold nodeSlice nodePostActivation
  congr 1
  ext i
  rw [NeuralNetwork.multidimAct_apply, Pi.add_apply, Pi.add_apply, Pi.zero_apply, add_zero,
    mulVec_update_entry]
  by_cases hi : i = k
  · subst hi
    simp only [Function.update_self, Pi.add_apply]
    ring_nf
  · simp [hi]

private lemma hasDerivAt_nodeSlice {n : ℕ} (L : (Fin n → ℝ) → ℝ) (σ : ℝ → ℝ)
    (z₀ : Fin n → ℝ) (k : Fin n)
    (hσ : DifferentiableAt ℝ σ (z₀ k))
    (hL : DifferentiableAt ℝ L (NeuralNetwork.multidimAct σ z₀)) :
    HasDerivAt (nodeSlice L σ z₀ k)
      (fderiv ℝ L (NeuralNetwork.multidimAct σ z₀) ((deriv σ (z₀ k)) • Pi.single k (1 : ℝ)))
      (z₀ k) := by
  let y₀ : Fin n → ℝ := NeuralNetwork.multidimAct σ z₀
  have hact : HasDerivAt (fun u : ℝ ↦ Function.update y₀ k (σ u))
      ((deriv σ (z₀ k)) • Pi.single k (1 : ℝ)) (z₀ k) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ y₀ + (σ u - y₀ k) • Pi.single k (1 : ℝ))
        ((deriv σ (z₀ k)) • Pi.single k (1 : ℝ)) (z₀ k) :=
      ((hσ.hasDerivAt.sub_const (y₀ k)).smul_const (Pi.single k (1 : ℝ))).const_add y₀
    have heq : (fun u : ℝ ↦ y₀ + (σ u - y₀ k) • Pi.single k (1 : ℝ)) =
        fun u ↦ Function.update y₀ k (σ u) :=
      funext fun u ↦ (update_eq_add_smul_single y₀ k (σ u)).symm
    rwa [heq] at h1
  have hL0 : HasFDerivAt L (fderiv ℝ L (NeuralNetwork.multidimAct σ z₀))
      (Function.update y₀ k (σ (z₀ k))) := by
    have h0 : Function.update y₀ k (σ (z₀ k)) = y₀ := by
      change Function.update y₀ k (y₀ k) = y₀
      exact Function.update_eq_self k y₀
    simpa [y₀, h0] using hL.hasFDerivAt
  exact hL0.comp_hasDerivAt (z₀ k) hact

private lemma hasDerivAt_nodeSlice_affine {n : ℕ} (L : (Fin n → ℝ) → ℝ) (σ : ℝ → ℝ)
    (z₀ : Fin n → ℝ) (k : Fin n) (a b c : ℝ) (habc : a + c * b = z₀ k)
    (hσ : DifferentiableAt ℝ σ (z₀ k))
    (hL : DifferentiableAt ℝ L (NeuralNetwork.multidimAct σ z₀)) :
    HasDerivAt (fun s ↦ nodeSlice L σ z₀ k (a + s * b))
      (fderiv ℝ L (NeuralNetwork.multidimAct σ z₀)
        ((deriv σ (z₀ k)) • Pi.single k (1 : ℝ)) * b) c := by
  have hslice := hasDerivAt_nodeSlice L σ z₀ k hσ hL
  have hlin : HasDerivAt (fun s : ℝ ↦ a + s * b) b c := by
    simpa using ((hasDerivAt_id c).mul_const b).const_add a
  have hslice' : HasDerivAt (nodeSlice L σ z₀ k)
      (fderiv ℝ L (NeuralNetwork.multidimAct σ z₀) ((deriv σ (z₀ k)) • Pi.single k (1 : ℝ)))
      (a + c * b) := by
    rwa [habc]
  exact hslice'.comp c hlin

private lemma hasDerivAt_nodePerturbation_affine {m n : ℕ} (L : (Fin n → ℝ) → ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ) (k : Fin n)
    (g : ℝ → ℝ) (a d c : ℝ) (hacd : a + c * d = (W.mulVec x + b) k)
    (hg : ∀ s, g s = nodeSlice L σ (W.mulVec x + b) k (a + s * d))
    (hσ : DifferentiableAt ℝ σ ((W.mulVec x + b) k))
    (hL : DifferentiableAt ℝ L (nodePostActivation σ W b x 0)) :
    HasDerivAt g (fderiv ℝ L (nodePostActivation σ W b x 0)
      ((deriv σ ((W.mulVec x + b) k)) • Pi.single k (1 : ℝ)) * d) c := by
  have hL' : DifferentiableAt ℝ L (NeuralNetwork.multidimAct σ (W.mulVec x + b)) := by
    simpa [nodePostActivation_zero] using hL
  have haff := hasDerivAt_nodeSlice_affine L σ (W.mulVec x + b) k a d c hacd hσ hL'
  rw [show (fun s ↦ nodeSlice L σ (W.mulVec x + b) k (a + s * d)) = g from
    funext fun s ↦ (hg s).symm] at haff
  simpa [nodePostActivation_zero] using haff

private lemma hasDerivAt_nodePerturbation_pert {m n : ℕ} (L : (Fin n → ℝ) → ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ) (k : Fin n)
    (hσ : DifferentiableAt ℝ σ ((W.mulVec x + b) k))
    (hL : DifferentiableAt ℝ L (nodePostActivation σ W b x 0)) :
    HasDerivAt (fun s ↦ L (nodePostActivation σ W b x (Function.update 0 k s)))
      (fderiv ℝ L (nodePostActivation σ W b x 0)
        ((deriv σ ((W.mulVec x + b) k)) • Pi.single k (1 : ℝ))) 0 := by
  simpa using hasDerivAt_nodePerturbation_affine L σ W b x k
    (fun s ↦ L (nodePostActivation σ W b x (Function.update 0 k s)))
    ((W.mulVec x + b) k) 1 0 (by ring)
    (fun s ↦ by rw [mul_one, nodePostActivation_pert_eq L σ W b x k s]) hσ hL

private lemma hasDerivAt_nodePerturbation_bias {m n : ℕ} (L : (Fin n → ℝ) → ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ) (k : Fin n)
    (hσ : DifferentiableAt ℝ σ ((W.mulVec x + b) k))
    (hL : DifferentiableAt ℝ L (nodePostActivation σ W b x 0)) :
    HasDerivAt (fun s ↦ L (nodePostActivation σ W (Function.update b k s) x 0))
      (fderiv ℝ L (nodePostActivation σ W b x 0)
        ((deriv σ ((W.mulVec x + b) k)) • Pi.single k (1 : ℝ))) (b k) := by
  simpa using hasDerivAt_nodePerturbation_affine L σ W b x k
    (fun s ↦ L (nodePostActivation σ W (Function.update b k s) x 0))
    ((W.mulVec x) k) 1 (b k) (by simp)
    (fun s ↦ by rw [mul_one, nodePostActivation_bias_eq L σ W b x k s]) hσ hL

private lemma hasDerivAt_nodePerturbation_weight {m n : ℕ} (L : (Fin n → ℝ) → ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ) (k : Fin n) (j : Fin m)
    (hσ : DifferentiableAt ℝ σ ((W.mulVec x + b) k))
    (hL : DifferentiableAt ℝ L (nodePostActivation σ W b x 0)) :
    HasDerivAt
      (fun s ↦ L (nodePostActivation σ (Matrix.updateRow W k (Function.update (W k) j s)) b x 0))
      (fderiv ℝ L (nodePostActivation σ W b x 0)
        ((deriv σ ((W.mulVec x + b) k)) • Pi.single k (1 : ℝ)) * x j) (W k j) :=
  hasDerivAt_nodePerturbation_affine L σ W b x k
    (fun s ↦ L (nodePostActivation σ (Matrix.updateRow W k (Function.update (W k) j s)) b x 0))
    ((W.mulVec x + b) k - W k j * x j) (x j) (W k j) (by ring)
    (fun s ↦ by rw [nodePostActivation_weight_eq L σ W b x k j s]; congr 1; ring) hσ hL

/-- Single-instance node perturbation chain rule for bias parameters:
`∂ρ_t / ∂b_k = ∂ρ_t / ∂θ_k` at `Θ = 0`. -/
theorem nodePerturbation_bias_deriv {m n : ℕ} (L : (Fin n → ℝ) → ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ) (k : Fin n)
    (hσ : DifferentiableAt ℝ σ ((W.mulVec x + b) k))
    (hL : DifferentiableAt ℝ L (nodePostActivation σ W b x 0)) :
    deriv (fun s ↦ L (nodePostActivation σ W (Function.update b k s) x 0)) (b k) =
      deriv (fun s ↦ L (nodePostActivation σ W b x (Function.update 0 k s))) 0 := by
  rw [(hasDerivAt_nodePerturbation_bias L σ W b x k hσ hL).deriv,
    (hasDerivAt_nodePerturbation_pert L σ W b x k hσ hL).deriv]

/-- Single-instance node perturbation chain rule for weight parameters:
`∂ρ_t / ∂w_{k,j} = (∂ρ_t / ∂θ_k) * x_j` at `Θ = 0`. -/
theorem nodePerturbation_weight_deriv {m n : ℕ} (L : (Fin n → ℝ) → ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ) (k : Fin n) (j : Fin m)
    (hσ : DifferentiableAt ℝ σ ((W.mulVec x + b) k))
    (hL : DifferentiableAt ℝ L (nodePostActivation σ W b x 0)) :
    deriv (fun s ↦ L (nodePostActivation σ
        (Matrix.updateRow W k (Function.update (W k) j s)) b x 0)) (W k j) =
      deriv (fun s ↦ L (nodePostActivation σ W b x (Function.update 0 k s))) 0 * x j := by
  rw [(hasDerivAt_nodePerturbation_weight L σ W b x k j hσ hL).deriv,
    (hasDerivAt_nodePerturbation_pert L σ W b x k hσ hL).deriv]

/-- Empirical-loss node perturbation chain rule for bias parameters:
`∂C / ∂b_k = ∂C / ∂θ_k` at `Θ = 0`. -/
theorem nodePerturbation_empiricalLoss_bias_deriv {T m n : ℕ} {X Y : Type*}
    (ρ : Y → Y → ℝ) (pre : X → Fin m → ℝ) (post : (Fin n → ℝ) → Y)
    (σ : ℝ → ℝ) (x : Fin T → X) (y : Fin T → Y)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (k : Fin n)
    (hσ : ∀ t : Fin T, DifferentiableAt ℝ σ ((W.mulVec (pre (x t)) + b) k))
    (hL : ∀ t : Fin T, DifferentiableAt ℝ (fun z ↦ ρ (post z) (y t))
      (nodePostActivation σ W b (pre (x t)) 0)) :
    let f : X → Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ) → (Fin n → ℝ) → Y :=
      fun xt Wb Θ ↦ post (nodePostActivation σ Wb.1 Wb.2 (pre xt) Θ)
    deriv (fun s ↦ empiricalLoss ρ f x y (W, Function.update b k s) 0) (b k) =
      deriv (fun s ↦ empiricalLoss ρ f x y (W, b) (Function.update 0 k s)) 0 := by
  intro f
  have hbias : HasDerivAt (fun s ↦ empiricalLoss ρ f x y (W, Function.update b k s) 0)
      ((1 / (T : ℝ)) * ∑ t : Fin T,
        fderiv ℝ (fun z ↦ ρ (post z) (y t)) (nodePostActivation σ W b (pre (x t)) 0)
          ((deriv σ ((W.mulVec (pre (x t)) + b) k)) • Pi.single k (1 : ℝ))) (b k) := by
    have hsum := HasDerivAt.fun_sum fun t (_ : t ∈ Finset.univ) ↦
      hasDerivAt_nodePerturbation_bias (fun z ↦ ρ (post z) (y t)) σ W b (pre (x t)) k
        (hσ t) (hL t)
    simpa [f, empiricalLoss_apply] using hsum.const_mul (1 / (T : ℝ))
  have hpert : HasDerivAt (fun s ↦ empiricalLoss ρ f x y (W, b) (Function.update 0 k s))
      ((1 / (T : ℝ)) * ∑ t : Fin T,
        fderiv ℝ (fun z ↦ ρ (post z) (y t)) (nodePostActivation σ W b (pre (x t)) 0)
          ((deriv σ ((W.mulVec (pre (x t)) + b) k)) • Pi.single k (1 : ℝ))) 0 := by
    have hsum := HasDerivAt.fun_sum fun t (_ : t ∈ Finset.univ) ↦
      hasDerivAt_nodePerturbation_pert (fun z ↦ ρ (post z) (y t)) σ W b (pre (x t)) k
        (hσ t) (hL t)
    simpa [f, empiricalLoss_apply] using hsum.const_mul (1 / (T : ℝ))
  rw [hbias.deriv, hpert.deriv]

/-- Empirical-loss node perturbation chain rule for weight parameters:
`∂C / ∂w_{k,j} = (1 / T) * ∑ t, (∂ρ_t / ∂θ_k) * x^{(ℓ)}_{t,j}` at `Θ = 0`. -/
theorem nodePerturbation_empiricalLoss_weight_deriv {T m n : ℕ} {X Y : Type*}
    (ρ : Y → Y → ℝ) (pre : X → Fin m → ℝ) (post : (Fin n → ℝ) → Y)
    (σ : ℝ → ℝ) (x : Fin T → X) (y : Fin T → Y)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (k : Fin n) (j : Fin m)
    (hσ : ∀ t : Fin T, DifferentiableAt ℝ σ ((W.mulVec (pre (x t)) + b) k))
    (hL : ∀ t : Fin T, DifferentiableAt ℝ (fun z ↦ ρ (post z) (y t))
      (nodePostActivation σ W b (pre (x t)) 0)) :
    let f : X → Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ) → (Fin n → ℝ) → Y :=
      fun xt Wb Θ ↦ post (nodePostActivation σ Wb.1 Wb.2 (pre xt) Θ)
    deriv (fun s ↦ empiricalLoss ρ f x y
        (Matrix.updateRow W k (Function.update (W k) j s), b) 0) (W k j) =
      (1 / (T : ℝ)) * ∑ t : Fin T,
        deriv (fun s ↦ ρ (f (x t) (W, b) (Function.update 0 k s)) (y t)) 0 * pre (x t) j := by
  intro f
  have hwt : HasDerivAt (fun s ↦ empiricalLoss ρ f x y
        (Matrix.updateRow W k (Function.update (W k) j s), b) 0)
      ((1 / (T : ℝ)) * ∑ t : Fin T,
        fderiv ℝ (fun z ↦ ρ (post z) (y t)) (nodePostActivation σ W b (pre (x t)) 0)
          ((deriv σ ((W.mulVec (pre (x t)) + b) k)) • Pi.single k (1 : ℝ)) *
          pre (x t) j) (W k j) := by
    have hsum := HasDerivAt.fun_sum fun t (_ : t ∈ Finset.univ) ↦
      hasDerivAt_nodePerturbation_weight (fun z ↦ ρ (post z) (y t)) σ W b (pre (x t)) k j
        (hσ t) (hL t)
    simpa [f, empiricalLoss_apply] using hsum.const_mul (1 / (T : ℝ))
  rw [hwt.deriv]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hpert := hasDerivAt_nodePerturbation_pert (fun z ↦ ρ (post z) (y t)) σ W b (pre (x t)) k
    (hσ t) (hL t)
  rw [show (fun s ↦ ρ (f (x t) (W, b) (Function.update 0 k s)) (y t)) =
      fun s ↦ (fun z ↦ ρ (post z) (y t))
        (nodePostActivation σ W b (pre (x t)) (Function.update 0 k s)) from rfl, hpert.deriv]

/-! ### Multi-Layer `ANNChain` Node Perturbation and Concrete Witness -/

/-- Concatenate two compatible `NeuralNetwork.ANNChain`s with an intermediate activation layer. -/
def appendChainWithAct : {dIn m dOut : ℕ} →
    NeuralNetwork.ANNChain dIn m → NeuralNetwork.ANNChain m dOut →
    NeuralNetwork.ANNChain dIn dOut
  | _, _, _, .single head, postChain => .cons head postChain
  | _, _, _, .cons head tail, postChain => .cons head (appendChainWithAct tail postChain)

/-- Realization of `appendChainWithAct preChain postChain`. -/
@[simp, grind =]
theorem realize_appendChainWithAct {dIn m dOut : ℕ}
    (preChain : NeuralNetwork.ANNChain dIn m) (postChain : NeuralNetwork.ANNChain m dOut)
    (σ : ℝ → ℝ) (x : Fin dIn → ℝ) :
    (appendChainWithAct preChain postChain).realize σ x =
      postChain.realize σ (NeuralNetwork.multidimAct σ (preChain.realize σ x)) := by
  induction preChain with
  | single head => rfl
  | cons head tail ih =>
    simp only [appendChainWithAct, NeuralNetwork.ANNChain.realize_cons]
    exact ih postChain (NeuralNetwork.multidimAct σ (head.eval x))

/-- Single-instance loss of a multi-layer `ANNChain` split around a perturbed hidden layer. -/
def splitChainPerturbedLoss {dIn m n dOut : ℕ}
    (ρ : (Fin dOut → ℝ) → (Fin dOut → ℝ) → ℝ) (σ : ℝ → ℝ)
    (preChain : NeuralNetwork.ANNChain dIn m) (layer : NeuralNetwork.AffineLayer m n)
    (postChain : NeuralNetwork.ANNChain n dOut)
    (x₀ : Fin dIn → ℝ) (y₀ : Fin dOut → ℝ) (Θ : Fin n → ℝ) : ℝ :=
  let xLayer := NeuralNetwork.multidimAct σ (preChain.realize σ x₀)
  let xNext := nodePostActivation σ layer.weight layer.bias xLayer Θ
  ρ (postChain.realize σ xNext) y₀

/-- Definitional unfolding of `splitChainPerturbedLoss`. -/
lemma splitChainPerturbedLoss_def {dIn m n dOut : ℕ}
    (ρ : (Fin dOut → ℝ) → (Fin dOut → ℝ) → ℝ) (σ : ℝ → ℝ)
    (preChain : NeuralNetwork.ANNChain dIn m) (layer : NeuralNetwork.AffineLayer m n)
    (postChain : NeuralNetwork.ANNChain n dOut)
    (x₀ : Fin dIn → ℝ) (y₀ : Fin dOut → ℝ) (Θ : Fin n → ℝ) :
    splitChainPerturbedLoss ρ σ preChain layer postChain x₀ y₀ Θ =
      ρ (postChain.realize σ (nodePostActivation σ layer.weight layer.bias
        (NeuralNetwork.multidimAct σ (preChain.realize σ x₀)) Θ)) y₀ :=
  rfl

/-- Pointwise evaluation formula for `splitChainPerturbedLoss`. -/
@[simp, grind =]
lemma splitChainPerturbedLoss_apply {dIn m n dOut : ℕ}
    (ρ : (Fin dOut → ℝ) → (Fin dOut → ℝ) → ℝ) (σ : ℝ → ℝ)
    (preChain : NeuralNetwork.ANNChain dIn m) (layer : NeuralNetwork.AffineLayer m n)
    (postChain : NeuralNetwork.ANNChain n dOut)
    (x₀ : Fin dIn → ℝ) (y₀ : Fin dOut → ℝ) (Θ : Fin n → ℝ) :
    splitChainPerturbedLoss ρ σ preChain layer postChain x₀ y₀ Θ =
      ρ (postChain.realize σ (nodePostActivation σ layer.weight layer.bias
        (NeuralNetwork.multidimAct σ (preChain.realize σ x₀)) Θ)) y₀ :=
  rfl

/-- At `Θ = 0`, `splitChainPerturbedLoss` equals the assembled `ANNChain` loss. -/
theorem splitChainPerturbedLoss_zero {dIn m n dOut : ℕ}
    (ρ : (Fin dOut → ℝ) → (Fin dOut → ℝ) → ℝ) (σ : ℝ → ℝ)
    (preChain : NeuralNetwork.ANNChain dIn m) (layer : NeuralNetwork.AffineLayer m n)
    (postChain : NeuralNetwork.ANNChain n dOut)
    (x₀ : Fin dIn → ℝ) (y₀ : Fin dOut → ℝ) :
    splitChainPerturbedLoss ρ σ preChain layer postChain x₀ y₀ 0 =
      ρ ((appendChainWithAct preChain (.cons layer postChain)).realize σ x₀) y₀ := by
  simp [splitChainPerturbedLoss, NeuralNetwork.AffineLayer.eval_def]

private lemma differentiable_affineLayer_eval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    Differentiable ℝ L.eval := by
  refine differentiable_pi.mpr fun i ↦ ?_
  change Differentiable ℝ fun x : Fin m → ℝ ↦ (∑ j : Fin m, L.weight i j * x j) + L.bias i
  fun_prop

private lemma differentiable_multidimAct {d : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) :
    Differentiable ℝ (NeuralNetwork.multidimAct σ (d := d)) :=
  differentiable_pi.mpr fun i ↦ hσ.comp (differentiable_apply i)

/-- Every `ANNChain` with a differentiable activation `σ` has a differentiable realization. -/
theorem differentiable_annChain_realize {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) :
    Differentiable ℝ (c.realize σ) := by
  induction c with
  | single L => exact differentiable_affineLayer_eval L
  | cons head tail ih =>
    exact ih.comp ((differentiable_multidimAct hσ).comp (differentiable_affineLayer_eval head))

/-- Multi-layer `ANNChain` node perturbation identity for biases: `∂ρ / ∂b_k = ∂ρ / ∂θ_k`. -/
theorem annChain_nodePerturbation_bias_deriv {dIn m n dOut : ℕ}
    (ρ : (Fin dOut → ℝ) → (Fin dOut → ℝ) → ℝ) (σ : ℝ → ℝ)
    (preChain : NeuralNetwork.ANNChain dIn m)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (postChain : NeuralNetwork.ANNChain n dOut)
    (x₀ : Fin dIn → ℝ) (y₀ : Fin dOut → ℝ)
    (hσ : Differentiable ℝ σ)
    (hρ : Differentiable ℝ (fun y ↦ ρ y y₀)) (k : Fin n) :
    deriv (fun s ↦ splitChainPerturbedLoss ρ σ preChain ⟨W, Function.update b k s⟩
        postChain x₀ y₀ 0) (b k) =
      deriv (fun s ↦ splitChainPerturbedLoss ρ σ preChain ⟨W, b⟩
        postChain x₀ y₀ (Function.update 0 k s)) 0 :=
  nodePerturbation_bias_deriv (fun z ↦ ρ (postChain.realize σ z) y₀) σ W b
    (NeuralNetwork.multidimAct σ (preChain.realize σ x₀)) k (hσ _)
    (hρ.comp (differentiable_annChain_realize postChain hσ)).differentiableAt

/-- Multi-layer `ANNChain` node perturbation identity for weights:
`∂ρ / ∂w_{k,j} = (∂ρ / ∂θ_k) * x^{(ℓ)}_j` at `Θ = 0`. -/
theorem annChain_nodePerturbation_weight_deriv {dIn m n dOut : ℕ}
    (ρ : (Fin dOut → ℝ) → (Fin dOut → ℝ) → ℝ) (σ : ℝ → ℝ)
    (preChain : NeuralNetwork.ANNChain dIn m)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (postChain : NeuralNetwork.ANNChain n dOut)
    (x₀ : Fin dIn → ℝ) (y₀ : Fin dOut → ℝ)
    (hσ : Differentiable ℝ σ)
    (hρ : Differentiable ℝ (fun y ↦ ρ y y₀)) (k : Fin n) (j : Fin m) :
    deriv (fun s ↦ splitChainPerturbedLoss ρ σ preChain
        ⟨Matrix.updateRow W k (Function.update (W k) j s), b⟩ postChain x₀ y₀ 0) (W k j) =
      deriv (fun s ↦ splitChainPerturbedLoss ρ σ preChain ⟨W, b⟩
        postChain x₀ y₀ (Function.update 0 k s)) 0 *
        NeuralNetwork.multidimAct σ (preChain.realize σ x₀) j :=
  nodePerturbation_weight_deriv (fun z ↦ ρ (postChain.realize σ z) y₀) σ W b
    (NeuralNetwork.multidimAct σ (preChain.realize σ x₀)) k j (hσ _)
    (hρ.comp (differentiable_annChain_realize postChain hσ)).differentiableAt

/-- Concrete non-vacuity witness for multi-layer `ANNChain` node perturbation using the smooth
logistic sigmoid `σ(t) = (1 + exp(-t))⁻¹` and squared-error loss on a `2 → 2 → 2 → 1` network. -/
theorem exists_nodePerturbation_witness :
    ∃ (ρ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) (σ : ℝ → ℝ)
      (preChain : NeuralNetwork.ANNChain 2 2)
      (W : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
      (postChain : NeuralNetwork.ANNChain 2 1)
      (x₀ : Fin 2 → ℝ) (y₀ : Fin 1 → ℝ),
      Differentiable ℝ σ ∧
      (∀ y₁ y₂, 0 ≤ ρ y₁ y₂) ∧
      deriv (fun s ↦ splitChainPerturbedLoss ρ σ preChain ⟨W, Function.update b 0 s⟩
          postChain x₀ y₀ 0) (b 0) =
        deriv (fun s ↦ splitChainPerturbedLoss ρ σ preChain ⟨W, b⟩
          postChain x₀ y₀ (Function.update 0 0 s)) 0 ∧
      deriv (fun s ↦ splitChainPerturbedLoss ρ σ preChain
          ⟨Matrix.updateRow W 0 (Function.update (W 0) 1 s), b⟩ postChain x₀ y₀ 0) (W 0 1) =
        deriv (fun s ↦ splitChainPerturbedLoss ρ σ preChain ⟨W, b⟩
          postChain x₀ y₀ (Function.update 0 0 s)) 0 *
          NeuralNetwork.multidimAct σ (preChain.realize σ x₀) 1 ∧
      deriv (fun s ↦ splitChainPerturbedLoss ρ σ preChain ⟨W, b⟩
          postChain x₀ y₀ (Function.update 0 0 s)) 0 = 1 / 4 ∧
      deriv (fun s ↦ splitChainPerturbedLoss ρ σ preChain
          ⟨Matrix.updateRow W 0 (Function.update (W 0) 1 s), b⟩ postChain x₀ y₀ 0) (W 0 1) =
        1 / 8 := by
  let ρ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun yHat y ↦ (yHat 0 - y 0) ^ 2
  let σ : ℝ → ℝ := fun t ↦ (1 + Real.exp (-t))⁻¹
  let preChain : NeuralNetwork.ANNChain 2 2 := .single ⟨0, 0⟩
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
  let b : Fin 2 → ℝ := ![-1, 0]
  let postChain : NeuralNetwork.ANNChain 2 1 := .single ⟨Matrix.of ![![1, 0]], 0⟩
  let x₀ : Fin 2 → ℝ := ![1, -1]
  let y₀ : Fin 1 → ℝ := ![0]
  have hσ : Differentiable ℝ σ := fun t ↦
    ((differentiableAt_const 1).add (Real.differentiableAt_exp.comp t
      differentiableAt_id.neg)).inv (by positivity : (1 + Real.exp (-t) : ℝ) ≠ 0)
  have hρ_diff : Differentiable ℝ (fun y ↦ ρ y y₀) := fun y ↦
    ((differentiableAt_apply (0 : Fin 1) y).sub_const (y₀ 0)).pow 2
  have hbias := annChain_nodePerturbation_bias_deriv ρ σ preChain W b postChain x₀ y₀ hσ hρ_diff 0
  have hwt := annChain_nodePerturbation_weight_deriv ρ σ preChain W b postChain x₀ y₀ hσ hρ_diff 0 1
  have hσ_deriv0 : HasDerivAt σ (1 / 4) 0 := by
    have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-1) 0 := by
      simpa using ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_id 0).neg).const_add 1
    convert hexp.inv (by norm_num : (1 + Real.exp (-0) : ℝ) ≠ 0) using 1
    norm_num
  have hxLayer : NeuralNetwork.multidimAct σ (preChain.realize σ x₀) = fun _ ↦ 1 / 2 := by
    ext i; fin_cases i <;> simp [preChain, σ] <;> norm_num
  have hmul0 : (W.mulVec (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) 0 = 1 := by
    simp [W, Matrix.mulVec, dotProduct]; norm_num
  have hpost : ∀ v : Fin 2 → ℝ, postChain.realize σ v 0 = v 0 := fun v ↦ by
    simp [postChain, Matrix.mulVec, dotProduct]
  have hpert_slice : (fun s : ℝ ↦ splitChainPerturbedLoss ρ σ preChain ⟨W, b⟩
      postChain x₀ y₀ (Function.update 0 0 s)) = fun s ↦ (σ s) ^ 2 := by
    ext s
    rw [splitChainPerturbedLoss_apply, hxLayer]
    dsimp only [ρ, y₀]
    rw [hpost, nodePostActivation_apply, hmul0]
    simp [b]
  have hpert_deriv : deriv (fun s ↦ splitChainPerturbedLoss ρ σ preChain ⟨W, b⟩
      postChain x₀ y₀ (Function.update 0 0 s)) 0 = 1 / 4 := by
    rw [hpert_slice]
    have hsq : HasDerivAt (fun s ↦ (σ s) ^ 2) (2 * σ 0 ^ 1 * (1 / 4)) 0 := hσ_deriv0.pow 2
    rw [hsq.deriv]
    norm_num [σ]
  refine ⟨ρ, σ, preChain, W, b, postChain, x₀, y₀, hσ, fun _ _ ↦ sq_nonneg _,
    hbias, hwt, hpert_deriv, ?_⟩
  rw [hwt, hpert_deriv, hxLayer]
  norm_num

end NodePerturbation

/-! ### Benchmark CNN + Dense Architecture Parameter and Activation Counts -/

section BenchmarkArchitecture

/-- Parameter count `kH * kW * cIn * cOut + cOut` of a 2D convolutional layer. -/
def conv2dParamCount (kH kW cIn cOut : ℕ) : ℕ :=
  kH * kW * cIn * cOut + cOut

/-- Activation count `height * width * cOut` of a 2D convolutional feature map. -/
def conv2dActCount (height width cOut : ℕ) : ℕ :=
  height * width * cOut

/-- Parameter count `inDim * outDim + outDim` of a dense layer via `AffineLayer.paramCount`. -/
def denseLayerParamCount (inDim outDim : ℕ) : ℕ :=
  (⟨0, 0⟩ : NeuralNetwork.AffineLayer inDim outDim).paramCount

/-- Closed-form arithmetic formula `inDim * outDim + outDim` for `denseLayerParamCount`. -/
@[simp, grind =]
theorem denseLayerParamCount_eq (inDim outDim : ℕ) :
    denseLayerParamCount inDim outDim = inDim * outDim + outDim := by
  simp [denseLayerParamCount]
  ring

/-- Per-layer trainable parameter count for the 12-layer CNN+Dense benchmark network of base
width `d` (`Fin 12` indexed `0..11` for layers `1..12`, with `0` for MaxPool layers `3, 6, 9`). -/
def cnnDenseLayerParams (d : ℕ) (l : Fin 12) : ℕ :=
  match l.val with
  | 0 => conv2dParamCount 3 3 1 d
  | 1 => conv2dParamCount 3 3 d d
  | 2 => 0
  | 3 => conv2dParamCount 3 3 d (2 * d)
  | 4 => conv2dParamCount 3 3 (2 * d) (2 * d)
  | 5 => 0
  | 6 => conv2dParamCount 3 3 (2 * d) (4 * d)
  | 7 => conv2dParamCount 3 3 (4 * d) (4 * d)
  | 8 => 0
  | 9 => denseLayerParamCount (36 * d) (4 * d)
  | 10 => denseLayerParamCount (4 * d) (4 * d)
  | _ => denseLayerParamCount (4 * d) 10

/-- Per-layer activation count for the 12-layer CNN+Dense benchmark network of base width `d`
on `28 × 28` inputs (`Fin 12` indexed `0..11` for layers `1..12`, with `0` for MaxPool). -/
def cnnDenseLayerActs (d : ℕ) (l : Fin 12) : ℕ :=
  match l.val with
  | 0 => conv2dActCount 28 28 d
  | 1 => conv2dActCount 28 28 d
  | 2 => 0
  | 3 => conv2dActCount 14 14 (2 * d)
  | 4 => conv2dActCount 14 14 (2 * d)
  | 5 => 0
  | 6 => conv2dActCount 7 7 (4 * d)
  | 7 => conv2dActCount 7 7 (4 * d)
  | 8 => 0
  | 9 => 4 * d
  | 10 => 4 * d
  | _ => 10

/-- Total number of trainable parameters in the 12-layer CNN+Dense benchmark network. -/
def cnnDenseTotalParams (d : ℕ) : ℕ := ∑ l : Fin 12, cnnDenseLayerParams d l

/-- Definitional unfolding of `cnnDenseTotalParams`. -/
lemma cnnDenseTotalParams_def (d : ℕ) :
    cnnDenseTotalParams d = ∑ l : Fin 12, cnnDenseLayerParams d l := rfl

/-- Total number of activations (nodes) in the 12-layer CNN+Dense benchmark network. -/
def cnnDenseTotalActs (d : ℕ) : ℕ := ∑ l : Fin 12, cnnDenseLayerActs d l

/-- Definitional unfolding of `cnnDenseTotalActs`. -/
lemma cnnDenseTotalActs_def (d : ℕ) :
    cnnDenseTotalActs d = ∑ l : Fin 12, cnnDenseLayerActs d l := rfl

/-- Exact closed-form quadratic polynomial `439 * d² + 71 * d + 10` for total parameters. -/
theorem cnnDenseTotalParams_eq (d : ℕ) :
    cnnDenseTotalParams d = 439 * d ^ 2 + 71 * d + 10 := by
  simp only [cnnDenseTotalParams, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ,
    Fin.val_zero, cnnDenseLayerParams, conv2dParamCount, denseLayerParamCount_eq]
  ring

/-- Exact closed-form linear polynomial `2752 * d + 10` for total activations (nodes). -/
theorem cnnDenseTotalActs_eq (d : ℕ) :
    cnnDenseTotalActs d = 2752 * d + 10 := by
  simp only [cnnDenseTotalActs, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ,
    Fin.val_zero, cnnDenseLayerActs, conv2dActCount]
  ring

/-- Benchmark parameter count at base channel width `d = 48`: `1,014,874` parameters. -/
theorem cnnDenseTotalParams_48 : cnnDenseTotalParams 48 = 1014874 := by
  rw [cnnDenseTotalParams_eq]
  norm_num

/-- Benchmark activation (node) count at base channel width `d = 48`: `132,106` activations. -/
theorem cnnDenseTotalActs_48 : cnnDenseTotalActs 48 = 132106 := by rw [cnnDenseTotalActs_eq]

/-- In convolutional layer 1, activations (`784 * d`) exceed parameters (`10 * d`) for `d ≥ 1`. -/
theorem cnnDenseLayer1Acts_gt_params {d : ℕ} (hd : 1 ≤ d) :
    cnnDenseLayerParams d 0 < cnnDenseLayerActs d 0 := by
  simp only [cnnDenseLayerParams, cnnDenseLayerActs, Fin.val_zero, conv2dParamCount, conv2dActCount]
  omega

end BenchmarkArchitecture

end Papers.arxiv_2501_15403
