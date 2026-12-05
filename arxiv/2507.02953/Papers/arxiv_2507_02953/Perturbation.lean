module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Shamrai, "Closed-Form Robustness
   Bounds for Second-Order Pruning of Neural Controller Policies", arXiv:2507.02953 (v1),
   https://arxiv.org/abs/2507.02953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.RademacherNorm
public import Papers.arxiv_2507_02953.PruningSetup

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Analytic Background, Activation Regularity, and Single-Layer Pruning Robustness

Formalizes Section 3 (`sec:background`) and the activation non-expansiveness and single-layer
perturbation robustness results of Section 4 (`sec:results`) of Maksym Shamrai, *Closed-Form
Robustness Bounds for Second-Order Pruning of Neural Controller Policies* (`arXiv:2507.02953v1`),
under standard Lean axioms:

1. **Global Lipschitz continuity and Rademacher's theorem (`def:lipschitz`, `thm:rademacher`)**:
   `IsGlobalLipschitz`, `minimalLipschitzConst`, `minimalELipschitzConst`,
   `minimalLipschitzConst_le_iff`, `dist_le_minimalLipschitzConst_mul`,
   `rademacher_ae_differentiableAt`, `rademacher_eLipschitzConst_eq_essSup`,
   `rademacher_lipschitzConst_eq_essSup`.
2. **Lipschitz multilayer perceptrons (`def:mlp`, `prop:mlp-lip`)**: `IsUnitLipschitzActivations`,
   `IsReLUTypeActivations`, `mlp_lipschitzWith`, `mlp_lipschitzConst_le`.
3. **Non-expansiveness of ReLU-type activations (`prop:nonexpansive-activ`)**:
   `componentwise_nonexpansive`, `relu_isReLUType`, `leakyRelu_isReLUType`, `prelu_isReLUType`,
   `elu_isReLUType`, `gelu_componentwise_nonexpansive`.
4. **Single-layer OBD weight perturbation and robustness (`thm:robust`)**: `perturbLayer`,
   `perturbLayer_def`, `perturbLayer_apply_self`, `perturbLayer_apply_ne`, `layerSensitivity`,
   `layerSensitivity_def`, `layerSensitivity_nonneg`, `singleLayer_robustness_bound`,
   `l2_opNorm_single`, `singleWeight_zeroEntry_robustness_bound`.

## Source correspondence

`main.tex` (`sec:background`, `sec:results`):
* `def:lipschitz`: `IsGlobalLipschitz`, `isGlobalLipschitz_def`, `minimalLipschitzConst`,
  `minimalLipschitzConst_def`, `minimalELipschitzConst`, `minimalELipschitzConst_def`,
  `minimalLipschitzConst_le_iff`, `dist_le_minimalLipschitzConst_mul`.
* `thm:rademacher`: `rademacher_ae_differentiableAt`, `rademacher_eLipschitzConst_eq_essSup`,
  `rademacher_lipschitzConst_eq_essSup`.
* `def:mlp`, `prop:mlp-lip`: `IsUnitLipschitzActivations`, `isUnitLipschitzActivations_def`,
  `IsReLUTypeActivations`, `isReLUTypeActivations_def`, `mlp_lipschitzWith`,
  `mlp_lipschitzConst_le`.
* `prop:nonexpansive-activ` & activation examples: `componentwise_nonexpansive`,
  `relu_isReLUType`, `leakyRelu_isReLUType`, `prelu_isReLUType`, `elu_isReLUType`,
  `gelu_componentwise_nonexpansive`.
* `thm:robust` (state-dependent): `perturbLayer`, `perturbLayer_def`, `perturbLayer_apply_self`,
  `perturbLayer_apply_ne`, `layerSensitivity`, `layerSensitivity_def`, `layerSensitivity_nonneg`,
  `singleLayer_robustness_bound`, `l2_opNorm_single`, `singleWeight_zeroEntry_robustness_bound`.

## Formalization notes

See `Papers/arxiv_2507_02953/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
and `Counterexamples.lean` regarding the max-formula ELU expression and global `1`-Lipschitzness
of GELU in `sec:results`.
-/

public section

namespace Papers.arxiv_2507_02953

open Filter LipschitzNorm Matrix MeasureTheory Metric NeuralNetwork Set
open scoped ENNReal NNReal Matrix.Norms.L2Operator

/-! ### 1. Background: Global Lipschitz Continuity and Rademacher's Theorem -/

section Background

/-- Global `K`-Lipschitz continuity for maps between finite-dimensional Euclidean spaces. -/
@[expose] def IsGlobalLipschitz {n m : ℕ} (K : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  LipschitzWith K f

/-- Definitional unfolding of `IsGlobalLipschitz`. -/
theorem isGlobalLipschitz_def {n m : ℕ} (K : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsGlobalLipschitz K f ↔ LipschitzWith K f :=
  Iff.rfl

/-- Real-valued minimal global Lipschitz constant `L(f)` (totalized to `0` if `f` is not
globally Lipschitz). -/
@[expose] noncomputable def minimalLipschitzConst {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  lipschitzConst f

/-- Definitional unfolding of `minimalLipschitzConst`. -/
theorem minimalLipschitzConst_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    minimalLipschitzConst f = lipschitzConst f :=
  rfl

/-- Extended-nonnegative-real minimal global Lipschitz constant of `f`. -/
@[expose] noncomputable def minimalELipschitzConst {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  eLipschitzConst f

/-- Definitional unfolding of `minimalELipschitzConst`. -/
theorem minimalELipschitzConst_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    minimalELipschitzConst f = eLipschitzConst f :=
  rfl

/-- Order characterization of `minimalLipschitzConst` for globally Lipschitz maps. -/
theorem minimalLipschitzConst_le_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ∃ K : ℝ≥0, IsGlobalLipschitz K f) {C : ℝ} (hC : 0 ≤ C) :
    minimalLipschitzConst f ≤ C ↔ ∀ x y, dist (f x) (f y) ≤ C * dist x y :=
  lipschitzConst_le_iff hf hC

/-- Distance bound in terms of `minimalLipschitzConst` for globally Lipschitz maps. -/
theorem dist_le_minimalLipschitzConst_mul {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ∃ K : ℝ≥0, IsGlobalLipschitz K f)
    (x y : EuclideanSpace ℝ (Fin n)) :
    dist (f x) (f y) ≤ minimalLipschitzConst f * dist x y :=
  dist_le_lipschitzConst_mul hf x y

/-- Rademacher's theorem: every locally Lipschitz map between Euclidean spaces is Fréchet
differentiable almost everywhere with respect to Lebesgue measure. -/
theorem rademacher_ae_differentiableAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂MeasureTheory.volume, DifferentiableAt ℝ f x :=
  hf.ae_differentiableAt

/-- Essential-supremum Rademacher theorem in `ℝ≥0∞`: `minimalELipschitzConst f` equals the
essential supremum of `(‖fderiv ℝ f x‖₊ : ℝ≥0∞)` with respect to Lebesgue measure. -/
theorem rademacher_eLipschitzConst_eq_essSup {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : LocallyLipschitz f) :
    minimalELipschitzConst f =
      essSup (fun x ↦ (‖fderiv ℝ f x‖₊ : ℝ≥0∞)) MeasureTheory.volume :=
  euclidean_eLipschitzConst_eq_essSup_nnnorm_fderiv hf

/-- Essential-supremum Rademacher theorem in `ℝ`: for any globally Lipschitz map `f`,
`minimalLipschitzConst f` equals `(essSup (fun x ↦ (‖fderiv ℝ f x‖₊ : ℝ≥0∞)) volume).toReal`. -/
theorem rademacher_lipschitzConst_eq_essSup {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ∃ K : ℝ≥0, IsGlobalLipschitz K f) :
    minimalLipschitzConst f =
      (essSup (fun x ↦ (‖fderiv ℝ f x‖₊ : ℝ≥0∞)) MeasureTheory.volume).toReal :=
  euclidean_lipschitzConst_eq_essSup_fderiv hf

end Background

/-! ### 2. Lipschitz Multilayer Perceptrons and Spectral-Norm Lipschitz Bound -/

section LipschitzMLP

/-- Predicate asserting that every layer activation of a Euclidean MLP is globally `1`-Lipschitz.
-/
@[expose] def IsUnitLipschitzActivations {L : ℕ} (M : EuclideanMLP L) : Prop :=
  ∀ ℓ, LipschitzWith 1 (M.activation ℓ)

/-- Definitional unfolding of `IsUnitLipschitzActivations`. -/
theorem isUnitLipschitzActivations_def {L : ℕ} (M : EuclideanMLP L) :
    IsUnitLipschitzActivations M ↔ ∀ ℓ, LipschitzWith 1 (M.activation ℓ) :=
  Iff.rfl

/-- Predicate asserting that every layer activation of a Euclidean MLP is of ReLU type: it
vanishes at `0` and is globally `1`-Lipschitz. -/
@[expose] def IsReLUTypeActivations {L : ℕ} (M : EuclideanMLP L) : Prop :=
  (∀ ℓ, M.activation ℓ 0 = 0) ∧ (∀ ℓ, LipschitzWith 1 (M.activation ℓ))

/-- Definitional unfolding of `IsReLUTypeActivations`. -/
theorem isReLUTypeActivations_def {L : ℕ} (M : EuclideanMLP L) :
    IsReLUTypeActivations M ↔
      (∀ ℓ, M.activation ℓ 0 = 0) ∧ (∀ ℓ, LipschitzWith 1 (M.activation ℓ)) :=
  Iff.rfl

/-- Spectral-norm global `LipschitzWith` bound for a Euclidean MLP with `1`-Lipschitz activations.
-/
theorem mlp_lipschitzWith {L : ℕ} (M : EuclideanMLP L)
    (hact : IsUnitLipschitzActivations M) (θ : M.Params) :
    LipschitzWith (∏ ℓ : Fin L, ‖(θ ℓ).1‖₊) (M.eval θ) :=
  M.lipschitzWith_eval θ hact

/-- Spectral-norm upper bound on the minimal global Lipschitz constant
`minimalLipschitzConst (M.eval θ)`. -/
theorem mlp_lipschitzConst_le {L : ℕ} (M : EuclideanMLP L)
    (hact : IsUnitLipschitzActivations M) (θ : M.Params) :
    minimalLipschitzConst (M.eval θ) ≤ ∏ ℓ : Fin L, ‖(θ ℓ).1‖ := by
  have hle := lipschitzConst_le_of_lipschitzWith (mlp_lipschitzWith M hact θ)
  have hcoe : ((∏ ℓ : Fin L, ‖(θ ℓ).1‖₊ : ℝ≥0) : ℝ) = ∏ ℓ : Fin L, ‖(θ ℓ).1‖ := by
    rw [NNReal.coe_prod]
    exact Finset.prod_congr rfl fun ℓ _ ↦ coe_nnNorm (θ ℓ).1
  exact hle.trans_eq hcoe

end LipschitzMLP

/-! ### 3. Non-Expansiveness of ReLU-Type Activations (`prop:nonexpansive-activ`) -/

section NonexpansiveActivations

/-- Any scalar activation vanishing at `0` and globally `1`-Lipschitz induces a norm-non-expansive
componentwise map on `EuclideanSpace`. -/
theorem componentwise_nonexpansive {n : ℕ} {φ : ℝ → ℝ} (h0 : φ 0 = 0)
    (hφ : LipschitzWith 1 φ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖EuclideanSpace.compMap φ x‖ ≤ ‖x‖ :=
  EuclideanSpace.norm_compMap_le h0 hφ x

/-- A Euclidean MLP with `Real.relu` at every layer satisfies `IsReLUTypeActivations`. -/
theorem relu_isReLUType {L : ℕ} (width : Fin (L + 1) → ℕ) :
    IsReLUTypeActivations ⟨width, fun _ ↦ Real.relu⟩ :=
  ⟨fun _ ↦ Real.relu_zero, fun _ ↦ Real.lipschitzWith_relu⟩

/-- A Euclidean MLP with `Real.leakyRelu α` (`0 ≤ α ≤ 1`) at every layer satisfies
`IsReLUTypeActivations`. -/
theorem leakyRelu_isReLUType {L : ℕ} (width : Fin (L + 1) → ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsReLUTypeActivations ⟨width, fun _ ↦ Real.leakyRelu α⟩ :=
  ⟨fun _ ↦ Real.leakyRelu_zero α, fun _ ↦ Real.lipschitzWith_one_leakyRelu hα0 hα1⟩

/-- A Euclidean MLP with per-layer parametric ReLU `Real.leakyRelu (α ℓ)` (`0 ≤ α ℓ ≤ 1`)
satisfies `IsReLUTypeActivations`. -/
theorem prelu_isReLUType {L : ℕ} (width : Fin (L + 1) → ℕ) {α : Fin L → ℝ}
    (hα0 : ∀ ℓ, 0 ≤ α ℓ) (hα1 : ∀ ℓ, α ℓ ≤ 1) :
    IsReLUTypeActivations ⟨width, fun ℓ ↦ Real.leakyRelu (α ℓ)⟩ :=
  ⟨fun ℓ ↦ Real.leakyRelu_zero (α ℓ), fun ℓ ↦ Real.lipschitzWith_one_leakyRelu (hα0 ℓ) (hα1 ℓ)⟩

/-- A Euclidean MLP with `Real.elu α` (`0 ≤ α ≤ 1`) at every layer satisfies
`IsReLUTypeActivations`. -/
theorem elu_isReLUType {L : ℕ} (width : Fin (L + 1) → ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsReLUTypeActivations ⟨width, fun _ ↦ Real.elu α⟩ :=
  ⟨fun _ ↦ Real.elu_zero α, fun _ ↦ Real.lipschitzWith_one_elu hα0 hα1⟩

/-- Coordinatewise `Real.gelu` is norm-non-expansive on `EuclideanSpace`. -/
theorem gelu_componentwise_nonexpansive {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖EuclideanSpace.compMap Real.gelu x‖ ≤ ‖x‖ :=
  EuclideanSpace.norm_compMap_gelu_le x

end NonexpansiveActivations

/-! ### 4. Single-Layer Weight Perturbation and Robustness Bound (`thm:robust`) -/

section SingleLayerPerturbation

variable {L : ℕ}

/-- Perturbs layer `k` of `θ : M.Params` by adding `δW` to `(θ k).1`, leaving all other weight
matrices and all bias vectors unchanged. -/
@[expose] def perturbLayer (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (δW : Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ) : M.Params :=
  fun ℓ ↦ if h : ℓ = k then ((θ ℓ).1 + h ▸ δW, (θ ℓ).2) else θ ℓ

/-- Definitional unfolding of `perturbLayer`. -/
theorem perturbLayer_def (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (δW : Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ) :
    perturbLayer M θ k δW =
      fun ℓ ↦ if h : ℓ = k then ((θ ℓ).1 + h ▸ δW, (θ ℓ).2) else θ ℓ :=
  rfl

/-- Evaluating `perturbLayer` at the perturbed layer `k` adds `δW` to `(θ k).1`. -/
@[simp]
theorem perturbLayer_apply_self (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (δW : Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ) :
    perturbLayer M θ k δW k = ((θ k).1 + δW, (θ k).2) := by
  simp [perturbLayer]

/-- Evaluating `perturbLayer` at any layer `ℓ ≠ k` returns `θ ℓ` unchanged. -/
@[simp]
theorem perturbLayer_apply_ne (M : EuclideanMLP L) (θ : M.Params) {k ℓ : Fin L}
    (h : ℓ ≠ k) (δW : Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ) :
    perturbLayer M θ k δW ℓ = θ ℓ := by
  simp [perturbLayer, h]

/-- Layerwise spectral-norm sensitivity factor `C_k(s)` at layer `k` and input `s`:
`‖s‖ ∏_{ℓ ≠ k} ‖W_ℓ‖ + ∑_{i < k} (∏_{i < ℓ, ℓ ≠ k} ‖W_ℓ‖) ‖b_i‖`. -/
@[expose] noncomputable def layerSensitivity (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) : ℝ :=
  ‖s‖ * (∏ ℓ ∈ Finset.univ.erase k, ‖(θ ℓ).1‖) +
    ∑ i ∈ Finset.univ.filter (· < k),
      (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), ‖(θ ℓ).1‖) * ‖(θ i).2‖

/-- Definitional unfolding of `layerSensitivity`. -/
theorem layerSensitivity_def (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    layerSensitivity M θ k s =
      ‖s‖ * (∏ ℓ ∈ Finset.univ.erase k, ‖(θ ℓ).1‖) +
        ∑ i ∈ Finset.univ.filter (· < k),
          (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), ‖(θ ℓ).1‖) * ‖(θ i).2‖ :=
  rfl

/-- `layerSensitivity` is always nonnegative. -/
theorem layerSensitivity_nonneg (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    0 ≤ layerSensitivity M θ k s := by
  rw [layerSensitivity_def]
  exact add_nonneg
    (mul_nonneg (norm_nonneg s) (Finset.prod_nonneg fun ℓ _ ↦ norm_nonneg (θ ℓ).1))
    (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Finset.prod_nonneg fun ℓ _ ↦ norm_nonneg (θ ℓ).1) (norm_nonneg (θ i).2))

private lemma evalPrefix_eq_of_le_perturbLayer (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (δW : Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) {j : Fin (L + 1)} (hj : j ≤ k.castSucc) :
    M.evalPrefix θ s j = M.evalPrefix (perturbLayer M θ k δW) s j := by
  induction j using Fin.induction with
  | zero => simp
  | succ ℓ ih =>
    have hlt : ℓ < k := Fin.castSucc_lt_castSucc_iff.mp (lt_of_lt_of_le Fin.castSucc_lt_succ hj)
    have hle : ℓ.castSucc ≤ k.castSucc := Fin.castSucc_le_castSucc_iff.mpr hlt.le
    rw [M.evalPrefix_succ, M.evalPrefix_succ, ih hle, perturbLayer_apply_ne M θ hlt.ne δW]

private lemma norm_evalPrefix_le (M : EuclideanMLP L) (θ : M.Params)
    (h0 : ∀ ℓ, M.activation ℓ 0 = 0) (hlip : ∀ ℓ, LipschitzWith 1 (M.activation ℓ))
    (s : EuclideanSpace ℝ (Fin (M.width 0))) (j : Fin (L + 1)) :
    ‖M.evalPrefix θ s j‖ ≤
      ‖s‖ * (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < j), ‖(θ ℓ).1‖) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.castSucc < j),
          (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ i < ℓ ∧ ℓ.castSucc < j), ‖(θ ℓ).1‖) *
            ‖(θ i).2‖ := by
  induction j using Fin.induction with
  | zero =>
    have hempty : Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < 0) = ∅ := by
      ext ℓ
      simp
    rw [hempty]
    simp
  | succ m ih =>
    have hstep : ‖M.evalPrefix θ s m.succ‖ ≤
        ‖(θ m).1‖ * ‖M.evalPrefix θ s m.castSucc‖ + ‖(θ m).2‖ := by
      rw [M.evalPrefix_succ]
      refine (componentwise_nonexpansive (h0 m) (hlip m) _).trans ?_
      refine (norm_add_le _ _).trans ?_
      gcongr
      exact (θ m).1.l2_opNorm_mulVec (M.evalPrefix θ s m.castSucc)
    have hprod_split :
        ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < m.succ), ‖(θ ℓ).1‖ =
          ‖(θ m).1‖ *
            ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < m.castSucc), ‖(θ ℓ).1‖ := by
      have hins : Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < m.succ) =
          insert m (Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < m.castSucc)) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
        exact le_iff_eq_or_lt
      rw [hins, Finset.prod_insert (by simp)]
    have hsum_split :
        ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.castSucc < m.succ),
          (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ i < ℓ ∧ ℓ.castSucc < m.succ), ‖(θ ℓ).1‖) *
            ‖(θ i).2‖ =
        ‖(θ m).1‖ *
          (∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.castSucc < m.castSucc),
            (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ i < ℓ ∧ ℓ.castSucc < m.castSucc),
              ‖(θ ℓ).1‖) * ‖(θ i).2‖) + ‖(θ m).2‖ := by
      have hins : Finset.univ.filter (fun i : Fin L ↦ i.castSucc < m.succ) =
          insert m (Finset.univ.filter (fun i : Fin L ↦ i.castSucc < m.castSucc)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
        exact le_iff_eq_or_lt
      rw [hins, Finset.sum_insert (by simp)]
      have hm_empty :
          Finset.univ.filter (fun ℓ : Fin L ↦ m < ℓ ∧ ℓ.castSucc < m.succ) = ∅ := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and, Fin.castSucc_lt_succ_iff]
        exact fun h1 h2 ↦ absurd (lt_of_lt_of_le h1 h2) (lt_irrefl m)
      rw [hm_empty, Finset.prod_empty, one_mul, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Fin.castSucc_lt_castSucc_iff.mp (Finset.mem_filter.mp hi).2
      have hins_i :
          Finset.univ.filter (fun ℓ : Fin L ↦ i < ℓ ∧ ℓ.castSucc < m.succ) =
            insert m (Finset.univ.filter (fun ℓ : Fin L ↦ i < ℓ ∧ ℓ.castSucc < m.castSucc)) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
        constructor
        · rintro ⟨hiℓ, hℓm⟩
          rcases hℓm.eq_or_lt with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hiℓ, hlt⟩
        · rintro (rfl | ⟨hiℓ, hℓm⟩)
          · exact ⟨him, le_rfl⟩
          · exact ⟨hiℓ, hℓm.le⟩
      rw [hins_i, Finset.prod_insert (by simp), mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left ih (norm_nonneg (θ m).1)
    calc
      ‖M.evalPrefix θ s m.succ‖ ≤
          ‖(θ m).1‖ * ‖M.evalPrefix θ s m.castSucc‖ + ‖(θ m).2‖ := hstep
      _ ≤ ‖(θ m).1‖ * (‖s‖ *
            (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < m.castSucc), ‖(θ ℓ).1‖) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.castSucc < m.castSucc),
              (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ i < ℓ ∧ ℓ.castSucc < m.castSucc),
                ‖(θ ℓ).1‖) * ‖(θ i).2‖) + ‖(θ m).2‖ := by gcongr
      _ = ‖s‖ * (‖(θ m).1‖ *
            ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < m.castSucc), ‖(θ ℓ).1‖) +
          (‖(θ m).1‖ *
            (∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.castSucc < m.castSucc),
              (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ i < ℓ ∧ ℓ.castSucc < m.castSucc),
                ‖(θ ℓ).1‖) * ‖(θ i).2‖) + ‖(θ m).2‖) := by ring
      _ = ‖s‖ * (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < m.succ), ‖(θ ℓ).1‖) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.castSucc < m.succ),
            (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ i < ℓ ∧ ℓ.castSucc < m.succ), ‖(θ ℓ).1‖) *
              ‖(θ i).2‖ := by rw [← hprod_split, ← hsum_split]

private lemma norm_evalPrefix_sub_perturbLayer_ge (M : EuclideanMLP L) (θ : M.Params)
    (hlip : ∀ ℓ, LipschitzWith 1 (M.activation ℓ)) (k : Fin L)
    (δW : Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) (j : Fin (L + 1)) (hj : k.succ ≤ j) :
    ‖M.evalPrefix θ s j - M.evalPrefix (perturbLayer M θ k δW) s j‖ ≤
      (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ k < ℓ ∧ ℓ.castSucc < j), ‖(θ ℓ).1‖) *
        ‖M.evalPrefix θ s k.succ - M.evalPrefix (perturbLayer M θ k δW) s k.succ‖ := by
  induction j using Fin.induction with
  | zero => exact absurd (Fin.le_zero_iff.mp hj) (Fin.succ_ne_zero k)
  | succ m ih =>
    rcases hj.lt_or_eq with hlt | heq
    · have hle : k.succ ≤ m.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hkm : k < m := Fin.succ_le_castSucc_iff.mp hle
      rw [M.evalPrefix_succ, M.evalPrefix_succ, perturbLayer_apply_ne M θ hkm.ne' δW]
      have hstep :
          ‖EuclideanSpace.compMap (M.activation m)
              (WithLp.toLp 2 ((θ m).1 *ᵥ M.evalPrefix θ s m.castSucc) + (θ m).2) -
            EuclideanSpace.compMap (M.activation m)
              (WithLp.toLp 2 ((θ m).1 *ᵥ M.evalPrefix (perturbLayer M θ k δW) s m.castSucc) +
                (θ m).2)‖ ≤
          ‖(θ m).1‖ *
            ‖M.evalPrefix θ s m.castSucc -
              M.evalPrefix (perturbLayer M θ k δW) s m.castSucc‖ := by
        refine (EuclideanSpace.lipschitzWith_compMap (hlip m)).norm_sub_le _ _ |>.trans ?_
        have hsub :
            (WithLp.toLp 2 ((θ m).1 *ᵥ M.evalPrefix θ s m.castSucc) + (θ m).2) -
              (WithLp.toLp 2 ((θ m).1 *ᵥ M.evalPrefix (perturbLayer M θ k δW) s m.castSucc) +
                (θ m).2) =
            WithLp.toLp 2 ((θ m).1 *ᵥ
              (M.evalPrefix θ s m.castSucc -
                M.evalPrefix (perturbLayer M θ k δW) s m.castSucc)) := by
          ext r
          simp [Matrix.mulVec_sub]
        rw [hsub]
        simpa using (θ m).1.l2_opNorm_mulVec
          (M.evalPrefix θ s m.castSucc - M.evalPrefix (perturbLayer M θ k δW) s m.castSucc)
      have hins :
          Finset.univ.filter (fun ℓ : Fin L ↦ k < ℓ ∧ ℓ.castSucc < m.succ) =
            insert m (Finset.univ.filter (fun ℓ : Fin L ↦ k < ℓ ∧ ℓ.castSucc < m.castSucc)) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
        constructor
        · rintro ⟨hkℓ, hℓm⟩
          rcases hℓm.eq_or_lt with rfl | hlt'
          · exact Or.inl rfl
          · exact Or.inr ⟨hkℓ, hlt'⟩
        · rintro (rfl | ⟨hkℓ, hlt'⟩)
          · exact ⟨hkm, le_rfl⟩
          · exact ⟨hkℓ, hlt'.le⟩
      rw [hins, Finset.prod_insert (by simp), mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left (ih hle) (norm_nonneg (θ m).1))
    · rw [← heq]
      have hempty :
          Finset.univ.filter (fun ℓ : Fin L ↦ k < ℓ ∧ ℓ.castSucc < k.succ) = ∅ := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and, Fin.castSucc_lt_succ_iff]
        exact fun h1 h2 ↦ absurd (lt_of_lt_of_le h1 h2) (lt_irrefl k)
      rw [hempty, Finset.prod_empty, one_mul]

/-- **Single-layer OBD pruning robustness bound (state-dependent)**: perturbing weight matrix `W_k`
by `δW` changes the output of a ReLU-type MLP at state `s` by at most
`‖δW‖ * layerSensitivity M θ k s`. -/
theorem singleLayer_robustness_bound (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (k : Fin L)
    (δW : Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    ‖M.eval θ s - M.eval (perturbLayer M θ k δW) s‖ ≤ ‖δW‖ * layerSensitivity M θ k s := by
  let θ' := perturbLayer M θ k δW
  have hprefix_eq : M.evalPrefix θ s k.castSucc = M.evalPrefix θ' s k.castSucc :=
    evalPrefix_eq_of_le_perturbLayer M θ k δW s le_rfl
  have hjump : ‖M.evalPrefix θ s k.succ - M.evalPrefix θ' s k.succ‖ ≤
      ‖δW‖ * ‖M.evalPrefix θ s k.castSucc‖ := by
    rw [M.evalPrefix_succ, M.evalPrefix_succ, ← hprefix_eq]
    dsimp only [θ']
    rw [perturbLayer_apply_self]
    refine (EuclideanSpace.lipschitzWith_compMap (hact.2 k)).norm_sub_le _ _ |>.trans ?_
    have hsub :
        (WithLp.toLp 2 ((θ k).1 *ᵥ M.evalPrefix θ s k.castSucc) + (θ k).2) -
          (WithLp.toLp 2 (((θ k).1 + δW) *ᵥ M.evalPrefix θ s k.castSucc) + (θ k).2) =
        WithLp.toLp 2 ((-δW) *ᵥ M.evalPrefix θ s k.castSucc) := by
      ext r
      simp [Matrix.add_mulVec, Matrix.neg_mulVec]
    rw [hsub]
    simpa using (-δW).l2_opNorm_mulVec (M.evalPrefix θ s k.castSucc)
  have hhk := norm_evalPrefix_le M θ hact.1 hact.2 s k.castSucc
  simp_rw [Fin.castSucc_lt_castSucc_iff] at hhk
  have htail := norm_evalPrefix_sub_perturbLayer_ge M θ hact.2 k δW s (Fin.last L)
    (Fin.le_last k.succ)
  have hlast_filter :
      Finset.univ.filter (fun ℓ : Fin L ↦ k < ℓ ∧ ℓ.castSucc < Fin.last L) =
        Finset.univ.filter (k < ·) := by
    ext ℓ
    simp [Fin.castSucc_lt_last]
  rw [hlast_filter] at htail
  set P_hi : ℝ := ∏ ℓ ∈ Finset.univ.filter (k < ·), ‖(θ ℓ).1‖
  set P_lo : ℝ := ∏ ℓ ∈ Finset.univ.filter (· < k), ‖(θ ℓ).1‖
  have hP_hi_nonneg : 0 ≤ P_hi := Finset.prod_nonneg fun ℓ _ ↦ norm_nonneg (θ ℓ).1
  have hP_split : P_hi * P_lo = ∏ ℓ ∈ Finset.univ.erase k, ‖(θ ℓ).1‖ := by
    have hdisj : Disjoint (Finset.univ.filter (k < ·)) (Finset.univ.filter (· < k)) := by
      rw [Finset.disjoint_filter]
      exact fun ℓ _ h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl k)
    have hunion : Finset.univ.filter (k < ·) ∪ Finset.univ.filter (· < k) =
        Finset.univ.erase k := by
      ext ℓ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_iff_lt_or_gt]
      tauto
    rw [← Finset.prod_union hdisj, hunion]
  have hsum_split :
      P_hi * (∑ i ∈ Finset.univ.filter (· < k),
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ < k), ‖(θ ℓ).1‖) * ‖(θ i).2‖) =
      ∑ i ∈ Finset.univ.filter (· < k),
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), ‖(θ ℓ).1‖) * ‖(θ i).2‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := (Finset.mem_filter.mp hi).2
    have hdisj : Disjoint (Finset.univ.filter (k < ·))
        (Finset.univ.filter (fun ℓ : Fin L ↦ i < ℓ ∧ ℓ < k)) := by
      rw [Finset.disjoint_filter]
      exact fun ℓ _ h1 h2 ↦ absurd (h1.trans h2.2) (lt_irrefl k)
    have hunion : Finset.univ.filter (k < ·) ∪
        Finset.univ.filter (fun ℓ : Fin L ↦ i < ℓ ∧ ℓ < k) =
        Finset.univ.filter (fun ℓ : Fin L ↦ i < ℓ ∧ ℓ ≠ k) := by
      ext ℓ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hkℓ | ⟨hiℓ, hℓk⟩)
        · exact ⟨hik.trans hkℓ, hkℓ.ne'⟩
        · exact ⟨hiℓ, hℓk.ne⟩
      · rintro ⟨hiℓ, hℓk⟩
        rcases lt_or_gt_of_ne hℓk with hlt | hgt
        · exact Or.inr ⟨hiℓ, hlt⟩
        · exact Or.inl hgt
    rw [← mul_assoc, ← Finset.prod_union hdisj, hunion]
  calc
    ‖M.eval θ s - M.eval θ' s‖ ≤ P_hi * ‖M.evalPrefix θ s k.succ - M.evalPrefix θ' s k.succ‖ :=
      htail
    _ ≤ P_hi * (‖δW‖ * ‖M.evalPrefix θ s k.castSucc‖) :=
      mul_le_mul_of_nonneg_left hjump hP_hi_nonneg
    _ ≤ P_hi * (‖δW‖ * (‖s‖ * P_lo + ∑ i ∈ Finset.univ.filter (· < k),
          (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ < k), ‖(θ ℓ).1‖) * ‖(θ i).2‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhk (norm_nonneg δW)) hP_hi_nonneg
    _ = ‖δW‖ * (‖s‖ * (P_hi * P_lo) + P_hi * ∑ i ∈ Finset.univ.filter (· < k),
          (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ < k), ‖(θ ℓ).1‖) * ‖(θ i).2‖) := by ring
    _ = ‖δW‖ * layerSensitivity M θ k s := by
      rw [hP_split, hsum_split, layerSensitivity_def]

/-- The `ℓ²` operator norm of a single-entry matrix `Matrix.single p q c` equals `|c|`. -/
theorem l2_opNorm_single {dOut dIn : ℕ} (p : Fin dOut) (q : Fin dIn) (c : ℝ) :
    ‖(Matrix.single p q c : Matrix (Fin dOut) (Fin dIn) ℝ)‖ = |c| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun x ↦ ?_
    change ‖(EuclideanSpace.equiv (Fin dOut) ℝ).symm (Matrix.single p q c *ᵥ x)‖ ≤ |c| * ‖x‖
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, sq_abs]
    have hmulVec : ∀ i : Fin dOut,
        (Matrix.single p q c *ᵥ x) i = if i = p then c * x q else 0 := by
      intro i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q]
      · rcases eq_or_ne i p with rfl | hi
        · simp
        · have h0 : Matrix.single p q c i q = 0 := by simp [hi.symm]
          rw [h0, zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      · intro j _ hj
        have h0 : Matrix.single p q c i j = 0 := by simp [hj.symm]
        rw [h0, zero_mul]
      · intro hq
        exact absurd (Finset.mem_univ q) hq
    have hsum_out :
        ∑ i : Fin dOut, ‖((EuclideanSpace.equiv (Fin dOut) ℝ).symm
          (Matrix.single p q c *ᵥ x)) i‖ ^ 2 = c ^ 2 * ‖x q‖ ^ 2 := by
      rw [Finset.sum_eq_single p]
      · have hp : ((EuclideanSpace.equiv (Fin dOut) ℝ).symm
            (Matrix.single p q c *ᵥ x)) p = c * x q := by
          change (Matrix.single p q c *ᵥ x) p = c * x q
          rw [hmulVec p, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rw [hp, norm_mul, Real.norm_eq_abs, mul_pow, sq_abs]
      · intro i _ hi
        have hi0 : ((EuclideanSpace.equiv (Fin dOut) ℝ).symm
            (Matrix.single p q c *ᵥ x)) i = 0 := by
          change (Matrix.single p q c *ᵥ x) i = 0
          rw [hmulVec i, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        rw [hi0, norm_zero, sq, mul_zero]
      · intro hp
        exact absurd (Finset.mem_univ p) hp
    rw [hsum_out]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ q)) (sq_nonneg c)
  · have h := Matrix.norm_apply_le_l2_opNorm
      (Matrix.single p q c : Matrix (Fin dOut) (Fin dIn) ℝ) p q
    simpa using h

/-- Single-weight OBD entry-zeroing specialization of `singleLayer_robustness_bound`:
zeroing entry `(p, q)` of weight matrix `(θ k).1` changes `M.eval θ s` by at most
`|(θ k).1 p q| * layerSensitivity M θ k s`. -/
theorem singleWeight_zeroEntry_robustness_bound (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (k : Fin L)
    (p : Fin (M.width k.succ)) (q : Fin (M.width k.castSucc))
    (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    ‖M.eval θ s - M.eval (perturbLayer M θ k (zeroEntry (θ k).1 p q - (θ k).1)) s‖ ≤
      |(θ k).1 p q| * layerSensitivity M θ k s := by
  refine (singleLayer_robustness_bound M θ hact k
    (zeroEntry (θ k).1 p q - (θ k).1) s).trans_eq ?_
  rw [zeroEntry_sub_self, l2_opNorm_single, abs_neg]

end SingleLayerPerturbation

end Papers.arxiv_2507_02953
