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

public import Papers.arxiv_2507_02953.Perturbation

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Simultaneous Multi-Layer Weight Perturbation and Repaired Robustness Bounds

Formalizes the simultaneous multi-layer weight perturbation operator (`perturbLayers`), its
singleton-layer specialization (`perturbLayers_singleton`, `multiLayer_robustness_singleton`), the
max-envelope and additive-envelope layer sensitivities (`layerSensitivityMax`,
`layerSensitivityAdd`), the unconditional repaired multi-layer bounds
(`multiLayer_robustness_max_bound`, `multiLayer_robustness_add_bound`), and the validity of the
unpruned sensitivity bound under spectral non-expansiveness
(`multiLayer_robustness_of_spectral_nonexpansive`) and nonnegative entry-zeroing pruning
(`l2_opNorm_le_of_entryZeroing_nonneg`, `multiLayer_robustness_of_entryZeroing_nonneg`) for
Corollary `cor:multi` in Maksym Shamrai, *Closed-Form Robustness Bounds for Second-Order Pruning
of Neural Controller Policies* (`arXiv:2507.02953v1`), under standard Lean axioms.

## Source correspondence

`main.tex` (`sec:results`, `cor:multi`):
* `perturbLayers`, `perturbLayers_def`, `perturbLayers_apply_mem`, `perturbLayers_apply_notMem`,
  `perturbLayers_empty`, `perturbLayers_insert`, `perturbLayers_singleton`,
  `multiLayer_robustness_singleton`.
* `layerSensitivityMax`, `layerSensitivityMax_def`, `layerSensitivityMax_nonneg`,
  `layerSensitivityAdd`, `layerSensitivityAdd_def`, `layerSensitivityAdd_nonneg`.
* `multiLayer_robustness_max_bound`, `multiLayer_robustness_add_bound`,
  `multiLayer_robustness_of_spectral_nonexpansive`,
  `l2_opNorm_le_of_entryZeroing_nonneg`, `multiLayer_robustness_of_entryZeroing_nonneg`.

## Formalization notes

In `arXiv:2507.02953v1`, Corollary `cor:multi` states the multi-layer perturbation bound
`‖π(s; Θ) - π(s; Θ̂)‖₂ ≤ ∑_{k ∈ S} ‖δW_k‖₂ C_k(s)` using unpruned spectral norms `‖W_ℓ‖₂`
for arbitrary perturbations `{δW_k}_{k ∈ S}`. This module establishes the unconditional repaired
bounds `multiLayer_robustness_max_bound` and `multiLayer_robustness_add_bound`, together with
`multiLayer_robustness_of_spectral_nonexpansive` under `‖W_ℓ + δW_ℓ‖₂ ≤ ‖W_ℓ‖₂` and the
nonnegative-weight entry-zeroing specialization `multiLayer_robustness_of_entryZeroing_nonneg`
via `l2_opNorm_le_of_entryZeroing_nonneg`. See `Papers/arxiv_2507_02953/README.md`
(`## Formalization Notes` and `## Refuted Key Results`) and `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2507_02953

open NeuralNetwork
open scoped NNReal Matrix.Norms.L2Operator

/-! ### Multi-Layer Weight Perturbation and Repaired Robustness Bounds (`cor:multi`) -/

section MultiLayerPerturbation

variable {L : ℕ}

private noncomputable def sensitivityWith (M : EuclideanMLP L) (θ : M.Params)
    (w : Fin L → ℝ) (k : Fin L) (s : EuclideanSpace ℝ (Fin (M.width 0))) : ℝ :=
  ‖s‖ * (∏ ℓ ∈ Finset.univ.erase k, w ℓ) +
    ∑ i ∈ Finset.univ.filter (· < k),
      (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), w ℓ) * ‖(θ i).2‖

private lemma sensitivityWith_nonneg (M : EuclideanMLP L) (θ : M.Params)
    {w : Fin L → ℝ} (hw : ∀ ℓ, 0 ≤ w ℓ) (k : Fin L)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    0 ≤ sensitivityWith M θ w k s := by
  unfold sensitivityWith
  exact add_nonneg
    (mul_nonneg (norm_nonneg s) (Finset.prod_nonneg fun ℓ _ ↦ hw ℓ))
    (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Finset.prod_nonneg fun ℓ _ ↦ hw ℓ) (norm_nonneg (θ i).2))

private lemma sensitivityWith_mono (M : EuclideanMLP L) (θ : M.Params)
    {w₁ w₂ : Fin L → ℝ} (hw1 : ∀ ℓ, 0 ≤ w₁ ℓ) (hle : ∀ ℓ, w₁ ℓ ≤ w₂ ℓ)
    (k : Fin L) (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    sensitivityWith M θ w₁ k s ≤ sensitivityWith M θ w₂ k s := by
  unfold sensitivityWith
  refine add_le_add
    (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun ℓ _ ↦ hw1 ℓ) (fun ℓ _ ↦ hle ℓ)) (norm_nonneg s))
    (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod₀ (fun ℓ _ ↦ hw1 ℓ) (fun ℓ _ ↦ hle ℓ)) (norm_nonneg (θ i).2))

/-- Perturbs a subset `S : Finset (Fin L)` of layers simultaneously by adding `δW ℓ` to `(θ ℓ).1`
for every `ℓ ∈ S`, leaving all biases and all layers `ℓ ∉ S` unchanged. -/
@[expose] def perturbLayers (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ) :
    M.Params :=
  fun ℓ ↦ if ℓ ∈ S then ((θ ℓ).1 + δW ℓ, (θ ℓ).2) else θ ℓ

/-- Definitional unfolding of `perturbLayers`. -/
theorem perturbLayers_def (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ) :
    perturbLayers M θ S δW =
      fun ℓ ↦ if ℓ ∈ S then ((θ ℓ).1 + δW ℓ, (θ ℓ).2) else θ ℓ :=
  rfl

/-- Evaluating `perturbLayers` at `ℓ ∈ S` adds `δW ℓ` to `(θ ℓ).1`. -/
@[simp]
theorem perturbLayers_apply_mem (M : EuclideanMLP L) (θ : M.Params) {S : Finset (Fin L)}
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    {ℓ : Fin L} (h : ℓ ∈ S) :
    perturbLayers M θ S δW ℓ = ((θ ℓ).1 + δW ℓ, (θ ℓ).2) := by
  simp [perturbLayers, h]

/-- Evaluating `perturbLayers` at `ℓ ∉ S` returns `θ ℓ` unchanged. -/
@[simp]
theorem perturbLayers_apply_notMem (M : EuclideanMLP L) (θ : M.Params) {S : Finset (Fin L)}
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    {ℓ : Fin L} (h : ℓ ∉ S) :
    perturbLayers M θ S δW ℓ = θ ℓ := by
  simp [perturbLayers, h]

/-- Perturbing the empty set of layers leaves parameters unchanged. -/
@[simp]
theorem perturbLayers_empty (M : EuclideanMLP L) (θ : M.Params)
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ) :
    perturbLayers M θ ∅ δW = θ := by
  funext ℓ
  simp

/-- Inserting a fresh layer `k ∉ S` into `perturbLayers` equals a single-layer perturbation of
`perturbLayers M θ S δW` at `k`. -/
theorem perturbLayers_insert (M : EuclideanMLP L) (θ : M.Params) {S : Finset (Fin L)}
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    {k : Fin L} (hk : k ∉ S) :
    perturbLayers M θ (insert k S) δW =
      perturbLayer M (perturbLayers M θ S δW) k (δW k) := by
  funext ℓ
  by_cases h : ℓ = k
  · subst h
    simp [hk]
  · rw [perturbLayer_apply_ne M _ h]
    by_cases hS : ℓ ∈ S
    · simp [hS]
    · simp [h, hS]

/-- Perturbing a singleton set `{k}` of layers coincides with `perturbLayer M θ k (δW k)`. -/
theorem perturbLayers_singleton (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (δW : (j : Fin L) → Matrix (Fin (M.width j.succ)) (Fin (M.width j.castSucc)) ℝ) :
    perturbLayers M θ {k} δW = perturbLayer M θ k (δW k) := by
  funext ℓ
  by_cases h : ℓ = k
  · subst h
    rw [perturbLayers_apply_mem M θ δW (Finset.mem_singleton_self ℓ), perturbLayer_apply_self]
  · rw [perturbLayers_apply_notMem M θ δW (Finset.notMem_singleton.mpr h),
      perturbLayer_apply_ne M θ h]

/-- Multi-layer spectral-norm sensitivity replacing `‖(θ ℓ).1‖` by
`max ‖(θ ℓ).1‖ ‖(θ ℓ).1 + δW ℓ‖` for `ℓ ∈ S`. -/
@[expose] noncomputable def layerSensitivityMax (M : EuclideanMLP L) (θ : M.Params)
    (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (s : EuclideanSpace ℝ (Fin (M.width 0))) : ℝ :=
  let w : Fin L → ℝ := fun ℓ ↦
    if ℓ ∈ S then max ‖(θ ℓ).1‖ ‖(θ ℓ).1 + δW ℓ‖ else ‖(θ ℓ).1‖
  ‖s‖ * (∏ ℓ ∈ Finset.univ.erase k, w ℓ) +
    ∑ i ∈ Finset.univ.filter (· < k),
      (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), w ℓ) * ‖(θ i).2‖

/-- Definitional unfolding of `layerSensitivityMax`. -/
theorem layerSensitivityMax_def (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    layerSensitivityMax M θ S δW k s =
      ‖s‖ * (∏ ℓ ∈ Finset.univ.erase k,
        if ℓ ∈ S then max ‖(θ ℓ).1‖ ‖(θ ℓ).1 + δW ℓ‖ else ‖(θ ℓ).1‖) +
      ∑ i ∈ Finset.univ.filter (· < k),
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k),
          if ℓ ∈ S then max ‖(θ ℓ).1‖ ‖(θ ℓ).1 + δW ℓ‖ else ‖(θ ℓ).1‖) * ‖(θ i).2‖ :=
  rfl

private lemma layerSensitivityMax_eq_with (M : EuclideanMLP L) (θ : M.Params)
    (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    layerSensitivityMax M θ S δW k s =
      sensitivityWith M θ
        (fun ℓ ↦ if ℓ ∈ S then max ‖(θ ℓ).1‖ ‖(θ ℓ).1 + δW ℓ‖ else ‖(θ ℓ).1‖) k s :=
  rfl

/-- `layerSensitivityMax` is always nonnegative. -/
theorem layerSensitivityMax_nonneg (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    0 ≤ layerSensitivityMax M θ S δW k s := by
  rw [layerSensitivityMax_eq_with]
  refine sensitivityWith_nonneg M θ (fun ℓ ↦ ?_) k s
  split_ifs <;> positivity

/-- Multi-layer spectral-norm sensitivity replacing `‖(θ ℓ).1‖` by `‖(θ ℓ).1‖ + ‖δW ℓ‖` for
`ℓ ∈ S`. -/
@[expose] noncomputable def layerSensitivityAdd (M : EuclideanMLP L) (θ : M.Params)
    (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (s : EuclideanSpace ℝ (Fin (M.width 0))) : ℝ :=
  let w : Fin L → ℝ := fun ℓ ↦
    if ℓ ∈ S then ‖(θ ℓ).1‖ + ‖δW ℓ‖ else ‖(θ ℓ).1‖
  ‖s‖ * (∏ ℓ ∈ Finset.univ.erase k, w ℓ) +
    ∑ i ∈ Finset.univ.filter (· < k),
      (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), w ℓ) * ‖(θ i).2‖

/-- Definitional unfolding of `layerSensitivityAdd`. -/
theorem layerSensitivityAdd_def (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    layerSensitivityAdd M θ S δW k s =
      ‖s‖ * (∏ ℓ ∈ Finset.univ.erase k,
        if ℓ ∈ S then ‖(θ ℓ).1‖ + ‖δW ℓ‖ else ‖(θ ℓ).1‖) +
      ∑ i ∈ Finset.univ.filter (· < k),
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k),
          if ℓ ∈ S then ‖(θ ℓ).1‖ + ‖δW ℓ‖ else ‖(θ ℓ).1‖) * ‖(θ i).2‖ :=
  rfl

private lemma layerSensitivityAdd_eq_with (M : EuclideanMLP L) (θ : M.Params)
    (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    layerSensitivityAdd M θ S δW k s =
      sensitivityWith M θ
        (fun ℓ ↦ if ℓ ∈ S then ‖(θ ℓ).1‖ + ‖δW ℓ‖ else ‖(θ ℓ).1‖) k s :=
  rfl

/-- `layerSensitivityAdd` is always nonnegative. -/
theorem layerSensitivityAdd_nonneg (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    0 ≤ layerSensitivityAdd M θ S δW k s := by
  rw [layerSensitivityAdd_eq_with]
  refine sensitivityWith_nonneg M θ (fun ℓ ↦ ?_) k s
  split_ifs <;> positivity

private lemma layerSensitivity_perturbLayers_le_max (M : EuclideanMLP L) (θ : M.Params)
    {T S : Finset (Fin L)} (hTS : T ⊆ S)
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    layerSensitivity M (perturbLayers M θ T δW) k s ≤ layerSensitivityMax M θ S δW k s := by
  have hbias : ∀ i : Fin L, (perturbLayers M θ T δW i).2 = (θ i).2 := fun i ↦ by
    by_cases hi : i ∈ T
    · simp [hi]
    · simp [hi]
  have heq : layerSensitivity M (perturbLayers M θ T δW) k s =
      sensitivityWith M θ (fun ℓ ↦ ‖(perturbLayers M θ T δW ℓ).1‖) k s := by
    rw [layerSensitivity_def]
    simp [sensitivityWith, hbias]
  rw [heq, layerSensitivityMax_eq_with]
  refine sensitivityWith_mono M θ (fun ℓ ↦ norm_nonneg _) (fun ℓ ↦ ?_) k s
  by_cases hT : ℓ ∈ T
  · have hS : ℓ ∈ S := hTS hT
    simp [hT, hS]
  · by_cases hS : ℓ ∈ S
    · simp [hT, hS]
    · simp [hT, hS]

private lemma norm_eval_sub_perturbLayers_subset_le_max (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    ∀ T : Finset (Fin L), T ⊆ S →
      ‖M.eval θ s - M.eval (perturbLayers M θ T δW) s‖ ≤
        ∑ k ∈ T, ‖δW k‖ * layerSensitivityMax M θ S δW k s := by
  intro T
  induction T using Finset.induction with
  | empty =>
    intro _
    simp
  | insert k T hk ih =>
    intro hkTS
    have hTS : T ⊆ S := (Finset.subset_insert k T).trans hkTS
    have hprev := ih hTS
    rw [perturbLayers_insert M θ δW hk]
    have hstep := singleLayer_robustness_bound M (perturbLayers M θ T δW) hact k (δW k) s
    have hsens := layerSensitivity_perturbLayers_le_max M θ hTS δW k s
    have hstep' :
        ‖M.eval (perturbLayers M θ T δW) s -
          M.eval (perturbLayer M (perturbLayers M θ T δW) k (δW k)) s‖ ≤
          ‖δW k‖ * layerSensitivityMax M θ S δW k s :=
      hstep.trans (mul_le_mul_of_nonneg_left hsens (norm_nonneg (δW k)))
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (M.eval θ s)
      (M.eval (perturbLayers M θ T δW) s)
      (M.eval (perturbLayer M (perturbLayers M θ T δW) k (δW k)) s)
    rw [Finset.sum_insert hk]
    linarith

/-- **Repaired multi-layer pruning robustness bound (max form, state-dependent)**: simultaneously
perturbing layers `k ∈ S` changes `M.eval θ s` by at most
`∑ k ∈ S, ‖δW k‖ * layerSensitivityMax M θ S δW k s`. -/
theorem multiLayer_robustness_max_bound (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    ‖M.eval θ s - M.eval (perturbLayers M θ S δW) s‖ ≤
      ∑ k ∈ S, ‖δW k‖ * layerSensitivityMax M θ S δW k s :=
  norm_eval_sub_perturbLayers_subset_le_max M θ hact S δW s S Finset.Subset.rfl

/-- **Repaired multi-layer pruning robustness bound (additive form, state-dependent)**:
simultaneously perturbing layers `k ∈ S` changes `M.eval θ s` by at most
`∑ k ∈ S, ‖δW k‖ * layerSensitivityAdd M θ S δW k s`. -/
theorem multiLayer_robustness_add_bound (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    ‖M.eval θ s - M.eval (perturbLayers M θ S δW) s‖ ≤
      ∑ k ∈ S, ‖δW k‖ * layerSensitivityAdd M θ S δW k s := by
  refine (multiLayer_robustness_max_bound M θ hact S δW s).trans ?_
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg (δW k))
  rw [layerSensitivityMax_eq_with, layerSensitivityAdd_eq_with]
  refine sensitivityWith_mono M θ (fun ℓ ↦ ?_) (fun ℓ ↦ ?_) k s
  · split_ifs <;> positivity
  · by_cases hS : ℓ ∈ S
    · simp only [hS, ↓reduceIte]
      exact max_le (le_add_of_nonneg_right (norm_nonneg (δW ℓ))) (norm_add_le _ _)
    · simp [hS]

/-- **Multi-layer pruning robustness bound under non-expansive weight updates**: when
`‖(θ ℓ).1 + δW ℓ‖ ≤ ‖(θ ℓ).1‖` for all `ℓ ∈ S`, the unpruned sensitivity bound
`∑ k ∈ S, ‖δW k‖ * layerSensitivity M θ k s` holds. -/
theorem multiLayer_robustness_of_spectral_nonexpansive (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (hnorm : ∀ ℓ ∈ S, ‖(θ ℓ).1 + δW ℓ‖ ≤ ‖(θ ℓ).1‖)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    ‖M.eval θ s - M.eval (perturbLayers M θ S δW) s‖ ≤
      ∑ k ∈ S, ‖δW k‖ * layerSensitivity M θ k s := by
  refine (multiLayer_robustness_max_bound M θ hact S δW s).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hsens_eq : layerSensitivity M θ k s =
      sensitivityWith M θ (fun ℓ ↦ ‖(θ ℓ).1‖) k s := by
    rw [layerSensitivity_def]
    rfl
  rw [layerSensitivityMax_eq_with, hsens_eq]
  congr 1
  funext ℓ
  by_cases hS : ℓ ∈ S
  · simp [hS, max_eq_left (hnorm ℓ hS)]
  · simp [hS]

/-- Singleton-layer specialization of `perturbLayers`: perturbing `{k}` reduces to
`perturbLayer M θ k (δW k)` and satisfies the single-layer sensitivity bound. -/
theorem multiLayer_robustness_singleton (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (k : Fin L)
    (δW : (j : Fin L) → Matrix (Fin (M.width j.succ)) (Fin (M.width j.castSucc)) ℝ)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    ‖M.eval θ s - M.eval (perturbLayers M θ {k} δW) s‖ ≤
      ‖δW k‖ * layerSensitivity M θ k s := by
  rw [perturbLayers_singleton]
  exact singleLayer_robustness_bound M θ hact k (δW k) s

/-- Entry-zeroing pruning on an entrywise nonnegative weight matrix does not increase its
`ℓ²` operator norm. -/
theorem l2_opNorm_le_of_entryZeroing_nonneg {dOut dIn : ℕ}
    {W_hat W : Matrix (Fin dOut) (Fin dIn) ℝ}
    (hnonneg : ∀ i j, 0 ≤ W i j) (hprune : IsEntryZeroingPruning W_hat W) :
    ‖W_hat‖ ≤ ‖W‖ := by
  rw [IsEntryZeroingPruning_def] at hprune
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W) fun x ↦ ?_
  let absX : EuclideanSpace ℝ (Fin dIn) := WithLp.toLp 2 (fun j ↦ |x j|)
  have habsX_norm : ‖absX‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg absX) (norm_nonneg x)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : absX j = |x j| := rfl
    rw [hj, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hW_hat_nonneg : ∀ i j, 0 ≤ W_hat i j := by
    intro i j
    rcases hprune i j with h | h
    · rw [h]
      exact hnonneg i j
    · rw [h]
  have hW_hat_le : ∀ i j, W_hat i j ≤ W i j := by
    intro i j
    rcases hprune i j with h | h
    · rw [h]
    · rw [h]
      exact hnonneg i j
  have hcoord_le : ∀ i : Fin dOut, |Matrix.mulVec W_hat x i| ≤ Matrix.mulVec W absX i := by
    intro i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hW_hat_nonneg i j)]
    exact mul_le_mul_of_nonneg_right (hW_hat_le i j) (abs_nonneg (x j))
  have hvec_le :
      ‖(EuclideanSpace.equiv (Fin dOut) ℝ).symm (Matrix.mulVec W_hat x)‖ ≤
        ‖(EuclideanSpace.equiv (Fin dOut) ℝ).symm (Matrix.mulVec W absX)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : ((EuclideanSpace.equiv (Fin dOut) ℝ).symm (Matrix.mulVec W_hat x)) i =
        Matrix.mulVec W_hat x i := rfl
    have h2 : ((EuclideanSpace.equiv (Fin dOut) ℝ).symm (Matrix.mulVec W absX)) i =
        Matrix.mulVec W absX i := rfl
    rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hcoord_le i) 2).trans_eq (sq_abs _).symm
  change ‖(EuclideanSpace.equiv (Fin dOut) ℝ).symm (Matrix.mulVec W_hat x)‖ ≤ ‖W‖ * ‖x‖
  calc
    ‖(EuclideanSpace.equiv (Fin dOut) ℝ).symm (Matrix.mulVec W_hat x)‖ ≤
        ‖(EuclideanSpace.equiv (Fin dOut) ℝ).symm (Matrix.mulVec W absX)‖ := hvec_le
    _ ≤ ‖W‖ * ‖absX‖ := W.l2_opNorm_mulVec absX
    _ = ‖W‖ * ‖x‖ := by rw [habsX_norm]

/-- **Multi-layer OBD entry-zeroing robustness bound for nonnegative weights**: when every
pruned layer `ℓ ∈ S` has entrywise nonnegative weights and undergoes entry-zeroing pruning,
the unpruned sensitivity bound `∑ k ∈ S, ‖δW k‖ * layerSensitivity M θ k s` holds. -/
theorem multiLayer_robustness_of_entryZeroing_nonneg (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (hnonneg : ∀ ℓ ∈ S, ∀ i j, 0 ≤ (θ ℓ).1 i j)
    (hprune : ∀ ℓ ∈ S, IsEntryZeroingPruning ((θ ℓ).1 + δW ℓ) (θ ℓ).1)
    (s : EuclideanSpace ℝ (Fin (M.width 0))) :
    ‖M.eval θ s - M.eval (perturbLayers M θ S δW) s‖ ≤
      ∑ k ∈ S, ‖δW k‖ * layerSensitivity M θ k s :=
  multiLayer_robustness_of_spectral_nonexpansive M θ hact S δW
    (fun ℓ hℓ ↦ l2_opNorm_le_of_entryZeroing_nonneg (hnonneg ℓ hℓ) (hprune ℓ hℓ)) s

end MultiLayerPerturbation

end Papers.arxiv_2507_02953
