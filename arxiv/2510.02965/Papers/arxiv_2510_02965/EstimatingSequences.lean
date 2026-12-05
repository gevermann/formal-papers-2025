module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endrit Dosti, Sergiy A. Vorobyov,
   Themistoklis Charalambous, "Estimating Sequences with Memory for Minimizing Convex Non-smooth
   Composite Functions", arXiv:2510.02965, https://arxiv.org/abs/2510.02965. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02965.Preliminaries
public import Papers.arxiv_2510_02965.ScalarSchedule

/-!
# Generalized Estimating Functions and Parabolic Memory Recursion

This module formalizes the recursive generalized composite estimating functions, parabolic memory
functionals, canonical quadratic representation, and linear coupling identity from Section III
(`\label{sec: Proposed Method}`, lines 240–384) and the Appendix proofs of Lemma 2 and Lemma 3
(`lines 653–791`) of Dosti, Vorobyov, and Charalambous (`arXiv:2510.02965v1`) in Lean with
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.02965».estPhi`, `estPhi_le_upper_bound`,
  `isGeneralizedCompositeEstimatingSeqWith_estPhi_of_model_le`,
  `isGeneralizedCompositeEstimatingSeq_estPhi_of_model_le`,
  `isGeneralizedCompositeEstimatingSeqWith_estPhi`, `isGeneralizedCompositeEstimatingSeq_estPhi`:
  recursive estimating functions and generalized composite estimating-sequence theorems.
* `Papers.«arxiv-2510.02965».memoryPsi`, `memoryVec`, `memoryWeightSum`,
  `sigmaCurv_eq_add_memoryWeightSum`, `canonicalPhi`, `strongConvexOn_canonicalPhi`,
  `convexOn_canonicalPhi`: parabolic memory functionals, canonical form, and strong convexity.
* `Papers.«arxiv-2510.02965».stepCenter`, `stepCenter_sub_eq`, `exactXi`, `exactXi_eq_expanded`,
  `estPhi_eq_canonicalPhi`, `paperXi`, `exactXi_eq_paperXi_of_zero_memory`,
  `counterexample_lemma3_paperXi`: center recursion, exact and published value updates,
  repaired canonical-form preservation, zero-memory agreement, and `Fin 1` counterexample.
* `Papers.«arxiv-2510.02965».couplingY`, `couplingY_zero_comb`,
  `compositeObjective_le_step_phiStar_zero_memory`: linear coupling iterate and zero-memory
  one-step descent inequality.

## Source correspondence

* `\label{SFGM_lemma_2}`, `\eqref{lambda_recursive}`–`\eqref{phi_k+1_SFGM}` (lines 241–250,
  653–688): `estPhi`, `estPhi_le_upper_bound`, `isGeneralizedCompositeEstimatingSeqWith_estPhi`,
  `isGeneralizedCompositeEstimatingSeq_estPhi`.
* `\eqref{phi}`–`\eqref{psi_bound_}` (lines 256–278): `memoryPsi`, `memoryVec`,
  `memoryWeightSum`, `canonicalPhi`, `strongConvexOn_canonicalPhi`, `convexOn_canonicalPhi`.
* `\label{SFGM_lemma_3}`, `\eqref{gamma_expr}`–`\eqref{xi_k}` (lines 287–315, 690–791):
  `stepCenter`, `stepCenter_sub_eq`, `exactXi`, `exactXi_eq_expanded`, `estPhi_eq_canonicalPhi`,
  `paperXi`, `exactXi_eq_paperXi_of_zero_memory`, `counterexample_lemma3_paperXi`.
* `\eqref{36}`–`\eqref{y_k}` (lines 319–384): `couplingY`, `couplingY_zero_comb`,
  `compositeObjective_le_step_phiStar_zero_memory`.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2510_02965

/-! ### 1. Recursive Estimating Functions and Generalized Estimating Sequences -/

/-- Recursive generalized composite estimating function sequence `Φ_k` initialized at `Φ₀` and
updated via composite gradient steps and quadratic-linear lower approximations. -/
def estPhi {n : ℕ} (Φ₀ fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ μ_fHat Ψ : ℝ) (α L : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin n))
    (ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0 => Φ₀
  | k + 1 => fun x ↦
    (1 - α k) * (estPhi Φ₀ fHat gHat grad_fHat τ μ_fHat Ψ α L y ψ k x + ψ k x) -
      ψ (k + 1) x - Ψ +
      α k * (compositeObjective fHat gHat τ
          (compositeGradMap grad_fHat gHat τ (L k) (y k)) + ψ k x +
        1 / (2 * L k) * ‖reducedCompositeGrad grad_fHat gHat τ (L k) (y k)‖ ^ 2) +
      α k * (⟪reducedCompositeGrad grad_fHat gHat τ (L k) (y k), x - y k⟫ +
        μ_fHat / 2 * ‖x - y k‖ ^ 2)

/-- Definitional formula for `estPhi`. -/
theorem estPhi_def {n : ℕ} (Φ₀ fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ μ_fHat Ψ : ℝ) (α L : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin n))
    (ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) :
    estPhi Φ₀ fHat gHat grad_fHat τ μ_fHat Ψ α L y ψ k = match k with
      | 0 => Φ₀
      | k + 1 => fun x ↦
        (1 - α k) * (estPhi Φ₀ fHat gHat grad_fHat τ μ_fHat Ψ α L y ψ k x + ψ k x) -
          ψ (k + 1) x - Ψ +
          α k * (compositeObjective fHat gHat τ
              (compositeGradMap grad_fHat gHat τ (L k) (y k)) + ψ k x +
            1 / (2 * L k) * ‖reducedCompositeGrad grad_fHat gHat τ (L k) (y k)‖ ^ 2) +
          α k * (⟪reducedCompositeGrad grad_fHat gHat τ (L k) (y k), x - y k⟫ +
            μ_fHat / 2 * ‖x - y k‖ ^ 2) := by cases k <;> rfl

/-- Base case `estPhi ... 0 = Φ₀`. -/
@[simp, grind =]
theorem estPhi_zero {n : ℕ} (Φ₀ fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ μ_fHat Ψ : ℝ) (α L : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin n))
    (ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) :
    estPhi Φ₀ fHat gHat grad_fHat τ μ_fHat Ψ α L y ψ 0 = Φ₀ := rfl

/-- Successor step formula for `estPhi`. -/
@[simp, grind =]
theorem estPhi_succ {n : ℕ} (Φ₀ fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ μ_fHat Ψ : ℝ) (α L : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin n))
    (ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    estPhi Φ₀ fHat gHat grad_fHat τ μ_fHat Ψ α L y ψ (k + 1) x =
      (1 - α k) * (estPhi Φ₀ fHat gHat grad_fHat τ μ_fHat Ψ α L y ψ k x + ψ k x) -
        ψ (k + 1) x - Ψ +
        α k * (compositeObjective fHat gHat τ
            (compositeGradMap grad_fHat gHat τ (L k) (y k)) + ψ k x +
          1 / (2 * L k) * ‖reducedCompositeGrad grad_fHat gHat τ (L k) (y k)‖ ^ 2) +
        α k * (⟪reducedCompositeGrad grad_fHat gHat τ (L k) (y k), x - y k⟫ +
          μ_fHat / 2 * ‖x - y k‖ ^ 2) := rfl

/-- Pointwise estimating-sequence upper bound for `estPhi` on `Q` under model acceptance
`F(T_{L_k}(y_k)) ≤ m_{L_k}(y_k; T_{L_k}(y_k))`. -/
theorem estPhi_le_upper_bound {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Φ₀ fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ μ_fHat Ψ : ℝ} {α L : ℕ → ℝ} {y : ℕ → EuclideanSpace ℝ (Fin n)}
    {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_deriv : ∀ z, HasFDerivAt fHat (innerSL ℝ (grad_fHat z)) z)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat)
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hψ₀ : ∀ x ∈ Q, ψ 0 x = 0)
    (hψ : ∀ k, ∀ x ∈ Q, 0 ≤ ψ k x ∧ ψ k x ≤ Ψ) (hL : ∀ k, 0 < L k)
    (hAccept : ∀ k,
      compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ (L k) (y k)) ≤
        compositeModel fHat gHat grad_fHat τ (L k) (y k)
          (compositeGradMap grad_fHat gHat τ (L k) (y k))) :
    ∀ k, ∀ x ∈ Q,
      estPhi Φ₀ fHat gHat grad_fHat τ μ_fHat Ψ α L y ψ k x ≤
        estLambda α k * Φ₀ x +
          (1 - estLambda α k) * (compositeObjective fHat gHat τ x - ψ k x) := by
  intro k
  induction k with
  | zero => intro x hx; rw [estPhi_zero, estLambda_zero, hψ₀ x hx]; ring_nf; exact le_rfl
  | succ k ih =>
    intro x hx
    have hαk := hα k
    have h1_sub_α : 0 ≤ 1 - α k := sub_nonneg.mpr hαk.2
    have hlam_nn : 0 ≤ estLambda α (k + 1) := estLambda_nonneg fun j _ ↦ (hα j).2
    have h1_sub_lam : 0 ≤ 1 - estLambda α k :=
      sub_nonneg.mpr (estLambda_le_one fun j _ ↦ hα j)
    have hψk := hψ k x hx
    have hψ_succ := hψ (k + 1) x hx
    have hlow := compositeObjective_ge_of_model_le hf_deriv hf_strong hg hτ (hL k) (hAccept k) x
    have hih := mul_le_mul_of_nonneg_left (ih x hx) h1_sub_α
    have hmul_low := mul_le_mul_of_nonneg_left hlow hαk.1
    have hdrop1 : 0 ≤ (1 - α k) * (1 - estLambda α k) * ψ k x :=
      mul_nonneg (mul_nonneg h1_sub_α h1_sub_lam) hψk.1
    have hdrop2 : 0 ≤ estLambda α (k + 1) * ψ (k + 1) x := mul_nonneg hlam_nn hψ_succ.1
    rw [estPhi_succ, estLambda_succ]
    rw [estLambda_succ] at hdrop2
    linarith

/-- Generalized composite estimating-sequence property with explicit memory witness `ψ` under
line-search model acceptance. -/
theorem isGeneralizedCompositeEstimatingSeqWith_estPhi_of_model_le {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {Φ₀ fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {τ μ_fHat Ψ : ℝ}
    {α L : ℕ → ℝ} {y : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_deriv : ∀ z, HasFDerivAt fHat (innerSL ℝ (grad_fHat z)) z)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat) (hg : ConvexOn ℝ Set.univ gHat)
    (hτ : 0 ≤ τ) (hα : ∀ k, α k ∈ Set.Ioo 0 1) (hsum : ¬ Summable α)
    (hψ₀ : ∀ x ∈ Q, ψ 0 x = 0) (hψ : ∀ k, ∀ x ∈ Q, 0 ≤ ψ k x ∧ ψ k x ≤ Ψ) (hL : ∀ k, 0 < L k)
    (hAccept : ∀ k,
      compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ (L k) (y k)) ≤
        compositeModel fHat gHat grad_fHat τ (L k) (y k)
          (compositeGradMap grad_fHat gHat τ (L k) (y k))) :
    IsGeneralizedCompositeEstimatingSeqWith Q (compositeObjective fHat gHat τ)
      (estPhi Φ₀ fHat gHat grad_fHat τ μ_fHat Ψ α L y ψ) (estLambda α) ψ := by
  have hα_icc : ∀ k, α k ∈ Set.Icc 0 1 := fun k ↦ ⟨(hα k).1.le, (hα k).2.le⟩
  refine (isGeneralizedCompositeEstimatingSeqWith_iff).2
    ⟨fun k ↦ estLambda_nonneg fun j _ ↦ (hα j).2.le,
     tendsto_estLambda_zero_of_not_summable hα hsum, fun k ↦ ?_, ?_⟩
  · refine (Metric.isBounded_Icc 0 Ψ).subset ?_; rintro _ ⟨x, hx, rfl⟩; exact hψ k x hx
  · simpa only [estPhi_zero] using
      estPhi_le_upper_bound hf_deriv hf_strong hg hτ hα_icc hψ₀ hψ hL hAccept

/-- Existential generalized composite estimating-sequence property under line-search model
acceptance. -/
theorem isGeneralizedCompositeEstimatingSeq_estPhi_of_model_le {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {Φ₀ fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {τ μ_fHat Ψ : ℝ}
    {α L : ℕ → ℝ} {y : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_deriv : ∀ z, HasFDerivAt fHat (innerSL ℝ (grad_fHat z)) z)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat) (hg : ConvexOn ℝ Set.univ gHat)
    (hτ : 0 ≤ τ) (hα : ∀ k, α k ∈ Set.Ioo 0 1) (hsum : ¬ Summable α)
    (hψ₀ : ∀ x ∈ Q, ψ 0 x = 0) (hψ : ∀ k, ∀ x ∈ Q, 0 ≤ ψ k x ∧ ψ k x ≤ Ψ) (hL : ∀ k, 0 < L k)
    (hAccept : ∀ k,
      compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ (L k) (y k)) ≤
        compositeModel fHat gHat grad_fHat τ (L k) (y k)
          (compositeGradMap grad_fHat gHat τ (L k) (y k))) :
    IsGeneralizedCompositeEstimatingSeq Q (compositeObjective fHat gHat τ)
      (estPhi Φ₀ fHat gHat grad_fHat τ μ_fHat Ψ α L y ψ) (estLambda α) :=
  (isGeneralizedCompositeEstimatingSeqWith_estPhi_of_model_le hf_deriv hf_strong hg hτ hα hsum
    hψ₀ hψ hL hAccept).isGeneralizedCompositeEstimatingSeq

/-- Generalized composite estimating-sequence property with explicit memory witness `ψ` under
global `L_fHat`-smoothness of `fHat` and `L_fHat ≤ L k`. -/
theorem isGeneralizedCompositeEstimatingSeqWith_estPhi {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {Φ₀ fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L_fHat τ μ_fHat Ψ : ℝ}
    {α L : ℕ → ℝ} {y : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L_fHat fHat grad_fHat)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat) (hg : ConvexOn ℝ Set.univ gHat)
    (hτ : 0 ≤ τ) (hα : ∀ k, α k ∈ Set.Ioo 0 1) (hsum : ¬ Summable α)
    (hψ₀ : ∀ x ∈ Q, ψ 0 x = 0) (hψ : ∀ k, ∀ x ∈ Q, 0 ≤ ψ k x ∧ ψ k x ≤ Ψ)
    (hL_pos : ∀ k, 0 < L k) (hLL : ∀ k, L_fHat ≤ L k) :
    IsGeneralizedCompositeEstimatingSeqWith Q (compositeObjective fHat gHat τ)
      (estPhi Φ₀ fHat gHat grad_fHat τ μ_fHat Ψ α L y ψ) (estLambda α) ψ :=
  isGeneralizedCompositeEstimatingSeqWith_estPhi_of_model_le
    hf_smooth.hasFDerivAt hf_strong hg hτ hα hsum hψ₀ hψ hL_pos
    fun k ↦ compositeObjective_le_compositeModel hf_smooth (hLL k) _ _

/-- Existential generalized composite estimating-sequence property under global
`L_fHat`-smoothness of `fHat` and `L_fHat ≤ L k`. -/
theorem isGeneralizedCompositeEstimatingSeq_estPhi {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {Φ₀ fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L_fHat τ μ_fHat Ψ : ℝ}
    {α L : ℕ → ℝ} {y : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L_fHat fHat grad_fHat)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat) (hg : ConvexOn ℝ Set.univ gHat)
    (hτ : 0 ≤ τ) (hα : ∀ k, α k ∈ Set.Ioo 0 1) (hsum : ¬ Summable α)
    (hψ₀ : ∀ x ∈ Q, ψ 0 x = 0) (hψ : ∀ k, ∀ x ∈ Q, 0 ≤ ψ k x ∧ ψ k x ≤ Ψ)
    (hL_pos : ∀ k, 0 < L k) (hLL : ∀ k, L_fHat ≤ L k) :
    IsGeneralizedCompositeEstimatingSeq Q (compositeObjective fHat gHat τ)
      (estPhi Φ₀ fHat gHat grad_fHat τ μ_fHat Ψ α L y ψ) (estLambda α) :=
  (isGeneralizedCompositeEstimatingSeqWith_estPhi hf_smooth hf_strong hg hτ hα hsum hψ₀ hψ
    hL_pos hLL).isGeneralizedCompositeEstimatingSeq

/-! ### 2. Memory Functions, Canonical Parabolic Form, and Strong Convexity -/

/-- Accumulated quadratic memory functional
`ψ_k(x) = ∑_{j=1}^{k-1} β_{j,k} (γ_j / 2) ‖x - v_j‖^2`. -/
def memoryPsi {n : ℕ} (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j ∈ Finset.Ico 1 k, β j k * (γ j / 2) * ‖x - v j‖ ^ 2

/-- Definitional formula for `memoryPsi`. -/
theorem memoryPsi_def {n : ℕ} (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    memoryPsi β γ v k x = ∑ j ∈ Finset.Ico 1 k, β j k * (γ j / 2) * ‖x - v j‖ ^ 2 := rfl

/-- At `k = 0`, `memoryPsi` vanishes identically. -/
@[simp, grind =] theorem memoryPsi_zero {n : ℕ} (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    memoryPsi β γ v 0 x = 0 := by simp [memoryPsi_def]

/-- At `k = 1`, `memoryPsi` vanishes identically (`Ico 1 1 = ∅`). -/
@[simp, grind =] theorem memoryPsi_one {n : ℕ} (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    memoryPsi β γ v 1 x = 0 := by simp [memoryPsi_def]

/-- Non-negativity of `memoryPsi` when weights and curvatures on `[1, k)` are non-negative. -/
theorem memoryPsi_nonneg {n : ℕ} {β : ℕ → ℕ → ℝ} {γ : ℕ → ℝ}
    (v : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hβ : ∀ j ∈ Finset.Ico 1 k, 0 ≤ β j k) (hγ : ∀ j ∈ Finset.Ico 1 k, 0 ≤ γ j)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ memoryPsi β γ v k x := by
  rw [memoryPsi_def]
  exact Finset.sum_nonneg fun j hj ↦ by have := hβ j hj; have := hγ j hj; positivity

/-- Accumulated weighted memory vector `∑_{j=1}^{k-1} (β_{j,k} γ_j) • v_j`. -/
def memoryVec {n : ℕ} (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • v j

/-- Definitional formula for `memoryVec`. -/
theorem memoryVec_def {n : ℕ} (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    memoryVec β γ v k = ∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • v j := rfl

/-- At `k = 0`, `memoryVec` is zero. -/
@[simp, grind =] theorem memoryVec_zero {n : ℕ} (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) : memoryVec β γ v 0 = 0 := by simp [memoryVec_def]

/-- At `k = 1`, `memoryVec` is zero. -/
@[simp, grind =] theorem memoryVec_one {n : ℕ} (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) : memoryVec β γ v 1 = 0 := by simp [memoryVec_def]

/-- Sum of memory curvature weights `∑_{j=1}^{k-1} β_{j,k} γ_j`. -/
def memoryWeightSum (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 k, β j k * γ j

/-- Definitional formula for `memoryWeightSum`. -/
theorem memoryWeightSum_def (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    memoryWeightSum β γ k = ∑ j ∈ Finset.Ico 1 k, β j k * γ j := rfl

/-- At `k = 0`, `memoryWeightSum` is zero. -/
@[simp, grind =] theorem memoryWeightSum_zero (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) :
    memoryWeightSum β γ 0 = 0 := by simp [memoryWeightSum_def]

/-- At `k = 1`, `memoryWeightSum` is zero. -/
@[simp, grind =] theorem memoryWeightSum_one (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) :
    memoryWeightSum β γ 1 = 0 := by simp [memoryWeightSum_def]

/-- `sigmaCurv μ_fHat β γ k` decomposes as `μ_fHat + memoryWeightSum β γ k`. -/
theorem sigmaCurv_eq_add_memoryWeightSum (μ_fHat : ℝ) (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    sigmaCurv μ_fHat β γ k = μ_fHat + memoryWeightSum β γ k := by
  rw [sigmaCurv_def, memoryWeightSum_def]

/-- Canonical parabolic estimating function `Φ_k(x) = ϕ_k^* + (γ_k / 2) ‖x - v_k‖^2 - ψ_k(x)`. -/
def canonicalPhi {n : ℕ} (ϕStar γ : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin n))
    (β : ℕ → ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ϕStar k + γ k / 2 * ‖x - v k‖ ^ 2 - memoryPsi β γ v k x

/-- Definitional formula for `canonicalPhi`. -/
theorem canonicalPhi_def {n : ℕ} (ϕStar γ : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin n))
    (β : ℕ → ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    canonicalPhi ϕStar γ v β k x = ϕStar k + γ k / 2 * ‖x - v k‖ ^ 2 - memoryPsi β γ v k x := rfl

/-- At `k = 0`, `canonicalPhi` reduces to `ϕStar 0 + γ 0 / 2 * ‖x - v 0‖^2`. -/
@[simp, grind =] theorem canonicalPhi_zero {n : ℕ} (ϕStar γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (β : ℕ → ℕ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    canonicalPhi ϕStar γ v β 0 x = ϕStar 0 + γ 0 / 2 * ‖x - v 0‖ ^ 2 := by simp [canonicalPhi_def]

/-- Moving `- memoryPsi` to the left-hand side isolates `ϕStar k + γ k / 2 * ‖x - v k‖^2`. -/
theorem canonicalPhi_add_memoryPsi {n : ℕ} (ϕStar γ : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin n))
    (β : ℕ → ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    canonicalPhi ϕStar γ v β k x + memoryPsi β γ v k x = ϕStar k + γ k / 2 * ‖x - v k‖ ^ 2 := by
  rw [canonicalPhi_def]; ring

private lemma sum_inner_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E) (y : E) :
    ⟪∑ i ∈ s, f i, y⟫ = ∑ i ∈ s, ⟪f i, y⟫ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, inner_add_left, ih]

private lemma strongConvexOn_quad_linear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (w : E) (d : ℝ) :
    StrongConvexOn Set.univ c (fun x : E ↦ c / 2 * ‖x‖ ^ 2 + ⟪w, x⟫ + d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real (a • x) (b • y), norm_sub_sq_real x y, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, mul_pow, mul_pow, eq_sub_of_add_eq hab]
    ring
  have hnorm : c / 2 * ‖a • x + b • y‖ ^ 2 =
      a * (c / 2 * ‖x‖ ^ 2) + b * (c / 2 * ‖y‖ ^ 2) - c / 2 * (a * b) * ‖x - y‖ ^ 2 := by
    linear_combination -(c / 2) * hid
  have hinner : ⟪w, a • x + b • y⟫ = a * ⟪w, x⟫ + b * ⟪w, y⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hd : d = a * d + b * d := by calc d = (a + b) * d := by rw [hab, one_mul]
    _ = a * d + b * d := by ring
  dsimp only; simp only [smul_eq_mul]; linarith

private lemma canonicalPhi_eq_quad_linear {n : ℕ} (ϕStar γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (β : ℕ → ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    canonicalPhi ϕStar γ v β k x =
      (γ k - memoryWeightSum β γ k) / 2 * ‖x‖ ^ 2 +
        ⟪memoryVec β γ v k - γ k • v k, x⟫ +
        (ϕStar k + γ k / 2 * ‖v k‖ ^ 2 -
          ∑ j ∈ Finset.Ico 1 k, β j k * (γ j / 2) * ‖v j‖ ^ 2) := by
  have hmem_exp : memoryPsi β γ v k x =
      memoryWeightSum β γ k / 2 * ‖x‖ ^ 2 - ⟪memoryVec β γ v k, x⟫ +
        ∑ j ∈ Finset.Ico 1 k, β j k * (γ j / 2) * ‖v j‖ ^ 2 := by
    rw [memoryPsi_def, memoryWeightSum_def, memoryVec_def, sum_inner_left]
    have hterm : ∀ j ∈ Finset.Ico 1 k,
        β j k * (γ j / 2) * ‖x - v j‖ ^ 2 =
          (β j k * γ j / 2) * ‖x‖ ^ 2 - ⟪(β j k * γ j) • v j, x⟫ +
            β j k * (γ j / 2) * ‖v j‖ ^ 2 := fun j _ ↦ by
      rw [norm_sub_sq_real x (v j), real_inner_smul_left, real_inner_comm x (v j)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Finset.sum_div]
  have hvk : γ k / 2 * ‖x - v k‖ ^ 2 =
      γ k / 2 * ‖x‖ ^ 2 - ⟪γ k • v k, x⟫ + γ k / 2 * ‖v k‖ ^ 2 := by
    rw [norm_sub_sq_real x (v k), real_inner_smul_left, real_inner_comm x (v k)]; ring
  rw [canonicalPhi_def, hvk, hmem_exp, inner_sub_left]; ring

/-- `canonicalPhi ϕStar γ v β k` is `(γ k - memoryWeightSum β γ k)`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_canonicalPhi {n : ℕ} (ϕStar γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (β : ℕ → ℕ → ℝ) (k : ℕ) :
    StrongConvexOn Set.univ (γ k - memoryWeightSum β γ k) (canonicalPhi ϕStar γ v β k) := by
  have hquad := strongConvexOn_quad_linear (γ k - memoryWeightSum β γ k)
    (memoryVec β γ v k - γ k • v k)
    (ϕStar k + γ k / 2 * ‖v k‖ ^ 2 - ∑ j ∈ Finset.Ico 1 k, β j k * (γ j / 2) * ‖v j‖ ^ 2)
  have heq : canonicalPhi ϕStar γ v β k = _ := funext (canonicalPhi_eq_quad_linear ϕStar γ v β k)
  rwa [heq]

/-- Under the memory curvature bound `memoryWeightSum β γ k ≤ γ k`, `canonicalPhi ϕStar γ v β k`
is convex on `Set.univ`. -/
theorem convexOn_canonicalPhi {n : ℕ} {ϕStar γ : ℕ → ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℕ → ℝ} {k : ℕ}
    (hmem : memoryWeightSum β γ k ≤ γ k) :
    ConvexOn ℝ Set.univ (canonicalPhi ϕStar γ v β k) :=
  strongConvexOn_zero.mp ((strongConvexOn_canonicalPhi ϕStar γ v β k).mono (sub_nonneg.mpr hmem))

/-- In the zero-memory case (`β = 0`) with `0 ≤ γ k`, `v k` globally minimizes
`canonicalPhi ϕStar γ v β k` on `Set.univ`. -/
theorem isMinOn_canonicalPhi_zero {n : ℕ} (ϕStar γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) {β : ℕ → ℕ → ℝ} (hβ : ∀ j m, β j m = 0)
    {k : ℕ} (hγ : 0 ≤ γ k) :
    IsMinOn (canonicalPhi ϕStar γ v β k) Set.univ (v k) := by
  rw [isMinOn_univ_iff]; intro x
  have hpsi : ∀ z, memoryPsi β γ v k z = 0 := fun z ↦ by
    rw [memoryPsi_def]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hβ j k]
  simp only [canonicalPhi_def, hpsi, sub_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, le_add_iff_nonneg_right]
  positivity

/-- In the zero-memory case (`β = 0`) with `0 < γ k`, `v k` is the unique global minimizer of
`canonicalPhi ϕStar γ v β k`. -/
theorem eq_of_isMinOn_canonicalPhi_zero {n : ℕ} {ϕStar γ : ℕ → ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℕ → ℝ} (hβ : ∀ j m, β j m = 0)
    {k : ℕ} (hγ : 0 < γ k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : IsMinOn (canonicalPhi ϕStar γ v β k) Set.univ x) : x = v k := by
  have hpsi : memoryPsi β γ v k x = 0 ∧ memoryPsi β γ v k (v k) = 0 := by
    simp only [memoryPsi_def]
    exact ⟨Finset.sum_eq_zero fun j _ ↦ by simp [hβ j k],
      Finset.sum_eq_zero fun j _ ↦ by simp [hβ j k]⟩
  have hle := isMinOn_univ_iff.mp hx (v k)
  simp only [canonicalPhi_def, hpsi.1, hpsi.2, sub_zero, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hle
  have hsq : γ k / 2 * ‖x - v k‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
  rcases mul_eq_zero.mp hsq with hγ0 | hnorm0
  · linarith
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-! ### 3. Center Update, Canonical Form Preservation, and Value-Update Analysis -/

/-- Parabolic center update
`v_+ = γ_+^{-1} • (((1 - α) γ_k) • v_k + α • (μ_fHat • y_k + memVec - r_k))`. -/
def stepCenter {n : ℕ} (μ_fHat α γ_k γ_next : ℝ)
    (y_k v_k r_k memVec : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  γ_next⁻¹ • (((1 - α) * γ_k) • v_k + α • (μ_fHat • y_k + memVec - r_k))

/-- Definitional formula for `stepCenter`. -/
theorem stepCenter_def {n : ℕ} (μ_fHat α γ_k γ_next : ℝ)
    (y_k v_k r_k memVec : EuclideanSpace ℝ (Fin n)) :
    stepCenter μ_fHat α γ_k γ_next y_k v_k r_k memVec =
      γ_next⁻¹ • (((1 - α) * γ_k) • v_k + α • (μ_fHat • y_k + memVec - r_k)) := rfl

/-- Centered difference formula for `stepCenter` relative to `y_k`. -/
theorem stepCenter_sub_eq {n : ℕ} {μ_fHat α γ_k γ_next : ℝ}
    {β : ℕ → ℕ → ℝ} {γ : ℕ → ℝ} {v : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hγ_next : γ_next = stepGamma α γ_k (μ_fHat + memoryWeightSum β γ k))
    (hγ_pos : 0 < γ_next) (y_k v_k r_k : EuclideanSpace ℝ (Fin n)) :
    stepCenter μ_fHat α γ_k γ_next y_k v_k r_k (memoryVec β γ v k) - y_k =
      γ_next⁻¹ • (((1 - α) * γ_k) • (v_k - y_k) +
        α • ((∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • (v j - y_k)) - r_k)) := by
  have hyk : y_k = γ_next⁻¹ • (γ_next • y_k) := by
    rw [smul_smul, inv_mul_cancel₀ hγ_pos.ne', one_smul]
  have hmem_sub : memoryVec β γ v k - memoryWeightSum β γ k • y_k =
      ∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • (v j - y_k) := by
    rw [memoryVec_def, memoryWeightSum_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  rw [stepCenter_def]
  conv_lhs => rhs; rw [hyk]
  rw [← smul_sub]
  congr 1
  rw [hγ_next, stepGamma_def, ← hmem_sub]
  module

/-- Exact scalar step contribution `ξ_k^{exact}` preserving the canonical parabolic form
`estPhi ... k x = canonicalPhi ϕStar γ v β k x` at every iteration. -/
def exactXi {n : ℕ} (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ _μ_fHat L_k α_k γ_k γ_next : ℝ) (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (y_k v_next : EuclideanSpace ℝ (Fin n)) : ℝ :=
  compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L_k y_k) +
    memoryPsi β γ v k y_k +
    1 / (2 * L_k) * ‖reducedCompositeGrad grad_fHat gHat τ L_k y_k‖ ^ 2 +
    (1 - α_k) * γ_k / (2 * α_k) * ‖y_k - v k‖ ^ 2 -
    γ_next / (2 * α_k) * ‖y_k - v_next‖ ^ 2

/-- Definitional formula for `exactXi`. -/
theorem exactXi_def {n : ℕ} (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ μ_fHat L_k α_k γ_k γ_next : ℝ) (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (y_k v_next : EuclideanSpace ℝ (Fin n)) :
    exactXi fHat gHat grad_fHat τ μ_fHat L_k α_k γ_k γ_next β γ v k y_k v_next =
      compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L_k y_k) +
        memoryPsi β γ v k y_k +
        1 / (2 * L_k) * ‖reducedCompositeGrad grad_fHat gHat τ L_k y_k‖ ^ 2 +
        (1 - α_k) * γ_k / (2 * α_k) * ‖y_k - v k‖ ^ 2 -
        γ_next / (2 * α_k) * ‖y_k - v_next‖ ^ 2 := rfl

/-- Expanded inner-product representation of `exactXi` after substituting `stepCenter_sub_eq`. -/
theorem exactXi_eq_expanded {n : ℕ} (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {τ μ_fHat L_k α_k γ_k γ_next : ℝ} {β : ℕ → ℕ → ℝ} {γ : ℕ → ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ} {y_k v_next : EuclideanSpace ℝ (Fin n)}
    (hα_pos : 0 < α_k) (hγ_pos : 0 < γ_next)
    (hγ_next : γ_next = stepGamma α_k γ_k (sigmaCurv μ_fHat β γ k))
    (hv_next : v_next = stepCenter μ_fHat α_k γ_k γ_next y_k (v k)
      (reducedCompositeGrad grad_fHat gHat τ L_k y_k) (memoryVec β γ v k)) :
    let r := reducedCompositeGrad grad_fHat gHat τ L_k y_k
    let M := ∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • (v j - y_k)
    exactXi fHat gHat grad_fHat τ μ_fHat L_k α_k γ_k γ_next β γ v k y_k v_next =
      compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L_k y_k) +
        memoryPsi β γ v k y_k + 1 / (2 * L_k) * ‖r‖ ^ 2 +
        (1 - α_k) * γ_k * sigmaCurv μ_fHat β γ k / (2 * γ_next) * ‖y_k - v k‖ ^ 2 -
        α_k / (2 * γ_next) * (‖r‖ ^ 2 + ‖M‖ ^ 2) + α_k / γ_next * ⟪M, r⟫ +
        (1 - α_k) * γ_k / γ_next * (⟪v k - y_k, r⟫ - ⟪M, v k - y_k⟫) := by
  dsimp only
  set r := reducedCompositeGrad grad_fHat gHat τ L_k y_k
  set M := ∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • (v j - y_k)
  have hγ_next' : γ_next = stepGamma α_k γ_k (μ_fHat + memoryWeightSum β γ k) := by
    rwa [← sigmaCurv_eq_add_memoryWeightSum]
  have hsub := stepCenter_sub_eq (v := v) hγ_next' hγ_pos y_k (v k) r
  rw [← hv_next] at hsub
  have hnorm_next :
      ‖y_k - v_next‖ ^ 2 =
        γ_next⁻¹ ^ 2 *
          (((1 - α_k) * γ_k) ^ 2 * ‖v k - y_k‖ ^ 2 +
            2 * ((1 - α_k) * γ_k * α_k * (⟪v k - y_k, M⟫ - ⟪v k - y_k, r⟫)) +
            α_k ^ 2 * (‖M‖ ^ 2 - 2 * ⟪M, r⟫ + ‖r‖ ^ 2)) := by
    rw [norm_sub_rev y_k v_next, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le),
      mul_pow, norm_add_sq_real (((1 - α_k) * γ_k) • (v k - y_k)) (α_k • (M - r)),
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, inner_sub_right, norm_sub_sq_real M r]
    ring
  have hσ_eq : γ_next - (1 - α_k) * γ_k = α_k * sigmaCurv μ_fHat β γ k := by
    rw [hγ_next, stepGamma_def]; ring
  have hα_ne : α_k ≠ 0 := hα_pos.ne'
  have hγ_ne : γ_next ≠ 0 := hγ_pos.ne'
  have hcomm : ⟪v k - y_k, M⟫ = ⟪M, v k - y_k⟫ := real_inner_comm _ _
  rw [exactXi_def, hnorm_next, norm_sub_rev (v k) y_k, hcomm]
  have hsplit :
      (1 - α_k) * γ_k / (2 * α_k) - γ_next / (2 * α_k) * (γ_next⁻¹ ^ 2 * ((1 - α_k) * γ_k) ^ 2) =
        (1 - α_k) * γ_k * (γ_next - (1 - α_k) * γ_k) / (2 * α_k * γ_next) := by
    field_simp [hα_ne, hγ_ne]
  have hcoef :
      (1 - α_k) * γ_k / (2 * α_k) * ‖y_k - v k‖ ^ 2 -
        γ_next / (2 * α_k) * (γ_next⁻¹ ^ 2 * (((1 - α_k) * γ_k) ^ 2 * ‖y_k - v k‖ ^ 2)) =
        (1 - α_k) * γ_k * sigmaCurv μ_fHat β γ k / (2 * γ_next) * ‖y_k - v k‖ ^ 2 := by
    rw [show (1 - α_k) * γ_k / (2 * α_k) * ‖y_k - v k‖ ^ 2 -
          γ_next / (2 * α_k) * (γ_next⁻¹ ^ 2 * (((1 - α_k) * γ_k) ^ 2 * ‖y_k - v k‖ ^ 2)) =
        ((1 - α_k) * γ_k / (2 * α_k) -
          γ_next / (2 * α_k) * (γ_next⁻¹ ^ 2 * ((1 - α_k) * γ_k) ^ 2)) * ‖y_k - v k‖ ^ 2 by ring,
      hsplit, hσ_eq]
    field_simp [hα_ne, hγ_ne]
  field_simp [hα_ne, hγ_ne] at hcoef ⊢
  linarith [hcoef]

/-- Repaired canonical-form preservation theorem: under the recursions for `γ`, `v`, and `ϕStar`
using `exactXi` and `- Ψ`, `estPhi ... (memoryPsi β γ v) k x = canonicalPhi ϕStar γ v β k x` holds
for all `k` and `x`. -/
theorem estPhi_eq_canonicalPhi {n : ℕ} {Φ₀ fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ μ_fHat Ψ : ℝ} {α L γ ϕStar : ℕ → ℝ}
    {y v : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℕ → ℝ}
    (hΦ₀ : ∀ x, Φ₀ x = ϕStar 0 + γ 0 / 2 * ‖x - v 0‖ ^ 2)
    (hα : ∀ k, 0 < α k) (hγ_pos : ∀ k, 0 < γ (k + 1))
    (hγ : ∀ k, γ (k + 1) = stepGamma (α k) (γ k) (sigmaCurv μ_fHat β γ k))
    (hv : ∀ k, v (k + 1) = stepCenter μ_fHat (α k) (γ k) (γ (k + 1)) (y k) (v k)
      (reducedCompositeGrad grad_fHat gHat τ (L k) (y k)) (memoryVec β γ v k))
    (hϕStar : ∀ k, ϕStar (k + 1) = (1 - α k) * ϕStar k - Ψ +
      α k * exactXi fHat gHat grad_fHat τ μ_fHat (L k) (α k) (γ k) (γ (k + 1))
        β γ v k (y k) (v (k + 1))) :
    ∀ k x, estPhi Φ₀ fHat gHat grad_fHat τ μ_fHat Ψ α L y (memoryPsi β γ v) k x =
      canonicalPhi ϕStar γ v β k x := by
  intro k; induction k with
  | zero => intro x; rw [estPhi_zero, canonicalPhi_zero, hΦ₀ x]
  | succ k ih =>
    intro x
    set r := reducedCompositeGrad grad_fHat gHat τ (L k) (y k)
    set d := x - y k
    have hα_ne : α k ≠ 0 := (hα k).ne'
    have hγ_ne : γ (k + 1) ≠ 0 := (hγ_pos k).ne'
    have hmem_exp :
        memoryPsi β γ v k x - memoryPsi β γ v k (y k) =
          memoryWeightSum β γ k / 2 * ‖d‖ ^ 2 +
            ⟪∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • (y k - v j), d⟫ := by
      rw [memoryPsi_def, memoryPsi_def, memoryWeightSum_def, sum_inner_left,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.Ico 1 k,
          β j k * (γ j / 2) * ‖x - v j‖ ^ 2 - β j k * (γ j / 2) * ‖y k - v j‖ ^ 2 =
            (β j k * γ j / 2) * ‖d‖ ^ 2 + ⟪(β j k * γ j) • (y k - v j), d⟫ := fun j _ ↦ by
        rw [show x - v j = d + (y k - v j) by dsimp only [d]; abel,
          norm_add_sq_real d (y k - v j), real_inner_smul_left, real_inner_comm d (y k - v j)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_div]
    have hvk_exp : ‖x - v k‖ ^ 2 - ‖y k - v k‖ ^ 2 = ‖d‖ ^ 2 + 2 * ⟪y k - v k, d⟫ := by
      rw [show x - v k = d + (y k - v k) by dsimp only [d]; abel,
        norm_add_sq_real d (y k - v k), real_inner_comm d (y k - v k)]; ring
    have hv_succ_exp :
        ‖x - v (k + 1)‖ ^ 2 - ‖y k - v (k + 1)‖ ^ 2 = ‖d‖ ^ 2 + 2 * ⟪y k - v (k + 1), d⟫ := by
      rw [show x - v (k + 1) = d + (y k - v (k + 1)) by dsimp only [d]; abel,
        norm_add_sq_real d (y k - v (k + 1)), real_inner_comm d (y k - v (k + 1))]; ring
    have hγ_next' : γ (k + 1) = stepGamma (α k) (γ k) (μ_fHat + memoryWeightSum β γ k) := by
      rw [hγ k, sigmaCurv_eq_add_memoryWeightSum]
    have hsub := stepCenter_sub_eq (v := v) hγ_next' (hγ_pos k) (y k) (v k) r
    rw [← hv k] at hsub
    have hsum_neg :
        -(∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • (v j - y k)) =
          ∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • (y k - v j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_neg, neg_sub]
    have hcenter_eq :
        γ (k + 1) • (y k - v (k + 1)) =
          ((1 - α k) * γ k) • (y k - v k) +
            α k • ((∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • (y k - v j)) + r) := by
      rw [show y k - v (k + 1) = -(v (k + 1) - y k) by abel, hsub, smul_neg, smul_smul,
        mul_inv_cancel₀ hγ_ne, one_smul]
      rw [show -(((1 - α k) * γ k) • (v k - y k) +
          α k • ((∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • (v j - y k)) - r)) =
          ((1 - α k) * γ k) • (y k - v k) +
          α k • (-(∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • (v j - y k)) + r) by module, hsum_neg]
    have hinner_eq := congrArg (fun u ↦ ⟪u, d⟫) hcenter_eq
    simp only [inner_add_left, real_inner_smul_left] at hinner_eq
    have hγ_split :
        γ (k + 1) / 2 = (1 - α k) * γ k / 2 + α k * (memoryWeightSum β γ k / 2 + μ_fHat / 2) := by
      rw [hγ k, sigmaCurv_eq_add_memoryWeightSum, stepGamma_def]; ring
    rw [estPhi_succ, ih x, canonicalPhi_add_memoryPsi, canonicalPhi_def, hϕStar k, exactXi_def]
    have h1 :
        α k * (memoryPsi β γ v k (y k) + (1 - α k) * γ k / (2 * α k) * ‖y k - v k‖ ^ 2 -
            γ (k + 1) / (2 * α k) * ‖y k - v (k + 1)‖ ^ 2) =
          α k * memoryPsi β γ v k (y k) + (1 - α k) * (γ k / 2 * ‖y k - v k‖ ^ 2) -
            γ (k + 1) / 2 * ‖y k - v (k + 1)‖ ^ 2 := by field_simp [hα_ne]
    have hdiff_zero :
        (1 - α k) * (γ k / 2 * ‖x - v k‖ ^ 2) +
            α k * (memoryPsi β γ v k x + ⟪r, d⟫ + μ_fHat / 2 * ‖d‖ ^ 2) -
          (α k * (memoryPsi β γ v k (y k) + (1 - α k) * γ k / (2 * α k) * ‖y k - v k‖ ^ 2 -
              γ (k + 1) / (2 * α k) * ‖y k - v (k + 1)‖ ^ 2) +
            γ (k + 1) / 2 * ‖x - v (k + 1)‖ ^ 2) = 0 := by
      rw [h1]
      linear_combination (1 - α k) * γ k / 2 * hvk_exp + α k * hmem_exp -
        γ (k + 1) / 2 * hv_succ_exp - ‖d‖ ^ 2 * hγ_split - hinner_eq
    change _ = _; linarith [hdiff_zero]

/-- Published scalar step expression `ξ_k` combining the composite value, gradient-mapping
residual, and parabolic memory norms. -/
def paperXi {n : ℕ} (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ μ_fHat L_k α_k γ_k γ_next : ℝ) (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (v xPhiStar : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (y_k : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let r := reducedCompositeGrad grad_fHat gHat τ L_k y_k
  let T := compositeGradMap grad_fHat gHat τ L_k y_k
  let σ_k := sigmaCurv μ_fHat β γ k
  compositeObjective fHat gHat τ T +
    1 / (2 * L_k) * ‖r‖ ^ 2 +
    ∑ j ∈ Finset.Ico 1 k, β j k * γ j * ‖y_k - v j‖ ^ 2 -
    L_k ^ 2 * α_k / (2 * γ_next) * ‖y_k - T‖ ^ 2 +
    γ_k * (1 - α_k) * σ_k / (2 * γ_next) * ‖y_k - v k‖ ^ 2 +
    (1 - α_k) * γ_k / (α_k * γ_next) * ‖xPhiStar k - v k‖ ^ 2 +
    ∑ j ∈ Finset.Ico 1 (k + 1), β j (k + 1) * γ j / (2 * α_k) * ‖xPhiStar (k + 1) - v j‖ ^ 2 +
    α_k * (1 - α_k) / γ_next * ∑ j ∈ Finset.Ico 1 k, β j k * γ j * ⟪v j - y_k, r⟫ +
    α_k ^ 2 / γ_next * ∑ j ∈ Finset.Ico 1 k, β j k * γ j * (‖v j - y_k‖ * ‖r‖) +
    γ_k * (1 - α_k) / γ_next *
      (⟪v k - y_k, r⟫ + ∑ j ∈ Finset.Ico 1 k, β j k * γ j * (‖y_k - v j‖ * ‖y_k - v k‖))

/-- Definitional formula for `paperXi`. -/
theorem paperXi_def {n : ℕ} (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ μ_fHat L_k α_k γ_k γ_next : ℝ) (β : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (v xPhiStar : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (y_k : EuclideanSpace ℝ (Fin n)) :
    paperXi fHat gHat grad_fHat τ μ_fHat L_k α_k γ_k γ_next β γ v xPhiStar k y_k =
      compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L_k y_k) +
        1 / (2 * L_k) * ‖reducedCompositeGrad grad_fHat gHat τ L_k y_k‖ ^ 2 +
        ∑ j ∈ Finset.Ico 1 k, β j k * γ j * ‖y_k - v j‖ ^ 2 -
        L_k ^ 2 * α_k / (2 * γ_next) *
          ‖y_k - compositeGradMap grad_fHat gHat τ L_k y_k‖ ^ 2 +
        γ_k * (1 - α_k) * sigmaCurv μ_fHat β γ k / (2 * γ_next) * ‖y_k - v k‖ ^ 2 +
        (1 - α_k) * γ_k / (α_k * γ_next) * ‖xPhiStar k - v k‖ ^ 2 +
        ∑ j ∈ Finset.Ico 1 (k + 1),
          β j (k + 1) * γ j / (2 * α_k) * ‖xPhiStar (k + 1) - v j‖ ^ 2 +
        α_k * (1 - α_k) / γ_next *
          ∑ j ∈ Finset.Ico 1 k,
            β j k * γ j * ⟪v j - y_k, reducedCompositeGrad grad_fHat gHat τ L_k y_k⟫ +
        α_k ^ 2 / γ_next *
          ∑ j ∈ Finset.Ico 1 k,
            β j k * γ j * (‖v j - y_k‖ * ‖reducedCompositeGrad grad_fHat gHat τ L_k y_k‖) +
        γ_k * (1 - α_k) / γ_next *
          (⟪v k - y_k, reducedCompositeGrad grad_fHat gHat τ L_k y_k⟫ +
            ∑ j ∈ Finset.Ico 1 k, β j k * γ j * (‖y_k - v j‖ * ‖y_k - v k‖)) := rfl

/-- In the memoryless case (`β = 0`) with `xPhiStar k = v k`, `exactXi` and `paperXi` coincide
exactly. -/
theorem exactXi_eq_paperXi_of_zero_memory {n : ℕ}
    (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {τ μ_fHat L_k α_k γ_k γ_next : ℝ} {β : ℕ → ℕ → ℝ} {γ : ℕ → ℝ}
    {v xPhiStar : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ} {y_k v_next : EuclideanSpace ℝ (Fin n)}
    (hβ : ∀ j m, β j m = 0) (hα_pos : 0 < α_k) (hγ_pos : 0 < γ_next)
    (hγ_next : γ_next = stepGamma α_k γ_k (sigmaCurv μ_fHat β γ k))
    (hv_next : v_next = stepCenter μ_fHat α_k γ_k γ_next y_k (v k)
      (reducedCompositeGrad grad_fHat gHat τ L_k y_k) (memoryVec β γ v k))
    (hxStar : xPhiStar k = v k) :
    exactXi fHat gHat grad_fHat τ μ_fHat L_k α_k γ_k γ_next β γ v k y_k v_next =
      paperXi fHat gHat grad_fHat τ μ_fHat L_k α_k γ_k γ_next β γ v xPhiStar k y_k := by
  have hexp := exactXi_eq_expanded fHat gHat grad_fHat hα_pos hγ_pos hγ_next hv_next
  dsimp only at hexp
  have hM : ∑ j ∈ Finset.Ico 1 k, (β j k * γ j) • (v j - y_k) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [hβ j k]
  have hpsi : memoryPsi β γ v k y_k = 0 := by
    rw [memoryPsi_def]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hβ j k]
  have hr_norm : ‖reducedCompositeGrad grad_fHat gHat τ L_k y_k‖ ^ 2 =
      L_k ^ 2 * ‖y_k - compositeGradMap grad_fHat gHat τ L_k y_k‖ ^ 2 := by
    rw [reducedCompositeGrad_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hexp, hM, hpsi, paperXi_def, hxStar]
  simp only [hβ, zero_mul, mul_zero, zero_div, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, inner_zero_left, Finset.sum_const_zero]
  rw [hr_norm]; ring

/-- Explicit `Fin 1` counterexample showing that with non-zero memory weights `β` satisfying the
curvature budget `memoryWeightSum β γ k ≤ min (γ k) μ_fHat`, `paperXi` strictly exceeds
`exactXi` at `k = 2` and updating `ϕStar` by `paperXi` violates the generalized composite
estimating-sequence upper bound at `k = 3`. -/
theorem counterexample_lemma3_paperXi :
    let fHat : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let grad_fHat : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let gHat : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let τ : ℝ := 1
    let μ_fHat : ℝ := 1
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let L : ℕ → ℝ := fun k ↦ if k < 2 then 4 else 3
    let β : ℕ → ℕ → ℝ := fun j k ↦ if j = 1 ∧ k = 2 then 1 / 2 else 0
    let γ := scheduleGamma μ_fHat 1 L β
    let α := scheduleAlpha μ_fHat 1 L β
    let v : ℕ → EuclideanSpace ℝ (Fin 1) := 0
    let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦
      if k = 2 then EuclideanSpace.single (0 : Fin 1) (1 : ℝ) else 0
    let Φ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let xPhiStar : ℕ → EuclideanSpace ℝ (Fin 1) := 0
    let ϕStarPaper : ℕ → ℝ := Nat.rec 0 fun k acc ↦
      (1 - α k) * acc + α k * paperXi fHat gHat grad_fHat τ μ_fHat (L k) (α k) (γ k)
        (γ (k + 1)) β γ v xPhiStar k (y k)
    TauCeti.HasLipschitzGrad 1 fHat grad_fHat ∧ StrongConvexOn Set.univ μ_fHat fHat ∧
      ConvexOn ℝ Set.univ gHat ∧ 0 < τ ∧ (∀ k, 1 ≤ L k) ∧ (∀ k, α k ∈ Set.Ioo 0 1) ∧
      ¬ Summable α ∧ (∀ j k, β j k ∈ Set.Icc 0 1) ∧
      (∀ k, memoryWeightSum β γ k ≤ min (γ k) μ_fHat) ∧
      (∀ k, ∀ x ∈ Q, 0 ≤ memoryPsi β γ v k x ∧ memoryPsi β γ v k x ≤ 1 / 4) ∧
      (∀ k, IsMinOn (canonicalPhi ϕStarPaper γ v β k) Q (xPhiStar k)) ∧
      (∀ k, v (k + 1) = stepCenter μ_fHat (α k) (γ k) (γ (k + 1)) (y k) (v k)
        (reducedCompositeGrad grad_fHat gHat τ (L k) (y k)) (memoryVec β γ v k)) ∧
      exactXi fHat gHat grad_fHat τ μ_fHat (L 2) (α 2) (γ 2) (γ 3) β γ v 2 (y 2) (v 3) <
        paperXi fHat gHat grad_fHat τ μ_fHat (L 2) (α 2) (γ 2) (γ 3) β γ v xPhiStar 2 (y 2) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Q ∧
      estLambda α 3 * Φ₀ 0 +
          (1 - estLambda α 3) * (compositeObjective fHat gHat τ 0 - memoryPsi β γ v 3 0) <
        canonicalPhi ϕStarPaper γ v β 3 0 := by
  dsimp only
  set fHat : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  set grad_fHat : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  set gHat : EuclideanSpace ℝ (Fin 1) → ℝ := 0
  set L : ℕ → ℝ := fun k ↦ if k < 2 then 4 else 3
  set β : ℕ → ℕ → ℝ := fun j k ↦ if j = 1 ∧ k = 2 then 1 / 2 else 0
  set γ := scheduleGamma 1 1 L β
  set α := scheduleAlpha 1 1 L β
  set v : ℕ → EuclideanSpace ℝ (Fin 1) := 0
  set y : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦
    if k = 2 then EuclideanSpace.single (0 : Fin 1) (1 : ℝ) else 0
  set Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  set xPhiStar : ℕ → EuclideanSpace ℝ (Fin 1) := 0
  set ϕStarPaper : ℕ → ℝ := Nat.rec 0 fun k acc ↦
    (1 - α k) * acc + α k * paperXi fHat gHat grad_fHat 1 1 (L k) (α k) (γ k)
      (γ (k + 1)) β γ v xPhiStar k (y k)
  have hα_def : ∀ k, α k = scheduleAlpha 1 1 L β k := fun _ ↦ rfl
  have hγ_def : ∀ k, γ k = scheduleGamma 1 1 L β k := fun _ ↦ rfl
  have hsmooth : TauCeti.HasLipschitzGrad 1 fHat grad_fHat := TauCeti.hasLipschitzGrad_half_norm_sq
  have hstrong : StrongConvexOn Set.univ (1 : ℝ) fHat := by
    have hq := strongConvexOn_quad_linear (E := EuclideanSpace ℝ (Fin 1)) 1 0 0
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 +
        ⟪(0 : EuclideanSpace ℝ (Fin 1)), x⟫ + 0) = fHat := by ext x; simp [fHat]; ring
    rwa [heq] at hq
  have hg_conv : ConvexOn ℝ Set.univ gHat := convexOn_const 0 convex_univ
  have hL_ge : ∀ k, 1 ≤ L k := fun k ↦ by dsimp only [L]; split_ifs <;> norm_num
  have hL_pos : ∀ k, 0 < L k := fun k ↦ lt_of_lt_of_le zero_lt_one (hL_ge k)
  have hγ0 : γ 0 = 1 := scheduleGamma_zero _ _ _ _
  have hα0 : α 0 = 1 / 2 := by
    rw [hα_def, scheduleAlpha_def, ← hγ_def, hγ0, sigmaCurv_zero, stepAlpha_def,
      show L 0 = 4 by simp [L],
      show (1 - 1 : ℝ) ^ 2 + 4 * 4 * 1 = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hγ1 : γ 1 = 1 := by
    rw [hγ_def, scheduleGamma_succ_eq_stepGamma_scheduleAlpha, ← hα_def, ← hγ_def, hα0, hγ0,
      sigmaCurv_zero, stepGamma_def]; norm_num
  have hα1 : α 1 = 1 / 2 := by
    rw [hα_def, scheduleAlpha_def, ← hγ_def, hγ1, sigmaCurv_one, stepAlpha_def,
      show L 1 = 4 by simp [L],
      show (1 - 1 : ℝ) ^ 2 + 4 * 4 * 1 = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hγ2 : γ 2 = 1 := by
    rw [hγ_def, scheduleGamma_succ_eq_stepGamma_scheduleAlpha, ← hα_def, ← hγ_def, hα1, hγ1,
      sigmaCurv_one, stepGamma_def]; norm_num
  have hsum_eq : ∀ k, memoryWeightSum β γ k = if k = 2 then 1 / 2 else 0 := fun k ↦ by
    rw [memoryWeightSum_def]; split_ifs with hk
    · subst hk; rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, hγ1]; simp [β]
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [β, hk]
  have hσ2 : sigmaCurv 1 β γ 2 = 3 / 2 := by
    rw [sigmaCurv_eq_add_memoryWeightSum, hsum_eq 2]; norm_num
  have hα2 : α 2 = 2 / 3 := by
    rw [hα_def, scheduleAlpha_def, ← hγ_def, hγ2, hσ2, stepAlpha_def, show L 2 = 3 by simp [L],
      show (3 / 2 - 1 : ℝ) ^ 2 + 4 * 3 * 1 = (7 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hγ3 : γ 3 = 4 / 3 := by
    rw [hγ_def, scheduleGamma_succ_eq_stepGamma_scheduleAlpha, ← hα_def, ← hγ_def, hα2, hγ2, hσ2,
      stepGamma_def]; norm_num
  have hσ_range : ∀ k, 1 ≤ sigmaCurv 1 β γ k ∧ sigmaCurv 1 β γ k ≤ L k := fun k ↦ by
    rw [sigmaCurv_eq_add_memoryWeightSum, hsum_eq k]; dsimp only [L]; split_ifs <;> norm_num
  have hcomb := gamma_ge_convex_comb (γ₀ := 1) (μ_fHat := 1) (L := L)
    (σ := sigmaCurv 1 β γ) (γ := γ) (α := α) (scheduleGamma_zero _ _ _ _)
    (fun j ↦ scheduleAlpha_def _ _ _ _ j)
    (fun j ↦ scheduleGamma_succ_eq_stepGamma_scheduleAlpha _ _ _ _ j)
    zero_le_one zero_le_one hL_pos hσ_range
  have hγ_ge_one : ∀ k, 1 ≤ γ k := fun k ↦ by linarith [(hcomb k).2]
  have hmem_cond : ∀ k, memoryWeightSum β γ k ≤ min (γ k) 1 := fun k ↦ by
    rw [hsum_eq k]; split_ifs with hk
    · subst hk; rw [hγ2]; norm_num
    · exact le_min (by linarith [hγ_ge_one k]) zero_le_one
  have hα_range : ∀ k, α k ∈ Set.Ioo 0 1 := fun k ↦ by
    have hσ_lt : sigmaCurv 1 β γ k < L k := by
      rw [sigmaCurv_eq_add_memoryWeightSum, hsum_eq k]; dsimp only [L]; split_ifs <;> norm_num
    refine ⟨?_, ?_⟩
    · rw [hα_def, scheduleAlpha_def]
      exact stepAlpha_pos (hL_pos k) (hcomb k).1 (by linarith [(hσ_range k).1])
        (Or.inr (by linarith [(hσ_range k).1]))
    · rw [hα_def, scheduleAlpha_def]; exact stepAlpha_lt_one (hL_pos k) (hcomb k).1 hσ_lt
  have hα_ge_half : ∀ k, 1 / 2 ≤ α k := fun k ↦ by
    rcases Nat.lt_trichotomy k 2 with hk_lt | rfl | _
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> linarith [hα0, hα1]
    · linarith [hα2]
    · have hL_le : L k ≤ 4 := by dsimp only [L]; split_ifs <;> norm_num
      have hmul : L k * α k ^ 2 = γ (k + 1) := by
        rw [hα_def, scheduleAlpha_def, ← hγ_def,
          mul_stepAlpha_sq_eq_stepGamma (hL_pos k) (hcomb k).1, ← scheduleAlpha_def,
          ← scheduleGamma_succ_eq_stepGamma_scheduleAlpha]
      have h1_le : 1 ≤ L k * α k ^ 2 := by linarith [hγ_ge_one (k + 1)]
      have hsq : 1 / 4 ≤ α k ^ 2 := by nlinarith
      nlinarith [(hα_range k).1]
  have hnot_sum : ¬ Summable α := fun hs ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero (1 / 2) (by norm_num)
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hα_range N).1.le] at hlt; linarith [hα_ge_half N]
  have hT_eq : ∀ L_k (yk : EuclideanSpace ℝ (Fin 1)), 0 < L_k →
      compositeGradMap grad_fHat gHat 1 L_k yk = (1 - 1 / L_k) • yk := fun L_k yk hLk ↦ by
    have h0 : (fun z : EuclideanSpace ℝ (Fin 1) ↦ ((1 * gHat z : ℝ) : EReal)) = 0 := by
      ext z; simp [gHat]
    rw [compositeGradMap_def, h0, TauCeti.proxGradStep_zero_regularizer,
      Real.coe_toNNReal (1 / L_k) (one_div_nonneg.mpr hLk.le)]
    dsimp only [grad_fHat, id_eq]; module
  have hr_eq : ∀ L_k (yk : EuclideanSpace ℝ (Fin 1)), 0 < L_k →
      reducedCompositeGrad grad_fHat gHat 1 L_k yk = yk := fun L_k yk hLk ↦ by
    rw [reducedCompositeGrad_def, hT_eq L_k yk hLk, show yk - (1 - 1 / L_k) • yk =
      (1 / L_k) • yk by module, smul_smul, mul_one_div_cancel hLk.ne', one_smul]
  have hv_eq : ∀ k, v (k + 1) = stepCenter 1 (α k) (γ k) (γ (k + 1)) (y k) (v k)
      (reducedCompositeGrad grad_fHat gHat 1 (L k) (y k)) (memoryVec β γ v k) := fun k ↦ by
    have hmem0 : memoryVec β γ v k = 0 := by
      rw [memoryVec_def]; exact Finset.sum_eq_zero fun j _ ↦ by simp [v]
    rw [stepCenter_def, hr_eq (L k) (y k) (hL_pos k), hmem0]; simp [v]
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hy2 : y 2 = e := by simp [y, e]
  have hT2 : compositeGradMap grad_fHat gHat 1 (L 2) (y 2) = (2 / 3 : ℝ) • e := by
    rw [hT_eq (L 2) (y 2) (hL_pos 2), show L 2 = 3 by simp [L], hy2]; norm_num
  have hr2 : reducedCompositeGrad grad_fHat gHat 1 (L 2) (y 2) = e := by
    rw [hr_eq (L 2) (y 2) (hL_pos 2), hy2]
  have hpsi2 : memoryPsi β γ v 2 (y 2) = 1 / 4 := by
    rw [memoryPsi_def, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, hγ1, hy2]
    simp [β, v, he_norm]; norm_num
  have hnormT : ‖(2 / 3 : ℝ) • e‖ ^ 2 = 4 / 9 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he_norm]; norm_num
  have hexact2 :
      exactXi fHat gHat grad_fHat 1 1 (L 2) (α 2) (γ 2) (γ 3) β γ v 2 (y 2) (v 3) = -1 / 9 := by
    rw [exactXi_def, hT2, hr2, hpsi2, show L 2 = 3 by simp [L], hα2, hγ2, hγ3, hy2]
    simp only [fHat, gHat, compositeObjective_def, Pi.zero_apply, mul_zero, add_zero, v,
      sub_zero, hnormT, he_norm, one_pow, mul_one]; norm_num
  have hpaper2 :
      paperXi fHat gHat grad_fHat 1 1 (L 2) (α 2) (γ 2) (γ 3) β γ v xPhiStar 2 (y 2) =
        113 / 144 := by
    have hIco : Finset.Ico 1 2 = {1} := by decide
    have hsum1 : ∑ j ∈ Finset.Ico 1 2, β j 2 * γ j * ‖y 2 - v j‖ ^ 2 = 1 / 2 := by
      rw [hIco, Finset.sum_singleton, hγ1, hy2]; simp [β, v, he_norm]
    have hsum2 : ∑ j ∈ Finset.Ico 1 3, β j 3 * γ j / (2 * α 2) * ‖xPhiStar 3 - v j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [β]
    have hsum3 : ∑ j ∈ Finset.Ico 1 2, β j 2 * γ j * ⟪v j - y 2, e⟫ = -1 / 2 := by
      rw [hIco, Finset.sum_singleton, hγ1, hy2]; simp [β, v, inner_neg_left, he_norm]; norm_num
    have hsum4 : ∑ j ∈ Finset.Ico 1 2, β j 2 * γ j * (‖v j - y 2‖ * ‖e‖) = 1 / 2 := by
      rw [hIco, Finset.sum_singleton, hγ1, hy2]; simp [β, v, norm_neg, he_norm]
    have hsum5 : ∑ j ∈ Finset.Ico 1 2, β j 2 * γ j * (‖y 2 - v j‖ * ‖y 2 - v 2‖) = 1 / 2 := by
      rw [hIco, Finset.sum_singleton, hγ1, hy2]; simp [β, v, he_norm]
    have hnormT_diff : ‖y 2 - (2 / 3 : ℝ) • e‖ ^ 2 = 1 / 9 := by
      rw [hy2, show e - (2 / 3 : ℝ) • e = (1 / 3 : ℝ) • e by module,
        norm_smul, Real.norm_of_nonneg (by norm_num), he_norm]; norm_num
    have hinner_v2 : ⟪(v 2 : EuclideanSpace ℝ (Fin 1)) - y 2, e⟫ = -1 := by
      rw [hy2]; simp [v, inner_neg_left, he_norm]
    rw [paperXi_def, hT2, hr2, hsum1, hsum2, hsum3, hsum4, hsum5, hnormT_diff, hinner_v2,
      show L 2 = 3 by simp [L], hα2, hγ2, hγ3, hσ2]
    simp only [fHat, gHat, compositeObjective_def, Pi.zero_apply, mul_zero, add_zero, hnormT]
    rw [hy2]; simp only [v, xPhiStar, Pi.zero_apply, sub_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, he_norm, one_pow, mul_one]
    norm_num
  have hpaper01 : ∀ k < 2,
      paperXi fHat gHat grad_fHat 1 1 (L k) (α k) (γ k) (γ (k + 1)) β γ v xPhiStar k (y k) =
        0 := fun k hk ↦ by
    have hyk : y k = 0 := by simp [y, hk.ne]
    rw [paperXi_def, hT_eq (L k) (y k) (hL_pos k), hr_eq (L k) (y k) (hL_pos k), hyk, smul_zero]
    simp [fHat, gHat, compositeObjective_def, v, xPhiStar, β]
  have hϕ1 : ϕStarPaper 1 = 0 := by
    change (1 - α 0) * (0 : ℝ) + α 0 * _ = 0; rw [hpaper01 0 (by norm_num)]; ring
  have hϕ2 : ϕStarPaper 2 = 0 := by
    change (1 - α 1) * ϕStarPaper 1 + α 1 * _ = 0; rw [hϕ1, hpaper01 1 (by norm_num)]; ring
  have hϕ3 : ϕStarPaper 3 = 113 / 216 := by
    change (1 - α 2) * ϕStarPaper 2 + α 2 * _ = 113 / 216; rw [hϕ2, hpaper2, hα2]; norm_num
  have hψ_Q : ∀ k, ∀ x ∈ Q, 0 ≤ memoryPsi β γ v k x ∧ memoryPsi β γ v k x ≤ 1 / 4 := fun k x hx ↦ by
    refine ⟨memoryPsi_nonneg v (fun j _ ↦ by dsimp only [β]; split_ifs <;> norm_num)
      (fun j _ ↦ (hcomb j).1) x, ?_⟩
    rw [memoryPsi_def]; by_cases hk : k = 2
    · subst hk; rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, hγ1]
      have hx_norm : ‖x‖ ≤ 1 := by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hx
      have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      simp only [β, and_self, ↓reduceIte, v, Pi.zero_apply, sub_zero]; linarith
    · rw [Finset.sum_eq_zero fun j _ ↦ by simp [β, hk]]; norm_num
  have hmin_Q : ∀ k, IsMinOn (canonicalPhi ϕStarPaper γ v β k) Q (xPhiStar k) := by
    intro k; rw [isMinOn_iff]; intro x _
    have hvec : memoryVec β γ v k = 0 := by
      rw [memoryVec_def]; exact Finset.sum_eq_zero fun j _ ↦ by simp [v]
    have hrew : canonicalPhi ϕStarPaper γ v β k x =
        ϕStarPaper k + (γ k - memoryWeightSum β γ k) / 2 * ‖x‖ ^ 2 := by
      rw [canonicalPhi_eq_quad_linear, hvec]; simp [v]; ring
    have h0 : canonicalPhi ϕStarPaper γ v β k (xPhiStar k) = ϕStarPaper k := by
      simp [canonicalPhi_def, memoryPsi_def, v, xPhiStar]
    have hc : 0 ≤ γ k - memoryWeightSum β γ k :=
      sub_nonneg.mpr ((hmem_cond k).trans (min_le_left _ _))
    rw [hrew, h0, le_add_iff_nonneg_right]; positivity
  have hviol : estLambda α 3 * (‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 / 2) +
      (1 - estLambda α 3) * (compositeObjective fHat gHat 1 0 - memoryPsi β γ v 3 0) <
      canonicalPhi ϕStarPaper γ v β 3 0 := by
    have hpsi3 : memoryPsi β γ v 3 0 = 0 := by
      rw [memoryPsi_def]; exact Finset.sum_eq_zero fun j _ ↦ by simp [β]
    have hcan3 : canonicalPhi ϕStarPaper γ v β 3 0 = 113 / 216 := by
      rw [canonicalPhi_def, hpsi3, hϕ3]; simp [v]
    rw [hcan3, hpsi3]; simp [fHat, gHat, compositeObjective_def]
  refine ⟨hsmooth, hstrong, hg_conv, zero_lt_one, hL_ge, hα_range, hnot_sum,
    fun j k ↦ by split_ifs <;> norm_num, hmem_cond, hψ_Q, hmin_Q, hv_eq, ?_,
    Metric.mem_closedBall_self zero_le_one, hviol⟩
  rw [hexact2, hpaper2]; norm_num

/-! ### 4. Linear Coupling and Zero-Memory One-Step Descent -/

/-- Linear coupling iterate `y_k` combining `x_k`, `v_k`, and `memoryVec`. -/
def couplingY {n : ℕ} (α γ_k γ_next memSum : ℝ)
    (x_k v_k memVec : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (γ_next + α * γ_k + α ^ 2 * memSum)⁻¹ •
    (γ_next • x_k + (α * γ_k) • v_k + α ^ 2 • memVec)

/-- Definitional formula for `couplingY`. -/
theorem couplingY_def {n : ℕ} (α γ_k γ_next memSum : ℝ)
    (x_k v_k memVec : EuclideanSpace ℝ (Fin n)) :
    couplingY α γ_k γ_next memSum x_k v_k memVec =
      (γ_next + α * γ_k + α ^ 2 * memSum)⁻¹ •
        (γ_next • x_k + (α * γ_k) • v_k + α ^ 2 • memVec) := rfl

/-- Balanced-combination cancellation identity for `couplingY`:
`(x_k - y_k) + (α γ_k / γ_next) • (v_k - y_k) + (α^2 / γ_next) • (memVec - memSum • y_k) = 0`. -/
theorem couplingY_zero_comb {n : ℕ} {α γ_k γ_next memSum : ℝ}
    (hγ_next : γ_next ≠ 0) (hden : 0 < γ_next + α * γ_k + α ^ 2 * memSum)
    (x_k v_k memVec : EuclideanSpace ℝ (Fin n)) :
    let y_k := couplingY α γ_k γ_next memSum x_k v_k memVec
    (x_k - y_k) + (α * γ_k / γ_next) • (v_k - y_k) +
        (α ^ 2 / γ_next) • (memVec - memSum • y_k) = 0 := by
  dsimp only
  set y_k := couplingY α γ_k γ_next memSum x_k v_k memVec
  apply smul_right_injective (EuclideanSpace ℝ (Fin n)) hγ_next
  dsimp only
  rw [smul_zero]
  have hscaled :
      γ_next • ((x_k - y_k) + (α * γ_k / γ_next) • (v_k - y_k) +
          (α ^ 2 / γ_next) • (memVec - memSum • y_k)) =
        (γ_next • x_k + (α * γ_k) • v_k + α ^ 2 • memVec) -
          (γ_next + α * γ_k + α ^ 2 * memSum) • y_k := by
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hγ_next]
    simp only [smul_sub, smul_smul]
    module
  have hy_smul : (γ_next + α * γ_k + α ^ 2 * memSum) • y_k =
      γ_next • x_k + (α * γ_k) • v_k + α ^ 2 • memVec := by
    rw [show y_k = _ from couplingY_def α γ_k γ_next memSum x_k v_k memVec,
      smul_smul, mul_inv_cancel₀ hden.ne', one_smul]
  rw [hscaled, hy_smul, sub_self]

/-- Zero-memory one-step descent: if `F(x_k) ≤ ϕStar_k`, then after one accepted composite gradient
step at `y_k`, `F(T_{L_k}(y_k)) ≤ (1 - α_k) ϕStar_k + α_k exactXi ...`. -/
theorem compositeObjective_le_step_phiStar_zero_memory {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ_fHat L_k α_k γ_k γ_next ϕStar_k τ : ℝ} {γ : ℕ → ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ} {x_k y_k v_next : EuclideanSpace ℝ (Fin n)}
    (hf_deriv : ∀ z, HasFDerivAt fHat (innerSL ℝ (grad_fHat z)) z)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat) (hμ : 0 ≤ μ_fHat)
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL : 0 < L_k) (hγ_k : 0 ≤ γ_k)
    (hα : α_k = stepAlpha L_k γ_k μ_fHat) (hα_pos : 0 < α_k) (hα_le : α_k ≤ 1)
    (hγ_next : γ_next = stepGamma α_k γ_k μ_fHat)
    (hy : y_k = couplingY α_k γ_k γ_next 0 x_k (v k) 0)
    (hv_next : v_next = stepCenter μ_fHat α_k γ_k γ_next y_k (v k)
      (reducedCompositeGrad grad_fHat gHat τ L_k y_k) 0)
    (hAccept :
      compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L_k y_k) ≤
        compositeModel fHat gHat grad_fHat τ L_k y_k
          (compositeGradMap grad_fHat gHat τ L_k y_k))
    (hx_k : compositeObjective fHat gHat τ x_k ≤ ϕStar_k) :
    compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L_k y_k) ≤
      (1 - α_k) * ϕStar_k +
        α_k * exactXi fHat gHat grad_fHat τ μ_fHat L_k α_k γ_k γ_next 0 γ v k y_k v_next := by
  have hquad_eq : L_k * α_k ^ 2 = γ_next := by
    rw [hγ_next, hα, mul_stepAlpha_sq_eq_stepGamma hL hγ_k, ← hα]
  have hγ_next_pos : 0 < γ_next := by rw [← hquad_eq]; positivity
  have hden_pos : 0 < γ_next + α_k * γ_k + α_k ^ 2 * 0 := by
    rw [mul_zero, add_zero]; exact add_pos_of_pos_of_nonneg hγ_next_pos (mul_nonneg hα_pos.le hγ_k)
  have hσ_eq : sigmaCurv μ_fHat 0 γ k = μ_fHat := by rw [sigmaCurv_def]; simp
  have hmem0 : memoryVec 0 γ v k = 0 := by rw [memoryVec_def]; simp
  have hpsi0 : memoryPsi 0 γ v k y_k = 0 := by rw [memoryPsi_def]; simp
  have hexp := exactXi_eq_expanded (τ := τ) (L_k := L_k) (v := v) (y_k := y_k) (v_next := v_next)
    fHat gHat grad_fHat hα_pos hγ_next_pos (by rw [hγ_next, hσ_eq]) (by rw [hv_next, hmem0])
  dsimp only at hexp
  set T := compositeGradMap grad_fHat gHat τ L_k y_k
  set r := reducedCompositeGrad grad_fHat gHat τ L_k y_k
  have hM0 : ∑ j ∈ Finset.Ico 1 k, ((0 : ℕ → ℕ → ℝ) j k * γ j) • (v j - y_k) = 0 := by simp
  rw [hM0, hpsi0, hσ_eq] at hexp
  have hlow := compositeObjective_ge_of_model_le hf_deriv hf_strong hg hτ hL hAccept x_k
  have h1_sub_α : 0 ≤ 1 - α_k := sub_nonneg.mpr hα_le
  have hcomb_y := couplingY_zero_comb hγ_next_pos.ne' hden_pos x_k (v k) 0
  dsimp only at hcomb_y
  rw [← hy, zero_smul, sub_zero, smul_zero, add_zero] at hcomb_y
  have hinner_cancel :
      (1 - α_k) * ⟪r, x_k - y_k⟫ + α_k * ((1 - α_k) * γ_k / γ_next * ⟪v k - y_k, r⟫) = 0 := by
    have h0 := congrArg (fun u ↦ (1 - α_k) * ⟪u, r⟫) hcomb_y
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, mul_zero] at h0
    rw [real_inner_comm r (x_k - y_k)] at h0; linear_combination h0
  have hr_cancel :
      (1 - α_k) * (1 / (2 * L_k) * ‖r‖ ^ 2) +
          α_k * (1 / (2 * L_k) * ‖r‖ ^ 2 - α_k / (2 * γ_next) *
            (‖r‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2)) = 0 := by
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [← hquad_eq]; have hL_ne : L_k ≠ 0 := hL.ne'; have hα_ne : α_k ≠ 0 := hα_pos.ne'
    field_simp; ring
  have hnn1 : 0 ≤ (1 - α_k) * (μ_fHat / 2 * ‖x_k - y_k‖ ^ 2) := by positivity
  have hnn2 : 0 ≤ α_k * ((1 - α_k) * γ_k * μ_fHat / (2 * γ_next) * ‖y_k - v k‖ ^ 2) := by
    positivity
  have hmul1 := mul_le_mul_of_nonneg_left hx_k h1_sub_α
  have hmul2 := mul_le_mul_of_nonneg_left hlow h1_sub_α
  rw [hexp]
  simp only [inner_zero_left, sub_zero, mul_zero, add_zero] at hinner_cancel ⊢
  linarith [hmul1, hmul2, hnn1, hnn2, hinner_cancel, hr_cancel]

end Papers.arxiv_2510_02965

end
