module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Quanquan Gu, "Variance-Aware
   Feel-Good Thompson Sampling for Contextual Bandits", arXiv:2511.02123 (v1),
   https://arxiv.org/abs/2511.02123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.MeanInequalities
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Generalized Eluder Dimension and Generalized Decoupling Coefficient

Formalization of the generalized Eluder dimension (Definition 3.2), the generalized decoupling
coefficient (Definition 5.1), and the general complexity comparison inequality bounding the
generalized decoupling coefficient by the generalized Eluder dimension (Proposition 5.3, proved in
Appendix A.2) from Xuheng Li and Quanquan Gu,
*Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`).

## Main declarations

* `Papers.arxiv_2511_02123.IsUnitIntervalBoundedClass`: predicate requiring every reward
  function in a class `ℱ : Set (𝒳 × 𝒜 → ℝ)` to take values in `[0, 1]`.
* `Papers.arxiv_2511_02123.eluderSqDist`, `Papers.arxiv_2511_02123.generalizedEluderDimSeq`,
  `Papers.arxiv_2511_02123.generalizedEluderDim`: squared one-step Eluder uncertainty
  $\mathcal{D}^2_{\lambda, \mathcal{F}}(z; z_{[t-1]}, \boldsymbol{\beta}_{[t-1]})$, trajectory
  Eluder dimension $\dim_\lambda(\mathcal{F}, Z, \boldsymbol{\beta})$, and worst-case generalized
  Eluder dimension $\dim_{\lambda, \epsilon, T}(\mathcal{F})$ (Definition 3.2).
* `Papers.arxiv_2511_02123.IsDecouplingBound`,
  `Papers.arxiv_2511_02123.genDecouplingCoeffSeq`,
  `Papers.arxiv_2511_02123.genDecouplingCoeff`: trajectory generalized decoupling coefficient
  $\dc_\lambda(\mathcal{F}, Z, \boldsymbol{\beta})$ and worst-case generalized decoupling
  coefficient $\dc_{\lambda, \epsilon, T}(\mathcal{F})$ (Definition 5.1), with attainment,
  bounds $0 \le \dc_{\lambda, \epsilon, T}(\mathcal{F}) \le T$, and zero-coefficient rigidity
  `eq_of_genDecouplingCoeff_le_zero`.
* `Papers.arxiv_2511_02123.genDecouplingCoeff_le_generalizedEluderDim`: Proposition 5.3, proving
  $\dc_{\lambda, \epsilon, T}(\mathcal{F}) \le \dim_{\lambda, \epsilon, T}(\mathcal{F})$ for every
  `[0, 1]`-bounded reward function class `ℱ`.

## Source correspondence

* `camera_ready.tex`:
  * Section 3.1, Definition 3.2 (lines 264–270): `eluderSqDist`, `generalizedEluderDimSeq`,
    `generalizedEluderDim`.
  * Section 5, Definition 5.1, Eq. (5.1) (`\label{eq:def_gen_DC}`, lines 331–337):
    `IsDecouplingBound`, `genDecouplingCoeffSeq`, `genDecouplingCoeff`.
  * Section 5, Proposition 5.3 (`\label{prop:general_GDC}`, lines 357–359) and Appendix A.2
    (lines 578–600): `genDecouplingCoeffSeq_le_generalizedEluderDimSeq`,
    `genDecouplingCoeff_le_generalizedEluderDim`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_02123

section RewardClass

variable {𝒳 𝒜 : Type*}

/-- A reward function class `ℱ : Set (𝒳 × 𝒜 → ℝ)` is `[0, 1]`-bounded if every function `f ∈ ℱ`
maps every context-action pair `z : 𝒳 × 𝒜` into `Set.Icc 0 1`. -/
def IsUnitIntervalBoundedClass (ℱ : Set (𝒳 × 𝒜 → ℝ)) : Prop :=
  ∀ f ∈ ℱ, ∀ z : 𝒳 × 𝒜, f z ∈ Set.Icc (0 : ℝ) 1

/-- Unfolding lemma for `IsUnitIntervalBoundedClass`. -/
theorem isUnitIntervalBoundedClass_iff {ℱ : Set (𝒳 × 𝒜 → ℝ)} :
    IsUnitIntervalBoundedClass ℱ ↔ ∀ f ∈ ℱ, ∀ z : 𝒳 × 𝒜, 0 ≤ f z ∧ f z ≤ 1 := by
  rfl

/-- Difference of two functions in a `[0, 1]`-bounded class has absolute value at most `1`. -/
theorem abs_sub_le_one_of_mem {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {f₁ f₂ : 𝒳 × 𝒜 → ℝ} (hf₁ : f₁ ∈ ℱ) (hf₂ : f₂ ∈ ℱ) (z : 𝒳 × 𝒜) :
    |f₁ z - f₂ z| ≤ 1 := by
  obtain ⟨h10, h11⟩ := hℱ f₁ hf₁ z
  obtain ⟨h20, h21⟩ := hℱ f₂ hf₂ z
  rw [abs_le]
  constructor <;> linarith

/-- Difference of two functions in a `[0, 1]`-bounded class is at most `1`. -/
theorem sub_le_one_of_mem {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {f₁ f₂ : 𝒳 × 𝒜 → ℝ} (hf₁ : f₁ ∈ ℱ) (hf₂ : f₂ ∈ ℱ) (z : 𝒳 × 𝒜) :
    f₁ z - f₂ z ≤ 1 :=
  (le_abs_self _).trans (abs_sub_le_one_of_mem hℱ hf₁ hf₂ z)

/-- Squared difference of two functions in a `[0, 1]`-bounded class is at most `1`. -/
theorem sq_sub_le_one_of_mem {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {f₁ f₂ : 𝒳 × 𝒜 → ℝ} (hf₁ : f₁ ∈ ℱ) (hf₂ : f₂ ∈ ℱ) (z : 𝒳 × 𝒜) :
    (f₁ z - f₂ z) ^ 2 ≤ 1 := by
  have habs := abs_sub_le_one_of_mem hℱ hf₁ hf₂ z
  nlinarith [abs_nonneg (f₁ z - f₂ z), sq_abs (f₁ z - f₂ z)]

end RewardClass

/-! ### Generalized Eluder Dimension (Definition 3.2) -/

section GeneralizedEluder

variable {𝒳 𝒜 : Type*}

/-- Pointwise Eluder ratio for a pair of candidate functions `(f₁, f₂)` at context-action pair `z`
given history `(z_hist, β_hist)` of length `k` and regularization `lam > 0`:
`(f₁ z - f₂ z)^2 / (lam + ∑ s : Fin k, β_hist s * (f₁ (z_hist s) - f₂ (z_hist s))^2)`. -/
noncomputable def eluderPairRatio (lam : ℝ) {k : ℕ} (z : 𝒳 × 𝒜) (z_hist : Fin k → 𝒳 × 𝒜)
    (β_hist : Fin k → ℝ) (f₁ f₂ : 𝒳 × 𝒜 → ℝ) : ℝ :=
  (f₁ z - f₂ z) ^ 2 / (lam + ∑ s : Fin k, β_hist s * (f₁ (z_hist s) - f₂ (z_hist s)) ^ 2)

/-- Unfolding lemma for `eluderPairRatio`. -/
theorem eluderPairRatio_def (lam : ℝ) {k : ℕ} (z : 𝒳 × 𝒜) (z_hist : Fin k → 𝒳 × 𝒜)
    (β_hist : Fin k → ℝ) (f₁ f₂ : 𝒳 × 𝒜 → ℝ) :
    eluderPairRatio lam z z_hist β_hist f₁ f₂ =
      (f₁ z - f₂ z) ^ 2 /
        (lam + ∑ s : Fin k, β_hist s * (f₁ (z_hist s) - f₂ (z_hist s)) ^ 2) :=
  rfl

/-- Denominator positivity for `eluderPairRatio` when `0 < lam` and `∀ s, 0 ≤ β_hist s`. -/
theorem eluderPairRatio_denom_pos {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (z_hist : Fin k → 𝒳 × 𝒜)
    {β_hist : Fin k → ℝ} (hβ : ∀ s, 0 ≤ β_hist s) (f₁ f₂ : 𝒳 × 𝒜 → ℝ) :
    0 < lam + ∑ s : Fin k, β_hist s * (f₁ (z_hist s) - f₂ (z_hist s)) ^ 2 := by
  have hsum : 0 ≤ ∑ s : Fin k, β_hist s * (f₁ (z_hist s) - f₂ (z_hist s)) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hβ s) (sq_nonneg _)
  linarith

/-- Nonnegativity of `eluderPairRatio`. -/
theorem eluderPairRatio_nonneg {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (z : 𝒳 × 𝒜)
    (z_hist : Fin k → 𝒳 × 𝒜) {β_hist : Fin k → ℝ} (hβ : ∀ s, 0 ≤ β_hist s)
    (f₁ f₂ : 𝒳 × 𝒜 → ℝ) :
    0 ≤ eluderPairRatio lam z z_hist β_hist f₁ f₂ :=
  div_nonneg (sq_nonneg _) (eluderPairRatio_denom_pos hlam z_hist hβ f₁ f₂).le

/-- Upper bound `eluderPairRatio ≤ 1 / lam` for `[0, 1]`-bounded functions. -/
theorem eluderPairRatio_le_inv_lam {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (z : 𝒳 × 𝒜) (z_hist : Fin k → 𝒳 × 𝒜)
    {β_hist : Fin k → ℝ} (hβ : ∀ s, 0 ≤ β_hist s) {f₁ f₂ : 𝒳 × 𝒜 → ℝ}
    (hf₁ : f₁ ∈ ℱ) (hf₂ : f₂ ∈ ℱ) :
    eluderPairRatio lam z z_hist β_hist f₁ f₂ ≤ 1 / lam := by
  rw [eluderPairRatio_def]
  have hnum := sq_sub_le_one_of_mem hℱ hf₁ hf₂ z
  have hsum : 0 ≤ ∑ s : Fin k, β_hist s * (f₁ (z_hist s) - f₂ (z_hist s)) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hβ s) (sq_nonneg _)
  exact div_le_div₀ zero_le_one hnum hlam (by linarith)

/-- Squared one-step Eluder uncertainty
$\mathcal{D}^2_{\lambda, \mathcal{F}}(z; z_{[t-1]}, \boldsymbol{\beta}_{[t-1]})$,
defined as the supremum of `eluderPairRatio` over `f₁, f₂ ∈ ℱ`. -/
noncomputable def eluderSqDist (ℱ : Set (𝒳 × 𝒜 → ℝ)) (lam : ℝ) {k : ℕ} (z : 𝒳 × 𝒜)
    (z_hist : Fin k → 𝒳 × 𝒜) (β_hist : Fin k → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f₁ ∈ ℱ, ∃ f₂ ∈ ℱ, r = eluderPairRatio lam z z_hist β_hist f₁ f₂}

/-- Boundedness above of the set defining `eluderSqDist`. -/
theorem bddAbove_eluderPairRatio_set {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (z : 𝒳 × 𝒜) (z_hist : Fin k → 𝒳 × 𝒜)
    {β_hist : Fin k → ℝ} (hβ : ∀ s, 0 ≤ β_hist s) :
    BddAbove {r : ℝ | ∃ f₁ ∈ ℱ, ∃ f₂ ∈ ℱ, r = eluderPairRatio lam z z_hist β_hist f₁ f₂} := by
  refine ⟨1 / lam, ?_⟩
  rintro r ⟨f₁, hf₁, f₂, hf₂, rfl⟩
  exact eluderPairRatio_le_inv_lam hℱ hlam z z_hist hβ hf₁ hf₂

/-- Every pair `(f₁, f₂)` in `ℱ` has `eluderPairRatio ≤ eluderSqDist`. -/
theorem eluderPairRatio_le_eluderSqDist {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (z : 𝒳 × 𝒜) (z_hist : Fin k → 𝒳 × 𝒜)
    {β_hist : Fin k → ℝ} (hβ : ∀ s, 0 ≤ β_hist s) {f₁ f₂ : 𝒳 × 𝒜 → ℝ}
    (hf₁ : f₁ ∈ ℱ) (hf₂ : f₂ ∈ ℱ) :
    eluderPairRatio lam z z_hist β_hist f₁ f₂ ≤ eluderSqDist ℱ lam z z_hist β_hist :=
  le_csSup (bddAbove_eluderPairRatio_set hℱ hlam z z_hist hβ) ⟨f₁, hf₁, f₂, hf₂, rfl⟩

/-- Nonnegativity of `eluderSqDist` when `ℱ` is nonempty. -/
theorem eluderSqDist_nonneg {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hne : ℱ.Nonempty)
    {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (z : 𝒳 × 𝒜) (z_hist : Fin k → 𝒳 × 𝒜)
    {β_hist : Fin k → ℝ} (hβ : ∀ s, 0 ≤ β_hist s) :
    0 ≤ eluderSqDist ℱ lam z z_hist β_hist := by
  obtain ⟨f₀, hf₀⟩ := hne
  refine Real.sSup_nonneg ?_
  rintro r ⟨f₁, _, f₂, _, rfl⟩
  exact eluderPairRatio_nonneg hlam z z_hist hβ f₁ f₂

/-- Upper bound `eluderSqDist ≤ 1 / lam`. -/
theorem eluderSqDist_le_inv_lam {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    (hne : ℱ.Nonempty) {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (z : 𝒳 × 𝒜)
    (z_hist : Fin k → 𝒳 × 𝒜) {β_hist : Fin k → ℝ} (hβ : ∀ s, 0 ≤ β_hist s) :
    eluderSqDist ℱ lam z z_hist β_hist ≤ 1 / lam := by
  obtain ⟨f₀, hf₀⟩ := hne
  refine csSup_le ⟨eluderPairRatio lam z z_hist β_hist f₀ f₀, ⟨f₀, hf₀, f₀, hf₀, rfl⟩⟩ ?_
  rintro r ⟨f₁, hf₁, f₂, hf₂, rfl⟩
  exact eluderPairRatio_le_inv_lam hℱ hlam z z_hist hβ hf₁ hf₂

/-- Key quadratic domination inequality for the Eluder uncertainty: for any `f₁, f₂ ∈ ℱ`,
`(f₁ z - f₂ z)^2 ≤ eluderSqDist * (lam + ∑ s, β_hist s * (f₁ (z_hist s) - f₂ (z_hist s))^2)`. -/
theorem sq_sub_le_eluderSqDist_mul {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (z : 𝒳 × 𝒜) (z_hist : Fin k → 𝒳 × 𝒜)
    {β_hist : Fin k → ℝ} (hβ : ∀ s, 0 ≤ β_hist s) {f₁ f₂ : 𝒳 × 𝒜 → ℝ}
    (hf₁ : f₁ ∈ ℱ) (hf₂ : f₂ ∈ ℱ) :
    (f₁ z - f₂ z) ^ 2 ≤
      eluderSqDist ℱ lam z z_hist β_hist *
        (lam + ∑ s : Fin k, β_hist s * (f₁ (z_hist s) - f₂ (z_hist s)) ^ 2) := by
  have hpos := eluderPairRatio_denom_pos hlam z_hist hβ f₁ f₂
  have hle := eluderPairRatio_le_eluderSqDist hℱ hlam z z_hist hβ hf₁ hf₂
  rw [eluderPairRatio_def, div_le_iff₀ hpos] at hle
  exact hle

/-- Trajectory generalized Eluder dimension $\dim_\lambda(\mathcal{F}, Z, \boldsymbol{\beta})$. -/
noncomputable def generalizedEluderDimSeq (ℱ : Set (𝒳 × 𝒜 → ℝ)) (lam : ℝ) {T : ℕ}
    (Z : Fin T → 𝒳 × 𝒜) (β : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, min 1
    (β t * eluderSqDist ℱ lam (Z t)
      (fun s : Fin t.1 ↦ Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)
      (fun s : Fin t.1 ↦ β ⟨s.1, Nat.lt_trans s.2 t.2⟩))

/-- `generalizedEluderDimSeq` is nonnegative when `ℱ` is nonempty and `∀ t, 0 ≤ β t`. -/
theorem generalizedEluderDimSeq_nonneg {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hne : ℱ.Nonempty)
    {lam : ℝ} (hlam : 0 < lam) {T : ℕ} (Z : Fin T → 𝒳 × 𝒜) {β : Fin T → ℝ}
    (hβ : ∀ t, 0 ≤ β t) :
    0 ≤ generalizedEluderDimSeq ℱ lam Z β := by
  refine Finset.sum_nonneg fun t _ ↦ le_min zero_le_one ?_
  refine mul_nonneg (hβ t) ?_
  exact eluderSqDist_nonneg hne hlam _ _ fun s ↦ hβ ⟨s.1, Nat.lt_trans s.2 t.2⟩

/-- `generalizedEluderDimSeq` is at most `T`. -/
theorem generalizedEluderDimSeq_le_card (ℱ : Set (𝒳 × 𝒜 → ℝ)) (lam : ℝ) {T : ℕ}
    (Z : Fin T → 𝒳 × 𝒜) (β : Fin T → ℝ) :
    generalizedEluderDimSeq ℱ lam Z β ≤ T := by
  calc generalizedEluderDimSeq ℱ lam Z β
      ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ min_le_left _ _
    _ = T := by simp

/-- Worst-case generalized Eluder dimension $\dim_{\lambda, \epsilon, T}(\mathcal{F})$:
supremum of $\dim_\lambda(\mathcal{F}, Z, \boldsymbol{\beta})$ over all sequences $Z$ of length
$T$ and positive weights $0 < \beta_t \le \epsilon$. -/
noncomputable def generalizedEluderDim (ℱ : Set (𝒳 × 𝒜 → ℝ)) (lam eps : ℝ) (T : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (Z : Fin T → 𝒳 × 𝒜) (β : Fin T → ℝ),
    (∀ t, 0 < β t) ∧ (∀ t, β t ≤ eps) ∧ r = generalizedEluderDimSeq ℱ lam Z β}

/-- Upper bound `generalizedEluderDimSeq ≤ generalizedEluderDim` for admissible `(Z, β)`. -/
theorem generalizedEluderDimSeq_le_generalizedEluderDim (ℱ : Set (𝒳 × 𝒜 → ℝ))
    (lam : ℝ) {eps : ℝ} {T : ℕ} {Z : Fin T → 𝒳 × 𝒜} {β : Fin T → ℝ}
    (hβ_pos : ∀ t, 0 < β t) (hβ_le : ∀ t, β t ≤ eps) :
    generalizedEluderDimSeq ℱ lam Z β ≤ generalizedEluderDim ℱ lam eps T := by
  refine le_csSup ⟨(T : ℝ), ?_⟩ ⟨Z, β, hβ_pos, hβ_le, rfl⟩
  rintro r ⟨Z', β', _, _, rfl⟩
  exact generalizedEluderDimSeq_le_card ℱ lam Z' β'

/-- Nonnegativity of `generalizedEluderDim` when `ℱ` is nonempty and `0 < eps`. -/
theorem generalizedEluderDim_nonneg {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hne : ℱ.Nonempty)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (T : ℕ) :
    0 ≤ generalizedEluderDim ℱ lam eps T := by
  by_cases h𝒳 : Nonempty (𝒳 × 𝒜)
  · obtain ⟨z₀⟩ := h𝒳
    have hle := generalizedEluderDimSeq_le_generalizedEluderDim ℱ lam
      (Z := fun _ : Fin T ↦ z₀) (β := fun _ : Fin T ↦ eps)
      (fun _ ↦ heps) (fun _ ↦ le_rfl)
    exact (generalizedEluderDimSeq_nonneg hne hlam _ fun _ ↦ heps.le).trans hle
  · by_cases hT : T = 0
    · subst hT
      have h0 : generalizedEluderDimSeq ℱ lam (fun i : Fin 0 ↦ Fin.elim0 i)
          (fun i : Fin 0 ↦ Fin.elim0 i) = 0 := by simp [generalizedEluderDimSeq]
      exact h0.symm.le.trans (generalizedEluderDimSeq_le_generalizedEluderDim ℱ lam
        (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i))
    · have hemp : {r : ℝ | ∃ (Z : Fin T → 𝒳 × 𝒜) (β : Fin T → ℝ),
          (∀ t, 0 < β t) ∧ (∀ t, β t ≤ eps) ∧ r = generalizedEluderDimSeq ℱ lam Z β} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro Z
        exact False.elim (h𝒳 ⟨Z ⟨0, Nat.pos_of_ne_zero hT⟩⟩)
      rw [generalizedEluderDim, hemp, Real.sSup_empty]

end GeneralizedEluder

/-! ### Generalized Decoupling Coefficient (Definition 5.1) -/

section GeneralizedDecoupling

variable {𝒳 𝒜 : Type*}

/-- Predicate asserting that `D ≥ 0` satisfies the generalized decoupling inequality on
`(ℱ, lam, Z, β)` for every `f_star ∈ ℱ`, every sequence `f : Fin T → 𝒳 × 𝒜 → ℝ` with
`∀ t, f t ∈ ℱ`, and every `γ > 0`:
`∑ t, (f t (Z t) - f_star (Z t)) ≤ ∑ t, (γ / β t) * ∑ s < t, β s * (f t (Z s) - f_star (Z s))^2 +`
`γ * lam * ∑ t, 1 / β t + (1 + 1 / (4 * γ)) * D`. -/
def IsDecouplingBound (ℱ : Set (𝒳 × 𝒜 → ℝ)) (lam : ℝ) {T : ℕ}
    (Z : Fin T → 𝒳 × 𝒜) (β : Fin T → ℝ) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ f_star ∈ ℱ, ∀ f : Fin T → 𝒳 × 𝒜 → ℝ, (∀ t, f t ∈ ℱ) → ∀ γ : ℝ, 0 < γ →
    ∑ t : Fin T, (f t (Z t) - f_star (Z t)) ≤
      ∑ t : Fin T, (γ / β t) *
        ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
          (f t (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) - f_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 +
      γ * lam * ∑ t : Fin T, 1 / β t +
      (1 + 1 / (4 * γ)) * D

/-- `D = T` is always a valid decoupling bound for any `[0, 1]`-bounded class `ℱ`,
regularization `0 ≤ lam`, and positive weights `0 < β t`. -/
theorem isDecouplingBound_card {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {lam : ℝ} (hlam : 0 ≤ lam) {T : ℕ} (Z : Fin T → 𝒳 × 𝒜) {β : Fin T → ℝ}
    (hβ : ∀ t, 0 < β t) :
    IsDecouplingBound ℱ lam Z β T := by
  refine ⟨Nat.cast_nonneg T, fun f_star hf_star f hf γ hγ ↦ ?_⟩
  have hlhs : ∑ t : Fin T, (f t (Z t) - f_star (Z t)) ≤ T := by
    calc ∑ t : Fin T, (f t (Z t) - f_star (Z t))
        ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦
          sub_le_one_of_mem hℱ (hf t) hf_star (Z t)
      _ = T := by simp
  have ht1 : 0 ≤ ∑ t : Fin T, (γ / β t) *
      ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
        (f t (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) - f_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (div_nonneg hγ.le (hβ t).le)
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hβ _).le (sq_nonneg _))
  have ht2 : 0 ≤ γ * lam * ∑ t : Fin T, 1 / β t :=
    mul_nonneg (mul_nonneg hγ.le hlam)
      (Finset.sum_nonneg fun t _ ↦ div_nonneg zero_le_one (hβ t).le)
  have ht3 : (T : ℝ) ≤ (1 + 1 / (4 * γ)) * T := by
    have hfac : (1 : ℝ) ≤ 1 + 1 / (4 * γ) :=
      le_add_of_nonneg_right (div_nonneg zero_le_one (by positivity))
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  linarith

/-- Trajectory generalized decoupling coefficient $\dc_\lambda(\mathcal{F}, Z, \boldsymbol{\beta})$:
infimum of all `D ≥ 0` satisfying `IsDecouplingBound ℱ lam Z β D`. -/
noncomputable def genDecouplingCoeffSeq (ℱ : Set (𝒳 × 𝒜 → ℝ)) (lam : ℝ) {T : ℕ}
    (Z : Fin T → 𝒳 × 𝒜) (β : Fin T → ℝ) : ℝ :=
  sInf {D : ℝ | IsDecouplingBound ℱ lam Z β D}

/-- `genDecouplingCoeffSeq` is nonnegative. -/
theorem genDecouplingCoeffSeq_nonneg (ℱ : Set (𝒳 × 𝒜 → ℝ)) (lam : ℝ) {T : ℕ}
    (Z : Fin T → 𝒳 × 𝒜) (β : Fin T → ℝ) :
    0 ≤ genDecouplingCoeffSeq ℱ lam Z β :=
  Real.sInf_nonneg fun _ hD ↦ hD.1

/-- `genDecouplingCoeffSeq` is bounded above by any decoupling bound `D`. -/
theorem genDecouplingCoeffSeq_le_of_isDecouplingBound {ℱ : Set (𝒳 × 𝒜 → ℝ)} {lam : ℝ} {T : ℕ}
    {Z : Fin T → 𝒳 × 𝒜} {β : Fin T → ℝ} {D : ℝ}
    (hD : IsDecouplingBound ℱ lam Z β D) :
    genDecouplingCoeffSeq ℱ lam Z β ≤ D :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ hD

/-- `genDecouplingCoeffSeq` is at most `T`. -/
theorem genDecouplingCoeffSeq_le_card {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {lam : ℝ} (hlam : 0 ≤ lam) {T : ℕ} (Z : Fin T → 𝒳 × 𝒜) {β : Fin T → ℝ}
    (hβ : ∀ t, 0 < β t) :
    genDecouplingCoeffSeq ℱ lam Z β ≤ T :=
  genDecouplingCoeffSeq_le_of_isDecouplingBound (isDecouplingBound_card hℱ hlam Z hβ)

/-- Attainment: `genDecouplingCoeffSeq ℱ lam Z β` itself satisfies `IsDecouplingBound`
whenever the admissible set is nonempty (in particular for any `[0, 1]`-bounded class `ℱ` with
`0 ≤ lam` and `∀ t, 0 < β t`). -/
theorem isDecouplingBound_genDecouplingCoeffSeq {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (hℱ : IsUnitIntervalBoundedClass ℱ) {lam : ℝ} (hlam : 0 ≤ lam) {T : ℕ}
    (Z : Fin T → 𝒳 × 𝒜) {β : Fin T → ℝ} (hβ : ∀ t, 0 < β t) :
    IsDecouplingBound ℱ lam Z β (genDecouplingCoeffSeq ℱ lam Z β) := by
  refine ⟨genDecouplingCoeffSeq_nonneg ℱ lam Z β, fun f_star hf_star f hf γ hγ ↦ ?_⟩
  set L := ∑ t : Fin T, (f t (Z t) - f_star (Z t))
  set A := ∑ t : Fin T, (γ / β t) *
      ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
        (f t (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) - f_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 +
    γ * lam * ∑ t : Fin T, 1 / β t
  set c := 1 + 1 / (4 * γ)
  have hc : 0 < c := by positivity
  have hne : {D : ℝ | IsDecouplingBound ℱ lam Z β D}.Nonempty :=
    ⟨T, isDecouplingBound_card hℱ hlam Z hβ⟩
  have hlow : (L - A) / c ≤ genDecouplingCoeffSeq ℱ lam Z β := by
    refine le_csInf hne fun D hD ↦ ?_
    rw [div_le_iff₀ hc]
    have hD_ineq := hD.2 f_star hf_star f hf γ hγ
    linarith
  rw [div_le_iff₀ hc] at hlow
  linarith

/-- Worst-case generalized decoupling coefficient $\dc_{\lambda, \epsilon, T}(\mathcal{F})$:
supremum of $\dc_\lambda(\mathcal{F}, Z, \boldsymbol{\beta})$ over all sequences $Z$ of length
$T$ and weights $0 < \beta_t \le \epsilon$. -/
noncomputable def genDecouplingCoeff (ℱ : Set (𝒳 × 𝒜 → ℝ)) (lam eps : ℝ) (T : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (Z : Fin T → 𝒳 × 𝒜) (β : Fin T → ℝ),
    (∀ t, 0 < β t) ∧ (∀ t, β t ≤ eps) ∧ r = genDecouplingCoeffSeq ℱ lam Z β}

/-- Upper bound `genDecouplingCoeffSeq ≤ genDecouplingCoeff` for admissible `(Z, β)`. -/
theorem genDecouplingCoeffSeq_le_genDecouplingCoeff {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (hℱ : IsUnitIntervalBoundedClass ℱ) {lam : ℝ} (hlam : 0 ≤ lam) {eps : ℝ} {T : ℕ}
    {Z : Fin T → 𝒳 × 𝒜} {β : Fin T → ℝ} (hβ_pos : ∀ t, 0 < β t) (hβ_le : ∀ t, β t ≤ eps) :
    genDecouplingCoeffSeq ℱ lam Z β ≤ genDecouplingCoeff ℱ lam eps T := by
  refine le_csSup ⟨(T : ℝ), ?_⟩ ⟨Z, β, hβ_pos, hβ_le, rfl⟩
  rintro r ⟨Z', β', hβ'_pos, _, rfl⟩
  exact genDecouplingCoeffSeq_le_card hℱ hlam Z' hβ'_pos

/-- Nonnegativity of `genDecouplingCoeff` when `ℱ` is `[0, 1]`-bounded, `0 ≤ lam`, `0 < eps`,
and `𝒳 × 𝒜` is nonempty (or `T = 0`). -/
theorem genDecouplingCoeff_nonneg {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {lam eps : ℝ} (hlam : 0 ≤ lam) (heps : 0 < eps) {T : ℕ}
    (h𝒳 : Nonempty (𝒳 × 𝒜) ∨ T = 0) :
    0 ≤ genDecouplingCoeff ℱ lam eps T := by
  rcases h𝒳 with ⟨⟨z₀⟩⟩ | rfl
  · refine (genDecouplingCoeffSeq_nonneg ℱ lam (fun _ : Fin T ↦ z₀)
      (fun _ : Fin T ↦ eps)).trans ?_
    exact genDecouplingCoeffSeq_le_genDecouplingCoeff hℱ hlam (fun _ ↦ heps) (fun _ ↦ le_rfl)
  · have h0 : genDecouplingCoeffSeq ℱ lam (fun i : Fin 0 ↦ Fin.elim0 i)
        (fun i : Fin 0 ↦ Fin.elim0 i) = 0 :=
      le_antisymm (genDecouplingCoeffSeq_le_of_isDecouplingBound
        ⟨le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩) (genDecouplingCoeffSeq_nonneg _ _ _ _)
    refine h0.symm.le.trans ?_
    exact genDecouplingCoeffSeq_le_genDecouplingCoeff hℱ hlam
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

/-- Upper bound `genDecouplingCoeff ℱ lam eps T ≤ T` for `[0, 1]`-bounded `ℱ`,
`0 ≤ lam`, `0 < eps`. -/
theorem genDecouplingCoeff_le_card {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {lam eps : ℝ} (hlam : 0 ≤ lam) (heps : 0 < eps) {T : ℕ}
    (h𝒳 : Nonempty (𝒳 × 𝒜) ∨ T = 0) :
    genDecouplingCoeff ℱ lam eps T ≤ T := by
  have hne : {r : ℝ | ∃ (Z : Fin T → 𝒳 × 𝒜) (β : Fin T → ℝ),
      (∀ t, 0 < β t) ∧ (∀ t, β t ≤ eps) ∧ r = genDecouplingCoeffSeq ℱ lam Z β}.Nonempty := by
    rcases h𝒳 with ⟨⟨z₀⟩⟩ | rfl
    · exact ⟨_, fun _ ↦ z₀, fun _ ↦ eps, fun _ ↦ heps, fun _ ↦ le_rfl, rfl⟩
    · exact ⟨_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨Z, β, hβ_pos, _, rfl⟩
  exact genDecouplingCoeffSeq_le_card hℱ hlam Z hβ_pos

/-- General AM–GM upper bound $\dc_{\lambda, \epsilon, T}(\mathcal{F}) \le \epsilon T / \lambda$
valid for every `[0, 1]`-bounded class `ℱ` with `0 < lam` and `0 < eps`. -/
theorem genDecouplingCoeffSeq_le_eps_mul_card_div_lam {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (hℱ : IsUnitIntervalBoundedClass ℱ) {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps)
    {T : ℕ} (Z : Fin T → 𝒳 × 𝒜) {β : Fin T → ℝ} (hβ_pos : ∀ t, 0 < β t)
    (hβ_le : ∀ t, β t ≤ eps) :
    genDecouplingCoeffSeq ℱ lam Z β ≤ eps * (T : ℝ) / lam := by
  refine genDecouplingCoeffSeq_le_of_isDecouplingBound ⟨by positivity, ?_⟩
  intro f_star hf_star f hf γ hγ
  have hlhs : ∑ t : Fin T, (f t (Z t) - f_star (Z t)) ≤ T := by
    calc ∑ t : Fin T, (f t (Z t) - f_star (Z t))
        ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦
          sub_le_one_of_mem hℱ (hf t) hf_star (Z t)
      _ = T := by simp
  have ht1 : 0 ≤ ∑ t : Fin T, (γ / β t) *
      ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
        (f t (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) - f_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (div_nonneg hγ.le (hβ_pos t).le)
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hβ_pos _).le (sq_nonneg _))
  have hinv_sum : (T : ℝ) / eps ≤ ∑ t : Fin T, 1 / β t := by
    have hstep : ∀ t : Fin T, 1 / eps ≤ 1 / β t := fun t ↦
      one_div_le_one_div_of_le (hβ_pos t) (hβ_le t)
    calc (T : ℝ) / eps = ∑ _t : Fin T, (1 / eps) := by simp [div_eq_mul_inv]
      _ ≤ ∑ t : Fin T, 1 / β t := Finset.sum_le_sum fun t _ ↦ hstep t
  have ht2 : γ * lam * ((T : ℝ) / eps) ≤ γ * lam * ∑ t : Fin T, 1 / β t :=
    mul_le_mul_of_nonneg_left hinv_sum (mul_nonneg hγ.le hlam.le)
  have hamgm : (T : ℝ) ≤ γ * lam * ((T : ℝ) / eps) +
      (1 / (4 * γ)) * (eps * (T : ℝ) / lam) := by
    have hnonneg_T : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    set u := Real.sqrt (γ * lam / eps)
    set v := Real.sqrt (eps / (4 * γ * lam))
    have hu2 : u ^ 2 = γ * lam / eps := Real.sq_sqrt (by positivity)
    have hv2 : v ^ 2 = eps / (4 * γ * lam) := Real.sq_sqrt (by positivity)
    have huv : 2 * u * v = 1 := by
      have hmul : u * v = Real.sqrt ((γ * lam / eps) * (eps / (4 * γ * lam))) :=
        (Real.sqrt_mul (by positivity) _).symm
      have hsimp : (γ * lam / eps) * (eps / (4 * γ * lam)) = 1 / 4 := by
        field_simp [hγ.ne', hlam.ne', heps.ne']
      rw [mul_assoc, hmul, hsimp, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      ring
    have hsq : 1 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u - v)]
    have hmulT := mul_le_mul_of_nonneg_right hsq hnonneg_T
    have hrhs : (u ^ 2 + v ^ 2) * (T : ℝ) =
        γ * lam * ((T : ℝ) / eps) + (1 / (4 * γ)) * (eps * (T : ℝ) / lam) := by
      rw [hu2, hv2]
      ring
    linarith
  have hd_nonneg : 0 ≤ eps * (T : ℝ) / lam := by positivity
  linarith

/-- Zero-coefficient rigidity: if `0 < T` and `genDecouplingCoeff ℱ lam eps T ≤ 0` for a
`[0, 1]`-bounded class `ℱ` (`0 ≤ lam`, `0 < eps`), then all functions in `ℱ` agree pointwise. -/
theorem eq_of_genDecouplingCoeff_le_zero {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (hℱ : IsUnitIntervalBoundedClass ℱ) {lam eps : ℝ} (hlam : 0 ≤ lam) (heps : 0 < eps)
    {T : ℕ} (hT : 0 < T) (hdc : genDecouplingCoeff ℱ lam eps T ≤ 0)
    {f₁ f₂ : 𝒳 × 𝒜 → ℝ} (hf₁ : f₁ ∈ ℱ) (hf₂ : f₂ ∈ ℱ) (z : 𝒳 × 𝒜) :
    f₁ z = f₂ z := by
  have hle : ∀ g₁ ∈ ℱ, ∀ g₂ ∈ ℱ, g₁ z ≤ g₂ z := by
    intro g₁ hg₁ g₂ hg₂
    let Z : Fin T → 𝒳 × 𝒜 := fun _ ↦ z
    let β : Fin T → ℝ := fun _ ↦ eps
    have hβ_pos : ∀ t, 0 < β t := fun _ ↦ heps
    have hβ_le : ∀ t, β t ≤ eps := fun _ ↦ le_rfl
    have hseq0 : genDecouplingCoeffSeq ℱ lam Z β = 0 :=
      le_antisymm
        ((genDecouplingCoeffSeq_le_genDecouplingCoeff hℱ hlam hβ_pos hβ_le).trans hdc)
        (genDecouplingCoeffSeq_nonneg ℱ lam Z β)
    have hbound := isDecouplingBound_genDecouplingCoeffSeq hℱ hlam Z hβ_pos
    rw [hseq0] at hbound
    by_contra hlt
    push Not at hlt
    set δ := g₁ z - g₂ z
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    set C := ∑ t : Fin T, (1 / β t) *
        ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ * δ ^ 2 +
      lam * ∑ t : Fin T, 1 / β t
    have hC_nonneg : 0 ≤ C := by
      refine add_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun s _ ↦ mul_nonneg (by positivity) (sq_nonneg _)))
        (mul_nonneg hlam (Finset.sum_nonneg fun t _ ↦ by positivity))
    set γ := (T : ℝ) * δ / (2 * (C + 1))
    have hγ_pos : 0 < γ := by positivity
    have hinst := hbound.2 g₂ hg₂ (fun _ ↦ g₁) (fun _ ↦ hg₁) γ hγ_pos
    dsimp only [Z] at hinst
    have hlhs_eq : ∑ _t : Fin T, (g₁ z - g₂ z) = (T : ℝ) * δ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
    have hrhs_eq : ∑ t : Fin T, (γ / β t) *
        ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ * (g₁ z - g₂ z) ^ 2 +
      γ * lam * ∑ t : Fin T, 1 / β t + (1 + 1 / (4 * γ)) * 0 = γ * C := by
      have hterm1 : ∑ t : Fin T, (γ / β t) *
          ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ * (g₁ z - g₂ z) ^ 2 =
          γ * ∑ t : Fin T, (1 / β t) *
            ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ * δ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [δ]
        ring
      rw [hterm1]
      simp only [C]
      ring
    rw [hlhs_eq, hrhs_eq] at hinst
    have hγC : γ * C < (T : ℝ) * δ := by
      have hlt_C : C < 2 * (C + 1) := by linarith
      calc γ * C = (T : ℝ) * δ * (C / (2 * (C + 1))) := by simp only [γ]; ring
        _ < (T : ℝ) * δ * 1 := by
            refine mul_lt_mul_of_pos_left ?_ (by positivity)
            rw [div_lt_one (by positivity)]
            exact hlt_C
        _ = (T : ℝ) * δ := mul_one _
    linarith
  exact le_antisymm (hle f₁ hf₁ f₂ hf₂) (hle f₂ hf₂ f₁ hf₁)

end GeneralizedDecoupling

/-! ### Proposition 5.3: Generalized Decoupling Coefficient ≤ Generalized Eluder Dimension -/

section PropGeneralGDC

variable {𝒳 𝒜 : Type*}

private lemma step_bound_of_eluderSqDist_le_one {lam β γ d2 diff histSum : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hγ : 0 < γ) (hd2_nonneg : 0 ≤ d2)
    (hsmall : β * d2 ≤ 1) (hhist_nonneg : 0 ≤ histSum)
    (hsq : diff ^ 2 ≤ d2 * (lam + histSum)) :
    diff ≤ (γ / β) * histSum + γ * lam * (1 / β) +
      (1 + 1 / (4 * γ)) * min 1 (β * d2) := by
  have hmin : min 1 (β * d2) = β * d2 := min_eq_right hsmall
  rw [hmin]
  set D := lam + histSum
  have hD : 0 < D := by linarith
  have h1 : (γ / β) * histSum + γ * lam * (1 / β) = (γ / β) * D := by
    simp only [D]
    ring
  rw [h1]
  have hamgm : 0 ≤ (Real.sqrt (γ * D / β) - Real.sqrt (β * d2 / (4 * γ))) ^ 2 := sq_nonneg _
  have hprod : Real.sqrt (γ * D / β) * Real.sqrt (β * d2 / (4 * γ)) =
      Real.sqrt (d2 * D) / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : (γ * D / β) * (β * d2 / (4 * γ)) = (d2 * D) / 4 := by
      field_simp [hβ.ne', hγ.ne']
    rw [heq, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have hsq_a : Real.sqrt (γ * D / β) ^ 2 = (γ / β) * D := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hsq_b : Real.sqrt (β * d2 / (4 * γ)) ^ 2 = (1 / (4 * γ)) * (β * d2) := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hdiff_le : diff ≤ Real.sqrt (d2 * D) := by
    by_cases hdiff : diff ≤ 0
    · exact hdiff.trans (Real.sqrt_nonneg _)
    · push Not at hdiff
      rw [← Real.sqrt_sq hdiff.le]
      exact Real.sqrt_le_sqrt hsq
  have hbd2_nonneg : 0 ≤ β * d2 := mul_nonneg hβ.le hd2_nonneg
  nlinarith [sq_nonneg (Real.sqrt (γ * D / β) - Real.sqrt (β * d2 / (4 * γ)))]

private lemma step_bound_of_eluderSqDist_gt_one {lam β γ d2 diff histSum : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hγ : 0 < γ) (hdiff_le : diff ≤ 1)
    (hlarge : 1 < β * d2) (hhist_nonneg : 0 ≤ histSum) :
    diff ≤ (γ / β) * histSum + γ * lam * (1 / β) +
      (1 + 1 / (4 * γ)) * min 1 (β * d2) := by
  have hmin : min 1 (β * d2) = 1 := min_eq_left hlarge.le
  rw [hmin]
  have ht1 : 0 ≤ (γ / β) * histSum := mul_nonneg (div_nonneg hγ.le hβ.le) hhist_nonneg
  have ht2 : 0 ≤ γ * lam * (1 / β) :=
    mul_nonneg (mul_nonneg hγ.le hlam.le) (div_nonneg zero_le_one hβ.le)
  have ht3 : (1 : ℝ) ≤ (1 + 1 / (4 * γ)) * 1 := by
    have : 0 ≤ 1 / (4 * γ) := div_nonneg zero_le_one (by positivity)
    linarith
  linarith

/-- **Trajectory decoupling–Eluder comparison**: for any `[0, 1]`-bounded reward
function class `ℱ`, regularization `lam > 0`, and positive weights `β_t > 0`, the trajectory
generalized decoupling coefficient is bounded above by the trajectory generalized Eluder
dimension: $\dc_\lambda(\mathcal{F}, Z, \boldsymbol{\beta}) \le
\dim_\lambda(\mathcal{F}, Z, \boldsymbol{\beta})$. -/
theorem genDecouplingCoeffSeq_le_generalizedEluderDimSeq {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (hℱ : IsUnitIntervalBoundedClass ℱ) {lam : ℝ} (hlam : 0 < lam) {T : ℕ}
    (Z : Fin T → 𝒳 × 𝒜) {β : Fin T → ℝ} (hβ : ∀ t, 0 < β t) :
    genDecouplingCoeffSeq ℱ lam Z β ≤ generalizedEluderDimSeq ℱ lam Z β := by
  by_cases hemp : ℱ = ∅
  · subst hemp
    have h0 : IsDecouplingBound ∅ lam Z β 0 :=
      ⟨le_rfl, fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)⟩
    have hle0 : genDecouplingCoeffSeq ∅ lam Z β ≤ 0 :=
      genDecouplingCoeffSeq_le_of_isDecouplingBound h0
    have hdim0 : generalizedEluderDimSeq ∅ lam Z β = 0 := by
      simp [generalizedEluderDimSeq, eluderSqDist]
    linarith
  have hne : ℱ.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
  refine genDecouplingCoeffSeq_le_of_isDecouplingBound ?_
  refine ⟨generalizedEluderDimSeq_nonneg hne hlam Z fun t ↦ (hβ t).le,
    fun f_star hf_star f hf γ hγ ↦ ?_⟩
  have hstep : ∀ t : Fin T,
      f t (Z t) - f_star (Z t) ≤
        (γ / β t) *
          ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
            (f t (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) - f_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 +
        γ * lam * (1 / β t) +
        (1 + 1 / (4 * γ)) * min 1
          (β t * eluderSqDist ℱ lam (Z t)
            (fun s : Fin t.1 ↦ Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)
            (fun s : Fin t.1 ↦ β ⟨s.1, Nat.lt_trans s.2 t.2⟩)) := by
    intro t
    set z_hist := fun s : Fin t.1 ↦ Z ⟨s.1, Nat.lt_trans s.2 t.2⟩
    set β_hist := fun s : Fin t.1 ↦ β ⟨s.1, Nat.lt_trans s.2 t.2⟩
    have hβ_hist_nonneg : ∀ s, 0 ≤ β_hist s := fun s ↦ (hβ _).le
    set d2 := eluderSqDist ℱ lam (Z t) z_hist β_hist
    have hd2_nonneg : 0 ≤ d2 := eluderSqDist_nonneg hne hlam (Z t) z_hist hβ_hist_nonneg
    set histSum := ∑ s : Fin t.1, β_hist s * (f t (z_hist s) - f_star (z_hist s)) ^ 2
    have hhist_nonneg : 0 ≤ histSum :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (hβ_hist_nonneg s) (sq_nonneg _)
    by_cases hsmall : β t * d2 ≤ 1
    · exact step_bound_of_eluderSqDist_le_one hlam (hβ t) hγ hd2_nonneg hsmall hhist_nonneg
        (sq_sub_le_eluderSqDist_mul hℱ hlam (Z t) z_hist hβ_hist_nonneg (hf t) hf_star)
    · push Not at hsmall
      exact step_bound_of_eluderSqDist_gt_one hlam (hβ t) hγ
        (sub_le_one_of_mem hℱ (hf t) hf_star (Z t)) hsmall hhist_nonneg
  calc ∑ t : Fin T, (f t (Z t) - f_star (Z t))
      ≤ ∑ t : Fin T, ((γ / β t) *
          ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
            (f t (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) - f_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 +
          γ * lam * (1 / β t) +
          (1 + 1 / (4 * γ)) * min 1
            (β t * eluderSqDist ℱ lam (Z t)
              (fun s : Fin t.1 ↦ Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)
              (fun s : Fin t.1 ↦ β ⟨s.1, Nat.lt_trans s.2 t.2⟩))) :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = ∑ t : Fin T, (γ / β t) *
          ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
            (f t (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) - f_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 +
        γ * lam * ∑ t : Fin T, 1 / β t +
        (1 + 1 / (4 * γ)) * generalizedEluderDimSeq ℱ lam Z β := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, generalizedEluderDimSeq]

/-- **Worst-case decoupling–Eluder comparison**: for any `[0, 1]`-bounded reward function
class `ℱ`, regularization `lam > 0`, weight bound `eps > 0`, and horizon `T : ℕ`, the generalized
decoupling coefficient is bounded above by the generalized Eluder dimension:
$\dc_{\lambda, \epsilon, T}(\mathcal{F}) \le \dim_{\lambda, \epsilon, T}(\mathcal{F})$. -/
theorem genDecouplingCoeff_le_generalizedEluderDim {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (hℱ : IsUnitIntervalBoundedClass ℱ) {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps)
    (T : ℕ) (h𝒳 : Nonempty (𝒳 × 𝒜) ∨ T = 0) :
    genDecouplingCoeff ℱ lam eps T ≤ generalizedEluderDim ℱ lam eps T := by
  have hne : {r : ℝ | ∃ (Z : Fin T → 𝒳 × 𝒜) (β : Fin T → ℝ),
      (∀ t, 0 < β t) ∧ (∀ t, β t ≤ eps) ∧ r = genDecouplingCoeffSeq ℱ lam Z β}.Nonempty := by
    rcases h𝒳 with ⟨⟨z₀⟩⟩ | rfl
    · exact ⟨_, fun _ ↦ z₀, fun _ ↦ eps, fun _ ↦ heps, fun _ ↦ le_rfl, rfl⟩
    · exact ⟨_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨Z, β, hβ_pos, hβ_le, rfl⟩
  exact (genDecouplingCoeffSeq_le_generalizedEluderDimSeq hℱ hlam Z hβ_pos).trans
    (generalizedEluderDimSeq_le_generalizedEluderDim ℱ lam hβ_pos hβ_le)

end PropGeneralGDC

/-! ### Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private def twoArmBooleanClass : Set (Bool × Bool → ℝ) :=
  {fun z ↦ if z.1 = z.2 then 1 else 0, fun _ ↦ 0}

private theorem twoArmBooleanClass_bounded : IsUnitIntervalBoundedClass twoArmBooleanClass := by
  intro f hf z
  rcases hf with rfl | rfl
  · by_cases h : z.1 = z.2 <;> simp [h]
  · simp

/-- Intended-domain non-vacuity witness for the decoupling–Eluder inequality on a nontrivial
two-arm contextual bandit class `twoArmBooleanClass` on `Bool × Bool`: `ℱ` is `[0, 1]`-bounded,
nonempty, and satisfies `0 ≤ genDecouplingCoeff ≤ generalizedEluderDim ≤ 2` for `T = 2`. -/
theorem exists_nonvacuous_decoupling_eluder_witness :
    ∃ (ℱ : Set (Bool × Bool → ℝ)),
      IsUnitIntervalBoundedClass ℱ ∧
      ℱ.Nonempty ∧
      0 ≤ genDecouplingCoeff ℱ 1 1 2 ∧
      genDecouplingCoeff ℱ 1 1 2 ≤ generalizedEluderDim ℱ 1 1 2 ∧
      generalizedEluderDim ℱ 1 1 2 ≤ 2 := by
  refine ⟨twoArmBooleanClass, twoArmBooleanClass_bounded, ⟨_, Or.inl rfl⟩, ?_, ?_, ?_⟩
  · exact genDecouplingCoeff_nonneg twoArmBooleanClass_bounded
      zero_le_one zero_lt_one (Or.inl ⟨(true, true)⟩)
  · exact genDecouplingCoeff_le_generalizedEluderDim twoArmBooleanClass_bounded
      zero_lt_one zero_lt_one 2 (Or.inl ⟨(true, true)⟩)
  · refine csSup_le ⟨_, fun _ ↦ (true, true), fun _ ↦ 1, fun _ ↦ zero_lt_one,
      fun _ ↦ le_rfl, rfl⟩ ?_
    rintro r ⟨Z, β, _, _, rfl⟩
    exact (generalizedEluderDimSeq_le_card twoArmBooleanClass 1 Z β).trans_eq (by norm_num)

end NonVacuity

end Papers.arxiv_2511_02123
