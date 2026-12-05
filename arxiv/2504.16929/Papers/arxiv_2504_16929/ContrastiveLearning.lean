module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaden Alshammari, John Hershey, Axel
   Feldmann, William T. Freeman, Mark Hamilton, "I-Con: A Unifying Framework for Representation
   Learning", arXiv:2504.16929 (v1), https://arxiv.org/abs/2504.16929v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16929.Defs
public import Papers.arxiv_2504_16929.Kernels
public import Papers.arxiv_2504_16929.AnalyticBounds
public import Papers.arxiv_2504_16929.DimensionalityReduction

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Contrastive Learning Methods as Instances of I-Con

Formalization of `supplment/feature-learning.tex` (`\label{thm:infonce}` through
`\label{thm:cmc}`, L1–169) and `sections/table.tex` (Part B, L63–152) of `arXiv:2504.16929v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **InfoNCE, SimCLR, MoCo v3, and LGSimCLR**: multi-positive and
   single-positive InfoNCE (`infoNCELoss`, `simclrLoss`), $k$-NN positive sets (LGSimCLR), and
   unit-norm Euclidean-vs-cosine kernel equivalence via `expScoreKernel_add_left`.
2. **t-SimCNE and t-SimCLR**: Student-$t$ contrastive learning with
   `studentTKernel U f f ν ((ν + 1) / 2)` (t-SimCNE) and `invSqDistKernel` (t-SimCLR).
3. **VICReg without covariance term**: wide-Gaussian sandwich and limit at
   `pointMassKernel pos` recovering the 1:2 invariance-to-variance loss `vicregLoss`.
4. **Triplet Loss**: softplus sandwich bounds
   `L_icon(σ) - 2σ² log 2 ≤ L_triplet ≤ L_icon(σ)` (and `σ² log 2` variant) and `𝓝[>] 0` limit.
5. **Supervised Contrastive Loss**: reduction to InfoNCE on same-class
   peers (`supconPosSet`, `supconLoss`).
6. **X-Sample Contrastive Learning**: KL alignment between paired encoders.
7. **CMC and CLIP**: cross-modal alignment via `cmcGaussianKernel` and
   `cosineGaussianKernel` over opposite-modality candidate sets.

## Formalization Notes

- `\label{thm:infonce}` L26 writes "Euclidean distance" for squared Euclidean distance
  `‖f i - f j‖ ^ 2 = 2 - 2 * ⟪f i, f j⟫`, and L34 omits the minus sign.
- `\label{thm:vicreg}` L53–57 inherits `Var(X)` from `\label{prop:var}` where the wide-Gaussian
  limit produces `sampleVariance (f ∘ x)` on embeddings (see `DimensionalityReduction.lean`).
- `\label{thm:triplet_loss}` L81, L112 misprint `q_\phi(j|i)` for `p_\theta(j|i)` before
  collapsing to `j = i^+` at L89.
- `\label{thm:cmc}` L165 writes `k ∈ V_j` in the denominator whereas L163 conditions on the
  opposite modality set `{k | V k ≠ V i}`.
-/

public section

namespace Papers.arxiv_2504_16929

open Filter Real Set
open scoped BigOperators RealInnerProductSpace Topology

section InfoNCE

variable {ι κ E : Type*}

/-- Discrete I-Con loss against a nonempty uniform set supervisory kernel equals the
multi-positive cross-entropy minus `∑ i, log |(S i).card|`. -/
theorem iconDiscreteLoss_uniformSetKernel [Fintype ι] [Fintype κ] {S : ι → Finset κ}
    (hS : ∀ i, (S i).Nonempty) {q : ι → κ → ℝ} (hq : ∀ i, ∀ j ∈ S i, q i j ≠ 0) :
    iconDiscreteLoss (uniformSetKernel S) q =
      (∑ i : ι, -((S i).card : ℝ)⁻¹ * ∑ j ∈ S i, Real.log (q i j)) -
        ∑ i : ι, Real.log ((S i).card : ℝ) := by
  rw [iconDiscreteLoss_eq_crossEntropy_sub_entropy, iconCrossEntropy_def,
    iconEntropy_uniformSetKernel hS]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : ∑ j : κ, -(uniformSetKernel S i j) * Real.log (q i j) =
        ∑ j ∈ S i, -((S i).card : ℝ)⁻¹ * Real.log (q i j) := by
      rw [← Finset.sum_subset (Finset.subset_univ (S i))
        (fun j _ hj ↦ by simp [uniformSetKernel_of_notMem hj])]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [uniformSetKernel_of_mem hj]
    rw [hsub, ← Finset.mul_sum]
  · intro i j hq0
    by_cases hj : j ∈ S i
    · exact absurd hq0 (hq i j hj)
    · exact uniformSetKernel_of_notMem hj

/-- A singleton positive set `{pos i}` specializes `uniformSetKernel` to `pointMassKernel pos`. -/
theorem uniformSetKernel_eq_pointMassKernel [DecidableEq κ] (pos : ι → κ) :
    uniformSetKernel (fun i ↦ ({pos i} : Finset κ)) = pointMassKernel pos := by
  ext i j
  by_cases hij : j = pos i <;> simp [pointMassKernel_apply, hij]

private lemma iconDiscreteLoss_pointMass_eq [Fintype ι] [Fintype κ] [DecidableEq κ]
    (pos : ι → κ) (q : ι → κ → ℝ) :
    iconDiscreteLoss (pointMassKernel pos) q = ∑ i : ι, -Real.log (q i (pos i)) := by
  rw [iconDiscreteLoss_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_eq_single (pos i)
    (fun j _ hj ↦ by simp [pointMassKernel_apply, hj])
    (fun h ↦ absurd (Finset.mem_univ (pos i)) h)).trans ?_
  simp [pointMassKernel_apply, one_div, Real.log_inv]

/-- Multi-positive InfoNCE objective over candidate sets `U` and positive sets `S`. -/
noncomputable def infoNCELoss [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U S : ι → Finset ι) (f : ι → E) (τ : ℝ) : ℝ :=
  ∑ i : ι, -((S i).card : ℝ)⁻¹ * ∑ j ∈ S i, Real.log (cosineGaussianKernel U f f τ i j)

lemma infoNCELoss_def [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U S : ι → Finset ι) (f : ι → E) (τ : ℝ) :
    infoNCELoss U S f τ =
      ∑ i : ι, -((S i).card : ℝ)⁻¹ * ∑ j ∈ S i, Real.log (cosineGaussianKernel U f f τ i j) := by
  rfl

/-- Single-positive InfoNCE objective (SimCLR / MoCo v3). -/
noncomputable def simclrLoss [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : ι → Finset ι) (pos : ι → ι) (f : ι → E) (τ : ℝ) : ℝ :=
  ∑ i : ι, -Real.log (cosineGaussianKernel U f f τ i (pos i))

lemma simclrLoss_def [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : ι → Finset ι) (pos : ι → ι) (f : ι → E) (τ : ℝ) :
    simclrLoss U pos f τ = ∑ i : ι, -Real.log (cosineGaussianKernel U f f τ i (pos i)) := by
  rfl

/-- **InfoNCE is an instance of I-Con**: `p = uniformSetKernel S` and
`q = cosineGaussianKernel U f f τ` are row-stochastic with `supp(p) ⊆ supp(q)`, and
`iconDiscreteLoss p q = infoNCELoss U S f τ - ∑ i, log |(S i).card|`. -/
theorem infoNCE_eq_iconDiscreteLoss [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U S : ι → Finset ι} (hS : ∀ i, (S i).Nonempty) (hSU : ∀ i, S i ⊆ U i)
    (f : ι → E) (τ : ℝ) :
    let p := uniformSetKernel S
    let q := cosineGaussianKernel U f f τ
    IsRowStochasticCond p ∧ IsRowStochasticCond q ∧ (∀ i j, q i j = 0 → p i j = 0) ∧
      iconDiscreteLoss p q = infoNCELoss U S f τ - ∑ i : ι, Real.log ((S i).card : ℝ) ∧
      iconDiscreteLoss p q = iconCrossEntropy p q - iconEntropy p ∧
      0 ≤ iconDiscreteLoss p q ∧ (iconDiscreteLoss p q = 0 ↔ p = q) := by
  intro p q
  have hp := isRowStochasticCond_uniformSetKernel hS
  have hq := isRowStochasticCond_cosineGaussianKernel (fun i ↦ (hS i).mono (hSU i)) f f τ
  have hsupp : ∀ i j, q i j = 0 → p i j = 0 := fun i j hq0 ↦ by
    by_cases hj : j ∈ S i
    · exact absurd hq0 (cosineGaussianKernel_pos_of_mem f f τ (hSU i hj)).ne'
    · exact uniformSetKernel_of_notMem hj
  refine ⟨hp, hq, hsupp, ?_, iconDiscreteLoss_eq_crossEntropy_sub_entropy hsupp,
    iconDiscreteLoss_nonneg hp hq hsupp, iconDiscreteLoss_eq_zero_iff hp hq hsupp⟩
  rw [infoNCELoss_def]
  exact iconDiscreteLoss_uniformSetKernel hS fun i j hj ↦
    (cosineGaussianKernel_pos_of_mem f f τ (hSU i hj)).ne'

/-- **Single-positive InfoNCE (SimCLR and MoCo v3)**: `S i = {pos i}` with `pos i ∈ U i`. -/
theorem simclr_eq_iconDiscreteLoss [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : ι → Finset ι} {pos : ι → ι} (hpos : ∀ i, pos i ∈ U i)
    (f : ι → E) (τ : ℝ) :
    let p := pointMassKernel pos
    let q := cosineGaussianKernel U f f τ
    IsRowStochasticCond p ∧ IsRowStochasticCond q ∧ (∀ i j, q i j = 0 → p i j = 0) ∧
      iconDiscreteLoss p q = simclrLoss U pos f τ ∧
      iconDiscreteLoss p q =
        ∑ i : ι, (Real.log (∑ k ∈ U i, Real.exp (⟪f i, f k⟫ / τ)) - ⟪f i, f (pos i)⟫ / τ) ∧
      0 ≤ iconDiscreteLoss p q ∧ (iconDiscreteLoss p q = 0 ↔ p = q) := by
  intro p q
  have h := infoNCE_eq_iconDiscreteLoss (fun i ↦ Finset.singleton_nonempty (pos i))
    (fun i ↦ Finset.singleton_subset_iff.mpr (hpos i)) f τ
  dsimp only at h
  rw [uniformSetKernel_eq_pointMassKernel pos] at h
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · rw [simclrLoss_def, iconDiscreteLoss_pointMass_eq]
  · rw [iconDiscreteLoss_pointMass_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [q]
    rw [cosineGaussianKernel_of_mem f f τ (hpos i),
      Real.log_div (Real.exp_pos _).ne'
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨pos i, hpos i⟩).ne',
      Real.log_exp]
    ring

/-- **LGSimCLR (`sections/table.tex` L130–134)**: choosing `S i = knnSet i` recovers LGSimCLR. -/
theorem lgsimclr_eq_iconDiscreteLoss [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U knnSet : ι → Finset ι} (hknn : ∀ i, (knnSet i).Nonempty)
    (hsub : ∀ i, knnSet i ⊆ U i) (f : ι → E) (τ : ℝ) :
    let p := uniformSetKernel knnSet
    let q := cosineGaussianKernel U f f τ
    iconDiscreteLoss p q = infoNCELoss U knnSet f τ - ∑ i : ι, Real.log ((knnSet i).card : ℝ) ∧
      iconDiscreteLoss p q = iconCrossEntropy p q - iconEntropy p ∧
      0 ≤ iconDiscreteLoss p q := by
  have h := infoNCE_eq_iconDiscreteLoss hknn hsub f τ
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **Unit-norm Euclidean vs. cosine Gaussian equivalence**: when `‖f i‖ = 1` for all `i`,
`‖f i - f j‖ ^ 2 = 2 - 2 * ⟪f i, f j⟫`, so `expScoreKernel_add_left` equates the Euclidean
Gaussian kernel to `cosineGaussianKernel U f f τ`. -/
theorem euclideanGaussian_eq_cosineGaussian_of_norm_eq_one [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : ι → Finset ι) (f : ι → E) (τ : ℝ)
    (hf : ∀ i, ‖f i‖ = 1) :
    (∀ i j, ‖f i - f j‖ ^ 2 = 2 - 2 * ⟪f i, f j⟫) ∧
      expScoreKernel U (fun i j ↦ -(‖f i - f j‖ ^ 2) / (2 * τ)) =
        cosineGaussianKernel U f f τ := by
  have hdist : ∀ i j, ‖f i - f j‖ ^ 2 = 2 - 2 * ⟪f i, f j⟫ := fun i j ↦ by
    rw [norm_sub_sq_real, hf i, hf j]; ring
  refine ⟨hdist, ?_⟩
  have hscore : (fun i j ↦ -(‖f i - f j‖ ^ 2) / (2 * τ)) =
      (fun i j ↦ ⟪f i, f j⟫ / τ + -(1 / τ)) := by
    ext i j; rw [hdist i j]
    by_cases hτ : τ = 0 <;> [simp [hτ]; (field_simp [hτ]; ring)]
  rw [hscore, expScoreKernel_add_left]
  ext i j
  by_cases hj : j ∈ U i <;> simp [hj]

end InfoNCE

section TSimCLRAndTSimCNE

variable {ι E : Type*}

/-- **t-SimCNE** cross-entropy objective using `studentTKernel U f f ν ((ν + 1) / 2)`. -/
noncomputable def tSimCNELoss [Fintype ι] [NormedAddCommGroup E] (U S : ι → Finset ι)
    (f : ι → E) (ν : ℝ) : ℝ :=
  ∑ i : ι, -((S i).card : ℝ)⁻¹ *
    ∑ j ∈ S i, Real.log (studentTKernel U f f ν ((ν + 1) / 2) i j)

lemma tSimCNELoss_def [Fintype ι] [NormedAddCommGroup E] (U S : ι → Finset ι)
    (f : ι → E) (ν : ℝ) :
    tSimCNELoss U S f ν = ∑ i : ι, -((S i).card : ℝ)⁻¹ *
      ∑ j ∈ S i, Real.log (studentTKernel U f f ν ((ν + 1) / 2) i j) := by
  rfl

/-- **t-SimCNE is an instance of I-Con**: for `ν > 0`,
`uniformSetKernel S` and `studentTKernel U f f ν ((ν + 1) / 2)` yield `tSimCNELoss` minus the
positive-set entropy. -/
theorem tSimCNE_is_icon [Fintype ι] [NormedAddCommGroup E] {U S : ι → Finset ι}
    (hS : ∀ i, (S i).Nonempty) (hSU : ∀ i, S i ⊆ U i) (f : ι → E) {ν : ℝ} (hν : 0 < ν) :
    let p := uniformSetKernel S
    let q := studentTKernel U f f ν ((ν + 1) / 2)
    IsRowStochasticCond p ∧ IsRowStochasticCond q ∧ (∀ i j, q i j = 0 → p i j = 0) ∧
      iconDiscreteLoss p q = tSimCNELoss U S f ν - ∑ i : ι, Real.log ((S i).card : ℝ) ∧
      iconDiscreteLoss p q = iconCrossEntropy p q - iconEntropy p ∧
      0 ≤ iconDiscreteLoss p q ∧ (iconDiscreteLoss p q = 0 ↔ p = q) := by
  intro p q
  have hp := isRowStochasticCond_uniformSetKernel hS
  have hq := isRowStochasticCond_studentTKernel (fun i ↦ (hS i).mono (hSU i)) f f hν ((ν + 1) / 2)
  have hsupp : ∀ i j, q i j = 0 → p i j = 0 := fun i j hq0 ↦ by
    by_cases hj : j ∈ S i
    · exact absurd hq0 (studentTKernel_pos_of_mem f f hν ((ν + 1) / 2) (hSU i hj)).ne'
    · exact uniformSetKernel_of_notMem hj
  refine ⟨hp, hq, hsupp, ?_, iconDiscreteLoss_eq_crossEntropy_sub_entropy hsupp,
    iconDiscreteLoss_nonneg hp hq hsupp, iconDiscreteLoss_eq_zero_iff hp hq hsupp⟩
  rw [tSimCNELoss_def]
  exact iconDiscreteLoss_uniformSetKernel hS fun i j hj ↦
    (studentTKernel_pos_of_mem f f hν ((ν + 1) / 2) (hSU i hj)).ne'

/-- At `ν = 1` over `Finset.univ.erase i`, the t-SimCNE kernel reduces to
`cauchyKernelOffDiag`. -/
theorem tSimCNE_cauchy_eq_cauchyKernelOffDiag [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (f : ι → E) :
    studentTKernel (fun i ↦ Finset.univ.erase i) f f 1 ((1 + 1) / 2) = cauchyKernelOffDiag f := by
  rw [show ((1 + 1) / 2 : ℝ) = 1 by norm_num, cauchyKernelOffDiag_eq_studentTKernel]

/-- Unregularized inverse-squared-distance Student-$t$ kernel (`t-SimCLR`,
`supplment/feature-learning.tex` L45). -/
noncomputable def invSqDistKernel [NormedAddCommGroup E] (U : ι → Finset ι) (f : ι → E)
    (τ : ℝ) (i j : ι) : ℝ := by
  classical
  exact if j ∈ U i then
    (‖f i - f j‖ ^ 2 / τ)⁻¹ / ∑ k ∈ U i, (‖f i - f k‖ ^ 2 / τ)⁻¹
  else 0

@[simp, grind =]
lemma invSqDistKernel_of_mem [NormedAddCommGroup E] {U : ι → Finset ι} (f : ι → E) (τ : ℝ)
    {i j : ι} (hj : j ∈ U i) :
    invSqDistKernel U f τ i j =
      (‖f i - f j‖ ^ 2 / τ)⁻¹ / ∑ k ∈ U i, (‖f i - f k‖ ^ 2 / τ)⁻¹ := by
  classical
  simp [invSqDistKernel, hj]

@[simp, grind =]
lemma invSqDistKernel_of_notMem [NormedAddCommGroup E] {U : ι → Finset ι} (f : ι → E) (τ : ℝ)
    {i j : ι} (hj : j ∉ U i) :
    invSqDistKernel U f τ i j = 0 := by
  classical
  simp [invSqDistKernel, hj]

lemma invSqDistKernel_pos_of_mem [NormedAddCommGroup E] {U : ι → Finset ι} (f : ι → E)
    {τ : ℝ} (hτ : 0 < τ) {i : ι} (hsep : ∀ k ∈ U i, f i ≠ f k) {j : ι} (hj : j ∈ U i) :
    0 < invSqDistKernel U f τ i j := by
  rw [invSqDistKernel_of_mem f τ hj]
  have hterm : ∀ k ∈ U i, 0 < (‖f i - f k‖ ^ 2 / τ)⁻¹ := fun k hk ↦
    inv_pos.mpr (div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hsep k hk)))) hτ)
  exact div_pos (hterm j hj) (Finset.sum_pos hterm ⟨j, hj⟩)

theorem isRowStochasticCond_invSqDistKernel [Fintype ι] [NormedAddCommGroup E]
    {U : ι → Finset ι} (hU : ∀ i, (U i).Nonempty) (f : ι → E) {τ : ℝ} (hτ : 0 < τ)
    (hsep : ∀ i, ∀ j ∈ U i, f i ≠ f j) :
    IsRowStochasticCond (invSqDistKernel U f τ) := by
  rw [isRowStochasticCond_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hj : j ∈ U i
    · exact (invSqDistKernel_pos_of_mem f hτ (hsep i) hj).le
    · rw [invSqDistKernel_of_notMem f τ hj]
  · have hsum : ∑ j : ι, invSqDistKernel U f τ i j =
        ∑ j ∈ U i, (‖f i - f j‖ ^ 2 / τ)⁻¹ / ∑ k ∈ U i, (‖f i - f k‖ ^ 2 / τ)⁻¹ := by
      rw [← Finset.sum_subset (Finset.subset_univ (U i))
        (fun j _ hj ↦ invSqDistKernel_of_notMem f τ hj)]
      exact Finset.sum_congr rfl fun j hj ↦ invSqDistKernel_of_mem f τ hj
    obtain ⟨k₀, hk₀⟩ := hU i
    have hden : 0 < ∑ k ∈ U i, (‖f i - f k‖ ^ 2 / τ)⁻¹ := Finset.sum_pos (fun k hk ↦
      inv_pos.mpr (div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hsep i k hk)))) hτ))
      ⟨k₀, hk₀⟩
    rw [hsum, ← Finset.sum_div, div_self hden.ne']

theorem invSqDistKernel_eq_one [NormedAddCommGroup E] (U : ι → Finset ι) (f : ι → E)
    {τ : ℝ} (hτ : 0 < τ) :
    invSqDistKernel U f τ = invSqDistKernel U f 1 := by
  ext i j
  by_cases hj : j ∈ U i
  · rw [invSqDistKernel_of_mem f τ hj, invSqDistKernel_of_mem f 1 hj]
    have hscale : ∀ k : ι, (‖f i - f k‖ ^ 2 / τ)⁻¹ = τ * (‖f i - f k‖ ^ 2 / 1)⁻¹ :=
      fun k ↦ by rw [div_one, inv_div, div_eq_mul_inv]
    simp_rw [hscale, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hτ.ne'
  · rw [invSqDistKernel_of_notMem f τ hj, invSqDistKernel_of_notMem f 1 hj]

/-- **t-SimCLR** cross-entropy objective using `invSqDistKernel`. -/
noncomputable def tSimCLRLoss [Fintype ι] [NormedAddCommGroup E] (U S : ι → Finset ι)
    (f : ι → E) (τ : ℝ) : ℝ :=
  ∑ i : ι, -((S i).card : ℝ)⁻¹ * ∑ j ∈ S i, Real.log (invSqDistKernel U f τ i j)

lemma tSimCLRLoss_def [Fintype ι] [NormedAddCommGroup E] (U S : ι → Finset ι)
    (f : ι → E) (τ : ℝ) :
    tSimCLRLoss U S f τ =
      ∑ i : ι, -((S i).card : ℝ)⁻¹ * ∑ j ∈ S i, Real.log (invSqDistKernel U f τ i j) := by
  rfl

/-- **t-SimCLR is an instance of I-Con**: for `τ > 0` and distinct
candidate embeddings `∀ i, ∀ j ∈ U i, f i ≠ f j`, `uniformSetKernel S` and
`invSqDistKernel U f τ` yield `tSimCLRLoss` minus the positive-set entropy. -/
theorem tSimCLR_is_icon [Fintype ι] [NormedAddCommGroup E] {U S : ι → Finset ι}
    (hS : ∀ i, (S i).Nonempty) (hSU : ∀ i, S i ⊆ U i) (f : ι → E) {τ : ℝ} (hτ : 0 < τ)
    (hsep : ∀ i, ∀ j ∈ U i, f i ≠ f j) :
    let p := uniformSetKernel S
    let q := invSqDistKernel U f τ
    IsRowStochasticCond p ∧ IsRowStochasticCond q ∧ (∀ i j, q i j = 0 → p i j = 0) ∧
      iconDiscreteLoss p q = tSimCLRLoss U S f τ - ∑ i : ι, Real.log ((S i).card : ℝ) ∧
      iconDiscreteLoss p q = iconCrossEntropy p q - iconEntropy p ∧
      0 ≤ iconDiscreteLoss p q ∧ (iconDiscreteLoss p q = 0 ↔ p = q) := by
  intro p q
  have hp := isRowStochasticCond_uniformSetKernel hS
  have hq := isRowStochasticCond_invSqDistKernel (fun i ↦ (hS i).mono (hSU i)) f hτ hsep
  have hsupp : ∀ i j, q i j = 0 → p i j = 0 := fun i j hq0 ↦ by
    by_cases hj : j ∈ S i
    · exact absurd hq0 (invSqDistKernel_pos_of_mem f hτ (hsep i) (hSU i hj)).ne'
    · exact uniformSetKernel_of_notMem hj
  refine ⟨hp, hq, hsupp, ?_, iconDiscreteLoss_eq_crossEntropy_sub_entropy hsupp,
    iconDiscreteLoss_nonneg hp hq hsupp, iconDiscreteLoss_eq_zero_iff hp hq hsupp⟩
  rw [tSimCLRLoss_def]
  exact iconDiscreteLoss_uniformSetKernel hS fun i j hj ↦
    (invSqDistKernel_pos_of_mem f hτ (hsep i) (hSU i hj)).ne'

end TSimCLRAndTSimCNE

section VICReg

variable {ι X E : Type*}

/-- VICReg objective without covariance term, with 1:2 invariance-to-variance ratio:
`|ι|⁻¹ * ∑ i, ‖g i - g (pos i)‖ ^ 2 - 2 * sampleVariance g`. -/
noncomputable def vicregLoss [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (pos : ι → ι) (g : ι → E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖g i - g (pos i)‖ ^ 2 - 2 * sampleVariance g

lemma vicregLoss_def [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (pos : ι → ι) (g : ι → E) :
    vicregLoss pos g =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖g i - g (pos i)‖ ^ 2 - 2 * sampleVariance g := by
  rfl

/-- `vicregLoss pos g` equals `cohesionVarianceLoss (pointMassKernel pos) g`. -/
theorem vicregLoss_eq_cohesionVarianceLoss [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [Module ℝ E] (pos : ι → ι) (g : ι → E) :
    vicregLoss pos g = cohesionVarianceLoss (pointMassKernel pos) g := by
  rw [vicregLoss_def, cohesionVarianceLoss_def]
  have hsum : ∀ i : ι, ∑ j : ι, pointMassKernel pos i j * ‖g i - g j‖ ^ 2 =
      ‖g i - g (pos i)‖ ^ 2 := fun i ↦ (Finset.sum_eq_single (pos i)
    (fun j _ hj ↦ by simp [pointMassKernel_apply, hj])
    (fun h ↦ absurd (Finset.mem_univ (pos i)) h)).trans (by simp [pointMassKernel_apply])
  simp_rw [hsum]

/-- Non-asymptotic wide-Gaussian sandwich bounds for VICReg. -/
theorem vicreg_gaussian_sandwich [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (pos : ι → ι) (f : X → E) (x : ι → X)
    {σ : ℝ} (hσ : 0 < σ) :
    let p := pointMassKernel pos
    let qσ := gaussianKernel (fun i ↦ f (x i)) (fun _ ↦ σ)
    let Lσ := 2 * σ ^ 2 * (iconAvgLoss p qσ - Real.log (Fintype.card ι))
    vicregLoss pos (f ∘ x) ≤ Lσ ∧
      Lσ ≤ vicregLoss pos (f ∘ x) + (1 / (4 * σ ^ 2)) *
        ((Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ i : ι, ∑ k : ι, ‖f (x i) - f (x k)‖ ^ 4) := by
  intro p qσ Lσ
  have hce : iconAvgLoss p qσ = iconAvgCrossEntropy p qσ := by
    have hent : iconAvgEntropy p = 0 := by
      rw [iconAvgEntropy_def, iconEntropy_pointMassKernel, mul_zero]
    rw [iconAvgLoss_eq_avgCrossEntropy_sub_avgEntropy
      (fun i j hq ↦ absurd hq (gaussianKernel_pos (fun k ↦ f (x k)) _ i j).ne'), hent, sub_zero]
  have hs := cohesionVariance_gaussian_sandwich
    (isRowStochasticCond_pointMassKernel pos) (fun i ↦ f (x i)) hσ
  dsimp only at hs
  rw [← hce, ← vicregLoss_eq_cohesionVarianceLoss pos (fun i ↦ f (x i))] at hs
  exact hs

/-- **VICReg without covariance term is an instance of I-Con**:
with `p = pointMassKernel pos` and wide Gaussian `q_σ = gaussianKernel (f ∘ x) (fun _ ↦ σ)`,
`2 * σ ^ 2 * (iconAvgLoss p q_σ - log |ι|)` converges as `σ → ∞` to the 1:2 invariance-to-variance
VICReg objective. -/
theorem vicreg_is_icon [Fintype ι] [Nonempty ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (pos : ι → ι) (f : X → E) (x : ι → X) :
    Filter.Tendsto
      (fun σ : ℝ ↦ 2 * σ ^ 2 *
        (iconAvgLoss (pointMassKernel pos) (gaussianKernel (fun i ↦ f (x i)) (fun _ ↦ σ)) -
          Real.log (Fintype.card ι)))
      Filter.atTop
      (nhds ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖f (x i) - f (x (pos i))‖ ^ 2 -
        2 * sampleVariance (f ∘ x))) := by
  have h := tendsto_cohesionVariance_iconAvgLoss_gaussian
    (isRowStochasticCond_pointMassKernel pos) (fun i ↦ f (x i))
  have hent : iconAvgEntropy (pointMassKernel pos) = 0 := by
    rw [iconAvgEntropy_def, iconEntropy_pointMassKernel, mul_zero]
  have hcv : cohesionVarianceLoss (pointMassKernel pos) (fun i ↦ f (x i)) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖f (x i) - f (x (pos i))‖ ^ 2 -
        2 * sampleVariance (f ∘ x) := by
    rw [← vicregLoss_eq_cohesionVarianceLoss pos (fun i ↦ f (x i)), vicregLoss_def]; rfl
  simpa [hent, hcv] using h

end VICReg

section TripletLoss

variable {ι E : Type*}

/-- Triplet loss objective without margin:
`|ι|⁻¹ * ∑ i, max (‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) 0`. -/
noncomputable def tripletLoss [Fintype ι] [NormedAddCommGroup E] (pos neg : ι → ι)
    (f : ι → E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, max (‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) 0

lemma tripletLoss_def [Fintype ι] [NormedAddCommGroup E] (pos neg : ι → ι) (f : ι → E) :
    tripletLoss pos neg f =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, max (‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) 0 := by
  rfl

private lemma triplet_temp_sandwich [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] {pos neg : ι → ι} (hne : ∀ i, pos i ≠ neg i) (f : ι → E)
    {t : ℝ} (ht : 0 < t) :
    let U : ι → Finset ι := fun i ↦ {pos i, neg i}
    let p := pointMassKernel pos
    let q := expScoreKernel U (fun i j ↦ -(‖f i - f j‖ ^ 2) / t)
    t * iconAvgLoss p q - t * Real.log 2 ≤ tripletLoss pos neg f ∧
      tripletLoss pos neg f ≤ t * iconAvgLoss p q := by
  intro U p q
  have hloss : iconDiscreteLoss p q =
      ∑ i : ι, Real.log (1 + Real.exp ((‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) / t)) := by
    rw [iconDiscreteLoss_pointMass_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [q]
    rw [expScoreKernel_of_mem (S := U) _ (Finset.mem_insert_self (pos i) {neg i}),
      Finset.sum_pair (hne i)]
    have hfac : Real.exp (-(‖f i - f (pos i)‖ ^ 2) / t) +
          Real.exp (-(‖f i - f (neg i)‖ ^ 2) / t) =
        Real.exp (-(‖f i - f (pos i)‖ ^ 2) / t) *
          (1 + Real.exp ((‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) / t)) := by
      rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hfac, div_mul_cancel_left₀ (Real.exp_pos _).ne', Real.log_inv, neg_neg]
  have hpt : ∀ i : ι,
      max (‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) 0 ≤
        t * Real.log (1 + Real.exp ((‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) / t)) ∧
      t * Real.log (1 + Real.exp ((‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) / t)) ≤
        max (‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) 0 + t * Real.log 2 := fun i ↦ by
    have hsp := softplus_bounds ((‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) / t)
    have hmul_max : t * max ((‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) / t) 0 =
        max (‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) 0 := by
      rw [mul_max_of_nonneg _ _ ht.le, mul_zero, mul_div_cancel₀ _ ht.ne']
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hsp.1 ht.le],
      by linarith [mul_le_mul_of_nonneg_left hsp.2 ht.le]⟩
  have hsum_lo : ∑ i : ι, max (‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) 0 ≤
      t * iconDiscreteLoss p q := by
    rw [hloss, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hpt i).1
  have hsum_hi : t * iconDiscreteLoss p q ≤
      ∑ i : ι, max (‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) 0 +
        (Fintype.card ι : ℝ) * (t * Real.log 2) := by
    rw [hloss, Finset.mul_sum]
    calc
      ∑ i : ι, t * Real.log (1 +
            Real.exp ((‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) / t))
          ≤ ∑ i : ι, (max (‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) 0 + t * Real.log 2) :=
        Finset.sum_le_sum fun i _ ↦ (hpt i).2
      _ = ∑ i : ι, max (‖f i - f (pos i)‖ ^ 2 - ‖f i - f (neg i)‖ ^ 2) 0 +
          (Fintype.card ι : ℝ) * (t * Real.log 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn_inv : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [iconAvgLoss_def, tripletLoss_def]
  have hlo := mul_le_mul_of_nonneg_left hsum_lo hn_inv
  have hhi := mul_le_mul_of_nonneg_left hsum_hi hn_inv
  have hcancel : (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * (t * Real.log 2)) =
      t * Real.log 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hmul : t * ((Fintype.card ι : ℝ)⁻¹ * iconDiscreteLoss p q) =
      (Fintype.card ι : ℝ)⁻¹ * (t * iconDiscreteLoss p q) := by ring
  rw [hmul]
  exact ⟨by linarith, hlo⟩

/-- **Non-asymptotic sandwich bounds for Triplet Loss (`\label{thm:triplet_loss}`,
`sections/table.tex` L80–89)**: `L_icon(σ) - 2 * σ ^ 2 * log 2 ≤ L_triplet ≤ L_icon(σ)`. -/
theorem triplet_gaussian_sandwich [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] {pos neg : ι → ι} (hne : ∀ i, pos i ≠ neg i) (f : ι → E)
    {σ : ℝ} (hσ : 0 < σ) :
    let U : ι → Finset ι := fun i ↦ {pos i, neg i}
    let p := pointMassKernel pos
    let qσ := expScoreKernel U (fun i j ↦ -(‖f i - f j‖ ^ 2) / (2 * σ ^ 2))
    let Lσ := 2 * σ ^ 2 * iconAvgLoss p qσ
    IsRowStochasticCond p ∧ IsRowStochasticCond qσ ∧ (∀ i j, qσ i j = 0 → p i j = 0) ∧
      Lσ - 2 * σ ^ 2 * Real.log 2 ≤ tripletLoss pos neg f ∧ tripletLoss pos neg f ≤ Lσ := by
  intro U p qσ Lσ
  have hsupp : ∀ i j, qσ i j = 0 → p i j = 0 := fun i j hq0 ↦ by
    by_cases hj : j = pos i
    · rw [hj] at hq0
      exact absurd hq0
        (expScoreKernel_pos_of_mem (S := U) _ (Finset.mem_insert_self (pos i) {neg i})).ne'
    · simp [p, pointMassKernel_apply, hj]
  have hs := triplet_temp_sandwich hne f (by positivity : 0 < 2 * σ ^ 2)
  exact ⟨isRowStochasticCond_pointMassKernel pos,
    isRowStochasticCond_expScoreKernel (fun i ↦ ⟨pos i, Finset.mem_insert_self _ _⟩) _,
    hsupp, hs.1, hs.2⟩

/-- **Triplet Loss as an instance of I-Con (`\label{thm:triplet_loss}`, `2σ²` scaling)**:
`2 * σ ^ 2 * iconAvgLoss (pointMassKernel pos) q_σ → tripletLoss pos neg f` as `σ → 0+`. -/
theorem triplet_is_icon [Fintype ι] [Nonempty ι] [DecidableEq ι] [NormedAddCommGroup E]
    {pos neg : ι → ι} (hne : ∀ i, pos i ≠ neg i) (f : ι → E) :
    let U : ι → Finset ι := fun i ↦ {pos i, neg i}
    Filter.Tendsto
      (fun σ : ℝ ↦ 2 * σ ^ 2 *
        iconAvgLoss (pointMassKernel pos)
          (expScoreKernel U (fun i j ↦ -(‖f i - f j‖ ^ 2) / (2 * σ ^ 2))))
      (𝓝[>] 0) (nhds (tripletLoss pos neg f)) := by
  intro U
  have hhi : Filter.Tendsto (fun σ : ℝ ↦ tripletLoss pos neg f + 2 * σ ^ 2 * Real.log 2)
      (𝓝[>] (0 : ℝ)) (nhds (tripletLoss pos neg f)) := by
    have hcont : Continuous (fun σ : ℝ ↦ tripletLoss pos neg f + 2 * σ ^ 2 * Real.log 2) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (triplet_gaussian_sandwich hne f hσ).2.2.2.2
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    linarith [(triplet_gaussian_sandwich hne f hσ).2.2.2.1]

/-- **Non-asymptotic sandwich bounds for Triplet Loss (`σ²` scaling without factor `2`,
`supplment/feature-learning.tex` L73, L108–112)**:
`L'_icon(σ) - σ ^ 2 * log 2 ≤ L_triplet ≤ L'_icon(σ)`. -/
theorem triplet_expSq_sandwich [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] {pos neg : ι → ι} (hne : ∀ i, pos i ≠ neg i) (f : ι → E)
    {σ : ℝ} (hσ : 0 < σ) :
    let U : ι → Finset ι := fun i ↦ {pos i, neg i}
    let p := pointMassKernel pos
    let qσ := expScoreKernel U (fun i j ↦ -(‖f i - f j‖ ^ 2) / σ ^ 2)
    let Lσ := σ ^ 2 * iconAvgLoss p qσ
    Lσ - σ ^ 2 * Real.log 2 ≤ tripletLoss pos neg f ∧ tripletLoss pos neg f ≤ Lσ :=
  triplet_temp_sandwich hne f (sq_pos_of_pos hσ)

/-- **Triplet Loss convergence under `σ²` scaling (`supplment/feature-learning.tex` L114)**:
`σ ^ 2 * iconAvgLoss (pointMassKernel pos) q'_σ → tripletLoss pos neg f` as `σ → 0+`. -/
theorem triplet_expSq_is_icon [Fintype ι] [Nonempty ι] [DecidableEq ι] [NormedAddCommGroup E]
    {pos neg : ι → ι} (hne : ∀ i, pos i ≠ neg i) (f : ι → E) :
    let U : ι → Finset ι := fun i ↦ {pos i, neg i}
    Filter.Tendsto
      (fun σ : ℝ ↦ σ ^ 2 *
        iconAvgLoss (pointMassKernel pos)
          (expScoreKernel U (fun i j ↦ -(‖f i - f j‖ ^ 2) / σ ^ 2)))
      (𝓝[>] 0) (nhds (tripletLoss pos neg f)) := by
  intro U
  have hhi : Filter.Tendsto (fun σ : ℝ ↦ tripletLoss pos neg f + σ ^ 2 * Real.log 2)
      (𝓝[>] (0 : ℝ)) (nhds (tripletLoss pos neg f)) := by
    have hcont : Continuous (fun σ : ℝ ↦ tripletLoss pos neg f + σ ^ 2 * Real.log 2) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (triplet_expSq_sandwich hne f hσ).2
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    linarith [(triplet_expSq_sandwich hne f hσ).1]

end TripletLoss

section SupCon

variable {ι γ E : Type*}

/-- Positive same-class peer set `{j ≠ i | label j = label i}` in SupCon. -/
def supconPosSet [Fintype ι] [DecidableEq ι] [DecidableEq γ] (label : ι → γ) (i : ι) :
    Finset ι :=
  (Finset.univ.erase i).filter (fun j ↦ label j = label i)

lemma supconPosSet_def [Fintype ι] [DecidableEq ι] [DecidableEq γ] (label : ι → γ) (i : ι) :
    supconPosSet label i = (Finset.univ.erase i).filter (fun j ↦ label j = label i) := by
  rfl

@[simp, grind =]
lemma mem_supconPosSet [Fintype ι] [DecidableEq ι] [DecidableEq γ] (label : ι → γ) (i j : ι) :
    j ∈ supconPosSet label i ↔ j ≠ i ∧ label j = label i := by
  rw [supconPosSet_def, Finset.mem_filter, Finset.mem_erase]; simp [and_comm]

/-- Number `K_i` of samples in the batch sharing the label of `i`. -/
def supconClassCard [Fintype ι] [DecidableEq γ] (label : ι → γ) (i : ι) : ℕ :=
  (Finset.univ.filter (fun j ↦ label j = label i)).card

lemma supconClassCard_def [Fintype ι] [DecidableEq γ] (label : ι → γ) (i : ι) :
    supconClassCard label i = (Finset.univ.filter (fun j ↦ label j = label i)).card := by
  rfl

lemma supconPosSet_card_cast [Fintype ι] [DecidableEq ι] [DecidableEq γ] {label : ι → γ}
    {i : ι} (hi : (supconPosSet label i).Nonempty) :
    ((supconPosSet label i).card : ℝ) = (supconClassCard label i : ℝ) - 1 := by
  have heq : supconPosSet label i = (Finset.univ.filter (fun j ↦ label j = label i)).erase i := by
    ext j; simp [mem_supconPosSet]
  have hmem : i ∈ Finset.univ.filter (fun j ↦ label j = label i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hcard : (supconPosSet label i).card = supconClassCard label i - 1 := by
    rw [heq, Finset.card_erase_of_mem hmem, supconClassCard_def]
  have hpos : 0 < (supconPosSet label i).card := hi.card_pos
  rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]

/-- Supervised Contrastive (SupCon) loss (Khosla et al. 2020). -/
noncomputable def supconLoss [Fintype ι] [DecidableEq ι] [DecidableEq γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (label : ι → γ) (f : ι → E) (τ : ℝ) : ℝ :=
  ∑ i : ι, -((supconClassCard label i : ℝ) - 1)⁻¹ *
    ∑ j ∈ supconPosSet label i,
      Real.log (cosineGaussianKernel (fun k ↦ Finset.univ.erase k) f f τ i j)

lemma supconLoss_def [Fintype ι] [DecidableEq ι] [DecidableEq γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (label : ι → γ) (f : ι → E) (τ : ℝ) :
    supconLoss label f τ = ∑ i : ι, -((supconClassCard label i : ℝ) - 1)⁻¹ *
      ∑ j ∈ supconPosSet label i,
        Real.log (cosineGaussianKernel (fun k ↦ Finset.univ.erase k) f f τ i j) := by
  rfl

/-- **Supervised Contrastive Loss is an instance of I-Con**:
reducing directly via `infoNCE_eq_iconDiscreteLoss` with `S i = supconPosSet label i` and
`U i = Finset.univ.erase i`. -/
theorem supcon_is_icon [Fintype ι] [DecidableEq ι] [DecidableEq γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {label : ι → γ} (hS : ∀ i, (supconPosSet label i).Nonempty)
    (f : ι → E) (τ : ℝ) :
    let p := uniformSetKernel (supconPosSet label)
    let q := cosineGaussianKernel (fun k ↦ Finset.univ.erase k) f f τ
    IsRowStochasticCond p ∧ IsRowStochasticCond q ∧ (∀ i j, q i j = 0 → p i j = 0) ∧
      iconDiscreteLoss p q =
        supconLoss label f τ - ∑ i : ι, Real.log ((supconClassCard label i : ℝ) - 1) ∧
      iconDiscreteLoss p q = iconCrossEntropy p q - iconEntropy p ∧
      0 ≤ iconDiscreteLoss p q ∧ (iconDiscreteLoss p q = 0 ↔ p = q) := by
  intro p q
  have hsub : ∀ i, supconPosSet label i ⊆ Finset.univ.erase i := fun i ↦ by
    rw [supconPosSet_def]; exact Finset.filter_subset _ _
  have h := infoNCE_eq_iconDiscreteLoss hS hsub f τ
  dsimp only at h
  have hloss : supconLoss label f τ =
      infoNCELoss (fun k ↦ Finset.univ.erase k) (supconPosSet label) f τ := by
    rw [supconLoss_def, infoNCELoss_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [supconPosSet_card_cast (hS i)]
  have hcard : ∑ i : ι, Real.log ((supconPosSet label i).card : ℝ) =
      ∑ i : ι, Real.log ((supconClassCard label i : ℝ) - 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [supconPosSet_card_cast (hS i)]
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  rw [h.2.2.2.1, hloss, hcard]

end SupCon

section XSampleContrastive

variable {ι E₁ E₂ : Type*}

/-- **X-Sample Contrastive Learning (XCL) is an instance of I-Con**:
for paired encoders `g : ι → E₁` and `f : ι → E₂` with temperatures `τp, τq` over nonempty
candidate sets `U`, `p = cosineGaussianKernel U g g τp` and `q = cosineGaussianKernel U f f τq`
satisfy row-stochasticity, matching support, and `iconDiscreteLoss p q = iconCrossEntropy p q -
iconEntropy p`. -/
theorem xcl_is_icon [Fintype ι] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {U : ι → Finset ι}
    (hU : ∀ i, (U i).Nonempty) (g : ι → E₁) (f : ι → E₂) (τp τq : ℝ) :
    let p := cosineGaussianKernel U g g τp
    let q := cosineGaussianKernel U f f τq
    IsRowStochasticCond p ∧ IsRowStochasticCond q ∧ (∀ i j, q i j = 0 → p i j = 0) ∧
      iconDiscreteLoss p q = iconCrossEntropy p q - iconEntropy p ∧
      0 ≤ iconDiscreteLoss p q ∧ (iconDiscreteLoss p q = 0 ↔ p = q) := by
  intro p q
  have hp := isRowStochasticCond_cosineGaussianKernel hU g g τp
  have hq := isRowStochasticCond_cosineGaussianKernel hU f f τq
  have hsupp : ∀ i j, q i j = 0 → p i j = 0 := fun i j hq0 ↦ by
    by_cases hj : j ∈ U i
    · exact absurd hq0 (cosineGaussianKernel_pos_of_mem f f τq hj).ne'
    · exact cosineGaussianKernel_of_notMem g g τp hj
  exact ⟨hp, hq, hsupp, iconDiscreteLoss_eq_crossEntropy_sub_entropy hsupp,
    iconDiscreteLoss_nonneg hp hq hsupp, iconDiscreteLoss_eq_zero_iff hp hq hsupp⟩

/-- Log-sum-exp cross-entropy expansion for X-Sample Contrastive Learning. -/
theorem xcl_crossEntropy_eq [Fintype ι] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {U : ι → Finset ι}
    (hU : ∀ i, (U i).Nonempty) (g : ι → E₁) (f : ι → E₂) (τp τq : ℝ) :
    let p := cosineGaussianKernel U g g τp
    let q := cosineGaussianKernel U f f τq
    iconCrossEntropy p q =
      ∑ i : ι, (Real.log (∑ k ∈ U i, Real.exp (⟪f i, f k⟫ / τq)) -
        ∑ j ∈ U i, p i j * (⟪f i, f j⟫ / τq)) := by
  intro p q
  have hp := isRowStochasticCond_cosineGaussianKernel hU g g τp
  rw [iconCrossEntropy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : ∑ j : ι, -p i j * Real.log (q i j) =
      ∑ j ∈ U i, p i j * (Real.log (∑ k ∈ U i, Real.exp (⟪f i, f k⟫ / τq)) -
        ⟪f i, f j⟫ / τq) := by
    rw [← Finset.sum_subset (Finset.subset_univ (U i))
      (fun j _ hj ↦ by simp [p, cosineGaussianKernel_of_notMem g g τp hj])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    dsimp only [q]
    rw [cosineGaussianKernel_of_mem f f τq hj,
      Real.log_div (Real.exp_pos _).ne' (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (hU i)).ne',
      Real.log_exp]
    ring
  have hpU : ∑ j ∈ U i, p i j = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ (U i))
      (fun j _ hj ↦ cosineGaussianKernel_of_notMem g g τp hj)]
    exact hp.sum_eq i
  simp_rw [hsub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpU, one_mul]

/-- Off-diagonal, unit-temperature XCL specialization (`supplment/feature-learning.tex`
L142–150). -/
theorem xcl_offDiag_unitTemp_is_icon [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (g : ι → E₁) (f : ι → E₂) :
    let U : ι → Finset ι := fun i ↦ Finset.univ.erase i
    let p := cosineGaussianKernel U g g 1
    let q := cosineGaussianKernel U f f 1
    iconDiscreteLoss p q = iconCrossEntropy p q - iconEntropy p ∧
      0 ≤ iconDiscreteLoss p q ∧ (iconDiscreteLoss p q = 0 ↔ p = q) := by
  intro U p q
  have h := xcl_is_icon (fun i ↦ let ⟨j, hj⟩ := exists_ne i
    ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩) g f 1 1
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end XSampleContrastive

section CMCAndCLIP

variable {ι M E : Type*}

/-- Euclidean-Gaussian conditional kernel over opposite-modality candidate sets `U i` used in
CMC (`supplment/feature-learning.tex` L165). -/
noncomputable def cmcGaussianKernel [NormedAddCommGroup E] (U : ι → Finset ι) (f : ι → E) :
    ι → ι → ℝ :=
  expScoreKernel U (fun i j ↦ -(‖f i - f j‖ ^ 2))

lemma cmcGaussianKernel_def [NormedAddCommGroup E] (U : ι → Finset ι) (f : ι → E) :
    cmcGaussianKernel U f = expScoreKernel U (fun i j ↦ -(‖f i - f j‖ ^ 2)) := by
  rfl

@[simp, grind =]
lemma cmcGaussianKernel_of_mem [NormedAddCommGroup E] {U : ι → Finset ι} (f : ι → E)
    {i j : ι} (hj : j ∈ U i) :
    cmcGaussianKernel U f i j =
      Real.exp (-(‖f i - f j‖ ^ 2)) / ∑ k ∈ U i, Real.exp (-(‖f i - f k‖ ^ 2)) := by
  rw [cmcGaussianKernel_def]; exact expScoreKernel_of_mem _ hj

@[simp, grind =]
lemma cmcGaussianKernel_of_notMem [NormedAddCommGroup E] {U : ι → Finset ι} (f : ι → E)
    {i j : ι} (hj : j ∉ U i) :
    cmcGaussianKernel U f i j = 0 := by
  rw [cmcGaussianKernel_def]; exact expScoreKernel_of_notMem _ hj

lemma cmcGaussianKernel_pos_of_mem [NormedAddCommGroup E] {U : ι → Finset ι} (f : ι → E)
    {i j : ι} (hj : j ∈ U i) :
    0 < cmcGaussianKernel U f i j := by
  rw [cmcGaussianKernel_def]; exact expScoreKernel_pos_of_mem _ hj

/-- CMC cross-entropy objective over cross-modal positive sets `S i` and opposite-modality
candidate sets `U i`. -/
noncomputable def cmcLoss [Fintype ι] [NormedAddCommGroup E] (U S : ι → Finset ι)
    (f : ι → E) : ℝ :=
  ∑ i : ι, -((S i).card : ℝ)⁻¹ * ∑ j ∈ S i, Real.log (cmcGaussianKernel U f i j)

lemma cmcLoss_def [Fintype ι] [NormedAddCommGroup E] (U S : ι → Finset ι) (f : ι → E) :
    cmcLoss U S f =
      ∑ i : ι, -((S i).card : ℝ)⁻¹ * ∑ j ∈ S i, Real.log (cmcGaussianKernel U f i j) := by
  rfl

/-- **CMC is an instance of I-Con (`\label{thm:cmc}`, Euclidean Gaussian kernel)**:
with modality map `V : ι → M`, positive cross-modal sets `S i`, and opposite-modality candidate
sets `U i` (`S i ⊆ U i`, `V k ≠ V i` for `k ∈ U i`), `p = uniformSetKernel S` and
`q = cmcGaussianKernel U f` are row-stochastic, supported solely on opposite-modality indices, and
satisfy the exact `cmcLoss` decomposition. -/
theorem cmc_is_icon [Fintype ι] [NormedAddCommGroup E] (V : ι → M) {U S : ι → Finset ι}
    (hS : ∀ i, (S i).Nonempty) (hSU : ∀ i, S i ⊆ U i)
    (hUV : ∀ i, ∀ k ∈ U i, V k ≠ V i) (f : ι → E) :
    let p := uniformSetKernel S
    let q := cmcGaussianKernel U f
    IsRowStochasticCond p ∧ IsRowStochasticCond q ∧ (∀ i j, q i j = 0 → p i j = 0) ∧
      (∀ i j, p i j ≠ 0 → V j ≠ V i) ∧ (∀ i j, q i j ≠ 0 → V j ≠ V i) ∧
      iconDiscreteLoss p q = cmcLoss U S f - ∑ i : ι, Real.log ((S i).card : ℝ) ∧
      iconDiscreteLoss p q = iconCrossEntropy p q - iconEntropy p ∧
      0 ≤ iconDiscreteLoss p q ∧ (iconDiscreteLoss p q = 0 ↔ p = q) := by
  intro p q
  have hp := isRowStochasticCond_uniformSetKernel hS
  have hq : IsRowStochasticCond q := by
    dsimp only [q]; rw [cmcGaussianKernel_def]
    exact isRowStochasticCond_expScoreKernel (fun i ↦ (hS i).mono (hSU i)) _
  have hsupp : ∀ i j, q i j = 0 → p i j = 0 := fun i j hq0 ↦ by
    by_cases hj : j ∈ S i
    · exact absurd hq0 (cmcGaussianKernel_pos_of_mem f (hSU i hj)).ne'
    · exact uniformSetKernel_of_notMem hj
  have hpV : ∀ i j, p i j ≠ 0 → V j ≠ V i := fun i j hp0 ↦ by
    by_cases hj : j ∈ S i
    · exact hUV i j (hSU i hj)
    · exact absurd (uniformSetKernel_of_notMem hj) hp0
  have hqV : ∀ i j, q i j ≠ 0 → V j ≠ V i := fun i j hq0 ↦ by
    by_cases hj : j ∈ U i
    · exact hUV i j hj
    · exact absurd (cmcGaussianKernel_of_notMem f hj) hq0
  refine ⟨hp, hq, hsupp, hpV, hqV, ?_, iconDiscreteLoss_eq_crossEntropy_sub_entropy hsupp,
    iconDiscreteLoss_nonneg hp hq hsupp, iconDiscreteLoss_eq_zero_iff hp hq hsupp⟩
  rw [cmcLoss_def]
  exact iconDiscreteLoss_uniformSetKernel hS fun i j hj ↦
    (cmcGaussianKernel_pos_of_mem f (hSU i hj)).ne'

/-- **CLIP is an instance of I-Con (`\label{thm:cmc}`, cosine Gaussian kernel)**:
over opposite-modality candidate sets `U i` and cross-modal positive sets `S i ⊆ U i`,
`p = uniformSetKernel S` and `q = cosineGaussianKernel U f f τ` satisfy row-stochasticity,
cross-modal support, and the `infoNCELoss` identity. -/
theorem clip_is_icon [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (V : ι → M)
    {U S : ι → Finset ι} (hS : ∀ i, (S i).Nonempty) (hSU : ∀ i, S i ⊆ U i)
    (hUV : ∀ i, ∀ k ∈ U i, V k ≠ V i) (f : ι → E) (τ : ℝ) :
    let p := uniformSetKernel S
    let q := cosineGaussianKernel U f f τ
    IsRowStochasticCond p ∧ IsRowStochasticCond q ∧ (∀ i j, q i j = 0 → p i j = 0) ∧
      (∀ i j, p i j ≠ 0 → V j ≠ V i) ∧ (∀ i j, q i j ≠ 0 → V j ≠ V i) ∧
      iconDiscreteLoss p q = infoNCELoss U S f τ - ∑ i : ι, Real.log ((S i).card : ℝ) ∧
      iconDiscreteLoss p q = iconCrossEntropy p q - iconEntropy p ∧
      0 ≤ iconDiscreteLoss p q ∧ (iconDiscreteLoss p q = 0 ↔ p = q) := by
  intro p q
  have h := infoNCE_eq_iconDiscreteLoss hS hSU f τ
  have hpV : ∀ i j, p i j ≠ 0 → V j ≠ V i := fun i j hp0 ↦ by
    by_cases hj : j ∈ S i
    · exact hUV i j (hSU i hj)
    · exact absurd (uniformSetKernel_of_notMem hj) hp0
  have hqV : ∀ i j, q i j ≠ 0 → V j ≠ V i := fun i j hq0 ↦ by
    by_cases hj : j ∈ U i
    · exact hUV i j hj
    · exact absurd (cosineGaussianKernel_of_notMem f f τ hj) hq0
  exact ⟨h.1, h.2.1, h.2.2.1, hpV, hqV, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Single-positive CLIP specialization over the opposite-modality filter
`U i = Finset.univ.filter (fun k ↦ V k ≠ V i)`. -/
theorem clip_singlePositive_eq_iconDiscreteLoss [Fintype ι] [DecidableEq ι] [DecidableEq M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (V : ι → M) {pos : ι → ι}
    (hposV : ∀ i, V (pos i) ≠ V i) (f : ι → E) (τ : ℝ) :
    let U : ι → Finset ι := fun i ↦ Finset.univ.filter (fun k ↦ V k ≠ V i)
    let p := pointMassKernel pos
    let q := cosineGaussianKernel U f f τ
    IsRowStochasticCond p ∧ IsRowStochasticCond q ∧
      iconDiscreteLoss p q = simclrLoss U pos f τ ∧ 0 ≤ iconDiscreteLoss p q := by
  intro U p q
  have h := simclr_eq_iconDiscreteLoss (U := U)
    (fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hposV i⟩) f τ
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

/-- For unit-norm embeddings `‖f i‖ = 1`, `cmcGaussianKernel U f` agrees with
`cosineGaussianKernel U f f (1 / 2)`. -/
theorem cmcGaussianKernel_eq_cosineGaussianKernel_of_norm_eq_one [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : ι → Finset ι) (f : ι → E) (hf : ∀ i, ‖f i‖ = 1) :
    cmcGaussianKernel U f = cosineGaussianKernel U f f (1 / 2) := by
  have h := (euclideanGaussian_eq_cosineGaussian_of_norm_eq_one U f (1 / 2) hf).2
  rw [cmcGaussianKernel_def]
  simpa [show (2 * (1 / 2 : ℝ)) = 1 by norm_num] using h

end CMCAndCLIP

end Papers.arxiv_2504_16929
