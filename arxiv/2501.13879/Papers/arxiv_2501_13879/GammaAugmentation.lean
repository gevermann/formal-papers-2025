module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André F. B. Menezes, Andrew C. Parnell,
   Keefe Murphy, "Finite mixture representations of zero-and-$N$-inflated distributions for
   count-compositional data", arXiv:2501.13879 (v2), https://arxiv.org/abs/2501.13879, DOI:
   https://doi.org/10.1016/j.jmva.2025.105492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Statistics.Nonparametric.GammaKernel.Basic
public import Papers.arxiv_2501_13879.GaussMultiplication

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Three-Step $\mathrm{PTN}$ Data Augmentation for the $\mathrm{ZANIDM}$ Concentration Parameter

This module formalizes Hamura's three-step Beta/Gamma data-augmentation scheme and independent
power-truncated-normal ($\mathrm{PTN}$) Metropolis--Hastings sampler for the concentration
parameter $\alpha_j$ in the $\mathrm{ZANIDM}$ model from `arXiv:2501.13879v2`, building on
`prod_range_gamma_add_div` and `hamuraCFactor` imported from
`Papers.arxiv_2501_13879.GaussMultiplication`, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13879.alphaTargetKernel`,
  `Papers.arxiv_2501_13879.stepOne_beta_augmentation_eq`,
  `Papers.arxiv_2501_13879.integral_stepOneJointDensity_eq_alphaTargetKernel`, and
  `Papers.arxiv_2501_13879.hamura_stepOne_exponent_erratum_witness` — Step 1 Beta
  augmentation, marginalization recovery, and refutation of the printed exponent $c + t - 1/2$.
* `Papers.arxiv_2501_13879.ptnKernel`,
  `Papers.arxiv_2501_13879.stepTwo_gamma_augmentation_eq`, and
  `Papers.arxiv_2501_13879.integral_stepTwo_marginal_eq_stepOne` — Step 2 Gamma augmentation
  and marginalization.
* `Papers.arxiv_2501_13879.ptnMeasure`, `Papers.arxiv_2501_13879.ptnProposalDensity`,
  `Papers.arxiv_2501_13879.ptnMhKernel`, `Papers.arxiv_2501_13879.mhAcceptProb_ptn`,
  `Papers.arxiv_2501_13879.isMarkovKernel_ptnMhKernel`,
  `Papers.arxiv_2501_13879.isReversible_ptnMhKernel`,
  `Papers.arxiv_2501_13879.invariant_ptnMhKernel`, and
  `Papers.arxiv_2501_13879.tendsto_ptnAcceptProb_atTop` — Step 3 $\mathrm{PTN}$ integrability,
  independent $\mathrm{PTN}$--MH kernel reversibility/invariance, and acceptance limit $1$.

## Source correspondence

* Full conditional target $\pi(\alpha_j)$: `\label{eq:target_alpha_da_ptn}`
  (`00__main_arXiv.tex` L894–897).
* Step 1 (Beta data augmentation), Step 2 (Gamma data augmentation), and Step 3
  (independent $\mathrm{PTN}$ Metropolis--Hastings): Supp. Mat. S.B (`00__main_arXiv.tex`
  L1576–1615), including `\label{eq:target_da_ptn_rho_w}` (L1600).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13879

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Alpha full conditional target, Step 1 Beta augmentation, and discrepancy witness -/

/-- Unnormalized full conditional target density $\pi(\alpha_j)$ under prior
$\alpha_j \sim \mathrm{Gamma}[c_j, d_j]$. -/
def alphaTargetKernel (c d_rate sumLogLam : ℝ) (t : ℕ) (α : ℝ) : ℝ :=
  if 0 < α then
    α ^ (c - 1) / (Real.Gamma α) ^ t * Real.exp (-α * (d_rate - sumLogLam))
  else 0

/-- Definitional unfolding of `alphaTargetKernel`. -/
theorem alphaTargetKernel_def (c d_rate sumLogLam : ℝ) (t : ℕ) :
    alphaTargetKernel c d_rate sumLogLam t = fun α ↦
      if 0 < α then
        α ^ (c - 1) / (Real.Gamma α) ^ t * Real.exp (-α * (d_rate - sumLogLam))
      else 0 :=
  (rfl)

/-- Pointwise evaluation of `alphaTargetKernel`. -/
@[simp, grind =]
theorem alphaTargetKernel_apply (c d_rate sumLogLam : ℝ) (t : ℕ) (α : ℝ) :
    alphaTargetKernel c d_rate sumLogLam t α =
      if 0 < α then
        α ^ (c - 1) / (Real.Gamma α) ^ t * Real.exp (-α * (d_rate - sumLogLam))
      else 0 :=
  (rfl)

/-- `alphaTargetKernel` is strictly positive for `0 < α`. -/
theorem alphaTargetKernel_pos (c d_rate sumLogLam : ℝ) (t : ℕ) {α : ℝ} (hα : 0 < α) :
    0 < alphaTargetKernel c d_rate sumLogLam t α := by
  rw [alphaTargetKernel_apply, ite_eq_left_iff.mpr fun hc ↦ (hc hα).elim]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hα _)
    (pow_pos (Real.Gamma_pos_of_pos hα) t)) (Real.exp_pos _)

/-- `alphaTargetKernel` is nonnegative everywhere. -/
theorem alphaTargetKernel_nonneg (c d_rate sumLogLam : ℝ) (t : ℕ) (α : ℝ) :
    0 ≤ alphaTargetKernel c d_rate sumLogLam t α := by
  by_cases hα : 0 < α
  · exact (alphaTargetKernel_pos c d_rate sumLogLam t hα).le
  · simp [hα]

/-- Borel measurability of `alphaTargetKernel`. -/
@[fun_prop]
theorem measurable_alphaTargetKernel (c d_rate sumLogLam : ℝ) (t : ℕ) :
    Measurable (alphaTargetKernel c d_rate sumLogLam t) := by
  have heq : alphaTargetKernel c d_rate sumLogLam t = (Ioi (0 : ℝ)).indicator
      (fun α ↦ α ^ (c - 1) / (Real.Gamma α) ^ t * Real.exp (-α * (d_rate - sumLogLam))) := by
    ext α
    by_cases hα : 0 < α <;> simp [hα]
  rw [heq]
  exact (((measurable_id.pow_const _).div (Real.measurable_Gamma.pow_const t)).mul
    (measurable_id.neg.mul_const _).exp).indicator measurableSet_Ioi

/-- The $\alpha$-independent normalization factor from Step 1 Beta data augmentation. -/
def stepOneBetaAugConst (t : ℕ) (ρ : ℕ → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(((t : ℝ) - 1) / 2)) *
    ∏ k ∈ Finset.Icc 2 t,
      (Real.Gamma (((t : ℝ) - (k : ℝ) + 1) / t))⁻¹ *
        (ρ k) ^ (((k : ℝ) - 1) / t - 1) *
        (1 - ρ k) ^ (((t : ℝ) - (k : ℝ) + 1) / t - 1)

/-- Definitional unfolding of `stepOneBetaAugConst`. -/
theorem stepOneBetaAugConst_def (t : ℕ) (ρ : ℕ → ℝ) :
    stepOneBetaAugConst t ρ =
      (2 * Real.pi) ^ (-(((t : ℝ) - 1) / 2)) *
        ∏ k ∈ Finset.Icc 2 t,
          (Real.Gamma (((t : ℝ) - (k : ℝ) + 1) / t))⁻¹ *
            (ρ k) ^ (((k : ℝ) - 1) / t - 1) *
            (1 - ρ k) ^ (((t : ℝ) - (k : ℝ) + 1) / t - 1) :=
  (rfl)

/-- `stepOneBetaAugConst t ρ` is strictly positive when `1 ≤ t` and `ρ k ∈ (0, 1)` for all
`k ∈ Finset.Icc 2 t`. -/
theorem stepOneBetaAugConst_pos {t : ℕ} (ht : 1 ≤ t) {ρ : ℕ → ℝ}
    (hρ : ∀ k ∈ Finset.Icc 2 t, ρ k ∈ Set.Ioo (0 : ℝ) 1) :
    0 < stepOneBetaAugConst t ρ := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  refine mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Finset.prod_pos fun k hk ↦ ?_)
  have hk_bnd := Finset.mem_Icc.mp hk
  have hb_pos : 0 < ((t : ℝ) - (k : ℝ) + 1) / t := by
    have hk_le : (k : ℝ) ≤ t := by exact_mod_cast hk_bnd.2
    exact div_pos (by linarith) ht_pos
  have hρk := hρ k hk
  exact mul_pos (mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hb_pos))
    (Real.rpow_pos_of_pos hρk.1 _)) (Real.rpow_pos_of_pos (sub_pos.mpr hρk.2) _)

/-- **Step 1 Beta data augmentation (repaired L1587–1594)**: multiplying `alphaTargetKernel`
by $\prod_{k=2}^t \mathrm{Beta}(\rho_k \mid \alpha + (k - 1)/t, (t - k + 1)/t)$ yields an
$\alpha$-independent constant `stepOneBetaAugConst t ρ` times
$\alpha^{c + t - 3/2} \exp(-\alpha(d - S - \sum_{k=2}^t \log \rho_k - t)) \alpha^{-t\alpha}
C(\alpha)$. -/
theorem stepOne_beta_augmentation_eq {t : ℕ} (ht : 1 ≤ t) {α : ℝ} (hα : 0 < α)
    (c d_rate sumLogLam : ℝ) (ρ : ℕ → ℝ)
    (hρ : ∀ k ∈ Finset.Icc 2 t, ρ k ∈ Set.Ioo (0 : ℝ) 1) :
    alphaTargetKernel c d_rate sumLogLam t α *
        ∏ k ∈ Finset.Icc 2 t,
          betaPDFReal (α + ((k : ℝ) - 1) / t) (((t : ℝ) - (k : ℝ) + 1) / t) (ρ k) =
      stepOneBetaAugConst t ρ *
        (α ^ (c + (t : ℝ) - 3 / 2) *
          Real.exp (-α * (d_rate - sumLogLam - ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) -
            (t : ℝ))) *
          α ^ (-((t : ℝ) * α)) * hamuraCFactor t α) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hGα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hterm : ∀ k ∈ Finset.Icc 2 t,
      betaPDFReal (α + ((k : ℝ) - 1) / t) (((t : ℝ) - (k : ℝ) + 1) / t) (ρ k) =
        (Real.Gamma (α + 1) / Real.Gamma (α + ((k : ℝ) - 1) / t)) *
          ((Real.Gamma (((t : ℝ) - (k : ℝ) + 1) / t))⁻¹ *
            (ρ k) ^ (((k : ℝ) - 1) / t - 1) *
            (1 - ρ k) ^ (((t : ℝ) - (k : ℝ) + 1) / t - 1)) *
          Real.exp (α * Real.log (ρ k)) := by
    intro k hk
    have hρk := hρ k hk
    have h1ρ : 0 < 1 - ρ k := sub_pos.mpr hρk.2
    have hsum_ab : α + ((k : ℝ) - 1) / t + (((t : ℝ) - (k : ℝ) + 1) / t) = α + 1 := by
      field_simp; ring
    have hρ_split : (ρ k) ^ (α + ((k : ℝ) - 1) / t - 1) =
        (ρ k) ^ (((k : ℝ) - 1) / t - 1) * Real.exp (α * Real.log (ρ k)) := by
      rw [show α + ((k : ℝ) - 1) / t - 1 = (((k : ℝ) - 1) / t - 1) + α by ring,
        Real.rpow_add hρk.1]
      congr 1
      rw [Real.rpow_def_of_pos hρk.1, mul_comm]
    rw [betaPDFReal, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hρk.1, hρk.2⟩).elim,
      beta, hsum_ab, hρ_split]
    simp only [one_div, inv_div]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc,
    show t + 1 - 2 = t - 1 by omega, ← Real.exp_sum, ← Finset.mul_sum]
  have hGα_pow : (Real.Gamma (α + 1)) ^ (t - 1) / (Real.Gamma α) ^ t =
      α ^ (t - 1) / Real.Gamma α := by
    have ht1 : t = (t - 1) + 1 := by omega
    rw [Real.Gamma_add_one hα.ne', mul_pow]
    conv_lhs => rhs; rw [ht1, pow_succ]
    field_simp
  have hprod_gamma :
      Real.Gamma α * (∏ k ∈ Finset.Icc 2 t, Real.Gamma (α + ((k : ℝ) - 1) / t)) =
        ∏ j ∈ Finset.range t, Real.Gamma (α + (j : ℝ) / t) := by
    have ht1 : t = (t - 1) + 1 := by omega
    have hrange : Finset.range t = Finset.range ((t - 1) + 1) := congrArg Finset.range ht1
    conv_rhs => rw [hrange, Finset.prod_range_succ']
    simp only [Nat.cast_zero, zero_div, add_zero]
    rw [mul_comm _ (Real.Gamma α)]
    congr 1
    refine Finset.prod_bij (fun k _ ↦ k - 2)
      (fun k hk ↦ by
        have hk_bnd := Finset.mem_Icc.mp hk
        exact Finset.mem_range.mpr (by omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have h1 := (Finset.mem_Icc.mp hk₁).1
        have h2 := (Finset.mem_Icc.mp hk₂).1
        omega)
      (fun j hj ↦ ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by
        have hj' := Finset.mem_range.mp hj; omega⟩, by omega⟩)
      (fun k hk ↦ by
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hcast : ((k - 2 + 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          have hk_sub : k - 2 + 1 = k - 1 := by omega
          rw [hk_sub, Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast])
  have hgauss' : Real.Gamma α *
      (∏ k ∈ Finset.Icc 2 t, Real.Gamma (α + ((k : ℝ) - 1) / t)) =
      (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) * (t : ℝ) ^ (1 / 2 - (t : ℝ) * α) *
        Real.Gamma ((t : ℝ) * α) := by
    rw [hprod_gamma]; exact prod_range_gamma_add_div ht hα
  have hC_rel : ((t : ℝ) ^ (1 / 2 - (t : ℝ) * α) * Real.Gamma ((t : ℝ) * α))⁻¹ =
      (hamuraCFactor t α) * α ^ (-((t : ℝ) * α - 1 / 2)) * Real.exp ((t : ℝ) * α) := by
    have htz : 0 < (t : ℝ) * α := mul_pos ht_pos hα
    rw [hamuraCFactor_apply, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨ht, hα⟩).elim,
      Real.mul_rpow ht_pos.le hα.le, Real.rpow_sub ht_pos, Real.rpow_sub ht_pos,
      Real.rpow_neg hα.le]
    have ht1 : (t : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    have hta : (t : ℝ) ^ ((t : ℝ) * α) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    have ha1 : α ^ ((t : ℝ) * α - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
    have hGta : Real.Gamma ((t : ℝ) * α) ≠ 0 := (Real.Gamma_pos_of_pos htz).ne'
    have hexp : Real.exp ((t : ℝ) * α) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have hα_pow : α ^ (c - 1) * α ^ (t - 1) * α ^ (-((t : ℝ) * α - 1 / 2)) =
      α ^ (c + (t : ℝ) - 3 / 2) * α ^ (-((t : ℝ) * α)) := by
    rw [← Real.rpow_natCast α (t - 1), Nat.cast_sub ht, Nat.cast_one,
      ← Real.rpow_add hα, ← Real.rpow_add hα, ← Real.rpow_add hα]
    congr 1; ring
  have hexp_comb : Real.exp (-α * (d_rate - sumLogLam)) *
      Real.exp (α * ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k)) * Real.exp ((t : ℝ) * α) =
      Real.exp (-α * (d_rate - sumLogLam - ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - (t : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hpi_inv : ((2 * Real.pi) ^ (((t : ℝ) - 1) / 2))⁻¹ =
      (2 * Real.pi) ^ (-(((t : ℝ) - 1) / 2)) :=
    (Real.rpow_neg (by positivity) _).symm
  have hGprod_ne : (∏ k ∈ Finset.Icc 2 t, Real.Gamma (α + ((k : ℝ) - 1) / t)) ≠ 0 := by
    refine (Finset.prod_pos fun k hk ↦ Real.Gamma_pos_of_pos ?_).ne'
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hk1
      linarith
    exact add_pos_of_pos_of_nonneg hα (div_nonneg hk_nonneg ht_pos.le)
  rw [alphaTargetKernel_apply, ite_eq_left_iff.mpr fun hc ↦ (hc hα).elim,
    stepOneBetaAugConst_def]
  calc α ^ (c - 1) / (Real.Gamma α) ^ t * Real.exp (-α * (d_rate - sumLogLam)) *
        ((Real.Gamma (α + 1)) ^ (t - 1) /
            (∏ k ∈ Finset.Icc 2 t, Real.Gamma (α + ((k : ℝ) - 1) / t)) *
          (∏ k ∈ Finset.Icc 2 t,
            (Real.Gamma (((t : ℝ) - (k : ℝ) + 1) / t))⁻¹ *
              (ρ k) ^ (((k : ℝ) - 1) / t - 1) *
              (1 - ρ k) ^ (((t : ℝ) - (k : ℝ) + 1) / t - 1)) *
          Real.exp (α * ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k)))
      = ((∏ k ∈ Finset.Icc 2 t,
            (Real.Gamma (((t : ℝ) - (k : ℝ) + 1) / t))⁻¹ *
              (ρ k) ^ (((k : ℝ) - 1) / t - 1) *
              (1 - ρ k) ^ (((t : ℝ) - (k : ℝ) + 1) / t - 1)) *
          ((Real.Gamma (α + 1)) ^ (t - 1) / (Real.Gamma α) ^ t) /
          (∏ k ∈ Finset.Icc 2 t, Real.Gamma (α + ((k : ℝ) - 1) / t))) *
        α ^ (c - 1) *
        (Real.exp (-α * (d_rate - sumLogLam)) *
          Real.exp (α * ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k))) := by ring
    _ = ((∏ k ∈ Finset.Icc 2 t,
            (Real.Gamma (((t : ℝ) - (k : ℝ) + 1) / t))⁻¹ *
              (ρ k) ^ (((k : ℝ) - 1) / t - 1) *
              (1 - ρ k) ^ (((t : ℝ) - (k : ℝ) + 1) / t - 1)) *
          (α ^ (t - 1) *
            (Real.Gamma α * ∏ k ∈ Finset.Icc 2 t, Real.Gamma (α + ((k : ℝ) - 1) / t))⁻¹)) *
        α ^ (c - 1) *
        (Real.exp (-α * (d_rate - sumLogLam)) *
          Real.exp (α * ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k))) := by
        rw [hGα_pow, mul_inv]; ring
    _ = (2 * Real.pi) ^ (-(((t : ℝ) - 1) / 2)) *
          (∏ k ∈ Finset.Icc 2 t,
            (Real.Gamma (((t : ℝ) - (k : ℝ) + 1) / t))⁻¹ *
              (ρ k) ^ (((k : ℝ) - 1) / t - 1) *
              (1 - ρ k) ^ (((t : ℝ) - (k : ℝ) + 1) / t - 1)) *
        ((α ^ (c - 1) * α ^ (t - 1) * α ^ (-((t : ℝ) * α - 1 / 2))) *
          (Real.exp (-α * (d_rate - sumLogLam)) *
            Real.exp (α * ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k)) * Real.exp ((t : ℝ) * α)) *
          hamuraCFactor t α) := by
        rw [hgauss', mul_assoc ((2 * Real.pi) ^ _), mul_inv, hC_rel, hpi_inv]; ring
    _ = (2 * Real.pi) ^ (-(((t : ℝ) - 1) / 2)) *
          (∏ k ∈ Finset.Icc 2 t,
            (Real.Gamma (((t : ℝ) - (k : ℝ) + 1) / t))⁻¹ *
              (ρ k) ^ (((k : ℝ) - 1) / t - 1) *
              (1 - ρ k) ^ (((t : ℝ) - (k : ℝ) + 1) / t - 1)) *
        (α ^ (c + (t : ℝ) - 3 / 2) *
          Real.exp (-α * (d_rate - sumLogLam - ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) -
            (t : ℝ))) *
          α ^ (-((t : ℝ) * α)) * hamuraCFactor t α) := by
        rw [hα_pow, hexp_comb]; ring

private lemma integral_betaPDFReal_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : ℝ, betaPDFReal a b x = 1 := by
  have _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have h1 : (∫ x : ℝ, (1 : ℝ) ∂betaMeasure a b) = 1 := by simp
  rw [integral_betaMeasure_eq ha hb] at h1
  simpa only [smul_eq_mul, mul_one] using h1

/-- Extension of `ρ : Fin (t - 1) → ℝ` to `ℕ → ℝ` indexing $k = 2, \dots, t$. -/
def rhoFinToNat (t : ℕ) (ρ : Fin (t - 1) → ℝ) (k : ℕ) : ℝ :=
  if h : 2 ≤ k ∧ k ≤ t then ρ ⟨k - 2, by omega⟩ else 0

/-- Definitional unfolding of `rhoFinToNat`. -/
theorem rhoFinToNat_def (t : ℕ) (ρ : Fin (t - 1) → ℝ) (k : ℕ) :
    rhoFinToNat t ρ k = if h : 2 ≤ k ∧ k ≤ t then ρ ⟨k - 2, by omega⟩ else 0 :=
  (rfl)

@[simp, grind =]
theorem rhoFinToNat_apply (t : ℕ) (ρ : Fin (t - 1) → ℝ) (i : Fin (t - 1)) :
    rhoFinToNat t ρ (i.val + 2) = ρ i := by
  have hi : 2 ≤ i.val + 2 ∧ i.val + 2 ≤ t := by omega
  rw [rhoFinToNat_def]
  exact dite_eq_left hi

/-- Repaired Step 1 Beta-augmented joint density on $\mathbb{R} \times \mathbb{R}^{t-1}$. -/
def stepOneJointDensity (c d_rate sumLogLam : ℝ) (t : ℕ) (α : ℝ)
    (ρ : Fin (t - 1) → ℝ) : ℝ :=
  if 1 ≤ t ∧ 0 < α ∧ ∀ i : Fin (t - 1), ρ i ∈ Set.Ioo (0 : ℝ) 1 then
    stepOneBetaAugConst t (rhoFinToNat t ρ) *
      (α ^ (c + (t : ℝ) - 3 / 2) *
        Real.exp (-α * (d_rate - sumLogLam - ∑ i : Fin (t - 1), Real.log (ρ i) - (t : ℝ))) *
        α ^ (-((t : ℝ) * α)) * hamuraCFactor t α)
  else 0

/-- Definitional unfolding of `stepOneJointDensity`. -/
theorem stepOneJointDensity_def (c d_rate sumLogLam : ℝ) (t : ℕ) (α : ℝ)
    (ρ : Fin (t - 1) → ℝ) :
    stepOneJointDensity c d_rate sumLogLam t α ρ =
      if 1 ≤ t ∧ 0 < α ∧ ∀ i : Fin (t - 1), ρ i ∈ Set.Ioo (0 : ℝ) 1 then
        stepOneBetaAugConst t (rhoFinToNat t ρ) *
          (α ^ (c + (t : ℝ) - 3 / 2) *
            Real.exp (-α * (d_rate - sumLogLam - ∑ i : Fin (t - 1), Real.log (ρ i) - (t : ℝ))) *
            α ^ (-((t : ℝ) * α)) * hamuraCFactor t α)
      else 0 :=
  (rfl)

/-- Pointwise equivalence between `stepOneJointDensity` and `alphaTargetKernel` times the
product of the $(t - 1)$ Beta auxiliary densities. -/
theorem stepOneJointDensity_eq_alphaTargetKernel_mul_prod {t : ℕ} (ht : 1 ≤ t) {α : ℝ}
    (hα : 0 < α) (c d_rate sumLogLam : ℝ) (ρ : Fin (t - 1) → ℝ) :
    stepOneJointDensity c d_rate sumLogLam t α ρ =
      alphaTargetKernel c d_rate sumLogLam t α *
        ∏ i : Fin (t - 1),
          betaPDFReal (α + ((i : ℝ) + 1) / t) (((t : ℝ) - (i : ℝ) - 1) / t) (ρ i) := by
  by_cases hρ : ∀ i : Fin (t - 1), ρ i ∈ Set.Ioo (0 : ℝ) 1
  · have hρ_nat : ∀ k ∈ Finset.Icc 2 t, rhoFinToNat t ρ k ∈ Set.Ioo (0 : ℝ) 1 := by
      intro k hk
      have hk_bnd := Finset.mem_Icc.mp hk
      rw [rhoFinToNat_def, dite_eq_left hk_bnd]
      exact hρ ⟨k - 2, by omega⟩
    have hstep1 := stepOne_beta_augmentation_eq ht hα c d_rate sumLogLam (rhoFinToNat t ρ) hρ_nat
    have hsum : (∑ k ∈ Finset.Icc 2 t, Real.log (rhoFinToNat t ρ k)) =
        ∑ i : Fin (t - 1), Real.log (ρ i) := by
      symm
      refine Finset.sum_bij (fun (i : Fin (t - 1)) _ ↦ i.val + 2)
        (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i j _ _ hij ↦ Fin.ext (by omega))
        (fun k hk ↦ by
          have hk_bnd := Finset.mem_Icc.mp hk
          exact ⟨⟨k - 2, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
        (fun i _ ↦ by rw [rhoFinToNat_apply])
    have hprod : (∏ k ∈ Finset.Icc 2 t,
          betaPDFReal (α + ((k : ℝ) - 1) / t) (((t : ℝ) - (k : ℝ) + 1) / t)
            (rhoFinToNat t ρ k)) =
        ∏ i : Fin (t - 1),
          betaPDFReal (α + ((i : ℝ) + 1) / t) (((t : ℝ) - (i : ℝ) - 1) / t) (ρ i) := by
      symm
      refine Finset.prod_bij (fun (i : Fin (t - 1)) _ ↦ i.val + 2)
        (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i j _ _ hij ↦ Fin.ext (by omega))
        (fun k hk ↦ by
          have hk_bnd := Finset.mem_Icc.mp hk
          exact ⟨⟨k - 2, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
        (fun i _ ↦ by
          rw [rhoFinToNat_apply]
          congr 2 <;> [ (push_cast; ring); (push_cast; ring) ])
    rw [stepOneJointDensity_def, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨ht, hα, hρ⟩).elim,
      ← hsum, ← hstep1, hprod]
  · push Not at hρ
    obtain ⟨i₀, hi₀⟩ := hρ
    have hbeta0 : betaPDFReal (α + ((i₀ : ℝ) + 1) / t) (((t : ℝ) - (i₀ : ℝ) - 1) / t) (ρ i₀) =
        0 := by
      rw [betaPDFReal, ite_eq_right_iff.mpr fun hc ↦ (hi₀ ⟨hc.1, hc.2⟩).elim]
    rw [stepOneJointDensity_def,
      ite_eq_right_iff.mpr fun hc ↦ (hi₀ (hc.2.2 i₀)).elim,
      Finset.prod_eq_zero (Finset.mem_univ i₀) hbeta0, mul_zero]

/-- Marginalizing out $\bm{\rho} \in \mathbb{R}^{t - 1}$ from `stepOneJointDensity` recovers
`alphaTargetKernel`. -/
theorem integral_stepOneJointDensity_eq_alphaTargetKernel {t : ℕ} (ht : 1 ≤ t) {α : ℝ}
    (hα : 0 < α) (c d_rate sumLogLam : ℝ) :
    ∫ ρ : Fin (t - 1) → ℝ, stepOneJointDensity c d_rate sumLogLam t α ρ =
      alphaTargetKernel c d_rate sumLogLam t α := by
  have heq : (fun ρ : Fin (t - 1) → ℝ ↦ stepOneJointDensity c d_rate sumLogLam t α ρ) =
      fun ρ ↦ alphaTargetKernel c d_rate sumLogLam t α *
        ∏ i : Fin (t - 1),
          betaPDFReal (α + ((i : ℝ) + 1) / t) (((t : ℝ) - (i : ℝ) - 1) / t) (ρ i) :=
    funext fun ρ ↦ stepOneJointDensity_eq_alphaTargetKernel_mul_prod ht hα c d_rate sumLogLam ρ
  rw [heq, integral_const_mul, integral_fintype_prod_volume_eq_prod]
  have h1 : (∏ i : Fin (t - 1),
      ∫ x : ℝ, betaPDFReal (α + ((i : ℝ) + 1) / t) (((t : ℝ) - (i : ℝ) - 1) / t) x) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have ha_i : 0 < α + ((i : ℝ) + 1) / t := by positivity
    have hb_i : 0 < ((t : ℝ) - (i : ℝ) - 1) / t := by
      have hi : (i : ℝ) + 1 < t := by exact_mod_cast show i.val + 1 < t by omega
      exact div_pos (by linarith) ht_pos
    exact integral_betaPDFReal_eq_one ha_i hb_i
  rw [h1, mul_one]

/-- Marginalizing `alphaTargetKernel` against the product Beta law `Measure.pi` over
`Fin (t - 1) → ℝ` recovers `alphaTargetKernel`. -/
theorem integral_pi_betaMeasure_alphaTargetKernel {t : ℕ} (ht : 1 ≤ t) {α : ℝ} (hα : 0 < α)
    (c d_rate sumLogLam : ℝ) :
    ∫ _ρ : Fin (t - 1) → ℝ, alphaTargetKernel c d_rate sumLogLam t α
        ∂(Measure.pi fun i : Fin (t - 1) ↦
          betaMeasure (α + ((i : ℝ) + 1) / t) (((t : ℝ) - (i : ℝ) - 1) / t)) =
      alphaTargetKernel c d_rate sumLogLam t α := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have _ : ∀ i : Fin (t - 1), IsProbabilityMeasure
      (betaMeasure (α + ((i : ℝ) + 1) / t) (((t : ℝ) - (i : ℝ) - 1) / t)) := fun i ↦ by
    have ha_i : 0 < α + ((i : ℝ) + 1) / t := by positivity
    have hb_i : 0 < ((t : ℝ) - (i : ℝ) - 1) / t := by
      have hi : (i : ℝ) + 1 < t := by exact_mod_cast show i.val + 1 < t by omega
      exact div_pos (by linarith) ht_pos
    exact isProbabilityMeasureBeta ha_i hb_i
  simp

/-- **Source discrepancy witness for Supp. Mat. S.B (L1589)**: the printed exponent
$c_j + t_j - 1/2$ in $\pi(\alpha_j \mid \bm{\rho}_j)$ is off by $\alpha_j$ (should be
$c_j + t_j - 3/2$). At $t = 2, c = 1, d = 1, S = 0, \rho_2 = 1/2$, comparing $\alpha = 1$ and
$\alpha = 2$ shows that the printed expression is not proportional in $\alpha$ to the true
Beta-augmented joint density. -/
theorem hamura_stepOne_exponent_erratum_witness :
    let t : ℕ := 2
    let c : ℝ := 1
    let d_rate : ℝ := 1
    let sumLogLam : ℝ := 0
    let ρ : ℕ → ℝ := fun _ ↦ 1 / 2
    let trueJoint : ℝ → ℝ := fun α ↦
      alphaTargetKernel c d_rate sumLogLam t α *
        ∏ k ∈ Finset.Icc 2 t,
          betaPDFReal (α + ((k : ℝ) - 1) / t) (((t : ℝ) - (k : ℝ) + 1) / t) (ρ k)
    let printedRHS : ℝ → ℝ := fun α ↦
      α ^ (c + (t : ℝ) - 1 / 2) *
        Real.exp (-α * (d_rate - sumLogLam - ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - (t : ℝ))) *
        α ^ (-((t : ℝ) * α)) * hamuraCFactor t α
    trueJoint 2 / trueJoint 1 ≠ printedRHS 2 / printedRHS 1 ∧
      ¬ ∃ K : ℝ, ∀ α > 0, trueJoint α = K * printedRHS α := by
  intro t c d_rate sumLogLam ρ trueJoint printedRHS
  have ht : 1 ≤ t := by decide
  have hρ : ∀ k ∈ Finset.Icc 2 t, ρ k ∈ Set.Ioo (0 : ℝ) 1 := fun _ _ ↦ by
    dsimp only [ρ]; exact ⟨by norm_num, by norm_num⟩
  let core : ℝ → ℝ := fun α ↦
    α ^ (c + (t : ℝ) - 3 / 2) *
      Real.exp (-α * (d_rate - sumLogLam - ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - (t : ℝ))) *
      α ^ (-((t : ℝ) * α)) * hamuraCFactor t α
  have hcore_pos : ∀ {α : ℝ}, 0 < α → 0 < core α := fun {α} hα ↦
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hα _) (Real.exp_pos _))
      (Real.rpow_pos_of_pos hα _)) (hamuraCFactor_pos ht hα)
  have htrue : ∀ {α : ℝ}, 0 < α → trueJoint α = stepOneBetaAugConst t ρ * core α :=
    fun {α} hα ↦ stepOne_beta_augmentation_eq ht hα c d_rate sumLogLam ρ hρ
  have hprint : ∀ {α : ℝ}, 0 < α → printedRHS α = α * core α := fun {α} hα ↦ by
    have hpow : α ^ (c + (t : ℝ) - 1 / 2) = α * α ^ (c + (t : ℝ) - 3 / 2) := by
      rw [show c + (t : ℝ) - 1 / 2 = (c + (t : ℝ) - 3 / 2) + 1 by ring,
        Real.rpow_add_one hα.ne', mul_comm]
    dsimp only [printedRHS, core]
    rw [hpow]; ring
  have hK_pos : 0 < stepOneBetaAugConst t ρ := stepOneBetaAugConst_pos ht hρ
  have hc1 : 0 < core 1 := hcore_pos zero_lt_one
  have hc2 : 0 < core 2 := hcore_pos zero_lt_two
  have hrat : trueJoint 2 / trueJoint 1 ≠ printedRHS 2 / printedRHS 1 := by
    rw [htrue zero_lt_two, htrue zero_lt_one, hprint zero_lt_two, hprint zero_lt_one]
    have hL : (stepOneBetaAugConst t ρ * core 2) / (stepOneBetaAugConst t ρ * core 1) =
        core 2 / core 1 := mul_div_mul_left _ _ hK_pos.ne'
    have hR : (2 * core 2) / (1 * core 1) = 2 * (core 2 / core 1) := by ring
    rw [hL, hR]
    have hq_pos : 0 < core 2 / core 1 := div_pos hc2 hc1
    linarith
  refine ⟨hrat, ?_⟩
  rintro ⟨K, hK⟩
  have h1 := hK 1 zero_lt_one
  have h2 := hK 2 zero_lt_two
  rw [htrue zero_lt_one, hprint zero_lt_one, one_mul] at h1
  rw [htrue zero_lt_two, hprint zero_lt_two] at h2
  have hK_eq : K = stepOneBetaAugConst t ρ := by
    exact (mul_right_cancel₀ hc1.ne' h1).symm
  rw [hK_eq] at h2
  nlinarith [mul_pos hK_pos hc2]

/-! ### Step 2: Gamma data augmentation and power-truncated-normal kernel -/

/-- Unnormalized power-truncated-normal ($\mathrm{PTN}$) kernel
$k_{\mathrm{PTN}}(x; p, a, b) = x^{p - 1} \exp(-a x^2 + b x)$ for $x > 0$ (and $0$ else). -/
def ptnKernel (p a b x : ℝ) : ℝ :=
  if 0 < x then x ^ (p - 1) * Real.exp (-a * x ^ 2 + b * x) else 0

/-- Definitional unfolding of `ptnKernel`. -/
theorem ptnKernel_def (p a b : ℝ) :
    ptnKernel p a b = fun x ↦
      if 0 < x then x ^ (p - 1) * Real.exp (-a * x ^ 2 + b * x) else 0 :=
  (rfl)

/-- Pointwise evaluation of `ptnKernel`. -/
@[simp, grind =]
theorem ptnKernel_apply (p a b x : ℝ) :
    ptnKernel p a b x =
      if 0 < x then x ^ (p - 1) * Real.exp (-a * x ^ 2 + b * x) else 0 :=
  (rfl)

/-- `ptnKernel p a b x` vanishes for `x ≤ 0`. -/
theorem ptnKernel_of_nonpos {p a b x : ℝ} (hx : x ≤ 0) : ptnKernel p a b x = 0 := by
  simp [not_lt.mpr hx]

/-- `ptnKernel p a b x` is strictly positive for `0 < x`. -/
theorem ptnKernel_pos (p a b : ℝ) {x : ℝ} (hx : 0 < x) : 0 < ptnKernel p a b x := by
  rw [ptnKernel_apply, ite_eq_left_iff.mpr fun hc ↦ (hc hx).elim]
  exact mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)

/-- `ptnKernel` is nonnegative everywhere. -/
theorem ptnKernel_nonneg (p a b x : ℝ) : 0 ≤ ptnKernel p a b x := by
  by_cases hx : 0 < x
  · exact (ptnKernel_pos p a b hx).le
  · simp [hx]

/-- Borel measurability of `ptnKernel p a b`. -/
@[fun_prop]
theorem measurable_ptnKernel (p a b : ℝ) : Measurable (ptnKernel p a b) := by
  have heq : ptnKernel p a b = (Ioi (0 : ℝ)).indicator
      (fun x ↦ x ^ (p - 1) * Real.exp (-a * x ^ 2 + b * x)) := by
    ext x; by_cases hx : 0 < x <;> simp [hx]
  rw [heq]
  exact ((measurable_id.pow_const _).mul
    (((measurable_id.pow_const 2).const_mul (-a)).add (measurable_id.const_mul b)).exp).indicator
    measurableSet_Ioi

/-- **Step 2 Gamma data augmentation (`w ~ Gamma[t * α, t * α^2]`, L1597–1604)**:
multiplying the repaired Step 1 factor by `gammaPDFReal ((t : ℝ) * α) ((t : ℝ) * α ^ 2) w`
equals `(Real.sqrt t / w)` times `ptnKernel pStar aStar bStar α * (hamuraCFactor t α) ^ 2`. -/
theorem stepTwo_gamma_augmentation_eq {t : ℕ} (ht : 1 ≤ t) {α w : ℝ} (hα : 0 < α)
    (hw : 0 < w) (c d_rate sumLogLam : ℝ) (ρ : ℕ → ℝ) :
    (α ^ (c + (t : ℝ) - 3 / 2) *
        Real.exp (-α * (d_rate - sumLogLam - ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - (t : ℝ))) *
        α ^ (-((t : ℝ) * α)) * hamuraCFactor t α) *
      gammaPDFReal ((t : ℝ) * α) ((t : ℝ) * α ^ 2) w =
      (Real.sqrt t / w) *
        (ptnKernel ((t : ℝ) + c) ((t : ℝ) * w)
          ((t : ℝ) * Real.log w + 2 * (t : ℝ) + sumLogLam +
            ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - d_rate) α *
          (hamuraCFactor t α) ^ 2) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hta_pos : 0 < (t : ℝ) * α := mul_pos ht_pos hα
  rw [gammaPDFReal, ite_eq_left_iff.mpr fun hc ↦ (hc hw.le).elim,
    ptnKernel_apply, ite_eq_left_iff.mpr fun hc ↦ (hc hα).elim,
    hamuraCFactor_apply, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨ht, hα⟩).elim]
  have hr_pow : ((t : ℝ) * α ^ 2) ^ ((t : ℝ) * α) =
      (t : ℝ) ^ ((t : ℝ) * α) * α ^ (2 * ((t : ℝ) * α)) := by
    rw [Real.mul_rpow ht_pos.le (sq_nonneg α), ← Real.rpow_natCast α 2,
      ← Real.rpow_mul hα.le]
    congr 2
  have hα_gam : α ^ (-((t : ℝ) * α)) * ((t : ℝ) * α ^ 2) ^ ((t : ℝ) * α) =
      ((t : ℝ) * α) ^ ((t : ℝ) * α) := by
    rw [hr_pow, Real.mul_rpow ht_pos.le hα.le]
    calc α ^ (-((t : ℝ) * α)) * ((t : ℝ) ^ ((t : ℝ) * α) * α ^ (2 * ((t : ℝ) * α)))
        = (t : ℝ) ^ ((t : ℝ) * α) *
            (α ^ (-((t : ℝ) * α)) * α ^ (2 * ((t : ℝ) * α))) := by ring
      _ = (t : ℝ) ^ ((t : ℝ) * α) * α ^ (-((t : ℝ) * α) + 2 * ((t : ℝ) * α)) := by
          rw [← Real.rpow_add hα]
      _ = (t : ℝ) ^ ((t : ℝ) * α) * α ^ ((t : ℝ) * α) := by
          congr 2; ring
  have hta_split : ((t : ℝ) * α) ^ ((t : ℝ) * α) =
      ((t : ℝ) * α) ^ ((t : ℝ) * α - 1 / 2) * (Real.sqrt t * α ^ (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.mul_rpow ht_pos.le hα.le, ← Real.rpow_add hta_pos]
    congr 1; ring
  have hw_pow : w ^ ((t : ℝ) * α - 1) = w⁻¹ * Real.exp ((t : ℝ) * Real.log w * α) := by
    rw [show (t : ℝ) * α - 1 = (-1 : ℝ) + (t : ℝ) * α by ring, Real.rpow_add hw,
      Real.rpow_neg_one, Real.rpow_def_of_pos hw]
    congr 1; congr 1; ring
  have hα_main : α ^ (c + (t : ℝ) - 3 / 2) * α ^ (1 / 2 : ℝ) = α ^ ((t : ℝ) + c - 1) := by
    rw [← Real.rpow_add hα]; congr 1; ring
  have hexp_main :
      Real.exp (-α * (d_rate - sumLogLam - ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - (t : ℝ))) *
          Real.exp ((t : ℝ) * α) * Real.exp ((t : ℝ) * Real.log w * α) *
          Real.exp (-(((t : ℝ) * α ^ 2) * w)) =
        Real.exp (-((t : ℝ) * w) * α ^ 2 +
          ((t : ℝ) * Real.log w + 2 * (t : ℝ) + sumLogLam +
            ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - d_rate) * α) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hG_ne : Real.Gamma ((t : ℝ) * α) ≠ 0 := (Real.Gamma_pos_of_pos hta_pos).ne'
  have hexp_ne : Real.exp ((t : ℝ) * α) ≠ 0 := (Real.exp_pos _).ne'
  calc (α ^ (c + (t : ℝ) - 3 / 2) *
          Real.exp (-α * (d_rate - sumLogLam - ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - (t : ℝ))) *
          α ^ (-((t : ℝ) * α)) *
          (((t : ℝ) * α) ^ ((t : ℝ) * α - 1 / 2) /
            (Real.Gamma ((t : ℝ) * α) * Real.exp ((t : ℝ) * α)))) *
        (((t : ℝ) * α ^ 2) ^ ((t : ℝ) * α) / Real.Gamma ((t : ℝ) * α) *
          w ^ ((t : ℝ) * α - 1) * Real.exp (-(((t : ℝ) * α ^ 2) * w)))
      = ((α ^ (c + (t : ℝ) - 3 / 2) *
            ((α ^ (-((t : ℝ) * α)) * ((t : ℝ) * α ^ 2) ^ ((t : ℝ) * α)) /
              Real.Gamma ((t : ℝ) * α))) *
          ((Real.exp (-α * (d_rate - sumLogLam - ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) -
              (t : ℝ))) *
            w ^ ((t : ℝ) * α - 1) * Real.exp (-(((t : ℝ) * α ^ 2) * w))) *
          (((t : ℝ) * α) ^ ((t : ℝ) * α - 1 / 2) /
            (Real.Gamma ((t : ℝ) * α) * Real.exp ((t : ℝ) * α))))) := by ring
    _ = ((Real.sqrt t / w) *
          ((α ^ (c + (t : ℝ) - 3 / 2) * α ^ (1 / 2 : ℝ)) *
            (Real.exp (-α * (d_rate - sumLogLam - ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) -
                (t : ℝ))) *
              Real.exp ((t : ℝ) * α) * Real.exp ((t : ℝ) * Real.log w * α) *
              Real.exp (-(((t : ℝ) * α ^ 2) * w))) *
            (((t : ℝ) * α) ^ ((t : ℝ) * α - 1 / 2) /
              (Real.Gamma ((t : ℝ) * α) * Real.exp ((t : ℝ) * α))) ^ 2)) := by
        rw [hα_gam, hta_split, hw_pow]
        field_simp
    _ = (Real.sqrt t / w) *
          (α ^ ((t : ℝ) + c - 1) *
            Real.exp (-((t : ℝ) * w) * α ^ 2 +
              ((t : ℝ) * Real.log w + 2 * (t : ℝ) + sumLogLam +
                ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - d_rate) * α) *
            (((t : ℝ) * α) ^ ((t : ℝ) * α - 1 / 2) /
              (Real.Gamma ((t : ℝ) * α) * Real.exp ((t : ℝ) * α))) ^ 2) := by
        rw [hα_main, hexp_main]

/-- Combined Step 1 + Step 2 joint density factorization in terms of `ptnKernel` and
`hamuraCFactor ^ 2`. -/
theorem stepOne_stepTwo_joint_eq {t : ℕ} (ht : 1 ≤ t) {α w : ℝ} (hα : 0 < α) (hw : 0 < w)
    (c d_rate sumLogLam : ℝ) (ρ : ℕ → ℝ)
    (hρ : ∀ k ∈ Finset.Icc 2 t, ρ k ∈ Set.Ioo (0 : ℝ) 1) :
    alphaTargetKernel c d_rate sumLogLam t α *
        (∏ k ∈ Finset.Icc 2 t,
          betaPDFReal (α + ((k : ℝ) - 1) / t) (((t : ℝ) - (k : ℝ) + 1) / t) (ρ k)) *
        gammaPDFReal ((t : ℝ) * α) ((t : ℝ) * α ^ 2) w =
      (stepOneBetaAugConst t ρ * (Real.sqrt t / w)) *
        (ptnKernel ((t : ℝ) + c) ((t : ℝ) * w)
          ((t : ℝ) * Real.log w + 2 * (t : ℝ) + sumLogLam +
            ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - d_rate) α *
          (hamuraCFactor t α) ^ 2) := by
  rw [stepOne_beta_augmentation_eq ht hα c d_rate sumLogLam ρ hρ, mul_assoc,
    stepTwo_gamma_augmentation_eq ht hα hw c d_rate sumLogLam ρ, mul_assoc]

private lemma integral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ w : ℝ, gammaPDFReal a r w = 1 := by
  have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have h1 : (∫ w : ℝ, (1 : ℝ) ∂gammaMeasure a r) = 1 := by simp
  rw [integral_gammaMeasure_eq ha hr] at h1
  simpa only [smul_eq_mul, mul_one] using h1

/-- Marginalizing out the auxiliary Gamma variable $w > 0$ from the Step 2 expression recovers
the repaired Step 1 factor. -/
theorem integral_stepTwo_marginal_eq_stepOne {t : ℕ} (ht : 1 ≤ t) {α : ℝ} (hα : 0 < α)
    (c d_rate sumLogLam : ℝ) (ρ : ℕ → ℝ) :
    (∫ w : ℝ,
        if 0 < w then
          (Real.sqrt t / w) *
            (ptnKernel ((t : ℝ) + c) ((t : ℝ) * w)
              ((t : ℝ) * Real.log w + 2 * (t : ℝ) + sumLogLam +
                ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - d_rate) α *
              (hamuraCFactor t α) ^ 2)
        else 0) =
      α ^ (c + (t : ℝ) - 3 / 2) *
        Real.exp (-α * (d_rate - sumLogLam - ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - (t : ℝ))) *
        α ^ (-((t : ℝ) * α)) * hamuraCFactor t α := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hta_pos : 0 < (t : ℝ) * α := mul_pos ht_pos hα
  have hta2_pos : 0 < (t : ℝ) * α ^ 2 := mul_pos ht_pos (sq_pos_of_pos hα)
  have hae : (fun w : ℝ ↦
      if 0 < w then
        (Real.sqrt t / w) *
          (ptnKernel ((t : ℝ) + c) ((t : ℝ) * w)
            ((t : ℝ) * Real.log w + 2 * (t : ℝ) + sumLogLam +
              ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - d_rate) α *
            (hamuraCFactor t α) ^ 2)
      else 0) =ᵐ[volume]
      fun w : ℝ ↦
        (α ^ (c + (t : ℝ) - 3 / 2) *
            Real.exp (-α * (d_rate - sumLogLam - ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) -
              (t : ℝ))) *
            α ^ (-((t : ℝ) * α)) * hamuraCFactor t α) *
          gammaPDFReal ((t : ℝ) * α) ((t : ℝ) * α ^ 2) w := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with w hw0
    rcases lt_or_gt_of_ne hw0 with hw_neg | hw_pos
    · rw [ite_eq_right_iff.mpr fun hw' ↦ (hw_neg.trans hw').false.elim,
        gammaPDFReal, ite_eq_right_iff.mpr fun hw' ↦ (hw_neg.not_ge hw').elim, mul_zero]
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hw_pos).elim,
        stepTwo_gamma_augmentation_eq ht hα hw_pos c d_rate sumLogLam ρ]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_gammaPDFReal_eq_one hta_pos hta2_pos, mul_one]

/-! ### Step 3: PTN integrability, independent PTN-MH kernel, invariance, and limit -/

/-- The unnormalized $\mathrm{PTN}$ kernel `ptnKernel p a b` is Lebesgue integrable on
$\mathbb{R}$ whenever `0 < p` and `0 < a`. -/
theorem integrable_ptnKernel {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b : ℝ) :
    Integrable (ptnKernel p a b) volume := by
  have hneg : IntegrableOn (ptnKernel p a b) (Iic (0 : ℝ)) := by
    refine integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    exact (ptnKernel_of_nonpos hx).symm
  have hgauss : IntegrableOn (fun x : ℝ ↦ x ^ (p - 1) * Real.exp (-(a / 2) * x ^ 2))
      (Ioi (0 : ℝ)) := by
    simpa only [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_sq (half_pos ha) (by linarith)
  have hpos : IntegrableOn (ptnKernel p a b) (Ioi (0 : ℝ)) := by
    refine Integrable.mono' (hgauss.const_mul (Real.exp (b ^ 2 / (2 * a))))
      (measurable_ptnKernel p a b).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [ptnKernel_apply, ite_eq_left_iff.mpr fun hc ↦ (hc hx0).elim,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le)]
    have hsq : -a * x ^ 2 + b * x ≤ -(a / 2) * x ^ 2 + b ^ 2 / (2 * a) := by
      have hdiff : -(a / 2) * x ^ 2 + b ^ 2 / (2 * a) - (-a * x ^ 2 + b * x) =
          (a / 2) * (x - b / a) ^ 2 := by
        field_simp; ring
      have hnonneg : 0 ≤ (a / 2) * (x - b / a) ^ 2 :=
        mul_nonneg (half_pos ha).le (sq_nonneg _)
      linarith
    calc x ^ (p - 1) * Real.exp (-a * x ^ 2 + b * x)
        ≤ x ^ (p - 1) * Real.exp (-(a / 2) * x ^ 2 + b ^ 2 / (2 * a)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (Real.rpow_nonneg hx0.le _)
      _ = Real.exp (b ^ 2 / (2 * a)) * (x ^ (p - 1) * Real.exp (-(a / 2) * x ^ 2)) := by
          rw [Real.exp_add]; ring
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hneg, hpos⟩

private lemma ptnKernel_pos_lower_bound {p a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ c₀ > 0, ∀ x ∈ Icc (1 : ℝ) 2, c₀ ≤ ptnKernel p a b x := by
  let c₀ : ℝ := min 1 ((2 : ℝ) ^ (p - 1)) * Real.exp (-4 * a - 2 * |b|)
  refine ⟨c₀, mul_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _))
    (Real.exp_pos _), fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := hx.1
  have hx2 : x ≤ 2 := hx.2
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  rw [ptnKernel_apply, ite_eq_left_iff.mpr fun hc ↦ (hc hx_pos).elim]
  have hpow : min 1 ((2 : ℝ) ^ (p - 1)) ≤ x ^ (p - 1) := by
    rcases le_or_gt 0 (p - 1) with hp1 | hp1
    · exact (min_le_left _ _).trans (Real.one_le_rpow hx1 hp1)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hx_pos hx2 hp1.le)
  have hexp_arg : -4 * a - 2 * |b| ≤ -a * x ^ 2 + b * x := by
    have hxsq : x ^ 2 ≤ 4 := by nlinarith
    have hbx : -|b| * 2 ≤ b * x := by
      have h1 : -( |b| * x ) ≤ b * x := by
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le b) hx_pos.le
      have h2 : |b| * x ≤ |b| * 2 := mul_le_mul_of_nonneg_left hx2 (abs_nonneg b)
      linarith
    nlinarith
  exact mul_le_mul hpow (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le
    (Real.rpow_nonneg hx_pos.le _)

/-- The Lebesgue integral of `ENNReal.ofReal (ptnKernel p a b x)` is strictly positive for
`0 < p` and `0 < a`. -/
theorem lintegral_ptnKernel_pos {p a : ℝ} (_hp : 0 < p) (ha : 0 < a) (b : ℝ) :
    0 < ∫⁻ x, ENNReal.ofReal (ptnKernel p a b x) := by
  obtain ⟨c₀, hc₀, hle⟩ := ptnKernel_pos_lower_bound (p := p) ha b
  have hmono : ∫⁻ _x in Icc (1 : ℝ) 2, ENNReal.ofReal c₀ ≤
      ∫⁻ x in Icc (1 : ℝ) 2, ENNReal.ofReal (ptnKernel p a b x) :=
    setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal (hle x hx)
  have hlow : 0 < ∫⁻ _x in Icc (1 : ℝ) 2, ENNReal.ofReal c₀ := by
    rw [setLIntegral_const, Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one,
      mul_one]
    exact ENNReal.ofReal_pos.mpr hc₀
  exact hlow.trans_le (hmono.trans (setLIntegral_le_lintegral _ _))

/-- The Lebesgue integral of `ENNReal.ofReal (ptnKernel p a b x)` is finite for `0 < p` and
`0 < a`. -/
theorem lintegral_ptnKernel_lt_top {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b : ℝ) :
    ∫⁻ x, ENNReal.ofReal (ptnKernel p a b x) < ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ptnKernel hp ha b)
    (ae_of_all _ (ptnKernel_nonneg p a b))]
  exact ENNReal.ofReal_lt_top

/-- Strict positivity of the real integral
$\int_{\mathbb{R}} k_{\mathrm{PTN}}(x; p, a, b)\,\mathrm{d}x$. -/
theorem integral_ptnKernel_pos {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b : ℝ) :
    0 < ∫ x, ptnKernel p a b x := by
  have hpos := lintegral_ptnKernel_pos hp ha b
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ptnKernel hp ha b)
    (ae_of_all _ (ptnKernel_nonneg p a b)), ENNReal.ofReal_pos] at hpos
  exact hpos

/-- Normalized power-truncated-normal ($\mathrm{PTN}$) probability measure on $\mathbb{R}$. -/
def ptnMeasure (p a b : ℝ) : Measure ℝ :=
  normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (ptnKernel p a b x))

/-- Definitional unfolding of `ptnMeasure`. -/
theorem ptnMeasure_def (p a b : ℝ) :
    ptnMeasure p a b =
      normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (ptnKernel p a b x)) :=
  (rfl)

/-- For `0 < p` and `0 < a`, `ptnMeasure p a b` is a probability measure. -/
theorem isProbabilityMeasure_ptnMeasure {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b : ℝ) :
    IsProbabilityMeasure (ptnMeasure p a b) :=
  isProbabilityMeasure_normalizedDensityMeasure (lintegral_ptnKernel_pos hp ha b)
    (lintegral_ptnKernel_lt_top hp ha b).ne

/-- Integrability of the Step 3 target density `ptnKernel p a b α * (hamuraCFactor t α) ^ 2`. -/
theorem integrable_ptnKernel_mul_hamuraCFactor_sq {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b : ℝ)
    (t : ℕ) :
    Integrable (fun α ↦ ptnKernel p a b α * (hamuraCFactor t α) ^ 2) volume := by
  obtain ⟨B, hB, hle⟩ := exists_pos_hamuraCFactor_le
  have hmeas : Measurable (fun α ↦ ptnKernel p a b α * (hamuraCFactor t α) ^ 2) :=
    (measurable_ptnKernel p a b).mul ((measurable_hamuraCFactor t).pow_const 2)
  refine Integrable.mono' ((integrable_ptnKernel hp ha b).const_mul (B ^ 2))
    hmeas.aestronglyMeasurable
    (ae_of_all _ fun α ↦ ?_)
  have hnn : 0 ≤ ptnKernel p a b α * (hamuraCFactor t α) ^ 2 :=
    mul_nonneg (ptnKernel_nonneg p a b α) (sq_nonneg _)
  have hC2 : (hamuraCFactor t α) ^ 2 ≤ B ^ 2 := by
    nlinarith [hamuraCFactor_nonneg t α, hle t α, hB]
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc ptnKernel p a b α * (hamuraCFactor t α) ^ 2
      ≤ ptnKernel p a b α * B ^ 2 := mul_le_mul_of_nonneg_left hC2 (ptnKernel_nonneg p a b α)
    _ = B ^ 2 * ptnKernel p a b α := mul_comm _ _

/-- Strict positivity of the total mass of the Step 3 target density for `0 < p`, `0 < a`, and
`1 ≤ t`. -/
theorem lintegral_ptnKernel_mul_hamuraCFactor_sq_pos {p a : ℝ} (_hp : 0 < p) (ha : 0 < a) (b : ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    0 < ∫⁻ α, ENNReal.ofReal (ptnKernel p a b α * (hamuraCFactor t α) ^ 2) := by
  obtain ⟨c₀, hc₀, hle⟩ := ptnKernel_pos_lower_bound (p := p) ha b
  let cC : ℝ := Real.exp (-2) / Real.sqrt (2 * Real.pi)
  have hcC_pos : 0 < cC := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hC_low : ∀ α ∈ Icc (1 : ℝ) 2, cC ≤ hamuraCFactor t α := fun α hα ↦ by
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have hα_pos : 0 < α := zero_lt_one.trans_le hα.1
    have hz_ge : 1 ≤ (t : ℝ) * α := one_le_mul_of_one_le_of_one_le (by exact_mod_cast ht) hα.1
    have hz_pos : 0 < (t : ℝ) * α := zero_lt_one.trans_le hz_ge
    have hst := (exp_neg_two_div_le_stirlingRatio_le hz_pos).1
    have hdiv : -2 ≤ -(2 / ((t : ℝ) * α)) := by
      have : 2 / ((t : ℝ) * α) ≤ 2 := by rw [div_le_iff₀ hz_pos]; linarith
      linarith
    rw [hamuraCFactor_eq_stirlingRatio_div_sqrt ht hα_pos]
    exact div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr hdiv).trans hst)
      (Real.sqrt_nonneg _)
  have hmono : ∫⁻ _α in Icc (1 : ℝ) 2, ENNReal.ofReal (c₀ * cC ^ 2) ≤
      ∫⁻ α in Icc (1 : ℝ) 2, ENNReal.ofReal (ptnKernel p a b α * (hamuraCFactor t α) ^ 2) := by
    refine setLIntegral_mono' measurableSet_Icc fun α hα ↦ ENNReal.ofReal_le_ofReal ?_
    have hC2 : cC ^ 2 ≤ (hamuraCFactor t α) ^ 2 := by
      nlinarith [hC_low α hα, hcC_pos]
    exact mul_le_mul (hle α hα) hC2 (sq_nonneg _) (ptnKernel_nonneg p a b α)
  have hlow : 0 < ∫⁻ _α in Icc (1 : ℝ) 2, ENNReal.ofReal (c₀ * cC ^ 2) := by
    rw [setLIntegral_const, Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one,
      mul_one]
    exact ENNReal.ofReal_pos.mpr (mul_pos hc₀ (sq_pos_of_pos hcC_pos))
  exact hlow.trans_le (hmono.trans (setLIntegral_le_lintegral _ _))

/-- Finiteness of the total mass of the Step 3 target density for `0 < p` and `0 < a`. -/
theorem lintegral_ptnKernel_mul_hamuraCFactor_sq_lt_top {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    (b : ℝ) (t : ℕ) :
    ∫⁻ α, ENNReal.ofReal (ptnKernel p a b α * (hamuraCFactor t α) ^ 2) < ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ptnKernel_mul_hamuraCFactor_sq hp ha b t)
    (ae_of_all _ fun α ↦ mul_nonneg (ptnKernel_nonneg p a b α) (sq_nonneg _))]
  exact ENNReal.ofReal_lt_top

/-- Normalizing `ptnKernel p a b α * (hamuraCFactor t α) ^ 2` against Lebesgue measure yields a
probability measure for `0 < p`, `0 < a`, and `1 ≤ t`. -/
theorem isProbabilityMeasure_normalizedDensityMeasure_ptnTarget {p a : ℝ} (hp : 0 < p)
    (ha : 0 < a) (b : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    IsProbabilityMeasure
      (normalizedDensityMeasure volume
        (fun α ↦ ENNReal.ofReal (ptnKernel p a b α * (hamuraCFactor t α) ^ 2))) :=
  isProbabilityMeasure_normalizedDensityMeasure
    (lintegral_ptnKernel_mul_hamuraCFactor_sq_pos hp ha b ht)
    (lintegral_ptnKernel_mul_hamuraCFactor_sq_lt_top hp ha b t).ne

/-- Normalizing the Step 1 + Step 2 joint density with respect to $\alpha$ coincides with the
normalized Step 3 target `ptnKernel pStar aStar bStar α * (hamuraCFactor t α) ^ 2`. -/
theorem normalizedDensityMeasure_stepTwo_eq_ptnTarget {t : ℕ} (ht : 1 ≤ t) {w : ℝ} (hw : 0 < w)
    (c d_rate sumLogLam : ℝ) (ρ : ℕ → ℝ)
    (hρ : ∀ k ∈ Finset.Icc 2 t, ρ k ∈ Set.Ioo (0 : ℝ) 1) :
    normalizedDensityMeasure volume
        (fun α ↦ ENNReal.ofReal
          (alphaTargetKernel c d_rate sumLogLam t α *
            (∏ k ∈ Finset.Icc 2 t,
              betaPDFReal (α + ((k : ℝ) - 1) / t) (((t : ℝ) - (k : ℝ) + 1) / t) (ρ k)) *
            gammaPDFReal ((t : ℝ) * α) ((t : ℝ) * α ^ 2) w)) =
      normalizedDensityMeasure volume
        (fun α ↦ ENNReal.ofReal
          (ptnKernel ((t : ℝ) + c) ((t : ℝ) * w)
            ((t : ℝ) * Real.log w + 2 * (t : ℝ) + sumLogLam +
              ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - d_rate) α *
            (hamuraCFactor t α) ^ 2)) := by
  let pStar : ℝ := (t : ℝ) + c
  let aStar : ℝ := (t : ℝ) * w
  let bStar : ℝ := (t : ℝ) * Real.log w + 2 * (t : ℝ) + sumLogLam +
    ∑ k ∈ Finset.Icc 2 t, Real.log (ρ k) - d_rate
  let K : ℝ := stepOneBetaAugConst t ρ * (Real.sqrt t / w)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hK_pos : 0 < K :=
    mul_pos (stepOneBetaAugConst_pos ht hρ) (div_pos (Real.sqrt_pos.mpr ht_pos) hw)
  let q : ℝ → ℝ≥0∞ := fun α ↦
    ENNReal.ofReal (ptnKernel pStar aStar bStar α * (hamuraCFactor t α) ^ 2)
  have hq_meas : Measurable q :=
    ENNReal.measurable_ofReal.comp
      ((measurable_ptnKernel pStar aStar bStar).mul ((measurable_hamuraCFactor t).pow_const 2))
  have heq : (fun α ↦ ENNReal.ofReal
        (alphaTargetKernel c d_rate sumLogLam t α *
          (∏ k ∈ Finset.Icc 2 t,
            betaPDFReal (α + ((k : ℝ) - 1) / t) (((t : ℝ) - (k : ℝ) + 1) / t) (ρ k)) *
          gammaPDFReal ((t : ℝ) * α) ((t : ℝ) * α ^ 2) w)) =
      fun α ↦ ENNReal.ofReal K * q α := by
    ext α
    by_cases hα : 0 < α
    · rw [stepOne_stepTwo_joint_eq ht hα hw c d_rate sumLogLam ρ hρ, ENNReal.ofReal_mul hK_pos.le]
    · have hq0 : q α = 0 := by simp [q, ptnKernel_apply, hα]
      simp [alphaTargetKernel_apply, hα, hq0]
  have hsmul : (fun α ↦ ENNReal.ofReal K * q α) = ENNReal.ofReal K • q := rfl
  rw [heq, normalizedDensityMeasure_def, normalizedDensityMeasure_def,
    lintegral_const_mul _ hq_meas, hsmul, withDensity_smul (ENNReal.ofReal K) hq_meas,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hK_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
    smul_smul, mul_comm ((ENNReal.ofReal K)⁻¹), mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hK_pos).ne' ENNReal.ofReal_ne_top, mul_one]

/-- Independent $\mathrm{PTN}[p, a, b]$ proposal transition density on $\mathbb{R}$. -/
def ptnProposalDensity (p a b : ℝ) (_ α' : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ptnKernel p a b α' / ∫ y, ptnKernel p a b y)

/-- Definitional unfolding of `ptnProposalDensity`. -/
theorem ptnProposalDensity_def (p a b α α' : ℝ) :
    ptnProposalDensity p a b α α' =
      ENNReal.ofReal (ptnKernel p a b α' / ∫ y, ptnKernel p a b y) :=
  (rfl)

/-- Joint measurability of `ptnProposalDensity p a b`. -/
@[fun_prop]
theorem measurable_uncurry_ptnProposalDensity (p a b : ℝ) :
    Measurable (Function.uncurry (ptnProposalDensity p a b)) :=
  ENNReal.measurable_ofReal.comp
    (((measurable_ptnKernel p a b).comp measurable_snd).div_const _)

/-- Normalization of `ptnProposalDensity p a b α` against Lebesgue measure for `0 < p` and
`0 < a`. -/
theorem lintegral_ptnProposalDensity {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b α : ℝ) :
    ∫⁻ α', ptnProposalDensity p a b α α' = 1 := by
  let Z : ℝ := ∫ y, ptnKernel p a b y
  have hZ_pos : 0 < Z := integral_ptnKernel_pos hp ha b
  have hZ_lint : ∫⁻ α', ENNReal.ofReal (ptnKernel p a b α') = ENNReal.ofReal Z :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_ptnKernel hp ha b)
      (ae_of_all _ (ptnKernel_nonneg p a b))).symm
  have heq : (fun α' ↦ ptnProposalDensity p a b α α') =
      fun α' ↦ ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (ptnKernel p a b α') := by
    ext α'
    rw [ptnProposalDensity_def, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
  have hm : Measurable (fun α' ↦ ENNReal.ofReal (ptnKernel p a b α')) := by fun_prop
  rw [heq, lintegral_const_mul _ hm, hZ_lint, ENNReal.ofReal_inv_of_pos hZ_pos,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ_pos).ne' ENNReal.ofReal_ne_top]

/-- The proposal kernel induced by `ptnProposalDensity p a b` equals `ptnMeasure p a b` at every
state $\alpha$. -/
theorem proposalDensityKernel_ptnProposalDensity_apply {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    (b α : ℝ) :
    proposalDensityKernel volume (ptnProposalDensity p a b) α = ptnMeasure p a b := by
  let Z : ℝ := ∫ y, ptnKernel p a b y
  have hZ_pos : 0 < Z := integral_ptnKernel_pos hp ha b
  have hZ_lint : ∫⁻ y, ENNReal.ofReal (ptnKernel p a b y) = ENNReal.ofReal Z :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_ptnKernel hp ha b)
      (ae_of_all _ (ptnKernel_nonneg p a b))).symm
  have hm : Measurable (fun α' ↦ ENNReal.ofReal (ptnKernel p a b α')) := by fun_prop
  rw [proposalDensityKernel_apply volume (measurable_uncurry_ptnProposalDensity p a b) α,
    ptnMeasure_def, normalizedDensityMeasure_def, hZ_lint, ← ENNReal.ofReal_inv_of_pos hZ_pos,
    ← withDensity_smul _ hm]
  refine withDensity_congr_ae (ae_of_all _ fun α' ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ptnProposalDensity_def, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]

/-- Independent $\mathrm{PTN}$ Metropolis--Hastings transition kernel for Step 3. -/
def ptnMhKernel (p a b : ℝ) (t : ℕ) : Kernel ℝ ℝ :=
  mhKernel volume (fun α ↦ ENNReal.ofReal (ptnKernel p a b α * (hamuraCFactor t α) ^ 2))
    (ptnProposalDensity p a b)

/-- Definitional unfolding of `ptnMhKernel`. -/
theorem ptnMhKernel_def (p a b : ℝ) (t : ℕ) :
    ptnMhKernel p a b t =
      mhKernel volume (fun α ↦ ENNReal.ofReal (ptnKernel p a b α * (hamuraCFactor t α) ^ 2))
        (ptnProposalDensity p a b) :=
  (rfl)

/-- Simplification of the independent $\mathrm{PTN}$--MH acceptance probability to
$\min\{1, C(\alpha')^2 / C(\alpha)^2\}$ for `0 < α, α'`. -/
theorem mhAcceptProb_ptn {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b : ℝ) {t : ℕ} (ht : 1 ≤ t)
    {α α' : ℝ} (hα : 0 < α) (hα' : 0 < α') :
    mhAcceptProb (fun x ↦ ENNReal.ofReal (ptnKernel p a b x * (hamuraCFactor t x) ^ 2))
        (ptnProposalDensity p a b) α α' =
      ENNReal.ofReal (min 1 ((hamuraCFactor t α') ^ 2 / (hamuraCFactor t α) ^ 2)) := by
  let Z : ℝ := ∫ y, ptnKernel p a b y
  have hZ_pos : 0 < Z := integral_ptnKernel_pos hp ha b
  have hpi_pos : 0 < ptnKernel p a b α * (hamuraCFactor t α) ^ 2 :=
    mul_pos (ptnKernel_pos p a b hα) (sq_pos_of_pos (hamuraCFactor_pos ht hα))
  have hpi'_pos : 0 < ptnKernel p a b α' * (hamuraCFactor t α') ^ 2 :=
    mul_pos (ptnKernel_pos p a b hα') (sq_pos_of_pos (hamuraCFactor_pos ht hα'))
  have hq_pos : 0 < ptnKernel p a b α' / Z := div_pos (ptnKernel_pos p a b hα') hZ_pos
  have hq'_pos : 0 < ptnKernel p a b α / Z := div_pos (ptnKernel_pos p a b hα) hZ_pos
  have hden_pos :
      0 < (ptnKernel p a b α * (hamuraCFactor t α) ^ 2) * (ptnKernel p a b α' / Z) :=
    mul_pos hpi_pos hq_pos
  have hnum_pos :
      0 < (ptnKernel p a b α' * (hamuraCFactor t α') ^ 2) * (ptnKernel p a b α / Z) :=
    mul_pos hpi'_pos hq'_pos
  have hden_ne :
      ENNReal.ofReal (ptnKernel p a b α * (hamuraCFactor t α) ^ 2) *
          ptnProposalDensity p a b α α' ≠ 0 := by
    rw [ptnProposalDensity_def, ← ENNReal.ofReal_mul hpi_pos.le]
    exact (ENNReal.ofReal_pos.mpr hden_pos).ne'
  rw [mhAcceptProb_of_mul_ne_zero hden_ne, ptnProposalDensity_def, ptnProposalDensity_def,
    ← ENNReal.ofReal_mul hpi'_pos.le, ← ENNReal.ofReal_mul hpi_pos.le,
    ← ENNReal.ofReal_div_of_pos hden_pos, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
  congr 2
  have hZ_ne : (∫ y, ptnKernel p a b y) ≠ 0 := hZ_pos.ne'
  have hk : ptnKernel p a b α ≠ 0 := (ptnKernel_pos p a b hα).ne'
  have hk' : ptnKernel p a b α' ≠ 0 := (ptnKernel_pos p a b hα').ne'
  have hC : hamuraCFactor t α ≠ 0 := (hamuraCFactor_pos ht hα).ne'
  dsimp only [Z]
  field_simp [hZ_ne]

/-- Real-valued form of the independent $\mathrm{PTN}$--MH acceptance probability:
$\min\{1, C(\alpha')^2 / C(\alpha)^2\}$. -/
theorem toReal_mhAcceptProb_ptn {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b : ℝ) {t : ℕ}
    (ht : 1 ≤ t) {α α' : ℝ} (hα : 0 < α) (hα' : 0 < α') :
    (mhAcceptProb (fun x ↦ ENNReal.ofReal (ptnKernel p a b x * (hamuraCFactor t x) ^ 2))
        (ptnProposalDensity p a b) α α').toReal =
      min 1 ((hamuraCFactor t α') ^ 2 / (hamuraCFactor t α) ^ 2) := by
  rw [mhAcceptProb_ptn hp ha b ht hα hα', ENNReal.toReal_ofReal]
  exact le_min zero_le_one (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- `ptnMhKernel p a b t` is a Markov kernel on $\mathbb{R}$ whenever `0 < p` and `0 < a`. -/
theorem isMarkovKernel_ptnMhKernel {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b : ℝ) (t : ℕ) :
    IsMarkovKernel (ptnMhKernel p a b t) := by
  rw [ptnMhKernel_def]
  have hpi : Measurable (fun α ↦ ENNReal.ofReal (ptnKernel p a b α * (hamuraCFactor t α) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_ptnKernel p a b).mul ((measurable_hamuraCFactor t).pow_const 2))
  exact isMarkovKernel_mhKernel volume hpi (measurable_uncurry_ptnProposalDensity p a b)
    (lintegral_ptnProposalDensity hp ha b)

/-- `ptnMhKernel p a b t` satisfies detailed balance with respect to the normalized Step 3
target measure. -/
theorem isReversible_ptnMhKernel (p a b : ℝ) (t : ℕ) :
    (ptnMhKernel p a b t).IsReversible
      (normalizedDensityMeasure volume
        (fun α ↦ ENNReal.ofReal (ptnKernel p a b α * (hamuraCFactor t α) ^ 2))) := by
  rw [ptnMhKernel_def]
  have hpi : Measurable (fun α ↦ ENNReal.ofReal (ptnKernel p a b α * (hamuraCFactor t α) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_ptnKernel p a b).mul ((measurable_hamuraCFactor t).pow_const 2))
  exact isReversible_mhKernel_normalizedDensityMeasure volume hpi
    (measurable_uncurry_ptnProposalDensity p a b) (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity (`Invariant`) of the normalized Step 3 target measure under
`ptnMhKernel p a b t`. -/
theorem invariant_ptnMhKernel {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b : ℝ) (t : ℕ) :
    (ptnMhKernel p a b t).Invariant
      (normalizedDensityMeasure volume
        (fun α ↦ ENNReal.ofReal (ptnKernel p a b α * (hamuraCFactor t α) ^ 2))) := by
  rw [ptnMhKernel_def]
  have hpi : Measurable (fun α ↦ ENNReal.ofReal (ptnKernel p a b α * (hamuraCFactor t α) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_ptnKernel p a b).mul ((measurable_hamuraCFactor t).pow_const 2))
  exact invariant_mhKernel_normalizedDensityMeasure volume hpi
    (measurable_uncurry_ptnProposalDensity p a b) (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun _ _ ↦ ENNReal.ofReal_ne_top) (lintegral_ptnProposalDensity hp ha b)

/-- Stirling acceptance limit: as $\alpha, \alpha' \to \infty$, the $\mathrm{PTN}$--MH
acceptance probability $\min\{1, C(\alpha')^2 / C(\alpha)^2\}$ converges to $1$. -/
theorem tendsto_ptnAcceptProb_atTop {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun q : ℝ × ℝ ↦ min 1 ((hamuraCFactor t q.2) ^ 2 / (hamuraCFactor t q.1) ^ 2))
      (atTop ×ˢ atTop) (𝓝 1) := by
  let L : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hL_ne : L ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 : Tendsto (fun q : ℝ × ℝ ↦ (hamuraCFactor t q.1) ^ 2) (atTop ×ˢ atTop) (𝓝 (L ^ 2)) :=
    ((tendsto_hamuraCFactor_atTop ht).comp tendsto_fst).pow 2
  have h2 : Tendsto (fun q : ℝ × ℝ ↦ (hamuraCFactor t q.2) ^ 2) (atTop ×ˢ atTop) (𝓝 (L ^ 2)) :=
    ((tendsto_hamuraCFactor_atTop ht).comp tendsto_snd).pow 2
  have hrat : Tendsto (fun q : ℝ × ℝ ↦ (hamuraCFactor t q.2) ^ 2 / (hamuraCFactor t q.1) ^ 2)
      (atTop ×ˢ atTop) (𝓝 1) := by
    have hdiv := h2.div h1 (pow_ne_zero 2 hL_ne)
    rwa [div_self (pow_ne_zero 2 hL_ne)] at hdiv
  simpa only [min_self] using (tendsto_const_nhds (x := (1 : ℝ))).min hrat

/-- Stirling acceptance limit in $\mathbb{R}_{\ge 0}^\infty$ directly for `mhAcceptProb` of the
independent $\mathrm{PTN}$--MH kernel as $\alpha, \alpha' \to \infty$. -/
theorem tendsto_mhAcceptProb_ptn_atTop {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b : ℝ) {t : ℕ}
    (ht : 1 ≤ t) :
    Tendsto (fun q : ℝ × ℝ ↦
        mhAcceptProb (fun x ↦ ENNReal.ofReal (ptnKernel p a b x * (hamuraCFactor t x) ^ 2))
          (ptnProposalDensity p a b) q.1 q.2)
      (atTop ×ˢ atTop) (𝓝 1) := by
  have henn : Tendsto (fun q : ℝ × ℝ ↦
      ENNReal.ofReal (min 1 ((hamuraCFactor t q.2) ^ 2 / (hamuraCFactor t q.1) ^ 2)))
      (atTop ×ˢ atTop) (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal (tendsto_ptnAcceptProb_atTop ht)
  refine henn.congr' ?_
  have hgt1 : ∀ᶠ q : ℝ × ℝ in atTop ×ˢ atTop, 0 < q.1 :=
    (tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ)))
  have hgt2 : ∀ᶠ q : ℝ × ℝ in atTop ×ˢ atTop, 0 < q.2 :=
    (tendsto_snd.eventually (eventually_gt_atTop (0 : ℝ)))
  filter_upwards [hgt1, hgt2] with q hq1 hq2
  exact (mhAcceptProb_ptn hp ha b ht hq1 hq2).symm

end Papers.arxiv_2501_13879
