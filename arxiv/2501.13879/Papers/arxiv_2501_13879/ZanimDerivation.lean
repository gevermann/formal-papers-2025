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

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2501_13879.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivation and Mixture Representations of $\mathrm{ZANIM}$

This module formalizes the Poisson-Gamma data-augmentation derivation of the
zero-and-$N$-inflated multinomial ($\mathrm{ZANIM}$) distribution, its $2^d$-component finite
mixture law and closed-form probability mass function, its latent-Bernoulli hierarchical
representation, and two boundary counterexample witnesses from `arXiv:2501.13879v2`, verified
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13879.simplexOfRates` and
  `Papers.arxiv_2501_13879.multinomialAugmentedDensity` — normalized simplex parameter
  $\theta_j = \lambda_j / \sum_k \lambda_k$, joint $(\mathbf{Y}, \phi)$ density, Gamma-trick
  factorization, and $\phi$-marginalization.
* `Papers.arxiv_2501_13879.zanimAugmentedDensity` and
  `Papers.arxiv_2501_13879.integral_zanimAugmentedDensity_eq_zanimMeasure` — zero-inflated
  augmented joint density and marginalization to `zanimMeasure` on $\bm{\Omega}_{d,N}$.
* `Papers.arxiv_2501_13879.reducedSimplexOrSelf`,
  `Papers.arxiv_2501_13879.zanimMeasure_eq_finiteMixture`, and
  `Papers.arxiv_2501_13879.zanimMeasure_real_singleton` — $2^d$-component finite mixture law
  and closed-form PMF on $\mathbb{N}^d$ and $\bm{\Omega}_{d,N}$, plus support concentration on
  $\bm{\Omega}_{d,N}^0$.
* `Papers.arxiv_2501_13879.zanimBernoulliCondLaw` and
  `Papers.arxiv_2501_13879.zanimMeasure_eq_bernoulli_bind` — latent-Bernoulli conditional
  multinomial representation.
* `Papers.arxiv_2501_13879.zanimPMF_ungated_at_zero_gt_one_witness` and
  `Papers.arxiv_2501_13879.zanim_boundary_simplex_denom_zero_witness` — statement-discrepancy
  counterexample witnesses.

## Source correspondence

* Gamma-trick augmentation: `\label{eq:gamma_trick}`, `\label{eq:pmf_multinomial_augmented}`
  (`00__main_arXiv.tex` L219–227).
* Zero-inflated joint density and marginalization: `\label{eq:pmf_zanim_augmented}`
  (`00__main_arXiv.tex` L258–263) and Appendix A `\label{app:zanim_pmf}` (L1194–1272).
* Closed-form PMF, finite-mixture law, and latent-Bernoulli law: Theorem 1
  (`\label{theo:zanim_pmf}`, `00__main_arXiv.tex` L292–329) and Propositions 1–2
  (`\label{prop:zanim_finite_mixture}`,
  `00__main_arXiv.tex` L344–376).

## Formalization notes

See `zanimPMF_ungated_at_zero_gt_one_witness`, `zanim_boundary_simplex_denom_zero_witness`, and
`Papers/arxiv_2501_13879/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13879

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal unitInterval

private lemma stdSimplex_ext_real {d : ℕ} {p q : StdSimplex ℝ≥0 (Fin d)}
    (h : ∀ j, (p.weights j : ℝ) = (q.weights j : ℝ)) : p = q := by
  apply StdSimplex.weights_inj.mp; ext j; exact h j

private lemma integrable_and_integral_gammaKernel {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    Integrable (fun φ : ℝ ↦ if 0 < φ then φ ^ ((N : ℝ) - 1) * Real.exp (-(r * φ)) else 0) ∧
      (∫ φ : ℝ, if 0 < φ then φ ^ ((N : ℝ) - 1) * Real.exp (-(r * φ)) else 0) =
        Real.Gamma N / r ^ N := by
  have ha : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have _ : IsProbabilityMeasure (gammaMeasure N r) := isProbabilityMeasure_gammaMeasure ha hr
  have hGamma : 0 < Real.Gamma N := Real.Gamma_pos_of_pos ha
  have hc_pos : 0 < r ^ (N : ℝ) / Real.Gamma N := div_pos (Real.rpow_pos_of_pos hr _) hGamma
  have hint_scaled : IntegrableOn (fun x : ℝ ↦ (r ^ (N : ℝ) / Real.Gamma N) *
      (x ^ ((N : ℝ) - 1) * Real.exp (-(r * x)))) (Ioi 0) := by
    simpa [mul_assoc] using
      (integrable_gammaMeasure_iff_integrableOn_Ioi ha hr (fun _ : ℝ ↦ (1 : ℝ))).mp
        (integrable_const 1)
  have hint_on : IntegrableOn (fun x : ℝ ↦ x ^ ((N : ℝ) - 1) * Real.exp (-(r * x))) (Ioi 0) :=
    IntegrableOn.congr_fun (hint_scaled.const_mul (r ^ (N : ℝ) / Real.Gamma N)⁻¹)
      (fun _ _ ↦ inv_mul_cancel_left₀ hc_pos.ne' _) measurableSet_Ioi
  have hind_eq : (Ioi (0 : ℝ)).indicator (fun φ : ℝ ↦ φ ^ ((N : ℝ) - 1) * Real.exp (-(r * φ))) =
      fun φ : ℝ ↦ if 0 < φ then φ ^ ((N : ℝ) - 1) * Real.exp (-(r * φ)) else 0 := by
    ext φ; simp [Set.indicator_apply]
  refine ⟨hind_eq ▸ (integrable_indicator_iff measurableSet_Ioi).mpr hint_on, ?_⟩
  rw [← hind_eq, integral_indicator measurableSet_Ioi]
  have heval := integral_gammaMeasure_eq_integral_Ioi ha hr (fun _ : ℝ ↦ (1 : ℝ))
  have hrhs : (∫ x in Ioi (0 : ℝ),
        (r ^ (N : ℝ) / Real.Gamma N * x ^ ((N : ℝ) - 1) * Real.exp (-(r * x))) • (1 : ℝ)) =
      (r ^ N / Real.Gamma N) * ∫ x in Ioi (0 : ℝ), x ^ ((N : ℝ) - 1) * Real.exp (-(r * x)) := by
    rw [← Real.rpow_natCast r N, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [mul_assoc]
  rw [show (∫ _ : ℝ, (1 : ℝ) ∂gammaMeasure N r) = 1 by simp, hrhs] at heval
  have hrN : r ^ N ≠ 0 := pow_ne_zero N hr.ne'
  field_simp [hGamma.ne', hrN] at heval ⊢
  linarith

/-! ### Multinomial Gamma-trick data augmentation -/

/-- The normalized probability vector $\theta_j = \lambda_j / \sum_{k=1}^d \lambda_k$ on the
standard simplex generated by strictly positive category rates $\bm{\lambda}$. -/
def simplexOfRates {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ j, 0 < lam j) [NeZero d] :
    StdSimplex ℝ≥0 (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦
    (lam j).toNNReal / ∑ k : Fin d, (lam k).toNNReal
  nonneg := zero_le
  total := by
    have hpos : 0 < ∑ k : Fin d, (lam k).toNNReal :=
      Finset.sum_pos (fun k _ ↦ Real.toNNReal_pos.mpr (hlam k)) Finset.univ_nonempty
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp_rw [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.sum_div]
    exact div_self hpos.ne'

@[simp]
theorem simplexOfRates_weights_apply {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ j, 0 < lam j)
    [NeZero d] (j : Fin d) :
    ((simplexOfRates lam hlam).weights j : ℝ) = lam j / ∑ k : Fin d, lam k := by
  simp only [simplexOfRates, Finsupp.equivFunOnFinite_symm_apply_apply, NNReal.coe_div,
    NNReal.coe_sum]
  rw [Real.coe_toNNReal _ (hlam j).le]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ Real.coe_toNNReal _ (hlam k).le)

/-- Every coordinate weight of `simplexOfRates lam hlam` is strictly positive when $\lambda_j >
0$. -/
theorem simplexOfRates_weights_pos {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ j, 0 < lam j)
    [NeZero d] (j : Fin d) :
    0 < (simplexOfRates lam hlam).weights j := by
  rw [← NNReal.coe_pos, simplexOfRates_weights_apply]
  exact div_pos (hlam j) (Finset.sum_pos (fun k _ ↦ hlam k) Finset.univ_nonempty)

/-- Joint Poisson-Gamma augmented density of $(\mathbf{Y}, \phi)$ on $(0, \infty)$ for the
multinomial distribution with category rates $\bm{\lambda}$, extended by $0$ on
$(-\infty, 0]$. -/
def multinomialAugmentedDensity {d : ℕ} (N : ℕ) (lam : Fin d → ℝ) (y : Fin d → ℕ) (φ : ℝ) : ℝ :=
  if 0 < φ then
    ((N.factorial : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
      ∏ j : Fin d, ((lam j) ^ (y j) * Real.exp (-(lam j * φ)) / ((y j).factorial : ℝ))
  else 0

theorem multinomialAugmentedDensity_def {d : ℕ} (N : ℕ) (lam : Fin d → ℝ) (y : Fin d → ℕ) :
    multinomialAugmentedDensity N lam y = fun φ ↦
      if 0 < φ then
        ((N.factorial : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
          ∏ j : Fin d, ((lam j) ^ (y j) * Real.exp (-(lam j * φ)) / ((y j).factorial : ℝ))
      else 0 := (rfl)

@[simp]
theorem multinomialAugmentedDensity_apply {d : ℕ} (N : ℕ) (lam : Fin d → ℝ) (y : Fin d → ℕ)
    (φ : ℝ) :
    multinomialAugmentedDensity N lam y φ =
      if 0 < φ then
        ((N.factorial : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
          ∏ j : Fin d, ((lam j) ^ (y j) * Real.exp (-(lam j * φ)) / ((y j).factorial : ℝ))
      else 0 := (rfl)

private lemma multinomialAugmentedDensity_eq_const_mul_kernel {d : ℕ} (N : ℕ) (lam : Fin d → ℝ)
    (y : Fin d → ℕ) (φ : ℝ) :
    multinomialAugmentedDensity N lam y φ =
      (((N.factorial : ℝ) / Real.Gamma N) *
        ((∏ j : Fin d, (lam j) ^ (y j)) / ∏ j : Fin d, ((y j).factorial : ℝ))) *
      (if 0 < φ then φ ^ ((N : ℝ) - 1) * Real.exp (-((∑ j : Fin d, lam j) * φ)) else 0) := by
  rw [multinomialAugmentedDensity_apply]
  split_ifs with hφ
  · have hexp : ∏ j : Fin d, Real.exp (-(lam j * φ)) =
        Real.exp (-((∑ j : Fin d, lam j) * φ)) := by
      rw [← Real.exp_sum]; congr 1; simp [Finset.sum_mul]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hexp]; ring
  · ring

/-- For $N \ge 1$ and positive rates $\lambda_j > 0$, `multinomialAugmentedDensity N lam y` is
Lebesgue integrable over $\mathbb{R}$. -/
theorem integrable_multinomialAugmentedDensity {d : ℕ} [NeZero d] {N : ℕ} (hN : 1 ≤ N)
    {lam : Fin d → ℝ} (hlam : ∀ j, 0 < lam j) (y : Fin d → ℕ) :
    Integrable (multinomialAugmentedDensity N lam y) := by
  have hr : 0 < ∑ j : Fin d, lam j := Finset.sum_pos (fun j _ ↦ hlam j) Finset.univ_nonempty
  rw [funext (multinomialAugmentedDensity_eq_const_mul_kernel N lam y)]
  exact (integrable_and_integral_gammaKernel hN hr).1.const_mul _

/-- Integrating out the latent Gamma variable $\phi$ from `multinomialAugmentedDensity` over
$\mathbb{R}$ recovers the multinomial probability mass at $\mathbf{y} \in \bm{\Omega}_{d,N}$. -/
theorem integral_multinomialAugmentedDensity_eq {d : ℕ} [NeZero d] {N : ℕ} (hN : 1 ≤ N)
    {lam : Fin d → ℝ} (hlam : ∀ j, 0 < lam j) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) :
    ∫ φ, multinomialAugmentedDensity N lam y φ =
      (multinomialMeasure N (simplexOfRates lam hlam)).real {y} := by
  have hr : 0 < ∑ j : Fin d, lam j := Finset.sum_pos (fun j _ ↦ hlam j) Finset.univ_nonempty
  have hsum : ∑ j : Fin d, y j = N := mem_multinomialSupport_iff.mp hy
  have hGamma : Real.Gamma N ≠ 0 := (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hN)).ne'
  rw [funext (multinomialAugmentedDensity_eq_const_mul_kernel N lam y), integral_const_mul,
    (integrable_and_integral_gammaKernel hN hr).2, multinomialMeasure_real_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]
  simp only [simplexOfRates_weights_apply, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, hsum]
  have hrN : (∑ k : Fin d, lam k) ^ N ≠ 0 := pow_ne_zero N hr.ne'
  have hfact : (∏ i : Fin d, ((y i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hGamma, hrN, hfact]

/-- For $\phi > 0$ and $\mathbf{y} \in \bm{\Omega}_{d,N}$, the augmented multinomial density
factors into the multinomial probability mass times the $\mathrm{Gamma}[N, \sum_j \lambda_j]$
density. -/
theorem multinomialAugmentedDensity_eq_pmf_mul_gammaPDFReal {d : ℕ} [NeZero d] {N : ℕ}
    (hN : 1 ≤ N) {lam : Fin d → ℝ} (hlam : ∀ j, 0 < lam j) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) {φ : ℝ} (hφ : 0 < φ) :
    multinomialAugmentedDensity N lam y φ =
      (multinomialMeasure N (simplexOfRates lam hlam)).real {y} *
        gammaPDFReal N (∑ j, lam j) φ := by
  have hr : 0 < ∑ j : Fin d, lam j := Finset.sum_pos (fun j _ ↦ hlam j) Finset.univ_nonempty
  have hGamma : Real.Gamma N ≠ 0 := (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hN)).ne'
  have hint := integral_multinomialAugmentedDensity_eq hN hlam hy
  rw [funext (multinomialAugmentedDensity_eq_const_mul_kernel N lam y), integral_const_mul,
    (integrable_and_integral_gammaKernel hN hr).2] at hint
  rw [← hint, multinomialAugmentedDensity_eq_const_mul_kernel,
    ite_eq_left_iff.mpr (fun h ↦ absurd hφ h),
    gammaPDFReal_of_nonneg hφ.le, Real.rpow_natCast]
  have hrN : (∑ j : Fin d, lam j) ^ N ≠ 0 := pow_ne_zero N hr.ne'
  field_simp [hGamma, hrN]

/-! ### Zero-inflated Poisson-Gamma augmented density and marginalization -/

/-- Zero-inflated Poisson-Gamma joint augmented density of $(\mathbf{Y}, \phi)$ on
$(0, \infty)$, combining structural zero-inflation parameters $\zeta_j$ with Poisson-type
contributions, extended by $0$ on $(-\infty, 0]$. -/
def zanimAugmentedDensity {d : ℕ} (N : ℕ) (lam : Fin d → ℝ) (ζ : Fin d → ℝ) (y : Fin d → ℕ)
    (φ : ℝ) : ℝ :=
  if 0 < φ then
    ((N.factorial : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
      ∏ j : Fin d,
        ((if y j = 0 then ζ j else 0) +
          (1 - ζ j) * ((lam j) ^ (y j) * Real.exp (-(lam j * φ)) / ((y j).factorial : ℝ)))
  else 0

theorem zanimAugmentedDensity_def {d : ℕ} (N : ℕ) (lam : Fin d → ℝ) (ζ : Fin d → ℝ)
    (y : Fin d → ℕ) :
    zanimAugmentedDensity N lam ζ y = fun φ ↦
      if 0 < φ then
        ((N.factorial : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
          ∏ j : Fin d,
            ((if y j = 0 then ζ j else 0) +
              (1 - ζ j) * ((lam j) ^ (y j) * Real.exp (-(lam j * φ)) / ((y j).factorial : ℝ)))
      else 0 := (rfl)

@[simp]
theorem zanimAugmentedDensity_apply {d : ℕ} (N : ℕ) (lam : Fin d → ℝ) (ζ : Fin d → ℝ)
    (y : Fin d → ℕ) (φ : ℝ) :
    zanimAugmentedDensity N lam ζ y φ =
      if 0 < φ then
        ((N.factorial : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
          ∏ j : Fin d,
            ((if y j = 0 then ζ j else 0) +
              (1 - ζ j) * ((lam j) ^ (y j) * Real.exp (-(lam j * φ)) / ((y j).factorial : ℝ)))
      else 0 := (rfl)

private def zanimSubsetDensityTerm {d : ℕ} (N : ℕ) (lam : Fin d → ℝ) (ζ : Fin d → ℝ)
    (y : Fin d → ℕ) (S : Finset (Fin d)) (φ : ℝ) : ℝ :=
  (((N.factorial : ℝ) / Real.Gamma N) *
    (∏ k ∈ S, if y k = 0 then ζ k else 0) *
    (∏ j ∈ Sᶜ, (1 - ζ j) * ((lam j) ^ (y j) / ((y j).factorial : ℝ)))) *
  (if 0 < φ then φ ^ ((N : ℝ) - 1) * Real.exp (-((∑ j ∈ Sᶜ, lam j) * φ)) else 0)

private lemma zanimAugmentedDensity_eq_sum_subsets {d : ℕ} (N : ℕ) (lam : Fin d → ℝ)
    (ζ : Fin d → ℝ) (y : Fin d → ℕ) (φ : ℝ) :
    zanimAugmentedDensity N lam ζ y φ =
      ∑ S : Finset (Fin d), zanimSubsetDensityTerm N lam ζ y S φ := by
  rw [zanimAugmentedDensity_apply]
  by_cases hφ : 0 < φ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hφ h),
      Fintype.prod_add (fun k : Fin d ↦ if y k = 0 then ζ k else 0), Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [zanimSubsetDensityTerm, ite_eq_left_iff.mpr (fun h ↦ absurd hφ h)]
    have hexp : ∏ j ∈ Sᶜ, Real.exp (-(lam j * φ)) = Real.exp (-((∑ j ∈ Sᶜ, lam j) * φ)) := by
      rw [← Real.exp_sum]; congr 1; simp [Finset.sum_mul]
    have hSc : (∏ j ∈ Sᶜ, (1 - ζ j) *
          ((lam j) ^ (y j) * Real.exp (-(lam j * φ)) / ((y j).factorial : ℝ))) =
        (∏ j ∈ Sᶜ, (1 - ζ j) * ((lam j) ^ (y j) / ((y j).factorial : ℝ))) *
          Real.exp (-((∑ j ∈ Sᶜ, lam j) * φ)) := by
      rw [← hexp, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [hSc]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hφ)]
    exact (Finset.sum_eq_zero fun S _ ↦ by simp [zanimSubsetDensityTerm, hφ]).symm

private lemma exists_ne_zero_of_mem_multinomialSupport {d N : ℕ} (hN : 1 ≤ N) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) : ∃ j : Fin d, y j ≠ 0 := by
  by_contra hall; push Not at hall
  have hsum : ∑ j : Fin d, y j = N := mem_multinomialSupport_iff.mp hy
  simp only [hall, Finset.sum_const_zero] at hsum; omega

private lemma zanimSubsetDensityTerm_univ_eq_zero {d N : ℕ} (hN : 1 ≤ N) (lam ζ : Fin d → ℝ)
    {y : Fin d → ℕ} (hy : y ∈ multinomialSupport d N) (φ : ℝ) :
    zanimSubsetDensityTerm N lam ζ y Finset.univ φ = 0 := by
  obtain ⟨j₀, hj₀⟩ := exists_ne_zero_of_mem_multinomialSupport hN hy
  have hprod : (∏ k ∈ (Finset.univ : Finset (Fin d)), if y k = 0 then ζ k else 0) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  simp [zanimSubsetDensityTerm, hprod]

private lemma integrable_zanimSubsetDensityTerm {d N : ℕ} (hN : 1 ≤ N) {lam : Fin d → ℝ}
    (hlam : ∀ j, 0 < lam j) (ζ : Fin d → ℝ) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) (S : Finset (Fin d)) :
    Integrable (zanimSubsetDensityTerm N lam ζ y S) := by
  by_cases hS : S = Finset.univ
  · subst hS
    rw [funext (zanimSubsetDensityTerm_univ_eq_zero hN lam ζ hy)]
    exact integrable_zero _ _ _
  · have hne : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hc ↦
      hS (by rw [← compl_compl S, hc, Finset.compl_empty])
    have hr : 0 < ∑ j ∈ Sᶜ, lam j := Finset.sum_pos (fun j _ ↦ hlam j) hne
    exact (integrable_and_integral_gammaKernel hN hr).1.const_mul _

/-- For $N \ge 1$, positive rates $\lambda_j > 0$, zero-inflation parameters $\bm{\zeta}$, and
$\mathbf{y} \in \bm{\Omega}_{d,N}$, `zanimAugmentedDensity` is Lebesgue integrable over
$\mathbb{R}$. -/
theorem integrable_zanimAugmentedDensity {d N : ℕ} (hN : 1 ≤ N)
    {lam : Fin d → ℝ} (hlam : ∀ j, 0 < lam j) (ζ : Fin d → I) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) :
    Integrable (zanimAugmentedDensity N lam (zetaReal ζ) y) := by
  rw [funext (zanimAugmentedDensity_eq_sum_subsets N lam (zetaReal ζ) y)]
  exact integrable_finsetSum _ fun S _ ↦
    integrable_zanimSubsetDensityTerm hN hlam (zetaReal ζ) hy S

private lemma integral_zanimSubsetDensityTerm_eq {d : ℕ} [NeZero d] {N : ℕ} (hN : 1 ≤ N)
    {lam : Fin d → ℝ} (hlam : ∀ j, 0 < lam j) (ζ : Fin d → I) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) (S : Finset (Fin d)) :
    ∫ φ, zanimSubsetDensityTerm N lam (zetaReal ζ) y S φ =
      subsetWeight (zetaReal ζ) S *
        (zanimSubsetComponent N (simplexOfRates lam hlam) S).real {y} := by
  have hsum : ∑ j : Fin d, y j = N := mem_multinomialSupport_iff.mp hy
  by_cases hS : S = Finset.univ
  · subst hS
    obtain ⟨j₀, hj₀⟩ := exists_ne_zero_of_mem_multinomialSupport hN hy
    have hy0 : y ≠ 0 := fun h0 ↦ hj₀ (by simp [h0])
    simp_rw [zanimSubsetDensityTerm_univ_eq_zero hN lam (zetaReal ζ) hy, integral_zero]
    rw [zanimSubsetComponent_univ, diracZeroMeasure_real_singleton]; simp [hy0]
  · have hpos_compl : 0 < ∑ j ∈ Sᶜ, (simplexOfRates lam hlam).weights j :=
      sum_compl_weights_pos_of_ne_univ _ (simplexOfRates_weights_pos lam hlam) hS
    have hne : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hc ↦
      hS (by rw [← compl_compl S, hc, Finset.compl_empty])
    have hr : 0 < ∑ j ∈ Sᶜ, lam j := Finset.sum_pos (fun j _ ↦ hlam j) hne
    have hR : 0 < ∑ k : Fin d, lam k := Finset.sum_pos (fun k _ ↦ hlam k) Finset.univ_nonempty
    have hGamma : Real.Gamma N ≠ 0 := (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hN)).ne'
    unfold zanimSubsetDensityTerm
    rw [integral_const_mul, (integrable_and_integral_gammaKernel hN hr).2,
      zanimSubsetComponent_def, dite_eq_left_of_eq_true (eq_true hpos_compl),
      multinomialMeasure_real_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]
    by_cases hyS : ∀ k ∈ S, y k = 0
    · have hprodS : (∏ k ∈ S, if y k = 0 then zetaReal ζ k else 0) = ∏ k ∈ S, zetaReal ζ k :=
        Finset.prod_congr rfl fun k hk ↦ by simp [hyS k hk]
      have hsumSc : ∑ j ∈ Sᶜ, y j = N := by
        have hsplit := Finset.sum_add_sum_compl S y
        have hS0 : ∑ k ∈ S, y k = 0 := Finset.sum_eq_zero hyS
        omega
      have hfact_eq :
          (∏ i : Fin d, ((y i).factorial : ℝ)) = ∏ j ∈ Sᶜ, ((y j).factorial : ℝ) := by
        rw [← Finset.prod_mul_prod_compl S,
          Finset.prod_eq_one fun k hk ↦ by simp [hyS k hk], one_mul]
      have hSc_w : ∀ j ∈ Sᶜ,
          ((reducedSimplexOfPos (simplexOfRates lam hlam) S hpos_compl).weights j : ℝ) =
          lam j / ∑ m ∈ Sᶜ, lam m := fun j hj ↦ by
        rw [reducedSimplexOfPos_weights_apply,
          reducedThetaZero_of_notMem _ (Finset.mem_compl.mp hj), reducedTheta_def,
          one_sub_sum_weights_eq_sum_compl]
        simp only [simplexOfRates_weights_apply, ← Finset.sum_div]
        field_simp [hR.ne', hr.ne']
      have hweights_eq :
          (∏ i : Fin d, ((reducedSimplexOfPos (simplexOfRates lam hlam) S hpos_compl).weights i :
            ℝ) ^ y i) = (∏ j ∈ Sᶜ, (lam j) ^ (y j)) / (∑ j ∈ Sᶜ, lam j) ^ N := by
        rw [← Finset.prod_mul_prod_compl S,
          Finset.prod_eq_one fun k hk ↦ by simp [hyS k hk], one_mul,
          Finset.prod_congr rfl fun j hj ↦ by rw [hSc_w j hj]]
        simp [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsumSc]
      rw [hprodS, Finset.prod_mul_distrib, Finset.prod_div_distrib, hfact_eq, hweights_eq,
        subsetWeight_def]
      have hrN : (∑ j ∈ Sᶜ, lam j) ^ N ≠ 0 := pow_ne_zero N hr.ne'
      have hfact_ne : (∏ j ∈ Sᶜ, ((y j).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hGamma, hrN, hfact_ne]
    · push Not at hyS
      obtain ⟨k₀, hk₀S, hyk₀⟩ := hyS
      have hprodS : (∏ k ∈ S, if y k = 0 then zetaReal ζ k else 0) = 0 :=
        Finset.prod_eq_zero hk₀S (by simp [hyk₀])
      have hprodW : (∏ i : Fin d,
          ((reducedSimplexOfPos (simplexOfRates lam hlam) S hpos_compl).weights i : ℝ) ^ y i) =
          0 := Finset.prod_eq_zero (Finset.mem_univ k₀) (by
        rw [reducedSimplexOfPos_weights_apply, reducedThetaZero_of_mem _ hk₀S, zero_pow hyk₀])
      rw [hprodS, hprodW]; ring

private lemma zanimMeasure_real_apply_sum {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (ζ : Fin d → I) (s : Set (Fin d → ℕ)) :
    (zanimMeasure N θ ζ).real s =
      ∑ S : Finset (Fin d),
        subsetWeight (zetaReal ζ) S * (zanimSubsetComponent N θ S).real s := by
  rw [measureReal_def, zanimMeasure_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun S _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by have := isProbabilityMeasure_zanimSubsetComponent N θ S; exact measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (subsetWeight_nonneg (zetaReal_mem_Icc ζ) S), ← measureReal_def]

/-- Marginalizing out $\phi$ from `zanimAugmentedDensity` over $\mathbb{R}$ recovers the
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ probability mass at $\mathbf{y} \in
\bm{\Omega}_{d,N}$ for $\theta_j = \lambda_j / \sum_k \lambda_k$. -/
theorem integral_zanimAugmentedDensity_eq_zanimMeasure {d : ℕ} [NeZero d] {N : ℕ} (hN : 1 ≤ N)
    {lam : Fin d → ℝ} (hlam : ∀ j, 0 < lam j) (ζ : Fin d → I) {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) :
    ∫ φ, zanimAugmentedDensity N lam (zetaReal ζ) y φ =
      (zanimMeasure N (simplexOfRates lam hlam) ζ).real {y} := by
  rw [funext (zanimAugmentedDensity_eq_sum_subsets N lam (zetaReal ζ) y),
    integral_finsetSum _ fun S _ ↦ integrable_zanimSubsetDensityTerm hN hlam (zetaReal ζ) hy S,
    zanimMeasure_real_apply_sum]
  exact Finset.sum_congr rfl fun S _ ↦ integral_zanimSubsetDensityTerm_eq hN hlam ζ hy S

/-! ### Total reduced simplex and $2^d$-component finite mixture representation -/

/-- Totalized reduced simplex carrier returning $\bm{\theta}_0^{\mathcal{K}}$ whenever
$\sum_{j \notin \mathcal{K}} \theta_j > 0$ and defaulting to $\bm{\theta}$ otherwise. -/
def reducedSimplexOrSelf {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d)) (K : Finset (Fin d)) :
    StdSimplex ℝ≥0 (Fin d) :=
  if h : 0 < ∑ j ∈ Kᶜ, θ.weights j then reducedSimplexOfPos θ K h else θ

theorem reducedSimplexOrSelf_def {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d)) (K : Finset (Fin d)) :
    reducedSimplexOrSelf θ K =
      if h : 0 < ∑ j ∈ Kᶜ, θ.weights j then reducedSimplexOfPos θ K h else θ := (rfl)

/-- Under positive simplex weights $\theta_j > 0$ and $\mathcal{K} \neq \mathrm{univ}$,
`reducedSimplexOrSelf θ K` coincides with `reducedSimplex θ hθ hK`. -/
theorem reducedSimplexOrSelf_eq_reducedSimplex {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ j, 0 < θ.weights j) {K : Finset (Fin d)} (hK : K ≠ Finset.univ) :
    reducedSimplexOrSelf θ K = reducedSimplex θ hθ hK := by
  have hpos : 0 < ∑ j ∈ Kᶜ, θ.weights j := sum_compl_weights_pos_of_ne_univ θ hθ hK
  rw [reducedSimplexOrSelf_def, dite_eq_left_of_eq_true (eq_true hpos)]
  exact stdSimplex_ext_real fun j ↦ by
    rw [reducedSimplexOfPos_weights_apply, reducedSimplex_weights_apply]

@[simp]
theorem reducedSimplexOrSelf_weights_apply {d : ℕ} {θ : StdSimplex ℝ≥0 (Fin d)}
    (hθ : ∀ i, 0 < θ.weights i) {K : Finset (Fin d)} (hK : K ≠ Finset.univ) (j : Fin d) :
    ((reducedSimplexOrSelf θ K).weights j : ℝ) = reducedThetaZero θ K j := by
  rw [reducedSimplexOrSelf_eq_reducedSimplex θ hθ hK, reducedSimplex_weights_apply]

@[simp]
theorem reducedSimplexOrSelf_weights_of_mem {d : ℕ} {θ : StdSimplex ℝ≥0 (Fin d)}
    (hθ : ∀ i, 0 < θ.weights i) {K : Finset (Fin d)} (hK : K ≠ Finset.univ) {j : Fin d}
    (hj : j ∈ K) :
    (reducedSimplexOrSelf θ K).weights j = 0 := by
  apply NNReal.coe_inj.mp
  rw [reducedSimplexOrSelf_weights_apply hθ hK j, reducedThetaZero_of_mem θ hj, NNReal.coe_zero]

private lemma single_iff_sum_and_erase_eq_zero {d : ℕ} (N : ℕ) (j : Fin d) (y : Fin d → ℕ) :
    y = Pi.single j N ↔ ∑ i, y i = N ∧ ∑ k ∈ Finset.univ.erase j, y k = 0 := by
  constructor
  · intro hy; subst hy
    exact ⟨by simp, Finset.sum_eq_zero fun k hk ↦
      Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (Finset.mem_erase.mp hk).1 N⟩
  · rintro ⟨hsum, herase⟩
    have hzero : ∀ k, k ≠ j → y k = 0 := fun k hkj ↦
      (Finset.sum_eq_zero_iff.mp herase) k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    ext k
    by_cases hkj : k = j
    · subst hkj
      have htot := Finset.add_sum_erase Finset.univ y (Finset.mem_univ k)
      rw [herase, add_zero, hsum] at htot; simp [htot]
    · simp [hzero k hkj, Pi.single_eq_of_ne hkj]

private lemma multinomialMeasure_single {d : ℕ} (N : ℕ) (j : Fin d) :
    multinomialMeasure N (StdSimplex.single j : StdSimplex ℝ≥0 (Fin d)) =
      singleCategoryMeasure N j := by
  apply Measure.ext_of_singleton; intro y
  rw [multinomialMeasure_singleton, singleCategoryMeasure_singleton]
  by_cases hy : y = Pi.single j N
  · subst hy
    have hsum : ∑ i : Fin d, Pi.single j N i = N := by simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      multinomialWeight_def, Nat.multinomial_single, Nat.cast_one, one_mul]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [StdSimplex.single]
    · simp [Pi.single_eq_of_ne hij]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
    by_cases hsum : ∑ i : Fin d, y i = N
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum h), multinomialWeight_def]
      have hner : ∑ k ∈ Finset.univ.erase j, y k ≠ 0 := fun her ↦
        hy ((single_iff_sum_and_erase_eq_zero N j y).mpr ⟨hsum, her⟩)
      obtain ⟨k, hk_er, hyk⟩ : ∃ k ∈ Finset.univ.erase j, y k ≠ 0 := by
        by_contra hall; push Not at hall; exact hner (Finset.sum_eq_zero hall)
      have hw0 : (StdSimplex.single j : StdSimplex ℝ≥0 (Fin d)).weights k = 0 :=
        Finsupp.single_eq_of_ne (Finset.mem_erase.mp hk_er).1
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hw0, ENNReal.coe_zero, zero_pow hyk]),
        mul_zero]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hsum

/-- When all simplex weights are positive, zero-inflating every category except $j$ yields the
degenerate $N$-inflated point-mass component $N\mathbf{e}_d^{(j)}$. -/
theorem zanimSubsetComponent_compl_singleton {d : ℕ} (N : ℕ) {θ : StdSimplex ℝ≥0 (Fin d)}
    (hθ : ∀ i, 0 < θ.weights i) (j : Fin d) :
    zanimSubsetComponent N θ ({j} : Finset (Fin d))ᶜ = singleCategoryMeasure N j := by
  have hpos : 0 < ∑ m ∈ (({j} : Finset (Fin d))ᶜ)ᶜ, θ.weights m := by
    simpa [compl_compl] using hθ j
  rw [zanimSubsetComponent_def, dite_eq_left_of_eq_true (eq_true hpos)]
  have hsingle : reducedSimplexOfPos θ ({j} : Finset (Fin d))ᶜ hpos = StdSimplex.single j := by
    apply stdSimplex_ext_real; intro k; rw [reducedSimplexOfPos_weights_apply]
    by_cases hkj : k = j
    · subst hkj
      rw [reducedThetaZero_of_notMem _ (by simp), reducedTheta_def,
        one_sub_sum_weights_eq_sum_compl]
      simp only [compl_compl, Finset.sum_singleton, StdSimplex.single, Finsupp.single_eq_same,
        NNReal.coe_one]
      exact div_self (NNReal.coe_ne_zero.mpr (hθ k).ne')
    · have hw0 : (StdSimplex.single j : StdSimplex ℝ≥0 (Fin d)).weights k = 0 :=
        Finsupp.single_eq_of_ne hkj
      rw [reducedThetaZero_of_mem _ (by simp [hkj]), hw0, NNReal.coe_zero]
  rw [hsingle, multinomialMeasure_single]

private lemma sum_univ_subsets {d : ℕ} (hd : 2 ≤ d) {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin d) → M) :
    ∑ S : Finset (Fin d), f S =
      f Finset.univ + (∑ j : Fin d, f ({j} : Finset (Fin d))ᶜ) + f ∅ +
        ∑ K ∈ zeroInflationSubsets d, f K := by
  let rest := ((Finset.univ : Finset (Finset (Fin d))).erase Finset.univ).erase ∅
  have hemp_mem : (∅ : Finset (Fin d)) ∈
      (Finset.univ : Finset (Finset (Fin d))).erase Finset.univ := by
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
    have hc := congrArg Finset.card h; simp at hc; omega
  have h1 := (Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin d))) f
    (Finset.mem_univ Finset.univ)).symm
  have h2 := (Finset.add_sum_erase _ f hemp_mem).symm
  have h3 := (Finset.sum_filter_add_sum_filter_not rest (fun S ↦ S.card + 1 = d) f).symm
  have hsing : ∑ S ∈ rest.filter (fun S ↦ S.card + 1 = d), f S =
      ∑ j : Fin d, f ({j} : Finset (Fin d))ᶜ := by
    symm
    refine Finset.sum_bij (fun j _ ↦ ({j} : Finset (Fin d))ᶜ) (fun j _ ↦ ?_)
      (fun i _ j _ hij ↦ Finset.singleton_injective (by simpa using compl_inj_iff.mp hij))
      (fun S hS ↦ ?_) (fun _ _ ↦ rfl)
    · have hadd := Finset.card_add_card_compl ({j} : Finset (Fin d))
      rw [Finset.card_singleton, Fintype.card_fin] at hadd
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
        Finset.mem_univ _⟩⟩, by omega⟩
      · intro h; rw [h, Finset.card_empty] at hadd; omega
      · intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hadd; omega
    · have hcard := (Finset.mem_filter.mp hS).2
      have hcompl : Sᶜ.card = 1 := by
        have hadd := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hadd; omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl
      exact ⟨j, Finset.mem_univ j, by rw [← hj, compl_compl]⟩
  have hKeq : rest.filter (fun S ↦ ¬ S.card + 1 = d) = zeroInflationSubsets d := by
    ext K
    simp only [rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_zeroInflationSubsets_iff]
    constructor
    · rintro ⟨⟨hne0, hneU⟩, hnot1⟩
      have hpos : 1 ≤ K.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
      have hlt : K.card < d := lt_of_le_of_ne (by simpa [Fintype.card_fin] using K.card_le_univ)
        fun hfull ↦ hneU (Finset.eq_of_subset_of_card_le (Finset.subset_univ K)
          (by simp [hfull]))
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun h0 ↦ ?_, fun hU ↦ ?_⟩, by omega⟩
      · rw [h0, Finset.card_empty] at h1; omega
      · rw [hU, Finset.card_univ, Fintype.card_fin] at h2; omega
  change ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))), f S = _
  rw [h1, h2, h3, hsing, hKeq]; abel

/-- Finite-mixture representation of $\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ for $d \ge
2$ and strictly positive $\bm{\theta}$ as a $2^d$-component convex combination of
$\delta_{\mathbf{0}_d}$, $N\mathbf{e}_d^{(j)}$, $\mathrm{Multinomial}_d[N, \bm{\theta}]$, and
reduced multinomials over $\mathfrak{K}$. -/
theorem zanimMeasure_eq_finiteMixture {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ j, 0 < θ.weights j) (ζ : Fin d → I) :
    zanimMeasure N θ ζ =
      ENNReal.ofReal (etaAllZero (zetaReal ζ)) • diracZeroMeasure d +
      (∑ j : Fin d,
        ENNReal.ofReal (etaSingleActive (zetaReal ζ) j) • singleCategoryMeasure N j) +
      ENNReal.ofReal (etaAllActive (zetaReal ζ)) • multinomialMeasure N θ +
      ∑ K ∈ zeroInflationSubsets d,
        ENNReal.ofReal (etaSubset (zetaReal ζ) K) •
          multinomialMeasure N (reducedSimplexOrSelf θ K) := by
  rw [zanimMeasure_def, sum_univ_subsets hd]
  simp only [subsetWeight_univ, zanimSubsetComponent_univ, subsetWeight_compl_singleton,
    zanimSubsetComponent_compl_singleton N hθ, subsetWeight_empty, zanimSubsetComponent_empty]
  congr 1
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hpos : 0 < ∑ j ∈ Kᶜ, θ.weights j := sum_compl_weights_pos_of_ne_univ θ hθ
    (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2
  rw [subsetWeight_def, ← etaSubset_def, zanimSubsetComponent_def, reducedSimplexOrSelf_def,
    dite_eq_left_of_eq_true (eq_true hpos), dite_eq_left_of_eq_true (eq_true hpos)]

/-! ### Closed-form PMF, support concentration, and boundary counterexamples -/

/-- The $\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ measure assigns zero mass to the
complement of $\bm{\Omega}_{d,N}^0 = \bm{\Omega}_{d,N} \cup \{\mathbf{0}_d\}$. -/
theorem zanimMeasure_support_subset {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (ζ : Fin d → I) :
    zanimMeasure N θ ζ (extendedMultinomialSupport d N)ᶜ = 0 := by
  rw [zanimMeasure_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  suffices hz : zanimSubsetComponent N θ S (extendedMultinomialSupport d N)ᶜ = 0 by simp [hz]
  rw [zanimSubsetComponent_def]
  split_ifs with hpos
  · have hsub : (extendedMultinomialSupport d N)ᶜ ⊆ {y : Fin d → ℕ | ∑ j, y j = N}ᶜ := by
      rw [← multinomialSupport_def]
      exact Set.compl_subset_compl.mpr
        (multinomialSupport_subset_extendedMultinomialSupport d N)
    have _ := isProbabilityMeasure_multinomialMeasure N (reducedSimplexOfPos θ S hpos)
    exact measure_mono_null hsub
      ((prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr (multinomialMeasure_sum_eq N _))
  · rw [diracZeroMeasure_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have h0 : (0 : Fin d → ℕ) ∉ (extendedMultinomialSupport d N)ᶜ := by simp
    simp [h0]

/-- The zero-augmented support $\bm{\Omega}_{d,N}^0$ has probability $1$ under
`zanimMeasure N θ ζ`. -/
theorem zanimMeasure_real_extendedMultinomialSupport {d : ℕ} (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (ζ : Fin d → I) :
    (zanimMeasure N θ ζ).real (extendedMultinomialSupport d N) = 1 := by
  rw [measureReal_def,
    (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mp (zanimMeasure_support_subset N θ ζ),
    ENNReal.toReal_one]

private lemma measureReal_multinomialMeasure_singleton_eq {d : ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (Fin d)) (y : Fin d → ℕ) :
    (multinomialMeasure N p).real {y} =
      if ∑ j, y j = N then
        (Nat.multinomial Finset.univ y : ℝ) * ∏ j, (p.weights j : ℝ) ^ y j
      else 0 := by
  rw [measureReal_def, multinomialMeasure_singleton]
  split_ifs
  · rw [multinomialWeight_toReal, multinomialWeightReal_def]
  · simp

private lemma singleCategoryMeasure_real_singleton_eq_ite {d : ℕ} (N : ℕ) (j : Fin d)
    (y : Fin d → ℕ) :
    (singleCategoryMeasure N j).real {y} =
      if ∑ i, y i = N then (if ∑ k ∈ Finset.univ.erase j, y k = 0 then 1 else 0) else 0 := by
  rw [singleCategoryMeasure_real_singleton]
  by_cases hsum : ∑ i, y i = N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]
    by_cases her : ∑ k ∈ Finset.univ.erase j, y k = 0
    · simp [(single_iff_sum_and_erase_eq_zero N j y).mpr ⟨hsum, her⟩]
    · have hyne : y ≠ Pi.single j N := fun hyeq ↦
        her ((single_iff_sum_and_erase_eq_zero N j y).mp hyeq).2
      simp [hyne, her]
  · have hyne : y ≠ Pi.single j N := fun hyeq ↦
      hsum ((single_iff_sum_and_erase_eq_zero N j y).mp hyeq).1
    simp [hyne, hsum]

private lemma reducedMultinomial_real_singleton_eq_ite {d : ℕ} (N : ℕ)
    {θ : StdSimplex ℝ≥0 (Fin d)} (hθ : ∀ j, 0 < θ.weights j) {K : Finset (Fin d)}
    (hKne : K ≠ Finset.univ) (y : Fin d → ℕ) :
    (multinomialMeasure N (reducedSimplexOrSelf θ K)).real {y} =
      if ∑ j, y j = N then
        (if ∑ k ∈ K, y k = 0 then 1 else 0) *
          (Nat.multinomial Kᶜ y : ℝ) * ∏ j ∈ Kᶜ, (reducedTheta θ K j) ^ y j
      else 0 := by
  rw [measureReal_multinomialMeasure_singleton_eq]
  by_cases hsum : ∑ j, y j = N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]
    by_cases hK0 : ∑ k ∈ K, y k = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hK0 h), one_mul]
      have hyK : ∀ k ∈ K, y k = 0 := Finset.sum_eq_zero_iff.mp hK0
      have hmult : Nat.multinomial Kᶜ y = Nat.multinomial Finset.univ y :=
        Nat.multinomial_congr_of_sdiff (Finset.subset_univ Kᶜ)
          (fun a ha ↦ hyK a (by simpa using ha)) (fun _ _ ↦ rfl)
      rw [hmult, ← Finset.prod_mul_prod_compl K,
        Finset.prod_eq_one fun k hk ↦ by simp [hyK k hk], one_mul]
      exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
        rw [reducedSimplexOrSelf_weights_apply hθ hKne j,
          reducedThetaZero_of_notMem θ (Finset.mem_compl.mp hj)])
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hK0), zero_mul, zero_mul]
      obtain ⟨k, hkK, hyk⟩ : ∃ k ∈ K, y k ≠ 0 := by
        by_contra hall; push Not at hall; exact hK0 (Finset.sum_eq_zero hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by
        rw [reducedSimplexOrSelf_weights_apply hθ hKne k, reducedThetaZero_of_mem θ hkK,
          zero_pow hyk]), mul_zero]
  · simp [hsum]

/-- Closed-form probability mass function of $\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ at
any count vector $\mathbf{y} \in \mathbb{N}^d$ (and in particular on $\bm{\Omega}_{d,N}^0$) for
$d \ge 2$ and strictly positive $\bm{\theta}$. -/
theorem zanimMeasure_real_singleton {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ j, 0 < θ.weights j) (ζ : Fin d → I)
    (y : Fin d → ℕ) :
    (zanimMeasure N θ ζ).real {y} =
      (if ∑ j, y j = N then
        etaAllActive (zetaReal ζ) *
          ((Nat.multinomial Finset.univ y : ℝ) * ∏ j, (θ.weights j : ℝ) ^ y j) +
        (∑ j : Fin d, etaSingleActive (zetaReal ζ) j *
          (if ∑ k ∈ Finset.univ.erase j, y k = 0 then 1 else 0)) +
        (∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K *
          ((if ∑ k ∈ K, y k = 0 then 1 else 0) *
            (Nat.multinomial Kᶜ y : ℝ) * ∏ j ∈ Kᶜ, (reducedTheta θ K j) ^ y j))
      else 0) +
      etaAllZero (zetaReal ζ) * ∏ j : Fin d, (if y j = 0 then 1 else 0) := by
  have heval : (zanimMeasure N θ ζ).real {y} =
      etaAllZero (zetaReal ζ) * (diracZeroMeasure d).real {y} +
      (∑ j : Fin d, etaSingleActive (zetaReal ζ) j * (singleCategoryMeasure N j).real {y}) +
      etaAllActive (zetaReal ζ) * (multinomialMeasure N θ).real {y} +
      ∑ K ∈ zeroInflationSubsets d,
        etaSubset (zetaReal ζ) K *
          (multinomialMeasure N (reducedSimplexOrSelf θ K)).real {y} := by
    rw [zanimMeasure_real_apply_sum, sum_univ_subsets hd]
    simp only [subsetWeight_univ, zanimSubsetComponent_univ, subsetWeight_compl_singleton,
      zanimSubsetComponent_compl_singleton N hθ, subsetWeight_empty, zanimSubsetComponent_empty]
    congr 1; refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hpos : 0 < ∑ j ∈ Kᶜ, θ.weights j := sum_compl_weights_pos_of_ne_univ θ hθ
      (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2
    rw [subsetWeight_def, ← etaSubset_def, zanimSubsetComponent_def, reducedSimplexOrSelf_def,
      dite_eq_left_of_eq_true (eq_true hpos), dite_eq_left_of_eq_true (eq_true hpos)]
  have hzero_term :
      (diracZeroMeasure d).real {y} = ∏ j : Fin d, (if y j = 0 then (1 : ℝ) else 0) := by
    rw [diracZeroMeasure_real_singleton]
    by_cases hy0 : y = 0
    · subst hy0; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy0)]
      obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
        by_contra hall; push Not at hall; exact hy0 (funext hall)
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
  have hred : (∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K *
        (multinomialMeasure N (reducedSimplexOrSelf θ K)).real {y}) =
      ∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K *
        (if ∑ j, y j = N then (if ∑ k ∈ K, y k = 0 then 1 else 0) *
          (Nat.multinomial Kᶜ y : ℝ) * ∏ j ∈ Kᶜ, (reducedTheta θ K j) ^ y j else 0) :=
    Finset.sum_congr rfl fun K hK ↦ by
      rw [reducedMultinomial_real_singleton_eq_ite N hθ
        (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2 y]
  rw [heval, hzero_term, measureReal_multinomialMeasure_singleton_eq, hred]
  simp_rw [singleCategoryMeasure_real_singleton_eq_ite]
  by_cases hsum : ∑ j, y j = N
  · simp [hsum]; ring
  · simp [hsum]

/-- On the simplex support $\mathbf{y} \in \bm{\Omega}_{d,N}$ ($\sum_{j=1}^d y_j = N$), the
probability mass of $\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ equals the four-group mixture
sum verbatim without an outer indicator gate. -/
theorem zanimMeasure_real_singleton_of_mem_multinomialSupport {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ j, 0 < θ.weights j) (ζ : Fin d → I)
    {y : Fin d → ℕ} (hy : y ∈ multinomialSupport d N) :
    (zanimMeasure N θ ζ).real {y} =
      etaAllActive (zetaReal ζ) *
        ((Nat.multinomial Finset.univ y : ℝ) * ∏ j, (θ.weights j : ℝ) ^ y j) +
      (∑ j : Fin d, etaSingleActive (zetaReal ζ) j *
        (if ∑ k ∈ Finset.univ.erase j, y k = 0 then 1 else 0)) +
      (∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K *
        ((if ∑ k ∈ K, y k = 0 then 1 else 0) *
          (Nat.multinomial Kᶜ y : ℝ) * ∏ j ∈ Kᶜ, (reducedTheta θ K j) ^ y j)) +
      etaAllZero (zetaReal ζ) * ∏ j : Fin d, (if y j = 0 then 1 else 0) := by
  have hsum : ∑ j, y j = N := mem_multinomialSupport_iff.mp hy
  rw [zanimMeasure_real_singleton hd N θ hθ ζ y, ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]

/-- For $N \ge 1$, the probability mass of $\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ at the
all-zeros vector $\mathbf{0}_d$ equals $\eta_0 = \prod_{j=1}^d \zeta_j$. -/
theorem zanimMeasure_real_singleton_zero {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ j, 0 < θ.weights j) (ζ : Fin d → I) :
    (zanimMeasure N θ ζ).real {0} = etaAllZero (zetaReal ζ) := by
  rw [zanimMeasure_real_singleton hd N θ hθ ζ 0]
  have hsum : ∑ j : Fin d, (0 : Fin d → ℕ) j ≠ N := by simp; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsum)]; simp

/-- Counterexample witness at $d = 2$, $N = 1$, uniform $\bm{\theta} = (1/2, 1/2)$, and
$\bm{\zeta} = (1/2, 1/2)$: at $\mathbf{y} = \mathbf{0}_2 \in \bm{\Omega}_{2,1}^0$, the true
probability mass `(zanimMeasure 1 θ ζ).real {0}` is $1/4$, whereas evaluating the un-gated
$N$-inflation sum plus all-zeros term yields $3/4 \neq 1/4$ and makes total mass over
$\bm{\Omega}_{2,1}^0$ at least $3/2 > 1$. -/
theorem zanimPMF_ungated_at_zero_gt_one_witness :
    ∃ (θ : StdSimplex ℝ≥0 (Fin 2)) (ζ : Fin 2 → I),
      let ungatedZero : ℝ :=
        (∑ j : Fin 2, etaSingleActive (zetaReal ζ) j *
          (if ∑ k ∈ Finset.univ.erase j, (0 : Fin 2 → ℕ) k = 0 then (1 : ℝ) else 0)) +
        etaAllZero (zetaReal ζ) * ∏ _j : Fin 2, (1 : ℝ)
      (∀ j, 0 < θ.weights j) ∧
      (0 : Fin 2 → ℕ) ∈ extendedMultinomialSupport 2 1 ∧
      (zanimMeasure 1 θ ζ).real {0} = 1 / 4 ∧
      ungatedZero = 3 / 4 ∧
      ungatedZero ≠ (zanimMeasure 1 θ ζ).real {0} ∧
      1 < ungatedZero + (zanimMeasure 1 θ ζ).real {![1, 0]} +
        (zanimMeasure 1 θ ζ).real {![0, 1]} := by
  let lam : Fin 2 → ℝ := fun _ ↦ 1
  have hlam : ∀ j : Fin 2, 0 < lam j := fun _ ↦ one_pos
  let θ : StdSimplex ℝ≥0 (Fin 2) := simplexOfRates lam hlam
  let ζ : Fin 2 → I := fun _ ↦ ⟨1 / 2, by constructor <;> norm_num⟩
  have hθ : ∀ j : Fin 2, 0 < θ.weights j := simplexOfRates_weights_pos lam hlam
  have hθw : ∀ j : Fin 2, (θ.weights j : ℝ) = 1 / 2 := fun j ↦ by
    rw [simplexOfRates_weights_apply]; simp [lam]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have h0_val : (zanimMeasure 1 θ ζ).real {0} = 1 / 4 := by
    rw [zanimMeasure_real_singleton_zero (by decide) (by decide) θ hθ ζ, etaAllZero_def,
      Fin.prod_univ_two]
    simp only [zetaReal_apply, ζ]; norm_num
  have hungated :
      ((∑ j : Fin 2, etaSingleActive (zetaReal ζ) j *
          (if ∑ k ∈ Finset.univ.erase j, (0 : Fin 2 → ℕ) k = 0 then (1 : ℝ) else 0)) +
        etaAllZero (zetaReal ζ) * ∏ _j : Fin 2, (1 : ℝ)) = 3 / 4 := by
    simp only [Fin.sum_univ_two, etaSingleActive_def, etaAllZero_def, Fin.prod_univ_two,
      zetaReal_apply, ζ, he0, he1]; simp; norm_num
  have hunit : ∀ a b : ℕ, a + b = 1 → (zanimMeasure 1 θ ζ).real {![a, b]} = 3 / 8 := by
    intro a b hab
    have hmem : (![a, b] : Fin 2 → ℕ) ∈ multinomialSupport 2 1 := by
      rw [mem_multinomialSupport_iff, Fin.sum_univ_two]; exact hab
    rw [zanimMeasure_real_singleton_of_mem_multinomialSupport (by decide) 1 θ hθ ζ hmem,
      zeroInflationSubsets_eq_empty_of_le_two (by decide)]
    rcases (show (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [etaAllActive_def, etaSingleActive_def, etaAllZero_def, Fin.sum_univ_two,
          Fin.prod_univ_two, he0, he1, Finset.sum_singleton, Finset.prod_singleton,
          Finset.sum_empty, hθw, zetaReal_apply, ζ, Nat.multinomial_univ_two]
        norm_num
  refine ⟨θ, ζ, hθ, zero_mem_extendedMultinomialSupport 2 1, h0_val, hungated, ?_, ?_⟩
  · rw [hungated, h0_val]; norm_num
  · rw [hungated, hunit 1 0 rfl, hunit 0 1 rfl]; norm_num

/-- Boundary-simplex counterexample witness at $d = 3$: for $\bm{\theta} = (1, 0, 0)$ on the
standard simplex (`StdSimplex.single 0`) and $\mathcal{K} = \{0\} \in \mathfrak{K}$, the reduced
denominator $1 - \sum_{\ell \in \mathcal{K}} \theta_\ell$ vanishes, and no simplex probability
vector supported on $\mathcal{K}^c$ can be proportional to $\bm{\theta}$. -/
theorem zanim_boundary_simplex_denom_zero_witness :
    let θ : StdSimplex ℝ≥0 (Fin 3) := StdSimplex.single 0
    let K : Finset (Fin 3) := {0}
    K ∈ zeroInflationSubsets 3 ∧
      1 - (∑ l ∈ K, (θ.weights l : ℝ)) = 0 ∧
      ¬ ∃ (φ : StdSimplex ℝ≥0 (Fin 3)) (c : ℝ),
          (∀ j ∈ K, (φ.weights j : ℝ) = 0) ∧
          (∀ j ∈ Kᶜ, (φ.weights j : ℝ) = c * (θ.weights j : ℝ)) := by
  dsimp only
  refine ⟨by rw [mem_zeroInflationSubsets_iff]; decide, by simp [StdSimplex.single], ?_⟩
  rintro ⟨φ, c, hK, hKc⟩
  have htot : ∑ j : Fin 3, (φ.weights j : ℝ) = 1 := by exact_mod_cast φ.total_of_fintype
  have hall0 : ∀ j : Fin 3, (φ.weights j : ℝ) = 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; exact hK 0 (Finset.mem_singleton_self 0)
    · have hw0 : (StdSimplex.single (0 : Fin 3) : StdSimplex ℝ≥0 (Fin 3)).weights j = 0 :=
        Finsupp.single_eq_of_ne hj
      rw [hKc j (by simp [hj]), hw0, NNReal.coe_zero, mul_zero]
  simp [hall0] at htot

/-! ### Latent-Bernoulli conditional multinomial representation -/

/-- Conditional count distribution $\mathbf{Y} \mid \mathbf{z}$ given latent active-category
indicators $z_j \in \mathrm{Bool}$: $\delta_{\mathbf{0}_d}$ when all $z_j = \mathrm{false}$, and
the reduced multinomial component on the active categories $\{j : z_j = \mathrm{true}\}$
otherwise. -/
def zanimBernoulliCondLaw {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d)) (z : Fin d → Bool) :
    Measure (Fin d → ℕ) :=
  if ∀ j, z j = false then
    diracZeroMeasure d
  else
    zanimSubsetComponent N θ (Finset.univ.filter fun k ↦ z k = false)

theorem zanimBernoulliCondLaw_def {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (z : Fin d → Bool) :
    zanimBernoulliCondLaw N θ z =
      if ∀ j, z j = false then
        diracZeroMeasure d
      else
        zanimSubsetComponent N θ (Finset.univ.filter fun k ↦ z k = false) := (rfl)

/-- For every latent indicator vector $\mathbf{z}$, `zanimBernoulliCondLaw N θ z` coincides with
`zanimSubsetComponent` at the zero-inflated index set $\{k : z_k = \mathrm{false}\}$. -/
theorem zanimBernoulliCondLaw_eq_zanimSubsetComponent {d : ℕ} (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (z : Fin d → Bool) :
    zanimBernoulliCondLaw N θ z =
      zanimSubsetComponent N θ (Finset.univ.filter fun k ↦ z k = false) := by
  rw [zanimBernoulliCondLaw_def]
  split_ifs with hz
  · have hfilt : (Finset.univ.filter fun k : Fin d ↦ z k = false) = Finset.univ := by
      ext k; simp [hz k]
    rw [hfilt, zanimSubsetComponent_univ]
  · rfl

/-- When at least one category indicator $z_j$ is not `false`, the zero-inflated subset
$\{k : z_k = \mathrm{false}\}$ is a proper subset of `Finset.univ`. -/
theorem filter_false_ne_univ_of_not_forall_false {d : ℕ} {z : Fin d → Bool}
    (hz : ¬ ∀ j, z j = false) :
    (Finset.univ.filter fun k : Fin d ↦ z k = false) ≠ Finset.univ := by
  intro heq; apply hz; intro j
  have hj : j ∈ Finset.univ.filter (fun k : Fin d ↦ z k = false) := by rw [heq]; simp
  exact (Finset.mem_filter.mp hj).2

/-- Under strictly positive $\bm{\theta}$ and at least one active category ($\neg \forall j,
z_j = \mathrm{false}$), `zanimBernoulliCondLaw N θ z` is the multinomial distribution on the
reduced simplex `reducedSimplex` with $j$-th weight $z_j \theta_j / (1 - \sum_k (1 - z_k)
\theta_k)$. -/
theorem zanimBernoulliCondLaw_of_not_forall_false {d : ℕ} (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ j, 0 < θ.weights j) {z : Fin d → Bool}
    (hz : ¬ ∀ j, z j = false) :
    zanimBernoulliCondLaw N θ z =
      multinomialMeasure N
        (reducedSimplex θ hθ (filter_false_ne_univ_of_not_forall_false hz)) ∧
    ∀ j : Fin d,
      ((reducedSimplex θ hθ (filter_false_ne_univ_of_not_forall_false hz)).weights j : ℝ) =
        (if z j then 1 else 0) * (θ.weights j : ℝ) /
          (1 - ∑ k : Fin d, (if z k then 0 else 1) * (θ.weights k : ℝ)) := by
  set K : Finset (Fin d) := Finset.univ.filter fun k ↦ z k = false
  have hK : K ≠ Finset.univ := filter_false_ne_univ_of_not_forall_false hz
  have hpos : 0 < ∑ j ∈ Kᶜ, θ.weights j := sum_compl_weights_pos_of_ne_univ θ hθ hK
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [zanimBernoulliCondLaw_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
      zanimSubsetComponent_def, dite_eq_left_of_eq_true (eq_true hpos)]
    exact congrArg _ (stdSimplex_ext_real fun j ↦ by
      rw [reducedSimplexOfPos_weights_apply, reducedSimplex_weights_apply])
  · rw [reducedSimplex_weights_apply]
    have hsumK : ∑ l ∈ K, (θ.weights l : ℝ) =
        ∑ l : Fin d, (if z l then 0 else 1) * (θ.weights l : ℝ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun l _ ↦ by cases z l <;> simp
    by_cases hzj : z j = false
    · rw [reducedThetaZero_of_mem θ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩), hzj]; simp
    · rw [reducedThetaZero_of_notMem θ (fun hj ↦ hzj (Finset.mem_filter.mp hj).2),
        reducedTheta_def, hsumK, Bool.eq_true_of_not_eq_false hzj]; simp

private lemma bernoulliLatentMeasure_singleton {d : ℕ} (ζ : Fin d → I) (z : Fin d → Bool) :
    bernoulliLatentMeasure ζ {z} =
      ENNReal.ofReal
        (subsetWeight (zetaReal ζ) (Finset.univ.filter fun k ↦ z k = false)) := by
  set S : Finset (Fin d) := Finset.univ.filter fun k ↦ z k = false
  rw [bernoulliLatentMeasure_def, Measure.pi_singleton, subsetWeight_def]
  have hfactor : ∀ j : Fin d,
      bernoulliMeasure true false (unitInterval.symm (ζ j)) {z j} =
        if z j = false then ENNReal.ofReal (zetaReal ζ j)
        else ENNReal.ofReal (1 - zetaReal ζ j) := fun j ↦ by
    cases hzj : z j
    · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
        (by decide) (Set.mem_singleton false)]
      simp only [↓reduceIte, unitInterval.symm_symm]
      rw [zetaReal_apply, ← unitInterval.coe_toNNReal (ζ j), ENNReal.ofReal_coe_nnreal]
    · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        (Set.mem_singleton true) (by decide)]
      simp only [Bool.true_eq_false, ↓reduceIte]
      rw [zetaReal_apply, ← unitInterval.coe_symm_eq (ζ j),
        ← unitInterval.coe_toNNReal (σ (ζ j)), ENNReal.ofReal_coe_nnreal]
  simp_rw [hfactor]
  rw [← Finset.prod_mul_prod_compl S,
    show (∏ k ∈ S, if z k = false then ENNReal.ofReal (zetaReal ζ k)
        else ENNReal.ofReal (1 - zetaReal ζ k)) = ENNReal.ofReal (∏ k ∈ S, zetaReal ζ k) by
      rw [ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (zetaReal_mem_Icc ζ k).1]
      exact Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2],
    show (∏ j ∈ Sᶜ, if z j = false then ENNReal.ofReal (zetaReal ζ j)
        else ENNReal.ofReal (1 - zetaReal ζ j)) =
          ENNReal.ofReal (∏ j ∈ Sᶜ, (1 - zetaReal ζ j)) by
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ sub_nonneg.mpr (zetaReal_mem_Icc ζ j).2]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hzf : z j ≠ false := fun h ↦
        (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨by simp, h⟩)
      simp [hzf],
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ ↦ (zetaReal_mem_Icc ζ k).1)]

/-- Latent-Bernoulli hierarchical representation of $\mathrm{ZANIM}_d[N, \bm{\theta},
\bm{\zeta}]$: drawing independent $z_j \sim \mathrm{Bernoulli}[1 - \zeta_j]$ via
`bernoulliLatentMeasure ζ` and conditionally sampling $\mathbf{Y} \mid \mathbf{z}$ from
`zanimBernoulliCondLaw N θ z` yields `zanimMeasure N θ ζ`. -/
theorem zanimMeasure_eq_bernoulli_bind {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (ζ : Fin d → I) :
    (bernoulliLatentMeasure ζ).bind (zanimBernoulliCondLaw N θ) = zanimMeasure N θ ζ := by
  apply Measure.ext_of_singleton; intro y
  rw [Measure.bind_apply (measurableSet_singleton y) Measurable.of_discrete.aemeasurable,
    lintegral_fintype, zanimMeasure_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  let e : (Fin d → Bool) ≃ Finset (Fin d) :=
    { toFun := fun z ↦ Finset.univ.filter fun k ↦ z k = false
      invFun := fun S k ↦ !decide (k ∈ S)
      left_inv := fun z ↦ by ext k; cases hzk : z k <;> simp [hzk]
      right_inv := fun S ↦ by ext k; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [zanimBernoulliCondLaw_eq_zanimSubsetComponent, bernoulliLatentMeasure_singleton, mul_comm]
  rfl

end Papers.arxiv_2501_13879
