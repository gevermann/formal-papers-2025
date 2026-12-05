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
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Papers.arxiv_2501_13879.ZanimInference
public import Papers.arxiv_2501_13879.GammaAugmentation

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Collapsed Gibbs Inference and Parameter Conditionals for $\mathrm{ZANIDM}$

This module formalizes the collapsed Gibbs inference framework for the zero-and-$N$-inflated
Dirichlet--multinomial ($\mathrm{ZANIDM}$) model from Section 4.2 and Supplementary Material
Section S.B of `arXiv:2501.13879v2` (complementing the three-step $\mathrm{PTN}$ data
augmentation for $\alpha_j$ in `Papers.arxiv_2501_13879.GammaAugmentation` and the log-scale
$\beta_j$ samplers in `Papers.arxiv_2501_13879.ZanidmBetaSamplers`), verified under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2501_13879.zeroPlusLebIoi`,
  `Papers.arxiv_2501_13879.zanidmCategoryLambdaDensity`,
  `Papers.arxiv_2501_13879.zanidmAugmentedJoint`,
  `Papers.arxiv_2501_13879.zanidmAugmentedJointFactored`, and
  `Papers.arxiv_2501_13879.zanidmPosteriorPhi_eq_gammaMeasure` — augmented likelihood
  factorization and the full conditional $\mathrm{Gamma}[N_i, \sum_{j=1}^d \lambda_{ij}]$ for
  $\phi_i$.
* `Papers.arxiv_2501_13879.zanidmCategoryJointDensity`,
  `Papers.arxiv_2501_13879.zanidm_collapsedZ_ungated_pos_witness`,
  `Papers.arxiv_2501_13879.zanidmLatentZProb`,
  `Papers.arxiv_2501_13879.normalizedDensityMeasure_zanidmLatentZ_eq_ite`,
  `Papers.arxiv_2501_13879.normalizedDensityMeasure_zanidmLambda_eq_ite`, and
  `Papers.arxiv_2501_13879.zanidmCollapsedGibbs_bind_eq_joint` — collapsed Gibbs
  marginalization of $\lambda_{ij}$, source discrepancy witness for the omitted
  $\mathbf{1}_0(y_{ij})$ factor in the printed
  $p(\lambda_{ij}, z_{ij} \mid y_{ij}, \phi_i)$ / $p(z_{ij} \mid y_{ij}, \phi_i)$
  proportionalities, conditional updates for $z_{ij}$ and $\lambda_{ij}$, and joint-factorization
  verification via `Measure.bind`.
* `Papers.arxiv_2501_13879.activeLogLamSum`,
  `Papers.arxiv_2501_13879.zanidmSampleLikelihood_eq_prod_alpha_zeta`,
  `Papers.arxiv_2501_13879.zanidmPosteriorZeta_eq_betaMeasure`,
  `Papers.arxiv_2501_13879.zanidmPosteriorAlpha_eq_normalized_alphaTargetKernel`,
  `Papers.arxiv_2501_13879.inv_Gamma_le_mul_exp_neg`, and
  `Papers.arxiv_2501_13879.isProbabilityMeasure_normalizedDensityMeasure_alphaTargetKernel` —
  sample factorization, conjugate $\mathrm{Beta}$ posterior for $\zeta_j$, and well-definedness of
  the $\alpha_j$ full conditional target $\pi(\alpha_j)$.

## Source correspondence

* Single-observation $\mathrm{ZANIDM}$ augmented likelihood and $\phi_i$ update: Section 4.2
  (`00__main_arXiv.tex` L805–823) and Algorithm S.2 (`00__main_arXiv.tex` L1619–1644).
* Collapsed Gibbs updates for $(z_{ij}, \lambda_{ij})$: `\label{eq:zanidm_z_update}` and
  `\label{eq:zanidm_lambda_update}` (`00__main_arXiv.tex` L833–869, L1542–1571).
* Sample conditionals for $\zeta_j$ and $\alpha_j$: `\label{eq:alpha_j_full_conditional}`, and
  `\label{eq:target_alpha_da_ptn}`
  (`00__main_arXiv.tex` L871–897).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13879

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

/-! ### Reference measure, zero-augmented Gamma density, and augmented likelihood -/

/-- Reference measure $\delta_0 + \mathrm{Leb}|_{(0, \infty)}$ on $\mathbb{R}$ for
zero-augmented positive latent intensities $\lambda_{ij} \in \{0\} \cup (0, \infty)$. -/
def zeroPlusLebIoi : Measure ℝ :=
  Measure.dirac 0 + volume.restrict (Ioi 0)

/-- Definitional unfolding of `zeroPlusLebIoi`. -/
theorem zeroPlusLebIoi_def :
    zeroPlusLebIoi = Measure.dirac 0 + volume.restrict (Ioi 0) := (rfl)

instance instSigmaFiniteZeroPlusLebIoi : SigmaFinite zeroPlusLebIoi := by
  rw [zeroPlusLebIoi_def]; infer_instance

private lemma normalizedDensityMeasure_eq_of_withDensity_eq_smul {α : Type*}
    [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure ν] {p : α → ℝ≥0∞}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hwd : μ.withDensity p = c • ν) :
    normalizedDensityMeasure μ p = ν := by
  have hlint : ∫⁻ x, p x ∂μ = c := by
    rw [← setLIntegral_univ, ← withDensity_apply p MeasurableSet.univ, hwd]; simp
  rw [normalizedDensityMeasure_def, hlint, hwd, smul_smul,
    ENNReal.inv_mul_cancel hc0 hctop, one_smul]

/-- Zero-augmented Gamma density $p(\lambda \mid z, \alpha)$ with respect to `zeroPlusLebIoi`
(`00__main_arXiv.tex` L1544). -/
def zanidmCategoryLambdaDensity (α lam : ℝ) (z : Bool) : ℝ :=
  if lam = 0 then (if z then 0 else 1)
  else if 0 < lam then (if z then lam ^ (α - 1) * Real.exp (-lam) / Real.Gamma α else 0)
  else 0

/-- Definitional unfolding of `zanidmCategoryLambdaDensity`. -/
theorem zanidmCategoryLambdaDensity_def (α lam : ℝ) (z : Bool) :
    zanidmCategoryLambdaDensity α lam z =
      if lam = 0 then (if z then 0 else 1)
      else if 0 < lam then (if z then lam ^ (α - 1) * Real.exp (-lam) / Real.Gamma α else 0)
      else 0 := (rfl)

/-- For $\lambda \ge 0$, `zanidmCategoryLambdaDensity` agrees with the source indicator-exponent
formula $(1 - z)^{\mathbf{1}_0(\lambda)} z^{1 - \mathbf{1}_0(\lambda)}
(\lambda^{\alpha - 1} e^{-\lambda} / \Gamma(\alpha))^{1 - \mathbf{1}_0(\lambda)}$
(`00__main_arXiv.tex` L1544). -/
theorem zanidmCategoryLambdaDensity_eq_indicator_pow (α : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (z : Bool) :
    zanidmCategoryLambdaDensity α lam z =
      (if z then (0 : ℝ) else 1) ^ (if lam = 0 then 1 else 0) *
        (if z then (1 : ℝ) else 0) ^ (1 - if lam = 0 then 1 else 0) *
        (lam ^ (α - 1) * Real.exp (-lam) / Real.Gamma α) ^ (1 - if lam = 0 then 1 else 0) := by
  rw [zanidmCategoryLambdaDensity_def]
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · cases z <;> simp
  · cases z <;> simp [hpos.ne', hpos]

/-- Borel measurability of `zanidmCategoryLambdaDensity α · z`. -/
@[fun_prop]
theorem measurable_zanidmCategoryLambdaDensity (α : ℝ) (z : Bool) :
    Measurable (fun lam ↦ zanidmCategoryLambdaDensity α lam z) := by
  have heq : (fun lam ↦ zanidmCategoryLambdaDensity α lam z) = fun lam ↦
      ({(0 : ℝ)} : Set ℝ).indicator (fun _ ↦ if z then (0 : ℝ) else 1) lam +
        (Ioi (0 : ℝ)).indicator
          (fun lam ↦ if z then lam ^ (α - 1) * Real.exp (-lam) / Real.Gamma α else 0) lam := by
    ext lam
    rcases lt_trichotomy lam 0 with hlt | rfl | hgt
    · simp [zanidmCategoryLambdaDensity_def, hlt.ne, not_lt.mpr hlt.le]
    · simp [zanidmCategoryLambdaDensity_def]
    · simp [zanidmCategoryLambdaDensity_def, hgt.ne', hgt]
  rw [heq]
  refine Measurable.add (Measurable.indicator measurable_const (measurableSet_singleton _)) ?_
  refine Measurable.indicator ?_ measurableSet_Ioi
  cases z
  · simp
  · simpa using ((measurable_id.pow_const _).mul measurable_id.neg.exp).div_const _

/-- For `0 < α`, `zanidmCategoryLambdaDensity α · z` integrates to $1$ under `zeroPlusLebIoi`. -/
theorem lintegral_zanidmCategoryLambdaDensity_zeroPlusLebIoi {α : ℝ} (hα : 0 < α) (z : Bool) :
    ∫⁻ lam, ENNReal.ofReal (zanidmCategoryLambdaDensity α lam z) ∂zeroPlusLebIoi = 1 := by
  rw [zeroPlusLebIoi_def, lintegral_add_measure, lintegral_dirac]
  cases z
  · have hzero : (fun lam ↦ ENNReal.ofReal (zanidmCategoryLambdaDensity α lam false)) =ᵐ[
        volume.restrict (Ioi 0)] fun _ ↦ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      have hpos : 0 < lam := hlam
      simp [zanidmCategoryLambdaDensity_def, hpos.ne', hpos]
    rw [lintegral_congr_ae hzero]
    simp [zanidmCategoryLambdaDensity_def]
  · have hdirac : ENNReal.ofReal (zanidmCategoryLambdaDensity α 0 true) = 0 := by
      simp [zanidmCategoryLambdaDensity_def]
    have hgamma : (fun lam ↦ ENNReal.ofReal (zanidmCategoryLambdaDensity α lam true)) =ᵐ[
        volume.restrict (Ioi 0)] gammaPDF α 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      have hpos : 0 < lam := hlam
      rw [zanidmCategoryLambdaDensity_def, ite_eq_right_iff.mpr (fun h ↦ (hpos.ne' h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim)]
      simp only [↓reduceIte, gammaPDF_of_nonneg hpos.le]
      rw [Real.one_rpow, one_mul, one_div]
      congr 1; ring
    have hprob : ∫⁻ lam, gammaPDF α 1 lam ∂(volume.restrict (Ioi 0)) = 1 := by
      have _ : IsProbabilityMeasure (gammaMeasure α 1) :=
        isProbabilityMeasure_gammaMeasure hα one_pos
      have h1 : gammaMeasure α 1 Set.univ = 1 := measure_univ
      rwa [gammaMeasure_eq_withDensity_restrict_Ioi α 1,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    rw [hdirac, zero_add, lintegral_congr_ae hgamma, hprob]

/-- Normalizing `zanidmCategoryLambdaDensity α · z` against `zeroPlusLebIoi` recovers
`(1 - z) δ_0 + z Gamma[α, 1]` when `0 < α`. -/
theorem normalizedDensityMeasure_zanidmCategoryLambdaDensity_eq_ite {α : ℝ} (hα : 0 < α)
    (z : Bool) :
    normalizedDensityMeasure zeroPlusLebIoi
        (fun lam ↦ ENNReal.ofReal (zanidmCategoryLambdaDensity α lam z)) =
      if z then gammaMeasure α 1 else Measure.dirac 0 := by
  have hm : Measurable (fun lam ↦ ENNReal.ofReal (zanidmCategoryLambdaDensity α lam z)) :=
    ENNReal.measurable_ofReal.comp (measurable_zanidmCategoryLambdaDensity α z)
  rw [normalizedDensityMeasure_def, lintegral_zanidmCategoryLambdaDensity_zeroPlusLebIoi hα z,
    inv_one, one_smul, zeroPlusLebIoi_def, withDensity_add_measure]
  cases z
  · have hzero : (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun lam ↦ ENNReal.ofReal (zanidmCategoryLambdaDensity α lam false)) = 0 := by
      rw [withDensity_eq_zero_iff hm.aemeasurable]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      have hpos : 0 < lam := hlam
      simp [zanidmCategoryLambdaDensity_def, hpos.ne', hpos]
    rw [hzero, add_zero, dirac_withDensity]
    simp [zanidmCategoryLambdaDensity_def]
  · have hdirac : (Measure.dirac (0 : ℝ)).withDensity
        (fun lam ↦ ENNReal.ofReal (zanidmCategoryLambdaDensity α lam true)) = 0 := by
      rw [dirac_withDensity]
      simp [zanidmCategoryLambdaDensity_def]
    have hgamma : (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun lam ↦ ENNReal.ofReal (zanidmCategoryLambdaDensity α lam true)) =
        gammaMeasure α 1 := by
      rw [gammaMeasure_eq_withDensity_restrict_Ioi α 1]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      have hpos : 0 < lam := hlam
      rw [zanidmCategoryLambdaDensity_def, ite_eq_right_iff.mpr (fun h ↦ (hpos.ne' h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim)]
      simp only [↓reduceIte, gammaPDF_of_nonneg hpos.le]
      rw [Real.one_rpow, one_mul, one_div]
      congr 1; ring
    rw [hdirac, zero_add, hgamma]
    simp

/-- Hierarchical single-observation $\mathrm{ZANIDM}$ augmented likelihood
$p(\mathbf{y}, \bm{\lambda}, \mathbf{z}, \phi \mid \bm{\alpha}, \bm{\zeta})$ defined as
$p(\mathbf{y} \mid \bm{\lambda})\, p(\phi \mid \mathbf{y}, \bm{\lambda})
\prod_{j=1}^d p(\lambda_j \mid z_j, \alpha_j)\, p(z_j \mid \zeta_j)$
(`00__main_arXiv.tex` L809–815). -/
def zanidmAugmentedJoint {d : ℕ} (N : ℕ) (α ζ : Fin d → ℝ) (y : Fin d → ℕ) (φ : ℝ)
    (lam : Fin d → ℝ) (z : Fin d → Bool) : ℝ :=
  (Nat.multinomial Finset.univ y : ℝ) *
    (∏ j : Fin d, (lam j / ∑ l : Fin d, lam l) ^ (y j)) *
    gammaPDFReal (N : ℝ) (∑ l : Fin d, lam l) φ *
    ∏ j : Fin d, (zanidmCategoryLambdaDensity (α j) (lam j) (z j) *
      if z j then 1 - ζ j else ζ j)

/-- Definitional unfolding of `zanidmAugmentedJoint`. -/
theorem zanidmAugmentedJoint_def {d : ℕ} (N : ℕ) (α ζ : Fin d → ℝ) (y : Fin d → ℕ) (φ : ℝ)
    (lam : Fin d → ℝ) (z : Fin d → Bool) :
    zanidmAugmentedJoint N α ζ y φ lam z =
      (Nat.multinomial Finset.univ y : ℝ) *
        (∏ j : Fin d, (lam j / ∑ l : Fin d, lam l) ^ (y j)) *
        gammaPDFReal (N : ℝ) (∑ l : Fin d, lam l) φ *
        ∏ j : Fin d, (zanidmCategoryLambdaDensity (α j) (lam j) (z j) *
          if z j then 1 - ζ j else ζ j) := (rfl)

/-- Single-category joint density kernel $p(\lambda_{ij}, z_{ij} \mid y_{ij}, \phi_i)$ with the
structural-zero guard $\mathbf{1}_0(y_{ij})$ restored on the $\lambda_{ij} = 0$ branch
(repairing `00__main_arXiv.tex` L837–839, L1553–1554). -/
def zanidmCategoryJointDensity (α : ℝ) (ζ : I) (φ : ℝ) (y : ℕ) (lam : ℝ) (z : Bool) : ℝ :=
  if lam = 0 then (if y = 0 ∧ z = false then (ζ : ℝ) else 0)
  else if 0 < lam then
    (if z then (1 - (ζ : ℝ)) * lam ^ ((y : ℝ) + α - 1) *
      Real.exp (-(lam * (1 + φ))) / Real.Gamma α else 0)
  else 0

/-- Definitional unfolding of `zanidmCategoryJointDensity`. -/
theorem zanidmCategoryJointDensity_def (α : ℝ) (ζ : I) (φ : ℝ) (y : ℕ) (lam : ℝ) (z : Bool) :
    zanidmCategoryJointDensity α ζ φ y lam z =
      if lam = 0 then (if y = 0 ∧ z = false then (ζ : ℝ) else 0)
      else if 0 < lam then
        (if z then (1 - (ζ : ℝ)) * lam ^ ((y : ℝ) + α - 1) *
          Real.exp (-(lam * (1 + φ))) / Real.Gamma α else 0)
      else 0 := (rfl)

/-- Category-factored form of `zanidmAugmentedJoint` (`00__main_arXiv.tex` L816–822 with the
structural-zero guard $\mathbf{1}_0(y_{ij})$ restored). -/
def zanidmAugmentedJointFactored {d : ℕ} (N : ℕ) (α : Fin d → ℝ) (ζ : Fin d → I)
    (y : Fin d → ℕ) (φ : ℝ) (lam : Fin d → ℝ) (z : Fin d → Bool) : ℝ :=
  ((Nat.multinomial Finset.univ y : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
    ∏ j : Fin d, zanidmCategoryJointDensity (α j) (ζ j) φ (y j) (lam j) (z j)

/-- Definitional unfolding of `zanidmAugmentedJointFactored`. -/
theorem zanidmAugmentedJointFactored_def {d : ℕ} (N : ℕ) (α : Fin d → ℝ) (ζ : Fin d → I)
    (y : Fin d → ℕ) (φ : ℝ) (lam : Fin d → ℝ) (z : Fin d → Bool) :
    zanidmAugmentedJointFactored N α ζ y φ lam z =
      ((Nat.multinomial Finset.univ y : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
        ∏ j : Fin d, zanidmCategoryJointDensity (α j) (ζ j) φ (y j) (lam j) (z j) := (rfl)

/-- For $\sum_{j=1}^d y_j = N$, $\phi > 0$, $\lambda_j \ge 0$, and $\sum_{j=1}^d \lambda_j > 0$,
`zanidmAugmentedJoint` equals `zanidmAugmentedJointFactored`. -/
theorem zanidmAugmentedJoint_eq_factored {d : ℕ} {N : ℕ} (α : Fin d → ℝ) (ζ : Fin d → I)
    {y : Fin d → ℕ} (hy : ∑ j, y j = N) {φ : ℝ} (hφ : 0 < φ) {lam : Fin d → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hsum : 0 < ∑ j, lam j) (z : Fin d → Bool) :
    zanidmAugmentedJoint N α (fun j ↦ (ζ j : ℝ)) y φ lam z =
      zanidmAugmentedJointFactored N α ζ y φ lam z := by
  let S : ℝ := ∑ j : Fin d, lam j
  have hS_ne : S ≠ 0 := hsum.ne'
  rw [zanidmAugmentedJoint_def, zanidmAugmentedJointFactored_def, gammaPDFReal]
  change (Nat.multinomial Finset.univ y : ℝ) * (∏ j : Fin d, (lam j / S) ^ (y j)) *
      (if 0 ≤ φ then S ^ (N : ℝ) / Real.Gamma (N : ℝ) * φ ^ ((N : ℝ) - 1) * Real.exp (-(S * φ))
      else 0) * _ = _
  rw [ite_eq_left_iff.mpr fun hc ↦ (hc hφ.le).elim]
  have hdiv : (∏ j : Fin d, (lam j / S) ^ (y j)) * S ^ (N : ℝ) =
      ∏ j : Fin d, (lam j) ^ (y j) := by
    rw [Finset.prod_congr rfl (fun j _ ↦ div_pow (lam j) S (y j)), Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum, hy, Real.rpow_natCast, div_mul_cancel₀ _ (pow_ne_zero N hS_ne)]
  have hexp : Real.exp (-(S * φ)) = ∏ j : Fin d, Real.exp (-(lam j * φ)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_mul]
  have hcell : ∀ j : Fin d,
      (lam j) ^ (y j) * Real.exp (-(lam j * φ)) *
          (zanidmCategoryLambdaDensity (α j) (lam j) (z j) *
            if z j then 1 - (ζ j : ℝ) else (ζ j : ℝ)) =
        zanidmCategoryJointDensity (α j) (ζ j) φ (y j) (lam j) (z j) := by
    intro j
    rw [zanidmCategoryLambdaDensity_def, zanidmCategoryJointDensity_def]
    rcases eq_or_lt_of_le (hlam_nn j) with h0 | hpos
    · have h0' : lam j = 0 := h0.symm
      rw [h0']
      by_cases hyj : y j = 0 <;> cases z j <;> simp [hyj]
    · cases z j
      · simp [hpos.ne', hpos]
      · simp only [hpos.ne', hpos, ↓reduceIte]
        have hrp : (lam j) ^ (y j) * (lam j) ^ (α j - 1) =
            (lam j) ^ ((y j : ℝ) + α j - 1) := by
          rw [← Real.rpow_natCast (lam j) (y j), ← Real.rpow_add hpos]
          congr 1; ring
        have hexp' : Real.exp (-(lam j * φ)) * Real.exp (-(lam j)) =
            Real.exp (-(lam j * (1 + φ))) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (lam j) ^ (y j) * Real.exp (-(lam j * φ)) *
              ((lam j) ^ (α j - 1) * Real.exp (-(lam j)) / Real.Gamma (α j) * (1 - (ζ j : ℝ)))
            = (1 - (ζ j : ℝ)) * ((lam j) ^ (y j) * (lam j) ^ (α j - 1)) *
                (Real.exp (-(lam j * φ)) * Real.exp (-(lam j))) / Real.Gamma (α j) := by ring
          _ = (1 - (ζ j : ℝ)) * (lam j) ^ ((y j : ℝ) + α j - 1) *
                Real.exp (-(lam j * (1 + φ))) / Real.Gamma (α j) := by rw [hrp, hexp']
  calc (Nat.multinomial Finset.univ y : ℝ) * (∏ j : Fin d, (lam j / S) ^ (y j)) *
        (S ^ (N : ℝ) / Real.Gamma (N : ℝ) * φ ^ ((N : ℝ) - 1) * Real.exp (-(S * φ))) *
        ∏ j : Fin d, (zanidmCategoryLambdaDensity (α j) (lam j) (z j) *
          if z j then 1 - (ζ j : ℝ) else (ζ j : ℝ))
      = ((Nat.multinomial Finset.univ y : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma (N : ℝ)) *
          ((∏ j : Fin d, (lam j / S) ^ (y j)) * S ^ (N : ℝ)) * Real.exp (-(S * φ)) *
          ∏ j : Fin d, (zanidmCategoryLambdaDensity (α j) (lam j) (z j) *
            if z j then 1 - (ζ j : ℝ) else (ζ j : ℝ)) := by ring
    _ = ((Nat.multinomial Finset.univ y : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma (N : ℝ)) *
          ((∏ j : Fin d, (lam j) ^ (y j)) * (∏ j : Fin d, Real.exp (-(lam j * φ))) *
            ∏ j : Fin d, (zanidmCategoryLambdaDensity (α j) (lam j) (z j) *
              if z j then 1 - (ζ j : ℝ) else (ζ j : ℝ))) := by rw [hdiv, hexp]; ring
    _ = ((Nat.multinomial Finset.univ y : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma (N : ℝ)) *
          ∏ j : Fin d, zanidmCategoryJointDensity (α j) (ζ j) φ (y j) (lam j) (z j) := by
        simp only [← Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_congr rfl fun j _ ↦ hcell j

/-- On the structural-zero-compatible domain ($\lambda_j = 0 \Rightarrow y_j = 0$, with
$\lambda_j \ge 0$), `zanidmAugmentedJointFactored` coincides with the source indicator-exponent
expression (`00__main_arXiv.tex` L816–822). -/
theorem zanidmAugmentedJointFactored_eq_sourceForm_of_compatible {d : ℕ} (N : ℕ) (α : Fin d → ℝ)
    (ζ : Fin d → I) (y : Fin d → ℕ) (φ : ℝ) {lam : Fin d → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hcompat : ∀ j, lam j = 0 → y j = 0) (z : Fin d → Bool) :
    zanidmAugmentedJointFactored N α ζ y φ lam z =
      ((Nat.multinomial Finset.univ y : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
        (∏ j : Fin d,
          (1 - (ζ j : ℝ)) ^ (if z j then 1 else 0) *
            (ζ j : ℝ) ^ (1 - if z j then 1 else 0) *
            (1 - if z j then (1 : ℝ) else 0) ^ (if lam j = 0 then 1 else 0) *
            (if z j then (1 : ℝ) else 0) ^ (1 - if lam j = 0 then 1 else 0)) *
        (∏ j : Fin d,
          ((lam j) ^ ((y j : ℝ) + α j - 1) * Real.exp (-(lam j * (1 + φ))) /
            Real.Gamma (α j)) ^ (1 - if lam j = 0 then 1 else 0)) := by
  rw [zanidmAugmentedJointFactored_def, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [zanidmCategoryJointDensity_def]
  rcases eq_or_lt_of_le (hlam_nn j) with h0 | hpos
  · have h0' : lam j = 0 := h0.symm
    have hy0 : y j = 0 := hcompat j h0'
    cases z j <;> simp [h0', hy0]
  · cases z j <;> simp [hpos.ne', hpos]; ring

/-- Full conditional Gamma posterior for the auxiliary variable $\phi_i$ in $\mathrm{ZANIDM}$:
for $1 \le N_i$ and positive intensity sum $R = \sum_{j=1}^d \lambda_{ij} > 0$, normalizing
$\phi^{N_i - 1} \exp(-(\sum_{j=1}^d \lambda_{ij}) \phi)$ on $(0, \infty)$ yields
$\mathrm{Gamma}[N_i, \sum_{j=1}^d \lambda_{ij}]$ (`00__main_arXiv.tex` L806, Algorithm S.2
L1642). -/
theorem zanidmPosteriorPhi_eq_gammaMeasure {d N_i : ℕ} (hN : 1 ≤ N_i) (lam_i : Fin d → ℝ)
    (hR : 0 < ∑ j : Fin d, lam_i j) :
    normalizedDensityMeasure (volume.restrict (Ioi (0 : ℝ)))
        (fun φ ↦ ENNReal.ofReal (φ ^ ((N_i : ℝ) - 1) * Real.exp (-((∑ j, lam_i j) * φ)))) =
      gammaMeasure (N_i : ℝ) (∑ j : Fin d, lam_i j) :=
  normalizedDensityMeasure_Ioi_rpow_mul_exp_neg hN hR

/-- Direct derivation of the $\phi_i$ full conditional from `zanidmAugmentedJointFactored`:
under compatibility ($y_j \neq 0 \Rightarrow \lambda_j > 0$, $\lambda_j = 0 \leftrightarrow
z_j = \mathrm{false}$) and non-degenerate parameters ($\alpha_j > 0$, $0 < \zeta_j < 1$,
$1 \le N_i = \sum_j y_j$), normalizing `zanidmAugmentedJointFactored` in $\phi$ over $(0, \infty)$
yields $\mathrm{Gamma}[N_i, \sum_{j=1}^d \lambda_j]$. -/
theorem normalizedDensityMeasure_zanidmAugmentedJointFactored_phi {d N_i : ℕ} (hN : 1 ≤ N_i)
    {α : Fin d → ℝ} (hα : ∀ j, 0 < α j) {ζ : Fin d → I} (hζ0 : ∀ j, 0 < (ζ j : ℝ))
    (hζ1 : ∀ j, (ζ j : ℝ) < 1) {y : Fin d → ℕ} (hy : ∑ j, y j = N_i) {lam : Fin d → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) {z : Fin d → Bool}
    (hz : ∀ j, lam j = 0 ↔ z j = false) (hcompat : ∀ j, y j ≠ 0 → 0 < lam j) :
    normalizedDensityMeasure (volume.restrict (Ioi (0 : ℝ)))
        (fun φ ↦ ENNReal.ofReal (zanidmAugmentedJointFactored N_i α ζ y φ lam z)) =
      gammaMeasure (N_i : ℝ) (∑ j : Fin d, lam j) := by
  let R : ℝ := ∑ j : Fin d, lam j
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin d, y j ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ j : Fin d, y j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j; omega
  have hR : 0 < R := lt_of_lt_of_le (hcompat j₀ hj₀)
    (Finset.single_le_sum (fun j _ ↦ hlam_nn j) (Finset.mem_univ j₀))
  have hN_pos : 0 < (N_i : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have _ : IsProbabilityMeasure (gammaMeasure (N_i : ℝ) R) :=
    isProbabilityMeasure_gammaMeasure hN_pos hR
  let baseFactor : Fin d → ℝ := fun j ↦
    if lam j = 0 then (ζ j : ℝ)
    else (1 - (ζ j : ℝ)) * (lam j) ^ ((y j : ℝ) + α j - 1) * Real.exp (-(lam j)) /
      Real.Gamma (α j)
  let c0 : ℝ := ((Nat.multinomial Finset.univ y : ℝ) / Real.Gamma (N_i : ℝ)) *
    (∏ j : Fin d, baseFactor j) * (Real.Gamma (N_i : ℝ) / R ^ (N_i : ℝ))
  have hc0_pos : 0 < c0 := by
    refine mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ y))
      (Real.Gamma_pos_of_pos hN_pos)) (Finset.prod_pos fun j _ ↦ ?_))
      (div_pos (Real.Gamma_pos_of_pos hN_pos) (Real.rpow_pos_of_pos hR _))
    by_cases h0 : lam j = 0
    · simpa [baseFactor, h0] using hζ0 j
    · have hpos : 0 < lam j := lt_of_le_of_ne (hlam_nn j) (Ne.symm h0)
      simpa [baseFactor, h0] using div_pos (mul_pos (mul_pos (sub_pos.mpr (hζ1 j))
        (Real.rpow_pos_of_pos hpos _)) (Real.exp_pos _)) (Real.Gamma_pos_of_pos (hα j))
  refine normalizedDensityMeasure_eq_of_withDensity_eq_smul
    (ENNReal.ofReal_pos.mpr hc0_pos).ne' ENNReal.ofReal_ne_top ?_
  rw [gammaMeasure_eq_withDensity_restrict_Ioi (N_i : ℝ) R,
    ← withDensity_smul' (ENNReal.ofReal c0) (gammaPDF (N_i : ℝ) R) ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with φ hφ
  have hφ0 : 0 < φ := hφ
  simp only [Pi.smul_apply, smul_eq_mul, gammaPDF_of_nonneg hφ0.le,
    ← ENNReal.ofReal_mul hc0_pos.le]; congr 1
  rw [zanidmAugmentedJointFactored_def]
  have hcell : ∀ j : Fin d,
      zanidmCategoryJointDensity (α j) (ζ j) φ (y j) (lam j) (z j) =
        baseFactor j * Real.exp (-(lam j * φ)) := by
    intro j
    rw [zanidmCategoryJointDensity_def]
    rcases eq_or_lt_of_le (hlam_nn j) with h0 | hpos
    · have h0' : lam j = 0 := h0.symm
      have hz0 : z j = false := (hz j).mp h0'
      have hy0 : y j = 0 := by
        by_contra hne
        exact (hcompat j hne).ne' h0'
      simp [baseFactor, h0', hz0, hy0]
    · have hzt : z j = true := by
        by_contra hnf
        have hzb : z j = false := Bool.eq_false_iff.mpr hnf
        exact hpos.ne' ((hz j).mpr hzb)
      have hexp : Real.exp (-(lam j * (1 + φ))) =
          Real.exp (-(lam j)) * Real.exp (-(lam j * φ)) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [baseFactor, hpos.ne', ↓reduceIte, hpos, hzt, hexp]
      ring
  have hR_eq : ∑ j : Fin d, lam j = R := rfl
  rw [Finset.prod_congr rfl (fun j _ ↦ hcell j), Finset.prod_mul_distrib,
    ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, hR_eq]
  dsimp [c0]
  field_simp [(Real.rpow_pos_of_pos hR (N_i : ℝ)).ne', (Real.Gamma_pos_of_pos hN_pos).ne']

/-! ### Collapsed Gibbs marginalization, $(z_{ij}, \lambda_{ij})$ conditionals, and discrepancy -/

/-- Borel measurability of `zanidmCategoryJointDensity α ζ φ y · z`. -/
@[fun_prop]
theorem measurable_zanidmCategoryJointDensity (α : ℝ) (ζ : I) (φ : ℝ) (y : ℕ) (z : Bool) :
    Measurable (fun lam ↦ zanidmCategoryJointDensity α ζ φ y lam z) := by
  have heq : (fun lam ↦ zanidmCategoryJointDensity α ζ φ y lam z) = fun lam ↦
      ({(0 : ℝ)} : Set ℝ).indicator
        (fun _ ↦ if y = 0 ∧ z = false then (ζ : ℝ) else 0) lam +
        (Ioi (0 : ℝ)).indicator (fun lam ↦ if z then
          (1 - (ζ : ℝ)) * lam ^ ((y : ℝ) + α - 1) * Real.exp (-(lam * (1 + φ))) /
            Real.Gamma α
          else 0) lam := by
    ext lam
    rcases lt_trichotomy lam 0 with hlt | rfl | hgt
    · simp [zanidmCategoryJointDensity_def, hlt.ne, not_lt.mpr hlt.le]
    · simp [zanidmCategoryJointDensity_def]
    · simp [zanidmCategoryJointDensity_def, hgt.ne', hgt]
  rw [heq]
  refine Measurable.add (Measurable.indicator measurable_const (measurableSet_singleton _)) ?_
  refine Measurable.indicator ?_ measurableSet_Ioi
  cases z
  · simp
  · simpa using (((measurable_const.mul (measurable_id.pow_const _)).mul
      (measurable_id.mul_const _).neg.exp).div_const _)

/-- Nonnegativity of `zanidmCategoryJointDensity α ζ φ y lam z` whenever `0 < α`. -/
theorem zanidmCategoryJointDensity_nonneg {α : ℝ} (hα : 0 < α) (ζ : I) (φ : ℝ) (y : ℕ)
    (lam : ℝ) (z : Bool) : 0 ≤ zanidmCategoryJointDensity α ζ φ y lam z := by
  rw [zanidmCategoryJointDensity_def]
  split_ifs
  · exact ζ.2.1
  · exact le_rfl
  · refine div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ζ.2.2)
      (Real.rpow_nonneg (le_of_lt ‹0 < lam›) _)) (Real.exp_pos _).le)
      (Real.Gamma_pos_of_pos hα).le
  · exact le_rfl
  · exact le_rfl

/-- Marginalizing `zanidmCategoryJointDensity` over $\lambda \in \{0\} \cup (0, \infty)$ with
respect to `zeroPlusLebIoi` recovers
$\mathbf{1}_0(y)(1 - z)\zeta + z(1 - \zeta)(1 + \phi)^{-(y + \alpha)} \Gamma(y + \alpha) /
\Gamma(\alpha)$ (`00__main_arXiv.tex` L846–847, L1559–1563 with $\mathbf{1}_0(y)$ restored). -/
theorem lintegral_zanidmCategoryJointDensity_zeroPlusLebIoi {α : ℝ} (hα : 0 < α) (ζ : I)
    {φ : ℝ} (hφ1 : 0 < 1 + φ) (y : ℕ) (z : Bool) :
    ∫⁻ lam, ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y lam z) ∂zeroPlusLebIoi =
      ENNReal.ofReal
        (if z then (1 - (ζ : ℝ)) * (1 + φ) ^ (-((y : ℝ) + α)) *
            Real.Gamma ((y : ℝ) + α) / Real.Gamma α
        else if y = 0 then (ζ : ℝ) else 0) := by
  rw [zeroPlusLebIoi_def, lintegral_add_measure, lintegral_dirac]
  cases z
  · have hzero : (fun lam ↦ ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y lam false)) =ᵐ[
        volume.restrict (Ioi 0)] fun _ ↦ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      have hpos : 0 < lam := hlam
      simp [zanidmCategoryJointDensity_def, hpos.ne', hpos]
    rw [lintegral_congr_ae hzero]
    by_cases hy : y = 0 <;> simp [zanidmCategoryJointDensity_def, hy]
  · have hdirac : ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y 0 true) = 0 := by
      simp [zanidmCategoryJointDensity_def]
    have hyα : 0 < (y : ℝ) + α := add_pos_of_nonneg_of_pos (Nat.cast_nonneg y) hα
    let c : ℝ := (1 - (ζ : ℝ)) / Real.Gamma α
    have hc_nn : 0 ≤ c := div_nonneg (sub_nonneg.mpr ζ.2.2) (Real.Gamma_pos_of_pos hα).le
    have hfun : (fun lam ↦ ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y lam true)) =ᵐ[
        volume.restrict (Ioi 0)] fun lam ↦
          ENNReal.ofReal c *
            ENNReal.ofReal (lam ^ (((y : ℝ) + α) - 1) * Real.exp (-((1 + φ) * lam))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      have hpos : 0 < lam := hlam
      rw [zanidmCategoryJointDensity_def, ite_eq_right_iff.mpr (fun h ↦ (hpos.ne' h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim)]
      simp only [↓reduceIte, ← ENNReal.ofReal_mul hc_nn]
      congr 1
      dsimp [c]
      rw [show (y : ℝ) + α - 1 = ((y : ℝ) + α) - 1 by ring, mul_comm lam (1 + φ)]
      ring
    have hint : IntegrableOn
        (fun lam : ℝ ↦ lam ^ (((y : ℝ) + α) - 1) * Real.exp (-((1 + φ) * lam))) (Ioi 0) := by
      have hG : (1 + φ) ^ ((y : ℝ) + α) / Real.Gamma ((y : ℝ) + α) ≠ 0 :=
        (div_pos (Real.rpow_pos_of_pos hφ1 _) (Real.Gamma_pos_of_pos hyα)).ne'
      have _ : IsProbabilityMeasure (gammaMeasure ((y : ℝ) + α) (1 + φ)) :=
        isProbabilityMeasure_gammaMeasure hyα hφ1
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gammaMeasure ((y : ℝ) + α) (1 + φ)) :=
        integrable_const _
      rw [integrable_gammaMeasure_iff_integrableOn_Ioi hyα hφ1] at h1
      have h2 := h1.const_mul ((1 + φ) ^ ((y : ℝ) + α) / Real.Gamma ((y : ℝ) + α))⁻¹
      refine Integrable.congr h2 (ae_of_all _ fun lam ↦ ?_)
      simp only [smul_eq_mul, mul_one]
      field_simp [hG]
    have hval : ∫ lam in Ioi 0, lam ^ (((y : ℝ) + α) - 1) * Real.exp (-((1 + φ) * lam)) =
        (1 + φ) ^ (-((y : ℝ) + α)) * Real.Gamma ((y : ℝ) + α) := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hyα hφ1, one_div, Real.inv_rpow hφ1.le,
        ← Real.rpow_neg hφ1.le]
    have hlint : ∫⁻ lam in Ioi 0,
        ENNReal.ofReal (lam ^ (((y : ℝ) + α) - 1) * Real.exp (-((1 + φ) * lam))) =
        ENNReal.ofReal ((1 + φ) ^ (-((y : ℝ) + α)) * Real.Gamma ((y : ℝ) + α)) := by
      rw [← hval]
      refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hlam) _) (Real.exp_pos _).le
    have hm : Measurable (fun lam : ℝ ↦
        ENNReal.ofReal (lam ^ (((y : ℝ) + α) - 1) * Real.exp (-((1 + φ) * lam)))) := by
      fun_prop
    rw [hdirac, zero_add, lintegral_congr_ae hfun, lintegral_const_mul _ hm, hlint,
      ← ENNReal.ofReal_mul hc_nn]
    congr 1; dsimp [c]; ring

/-- **Source discrepancy witness for Section 4.2 (L837–847) and Supp. Mat. S.B (L1549–1563)**:
the printed proportionality $p(z_{ij} \mid y_{ij}, \phi_i) \propto (1 - z_{ij})\zeta_j +
z_{ij}(1 - \zeta_j) (1 + \phi_i)^{-(y_{ij} + \alpha_j)} \Gamma(y_{ij} +
\alpha_j)/\Gamma(\alpha_j)$ omits the structural-zero factor $\mathbf{1}_0(y_{ij})$ on
$(1 - z_{ij})\zeta_j$. At $y = 1, \zeta = 1/2, \alpha = 1, \phi = 0$, the printed formula gives
positive mass $1/2$ to $z = \mathrm{false}$, so its normalization does not equal
$\delta_{\mathrm{true}}$. -/
theorem zanidm_collapsedZ_ungated_pos_witness :
    let ζ : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let α : ℝ := 1
    let φ : ℝ := 0
    let y : ℕ := 1
    let printedWeight : Bool → ℝ := fun z ↦
      (if z then 0 else (ζ : ℝ)) +
        (if z then (1 - (ζ : ℝ)) * (1 + φ) ^ (-((y : ℝ) + α)) *
          Real.Gamma ((y : ℝ) + α) / Real.Gamma α else 0)
    0 < printedWeight false ∧
      normalizedDensityMeasure (Measure.dirac true + Measure.dirac false)
          (fun b ↦ ENNReal.ofReal (printedWeight b)) ≠
        Measure.dirac true := by
  intro ζ α φ y printedWeight
  have hfalse : printedWeight false = 1 / 2 := by
    dsimp [printedWeight, ζ]; norm_num
  have htrue : printedWeight true = 1 / 2 := by
    dsimp [printedWeight, ζ, α, φ, y]
    simp [Real.Gamma_one]; norm_num
  refine ⟨by rw [hfalse]; norm_num, fun heq ↦ ?_⟩
  have hsing := congrArg (fun μ : Measure Bool ↦ μ {false}) heq
  rw [normalizedDensityMeasure_def, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
    withDensity_add_measure, dirac_withDensity, dirac_withDensity] at hsing
  simp only [hfalse, htrue] at hsing
  have h12 : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [h12, inv_one, one_smul, add_apply, smul_apply, smul_apply] at hsing
  simp at hsing

/-- Collapsed conditional Bernoulli probability for $(z_{ij} \mid y_{ij} = 0, \phi_i)$ in
`\label{eq:zanidm_z_update}` (`00__main_arXiv.tex` L853–861). -/
def zanidmLatentZProb (α : ℝ) (ζ_j : I) (φ_i : ℝ) : ℝ :=
  (1 - (ζ_j : ℝ)) * (1 + φ_i) ^ (-α) /
    ((ζ_j : ℝ) + (1 - (ζ_j : ℝ)) * (1 + φ_i) ^ (-α))

/-- Definitional unfolding of `zanidmLatentZProb`. -/
theorem zanidmLatentZProb_def (α : ℝ) (ζ_j : I) (φ_i : ℝ) :
    zanidmLatentZProb α ζ_j φ_i =
      (1 - (ζ_j : ℝ)) * (1 + φ_i) ^ (-α) /
        ((ζ_j : ℝ) + (1 - (ζ_j : ℝ)) * (1 + φ_i) ^ (-α)) := (rfl)

/-- The denominator $\zeta_j + (1 - \zeta_j)(1 + \phi_i)^{-\alpha}$ of `zanidmLatentZProb` is
strictly positive whenever $0 < 1 + \phi_i$ and $\zeta_j \in [0, 1]$. -/
theorem zanidmLatentZProb_denom_pos (α : ℝ) (ζ_j : I) {φ_i : ℝ} (hφ1 : 0 < 1 + φ_i) :
    0 < (ζ_j : ℝ) + (1 - (ζ_j : ℝ)) * (1 + φ_i) ^ (-α) := by
  have hrp : 0 < (1 + φ_i) ^ (-α) := Real.rpow_pos_of_pos hφ1 _
  have h0 : 0 ≤ (ζ_j : ℝ) := ζ_j.2.1
  by_cases hhalf : (ζ_j : ℝ) ≤ 1 / 2
  · linarith [mul_pos (show 0 < 1 - (ζ_j : ℝ) by linarith) hrp]
  · push Not at hhalf; linarith [mul_nonneg (sub_nonneg.mpr ζ_j.2.2) hrp.le]

/-- `zanidmLatentZProb α ζ_j φ_i` lies in $[0, 1]$ whenever $0 < 1 + \phi_i$. -/
theorem zanidmLatentZProb_mem_Icc (α : ℝ) (ζ_j : I) {φ_i : ℝ} (hφ1 : 0 < 1 + φ_i) :
    zanidmLatentZProb α ζ_j φ_i ∈ Icc (0 : ℝ) 1 := by
  rw [zanidmLatentZProb_def]
  have hden := zanidmLatentZProb_denom_pos α ζ_j hφ1
  have hnum : 0 ≤ (1 - (ζ_j : ℝ)) * (1 + φ_i) ^ (-α) :=
    mul_nonneg (sub_nonneg.mpr ζ_j.2.2) (Real.rpow_pos_of_pos hφ1 _).le
  exact ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr (by linarith [ζ_j.2.1])⟩

/-- **Collapsed conditional update of $z_{ij}$** (`\label{eq:zanidm_z_update}`,
`00__main_arXiv.tex` L853–861): integrating out $\lambda_{ij}$ against `zeroPlusLebIoi` from
`zanidmCategoryJointDensity` and normalizing over `{true, false}` yields
$\mathrm{Bernoulli}[\mathrm{zanidmLatentZProb}\,\alpha\,\zeta_j\,\phi_i]$ when $y_{ij} = 0$, and
$\delta_{\mathrm{true}}$ when $y_{ij} \neq 0$. -/
theorem normalizedDensityMeasure_zanidmLatentZ_eq_ite {α : ℝ} (hα : 0 < α) {ζ_j : I}
    (hζ1 : (ζ_j : ℝ) < 1) {φ_i : ℝ} (hφ1 : 0 < 1 + φ_i) (y_ij : ℕ) :
    normalizedDensityMeasure (Measure.dirac true + Measure.dirac false)
        (fun b : Bool ↦ ∫⁻ lam, ENNReal.ofReal
          (zanidmCategoryJointDensity α ζ_j φ_i y_ij lam b) ∂zeroPlusLebIoi) =
      if y_ij = 0 then
        bernoulliMeasure true false
          ⟨zanidmLatentZProb α ζ_j φ_i, zanidmLatentZProb_mem_Icc α ζ_j hφ1⟩
      else Measure.dirac true := by
  have heq : (fun b : Bool ↦ ∫⁻ lam, ENNReal.ofReal
      (zanidmCategoryJointDensity α ζ_j φ_i y_ij lam b) ∂zeroPlusLebIoi) =
      fun b : Bool ↦ ENNReal.ofReal
        (if b then (1 - (ζ_j : ℝ)) * (1 + φ_i) ^ (-((y_ij : ℝ) + α)) *
            Real.Gamma ((y_ij : ℝ) + α) / Real.Gamma α
        else if y_ij = 0 then (ζ_j : ℝ) else 0) :=
    funext fun b ↦ lintegral_zanidmCategoryJointDensity_zeroPlusLebIoi hα ζ_j hφ1 y_ij b
  rw [heq]
  by_cases hy : y_ij = 0
  · subst hy
    simp only [Nat.cast_zero, zero_add, mul_div_assoc,
      div_self (Real.Gamma_pos_of_pos hα).ne', mul_one, ↓reduceIte]
    let D : ℝ := (ζ_j : ℝ) + (1 - (ζ_j : ℝ)) * (1 + φ_i) ^ (-α)
    have hD : 0 < D := zanidmLatentZProb_denom_pos α ζ_j hφ1
    refine normalizedDensityMeasure_eq_of_withDensity_eq_smul
      (ENNReal.ofReal_pos.mpr hD).ne' ENNReal.ofReal_ne_top ?_
    have hfalse : ENNReal.ofReal (ζ_j : ℝ) =
        ENNReal.ofReal D * ENNReal.ofReal (1 - zanidmLatentZProb α ζ_j φ_i) := by
      rw [← ENNReal.ofReal_mul hD.le, zanidmLatentZProb_def, mul_sub, mul_one,
        mul_div_cancel₀ _ hD.ne']; congr 1; dsimp [D]; ring
    have htrue : ENNReal.ofReal ((1 - (ζ_j : ℝ)) * (1 + φ_i) ^ (-α)) =
        ENNReal.ofReal D * ENNReal.ofReal (zanidmLatentZProb α ζ_j φ_i) := by
      rw [← ENNReal.ofReal_mul hD.le, zanidmLatentZProb_def, mul_div_cancel₀ _ hD.ne']
    apply Measure.ext_of_singleton; rintro (_ | _) <;>
      rw [withDensity_add_measure, dirac_withDensity, dirac_withDensity, bernoulliMeasure_def]
    · simpa [← ENNReal.ofReal_coe_nnreal] using hfalse
    · simpa [← ENNReal.ofReal_coe_nnreal] using htrue
  · rw [ite_eq_right_iff.mpr fun h0 ↦ (hy h0).elim]
    let w : ℝ := (1 - (ζ_j : ℝ)) * (1 + φ_i) ^ (-((y_ij : ℝ) + α)) *
      Real.Gamma ((y_ij : ℝ) + α) / Real.Gamma α
    have hw_pos : 0 < w := div_pos (mul_pos (mul_pos (sub_pos.mpr hζ1)
      (Real.rpow_pos_of_pos hφ1 _))
      (Real.Gamma_pos_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα)))
      (Real.Gamma_pos_of_pos hα)
    refine normalizedDensityMeasure_eq_of_withDensity_eq_smul
      (ENNReal.ofReal_pos.mpr hw_pos).ne' ENNReal.ofReal_ne_top ?_
    rw [withDensity_add_measure, dirac_withDensity, dirac_withDensity]
    simp [hy, w]

/-- **Full conditional update of $\lambda_{ij}$** (`\label{eq:zanidm_lambda_update}`,
`00__main_arXiv.tex` L863–868, L1568–1571): under $0 < \zeta_j < 1$, $0 < \alpha$,
$0 < 1 + \phi_i$, and structural-zero compatibility ($y_{ij} \neq 0 \Rightarrow z_{ij} =
\mathrm{true}$), normalizing `zanidmCategoryJointDensity` in $\lambda$ against `zeroPlusLebIoi`
yields $\mathrm{Gamma}[\alpha + y_{ij}, 1 + \phi_i]$ when $z_{ij} = \mathrm{true}$ and
$\delta_0$ when $z_{ij} = \mathrm{false}$. -/
theorem normalizedDensityMeasure_zanidmLambda_eq_ite {α : ℝ} (hα : 0 < α) {ζ_j : I}
    (hζ0 : 0 < (ζ_j : ℝ)) (hζ1 : (ζ_j : ℝ) < 1) {φ_i : ℝ} (hφ1 : 0 < 1 + φ_i) {y_ij : ℕ}
    {z_ij : Bool} (hcompat : y_ij ≠ 0 → z_ij = true) :
    normalizedDensityMeasure zeroPlusLebIoi
        (fun lam ↦ ENNReal.ofReal (zanidmCategoryJointDensity α ζ_j φ_i y_ij lam z_ij)) =
      if z_ij then gammaMeasure (α + (y_ij : ℝ)) (1 + φ_i) else Measure.dirac 0 := by
  have hm : Measurable (fun lam ↦
      ENNReal.ofReal (zanidmCategoryJointDensity α ζ_j φ_i y_ij lam z_ij)) :=
    ENNReal.measurable_ofReal.comp (measurable_zanidmCategoryJointDensity α ζ_j φ_i y_ij z_ij)
  cases z_ij
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hy0 : y_ij = 0 := by
      by_contra hne
      exact Bool.noConfusion (hcompat hne)
    subst hy0
    refine normalizedDensityMeasure_eq_of_withDensity_eq_smul
      (ENNReal.ofReal_pos.mpr hζ0).ne' ENNReal.ofReal_ne_top ?_
    rw [zeroPlusLebIoi_def, withDensity_add_measure, dirac_withDensity]
    have hzero : (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun lam ↦ ENNReal.ofReal (zanidmCategoryJointDensity α ζ_j φ_i 0 lam false)) = 0 := by
      rw [withDensity_eq_zero_iff hm.aemeasurable]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      have hpos : 0 < lam := hlam
      simp [zanidmCategoryJointDensity_def, hpos.ne', hpos]
    rw [hzero, add_zero]
    simp [zanidmCategoryJointDensity_def]
  · simp only [↓reduceIte]
    have hyα : 0 < α + (y_ij : ℝ) := add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg _)
    have _ : IsProbabilityMeasure (gammaMeasure (α + (y_ij : ℝ)) (1 + φ_i)) :=
      isProbabilityMeasure_gammaMeasure hyα hφ1
    let cReal : ℝ := (1 - (ζ_j : ℝ)) * Real.Gamma (α + (y_ij : ℝ)) /
      (Real.Gamma α * (1 + φ_i) ^ (α + (y_ij : ℝ)))
    have hc_pos : 0 < cReal := div_pos (mul_pos (sub_pos.mpr hζ1) (Real.Gamma_pos_of_pos hyα))
      (mul_pos (Real.Gamma_pos_of_pos hα) (Real.rpow_pos_of_pos hφ1 _))
    refine normalizedDensityMeasure_eq_of_withDensity_eq_smul
      (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top ?_
    rw [zeroPlusLebIoi_def, withDensity_add_measure, dirac_withDensity,
      gammaMeasure_eq_withDensity_restrict_Ioi (α + (y_ij : ℝ)) (1 + φ_i),
      ← withDensity_smul' (ENNReal.ofReal cReal) (gammaPDF (α + (y_ij : ℝ)) (1 + φ_i))
        ENNReal.ofReal_ne_top]
    have hdirac : ENNReal.ofReal (zanidmCategoryJointDensity α ζ_j φ_i y_ij 0 true) = 0 := by
      simp [zanidmCategoryJointDensity_def]
    rw [hdirac, zero_smul, zero_add]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    have hpos : 0 < lam := hlam
    simp only [Pi.smul_apply, smul_eq_mul, gammaPDF_of_nonneg hpos.le,
      zanidmCategoryJointDensity_def, hpos.ne', ↓reduceIte, hpos, ← ENNReal.ofReal_mul hc_pos.le]
    congr 1
    rw [add_comm (y_ij : ℝ) α, mul_comm lam (1 + φ_i)]
    dsimp [cReal]
    field_simp [(Real.Gamma_pos_of_pos hyα).ne', (Real.Gamma_pos_of_pos hα).ne',
      (Real.rpow_pos_of_pos hφ1 _).ne']

/-- Joint-distribution soundness of the collapsed Gibbs update: drawing $z \sim
p(z \mid y, \phi)$ from `normalizedDensityMeasure_zanidmLatentZ_eq_ite` followed by
$\lambda \sim p(\lambda \mid y, z, \phi)$ from `normalizedDensityMeasure_zanidmLambda_eq_ite`
produces the exact joint posterior normalization of `zanidmCategoryJointDensity` on
$\{0, 1\} \times \mathbb{R}$ against `(Measure.dirac true + Measure.dirac false).prod
zeroPlusLebIoi`. -/
theorem zanidmCollapsedGibbs_bind_eq_joint {α : ℝ} (hα : 0 < α) (ζ : I) {φ : ℝ}
    (hφ1 : 0 < 1 + φ) (y : ℕ) :
    (normalizedDensityMeasure (Measure.dirac true + Measure.dirac false)
          (fun b : Bool ↦ ∫⁻ lam, ENNReal.ofReal
            (zanidmCategoryJointDensity α ζ φ y lam b) ∂zeroPlusLebIoi)).bind
        (fun b ↦ (normalizedDensityMeasure zeroPlusLebIoi
          (fun lam ↦ ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y lam b))).map
            (fun lam ↦ (b, lam))) =
      normalizedDensityMeasure ((Measure.dirac true + Measure.dirac false).prod zeroPlusLebIoi)
        (fun p : Bool × ℝ ↦ ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y p.2 p.1)) := by
  let μB : Measure Bool := Measure.dirac true + Measure.dirac false
  let πZ : Bool → ℝ≥0∞ := fun b ↦
    ∫⁻ lam, ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y lam b) ∂zeroPlusLebIoi
  let joint : Bool × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y p.2 p.1)
  let condMap : Bool → Measure (Bool × ℝ) := fun b ↦
    (normalizedDensityMeasure zeroPlusLebIoi
      (fun lam ↦ ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y lam b))).map
        (fun lam ↦ (b, lam))
  have hjoint_meas : Measurable joint := by
    have heq : joint = fun p : Bool × ℝ ↦
        if p.1 then ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y p.2 true)
        else ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y p.2 false) := by
      ext p; cases hp : p.1 <;> simp [joint, hp]
    rw [heq]
    exact Measurable.ite (measurable_fst (measurableSet_singleton true))
      ((ENNReal.measurable_ofReal.comp (measurable_zanidmCategoryJointDensity α ζ φ y true)).comp
        measurable_snd)
      ((ENNReal.measurable_ofReal.comp (measurable_zanidmCategoryJointDensity α ζ φ y false)).comp
        measurable_snd)
  have hz_meas : Measurable πZ := measurable_of_countable _
  have hcond_meas : Measurable condMap := measurable_of_countable _
  have hprod_tot : ∫⁻ p : Bool × ℝ, joint p ∂(μB.prod zeroPlusLebIoi) = πZ true + πZ false := by
    rw [lintegral_prod _ hjoint_meas.aemeasurable, lintegral_add_measure, lintegral_dirac,
      lintegral_dirac]
  have hB_tot : ∫⁻ b : Bool, πZ b ∂μB = πZ true + πZ false := by
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
  have hslice : ∀ (b : Bool) (s : Set (Bool × ℝ)), MeasurableSet s →
      (∫⁻ lam in (fun lam : ℝ ↦ (b, lam)) ⁻¹' s,
        ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y lam b) ∂zeroPlusLebIoi) =
      πZ b * condMap b s := by
    intro b s hs
    have hmk : Measurable (fun lam : ℝ ↦ (b, lam)) := measurable_const.prodMk measurable_id
    have hs_pre : MeasurableSet ((fun lam : ℝ ↦ (b, lam)) ⁻¹' s) := hs.preimage hmk
    dsimp only [condMap]
    rw [Measure.map_apply hmk hs, normalizedDensityMeasure_apply _ _ hs_pre]
    have hπb_top : πZ b ≠ ⊤ := by
      dsimp [πZ]
      rw [lintegral_zanidmCategoryJointDensity_zeroPlusLebIoi hα ζ hφ1 y b]
      exact ENNReal.ofReal_ne_top
    by_cases hπb0 : πZ b = 0
    · rw [hπb0, zero_mul]
      have hsub : ∫⁻ lam in (fun lam : ℝ ↦ (b, lam)) ⁻¹' s,
          ENNReal.ofReal (zanidmCategoryJointDensity α ζ φ y lam b) ∂zeroPlusLebIoi ≤ πZ b :=
        setLIntegral_le_lintegral _ _
      rw [hπb0] at hsub
      exact le_antisymm hsub bot_le
    · rw [← mul_assoc, ENNReal.mul_inv_cancel hπb0 hπb_top, one_mul]
  ext s hs
  have hs_meas : Measurable (fun b : Bool ↦ condMap b s) := measurable_of_countable _
  have hlhs : ((normalizedDensityMeasure μB πZ).bind condMap) s =
      (πZ true + πZ false)⁻¹ * (πZ true * condMap true s + πZ false * condMap false s) := by
    rw [Measure.bind_apply hs hcond_meas.aemeasurable, normalizedDensityMeasure_def,
      lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul μB hz_meas hs_meas,
      hB_tot, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    rfl
  have hrhs : normalizedDensityMeasure (μB.prod zeroPlusLebIoi) joint s =
      (πZ true + πZ false)⁻¹ * (πZ true * condMap true s + πZ false * condMap false s) := by
    rw [normalizedDensityMeasure_apply _ _ hs, hprod_tot, ← lintegral_indicator hs,
      lintegral_prod _ (hjoint_meas.indicator hs).aemeasurable, lintegral_add_measure,
      lintegral_dirac, lintegral_dirac]
    congr 1
    have hterm : ∀ b : Bool,
        (∫⁻ lam : ℝ, s.indicator joint (b, lam) ∂zeroPlusLebIoi) = πZ b * condMap b s := fun b ↦ by
      have hmk : Measurable (fun lam : ℝ ↦ (b, lam)) := measurable_const.prodMk measurable_id
      have hs_pre : MeasurableSet ((fun lam : ℝ ↦ (b, lam)) ⁻¹' s) := hs.preimage hmk
      rw [← hslice b s hs, ← lintegral_indicator hs_pre]
      congr 1
    rw [hterm true, hterm false]
  rw [hlhs, hrhs]

/-! ### Sample factorization, $\zeta_j$ conjugate posterior, and $\alpha_j$ target -/

/-- Sufficient statistic $\sum_{i : \lambda_{ij} > 0} \log \lambda_{ij}$ appearing in the
full conditionals of $\alpha_j$ and $\beta_j = \log \alpha_j$
(`\label{eq:alpha_j_full_conditional}`, `00__main_arXiv.tex` L888, L896, L906). -/
def activeLogLamSum {n d : ℕ} (lam : Fin n → Fin d → ℝ) (j : Fin d) : ℝ :=
  ∑ i : Fin n, if 0 < lam i j then Real.log (lam i j) else 0

/-- Definitional unfolding of `activeLogLamSum`. -/
theorem activeLogLamSum_def {n d : ℕ} (lam : Fin n → Fin d → ℝ) (j : Fin d) :
    activeLogLamSum lam j = ∑ i : Fin n, if 0 < lam i j then Real.log (lam i j) else 0 := (rfl)

/-- **Sample augmented likelihood factorization** (`00__main_arXiv.tex` L873–889): under
$\lambda_{ij} \ge 0$, $\lambda_{ij} = 0 \leftrightarrow z_{ij} = \mathrm{false}$,
$y_{ij} \neq 0 \Rightarrow \lambda_{ij} > 0$, and $\alpha_j > 0$, the product over
$i = 1, \dots, n$ and $j = 1, \dots, d$ factors across categories into the $\zeta_j$ Beta kernel,
the $\alpha_j$ likelihood $\Gamma(\alpha_j)^{-t_j} \exp(\alpha_j \sum_{i : \lambda_{ij} > 0}
\log \lambda_{ij})$, and an $(\alpha_j, \zeta_j)$-free latent-intensity factor. -/
theorem zanidmSampleLikelihood_eq_prod_alpha_zeta {n d : ℕ} (α : Fin d → ℝ) (ζ : Fin d → I)
    (φ : Fin n → ℝ) (y : Fin n → Fin d → ℕ) (lam : Fin n → Fin d → ℝ)
    (z : Fin n → Fin d → Bool) (hlam_nn : ∀ i j, 0 ≤ lam i j)
    (hz : ∀ i j, lam i j = 0 ↔ z i j = false) (hcompat : ∀ i j, y i j ≠ 0 → 0 < lam i j) :
    (∏ i : Fin n, ∏ j : Fin d,
      zanidmCategoryJointDensity (α j) (ζ j) (φ i) (y i j) (lam i j) (z i j)) =
      ∏ j : Fin d,
        ((ζ j : ℝ) ^ (n - activeCountStat z j) * (1 - (ζ j : ℝ)) ^ (activeCountStat z j) *
          (Real.Gamma (α j))⁻¹ ^ (activeCountStat z j) *
          Real.exp (α j * activeLogLamSum lam j) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ z i j = true),
            (lam i j) ^ ((y i j : ℝ) - 1) * Real.exp (-(lam i j * (1 + φ i)))) := by
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ z i j = true
  have hfalse_part : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬z i j = true),
      zanidmCategoryJointDensity (α j) (ζ j) (φ i) (y i j) (lam i j) (z i j) = (ζ j : ℝ) := by
    intro i hi
    have hnf : ¬z i j = true := (Finset.mem_filter.mp hi).2
    have hzb : z i j = false := Bool.eq_false_iff.mpr hnf
    have h0 : lam i j = 0 := (hz i j).mpr hzb
    have hy0 : y i j = 0 := by
      by_contra hne
      exact (hcompat i j hne).ne' h0
    simp [zanidmCategoryJointDensity_def, h0, hy0, hzb]
  have htrue_part : ∀ i ∈ S,
      zanidmCategoryJointDensity (α j) (ζ j) (φ i) (y i j) (lam i j) (z i j) =
        ((1 - (ζ j : ℝ)) * (Real.Gamma (α j))⁻¹ * Real.exp (α j * Real.log (lam i j))) *
          ((lam i j) ^ ((y i j : ℝ) - 1) * Real.exp (-(lam i j * (1 + φ i)))) := by
    intro i hi
    have hzt : z i j = true := (Finset.mem_filter.mp hi).2
    have hne0 : lam i j ≠ 0 := by
      intro h0
      have hzb := (hz i j).mp h0
      rw [hzt] at hzb
      exact Bool.noConfusion hzb
    have hpos : 0 < lam i j := lt_of_le_of_ne (hlam_nn i j) hne0.symm
    have hrp : (lam i j) ^ ((y i j : ℝ) + α j - 1) =
        (lam i j) ^ ((y i j : ℝ) - 1) * Real.exp (α j * Real.log (lam i j)) := by
      rw [show (y i j : ℝ) + α j - 1 = ((y i j : ℝ) - 1) + α j by ring, Real.rpow_add hpos]
      nth_rw 2 [Real.rpow_def_of_pos hpos]
      rw [mul_comm (Real.log (lam i j)) (α j)]
    rw [zanidmCategoryJointDensity_def, ite_eq_right_iff.mpr (fun h ↦ (hne0 h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim)]
    simp only [hzt, ↓reduceIte]
    rw [hrp]
    ring
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ z i j = true)]
  have hS_prod :
      (∏ i ∈ S, zanidmCategoryJointDensity (α j) (ζ j) (φ i) (y i j) (lam i j) (z i j)) =
        (1 - (ζ j : ℝ)) ^ (activeCountStat z j) * (Real.Gamma (α j))⁻¹ ^ (activeCountStat z j) *
          Real.exp (α j * activeLogLamSum lam j) *
          ∏ i ∈ S, (lam i j) ^ ((y i j : ℝ) - 1) * Real.exp (-(lam i j * (1 + φ i))) := by
    rw [Finset.prod_congr rfl htrue_part, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, ← Real.exp_sum,
      ← Finset.mul_sum]
    have hcardS : S.card = activeCountStat z j := by
      dsimp [S]
      rw [activeCountStat_def, Finset.card_filter]
    have hlogsum : (∑ i ∈ S, Real.log (lam i j)) = activeLogLamSum lam j := by
      rw [activeLogLamSum_def, ← Finset.sum_filter (p := fun i : Fin n ↦ 0 < lam i j)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hzt
        have hne : lam i j ≠ 0 := fun h0 ↦ Bool.noConfusion (hzt ▸ (hz i j).mp h0)
        exact lt_of_le_of_ne (hlam_nn i j) hne.symm
      · intro hpos
        by_contra hnf
        have hzb : z i j = false := Bool.eq_false_iff.mpr hnf
        exact hpos.ne' ((hz i j).mpr hzb)
    rw [hcardS, hlogsum]
  have hSc_prod :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬z i j = true),
          zanidmCategoryJointDensity (α j) (ζ j) (φ i) (y i j) (lam i j) (z i j)) =
        (ζ j : ℝ) ^ (n - activeCountStat z j) := by
    rw [Finset.prod_congr rfl hfalse_part, Finset.prod_const]
    have hSc : Finset.univ.filter (fun i : Fin n ↦ ¬z i j = true) = Sᶜ := by ext i; simp [S]
    have hcardS : S.card = activeCountStat z j := by
      dsimp [S]; rw [activeCountStat_def, Finset.card_filter]
    have hadd := Finset.card_add_card_compl S
    rw [Fintype.card_fin, hcardS] at hadd
    rw [hSc, show Sᶜ.card = n - activeCountStat z j by omega]
  change (∏ i ∈ S, _) * (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬z i j = true), _) = _
  rw [hS_prod, hSc_prod]
  ring

/-- Category-$j$ full conditional posterior of $\zeta_j$ in $\mathrm{ZANIDM}$ under prior
$\mathrm{Beta}[a_j, b_j]$ (`\label{eq:posterior_zeta_zanidm}`, `00__main_arXiv.tex` L881–883). -/
theorem zanidmPosteriorZeta_eq_betaMeasure {n d : ℕ} {a b : Fin d → ℝ} (j : Fin d)
    (ha : 0 < a j) (hb : 0 < b j) (z : Fin n → Fin d → Bool) :
    normalizedDensityMeasure (betaMeasure (a j) (b j))
        (fun x ↦ ENNReal.ofReal
          (if x ∈ Ioo (0 : ℝ) 1 then
            x ^ (n - activeCountStat z j) * (1 - x) ^ (activeCountStat z j)
          else 0)) =
      betaMeasure ((n : ℝ) - (activeCountStat z j : ℝ) + a j)
        ((activeCountStat z j : ℝ) + b j) :=
  zanimPosteriorZeta_eq_betaMeasure j ha hb z

/-- **Prior--likelihood identification for $\alpha_j$** (`\label{eq:target_alpha_da_ptn}`,
`00__main_arXiv.tex` L892–897): normalizing the likelihood factor $\Gamma(\alpha)^{-t}
\exp(\alpha S)$ against a $\mathrm{Gamma}[c, d_{\mathrm{rate}}]$ prior coincides with normalizing
`alphaTargetKernel c d_rate S t` against Lebesgue measure on $\mathbb{R}$. -/
theorem zanidmPosteriorAlpha_eq_normalized_alphaTargetKernel {c d_rate : ℝ} (hc : 0 < c)
    (hd : 0 < d_rate) (sumLogLam : ℝ) (t : ℕ) :
    normalizedDensityMeasure (gammaMeasure c d_rate)
        (fun α ↦ ENNReal.ofReal ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam))) =
      normalizedDensityMeasure volume
        (fun α ↦ ENNReal.ofReal (alphaTargetKernel c d_rate sumLogLam t α)) := by
  let kReal : ℝ := (d_rate ^ c / Real.Gamma c)⁻¹
  have hk_pos : 0 < kReal := inv_pos.mpr
    (div_pos (Real.rpow_pos_of_pos hd _) (Real.Gamma_pos_of_pos hc))
  let q : ℝ → ℝ≥0∞ := fun α ↦ ENNReal.ofReal (alphaTargetKernel c d_rate sumLogLam t α)
  have hq_meas : Measurable q := ENNReal.measurable_ofReal.comp
    (measurable_alphaTargetKernel c d_rate sumLogLam t)
  have hp_meas : Measurable (fun α ↦
      ENNReal.ofReal ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam))) :=
    ENNReal.measurable_ofReal.comp
      (((Measurable.inv Real.measurable_Gamma).pow_const t).mul (measurable_id.mul_const _).exp)
  have hpdf_meas : Measurable (gammaPDF c d_rate) := by
    have heq : gammaPDF c d_rate = fun x ↦ ENNReal.ofReal
        (if x ∈ Ici (0 : ℝ) then
          d_rate ^ c / Real.Gamma c * x ^ (c - 1) * Real.exp (-(d_rate * x)) else 0) := by
      ext x; rw [gammaPDF_eq]; rfl
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
  rw [gammaMeasure_eq_withDensity_restrict_Ioi c d_rate, normalizedDensityMeasure_def,
    normalizedDensityMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ hpdf_meas hp_meas,
    ← withDensity_mul _ hpdf_meas hp_meas]
  have hae : (fun α ↦ gammaPDF c d_rate α *
        ENNReal.ofReal ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam))) =ᵐ[
        volume.restrict (Ioi 0)] fun α ↦ ENNReal.ofReal kReal⁻¹ * q α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    have hα0 : 0 < α := hα
    have hgam_nn : 0 ≤ d_rate ^ c / Real.Gamma c * α ^ (c - 1) * Real.exp (-(d_rate * α)) :=
      mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hd _).le
        (Real.Gamma_pos_of_pos hc).le) (Real.rpow_nonneg hα0.le _)) (Real.exp_pos _).le
    rw [gammaPDF_of_nonneg hα0.le, ← ENNReal.ofReal_mul hgam_nn,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hk_pos.le)]
    congr 1
    rw [alphaTargetKernel_apply, ite_eq_left_iff.mpr fun hnc ↦ (hnc hα0).elim]
    dsimp [kReal]
    rw [inv_inv, div_eq_mul_inv (α ^ (c - 1)), ← inv_pow,
      show d_rate ^ c / Real.Gamma c * α ^ (c - 1) * Real.exp (-(d_rate * α)) *
          ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam)) =
        d_rate ^ c / Real.Gamma c * (α ^ (c - 1) * (Real.Gamma α)⁻¹ ^ t *
          (Real.exp (-(d_rate * α)) * Real.exp (α * sumLogLam))) by ring,
      ← Real.exp_add,
      show -(d_rate * α) + α * sumLogLam = -α * (d_rate - sumLogLam) by ring]
  have hvol : (volume.restrict (Ioi (0 : ℝ))).withDensity q = volume.withDensity q := by
    have h1 : volume.withDensity q = (volume.restrict (Iic (0 : ℝ)) +
        volume.restrict (Ioi (0 : ℝ))).withDensity q := by
      rw [← Measure.restrict_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi,
        Measure.restrict_univ]
    rw [h1, withDensity_add_measure]
    have h0 : (volume.restrict (Iic (0 : ℝ))).withDensity q = 0 := by
      rw [withDensity_eq_zero_iff hq_meas.aemeasurable]
      filter_upwards [ae_restrict_mem measurableSet_Iic] with α hα
      simp [q, alphaTargetKernel_apply, not_lt.mpr hα]
    rw [h0, zero_add]
  have hlint_vol : ∫⁻ α, q α ∂(volume.restrict (Ioi 0)) = ∫⁻ α, q α := by
    rw [← setLIntegral_univ, ← withDensity_apply q MeasurableSet.univ, hvol,
      withDensity_apply q MeasurableSet.univ, setLIntegral_univ]
  have hmul_eq : gammaPDF c d_rate *
      (fun α ↦ ENNReal.ofReal ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam))) =
      fun α ↦ gammaPDF c d_rate α *
        ENNReal.ofReal ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam)) := rfl
  rw [hmul_eq, lintegral_congr_ae hae, lintegral_const_mul _ hq_meas, hlint_vol,
    withDensity_congr_ae hae, show (fun α ↦ ENNReal.ofReal kReal⁻¹ * q α) =
      ENNReal.ofReal kReal⁻¹ • q from rfl,
    withDensity_smul _ hq_meas, hvol, ENNReal.mul_inv
      (Or.inl (ENNReal.ofReal_pos.mpr (inv_pos.mpr hk_pos)).ne')
      (Or.inl ENNReal.ofReal_ne_top),
    smul_smul, mul_comm ((ENNReal.ofReal kReal⁻¹)⁻¹), mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (inv_pos.mpr hk_pos)).ne'
      ENNReal.ofReal_ne_top, mul_one]

/-- Super-exponential decay bound for $\Gamma(u)^{-1}$: for any $M \ge 0$, there exists
$C > 0$ such that $\Gamma(u)^{-1} \le C e^{-M u}$ for every $u > 0$. -/
theorem inv_Gamma_le_mul_exp_neg {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {u : ℝ}, 0 < u → (Real.Gamma u)⁻¹ ≤ C * Real.exp (-M * u) := by
  obtain ⟨B, hB, hC_le⟩ := exists_pos_hamuraCFactor_le
  obtain ⟨x_min, hx_mem, hx_min⟩ := Real.exists_isMinOn_Gamma_Ioi
  have hxg : 0 < Real.Gamma x_min := Real.Gamma_pos_of_pos (lt_trans zero_lt_one hx_mem.1)
  let R₀ : ℝ := max 1 (Real.exp (2 * (M + 1)))
  let C : ℝ := max B ((Real.Gamma x_min)⁻¹ * Real.exp (M * R₀))
  have hC : 0 < C := lt_of_lt_of_le hB (le_max_left _ _)
  refine ⟨C, hC, fun {u} hu ↦ ?_⟩
  by_cases hbig : R₀ ≤ u
  · have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hbig
    have hexp_le : Real.exp (2 * (M + 1)) ≤ u := le_trans (le_max_right _ _) hbig
    have hlog : 2 * (M + 1) ≤ Real.log u := by
      rw [← Real.log_exp (2 * (M + 1))]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hhalf : u / 2 ≤ u - 1 / 2 := by linarith
    have hmul_log : (M + 1) * u ≤ (u - 1 / 2) * Real.log u := by
      have hnonneg : 0 ≤ 2 * (M + 1) := by linarith
      calc (M + 1) * u = (u / 2) * (2 * (M + 1)) := by ring
        _ ≤ (u - 1 / 2) * Real.log u := mul_le_mul hhalf hlog hnonneg (by linarith)
    have hCF : hamuraCFactor 1 u ≤ B := hC_le 1 u
    rw [hamuraCFactor_apply, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨le_rfl, hu⟩).elim,
      Nat.cast_one, one_mul] at hCF
    have hG_pos : 0 < Real.Gamma u * Real.exp u :=
      mul_pos (Real.Gamma_pos_of_pos hu) (Real.exp_pos _)
    have h1 : u ^ (u - 1 / 2) ≤ B * (Real.Gamma u * Real.exp u) := (div_le_iff₀ hG_pos).mp hCF
    have h2 : (Real.Gamma u)⁻¹ ≤ B * Real.exp u / u ^ (u - 1 / 2) := by
      rw [inv_le_iff_one_le_mul₀ (Real.Gamma_pos_of_pos hu)]
      have hpos_p : 0 < u ^ (u - 1 / 2) := Real.rpow_pos_of_pos hu _
      calc (1 : ℝ) = u ^ (u - 1 / 2) / u ^ (u - 1 / 2) := (div_self hpos_p.ne').symm
        _ ≤ (B * (Real.Gamma u * Real.exp u)) / u ^ (u - 1 / 2) :=
          div_le_div_of_nonneg_right h1 hpos_p.le
        _ = (B * Real.exp u / u ^ (u - 1 / 2)) * Real.Gamma u := by ring
    have hpow_eq : u ^ (u - 1 / 2) = Real.exp ((u - 1 / 2) * Real.log u) := by
      rw [Real.rpow_def_of_pos hu, mul_comm]
    have h3 : B * Real.exp u / u ^ (u - 1 / 2) ≤ B * Real.exp (-M * u) := by
      rw [hpow_eq, mul_div_assoc, ← Real.exp_sub]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hB.le
    exact h2.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  · push Not at hbig
    have hGmin : (Real.Gamma u)⁻¹ ≤ (Real.Gamma x_min)⁻¹ := inv_anti₀ hxg (hx_min hu)
    have hMu : M * u ≤ M * R₀ := mul_le_mul_of_nonneg_left hbig.le hM
    have hre : (1 : ℝ) ≤ Real.exp (M * R₀) * Real.exp (-M * u) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (Real.Gamma u)⁻¹ ≤ (Real.Gamma x_min)⁻¹ * 1 := by rw [mul_one]; exact hGmin
      _ ≤ (Real.Gamma x_min)⁻¹ * (Real.exp (M * R₀) * Real.exp (-M * u)) :=
        mul_le_mul_of_nonneg_left hre (inv_nonneg.mpr hxg.le)
      _ = ((Real.Gamma x_min)⁻¹ * Real.exp (M * R₀)) * Real.exp (-M * u) := by ring
      _ ≤ C * Real.exp (-M * u) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma integrable_gammaPDFReal_local {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Integrable (gammaPDFReal c r) volume := by
  have _ : IsProbabilityMeasure (gammaMeasure c r) := isProbabilityMeasure_gammaMeasure hc hr
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gammaMeasure c r) := integrable_const _
  rw [integrable_gammaMeasure_iff hc hr] at h1
  simpa only [smul_eq_mul, mul_one] using h1

/-- Lebesgue integrability of `alphaTargetKernel c d_rate sumLogLam t` on $\mathbb{R}$ for
`0 < c` and `1 ≤ t` (and also when `t = 0` provided `sumLogLam < d_rate`). -/
theorem integrable_alphaTargetKernel {c d_rate sumLogLam : ℝ} (hc : 0 < c) {t : ℕ}
    (ht : 1 ≤ t ∨ sumLogLam < d_rate) :
    Integrable (alphaTargetKernel c d_rate sumLogLam t) volume := by
  rcases ht with ht1 | hdiff
  · let M : ℝ := |d_rate - sumLogLam| + 1
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    obtain ⟨C, hC, hinv⟩ := inv_Gamma_le_mul_exp_neg hM_nn
    let K : ℝ := Real.Gamma c * C ^ t
    have hK : 0 ≤ K := mul_nonneg (Real.Gamma_pos_of_pos hc).le (pow_nonneg hC.le t)
    refine Integrable.mono' ((integrable_gammaPDFReal_local hc one_pos).const_mul K)
      (measurable_alphaTargetKernel c d_rate sumLogLam t).aestronglyMeasurable
      (ae_of_all _ fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (alphaTargetKernel_nonneg c d_rate sumLogLam t α)]
    by_cases hα : 0 < α
    · rw [alphaTargetKernel_apply, ite_eq_left_iff.mpr fun hc0 ↦ (hc0 hα).elim, gammaPDFReal,
        ite_eq_left_iff.mpr fun hc0 ↦ (hc0 hα.le).elim, Real.one_rpow, one_mul, one_div]
      have hGinv : (Real.Gamma α)⁻¹ ^ t ≤ C ^ t * Real.exp (-(M * α)) := by
        have hpow : (Real.Gamma α)⁻¹ ^ t ≤ (C * Real.exp (-M * α)) ^ t :=
          pow_le_pow_left₀ (inv_nonneg.mpr (Real.Gamma_pos_of_pos hα).le) (hinv hα) t
        have hexp_pow : (Real.exp (-M * α)) ^ t ≤ Real.exp (-(M * α)) := by
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have ht_le : (1 : ℝ) ≤ t := by exact_mod_cast ht1
          have hMα : 0 ≤ M * α := mul_nonneg hM_nn hα.le
          nlinarith
        calc (Real.Gamma α)⁻¹ ^ t ≤ C ^ t * (Real.exp (-M * α)) ^ t := by
              simpa only [mul_pow] using hpow
          _ ≤ C ^ t * Real.exp (-(M * α)) :=
              mul_le_mul_of_nonneg_left hexp_pow (pow_nonneg hC.le t)
      have hexp_d : Real.exp (-α * (d_rate - sumLogLam)) ≤
          Real.exp (|d_rate - sumLogLam| * α) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -(d_rate - sumLogLam) ≤ |d_rate - sumLogLam| := neg_le_abs _
        nlinarith [mul_le_mul_of_nonneg_right h1 hα.le]
      have hprod : (Real.Gamma α)⁻¹ ^ t * Real.exp (-α * (d_rate - sumLogLam)) ≤
          C ^ t * Real.exp (-α) := by
        calc (Real.Gamma α)⁻¹ ^ t * Real.exp (-α * (d_rate - sumLogLam))
            ≤ (C ^ t * Real.exp (-(M * α))) * Real.exp (|d_rate - sumLogLam| * α) :=
              mul_le_mul hGinv hexp_d (Real.exp_pos _).le
                (mul_nonneg (pow_nonneg hC.le t) (Real.exp_pos _).le)
          _ = C ^ t * Real.exp (-α) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [M]; ring
      have hdiv_eq : α ^ (c - 1) / (Real.Gamma α) ^ t * Real.exp (-α * (d_rate - sumLogLam)) =
          α ^ (c - 1) * ((Real.Gamma α)⁻¹ ^ t * Real.exp (-α * (d_rate - sumLogLam))) := by
        rw [div_eq_mul_inv, inv_pow]; ring
      have hGne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
      rw [hdiv_eq]
      calc α ^ (c - 1) * ((Real.Gamma α)⁻¹ ^ t * Real.exp (-α * (d_rate - sumLogLam)))
          ≤ α ^ (c - 1) * (C ^ t * Real.exp (-α)) :=
            mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hα.le _)
        _ = K * ((Real.Gamma c)⁻¹ * α ^ (c - 1) * Real.exp (-α)) := by
            dsimp [K]; field_simp [hGne]
    · simp only [alphaTargetKernel_apply, hα, ↓reduceIte]
      exact mul_nonneg hK (gammaPDFReal_nonneg hc one_pos α)
  · let r : ℝ := d_rate - sumLogLam
    have hr : 0 < r := sub_pos.mpr hdiff
    obtain ⟨x_min, hx_mem, hx_min⟩ := Real.exists_isMinOn_Gamma_Ioi
    have hxg : 0 < Real.Gamma x_min := Real.Gamma_pos_of_pos (lt_trans zero_lt_one hx_mem.1)
    let K : ℝ := (Real.Gamma x_min)⁻¹ ^ t * (Real.Gamma c / r ^ c)
    have hK : 0 ≤ K := mul_nonneg (pow_nonneg (inv_nonneg.mpr hxg.le) t)
      (div_pos (Real.Gamma_pos_of_pos hc) (Real.rpow_pos_of_pos hr c)).le
    refine Integrable.mono' ((integrable_gammaPDFReal_local hc hr).const_mul K)
      (measurable_alphaTargetKernel c d_rate sumLogLam t).aestronglyMeasurable
      (ae_of_all _ fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (alphaTargetKernel_nonneg c d_rate sumLogLam t α)]
    by_cases hα : 0 < α
    · rw [alphaTargetKernel_apply, ite_eq_left_iff.mpr fun hc0 ↦ (hc0 hα).elim, gammaPDFReal,
        ite_eq_left_iff.mpr fun hc0 ↦ (hc0 hα.le).elim]
      have hGinv : (Real.Gamma α)⁻¹ ^ t ≤ (Real.Gamma x_min)⁻¹ ^ t :=
        pow_le_pow_left₀ (inv_nonneg.mpr (Real.Gamma_pos_of_pos hα).le)
          (inv_anti₀ hxg (hx_min hα)) t
      have hrne : r ^ c ≠ 0 := (Real.rpow_pos_of_pos hr c).ne'
      have hGne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
      calc α ^ (c - 1) / (Real.Gamma α) ^ t * Real.exp (-α * (d_rate - sumLogLam))
          = (Real.Gamma α)⁻¹ ^ t * (α ^ (c - 1) * Real.exp (-(r * α))) := by
              rw [div_eq_mul_inv, ← inv_pow,
                show -α * (d_rate - sumLogLam) = -(r * α) by dsimp [r]; ring]
              ring
        _ ≤ (Real.Gamma x_min)⁻¹ ^ t * (α ^ (c - 1) * Real.exp (-(r * α))) :=
            mul_le_mul_of_nonneg_right hGinv
              (mul_nonneg (Real.rpow_nonneg hα.le _) (Real.exp_pos _).le)
        _ = K * (r ^ c / Real.Gamma c * α ^ (c - 1) * Real.exp (-(r * α))) := by
            dsimp [K]; field_simp [hrne, hGne]
    · simp only [alphaTargetKernel_apply, hα, ↓reduceIte]
      exact mul_nonneg hK (gammaPDFReal_nonneg hc hr α)

/-- Normalization of `alphaTargetKernel c d_rate sumLogLam t` yields a genuine probability
measure on $\mathbb{R}$ whenever `0 < c` and `1 ≤ t ∨ sumLogLam < d_rate`. -/
theorem isProbabilityMeasure_normalizedDensityMeasure_alphaTargetKernel
    {c d_rate sumLogLam : ℝ} (hc : 0 < c) {t : ℕ} (ht : 1 ≤ t ∨ sumLogLam < d_rate) :
    IsProbabilityMeasure
      (normalizedDensityMeasure volume
        (fun α ↦ ENNReal.ofReal (alphaTargetKernel c d_rate sumLogLam t α))) := by
  have hint := integrable_alphaTargetKernel hc ht (d_rate := d_rate) (sumLogLam := sumLogLam)
  have hlt : ∫⁻ α, ENNReal.ofReal (alphaTargetKernel c d_rate sumLogLam t α) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (alphaTargetKernel_nonneg c d_rate sumLogLam t))]
    exact ENNReal.ofReal_lt_top
  have hcont : ContinuousOn Real.Gamma (Icc (1 : ℝ) 2) := fun x hx ↦
    (Real.differentiableAt_Gamma fun m ↦
      by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  obtain ⟨x_max, hx_mem, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn (⟨1, by norm_num, by norm_num⟩) hcont
  have hM_pos : 0 < Real.Gamma x_max :=
    Real.Gamma_pos_of_pos (lt_of_lt_of_le zero_lt_one hx_mem.1)
  let c₀ : ℝ := (min 1 ((2 : ℝ) ^ (c - 1))) * (Real.Gamma x_max)⁻¹ ^ t *
    Real.exp (-2 * |d_rate - sumLogLam|)
  have hc₀ : 0 < c₀ := mul_pos (mul_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _))
    (pow_pos (inv_pos.mpr hM_pos) t)) (Real.exp_pos _)
  have hlow : ∀ α ∈ Icc (1 : ℝ) 2, c₀ ≤ alphaTargetKernel c d_rate sumLogLam t α := by
    intro α hα
    have hα_pos : 0 < α := zero_lt_one.trans_le hα.1
    rw [alphaTargetKernel_apply, ite_eq_left_iff.mpr fun hnc ↦ (hnc hα_pos).elim,
      div_eq_mul_inv, ← inv_pow]
    have hpow : min 1 ((2 : ℝ) ^ (c - 1)) ≤ α ^ (c - 1) := by
      rcases le_or_gt 0 (c - 1) with hc1 | hc1
      · exact (min_le_left _ _).trans (Real.one_le_rpow hα.1 hc1)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hα_pos hα.2 hc1.le)
    have hG : (Real.Gamma x_max)⁻¹ ^ t ≤ (Real.Gamma α)⁻¹ ^ t :=
      pow_le_pow_left₀ (inv_nonneg.mpr hM_pos.le)
        (inv_anti₀ (Real.Gamma_pos_of_pos hα_pos) (hx_max hα)) t
    have hexp : Real.exp (-2 * |d_rate - sumLogLam|) ≤ Real.exp (-α * (d_rate - sumLogLam)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : -|d_rate - sumLogLam| ≤ -(d_rate - sumLogLam) := neg_le_neg (le_abs_self _)
      have h2 : -2 * |d_rate - sumLogLam| ≤ -α * |d_rate - sumLogLam| := by
        nlinarith [abs_nonneg (d_rate - sumLogLam), hα.2]
      have h3 : -α * |d_rate - sumLogLam| ≤ -α * (d_rate - sumLogLam) := by
        nlinarith [hα_pos]
      exact h2.trans h3
    exact mul_le_mul (mul_le_mul hpow hG (pow_nonneg (inv_nonneg.mpr hM_pos.le) t)
      (Real.rpow_nonneg hα_pos.le _)) hexp (Real.exp_pos _).le
      (mul_nonneg (Real.rpow_nonneg hα_pos.le _) (pow_nonneg (inv_nonneg.mpr
        (Real.Gamma_pos_of_pos hα_pos).le) t))
  have hpos : 0 < ∫⁻ α, ENNReal.ofReal (alphaTargetKernel c d_rate sumLogLam t α) := by
    have h1 : 0 < ∫⁻ _α in Icc (1 : ℝ) 2, ENNReal.ofReal c₀ := by
      rw [setLIntegral_const, Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one,
        mul_one]
      exact ENNReal.ofReal_pos.mpr hc₀
    exact h1.trans_le ((setLIntegral_mono' measurableSet_Icc fun α hα ↦
      ENNReal.ofReal_le_ofReal (hlow α hα)).trans (setLIntegral_le_lintegral _ _))
  exact isProbabilityMeasure_normalizedDensityMeasure hpos hlt.ne

end Papers.arxiv_2501_13879
