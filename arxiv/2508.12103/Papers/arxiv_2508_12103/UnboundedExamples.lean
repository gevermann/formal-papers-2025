module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Ian Välimaa, "Sub-Poisson
   distributions: Concentration inequalities, optimal variance proxies, and closure properties",
   arXiv:2508.12103 (Revision 1), https://arxiv.org/abs/2508.12103, DOI:
   https://doi.org/10.1007/s13171-026-00444-x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2508_12103.Defs
public import Papers.arxiv_2508_12103.RelatedClasses
public import TauCeti.Probability.Distributions.Skellam.Basic

import Mathlib.Analysis.Complex.Exponential
import Papers.arxiv_2508_12103.Closure
import Papers.arxiv_2508_12103.VarianceProxy
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Skellam.Transforms

/-!
# Unbounded Distribution Examples and Class Separations

This module formalizes the unbounded distribution examples and counterexample separations from
Section 7 of the source paper:

- **Poisson distributions**: every Poisson law `Po(ℝ, r)` (`r ≥ 0`) is sub-Poisson with
  `σ_{\mathrm{SP}}^2(X) = σ_{\mathrm{SP}\pm}^2(X) = r`, and is not upper or two-sided sub-Gaussian
  when `r > 0`.
- **Skellam distributions**: every Skellam law `skellamMeasure r₁ r₂` (`r₁, r₂ ≥ 0`) is sub-Poisson
  with `σ_{\mathrm{SP}}^2(X) = σ_{\mathrm{SP}\pm}^2(X) = r₁ + r₂`, and is not two-sided
  sub-Gaussian when `r₁ > 0` or `r₂ > 0`.
- **Scaled Skellam distributions**: for `X` with symmetric Skellam law `skellamMeasure 1 1`, the
  rescaled variable `a * X` (`a ≥ 0`) is sub-Poisson with optimal variance proxies `2 * a ^ 2` for
  `0 ≤ a ≤ 1`, while for `a > 1` both `σ_{\mathrm{SP}+}^2(a * X)` and `σ_{\mathrm{SP}}^2(a * X)`
  are `⊤` and `a * X` fails to be sub-Poisson.
- **Gaussian distributions**: every Gaussian law `gaussianReal μ v` is two-sided sub-Gaussian and
  sub-Poisson with `σ_{\mathrm{SG}}^2(X) = σ_{\mathrm{SG}\pm}^2(X) = v` and
  `σ_{\mathrm{SP}}^2(X) = σ_{\mathrm{SP}\pm}^2(X) = v`.
- **Exponential distributions**: every positive-rate exponential law `expMeasure a` (`a > 0`) has
  `σ_{\mathrm{SP}+}^2(X) = ⊤` (so it is neither upper sub-Poisson nor sub-Poisson), while it is
  lower sub-Poisson with `σ_{\mathrm{SP}-}^2(X) = (a ^ 2)⁻¹`.
- **Separation witnesses**: explicit witnesses separating `IsSubPoisson` from arbitrary positive
  scaling (`skellamMeasure 1 1` scaled by `2`), separating `IsSubPoisson` from
  `IsTwoSidedSubGaussian` (`Po(ℝ, 1)`), and separating `IsLowerSubPoisson` from `IsUpperSubPoisson`
  (`expMeasure 1`).

## Main declarations

- `Papers.arxiv_2508_12103.poisson_hasSubPoissonMGF`,
  `Papers.arxiv_2508_12103.poisson_optUpperSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.poisson_optLowerSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.poisson_optSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.poisson_isSubPoisson`,
  `Papers.arxiv_2508_12103.poisson_optUpperSubGaussianVarProxy_eq_top`,
  `Papers.arxiv_2508_12103.poisson_not_isTwoSidedSubGaussian`: Poisson sub-Poisson proxies and
  non-sub-Gaussianity.
- `Papers.arxiv_2508_12103.skellam_hasSubPoissonMGF`,
  `Papers.arxiv_2508_12103.skellam_optUpperSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.skellam_optLowerSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.skellam_optSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.skellam_isSubPoisson`,
  `Papers.arxiv_2508_12103.skellam_not_isTwoSidedSubGaussian`: Skellam sub-Poisson proxies and
  non-sub-Gaussianity.
- `Papers.arxiv_2508_12103.scaledSkellam_optSubPoissonVarProxy_of_le_one`,
  `Papers.arxiv_2508_12103.scaledSkellam_isSubPoisson_of_le_one`,
  `Papers.arxiv_2508_12103.scaledSkellam_optUpperSubPoissonVarProxy_of_one_lt`,
  `Papers.arxiv_2508_12103.scaledSkellam_optUpperVarProxy_eq_optLowerVarProxy`,
  `Papers.arxiv_2508_12103.scaledSkellam_optUpperSubPoissonVarProxy_of_le_one`,
  `Papers.arxiv_2508_12103.scaledSkellam_optLowerSubPoissonVarProxy_of_le_one`,
  `Papers.arxiv_2508_12103.scaledSkellam_optLowerSubPoissonVarProxy_of_one_lt`,
  `Papers.arxiv_2508_12103.scaledSkellam_optSubPoissonVarProxy_of_one_lt`,
  `Papers.arxiv_2508_12103.scaledSkellam_not_isSubPoisson_of_one_lt`: phase transition and
  symmetry of scaled symmetric Skellam random variables at `a = 1`.
- `Papers.arxiv_2508_12103.gaussian_hasTwoSidedSubGaussianMGF`,
  `Papers.arxiv_2508_12103.gaussian_optSubGaussianVarProxy`,
  `Papers.arxiv_2508_12103.gaussian_optUpperSubGaussianVarProxy`,
  `Papers.arxiv_2508_12103.gaussian_optLowerSubGaussianVarProxy`,
  `Papers.arxiv_2508_12103.gaussian_optUpperSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.gaussian_optLowerSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.gaussian_optSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.gaussian_isSubPoisson`: Gaussian variance proxies.
- `Papers.arxiv_2508_12103.exponential_optUpperSubPoissonVarProxy_eq_top`,
  `Papers.arxiv_2508_12103.exponential_not_isUpperSubPoisson`,
  `Papers.arxiv_2508_12103.exponential_not_isSubPoisson`,
  `Papers.arxiv_2508_12103.exponential_hasLowerSubPoissonMGF`,
  `Papers.arxiv_2508_12103.exponential_optLowerSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.exponential_isLowerSubPoisson`: exponential one-sided sub-Poisson
  behavior.
- `Papers.arxiv_2508_12103.exists_isSubPoisson_not_isSubPoisson_const_mul`,
  `Papers.arxiv_2508_12103.exists_isSubPoisson_not_isTwoSidedSubGaussian`,
  `Papers.arxiv_2508_12103.exists_isLowerSubPoisson_not_isUpperSubPoisson`: concrete separation
  witnesses.

## Source correspondence

- `Manuscript-Revision1-arxiv-journal-reference.tex`:
  - Section 7:
    - `\label{exa:Poisson}`: `poisson_hasSubPoissonMGF`, `poisson_optUpperSubPoissonVarProxy`,
      `poisson_optLowerSubPoissonVarProxy`, `poisson_optSubPoissonVarProxy`,
      `poisson_isSubPoisson`, `poisson_optUpperSubGaussianVarProxy_eq_top`,
      `poisson_not_isTwoSidedSubGaussian`, `exists_isSubPoisson_not_isTwoSidedSubGaussian`.
    - `\label{exa:Skellam}`: `skellam_hasSubPoissonMGF`, `skellam_optUpperSubPoissonVarProxy`,
      `skellam_optLowerSubPoissonVarProxy`, `skellam_optSubPoissonVarProxy`,
      `skellam_isSubPoisson`, `skellam_not_isTwoSidedSubGaussian`.
    - `\label{exa:ScaledSkellam}`: `scaledSkellam_optSubPoissonVarProxy_of_le_one`,
      `scaledSkellam_isSubPoisson_of_le_one`, `scaledSkellam_optUpperSubPoissonVarProxy_of_one_lt`,
      `scaledSkellam_optUpperVarProxy_eq_optLowerVarProxy`,
      `scaledSkellam_optUpperSubPoissonVarProxy_of_le_one`,
      `scaledSkellam_optLowerSubPoissonVarProxy_of_le_one`,
      `scaledSkellam_optLowerSubPoissonVarProxy_of_one_lt`,
      `scaledSkellam_optSubPoissonVarProxy_of_one_lt`, `scaledSkellam_not_isSubPoisson_of_one_lt`,
      `exists_isSubPoisson_not_isSubPoisson_const_mul`.
    - `\label{exa:Gaussian}`: `gaussian_hasTwoSidedSubGaussianMGF`,
      `gaussian_optSubGaussianVarProxy`, `gaussian_optUpperSubGaussianVarProxy`,
      `gaussian_optLowerSubGaussianVarProxy`, `gaussian_optUpperSubPoissonVarProxy`,
      `gaussian_optLowerSubPoissonVarProxy`, `gaussian_optSubPoissonVarProxy`,
      `gaussian_isSubPoisson`.
    - `\label{exa:Exponential}`: `exponential_optUpperSubPoissonVarProxy_eq_top`,
      `exponential_not_isUpperSubPoisson`, `exponential_not_isSubPoisson`,
      `exponential_hasLowerSubPoissonMGF`, `exponential_optLowerSubPoissonVarProxy`,
      `exponential_isLowerSubPoisson`, `exists_isLowerSubPoisson_not_isUpperSubPoisson`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_12103

section Helpers

private lemma bennettPhi_cubic_le {lam : ℝ} (hlam : 0 ≤ lam) :
    lam ^ 3 / 6 ≤ ProbabilityTheory.bennettPhi lam := by
  have hsum := Real.sum_le_exp_of_nonneg hlam 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  have hfac3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
  rw [hfac3] at hsum
  rw [ProbabilityTheory.bennettPhi_def]
  have hsq : 0 ≤ lam ^ 2 / 2 := by positivity
  linarith

private lemma not_forall_mul_bennettPhi_le {r : ℝ} (hr : 0 < r) (v : ℝ) :
    ¬ ∀ lam : ℝ, 0 ≤ lam → r * ProbabilityTheory.bennettPhi lam ≤ v * lam ^ 2 / 2 := by
  intro h
  set lam : ℝ := (3 * max v 0 + 1) / r
  have hlam : 0 < lam := by positivity
  have hcubic := bennettPhi_cubic_le hlam.le
  have hle := h lam hlam.le
  have h1 : r * (lam ^ 3 / 6) ≤ v * lam ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left hcubic hr.le).trans hle
  have h2 : r * (lam ^ 3 / 6) ≤ max v 0 * lam ^ 2 / 2 :=
    h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left v 0) (sq_nonneg lam)) (by norm_num))
  have h3 : r * lam ^ 3 ≤ 3 * max v 0 * lam ^ 2 := by linarith
  have h4 : r * lam ≤ 3 * max v 0 := by
    have hpow : r * lam ^ 3 = (r * lam) * lam ^ 2 := by ring
    rw [hpow] at h3
    exact le_of_mul_le_mul_right h3 (sq_pos_of_pos hlam)
  have h5 : r * lam = 3 * max v 0 + 1 := by
    dsimp only [lam]
    field_simp [hr.ne']
  linarith

private lemma log_one_add_ge_sub_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (x ^ 2 / (1 + x)) x := by
    intro x (hx : 0 ≤ x)
    have h1x : 0 < 1 + x := by linarith
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log h1x.ne'
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1
      ring
    have hpoly : HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2) (1 - x) x :=
      (hasDerivAt_id x).sub hsq
    convert hlog.sub hpoly using 1
    field_simp [h1x.ne']
    ring
  have hcont : ContinuousOn g (Set.Ici 0) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro x (hx : 0 < x)
    exact (hderiv x hx.le).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff ?_
    rw [interior_Ici]
    intro x (hx : 0 < x)
    rw [(hderiv x hx.le).deriv]
    positivity
  have h0 : g 0 = 0 := by simp [g]
  have hge := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  rw [h0] at hge
  dsimp only [g] at hge
  linarith

end Helpers

/-! ### Poisson distribution -/

section PoissonExample

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_exp_mul_sub_mean_poisson {X : Ω → ℝ} {P : Measure Ω} {r : ℝ≥0}
    (hX : HasLaw X Po(ℝ, r) P) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P := by
  have hmean : P[X] = (r : ℝ) := TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hX
  have hid : IdentDistrib (fun ω ↦ X ω - P[X]) (fun x : ℝ ↦ x - (r : ℝ)) P Po(ℝ, r) := by
    rw [hmean]
    exact (hX.identDistrib HasLaw.id).sub_const (r : ℝ)
  have hint_po : Integrable (fun x : ℝ ↦ Real.exp (lam * (x - (r : ℝ)))) Po(ℝ, r) := by
    have heq : (fun x : ℝ ↦ Real.exp (lam * (x - (r : ℝ)))) =
        fun x ↦ Real.exp (-lam * (r : ℝ)) * Real.exp (lam * x) := by
      ext x
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r lam).const_mul _
  exact (hid.comp (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (lam * x))).integrable_iff.mpr
    hint_po

private lemma mgf_sub_mean_poisson {X : Ω → ℝ} {P : Measure Ω} {r : ℝ≥0}
    (hX : HasLaw X Po(ℝ, r) P) (lam : ℝ) :
    mgf (fun ω ↦ X ω - P[X]) P lam = Real.exp ((r : ℝ) * ProbabilityTheory.bennettPhi lam) := by
  have hmean : P[X] = (r : ℝ) := TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hX
  have hid : IdentDistrib (fun ω ↦ X ω - P[X]) (fun x : ℝ ↦ x - (r : ℝ)) P Po(ℝ, r) := by
    rw [hmean]
    exact (hX.identDistrib HasLaw.id).sub_const (r : ℝ)
  rw [mgf_congr_identDistrib hid]
  have hsub : (fun x : ℝ ↦ x - (r : ℝ)) = fun x ↦ x + (-(r : ℝ)) := by
    ext x
    ring
  rw [hsub, mgf_add_const, TauCeti.Probability.mgf_id_map_cast_poissonMeasure, ← Real.exp_add,
    ProbabilityTheory.bennettPhi_def]
  congr 1
  ring

/-- A real random variable with Poisson law `Po(ℝ, r)` has sub-Poisson MGF with variance proxy
`r`. -/
theorem poisson_hasSubPoissonMGF {X : Ω → ℝ} {P : Measure Ω} {r : ℝ≥0}
    (hX : HasLaw X Po(ℝ, r) P) : HasSubPoissonMGF X r P := by
  have hX_int : Integrable X P :=
    hX.integrable ((TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 1).integrable le_rfl)
  refine hasSubPoissonMGF_iff_abs.mpr ⟨hX_int, integrable_exp_mul_sub_mean_poisson hX, fun lam ↦ ?_⟩
  rw [mgf_sub_mean_poisson hX lam]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (bennettPhi_le_bennettPhi_abs lam) r.coe_nonneg)

/-- The optimal upper sub-Poisson variance proxy of a Poisson(`r`) random variable is `r`. -/
theorem poisson_optUpperSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {r : ℝ≥0}
    (hX : HasLaw X Po(ℝ, r) P) :
    optUpperSubPoissonVarProxy X P = (r : ℝ≥0∞) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := (poisson_hasSubPoissonMGF hX).integrable
  have hvar : Var[X; P] = (r : ℝ) :=
    TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hX
  have hle : optUpperSubPoissonVarProxy X P ≤ (r : ℝ≥0∞) :=
    (optUpperSubPoissonVarProxy_le_coe_iff hX_int r).mpr (poisson_hasSubPoissonMGF hX).upper
  have hge : (r : ℝ≥0∞) ≤ optUpperSubPoissonVarProxy X P := by
    have hv := ofReal_variance_le_optUpperSubPoissonVarProxy hX_int
    rwa [hvar, ENNReal.ofReal_coe_nnreal] at hv
  exact le_antisymm hle hge

/-- The optimal lower sub-Poisson variance proxy of a Poisson(`r`) random variable is `r`. -/
theorem poisson_optLowerSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {r : ℝ≥0}
    (hX : HasLaw X Po(ℝ, r) P) :
    optLowerSubPoissonVarProxy X P = (r : ℝ≥0∞) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := (poisson_hasSubPoissonMGF hX).integrable
  have hvar : Var[X; P] = (r : ℝ) :=
    TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hX
  have hle : optLowerSubPoissonVarProxy X P ≤ (r : ℝ≥0∞) :=
    (optLowerSubPoissonVarProxy_le_coe_iff hX_int r).mpr (poisson_hasSubPoissonMGF hX).lower
  have hge : (r : ℝ≥0∞) ≤ optLowerSubPoissonVarProxy X P := by
    have hv := ofReal_variance_le_optLowerSubPoissonVarProxy hX_int
    rwa [hvar, ENNReal.ofReal_coe_nnreal] at hv
  exact le_antisymm hle hge

/-- The optimal two-sided sub-Poisson variance proxy of a Poisson(`r`) random variable is `r`. -/
theorem poisson_optSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {r : ℝ≥0}
    (hX : HasLaw X Po(ℝ, r) P) :
    optSubPoissonVarProxy X P = (r : ℝ≥0∞) := by
  rw [optSubPoissonVarProxy_eq_sup, poisson_optUpperSubPoissonVarProxy hX,
    poisson_optLowerSubPoissonVarProxy hX, sup_idem]

/-- Every Poisson(`r`) random variable is sub-Poisson. -/
theorem poisson_isSubPoisson {X : Ω → ℝ} {P : Measure Ω} {r : ℝ≥0}
    (hX : HasLaw X Po(ℝ, r) P) : IsSubPoisson X P :=
  ⟨r, poisson_hasSubPoissonMGF hX⟩

private lemma poisson_not_isUpperSubGaussian {X : Ω → ℝ} {P : Measure Ω} {r : ℝ≥0} (hr : 0 < r)
    (hX : HasLaw X Po(ℝ, r) P) : ¬ IsUpperSubGaussian X P := by
  rintro ⟨v, hv⟩
  refine not_forall_mul_bennettPhi_le (NNReal.coe_pos.mpr hr) (v : ℝ) fun lam hlam ↦ ?_
  have hmgf := hv.mgf_le lam hlam
  rw [mgf_sub_mean_poisson hX lam] at hmgf
  exact Real.exp_le_exp.mp hmgf

/-- A positive-rate Poisson random variable has infinite optimal upper sub-Gaussian variance
proxy. -/
theorem poisson_optUpperSubGaussianVarProxy_eq_top {X : Ω → ℝ} {P : Measure Ω} {r : ℝ≥0}
    (hr : 0 < r) (hX : HasLaw X Po(ℝ, r) P) :
    optUpperSubGaussianVarProxy X P = ⊤ := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := (poisson_hasSubPoissonMGF hX).integrable
  by_contra hne
  have hlt : optUpperSubGaussianVarProxy X P < ⊤ := lt_top_iff_ne_top.mpr hne
  exact poisson_not_isUpperSubGaussian hr hX
    ((isUpperSubGaussian_iff_optUpperSubGaussianVarProxy_lt_top hX_int).mpr hlt)

/-- A positive-rate Poisson random variable is not two-sided sub-Gaussian. -/
theorem poisson_not_isTwoSidedSubGaussian {X : Ω → ℝ} {P : Measure Ω} {r : ℝ≥0} (hr : 0 < r)
    (hX : HasLaw X Po(ℝ, r) P) : ¬ IsTwoSidedSubGaussian X P :=
  fun h ↦ poisson_not_isUpperSubGaussian hr hX h.isUpperSubGaussian

end PoissonExample

/-! ### Skellam distribution -/

section SkellamExample

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_intCast_skellamMeasure (r₁ r₂ : ℝ≥0) :
    Integrable (Int.cast : ℤ → ℝ) (TauCeti.Probability.skellamMeasure r₁ r₂) := by
  simpa using TauCeti.Probability.integrable_pow_intCast_skellamMeasure r₁ r₂ 1

private lemma integrable_skellam {X : Ω → ℤ} {P : Measure Ω} {r₁ r₂ : ℝ≥0}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P) :
    Integrable (fun ω ↦ (X ω : ℝ)) P := by
  have hid : IdentDistrib (fun ω ↦ (X ω : ℝ)) (Int.cast : ℤ → ℝ) P
      (TauCeti.Probability.skellamMeasure r₁ r₂) :=
    (hX.identDistrib HasLaw.id).comp (by fun_prop)
  exact hid.integrable_iff.mpr (integrable_intCast_skellamMeasure r₁ r₂)

private lemma integral_skellam {X : Ω → ℤ} {P : Measure Ω} {r₁ r₂ : ℝ≥0}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P) :
    P[fun ω ↦ (X ω : ℝ)] = (r₁ : ℝ) - r₂ := by
  have hid : IdentDistrib (fun ω ↦ (X ω : ℝ)) (Int.cast : ℤ → ℝ) P
      (TauCeti.Probability.skellamMeasure r₁ r₂) :=
    (hX.identDistrib HasLaw.id).comp (by fun_prop)
  rw [hid.integral_eq, TauCeti.Probability.integral_intCast_skellamMeasure]

private lemma variance_skellam {X : Ω → ℤ} {P : Measure Ω} {r₁ r₂ : ℝ≥0}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P) :
    Var[fun ω ↦ (X ω : ℝ); P] = (r₁ : ℝ) + r₂ := by
  have h1 : Var[fun ω ↦ (X ω : ℝ); P] =
      Var[(Int.cast : ℤ → ℝ); TauCeti.Probability.skellamMeasure r₁ r₂] := by
    rw [← hX.map_eq, variance_map (by fun_prop) hX.aemeasurable, Function.comp_def]
  exact h1.trans (TauCeti.Probability.variance_intCast_skellamMeasure r₁ r₂)

private lemma integrable_exp_mul_sub_mean_skellam {X : Ω → ℤ} {P : Measure Ω} {r₁ r₂ : ℝ≥0}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * ((X ω : ℝ) - P[fun ω' ↦ (X ω' : ℝ)]))) P := by
  have hmean := integral_skellam hX
  have hid : IdentDistrib (fun ω ↦ (X ω : ℝ) - P[fun ω' ↦ (X ω' : ℝ)])
      (fun k : ℤ ↦ (k : ℝ) - ((r₁ : ℝ) - r₂)) P (TauCeti.Probability.skellamMeasure r₁ r₂) := by
    rw [hmean]
    exact ((hX.identDistrib HasLaw.id).comp (by fun_prop)).sub_const ((r₁ : ℝ) - r₂)
  have hint_sk : Integrable (fun k : ℤ ↦ Real.exp (lam * ((k : ℝ) - ((r₁ : ℝ) - r₂))))
      (TauCeti.Probability.skellamMeasure r₁ r₂) := by
    have heq : (fun k : ℤ ↦ Real.exp (lam * ((k : ℝ) - ((r₁ : ℝ) - r₂)))) =
        fun k : ℤ ↦ Real.exp (-lam * ((r₁ : ℝ) - r₂)) * Real.exp (lam * (k : ℝ)) := by
      ext k
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact (TauCeti.Probability.integrable_exp_mul_intCast_skellamMeasure r₁ r₂ lam).const_mul _
  exact (hid.comp (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (lam * x))).integrable_iff.mpr
    hint_sk

private lemma mgf_sub_mean_skellam {X : Ω → ℤ} {P : Measure Ω} {r₁ r₂ : ℝ≥0}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P) (lam : ℝ) :
    mgf (fun ω ↦ (X ω : ℝ) - P[fun ω' ↦ (X ω' : ℝ)]) P lam =
      Real.exp ((r₁ : ℝ) * ProbabilityTheory.bennettPhi lam +
        (r₂ : ℝ) * ProbabilityTheory.bennettPhi (-lam)) := by
  have hmean := integral_skellam hX
  have hid : IdentDistrib (fun ω ↦ (X ω : ℝ) - P[fun ω' ↦ (X ω' : ℝ)])
      (fun k : ℤ ↦ (k : ℝ) - ((r₁ : ℝ) - r₂)) P (TauCeti.Probability.skellamMeasure r₁ r₂) := by
    rw [hmean]
    exact ((hX.identDistrib HasLaw.id).comp (by fun_prop)).sub_const ((r₁ : ℝ) - r₂)
  rw [mgf_congr_identDistrib hid]
  have hsub : (fun k : ℤ ↦ (k : ℝ) - ((r₁ : ℝ) - r₂)) =
      fun k : ℤ ↦ (k : ℝ) + (-((r₁ : ℝ) - r₂)) := by
    ext k
    ring
  rw [hsub, mgf_add_const, TauCeti.Probability.mgf_intCast_skellamMeasure, ← Real.exp_add,
    ProbabilityTheory.bennettPhi_def, ProbabilityTheory.bennettPhi_def]
  congr 1
  ring

/-- A real-cast Skellam random variable with rates `(r₁, r₂)` has sub-Poisson MGF with variance
proxy `r₁ + r₂`. -/
theorem skellam_hasSubPoissonMGF {X : Ω → ℤ} {P : Measure Ω} {r₁ r₂ : ℝ≥0}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P) :
    HasSubPoissonMGF (fun ω ↦ (X ω : ℝ)) (r₁ + r₂) P := by
  refine hasSubPoissonMGF_iff_abs.mpr
    ⟨integrable_skellam hX, integrable_exp_mul_sub_mean_skellam hX, fun lam ↦ ?_⟩
  rw [mgf_sub_mean_skellam hX lam]
  refine Real.exp_le_exp.mpr ?_
  have h1 : ProbabilityTheory.bennettPhi lam ≤ ProbabilityTheory.bennettPhi |lam| :=
    bennettPhi_le_bennettPhi_abs lam
  have h2 : ProbabilityTheory.bennettPhi (-lam) ≤ ProbabilityTheory.bennettPhi |lam| := by
    simpa [abs_neg] using bennettPhi_le_bennettPhi_abs (-lam)
  calc
    (r₁ : ℝ) * ProbabilityTheory.bennettPhi lam +
        (r₂ : ℝ) * ProbabilityTheory.bennettPhi (-lam)
      ≤ (r₁ : ℝ) * ProbabilityTheory.bennettPhi |lam| +
          (r₂ : ℝ) * ProbabilityTheory.bennettPhi |lam| := by
        gcongr
    _ = ((r₁ + r₂ : ℝ≥0) : ℝ) * ProbabilityTheory.bennettPhi |lam| := by
        push_cast
        ring

/-- The optimal upper sub-Poisson variance proxy of a Skellam(`r₁, r₂`) random variable is
`r₁ + r₂`. -/
theorem skellam_optUpperSubPoissonVarProxy {X : Ω → ℤ} {P : Measure Ω} {r₁ r₂ : ℝ≥0}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P) :
    optUpperSubPoissonVarProxy (fun ω ↦ (X ω : ℝ)) P = ((r₁ + r₂ : ℝ≥0) : ℝ≥0∞) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hY_int := integrable_skellam hX
  have hvar := variance_skellam hX
  have hle : optUpperSubPoissonVarProxy (fun ω ↦ (X ω : ℝ)) P ≤ ((r₁ + r₂ : ℝ≥0) : ℝ≥0∞) :=
    (optUpperSubPoissonVarProxy_le_coe_iff hY_int (r₁ + r₂)).mpr (skellam_hasSubPoissonMGF hX).upper
  have hge : ((r₁ + r₂ : ℝ≥0) : ℝ≥0∞) ≤ optUpperSubPoissonVarProxy (fun ω ↦ (X ω : ℝ)) P := by
    have hv := ofReal_variance_le_optUpperSubPoissonVarProxy hY_int
    rwa [hvar, ← NNReal.coe_add, ENNReal.ofReal_coe_nnreal] at hv
  exact le_antisymm hle hge

/-- The optimal lower sub-Poisson variance proxy of a Skellam(`r₁, r₂`) random variable is
`r₁ + r₂`. -/
theorem skellam_optLowerSubPoissonVarProxy {X : Ω → ℤ} {P : Measure Ω} {r₁ r₂ : ℝ≥0}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P) :
    optLowerSubPoissonVarProxy (fun ω ↦ (X ω : ℝ)) P = ((r₁ + r₂ : ℝ≥0) : ℝ≥0∞) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hY_int := integrable_skellam hX
  have hvar := variance_skellam hX
  have hle : optLowerSubPoissonVarProxy (fun ω ↦ (X ω : ℝ)) P ≤ ((r₁ + r₂ : ℝ≥0) : ℝ≥0∞) :=
    (optLowerSubPoissonVarProxy_le_coe_iff hY_int (r₁ + r₂)).mpr (skellam_hasSubPoissonMGF hX).lower
  have hge : ((r₁ + r₂ : ℝ≥0) : ℝ≥0∞) ≤ optLowerSubPoissonVarProxy (fun ω ↦ (X ω : ℝ)) P := by
    have hv := ofReal_variance_le_optLowerSubPoissonVarProxy hY_int
    rwa [hvar, ← NNReal.coe_add, ENNReal.ofReal_coe_nnreal] at hv
  exact le_antisymm hle hge

/-- The optimal two-sided sub-Poisson variance proxy of a Skellam(`r₁, r₂`) random variable is
`r₁ + r₂`. -/
theorem skellam_optSubPoissonVarProxy {X : Ω → ℤ} {P : Measure Ω} {r₁ r₂ : ℝ≥0}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P) :
    optSubPoissonVarProxy (fun ω ↦ (X ω : ℝ)) P = ((r₁ + r₂ : ℝ≥0) : ℝ≥0∞) := by
  rw [optSubPoissonVarProxy_eq_sup, skellam_optUpperSubPoissonVarProxy hX,
    skellam_optLowerSubPoissonVarProxy hX, sup_idem]

/-- Every Skellam random variable is sub-Poisson. -/
theorem skellam_isSubPoisson {X : Ω → ℤ} {P : Measure Ω} {r₁ r₂ : ℝ≥0}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P) :
    IsSubPoisson (fun ω ↦ (X ω : ℝ)) P :=
  ⟨r₁ + r₂, skellam_hasSubPoissonMGF hX⟩

/-- A Skellam random variable with at least one positive rate is not two-sided sub-Gaussian. -/
theorem skellam_not_isTwoSidedSubGaussian {X : Ω → ℤ} {P : Measure Ω} {r₁ r₂ : ℝ≥0}
    (hr : 0 < r₁ ∨ 0 < r₂) (hX : HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P) :
    ¬ IsTwoSidedSubGaussian (fun ω ↦ (X ω : ℝ)) P := by
  rintro ⟨v, hv⟩
  rcases hr with hr1 | hr2
  · refine not_forall_mul_bennettPhi_le (NNReal.coe_pos.mpr hr1) (v : ℝ) fun lam hlam ↦ ?_
    have hmgf := hv.upper.mgf_le lam hlam
    rw [mgf_sub_mean_skellam hX lam] at hmgf
    have hlog := Real.exp_le_exp.mp hmgf
    have hnonneg : 0 ≤ (r₂ : ℝ) * ProbabilityTheory.bennettPhi (-lam) :=
      mul_nonneg r₂.coe_nonneg (ProbabilityTheory.bennettPhi_nonneg _)
    linarith
  · refine not_forall_mul_bennettPhi_le (NNReal.coe_pos.mpr hr2) (v : ℝ) fun lam hlam ↦ ?_
    have hmgf := HasLowerSubGaussianMGF.mgf_le hv.lower (neg_nonpos.mpr hlam)
    rw [mgf_sub_mean_skellam hX (-lam), neg_neg] at hmgf
    have hlog := Real.exp_le_exp.mp hmgf
    have hsq : (-lam) ^ 2 = lam ^ 2 := neg_sq lam
    rw [hsq] at hlog
    have hnonneg : 0 ≤ (r₁ : ℝ) * ProbabilityTheory.bennettPhi (-lam) :=
      mul_nonneg r₁.coe_nonneg (ProbabilityTheory.bennettPhi_nonneg _)
    linarith

end SkellamExample

/-! ### Scaled symmetric Skellam distribution -/

section ScaledSkellamExample

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma variance_scaledSkellam {X : Ω → ℤ} {P : Measure Ω}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure 1 1) P) (a : ℝ) :
    Var[fun ω ↦ a * (X ω : ℝ); P] = 2 * a ^ 2 := by
  rw [ProbabilityTheory.variance_const_mul a (fun ω ↦ (X ω : ℝ)) P, variance_skellam hX]
  norm_num
  ring

/-- For `a ∈ [0, 1]` and `X` symmetric Skellam with rates `(1, 1)`, the optimal two-sided
sub-Poisson variance proxy of `a * X` equals `2 * a ^ 2`. -/
theorem scaledSkellam_optSubPoissonVarProxy_of_le_one {X : Ω → ℤ} {P : Measure Ω}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure 1 1) P) {a : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 1) :
    optSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P = ENNReal.ofReal (2 * a ^ 2) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hY_int := integrable_skellam hX
  have hZ_int : Integrable (fun ω ↦ a * (X ω : ℝ)) P := hY_int.const_mul a
  have hvar := variance_scaledSkellam hX a
  have habs : |a| ≤ 1 := abs_le.mpr ⟨by linarith, ha1⟩
  have hle : optSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P ≤ ENNReal.ofReal (2 * a ^ 2) := by
    calc
      optSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P
        ≤ ENNReal.ofReal (a ^ 2) * optSubPoissonVarProxy (fun ω ↦ (X ω : ℝ)) P :=
          optSubPoissonVarProxy_const_mul_le hY_int habs
      _ = ENNReal.ofReal (a ^ 2) * ENNReal.ofReal 2 := by
          rw [skellam_optSubPoissonVarProxy hX]
          norm_num
      _ = ENNReal.ofReal (2 * a ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg a), mul_comm]
  have hge : ENNReal.ofReal (2 * a ^ 2) ≤ optSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P := by
    have hv := ofReal_variance_le_optSubPoissonVarProxy hZ_int
    rwa [hvar] at hv
  exact le_antisymm hle hge

/-- For `a ∈ [0, 1]` and `X` symmetric Skellam with rates `(1, 1)`, `a * X` is sub-Poisson. -/
theorem scaledSkellam_isSubPoisson_of_le_one {X : Ω → ℤ} {P : Measure Ω}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure 1 1) P) {a : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 1) :
    IsSubPoisson (fun ω ↦ a * (X ω : ℝ)) P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hZ_int : Integrable (fun ω ↦ a * (X ω : ℝ)) P := (integrable_skellam hX).const_mul a
  refine (isSubPoisson_iff_optSubPoissonVarProxy_lt_top hZ_int).mpr ?_
  rw [scaledSkellam_optSubPoissonVarProxy_of_le_one hX ha ha1]
  exact ENNReal.ofReal_lt_top

/-- For `a > 1` and `X` symmetric Skellam with rates `(1, 1)`, the optimal upper sub-Poisson
variance proxy of `a * X` is `⊤`. -/
theorem scaledSkellam_optUpperSubPoissonVarProxy_of_one_lt {X : Ω → ℤ} {P : Measure Ω}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure 1 1) P) {a : ℝ} (ha1 : 1 < a) :
    optUpperSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P = ⊤ := by
  have ha0 : 0 ≤ a := by linarith
  have hY_mean : P[fun ω ↦ (X ω : ℝ)] = 0 := by
    rw [integral_skellam hX]
    norm_num
  have hZ_mean : P[fun ω ↦ a * (X ω : ℝ)] = 0 := by
    rw [integral_const_mul, hY_mean, mul_zero]
  have hratio_ge : ∀ M : ℝ≥0,
      (M : ℝ≥0∞) ≤ optUpperSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P := by
    intro M
    set lam : ℝ := max 1 (Real.log ((M : ℝ) + a + 1) / (a - 1))
    have hlam_ge1 : 1 ≤ lam := le_max_left 1 _
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
    have ha_sub : 0 < a - 1 := sub_pos.mpr ha1
    have hlog_arg : 0 < (M : ℝ) + a + 1 := by positivity
    have h_exp_ge : (M : ℝ) + a + 1 ≤ Real.exp ((a - 1) * lam) := by
      have hlam_ge_log : Real.log ((M : ℝ) + a + 1) / (a - 1) ≤ lam := le_max_right 1 _
      have hmul : Real.log ((M : ℝ) + a + 1) ≤ (a - 1) * lam := by
        calc
          Real.log ((M : ℝ) + a + 1)
            = (a - 1) * (Real.log ((M : ℝ) + a + 1) / (a - 1)) := by
                field_simp [ha_sub.ne']
          _ ≤ (a - 1) * lam := mul_le_mul_of_nonneg_left hlam_ge_log ha_sub.le
      calc
        (M : ℝ) + a + 1 = Real.exp (Real.log ((M : ℝ) + a + 1)) :=
          (Real.exp_log hlog_arg).symm
        _ ≤ Real.exp ((a - 1) * lam) := Real.exp_le_exp.mpr hmul
    have hphi_alam : Real.exp lam * (Real.exp ((a - 1) * lam) - a) ≤
        ProbabilityTheory.bennettPhi (a * lam) := by
      have hlin : 1 + a * lam ≤ a * Real.exp lam := by
        have h1 : 1 + a * lam ≤ a * (1 + lam) := by nlinarith
        have h2 : 1 + lam ≤ Real.exp lam := by linarith [Real.add_one_le_exp lam]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 ha0)
      have hexp_split : Real.exp (a * lam) = Real.exp lam * Real.exp ((a - 1) * lam) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [ProbabilityTheory.bennettPhi_def, hexp_split]
      linarith
    have hphi_lam_pos : 0 < ProbabilityTheory.bennettPhi lam :=
      ProbabilityTheory.bennettPhi_pos hlam_pos.ne'
    have hphi_lam_le : ProbabilityTheory.bennettPhi lam ≤ Real.exp lam := by
      rw [ProbabilityTheory.bennettPhi_def]
      linarith
    have hnum_nonneg : 0 ≤ Real.exp lam * (Real.exp ((a - 1) * lam) - a) :=
      mul_nonneg (Real.exp_pos _).le (by linarith [M.coe_nonneg])
    have hquot : (M : ℝ) ≤
        (ProbabilityTheory.bennettPhi (a * lam) + ProbabilityTheory.bennettPhi (-(a * lam))) /
          ProbabilityTheory.bennettPhi lam := by
      have h1 : (M : ℝ) ≤ Real.exp ((a - 1) * lam) - a := by linarith
      have h2 : Real.exp ((a - 1) * lam) - a =
          (Real.exp lam * (Real.exp ((a - 1) * lam) - a)) / Real.exp lam := by
        field_simp [(Real.exp_pos lam).ne']
      have h3 : (Real.exp lam * (Real.exp ((a - 1) * lam) - a)) / Real.exp lam ≤
          (Real.exp lam * (Real.exp ((a - 1) * lam) - a)) / ProbabilityTheory.bennettPhi lam :=
        div_le_div_of_nonneg_left hnum_nonneg hphi_lam_pos hphi_lam_le
      have h4 : (Real.exp lam * (Real.exp ((a - 1) * lam) - a)) /
            ProbabilityTheory.bennettPhi lam ≤
          ProbabilityTheory.bennettPhi (a * lam) / ProbabilityTheory.bennettPhi lam :=
        div_le_div_of_nonneg_right hphi_alam hphi_lam_pos.le
      have h5 : ProbabilityTheory.bennettPhi (a * lam) / ProbabilityTheory.bennettPhi lam ≤
          (ProbabilityTheory.bennettPhi (a * lam) + ProbabilityTheory.bennettPhi (-(a * lam))) /
            ProbabilityTheory.bennettPhi lam :=
        div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (ProbabilityTheory.bennettPhi_nonneg _)) hphi_lam_pos.le
      exact h1.trans (h2.le.trans (h3.trans (h4.trans h5)))
    have hcongr_sub : ∀ ω : Ω, a * (X ω : ℝ) - P[fun ω' ↦ a * (X ω' : ℝ)] =
        a * ((X ω : ℝ) - P[fun ω' ↦ (X ω' : ℝ)]) := by
      intro ω
      rw [hZ_mean, hY_mean]
      ring
    have hint_Z : Integrable (fun ω ↦
        Real.exp (lam * (a * (X ω : ℝ) - P[fun ω' ↦ a * (X ω' : ℝ)]))) P := by
      simp_rw [hcongr_sub]
      have heq : (fun ω ↦ Real.exp (lam * (a * ((X ω : ℝ) - P[fun ω' ↦ (X ω' : ℝ)])))) =
          fun ω ↦ Real.exp ((lam * a) * ((X ω : ℝ) - P[fun ω' ↦ (X ω' : ℝ)])) := by
        ext ω
        congr 1
        ring
      rw [heq]
      exact integrable_exp_mul_sub_mean_skellam hX (lam * a)
    have hmgf_Z : mgf (fun ω ↦ a * (X ω : ℝ) - P[fun ω' ↦ a * (X ω' : ℝ)]) P lam =
        Real.exp (ProbabilityTheory.bennettPhi (a * lam) +
          ProbabilityTheory.bennettPhi (-(a * lam))) := by
      have hmgf_eq : mgf (fun ω ↦ a * (X ω : ℝ) - P[fun ω' ↦ a * (X ω' : ℝ)]) P lam =
          mgf (fun ω ↦ (X ω : ℝ) - P[fun ω' ↦ (X ω' : ℝ)]) P (a * lam) := by
        simp_rw [hcongr_sub]
        exact mgf_const_mul a
      rw [hmgf_eq, mgf_sub_mean_skellam hX (a * lam)]
      simp
    have hemgf : eMgf (fun ω ↦ a * (X ω : ℝ) - P[fun ω' ↦ a * (X ω' : ℝ)]) P lam =
        ENNReal.ofReal (Real.exp (ProbabilityTheory.bennettPhi (a * lam) +
          ProbabilityTheory.bennettPhi (-(a * lam)))) := by
      rw [eMgf_eq_ofReal_mgf hint_Z, hmgf_Z]
    have hratio_eq : eRatioSubPoisson (fun ω ↦ a * (X ω : ℝ)) P lam =
        ENNReal.ofReal
          ((ProbabilityTheory.bennettPhi (a * lam) + ProbabilityTheory.bennettPhi (-(a * lam))) /
            ProbabilityTheory.bennettPhi lam) := by
      have hne_top :
          eMgf (fun ω ↦ a * (X ω : ℝ) - P[fun ω' ↦ a * (X ω' : ℝ)]) P lam ≠ ⊤ := by
        rw [hemgf]
        exact ENNReal.ofReal_ne_top
      rw [eRatioSubPoisson_def, ite_eq_right hne_top, hemgf,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, abs_of_pos hlam_pos]
    calc
      (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ eRatioSubPoisson (fun ω ↦ a * (X ω : ℝ)) P lam := by
          rw [hratio_eq]
          exact ENNReal.ofReal_le_ofReal hquot
      _ ≤ optUpperSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P := by
          rw [optUpperSubPoissonVarProxy_def]
          exact le_iSup
            (fun (μ : {μ : ℝ // 0 < μ}) ↦ eRatioSubPoisson (fun ω ↦ a * (X ω : ℝ)) P μ.1)
            ⟨lam, hlam_pos⟩
  by_contra hne
  set N : ℝ≥0 := (optUpperSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P).toNNReal + 1
  have hle := hratio_ge N
  have hlt : optUpperSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P < (N : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hne, ENNReal.coe_lt_coe]
    exact lt_add_one _
  exact not_le_of_gt hlt hle

/-- Because the symmetric Skellam law `skellamMeasure 1 1` is invariant under negation, any scalar
multiple `a * X` has equal optimal upper and lower sub-Poisson variance proxies. -/
theorem scaledSkellam_optUpperVarProxy_eq_optLowerVarProxy {X : Ω → ℤ}
    {P : Measure Ω} (hX : HasLaw X (TauCeti.Probability.skellamMeasure 1 1) P) (a : ℝ) :
    optUpperSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P =
      optLowerSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P := by
  have hneg : IdentDistrib (fun ω ↦ a * (X ω : ℝ)) (-(fun ω ↦ a * (X ω : ℝ))) P P := by
    have hnegX : HasLaw (-X) (TauCeti.Probability.skellamMeasure 1 1) P := by
      have hmap : HasLaw (Neg.neg : ℤ → ℤ)
          ((TauCeti.Probability.skellamMeasure 1 1).map Neg.neg)
          (TauCeti.Probability.skellamMeasure 1 1) :=
        hasLaw_map (by fun_prop)
      rw [TauCeti.Probability.map_neg_skellamMeasure] at hmap
      exact hmap.comp hX
    have hid : IdentDistrib X (-X) P P := hX.identDistrib hnegX
    have hcomp := hid.comp (by fun_prop : Measurable fun k : ℤ ↦ a * (k : ℝ))
    have hfun : ((fun k : ℤ ↦ a * (k : ℝ)) ∘ (-X)) = -(fun ω ↦ a * (X ω : ℝ)) := by
      ext ω
      simp
    rwa [hfun] at hcomp
  rw [optLowerSubPoissonVarProxy_def]
  exact optUpperSubPoissonVarProxy_congr_identDistrib hneg

/-- For `a ∈ [0, 1]` and `X` symmetric Skellam with rates `(1, 1)`, the optimal upper
sub-Poisson variance proxy of `a * X` equals `2 * a ^ 2`. -/
theorem scaledSkellam_optUpperSubPoissonVarProxy_of_le_one {X : Ω → ℤ} {P : Measure Ω}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure 1 1) P) {a : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 1) :
    optUpperSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P = ENNReal.ofReal (2 * a ^ 2) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hZ_int : Integrable (fun ω ↦ a * (X ω : ℝ)) P := (integrable_skellam hX).const_mul a
  have hle : optUpperSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P ≤ ENNReal.ofReal (2 * a ^ 2) :=
    (optUpperSubPoissonVarProxy_le_optSubPoissonVarProxy _ P).trans_eq
      (scaledSkellam_optSubPoissonVarProxy_of_le_one hX ha ha1)
  have hge : ENNReal.ofReal (2 * a ^ 2) ≤ optUpperSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P := by
    have hv := ofReal_variance_le_optUpperSubPoissonVarProxy hZ_int
    rwa [variance_scaledSkellam hX a] at hv
  exact le_antisymm hle hge

/-- For `a ∈ [0, 1]` and `X` symmetric Skellam with rates `(1, 1)`, the optimal lower
sub-Poisson variance proxy of `a * X` equals `2 * a ^ 2`. -/
theorem scaledSkellam_optLowerSubPoissonVarProxy_of_le_one {X : Ω → ℤ} {P : Measure Ω}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure 1 1) P) {a : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 1) :
    optLowerSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P = ENNReal.ofReal (2 * a ^ 2) := by
  rw [← scaledSkellam_optUpperVarProxy_eq_optLowerVarProxy hX a]
  exact scaledSkellam_optUpperSubPoissonVarProxy_of_le_one hX ha ha1

/-- For `a > 1` and `X` symmetric Skellam with rates `(1, 1)`, the optimal lower sub-Poisson
variance proxy of `a * X` is `⊤`. -/
theorem scaledSkellam_optLowerSubPoissonVarProxy_of_one_lt {X : Ω → ℤ} {P : Measure Ω}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure 1 1) P) {a : ℝ} (ha1 : 1 < a) :
    optLowerSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P = ⊤ := by
  rw [← scaledSkellam_optUpperVarProxy_eq_optLowerVarProxy hX a]
  exact scaledSkellam_optUpperSubPoissonVarProxy_of_one_lt hX ha1

/-- For `a > 1` and `X` symmetric Skellam with rates `(1, 1)`, the optimal two-sided
sub-Poisson variance proxy of `a * X` is `⊤`. -/
theorem scaledSkellam_optSubPoissonVarProxy_of_one_lt {X : Ω → ℤ} {P : Measure Ω}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure 1 1) P) {a : ℝ} (ha1 : 1 < a) :
    optSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P = ⊤ := by
  have hge := optUpperSubPoissonVarProxy_le_optSubPoissonVarProxy (fun ω ↦ a * (X ω : ℝ)) P
  rw [scaledSkellam_optUpperSubPoissonVarProxy_of_one_lt hX ha1] at hge
  exact top_unique hge

/-- For `a > 1` and `X` symmetric Skellam with rates `(1, 1)`, `a * X` is not sub-Poisson. -/
theorem scaledSkellam_not_isSubPoisson_of_one_lt {X : Ω → ℤ} {P : Measure Ω}
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure 1 1) P) {a : ℝ} (ha1 : 1 < a) :
    ¬ IsSubPoisson (fun ω ↦ a * (X ω : ℝ)) P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hZ_int : Integrable (fun ω ↦ a * (X ω : ℝ)) P := (integrable_skellam hX).const_mul a
  rw [isSubPoisson_iff_optSubPoissonVarProxy_lt_top hZ_int,
    scaledSkellam_optSubPoissonVarProxy_of_one_lt hX ha1]
  exact lt_irrefl ⊤

end ScaledSkellamExample

/-! ### Gaussian distribution -/

section GaussianExample

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_gaussian {X : Ω → ℝ} {P : Measure Ω} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (ProbabilityTheory.gaussianReal μ v) P) : Integrable X P :=
  hX.integrable ((memLp_id_gaussianReal 1).integrable le_rfl)

/-- A Gaussian random variable `gaussianReal μ v` has two-sided sub-Gaussian MGF with variance
proxy `v`. -/
theorem gaussian_hasTwoSidedSubGaussianMGF {X : Ω → ℝ} {P : Measure Ω} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (ProbabilityTheory.gaussianReal μ v) P) :
    HasTwoSidedSubGaussianMGF X v P := by
  have hX_int : Integrable X P := integrable_gaussian hX
  have hmean : P[X] = μ := hX.integral_eq.trans integral_id_gaussianReal
  have hX_sub : HasLaw (fun ω ↦ X ω - P[X]) (ProbabilityTheory.gaussianReal 0 v) P := by
    have hsub := ProbabilityTheory.gaussianReal_sub_const hX P[X]
    convert hsub using 2
    rw [hmean, sub_self]
  refine hasTwoSidedSubGaussianMGF_iff_forall.mpr ⟨hX_int, fun lam ↦ ?_, fun lam ↦ ?_⟩
  · exact hX_sub.integrable_fun_comp (integrable_exp_mul_gaussianReal lam)
  · rw [mgf_gaussianReal hX_sub lam]
    simp

/-- The optimal two-sided sub-Gaussian variance proxy of a `gaussianReal μ v` random variable is
`v`. -/
theorem gaussian_optSubGaussianVarProxy {X : Ω → ℝ} {P : Measure Ω} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (ProbabilityTheory.gaussianReal μ v) P) :
    optSubGaussianVarProxy X P = (v : ℝ≥0∞) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := integrable_gaussian hX
  have hvar : Var[X; P] = (v : ℝ) := hX.variance_eq.trans variance_id_gaussianReal
  have hle : optSubGaussianVarProxy X P ≤ (v : ℝ≥0∞) :=
    (optSubGaussianVarProxy_le_coe_iff hX_int v).mpr (gaussian_hasTwoSidedSubGaussianMGF hX)
  have hge : (v : ℝ≥0∞) ≤ optSubGaussianVarProxy X P := by
    have hv := ofReal_variance_le_optSubPoissonVarProxy hX_int
    rw [hvar, ENNReal.ofReal_coe_nnreal] at hv
    exact hv.trans (optSubPoissonVarProxy_le_optSubGaussianVarProxy X P)
  exact le_antisymm hle hge

/-- The optimal upper sub-Gaussian variance proxy of a `gaussianReal μ v` random variable is
`v`. -/
theorem gaussian_optUpperSubGaussianVarProxy {X : Ω → ℝ} {P : Measure Ω} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (ProbabilityTheory.gaussianReal μ v) P) :
    optUpperSubGaussianVarProxy X P = (v : ℝ≥0∞) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := integrable_gaussian hX
  have hvar : Var[X; P] = (v : ℝ) := hX.variance_eq.trans variance_id_gaussianReal
  have hle : optUpperSubGaussianVarProxy X P ≤ (v : ℝ≥0∞) :=
    (optUpperSubGaussianVarProxy_le_optSubGaussianVarProxy X P).trans_eq
      (gaussian_optSubGaussianVarProxy hX)
  have hge : (v : ℝ≥0∞) ≤ optUpperSubGaussianVarProxy X P := by
    have hv := ofReal_variance_le_optUpperSubPoissonVarProxy hX_int
    rw [hvar, ENNReal.ofReal_coe_nnreal] at hv
    exact hv.trans (optUpperSubPoissonVarProxy_le_optUpperSubGaussianVarProxy X P)
  exact le_antisymm hle hge

/-- The optimal lower sub-Gaussian variance proxy of a `gaussianReal μ v` random variable is
`v`. -/
theorem gaussian_optLowerSubGaussianVarProxy {X : Ω → ℝ} {P : Measure Ω} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (ProbabilityTheory.gaussianReal μ v) P) :
    optLowerSubGaussianVarProxy X P = (v : ℝ≥0∞) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := integrable_gaussian hX
  have hvar : Var[X; P] = (v : ℝ) := hX.variance_eq.trans variance_id_gaussianReal
  have hle : optLowerSubGaussianVarProxy X P ≤ (v : ℝ≥0∞) :=
    (optLowerSubGaussianVarProxy_le_optSubGaussianVarProxy X P).trans_eq
      (gaussian_optSubGaussianVarProxy hX)
  have hge : (v : ℝ≥0∞) ≤ optLowerSubGaussianVarProxy X P := by
    have hv := ofReal_variance_le_optLowerSubPoissonVarProxy hX_int
    rw [hvar, ENNReal.ofReal_coe_nnreal] at hv
    exact hv.trans (optLowerSubPoissonVarProxy_le_optLowerSubGaussianVarProxy X P)
  exact le_antisymm hle hge

/-- The optimal upper sub-Poisson variance proxy of a `gaussianReal μ v` random variable is `v`. -/
theorem gaussian_optUpperSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (ProbabilityTheory.gaussianReal μ v) P) :
    optUpperSubPoissonVarProxy X P = (v : ℝ≥0∞) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := integrable_gaussian hX
  have hvar : Var[X; P] = (v : ℝ) := hX.variance_eq.trans variance_id_gaussianReal
  have hle : optUpperSubPoissonVarProxy X P ≤ (v : ℝ≥0∞) := by
    calc
      optUpperSubPoissonVarProxy X P ≤ optSubPoissonVarProxy X P :=
        optUpperSubPoissonVarProxy_le_optSubPoissonVarProxy X P
      _ ≤ optSubGaussianVarProxy X P := optSubPoissonVarProxy_le_optSubGaussianVarProxy X P
      _ = (v : ℝ≥0∞) := gaussian_optSubGaussianVarProxy hX
  have hge : (v : ℝ≥0∞) ≤ optUpperSubPoissonVarProxy X P := by
    have hv := ofReal_variance_le_optUpperSubPoissonVarProxy hX_int
    rwa [hvar, ENNReal.ofReal_coe_nnreal] at hv
  exact le_antisymm hle hge

/-- The optimal lower sub-Poisson variance proxy of a `gaussianReal μ v` random variable is `v`. -/
theorem gaussian_optLowerSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (ProbabilityTheory.gaussianReal μ v) P) :
    optLowerSubPoissonVarProxy X P = (v : ℝ≥0∞) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := integrable_gaussian hX
  have hvar : Var[X; P] = (v : ℝ) := hX.variance_eq.trans variance_id_gaussianReal
  have hle : optLowerSubPoissonVarProxy X P ≤ (v : ℝ≥0∞) := by
    calc
      optLowerSubPoissonVarProxy X P ≤ optSubPoissonVarProxy X P :=
        optLowerSubPoissonVarProxy_le_optSubPoissonVarProxy X P
      _ ≤ optSubGaussianVarProxy X P := optSubPoissonVarProxy_le_optSubGaussianVarProxy X P
      _ = (v : ℝ≥0∞) := gaussian_optSubGaussianVarProxy hX
  have hge : (v : ℝ≥0∞) ≤ optLowerSubPoissonVarProxy X P := by
    have hv := ofReal_variance_le_optLowerSubPoissonVarProxy hX_int
    rwa [hvar, ENNReal.ofReal_coe_nnreal] at hv
  exact le_antisymm hle hge

/-- The optimal two-sided sub-Poisson variance proxy of a `gaussianReal μ v` random variable is
`v`. -/
theorem gaussian_optSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (ProbabilityTheory.gaussianReal μ v) P) :
    optSubPoissonVarProxy X P = (v : ℝ≥0∞) := by
  rw [optSubPoissonVarProxy_eq_sup, gaussian_optUpperSubPoissonVarProxy hX,
    gaussian_optLowerSubPoissonVarProxy hX, sup_idem]

/-- Every Gaussian random variable is sub-Poisson. -/
theorem gaussian_isSubPoisson {X : Ω → ℝ} {P : Measure Ω} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (ProbabilityTheory.gaussianReal μ v) P) :
    IsSubPoisson X P :=
  ⟨v, (gaussian_hasTwoSidedSubGaussianMGF hX).hasSubPoissonMGF⟩

end GaussianExample

/-! ### Exponential distribution -/

section ExponentialExample

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_exponential {X : Ω → ℝ} {P : Measure Ω} {a : ℝ} (ha : 0 < a)
    (hX : HasLaw X (ProbabilityTheory.expMeasure a) P) : Integrable X P := by
  have hid : IdentDistrib X (fun x : ℝ ↦ x) P (ProbabilityTheory.expMeasure a) :=
    hX.identDistrib HasLaw.id
  have hId : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure a) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure ha 1
  exact hid.integrable_iff.mpr hId

private lemma integrable_exp_mul_sub_mean_exponential_iff {X : Ω → ℝ} {P : Measure Ω} {a : ℝ}
    (ha : 0 < a) (hX : HasLaw X (ProbabilityTheory.expMeasure a) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * (X ω - P[X]))) P ↔ t < a := by
  have hid : IdentDistrib X (fun x : ℝ ↦ x) P (ProbabilityTheory.expMeasure a) :=
    hX.identDistrib HasLaw.id
  have hmean : P[X] = a⁻¹ := by
    rw [hid.integral_eq, TauCeti.Probability.integral_id_expMeasure ha]
  have hid_sub : IdentDistrib (fun ω ↦ X ω - P[X]) (fun x : ℝ ↦ x - a⁻¹) P
      (ProbabilityTheory.expMeasure a) := by
    rw [hmean]
    exact hid.sub_const a⁻¹
  have h1 : Integrable (fun ω ↦ Real.exp (t * (X ω - P[X]))) P ↔
      Integrable (fun x : ℝ ↦ Real.exp (t * (x - a⁻¹))) (ProbabilityTheory.expMeasure a) :=
    (hid_sub.comp (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (t * x))).integrable_iff
  have heq : (fun x : ℝ ↦ Real.exp (t * (x - a⁻¹))) =
      fun x : ℝ ↦ Real.exp (-t * a⁻¹) * Real.exp (t * x) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Integrable (fun x : ℝ ↦ Real.exp (t * (x - a⁻¹))) (ProbabilityTheory.expMeasure a) ↔
      Integrable (fun x : ℝ ↦ Real.exp (t * x)) (ProbabilityTheory.expMeasure a) := by
    rw [heq]
    constructor
    · intro h
      have heq' : (fun x : ℝ ↦ Real.exp (t * x)) =
          fun x : ℝ ↦ Real.exp (t * a⁻¹) * (Real.exp (-t * a⁻¹) * Real.exp (t * x)) := by
        ext x
        rw [← mul_assoc, ← Real.exp_add]
        simp
      rw [heq']
      exact h.const_mul _
    · intro h
      exact h.const_mul _
  exact h1.trans (h2.trans (TauCeti.Probability.integrable_exp_mul_expMeasure_iff ha))

/-- A positive-rate exponential random variable has infinite optimal upper sub-Poisson variance
proxy. -/
theorem exponential_optUpperSubPoissonVarProxy_eq_top {X : Ω → ℝ} {P : Measure Ω} {a : ℝ}
    (ha : 0 < a) (hX : HasLaw X (ProbabilityTheory.expMeasure a) P) :
    optUpperSubPoissonVarProxy X P = ⊤ := by
  have hX_int := integrable_exponential ha hX
  have hnot : ¬ Integrable (fun ω ↦ Real.exp (a * (X ω - P[X]))) P := by
    rw [integrable_exp_mul_sub_mean_exponential_iff ha hX a]
    exact lt_irrefl a
  have hemgf : eMgf (fun ω ↦ X ω - P[X]) P a = ⊤ :=
    (eMgf_eq_top_iff_not_integrable (hX_int.aemeasurable.sub_const _) a).mpr hnot
  have hratio : eRatioSubPoisson X P a = ⊤ := by
    simp [eRatioSubPoisson_def, hemgf]
  have hge : eRatioSubPoisson X P a ≤ optUpperSubPoissonVarProxy X P := by
    rw [optUpperSubPoissonVarProxy_def]
    exact le_iSup (fun (μ : {μ : ℝ // 0 < μ}) ↦ eRatioSubPoisson X P μ.1) ⟨a, ha⟩
  rw [hratio] at hge
  exact top_unique hge

/-- A positive-rate exponential random variable is not upper sub-Poisson. -/
theorem exponential_not_isUpperSubPoisson {X : Ω → ℝ} {P : Measure Ω} {a : ℝ} (ha : 0 < a)
    (hX : HasLaw X (ProbabilityTheory.expMeasure a) P) :
    ¬ IsUpperSubPoisson X P := by
  have hExp : IsProbabilityMeasure (ProbabilityTheory.expMeasure a) :=
    isProbabilityMeasure_expMeasure ha
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int := integrable_exponential ha hX
  rw [isUpperSubPoisson_iff_optUpperSubPoissonVarProxy_lt_top hX_int,
    exponential_optUpperSubPoissonVarProxy_eq_top ha hX]
  exact lt_irrefl ⊤

/-- A positive-rate exponential random variable is not sub-Poisson. -/
theorem exponential_not_isSubPoisson {X : Ω → ℝ} {P : Measure Ω} {a : ℝ} (ha : 0 < a)
    (hX : HasLaw X (ProbabilityTheory.expMeasure a) P) :
    ¬ IsSubPoisson X P :=
  fun h ↦ exponential_not_isUpperSubPoisson ha hX h.isUpperSubPoisson

/-- A positive-rate exponential random variable has lower sub-Poisson MGF with variance proxy
`(a ^ 2)⁻¹`. -/
theorem exponential_hasLowerSubPoissonMGF {X : Ω → ℝ} {P : Measure Ω} {a : ℝ} (ha : 0 < a)
    (hX : HasLaw X (ProbabilityTheory.expMeasure a) P) :
    HasLowerSubPoissonMGF X ⟨(a ^ 2)⁻¹, by positivity⟩ P := by
  have hX_int := integrable_exponential ha hX
  have hid : IdentDistrib X (fun x : ℝ ↦ x) P (ProbabilityTheory.expMeasure a) :=
    hX.identDistrib HasLaw.id
  have hmean : P[X] = a⁻¹ := by
    rw [hid.integral_eq, TauCeti.Probability.integral_id_expMeasure ha]
  refine hasLowerSubPoissonMGF_of_nonpos hX_int (fun lam hlam ↦ ?_) (fun lam hlam ↦ ?_)
  · exact (integrable_exp_mul_sub_mean_exponential_iff ha hX lam).mpr (by linarith)
  · set u : ℝ := -lam
    have hu : 0 ≤ u := neg_nonneg.mpr hlam
    have hid_sub : IdentDistrib (fun ω ↦ X ω - P[X]) (fun x : ℝ ↦ x - a⁻¹) P
        (ProbabilityTheory.expMeasure a) := by
      rw [hmean]
      exact hid.sub_const a⁻¹
    have hsub : (fun x : ℝ ↦ x - a⁻¹) = fun x : ℝ ↦ x + (-a⁻¹) := by
      ext x
      ring
    have hlt_a : lam < a := by linarith
    have hmgf_eq : mgf (fun ω ↦ X ω - P[X]) P lam =
        Real.exp (u / a - Real.log (1 + u / a)) := by
      rw [mgf_congr_identDistrib hid_sub, hsub, mgf_add_const]
      change mgf id (ProbabilityTheory.expMeasure a) lam * Real.exp (lam * -a⁻¹) = _
      rw [TauCeti.Probability.mgf_id_expMeasure ha hlt_a]
      have ha_add : 0 < a + u := by linarith
      have h1_add : 0 < 1 + u / a := by positivity
      have hdiv_eq : a / (a - lam) = (1 + u / a)⁻¹ := by
        have hlam_eq : lam = -u := by dsimp only [u]; ring
        rw [hlam_eq]
        field_simp [ha.ne', ha_add.ne']
        ring
      rw [hdiv_eq, Real.exp_sub, Real.exp_log h1_add, div_eq_inv_mul, mul_comm]
      congr 2
      dsimp only [u]
      ring
    have hlog_bound : u / a - Real.log (1 + u / a) ≤
        (a ^ 2)⁻¹ * ProbabilityTheory.bennettPhi u := by
      have h1 := log_one_add_ge_sub_sq_div_two (div_nonneg hu ha.le)
      have h2 := sq_div_two_le_bennettPhi hu
      have hsq_eq : (u / a) ^ 2 / 2 = (a ^ 2)⁻¹ * (u ^ 2 / 2) := by
        field_simp [ha.ne']
      have h3 : (a ^ 2)⁻¹ * (u ^ 2 / 2) ≤ (a ^ 2)⁻¹ * ProbabilityTheory.bennettPhi u :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    rw [hmgf_eq]
    exact Real.exp_le_exp.mpr hlog_bound

/-- The optimal lower sub-Poisson variance proxy of a positive-rate exponential random variable is
`(a ^ 2)⁻¹`. -/
theorem exponential_optLowerSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {a : ℝ} (ha : 0 < a)
    (hX : HasLaw X (ProbabilityTheory.expMeasure a) P) :
    optLowerSubPoissonVarProxy X P = ENNReal.ofReal ((a ^ 2)⁻¹) := by
  have hExp : IsProbabilityMeasure (ProbabilityTheory.expMeasure a) :=
    isProbabilityMeasure_expMeasure ha
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int := integrable_exponential ha hX
  have hvar : Var[X; P] = (a ^ 2)⁻¹ :=
    hX.variance_eq.trans (TauCeti.Probability.variance_id_expMeasure ha)
  have hle : optLowerSubPoissonVarProxy X P ≤ ENNReal.ofReal ((a ^ 2)⁻¹) := by
    have h1 := (optLowerSubPoissonVarProxy_le_coe_iff hX_int ⟨(a ^ 2)⁻¹, by positivity⟩).mpr
      (exponential_hasLowerSubPoissonMGF ha hX)
    exact h1.trans_eq ENNReal.ofReal_coe_nnreal.symm
  have hge : ENNReal.ofReal ((a ^ 2)⁻¹) ≤ optLowerSubPoissonVarProxy X P := by
    have hv := ofReal_variance_le_optLowerSubPoissonVarProxy hX_int
    rwa [hvar] at hv
  exact le_antisymm hle hge

/-- Every positive-rate exponential random variable is lower sub-Poisson. -/
theorem exponential_isLowerSubPoisson {X : Ω → ℝ} {P : Measure Ω} {a : ℝ} (ha : 0 < a)
    (hX : HasLaw X (ProbabilityTheory.expMeasure a) P) :
    IsLowerSubPoisson X P := by
  have hExp : IsProbabilityMeasure (ProbabilityTheory.expMeasure a) :=
    isProbabilityMeasure_expMeasure ha
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int := integrable_exponential ha hX
  rw [isLowerSubPoisson_iff_optLowerSubPoissonVarProxy_lt_top hX_int,
    exponential_optLowerSubPoissonVarProxy ha hX]
  exact ENNReal.ofReal_lt_top

end ExponentialExample

/-! ### Separation witnesses -/

section SeparationWitnesses

/-- The class of sub-Poisson random variables is not closed under arbitrary positive scalar
multiplication: for `Y = Int.cast` under the symmetric Skellam law `skellamMeasure 1 1`, `Y` is
sub-Poisson while `2 * Y` is not. -/
theorem exists_isSubPoisson_not_isSubPoisson_const_mul :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Ω → ℝ) (a : ℝ), IsSubPoisson Y P ∧ ¬ IsSubPoisson (fun ω ↦ a * Y ω) P :=
  ⟨ℤ, inferInstance, TauCeti.Probability.skellamMeasure 1 1, inferInstance, Int.cast, 2,
    skellam_isSubPoisson HasLaw.id,
    scaledSkellam_not_isSubPoisson_of_one_lt HasLaw.id (by norm_num)⟩

/-- Sub-Poissonity does not imply two-sided sub-Gaussianity, witnessed by `Po(ℝ, 1)` on `ℝ`. -/
theorem exists_isSubPoisson_not_isTwoSidedSubGaussian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ), IsSubPoisson X P ∧ ¬ IsTwoSidedSubGaussian X P :=
  ⟨ℝ, inferInstance, Po(ℝ, (1 : ℝ≥0)), inferInstance, id,
    poisson_isSubPoisson HasLaw.id, poisson_not_isTwoSidedSubGaussian zero_lt_one HasLaw.id⟩

/-- Lower sub-Poissonity does not imply upper sub-Poissonity, witnessed by `expMeasure 1` on
`ℝ`. -/
theorem exists_isLowerSubPoisson_not_isUpperSubPoisson :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ), IsLowerSubPoisson X P ∧ ¬ IsUpperSubPoisson X P := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  exact ⟨ℝ, inferInstance, ProbabilityTheory.expMeasure 1, hprob, id,
    exponential_isLowerSubPoisson zero_lt_one HasLaw.id,
    exponential_not_isUpperSubPoisson zero_lt_one HasLaw.id⟩

end SeparationWitnesses

end Papers.arxiv_2508_12103
