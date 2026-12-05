module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2503_16239.AlgebraicProperties
public import Papers.arxiv_2503_16239.NormBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Perturbation Formula and Nilpotent Difference Characterization

This module formalizes Sections 5.1–5.4 of Shih-Yu Chang, *Generalized Double Operator Integrals:
Finite Dimensions* (`arXiv:2503.16239v1`), covering the analytic divided difference, the GDOI
perturbation formula, the nilpotent-part discrepancy `muTerm`, and nilpotency criteria:

1. **Analytic divided difference (`dividedDiff`)**: `dividedDiff f (z₁, z₂) = ∫ t in (0 : ℝ)..1,
   deriv f ((1 - t) • z₂ + t • z₁)`, which agrees with `(f z₁ - f z₂) / (z₁ - z₂)` off the diagonal
   `z₁ ≠ z₂`, equals `deriv f z` on the diagonal, and is jointly analytic on `Metric.ball 0 R ×ˢ
   Metric.ball 0 R` whenever `f` is analytic on `Metric.ball 0 R`.
2. **Perturbation formulas (Theorem 5 & Corollary 1)**:
   `matrixFun f X₁ * Y - Y * matrixFun f X₂ = gdoi (dividedDiff f) X₁ X₂ (X₁ * Y - Y * X₂)`
   (`pert_formula_dividedDiff`) and its disjoint-spectra form (`pert_formula`, `pert_formula_diff`),
   valid for arbitrary complex matrices without disjointness assumptions via `dividedDiff`.
3. **Difference against conventional semisimple DOI (Theorem 6 & Eq. `eq:extra nilpotent term`)**:
   `gdoi (dividedDiff f) X₁ X₂ (X₁ - X₂) = convDOI (dividedDiff f) (semisimplePart X₁)
   (semisimplePart X₂) (semisimplePart X₁ - semisimplePart X₂) + muTerm f X₁ X₂`, where
   `muTerm f X₁ X₂` captures the higher-order nilpotent difference. We also formalize a `2 × 2`
   counterexample (`counterexample_thm_pert_formula_diff_doi`) showing why substituting
   `nilpotentPart X_j` as the GDOI parameter matrix fails for nonzero eigenvalues.
4. **Deviation triple and nilpotency criteria (Propositions 2–4)**:
   `deviationTriple`, `muTerm_eq_zero_of_isHermitian`, counterexample to `triple = 0 →
   IsHermitian` (`counterexample_prop_gdoi_div_doi_hermitian`), strict upper/lower triangular
   nilpotency bounds (`muTerm_isNilpotent_of_strictUpperTriangular`,
   `muTerm_isNilpotent_of_strictLowerTriangular` + sharpness counterexample
   `counterexample_prop_strict_triangular_exact_degree`), and commuting nilpotent bounds
   (`muTerm_isNilpotent_of_commute` + counterexample `counterexample_prop_commutative_exact_index`
   showing the sharp index bound is `≤ min (Fintype.card ι) (m₁ + m₂ - 1)`).

## Main declarations

* `Papers.arxiv_2503_16239.dividedDiff`, `Papers.arxiv_2503_16239.sub_mul_dividedDiff`,
  `Papers.arxiv_2503_16239.dividedDiff_eq_div`,
  `Papers.arxiv_2503_16239.analyticAt_dividedDiff`:
  analytic bivariate divided difference.
* `Papers.arxiv_2503_16239.pert_formula_dividedDiff`, `Papers.arxiv_2503_16239.pert_formula`,
  `Papers.arxiv_2503_16239.pert_formula_diff_dividedDiff`,
  `Papers.arxiv_2503_16239.pert_formula_diff`:
  Theorem 5 and Corollary 1.
* `Papers.arxiv_2503_16239.muTerm`,
  `Papers.arxiv_2503_16239.pert_formula_diff_eq_convDOI_add_muTerm`,
  `Papers.arxiv_2503_16239.counterexample_thm_pert_formula_diff_doi`: Theorem 6 and Eq.
  (`eq:extra nilpotent term in pertf`).
* `Papers.arxiv_2503_16239.deviationTriple`,
  `Papers.arxiv_2503_16239.muTerm_isNilpotent_of_strictUpperTriangular`,
  `Papers.arxiv_2503_16239.muTerm_isNilpotent_of_strictLowerTriangular`,
  `Papers.arxiv_2503_16239.muTerm_isNilpotent_of_commute`: Propositions 2–4.

## Source correspondence

* `SpecialCase_and_DOI_v6.tex`:
  - Theorem 5 (`\label{thm:pert formula}`, lines 945–1018), Corollary 1
    (`\label{cor:pert formula I}`, lines 1020–1034).
  - Theorem 6 (`\label{thm:pert formula diff DOI}`, lines 1040–1116), Eq.
    (`eq:extra nilpotent term in pertf`, line 1123).
  - Proposition 2 (`\label{prop: GDOI div DOI}`, lines 1198–1213), Proposition 3
    (`\label{prop: strict triangular form make mu nilpotent}`, lines 1232–1244), Proposition 4
    (`\label{prop: commutative make mu nilpotent}`, lines 1248–1280).

## Formalization Notes

* Theorem 6 (`\label{thm:pert formula diff DOI}`, Eq. `eq2:thm:pert formula diff DOI`, lines
  1060–1062): writing `T_{f(x₁)}^{X_{1,N}, X_{2,P}}(I) - T_{f(x₂)}^{X_{1,P}, X_{2,N}}(I)` uses
  `X_{j,N}` (whose spectrum is `{0}`) instead of keeping the eigenvalues `lam₁, lam₂` of `X₁, X₂`;
  see `counterexample_thm_pert_formula_diff_doi` and the faithful term `muTerm`.
* Proposition 2 (`\label{prop: GDOI div DOI}`, lines 1198–1213): `deviationTriple f X₁ X₂ = 0`
  (i.e. `muTerm f X₁ X₂ = 0`) does not force `X₁, X₂` to be Hermitian, as diagonalizable
  non-Hermitian matrices satisfy `muTerm = 0` even for `f = id` with disjoint spectra
  (`counterexample_prop_gdoi_div_doi_hermitian`).
* Proposition 3 (`\label{prop: strict triangular form make mu nilpotent}`, lines 1232–1244): when
  nilpotents are strictly upper/lower triangular, `nilpotencyClass (muTerm f X₁ X₂)` is bounded
  above by `n` (`muTerm_isNilpotent_of_strictUpperTriangular`), and need not equal (or even be
  bounded above by) `max_{lam₁, lam₂} (nilpotencyClass)`: on `Fin 3`, taking `X₁ = E₀₁`,
  `X₂ = 1 + E₁₂`, and `f = id` yields `nilpotencyClass (muTerm f X₁ X₂) = 3 > max(2, 2) = 2`
  (`counterexample_prop_strict_triangular_exact_degree`).
* Proposition 4 (`\label{prop: commutative make mu nilpotent}`, lines 1248–1280): the nilpotency
  index of `a • A₁ + b • A₂` when `A₁^{k₁} = 0`, `A₂^{k₂} = 0` is at most `k₁ + k₂ - 1` (since
  for `j = 0..k₁ + k₂ - 1`, either `j ≥ k₁` or `k₁ + k₂ - 1 - j ≥ k₂`), rather than `= min(n, k₁ +
  k₂)` (`counterexample_prop_commutative_exact_index`).
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Filter Finset Matrix Topology MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal NNReal

/-! ### 1. Analytic Divided Difference `dividedDiff` -/

section DividedDifference

/-- Bivariate divided difference
`f^{[1]}(z₁, z₂) = ∫ t in (0 : ℝ)..1, deriv f ((1 - t) • z₂ + t • z₁)`, which agrees with
`(f z₁ - f z₂) / (z₁ - z₂)` for `z₁ ≠ z₂` and `deriv f z` on the diagonal. -/
noncomputable def dividedDiff (f : ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, deriv f (((1 - t : ℝ) : ℂ) * p.2 + (t : ℂ) * p.1)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.dividedDiff`. -/
theorem dividedDiff_def (f : ℂ → ℂ) (z₁ z₂ : ℂ) :
    dividedDiff f (z₁, z₂) =
      ∫ t in (0 : ℝ)..1, deriv f (((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * z₁) := rfl

private lemma analyticAt_ball_convex {R : ℝ} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) R) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) R) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * z₁ ∈ Metric.ball (0 : ℂ) R := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [Metric.mem_ball, dist_zero_right] at hz₁ hz₂ ⊢
  calc
    ‖((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * z₁‖
        ≤ ‖((1 - t : ℝ) : ℂ) * z₂‖ + ‖(t : ℂ) * z₁‖ := norm_add_le _ _
    _ = (1 - t) * ‖z₂‖ + t * ‖z₁‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
    _ < (1 - t) * R + t * R := by
          rcases eq_or_lt_of_le ht0 with rfl | htpos
          · simp [hz₂]
          · rcases eq_or_lt_of_le ht1 with h10 | ht1pos
            · have ht1eq : t = 1 := by linarith
              subst ht1eq; simp [hz₁]
            · exact add_lt_add (mul_lt_mul_of_pos_left hz₂ ht1pos)
                (mul_lt_mul_of_pos_left hz₁ htpos)
    _ = R := by ring

/-- Factorization identity `(z₁ - z₂) * dividedDiff f (z₁, z₂) = f z₁ - f z₂` when `f` is analytic
on an open ball containing `z₁` and `z₂` (valid even when `z₁ = z₂`). -/
theorem sub_mul_dividedDiff {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) R) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) R) :
    (z₁ - z₂) * dividedDiff f (z₁, z₂) = f z₁ - f z₂ := by
  let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * z₁
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (z₁ - z₂) t := fun t ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
    have h1' : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ)) (-1 : ℂ) t := by
      simpa only [neg_zero] using h2.const_sub (1 : ℂ)
    have h1 : HasDerivAt (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) (-1 : ℂ) t := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using h1'
    have hsum : HasDerivAt (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) * z₂ + (s : ℂ) * z₁)
        ((-1 : ℂ) * z₂ + (1 : ℂ) * z₁) t :=
      (h1.mul_const z₂).add (h2.mul_const z₁)
    have hval : (-1 : ℂ) * z₂ + (1 : ℂ) * z₁ = z₁ - z₂ := by ring
    exact hval ▸ hsum
  have hcomp_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (γ s)) (deriv f (γ t) * (z₁ - z₂)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have han := hf (γ t) (analyticAt_ball_convex hz₁ hz₂ ht)
    exact han.differentiableAt.hasDerivAt.comp t (hγ_deriv t)
  have hcont_deriv : ContinuousOn (fun t : ℝ ↦ deriv f (γ t) * (z₁ - z₂)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hderiv_an : AnalyticOnNhd ℂ (deriv f) (Metric.ball (0 : ℂ) R) :=
      fun z hz ↦ (hf z hz).deriv
    have hγ_cont : Continuous γ :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
    exact ((hderiv_an.continuousOn.comp hγ_cont.continuousOn
      fun t ht ↦ analyticAt_ball_convex hz₁ hz₂ ht)).mul continuousOn_const
  have hint : IntervalIntegrable (fun t : ℝ ↦ deriv f (γ t) * (z₁ - z₂)) volume 0 1 :=
    hcont_deriv.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint
  rw [intervalIntegral.integral_mul_const] at hftc
  have h0 : γ 0 = z₂ := by simp [γ]
  have h1 : γ 1 = z₁ := by simp [γ]
  rw [h1, h0] at hftc
  rw [mul_comm, ← hftc]; rfl

/-- Off the diagonal `z₁ ≠ z₂`, `dividedDiff f (z₁, z₂) = (f z₁ - f z₂) / (z₁ - z₂)`. -/
theorem dividedDiff_eq_div {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) R) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) R) (hne : z₁ ≠ z₂) :
    dividedDiff f (z₁, z₂) = (f z₁ - f z₂) / (z₁ - z₂) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hne)
    ((mul_comm _ _).trans (sub_mul_dividedDiff hf hz₁ hz₂))

/-- On the diagonal `z₁ = z₂ = z`, `dividedDiff f (z, z) = deriv f z`. -/
@[simp, grind =]
theorem dividedDiff_diag (f : ℂ → ℂ) (z : ℂ) :
    dividedDiff f (z, z) = deriv f z := by
  have hconst : ∀ t : ℝ, deriv f (((1 - t : ℝ) : ℂ) * z + (t : ℂ) * z) = deriv f z := fun t ↦ by
    congr 1; push_cast; ring
  rw [dividedDiff_def]
  simp_rw [hconst]
  simp

/-- Monomial divided-difference identity:
`dividedDiff (fun z ↦ z ^ k) (z₁, z₂) = monomialDivDiff k z₁ z₂`. -/
theorem dividedDiff_pow (k : ℕ) (z₁ z₂ : ℂ) :
    dividedDiff (fun z ↦ z ^ k) (z₁, z₂) = monomialDivDiff k z₁ z₂ := by
  by_cases hne : z₁ = z₂
  · subst hne
    rw [dividedDiff_diag, monomialDivDiff_diag, (hasDerivAt_pow k z₁).deriv]
  · have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ k) (Metric.ball (0 : ℂ) (max ‖z₁‖ ‖z₂‖ + 1)) :=
      fun z _ ↦ analyticAt_id.pow k
    have hz₁ : z₁ ∈ Metric.ball (0 : ℂ) (max ‖z₁‖ ‖z₂‖ + 1) := by
      simp [Metric.mem_ball]; linarith [le_max_left ‖z₁‖ ‖z₂‖]
    have hz₂ : z₂ ∈ Metric.ball (0 : ℂ) (max ‖z₁‖ ‖z₂‖ + 1) := by
      simp [Metric.mem_ball]; linarith [le_max_right ‖z₁‖ ‖z₂‖]
    rw [dividedDiff_eq_div hf hz₁ hz₂ hne, monomialDivDiff_eq_div hne]

/-- If `f` is analytic on `Metric.ball (0 : ℂ) R`, then `dividedDiff f` is jointly complex-analytic
on `Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R`. -/
theorem analyticAt_dividedDiff {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) R) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) R) :
    AnalyticAt ℂ (dividedDiff f) (z₁, z₂) := by
  have hderiv_an : AnalyticOnNhd ℂ (deriv f) (Metric.ball (0 : ℂ) R) :=
    fun w hw ↦ (hf w hw).deriv
  let K : Set ℂ := ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  let g : ℝ → ℂ := fun _ ↦ 1
  have hg : Integrable g (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by simp [g]
  let φc : ℝ → ℂ := fun t ↦ (max 0 (min 1 t) : ℝ)
  have hφc_cont : Continuous φc :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
  have hφcK : ∀ t : ℝ, φc t ∈ K := fun t ↦
    ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
  let F : (ℂ × ℂ) × ℂ → ℂ := fun x ↦ deriv f ((1 - x.2) * x.1.2 + x.2 * x.1.1)
  have hF : ∀ y ∈ K, AnalyticAt ℂ F ((z₁, z₂), y) := by
    rintro y ⟨t, ht, rfl⟩
    have hpt : ((1 - (t : ℂ)) * z₂ + (t : ℂ) * z₁) ∈ Metric.ball (0 : ℂ) R := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
        analyticAt_ball_convex hz₁ hz₂ ht
    have haff : AnalyticAt ℂ (fun x : (ℂ × ℂ) × ℂ ↦ (1 - x.2) * x.1.2 + x.2 * x.1.1)
        ((z₁, z₂), (t : ℂ)) := by
      have hx1 : AnalyticAt ℂ (fun x : (ℂ × ℂ) × ℂ ↦ x.1.1) ((z₁, z₂), (t : ℂ)) :=
        analyticAt_fst.comp analyticAt_fst
      have hx2 : AnalyticAt ℂ (fun x : (ℂ × ℂ) × ℂ ↦ x.1.2) ((z₁, z₂), (t : ℂ)) :=
        analyticAt_snd.comp analyticAt_fst
      have hy : AnalyticAt ℂ (fun x : (ℂ × ℂ) × ℂ ↦ x.2) ((z₁, z₂), (t : ℂ)) := analyticAt_snd
      exact ((analyticAt_const.sub hy).mul hx2).add (hy.mul hx1)
    exact (hderiv_an _ hpt).comp_of_eq haff rfl
  have han := TauCeti.analyticAt_integral_smul (V := ℂ × ℂ) (Y := ℂ) (E := ℂ)
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) hK hφc_cont hφcK hF hg
  refine han.congr (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [dividedDiff, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht01 : 0 ≤ t ∧ t ≤ 1 := ⟨ht.1.le, ht.2⟩
  have hmin : max 0 (min 1 t) = t := by
    rw [min_eq_right ht01.2, max_eq_right ht01.1]
  simp only [g, one_smul, F, φc, hmin, Complex.ofReal_sub, Complex.ofReal_one]

end DividedDifference

/-! ### 2. Perturbation Formulas (Theorem 5 and Corollary 1) -/

section PerturbationFormula

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma gdoi_fst_eq_mul_left (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoi Prod.fst X₁ X₂ Y = X₁ * Y := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gdoi_eq_sum_of_le Prod.fst X₁ X₂ Y (M₁ := fun _ ↦ Fintype.card ι + 2)
    (M₂ := fun _ ↦ Fintype.card ι + 2)
    (fun lam _ ↦ (nilpotencyClass_spectralNilp_le_card X₁ lam).trans (Nat.le_add_right _ 2))
    (fun lam _ ↦ (nilpotencyClass_spectralNilp_le_card X₂ lam).trans (Nat.le_add_right _ 2))]
  have hinner : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      (∑ q₁ ∈ Finset.range (Fintype.card ι + 2),
        ∑ q₂ ∈ Finset.range (Fintype.card ι + 2),
          (bivarPartialDeriv q₁ q₂ Prod.fst lam₁ lam₂ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)) =
      (lam₁ • spectralProj X₁ lam₁ + spectralNilp X₁ lam₁) * Y * spectralProj X₂ lam₂ := by
    intro lam₁ _ lam₂ _
    have hq2 : ∀ q₁ ∈ Finset.range (Fintype.card ι + 2),
        (∑ q₂ ∈ Finset.range (Fintype.card ι + 2),
          (bivarPartialDeriv q₁ q₂ Prod.fst lam₁ lam₂ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)) =
        (bivarPartialDeriv q₁ 0 Prod.fst lam₁ lam₂ / (q₁.factorial : ℂ)) •
          (spectralFactor X₁ lam₁ q₁ * Y * spectralProj X₂ lam₂) := fun q₁ _ ↦ by
      rw [Finset.sum_eq_single 0]
      · simp [spectralFactor_zero]
      · intro q₂ _ hq2; rw [bivarPartialDeriv_fst, ite_eq_right hq2, zero_div, zero_smul]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
    rw [Finset.sum_congr rfl hq2, Finset.sum_range_succ', Finset.sum_range_succ']
    have hq0 : ∑ k ∈ Finset.range (Fintype.card ι),
        (bivarPartialDeriv (k + 1 + 1) 0 Prod.fst lam₁ lam₂ / ((k + 1 + 1).factorial : ℂ)) •
          (spectralFactor X₁ lam₁ (k + 1 + 1) * Y * spectralProj X₂ lam₂) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [bivarPartialDeriv_fst]; simp
    rw [hq0, zero_add, bivarPartialDeriv_fst, bivarPartialDeriv_fst]
    simp [spectralFactor_zero, spectralFactor_of_ne_zero, add_mul, add_comm]
  rw [Finset.sum_congr rfl fun lam₁ h₁ ↦ Finset.sum_congr rfl fun lam₂ h₂ ↦ hinner lam₁ h₁ lam₂ h₂]
  simp_rw [← Finset.mul_sum, sum_spectralProj, mul_one, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← eq_sum_spectralProj_add_sum_spectralNilp X₁]

private lemma gdoi_snd_eq_mul_right (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoi Prod.snd X₁ X₂ Y = Y * X₂ := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gdoi_eq_sum_of_le Prod.snd X₁ X₂ Y (M₁ := fun _ ↦ Fintype.card ι + 2)
    (M₂ := fun _ ↦ Fintype.card ι + 2)
    (fun lam _ ↦ (nilpotencyClass_spectralNilp_le_card X₁ lam).trans (Nat.le_add_right _ 2))
    (fun lam _ ↦ (nilpotencyClass_spectralNilp_le_card X₂ lam).trans (Nat.le_add_right _ 2))]
  have hinner : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      (∑ q₁ ∈ Finset.range (Fintype.card ι + 2),
        ∑ q₂ ∈ Finset.range (Fintype.card ι + 2),
          (bivarPartialDeriv q₁ q₂ Prod.snd lam₁ lam₂ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)) =
      spectralProj X₁ lam₁ * Y * (lam₂ • spectralProj X₂ lam₂ + spectralNilp X₂ lam₂) := by
    intro lam₁ _ lam₂ _
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hq0 : ∑ k ∈ Finset.range (Fintype.card ι),
          (bivarPartialDeriv 0 (k + 1 + 1) Prod.snd lam₁ lam₂ /
            (((0 : ℕ).factorial : ℂ) * ((k + 1 + 1).factorial : ℂ))) •
            (spectralFactor X₁ lam₁ 0 * Y * spectralFactor X₂ lam₂ (k + 1 + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [bivarPartialDeriv_snd]; simp
      rw [hq0, zero_add, bivarPartialDeriv_snd, bivarPartialDeriv_snd]
      simp [spectralFactor_zero, spectralFactor_of_ne_zero, mul_add, add_comm]
    · intro q₁ _ hq1
      exact Finset.sum_eq_zero fun q₂ _ ↦ by
        rw [bivarPartialDeriv_snd, ite_eq_right hq1, zero_div, zero_smul]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
  rw [Finset.sum_congr rfl fun lam₁ h₁ ↦ Finset.sum_congr rfl fun lam₂ h₂ ↦ hinner lam₁ h₁ lam₂ h₂]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_spectralProj, one_mul]
  rw [← Finset.mul_sum]
  have hsum₂ :
      ∑ lam₂ ∈ eigFinset X₂, (lam₂ • spectralProj X₂ lam₂ + spectralNilp X₂ lam₂) = X₂ := by
    rw [Finset.sum_add_distrib, ← eq_sum_spectralProj_add_sum_spectralNilp X₂]
  rw [hsum₂]

private lemma gdoi_comp_fst_eq_matrixFun_mul (f : ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoi (fun p ↦ f p.1) X₁ X₂ Y = matrixFun f X₁ * Y := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gdoi_def, matrixFun_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun lam₁ _ ↦ ?_
  rw [Finset.sum_mul]
  have hinner : ∀ lam₂ ∈ eigFinset X₂,
      (∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
          (bivarPartialDeriv q₁ q₂ (fun p ↦ f p.1) lam₁ lam₂ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)) =
      ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        (iteratedDeriv q₁ f lam₁ / (q₁.factorial : ℂ)) •
          ((spectralProj X₁ lam₁ * (spectralNilp X₁ lam₁) ^ q₁) * Y * spectralProj X₂ lam₂) := by
    intro lam₂ _
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.sum_eq_single 0]
    · simp [bivarPartialDeriv_comp_fst, spectralFactor_zero,
        spectralProj_mul_spectralNilp_pow_eq_spectralFactor]
    · intro q₂ _ hq2
      rw [bivarPartialDeriv_comp_fst, ite_eq_right hq2, zero_div, zero_smul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (one_le_nilpotencyClass_spectralNilp X₂ lam₂)) h0
  rw [Finset.sum_congr rfl fun lam₂ h₂ ↦ hinner lam₂ h₂, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  simp only [← Finset.smul_sum, ← Finset.mul_sum, sum_spectralProj, mul_one,
    spectralProj_mul_spectralNilp_pow_eq_spectralFactor, smul_mul_assoc]

private lemma gdoi_comp_snd_eq_mul_matrixFun (f : ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoi (fun p ↦ f p.2) X₁ X₂ Y = Y * matrixFun f X₂ := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gdoi_def, matrixFun_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam₂ _ ↦ ?_
  rw [Finset.mul_sum]
  have hinner : ∀ lam₁ ∈ eigFinset X₁,
      (∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
          (bivarPartialDeriv q₁ q₂ (fun p ↦ f p.2) lam₁ lam₂ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)) =
      ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        (iteratedDeriv q₂ f lam₂ / (q₂.factorial : ℂ)) •
          (spectralProj X₁ lam₁ * Y * (spectralProj X₂ lam₂ * (spectralNilp X₂ lam₂) ^ q₂)) := by
    intro lam₁ _
    rw [Finset.sum_eq_single 0]
    · refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      simp [bivarPartialDeriv_comp_snd, spectralFactor_zero,
        spectralProj_mul_spectralNilp_pow_eq_spectralFactor]
    · intro q₁ _ hq1
      exact Finset.sum_eq_zero fun q₂ _ ↦ by
        rw [bivarPartialDeriv_comp_snd, ite_eq_right hq1, zero_div, zero_smul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (one_le_nilpotencyClass_spectralNilp X₁ lam₁)) h0
  rw [Finset.sum_congr rfl fun lam₁ h₁ ↦ hinner lam₁ h₁, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  simp only [← Finset.smul_sum, ← Finset.sum_mul, sum_spectralProj, one_mul, mul_assoc,
    spectralProj_mul_spectralNilp_pow_eq_spectralFactor, mul_smul_comm]

/-- Perturbation formula with analytic `dividedDiff f`, valid without
assuming disjoint spectra for all `X₁, X₂` whose spectra lie in `Metric.ball 0 R`. -/
theorem pert_formula_dividedDiff {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R) (Y : Matrix ι ι ℂ) :
    matrixFun f X₁ * Y - Y * matrixFun f X₂ =
      gdoi (dividedDiff f) X₁ X₂ (X₁ * Y - Y * X₂) := by
  have hf1 : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ f p.1) (lam₁, lam₂) := fun lam₁ hl₁ _ _ ↦
    (hf lam₁ (hX₁ lam₁ hl₁)).comp analyticAt_fst
  have hf2 : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ f p.2) (lam₁, lam₂) := fun _ _ lam₂ hl₂ ↦
    (hf lam₂ (hX₂ lam₂ hl₂)).comp analyticAt_snd
  have hdd : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      AnalyticAt ℂ (dividedDiff f) (lam₁, lam₂) := fun lam₁ hl₁ lam₂ hl₂ ↦
    analyticAt_dividedDiff hf (hX₁ lam₁ hl₁) (hX₂ lam₂ hl₂)
  have hp1 : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      AnalyticAt ℂ (Prod.fst : ℂ × ℂ → ℂ) (lam₁, lam₂) := fun _ _ _ _ ↦ analyticAt_fst
  have hp2 : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      AnalyticAt ℂ (Prod.snd : ℂ × ℂ → ℂ) (lam₁, lam₂) := fun _ _ _ _ ↦ analyticAt_snd
  have hmul1 : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ dividedDiff f p * p.1) (lam₁, lam₂) := fun l₁ hl₁ l₂ hl₂ ↦
    (hdd l₁ hl₁ l₂ hl₂).mul (hp1 l₁ hl₁ l₂ hl₂)
  have hmul2 : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ dividedDiff f p * p.2) (lam₁, lam₂) := fun l₁ hl₁ l₂ hl₂ ↦
    (hdd l₁ hl₁ l₂ hl₂).mul (hp2 l₁ hl₁ l₂ hl₂)
  have heq_sym : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      (fun p : ℂ × ℂ ↦ f p.1 - f p.2) =ᶠ[𝓝 (lam₁, lam₂)]
        fun p : ℂ × ℂ ↦ dividedDiff f p * p.1 - dividedDiff f p * p.2 := by
    intro lam₁ hl₁ lam₂ hl₂
    have hnb : (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R) ∈ 𝓝 (lam₁, lam₂) :=
      (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hX₁ lam₁ hl₁, hX₂ lam₂ hl₂⟩
    filter_upwards [hnb] with p hp
    have hfac := sub_mul_dividedDiff hf hp.1 hp.2
    linear_combination -hfac
  have hg_congr :
      gdoi (fun p ↦ f p.1 - f p.2) X₁ X₂ Y =
        gdoi (fun p ↦ dividedDiff f p * p.1 - dividedDiff f p * p.2) X₁ X₂ Y := by
    rw [gdoi_def, gdoi_def]
    refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦
      Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    have hev := heq_sym lam₁ hl₁ lam₂ hl₂
    have h1 : (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ f w₁ - f w₂) lam₂) =ᶠ[𝓝 lam₁]
        fun w₁ ↦ iteratedDeriv q₂
          (fun w₂ ↦ dividedDiff f (w₁, w₂) * w₁ - dividedDiff f (w₁, w₂) * w₂) lam₂ := by
      rw [nhds_prod_eq] at hev
      obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Filter.eventually_prod_iff.mp hev
      filter_upwards [hp₁] with w₁ hw₁
      have hs : (fun w₂ ↦ f w₁ - f w₂) =ᶠ[𝓝 lam₂]
          fun w₂ ↦ dividedDiff f (w₁, w₂) * w₁ - dividedDiff f (w₁, w₂) * w₂ := by
        filter_upwards [hp₂] with w₂ hw₂
        exact hp₁₂ hw₁ hw₂
      exact hs.iteratedDeriv_eq q₂
    have hb : bivarPartialDeriv q₁ q₂ (fun p ↦ f p.1 - f p.2) lam₁ lam₂ =
        bivarPartialDeriv q₁ q₂ (fun p ↦ dividedDiff f p * p.1 - dividedDiff f p * p.2)
          lam₁ lam₂ := by
      rw [bivarPartialDeriv_def, bivarPartialDeriv_def]
      exact h1.iteratedDeriv_eq q₁
    rw [hb]
  have hlin_sub :
      gdoiLinearMap (fun p ↦ f p.1 - f p.2) X₁ X₂ Y =
        matrixFun f X₁ * Y - Y * matrixFun f X₂ := by
    have heq : (fun p : ℂ × ℂ ↦ f p.1 - f p.2) = fun p ↦ (1 : ℂ) * f p.1 + (-1 : ℂ) * f p.2 := by
      ext p; ring
    rw [heq]
    have hlin := gdoiLinearMap_linear_comb X₁ X₂ 1 (-1) hf1 hf2
    have hap := LinearMap.congr_fun hlin Y
    simp only [LinearMap.add_apply, LinearMap.neg_apply, one_smul, neg_one_smul,
      gdoiLinearMap_apply] at hap
    change gdoi (fun p ↦ (1 : ℂ) * f p.1 + (-1 : ℂ) * f p.2) X₁ X₂ Y = _
    rw [hap, gdoi_comp_fst_eq_matrixFun_mul, gdoi_comp_snd_eq_mul_matrixFun, ← sub_eq_add_neg]
  have hlin_rhs :
      gdoiLinearMap (fun p ↦ dividedDiff f p * p.1 - dividedDiff f p * p.2) X₁ X₂ Y =
        gdoi (dividedDiff f) X₁ X₂ (X₁ * Y - Y * X₂) := by
    have heq : (fun p : ℂ × ℂ ↦ dividedDiff f p * p.1 - dividedDiff f p * p.2) =
        fun p ↦ (1 : ℂ) * (dividedDiff f p * p.1) + (-1 : ℂ) * (dividedDiff f p * p.2) := by
      ext p; ring
    rw [heq]
    have hlin := gdoiLinearMap_linear_comb X₁ X₂ 1 (-1) hmul1 hmul2
    have hcomp1 := LinearMap.congr_fun (gdoiLinearMap_mul_eq_comp X₁ X₂ hdd hp1) Y
    have hcomp2 := LinearMap.congr_fun (gdoiLinearMap_mul_eq_comp X₁ X₂ hdd hp2) Y
    simp only [LinearMap.comp_apply, gdoiLinearMap_apply, gdoi_fst_eq_mul_left,
      gdoi_snd_eq_mul_right] at hcomp1 hcomp2
    have hap := LinearMap.congr_fun hlin Y
    simp only [LinearMap.add_apply, LinearMap.neg_apply, one_smul, neg_one_smul,
      gdoiLinearMap_apply] at hap
    change gdoi (fun p ↦ (1 : ℂ) * (dividedDiff f p * p.1) + (-1 : ℂ) * (dividedDiff f p * p.2))
      X₁ X₂ Y = _
    rw [hap, hcomp1, hcomp2, ← sub_eq_add_neg, ← gdoi_sub_right]
  rw [← hlin_sub]
  change gdoi (fun p ↦ f p.1 - f p.2) X₁ X₂ Y = _
  rw [hg_congr]
  exact hlin_rhs

/-- Theorem 5: for `f` analytic on `Metric.ball 0 R` and `X₁, X₂`
with disjoint spectra inside `Metric.ball 0 R`,
`matrixFun f X₁ * Y - Y * matrixFun f X₂ =`
`gdoi (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) X₁ X₂ (X₁ * Y - Y * X₂)`. -/
theorem pert_formula {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R)
    (hdisj : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂) (Y : Matrix ι ι ℂ) :
    matrixFun f X₁ * Y - Y * matrixFun f X₂ =
      gdoi (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) X₁ X₂ (X₁ * Y - Y * X₂) := by
  rw [pert_formula_dividedDiff hf hX₁ hX₂ Y, gdoi_def, gdoi_def]
  refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦
    Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
  have hnb : (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R) ∩
      (fun p : ℂ × ℂ ↦ p.1 - p.2) ⁻¹' ({0}ᶜ : Set ℂ) ∈ 𝓝 (lam₁, lam₂) :=
    ((Metric.isOpen_ball.prod Metric.isOpen_ball).inter
      (isOpen_compl_singleton.preimage (continuous_fst.sub continuous_snd))).mem_nhds
      ⟨⟨hX₁ lam₁ hl₁, hX₂ lam₂ hl₂⟩, sub_ne_zero.mpr (hdisj lam₁ hl₁ lam₂ hl₂)⟩
  have hev : dividedDiff f =ᶠ[𝓝 (lam₁, lam₂)] fun p ↦ (f p.1 - f p.2) / (p.1 - p.2) := by
    filter_upwards [hnb] with p hp
    exact dividedDiff_eq_div hf hp.1.1 hp.1.2 (sub_ne_zero.mp hp.2)
  have hb : bivarPartialDeriv q₁ q₂ (dividedDiff f) lam₁ lam₂ =
      bivarPartialDeriv q₁ q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) lam₁ lam₂ := by
    have h1 : (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ dividedDiff f (w₁, w₂)) lam₂) =ᶠ[𝓝 lam₁]
        fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ (f w₁ - f w₂) / (w₁ - w₂)) lam₂ := by
      rw [nhds_prod_eq] at hev
      obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Filter.eventually_prod_iff.mp hev
      filter_upwards [hp₁] with w₁ hw₁
      have hs : (fun w₂ ↦ dividedDiff f (w₁, w₂)) =ᶠ[𝓝 lam₂]
          fun w₂ ↦ (f w₁ - f w₂) / (w₁ - w₂) := by
        filter_upwards [hp₂] with w₂ hw₂
        exact hp₁₂ hw₁ hw₂
      exact hs.iteratedDeriv_eq q₂
    exact h1.iteratedDeriv_eq q₁
  rw [hb]

/-- Corollary 1, general `dividedDiff` form (`Y = 1`). -/
theorem pert_formula_diff_dividedDiff {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R) :
    matrixFun f X₁ - matrixFun f X₂ = gdoi (dividedDiff f) X₁ X₂ (X₁ - X₂) := by
  simpa using pert_formula_dividedDiff hf hX₁ hX₂ 1

/-- Corollary 1, disjoint-spectra quotient form (`Y = 1`). -/
theorem pert_formula_diff {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R)
    (hdisj : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂) :
    matrixFun f X₁ - matrixFun f X₂ =
      gdoi (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) X₁ X₂ (X₁ - X₂) := by
  simpa using pert_formula hf hX₁ hX₂ hdisj 1

end PerturbationFormula

/-! ### 3. Difference Against Conventional Semisimple DOI (Theorem 6 and `muTerm`) -/

section ExtraNilpotentTerm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nilpotent discrepancy term `μ(X₁, X₂, f)` separating `gdoi (dividedDiff f) X₁ X₂ (X₁ - X₂)`
from `convDOI (dividedDiff f) (semisimplePart X₁) (semisimplePart X₂)`
`(semisimplePart X₁ - semisimplePart X₂)` (`eq:extra nilpotent term in pertf`). -/
noncomputable def muTerm (f : ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (∑ lam₁ ∈ eigFinset X₁, ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
      (iteratedDeriv q₁ f lam₁ / (q₁.factorial : ℂ)) • (spectralNilp X₁ lam₁) ^ q₁) -
    (∑ lam₂ ∈ eigFinset X₂, ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
      (iteratedDeriv q₂ f lam₂ / (q₂.factorial : ℂ)) • (spectralNilp X₂ lam₂) ^ q₂)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.muTerm`. -/
theorem muTerm_def (f : ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) :
    muTerm f X₁ X₂ =
      (∑ lam₁ ∈ eigFinset X₁, ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          (iteratedDeriv q₁ f lam₁ / (q₁.factorial : ℂ)) • (spectralNilp X₁ lam₁) ^ q₁) -
        (∑ lam₂ ∈ eigFinset X₂, ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (iteratedDeriv q₂ f lam₂ / (q₂.factorial : ℂ)) • (spectralNilp X₂ lam₂) ^ q₂) := rfl

private lemma convDOI_semisimple_diff {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R) :
    convDOI (dividedDiff f) (semisimplePart X₁) (semisimplePart X₂)
        (semisimplePart X₁ - semisimplePart X₂) =
      (∑ lam₁ ∈ eigFinset X₁, f lam₁ • spectralProj X₁ lam₁) -
        ∑ lam₂ ∈ eigFinset X₂, f lam₂ • spectralProj X₂ lam₂ := by
  rw [convDOI_def]
  simp only [eigFinset_semisimplePart, spectralProj_semisimplePart]
  have hmul : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      spectralProj X₁ lam₁ * (semisimplePart X₁ - semisimplePart X₂) * spectralProj X₂ lam₂ =
        (lam₁ - lam₂) • (spectralProj X₁ lam₁ * spectralProj X₂ lam₂) := by
    intro lam₁ hl₁ lam₂ hl₂
    rw [mul_sub, sub_mul]
    have hleft : spectralProj X₁ lam₁ * semisimplePart X₁ * spectralProj X₂ lam₂ =
        lam₁ • (spectralProj X₁ lam₁ * spectralProj X₂ lam₂) := by
      rw [semisimplePart_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single lam₁]
      · rw [mul_smul_comm, smul_mul_assoc, spectralProj_mul_self]
      · intro mu _ hmu
        rw [mul_smul_comm, smul_mul_assoc, spectralProj_mul_of_ne hmu.symm, zero_mul, smul_zero]
      · intro hni; exact absurd hl₁ hni
    have hright : spectralProj X₁ lam₁ * semisimplePart X₂ * spectralProj X₂ lam₂ =
        lam₂ • (spectralProj X₁ lam₁ * spectralProj X₂ lam₂) := by
      rw [semisimplePart_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single lam₂]
      · rw [mul_smul_comm, smul_mul_assoc, mul_assoc, spectralProj_mul_self]
      · intro mu _ hmu
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc, spectralProj_mul_of_ne hmu, mul_zero,
          smul_zero]
      · intro hni; exact absurd hl₂ hni
    rw [hleft, hright, sub_smul]
  calc
    (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        dividedDiff f (lam₁, lam₂) •
          (spectralProj X₁ lam₁ * (semisimplePart X₁ - semisimplePart X₂) *
            spectralProj X₂ lam₂))
      = ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          (f lam₁ - f lam₂) • (spectralProj X₁ lam₁ * spectralProj X₂ lam₂) := by
          refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦ ?_
          rw [hmul lam₁ hl₁ lam₂ hl₂, smul_smul, mul_comm (dividedDiff f (lam₁, lam₂)),
            sub_mul_dividedDiff hf (hX₁ lam₁ hl₁) (hX₂ lam₂ hl₂)]
    _ = (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          f lam₁ • (spectralProj X₁ lam₁ * spectralProj X₂ lam₂)) -
        (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          f lam₂ • (spectralProj X₁ lam₁ * spectralProj X₂ lam₂)) := by
          simp_rw [sub_smul, Finset.sum_sub_distrib]
    _ = (∑ lam₁ ∈ eigFinset X₁, f lam₁ • spectralProj X₁ lam₁) -
        ∑ lam₂ ∈ eigFinset X₂, f lam₂ • spectralProj X₂ lam₂ := by
          congr 1
          · refine Finset.sum_congr rfl fun lam₁ _ ↦ ?_
            simp only [← Finset.smul_sum, ← Finset.mul_sum, sum_spectralProj, mul_one]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun lam₂ _ ↦ ?_
            simp only [← Finset.smul_sum, ← Finset.sum_mul, sum_spectralProj, one_mul]

/-- Theorem 6 (`\label{thm:pert formula diff DOI}`, `dividedDiff` form):
`gdoi (dividedDiff f) X₁ X₂ (X₁ - X₂)` equals
`convDOI (dividedDiff f) (semisimplePart X₁) (semisimplePart X₂)`
`(semisimplePart X₁ - semisimplePart X₂) + muTerm f X₁ X₂`. -/
theorem pert_formula_diff_eq_convDOI_add_muTerm {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R) :
    gdoi (dividedDiff f) X₁ X₂ (X₁ - X₂) =
      convDOI (dividedDiff f) (semisimplePart X₁) (semisimplePart X₂)
          (semisimplePart X₁ - semisimplePart X₂) +
        muTerm f X₁ X₂ := by
  rw [← pert_formula_diff_dividedDiff hf hX₁ hX₂,
    matrixFun_eq_split f X₁, matrixFun_eq_split f X₂,
    convDOI_semisimple_diff hf hX₁ hX₂, muTerm_def]
  abel

/-- Theorem 6 (`\label{thm:pert formula diff DOI}`, disjoint-spectra form). -/
theorem pert_formula_diff_eq_convDOI_add_muTerm_of_disj {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R)
    (hdisj : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂) :
    gdoi (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) X₁ X₂ (X₁ - X₂) =
      convDOI (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2))
          (semisimplePart X₁) (semisimplePart X₂) (semisimplePart X₁ - semisimplePart X₂) +
        muTerm f X₁ X₂ := by
  rw [← pert_formula_diff hf hX₁ hX₂ hdisj,
    pert_formula_diff_dividedDiff hf hX₁ hX₂,
    pert_formula_diff_eq_convDOI_add_muTerm hf hX₁ hX₂]
  congr 1
  rw [convDOI_def, convDOI_def]
  refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦ ?_
  rw [eigFinset_semisimplePart] at hl₁ hl₂
  rw [dividedDiff_eq_div hf (hX₁ lam₁ hl₁) (hX₂ lam₂ hl₂) (hdisj lam₁ hl₁ lam₂ hl₂)]

/-- For Hermitian `X₁` and `X₂`, `muTerm f X₁ X₂ = 0`. -/
@[simp]
theorem muTerm_eq_zero_of_isHermitian (f : ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) :
    muTerm f X₁ X₂ = 0 := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  simp only [muTerm_def, nilpotencyClass_spectralNilp_eq_one_of_isHermitian hX₁,
    nilpotencyClass_spectralNilp_eq_one_of_isHermitian hX₂, Finset.Ico_self, Finset.sum_empty,
    Finset.sum_const_zero, sub_self]

/-- Explicit `2 × 2` counterexample showing that the literal parameter-substituted nilpotent term
`gdoi (fun p ↦ f p.1) (nilpotentPart X₁) (semisimplePart X₂) 1 -`
`gdoi (fun p ↦ f p.2) (semisimplePart X₁) (nilpotentPart X₂) 1`
in Eq. (`eq2:thm:pert formula diff DOI`) does not equal `muTerm f X₁ X₂`: taking
`X₁ = 2 • 1 + Matrix.single 0 1 1` (`λ₁ = 2`), `X₂ = 3 • 1`, and the entire polynomial
`f z = z ^ 2`, we have `muTerm f X₁ X₂ = 4 • Matrix.single 0 1 1` whereas the literal formula
drops the eigenvalue `2` and evaluates to `N ^ 2 - 0 ^ 2 = 0`. -/
theorem counterexample_thm_pert_formula_diff_doi :
    ∃ (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℂ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f Set.univ ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂) ∧
      muTerm f X₁ X₂ ≠
        gdoi (fun p ↦ f p.1) (nilpotentPart X₁) (semisimplePart X₂) 1 -
          gdoi (fun p ↦ f p.2) (semisimplePart X₁) (nilpotentPart X₂) 1 ∧
      gdoi (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) X₁ X₂ (X₁ - X₂) -
          convDOI (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2))
            (semisimplePart X₁) (semisimplePart X₂) (semisimplePart X₁ - semisimplePart X₂) ≠
        gdoi (fun p ↦ f p.1) (nilpotentPart X₁) (semisimplePart X₂) 1 -
          gdoi (fun p ↦ f p.2) (semisimplePart X₁) (nilpotentPart X₂) 1 := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let X₁ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1 + N
  let X₂ : Matrix (Fin 2) (Fin 2) ℂ := (3 : ℂ) • 1
  let f : ℂ → ℂ := fun z ↦ z ^ 2
  have hf_univ : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ analyticAt_id.pow 2
  have hX₁_eig : eigFinset X₁ = {2} := by
    ext z
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, Finset.mem_singleton]
    simp only [X₁, N, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.single, Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, mul_zero, mul_one, isUnit_iff_ne_zero, not_not]
    simp [sub_eq_zero]
  have hX₂_eig : eigFinset X₂ = {3} := by
    ext z
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, Finset.mem_singleton]
    simp only [X₂, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.isValue, Fin.reduceEq, ite_true, ite_false, sub_zero, mul_zero, mul_one,
      mul_self_eq_zero, sub_eq_zero, isUnit_iff_ne_zero, not_not]
  have hP₁ : spectralProj X₁ 2 = 1 := by
    have hsum := sum_spectralProj X₁
    rwa [hX₁_eig, Finset.sum_singleton] at hsum
  have hNsq : N ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, N, Matrix.mul_apply, Matrix.single]
  have hN₁ : spectralNilp X₁ 2 = N := by
    calc spectralNilp X₁ 2
        = (X₁ - (2 : ℂ) • 1) * spectralProj X₁ 2 :=
            spectralNilp_eq_sub_smul_mul_spectralProj X₁ 2
      _ = N := by rw [hP₁, mul_one]; simp [X₁]
  have hX₂_nilp : ∀ lam ∈ eigFinset X₂, spectralNilp X₂ lam = 0 := by
    intro lam _
    have hXH : X₂.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X₂]
    exact spectralNilp_eq_zero_of_isHermitian hXH lam
  have hmu : muTerm f X₁ X₂ = (4 : ℂ) • N := by
    rw [muTerm_def, hX₁_eig, hX₂_eig, Finset.sum_singleton, Finset.sum_singleton, hN₁]
    have hidx₂ : nilpotencyClass (spectralNilp X₂ 3) = 1 :=
      nilpotencyClass_eq_one.mpr (hX₂_nilp 3 (by simp [hX₂_eig]))
    have hidx₁ : nilpotencyClass N = 2 := by
      refine le_antisymm (Nat.sInf_le hNsq) ?_
      have h1 : N ^ 1 ≠ 0 := by
        intro h0
        have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h0
        simp [N, Matrix.single] at h01
      by_contra! hlt
      exact h1 (pow_eq_zero_of_le (Nat.lt_succ_iff.mp hlt) (pow_nilpotencyClass ⟨2, hNsq⟩))
    rw [hidx₂, Finset.Ico_self, Finset.sum_empty, sub_zero, hidx₁,
      Finset.sum_Ico_succ_top (by norm_num), Finset.Ico_self, Finset.sum_empty, zero_add,
      pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    have hderiv : iteratedDeriv 1 f 2 = 4 := by
      rw [iteratedDeriv_one]
      have hd : HasDerivAt f ((2 : ℂ) * (2 : ℂ) ^ 1) 2 := by
        simpa [f] using hasDerivAt_pow 2 (2 : ℂ)
      rw [hd.deriv]; norm_num
    rw [hderiv]
  have hrhs1 : gdoi (fun p ↦ f p.1) (nilpotentPart X₁) (semisimplePart X₂) 1 =
      (matrixFun f (nilpotentPart X₁)) * 1 :=
    gdoi_comp_fst_eq_matrixFun_mul f (nilpotentPart X₁) (semisimplePart X₂) 1
  have hrhs2 : gdoi (fun p ↦ f p.2) (semisimplePart X₁) (nilpotentPart X₂) 1 =
      1 * (matrixFun f (nilpotentPart X₂)) :=
    gdoi_comp_snd_eq_mul_matrixFun f (semisimplePart X₁) (nilpotentPart X₂) 1
  have hnilp₁ : nilpotentPart X₁ = N := by
    have h1 := spectralNilp_def X₁ 2
    rw [hP₁, one_mul] at h1
    exact h1.symm.trans hN₁
  have hnilp₂ : nilpotentPart X₂ = 0 := by
    have hXH : X₂.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [X₂]
    have hsn := spectralNilp_eq_zero_of_isHermitian hXH 3
    have hP₂ : spectralProj X₂ 3 = 1 := by
      have hs := sum_spectralProj X₂
      rwa [hX₂_eig, Finset.sum_singleton] at hs
    rwa [spectralNilp_def, hP₂, one_mul] at hsn
  have hdisj : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂ := by
    intro lam₁ h₁ lam₂ h₂
    rw [hX₁_eig, Finset.mem_singleton] at h₁
    rw [hX₂_eig, Finset.mem_singleton] at h₂
    rw [h₁, h₂]; norm_num
  have hne : muTerm f X₁ X₂ ≠
      gdoi (fun p ↦ f p.1) (nilpotentPart X₁) (semisimplePart X₂) 1 -
        gdoi (fun p ↦ f p.2) (semisimplePart X₁) (nilpotentPart X₂) 1 := by
    rw [hmu, hrhs1, hrhs2, hnilp₁, hnilp₂, mul_one, one_mul,
      matrixFun_pow 2 N, matrixFun_pow 2 0, hNsq, zero_pow (by norm_num), sub_self]
    intro h0
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h0
    simp [N, Matrix.single] at h01
  have hf_ball : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 4) :=
    hf_univ.mono (Set.subset_univ _)
  have hX₁_ball : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) 4 := by
    intro lam h; rw [hX₁_eig, Finset.mem_singleton] at h
    rw [h, Metric.mem_ball, dist_zero_right]; norm_num
  have hX₂_ball : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) 4 := by
    intro lam h; rw [hX₂_eig, Finset.mem_singleton] at h
    rw [h, Metric.mem_ball, dist_zero_right]; norm_num
  refine ⟨X₁, X₂, f, hf_univ, hdisj, hne, ?_⟩
  rwa [pert_formula_diff_eq_convDOI_add_muTerm_of_disj hf_ball hX₁_ball hX₂_ball hdisj,
    add_sub_cancel_left]

end ExtraNilpotentTerm

/-! ### 4. Deviation Triple and Nilpotency Criteria (Propositions 2–4) -/

section DeviationAndNilpotency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Non-Hermitian deviation triple `(ℓ₁, ℓ₂, ‖mu‖)` associated to
`mu = muTerm f X₁ X₂`: number of nonzero eigenvalues `ℓ₁`, nilpotency index `ℓ₂` when nilpotent
(and `0` otherwise or when `mu = 0`), and Frobenius norm `‖mu‖₊`. -/
noncomputable def deviationTriple (f : ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) : DeviationTriple := by
  classical exact
    let mu := muTerm f X₁ X₂
    { nonZeroEigs := ((eigFinset mu).filter (· ≠ 0)).card
      nilpDegree := if IsNilpotent mu ∧ mu ≠ 0 then nilpotencyClass mu else 0
      frobNorm := ‖mu‖₊ }

/-- Definitional unfolding of `Papers.arxiv_2503_16239.deviationTriple`. -/
theorem deviationTriple_def (f : ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) :
    deviationTriple f X₁ X₂ = by
      classical exact
        { nonZeroEigs := ((eigFinset (muTerm f X₁ X₂)).filter (· ≠ 0)).card
          nilpDegree := if IsNilpotent (muTerm f X₁ X₂) ∧ muTerm f X₁ X₂ ≠ 0
            then nilpotencyClass (muTerm f X₁ X₂) else 0
          frobNorm := ‖muTerm f X₁ X₂‖₊ } := rfl

/-- Proposition 2 (`\label{prop: GDOI div DOI}`, parts 1–2): `muTerm f X₁ X₂` is nilpotent if and
only if its `nonZeroEigs` count vanishes (and non-nilpotent iff `0 < nonZeroEigs`). -/
theorem isNilpotent_muTerm_iff_nonZeroEigs_eq_zero (f : ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) :
    IsNilpotent (muTerm f X₁ X₂) ↔ (deviationTriple f X₁ X₂).nonZeroEigs = 0 :=
  isNilpotent_iff_card_nonzero_eig_eq_zero (muTerm f X₁ X₂)

/-- `deviationTriple f X₁ X₂ = 0` holds if and only if `muTerm f X₁ X₂ = 0`. -/
theorem deviationTriple_eq_zero_iff (f : ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) :
    deviationTriple f X₁ X₂ = 0 ↔ muTerm f X₁ X₂ = 0 := by
  classical
  rw [deviationTriple_def]
  constructor
  · intro h
    have hf : ‖muTerm f X₁ X₂‖₊ = 0 := congrArg DeviationTriple.frobNorm h
    exact norm_eq_zero.mp (NNReal.coe_eq_zero.mpr hf)
  · intro h0
    rw [h0]
    ext
    · simp [(isNilpotent_iff_card_nonzero_eig_eq_zero (0 : Matrix ι ι ℂ)).mp IsNilpotent.zero]
    · dsimp only
      split_ifs with h
      · exact absurd rfl h.2
      · rfl
    · simp

/-- If `X₁` and `X₂` are Hermitian, then `deviationTriple f X₁ X₂ = 0`. -/
theorem deviationTriple_eq_zero_of_isHermitian (f : ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) :
    deviationTriple f X₁ X₂ = 0 :=
  (deviationTriple_eq_zero_iff f X₁ X₂).mpr (muTerm_eq_zero_of_isHermitian f hX₁ hX₂)

/-- Counterexample showing that `deviationTriple f X₁ X₂ = 0` in Proposition 2 does not imply
that `X₁` and `X₂` are Hermitian even under
Section 5.1's standing assumptions: the non-Hermitian diagonalizable matrix
`X₁ = !![0, 1; 0, 1]` (`eigFinset X₁ = {0, 1}`) and `X₂ = 2 • 1` (`eigFinset X₂ = {2}`) with the
entire function `f = id` (`deriv f z = 1 ≠ 0`) satisfy `deviationTriple f X₁ X₂ = 0` while
`¬ X₁.IsHermitian`. -/
theorem counterexample_prop_gdoi_div_doi_hermitian :
    ∃ (f : ℂ → ℂ) (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℂ),
      AnalyticOnNhd ℂ f Set.univ ∧
      (∀ z : ℂ, deriv f z ≠ 0) ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂) ∧
      deviationTriple f X₁ X₂ = 0 ∧ ¬ X₁.IsHermitian := by
  let X₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 1]]
  let X₂ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
  let f : ℂ → ℂ := id
  have heig₁ : eigFinset X₁ = {0, 1} := by
    ext z
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, Finset.mem_insert, Finset.mem_singleton]
    have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - X₁).det = z * (z - 1) := by
      simp [X₁, Matrix.det_fin_two]
    rw [hdet, isUnit_iff_ne_zero, not_not, mul_eq_zero, sub_eq_zero]
  have heig₂ : eigFinset X₂ = {2} := by
    ext z
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, Finset.mem_singleton]
    simp only [X₂, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.isValue, Fin.reduceEq, ite_true, ite_false, sub_zero, mul_zero, mul_one,
      mul_self_eq_zero, sub_eq_zero, isUnit_iff_ne_zero, not_not]
  have hsn₁_0 : spectralNilp X₁ 0 = 0 := by
    have hX₁sq : X₁ ^ 2 = X₁ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sq, X₁, Matrix.mul_apply, Fin.sum_univ_two]
    have hdef : spectralNilp X₁ 0 = X₁ * spectralProj X₁ 0 := by
      simpa using spectralNilp_eq_sub_smul_mul_spectralProj X₁ 0
    have hsq_eq : (spectralNilp X₁ 0) ^ 2 = spectralNilp X₁ 0 := by
      rw [hdef, (commute_self_spectralProj X₁ 0).mul_pow, hX₁sq, sq, spectralProj_mul_self]
    have hsq0 : (spectralNilp X₁ 0) ^ 2 = 0 :=
      pow_card_eq_zero_of_isNilpotent (isNilpotent_spectralNilp X₁ 0)
    exact hsq_eq.symm.trans hsq0
  have hsn₁_1 : spectralNilp X₁ 1 = 0 := by
    have hX₁sub : (X₁ - 1) ^ 2 = -(X₁ - 1) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sq, X₁, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two]
    have hdef : spectralNilp X₁ 1 = (X₁ - 1) * spectralProj X₁ 1 := by
      simpa using spectralNilp_eq_sub_smul_mul_spectralProj X₁ 1
    have hcomm : Commute (X₁ - 1) (spectralProj X₁ 1) :=
      (commute_self_spectralProj X₁ 1).sub_left (Commute.one_left _)
    have hsq_eq : (spectralNilp X₁ 1) ^ 2 = -spectralNilp X₁ 1 := by
      rw [hdef, hcomm.mul_pow, hX₁sub, sq, spectralProj_mul_self, neg_mul]
    have hsq0 : (spectralNilp X₁ 1) ^ 2 = 0 :=
      pow_card_eq_zero_of_isNilpotent (isNilpotent_spectralNilp X₁ 1)
    exact neg_eq_zero.mp (hsq_eq.symm.trans hsq0)
  have hsn₁ : ∀ lam ∈ eigFinset X₁, spectralNilp X₁ lam = 0 := by
    intro lam hlam
    rw [heig₁, Finset.mem_insert, Finset.mem_singleton] at hlam
    rcases hlam with rfl | rfl
    · exact hsn₁_0
    · exact hsn₁_1
  refine ⟨f, X₁, X₂, fun z _ ↦ analyticAt_id, fun z ↦ by simp [f], ?_, ?_, ?_⟩
  · intro lam₁ h₁ lam₂ h₂
    rw [heig₁, Finset.mem_insert, Finset.mem_singleton] at h₁
    rw [heig₂, Finset.mem_singleton] at h₂
    rcases h₁ with rfl | rfl <;> rw [h₂] <;> norm_num
  · refine (deviationTriple_eq_zero_iff f X₁ X₂).mpr ?_
    rw [muTerm_def]
    have h1 : ∑ lam₁ ∈ eigFinset X₁,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          (iteratedDeriv q₁ f lam₁ / (q₁.factorial : ℂ)) • (spectralNilp X₁ lam₁) ^ q₁ = 0 :=
      Finset.sum_eq_zero fun lam₁ h₁ ↦ by
        rw [hsn₁ lam₁ h₁, nilpotencyClass_zero, Finset.Ico_self, Finset.sum_empty]
    have h2 : ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (iteratedDeriv q₂ f lam₂ / (q₂.factorial : ℂ)) • (spectralNilp X₂ lam₂) ^ q₂ = 0 := by
      have hXH : X₂.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [X₂]
      exact Finset.sum_eq_zero fun lam₂ _ ↦ by
        rw [nilpotencyClass_spectralNilp_eq_one_of_isHermitian hXH, Finset.Ico_self,
          Finset.sum_empty]
    rw [h1, h2, sub_self]
  · intro hH
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hH.eq
    simp [X₁, Matrix.conjTranspose] at h01

private lemma muTerm_sum_pow_eq_zero (f : ℂ → ℂ) (X : Matrix ι ι ℂ) :
    (∑ lam ∈ eigFinset X, ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X lam)),
      (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralNilp X lam) ^ q) ^
      ((eigFinset X).sup fun lam ↦ nilpotencyClass (spectralNilp X lam)) = 0 := by
  classical
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  let m : ℕ := (eigFinset X).sup fun lam ↦ nilpotencyClass (spectralNilp X lam)
  let B (lam : ℂ) : Matrix ι ι ℂ :=
    ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X lam)),
      (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralNilp X lam) ^ q
  let A : Matrix ι ι ℂ := ∑ lam ∈ eigFinset X, B lam
  have hm_pos : 1 ≤ m := by
    obtain ⟨lam, hl⟩ := eigFinset_nonempty X
    exact (one_le_nilpotencyClass_spectralNilp X lam).trans
      (Finset.le_sup (f := fun l ↦ nilpotencyClass (spectralNilp X l)) hl)
  have hB_orth : ∀ l ∈ eigFinset X, ∀ l' ∈ eigFinset X, l ≠ l' → B l * B l' = 0 := by
    intro l _ l' _ hne
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun q' hq' ↦ ?_
    rw [smul_mul_smul_comm, spectralNilp_pow_mul_spectralNilp_pow_of_ne
      (Nat.ne_of_gt (Finset.mem_Ico.mp hq).1) (Nat.ne_of_gt (Finset.mem_Ico.mp hq').1) hne,
      smul_zero]
  have hA_pow : ∀ k : ℕ, 1 ≤ k → A ^ k = ∑ l ∈ eigFinset X, B l ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [A, B]
    | succ k hk ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single l]
      · exact (pow_succ (B l) k).symm
      · intro l' hl' hne
        change B l ^ k * B l' = 0
        rw [← Nat.sub_add_cancel hk, pow_succ, mul_assoc, hB_orth l hl l' hl' hne.symm, mul_zero]
      · intro hni; exact absurd hl hni
  change A ^ m = 0
  rw [hA_pow m hm_pos]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  let C : Matrix ι ι ℂ :=
    ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X l)),
      (iteratedDeriv q f l / (q.factorial : ℂ)) • (spectralNilp X l) ^ (q - 1)
  have hBC : B l = spectralNilp X l * C := by
    dsimp only [B, C]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hq1]
  have hcommC : Commute (spectralNilp X l) C :=
    Commute.sum_right _ _ _ fun _ _ ↦ (Commute.pow_right rfl _).smul_right _
  rw [hBC, hcommC.mul_pow, spectralNilp_pow_eq_zero_of_ge X l
    (Finset.le_sup (f := fun μ ↦ nilpotencyClass (spectralNilp X μ)) hl), zero_mul]

private lemma nilpotencyClass_eq_two_of_sq_zero
    {N : Matrix ι ι ℂ} (hsq : N ^ 2 = 0) {i j : ι} (hij : N i j ≠ 0) :
    nilpotencyClass N = 2 := by
  refine le_antisymm (Nat.sInf_le hsq) ?_
  have hne1 : N ^ 1 ≠ 0 :=
    fun h0 ↦ hij (by simpa using congrArg (fun M : Matrix ι ι ℂ ↦ M i j) h0)
  by_contra! hlt
  exact hne1 (pow_eq_zero_of_le (Nat.lt_succ_iff.mp hlt) (pow_nilpotencyClass ⟨2, hsq⟩))

private lemma muTerm_sum_mem_triangular {n : ℕ}
    (S : NonUnitalSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (f : ℂ → ℂ) {X : Matrix (Fin n) (Fin n) ℂ}
    (hN : ∀ lam ∈ eigFinset X, spectralNilp X lam ∈ S) :
    (∑ lam ∈ eigFinset X, ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X lam)),
      (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralNilp X lam) ^ q) ∈ S := by
  refine sum_mem fun lam hl ↦ sum_mem fun q hq ↦ SMulMemClass.smul_mem _ ?_
  have hqpos : 1 ≤ q := (Finset.mem_Ico.mp hq).1
  rw [← Nat.sub_add_cancel hqpos]
  induction (q - 1) with
  | zero => simpa using hN lam hl
  | succ _ ih => rw [pow_succ]; exact mul_mem ih (hN lam hl)

/-- Proposition 3 (`\label{prop: strict triangular form make mu nilpotent}`, upper-triangular case):
if every `spectralNilp X₁ lam₁` and `spectralNilp X₂ lam₂` is strictly upper-triangular, then
`muTerm f X₁ X₂` is strictly upper-triangular and hence nilpotent with
`nilpotencyClass (muTerm f X₁ X₂) ≤ n`. -/
theorem muTerm_isNilpotent_of_strictUpperTriangular {n : ℕ} (f : ℂ → ℂ)
    {X₁ X₂ : Matrix (Fin n) (Fin n) ℂ}
    (hN₁ : ∀ lam₁ ∈ eigFinset X₁, ∀ i j : Fin n, j ≤ i → spectralNilp X₁ lam₁ i j = 0)
    (hN₂ : ∀ lam₂ ∈ eigFinset X₂, ∀ i j : Fin n, j ≤ i → spectralNilp X₂ lam₂ i j = 0) :
    IsNilpotent (muTerm f X₁ X₂) ∧ nilpotencyClass (muTerm f X₁ X₂) ≤ n := by
  have hmu_tri : muTerm f X₁ X₂ ∈ strictUpperTriangularSubalgebra n := by
    rw [muTerm_def]
    exact (strictUpperTriangularSubalgebra n).sub_mem
      (muTerm_sum_mem_triangular _ f fun l hl _ _ hij ↦ hN₁ l hl _ _ hij)
      (muTerm_sum_mem_triangular _ f fun l hl _ _ hij ↦ hN₂ l hl _ _ hij)
  have hnilp : IsNilpotent (muTerm f X₁ X₂) := isNilpotent_of_strictUpperTriangular hmu_tri
  exact ⟨hnilp, by simpa only [Fintype.card_fin] using nilpotencyClass_le_card hnilp⟩

/-- Proposition 3 (`\label{prop: strict triangular form make mu nilpotent}`, lower-triangular case):
if every `spectralNilp X₁ lam₁` and `spectralNilp X₂ lam₂` is strictly lower-triangular, then
`muTerm f X₁ X₂` is strictly lower-triangular and hence nilpotent with
`nilpotencyClass (muTerm f X₁ X₂) ≤ n`. -/
theorem muTerm_isNilpotent_of_strictLowerTriangular {n : ℕ} (f : ℂ → ℂ)
    {X₁ X₂ : Matrix (Fin n) (Fin n) ℂ}
    (hN₁ : ∀ lam₁ ∈ eigFinset X₁, ∀ i j : Fin n, i ≤ j → spectralNilp X₁ lam₁ i j = 0)
    (hN₂ : ∀ lam₂ ∈ eigFinset X₂, ∀ i j : Fin n, i ≤ j → spectralNilp X₂ lam₂ i j = 0) :
    IsNilpotent (muTerm f X₁ X₂) ∧ nilpotencyClass (muTerm f X₁ X₂) ≤ n := by
  have hmu_tri : muTerm f X₁ X₂ ∈ strictLowerTriangularSubalgebra n := by
    rw [muTerm_def]
    exact (strictLowerTriangularSubalgebra n).sub_mem
      (muTerm_sum_mem_triangular _ f fun l hl _ _ hij ↦ hN₁ l hl _ _ hij)
      (muTerm_sum_mem_triangular _ f fun l hl _ _ hij ↦ hN₂ l hl _ _ hij)
  have hnilp : IsNilpotent (muTerm f X₁ X₂) := isNilpotent_of_strictLowerTriangular hmu_tri
  exact ⟨hnilp, by simpa only [Fintype.card_fin] using nilpotencyClass_le_card hnilp⟩

/-- Counterexample to Proposition 3:
taking strictly upper-triangular nilpotents `X₁ = Matrix.single 0 1 1` (`eigFinset X₁ = {0}`,
`m₁ = 2`), `X₂ = 1 + Matrix.single 1 2 1` (`eigFinset X₂ = {1}`, `m₂ = 2`), and the entire
function `f = id`, `muTerm f X₁ X₂ = E₀₁ - E₁₂` has `(E₀₁ - E₁₂) ^ 2 = -E₀₂ ≠ 0` and
`(E₀₁ - E₁₂) ^ 3 = 0`, so `nilpotencyClass (muTerm f X₁ X₂) = 3 > max(2, 2) = 2`. -/
theorem counterexample_prop_strict_triangular_exact_degree :
    ∃ (X₁ X₂ : Matrix (Fin 3) (Fin 3) ℂ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f Set.univ ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂) ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ i j : Fin 3, j ≤ i → spectralNilp X₁ lam₁ i j = 0) ∧
      (∀ lam₂ ∈ eigFinset X₂, ∀ i j : Fin 3, j ≤ i → spectralNilp X₂ lam₂ i j = 0) ∧
      (((eigFinset X₁).sup fun lam₁ ↦ nilpotencyClass (spectralNilp X₁ lam₁)) ⊔
          ((eigFinset X₂).sup fun lam₂ ↦ nilpotencyClass (spectralNilp X₂ lam₂))) <
        nilpotencyClass (muTerm f X₁ X₂) := by
  let N₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 1 1
  let N₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 1 2 1
  let X₁ : Matrix (Fin 3) (Fin 3) ℂ := N₁
  let X₂ : Matrix (Fin 3) (Fin 3) ℂ := (1 : ℂ) • 1 + N₂
  let f : ℂ → ℂ := id
  have hN₁sq : N₁ ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, N₁, Matrix.mul_apply, Matrix.single]
  have hN₂sq : N₂ ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, N₂, Matrix.mul_apply, Matrix.single]
  have heig₁ : eigFinset X₁ = {0} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨by obtain ⟨l, hl⟩ := eigFinset_nonempty X₁
        rwa [(isNilpotent_iff_eigFinset_subset_zero X₁).mp ⟨2, hN₁sq⟩ l hl] at hl,
     (isNilpotent_iff_eigFinset_subset_zero X₁).mp ⟨2, hN₁sq⟩⟩
  have heig₂ : eigFinset X₂ = {1} := by
    ext z
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, Finset.mem_singleton]
    have hdet : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - X₂).det = (z - 1) ^ 3 := by
      simp [X₂, N₂, Matrix.det_fin_three, Matrix.single]; ring
    rw [hdet, isUnit_iff_ne_zero, not_not, pow_eq_zero_iff (by norm_num), sub_eq_zero]
  have hP₁ : spectralProj X₁ 0 = 1 := by
    have hsum := sum_spectralProj X₁; rwa [heig₁, Finset.sum_singleton] at hsum
  have hP₂ : spectralProj X₂ 1 = 1 := by
    have hsum := sum_spectralProj X₂; rwa [heig₂, Finset.sum_singleton] at hsum
  have hsn₁ : spectralNilp X₁ 0 = N₁ := by
    simpa [X₁, hP₁] using spectralNilp_eq_sub_smul_mul_spectralProj X₁ 0
  have hsn₂ : spectralNilp X₂ 1 = N₂ := by
    calc spectralNilp X₂ 1
        = (X₂ - (1 : ℂ) • 1) * spectralProj X₂ 1 :=
            spectralNilp_eq_sub_smul_mul_spectralProj X₂ 1
      _ = N₂ := by rw [hP₂, mul_one]; simp [X₂]
  have hidx₁ : nilpotencyClass (spectralNilp X₁ 0) = 2 := by
    rw [hsn₁]
    exact nilpotencyClass_eq_two_of_sq_zero hN₁sq (i := 0) (j := 1) (by simp [N₁, Matrix.single])
  have hidx₂ : nilpotencyClass (spectralNilp X₂ 1) = 2 := by
    rw [hsn₂]
    exact nilpotencyClass_eq_two_of_sq_zero hN₂sq (i := 1) (j := 2) (by simp [N₂, Matrix.single])
  have hmu : muTerm f X₁ X₂ = N₁ - N₂ := by
    rw [muTerm_def, heig₁, heig₂, Finset.sum_singleton, Finset.sum_singleton,
      hidx₁, hidx₂, hsn₁, hsn₂]
    simp [f, iteratedDeriv_one]
  refine ⟨X₁, X₂, f, fun z _ ↦ analyticAt_id, ?_, ?_, ?_, ?_⟩
  · intro lam₁ h₁ lam₂ h₂
    rw [heig₁, Finset.mem_singleton] at h₁
    rw [heig₂, Finset.mem_singleton] at h₂
    rw [h₁, h₂]; norm_num
  · intro lam₁ h₁ i j hji
    rw [heig₁, Finset.mem_singleton] at h₁
    rw [h₁, hsn₁]
    have hij : ¬ ((0 : Fin 3) = i ∧ (1 : Fin 3) = j) := by
      intro ⟨hi, hj⟩; subst hi hj; exact absurd hji (by decide)
    simp [N₁, Matrix.single, hij]
  · intro lam₂ h₂ i j hji
    rw [heig₂, Finset.mem_singleton] at h₂
    rw [h₂, hsn₂]
    have hij : ¬ ((1 : Fin 3) = i ∧ (2 : Fin 3) = j) := by
      intro ⟨hi, hj⟩; subst hi hj; exact absurd hji (by decide)
    simp [N₂, Matrix.single, hij]
  · have hsup : (((eigFinset X₁).sup fun lam₁ ↦ nilpotencyClass (spectralNilp X₁ lam₁)) ⊔
        ((eigFinset X₂).sup fun lam₂ ↦ nilpotencyClass (spectralNilp X₂ lam₂))) = 2 := by
      rw [heig₁, heig₂, Finset.sup_singleton, Finset.sup_singleton, hidx₁, hidx₂, max_self]
    rw [hsup, hmu]
    have hcube : (N₁ - N₂) ^ 3 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pow_succ, pow_zero, N₁, N₂, Matrix.mul_apply, Matrix.single]
    have hsq_ne : (N₁ - N₂) ^ 2 ≠ 0 := by
      intro h0
      have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 2) h0
      simp [sq, N₁, N₂, Matrix.mul_apply, Matrix.single] at h02
    by_contra! hle
    exact hsq_ne (pow_eq_zero_of_le hle (pow_nilpotencyClass ⟨3, hcube⟩))

/-- Proposition 4 (`\label{prop: commutative make mu nilpotent}`, sharp bound): if the nilpotent
components `spectralNilp X₁ lam₁` and `spectralNilp X₂ lam₂` across `X₁` and `X₂` pairwise commute
(components within each matrix already commute via `commute_spectralNilp_spectralNilp`), then
`muTerm f X₁ X₂` is nilpotent, with nilpotency index bounded above by
`min (Fintype.card ι) (m₁ + m₂ - 1)`,
where `m_j = sup_{lam ∈ eigFinset X_j} nilpotencyClass (spectralNilp X_j lam)`. -/
theorem muTerm_isNilpotent_of_commute (f : ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hcomm₁₂ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      Commute (spectralNilp X₁ lam₁) (spectralNilp X₂ lam₂)) :
    IsNilpotent (muTerm f X₁ X₂) ∧
      nilpotencyClass (muTerm f X₁ X₂) ≤ min (Fintype.card ι)
        (((eigFinset X₁).sup fun lam₁ ↦ nilpotencyClass (spectralNilp X₁ lam₁)) +
          ((eigFinset X₂).sup fun lam₂ ↦ nilpotencyClass (spectralNilp X₂ lam₂)) - 1) := by
  classical
  by_cases hι : IsEmpty ι
  · have hz : muTerm f X₁ X₂ = 0 := Subsingleton.elim _ _
    rw [hz]
    have h0 : (0 : Matrix ι ι ℂ) ^ 0 = 0 := Subsingleton.elim _ _
    exact ⟨IsNilpotent.zero, le_min (nilpotencyClass_le_card IsNilpotent.zero)
      ((Nat.sInf_le h0).trans (Nat.zero_le _))⟩
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  let m₁ : ℕ := (eigFinset X₁).sup fun lam₁ ↦ nilpotencyClass (spectralNilp X₁ lam₁)
  let m₂ : ℕ := (eigFinset X₂).sup fun lam₂ ↦ nilpotencyClass (spectralNilp X₂ lam₂)
  let A₁ : Matrix ι ι ℂ :=
    ∑ lam₁ ∈ eigFinset X₁, ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
      (iteratedDeriv q₁ f lam₁ / (q₁.factorial : ℂ)) • (spectralNilp X₁ lam₁) ^ q₁
  let A₂ : Matrix ι ι ℂ :=
    ∑ lam₂ ∈ eigFinset X₂, ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
      (iteratedDeriv q₂ f lam₂ / (q₂.factorial : ℂ)) • (spectralNilp X₂ lam₂) ^ q₂
  have hpow₁ : A₁ ^ m₁ = 0 := muTerm_sum_pow_eq_zero f X₁
  have hpow₂ : A₂ ^ m₂ = 0 := muTerm_sum_pow_eq_zero f X₂
  have hcommA : Commute A₁ A₂ :=
    Commute.sum_left _ _ _ fun lam₁ hl₁ ↦ Commute.sum_left _ _ _ fun q₁ _ ↦
      Commute.sum_right _ _ _ fun lam₂ hl₂ ↦ Commute.sum_right _ _ _ fun q₂ _ ↦
        (((hcomm₁₂ lam₁ hl₁ lam₂ hl₂).pow_left q₁).pow_right q₂).smul_left _ |>.smul_right _
  have hpow_mu : (muTerm f X₁ X₂) ^ (m₁ + m₂ - 1) = 0 := by
    have hsub : muTerm f X₁ X₂ = (1 : ℂ) • A₁ + (-1 : ℂ) • A₂ := by
      rw [muTerm_def, one_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [hsub]
    exact commute_nilpotent_linear_comb_pow_pred_eq_zero hcommA hpow₁ hpow₂ 1 (-1)
  have hnilp : IsNilpotent (muTerm f X₁ X₂) := ⟨m₁ + m₂ - 1, hpow_mu⟩
  exact ⟨hnilp, le_min (nilpotencyClass_le_card hnilp) (Nat.sInf_le hpow_mu)⟩

/-- Counterexample showing that Proposition 4 does
not satisfy the equality `nilpotencyClass (muTerm f X₁ X₂) = min n (m₁ + m₂)` under Section 5.1's
standing assumptions: taking `4 × 4` matrices `X₁ = Matrix.single 0 1 1` (`eigFinset X₁ = {0}`,
`m₁ = 2`), `X₂ = 1 + Matrix.single 2 3 1` (`eigFinset X₂ = {1}`, `m₂ = 2`), and the entire
function `f = id`, `muTerm id X₁ X₂ = E₀₁ - E₂₃ ≠ 0` has `(E₀₁ - E₂₃) ^ 2 = 0`, so
`nilpotencyClass (muTerm id X₁ X₂) = 2 < 4 = min 4 (m₁ + m₂)`. -/
theorem counterexample_prop_commutative_exact_index :
    ∃ (X₁ X₂ : Matrix (Fin 4) (Fin 4) ℂ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f Set.univ ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂) ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
        Commute (spectralNilp X₁ lam₁) (spectralNilp X₂ lam₂)) ∧
      muTerm f X₁ X₂ ≠ 0 ∧
      nilpotencyClass (muTerm f X₁ X₂) <
        min 4 (((eigFinset X₁).sup fun lam₁ ↦ nilpotencyClass (spectralNilp X₁ lam₁)) +
          ((eigFinset X₂).sup fun lam₂ ↦ nilpotencyClass (spectralNilp X₂ lam₂))) := by
  let N₁ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 0 1 1
  let N₂ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 2 3 1
  let X₁ : Matrix (Fin 4) (Fin 4) ℂ := N₁
  let X₂ : Matrix (Fin 4) (Fin 4) ℂ := (1 : ℂ) • 1 + N₂
  let f : ℂ → ℂ := id
  have hN₁sq : N₁ ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, N₁, Matrix.mul_apply, Matrix.single]
  have hN₂sq : N₂ ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, N₂, Matrix.mul_apply, Matrix.single]
  have heig₁ : eigFinset X₁ = {0} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨by obtain ⟨l, hl⟩ := eigFinset_nonempty X₁
        rwa [(isNilpotent_iff_eigFinset_subset_zero X₁).mp ⟨2, hN₁sq⟩ l hl] at hl,
     (isNilpotent_iff_eigFinset_subset_zero X₁).mp ⟨2, hN₁sq⟩⟩
  have heig₂ : eigFinset X₂ = {1} := by
    have hsub : ∀ lam ∈ eigFinset X₂, lam = 1 := by
      intro lam hlam
      obtain ⟨v, hAv, hv⟩ := (mem_eigFinset_iff_hasEigenvalue.mp hlam).exists_hasEigenvector
      have hv1 : X₂.toLin' v = lam • v := Module.End.mem_eigenspace_iff.mp hAv
      have hv2 : N₂.toLin' v = (lam - 1) • v := by
        have hN₂eq : N₂ = X₂ - (1 : ℂ) • 1 := by simp [X₂]
        rw [hN₂eq, map_sub, map_smul, Matrix.toLin'_one, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.id_apply, hv1, sub_smul, one_smul]
      have hv3 : (N₂ ^ 2).toLin' v = (lam - 1) ^ 2 • v := by
        rw [sq, Matrix.toLin'_mul, LinearMap.comp_apply, hv2, map_smul, hv2, smul_smul, ← sq]
      rw [hN₂sq, map_zero, LinearMap.zero_apply] at hv3
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hv3.symm).resolve_right hv))
    exact Finset.eq_singleton_iff_unique_mem.mpr
      ⟨by obtain ⟨l, hl⟩ := eigFinset_nonempty X₂; rwa [hsub l hl] at hl, hsub⟩
  have hP₁ : spectralProj X₁ 0 = 1 := by
    have h := sum_spectralProj X₁; rwa [heig₁, Finset.sum_singleton] at h
  have hP₂ : spectralProj X₂ 1 = 1 := by
    have h := sum_spectralProj X₂; rwa [heig₂, Finset.sum_singleton] at h
  have hsn₁ : spectralNilp X₁ 0 = N₁ := by
    simpa [X₁, hP₁] using spectralNilp_eq_sub_smul_mul_spectralProj X₁ 0
  have hsn₂ : spectralNilp X₂ 1 = N₂ := by
    calc spectralNilp X₂ 1
        = (X₂ - (1 : ℂ) • 1) * spectralProj X₂ 1 :=
            spectralNilp_eq_sub_smul_mul_spectralProj X₂ 1
      _ = N₂ := by rw [hP₂, mul_one]; simp [X₂]
  have hN₁₂ : N₁ * N₂ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N₁, N₂, Matrix.mul_apply, Matrix.single]
  have hN₂₁ : N₂ * N₁ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N₁, N₂, Matrix.mul_apply, Matrix.single]
  have hcomm : Commute N₁ N₂ := hN₁₂.trans hN₂₁.symm
  have hidx₁ : nilpotencyClass (spectralNilp X₁ 0) = 2 := by
    rw [hsn₁]
    exact nilpotencyClass_eq_two_of_sq_zero hN₁sq (i := 0) (j := 1) (by simp [N₁, Matrix.single])
  have hidx₂ : nilpotencyClass (spectralNilp X₂ 1) = 2 := by
    rw [hsn₂]
    exact nilpotencyClass_eq_two_of_sq_zero hN₂sq (i := 2) (j := 3) (by simp [N₂, Matrix.single])
  have hmu : muTerm f X₁ X₂ = N₁ - N₂ := by
    rw [muTerm_def, heig₁, heig₂, Finset.sum_singleton, Finset.sum_singleton,
      hidx₁, hidx₂, hsn₁, hsn₂]
    simp [f, iteratedDeriv_one]
  have hmusq : (muTerm f X₁ X₂) ^ 2 = 0 := by
    rw [hmu, sq, sub_mul, mul_sub, mul_sub, hN₁₂, hN₂₁, ← sq, ← sq, hN₁sq, hN₂sq]
    simp
  refine ⟨X₁, X₂, f, fun z _ ↦ analyticAt_id, ?_, ?_, ?_, ?_⟩
  · intro lam₁ hl₁ lam₂ hl₂
    rw [heig₁, Finset.mem_singleton] at hl₁
    rw [heig₂, Finset.mem_singleton] at hl₂
    rw [hl₁, hl₂]; norm_num
  · intro lam₁ hl₁ lam₂ hl₂
    rw [heig₁, Finset.mem_singleton] at hl₁
    rw [heig₂, Finset.mem_singleton] at hl₂
    subst hl₁ hl₂; rwa [hsn₁, hsn₂]
  · rw [hmu]
    intro h0
    have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 1) h0
    simp [N₁, N₂, Matrix.single] at h01
  · have hle : nilpotencyClass (muTerm f X₁ X₂) ≤ 2 := Nat.sInf_le hmusq
    have hs1 : ((eigFinset X₁).sup fun lam₁ ↦ nilpotencyClass (spectralNilp X₁ lam₁)) = 2 := by
      rw [heig₁, Finset.sup_singleton, hidx₁]
    have hs2 : ((eigFinset X₂).sup fun lam₂ ↦ nilpotencyClass (spectralNilp X₂ lam₂)) = 2 := by
      rw [heig₂, Finset.sup_singleton, hidx₂]
    rw [hs1, hs2]; omega

end DeviationAndNilpotency

end Papers.arxiv_2503_16239
