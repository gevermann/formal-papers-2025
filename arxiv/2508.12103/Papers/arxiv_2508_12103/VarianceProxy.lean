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

public import Mathlib.Data.List.TFAE
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2508_12103.Defs

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Optimal Sub-Poisson Variance Proxies and Variance Bounds

This module develops the theory of optimal sub-Poisson variance proxies: equivalence between
sub-Poisson MGF domination and bounds on `optUpperSubPoissonVarProxy`,
`optLowerSubPoissonVarProxy`, and `optSubPoissonVarProxy`, attainment of the least variance proxy,
the lower bound of variance by optimal variance proxies (including finite second moments via
truncation), and the characterization of vanishing variance proxies by almost-sure constancy.

## Main declarations

- `Papers.arxiv_2508_12103.optUpperSubPoissonVarProxy_le_coe_iff`,
  `Papers.arxiv_2508_12103.optLowerSubPoissonVarProxy_le_coe_iff`,
  `Papers.arxiv_2508_12103.optSubPoissonVarProxy_le_coe_iff`: equivalence between proxy bounds
  and sub-Poisson MGF domination.
- `Papers.arxiv_2508_12103.isUpperSubPoisson_iff_optUpperSubPoissonVarProxy_lt_top`,
  `Papers.arxiv_2508_12103.isLowerSubPoisson_iff_optLowerSubPoissonVarProxy_lt_top`,
  `Papers.arxiv_2508_12103.isSubPoisson_iff_optSubPoissonVarProxy_lt_top`: finiteness of optimal
  variance proxies characterizes sub-Poissonity.
- `Papers.arxiv_2508_12103.isLeast_hasUpperSubPoissonMGF`,
  `Papers.arxiv_2508_12103.isLeast_hasLowerSubPoissonMGF`,
  `Papers.arxiv_2508_12103.isLeast_hasSubPoissonMGF`: attainment and minimality of the optimal
  variance proxies.
- `Papers.arxiv_2508_12103.memLp_two_of_hasUpperSubPoissonMGF`,
  `Papers.arxiv_2508_12103.variance_le_of_hasUpperSubPoissonMGF`,
  `Papers.arxiv_2508_12103.ofReal_variance_le_optUpperSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.ofReal_variance_le_optLowerSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.ofReal_variance_le_optSubPoissonVarProxy`: finite second moment and
  variance bounds `Var[X; P] ≤ σ_{\mathrm{SP}±}^2(X) ≤ σ_{\mathrm{SP}}^2(X)`.
- `Papers.arxiv_2508_12103.isConst_ae_tfae_subPoissonVarProxy`: equivalence between `X = E[X]`
  a.s. and vanishing optimal sub-Poisson variance proxies.

## Source correspondence

- `Manuscript-Revision1-arxiv-journal-reference.tex`:
  - Section 4:
    - `\label{the:ProxySP}`: `optUpperSubPoissonVarProxy_le_coe_iff`,
      `optLowerSubPoissonVarProxy_le_coe_iff`, `optSubPoissonVarProxy_le_coe_iff`,
      `isUpperSubPoisson_iff_optUpperSubPoissonVarProxy_lt_top`,
      `isLowerSubPoisson_iff_optLowerSubPoissonVarProxy_lt_top`,
      `isSubPoisson_iff_optSubPoissonVarProxy_lt_top`,
      `hasUpperSubPoissonMGF_optUpperSubPoissonVarProxy`, `isLeast_hasUpperSubPoissonMGF`,
      `hasLowerSubPoissonMGF_optLowerSubPoissonVarProxy`, `isLeast_hasLowerSubPoissonMGF`,
      `hasSubPoissonMGF_optSubPoissonVarProxy`, `isLeast_hasSubPoissonMGF`.
    - `\label{the:Variance}`: `optUpperSubPoissonVarProxy_le_optSubPoissonVarProxy`,
      `optLowerSubPoissonVarProxy_le_optSubPoissonVarProxy`, `memLp_two_of_hasUpperSubPoissonMGF`,
      `variance_le_of_hasUpperSubPoissonMGF`, `memLp_two_of_hasLowerSubPoissonMGF`,
      `variance_le_of_hasLowerSubPoissonMGF`, `memLp_two_of_hasSubPoissonMGF`,
      `variance_le_of_hasSubPoissonMGF`, `evariance_le_optUpperSubPoissonVarProxy`,
      `evariance_le_optLowerSubPoissonVarProxy`, `evariance_le_optSubPoissonVarProxy`,
      `ofReal_variance_le_optUpperSubPoissonVarProxy`,
      `ofReal_variance_le_optLowerSubPoissonVarProxy`,
      `ofReal_variance_le_optSubPoissonVarProxy`.
    - `\label{the:Zero}`: `isConst_ae_tfae_subPoissonVarProxy`,
      `optUpperSubPoissonVarProxy_eq_zero_iff`, `optLowerSubPoissonVarProxy_eq_zero_iff`,
      `optSubPoissonVarProxy_eq_zero_iff`, `optUpperSubPoissonVarProxy_const`,
      `optLowerSubPoissonVarProxy_const`, `optSubPoissonVarProxy_const`,
      `hasUpperSubPoissonMGF_zero_iff`, `hasLowerSubPoissonMGF_zero_iff`,
      `hasSubPoissonMGF_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2508_12103

section OptimalProxyCharacterization

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An integrable random variable satisfies `σ_{\mathrm{SP}+}^2(X) ≤ v` if and only if it has
upper sub-Poisson MGF with variance proxy `v`. -/
theorem optUpperSubPoissonVarProxy_le_coe_iff {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (v : ℝ≥0) :
    optUpperSubPoissonVarProxy X P ≤ (v : ℝ≥0∞) ↔ HasUpperSubPoissonMGF X v P := by
  rw [optUpperSubPoissonVarProxy_def, iSup_le_iff, Subtype.forall, hasUpperSubPoissonMGF_iff]
  constructor
  · intro h
    refine ⟨hX, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
    · rcases hlam.eq_or_lt with rfl | hpos
      · simp
      · exact ((eRatioSubPoisson_le_coe_iff hX hpos.ne' v).mp (h lam hpos)).1
    · rcases hlam.eq_or_lt with rfl | hpos
      · simp
      · have hmgf := ((eRatioSubPoisson_le_coe_iff hX hpos.ne' v).mp (h lam hpos)).2
        rwa [abs_of_pos hpos] at hmgf
  · rintro ⟨_, hint, hmgf⟩ lam hlam
    refine (eRatioSubPoisson_le_coe_iff hX hlam.ne' v).mpr ⟨hint lam hlam.le, ?_⟩
    simpa [abs_of_pos hlam] using hmgf lam hlam.le

/-- An integrable random variable satisfies `σ_{\mathrm{SP}-}^2(X) ≤ v` if and only if it has
lower sub-Poisson MGF with variance proxy `v`. -/
theorem optLowerSubPoissonVarProxy_le_coe_iff {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (v : ℝ≥0) :
    optLowerSubPoissonVarProxy X P ≤ (v : ℝ≥0∞) ↔ HasLowerSubPoissonMGF X v P := by
  rw [optLowerSubPoissonVarProxy_def, hasLowerSubPoissonMGF_iff]
  exact optUpperSubPoissonVarProxy_le_coe_iff hX.neg v

/-- An integrable random variable satisfies `σ_{\mathrm{SP}}^2(X) ≤ v` if and only if it has
two-sided sub-Poisson MGF with variance proxy `v`. -/
theorem optSubPoissonVarProxy_le_coe_iff {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (v : ℝ≥0) :
    optSubPoissonVarProxy X P ≤ (v : ℝ≥0∞) ↔ HasSubPoissonMGF X v P := by
  rw [optSubPoissonVarProxy_eq_sup, sup_le_iff, hasSubPoissonMGF_iff,
    optUpperSubPoissonVarProxy_le_coe_iff hX v, optLowerSubPoissonVarProxy_le_coe_iff hX v]

/-- An integrable random variable is upper sub-Poisson if and only if its optimal upper
sub-Poisson variance proxy is finite. -/
theorem isUpperSubPoisson_iff_optUpperSubPoissonVarProxy_lt_top {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    IsUpperSubPoisson X P ↔ optUpperSubPoissonVarProxy X P < ⊤ := by
  rw [isUpperSubPoisson_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ((optUpperSubPoissonVarProxy_le_coe_iff hX v).mpr hv).trans_lt ENNReal.coe_lt_top
  · intro hlt
    refine ⟨(optUpperSubPoissonVarProxy X P).toNNReal,
      (optUpperSubPoissonVarProxy_le_coe_iff hX _).mp ?_⟩
    rw [ENNReal.coe_toNNReal hlt.ne]

/-- An integrable random variable is lower sub-Poisson if and only if its optimal lower
sub-Poisson variance proxy is finite. -/
theorem isLowerSubPoisson_iff_optLowerSubPoissonVarProxy_lt_top {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    IsLowerSubPoisson X P ↔ optLowerSubPoissonVarProxy X P < ⊤ := by
  rw [isLowerSubPoisson_iff, optLowerSubPoissonVarProxy_def]
  exact isUpperSubPoisson_iff_optUpperSubPoissonVarProxy_lt_top hX.neg

/-- An integrable random variable is sub-Poisson if and only if its optimal sub-Poisson variance
proxy is finite. -/
theorem isSubPoisson_iff_optSubPoissonVarProxy_lt_top {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    IsSubPoisson X P ↔ optSubPoissonVarProxy X P < ⊤ := by
  rw [isSubPoisson_iff_isUpperSubPoisson_and_isLowerSubPoisson, optSubPoissonVarProxy_eq_sup,
    sup_lt_iff, isUpperSubPoisson_iff_optUpperSubPoissonVarProxy_lt_top hX,
    isLowerSubPoisson_iff_optLowerSubPoissonVarProxy_lt_top hX]

/-- For an upper sub-Poisson random variable, its optimal upper sub-Poisson variance proxy is an
attained upper sub-Poisson variance proxy. -/
theorem hasUpperSubPoissonMGF_optUpperSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsUpperSubPoisson X P) :
    HasUpperSubPoissonMGF X (optUpperSubPoissonVarProxy X P).toNNReal P := by
  have hlt := (isUpperSubPoisson_iff_optUpperSubPoissonVarProxy_lt_top h.integrable).mp h
  refine (optUpperSubPoissonVarProxy_le_coe_iff h.integrable _).mp ?_
  rw [ENNReal.coe_toNNReal hlt.ne]

/-- For an upper sub-Poisson random variable, `(optUpperSubPoissonVarProxy X P).toNNReal` is the
least upper sub-Poisson variance proxy. -/
theorem isLeast_hasUpperSubPoissonMGF {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsUpperSubPoisson X P) :
    IsLeast {v : ℝ≥0 | HasUpperSubPoissonMGF X v P} (optUpperSubPoissonVarProxy X P).toNNReal := by
  refine ⟨hasUpperSubPoissonMGF_optUpperSubPoissonVarProxy h, fun v hv ↦ ?_⟩
  have hlt := (isUpperSubPoisson_iff_optUpperSubPoissonVarProxy_lt_top h.integrable).mp h
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hlt.ne]
  exact (optUpperSubPoissonVarProxy_le_coe_iff h.integrable v).mpr hv

/-- For a lower sub-Poisson random variable, its optimal lower sub-Poisson variance proxy is an
attained lower sub-Poisson variance proxy. -/
theorem hasLowerSubPoissonMGF_optLowerSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsLowerSubPoisson X P) :
    HasLowerSubPoissonMGF X (optLowerSubPoissonVarProxy X P).toNNReal P := by
  rw [optLowerSubPoissonVarProxy_def, hasLowerSubPoissonMGF_iff]
  exact hasUpperSubPoissonMGF_optUpperSubPoissonVarProxy (isLowerSubPoisson_iff.mp h)

/-- For a lower sub-Poisson random variable, `(optLowerSubPoissonVarProxy X P).toNNReal` is the
least lower sub-Poisson variance proxy. -/
theorem isLeast_hasLowerSubPoissonMGF {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsLowerSubPoisson X P) :
    IsLeast {v : ℝ≥0 | HasLowerSubPoissonMGF X v P} (optLowerSubPoissonVarProxy X P).toNNReal := by
  refine ⟨hasLowerSubPoissonMGF_optLowerSubPoissonVarProxy h, fun v hv ↦ ?_⟩
  have hlt := (isLowerSubPoisson_iff_optLowerSubPoissonVarProxy_lt_top h.integrable).mp h
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hlt.ne]
  exact (optLowerSubPoissonVarProxy_le_coe_iff h.integrable v).mpr hv

/-- For a sub-Poisson random variable, its optimal sub-Poisson variance proxy is an attained
sub-Poisson variance proxy. -/
theorem hasSubPoissonMGF_optSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsSubPoisson X P) :
    HasSubPoissonMGF X (optSubPoissonVarProxy X P).toNNReal P := by
  have hlt := (isSubPoisson_iff_optSubPoissonVarProxy_lt_top h.integrable).mp h
  refine (optSubPoissonVarProxy_le_coe_iff h.integrable _).mp ?_
  rw [ENNReal.coe_toNNReal hlt.ne]

/-- For a sub-Poisson random variable, `(optSubPoissonVarProxy X P).toNNReal` is the least
two-sided sub-Poisson variance proxy. -/
theorem isLeast_hasSubPoissonMGF {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsSubPoisson X P) :
    IsLeast {v : ℝ≥0 | HasSubPoissonMGF X v P} (optSubPoissonVarProxy X P).toNNReal := by
  refine ⟨hasSubPoissonMGF_optSubPoissonVarProxy h, fun v hv ↦ ?_⟩
  have hlt := (isSubPoisson_iff_optSubPoissonVarProxy_lt_top h.integrable).mp h
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hlt.ne]
  exact (optSubPoissonVarProxy_le_coe_iff h.integrable v).mpr hv

end OptimalProxyCharacterization

section VarianceBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The optimal upper sub-Poisson variance proxy is at most the two-sided proxy. -/
theorem optUpperSubPoissonVarProxy_le_optSubPoissonVarProxy (X : Ω → ℝ) (P : Measure Ω) :
    optUpperSubPoissonVarProxy X P ≤ optSubPoissonVarProxy X P := by
  rw [optSubPoissonVarProxy_eq_sup]
  exact le_sup_left

/-- The optimal lower sub-Poisson variance proxy is at most the two-sided proxy. -/
theorem optLowerSubPoissonVarProxy_le_optSubPoissonVarProxy (X : Ω → ℝ) (P : Measure Ω) :
    optLowerSubPoissonVarProxy X P ≤ optSubPoissonVarProxy X P := by
  rw [optSubPoissonVarProxy_eq_sup]
  exact le_sup_right

private lemma exp_sub_one_le_mul_exp (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h1 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
  have h2 : (-u + 1) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma intervalIntegral_one_sub : ∫ s in (0 : ℝ)..1, (1 - s) = (1 / 2 : ℝ) := by
  have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - s) s := by
    intro s _
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
      convert (hasDerivAt_pow 2 s).div_const 2 using 1
      ring
    exact (hasDerivAt_id s).sub hsq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

private lemma bennettPhi_le_sq_div_two_mul_exp {lam : ℝ} (hlam : 0 ≤ lam) :
    ProbabilityTheory.bennettPhi lam ≤ (lam ^ 2 / 2) * Real.exp lam := by
  rw [ProbabilityTheory.bennettPhi_eq_sq_mul_intervalIntegral]
  have hmono : ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * lam) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp lam := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hexp : Real.exp (s * lam) ≤ Real.exp lam :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left hlam hs.2)
    exact mul_le_mul_of_nonneg_left hexp hs1
  have hint : ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp lam = (1 / 2 : ℝ) * Real.exp lam := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral_one_sub]
  rw [hint] at hmono
  calc
    lam ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * lam)
      ≤ lam ^ 2 * ((1 / 2 : ℝ) * Real.exp lam) :=
        mul_le_mul_of_nonneg_left hmono (sq_nonneg lam)
    _ = (lam ^ 2 / 2) * Real.exp lam := by ring

private lemma sq_mul_exp_neg_le_bennettPhi {lam B x : ℝ} (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (hx : |x| ≤ B) :
    (lam ^ 2 / 2) * Real.exp (-lam * B) * x ^ 2 ≤ ProbabilityTheory.bennettPhi (lam * x) := by
  rw [ProbabilityTheory.bennettPhi_eq_sq_mul_intervalIntegral]
  have hx_ge : -B ≤ x := (abs_le.mp hx).1
  have hmono : ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (-lam * B) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (lam * x)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hs.1
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hmul1 : -(s * (lam * B)) ≤ s * (lam * x) := by
      have h1 : s * (lam * (-B)) ≤ s * (lam * x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_ge hlam) hs0
      linarith
    have hmul2 : -lam * B ≤ -(s * (lam * B)) := by
      have h2 : s * (lam * B) ≤ 1 * (lam * B) :=
        mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hlam hB)
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hmul2.trans hmul1)) hs1
  have hint : ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (-lam * B) =
      (1 / 2 : ℝ) * Real.exp (-lam * B) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral_one_sub]
  rw [hint] at hmono
  calc
    (lam ^ 2 / 2) * Real.exp (-lam * B) * x ^ 2
      = (lam * x) ^ 2 * ((1 / 2 : ℝ) * Real.exp (-lam * B)) := by ring
    _ ≤ (lam * x) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (lam * x)) :=
        mul_le_mul_of_nonneg_left hmono (sq_nonneg _)

private lemma continuous_bennettPhi : Continuous ProbabilityTheory.bennettPhi := by
  have h : ProbabilityTheory.bennettPhi = fun u : ℝ ↦ Real.exp u - 1 - u := by
    ext u
    exact ProbabilityTheory.bennettPhi_def u
  rw [h]
  fun_prop

private lemma evariance_le_ofReal_of_hasUpperSubPoissonMGF {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : HasUpperSubPoissonMGF X v P) :
    eVar[X; P] ≤ ENNReal.ofReal (v : ℝ) := by
  classical
  let Y : Ω → ℝ := fun ω ↦ X ω - P[X]
  have hX : Integrable X P := h.integrable
  have hY_int : Integrable Y P := hX.sub (integrable_const _)
  have hY_meas : AEStronglyMeasurable Y P := hY_int.aestronglyMeasurable
  have hY_mean : P[Y] = 0 := by
    rw [integral_sub hX (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  let Y' : Ω → ℝ := hY_meas.mk Y
  have hYY' : Y =ᵐ[P] Y' := hY_meas.ae_eq_mk
  let Yn : ℕ → Ω → ℝ := fun n ω ↦ if |Y ω| ≤ (n : ℝ) then Y ω else 0
  let Yn' : ℕ → Ω → ℝ := fun n ω ↦ if |Y' ω| ≤ (n : ℝ) then Y' ω else 0
  have hYn_meas : ∀ n : ℕ, AEStronglyMeasurable (Yn n) P := by
    intro n
    have hsm : StronglyMeasurable (Yn' n) := by
      refine Measurable.stronglyMeasurable ?_
      exact Measurable.ite
        (measurableSet_le (continuous_abs.measurable.comp hY_meas.stronglyMeasurable_mk.measurable)
          measurable_const)
        hY_meas.stronglyMeasurable_mk.measurable measurable_const
    refine hsm.aestronglyMeasurable.congr ?_
    filter_upwards [hYY'.symm] with ω hω
    simp [Yn, Yn', hω]
  have hYn_abs : ∀ (n : ℕ) (ω : Ω), |Yn n ω| ≤ (n : ℝ) := by
    intro n ω
    dsimp only [Yn]
    split_ifs with hle
    · exact hle
    · simp
  have hYn_bound : ∀ n : ℕ, ∫ ω, Yn n ω ^ 2 ∂P ≤ (v : ℝ) := by
    intro n
    have hYn_memLp : MemLp (Yn n) 2 P := MemLp.of_bound (hYn_meas n) (n : ℝ)
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hYn_abs n ω)
    have hYn_int : Integrable (Yn n) P := hYn_memLp.integrable one_le_two
    have hYn2_int : Integrable (fun ω ↦ Yn n ω ^ 2) P := hYn_memLp.integrable_sq
    have h_lam : ∀ lam ∈ Set.Ioi (0 : ℝ),
        Real.exp (-lam * (n : ℝ)) * ∫ ω, Yn n ω ^ 2 ∂P ≤
          (v : ℝ) * Real.exp lam *
            Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam) := by
      intro lam hlam
      change 0 < lam at hlam
      have hYn_exp_int : Integrable (fun ω ↦ Real.exp (lam * Yn n ω)) P := by
        refine (MemLp.of_bound (p := 1) ?_ (Real.exp (|lam| * (n : ℝ)))
          (ae_of_all _ fun ω ↦ ?_)).integrable le_rfl
        · exact (measurable_exp.comp_aemeasurable
            ((hYn_meas n).aemeasurable.const_mul lam)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          calc
            lam * Yn n ω ≤ |lam * Yn n ω| := le_abs_self _
            _ = |lam| * |Yn n ω| := abs_mul lam (Yn n ω)
            _ ≤ |lam| * (n : ℝ) := mul_le_mul_of_nonneg_left (hYn_abs n ω) (abs_nonneg lam)
      let phiY : Ω → ℝ := fun ω ↦ ProbabilityTheory.bennettPhi (lam * Y ω)
      let phiYn : Ω → ℝ := fun ω ↦ ProbabilityTheory.bennettPhi (lam * Yn n ω)
      have hphiY_int : Integrable phiY P := by
        have hfn : phiY = fun ω ↦ Real.exp (lam * Y ω) - 1 - lam * Y ω := by
          ext ω
          exact ProbabilityTheory.bennettPhi_def _
        rw [hfn]
        exact ((h.integrable_exp_mul lam hlam.le).sub (integrable_const 1)).sub
          (hY_int.const_mul lam)
      have hphiYn_int : Integrable phiYn P := by
        have hfn : phiYn = fun ω ↦ Real.exp (lam * Yn n ω) - 1 - lam * Yn n ω := by
          ext ω
          exact ProbabilityTheory.bennettPhi_def _
        rw [hfn]
        exact (hYn_exp_int.sub (integrable_const 1)).sub (hYn_int.const_mul lam)
      have h_pt : ∀ ω : Ω, phiYn ω ≤ phiY ω := by
        intro ω
        dsimp only [phiYn, phiY, Yn]
        split_ifs
        · exact le_rfl
        · rw [mul_zero, ProbabilityTheory.bennettPhi_zero]
          exact ProbabilityTheory.bennettPhi_nonneg _
      have h_int_phiY : ∫ ω, phiY ω ∂P = mgf Y P lam - 1 := by
        have hfn : phiY = fun ω ↦ Real.exp (lam * Y ω) - 1 - lam * Y ω := by
          ext ω
          exact ProbabilityTheory.bennettPhi_def _
        have h1 : Integrable (fun ω ↦ Real.exp (lam * Y ω) - 1) P :=
          (h.integrable_exp_mul lam hlam.le).sub (integrable_const 1)
        rw [hfn, integral_sub h1 (hY_int.const_mul lam),
          integral_sub (h.integrable_exp_mul lam hlam.le) (integrable_const 1),
          integral_const, probReal_univ, one_smul, integral_const_mul, hY_mean, mul_zero,
          sub_zero]
        rfl
      have h_int_Yn2 : (lam ^ 2 / 2) * Real.exp (-lam * (n : ℝ)) * ∫ ω, Yn n ω ^ 2 ∂P ≤
          Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam) - 1 := by
        calc
          (lam ^ 2 / 2) * Real.exp (-lam * (n : ℝ)) * ∫ ω, Yn n ω ^ 2 ∂P
            = ∫ ω, (lam ^ 2 / 2) * Real.exp (-lam * (n : ℝ)) * Yn n ω ^ 2 ∂P :=
              (integral_const_mul _ _).symm
          _ ≤ ∫ ω, phiYn ω ∂P :=
              integral_mono (hYn2_int.const_mul _) hphiYn_int fun ω ↦
                sq_mul_exp_neg_le_bennettPhi hlam.le (Nat.cast_nonneg n) (hYn_abs n ω)
          _ ≤ ∫ ω, phiY ω ∂P := integral_mono hphiYn_int hphiY_int h_pt
          _ = mgf Y P lam - 1 := h_int_phiY
          _ ≤ Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam) - 1 :=
              sub_le_sub_right (h.mgf_le lam hlam.le) 1
      have h_rhs : Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam) - 1 ≤
          (lam ^ 2 / 2) * ((v : ℝ) * Real.exp lam *
            Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam)) := by
        have h1 := exp_sub_one_le_mul_exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam)
        have h2 : (v : ℝ) * ProbabilityTheory.bennettPhi lam ≤
            (v : ℝ) * ((lam ^ 2 / 2) * Real.exp lam) :=
          mul_le_mul_of_nonneg_left (bennettPhi_le_sq_div_two_mul_exp hlam.le) v.coe_nonneg
        have h3 := mul_le_mul_of_nonneg_right h2
          (Real.exp_pos ((v : ℝ) * ProbabilityTheory.bennettPhi lam)).le
        exact h1.trans (h3.trans_eq (by ring))
      have hmul : (lam ^ 2 / 2) * (Real.exp (-lam * (n : ℝ)) * ∫ ω, Yn n ω ^ 2 ∂P) ≤
          (lam ^ 2 / 2) * ((v : ℝ) * Real.exp lam *
            Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam)) := by
        calc
          (lam ^ 2 / 2) * (Real.exp (-lam * (n : ℝ)) * ∫ ω, Yn n ω ^ 2 ∂P)
            = (lam ^ 2 / 2) * Real.exp (-lam * (n : ℝ)) * ∫ ω, Yn n ω ^ 2 ∂P := by ring
          _ ≤ Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam) - 1 := h_int_Yn2
          _ ≤ (lam ^ 2 / 2) * ((v : ℝ) * Real.exp lam *
              Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam)) := h_rhs
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hlhs : Tendsto (fun lam : ℝ ↦ Real.exp (-lam * (n : ℝ)) * ∫ ω, Yn n ω ^ 2 ∂P)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, Yn n ω ^ 2 ∂P)) := by
      have hc : Continuous (fun lam : ℝ ↦ Real.exp (-lam * (n : ℝ)) * ∫ ω, Yn n ω ^ 2 ∂P) := by
        fun_prop
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    have hrhs : Tendsto (fun lam : ℝ ↦ (v : ℝ) * Real.exp lam *
          Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam))
        (𝓝[>] (0 : ℝ)) (𝓝 (v : ℝ)) := by
      have hc : Continuous (fun lam : ℝ ↦ (v : ℝ) * Real.exp lam *
          Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam)) :=
        (continuous_const.mul continuous_exp).mul
          (continuous_exp.comp (continuous_const.mul continuous_bennettPhi))
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (eventually_mem_nhdsWithin.mono fun lam hlam ↦ h_lam lam hlam)
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Yn n ω ^ 2)
  have hf_meas : ∀ n : ℕ, AEMeasurable (f n) P := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable ((hYn_meas n).aemeasurable.pow_const 2)
  have hf_mono : ∀ᵐ ω ∂P, Monotone fun n : ℕ ↦ f n ω := by
    refine ae_of_all _ fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal ?_
    dsimp only [Yn]
    split_ifs with hm hn hn
    · exact le_rfl
    · exact False.elim (hn (hm.trans (Nat.cast_le.mpr hmn)))
    · simp [sq_nonneg]
    · exact le_rfl
  have hf_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (ENNReal.ofReal (Y ω ^ 2))) := by
    refine ae_of_all _ fun ω ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |Y ω|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hle : |Y ω| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    dsimp only [f, Yn]
    split_ifs
    rfl
  have hlim : Tendsto (fun n : ℕ ↦ ∫⁻ ω, f n ω ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_tendsto
  have hlin_bound : ∀ n : ℕ, ∫⁻ ω, f n ω ∂P ≤ ENNReal.ofReal (v : ℝ) := by
    intro n
    have hYn_memLp : MemLp (Yn n) 2 P := MemLp.of_bound (hYn_meas n) (n : ℝ)
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hYn_abs n ω)
    have hYn2_int : Integrable (fun ω ↦ Yn n ω ^ 2) P := hYn_memLp.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hYn2_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hYn_bound n)
  rw [ProbabilityTheory.evariance_eq_lintegral_ofReal X P]
  exact le_of_tendsto hlim (Eventually.of_forall hlin_bound)

/-- Any random variable with a finite upper sub-Poisson variance proxy is square-integrable. -/
theorem memLp_two_of_hasUpperSubPoissonMGF {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : HasUpperSubPoissonMGF X v P) : MemLp X 2 P := by
  have hevar : eVar[X; P] < ⊤ :=
    (evariance_le_ofReal_of_hasUpperSubPoissonMGF h).trans_lt ENNReal.ofReal_lt_top
  exact (ProbabilityTheory.evariance_lt_top_iff_memLp h.integrable.aestronglyMeasurable).mp hevar

/-- The variance of an upper sub-Poisson random variable is bounded by its variance proxy. -/
theorem variance_le_of_hasUpperSubPoissonMGF {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : HasUpperSubPoissonMGF X v P) : Var[X; P] ≤ (v : ℝ) := by
  have hmem : MemLp X 2 P := memLp_two_of_hasUpperSubPoissonMGF h
  have hevar := evariance_le_ofReal_of_hasUpperSubPoissonMGF h
  rw [← ProbabilityTheory.ofReal_variance hmem, ENNReal.ofReal_le_ofReal_iff v.coe_nonneg] at hevar
  exact hevar

/-- Any random variable with a finite lower sub-Poisson variance proxy is square-integrable. -/
theorem memLp_two_of_hasLowerSubPoissonMGF {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : HasLowerSubPoissonMGF X v P) : MemLp X 2 P := by
  have hneg : MemLp (-X) 2 P :=
    memLp_two_of_hasUpperSubPoissonMGF ((hasLowerSubPoissonMGF_iff X v P).mp h)
  simpa using hneg.neg

/-- The variance of a lower sub-Poisson random variable is bounded by its variance proxy. -/
theorem variance_le_of_hasLowerSubPoissonMGF {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : HasLowerSubPoissonMGF X v P) : Var[X; P] ≤ (v : ℝ) := by
  rw [← ProbabilityTheory.variance_neg]
  exact variance_le_of_hasUpperSubPoissonMGF ((hasLowerSubPoissonMGF_iff X v P).mp h)

/-- Any sub-Poisson random variable is square-integrable. -/
theorem memLp_two_of_hasSubPoissonMGF {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : HasSubPoissonMGF X v P) : MemLp X 2 P :=
  memLp_two_of_hasUpperSubPoissonMGF h.upper

/-- The variance of a sub-Poisson random variable is bounded by its variance proxy. -/
theorem variance_le_of_hasSubPoissonMGF {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : HasSubPoissonMGF X v P) : Var[X; P] ≤ (v : ℝ) :=
  variance_le_of_hasUpperSubPoissonMGF h.upper

/-- Extended variance is bounded by the optimal upper sub-Poisson variance proxy. -/
theorem evariance_le_optUpperSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    eVar[X; P] ≤ optUpperSubPoissonVarProxy X P := by
  by_cases htop : optUpperSubPoissonVarProxy X P = ⊤
  · rw [htop]
    exact le_top
  · have hlt : optUpperSubPoissonVarProxy X P < ⊤ := lt_top_iff_ne_top.mpr htop
    have hU : IsUpperSubPoisson X P :=
      (isUpperSubPoisson_iff_optUpperSubPoissonVarProxy_lt_top hX).mpr hlt
    calc
      eVar[X; P] ≤ ENNReal.ofReal ((optUpperSubPoissonVarProxy X P).toNNReal : ℝ) :=
        evariance_le_ofReal_of_hasUpperSubPoissonMGF
          (hasUpperSubPoissonMGF_optUpperSubPoissonVarProxy hU)
      _ = ((optUpperSubPoissonVarProxy X P).toNNReal : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ = optUpperSubPoissonVarProxy X P := ENNReal.coe_toNNReal htop

/-- Extended variance is bounded by the optimal lower sub-Poisson variance proxy. -/
theorem evariance_le_optLowerSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    eVar[X; P] ≤ optLowerSubPoissonVarProxy X P := by
  have hneg : eVar[-X; P] = eVar[X; P] := by
    rw [ProbabilityTheory.evariance_eq_lintegral_ofReal,
      ProbabilityTheory.evariance_eq_lintegral_ofReal]
    congr 1 with ω
    simp only [Pi.neg_apply, integral_neg]
    have hsq : (-X ω - -P[X]) ^ 2 = (X ω - P[X]) ^ 2 := by ring
    rw [hsq]
  rw [← hneg, optLowerSubPoissonVarProxy_def]
  exact evariance_le_optUpperSubPoissonVarProxy hX.neg

/-- Extended variance is bounded by the optimal two-sided sub-Poisson variance proxy. -/
theorem evariance_le_optSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    eVar[X; P] ≤ optSubPoissonVarProxy X P :=
  (evariance_le_optUpperSubPoissonVarProxy hX).trans
    (optUpperSubPoissonVarProxy_le_optSubPoissonVarProxy X P)

/-- Variance is bounded by the optimal upper sub-Poisson variance proxy in `[0, ∞]`. -/
theorem ofReal_variance_le_optUpperSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    ENNReal.ofReal (Var[X; P]) ≤ optUpperSubPoissonVarProxy X P := by
  by_cases htop : optUpperSubPoissonVarProxy X P = ⊤
  · rw [htop]
    exact le_top
  · have hlt : optUpperSubPoissonVarProxy X P < ⊤ := lt_top_iff_ne_top.mpr htop
    have hU : IsUpperSubPoisson X P :=
      (isUpperSubPoisson_iff_optUpperSubPoissonVarProxy_lt_top hX).mpr hlt
    calc
      ENNReal.ofReal (Var[X; P])
        ≤ ENNReal.ofReal ((optUpperSubPoissonVarProxy X P).toNNReal : ℝ) :=
          ENNReal.ofReal_le_ofReal (variance_le_of_hasUpperSubPoissonMGF
            (hasUpperSubPoissonMGF_optUpperSubPoissonVarProxy hU))
      _ = ((optUpperSubPoissonVarProxy X P).toNNReal : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ = optUpperSubPoissonVarProxy X P := ENNReal.coe_toNNReal htop

/-- Variance is bounded by the optimal lower sub-Poisson variance proxy in `[0, ∞]`. -/
theorem ofReal_variance_le_optLowerSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    ENNReal.ofReal (Var[X; P]) ≤ optLowerSubPoissonVarProxy X P := by
  rw [← ProbabilityTheory.variance_neg, optLowerSubPoissonVarProxy_def]
  exact ofReal_variance_le_optUpperSubPoissonVarProxy hX.neg

/-- Variance is bounded by the optimal two-sided sub-Poisson variance proxy in `[0, ∞]`. -/
theorem ofReal_variance_le_optSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    ENNReal.ofReal (Var[X; P]) ≤ optSubPoissonVarProxy X P :=
  (ofReal_variance_le_optUpperSubPoissonVarProxy hX).trans
    (optUpperSubPoissonVarProxy_le_optSubPoissonVarProxy X P)

end VarianceBounds

section ZeroVarianceProxy

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma hasUpperSubPoissonMGF_zero_of_ae_eq_integral {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (hconst : X =ᵐ[P] fun _ ↦ P[X]) :
    HasUpperSubPoissonMGF X 0 P := by
  have hsub : (fun ω ↦ X ω - P[X]) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hconst] with ω hω
    simp [hω]
  refine ⟨hX, fun lam _ ↦ ?_, fun lam _ ↦ ?_⟩
  · refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [hsub] with ω hω
    simp [hω]
  · have hexp : (fun ω ↦ Real.exp (lam * (X ω - P[X]))) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hsub] with ω hω
      simp [hω]
    have hmgf : mgf (fun ω ↦ X ω - P[X]) P lam = 1 := by
      calc
        mgf (fun ω ↦ X ω - P[X]) P lam = ∫ _ : Ω, (1 : ℝ) ∂P := integral_congr_ae hexp
        _ = 1 := by simp
    simp [hmgf]

/-- For an integrable random variable `X`, being almost surely equal to `E[X]` is equivalent to
having zero two-sided, upper, or lower optimal sub-Poisson variance proxy. -/
theorem isConst_ae_tfae_subPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    List.TFAE [X =ᵐ[P] fun _ ↦ P[X], optSubPoissonVarProxy X P = 0,
      optUpperSubPoissonVarProxy X P = 0, optLowerSubPoissonVarProxy X P = 0] := by
  have h12 : (X =ᵐ[P] fun _ ↦ P[X]) → optSubPoissonVarProxy X P = 0 := by
    intro hconst
    have hneg_const : (-X) =ᵐ[P] fun _ ↦ P[-X] := by
      filter_upwards [hconst] with ω hω
      simp [hω, integral_neg]
    have hsub : HasSubPoissonMGF X 0 P :=
      ⟨hasUpperSubPoissonMGF_zero_of_ae_eq_integral hX hconst,
        (hasLowerSubPoissonMGF_iff X 0 P).mpr
          (hasUpperSubPoissonMGF_zero_of_ae_eq_integral hX.neg hneg_const)⟩
    have hle : optSubPoissonVarProxy X P ≤ (0 : ℝ≥0∞) :=
      (optSubPoissonVarProxy_le_coe_iff hX 0).mpr hsub
    exact le_zero_iff.mp hle
  have h23 : optSubPoissonVarProxy X P = 0 → optUpperSubPoissonVarProxy X P = 0 := by
    intro h
    have hle := optUpperSubPoissonVarProxy_le_optSubPoissonVarProxy X P
    rw [h] at hle
    exact le_zero_iff.mp hle
  have h24 : optSubPoissonVarProxy X P = 0 → optLowerSubPoissonVarProxy X P = 0 := by
    intro h
    have hle := optLowerSubPoissonVarProxy_le_optSubPoissonVarProxy X P
    rw [h] at hle
    exact le_zero_iff.mp hle
  have h31 : optUpperSubPoissonVarProxy X P = 0 → X =ᵐ[P] fun _ ↦ P[X] := by
    intro h
    have hevar := evariance_le_optUpperSubPoissonVarProxy hX
    rw [h] at hevar
    exact (ProbabilityTheory.evariance_eq_zero_iff hX.aemeasurable).mp (le_zero_iff.mp hevar)
  have h41 : optLowerSubPoissonVarProxy X P = 0 → X =ᵐ[P] fun _ ↦ P[X] := by
    intro h
    have hevar := evariance_le_optLowerSubPoissonVarProxy hX
    rw [h] at hevar
    exact (ProbabilityTheory.evariance_eq_zero_iff hX.aemeasurable).mp (le_zero_iff.mp hevar)
  intro p hp q hq
  rcases List.mem_cons.mp hp with rfl | hp
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact Iff.rfl
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h12, fun h ↦ h31 (h23 h)⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨fun h ↦ h23 (h12 h), h31⟩
    rcases List.mem_singleton.mp hq with rfl
    exact ⟨fun h ↦ h24 (h12 h), h41⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨fun h ↦ h31 (h23 h), h12⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Iff.rfl
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h23, fun h ↦ h12 (h31 h)⟩
    rcases List.mem_singleton.mp hq with rfl
    exact ⟨h24, fun h ↦ h12 (h41 h)⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h31, fun h ↦ h23 (h12 h)⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨fun h ↦ h12 (h31 h), h23⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Iff.rfl
    rcases List.mem_singleton.mp hq with rfl
    exact ⟨fun h ↦ h24 (h12 (h31 h)), fun h ↦ h23 (h12 (h41 h))⟩
  rcases List.mem_singleton.mp hp with rfl
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨h41, fun h ↦ h24 (h12 h)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨fun h ↦ h12 (h41 h), h24⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨fun h ↦ h23 (h12 (h41 h)), fun h ↦ h24 (h12 (h31 h))⟩
  rcases List.mem_singleton.mp hq with rfl
  exact Iff.rfl

/-- `σ_{\mathrm{SP}}^2(X) = 0` if and only if `X = E[X]` almost surely. -/
theorem optSubPoissonVarProxy_eq_zero_iff {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Integrable X P) :
    optSubPoissonVarProxy X P = 0 ↔ X =ᵐ[P] fun _ ↦ P[X] :=
  (isConst_ae_tfae_subPoissonVarProxy hX).out 2 1

/-- `σ_{\mathrm{SP}+}^2(X) = 0` if and only if `X = E[X]` almost surely. -/
theorem optUpperSubPoissonVarProxy_eq_zero_iff {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    optUpperSubPoissonVarProxy X P = 0 ↔ X =ᵐ[P] fun _ ↦ P[X] :=
  (isConst_ae_tfae_subPoissonVarProxy hX).out 3 1

/-- `σ_{\mathrm{SP}-}^2(X) = 0` if and only if `X = E[X]` almost surely. -/
theorem optLowerSubPoissonVarProxy_eq_zero_iff {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    optLowerSubPoissonVarProxy X P = 0 ↔ X =ᵐ[P] fun _ ↦ P[X] :=
  (isConst_ae_tfae_subPoissonVarProxy hX).out 4 1

/-- Any constant random variable has zero optimal upper sub-Poisson variance proxy. -/
@[simp]
theorem optUpperSubPoissonVarProxy_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    optUpperSubPoissonVarProxy (fun _ : Ω ↦ c) P = 0 := by
  refine (optUpperSubPoissonVarProxy_eq_zero_iff (integrable_const c)).mpr ?_
  filter_upwards with _
  simp

/-- Any constant random variable has zero optimal lower sub-Poisson variance proxy. -/
@[simp]
theorem optLowerSubPoissonVarProxy_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    optLowerSubPoissonVarProxy (fun _ : Ω ↦ c) P = 0 := by
  refine (optLowerSubPoissonVarProxy_eq_zero_iff (integrable_const c)).mpr ?_
  filter_upwards with _
  simp

/-- Any constant random variable has zero optimal two-sided sub-Poisson variance proxy. -/
@[simp]
theorem optSubPoissonVarProxy_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    optSubPoissonVarProxy (fun _ : Ω ↦ c) P = 0 := by
  refine (optSubPoissonVarProxy_eq_zero_iff (integrable_const c)).mpr ?_
  filter_upwards with _
  simp

/-- `X` has upper sub-Poisson MGF with variance proxy `0` if and only if `X = E[X]` a.s. -/
theorem hasUpperSubPoissonMGF_zero_iff {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] :
    HasUpperSubPoissonMGF X 0 P ↔ X =ᵐ[P] fun _ ↦ P[X] := by
  constructor
  · intro h
    have hle := (optUpperSubPoissonVarProxy_le_coe_iff h.integrable 0).mpr h
    exact (optUpperSubPoissonVarProxy_eq_zero_iff h.integrable).mp (le_zero_iff.mp hle)
  · intro hconst
    have hX : Integrable X P := (integrable_const (P[X])).congr hconst.symm
    exact hasUpperSubPoissonMGF_zero_of_ae_eq_integral hX hconst

/-- `X` has lower sub-Poisson MGF with variance proxy `0` if and only if `X = E[X]` a.s. -/
theorem hasLowerSubPoissonMGF_zero_iff {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] :
    HasLowerSubPoissonMGF X 0 P ↔ X =ᵐ[P] fun _ ↦ P[X] := by
  rw [hasLowerSubPoissonMGF_iff, hasUpperSubPoissonMGF_zero_iff]
  constructor
  · intro h
    filter_upwards [h] with ω hω
    simp only [Pi.neg_apply, integral_neg] at hω
    linarith
  · intro h
    filter_upwards [h] with ω hω
    simp only [Pi.neg_apply, integral_neg, hω]

/-- `X` has sub-Poisson MGF with variance proxy `0` if and only if `X = E[X]` a.s. -/
theorem hasSubPoissonMGF_zero_iff {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] :
    HasSubPoissonMGF X 0 P ↔ X =ᵐ[P] fun _ ↦ P[X] := by
  rw [hasSubPoissonMGF_iff, hasUpperSubPoissonMGF_zero_iff, hasLowerSubPoissonMGF_zero_iff,
    and_self]

end ZeroVarianceProxy

end Papers.arxiv_2508_12103
