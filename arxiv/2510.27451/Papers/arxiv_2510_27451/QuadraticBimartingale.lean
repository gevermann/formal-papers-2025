module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27451.ConvexDominance
public import Papers.arxiv_2510_27451.ZolotarevProjection

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Quadratic Bi-Martingale Optimal Transport and Optimal Plan Characterization

This module formalizes Section 5.1 (`\eqref{eq:C_gammaq}`, `cor:RK_duality`,
`\eqref{eq:mix_term}`), the forward-projection bi-martingale formula from Section 1.3, and
Section 5.2 (`\eqref{eq:optGammaQ}`, `prop:ovGammaQ_char`, `\eqref{eq:Z2_ovzeta}`,
`\eqref{eq:Cmunu_ovzeta}`, support-uniqueness of `\ov\zeta`) for Karol Bołbotowski,
*"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_27451.quadNormSqCost`, `Papers.arxiv_2510_27451.symQuadCost`,
  `Papers.arxiv_2510_27451.leftHalfQuadCost`, `Papers.arxiv_2510_27451.rightHalfQuadCost`:
  canonical quadratic costs for `(M²OT)`.
* `Papers.arxiv_2510_27451.m2otPairCost_leftHalfQuadCost_eq`,
  `Papers.arxiv_2510_27451.m2otPairCost_rightHalfQuadCost_eq`,
  `Papers.arxiv_2510_27451.m2otPairCost_symQuadCost_eq`: cross-term reduction identities
  (`\eqref{eq:mix_term}`).
* `Papers.arxiv_2510_27451.minDomQuadCost_eq_m2otInf_quadNormSqCost`,
  `Papers.arxiv_2510_27451.zolotarev2Dist_eq_iInf_m2otPairCost_symQuadCost`,
  `sInf_zolotarev2Dist_convexOrder_left_eq_iInf_m2otPairCost_rightHalfQuadCost`:
  equations `\eqref{eq:C_gammaq}`, Corollary `\ref{cor:RK_duality}`, and the quadratic
  Zolotarev-projection representation.
* `Papers.arxiv_2510_27451.optBimartingalePairs`: optimal quadratic bi-martingale pair set
  `\ov{\Gamma Q}(\mu, \nu)` (`\eqref{eq:optGammaQ}`).
* `Papers.arxiv_2510_27451.optBimartingalePairs_eq_image_ovGamma`,
  `Papers.arxiv_2510_27451.nonempty_ovGamma`,
  `Papers.arxiv_2510_27451.ovGamma_eq_of_isMaxOn`,
  `Papers.arxiv_2510_27451.zolotarev2Dist_eq_integral_ovZeta`,
  `Papers.arxiv_2510_27451.minDomQuadCost_eq_integral_ovZeta`,
  `Papers.arxiv_2510_27451.ovZeta_eqOn_iUnion_support_ovGamma`: Proposition
  `\ref{prop:ovGammaQ_char}`, `\eqref{eq:Z2_ovzeta}`, `\eqref{eq:Cmunu_ovzeta}`, and
  support uniqueness of `\ov\zeta`.

## Source correspondence

* Section `\label{sec:intro}` (quadratic `Z_2` and forward projection formulas).
* Sections `\label{ssec:RK}` (`\eqref{eq:C_gammaq}`, `cor:RK_duality`, `\eqref{eq:mix_term}`)
  and Section 5.2 (`\eqref{eq:optGammaQ}`, `prop:ovGammaQ_char`, `\eqref{eq:Z2_ovzeta}`,
  `\eqref{eq:Cmunu_ovzeta}`).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

/-! ### Quadratic costs and basic `EReal` regularity properties -/

section QuadCostDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratic norm-squared cost `c(x, y, z) = ‖z‖²` in `EReal`. -/
@[expose] noncomputable def quadNormSqCost (q : E × E × E) : EReal :=
  ((‖q.2.2‖ ^ 2 : ℝ) : EReal)

/-- Half norm-squared cost `c(x, y, z) = ‖z‖² / 2` in `EReal`. -/
@[expose] noncomputable def halfQuadNormSqCost (q : E × E × E) : EReal :=
  ((‖q.2.2‖ ^ 2 / 2 : ℝ) : EReal)

/-- Symmetric quadratic transport cost `c(x, y, z) = (‖z - x‖² + ‖z - y‖²) / 2` in `EReal`. -/
@[expose] noncomputable def symQuadCost (q : E × E × E) : EReal :=
  (((‖q.2.2 - q.1‖ ^ 2 + ‖q.2.2 - q.2.1‖ ^ 2) / 2 : ℝ) : EReal)

/-- Left half-quadratic transport cost `c(x, y, z) = ‖z - x‖² / 2` in `EReal`. -/
@[expose] noncomputable def leftHalfQuadCost (q : E × E × E) : EReal :=
  ((‖q.2.2 - q.1‖ ^ 2 / 2 : ℝ) : EReal)

/-- Right half-quadratic transport cost `c(x, y, z) = ‖z - y‖² / 2` in `EReal`. -/
@[expose] noncomputable def rightHalfQuadCost (q : E × E × E) : EReal :=
  ((‖q.2.2 - q.2.1‖ ^ 2 / 2 : ℝ) : EReal)

/-- Definitional unfolding of `quadNormSqCost`. -/
@[simp, grind =] lemma quadNormSqCost_apply (q : E × E × E) :
    quadNormSqCost q = ((‖q.2.2‖ ^ 2 : ℝ) : EReal) := rfl

/-- Definitional unfolding of `halfQuadNormSqCost`. -/
@[simp, grind =] lemma halfQuadNormSqCost_apply (q : E × E × E) :
    halfQuadNormSqCost q = ((‖q.2.2‖ ^ 2 / 2 : ℝ) : EReal) := rfl

/-- Definitional unfolding of `symQuadCost`. -/
@[simp, grind =] lemma symQuadCost_apply (q : E × E × E) :
    symQuadCost q = (((‖q.2.2 - q.1‖ ^ 2 + ‖q.2.2 - q.2.1‖ ^ 2) / 2 : ℝ) : EReal) := rfl

/-- Definitional unfolding of `leftHalfQuadCost`. -/
@[simp, grind =] lemma leftHalfQuadCost_apply (q : E × E × E) :
    leftHalfQuadCost q = ((‖q.2.2 - q.1‖ ^ 2 / 2 : ℝ) : EReal) := rfl

/-- Definitional unfolding of `rightHalfQuadCost`. -/
@[simp, grind =] lemma rightHalfQuadCost_apply (q : E × E × E) :
    rightHalfQuadCost q = ((‖q.2.2 - q.2.1‖ ^ 2 / 2 : ℝ) : EReal) := rfl

end QuadCostDefs

section QuadCostProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma lsc_quadNormSqEReal :
    LowerSemicontinuous (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_norm.pow 2)).lowerSemicontinuous

omit [InnerProductSpace ℝ E] in
private lemma superlinear_quadNormSqEReal :
    IsSuperlinear (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) := by
  rw [isSuperlinear_def]
  intro M
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz ↦ ?_⟩
  have hM : M ≤ ‖z‖ := (le_max_left M 1).trans hz
  exact EReal.coe_le_coe_iff.mpr (by nlinarith [norm_nonneg z])

private lemma strictConvexOn_normSq : StrictConvexOn ℝ Set.univ (fun z : E ↦ ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right,
      ← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
    ring
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  change ‖a • x + b • y‖ ^ 2 < a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2
  linarith

private lemma strictConvexEReal_quadNormSqEReal :
    StrictConvexEReal (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) :=
  StrictConvexOn.strictConvexEReal strictConvexOn_normSq

end QuadCostProps

/-! ### Algebraic cross-term reduction `\eqref{eq:mix_term}` -/

section MixTermIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma erealIntegral_coe_eq_top_of_not_integrable {α : Type*} [MeasurableSpace α]
    {η : Measure α} {r : α → ℝ} (hr_meas : Measurable r) (hr_nn : ∀ a, 0 ≤ r a)
    (hr_nint : ¬ Integrable r η) :
    erealIntegral η (fun a ↦ (r a : EReal)) = ⊤ := by
  have hnn : ∀ a, 0 ≤ (r a : EReal) := fun a ↦ EReal.coe_nonneg.mpr (hr_nn a)
  rw [erealIntegral_eq_lintegral_of_nonneg hnn, EReal.coe_ennreal_eq_top_iff]
  by_contra hlt
  apply hr_nint
  refine ⟨hr_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (lt_top_iff_ne_top.mpr hlt).trans_eq' (lintegral_congr fun a ↦ ?_)
  rw [EReal.real_coe_toENNReal, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hr_nn a)]

private lemma memLp_vecRnDeriv_iff_integrable_sq {γ : Measure (E × E)}
    {q : VectorMeasure (E × E) E} :
    MemLp (vecRnDeriv q γ) 2 γ ↔ Integrable (fun z : E × E ↦ ‖vecRnDeriv q γ z‖ ^ 2) γ :=
  memLp_two_iff_integrable_sq_norm (measurable_vecRnDeriv q γ).aestronglyMeasurable

private lemma integrable_sub_fst_sq_iff {γ : Measure (E × E)} {μ ν : Measure E}
    (hcoup : TauCeti.IsCoupling γ μ ν) (hμ2 : MemLp (id : E → E) 2 μ)
    (q : VectorMeasure (E × E) E) :
    Integrable (fun z : E × E ↦ ‖vecRnDeriv q γ z - z.1‖ ^ 2) γ ↔
      MemLp (vecRnDeriv q γ) 2 γ := by
  have h1 : MemLp (Prod.fst : E × E → E) 2 γ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rw [← Measure.fst, hcoup.fst_eq]; exact hμ2)
  have h1sq : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2) γ := h1.integrable_norm_pow two_ne_zero
  let ζ := vecRnDeriv q γ
  have hζ_meas : Measurable ζ := measurable_vecRnDeriv q γ
  rw [memLp_vecRnDeriv_iff_integrable_sq]
  constructor
  · intro hsub
    refine ((hsub.const_mul 2).add (h1sq.const_mul 2)).mono'
      (hζ_meas.norm.pow_const 2).aestronglyMeasurable (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri : ‖ζ z‖ ≤ ‖ζ z - z.1‖ + ‖z.1‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ζ z - z.1) z.1
    have hsq : ‖ζ z‖ ^ 2 ≤ (‖ζ z - z.1‖ + ‖z.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖ζ z - z.1‖ - ‖z.1‖)]
  · intro hζsq
    refine ((hζsq.const_mul 2).add (h1sq.const_mul 2)).mono'
      ((hζ_meas.sub measurable_fst).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri : ‖ζ z - z.1‖ ≤ ‖ζ z‖ + ‖z.1‖ := norm_sub_le (ζ z) z.1
    have hsq : ‖ζ z - z.1‖ ^ 2 ≤ (‖ζ z‖ + ‖z.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖ζ z‖ - ‖z.1‖)]

private lemma integrable_sub_snd_sq_iff {γ : Measure (E × E)} {μ ν : Measure E}
    (hcoup : TauCeti.IsCoupling γ μ ν) (hν2 : MemLp (id : E → E) 2 ν)
    (q : VectorMeasure (E × E) E) :
    Integrable (fun z : E × E ↦ ‖vecRnDeriv q γ z - z.2‖ ^ 2) γ ↔
      MemLp (vecRnDeriv q γ) 2 γ := by
  have h2 : MemLp (Prod.snd : E × E → E) 2 γ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rw [← Measure.snd, hcoup.snd_eq]; exact hν2)
  have h2sq : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2) γ := h2.integrable_norm_pow two_ne_zero
  let ζ := vecRnDeriv q γ
  have hζ_meas : Measurable ζ := measurable_vecRnDeriv q γ
  rw [memLp_vecRnDeriv_iff_integrable_sq]
  constructor
  · intro hsub
    refine ((hsub.const_mul 2).add (h2sq.const_mul 2)).mono'
      (hζ_meas.norm.pow_const 2).aestronglyMeasurable (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri : ‖ζ z‖ ≤ ‖ζ z - z.2‖ + ‖z.2‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ζ z - z.2) z.2
    have hsq : ‖ζ z‖ ^ 2 ≤ (‖ζ z - z.2‖ + ‖z.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖ζ z - z.2‖ - ‖z.2‖)]
  · intro hζsq
    refine ((hζsq.const_mul 2).add (h2sq.const_mul 2)).mono'
      ((hζ_meas.sub measurable_snd).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri : ‖ζ z - z.2‖ ≤ ‖ζ z‖ + ‖z.2‖ := norm_sub_le (ζ z) z.2
    have hsq : ‖ζ z - z.2‖ ^ 2 ≤ (‖ζ z‖ + ‖z.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖ζ z‖ - ‖z.2‖)]

/-- **Quadratic cross-term identity** in `ℝ` for any finite-$L^2$ bi-martingale
pair `(γ, q) ∈ ΓQ(μ, ν)`. -/
theorem integral_sub_sq_div_two_eq_of_mem_bimartingalePairs {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν)
    (hζ2 : MemLp (vecRnDeriv p.2 p.1) 2 p.1) :
    (∫ z : E × E, ‖vecRnDeriv p.2 p.1 z - z.1‖ ^ 2 / 2 ∂p.1 =
      (∫ z : E × E, ‖vecRnDeriv p.2 p.1 z‖ ^ 2 / 2 ∂p.1) - probMoment μ 2 / 2) ∧
    (∫ z : E × E, ‖vecRnDeriv p.2 p.1 z - z.2‖ ^ 2 / 2 ∂p.1 =
      (∫ z : E × E, ‖vecRnDeriv p.2 p.1 z‖ ^ 2 / 2 ∂p.1) - probMoment ν 2 / 2) ∧
    (∫ z : E × E,
        (‖vecRnDeriv p.2 p.1 z - z.1‖ ^ 2 + ‖vecRnDeriv p.2 p.1 z - z.2‖ ^ 2) / 2 ∂p.1 =
      (∫ z : E × E, ‖vecRnDeriv p.2 p.1 z‖ ^ 2 ∂p.1) -
        (probMoment μ 2 + probMoment ν 2) / 2) := by
  have hμ : HasFiniteFirstMoment μ :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩
  have hν : HasFiniteFirstMoment ν :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν2.integrable one_le_two⟩
  have hp_mem := mem_bimartingalePairs_iff.mp hp
  have hcoup : TauCeti.IsCoupling p.1 μ ν := hp_mem.1
  have := hcoup.isFiniteMeasure
  let ζ := vecRnDeriv p.2 p.1
  have h1_lp : MemLp (Prod.fst : E × E → E) 2 p.1 :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rw [← Measure.fst, hcoup.fst_eq]; exact hμ2)
  have h2_lp : MemLp (Prod.snd : E × E → E) 2 p.1 :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rw [← Measure.snd, hcoup.snd_eq]; exact hν2)
  have hζ_sq : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) p.1 :=
    hζ2.integrable_norm_pow two_ne_zero
  have h1_sq : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2) p.1 :=
    h1_lp.integrable_norm_pow two_ne_zero
  have h2_sq : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2) p.1 :=
    h2_lp.integrable_norm_pow two_ne_zero
  have h_in1 : Integrable (fun z : E × E ↦ ⟪z.1, ζ z⟫) p.1 := by
    refine (h1_sq.add hζ_sq).mono'
      (continuous_fst.aestronglyMeasurable.inner
        (measurable_vecRnDeriv p.2 p.1).aestronglyMeasurable)
      (ae_of_all p.1 fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    nlinarith [abs_real_inner_le_norm z.1 (ζ z), sq_nonneg (‖z.1‖ - ‖ζ z‖)]
  have h_in2 : Integrable (fun z : E × E ↦ ⟪z.2, ζ z⟫) p.1 := by
    refine (h2_sq.add hζ_sq).mono'
      (continuous_snd.aestronglyMeasurable.inner
        (measurable_vecRnDeriv p.2 p.1).aestronglyMeasurable)
      (ae_of_all p.1 fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    nlinarith [abs_real_inner_le_norm z.2 (ζ z), sq_nonneg (‖z.2‖ - ‖ζ z‖)]
  have htest := bimartingalePairs_linear_test hμ hν hμ2 hν2 hp hζ2 measurable_id
    ⟨1, fun x ↦ by simp [le_add_of_nonneg_left zero_le_one]⟩
  have hm1_eq : ∫ z : E × E, ‖z.1‖ ^ 2 ∂p.1 = probMoment μ 2 := by
    rw [probMoment_two_eq, ← hcoup.fst_eq, Measure.fst]
    exact (integral_map measurable_fst.aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable).symm
  have hm2_eq : ∫ z : E × E, ‖z.2‖ ^ 2 ∂p.1 = probMoment ν 2 := by
    rw [probMoment_two_eq, ← hcoup.snd_eq, Measure.snd]
    exact (integral_map measurable_snd.aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable).symm
  have hcross1 : ∫ z : E × E, ⟪z.1, ζ z⟫ ∂p.1 = probMoment μ 2 := by
    have h0 := htest.1
    dsimp only [id_eq] at h0
    have hrew : (fun z : E × E ↦ ⟪z.1, ζ z - z.1⟫) = fun z ↦ ⟪z.1, ζ z⟫ - ‖z.1‖ ^ 2 := by
      ext z; simp only [inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hrew, integral_sub h_in1 h1_sq, sub_eq_zero] at h0
    exact h0.trans hm1_eq
  have hcross2 : ∫ z : E × E, ⟪z.2, ζ z⟫ ∂p.1 = probMoment ν 2 := by
    have h0 := htest.2
    dsimp only [id_eq] at h0
    have hrew : (fun z : E × E ↦ ⟪z.2, ζ z - z.2⟫) = fun z ↦ ⟪z.2, ζ z⟫ - ‖z.2‖ ^ 2 := by
      ext z; simp only [inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hrew, integral_sub h_in2 h2_sq, sub_eq_zero] at h0
    exact h0.trans hm2_eq
  have hleft : ∫ z : E × E, ‖ζ z - z.1‖ ^ 2 / 2 ∂p.1 =
      (∫ z : E × E, ‖ζ z‖ ^ 2 / 2 ∂p.1) - probMoment μ 2 / 2 := by
    have hpt : (fun z : E × E ↦ ‖ζ z - z.1‖ ^ 2 / 2) =
        fun z ↦ ‖ζ z‖ ^ 2 / 2 - ⟪z.1, ζ z⟫ + ‖z.1‖ ^ 2 / 2 := by
      ext z
      rw [norm_sub_sq_real, real_inner_comm]
      ring
    have h_sub1 : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2 / 2 - ⟪z.1, ζ z⟫) p.1 :=
      (hζ_sq.div_const 2).sub h_in1
    rw [hpt, integral_add h_sub1 (h1_sq.div_const 2),
      integral_sub (hζ_sq.div_const 2) h_in1, hcross1, integral_div, integral_div, hm1_eq]
    ring
  have hright : ∫ z : E × E, ‖ζ z - z.2‖ ^ 2 / 2 ∂p.1 =
      (∫ z : E × E, ‖ζ z‖ ^ 2 / 2 ∂p.1) - probMoment ν 2 / 2 := by
    have hpt : (fun z : E × E ↦ ‖ζ z - z.2‖ ^ 2 / 2) =
        fun z ↦ ‖ζ z‖ ^ 2 / 2 - ⟪z.2, ζ z⟫ + ‖z.2‖ ^ 2 / 2 := by
      ext z
      rw [norm_sub_sq_real, real_inner_comm]
      ring
    have h_sub2 : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2 / 2 - ⟪z.2, ζ z⟫) p.1 :=
      (hζ_sq.div_const 2).sub h_in2
    rw [hpt, integral_add h_sub2 (h2_sq.div_const 2),
      integral_sub (hζ_sq.div_const 2) h_in2, hcross2, integral_div, integral_div, hm2_eq]
    ring
  refine ⟨hleft, hright, ?_⟩
  have hsub1 : Integrable (fun z : E × E ↦ ‖ζ z - z.1‖ ^ 2 / 2) p.1 :=
    ((integrable_sub_fst_sq_iff hcoup hμ2 p.2).mpr hζ2).div_const 2
  have hsub2 : Integrable (fun z : E × E ↦ ‖ζ z - z.2‖ ^ 2 / 2) p.1 :=
    ((integrable_sub_snd_sq_iff hcoup hν2 p.2).mpr hζ2).div_const 2
  have hsum : (fun z : E × E ↦ (‖ζ z - z.1‖ ^ 2 + ‖ζ z - z.2‖ ^ 2) / 2) =
      fun z ↦ ‖ζ z - z.1‖ ^ 2 / 2 + ‖ζ z - z.2‖ ^ 2 / 2 := by
    ext z; ring
  rw [hsum, integral_add hsub1 hsub2, hleft, hright, integral_div]
  ring

/-- `EReal` form of the quadratic cross-term identity for `leftHalfQuadCost` on all `(γ, q) ∈
ΓQ(μ, ν)` (valid in both finite and `+∞` cases). -/
theorem m2otPairCost_leftHalfQuadCost_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν) :
    m2otPairCost leftHalfQuadCost p =
      m2otPairCost halfQuadNormSqCost p - ((probMoment μ 2 / 2 : ℝ) : EReal) := by
  have hp_mem := mem_bimartingalePairs_iff.mp hp
  let ζ := vecRnDeriv p.2 p.1
  have hζ_meas : Measurable ζ := measurable_vecRnDeriv p.2 p.1
  by_cases hζ2 : MemLp ζ 2 p.1
  · have h1 : Integrable (fun z : E × E ↦ ‖ζ z - z.1‖ ^ 2 / 2) p.1 :=
      ((integrable_sub_fst_sq_iff hp_mem.1 hμ2 p.2).mpr hζ2).div_const 2
    have h2 : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2 / 2) p.1 :=
      (hζ2.integrable_norm_pow two_ne_zero).div_const 2
    rw [m2otPairCost_def, m2otPairCost_def]
    simp only [leftHalfQuadCost_apply, halfQuadNormSqCost_apply]
    rw [erealIntegral_coe_of_integrable h1, erealIntegral_coe_of_integrable h2,
      ← EReal.coe_sub, (integral_sub_sq_div_two_eq_of_mem_bimartingalePairs hμ2 hν2 hp hζ2).1]
  · have hn1 : ¬ Integrable (fun z : E × E ↦ ‖ζ z - z.1‖ ^ 2 / 2) p.1 := fun h ↦ by
      have h' : Integrable (fun z : E × E ↦ ‖ζ z - z.1‖ ^ 2) p.1 := by
        simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h.mul_const 2
      exact hζ2 ((integrable_sub_fst_sq_iff hp_mem.1 hμ2 p.2).mp h')
    have hn2 : ¬ Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2 / 2) p.1 := fun h ↦ by
      have h' : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) p.1 := by
        simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h.mul_const 2
      exact hζ2 (memLp_vecRnDeriv_iff_integrable_sq.mpr h')
    have ht1 : m2otPairCost leftHalfQuadCost p = ⊤ :=
      erealIntegral_coe_eq_top_of_not_integrable
        (((hζ_meas.sub measurable_fst).norm.pow_const 2).div_const 2)
        (fun _ ↦ by positivity) hn1
    have ht2 : m2otPairCost halfQuadNormSqCost p = ⊤ :=
      erealIntegral_coe_eq_top_of_not_integrable
        ((hζ_meas.norm.pow_const 2).div_const 2) (fun _ ↦ by positivity) hn2
    rw [ht1, ht2, EReal.top_sub_coe]

/-- `EReal` form of the quadratic cross-term identity for `rightHalfQuadCost` on all
`(γ, q) ∈ ΓQ(μ, ν)`. -/
theorem m2otPairCost_rightHalfQuadCost_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν) :
    m2otPairCost rightHalfQuadCost p =
      m2otPairCost halfQuadNormSqCost p - ((probMoment ν 2 / 2 : ℝ) : EReal) := by
  have hp_mem := mem_bimartingalePairs_iff.mp hp
  let ζ := vecRnDeriv p.2 p.1
  have hζ_meas : Measurable ζ := measurable_vecRnDeriv p.2 p.1
  by_cases hζ2 : MemLp ζ 2 p.1
  · have h1 : Integrable (fun z : E × E ↦ ‖ζ z - z.2‖ ^ 2 / 2) p.1 :=
      ((integrable_sub_snd_sq_iff hp_mem.1 hν2 p.2).mpr hζ2).div_const 2
    have h2 : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2 / 2) p.1 :=
      (hζ2.integrable_norm_pow two_ne_zero).div_const 2
    rw [m2otPairCost_def, m2otPairCost_def]
    simp only [rightHalfQuadCost_apply, halfQuadNormSqCost_apply]
    rw [erealIntegral_coe_of_integrable h1, erealIntegral_coe_of_integrable h2,
      ← EReal.coe_sub,
      (integral_sub_sq_div_two_eq_of_mem_bimartingalePairs hμ2 hν2 hp hζ2).2.1]
  · have hn1 : ¬ Integrable (fun z : E × E ↦ ‖ζ z - z.2‖ ^ 2 / 2) p.1 := fun h ↦ by
      have h' : Integrable (fun z : E × E ↦ ‖ζ z - z.2‖ ^ 2) p.1 := by
        simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h.mul_const 2
      exact hζ2 ((integrable_sub_snd_sq_iff hp_mem.1 hν2 p.2).mp h')
    have hn2 : ¬ Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2 / 2) p.1 := fun h ↦ by
      have h' : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) p.1 := by
        simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h.mul_const 2
      exact hζ2 (memLp_vecRnDeriv_iff_integrable_sq.mpr h')
    have ht1 : m2otPairCost rightHalfQuadCost p = ⊤ :=
      erealIntegral_coe_eq_top_of_not_integrable
        (((hζ_meas.sub measurable_snd).norm.pow_const 2).div_const 2)
        (fun _ ↦ by positivity) hn1
    have ht2 : m2otPairCost halfQuadNormSqCost p = ⊤ :=
      erealIntegral_coe_eq_top_of_not_integrable
        ((hζ_meas.norm.pow_const 2).div_const 2) (fun _ ↦ by positivity) hn2
    rw [ht1, ht2, EReal.top_sub_coe]

/-- Exact objective shift identity linking `symQuadCost` and `quadNormSqCost` on all
`(γ, q) ∈ ΓQ(μ, ν)`. -/
theorem m2otPairCost_symQuadCost_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν) :
    m2otPairCost symQuadCost p =
      m2otPairCost quadNormSqCost p -
        (((probMoment μ 2 + probMoment ν 2) / 2 : ℝ) : EReal) := by
  have hp_mem := mem_bimartingalePairs_iff.mp hp
  let ζ := vecRnDeriv p.2 p.1
  have hζ_meas : Measurable ζ := measurable_vecRnDeriv p.2 p.1
  by_cases hζ2 : MemLp ζ 2 p.1
  · have h1 : Integrable (fun z : E × E ↦ (‖ζ z - z.1‖ ^ 2 + ‖ζ z - z.2‖ ^ 2) / 2) p.1 :=
      (((integrable_sub_fst_sq_iff hp_mem.1 hμ2 p.2).mpr hζ2).add
        ((integrable_sub_snd_sq_iff hp_mem.1 hν2 p.2).mpr hζ2)).div_const 2
    have h2 : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) p.1 :=
      hζ2.integrable_norm_pow two_ne_zero
    rw [m2otPairCost_def, m2otPairCost_def]
    simp only [symQuadCost_apply, quadNormSqCost_apply]
    rw [erealIntegral_coe_of_integrable h1, erealIntegral_coe_of_integrable h2,
      ← EReal.coe_sub,
      (integral_sub_sq_div_two_eq_of_mem_bimartingalePairs hμ2 hν2 hp hζ2).2.2]
  · have hmeas_sym : Measurable (fun z : E × E ↦ (‖ζ z - z.1‖ ^ 2 + ‖ζ z - z.2‖ ^ 2) / 2) :=
      (((hζ_meas.sub measurable_fst).norm.pow_const 2).add
        ((hζ_meas.sub measurable_snd).norm.pow_const 2)).div_const 2
    have hn1 : ¬ Integrable (fun z : E × E ↦ (‖ζ z - z.1‖ ^ 2 + ‖ζ z - z.2‖ ^ 2) / 2) p.1 :=
      fun h ↦ by
        have hdom : Integrable (fun z : E × E ↦ ‖ζ z - z.1‖ ^ 2) p.1 := by
          refine (h.mul_const 2).mono'
            ((hζ_meas.sub measurable_fst).norm.pow_const 2).aestronglyMeasurable
            (ae_of_all p.1 fun z ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          linarith [sq_nonneg ‖ζ z - z.2‖]
        exact hζ2 ((integrable_sub_fst_sq_iff hp_mem.1 hμ2 p.2).mp hdom)
    have hn2 : ¬ Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) p.1 := fun h ↦
      hζ2 (memLp_vecRnDeriv_iff_integrable_sq.mpr h)
    have ht1 : m2otPairCost symQuadCost p = ⊤ :=
      erealIntegral_coe_eq_top_of_not_integrable hmeas_sym (fun _ ↦ by positivity) hn1
    have ht2 : m2otPairCost quadNormSqCost p = ⊤ :=
      erealIntegral_coe_eq_top_of_not_integrable (hζ_meas.norm.pow_const 2)
        (fun _ ↦ by positivity) hn2
    rw [ht1, ht2, EReal.top_sub_coe]

/-- Exact factor-`1/2` relation between `m2otPairCost halfQuadNormSqCost` and
`m2otPairCost quadNormSqCost`. -/
lemma m2otPairCost_halfQuadNormSqCost_eq (p : Measure (E × E) × VectorMeasure (E × E) E) :
    m2otPairCost halfQuadNormSqCost p =
      ((2⁻¹ : ℝ) : EReal) * m2otPairCost quadNormSqCost p := by
  let ζ := vecRnDeriv p.2 p.1
  have hζ_meas : Measurable ζ := measurable_vecRnDeriv p.2 p.1
  by_cases hζ2 : MemLp ζ 2 p.1
  · have h1 : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2 / 2) p.1 :=
      (hζ2.integrable_norm_pow two_ne_zero).div_const 2
    have h2 : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) p.1 := hζ2.integrable_norm_pow two_ne_zero
    rw [m2otPairCost_def, m2otPairCost_def]
    simp only [halfQuadNormSqCost_apply, quadNormSqCost_apply]
    rw [erealIntegral_coe_of_integrable h1, erealIntegral_coe_of_integrable h2,
      ← EReal.coe_mul, integral_div]
    congr 1
    ring
  · have hn1 : ¬ Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2 / 2) p.1 := fun h ↦ by
      have h' : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) p.1 := by
        simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h.mul_const 2
      exact hζ2 (memLp_vecRnDeriv_iff_integrable_sq.mpr h')
    have hn2 : ¬ Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) p.1 := fun h ↦
      hζ2 (memLp_vecRnDeriv_iff_integrable_sq.mpr h)
    have ht1 : m2otPairCost halfQuadNormSqCost p = ⊤ :=
      erealIntegral_coe_eq_top_of_not_integrable
        ((hζ_meas.norm.pow_const 2).div_const 2) (fun _ ↦ by positivity) hn1
    have ht2 : m2otPairCost quadNormSqCost p = ⊤ :=
      erealIntegral_coe_eq_top_of_not_integrable
        (hζ_meas.norm.pow_const 2) (fun _ ↦ by positivity) hn2
    rw [ht1, ht2, EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]

end MixTermIdentities

/-! ### Equations `\eqref{eq:C_gammaq}`, `\ref{cor:RK_duality}`, and forward projection -/

section RKDualityBimartingale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Agreement between `minDomQuadCost μ ν` and `convexDominanceInf` for `f(z) = ‖z‖²`. -/
theorem minDomQuadCost_eq_convexDominanceInf {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ((minDomQuadCost μ ν : ℝ) : EReal) =
      convexDominanceInf (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) μ ν := by
  let f : E → EReal := fun z ↦ ((‖z‖ ^ 2 : ℝ) : EReal)
  obtain ⟨ρ₀, hρ₀_lp, hμρ₀, hνρ₀, hρ₀_min, hρ₀_eq⟩ :=
    exists_isMinOn_minDomQuadCost hμ2 hν2 hmean
  have hdom₀ : isCommonConvexDominant μ ν ρ₀ := ⟨hμρ₀, hνρ₀⟩
  have hρ₀_int : Integrable (fun z : E ↦ ‖z‖ ^ 2) ρ₀ := by
    simpa only [id_eq] using hρ₀_lp.integrable_norm_pow two_ne_zero
  have hf_ρ₀ : erealIntegral ρ₀ f = ((minDomQuadCost μ ν : ℝ) : EReal) := by
    rw [erealIntegral_coe_of_integrable hρ₀_int, ← probMoment_two_eq, hρ₀_eq]
  refine le_antisymm ?_ ?_
  · rw [convexDominanceInf_def]
    refine le_iInf fun ρ ↦ le_iInf fun hρ ↦ ?_
    have : IsProbabilityMeasure ρ := hρ.1.hasFiniteFirstMoment_right.isProbabilityMeasure
    by_cases hρ_lp : MemLp (id : E → E) 2 ρ
    · have hρ_int : Integrable (fun z : E ↦ ‖z‖ ^ 2) ρ := by
        simpa only [id_eq] using hρ_lp.integrable_norm_pow two_ne_zero
      rw [erealIntegral_coe_of_integrable hρ_int, ← probMoment_two_eq,
        EReal.coe_le_coe_iff, hρ₀_eq]
      exact hρ₀_min ⟨hρ_lp, hρ.1, hρ.2⟩
    · have hn : ¬ Integrable (fun z : E ↦ ‖z‖ ^ 2) ρ := fun h ↦
        hρ_lp ((memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr h)
      have htop : erealIntegral ρ f = ⊤ :=
        erealIntegral_coe_eq_top_of_not_integrable (continuous_norm.pow 2).measurable
          (fun _ ↦ sq_nonneg _) hn
      rw [htop]
      exact le_top
  · exact hf_ρ₀ ▸ convexDominanceInf_le_erealIntegral hdom₀

/-- **Quadratic `(M²OT)` representation of $\mathcal{C}(\mu, \nu)$**:
$\mathcal{C}(\mu, \nu)$ equals the infimum of
$\iint \|\mathrm{d}q/\mathrm{d}\gamma\|^2\,\mathrm{d}\gamma$ over $\Gamma Q(\mu, \nu)$. -/
theorem minDomQuadCost_eq_m2otInf_quadNormSqCost {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ((minDomQuadCost μ ν : ℝ) : EReal) = m2otInf Set.univ Set.univ quadNormSqCost μ ν ∧
    ((minDomQuadCost μ ν : ℝ) : EReal) =
      ⨅ (p : Measure (E × E) × VectorMeasure (E × E) E) (_ : p ∈ bimartingalePairs μ ν),
        m2otPairCost quadNormSqCost p := by
  have hμ : HasFiniteFirstMoment μ :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩
  have hν : HasFiniteFirstMoment ν :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν2.integrable one_le_two⟩
  have hadm : IsAdmissibleCostOn Set.univ Set.univ (quadNormSqCost (E := E)) :=
    isAdmissibleCostOn_snd_snd_of_convex_lsc_superlinear
      ((strictConvexEReal_def (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : EReal))).mp
        strictConvexEReal_quadNormSqEReal).1
      lsc_quadNormSqEReal (fun _ ↦ EReal.coe_ne_bot _) superlinear_quadNormSqEReal
  have heq₁ : ((minDomQuadCost μ ν : ℝ) : EReal) =
      m2otInf Set.univ Set.univ quadNormSqCost μ ν := by
    rw [minDomQuadCost_eq_convexDominanceInf hμ2 hν2 hmean]
    exact convexDominanceInf_eq_m2otInf hμ hν
      ((strictConvexEReal_def (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : EReal))).mp
        strictConvexEReal_quadNormSqEReal).1
      lsc_quadNormSqEReal (fun _ ↦ EReal.coe_ne_bot _) superlinear_quadNormSqEReal
  have heq₂ : m2otInf Set.univ Set.univ quadNormSqCost μ ν =
      ⨅ (p : Measure (E × E) × VectorMeasure (E × E) E) (_ : p ∈ bimartingalePairs μ ν),
        m2otPairCost quadNormSqCost p :=
    m2otInf_eq_iInf_bimartingalePairs isClosed_univ isClosed_univ (by simp) (by simp)
      quadNormSqCost
  exact ⟨heq₁, heq₁.trans heq₂⟩

/-- Existence of a bi-martingale pair attaining `minDomQuadCost μ ν`. -/
theorem exists_mem_bimartingalePairs_m2otPairCost_quadNormSq_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ∃ p ∈ bimartingalePairs μ ν,
      m2otPairCost quadNormSqCost p = ((minDomQuadCost μ ν : ℝ) : EReal) ∧
      IsMinOn (m2otPairCost quadNormSqCost) (bimartingalePairs μ ν) p := by
  have hμ : HasFiniteFirstMoment μ :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩
  have hν : HasFiniteFirstMoment ν :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν2.integrable one_le_two⟩
  have hadm : IsAdmissibleCostOn Set.univ Set.univ (quadNormSqCost (E := E)) :=
    isAdmissibleCostOn_snd_snd_of_convex_lsc_superlinear
      ((strictConvexEReal_def (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : EReal))).mp
        strictConvexEReal_quadNormSqEReal).1
      lsc_quadNormSqEReal (fun _ ↦ EReal.coe_ne_bot _) superlinear_quadNormSqEReal
  have heq := (minDomQuadCost_eq_m2otInf_quadNormSqCost hμ2 hν2 hmean).1
  have hfin : m2otInf Set.univ Set.univ quadNormSqCost μ ν < ⊤ := by
    rw [← heq]
    exact EReal.coe_lt_top _
  obtain ⟨p, hp_mem, hp_eq, hp_min⟩ :=
    exists_isMinOn_bimartingalePairs isClosed_univ isClosed_univ hμ hν (by simp) (by simp)
      hadm hfin
  exact ⟨p, hp_mem, hp_eq.trans heq.symm, hp_min⟩

/-- **Symmetric quadratic `(M²OT)` representation of $Z_2(\mu, \nu)$** (infimum identity):
`zolotarev2Dist μ ν` equals the infimum of `m2otPairCost symQuadCost` over
`bimartingalePairs μ ν`. -/
theorem zolotarev2Dist_eq_iInf_m2otPairCost_symQuadCost {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ((zolotarev2Dist μ ν : ℝ) : EReal) =
      ⨅ (p : Measure (E × E) × VectorMeasure (E × E) E) (_ : p ∈ bimartingalePairs μ ν),
        m2otPairCost symQuadCost p := by
  let c : ℝ := (probMoment μ 2 + probMoment ν 2) / 2
  have hC := (minDomQuadCost_eq_m2otInf_quadNormSqCost hμ2 hν2 hmean).2
  have hZ : zolotarev2Dist μ ν = minDomQuadCost μ ν - c :=
    zolotarev2Dist_eq_minDomQuadCost_sub hμ2 hν2 hmean
  obtain ⟨p₀, hp₀_mem, hp₀_eq, _⟩ :=
    exists_mem_bimartingalePairs_m2otPairCost_quadNormSq_eq hμ2 hν2 hmean
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    rw [m2otPairCost_symQuadCost_eq hμ2 hν2 hp, hZ, EReal.coe_sub]
    have hle : ((minDomQuadCost μ ν : ℝ) : EReal) ≤ m2otPairCost quadNormSqCost p := by
      rw [hC]
      exact iInf₂_le p hp
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add hle le_rfl
  · have hle : (⨅ (p : Measure (E × E) × VectorMeasure (E × E) E)
          (_ : p ∈ bimartingalePairs μ ν), m2otPairCost symQuadCost p) ≤
        m2otPairCost symQuadCost p₀ := iInf₂_le p₀ hp₀_mem
    refine hle.trans_eq ?_
    rw [m2otPairCost_symQuadCost_eq hμ2 hν2 hp₀_mem, hp₀_eq, ← EReal.coe_sub, ← hZ]

/-- **Symmetric quadratic `(M²OT)` representation of $Z_2(\mu, \nu)$** (attained minimum form):
$Z_2(\mu, \nu)$ is attained at a minimizer in `bimartingalePairs μ ν`. -/
theorem exists_mem_bimartingalePairs_m2otPairCost_symQuad_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ∃ p ∈ bimartingalePairs μ ν,
      m2otPairCost symQuadCost p = ((zolotarev2Dist μ ν : ℝ) : EReal) ∧
      IsMinOn (m2otPairCost symQuadCost) (bimartingalePairs μ ν) p := by
  obtain ⟨p₀, hp₀_mem, hp₀_eq, hp₀_min⟩ :=
    exists_mem_bimartingalePairs_m2otPairCost_quadNormSq_eq hμ2 hν2 hmean
  have hval : m2otPairCost symQuadCost p₀ = ((zolotarev2Dist μ ν : ℝ) : EReal) := by
    rw [m2otPairCost_symQuadCost_eq hμ2 hν2 hp₀_mem, hp₀_eq, ← EReal.coe_sub,
      ← zolotarev2Dist_eq_minDomQuadCost_sub hμ2 hν2 hmean]
  refine ⟨p₀, hp₀_mem, hval, fun q hq ↦ ?_⟩
  change m2otPairCost symQuadCost p₀ ≤ m2otPairCost symQuadCost q
  rw [m2otPairCost_symQuadCost_eq hμ2 hν2 hp₀_mem, m2otPairCost_symQuadCost_eq hμ2 hν2 hq,
    sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add (hp₀_min hq) le_rfl

/-- **Forward Zolotarev-projection `(M²OT)` formula**:
the infimum of `zolotarev2Dist ν ρ` over convex dominants `ρ` of `μ` equals the infimum of
`m2otPairCost rightHalfQuadCost` over `bimartingalePairs μ ν`. -/
theorem sInf_zolotarev2Dist_convexOrder_left_eq_iInf_m2otPairCost_rightHalfQuadCost
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ((sInf ((fun ρ : Measure E ↦ zolotarev2Dist ν ρ) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ}) : ℝ) : EReal) =
      ⨅ (p : Measure (E × E) × VectorMeasure (E × E) E) (_ : p ∈ bimartingalePairs μ ν),
        m2otPairCost rightHalfQuadCost p := by
  obtain ⟨ρ₀, hρ₀⟩ := nonempty_minQuadCommonDominants hμ2 hν2 hmean
  have hmin := (sInf_zolotarev2Dist_convexOrder_left_eq hμ2 hν2 hmean hρ₀).1
  have hmom := probMoment_two_eq_minDomQuadCost_of_mem hρ₀
  rw [hmom] at hmin
  obtain ⟨p₀, hp₀_mem, hp₀_eq, _⟩ :=
    exists_mem_bimartingalePairs_m2otPairCost_quadNormSq_eq hμ2 hν2 hmean
  have hC := (minDomQuadCost_eq_m2otInf_quadNormSqCost hμ2 hν2 hmean).2
  have hval_p₀ : m2otPairCost rightHalfQuadCost p₀ =
      (((minDomQuadCost μ ν - probMoment ν 2) / 2 : ℝ) : EReal) := by
    rw [m2otPairCost_rightHalfQuadCost_eq hμ2 hν2 hp₀_mem, m2otPairCost_halfQuadNormSqCost_eq,
      hp₀_eq, ← EReal.coe_mul, ← EReal.coe_sub]
    congr 1; ring
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    rw [hmin, m2otPairCost_rightHalfQuadCost_eq hμ2 hν2 hp, m2otPairCost_halfQuadNormSqCost_eq]
    have hC_le : ((minDomQuadCost μ ν : ℝ) : EReal) ≤ m2otPairCost quadNormSqCost p := by
      rw [hC]; exact iInf₂_le p hp
    have hhalf_le : ((minDomQuadCost μ ν / 2 : ℝ) : EReal) ≤
        ((2⁻¹ : ℝ) : EReal) * m2otPairCost quadNormSqCost p := by
      have heq : ((minDomQuadCost μ ν / 2 : ℝ) : EReal) =
          ((2⁻¹ : ℝ) : EReal) * ((minDomQuadCost μ ν : ℝ) : EReal) := by
        rw [← EReal.coe_mul]; congr 1; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hC_le (EReal.coe_nonneg.mpr (by positivity))
    have hsub_le : ((minDomQuadCost μ ν / 2 : ℝ) : EReal) -
          ((probMoment ν 2 / 2 : ℝ) : EReal) ≤
        ((2⁻¹ : ℝ) : EReal) * m2otPairCost quadNormSqCost p -
          ((probMoment ν 2 / 2 : ℝ) : EReal) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add hhalf_le le_rfl
    refine hsub_le.trans_eq' ?_
    rw [← EReal.coe_sub]
    congr 1; ring
  · exact (iInf₂_le p₀ hp₀_mem).trans_eq (hval_p₀.trans (congrArg _ hmin.symm))

end RKDualityBimartingale

/-! ### Optimal quadratic bi-martingale plans `\ov{\Gamma Q}(\mu, \nu)` (`prop:ovGammaQ_char`)
-/

section OptimalBimartingalePairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Optimal quadratic bi-martingale pairs `\ov{\Gamma Q}(\mu, \nu)`:
minimizers of `m2otPairCost quadNormSqCost` over `bimartingalePairs μ ν`. -/
@[expose] noncomputable def optBimartingalePairs (μ ν : Measure E) :
    Set (Measure (E × E) × VectorMeasure (E × E) E) :=
  {p ∈ bimartingalePairs μ ν |
    IsMinOn (m2otPairCost quadNormSqCost) (bimartingalePairs μ ν) p}

omit [BorelSpace E] in
/-- Definitional unfolding of `optBimartingalePairs`. -/
lemma optBimartingalePairs_def (μ ν : Measure E) :
    optBimartingalePairs μ ν =
      {p ∈ bimartingalePairs μ ν |
        IsMinOn (m2otPairCost quadNormSqCost) (bimartingalePairs μ ν) p} :=
  rfl

omit [BorelSpace E] in
/-- Membership characterization for `optBimartingalePairs`. -/
@[simp, grind =] lemma mem_optBimartingalePairs_iff {μ ν : Measure E}
    {p : Measure (E × E) × VectorMeasure (E × E) E} :
    p ∈ optBimartingalePairs μ ν ↔
      p ∈ bimartingalePairs μ ν ∧
        IsMinOn (m2otPairCost quadNormSqCost) (bimartingalePairs μ ν) p :=
  Iff.rfl

/-- Nonemptiness of `optBimartingalePairs μ ν` for equal-mean `μ, ν ∈ \mathcal{P}_2(E)`. -/
theorem nonempty_optBimartingalePairs {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    (optBimartingalePairs μ ν).Nonempty := by
  obtain ⟨p, hp_mem, _, hp_min⟩ :=
    exists_mem_bimartingalePairs_m2otPairCost_quadNormSq_eq hμ2 hν2 hmean
  exact ⟨p, hp_mem, hp_min⟩

/-- Characterization of `optBimartingalePairs μ ν` by attaining `minDomQuadCost μ ν`. -/
theorem mem_optBimartingalePairs_iff_m2otPairCost_quadNormSqCost_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} :
    p ∈ optBimartingalePairs μ ν ↔
      p ∈ bimartingalePairs μ ν ∧
        m2otPairCost quadNormSqCost p = ((minDomQuadCost μ ν : ℝ) : EReal) := by
  have hC := (minDomQuadCost_eq_m2otInf_quadNormSqCost hμ2 hν2 hmean).2
  obtain ⟨p₀, hp₀_mem, hp₀_eq, _⟩ :=
    exists_mem_bimartingalePairs_m2otPairCost_quadNormSq_eq hμ2 hν2 hmean
  rw [mem_optBimartingalePairs_iff]
  refine and_congr_right fun hp ↦ ⟨fun hmin ↦ ?_, fun heq q hq ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · have hle0 : m2otPairCost quadNormSqCost p ≤ m2otPairCost quadNormSqCost p₀ :=
        hmin hp₀_mem
      rw [hp₀_eq] at hle0
      exact hle0
    · rw [hC]
      exact iInf₂_le p hp
  · change m2otPairCost quadNormSqCost p ≤ m2otPairCost quadNormSqCost q
    rw [heq, hC]
    exact iInf₂_le q hq

/-- **Equality of quadratic `(M²OT)` minimizer sets**:
`optBimartingalePairs μ ν` coincides with the minimizer sets for `symQuadCost` and
`rightHalfQuadCost`. -/
theorem mem_optBimartingalePairs_iff_isMinOn_symQuadCost {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} :
    p ∈ optBimartingalePairs μ ν ↔
      p ∈ bimartingalePairs μ ν ∧
        IsMinOn (m2otPairCost symQuadCost) (bimartingalePairs μ ν) p := by
  rw [mem_optBimartingalePairs_iff]
  refine and_congr_right fun hp ↦ ⟨fun hmin q hq ↦ ?_, fun hmin q hq ↦ ?_⟩
  · change m2otPairCost symQuadCost p ≤ m2otPairCost symQuadCost q
    rw [m2otPairCost_symQuadCost_eq hμ2 hν2 hp, m2otPairCost_symQuadCost_eq hμ2 hν2 hq,
      sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add (hmin hq) le_rfl
  · change m2otPairCost quadNormSqCost p ≤ m2otPairCost quadNormSqCost q
    have hle : m2otPairCost symQuadCost p ≤ m2otPairCost symQuadCost q := hmin hq
    rw [m2otPairCost_symQuadCost_eq hμ2 hν2 hp, m2otPairCost_symQuadCost_eq hμ2 hν2 hq,
      sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg] at hle
    exact (EReal.add_le_add_iff_coe_right _).mp hle

/-- **Characterization of `rightHalfQuadCost` minimizers**:
minimizers of `m2otPairCost rightHalfQuadCost` over `ΓQ(μ, ν)` are identical to
`optBimartingalePairs μ ν`. -/
theorem mem_optBimartingalePairs_iff_isMinOn_rightHalfQuadCost {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} :
    p ∈ optBimartingalePairs μ ν ↔
      p ∈ bimartingalePairs μ ν ∧
        IsMinOn (m2otPairCost rightHalfQuadCost) (bimartingalePairs μ ν) p := by
  rw [mem_optBimartingalePairs_iff]
  refine and_congr_right fun hp ↦ ⟨fun hmin q hq ↦ ?_, fun hmin q hq ↦ ?_⟩
  · change m2otPairCost rightHalfQuadCost p ≤ m2otPairCost rightHalfQuadCost q
    rw [m2otPairCost_rightHalfQuadCost_eq hμ2 hν2 hp,
      m2otPairCost_rightHalfQuadCost_eq hμ2 hν2 hq, m2otPairCost_halfQuadNormSqCost_eq p,
      m2otPairCost_halfQuadNormSqCost_eq q, sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hmin hq) (EReal.coe_nonneg.mpr (by positivity))) le_rfl
  · change m2otPairCost quadNormSqCost p ≤ m2otPairCost quadNormSqCost q
    have hle : m2otPairCost rightHalfQuadCost p ≤ m2otPairCost rightHalfQuadCost q := hmin hq
    rw [m2otPairCost_rightHalfQuadCost_eq hμ2 hν2 hp,
      m2otPairCost_rightHalfQuadCost_eq hμ2 hν2 hq, m2otPairCost_halfQuadNormSqCost_eq p,
      m2otPairCost_halfQuadNormSqCost_eq q, sub_eq_add_neg, sub_eq_add_neg,
      ← EReal.coe_neg] at hle
    have hle' := (EReal.add_le_add_iff_coe_right _).mp hle
    have h2 : ((2 : ℝ) : EReal) * (((2⁻¹ : ℝ) : EReal) * m2otPairCost quadNormSqCost p) ≤
        ((2 : ℝ) : EReal) * (((2⁻¹ : ℝ) : EReal) * m2otPairCost quadNormSqCost q) :=
      mul_le_mul_of_nonneg_left hle' (EReal.coe_nonneg.mpr zero_le_two)
    rwa [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ two_ne_zero,
      EReal.coe_one, one_mul, one_mul] at h2

/-- Every pair in `optBimartingalePairs μ ν` has `vecRnDeriv p.2 p.1 ∈ L²(p.1)` and attains
both `minDomQuadCost μ ν` and `zolotarev2Dist μ ν` as real Lebesgue integrals. -/
theorem memLp_and_integrals_of_mem_optBimartingalePairs {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ optBimartingalePairs μ ν) :
    MemLp (vecRnDeriv p.2 p.1) 2 p.1 ∧
      (∫ z : E × E, ‖vecRnDeriv p.2 p.1 z‖ ^ 2 ∂p.1 = minDomQuadCost μ ν) ∧
      (∫ z : E × E, (‖vecRnDeriv p.2 p.1 z - z.1‖ ^ 2 +
        ‖vecRnDeriv p.2 p.1 z - z.2‖ ^ 2) / 2 ∂p.1 = zolotarev2Dist μ ν) := by
  have hp_mem : p ∈ bimartingalePairs μ ν := (mem_optBimartingalePairs_iff.mp hp).1
  have hval :=
    (mem_optBimartingalePairs_iff_m2otPairCost_quadNormSqCost_eq hμ2 hν2 hmean).mp hp
  let ζ := vecRnDeriv p.2 p.1
  have hζ_meas : Measurable ζ := measurable_vecRnDeriv p.2 p.1
  have hζ2 : MemLp ζ 2 p.1 := by
    by_contra hnot
    have hn : ¬ Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) p.1 := fun h ↦
      hnot (memLp_vecRnDeriv_iff_integrable_sq.mpr h)
    have htop : m2otPairCost quadNormSqCost p = ⊤ :=
      erealIntegral_coe_eq_top_of_not_integrable (hζ_meas.norm.pow_const 2)
        (fun _ ↦ sq_nonneg _) hn
    rw [htop] at hval
    exact EReal.coe_ne_top _ hval.2.symm
  have hint_norm : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) p.1 :=
    hζ2.integrable_norm_pow two_ne_zero
  have hC_int : ∫ z : E × E, ‖ζ z‖ ^ 2 ∂p.1 = minDomQuadCost μ ν := by
    have he := hval.2
    rw [m2otPairCost_def] at he
    simp only [quadNormSqCost_apply] at he
    rw [erealIntegral_coe_of_integrable hint_norm, EReal.coe_eq_coe_iff] at he
    exact he
  have hZ_int : ∫ z : E × E, (‖ζ z - z.1‖ ^ 2 + ‖ζ z - z.2‖ ^ 2) / 2 ∂p.1 =
      zolotarev2Dist μ ν := by
    rw [(integral_sub_sq_div_two_eq_of_mem_bimartingalePairs hμ2 hν2 hp_mem hζ2).2.2, hC_int,
      ← zolotarev2Dist_eq_minDomQuadCost_sub hμ2 hν2 hmean]
  exact ⟨hζ2, hC_int, hZ_int⟩

/-! ### Proposition `\ref{prop:ovGammaQ_char}`: characterization via `\ov\zeta` -/

/-- For any `HasOneLipGrad u` and any coupling `γ ∈ Γ(μ, ν)` of $L^2$ probability measures,
`z ↦ ovZeta u z.1 z.2` belongs to $L^2(\gamma)$. -/
lemma memLp_two_ovZeta {u : E → ℝ} (hu : HasOneLipGrad u) {γ : Measure (E × E)}
    {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hcoup : TauCeti.IsCoupling γ μ ν)
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν) :
    MemLp (fun z : E × E ↦ ovZeta u z.1 z.2) 2 γ := by
  have := hcoup.isProbabilityMeasure
  have h1 : MemLp (Prod.fst : E × E → E) 2 γ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rw [← Measure.fst, hcoup.fst_eq]; exact hμ2)
  have h2 : MemLp (Prod.snd : E × E → E) 2 γ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rw [← Measure.snd, hcoup.snd_eq]; exact hν2)
  have hbound : MemLp (fun z : E × E ↦ ‖ovZeta u 0 0‖ + ‖z.1‖ + ‖z.2‖) 2 γ :=
    ((memLp_const ‖ovZeta u 0 0‖).add h1.norm).add h2.norm
  refine hbound.mono (continuous_ovZeta hu).aestronglyMeasurable (ae_of_all γ fun z ↦ ?_)
  calc ‖ovZeta u z.1 z.2‖
      ≤ ‖ovZeta u z.1 z.2 - ovZeta u 0 0‖ + ‖ovZeta u 0 0‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (ovZeta u z.1 z.2 - ovZeta u 0 0) (ovZeta u 0 0)
    _ ≤ (‖z.1 - 0‖ + ‖z.2 - 0‖) + ‖ovZeta u 0 0‖ :=
        add_le_add (norm_ovZeta_sub_le hu z.1 z.2 0 0) le_rfl
    _ ≤ ‖‖ovZeta u 0 0‖ + ‖z.1‖ + ‖z.2‖‖ := by
        simp only [sub_zero]
        rw [Real.norm_of_nonneg (by positivity)]
        linarith

omit [MeasurableSpace E] [BorelSpace E] in
private lemma threePoint_left_gap_nonneg {u : E → ℝ} (hu : HasOneLipGrad u) (x y : E) :
    0 ≤ (⟪-gradient u x - gradient u y, y - x⟫ / 2 + ‖x - y‖ ^ 2 / 4 -
        ‖gradient u x - gradient u y‖ ^ 2 / 4) - (u x - u y) := by
  have hd : Differentiable ℝ u := (hasOneLipGrad_iff.mp hu).1.differentiable one_ne_zero
  have h3 := (hasOneLipGrad_iff_threePoint_left hd).mp hu x y (ovZeta u x y)
  have hsq := threePoint_sub_taylor_left_eq u x y (ovZeta u x y)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hsq
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma withDensityᵥ_congr_ae {α : Type*} [MeasurableSpace α] {γ : Measure α}
    {f g : α → E} (hf : Integrable f γ) (hg : Integrable g γ) (h : f =ᵐ[γ] g) :
    γ.withDensityᵥ f = γ.withDensityᵥ g := by
  ext s hs
  rw [withDensityᵥ_apply hf hs, withDensityᵥ_apply hg hs]
  exact setIntegral_congr_ae hs (h.mono fun _ hx _ ↦ hx)

/-- **Rigidity of optimal quadratic coupling maps (`⊂` inclusion)**: for any optimal `HasOneLipGrad`
potential `u` and any `p = (γ, q) ∈ optBimartingalePairs μ ν`, `dq/dγ = ovZeta u` `γ`-a.e.,
so `γ ∈ ovGamma u μ ν` and `q = γ.withDensityᵥ (ovZeta u)`. -/
theorem ae_eq_ovZeta_of_mem_optBimartingalePairs {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ optBimartingalePairs μ ν) :
    vecRnDeriv p.2 p.1 =ᵐ[p.1] (fun z : E × E ↦ ovZeta u z.1 z.2) ∧
      p.1 ∈ ovGamma u μ ν ∧
      p.2 = p.1.withDensityᵥ (fun z : E × E ↦ ovZeta u z.1 z.2) := by
  have hμ : HasFiniteFirstMoment μ :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩
  have hν : HasFiniteFirstMoment ν :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν2.integrable one_le_two⟩
  have hp_pair : p ∈ bimartingalePairs μ ν := hp.1
  have hp_mem := mem_bimartingalePairs_iff.mp hp_pair
  have hcoup : TauCeti.IsCoupling p.1 μ ν := hp_mem.1
  have := hcoup.isFiniteMeasure
  obtain ⟨hζ2, _, hZ_int⟩ :=
    memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hν2 hmean hp
  let ζ : E × E → E := vecRnDeriv p.2 p.1
  let ζ₀ : E × E → E := fun z ↦ ovZeta u z.1 z.2
  have hζ₀_lp : MemLp ζ₀ 2 p.1 := memLp_two_ovZeta hu hcoup hμ2 hν2
  have hgrad_meas : Measurable (gradient u) :=
    (hasOneLipGrad_iff.mp hu).2.continuous.measurable
  have hgrad_bd : ∃ C : ℝ, ∀ x : E, ‖gradient u x‖ ≤ C * (1 + ‖x‖) := by
    refine ⟨‖gradient u 0‖ + 1, fun x ↦ ?_⟩
    have hlip : ‖gradient u x - gradient u 0‖ ≤ ‖x‖ := by
      simpa only [sub_zero] using hu.norm_gradient_sub_le x 0
    have hg : ‖gradient u x‖ ≤ ‖gradient u 0‖ + ‖x‖ := by
      calc ‖gradient u x‖ ≤ ‖gradient u x - gradient u 0‖ + ‖gradient u 0‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le (gradient u x - gradient u 0) (gradient u 0)
        _ ≤ ‖x‖ + ‖gradient u 0‖ := add_le_add hlip le_rfl
        _ = ‖gradient u 0‖ + ‖x‖ := add_comm _ _
    nlinarith [norm_nonneg (gradient u 0), norm_nonneg x]
  have hlin_test := bimartingalePairs_linear_test hμ hν hμ2 hν2 hp_pair hζ2 hgrad_meas hgrad_bd
  have hu_cont : Continuous u := (hasOneLipGrad_iff.mp hu).1.continuous
  have hu1_int : Integrable (fun z : E × E ↦ u z.1) p.1 :=
    (integrable_map_measure hu_cont.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (by rw [← Measure.fst, hcoup.fst_eq]; exact hu.integrable hμ2)
  have hu2_int : Integrable (fun z : E × E ↦ u z.2) p.1 :=
    (integrable_map_measure hu_cont.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (by rw [← Measure.snd, hcoup.snd_eq]; exact hu.integrable hν2)
  have h1_lp : MemLp (Prod.fst : E × E → E) 2 p.1 :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rw [← Measure.fst, hcoup.fst_eq]; exact hμ2)
  have h2_lp : MemLp (Prod.snd : E × E → E) 2 p.1 :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rw [← Measure.snd, hcoup.snd_eq]; exact hν2)
  have hg1_lp : MemLp (fun z : E × E ↦ gradient u z.1) 2 p.1 := by
    have hbd : MemLp (fun z : E × E ↦ (‖gradient u 0‖ + 1) * (1 + ‖z.1‖)) 2 p.1 :=
      ((memLp_const (1 : ℝ)).add h1_lp.norm).const_mul _
    refine hbd.mono (hgrad_meas.comp measurable_fst).aestronglyMeasurable
      (ae_of_all p.1 fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hlip : ‖gradient u z.1‖ ≤ ‖gradient u 0‖ + ‖z.1‖ := by
      have := hu.norm_gradient_sub_le z.1 0
      calc ‖gradient u z.1‖ ≤ ‖gradient u z.1 - gradient u 0‖ + ‖gradient u 0‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le (gradient u z.1 - gradient u 0) (gradient u 0)
        _ ≤ ‖z.1‖ + ‖gradient u 0‖ := by simpa only [sub_zero] using add_le_add this le_rfl
        _ = ‖gradient u 0‖ + ‖z.1‖ := add_comm _ _
    nlinarith [norm_nonneg (gradient u 0), norm_nonneg z.1]
  have hg2_lp : MemLp (fun z : E × E ↦ gradient u z.2) 2 p.1 := by
    have hbd : MemLp (fun z : E × E ↦ (‖gradient u 0‖ + 1) * (1 + ‖z.2‖)) 2 p.1 :=
      ((memLp_const (1 : ℝ)).add h2_lp.norm).const_mul _
    refine hbd.mono (hgrad_meas.comp measurable_snd).aestronglyMeasurable
      (ae_of_all p.1 fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hlip : ‖gradient u z.2‖ ≤ ‖gradient u 0‖ + ‖z.2‖ := by
      have := hu.norm_gradient_sub_le z.2 0
      calc ‖gradient u z.2‖ ≤ ‖gradient u z.2 - gradient u 0‖ + ‖gradient u 0‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le (gradient u z.2 - gradient u 0) (gradient u 0)
        _ ≤ ‖z.2‖ + ‖gradient u 0‖ := by simpa only [sub_zero] using add_le_add this le_rfl
        _ = ‖gradient u 0‖ + ‖z.2‖ := add_comm _ _
    nlinarith [norm_nonneg (gradient u 0), norm_nonneg z.2]
  have h_in1_int : Integrable (fun z : E × E ↦ ⟪gradient u z.1, ζ z - z.1⟫) p.1 := by
    have hsub1 := hζ2.sub h1_lp
    refine ((hg1_lp.integrable_norm_pow two_ne_zero).add
      (hsub1.integrable_norm_pow two_ne_zero)).mono'
      ((hgrad_meas.comp measurable_fst).aestronglyMeasurable.inner hsub1.aestronglyMeasurable)
      (ae_of_all p.1 fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply, Pi.sub_apply]
    nlinarith [abs_real_inner_le_norm (gradient u z.1) (ζ z - z.1),
      sq_nonneg (‖gradient u z.1‖ - ‖ζ z - z.1‖)]
  have h_in2_int : Integrable (fun z : E × E ↦ ⟪gradient u z.2, ζ z - z.2⟫) p.1 := by
    have hsub2 := hζ2.sub h2_lp
    refine ((hg2_lp.integrable_norm_pow two_ne_zero).add
      (hsub2.integrable_norm_pow two_ne_zero)).mono'
      ((hgrad_meas.comp measurable_snd).aestronglyMeasurable.inner hsub2.aestronglyMeasurable)
      (ae_of_all p.1 fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply, Pi.sub_apply]
    nlinarith [abs_real_inner_le_norm (gradient u z.2) (ζ z - z.2),
      sq_nonneg (‖gradient u z.2‖ - ‖ζ z - z.2‖)]
  have h_sym_int : Integrable (fun z : E × E ↦ (‖ζ z - z.1‖ ^ 2 + ‖ζ z - z.2‖ ^ 2) / 2) p.1 :=
    (((integrable_sub_fst_sq_iff hcoup hμ2 p.2).mpr hζ2).add
      ((integrable_sub_snd_sq_iff hcoup hν2 p.2).mpr hζ2)).div_const 2
  have h_diff_int : Integrable (fun z : E × E ↦ ‖ζ z - ζ₀ z‖ ^ 2) p.1 :=
    (hζ2.sub hζ₀_lp).integrable_norm_pow two_ne_zero
  have hpt : ∀ z : E × E,
      ‖ζ z - ζ₀ z‖ ^ 2 ≤
        ((‖ζ z - z.1‖ ^ 2 + ‖ζ z - z.2‖ ^ 2) / 2) -
          ((u z.1 + ⟪gradient u z.1, ζ z - z.1⟫) -
            (u z.2 + ⟪gradient u z.2, ζ z - z.2⟫)) := fun z ↦ by
    have hid := threePoint_sub_taylor_left_eq u z.1 z.2 (ζ z)
    have hgap := threePoint_left_gap_nonneg hu z.1 z.2
    change ‖ζ z - ζ₀ z‖ ^ 2 ≤ _
    dsimp only [ζ₀]
    linarith
  have hu_diff_eq : (∫ z : E × E, u z.1 ∂p.1) - (∫ z : E × E, u z.2 ∂p.1) =
      zolotarev2Dist μ ν := by
    have h1 : ∫ z : E × E, u z.1 ∂p.1 = ∫ x, u x ∂μ := by
      rw [← hcoup.fst_eq, Measure.fst]
      exact (integral_map measurable_fst.aemeasurable hu_cont.aestronglyMeasurable).symm
    have h2 : ∫ z : E × E, u z.2 ∂p.1 = ∫ y, u y ∂ν := by
      rw [← hcoup.snd_eq, Measure.snd]
      exact (integral_map measurable_snd.aemeasurable hu_cont.aestronglyMeasurable).symm
    rw [h1, h2, hu_opt]
  have ha1 : Integrable (fun z : E × E ↦ u z.1 + ⟪gradient u z.1, ζ z - z.1⟫) p.1 :=
    hu1_int.add h_in1_int
  have ha2 : Integrable (fun z : E × E ↦ u z.2 + ⟪gradient u z.2, ζ z - z.2⟫) p.1 :=
    hu2_int.add h_in2_int
  have hs : Integrable (fun z : E × E ↦
      (u z.1 + ⟪gradient u z.1, ζ z - z.1⟫) -
        (u z.2 + ⟪gradient u z.2, ζ z - z.2⟫)) p.1 := ha1.sub ha2
  have hrhs_int : Integrable (fun z : E × E ↦
      ((‖ζ z - z.1‖ ^ 2 + ‖ζ z - z.2‖ ^ 2) / 2) -
        ((u z.1 + ⟪gradient u z.1, ζ z - z.1⟫) -
          (u z.2 + ⟪gradient u z.2, ζ z - z.2⟫))) p.1 :=
    h_sym_int.sub hs
  have hint_le : ∫ z : E × E, ‖ζ z - ζ₀ z‖ ^ 2 ∂p.1 ≤ 0 := by
    have hmono := integral_mono h_diff_int hrhs_int hpt
    have hrhs_eq : ∫ z : E × E,
        (((‖ζ z - z.1‖ ^ 2 + ‖ζ z - z.2‖ ^ 2) / 2) -
          ((u z.1 + ⟪gradient u z.1, ζ z - z.1⟫) -
            (u z.2 + ⟪gradient u z.2, ζ z - z.2⟫))) ∂p.1 = 0 := by
      rw [integral_sub h_sym_int hs, integral_sub ha1 ha2,
        integral_add hu1_int h_in1_int, integral_add hu2_int h_in2_int,
        hlin_test.1, hlin_test.2, add_zero, add_zero, hZ_int, hu_diff_eq, sub_self]
    exact hmono.trans_eq hrhs_eq
  have hint_zero : ∫ z : E × E, ‖ζ z - ζ₀ z‖ ^ 2 ∂p.1 = 0 :=
    le_antisymm hint_le (integral_nonneg fun z ↦ sq_nonneg _)
  have hae_sq : (fun z : E × E ↦ ‖ζ z - ζ₀ z‖ ^ 2) =ᵐ[p.1] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg _) h_diff_int).mp hint_zero
  have hae : ζ =ᵐ[p.1] ζ₀ := hae_sq.mono fun z hz ↦ by
    rw [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hz
    exact hz
  have hq_wd : p.1.withDensityᵥ ζ = p.2 :=
    (absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq p.2 p.1).mp hp_mem.2.2
  have hq_eq : p.2 = p.1.withDensityᵥ ζ₀ :=
    hq_wd.symm.trans (withDensityᵥ_congr_ae (integrable_vecRnDeriv p.2 p.1)
      (hζ₀_lp.integrable one_le_two) hae)
  have hγ_mem : p.1 ∈ ovGamma u μ ν :=
    mem_ovGamma_iff.mpr ⟨hcoup, hq_eq ▸ hp_mem.2.1⟩
  exact ⟨hae, hγ_mem, hq_eq⟩

/-- **Marginal constancy of $\iint \|\overline{\zeta}\|^2\,\mathrm{d}\gamma$**: for any
`HasOneLipGrad u` and any `γ ∈ ovGamma u μ ν`, the $L^2(\gamma)$-norm squared of `ovZeta u`
depends only on `u, μ, ν`. -/
theorem integral_norm_sq_ovZeta_of_mem_ovGamma {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    {u : E → ℝ} (hu : HasOneLipGrad u) {γ : Measure (E × E)} (hγ : γ ∈ ovGamma u μ ν) :
    ∫ z : E × E, ‖ovZeta u z.1 z.2‖ ^ 2 ∂γ =
      ((∫ x, ⟪x + gradient u x, x⟫ ∂μ) + ∫ y, ⟪y - gradient u y, y⟫ ∂ν) / 2 := by
  have hμ : HasFiniteFirstMoment μ :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩
  have hν : HasFiniteFirstMoment ν :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν2.integrable one_le_two⟩
  have hγ' := mem_ovGamma_iff.mp hγ
  have hcoup : TauCeti.IsCoupling γ μ ν := hγ'.1
  have := hcoup.isFiniteMeasure
  let ζ₀ : E × E → E := fun z ↦ ovZeta u z.1 z.2
  let q : VectorMeasure (E × E) E := γ.withDensityᵥ ζ₀
  have hζ₀_lp : MemLp ζ₀ 2 γ := memLp_two_ovZeta hu hcoup hμ2 hν2
  have hζ₀_int : Integrable ζ₀ γ := hζ₀_lp.integrable one_le_two
  have hmem : (γ, q) ∈ bimartingalePairs μ ν :=
    mem_ovGamma_iff_mem_bimartingalePairs.mp hγ
  have hae_rn : vecRnDeriv q γ =ᵐ[γ] ζ₀ :=
    (ae_eq_vecRnDeriv_of_withDensityᵥ_eq hζ₀_int rfl).symm
  have hrn_lp : MemLp (vecRnDeriv q γ) 2 γ := hζ₀_lp.ae_eq hae_rn.symm
  have hgrad_meas : Measurable (gradient u) :=
    (hasOneLipGrad_iff.mp hu).2.continuous.measurable
  have hΦ1_meas : Measurable (fun x : E ↦ x + gradient u x) := measurable_id.add hgrad_meas
  have hΦ2_meas : Measurable (fun y : E ↦ y - gradient u y) := measurable_id.sub hgrad_meas
  have hΦ1_bd : ∃ C : ℝ, ∀ x : E, ‖x + gradient u x‖ ≤ C * (1 + ‖x‖) := by
    refine ⟨‖gradient u 0‖ + 2, fun x ↦ ?_⟩
    have hlip : ‖gradient u x - gradient u 0‖ ≤ ‖x‖ := by
      simpa only [sub_zero] using hu.norm_gradient_sub_le x 0
    have hg : ‖gradient u x‖ ≤ ‖gradient u 0‖ + ‖x‖ := by
      calc ‖gradient u x‖ ≤ ‖gradient u x - gradient u 0‖ + ‖gradient u 0‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le (gradient u x - gradient u 0) (gradient u 0)
        _ ≤ ‖x‖ + ‖gradient u 0‖ := add_le_add hlip le_rfl
        _ = ‖gradient u 0‖ + ‖x‖ := add_comm _ _
    have hadd : ‖x + gradient u x‖ ≤ ‖x‖ + ‖gradient u 0‖ + ‖x‖ :=
      (norm_add_le x (gradient u x)).trans (by linarith)
    nlinarith [norm_nonneg (gradient u 0), norm_nonneg x]
  have hΦ2_bd : ∃ C : ℝ, ∀ y : E, ‖y - gradient u y‖ ≤ C * (1 + ‖y‖) := by
    refine ⟨‖gradient u 0‖ + 2, fun y ↦ ?_⟩
    have hlip : ‖gradient u y - gradient u 0‖ ≤ ‖y‖ := by
      simpa only [sub_zero] using hu.norm_gradient_sub_le y 0
    have hg : ‖gradient u y‖ ≤ ‖gradient u 0‖ + ‖y‖ := by
      calc ‖gradient u y‖ ≤ ‖gradient u y - gradient u 0‖ + ‖gradient u 0‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le (gradient u y - gradient u 0) (gradient u 0)
        _ ≤ ‖y‖ + ‖gradient u 0‖ := add_le_add hlip le_rfl
        _ = ‖gradient u 0‖ + ‖y‖ := add_comm _ _
    have hsub : ‖y - gradient u y‖ ≤ ‖y‖ + ‖gradient u 0‖ + ‖y‖ :=
      (norm_sub_le y (gradient u y)).trans (by linarith)
    nlinarith [norm_nonneg (gradient u 0), norm_nonneg y]
  have ht1 := (bimartingalePairs_linear_test hμ hν hμ2 hν2 hmem hrn_lp hΦ1_meas hΦ1_bd).1
  have ht2 := (bimartingalePairs_linear_test hμ hν hμ2 hν2 hmem hrn_lp hΦ2_meas hΦ2_bd).2
  have h1_lp : MemLp (Prod.fst : E × E → E) 2 γ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rw [← Measure.fst, hcoup.fst_eq]; exact hμ2)
  have h2_lp : MemLp (Prod.snd : E × E → E) 2 γ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rw [← Measure.snd, hcoup.snd_eq]; exact hν2)
  have hΦ1_lp : MemLp (fun z : E × E ↦ z.1 + gradient u z.1) 2 γ := by
    have hbd : MemLp (fun z : E × E ↦ (‖gradient u 0‖ + 2) * (1 + ‖z.1‖)) 2 γ :=
      ((memLp_const (1 : ℝ)).add h1_lp.norm).const_mul _
    refine hbd.mono (hΦ1_meas.comp measurable_fst).aestronglyMeasurable
      (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hlip : ‖gradient u z.1 - gradient u 0‖ ≤ ‖z.1‖ := by
      simpa only [sub_zero] using hu.norm_gradient_sub_le z.1 0
    have hg : ‖gradient u z.1‖ ≤ ‖gradient u 0‖ + ‖z.1‖ := by
      calc ‖gradient u z.1‖ ≤ ‖gradient u z.1 - gradient u 0‖ + ‖gradient u 0‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le (gradient u z.1 - gradient u 0) (gradient u 0)
        _ ≤ ‖z.1‖ + ‖gradient u 0‖ := add_le_add hlip le_rfl
        _ = ‖gradient u 0‖ + ‖z.1‖ := add_comm _ _
    have hadd : ‖z.1 + gradient u z.1‖ ≤ ‖z.1‖ + ‖gradient u 0‖ + ‖z.1‖ :=
      (norm_add_le z.1 (gradient u z.1)).trans (by linarith)
    nlinarith [norm_nonneg (gradient u 0), norm_nonneg z.1]
  have hΦ2_lp : MemLp (fun z : E × E ↦ z.2 - gradient u z.2) 2 γ := by
    have hbd : MemLp (fun z : E × E ↦ (‖gradient u 0‖ + 2) * (1 + ‖z.2‖)) 2 γ :=
      ((memLp_const (1 : ℝ)).add h2_lp.norm).const_mul _
    refine hbd.mono (hΦ2_meas.comp measurable_snd).aestronglyMeasurable
      (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hlip : ‖gradient u z.2 - gradient u 0‖ ≤ ‖z.2‖ := by
      simpa only [sub_zero] using hu.norm_gradient_sub_le z.2 0
    have hg : ‖gradient u z.2‖ ≤ ‖gradient u 0‖ + ‖z.2‖ := by
      calc ‖gradient u z.2‖ ≤ ‖gradient u z.2 - gradient u 0‖ + ‖gradient u 0‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le (gradient u z.2 - gradient u 0) (gradient u 0)
        _ ≤ ‖z.2‖ + ‖gradient u 0‖ := add_le_add hlip le_rfl
        _ = ‖gradient u 0‖ + ‖z.2‖ := add_comm _ _
    have hsub : ‖z.2 - gradient u z.2‖ ≤ ‖z.2‖ + ‖gradient u 0‖ + ‖z.2‖ :=
      (norm_sub_le z.2 (gradient u z.2)).trans (by linarith)
    nlinarith [norm_nonneg (gradient u 0), norm_nonneg z.2]
  have hint_in1 : Integrable (fun z : E × E ↦ ⟪z.1 + gradient u z.1, ζ₀ z⟫) γ := by
    refine ((hΦ1_lp.integrable_norm_pow two_ne_zero).add
      (hζ₀_lp.integrable_norm_pow two_ne_zero)).mono'
      ((hΦ1_meas.comp measurable_fst).aestronglyMeasurable.inner hζ₀_lp.aestronglyMeasurable)
      (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    nlinarith [abs_real_inner_le_norm (z.1 + gradient u z.1) (ζ₀ z),
      sq_nonneg (‖z.1 + gradient u z.1‖ - ‖ζ₀ z‖)]
  have hint_in2 : Integrable (fun z : E × E ↦ ⟪z.2 - gradient u z.2, ζ₀ z⟫) γ := by
    refine ((hΦ2_lp.integrable_norm_pow two_ne_zero).add
      (hζ₀_lp.integrable_norm_pow two_ne_zero)).mono'
      ((hΦ2_meas.comp measurable_snd).aestronglyMeasurable.inner hζ₀_lp.aestronglyMeasurable)
      (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    nlinarith [abs_real_inner_le_norm (z.2 - gradient u z.2) (ζ₀ z),
      sq_nonneg (‖z.2 - gradient u z.2‖ - ‖ζ₀ z‖)]
  have hint_self1 : Integrable (fun z : E × E ↦ ⟪z.1 + gradient u z.1, z.1⟫) γ := by
    refine ((hΦ1_lp.integrable_norm_pow two_ne_zero).add
      (h1_lp.integrable_norm_pow two_ne_zero)).mono'
      ((hΦ1_meas.comp measurable_fst).aestronglyMeasurable.inner h1_lp.aestronglyMeasurable)
      (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    nlinarith [abs_real_inner_le_norm (z.1 + gradient u z.1) z.1,
      sq_nonneg (‖z.1 + gradient u z.1‖ - ‖z.1‖)]
  have hint_self2 : Integrable (fun z : E × E ↦ ⟪z.2 - gradient u z.2, z.2⟫) γ := by
    refine ((hΦ2_lp.integrable_norm_pow two_ne_zero).add
      (h2_lp.integrable_norm_pow two_ne_zero)).mono'
      ((hΦ2_meas.comp measurable_snd).aestronglyMeasurable.inner h2_lp.aestronglyMeasurable)
      (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    nlinarith [abs_real_inner_le_norm (z.2 - gradient u z.2) z.2,
      sq_nonneg (‖z.2 - gradient u z.2‖ - ‖z.2‖)]
  have hcross1 : ∫ z : E × E, ⟪z.1 + gradient u z.1, ζ₀ z⟫ ∂γ =
      ∫ x : E, ⟪x + gradient u x, x⟫ ∂μ := by
    have hcongr : (fun z : E × E ↦ ⟪z.1 + gradient u z.1, vecRnDeriv q γ z - z.1⟫) =ᵐ[γ]
        fun z ↦ ⟪z.1 + gradient u z.1, ζ₀ z⟫ - ⟪z.1 + gradient u z.1, z.1⟫ := by
      filter_upwards [hae_rn] with z hz
      rw [hz, inner_sub_right]
    rw [integral_congr_ae hcongr, integral_sub hint_in1 hint_self1, sub_eq_zero] at ht1
    have hmap : ∫ z : E × E, ⟪z.1 + gradient u z.1, z.1⟫ ∂γ =
        ∫ x : E, ⟪x + gradient u x, x⟫ ∂μ := by
      rw [← hcoup.fst_eq, Measure.fst]
      have h_ae : AEStronglyMeasurable (fun x : E ↦ ⟪x + gradient u x, x⟫)
          (γ.map Prod.fst) :=
        hΦ1_meas.aestronglyMeasurable.inner (𝕜 := ℝ) continuous_id.aestronglyMeasurable
      exact (integral_map measurable_fst.aemeasurable h_ae).symm
    exact ht1.trans hmap
  have hcross2 : ∫ z : E × E, ⟪z.2 - gradient u z.2, ζ₀ z⟫ ∂γ =
      ∫ y : E, ⟪y - gradient u y, y⟫ ∂ν := by
    have hcongr : (fun z : E × E ↦ ⟪z.2 - gradient u z.2, vecRnDeriv q γ z - z.2⟫) =ᵐ[γ]
        fun z ↦ ⟪z.2 - gradient u z.2, ζ₀ z⟫ - ⟪z.2 - gradient u z.2, z.2⟫ := by
      filter_upwards [hae_rn] with z hz
      rw [hz, inner_sub_right]
    rw [integral_congr_ae hcongr, integral_sub hint_in2 hint_self2, sub_eq_zero] at ht2
    have hmap : ∫ z : E × E, ⟪z.2 - gradient u z.2, z.2⟫ ∂γ =
        ∫ y : E, ⟪y - gradient u y, y⟫ ∂ν := by
      rw [← hcoup.snd_eq, Measure.snd]
      have h_ae : AEStronglyMeasurable (fun y : E ↦ ⟪y - gradient u y, y⟫)
          (γ.map Prod.snd) :=
        hΦ2_meas.aestronglyMeasurable.inner (𝕜 := ℝ) continuous_id.aestronglyMeasurable
      exact (integral_map measurable_snd.aemeasurable h_ae).symm
    exact ht2.trans hmap
  have hsplit : (fun z : E × E ↦ ‖ζ₀ z‖ ^ 2) =
      fun z ↦ (⟪z.1 + gradient u z.1, ζ₀ z⟫ + ⟪z.2 - gradient u z.2, ζ₀ z⟫) / 2 := by
    ext z
    have h2 : ζ₀ z = (2 : ℝ)⁻¹ • ((z.1 + gradient u z.1) + (z.2 - gradient u z.2)) := by
      simp only [ζ₀, ovZeta_apply]
      module
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [h2]
    rw [real_inner_smul_left, inner_add_left]
    ring
  rw [hsplit, integral_div, integral_add hint_in1 hint_in2, hcross1, hcross2]

/-- **Characterization of optimal quadratic bi-martingale pairs**: for equal-mean $\mu, \nu \in
\mathcal{P}_2(E)$ and any optimal `HasOneLipGrad` potential `u` attaining `zolotarev2Dist μ ν`,
$\ov{\Gamma Q}(\mu, \nu) = \{(\gamma, \ov{\zeta}\gamma) : \gamma \in \ov\Gamma(\mu, \nu)\}$. -/
theorem optBimartingalePairs_eq_image_ovGamma {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν) :
    optBimartingalePairs μ ν =
      {p : Measure (E × E) × VectorMeasure (E × E) E |
        ∃ γ ∈ ovGamma u μ ν, p = (γ, γ.withDensityᵥ fun z : E × E ↦ ovZeta u z.1 z.2)} := by
  ext p
  constructor
  · intro hp
    obtain ⟨_, hγ, hq⟩ := ae_eq_ovZeta_of_mem_optBimartingalePairs hμ2 hν2 hmean hu hu_opt hp
    exact ⟨p.1, hγ, Prod.ext rfl hq⟩
  · rintro ⟨γ, hγ, rfl⟩
    have hγ' := mem_ovGamma_iff.mp hγ
    have := hγ'.1.isFiniteMeasure
    have hmem : (γ, γ.withDensityᵥ fun z : E × E ↦ ovZeta u z.1 z.2) ∈ bimartingalePairs μ ν :=
      mem_ovGamma_iff_mem_bimartingalePairs.mp hγ
    have hζ₀_lp : MemLp (fun z : E × E ↦ ovZeta u z.1 z.2) 2 γ :=
      memLp_two_ovZeta hu hγ'.1 hμ2 hν2
    have hζ₀_int : Integrable (fun z : E × E ↦ ovZeta u z.1 z.2) γ :=
      hζ₀_lp.integrable one_le_two
    obtain ⟨p₀, hp₀⟩ := nonempty_optBimartingalePairs hμ2 hν2 hmean
    have hp₀_mem := mem_bimartingalePairs_iff.mp hp₀.1
    have := hp₀_mem.1.isFiniteMeasure
    obtain ⟨_, hp₀_ov, hp₀_q⟩ :=
      ae_eq_ovZeta_of_mem_optBimartingalePairs hμ2 hν2 hmean hu hu_opt hp₀
    have hp₀_cost : ∫ z : E × E, ‖vecRnDeriv p₀.2 p₀.1 z‖ ^ 2 ∂p₀.1 = minDomQuadCost μ ν :=
      (memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hν2 hmean hp₀).2.1
    have hp₀_ov_int : ∫ z : E × E, ‖ovZeta u z.1 z.2‖ ^ 2 ∂p₀.1 = minDomQuadCost μ ν := by
      have hae_rn : (fun z : E × E ↦ ovZeta u z.1 z.2) =ᵐ[p₀.1] vecRnDeriv p₀.2 p₀.1 :=
        ae_eq_vecRnDeriv_of_withDensityᵥ_eq
          ((memLp_two_ovZeta hu hp₀_mem.1 hμ2 hν2).integrable one_le_two) hp₀_q.symm
      calc ∫ z : E × E, ‖ovZeta u z.1 z.2‖ ^ 2 ∂p₀.1
          = ∫ z : E × E, ‖vecRnDeriv p₀.2 p₀.1 z‖ ^ 2 ∂p₀.1 :=
            integral_congr_ae (hae_rn.mono fun z hz ↦ by dsimp only at *; rw [hz])
        _ = minDomQuadCost μ ν := hp₀_cost
    have hconst := integral_norm_sq_ovZeta_of_mem_ovGamma hμ2 hν2 hu hγ
    have hconst₀ := integral_norm_sq_ovZeta_of_mem_ovGamma hμ2 hν2 hu hp₀_ov
    have hγ_int : ∫ z : E × E, ‖ovZeta u z.1 z.2‖ ^ 2 ∂γ = minDomQuadCost μ ν := by
      rw [hconst, ← hconst₀, hp₀_ov_int]
    have hcost_eq : m2otPairCost quadNormSqCost
          (γ, γ.withDensityᵥ fun z : E × E ↦ ovZeta u z.1 z.2) =
        ((minDomQuadCost μ ν : ℝ) : EReal) := by
      rw [m2otPairCost_withDensityᵥ _ hζ₀_int]
      simp only [quadNormSqCost_apply]
      rw [erealIntegral_coe_of_integrable (hζ₀_lp.integrable_norm_pow two_ne_zero), hγ_int]
    exact (mem_optBimartingalePairs_iff_m2otPairCost_quadNormSqCost_eq hμ2 hν2 hmean).mpr
      ⟨hmem, hcost_eq⟩

/-- **Nonemptiness of `ovGamma u μ ν`**: for any optimal
`HasOneLipGrad` potential `u`, `ovGamma u μ ν` is nonempty. -/
theorem nonempty_ovGamma {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν) :
    (ovGamma u μ ν).Nonempty := by
  obtain ⟨p, hp⟩ := nonempty_optBimartingalePairs hμ2 hν2 hmean
  exact ⟨p.1, (ae_eq_ovZeta_of_mem_optBimartingalePairs hμ2 hν2 hmean hu hu_opt hp).2.1⟩

/-- **Invariance of `ovGamma u μ ν` with respect to optimal Zolotarev potentials**:
any two optimal `HasOneLipGrad` potentials define the exact same set `\ov\Gamma(\mu, \nu)`. -/
theorem ovGamma_eq_of_isMaxOn {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u₁ u₂ : E → ℝ} (hu₁ : HasOneLipGrad u₁)
    (hu₁_opt : (∫ x, u₁ x ∂μ) - (∫ y, u₁ y ∂ν) = zolotarev2Dist μ ν)
    (hu₂ : HasOneLipGrad u₂)
    (hu₂_opt : (∫ x, u₂ x ∂μ) - (∫ y, u₂ y ∂ν) = zolotarev2Dist μ ν) :
    ovGamma u₁ μ ν = ovGamma u₂ μ ν := by
  have hsub : ∀ (v₁ v₂ : E → ℝ), HasOneLipGrad v₁ →
      ((∫ x, v₁ x ∂μ) - (∫ y, v₁ y ∂ν) = zolotarev2Dist μ ν) →
      HasOneLipGrad v₂ → ((∫ x, v₂ x ∂μ) - (∫ y, v₂ y ∂ν) = zolotarev2Dist μ ν) →
      ovGamma v₁ μ ν ⊆ ovGamma v₂ μ ν := fun v₁ v₂ hv₁ hv₁_opt hv₂ hv₂_opt γ hγ ↦ by
    have hp_opt : (γ, γ.withDensityᵥ fun z : E × E ↦ ovZeta v₁ z.1 z.2) ∈
        optBimartingalePairs μ ν := by
      rw [optBimartingalePairs_eq_image_ovGamma hμ2 hν2 hmean hv₁ hv₁_opt]
      exact ⟨γ, hγ, rfl⟩
    exact (ae_eq_ovZeta_of_mem_optBimartingalePairs hμ2 hν2 hmean hv₂ hv₂_opt hp_opt).2.1
  exact Set.Subset.antisymm (hsub u₁ u₂ hu₁ hu₁_opt hu₂ hu₂_opt)
    (hsub u₂ u₁ hu₂ hu₂_opt hu₁ hu₁_opt)

/-- **Evaluation of $\mathcal{C}(\mu, \nu)$ on `ovGamma u μ ν`**: for any optimal
`HasOneLipGrad` potential `u` and any `γ ∈ ovGamma u μ ν`, $\mathcal{C}(\mu, \nu) = \iint
\|\ov\zeta(x, y)\|^2\,\gamma(\mathrm{d}x\mathrm{d}y)$. -/
theorem minDomQuadCost_eq_integral_ovZeta {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν)
    {γ : Measure (E × E)} (hγ : γ ∈ ovGamma u μ ν) :
    minDomQuadCost μ ν = ∫ z : E × E, ‖ovZeta u z.1 z.2‖ ^ 2 ∂γ := by
  have hγ' := mem_ovGamma_iff.mp hγ
  have := hγ'.1.isFiniteMeasure
  have hp_opt : (γ, γ.withDensityᵥ fun z : E × E ↦ ovZeta u z.1 z.2) ∈
      optBimartingalePairs μ ν := by
    rw [optBimartingalePairs_eq_image_ovGamma hμ2 hν2 hmean hu hu_opt]
    exact ⟨γ, hγ, rfl⟩
  have hζ₀_lp : MemLp (fun z : E × E ↦ ovZeta u z.1 z.2) 2 γ :=
    memLp_two_ovZeta hu hγ'.1 hμ2 hν2
  have hae : vecRnDeriv (γ.withDensityᵥ fun z : E × E ↦ ovZeta u z.1 z.2) γ =ᵐ[γ]
      fun z : E × E ↦ ovZeta u z.1 z.2 :=
    (ae_eq_vecRnDeriv_of_withDensityᵥ_eq (hζ₀_lp.integrable one_le_two) rfl).symm
  have hC := (memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hν2 hmean hp_opt).2.1
  rw [← hC]
  exact integral_congr_ae (hae.symm.mono fun z hz ↦ by dsimp only at *; rw [hz])

/-- **Evaluation of $Z_2(\mu, \nu)$ on `ovGamma u μ ν`**: for any optimal `HasOneLipGrad`
potential `u` and any `γ ∈ ovGamma u μ ν`, $Z_2(\mu, \nu)$ equals the symmetric quadratic cost
of `ovZeta u` under `γ`. -/
theorem zolotarev2Dist_eq_integral_ovZeta {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν)
    {γ : Measure (E × E)} (hγ : γ ∈ ovGamma u μ ν) :
    zolotarev2Dist μ ν =
      ∫ z : E × E, (‖ovZeta u z.1 z.2 - z.1‖ ^ 2 + ‖ovZeta u z.1 z.2 - z.2‖ ^ 2) / 2 ∂γ := by
  have hγ' := mem_ovGamma_iff.mp hγ
  have := hγ'.1.isFiniteMeasure
  have hp_opt : (γ, γ.withDensityᵥ fun z : E × E ↦ ovZeta u z.1 z.2) ∈
      optBimartingalePairs μ ν := by
    rw [optBimartingalePairs_eq_image_ovGamma hμ2 hν2 hmean hu hu_opt]
    exact ⟨γ, hγ, rfl⟩
  have hζ₀_lp : MemLp (fun z : E × E ↦ ovZeta u z.1 z.2) 2 γ :=
    memLp_two_ovZeta hu hγ'.1 hμ2 hν2
  have hae : vecRnDeriv (γ.withDensityᵥ fun z : E × E ↦ ovZeta u z.1 z.2) γ =ᵐ[γ]
      fun z : E × E ↦ ovZeta u z.1 z.2 :=
    (ae_eq_vecRnDeriv_of_withDensityᵥ_eq (hζ₀_lp.integrable one_le_two) rfl).symm
  have hZ := (memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hν2 hmean hp_opt).2.2
  rw [← hZ]
  exact integral_congr_ae (hae.symm.mono fun z hz ↦ by dsimp only at *; rw [hz])

/-- **Support uniqueness of optimal coupling maps `ovZeta`**: for any two optimal
`HasOneLipGrad` potentials `u₁, u₂`, the optimal coupling maps `ovZeta u₁` and `ovZeta u₂` agree
pointwise everywhere on `⋃ γ ∈ ovGamma u₁ μ ν, γ.support`. -/
theorem ovZeta_eqOn_iUnion_support_ovGamma {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u₁ u₂ : E → ℝ} (hu₁ : HasOneLipGrad u₁)
    (hu₁_opt : (∫ x, u₁ x ∂μ) - (∫ y, u₁ y ∂ν) = zolotarev2Dist μ ν)
    (hu₂ : HasOneLipGrad u₂)
    (hu₂_opt : (∫ x, u₂ x ∂μ) - (∫ y, u₂ y ∂ν) = zolotarev2Dist μ ν)
    {z : E × E} (hz : z ∈ ⋃ γ ∈ ovGamma u₁ μ ν, γ.support) :
    ovZeta u₁ z.1 z.2 = ovZeta u₂ z.1 z.2 := by
  simp only [Set.mem_iUnion, exists_prop] at hz
  obtain ⟨γ, hγ, hz_supp⟩ := hz
  have hγ' := mem_ovGamma_iff.mp hγ
  have := hγ'.1.isFiniteMeasure
  have hp_opt : (γ, γ.withDensityᵥ fun w : E × E ↦ ovZeta u₁ w.1 w.2) ∈
      optBimartingalePairs μ ν := by
    rw [optBimartingalePairs_eq_image_ovGamma hμ2 hν2 hmean hu₁ hu₁_opt]
    exact ⟨γ, hγ, rfl⟩
  have hζ₁_int : Integrable (fun w : E × E ↦ ovZeta u₁ w.1 w.2) γ :=
    (memLp_two_ovZeta hu₁ hγ'.1 hμ2 hν2).integrable one_le_two
  have hae₁ : (fun w : E × E ↦ ovZeta u₁ w.1 w.2) =ᵐ[γ]
      vecRnDeriv (γ.withDensityᵥ fun w : E × E ↦ ovZeta u₁ w.1 w.2) γ :=
    ae_eq_vecRnDeriv_of_withDensityᵥ_eq hζ₁_int rfl
  have hae₂ :=
    (ae_eq_ovZeta_of_mem_optBimartingalePairs hμ2 hν2 hmean hu₂ hu₂_opt hp_opt).1
  have hae : (fun w : E × E ↦ ovZeta u₁ w.1 w.2) =ᵐ[γ] fun w : E × E ↦ ovZeta u₂ w.1 w.2 :=
    hae₁.trans hae₂
  by_contra hne
  let U : Set (E × E) := {w : E × E | ovZeta u₁ w.1 w.2 ≠ ovZeta u₂ w.1 w.2}
  have hU_open : IsOpen U :=
    isOpen_ne_fun (continuous_ovZeta hu₁) (continuous_ovZeta hu₂)
  have hU_pos : 0 < γ U :=
    (Measure.mem_support_iff_forall z).mp hz_supp U (hU_open.mem_nhds hne)
  have hU_zero : γ U = 0 := ae_iff.mp hae
  exact hU_pos.ne' hU_zero

end OptimalBimartingalePairs

end Papers.arxiv_2510_27451
