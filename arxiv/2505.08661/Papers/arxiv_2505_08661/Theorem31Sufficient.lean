module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Chen, X. Zhang, "Composition Operators
   on $\bf H^{p,q,s}(B_{n})$ of $\bf \mathbb{C}^{n}$", arXiv:2505.08661,
   https://arxiv.org/abs/2505.08661. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_08661/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_08661.Operators
public import Papers.arxiv_2505_08661.Spaces

import PaperLib.Analysis.SeveralComplexVariables.ForelliRudin
import PaperLib.Analysis.SeveralComplexVariables.ShieldsWilliams
import PaperLib.Analysis.SeveralComplexVariables.UnitBallAutomorphism
import PaperLib.Analysis.SeveralComplexVariables.UnitBallHolomorphic
import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
import PaperLib.Analysis.SeveralComplexVariables.ZhuBergmanLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Papers.arxiv_2505_08661.Compactness
import Papers.arxiv_2505_08661.Lemmas
import Papers.arxiv_2505_08661.SpaceNorms
import Papers.arxiv_2505_08661.Theorem31Necessary

/-!
# Sufficient Conditions for Boundedness and Compactness (`arXiv:2505.08661`, Theorem 3.1(5)–(6))

This module proves parts (5) and (6) of Theorem 3.1 of Hongxin Chen and Xuejun Zhang,
*Composition Operators on $H^{p,q,s}(B_n)$ of $\mathbb{C}^n$* (`arXiv:2505.08661`).
Part (1) (automorphism boundedness) lives in `Papers.arxiv_2505_08661.Theorem31Automorphism`.

## Main declarations

* `theorem_3_1_part5`: sufficient kernel condition `(3.3)` for boundedness of `C_φ` on
  `H^{p,q,s}(B_n)`.
* `theorem_3_1_part6_sufficient`: sufficiency of `(3.1)` together with `(3.3)` for compactness
  of `C_φ` on `H^{p,q,s}(B_n)`.
* `theorem_3_1_part6`: full equivalence `IsCompactCompOpOnHpqs p q s φ ↔ CompactBoundaryCondition φ`
  under `(3.3)` when `q + s > 0`.

## Source correspondence

Corresponds to `Composition_Operators.tex`, Section 3:
* Theorem 3.1(5) (lines 249, 269–273, 335–410).
* Theorem 3.1(6) (lines 249, 275, 413–474).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08661

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

private abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)
private noncomputable abbrev Sn (n : ℕ) := Metric.sphere (0 : Cn n) 1

private noncomputable abbrev μS (n : ℕ) := Complex.unitSphereMeasure n
private noncomputable abbrev μB (n : ℕ) := Complex.unitBallVolume n
private noncomputable abbrev ballAut {n : ℕ} (a : Cn n) := Complex.ballAutomorphism a

section ElementaryHelpers

private lemma neZero_of_lt {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsn : s < (n : ℝ)) : NeZero n :=
  ⟨fun h ↦ by have := hs0.trans hsn; simp [h] at this⟩

private lemma one_sub_norm_sq_pos_suff {n : ℕ} {z : Cn n} (hz : z ∈ ball (0 : Cn n) 1) :
    0 < 1 - ‖z‖ ^ 2 := by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]

private lemma norm_smul_sphere_eq {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (ξ : Sn n) :
    ‖r • (ξ : Cn n)‖ = r := by
  rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr0]

private lemma smul_sphere_mem_ball_suff {n : ℕ} {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (ξ : Sn n) :
    r • (ξ : Cn n) ∈ ball 0 1 := by
  simpa [mem_ball_zero_iff, norm_smul_sphere_eq hr.1 ξ] using hr.2

private lemma smul_sphere_cont {n : ℕ} (r : ℝ) : Continuous (fun ξ : Sn n ↦ r • (ξ : Cn n)) :=
  (continuous_const (y := r)).smul continuous_subtype_val

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma norm_one_sub_inner_symm (x y : E) : ‖1 - ⟪x, y⟫_ℂ‖ = ‖1 - ⟪y, x⟫_ℂ‖ := by
  rw [← Complex.norm_conj, map_sub, map_one, inner_conj_symm]

private lemma one_sub_inner_re_pos_suff {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    0 < (1 - ⟪a, z⟫_ℂ).re := by
  have := norm_inner_le_norm (𝕜 := ℂ) a z; have := Complex.re_le_norm ⟪a, z⟫_ℂ
  rw [Complex.sub_re, Complex.one_re]; nlinarith [norm_nonneg a, norm_nonneg z]

private lemma one_sub_norm_le_norm_one_sub_inner_suff {x y : E} (hy : ‖y‖ ≤ 1) :
    1 - ‖x‖ ≤ ‖1 - ⟪x, y⟫_ℂ‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) ⟪x, y⟫_ℂ; rw [norm_one] at h1
  have := norm_inner_le_norm (𝕜 := ℂ) x y; nlinarith [norm_nonneg x]

private lemma one_sub_norm_sq_le_two_inner {x y : E} (hy : ‖y‖ ≤ 1) :
    1 - ‖x‖ ^ 2 ≤ 2 * ‖1 - ⟪x, y⟫_ℂ‖ := by
  have := one_sub_norm_le_norm_one_sub_inner_suff (x := x) hy; nlinarith [sq_nonneg (1 - ‖x‖)]

private lemma norm_one_sub_inner_pos_suff {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) :
    0 < ‖1 - ⟪x, y⟫_ℂ‖ :=
  lt_of_lt_of_le (sub_pos.mpr hx) (one_sub_norm_le_norm_one_sub_inner_suff hy)

private lemma norm_one_sub_inner_cpow_eq_suff {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (c : ℝ) :
    ‖(1 - ⟪a, z⟫_ℂ) ^ (c : ℂ)‖ = ‖1 - ⟪a, z⟫_ℂ‖ ^ c := by
  have hne : 1 - ⟪a, z⟫_ℂ ≠ 0 := norm_ne_zero_iff.mp (norm_one_sub_inner_pos_suff ha hz.le).ne'
  rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.log_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hne)]

private lemma norm_div_one_sub_inner_cpow_rpow {p s : ℝ} (hp : 0 < p) {w₀ z : E}
    (hw₀ : ‖w₀‖ < 1) (hz : ‖z‖ < 1) (c : ℂ) :
    ‖c / (1 - ⟪w₀, z⟫_ℂ) ^ ((2 * s / p : ℝ) : ℂ)‖ ^ p =
      ‖c‖ ^ p / ‖1 - ⟪z, w₀⟫_ℂ‖ ^ (2 * s) := by
  rw [norm_div, norm_one_sub_inner_cpow_eq_suff hw₀ hz _, norm_one_sub_inner_symm w₀ z,
    Real.div_rpow (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hp.ne']

end

private lemma one_sub_sq_mul_inv_rpow_le {r c : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) :
    (1 - r ^ 2) ^ c * (1 - r) ^ (-c) ≤ 2 ^ c := by
  have h1r := sub_pos.mpr hr.2
  rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, Real.mul_rpow (by linarith [hr.1]) h1r.le,
    mul_assoc, ← Real.rpow_add h1r, add_neg_cancel, Real.rpow_zero, mul_one]
  exact Real.rpow_le_rpow (by linarith [hr.1]) (by linarith [hr.2]) hc

private lemma one_sub_sq_rpow_le_const_mul {t a : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t ^ 2) ^ a ≤ max 1 ((2 : ℝ) ^ a) * (1 - t) ^ a := by
  have h1t := sub_pos.mpr ht.2
  rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, Real.mul_rpow (by linarith [ht.1]) h1t.le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1t.le a)
  rcases le_total 0 a with ha0 | ha0
  exacts [(Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) ha0).trans
    (le_max_right _ _), by simpa using (Real.rpow_le_rpow_of_nonpos zero_lt_one
      (by linarith [ht.1]) ha0).trans (le_max_left _ _)]

private lemma integrableOn_Ioo_shieldsWilliams_sq {a b ρ : ℝ} (ha : -1 < a) (hab : a + 1 < b)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ a / (1 - r * ρ) ^ b) (Ioo 0 1) volume := by
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 - r ^ 2) ^ a / (1 - r * ρ) ^ b) (Ioo 0 1) :=
    ContinuousOn.div (((continuous_const.sub (continuous_pow 2)).continuousOn).rpow_const
      fun r hr ↦ Or.inl (by change 1 - r ^ 2 ≠ 0; nlinarith [hr.1, hr.2]))
      (((continuous_const.sub (continuous_id.mul continuous_const)).continuousOn).rpow_const
        fun r hr ↦ Or.inl (by change 1 - r * ρ ≠ 0; nlinarith [hr.1, hr.2, hρ.1, hρ.2]))
      fun r h ↦ (Real.rpow_pos_of_pos (by nlinarith [h.1, h.2, hρ.1, hρ.2]) b).ne'
  refine ((Complex.integrableOn_Ioo_shieldsWilliams ha hab hρ).const_mul
    (max 1 ((2 : ℝ) ^ a))).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hden := Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2, hρ.1, hρ.2] : 0 < 1 - r * ρ) b
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) a) hden.le),
    ← mul_div_assoc]; exact div_le_div_of_nonneg_right (one_sub_sq_rpow_le_const_mul hr) hden.le

private lemma aemeasurable_ball_indicator_ofReal {n : ℕ} {f : Cn n → ℝ}
    (hf : ContinuousOn f (ball (0 : Cn n) 1)) :
    AEMeasurable ((ball (0 : Cn n) 1).indicator fun u ↦ ENNReal.ofReal (f u)) (μB n) := by
  classical
  have hpw : (ball (0 : Cn n) 1).indicator (fun u ↦ ENNReal.ofReal (f u)) =
      (ball (0 : Cn n) 1).piecewise (fun u ↦ ENNReal.ofReal (f u)) 0 := by
    ext u; by_cases hu : u ∈ ball (0 : Cn n) 1 <;> simp [hu]
  rw [hpw]
  exact (ContinuousOn.measurable_piecewise (ENNReal.continuous_ofReal.comp_continuousOn hf)
    continuousOn_const measurableSet_ball).aemeasurable

private lemma aestronglyMeasurable_ball {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopology F] {f : Cn n → F} (hf : ContinuousOn f (ball 0 1)) :
    AEStronglyMeasurable f (μB n) := by
  unfold μB; rw [Complex.unitBallVolume_def]
  exact (hf.aestronglyMeasurable measurableSet_ball).smul_measure _

private lemma ae_mem_ball_weightedBallVolume {n : ℕ} (β : ℝ) :
    ∀ᵐ u ∂(Complex.weightedBallVolume n β), u ∈ ball (0 : Cn n) 1 :=
  Complex.weightedBallVolume_def n β ▸ (Measure.ae_le_iff_absolutelyContinuous.mpr
    (withDensity_absolutelyContinuous _ _)) (Complex.ae_mem_ball_unitBallVolume n)

private lemma continuous_one_sub_inner_norm_rpow {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f g : X → E}
    (hf : Continuous f) (hg : Continuous g) (hpos : ∀ x, 0 < ‖1 - ⟪f x, g x⟫_ℂ‖) (c : ℝ) :
    Continuous (fun x ↦ ‖1 - ⟪f x, g x⟫_ℂ‖ ^ c) :=
  (continuous_const.sub (hf.inner hg)).norm.rpow_const fun x ↦ Or.inl (hpos x).ne'

private lemma continuousOn_one_sub_inner_norm_rpow {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {s : Set X} {f g : X → E}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hf1 : ∀ x ∈ s, ‖f x‖ < 1)
    (hg1 : ∀ x ∈ s, ‖g x‖ ≤ 1) (c : ℝ) : ContinuousOn (fun x ↦ ‖1 - ⟪f x, g x⟫_ℂ‖ ^ c) s :=
  (continuousOn_const.sub (hf.inner hg)).norm.rpow_const fun x hx ↦
    Or.inl (norm_one_sub_inner_pos_suff (hf1 x hx) (hg1 x hx)).ne'

private lemma continuousOn_one_sub_norm_sq_rpow {n : ℕ} {s : Set (Cn n)}
    (hs : s ⊆ ball 0 1) (c : ℝ) : ContinuousOn (fun x : Cn n ↦ (1 - ‖x‖ ^ 2) ^ c) s :=
  (continuousOn_const.sub (continuousOn_id.norm.pow 2)).rpow_const fun _ hx ↦
    Or.inl (one_sub_norm_sq_pos_suff (hs hx)).ne'

private lemma mul_min_rpow_le {C e ε' d : ℝ} (hC : 0 < C) (he : 0 < e) (hε' : 0 < ε')
    (hd : 0 < d) : C * min d ((ε' / (2 * C)) ^ (1 / e)) ^ e ≤ ε' := by
  set t : ℝ := (ε' / (2 * C)) ^ (1 / e)
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) (1 / e)
  have h1 : min d t ^ e ≤ t ^ e := Real.rpow_le_rpow (lt_min hd ht).le (min_le_right d t) he.le
  rw [show t ^ e = ε' / (2 * C) by
    dsimp only [t]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one]]
    at h1
  exact ((mul_le_mul_of_nonneg_left h1 hC.le).trans_eq (by field_simp)).trans (half_le_self hε'.le)

private lemma ae_nonneg_hpqs_slice {n : ℕ} (p s : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {a : Cn n} (ha : a ∈ ball 0 1) (g : Cn n → ℂ) : 0 ≤ᵐ[μS n] fun ξ : Sn n ↦
      ‖g (r • (ξ : Cn n))‖ ^ p * (1 - ‖ballAut a (r • (ξ : Cn n))‖ ^ 2) ^ s :=
  ae_of_all _ fun ξ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg
    (one_sub_norm_sq_pos_suff (Complex.mapsTo_ballAutomorphism ha
      (smul_sphere_mem_ball_suff hr ξ))).le s)

private lemma sphere_int_cont {n : ℕ} [NeZero n] {f : Sn n → ℝ} (hf : Continuous f) :
    Integrable f (μS n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma one_sub_sq_pos {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : 0 < 1 - r ^ 2 :=
  by nlinarith [hr.1, hr.2]

private lemma lintegral_hpqs_slice_le_lpqsNorm_rpow {n : ℕ} {p q s : ℝ} (hp : 0 < p)
    {g : Cn n → ℂ} (hg_cont : ContinuousOn g (ball 0 1)) (hg_fin : lpqsENorm p q s g < ⊤)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {a : Cn n} (ha : a ∈ ball 0 1) :
    ∫⁻ η, ENNReal.ofReal ((1 - r ^ 2) ^ q * ‖g (r • (η : Cn n))‖ ^ p *
        (1 - ‖ballAut a (r • (η : Cn n))‖ ^ 2) ^ s) ∂(μS n) ≤
      ENNReal.ofReal (lpqsNorm p q s g ^ p) := by
  have hint : Integrable (fun η : Sn n ↦ (1 - r ^ 2) ^ q * ‖g (r • (η : Cn n))‖ ^ p *
      (1 - ‖ballAut a (r • (η : Cn n))‖ ^ 2) ^ s) (μS n) := by
    simpa [mul_assoc] using (integrable_hpqs_slice hp s hr ha hg_cont).const_mul ((1 - r ^ 2) ^ q)
  have hnn : 0 ≤ᵐ[μS n] fun η : Sn n ↦ (1 - r ^ 2) ^ q * ‖g (r • (η : Cn n))‖ ^ p *
      (1 - ‖ballAut a (r • (η : Cn n))‖ ^ 2) ^ s :=
    (ae_nonneg_hpqs_slice p s hr ha g).mono fun η h ↦ by
      change 0 ≤ (1 - r ^ 2) ^ q * ‖g (r • (η : Cn n))‖ ^ p *
        (1 - ‖ballAut a (r • (η : Cn n))‖ ^ 2) ^ s
      rw [mul_assoc]
      exact mul_nonneg (Real.rpow_nonneg (one_sub_sq_pos hr).le q) h
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.ofReal_le_ofReal <| by
    simpa [mul_assoc, integral_const_mul] using
      slice_integral_le_lpqsNorm_rpow hp hg_cont hg_fin hr ha

end ElementaryHelpers

/-! ### Kernel estimates and Theorem 3.1(5)–(6) sufficiency -/

section KernelSufficiency

private noncomputable def hpqsKerIntegrand {n : ℕ} (s β : ℝ)
    (φ : Cn n → Cn n) (a : Cn n) (t r : ℝ) (η ξ : Sn n) : ℝ :=
  ((1 - ‖a‖ ^ 2) ^ s * ‖1 - ⟪φ (r • (ξ : Cn n)), φ a⟫_ℂ‖ ^ (2 * s)) /
    ((1 - ‖φ a‖ ^ 2) ^ s * ‖1 - ⟪φ (r • (ξ : Cn n)), t • (η : Cn n)⟫_ℂ‖ ^ ((n : ℝ) + 1 + β) *
      ‖1 - ⟪r • (ξ : Cn n), a⟫_ℂ‖ ^ (2 * s))

private lemma integrable_hpqsKerIntegrand {n : ℕ} [NeZero n] {s β : ℝ} {φ : Cn n → Cn n}
    (hφ : IsHolomorphicSelfMap φ) {a : Cn n} (ha : a ∈ ball 0 1)
    {t r : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1) (η : Sn n) :
    Integrable (fun ξ ↦ hpqsKerIntegrand s β φ a t r η ξ) (μS n) := by
  have ha1 := (mem_ball_zero_iff.mp ha).le; have hφa1 := (mem_ball_zero_iff.mp (hφ.mapsTo ha)).le
  have htη : ‖t • (η : Cn n)‖ ≤ 1 := by rw [norm_smul_sphere_eq ht.1]; exact ht.2.le
  have hcφ := hφ.continuousOn.comp_continuous (smul_sphere_cont r) (smul_sphere_mem_ball_suff hr)
  have hφz := fun ξ : Sn n ↦ mem_ball_zero_iff.mp (hφ.mapsTo (smul_sphere_mem_ball_suff hr ξ))
  have hz := fun ξ : Sn n ↦ mem_ball_zero_iff.mp (smul_sphere_mem_ball_suff hr ξ)
  have hp2 := fun ξ ↦ norm_one_sub_inner_pos_suff (hφz ξ) htη
  have hp3 := fun ξ ↦ norm_one_sub_inner_pos_suff (hz ξ) ha1
  refine sphere_int_cont ((continuous_const.mul (continuous_one_sub_inner_norm_rpow hcφ
    continuous_const (fun ξ ↦ norm_one_sub_inner_pos_suff (hφz ξ) hφa1) (2 * s))).div
    ((continuous_const.mul (continuous_one_sub_inner_norm_rpow hcφ continuous_const hp2
      ((n : ℝ) + 1 + β))).mul (continuous_one_sub_inner_norm_rpow (smul_sphere_cont r)
      continuous_const hp3 (2 * s))) fun ξ ↦ ?_)
  have := one_sub_norm_sq_pos_suff (hφ.mapsTo ha); have := hp2 ξ; have := hp3 ξ; positivity

private lemma hpqs_tonelli_polar_bound {n : ℕ} [NeZero n] {p q s γ β : ℝ}
    (hp : 0 < p) {φ : Cn n → Cn n} (hφ : IsHolomorphicSelfMap φ)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {a : Cn n} (ha : a ∈ ball 0 1)
    {g : Cn n → ℂ} (hg : MemHpqsSpace p q s g) {K_const : ℝ} (hK_nn : 0 ≤ K_const)
    (hpt_G : ∀ ξ : Sn n, ENNReal.ofReal (‖g (φ (r • (ξ : Cn n)))‖ ^ p /
        ‖1 - ⟪φ (r • (ξ : Cn n)), φ a⟫_ℂ‖ ^ (2 * s)) ≤
      ENNReal.ofReal K_const * ∫⁻ u, (ball (0 : Cn n) 1).indicator (fun w ↦ ENNReal.ofReal
        ((1 - ‖w‖ ^ 2) ^ γ * ‖g w‖ ^ p / (‖1 - ⟪φ a, w⟫_ℂ‖ ^ (2 * s) *
          ‖1 - ⟪φ (r • (ξ : Cn n)), w⟫_ℂ‖ ^ ((n : ℝ) + 1 + β)))) u ∂(μB n))
    {B : ℝ → ℝ} (hB_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ B t) (hB_ker : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ η : Sn n,
      ∫ ξ, hpqsKerIntegrand s β φ a t r η ξ ∂(μS n) ≤ B t)
    (hB_int : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (γ - q - s) * B t) (Ioo 0 1) volume) :
    (1 - r ^ 2) ^ q * ∫ ξ, ‖compOp φ g (r • (ξ : Cn n))‖ ^ p *
        (1 - ‖ballAut a (r • (ξ : Cn n))‖ ^ 2) ^ s ∂(μS n) ≤
      2 * (n : ℝ) * K_const * lpqsNorm p q s g ^ p * (1 - r ^ 2) ^ (q + s) *
        ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (γ - q - s) * B t := by
  classical
  have ha_lt := mem_ball_zero_iff.mp ha; have hφa_mem := hφ.mapsTo ha
  have hφa_lt := mem_ball_zero_iff.mp hφa_mem; have h1a := one_sub_norm_sq_pos_suff ha
  have h1φa := one_sub_norm_sq_pos_suff hφa_mem; have h1r := one_sub_sq_pos hr
  obtain ⟨hg_diff, hg_fin⟩ := memHpqsSpace_iff.mp hg; have hgn := lpqsNorm_nonneg p q s g
  let Fkern : Cn n → Sn n → ℝ := fun u ξ ↦ (1 - ‖u‖ ^ 2) ^ γ * ‖g u‖ ^ p *
    (((1 - ‖a‖ ^ 2) ^ s * ‖1 - ⟪φ (r • (ξ : Cn n)), φ a⟫_ℂ‖ ^ (2 * s)) /
      (‖1 - ⟪φ a, u⟫_ℂ‖ ^ (2 * s) * ‖1 - ⟪φ (r • (ξ : Cn n)), u⟫_ℂ‖ ^ ((n : ℝ) + 1 + β) *
        ‖1 - ⟪r • (ξ : Cn n), a⟫_ℂ‖ ^ (2 * s)))
  let FkernE : Cn n → Sn n → ℝ≥0∞ :=
    fun u ξ ↦ (ball (0 : Cn n) 1).indicator (fun w ↦ ENNReal.ofReal (Fkern w ξ)) u
  have hFkernE_meas : Measurable (Function.uncurry FkernE) := by
    let S : Set (Cn n × Sn n) := ball 0 1 ×ˢ univ
    have hz2m (ξ : Sn n) := mem_ball_zero_iff.mp (smul_sphere_mem_ball_suff hr ξ)
    have hφm (ξ : Sn n) := mem_ball_zero_iff.mp (hφ.mapsTo (smul_sphere_mem_ball_suff hr ξ))
    have hφ2 := (hφ.continuousOn.comp_continuous ((smul_sphere_cont r).comp continuous_snd)
      fun x ↦ smul_sphere_mem_ball_suff hr x.2).continuousOn (s := S)
    have hc1 : ∀ x ∈ S, ‖x.1‖ ≤ 1 := fun _ hx ↦ (mem_ball_zero_iff.mp hx.1).le
    have hcont : ContinuousOn (fun p : Cn n × Sn n ↦ Fkern p.1 p.2) S :=
      (((continuousOn_one_sub_norm_sq_rpow Subset.rfl γ).comp continuous_fst.continuousOn
        fun _ (h : _ ∈ S) ↦ h.1).mul ((hg_diff.continuousOn.comp continuous_fst.continuousOn
        fun _ (h : _ ∈ S) ↦ h.1).norm.rpow_const fun _ _ ↦ Or.inr hp.le)).mul
        (ContinuousOn.div (continuousOn_const.mul (continuousOn_one_sub_inner_norm_rpow hφ2
          continuousOn_const (fun x _ ↦ hφm x.2) (fun _ _ ↦ hφa_lt.le) (2 * s)))
          (((continuousOn_one_sub_inner_norm_rpow continuousOn_const continuous_fst.continuousOn
            (fun _ _ ↦ hφa_lt) hc1 (2 * s)).mul (continuousOn_one_sub_inner_norm_rpow hφ2
            continuous_fst.continuousOn (fun x _ ↦ hφm x.2) hc1 ((n : ℝ) + 1 + β))).mul
            (continuousOn_one_sub_inner_norm_rpow ((smul_sphere_cont r).comp
              continuous_snd).continuousOn continuousOn_const (fun x _ ↦ hz2m x.2)
              (fun _ _ ↦ ha_lt.le) (2 * s))) fun x hx ↦ by
            have := norm_one_sub_inner_pos_suff hφa_lt (hc1 x hx)
            have := norm_one_sub_inner_pos_suff (hφm x.2) (hc1 x hx)
            have := norm_one_sub_inner_pos_suff (hz2m x.2) ha_lt.le
            change _ * _ * _ ≠ 0; positivity)
    exact (show Function.uncurry FkernE = S.piecewise (fun p ↦ ENNReal.ofReal (Fkern p.1 p.2)) 0
      from funext fun ⟨u, _⟩ ↦ by by_cases hu : u ∈ ball (0 : Cn n) 1 <;> simp [FkernE, S, hu])
      ▸ ContinuousOn.measurable_piecewise (ENNReal.continuous_ofReal.comp_continuousOn hcont)
        continuousOn_const (measurableSet_ball.prod MeasurableSet.univ)
  have h1r_qs : 0 ≤ (1 - r ^ 2) ^ (q + s) := Real.rpow_nonneg h1r.le _
  have h_xi_le : ∀ ξ : Sn n, ENNReal.ofReal ((1 - r ^ 2) ^ q) *
        ENNReal.ofReal (‖compOp φ g (r • (ξ : Cn n))‖ ^ p *
          (1 - ‖ballAut a (r • (ξ : Cn n))‖ ^ 2) ^ s) ≤
      ENNReal.ofReal ((1 - r ^ 2) ^ (q + s) * K_const) * ∫⁻ u, FkernE u ξ ∂(μB n) := fun ξ ↦ by
    have hφξ := mem_ball_zero_iff.mp (hφ.mapsTo (smul_sphere_mem_ball_suff hr ξ))
    set wξ := (1 - ‖a‖ ^ 2) ^ s *
      (‖1 - ⟪φ (r • (ξ : Cn n)), φ a⟫_ℂ‖ ^ (2 * s) / ‖1 - ⟪r • (ξ : Cn n), a⟫_ℂ‖ ^ (2 * s))
    have hwξ_nn : 0 ≤ wξ := by have := h1a.le; dsimp [wξ]; positivity
    have heq : (1 - r ^ 2) ^ q * (‖compOp φ g (r • (ξ : Cn n))‖ ^ p *
          (1 - ‖ballAut a (r • (ξ : Cn n))‖ ^ 2) ^ s) = (1 - r ^ 2) ^ (q + s) * wξ *
        (‖g (φ (r • (ξ : Cn n)))‖ ^ p / ‖1 - ⟪φ (r • (ξ : Cn n)), φ a⟫_ℂ‖ ^ (2 * s)) := by
      rw [compOp_apply, one_sub_norm_sq_ballAutomorphism_rpow_eq ha hr s ξ, Real.rpow_add h1r q s]
      dsimp [wξ]; field_simp [(Real.rpow_pos_of_pos (norm_one_sub_inner_pos_suff hφξ
        hφa_lt.le) _).ne']
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1r.le q), heq,
      ENNReal.ofReal_mul (mul_nonneg h1r_qs hwξ_nn)]
    refine (mul_le_mul_right (hpt_G ξ) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg h1r_qs hwξ_nn),
      mul_right_comm ((1 - r ^ 2) ^ (q + s)), ENNReal.ofReal_mul (mul_nonneg h1r_qs hK_nn),
      mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine congrArg _ (lintegral_congr_ae ((Complex.ae_mem_ball_unitBallVolume n).mono
      fun u hu ↦ ?_))
    simp only [FkernE, Fkern, indicator_of_mem hu, ← ENNReal.ofReal_mul hwξ_nn]; congr 1
    dsimp [wξ]; ring
  have _ : IsFiniteMeasure (μS n) := inferInstance; have _ : SFinite (μB n) := inferInstance
  have h_radial_bd : ∀ t ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * (n : ℝ) * t ^ (2 * n - 1)) *
        ∫⁻ η, ∫⁻ ξ, FkernE (t • (η : Cn n)) ξ ∂(μS n) ∂(μS n) ≤ ENNReal.ofReal
        (2 * (n : ℝ) * lpqsNorm p q s g ^ p * ((1 - t ^ 2) ^ (γ - q - s) * B t)) := by
    intro t ht; have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have h1t := one_sub_sq_pos ht_Ico
    let G_η : Sn n → ℝ := fun η ↦ (1 - t ^ 2) ^ q * ‖g (t • (η : Cn n))‖ ^ p *
      (1 - ‖ballAut (φ a) (t • (η : Cn n))‖ ^ 2) ^ s
    have h_inner_η : ∀ η : Sn n, ∫⁻ ξ, FkernE (t • (η : Cn n)) ξ ∂(μS n) ≤
        ENNReal.ofReal ((1 - t ^ 2) ^ (γ - q - s) * B t) * ENNReal.ofReal (G_η η) := fun η ↦ by
      have htη_mem := smul_sphere_mem_ball_suff ht_Ico η
      have hGη_nn : 0 ≤ G_η η := by
        have := (one_sub_norm_sq_pos_suff (Complex.mapsTo_ballAutomorphism hφa_mem htη_mem)).le
        have := h1t.le; dsimp [G_η]; positivity
      have h_eq_ξ : ∫⁻ ξ, FkernE (t • (η : Cn n)) ξ ∂(μS n) =
          ENNReal.ofReal ((1 - t ^ 2) ^ (γ - q - s) * G_η η) *
            ∫⁻ ξ, ENNReal.ofReal (hpqsKerIntegrand s β φ a t r η ξ) ∂(μS n) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr fun ξ ↦ ?_
        simp only [FkernE, Fkern, indicator_of_mem htη_mem, ← ENNReal.ofReal_mul (mul_nonneg
          (Real.rpow_nonneg h1t.le _) hGη_nn), norm_smul_sphere_eq ht.1.le η]; congr 1
        dsimp [G_η, hpqsKerIntegrand]
        rw [one_sub_norm_sq_ballAutomorphism_rpow_eq hφa_mem ht_Ico s η,
          norm_one_sub_inner_symm (t • (η : Cn n)) (φ a), show (1 - t ^ 2) ^ γ =
            (1 - t ^ 2) ^ (γ - q - s) * ((1 - t ^ 2) ^ q * (1 - t ^ 2) ^ s) from (by
              rw [← Real.rpow_add h1t, ← Real.rpow_add h1t]; congr 1; ring)]
        field_simp [(Real.rpow_pos_of_pos h1φa s).ne']
      refine h_eq_ξ.trans_le ((mul_le_mul_right ((ofReal_integral_eq_lintegral_ofReal
        (integrable_hpqsKerIntegrand hφ ha ht_Ico hr η) (ae_of_all _ fun ξ ↦ by
          have := h1a.le; have := h1φa.le; unfold hpqsKerIntegrand; positivity)).symm.trans_le
        (ENNReal.ofReal_le_ofReal (hB_ker t ht η))) _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h1t.le _) hGη_nn),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h1t.le _) (hB_nn t ht))]; congr 1; ring
    have h_2n : 2 * (n : ℝ) * t ^ (2 * n - 1) ≤ 2 * (n : ℝ) := by
      have := pow_le_one₀ (n := 2 * n - 1) ht.1.le ht.2.le; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h_2n) (((lintegral_mono h_inner_η).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans (mul_le_mul_right
        (lintegral_hpqs_slice_le_lpqsNorm_rpow hp hg_diff.continuousOn hg_fin ht_Ico hφa_mem)
        _))).trans_eq ?_
    have := hB_nn t ht; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hB_int_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (1 - t ^ 2) ^ (γ - q - s) * B t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (one_sub_sq_pos ⟨ht.1.le, ht.2⟩).le _) (hB_nn t ht)
  have hint_B_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (γ - q - s) * B t :=
    setIntegral_nonneg measurableSet_Ioo hB_int_nn
  have h_ton : ∫⁻ ξ, ∫⁻ u, FkernE u ξ ∂(μB n) ∂(μS n) ≤
      ENNReal.ofReal (2 * (n : ℝ) * lpqsNorm p q s g ^ p *
        ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (γ - q - s) * B t) := by
    rw [← lintegral_lintegral_swap (f := fun u ξ ↦ FkernE u ξ) hFkernE_meas.aemeasurable,
      Complex.lintegral_unitBallVolume_eq_polar (show Measurable
        (fun u ↦ ∫⁻ ξ, FkernE u ξ ∂μS n) from hFkernE_meas.lintegral_prod_right'),
      ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hB_int.const_mul _)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ mul_nonneg (by positivity)
          (hB_int_nn t ht))]
    exact setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ h_radial_bd)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg h1r.le q), ofReal_integral_eq_lintegral_ofReal
    (integrable_hpqs_slice hp s hr ha (hφ.compOp_differentiableOn hg_diff).continuousOn)
    (ae_nonneg_hpqs_slice p s hr ha (compOp φ g)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (((lintegral_mono h_xi_le).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans
    (mul_le_mul_right h_ton _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg h1r_qs hK_nn)]; congr 1; ring

private lemma hpqs_pt_holder_bound {n : ℕ} [NeZero n] {p q s α α₁ C_FR : ℝ}
    (hp1 : 1 < p) (hα_qn : (q + (n : ℝ)) / p - 1 < α) (hs : 0 ≤ s) (hqn : 0 ≤ q + (n : ℝ))
    (hα_lt_α₁ : α < α₁) (hα₁_lt_p : α₁ < p * (α + 1) - 1)
    {φ : Cn n → Cn n} (hφ : IsHolomorphicSelfMap φ) (hCFR_pos : 0 < C_FR)
    (hFR : ∀ w ∈ ball (0 : Cn n) 1, ∫ u, (1 - ‖u‖ ^ 2) ^ ((p * α - α₁) / (p - 1)) /
        ‖1 - ⟪w, u⟫_ℂ‖ ^ ((n : ℝ) + 1 + (p * α - α₁) / (p - 1) + (α₁ - α) / (p - 1)) ∂(μB n) ≤
      C_FR * (1 - ‖w‖ ^ 2) ^ (-((α₁ - α) / (p - 1))))
    {M r : ℝ} (hM : 0 < M) (hr : r ∈ Ico (0 : ℝ) 1) {a : Cn n} (ha : a ∈ ball 0 1)
    {g : Cn n → ℂ} (hg : MemHpqsSpace p q s g)
    (hbd : ∀ ξ : Sn n, (1 - r ^ 2) / (1 - ‖φ (r • (ξ : Cn n))‖ ^ 2) ≤ M) :
    ∀ ξ : Sn n, ENNReal.ofReal (‖g (φ (r • (ξ : Cn n)))‖ ^ p /
        ‖1 - ⟪φ (r • (ξ : Cn n)), φ a⟫_ℂ‖ ^ (2 * s)) ≤
      ENNReal.ofReal (Complex.weightedBallNormConst n α ^ p * C_FR ^ (p - 1) *
        M ^ (α₁ - α) * (1 - r ^ 2) ^ (α - α₁)) *
        ∫⁻ u, (ball (0 : Cn n) 1).indicator (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α₁ *
          ‖g w‖ ^ p / (‖1 - ⟪φ a, w⟫_ℂ‖ ^ (2 * s) * ‖1 - ⟪φ (r • (ξ : Cn n)), w⟫_ℂ‖ ^
            ((n : ℝ) + 1 + α)))) u ∂(μB n) := by
  have hp : 0 < p := zero_lt_one.trans hp1; have hp1_pos := sub_pos.mpr hp1
  have hα_gt : -1 < α := by linarith [div_nonneg hqn hp.le]
  set q' : ℝ := p / (p - 1); have hconj : p.HolderConjugate q' := Real.holderConjugate_iff.mpr
    ⟨hp1, by dsimp [q']; field_simp [hp.ne', hp1_pos.ne']; ring⟩
  set δ : ℝ := (p * α - α₁) / (p - 1); set c_fr : ℝ := (α₁ - α) / (p - 1)
  have hδ_gt : -1 < δ := (by rw [lt_div_iff₀ hp1_pos]; linarith)
  have hc_fr := div_pos (sub_pos.mpr hα_lt_α₁) hp1_pos
  set cα := Complex.weightedBallNormConst n α
  have hcα_pos := Complex.weightedBallNormConst_pos n hα_gt
  have hφa_mem := hφ.mapsTo ha; have hφa_lt := mem_ball_zero_iff.mp hφa_mem
  have h1r_pos := one_sub_sq_pos hr; obtain ⟨hg_diff, _⟩ := memHpqsSpace_iff.mp hg
  obtain ⟨_, _, hG_rep⟩ := memWeightedBergmanSpace_div_one_sub_inner hp hs hqn hα_qn hg hφa_mem
  let G : Cn n → ℂ := fun w ↦ g w / (1 - ⟪φ a, w⟫_ℂ) ^ ((2 * s / p : ℝ) : ℂ)
  intro ξ; set z : Cn n := r • (ξ : Cn n)
  have hφz_mem := hφ.mapsTo (smul_sphere_mem_ball_suff hr ξ)
  have hφz_lt := mem_ball_zero_iff.mp hφz_mem; have h1φz_pos := one_sub_norm_sq_pos_suff hφz_mem
  have hc_inn {w₀ : Cn n} (hw₀ : ‖w₀‖ < 1) : ∀ c : ℝ,
      ContinuousOn (fun u ↦ ‖1 - ⟪w₀, u⟫_ℂ‖ ^ c) (ball 0 1) :=
    continuousOn_one_sub_inner_norm_rpow continuousOn_const continuousOn_id (fun _ _ ↦ hw₀)
      fun _ hu ↦ (mem_ball_zero_iff.mp hu).le
  let F₁ : Cn n → ℝ≥0∞ := (ball (0 : Cn n) 1).indicator fun u ↦ ENNReal.ofReal
    ((1 - ‖u‖ ^ 2) ^ (α₁ / p) * ‖g u‖ / (‖1 - ⟪φ a, u⟫_ℂ‖ ^ (2 * s / p) *
      ‖1 - ⟪φ z, u⟫_ℂ‖ ^ (((n : ℝ) + 1 + α) / p)))
  let F₂ : Cn n → ℝ≥0∞ := (ball (0 : Cn n) 1).indicator fun u ↦ ENNReal.ofReal
    ((1 - ‖u‖ ^ 2) ^ (α - α₁ / p) / ‖1 - ⟪φ z, u⟫_ℂ‖ ^ (((n : ℝ) + 1 + α) / q'))
  have hF₁_meas : AEMeasurable F₁ (μB n) := aemeasurable_ball_indicator_ofReal
    (ContinuousOn.div ((continuousOn_one_sub_norm_sq_rpow Subset.rfl _).mul
      hg_diff.continuousOn.norm) ((hc_inn hφa_lt _).mul (hc_inn hφz_lt _)) fun u hu ↦ by
      have := norm_one_sub_inner_pos_suff hφa_lt (mem_ball_zero_iff.mp hu).le
      have := norm_one_sub_inner_pos_suff hφz_lt (mem_ball_zero_iff.mp hu).le; positivity)
  have hF₂_meas : AEMeasurable F₂ (μB n) := aemeasurable_ball_indicator_ofReal
    (ContinuousOn.div (continuousOn_one_sub_norm_sq_rpow Subset.rfl _) (hc_inn hφz_lt _) fun u h ↦
      (Real.rpow_pos_of_pos (norm_one_sub_inner_pos_suff hφz_lt
        (mem_ball_zero_iff.mp h).le) _).ne')
  have hnorm_G : ENNReal.ofReal ‖G (φ z)‖ ≤ ENNReal.ofReal cα * ∫⁻ u, (F₁ * F₂) u ∂(μB n) := by
    have h1 := eNorm_integral_le_lintegral_eNorm (μ := Complex.weightedBallVolume n α)
      (fun u ↦ G u / (1 - ⟪u, φ z⟫_ℂ) ^ (((n : ℝ) + 1 + α : ℝ) : ℂ))
    dsimp only [G] at h1 ⊢; rw [← hG_rep (φ z) hφz_mem, Complex.lintegral_weightedBallVolume_eq]
      at h1
    refine (ofReal_norm (G (φ z))).trans_le (h1.trans_eq ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ((Complex.ae_mem_ball_unitBallVolume n).mono fun u hu ↦ ?_)
    have hu_lt := mem_ball_zero_iff.mp hu; have h1u := one_sub_norm_sq_pos_suff hu
    have hdz := norm_one_sub_inner_pos_suff hφz_lt hu_lt.le
    simp only [F₁, F₂, Pi.mul_apply, indicator_of_mem hu]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hcα_pos.le (Real.rpow_nonneg h1u.le _)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hcα_pos.le]; congr 1
    rw [norm_div, norm_div, norm_one_sub_inner_cpow_eq_suff hφa_lt hu_lt _,
      norm_one_sub_inner_cpow_eq_suff hu_lt hφz_lt _, norm_one_sub_inner_symm u (φ z),
      show (1 - ‖u‖ ^ 2) ^ α = (1 - ‖u‖ ^ 2) ^ (α₁ / p) * (1 - ‖u‖ ^ 2) ^ (α - α₁ / p) from
        (by rw [← Real.rpow_add h1u, add_sub_cancel]),
      show ‖1 - ⟪φ z, u⟫_ℂ‖ ^ ((n : ℝ) + 1 + α) = ‖1 - ⟪φ z, u⟫_ℂ‖ ^ (((n : ℝ) + 1 + α) / p) *
        ‖1 - ⟪φ z, u⟫_ℂ‖ ^ (((n : ℝ) + 1 + α) / q') from (by
          rw [← Real.rpow_add hdz, show ((n : ℝ) + 1 + α) / p + ((n : ℝ) + 1 + α) / q' =
            ((n : ℝ) + 1 + α) * (p⁻¹ + q'⁻¹) by ring, hconj.inv_add_inv_eq_one, mul_one])]; ring
  have hFR_bd :
      (∫⁻ u, F₂ u ^ q' ∂(μB n)) ≤ ENNReal.ofReal (C_FR * (1 - ‖φ z‖ ^ 2) ^ (-c_fr)) := by
    have _ := Complex.isProbabilityMeasure_weightedBallVolume n hδ_gt
    have h_w : Integrable (fun u : Cn n ↦ (1 - ‖u‖ ^ 2) ^ δ) (μB n) :=
      (((Complex.integrable_weightedBallVolume_iff hδ_gt).mp (integrable_const 1)).const_mul
        (Complex.weightedBallNormConst n δ)⁻¹).congr (ae_of_all _ fun u ↦ by simp [smul_eq_mul,
        (Complex.weightedBallNormConst_pos n hδ_gt).ne'])
    have hint_fr : Integrable (fun u : Cn n ↦ (1 - ‖u‖ ^ 2) ^ δ /
        ‖1 - ⟪φ z, u⟫_ℂ‖ ^ ((n : ℝ) + 1 + δ + c_fr)) (μB n) := by
      refine (h_w.const_mul ((1 - ‖φ z‖) ^ (-((n : ℝ) + 1 + δ + c_fr)))).mono'
        (aestronglyMeasurable_ball (ContinuousOn.div (continuousOn_one_sub_norm_sq_rpow
          Subset.rfl _) (hc_inn hφz_lt _) fun u hu ↦ (Real.rpow_pos_of_pos
            (norm_one_sub_inner_pos_suff hφz_lt (mem_ball_zero_iff.mp hu).le) _).ne')) ?_
      filter_upwards [Complex.ae_mem_ball_unitBallVolume n] with u hu
      have h1u := (one_sub_norm_sq_pos_suff hu).le
      have hdz := one_sub_norm_le_norm_one_sub_inner_suff (x := φ z) (mem_ball_zero_iff.mp hu).le
      rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _),
        mul_comm ((1 - ‖u‖ ^ 2) ^ δ)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hφz_lt) hdz
        (neg_nonpos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))) (Real.rpow_nonneg h1u _)
    have hF₂_eq : ∫⁻ u, F₂ u ^ q' ∂(μB n) = ENNReal.ofReal (∫ u, (1 - ‖u‖ ^ 2) ^ δ /
        ‖1 - ⟪φ z, u⟫_ℂ‖ ^ ((n : ℝ) + 1 + δ + c_fr) ∂(μB n)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_fr ((Complex.ae_mem_ball_unitBallVolume n).mono
        fun u hu ↦ div_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos_suff hu).le _)
          (Real.rpow_nonneg (norm_nonneg _) _))]
      refine lintegral_congr_ae ((Complex.ae_mem_ball_unitBallVolume n).mono fun u hu ↦ ?_)
      have h1u := one_sub_norm_sq_pos_suff hu
      have hdz := norm_one_sub_inner_pos_suff hφz_lt (mem_ball_zero_iff.mp hu).le
      simp only [F₂, indicator_of_mem hu]; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (div_pos hp hp1_pos).le, Real.div_rpow (Real.rpow_nonneg h1u.le _)
        (Real.rpow_nonneg hdz.le _), ← Real.rpow_mul h1u.le, ← Real.rpow_mul hdz.le,
        show (α - α₁ / p) * q' = δ by dsimp [δ, q']; field_simp [hp.ne', hp1_pos.ne'],
        show ((n : ℝ) + 1 + α) / q' * q' = (n : ℝ) + 1 + δ + c_fr by
          dsimp [δ, c_fr, q']; field_simp [hp.ne', hp1_pos.ne']; ring]
    exact hF₂_eq.trans_le (ENNReal.ofReal_le_ofReal (hFR (φ z) hφz_mem))
  have hF₁_eq : ∫⁻ u, F₁ u ^ p ∂(μB n) = ∫⁻ u, (ball (0 : Cn n) 1).indicator (fun w ↦
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α₁ * ‖g w‖ ^ p / (‖1 - ⟪φ a, w⟫_ℂ‖ ^ (2 * s) *
        ‖1 - ⟪φ z, w⟫_ℂ‖ ^ ((n : ℝ) + 1 + α)))) u ∂(μB n) := by
    refine lintegral_congr_ae ((Complex.ae_mem_ball_unitBallVolume n).mono fun u hu ↦ ?_)
    have h1u := (one_sub_norm_sq_pos_suff hu).le; simp only [F₁, indicator_of_mem hu]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, Real.div_rpow (by positivity)
        (by positivity), Real.mul_rpow (Real.rpow_nonneg h1u _) (norm_nonneg _), Real.mul_rpow
        (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul h1u, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
  have hrpow := ENNReal.rpow_le_rpow (hnorm_G.trans (mul_le_mul_right
    ((ENNReal.lintegral_mul_le_Lp_mul_Lq (μB n) hconj hF₁_meas hF₂_meas).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow hFR_bd (by positivity)) _)) _)) hp.le
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hcα_pos.le hp.le,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCFR_pos.le (Real.rpow_nonneg h1φz_pos.le _))
      (by positivity), norm_div_one_sub_inner_cpow_rpow hp hφa_lt hφz_lt (g (φ z)),
    mul_comm (∫⁻ u, F₁ u ^ p ∂(μB n)), ← mul_assoc, hF₁_eq] at hrpow
  have hcoeff : cα ^ p * (C_FR * (1 - ‖φ z‖ ^ 2) ^ (-c_fr)) ^ ((1 / q') * p) ≤
      cα ^ p * C_FR ^ (p - 1) * M ^ (α₁ - α) * (1 - r ^ 2) ^ (α - α₁) := by
    have h_le : (1 - r ^ 2) / M ≤ 1 - ‖φ z‖ ^ 2 :=
      (div_le_iff₀ hM).mpr (by have := (div_le_iff₀ h1φz_pos).mp (hbd ξ); linarith)
    have hpow := (Real.rpow_le_rpow_of_nonpos (div_pos h1r_pos hM) h_le
      (sub_nonpos.mpr hα_lt_α₁.le)).trans_eq (by rw [Real.div_rpow h1r_pos.le hM.le,
        div_eq_mul_inv, ← Real.rpow_neg hM.le, neg_sub, mul_comm])
    rw [show (1 / q') * p = p - 1 by dsimp [q']; field_simp [hp.ne', hp1_pos.ne'],
      Real.mul_rpow hCFR_pos.le (Real.rpow_nonneg h1φz_pos.le _), ← Real.rpow_mul h1φz_pos.le,
      show -c_fr * (p - 1) = α - α₁ by dsimp [c_fr]; field_simp [hp1_pos.ne']; ring]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
      (by positivity)).trans_eq (by ring)
  dsimp only [cα, z] at hcoeff hrpow
  refine hrpow.trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hcα_pos.le _)]; exact ENNReal.ofReal_le_ofReal hcoeff

private lemma hpqs_gt_one_exps {n : ℕ} {p q s β : ℝ}
    (hp1 : 1 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hqs_pos : 0 < q + s)
    (hβ : (q + max s (p * (n : ℝ))) * min (1 / p) 1 - 1 < β) :
    let α₁ := (max β (q + s - 1) + min (p * (β + 1) - 1) (q + s + β)) / 2
    (q + (n : ℝ)) / p - 1 < β ∧ β < α₁ ∧ q + s - 1 < α₁ ∧
      α₁ < p * (β + 1) - 1 ∧ α₁ < q + s + β := by
  have hp : 0 < p := zero_lt_one.trans hp1; have hn_pos : (0 : ℝ) < n := hs0.trans hsn
  rw [max_eq_right (lt_of_lt_of_le hsn (le_mul_of_one_le_left hn_pos.le hp1.le)).le,
    min_eq_left ((div_lt_one hp).mpr hp1).le, mul_one_div] at hβ
  have hqs_lt_pα : q + s < p * (β + 1) := (div_lt_iff₀' hp).mp
    ((div_lt_div_of_pos_right (show q + s < q + p * (n : ℝ) by nlinarith) hp).trans (by linarith))
  have hβ_gt : -1 < β := (by nlinarith)
  have hgap : max β (q + s - 1) < min (p * (β + 1) - 1) (q + s + β) :=
    lt_min (max_lt (by nlinarith) (by linarith)) (max_lt (by linarith) (by linarith))
  have h1 := left_lt_add_div_two.mpr hgap; have h2 := add_div_two_lt_right.mpr hgap
  exact ⟨lt_of_le_of_lt (by gcongr; exact (lt_mul_of_one_lt_left hn_pos hp1).le) hβ,
    lt_of_le_of_lt (le_max_left _ _) h1, lt_of_le_of_lt (le_max_right _ _) h1,
    lt_of_lt_of_le h2 (min_le_left _ _), lt_of_lt_of_le h2 (min_le_right _ _)⟩

private lemma hpqs_le_one_exps {n : ℕ} {p q s β : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hqs_pos : 0 < q + s) (hβ : (q + max s (p * (n : ℝ))) * min (1 / p) 1 - 1 < β) :
    q + s - 1 < β ∧ -1 < β ∧ (q + (n : ℝ)) / p - 1 < (β + (n : ℝ) + 1) / p - ((n : ℝ) + 1) := by
  rw [min_eq_right ((one_le_div hp0).mpr hp1)] at hβ
  have hqs_β : q + s - 1 < β := lt_of_le_of_lt (by linarith [le_max_left s (p * (n : ℝ))]) hβ
  have hsub : 0 < (β - (q + p * (n : ℝ) - 1)) / p := div_pos (sub_pos.mpr
    (lt_of_le_of_lt (by linarith [le_max_right s (p * (n : ℝ))]) hβ)) hp0
  exact ⟨hqs_β, by linarith, by linarith [show ((β + (n : ℝ) + 1) / p - ((n : ℝ) + 1)) -
    ((q + (n : ℝ)) / p - 1) = (β - (q + p * (n : ℝ) - 1)) / p by field_simp [hp0.ne']; ring]⟩

private lemma hpqs_shieldsWilliams_ker_slice {n : ℕ} {s β q γ C_ker C_sw : ℝ}
    {φ : Cn n → Cn n} (hCker_pos : 0 < C_ker)
    (hker_bd : ∀ a ∈ ball (0 : Cn n) 1, ∀ t ∈ Ico (0 : ℝ) 1, ∀ r ∈ Ico (0 : ℝ) 1, ∀ η : Sn n,
      ∫ ξ, hpqsKerIntegrand s β φ a t r η ξ ∂(μS n) ≤ C_ker / (1 - t * r) ^ (β + 1))
    (ha_exp : -1 < γ - q - s) (hab_exp : γ - q - s + 1 < β + 1) {r : ℝ} (hr : r ∈ Ico 0 1)
    (hSW : ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (γ - q - s) / (1 - t * r) ^ (β + 1) ≤
      C_sw * (1 - r) ^ ((γ - q - s) + 1 - (β + 1))) {a : Cn n} (ha : a ∈ ball 0 1) :
    let B : ℝ → ℝ := fun t ↦ C_ker / (1 - t * r) ^ (β + 1)
    (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ B t) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, ∀ η : Sn n,
      ∫ ξ, hpqsKerIntegrand s β φ a t r η ξ ∂(μS n) ≤ B t) ∧
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (γ - q - s) * B t) (Ioo 0 1) volume ∧
    ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (γ - q - s) * B t ≤
      C_ker * C_sw * (1 - r) ^ (γ - q - s - β) := by
  intro B; refine ⟨fun t ht ↦ div_nonneg hCker_pos.le (Real.rpow_nonneg (by nlinarith [ht.1, ht.2,
    hr.1, hr.2]) _), fun t ht η ↦ hker_bd a ha t ⟨ht.1.le, ht.2⟩ r hr η, IntegrableOn.congr_fun
    ((integrableOn_Ioo_shieldsWilliams_sq ha_exp hab_exp hr).const_mul C_ker)
    (fun _ _ ↦ by dsimp [B]; ring) measurableSet_Ioo, ?_⟩
  have h_eq : ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (γ - q - s) * B t = C_ker *
      ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (γ - q - s) / (1 - t * r) ^ (β + 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [B]; ring
  rw [h_eq, show γ - q - s - β = (γ - q - s) + 1 - (β + 1) by ring]
  exact (mul_le_mul_of_nonneg_left hSW hCker_pos.le).trans_eq (by ring)

private lemma isBoundedCompOpOnHpqs_of_slice_bound {n : ℕ} {p q s C_tot : ℝ}
    (hp : 0 < p) (hCtot : 0 < C_tot) {φ : Cn n → Cn n} (hφ : IsHolomorphicSelfMap φ)
    (hslice : ∀ g : Cn n → ℂ, MemHpqsSpace p q s g →
      ∀ r ∈ Ico (0 : ℝ) 1, ∀ a ∈ ball (0 : Cn n) 1,
        (1 - r ^ 2) ^ q * ∫ ξ, ‖compOp φ g (r • (ξ : Cn n))‖ ^ p *
            (1 - ‖ballAut a (r • (ξ : Cn n))‖ ^ 2) ^ s ∂(μS n) ≤ C_tot * lpqsNorm p q s g ^ p) :
    IsBoundedCompOpOnHpqs p q s φ := by
  rw [isBoundedCompOpOnHpqs_iff]; refine ⟨C_tot ^ (1 / p), Real.rpow_pos_of_pos hCtot _, ?_⟩
  intro g hg; have hdiff := hφ.compOp_differentiableOn (memHpqsSpace_iff.mp hg).1
  have hgn := lpqsNorm_nonneg p q s g
  have hM : lpqsENorm p q s (compOp φ g) ≤ ENNReal.ofReal (C_tot ^ (1 / p) * lpqsNorm p q s g) :=
    lpqsENorm_le_of_forall_slice_le hp (by positivity) hdiff.continuousOn fun r hr a ha ↦
      (hslice g hg r hr a ha).trans_eq <| by rw [Real.mul_rpow (Real.rpow_nonneg hCtot.le _) hgn,
        ← Real.rpow_mul hCtot.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨memHpqsSpace_iff.mpr ⟨hdiff, hM.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hCtot.le _) hgn), ← lpqsNorm_def] at h1

private lemma hpqs_slice_le_of_gt_one {n : ℕ} [NeZero n] {p q s β : ℝ}
    (hp1 : 1 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hqs_pos : 0 < q + s)
    (hβ : (q + max s (p * (n : ℝ))) * min (1 / p) 1 - 1 < β)
    {φ : Cn n → Cn n} (hφ : IsHolomorphicSelfMap φ) (hker : HpqsKernelCondition s β φ) :
    let α₁ := (max β (q + s - 1) + min (p * (β + 1) - 1) (q + s + β)) / 2
    ∃ C₁ > 0, ∀ {M : ℝ}, 0 < M → ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) 1 →
      ∀ {a : Cn n}, a ∈ ball 0 1 → ∀ {g : Cn n → ℂ}, MemHpqsSpace p q s g →
      (∀ ξ : Sn n, (1 - r ^ 2) / (1 - ‖φ (r • (ξ : Cn n))‖ ^ 2) ≤ M) →
      (1 - r ^ 2) ^ q * ∫ ξ, ‖compOp φ g (r • (ξ : Cn n))‖ ^ p *
          (1 - ‖ballAut a (r • (ξ : Cn n))‖ ^ 2) ^ s ∂(μS n) ≤
        C₁ * M ^ (α₁ - β) * lpqsNorm p q s g ^ p := by
  intro α₁; have hp : 0 < p := zero_lt_one.trans hp1; have hn_pos : (0 : ℝ) < n := hs0.trans hsn
  have hqn : 0 ≤ q + (n : ℝ) := (by linarith)
  obtain ⟨hα_qn, hα_lt_α₁, hqs1_lt_α₁, hα₁_lt_p, hα₁_lt_qs⟩ :=
    hpqs_gt_one_exps hp1 hs0 hsn hqs_pos hβ
  change β < α₁ at hα_lt_α₁; change q + s - 1 < α₁ at hqs1_lt_α₁
  change α₁ < p * (β + 1) - 1 at hα₁_lt_p; change α₁ < q + s + β at hα₁_lt_qs
  have hα_gt : -1 < β := (by have := div_nonneg hqn hp.le; linarith)
  have hp1_pos := sub_pos.mpr hp1
  obtain ⟨_, _, C_FR, hCFR_pos, hFR⟩ := Complex.forelliRudin_ball_pos (n := n)
    (c := (α₁ - β) / (p - 1)) (δ := (p * β - α₁) / (p - 1))
    (div_pos (sub_pos.mpr hα_lt_α₁) hp1_pos) (by rw [lt_div_iff₀ hp1_pos]; linarith)
  obtain ⟨C_ker, hCker_pos, hker_bd⟩ := hpqsKernelCondition_iff.mp hker
  obtain ⟨_, _, C_sw, hCsw_pos, hSW⟩ := Complex.shieldsWilliams_radial_integral_sq
    (a := α₁ - q - s) (b := β + 1) (by linarith) (by linarith)
  set cα := Complex.weightedBallNormConst n β
  have hcα_pos := Complex.weightedBallNormConst_pos n hα_gt
  set K₀ : ℝ := 2 * (n : ℝ) * cα ^ p * C_FR ^ (p - 1) * C_ker * C_sw * 2 ^ (q + s + β - α₁)
  refine ⟨K₀, by dsimp [K₀]; positivity, fun {M} hM {r} hr {a} ha {g} hg hbd ↦ ?_⟩
  have h1r_pos := one_sub_sq_pos hr; have hgn := lpqsNorm_nonneg p q s g
  have hpt := hpqs_pt_holder_bound hp1 hα_qn hs0.le hqn hα_lt_α₁ hα₁_lt_p hφ hCFR_pos
    (fun w hw ↦ (hFR w hw).2) hM hr ha hg hbd
  obtain ⟨hB_nn, hB_ker, hB_int, hsw_int⟩ := hpqs_shieldsWilliams_ker_slice hCker_pos hker_bd
    (γ := α₁) (q := q) (s := s) (by linarith) (by linarith) hr (hSW r hr).2 ha
  have hton := hpqs_tonelli_polar_bound hp hφ hr ha hg (by positivity) hpt hB_nn hB_ker hB_int
  have h_cancel : (1 - r ^ 2) ^ (q + s) * (1 - r ^ 2) ^ (β - α₁) * (1 - r) ^ (α₁ - q - s - β) ≤
      2 ^ (q + s + β - α₁) := by
    rw [← Real.rpow_add h1r_pos, show q + s + (β - α₁) = q + s + β - α₁ by ring,
      show α₁ - q - s - β = -(q + s + β - α₁) by ring]
    exact one_sub_sq_mul_inv_rpow_le hr (by linarith)
  exact ((hton.trans (mul_le_mul_of_nonneg_left hsw_int (by positivity))).trans (Eq.trans_le
    (by ring) (mul_le_mul_of_nonneg_left h_cancel
      (show 0 ≤ 2 * (n : ℝ) * cα ^ p * C_FR ^ (p - 1) * C_ker * C_sw * M ^ (α₁ - β) *
        lpqsNorm p q s g ^ p by positivity)))).trans_eq (by dsimp [K₀]; ring)

private lemma hpqs_slice_le_of_le_one {n : ℕ} [NeZero n] {p q s β : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hqs_pos : 0 < q + s)
    (hβ : (q + max s (p * (n : ℝ))) * min (1 / p) 1 - 1 < β)
    {φ : Cn n → Cn n} (hφ : IsHolomorphicSelfMap φ) :
    ∃ C₀ > 0, ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → ∀ {a : Cn n}, a ∈ ball 0 1 →
      ∀ {g : Cn n → ℂ}, MemHpqsSpace p q s g → ∀ {B : ℝ → ℝ}, (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ B t) →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ η : Sn n, ∫ ξ, hpqsKerIntegrand s β φ a t r η ξ ∂(μS n) ≤ B t) →
      IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (β - q - s) * B t) (Ioo 0 1) volume →
      (1 - r ^ 2) ^ q * ∫ ξ, ‖compOp φ g (r • (ξ : Cn n))‖ ^ p *
          (1 - ‖ballAut a (r • (ξ : Cn n))‖ ^ 2) ^ s ∂(μS n) ≤
        C₀ * lpqsNorm p q s g ^ p * (1 - r ^ 2) ^ (q + s) *
          ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (β - q - s) * B t := by
  obtain ⟨hqs_β, hβ_gt, hα_qn⟩ := hpqs_le_one_exps hp0 hp1 hqs_pos hβ
  have hqn : 0 ≤ q + (n : ℝ) := (by linarith)
  obtain ⟨C_zhu, hCzhu_pos, hZhu⟩ :=
    Complex.integrable_and_integral_weightedBallVolume_rpow_le_of_le_one' (n := n) hp0 hp1 hβ_gt
  set α : ℝ := (β + (n : ℝ) + 1) / p - ((n : ℝ) + 1); have hn_pos : (0 : ℝ) < n := hs0.trans hsn
  have hcβ_pos := Complex.weightedBallNormConst_pos n hβ_gt
  refine ⟨2 * (n : ℝ) * C_zhu * Complex.weightedBallNormConst n β, by positivity,
    fun {r} hr {a} ha {g} hg {B} hB_nn hB_ker hB_int ↦ ?_⟩
  have hφa_mem := hφ.mapsTo ha; have hφa_lt := mem_ball_zero_iff.mp hφa_mem
  obtain ⟨hG_diff, _, hG_rep⟩ :=
    memWeightedBergmanSpace_div_one_sub_inner hp0 hs0.le hqn hα_qn hg hφa_mem
  have hg_rpow_int := memWeightedBergmanSpace_rpow_of_memHpqsSpace hp0 hqs_pos.le hqs_β hg
  let G : Cn n → ℂ := fun w ↦ g w / (1 - ⟪φ a, w⟫_ℂ) ^ ((2 * s / p : ℝ) : ℂ)
  have hpt : ∀ ξ : Sn n, ENNReal.ofReal (‖g (φ (r • (ξ : Cn n)))‖ ^ p /
        ‖1 - ⟪φ (r • (ξ : Cn n)), φ a⟫_ℂ‖ ^ (2 * s)) ≤
      ENNReal.ofReal (C_zhu * Complex.weightedBallNormConst n β) *
        ∫⁻ u, (ball (0 : Cn n) 1).indicator (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ β *
          ‖g w‖ ^ p / (‖1 - ⟪φ a, w⟫_ℂ‖ ^ (2 * s) * ‖1 - ⟪φ (r • (ξ : Cn n)), w⟫_ℂ‖ ^
            ((n : ℝ) + 1 + β)))) u ∂(μB n) := fun ξ ↦ by
    set z : Cn n := r • (ξ : Cn n); have hφz_mem := hφ.mapsTo (smul_sphere_mem_ball_suff hr ξ)
    have hφz_lt := mem_ball_zero_iff.mp hφz_mem
    let H : Cn n → ℂ := fun u ↦ G u / (1 - ⟪φ z, u⟫_ℂ) ^ (((n : ℝ) + 1 + α : ℝ) : ℂ)
    have hH_diff : DifferentiableOn ℂ H (ball 0 1) :=
      (hG_diff.mul fun _ hw ↦ (((differentiable_const 1).sub
        (innerSL ℂ (φ z)).differentiable).differentiableAt.cpow_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_inner_re_pos_suff hφz_lt
            (mem_ball_zero_iff.mp hw).le)))).differentiableWithinAt).congr
        fun u _ ↦ by dsimp [H, G]; rw [div_eq_mul_inv, ← Complex.cpow_neg]
    have hHu_eq : ∀ u ∈ ball (0 : Cn n) 1, ‖H u‖ ^ p = ‖g u‖ ^ p /
        (‖1 - ⟪φ a, u⟫_ℂ‖ ^ (2 * s) * ‖1 - ⟪φ z, u⟫_ℂ‖ ^ ((n : ℝ) + 1 + β)) := fun u hu ↦ by
      have hu_lt := mem_ball_zero_iff.mp hu; dsimp [H, G]
      rw [norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _),
        norm_div_one_sub_inner_cpow_rpow hp0 hφa_lt hu_lt (g u),
        norm_one_sub_inner_cpow_eq_suff hφz_lt hu_lt _, ← Real.rpow_mul (norm_nonneg _),
        show ((n : ℝ) + 1 + α) * p = (n : ℝ) + 1 + β by dsimp [α]; field_simp [hp0.ne']; ring,
        norm_one_sub_inner_symm u (φ a), div_div]
    have hH_rpow_int : Integrable (fun u ↦ ‖H u‖ ^ p) (Complex.weightedBallVolume n β) := by
      refine (hg_rpow_int.const_mul ((1 - ‖φ a‖) ^ (-(2 * s)) * (1 - ‖φ z‖) ^
        (-((n : ℝ) + 1 + β)))).mono' (Complex.weightedBallVolume_def n β ▸
        (aestronglyMeasurable_ball (hH_diff.continuousOn.norm.rpow_const fun _ _ ↦
          Or.inr hp0.le)).mono_ac (withDensity_absolutelyContinuous _ _)) ?_
      filter_upwards [ae_mem_ball_weightedBallVolume β] with u hu
      have hu_lt := (mem_ball_zero_iff.mp hu).le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hHu_eq u hu, div_eq_mul_inv,
        mul_inv, ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow_of_nonpos
        (sub_pos.mpr hφa_lt) (one_sub_norm_le_norm_one_sub_inner_suff hu_lt) (neg_nonpos.mpr
        (by positivity))) (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hφz_lt)
        (one_sub_norm_le_norm_one_sub_inner_suff hu_lt) (neg_nonpos.mpr (by linarith)))
        (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)) (Real.rpow_nonneg (norm_nonneg _) p)
    have hrep_le : ‖G (φ z)‖ ≤ ∫ u, ‖H u‖ ∂(Complex.weightedBallVolume n α) := by
      have h_int_eq : ∫ u, ‖G u / (1 - ⟪u, φ z⟫_ℂ) ^ (((n : ℝ) + 1 + α : ℝ) : ℂ)‖
          ∂(Complex.weightedBallVolume n α) = ∫ u, ‖H u‖ ∂(Complex.weightedBallVolume n α) := by
        refine integral_congr_ae ((ae_mem_ball_weightedBallVolume α).mono fun u hu ↦ ?_)
        have hu_lt := mem_ball_zero_iff.mp hu
        dsimp only [H]
        rw [norm_div, norm_div (G u), norm_one_sub_inner_cpow_eq_suff hu_lt hφz_lt _,
          norm_one_sub_inner_cpow_eq_suff hφz_lt hu_lt _, norm_one_sub_inner_symm u (φ z)]
      have h1 : ‖∫ u, G u / (1 - ⟪u, φ z⟫_ℂ) ^ (((n : ℝ) + 1 + α : ℝ) : ℂ)
            ∂(Complex.weightedBallVolume n α)‖ ≤
          ∫ u, ‖H u‖ ∂(Complex.weightedBallVolume n α) :=
        (norm_integral_le_integral_norm _).trans_eq h_int_eq
      change ‖(fun w ↦ g w / (1 - ⟪φ a, w⟫_ℂ) ^ ((2 * s / p : ℝ) : ℂ)) (φ z)‖ ≤ _
      rwa [hG_rep (φ z) hφz_mem]
    have h_enn : ENNReal.ofReal (‖g (φ z)‖ ^ p / ‖1 - ⟪φ z, φ a⟫_ℂ‖ ^ (2 * s)) ≤ ENNReal.ofReal
        C_zhu * ∫⁻ u, ENNReal.ofReal (‖H u‖ ^ p) ∂(Complex.weightedBallVolume n β) := by
      rw [← norm_div_one_sub_inner_cpow_rpow hp0 hφa_lt hφz_lt (g (φ z)),
        ← ofReal_integral_eq_lintegral_ofReal hH_rpow_int (ae_of_all _ fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) p), ← ENNReal.ofReal_mul hCzhu_pos.le]
      exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (norm_nonneg _) hrep_le hp0.le).trans
        (by simpa [α] using (hZhu hH_diff hH_rpow_int).2))
    refine h_enn.trans_eq ?_
    rw [Complex.lintegral_weightedBallVolume_eq]
    have h_inner_eq : ∫⁻ a_1, ENNReal.ofReal (Complex.weightedBallNormConst n β *
          (1 - ‖a_1‖ ^ 2) ^ β) * ENNReal.ofReal (‖H a_1‖ ^ p) ∂(μB n) =
        ENNReal.ofReal (Complex.weightedBallNormConst n β) *
          ∫⁻ u, (ball (0 : Cn n) 1).indicator (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ β *
            ‖g w‖ ^ p / (‖1 - ⟪φ a, w⟫_ℂ‖ ^ (2 * s) * ‖1 - ⟪φ z, w⟫_ℂ‖ ^ ((n : ℝ) + 1 + β))))
            u ∂(μB n) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ((Complex.ae_mem_ball_unitBallVolume n).mono fun u hu ↦ ?_)
      have h1u := (one_sub_norm_sq_pos_suff hu).le
      dsimp only
      rw [indicator_of_mem hu, ← ENNReal.ofReal_mul (mul_nonneg hcβ_pos.le
        (Real.rpow_nonneg h1u _)), ← ENNReal.ofReal_mul hcβ_pos.le, hHu_eq u hu]
      congr 1; ring
    rw [h_inner_eq, ← mul_assoc, ← ENNReal.ofReal_mul hCzhu_pos.le]
  exact (hpqs_tonelli_polar_bound hp0 hφ hr ha hg (by positivity) hpt hB_nn
    hB_ker hB_int).trans_eq (by ring)

/-- **Theorem 3.1(5)**: Under `q + s > 0`, `0 < s < n`, and
`β > (q + max s (p * n)) * min (1 / p) 1 - 1`, the kernel condition `(3.3)` implies boundedness
of `C_φ` on `H^{p,q,s}(B_n)`. -/
theorem theorem_3_1_part5 {n : ℕ} {p q s β : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hqs_pos : 0 < q + s)
    (hβ : (q + max s (p * (n : ℝ))) * min (1 / p) 1 - 1 < β)
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : IsHolomorphicSelfMap φ) (hker : HpqsKernelCondition s β φ) :
    IsBoundedCompOpOnHpqs p q s φ := by
  have _ : NeZero n := neZero_of_lt hs0 hsn; by_cases hp1 : 1 < p
  · set α₁ := (max β (q + s - 1) + min (p * (β + 1) - 1) (q + s + β)) / 2
    obtain ⟨C₁, hC₁, hslice⟩ := hpqs_slice_le_of_gt_one hp1 hs0 hsn hqs_pos hβ hφ hker
    have hφ0_lt := mem_ball_zero_iff.mp (hφ.mapsTo (mem_ball_self zero_lt_one))
    set M₀ : ℝ := (1 + ‖φ 0‖) / (1 - ‖φ 0‖)
    have hM₀ : 0 < M₀ := div_pos (by linarith [norm_nonneg (φ 0)]) (sub_pos.mpr hφ0_lt)
    refine isBoundedCompOpOnHpqs_of_slice_bound hp (mul_pos hC₁ (Real.rpow_pos_of_pos hM₀
      (α₁ - β))) hφ fun g hg r hr _ ha ↦ (hslice hM₀ hr ha hg fun ξ ↦ by
        simpa [norm_smul_sphere_eq hr.1 ξ] using Complex.one_sub_norm_sq_div_le_of_mapsTo_unitBall
          hφ.differentiableOn hφ.mapsTo (smul_sphere_mem_ball_suff hr ξ)).trans_eq (by ring)
  · have hp_le := le_of_not_gt hp1; obtain ⟨hqs_β, _, _⟩ := hpqs_le_one_exps hp hp_le hqs_pos hβ
    obtain ⟨C₀, hC₀, hslice⟩ := hpqs_slice_le_of_le_one hp hp_le hs0 hsn hqs_pos hβ hφ
    obtain ⟨C_ker, hCker_pos, hker_bd⟩ := hpqsKernelCondition_iff.mp hker
    obtain ⟨_, _, C_sw, hCsw_pos, hSW⟩ := Complex.shieldsWilliams_radial_integral_sq
      (a := β - q - s) (b := β + 1) (by linarith) (by linarith)
    refine isBoundedCompOpOnHpqs_of_slice_bound hp (by positivity : 0 < C₀ * C_ker * C_sw *
      2 ^ (q + s)) hφ fun g hg r hr a ha ↦ ?_
    obtain ⟨hB_nn, hB_ker, hB_int, h_int_sw⟩ := hpqs_shieldsWilliams_ker_slice hCker_pos hker_bd
      (γ := β) (q := q) (s := s) (by linarith) (by linarith) hr (hSW r hr).2 ha
    have hgn := lpqsNorm_nonneg p q s g; rw [show β - q - s - β = -(q + s) by ring] at h_int_sw
    have h1r_nn := Real.rpow_nonneg (one_sub_sq_pos hr).le (q + s)
    have hmul := mul_le_mul_of_nonneg_left (one_sub_sq_mul_inv_rpow_le hr hqs_pos.le)
      (show 0 ≤ C₀ * C_ker * C_sw * lpqsNorm p q s g ^ p by positivity)
    exact (((hslice hr ha hg hB_nn hB_ker hB_int).trans (mul_le_mul_of_nonneg_left h_int_sw
      (by positivity : 0 ≤ C₀ * lpqsNorm p q s g ^ p * (1 - r ^ 2) ^ (q + s)))).trans
      (Eq.trans_le (by ring) hmul)).trans_eq (by ring)

private lemma hpqs_part6_radial_split {n : ℕ} [NeZero n] {q s β C_ker δ r t_star : ℝ}
    (hqs_pos : 0 < q + s) (hqs_β : q + s - 1 < β) (hCker_pos : 0 < C_ker) (hδ_pos : 0 < δ)
    (hr_Ico : r ∈ Ico (0 : ℝ) 1) (htstar_pos : 0 < t_star) (htstar_lt : t_star < 1)
    (h1ts : 1 - t_star = (1 - r) / δ) {φ : Cn n → Cn n} (hφ : IsHolomorphicSelfMap φ)
    (hker_bd : ∀ a ∈ ball (0 : Cn n) 1, ∀ t ∈ Ico (0 : ℝ) 1, ∀ r ∈ Ico (0 : ℝ) 1, ∀ η : Sn n,
      ∫ ξ, hpqsKerIntegrand s β φ a t r η ξ ∂(μS n) ≤ C_ker / (1 - t * r) ^ (β + 1))
    (h_gap : ∀ ξ : Sn n, 1 - t_star < 1 - ‖φ (r • (ξ : Cn n))‖ ^ 2)
    {a : Cn n} (ha : a ∈ ball 0 1) :
    let M_t : ℝ := max 1 ((2 : ℝ) ^ (β - q - s))
    let C_hi : ℝ := 3 ^ ((n : ℝ) + 1 + β) * C_ker / (1 - r * t_star) ^ (β + 1)
    let B : ℝ → ℝ := fun t ↦ if t < t_star then C_ker / (1 - t) ^ (β + 1) else C_hi
    (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ B t) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, ∀ η : Sn n,
      ∫ ξ, hpqsKerIntegrand s β φ a t r η ξ ∂(μS n) ≤ B t) ∧
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (β - q - s) * B t) (Ioo 0 1) volume ∧
    (1 - r ^ 2) ^ (q + s) * ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (β - q - s) * B t ≤
      2 ^ (q + s) * M_t * C_ker *
        (1 / (q + s) + 3 ^ ((n : ℝ) + 1 + β) / (β - q - s + 1)) * δ ^ (q + s) := by
  intro M_t C_hi B; have hβ_gt : -1 < β := (by linarith); have h1r_pos := sub_pos.mpr hr_Ico.2
  have h1ts_pos := sub_pos.mpr htstar_lt; have hMt_pos : 0 < M_t := lt_max_of_lt_left one_pos
  have : 0 < 1 - r * t_star := by nlinarith [hr_Ico.1, hr_Ico.2, htstar_pos, htstar_lt]
  have hChi_nn : 0 ≤ C_hi := by dsimp [C_hi]; positivity
  have h1φa := one_sub_norm_sq_pos_suff (hφ.mapsTo ha)
  have h1a := (one_sub_norm_sq_pos_suff ha).le; have ha_lt := (mem_ball_zero_iff.mp ha).le
  have hB_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ B t := fun t ht ↦ by
    dsimp [B]; split_ifs; exacts [div_nonneg hCker_pos.le (Real.rpow_nonneg
      (sub_pos.mpr ht.2).le _), hChi_nn]
  have hB_ker : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ η : Sn n,
      ∫ ξ, hpqsKerIntegrand s β φ a t r η ξ ∂(μS n) ≤ B t := fun t ht η ↦ by
    dsimp [B]; split_ifs with hlt
    · have h1t := sub_pos.mpr ht.2
      exact (hker_bd a ha t ⟨ht.1.le, ht.2⟩ r hr_Ico η).trans (div_le_div_of_nonneg_left
        hCker_pos.le (Real.rpow_pos_of_pos h1t _)
        (Real.rpow_le_rpow h1t.le (by nlinarith [ht.1, hr_Ico.2]) (by linarith)))
    · have htri : ∀ ξ : Sn n, ‖1 - ⟪φ (r • (ξ : Cn n)), t_star • (η : Cn n)⟫_ℂ‖ ≤
          3 * ‖1 - ⟪φ (r • (ξ : Cn n)), t • (η : Cn n)⟫_ℂ‖ := fun ξ ↦ by
        have h_gap_3 := one_sub_norm_sq_le_two_inner (x := φ (r • (ξ : Cn n)))
          (y := t • (η : Cn n)) (by rw [norm_smul_sphere_eq ht.1.le η]; exact ht.2.le)
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (φ (r • (ξ : Cn n)))
          (((t - t_star : ℝ) : ℂ) • (η : Cn n))
        rw [norm_smul, Complex.norm_real, norm_eq_of_mem_sphere η, mul_one,
          Real.norm_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))] at hcs
        have hφ_lt := mem_ball_zero_iff.mp (hφ.mapsTo (smul_sphere_mem_ball_suff hr_Ico ξ))
        exact ((show 1 - ⟪φ (r • (ξ : Cn n)), t_star • (η : Cn n)⟫_ℂ =
          (1 - ⟪φ (r • (ξ : Cn n)), t • (η : Cn n)⟫_ℂ) + ⟪φ (r • (ξ : Cn n)),
            ((t - t_star : ℝ) : ℂ) • (η : Cn n)⟫_ℂ by
          simp only [← Complex.coe_smul, inner_smul_right]; push_cast; ring) ▸
          norm_add_le _ _).trans (by nlinarith [ht.2, h_gap ξ])
      have hpt : ∀ ξ : Sn n, hpqsKerIntegrand s β φ a t r η ξ ≤
          3 ^ ((n : ℝ) + 1 + β) * hpqsKerIntegrand s β φ a t_star r η ξ := fun ξ ↦ by
        have hφ_lt := mem_ball_zero_iff.mp (hφ.mapsTo (smul_sphere_mem_ball_suff hr_Ico ξ))
        have h2 (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) := norm_one_sub_inner_pos_suff hφ_lt
          (by rw [norm_smul_sphere_eq hu.1]; exact hu.2.le : ‖u • (η : Cn n)‖ ≤ 1)
        have _ := h2 t ⟨ht.1.le, ht.2⟩; have _ := h2 t_star ⟨htstar_pos.le, htstar_lt⟩
        have _ := norm_one_sub_inner_pos_suff (mem_ball_zero_iff.mp
          (smul_sphere_mem_ball_suff hr_Ico ξ)) ha_lt
        have hpow := (Real.rpow_le_rpow (norm_nonneg _) (htri ξ) (show (0 : ℝ) ≤ (n : ℝ) + 1 + β
          by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq (Real.mul_rpow (by norm_num)
            (norm_nonneg _))
        dsimp [hpqsKerIntegrand]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity)
          (by positivity)]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          hpow (by positivity)) (by positivity)) (by positivity)).trans_eq (by ring)
      refine ((integral_mono (integrable_hpqsKerIntegrand hφ ha ⟨ht.1.le, ht.2⟩ hr_Ico η)
        ((integrable_hpqsKerIntegrand hφ ha ⟨htstar_pos.le, htstar_lt⟩ hr_Ico η).const_mul _)
        hpt).trans_eq (integral_const_mul _ _)).trans ((mul_le_mul_of_nonneg_left
        (hker_bd a ha t_star ⟨htstar_pos.le, htstar_lt⟩ r hr_Ico η) (by positivity)).trans_eq
        (by dsimp [C_hi]; rw [mul_comm t_star r]; ring))
  have hint_base : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (β - q - s)) (Ioo 0 1) volume := by
    simpa using integrableOn_Ioo_shieldsWilliams_sq (a := β - q - s) (b := β - q - s + 2)
      (ρ := 0) (by linarith) (by linarith) ⟨le_rfl, zero_lt_one⟩
  have hB_int : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (β - q - s) * B t) (Ioo 0 1) volume := by
    refine (hint_base.const_mul (C_ker / (1 - t_star) ^ (β + 1) + C_hi)).mono'
      (hint_base.aestronglyMeasurable.mul (Measurable.ite measurableSet_Iio
        (measurable_const.div ((measurable_const.sub measurable_id).pow_const _))
        measurable_const).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h_nn := Real.rpow_nonneg (one_sub_sq_pos ⟨ht.1.le, ht.2⟩).le (β - q - s)
    rw [Real.norm_of_nonneg (mul_nonneg h_nn (hB_nn t ht)), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ h_nn; dsimp [B]; split_ifs with hlt
    · linarith [div_le_div_of_nonneg_left hCker_pos.le (Real.rpow_pos_of_pos h1ts_pos (β + 1))
        (Real.rpow_le_rpow h1ts_pos.le (show 1 - t_star ≤ 1 - t by linarith) (by linarith))]
    · linarith [show 0 ≤ C_ker / (1 - t_star) ^ (β + 1) by positivity]
  refine ⟨hB_nn, hB_ker, hB_int, ?_⟩
  let g₁ : ℝ → ℝ := fun t ↦ M_t * C_ker * (1 - t) ^ (-(q + s + 1))
  let g₂ : ℝ → ℝ := fun t ↦ M_t * C_hi * (1 - t) ^ (β - q - s)
  have hg₁_int : IntegrableOn g₁ (Ioo 0 t_star) volume :=
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun _ ht ↦
      Or.inl (by dsimp; linarith [ht.2, htstar_lt])) : ContinuousOn g₁
      (Icc 0 t_star)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h_int_g1 : ∫ t in Ioo (0 : ℝ) t_star, g₁ t ≤
      M_t * C_ker / (q + s) * (δ / (1 - r)) ^ (q + s) := by
    dsimp [g₁]; rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le htstar_pos.le, intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ u ^ (-(q + s + 1))) 1, sub_zero, integral_rpow (Or.inr ⟨by linarith,
          fun hm ↦ by rw [uIcc_of_le (by linarith [htstar_pos] : 1 - t_star ≤ 1)] at hm; linarith
            [hm.1]⟩), Real.one_rpow, show -(q + s + 1) + 1 = -(q + s) by ring, h1ts,
      Real.rpow_neg (div_pos h1r_pos hδ_pos).le, ← Real.inv_rpow (div_pos h1r_pos hδ_pos).le,
      inv_div, show (1 - (δ / (1 - r)) ^ (q + s)) / (-(q + s)) =
        ((δ / (1 - r)) ^ (q + s) - 1) / (q + s) by field_simp [hqs_pos.ne']; ring]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one)
      hqs_pos.le) (mul_nonneg hMt_pos.le hCker_pos.le)).trans_eq (by ring)
  have hChi_bd : C_hi ≤ 3 ^ ((n : ℝ) + 1 + β) * C_ker * (δ / (1 - r)) ^ (β + 1) :=
    (div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hCker_pos.le)
      (Real.rpow_pos_of_pos h1ts_pos _) (Real.rpow_le_rpow h1ts_pos.le
        (by nlinarith [htstar_pos, hr_Ico.2]) (by linarith))).trans_eq (by
      rw [h1ts, div_eq_mul_inv, ← Real.inv_rpow (div_pos h1r_pos hδ_pos).le, inv_div])
  have h2_on : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (β - q - s)) (Ico t_star 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le htstar_lt.le).mp (by
      simpa only [sub_sub_cancel, sub_zero] using ((intervalIntegral.intervalIntegrable_rpow'
        (by linarith) : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - q - s)) volume 0
        (1 - t_star)).comp_sub_left 1).symm)
  have h_int_g2 : ∫ t in Ico t_star 1, g₂ t ≤
      M_t * (3 ^ ((n : ℝ) + 1 + β) * C_ker) / (β - q - s + 1) * (δ / (1 - r)) ^ (q + s) := by
    have hpos := div_pos hδ_pos h1r_pos; dsimp [g₂]
    rw [integral_const_mul, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le htstar_lt.le, intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ u ^ (β - q - s)) 1, sub_self, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hChi_bd hMt_pos.le)
      (div_nonneg (Real.rpow_nonneg h1ts_pos.le _) (by linarith))).trans_eq ?_
    rw [← show (δ / (1 - r)) ^ (β + 1) * (1 - t_star) ^ (β - q - s + 1) = (δ / (1 - r)) ^ (q + s)
      from (by rw [h1ts, ← inv_div δ (1 - r), Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le,
        ← Real.rpow_add hpos]; congr 1; ring)]; ring
  have h_split_int : ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (β - q - s) * B t ≤
      (∫ t in Ioo (0 : ℝ) t_star, g₁ t) + ∫ t in Ico t_star 1, g₂ t := by
    rw [← Ioo_union_Ico_eq_Ioo htstar_pos htstar_lt.le, setIntegral_union (disjoint_left.mpr fun _
      (h1 : _ ∈ Ioo (0 : ℝ) t_star) (h2 : _ ∈ Ico t_star 1) ↦ not_le.mpr h1.2 h2.1)
      measurableSet_Ico (hB_int.mono_set (Ioo_subset_Ioo_right htstar_lt.le))
      (hB_int.mono_set (Ico_subset_Ioo_left htstar_pos))]
    refine add_le_add (setIntegral_mono_on (hB_int.mono_set (Ioo_subset_Ioo_right htstar_lt.le))
      hg₁_int measurableSet_Ioo fun t ht ↦ ?_) (setIntegral_mono_on (hB_int.mono_set
      (Ico_subset_Ioo_left htstar_pos)) (h2_on.const_mul (M_t * C_hi)) measurableSet_Ico
      fun t ht ↦ ?_)
    · have h1t := sub_pos.mpr (ht.2.trans htstar_lt); dsimp [B]; simp only [ht.2, ↓reduceIte]
      refine (mul_le_mul_of_nonneg_right (one_sub_sq_rpow_le_const_mul (a := β - q - s)
        ⟨ht.1, ht.2.trans htstar_lt⟩) (by positivity)).trans_eq ?_
      dsimp [g₁]; rw [div_eq_mul_inv, ← Real.rpow_neg h1t.le, mul_mul_mul_comm,
        ← Real.rpow_add h1t]; congr 2; ring
    · dsimp [B]; simp only [not_lt.mpr ht.1, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_right (one_sub_sq_rpow_le_const_mul (a := β - q - s)
        ⟨htstar_pos.trans_le ht.1, ht.2⟩) hChi_nn).trans_eq (by dsimp [g₂]; ring)
  have h_mul_r : (1 - r ^ 2) ^ (q + s) * (δ / (1 - r)) ^ (q + s) ≤ (2 * δ) ^ (q + s) := by
    rw [div_eq_mul_inv, Real.mul_rpow hδ_pos.le (inv_nonneg.mpr h1r_pos.le),
      Real.inv_rpow h1r_pos.le, ← Real.rpow_neg h1r_pos.le, mul_comm (δ ^ (q + s)), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (one_sub_sq_mul_inv_rpow_le hr_Ico hqs_pos.le)
      (Real.rpow_nonneg hδ_pos.le _)).trans_eq (Real.mul_rpow zero_le_two hδ_pos.le).symm
  have hR_nn : 0 ≤ M_t * C_ker * (1 / (q + s) + 3 ^ ((n : ℝ) + 1 + β) / (β - q - s + 1)) := by
    have : 0 < β - q - s + 1 := (by linarith); positivity
  refine ((mul_le_mul_of_nonneg_left (h_split_int.trans (add_le_add h_int_g1 h_int_g2))
    (Real.rpow_nonneg (one_sub_sq_pos hr_Ico).le (q + s))).trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right h_mul_r hR_nn))).trans_eq ?_
  rw [Real.mul_rpow zero_le_two hδ_pos.le]; ring

/-- **Theorem 3.1(6), `(←)` direction**: Under `q + s > 0`, `0 < s < n`, and
`β > (q + max s (p * n)) * min (1 / p) 1 - 1`, if `(3.3)` and the boundary condition `(3.1)` both
hold, then `C_φ` is compact on `H^{p,q,s}(B_n)`. -/
theorem theorem_3_1_part6_sufficient {n : ℕ} {p q s β : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hqs_pos : 0 < q + s)
    (hβ : (q + max s (p * (n : ℝ))) * min (1 / p) 1 - 1 < β)
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : IsHolomorphicSelfMap φ)
    (hker : HpqsKernelCondition s β φ) (hcb : CompactBoundaryCondition φ) :
    IsCompactCompOpOnHpqs p q s φ := by
  have _ : NeZero n := neZero_of_lt hs0 hsn; have hqn : 0 ≤ q + (n : ℝ) := (by linarith)
  refine isCompactCompOpOnHpqs_of_tendsto hp hs0.le
    (theorem_3_1_part5 hp hs0 hsn hqs_pos hβ hφ hker) fun h hh_mem hh_norm hloc ↦ ?_
  rw [Metric.tendsto_atTop]; intro ε hε; set ε' : ℝ := (ε / 2) ^ p
  have hε' : 0 < ε' := Real.rpow_pos_of_pos (by positivity) p
  obtain ⟨C_sup, hCsup_pos, hsup⟩ :=
    hpqs_slice_weight_sup_bound (n := n) (q := q) hs0.le hqs_pos.le hqn
  have h_bd_setup : ∀ C_bd e : ℝ, 0 < C_bd → 0 < e → ∃ δ > 0, ∃ ρ₀ ∈ Ico (0 : ℝ) 1,
      C_bd * δ ^ e ≤ ε' ∧ ∀ r ∈ Ioo (max (1 / 2) ρ₀) 1, r ∈ Ico (0 : ℝ) 1 ∧
        ∀ ξ : Sn n, (1 - r ^ 2) / (1 - ‖φ (r • (ξ : Cn n))‖ ^ 2) < δ := by
    intro C_bd e hCbd he; set δ := min (1 / 4) ((ε' / (2 * C_bd)) ^ (1 / e))
    have hδ : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    obtain ⟨ρ₀, hρ₀, hcb_ρ₀⟩ := (compactBoundaryCondition_iff.mp hcb) δ hδ
    refine ⟨δ, hδ, ρ₀, hρ₀, mul_min_rpow_le hCbd he hε' (by norm_num), fun r hr ↦ ?_⟩
    have hrI : r ∈ Ico (0 : ℝ) 1 := ⟨by linarith [le_max_left (1 / 2 : ℝ) ρ₀, hr.1], hr.2⟩
    refine ⟨hrI, fun ξ ↦ ?_⟩
    simpa [norm_smul_sphere_eq hrI.1 ξ] using hcb_ρ₀ (r • (ξ : Cn n))
      (smul_sphere_mem_ball_suff hrI ξ)
      (lt_of_le_of_lt (le_max_right _ _) (norm_smul_sphere_eq hrI.1 ξ ▸ hr.1))
  have h_core : ∃ ρ ∈ Ico (1 / 2 : ℝ) 1, ∀ k : ℕ, ∀ r ∈ Ioo ρ 1, ∀ a ∈ ball (0 : Cn n) 1,
      (1 - r ^ 2) ^ q * ∫ ξ, ‖compOp φ (h k) (r • (ξ : Cn n))‖ ^ p *
          (1 - ‖ballAut a (r • (ξ : Cn n))‖ ^ 2) ^ s ∂(μS n) ≤ ε' := by
    by_cases hp1 : 1 < p
    · set α₁ := (max β (q + s - 1) + min (p * (β + 1) - 1) (q + s + β)) / 2
      obtain ⟨C₁, hC₁, hslice⟩ := hpqs_slice_le_of_gt_one hp1 hs0 hsn hqs_pos hβ hφ hker
      obtain ⟨_, hα_lt_α₁, _, _, _⟩ := hpqs_gt_one_exps hp1 hs0 hsn hqs_pos hβ
      obtain ⟨δ, hδ_pos, ρ₀, hρ₀, hε_le, hcb_r⟩ :=
        h_bd_setup C₁ (α₁ - β) hC₁ (sub_pos.mpr hα_lt_α₁)
      exact ⟨max (1 / 2) ρ₀, ⟨le_max_left _ _, max_lt (by norm_num) hρ₀.2⟩, fun k r hr a ha ↦
        ((hslice hδ_pos (hcb_r r hr).1 ha (hh_mem k) fun ξ ↦ ((hcb_r r hr).2 ξ).le).trans
          (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (lpqsNorm_nonneg p q s _) (hh_norm k)
            hp.le).trans_eq (Real.one_rpow p)) (by positivity))).trans
          ((mul_one _).trans_le hε_le)⟩
    · have hp_le := le_of_not_gt hp1; obtain ⟨hqs_β, _, _⟩ := hpqs_le_one_exps hp hp_le hqs_pos hβ
      obtain ⟨C₀, hC₀, hslice⟩ := hpqs_slice_le_of_le_one hp hp_le hs0 hsn hqs_pos hβ hφ
      obtain ⟨C_ker, hCker_pos, hker_bd⟩ := hpqsKernelCondition_iff.mp hker
      set M_t : ℝ := max 1 ((2 : ℝ) ^ (β - q - s))
      set C_tail : ℝ := C₀ * 2 ^ (q + s) * M_t * C_ker *
        (1 / (q + s) + 3 ^ ((n : ℝ) + 1 + β) / (β - q - s + 1))
      have : 0 < M_t := lt_max_of_lt_left one_pos; have : 0 < β - q - s + 1 := (by linarith)
      obtain ⟨δ, hδ_pos, ρ₀, hρ₀, hε_le, hcb_r⟩ := h_bd_setup C_tail (q + s)
        (by dsimp [C_tail]; positivity) hqs_pos
      refine ⟨max (1 / 2) ρ₀, ⟨le_max_left _ _, max_lt (by norm_num) hρ₀.2⟩, fun k r hr a ha ↦ ?_⟩
      obtain ⟨hr_Ico, hcb_rξ⟩ := hcb_r r hr; have h1r_pos := sub_pos.mpr hr.2
      have hr_half : (1 / 2 : ℝ) < r := (le_max_left (1 / 2 : ℝ) ρ₀).trans_lt hr.1
      have h_sub_lt : (1 - r) / δ < 2 / 3 := by
        have hξ₀ : Sn n := ⟨EuclideanSpace.single 0 1, by simp⟩
        have h1φ := one_sub_norm_sq_pos_suff (hφ.mapsTo (smul_sphere_mem_ball_suff hr_Ico hξ₀))
        have := (div_lt_iff₀ h1φ).mp (hcb_rξ hξ₀); rw [div_lt_iff₀ hδ_pos]
        nlinarith [sq_nonneg ‖φ (r • (hξ₀ : Cn n))‖]
      set t_star : ℝ := 1 - (1 - r) / δ
      have h1ts : 1 - t_star = (1 - r) / δ := by dsimp [t_star]; ring
      have h_gap : ∀ ξ : Sn n, 1 - t_star < 1 - ‖φ (r • (ξ : Cn n))‖ ^ 2 := fun ξ ↦ by
        have h1φ := one_sub_norm_sq_pos_suff (hφ.mapsTo (smul_sphere_mem_ball_suff hr_Ico ξ))
        have := (div_lt_iff₀ h1φ).mp (hcb_rξ ξ); rw [h1ts, div_lt_iff₀ hδ_pos]
        nlinarith [hr_half, hr.2]
      obtain ⟨hB_nn, hB_ker, hB_int, hrad_bd⟩ := hpqs_part6_radial_split hqs_pos hqs_β hCker_pos
        hδ_pos hr_Ico (by dsimp [t_star]; linarith) (by
          dsimp [t_star]; linarith [div_pos h1r_pos hδ_pos]) h1ts hφ hker_bd h_gap ha
      have h1r_nn := Real.rpow_nonneg (one_sub_sq_pos hr_Ico).le (q + s)
      have hint_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (β - q - s) * _ :=
        setIntegral_nonneg measurableSet_Ioo fun t ht ↦
          mul_nonneg (Real.rpow_nonneg (one_sub_sq_pos ⟨ht.1.le, ht.2⟩).le _) (hB_nn t ht)
      refine ((((hslice hr_Ico ha (hh_mem k) hB_nn hB_ker hB_int).trans_eq (by ring)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (lpqsNorm_nonneg p q s _)
          (hh_norm k) hp.le).trans_eq (Real.one_rpow p)) hC₀.le) hrad_bd (mul_nonneg h1r_nn
          hint_nn) (mul_nonneg hC₀.le zero_le_one))).trans_eq (by dsimp [C_tail]; ring)).trans
        hε_le
  obtain ⟨ρ, hρ, h_tail⟩ := h_core
  have hK_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc
    (φ '' closedBall 0 ρ) (fun _ ⟨_, hw, h⟩ ↦ h ▸ hφ.mapsTo (closedBall_subset_ball hρ.2 hw))
    ((isCompact_closedBall 0 ρ).image_of_continuousOn
      (hφ.continuousOn.mono (closedBall_subset_ball hρ.2)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hK_unif)
    ((ε' / C_sup) ^ (1 / p)) (Real.rpow_pos_of_pos (by positivity) _))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hcomp_diff := hφ.compOp_differentiableOn (memHpqsSpace_iff.mp (hh_mem k)).1
  have h_enorm_bd : lpqsENorm p q s (compOp φ (h k)) ≤ ENNReal.ofReal (ε / 2) := by
    refine lpqsENorm_le_of_forall_slice_le hp (by positivity) hcomp_diff.continuousOn
      fun r hr a ha ↦ ?_
    rw [show (ε / 2) ^ p = ε' from rfl]; by_cases hr_le : r ≤ ρ
    · have h_pow : ∀ ξ : Sn n, ‖compOp φ (h k) (r • (ξ : Cn n))‖ ^ p ≤ ε' / C_sup := fun ξ ↦ by
        have h_lt := hN k hk _ ⟨_, by
          rw [mem_closedBall_zero_iff, norm_smul_sphere_eq hr.1 ξ]; exact hr_le, rfl⟩
        rw [Pi.zero_apply, dist_zero_left, ← compOp_apply φ (h k)] at h_lt
        have h1 := Real.rpow_le_rpow (norm_nonneg _) h_lt.le hp.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at h1
      have h_int_mono := (integral_mono (integrable_hpqs_slice hp s hr ha hcomp_diff.continuousOn)
        ((by simpa using integrable_hpqs_slice hp s hr ha (continuousOn_const (c := (1 : ℂ))) :
            Integrable (fun ξ : Sn n ↦ (1 - ‖ballAut a (r • (ξ : Cn n))‖ ^ 2) ^ s)
              (μS n)).const_mul (ε' / C_sup)) fun ξ ↦ mul_le_mul_of_nonneg_right (h_pow ξ)
          (Real.rpow_nonneg (one_sub_norm_sq_pos_suff (Complex.mapsTo_ballAutomorphism ha
            (smul_sphere_mem_ball_suff hr ξ))).le s)).trans_eq (integral_const_mul _ _)
      exact (((mul_le_mul_of_nonneg_left h_int_mono (Real.rpow_nonneg (one_sub_sq_pos hr).le
        q)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (hsup r hr a ha)
        (by positivity))).trans_eq (div_mul_cancel₀ ε' hCsup_pos.ne')
    · exact h_tail k r ⟨not_le.mp hr_le, hr.2⟩ a ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lpqsNorm_nonneg p q s _), lpqsNorm_def]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enorm_bd).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans_lt (half_lt_self hε)

/-- **Theorem 3.1(6)**: Under `q + s > 0`, `0 < s < n`, and
`β > (q + max s (p * n)) * min (1 / p) 1 - 1`, whenever `(3.3)` holds, `C_φ` is compact on
`H^{p,q,s}(B_n)` if and only if the boundary condition `(3.1)` holds. -/
theorem theorem_3_1_part6 {n : ℕ} {p q s β : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hqs_pos : 0 < q + s)
    (hβ : (q + max s (p * (n : ℝ))) * min (1 / p) 1 - 1 < β)
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : IsHolomorphicSelfMap φ) (hker : HpqsKernelCondition s β φ) :
    IsCompactCompOpOnHpqs p q s φ ↔ CompactBoundaryCondition φ :=
  ⟨fun hcomp ↦ theorem_3_1_part2 hp hs0 hsn hqs_pos.le (by linarith) hφ hcomp,
    fun hcb ↦ theorem_3_1_part6_sufficient hp hs0 hsn hqs_pos hβ hφ hker hcb⟩

end KernelSufficiency

end Papers.arxiv_2505_08661
