module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.IntervalComparison

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Parameter Variation, Monotonicity, and Fixed-Point Boundary Operator

This module formalizes Sections 4.1–4.2 of `arXiv:2501.11652v2` for general order `n ≥ 1`:
parameter-variation integral identities derived directly from linear boundary value problems on
`[-T, T]` (with first-order `n = 1` specializations in `FirstOrderComparison.lean` and general
intervals `[a, b]` exported via `IntervalComparison.lean`), strict monotonicity and sign separation
in `M⁰` and `m⁰` (Propositions 4.1–4.2), and the fixed-point boundary operators `\overline{T}_m`
and `\overline{T}_m^0` together with critical-point derivative identities and the guarded infimum
characterization.

## Main declarations

- `Papers.arxiv_2501_11652.IsGeneralNonlocalBVPSol`, `IsGeneralParamBVPSystem`,
  `operator_eq_of_isGeneralParamBVPSystem`, `greenKernel_general_param_variation_ae`,
  `greenKernel_param_variation_ae`, `greenKernel_param_variation_of_continuousAt`,
  `greenKernel_param_variation_of_tendsto_right`: general `n`-th order BVP systems on `[-T, T]`
  and parameter-variation identities.
- `Papers.arxiv_2501_11652.greenKernel_strictAnti_in_M_of_pos`,
  `greenKernel_strictAnti_in_M_of_neg`, `param_lt_of_greenKernel_neg_pos_M` (+ `on_Ioo` versions
  and `m`-analogues): general `n`-th order monotonicity and sign-separation propositions
  (`\label{decrece1}` and the `m`-analogue proposition).
- `Papers.arxiv_2501_11652.fixedPointOp`, `fixedPointOpZero`,
  `param_eq_of_isGeneralParamBVPSystem`, `fixedPointOp_eq_of_zero`, `fixedPointOp_indep_of_zero`,
  `param_eq_fixedPointOpZero_sub`, `hasDerivAt_fixedPointOpZero_fst_zero`,
  `hasDerivAt_fixedPointOpZero_snd_zero`, `isGLB_fixedPoint_guarded`,
  `isGLB_fixedPoint_guarded_inf`: general `n`-th order fixed-point boundary operators
  (`\label{opfixo}`,
  guarded `\label{igualdadM}`), and critical-point identities (for `M₀`; the `m₀` case in `.tex`
  lines 784–797 is analogous).

## Source correspondence

Formalized from `arXiv:2501.11652v2` (`Artigo-reflection-piecewise-periodico-v2.tex`), Sections
4.1–4.2 (compiled lines 489–805) and Remark 4.4 (lines 830–832, via `IntervalComparison.lean`):
`\label{pp5}`, Propositions 4.1 and 4.2, guarded `\label{igualdadM}`, and
critical-point derivative identities.

## Formalization Notes

In `\label{igualdadM}` (lines 705–713), omitting the guard `M > \overline{M}` makes the unguarded
infimum fall strictly below the positive-region threshold `M₀`: guarded here in
`isGLB_fixedPoint_guarded` and disproved without the guard in `ComparisonApplications.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped Function

namespace Papers.arxiv_2501_11652

public section

/-! ### Auxiliary integrability and Fubini helpers on `[a, b]` and `[-T, T]` -/

private theorem intervalIntegrable_of_integrableOn_Icc_ab {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf

private theorem intervalIntegrable_of_integrableOn_Icc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-T) T)) : IntervalIntegrable f volume (-T) T :=
  intervalIntegrable_of_integrableOn_Icc_ab (by linarith) hf

private theorem integrableOn_of_bdd_aeMeas_ab {a b : ℝ} {K : ℝ → ℝ}
    (hK_bdd : ∃ C : ℝ, ∀ s ∈ Icc a b, |K s| ≤ C)
    (hK_meas : AEStronglyMeasurable K (volume.restrict (Icc a b))) :
    IntegrableOn K (Icc a b) := by
  rcases hK_bdd with ⟨C, hC⟩
  refine Integrable.mono' (integrableOn_const (C := max C 0) measure_Icc_lt_top.ne) hK_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs]; exact (hC s hs).trans (le_max_left C 0)

private theorem integrableOn_truncZero_comp_ab {a b : ℝ} {f : ℝ → ℝ} :
    IntegrableOn (fun s ↦ f (truncZero s)) (Icc a b) := by
  let T : ℝ := max (-a) b
  have hsub : Icc a b ⊆ Icc (-T) T := fun s hs ↦
    ⟨by linarith [le_max_left (-a) b, hs.1], by linarith [le_max_right (-a) b, hs.2]⟩
  have hT : IntegrableOn (fun s ↦ f (truncZero s)) (Icc (-T) T) := by
    rw [← iUnion_pieceInterval_eq_Icc T, integrableOn_finite_iUnion]; intro k
    exact (integrableOn_const (C := f k.1) ((measure_mono
      (pieceInterval_subset_Icc T k.1)).trans_lt measure_Icc_lt_top).ne).congr_fun
        (fun s hs ↦ by simp [hs.2]) (measurableSet_pieceInterval T k.1)
  exact hT.mono_set hsub

private theorem fubini_swap_Icc_ab {a b : ℝ} (hab : a ≤ b) {K : ℝ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hK_bdd : ∃ C : ℝ, ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, |K r s| ≤ C)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))))
    (hσ : IntegrableOn σ (Icc a b)) :
    ∫ r in a..b, (∫ s in a..b, K r s * σ s) =
      ∫ s in a..b, (∫ r in a..b, K r s) * σ s := by
  let μ := volume.restrict (Icc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hprod_int : Integrable (Function.uncurry fun r s ↦ K r s * σ s) (μ.prod μ) := by
    rcases hK_bdd with ⟨C, hC⟩
    refine Integrable.mono' ((hσ.norm.comp_snd μ).const_mul (max C 0))
      (hK_meas.mul hσ.1.comp_snd) ?_
    have hmem : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [hmem] with p ⟨hp1, hp2⟩
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hC p.1 hp1 p.2 hp2).trans (le_max_left C 0)) (abs_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap hprod_int
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  change ∫ r, (∫ s, K r s * σ s ∂μ) ∂μ = ∫ s, (∫ r, K r s ∂μ) * σ s ∂μ
  rw [hswap]; exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ integral_mul_const _ _)

private theorem integrableOn_inner_of_bdd_ab {a b : ℝ} {K : ℝ → ℝ → ℝ}
    (hK_bdd : ∃ C : ℝ, ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, |K r s| ≤ C)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))) :
    IntegrableOn (fun s ↦ ∫ r in a..b, K r s) (Icc a b) := by
  by_cases hab : a ≤ b
  · let μ := volume.restrict (Icc a b)
    have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
      rcases hK_bdd with ⟨C, hC⟩
      refine Integrable.mono' (integrable_const (max C 0)) hK_meas ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p ⟨hp1, hp2⟩
      rw [Real.norm_eq_abs]; exact (hC p.1 hp1 p.2 hp2).trans (le_max_left C 0)
    have heq : (fun s ↦ ∫ r in a..b, K r s) = fun s ↦ ∫ r, Function.uncurry K (r, s) ∂μ := by
      ext s; rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]; rfl
    rw [heq]; exact hK_int.integral_prod_right
  · push Not at hab; rw [Icc_eq_empty hab.not_ge]; exact integrableOn_empty

private theorem ae_eq_of_forall_integral_mul_eq_ab {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (heq : ∀ σ : ℝ → ℝ, IntegrableOn σ (Icc a b) →
      ∫ s in a..b, f s * σ s = ∫ s in a..b, g s * σ s) :
    f =ᵐ[volume.restrict (Icc a b)] g := by
  let μ := volume.restrict (Icc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun E _ _ ↦ hf.integrableOn) (fun E _ _ ↦ hg.integrableOn) ?_
  intro E hE _
  let σ : ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hσ : IntegrableOn σ (Icc a b) :=
    (integrableOn_const (by simp : volume (Icc a b) ≠ ⊤)).indicator hE
  have h1 := heq σ hσ
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h1
  have hmul : ∀ φ : ℝ → ℝ, (fun s ↦ φ s * σ s) = E.indicator φ := fun φ ↦ by
    ext s; by_cases hs : s ∈ E <;> simp [σ, hs]
  rw [hmul f, hmul g, setIntegral_indicator hE, setIntegral_indicator hE] at h1
  have hset : ∀ φ : ℝ → ℝ, ∫ x in E, φ x ∂μ = ∫ x in Icc a b ∩ E, φ x := fun φ ↦ by
    rw [Measure.restrict_restrict hE, Set.inter_comm]
  rw [hset f, hset g]; exact h1

private theorem intervalIntegrable_inner_mul_sigma_ab {a b : ℝ} (hab : a ≤ b) {K σ : ℝ → ℝ}
    {C c : ℝ} (hc_int : IntegrableOn K (Icc a b)) (hK_bound : ∀ s ∈ Icc a b, |K s| ≤ C)
    (hσ : IntegrableOn σ (Icc a b)) :
    IntervalIntegrable (fun s ↦ (c * K s) * σ s) volume a b := by
  have hint : IntegrableOn (fun s ↦ (c * K s) * σ s) (Icc a b) := by
    refine Integrable.mono' (hσ.norm.const_mul (|c| * max C 0))
      ((hc_int.1.const_mul c).mul hσ.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |c| * |K s| ≤ |c| * max C 0 :=
      mul_le_mul_of_nonneg_left ((hK_bound s hs).trans (le_max_left _ _)) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  exact intervalIntegrable_of_integrableOn_Icc_ab hab hint

private theorem integrableOn_product_of_sys_bdd_ab {a b : ℝ} {K₁ K₀ : ℝ → ℝ}
    {C₁ C₀ : ℝ} (hK₁_meas : AEStronglyMeasurable K₁ (volume.restrict (Icc a b)))
    (hK₀_meas : AEStronglyMeasurable K₀ (volume.restrict (Icc a b)))
    (hK₁_bdd : ∀ r ∈ Icc a b, |K₁ r| ≤ C₁) (hK₀_bdd : ∀ r ∈ Icc a b, |K₀ r| ≤ C₀) :
    IntegrableOn (fun r ↦ K₁ r * K₀ r) (Icc a b) := by
  refine Integrable.mono' (integrableOn_const (C := max C₁ 0 * max C₀ 0) measure_Icc_lt_top.ne)
    (hK₁_meas.mul hK₀_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hK₁_bdd r hr).trans (le_max_left _ _))
    ((hK₀_bdd r hr).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)

private theorem truncZero_mem_Icc_of_mem_Icc {T r : ℝ} (hr : r ∈ Icc (-T) T) :
    (truncZero r : ℝ) ∈ Icc (-T) T :=
  pieceIndex_coe_mem_Icc ⟨truncZero r, truncZero_mem_Icc hr⟩

private theorem intervalIntegral_pos_of_ae_pos_ab {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Icc a b))
    (hf_pos : ∀ᵐ r ∂volume.restrict (Ioo a b), 0 < f r) :
    0 < ∫ r in a..b, f r := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le)
    (hf_int.mono_set Ioo_subset_Icc_self)]
  have hsub : volume (Ioo a b \ Function.support f) = 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hf_pos
    exact measure_mono_null (fun r ⟨hr, hnr⟩ ↦ by
      simp only [Function.mem_support, not_not] at hnr; exact ⟨by simp [hnr], hr⟩) hf_pos
  have hmeas_pos : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  by_contra hle; push Not at hle
  have h0 : volume (Function.support f ∩ Ioo a b) = 0 := le_antisymm hle bot_le
  have hunion : Ioo a b ⊆ (Function.support f ∩ Ioo a b) ∪ (Ioo a b \ Function.support f) :=
    fun r hr ↦ by
      by_cases h : r ∈ Function.support f
      · exact Or.inl ⟨h, hr⟩
      · exact Or.inr ⟨hr, h⟩
  have hvol0 : volume (Ioo a b) = 0 := le_antisymm
    ((measure_mono hunion).trans ((measure_union_le _ _).trans (by rw [h0, hsub, add_zero]))) bot_le
  exact hmeas_pos.ne' hvol0

private theorem intervalIntegral_pos_of_ae_pos {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Icc (-T) T))
    (hf_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < f r) :
    0 < ∫ r in (-T)..T, f r :=
  intervalIntegral_pos_of_ae_pos_ab (by linarith) hf_int hf_pos

/-! ### Section 4.1: General `n`-th order and first-order BVP systems and parameter variation -/

/-- Solutions of the general `n`-th order parameter-dependent nonlocal boundary value problem on
`[-T, T]`: `L_n v(t) + ∑ i, m i * v^{(i)}(-t) + ∑ i, M i * v^{(i)}([t]) = σ(t)` a.e. on
`[-T, T]`, `V_j(v) = 0` for `j : Fin n`, with `v ∈ W^{n, 1}([-T, T])`. -/
@[expose] def IsGeneralNonlocalBVPSol (n : ℕ) (a_coeff : Fin n → ℝ → ℝ)
    (α β : Fin n → Fin n → ℝ) (T : ℝ) (m M : Fin n → ℝ) (σ v : ℝ → ℝ) : Prop :=
  InSobolevW1 n (-T) T v ∧
    (∀ᵐ t ∂volume.restrict (Icc (-T) T),
      LinearDiffOp n a_coeff (-T) T v t +
        ∑ i : Fin n, m i * iteratedDerivWithin i.1 v (Icc (-T) T) (-t) +
        ∑ i : Fin n, M i * iteratedDerivWithin i.1 v (Icc (-T) T) (truncZero t) = σ t) ∧
    ∀ j : Fin n, TwoPointBC n α β (-T) T v j = 0

/-- Definitional unfolding of `IsGeneralNonlocalBVPSol`. -/
theorem isGeneralNonlocalBVPSol_def (n : ℕ) (a_coeff : Fin n → ℝ → ℝ)
    (α β : Fin n → Fin n → ℝ) (T : ℝ) (m M : Fin n → ℝ) (σ v : ℝ → ℝ) :
    IsGeneralNonlocalBVPSol n a_coeff α β T m M σ v ↔
      InSobolevW1 n (-T) T v ∧
        (∀ᵐ t ∂volume.restrict (Icc (-T) T),
          LinearDiffOp n a_coeff (-T) T v t +
            ∑ i : Fin n, m i * iteratedDerivWithin i.1 v (Icc (-T) T) (-t) +
            ∑ i : Fin n, M i * iteratedDerivWithin i.1 v (Icc (-T) T) (truncZero t) = σ t) ∧
        ∀ j : Fin n, TwoPointBC n α β (-T) T v j = 0 := Iff.rfl

/-- A Green's kernel `H` solves the `n`-th order nonlocal BVP uniquely on `[-T, T]` for every
`σ ∈ L¹([-T, T])`, satisfies boundedness and product measurability of its `i`-th partial
derivatives `∂_t^i H(u, s)` on `[-T, T] × [-T, T]`, and admits differentiation under the integral
sign for `v^{(i)}(u) = ∫_{-T}^T ∂_t^i H(u, s) σ(s) ds`. -/
structure IsGeneralParamBVPSystem (n : ℕ) (a_coeff : Fin n → ℝ → ℝ)
    (α β : Fin n → Fin n → ℝ) (T : ℝ) (m M : Fin n → ℝ) (H : ℝ → ℝ → ℝ) : Prop where
  /-- Nonnegativity of half-interval length `T`. -/
  hT : 0 ≤ T
  /-- Boundedness of the kernel `H` on `[-T, T] × [-T, T]`. -/
  bdd : ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, |H t s| ≤ C
  /-- Product measurability of `H` on `[-T, T] × [-T, T]`. -/
  meas : AEStronglyMeasurable (Function.uncurry H)
    ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T)))
  /-- Slicewise measurability of `H(t, ·)` on `[-T, T]`. -/
  slice_meas : ∀ t ∈ Icc (-T) T, AEStronglyMeasurable (H t) (volume.restrict (Icc (-T) T))
  /-- Uniformly bounded `i`-th partial derivative kernels `∂_t^i H(u, s)` on `[-T, T]^2`. -/
  deriv_bdd : ∀ i : Fin n, ∃ C : ℝ, ∀ u ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
    |iteratedDerivWithin i.1 (fun τ ↦ H τ s) (Icc (-T) T) u| ≤ C
  /-- Slicewise measurability of `r ↦ ∂_t^i H(-r, s)` on `[-T, T]`. -/
  deriv_neg_slice_meas : ∀ s ∈ Icc (-T) T, ∀ i : Fin n, AEStronglyMeasurable
    (fun r ↦ iteratedDerivWithin i.1 (fun τ ↦ H τ s) (Icc (-T) T) (-r))
    (volume.restrict (Icc (-T) T))
  /-- Slicewise measurability of `r ↦ ∂_t^i H([r], s)` on `[-T, T]`. -/
  deriv_tr_slice_meas : ∀ s ∈ Icc (-T) T, ∀ i : Fin n, AEStronglyMeasurable
    (fun r ↦ iteratedDerivWithin i.1 (fun τ ↦ H τ s) (Icc (-T) T) (truncZero r))
    (volume.restrict (Icc (-T) T))
  /-- Product measurability of `(r, s) ↦ ∂_t^i H(-r, s)` on `[-T, T]^2`. -/
  deriv_neg_meas : ∀ i : Fin n, AEStronglyMeasurable
    (Function.uncurry fun r s ↦
      iteratedDerivWithin i.1 (fun τ ↦ H τ s) (Icc (-T) T) (-r))
    ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T)))
  /-- Product measurability of `(r, s) ↦ ∂_t^i H([r], s)` on `[-T, T]^2`. -/
  deriv_tr_meas : ∀ i : Fin n, AEStronglyMeasurable
    (Function.uncurry fun r s ↦
      iteratedDerivWithin i.1 (fun τ ↦ H τ s) (Icc (-T) T) (truncZero r))
    ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T)))
  /-- For every `σ ∈ L¹([-T, T])`, `∫ H(·, s) σ(s) ds` is the unique BVP solution. -/
  sol : ∀ σ : ℝ → ℝ, IntegrableOn σ (Icc (-T) T) →
    IsGeneralNonlocalBVPSol n a_coeff α β T m M σ (fun t ↦ ∫ s in (-T)..T, H t s * σ s)
  /-- Uniqueness of solutions to the nonlocal BVP on `[-T, T]`. -/
  uniq : ∀ σ : ℝ → ℝ, IntegrableOn σ (Icc (-T) T) → ∀ v w : ℝ → ℝ,
    IsGeneralNonlocalBVPSol n a_coeff α β T m M σ v →
    IsGeneralNonlocalBVPSol n a_coeff α β T m M σ w → EqOn v w (Icc (-T) T)
  /-- Commutation of `iteratedDerivWithin i` with the integral for `σ ∈ L¹([-T, T])`. -/
  deriv_integral : ∀ σ : ℝ → ℝ, IntegrableOn σ (Icc (-T) T) → ∀ i : Fin n, ∀ u ∈ Icc (-T) T,
    iteratedDerivWithin i.1 (fun τ ↦ ∫ s in (-T)..T, H τ s * σ s) (Icc (-T) T) u =
      ∫ s in (-T)..T, iteratedDerivWithin i.1 (fun τ ↦ H τ s) (Icc (-T) T) u * σ s

private lemma integrableOn_iteratedDerivWithin_Icc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {v : ℝ → ℝ} (hv : InSobolevW1 n (-T) T v) (i : Fin n) :
    IntegrableOn (iteratedDerivWithin i.1 v (Icc (-T) T)) (Icc (-T) T) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have hμ0 : (volume : Measure ℝ).restrict (Icc (-0) 0) = 0 := by
      rw [neg_zero, Icc_self]; simp
    rw [IntegrableOn, hμ0]; exact integrable_zero_measure
  · have hi_le : (i.1 : WithTop ℕ∞) ≤ ((n - 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (Nat.le_sub_one_of_lt i.2)
    exact (hv.2.2.1.continuousOn_iteratedDerivWithin hi_le
      (uniqueDiffOn_Icc (by linarith))).integrableOn_Icc

/-- Derive the integral-operator variation identity directly from two uniquely solvable `n`-th
order nonlocal BVPs by rewriting `L_n v₀ + ∑ m₁ v₀^{(i)}(-·) + ∑ M₁ v₀^{(i)}([·])` and applying
`H₁`'s Green's operator. -/
theorem operator_eq_of_isGeneralParamBVPSystem {n : ℕ} {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m₀ m₁ M₀ M₁ : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m₀ M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m₁ M₁ H₁)
    {t : ℝ} (ht : t ∈ Icc (-T) T) {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Icc (-T) T)) :
    (∫ s in (-T)..T, H₀ t s * σ s) =
      (∫ s in (-T)..T, H₁ t s * σ s) +
      (∑ i : Fin n, (m₁ i - m₀ i) * ∫ r in (-T)..T, H₁ t r *
        (∫ s in (-T)..T,
          iteratedDerivWithin i.1 (fun τ ↦ H₀ τ s) (Icc (-T) T) (-r) * σ s)) +
      ∑ i : Fin n, (M₁ i - M₀ i) * ∫ r in (-T)..T, H₁ t r *
        (∫ s in (-T)..T,
          iteratedDerivWithin i.1 (fun τ ↦ H₀ τ s) (Icc (-T) T) (truncZero r) * σ s) := by
  let v₀ : ℝ → ℝ := fun x ↦ ∫ s in (-T)..T, H₀ x s * σ s
  have hv₀ := sys₀.sol σ hσ
  have hd_int : ∀ i : Fin n,
      IntegrableOn (iteratedDerivWithin i.1 v₀ (Icc (-T) T)) (Icc (-T) T) :=
    fun i ↦ integrableOn_iteratedDerivWithin_Icc sys₀.hT hv₀.1 i
  have hd_neg_int : ∀ i : Fin n,
      IntegrableOn (fun r ↦ iteratedDerivWithin i.1 v₀ (Icc (-T) T) (-r)) (Icc (-T) T) :=
    fun i ↦ by
      have hp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Icc (-T) T)
        (f := iteratedDerivWithin i.1 v₀ (Icc (-T) T))
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Icc (-T) T = Icc (-T) T := by
        ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;>
          linarith [h.1, h.2]
      rw [hpre] at hp; exact hp.mpr (hd_int i)
  have hd_tr_int : ∀ i : Fin n,
      IntegrableOn (fun r ↦ iteratedDerivWithin i.1 v₀ (Icc (-T) T) (truncZero r)) (Icc (-T) T) :=
    fun _ ↦ integrableOn_truncZero_comp_ab
  let f : ℝ → ℝ := fun r ↦ σ r +
    ∑ i : Fin n, (m₁ i - m₀ i) * iteratedDerivWithin i.1 v₀ (Icc (-T) T) (-r) +
    ∑ i : Fin n, (M₁ i - M₀ i) * iteratedDerivWithin i.1 v₀ (Icc (-T) T) (truncZero r)
  have hf_int : IntegrableOn f (Icc (-T) T) :=
    (hσ.add (integrable_finsetSum Finset.univ fun i _ ↦ (hd_neg_int i).const_mul _)).add
      (integrable_finsetSum Finset.univ fun i _ ↦ (hd_tr_int i).const_mul _)
  have hv₀_sol₁ : IsGeneralNonlocalBVPSol n a_coeff α β T m₁ M₁ f v₀ := by
    refine ⟨hv₀.1, ?_, hv₀.2.2⟩
    filter_upwards [hv₀.2.1] with r hr
    simp only [f, sub_mul, Finset.sum_sub_distrib] at hr ⊢
    linear_combination hr
  have hv₁_sol := sys₁.sol f hf_int
  have hv₀_eq := sys₁.uniq f hf_int v₀ (fun x ↦ ∫ s in (-T)..T, H₁ x s * f s)
    hv₀_sol₁ hv₁_sol ht
  dsimp only [v₀] at hv₀_eq
  rw [hv₀_eq]
  have hH₁_bdd := sys₁.bdd
  have hmul_int : ∀ g : ℝ → ℝ, IntegrableOn g (Icc (-T) T) →
      IntervalIntegrable (fun r ↦ H₁ t r * g r) volume (-T) T := fun g hg ↦ by
    rcases hH₁_bdd with ⟨C₁, hC₁⟩
    refine intervalIntegrable_of_integrableOn_Icc sys₁.hT ?_
    refine Integrable.mono' (hg.norm.const_mul (max C₁ 0))
      ((sys₁.slice_meas t ht).mul hg.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hC₁ t ht r hr).trans (le_max_left _ _)) (abs_nonneg _)
  have h_expand : (fun r ↦ H₁ t r * f r) = fun r ↦ H₁ t r * σ r +
      (∑ i : Fin n, (m₁ i - m₀ i) * (H₁ t r * iteratedDerivWithin i.1 v₀ (Icc (-T) T) (-r))) +
      ∑ i : Fin n, (M₁ i - M₀ i) *
        (H₁ t r * iteratedDerivWithin i.1 v₀ (Icc (-T) T) (truncZero r)) := by
    ext r; simp only [f, mul_add, Finset.mul_sum]; ring_nf
  have hneg_i : ∀ i : Fin n, IntervalIntegrable
      (fun r ↦ (m₁ i - m₀ i) * (H₁ t r * iteratedDerivWithin i.1 v₀ (Icc (-T) T) (-r)))
      volume (-T) T := fun i ↦ (hmul_int _ (hd_neg_int i)).const_mul _
  have htr_i : ∀ i : Fin n, IntervalIntegrable
      (fun r ↦ (M₁ i - M₀ i) * (H₁ t r * iteratedDerivWithin i.1 v₀ (Icc (-T) T) (truncZero r)))
      volume (-T) T := fun i ↦ (hmul_int _ (hd_tr_int i)).const_mul _
  have hsum_neg_i : IntervalIntegrable (fun r ↦ ∑ i : Fin n,
      (m₁ i - m₀ i) * (H₁ t r * iteratedDerivWithin i.1 v₀ (Icc (-T) T) (-r))) volume (-T) T :=
    ⟨integrable_finsetSum Finset.univ fun i _ ↦ (hneg_i i).1,
     integrable_finsetSum Finset.univ fun i _ ↦ (hneg_i i).2⟩
  have hsum_tr_i : IntervalIntegrable (fun r ↦ ∑ i : Fin n,
      (M₁ i - M₀ i) * (H₁ t r * iteratedDerivWithin i.1 v₀ (Icc (-T) T) (truncZero r)))
      volume (-T) T :=
    ⟨integrable_finsetSum Finset.univ fun i _ ↦ (htr_i i).1,
     integrable_finsetSum Finset.univ fun i _ ↦ (htr_i i).2⟩
  rw [h_expand, intervalIntegral.integral_add ((hmul_int σ hσ).add hsum_neg_i) hsum_tr_i,
    intervalIntegral.integral_add (hmul_int σ hσ) hsum_neg_i,
    intervalIntegral.integral_finsetSum (fun i _ ↦ hneg_i i),
    intervalIntegral.integral_finsetSum (fun i _ ↦ htr_i i)]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le (by linarith [sys₁.hT])] at hr
    have hr_neg : -r ∈ Icc (-T) T := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [sys₀.deriv_integral σ hσ i (-r) hr_neg]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le (by linarith [sys₁.hT])] at hr
    rw [sys₀.deriv_integral σ hσ i (truncZero r)
      (truncZero_mem_Icc_of_mem_Icc (Ioc_subset_Icc_self hr))]

/-- General `n`-th order parameter-variation identity a.e. derived directly from two uniquely
solvable `n`-th order nonlocal BVPs on `[-T, T]`. -/
theorem greenKernel_general_param_variation_ae {n : ℕ} {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m₀ m₁ M₀ M₁ : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m₀ M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m₁ M₁ H₁)
    {t : ℝ} (ht : t ∈ Icc (-T) T) :
    (fun s ↦ H₀ t s) =ᵐ[volume.restrict (Icc (-T) T)] fun s ↦
      H₁ t s +
      (∑ i : Fin n, (m₁ i - m₀ i) * ∫ r in (-T)..T, H₁ t r *
        iteratedDerivWithin i.1 (fun τ ↦ H₀ τ s) (Icc (-T) T) (-r)) +
      ∑ i : Fin n, (M₁ i - M₀ i) * ∫ r in (-T)..T, H₁ t r *
        iteratedDerivWithin i.1 (fun τ ↦ H₀ τ s) (Icc (-T) T) (truncZero r) := by
  have hT := sys₀.hT
  rcases sys₀.bdd with ⟨C₀, hC₀⟩
  rcases sys₁.bdd with ⟨C₁, hC₁⟩
  have hH₀_int : IntegrableOn (H₀ t) (Icc (-T) T) :=
    integrableOn_of_bdd_aeMeas_ab ⟨C₀, hC₀ t ht⟩ (sys₀.slice_meas t ht)
  have hH₁_int : IntegrableOn (H₁ t) (Icc (-T) T) :=
    integrableOn_of_bdd_aeMeas_ab ⟨C₁, hC₁ t ht⟩ (sys₁.slice_meas t ht)
  let dH₀ : Fin n → ℝ → ℝ → ℝ := fun i u s ↦
    iteratedDerivWithin i.1 (fun τ ↦ H₀ τ s) (Icc (-T) T) u
  have hK_neg_bdd : ∀ i : Fin n, ∃ C : ℝ, ∀ r ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
      |H₁ t r * dH₀ i (-r) s| ≤ C := fun i ↦ by
    rcases sys₀.deriv_bdd i with ⟨Cd, hCd⟩
    refine ⟨max C₁ 0 * max Cd 0, fun r hr s hs ↦ ?_⟩; rw [abs_mul]
    exact mul_le_mul ((hC₁ t ht r hr).trans (le_max_left _ _))
      ((hCd (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ s hs).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hK_tr_bdd : ∀ i : Fin n, ∃ C : ℝ, ∀ r ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
      |H₁ t r * dH₀ i (truncZero r) s| ≤ C := fun i ↦ by
    rcases sys₀.deriv_bdd i with ⟨Cd, hCd⟩
    refine ⟨max C₁ 0 * max Cd 0, fun r hr s hs ↦ ?_⟩; rw [abs_mul]
    exact mul_le_mul ((hC₁ t ht r hr).trans (le_max_left _ _))
      ((hCd (truncZero r) (truncZero_mem_Icc_of_mem_Icc hr) s hs).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hprod_neg_meas : ∀ i : Fin n, AEStronglyMeasurable
      (Function.uncurry fun r s ↦ H₁ t r * dH₀ i (-r) s)
      ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T))) := fun i ↦
    (sys₁.slice_meas t ht).comp_fst.mul (sys₀.deriv_neg_meas i)
  have hprod_tr_meas : ∀ i : Fin n, AEStronglyMeasurable
      (Function.uncurry fun r s ↦ H₁ t r * dH₀ i (truncZero r) s)
      ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T))) := fun i ↦
    (sys₁.slice_meas t ht).comp_fst.mul (sys₀.deriv_tr_meas i)
  have hint_neg : ∀ i : Fin n,
      IntegrableOn (fun s ↦ ∫ r in (-T)..T, H₁ t r * dH₀ i (-r) s) (Icc (-T) T) := fun i ↦
    integrableOn_inner_of_bdd_ab (hK_neg_bdd i) (hprod_neg_meas i)
  have hint_tr : ∀ i : Fin n,
      IntegrableOn (fun s ↦ ∫ r in (-T)..T, H₁ t r * dH₀ i (truncZero r) s) (Icc (-T) T) :=
    fun i ↦ integrableOn_inner_of_bdd_ab (hK_tr_bdd i) (hprod_tr_meas i)
  have hsum_neg_int : IntegrableOn
      (fun s ↦ ∑ i : Fin n, (m₁ i - m₀ i) * ∫ r in (-T)..T, H₁ t r * dH₀ i (-r) s)
      (Icc (-T) T) :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hint_neg i).const_mul (m₁ i - m₀ i)
  have hsum_tr_int : IntegrableOn
      (fun s ↦ ∑ i : Fin n, (M₁ i - M₀ i) * ∫ r in (-T)..T, H₁ t r * dH₀ i (truncZero r) s)
      (Icc (-T) T) :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hint_tr i).const_mul (M₁ i - M₀ i)
  have hRHS_int : IntegrableOn (fun s ↦ H₁ t s +
      (∑ i : Fin n, (m₁ i - m₀ i) * ∫ r in (-T)..T, H₁ t r * dH₀ i (-r) s) +
      ∑ i : Fin n, (M₁ i - M₀ i) * ∫ r in (-T)..T, H₁ t r * dH₀ i (truncZero r) s)
      (Icc (-T) T) :=
    ⟨((hH₁_int.add hsum_neg_int).add hsum_tr_int).1,
     ((hH₁_int.add hsum_neg_int).add hsum_tr_int).2⟩
  refine ae_eq_of_forall_integral_mul_eq_ab (by linarith) hH₀_int hRHS_int fun σ hσ ↦ ?_
  rw [operator_eq_of_isGeneralParamBVPSystem sys₀ sys₁ ht hσ]
  have hswap_neg : ∀ i : Fin n,
      ∫ r in (-T)..T, H₁ t r * (∫ s in (-T)..T, dH₀ i (-r) s * σ s) =
        ∫ s in (-T)..T, (∫ r in (-T)..T, H₁ t r * dH₀ i (-r) s) * σ s := fun i ↦ by
    have h1 : ∀ r, H₁ t r * (∫ s in (-T)..T, dH₀ i (-r) s * σ s) =
        ∫ s in (-T)..T, (H₁ t r * dH₀ i (-r) s) * σ s := fun r ↦ by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
    simp_rw [h1]; exact fubini_swap_Icc_ab (by linarith) (hK_neg_bdd i) (hprod_neg_meas i) hσ
  have hswap_tr : ∀ i : Fin n,
      ∫ r in (-T)..T, H₁ t r * (∫ s in (-T)..T, dH₀ i (truncZero r) s * σ s) =
        ∫ s in (-T)..T, (∫ r in (-T)..T, H₁ t r * dH₀ i (truncZero r) s) * σ s := fun i ↦ by
    have h1 : ∀ r, H₁ t r * (∫ s in (-T)..T, dH₀ i (truncZero r) s * σ s) =
        ∫ s in (-T)..T, (H₁ t r * dH₀ i (truncZero r) s) * σ s := fun r ↦ by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
    simp_rw [h1]; exact fubini_swap_Icc_ab (by linarith) (hK_tr_bdd i) (hprod_tr_meas i) hσ
  have hH₁σ : IntervalIntegrable (fun s ↦ H₁ t s * σ s) volume (-T) T := by
    refine intervalIntegrable_of_integrableOn_Icc hT (Integrable.mono'
      (hσ.norm.const_mul (max C₁ 0)) (hH₁_int.1.mul hσ.1) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hC₁ t ht s hs).trans (le_max_left _ _)) (abs_nonneg _)
  have hmk_σ : ∀ (K : ℝ → ℝ → ℝ) (c : ℝ),
      (∃ C, ∀ r ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, |K r s| ≤ C) →
      IntegrableOn (fun s ↦ ∫ r in (-T)..T, K r s) (Icc (-T) T) →
      IntervalIntegrable (fun s ↦ (c * ∫ r in (-T)..T, K r s) * σ s) volume (-T) T := by
    intro K c ⟨C, hC⟩ hintK
    refine intervalIntegrable_inner_mul_sigma_ab (by linarith) (C := max C 0 * (T - (-T)))
      hintK (fun s hs ↦ ?_) hσ
    rw [← Real.norm_eq_abs]
    calc ‖∫ r in (-T)..T, K r s‖
        ≤ max C 0 * |T - (-T)| := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
          rw [Set.uIoc_of_le (by linarith)] at hr; rw [Real.norm_eq_abs]
          exact (hC r (Ioc_subset_Icc_self hr) s hs).trans (le_max_left _ _)
      _ = max C 0 * (T - (-T)) := by rw [abs_of_nonneg (by linarith)]
  have hneg_σ : ∀ i : Fin n, IntervalIntegrable
      (fun s ↦ ((m₁ i - m₀ i) * ∫ r in (-T)..T, H₁ t r * dH₀ i (-r) s) * σ s) volume (-T) T :=
    fun i ↦ hmk_σ _ _ (hK_neg_bdd i) (hint_neg i)
  have htr_σ : ∀ i : Fin n, IntervalIntegrable
      (fun s ↦ ((M₁ i - M₀ i) * ∫ r in (-T)..T, H₁ t r * dH₀ i (truncZero r) s) * σ s)
      volume (-T) T := fun i ↦ hmk_σ _ _ (hK_tr_bdd i) (hint_tr i)
  have hRHS_expand : (fun s ↦ (H₁ t s +
        (∑ i : Fin n, (m₁ i - m₀ i) * ∫ r in (-T)..T, H₁ t r * dH₀ i (-r) s) +
        ∑ i : Fin n, (M₁ i - M₀ i) * ∫ r in (-T)..T, H₁ t r * dH₀ i (truncZero r) s) * σ s) =
      fun s ↦ H₁ t s * σ s +
        (∑ i : Fin n, ((m₁ i - m₀ i) * ∫ r in (-T)..T, H₁ t r * dH₀ i (-r) s) * σ s) +
        ∑ i : Fin n, ((M₁ i - M₀ i) * ∫ r in (-T)..T, H₁ t r * dH₀ i (truncZero r) s) * σ s := by
    ext s; simp only [add_mul, Finset.sum_mul]
  have hsum_neg_int_i : IntervalIntegrable (fun s ↦ ∑ i : Fin n,
      ((m₁ i - m₀ i) * ∫ r in (-T)..T, H₁ t r * dH₀ i (-r) s) * σ s) volume (-T) T :=
    ⟨integrable_finsetSum Finset.univ fun i _ ↦ (hneg_σ i).1,
     integrable_finsetSum Finset.univ fun i _ ↦ (hneg_σ i).2⟩
  have hsum_tr_int_i : IntervalIntegrable (fun s ↦ ∑ i : Fin n,
      ((M₁ i - M₀ i) * ∫ r in (-T)..T, H₁ t r * dH₀ i (truncZero r) s) * σ s) volume (-T) T :=
    ⟨integrable_finsetSum Finset.univ fun i _ ↦ (htr_σ i).1,
     integrable_finsetSum Finset.univ fun i _ ↦ (htr_σ i).2⟩
  rw [hRHS_expand, intervalIntegral.integral_add (hH₁σ.add hsum_neg_int_i) hsum_tr_int_i,
    intervalIntegral.integral_add hH₁σ hsum_neg_int_i,
    intervalIntegral.integral_finsetSum (fun i _ ↦ hneg_σ i),
    intervalIntegral.integral_finsetSum (fun i _ ↦ htr_σ i)]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hswap_neg i, ← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hswap_tr i, ← intervalIntegral.integral_const_mul]; congr 1; ext s; ring

/-- General `n`-th order specialization `\eqref{lloro}` when higher-order nonlocal coefficients
`m^i, M^i` (`i ≥ 1`) agree: `H₀(t, s) = H₁(t, s) + (m₁⁰ - m₀⁰) ∫ H₁(t, r) H₀(-r, s) dr +
(M₁⁰ - M₀⁰) ∫ H₁(t, r) H₀([r], s) dr` a.e. on `[-T, T]`, deduced directly from
`greenKernel_general_param_variation_ae`. -/
theorem greenKernel_param_variation_ae {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m₀ m₁ M₀ M₁ : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m₀ M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m₁ M₁ H₁)
    (hm_tail : ∀ i : Fin n, i.1 ≠ 0 → m₀ i = m₁ i)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i)
    {t : ℝ} (ht : t ∈ Icc (-T) T) :
    (fun s ↦ H₀ t s) =ᵐ[volume.restrict (Icc (-T) T)] fun s ↦
      H₁ t s +
      ((m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) s) +
      (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s := by
  have h := greenKernel_general_param_variation_ae sys₀ sys₁ ht
  filter_upwards [h] with s hs
  rw [hs]
  have hm_sum : (∑ i : Fin n, (m₁ i - m₀ i) * ∫ r in (-T)..T, H₁ t r *
        iteratedDerivWithin i.1 (fun τ ↦ H₀ τ s) (Icc (-T) T) (-r)) =
      (m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) s := by
    rw [Finset.sum_eq_single ⟨0, hn⟩ (fun i _ hi ↦ by
      have hval : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [hm_tail i hval]) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp only [iteratedDerivWithin_zero]
  have hM_sum : (∑ i : Fin n, (M₁ i - M₀ i) * ∫ r in (-T)..T, H₁ t r *
        iteratedDerivWithin i.1 (fun τ ↦ H₀ τ s) (Icc (-T) T) (truncZero r)) =
      (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s := by
    rw [Finset.sum_eq_single ⟨0, hn⟩ (fun i _ hi ↦ by
      have hval : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [hM_tail i hval]) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp only [iteratedDerivWithin_zero]
  rw [hm_sum, hM_sum]

private theorem eq_of_ae_eq_continuousAt_ab {a b s : ℝ} {f g : ℝ → ℝ}
    (hs : s ∈ Ioo a b) (hae : f =ᵐ[volume.restrict (Icc a b)] g)
    (hcL : ContinuousAt f s) (hcR : ContinuousAt g s) : f s = g s := by
  by_contra hne
  have hcont_ne : ∀ᶠ u in 𝓝 s, f u ≠ g u := by
    filter_upwards [(hcL.sub hcR).eventually_ne (sub_ne_zero.mpr hne)] with u hu
    exact sub_ne_zero.mp hu
  obtain ⟨U, hU_sub, hU_open, hsU⟩ := mem_nhds_iff.mp (hcont_ne.and (Ioo_mem_nhds hs.1 hs.2))
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨s, hsU⟩
  have hU_le : U ⊆ {u | f u ≠ g u} ∩ Icc a b :=
    fun u hu ↦ ⟨(hU_sub hu).1, Ioo_subset_Icc_self (hU_sub hu).2⟩
  have hnull : volume ({u | f u ≠ g u} ∩ Icc a b) = 0 := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Icc] at hae; exact hae
  exact hU_pos.ne' (measure_mono_null hU_le hnull)

/-- Pointwise `n`-th order parameter-variation identity `\eqref{lloro}` at any interior point
`s ∈ (-T, T)` where both sides are continuous in `s`. -/
theorem greenKernel_param_variation_of_continuousAt {n : ℕ} (hn : 0 < n)
    {a_coeff : Fin n → ℝ → ℝ} {α β : Fin n → Fin n → ℝ} {T : ℝ} {m₀ m₁ M₀ M₁ : Fin n → ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m₀ M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m₁ M₁ H₁)
    (hm_tail : ∀ i : Fin n, i.1 ≠ 0 → m₀ i = m₁ i)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u +
      ((m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) +
      (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s) :
    H₀ t s =
      H₁ t s +
      ((m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) s) +
      (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s :=
  eq_of_ae_eq_continuousAt_ab hs
    (greenKernel_param_variation_ae hn sys₀ sys₁ hm_tail hM_tail ht) hcL hcR

private theorem eq_of_ae_eq_tendsto_right_ab {a b s : ℝ} {f g : ℝ → ℝ}
    (hs : s ∈ Ioo a b) (hae : f =ᵐ[volume.restrict (Icc a b)] g)
    (hcL : Tendsto f (𝓝[>] s) (𝓝 (f s))) (hcR : Tendsto g (𝓝[>] s) (𝓝 (g s))) : f s = g s := by
  by_contra hne
  have hdiff : Tendsto (fun u ↦ f u - g u) (𝓝[>] s) (𝓝 (f s - g s)) := hcL.sub hcR
  have hne_ev : ∀ᶠ u in 𝓝[>] s, f u ≠ g u := by
    filter_upwards [hdiff.eventually_ne (sub_ne_zero.mpr hne)] with u hu
    exact sub_ne_zero.mp hu
  obtain ⟨U, hU_open, hsU, hU_sub⟩ := mem_nhdsWithin.mp
    (hne_ev.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open s hsU
  let b' := min b (s + δ)
  have hsb : s < b' := lt_min hs.2 (by linarith)
  have hpos : 0 < volume (Ioo s b') := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hsb)
  have hsub : Ioo s b' ⊆ {u | f u ≠ g u} ∩ Icc a b := fun u hu ↦ by
    have huU : u ∈ U := hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2.trans_le (min_le_right _ _)]⟩))
    exact ⟨(hU_sub ⟨huU, hu.1⟩).1, ⟨hs.1.le.trans hu.1.le, hu.2.le.trans (min_le_left _ _)⟩⟩
  have hnull : volume ({u | f u ≠ g u} ∩ Icc a b) = 0 := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Icc] at hae; exact hae
  exact hpos.ne' (measure_mono_null hsub hnull)

/-- Pointwise `n`-th order parameter-variation identity `\eqref{lloro}` at any interior point
`s ∈ (-T, T)` where both sides are right-continuous in `s`. -/
theorem greenKernel_param_variation_of_tendsto_right {n : ℕ} (hn : 0 < n)
    {a_coeff : Fin n → ℝ → ℝ} {α β : Fin n → Fin n → ℝ} {T : ℝ} {m₀ m₁ M₀ M₁ : Fin n → ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m₀ M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m₁ M₁ H₁)
    (hm_tail : ∀ i : Fin n, i.1 ≠ 0 → m₀ i = m₁ i)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : Tendsto (fun u ↦ H₀ t u) (𝓝[>] s) (𝓝 (H₀ t s)))
    (hcR : Tendsto (fun u ↦
      H₁ t u +
      ((m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) +
      (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) (𝓝[>] s)
      (𝓝 (H₁ t s +
        ((m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) s) +
        (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s))) :
    H₀ t s =
      H₁ t s +
      ((m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) s) +
      (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s :=
  eq_of_ae_eq_tendsto_right_ab hs
    (greenKernel_param_variation_ae hn sys₀ sys₁ hm_tail hM_tail ht) hcL hcR

private lemma isGeneralParamBVPSystem_prod_tr_int {n : ℕ} (hn : 0 < n)
    {a_coeff : Fin n → ℝ → ℝ} {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M : Fin n → ℝ}
    {H : ℝ → ℝ → ℝ} (sys : IsGeneralParamBVPSystem n a_coeff α β T m M H)
    {n' : ℕ} {a_coeff' : Fin n' → ℝ → ℝ} {α' β' : Fin n' → Fin n' → ℝ} {m' M' : Fin n' → ℝ}
    {H' : ℝ → ℝ → ℝ} (sys' : IsGeneralParamBVPSystem n' a_coeff' α' β' T m' M' H')
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    IntegrableOn (fun r ↦ H' t r * H (truncZero r) s) (Icc (-T) T) := by
  rcases sys'.bdd with ⟨C', hC'⟩
  rcases sys.bdd with ⟨C, hC⟩
  have htr_meas : AEStronglyMeasurable (fun r ↦ H (truncZero r) s)
      (volume.restrict (Icc (-T) T)) := by
    simpa only [iteratedDerivWithin_zero] using sys.deriv_tr_slice_meas s hs ⟨0, hn⟩
  exact integrableOn_product_of_sys_bdd_ab (sys'.slice_meas t ht) htr_meas
    (hC' t ht) (fun r hr ↦ hC (truncZero r) (truncZero_mem_Icc_of_mem_Icc hr) s hs)

private lemma isGeneralParamBVPSystem_prod_neg_int {n : ℕ} (hn : 0 < n)
    {a_coeff : Fin n → ℝ → ℝ} {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M : Fin n → ℝ}
    {H : ℝ → ℝ → ℝ} (sys : IsGeneralParamBVPSystem n a_coeff α β T m M H)
    {n' : ℕ} {a_coeff' : Fin n' → ℝ → ℝ} {α' β' : Fin n' → Fin n' → ℝ} {m' M' : Fin n' → ℝ}
    {H' : ℝ → ℝ → ℝ} (sys' : IsGeneralParamBVPSystem n' a_coeff' α' β' T m' M' H')
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    IntegrableOn (fun r ↦ H' t r * H (-r) s) (Icc (-T) T) := by
  rcases sys'.bdd with ⟨C', hC'⟩
  rcases sys.bdd with ⟨C, hC⟩
  have hneg_meas : AEStronglyMeasurable (fun r ↦ H (-r) s)
      (volume.restrict (Icc (-T) T)) := by
    simpa only [iteratedDerivWithin_zero] using sys.deriv_neg_slice_meas s hs ⟨0, hn⟩
  exact integrableOn_product_of_sys_bdd_ab (sys'.slice_meas t ht) hneg_meas
    (hC' t ht) (fun r hr ↦ hC (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ s hs)

private lemma anti_pos_of_param_eq {T c₀ c₁ : ℝ} (hT : 0 < T) {f g : ℝ → ℝ} {A B : ℝ}
    (hc : c₀ < c₁) (heq : A = B + (c₁ - c₀) * ∫ r in (-T)..T, f r * g r)
    (hint : IntegrableOn (fun r ↦ f r * g r) (Icc (-T) T))
    (hprod : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < f r * g r) : B < A := by
  have hmul := mul_pos (sub_pos.mpr hc) (intervalIntegral_pos_of_ae_pos hT hint hprod); linarith

private lemma param_lt_of_param_eq {T c₀ c₁ : ℝ} (hT : 0 < T) {f g : ℝ → ℝ} {A B : ℝ}
    (heq : A = B + (c₁ - c₀) * ∫ r in (-T)..T, f r * g r)
    (hint : IntegrableOn (fun r ↦ f r * g r) (Icc (-T) T))
    (hA : A < 0) (hB : 0 < B)
    (hf_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < f r)
    (hg_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), g r < 0) : c₀ < c₁ := by
  have hneg_prod : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < -(f r * g r) := by
    filter_upwards [hf_pos, hg_neg] with r h1 h2; nlinarith
  have hpos := intervalIntegral_pos_of_ae_pos hT hint.neg hneg_prod
  change 0 < ∫ r in (-T)..T, -(f r * g r) at hpos
  rw [intervalIntegral.integral_neg] at hpos
  by_contra hle; push Not at hle
  have hnonneg : 0 ≤ (c₁ - c₀) * ∫ r in (-T)..T, f r * g r :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (by linarith)
  linarith

private lemma param_M_variation_eq {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M₁ : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m M₁ H₁)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s) :
    H₀ t s =
      H₁ t s + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s := by
  have hfun : (fun u ↦
      H₁ t u + ((m ⟨0, hn⟩ - m ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) +
      (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) =
      fun u ↦ H₁ t u +
        (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u := by
    ext u; simp only [sub_self, zero_mul, add_zero]
  have hvar := greenKernel_param_variation_of_continuousAt hn sys₀ sys₁ (fun _ _ ↦ rfl) hM_tail
    ht hs hcL (hfun ▸ hcR)
  simp only [sub_self, zero_mul, add_zero] at hvar
  exact hvar

private lemma param_M_variation_eq_of_tendsto_right {n : ℕ} (hn : 0 < n)
    {a_coeff : Fin n → ℝ → ℝ} {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M₁ : Fin n → ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m M₁ H₁)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : Tendsto (fun u ↦ H₀ t u) (𝓝[>] s) (𝓝 (H₀ t s)))
    (hcR : Tendsto (fun u ↦
      H₁ t u + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u)
      (𝓝[>] s) (𝓝 (H₁ t s +
        (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s))) :
    H₀ t s =
      H₁ t s + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s := by
  have hfun : (fun u ↦
      H₁ t u + ((m ⟨0, hn⟩ - m ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) +
      (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) =
      fun u ↦ H₁ t u +
        (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u := by
    ext u; simp only [sub_self, zero_mul, add_zero]
  have hvar := greenKernel_param_variation_of_tendsto_right hn sys₀ sys₁ (fun _ _ ↦ rfl) hM_tail
    ht hs hcL (by simpa only [hfun, sub_self, zero_mul, add_zero] using hcR)
  simp only [sub_self, zero_mul, add_zero] at hvar
  exact hvar

private lemma param_m_variation_eq {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m₀ m₁ M : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m₀ M H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m₁ M H₁)
    (hm_tail : ∀ i : Fin n, i.1 ≠ 0 → m₀ i = m₁ i) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) s) :
    H₀ t s = H₁ t s + (m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) s := by
  have hfun : (fun u ↦
      H₁ t u + ((m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) +
      (M ⟨0, hn⟩ - M ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) =
      fun u ↦ H₁ t u + (m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u := by
    ext u; simp only [sub_self, zero_mul, add_zero]
  have hvar := greenKernel_param_variation_of_continuousAt hn sys₀ sys₁ hm_tail (fun _ _ ↦ rfl)
    ht hs hcL (hfun ▸ hcR)
  simp only [sub_self, zero_mul, add_zero] at hvar
  exact hvar

/-- Proposition 4.1(1) for general order `n ≥ 1`: pointwise strict decrease in `M⁰` for positive
Green's kernels of two `n`-th order BVPs sharing `m` and `M^i` (`i ≥ 1`). -/
theorem greenKernel_strictAnti_in_M_of_pos {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M₁ : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m M₁ H₁)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i)
    (hM : M₀ ⟨0, hn⟩ < M₁ ⟨0, hn⟩) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₁ t r)
    (hH₀_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₀ (truncZero r) s) :
    H₁ t s < H₀ t s :=
  anti_pos_of_param_eq (by linarith [hs.1, hs.2]) hM
    (param_M_variation_eq hn sys₀ sys₁ hM_tail ht hs hcL hcR)
    (isGeneralParamBVPSystem_prod_tr_int hn sys₀ sys₁ ht (Ioo_subset_Icc_self hs))
    (by filter_upwards [hH₁_pos, hH₀_pos] with _ h1 h2; exact mul_pos h1 h2)

/-- Proposition 4.1(2) for general order `n ≥ 1`: pointwise strict decrease in `M⁰` for negative
Green's kernels of two `n`-th order BVPs sharing `m` and `M^i` (`i ≥ 1`). -/
theorem greenKernel_strictAnti_in_M_of_neg {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M₁ : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m M₁ H₁)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i)
    (hM : M₀ ⟨0, hn⟩ < M₁ ⟨0, hn⟩) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s)
    (hH₁_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₁ t r < 0)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₀ (truncZero r) s < 0) :
    H₁ t s < H₀ t s :=
  anti_pos_of_param_eq (by linarith [hs.1, hs.2]) hM
    (param_M_variation_eq hn sys₀ sys₁ hM_tail ht hs hcL hcR)
    (isGeneralParamBVPSystem_prod_tr_int hn sys₀ sys₁ ht (Ioo_subset_Icc_self hs))
    (by filter_upwards [hH₁_neg, hH₀_neg] with _ h1 h2; exact mul_pos_of_neg_of_neg h1 h2)

/-- Proposition 4.1(3) for general order `n ≥ 1`: parameter ordering `M₀⁰ < M₁⁰` when
`H₀ < 0 < H₁` for two `n`-th order BVPs sharing `m` and `M^i` (`i ≥ 1`). -/
theorem param_lt_of_greenKernel_neg_pos_M {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M₁ : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m M₁ H₁)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s)
    (hH₀_pt : H₀ t s < 0) (hH₁_pt : 0 < H₁ t s)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₁ t r)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₀ (truncZero r) s < 0) :
    M₀ ⟨0, hn⟩ < M₁ ⟨0, hn⟩ :=
  param_lt_of_param_eq (by linarith [hs.1, hs.2])
    (param_M_variation_eq hn sys₀ sys₁ hM_tail ht hs hcL hcR)
    (isGeneralParamBVPSystem_prod_tr_int hn sys₀ sys₁ ht (Ioo_subset_Icc_self hs))
    hH₀_pt hH₁_pt hH₁_pos hH₀_neg

/-- Global interior strict decrease in `M⁰` on `(-T, T) × (-T, T)` for general `n`-th order
positive Green's kernels away from measure-zero discontinuity loci. -/
theorem greenKernel_strictAnti_in_M_of_pos_on_Ioo {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M₁ : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m M₁ H₁)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i)
    (hM : M₀ ⟨0, hn⟩ < M₁ ⟨0, hn⟩)
    (hH₁_pos : ∀ t ∈ Ioo (-T) T, ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₁ t r)
    (hH₀_pos : ∀ s ∈ Ioo (-T) T, ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₀ (truncZero r) s)
    (hcont : ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T,
      ContinuousAt (fun u ↦ H₀ t u) s ∧
      ContinuousAt (fun u ↦
        H₁ t u + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s) :
    ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T, H₁ t s < H₀ t s := fun t ht s hs ↦
  greenKernel_strictAnti_in_M_of_pos hn sys₀ sys₁ hM_tail hM (Ioo_subset_Icc_self ht) hs
    (hcont t ht s hs).1 (hcont t ht s hs).2 (hH₁_pos t ht) (hH₀_pos s hs)

/-- Global interior strict decrease in `M⁰` on `(-T, T) × (-T, T)` for general `n`-th order
negative Green's kernels away from measure-zero discontinuity loci. -/
theorem greenKernel_strictAnti_in_M_of_neg_on_Ioo {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M₁ : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m M₁ H₁)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i)
    (hM : M₀ ⟨0, hn⟩ < M₁ ⟨0, hn⟩)
    (hH₁_neg : ∀ t ∈ Ioo (-T) T, ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₁ t r < 0)
    (hH₀_neg : ∀ s ∈ Ioo (-T) T, ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₀ (truncZero r) s < 0)
    (hcont : ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T,
      ContinuousAt (fun u ↦ H₀ t u) s ∧
      ContinuousAt (fun u ↦
        H₁ t u + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s) :
    ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T, H₁ t s < H₀ t s := fun t ht s hs ↦
  greenKernel_strictAnti_in_M_of_neg hn sys₀ sys₁ hM_tail hM (Ioo_subset_Icc_self ht) hs
    (hcont t ht s hs).1 (hcont t ht s hs).2 (hH₁_neg t ht) (hH₀_neg s hs)

/-- Proposition 4.2(1) for general order `n ≥ 1`: pointwise strict decrease in `m⁰` for positive
Green's kernels of two `n`-th order BVPs sharing `M` and `m^i` (`i ≥ 1`). -/
theorem greenKernel_strictAnti_in_m_of_pos {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m₀ m₁ M : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m₀ M H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m₁ M H₁)
    (hm_tail : ∀ i : Fin n, i.1 ≠ 0 → m₀ i = m₁ i)
    (hm : m₀ ⟨0, hn⟩ < m₁ ⟨0, hn⟩) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) s)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₁ t r)
    (hH₀_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₀ (-r) s) :
    H₁ t s < H₀ t s :=
  anti_pos_of_param_eq (by linarith [hs.1, hs.2]) hm
    (param_m_variation_eq hn sys₀ sys₁ hm_tail ht hs hcL hcR)
    (isGeneralParamBVPSystem_prod_neg_int hn sys₀ sys₁ ht (Ioo_subset_Icc_self hs))
    (by filter_upwards [hH₁_pos, hH₀_pos] with _ h1 h2; exact mul_pos h1 h2)

/-- Proposition 4.2(2) for general order `n ≥ 1`: pointwise strict decrease in `m⁰` for negative
Green's kernels of two `n`-th order BVPs sharing `M` and `m^i` (`i ≥ 1`). -/
theorem greenKernel_strictAnti_in_m_of_neg {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m₀ m₁ M : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m₀ M H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m₁ M H₁)
    (hm_tail : ∀ i : Fin n, i.1 ≠ 0 → m₀ i = m₁ i)
    (hm : m₀ ⟨0, hn⟩ < m₁ ⟨0, hn⟩) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) s)
    (hH₁_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₁ t r < 0)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₀ (-r) s < 0) :
    H₁ t s < H₀ t s :=
  anti_pos_of_param_eq (by linarith [hs.1, hs.2]) hm
    (param_m_variation_eq hn sys₀ sys₁ hm_tail ht hs hcL hcR)
    (isGeneralParamBVPSystem_prod_neg_int hn sys₀ sys₁ ht (Ioo_subset_Icc_self hs))
    (by filter_upwards [hH₁_neg, hH₀_neg] with _ h1 h2; exact mul_pos_of_neg_of_neg h1 h2)

/-- Proposition 4.2(3) for general order `n ≥ 1`: parameter ordering `m₀⁰ < m₁⁰` when
`H₀ < 0 < H₁` for two `n`-th order BVPs sharing `M` and `m^i` (`i ≥ 1`). -/
theorem param_lt_of_greenKernel_neg_pos_m {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m₀ m₁ M : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m₀ M H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m₁ M H₁)
    (hm_tail : ∀ i : Fin n, i.1 ≠ 0 → m₀ i = m₁ i) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) s)
    (hH₀_pt : H₀ t s < 0) (hH₁_pt : 0 < H₁ t s)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₁ t r)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₀ (-r) s < 0) :
    m₀ ⟨0, hn⟩ < m₁ ⟨0, hn⟩ :=
  param_lt_of_param_eq (by linarith [hs.1, hs.2])
    (param_m_variation_eq hn sys₀ sys₁ hm_tail ht hs hcL hcR)
    (isGeneralParamBVPSystem_prod_neg_int hn sys₀ sys₁ ht (Ioo_subset_Icc_self hs))
    hH₀_pt hH₁_pt hH₁_pos hH₀_neg

/-- Global interior strict decrease in `m⁰` on `(-T, T) × (-T, T)` for general `n`-th order
positive Green's kernels away from measure-zero discontinuity loci. -/
theorem greenKernel_strictAnti_in_m_of_pos_on_Ioo {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m₀ m₁ M : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m₀ M H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m₁ M H₁)
    (hm_tail : ∀ i : Fin n, i.1 ≠ 0 → m₀ i = m₁ i)
    (hm : m₀ ⟨0, hn⟩ < m₁ ⟨0, hn⟩)
    (hH₁_pos : ∀ t ∈ Ioo (-T) T, ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₁ t r)
    (hH₀_pos : ∀ s ∈ Ioo (-T) T, ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₀ (-r) s)
    (hcont : ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T,
      ContinuousAt (fun u ↦ H₀ t u) s ∧
      ContinuousAt (fun u ↦
        H₁ t u + (m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) s) :
    ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T, H₁ t s < H₀ t s := fun t ht s hs ↦
  greenKernel_strictAnti_in_m_of_pos hn sys₀ sys₁ hm_tail hm (Ioo_subset_Icc_self ht) hs
    (hcont t ht s hs).1 (hcont t ht s hs).2 (hH₁_pos t ht) (hH₀_pos s hs)

/-- Global interior strict decrease in `m⁰` on `(-T, T) × (-T, T)` for general `n`-th order
negative Green's kernels away from measure-zero discontinuity loci. -/
theorem greenKernel_strictAnti_in_m_of_neg_on_Ioo {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m₀ m₁ M : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m₀ M H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m₁ M H₁)
    (hm_tail : ∀ i : Fin n, i.1 ≠ 0 → m₀ i = m₁ i)
    (hm : m₀ ⟨0, hn⟩ < m₁ ⟨0, hn⟩)
    (hH₁_neg : ∀ t ∈ Ioo (-T) T, ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₁ t r < 0)
    (hH₀_neg : ∀ s ∈ Ioo (-T) T, ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₀ (-r) s < 0)
    (hcont : ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T,
      ContinuousAt (fun u ↦ H₀ t u) s ∧
      ContinuousAt (fun u ↦
        H₁ t u + (m₁ ⟨0, hn⟩ - m₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) s) :
    ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T, H₁ t s < H₀ t s := fun t ht s hs ↦
  greenKernel_strictAnti_in_m_of_neg hn sys₀ sys₁ hm_tail hm (Ioo_subset_Icc_self ht) hs
    (hcont t ht s hs).1 (hcont t ht s hs).2 (hH₁_neg t ht) (hH₀_neg s hs)

/-! ### Section 4.2: Fixed-point boundary operators and guarded infimum characterization -/

/-- The fixed-point operator `\overline{T}_m(M, t, s)` anchored at a reference parameter `M₁`
with Green's function `H₁`:
`fixedPointOp T M₁ H₁ H t s = H₁(t, s) / (∫_{-T}^T H₁(t, r) H([r], s) dr) + M₁`. -/
@[expose] noncomputable def fixedPointOp (T M₁ : ℝ) (H₁ H : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  H₁ t s / (∫ r in (-T)..T, H₁ t r * H (truncZero r) s) + M₁

/-- Definitional unfolding of `fixedPointOp`. -/
theorem fixedPointOp_def (T M₁ : ℝ) (H₁ H : ℝ → ℝ → ℝ) (t s : ℝ) :
    fixedPointOp T M₁ H₁ H t s =
      H₁ t s / (∫ r in (-T)..T, H₁ t r * H (truncZero r) s) + M₁ := rfl

/-- The simplified fixed-point operator `\overline{T}_m^0(M, t, s)` anchored at `M₁ = 0` with
`G = H_{m, 0}`: `fixedPointOpZero T G H t s = G(t, s) / (∫_{-T}^T G(t, r) H([r], s) dr)`. -/
@[expose] noncomputable def fixedPointOpZero (T : ℝ) (G H : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  G t s / (∫ r in (-T)..T, G t r * H (truncZero r) s)

/-- Definitional unfolding of `fixedPointOpZero`. -/
theorem fixedPointOpZero_def (T : ℝ) (G H : ℝ → ℝ → ℝ) (t s : ℝ) :
    fixedPointOpZero T G H t s =
      G t s / (∫ r in (-T)..T, G t r * H (truncZero r) s) := rfl

/-- At `M₁ = 0`, `fixedPointOp` reduces to `fixedPointOpZero`. -/
@[simp] theorem fixedPointOp_zero_eq (T : ℝ) (G H : ℝ → ℝ → ℝ) (t s : ℝ) :
    fixedPointOp T 0 G H t s = fixedPointOpZero T G H t s := by
  simp [fixedPointOp_def, fixedPointOpZero_def]

/-- Parameter formula `\eqref{mcerta}` for general `n`-th order BVPs `sys₀` (`M₀`) and
`sys₁` (`M₁`) sharing `m` and higher-order coefficients `M^i` (`i ≥ 1`) at any continuity point
`s ∈ (-T, T)`. -/
theorem param_eq_of_isGeneralParamBVPSystem {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M₁ : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m M₁ H₁)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s)
    (hI : ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s ≠ 0) :
    M₀ ⟨0, hn⟩ =
      (-H₀ t s + H₁ t s) / (∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s) + M₁ ⟨0, hn⟩ := by
  have hvar := param_M_variation_eq hn sys₀ sys₁ hM_tail ht hs hcL hcR
  have h1 : (M₀ ⟨0, hn⟩ - M₁ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s =
      -H₀ t s + H₁ t s := by linarith
  linarith [eq_div_of_mul_eq hI h1]

/-- Fixed-point operator equality `\eqref{exprem}` / `\eqref{opfixo}` for general `n`-th order
BVPs when `H₀(t, s) = 0`. -/
theorem fixedPointOp_eq_of_zero {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M₁ : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m M₁ H₁)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s)
    (hI : ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s ≠ 0) (hzero : H₀ t s = 0) :
    M₀ ⟨0, hn⟩ = fixedPointOp T (M₁ ⟨0, hn⟩) H₁ H₀ t s := by
  have h := param_eq_of_isGeneralParamBVPSystem hn sys₀ sys₁ hM_tail ht hs hcL hcR hI
  rw [hzero, neg_zero, zero_add] at h; exact h

/-- Independence of `fixedPointOp` from the reference parameter `M₁⁰` at a zero `(t, s)` of `H₀`,
derived from general `n`-th order BVP systems `sys₀, sys₁, sys₂`. -/
theorem fixedPointOp_indep_of_zero {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M₁ M₂ : Fin n → ℝ} {H₀ H₁ H₂ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m M₁ H₁)
    (sys₂ : IsGeneralParamBVPSystem n a_coeff α β T m M₂ H₂)
    (hM_tail₀₁ : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i)
    (hM_tail₀₂ : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₂ i) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR₁ : ContinuousAt (fun u ↦
      H₁ t u + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s)
    (hcR₂ : ContinuousAt (fun u ↦
      H₂ t u + (M₂ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₂ t r * H₀ (truncZero r) u) s)
    (hI₁ : ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s ≠ 0)
    (hI₂ : ∫ r in (-T)..T, H₂ t r * H₀ (truncZero r) s ≠ 0) (hzero : H₀ t s = 0) :
    fixedPointOp T (M₁ ⟨0, hn⟩) H₁ H₀ t s = fixedPointOp T (M₂ ⟨0, hn⟩) H₂ H₀ t s := by
  rw [← fixedPointOp_eq_of_zero hn sys₀ sys₁ hM_tail₀₁ ht hs hcL hcR₁ hI₁ hzero,
    ← fixedPointOp_eq_of_zero hn sys₀ sys₂ hM_tail₀₂ ht hs hcL hcR₂ hI₂ hzero]

/-- Identity `\eqref{maxmin}` expressing `M₀⁰` in terms of `fixedPointOpZero`, derived directly
from general `n`-th order BVP systems `sys₀` (`M₀`) and `sysG` (`M₁⁰ = 0`). -/
theorem param_eq_fixedPointOpZero_sub {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M_ref : Fin n → ℝ} {G H₀ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sysG : IsGeneralParamBVPSystem n a_coeff α β T m M_ref G)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M_ref i)
    (hM_ref0 : M_ref ⟨0, hn⟩ = 0) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      G t u + (0 - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, G t r * H₀ (truncZero r) u) s)
    (hI : ∫ r in (-T)..T, G t r * H₀ (truncZero r) s ≠ 0) (hG : G t s ≠ 0) :
    M₀ ⟨0, hn⟩ =
      fixedPointOpZero T G H₀ t s - (H₀ t s / G t s) * fixedPointOpZero T G H₀ t s := by
  have hcR' : ContinuousAt (fun u ↦
      G t u + (M_ref ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, G t r * H₀ (truncZero r) u) s := by
    simpa only [hM_ref0] using hcR
  have h := param_eq_of_isGeneralParamBVPSystem hn sys₀ sysG hM_tail ht hs hcL hcR' hI
  rw [hM_ref0, add_zero] at h; rw [h, fixedPointOpZero_def]; field_simp [hI, hG]; ring

private theorem hasDerivAt_fixedPointOpZero_aux {M₀ x : ℝ} {f g φ : ℝ → ℝ}
    (heq : ∀ᶠ ξ in 𝓝 x, M₀ = φ ξ - (f ξ / g ξ) * φ ξ)
    (hg_ne : g x ≠ 0) (hf_zero : f x = 0)
    (hdf : HasDerivAt f 0 x) {dg : ℝ} (hdg : HasDerivAt g dg x) : HasDerivAt φ 0 x := by
  let q : ℝ → ℝ := fun ξ ↦ 1 - f ξ / g ξ
  have hdiv : HasDerivAt (fun ξ ↦ f ξ / g ξ) 0 x :=
    (hdf.div hdg hg_ne).congr_deriv (by simp [hf_zero])
  have hq : HasDerivAt q 0 x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hdiv).congr_deriv (by ring)
  have hq_val : q x = 1 := by simp [q, hf_zero]
  have hq_ne : q x ≠ 0 := by rw [hq_val]; exact one_ne_zero
  have heq_div : φ =ᶠ[𝓝 x] fun ξ ↦ M₀ / q ξ := by
    filter_upwards [heq, hq.continuousAt.eventually_ne hq_ne] with ξ hξ hqξ
    exact eq_div_of_mul_eq hqξ (by simp only [q]; linarith)
  have hderiv_rhs : HasDerivAt (fun ξ ↦ M₀ / q ξ) 0 x :=
    ((hasDerivAt_const x M₀).div hq hq_ne).congr_deriv (by simp [hq_val])
  exact hderiv_rhs.congr_of_eventuallyEq heq_div

/-- Critical-point partial-derivative identity in `t`, derived directly from general `n`-th order
BVP systems: if `H₀(t, s) = 0`, `∂_t H₀(t, s) = 0`, and `G(·, s)` is nonzero and differentiable
at `t`, then `∂_t (fixedPointOpZero T G H₀ · s)(t) = 0`. -/
theorem hasDerivAt_fixedPointOpZero_fst_zero {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M_ref : Fin n → ℝ} {G H₀ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sysG : IsGeneralParamBVPSystem n a_coeff α β T m M_ref G)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M_ref i)
    (hM_ref0 : M_ref ⟨0, hn⟩ = 0) {t s : ℝ}
    (ht : t ∈ Ioo (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcont_t : ∀ᶠ τ in 𝓝 t,
      ContinuousAt (fun u ↦ H₀ τ u) s ∧
      ContinuousAt (fun u ↦
        G τ u + (0 - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, G τ r * H₀ (truncZero r) u) s ∧
      ∫ r in (-T)..T, G τ r * H₀ (truncZero r) s ≠ 0 ∧ G τ s ≠ 0)
    (hH_zero : H₀ t s = 0) (hdH : HasDerivAt (fun τ ↦ H₀ τ s) 0 t)
    {dG : ℝ} (hdG : HasDerivAt (fun τ ↦ G τ s) dG t) :
    HasDerivAt (fun τ ↦ fixedPointOpZero T G H₀ τ s) 0 t := by
  have hev : ∀ᶠ τ in 𝓝 t, M₀ ⟨0, hn⟩ =
      fixedPointOpZero T G H₀ τ s - (H₀ τ s / G τ s) * fixedPointOpZero T G H₀ τ s := by
    filter_upwards [hcont_t, Ioo_mem_nhds ht.1 ht.2] with τ hτ hτ_oo
    exact param_eq_fixedPointOpZero_sub hn sys₀ sysG hM_tail hM_ref0
      (Ioo_subset_Icc_self hτ_oo) hs hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2
  exact hasDerivAt_fixedPointOpZero_aux hev hcont_t.self_of_nhds.2.2.2 hH_zero hdH hdG

/-- Critical-point partial-derivative identity in `s`, derived directly from general `n`-th order
BVP systems: if `H₀(t, s) = 0`, `∂_s H₀(t, s) = 0`, and `G(t, ·)` is nonzero and differentiable
at `s`, then `∂_s (fixedPointOpZero T G H₀ t ·)(s) = 0`. -/
theorem hasDerivAt_fixedPointOpZero_snd_zero {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M₀ M_ref : Fin n → ℝ} {G H₀ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sysG : IsGeneralParamBVPSystem n a_coeff α β T m M_ref G)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M_ref i)
    (hM_ref0 : M_ref ⟨0, hn⟩ = 0) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcont_s : ∀ᶠ σ in 𝓝 s,
      ContinuousAt (fun u ↦ H₀ t u) σ ∧
      ContinuousAt (fun u ↦
        G t u + (0 - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, G t r * H₀ (truncZero r) u) σ ∧
      ∫ r in (-T)..T, G t r * H₀ (truncZero r) σ ≠ 0 ∧ G t σ ≠ 0)
    (hH_zero : H₀ t s = 0) (hdH : HasDerivAt (fun σ ↦ H₀ t σ) 0 s)
    {dG : ℝ} (hdG : HasDerivAt (fun σ ↦ G t σ) dG s) :
    HasDerivAt (fun σ ↦ fixedPointOpZero T G H₀ t σ) 0 s := by
  have hev : ∀ᶠ σ in 𝓝 s, M₀ ⟨0, hn⟩ =
      fixedPointOpZero T G H₀ t σ - (H₀ t σ / G t σ) * fixedPointOpZero T G H₀ t σ := by
    filter_upwards [hcont_s, Ioo_mem_nhds hs.1 hs.2] with σ hσ hσ_oo
    exact param_eq_fixedPointOpZero_sub hn sys₀ sysG hM_tail hM_ref0
      ht hσ_oo hσ.1 hσ.2.1 hσ.2.2.1 hσ.2.2.2
  exact hasDerivAt_fixedPointOpZero_aux hev hcont_s.self_of_nhds.2.2.2 hH_zero hdH hdG

private theorem fixedPointOp_eq_of_zero_of_tendsto_right {n : ℕ} (hn : 0 < n)
    {a_coeff : Fin n → ℝ → ℝ} {α β : Fin n → Fin n → ℝ} {T : ℝ}
    {m M₀ M₁ : Fin n → ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sys₁ : IsGeneralParamBVPSystem n a_coeff α β T m M₁ H₁)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M₁ i) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : Tendsto (fun u ↦ H₀ t u) (𝓝[>] s) (𝓝 (H₀ t s)))
    (hcR : Tendsto (fun u ↦
      H₁ t u + (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u)
      (𝓝[>] s) (𝓝 (H₁ t s +
        (M₁ ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s)))
    (hI : ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s ≠ 0) (hzero : H₀ t s = 0) :
    M₀ ⟨0, hn⟩ = fixedPointOp T (M₁ ⟨0, hn⟩) H₁ H₀ t s := by
  have hvar := param_M_variation_eq_of_tendsto_right hn sys₀ sys₁ hM_tail ht hs hcL hcR
  have h1 : (M₀ ⟨0, hn⟩ - M₁ ⟨0, hn⟩) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s =
      H₁ t s := by linarith
  have h2 := eq_div_of_mul_eq hI h1
  rw [fixedPointOp_def]; linarith

private theorem param_eq_fixedPointOpZero_sub_of_tendsto_right {n : ℕ} (hn : 0 < n)
    {a_coeff : Fin n → ℝ → ℝ} {α β : Fin n → Fin n → ℝ} {T : ℝ}
    {m M₀ M_ref : Fin n → ℝ} {G H₀ : ℝ → ℝ → ℝ}
    (sys₀ : IsGeneralParamBVPSystem n a_coeff α β T m M₀ H₀)
    (sysG : IsGeneralParamBVPSystem n a_coeff α β T m M_ref G)
    (hM_tail : ∀ i : Fin n, i.1 ≠ 0 → M₀ i = M_ref i)
    (hM_ref0 : M_ref ⟨0, hn⟩ = 0) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : Tendsto (fun u ↦ H₀ t u) (𝓝[>] s) (𝓝 (H₀ t s)))
    (hcR : Tendsto (fun u ↦
      G t u + (0 - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, G t r * H₀ (truncZero r) u) (𝓝[>] s)
      (𝓝 (G t s + (0 - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, G t r * H₀ (truncZero r) s)))
    (hI : ∫ r in (-T)..T, G t r * H₀ (truncZero r) s ≠ 0) (hG : G t s ≠ 0) :
    M₀ ⟨0, hn⟩ =
      fixedPointOpZero T G H₀ t s - (H₀ t s / G t s) * fixedPointOpZero T G H₀ t s := by
  have hcR' : Tendsto (fun u ↦
      G t u + (M_ref ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, G t r * H₀ (truncZero r) u)
      (𝓝[>] s) (𝓝 (G t s +
        (M_ref ⟨0, hn⟩ - M₀ ⟨0, hn⟩) * ∫ r in (-T)..T, G t r * H₀ (truncZero r) s)) := by
    simpa only [hM_ref0] using hcR
  have hvar := param_M_variation_eq_of_tendsto_right hn sys₀ sysG hM_tail ht hs hcL hcR'
  rw [hM_ref0, zero_sub] at hvar
  have h1 : M₀ ⟨0, hn⟩ * ∫ r in (-T)..T, G t r * H₀ (truncZero r) s = -H₀ t s + G t s := by
    linarith
  have h2 := eq_div_of_mul_eq hI h1
  rw [h2, fixedPointOpZero_def]; field_simp [hI, hG]; ring

private lemma update_eq_self_fin {n : ℕ} (hn : 0 < n) (M_tail : Fin n → ℝ) (M : ℝ) :
    Function.update M_tail ⟨0, hn⟩ M ⟨0, hn⟩ = M := Function.update_self _ _ _

private lemma update_tail_eq {n : ℕ} (hn : 0 < n) (M_tail : Fin n → ℝ) (a b : ℝ) :
    ∀ i : Fin n, i.1 ≠ 0 →
      Function.update M_tail ⟨0, hn⟩ a i = Function.update M_tail ⟨0, hn⟩ b i := fun i hi ↦ by
  have hne : i ≠ ⟨0, hn⟩ := fun h ↦ hi (congrArg Fin.val h)
  simp [Function.update_of_ne hne]

/-- Guarded infimum characterization (`\eqref{igualdadM}`) for general `n`-th order BVPs when `M₀`
is attained at `(t₀, s₀) ∈ (-T, T)^2`: `M₀` is the exact `IsGLB` (and minimum) of
`{ M | M_bar < M ∧ ∃ (t, s) ∈ (-T, T)^2, M = \overline{T}_m^0(M, t, s) }`. (The dual `m₀`
characterization of `.tex` lines 784–797 is analogous.) -/
theorem isGLB_fixedPoint_guarded {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M_tail : Fin n → ℝ} {M_bar M₀ : ℝ}
    {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℝ}
    (sysG : IsGeneralParamBVPSystem n a_coeff α β T m (Function.update M_tail ⟨0, hn⟩ 0) G)
    (sysH : ∀ M, M_bar < M →
      IsGeneralParamBVPSystem n a_coeff α β T m (Function.update M_tail ⟨0, hn⟩ M) (H M))
    (hM_bar : M_bar < M₀)
    (hG_pos : ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T, 0 < G t s)
    (hH_pos_Ioo : ∀ M, M_bar < M → M < M₀ → ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T, 0 < H M t s)
    (hH_cont : ∀ M, M_bar < M → ∀ t ∈ Icc (-T) T, ∀ s ∈ Ioo (-T) T,
      Tendsto (fun u ↦ H M t u) (𝓝[>] s) (𝓝 (H M t s)) ∧
      Tendsto (fun u ↦ G t u + (0 - M) * ∫ r in (-T)..T, G t r * H M (truncZero r) u)
        (𝓝[>] s) (𝓝 (G t s + (0 - M) * ∫ r in (-T)..T, G t r * H M (truncZero r) s)))
    (ht₀ : ℝ) (hs₀ : ℝ) (ht₀_mem : ht₀ ∈ Ioo (-T) T) (hs₀_mem : hs₀ ∈ Ioo (-T) T)
    (hzero : H M₀ ht₀ hs₀ = 0)
    (hI₀ : ∫ r in (-T)..T, G ht₀ r * H M₀ (truncZero r) hs₀ ≠ 0) :
    let S := { M : ℝ | M_bar < M ∧ ∃ t ∈ Ioo (-T) T, ∃ s ∈ Ioo (-T) T,
      M = fixedPointOpZero T G (H M) t s }
    IsGLB S M₀ ∧ M₀ ∈ S := by
  intro S
  have hT_pos : 0 < T := by linarith [ht₀_mem.1, ht₀_mem.2]
  have hM₀_mem : M₀ ∈ S := by
    refine ⟨hM_bar, ht₀, ht₀_mem, hs₀, hs₀_mem, ?_⟩
    have hc := hH_cont M₀ hM_bar ht₀ (Ioo_subset_Icc_self ht₀_mem) hs₀ hs₀_mem
    have hfp := fixedPointOp_eq_of_zero_of_tendsto_right hn (sysH M₀ hM_bar) sysG
      (update_tail_eq hn M_tail M₀ 0) (Ioo_subset_Icc_self ht₀_mem) hs₀_mem
      hc.1 (by simpa only [update_eq_self_fin] using hc.2) hI₀ hzero
    simpa [update_eq_self_fin, fixedPointOp_zero_eq] using hfp
  refine ⟨⟨fun M hM ↦ ?_, fun b hb ↦ hb hM₀_mem⟩, hM₀_mem⟩
  rcases hM with ⟨hM_gt, t, ht, s, hs, hfix⟩
  by_contra hlt; push Not at hlt
  have hI_pos : 0 < ∫ r in (-T)..T, G t r * H M (truncZero r) s := by
    refine intervalIntegral_pos_of_ae_pos hT_pos
      (isGeneralParamBVPSystem_prod_tr_int hn (sysH M hM_gt) sysG
        (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with r hr
    exact mul_pos (hG_pos t ht r hr)
      (hH_pos_Ioo M hM_gt hlt (truncZero r) (truncZero_mem_Ioo hr) s hs)
  have hcM := hH_cont M hM_gt t (Ioo_subset_Icc_self ht) s hs
  have hsub := param_eq_fixedPointOpZero_sub_of_tendsto_right hn (sysH M hM_gt) sysG
    (update_tail_eq hn M_tail M 0) (update_eq_self_fin hn M_tail 0)
    (Ioo_subset_Icc_self ht) hs hcM.1 (by simpa only [update_eq_self_fin] using hcM.2)
    hI_pos.ne' (hG_pos t ht s hs).ne'
  rw [update_eq_self_fin] at hsub
  have hH_zero : H M t s = 0 := by
    have h1 : (H M t s / G t s) * fixedPointOpZero T G (H M) t s = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hdiv0 | hfp0
    · exact (div_eq_zero_iff.mp hdiv0).resolve_right (hG_pos t ht s hs).ne'
    · rw [← hfix] at hfp0
      have hGpos := hG_pos t ht s hs
      have hfp_pos : 0 < fixedPointOpZero T G (H M) t s := by
        rw [fixedPointOpZero_def]; exact div_pos hGpos hI_pos
      linarith
  exact (hH_pos_Ioo M hM_gt hlt t ht s hs).ne' hH_zero

/-- Guarded infimum characterization (`\eqref{igualdadM}`) for general `n`-th order BVPs when `M₀`
is not attained inside `(-T, T)^2`: if `G > 0` on `(-T, T)^2`, `H M > 0` on `(-T, T)^2` for
`M ∈ (M_bar, M₀]`, and values `M > M₀` arbitrarily close to `M₀` admit interior zeros with nonzero
fixed-point denominator, then `IsGLB S M₀` and `M₀ ∉ S`. -/
theorem isGLB_fixedPoint_guarded_inf {n : ℕ} (hn : 0 < n) {a_coeff : Fin n → ℝ → ℝ}
    {α β : Fin n → Fin n → ℝ} {T : ℝ} {m M_tail : Fin n → ℝ} {M_bar M₀ : ℝ}
    {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℝ}
    (sysG : IsGeneralParamBVPSystem n a_coeff α β T m (Function.update M_tail ⟨0, hn⟩ 0) G)
    (sysH : ∀ M, M_bar < M →
      IsGeneralParamBVPSystem n a_coeff α β T m (Function.update M_tail ⟨0, hn⟩ M) (H M))
    (hM_bar : M_bar < M₀)
    (hG_pos : ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T, 0 < G t s)
    (hH_pos_le : ∀ M, M_bar < M → M ≤ M₀ → ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T, 0 < H M t s)
    (hH_cont : ∀ M, M_bar < M → ∀ t ∈ Icc (-T) T, ∀ s ∈ Ioo (-T) T,
      Tendsto (fun u ↦ H M t u) (𝓝[>] s) (𝓝 (H M t s)) ∧
      Tendsto (fun u ↦ G t u + (0 - M) * ∫ r in (-T)..T, G t r * H M (truncZero r) u)
        (𝓝[>] s) (𝓝 (G t s + (0 - M) * ∫ r in (-T)..T, G t r * H M (truncZero r) s)))
    (h_above : ∀ ε > 0, ∃ M ∈ Ioo M₀ (M₀ + ε), ∃ t ∈ Ioo (-T) T, ∃ s ∈ Ioo (-T) T,
      H M t s = 0 ∧ ∫ r in (-T)..T, G t r * H M (truncZero r) s ≠ 0) :
    let S := { M : ℝ | M_bar < M ∧ ∃ t ∈ Ioo (-T) T, ∃ s ∈ Ioo (-T) T,
      M = fixedPointOpZero T G (H M) t s }
    IsGLB S M₀ ∧ M₀ ∉ S := by
  intro S
  have hT_pos : 0 < T := by
    obtain ⟨_, _, t, ht, _⟩ := h_above 1 one_pos
    linarith [ht.1, ht.2]
  have hgt : ∀ M ∈ S, M₀ < M := by
    rintro M ⟨hM_gt, t, ht, s, hs, hfix⟩
    by_contra hle; push Not at hle
    have hI_pos : 0 < ∫ r in (-T)..T, G t r * H M (truncZero r) s := by
      refine intervalIntegral_pos_of_ae_pos hT_pos
        (isGeneralParamBVPSystem_prod_tr_int hn (sysH M hM_gt) sysG
          (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with r hr
      exact mul_pos (hG_pos t ht r hr)
        (hH_pos_le M hM_gt hle (truncZero r) (truncZero_mem_Ioo hr) s hs)
    have hcM := hH_cont M hM_gt t (Ioo_subset_Icc_self ht) s hs
    have hsub := param_eq_fixedPointOpZero_sub_of_tendsto_right hn (sysH M hM_gt) sysG
      (update_tail_eq hn M_tail M 0) (update_eq_self_fin hn M_tail 0)
      (Ioo_subset_Icc_self ht) hs hcM.1 (by simpa only [update_eq_self_fin] using hcM.2)
      hI_pos.ne' (hG_pos t ht s hs).ne'
    rw [update_eq_self_fin] at hsub
    have hH_zero : H M t s = 0 := by
      have h1 : (H M t s / G t s) * fixedPointOpZero T G (H M) t s = 0 := by linarith
      rcases mul_eq_zero.mp h1 with hdiv0 | hfp0
      · exact (div_eq_zero_iff.mp hdiv0).resolve_right (hG_pos t ht s hs).ne'
      · rw [← hfix] at hfp0
        have hGpos := hG_pos t ht s hs
        have hfp_pos : 0 < fixedPointOpZero T G (H M) t s := by
          rw [fixedPointOpZero_def]; exact div_pos hGpos hI_pos
        linarith
    exact (hH_pos_le M hM_gt hle t ht s hs).ne' hH_zero
  refine ⟨⟨fun M hM ↦ (hgt M hM).le, fun b hb ↦ ?_⟩, fun hM₀ ↦ (hgt M₀ hM₀).false⟩
  by_contra hblt; push Not at hblt
  obtain ⟨M, ⟨hM1, hM2⟩, t, ht, s, hs, hzero, hI⟩ := h_above (b - M₀) (sub_pos.mpr hblt)
  have hcM := hH_cont M (hM_bar.trans hM1) t (Ioo_subset_Icc_self ht) s hs
  have hfp := fixedPointOp_eq_of_zero_of_tendsto_right hn (sysH M (hM_bar.trans hM1)) sysG
    (update_tail_eq hn M_tail M 0) (Ioo_subset_Icc_self ht) hs
    hcM.1 (by simpa only [update_eq_self_fin] using hcM.2) hI hzero
  rw [update_eq_self_fin, update_eq_self_fin, fixedPointOp_zero_eq] at hfp
  have hMS : M ∈ S := ⟨hM_bar.trans hM1, t, ht, s, hs, hfp⟩
  linarith [hb hMS]

end

end Papers.arxiv_2501_11652
