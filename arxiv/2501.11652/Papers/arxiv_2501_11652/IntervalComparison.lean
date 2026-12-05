module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_11652.Defs

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# General Interval Non-Reflection Comparison Framework (Remark 4.4)

This module formalizes Remark 4.4 of `arXiv:2501.11652v2`: the parameter-variation identity and
monotonicity / sign-separation criteria for first-order non-reflection nonlocal boundary value
problems `v'(t) + a₀(t) v(t) + M v([t]) = σ(t)` on a general interval `[a, b]` closed under `[·]`.

## Main declarations

- `Papers.arxiv_2501_11652.IsIntervalNonlocalBVPSol`, `IsIntervalParamBVPSystem`: solution
  predicate and Green's-kernel BVP system on `[a, b]` without reflection.
- `Papers.arxiv_2501_11652.operator_eq_of_isIntervalParamBVPSystem`,
  `greenKernel_interval_param_variation_ae`,
  `greenKernel_interval_param_variation_of_continuousAt`: operator and kernel variation identities
  on `[a, b]`.
- `Papers.arxiv_2501_11652.greenKernel_interval_strictAnti_in_M_of_pos`,
  `greenKernel_interval_strictAnti_in_M_of_neg`, `param_lt_of_interval_greenKernel_neg_pos_M`:
  monotonicity and sign-separation theorems on `[a, b]`.

## Source correspondence

Formalized from `arXiv:2501.11652v2` (`Artigo-reflection-piecewise-periodico-v2.tex`), Remark 4.4
(compiled lines 830–832).
-/

open MeasureTheory Set Filter Topology
open scoped Function

namespace Papers.arxiv_2501_11652

public section

private theorem intervalIntegrable_of_integrableOn_Icc_int {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf

private theorem integrableOn_of_bdd_aeMeas_int {a b : ℝ} {K : ℝ → ℝ}
    (hK_bdd : ∃ C : ℝ, ∀ s ∈ Icc a b, |K s| ≤ C)
    (hK_meas : AEStronglyMeasurable K (volume.restrict (Icc a b))) :
    IntegrableOn K (Icc a b) := by
  rcases hK_bdd with ⟨C, hC⟩
  refine Integrable.mono' (integrableOn_const (C := max C 0) measure_Icc_lt_top.ne) hK_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs]; exact (hC s hs).trans (le_max_left C 0)

private theorem integrableOn_truncZero_comp_int {a b : ℝ} {f : ℝ → ℝ} :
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

private theorem fubini_swap_Icc_int {a b : ℝ} (hab : a ≤ b) {K : ℝ → ℝ → ℝ} {σ : ℝ → ℝ}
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

private theorem integrableOn_inner_of_bdd_int {a b : ℝ} {K : ℝ → ℝ → ℝ}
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

private theorem ae_eq_of_forall_integral_mul_eq_int {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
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

private theorem intervalIntegrable_inner_mul_sigma_int {a b : ℝ} (hab : a ≤ b) {K σ : ℝ → ℝ}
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
  exact intervalIntegrable_of_integrableOn_Icc_int hab hint

private theorem integrableOn_product_of_sys_bdd_int {a b : ℝ} {K₁ K₀ : ℝ → ℝ}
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

private theorem eq_of_ae_eq_continuousAt_int {a b s : ℝ} {f g : ℝ → ℝ}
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

private theorem intervalIntegral_pos_of_ae_pos_int {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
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

/-- Solutions of the first-order non-reflection nonlocal boundary value problem on `[a, b]`:
`v'(t) + a₀(t) v(t) + M v([t]) = σ(t)` a.e. on `[a, b]`, `α₀ v(a) + β₀ v(b) = 0`,
`v ∈ AC([a, b])`. -/
@[expose] def IsIntervalNonlocalBVPSol (a₀ : ℝ → ℝ) (α₀ β₀ a b M : ℝ)
    (σ v : ℝ → ℝ) : Prop :=
  InSobolevW1 1 a b v ∧
    (∀ᵐ t ∂volume.restrict (Icc a b),
      LinearDiffOp 1 (fun _ ↦ a₀) a b v t + M * v (truncZero t) = σ t) ∧
    TwoPointBC 1 (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) a b v 0 = 0

/-- First-order parameter-dependent piecewise-constant BVP system on `[a, b]` without reflection,
assuming `truncZero` maps `[a, b]` into `[a, b]`. -/
structure IsIntervalParamBVPSystem (a₀ : ℝ → ℝ) (α₀ β₀ a b M : ℝ)
    (H : ℝ → ℝ → ℝ) : Prop where
  /-- Interval ordering `a < b`. -/
  hab : a < b
  /-- Closure of `[a, b]` under `truncZero` (e.g. `[0, T]` with `0 < T` or `[-T, T]`). -/
  trunc_mem : ∀ r ∈ Icc a b, (truncZero r : ℝ) ∈ Icc a b
  /-- Boundedness of `H` on `[a, b] × [a, b]`. -/
  bdd : ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |H t s| ≤ C
  /-- Product measurability of `H` on `[a, b] × [a, b]`. -/
  meas : AEStronglyMeasurable (Function.uncurry H)
    ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))
  /-- Slicewise measurability of `H(t, ·)` on `[a, b]`. -/
  slice_meas : ∀ t ∈ Icc a b, AEStronglyMeasurable (H t) (volume.restrict (Icc a b))
  /-- Slicewise measurability of `r ↦ H([r], s)` on `[a, b]`. -/
  tr_slice_meas : ∀ s ∈ Icc a b,
    AEStronglyMeasurable (fun r ↦ H (truncZero r) s) (volume.restrict (Icc a b))
  /-- Product measurability of `(r, s) ↦ H([r], s)` on `[a, b]^2`. -/
  tr_meas : AEStronglyMeasurable (Function.uncurry fun r s ↦ H (truncZero r) s)
    ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))
  /-- Integral representation solves the BVP on `[a, b]` for all `σ ∈ L¹([a, b])`. -/
  sol : ∀ σ : ℝ → ℝ, IntegrableOn σ (Icc a b) →
    IsIntervalNonlocalBVPSol a₀ α₀ β₀ a b M σ (fun t ↦ ∫ s in a..b, H t s * σ s)
  /-- Uniqueness of solutions on `[a, b]`. -/
  uniq : ∀ σ : ℝ → ℝ, IntegrableOn σ (Icc a b) → ∀ v w : ℝ → ℝ,
    IsIntervalNonlocalBVPSol a₀ α₀ β₀ a b M σ v →
    IsIntervalNonlocalBVPSol a₀ α₀ β₀ a b M σ w → EqOn v w (Icc a b)

/-- Operator variation identity on `[a, b]` derived from two `IsIntervalParamBVPSystem`s. -/
theorem operator_eq_of_isIntervalParamBVPSystem {a₀ : ℝ → ℝ} {α₀ β₀ a b M₀ M₁ : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₀ H₀)
    (sys₁ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₁ H₁)
    {t : ℝ} (ht : t ∈ Icc a b) {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Icc a b)) :
    (∫ s in a..b, H₀ t s * σ s) =
      (∫ s in a..b, H₁ t s * σ s) +
      (M₁ - M₀) * ∫ r in a..b, H₁ t r * (∫ s in a..b, H₀ (truncZero r) s * σ s) := by
  let v₀ : ℝ → ℝ := fun x ↦ ∫ s in a..b, H₀ x s * σ s
  have hv₀ := sys₀.sol σ hσ
  have hv₀_tr_int : IntegrableOn (fun r ↦ v₀ (truncZero r)) (Icc a b) :=
    integrableOn_truncZero_comp_int
  let f : ℝ → ℝ := fun r ↦ σ r + (M₁ - M₀) * v₀ (truncZero r)
  have hf_int : IntegrableOn f (Icc a b) := hσ.add (hv₀_tr_int.const_mul _)
  have hv₀_sol₁ : IsIntervalNonlocalBVPSol a₀ α₀ β₀ a b M₁ f v₀ := by
    refine ⟨hv₀.1, ?_, hv₀.2.2⟩
    filter_upwards [hv₀.2.1] with r hr
    dsimp only [f]; linarith [hr]
  have hv₁_sol := sys₁.sol f hf_int
  have hv₀_eq := sys₁.uniq f hf_int v₀ (fun x ↦ ∫ s in a..b, H₁ x s * f s)
    hv₀_sol₁ hv₁_sol ht
  dsimp only [v₀] at hv₀_eq; rw [hv₀_eq]
  rcases sys₁.bdd with ⟨C₁, hC₁⟩
  have hmul_int : ∀ g : ℝ → ℝ, IntegrableOn g (Icc a b) →
      IntervalIntegrable (fun r ↦ H₁ t r * g r) volume a b := fun g hg ↦ by
    refine intervalIntegrable_of_integrableOn_Icc_int sys₁.hab.le ?_
    refine Integrable.mono' (hg.norm.const_mul (max C₁ 0)) ((sys₁.slice_meas t ht).mul hg.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hC₁ t ht r hr).trans (le_max_left _ _)) (abs_nonneg _)
  have h_exp : (fun r ↦ H₁ t r * f r) =
      fun r ↦ H₁ t r * σ r + (M₁ - M₀) * (H₁ t r * v₀ (truncZero r)) := by
    ext r; simp only [f]; ring
  rw [h_exp, intervalIntegral.integral_add (hmul_int σ hσ) ((hmul_int _ hv₀_tr_int).const_mul _),
    intervalIntegral.integral_const_mul]

/-- Parameter-variation identity a.e. on `[a, b]` for two `IsIntervalParamBVPSystem`s. -/
theorem greenKernel_interval_param_variation_ae {a₀ : ℝ → ℝ} {α₀ β₀ a b M₀ M₁ : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₀ H₀)
    (sys₁ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₁ H₁)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (fun s ↦ H₀ t s) =ᵐ[volume.restrict (Icc a b)] fun s ↦
      H₁ t s + (M₁ - M₀) * ∫ r in a..b, H₁ t r * H₀ (truncZero r) s := by
  have hab := sys₀.hab.le
  rcases sys₀.bdd with ⟨C₀, hC₀⟩; rcases sys₁.bdd with ⟨C₁, hC₁⟩
  have hH₀_int : IntegrableOn (H₀ t) (Icc a b) :=
    integrableOn_of_bdd_aeMeas_int ⟨C₀, hC₀ t ht⟩ (sys₀.slice_meas t ht)
  have hH₁_int : IntegrableOn (H₁ t) (Icc a b) :=
    integrableOn_of_bdd_aeMeas_int ⟨C₁, hC₁ t ht⟩ (sys₁.slice_meas t ht)
  have hK_bdd : ∃ C : ℝ, ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, |H₁ t r * H₀ (truncZero r) s| ≤ C := by
    refine ⟨max C₁ 0 * max C₀ 0, fun r hr s hs ↦ ?_⟩; rw [abs_mul]
    exact mul_le_mul ((hC₁ t ht r hr).trans (le_max_left _ _))
      ((hC₀ (truncZero r) (sys₀.trunc_mem r hr) s hs).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hprod_meas : AEStronglyMeasurable (Function.uncurry fun r s ↦ H₁ t r * H₀ (truncZero r) s)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) :=
    (sys₁.slice_meas t ht).comp_fst.mul sys₀.tr_meas
  have hint : IntegrableOn (fun s ↦ ∫ r in a..b, H₁ t r * H₀ (truncZero r) s) (Icc a b) :=
    integrableOn_inner_of_bdd_int hK_bdd hprod_meas
  have hRHS_int : IntegrableOn (fun s ↦ H₁ t s +
      (M₁ - M₀) * ∫ r in a..b, H₁ t r * H₀ (truncZero r) s) (Icc a b) :=
    hH₁_int.add (hint.const_mul _)
  refine ae_eq_of_forall_integral_mul_eq_int hab hH₀_int hRHS_int fun σ hσ ↦ ?_
  rw [operator_eq_of_isIntervalParamBVPSystem sys₀ sys₁ ht hσ]
  have hswap : ∫ r in a..b, H₁ t r * (∫ s in a..b, H₀ (truncZero r) s * σ s) =
      ∫ s in a..b, (∫ r in a..b, H₁ t r * H₀ (truncZero r) s) * σ s := by
    have h1 : ∀ r, H₁ t r * (∫ s in a..b, H₀ (truncZero r) s * σ s) =
        ∫ s in a..b, (H₁ t r * H₀ (truncZero r) s) * σ s := fun r ↦ by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
    simp_rw [h1]; exact fubini_swap_Icc_int hab hK_bdd hprod_meas hσ
  have hH₁σ : IntervalIntegrable (fun s ↦ H₁ t s * σ s) volume a b := by
    refine intervalIntegrable_of_integrableOn_Icc_int hab (Integrable.mono'
      (hσ.norm.const_mul (max C₁ 0)) (hH₁_int.1.mul hσ.1) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hC₁ t ht s hs).trans (le_max_left _ _)) (abs_nonneg _)
  have htrσ : IntervalIntegrable
      (fun s ↦ ((M₁ - M₀) * ∫ r in a..b, H₁ t r * H₀ (truncZero r) s) * σ s) volume a b := by
    rcases hK_bdd with ⟨C, hC⟩
    refine intervalIntegrable_inner_mul_sigma_int hab (C := max C 0 * (b - a)) hint
      (fun s hs ↦ ?_) hσ
    rw [← Real.norm_eq_abs]
    calc ‖∫ r in a..b, H₁ t r * H₀ (truncZero r) s‖
        ≤ max C 0 * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
          rw [Set.uIoc_of_le hab] at hr; rw [Real.norm_eq_abs]
          exact (hC r (Ioc_subset_Icc_self hr) s hs).trans (le_max_left _ _)
      _ = max C 0 * (b - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  have hexp : (fun s ↦ (H₁ t s + (M₁ - M₀) * ∫ r in a..b, H₁ t r * H₀ (truncZero r) s) * σ s) =
      fun s ↦ H₁ t s * σ s + ((M₁ - M₀) * ∫ r in a..b, H₁ t r * H₀ (truncZero r) s) * σ s := by
    ext s; ring
  rw [hexp, intervalIntegral.integral_add hH₁σ htrσ, hswap, ← intervalIntegral.integral_const_mul]
  congr 1; congr 1; ext s; ring

/-- Pointwise parameter-variation identity on `[a, b]` at any interior continuity point
`s ∈ (a, b)`. -/
theorem greenKernel_interval_param_variation_of_continuousAt {a₀ : ℝ → ℝ}
    {α₀ β₀ a b M₀ M₁ : ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₀ H₀)
    (sys₁ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₁ H₁) {t s : ℝ}
    (ht : t ∈ Icc a b) (hs : s ∈ Ioo a b)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ - M₀) * ∫ r in a..b, H₁ t r * H₀ (truncZero r) u) s) :
    H₀ t s = H₁ t s + (M₁ - M₀) * ∫ r in a..b, H₁ t r * H₀ (truncZero r) s :=
  eq_of_ae_eq_continuousAt_int hs (greenKernel_interval_param_variation_ae sys₀ sys₁ ht) hcL hcR

private lemma isInterval_prod_int {a₀ : ℝ → ℝ} {α₀ β₀ a b M₀ M₁ : ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₀ H₀)
    (sys₁ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₁ H₁)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    IntegrableOn (fun r ↦ H₁ t r * H₀ (truncZero r) s) (Icc a b) := by
  rcases sys₁.bdd with ⟨C₁, hC₁⟩; rcases sys₀.bdd with ⟨C₀, hC₀⟩
  exact integrableOn_product_of_sys_bdd_int (sys₁.slice_meas t ht)
    (sys₀.tr_slice_meas s hs) (hC₁ t ht)
    (fun r hr ↦ hC₀ (truncZero r) (sys₀.trunc_mem r hr) s hs)

/-- Strict decrease in `M` on `[a, b]` for positive Green's kernels, derived from
`IsIntervalParamBVPSystem`. -/
theorem greenKernel_interval_strictAnti_in_M_of_pos {a₀ : ℝ → ℝ} {α₀ β₀ a b M₀ M₁ : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₀ H₀)
    (sys₁ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₁ H₁) (hM : M₀ < M₁) {t s : ℝ}
    (ht : t ∈ Icc a b) (hs : s ∈ Ioo a b)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ - M₀) * ∫ r in a..b, H₁ t r * H₀ (truncZero r) u) s)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo a b), 0 < H₁ t r)
    (hH₀_pos : ∀ᵐ r ∂volume.restrict (Ioo a b), 0 < H₀ (truncZero r) s) :
    H₁ t s < H₀ t s := by
  have hvar := greenKernel_interval_param_variation_of_continuousAt sys₀ sys₁ ht hs hcL hcR
  have hint := isInterval_prod_int sys₀ sys₁ ht (Ioo_subset_Icc_self hs)
  have hprod : ∀ᵐ r ∂volume.restrict (Ioo a b), 0 < H₁ t r * H₀ (truncZero r) s := by
    filter_upwards [hH₁_pos, hH₀_pos] with _ h1 h2; exact mul_pos h1 h2
  have hmul := mul_pos (sub_pos.mpr hM) (intervalIntegral_pos_of_ae_pos_int sys₀.hab hint hprod)
  linarith

/-- Strict decrease in `M` on `[a, b]` for negative Green's kernels, derived from
`IsIntervalParamBVPSystem`. -/
theorem greenKernel_interval_strictAnti_in_M_of_neg {a₀ : ℝ → ℝ} {α₀ β₀ a b M₀ M₁ : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₀ H₀)
    (sys₁ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₁ H₁) (hM : M₀ < M₁) {t s : ℝ}
    (ht : t ∈ Icc a b) (hs : s ∈ Ioo a b)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ - M₀) * ∫ r in a..b, H₁ t r * H₀ (truncZero r) u) s)
    (hH₁_neg : ∀ᵐ r ∂volume.restrict (Ioo a b), H₁ t r < 0)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo a b), H₀ (truncZero r) s < 0) :
    H₁ t s < H₀ t s := by
  have hvar := greenKernel_interval_param_variation_of_continuousAt sys₀ sys₁ ht hs hcL hcR
  have hint := isInterval_prod_int sys₀ sys₁ ht (Ioo_subset_Icc_self hs)
  have hprod : ∀ᵐ r ∂volume.restrict (Ioo a b), 0 < H₁ t r * H₀ (truncZero r) s := by
    filter_upwards [hH₁_neg, hH₀_neg] with _ h1 h2; exact mul_pos_of_neg_of_neg h1 h2
  have hmul := mul_pos (sub_pos.mpr hM) (intervalIntegral_pos_of_ae_pos_int sys₀.hab hint hprod)
  linarith

/-- Parameter ordering `M₀ < M₁` on `[a, b]` when `H₀ < 0 < H₁`, derived from
`IsIntervalParamBVPSystem`. -/
theorem param_lt_of_interval_greenKernel_neg_pos_M {a₀ : ℝ → ℝ} {α₀ β₀ a b M₀ M₁ : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₀ H₀)
    (sys₁ : IsIntervalParamBVPSystem a₀ α₀ β₀ a b M₁ H₁) {t s : ℝ}
    (ht : t ∈ Icc a b) (hs : s ∈ Ioo a b)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ - M₀) * ∫ r in a..b, H₁ t r * H₀ (truncZero r) u) s)
    (hH₀_pt : H₀ t s < 0) (hH₁_pt : 0 < H₁ t s)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo a b), 0 < H₁ t r)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo a b), H₀ (truncZero r) s < 0) :
    M₀ < M₁ := by
  have hvar := greenKernel_interval_param_variation_of_continuousAt sys₀ sys₁ ht hs hcL hcR
  have hint := isInterval_prod_int sys₀ sys₁ ht (Ioo_subset_Icc_self hs)
  have hneg_prod : ∀ᵐ r ∂volume.restrict (Ioo a b), 0 < -(H₁ t r * H₀ (truncZero r) s) := by
    filter_upwards [hH₁_pos, hH₀_neg] with _ h1 h2; nlinarith
  have hpos := intervalIntegral_pos_of_ae_pos_int sys₀.hab hint.neg hneg_prod
  change 0 < ∫ r in a..b, -(H₁ t r * H₀ (truncZero r) s) at hpos
  rw [intervalIntegral.integral_neg] at hpos
  by_contra hle; push Not at hle
  have hnonneg : 0 ≤ (M₁ - M₀) * ∫ r in a..b, H₁ t r * H₀ (truncZero r) s :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (by linarith)
  linarith

end

end Papers.arxiv_2501_11652
