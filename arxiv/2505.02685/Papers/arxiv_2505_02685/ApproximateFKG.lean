module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yumou Fei and Renato Ferreira Pinto Jr., "On the Spectral Expansion of Monotone Subsets of the
Hypercube", arXiv:2505.02685v2 (submitted 2026-07-03, updated 2026-07-07),
https://arxiv.org/abs/2505.02685. Original paper copyright (c) 2025-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2505_02685.FKGKernel

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Approximate FKG Inequality for Real-Valued Random Variables

Hoeffding covariance representation, variance and covariance kernel bounds, the approximate FKG
covariance inequality $\mathrm{Cov}(X, Y) \ge -\sqrt{(1 - c)\,\mathrm{Var}(X)\,\mathrm{Var}(Y)}$
for $X, Y \in L^2(P)$, and the sharp three-point grid equality witness on $\{0, 2, 3\}^2$ from
Section 2 of `arXiv:2505.02685v2`.

## Main declarations

- `covariance_eq_integral_tail_sub`, `ofReal_variance_eq_fkgKernel`,
  `fkgKernel_tailPushforward_lt_top`, `variance_eq_toReal_fkgKernel`,
  `fkgKernel_tailPushforward_lt_top_of_memLp`, `neg_sqrt_mul_toReal_fkgKernel_le_covariance`.
- `neg_sqrt_one_sub_mul_variance_le_covariance`, `zero_le_covariance_of_forall_le_tail`,
  `neg_sqrt_one_sub_mul_variance_le_covariance_of_le_one`.
- `fkgSharpGridMeasure`, `isProbabilityMeasure_fkgSharpGridMeasure`,
  `memLp_fst_fkgSharpGridMeasure`, `memLp_snd_fkgSharpGridMeasure`,
  `tail_bound_fkgSharpGridMeasure`, `variance_fst_fkgSharpGridMeasure`,
  `variance_snd_fkgSharpGridMeasure`, `covariance_fkgSharpGridMeasure`,
  `covariance_fkgSharpGridMeasure_eq_neg_sqrt`.

## Source correspondence

- Section 2 (`\label{thm:FKG}`, lines 512–521) and Example (lines 535–540):
  `neg_sqrt_one_sub_mul_variance_le_covariance`, `zero_le_covariance_of_forall_le_tail`,
  `fkgSharpGridMeasure`, `covariance_fkgSharpGridMeasure_eq_neg_sqrt`.
- Subsection 2.1 (`\label{prop:Var-to-K}`, `\label{prop:Cov-to-K}`, lines 575–618):
  `ofReal_variance_eq_fkgKernel`, `neg_sqrt_mul_toReal_fkgKernel_le_covariance`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02685

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Hoeffding covariance identity and approximate FKG inequality -/

private lemma measureReal_ge_congr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X X' : Ω → ℝ} (hX : X =ᵐ[P] X') (a : ℝ) :
    P.real {ω | a ≤ X ω} = P.real {ω | a ≤ X' ω} := by
  have hset : ({ω | a ≤ X ω} : Set Ω) =ᵐ[P] {ω | a ≤ X' ω} :=
    hX.mono fun _ hω ↦ by simp [hω]
  rw [measureReal_def, measureReal_def, measure_congr hset]

private lemma measureReal_ge_inter_congr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') (a b : ℝ) :
    P.real {ω | a ≤ X ω ∧ b ≤ Y ω} = P.real {ω | a ≤ X' ω ∧ b ≤ Y' ω} := by
  have hset : ({ω | a ≤ X ω ∧ b ≤ Y ω} : Set Ω) =ᵐ[P] {ω | a ≤ X' ω ∧ b ≤ Y' ω} :=
    hX.mp (hY.mono fun _ hy hx ↦ by simp [hx, hy])
  rw [measureReal_def, measureReal_def, measure_congr hset]

private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    cov[X, Y; P] = cov[X', Y'; P] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  exact integral_congr_ae (hX.mp (hY.mono fun _ hy hx ↦ by simp [hx, hy]))

private noncomputable def stepDiff (u₁ u₂ a : ℝ) : ℝ :=
  (Set.Iic u₁).indicator 1 a - (Set.Iic u₂).indicator 1 a

private lemma stepDiff_of_le {u₁ u₂ : ℝ} (h : u₂ ≤ u₁) :
    stepDiff u₁ u₂ = (Set.Ioc u₂ u₁).indicator 1 := by
  ext a
  by_cases ha1 : a ≤ u₁
  · by_cases ha2 : a ≤ u₂
    · simp [stepDiff, ha1, ha2, show a ∉ Set.Ioc u₂ u₁ from fun hm ↦ not_lt_of_ge ha2 hm.1]
    · simp [stepDiff, ha1, ha2, show a ∈ Set.Ioc u₂ u₁ from ⟨lt_of_not_ge ha2, ha1⟩]
  · simp [stepDiff, ha1, show ¬ a ≤ u₂ from fun h2 ↦ ha1 (h2.trans h),
      show a ∉ Set.Ioc u₂ u₁ from fun hm ↦ ha1 hm.2]

private lemma stepDiff_swap (u₁ u₂ a : ℝ) : stepDiff u₁ u₂ a = -stepDiff u₂ u₁ a := by
  simp [stepDiff]

private lemma integrable_stepDiff (u₁ u₂ : ℝ) : Integrable (stepDiff u₁ u₂) volume := by
  have hIoc : ∀ a b : ℝ, Integrable ((Set.Ioc a b).indicator (1 : ℝ → ℝ)) volume := fun a b ↦
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  rcases le_total u₂ u₁ with h | h
  · rw [stepDiff_of_le h]; exact hIoc u₂ u₁
  · rw [funext (stepDiff_swap u₁ u₂), stepDiff_of_le h]; exact (hIoc u₁ u₂).neg

private lemma integral_stepDiff (u₁ u₂ : ℝ) : (∫ a, stepDiff u₁ u₂ a) = u₁ - u₂ := by
  rcases le_total u₂ u₁ with h | h
  · rw [stepDiff_of_le h, Pi.one_def, integral_indicator_const (1 : ℝ) measurableSet_Ioc,
      smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h)]
  · rw [funext (stepDiff_swap u₁ u₂), integral_neg, stepDiff_of_le h, Pi.one_def,
      integral_indicator_const (1 : ℝ) measurableSet_Ioc, smul_eq_mul, mul_one, measureReal_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr h), neg_sub]

private lemma integral_norm_stepDiff (u₁ u₂ : ℝ) : (∫ a, ‖stepDiff u₁ u₂ a‖) = |u₁ - u₂| := by
  rcases le_total u₂ u₁ with h | h
  · have hnorm : (fun a ↦ ‖stepDiff u₁ u₂ a‖) = (Set.Ioc u₂ u₁).indicator (fun _ ↦ (1 : ℝ)) := by
      ext a; rw [stepDiff_of_le h]; by_cases ha : a ∈ Set.Ioc u₂ u₁ <;> simp [ha]
    rw [hnorm, integral_indicator_const (1 : ℝ) measurableSet_Ioc, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]
  · have hnorm : (fun a ↦ ‖stepDiff u₁ u₂ a‖) = (Set.Ioc u₁ u₂).indicator (fun _ ↦ (1 : ℝ)) := by
      ext a; rw [stepDiff_swap u₁ u₂, norm_neg, stepDiff_of_le h]
      by_cases ha : a ∈ Set.Ioc u₁ u₂ <;> simp [ha]
    rw [hnorm, integral_indicator_const (1 : ℝ) measurableSet_Ioc, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr h),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

private lemma integral_prod_sub_mul_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    (∫ ω : Ω × Ω, (U ω.1 - U ω.2) * (V ω.1 - V ω.2) ∂(P.prod P)) = 2 * cov[U, V; P] := by
  let Uc : Ω → ℝ := fun ω ↦ U ω - P[U]
  let Vc : Ω → ℝ := fun ω ↦ V ω - P[V]
  have hUc : MemLp Uc 2 P := hU.sub (memLp_const _)
  have hVc : MemLp Vc 2 P := hV.sub (memLp_const _)
  have hIU : Integrable Uc P := hUc.integrable (by simp)
  have hIV : Integrable Vc P := hVc.integrable (by simp)
  have hIUV : Integrable (fun ω ↦ Uc ω * Vc ω) P := hUc.integrable_mul hVc
  have hmeanU : ∫ ω, Uc ω ∂P = 0 := by
    simp [Uc, integral_sub (hU.integrable (by simp)) (integrable_const _)]
  have hmeanV : ∫ ω, Vc ω ∂P = 0 := by
    simp [Vc, integral_sub (hV.integrable (by simp)) (integrable_const _)]
  have hpt : ∀ ω : Ω × Ω, (U ω.1 - U ω.2) * (V ω.1 - V ω.2) =
      (Uc ω.1 * Vc ω.1 + Uc ω.2 * Vc ω.2) - (Uc ω.1 * Vc ω.2 + Vc ω.1 * Uc ω.2) := fun _ ↦ by
    simp only [Uc, Vc]; ring
  simp_rw [hpt]
  have h1 : Integrable (fun ω : Ω × Ω ↦ Uc ω.1 * Vc ω.1) (P.prod P) := hIUV.comp_fst P
  have h2 : Integrable (fun ω : Ω × Ω ↦ Uc ω.2 * Vc ω.2) (P.prod P) := hIUV.comp_snd P
  have h3 : Integrable (fun ω : Ω × Ω ↦ Uc ω.1 * Vc ω.2) (P.prod P) := hIU.mul_prod hIV
  have h4 : Integrable (fun ω : Ω × Ω ↦ Vc ω.1 * Uc ω.2) (P.prod P) := hIV.mul_prod hIU
  have h12 : Integrable (fun ω : Ω × Ω ↦ Uc ω.1 * Vc ω.1 + Uc ω.2 * Vc ω.2) (P.prod P) :=
    h1.add h2
  have h34 : Integrable (fun ω : Ω × Ω ↦ Uc ω.1 * Vc ω.2 + Vc ω.1 * Uc ω.2) (P.prod P) :=
    h3.add h4
  rw [integral_sub h12 h34, integral_add h1 h2, integral_add h3 h4,
    integral_fun_fst (fun ω ↦ Uc ω * Vc ω), integral_fun_snd (fun ω ↦ Uc ω * Vc ω),
    integral_prod_mul Uc Vc, integral_prod_mul Vc Uc, hmeanU, hmeanV]
  simp only [probReal_univ, one_smul, mul_zero, add_zero, sub_zero, covariance]; ring

private lemma hoeffding_measurable_aux {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXm : Measurable X) (hYm : Measurable Y)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun p : ℝ × ℝ ↦
        P.real {ω | p.1 ≤ X ω ∧ p.2 ≤ Y ω} - P.real {ω | p.1 ≤ X ω} * P.real {ω | p.2 ≤ Y ω})
      (volume.prod volume) ∧ cov[X, Y; P] = ∫ p : ℝ × ℝ,
        (P.real {ω | p.1 ≤ X ω ∧ p.2 ≤ Y ω} - P.real {ω | p.1 ≤ X ω} * P.real {ω | p.2 ≤ Y ω})
        ∂(volume.prod volume) := by
  let F : (Ω × Ω) → (ℝ × ℝ) → ℝ := fun ω p ↦
    stepDiff (X ω.1) (X ω.2) p.1 * stepDiff (Y ω.1) (Y ω.2) p.2
  have hStep_meas : ∀ {Z : Ω → ℝ}, Measurable Z →
      Measurable fun q : (Ω × Ω) × ℝ ↦ stepDiff (Z q.1.1) (Z q.1.2) q.2 := fun {Z} hZm ↦ by
    have hEq : (fun q : (Ω × Ω) × ℝ ↦ stepDiff (Z q.1.1) (Z q.1.2) q.2) =
        {q : (Ω × Ω) × ℝ | q.2 ≤ Z q.1.1}.indicator 1 -
          {q : (Ω × Ω) × ℝ | q.2 ≤ Z q.1.2}.indicator 1 := by
      ext ⟨⟨ω₁, ω₂⟩, a⟩; simp [stepDiff, Set.indicator]
    rw [hEq]
    exact (measurable_const.indicator (measurableSet_le measurable_snd
      (hZm.comp (measurable_fst.comp measurable_fst)))).sub (measurable_const.indicator
        (measurableSet_le measurable_snd (hZm.comp (measurable_snd.comp measurable_fst))))
  have hF_meas : Measurable (Function.uncurry F) :=
    (hStep_meas hXm |>.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hStep_meas hYm |>.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hF_int : Integrable (Function.uncurry F) ((P.prod P).prod (volume.prod volume)) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun ω ↦
      (integrable_stepDiff (X ω.1) (X ω.2)).mul_prod (integrable_stepDiff (Y ω.1) (Y ω.2)), ?_⟩
    change Integrable (fun ω : Ω × Ω ↦ ∫ p : ℝ × ℝ, ‖F ω p‖ ∂(volume.prod volume)) (P.prod P)
    have hnorm_eq : (fun ω : Ω × Ω ↦ ∫ p : ℝ × ℝ, ‖F ω p‖ ∂(volume.prod volume)) =
        fun ω : Ω × Ω ↦ ‖X ω.1 - X ω.2‖ * ‖Y ω.1 - Y ω.2‖ := by
      ext ω; simp only [F, norm_mul]
      rw [integral_prod_mul (fun a ↦ ‖stepDiff (X ω.1) (X ω.2) a‖)
        (fun b ↦ ‖stepDiff (Y ω.1) (Y ω.2) b‖), integral_norm_stepDiff, integral_norm_stepDiff,
        Real.norm_eq_abs, Real.norm_eq_abs]
    rw [hnorm_eq]
    exact (((hX.comp_fst P).sub (hX.comp_snd P)).norm).integrable_mul
      (((hY.comp_fst P).sub (hY.comp_snd P)).norm)
  have hside1 : (∫ ω : Ω × Ω, ∫ p : ℝ × ℝ, F ω p ∂(volume.prod volume) ∂(P.prod P)) =
      2 * cov[X, Y; P] := by
    have hp : ∀ ω : Ω × Ω, (∫ p : ℝ × ℝ, F ω p ∂(volume.prod volume)) =
        (X ω.1 - X ω.2) * (Y ω.1 - Y ω.2) := fun ω ↦ by
      rw [integral_prod_mul (stepDiff (X ω.1) (X ω.2)) (stepDiff (Y ω.1) (Y ω.2)),
        integral_stepDiff, integral_stepDiff]
    simp_rw [hp]; exact integral_prod_sub_mul_sub P hX hY
  let D : ℝ × ℝ → ℝ := fun p ↦
    P.real {ω | p.1 ≤ X ω ∧ p.2 ≤ Y ω} - P.real {ω | p.1 ≤ X ω} * P.real {ω | p.2 ≤ Y ω}
  have hside2_pt : ∀ p : ℝ × ℝ, (∫ ω : Ω × Ω, F ω p ∂(P.prod P)) = 2 * D p := by
    rintro ⟨a, b⟩
    let IX : Ω → ℝ := {ω | a ≤ X ω}.indicator (fun _ ↦ 1)
    let IY : Ω → ℝ := {ω | b ≤ Y ω}.indicator (fun _ ↦ 1)
    have hA : MeasurableSet {ω | a ≤ X ω} := measurableSet_le measurable_const hXm
    have hB : MeasurableSet {ω | b ≤ Y ω} := measurableSet_le measurable_const hYm
    have hIX : MemLp IX 2 P := MemLp.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by by_cases h : a ≤ X ω <;> simp [IX, h])
    have hIY : MemLp IY 2 P := MemLp.of_bound (measurable_const.indicator hB).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by by_cases h : b ≤ Y ω <;> simp [IY, h])
    have hF_eq : (fun ω : Ω × Ω ↦ F ω (a, b)) =
        fun ω : Ω × Ω ↦ (IX ω.1 - IX ω.2) * (IY ω.1 - IY ω.2) := by
      ext ω; simp [F, stepDiff, IX, IY, Set.indicator]
    have hprod_ind : IX * IY = ({ω | a ≤ X ω} ∩ {ω | b ≤ Y ω}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases ha : a ≤ X ω <;> by_cases hb : b ≤ Y ω <;> simp [IX, IY, ha, hb]
    rw [hF_eq, integral_prod_sub_mul_sub P hIX hIY, covariance_eq_sub hIX hIY, hprod_ind,
      integral_indicator_const (1 : ℝ) (hA.inter hB), integral_indicator_const (1 : ℝ) hA,
      integral_indicator_const (1 : ℝ) hB]
    simp only [smul_eq_mul, mul_one]; rfl
  have h2D_int : Integrable (fun p : ℝ × ℝ ↦ 2 * D p) (volume.prod volume) := by
    have h : Integrable (fun p : ℝ × ℝ ↦ ∫ ω : Ω × Ω, F ω p ∂(P.prod P)) (volume.prod volume) :=
      hF_int.swap.integral_prod_left
    rwa [funext hside2_pt] at h
  refine ⟨by simpa using h2D_int.const_mul (1 / 2 : ℝ), ?_⟩
  have hswap := integral_integral_swap hF_int
  rw [hside1] at hswap; simp_rw [hside2_pt] at hswap; rw [integral_const_mul] at hswap; linarith

private lemma integrable_prod_tail_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun p : ℝ × ℝ ↦
        P.real {ω | p.1 ≤ X ω ∧ p.2 ≤ Y ω} - P.real {ω | p.1 ≤ X ω} * P.real {ω | p.2 ≤ Y ω})
      (volume.prod volume) := by
  have hXX' : X =ᵐ[P] hX.aemeasurable.mk X := hX.aemeasurable.ae_eq_mk
  have hYY' : Y =ᵐ[P] hY.aemeasurable.mk Y := hY.aemeasurable.ae_eq_mk
  have hEq : (fun p : ℝ × ℝ ↦
      P.real {ω | p.1 ≤ X ω ∧ p.2 ≤ Y ω} - P.real {ω | p.1 ≤ X ω} * P.real {ω | p.2 ≤ Y ω}) =
      fun p : ℝ × ℝ ↦ P.real {ω | p.1 ≤ hX.aemeasurable.mk X ω ∧ p.2 ≤ hY.aemeasurable.mk Y ω} -
        P.real {ω | p.1 ≤ hX.aemeasurable.mk X ω} * P.real {ω | p.2 ≤ hY.aemeasurable.mk Y ω} := by
    ext ⟨a, b⟩; rw [measureReal_ge_inter_congr P hXX' hYY' a b, measureReal_ge_congr P hXX' a,
      measureReal_ge_congr P hYY' b]
  rw [hEq]
  exact (hoeffding_measurable_aux P hX.aemeasurable.measurable_mk hY.aemeasurable.measurable_mk
    (hX.ae_eq hXX') (hY.ae_eq hYY')).1

/-- **Hoeffding's covariance identity**: for any real-valued random variables $X, Y \in L^2(P)$ on
a probability space $(\Omega, P)$,
$$\mathrm{Cov}(X, Y)
  = \int_{\mathbb{R}} \int_{\mathbb{R}}
    \bigl(P(X \ge a, Y \ge b) - P(X \ge a)\, P(Y \ge b)\bigr)\,\mathrm{d}b\,\mathrm{d}a.$$ -/
theorem covariance_eq_integral_tail_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] = ∫ a : ℝ, ∫ b : ℝ,
      (P.real {ω | a ≤ X ω ∧ b ≤ Y ω} - P.real {ω | a ≤ X ω} * P.real {ω | b ≤ Y ω}) := by
  have hXX' : X =ᵐ[P] hX.aemeasurable.mk X := hX.aemeasurable.ae_eq_mk
  have hYY' : Y =ᵐ[P] hY.aemeasurable.mk Y := hY.aemeasurable.ae_eq_mk
  obtain ⟨hInt', hCov'⟩ := hoeffding_measurable_aux P hX.aemeasurable.measurable_mk
    hY.aemeasurable.measurable_mk (hX.ae_eq hXX') (hY.ae_eq hYY')
  rw [covariance_congr_ae P hXX' hYY', hCov', integral_prod _ hInt']
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦
    integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_))
  dsimp only
  rw [← measureReal_ge_inter_congr P hXX' hYY' a b, ← measureReal_ge_congr P hXX' a,
    ← measureReal_ge_congr P hYY' b]

private lemma lintegral_prod_tailPushforward {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) {g : unitInterval → unitInterval → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    (∫⁻ x, ∫⁻ y, g x y ∂(tailPushforward P Y) ∂(tailPushforward P X)) =
      ∫⁻ p : ℝ × ℝ, g (tailProb P X p.1) (tailProb P Y p.2) ∂(volume.prod volume) := by
  have hY_meas : Measurable (tailProb P Y) := measurable_tailProb P Y
  have hX_meas : Measurable (tailProb P X) := measurable_tailProb P X
  have houter : Measurable fun x : unitInterval ↦ ∫⁻ y, g x y ∂(tailPushforward P Y) := by
    have hEq : (fun x : unitInterval ↦ ∫⁻ y, g x y ∂(tailPushforward P Y)) =
        fun x : unitInterval ↦ ∫⁻ b : ℝ, g x (tailProb P Y b) ∂volume :=
      funext fun x ↦ lintegral_tailPushforward P Y hg.of_uncurry_left
    rw [hEq]
    exact (hg.comp (measurable_fst.prodMk (hY_meas.comp measurable_snd))).lintegral_prod_right'
  have hp_meas : Measurable fun p : ℝ × ℝ ↦ g (tailProb P X p.1) (tailProb P Y p.2) :=
    hg.comp ((hX_meas.comp measurable_fst).prodMk (hY_meas.comp measurable_snd))
  rw [lintegral_tailPushforward P X houter, lintegral_prod _ hp_meas.aemeasurable]
  exact lintegral_congr fun a ↦ lintegral_tailPushforward P Y hg.of_uncurry_left

/-- For $X \in L^2(P)$, the `ℝ≥0∞`-embedded variance equals $K_0(\alpha, \alpha^{\mathsf{R}})$,
where $\alpha$ is `tailPushforward P X`. -/
theorem ofReal_variance_eq_fkgKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ENNReal.ofReal Var[X; P] =
      fkgKernel 0 (tailPushforward P X) (reverseUnitMeasure (tailPushforward P X)) := by
  have hpt : ∀ a b : ℝ,
      P.real {ω | a ≤ X ω ∧ b ≤ X ω} - P.real {ω | a ≤ X ω} * P.real {ω | b ≤ X ω} =
        min ((tailProb P X a : ℝ) * (1 - (tailProb P X b : ℝ)))
          ((tailProb P X b : ℝ) * (1 - (tailProb P X a : ℝ))) := fun a b ↦ by
    have hset : {ω | a ≤ X ω ∧ b ≤ X ω} = {ω | max a b ≤ X ω} := by ext ω; simp [max_le_iff]
    rw [hset, coe_tailProb, coe_tailProb]
    rcases le_total a b with hab | hab
    · have hanti : P.real {ω | b ≤ X ω} ≤ P.real {ω | a ≤ X ω} := antitone_tailProb P X hab
      rw [max_eq_right hab, min_eq_right (by nlinarith)]; ring
    · have hanti : P.real {ω | a ≤ X ω} ≤ P.real {ω | b ≤ X ω} := antitone_tailProb P X hab
      rw [max_eq_left hab, min_eq_left (by nlinarith)]; ring
  have hInt := integrable_prod_tail_sub P hX hX
  have hnn : 0 ≤ᵐ[volume.prod volume] fun p : ℝ × ℝ ↦
      P.real {ω | p.1 ≤ X ω ∧ p.2 ≤ X ω} - P.real {ω | p.1 ≤ X ω} * P.real {ω | p.2 ≤ X ω} := by
    refine Filter.Eventually.of_forall fun ⟨a, b⟩ ↦ ?_
    dsimp only [Pi.zero_apply]; rw [hpt a b]
    exact le_min (mul_nonneg (tailProb P X a).2.1 (unitInterval.one_sub_nonneg _))
      (mul_nonneg (tailProb P X b).2.1 (unitInterval.one_sub_nonneg _))
  rw [← covariance_self hX.aemeasurable, covariance_eq_integral_tail_sub P hX hX,
    ← integral_prod _ hInt, ofReal_integral_eq_lintegral_ofReal hInt hnn]
  simp_rw [hpt]
  have hg_meas : Measurable (Function.uncurry fun x y : unitInterval ↦
      ENNReal.ofReal (min ((x : ℝ) * (1 - (y : ℝ))) ((y : ℝ) * (1 - (x : ℝ))))) := by
    change Measurable fun q : unitInterval × unitInterval ↦
      ENNReal.ofReal (min ((q.1 : ℝ) * (1 - (q.2 : ℝ))) ((q.2 : ℝ) * (1 - (q.1 : ℝ))))
    fun_prop
  rw [fkgKernel_zero_reverseUnitMeasure_eq, lintegral_prod_tailPushforward P X X hg_meas]

/-- For $X \in L^2(P)$, $K_0(\alpha, \alpha^{\mathsf{R}})$ is finite where $\alpha$ is
`tailPushforward P X`. -/
theorem fkgKernel_tailPushforward_lt_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    fkgKernel 0 (tailPushforward P X) (reverseUnitMeasure (tailPushforward P X)) < ⊤ := by
  rw [← ofReal_variance_eq_fkgKernel P hX]
  exact ENNReal.ofReal_lt_top

/-- For $X \in L^2(P)$, the real variance $\mathrm{Var}(X)$ equals the real value of
$K_0(\alpha, \alpha^{\mathsf{R}})$, where $\alpha$ is `tailPushforward P X`. -/
theorem variance_eq_toReal_fkgKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    Var[X; P] =
      (fkgKernel 0 (tailPushforward P X) (reverseUnitMeasure (tailPushforward P X))).toReal := by
  rw [← ofReal_variance_eq_fkgKernel P hX, ENNReal.toReal_ofReal (variance_nonneg X P)]

/-- For $X, Y \in L^2(P)$ and $c \in [0, 1)$, the kernel value
`fkgKernel c (tailPushforward P X) (tailPushforward P Y)` is finite. -/
theorem fkgKernel_tailPushforward_lt_top_of_memLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    fkgKernel c (tailPushforward P X) (tailPushforward P Y) < ⊤ := by
  have hsq := fkgKernel_sq_le (tailPushforward P X) (tailPushforward P Y) hc0 hc1
  rw [← ofReal_variance_eq_fkgKernel P hX, ← ofReal_variance_eq_fkgKernel P hY] at hsq
  have hsq_lt : fkgKernel c (tailPushforward P X) (tailPushforward P Y) ^ 2 < ⊤ :=
    lt_of_le_of_lt hsq (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, sq, ENNReal.top_mul ENNReal.top_ne_zero] at hsq_lt
  exact lt_irrefl _ hsq_lt

/-- Under the upper-tail FKG condition $P(X \ge a, Y \ge b) \ge c \, P(X \ge a) \, P(Y \ge b)$ for
$c \in [0, 1)$ and $X, Y \in L^2(P)$, the covariance is bounded below by
$-\sqrt{1 - c}\, K_c(\alpha, \beta)$. -/
theorem neg_sqrt_mul_toReal_fkgKernel_le_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (htail : ∀ a b : ℝ,
      c * P.real {ω | a ≤ X ω} * P.real {ω | b ≤ Y ω} ≤ P.real {ω | a ≤ X ω ∧ b ≤ Y ω}) :
    -Real.sqrt (1 - c) * (fkgKernel c (tailPushforward P X) (tailPushforward P Y)).toReal ≤
      cov[X, Y; P] := by
  have hc : 0 < 1 - c := sub_pos.mpr hc1
  have hsc : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr hc
  let M : ℝ × ℝ → ℝ := fun p ↦
    min ((1 - c) * ((tailProb P X p.1 : ℝ) * (tailProb P Y p.2 : ℝ)))
      ((1 - (tailProb P X p.1 : ℝ)) * (1 - (tailProb P Y p.2 : ℝ)))
  have hM_nn : ∀ p : ℝ × ℝ, 0 ≤ M p := fun p ↦
    le_min (mul_nonneg hc.le (mul_nonneg (tailProb P X p.1).2.1 (tailProb P Y p.2).2.1))
      (mul_nonneg (unitInterval.one_sub_nonneg _) (unitInterval.one_sub_nonneg _))
  have hM_meas : Measurable M := by
    have hφX := measurable_tailProb P X; have hφY := measurable_tailProb P Y; fun_prop
  have hM_lint : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (M p) ∂(volume.prod volume)) =
      ENNReal.ofReal (Real.sqrt (1 - c)) *
        fkgKernel c (tailPushforward P X) (tailPushforward P Y) := by
    have hscale : ∀ x y : unitInterval,
        min ((1 - c) * ((x : ℝ) * (y : ℝ))) ((1 - (x : ℝ)) * (1 - (y : ℝ))) =
          Real.sqrt (1 - c) * min (Real.sqrt (1 - c) * ((x : ℝ) * (y : ℝ)))
            (((1 - (x : ℝ)) * (1 - (y : ℝ))) / Real.sqrt (1 - c)) := fun x y ↦ by
      rw [mul_min_of_nonneg _ _ hsc.le,
        ← mul_assoc (Real.sqrt (1 - c)) (Real.sqrt (1 - c)) ((x : ℝ) * (y : ℝ)),
        Real.mul_self_sqrt hc.le, mul_div_cancel₀ _ hsc.ne']
    have hofR : ∀ p : ℝ × ℝ, ENNReal.ofReal (M p) =
        ENNReal.ofReal (Real.sqrt (1 - c)) * ENNReal.ofReal
          (min (Real.sqrt (1 - c) * ((tailProb P X p.1 : ℝ) * (tailProb P Y p.2 : ℝ)))
            (((1 - (tailProb P X p.1 : ℝ)) * (1 - (tailProb P Y p.2 : ℝ))) /
              Real.sqrt (1 - c))) := fun p ↦ by
      dsimp only [M]; rw [hscale, ENNReal.ofReal_mul hsc.le]
    have hg_meas : Measurable (Function.uncurry fun x y : unitInterval ↦ ENNReal.ofReal
        (min (Real.sqrt (1 - c) * ((x : ℝ) * (y : ℝ)))
          (((1 - (x : ℝ)) * (1 - (y : ℝ))) / Real.sqrt (1 - c)))) := by
      change Measurable fun q : unitInterval × unitInterval ↦ ENNReal.ofReal
        (min (Real.sqrt (1 - c) * ((q.1 : ℝ) * (q.2 : ℝ)))
          (((1 - (q.1 : ℝ)) * (1 - (q.2 : ℝ))) / Real.sqrt (1 - c)))
      fun_prop
    have hp_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal
        (min (Real.sqrt (1 - c) * ((tailProb P X p.1 : ℝ) * (tailProb P Y p.2 : ℝ)))
          (((1 - (tailProb P X p.1 : ℝ)) * (1 - (tailProb P Y p.2 : ℝ))) / Real.sqrt (1 - c))) :=
      hg_meas.comp (((measurable_tailProb P X).comp measurable_fst).prodMk
        ((measurable_tailProb P Y).comp measurable_snd))
    simp_rw [hofR]
    rw [lintegral_const_mul _ hp_meas, fkgKernel_def, lintegral_prod_tailPushforward P X Y hg_meas]
  have hK_lt := fkgKernel_tailPushforward_lt_top_of_memLp P hX hY hc0 hc1
  have hM_int : Integrable M (volume.prod volume) :=
    ⟨hM_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hM_nn)).mpr (hM_lint ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        hK_lt)⟩
  have hM_int_val : (∫ p : ℝ × ℝ, M p ∂(volume.prod volume)) =
      Real.sqrt (1 - c) * (fkgKernel c (tailPushforward P X) (tailPushforward P Y)).toReal := by
    have hof := ofReal_integral_eq_lintegral_ofReal hM_int (Filter.Eventually.of_forall hM_nn)
    rw [hM_lint] at hof
    have hint_nn : 0 ≤ ∫ p : ℝ × ℝ, M p ∂(volume.prod volume) := integral_nonneg hM_nn
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hint_nn, ENNReal.toReal_ofReal hsc.le] using
      congrArg ENNReal.toReal hof
  have hbound : ∀ p : ℝ × ℝ, -M p ≤
      P.real {ω | p.1 ≤ X ω ∧ p.2 ≤ Y ω} - P.real {ω | p.1 ≤ X ω} * P.real {ω | p.2 ≤ Y ω} := by
    rintro ⟨a, b⟩
    have hXX' : X =ᵐ[P] hX.aemeasurable.mk X := hX.aemeasurable.ae_eq_mk
    have hYY' : Y =ᵐ[P] hY.aemeasurable.mk Y := hY.aemeasurable.ae_eq_mk
    have hB_meas : MeasurableSet {ω | b ≤ hY.aemeasurable.mk Y ω} :=
      measurableSet_le measurable_const hY.aemeasurable.measurable_mk
    have hunion := measureReal_union_add_inter (μ := P)
      (s := {ω | a ≤ hX.aemeasurable.mk X ω}) hB_meas
    have hunion_le : P.real ({ω | a ≤ hX.aemeasurable.mk X ω} ∪
        {ω | b ≤ hY.aemeasurable.mk Y ω}) ≤ 1 := measureReal_le_one
    change P.real ({ω | a ≤ hX.aemeasurable.mk X ω} ∪ {ω | b ≤ hY.aemeasurable.mk Y ω}) +
        P.real {ω | a ≤ hX.aemeasurable.mk X ω ∧ b ≤ hY.aemeasurable.mk Y ω} = _ at hunion
    rw [← measureReal_ge_inter_congr P hXX' hYY' a b, ← measureReal_ge_congr P hXX' a,
      ← measureReal_ge_congr P hYY' b] at hunion
    have hle_min : -(P.real {ω | a ≤ X ω ∧ b ≤ Y ω} -
        P.real {ω | a ≤ X ω} * P.real {ω | b ≤ Y ω}) ≤ M (a, b) :=
      le_min (by rw [coe_tailProb, coe_tailProb]; linarith [htail a b])
        (by rw [coe_tailProb, coe_tailProb]; linarith)
    linarith
  have hD_int := integrable_prod_tail_sub P hX hY
  rw [covariance_eq_integral_tail_sub P hX hY, ← integral_prod _ hD_int, neg_mul, ← hM_int_val,
    ← integral_neg]
  exact integral_mono hM_int.neg hD_int hbound

/-- **Approximate FKG covariance inequality**: for real-valued random variables $X, Y \in L^2(P)$
on a probability space $(\Omega, P)$ and $c \in [0, 1)$, if
$P(X \ge a, Y \ge b) \ge c \, P(X \ge a) \, P(Y \ge b)$ for all $a, b \in \mathbb{R}$, then
$$\mathrm{Cov}(X, Y) \ge -\sqrt{(1 - c)\, \mathrm{Var}(X)\, \mathrm{Var}(Y)}.$$ -/
theorem neg_sqrt_one_sub_mul_variance_le_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (htail : ∀ a b : ℝ,
      c * P.real {ω | a ≤ X ω} * P.real {ω | b ≤ Y ω} ≤ P.real {ω | a ≤ X ω ∧ b ≤ Y ω}) :
    -Real.sqrt ((1 - c) * Var[X; P] * Var[Y; P]) ≤ cov[X, Y; P] := by
  have hc : 0 ≤ 1 - c := (sub_pos.mpr hc1).le
  have hcov := neg_sqrt_mul_toReal_fkgKernel_le_covariance P hX hY hc0 hc1 htail
  have hsq := fkgKernel_sq_le (tailPushforward P X) (tailPushforward P Y) hc0 hc1
  rw [← ofReal_variance_eq_fkgKernel P hX, ← ofReal_variance_eq_fkgKernel P hY,
    ← ENNReal.ofReal_mul (variance_nonneg X P)] at hsq
  have hsq_real : (fkgKernel c (tailPushforward P X) (tailPushforward P Y)).toReal ^ 2 ≤
      Var[X; P] * Var[Y; P] := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq
    rwa [sq, ENNReal.toReal_mul, ← sq,
      ENNReal.toReal_ofReal (mul_nonneg (variance_nonneg X P) (variance_nonneg Y P))] at hto
  have hprod : Real.sqrt (1 - c) *
      (fkgKernel c (tailPushforward P X) (tailPushforward P Y)).toReal ≤
      Real.sqrt ((1 - c) * Var[X; P] * Var[Y; P]) := by
    rw [mul_assoc (1 - c), Real.sqrt_mul hc]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq_real) (Real.sqrt_nonneg _)
  linarith

/-- Nonnegative covariance criterion ($c = 1$ case): if
$P(X \ge a, Y \ge b) \ge P(X \ge a) \, P(Y \ge b)$ for all $a, b \in \mathbb{R}$ and
$X, Y \in L^2(P)$, then $\mathrm{Cov}(X, Y) \ge 0$. -/
theorem zero_le_covariance_of_forall_le_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (htail : ∀ a b : ℝ,
      P.real {ω | a ≤ X ω} * P.real {ω | b ≤ Y ω} ≤ P.real {ω | a ≤ X ω ∧ b ≤ Y ω}) :
    0 ≤ cov[X, Y; P] := by
  rw [covariance_eq_integral_tail_sub P hX hY]
  exact integral_nonneg fun a ↦ integral_nonneg fun b ↦ sub_nonneg.mpr (htail a b)

/-- Unified approximate FKG covariance inequality for all $c \in [0, 1]$: if $X, Y \in L^2(P)$ and
$P(X \ge a, Y \ge b) \ge c \, P(X \ge a) \, P(Y \ge b)$ for all $a, b \in \mathbb{R}$, then
$\mathrm{Cov}(X, Y) \ge -\sqrt{(1 - c)\, \mathrm{Var}(X)\, \mathrm{Var}(Y)}$. -/
theorem neg_sqrt_one_sub_mul_variance_le_covariance_of_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (htail : ∀ a b : ℝ,
      c * P.real {ω | a ≤ X ω} * P.real {ω | b ≤ Y ω} ≤ P.real {ω | a ≤ X ω ∧ b ≤ Y ω}) :
    -Real.sqrt ((1 - c) * Var[X; P] * Var[Y; P]) ≤ cov[X, Y; P] := by
  rcases lt_or_eq_of_le hc1 with hlt | rfl
  · exact neg_sqrt_one_sub_mul_variance_le_covariance P hX hY hc0 hlt htail
  · simpa using zero_le_covariance_of_forall_le_tail P hX hY fun a b ↦ by simpa using htail a b

/-! ### Sharp discrete equality witness on $\{0, 2, 3\}^2$ -/

/-- Discrete probability distribution on $\{0, 2, 3\}^2 \subseteq \mathbb{R} \times \mathbb{R}$
assigning weight $1/5$ to $(3, 3)$, $(3, 2)$, $(2, 3)$, weight $1/15$ to $(0, 3)$, $(3, 0)$, and
weight $4/15$ to $(2, 2)$, attaining equality in the approximate FKG covariance inequality at
$c = 45 / 49$. -/
noncomputable def fkgSharpGridMeasure : Measure (ℝ × ℝ) :=
  (1 / 5 : ℝ≥0) • Measure.dirac (3, 3) + (1 / 5 : ℝ≥0) • Measure.dirac (3, 2) +
    (1 / 5 : ℝ≥0) • Measure.dirac (2, 3) + (1 / 15 : ℝ≥0) • Measure.dirac (0, 3) +
    (1 / 15 : ℝ≥0) • Measure.dirac (3, 0) + (4 / 15 : ℝ≥0) • Measure.dirac (2, 2)
theorem fkgSharpGridMeasure_def :
    fkgSharpGridMeasure = (1 / 5 : ℝ≥0) • Measure.dirac (3, 3) +
      (1 / 5 : ℝ≥0) • Measure.dirac (3, 2) + (1 / 5 : ℝ≥0) • Measure.dirac (2, 3) +
      (1 / 15 : ℝ≥0) • Measure.dirac (0, 3) + (1 / 15 : ℝ≥0) • Measure.dirac (3, 0) +
      (4 / 15 : ℝ≥0) • Measure.dirac (2, 2) := rfl

/-- `fkgSharpGridMeasure` is a probability measure on $\mathbb{R} \times \mathbb{R}$. -/
instance isProbabilityMeasure_fkgSharpGridMeasure : IsProbabilityMeasure fkgSharpGridMeasure := by
  constructor
  simp only [fkgSharpGridMeasure, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), ENNReal.smul_def, smul_eq_mul, mul_one]
  have h1 : ((1 / 5 : ℝ≥0) + 1 / 5 + 1 / 5 + 1 / 15 + 1 / 15 + 4 / 15) = 1 := by
    ext; push_cast; norm_num
  exact_mod_cast h1

private lemma fkgSharpGridMeasure_real_apply {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    fkgSharpGridMeasure.real S =
      (1 / 5 : ℝ) * S.indicator 1 (3, 3) + (1 / 5 : ℝ) * S.indicator 1 (3, 2) +
        (1 / 5 : ℝ) * S.indicator 1 (2, 3) + (1 / 15 : ℝ) * S.indicator 1 (0, 3) +
        (1 / 15 : ℝ) * S.indicator 1 (3, 0) + (4 / 15 : ℝ) * S.indicator 1 (2, 2) := by
  have hpt : ∀ (c : ℝ≥0) (p : ℝ × ℝ),
      ((c • Measure.dirac p : Measure (ℝ × ℝ)).real S) = (c : ℝ) * S.indicator 1 p := by
    intro c p; by_cases hp : p ∈ S <;> simp [measureReal_def, Measure.dirac_apply' _ hS, hp]
  rw [fkgSharpGridMeasure_def, measureReal_add_apply, measureReal_add_apply, measureReal_add_apply,
    measureReal_add_apply, measureReal_add_apply, hpt, hpt, hpt, hpt, hpt, hpt]
  norm_num

private lemma integral_add_nnreal_dirac {μ : Measure (ℝ × ℝ)} {c : ℝ≥0} {p : ℝ × ℝ}
    {g : ℝ × ℝ → ℝ} (hg : Integrable g (μ + c • Measure.dirac p)) :
    Integrable g μ ∧ (∫ x, g x ∂(μ + c • Measure.dirac p)) = (∫ x, g x ∂μ) + (c : ℝ) * g p :=
  ⟨hg.mono_measure (Measure.le_add_right le_rfl), by
    rw [integral_add_measure (hg.mono_measure (Measure.le_add_right le_rfl))
      (hg.mono_measure (Measure.le_add_left le_rfl))]; simp [NNReal.smul_def]⟩

private lemma integral_fkgSharpGridMeasure {g : ℝ × ℝ → ℝ}
    (hg : Integrable g fkgSharpGridMeasure) :
    (∫ p, g p ∂fkgSharpGridMeasure) =
      (1 / 5 : ℝ) * g (3, 3) + (1 / 5 : ℝ) * g (3, 2) + (1 / 5 : ℝ) * g (2, 3) +
        (1 / 15 : ℝ) * g (0, 3) + (1 / 15 : ℝ) * g (3, 0) + (4 / 15 : ℝ) * g (2, 2) := by
  rw [fkgSharpGridMeasure_def] at hg ⊢
  obtain ⟨hg, e6⟩ := integral_add_nnreal_dirac hg
  obtain ⟨hg, e5⟩ := integral_add_nnreal_dirac hg
  obtain ⟨hg, e4⟩ := integral_add_nnreal_dirac hg
  obtain ⟨hg, e3⟩ := integral_add_nnreal_dirac hg
  obtain ⟨_, e2⟩ := integral_add_nnreal_dirac hg
  rw [e6, e5, e4, e3, e2]; simp [NNReal.smul_def]

/-- The first coordinate `Prod.fst` has bounded second moment under `fkgSharpGridMeasure`. -/
theorem memLp_fst_fkgSharpGridMeasure : MemLp Prod.fst 2 fkgSharpGridMeasure := by
  refine MemLp.of_bound measurable_fst.aestronglyMeasurable 3 ?_
  rw [Filter.Eventually, mem_ae_iff]; simp [fkgSharpGridMeasure]; norm_num

/-- The second coordinate `Prod.snd` has bounded second moment under `fkgSharpGridMeasure`. -/
theorem memLp_snd_fkgSharpGridMeasure : MemLp Prod.snd 2 fkgSharpGridMeasure := by
  refine MemLp.of_bound measurable_snd.aestronglyMeasurable 3 ?_
  rw [Filter.Eventually, mem_ae_iff]; simp [fkgSharpGridMeasure]; norm_num

/-- Under `fkgSharpGridMeasure`, the upper-tail correlation inequality holds with constant
$c = 45 / 49$ for all thresholds $a, b \in \mathbb{R}$. -/
theorem tail_bound_fkgSharpGridMeasure (a b : ℝ) :
    (45 / 49 : ℝ) * fkgSharpGridMeasure.real {ω | a ≤ ω.1} *
        fkgSharpGridMeasure.real {ω | b ≤ ω.2} ≤
      fkgSharpGridMeasure.real {ω | a ≤ ω.1 ∧ b ≤ ω.2} := by
  have hA : MeasurableSet {ω : ℝ × ℝ | a ≤ ω.1} := measurableSet_le measurable_const measurable_fst
  have hB : MeasurableSet {ω : ℝ × ℝ | b ≤ ω.2} := measurableSet_le measurable_const measurable_snd
  rw [fkgSharpGridMeasure_real_apply hA, fkgSharpGridMeasure_real_apply hB,
    fkgSharpGridMeasure_real_apply (S := {ω | a ≤ ω.1 ∧ b ≤ ω.2}) (hA.inter hB)]
  rcases lt_or_ge 3 a with ha3 | ha3
  · simp [Set.indicator, not_le.mpr ha3, show ¬ a ≤ 2 by linarith, show ¬ a ≤ 0 by linarith]
  rcases lt_or_ge 3 b with hb3 | hb3
  · simp [Set.indicator, not_le.mpr hb3, show ¬ b ≤ 2 by linarith, show ¬ b ≤ 0 by linarith]
  rcases le_or_gt a 0 with ha0 | ha0
  · have ha2 : a ≤ 2 := by linarith
    rcases le_or_gt b 0 with hb0 | hb0
    · simp [Set.indicator, ha0, ha2, ha3, hb0, show b ≤ 2 by linarith, hb3]; norm_num
    · rcases le_or_gt b 2 with hb2 | hb2 <;>
        [simp [Set.indicator, ha0, ha2, ha3, not_le.mpr hb0, hb2, hb3];
         simp [Set.indicator, ha0, ha2, ha3, not_le.mpr hb0, not_le.mpr hb2, hb3]] <;> norm_num
  · rcases le_or_gt b 0 with hb0 | hb0
    · have hb2 : b ≤ 2 := by linarith
      rcases le_or_gt a 2 with ha2 | ha2 <;>
        [simp [Set.indicator, not_le.mpr ha0, ha2, ha3, hb0, hb2, hb3];
         simp [Set.indicator, not_le.mpr ha0, not_le.mpr ha2, ha3, hb0, hb2, hb3]] <;> norm_num
    · rcases le_or_gt a 2 with ha2 | ha2 <;> rcases le_or_gt b 2 with hb2 | hb2
      · simp [Set.indicator, not_le.mpr ha0, ha2, ha3, not_le.mpr hb0, hb2, hb3]; norm_num
      · simp [Set.indicator, not_le.mpr ha0, ha2, ha3, not_le.mpr hb0, not_le.mpr hb2, hb3]
        norm_num
      · simp [Set.indicator, not_le.mpr ha0, not_le.mpr ha2, ha3, not_le.mpr hb0, hb2, hb3]
        norm_num
      · simp [Set.indicator, not_le.mpr ha0, not_le.mpr ha2, ha3, not_le.mpr hb0, not_le.mpr hb2,
          hb3]; norm_num

/-- Variance of the first coordinate under `fkgSharpGridMeasure` equals $28 / 45$. -/
theorem variance_fst_fkgSharpGridMeasure : Var[Prod.fst; fkgSharpGridMeasure] = 28 / 45 := by
  have hX := memLp_fst_fkgSharpGridMeasure
  rw [← covariance_self hX.aemeasurable, covariance_eq_sub hX hX,
    integral_fkgSharpGridMeasure (hX.integrable_mul hX),
    integral_fkgSharpGridMeasure (hX.integrable (by simp))]; norm_num

/-- Variance of the second coordinate under `fkgSharpGridMeasure` equals $28 / 45$. -/
theorem variance_snd_fkgSharpGridMeasure : Var[Prod.snd; fkgSharpGridMeasure] = 28 / 45 := by
  have hY := memLp_snd_fkgSharpGridMeasure
  rw [← covariance_self hY.aemeasurable, covariance_eq_sub hY hY,
    integral_fkgSharpGridMeasure (hY.integrable_mul hY),
    integral_fkgSharpGridMeasure (hY.integrable (by simp))]; norm_num

/-- Covariance of `(Prod.fst, Prod.snd)` under `fkgSharpGridMeasure` equals $-8 / 45$. -/
theorem covariance_fkgSharpGridMeasure :
    cov[Prod.fst, Prod.snd; fkgSharpGridMeasure] = -8 / 45 := by
  have hX := memLp_fst_fkgSharpGridMeasure; have hY := memLp_snd_fkgSharpGridMeasure
  rw [covariance_eq_sub hX hY, integral_fkgSharpGridMeasure (hX.integrable_mul hY),
    integral_fkgSharpGridMeasure (hX.integrable (by simp)),
    integral_fkgSharpGridMeasure (hY.integrable (by simp))]; norm_num

/-- `fkgSharpGridMeasure` attains exact equality in the approximate FKG covariance inequality at
$c = 45 / 49$. -/
theorem covariance_fkgSharpGridMeasure_eq_neg_sqrt :
    cov[Prod.fst, Prod.snd; fkgSharpGridMeasure] = -Real.sqrt ((1 - 45 / 49) *
      Var[Prod.fst; fkgSharpGridMeasure] * Var[Prod.snd; fkgSharpGridMeasure]) := by
  rw [covariance_fkgSharpGridMeasure, variance_fst_fkgSharpGridMeasure,
    variance_snd_fkgSharpGridMeasure,
    show (1 - 45 / 49 : ℝ) * (28 / 45) * (28 / 45) = (8 / 45 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by positivity)]; norm_num


end Papers.arxiv_2505_02685
