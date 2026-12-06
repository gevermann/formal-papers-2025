module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elvin Rada, "Fixed Point Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone
Metric Spaces", arXiv:2509.06962, https://arxiv.org/abs/2509.06962v1.
Original paper copyright (c) 2025 Elvin Rada, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Stochastic Volterra Integral Operator in $L^2([0, 1] \times \Omega)$ (`arXiv:2509.06962`)

This module constructs the stochastic Volterra integral operator for Section 4.2
(`Stochastic Integral Equations`, Theorem 4.2) of Elvin Rada, *"Fixed Point
Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone Metric Spaces"*
(`arXiv:2509.06962`), and proves its $L^2([0, 1] \times \Omega)$ Schur boundedness and
well-definedness:

1. **Product measure (`volterraMeasure`)**: `(volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ` on
   `[0, 1] × Ω`.
2. **Pointwise Volterra integral (`stochasticVolterraFun`)**:
   `(T X)(t, ω) = h(t, ω) + ∫ s in Set.Ioc 0 t, k t s ω * f s (X (s, ω)) ω` for `t ∈ [0, 1]`.
3. **Schur $L^2$ kernel and Bochner estimates**: fiberwise application of Schur's integral test
   (`TauCeti.lintegral_rpow_lintegral_mul_le`) under almost-sure $L^1$ row and column bounds
   `A, B : ℝ≥0`, yielding strong measurability, Bochner integrability, and
   `memLp_stochasticVolterraFun`.
4. **Bounded $L^2$ operator (`volterraOperator`)**: the induced self-map on
   `Lp ℝ 2 (volterraMeasure μ)`.

## Main declarations

- `Papers.arxiv_2509_06962.volterraMeasure`, `Papers.arxiv_2509_06962.volterraMeasure_def`,
  `Papers.arxiv_2509_06962.isProbabilityMeasure_volume_restrict_Icc`.
- `Papers.arxiv_2509_06962.stochasticVolterraFun`,
  `Papers.arxiv_2509_06962.stochasticVolterraFun_def`,
  `Papers.arxiv_2509_06962.stochasticVolterraFun_of_mem`.
- `Papers.arxiv_2509_06962.volterra_integral_aestronglyMeasurable_and_bound`,
  `Papers.arxiv_2509_06962.volterra_integral_integrable_ae`,
  `Papers.arxiv_2509_06962.memLp_comp_volterra`,
  `Papers.arxiv_2509_06962.memLp_stochasticVolterraFun`,
  `Papers.arxiv_2509_06962.volterraOperator`,
  `Papers.arxiv_2509_06962.volterraOperator_def`,
  `Papers.arxiv_2509_06962.volterraOperator_ae_eq`.

## Source correspondence

- `arXiv:2509.06962` (main compiled TeX source):
  - Section 4.2, stochastic Volterra equation and Theorem 4.2 (lines 344–381):
    `Papers.arxiv_2509_06962.volterraMeasure`, `Papers.arxiv_2509_06962.stochasticVolterraFun`,
    `Papers.arxiv_2509_06962.memLp_stochasticVolterraFun`,
    `Papers.arxiv_2509_06962.volterraOperator`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for Theorem 4.2 (row-only vs
Schur row-and-column integral bound `L * √(A * B) < 1` and missing `f(·, 0, ·) ∈ L²`
integrability).
-/

public section

namespace Papers.arxiv_2509_06962

open MeasureTheory Set
open scoped ENNReal NNReal

section VolterraOperatorConstruction

/-- Product measure `(volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ` on `[0, 1] × Ω`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def volterraMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Measure (ℝ × Ω) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ

lemma volterraMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    volterraMeasure μ = (volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ := rfl

lemma isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

/-- Pointwise evaluation of the stochastic Volterra integral operator
`(T X)(t, ω) = h(t, ω) + ∫ s in Set.Ioc 0 t, k t s ω * f s (X (s, ω)) ω ∂volume` for
`t ∈ [0, 1]` and `0` for `t ∉ [0, 1]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stochasticVolterraFun {Ω : Type*} (h : ℝ × Ω → ℝ)
    (k : ℝ → ℝ → Ω → ℝ) (f : ℝ → ℝ → Ω → ℝ) (X : ℝ × Ω → ℝ) (z : ℝ × Ω) : ℝ :=
  if z.1 ∈ Set.Icc (0 : ℝ) 1 then
    h z + ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * f s (X (s, z.2)) z.2
  else 0

lemma stochasticVolterraFun_def {Ω : Type*} (h : ℝ × Ω → ℝ) (k : ℝ → ℝ → Ω → ℝ)
    (f : ℝ → ℝ → Ω → ℝ) (X : ℝ × Ω → ℝ) (z : ℝ × Ω) :
    stochasticVolterraFun h k f X z =
      if z.1 ∈ Set.Icc (0 : ℝ) 1 then
        h z + ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * f s (X (s, z.2)) z.2
      else 0 := rfl

lemma stochasticVolterraFun_of_mem {Ω : Type*} {h : ℝ × Ω → ℝ} {k : ℝ → ℝ → Ω → ℝ}
    {f : ℝ → ℝ → Ω → ℝ} {X : ℝ × Ω → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    stochasticVolterraFun h k f X (t, ω) =
      h (t, ω) + ∫ s in Set.Ioc 0 t, k t s ω * f s (X (s, ω)) ω := by
  simp only [stochasticVolterraFun_def, ht, ↓reduceIte]

private lemma volterra_kernel_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] {k : ℝ → ℝ → Ω → ℝ}
    (hk_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ k p.1.1 p.1.2 p.2))
    {A B : ℝ≥0}
    (hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ A)
    (hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ B)
    {g : ℝ × Ω → ℝ} (hg_mem : MemLp g 2 (volterraMeasure μ)) :
    (∀ᵐ z ∂(volterraMeasure μ),
      (if z.1 ∈ Set.Icc (0 : ℝ) 1 then
        ∫⁻ s in Set.Ioc 0 z.1, ENNReal.ofReal |k z.1 s z.2| * ENNReal.ofReal |g (s, z.2)|
      else 0) < ∞) ∧
      eLpNorm (fun z : ℝ × Ω ↦
        if z.1 ∈ Set.Icc (0 : ℝ) 1 then
          (∫⁻ s in Set.Ioc 0 z.1,
            ENNReal.ofReal |k z.1 s z.2| * ENNReal.ofReal |g (s, z.2)|).toReal
        else 0) 2 (volterraMeasure μ) ≤
        (A : ℝ≥0∞) ^ (1 / 2 : ℝ) * (B : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          eLpNorm g 2 (volterraMeasure μ) := by
  let lam : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hlam : IsProbabilityMeasure lam := isProbabilityMeasure_volume_restrict_Icc
  let g' : ℝ × Ω → ℝ := hg_mem.aestronglyMeasurable.mk g
  have hg'_meas : StronglyMeasurable g' := hg_mem.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_ae : g =ᵐ[volterraMeasure μ] g' := hg_mem.aestronglyMeasurable.ae_eq_mk
  have hg_ae_ω : ∀ᵐ ω ∂μ, ∀ᵐ s ∂lam, g (s, ω) = g' (s, ω) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := lam)).quasiMeasurePreserving.ae hg_ae)
  let K : Ω → ℝ → ℝ → ℝ≥0∞ := fun ω t s ↦
    if 0 < s ∧ s ≤ t then ENNReal.ofReal |k t s ω| else 0
  have hK_meas : ∀ ω : Ω, Measurable (Function.uncurry (K ω)) := fun ω ↦ by
    have hk_ω : Measurable (fun p : ℝ × ℝ ↦ k p.1 p.2 ω) :=
      hk_meas.comp (measurable_id.prodMk measurable_const)
    exact Measurable.ite
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
      (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp hk_ω))
      measurable_const
  let I : ℝ × Ω → ℝ≥0∞ := fun z ↦
    if z.1 ∈ Set.Icc (0 : ℝ) 1 then
      ∫⁻ s in Set.Ioc 0 z.1, ENNReal.ofReal |k z.1 s z.2| * ENNReal.ofReal |g (s, z.2)|
    else 0
  let I' : ℝ × Ω → ℝ≥0∞ := fun z ↦
    ∫⁻ s, K z.2 z.1 s * ENNReal.ofReal |g' (s, z.2)| ∂lam
  have hK_prod_meas : Measurable (fun q : (ℝ × Ω) × ℝ ↦
      K q.1.2 q.1.1 q.2 * ENNReal.ofReal |g' (q.2, q.1.2)|) := by
    have hK_part : Measurable (fun q : (ℝ × Ω) × ℝ ↦ K q.1.2 q.1.1 q.2) := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
      · have hk' : Measurable (fun q : (ℝ × Ω) × ℝ ↦ k q.1.1 q.2 q.1.2) :=
          hk_meas.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
            (measurable_snd.comp measurable_fst))
        exact ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp hk')
    have hg'_part : Measurable (fun q : (ℝ × Ω) × ℝ ↦ ENNReal.ofReal |g' (q.2, q.1.2)|) :=
      ENNReal.continuous_ofReal.measurable.comp
        (continuous_abs.measurable.comp
          (hg'_meas.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    exact hK_part.mul hg'_part
  have hI'_meas : Measurable I' := hK_prod_meas.lintegral_prod_right'
  have hI_eq_I' : I =ᵐ[volterraMeasure μ] I' := by
    have h_ae_t : ∀ᵐ z ∂(volterraMeasure μ), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [volterraMeasure_def]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    have h_ae_ω_t : ∀ᵐ z ∂(volterraMeasure μ),
        ∀ᵐ s ∂lam, g (s, z.2) = g' (s, z.2) := by
      rw [volterraMeasure_def]
      exact Measure.quasiMeasurePreserving_snd.ae hg_ae_ω
    filter_upwards [h_ae_t, h_ae_ω_t] with z hz_mem hz_g
    obtain ⟨t, ω⟩ := z
    dsimp only at hz_mem hz_g
    simp only [I, I', hz_mem, ↓reduceIte]
    have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦ ⟨hs.1.le, hs.2.trans hz_mem.2⟩
    have hrestrict : volume.restrict (Set.Ioc (0 : ℝ) t) =
        lam.restrict (Set.Ioc (0 : ℝ) t) := by
      dsimp only [lam]
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    rw [hrestrict]
    have hset : ∫⁻ s in Set.Ioc (0 : ℝ) t,
        ENNReal.ofReal |k t s ω| * ENNReal.ofReal |g (s, ω)| ∂lam =
        ∫⁻ s in Set.Ioc (0 : ℝ) t,
          ENNReal.ofReal |k t s ω| * ENNReal.ofReal |g' (s, ω)| ∂lam := by
      refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
      filter_upwards [hz_g] with s hs _
      rw [hs]
    rw [hset, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun s ↦ ?_
    dsimp only [K, Set.indicator]
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) t
    · simp only [hs, ↓reduceIte, Set.mem_Ioc.mp hs, and_self]
    · have hnot : ¬ (0 < s ∧ s ≤ t) := fun h ↦ hs h
      simp only [hs, ↓reduceIte, hnot, zero_mul]
  have hfiber_schur : ∀ᵐ ω ∂μ,
      ∫⁻ t, (I' (t, ω)) ^ (2 : ℝ) ∂lam ≤
        (A : ℝ≥0∞) ^ ((2 : ℝ) - 1) * B * ∫⁻ s, (ENNReal.ofReal |g' (s, ω)|) ^ (2 : ℝ) ∂lam := by
    filter_upwards [hA, hB] with ω hAω hBω
    have hg'_ω : AEMeasurable (fun s ↦ ENNReal.ofReal |g' (s, ω)|) lam :=
      (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
        (hg'_meas.measurable.comp (measurable_id.prodMk measurable_const)))).aemeasurable
    have hA' : ∀ᵐ t ∂lam, ∫⁻ s, K ω t s ∂lam ≤ A := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
      calc
        ∫⁻ s, K ω t s ∂lam = ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal |k t s ω| ∂lam := by
          rw [← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr fun s ↦ ?_
          dsimp only [K, Set.indicator]
          by_cases hs : s ∈ Set.Ioc 0 t
          · simp only [hs, ↓reduceIte, Set.mem_Ioc.mp hs, and_self]
          · have hnot : ¬ (0 < s ∧ s ≤ t) := fun h ↦ hs h
            simp only [hs, ↓reduceIte, hnot]
        _ = ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal |k t s ω| := by
          dsimp only [lam]
          rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
        _ ≤ A := hAω t ht
    have hB' : ∀ᵐ s ∂lam, ∫⁻ t, K ω t s ∂lam ≤ B := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · have hzero : (fun t ↦ K ω t 0) = fun _ ↦ 0 := funext fun t ↦ by simp [K]
        simp only [hzero, lintegral_zero, zero_le]
      · have hIco_eq : (Set.Ici s ∩ Set.Icc (0 : ℝ) 1) =ᵐ[volume] Set.Ioc s 1 := by
          have heq : (Set.Ici s ∩ Set.Icc (0 : ℝ) 1) = Set.Icc s 1 := by
            ext t
            simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
            exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs.1.trans h.1, h.2⟩⟩
          rw [heq]
          exact (Ioc_ae_eq_Icc (a := s) (b := 1)).symm
        calc
          ∫⁻ t, K ω t s ∂lam = ∫⁻ t in Set.Ici s, ENNReal.ofReal |k t s ω| ∂lam := by
            rw [← lintegral_indicator measurableSet_Ici]
            refine lintegral_congr fun t ↦ ?_
            dsimp only [K, Set.indicator]
            by_cases hst : s ≤ t
            · simp only [hst, hs_pos, and_self, ↓reduceIte, Set.mem_Ici.mpr hst]
            · simp only [hst, and_false, ↓reduceIte, Set.mem_Ici]
          _ = ∫⁻ t in (Set.Ici s ∩ Set.Icc (0 : ℝ) 1), ENNReal.ofReal |k t s ω| := by
            dsimp only [lam]
            rw [Measure.restrict_restrict measurableSet_Ici]
          _ = ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| := by
            rw [Measure.restrict_congr_set hIco_eq]
          _ ≤ B := hBω s hs
    exact TauCeti.lintegral_rpow_lintegral_mul_le (μ := lam) (ν := lam)
      (hK_meas ω).aemeasurable hg'_ω (by norm_num) hA' hB'
  have hprod_I' :
      ∫⁻ z, (I' z) ^ (2 : ℝ) ∂(volterraMeasure μ) ≤
        (A : ℝ≥0∞) ^ ((2 : ℝ) - 1) * B *
          ∫⁻ z, (ENNReal.ofReal |g' z|) ^ (2 : ℝ) ∂(volterraMeasure μ) := by
    have hm1 : AEMeasurable (fun z : ℝ × Ω ↦ (I' z) ^ (2 : ℝ)) (lam.prod μ) :=
      (hI'_meas.pow_const _).aemeasurable
    have hm2 : AEMeasurable (fun z : ℝ × Ω ↦ (ENNReal.ofReal |g' z|) ^ (2 : ℝ)) (lam.prod μ) :=
      ((ENNReal.continuous_ofReal.measurable.comp
        (continuous_abs.measurable.comp hg'_meas.measurable)).pow_const _).aemeasurable
    rw [volterraMeasure_def, lintegral_prod_symm _ hm1, lintegral_prod_symm _ hm2]
    calc
      ∫⁻ ω, ∫⁻ t, (I' (t, ω)) ^ (2 : ℝ) ∂lam ∂μ
          ≤ ∫⁻ ω, (A : ℝ≥0∞) ^ ((2 : ℝ) - 1) * B *
              ∫⁻ s, (ENNReal.ofReal |g' (s, ω)|) ^ (2 : ℝ) ∂lam ∂μ := lintegral_mono_ae hfiber_schur
      _ = (A : ℝ≥0∞) ^ ((2 : ℝ) - 1) * B *
            ∫⁻ ω, ∫⁻ s, (ENNReal.ofReal |g' (s, ω)|) ^ (2 : ℝ) ∂lam ∂μ := by
          rw [lintegral_const_mul]
          exact ((ENNReal.continuous_ofReal.measurable.comp
            (continuous_abs.measurable.comp hg'_meas.measurable)).pow_const _).lintegral_prod_left'
  have hprod_I :
      ∫⁻ z, (I z) ^ (2 : ℝ) ∂(volterraMeasure μ) ≤
        (A : ℝ≥0∞) * B * ∫⁻ z, (ENNReal.ofReal |g z|) ^ (2 : ℝ) ∂(volterraMeasure μ) := by
    have hlhs : ∫⁻ z, (I z) ^ (2 : ℝ) ∂(volterraMeasure μ) =
        ∫⁻ z, (I' z) ^ (2 : ℝ) ∂(volterraMeasure μ) :=
      lintegral_congr_ae (hI_eq_I'.mono fun z hz ↦ by dsimp only; rw [hz])
    have hrhs : ∫⁻ z, (ENNReal.ofReal |g z|) ^ (2 : ℝ) ∂(volterraMeasure μ) =
        ∫⁻ z, (ENNReal.ofReal |g' z|) ^ (2 : ℝ) ∂(volterraMeasure μ) :=
      lintegral_congr_ae (hg_ae.mono fun z hz ↦ by dsimp only; rw [hz])
    rw [hlhs, hrhs]
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] using hprod_I'
  have hI_lt_top : ∀ᵐ z ∂(volterraMeasure μ), I z < ∞ := by
    have hg_sq : ∫⁻ z, (ENNReal.ofReal |g z|) ^ (2 : ℝ) ∂(volterraMeasure μ) < ∞ := by
      have he2 := hg_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg_mem.aestronglyMeasurable] at he2
      have hr2 : ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂(volterraMeasure μ) < ∞ := by
        have hp_lt := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) he2.ne
        rw [← ENNReal.rpow_mul] at hp_lt
        simpa using hp_lt
      simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofNat] using hr2
    have hI2_lt : ∫⁻ z, (I z) ^ (2 : ℝ) ∂(volterraMeasure μ) < ∞ :=
      hprod_I.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) hg_sq)
    have hI2_ae : ∀ᵐ z ∂(volterraMeasure μ), (I z) ^ (2 : ℝ) < ∞ := by
      refine ae_lt_top' ?_ hI2_lt.ne
      exact (hI'_meas.aemeasurable.congr hI_eq_I'.symm).pow_const _
    exact hI2_ae.mono fun z hz ↦ by
      by_contra hinf
      simp only [not_lt, top_le_iff] at hinf
      rw [hinf] at hz
      norm_num at hz
  have hfn_meas : AEStronglyMeasurable (fun z : ℝ × Ω ↦ (I z).toReal) (volterraMeasure μ) :=
    (hI'_meas.aemeasurable.congr hI_eq_I'.symm).ennreal_toReal.aestronglyMeasurable
  have hfn_eq_I : ∀ᵐ z ∂(volterraMeasure μ), ‖(I z).toReal‖ₑ = I z := by
    filter_upwards [hI_lt_top] with z hz
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne]
  have h_eLp_target :
      eLpNorm (fun z : ℝ × Ω ↦ (I z).toReal) 2 (volterraMeasure μ) =
        (∫⁻ z, (I z) ^ (2 : ℝ) ∂(volterraMeasure μ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hfn_meas]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    exact lintegral_congr_ae (hfn_eq_I.mono fun z hz ↦ by dsimp only; rw [hz])
  have h_eLp_g :
      eLpNorm g 2 (volterraMeasure μ) =
        (∫⁻ z, (ENNReal.ofReal |g z|) ^ (2 : ℝ) ∂(volterraMeasure μ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hg_mem.aestronglyMeasurable]
    simp only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofNat]
  have h_toReal_eq :
      (fun z : ℝ × Ω ↦
        if z.1 ∈ Set.Icc (0 : ℝ) 1 then
          (∫⁻ s in Set.Ioc 0 z.1,
            ENNReal.ofReal |k z.1 s z.2| * ENNReal.ofReal |g (s, z.2)|).toReal
        else 0) = fun z : ℝ × Ω ↦ (I z).toReal := by
    ext z
    dsimp only [I]
    split_ifs <;> simp
  refine ⟨hI_lt_top, ?_⟩
  rw [h_toReal_eq, h_eLp_target, h_eLp_g]
  calc
    (∫⁻ z, (I z) ^ (2 : ℝ) ∂(volterraMeasure μ)) ^ (1 / 2 : ℝ)
        ≤ ((A : ℝ≥0∞) * B * ∫⁻ z, (ENNReal.ofReal |g z|) ^ (2 : ℝ) ∂(volterraMeasure μ)) ^
            (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hprod_I (by norm_num)
    _ = (A : ℝ≥0∞) ^ (1 / 2 : ℝ) * (B : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          (∫⁻ z, (ENNReal.ofReal |g z|) ^ (2 : ℝ) ∂(volterraMeasure μ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- Strong measurability and Schur $L^2$ norm bound for the Volterra integral operator. -/
theorem volterra_integral_aestronglyMeasurable_and_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {k : ℝ → ℝ → Ω → ℝ}
    (hk_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ k p.1.1 p.1.2 p.2))
    {A B : ℝ≥0}
    (hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ A)
    (hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ B)
    {φ : ℝ × Ω → ℝ} (hφ_mem : MemLp φ 2 (volterraMeasure μ)) :
    AEStronglyMeasurable (fun z : ℝ × Ω ↦
      if z.1 ∈ Set.Icc (0 : ℝ) 1 then ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * φ (s, z.2) else 0)
      (volterraMeasure μ) ∧
      eLpNorm (fun z : ℝ × Ω ↦
        if z.1 ∈ Set.Icc (0 : ℝ) 1 then ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * φ (s, z.2) else 0)
        2 (volterraMeasure μ) ≤
        (A : ℝ≥0∞) ^ (1 / 2 : ℝ) * (B : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          eLpNorm φ 2 (volterraMeasure μ) := by
  let lam : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hlam : IsProbabilityMeasure lam := isProbabilityMeasure_volume_restrict_Icc
  let φ' : ℝ × Ω → ℝ := hφ_mem.aestronglyMeasurable.mk φ
  have hφ'_meas : StronglyMeasurable φ' := hφ_mem.aestronglyMeasurable.stronglyMeasurable_mk
  have hφ_ae : φ =ᵐ[volterraMeasure μ] φ' := hφ_mem.aestronglyMeasurable.ae_eq_mk
  have hφ_ae_ω : ∀ᵐ ω ∂μ, ∀ᵐ s ∂lam, φ (s, ω) = φ' (s, ω) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := lam)).quasiMeasurePreserving.ae hφ_ae)
  let F : ℝ × Ω → ℝ → ℝ := fun z s ↦
    if z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Ioc 0 z.1 then k z.1 s z.2 * φ' (s, z.2) else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    have hcond :
        MeasurableSet {q : (ℝ × Ω) × ℝ | q.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ Set.Ioc 0 q.1.1} :=
      ((measurableSet_Icc.preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))))
    have hk' : Measurable (fun q : (ℝ × Ω) × ℝ ↦ k q.1.1 q.2 q.1.2) :=
      hk_meas.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    have hφ' : Measurable (fun q : (ℝ × Ω) × ℝ ↦ φ' (q.2, q.1.2)) :=
      hφ'_meas.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact Measurable.ite hcond (hk'.mul hφ') measurable_const
  have hboch_meas : AEStronglyMeasurable (fun z : ℝ × Ω ↦ ∫ s, F z s ∂lam) (volterraMeasure μ) :=
    hF_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have h_ae_t : ∀ᵐ z ∂(volterraMeasure μ), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [volterraMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have h_ae_ω_t : ∀ᵐ z ∂(volterraMeasure μ), ∀ᵐ s ∂lam, φ (s, z.2) = φ' (s, z.2) := by
    rw [volterraMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae hφ_ae_ω
  have h_eq_boch :
      (fun z : ℝ × Ω ↦
        if z.1 ∈ Set.Icc (0 : ℝ) 1 then
          ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * φ (s, z.2)
        else 0) =ᵐ[volterraMeasure μ]
        fun z : ℝ × Ω ↦ ∫ s, F z s ∂lam := by
    filter_upwards [h_ae_t, h_ae_ω_t] with z hz_mem hz_φ
    obtain ⟨t, ω⟩ := z
    dsimp only at hz_mem hz_φ
    simp only [hz_mem, ↓reduceIte]
    have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦ ⟨hs.1.le, hs.2.trans hz_mem.2⟩
    have hrestrict : volume.restrict (Set.Ioc (0 : ℝ) t) =
        lam.restrict (Set.Ioc (0 : ℝ) t) := by
      dsimp only [lam]
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    rw [hrestrict]
    have hcongr : ∫ s in Set.Ioc 0 t, k t s ω * φ (s, ω) ∂lam =
        ∫ s in Set.Ioc 0 t, k t s ω * φ' (s, ω) ∂lam := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hz_φ] with s hs _
      rw [hs]
    rw [hcongr, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all lam fun s ↦ ?_)
    dsimp only [F, Set.indicator]
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) t
    · simp only [hs, hz_mem, and_self, ↓reduceIte]
    · simp only [hs, hz_mem, and_false, ↓reduceIte]
  have h_meas_target : AEStronglyMeasurable (fun z : ℝ × Ω ↦
      if z.1 ∈ Set.Icc (0 : ℝ) 1 then ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * φ (s, z.2) else 0)
      (volterraMeasure μ) := hboch_meas.congr h_eq_boch.symm
  have h_bound_pw : ∀ z : ℝ × Ω,
      ‖if z.1 ∈ Set.Icc (0 : ℝ) 1 then
          ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * φ (s, z.2)
        else 0‖ ≤
        if z.1 ∈ Set.Icc (0 : ℝ) 1 then
          (∫⁻ s in Set.Ioc 0 z.1,
            ENNReal.ofReal |k z.1 s z.2| * ENNReal.ofReal |φ (s, z.2)|).toReal
        else 0 := fun z ↦ by
    split_ifs with hz
    · have hle := norm_integral_le_lintegral_norm (μ := volume.restrict (Set.Ioc 0 z.1))
        (fun s ↦ k z.1 s z.2 * φ (s, z.2))
      refine hle.trans_eq ?_
      congr 1
      refine lintegral_congr fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    · rw [norm_zero]
  obtain ⟨_, h_kernel⟩ := volterra_kernel_eLpNorm_le μ hk_meas hA hB hφ_mem
  have h_eLp_le : eLpNorm (fun z : ℝ × Ω ↦
      if z.1 ∈ Set.Icc (0 : ℝ) 1 then ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * φ (s, z.2) else 0)
      2 (volterraMeasure μ) ≤
      eLpNorm (fun z : ℝ × Ω ↦
        if z.1 ∈ Set.Icc (0 : ℝ) 1 then
          (∫⁻ s in Set.Ioc 0 z.1,
            ENNReal.ofReal |k z.1 s z.2| * ENNReal.ofReal |φ (s, z.2)|).toReal
        else 0) 2 (volterraMeasure μ) := by
    refine eLpNorm_mono_ae h_meas_target (ae_of_all _ fun z ↦ ?_)
    have h0 := h_bound_pw z
    have hnonneg : 0 ≤
        if z.1 ∈ Set.Icc (0 : ℝ) 1 then
          (∫⁻ s in Set.Ioc 0 z.1,
            ENNReal.ofReal |k z.1 s z.2| * ENNReal.ofReal |φ (s, z.2)|).toReal
        else 0 := by
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    rwa [Real.norm_of_nonneg hnonneg]
  exact ⟨h_meas_target, h_eLp_le.trans h_kernel⟩

/-- Almost-sure slice Bochner integrability of the Volterra integrand. -/
theorem volterra_integral_integrable_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] {k : ℝ → ℝ → Ω → ℝ}
    (hk_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ k p.1.1 p.1.2 p.2))
    {A B : ℝ≥0}
    (hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ A)
    (hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ B)
    {φ : ℝ × Ω → ℝ} (hφ_mem : MemLp φ 2 (volterraMeasure μ)) :
    ∀ᵐ z ∂(volterraMeasure μ), z.1 ∈ Set.Icc (0 : ℝ) 1 →
      Integrable (fun s ↦ k z.1 s z.2 * φ (s, z.2)) (volume.restrict (Set.Ioc 0 z.1)) := by
  let lam : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hlam : IsProbabilityMeasure lam := isProbabilityMeasure_volume_restrict_Icc
  let φ' : ℝ × Ω → ℝ := hφ_mem.aestronglyMeasurable.mk φ
  have hφ'_meas : StronglyMeasurable φ' := hφ_mem.aestronglyMeasurable.stronglyMeasurable_mk
  have hφ_ae : φ =ᵐ[volterraMeasure μ] φ' := hφ_mem.aestronglyMeasurable.ae_eq_mk
  have hφ_ae_ω : ∀ᵐ ω ∂μ, ∀ᵐ s ∂lam, φ (s, ω) = φ' (s, ω) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := lam)).quasiMeasurePreserving.ae hφ_ae)
  have h_ae_ω_t : ∀ᵐ z ∂(volterraMeasure μ), ∀ᵐ s ∂lam, φ (s, z.2) = φ' (s, z.2) := by
    rw [volterraMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae hφ_ae_ω
  obtain ⟨hI_lt, _⟩ := volterra_kernel_eLpNorm_le μ hk_meas hA hB hφ_mem
  filter_upwards [hI_lt, h_ae_ω_t] with z hz_lt hz_φ hz_mem
  simp only [hz_mem, ↓reduceIte] at hz_lt
  have hsub : Set.Ioc (0 : ℝ) z.1 ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦ ⟨hs.1.le, hs.2.trans hz_mem.2⟩
  have hrestrict : volume.restrict (Set.Ioc (0 : ℝ) z.1) = lam.restrict (Set.Ioc (0 : ℝ) z.1) := by
    dsimp only [lam]
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
  have h_ae_eq : (fun s ↦ k z.1 s z.2 * φ (s, z.2)) =ᵐ[volume.restrict (Set.Ioc 0 z.1)]
      fun s ↦ k z.1 s z.2 * φ' (s, z.2) := by
    rw [hrestrict]
    refine ae_restrict_of_ae ?_
    filter_upwards [hz_φ] with s hs
    rw [hs]
  have h_meas_rhs : Measurable (fun s ↦ k z.1 s z.2 * φ' (s, z.2)) := by
    have hk_s : Measurable (fun s ↦ k z.1 s z.2) :=
      hk_meas.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    have hφ'_s : Measurable (fun s ↦ φ' (s, z.2)) :=
      hφ'_meas.measurable.comp (measurable_id.prodMk measurable_const)
    exact hk_s.mul hφ'_s
  refine ⟨h_meas_rhs.aestronglyMeasurable.congr h_ae_eq.symm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq_lint : ∫⁻ s in Set.Ioc 0 z.1, ‖k z.1 s z.2 * φ (s, z.2)‖ₑ =
      ∫⁻ s in Set.Ioc 0 z.1, ENNReal.ofReal |k z.1 s z.2| * ENNReal.ofReal |φ (s, z.2)| := by
    refine lintegral_congr fun s ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  rw [heq_lint]
  exact hz_lt

/-- Nemytskii composition `z ↦ f z.1 (X z) z.2` belongs to `L²([0, 1] × Ω)`. -/
theorem memLp_comp_volterra {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : ℝ → ℝ → Ω → ℝ} {L : ℝ}
    (hL : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |f s x ω - f s y ω| ≤ L * |x - y|)
    (hf_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ f p.1.1 p.1.2 p.2))
    (hf_zero : MemLp (fun z : ℝ × Ω ↦ f z.1 0 z.2) 2 (volterraMeasure μ))
    (X : Lp ℝ 2 (volterraMeasure μ)) :
    MemLp (fun z : ℝ × Ω ↦ f z.1 (X z) z.2) 2 (volterraMeasure μ) := by
  have h_ae_t : ∀ᵐ z ∂(volterraMeasure μ), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [volterraMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hL_z : ∀ᵐ z ∂(volterraMeasure μ),
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |f s x z.2 - f s y z.2| ≤ L * |x - y| := by
    rw [volterraMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae hL
  have hmeas : AEStronglyMeasurable (fun z : ℝ × Ω ↦ f z.1 (X z) z.2) (volterraMeasure μ) :=
    (hf_meas.comp_aemeasurable
      ((measurable_fst.aemeasurable.prodMk (Lp.aestronglyMeasurable X).aemeasurable).prodMk
        measurable_snd.aemeasurable)).aestronglyMeasurable
  have hdom_mem : MemLp (fun z : ℝ × Ω ↦ L * |X z| + |f z.1 0 z.2|) 2 (volterraMeasure μ) :=
    ((Lp.memLp X).abs.const_mul L).add hf_zero.abs
  refine hdom_mem.mono' hmeas ?_
  filter_upwards [h_ae_t, hL_z] with z hz hzL
  rw [Real.norm_eq_abs]
  calc
    |f z.1 (X z) z.2| = |(f z.1 (X z) z.2 - f z.1 0 z.2) + f z.1 0 z.2| := by ring_nf
    _ ≤ |f z.1 (X z) z.2 - f z.1 0 z.2| + |f z.1 0 z.2| := abs_add_le _ _
    _ ≤ L * |X z - 0| + |f z.1 0 z.2| := by gcongr; exact hzL z.1 hz (X z) 0
    _ = L * |X z| + |f z.1 0 z.2| := by rw [sub_zero]

/-- **Theorem 4.2 (`L²` well-definedness of the stochastic Volterra
operator)**: under measurable Schur `L¹` row/column bounds `A, B : ℝ≥0`, almost-sure
`L`-Lipschitz random nonlinearity `f`, `h ∈ L²`, and `f(·, 0, ·) ∈ L²`,
`stochasticVolterraFun h k f X` lies in `L²([0, 1] × Ω)`. -/
theorem memLp_stochasticVolterraFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {h : ℝ × Ω → ℝ} {k : ℝ → ℝ → Ω → ℝ} {f : ℝ → ℝ → Ω → ℝ}
    (hh_mem : MemLp h 2 (volterraMeasure μ))
    (hk_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ k p.1.1 p.1.2 p.2))
    {A B : ℝ≥0}
    (hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ A)
    (hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ B)
    {L : ℝ}
    (hL : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |f s x ω - f s y ω| ≤ L * |x - y|)
    (hf_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ f p.1.1 p.1.2 p.2))
    (hf_zero : MemLp (fun z : ℝ × Ω ↦ f z.1 0 z.2) 2 (volterraMeasure μ))
    (X : Lp ℝ 2 (volterraMeasure μ)) :
    MemLp (stochasticVolterraFun h k f X) 2 (volterraMeasure μ) := by
  have h_ae_t : ∀ᵐ z ∂(volterraMeasure μ), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [volterraMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hφ_mem : MemLp (fun z : ℝ × Ω ↦ f z.1 (X z) z.2) 2 (volterraMeasure μ) :=
    memLp_comp_volterra μ hL hf_meas hf_zero X
  obtain ⟨hint_meas, hint_eLp⟩ :=
    volterra_integral_aestronglyMeasurable_and_bound μ hk_meas hA hB hφ_mem
  have hint_mem : MemLp (fun z : ℝ × Ω ↦
      if z.1 ∈ Set.Icc (0 : ℝ) 1 then
        ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * f s (X (s, z.2)) z.2
      else 0)
      2 (volterraMeasure μ) := by
    rw [memLp_iff]
    exact hint_eLp.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top))
      hφ_mem.eLpNorm_lt_top)
  have hsum_mem : MemLp (fun z : ℝ × Ω ↦
      h z + if z.1 ∈ Set.Icc (0 : ℝ) 1 then
        ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * f s (X (s, z.2)) z.2 else 0)
      2 (volterraMeasure μ) := hh_mem.add hint_mem
  refine hsum_mem.ae_eq ?_
  filter_upwards [h_ae_t] with z hz
  rw [stochasticVolterraFun_def]
  simp only [hz, ↓reduceIte]

/-- The bounded stochastic Volterra integral operator on `Lp ℝ 2 (volterraMeasure μ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def volterraOperator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] {h : ℝ × Ω → ℝ} {k : ℝ → ℝ → Ω → ℝ} {f : ℝ → ℝ → Ω → ℝ}
    (hh_mem : MemLp h 2 (volterraMeasure μ))
    (hk_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ k p.1.1 p.1.2 p.2))
    {A B : ℝ≥0}
    (hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ A)
    (hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ B)
    {L : ℝ}
    (hL : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |f s x ω - f s y ω| ≤ L * |x - y|)
    (hf_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ f p.1.1 p.1.2 p.2))
    (hf_zero : MemLp (fun z : ℝ × Ω ↦ f z.1 0 z.2) 2 (volterraMeasure μ))
    (X : Lp ℝ 2 (volterraMeasure μ)) : Lp ℝ 2 (volterraMeasure μ) :=
  (memLp_stochasticVolterraFun μ hh_mem hk_meas hA hB hL hf_meas hf_zero X).toLp _

lemma volterraOperator_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {h : ℝ × Ω → ℝ} {k : ℝ → ℝ → Ω → ℝ} {f : ℝ → ℝ → Ω → ℝ}
    (hh_mem : MemLp h 2 (volterraMeasure μ))
    (hk_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ k p.1.1 p.1.2 p.2))
    {A B : ℝ≥0}
    (hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ A)
    (hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ B)
    {L : ℝ}
    (hL : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |f s x ω - f s y ω| ≤ L * |x - y|)
    (hf_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ f p.1.1 p.1.2 p.2))
    (hf_zero : MemLp (fun z : ℝ × Ω ↦ f z.1 0 z.2) 2 (volterraMeasure μ))
    (X : Lp ℝ 2 (volterraMeasure μ)) :
    volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero X =
      (memLp_stochasticVolterraFun μ hh_mem hk_meas hA hB hL hf_meas hf_zero X).toLp _ :=
  rfl

lemma volterraOperator_ae_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {h : ℝ × Ω → ℝ} {k : ℝ → ℝ → Ω → ℝ} {f : ℝ → ℝ → Ω → ℝ}
    (hh_mem : MemLp h 2 (volterraMeasure μ))
    (hk_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ k p.1.1 p.1.2 p.2))
    {A B : ℝ≥0}
    (hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ A)
    (hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ B)
    {L : ℝ}
    (hL : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |f s x ω - f s y ω| ≤ L * |x - y|)
    (hf_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ f p.1.1 p.1.2 p.2))
    (hf_zero : MemLp (fun z : ℝ × Ω ↦ f z.1 0 z.2) 2 (volterraMeasure μ))
    (X : Lp ℝ 2 (volterraMeasure μ)) :
    (volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero X : ℝ × Ω → ℝ)
      =ᵐ[volterraMeasure μ] stochasticVolterraFun h k f X :=
  MemLp.coeFn_toLp _

end VolterraOperatorConstruction

end Papers.arxiv_2509_06962
