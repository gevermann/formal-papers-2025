/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. de Carvalho-Neto, Cícero L.
   Frota, Pedro G. P. Torelli, "A General Version of Carathéodory's Existence and Uniqueness
   Theorem", arXiv:2505.24516 (v1), https://arxiv.org/abs/2505.24516v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24516.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Fractional Calculus Regularity and Weak Caputo Fundamental Theorem

Proves under standard Lean axioms the Riemann–Liouville $L^1$ semigroup law, the $L^p \to C([0, T])$
continuity and Hölder bound for Riemann–Liouville fractional integrals of order $\alpha > 1 / p$,
the $W^{1, 1}(0, T)$ domain characterization of weak Caputo derivatives, and both directions of the
fractional fundamental theorem of calculus for `arXiv:2505.24516v1`.

## Main declarations

- `Papers.arxiv_2505_24516.riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn`,
  `Papers.arxiv_2505_24516.integrableOn_riemannLiouvilleIntegral_of_integrableOn`,
  `Papers.arxiv_2505_24516.riemannLiouvilleIntegral_fubini_one`: $L^1(0, T)$ semigroup and Fubini
  identities for Riemann–Liouville fractional integrals.
- `Papers.arxiv_2505_24516.riemannLiouvilleIntegrable_of_memLp`,
  `Papers.arxiv_2505_24516.norm_riemannLiouvilleIntegral_le_of_memLp`,
  `Papers.arxiv_2505_24516.continuousOn_riemannLiouvilleIntegral_of_memLp`,
  `Papers.arxiv_2505_24516.riemannLiouvilleIntegral_memLp_of_memLp`: $L^p \to C([0, T])$
  regularity and explicit Hölder bound when $1 < p$ and $1 / p < \alpha$.
- `Papers.arxiv_2505_24516.exists_hasWeakCaputoDeriv_iff`,
  `Papers.arxiv_2505_24516.riemannLiouvilleIntegral_hasWeakCaputoDeriv_ae_eq`,
  `Papers.arxiv_2505_24516.riemannLiouvilleIntegral_weakCaputoDeriv_ae_eq`,
  `Papers.arxiv_2505_24516.riemannLiouvilleIntegral_weakCaputoDeriv_ae_eq_of_w11`,
  `Papers.arxiv_2505_24516.riemannLiouvilleIntegral_hasWeakCaputoDeriv_eqOn`,
  `Papers.arxiv_2505_24516.hasWeakCaputoDeriv_of_eqOn_add_riemannLiouvilleIntegral`: weak Caputo
  derivative domain equivalence and fractional fundamental theorem of calculus.

## Source correspondence

- `Fract_Carath10.tex` (`arXiv:2505.24516v1`):
  - Section 2 Definition (L253–259): `exists_hasWeakCaputoDeriv_iff`.
  - Section 2 Proposition `\ref{202504011515}` (L263–265):
    `riemannLiouvilleIntegral_hasWeakCaputoDeriv_ae_eq`,
    `riemannLiouvilleIntegral_weakCaputoDeriv_ae_eq`,
    `riemannLiouvilleIntegral_weakCaputoDeriv_ae_eq_of_w11`.
  - Section 2 Theorem `\ref{202504011518}` (L267–268):
    `continuousOn_riemannLiouvilleIntegral_of_memLp`,
    `norm_riemannLiouvilleIntegral_le_of_memLp`.

## Formalization Notes

None in Section 2 (minor variable typo $f$ vs $h$ in Proposition `\ref{202504011515}` L264).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2505_24516

/-! ### $L^1$ Semigroup and $L^p$ Continuity of the Riemann–Liouville Integral -/

section RiemannLiouvilleLp

private lemma integrableOn_sub_rpow_Ioo {β a b : ℝ} (hβ : -1 < β) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ (b - s) ^ β) (Ioo a b) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ β) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' hβ
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (by simpa [sub_self] using (h0.comp_sub_left b).symm)

private lemma integral_sub_rpow_Ioo {β a b : ℝ} (hβ : -1 < β) (hab : a ≤ b) :
    (∫ s in Ioo a b, (b - s) ^ β) = ((b - a) ^ (β + 1)) / (β + 1) := by
  have hβ1 : 0 < β + 1 := by linarith
  rcases eq_or_lt_of_le hab with rfl | _
  · simp [Real.zero_rpow hβ1.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ β) b, sub_self,
      integral_rpow (Or.inl hβ), Real.zero_rpow hβ1.ne', sub_zero]

private lemma eLpNorm_of_integrable_norm_rpow {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} {q : ℝ} (hq : 0 < q) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun s ↦ ‖f s‖ ^ q) μ) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal = (∫ s, ‖f s‖ ^ q ∂μ) ^ (1 / q) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hnn : 0 ≤ ∫ s, ‖f s‖ ^ q ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hlint : ∫⁻ s, ‖f s‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ s, ‖f s‖ ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun _ ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
  have hel : eLpNorm f (ENNReal.ofReal q) μ =
      ENNReal.ofReal ((∫ s, ‖f s‖ ^ q ∂μ) ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf_meas,
      ENNReal.toReal_ofReal hq.le, hlint, ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
  exact ⟨memLp_iff.mpr (hel ▸ ENNReal.ofReal_lt_top),
    by rw [hel, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _)]⟩

private lemma memLp_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {g : ℝ → E} (q : ℝ≥0∞) (hg : ContinuousOn g (Icc 0 T)) :
    MemLp g q (volume.restrict (Ioo 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (memLp_top_of_bound ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo) C ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

/-- Almost-everywhere congruence on `(0, T)` preserves `riemannLiouvilleIntegral α 0` on
`[0, T]`. -/
theorem riemannLiouvilleIntegral_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {f g : ℝ → E} (hfg : f =ᵐ[volume.restrict (Ioo 0 T)] g) :
    ∀ t ∈ Icc 0 T, riemannLiouvilleIntegral α 0 f t = riemannLiouvilleIntegral α 0 g t := by
  intro t ht
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hfg] with s hs
  rw [hs]

/-- Semigroup and integrability law for Riemann–Liouville fractional integrals of an integrable
function when `α > 0`, `β > 0`, and `1 ≤ α + β`. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {α β T t : ℝ} {g : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ α + β) (hg : IntegrableOn g (Ioo 0 T))
    (ht : t ∈ Icc 0 T) :
    RiemannLiouvilleIntegrable α 0 (riemannLiouvilleIntegral β 0 g) t ∧
      riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral β 0 g) t =
        riemannLiouvilleIntegral (α + β) 0 g t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact ⟨riemannLiouvilleIntegrable_of_le le_rfl _, by simp⟩
  · have hg_t : IntegrableOn g (Ioo 0 t) := hg.mono_set (Ioo_subset_Ioo_right ht.2)
    let μ : Measure ℝ := volume.restrict (Ioo 0 t)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    let K : ℝ × ℝ → E := S.indicator fun p ↦
      (((t - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (β - 1) / Real.Gamma β)) • g p.2
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hGαβ : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (by linarith)
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_
        (isOpen_lt continuous_snd continuous_fst).measurableSet
      have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ (α - 1) / Real.Gamma α :=
        ((measurable_const.sub measurable_fst).pow_const _).div_const _
      have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (β - 1) / Real.Gamma β :=
        ((measurable_fst.sub measurable_snd).pow_const _).div_const _
      exact (hm1.mul hm2).aestronglyMeasurable.smul (hg_t.comp_snd μ).aestronglyMeasurable
    have hK_slice_r : ∀ r ∈ Ioo 0 t, ∀ s ∈ Ioo 0 t, K (r, s) = (Ioo 0 r).indicator
        (fun s ↦ ((t - r) ^ (α - 1) / Real.Gamma α) •
          (((r - s) ^ (β - 1) / Real.Gamma β) • g s)) s := fun r _ s hs ↦ by
      by_cases hsr : s < r <;> simp [K, S, hsr, hs.1, smul_smul]
    have hK_slice_s : ∀ s ∈ Ioo 0 t, ∀ r ∈ Ioo 0 t, K (r, s) = (Ioo s t).indicator
        (fun r ↦ (((t - r) ^ (α - 1) / Real.Gamma α) *
          ((r - s) ^ (β - 1) / Real.Gamma β)) • g s) r := fun s _ r hr ↦ by
      by_cases hsr : s < r <;> simp [K, S, hsr, hr.2]
    have hbeta_kernel : ∀ s ∈ Ioo 0 t, (∫ r in Ioo s t,
        ((t - r) ^ (α - 1) / Real.Gamma α) * ((r - s) ^ (β - 1) / Real.Gamma β)) =
          (t - s) ^ (α + β - 1) / Real.Gamma (α + β) := by
      intro s hs
      have hpull : (∫ r in Ioo s t,
          ((t - r) ^ (α - 1) / Real.Gamma α) * ((r - s) ^ (β - 1) / Real.Gamma β)) =
          (Real.Gamma β)⁻¹ * riemannLiouvilleIntegral α s (fun r ↦ (r - s) ^ (β - 1)) t := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring
      rw [hpull, riemannLiouvilleIntegral_sub_rpow hα (by linarith) hs.2,
        show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
        show α + (β - 1) = α + β - 1 by ring]
      field_simp [hGβ.ne']
    have hK_int : Integrable K (μ.prod μ) := by
      rw [integrable_prod_iff' hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hrl : IntegrableOn
            (fun r ↦ ((t - r) ^ (α - 1) / Real.Gamma α) * (r - s) ^ (β - 1)) (Ioo s t) := by
          simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul] using
            riemannLiouvilleIntegrable_sub_rpow hα (by linarith : -1 < β - 1) s t
        have hscal : IntegrableOn
            (fun r ↦ ((t - r) ^ (α - 1) / Real.Gamma α) * ((r - s) ^ (β - 1) / Real.Gamma β))
            (Ioo s t) := IntegrableOn.congr_fun (hrl.const_mul (Real.Gamma β)⁻¹)
          (fun _ _ ↦ by ring) measurableSet_Ioo
        have hint : Integrable ((Ioo s t).indicator fun r ↦ (((t - r) ^ (α - 1) / Real.Gamma α) *
            ((r - s) ^ (β - 1) / Real.Gamma β)) • g s) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)]
          exact hscal.smul_const (g s)
        exact hint.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact (hK_slice_s s hs r hr).symm)
      · have hmeas_norm : AEStronglyMeasurable (fun s ↦ ∫ r, ‖K (r, s)‖ ∂μ) μ :=
          hK_meas.prod_swap.norm.integral_prod_right'
        refine (hg_t.norm.const_mul (t ^ (α + β - 1) / Real.Gamma (α + β))).mono' hmeas_norm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have heq : (∫ r, ‖K (r, s)‖ ∂μ) = (∫ r in Ioo s t, ((t - r) ^ (α - 1) / Real.Gamma α) *
            ((r - s) ^ (β - 1) / Real.Gamma β)) * ‖g s‖ := by
          symm
          rw [← integral_mul_const,
            ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le),
            ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          rw [hK_slice_s s hs r hr, norm_indicator_eq_indicator_norm]
          by_cases hmem : r ∈ Ioo s t
          · simp [indicator_of_mem hmem, norm_smul,
              abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hmem.2) _),
              abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hmem.1) _),
              abs_of_pos hGα, abs_of_pos hGβ]
          · simp [indicator_of_notMem hmem]
        rw [heq, hbeta_kernel s hs]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_pos.mpr hs.2).le (by linarith [hs.1]) (by linarith)) hGαβ.le)
          (norm_nonneg _)
    have hslice_eq : ∀ r ∈ Ioo 0 t, (∫ s, K (r, s) ∂μ) =
        ((t - r) ^ (α - 1) / Real.Gamma α) • riemannLiouvilleIntegral β 0 g r := fun r hr ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo (hK_slice_r r hr),
        integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hr.2.le),
        integral_smul, riemannLiouvilleIntegral_def]
    refine ⟨?_, ?_⟩
    · rw [riemannLiouvilleIntegrable_iff, IntegrableOn]
      exact hK_int.integral_prod_left.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr; exact hslice_eq r hr)
    · have hlhs : riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral β 0 g) t =
          ∫ r, ∫ s, K (r, s) ∂μ ∂μ := by
        rw [riemannLiouvilleIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ (hslice_eq r hr).symm
      have hrhs : (∫ s, ∫ r, K (r, s) ∂μ ∂μ) = riemannLiouvilleIntegral (α + β) 0 g t := by
        rw [riemannLiouvilleIntegral_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [setIntegral_congr_fun measurableSet_Ioo (hK_slice_s s hs),
          integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le),
          integral_smul_const, hbeta_kernel s hs]
      rw [hlhs, ← integral_prod K hK_int, integral_prod_symm K hK_int, hrhs]

/-- For `α > 0` and `g ∈ L^1(0, T)`, `I_{0^+}^α g` is integrable on `(0, T)`. -/
theorem integrableOn_riemannLiouvilleIntegral_of_integrableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {α T : ℝ} {g : ℝ → E}
    (hα : 0 < α) (hg : IntegrableOn g (Ioo 0 T)) :
    IntegrableOn (riemannLiouvilleIntegral α 0 g) (Ioo 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT]; exact integrableOn_empty
  · have hrl := (riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn
      zero_lt_one hα (by linarith) hg ⟨hT.le, le_rfl⟩).1
    rw [riemannLiouvilleIntegrable_iff] at hrl
    simpa [Real.Gamma_one] using hrl

/-- Fubini / semigroup identity between `J^1`, `J^α`, and `J^{α + 1}` for `g ∈ L^1(0, T)`. -/
theorem riemannLiouvilleIntegral_fubini_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α T t : ℝ} {g : ℝ → E}
    (hα : 0 < α) (hg : IntegrableOn g (Ioo 0 T)) (ht : t ∈ Icc 0 T) :
    (∫ r in Ioo 0 t, riemannLiouvilleIntegral α 0 g r) =
        riemannLiouvilleIntegral (α + 1) 0 g t ∧
      riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral 1 0 g) t =
        riemannLiouvilleIntegral (α + 1) 0 g t := by
  refine ⟨?_, (riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn
      hα zero_lt_one (by linarith) hg ht).2⟩
  rw [← riemannLiouvilleIntegral_one,
    (riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn
      zero_lt_one hα (by linarith) hg ht).2, add_comm]

private lemma riemannLiouville_memLp_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p α T t : ℝ} {f : ℝ → E} (hp : 1 < p) (hα : 1 / p < α)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))) (ht : t ∈ Icc 0 T) :
    RiemannLiouvilleIntegrable α 0 f t ∧
      ‖riemannLiouvilleIntegral α 0 f t‖ ≤
        (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))).toReal / Real.Gamma α *
          ((p - 1) / (α * p - 1)) ^ ((p - 1) / p) * t ^ (α - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α := (one_div_pos.mpr hp0).trans hα
  have hαsub : 0 < α - 1 / p := sub_pos.mpr hα
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · refine ⟨riemannLiouvilleIntegrable_of_le le_rfl f, ?_⟩
    rw [riemannLiouvilleIntegral_same, norm_zero, Real.zero_rpow hαsub.ne', mul_zero]
  · let q : ℝ := p / (p - 1)
    have hqp : q.HolderConjugate p := ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl).symm
    have hsub : 0 < p - 1 := sub_pos.mpr hp
    have hαp : 0 < α * p - 1 := by linarith [(div_lt_iff₀ hp0).mp hα]
    have hexp_eq : (α - 1) * q + 1 = (α * p - 1) / (p - 1) := by
      dsimp [q]; field_simp [hsub.ne']; ring
    have hexp : -1 < (α - 1) * q := by
      have : 0 < (α - 1) * q + 1 := by rw [hexp_eq]; positivity
      linarith
    let ν : Measure ℝ := volume.restrict (Ioo 0 t)
    let k : ℝ → ℝ := fun s ↦ (t - s) ^ (α - 1) / Real.Gamma α
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hk_eq : (fun s ↦ ‖k s‖ ^ q) =ᵐ[ν]
        fun s ↦ (Real.Gamma α) ^ (-q) * (t - s) ^ ((α - 1) * q) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.rpow_pos_of_pos hts _) hG),
        div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hts.le _) (inv_nonneg.mpr hG.le),
        ← Real.rpow_mul hts.le, Real.inv_rpow hG.le, ← Real.rpow_neg hG.le, mul_comm]
    obtain ⟨hk_lp, hk_norm⟩ := eLpNorm_of_integrable_norm_rpow (f := k) (μ := ν) hqp.pos
      (((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable
      (((integrableOn_sub_rpow_Ioo hexp ht0.le).const_mul _).congr hk_eq.symm)
    have hf_ν : MemLp f (ENNReal.ofReal p) ν :=
      hf.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
      ⟨by simpa using hqp.inv_add_inv_ennreal⟩
    have hkf_int : Integrable (k • f) ν := memLp_one_iff_integrable.mp (hk_lp.smul hf_ν)
    refine ⟨by rwa [riemannLiouvilleIntegrable_iff, IntegrableOn], ?_⟩
    have hfin_rhs : eLpNorm k (ENNReal.ofReal q) ν * eLpNorm f (ENNReal.ofReal p) ν ≠ ⊤ :=
      ENNReal.mul_ne_top hk_lp.eLpNorm_lt_top.ne hf_ν.eLpNorm_lt_top.ne
    have hf_mono : (eLpNorm f (ENNReal.ofReal p) ν).toReal ≤
        (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))).toReal :=
      ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
        (eLpNorm_mono_measure f (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
    have hle1 : ‖riemannLiouvilleIntegral α 0 f t‖ ≤ (eLpNorm k (ENNReal.ofReal q) ν).toReal *
        (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))).toReal := by
      rw [riemannLiouvilleIntegral_def]
      calc ‖∫ s, (k • f) s ∂ν‖
          ≤ ∫ s, ‖(k • f) s‖ ∂ν := norm_integral_le_integral_norm _
        _ = (eLpNorm (k • f) 1 ν).toReal := by
            rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
              ofReal_integral_norm_eq_lintegral_eNorm hkf_int,
              eLpNorm_one_eq_lintegral_eNorm hkf_int.aestronglyMeasurable]
        _ ≤ (eLpNorm k (ENNReal.ofReal q) ν).toReal * (eLpNorm f (ENNReal.ofReal p) ν).toReal := by
            rw [← ENNReal.toReal_mul]
            exact ENNReal.toReal_mono hfin_rhs (eLpNorm_smul_le_mul_eLpNorm_of_pos zero_lt_one)
        _ ≤ (eLpNorm k (ENNReal.ofReal q) ν).toReal *
              (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))).toReal :=
            mul_le_mul_of_nonneg_left hf_mono ENNReal.toReal_nonneg
    have hk_val : (eLpNorm k (ENNReal.ofReal q) ν).toReal =
        (Real.Gamma α)⁻¹ * ((p - 1) / (α * p - 1)) ^ ((p - 1) / p) * t ^ (α - 1 / p) := by
      have h1q : 1 / q = (p - 1) / p := by dsimp [q]; field_simp [hp0.ne', hsub.ne']
      rw [hk_norm, integral_congr_ae hk_eq, integral_const_mul,
        integral_sub_rpow_Ioo hexp ht0.le, sub_zero, hexp_eq, h1q,
        show t ^ ((α * p - 1) / (p - 1)) / ((α * p - 1) / (p - 1)) =
          ((p - 1) / (α * p - 1)) * t ^ ((α * p - 1) / (p - 1)) by field_simp [hsub.ne', hαp.ne'],
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hG.le, ← Real.rpow_mul ht0.le,
        show -q * ((p - 1) / p) = -1 by dsimp [q]; field_simp [hp0.ne', hsub.ne'],
        Real.rpow_neg_one,
        show (α * p - 1) / (p - 1) * ((p - 1) / p) = α - 1 / p by field_simp [hp0.ne', hsub.ne'],
        ← mul_assoc]
    exact hle1.trans_eq (by rw [hk_val]; ring)

/-- For `1 < p`, `1 / p < α`, and `f ∈ L^p(0, T)`, `f` is Riemann–Liouville integrable of order
`α` at every `t ∈ [0, T]`. -/
theorem riemannLiouvilleIntegrable_of_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p α T t : ℝ} {f : ℝ → E} (hp : 1 < p) (hα : 1 / p < α)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))) (ht : t ∈ Icc 0 T) :
    RiemannLiouvilleIntegrable α 0 f t :=
  (riemannLiouville_memLp_aux hp hα hf ht).1

/-- Explicit Hölder norm bound on `riemannLiouvilleIntegral α 0 f t` for `f ∈ L^p(0, T)` with
`1 < p` and `1 / p < α`. -/
theorem norm_riemannLiouvilleIntegral_le_of_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p α T t : ℝ} {f : ℝ → E} (hp : 1 < p) (hα : 1 / p < α)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))) (ht : t ∈ Icc 0 T) :
    ‖riemannLiouvilleIntegral α 0 f t‖ ≤
      (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))).toReal / Real.Gamma α *
        ((p - 1) / (α * p - 1)) ^ ((p - 1) / p) * t ^ (α - 1 / p) :=
  (riemannLiouville_memLp_aux hp hα hf ht).2

/-- For `1 < p`, `1 / p < α`, and `f ∈ L^p(0, T)`, `riemannLiouvilleIntegral α 0 f` is continuous
on `[0, T]`. -/
theorem continuousOn_riemannLiouvilleIntegral_of_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p α T : ℝ} {f : ℝ → E} (hp : 1 < p) (hα : 1 / p < α)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))) :
    ContinuousOn (riemannLiouvilleIntegral α 0 f) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [Icc_eq_empty_of_lt hT]; exact continuousOn_empty _
  rcases eq_or_lt_of_le hT with rfl | hT0
  · rw [Icc_self]; exact continuousOn_singleton _ _
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α := (one_div_pos.mpr hp0).trans hα
  have hαsub : 0 < α - 1 / p := sub_pos.mpr hα
  have hsub : 0 < p - 1 := sub_pos.mpr hp
  have hαp : 0 < α * p - 1 := by linarith [(div_lt_iff₀ hp0).mp hα]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hf₀ : MemLp ((Ioo 0 T).indicator f) (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hf
  let C_T : ℝ := (Real.Gamma α)⁻¹ * ((p - 1) / (α * p - 1)) ^ ((p - 1) / p) * T ^ (α - 1 / p)
  have hCT_pos : 0 < C_T := by positivity
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let η : ℝ := ε / (4 * C_T)
  have hη_pos : 0 < η := by positivity
  obtain ⟨g, _, h_err, hg_cont, hg_lp⟩ := hf₀.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hg_μ : MemLp g (ENNReal.ofReal p) μ := hg_lp.mono_measure Measure.restrict_le_self
  have herr_μ : (eLpNorm (f - g) (ENNReal.ofReal p) μ).toReal ≤ η := by
    have hae : f - g =ᵐ[μ] (Ioo 0 T).indicator f - g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; simp [indicator_of_mem hs]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((eLpNorm_congr_ae hae).le.trans
      ((eLpNorm_restrict_le _ _ _ _).trans h_err))).trans_eq (ENNReal.toReal_ofReal hη_pos.le)
  have hfg_unif : ∀ t ∈ Icc 0 T,
      ‖riemannLiouvilleIntegral α 0 f t - riemannLiouvilleIntegral α 0 g t‖ ≤ ε / 4 := fun t ht ↦ by
    rw [← riemannLiouvilleIntegral_sub (riemannLiouvilleIntegrable_of_memLp hp hα hf ht)
      (riemannLiouvilleIntegrable_of_memLp hp hα hg_μ ht)]
    calc ‖riemannLiouvilleIntegral α 0 (f - g) t‖
        ≤ (eLpNorm (f - g) (ENNReal.ofReal p) μ).toReal * C_T := by
          dsimp [C_T]
          exact ((norm_riemannLiouvilleIntegral_le_of_memLp hp hα (hf.sub hg_μ) ht).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hαsub.le)
              (by positivity))).trans_eq (by ring)
      _ ≤ η * C_T := mul_le_mul_of_nonneg_right herr_μ hCT_pos.le
      _ = ε / 4 := by dsimp [η]; field_simp [hCT_pos.ne']
  have hg_rl_cont := continuousOn_riemannLiouvilleIntegral hα0 hT hg_cont.continuousOn
  rw [Metric.continuousOn_iff] at hg_rl_cont
  obtain ⟨δ, hδ, hg_ball⟩ := hg_rl_cont t₀ ht₀ (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hg_lt : ‖riemannLiouvilleIntegral α 0 g t - riemannLiouvilleIntegral α 0 g t₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hg_ball t ht hdist
  have htri : ‖riemannLiouvilleIntegral α 0 f t - riemannLiouvilleIntegral α 0 f t₀‖ ≤
      ‖riemannLiouvilleIntegral α 0 f t - riemannLiouvilleIntegral α 0 g t‖ +
        ‖riemannLiouvilleIntegral α 0 g t - riemannLiouvilleIntegral α 0 g t₀‖ +
        ‖riemannLiouvilleIntegral α 0 f t₀ - riemannLiouvilleIntegral α 0 g t₀‖ := by
    rw [show riemannLiouvilleIntegral α 0 f t - riemannLiouvilleIntegral α 0 f t₀ =
      (riemannLiouvilleIntegral α 0 f t - riemannLiouvilleIntegral α 0 g t) +
        (riemannLiouvilleIntegral α 0 g t - riemannLiouvilleIntegral α 0 g t₀) -
        (riemannLiouvilleIntegral α 0 f t₀ - riemannLiouvilleIntegral α 0 g t₀) by abel]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith [hfg_unif t ht, hfg_unif t₀ ht₀]

/-- For `1 < p`, `1 / p < α`, and `f ∈ L^p(0, T)`, `riemannLiouvilleIntegral α 0 f` belongs to
`L^q(0, T)` for every `q : ℝ≥0∞`. -/
theorem riemannLiouvilleIntegral_memLp_of_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p α T : ℝ} {f : ℝ → E} (q : ℝ≥0∞) (hp : 1 < p) (hα : 1 / p < α)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))) :
    MemLp (riemannLiouvilleIntegral α 0 f) q (volume.restrict (Ioo 0 T)) :=
  memLp_of_continuousOn_Icc q (continuousOn_riemannLiouvilleIntegral_of_memLp hp hα hf)

end RiemannLiouvilleLp

/-! ### Weak Caputo Derivative and Fractional Fundamental Theorem of Calculus -/

section WeakCaputo

private lemma hasWeakLineDerivOn_const_riemannLiouville {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α T : ℝ} (hα : α ∈ Ioo 0 1) (hT : 0 ≤ T) (c : E) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (riemannLiouvilleIntegral (1 - α) 0 (fun _ ↦ c))
      (fun t ↦ (t ^ (-α) / Real.Gamma (1 - α)) • c) 1 ∧
      IntegrableOn (fun t ↦ (t ^ (-α) / Real.Gamma (1 - α)) • c) (Ioo 0 T) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hderiv_int : IntegrableOn (fun t : ℝ ↦ (t ^ (-α) / Real.Gamma (1 - α)) • c) (Ioo 0 T) := by
    rcases eq_or_lt_of_le hT with rfl | _
    · simp
    · have hrpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) volume 0 T :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.2])
      exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp hrpow).div_const
        (Real.Gamma (1 - α))).smul_const c
  refine ⟨?_, hderiv_int⟩
  let u : ℝ → E := fun t ↦ (t ^ (1 - α) / Real.Gamma (1 - α + 1)) • c
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr h1α.le).div_const _).smul
      continuous_const).continuousOn
  have hu_int : IntegrableOn u (Ioo 0 T) := hu_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hu_eq : u =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral (1 - α) 0 (fun _ ↦ c) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [riemannLiouvilleIntegral_const h1α ht.1.le c, sub_zero]
  have hu_line : ∀ t ∈ Ioo 0 T,
      HasLineDerivAt ℝ u ((t ^ (-α) / Real.Gamma (1 - α)) • c) t 1 := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (1 - α) / Real.Gamma (1 - α + 1))
        (t ^ (-α) / Real.Gamma (1 - α)) t := by
      refine ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).div_const _).congr_deriv ?_
      rw [Real.Gamma_add_one h1α.ne', show 1 - α - 1 = -α by ring]
      field_simp [h1α.ne', hG1α.ne']
    simpa using (hd1.smul_const c).hasFDerivAt.hasLineDerivAt 1
  exact (TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hu_int.locallyIntegrableOn
    hderiv_int.locallyIntegrableOn hu_line).congr_ae hu_eq

/-- For `α ∈ (0, 1)` and `f ∈ C([0, T]; E)`, `f` admits an integrable weak Caputo derivative on
`(0, T)` if and only if `I_{0^+}^{1 - α} f` belongs to `W^{1, 1}(0, T; E)`. -/
theorem exists_hasWeakCaputoDeriv_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α T : ℝ} {f : ℝ → E} (hα : α ∈ Ioo 0 1) (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) :
    (∃ g, HasWeakCaputoDeriv α T f g) ↔
      IntegrableOn (riemannLiouvilleIntegral (1 - α) 0 f) (Ioo 0 T) ∧
        ∃ w, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
          (riemannLiouvilleIntegral (1 - α) 0 f) w 1 ∧ IntegrableOn w (Ioo 0 T) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hrl_int : IntegrableOn (riemannLiouvilleIntegral (1 - α) 0 f) (Ioo 0 T) :=
    (continuousOn_riemannLiouvilleIntegral h1α hT hf).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  obtain ⟨hc_weak, hc_int⟩ := hasWeakLineDerivOn_const_riemannLiouville hα hT (f 0)
  have hdecomp : MeasureTheory.unitalRiemannLiouvilleIntegral (1 - α) 0 (fun s ↦ f s - f 0)
      =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral (1 - α) 0 f -
        riemannLiouvilleIntegral (1 - α) 0 (fun _ ↦ f 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [unitalRiemannLiouvilleIntegral_of_pos h1α, Pi.sub_apply]
    exact riemannLiouvilleIntegral_sub
      ((hf.mono (Icc_subset_Icc_right ht.2.le)).riemannLiouvilleIntegrable h1α)
      (continuousOn_const.riemannLiouvilleIntegrable h1α)
  constructor
  · rintro ⟨g, hg⟩
    rw [hasWeakCaputoDeriv_iff] at hg
    refine ⟨hrl_int, g + fun t ↦ (t ^ (-α) / Real.Gamma (1 - α)) • f 0, ?_, hg.2.add hc_int⟩
    refine (hg.1.add hc_weak).congr_ae ?_
    filter_upwards [hdecomp] with t ht
    simp [Pi.add_apply, Pi.sub_apply, ht]
  · rintro ⟨_, w, hw_weak, hw_int⟩
    refine ⟨w - fun t ↦ (t ^ (-α) / Real.Gamma (1 - α)) • f 0, ?_⟩
    rw [hasWeakCaputoDeriv_iff]
    refine ⟨(hw_weak.sub hc_weak).congr_ae hdecomp.symm, hw_int.sub hc_int⟩

/-- Left-inverse identity for the weak Caputo derivative of order `α ∈ (0, 1]`: for
`f ∈ C([0, T]; E)` and `HasWeakCaputoDeriv α T f g`, `I_{0^+}^α g` agrees almost everywhere on
`(0, T)` with `t ↦ f t - f 0`. -/
theorem riemannLiouvilleIntegral_hasWeakCaputoDeriv_ae_eq_of_mem_Ioc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α T : ℝ} {f g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hg : HasWeakCaputoDeriv α T f g) :
    riemannLiouvilleIntegral α 0 g =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ f t - f 0 := by
  have : CompleteSpace E := hg.completeSpace
  rw [hasWeakCaputoDeriv_iff] at hg
  rcases eq_or_lt_of_le hT with rfl | hT0
  · simp [Measure.restrict_empty, EventuallyEq]
  let h : ℝ → E := fun s ↦ f s - f 0
  have hh_cont : ContinuousOn h (Icc 0 T) := hf.sub continuousOn_const
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · have hu_eq : MeasureTheory.unitalRiemannLiouvilleIntegral (1 - (1 : ℝ)) 0 h = h := by
      rw [sub_self, unitalRiemannLiouvilleIntegral_zero_order_fun]
    have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ h g 1 := by
      have h1 := hg.1; rwa [hu_eq] at h1
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hftc := hweak.integral_eq_sub hg.2 hh_cont EventuallyEq.rfl
      ⟨le_rfl, hT0.le⟩ (Ioo_subset_Icc_self ht)
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1.le, hftc]
    simp [h]
  · have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
    have hu_eq : MeasureTheory.unitalRiemannLiouvilleIntegral (1 - α) 0 h =
        riemannLiouvilleIntegral (1 - α) 0 h :=
      funext (unitalRiemannLiouvilleIntegral_of_pos h1α 0 h)
    have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (riemannLiouvilleIntegral (1 - α) 0 h) g 1 := by
      have h1 := hg.1; rwa [hu_eq] at h1
    have hu_cont : ContinuousOn (riemannLiouvilleIntegral (1 - α) 0 h) (Icc 0 T) :=
      continuousOn_riemannLiouvilleIntegral h1α hT0.le hh_cont
    have hu_eq_prim : ∀ s ∈ Ioo 0 T,
        riemannLiouvilleIntegral (1 - α) 0 h s = riemannLiouvilleIntegral 1 0 g s := by
      intro s hs
      have hftc := hweak.integral_eq_sub hg.2 hu_cont EventuallyEq.rfl
        ⟨le_rfl, hT0.le⟩ (Ioo_subset_Icc_self hs)
      rw [riemannLiouvilleIntegral_same, sub_zero, intervalIntegral.integral_of_le hs.1.le,
        integral_Ioc_eq_integral_Ioo, ← riemannLiouvilleIntegral_one] at hftc
      exact hftc.symm
    have hprim_eq : ∀ t ∈ Ioo 0 T,
        (∫ s in (0 : ℝ)..t, (riemannLiouvilleIntegral α 0 g s - h s)) = 0 := by
      intro t ht
      have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
      have hlhs : riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0 h) t =
          ∫ s in Ioo 0 t, h s := by
        rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 h1α hh_cont
          (Ioo_subset_Icc_self ht), show α + (1 - α) = 1 by ring, riemannLiouvilleIntegral_one]
      have hfub := riemannLiouvilleIntegral_fubini_one hα0 hg.2 (Ioo_subset_Icc_self ht)
      have hrhs : riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral 1 0 g) t =
          ∫ s in Ioo 0 t, riemannLiouvilleIntegral α 0 g s := hfub.2.trans hfub.1.symm
      have hcongr : riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0 h) t =
          riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral 1 0 g) t :=
        riemannLiouvilleIntegral_congr fun s hs ↦ hu_eq_prim s (hsub hs)
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        integral_sub ((integrableOn_riemannLiouvilleIntegral_of_integrableOn hα0 hg.2).mono_set
          hsub) (hh_cont.integrableOn_Icc.mono_set (hsub.trans Ioo_subset_Icc_self)),
        ← hrhs, ← hcongr, hlhs, sub_self]
    have hw_int : IntegrableOn (fun s ↦ riemannLiouvilleIntegral α 0 g s - h s) (Ioo 0 T) :=
      (integrableOn_riemannLiouvilleIntegral_of_integrableOn hα0 hg.2).sub
        (hh_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    have hw_weak := (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hw_int).congr_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hprim_eq))
    have hae_zero := hw_weak.ae_eq
      (TauCeti.hasWeakLineDerivOn_zero (μ := volume) (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩) (v := 1))
    filter_upwards [hae_zero] with t ht
    exact sub_eq_zero.mp ht

/-- Left-inverse identity for `α ∈ (0, 1)` and `HasWeakCaputoDeriv α T f g`. -/
theorem riemannLiouvilleIntegral_hasWeakCaputoDeriv_ae_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α T : ℝ} {f g : ℝ → E}
    (hα : α ∈ Ioo 0 1) (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hg : HasWeakCaputoDeriv α T f g) :
    riemannLiouvilleIntegral α 0 g =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ f t - f 0 :=
  riemannLiouvilleIntegral_hasWeakCaputoDeriv_ae_eq_of_mem_Ioc hα.1 hα.2.le hT hf hg

/-- Left-inverse identity expressed directly in terms of `weakCaputoDeriv α f`. -/
theorem riemannLiouvilleIntegral_weakCaputoDeriv_ae_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α T : ℝ} {f : ℝ → E}
    (hα : α ∈ Ioo 0 1) (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hdom : ∃ g, HasWeakCaputoDeriv α T f g) :
    riemannLiouvilleIntegral α 0 (weakCaputoDeriv α f) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ f t - f 0 := by
  obtain ⟨g, hg⟩ := hdom
  have hae_g := hg.ae_eq_weakCaputoDeriv hα.1 hα.2.le hT hf
  have hcongr := riemannLiouvilleIntegral_congr_ae (α := α) hae_g
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    riemannLiouvilleIntegral_hasWeakCaputoDeriv_ae_eq hα hT hf hg] with t ht ht_eq
  rw [← hcongr t (Ioo_subset_Icc_self ht), ht_eq]

/-- Left-inverse identity for `weakCaputoDeriv α f` stated directly under the $W^{1, 1}(0, T; E)$
regularity hypothesis on `I_{0^+}^{1 - α} f` for `α ∈ (0, 1)` and `f ∈ C([0, T]; E)`. -/
theorem riemannLiouvilleIntegral_weakCaputoDeriv_ae_eq_of_w11 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {α T : ℝ} {f : ℝ → E}
    (hα : α ∈ Ioo 0 1) (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hw11 : IntegrableOn (riemannLiouvilleIntegral (1 - α) 0 f) (Ioo 0 T) ∧
      ∃ w, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (riemannLiouvilleIntegral (1 - α) 0 f) w 1 ∧ IntegrableOn w (Ioo 0 T)) :
    riemannLiouvilleIntegral α 0 (weakCaputoDeriv α f) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ f t - f 0 :=
  riemannLiouvilleIntegral_weakCaputoDeriv_ae_eq hα hT hf
    ((exists_hasWeakCaputoDeriv_iff hα hT hf).mpr hw11)

/-- Pointwise left-inverse identity on `[0, T]` when the weak Caputo derivative belongs to
`L^p(0, T)` with `1 < p` and `1 / p < α`. -/
theorem riemannLiouvilleIntegral_hasWeakCaputoDeriv_eqOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p α T : ℝ} {f g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hg : HasWeakCaputoDeriv α T f g) (hp : 1 < p) (hαp : 1 / p < α)
    (hg_lp : MemLp g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))) :
    ∀ t ∈ Icc 0 T, riemannLiouvilleIntegral α 0 g t = f t - f 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT0
  · intro t ht; rw [Icc_self, mem_singleton_iff] at ht; subst ht; simp
  · have hae := riemannLiouvilleIntegral_hasWeakCaputoDeriv_ae_eq_of_mem_Ioc hα0 hα1 hT hf hg
    have hc1 := continuousOn_riemannLiouvilleIntegral_of_memLp hp hαp hg_lp
    have hc2 : ContinuousOn (fun t ↦ f t - f 0) (Icc 0 T) := hf.sub continuousOn_const
    exact (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hc1.mono Ioo_subset_Icc_self)
      (hc2.mono Ioo_subset_Icc_self)).of_subset_closure hc1 hc2 Ioo_subset_Icc_self
      (closure_Ioo hT0.ne).ge

/-- Converse fractional fundamental theorem of calculus: if `f t = c + I_{0^+}^α g t` on `[0, T]`
for `α ∈ (0, 1]` and `g ∈ L^1(0, T)`, then `f 0 = c` and `HasWeakCaputoDeriv α T f g`. -/
theorem hasWeakCaputoDeriv_of_eqOn_add_riemannLiouvilleIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {α T : ℝ} {c : E} {f g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T) (hg : IntegrableOn g (Ioo 0 T))
    (hf : ∀ t ∈ Icc 0 T, f t = c + riemannLiouvilleIntegral α 0 g t) :
    f 0 = c ∧ HasWeakCaputoDeriv α T f g := by
  have hf0 : f 0 = c := by simpa using hf 0 ⟨le_rfl, hT⟩
  refine ⟨hf0, ?_⟩
  rw [hasWeakCaputoDeriv_iff]
  refine ⟨?_, hg⟩
  have hprim : MeasureTheory.unitalRiemannLiouvilleIntegral (1 - α) 0 (fun s ↦ f s - f 0)
      =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ ∫ s in (0 : ℝ)..t, g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsub_eq : ∀ s ∈ Ioo 0 t, f s - f 0 = riemannLiouvilleIntegral α 0 g s := fun s hs ↦ by
      rw [hf s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩, hf0, add_sub_cancel_left]
    rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · simp only [sub_self, unitalRiemannLiouvilleIntegral_zero_order]
      rw [hf t (Ioo_subset_Icc_self ht), hf0, add_sub_cancel_left, riemannLiouvilleIntegral_one,
        intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    · have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
      rw [unitalRiemannLiouvilleIntegral_of_pos h1α,
        riemannLiouvilleIntegral_congr hsub_eq,
        (riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn
          h1α hα0 (by linarith) hg (Ioo_subset_Icc_self ht)).2,
        show 1 - α + α = 1 by ring, riemannLiouvilleIntegral_one,
        intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  exact (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg).congr_ae hprim.symm

end WeakCaputo

end Papers.arxiv_2505_24516
