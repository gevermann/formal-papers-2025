module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "A note on the Muckenhoupt class $A_1(\mathbb{R})$", arXiv:2507.10788,
   https://arxiv.org/abs/2507.10788. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10788.LevelSetBound
public import Papers.arxiv_2507_10788.MaximalCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Truncated Layer-Cake and Fubini Estimates for the Maximal Function on `(0, 1)`

This module formalizes the truncated layer-cake and Fubini integral identities (`\eqref{eq:2p2}`–
`\eqref{eq:2p6}`) in Section 2 of Nikolidakis and Tolias (`arXiv:2507.10788`), bounding the
integral of $p \varphi(x) (\min(\mathcal{M}\varphi(x), N))^{p - 1} - (p - 1)
(\min(\mathcal{M}\varphi(x), N))^p$ on $(0, 1)$ by $\left(\int_0^1 \varphi(x)\,dx\right)^p$.

## Main declarations

* `Papers.arxiv_2507_10788.truncMaximal`: truncation $\min((\mathcal{M}\varphi(x))_+, N)$ of the
  unit-interval Hardy–Littlewood maximal function.
* `Papers.arxiv_2507_10788.integral_truncMaximal_rpow_eq`: truncated layer-cake representation
  `\eqref{eq:2p3}`–`\eqref{eq:2p4}`.
* `Papers.arxiv_2507_10788.fubini_truncMaximal_levelSet`: Tonelli/Fubini superlevel identity
  `\eqref{eq:2p5}`.
* `Papers.arxiv_2507_10788.integral_auxWeightPoly_truncMaximal_le`: combined upper bound
  `\eqref{eq:2p6}` by $\left(\int_0^1 \varphi\right)^p$.

## Source correspondence

* `weights.tex` (`arXiv:2507.10788`): Section 2,
  `\label{eq:2p2}`–`\label{eq:2p6}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_10788

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

public section

/-- Truncation $\min((\mathcal{M}\varphi(x))_+, N)$ of the Hardy–Littlewood maximal function on
$(0, 1)$. -/
@[expose] noncomputable def truncMaximal (φ : ℝ → ℝ) (N x : ℝ) : ℝ :=
  min ((unitMaximalFunction φ x).toReal) N

/-- Definitional unfolding of `truncMaximal`. -/
theorem truncMaximal_def (φ : ℝ → ℝ) (N x : ℝ) :
    truncMaximal φ N x = min ((unitMaximalFunction φ x).toReal) N := rfl

private lemma measurable_unitMaximalFunction_toReal_indicator (φ : ℝ → ℝ) :
    Measurable ((Ioo (0 : ℝ) 1).indicator
      (fun x ↦ (TauCeti.uncenteredMaximalFunction
        (volume.restrict (Ioo (0 : ℝ) 1)) φ x).toReal)) :=
  (TauCeti.measurable_uncenteredMaximalFunction
    (volume.restrict (Ioo (0 : ℝ) 1)) φ).ennreal_toReal.indicator measurableSet_Ioo

/-- Almost-everywhere measurability of `truncMaximal φ N` on $(0, 1)$. -/
theorem aemeasurable_truncMaximal (φ : ℝ → ℝ) (N : ℝ) :
    AEMeasurable (truncMaximal φ N) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hm : AEMeasurable (fun x ↦ (unitMaximalFunction φ x).toReal)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (measurable_unitMaximalFunction_toReal_indicator φ).aemeasurable.congr ?_
    change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), _ = _
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [indicator_of_mem hx]
    exact congrArg ENNReal.toReal
      (intervalMaximalFunction_Ioo_eq_uncenteredMaximalFunction φ hx).symm
  exact hm.min aemeasurable_const

/-- Integrability of `(truncMaximal φ N x) ^ p` on $(0, 1)$ for $N > 0$ and $p > 0$. -/
theorem integrableOn_truncMaximal_rpow {φ : ℝ → ℝ} {N p : ℝ} (hN : 0 < N) (hp : 0 < p) :
    IntegrableOn (fun x ↦ truncMaximal φ N x ^ p) (Ioo (0 : ℝ) 1) := by
  refine Integrable.of_bound ((aemeasurable_truncMaximal φ N).pow_const p).aestronglyMeasurable
    (N ^ p) (Eventually.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ truncMaximal φ N x := le_min ENNReal.toReal_nonneg hN.le
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
  exact Real.rpow_le_rpow h0 (min_le_right _ _) hp.le

private lemma antitone_volume_real_superlevelSet (φ : ℝ → ℝ) :
    Antitone (fun lam : ℝ ↦ volume.real (superlevelSet φ lam)) := by
  intro lam₁ lam₂ hlam
  refine measureReal_mono (fun x hx ↦ ⟨hx.1, (ENNReal.ofReal_le_ofReal hlam).trans_lt hx.2⟩) ?_
  exact ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono (superlevelSet_subset_Ioo φ lam₁))

private lemma antitone_setIntegral_superlevelSet {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1)) :
    Antitone (fun lam : ℝ ↦ ∫ x in superlevelSet φ lam, φ x) := by
  intro lam₁ lam₂ hlam
  refine setIntegral_mono_set (hφ_int.mono_set (superlevelSet_subset_Ioo φ lam₁)) ?_
    (Eventually.of_forall fun x hx ↦ ⟨hx.1, (ENNReal.ofReal_le_ofReal hlam).trans_lt hx.2⟩)
  rw [EventuallyLE, ae_restrict_iff' (measurableSet_superlevelSet φ lam₁)]
  exact Eventually.of_forall fun x hx ↦ hφ_nonneg x (superlevelSet_subset_Ioo φ lam₁ hx)

private lemma lintegral_Ioo_rpow_eq_ofReal {a b r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hr : -1 < r) :
    (∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ r)) =
      ENNReal.ofReal ((b ^ (r + 1) - a ^ (r + 1)) / (r + 1)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ r) (Ioo a b) := by
    have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ r) volume a b :=
      intervalIntegral.intervalIntegrable_rpow' hr
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hi
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ t ^ r := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ Real.rpow_nonneg (ha.trans ht.1.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl hr)]

/-- Truncated layer-cake identity (`\eqref{eq:2p3}`–`\eqref{eq:2p4}`): for
$N > f = \int_0^1 \varphi$ and $p > 1$,
$$\int_0^1 (\min(\mathcal{M}\varphi(x), N))^p\,dx =
  f^p + \int_f^N p \lambda^{p - 1} |E_\lambda|\,d\lambda.$$ -/
theorem integral_truncMaximal_rpow_eq {c : ℝ} (hc : 1 < c) {φ : ℝ → ℝ}
    (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    (hA1 : IsEssInfA1On (Ioo (0 : ℝ) 1) c φ)
    {N p : ℝ} (hN_gt : (∫ x in Ioo (0 : ℝ) 1, φ x) < N) (hp : 1 < p) :
    let f : ℝ := ∫ x in Ioo (0 : ℝ) 1, φ x
    (∫ x in Ioo (0 : ℝ) 1, truncMaximal φ N x ^ p) =
      f ^ p + ∫ lam in Ioo f N, p * lam ^ (p - 1) * volume.real (superlevelSet φ lam) := by
  intro f
  obtain ⟨hf_pos, hae_M⟩ := ae_unitMaximalFunction_bounds hc hφ_pos hφ_int hA1
  have hN_pos : 0 < N := hf_pos.trans hN_gt
  have hp_pos : 0 < p := by linarith
  have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul
    (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (Eventually.of_forall fun x ↦ le_min ENNReal.toReal_nonneg hN_pos.le)
    (aemeasurable_truncMaximal φ N) hp_pos
  have hmeas_lt : ∀ lam ∈ Ioo (0 : ℝ) f,
      (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} = 1 := by
    intro lam hlam
    have hae_mem : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), lam < truncMaximal φ N x := by
      filter_upwards [hae_M] with x ⟨_, _, _, _, hfM⟩
      exact lt_min (hlam.2.trans_le hfM) (hlam.2.trans hN_gt)
    have heq : (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} =
        (volume.restrict (Ioo (0 : ℝ) 1)) univ :=
      measure_congr (eventuallyEqSet_univ.mpr hae_mem)
    rw [heq, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp
  have hmeas_mid : ∀ lam ∈ Ioo f N,
      (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} =
        volume (superlevelSet φ lam) := by
    intro lam hlam
    have hlam_pos : 0 < lam := hf_pos.trans hlam.1
    have hae_iff : {x : ℝ | lam < truncMaximal φ N x} =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        superlevelSet φ lam := by
      filter_upwards [hae_M, ae_restrict_mem measurableSet_Ioo] with x ⟨_, hofReal_M, _, _, _⟩ hxI
      simp only [truncMaximal, lt_min_iff, mem_superlevelSet_iff, hxI, true_and]
      rw [← hofReal_M, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam_pos.le]
      simp [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, hlam.2]
    rw [measure_congr hae_iff, Measure.restrict_apply' measurableSet_Ioo,
      inter_eq_left.mpr (superlevelSet_subset_Ioo φ lam)]
  have hmeas_hi : ∀ lam ∈ Ioi N,
      (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} = 0 := by
    intro lam hlam
    have hemp : {x : ℝ | lam < truncMaximal φ N x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, truncMaximal]
      exact (min_le_right _ _).trans hlam.le
    rw [hemp, measure_empty]
  have hsplit1 : Ioi (0 : ℝ) = Ioc (0 : ℝ) f ∪ Ioi f := (Ioc_union_Ioi_eq_Ioi hf_pos.le).symm
  have hsplit2 : Ioi f = Ioc f N ∪ Ioi N := (Ioc_union_Ioi_eq_Ioi hN_gt.le).symm
  have hlint_hi : (∫⁻ lam in Ioi N,
      (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} *
        ENNReal.ofReal (lam ^ (p - 1))) = 0 := by
    have hae0 : ∀ᵐ lam ∂volume.restrict (Ioi N),
        (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} *
          ENNReal.ofReal (lam ^ (p - 1)) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun lam hlam ↦ ?_
      simp [hmeas_hi lam hlam]
    rw [lintegral_congr_ae hae0, lintegral_zero]
  have hlint_low : ENNReal.ofReal p *
      (∫⁻ lam in Ioo (0 : ℝ) f,
        (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} *
          ENNReal.ofReal (lam ^ (p - 1))) = ENNReal.ofReal (f ^ p) := by
    have hcongr : (∫⁻ lam in Ioo (0 : ℝ) f,
        (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} *
          ENNReal.ofReal (lam ^ (p - 1))) =
        ∫⁻ lam in Ioo (0 : ℝ) f, ENNReal.ofReal (lam ^ (p - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ ?_
      rw [hmeas_lt lam hlam, one_mul]
    rw [hcongr, lintegral_Ioo_rpow_eq_ofReal le_rfl hf_pos.le (by linarith),
      sub_add_cancel, Real.zero_rpow hp_pos.ne', sub_zero,
      ← ENNReal.ofReal_mul hp_pos.le]
    congr 1
    field_simp [hp_pos.ne']
    rfl
  have hlint_mid : ENNReal.ofReal p *
      (∫⁻ lam in Ioo f N,
        (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} *
          ENNReal.ofReal (lam ^ (p - 1))) =
      ENNReal.ofReal (∫ lam in Ioo f N,
        p * lam ^ (p - 1) * volume.real (superlevelSet φ lam)) := by
    have hcongr : (∫⁻ lam in Ioo f N,
        (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} *
          ENNReal.ofReal (lam ^ (p - 1))) =
        ∫⁻ lam in Ioo f N,
          ENNReal.ofReal (lam ^ (p - 1) * volume.real (superlevelSet φ lam)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ ?_
      have hlam_pos : 0 < lam := hf_pos.trans hlam.1
      have hvol_ne : volume (superlevelSet φ lam) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono (superlevelSet_subset_Ioo φ lam))
      rw [hmeas_mid lam hlam, ENNReal.ofReal_mul (Real.rpow_nonneg hlam_pos.le _), mul_comm,
        Measure.real, ENNReal.ofReal_toReal hvol_ne]
    rw [hcongr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hcongr2 : (∫⁻ lam in Ioo f N,
        ENNReal.ofReal p * ENNReal.ofReal (lam ^ (p - 1) * volume.real (superlevelSet φ lam))) =
        ∫⁻ lam in Ioo f N,
          ENNReal.ofReal (p * lam ^ (p - 1) * volume.real (superlevelSet φ lam)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun lam _ ↦ ?_
      rw [← ENNReal.ofReal_mul hp_pos.le, mul_assoc]
    rw [hcongr2]
    have hint_mid : IntegrableOn
        (fun lam ↦ p * lam ^ (p - 1) * volume.real (superlevelSet φ lam)) (Ioo f N) := by
      have hm_meas : Measurable (fun lam : ℝ ↦ volume.real (superlevelSet φ lam)) :=
        (antitone_volume_real_superlevelSet φ).measurable
      have hp_meas : Measurable (fun lam : ℝ ↦ p * lam ^ (p - 1)) :=
        measurable_const.mul (measurable_id.pow_const (p - 1))
      refine Integrable.of_bound (hp_meas.mul hm_meas).aestronglyMeasurable
        (p * N ^ (p - 1) * 1) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun lam hlam ↦ ?_
      have hlam_pos : 0 < lam := hf_pos.trans hlam.1
      have hvol_le : volume.real (superlevelSet φ lam) ≤ 1 := by
        have h1 : volume (superlevelSet φ lam) ≤ volume (Ioo (0 : ℝ) 1) :=
          measure_mono (superlevelSet_subset_Ioo φ lam)
        have h2 := ENNReal.toReal_mono measure_Ioo_lt_top.ne h1
        simpa [Measure.real, Real.volume_Ioo] using h2
      have hnonneg : 0 ≤ p * lam ^ (p - 1) * volume.real (superlevelSet φ lam) :=
        mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hlam_pos.le _)) measureReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hlam_pos.le hlam.2.le (by linarith)) hp_pos.le)
        hvol_le measureReal_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hN_pos.le _))
    have hnonneg_mid : ∀ᵐ lam ∂volume.restrict (Ioo f N),
        0 ≤ p * lam ^ (p - 1) * volume.real (superlevelSet φ lam) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun lam hlam ↦
        mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg (hf_pos.trans hlam.1).le _))
          measureReal_nonneg
    rw [ofReal_integral_eq_lintegral_ofReal hint_mid hnonneg_mid]
  have hnonneg_int : 0 ≤ ∫ lam in Ioo f N,
      p * lam ^ (p - 1) * volume.real (superlevelSet φ lam) :=
    setIntegral_nonneg measurableSet_Ioo fun lam hlam ↦
      mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg (hf_pos.trans hlam.1).le _))
        measureReal_nonneg
  have heq_enn : ENNReal.ofReal (∫ x in Ioo (0 : ℝ) 1, truncMaximal φ N x ^ p) =
      ENNReal.ofReal
        (f ^ p + ∫ lam in Ioo f N, p * lam ^ (p - 1) * volume.real (superlevelSet φ lam)) := by
    calc ENNReal.ofReal (∫ x in Ioo (0 : ℝ) 1, truncMaximal φ N x ^ p)
        = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (truncMaximal φ N x ^ p) := by
            rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_truncMaximal_rpow hN_pos hp_pos)]
            exact Eventually.of_forall fun x ↦
              Real.rpow_nonneg (le_min ENNReal.toReal_nonneg hN_pos.le) _
      _ = ENNReal.ofReal p * ∫⁻ lam in Ioi (0 : ℝ),
            (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} *
              ENNReal.ofReal (lam ^ (p - 1)) := hlc
      _ = ENNReal.ofReal p *
            ((∫⁻ lam in Ioc (0 : ℝ) f,
                (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} *
                  ENNReal.ofReal (lam ^ (p - 1))) +
              ((∫⁻ lam in Ioc f N,
                  (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} *
                    ENNReal.ofReal (lam ^ (p - 1))) +
                (∫⁻ lam in Ioi N,
                  (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} *
                    ENNReal.ofReal (lam ^ (p - 1))))) := by
            rw [hsplit1, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
              hsplit2, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
      _ = ENNReal.ofReal p *
            ((∫⁻ lam in Ioo (0 : ℝ) f,
                (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} *
                  ENNReal.ofReal (lam ^ (p - 1))) +
              (∫⁻ lam in Ioo f N,
                (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | lam < truncMaximal φ N x} *
                  ENNReal.ofReal (lam ^ (p - 1)))) := by
            rw [hlint_hi, add_zero, setLIntegral_congr Ioo_ae_eq_Ioc.symm,
              setLIntegral_congr Ioo_ae_eq_Ioc.symm]
      _ = ENNReal.ofReal (f ^ p) +
            ENNReal.ofReal (∫ lam in Ioo f N,
              p * lam ^ (p - 1) * volume.real (superlevelSet φ lam)) := by
            rw [mul_add, hlint_low, hlint_mid]
      _ = ENNReal.ofReal
            (f ^ p + ∫ lam in Ioo f N, p * lam ^ (p - 1) * volume.real (superlevelSet φ lam)) := by
            rw [ENNReal.ofReal_add (Real.rpow_nonneg hf_pos.le _) hnonneg_int]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
      Real.rpow_nonneg (le_min ENNReal.toReal_nonneg hN_pos.le) _)
    (add_nonneg (Real.rpow_nonneg hf_pos.le _) hnonneg_int)).mp heq_enn

/-- Truncated Fubini identity (`\eqref{eq:2p5}`): for $N > f = \int_0^1 \varphi$ and $p > 1$,
$$\int_f^N p \lambda^{p - 2} \left(\int_{E_\lambda} \varphi(x)\,dx\right) d\lambda =
  \int_0^1 \varphi(x) \frac{p}{p - 1}
    \left((\min(\mathcal{M}\varphi(x), N))^{p - 1} - f^{p - 1}\right) dx.$$ -/
theorem fubini_truncMaximal_levelSet {c : ℝ} (hc : 1 < c) {φ : ℝ → ℝ}
    (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    (hA1 : IsEssInfA1On (Ioo (0 : ℝ) 1) c φ)
    {N p : ℝ} (hN_gt : (∫ x in Ioo (0 : ℝ) 1, φ x) < N) (hp : 1 < p) :
    let f : ℝ := ∫ x in Ioo (0 : ℝ) 1, φ x
    (∫ lam in Ioo f N, p * lam ^ (p - 2) * ∫ x in superlevelSet φ lam, φ x) =
      ∫ x in Ioo (0 : ℝ) 1,
        φ x * (p / (p - 1)) * (truncMaximal φ N x ^ (p - 1) - f ^ (p - 1)) := by
  intro f
  obtain ⟨hf_pos, hae_M⟩ := ae_unitMaximalFunction_bounds hc hφ_pos hφ_int hA1
  have hN_pos : 0 < N := hf_pos.trans hN_gt
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x := fun x hx ↦ (hφ_pos x hx).le
  let M_ind : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator
    (TauCeti.uncenteredMaximalFunction (volume.restrict (Ioo (0 : ℝ) 1)) φ)
  have hM_ind_meas : Measurable M_ind :=
    (TauCeti.measurable_uncenteredMaximalFunction
      (volume.restrict (Ioo (0 : ℝ) 1)) φ).indicator measurableSet_Ioo
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | ENNReal.ofReal q.1 < M_ind q.2}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet.preimage
      ((ENNReal.measurable_ofReal.comp measurable_fst).prodMk (hM_ind_meas.comp measurable_snd))
  let F : ℝ → ℝ → ℝ≥0∞ := fun lam x ↦ S.indicator (fun q : ℝ × ℝ ↦
    ENNReal.ofReal (p * q.1 ^ (p - 2)) * ENNReal.ofReal (φ q.2)) (lam, x)
  have hF_aemeas : AEMeasurable (Function.uncurry F)
      ((volume.restrict (Ioo f N)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hfun : Function.uncurry F = S.indicator (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (p * q.1 ^ (p - 2)) * ENNReal.ofReal (φ q.2)) := by
      ext ⟨lam, x⟩; rfl
    rw [hfun]
    refine AEMeasurable.indicator ?_ hS_meas
    have hm1 : AEMeasurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (p * q.1 ^ (p - 2)))
        ((volume.restrict (Ioo f N)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_fst.pow_const (p - 2)))).aemeasurable
    have hm2 : AEMeasurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (φ q.2))
        ((volume.restrict (Ioo f N)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (hφ_int.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    exact hm1.mul hm2
  have htonelli := lintegral_lintegral_swap hF_aemeas
  have hlhs_eq : (∫⁻ lam in Ioo f N, ∫⁻ x in Ioo (0 : ℝ) 1, F lam x) =
      ENNReal.ofReal (∫ lam in Ioo f N, p * lam ^ (p - 2) * ∫ x in superlevelSet φ lam, φ x) := by
    have hinner : ∀ lam ∈ Ioo f N,
        (∫⁻ x in Ioo (0 : ℝ) 1, F lam x) =
          ENNReal.ofReal (p * lam ^ (p - 2) * ∫ x in superlevelSet φ lam, φ x) := by
      intro lam hlam
      have hlam_pos : 0 < lam := hf_pos.trans hlam.1
      have hcongr : (∫⁻ x in Ioo (0 : ℝ) 1, F lam x) =
          ∫⁻ x in superlevelSet φ lam,
            ENNReal.ofReal (p * lam ^ (p - 2)) * ENNReal.ofReal (φ x) := by
        rw [← lintegral_indicator measurableSet_Ioo,
          ← lintegral_indicator (measurableSet_superlevelSet φ lam)]
        refine lintegral_congr fun x ↦ ?_
        by_cases hxI : x ∈ Ioo (0 : ℝ) 1
        · have hM_eq : M_ind x = unitMaximalFunction φ x := by
            dsimp only [M_ind]
            rw [indicator_of_mem hxI]
            exact (intervalMaximalFunction_Ioo_eq_uncenteredMaximalFunction φ hxI).symm
          by_cases hxS : x ∈ superlevelSet φ lam
          · have hqS : (lam, x) ∈ S := by
              change ENNReal.ofReal lam < M_ind x
              rw [hM_eq]
              exact hxS.2
            simp [F, indicator_of_mem hxI, indicator_of_mem hqS, indicator_of_mem hxS]
          · have hqS : (lam, x) ∉ S := by
              change ¬ ENNReal.ofReal lam < M_ind x
              rw [hM_eq]
              exact fun h ↦ hxS (mem_superlevelSet_iff.mpr ⟨hxI, h⟩)
            simp [F, indicator_of_mem hxI, indicator_of_notMem hqS, indicator_of_notMem hxS]
        · have hxS : x ∉ superlevelSet φ lam := fun h ↦ hxI (superlevelSet_subset_Ioo φ lam h)
          simp [indicator_of_notMem hxI, indicator_of_notMem hxS]
      rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hsub_int : IntegrableOn φ (superlevelSet φ lam) :=
        hφ_int.mono_set (superlevelSet_subset_Ioo φ lam)
      have hsub_nn : ∀ᵐ x ∂volume.restrict (superlevelSet φ lam), 0 ≤ φ x := by
        rw [ae_restrict_iff' (measurableSet_superlevelSet φ lam)]
        exact Eventually.of_forall fun x hx ↦ hφ_nonneg x (superlevelSet_subset_Ioo φ lam hx)
      rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn,
        ← ENNReal.ofReal_mul (mul_nonneg hp_pos.le (Real.rpow_nonneg hlam_pos.le _))]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
    have hint_lhs : IntegrableOn
        (fun lam ↦ p * lam ^ (p - 2) * ∫ x in superlevelSet φ lam, φ x) (Ioo f N) := by
      have hm_meas : Measurable (fun lam : ℝ ↦ ∫ x in superlevelSet φ lam, φ x) :=
        (antitone_setIntegral_superlevelSet hφ_nonneg hφ_int).measurable
      have hp_meas : Measurable (fun lam : ℝ ↦ p * lam ^ (p - 2)) :=
        measurable_const.mul (measurable_id.pow_const (p - 2))
      refine Integrable.of_bound (hp_meas.mul hm_meas).aestronglyMeasurable
        (p * max (f ^ (p - 2)) (N ^ (p - 2)) * f) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun lam hlam ↦ ?_
      have hlam_pos : 0 < lam := hf_pos.trans hlam.1
      have hint_le_f : (∫ x in superlevelSet φ lam, φ x) ≤ f :=
        setIntegral_mono_set hφ_int
          (by rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
              exact Eventually.of_forall hφ_nonneg)
          (Eventually.of_forall (superlevelSet_subset_Ioo φ lam))
      have hint_nn : 0 ≤ ∫ x in superlevelSet φ lam, φ x :=
        setIntegral_nonneg (measurableSet_superlevelSet φ lam) fun x hx ↦
          hφ_nonneg x (superlevelSet_subset_Ioo φ lam hx)
      have hpow_le : lam ^ (p - 2) ≤ max (f ^ (p - 2)) (N ^ (p - 2)) := by
        by_cases hp2 : 0 ≤ p - 2
        · exact (Real.rpow_le_rpow hlam_pos.le hlam.2.le hp2).trans (le_max_right _ _)
        · push Not at hp2
          exact (Real.rpow_le_rpow_of_nonpos hf_pos hlam.1.le hp2.le).trans (le_max_left _ _)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hlam_pos.le _)) hint_nn)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hp_pos.le) hint_le_f hint_nn
        (mul_nonneg hp_pos.le (le_trans (Real.rpow_nonneg hf_pos.le _) (le_max_left _ _)))
    have hnn_lhs : ∀ᵐ lam ∂volume.restrict (Ioo f N),
        0 ≤ p * lam ^ (p - 2) * ∫ x in superlevelSet φ lam, φ x := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun lam hlam ↦
        mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg (hf_pos.trans hlam.1).le _))
          (setIntegral_nonneg (measurableSet_superlevelSet φ lam) fun x hx ↦
            hφ_nonneg x (superlevelSet_subset_Ioo φ lam hx))
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs hnn_lhs]
  have hrhs_eq : (∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ lam in Ioo f N, F lam x) =
      ENNReal.ofReal (∫ x in Ioo (0 : ℝ) 1,
        φ x * (p / (p - 1)) * (truncMaximal φ N x ^ (p - 1) - f ^ (p - 1))) := by
    have hae_inner : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        (∫⁻ lam in Ioo f N, F lam x) =
          ENNReal.ofReal (φ x * (p / (p - 1)) *
            (truncMaximal φ N x ^ (p - 1) - f ^ (p - 1))) := by
      filter_upwards [hae_M, ae_restrict_mem measurableSet_Ioo] with x
        ⟨_, hofReal_M, _, _, hfM⟩ hxI
      have hM_eq : M_ind x = unitMaximalFunction φ x := by
        dsimp only [M_ind]
        rw [indicator_of_mem hxI]
        exact (intervalMaximalFunction_Ioo_eq_uncenteredMaximalFunction φ hxI).symm
      have hcongr : (∫⁻ lam in Ioo f N, F lam x) =
          ENNReal.ofReal (φ x) * ∫⁻ lam in Ioo f (truncMaximal φ N x),
            ENNReal.ofReal (p * lam ^ (p - 2)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun lam ↦ ?_
        by_cases hlam : lam ∈ Ioo f N
        · by_cases hlam_lt : lam < truncMaximal φ N x
          · have hqS : (lam, x) ∈ S := by
              change ENNReal.ofReal lam < M_ind x
              rw [hM_eq, ← hofReal_M]
              exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hf_pos.trans hlam.1).le).mpr
                (lt_min_iff.mp hlam_lt).1
            have hmem : lam ∈ Ioo f (truncMaximal φ N x) := ⟨hlam.1, hlam_lt⟩
            dsimp only [F]
            rw [indicator_of_mem hlam, indicator_of_mem hmem, indicator_of_mem hqS, mul_comm]
          · have hqS : (lam, x) ∉ S := by
              change ¬ ENNReal.ofReal lam < M_ind x
              rw [hM_eq, ← hofReal_M,
                ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hf_pos.trans hlam.1).le]
              exact fun h ↦ hlam_lt (lt_min h hlam.2)
            have hnot_mem : lam ∉ Ioo f (truncMaximal φ N x) := fun h ↦ hlam_lt h.2
            dsimp only [F]
            rw [indicator_of_mem hlam, indicator_of_notMem hnot_mem, indicator_of_notMem hqS]
        · have hnot : lam ∉ Ioo f (truncMaximal φ N x) := fun h ↦
            hlam ⟨h.1, h.2.trans_le (min_le_right _ _)⟩
          rw [indicator_of_notMem hlam, indicator_of_notMem hnot]
      have hf_le_t : f ≤ truncMaximal φ N x := le_min hfM hN_gt.le
      have hcongr_p : (∫⁻ lam in Ioo f (truncMaximal φ N x),
          ENNReal.ofReal (p * lam ^ (p - 2))) =
          ENNReal.ofReal p * ∫⁻ lam in Ioo f (truncMaximal φ N x),
            ENNReal.ofReal (lam ^ (p - 2)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun lam _ ↦ ?_
        rw [ENNReal.ofReal_mul hp_pos.le]
      rw [hcongr, hcongr_p, lintegral_Ioo_rpow_eq_ofReal hf_pos.le hf_le_t (by linarith),
        ← ENNReal.ofReal_mul hp_pos.le, ← ENNReal.ofReal_mul (hφ_nonneg x hxI)]
      congr 1
      have hexp : (p - 2) + 1 = p - 1 := by ring
      rw [hexp]
      field_simp [hp1_pos.ne']
      ring
    rw [lintegral_congr_ae hae_inner]
    have hint_rhs : IntegrableOn
        (fun x ↦ φ x * (p / (p - 1)) * (truncMaximal φ N x ^ (p - 1) - f ^ (p - 1)))
        (Ioo (0 : ℝ) 1) := by
      have hmeas_g : AEStronglyMeasurable
          (fun x ↦ (p / (p - 1)) * (truncMaximal φ N x ^ (p - 1) - f ^ (p - 1)))
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (aemeasurable_const.mul (((aemeasurable_truncMaximal φ N).pow_const (p - 1)).sub
          aemeasurable_const)).aestronglyMeasurable
      have hbdd_g : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
          ‖(p / (p - 1)) * (truncMaximal φ N x ^ (p - 1) - f ^ (p - 1))‖ ≤
            (p / (p - 1)) * (N ^ (p - 1) + f ^ (p - 1)) := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun x _ ↦ ?_
        have h0 : 0 ≤ truncMaximal φ N x := le_min ENNReal.toReal_nonneg hN_pos.le
        have h1 : 0 ≤ truncMaximal φ N x ^ (p - 1) := Real.rpow_nonneg h0 _
        have h2 : truncMaximal φ N x ^ (p - 1) ≤ N ^ (p - 1) :=
          Real.rpow_le_rpow h0 (min_le_right _ _) hp1_pos.le
        have h3 : 0 ≤ f ^ (p - 1) := Real.rpow_nonneg hf_pos.le _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hp_pos hp1_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hp_pos.le hp1_pos.le)
        rw [abs_le]
        constructor <;> linarith
      have hprod : IntegrableOn
          (fun x ↦ (p / (p - 1)) * (truncMaximal φ N x ^ (p - 1) - f ^ (p - 1)) * φ x)
          (Ioo (0 : ℝ) 1) := hφ_int.bdd_mul hmeas_g hbdd_g
      refine hprod.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
      ring
    have hnn_rhs : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        0 ≤ φ x * (p / (p - 1)) * (truncMaximal φ N x ^ (p - 1) - f ^ (p - 1)) := by
      filter_upwards [hae_M, ae_restrict_mem measurableSet_Ioo] with x ⟨_, _, _, _, hfM⟩ hxI
      have hf_le_t : f ≤ truncMaximal φ N x := le_min hfM hN_gt.le
      have hdiff : 0 ≤ truncMaximal φ N x ^ (p - 1) - f ^ (p - 1) :=
        sub_nonneg.mpr (Real.rpow_le_rpow hf_pos.le hf_le_t hp1_pos.le)
      exact mul_nonneg (mul_nonneg (hφ_nonneg x hxI) (div_nonneg hp_pos.le hp1_pos.le)) hdiff
    rw [ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_rhs]
  rw [hlhs_eq, hrhs_eq] at htonelli
  have hlhs_nn : 0 ≤ ∫ lam in Ioo f N, p * lam ^ (p - 2) * ∫ x in superlevelSet φ lam, φ x :=
    setIntegral_nonneg measurableSet_Ioo fun lam hlam ↦
      mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg (hf_pos.trans hlam.1).le _))
        (setIntegral_nonneg (measurableSet_superlevelSet φ lam) fun x hx ↦
          hφ_nonneg x (superlevelSet_subset_Ioo φ lam hx))
  have hrhs_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1,
      φ x * (p / (p - 1)) * (truncMaximal φ N x ^ (p - 1) - f ^ (p - 1)) := by
    refine setIntegral_nonneg_ae measurableSet_Ioo ?_
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_M
    filter_upwards [hae_M] with x hx hxI
    obtain ⟨_, _, _, _, hfM⟩ := hx hxI
    have hf_le_t : f ≤ truncMaximal φ N x := le_min hfM hN_gt.le
    exact mul_nonneg (mul_nonneg (hφ_nonneg x hxI) (div_nonneg hp_pos.le hp1_pos.le))
      (sub_nonneg.mpr (Real.rpow_le_rpow hf_pos.le hf_le_t hp1_pos.le))
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp htonelli

/-- Truncated auxiliary polynomial integral bound (`\eqref{eq:2p6}`): for $N > f = \int_0^1 \varphi$
and $p > 1$,
$$\int_0^1 \big(p \varphi(x) (\min(\mathcal{M}\varphi(x), N))^{p - 1} -
  (p - 1)(\min(\mathcal{M}\varphi(x), N))^p\big)\,dx \le f^p.$$ -/
theorem integral_auxWeightPoly_truncMaximal_le {c : ℝ} (hc : 1 < c) {φ : ℝ → ℝ}
    (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    (hA1 : IsEssInfA1On (Ioo (0 : ℝ) 1) c φ)
    {N p : ℝ} (hN_gt : (∫ x in Ioo (0 : ℝ) 1, φ x) < N) (hp : 1 < p) :
    let f : ℝ := ∫ x in Ioo (0 : ℝ) 1, φ x
    (∫ x in Ioo (0 : ℝ) 1, auxWeightPoly (φ x) p (truncMaximal φ N x)) ≤ f ^ p := by
  intro f
  obtain ⟨hf_pos, _⟩ := ae_unitMaximalFunction_bounds hc hφ_pos hφ_int hA1
  have hN_pos : 0 < N := hf_pos.trans hN_gt
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x := fun x hx ↦ (hφ_pos x hx).le
  have hlevel_int : (∫ lam in Ioo f N, p * lam ^ (p - 2) * ∫ x in superlevelSet φ lam, φ x) ≤
      ∫ lam in Ioo f N, p * lam ^ (p - 1) * volume.real (superlevelSet φ lam) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun lam hlam ↦ ?_
    · have hm_meas : Measurable (fun lam : ℝ ↦ ∫ x in superlevelSet φ lam, φ x) :=
        (antitone_setIntegral_superlevelSet hφ_nonneg hφ_int).measurable
      have hp_meas : Measurable (fun lam : ℝ ↦ p * lam ^ (p - 2)) :=
        measurable_const.mul (measurable_id.pow_const (p - 2))
      refine Integrable.of_bound (hp_meas.mul hm_meas).aestronglyMeasurable
        (p * max (f ^ (p - 2)) (N ^ (p - 2)) * f) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun lam hlam ↦ ?_
      have hlam_pos : 0 < lam := hf_pos.trans hlam.1
      have hint_le_f : (∫ x in superlevelSet φ lam, φ x) ≤ f :=
        setIntegral_mono_set hφ_int
          (by rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
              exact Eventually.of_forall hφ_nonneg)
          (Eventually.of_forall (superlevelSet_subset_Ioo φ lam))
      have hint_nn : 0 ≤ ∫ x in superlevelSet φ lam, φ x :=
        setIntegral_nonneg (measurableSet_superlevelSet φ lam) fun x hx ↦
          hφ_nonneg x (superlevelSet_subset_Ioo φ lam hx)
      have hpow_le : lam ^ (p - 2) ≤ max (f ^ (p - 2)) (N ^ (p - 2)) := by
        by_cases hp2 : 0 ≤ p - 2
        · exact (Real.rpow_le_rpow hlam_pos.le hlam.2.le hp2).trans (le_max_right _ _)
        · push Not at hp2
          exact (Real.rpow_le_rpow_of_nonpos hf_pos hlam.1.le hp2.le).trans (le_max_left _ _)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hlam_pos.le _)) hint_nn)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hp_pos.le) hint_le_f hint_nn
        (mul_nonneg hp_pos.le (le_trans (Real.rpow_nonneg hf_pos.le _) (le_max_left _ _)))
    · have hm_meas : Measurable (fun lam : ℝ ↦ volume.real (superlevelSet φ lam)) :=
        (antitone_volume_real_superlevelSet φ).measurable
      have hp_meas : Measurable (fun lam : ℝ ↦ p * lam ^ (p - 1)) :=
        measurable_const.mul (measurable_id.pow_const (p - 1))
      refine Integrable.of_bound (hp_meas.mul hm_meas).aestronglyMeasurable
        (p * N ^ (p - 1) * 1) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun lam hlam ↦ ?_
      have hlam_pos : 0 < lam := hf_pos.trans hlam.1
      have hvol_le : volume.real (superlevelSet φ lam) ≤ 1 := by
        have h1 : volume (superlevelSet φ lam) ≤ volume (Ioo (0 : ℝ) 1) :=
          measure_mono (superlevelSet_subset_Ioo φ lam)
        have h2 := ENNReal.toReal_mono measure_Ioo_lt_top.ne h1
        simpa [Measure.real, Real.volume_Ioo] using h2
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hlam_pos.le _))
          measureReal_nonneg)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hlam_pos.le hlam.2.le hp1_pos.le) hp_pos.le)
        hvol_le measureReal_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hN_pos.le _))
    · have hlam_pos : 0 < lam := hf_pos.trans hlam.1
      have h2p1 := setIntegral_superlevelSet_le hφ_nonneg hφ_int hlam_pos hlam.1.le
      have hpow : lam ^ (p - 2) * lam = lam ^ (p - 1) := by
        have h := Real.rpow_add hlam_pos (p - 2) 1
        rw [Real.rpow_one] at h
        have hexp : (p - 2) + 1 = p - 1 := by ring
        rw [hexp] at h
        exact h.symm
      calc p * lam ^ (p - 2) * ∫ x in superlevelSet φ lam, φ x
          ≤ p * lam ^ (p - 2) * (lam * volume.real (superlevelSet φ lam)) :=
            mul_le_mul_of_nonneg_left h2p1 (mul_nonneg hp_pos.le (Real.rpow_nonneg hlam_pos.le _))
        _ = p * (lam ^ (p - 2) * lam) * volume.real (superlevelSet φ lam) := by ring
        _ = p * lam ^ (p - 1) * volume.real (superlevelSet φ lam) := by rw [hpow]
  have hlc := integral_truncMaximal_rpow_eq hc hφ_pos hφ_int hA1 hN_gt hp
  have hfb := fubini_truncMaximal_levelSet hc hφ_pos hφ_int hA1 hN_gt hp
  have hint_prod : IntegrableOn (fun x ↦ φ x * truncMaximal φ N x ^ (p - 1)) (Ioo (0 : ℝ) 1) := by
    have hbdd : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        ‖truncMaximal φ N x ^ (p - 1)‖ ≤ N ^ (p - 1) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun x _ ↦ ?_
      have h0 : 0 ≤ truncMaximal φ N x := le_min ENNReal.toReal_nonneg hN_pos.le
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
      exact Real.rpow_le_rpow h0 (min_le_right _ _) hp1_pos.le
    have hprod : IntegrableOn (fun x ↦ truncMaximal φ N x ^ (p - 1) * φ x) (Ioo (0 : ℝ) 1) :=
      hφ_int.bdd_mul ((aemeasurable_truncMaximal φ N).pow_const (p - 1)).aestronglyMeasurable hbdd
    refine hprod.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    ring
  have hdecomp : (∫ x in Ioo (0 : ℝ) 1,
      φ x * (p / (p - 1)) * (truncMaximal φ N x ^ (p - 1) - f ^ (p - 1))) =
      (p / (p - 1)) * (∫ x in Ioo (0 : ℝ) 1, φ x * truncMaximal φ N x ^ (p - 1)) -
        (p / (p - 1)) * f ^ p := by
    have h1 : (∫ x in Ioo (0 : ℝ) 1,
        ((p / (p - 1)) * (φ x * truncMaximal φ N x ^ (p - 1)) -
          ((p / (p - 1)) * f ^ (p - 1)) * φ x)) =
        (∫ x in Ioo (0 : ℝ) 1, (p / (p - 1)) * (φ x * truncMaximal φ N x ^ (p - 1))) -
          (∫ x in Ioo (0 : ℝ) 1, ((p / (p - 1)) * f ^ (p - 1)) * φ x) :=
      integral_sub (hint_prod.const_mul _) (hφ_int.const_mul _)
    have hcongr : (∫ x in Ioo (0 : ℝ) 1,
        φ x * (p / (p - 1)) * (truncMaximal φ N x ^ (p - 1) - f ^ (p - 1))) =
        ∫ x in Ioo (0 : ℝ) 1,
          ((p / (p - 1)) * (φ x * truncMaximal φ N x ^ (p - 1)) -
            ((p / (p - 1)) * f ^ (p - 1)) * φ x) :=
      setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
    rw [hcongr, h1, integral_const_mul, integral_const_mul]
    have hfp : ((p / (p - 1)) * f ^ (p - 1)) * f = (p / (p - 1)) * f ^ p := by
      have hf_pow : f ^ (p - 1) * f = f ^ p := by
        have h := Real.rpow_add hf_pos (p - 1) 1
        rw [sub_add_cancel, Real.rpow_one] at h
        exact h.symm
      calc ((p / (p - 1)) * f ^ (p - 1)) * f
          = (p / (p - 1)) * (f ^ (p - 1) * f) := by ring
        _ = (p / (p - 1)) * f ^ p := by rw [hf_pow]
    change (p / (p - 1)) * (∫ x in Ioo (0 : ℝ) 1, φ x * truncMaximal φ N x ^ (p - 1)) -
      ((p / (p - 1)) * f ^ (p - 1)) * f = _
    rw [hfp]
  have hpoly_eq : (∫ x in Ioo (0 : ℝ) 1, auxWeightPoly (φ x) p (truncMaximal φ N x)) =
      p * (∫ x in Ioo (0 : ℝ) 1, φ x * truncMaximal φ N x ^ (p - 1)) -
        (p - 1) * (∫ x in Ioo (0 : ℝ) 1, truncMaximal φ N x ^ p) := by
    have h1 : (∫ x in Ioo (0 : ℝ) 1,
        (p * (φ x * truncMaximal φ N x ^ (p - 1)) - (p - 1) * (truncMaximal φ N x ^ p))) =
        (∫ x in Ioo (0 : ℝ) 1, p * (φ x * truncMaximal φ N x ^ (p - 1))) -
          (∫ x in Ioo (0 : ℝ) 1, (p - 1) * (truncMaximal φ N x ^ p)) :=
      integral_sub (hint_prod.const_mul p)
        ((integrableOn_truncMaximal_rpow hN_pos hp_pos).const_mul (p - 1))
    have hcongr : (∫ x in Ioo (0 : ℝ) 1, auxWeightPoly (φ x) p (truncMaximal φ N x)) =
        ∫ x in Ioo (0 : ℝ) 1,
          (p * (φ x * truncMaximal φ N x ^ (p - 1)) - (p - 1) * (truncMaximal φ N x ^ p)) :=
      setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [auxWeightPoly_def]; ring
    rw [hcongr, h1, integral_const_mul, integral_const_mul]
  have hineq1 : (p / (p - 1)) * (∫ x in Ioo (0 : ℝ) 1, φ x * truncMaximal φ N x ^ (p - 1)) -
      (p / (p - 1)) * f ^ p ≤
      (∫ x in Ioo (0 : ℝ) 1, truncMaximal φ N x ^ p) - f ^ p := by
    linarith [hlevel_int, hfb, hdecomp, hlc]
  have hineq2 : p * (∫ x in Ioo (0 : ℝ) 1, φ x * truncMaximal φ N x ^ (p - 1)) -
      p * f ^ p ≤
      (p - 1) * (∫ x in Ioo (0 : ℝ) 1, truncMaximal φ N x ^ p) - (p - 1) * f ^ p := by
    have hmul := mul_le_mul_of_nonneg_left hineq1 hp1_pos.le
    have h1 : (p - 1) * ((p / (p - 1)) *
        (∫ x in Ioo (0 : ℝ) 1, φ x * truncMaximal φ N x ^ (p - 1)) - (p / (p - 1)) * f ^ p) =
        p * (∫ x in Ioo (0 : ℝ) 1, φ x * truncMaximal φ N x ^ (p - 1)) - p * f ^ p := by
      field_simp [hp1_pos.ne']
    linarith
  rw [hpoly_eq]
  linarith

end

end Papers.arxiv_2507_10788
