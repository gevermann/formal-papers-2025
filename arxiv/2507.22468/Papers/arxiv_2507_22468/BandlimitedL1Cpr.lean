module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import Papers.arxiv_2507_22468.BandlimitedL1Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Cardinality

/-!
# Conjugate Phase Retrieval for `L¹([-B, B])` Fourier-Inverse Spectra

This module develops McDonald's conjugate phase retrieval uniqueness lemma on `ℝ` and on the
four-times-Nyquist lattice `x₀ + (4B)⁻¹ ℤ` for entire functions represented by `L¹([-B, B])`
spectra (`fourierInvIcc B u`) without assuming `L²` integrability of the spectral density. This
supports Section 5 of Cheng, Wu, and Xian (`arXiv:2507.22468v1`).

## Main declarations

* `Papers.arxiv_2507_22468.fourierInvIcc_conjugatePhaseEquiv_of_real_line`: McDonald's lemma
  for `L¹([-B, B])` spectra from continuous real-line magnitudes.
* `Papers.arxiv_2507_22468.fourierInvIcc_conjugatePhaseEquiv_of_shifted_fourB_samples`:
  four-times-Nyquist conjugate phase retrieval for `L¹([-B, B])` spectra.

## Source correspondence

* Section 5: `L¹([-B, B])` spectral analogue of Lemma 3.1
  and Theorem 3.2 used to prove Theorem 5.1 in
  `arXiv:2507.22468v1`.

## Formalization Notes

See `README.md#formalization-notes` (Section 3) regarding why `L¹([-B, B])` Fourier inversion is
used in place of `PW¹_B ⊂ PW²_B`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform Topology

namespace Papers.arxiv_2507_22468

private lemma differentiable_schwarzReflect_stft {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (fun z : ℂ ↦ star (F (star z))) := by
  intro z₀
  have hderiv := (hF (star z₀)).hasDerivAt
  refine HasDerivAt.differentiableAt (f' := star (deriv F (star z₀))) ?_
  rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv ⊢
  have hcont_conj : Continuous (star : ℂ → ℂ) := Complex.conjCLE.continuous
  have ht_conj : Filter.Tendsto (star : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Filter.Tendsto (star : ℂ → ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        simpa [star_zero] using hcont_conj.continuousAt (x := (0 : ℂ)) |>.tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have hcomp := hcont_conj.continuousAt.tendsto.comp (hderiv.comp ht_conj)
  refine hcomp.congr fun t ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, star_mul', star_inv₀, star_sub, star_add,
    star_star, mul_comm]

private lemma entire_eq_zero_of_real_eq_zero_stft {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hreal : ∀ x : ℝ, F (x : ℂ) = 0) : ∀ z : ℂ, F z = 0 := by
  have han : AnalyticOnNhd ℂ F Set.univ := (Complex.analyticOnNhd_univ_iff_differentiable).mpr hF
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = 0 := by
    rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
    intro U h0U hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
    refine ⟨((ε / 2 : ℝ) : ℂ), hball ?_, hreal (ε / 2), ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      linarith
  intro z
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0)
    hfreq (Set.mem_univ z)

private lemma countable_real_zeros_of_entire_ne_zero_stft {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hFne : ∃ z : ℂ, F z ≠ 0) : Set.Countable {x : ℝ | F (x : ℂ) = 0} := by
  have han : AnalyticOnNhd ℂ F Set.univ := (Complex.analyticOnNhd_univ_iff_differentiable).mpr hF
  have hcod : ∀ᶠ z in Filter.codiscreteWithin (Set.univ : Set ℂ), F z ≠ 0 := by
    rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h0 | hne
    · exfalso; obtain ⟨z, hz⟩ := hFne; exact hz (h0 (Set.mem_univ z))
    · exact hne
  have hdisc_C : IsDiscrete {z : ℂ | F z = 0} := by
    rw [isDiscrete_iff_nhdsNE]
    intro z _
    have hm := mem_codiscreteWithin.mp hcod z (Set.mem_univ z)
    have hsub : {w : ℂ | F w = 0} ⊆ Set.univ \ {w : ℂ | F w ≠ 0} :=
      fun w hw ↦ ⟨trivial, by simpa using hw⟩
    exact disjoint_iff.mp (hm.mono_right (Filter.principal_mono.mpr hsub))
  have hdisc_R : IsDiscrete {x : ℝ | F (x : ℂ) = 0} := by
    have hpre : {x : ℝ | F (x : ℂ) = 0} = ((↑) : ℝ → ℂ) ⁻¹' {z : ℂ | F z = 0} := rfl
    rw [hpre]
    exact hdisc_C.preimage Complex.continuous_ofReal.continuousOn Complex.ofReal_injective
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc_R

private lemma complex_mul_star_self_stft (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma complex_mul_star_add_star_mul_stft (a b : ℂ) :
    a * star b + star a * b = (((‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 : ℝ) : ℂ)) := by
  rw [Complex.ofReal_sub, Complex.ofReal_add, ← complex_mul_star_self_stft a,
    ← complex_mul_star_self_stft b, ← complex_mul_star_self_stft (a - b), star_sub]
  ring

private lemma mul_star_eq_or_eq_conj_of_norm_eq_stft {a b c d : ℂ}
    (ha : ‖a‖ = ‖c‖) (hb : ‖b‖ = ‖d‖) (hab : ‖a - b‖ = ‖c - d‖) :
    a * star b = c * star d ∨ a * star b = star c * d := by
  have hsum : a * star b + star a * b = c * star d + star c * d := by
    rw [complex_mul_star_add_star_mul_stft, complex_mul_star_add_star_mul_stft, ha, hb, hab]
  have hprod : (a * star b) * (star a * b) = (c * star d) * (star c * d) := by
    calc (a * star b) * (star a * b) = (a * star a) * (b * star b) := by ring
      _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * ((‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [complex_mul_star_self_stft a, complex_mul_star_self_stft b]
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖d‖ ^ 2 : ℝ) : ℂ) := by rw [ha, hb]
      _ = (c * star c) * (d * star d) := by
          rw [complex_mul_star_self_stft c, complex_mul_star_self_stft d]
      _ = (c * star d) * (star c * d) := by ring
  have hfac : (a * star b - c * star d) * (a * star b - star c * d) = 0 := by
    linear_combination (a * star b) * hsum - hprod
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (sub_eq_zero.mp h2)

private lemma exists_exp_I_mul_of_norm_eq_one_stft {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ α : ℝ, Complex.exp (Complex.I * (α : ℂ)) = u := by
  obtain ⟨α, hα⟩ := (Complex.norm_eq_one_iff u).mp hu
  exact ⟨α, by simpa [mul_comm] using hα⟩

private lemma fourierInvIcc_eq_fourierInv_indicator_cpr {B : ℝ} (u : ℝ → ℂ) (x : ℝ) :
    fourierInvIcc B u (x : ℂ) = 𝓕⁻ ((Icc (-B) B).indicator u) x := by
  rw [fourierInvIcc_apply, Real.fourierInv_eq', ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ Icc (-B) B
  · simp only [Set.indicator_of_mem hξ, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  · simp [Set.indicator_of_notMem hξ]

private lemma fourierInvIcc_phaseEquiv_of_mul_star_eq {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hcB : c ≤ 1 / (2 * B)) {u v : ℝ → ℂ} (hu : IntegrableOn u (Icc (-B) B) volume)
    (hv : IntegrableOn v (Icc (-B) B) volume)
    (hnorm : ∀ x : ℝ, ‖fourierInvIcc B u (x : ℂ)‖ = ‖fourierInvIcc B v (x : ℂ)‖)
    (hcross : ∀ x : ℝ,
      fourierInvIcc B u ((x + c : ℝ) : ℂ) * star (fourierInvIcc B u (x : ℂ)) =
        fourierInvIcc B v ((x + c : ℝ) : ℂ) * star (fourierInvIcc B v (x : ℂ))) :
    ∃ α : ℝ, u =ᵐ[volume.restrict (Icc (-B) B)]
      fun ξ ↦ Complex.exp (Complex.I * (α : ℂ)) * v ξ := by
  let F : ℂ → ℂ := fourierInvIcc B u
  let G : ℂ → ℂ := fourierInvIcc B v
  have hF_diff : Differentiable ℂ F := differentiable_fourierInvIcc hu
  have hG_diff : Differentiable ℂ G := differentiable_fourierInvIcc hv
  have hF_cont : Continuous fun x : ℝ ↦ F (x : ℂ) :=
    hF_diff.continuous.comp Complex.continuous_ofReal
  have hG_cont : Continuous fun x : ℝ ↦ G (x : ℂ) :=
    hG_diff.continuous.comp Complex.continuous_ofReal
  by_cases hF0 : ∀ x : ℝ, F (x : ℂ) = 0
  · refine ⟨0, ?_⟩
    have hG0 : ∀ x : ℝ, G (x : ℂ) = 0 := fun x ↦
      norm_eq_zero.mp (by
        change ‖G (x : ℂ)‖ = 0; rw [← hnorm x]
        change ‖F (x : ℂ)‖ = 0; rw [hF0 x, norm_zero])
    have hu0 : u =ᵐ[volume.restrict (Icc (-B) B)] 0 :=
      fourierInvIcc_eq_zero_of_shifted_samples_eq_zero hB 0 hu fun n ↦ hF0 _
    have hv0 : v =ᵐ[volume.restrict (Icc (-B) B)] 0 :=
      fourierInvIcc_eq_zero_of_shifted_samples_eq_zero hB 0 hv fun n ↦ hG0 _
    filter_upwards [hu0, hv0] with ξ hξu hξv
    simp [hξu, hξv]
  · push Not at hF0
    obtain ⟨x_ne, hx_ne⟩ := hF0
    have hZ_cnt : Set.Countable {x : ℝ | F (x : ℂ) = 0} :=
      countable_real_zeros_of_entire_ne_zero_stft hF_diff ⟨(x_ne : ℂ), hx_ne⟩
    have hratio : ∀ x : ℝ, F ((x + c : ℝ) : ℂ) * G (x : ℂ) = G ((x + c : ℝ) : ℂ) * F (x : ℂ) := by
      have hne_eq : ∀ x : ℝ, F (x : ℂ) ≠ 0 →
          F ((x + c : ℝ) : ℂ) * G (x : ℂ) = G ((x + c : ℝ) : ℂ) * F (x : ℂ) := by
        intro x hfx
        have hmul : (F ((x + c : ℝ) : ℂ) * G (x : ℂ) - G ((x + c : ℝ) : ℂ) * F (x : ℂ)) *
            star (F (x : ℂ)) = 0 := by
          have hfx_sq : F (x : ℂ) * star (F (x : ℂ)) = G (x : ℂ) * star (G (x : ℂ)) := by
            rw [complex_mul_star_self_stft, complex_mul_star_self_stft, hnorm x]
          calc (F ((x + c : ℝ) : ℂ) * G (x : ℂ) - G ((x + c : ℝ) : ℂ) * F (x : ℂ)) *
                star (F (x : ℂ))
              = (F ((x + c : ℝ) : ℂ) * star (F (x : ℂ))) * G (x : ℂ) -
                  G ((x + c : ℝ) : ℂ) * (F (x : ℂ) * star (F (x : ℂ))) := by ring
            _ = (G ((x + c : ℝ) : ℂ) * star (G (x : ℂ))) * G (x : ℂ) -
                  G ((x + c : ℝ) : ℂ) * (G (x : ℂ) * star (G (x : ℂ))) := by
                rw [hcross x, hfx_sq]
            _ = 0 := by ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by simpa using hfx))
      have hdense : Dense {x : ℝ | F (x : ℂ) ≠ 0} := by
        intro x
        rw [Metric.mem_closure_iff]
        intro ε hε
        by_contra hnone
        push Not at hnone
        have hsub : Set.Ioo (x - ε) (x + ε) ⊆ {y : ℝ | F (y : ℂ) = 0} := by
          intro y hy
          by_contra hyne
          have hlt := hnone y hyne
          rw [Real.dist_eq] at hlt
          have habs : |x - y| < ε := abs_lt.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
          linarith
        have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo (x - ε) (x + ε)) :=
          isOpen_Ioo.measure_pos volume ⟨x, by constructor <;> linarith⟩
        exact hpos.ne' ((hZ_cnt.mono hsub).measure_zero volume)
      exact congrFun (((hF_cont.comp (continuous_id.add continuous_const)).mul hG_cont).ext_on
        hdense ((hG_cont.comp (continuous_id.add continuous_const)).mul hF_cont)
        fun x hx ↦ hne_eq x hx)
    have hbad_cnt : (⋃ n : ℤ, {x : ℝ | F ((x + (n : ℝ) * c : ℝ) : ℂ) = 0}).Countable :=
      Set.countable_iUnion fun n ↦ hZ_cnt.preimage (add_left_injective ((n : ℝ) * c))
    have hex_x₀ : ∃ x₀ : ℝ, ∀ n : ℤ, F ((x₀ + (n : ℝ) * c : ℝ) : ℂ) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact Cardinal.not_countable_real (hbad_cnt.mono fun x _ ↦ Set.mem_iUnion.mpr (hall x))
    obtain ⟨x₀, hx₀⟩ := hex_x₀
    have hfx₀ : F (x₀ : ℂ) ≠ 0 := by simpa using hx₀ 0
    set lam : ℂ := G (x₀ : ℂ) / F (x₀ : ℂ)
    have hlam_norm : ‖lam‖ = 1 := by
      rw [norm_div, ← show ‖F (x₀ : ℂ)‖ = ‖G (x₀ : ℂ)‖ from hnorm x₀,
        div_self (norm_ne_zero_iff.mpr hfx₀)]
    have hstep : ∀ n : ℤ,
        G ((x₀ + (n : ℝ) * c : ℝ) : ℂ) = lam * F ((x₀ + (n : ℝ) * c : ℝ) : ℂ) ↔
        G ((x₀ + ((n + 1 : ℤ) : ℝ) * c : ℝ) : ℂ) =
          lam * F ((x₀ + ((n + 1 : ℤ) : ℝ) * c : ℝ) : ℂ) := by
      intro n
      have hshift : x₀ + ((n + 1 : ℤ) : ℝ) * c = (x₀ + (n : ℝ) * c) + c := by push_cast; ring
      rw [hshift]
      have hr := hratio (x₀ + (n : ℝ) * c)
      have hfn : F ((x₀ + (n : ℝ) * c : ℝ) : ℂ) ≠ 0 := hx₀ n
      have hfn1 : F (((x₀ + (n : ℝ) * c) + c : ℝ) : ℂ) ≠ 0 := by
        rw [← hshift]; exact hx₀ (n + 1)
      constructor
      · intro hn
        exact mul_right_cancel₀ hfn (by rw [← hr, hn]; ring)
      · intro hn1
        exact mul_left_cancel₀ hfn1 (by rw [hr, hn1]; ring)
    have hlattice : ∀ n : ℤ,
        G ((x₀ + (n : ℝ) * c : ℝ) : ℂ) = lam * F ((x₀ + (n : ℝ) * c : ℝ) : ℂ) := fun n ↦
      Int.induction_on n (by simp [lam, div_mul_cancel₀ _ hfx₀])
        (fun k hk ↦ (hstep k).mp hk)
        (fun k hk ↦ (hstep (-(k : ℤ) - 1)).mpr (by simpa [sub_add_cancel] using hk))
    set B' : ℝ := 1 / (2 * c)
    have hB' : 0 < B' := by positivity
    have hBB' : B ≤ B' := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * c)]
      have h := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp hcB
      linarith
    let u₁ : ℝ → ℂ := (Icc (-B) B).indicator u
    let v₁ : ℝ → ℂ := (Icc (-B) B).indicator v
    have hu₁_int : Integrable u₁ volume := hu.integrable_indicator measurableSet_Icc
    have hv₁_int : Integrable v₁ volume := hv.integrable_indicator measurableSet_Icc
    let diff : ℝ → ℂ := fun ξ ↦ v₁ ξ - lam * u₁ ξ
    have hdiff_int : IntegrableOn diff (Icc (-B') B') volume :=
      (hv₁_int.sub (hu₁_int.const_mul lam)).integrableOn
    have hzero_Icc : diff =ᵐ[volume.restrict (Icc (-B') B')] 0 := by
      refine fourierInvIcc_eq_zero_of_shifted_samples_eq_zero hB' x₀ hdiff_int fun n ↦ ?_
      have hsub_int : ∫ ξ in Icc (-B') B',
          diff ξ * Complex.exp (2 * Real.pi * Complex.I *
            ((x₀ + (n : ℝ) / (2 * B') : ℝ) : ℂ) * (ξ : ℂ)) =
          fourierInvIcc B' v₁ ((x₀ + (n : ℝ) / (2 * B') : ℝ) : ℂ) -
            lam * fourierInvIcc B' u₁ ((x₀ + (n : ℝ) / (2 * B') : ℝ) : ℂ) := by
        have h1 := integrableOn_mul_exp (B := B') hv₁_int.integrableOn
          ((x₀ + (n : ℝ) / (2 * B') : ℝ) : ℂ)
        have h2 := (integrableOn_mul_exp (B := B') hu₁_int.integrableOn
          ((x₀ + (n : ℝ) / (2 * B') : ℝ) : ℂ)).const_mul lam
        simp only [diff, sub_mul]
        simp_rw [mul_assoc lam]
        rw [integral_sub h1 h2, integral_const_mul]
        simp only [fourierInvIcc_apply]
      rw [fourierInvIcc_apply, hsub_int]
      have hu_eq : fourierInvIcc B' u₁ ((x₀ + (n : ℝ) / (2 * B') : ℝ) : ℂ) =
          F ((x₀ + (n : ℝ) * c : ℝ) : ℂ) := by
        rw [← fourierInvIcc_mono hBB' (.of_forall fun ξ hξ ↦ by
          have hn : ξ ∉ Icc (-B) B := by
            intro hm; exact absurd (abs_le.mpr hm) (not_le_of_gt hξ)
          change (Icc (-B) B).indicator u ξ = 0
          exact Set.indicator_of_notMem hn u)]
        dsimp only [F]
        rw [fourierInvIcc_apply, fourierInvIcc_apply,
          show (n : ℝ) / (2 * B') = (n : ℝ) * c by simp only [B']; field_simp [hc.ne']]
        refine setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ ?_
        dsimp only [u₁]
        rw [Set.indicator_of_mem hξ]
      have hv_eq : fourierInvIcc B' v₁ ((x₀ + (n : ℝ) / (2 * B') : ℝ) : ℂ) =
          G ((x₀ + (n : ℝ) * c : ℝ) : ℂ) := by
        rw [← fourierInvIcc_mono hBB' (.of_forall fun ξ hξ ↦ by
          have hn : ξ ∉ Icc (-B) B := by
            intro hm; exact absurd (abs_le.mpr hm) (not_le_of_gt hξ)
          change (Icc (-B) B).indicator v ξ = 0
          exact Set.indicator_of_notMem hn v)]
        dsimp only [G]
        rw [fourierInvIcc_apply, fourierInvIcc_apply,
          show (n : ℝ) / (2 * B') = (n : ℝ) * c by simp only [B']; field_simp [hc.ne']]
        refine setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ ?_
        dsimp only [v₁]
        rw [Set.indicator_of_mem hξ]
      rw [hu_eq, hv_eq, hlattice n, sub_self]
    have hzero_sub : diff =ᵐ[volume.restrict (Icc (-B) B)] 0 :=
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc (by linarith) hBB') hzero_Icc
    obtain ⟨α, hα⟩ := exists_exp_I_mul_of_norm_eq_one_stft (by simp [hlam_norm] : ‖lam⁻¹‖ = 1)
    have hlam_ne : lam ≠ 0 := fun h ↦ by rw [h, norm_zero] at hlam_norm; norm_num at hlam_norm
    refine ⟨α, ?_⟩
    filter_upwards [hzero_sub, ae_restrict_mem measurableSet_Icc] with ξ hξ hm
    simp only [diff, Pi.zero_apply, u₁, v₁, Set.indicator_of_mem hm, sub_eq_zero] at hξ
    rw [hα, hξ, inv_mul_cancel_left₀ hlam_ne]

/-- **McDonald's conjugate phase retrieval lemma for `L¹([-B, B])` spectra**:
if `0 < B`, `0 < c ≤ (2B)⁻¹`, and `u, v ∈ L¹([-B, B])` satisfy `‖fourierInvIcc B u x‖ =
‖fourierInvIcc B v x‖` and `‖fourierInvIcc B u (x + c) - fourierInvIcc B u x‖ =
‖fourierInvIcc B v (x + c) - fourierInvIcc B v x‖` for all `x ∈ ℝ`, then there exists `α ∈ ℝ`
such that a.e. on `[-B, B]`, either `u ξ = e^{iα} v ξ` or `u ξ = e^{iα} star (v (-ξ))`. -/
theorem fourierInvIcc_conjugatePhaseEquiv_of_real_line {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hcB : c ≤ 1 / (2 * B)) {u v : ℝ → ℂ} (hu : IntegrableOn u (Icc (-B) B) volume)
    (hv : IntegrableOn v (Icc (-B) B) volume)
    (hnorm : ∀ x : ℝ, ‖fourierInvIcc B u (x : ℂ)‖ = ‖fourierInvIcc B v (x : ℂ)‖)
    (hdiff : ∀ x : ℝ,
      ‖fourierInvIcc B u ((x + c : ℝ) : ℂ) - fourierInvIcc B u (x : ℂ)‖ =
        ‖fourierInvIcc B v ((x + c : ℝ) : ℂ) - fourierInvIcc B v (x : ℂ)‖) :
    ∃ α : ℝ,
      (u =ᵐ[volume.restrict (Icc (-B) B)]
        fun ξ ↦ Complex.exp (Complex.I * (α : ℂ)) * v ξ) ∨
      (u =ᵐ[volume.restrict (Icc (-B) B)]
        fun ξ ↦ Complex.exp (Complex.I * (α : ℂ)) * star (v (-ξ))) := by
  let F : ℂ → ℂ := fourierInvIcc B u
  let G : ℂ → ℂ := fourierInvIcc B v
  have hF_diff : Differentiable ℂ F := differentiable_fourierInvIcc hu
  have hG_diff : Differentiable ℂ G := differentiable_fourierInvIcc hv
  let Fs : ℂ → ℂ := fun z ↦ star (F (star z))
  let Gs : ℂ → ℂ := fun z ↦ star (G (star z))
  have hshift : Differentiable ℂ (fun z : ℂ ↦ z + (c : ℂ)) :=
    differentiable_id.add (differentiable_const _)
  let Hf : ℂ → ℂ := fun z ↦ F (z + (c : ℂ)) * Fs z - Fs (z + (c : ℂ)) * F z
  let Hg : ℂ → ℂ := fun z ↦ G (z + (c : ℂ)) * Gs z - Gs (z + (c : ℂ)) * G z
  have hHf_diff : Differentiable ℂ Hf :=
    ((hF_diff.comp hshift).mul (differentiable_schwarzReflect_stft hF_diff)).sub
      (((differentiable_schwarzReflect_stft hF_diff).comp hshift).mul hF_diff)
  have hHg_diff : Differentiable ℂ Hg :=
    ((hG_diff.comp hshift).mul (differentiable_schwarzReflect_stft hG_diff)).sub
      (((differentiable_schwarzReflect_stft hG_diff).comp hshift).mul hG_diff)
  have hHf_real : ∀ x : ℝ,
      Hf (x : ℂ) = F ((x + c : ℝ) : ℂ) * star (F (x : ℂ)) -
        star (F ((x + c : ℝ) : ℂ)) * F (x : ℂ) := fun x ↦ by
    simp only [Hf, Fs, ← Complex.ofReal_add, Complex.star_def, Complex.conj_ofReal]
  have hHg_real : ∀ x : ℝ,
      Hg (x : ℂ) = G ((x + c : ℝ) : ℂ) * star (G (x : ℂ)) -
        star (G ((x + c : ℝ) : ℂ)) * G (x : ℂ) := fun x ↦ by
    simp only [Hg, Gs, ← Complex.ofReal_add, Complex.star_def, Complex.conj_ofReal]
  have hprod_real : ∀ x : ℝ, (Hf (x : ℂ) - Hg (x : ℂ)) * (Hf (x : ℂ) + Hg (x : ℂ)) = 0 := by
    intro x
    rw [hHf_real, hHg_real]
    have hnorm1 : ‖F ((x + c : ℝ) : ℂ)‖ = ‖G ((x + c : ℝ) : ℂ)‖ := hnorm (x + c)
    have hnorm2 : ‖F (x : ℂ)‖ = ‖G (x : ℂ)‖ := hnorm x
    have hdiff_x : ‖F ((x + c : ℝ) : ℂ) - F (x : ℂ)‖ =
        ‖G ((x + c : ℝ) : ℂ) - G (x : ℂ)‖ := hdiff x
    rcases mul_star_eq_or_eq_conj_of_norm_eq_stft hnorm1 hnorm2 hdiff_x with h1 | h2
    · have h1s : star (F ((x + c : ℝ) : ℂ)) * F (x : ℂ) =
          star (G ((x + c : ℝ) : ℂ)) * G (x : ℂ) := by
        simpa [star_mul', mul_comm] using congrArg star h1
      rw [h1, h1s, sub_self, zero_mul]
    · have h2s : star (F ((x + c : ℝ) : ℂ)) * F (x : ℂ) =
          G ((x + c : ℝ) : ℂ) * star (G (x : ℂ)) := by
        simpa [star_mul', mul_comm] using congrArg star h2
      rw [h2, h2s]; ring
  have hprod_zero := entire_eq_zero_of_real_eq_zero_stft
    ((hHf_diff.sub hHg_diff).mul (hHf_diff.add hHg_diff)) hprod_real
  have hpol : ∀ x : ℝ,
      F ((x + c : ℝ) : ℂ) * star (F (x : ℂ)) + star (F ((x + c : ℝ) : ℂ)) * F (x : ℂ) =
        G ((x + c : ℝ) : ℂ) * star (G (x : ℂ)) + star (G ((x + c : ℝ) : ℂ)) * G (x : ℂ) :=
    fun x ↦ by
      rw [complex_mul_star_add_star_mul_stft, complex_mul_star_add_star_mul_stft,
        hnorm (x + c), hnorm x, hdiff x]
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
      ((Complex.analyticOnNhd_univ_iff_differentiable).mpr (hHf_diff.sub hHg_diff))
      ((Complex.analyticOnNhd_univ_iff_differentiable).mpr (hHf_diff.add hHg_diff))
      (fun z _ ↦ hprod_zero z) isPreconnected_univ with hsub0 | hadd0
  · have hcross : ∀ x : ℝ,
        F ((x + c : ℝ) : ℂ) * star (F (x : ℂ)) =
          G ((x + c : ℝ) : ℂ) * star (G (x : ℂ)) := fun x ↦ by
      have h1 : Hf (x : ℂ) - Hg (x : ℂ) = 0 := hsub0 (x : ℂ) (Set.mem_univ _)
      rw [hHf_real, hHg_real] at h1
      linear_combination (h1 + hpol x) / 2
    obtain ⟨α, hα⟩ := fourierInvIcc_phaseEquiv_of_mul_star_eq hB hc hcB hu hv hnorm hcross
    exact ⟨α, Or.inl hα⟩
  · let vs : ℝ → ℂ := fun ξ ↦ star (v (-ξ))
    have hvs_int : IntegrableOn vs (Icc (-B) B) volume := by
      have hv_full : Integrable ((Icc (-B) B).indicator v) volume :=
        hv.integrable_indicator measurableSet_Icc
      have hneg : Integrable (fun ξ : ℝ ↦ star (((Icc (-B) B).indicator v) (-ξ))) volume :=
        hv_full.comp_neg.norm.mono'
          (continuous_star.comp_aestronglyMeasurable hv_full.comp_neg.aestronglyMeasurable)
          (.of_forall fun ξ ↦ by simp)
      refine hneg.integrableOn.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Icc
      have hneg_mem : -ξ ∈ Icc (-B) B := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
      simp [vs, Set.indicator_of_mem hneg_mem]
    have hG_star : ∀ x : ℝ, star (G (x : ℂ)) = fourierInvIcc B vs (x : ℂ) := fun x ↦ by
      dsimp only [G]
      rw [fourierInvIcc_eq_fourierInv_indicator_cpr, fourierInvIcc_eq_fourierInv_indicator_cpr,
        Real.fourierInv_eq', Real.fourierInv_eq', ← integral_neg_eq_self]
      change (starRingEnd ℂ) _ = _
      rw [← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [vs, Complex.conjCLE_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      by_cases hξ : ξ ∈ Icc (-B) B
      · have hneg : -ξ ∈ Icc (-B) B := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
        simp only [Set.indicator_of_mem hξ, Set.indicator_of_mem hneg, map_mul, Complex.star_def,
          ← Complex.exp_conj]
        congr 2
        simp [Complex.conj_ofReal, map_ofNat]
      · have hneg : -ξ ∉ Icc (-B) B := by
          intro hm; apply hξ; exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
        simp [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hneg]
    have hcross : ∀ x : ℝ,
        F ((x + c : ℝ) : ℂ) * star (F (x : ℂ)) =
          fourierInvIcc B vs ((x + c : ℝ) : ℂ) * star (fourierInvIcc B vs (x : ℂ)) := fun x ↦ by
      have h1 : Hf (x : ℂ) + Hg (x : ℂ) = 0 := hadd0 (x : ℂ) (Set.mem_univ _)
      rw [hHf_real, hHg_real] at h1
      rw [← hG_star (x + c), ← hG_star x, star_star]
      linear_combination (h1 + hpol x) / 2
    obtain ⟨α, hα⟩ := fourierInvIcc_phaseEquiv_of_mul_star_eq hB hc hcB hu hvs_int
      (fun x ↦ by rw [← hG_star x, norm_star, hnorm x]) hcross
    exact ⟨α, Or.inr hα⟩

/-- **Four-times-Nyquist conjugate phase retrieval for `L¹([-B, B])` spectra**:
if `0 < B`, `0 < c ≤ (2B)⁻¹`, `x₀ ∈ ℝ`, and `u, v ∈ L¹([-B, B])` have matching absolute moduli
and `c`-difference moduli on `x₀ + (4B)⁻¹ ℤ`, then there exists `α ∈ ℝ` such that a.e. on
`[-B, B]`, either `u ξ = e^{iα} v ξ` or `u ξ = e^{iα} star (v (-ξ))`. -/
theorem fourierInvIcc_conjugatePhaseEquiv_of_shifted_fourB_samples {B c : ℝ} (hB : 0 < B)
    (hc : 0 < c) (hcB : c ≤ 1 / (2 * B)) (x₀ : ℝ) {u v : ℝ → ℂ}
    (hu : IntegrableOn u (Icc (-B) B) volume)
    (hv : IntegrableOn v (Icc (-B) B) volume)
    (hnorm : ∀ n : ℤ,
      ‖fourierInvIcc B u ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ)‖ =
        ‖fourierInvIcc B v ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ)‖)
    (hdiff : ∀ n : ℤ,
      ‖fourierInvIcc B u ((x₀ + (n : ℝ) / (4 * B) + c : ℝ) : ℂ) -
          fourierInvIcc B u ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ)‖ =
        ‖fourierInvIcc B v ((x₀ + (n : ℝ) / (4 * B) + c : ℝ) : ℂ) -
          fourierInvIcc B v ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ)‖) :
    ∃ α : ℝ,
      (u =ᵐ[volume.restrict (Icc (-B) B)]
        fun ξ ↦ Complex.exp (Complex.I * (α : ℂ)) * v ξ) ∨
      (u =ᵐ[volume.restrict (Icc (-B) B)]
        fun ξ ↦ Complex.exp (Complex.I * (α : ℂ)) * star (v (-ξ))) := by
  have hnorm_all : ∀ x : ℝ, ‖fourierInvIcc B u (x : ℂ)‖ = ‖fourierInvIcc B v (x : ℂ)‖ :=
    fourierInvIcc_norm_eq_of_shifted_samples_eq hB x₀ hu hv hnorm
  let mu : ℝ → ℂ := fun ξ ↦ u ξ * (Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ)) - 1)
  let mv : ℝ → ℂ := fun ξ ↦ v ξ * (Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ)) - 1)
  have hbd_mul : ∀ ξ : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ)) - 1‖ ≤ 2 :=
    fun ξ ↦ by
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re, Complex.mul_im]
      calc ‖Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ)) - 1‖
          ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ))‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ = 1 + 1 := by rw [hexp1, norm_one]
        _ = 2 := by norm_num
  have hexp_meas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ)) - 1)
      (volume.restrict (Icc (-B) B)) :=
    (show Continuous fun ξ : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ)) - 1 by
      fun_prop).aestronglyMeasurable
  have hmu_int : IntegrableOn mu (Icc (-B) B) volume := by
    refine (hu.norm.const_mul 2).mono' (hu.aestronglyMeasurable.mul hexp_meas)
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, mul_comm (2 : ℝ) ‖u ξ‖]
    exact mul_le_mul_of_nonneg_left (hbd_mul ξ) (norm_nonneg (u ξ))
  have hmv_int : IntegrableOn mv (Icc (-B) B) volume := by
    refine (hv.norm.const_mul 2).mono' (hv.aestronglyMeasurable.mul hexp_meas)
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, mul_comm (2 : ℝ) ‖v ξ‖]
    exact mul_le_mul_of_nonneg_left (hbd_mul ξ) (norm_nonneg (v ξ))
  have hsub_eq : ∀ (w : ℝ → ℂ) (hw : IntegrableOn w (Icc (-B) B) volume) (x : ℝ),
      fourierInvIcc B w ((x + c : ℝ) : ℂ) - fourierInvIcc B w (x : ℂ) =
        fourierInvIcc B (fun ξ ↦ w ξ *
          (Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ)) - 1)) (x : ℂ) := by
    intro w hw x
    rw [fourierInvIcc_apply, fourierInvIcc_apply, fourierInvIcc_apply,
      ← integral_sub (integrableOn_mul_exp hw _) (integrableOn_mul_exp hw _)]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ _ ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((x + c : ℝ) : ℂ) * (ξ : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  have hdiff_m : ∀ n : ℤ,
      ‖fourierInvIcc B mu ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ)‖ =
        ‖fourierInvIcc B mv ((x₀ + (n : ℝ) / (4 * B) : ℝ) : ℂ)‖ := fun n ↦ by
    rw [← hsub_eq u hu, ← hsub_eq v hv]
    exact hdiff n
  have hdiff_all_m := fourierInvIcc_norm_eq_of_shifted_samples_eq hB x₀ hmu_int hmv_int hdiff_m
  have hdiff_all : ∀ x : ℝ,
      ‖fourierInvIcc B u ((x + c : ℝ) : ℂ) - fourierInvIcc B u (x : ℂ)‖ =
        ‖fourierInvIcc B v ((x + c : ℝ) : ℂ) - fourierInvIcc B v (x : ℂ)‖ := fun x ↦ by
    rw [hsub_eq u hu x, hsub_eq v hv x]
    exact hdiff_all_m x
  exact fourierInvIcc_conjugatePhaseEquiv_of_real_line hB hc hcB hu hv hnorm_all hdiff_all

end Papers.arxiv_2507_22468

end
