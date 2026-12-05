module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas, Monika Pandey,
"The Complex-Step Integral Transform", arXiv:2512.09459 (v1), https://arxiv.org/abs/2512.09459.
Original paper copyright (c) 2025 Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas,
Monika Pandey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_09459.Core

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Complex-Step Integral Transform: Complex-Linear Schwarz-Symmetric Extension

This module establishes existence and the sharp second-order Taylor remainder bound for the
$\mathbb{C}$-linear Schwarz-symmetric Complex-Step Integral Transform
(`Papers.arxiv_2512_09459.csitComplexTrunc`, `Papers.arxiv_2512_09459.csitComplex`) on the
conjugate-symmetric rectangle `Papers.arxiv_2512_09459.csitSymRect`.

## Main declarations

* `Papers.arxiv_2512_09459.csitComplex_integrability`: vertical interval integrability and
  horizontal parametric continuity of the Schwarz-symmetric difference quotient for functions
  analytic in a neighborhood of `csitSymRect x H Z`.
* `Papers.arxiv_2512_09459.tendsto_csitComplexTrunc`: existence of the improper limit
  $\lim_{\varepsilon \to 0^+} \mathrm{csitComplexTrunc}_{H,Z}(f)(x, \varepsilon)$ as an iterated
  integral over $[-H, H] \times [0, Z]$.
* `Papers.arxiv_2512_09459.norm_csitComplex_sub_deriv_le`: sharp second-order remainder bound
  $\|\mathrm{csitComplex}_{H,Z}(f)(x) - f'(x)\| \le \frac{M}{6} H^2 + \frac{M}{18} Z^2$.

## Source correspondence

* `CSHT_V0.tex` (`arXiv:2512.09459v1`):
  - Section 2.1, Theorem 2.1: complex-valued Schwarz-symmetric counterpart
    `Papers.arxiv_2512_09459.tendsto_csitComplexTrunc` and
    `Papers.arxiv_2512_09459.norm_csitComplex_sub_deriv_le`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on extending the imaginary-part
integrand $\mathrm{Im}[f(x+\eta+i\tau)]/\tau$ to general complex-valued functions via the
Schwarz-symmetric quotient $(f(x+\eta+i\tau) - f(x+\eta-i\tau))/(2 i \tau)$ on `csitSymRect x H Z`.
-/

public section

namespace Papers.arxiv_2512_09459

open Filter MeasureTheory Set Topology intervalIntegral

/-! ### Parametric continuity and vertical symmetric difference quotient -/

private lemma continuousOn_parametric_intervalIntegral {α : Type*} [PseudoMetricSpace α]
    {K : Set α} (hK : IsCompact K) {a b : ℝ} (hab : a ≤ b) {G : α × ℝ → ℂ}
    (hG : ContinuousOn G (K ×ˢ Icc a b)) :
    ContinuousOn (fun p : α ↦ ∫ s in a..b, G (p, s)) K := by
  have hG_unif := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hG
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hden_pos : 0 < 2 * (b - a + 1) := by linarith
  obtain ⟨δ, hδ, hGδ⟩ := Metric.uniformContinuousOn_iff.mp hG_unif
    (ε / (2 * (b - a + 1))) (div_pos hε hden_pos)
  refine ⟨δ, hδ, fun q hq hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hint : ∀ r ∈ K, IntervalIntegrable (fun s : ℝ ↦ G (r, s)) volume a b := fun r hr ↦ by
    have hc : ContinuousOn (fun s : ℝ ↦ G (r, s)) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hG.comp (Continuous.prodMk_right r).continuousOn fun s hs ↦ ⟨hr, hs⟩
    exact hc.intervalIntegrable
  rw [← intervalIntegral.integral_sub (hint q hq) (hint p hp)]
  have hle : ‖∫ s in a..b, (G (q, s) - G (p, s))‖ ≤ (ε / (2 * (b - a + 1))) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le hab] at hs
    have hd : dist (q, s) (p, s) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
    have hlt := hGδ (q, s) ⟨hq, hs.1.le, hs.2⟩ (p, s) ⟨hp, hs.1.le, hs.2⟩ hd
    rw [dist_eq_norm] at hlt
    exact hlt.le
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
  have hfrac : (b - a) / (2 * (b - a + 1)) < 1 := (div_lt_one hden_pos).mpr (by linarith)
  calc ‖∫ s in a..b, (G (q, s) - G (p, s))‖
      ≤ ε * ((b - a) / (2 * (b - a + 1))) := by linarith [show
        (ε / (2 * (b - a + 1))) * (b - a) = ε * ((b - a) / (2 * (b - a + 1))) by ring]
    _ < ε := by simpa using mul_lt_mul_of_pos_left hfrac hε

private lemma symQuot_eq_integral {f : ℂ → ℂ} {U : Set ℂ} {x H Z : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hrect : csitSymRect x H Z ⊆ U) {η τ : ℝ} (hη : η ∈ Icc (-H) H) (hτ : τ ∈ Icc 0 Z) :
    (if τ = 0 then deriv f ((x + η : ℝ) : ℂ)
      else (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
        f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ))) =
      (1 / 2 : ℂ) * ∫ s in (-1 : ℝ)..1,
        deriv f (((x + η : ℝ) : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I) := by
  by_cases hτ0 : τ = 0
  · subst hτ0
    simp only [↓reduceIte, mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, Complex.real_smul,
      Complex.ofReal_ofNat]
    ring
  · simp only [hτ0, ↓reduceIte]
    have hmem_s : ∀ s ∈ Icc (-1 : ℝ) 1,
        ((x + η : ℝ) : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I ∈ U := fun s hs ↦
      hrect (add_add_mul_I_mem_csitSymRect hη
        ⟨by nlinarith [hs.1, hτ.1, hτ.2], (mul_le_of_le_one_left hτ.1 hs.2).trans hτ.2⟩)
    have hderiv : ∀ s ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ f (((x + η : ℝ) : ℂ) + ((t * τ : ℝ) : ℂ) * Complex.I))
          ((τ : ℂ) * Complex.I *
            deriv f (((x + η : ℝ) : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)) s := by
      intro s hs
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      have hv := hasDerivAt_comp_add_mul_I hU hf (hmem_s s hs)
      have hlin : HasDerivAt (fun t : ℝ ↦ t * τ) τ s := by
        simpa using (hasDerivAt_id s).mul_const τ
      refine ((hv.scomp s hlin).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [Complex.real_smul, mul_assoc]
    have hf1 : DifferentiableOn ℂ (deriv f) U := by
      simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
    have hcont : ContinuousOn
        (fun s : ℝ ↦ (τ : ℂ) * Complex.I *
          deriv f (((x + η : ℝ) : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)) (uIcc (-1 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact continuousOn_const.mul (hf1.continuousOn.comp
        (Continuous.continuousOn (by fun_prop)) fun s hs ↦ hmem_s s hs)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hftc
    have h1 : ((x + η : ℝ) : ℂ) + (((1 : ℝ) * τ : ℝ) : ℂ) * Complex.I =
        ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I := by simp
    have hm1 : ((x + η : ℝ) : ℂ) + (((-1 : ℝ) * τ : ℝ) : ℂ) * Complex.I =
        ((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I := by simp [sub_eq_add_neg]
    rw [h1, hm1] at hftc
    set J : ℂ := ∫ s in (-1 : ℝ)..1,
      deriv f (((x + η : ℝ) : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ0
    have h2Iτ : (2 * Complex.I * (τ : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hτC
    rw [← hftc]
    field_simp [h2Iτ, Complex.I_ne_zero, hτC]

private lemma continuousOn_symQuot {f : ℂ → ℂ} {U : Set ℂ} {x H Z : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hrect : csitSymRect x H Z ⊆ U) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        if p.2 = 0 then deriv f ((x + p.1 : ℝ) : ℂ)
        else (f (((x + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) -
          f (((x + p.1 : ℝ) : ℂ) - (p.2 : ℂ) * Complex.I)) / (2 * Complex.I * (p.2 : ℂ)))
      (Icc (-H) H ×ˢ Icc 0 Z) := by
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
  let G : (ℝ × ℝ) × ℝ → ℂ := fun p ↦
    deriv f (((x + p.1.1 : ℝ) : ℂ) + ((p.2 * p.1.2 : ℝ) : ℂ) * Complex.I)
  have hG_cont : ContinuousOn G ((Icc (-H) H ×ˢ Icc 0 Z) ×ˢ Icc (-1 : ℝ) 1) := by
    refine hf1.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦ ?_
    exact hrect (add_add_mul_I_mem_csitSymRect hp.1.1
      ⟨by nlinarith [hp.2.1, hp.1.2.1, hp.1.2.2],
        (mul_le_of_le_one_left hp.1.2.1 hp.2.2).trans hp.1.2.2⟩)
  have hint_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / 2 : ℂ) * ∫ s in (-1 : ℝ)..1, G (p, s))
      (Icc (-H) H ×ˢ Icc 0 Z) :=
    continuousOn_const.mul (continuousOn_parametric_intervalIntegral
      (isCompact_Icc.prod isCompact_Icc) (by norm_num) hG_cont)
  exact hint_cont.congr fun p hp ↦ symQuot_eq_integral hU hf hrect hp.1 hp.2

private lemma integral_symQuot_eq {f : ℂ → ℂ} {x Z : ℝ} (hZ : 0 < Z) (η : ℝ) :
    ∫ τ in (0 : ℝ)..Z,
        (if τ = 0 then deriv f ((x + η : ℝ) : ℂ)
          else (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
            f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ))) =
      ∫ τ in (0 : ℝ)..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
          f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with τ hτ
  rw [uIoc_of_le hZ.le] at hτ
  simp [hτ.1.ne']

/-- Vertical interval integrability over `[0, Z]` and horizontal continuity over `[-H, H]` of the
Schwarz-symmetric difference quotient `(f(x+η+iτ) - f(x+η-iτ)) / (2 i τ)` when `f` is analytic in
a neighborhood of `csitSymRect x H Z` with `Z > 0`. -/
theorem csitComplex_integrability {f : ℂ → ℂ} {x H Z : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitSymRect x H Z)) (hZ : 0 < Z) :
    (∀ η ∈ Icc (-H) H, IntervalIntegrable
        (fun τ : ℝ ↦
          (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
            f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)))
        volume 0 Z) ∧
      ContinuousOn
        (fun η : ℝ ↦ ∫ τ in (0 : ℝ)..Z,
          (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
            f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)))
        (Icc (-H) H) := by
  obtain ⟨U, hU, hrect, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  let Q : ℝ × ℝ → ℂ := fun p ↦
    if p.2 = 0 then deriv f ((x + p.1 : ℝ) : ℂ)
    else (f (((x + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) -
      f (((x + p.1 : ℝ) : ℂ) - (p.2 : ℂ) * Complex.I)) / (2 * Complex.I * (p.2 : ℂ))
  have hQ_cont : ContinuousOn Q (Icc (-H) H ×ˢ Icc 0 Z) := continuousOn_symQuot hU hfU hrect
  have hinner_int : ∀ η ∈ Icc (-H) H, IntervalIntegrable
      (fun τ : ℝ ↦
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
          f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)))
      volume 0 Z := fun η hη ↦ by
    have hc : ContinuousOn (fun τ : ℝ ↦ Q (η, τ)) (uIcc 0 Z) := by
      rw [uIcc_of_le hZ.le]
      exact hQ_cont.comp (Continuous.prodMk_right η).continuousOn fun τ hτ ↦ ⟨hη, hτ⟩
    refine hc.intervalIntegrable.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
    rw [uIoc_of_le hZ.le] at hτ
    simp [Q, hτ.1.ne']
  have hcont_Q_int := continuousOn_parametric_intervalIntegral isCompact_Icc hZ.le hQ_cont
  exact ⟨hinner_int, hcont_Q_int.congr fun η _ ↦ (integral_symQuot_eq (x := x) hZ η).symm⟩

/-- Existence of the improper limit defining `csitComplex`: if `f` is analytic in a neighborhood
of `csitSymRect x H Z` with `H > 0` and `Z > 0`, then `csitComplexTrunc H Z f x ε` converges as
`ε → 0⁺` to the iterated integral over `[-H, H] × [0, Z]`. -/
theorem tendsto_csitComplexTrunc {f : ℂ → ℂ} {x H Z : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitSymRect x H Z)) (hH : 0 < H) (hZ : 0 < Z) :
    Tendsto (csitComplexTrunc H Z f x) (𝓝[>] 0)
      (𝓝 (((1 / (2 * H * Z) : ℝ) : ℂ) *
        ∫ η in (-H)..H, ∫ τ in (0 : ℝ)..Z,
          (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
            f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)))) := by
  obtain ⟨U, hU, hrect, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  let Q : ℝ × ℝ → ℂ := fun p ↦
    if p.2 = 0 then deriv f ((x + p.1 : ℝ) : ℂ)
    else (f (((x + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) -
      f (((x + p.1 : ℝ) : ℂ) - (p.2 : ℂ) * Complex.I)) / (2 * Complex.I * (p.2 : ℂ))
  have hQ_cont : ContinuousOn Q (Icc (-H) H ×ˢ Icc 0 Z) := continuousOn_symQuot hU hfU hrect
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hQ_cont
  have hQ_bd : ∀ η ∈ Icc (-H) H, ∀ τ ∈ Icc 0 Z, ‖Q (η, τ)‖ ≤ max C 0 := fun η hη τ hτ ↦
    (hC (η, τ) ⟨hη, hτ⟩).trans (le_max_left C 0)
  have hcont_full := (csitComplex_integrability hf hZ).2
  have hi_full : IntervalIntegrable
      (fun η : ℝ ↦ ∫ τ in (0 : ℝ)..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
          f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)))
      volume (-H) H := by
    rw [← uIcc_of_le (by linarith : -H ≤ H)] at hcont_full
    exact hcont_full.intervalIntegrable
  have hlim_dbl : Tendsto
      (fun ε : ℝ ↦ ∫ η in (-H)..H, ∫ τ in ε..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
          f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)))
      (𝓝[>] 0)
      (𝓝 (∫ η in (-H)..H, ∫ τ in (0 : ℝ)..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
          f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)))) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hpos_den : 0 < (max C 0 + 1) * (2 * H) := by positivity
    filter_upwards [Ioo_mem_nhdsGT (lt_min hZ (div_pos hδ hpos_den))] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεZ : ε < Z := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hεδ : ε < δ / ((max C 0 + 1) * (2 * H)) := lt_of_lt_of_le hε.2 (min_le_right _ _)
    rw [dist_eq_norm]
    have hQ_sub : ContinuousOn Q (Icc (-H) H ×ˢ Icc ε Z) :=
      hQ_cont.mono (prod_mono Subset.rfl (Icc_subset_Icc_left hε0.le))
    have hcont_eps : ContinuousOn
        (fun η : ℝ ↦ ∫ τ in ε..Z,
          (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
            f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)))
        (Icc (-H) H) := by
      refine (continuousOn_parametric_intervalIntegral isCompact_Icc hεZ.le hQ_sub).congr
        fun η _ ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hεZ.le] at hτ
      simp [Q, (hε0.trans_le hτ.1).ne']
    have hi_eps : IntervalIntegrable
        (fun η : ℝ ↦ ∫ τ in ε..Z,
          (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
            f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)))
        volume (-H) H := by
      rw [← uIcc_of_le (by linarith : -H ≤ H)] at hcont_eps
      exact hcont_eps.intervalIntegrable
    rw [← intervalIntegral.integral_sub hi_eps hi_full]
    have hle_outer :
        ‖∫ η in (-H)..H,
          ((∫ τ in ε..Z,
              (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
                f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ))) -
           (∫ τ in (0 : ℝ)..Z,
              (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
                f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ))))‖ ≤
          ((max C 0) * ε) * |H - (-H)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun η hη ↦ ?_
      rw [uIoc_of_le (by linarith : -H ≤ H)] at hη
      have hη' : η ∈ Icc (-H) H := ⟨hη.1.le, hη.2⟩
      have hint_q : IntervalIntegrable (fun τ : ℝ ↦ Q (η, τ)) volume 0 Z := by
        have hc : ContinuousOn (fun τ : ℝ ↦ Q (η, τ)) (uIcc 0 Z) := by
          rw [uIcc_of_le hZ.le]
          exact hQ_cont.comp (Continuous.prodMk_right η).continuousOn fun τ hτ ↦ ⟨hη', hτ⟩
        exact hc.intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_q.mono_set (by
          rw [uIcc_of_le hε0.le, uIcc_of_le hZ.le]; exact Icc_subset_Icc_right hεZ.le))
        (hint_q.mono_set (by
          rw [uIcc_of_le hεZ.le, uIcc_of_le hZ.le]; exact Icc_subset_Icc_left hε0.le))
      have heq0Z : ∫ τ in (0 : ℝ)..Z, Q (η, τ) =
          ∫ τ in (0 : ℝ)..Z,
            (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
              f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)) :=
        integral_symQuot_eq (x := x) hZ η
      have heqεZ : ∫ τ in ε..Z, Q (η, τ) =
          ∫ τ in ε..Z,
            (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
              f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hεZ.le] at hτ
        simp [Q, (hε0.trans_le hτ.1).ne']
      rw [← heqεZ, ← heq0Z, ← hadd, show (∫ τ in ε..Z, Q (η, τ)) -
          ((∫ τ in (0 : ℝ)..ε, Q (η, τ)) + ∫ τ in ε..Z, Q (η, τ)) =
          -(∫ τ in (0 : ℝ)..ε, Q (η, τ)) by ring, norm_neg]
      have hbd_ε := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ε)
        (C := max C 0) fun τ hτ ↦ by
        rw [uIoc_of_le hε0.le] at hτ
        exact hQ_bd η hη' τ ⟨hτ.1.le, hτ.2.trans hεZ.le⟩
      rwa [sub_zero, abs_of_pos hε0] at hbd_ε
    rw [show H - (-H) = 2 * H by ring, abs_of_pos (by positivity : (0 : ℝ) < 2 * H)] at hle_outer
    calc _ ≤ ((max C 0) * ε) * (2 * H) := hle_outer
      _ ≤ ((max C 0 + 1) * (2 * H)) * ε := by nlinarith
      _ < ((max C 0 + 1) * (2 * H)) * (δ / ((max C 0 + 1) * (2 * H))) :=
          mul_lt_mul_of_pos_left hεδ hpos_den
      _ = δ := mul_div_cancel₀ δ hpos_den.ne'
  exact (hlim_dbl.const_mul ((1 / (2 * H * Z) : ℝ) : ℂ)).congr
    fun ε ↦ (csitComplexTrunc_def H Z f x ε).symm

/-! ### Complex vertical and horizontal Taylor bounds -/

private lemma vertical_complex_taylor_bound {f : ℂ → ℂ} {U : Set ℂ} {u Z M : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hZ : 0 < Z)
    (hseg : ∀ τ ∈ Icc (-Z) Z, ((u : ℂ) + (τ : ℂ) * Complex.I) ∈ U)
    (hM : ∀ τ ∈ Icc (-Z) Z, ‖iteratedDeriv 3 f ((u : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ M) :
    ∀ τ ∈ Ioc 0 Z,
      ‖(f ((u : ℂ) + (τ : ℂ) * Complex.I) - f ((u : ℂ) - (τ : ℂ) * Complex.I)) /
        (2 * Complex.I * (τ : ℂ)) - deriv f (u : ℂ)‖ ≤ (M / 6) * τ ^ 2 := by
  have hseg_sub : ∀ τ ∈ Icc 0 Z, ((u : ℂ) - (τ : ℂ) * Complex.I) ∈ U := fun τ hτ ↦ by
    simpa [sub_eq_add_neg] using hseg (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hM_sub : ∀ τ ∈ Icc 0 Z, ‖iteratedDeriv 3 f ((u : ℂ) - (τ : ℂ) * Complex.I)‖ ≤ M :=
    fun τ hτ ↦ by simpa [sub_eq_add_neg] using hM (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
  have hf2 := differentiableOn_iteratedDeriv_of_isOpen hU hf 2
  have hf3 := differentiableOn_iteratedDeriv_of_isOpen hU hf 3
  let g : ℝ → ℂ := fun t ↦
    f ((u : ℂ) + (t : ℂ) * Complex.I) - f ((u : ℂ) - (t : ℂ) * Complex.I)
  let g₁ : ℝ → ℂ := fun t ↦
    Complex.I * (deriv f ((u : ℂ) + (t : ℂ) * Complex.I) +
      deriv f ((u : ℂ) - (t : ℂ) * Complex.I))
  let g₂ : ℝ → ℂ := fun t ↦
    -(iteratedDeriv 2 f ((u : ℂ) + (t : ℂ) * Complex.I) -
      iteratedDeriv 2 f ((u : ℂ) - (t : ℂ) * Complex.I))
  let g₃ : ℝ → ℂ := fun t ↦
    -Complex.I * (iteratedDeriv 3 f ((u : ℂ) + (t : ℂ) * Complex.I) +
      iteratedDeriv 3 f ((u : ℂ) - (t : ℂ) * Complex.I))
  have hderiv2_eq : deriv (deriv f) = iteratedDeriv 2 f := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd0 : ∀ t ∈ Icc 0 Z, HasDerivAt g (g₁ t) t := fun t ht ↦ by
    have hadd := hasDerivAt_comp_add_mul_I hU hf (hseg t ⟨by linarith [ht.1], ht.2⟩)
    have hsub := hasDerivAt_comp_sub_mul_I hU hf (hseg_sub t ht)
    exact (hadd.sub hsub).congr_deriv (by simp only [g₁]; ring)
  have hd1 : ∀ t ∈ Icc 0 Z, HasDerivAt g₁ (g₂ t) t := fun t ht ↦ by
    have hadd := hasDerivAt_comp_add_mul_I hU hf1 (hseg t ⟨by linarith [ht.1], ht.2⟩)
    have hsub := hasDerivAt_comp_sub_mul_I hU hf1 (hseg_sub t ht)
    rw [hderiv2_eq] at hadd hsub
    refine ((hadd.add hsub).const_mul Complex.I).congr_deriv ?_
    simp only [g₂]
    calc Complex.I * (Complex.I * iteratedDeriv 2 f ((u : ℂ) + (t : ℂ) * Complex.I) +
            -Complex.I * iteratedDeriv 2 f ((u : ℂ) - (t : ℂ) * Complex.I))
        = (Complex.I * Complex.I) * iteratedDeriv 2 f ((u : ℂ) + (t : ℂ) * Complex.I) -
          (Complex.I * Complex.I) * iteratedDeriv 2 f ((u : ℂ) - (t : ℂ) * Complex.I) := by ring
      _ = -(iteratedDeriv 2 f ((u : ℂ) + (t : ℂ) * Complex.I) -
            iteratedDeriv 2 f ((u : ℂ) - (t : ℂ) * Complex.I)) := by
          rw [Complex.I_mul_I]; ring
  have hd2 : ∀ t ∈ Icc 0 Z, HasDerivAt g₂ (g₃ t) t := fun t ht ↦ by
    have hadd := hasDerivAt_comp_add_mul_I hU hf2 (hseg t ⟨by linarith [ht.1], ht.2⟩)
    have hsub := hasDerivAt_comp_sub_mul_I hU hf2 (hseg_sub t ht)
    rw [← iteratedDeriv_succ] at hadd hsub
    exact ((hadd.sub hsub).neg).congr_deriv (by simp only [g₃]; ring)
  have hcont3 : ContinuousOn g₃ (Icc 0 Z) := by
    have h1 := hf3.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      fun (t : ℝ) (ht : t ∈ Icc 0 Z) ↦ hseg t ⟨by linarith [ht.1], ht.2⟩
    have h2 := hf3.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      fun (t : ℝ) (ht : t ∈ Icc 0 Z) ↦ hseg_sub t ht
    exact continuousOn_const.mul (h1.add h2)
  intro τ hτ
  have hτ_pos : 0 < τ := hτ.1
  have hsubIcc : Icc 0 τ ⊆ Icc 0 Z := Icc_subset_Icc_right hτ.2
  let F : ℝ → ℂ := fun s ↦
    g s + ((τ : ℂ) - (s : ℂ)) * g₁ s + (((τ : ℂ) - (s : ℂ)) ^ 2 / 2) * g₂ s
  have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) τ,
      HasDerivAt F ((((τ : ℂ) - (s : ℂ)) ^ 2 / 2) * g₃ s) s := by
    intro s hs
    rw [uIcc_of_le hτ_pos.le] at hs
    have hsZ : s ∈ Icc 0 Z := hsubIcc hs
    have hlin : HasDerivAt (fun t : ℝ ↦ (τ : ℂ) - (t : ℂ)) (-1) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_sub (τ : ℂ)
    have hsq : HasDerivAt (fun t : ℝ ↦ ((τ : ℂ) - (t : ℂ)) ^ 2 / 2) (-((τ : ℂ) - (s : ℂ))) s := by
      refine ((hlin.pow 2).div_const 2).congr_deriv ?_
      change (↑(2 : ℕ) * ((τ : ℂ) - (s : ℂ)) ^ (2 - 1) * (-1)) / 2 = -((τ : ℂ) - (s : ℂ))
      push_cast; ring
    exact (((hd0 s hsZ).add (hlin.mul (hd1 s hsZ))).add (hsq.mul (hd2 s hsZ))).congr_deriv
      (by ring)
  have hF_int : IntervalIntegrable
      (fun s : ℝ ↦ (((τ : ℂ) - (s : ℂ)) ^ 2 / 2) * g₃ s) volume 0 τ := by
    have hc : ContinuousOn (fun s : ℝ ↦ (((τ : ℂ) - (s : ℂ)) ^ 2 / 2) * g₃ s) (uIcc 0 τ) := by
      rw [uIcc_of_le hτ_pos.le]
      exact (Continuous.continuousOn (by fun_prop)).mul (hcont3.mono hsubIcc)
    exact hc.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
  have hFτ : F τ = g τ := by simp [F]
  have hF0 : F 0 = (τ : ℂ) * (2 * Complex.I * deriv f (u : ℂ)) := by
    simp only [F, g, g₁, g₂, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, sub_self, neg_zero,
      mul_zero, zero_add]
    ring
  rw [hFτ, hF0] at hftc
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
  have h2Iτ : (2 * Complex.I * (τ : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hτC
  have hdiff : g τ / (2 * Complex.I * (τ : ℂ)) - deriv f (u : ℂ) =
      (1 / (2 * Complex.I * (τ : ℂ))) *
        ∫ s in (0 : ℝ)..τ, (((τ : ℂ) - (s : ℂ)) ^ 2 / 2) * g₃ s := by
    rw [hftc]; field_simp [h2Iτ, Complex.I_ne_zero, hτC]
  change ‖g τ / (2 * Complex.I * (τ : ℂ)) - deriv f (u : ℂ)‖ ≤ (M / 6) * τ ^ 2
  rw [hdiff, norm_mul]
  have hnorm_fac : ‖(1 : ℂ) / (2 * Complex.I * (τ : ℂ))‖ = 1 / (2 * τ) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ_pos]
  rw [hnorm_fac]
  have hbound_int :
      ‖∫ s in (0 : ℝ)..τ, (((τ : ℂ) - (s : ℂ)) ^ 2 / 2) * g₃ s‖ ≤ (M / 3) * τ ^ 3 := by
    calc ‖∫ s in (0 : ℝ)..τ, (((τ : ℂ) - (s : ℂ)) ^ 2 / 2) * g₃ s‖
        ≤ ∫ s in (0 : ℝ)..τ, ‖(((τ : ℂ) - (s : ℂ)) ^ 2 / 2) * g₃ s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hτ_pos.le
      _ ≤ ∫ s in (0 : ℝ)..τ, (τ - s) ^ 2 * M := by
          refine intervalIntegral.integral_mono_on hτ_pos.le hF_int.norm
            ((by fun_prop : Continuous fun s : ℝ ↦ (τ - s) ^ 2 * M).intervalIntegrable 0 τ)
            fun s hs ↦ ?_
          have hsZ : s ∈ Icc 0 Z := hsubIcc hs
          have hnorm_w : ‖((τ : ℂ) - (s : ℂ)) ^ 2 / 2‖ = (τ - s) ^ 2 / 2 := by
            rw [norm_div, norm_pow, Complex.norm_ofNat, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, sq_abs]
          have hnorm_g3 : ‖g₃ s‖ ≤ 2 * M := by
            dsimp only [g₃]
            rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
            linarith [hM s ⟨by linarith [hsZ.1], hsZ.2⟩, hM_sub s hsZ,
              norm_add_le (iteratedDeriv 3 f ((u : ℂ) + (s : ℂ) * Complex.I))
                (iteratedDeriv 3 f ((u : ℂ) - (s : ℂ) * Complex.I))]
          rw [norm_mul, hnorm_w]
          calc ((τ - s) ^ 2 / 2) * ‖g₃ s‖
              ≤ ((τ - s) ^ 2 / 2) * (2 * M) :=
                mul_le_mul_of_nonneg_left hnorm_g3 (by positivity)
            _ = (τ - s) ^ 2 * M := by ring
      _ = (M / 3) * τ ^ 3 := by
          have hprim : ∀ s ∈ uIcc (0 : ℝ) τ,
              HasDerivAt (fun t : ℝ ↦ -((τ - t) ^ 3 / 3) * M) ((τ - s) ^ 2 * M) s := fun s _ ↦ by
            have hlin : HasDerivAt (fun t : ℝ ↦ τ - t) (-1) s := by
              simpa using (hasDerivAt_id s).const_sub τ
            refine (((hlin.pow 3).div_const 3).neg.mul_const M).congr_deriv ?_
            norm_num; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
            ((by fun_prop : Continuous fun s : ℝ ↦ (τ - s) ^ 2 * M).intervalIntegrable 0 τ)]
          ring
  calc (1 / (2 * τ)) * ‖∫ s in (0 : ℝ)..τ, (((τ : ℂ) - (s : ℂ)) ^ 2 / 2) * g₃ s‖
      ≤ (1 / (2 * τ)) * ((M / 3) * τ ^ 3) :=
        mul_le_mul_of_nonneg_left hbound_int (by positivity)
    _ = (M / 6) * τ ^ 2 := by field_simp [hτ_pos.ne']; ring

private lemma horizontal_complex_taylor_bound {f : ℂ → ℂ} {U : Set ℂ} {x H M : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hH : 0 < H)
    (hseg : ∀ η ∈ Icc (-H) H, ((x + η : ℝ) : ℂ) ∈ U)
    (hM : ∀ η ∈ Icc (-H) H, ‖iteratedDeriv 3 f ((x + η : ℝ) : ℂ)‖ ≤ M) :
    ∀ η ∈ Icc (-H) H,
      ‖deriv f ((x + η : ℝ) : ℂ) - deriv f (x : ℂ) -
        (η : ℂ) * iteratedDeriv 2 f (x : ℂ)‖ ≤ (M / 2) * η ^ 2 := by
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
  have hf2 := differentiableOn_iteratedDeriv_of_isOpen hU hf 2
  have hf3 := differentiableOn_iteratedDeriv_of_isOpen hU hf 3
  let h : ℝ → ℂ := fun t ↦ deriv f ((x + t : ℝ) : ℂ)
  let h₁ : ℝ → ℂ := fun t ↦ iteratedDeriv 2 f ((x + t : ℝ) : ℂ)
  let h₂ : ℝ → ℂ := fun t ↦ iteratedDeriv 3 f ((x + t : ℝ) : ℂ)
  have hderiv2_eq : deriv (deriv f) = iteratedDeriv 2 f := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd0 : ∀ t ∈ Icc (-H) H, HasDerivAt h (h₁ t) t := fun t ht ↦ by
    have hc := hasDerivAt_comp_ofReal hU hf1 (hseg t ht)
    rw [hderiv2_eq] at hc
    simpa [h, h₁, Function.comp_def] using hc.scomp t ((hasDerivAt_id t).const_add x)
  have hd1 : ∀ t ∈ Icc (-H) H, HasDerivAt h₁ (h₂ t) t := fun t ht ↦ by
    have hc := hasDerivAt_comp_ofReal hU hf2 (hseg t ht)
    rw [← iteratedDeriv_succ] at hc
    simpa [h₁, h₂, Function.comp_def] using hc.scomp t ((hasDerivAt_id t).const_add x)
  have hcont2 : ContinuousOn h₂ (Icc (-H) H) :=
    hf3.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦ hseg t ht
  intro η hη
  have hsub : uIcc (0 : ℝ) η ⊆ Icc (-H) H := by
    intro s hs
    rcases le_total 0 η with hη0 | hη0
    · rw [uIcc_of_le hη0] at hs; exact ⟨by linarith [hs.1], hs.2.trans hη.2⟩
    · rw [uIcc_of_ge hη0] at hs; exact ⟨hη.1.trans hs.1, by linarith [hs.2]⟩
  let F : ℝ → ℂ := fun s ↦ h s + ((η : ℂ) - (s : ℂ)) * h₁ s
  have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) η, HasDerivAt F (((η : ℂ) - (s : ℂ)) * h₂ s) s := by
    intro s hs
    have hsH : s ∈ Icc (-H) H := hsub hs
    have hlin : HasDerivAt (fun t : ℝ ↦ (η : ℂ) - (t : ℂ)) (-1) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_sub (η : ℂ)
    exact ((hd0 s hsH).add (hlin.mul (hd1 s hsH))).congr_deriv (by ring)
  have hF_int : IntervalIntegrable (fun s : ℝ ↦ ((η : ℂ) - (s : ℂ)) * h₂ s) volume 0 η :=
    ((Continuous.continuousOn (by fun_prop)).mul (hcont2.mono hsub)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
  have hdiff : deriv f ((x + η : ℝ) : ℂ) - deriv f (x : ℂ) -
      (η : ℂ) * iteratedDeriv 2 f (x : ℂ) =
      ∫ s in (0 : ℝ)..η, ((η : ℂ) - (s : ℂ)) * h₂ s := by
    have hFη : F η = deriv f ((x + η : ℝ) : ℂ) := by simp [F, h]
    have hF0 : F 0 = deriv f (x : ℂ) + (η : ℂ) * iteratedDeriv 2 f (x : ℂ) := by simp [F, h, h₁]
    rw [hFη, hF0] at hftc
    rw [hftc]; ring
  rw [hdiff]
  rcases le_total 0 η with hη0 | hη0
  · calc ‖∫ s in (0 : ℝ)..η, ((η : ℂ) - (s : ℂ)) * h₂ s‖
        ≤ ∫ s in (0 : ℝ)..η, ‖((η : ℂ) - (s : ℂ)) * h₂ s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hη0
      _ ≤ ∫ s in (0 : ℝ)..η, (η - s) * M := by
          refine intervalIntegral.integral_mono_on hη0 hF_int.norm
            ((by fun_prop : Continuous fun s : ℝ ↦ (η - s) * M).intervalIntegrable 0 η)
            fun s hs ↦ ?_
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hs.2)]
          exact mul_le_mul_of_nonneg_left
            (hM s (hsub (by rw [uIcc_of_le hη0]; exact hs))) (sub_nonneg.mpr hs.2)
      _ = (M / 2) * η ^ 2 := by
          have hprim : ∀ s ∈ uIcc (0 : ℝ) η,
              HasDerivAt (fun t : ℝ ↦ -((η - t) ^ 2 / 2) * M) ((η - s) * M) s := fun s _ ↦ by
            have hlin : HasDerivAt (fun t : ℝ ↦ η - t) (-1) s := by
              simpa using (hasDerivAt_id s).const_sub η
            refine (((hlin.pow 2).div_const 2).neg.mul_const M).congr_deriv ?_
            norm_num; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
            ((by fun_prop : Continuous fun s : ℝ ↦ (η - s) * M).intervalIntegrable 0 η)]
          ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    calc ‖∫ s in η..(0 : ℝ), ((η : ℂ) - (s : ℂ)) * h₂ s‖
        ≤ ∫ s in η..(0 : ℝ), ‖((η : ℂ) - (s : ℂ)) * h₂ s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hη0
      _ ≤ ∫ s in η..(0 : ℝ), (s - η) * M := by
          refine intervalIntegral.integral_mono_on hη0 hF_int.symm.norm
            ((by fun_prop : Continuous fun s : ℝ ↦ (s - η) * M).intervalIntegrable η 0)
            fun s hs ↦ ?_
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
          exact mul_le_mul_of_nonneg_left
            (hM s (hsub (by rw [uIcc_of_ge hη0]; exact hs))) (sub_nonneg.mpr hs.1)
      _ = (M / 2) * η ^ 2 := by
          have hprim : ∀ s ∈ uIcc η (0 : ℝ),
              HasDerivAt (fun t : ℝ ↦ ((t - η) ^ 2 / 2) * M) ((s - η) * M) s := fun s _ ↦ by
            have hlin : HasDerivAt (fun t : ℝ ↦ t - η) 1 s := (hasDerivAt_id s).sub_const η
            refine (((hlin.pow 2).div_const 2).mul_const M).congr_deriv ?_
            norm_num
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
            ((by fun_prop : Continuous fun s : ℝ ↦ (s - η) * M).intervalIntegrable η 0)]
          ring

/-- Sharp second-order Taylor remainder bound for the $\mathbb{C}$-linear Schwarz-symmetric CSIT:
if `f` is analytic in a neighborhood of `csitSymRect x H Z` with `H > 0`, `Z > 0`, and
`‖iteratedDeriv 3 f z‖ ≤ M` on `csitSymRect x H Z`, then
`‖csitComplex H Z f x - deriv f x‖ ≤ (M / 6) * H ^ 2 + (M / 18) * Z ^ 2`. -/
theorem norm_csitComplex_sub_deriv_le {f : ℂ → ℂ} {x H Z M : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitSymRect x H Z)) (hH : 0 < H) (hZ : 0 < Z)
    (hM : ∀ z ∈ csitSymRect x H Z, ‖iteratedDeriv 3 f z‖ ≤ M) :
    ‖csitComplex H Z f x - deriv f (x : ℂ)‖ ≤ (M / 6) * H ^ 2 + (M / 18) * Z ^ 2 := by
  have hlim := tendsto_csitComplexTrunc hf hH hZ
  rw [csitComplex_def, hlim.limUnder_eq]
  obtain ⟨U, hU, hrect, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  obtain ⟨hinner_int, hcont_full⟩ := csitComplex_integrability hf hZ
  let q : ℝ → ℝ → ℂ := fun η τ ↦
    (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
      f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ))
  let V : ℝ → ℂ := fun η ↦ ((1 / Z : ℝ) : ℂ) * ∫ τ in (0 : ℝ)..Z, q η τ
  let D : ℝ → ℂ := fun η ↦ deriv f ((x + η : ℝ) : ℂ)
  have hmem_real : ∀ η ∈ Icc (-H) H, ((x + η : ℝ) : ℂ) ∈ csitSymRect x H Z := fun η hη ↦ by
    simpa using add_add_mul_I_mem_csitSymRect (x := x) (H := H) (Z := Z) hη ⟨by linarith, hZ.le⟩
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hfU 1
  have hV_int : IntervalIntegrable V volume (-H) H := by
    have hc : ContinuousOn V (uIcc (-H) H) := by
      rw [uIcc_of_le (by linarith : -H ≤ H)]
      exact continuousOn_const.mul hcont_full
    exact hc.intervalIntegrable
  have hD_int : IntervalIntegrable D volume (-H) H := by
    have hc : ContinuousOn D (uIcc (-H) H) := by
      rw [uIcc_of_le (by linarith : -H ≤ H)]
      exact hf1.continuousOn.comp (Continuous.continuousOn (by fun_prop))
        fun η hη ↦ hrect (hmem_real η hη)
    exact hc.intervalIntegrable
  have hrewrite :
      ((1 / (2 * H * Z) : ℝ) : ℂ) * (∫ η in (-H)..H, ∫ τ in (0 : ℝ)..Z, q η τ) -
        deriv f (x : ℂ) =
      ((1 / (2 * H) : ℝ) : ℂ) * (∫ η in (-H)..H, (V η - D η)) +
      ((1 / (2 * H) : ℝ) : ℂ) * (∫ η in (-H)..H,
        (D η - deriv f (x : ℂ) - (η : ℂ) * iteratedDeriv 2 f (x : ℂ))) := by
    have hV_eq :
        ((1 / (2 * H * Z) : ℝ) : ℂ) * (∫ η in (-H)..H, ∫ τ in (0 : ℝ)..Z, q η τ) =
        ((1 / (2 * H) : ℝ) : ℂ) * ∫ η in (-H)..H, V η := by
      simp only [V, intervalIntegral.integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2; field_simp [hH.ne', hZ.ne']
    have hodd : ∫ η in (-H)..H, (η : ℂ) * iteratedDeriv 2 f (x : ℂ) = 0 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_id,
        show (H ^ 2 - (-H) ^ 2) / 2 = 0 by ring, Complex.ofReal_zero, zero_mul]
    have hconst : ∫ _ in (-H)..H, deriv f (x : ℂ) = ((2 * H : ℝ) : ℂ) * deriv f (x : ℂ) := by
      rw [intervalIntegral.integral_const, Complex.real_smul]; congr 2; ring
    have hlin_int : IntervalIntegrable
        (fun η : ℝ ↦ (η : ℂ) * iteratedDeriv 2 f (x : ℂ)) volume (-H) H :=
      (Complex.continuous_ofReal.mul continuous_const).intervalIntegrable (-H) H
    rw [hV_eq, intervalIntegral.integral_sub hV_int hD_int,
      intervalIntegral.integral_sub (hD_int.sub intervalIntegrable_const) hlin_int,
      intervalIntegral.integral_sub hD_int intervalIntegrable_const, hodd, hconst]
    have hHC : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
    push_cast; field_simp [hHC]; ring
  change ‖((1 / (2 * H * Z) : ℝ) : ℂ) * (∫ η in (-H)..H, ∫ τ in (0 : ℝ)..Z, q η τ) -
    deriv f (x : ℂ)‖ ≤ (M / 6) * H ^ 2 + (M / 18) * Z ^ 2
  rw [hrewrite]
  have hterm1 : ‖((1 / (2 * H) : ℝ) : ℂ) * ∫ η in (-H)..H, (V η - D η)‖ ≤ (M / 18) * Z ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * H))]
    have hbd : ‖∫ η in (-H)..H, (V η - D η)‖ ≤ ((M / 18) * Z ^ 2) * |H - (-H)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun η hη ↦ ?_
      rw [uIoc_of_le (by linarith : -H ≤ H)] at hη
      have hη' : η ∈ Icc (-H) H := ⟨hη.1.le, hη.2⟩
      have hpt := vertical_complex_taylor_bound hU hfU hZ
        (fun τ hτ ↦ hrect (add_add_mul_I_mem_csitSymRect hη' hτ))
        (fun τ hτ ↦ hM _ (add_add_mul_I_mem_csitSymRect hη' hτ))
      have hint : IntervalIntegrable (q η) volume 0 Z := hinner_int η hη'
      have hsub_v : V η - D η = ((1 / Z : ℝ) : ℂ) * ∫ τ in (0 : ℝ)..Z, (q η τ - D η) := by
        dsimp only [V, D]
        rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
          intervalIntegral.integral_const, Complex.real_smul, sub_zero,
          Complex.ofReal_div, Complex.ofReal_one, one_div, mul_sub,
          inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hZ.ne')]
      rw [hsub_v, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hZ)]
      have hsub_int := hint.sub (intervalIntegrable_const (c := D η))
      have hinner_bd : ‖∫ τ in (0 : ℝ)..Z, (q η τ - D η)‖ ≤ (M / 18) * Z ^ 3 := by
        calc ‖∫ τ in (0 : ℝ)..Z, (q η τ - D η)‖
            ≤ ∫ τ in (0 : ℝ)..Z, ‖q η τ - D η‖ :=
              intervalIntegral.norm_integral_le_integral_norm hZ.le
          _ ≤ ∫ τ in (0 : ℝ)..Z, (M / 6) * τ ^ 2 := by
              refine intervalIntegral.integral_mono_ae_restrict hZ.le hsub_int.norm
                ((by fun_prop : Continuous fun τ : ℝ ↦ (M / 6) * τ ^ 2).intervalIntegrable 0 Z) ?_
              have hne : ∀ᵐ τ : ℝ ∂volume.restrict (Icc 0 Z), τ ≠ 0 := by
                have hmeas : volume.restrict (Icc 0 Z) ({0} : Set ℝ) = 0 := by
                  rw [Measure.restrict_apply (measurableSet_singleton 0)]
                  exact measure_mono_null inter_subset_left (measure_singleton 0)
                exact mem_ae_iff.mpr (by simp [hmeas])
              filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with τ hτ hτ0
              exact hpt τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτ0), hτ.2⟩
          _ = (M / 18) * Z ^ 3 := by
              rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num)]; ring
      calc (1 / Z) * _ ≤ (1 / Z) * ((M / 18) * Z ^ 3) :=
            mul_le_mul_of_nonneg_left hinner_bd (one_div_nonneg.mpr hZ.le)
        _ = (M / 18) * Z ^ 2 := by field_simp [hZ.ne']
    rw [show H - (-H) = 2 * H by ring, abs_of_pos (by positivity : (0 : ℝ) < 2 * H)] at hbd
    calc (1 / (2 * H)) * ‖∫ η in (-H)..H, (V η - D η)‖
        ≤ (1 / (2 * H)) * (((M / 18) * Z ^ 2) * (2 * H)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (M / 18) * Z ^ 2 := by field_simp [hH.ne']
  have hterm2 :
      ‖((1 / (2 * H) : ℝ) : ℂ) * ∫ η in (-H)..H,
        (D η - deriv f (x : ℂ) - (η : ℂ) * iteratedDeriv 2 f (x : ℂ))‖ ≤ (M / 6) * H ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * H))]
    have hpt := horizontal_complex_taylor_bound hU hfU hH
      (fun η hη ↦ hrect (hmem_real η hη)) (fun η hη ↦ hM _ (hmem_real η hη))
    have hint_diff : IntervalIntegrable
        (fun η : ℝ ↦ D η - deriv f (x : ℂ) - (η : ℂ) * iteratedDeriv 2 f (x : ℂ))
        volume (-H) H :=
      (hD_int.sub intervalIntegrable_const).sub
        ((Complex.continuous_ofReal.mul continuous_const).intervalIntegrable (-H) H)
    have hbd : ‖∫ η in (-H)..H,
        (D η - deriv f (x : ℂ) - (η : ℂ) * iteratedDeriv 2 f (x : ℂ))‖ ≤ (M / 3) * H ^ 3 := by
      calc ‖∫ η in (-H)..H,
              (D η - deriv f (x : ℂ) - (η : ℂ) * iteratedDeriv 2 f (x : ℂ))‖
          ≤ ∫ η in (-H)..H,
              ‖D η - deriv f (x : ℂ) - (η : ℂ) * iteratedDeriv 2 f (x : ℂ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ η in (-H)..H, (M / 2) * η ^ 2 :=
            intervalIntegral.integral_mono_on (by linarith) hint_diff.norm
              ((by fun_prop : Continuous fun η : ℝ ↦ (M / 2) * η ^ 2).intervalIntegrable (-H) H)
              fun η hη ↦ hpt η hη
        _ = (M / 3) * H ^ 3 := by rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    calc (1 / (2 * H)) * _ ≤ (1 / (2 * H)) * ((M / 3) * H ^ 3) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (M / 6) * H ^ 2 := by field_simp [hH.ne']; ring
  linarith [norm_add_le
    (((1 / (2 * H) : ℝ) : ℂ) * ∫ η in (-H)..H, (V η - D η))
    (((1 / (2 * H) : ℝ) : ℂ) * ∫ η in (-H)..H,
      (D η - deriv f (x : ℂ) - (η : ℂ) * iteratedDeriv 2 f (x : ℂ)))]

end Papers.arxiv_2512_09459
