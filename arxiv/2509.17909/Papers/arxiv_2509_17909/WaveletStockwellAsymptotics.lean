module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.FractionalStockwellAsymptotics
public import Papers.arxiv_2509_17909.WaveletStockwellRelation

/-!
# Fractional Wavelet Limit for Parabolic FRST Scaling (Theorem 4.8)

This module formalizes Repaired Theorem 4.8 (`\label{te5}`, lines 458–483) of Section 4.2
(*Abelian results for the FRWT*) of Snježana Maksimović, *Asymptotic results for the distributional
fractional Stockwell and fractional wavelet transforms* (`arXiv:2509.17909v1`) under standard Lean
axioms:

* **Algebraic intertwining (`frstDist_sq_div_eq_stockwell_pairing`,
  `stockwellDist_modulate_zero_eq_waveletDist`, `frstDist_sq_div_eq_wavelet_pairing`)**: exact
  identities expressing `exp (-i c₁ (ξ / ε)² / 2) * S_g^α f (ε² x, ξ / ε)` as
  `C_α √ξ * ⟨e^{i c₁ ε² t² / 2} f(ε t), e^{-i c₂ ξ t} conj(g(ξ(t - ε x))) / √(ξ⁻¹)⟩` (on
  `ξ > 0`) and linking the limit to `C_α √ξ * W_g (M_{-ξ c₂} u) (0, 1 / ξ)`.
* **Repaired Theorem 4.8**: Counterexample 6 (`erratum_lizorkin_frst_diverges`)
  shows that the FRST evaluation `S_g^α f (ε² x, ξ / ε)` is not well-defined on `𝓢₀'(ℝ)`. On
  `𝓢'(ℝ, ℂ)` with `HasQuasiasymptoticAtZero f u 0 m L` and `Real.sin α ≠ 0` (generalizing
  `(2kπ, (2k+1)π)` to all non-degenerate angles where `frftKernel` matches `\eqref{kernel}`),
  we prove:
  * `frst_sq_div_abelian_atZero`: four-part `HasYKernelConvergence` (pointwise, compact-uniform,
    eventual uniform polynomial bound on `ySpace`, and weak `𝓢'(𝕐)` convergence);
  * `frst_sq_div_abelian_atZero_yPlus`: weak convergence in `𝓢₊'(𝕐)` (`schwartzYPlusSubmodule`)
    to `C_α √ξ * W_g (M_{-ξ c₂} u) (0, 1 / ξ)`;
  * `frst_sq_div_abelian_atZero_wavelet`: pointwise and compact-uniform convergence on `halfPlane`;
  * `frst_sq_div_abelian_atZero_pi_div_two`: classical Stockwell specialization (`α = π / 2`).

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 4.2 (Theorem 4.8 `\label{te5}`, lines 458–483).

## Formalization Notes

* `Counterexample 6` (`erratum_lizorkin_frst_diverges` in
  `Papers/arxiv_2509_17909/ErrataWavelet.lean`) directly evaluates `S_g^α (volume) (0, 1 / ε)`
  to refute well-definedness of Theorem 4.8 on `𝓢₀'(ℝ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Exact algebraic intertwining for parabolic scaling `(ε² x, ξ / ε)` -/

private lemma frstTestSchwartz_freq_zero (α : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    frstTestSchwartz α g x 0 = 0 := by
  ext t
  simp [frstTestSchwartz_apply, frstKernel_def]

private lemma stockwellTestSchwartz_freq_zero (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    stockwellTestSchwartz g x 0 = 0 := by
  ext t
  simp [stockwellTestSchwartz_apply]

/-- Exact algebraic identity linking `exp(-i c₁ (ξ/ε)² / 2) * S_g^α f(ε² x, ξ / ε)` (`ε > 0`) to
the chirp-modulated dilated distribution `e^{i c₁ ε² t² / 2} f(ε t)` paired with
`M_{ξ(1 - c₂)} (stockwellTestSchwartz g (ε x) ξ)` for `Real.sin α ≠ 0`. -/
theorem frstDist_sq_div_eq_stockwell_pairing {α : ℝ} (_hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (ε ^ 2 * x) (ξ / ε) =
      (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
        TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α * ε ^ 2))
          (distDilate ε hε.ne' f)
          (modulateCLM (ξ * (1 - frftCsc α)) (stockwellTestSchwartz g (ε * x) ξ)) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [frstDist_def, zero_div, frstTestSchwartz_freq_zero, stockwellTestSchwartz_freq_zero]
  · have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hs_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi_pos).ne'
    rw [← frftConst_mul_sqrt_two_pi α, frstDist_def, TemperedDistribution.smulLeftCLM_apply_apply,
      distDilate_apply, abs_of_pos hε, ← smul_eq_mul (Complex.exp _), ← map_smul,
      ← smul_eq_mul (((ε⁻¹ : ℝ) : ℂ)), ← map_smul, ← smul_eq_mul (_ * _), ← map_smul, smul_smul]
    congr 1
    ext t
    simp only [smul_apply, smul_eq_mul, frstTestSchwartz_apply, frstKernel_def, frftKernel_def,
      dilateCLM_apply, dilateFun_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_chirpFun (frftCot α * ε ^ 2)),
      modulateCLM_apply, modulateFun_apply, stockwellTestSchwartz_apply, chirpFun_apply]
    have harg : ξ * (ε⁻¹ * t - ε * x) = (ξ / ε) * (t - ε ^ 2 * x) := by
      field_simp [hε.ne']
    have habs : |ξ / ε| = |ξ| * ε⁻¹ := by
      rw [abs_div, abs_of_pos hε, div_eq_mul_inv]
    have hsqrt_cancel :
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (((ε⁻¹ : ℝ) : ℂ) *
          (((|ξ| : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ))) =
          ((|ξ / ε| : ℝ) : ℂ) := by
      rw [habs]
      push_cast
      field_simp [hs_ne]
    have hexp :
        Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I *
            (((t ^ 2 + (ξ / ε) ^ 2 : ℝ) / 2 * frftCot α - t * (ξ / ε) * frftCsc α : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((frftCot α * ε ^ 2 : ℝ) : ℂ) *
              ((ε⁻¹ * t : ℝ) : ℂ) ^ 2 / 2) *
            (Complex.exp (Complex.I * ((ξ * (1 - frftCsc α) : ℝ) : ℂ) * ((ε⁻¹ * t : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (ξ : ℂ) * ((ε⁻¹ * t : ℝ) : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
      ring
    rw [harg]
    calc Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          (((|ξ / ε| : ℝ) : ℂ) * star (g ((ξ / ε) * (t - ε ^ 2 * x))) *
            (frftConst α * Complex.exp (Complex.I *
              (((t ^ 2 + (ξ / ε) ^ 2 : ℝ) / 2 * frftCot α -
                t * (ξ / ε) * frftCsc α : ℝ) : ℂ))))
        = frftConst α * ((|ξ / ε| : ℝ) : ℂ) * star (g ((ξ / ε) * (t - ε ^ 2 * x))) *
            (Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((t ^ 2 + (ξ / ε) ^ 2 : ℝ) / 2 * frftCot α -
                t * (ξ / ε) * frftCsc α : ℝ) : ℂ))) := by ring
      _ = frftConst α *
            (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (((ε⁻¹ : ℝ) : ℂ) *
              (((|ξ| : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)))) *
            star (g ((ξ / ε) * (t - ε ^ 2 * x))) *
            (Complex.exp (Complex.I * ((frftCot α * ε ^ 2 : ℝ) : ℂ) *
                ((ε⁻¹ * t : ℝ) : ℂ) ^ 2 / 2) *
              (Complex.exp (Complex.I * ((ξ * (1 - frftCsc α) : ℝ) : ℂ) * ((ε⁻¹ * t : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (ξ : ℂ) * ((ε⁻¹ * t : ℝ) : ℂ)))) := by
            rw [hsqrt_cancel, hexp]
      _ = _ := by ring

/-- Exact identity connecting `(1 - i c₁)^{1/2} * S_g(M_{ξ(1 - c₂)} u)(0, ξ)` (`0 < ξ`) to
`C_α * √ξ * W_g(M_{-ξ c₂} u)(0, ξ⁻¹)`. -/
theorem stockwellDist_modulate_zero_eq_waveletDist {α : ℝ} (_hsin : Real.sin α ≠ 0)
    (g : 𝓢(ℝ, ℂ)) (u : 𝓢'(ℝ, ℂ)) {ξ : ℝ} (hξ : 0 < ξ) :
    (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
        stockwellDist g (distModulate (ξ * (1 - frftCsc α)) u) 0 ξ =
      frftConst α * ((Real.sqrt ξ : ℝ) : ℂ) *
        waveletDist g (distModulate (-ξ * frftCsc α) u) 0 ξ⁻¹ := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi_pos).ne'
  rw [← frftConst_mul_sqrt_two_pi α, stockwellDist_def, waveletDist_def,
    distModulate_apply, distModulate_apply,
    ← smul_eq_mul (frftConst α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)), ← map_smul u,
    ← smul_eq_mul (frftConst α * ((Real.sqrt ξ : ℝ) : ℂ)), ← map_smul u]
  refine congrArg u ?_
  ext t
  simp only [smul_apply, smul_eq_mul, modulateCLM_apply, modulateFun_apply,
    stockwellTestSchwartz_apply, waveletTestSchwartz_apply_of_pos g 0 (inv_pos.mpr hξ),
    sub_zero, div_inv_eq_mul, mul_comm t ξ, abs_of_pos hξ]
  have hsqrt : Real.sqrt ξ * (Real.sqrt ξ⁻¹)⁻¹ = ξ := by
    rw [Real.sqrt_inv, inv_inv, Real.mul_self_sqrt hξ.le]
  have hexp :
      Complex.exp (Complex.I * ((ξ * (1 - frftCsc α) : ℝ) : ℂ) * (t : ℂ)) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * ((-ξ * frftCsc α : ℝ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc frftConst α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((ξ * (1 - frftCsc α) : ℝ) : ℂ) * (t : ℂ)) *
          (((ξ : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * star (g (ξ * t)) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))))
      = frftConst α *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
          ((ξ : ℝ) : ℂ) * star (g (ξ * t)) *
          (Complex.exp (Complex.I * ((ξ * (1 - frftCsc α) : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) := by ring
    _ = frftConst α * 1 * ((Real.sqrt ξ * (Real.sqrt ξ⁻¹)⁻¹ : ℝ) : ℂ) * star (g (ξ * t)) *
          Complex.exp (Complex.I * ((-ξ * frftCsc α : ℝ) : ℂ) * (t : ℂ)) := by
        rw [div_self hs_ne, hsqrt, hexp]
    _ = _ := by push_cast; ring

/-- Exact wavelet-pairing form of `frstDist_sq_div_eq_stockwell_pairing` for `ξ > 0` and `ε > 0`,
corresponding to lines 464–467 of `arXiv:2509.17909v1`. -/
theorem frstDist_sq_div_eq_wavelet_pairing {α : ℝ} (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (x : ℝ) {ξ ε : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) :
    Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (ε ^ 2 * x) (ξ / ε) =
      frftConst α * ((Real.sqrt ξ : ℝ) : ℂ) *
        TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α * ε ^ 2))
          (distDilate ε hε.ne' f)
          (modulateCLM (-ξ * frftCsc α)
            (SchwartzMap.compSubConstCLM ℂ (ε * x) (waveletTestSchwartz g 0 ξ⁻¹))) := by
  rw [frstDist_sq_div_eq_stockwell_pairing hsin g f x ξ hε, ← frftConst_mul_sqrt_two_pi α,
    ← smul_eq_mul (frftConst α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)),
    ← smul_eq_mul (frftConst α * ((Real.sqrt ξ : ℝ) : ℂ)),
    ← map_smul (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α * ε ^ 2))
      (distDilate ε hε.ne' f)),
    ← map_smul (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α * ε ^ 2))
      (distDilate ε hε.ne' f))]
  refine congrArg _ ?_
  ext t
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi_pos).ne'
  simp only [smul_apply, smul_eq_mul, modulateCLM_apply, modulateFun_apply,
    stockwellTestSchwartz_apply, SchwartzMap.compSubConstCLM_apply,
    waveletTestSchwartz_apply_of_pos g 0 (inv_pos.mpr hξ), sub_zero, div_inv_eq_mul,
    abs_of_pos hξ]
  have hsqrt : Real.sqrt ξ * (Real.sqrt ξ⁻¹)⁻¹ = ξ := by
    rw [Real.sqrt_inv, inv_inv, Real.mul_self_sqrt hξ.le]
  have harg : (t - ε * x) * ξ = ξ * (t - ε * x) := by ring
  have hexp :
      Complex.exp (Complex.I * ((ξ * (1 - frftCsc α) : ℝ) : ℂ) * (t : ℂ)) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * ((-ξ * frftCsc α : ℝ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [harg]
  calc frftConst α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((ξ * (1 - frftCsc α) : ℝ) : ℂ) * (t : ℂ)) *
          (((ξ : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * star (g (ξ * (t - ε * x))) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))))
      = frftConst α *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
          ((ξ : ℝ) : ℂ) * star (g (ξ * (t - ε * x))) *
          (Complex.exp (Complex.I * ((ξ * (1 - frftCsc α) : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) := by ring
    _ = frftConst α * 1 * ((Real.sqrt ξ * (Real.sqrt ξ⁻¹)⁻¹ : ℝ) : ℂ) *
          star (g (ξ * (t - ε * x))) *
          Complex.exp (Complex.I * ((-ξ * frftCsc α : ℝ) : ℂ) * (t : ℂ)) := by
        rw [div_self hs_ne, hsqrt, hexp]
    _ = _ := by push_cast; ring

/-! ### 2. Equicontinuous translation-shift convergence on `ySpace` -/

private theorem abelian_stockwell_shift_kernel_family (b : ℝ) (g : 𝓢(ℝ, ℂ))
    {T : ℝ → 𝓢'(ℝ, ℂ)} {u₀ : 𝓢'(ℝ, ℂ)}
    (hT_lim : ∀ ψ : 𝓢(ℝ, ℂ), Tendsto (fun ε ↦ T ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 (u₀ ψ)))
    (hT_equi : ∃ ε₀ > 0, ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ ψ : 𝓢(ℝ, ℂ),
      ‖T ε ψ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ) :
    (∀ x ξ : ℝ, ξ ≠ 0 →
      Tendsto
        (fun ε ↦ T ε (modulateCLM (ξ * b) (stockwellTestSchwartz g (ε * x) ξ)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (u₀ (modulateCLM (ξ * b) (stockwellTestSchwartz g 0 ξ))))) ∧
    (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ ySpace →
      TendstoUniformlyOn
        (fun ε (p : ℝ × ℝ) ↦
          T ε (modulateCLM (p.2 * b) (stockwellTestSchwartz g (ε * p.1) p.2)))
        (fun p : ℝ × ℝ ↦
          u₀ (modulateCLM (p.2 * b) (stockwellTestSchwartz g 0 p.2)))
        (𝓝[>] (0 : ℝ)) K) ∧
    (∃ S ∈ 𝓝[>] (0 : ℝ), ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ ε ∈ S, ∀ x ξ : ℝ, ξ ≠ 0 →
        ‖T ε (modulateCLM (ξ * b) (stockwellTestSchwartz g (ε * x) ξ))‖ ≤
          C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) := by
  obtain ⟨ε₀, hε₀_pos, I, C₀, hIC₀⟩ := hT_equi
  let pI : Seminorm ℂ 𝓢(ℝ, ℂ) := I.sup (schwartzSeminormFamily ℂ ℝ ℂ)
  obtain ⟨Iu, Cu, hICu⟩ := exists_finset_seminorm_bound u₀
  let J : Finset (ℕ × ℕ) := I ∪ Iu
  let q : Seminorm ℂ 𝓢(ℝ, ℂ) := J.sup (schwartzSeminormFamily ℂ ℝ ℂ)
  have hq_cont : Continuous ⇑q :=
    (schwartz_withSeminorms ℂ ℝ ℂ).finset_sups.continuous_seminorm J
  let B : ℝ := (C₀ : ℝ) + (Cu : ℝ) + 1
  have hB_pos : 0 < B := by positivity
  have hT_q : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ ψ : 𝓢(ℝ, ℂ), ‖T ε ψ‖ ≤ B * q ψ := fun ε hε ψ ↦ by
    have hIq : pI ψ ≤ q ψ := Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_left) ψ
    calc ‖T ε ψ‖ ≤ (C₀ : ℝ) * pI ψ := hIC₀ ε hε ψ
      _ ≤ (C₀ : ℝ) * q ψ := mul_le_mul_of_nonneg_left hIq C₀.coe_nonneg
      _ ≤ B * q ψ :=
          mul_le_mul_of_nonneg_right (by dsimp [B]; linarith [Cu.coe_nonneg]) (apply_nonneg _ _)
  have hu_q : ∀ ψ : 𝓢(ℝ, ℂ), ‖u₀ ψ‖ ≤ B * q ψ := fun ψ ↦ by
    have hIq : (Iu.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ ≤ q ψ :=
      Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_right) ψ
    calc ‖u₀ ψ‖ ≤ (Cu : ℝ) * (Iu.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := hICu ψ
      _ ≤ (Cu : ℝ) * q ψ := mul_le_mul_of_nonneg_left hIq Cu.coe_nonneg
      _ ≤ B * q ψ :=
          mul_le_mul_of_nonneg_right (by dsimp [B]; linarith [C₀.coe_nonneg]) (apply_nonneg _ _)
  let ψProd : ℝ × (ℝ × ℝ) → 𝓢(ℝ, ℂ) := fun z ↦
    modulateCLM (z.2.2 * b) (stockwellTestSchwartz g (z.1 * z.2.1) z.2.2)
  have hψProd_cont : ContinuousOn ψProd (univ ×ˢ ySpace) := by
    have hm_cont : Continuous (fun z : ℝ × (ℝ × ℝ) ↦ (z.1 * z.2.1, z.2.2)) :=
      (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)
    have hmaps : MapsTo (fun z : ℝ × (ℝ × ℝ) ↦ (z.1 * z.2.1, z.2.2)) (univ ×ˢ ySpace) ySpace :=
      fun z hz ↦ (mem_ySpace_iff _).mpr ((mem_ySpace_iff z.2).mp hz.2)
    have hst_cont : ContinuousOn
        (fun z : ℝ × (ℝ × ℝ) ↦ stockwellTestSchwartz g (z.1 * z.2.1) z.2.2) (univ ×ˢ ySpace) :=
      (continuousOn_stockwellTestSchwartz g).comp hm_cont.continuousOn hmaps
    exact continuous_modulateCLM_prod.comp_continuousOn
      (((continuous_snd.comp continuous_snd).mul continuous_const).continuousOn.prodMk hst_cont)
  let ψ₀ : ℝ × ℝ → 𝓢(ℝ, ℂ) := fun p ↦ modulateCLM (p.2 * b) (stockwellTestSchwartz g 0 p.2)
  have hψProd_zero (p : ℝ × ℝ) : ψProd (0, p) = ψ₀ p := by
    simp [ψProd, ψ₀]
  have hψ₀_cont : ContinuousOn ψ₀ ySpace := by
    refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦ ψProd (0, p))
      (hψProd_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousOn
        fun p hp ↦ ⟨mem_univ _, hp⟩)
      fun p _ ↦ (hψProd_zero p).symm
  have hy_open : IsOpen ySpace := by
    rw [show ySpace = {q : ℝ × ℝ | q.2 ≠ 0} from Set.ext mem_ySpace_iff]
    exact isClosed_singleton.isOpen_compl.preimage continuous_snd
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Pointwise convergence
    intro x ξ hξ
    have hΦ : Tendsto (fun ε : ℝ ↦ ψProd (ε, (x, ξ))) (𝓝[>] (0 : ℝ)) (𝓝 (ψ₀ (x, ξ))) := by
      have h0_mem : ((0 : ℝ), (x, ξ)) ∈ (univ : Set ℝ) ×ˢ ySpace :=
        ⟨mem_univ _, (mem_ySpace_iff (x, ξ)).mpr hξ⟩
      have huniv_open : IsOpen ((univ : Set ℝ) ×ˢ ySpace) := isOpen_univ.prod hy_open
      have hcont_at : ContinuousAt ψProd ((0 : ℝ), (x, ξ)) :=
        (hψProd_cont ((0 : ℝ), (x, ξ)) h0_mem).continuousAt (huniv_open.mem_nhds h0_mem)
      have ht : Tendsto (fun ε : ℝ ↦ (ε, (x, ξ))) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ), (x, ξ))) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
      rw [← hψProd_zero (x, ξ)]
      exact hcont_at.tendsto.comp ht
    simpa [ψProd, ψ₀] using tendsto_pairing_of_tendsto_zero hT_lim hΦ
  · -- 2. Uniform convergence on compact `K ⊆ ySpace`
    intro K hK_cpt hK_sub
    rw [Metric.tendstoUniformlyOn_iff]
    intro r hr_pos
    let δ₀ : ℝ := r / (4 * B)
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hcov_ex : ∀ p ∈ K, ∃ U ∈ 𝓝 p, ∀ y ∈ U, q (ψ₀ y - ψ₀ p) < δ₀ := fun p hp ↦ by
      have hcont_at : ContinuousAt ψ₀ p :=
        (hψ₀_cont p (hK_sub hp)).continuousAt (hy_open.mem_nhds (hK_sub hp))
      have hlim_sub : Tendsto (fun y ↦ q (ψ₀ y - ψ₀ p)) (𝓝 p) (𝓝 0) := by
        have hsub : Tendsto (fun y ↦ ψ₀ y - ψ₀ p) (𝓝 p) (𝓝 0) := by
          simpa using hcont_at.tendsto.sub_const (ψ₀ p)
        have hc : Tendsto ⇑q (𝓝 0) (𝓝 0) := by simpa using hq_cont.tendsto 0
        exact hc.comp hsub
      exact ⟨_, (tendsto_order.mp hlim_sub).2 δ₀ hδ₀_pos, fun y hy ↦ hy⟩
    choose U hU_nhds hU_bd using fun p : K ↦ hcov_ex p.1 p.2
    have hU_open : K ⊆ ⋃ p : K, interior (U p) := fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hU_nhds ⟨x, hx⟩)⟩
    obtain ⟨t_fin, ht_fin⟩ := hK_cpt.elim_finite_subcover
      (fun p : K ↦ interior (U p)) (fun _ ↦ isOpen_interior) hU_open
    have hcenters : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ t_fin, ‖T ε (ψ₀ p.1) - u₀ (ψ₀ p.1)‖ < r / 4 := by
      have hfin_ev : ∀ p : K, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖T ε (ψ₀ p.1) - u₀ (ψ₀ p.1)‖ < r / 4 :=
        fun p ↦ by
          simpa [dist_eq_norm] using
            Metric.tendsto_nhds.mp (hT_lim (ψ₀ p.1)) (r / 4) (by positivity)
      exact (t_fin.eventually_all.mpr fun p _ ↦ hfin_ev p)
    let qDiff : ℝ × (ℝ × ℝ) → ℝ := fun z ↦ q (ψProd z - ψ₀ z.2)
    have hqDiff_cont : ContinuousOn qDiff (Icc (0 : ℝ) 1 ×ˢ K) := by
      have hsub_set : Icc (0 : ℝ) 1 ×ˢ K ⊆ univ ×ˢ ySpace :=
        Set.prod_mono (subset_univ _) hK_sub
      have h1 : ContinuousOn ψProd (Icc (0 : ℝ) 1 ×ˢ K) := hψProd_cont.mono hsub_set
      have h2 : ContinuousOn (fun z : ℝ × (ℝ × ℝ) ↦ ψ₀ z.2) (Icc (0 : ℝ) 1 ×ˢ K) :=
        hψ₀_cont.comp continuous_snd.continuousOn (fun _ hz ↦ hK_sub hz.2)
      exact hq_cont.continuousOn.comp (h1.sub h2) (fun _ _ ↦ mem_univ _)
    have hqDiff_uc : UniformContinuousOn qDiff (Icc (0 : ℝ) 1 ×ˢ K) :=
      (isCompact_Icc.prod hK_cpt).uniformContinuousOn_of_continuous hqDiff_cont
    obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hqDiff_uc δ₀ hδ₀_pos
    let ε₁ : ℝ := min (min ε₀ 1) δ_uc
    have hε₁_pos : 0 < ε₁ := lt_min (lt_min hε₀_pos one_pos) hδ_uc_pos
    filter_upwards [hcenters, Ioo_mem_nhdsGT hε₁_pos] with ε hct ⟨hε_pos, hε_lt⟩ y hy
    have hε_ε₀ : ε ∈ Ioo (0 : ℝ) ε₀ :=
      ⟨hε_pos, hε_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hε_Icc : ε ∈ Icc (0 : ℝ) 1 :=
      ⟨hε_pos.le, (hε_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le⟩
    have hq_mod : q (ψProd (ε, y) - ψ₀ y) < δ₀ := by
      have hdist : dist (ε, y) ((0 : ℝ), y) < δ_uc := by
        have hlt : ε < δ_uc := hε_lt.trans_le (min_le_right _ _)
        simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos hε_pos] using ⟨hlt, hδ_uc_pos⟩
      have huc := hδ_uc (ε, y) ⟨hε_Icc, hy⟩ ((0 : ℝ), y) ⟨⟨le_rfl, zero_le_one⟩, hy⟩ hdist
      have hzero : qDiff ((0 : ℝ), y) = 0 := by simp [qDiff, ψ₀, ψProd]
      have hnn : 0 ≤ qDiff (ε, y) := apply_nonneg q _
      simpa only [qDiff, hzero, Real.dist_eq, sub_zero, abs_of_nonneg hnn] using huc
    have hcov_y := ht_fin hy
    simp only [mem_iUnion, exists_prop] at hcov_y
    obtain ⟨p, hp_fin, hp_int⟩ := hcov_y
    have hq_cov : q (ψ₀ y - ψ₀ p.1) < δ₀ := hU_bd p y (interior_subset hp_int)
    have hB_eq : B * δ₀ = r / 4 := by dsimp [δ₀]; field_simp [hB_pos.ne']
    have hdiff : u₀ (ψ₀ y) - T ε (ψProd (ε, y)) =
        (u₀ (ψ₀ y - ψ₀ p.1) + (u₀ (ψ₀ p.1) - T ε (ψ₀ p.1))) +
          (T ε (ψ₀ p.1 - ψ₀ y) + T ε (ψ₀ y - ψProd (ε, y))) := by
      rw [map_sub, map_sub, map_sub]
      abel
    rw [dist_eq_norm]
    change ‖u₀ (ψ₀ y) - T ε (ψProd (ε, y))‖ < r
    rw [hdiff]
    have h1 : ‖u₀ (ψ₀ y - ψ₀ p.1)‖ < r / 4 :=
      (hu_q _).trans_lt ((mul_lt_mul_of_pos_left hq_cov hB_pos).trans_eq hB_eq)
    have h2 : ‖u₀ (ψ₀ p.1) - T ε (ψ₀ p.1)‖ < r / 4 := by
      rw [norm_sub_rev]
      exact hct p hp_fin
    have h3 : ‖T ε (ψ₀ p.1 - ψ₀ y)‖ < r / 4 := (hT_q ε hε_ε₀ _).trans_lt <| by
      rw [← neg_sub (ψ₀ y) (ψ₀ p.1), map_neg_eq_map]
      exact (mul_lt_mul_of_pos_left hq_cov hB_pos).trans_eq hB_eq
    have h4 : ‖T ε (ψ₀ y - ψProd (ε, y))‖ < r / 4 := (hT_q ε hε_ε₀ _).trans_lt <| by
      rw [← neg_sub (ψProd (ε, y)) (ψ₀ y), map_neg_eq_map]
      exact (mul_lt_mul_of_pos_left hq_mod hB_pos).trans_eq hB_eq
    refine (norm_add_le _ _).trans_lt
      ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_lt (by linarith))
  · -- 3. Eventual uniform polynomial `(x, ξ)` bound on `ySpace`
    let kJ : ℕ := J.sup Prod.fst
    let nJ : ℕ := J.sup Prod.snd
    let IJ : Finset (ℕ × ℕ) := Finset.Iic (kJ, nJ)
    choose a_m b_m d_m C_m hC_m0 hC_m using fun m : ℕ × ℕ ↦
      stockwellTestSchwartz_seminorm_bound g m.1 m.2
    let r : ℕ := IJ.sup a_m
    let s_b : ℕ := IJ.sup b_m
    let s_d : ℕ := IJ.sup d_m
    let C_g : ℝ := ∑ m ∈ IJ, C_m m
    have hC_g0 : 0 ≤ C_g := Finset.sum_nonneg fun m _ ↦ hC_m0 m
    let C_tot : ℝ := B * (2 ^ nJ : ℝ) * ((1 + |b|) * 2) ^ nJ * C_g *
      (2 ^ s_b) * (2 ^ s_d)
    let ε_bd : ℝ := min ε₀ 1
    have hε_bd_pos : 0 < ε_bd := lt_min hε₀_pos one_pos
    refine ⟨Ioo (0 : ℝ) ε_bd, Ioo_mem_nhdsGT hε_bd_pos, r, nJ + s_b + s_d, C_tot, by positivity,
      fun ε hε x ξ hξ ↦ ?_⟩
    have hε_ε₀ : ε ∈ Ioo (0 : ℝ) ε₀ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hε_le1 : ε ≤ 1 := (hε.2.trans_le (min_le_right _ _)).le
    have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
    have hsum_ge2 : (2 : ℝ) ≤ |ξ| + |ξ|⁻¹ := by
      have hsq : 0 ≤ (|ξ| - 1) ^ 2 := sq_nonneg _
      have hmul : 2 * |ξ| ≤ |ξ| ^ 2 + 1 := by linarith
      rw [← le_div_iff₀ hξ_pos] at hmul
      calc (2 : ℝ) ≤ (|ξ| ^ 2 + 1) / |ξ| := hmul
        _ = |ξ| + |ξ|⁻¹ := by field_simp [hξ_pos.ne']
    have hsum_ge1 : (1 : ℝ) ≤ |ξ| + |ξ|⁻¹ := by linarith
    have hxi1 : 1 + |ξ| ≤ 2 * (|ξ| + |ξ|⁻¹) := by linarith [abs_nonneg ξ, inv_nonneg.mpr hξ_pos.le]
    have hxi2 : 1 + |ξ|⁻¹ ≤ 2 * (|ξ| + |ξ|⁻¹) := by
      linarith [abs_nonneg ξ, inv_nonneg.mpr hξ_pos.le]
    have hx_le : 1 + |ε * x| ≤ 1 + |x| := by
      rw [abs_mul, abs_of_pos hε.1]
      nlinarith [abs_nonneg x]
    have hq_bd : q (modulateCLM (ξ * b) (stockwellTestSchwartz g (ε * x) ξ)) ≤
        (2 ^ nJ : ℝ) * ((1 + |b|) * 2) ^ nJ * C_g * (2 ^ s_b) * (2 ^ s_d) *
          (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (nJ + s_b + s_d) := by
      refine Seminorm.finset_sup_apply_le (by positivity) fun m hm ↦ ?_
      rcases m with ⟨k, n⟩
      have hk : k ≤ kJ := Finset.le_sup (f := Prod.fst) hm
      have hn : n ≤ nJ := Finset.le_sup (f := Prod.snd) hm
      rw [SchwartzMap.schwartzSeminormFamily_apply]
      have hmod := seminorm_modulateCLM_le k n (ξ * b) (stockwellTestSchwartz g (ε * x) ξ)
      have hxb_pow : (1 + |ξ * b|) ^ n ≤
          ((1 + |b|) * 2) ^ nJ * (|ξ| + |ξ|⁻¹) ^ nJ := by
        have h1 : 1 + |ξ * b| ≤ (1 + |b|) * 2 * (|ξ| + |ξ|⁻¹) := by
          rw [abs_mul]
          have h2 : 1 + |ξ| * |b| ≤ (1 + |b|) * (1 + |ξ|) := by
            nlinarith [hξ_pos, abs_nonneg b]
          calc 1 + |ξ| * |b| ≤ (1 + |b|) * (1 + |ξ|) := h2
            _ ≤ (1 + |b|) * (2 * (|ξ| + |ξ|⁻¹)) := by gcongr
            _ = (1 + |b|) * 2 * (|ξ| + |ξ|⁻¹) := by ring
        have hbase : 1 ≤ (1 + |b|) * 2 * (|ξ| + |ξ|⁻¹) := by nlinarith [abs_nonneg b]
        calc (1 + |ξ * b|) ^ n
            ≤ ((1 + |b|) * 2 * (|ξ| + |ξ|⁻¹)) ^ n := pow_le_pow_left₀ (by positivity) h1 n
          _ ≤ ((1 + |b|) * 2 * (|ξ| + |ξ|⁻¹)) ^ nJ := pow_le_pow_right₀ hbase hn
          _ = ((1 + |b|) * 2) ^ nJ * (|ξ| + |ξ|⁻¹) ^ nJ := mul_pow _ _ _
      have hsup_st : (Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ)
            (stockwellTestSchwartz g (ε * x) ξ) ≤
          C_g * (2 ^ s_b) * (2 ^ s_d) * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (s_b + s_d) := by
        refine Seminorm.finset_sup_apply_le (by positivity) fun m' hm' ↦ ?_
        rw [Finset.mem_Iic, Prod.mk_le_mk] at hm'
        have hm'_IJ : m' ∈ IJ := Finset.mem_Iic.mpr ⟨hm'.1.trans hk, hm'.2.trans hn⟩
        rw [SchwartzMap.schwartzSeminormFamily_apply]
        have hst : SchwartzMap.seminorm ℂ m'.1 m'.2 (stockwellTestSchwartz g (ε * x) ξ) ≤
            C_m m' * (1 + |ε * x|) ^ a_m m' * (1 + |ξ|) ^ b_m m' * (1 + |ξ|⁻¹) ^ d_m m' :=
          hC_m m' (ε * x) ξ hξ
        have hCm_le : C_m m' ≤ C_g := Finset.single_le_sum (fun m _ ↦ hC_m0 m) hm'_IJ
        have ham_le : a_m m' ≤ r := Finset.le_sup (f := a_m) hm'_IJ
        have hbm_le : b_m m' ≤ s_b := Finset.le_sup (f := b_m) hm'_IJ
        have hdm_le : d_m m' ≤ s_d := Finset.le_sup (f := d_m) hm'_IJ
        have hx_pow : (1 + |ε * x|) ^ a_m m' ≤ (1 + |x|) ^ r :=
          (pow_le_pow_left₀ (by positivity) hx_le _).trans
            (pow_le_pow_right₀ (by linarith [abs_nonneg x]) ham_le)
        have hb_le : (1 + |ξ|) ^ b_m m' ≤ (2 ^ s_b) * (|ξ| + |ξ|⁻¹) ^ s_b := by
          have hbase : 1 ≤ 2 * (|ξ| + |ξ|⁻¹) := by linarith
          calc (1 + |ξ|) ^ b_m m'
              ≤ (2 * (|ξ| + |ξ|⁻¹)) ^ b_m m' := pow_le_pow_left₀ (by positivity) hxi1 _
            _ ≤ (2 * (|ξ| + |ξ|⁻¹)) ^ s_b := pow_le_pow_right₀ hbase hbm_le
            _ = (2 ^ s_b) * (|ξ| + |ξ|⁻¹) ^ s_b := mul_pow _ _ _
        have hd_le : (1 + |ξ|⁻¹) ^ d_m m' ≤ (2 ^ s_d) * (|ξ| + |ξ|⁻¹) ^ s_d := by
          have hbase : 1 ≤ 2 * (|ξ| + |ξ|⁻¹) := by linarith
          calc (1 + |ξ|⁻¹) ^ d_m m'
              ≤ (2 * (|ξ| + |ξ|⁻¹)) ^ d_m m' := pow_le_pow_left₀ (by positivity) hxi2 _
            _ ≤ (2 * (|ξ| + |ξ|⁻¹)) ^ s_d := pow_le_pow_right₀ hbase hdm_le
            _ = (2 ^ s_d) * (|ξ| + |ξ|⁻¹) ^ s_d := mul_pow _ _ _
        calc SchwartzMap.seminorm ℂ m'.1 m'.2 (stockwellTestSchwartz g (ε * x) ξ)
            ≤ C_m m' * (1 + |ε * x|) ^ a_m m' * (1 + |ξ|) ^ b_m m' * (1 + |ξ|⁻¹) ^ d_m m' := hst
          _ ≤ C_g * (1 + |x|) ^ r * ((2 ^ s_b) * (|ξ| + |ξ|⁻¹) ^ s_b) *
                ((2 ^ s_d) * (|ξ| + |ξ|⁻¹) ^ s_d) := by gcongr
          _ = C_g * (2 ^ s_b) * (2 ^ s_d) * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (s_b + s_d) := by
                rw [pow_add]; ring
      have h2n : (2 ^ n : ℝ) ≤ 2 ^ nJ := pow_le_pow_right₀ (by norm_num) hn
      calc SchwartzMap.seminorm ℂ k n (modulateCLM (ξ * b) (stockwellTestSchwartz g (ε * x) ξ))
          ≤ (2 ^ n : ℝ) * (1 + |ξ * b|) ^ n *
              (Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ)
                (stockwellTestSchwartz g (ε * x) ξ) := hmod
        _ ≤ (2 ^ nJ : ℝ) * (((1 + |b|) * 2) ^ nJ * (|ξ| + |ξ|⁻¹) ^ nJ) *
              (C_g * (2 ^ s_b) * (2 ^ s_d) * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (s_b + s_d)) := by
              gcongr
        _ = (2 ^ nJ : ℝ) * ((1 + |b|) * 2) ^ nJ * C_g * (2 ^ s_b) * (2 ^ s_d) *
              (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (nJ + s_b + s_d) := by
              rw [show nJ + s_b + s_d = nJ + (s_b + s_d) by omega, pow_add]; ring
    exact (hT_q ε hε_ε₀ _).trans ((mul_le_mul_of_nonneg_left hq_bd hB_pos.le).trans_eq (by
      dsimp [C_tot]; ring))

/-! ### 3. Repaired Theorem 4.8 (`\label{te5}`, lines 458–483) -/

/-- `AEStronglyMeasurable` on `ℝ × ℝ` for
`p ↦ c * exp(-i c₁ (p.2 / ε)² / 2) * frstDist α g f (ε² * p.1) (p.2 / ε)` whenever `ε ≠ 0` and
`Real.sin α ≠ 0`. -/
theorem aestronglyMeasurable_frstDist_sq_div {α : ℝ} (hsin : Real.sin α ≠ 0) (c : ℂ)
    (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) {ε : ℝ} (hε : ε ≠ 0) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      c * Complex.exp (-Complex.I * ((frftCot α * (p.2 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (ε ^ 2 * p.1) (p.2 / ε)) volume := by
  have heq : (fun p : ℝ × ℝ ↦
      c * Complex.exp (-Complex.I * ((frftCot α * (ε⁻¹ * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (ε ^ 2 * p.1) (ε⁻¹ * p.2)) =
      fun p : ℝ × ℝ ↦
        c * Complex.exp (-Complex.I * ((frftCot α * (p.2 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε ^ 2 * p.1) (p.2 / ε) := by
    ext p
    simp [div_eq_mul_inv, mul_comm]
  rw [← heq]
  exact aestronglyMeasurable_frstDist_scaled hsin c g f (ε ^ 2) (inv_ne_zero hε)

/-- **Repaired Theorem 4.8 (`\label{te5}`, lines 458–483)** on `𝓢'(ℝ, ℂ)`:
for any `α : ℝ` with `Real.sin α ≠ 0` (generalizing `(2kπ, (2k+1)π)` to all non-degenerate
angles where `frftKernel` coincides with `\eqref{kernel}`), `g : 𝓢(ℝ, ℂ)`, and
`f, u : 𝓢'(ℝ, ℂ)` with `HasQuasiasymptoticAtZero f u 0 m L`, the normalized parabolic-scaled FRST
`(ε^m L(ε))⁻¹ exp(-i c₁ (ξ/ε)² / 2) S_g^α f(ε² x, ξ / ε)` converges as `ε → 0⁺` to
`(1 - i c₁)^{1/2} S_g(M_{ξ(1 - c₂)} u)(0, ξ)` in the four-part `HasYKernelConvergence` sense
(pointwise, compact-uniform, polynomial `(1 + |x|)^r (|ξ| + |ξ|⁻¹)^s` bound on `ySpace`, and
weakly in `𝓢'(𝕐)`). (Counterexample 6 shows this fails on `𝓢₀'(ℝ)`.) -/
theorem frst_sq_div_abelian_atZero {α : ℝ} (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L) :
    HasYKernelConvergence
      (fun ε p ↦
        if ε = 0 then 0
        else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (p.2 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε ^ 2 * p.1) (p.2 / ε))
      (fun p ↦
        (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
          stockwellDist g (distModulate (p.2 * (1 - frftCsc α)) u) 0 p.2)
      (𝓝[>] (0 : ℝ)) := by
  let c₁ : ℝ := frftCot α
  let c₀ : ℂ := (1 - Complex.I * (c₁ : ℂ)) ^ (1 / 2 : ℂ)
  let T : ℝ → 𝓢'(ℝ, ℂ) := fun ε ↦
    TemperedDistribution.smulLeftCLM ℂ (chirpFun (c₁ * ε ^ 2)) (scaledDistAtZero f m L ε)
  obtain ⟨_, hlim⟩ := (hasQuasiasymptoticAtZero_iff f u 0 m L).mp hf
  have hshift0 : distShift 0 f = f := by ext φ; simp
  have hf' : ∀ ψ : 𝓢(ℝ, ℂ),
      Tendsto (fun ε : ℝ ↦ scaledDistAtZero f m L ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 (u ψ)) := by
    intro ψ
    refine (hlim ψ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [hε.ne', hshift0]
  have hT_lim : ∀ ψ : 𝓢(ℝ, ℂ), Tendsto (fun ε ↦ T ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 (u ψ)) :=
    lemma_2_1_forward f m L c₁ hf'
  have hT_equi : ∃ ε₀ > 0, ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ ψ : 𝓢(ℝ, ℂ),
      ‖T ε ψ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
    obtain ⟨ε₀, hε₀_pos, _, I, C, hIC⟩ :=
      exists_pos_finset_seminorm_bound_of_tendsto_zero (fun ψ ↦ ⟨u ψ, hT_lim ψ⟩)
    exact ⟨ε₀, hε₀_pos, I, C, hIC⟩
  obtain ⟨h_pt, h_unif, h_bd⟩ := abelian_stockwell_shift_kernel_family (1 - frftCsc α) g hT_lim
    hT_equi
  let F : ℝ → ℝ × ℝ → ℂ := fun ε p ↦
    if ε = 0 then 0
    else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((frftCot α * (p.2 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
      frstDist α g f (ε ^ 2 * p.1) (p.2 / ε)
  let F_lim : ℝ × ℝ → ℂ := fun p ↦
    c₀ * stockwellDist g (distModulate (p.2 * (1 - frftCsc α)) u) 0 p.2
  have hF_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ξ : ℝ, ξ ≠ 0 →
      F ε (x, ξ) =
        c₀ * T ε (modulateCLM (ξ * (1 - frftCsc α)) (stockwellTestSchwartz g (ε * x) ξ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x ξ _hξ
    simp only [F, hε.ne', ↓reduceIte, T, c₀, c₁, TemperedDistribution.smulLeftCLM_apply_apply,
      scaledDistAtZero_apply_of_ne_zero f m L hε.ne', Complex.ofReal_inv]
    rw [mul_assoc, frstDist_sq_div_eq_stockwell_pairing hsin g f x ξ hε,
      TemperedDistribution.smulLeftCLM_apply_apply]
    ring
  have hFlim_eq : ∀ p : ℝ × ℝ,
      F_lim p = c₀ * u (modulateCLM (p.2 * (1 - frftCsc α)) (stockwellTestSchwartz g 0 p.2)) :=
    fun p ↦ by simp [F_lim, stockwellDist_def, distModulate_apply]
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine (aestronglyMeasurable_frstDist_sq_div hsin (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ)
      g f hε.ne').congr (.of_forall fun p ↦ ?_)
    simp [F, hε.ne']
  have h1 : ∀ x ξ : ℝ, ξ ≠ 0 → Tendsto (fun ε ↦ F ε (x, ξ)) (𝓝[>] (0 : ℝ)) (𝓝 (F_lim (x, ξ))) :=
    fun x ξ hξ ↦ by
      rw [hFlim_eq (x, ξ)]
      refine (tendsto_const_nhds.mul (h_pt x ξ hξ)).congr' ?_
      filter_upwards [hF_eq] with ε hε
      exact (hε x ξ hξ).symm
  have h2 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ ySpace →
      TendstoUniformlyOn F F_lim (𝓝[>] (0 : ℝ)) K := by
    intro K hK_cpt hK_sub
    rw [Metric.tendstoUniformlyOn_iff]
    intro r hr_pos
    have hr_div : 0 < r / (‖c₀‖ + 1) := div_pos hr_pos (by positivity)
    have hunif := Metric.tendstoUniformlyOn_iff.mp (h_unif K hK_cpt hK_sub) _ hr_div
    filter_upwards [hunif, hF_eq] with ε hε_unif hε_eq p hp
    have hp0 : p.2 ≠ 0 := (mem_ySpace_iff p).mp (hK_sub hp)
    rw [dist_eq_norm, norm_sub_rev, hε_eq p.1 p.2 hp0, hFlim_eq p, ← mul_sub, norm_mul]
    have h1' := hε_unif p hp
    rw [dist_eq_norm, norm_sub_rev] at h1'
    calc ‖c₀‖ * ‖T ε (modulateCLM (p.2 * (1 - frftCsc α)) (stockwellTestSchwartz g (ε * p.1) p.2))
            - u (modulateCLM (p.2 * (1 - frftCsc α)) (stockwellTestSchwartz g 0 p.2))‖
        ≤ (‖c₀‖ + 1) * ‖T ε _ - u _‖ := by gcongr; linarith
      _ < (‖c₀‖ + 1) * (r / (‖c₀‖ + 1)) := by gcongr
      _ = r := by field_simp [(by positivity : ‖c₀‖ + 1 ≠ 0)]
  have h3 : ∃ S ∈ 𝓝[>] (0 : ℝ), ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ ε ∈ S, ∀ x ξ : ℝ, ξ ≠ 0 →
        ‖F ε (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by
    obtain ⟨S, hS, r, s, C, hC, hS_bd⟩ := h_bd
    refine ⟨S ∩ {ε | ∀ x ξ : ℝ, ξ ≠ 0 → F ε (x, ξ) = c₀ *
        T ε (modulateCLM (ξ * (1 - frftCsc α)) (stockwellTestSchwartz g (ε * x) ξ))},
      Filter.inter_mem hS hF_eq, r, s, ‖c₀‖ * C, by positivity, fun ε ⟨hεS, hε_eq⟩ x ξ hξ ↦ ?_⟩
    rw [hε_eq x ξ hξ, norm_mul]
    calc ‖c₀‖ * ‖T ε _‖ ≤ ‖c₀‖ * (C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) :=
          mul_le_mul_of_nonneg_left (hS_bd ε hεS x ξ hξ) (norm_nonneg _)
      _ = (‖c₀‖ * C) * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by ring
  rw [hasYKernelConvergence_iff]
  exact ⟨h1, h2, h3, fun Φ ↦ tendsto_schwartzY_integral_of_abelian hF_meas h1 h3 Φ⟩

/-- **Repaired Theorem 4.8 (`\label{te5}`, weak `𝓢₊'(𝕐)` convergence)**:
for every `Φ : schwartzYPlusSubmodule`, `α : ℝ` with `Real.sin α ≠ 0`, `g : 𝓢(ℝ, ℂ)`, and
`HasQuasiasymptoticAtZero f u 0 m L`,
`∫ p, Φ p * ((ε^m L(ε))⁻¹ exp(-i c₁ (p.2 / ε)² / 2) S_g^α f(ε² p.1, p.2 / ε))`
converges as `ε → 0⁺` to
`∫ p, Φ p * (if 0 < p.2 then C_α √p.2 W_g(M_{-p.2 c₂} u)(0, p.2⁻¹) else 0)`. -/
theorem frst_sq_div_abelian_atZero_yPlus {α : ℝ} (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L)
    (Φ : schwartzYPlusSubmodule) :
    Tendsto
      (fun ε : ℝ ↦
        ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p *
          (if ε = 0 then 0
           else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
             Complex.exp (-Complex.I * ((frftCot α * (p.2 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
             frstDist α g f (ε ^ 2 * p.1) (p.2 / ε)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p *
        (if 0 < p.2 then
           frftConst α * ((Real.sqrt p.2 : ℝ) : ℂ) *
             waveletDist g (distModulate (-p.2 * frftCsc α) u) 0 p.2⁻¹
         else 0))) := by
  have hY := ((hasYKernelConvergence_iff _ _ _).mp
    (frst_sq_div_abelian_atZero hsin g hf)).2.2.2 (schwartzYPlusToYCLM Φ)
  simp only [schwartzYPlusToYCLM_apply_coe] at hY
  have hlim_eq :
      (∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p *
        ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
          stockwellDist g (distModulate (p.2 * (1 - frftCsc α)) u) 0 p.2)) =
      ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p *
        (if 0 < p.2 then
           frftConst α * ((Real.sqrt p.2 : ℝ) : ℂ) *
             waveletDist g (distModulate (-p.2 * frftCsc α) u) 0 p.2⁻¹
         else 0) := by
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    by_cases hp : 0 < p.2
    · simp only [hp, ↓reduceIte]
      rw [stockwellDist_modulate_zero_eq_waveletDist hsin g u hp]
    · have hmem : (Φ : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 ≤ 0} := by
        rw [← schwartzYPlusSubmodule_def]; exact Φ.2
      have h0 := SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem (not_lt.mp hp)
      simp [hp, h0]
  exact hlim_eq ▸ hY

/-- **Repaired Theorem 4.8 (`\label{te5}`, half-plane wavelet form)**:
pointwise and compact-uniform convergence on `halfPlane` (`ℝ × ℝ⁺`) directly to
`C_α √ξ * W_g (M_{-ξ c₂} u)(0, 1 / ξ)` whenever `Real.sin α ≠ 0`. -/
theorem frst_sq_div_abelian_atZero_wavelet {α : ℝ} (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L) :
    (∀ x ξ : ℝ, 0 < ξ →
      Tendsto
        (fun ε : ℝ ↦
          if ε = 0 then 0
          else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
            frstDist α g f (ε ^ 2 * x) (ξ / ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 (frftConst α * ((Real.sqrt ξ : ℝ) : ℂ) *
          waveletDist g (distModulate (-ξ * frftCsc α) u) 0 ξ⁻¹))) ∧
    (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ halfPlane →
      TendstoUniformlyOn
        (fun ε p ↦
          if ε = 0 then 0
          else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((frftCot α * (p.2 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
            frstDist α g f (ε ^ 2 * p.1) (p.2 / ε))
        (fun p ↦
          frftConst α * ((Real.sqrt p.2 : ℝ) : ℂ) *
            waveletDist g (distModulate (-p.2 * frftCsc α) u) 0 p.2⁻¹)
        (𝓝[>] (0 : ℝ)) K) := by
  have hY := (hasYKernelConvergence_iff _ _ _).mp (frst_sq_div_abelian_atZero hsin g hf)
  refine ⟨fun x ξ hξ ↦ ?_, fun K hK_cpt hK_sub ↦ ?_⟩
  · simpa only [stockwellDist_modulate_zero_eq_waveletDist hsin g u hξ] using hY.1 x ξ hξ.ne'
  · have hK_y : K ⊆ ySpace := fun p hp ↦
      (mem_ySpace_iff p).mpr ((mem_halfPlane_iff p).mp (hK_sub hp)).ne'
    refine (hY.2.1 K hK_cpt hK_y).congr_right fun p hp ↦ ?_
    exact stockwellDist_modulate_zero_eq_waveletDist hsin g u
      ((mem_halfPlane_iff p).mp (hK_sub hp))

/-- Classical Stockwell special case (`α = π / 2`, `c₁ = 0`, `c₂ = 1`, `C_{π/2} = (2π)^{-1/2}`)
of Repaired Theorem 4.8, both in `HasYKernelConvergence` and half-plane wavelet
form. -/
theorem frst_sq_div_abelian_atZero_pi_div_two (g : 𝓢(ℝ, ℂ)) {f u : 𝓢'(ℝ, ℂ)} {m : ℝ}
    {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L) :
    HasYKernelConvergence
      (fun ε p ↦
        if ε = 0 then 0
        else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) * stockwellDist g f (ε ^ 2 * p.1) (p.2 / ε))
      (fun p ↦ stockwellDist g u 0 p.2)
      (𝓝[>] (0 : ℝ)) ∧
    (∀ x ξ : ℝ, 0 < ξ →
      Tendsto
        (fun ε : ℝ ↦
          if ε = 0 then 0
          else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) * stockwellDist g f (ε ^ 2 * x) (ξ / ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ((Real.sqrt ξ : ℝ) : ℂ) *
          waveletDist g (distModulate (-ξ) u) 0 ξ⁻¹))) := by
  have hcot : frftCot (Real.pi / 2) = 0 := by
    simp [frftCot_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hcsc : frftCsc (Real.pi / 2) = 1 := by simp [frftCsc_def, Real.sin_pi_div_two]
  have hmod0 : distModulate (0 : ℝ) u = u := by
    ext ψ; simp [distModulate_apply]
  refine ⟨?_, ?_⟩
  · simpa [hcot, hcsc, frstDist_pi_div_two, hmod0] using
      frst_sq_div_abelian_atZero (by simp : Real.sin (Real.pi / 2) ≠ 0) g hf
  · intro x ξ hξ
    have hw := (frst_sq_div_abelian_atZero_wavelet
      (by simp : Real.sin (Real.pi / 2) ≠ 0) g hf).1 x ξ hξ
    simpa [hcot, hcsc, frftConst_pi_div_two, frstDist_pi_div_two] using hw

end Papers.arxiv_2509_17909
