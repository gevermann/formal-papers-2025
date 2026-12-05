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

public import Papers.arxiv_2509_17909.WaveletStockwellRelation
public import Papers.arxiv_2509_17909.FractionalStockwellLizorkinAsymptotics

/-!
# Half-Plane Lizorkin and Tempered Abelian Asymptotics for the FRWT (Theorem 4.7)

This module formalizes Repaired Theorem 4.7 (`\label{te4}`, lines 445–457) of Section 4.2
(*Abelian results for the FRWT*) of Snježana Maksimović, *Asymptotic results for the distributional
fractional Stockwell and fractional wavelet transforms* (`arXiv:2509.17909v1`) under standard Lean
axioms, proving full four-part `HasYPlusKernelConvergence` (pointwise on `halfPlane`,
compact-uniform on `K ⊆ halfPlane`, eventual uniform polynomial `(1 + |x|)^r (|ξ| + |ξ|⁻¹)^s`
bound on `halfPlane`, and weak `SchwartzYPlusDual` convergence against every
`Φ : schwartzYPlusSubmodule`):

1. **Lizorkin Theorem 4.7**: for `f : 𝓢'(ℝ, ℂ)` with
   `HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L`, measurable
   `L`, and `g : SchwartzMap.lizorkinSubmodule ℝ`, we prove
   `frwt_lizorkin_asymptotic_atZero_dilate_modulateCLM_of_sin_ne_zero` (`Real.sin α ≠ 0`),
   `frwt_lizorkin_asymptotic_atZero_dilate_modulateCLM` (`0 < Real.sin α`, limit
   `c₂^{-(m+1/2)} u (waveletTestLizorkin g (x c₂) (c₂ / ξ))` without the extraneous
   `exp(i x ξ (c₂ - 1))` factor of Counterexample 8),
   `frwt_lizorkin_asymptotic_atZero_dilate_modulateCLM_eq_waveletDist` (equivalence with any
   tempered representative `U` satisfying `toLizorkin U = u`), and the classical `α = π / 2` case.
2. **Tempered Theorem 4.7**: for arbitrary `g : 𝓢(ℝ, ℂ)` and `f, u : 𝓢'(ℝ, ℂ)`
   with `HasQuasiasymptoticAtZero f u 0 m L` (no measurability on `L` needed), we prove
   `frwt_asymptotic_atZero_dilate_modulateCLM` (`0 < Real.sin α`, limit
   `c₂^{-(m+1/2)} W_g u (x c₂, c₂ / ξ)`),
   `frwt_asymptotic_atZero_dilate_modulateCLM_of_sin_ne_zero` (`Real.sin α ≠ 0`), and
   `frwt_asymptotic_atZero_dilate_modulateCLM_pi_div_two` (`α = π / 2`).

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 4.2 (Theorem 4.7 `\label{te4}`, lines 445–457).

## Formalization Notes

* `Counterexample 8` (`erratum_te4_counterexample` in
  `Papers/arxiv_2509_17909/ErrataAsymptotics.lean`) refutes the extraneous `exp(i x ξ (c₂ - 1))`
  factor on the RHS of Theorem 4.7 at `α = π / 4`, `f = u = delta 0`, `x = ξ = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### 1. `waveletTestLizorkin` and half-plane kernel bounds -/

private lemma isOpen_halfPlane : IsOpen halfPlane := by
  rw [show halfPlane = (fun p : ℝ × ℝ ↦ p.2) ⁻¹' Ioi 0 from Set.ext mem_halfPlane_iff]
  exact isOpen_Ioi.preimage continuous_snd

private lemma halfPlane_subset_ySpace : halfPlane ⊆ ySpace := fun p hp ↦
  (mem_ySpace_iff p).mpr ((mem_halfPlane_iff p).mp hp).ne'

/-- Lizorkin wavelet test function `t ↦ ξ^{-1/2} conj(g((t - x) / ξ))` in
`SchwartzMap.lizorkinSubmodule ℝ` (defined to be `0` for `ξ ≤ 0`). -/
def waveletTestLizorkin (g : SchwartzMap.lizorkinSubmodule ℝ) (x ξ : ℝ) :
    SchwartzMap.lizorkinSubmodule ℝ :=
  if hξ : 0 < ξ then
    ⟨(((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) •
        SchwartzMap.compSubConstCLM ℂ x
          (dilateCLM ξ⁻¹ (inv_ne_zero hξ.ne') (conjSchwartz (g : 𝓢(ℝ, ℂ)))),
      (SchwartzMap.lizorkinSubmodule ℝ).smul_mem _
        (compSubConstCLM_mem_lizorkinSubmodule x
          (dilateCLM_mem_lizorkinSubmodule (inv_ne_zero hξ.ne')
            (conjSchwartz_mem_lizorkinSubmodule g.2)))⟩
  else 0

theorem waveletTestLizorkin_def (g : SchwartzMap.lizorkinSubmodule ℝ) (x ξ : ℝ) :
    waveletTestLizorkin g x ξ =
      if hξ : 0 < ξ then
        ⟨(((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) •
            SchwartzMap.compSubConstCLM ℂ x
              (dilateCLM ξ⁻¹ (inv_ne_zero hξ.ne') (conjSchwartz (g : 𝓢(ℝ, ℂ)))),
          (SchwartzMap.lizorkinSubmodule ℝ).smul_mem _
            (compSubConstCLM_mem_lizorkinSubmodule x
              (dilateCLM_mem_lizorkinSubmodule (inv_ne_zero hξ.ne')
                (conjSchwartz_mem_lizorkinSubmodule g.2)))⟩
      else 0 := by rfl

@[simp]
theorem waveletTestLizorkin_zero_of_nonpos (g : SchwartzMap.lizorkinSubmodule ℝ) (x : ℝ) {ξ : ℝ}
    (hξ : ξ ≤ 0) : waveletTestLizorkin g x ξ = 0 := by
  simp [waveletTestLizorkin, not_lt.mpr hξ]

theorem waveletTestLizorkin_coe_eq_of_pos (g : SchwartzMap.lizorkinSubmodule ℝ) (x : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    (waveletTestLizorkin g x ξ : 𝓢(ℝ, ℂ)) = waveletTestSchwartz (g : 𝓢(ℝ, ℂ)) x ξ := by
  ext t
  simp only [waveletTestLizorkin, hξ, ↓reduceDIte, smul_apply, smul_eq_mul,
    SchwartzMap.compSubConstCLM_apply, dilateCLM_apply, dilateFun_apply, conjSchwartz_apply,
    waveletTestSchwartz_apply_of_pos _ x hξ t, div_eq_inv_mul]

theorem waveletTestLizorkin_inv_coe_eq_smul_stockwell (g : SchwartzMap.lizorkinSubmodule ℝ)
    (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    (waveletTestLizorkin g x ξ⁻¹ : 𝓢(ℝ, ℂ)) =
      (((Real.sqrt (2 * Real.pi) / Real.sqrt ξ : ℝ) : ℂ)) •
        (stockwellTestLizorkin g x ξ : 𝓢(ℝ, ℂ)) := by
  rw [waveletTestLizorkin_coe_eq_of_pos g x (inv_pos.mpr hξ), stockwellTestLizorkin_coe_eq]
  ext t
  rw [waveletTestSchwartz_apply_of_pos _ x (inv_pos.mpr hξ) t, smul_apply, smul_eq_mul,
    modulateCLM_apply, modulateFun_apply, stockwellTestSchwartz_apply, div_inv_eq_mul,
    mul_comm (t - x) ξ, Real.sqrt_inv, inv_inv, abs_of_pos hξ]
  have hhexp : Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (ξ : ℂ) * (t : ℂ) +
      -Complex.I * (ξ : ℂ) * (t : ℂ) = 0 by ring, Complex.exp_zero]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsξ : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
  have hreal : (Real.sqrt (2 * Real.pi) / Real.sqrt ξ) * (ξ / Real.sqrt (2 * Real.pi)) =
      Real.sqrt ξ := by
    calc (Real.sqrt (2 * Real.pi) / Real.sqrt ξ) * (ξ / Real.sqrt (2 * Real.pi))
        = (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) *
            ((Real.sqrt ξ * Real.sqrt ξ) / Real.sqrt ξ) := by
          rw [Real.mul_self_sqrt hξ.le]; ring
      _ = Real.sqrt ξ := by rw [div_self hpi, one_mul, mul_div_cancel_right₀ _ hsξ]
  calc ((Real.sqrt ξ : ℝ) : ℂ) * star ((g : 𝓢(ℝ, ℂ)) (ξ * (t - x)))
      = ((Real.sqrt ξ : ℝ) : ℂ) * star ((g : 𝓢(ℝ, ℂ)) (ξ * (t - x))) * 1 := by ring
    _ = ((Real.sqrt ξ : ℝ) : ℂ) * star ((g : 𝓢(ℝ, ℂ)) (ξ * (t - x))) *
          (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) := by rw [hhexp]
    _ = (((Real.sqrt (2 * Real.pi) / Real.sqrt ξ) * (ξ / Real.sqrt (2 * Real.pi)) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * star ((g : 𝓢(ℝ, ℂ)) (ξ * (t - x))) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) := by rw [hreal]; ring
    _ = _ := by push_cast; ring

/-- Continuity of `(x, ξ) ↦ waveletTestLizorkin g x ξ` from `halfPlane` to
`SchwartzMap.lizorkinSubmodule ℝ`. -/
theorem continuousOn_waveletTestLizorkin (g : SchwartzMap.lizorkinSubmodule ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ waveletTestLizorkin g p.1 p.2) halfPlane := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
  refine (continuousOn_waveletTestSchwartz (g : 𝓢(ℝ, ℂ))).congr fun p hp ↦ ?_
  exact waveletTestLizorkin_coe_eq_of_pos g p.1 ((mem_halfPlane_iff p).mp hp)

/-- Continuity of `(x, ξ) ↦ waveletTestLizorkin g x ξ⁻¹` from `halfPlane` to
`SchwartzMap.lizorkinSubmodule ℝ`. -/
theorem continuousOn_waveletTestLizorkin_inv (g : SchwartzMap.lizorkinSubmodule ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ waveletTestLizorkin g p.1 p.2⁻¹) halfPlane := by
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2⁻¹)) halfPlane :=
    continuous_fst.continuousOn.prodMk
      (continuous_snd.continuousOn.inv₀ fun p hp ↦ ((mem_halfPlane_iff p).mp hp).ne')
  have hm : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2⁻¹)) halfPlane halfPlane := fun p hp ↦
    (mem_halfPlane_iff _).mpr (inv_pos.mpr ((mem_halfPlane_iff p).mp hp))
  exact (continuousOn_waveletTestLizorkin g).comp hc hm

/-- Polynomial `(1 + |x|)^a (1 + |ξ|)^b (1 + |ξ|⁻¹)^d` Schwartz seminorm bound for
`waveletTestLizorkin g x ξ⁻¹` on `halfPlane`. -/
theorem waveletTestLizorkin_inv_seminorm_bound (g : SchwartzMap.lizorkinSubmodule ℝ) (k n : ℕ) :
    ∃ (a b d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ξ : ℝ, (x, ξ) ∈ halfPlane →
      SchwartzMap.seminorm ℂ k n (waveletTestLizorkin g x ξ⁻¹ : 𝓢(ℝ, ℂ)) ≤
        C * (1 + |x|) ^ a * (1 + |ξ|) ^ b * (1 + |ξ|⁻¹) ^ d := by
  obtain ⟨a, b, d, C, hC0, hbd⟩ := stockwellTestLizorkin_seminorm_bound g k n
  refine ⟨a, b, d + 1, Real.sqrt (2 * Real.pi) * C, by positivity, fun x ξ hmem ↦ ?_⟩
  have hξ : 0 < ξ := (mem_halfPlane_iff (x, ξ)).mp hmem
  rw [waveletTestLizorkin_inv_coe_eq_smul_stockwell g x hξ, map_smul_eq_mul,
    Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hsqrt_inv : (Real.sqrt ξ)⁻¹ ≤ 1 + |ξ|⁻¹ := by
    rcases le_total 1 ξ with h1 | h1
    · exact (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h1)).trans
        (le_add_of_nonneg_right (inv_nonneg.mpr (abs_nonneg _)))
    · have hle : ξ ≤ Real.sqrt ξ := by
        have hs1 : Real.sqrt ξ ≤ 1 := Real.sqrt_le_one.mpr h1
        calc ξ = Real.sqrt ξ * Real.sqrt ξ := (Real.mul_self_sqrt hξ.le).symm
          _ ≤ Real.sqrt ξ * 1 := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
          _ = Real.sqrt ξ := mul_one _
      rw [abs_of_pos hξ]
      exact (inv_anti₀ hξ hle).trans (le_add_of_nonneg_left zero_le_one)
  have hsc_le :
      Real.sqrt (2 * Real.pi) / Real.sqrt ξ ≤ Real.sqrt (2 * Real.pi) * (1 + |ξ|⁻¹) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hsqrt_inv (Real.sqrt_nonneg _)
  have hst := hbd x ξ hξ.ne'
  calc (Real.sqrt (2 * Real.pi) / Real.sqrt ξ) *
        SchwartzMap.seminorm ℂ k n (stockwellTestLizorkin g x ξ : 𝓢(ℝ, ℂ))
      ≤ (Real.sqrt (2 * Real.pi) * (1 + |ξ|⁻¹)) *
          (C * (1 + |x|) ^ a * (1 + |ξ|) ^ b * (1 + |ξ|⁻¹) ^ d) :=
        mul_le_mul hsc_le hst (apply_nonneg _ _) (by positivity)
    _ = (Real.sqrt (2 * Real.pi) * C) *
          (1 + |x|) ^ a * (1 + |ξ|) ^ b * (1 + |ξ|⁻¹) ^ (d + 1) := by
        rw [pow_succ']; ring

/-- Compatibility of `waveletTestLizorkin` with any tempered representative `U` of `u`:
`u (waveletTestLizorkin g x ξ) = waveletDist (g : 𝓢(ℝ, ℂ)) U x ξ` for `ξ > 0`. -/
theorem waveletTestLizorkin_tempered_eq {U : 𝓢'(ℝ, ℂ)}
    {u : TemperedDistribution.LizorkinDistribution ℝ ℂ}
    (hU : TemperedDistribution.toLizorkin U = u)
    (g : SchwartzMap.lizorkinSubmodule ℝ) (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    u (waveletTestLizorkin g x ξ) = waveletDist (g : 𝓢(ℝ, ℂ)) U x ξ := by
  rw [← hU, TemperedDistribution.toLizorkin_apply, waveletTestLizorkin_coe_eq_of_pos g x hξ,
    waveletDist_def]

/-- Dilation equivariance of `waveletTestLizorkin` for `c > 0` and `ξ > 0`:
`waveletTestLizorkin g x ξ⁻¹` equals
`√c • dilateLizorkinCLM c hc.ne' (waveletTestLizorkin g (x*c) (c/ξ))`. -/
theorem waveletTestLizorkin_dilate_eq (g : SchwartzMap.lizorkinSubmodule ℝ) (x : ℝ) {ξ c : ℝ}
    (hξ : 0 < ξ) (hc : 0 < c) :
    waveletTestLizorkin g x ξ⁻¹ =
      ((Real.sqrt c : ℝ) : ℂ) •
        dilateLizorkinCLM c hc.ne' (waveletTestLizorkin g (x * c) (c / ξ)) := by
  apply Subtype.ext; ext t
  have hξ_inv : 0 < ξ⁻¹ := inv_pos.mpr hξ
  have hcξ : 0 < c / ξ := div_pos hc hξ
  rw [waveletTestLizorkin_coe_eq_of_pos g x hξ_inv, SetLike.val_smul, smul_apply, smul_eq_mul,
    dilateLizorkinCLM_apply_coe, dilateCLM_apply, dilateFun_apply,
    waveletTestLizorkin_coe_eq_of_pos g (x * c) hcξ,
    waveletTestSchwartz_apply_of_pos _ x hξ_inv t,
    waveletTestSchwartz_apply_of_pos _ (x * c) hcξ (c * t), Real.sqrt_inv, inv_inv,
    Real.sqrt_div hc.le, inv_div]
  have harg : (c * t - x * c) / (c / ξ) = (t - x) / ξ⁻¹ := by field_simp [hc.ne', hξ.ne']
  have hc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hs : Real.sqrt c * (Real.sqrt ξ / Real.sqrt c) = Real.sqrt ξ :=
    mul_div_cancel₀ _ hc_ne
  rw [harg, ← mul_assoc, ← Complex.ofReal_mul, hs]

/-! ### 2. Lizorkin Theorem 4.7 on `HasYPlusKernelConvergence` -/

private lemma frwtDist_dilateSq_lizorkin_pairing {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g : SchwartzMap.lizorkinSubmodule ℝ) (f : 𝓢'(ℝ, ℂ)) {m : ℝ} {L : ℝ → ℝ}
    {ε x ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I *
            ((frftCot α * (ε * x) ^ 2 / 2 - frftCsc α * ε ^ 2 * x * ξ : ℝ) : ℂ)) *
          frwtKernelDist α
            (modulateCLM (frftCsc α)
              (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) (g : 𝓢(ℝ, ℂ))))
            f (ε * x) (1 / (ε * ξ))) =
      (((ε ^ m * L ε * |ε| : ℝ)⁻¹ : ℝ) : ℂ) *
        f (dilateCLM ε⁻¹ (inv_ne_zero hε.ne')
          (chirpCLM (frftCot α * ε ^ 2)
            (modulateCLM (-frftCsc α * ξ * ε ^ 2)
              (waveletTestLizorkin g x ξ⁻¹ : 𝓢(ℝ, ℂ))))) := by
  have hεξ : 0 < 1 / (ε * ξ) := by positivity
  rw [frwtKernelDist_modulateCLM_eq_frstDist hsin _ f (ε * x) hεξ, one_div, inv_inv]
  have hexp_cancel :
      Complex.exp (Complex.I *
          ((frftCot α * (ε * x) ^ 2 / 2 - frftCsc α * ε ^ 2 * x * ξ : ℝ) : ℂ)) *
        Complex.exp (Complex.I *
          ((-frftCot α * (ε * x) ^ 2 / 2 + frftCsc α * (ε * x) * (ε * ξ) -
            frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hfrft : (frftConst α)⁻¹ * (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    rw [← frftConst_mul_sqrt_two_pi α, ← mul_assoc, inv_mul_cancel₀ (frftConst_ne_zero_all α),
      one_mul]
  have hmod_eq : modulateCLM (ξ * (1 - frftCsc α * ε ^ 2))
        (stockwellTestSchwartz (g : 𝓢(ℝ, ℂ)) x ξ) =
      modulateCLM (-frftCsc α * ξ * ε ^ 2) (stockwellTestLizorkin g x ξ : 𝓢(ℝ, ℂ)) := by
    rw [stockwellTestLizorkin_coe_eq]; ext t
    simp only [modulateCLM_apply, modulateFun_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hwave_eq :
      ((Real.sqrt (2 * Real.pi) / Real.sqrt ξ : ℝ) : ℂ) •
        dilateCLM ε⁻¹ (inv_ne_zero hε.ne')
          (chirpCLM (frftCot α * ε ^ 2)
            (modulateCLM (-frftCsc α * ξ * ε ^ 2) (stockwellTestLizorkin g x ξ : 𝓢(ℝ, ℂ)))) =
      dilateCLM ε⁻¹ (inv_ne_zero hε.ne')
        (chirpCLM (frftCot α * ε ^ 2)
          (modulateCLM (-frftCsc α * ξ * ε ^ 2)
            (waveletTestLizorkin g x ξ⁻¹ : 𝓢(ℝ, ℂ)))) := by
    rw [waveletTestLizorkin_inv_coe_eq_smul_stockwell g x hξ, map_smul, map_smul, map_smul]
  have hscale_real : (ε ^ (m + 3 / 2) * L ε)⁻¹ * (Real.sqrt (ε * ξ)⁻¹ * ε ^ 2 * |ε|⁻¹) =
      (ε ^ m * L ε * |ε|)⁻¹ * (Real.sqrt (2 * Real.pi) / Real.sqrt ξ) *
        (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsξ : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
    have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hεm : ε ^ m ≠ 0 := (Real.rpow_pos_of_pos hε m).ne'
    rw [Real.sqrt_inv, Real.sqrt_mul hε.le, show m + 3 / 2 = m + (1 / 2 + 1) by norm_num,
      Real.rpow_add hε, Real.rpow_add hε (1 / 2 : ℝ) 1, Real.rpow_one, ← Real.sqrt_eq_rpow,
      abs_of_pos hε]
    by_cases hL : L ε = 0
    · simp [hL]
    · field_simp [hε.ne', hL, hsε, hsξ, hεm, hpi]
      ring_nf; rw [Real.sq_sqrt hε.le]
  have hscale :
      (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt (ε * ξ)⁻¹ : ℝ) : ℂ) * ((ε ^ 2 : ℝ) : ℂ)) *
          (((|ε| : ℝ)⁻¹ : ℝ) : ℂ)) =
      (((ε ^ m * L ε * |ε| : ℝ)⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt (2 * Real.pi) / Real.sqrt ξ : ℝ) : ℂ) *
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ := by
    exact_mod_cast hscale_real
  have hcancel : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  calc (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I *
            ((frftCot α * (ε * x) ^ 2 / 2 - frftCsc α * ε ^ 2 * x * ξ : ℝ) : ℂ)) *
          ((((Real.sqrt (ε * ξ)⁻¹ : ℝ) : ℂ) * (frftConst α)⁻¹ *
            Complex.exp (Complex.I *
              ((-frftCot α * (ε * x) ^ 2 / 2 + frftCsc α * (ε * x) * (ε * ξ) -
                frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ))) *
            frstDist α
              (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) (g : 𝓢(ℝ, ℂ)))
              f (ε * x) (ε * ξ)))
      = (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
          ((Real.sqrt (ε * ξ)⁻¹ : ℝ) : ℂ) * (frftConst α)⁻¹ *
          (Complex.exp (-Complex.I * ((frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
            frstDist α
              (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) (g : 𝓢(ℝ, ℂ)))
              f (ε * x) (ε * ξ)) := by rw [← hexp_cancel]; ring
    _ = (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
          ((Real.sqrt (ε * ξ)⁻¹ : ℝ) : ℂ) * (frftConst α)⁻¹ *
          (((ε ^ 2 : ℝ) : ℂ) * (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
            stockwellDist (g : 𝓢(ℝ, ℂ))
              (distModulate (ξ * (1 - frftCsc α * ε ^ 2))
                (distDilate ε hε.ne'
                  (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f)))
              x ξ) := by
          rw [frstDist_dilateSq_eq_stockwellDist_of_sin_ne_zero hsin (g : 𝓢(ℝ, ℂ)) f x ξ hε]
    _ = ((((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (ε * ξ)⁻¹ : ℝ) : ℂ) * ((ε ^ 2 : ℝ) : ℂ)) *
            (((|ε| : ℝ)⁻¹ : ℝ) : ℂ))) *
          ((frftConst α)⁻¹ * (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ)) *
          f (dilateCLM ε⁻¹ (inv_ne_zero hε.ne')
            (chirpCLM (frftCot α * ε ^ 2)
              (modulateCLM (-frftCsc α * ξ * ε ^ 2) (stockwellTestLizorkin g x ξ : 𝓢(ℝ, ℂ))))) := by
          rw [stockwellDist_def, distModulate_apply, distDilate_apply,
            TemperedDistribution.smulLeftCLM_apply_apply, ← chirpCLM_def,
            chirpCLM_dilateCLM_inv_sq (frftCot α) hε.ne', hmod_eq]
          ring
    _ = (((ε ^ m * L ε * |ε| : ℝ)⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (2 * Real.pi) / Real.sqrt ξ : ℝ) : ℂ) *
            f (dilateCLM ε⁻¹ (inv_ne_zero hε.ne')
              (chirpCLM (frftCot α * ε ^ 2)
                (modulateCLM (-frftCsc α * ξ * ε ^ 2)
                  (stockwellTestLizorkin g x ξ : 𝓢(ℝ, ℂ)))))) := by
          rw [hscale, hfrft,
            show (((ε ^ m * L ε * |ε| : ℝ)⁻¹ : ℝ) : ℂ) *
                ((Real.sqrt (2 * Real.pi) / Real.sqrt ξ : ℝ) : ℂ) *
                ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
              (((ε ^ m * L ε * |ε| : ℝ)⁻¹ : ℝ) : ℂ) *
                ((Real.sqrt (2 * Real.pi) / Real.sqrt ξ : ℝ) : ℂ) *
                (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
                  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) by ring,
            hcancel, mul_one, mul_assoc]
    _ = (((ε ^ m * L ε * |ε| : ℝ)⁻¹ : ℝ) : ℂ) *
          f (dilateCLM ε⁻¹ (inv_ne_zero hε.ne')
            (chirpCLM (frftCot α * ε ^ 2)
              (modulateCLM (-frftCsc α * ξ * ε ^ 2)
                (waveletTestLizorkin g x ξ⁻¹ : 𝓢(ℝ, ℂ))))) := by
          rw [← smul_eq_mul ((Real.sqrt (2 * Real.pi) / Real.sqrt ξ : ℝ) : ℂ), ← map_smul f,
            hwave_eq]

private lemma hF_meas_dilate_modulate_halfPlane {α : ℝ} (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ))
    (m : ℝ) (L : ℝ → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (halfPlane.indicator fun p : ℝ × ℝ ↦
      if hε : 0 < ε then
        (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I *
              ((frftCot α * (ε * p.1) ^ 2 / 2 - frftCsc α * ε ^ 2 * p.1 * p.2 : ℝ) : ℂ)) *
            frwtKernelDist α
              (modulateCLM (frftCsc α)
                (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g))
              f (ε * p.1) (1 / (ε * p.2)))
      else 0) volume := by
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine aestronglyMeasurable_indicator_halfPlane_of_continuousOn ?_
  have hc_pre : Continuous (fun p : ℝ × ℝ ↦
      (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((frftCot α * (ε * p.1) ^ 2 / 2 - frftCsc α * ε ^ 2 * p.1 * p.2 : ℝ) : ℂ))) := by
    fun_prop
  have hc_frwt := continuousOn_frwtKernelDist_div_scaled α
    (modulateCLM (frftCsc α) (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g))
    f ε (inv_pos.mpr hε)
  refine (hc_pre.continuousOn.mul hc_frwt).congr fun p _ ↦ ?_
  simp only [hε, ↓reduceDIte, Pi.mul_apply, mul_assoc]
  congr 2
  rw [show ε⁻¹ / p.2 = 1 / (ε * p.2) by field_simp [hε.ne']]

/-- **Lizorkin Theorem 4.7 (`\label{te4}`, full-range `sin α ≠ 0`)**: for `f : 𝓢'(ℝ, ℂ)` with
`HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L` (`hL_meas :
Measurable L`), `Real.sin α ≠ 0`, and `g : SchwartzMap.lizorkinSubmodule ℝ`, the normalized
dilated-window FRWT converges to `fun p ↦ u (waveletTestLizorkin g p.1 p.2⁻¹)` in the full
four-part `HasYPlusKernelConvergence` sense. -/
theorem frwt_lizorkin_asymptotic_atZero_dilate_modulateCLM_of_sin_ne_zero
    {α : ℝ} (hsin : Real.sin α ≠ 0) (g : SchwartzMap.lizorkinSubmodule ℝ)
    {f : 𝓢'(ℝ, ℂ)} {u : TemperedDistribution.LizorkinDistribution ℝ ℂ} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L)
    (hL_meas : Measurable L) :
    HasYPlusKernelConvergence
      (fun ε p ↦
        if hε : 0 < ε then
          (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I *
                ((frftCot α * (ε * p.1) ^ 2 / 2 - frftCsc α * ε ^ 2 * p.1 * p.2 : ℝ) : ℂ)) *
              frwtKernelDist α
                (modulateCLM (frftCsc α)
                  (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) (g : 𝓢(ℝ, ℂ))))
                f (ε * p.1) (1 / (ε * p.2)))
        else 0)
      (fun p ↦ u (waveletTestLizorkin g p.1 p.2⁻¹))
      (𝓝[>] (0 : ℝ)) := by
  let F : ℝ → ℝ × ℝ → ℂ := fun ε p ↦
    if hε : 0 < ε then
      (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I *
            ((frftCot α * (ε * p.1) ^ 2 / 2 - frftCsc α * ε ^ 2 * p.1 * p.2 : ℝ) : ℂ)) *
          frwtKernelDist α
            (modulateCLM (frftCsc α)
              (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) (g : 𝓢(ℝ, ℂ))))
            f (ε * p.1) (1 / (ε * p.2)))
    else 0
  let G : ℝ → ℝ × ℝ → ℂ := fun ε p ↦
    if hε : ε = 0 then 0
    else (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
      f (dilateCLM ε⁻¹ (inv_ne_zero hε)
        (chirpCLM (frftCot α * ε ^ 2)
          (modulateCLM (-frftCsc α * p.2 * ε ^ 2) (waveletTestLizorkin g p.1 p.2⁻¹ : 𝓢(ℝ, ℂ)))))
  obtain ⟨hG_pt, hG_unif, hG_bd⟩ := abelian_lizorkin_kernel_family isOpen_halfPlane
    halfPlane_subset_ySpace (frftCot α) (-frftCsc α) hf hL_meas
    (continuousOn_waveletTestLizorkin_inv g) (waveletTestLizorkin_inv_seminorm_bound g)
  have hFG : ∀ ε : ℝ, 0 < ε → ∀ x ξ : ℝ, 0 < ξ → F ε (x, ξ) = G ε (x, ξ) := by
    intro ε hε x ξ hξ
    simp only [F, G, hε, ↓reduceDIte, hε.ne']
    exact frwtDist_dilateSq_lizorkin_pairing hsin g f hε hξ
  have h1 : ∀ x ξ : ℝ, 0 < ξ →
      Tendsto (fun ε ↦ F ε (x, ξ)) (𝓝[>] (0 : ℝ)) (𝓝 (u (waveletTestLizorkin g x ξ⁻¹))) :=
    fun x ξ hξ ↦ (hG_pt x ξ ((mem_halfPlane_iff (x, ξ)).mpr hξ)).congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (hFG ε hε x ξ hξ).symm)
  have h2 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ halfPlane →
      TendstoUniformlyOn F (fun p ↦ u (waveletTestLizorkin g p.1 p.2⁻¹)) (𝓝[>] (0 : ℝ)) K := by
    intro K hK_cpt hK_sub
    exact (hG_unif K hK_cpt hK_sub).congr (eventually_nhdsWithin_of_forall fun ε hε p hp ↦
      (hFG ε hε p.1 p.2 ((mem_halfPlane_iff p).mp (hK_sub hp))).symm)
  obtain ⟨ε₀, hε₀, r, s, C, hC0, hbd⟩ := hG_bd
  have h3 : ∃ S ∈ 𝓝[>] (0 : ℝ), ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ ε ∈ S, ∀ x ξ : ℝ, 0 < ξ → ‖F ε (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s :=
    ⟨Ioo 0 ε₀, Ioo_mem_nhdsGT hε₀, r, s, C, hC0, fun ε hε x ξ hξ ↦ by
      rw [hFG ε hε.1 x ξ hξ]
      exact hbd ε hε x ξ ((mem_halfPlane_iff (x, ξ)).mpr hξ)⟩
  exact (hasYPlusKernelConvergence_iff _ _ _).mpr ⟨h1, h2, h3, fun Φ ↦
    tendsto_schwartzYPlus_integral_of_abelian
      (hF_meas_dilate_modulate_halfPlane (g : 𝓢(ℝ, ℂ)) f m L) h1 h3 Φ⟩

/-- **Lizorkin Theorem 4.7 (`\label{te4}`, `0 < sin α`)**: under
`HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L` (`hL_meas :
Measurable L`), `0 < Real.sin α`, and `g : SchwartzMap.lizorkinSubmodule ℝ`, the normalized
dilated-window FRWT converges in `HasYPlusKernelConvergence` to
`c₂^{-(m + 1/2)} u (waveletTestLizorkin g (x c₂) (c₂ / ξ))` (without the extraneous
`exp(i x ξ (c₂ - 1))` factor of Counterexample 8). -/
theorem frwt_lizorkin_asymptotic_atZero_dilate_modulateCLM {α : ℝ} (hsin : 0 < Real.sin α)
    (g : SchwartzMap.lizorkinSubmodule ℝ) {f : 𝓢'(ℝ, ℂ)}
    {u : TemperedDistribution.LizorkinDistribution ℝ ℂ} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L)
    (hL_meas : Measurable L) :
    HasYPlusKernelConvergence
      (fun ε p ↦
        if hε : 0 < ε then
          (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I *
                ((frftCot α * (ε * p.1) ^ 2 / 2 - frftCsc α * ε ^ 2 * p.1 * p.2 : ℝ) : ℂ)) *
              frwtKernelDist α
                (modulateCLM (frftCsc α)
                  (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) (g : 𝓢(ℝ, ℂ))))
                f (ε * p.1) (1 / (ε * p.2)))
        else 0)
      (fun p ↦
        (((frftCsc α ^ (m + 1 / 2) : ℝ)⁻¹ : ℝ) : ℂ) *
          u (waveletTestLizorkin g (p.1 * frftCsc α) (frftCsc α / p.2)))
      (𝓝[>] (0 : ℝ)) := by
  have hc₂ : 0 < frftCsc α := by rw [frftCsc_def]; exact inv_pos.mpr hsin
  refine hasYPlusKernelConvergence_congr_halfPlane
    (frwt_lizorkin_asymptotic_atZero_dilate_modulateCLM_of_sin_ne_zero hsin.ne' g hf hL_meas)
    (.of_forall fun _ _ _ _ ↦ rfl) fun x ξ hξ ↦ ?_
  have hreal : Real.sqrt (frftCsc α) * (frftCsc α ^ (m + 1))⁻¹ =
      (frftCsc α ^ (m + 1 / 2))⁻¹ := by
    have hs := (Real.sqrt_pos.mpr hc₂).ne'
    have hr := (Real.rpow_pos_of_pos hc₂ (m + 1 / 2)).ne'
    have hadd : frftCsc α ^ (m + 1) = frftCsc α ^ (m + 1 / 2) * Real.sqrt (frftCsc α) := by
      rw [show m + 1 = (m + 1 / 2) + 1 / 2 by ring, Real.rpow_add hc₂, ← Real.sqrt_eq_rpow]
    rw [hadd]
    field_simp [hs, hr]
  rw [waveletTestLizorkin_dilate_eq g x hξ hc₂, map_smul, smul_eq_mul,
    apply_dilateCLM_of_hasLizorkinQuasiasymptoticAtZero hf hc₂, ← mul_assoc, ← Complex.ofReal_mul,
    hreal]

/-- Tempered-representative equivalence corollary of Lizorkin Theorem 4.7:
for any tempered lift `U : 𝓢'(ℝ, ℂ)` with `TemperedDistribution.toLizorkin U = u` (guaranteed by
`exists_tempered_extension_of_lizorkin`), the `𝓢₀'(ℝ)` limit coincides with
`waveletDist (g : 𝓢(ℝ, ℂ)) U (x c₂) (c₂ / ξ)`. -/
theorem frwt_lizorkin_asymptotic_atZero_dilate_modulateCLM_eq_waveletDist
    {α : ℝ} (hsin : 0 < Real.sin α) (g : SchwartzMap.lizorkinSubmodule ℝ)
    {f U : 𝓢'(ℝ, ℂ)} {u : TemperedDistribution.LizorkinDistribution ℝ ℂ}
    (hU : TemperedDistribution.toLizorkin U = u) {m : ℝ} {L : ℝ → ℝ}
    (hf : HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L)
    (hL_meas : Measurable L) :
    HasYPlusKernelConvergence
      (fun ε p ↦
        if hε : 0 < ε then
          (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I *
                ((frftCot α * (ε * p.1) ^ 2 / 2 - frftCsc α * ε ^ 2 * p.1 * p.2 : ℝ) : ℂ)) *
              frwtKernelDist α
                (modulateCLM (frftCsc α)
                  (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) (g : 𝓢(ℝ, ℂ))))
                f (ε * p.1) (1 / (ε * p.2)))
        else 0)
      (fun p ↦
        (((frftCsc α ^ (m + 1 / 2) : ℝ)⁻¹ : ℝ) : ℂ) *
          waveletDist (g : 𝓢(ℝ, ℂ)) U (p.1 * frftCsc α) (frftCsc α / p.2))
      (𝓝[>] (0 : ℝ)) := by
  have hc₂ : 0 < frftCsc α := by rw [frftCsc_def]; exact inv_pos.mpr hsin
  refine hasYPlusKernelConvergence_congr_halfPlane
    (frwt_lizorkin_asymptotic_atZero_dilate_modulateCLM hsin g hf hL_meas)
    (.of_forall fun _ _ _ _ ↦ rfl) fun x ξ hξ ↦ ?_
  rw [waveletTestLizorkin_tempered_eq hU g (x * frftCsc α) (div_pos hc₂ hξ)]

/-- Classical `α = π / 2` specialization of Lizorkin Theorem 4.7. -/
theorem frwt_lizorkin_asymptotic_atZero_dilate_modulateCLM_pi_div_two
    (g : SchwartzMap.lizorkinSubmodule ℝ) {f : 𝓢'(ℝ, ℂ)}
    {u : TemperedDistribution.LizorkinDistribution ℝ ℂ} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L)
    (hL_meas : Measurable L) :
    HasYPlusKernelConvergence
      (fun ε p ↦
        if hε : 0 < ε then
          (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((ε ^ 2 * p.1 * p.2 : ℝ) : ℂ)) *
            waveletDist
              (modulateCLM 1
                (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) (g : 𝓢(ℝ, ℂ))))
              f (ε * p.1) (1 / (ε * p.2))
        else 0)
      (fun p ↦ u (waveletTestLizorkin g p.1 p.2⁻¹))
      (𝓝[>] (0 : ℝ)) := by
  have hcot : frftCot (Real.pi / 2) = 0 := by simp [frftCot_def, Real.cos_pi_div_two]
  have hcsc : frftCsc (Real.pi / 2) = 1 := by simp [frftCsc_def, Real.sin_pi_div_two]
  refine hasYPlusKernelConvergence_congr_halfPlane
    (frwt_lizorkin_asymptotic_atZero_dilate_modulateCLM_of_sin_ne_zero
      (by simp : Real.sin (Real.pi / 2) ≠ 0) g hf hL_meas)
    ?_ (fun _ _ _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x ξ hξ
  have hpos : 0 < 1 / (ε * ξ) := by positivity
  have hfrwt_eq : frwtKernelDist (Real.pi / 2)
        (modulateCLM 1 (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) (g : 𝓢(ℝ, ℂ))))
        f (ε * x) (1 / (ε * ξ)) =
      waveletDist
        (modulateCLM 1 (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) (g : 𝓢(ℝ, ℂ))))
        f (ε * x) (1 / (ε * ξ)) := by
    rw [frwtKernelDist_def, waveletDist_def]
    congr 1; ext t
    simp only [frwtKernelSchwartz_apply_of_pos _ _ (ε * x) hpos t,
      waveletTestSchwartz_apply_of_pos _ (ε * x) hpos t, hcot, neg_zero, chirpFun_zero, mul_one]
  simp only [hε, ↓reduceDIte, hcot, hcsc, zero_mul, zero_div, zero_sub, one_mul]
  rw [hfrwt_eq]; push_cast; ring

/-! ### 3. Tempered Theorem 4.7 for arbitrary `g : 𝓢(ℝ, ℂ)` -/

private lemma frwt_dilate_modulate_mul_helpers (α : ℝ) :
    let M : ℝ × ℝ → ℂ := fun p ↦ (((Real.sqrt p.2)⁻¹ : ℝ) : ℂ) * (frftConst α)⁻¹
    ContinuousOn M halfPlane ∧
      (∃ (rM sM : ℕ) (CM : ℝ), 0 ≤ CM ∧ ∀ x ξ : ℝ, 0 < ξ →
        ‖M (x, ξ)‖ ≤ CM * (1 + |x|) ^ rM * (|ξ| + |ξ|⁻¹) ^ sM) := by
  intro M
  refine ⟨?_, ⟨0, 1, ‖(frftConst α)⁻¹‖, norm_nonneg _, fun x ξ hξ ↦ ?_⟩⟩
  · exact (Complex.continuous_ofReal.comp_continuousOn
      (continuous_snd.sqrt.continuousOn.inv₀ fun p hp ↦
        (Real.sqrt_pos.mpr ((mem_halfPlane_iff p).mp hp)).ne')).mul continuousOn_const
  · simp only [M, pow_zero, mul_one, pow_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hsqrt_le : (Real.sqrt ξ)⁻¹ ≤ |ξ| + |ξ|⁻¹ := by
      rcases le_total 1 ξ with h1 | h1
      · have hinv : (Real.sqrt ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h1)
        have hxi1 : (1 : ℝ) ≤ |ξ| := h1.trans (le_abs_self ξ)
        linarith [inv_nonneg.mpr (abs_nonneg ξ)]
      · have hle : ξ ≤ Real.sqrt ξ := by
          have hs1 : Real.sqrt ξ ≤ 1 := Real.sqrt_le_one.mpr h1
          calc ξ = Real.sqrt ξ * Real.sqrt ξ := (Real.mul_self_sqrt hξ.le).symm
            _ ≤ Real.sqrt ξ * 1 := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
            _ = Real.sqrt ξ := mul_one _
        rw [abs_of_pos hξ]
        linarith [inv_anti₀ hξ hle]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hsqrt_le (norm_nonneg _)

private lemma frwt_dilate_modulate_eq_mul_frst {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (m : ℝ) (L : ℝ → ℝ)
    {ε x ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I *
            ((frftCot α * (ε * x) ^ 2 / 2 - frftCsc α * ε ^ 2 * x * ξ : ℝ) : ℂ)) *
          frwtKernelDist α
            (modulateCLM (frftCsc α)
              (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g))
            f (ε * x) (1 / (ε * ξ))) =
      ((((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * (frftConst α)⁻¹) *
        ((((ε ^ (m + 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g)
            f (ε * x) (ε * ξ)) := by
  rw [frwtKernelDist_modulateCLM_eq_frstDist hsin _ f (ε * x) (by positivity), one_div, inv_inv]
  have hcoeff_real : (ε ^ (m + 3 / 2) * L ε)⁻¹ * Real.sqrt (ε * ξ)⁻¹ =
      (Real.sqrt ξ)⁻¹ * (ε ^ (m + 2) * L ε)⁻¹ := by
    have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hsξ : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
    rw [Real.sqrt_inv, Real.sqrt_mul hε.le,
      show m + 3 / 2 = m + (1 / 2 + 1) by norm_num, show m + 2 = m + (1 + 1) by norm_num,
      Real.rpow_add hε, Real.rpow_add hε (1 / 2 : ℝ) 1, Real.rpow_add hε m (1 + 1),
      Real.rpow_add hε 1 1, Real.rpow_one, ← Real.sqrt_eq_rpow]
    by_cases hL : L ε = 0
    · simp [hL]
    · field_simp [hε.ne', hL, hsε, hsξ, (Real.rpow_pos_of_pos hε m).ne']
      ring_nf; rw [Real.sq_sqrt hε.le]
  have hcoeff : (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (ε * ξ)⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * (((ε ^ (m + 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast hcoeff_real
  have hexp :
      Complex.exp (Complex.I *
          ((frftCot α * (ε * x) ^ 2 / 2 - frftCsc α * ε ^ 2 * x * ξ : ℝ) : ℂ)) *
        Complex.exp (Complex.I *
          ((-frftCot α * (ε * x) ^ 2 / 2 + frftCsc α * (ε * x) * (ε * ξ) -
            frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I *
            ((frftCot α * (ε * x) ^ 2 / 2 - frftCsc α * ε ^ 2 * x * ξ : ℝ) : ℂ)) *
          (((Real.sqrt (ε * ξ)⁻¹ : ℝ) : ℂ) * (frftConst α)⁻¹ *
            Complex.exp (Complex.I *
              ((-frftCot α * (ε * x) ^ 2 / 2 + frftCsc α * (ε * x) * (ε * ξ) -
                frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
            frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g) f
              (ε * x) (ε * ξ)))
      = ((((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            ((Real.sqrt (ε * ξ)⁻¹ : ℝ) : ℂ)) * (frftConst α)⁻¹ *
          (Complex.exp (Complex.I *
              ((frftCot α * (ε * x) ^ 2 / 2 - frftCsc α * ε ^ 2 * x * ξ : ℝ) : ℂ)) *
            Complex.exp (Complex.I *
              ((-frftCot α * (ε * x) ^ 2 / 2 + frftCsc α * (ε * x) * (ε * ξ) -
                frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ))) *
          frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g) f
            (ε * x) (ε * ξ) := by ring
    _ = _ := by rw [hcoeff, hexp]; ring

/-- **Repaired Tempered Theorem 4.7 (`\label{te4}`, `0 < sin α`, arbitrary `g : 𝓢(ℝ, ℂ)`)**:
under `HasQuasiasymptoticAtZero f u 0 m L`, the normalized dilated-window FRWT converges in
`HasYPlusKernelConvergence` to `c₂^{-(m + 1/2)} W_g u(x c₂, c₂ / ξ)` without the extraneous
`exp(i x ξ (c₂ - 1))` factor of Counterexample 8. -/
theorem frwt_asymptotic_atZero_dilate_modulateCLM {α : ℝ} (hsin : 0 < Real.sin α)
    {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L)
    (g : 𝓢(ℝ, ℂ)) :
    HasYPlusKernelConvergence
      (fun ε p ↦
        if hε : 0 < ε then
          (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I *
                ((frftCot α * (ε * p.1) ^ 2 / 2 - frftCsc α * ε ^ 2 * p.1 * p.2 : ℝ) : ℂ)) *
              frwtKernelDist α
                (modulateCLM (frftCsc α)
                  (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g))
                f (ε * p.1) (1 / (ε * p.2)))
        else 0)
      (fun p ↦
        (((frftCsc α ^ (m + 1 / 2) : ℝ)⁻¹ : ℝ) : ℂ) *
          waveletDist g u (p.1 * frftCsc α) (frftCsc α / p.2))
      (𝓝[>] (0 : ℝ)) := by
  have hc₂ : 0 < frftCsc α := by rw [frftCsc_def]; exact inv_pos.mpr hsin
  obtain ⟨hM_cont, hM_bd⟩ := frwt_dilate_modulate_mul_helpers α
  refine hasYPlusKernelConvergence_of_hasYKernelConvergence_mul
    (frst_dilateSq_abelian_atZero hsin g hf) hM_cont hM_bd
    (hF_meas_dilate_modulate_halfPlane g f m L) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x ξ hξ
    simp only [hε, ↓reduceDIte, hε.ne']
    exact frwt_dilate_modulate_eq_mul_frst hsin.ne' g f m L hε hξ
  · intro x ξ hξ
    have hfrft : (frftConst α)⁻¹ * (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      rw [← frftConst_mul_sqrt_two_pi α, ← mul_assoc, inv_mul_cancel₀ (frftConst_ne_zero_all α),
        one_mul]
    have htest : modulateCLM (ξ / frftCsc α)
          (stockwellTestSchwartz g (x * frftCsc α) (ξ / frftCsc α)) =
        (((Real.sqrt (ξ / frftCsc α) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) •
          waveletTestSchwartz g (x * frftCsc α) (frftCsc α / ξ) := by
      ext t
      rw [modulateCLM_apply, modulateFun_apply, stockwellTestSchwartz_apply, smul_apply,
        smul_eq_mul, waveletTestSchwartz_apply_of_pos g (x * frftCsc α) (div_pos hc₂ hξ) t,
        abs_of_pos (div_pos hξ hc₂), Real.sqrt_div hc₂.le, inv_div,
        show (t - x * frftCsc α) / (frftCsc α / ξ) = (ξ / frftCsc α) * (t - x * frftCsc α) by
          field_simp [hc₂.ne', hξ.ne']]
      have hexp : Complex.exp (Complex.I * ((ξ / frftCsc α : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * ((ξ / frftCsc α : ℝ) : ℂ) * (t : ℂ)) = 1 := by
        rw [← Complex.exp_add, show Complex.I * ((ξ / frftCsc α : ℝ) : ℂ) * (t : ℂ) +
          -Complex.I * ((ξ / frftCsc α : ℝ) : ℂ) * (t : ℂ) = 0 by ring, Complex.exp_zero]
      have hs : Real.sqrt (ξ / frftCsc α) * Real.sqrt (ξ / frftCsc α) = ξ / frftCsc α :=
        Real.mul_self_sqrt (div_pos hξ hc₂).le
      rw [Real.sqrt_div hξ.le] at hs
      calc Complex.exp (Complex.I * ((ξ / frftCsc α : ℝ) : ℂ) * (t : ℂ)) *
            ((((ξ / frftCsc α : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
              star (g ((ξ / frftCsc α) * (t - x * frftCsc α))) *
              Complex.exp (-Complex.I * ((ξ / frftCsc α : ℝ) : ℂ) * (t : ℂ)))
          = (((ξ / frftCsc α : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
              star (g ((ξ / frftCsc α) * (t - x * frftCsc α))) *
              (Complex.exp (Complex.I * ((ξ / frftCsc α : ℝ) : ℂ) * (t : ℂ)) *
                Complex.exp (-Complex.I * ((ξ / frftCsc α : ℝ) : ℂ) * (t : ℂ))) := by ring
        _ = (((Real.sqrt ξ / Real.sqrt (frftCsc α) * (Real.sqrt ξ / Real.sqrt (frftCsc α)) /
                Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
              star (g ((ξ / frftCsc α) * (t - x * frftCsc α))) := by
            rw [hexp, mul_one, hs]; push_cast; ring
        _ = _ := by
            rw [Real.sqrt_div hξ.le]
            push_cast; ring
    rw [stockwellDist_def, distModulate_apply, htest, map_smul, smul_eq_mul, ← waveletDist_def]
    have hreal_c : (Real.sqrt ξ)⁻¹ * (frftCsc α ^ m)⁻¹ *
        (Real.sqrt (ξ / frftCsc α) / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * Real.pi) =
        (frftCsc α ^ (m + 1 / 2))⁻¹ := by
      have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs_ξ : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
      have hs_c : Real.sqrt (frftCsc α) ≠ 0 := (Real.sqrt_pos.mpr hc₂).ne'
      rw [Real.sqrt_div hξ.le, Real.rpow_add hc₂, ← Real.sqrt_eq_rpow]
      field_simp [h2pi_ne, hs_ξ, hs_c, (Real.rpow_pos_of_pos hc₂ m).ne']
    have h_inv_frft : ((((frftCsc α) ^ m : ℝ) : ℂ))⁻¹ = (((frftCsc α ^ m)⁻¹ : ℝ) : ℂ) :=
      (Complex.ofReal_inv _).symm
    calc (((frftCsc α ^ (m + 1 / 2) : ℝ)⁻¹ : ℝ) : ℂ) *
          waveletDist g u (x * frftCsc α) (frftCsc α / ξ)
        = (((Real.sqrt ξ)⁻¹ * (frftCsc α ^ m)⁻¹ *
            (Real.sqrt (ξ / frftCsc α) / Real.sqrt (2 * Real.pi)) *
            Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          waveletDist g u (x * frftCsc α) (frftCsc α / ξ) := by rw [hreal_c]
      _ = (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * (frftConst α)⁻¹ *
            ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) / (((frftCsc α) ^ m : ℝ) : ℂ) *
              (((Real.sqrt (ξ / frftCsc α) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
                waveletDist g u (x * frftCsc α) (frftCsc α / ξ))) := by
          rw [div_eq_mul_inv ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ)) _, h_inv_frft]
          calc (((Real.sqrt ξ)⁻¹ * (frftCsc α ^ m)⁻¹ *
                (Real.sqrt (ξ / frftCsc α) / Real.sqrt (2 * Real.pi)) *
                Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
                waveletDist g u (x * frftCsc α) (frftCsc α / ξ)
              = (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * (((frftCsc α ^ m)⁻¹ : ℝ) : ℂ) *
                  ((Real.sqrt (ξ / frftCsc α) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
                  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
                  waveletDist g u (x * frftCsc α) (frftCsc α / ξ) := by push_cast; ring
            _ = (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * (((frftCsc α ^ m)⁻¹ : ℝ) : ℂ) *
                  ((Real.sqrt (ξ / frftCsc α) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
                  ((frftConst α)⁻¹ * (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ)) *
                  waveletDist g u (x * frftCsc α) (frftCsc α / ξ) := by rw [hfrft]
            _ = (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * (frftConst α)⁻¹ *
                  ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
                    (((frftCsc α ^ m)⁻¹ : ℝ) : ℂ) *
                    (((Real.sqrt (ξ / frftCsc α) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
                      waveletDist g u (x * frftCsc α) (frftCsc α / ξ))) := by ring

/-- Full-range (`sin α ≠ 0`) tempered Theorem 4.7 in `HasYPlusKernelConvergence`,
for arbitrary `g : 𝓢(ℝ, ℂ)` with limit `W_g u (x, ξ⁻¹)`. -/
theorem frwt_asymptotic_atZero_dilate_modulateCLM_of_sin_ne_zero {α : ℝ} (hsin : Real.sin α ≠ 0)
    {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L)
    (g : 𝓢(ℝ, ℂ)) :
    HasYPlusKernelConvergence
      (fun ε p ↦
        if hε : 0 < ε then
          (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I *
                ((frftCot α * (ε * p.1) ^ 2 / 2 - frftCsc α * ε ^ 2 * p.1 * p.2 : ℝ) : ℂ)) *
              frwtKernelDist α
                (modulateCLM (frftCsc α)
                  (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g))
                f (ε * p.1) (1 / (ε * p.2)))
        else 0)
      (fun p ↦ waveletDist g u p.1 p.2⁻¹)
      (𝓝[>] (0 : ℝ)) := by
  obtain ⟨hM_cont, hM_bd⟩ := frwt_dilate_modulate_mul_helpers α
  refine hasYPlusKernelConvergence_of_hasYKernelConvergence_mul
    (frst_dilateSq_abelian_atZero_of_sin_ne_zero hsin g hf) hM_cont hM_bd
    (hF_meas_dilate_modulate_halfPlane g f m L) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x ξ hξ
    simp only [hε, ↓reduceDIte, hε.ne']
    exact frwt_dilate_modulate_eq_mul_frst hsin g f m L hε hξ
  · intro x ξ hξ
    have hfrft : (frftConst α)⁻¹ * (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      rw [← frftConst_mul_sqrt_two_pi α, ← mul_assoc, inv_mul_cancel₀ (frftConst_ne_zero_all α),
        one_mul]
    have htest : modulateCLM ξ (stockwellTestSchwartz g x ξ) =
        (((Real.sqrt ξ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) • waveletTestSchwartz g x ξ⁻¹ := by
      ext t
      rw [modulateCLM_apply, modulateFun_apply, stockwellTestSchwartz_apply, smul_apply,
        smul_eq_mul, waveletTestSchwartz_apply_of_pos g x (inv_pos.mpr hξ) t,
        abs_of_pos hξ, Real.sqrt_inv, inv_inv, div_inv_eq_mul, mul_comm (t - x) ξ]
      have hexp : Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) = 1 := by
        rw [← Complex.exp_add, show Complex.I * (ξ : ℂ) * (t : ℂ) +
          -Complex.I * (ξ : ℂ) * (t : ℂ) = 0 by ring, Complex.exp_zero]
      have hs : Real.sqrt ξ * Real.sqrt ξ = ξ := Real.mul_self_sqrt hξ.le
      calc Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
            ((((ξ : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
              star (g (ξ * (t - x))) *
              Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)))
          = (((ξ : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
              star (g (ξ * (t - x))) *
              (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
                Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) := by ring
        _ = (((Real.sqrt ξ * Real.sqrt ξ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
              star (g (ξ * (t - x))) := by rw [hexp, mul_one, hs]; push_cast; ring
        _ = _ := by push_cast; ring
    rw [stockwellDist_def, distModulate_apply, htest, map_smul, smul_eq_mul, ← waveletDist_def]
    have h1 : (Real.sqrt ξ)⁻¹ * (Real.sqrt ξ / Real.sqrt (2 * Real.pi)) *
        Real.sqrt (2 * Real.pi) = 1 := by
      field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne',
        (Real.sqrt_pos.mpr hξ).ne']
    calc waveletDist g u x ξ⁻¹
        = (((Real.sqrt ξ)⁻¹ * (Real.sqrt ξ / Real.sqrt (2 * Real.pi)) *
            Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * waveletDist g u x ξ⁻¹ := by
          rw [h1, Complex.ofReal_one, one_mul]
      _ = (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt ξ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
            ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * waveletDist g u x ξ⁻¹ := by push_cast; ring
      _ = (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt ξ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
            ((frftConst α)⁻¹ * (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ)) *
            waveletDist g u x ξ⁻¹ := by rw [hfrft]
      _ = _ := by ring

/-- Classical `α = π / 2` specialization of Tempered Theorem 4.7. -/
theorem frwt_asymptotic_atZero_dilate_modulateCLM_pi_div_two
    {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L)
    (g : 𝓢(ℝ, ℂ)) :
    HasYPlusKernelConvergence
      (fun ε p ↦
        if hε : 0 < ε then
          (((ε ^ (m + 3 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((ε ^ 2 * p.1 * p.2 : ℝ) : ℂ)) *
            waveletDist
              (modulateCLM 1
                (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g))
              f (ε * p.1) (1 / (ε * p.2))
        else 0)
      (fun p ↦ waveletDist g u p.1 p.2⁻¹)
      (𝓝[>] (0 : ℝ)) := by
  have hcot : frftCot (Real.pi / 2) = 0 := by simp [frftCot_def, Real.cos_pi_div_two]
  have hcsc : frftCsc (Real.pi / 2) = 1 := by simp [frftCsc_def, Real.sin_pi_div_two]
  refine hasYPlusKernelConvergence_congr_halfPlane
    (frwt_asymptotic_atZero_dilate_modulateCLM_of_sin_ne_zero
      (by simp : Real.sin (Real.pi / 2) ≠ 0) hf g)
    ?_ (fun _ _ _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x ξ hξ
  have hpos : 0 < 1 / (ε * ξ) := by positivity
  have hfrwt_eq : frwtKernelDist (Real.pi / 2)
        (modulateCLM 1 (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g))
        f (ε * x) (1 / (ε * ξ)) =
      waveletDist
        (modulateCLM 1 (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g))
        f (ε * x) (1 / (ε * ξ)) := by
    rw [frwtKernelDist_def, waveletDist_def]
    congr 1; ext t
    simp only [frwtKernelSchwartz_apply_of_pos _ _ (ε * x) hpos t,
      waveletTestSchwartz_apply_of_pos _ (ε * x) hpos t, hcot, neg_zero, chirpFun_zero, mul_one]
  simp only [hε, ↓reduceDIte, hcot, hcsc, zero_mul, zero_div, zero_sub, one_mul]
  rw [hfrwt_eq]; push_cast; ring

end Papers.arxiv_2509_17909
