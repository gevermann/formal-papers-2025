module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Giovanni Giacomin, Enrico
   Valdinoci, "The Lévy flight foraging hypothesis: comparison between stationary distributions
   and anomalous diffusion", arXiv:2508.13487, https://arxiv.org/abs/2508.13487. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13487.Efficiency

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Convex Fourier Energy Bounds, Log-Weighted Tails, and Derivative of $g(s, r, T)$

This module proves the Fourier-analytic prerequisites from Appendix A of
`STATIONARY_REVISED.tex` (`arXiv:2508.13487`) needed for the
domain-scaling theorem:

* Plancherel and $L^\infty$ bounds for $\widehat{\chi}_\Omega$ (`\eqref{r043vfvdhhdfsHHHHHH}`).
* Elementary Herz convex Fourier energy bound (`Theorem 2 in [MR142978]`), proved directly via
  Plancherel, coordinate translation, and 1D `OrdConnected` interval slicing.
* Log-weighted integrability of $|\ln(2\pi\|\xi\|/r)|\,|\widehat{\chi}_\Omega(\xi)|^2$
  (`\eqref{bgtepqncpoz-7743v}`) and the dyadic tail bound $\mathcal{O}(1/r)$ (L1179–1186).
* Paley–Wiener positivity of $\int_{B_1 \setminus B_{1/2}} |\widehat{\chi}_\Omega(\xi)|^2\,d\xi$
  for bounded measurable $\Omega$ of positive measure.
* Continuity and differentiability of $s \mapsto g(s, r, T)$ with the splitting
  $\partial_s g(s, r, T) = 2(I + II)$ (`\eqref{so038v5b90riwoIIII}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13487

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real

/-! ### Plancherel and $L^\infty$ Bounds for $\widehat{\chi}_\Omega$ -/

section FourierIndicator

variable {n : ℕ}

private lemma integral_norm_sq_fourier_eq {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  set u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := hf₂.toLp f
  have hlhs : (inner ℂ (𝓕 u) (𝓕 u)).re = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
    rw [L2.inner_def]
    change Complex.reCLM (∫ ξ : EuclideanSpace ℝ (Fin n),
        inner ℂ ((𝓕 u : Lp ℂ 2 volume) ξ) ((𝓕 u : Lp ℂ 2 volume) ξ)) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝓕 u) (𝓕 u))]
    refine integral_congr_ae ?_
    filter_upwards [hf₁.coeFn_fourier_toLp hf₂] with ξ hξ
    rw [hξ, RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.reCLM_apply, Complex.ofReal_re]
  have hrhs : (inner ℂ u u).re = ∫ x, ‖f x‖ ^ 2 := by
    rw [L2.inner_def]
    change Complex.reCLM (∫ x : EuclideanSpace ℝ (Fin n),
        inner ℂ ((u : Lp ℂ 2 volume) x) ((u : Lp ℂ 2 volume) x)) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)]
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.reCLM_apply, Complex.ofReal_re]
  have hinner : (inner ℂ (𝓕 u) (𝓕 u)).re = (inner ℂ u u).re := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Lp.norm_fourier_eq u]
  rw [← hlhs, hinner, hrhs]

/-- The complex-valued indicator function of a measurable set of finite volume is integrable. -/
theorem integrable_indicator_complex {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hΩtop : volume Ω ≠ ⊤) :
    Integrable (Ω.indicator (fun _ ↦ (1 : ℂ))) :=
  (integrable_indicator_iff hΩ).mpr (integrableOn_const (C := (1 : ℂ)) hΩtop)

/-- The Fourier transform of the indicator of a measurable set of finite volume is continuous. -/
theorem continuous_fourier_indicator {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hΩtop : volume Ω ≠ ⊤) :
    Continuous (fun ξ ↦ 𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ) :=
  (integrable_indicator_complex hΩ hΩtop).continuous_fourier

/-- At the origin, the Fourier transform of $\chi_\Omega$ equals $|\Omega|$. -/
theorem fourier_indicator_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hΩtop : volume Ω ≠ ⊤) :
    𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) 0 = (volume.real Ω : ℂ) := by
  rw [Real.fourier_eq]
  have h : (fun x : EuclideanSpace ℝ (Fin n) ↦
      𝐞 (-⟪x, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ) • Ω.indicator (fun _ ↦ (1 : ℂ)) x) =
      fun x ↦ Complex.ofRealCLM (Ω.indicator (fun _ ↦ (1 : ℝ)) x) := by
    ext x; by_cases hx : x ∈ Ω <;> simp [hx]
  rw [h, Complex.ofRealCLM.integral_comp_comm
    ((integrable_indicator_iff hΩ).mpr (integrableOn_const (C := (1 : ℝ)) hΩtop))]
  have hind : (fun x : EuclideanSpace ℝ (Fin n) ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) x) =
      Ω.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) := rfl
  rw [hind, integral_indicator_one hΩ, Complex.ofRealCLM_apply]

/-- Pointwise $L^\infty$ bound $|\widehat{\chi}_\Omega(\xi)| \le |\Omega|$. -/
theorem norm_fourier_indicator_le (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ≤ volume.real Ω := by
  by_cases hInt : Integrable (Ω.indicator (fun _ ↦ (1 : ℂ)))
  · have hnorm := Real.norm_fourier_le_integral_norm (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ
    have h0 : ∫ x : EuclideanSpace ℝ (Fin n), ‖Ω.indicator (fun _ ↦ (1 : ℂ)) x‖ =
        (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖Ω.indicator (fun _ ↦ (1 : ℂ)) x‖ₑ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ norm_nonneg _)
        hInt.norm.aestronglyMeasurable]
      congr 1
      exact lintegral_congr fun x ↦ ofReal_norm _
    have hnull : NullMeasurableSet Ω volume := by
      have hmeas : NullMeasurable (Ω.indicator (fun _ ↦ (1 : ℂ))) volume :=
        hInt.aestronglyMeasurable.aemeasurable.nullMeasurable
      have hpre : Ω = Ω.indicator (fun _ ↦ (1 : ℂ)) ⁻¹' {(1 : ℂ)} := by
        ext x; by_cases hx : x ∈ Ω <;> simp [hx]
      rw [hpre]
      exact hmeas (measurableSet_singleton 1)
    have hle : (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖Ω.indicator (fun _ ↦ (1 : ℂ)) x‖ₑ) =
        volume Ω := by
      have hind : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖Ω.indicator (fun _ ↦ (1 : ℂ)) x‖ₑ) =
          Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x; by_cases hx : x ∈ Ω <;> simp [hx]
      rw [hind, lintegral_indicator₀ hnull, setLIntegral_const, one_mul]
    rw [h0, hle] at hnorm
    exact hnorm
  · have hnot : ¬ Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        𝐞 (-⟪x, ξ⟫_ℝ) • Ω.indicator (fun _ ↦ (1 : ℂ)) x) := by
      intro h
      apply hInt
      refine ⟨?_, h.hasFiniteIntegral.congr' (ae_of_all _ fun x ↦ by simp)⟩
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (𝐞 (⟪x, ξ⟫_ℝ) : ℂ)) := by
        have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (𝐞 (⟪x, ξ⟫_ℝ) : ℂ)) =
            fun x ↦ Complex.exp (↑(2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I) := by
          ext x; exact Real.fourierChar_apply ⟪x, ξ⟫_ℝ
        rw [heq]; fun_prop
      refine (hcont.aestronglyMeasurable.smul h.aestronglyMeasurable).congr
        (ae_of_all _ fun x ↦ ?_)
      change 𝐞 (⟪x, ξ⟫_ℝ) • 𝐞 (-⟪x, ξ⟫_ℝ) • Ω.indicator (fun _ ↦ (1 : ℂ)) x = _
      rw [← mul_smul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_smul]
    rw [Real.fourier_eq, integral_undef hnot, norm_zero]
    exact measureReal_nonneg

/-- Square integrability of $\widehat{\chi}_\Omega$ when $\Omega$ is measurable of finite
volume. -/
theorem integrable_norm_sq_fourier_indicator {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hΩtop : volume Ω ≠ ⊤) :
    Integrable (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) := by
  set f : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  have hf₁ : Integrable f := integrable_indicator_complex hΩ hΩtop
  have hf₂ : MemLp f 2 volume :=
    memLp_indicator_const 2 hΩ.nullMeasurableSet (1 : ℂ) (Or.inr hΩtop)
  exact ((hf₁.memLp_fourier_two hf₂).integrable_norm_rpow (by norm_num)
    ENNReal.ofNat_ne_top).congr
    (ae_of_all _ fun ξ ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two])

/-- Plancherel identity for the indicator function:
$\int_{\mathbb{R}^n} |\widehat{\chi}_\Omega(\xi)|^2\,d\xi = |\Omega|$. -/
theorem integral_norm_sq_fourier_indicator {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hΩtop : volume Ω ≠ ⊤) :
    ∫ ξ, ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 = volume.real Ω := by
  set f : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  have hf₁ : Integrable f := integrable_indicator_complex hΩ hΩtop
  have hf₂ : MemLp f 2 volume :=
    memLp_indicator_const 2 hΩ.nullMeasurableSet (1 : ℂ) (Or.inr hΩtop)
  rw [integral_norm_sq_fourier_eq hf₁ hf₂]
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖f x‖ ^ 2) =
      Ω.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) := by
    ext x; by_cases hx : x ∈ Ω <;> simp [f, hx]
  rw [heq, integral_indicator_one hΩ]

/-- For a bounded measurable set $\Omega$ of positive volume, $|\widehat{\chi}_\Omega|$ stays at
least $|\Omega| / 2$ on small dilates of the unit ball. -/
theorem exists_fourier_indicator_ge_half_volume {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hΩpos : 0 < volume Ω) (hΩbdd : Bornology.IsBounded Ω) :
    ∃ rΩ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 rΩ,
      ∀ η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        volume.real Ω / 2 ≤ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ((r / (2 * Real.pi)) • η)‖ := by
  have hΩtop : volume Ω ≠ ⊤ := hΩbdd.measure_lt_top.ne
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩpos.ne' hΩtop
  have hcont : Continuous (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖) :=
    (continuous_fourier_indicator hΩ hΩtop).norm
  have h0 : ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) 0‖ = volume.real Ω := by
    rw [fourier_indicator_zero hΩ hΩtop, Complex.norm_real,
      Real.norm_of_nonneg measureReal_nonneg]
  have hnhds : ∀ᶠ ξ in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      volume.real Ω / 2 < ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ :=
    hcont.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [h0]; linarith))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  refine ⟨min (1 / 2) δ, ⟨lt_min (by norm_num) hδpos, (min_le_left _ _).trans_lt (by norm_num)⟩,
    fun r hr η hη ↦ ?_⟩
  have hrpos : 0 < r := hr.1
  have hmem : (r / (2 * Real.pi)) • η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    calc (r / (2 * Real.pi)) * ‖η‖ ≤ r / (2 * Real.pi) :=
          mul_le_of_le_one_right (by positivity) (mem_ball_zero_iff.mp hη).le
      _ < r := div_lt_self hrpos hpi
      _ < δ := hr.2.trans_le (min_le_right _ _)
  exact (hδ _ hmem).le

end FourierIndicator

/-! ### Elementary Herz Convex Fourier Energy Bound -/

section HerzEnergyBound

variable {n : ℕ}

private lemma norm_sq_fourierChar_sub_one (θ : ℝ) :
    ‖(𝐞 (2 * (θ / (2 * Real.pi))) : ℂ) - 1‖ ^ 2 = 4 * Real.sin θ ^ 2 := by
  have harg : 2 * Real.pi * (2 * (θ / (2 * Real.pi))) = 2 * θ := by field_simp
  rw [Real.fourierChar_apply, harg, Complex.exp_mul_I]
  have hexp : Complex.cos (↑(2 * θ) : ℂ) + Complex.sin (↑(2 * θ) : ℂ) * Complex.I - 1 =
      ((Real.cos (2 * θ) - 1 : ℝ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hexp, Complex.sq_norm, Complex.normSq_add_mul_I, Real.cos_two_mul, Real.sin_two_mul]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcos : 2 * Real.cos θ ^ 2 - 1 - 1 = -2 * Real.sin θ ^ 2 := by linarith
  rw [hcos]
  calc (-2 * Real.sin θ ^ 2) ^ 2 + (2 * Real.sin θ * Real.cos θ) ^ 2
      = 4 * Real.sin θ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = 4 * Real.sin θ ^ 2 := by rw [hsc, mul_one]

private lemma fourier_indicator_translate_sub {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hΩtop : volume Ω ≠ ⊤) (v ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
        Ω.indicator (fun _ ↦ (1 : ℂ)) (x + v) - Ω.indicator (fun _ ↦ (1 : ℂ)) x) ξ =
      ((𝐞 ⟪v, ξ⟫_ℝ : ℂ) - 1) * 𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ := by
  set χ : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  have hχ : Integrable χ := integrable_indicator_complex hΩ hΩtop
  have hχv : Integrable (fun x ↦ χ (x + v)) := hχ.comp_add_right v
  change 𝓕 ((fun x ↦ χ (x + v)) - χ) ξ = ((𝐞 ⟪v, ξ⟫_ℝ : ℂ) - 1) * 𝓕 χ ξ
  rw [hχv.fourier_sub hχ, Pi.sub_apply]
  have hshift : 𝓕 (fun x ↦ χ (x + v)) ξ = (𝐞 ⟪v, ξ⟫_ℝ : ℂ) * 𝓕 χ ξ := by
    rw [Real.fourier_eq, Real.fourier_eq]
    have hcov := MeasureTheory.integral_add_right_eq_self
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun y : EuclideanSpace ℝ (Fin n) ↦ 𝐞 (-⟪y - v, ξ⟫_ℝ) • χ y) v
    have hcongr : (fun x : EuclideanSpace ℝ (Fin n) ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • χ (x + v)) =
        fun x ↦ 𝐞 (-⟪x + v - v, ξ⟫_ℝ) • χ (x + v) := by
      ext x; simp only [add_sub_cancel_right]
    rw [hcongr, hcov]
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ 𝐞 (-⟪y - v, ξ⟫_ℝ) • χ y) =
        fun y ↦ (𝐞 ⟪v, ξ⟫_ℝ : ℂ) • (𝐞 (-⟪y, ξ⟫_ℝ) • χ y) := by
      ext y
      have hchar : 𝐞 (-⟪y - v, ξ⟫_ℝ) = 𝐞 ⟪v, ξ⟫_ℝ * 𝐞 (-⟪y, ξ⟫_ℝ) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; rw [inner_sub_left]; ring
      rw [hchar, mul_smul, Circle.smul_def]
    rw [heq, integral_smul, smul_eq_mul]
  rw [hshift]; ring

private lemma volume_symmDiff_shift_ordConnected_le {A : Set ℝ} (hA_ord : A.OrdConnected)
    (hA_bddL : BddBelow A) (hA_bddU : BddAbove A) {h : ℝ} (hh : 0 ≤ h) :
    volume (symmDiff A ((· + h) ⁻¹' A)) ≤ ENNReal.ofReal (2 * h) := by
  by_cases hne : A.Nonempty
  · set a := sInf A
    set b := sSup A
    have hIoo : Ioo a b ⊆ A := fun t ⟨hat, htb⟩ ↦ by
      obtain ⟨u, hu, hut⟩ := (csInf_lt_iff hA_bddL hne).mp hat
      obtain ⟨v, hv, htv⟩ := (lt_csSup_iff hA_bddU hne).mp htb
      exact hA_ord.out hu hv ⟨hut.le, htv.le⟩
    have hsub1 : A \ (· + h) ⁻¹' A ⊆ Icc (b - h) b := fun t ⟨htA, htnh⟩ ↦ by
      have ha_lt : a < t + h := by
        rcases eq_or_lt_of_le ((csInf_le hA_bddL htA).trans (le_add_of_nonneg_right hh)) with
          hEq | hlt
        · have h0 : h = 0 := by linarith [csInf_le hA_bddL htA]
          subst h0; exact absurd htA (by simpa using htnh)
        · exact hlt
      have hbt : b ≤ t + h := by
        by_contra hlt; exact htnh (hIoo ⟨ha_lt, not_le.mp hlt⟩)
      exact ⟨by linarith, le_csSup hA_bddU htA⟩
    have hsub2 : ((· + h) ⁻¹' A) \ A ⊆ Icc (a - h) a := fun t ⟨htA, htna⟩ ↦ by
      have htb : t < b := by
        rcases eq_or_lt_of_le ((le_add_of_nonneg_right hh).trans (le_csSup hA_bddU htA)) with
          hEq | hlt
        · have h0 : h = 0 := by linarith [le_csSup hA_bddU htA]
          subst h0; exact absurd htA (by simpa using htna)
        · exact hlt
      have hta : t ≤ a := by
        by_contra hlt; exact htna (hIoo ⟨not_le.mp hlt, htb⟩)
      exact ⟨by linarith [csInf_le hA_bddL htA], hta⟩
    have hv1 : volume (A \ (· + h) ⁻¹' A) ≤ ENNReal.ofReal h :=
      (measure_mono hsub1).trans_eq (by rw [Real.volume_Icc]; ring_nf)
    have hv2 : volume (((· + h) ⁻¹' A) \ A) ≤ ENNReal.ofReal h :=
      (measure_mono hsub2).trans_eq (by rw [Real.volume_Icc]; ring_nf)
    calc volume (symmDiff A ((· + h) ⁻¹' A))
        ≤ volume (A \ (· + h) ⁻¹' A) + volume (((· + h) ⁻¹' A) \ A) := measure_union_le _ _
      _ ≤ ENNReal.ofReal h + ENNReal.ofReal h := add_le_add hv1 hv2
      _ = ENNReal.ofReal (2 * h) := by rw [← ENNReal.ofReal_add hh hh, two_mul]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne; simp

private lemma volume_symmDiff_shift_coord_le {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩmeas : MeasurableSet Ω) (hΩconv : Convex ℝ Ω) {M : ℝ} (hM : 0 ≤ M)
    (hΩM : ∀ x ∈ Ω, ‖x‖ ≤ M) (i : Fin (m + 1)) {h : ℝ} (hh : 0 ≤ h) :
    volume (symmDiff Ω ((fun x ↦ x + h • EuclideanSpace.single i 1) ⁻¹' Ω)) ≤
      ENNReal.ofReal (2 * h * (2 * M) ^ m) := by
  set v : EuclideanSpace ℝ (Fin (m + 1)) := h • EuclideanSpace.single i 1
  set T : Set (EuclideanSpace ℝ (Fin (m + 1))) := symmDiff Ω ((fun x ↦ x + v) ⁻¹' Ω)
  have hTmeas : MeasurableSet T :=
    hΩmeas.symmDiff (hΩmeas.preimage (continuous_id.add continuous_const).measurable)
  set e₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  set e₂ : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  set Ψ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) := e₁.trans e₂
  have hΨ_mp : MeasurePreserving Ψ volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
  rw [← hΨ_mp.symm.measure_preimage hTmeas.nullMeasurableSet,
    Measure.prod_apply_symm (Ψ.symm.measurable hTmeas)]
  have hΨ_i : ∀ t : ℝ, ∀ y : Fin m → ℝ, (Ψ.symm (t, y)) i = t := fun t y ↦ by
    simp [Ψ, e₁, e₂]
  have hΨ_succ : ∀ t : ℝ, ∀ y : Fin m → ℝ, ∀ j : Fin m,
      (Ψ.symm (t, y)) (i.succAbove j) = y j := fun t y j ↦ by
    simp [Ψ, e₁, e₂]
  set box : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m ↦ Icc (-M) M)
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hsec_bound : ∀ y : Fin m → ℝ,
      volume {t : ℝ | Ψ.symm (t, y) ∈ T} ≤
        box.indicator (fun _ ↦ ENNReal.ofReal (2 * h)) y := fun y ↦ by
    set S : Set ℝ := {t : ℝ | Ψ.symm (t, y) ∈ Ω}
    have hΨ_shift : ∀ t : ℝ, Ψ.symm (t, y) + v = Ψ.symm (t + h, y) := fun t ↦ by
      apply (WithLp.equiv 2 (Fin (m + 1) → ℝ)).injective
      ext k
      by_cases hk : k = i
      · subst hk; simp [hΨ_i, v]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [hΨ_succ, v, Fin.succAbove_ne]
    have hsec_eq : {t : ℝ | Ψ.symm (t, y) ∈ T} = symmDiff S ((· + h) ⁻¹' S) := by
      ext t
      simp only [mem_ofPred_eq, T, symmDiff_def, Set.mem_union, Set.mem_sdiff, mem_preimage, S,
        hΨ_shift]
    rw [hsec_eq]
    by_cases hy : y ∈ box
    · rw [indicator_of_mem hy]
      have hS_conv : Convex ℝ S := fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
        have hcomb : Ψ.symm (a * t₁ + b * t₂, y) = a • Ψ.symm (t₁, y) + b • Ψ.symm (t₂, y) := by
          apply (WithLp.equiv 2 (Fin (m + 1) → ℝ)).injective
          ext k
          by_cases hk : k = i
          · subst hk; simp [hΨ_i]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
            change (Ψ.symm (a * t₁ + b * t₂, y)) (i.succAbove j) =
              a * (Ψ.symm (t₁, y)) (i.succAbove j) + b * (Ψ.symm (t₂, y)) (i.succAbove j)
            rw [hΨ_succ, hΨ_succ, hΨ_succ]
            calc y j = 1 * y j := (one_mul _).symm
              _ = (a + b) * y j := by rw [hab]
              _ = a * y j + b * y j := add_mul a b (y j)
        change Ψ.symm (a * t₁ + b * t₂, y) ∈ Ω
        rw [hcomb]
        exact hΩconv ht₁ ht₂ ha hb hab
      have hS_sub : S ⊆ Icc (-M) M := fun t ht ↦ by
        have hi : ‖(Ψ.symm (t, y)) i‖ ≤ M :=
          (PiLp.norm_apply_le _ i).trans (hΩM (Ψ.symm (t, y)) ht)
        rw [hΨ_i, Real.norm_eq_abs, abs_le] at hi
        exact hi
      exact volume_symmDiff_shift_ordConnected_le (convex_iff_ordConnected.mp hS_conv)
        ⟨-M, fun _ ht ↦ (hS_sub ht).1⟩ ⟨M, fun _ ht ↦ (hS_sub ht).2⟩ hh
    · rw [indicator_of_notMem hy]
      have hS_empty : S = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro t ht
        apply hy
        intro j _
        have hj : ‖(Ψ.symm (t, y)) (i.succAbove j)‖ ≤ M :=
          (PiLp.norm_apply_le _ (i.succAbove j)).trans (hΩM (Ψ.symm (t, y)) ht)
        rw [hΨ_succ, Real.norm_eq_abs, abs_le] at hj
        exact hj
      rw [hS_empty]; simp
  calc ∫⁻ y : Fin m → ℝ, volume {t : ℝ | Ψ.symm (t, y) ∈ T}
      ≤ ∫⁻ y : Fin m → ℝ, box.indicator (fun _ ↦ ENNReal.ofReal (2 * h)) y :=
        lintegral_mono hsec_bound
    _ = ENNReal.ofReal (2 * h) * volume box := by
        rw [lintegral_indicator hbox_meas, setLIntegral_const]
    _ = ENNReal.ofReal (2 * h * (2 * M) ^ m) := by
        have hbox_vol : volume box = ENNReal.ofReal ((2 * M) ^ m) := by
          rw [show (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
            Measure.pi_pi]
          simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (by positivity)]
        rw [hbox_vol, ← ENNReal.ofReal_mul (by positivity)]

/-- **Herz's convex Fourier energy bound** (`Theorem 2 in [MR142978]`): for $n \ge 1$ and any
bounded measurable convex set $\Omega \subset \mathbb{R}^n$,
$\int_{B_R} |\xi|^2 |\widehat{\chi}_\Omega(\xi)|^2\,d\xi \le C R$ for all $R > 0$. -/
theorem exists_setIntegral_ball_norm_sq_fourier_indicator_le (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩbdd : Bornology.IsBounded Ω)
    (hΩmeas : MeasurableSet Ω) (hΩconv : Convex ℝ Ω) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, 0 < R →
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖ξ‖ ^ 2 * ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 ≤ C * R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨M, hM1, hΩM⟩ := hΩbdd.subset_closedBall_lt (1 : ℝ) (0 : EuclideanSpace ℝ (Fin (m + 1)))
  have hM0 : 0 ≤ M := by linarith
  have hΩM' : ∀ x ∈ Ω, ‖x‖ ≤ M := fun x hx ↦ mem_closedBall_zero_iff.mp (hΩM hx)
  have hΩtop : volume Ω ≠ ⊤ := hΩbdd.measure_lt_top.ne
  refine ⟨((m + 1 : ℝ) * (2 * M) ^ m) / 4, by positivity, fun R hR ↦ ?_⟩
  set χ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  have hχ : Integrable χ := integrable_indicator_complex hΩmeas hΩtop
  have hχ_cont : Continuous (𝓕 χ) := continuous_fourier_indicator hΩmeas hΩtop
  have hcoord : ∀ i : Fin (m + 1),
      (4 / R ^ 2) * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          (ξ i) ^ 2 * ‖𝓕 χ ξ‖ ^ 2 ≤
        (2 * M) ^ m / R := fun i ↦ by
    set h : ℝ := (2 * R)⁻¹
    have hh : 0 ≤ h := by positivity
    set v : EuclideanSpace ℝ (Fin (m + 1)) := h • EuclideanSpace.single i 1
    set g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ := fun x ↦ χ (x + v) - χ x
    have hg₁ : Integrable g := (hχ.comp_add_right v).sub hχ
    have hχ₂ : MemLp χ 2 volume :=
      memLp_indicator_const 2 hΩmeas.nullMeasurableSet (1 : ℂ) (Or.inr hΩtop)
    have hg₂ : MemLp g 2 volume :=
      (hχ₂.comp_measurePreserving (measurePreserving_add_right volume v)).sub hχ₂
    have hg_int : Integrable (fun ξ ↦ ‖𝓕 g ξ‖ ^ 2) :=
      ((hg₁.memLp_fourier_two hg₂).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).congr
        (ae_of_all _ fun ξ ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two])
    have hg_fourier : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
        ‖𝓕 g ξ‖ ^ 2 = 4 * Real.sin (Real.pi * h * ξ i) ^ 2 * ‖𝓕 χ ξ‖ ^ 2 := fun ξ ↦ by
      rw [fourier_indicator_translate_sub hΩmeas hΩtop v ξ, norm_mul, mul_pow]
      have hinner : ⟪v, ξ⟫_ℝ = h * ξ i := by
        rw [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [hinner, show h * ξ i = 2 * ((Real.pi * h * ξ i) / (2 * Real.pi)) by field_simp,
        norm_sq_fourierChar_sub_one (Real.pi * h * ξ i)]
    have hpt : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        (4 / R ^ 2) * ((ξ i) ^ 2 * ‖𝓕 χ ξ‖ ^ 2) ≤ ‖𝓕 g ξ‖ ^ 2 := fun ξ hξ ↦ by
      rw [hg_fourier ξ]
      have hξR : |ξ i| ≤ R := by
        have h1 : |ξ i| ≤ ‖ξ‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
        exact h1.trans (mem_ball_zero_iff.mp hξ).le
      have hθ : |Real.pi * h * ξ i| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hh]
        calc Real.pi * (2 * R)⁻¹ * |ξ i| ≤ Real.pi * (2 * R)⁻¹ * R := by gcongr
          _ = Real.pi / 2 := by field_simp [hR.ne']
      have hsin := Real.mul_abs_le_abs_sin hθ
      have hlhs_sin : |ξ i| / R = 2 / Real.pi * |Real.pi * h * ξ i| := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hh]
        change |ξ i| / R = 2 / Real.pi * (Real.pi * (2 * R)⁻¹ * |ξ i|)
        field_simp [Real.pi_pos.ne', hR.ne']
      rw [← hlhs_sin] at hsin
      have hsq : (ξ i) ^ 2 / R ^ 2 ≤ Real.sin (Real.pi * h * ξ i) ^ 2 := by
        have hsq' := pow_le_pow_left₀ (by positivity) hsin 2
        rwa [div_pow, sq_abs, sq_abs] at hsq'
      calc (4 / R ^ 2) * ((ξ i) ^ 2 * ‖𝓕 χ ξ‖ ^ 2)
          = (4 * ((ξ i) ^ 2 / R ^ 2)) * ‖𝓕 χ ξ‖ ^ 2 := by ring
        _ ≤ (4 * Real.sin (Real.pi * h * ξ i) ^ 2) * ‖𝓕 χ ξ‖ ^ 2 := by gcongr
    have hcont_i : Continuous (fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (ξ i) ^ 2 * ‖𝓕 χ ξ‖ ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i).pow 2).mul (hχ_cont.norm.pow 2)
    have hint_i : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (ξ i) ^ 2 * ‖𝓕 χ ξ‖ ^ 2) (Metric.ball 0 R) volume :=
      (hcont_i.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        Metric.ball_subset_closedBall
    have hg_symm : ∫ x, ‖g x‖ ^ 2 =
        (volume (symmDiff Ω ((fun x ↦ x + v) ⁻¹' Ω))).toReal := by
      set S := symmDiff Ω ((fun x ↦ x + v) ⁻¹' Ω)
      have hSmeas : MeasurableSet S :=
        hΩmeas.symmDiff (hΩmeas.preimage (continuous_id.add continuous_const).measurable)
      have heq : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖g x‖ ^ 2) =
          S.indicator (1 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
        ext x
        by_cases hx1 : x + v ∈ Ω <;> by_cases hx2 : x ∈ Ω <;>
          simp [g, χ, S, symmDiff_def, hx1, hx2]
      rw [heq, integral_indicator_one hSmeas, Measure.real_def]
    have hvol_real : (volume (symmDiff Ω ((fun x ↦ x + v) ⁻¹' Ω))).toReal ≤ (2 * M) ^ m / R := by
      have hvol_le := volume_symmDiff_shift_coord_le hΩmeas hΩconv hM0 hΩM' i hh
      calc (volume (symmDiff Ω ((fun x ↦ x + v) ⁻¹' Ω))).toReal
          ≤ (ENNReal.ofReal (2 * h * (2 * M) ^ m)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
        _ = 2 * h * (2 * M) ^ m := ENNReal.toReal_ofReal (by positivity)
        _ = (2 * M) ^ m / R := by
            change 2 * (2 * R)⁻¹ * (2 * M) ^ m = (2 * M) ^ m / R
            field_simp [hR.ne']
    calc (4 / R ^ 2) * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          (ξ i) ^ 2 * ‖𝓕 χ ξ‖ ^ 2
        = ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
            (4 / R ^ 2) * ((ξ i) ^ 2 * ‖𝓕 χ ξ‖ ^ 2) := (integral_const_mul _ _).symm
      _ ≤ ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖𝓕 g ξ‖ ^ 2 :=
          setIntegral_mono_on (hint_i.const_mul _) hg_int.integrableOn measurableSet_ball hpt
      _ ≤ ∫ ξ, ‖𝓕 g ξ‖ ^ 2 :=
          setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ = (volume (symmDiff Ω ((fun x ↦ x + v) ⁻¹' Ω))).toReal :=
          (integral_norm_sq_fourier_eq hg₁ hg₂).trans hg_symm
      _ ≤ (2 * M) ^ m / R := hvol_real
  have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (ξ i) ^ 2 * ‖𝓕 χ ξ‖ ^ 2)
        (Metric.ball 0 R) volume := fun i _ ↦ by
    have hcont_i : Continuous (fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (ξ i) ^ 2 * ‖𝓕 χ ξ‖ ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i).pow 2).mul (hχ_cont.norm.pow 2)
    exact (hcont_i.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  have hnorm_sum : (fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖ξ‖ ^ 2 * ‖𝓕 χ ξ‖ ^ 2) =
      fun ξ ↦ ∑ i : Fin (m + 1), (ξ i) ^ 2 * ‖𝓕 χ ξ‖ ^ 2 := by
    ext ξ; rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs, Finset.sum_mul]
  have hsum_le : (4 / R ^ 2) * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
      ‖ξ‖ ^ 2 * ‖𝓕 χ ξ‖ ^ 2 ≤ ((m + 1 : ℝ) * (2 * M) ^ m) / R := by
    rw [hnorm_sum]
    rw [MeasureTheory.integral_finsetSum _ hsum_int, Finset.mul_sum]
    calc ∑ i : Fin (m + 1), (4 / R ^ 2) *
          ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, (ξ i) ^ 2 * ‖𝓕 χ ξ‖ ^ 2
        ≤ ∑ _i : Fin (m + 1), (2 * M) ^ m / R := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ((m + 1 : ℝ) * (2 * M) ^ m) / R := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          ring
  have hR2 : 0 < R ^ 2 / 4 := by positivity
  calc ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖ξ‖ ^ 2 * ‖𝓕 χ ξ‖ ^ 2
      = (R ^ 2 / 4) * ((4 / R ^ 2) *
          ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖ξ‖ ^ 2 * ‖𝓕 χ ξ‖ ^ 2) := by
          field_simp [hR.ne']
    _ ≤ (R ^ 2 / 4) * (((m + 1 : ℝ) * (2 * M) ^ m) / R) :=
        mul_le_mul_of_nonneg_left hsum_le hR2.le
    _ = ((m + 1 : ℝ) * (2 * M) ^ m) / 4 * R := by field_simp [hR.ne']

end HerzEnergyBound

/-! ### Log-Weighted Integrability and Dyadic Tail Bound -/

section LogTail

variable {n : ℕ}

/-- Local integrability of $x \mapsto -\ln\|x\|$ on the unit ball $B_1 \subset \mathbb{R}^n$ for
$n \ge 1$. -/
theorem integrableOn_neg_log_norm_ball (hn : 0 < n) :
    IntegrableOn (fun η : EuclideanSpace ℝ (Fin n) ↦ -Real.log ‖η‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  have hdim_ge : (1 : ℝ) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by exact_mod_cast hdim
  have hpow : LocallyIntegrable
      (fun η : EuclideanSpace ℝ (Fin n) ↦ 2 * ‖η‖ ^ (-(1 / 2 : ℝ))) volume :=
    locallyIntegrable_of_norm_le_rpow (C := 2) (α := 1 / 2) hdim (by linarith)
      (.of_forall fun η ↦ by rw [Real.norm_of_nonneg (by positivity)])
      (by fun_prop : Measurable _).aestronglyMeasurable
  have hloc : LocallyIntegrable (fun η : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖η‖) volume := by
    refine (hpow.add continuous_norm.locallyIntegrable).mono
      (by fun_prop :
        Measurable fun η : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖η‖).aestronglyMeasurable
      (.of_forall fun η ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_of_nonneg (by positivity), abs_le]
    have hlow := Real.neg_rpow_div_le_log (norm_nonneg η) (ε := 1 / 2) (by norm_num)
    constructor <;> linarith [Real.log_le_self (norm_nonneg η), norm_nonneg η,
      Real.rpow_nonneg (norm_nonneg η) (-(1 / 2))]
  exact (hloc.neg.integrableOn_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).mono_set
    Metric.ball_subset_closedBall

private def dyadicShell (n : ℕ) (r₀ : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ (k + 1) * r₀) \
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k * r₀)

private lemma measurableSet_dyadicShell (n : ℕ) (r₀ : ℝ) (k : ℕ) :
    MeasurableSet (dyadicShell n r₀ k) :=
  measurableSet_ball.diff measurableSet_ball

private lemma pairwise_disjoint_dyadicShell {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Pairwise (Function.onFun Disjoint (dyadicShell n r₀)) := by
  intro j k hjk
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro ξ hξj hξk
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
    have h1 : ‖ξ‖ < (2 : ℝ) ^ (j + 1) * r₀ := mem_ball_zero_iff.mp hξj.1
    have h2 : (2 : ℝ) ^ k * r₀ ≤ ‖ξ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hξk.2)
    linarith [mul_le_mul_of_nonneg_right hpow hr₀.le]
  · have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
    have h1 : ‖ξ‖ < (2 : ℝ) ^ (k + 1) * r₀ := mem_ball_zero_iff.mp hξk.1
    have h2 : (2 : ℝ) ^ j * r₀ ≤ ‖ξ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hξj.2)
    linarith [mul_le_mul_of_nonneg_right hpow hr₀.le]

private lemma compl_ball_eq_iUnion_dyadicShell {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀)ᶜ = ⋃ k : ℕ, dyadicShell n r₀ k := by
  classical
  ext ξ
  rw [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_iUnion]
  constructor
  · intro hle
    have hratio : 1 ≤ ‖ξ‖ / r₀ := (one_le_div hr₀).mpr hle
    have hex : ∃ m : ℕ, ‖ξ‖ / r₀ < (2 : ℝ) ^ m :=
      pow_unbounded_of_one_lt (‖ξ‖ / r₀) (by norm_num)
    set m := Nat.find hex
    have hm : ‖ξ‖ / r₀ < (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, pow_zero] at hm; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hk_le : (2 : ℝ) ^ k ≤ ‖ξ‖ / r₀ :=
      not_lt.mp (Nat.find_min hex (by change k < m; rw [hk]; exact Nat.lt_succ_self k))
    refine ⟨k, ?_, ?_⟩
    · rw [mem_ball_zero_iff, ← div_lt_iff₀ hr₀]; simpa [hk] using hm
    · rw [mem_ball_zero_iff, not_lt]; exact (le_div_iff₀ hr₀).mp hk_le
  · rintro ⟨k, _, hk⟩
    rw [mem_ball_zero_iff, not_lt] at hk
    calc r₀ = 1 * r₀ := (one_mul r₀).symm
      _ ≤ (2 : ℝ) ^ k * r₀ := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) hr₀.le
      _ ≤ ‖ξ‖ := hk

private lemma summable_succ_mul_half_pow :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
  have hs0 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0 (r := 1 / 2) (by norm_num)
  have hs1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 2) (by norm_num)
  simpa [add_mul] using hs1.add hs0

private lemma tsum_succ_mul_half_pow_pos :
    0 < ∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k :=
  summable_succ_mul_half_pow.tsum_pos (fun k ↦ by positivity) 0 (by norm_num)

private lemma lintegral_compl_ball_log_div_le (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩbdd : Bornology.IsBounded Ω)
    (hΩmeas : MeasurableSet Ω) (hΩconv : Convex ℝ Ω) :
    ∃ C₀ > (0 : ℝ), ∀ r₀ : ℝ, 0 < r₀ →
      (∫⁻ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀)ᶜ,
        ENNReal.ofReal (Real.log (‖ξ‖ / r₀) *
          ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)) ≤
        ENNReal.ofReal ((2 * Real.log 2 * C₀ *
          (∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) / r₀) := by
  obtain ⟨C₀, hC₀, hherz⟩ :=
    exists_setIntegral_ball_norm_sq_fourier_indicator_le hn hΩbdd hΩmeas hΩconv
  refine ⟨C₀, hC₀, fun r₀ hr₀ ↦ ?_⟩
  have hΩtop : volume Ω ≠ ⊤ := hΩbdd.measure_lt_top.ne
  set χ : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  have hχ_cont : Continuous (𝓕 χ) := continuous_fourier_indicator hΩmeas hΩtop
  rw [compl_ball_eq_iUnion_dyadicShell hr₀,
    MeasureTheory.lintegral_iUnion (measurableSet_dyadicShell n r₀)
      (pairwise_disjoint_dyadicShell hr₀)]
  have hterm : ∀ k : ℕ,
      (∫⁻ ξ in dyadicShell n r₀ k, ENNReal.ofReal (Real.log (‖ξ‖ / r₀) * ‖𝓕 χ ξ‖ ^ 2)) ≤
        ENNReal.ofReal ((2 * Real.log 2 * C₀ / r₀) *
          (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) := fun k ↦ by
    set R : ℝ := (2 : ℝ) ^ (k + 1) * r₀
    have hR : 0 < R := by positivity
    set α : ℝ := ((k : ℝ) + 1) * Real.log 2 / ((2 : ℝ) ^ k * r₀) ^ 2
    have hα : 0 ≤ α := by positivity
    have hpt : ∀ ξ ∈ dyadicShell n r₀ k,
        ENNReal.ofReal (Real.log (‖ξ‖ / r₀) * ‖𝓕 χ ξ‖ ^ 2) ≤
          ENNReal.ofReal (α * (‖ξ‖ ^ 2 * ‖𝓕 χ ξ‖ ^ 2)) := fun ξ hξ ↦ by
      apply ENNReal.ofReal_le_ofReal
      have hlo : (2 : ℝ) ^ k * r₀ ≤ ‖ξ‖ := by
        simpa [dyadicShell, mem_ball_zero_iff] using hξ.2
      have hhi : ‖ξ‖ < (2 : ℝ) ^ (k + 1) * r₀ := mem_ball_zero_iff.mp hξ.1
      have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) hlo
      have hlog_le : Real.log (‖ξ‖ / r₀) ≤ ((k : ℝ) + 1) * Real.log 2 := by
        calc Real.log (‖ξ‖ / r₀) ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
              Real.log_le_log (div_pos hξ_pos hr₀) ((div_le_iff₀ hr₀).mpr hhi.le)
          _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 1)
          _ = ((k : ℝ) + 1) * Real.log 2 := by push_cast; ring
      have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) hα
      have halg : α * ((2 : ℝ) ^ k * r₀) ^ 2 = ((k : ℝ) + 1) * Real.log 2 := by
        dsimp only [α]; field_simp
      rw [halg] at hmul
      calc Real.log (‖ξ‖ / r₀) * ‖𝓕 χ ξ‖ ^ 2
          ≤ (α * ‖ξ‖ ^ 2) * ‖𝓕 χ ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hlog_le.trans hmul) (sq_nonneg _)
        _ = α * (‖ξ‖ ^ 2 * ‖𝓕 χ ξ‖ ^ 2) := by ring
    have hmono :
        (∫⁻ ξ in dyadicShell n r₀ k, ENNReal.ofReal (Real.log (‖ξ‖ / r₀) * ‖𝓕 χ ξ‖ ^ 2)) ≤
          ∫⁻ ξ in Metric.ball 0 R, ENNReal.ofReal (α * (‖ξ‖ ^ 2 * ‖𝓕 χ ξ‖ ^ 2)) :=
      (setLIntegral_mono' (measurableSet_dyadicShell n r₀ k) hpt).trans
        (lintegral_mono_set fun _ h ↦ h.1)
    have hint_ball : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        α * (‖ξ‖ ^ 2 * ‖𝓕 χ ξ‖ ^ 2)) (Metric.ball 0 R) volume :=
      ((continuous_const.mul ((continuous_norm.pow 2).mul
        (hχ_cont.norm.pow 2))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
    have hball_eq :
        (∫⁻ ξ in Metric.ball 0 R, ENNReal.ofReal (α * (‖ξ‖ ^ 2 * ‖𝓕 χ ξ‖ ^ 2))) =
          ENNReal.ofReal (∫ ξ in Metric.ball 0 R, α * (‖ξ‖ ^ 2 * ‖𝓕 χ ξ‖ ^ 2)) :=
      (ofReal_integral_eq_lintegral_ofReal hint_ball (ae_of_all _ fun _ ↦ by positivity)).symm
    have hherz_le : ∫ ξ in Metric.ball 0 R, α * (‖ξ‖ ^ 2 * ‖𝓕 χ ξ‖ ^ 2) ≤
        (2 * Real.log 2 * C₀ / r₀) * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
      rw [integral_const_mul]
      calc α * ∫ ξ in Metric.ball 0 R, ‖ξ‖ ^ 2 * ‖𝓕 χ ξ‖ ^ 2
          ≤ α * (C₀ * R) := mul_le_mul_of_nonneg_left (hherz R hR) hα
        _ = (2 * Real.log 2 * C₀ / r₀) * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
            dsimp only [α, R]; rw [pow_succ, one_div, inv_pow]; field_simp [hr₀.ne']; ring
    exact hmono.trans (hball_eq.symm ▸ ENNReal.ofReal_le_ofReal hherz_le)
  calc ∑' k : ℕ, ∫⁻ ξ in dyadicShell n r₀ k,
          ENNReal.ofReal (Real.log (‖ξ‖ / r₀) * ‖𝓕 χ ξ‖ ^ 2)
      ≤ ∑' k : ℕ, ENNReal.ofReal
          ((2 * Real.log 2 * C₀ / r₀) * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k : ℕ,
          (2 * Real.log 2 * C₀ / r₀) * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
          (summable_succ_mul_half_pow.mul_left _)).symm
    _ = ENNReal.ofReal ((2 * Real.log 2 * C₀ *
          (∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) / r₀) := by
        rw [tsum_mul_left]; congr 1; ring

/-- Log-weighted integrability `\eqref{bgtepqncpoz-7743v}`: for $n \ge 1$, bounded measurable
convex $\Omega \subset \mathbb{R}^n$, and $r > 0$,
$\xi \mapsto |\ln(2\pi\|\xi\|/r)|\,|\widehat{\chi}_\Omega(\xi)|^2$ is integrable on
$\mathbb{R}^n$. -/
theorem integrable_abs_log_mul_fourier_indicator (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩbdd : Bornology.IsBounded Ω)
    (hΩmeas : MeasurableSet Ω) (hΩconv : Convex ℝ Ω) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ξ ↦ |Real.log (2 * Real.pi * ‖ξ‖ / r)| *
      ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) := by
  have hΩtop : volume Ω ≠ ⊤ := hΩbdd.measure_lt_top.ne
  set χ : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  have hχ_cont : Continuous (𝓕 χ) := continuous_fourier_indicator hΩmeas hΩtop
  have hmeas_log : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      |Real.log ‖ξ‖| * ‖𝓕 χ ξ‖ ^ 2) :=
    (continuous_abs.measurable.comp (Real.measurable_log.comp continuous_norm.measurable)).mul
      (hχ_cont.norm.pow 2).measurable
  have hlog_ball : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      |Real.log ‖ξ‖| * ‖𝓕 χ ξ‖ ^ 2) (Metric.ball 0 1) volume := by
    refine ((integrableOn_neg_log_norm_ball hn).const_mul (volume.real Ω ^ 2)).mono'
      hmeas_log.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    have hξ1 : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
    have habs : |Real.log ‖ξ‖| = -Real.log ‖ξ‖ := by
      by_cases h0 : ξ = 0
      · simp [h0]
      · exact abs_of_nonpos (Real.log_nonpos (norm_pos_iff.mpr h0).le hξ1.le)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), habs, mul_comm]
    have hbd : ‖𝓕 χ ξ‖ ^ 2 ≤ volume.real Ω ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_indicator_le Ω ξ) 2
    have hneg : 0 ≤ -Real.log ‖ξ‖ := by
      by_cases h0 : ξ = 0
      · simp [h0]
      · exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hξ1.le)
    exact mul_le_mul_of_nonneg_right hbd hneg
  obtain ⟨C₀, _, htail⟩ := lintegral_compl_ball_log_div_le hn hΩbdd hΩmeas hΩconv
  have hlog_compl : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      |Real.log ‖ξ‖| * ‖𝓕 χ ξ‖ ^ 2) (Metric.ball 0 1)ᶜ volume := by
    refine ⟨hmeas_log.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlin_eq :
        (∫⁻ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
          ‖|Real.log ‖ξ‖| * ‖𝓕 χ ξ‖ ^ 2‖ₑ) =
          ∫⁻ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
            ENNReal.ofReal (Real.log (‖ξ‖ / 1) * ‖𝓕 χ ξ‖ ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_ball.compl fun ξ hξ ↦ ?_
      have h1 : 1 ≤ ‖ξ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hξ)
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_abs, abs_of_nonneg (Real.log_nonneg h1),
        abs_of_nonneg (sq_nonneg _), div_one]
    rw [hlin_eq]
    exact (htail 1 one_pos).trans_lt ENNReal.ofReal_lt_top
  have hlog_all : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      |Real.log ‖ξ‖| * ‖𝓕 χ ξ‖ ^ 2) := by
    rw [← integrableOn_univ,
      ← Set.union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
    exact hlog_ball.union hlog_compl
  have hsq : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖𝓕 χ ξ‖ ^ 2) :=
    integrable_norm_sq_fourier_indicator hΩmeas hΩtop
  refine (hlog_all.add (hsq.const_mul |Real.log (2 * Real.pi / r)|)).mono ?_ ?_
  · have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        |Real.log (2 * Real.pi * ‖ξ‖ / r)| * ‖𝓕 χ ξ‖ ^ 2) :=
      (continuous_abs.measurable.comp (Real.measurable_log.comp
        ((continuous_const.mul continuous_norm).div_const r).measurable)).mul
        (hχ_cont.norm.pow 2).measurable
    exact hmeas.aestronglyMeasurable
  · refine ae_of_all _ fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), Pi.add_apply,
      Real.norm_of_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (mul_nonneg (abs_nonneg _) (sq_nonneg _)))]
    have hlog_tri : |Real.log (2 * Real.pi * ‖ξ‖ / r)| ≤
        |Real.log ‖ξ‖| + |Real.log (2 * Real.pi / r)| := by
      by_cases h0 : ξ = 0
      · simp [h0]
      · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
        rw [show 2 * Real.pi * ‖ξ‖ / r = ‖ξ‖ * (2 * Real.pi / r) by ring,
          Real.log_mul hnorm_pos.ne' (by positivity)]
        exact abs_add_le _ _
    calc |Real.log (2 * Real.pi * ‖ξ‖ / r)| * ‖𝓕 χ ξ‖ ^ 2
        ≤ (|Real.log ‖ξ‖| + |Real.log (2 * Real.pi / r)|) * ‖𝓕 χ ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hlog_tri (sq_nonneg _)
      _ = |Real.log ‖ξ‖| * ‖𝓕 χ ξ‖ ^ 2 + |Real.log (2 * Real.pi / r)| * ‖𝓕 χ ξ‖ ^ 2 :=
          add_mul _ _ _

/-- Dyadic tail bound for $r \ge 1$:
$\int_{\mathbb{R}^n \setminus B_{r/(2\pi)}} \ln\!\left(\frac{2\pi\|\xi\|}{r}\right)
|\widehat{\chi}_\Omega(\xi)|^2\,d\xi \le \frac{C}{r}$. -/
theorem exists_dyadic_tail_bound (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩbdd : Bornology.IsBounded Ω)
    (hΩmeas : MeasurableSet Ω) (hΩconv : Convex ℝ Ω) :
    ∃ C > (0 : ℝ), ∀ r : ℝ, 1 ≤ r →
      ∫ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)))ᶜ,
        Real.log (2 * Real.pi * ‖ξ‖ / r) *
          ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 ≤ C / r := by
  obtain ⟨C₀, hC₀, htail⟩ := lintegral_compl_ball_log_div_le hn hΩbdd hΩmeas hΩconv
  set S : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k
  have hS : 0 < S := tsum_succ_mul_half_pow_pos
  set C : ℝ := 4 * Real.pi * Real.log 2 * C₀ * S
  have hC : 0 < C := mul_pos (mul_pos (mul_pos (mul_pos (by positivity) Real.pi_pos)
    (Real.log_pos one_lt_two)) hC₀) hS
  refine ⟨C, hC, fun r hr1 ↦ ?_⟩
  have hr : 0 < r := by linarith
  set r₀ : ℝ := r / (2 * Real.pi)
  have hr₀ : 0 < r₀ := by positivity
  set χ : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  have hint_all := integrable_abs_log_mul_fourier_indicator hn hΩbdd hΩmeas hΩconv hr
  have hnonneg : ∀ ξ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀)ᶜ,
      0 ≤ Real.log (2 * Real.pi * ‖ξ‖ / r) * ‖𝓕 χ ξ‖ ^ 2 := fun ξ hξ ↦ by
    have hle : r₀ ≤ ‖ξ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hξ)
    have h1 : 1 ≤ 2 * Real.pi * ‖ξ‖ / r := by
      rw [le_div_iff₀ hr]
      calc 1 * r = 2 * Real.pi * r₀ := by dsimp only [r₀]; field_simp
        _ ≤ 2 * Real.pi * ‖ξ‖ := mul_le_mul_of_nonneg_left hle (by positivity)
    exact mul_nonneg (Real.log_nonneg h1) (sq_nonneg _)
  have hint_compl : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Real.log (2 * Real.pi * ‖ξ‖ / r) * ‖𝓕 χ ξ‖ ^ 2) (Metric.ball 0 r₀)ᶜ volume := by
    refine hint_all.integrableOn.congr_fun (fun ξ hξ ↦ ?_) measurableSet_ball.compl
    have hle : r₀ ≤ ‖ξ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hξ)
    have h1 : 1 ≤ 2 * Real.pi * ‖ξ‖ / r := by
      rw [le_div_iff₀ hr]
      calc 1 * r = 2 * Real.pi * r₀ := by dsimp only [r₀]; field_simp
        _ ≤ 2 * Real.pi * ‖ξ‖ := mul_le_mul_of_nonneg_left hle (by positivity)
    dsimp only [χ]; rw [abs_of_nonneg (Real.log_nonneg h1)]
  have hint_eq :
      (∫ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀)ᶜ,
        Real.log (2 * Real.pi * ‖ξ‖ / r) * ‖𝓕 χ ξ‖ ^ 2) =
        (∫⁻ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀)ᶜ,
          ENNReal.ofReal (Real.log (‖ξ‖ / r₀) * ‖𝓕 χ ξ‖ ^ 2)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_ball.compl).mpr (ae_of_all _ hnonneg))
      hint_compl.aestronglyMeasurable]
    congr 1
    refine setLIntegral_congr_fun measurableSet_ball.compl fun ξ _ ↦ ?_
    rw [show 2 * Real.pi * ‖ξ‖ / r = ‖ξ‖ / r₀ by
      dsimp only [r₀]; field_simp [Real.pi_pos.ne', hr.ne']]
  have hval_eq : (2 * Real.log 2 * C₀ * S) / r₀ = C / r := by
    dsimp only [C, S, r₀]; field_simp [Real.pi_pos.ne', hr.ne']; ring
  rw [hint_eq]
  calc (∫⁻ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀)ᶜ,
        ENNReal.ofReal (Real.log (‖ξ‖ / r₀) * ‖𝓕 χ ξ‖ ^ 2)).toReal
      ≤ (ENNReal.ofReal ((2 * Real.log 2 * C₀ * S) / r₀)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail r₀ hr₀)
    _ = C / r := by rw [hval_eq, ENNReal.toReal_ofReal (by positivity)]

end LogTail

/-! ### Paley–Wiener Annulus Positivity -/

section PaleyWiener

variable {n : ℕ}

/-- Paley–Wiener positivity on the annulus $B_1 \setminus B_{1/2}$: if
$\Omega \subset \mathbb{R}^n$ is bounded, measurable, and has positive volume, then
$\int_{B_1 \setminus B_{1/2}} |\widehat{\chi}_\Omega(\xi)|^2\,d\xi > 0$. -/
theorem setIntegral_annulus_fourier_indicator_pos (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩbdd : Bornology.IsBounded Ω)
    (hΩmeas : MeasurableSet Ω) (hΩpos : 0 < volume Ω) :
    0 < ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ Metric.ball 0 (1 / 2),
      ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 := by
  have hΩtop : volume Ω ≠ ⊤ := hΩbdd.measure_lt_top.ne
  set χ : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  have hχ_cont : Continuous (𝓕 χ) := continuous_fourier_indicator hΩmeas hΩtop
  set A : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ Metric.ball 0 (1 / 2)
  set U : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ Metric.closedBall 0 (1 / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hU_sub : U ⊆ A := fun ξ hξ ↦ ⟨hξ.1, fun hmem ↦ hξ.2 (Metric.ball_subset_closedBall hmem)⟩
  have hA_int : IntegrableOn (fun ξ ↦ ‖𝓕 χ ξ‖ ^ 2) A volume :=
    (integrable_norm_sq_fourier_indicator hΩmeas hΩtop).integrableOn
  by_contra hle
  push Not at hle
  have hA_zero : ∫ ξ in A, ‖𝓕 χ ξ‖ ^ 2 = 0 :=
    le_antisymm hle (setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball)
      fun _ _ ↦ sq_nonneg _)
  have hU_zero : ∫ ξ in U, ‖𝓕 χ ξ‖ ^ 2 = 0 :=
    le_antisymm ((setIntegral_mono_set hA_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      hU_sub.eventuallySubset).trans_eq hA_zero)
      (setIntegral_nonneg hU_open.measurableSet fun _ _ ↦ sq_nonneg _)
  have hae : (fun ξ ↦ ‖𝓕 χ ξ‖ ^ 2) =ᵐ[volume.restrict U] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (hA_int.mono_set hU_sub)).mp hU_zero
  have hU_eq0 : ∀ ξ ∈ U, 𝓕 χ ξ = 0 := fun ξ hξ ↦ by
    by_contra hne
    set W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ {η | ‖𝓕 χ η‖ ^ 2 ≠ 0}
    have hW_open : IsOpen W :=
      hU_open.inter (isOpen_ne_fun (hχ_cont.norm.pow 2) continuous_const)
    have hW_pos : 0 < volume W :=
      hW_open.measure_pos volume ⟨ξ, hξ, pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)⟩
    have hW_zero : volume W = 0 := by
      have hres : (volume.restrict U) W = 0 :=
        measure_mono_null (fun _ h ↦ h.2) (ae_iff.mp hae)
      rwa [Measure.restrict_apply hW_open.measurableSet,
        inter_eq_left.mpr inter_subset_left] at hres
    exact hW_pos.ne' hW_zero
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hray_zero : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, 𝓕 χ (t • e₀) = 0 := fun t ht ↦ by
    apply hU_eq0
    have hnorm_t : ‖t • e₀‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), he₀_norm, mul_one]
    exact ⟨by rw [mem_ball_zero_iff, hnorm_t]; exact ht.2,
      by rw [Metric.mem_closedBall, dist_zero_right, hnorm_t, not_le]; exact ht.1⟩
  set F : ℂ → ℂ := fun z ↦
    ∫ x in Ω, Complex.exp (-2 * Real.pi * Complex.I * z * (⟪x, e₀⟫_ℝ : ℂ))
  have hF_real : ∀ t : ℝ, F (t : ℂ) = 𝓕 χ (t • e₀) := fun t ↦ by
    rw [Real.fourier_eq]
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ 𝐞 (-⟪x, t • e₀⟫_ℝ) • χ x) =
        Ω.indicator
          (fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (⟪x, e₀⟫_ℝ : ℂ))) := by
      ext x
      by_cases hx : x ∈ Ω
      · dsimp only [χ]
        rw [indicator_of_mem hx, indicator_of_mem hx, Circle.smul_def, smul_eq_mul, mul_one,
          Real.fourierChar_apply, real_inner_smul_right]
        congr 1; push_cast; ring
      · simp [χ, hx]
    rw [heq, integral_indicator hΩmeas]
  obtain ⟨M, hMpos, hΩM⟩ := hΩbdd.subset_closedBall_lt (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))
  have hΩM' : ∀ x ∈ Ω, ‖x‖ ≤ M := fun x hx ↦ mem_closedBall_zero_iff.mp (hΩM hx)
  have hF_diff : Differentiable ℂ F := fun z₀ ↦ by
    set K : ℂ → EuclideanSpace ℝ (Fin n) → ℂ :=
      fun z x ↦ Complex.exp (-2 * Real.pi * Complex.I * z * (⟪x, e₀⟫_ℝ : ℂ))
    set K' : ℂ → EuclideanSpace ℝ (Fin n) → ℂ :=
      fun z x ↦ (-2 * Real.pi * Complex.I * (⟪x, e₀⟫_ℝ : ℂ)) * K z x
    set B : ℝ := 2 * Real.pi * M * Real.exp (2 * Real.pi * (‖z₀‖ + 1) * M)
    have hcont_in : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (⟪x, e₀⟫_ℝ : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const))
    have hK_meas : ∀ z : ℂ, AEStronglyMeasurable (K z) (volume.restrict Ω) := fun z ↦
      (Complex.continuous_exp.comp (continuous_const.mul hcont_in)).aestronglyMeasurable
    have hnorm_exp_le : ∀ z : ℂ, ∀ x ∈ Ω, ∀ R : ℝ, ‖z‖ ≤ R →
        ‖K z x‖ ≤ Real.exp (2 * Real.pi * R * M) := fun z x hx R hzR ↦ by
      have hre : (-2 * Real.pi * Complex.I * z * (⟪x, e₀⟫_ℝ : ℂ)).re =
          2 * Real.pi * z.im * ⟪x, e₀⟫_ℝ := by
        simp [Complex.mul_re, Complex.mul_im]
      have hin : |⟪x, e₀⟫_ℝ| ≤ M := by
        calc |⟪x, e₀⟫_ℝ| ≤ ‖x‖ * ‖e₀‖ := abs_real_inner_le_norm x e₀
          _ ≤ M * 1 := mul_le_mul (hΩM' x hx) he₀_norm.le (norm_nonneg _) hMpos.le
          _ = M := mul_one M
      have hR : 0 ≤ R := (norm_nonneg z).trans hzR
      have hle_re : 2 * Real.pi * z.im * ⟪x, e₀⟫_ℝ ≤ 2 * Real.pi * R * M := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have him : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hzR
        exact mul_le_mul (mul_le_mul_of_nonneg_left him (by positivity)) hin (abs_nonneg _)
          (by positivity)
      dsimp only [K]; rw [Complex.norm_exp, hre]; exact Real.exp_le_exp.mpr hle_re
    have hK_int : Integrable (K z₀) (volume.restrict Ω) := by
      refine (integrableOn_const hΩtop (C := Real.exp (2 * Real.pi * ‖z₀‖ * M))).mono'
        (hK_meas z₀) ?_
      filter_upwards [ae_restrict_mem hΩmeas] with x hx
      exact hnorm_exp_le z₀ x hx ‖z₀‖ le_rfl
    have hK'_meas : AEStronglyMeasurable (K' z₀) (volume.restrict Ω) :=
      ((continuous_const.mul hcont_in).aestronglyMeasurable).mul (hK_meas z₀)
    have h_bound : ∀ᵐ x ∂(volume.restrict Ω), ∀ z ∈ Metric.ball z₀ 1, ‖K' z x‖ ≤ B := by
      filter_upwards [ae_restrict_mem hΩmeas] with x hx z hz
      have hin : |⟪x, e₀⟫_ℝ| ≤ M := by
        calc |⟪x, e₀⟫_ℝ| ≤ ‖x‖ * ‖e₀‖ := abs_real_inner_le_norm x e₀
          _ ≤ M * 1 := mul_le_mul (hΩM' x hx) he₀_norm.le (norm_nonneg _) hMpos.le
          _ = M := mul_one M
      have hzR : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hdist : ‖z - z₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz).le
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + 1 := by linarith
      have hpref : ‖(-2 * Real.pi * Complex.I * (⟪x, e₀⟫_ℝ : ℂ))‖ ≤ 2 * Real.pi * M := by
        rw [show (-2 * (Real.pi : ℂ) * Complex.I * (⟪x, e₀⟫_ℝ : ℂ)) =
            -(2 * (Real.pi : ℂ) * Complex.I * (⟪x, e₀⟫_ℝ : ℂ)) by ring,
          norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        gcongr
      dsimp only [K']
      rw [norm_mul]
      exact mul_le_mul hpref (hnorm_exp_le z x hx (‖z₀‖ + 1) hzR) (norm_nonneg _) (by positivity)
    have h_diff : ∀ᵐ x ∂(volume.restrict Ω), ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt (fun w ↦ K w x) (K' z x) z := by
      refine ae_of_all _ fun x z _ ↦ ?_
      have hlin : HasDerivAt (fun w : ℂ ↦ -2 * Real.pi * Complex.I * w * (⟪x, e₀⟫_ℝ : ℂ))
          (-2 * Real.pi * Complex.I * (⟪x, e₀⟫_ℝ : ℂ)) z := by
        simpa using ((hasDerivAt_id z).const_mul (-2 * Real.pi * Complex.I)).mul_const
          (⟪x, e₀⟫_ℝ : ℂ)
      refine hlin.cexp.congr_deriv ?_
      dsimp only [K', K]; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
      (Eventually.of_forall hK_meas) hK_int hK'_meas h_bound
      (integrableOn_const hΩtop) h_diff).2.differentiableAt
  have hF_ana : AnalyticOnNhd ℂ F univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hF_diff.differentiableOn
  set z₀ : ℂ := ((3 / 4 : ℝ) : ℂ)
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, F z = 0 := by
    have htend : Tendsto (fun k : ℕ ↦ ((3 / 4 + 1 / ((k : ℝ) + 8) : ℝ) : ℂ))
        atTop (𝓝[≠] z₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k heq ↦ ?_⟩
      · have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 8)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.add hinv)
      · have hre := congrArg Complex.re heq
        simp only [Complex.ofReal_re, z₀] at hre
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 8) := by positivity
        linarith
    refine htend.frequently (Eventually.frequently (Eventually.of_forall fun k ↦ ?_))
    have hk_le : 1 / ((k : ℝ) + 8) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 8) := by positivity
    rw [hF_real, hray_zero _ ⟨by linarith, by linarith⟩]
  have h0 : F 0 = 0 :=
    (hF_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ z₀) hfreq) (mem_univ 0)
  have hF0 : F 0 = (volume.real Ω : ℂ) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-2 * Real.pi * Complex.I * 0 * (⟪x, e₀⟫_ℝ : ℂ))) =
        fun _ ↦ (1 : ℂ) := by ext x; simp
    dsimp only [F]
    rw [heq, setIntegral_const, Complex.real_smul, mul_one]
  rw [hF0] at h0
  exact (ENNReal.toReal_pos hΩpos.ne' hΩtop).ne' (Complex.ofReal_eq_zero.mp h0)

/-- Uniform positive lower bound on the $(2\pi\|\xi\|)^{-2s}$-weighted Fourier energy over the
annulus $B_1 \setminus B_{1/2}$ for $s \in [0, 1]$. -/
theorem exists_annulus_weighted_pos (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩbdd : Bornology.IsBounded Ω)
    (hΩmeas : MeasurableSet Ω) (hΩpos : 0 < volume Ω) :
    ∃ c > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      c ≤ ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ Metric.ball 0 (1 / 2),
        ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s) := by
  have hΩtop : volume Ω ≠ ⊤ := hΩbdd.measure_lt_top.ne
  set A : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ Metric.ball 0 (1 / 2)
  set χ : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  have hpos := setIntegral_annulus_fourier_indicator_pos hn hΩbdd hΩmeas hΩpos
  have hA_int : IntegrableOn (fun ξ ↦ ‖𝓕 χ ξ‖ ^ 2) A volume :=
    (integrable_norm_sq_fourier_indicator hΩmeas hΩtop).integrableOn
  refine ⟨(∫ ξ in A, ‖𝓕 χ ξ‖ ^ 2) / (2 * Real.pi) ^ 2, by positivity, fun s hs ↦ ?_⟩
  have hpt : ∀ ξ ∈ A, ‖𝓕 χ ξ‖ ^ 2 / (2 * Real.pi) ^ 2 ≤
      ‖𝓕 χ ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s) := fun ξ hξ ↦ by
    have hξ_lo : 1 / 2 ≤ ‖ξ‖ := not_lt.mp (by simpa [A, mem_ball_zero_iff] using hξ.2)
    have hξ_hi : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ.1
    have hbase_le : 2 * Real.pi * ‖ξ‖ ≤ 2 * Real.pi := by nlinarith [Real.pi_pos]
    have hrpow_le : (2 * Real.pi * ‖ξ‖) ^ (2 * s) ≤ (2 * Real.pi) ^ 2 := by
      calc (2 * Real.pi * ‖ξ‖) ^ (2 * s) ≤ (2 * Real.pi) ^ (2 * s) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by linarith [hs.1])
        _ ≤ (2 * Real.pi) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith [hs.2])
        _ = (2 * Real.pi) ^ 2 := Real.rpow_two _
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (Real.rpow_pos_of_pos (by positivity) _) hrpow_le
  have hint_rhs :
      IntegrableOn (fun ξ ↦ ‖𝓕 χ ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s)) A volume := by
    refine (hA_int.div_const 1).mono' ?_ ?_
    · have hcont : Continuous (𝓕 χ) := continuous_fourier_indicator hΩmeas hΩtop
      exact ((hcont.norm.pow 2).measurable.div
        (((continuous_const.mul continuous_norm).rpow_const
          (fun _ ↦ Or.inr (by linarith [hs.1]))).measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with ξ hξ
      have hξ_lo : 1 / 2 ≤ ‖ξ‖ := not_lt.mp (by simpa [A, mem_ball_zero_iff] using hξ.2)
      have hbase_ge : 1 ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith [Real.two_le_pi]
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)),
        div_one]
      exact div_le_self (sq_nonneg _) (Real.one_le_rpow hbase_ge (by linarith [hs.1]))
  calc (∫ ξ in A, ‖𝓕 χ ξ‖ ^ 2) / (2 * Real.pi) ^ 2
      = ∫ ξ in A, ‖𝓕 χ ξ‖ ^ 2 / (2 * Real.pi) ^ 2 := (integral_div _ _).symm
    _ ≤ ∫ ξ in A, ‖𝓕 χ ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
        setIntegral_mono_on (hA_int.div_const _) hint_rhs
          (measurableSet_ball.diff measurableSet_ball) hpt

end PaleyWiener

/-! ### Continuity and Differentiation of `renormEfficiency` -/

section RenormDerivative

variable {n : ℕ}

private lemma measurable_sigma : Measurable sigma := by
  have heq : sigma = fun x : ℝ ↦ if x = 0 then 1 else (1 - Real.exp (-x)) / x :=
    funext sigma_def
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_const.sub
      (Real.continuous_exp.comp continuous_neg).measurable).div measurable_id)

private lemma measurable_theta : Measurable theta := by
  have heq : theta = fun x : ℝ ↦ if x = 0 then 0 else (1 - Real.exp (-x) * (x + 1)) / x :=
    funext theta_def
  rw [heq]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (by fun_prop : Continuous fun x : ℝ ↦ 1 - Real.exp (-x) * (x + 1)).measurable.div
    measurable_id

private lemma rpow_neg_mul_rpow_eq {r a u : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    r ^ (-2 * u) * a ^ (2 * u) = (a / r) ^ (2 * u) := by
  rw [neg_mul, Real.rpow_neg hr.le, ← Real.inv_rpow hr.le,
    ← Real.mul_rpow (inv_nonneg.mpr hr.le) ha, div_eq_inv_mul]

/-- Continuity of $s \mapsto g(s, r, T)$ on $[0, \infty)$ for $n \ge 1$, $r > 0$, $T \ge 0$. -/
theorem continuousOn_renormEfficiency (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩbdd : Bornology.IsBounded Ω)
    (hΩmeas : MeasurableSet Ω) {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) :
    ContinuousOn (fun s ↦ renormEfficiency n Ω s r T) (Ici 0) := by
  have hΩtop : volume Ω ≠ ⊤ := hΩbdd.measure_lt_top.ne
  set χ : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  have hχ_cont : Continuous (𝓕 χ) := continuous_fourier_indicator hΩmeas hΩtop
  have hsq_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖𝓕 χ ξ‖ ^ 2) :=
    integrable_norm_sq_fourier_indicator hΩmeas hΩtop
  set F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s ξ ↦
    sigma (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) * ‖𝓕 χ ξ‖ ^ 2
  have hF_eq : (fun s ↦ renormEfficiency n Ω s r T) = fun s ↦ ∫ ξ, F s ξ := by
    ext s; exact renormEfficiency_def n Ω s r T
  rw [hF_eq]
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun ξ ↦ ‖𝓕 χ ξ‖ ^ 2) ?_ ?_ hsq_int ?_
  · intro s _
    have hm1 : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
      measurable_const.mul ((measurable_const.mul continuous_norm.measurable).pow_const (2 * s))
    exact ((measurable_sigma.comp hm1).mul (hχ_cont.norm.pow 2).measurable).aestronglyMeasurable
  · intro s hs
    refine ae_of_all _ fun ξ ↦ ?_
    have harg_nn : 0 ≤ T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
      mul_nonneg (mul_nonneg hT (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg (mul_nonneg (sigma_pos harg_nn).le (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (sigma_le_one harg_nn)
  · have hne : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 := by
      rw [ae_iff]
      simpa [not_ne_iff, Set.ofPred_eq_eq_singleton] using volume_singleton_eq_zero hn 0
    filter_upwards [hne] with ξ hξ
    have ha_pos : 0 < 2 * Real.pi * ‖ξ‖ / r := by positivity
    have harg_eq : (fun s : ℝ ↦ T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) =
        fun s ↦ T * (2 * Real.pi * ‖ξ‖ / r) ^ (2 * s) := by
      ext s; rw [mul_assoc, rpow_neg_mul_rpow_eq hr (by positivity)]
    have hcont_arg : Continuous (fun s : ℝ ↦ T * (2 * Real.pi * ‖ξ‖ / r) ^ (2 * s)) :=
      continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id)
        (fun _ ↦ Or.inl ha_pos.ne'))
    have hmaps : MapsTo (fun s : ℝ ↦ T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s))
        (Ici 0) (Ici 0) := fun s _ ↦
      mul_nonneg (mul_nonneg hT (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg (by positivity) _)
    exact (continuousOn_sigma_Ici.comp (by rw [harg_eq]; exact hcont_arg.continuousOn) hmaps).mul
      continuousOn_const

/-- Inner region integral $I$ in the derivative splitting `\eqref{so038v5b90riwoIIII}` of
`renormEfficiency`. -/
def renormSplitI (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (s r T : ℝ) : ℝ :=
  ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)),
    theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
      Real.log (r / (2 * Real.pi * ‖ξ‖)) *
      ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2

/-- Definitional unfolding of `renormSplitI`. -/
theorem renormSplitI_def (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (s r T : ℝ) :
    renormSplitI n Ω s r T =
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)),
        theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
          Real.log (r / (2 * Real.pi * ‖ξ‖)) *
          ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 := by
  unfold renormSplitI; rfl

/-- Outer region integral $II$ in the derivative splitting `\eqref{so038v5b90riwoIIII}` of
`renormEfficiency`. -/
def renormSplitII (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (s r T : ℝ) : ℝ :=
  ∫ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)))ᶜ,
    theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
      Real.log (r / (2 * Real.pi * ‖ξ‖)) *
      ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2

/-- Definitional unfolding of `renormSplitII`. -/
theorem renormSplitII_def (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (s r T : ℝ) :
    renormSplitII n Ω s r T =
      ∫ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)))ᶜ,
        theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
          Real.log (r / (2 * Real.pi * ‖ξ‖)) *
          ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 := by
  unfold renormSplitII; rfl

/-- Nonnegativity of `renormSplitI` (`\eqref{mlare43..8}`) for $r > 0$ and $T \ge 0$. -/
theorem renormSplitI_nonneg {Ω : Set (EuclideanSpace ℝ (Fin n))} {s r T : ℝ}
    (hr : 0 < r) (hT : 0 ≤ T) :
    0 ≤ renormSplitI n Ω s r T := by
  rw [renormSplitI_def]
  refine setIntegral_nonneg measurableSet_ball fun ξ hξ ↦ ?_
  have hθ : 0 ≤ theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
    theta_nonneg (mul_nonneg (mul_nonneg hT (Real.rpow_nonneg hr.le _))
      (Real.rpow_nonneg (by positivity) _))
  have hlog : 0 ≤ Real.log (r / (2 * Real.pi * ‖ξ‖)) := by
    by_cases h0 : ξ = 0
    · simp [h0]
    · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
      have hlt : ‖ξ‖ < r / (2 * Real.pi) := mem_ball_zero_iff.mp hξ
      exact Real.log_nonneg ((one_le_div (by positivity)).mpr
        ((lt_div_iff₀' (by positivity)).mp hlt).le)
  exact mul_nonneg (mul_nonneg hθ hlog) (sq_nonneg _)

/-- Rewriting `-renormSplitII` as a nonnegative integral (`\eqref{bgtreclaor}`). -/
theorem neg_renormSplitII_eq_integral {Ω : Set (EuclideanSpace ℝ (Fin n))} (s r T : ℝ) :
    -renormSplitII n Ω s r T =
      ∫ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)))ᶜ,
        theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
          Real.log (2 * Real.pi * ‖ξ‖ / r) *
          ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 := by
  rw [renormSplitII_def, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_ball.compl fun ξ _ ↦ ?_
  have hlog : Real.log (2 * Real.pi * ‖ξ‖ / r) = -Real.log (r / (2 * Real.pi * ‖ξ‖)) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog]
  ring

/-- Differentiation under the integral sign for $s \mapsto g(s, r, T)$
(`\eqref{so038v5b90riwoIIII}`): $\partial_s g(s, r, T) = 2(I + II)$ for all $n \ge 1$, bounded
measurable convex $\Omega$, $r > 0$, $T > 0$, and $s \in (0, 1)$. -/
theorem hasDerivAt_renormEfficiency (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩbdd : Bornology.IsBounded Ω)
    (hΩmeas : MeasurableSet Ω) (hΩconv : Convex ℝ Ω) {r T s : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s' ↦ renormEfficiency n Ω s' r T)
      (2 * (renormSplitI n Ω s r T + renormSplitII n Ω s r T)) s := by
  have hΩtop : volume Ω ≠ ⊤ := hΩbdd.measure_lt_top.ne
  set χ : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  have hχ_cont : Continuous (𝓕 χ) := continuous_fourier_indicator hΩmeas hΩtop
  set F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s' ξ ↦
    sigma (T * r ^ (-2 * s') * (2 * Real.pi * ‖ξ‖) ^ (2 * s')) * ‖𝓕 χ ξ‖ ^ 2
  set G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s' ξ ↦
    theta (T * r ^ (-2 * s') * (2 * Real.pi * ‖ξ‖) ^ (2 * s')) *
      Real.log (r / (2 * Real.pi * ‖ξ‖)) * ‖𝓕 χ ξ‖ ^ 2
  set F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s' ξ ↦ 2 * G s' ξ
  have hF_meas : ∀ᶠ s' in 𝓝 s, AEStronglyMeasurable (F s') volume :=
    Eventually.of_forall fun s' ↦
      ((measurable_sigma.comp (measurable_const.mul
        ((measurable_const.mul continuous_norm.measurable).pow_const (2 * s')))).mul
        (hχ_cont.norm.pow 2).measurable).aestronglyMeasurable
  have hF_int : Integrable (F s) volume := by
    refine (integrable_norm_sq_fourier_indicator hΩmeas hΩtop).mono hF_meas.self_of_nhds
      (ae_of_all _ fun ξ ↦ ?_)
    have harg : 0 ≤ T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
      mul_nonneg (mul_nonneg hT.le (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg (mul_nonneg (sigma_pos harg).le (sq_nonneg _)),
      Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (sigma_le_one harg)
  have hG_meas : ∀ s' : ℝ, AEStronglyMeasurable (G s') volume := fun s' ↦ by
    have hm1 : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        T * r ^ (-2 * s') * (2 * Real.pi * ‖ξ‖) ^ (2 * s')) :=
      measurable_const.mul ((measurable_const.mul continuous_norm.measurable).pow_const (2 * s'))
    have hm2 : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Real.log (r / (2 * Real.pi * ‖ξ‖))) :=
      Real.measurable_log.comp
        (measurable_const.div (measurable_const.mul continuous_norm.measurable))
    exact (((measurable_theta.comp hm1).mul hm2).mul
      (hχ_cont.norm.pow 2).measurable).aestronglyMeasurable
  set bound : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    2 * (|Real.log (2 * Real.pi * ‖ξ‖ / r)| * ‖𝓕 χ ξ‖ ^ 2)
  have h_bound : ∀ᵐ ξ ∂volume, ∀ s' ∈ Ioo (0 : ℝ) 1, ‖F' s' ξ‖ ≤ bound ξ := by
    refine ae_of_all _ fun ξ s' _ ↦ ?_
    have harg : 0 ≤ T * r ^ (-2 * s') * (2 * Real.pi * ‖ξ‖) ^ (2 * s') :=
      mul_nonneg (mul_nonneg hT.le (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg (by positivity) _)
    have hθ_le : theta (T * r ^ (-2 * s') * (2 * Real.pi * ‖ξ‖) ^ (2 * s')) ≤ 1 :=
      theta_le_one harg
    have hlog_abs :
        |Real.log (r / (2 * Real.pi * ‖ξ‖))| = |Real.log (2 * Real.pi * ‖ξ‖ / r)| := by
      rw [show r / (2 * Real.pi * ‖ξ‖) = (2 * Real.pi * ‖ξ‖ / r)⁻¹ from (inv_div _ _).symm,
        Real.log_inv, abs_neg]
    dsimp only [F', G, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_nonneg (theta_nonneg harg), hlog_abs, abs_of_nonneg (sq_nonneg ‖𝓕 χ ξ‖)]
    calc 2 * (theta (T * r ^ (-2 * s') * (2 * Real.pi * ‖ξ‖) ^ (2 * s')) *
          |Real.log (2 * Real.pi * ‖ξ‖ / r)| * ‖𝓕 χ ξ‖ ^ 2)
        ≤ 2 * (1 * |Real.log (2 * Real.pi * ‖ξ‖ / r)| * ‖𝓕 χ ξ‖ ^ 2) := by gcongr
      _ = 2 * (|Real.log (2 * Real.pi * ‖ξ‖ / r)| * ‖𝓕 χ ξ‖ ^ 2) := by ring
  have h_diff : ∀ᵐ ξ ∂volume, ∀ s' ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun u ↦ F u ξ) (F' s' ξ) s' := by
    have hne : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 := by
      rw [ae_iff]
      simpa [not_ne_iff, Set.ofPred_eq_eq_singleton] using volume_singleton_eq_zero hn 0
    filter_upwards [hne] with ξ hξ s' _
    set a : ℝ := 2 * Real.pi * ‖ξ‖ / r
    have ha_pos : 0 < a := by positivity
    have harg_eq : ∀ u : ℝ,
        T * r ^ (-2 * u) * (2 * Real.pi * ‖ξ‖) ^ (2 * u) = T * a ^ (2 * u) := fun u ↦ by
      rw [mul_assoc, rpow_neg_mul_rpow_eq hr (by positivity)]
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s' := by
      simpa using (hasDerivAt_id s').const_mul 2
    have hrpow : HasDerivAt (fun u : ℝ ↦ T * a ^ (2 * u))
        (T * (2 * (a ^ (2 * s') * Real.log a))) s' := by
      have h1 := (hasDerivAt_const s' a).rpow hlin ha_pos
      simp only [zero_mul, zero_add] at h1
      simpa [mul_comm, mul_assoc, mul_left_comm] using h1.const_mul T
    have hsig : HasDerivAt sigma (sigmaDeriv (T * a ^ (2 * s'))) (T * a ^ (2 * s')) :=
      hasDerivAt_sigma_of_ne_zero (mul_pos hT (Real.rpow_pos_of_pos ha_pos _)).ne'
    have hcomp : HasDerivAt (fun u : ℝ ↦ sigma (T * r ^ (-2 * u) * (2 * Real.pi * ‖ξ‖) ^ (2 * u)))
        (sigmaDeriv (T * a ^ (2 * s')) * (T * (2 * (a ^ (2 * s') * Real.log a)))) s' := by
      have hfun : (fun u : ℝ ↦ sigma (T * r ^ (-2 * u) * (2 * Real.pi * ‖ξ‖) ^ (2 * u))) =
          fun u ↦ sigma (T * a ^ (2 * u)) := funext fun u ↦ congrArg sigma (harg_eq u)
      rw [hfun]
      exact hsig.comp s' hrpow
    have hval_deriv :
        (sigmaDeriv (T * a ^ (2 * s')) * (T * (2 * (a ^ (2 * s') * Real.log a)))) * ‖𝓕 χ ξ‖ ^ 2 =
          F' s' ξ := by
      have hlog_neg : Real.log a = -Real.log (r / (2 * Real.pi * ‖ξ‖)) := by
        dsimp only [a]; rw [← Real.log_inv, inv_div]
      dsimp only [F', G]
      rw [harg_eq s', theta_eq_neg_mul_sigmaDeriv (T * a ^ (2 * s')), hlog_neg]
      ring
    exact hval_deriv ▸ hcomp.mul_const (‖𝓕 χ ξ‖ ^ 2)
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds hs) hF_meas hF_int ((hG_meas s).const_mul 2) h_bound
    ((integrable_abs_log_mul_fourier_indicator hn hΩbdd hΩmeas hΩconv hr).const_mul 2) h_diff
  have hG_int : Integrable (G s) volume := by
    have heq : G s = fun ξ ↦ (1 / 2 : ℝ) * F' s ξ := by ext ξ; dsimp only [F']; ring
    rw [heq]; exact hF'_int.const_mul (1 / 2)
  have hF'_val : ∫ ξ, F' s ξ = 2 * (renormSplitI n Ω s r T + renormSplitII n Ω s r T) := by
    rw [show (∫ ξ, F' s ξ) = 2 * ∫ ξ, G s ξ from integral_const_mul 2 (G s),
      ← integral_add_compl measurableSet_ball hG_int, renormSplitI_def, renormSplitII_def]
  have hren_eq : (fun s' ↦ renormEfficiency n Ω s' r T) = fun s' ↦ ∫ ξ, F s' ξ := by
    ext s'; exact renormEfficiency_def n Ω s' r T
  rw [hren_eq]
  exact hF'_val ▸ hderiv

end RenormDerivative

end Papers.arxiv_2508_13487
