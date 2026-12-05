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

public import PaperLib.Analysis.FractionalEvolution.FujitaExponent
public import PaperLib.Analysis.PDE.Nonlocal
public import PaperLib.Probability.JumpDirichletHeatKernel.IsotropicStableKernel
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Heat Kernel, Semigroup, and $L^2$ Evolution

This module develops the fractional heat kernel $G^s(t, x, y)$ and diffusive evolution
$\partial_t u = -(-\Delta)^s u$ on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) for all
$s \in [0, 1]$, bridging the canonical Fourier-integral kernel
`FractionalEvolution.fractionalHeatKernel` with the subordinated transition density
`ProbabilityTheory.isotropicStableKernel` for $s \in (0, 1)$, the classical Gauss–Weierstrass
kernel `TauCeti.heatKernel` for $s = 1$, and the $L^2$ Fourier multiplier
`MeasureTheory.Lp.fourierMultiplierCLM`.

## Main declarations

* `Papers.arxiv_2508_13487.fractionalHeatKernel_eq_isotropicStableKernel`,
  `Papers.arxiv_2508_13487.fractionalHeatKernel_pos`,
  `Papers.arxiv_2508_13487.integrable_fractionalHeatKernel`,
  `Papers.arxiv_2508_13487.integral_fractionalHeatKernel_eq_one`,
  `Papers.arxiv_2508_13487.fourier_fractionalHeatKernel`:
  positivity, unit mass, and Fourier transform of `FractionalEvolution.fractionalHeatKernel` for
  all $s \in (0, 1]$ and $t > 0$.
* `Papers.arxiv_2508_13487.fractionalHeatSymbolLTop`,
  `Papers.arxiv_2508_13487.fractionalHeatEvolution`,
  `Papers.arxiv_2508_13487.hasDerivAt_fractionalHeatEvolution`,
  `Papers.arxiv_2508_13487.diffusiveForager`,
  `Papers.arxiv_2508_13487.coeFn_fractionalHeatEvolution_eq_diffusiveForager`:
  the $L^2$ fractional heat semigroup for all $s \in [0, 1]$, its PDE derivative verification,
  and almost-everywhere agreement with spatial convolution on $L^1 \cap L^2$.

## Source correspondence

* `STATIONARY_REVISED.tex` (`arXiv:2508.13487`):
  * Equations `\eqref{WWD103023j131672452}`, `\eqref{0ojlfe9375777584hgXojfg}`,
    `\eqref{dfejirv4b5uy45uityi}` (Section 3 and Section 4): fractional heat equation, fundamental
    solution $G^s(t, x, y)$, and convolution representation
    $u_p(t, x) = \int G^s(t, x, y) p(y)\,dy$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13487

open Filter MeasureTheory Set Topology
open scoped Convolution ENNReal FourierTransform InnerProductSpace Laplacian NNReal Real

/-! ### Bridging `fractionalHeatKernel` with `isotropicStableKernel` and `TauCeti.heatKernel` -/

section KernelBridge

variable {n : ℕ}

private lemma measurable_gaussianHeatSub {s t : ℝ} :
    Measurable (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ProbabilityTheory.gaussianWholeSpaceKernel (2 * q.2) q.1 0 *
        ProbabilityTheory.stableSubDensity (2 * s) t q.2) := by
  have hm : Measurable (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      if 0 < 2 * q.2 then TauCeti.heatKernel ((2 * q.2) / 2) (q.1 - 0) else 0) := by
    refine Measurable.ite (measurableSet_Ioi.preimage (measurable_const.mul measurable_snd))
      ?_ measurable_const
    simp_rw [TauCeti.heatKernel_apply]; fun_prop
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ProbabilityTheory.gaussianWholeSpaceKernel (2 * q.2) q.1 0 *
        ProbabilityTheory.stableSubDensity (2 * s) t q.2) =
      fun q ↦ (if 0 < 2 * q.2 then TauCeti.heatKernel ((2 * q.2) / 2) (q.1 - 0) else 0) *
        ProbabilityTheory.stableSubDensity (2 * s) t q.2 := by
    ext q
    split_ifs with hq
    · rw [ProbabilityTheory.gaussianWholeSpaceKernel_of_pos hq]
    · rw [ProbabilityTheory.gaussianWholeSpaceKernel_of_nonpos (not_lt.mp hq)]
  rw [heq]
  exact hm.mul ((ProbabilityTheory.measurable_stableSubDensity (2 * s) t).comp measurable_snd)

private lemma integrableOn_gaussianHeatSub {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun r : ℝ ↦
      ProbabilityTheory.gaussianWholeSpaceKernel (2 * r) x 0 *
        ProbabilityTheory.stableSubDensity (2 * s) t r) (Ioi 0) volume := by
  have hα₀ : 0 < 2 * s := by linarith
  have hα₂ : 2 * s < 2 := by linarith
  have hmeas : Measurable (fun r : ℝ ↦
      ProbabilityTheory.gaussianWholeSpaceKernel (2 * r) x 0 *
        ProbabilityTheory.stableSubDensity (2 * s) t r) :=
    (measurable_gaussianHeatSub (n := n) (s := s) (t := t)).comp
      (measurable_const.prodMk measurable_id)
  by_cases hn0 : n = 0
  · subst hn0
    refine ((ProbabilityTheory.integrableOn_stableSubDensity (2 * s) t).const_mul 1).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := mem_Ioi.mp hr
    have h2r : 0 < 2 * r := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg
      (ProbabilityTheory.gaussianWholeSpaceKernel_nonneg _ _ _)
      (ProbabilityTheory.stableSubDensity_nonneg _ _ _)),
      ProbabilityTheory.gaussianWholeSpaceKernel_of_pos h2r,
      show (2 * r) / 2 = r by ring, sub_zero, one_mul]
    have hle := TauCeti.heatKernel_le hr' x
    simp only [finrank_euclideanSpace_fin, Nat.cast_zero, neg_zero, zero_div,
      Real.rpow_zero] at hle
    simpa using mul_le_mul_of_nonneg_right hle (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
  · have hdpos : (0 : ℝ) < (n : ℝ) / 2 := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0); linarith
    have hsub :=
      ProbabilityTheory.integrableOn_rpow_neg_mul_stableSubDensity hα₀ hα₂ ht hdpos
    refine (hsub.const_mul ((4 * Real.pi) ^ (-(n : ℝ) / 2))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := mem_Ioi.mp hr
    have h2r : 0 < 2 * r := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg
      (ProbabilityTheory.gaussianWholeSpaceKernel_nonneg _ _ _)
      (ProbabilityTheory.stableSubDensity_nonneg _ _ _)),
      ProbabilityTheory.gaussianWholeSpaceKernel_of_pos h2r,
      show (2 * r) / 2 = r by ring, sub_zero, ← mul_assoc, ← neg_div]
    have hle := TauCeti.heatKernel_le hr' x
    rw [finrank_euclideanSpace_fin, Real.mul_rpow (by positivity) hr'.le] at hle
    exact mul_le_mul_of_nonneg_right hle (ProbabilityTheory.stableSubDensity_nonneg _ _ _)

private lemma continuous_coe_fourierChar_neg_inner (ξ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ)) =
      fun x ↦ Complex.exp (↑(2 * Real.pi * (-⟪x, ξ⟫_ℝ)) * Complex.I) := by
    ext x; exact Real.fourierChar_apply (-⟪x, ξ⟫_ℝ)
  rw [heq]
  fun_prop

/-- For $0 < s < 1$ and $t > 0$, the Fourier transform of the subordinated stable kernel
$x \mapsto p_{2s}(t, x, 0)$ equals the fractional heat symbol $e^{-t(2\pi\|\xi\|)^{2s}}$. -/
theorem fourier_isotropicStableKernel {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : 0 < t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
        (ProbabilityTheory.isotropicStableKernel n (2 * s) t x 0 : ℂ)) ξ =
      (FractionalEvolution.fractionalHeatSymbol n s t ξ : ℂ) := by
  have hα₀ : 0 < 2 * s := by linarith
  have hα₂ : 2 * s < 2 := by linarith
  have hprod_meas :
      Measurable (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        𝐞 (-⟪q.1, ξ⟫_ℝ) •
          ((ProbabilityTheory.gaussianWholeSpaceKernel (2 * q.2) q.1 0 *
            ProbabilityTheory.stableSubDensity (2 * s) t q.2 : ℝ) : ℂ)) := by
    have hchar : Measurable (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (𝐞 (-⟪q.1, ξ⟫_ℝ) : ℂ)) :=
      ((continuous_coe_fourierChar_neg_inner (n := n) ξ).comp continuous_fst).measurable
    have heq : (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        𝐞 (-⟪q.1, ξ⟫_ℝ) •
          ((ProbabilityTheory.gaussianWholeSpaceKernel (2 * q.2) q.1 0 *
            ProbabilityTheory.stableSubDensity (2 * s) t q.2 : ℝ) : ℂ)) =
        fun q ↦ (𝐞 (-⟪q.1, ξ⟫_ℝ) : ℂ) *
          ((ProbabilityTheory.gaussianWholeSpaceKernel (2 * q.2) q.1 0 *
            ProbabilityTheory.stableSubDensity (2 * s) t q.2 : ℝ) : ℂ) := by
      ext q; rfl
    rw [heq]
    exact hchar.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_gaussianHeatSub (n := n) (s := s) (t := t)))
  have hprod_int :
      Integrable (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        𝐞 (-⟪q.1, ξ⟫_ℝ) •
          ((ProbabilityTheory.gaussianWholeSpaceKernel (2 * q.2) q.1 0 *
            ProbabilityTheory.stableSubDensity (2 * s) t q.2 : ℝ) : ℂ))
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
          ((volume : Measure ℝ).restrict (Ioi 0))) := by
    refine ⟨hprod_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hprod_meas.eNorm.aemeasurable]
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        (∫⁻ x : EuclideanSpace ℝ (Fin n),
          ‖𝐞 (-⟪x, ξ⟫_ℝ) •
            ((ProbabilityTheory.gaussianWholeSpaceKernel (2 * r) x 0 *
              ProbabilityTheory.stableSubDensity (2 * s) t r : ℝ) : ℂ)‖ₑ) =
          ENNReal.ofReal (ProbabilityTheory.stableSubDensity (2 * s) t r) := by
      intro r hr
      have hr' : 0 < r := hr
      have h2r : 0 < 2 * r := by linarith
      have hnorm : ∀ x : EuclideanSpace ℝ (Fin n),
          ‖𝐞 (-⟪x, ξ⟫_ℝ) •
            ((ProbabilityTheory.gaussianWholeSpaceKernel (2 * r) x 0 *
              ProbabilityTheory.stableSubDensity (2 * s) t r : ℝ) : ℂ)‖ₑ =
            ENNReal.ofReal (TauCeti.heatKernel r x) *
              ENNReal.ofReal (ProbabilityTheory.stableSubDensity (2 * s) t r) := fun x ↦ by
        rw [Circle.eNorm_smul, ← eNorm_norm, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (ProbabilityTheory.gaussianWholeSpaceKernel_nonneg _ _ _)
            (ProbabilityTheory.stableSubDensity_nonneg _ _ _)),
          Real.eNorm_eq_ofReal (mul_nonneg
            (ProbabilityTheory.gaussianWholeSpaceKernel_nonneg _ _ _)
            (ProbabilityTheory.stableSubDensity_nonneg _ _ _)),
          ProbabilityTheory.gaussianWholeSpaceKernel_of_pos h2r,
          show (2 * r) / 2 = r by ring, sub_zero,
          ENNReal.ofReal_mul (TauCeti.heatKernel_pos hr' x).le]
      simp_rw [hnorm]
      rw [lintegral_mul_const _
          ((TauCeti.contDiff_heatKernel (k := ⊤) r).continuous.measurable.ennreal_ofReal),
        ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_heatKernel hr')
          (ae_of_all _ fun x ↦ (TauCeti.heatKernel_pos hr' x).le),
        TauCeti.integral_heatKernel hr', ENNReal.ofReal_one, one_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← ofReal_integral_eq_lintegral_ofReal (ProbabilityTheory.integrableOn_stableSubDensity _ _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦
          ProbabilityTheory.stableSubDensity_nonneg _ _ _),
      ProbabilityTheory.setIntegral_stableSubDensity_Ioi hα₀ hα₂ ht, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top
  rw [Real.fourier_eq]
  have hrewrite : ∀ x : EuclideanSpace ℝ (Fin n),
      𝐞 (-⟪x, ξ⟫_ℝ) •
        (ProbabilityTheory.isotropicStableKernel n (2 * s) t x 0 : ℂ) =
      ∫ r in Ioi (0 : ℝ),
        𝐞 (-⟪x, ξ⟫_ℝ) •
          ((ProbabilityTheory.gaussianWholeSpaceKernel (2 * r) x 0 *
            ProbabilityTheory.stableSubDensity (2 * s) t r : ℝ) : ℂ) := fun x ↦ by
    rw [ProbabilityTheory.isotropicStableKernel_of_lt_two hα₂ ht]
    change (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) * Complex.ofRealCLM (∫ r in Ioi (0 : ℝ), _) = _
    have hint_r := integrableOn_gaussianHeatSub hs₀ hs₁ ht x
    rw [← Complex.ofRealCLM.integral_comp_comm hint_r, ← integral_const_mul]
    simp only [Complex.ofRealCLM_apply]; rfl
  simp_rw [hrewrite]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hinner_eq : ∀ r ∈ Ioi (0 : ℝ),
      (∫ x : EuclideanSpace ℝ (Fin n),
        𝐞 (-⟪x, ξ⟫_ℝ) •
          ((ProbabilityTheory.gaussianWholeSpaceKernel (2 * r) x 0 *
            ProbabilityTheory.stableSubDensity (2 * s) t r : ℝ) : ℂ)) =
      ((Real.exp (-((2 * Real.pi * ‖ξ‖) ^ 2 * r)) *
        ProbabilityTheory.stableSubDensity (2 * s) t r : ℝ) : ℂ) := by
    intro r hr
    have hr' : 0 < r := hr
    have h2r : 0 < 2 * r := by linarith
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦
        𝐞 (-⟪x, ξ⟫_ℝ) •
          ((ProbabilityTheory.gaussianWholeSpaceKernel (2 * r) x 0 *
            ProbabilityTheory.stableSubDensity (2 * s) t r : ℝ) : ℂ)) =
        fun x ↦ (𝐞 (-⟪x, ξ⟫_ℝ) • (TauCeti.heatKernel r x : ℂ)) *
          (ProbabilityTheory.stableSubDensity (2 * s) t r : ℂ) := by
      ext x
      rw [ProbabilityTheory.gaussianWholeSpaceKernel_of_pos h2r, show (2 * r) / 2 = r by ring,
        sub_zero, Complex.ofReal_mul, smul_mul_assoc]
    rw [hfun, integral_mul_const]
    have hf := TauCeti.fourier_heatKernel (E := EuclideanSpace ℝ (Fin n)) hr' ξ
    rw [Real.fourier_eq] at hf
    rw [hf, ← Complex.ofReal_mul, show 4 * Real.pi ^ 2 * r * ‖ξ‖ ^ 2 =
      (2 * Real.pi * ‖ξ‖) ^ 2 * r by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_eq]
  change ∫ r in Ioi (0 : ℝ), Complex.ofRealCLM (Real.exp (-((2 * Real.pi * ‖ξ‖) ^ 2 * r)) *
      ProbabilityTheory.stableSubDensity (2 * s) t r) = _
  rw [Complex.ofRealCLM.integral_comp_comm]
  · simp only [Complex.ofRealCLM_apply]
    rw [ProbabilityTheory.laplace_stableSubDensity hα₀ hα₂ ht (sq_nonneg _),
      FractionalEvolution.fractionalHeatSymbol_apply]
    congr 2
    rw [show 2 * s / 2 = s by ring, ← Real.rpow_natCast (2 * Real.pi * ‖ξ‖) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi * ‖ξ‖), Nat.cast_ofNat]
    ring
  · refine (ProbabilityTheory.integrableOn_stableSubDensity (2 * s) t).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).neg)).measurable.mul
        (ProbabilityTheory.measurable_stableSubDensity (2 * s) t)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr' : 0 < r := mem_Ioi.mp hr
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (ProbabilityTheory.stableSubDensity_nonneg _ _ _))]
      exact mul_le_of_le_one_left (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hr'.le)))

/-- For $0 < s < 1$ and $t > 0$, `FractionalEvolution.fractionalHeatKernel n s t (x - y)` agrees
pointwise with `ProbabilityTheory.isotropicStableKernel n (2 * s) t x y`. -/
theorem fractionalHeatKernel_eq_isotropicStableKernel {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin n)) :
    FractionalEvolution.fractionalHeatKernel n s t (x - y) =
      ProbabilityTheory.isotropicStableKernel n (2 * s) t x y := by
  have hα₀ : 0 < 2 * s := by linarith
  have hα₂ : 2 * s < 2 := by linarith
  have hshift : ProbabilityTheory.isotropicStableKernel n (2 * s) t x y =
      ProbabilityTheory.isotropicStableKernel n (2 * s) t (x - y) 0 := by
    rw [ProbabilityTheory.isotropicStableKernel_of_lt_two hα₂ ht,
      ProbabilityTheory.isotropicStableKernel_of_lt_two hα₂ ht]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have h2r : 0 < 2 * r := mul_pos two_pos hr
    simp [ProbabilityTheory.gaussianWholeSpaceKernel_of_pos h2r]
  rw [hshift]
  set f : EuclideanSpace ℝ (Fin n) → ℂ := fun z ↦
    (ProbabilityTheory.isotropicStableKernel n (2 * s) t z 0 : ℂ)
  have hf_cont : Continuous f := by
    refine Complex.continuous_ofReal.comp ?_
    have hco := ProbabilityTheory.continuousOn_isotropicStableKernel (d := n) hα₀ hα₂.le
    rw [continuous_iff_continuousAt]
    intro z
    have hmem : (t, z, (0 : EuclideanSpace ℝ (Fin n))) ∈ Ioi (0 : ℝ) ×ˢ (univ ×ˢ univ) :=
      ⟨ht, trivial, trivial⟩
    have hcat := hco.continuousAt ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds hmem)
    exact ContinuousAt.comp (f := fun w ↦ (t, w, (0 : EuclideanSpace ℝ (Fin n)))) hcat
      (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const))
  have hf_int : Integrable f := by
    have hsymm : ∀ z, ProbabilityTheory.isotropicStableKernel n (2 * s) t z 0 =
        ProbabilityTheory.isotropicStableKernel n (2 * s) t 0 z := by
      intro z
      rw [ProbabilityTheory.isotropicStableKernel_of_lt_two hα₂ ht,
        ProbabilityTheory.isotropicStableKernel_of_lt_two hα₂ ht]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have h2r : 0 < 2 * r := mul_pos two_pos hr
      simp [ProbabilityTheory.gaussianWholeSpaceKernel_of_pos h2r, TauCeti.heatKernel_neg]
    change Integrable (fun z ↦ Complex.ofRealCLM
      (ProbabilityTheory.isotropicStableKernel n (2 * s) t z 0))
    simp_rw [hsymm]
    exact Complex.ofRealCLM.integrable_comp
      (ProbabilityTheory.integrable_isotropicStableKernel hα₀ hα₂.le ht 0)
  have h𝓕f : 𝓕 f = fun ξ ↦ (FractionalEvolution.fractionalHeatSymbol n s t ξ : ℂ) :=
    funext (fourier_isotropicStableKernel hs₀ hs₁ ht)
  have h𝓕f_int : Integrable (𝓕 f) := by
    rw [h𝓕f]
    exact Complex.ofRealCLM.integrable_comp
      (FractionalEvolution.integrable_fractionalHeatSymbol n hs₀ ht)
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int h𝓕f_int) (x - y)
  rw [h𝓕f, Real.fourierInv_eq] at hinv
  have hre := congrArg Complex.re hinv
  simp only [f, Complex.ofReal_re] at hre
  rw [← hre, FractionalEvolution.fractionalHeatKernel_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  change Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (x - y) ξ : ℂ)) *
      (FractionalEvolution.fractionalHeatSymbol n s t ξ : ℂ) =
    (𝐞 ⟪ξ, x - y⟫_ℝ : ℂ) * (FractionalEvolution.fractionalHeatSymbol n s t ξ : ℂ)
  rw [Real.fourierChar_apply]
  congr 2
  rw [real_inner_comm]
  push_cast; ring

/-- At $s = 1$, `FractionalEvolution.fractionalHeatKernel n 1 t x` coincides with
`TauCeti.heatKernel t x`. -/
theorem fractionalHeatKernel_one_eq_heatKernel {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    FractionalEvolution.fractionalHeatKernel n 1 t x = TauCeti.heatKernel t x := by
  rw [FractionalEvolution.fractionalHeatKernel_one_eq_gaussian n ht x,
    TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]

/-- Strict positivity of the fractional heat kernel $G^s(t, x) > 0$ for all $s \in (0, 1]$ and
$t > 0$. -/
theorem fractionalHeatKernel_pos {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < FractionalEvolution.fractionalHeatKernel n s t x := by
  rcases hs₁.eq_or_lt with rfl | hlt
  · rw [fractionalHeatKernel_one_eq_heatKernel ht]
    exact TauCeti.heatKernel_pos ht x
  · have hα₀ : 0 < 2 * s := by linarith
    have hα₂ : 2 * s < 2 := by linarith
    have heq := fractionalHeatKernel_eq_isotropicStableKernel hs₀ hlt ht x 0
    rw [sub_zero, ProbabilityTheory.isotropicStableKernel_of_lt_two hα₂ ht] at heq
    rw [heq]
    have hint_pos := integrableOn_gaussianHeatSub hs₀ hlt ht x
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub_pos : ∀ r ∈ Ioi (0 : ℝ),
          0 < ProbabilityTheory.gaussianWholeSpaceKernel (2 * r) x 0 *
            ProbabilityTheory.stableSubDensity (2 * s) t r := fun r hr ↦ by
        have hr' : 0 < r := hr
        have h2r : 0 < 2 * r := by linarith
        rw [ProbabilityTheory.gaussianWholeSpaceKernel_of_pos h2r,
          show (2 * r) / 2 = r by ring, sub_zero]
        exact mul_pos (TauCeti.heatKernel_pos hr' x)
          ((ProbabilityTheory.stableSubDensity_pos_iff hα₀ hα₂ ht).mpr hr')
      have hsup : Ioi (0 : ℝ) ⊆ Function.support (fun r ↦
          ProbabilityTheory.gaussianWholeSpaceKernel (2 * r) x 0 *
            ProbabilityTheory.stableSubDensity (2 * s) t r) ∩ Ioi 0 := fun r hr ↦
        ⟨(hsub_pos r hr).ne', hr⟩
      exact lt_of_lt_of_le (isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩)
        (measure_mono hsup)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      exact mul_nonneg (ProbabilityTheory.gaussianWholeSpaceKernel_nonneg _ _ _)
        (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
    · exact hint_pos

/-- Nonnegativity of the fractional heat kernel $G^s(t, x) \ge 0$ for all $s \in (0, 1]$ and
$t > 0$. -/
theorem fractionalHeatKernel_nonneg {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ FractionalEvolution.fractionalHeatKernel n s t x :=
  (fractionalHeatKernel_pos hs₀ hs₁ ht x).le

/-- Integrability of the fractional heat kernel $G^s(t, \cdot)$ for $s \in (0, 1]$ and $t > 0$. -/
theorem integrable_fractionalHeatKernel {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t) :
    Integrable (FractionalEvolution.fractionalHeatKernel n s t) := by
  rcases hs₁.eq_or_lt with rfl | hlt
  · refine (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) ht).congr
      (ae_of_all _ fun x ↦ (fractionalHeatKernel_one_eq_heatKernel ht x).symm)
  · have hα₀ : 0 < 2 * s := by linarith
    have hα₂ : 2 * s < 2 := by linarith
    refine (ProbabilityTheory.integrable_isotropicStableKernel (d := n) hα₀ hα₂.le ht 0).congr
      (ae_of_all _ fun x ↦ ?_)
    have heq := fractionalHeatKernel_eq_isotropicStableKernel hs₀ hlt ht 0 x
    rw [zero_sub, FractionalEvolution.fractionalHeatKernel_even] at heq
    exact heq.symm

/-- Unit total mass of the fractional heat kernel: $\int_{\mathbb{R}^n} G^s(t, x)\,dx = 1$ for
all $s \in (0, 1]$ and $t > 0$. -/
theorem integral_fractionalHeatKernel_eq_one {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), FractionalEvolution.fractionalHeatKernel n s t x = 1 := by
  rcases hs₁.eq_or_lt with rfl | hlt
  · simp_rw [fractionalHeatKernel_one_eq_heatKernel ht]
    exact TauCeti.integral_heatKernel ht
  · have hα₀ : 0 < 2 * s := by linarith
    have hα₂ : 2 * s < 2 := by linarith
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        FractionalEvolution.fractionalHeatKernel n s t x) =
        fun x ↦ ProbabilityTheory.isotropicStableKernel n (2 * s) t 0 x := by
      ext x
      have h := fractionalHeatKernel_eq_isotropicStableKernel hs₀ hlt ht 0 x
      rw [zero_sub, FractionalEvolution.fractionalHeatKernel_even] at h
      exact h
    rw [heq]
    exact ProbabilityTheory.integral_isotropicStableKernel_eq_one hα₀ hα₂.le ht 0

/-- The Fourier transform of the fractional heat kernel $G^s(t, \cdot)$ is the fractional heat
symbol $e^{-t (2 \pi \|\xi\|)^{2 s}}$ for all $s \in (0, 1]$ and $t > 0$. -/
theorem fourier_fractionalHeatKernel {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
        (FractionalEvolution.fractionalHeatKernel n s t x : ℂ)) ξ =
      (FractionalEvolution.fractionalHeatSymbol n s t ξ : ℂ) := by
  rcases hs₁.eq_or_lt with rfl | hlt
  · simp_rw [fractionalHeatKernel_one_eq_heatKernel ht]
    rw [TauCeti.fourier_heatKernel ht ξ, FractionalEvolution.fractionalHeatSymbol_apply]
    congr 2
    rw [mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  · have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (FractionalEvolution.fractionalHeatKernel n s t x : ℂ)) =
        fun x ↦ (ProbabilityTheory.isotropicStableKernel n (2 * s) t x 0 : ℂ) := by
      ext x
      have h := fractionalHeatKernel_eq_isotropicStableKernel hs₀ hlt ht x 0
      rw [sub_zero] at h
      rw [h]
    rw [heq]
    exact fourier_isotropicStableKernel hs₀ hlt ht ξ

end KernelBridge

/-! ### $L^2$ Fractional Heat Semigroup and PDE Verification -/

section L2Evolution

variable {n : ℕ}

private lemma memLp_top_fractionalHeatSymbol_complex {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (FractionalEvolution.fractionalHeatSymbol n s t ξ : ℂ)) ∞ volume := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.comp
      (FractionalEvolution.continuous_fractionalHeatSymbol n hs t)).aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg
    (FractionalEvolution.fractionalHeatSymbol_nonneg n s t ξ)]
  exact FractionalEvolution.fractionalHeatSymbol_le_one n s ht ξ

/-- The bounded $L^\infty$ Fourier multiplier symbol $m_{s, t}(\xi) = e^{-t(2\pi\|\xi\|)^{2s}}$
of the fractional heat semigroup for $s \ge 0$ and $t \ge 0$ (extended by $0$ otherwise). -/
def fractionalHeatSymbolLTop (n : ℕ) (s t : ℝ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if h : 0 ≤ s ∧ 0 ≤ t then
    (memLp_top_fractionalHeatSymbol_complex h.1 h.2).toLp _
  else 0

/-- Almost-everywhere evaluation of `fractionalHeatSymbolLTop` for $s \ge 0, t \ge 0$. -/
theorem coeFn_fractionalHeatSymbolLTop {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (fractionalHeatSymbolLTop n s t : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (FractionalEvolution.fractionalHeatSymbol n s t ξ : ℂ) := by
  unfold fractionalHeatSymbolLTop
  split_ifs with h'
  · exact (memLp_top_fractionalHeatSymbol_complex hs ht).coeFn_toLp
  · exact False.elim (h' ⟨hs, ht⟩)

/-- The $L^2$ fractional heat semigroup $u_p(t) = e^{-t(-\Delta)^s} p$, defined uniformly for all
$s \in [0, 1]$ and $t \ge 0$ as the $L^2$ Fourier multiplier with symbol
$\xi \mapsto e^{-t(2\pi\|\xi\|)^{2s}}$. -/
def fractionalHeatEvolution (n : ℕ) (s t : ℝ)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Lp.fourierMultiplierCLM ℂ (fractionalHeatSymbolLTop n s t) p

/-- Definitional unfolding of `fractionalHeatEvolution`. -/
theorem fractionalHeatEvolution_def (n : ℕ) (s t : ℝ)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fractionalHeatEvolution n s t p =
      Lp.fourierMultiplierCLM ℂ (fractionalHeatSymbolLTop n s t) p := by
  unfold fractionalHeatEvolution; rfl

/-- At $s = 0$, the fractional heat evolution satisfies $u_p(t) = e^{-t} p$, solving
$\partial_t u = -u$. -/
theorem fractionalHeatEvolution_zero_order {t : ℝ} (ht : 0 ≤ t)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fractionalHeatEvolution n 0 t p = (Real.exp (-t) : ℂ) • p := by
  have hconst : (fractionalHeatSymbolLTop n 0 t : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun _ ↦ (Real.exp (-t) : ℂ) := by
    filter_upwards [coeFn_fractionalHeatSymbolLTop (n := n) le_rfl ht] with ξ hξ
    rw [hξ, FractionalEvolution.fractionalHeatSymbol_apply]
    simp
  rw [fractionalHeatEvolution_def,
    Lp.fourierMultiplierCLM_of_ae_eq_const (F := ℂ) hconst]
  simp

/-- At $t = 0$, the fractional heat evolution equals the initial datum $p$. -/
theorem fractionalHeatEvolution_zero_time {s : ℝ} (hs : 0 ≤ s)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fractionalHeatEvolution n s 0 p = p := by
  have hconst : (fractionalHeatSymbolLTop n s 0 : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [coeFn_fractionalHeatSymbolLTop (n := n) hs le_rfl] with ξ hξ
    rw [hξ, FractionalEvolution.fractionalHeatSymbol_apply]
    simp
  rw [fractionalHeatEvolution_def,
    Lp.fourierMultiplierCLM_of_ae_eq_const (F := ℂ) hconst]
  simp

/-- Time derivative of the fractional heat Fourier symbol:
$\partial_t e^{-t(2\pi\|\xi\|)^{2s}} = -(2\pi\|\xi\|)^{2s} e^{-t(2\pi\|\xi\|)^{2s}}$. -/
theorem hasDerivAt_fractionalHeatSymbol (s t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun τ ↦ FractionalEvolution.fractionalHeatSymbol n s τ ξ)
      (-(TauCeti.PDE.fractionalLaplacianSymbol s ξ) *
        FractionalEvolution.fractionalHeatSymbol n s t ξ) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ -τ * (2 * Real.pi * ‖ξ‖) ^ (2 * s))
      (-(2 * Real.pi * ‖ξ‖) ^ (2 * s)) t := by
    simpa using ((hasDerivAt_id t).neg.mul_const ((2 * Real.pi * ‖ξ‖) ^ (2 * s)))
  refine (h1.exp).congr_deriv ?_
  rw [TauCeti.PDE.fractionalLaplacianSymbol_apply, FractionalEvolution.fractionalHeatSymbol_apply]
  ring

/-- At $s = 0$, the fractional heat evolution solves $\partial_t u_p(t) = -u_p(t)$ in $L^2$. -/
theorem hasDerivAt_fractionalHeatEvolution_zero {t : ℝ} (ht : 0 < t)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    HasDerivAt (fun τ ↦ fractionalHeatEvolution n 0 τ p)
      (-fractionalHeatEvolution n 0 t p) t := by
  have hbase : HasDerivAt (fun τ : ℝ ↦ (Real.exp (-τ) : ℂ) • p)
      ((-(Real.exp (-t) : ℂ)) • p) t := by
    have hexp : HasDerivAt (fun τ : ℝ ↦ (Real.exp (-τ) : ℂ)) (-(Real.exp (-t) : ℂ)) t := by
      have hr : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      simpa using hr.ofReal_comp
    simpa using hexp.smul_const p
  rw [fractionalHeatEvolution_zero_order ht.le, ← neg_smul]
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ hτ
  exact fractionalHeatEvolution_zero_order (le_of_lt hτ) p

/-- At $s = 1$, the fractional heat kernel solves the classical heat equation
$\partial_t G^1(t, x) = \Delta G^1(t, x)$ for every $t > 0$ and $x \in \mathbb{R}^n$. -/
theorem hasDerivAt_fractionalHeatKernel_one {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun τ ↦ FractionalEvolution.fractionalHeatKernel n 1 τ x)
      (Δ (FractionalEvolution.fractionalHeatKernel n 1 t) x) t := by
  have hlap : Δ (FractionalEvolution.fractionalHeatKernel n 1 t) x =
      Δ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    have heq : FractionalEvolution.fractionalHeatKernel n 1 t = TauCeti.heatKernel t :=
      funext (fractionalHeatKernel_one_eq_heatKernel ht)
    rw [heq]
  rw [hlap]
  refine (TauCeti.hasDerivAt_heatKernel ht x).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ hτ
  exact fractionalHeatKernel_one_eq_heatKernel hτ x

private lemma memLp_top_fractionalHeatDerivSymbol {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((-(TauCeti.PDE.fractionalLaplacianSymbol s ξ) *
        FractionalEvolution.fractionalHeatSymbol n s t ξ : ℝ) : ℂ)) ∞ volume := by
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((-(TauCeti.PDE.fractionalLaplacianSymbol s ξ) *
        FractionalEvolution.fractionalHeatSymbol n s t ξ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp <|
      (TauCeti.PDE.continuous_fractionalLaplacianSymbol hs).neg.mul
        (FractionalEvolution.continuous_fractionalHeatSymbol n hs t)
  refine memLp_top_of_bound hcont.aestronglyMeasurable t⁻¹ (ae_of_all _ fun ξ ↦ ?_)
  set a : ℝ := (2 * Real.pi * ‖ξ‖) ^ (2 * s)
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  rw [Complex.norm_real, Real.norm_eq_abs, TauCeti.PDE.fractionalLaplacianSymbol_apply,
    FractionalEvolution.fractionalHeatSymbol_apply, neg_mul, abs_neg,
    abs_of_nonneg (mul_nonneg ha (Real.exp_pos _).le)]
  have h1 : t * a ≤ Real.exp (t * a) := by linarith [Real.add_one_le_exp (t * a)]
  have h2 : a * Real.exp (-(t * a)) ≤ t⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.le)
    rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hmul
    exact hmul
  simpa [neg_mul] using h2

/-- The $L^\infty$ Fourier multiplier symbol
$\xi \mapsto -(2\pi\|\xi\|)^{2s} e^{-t(2\pi\|\xi\|)^{2s}}$ corresponding to
$-(-\Delta)^s u_p(t)$ at positive time $t > 0$. -/
def fractionalHeatDerivSymbolLTop (n : ℕ) (s t : ℝ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if h : 0 ≤ s ∧ 0 < t then
    (memLp_top_fractionalHeatDerivSymbol h.1 h.2).toLp _
  else 0

/-- Almost-everywhere evaluation of `fractionalHeatDerivSymbolLTop` for $s \ge 0, t > 0$. -/
theorem coeFn_fractionalHeatDerivSymbolLTop {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    (fractionalHeatDerivSymbolLTop n s t : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((-(TauCeti.PDE.fractionalLaplacianSymbol s ξ) *
        FractionalEvolution.fractionalHeatSymbol n s t ξ : ℝ) : ℂ) := by
  unfold fractionalHeatDerivSymbolLTop
  split_ifs with h'
  · exact (memLp_top_fractionalHeatDerivSymbol hs ht).coeFn_toLp
  · exact False.elim (h' ⟨hs, ht⟩)

/-- For every $s \ge 0$, $t > 0$, and $p \in L^2(\mathbb{R}^n, \mathbb{C})$, the $L^2$ fractional
heat evolution satisfies $\partial_t u_p(t) = -(-\Delta)^s u_p(t)$ in
$L^2(\mathbb{R}^n, \mathbb{C})$ (where the right-hand side is the $L^2$ Fourier multiplier with
symbol $-(2\pi\|\xi\|)^{2s} e^{-t(2\pi\|\xi\|)^{2s}}$). -/
theorem hasDerivAt_fractionalHeatEvolution {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    HasDerivAt (fun τ ↦ fractionalHeatEvolution n s τ p)
      (Lp.fourierMultiplierCLM ℂ (fractionalHeatDerivSymbolLTop n s t) p) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hzero : Tendsto (fun τ : ℝ ↦
      ‖slope (fun u ↦ fractionalHeatEvolution n s u p) t τ -
        Lp.fourierMultiplierCLM ℂ (fractionalHeatDerivSymbolLTop n s t) p‖)
      (𝓝[≠] t) (𝓝 0) := by
    have hsq : Tendsto (fun τ : ℝ ↦
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          ‖((Real.exp (-τ * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) -
              Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) / (τ - t) -
            (-(2 * Real.pi * ‖ξ‖) ^ (2 * s) *
              Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))))‖ ^ 2 *
          ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2) (𝓝[≠] t) (𝓝 0) := by
      have hdom_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((4 / t) ^ 2 * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2)) volume :=
        (((Lp.memLp (𝓕 p)).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).const_mul
          ((4 / t) ^ 2)).congr (ae_of_all _ fun ξ ↦ by
            simp only [ENNReal.toReal_ofNat, Real.rpow_two])
      have hlim := tendsto_integral_filter_of_dominated_convergence
        (bound := fun ξ ↦ (4 / t) ^ 2 * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2)
        (F := fun τ ξ ↦
          ‖((Real.exp (-τ * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) -
              Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) / (τ - t) -
            (-(2 * Real.pi * ‖ξ‖) ^ (2 * s) *
              Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))))‖ ^ 2 *
          ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2)
        (f := fun _ ↦ (0 : ℝ))
        (l := 𝓝[≠] t) ?_ ?_ hdom_int ?_
      · simpa only [integral_zero] using hlim
      · refine Eventually.of_forall fun τ ↦ ?_
        have hcont_m : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
            ‖((Real.exp (-τ * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) -
                Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) / (τ - t) -
              (-(2 * Real.pi * ‖ξ‖) ^ (2 * s) *
                Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))))‖ ^ 2) := by
          have ha : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
            (continuous_const.mul continuous_norm).rpow_const fun _ ↦ Or.inr (by positivity)
          fun_prop
        exact hcont_m.aestronglyMeasurable.mul
          (((Lp.aestronglyMeasurable (𝓕 p)).norm).pow 2)
      · have hnhds : Ioo (t / 2) (3 * t / 2) ∈ 𝓝[≠] t :=
          mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
        filter_upwards [hnhds, self_mem_nhdsWithin] with τ hτ hne
        refine ae_of_all _ fun ξ ↦ ?_
        set a : ℝ := (2 * Real.pi * ‖ξ‖) ^ (2 * s)
        have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
        have hbd1 : a * Real.exp (-t * a) ≤ 1 / t := by
          have h1 : t * a ≤ Real.exp (t * a) := by linarith [Real.add_one_le_exp (t * a)]
          rw [show -t * a = -(t * a) by ring, Real.exp_neg, ← div_eq_mul_inv,
            div_le_div_iff₀ (Real.exp_pos _) ht, one_mul]
          linarith
        have hbd2 : |(Real.exp (-τ * a) - Real.exp (-t * a)) / (τ - t)| ≤ 2 / t := by
          have hdiff : ∀ u : ℝ, HasDerivAt (fun v ↦ Real.exp (-v * a)) (-a * Real.exp (-u * a)) u :=
            fun u ↦ by
              have hlin : HasDerivAt (fun v : ℝ ↦ -v * a) (-a) u := by
                simpa using (hasDerivAt_id u).neg.mul_const a
              simpa [mul_comm] using hlin.exp
          have hmv : ∃ c ∈ uIoo t τ,
              (Real.exp (-τ * a) - Real.exp (-t * a)) / (τ - t) = -a * Real.exp (-c * a) := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun v ↦ Real.exp (-v * a))
                (fun u ↦ -a * Real.exp (-u * a)) hlt
                (fun u _ ↦ (hdiff u).continuousAt.continuousWithinAt)
                (fun u _ ↦ hdiff u)
              refine ⟨c, by rw [uIoo_of_ge hlt.le]; exact hc, ?_⟩
              rw [← neg_div_neg_eq, neg_sub, neg_sub] at hce
              exact hce.symm
            · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun v ↦ Real.exp (-v * a))
                (fun u ↦ -a * Real.exp (-u * a)) hgt
                (fun u _ ↦ (hdiff u).continuousAt.continuousWithinAt)
                (fun u _ ↦ hdiff u)
              exact ⟨c, by rw [uIoo_of_le hgt.le]; exact hc, hce.symm⟩
          obtain ⟨c, hc, hce⟩ := hmv
          have hc_ge : t / 2 < c := by
            have hmin : min t τ < c := hc.1
            have : t / 2 ≤ min t τ := le_min (by linarith) hτ.1.le
            linarith
          rw [hce, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
          have hc_pos : 0 < c := by linarith
          have h1 : c * a ≤ Real.exp (c * a) := by linarith [Real.add_one_le_exp (c * a)]
          have h2 : a * Real.exp (-c * a) ≤ 1 / c := by
            rw [show -c * a = -(c * a) by ring, Real.exp_neg, ← div_eq_mul_inv,
              div_le_div_iff₀ (Real.exp_pos _) hc_pos, one_mul]
            linarith
          calc a * Real.exp (-c * a) ≤ 1 / c := h2
            _ ≤ 1 / (t / 2) := one_div_le_one_div_of_le (by linarith) hc_ge.le
            _ = 2 / t := by field_simp
        have htot : ‖((Real.exp (-τ * a) - Real.exp (-t * a)) / (τ - t) -
            (-a * Real.exp (-t * a)))‖ ≤ 4 / t := by
          rw [Real.norm_eq_abs, neg_mul a, sub_neg_eq_add]
          calc |(Real.exp (-τ * a) - Real.exp (-t * a)) / (τ - t) + a * Real.exp (-t * a)|
              ≤ |(Real.exp (-τ * a) - Real.exp (-t * a)) / (τ - t)| + |a * Real.exp (-t * a)| :=
                abs_add_le _ _
            _ ≤ 2 / t + 1 / t := by
                rw [abs_of_nonneg (mul_nonneg ha (Real.exp_pos _).le)]; linarith
            _ ≤ 4 / t := by
                rw [← add_div, div_le_div_iff_of_pos_right ht]; norm_num
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) htot 2) (sq_nonneg _)
      · refine ae_of_all _ fun ξ ↦ ?_
        have hder' := hasDerivAt_iff_tendsto_slope.mp
          (hasDerivAt_fractionalHeatSymbol (n := n) s t ξ)
        simp only [FractionalEvolution.fractionalHeatSymbol_apply,
          TauCeti.PDE.fractionalLaplacianSymbol_apply] at hder'
        have h0 : Tendsto (fun τ : ℝ ↦
            slope (fun u ↦ Real.exp (-u * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) t τ -
              (-(2 * Real.pi * ‖ξ‖) ^ (2 * s) *
                Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s)))) (𝓝[≠] t) (𝓝 0) := by
          have hsub := tendsto_sub_nhds_zero_iff.mpr hder'
          refine hsub.congr (fun τ ↦ ?_)
          simp only [neg_mul]
        simp_rw [slope_def_field] at h0
        simpa using ((h0.norm.pow 2).mul_const (‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2))
    have hnorm_sq_eq : ∀ᶠ τ in 𝓝[≠] t,
        ‖slope (fun u ↦ fractionalHeatEvolution n s u p) t τ -
            Lp.fourierMultiplierCLM ℂ (fractionalHeatDerivSymbolLTop n s t) p‖ ^ 2 =
          ∫ ξ : EuclideanSpace ℝ (Fin n),
            ‖((Real.exp (-τ * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) -
                Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) / (τ - t) -
              (-(2 * Real.pi * ‖ξ‖) ^ (2 * s) *
                Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))))‖ ^ 2 *
            ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with τ hτ _
      have hτ0 : 0 ≤ τ := le_of_lt hτ
      set q : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
        slope (fun u ↦ fractionalHeatEvolution n s u p) t τ -
          Lp.fourierMultiplierCLM ℂ (fractionalHeatDerivSymbolLTop n s t) p
      rw [← Lp.norm_fourier_eq q]
      have hfq : (𝓕 q : Lp ℂ 2 volume) =ᵐ[volume] fun ξ ↦
          ((((Real.exp (-τ * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) -
              Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) / (τ - t) -
            (-(2 * Real.pi * ‖ξ‖) ^ (2 * s) *
              Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s)))) : ℝ) : ℂ) *
            (𝓕 p : Lp ℂ 2 volume) ξ := by
        have hq_def : q = (((τ - t)⁻¹ : ℝ) : ℂ) •
            (fractionalHeatEvolution n s τ p - fractionalHeatEvolution n s t p) -
            Lp.fourierMultiplierCLM ℂ (fractionalHeatDerivSymbolLTop n s t) p := by
          simp only [q, slope_def_module]
          rw [← algebraMap_smul ℂ, Complex.coe_algebraMap]
        have hF : 𝓕 q = (((τ - t)⁻¹ : ℝ) : ℂ) •
            ((fractionalHeatSymbolLTop n s τ • 𝓕 p : Lp ℂ 2 volume) -
              (fractionalHeatSymbolLTop n s t • 𝓕 p : Lp ℂ 2 volume)) -
            (fractionalHeatDerivSymbolLTop n s t • 𝓕 p : Lp ℂ 2 volume) := by
          change (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) q = _
          rw [hq_def, map_sub, map_smul, map_sub]
          change (((τ - t)⁻¹ : ℝ) : ℂ) •
              (𝓕 (fractionalHeatEvolution n s τ p) - 𝓕 (fractionalHeatEvolution n s t p)) -
            𝓕 (Lp.fourierMultiplierCLM ℂ (fractionalHeatDerivSymbolLTop n s t) p) = _
          simp only [fractionalHeatEvolution_def, Lp.fourier_fourierMultiplierCLM]
        rw [hF]
        filter_upwards [
          Lp.coeFn_sub ((((τ - t)⁻¹ : ℝ) : ℂ) •
            ((fractionalHeatSymbolLTop n s τ • 𝓕 p : Lp ℂ 2 volume) -
              (fractionalHeatSymbolLTop n s t • 𝓕 p : Lp ℂ 2 volume)))
            (fractionalHeatDerivSymbolLTop n s t • 𝓕 p : Lp ℂ 2 volume),
          Lp.coeFn_smul (((τ - t)⁻¹ : ℝ) : ℂ)
            ((fractionalHeatSymbolLTop n s τ • 𝓕 p : Lp ℂ 2 volume) -
              (fractionalHeatSymbolLTop n s t • 𝓕 p : Lp ℂ 2 volume)),
          Lp.coeFn_sub (fractionalHeatSymbolLTop n s τ • 𝓕 p : Lp ℂ 2 volume)
            (fractionalHeatSymbolLTop n s t • 𝓕 p : Lp ℂ 2 volume),
          Lp.coeFn_lpSMul (r := 2) (fractionalHeatSymbolLTop n s τ) (𝓕 p),
          Lp.coeFn_lpSMul (r := 2) (fractionalHeatSymbolLTop n s t) (𝓕 p),
          Lp.coeFn_lpSMul (r := 2) (fractionalHeatDerivSymbolLTop n s t) (𝓕 p),
          coeFn_fractionalHeatSymbolLTop (n := n) hs hτ0,
          coeFn_fractionalHeatSymbolLTop (n := n) hs ht.le,
          coeFn_fractionalHeatDerivSymbolLTop (n := n) hs ht] with ξ h1 h2 h3 h4 h5 h6 h7 h8 h9
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6]
        simp only [Pi.mul_apply, smul_eq_mul]
        rw [h7, h8, h9]
        simp only [FractionalEvolution.fractionalHeatSymbol_apply,
          TauCeti.PDE.fractionalLaplacianSymbol_apply]
        push_cast; ring
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
      change Complex.reCLM (∫ ξ, ⟪(𝓕 q : Lp ℂ 2 volume) ξ, (𝓕 q : Lp ℂ 2 volume) ξ⟫_ℂ) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝓕 q) (𝓕 q))]
      refine integral_congr_ae ?_
      filter_upwards [hfq] with ξ hξ
      rw [hξ, RCLike.inner_apply, Complex.reCLM_apply]
      have hnorm : ‖((Real.exp (-τ * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) -
          Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) / (τ - t) -
          (-(2 * Real.pi * ‖ξ‖) ^ (2 * s) *
            Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))))‖ ^ 2 =
          ((Real.exp (-τ * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) -
          Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) / (τ - t) -
          (-(2 * Real.pi * ‖ξ‖) ^ (2 * s) *
            Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s)))) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm]
      set c : ℝ := (Real.exp (-τ * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) -
          Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) / (τ - t) -
          (-(2 * Real.pi * ‖ξ‖) ^ (2 * s) *
            Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * s)))
      set z : ℂ := (𝓕 p : Lp ℂ 2 volume) ξ
      have hconj : (↑c * z) * starRingEnd ℂ (↑c * z) = (((c ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) := by
        rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, Complex.mul_conj']
        push_cast; ring
      rw [hconj, Complex.ofReal_re]
    have hsq_norm : Tendsto (fun τ : ℝ ↦
        ‖slope (fun u ↦ fractionalHeatEvolution n s u p) t τ -
            Lp.fourierMultiplierCLM ℂ (fractionalHeatDerivSymbolLTop n s t) p‖ ^ 2)
        (𝓝[≠] t) (𝓝 0) := hsq.congr' (hnorm_sq_eq.mono fun _ h ↦ h.symm)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_norm
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    exact hsqrt.congr fun τ ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hzero

/-- Diffusive forager density $u(t, x)$ evolving under $\partial_t u = -(-\Delta)^s u$ with
initial density $u_0$: given by $e^{-t} u_0(x)$ for $s = 0$ and by spatial convolution
`FractionalEvolution.fractionalHeatSemigroup n s t u₀ x` for $s \in (0, 1]$. -/
def diffusiveForager (n : ℕ) (s : ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if s = 0 then Real.exp (-t) * u₀ x
  else FractionalEvolution.fractionalHeatSemigroup n s t u₀ x

/-- Definitional unfolding of `diffusiveForager`. -/
theorem diffusiveForager_def (n : ℕ) (s : ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diffusiveForager n s u₀ t x =
      if s = 0 then Real.exp (-t) * u₀ x
      else FractionalEvolution.fractionalHeatSemigroup n s t u₀ x := by
  unfold diffusiveForager; rfl

@[simp]
theorem diffusiveForager_zero (n : ℕ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diffusiveForager n 0 u₀ t x = Real.exp (-t) * u₀ x := by
  simp [diffusiveForager_def]

theorem diffusiveForager_of_pos (n : ℕ) {s : ℝ} (hs : 0 < s)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diffusiveForager n s u₀ t x = FractionalEvolution.fractionalHeatSemigroup n s t u₀ x := by
  simp [diffusiveForager_def, hs.ne']

/-- For $u_0 \in L^1(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$, $s \in [0, 1]$, and $t > 0$, the
$L^2$ Fourier multiplier evolution `fractionalHeatEvolution` agrees almost everywhere with the
pointwise diffusive density `diffusiveForager`. -/
theorem coeFn_fractionalHeatEvolution_eq_diffusiveForager {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht : 0 < t) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : Integrable u₀)
    (hu₂ : MemLp u₀ 2 volume) :
    (fractionalHeatEvolution n s t
        ((Complex.ofRealCLM.comp_memLp' hu₂).toLp (Complex.ofRealCLM ∘ u₀)) :
          EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ (diffusiveForager n s u₀ t x : ℂ) := by
  set pC : EuclideanSpace ℝ (Fin n) → ℂ := Complex.ofRealCLM ∘ u₀
  have hpC₁ : Integrable pC := Complex.ofRealCLM.integrable_comp hu₁
  have hpC₂ : MemLp pC 2 volume := Complex.ofRealCLM.comp_memLp' hu₂
  rcases hs₀.eq_or_lt with rfl | hs_pos
  · rw [fractionalHeatEvolution_zero_order ht.le]
    filter_upwards [Lp.coeFn_smul (Real.exp (-t) : ℂ) (hpC₂.toLp pC), hpC₂.coeFn_toLp] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, diffusiveForager_zero, Complex.ofReal_mul]
    rfl
  · set K : EuclideanSpace ℝ (Fin n) → ℂ :=
      fun x ↦ (FractionalEvolution.fractionalHeatKernel n s t x : ℂ)
    have hK₁ : Integrable K :=
      Complex.ofRealCLM.integrable_comp (integrable_fractionalHeatKernel hs_pos hs₁ ht)
    have hconv_eq : (K ⋆[ContinuousLinearMap.mul ℂ ℂ] pC) =
        fun x ↦ (diffusiveForager n s u₀ t x : ℂ) := by
      ext x
      rw [convolution_def, diffusiveForager_of_pos n hs_pos,
        FractionalEvolution.fractionalHeatSemigroup_apply]
      change ∫ y, (FractionalEvolution.fractionalHeatKernel n s t y : ℂ) * (u₀ (x - y) : ℂ) = _
      have hsub := integral_sub_left_eq_self
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (FractionalEvolution.fractionalHeatKernel n s t (x - y) : ℂ) * (u₀ y : ℂ)) volume x
      have hsimp : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (FractionalEvolution.fractionalHeatKernel n s t (x - (x - y)) : ℂ) *
            (u₀ (x - y) : ℂ)) =
          fun y ↦ (FractionalEvolution.fractionalHeatKernel n s t y : ℂ) * (u₀ (x - y) : ℂ) := by
        ext y; simp [sub_sub_cancel]
      rw [hsimp] at hsub
      rw [hsub]
      have hint_y : Integrable (fun y ↦
          FractionalEvolution.fractionalHeatKernel n s t (x - y) * u₀ y) := by
        refine (hu₁.norm.const_mul
          (FractionalEvolution.fractionalHeatKernel n s 1 0 * t ^ (-(n : ℝ) / (2 * s)))).mono' ?_ ?_
        · exact ((FractionalEvolution.continuous_fractionalHeatKernel n hs_pos ht).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hu₁.aestronglyMeasurable
        · exact ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              (FractionalEvolution.abs_fractionalHeatKernel_le n hs_pos ht (x - y)) (abs_nonneg _)
      have := Complex.ofRealCLM.integral_comp_comm hint_y
      simpa [Complex.ofRealCLM_apply, Complex.ofReal_mul] using this
    have hconv_int : Integrable (K ⋆[ContinuousLinearMap.mul ℂ ℂ] pC) :=
      hK₁.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hpC₁
    have hconv_fourier : 𝓕 (K ⋆[ContinuousLinearMap.mul ℂ ℂ] pC) =
        fun ξ ↦ (FractionalEvolution.fractionalHeatSymbol n s t ξ : ℂ) * 𝓕 pC ξ := by
      ext ξ
      rw [Real.fourier_mul_convolution_eq hK₁ hpC₁ ξ,
        fourier_fractionalHeatKernel hs_pos hs₁ ht ξ]
    have hconv_L2 : MemLp (K ⋆[ContinuousLinearMap.mul ℂ ℂ] pC) 2 volume := by
      set M : ℝ := FractionalEvolution.fractionalHeatKernel n s 1 0 *
        t ^ (-(n : ℝ) / (2 * s)) * ∫ y, |u₀ y|
      have hbound : ∀ x, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ] pC) x‖ ≤ M := fun x ↦ by
        rw [hconv_eq, Complex.norm_real, Real.norm_eq_abs, diffusiveForager_of_pos n hs_pos]
        exact FractionalEvolution.abs_fractionalHeatSemigroup_le n hs_pos ht hu₁ x
      refine (memLp_two_iff_integrable_sq_norm hconv_int.aestronglyMeasurable).mpr ?_
      refine (hconv_int.norm.const_mul M).mono'
        (hconv_int.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
    have heq_Lp : fractionalHeatEvolution n s t (hpC₂.toLp pC) =
        hconv_L2.toLp (K ⋆[ContinuousLinearMap.mul ℂ ℂ] pC) := by
      apply (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).injective
      change 𝓕 (fractionalHeatEvolution n s t (hpC₂.toLp pC)) =
        𝓕 (hconv_L2.toLp (K ⋆[ContinuousLinearMap.mul ℂ ℂ] pC))
      rw [fractionalHeatEvolution_def, Lp.fourier_fourierMultiplierCLM]
      refine Lp.ext ?_
      filter_upwards [
        Lp.coeFn_lpSMul (r := 2) (fractionalHeatSymbolLTop n s t) (𝓕 (hpC₂.toLp pC)),
        coeFn_fractionalHeatSymbolLTop (n := n) hs₀ ht.le,
        hpC₁.coeFn_fourier_toLp hpC₂,
        hconv_int.coeFn_fourier_toLp hconv_L2] with ξ h1 h2 h3 h4
      rw [h1]
      change (fractionalHeatSymbolLTop n s t : EuclideanSpace ℝ (Fin n) → ℂ) ξ *
          (𝓕 (hpC₂.toLp pC) : Lp ℂ 2 volume) ξ = _
      rw [h2, h3, h4, hconv_fourier]
    rw [heq_Lp, ← hconv_eq]
    exact hconv_L2.coeFn_toLp

end L2Evolution

end Papers.arxiv_2508_13487
