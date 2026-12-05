module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz El Ghazouani, Fouad Ibrahim Abdou
   Amir, Khoulane Mohamed, M'hamed Elomari, "Time Reparametrization, Not Fractional Calculus: A
   Reassessment of the Conformable Derivative", arXiv:2512.22366,
   https://arxiv.org/abs/2512.22366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22366.Defs
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Caputo Fractional Lorenz System and Non-Local Memory Separation (`arXiv:2512.22366v1`, §5.3)

Formalizes Section 5.3 of El Ghazouani, Amir, Mohamed, and Elomari (`arXiv:2512.22366v1`) under
standard Lean axioms:

- **Caputo Fractional Lorenz System (`IsCaputoLorenzSol`)**: Formulation of the fractional Lorenz
  system ${}^C D_{0^+}^\alpha \mathbf{x}(t) = F_{\sigma,\rho,\beta}(\mathbf{x}(t))$ on
  $(0, \infty)$ using `MeasureTheory.caputoDeriv`.
- **Half-Order Caputo Evaluation (`caputoDeriv_half_id`)**: Exact closed-form evaluation
  $({}^C D_{0^+}^{1/2} \mathrm{id})(t) = \frac{2\sqrt{t}}{\Gamma(1/2)}$ for $t > 0$.
- **Non-Local Memory Separation (`caputoDeriv_nonlocal_memory_separation`)**: Explicit construction
  of two $C^2$ functions $f_1, f_2 : \mathbb{R} \to \mathbb{R}$ agreeing identically on
  $[1/2, \infty)$ (hence having identical classical and weighted-conformable derivatives at $t = 1$
  for every weight $\psi$), yet having distinct half-order Caputo derivatives at $t = 1$ due to
  the hereditary memory integral over $(0, 1/2)$.
- **Impossibility of Local Time Reparametrization (`no_time_reparam_for_caputo`)**: Proof that no
  weight function $\psi : \mathbb{R} \to \mathbb{R}$ can express
  $({}^C D_{0^+}^{1/2} f)(t)$ as $\psi(t) f'(t)$ on $C^2$ functions for $t > 0$.

## Source correspondence

`Critical.tex` (`arXiv:2512.22366v1`, Section 5.3, lines 684–772).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_22366

open Filter FractionalCalculus MeasureTheory Set
open scoped ContDiff Topology

public section

/-- Trajectory of the Caputo fractional Lorenz system
${}^C D_{0^+}^\alpha \mathbf{x}(t) = F_{\sigma,\rho,\beta}(\mathbf{x}(t))$ for $t > 0$
(`arXiv:2512.22366v1`, Section 5.3). -/
def IsCaputoLorenzSol (α σ ρ β : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t : ℝ, 0 < t → caputoDeriv α 0 x t = lorenzField σ ρ β (x t)

/-- Definitional unfolding of `IsCaputoLorenzSol`. -/
theorem isCaputoLorenzSol_def (α σ ρ β : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsCaputoLorenzSol α σ ρ β x =
      ∀ t : ℝ, 0 < t → caputoDeriv α 0 x t = lorenzField σ ρ β (x t) := by
  rfl

/-- Simp characterization of `IsCaputoLorenzSol`. -/
@[simp]
theorem isCaputoLorenzSol_iff {α σ ρ β : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsCaputoLorenzSol α σ ρ β x ↔
      ∀ t : ℝ, 0 < t → caputoDeriv α 0 x t = lorenzField σ ρ β (x t) := by
  rfl

/-- Half-order Caputo derivative of the identity function on $(0, \infty)$:
$({}^C D_{0^+}^{1/2} \mathrm{id})(t) = \frac{2\sqrt{t}}{\Gamma(1/2)}$ for $t > 0$. -/
theorem caputoDeriv_half_id {t : ℝ} (ht : 0 < t) :
    caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ s) t = 2 * Real.sqrt t / Real.Gamma (1 / 2) := by
  rw [caputoDeriv_def]
  have hd : deriv (fun s : ℝ ↦ s) = fun _ : ℝ ↦ (1 : ℝ) := by
    ext s; exact deriv_id s
  rw [hd, riemannLiouvilleIntegral_const (by norm_num : (0 : ℝ) < 1 - 1 / 2) ht.le (1 : ℝ)]
  simp only [sub_zero, smul_eq_mul, mul_one]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← Real.sqrt_eq_rpow, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  field_simp

private noncomputable def memoryBump (s : ℝ) : ℝ := (max 0 (1 / 2 - s)) ^ 3

private noncomputable def memoryBumpDeriv (s : ℝ) : ℝ := -3 * (max 0 (1 / 2 - s)) ^ 2

private noncomputable def memoryBumpDeriv2 (s : ℝ) : ℝ := 6 * max 0 (1 / 2 - s)

private lemma hasDerivAt_memoryBump (s : ℝ) :
    HasDerivAt memoryBump (memoryBumpDeriv s) s := by
  rcases lt_trichotomy s (1 / 2) with hlt | rfl | hgt
  · have hev : memoryBump =ᶠ[𝓝 s] fun u ↦ (1 / 2 - u) ^ 3 := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      have hpos : 0 ≤ 1 / 2 - u := sub_nonneg.mpr (mem_Iio.mp hu).le
      dsimp only [memoryBump]
      rw [max_eq_right hpos]
    have h1 : HasDerivAt (fun u : ℝ ↦ (1 / 2 - u) ^ 3)
        (3 * (1 / 2 - s) ^ 2 * (-1)) s := by
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 / 2 - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (1 / 2 : ℝ)
      simpa using hsub.fun_pow 3
    have hval : 3 * (1 / 2 - s) ^ 2 * (-1) = memoryBumpDeriv s := by
      have hpos : 0 ≤ 1 / 2 - s := sub_nonneg.mpr hlt.le
      dsimp only [memoryBumpDeriv]
      rw [max_eq_right hpos]
      ring
    rw [hval] at h1
    exact h1.congr_of_eventuallyEq hev
  · have hzero : memoryBump (1 / 2) = 0 ∧ memoryBumpDeriv (1 / 2) = 0 := by
      simp [memoryBump, memoryBumpDeriv]
    rw [hzero.2, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.eventually_of_mem (nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℝ) (Real.sqrt_pos.mpr hε))) fun h hh ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul, hzero.1, sub_zero]
    have hle : |h⁻¹ * memoryBump (1 / 2 + h)| ≤ |h| ^ 2 := by
      by_cases hh0 : h = 0
      · simp [hh0]
      · have hsub : 1 / 2 - (1 / 2 + h) = -h := by ring
        have hmax_le : max 0 (-h) ≤ |h| := max_le (abs_nonneg h) (neg_le_abs h)
        have hmax_nn : 0 ≤ max 0 (-h) := le_max_left 0 (-h)
        calc |h⁻¹ * memoryBump (1 / 2 + h)|
            = |h|⁻¹ * (max 0 (-h)) ^ 3 := by
              rw [abs_mul, abs_inv, memoryBump, hsub, abs_pow, abs_of_nonneg hmax_nn]
          _ ≤ |h|⁻¹ * |h| ^ 3 := by gcongr
          _ = |h| ^ 2 := by
              have habs : |h| ≠ 0 := abs_ne_zero.mpr hh0
              field_simp
    calc |h⁻¹ * memoryBump (1 / 2 + h)|
        ≤ |h| ^ 2 := hle
      _ < (Real.sqrt ε) ^ 2 :=
          sq_lt_sq.mpr (by rwa [abs_of_pos (Real.sqrt_pos.mpr hε), abs_abs])
      _ = ε := Real.sq_sqrt hε.le
  · have hev : memoryBump =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      have hneg : 1 / 2 - u ≤ 0 := sub_nonpos.mpr (mem_Ioi.mp hu).le
      dsimp only [memoryBump]
      rw [max_eq_left hneg]
      norm_num
    have hval : (0 : ℝ) = memoryBumpDeriv s := by
      have hneg : 1 / 2 - s ≤ 0 := sub_nonpos.mpr hgt.le
      dsimp only [memoryBumpDeriv]
      rw [max_eq_left hneg]
      norm_num
    rw [← hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_memoryBumpDeriv (s : ℝ) :
    HasDerivAt memoryBumpDeriv (memoryBumpDeriv2 s) s := by
  rcases lt_trichotomy s (1 / 2) with hlt | rfl | hgt
  · have hev : memoryBumpDeriv =ᶠ[𝓝 s] fun u ↦ -3 * (1 / 2 - u) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      have hpos : 0 ≤ 1 / 2 - u := sub_nonneg.mpr (mem_Iio.mp hu).le
      dsimp only [memoryBumpDeriv]
      rw [max_eq_right hpos]
    have h1 : HasDerivAt (fun u : ℝ ↦ -3 * (1 / 2 - u) ^ 2)
        (-3 * (2 * (1 / 2 - s) ^ 1 * (-1))) s := by
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 / 2 - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (1 / 2 : ℝ)
      simpa using (hsub.fun_pow 2).const_mul (-3 : ℝ)
    have hval : -3 * (2 * (1 / 2 - s) ^ 1 * (-1)) = memoryBumpDeriv2 s := by
      have hpos : 0 ≤ 1 / 2 - s := sub_nonneg.mpr hlt.le
      dsimp only [memoryBumpDeriv2]
      rw [max_eq_right hpos]
      ring
    rw [hval] at h1
    exact h1.congr_of_eventuallyEq hev
  · have hzero : memoryBumpDeriv (1 / 2) = 0 ∧ memoryBumpDeriv2 (1 / 2) = 0 := by
      simp [memoryBumpDeriv, memoryBumpDeriv2]
    rw [hzero.2, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.eventually_of_mem (nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℝ) (div_pos hε three_pos))) fun h hh ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul, hzero.1, sub_zero]
    have hle : |h⁻¹ * memoryBumpDeriv (1 / 2 + h)| ≤ 3 * |h| := by
      by_cases hh0 : h = 0
      · simp [hh0]
      · have hsub : 1 / 2 - (1 / 2 + h) = -h := by ring
        have hmax_le : max 0 (-h) ≤ |h| := max_le (abs_nonneg h) (neg_le_abs h)
        have hmax_nn : 0 ≤ max 0 (-h) := le_max_left 0 (-h)
        calc |h⁻¹ * memoryBumpDeriv (1 / 2 + h)|
            = |h|⁻¹ * (3 * (max 0 (-h)) ^ 2) := by
              rw [abs_mul, abs_inv, memoryBumpDeriv, hsub, abs_mul, abs_pow,
                abs_of_nonneg hmax_nn]
              norm_num
          _ ≤ |h|⁻¹ * (3 * |h| ^ 2) := by gcongr
          _ = 3 * |h| := by
              have habs : |h| ≠ 0 := abs_ne_zero.mpr hh0
              field_simp
    calc |h⁻¹ * memoryBumpDeriv (1 / 2 + h)|
        ≤ 3 * |h| := hle
      _ < 3 * (ε / 3) := mul_lt_mul_of_pos_left hh three_pos
      _ = ε := mul_div_cancel₀ ε three_ne_zero
  · have hev : memoryBumpDeriv =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      have hneg : 1 / 2 - u ≤ 0 := sub_nonpos.mpr (mem_Ioi.mp hu).le
      dsimp only [memoryBumpDeriv]
      rw [max_eq_left hneg]
      norm_num
    have hval : (0 : ℝ) = memoryBumpDeriv2 s := by
      have hneg : 1 / 2 - s ≤ 0 := sub_nonpos.mpr hgt.le
      dsimp only [memoryBumpDeriv2]
      rw [max_eq_left hneg]
      norm_num
    rw [← hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_two_memoryBump : ContDiff ℝ 2 memoryBump := by
  have hd1 : deriv memoryBump = memoryBumpDeriv :=
    funext fun s ↦ (hasDerivAt_memoryBump s).deriv
  have hd2 : deriv memoryBumpDeriv = memoryBumpDeriv2 :=
    funext fun s ↦ (hasDerivAt_memoryBumpDeriv s).deriv
  have hcont2 : Continuous memoryBumpDeriv2 :=
    continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id))
  have hdiff1 : Differentiable ℝ memoryBump := fun s ↦ (hasDerivAt_memoryBump s).differentiableAt
  have hdiff2 : Differentiable ℝ memoryBumpDeriv :=
    fun s ↦ (hasDerivAt_memoryBumpDeriv s).differentiableAt
  have hcd1 : ContDiff ℝ 1 memoryBumpDeriv :=
    contDiff_one_iff_deriv.mpr ⟨hdiff2, by rw [hd2]; exact hcont2⟩
  exact (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hdiff1, by simp, by rw [hd1]; exact hcd1⟩

private lemma caputoDeriv_half_memoryBump_neg :
    caputoDeriv (1 / 2) 0 memoryBump 1 < 0 := by
  have hd1 : deriv memoryBump = memoryBumpDeriv :=
    funext fun s ↦ (hasDerivAt_memoryBump s).deriv
  have hcont1 : Continuous memoryBumpDeriv :=
    continuous_const.mul ((continuous_const.max (continuous_const.sub continuous_id)).pow 2)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [caputoDeriv_def, hd1, hhalf, riemannLiouvilleIntegral_def]
  let g : ℝ → ℝ := fun s ↦
    -((1 - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) * memoryBumpDeriv s
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hint : IntegrableOn g (Ioo 0 1) := by
    have hrl : IntegrableOn
        (fun s ↦ ((1 - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) • memoryBumpDeriv s)
        (Ioo 0 1) :=
      ContinuousOn.riemannLiouvilleIntegrable (by norm_num) hcont1.continuousOn
    refine hrl.neg.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    simp [g, smul_eq_mul]
  have hnonneg : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ g s := by
    intro s hs
    have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    have hk : 0 ≤ (1 - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2) := by positivity
    have hbd : memoryBumpDeriv s ≤ 0 := by
      dsimp only [memoryBumpDeriv]
      have hsq : 0 ≤ (max 0 (1 / 2 - s)) ^ 2 := sq_nonneg _
      nlinarith
    dsimp only [g]
    nlinarith
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ Function.support g ∩ Ioo 0 1 := by
    intro s hs
    refine ⟨?_, ⟨hs.1, hs.2.trans (by norm_num)⟩⟩
    rw [Function.mem_support]
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hs_half : 0 < 1 / 2 - s := sub_pos.mpr hs.2
    have hbd : memoryBumpDeriv s < 0 := by
      dsimp only [memoryBumpDeriv]
      rw [max_eq_right hs_half.le]
      have hsq : 0 < (1 / 2 - s) ^ 2 := sq_pos_of_pos hs_half
      nlinarith
    have hk : 0 < (1 - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2) := by positivity
    dsimp only [g]
    nlinarith
  have hpos_vol : 0 < volume (Function.support g ∩ Ioo 0 1) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]
    norm_num
  have hpos_int : 0 < ∫ s in Ioo 0 1, g s :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnonneg)) hint).mpr hpos_vol
  have hneg_eq : (∫ s in Ioo 0 1, ((1 - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) •
      memoryBumpDeriv s) = -(∫ s in Ioo 0 1, g s) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp [g, smul_eq_mul]
  rw [hneg_eq]
  linarith

/-- **Non-local memory separation** (`arXiv:2512.22366v1`, Section 5.3): There exist two $C^2$
functions $f_1, f_2 : \mathbb{R} \to \mathbb{R}$ agreeing identically on $[1/2, \infty)$ (hence
having identical classical and weighted-conformable derivatives at $t = 1$ for every weight
$\psi$), yet having distinct half-order Caputo derivatives at $t = 1$ due to the hereditary memory
integral over $(0, 1/2)$. -/
theorem caputoDeriv_nonlocal_memory_separation :
    ∃ f₁ f₂ : ℝ → ℝ,
      ContDiff ℝ 2 f₁ ∧
        ContDiff ℝ 2 f₂ ∧
        EqOn f₁ f₂ (Ici (1 / 2)) ∧
        (∀ ψ : ℝ → ℝ, weightedConformableDeriv ψ f₁ 1 = weightedConformableDeriv ψ f₂ 1) ∧
        deriv f₁ 1 = deriv f₂ 1 ∧
        caputoDeriv (1 / 2) 0 f₁ 1 ≠ caputoDeriv (1 / 2) 0 f₂ 1 := by
  have heqOn : EqOn (fun _ : ℝ ↦ (0 : ℝ)) memoryBump (Ici (1 / 2)) := by
    intro s hs
    have hneg : 1 / 2 - s ≤ 0 := sub_nonpos.mpr hs
    dsimp only [memoryBump]
    rw [max_eq_left hneg]
    norm_num
  have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (1 : ℝ)] memoryBump := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with s hs
    exact heqOn (Ioi_subset_Ici_self hs)
  have hderiv1 : deriv (fun _ : ℝ ↦ (0 : ℝ)) 1 = deriv memoryBump 1 := hev.deriv_eq
  refine ⟨fun _ ↦ 0, memoryBump, contDiff_const, contDiff_two_memoryBump, heqOn,
    fun ψ ↦ ?_, hderiv1, ?_⟩
  · simp only [weightedConformableDeriv_eq_smul_deriv, hderiv1]
  · rw [caputoDeriv_const]
    exact caputoDeriv_half_memoryBump_neg.ne'

/-- **Impossibility of local time-reparametrization for Caputo derivatives**
(`arXiv:2512.22366v1`, Section 5.3): No weight function $\psi : \mathbb{R} \to \mathbb{R}$ can
express the half-order Caputo derivative $({}^C D_{0^+}^{1/2} f)(t)$ as $\psi(t) f'(t)$ on
$C^2$ functions for $t > 0$. -/
theorem no_time_reparam_for_caputo :
    ¬ ∃ ψ : ℝ → ℝ, ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → ∀ t : ℝ, 0 < t →
      caputoDeriv (1 / 2) 0 f t = ψ t * deriv f t := by
  rintro ⟨ψ, hψ⟩
  have h0 : deriv memoryBump 1 = 0 := by
    rw [(hasDerivAt_memoryBump 1).deriv]
    dsimp only [memoryBumpDeriv]
    rw [max_eq_left (by norm_num : (1 : ℝ) / 2 - 1 ≤ 0)]
    norm_num
  have heq := hψ memoryBump contDiff_two_memoryBump 1 zero_lt_one
  have hneg := caputoDeriv_half_memoryBump_neg
  rw [h0, mul_zero] at heq
  linarith

end

end Papers.arxiv_2512_22366
