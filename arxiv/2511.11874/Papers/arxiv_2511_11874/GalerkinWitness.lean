module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Kobaisi, Dmitry Ammosov,
   Yalchin Efendiev, Wing Tat Leung, Buzheng Shan, "Dynamic nonlinear multicontinuum
   homogenization of systems with intrinsically evolving microstructure", arXiv:2511.11874,
   https://arxiv.org/abs/2511.11874. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11874.GalerkinCells
public import Papers.arxiv_2511_11874.Galerkin

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Concrete 2D Dual-Continuum Galerkin Non-Vacuity Witness

This module instantiates the oversampled Galerkin RVE cell problems and macroscopic pressure PDE
from `Papers.arxiv_2511_11874.GalerkinCells` and `Papers.arxiv_2511_11874.Galerkin` on a
smooth 2D dual-continuum rectangle $R_\omega = [-1, 1] \times [0, 1]$ with unit mobility and exact
polynomial basis functions.

## Main declarations

* `Papers.arxiv_2511_11874.dualCellConcentration`,
  `Papers.arxiv_2511_11874.planarDualAvgBasis`,
  `Papers.arxiv_2511_11874.planarDualGradBasis`,
  `Papers.arxiv_2511_11874.planarDualCell_nonvacuity_witness`,
  `Papers.arxiv_2511_11874.planarDualKinkConcPot`,
  `Papers.arxiv_2511_11874.planarDualHighContrastMob`,
  `Papers.arxiv_2511_11874.planarDualCell_concCoupled_highContrast_witness`.

## Source correspondence

* `paper6.tex`, lines 289–329 and 378–434:
  non-vacuity verification of `IsGalerkinAvgCellSolutionOn`, `IsGalerkinGradCellSolutionOn`,
  nonzero `galerkinBeta`/`galerkinAlphaTensor`, and `IsGalerkinMacroPressureSolOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11874

open Function InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

section MacroscopicWitness

/-- Explicit dual-continuum concentration profile taking value $3/4 \in [1/2, 1]$ on $\{x_0 < 0\}$
and $1/4 \in [0, 1/2)$ on $\{x_0 \ge 0\}$, splitting $[-1, 1] \times [0, 1]$ into two equal-area
continua. -/
def dualCellConcentration (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 < 0 then 3 / 4 else 1 / 4

/-- Pointwise evaluation formula for `dualCellConcentration`. -/
@[simp, grind =]
theorem dualCellConcentration_apply (x : EuclideanSpace ℝ (Fin 2)) :
    dualCellConcentration x = if x 0 < 0 then 3 / 4 else 1 / 4 := rfl

/-- Smooth 2D average-basis functions $\phi_0^p(x) = \frac{1}{2} - x_0$ and
$\phi_1^p(x) = \frac{1}{2} + x_0$ on $[-1, 1] \times [0, 1]$, forming a partition of unity with
average $1$ on their own continuum and $0$ on the complementary continuum. -/
def planarDualAvgBasis : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | ⟨0, _⟩ => fun x ↦ 1 / 2 - x 0
  | ⟨1, _⟩ => fun x ↦ 1 / 2 + x 0

/-- Smooth 2D gradient-basis functions $\phi_i^{p,0}(x) = x_0^2 - 1/3$ and
$\phi_i^{p,1}(x) = x_1 - 1/2$ on $[-1, 1] \times [0, 1]$. -/
def planarDualGradBasis (_i : Fin 2) : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | ⟨0, _⟩ => fun x ↦ (x 0) ^ 2 - 1 / 3
  | ⟨1, _⟩ => fun x ↦ x 1 - 1 / 2

private lemma hasGradientAt_proj_fin2 (m : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y m) (EuclideanSpace.single m 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, PiLp.single_apply, PiLp.proj_apply]
  fin_cases m <;> simp

private lemma gradient_planarDualAvgBasis_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (planarDualAvgBasis 0) x = -EuclideanSpace.single 0 1 := by
  have hg : HasGradientAt (planarDualAvgBasis 0) (-EuclideanSpace.single 0 1) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 / 2 - t) (-1) (x 0) :=
      (hasDerivAt_id (x 0)).const_sub (1 / 2 : ℝ)
    simpa [planarDualAvgBasis, Function.comp_def] using HasDerivAt.comp_hasGradientAt
      (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (x := x) hd (hasGradientAt_proj_fin2 0 x)
  exact hg.gradient

private lemma gradient_planarDualGradBasis_zero (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (planarDualGradBasis i 0) x = (2 * x 0) • EuclideanSpace.single 0 1 := by
  have hg : HasGradientAt (planarDualGradBasis i 0)
      ((2 * x 0) • EuclideanSpace.single 0 1) x := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1 / 3) (2 * x 0) (x 0) := by
      simpa using ((hasDerivAt_pow 2 (x 0)).sub_const (1 / 3 : ℝ))
    exact HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (x := x)
      hpow (hasGradientAt_proj_fin2 0 x)
  exact hg.gradient

private lemma setIntegral_left_half_rect (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ico (-1) 0 ∧ x 1 ∈ Set.Icc 0 1}, g x) =
      ∫ x in planarRect (-1) 0 0 1, g x := by
  refine MeasureTheory.setIntegral_congr_set ?_
  rw [MeasureTheory.ae_eq_set]
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ico (-1) 0 ∧ x 1 ∈ Set.Icc 0 1} ⊆
      planarRect (-1) 0 0 1 := fun x hx ↦
    ⟨⟨hx.1.1, le_of_lt hx.1.2⟩, hx.2⟩
  have hdiff : planarRect (-1) 0 0 1 \
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ico (-1) 0 ∧ x 1 ∈ Set.Icc 0 1} ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} := fun x hx ↦ by
    rcases hx with ⟨⟨⟨hx0a, hx0b⟩, hx1⟩, hnot⟩
    by_contra hne
    exact hnot ⟨⟨hx0a, lt_of_le_of_ne hx0b hne⟩, hx1⟩
  have hmeas0 : volume {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = 0 := by
    let p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
    have hker : LinearMap.ker p ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ LinearMap.ker p := by
        rw [htop]; trivial
      simp [p] at hmem
    have heq : {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = (LinearMap.ker p : Set _) := by
      ext x; simp [p]
    rw [heq]
    exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker p) hker
  have hempty : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ico (-1) 0 ∧ x 1 ∈ Set.Icc 0 1} \
      planarRect (-1) 0 0 1 = ∅ := Set.sdiff_eq_empty.mpr hsub
  refine ⟨by rw [hempty]; exact measure_empty, measure_mono_null hdiff hmeas0⟩

/-- **Concrete 2D intended-domain non-vacuity witness.** On $R_\omega = [-1, 1] \times [0, 1]$
with constant mobility $\lambda \equiv 1$, equal-area dual continua induced by
`dualCellConcentration`, and test space $V_{\mathrm{test}}$ consisting of all smooth compactly
supported test functions on the open interior $\Omega_R = (-1, 1) \times (0, 1)$:
1. $\beta_{00} = 1 > 0$ and $\alpha_{00}^{00} = 4/3 > 0$;
2. $\phi_0^p = \frac{1}{2} - x_0$ solves `IsGalerkinAvgCellSolutionOn` with zero multipliers;
3. $\phi_0^{p,0} = x_0^2 - \frac{1}{3}$ solves `IsGalerkinGradCellSolutionOn` with nonzero
   multipliers $\beta_{0j}^{00} = -2$ and exact continuum centroids $\tilde{x}_{0,j}$;
4. $(P_0(x) = x_0^2, P_1 = 0, C = 0)$ solves `IsGalerkinMacroPressureSolOn` with smooth
   non-zero source $f_0^p(x) = -\frac{8}{3} + x_0^2$. -/
theorem planarDualCell_nonvacuity_witness :
    let R_ω := planarRect (-1) 1 0 1
    let Ω_R : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨{x | x 0 ∈ Set.Ioo (-1) 1 ∧ x 1 ∈ Set.Ioo 0 1},
        (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
          (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)⟩
    let V_test : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
      {q | ∃ φ : 𝓓(Ω_R, ℝ), q = (φ : EuclideanSpace ℝ (Fin 2) → ℝ)}
    let P : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ if i = 0 then (x 0) ^ 2 else 0
    let C : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let α : Fin 2 → Fin 2 → Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i j m n _ ↦ galerkinAlphaTensor R_ω (fun _ _ ↦ 1) dualCellConcentration
        planarDualGradBasis i j n m
    let β : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i j _ ↦ galerkinBeta R_ω (fun _ _ ↦ 1) dualCellConcentration planarDualAvgBasis i j
    let fP : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ if i = 0 then -8 / 3 + (x 0) ^ 2 else -8 / 3 - (x 0) ^ 2
    let x_tilde : Fin 2 → ℝ :=
      fun j ↦ continuumCentroid dualContinuumIntervals R_ω dualCellConcentration j 0
    galerkinBeta R_ω (fun _ _ ↦ 1) dualCellConcentration planarDualAvgBasis 0 0 = 1 ∧
    galerkinAlphaTensor R_ω (fun _ _ ↦ 1) dualCellConcentration planarDualGradBasis 0 0 0 0 =
      4 / 3 ∧
    IsGalerkinAvgCellSolutionOn dualContinuumIntervals (fun _ : Fin 1 ↦ R_ω) R_ω
      dualCellConcentration (fun _ ↦ 1) V_test (planarDualAvgBasis 0) (fun _ _ ↦ 0) 0 ∧
    IsGalerkinGradCellSolutionOn dualContinuumIntervals (fun _ : Fin 1 ↦ R_ω) R_ω
      0 dualCellConcentration (fun _ ↦ 1) V_test (planarDualGradBasis 0 0)
      (fun _ _ ↦ -2) x_tilde 0 0 ∧
    IsGalerkinMacroPressureSolOn α β (fun _ _ _ _ ↦ 0) (fun _ _ _ ↦ 0) fP P C Set.univ := by
  intro R_ω Ω_R V_test P C α β fP x_tilde
  have hvolR : volume.real R_ω = 2 := by
    change volume.real (planarRect (-1) 1 0 1) = 2
    rw [volume_real_planarRect (by norm_num) (by norm_num)]
    norm_num
  have hbeta_val : ∀ i j,
      galerkinBeta R_ω (fun _ _ ↦ 1) dualCellConcentration planarDualAvgBasis i j =
        if i = j then 1 else -1 := by
    intro i j
    rw [galerkinBeta_def, hvolR]
    have hgrad1 : ∀ x, gradient (planarDualAvgBasis 1) x = EuclideanSpace.single 0 1 := by
      intro x
      have hg : HasGradientAt (planarDualAvgBasis 1) (EuclideanSpace.single 0 1) x := by
        have hd : HasDerivAt (fun t : ℝ ↦ 1 / 2 + t) 1 (x 0) :=
          (hasDerivAt_id (x 0)).const_add (1 / 2 : ℝ)
        simpa [planarDualAvgBasis, Function.comp_def] using HasDerivAt.comp_hasGradientAt
          (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (x := x) hd (hasGradientAt_proj_fin2 0 x)
      exact hg.gradient
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have h1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) *
          ⟪gradient (planarDualAvgBasis 0) x, gradient (planarDualAvgBasis 0) x⟫_ℝ) =
          fun _ ↦ 1 := by
        ext x; rw [gradient_planarDualAvgBasis_zero, real_inner_self_eq_norm_sq]; simp
      rw [h1]; dsimp only [R_ω]
      rw [setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
    · have h1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) *
          ⟪gradient (planarDualAvgBasis 0) x, gradient (planarDualAvgBasis 1) x⟫_ℝ) =
          fun _ ↦ -1 := by
        ext x; rw [gradient_planarDualAvgBasis_zero, hgrad1, inner_neg_left,
          real_inner_self_eq_norm_sq]; simp
      rw [h1]; dsimp only [R_ω]
      rw [setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
    · have h1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) *
          ⟪gradient (planarDualAvgBasis 1) x, gradient (planarDualAvgBasis 0) x⟫_ℝ) =
          fun _ ↦ -1 := by
        ext x; rw [gradient_planarDualAvgBasis_zero, hgrad1, inner_neg_right,
          real_inner_self_eq_norm_sq]; simp
      rw [h1]; dsimp only [R_ω]
      rw [setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
    · have h1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) *
          ⟪gradient (planarDualAvgBasis 1) x, gradient (planarDualAvgBasis 1) x⟫_ℝ) =
          fun _ ↦ 1 := by
        ext x; rw [hgrad1, real_inner_self_eq_norm_sq]; simp
      rw [h1]; dsimp only [R_ω]
      rw [setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
  have halpha0000 :
      galerkinAlphaTensor R_ω (fun _ _ ↦ 1) dualCellConcentration planarDualGradBasis 0 0 0 0 =
        4 / 3 := by
    rw [galerkinAlphaTensor_def, hvolR]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) *
        ⟪gradient (planarDualGradBasis 0 0) x, gradient (planarDualGradBasis 0 0) x⟫_ℝ) =
        fun x ↦ (fun t : ℝ ↦ 4 * t ^ 2) (x 0) * (fun _ : ℝ ↦ (1 : ℝ)) (x 1) := by
      ext x
      rw [gradient_planarDualGradBasis_zero, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      simp; ring
    rw [hfun]; dsimp only [R_ω]
    rw [setIntegral_planarRect_sep (f₀ := fun t : ℝ ↦ 4 * t ^ 2) (f₁ := fun _ : ℝ ↦ (1 : ℝ))
      (by norm_num) (by norm_num)]
    have hint0 : (∫ t in (-1 : ℝ)..1, 4 * t ^ 2) = 8 / 3 := by
      have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3 / 3) (4 * t ^ 2) t := fun t _ ↦ by
        simpa using ((hasDerivAt_pow 3 t).const_mul (4 : ℝ)).div_const 3 |>.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)]
      norm_num
    rw [hint0, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have halpha_ij00 : ∀ i j,
      galerkinAlphaTensor R_ω (fun _ _ ↦ 1) dualCellConcentration planarDualGradBasis i j 0 0 =
        4 / 3 := fun i j ↦ by
    simpa [planarDualGradBasis] using halpha0000
  have halpha_ij_other : ∀ i j m n, (m ≠ 0 ∨ n ≠ 0) →
      galerkinAlphaTensor R_ω (fun _ _ ↦ 1) dualCellConcentration planarDualGradBasis i j n m =
        if m = 1 ∧ n = 1 then 1 else 0 := by
    intro i j m n hmn
    have hgrad1 : ∀ k x, gradient (planarDualGradBasis k 1) x = EuclideanSpace.single 1 1 := by
      intro k x
      have hg : HasGradientAt (planarDualGradBasis k 1) (EuclideanSpace.single 1 1) x := by
        have hd : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 (x 1) :=
          (hasDerivAt_id (x 1)).sub_const (1 / 2 : ℝ)
        simpa [planarDualGradBasis, Function.comp_def] using HasDerivAt.comp_hasGradientAt
          (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (x := x) hd (hasGradientAt_proj_fin2 1 x)
      exact hg.gradient
    rw [galerkinAlphaTensor_def, hvolR]
    fin_cases m <;> fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact absurd hmn (by simp)
    · have h0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) *
          ⟪gradient (planarDualGradBasis i 0) x, gradient (planarDualGradBasis j 1) x⟫_ℝ) =
          fun _ ↦ 0 := by
        ext x; rw [gradient_planarDualGradBasis_zero, hgrad1, real_inner_smul_left]
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.single_apply]
      rw [h0, MeasureTheory.integral_zero]; simp
    · have h0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) *
          ⟪gradient (planarDualGradBasis i 1) x, gradient (planarDualGradBasis j 0) x⟫_ℝ) =
          fun _ ↦ 0 := by
        ext x; rw [gradient_planarDualGradBasis_zero, hgrad1, real_inner_smul_right]
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.single_apply]
      rw [h0, MeasureTheory.integral_zero]; simp
    · have h1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) *
          ⟪gradient (planarDualGradBasis i 1) x, gradient (planarDualGradBasis j 1) x⟫_ℝ) =
          fun _ ↦ 1 := by
        ext x; rw [hgrad1, hgrad1, real_inner_self_eq_norm_sq]; simp
      rw [h1]; dsimp only [R_ω]
      rw [setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
  have hind0 : ∀ x, continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x) =
      Set.indicator {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0} (fun _ ↦ 1) x := by
    intro x
    by_cases hx : x 0 < 0
    · rw [Set.indicator_of_mem hx, continuumIndicator_mem]
      simp [dualCellConcentration_apply, hx]; norm_num
    · rw [Set.indicator_of_notMem hx, continuumIndicator_notMem]
      simp [dualCellConcentration_apply, hx]; norm_num
  have hind1 : ∀ x, continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x) =
      Set.indicator {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} (fun _ ↦ 1) x := by
    intro x
    by_cases hx : x 0 < 0
    · rw [Set.indicator_of_notMem (not_le.mpr hx), continuumIndicator_notMem]
      simp [dualCellConcentration_apply, hx]; norm_num
    · rw [Set.indicator_of_mem (le_of_not_gt hx), continuumIndicator_mem]
      simp [dualCellConcentration_apply, hx]; norm_num
  have hset0 : R_ω ∩ {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0} =
      {x | x 0 ∈ Set.Ico (-1) 0 ∧ x 1 ∈ Set.Icc 0 1} := by
    ext x
    simp only [Set.mem_inter_iff, R_ω, mem_planarRect_iff, Set.mem_ofPred_eq, Set.mem_Icc,
      Set.mem_Ico]
    constructor
    · rintro ⟨⟨⟨hx0a, _⟩, hx1⟩, hlt⟩; exact ⟨⟨hx0a, hlt⟩, hx1⟩
    · rintro ⟨⟨hx0a, hx0b⟩, hx1⟩; exact ⟨⟨⟨hx0a, le_of_lt (lt_of_lt_of_le hx0b (by norm_num))⟩,
        hx1⟩, hx0b⟩
  have hset1 : R_ω ∩ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} = planarRect 0 1 0 1 := by
    ext x
    simp only [Set.mem_inter_iff, R_ω, mem_planarRect_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, hx0b⟩, hx1⟩, hge⟩; exact ⟨⟨hge, hx0b⟩, hx1⟩
    · rintro ⟨⟨hx0a, hx0b⟩, hx1⟩; exact ⟨⟨⟨le_trans (by norm_num) hx0a, hx0b⟩, hx1⟩, hx0a⟩
  have hmeas_lt : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0} :=
    measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
      measurable_const
  have hmeas_ge : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} :=
    measurableSet_le measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hint_left : ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∫ x in R_ω, g x * continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x)) =
        ∫ x in planarRect (-1) 0 0 1, g x := by
    intro g
    have hfun : (fun x ↦ g x * continuumIndicator dualContinuumIntervals 0
        (dualCellConcentration x)) =
        Set.indicator {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0} g := by
      ext x
      rw [hind0 x]
      by_cases hx : x ∈ {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0}
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    rw [hfun, MeasureTheory.setIntegral_indicator hmeas_lt, hset0]
    exact setIntegral_left_half_rect g
  have hint_right : ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∫ x in R_ω, g x * continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x)) =
        ∫ x in planarRect 0 1 0 1, g x := by
    intro g
    have hfun : (fun x ↦ g x * continuumIndicator dualContinuumIntervals 1
        (dualCellConcentration x)) =
        Set.indicator {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} g := by
      ext x
      rw [hind1 x]
      by_cases hx : x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0}
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    rw [hfun, MeasureTheory.setIntegral_indicator hmeas_ge, hset1]
  have hvol0 : continuumVolume dualContinuumIntervals R_ω dualCellConcentration 0 = 1 := by
    rw [continuumVolume_def]
    simpa using hint_left (fun _ ↦ 1) |>.trans (by
      rw [setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num)
  have hvol1 : continuumVolume dualContinuumIntervals R_ω dualCellConcentration 1 = 1 := by
    rw [continuumVolume_def]
    simpa using hint_right (fun _ ↦ 1) |>.trans (by
      rw [setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num)
  have hxtilde0 : x_tilde 0 = -1 / 2 := by
    dsimp only [x_tilde]
    rw [continuumCentroid_def, hvol0, div_one, hint_left (fun x ↦ x 0),
      setIntegral_coord_zero_planarRect (by norm_num) (by norm_num)]
    norm_num
  have hxtilde1 : x_tilde 1 = 1 / 2 := by
    dsimp only [x_tilde]
    rw [continuumCentroid_def, hvol1, div_one, hint_right (fun x ↦ x 0),
      setIntegral_coord_zero_planarRect (by norm_num) (by norm_num)]
    norm_num
  have hibp_deriv0 : ∀ q : 𝓓(Ω_R, ℝ),
      (∫ x in R_ω, TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 0 x) = 0 := by
    intro q
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have hR_open : (Ω_R : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R_ω := fun x hx ↦
      ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
    have hsub : tsupport (q : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ R_ω :=
      q.tsupport_subset.trans hR_open
    have hset : (∫ x in R_ω, TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 0 x) =
        ∫ x, lineDeriv ℝ (q : EuclideanSpace ℝ (Fin 2) → ℝ) x e₀ := by
      have hcongr : (∫ x in R_ω,
          TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 0 x) =
          ∫ x in R_ω, lineDeriv ℝ (q : EuclideanSpace ℝ (Fin 2) → ℝ) x e₀ := by
        refine MeasureTheory.setIntegral_congr_fun ?_ fun x _ ↦ ?_
        · dsimp only [R_ω]; exact measurableSet_planarRect _ _ _ _
        · rw [((q.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv),
            TauCeti.PDE.coordPartial_def]
      refine hcongr.trans
        (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_)
      have hnot : x ∉ tsupport (q : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm ↦ hx (hsub hm)
      rw [((q.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv),
        fderiv_of_notMem_tsupport ℝ hnot]
      simp
    rw [hset]
    exact TestFunction.integral_lineDeriv_eq_zero q e₀
  have hibp_x_deriv0 : ∀ q : 𝓓(Ω_R, ℝ),
      (∫ x in R_ω, x 0 * TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 0 x) =
        -∫ x in R_ω, (q : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
    intro q
    have hR_open : (Ω_R : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R_ω := fun x hx ↦
      ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
    have hsub : tsupport (q : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ R_ω :=
      q.tsupport_subset.trans hR_open
    have h1 : (∫ x in R_ω, x 0 * TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 0 x) =
        ∫ x in (Ω_R : Set (EuclideanSpace ℝ (Fin 2))),
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x *
            TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 0 x := by
      refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).trans
        (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      · have hnot : x ∉ tsupport (q : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm ↦ hx (hsub hm)
        rw [TauCeti.PDE.coordPartial_def, fderiv_of_notMem_tsupport ℝ hnot]
        simp
      · have hnot : x ∉ tsupport (q : EuclideanSpace ℝ (Fin 2) → ℝ) :=
          fun hm ↦ hx (q.tsupport_subset hm)
        rw [TauCeti.PDE.coordPartial_def, fderiv_of_notMem_tsupport ℝ hnot]
        simp
    have h2 : (∫ x in (Ω_R : Set (EuclideanSpace ℝ (Fin 2))),
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x *
            TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 0 x) =
        -∫ x in (Ω_R : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.PDE.coordPartial (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) 0 x *
            (q : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
      have hg : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
          (Ω_R : Set (EuclideanSpace ℝ (Fin 2))) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
      rw [setIntegral_coordPartial_mul_testFunction hg q 0, neg_neg]
    have h3 : (∫ x in (Ω_R : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.PDE.coordPartial (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) 0 x *
            (q : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
        ∫ x in R_ω, (q : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
      have hp1 : ∀ x, TauCeti.PDE.coordPartial (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) 0 x = 1 :=
        fun x ↦ by
        have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
        rw [TauCeti.PDE.coordPartial_def, hf.fderiv]
        simp
      simp_rw [hp1, one_mul]
      exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (q.tsupport_subset hm)).trans
        (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsub hm)).symm
    rw [h1, h2, h3]
  refine ⟨by simpa using hbeta_val 0 0, halpha0000, ?_, ?_, ?_⟩
  · -- IsGalerkinAvgCellSolutionOn for planarDualAvgBasis 0 with β = 0
    refine ⟨fun q hq ↦ ?_, fun j l ↦ ?_⟩
    · rcases hq with ⟨φ, rfl⟩
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, zero_div, zero_mul, add_zero, sub_zero]
      have hinner : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (1 : ℝ) * ⟪gradient (planarDualAvgBasis 0) x,
            gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) =
          fun x ↦ -TauCeti.PDE.coordPartial (φ : EuclideanSpace ℝ (Fin 2) → ℝ) 0 x := by
        ext x
        rw [one_mul, gradient_planarDualAvgBasis_zero, inner_neg_left, real_inner_comm,
          TauCeti.PDE.coordPartial_eq_inner_gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) 0 x]
        simp
      rw [hinner, MeasureTheory.integral_neg, hibp_deriv0 φ, neg_zero]
    · fin_cases l
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · change (∫ x in R_ω, planarDualAvgBasis 0 x *
            continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x)) =
          (if (0 : Fin 2) = 0 then 1 else 0) *
            continuumVolume dualContinuumIntervals R_ω dualCellConcentration 0
        rw [hvol0, hint_left (planarDualAvgBasis 0)]
        simp only [ite_true, one_mul]
        have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ planarDualAvgBasis 0 x) =
            fun x ↦ (fun t : ℝ ↦ 1 / 2 - t) (x 0) * (fun _ : ℝ ↦ (1 : ℝ)) (x 1) := by
          ext x; simp [planarDualAvgBasis]
        rw [hfun, setIntegral_planarRect_sep (f₀ := fun t : ℝ ↦ 1 / 2 - t)
          (f₁ := fun _ : ℝ ↦ (1 : ℝ)) (by norm_num) (by norm_num)]
        have hint : (∫ t in (-1 : ℝ)..0, (1 / 2 - t)) = 1 := by
          have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 0,
              HasDerivAt (fun s : ℝ ↦ s / 2 - s ^ 2 / 2) (1 / 2 - t) t := fun t _ ↦
            (((hasDerivAt_id t).div_const 2).sub
              ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by norm_num)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
          norm_num
        rw [hint, intervalIntegral.integral_const, smul_eq_mul]; norm_num
      · change (∫ x in R_ω, planarDualAvgBasis 0 x *
            continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x)) =
          (if (0 : Fin 2) = 1 then 1 else 0) *
            continuumVolume dualContinuumIntervals R_ω dualCellConcentration 1
        rw [hvol1, hint_right (planarDualAvgBasis 0)]
        simp only [Fin.reduceEq, ite_false, zero_mul]
        have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ planarDualAvgBasis 0 x) =
            fun x ↦ (fun t : ℝ ↦ 1 / 2 - t) (x 0) * (fun _ : ℝ ↦ (1 : ℝ)) (x 1) := by
          ext x; simp [planarDualAvgBasis]
        rw [hfun, setIntegral_planarRect_sep (f₀ := fun t : ℝ ↦ 1 / 2 - t)
          (f₁ := fun _ : ℝ ↦ (1 : ℝ)) (by norm_num) (by norm_num)]
        have hint : (∫ t in (0 : ℝ)..1, (1 / 2 - t)) = 0 := by
          have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun s : ℝ ↦ s / 2 - s ^ 2 / 2) (1 / 2 - t) t := fun t _ ↦
            (((hasDerivAt_id t).div_const 2).sub
              ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by norm_num)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
          norm_num
        rw [hint, zero_mul]
  · -- IsGalerkinGradCellSolutionOn for planarDualGradBasis 0 0 with βGrad = -2
    have hcon_left : (∫ x in R_ω, planarDualGradBasis 0 0 x *
        continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x)) = 0 := by
      rw [hint_left (planarDualGradBasis 0 0)]
      have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ planarDualGradBasis 0 0 x) =
          fun x ↦ (fun t : ℝ ↦ t ^ 2 - 1 / 3) (x 0) * (fun _ : ℝ ↦ (1 : ℝ)) (x 1) := by
        ext x; simp [planarDualGradBasis]
      rw [hfun, setIntegral_planarRect_sep (f₀ := fun t : ℝ ↦ t ^ 2 - 1 / 3)
        (f₁ := fun _ : ℝ ↦ (1 : ℝ)) (by norm_num) (by norm_num)]
      have hint : (∫ t in (-1 : ℝ)..0, (t ^ 2 - 1 / 3)) = 0 := by
        have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 0,
            HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - s / 3) (t ^ 2 - 1 / 3) t := fun t _ ↦
          (((hasDerivAt_pow 3 t).div_const 3).sub
            ((hasDerivAt_id t).div_const 3)).congr_deriv (by norm_num)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (((continuous_pow 2).sub continuous_const).intervalIntegrable _ _)]
        norm_num
      rw [hint, zero_mul]
    have hcon_right : (∫ x in R_ω, planarDualGradBasis 0 0 x *
        continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x)) = 0 := by
      rw [hint_right (planarDualGradBasis 0 0)]
      have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ planarDualGradBasis 0 0 x) =
          fun x ↦ (fun t : ℝ ↦ t ^ 2 - 1 / 3) (x 0) * (fun _ : ℝ ↦ (1 : ℝ)) (x 1) := by
        ext x; simp [planarDualGradBasis]
      rw [hfun, setIntegral_planarRect_sep (f₀ := fun t : ℝ ↦ t ^ 2 - 1 / 3)
        (f₁ := fun _ : ℝ ↦ (1 : ℝ)) (by norm_num) (by norm_num)]
      have hint : (∫ t in (0 : ℝ)..1, (t ^ 2 - 1 / 3)) = 0 := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - s / 3) (t ^ 2 - 1 / 3) t := fun t _ ↦
          (((hasDerivAt_pow 3 t).div_const 3).sub
            ((hasDerivAt_id t).div_const 3)).congr_deriv (by norm_num)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (((continuous_pow 2).sub continuous_const).intervalIntegrable _ _)]
        norm_num
      rw [hint, zero_mul]
    have hmom : ∀ j, (∫ x in R_ω, (x 0 - x_tilde j) *
        continuumIndicator dualContinuumIntervals j (dualCellConcentration x)) = 0 := by
      intro j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [hxtilde0, hint_left (fun x ↦ x 0 - (-1 / 2 : ℝ))]
        have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - (-1 / 2 : ℝ)) =
            fun x ↦ (fun t : ℝ ↦ t + 1 / 2) (x 0) * (fun _ : ℝ ↦ (1 : ℝ)) (x 1) := by
          ext x; ring
        rw [hfun, setIntegral_planarRect_sep (f₀ := fun t : ℝ ↦ t + 1 / 2)
          (f₁ := fun _ : ℝ ↦ (1 : ℝ)) (by norm_num) (by norm_num)]
        have hint : (∫ t in (-1 : ℝ)..0, (t + 1 / 2)) = 0 := by
          have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 0,
              HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 + s / 2) (t + 1 / 2) t := fun t _ ↦
            (((hasDerivAt_pow 2 t).div_const 2).add
              ((hasDerivAt_id t).div_const 2)).congr_deriv (by norm_num)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_id.add continuous_const).intervalIntegrable _ _)]
          norm_num
        rw [hint, zero_mul]
      · rw [hxtilde1, hint_right (fun x ↦ x 0 - (1 / 2 : ℝ))]
        have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - (1 / 2 : ℝ)) =
            fun x ↦ (fun t : ℝ ↦ t - 1 / 2) (x 0) * (fun _ : ℝ ↦ (1 : ℝ)) (x 1) := by
          ext x; ring
        rw [hfun, setIntegral_planarRect_sep (f₀ := fun t : ℝ ↦ t - 1 / 2)
          (f₁ := fun _ : ℝ ↦ (1 : ℝ)) (by norm_num) (by norm_num)]
        have hint : (∫ t in (0 : ℝ)..1, (t - 1 / 2)) = 0 := by
          have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s / 2) (t - 1 / 2) t := fun t _ ↦
            (((hasDerivAt_pow 2 t).div_const 2).sub
              ((hasDerivAt_id t).div_const 2)).congr_deriv (by norm_num)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
          norm_num
        rw [hint, zero_mul]
    refine ⟨fun q hq ↦ ?_, fun j l ↦ ?_, hmom⟩
    · rcases hq with ⟨φ, rfl⟩
      simp only [Fin.sum_univ_one, Fin.sum_univ_two]
      have hinner : (∫ x in R_ω, (1 : ℝ) * ⟪gradient (planarDualGradBasis 0 0) x,
            gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) =
          -2 * ∫ x in R_ω, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
        have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) *
            ⟪gradient (planarDualGradBasis 0 0) x,
              gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) =
            fun x ↦
              2 * (x 0 * TauCeti.PDE.coordPartial (φ : EuclideanSpace ℝ (Fin 2) → ℝ) 0 x) := by
          ext x
          rw [one_mul, gradient_planarDualGradBasis_zero, real_inner_smul_left, real_inner_comm,
            TauCeti.PDE.coordPartial_eq_inner_gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) 0 x]
          simp [mul_assoc]
        rw [hfun, MeasureTheory.integral_const_mul, hibp_x_deriv0 φ]
        ring
      have hpart : ∀ x : EuclideanSpace ℝ (Fin 2),
          continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x) +
            continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x) = 1 := by
        intro x
        rw [hind0 x, hind1 x]
        by_cases hx : x 0 < 0
        · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (not_le.mpr hx), add_zero]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (le_of_not_gt hx), zero_add]
      have hsum_ind :
          ((-2 : ℝ) / continuumVolume dualContinuumIntervals R_ω dualCellConcentration 0) *
              (∫ x in R_ω, continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x) *
                (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) +
            ((-2 : ℝ) / continuumVolume dualContinuumIntervals R_ω dualCellConcentration 1) *
              (∫ x in R_ω, continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x) *
                (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
            -2 * ∫ x in R_ω, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
        rw [hvol0, hvol1, div_one]
        have hphi_int : Integrable (φ : EuclideanSpace ℝ (Fin 2) → ℝ) volume :=
          φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
        have hi0 : IntegrableOn (fun x ↦
            continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x) *
              (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) R_ω := by
          have : (fun x ↦ continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x) *
              (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
              Set.indicator {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0}
                (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
            ext x; rw [hind0 x]
            by_cases hx : x ∈ {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0}
            · simp [Set.indicator_of_mem hx]
            · simp [Set.indicator_of_notMem hx]
          rw [this]
          exact hphi_int.integrableOn.indicator hmeas_lt
        have hi1 : IntegrableOn (fun x ↦
            continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x) *
              (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) R_ω := by
          have : (fun x ↦ continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x) *
              (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
              Set.indicator {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0}
                (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
            ext x; rw [hind1 x]
            by_cases hx : x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0}
            · simp [Set.indicator_of_mem hx]
            · simp [Set.indicator_of_notMem hx]
          rw [this]
          exact hphi_int.integrableOn.indicator hmeas_ge
        rw [← mul_add, ← MeasureTheory.integral_add hi0 hi1]
        have hsum_pt : (fun x ↦
            continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x) *
              (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x +
            continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x) *
              (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
            (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
          ext x; rw [← add_mul, hpart x, one_mul]
        rw [hsum_pt]
      rw [hinner, hsum_ind, sub_self]
    · fin_cases l
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · change (∫ x in R_ω, planarDualGradBasis 0 0 x *
            continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x)) =
          (if (0 : Fin 2) = 0 then 1 else 0) *
            ∫ x in R_ω, (x 0 - x_tilde 0) *
              continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x)
        rw [hcon_left, hmom 0, mul_zero]
      · change (∫ x in R_ω, planarDualGradBasis 0 0 x *
            continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x)) =
          (if (0 : Fin 2) = 1 then 1 else 0) *
            ∫ x in R_ω, (x 0 - x_tilde 1) *
              continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x)
        rw [hcon_right, hmom 1, mul_zero]
  · -- IsGalerkinMacroPressureSolOn for P₀(x) = x₀², P₁ = 0, C = 0
    have hproj0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hP0_cd : ContDiff ℝ ∞ (P 0) := by
      simpa [P] using hproj0.pow 2
    have hP1_cd : ContDiff ℝ ∞ (P 1) := by
      simpa [P] using contDiff_const (c := (0 : ℝ))
    have hp0_partial : ∀ x : EuclideanSpace ℝ (Fin 2),
        TauCeti.PDE.coordPartial (P 0) 0 x = 2 * x 0 := fun x ↦ by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x 0) (x 0) := by
        simpa using hasDerivAt_pow 2 (x 0)
      have hf : HasFDerivAt (P 0) ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
        have hcomp := hp.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
        simpa [P, Function.comp_def] using hcomp
      rw [TauCeti.PDE.coordPartial_def, hf.fderiv]
      simp
    have hp0_partial1 : ∀ x : EuclideanSpace ℝ (Fin 2),
        TauCeti.PDE.coordPartial (P 0) 1 x = 0 := fun x ↦ by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x 0) (x 0) := by
        simpa using hasDerivAt_pow 2 (x 0)
      have hf : HasFDerivAt (P 0) ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
        have hcomp := hp.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
        simpa [P, Function.comp_def] using hcomp
      rw [TauCeti.PDE.coordPartial_def, hf.fderiv]
      simp
    have hp1_partial : ∀ m x, TauCeti.PDE.coordPartial (P 1) m x = 0 := fun m x ↦ by
      have : P 1 = fun _ ↦ (0 : ℝ) := by ext y; simp [P]
      rw [this, TauCeti.PDE.coordPartial_const]
    refine ⟨fun j ↦ ?_, fun i j m n ↦ ?_, fun i j m ↦ ?_, fun i x _ ↦ ?_⟩
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · exact (hP0_cd.of_le (by simp)).contDiffOn
      · exact (hP1_cd.of_le (by simp)).contDiffOn
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one]
        · have hfun : (fun x ↦ α i 0 0 n x * TauCeti.PDE.coordPartial (P 0) 0 x) =
              fun x ↦ (α i 0 0 n x * 2) * x 0 := by
            ext x; rw [hp0_partial x]; ring
          rw [hfun]; dsimp only [α]
          exact ((contDiff_const.mul hproj0).of_le (by simp)).contDiffOn
        · have hfun : (fun x ↦ α i 0 1 n x * TauCeti.PDE.coordPartial (P 0) 1 x) =
              fun _ ↦ 0 := by
            ext x; rw [hp0_partial1 x, mul_zero]
          rw [hfun]; exact contDiffOn_const
      · have hfun : (fun x ↦ α i 1 m n x * TauCeti.PDE.coordPartial (P 1) m x) =
            fun _ ↦ 0 := by
          ext x; rw [hp1_partial m x, mul_zero]
        rw [hfun]; exact contDiffOn_const
    · simp only [zero_mul]; exact contDiffOn_const
    · have hp00_deriv : ∀ i', TauCeti.PDE.coordPartial
          (fun y ↦ α i' 0 0 0 y * TauCeti.PDE.coordPartial (P 0) 0 y) 0 x = 8 / 3 := fun i' ↦ by
        have hfun : (fun y ↦ α i' 0 0 0 y * TauCeti.PDE.coordPartial (P 0) 0 y) =
            fun y ↦ (8 / 3 : ℝ) * y 0 := by
          ext y
          dsimp only [α]
          rw [halpha_ij00 i' 0, hp0_partial y]
          ring
        rw [hfun, TauCeti.PDE.coordPartial_def]
        have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (8 / 3 : ℝ) * y 0)
            ((8 / 3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_smul (8 / 3 : ℝ)
        rw [hf.fderiv]
        simp
      have hp0_other : ∀ i' m n, (m ≠ 0 ∨ n ≠ 0) →
          TauCeti.PDE.coordPartial
            (fun y ↦ α i' 0 m n y * TauCeti.PDE.coordPartial (P 0) m y) n x = 0 := by
        intro i' m n hmn
        have hfun : (fun y ↦ α i' 0 m n y * TauCeti.PDE.coordPartial (P 0) m y) =
            fun _ ↦ 0 := by
          ext y
          dsimp only [α]
          rw [halpha_ij_other i' 0 m n hmn]
          fin_cases m <;> fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one]
          · exact absurd hmn (by simp)
          · simp
          · rw [hp0_partial1 y, mul_zero]
          · rw [hp0_partial1 y, mul_zero]
        rw [hfun, TauCeti.PDE.coordPartial_const]
      have hp1_zero : ∀ i' m n, TauCeti.PDE.coordPartial
          (fun y ↦ α i' 1 m n y * TauCeti.PDE.coordPartial (P 1) m y) n x = 0 := by
        intro i' m n
        have hfun : (fun y ↦ α i' 1 m n y * TauCeti.PDE.coordPartial (P 1) m y) =
            fun _ ↦ 0 := by
          ext y; rw [hp1_partial m y, mul_zero]
        rw [hfun, TauCeti.PDE.coordPartial_const]
      rw [galerkinMacroPressureOp_def]
      simp only [C, mul_zero, TauCeti.PDE.coordPartial_const, Finset.sum_const_zero, sub_zero,
        add_zero]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
      · simp only [Fin.sum_univ_two, Fin.isValue]
        rw [hp00_deriv 0, hp0_other 0 0 1 (by simp), hp0_other 0 1 0 (by simp),
          hp0_other 0 1 1 (by simp), hp1_zero 0 0 0, hp1_zero 0 0 1, hp1_zero 0 1 0,
          hp1_zero 0 1 1]
        dsimp only [β, P, fP]
        rw [hbeta_val 0 0]
        simp; ring
      · simp only [Fin.sum_univ_two, Fin.isValue]
        rw [hp00_deriv 1, hp0_other 1 0 1 (by simp), hp0_other 1 1 0 (by simp),
          hp0_other 1 1 1 (by simp), hp1_zero 1 0 0, hp1_zero 1 0 1, hp1_zero 1 1 0,
          hp1_zero 1 1 1]
        dsimp only [β, P, fP]
        rw [hbeta_val 1 0]
        simp; ring

/-- Piecewise-linear Lipschitz buoyancy cell potential $\phi_1^{pc}(x) = \max(0, x_0)$ on
$\mathbb{R}^2$, exhibiting a genuine gradient kink across the dual-continuum interface $x_0 = 0$
where $\nabla \phi_1^{pc}$ jumps from $0$ to $e_1$. -/
def planarDualKinkConcPot (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max 0 (x 0)

/-- Pointwise evaluation formula for `planarDualKinkConcPot`. -/
@[simp, grind =]
theorem planarDualKinkConcPot_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarDualKinkConcPot x = max 0 (x 0) := rfl

/-- High-contrast discontinuous mobility $\lambda(s, x) = 1000$ for $s < 1/2$ and $1$ for
$s \ge 1/2$, jumping by a factor of $1000$ across the interface $x_0 = 0$ of
`dualCellConcentration`. -/
def planarDualHighContrastMob (s : ℝ) (_x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if s < 1 / 2 then 1000 else 1

/-- Pointwise evaluation formula for `planarDualHighContrastMob`. -/
@[simp, grind =]
theorem planarDualHighContrastMob_apply (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDualHighContrastMob s x = if s < 1 / 2 then 1000 else 1 := rfl

private lemma lipschitzWith_planarDualKinkConcPot :
    LipschitzWith 1 planarDualKinkConcPot := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, planarDualKinkConcPot_apply]
  have hmax : |max (0 : ℝ) (x 0) - max 0 (y 0)| ≤ |x 0 - y 0| := by
    cases le_total (0 : ℝ) (x 0) <;> cases le_total (0 : ℝ) (y 0) <;>
      simp only [max_eq_left, max_eq_right, *] <;>
      rw [abs_le] <;> constructor <;>
      cases le_total (x 0) (y 0) <;>
      simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, *] <;> linarith
  exact hmax.trans ((Real.norm_eq_abs _).symm.le.trans
    (by simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) (0 : Fin 2)))

/-- **Two-continuum high-contrast coupled concentration cell witness.** On
$R_\omega = [-1, 1] \times [0, 1]$ with `dualCellConcentration` (splitting $R_\omega$ into two
positive-area continua $|\Omega_0| = |\Omega_1| = 1$), $1000:1$ discontinuous mobility
`planarDualHighContrastMob`, nonzero shear velocity $v = e_2$, discontinuous piecewise-constant
concentration basis $\phi_1^c(x) = \psi_1(c(x))$ (`paper6.tex`, lines 336–342), and kinked
Lipschitz potential $\phi_1^{pc}(x) = \max(0, x_0)$:
1. both continua have positive volume $1$;
2. $\phi_1^{pc}$ is **not** classically differentiable at the interior interface point $(0, 1/2)$;
3. $(\phi_1^{pc}, \phi_1^c)$ solves the weak $H^1_{\mathrm{loc}}$ cell problem
   `IsGalerkinConcCoupledCellSolutionOn` against the full test space
   $\mathcal{D}(\Omega_R, \mathbb{R})$. -/
theorem planarDualCell_concCoupled_highContrast_witness :
    let R_ω := planarRect (-1) 1 0 1
    let Ω_R : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨{x | x 0 ∈ Set.Ioo (-1) 1 ∧ x 1 ∈ Set.Ioo 0 1},
        (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
          (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)⟩
    let Xi_test : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
      {ξ | ∃ φ : 𝓓(Ω_R, ℝ), ξ = (φ : EuclideanSpace ℝ (Fin 2) → ℝ)}
    let φC : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x)
    let x_int : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / 2]
    continuumVolume dualContinuumIntervals R_ω dualCellConcentration 0 = 1 ∧
      continuumVolume dualContinuumIntervals R_ω dualCellConcentration 1 = 1 ∧
      x_int ∈ interior R_ω ∧
      ¬ DifferentiableAt ℝ planarDualKinkConcPot x_int ∧
      IsGalerkinConcCoupledCellSolutionOn dualContinuumIntervals (fun _ : Fin 1 ↦ R_ω) R_ω
        dualCellConcentration planarDualHighContrastMob
        (fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        Xi_test planarDualKinkConcPot φC (fun _ _ ↦ 0) 1 := by
  intro R_ω Ω_R Xi_test φC x_int
  have hind0 : ∀ x, continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x) =
      Set.indicator {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0} (fun _ ↦ 1) x := by
    intro x
    by_cases hx : x 0 < 0
    · rw [Set.indicator_of_mem hx, continuumIndicator_mem]
      simp [dualCellConcentration_apply, hx]; norm_num
    · rw [Set.indicator_of_notMem hx, continuumIndicator_notMem]
      simp [dualCellConcentration_apply, hx]; norm_num
  have hind1 : ∀ x, continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x) =
      Set.indicator {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} (fun _ ↦ 1) x := by
    intro x
    by_cases hx : x 0 < 0
    · rw [Set.indicator_of_notMem (not_le.mpr hx), continuumIndicator_notMem]
      simp [dualCellConcentration_apply, hx]; norm_num
    · rw [Set.indicator_of_mem (le_of_not_gt hx), continuumIndicator_mem]
      simp [dualCellConcentration_apply, hx]; norm_num
  have hmeas_lt : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0} :=
    measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
      measurable_const
  have hmeas_ge : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} :=
    measurableSet_le measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hset0 : R_ω ∩ {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0} =
      {x | x 0 ∈ Set.Ico (-1) 0 ∧ x 1 ∈ Set.Icc 0 1} := by
    ext x
    simp only [Set.mem_inter_iff, R_ω, mem_planarRect_iff, Set.mem_ofPred_eq, Set.mem_Icc,
      Set.mem_Ico]
    exact ⟨fun ⟨⟨⟨ha, _⟩, h1⟩, hlt⟩ ↦ ⟨⟨ha, hlt⟩, h1⟩,
      fun ⟨⟨ha, hb⟩, h1⟩ ↦ ⟨⟨⟨ha, le_of_lt (hb.trans_le (by norm_num))⟩, h1⟩, hb⟩⟩
  have hset1 : R_ω ∩ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} = planarRect 0 1 0 1 := by
    ext x
    simp only [Set.mem_inter_iff, R_ω, mem_planarRect_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨⟨⟨_, hb⟩, h1⟩, hge⟩ ↦ ⟨⟨hge, hb⟩, h1⟩,
      fun ⟨⟨ha, hb⟩, h1⟩ ↦ ⟨⟨⟨le_trans (by norm_num) ha, hb⟩, h1⟩, ha⟩⟩
  have hvol0 : continuumVolume dualContinuumIntervals R_ω dualCellConcentration 0 = 1 := by
    rw [continuumVolume_def]
    have hf : (fun x ↦ continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x)) =
        Set.indicator {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0} (fun _ ↦ 1) := funext hind0
    rw [hf, MeasureTheory.setIntegral_indicator hmeas_lt, hset0, setIntegral_left_half_rect,
      setIntegral_const_planarRect (by norm_num) (by norm_num)]
    norm_num
  have hvol1 : continuumVolume dualContinuumIntervals R_ω dualCellConcentration 1 = 1 := by
    rw [continuumVolume_def]
    have hf : (fun x ↦ continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x)) =
        Set.indicator {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} (fun _ ↦ 1) := funext hind1
    rw [hf, MeasureTheory.setIntegral_indicator hmeas_ge, hset1,
      setIntegral_const_planarRect (by norm_num) (by norm_num)]
    norm_num
  have hx_int_mem : x_int ∈ interior R_ω := by
    refine mem_interior.mpr ⟨(Ω_R : Set (EuclideanSpace ℝ (Fin 2))),
      fun x hx ↦ ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩, Ω_R.isOpen, ?_⟩
    change x_int 0 ∈ Set.Ioo (-1) 1 ∧ x_int 1 ∈ Set.Ioo 0 1
    simp [x_int]; norm_num
  have hnot_diff : ¬ DifferentiableAt ℝ planarDualKinkConcPot x_int := by
    intro hd
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ x_int + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hγ : HasDerivAt γ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add x_int
    have hcomp : DifferentiableAt ℝ (planarDualKinkConcPot ∘ γ) 0 := by
      refine DifferentiableAt.comp 0 ?_ hγ.differentiableAt
      simpa [γ] using hd
    have heq : planarDualKinkConcPot ∘ γ = fun s : ℝ ↦ max 0 s := by
      ext s; simp [Function.comp_apply, planarDualKinkConcPot_apply, γ, x_int]
    rw [heq] at hcomp
    obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hcomp.hasDerivAt
    have hl0 : Filter.Tendsto (slope (fun s : ℝ ↦ max 0 s) 0) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
      simp [slope_def_field, max_eq_left hs.le]
    have hr1 : Filter.Tendsto (slope (fun s : ℝ ↦ max 0 s) 0) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [slope_def_field, max_eq_right hs.le, hs.ne']
    have hd0 : deriv (fun s : ℝ ↦ max 0 s) 0 = 0 := tendsto_nhds_unique hl hl0
    have hd1 : deriv (fun s : ℝ ↦ max 0 s) 0 = 1 := tendsto_nhds_unique hr hr1
    linarith
  have hmeas0 : volume {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = 0 := by
    let p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
    have hker : LinearMap.ker p ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ LinearMap.ker p := by
        rw [htop]; trivial
      simp [p] at hmem
    have heq : {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = (LinearMap.ker p : Set _) := by
      ext x; simp [p]
    rw [heq]
    exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker p) hker
  have hae_ne : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x 0 ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simpa [not_not] using hmeas0
  have hdiff_ne : ∀ x : EuclideanSpace ℝ (Fin 2), x 0 ≠ 0 →
      DifferentiableAt ℝ planarDualKinkConcPot x ∧
        gradient planarDualKinkConcPot x = φC x • gravityUnitVec 2 := by
    intro x hx0
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have hev : planarDualKinkConcPot =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          continuous_const).mem_nhds hlt] with y hy
        exact max_eq_left (le_of_lt hy)
      have hg : HasGradientAt planarDualKinkConcPot 0 x :=
        (hasGradientAt_const (0 : ℝ) (x := x)).congr_of_eventuallyEq hev
      have hφ0 : φC x = 0 := by
        dsimp only [φC]
        rw [hind1 x, Set.indicator_of_notMem (not_le.mpr hlt)]
      exact ⟨hg.differentiableAt, by rw [hg.gradient, hφ0, zero_smul]⟩
    · have hev : planarDualKinkConcPot =ᶠ[𝓝 x] fun y ↦ y 0 := by
        filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds hgt] with y hy
        exact max_eq_right (le_of_lt hy)
      have hg : HasGradientAt planarDualKinkConcPot (EuclideanSpace.single 0 1) x :=
        (hasGradientAt_proj_fin2 0 x).congr_of_eventuallyEq hev
      have hφ1 : φC x = 1 := by
        dsimp only [φC]
        rw [hind1 x, Set.indicator_of_mem (le_of_lt hgt)]
      exact ⟨hg.differentiableAt, by rw [hg.gradient, hφ1, one_smul, gravityUnitVec_def]⟩
  refine ⟨hvol0, hvol1, hx_int_mem, hnot_diff, ?_⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine (lipschitzWith_planarDualKinkConcPot.locallyLipschitz.locallyLipschitzOn).hasWeakFDerivOn
      ?_
    filter_upwards [hae_ne] with x hx _
    exact (hdiff_ne x hx).1.hasFDerivAt
  · filter_upwards [hae_ne] with x hx _
    exact (hdiff_ne x hx).1
  · refine (locallyIntegrableOn_const (0 : EuclideanSpace ℝ (Fin 2))).congr ?_
    filter_upwards [MeasureTheory.ae_restrict_of_ae hae_ne] with x hx
    rw [(hdiff_ne x hx).2, sub_self, smul_zero]
  · intro q
    refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae_ne] with x hx _
    rw [(hdiff_ne x hx).2, sub_self, smul_zero, inner_zero_left]
  · rintro ξ ⟨q, rfl⟩
    simp only [zero_div, zero_mul, Finset.sum_const_zero, sub_zero]
    have hcongr : (fun x ↦ φC x *
        ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
          gradient (q : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) =
        fun x ↦ TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 1 x *
          continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x) := by
      ext x
      have hin : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
          gradient (q : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
          gradient (q : EuclideanSpace ℝ (Fin 2) → ℝ) x 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.single_apply, Fin.isValue,
          zero_ne_one, ↓reduceIte]
        ring
      rw [hin, TauCeti.PDE.gradient_apply_eq_coordPartial, mul_comm]
    rw [hcongr]
    have hint_right : (∫ x in R_ω,
        TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 1 x *
          continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x)) =
        ∫ x in planarRect 0 1 0 1,
          TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 1 x := by
      have hf : (fun x ↦ TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 1 x *
          continuumIndicator dualContinuumIntervals 1 (dualCellConcentration x)) =
          Set.indicator {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0}
            (fun x ↦ TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 1 x) := by
        ext x; rw [hind1 x]
        by_cases hx : x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
      rw [hf, MeasureTheory.setIntegral_indicator hmeas_ge, hset1]
    rw [hint_right]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin 2) → ℝ) 1 x
    let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    have hpres : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ e (WithLp.ofLp x))
        volume volume :=
      (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
    have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 2) ↦ e (WithLp.ofLp x)) :=
      e.measurableEmbedding.comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding
    have hpre : planarRect 0 1 0 1 =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ e (WithLp.ofLp x)) ⁻¹'
          (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, e,
        MeasurableEquiv.finTwoArrow_apply, planarRect_def, Set.mem_ofPred_eq]
    have hfun : g = fun x ↦ (fun z : ℝ × ℝ ↦ g !₂[z.1, z.2]) (e (WithLp.ofLp x)) := by
      ext x
      have hx : !₂[x 0, x 1] = x := by ext i; fin_cases i <;> rfl
      simp [e, MeasurableEquiv.finTwoArrow_apply, hx]
    have hg_cont : Continuous fun z : ℝ × ℝ ↦ g !₂[z.1, z.2] := by
      have hL : Continuous fun z : ℝ × ℝ ↦ (!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2)) := by
        let L : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
          { toFun := fun z ↦ !₂[z.1, z.2]
            map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
            map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp }
        exact L.toContinuousLinearMap.continuous
      have hcp : Continuous g := by
        have hg_eq : g = fun x ↦ (fderiv ℝ (q : EuclideanSpace ℝ (Fin 2) → ℝ) x)
            (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
          ext x; exact TauCeti.PDE.coordPartial_def _ _ _
        rw [hg_eq]
        exact (q.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      exact hcp.comp hL
    have hg_int : Integrable (fun z : ℝ × ℝ ↦ g !₂[z.1, z.2])
        ((volume.restrict (Set.Icc 0 1)).prod (volume.restrict (Set.Icc 0 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [show (∫ x in planarRect 0 1 0 1, g x) =
        ∫ z in Set.Icc 0 1 ×ˢ Set.Icc 0 1, g !₂[z.1, z.2] by
      conv_lhs => rw [hpre, hfun]
      exact hpres.setIntegral_preimage_emb hemb _ _,
      Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod _ hg_int]
    have hinner : ∀ t : ℝ, (∫ s in Set.Icc (0 : ℝ) 1, g !₂[t, s]) = 0 := fun t ↦ by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ ↦ (q : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, r])
            (g !₂[t, s]) s := fun s _ ↦ by
        let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ 1)
        have haff : (fun r : ℝ ↦ (!₂[t, r] : EuclideanSpace ℝ (Fin 2))) =
            fun r ↦ L r + !₂[t, 0] := by
          ext r i; fin_cases i <;> simp [L, EuclideanSpace.basisFun_apply]
        have hpath : HasDerivAt (fun r : ℝ ↦ (!₂[t, r] : EuclideanSpace ℝ (Fin 2)))
            (EuclideanSpace.basisFun (Fin 2) ℝ 1) s := by
          rw [haff]
          simpa [L] using (L.hasFDerivAt (x := s)).hasDerivAt.add_const
            (!₂[t, 0] : EuclideanSpace ℝ (Fin 2))
        have hq := (q.contDiff.differentiable (by simp) (!₂[t, s])).hasFDerivAt.comp_hasDerivAt
          s hpath
        exact hq.congr_deriv (TauCeti.PDE.coordPartial_def _ _ _).symm
      have hint_s : IntervalIntegrable (fun s ↦ g !₂[t, s]) volume 0 1 :=
        (hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_s]
      have h0 : (q : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0] = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have h := q.tsupport_subset hm
          exact lt_irrefl (0 : ℝ) (by simpa using h.2.1)
      have h1 : (q : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 1] = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have h := q.tsupport_subset hm
          exact lt_irrefl (1 : ℝ) (by simpa using h.2.2)
      rw [h1, h0, sub_self]
    simp_rw [hinner, MeasureTheory.integral_zero]
  · intro j l
    fin_cases l
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      zero_mul, one_mul]
    · have h0 : (fun x ↦ φC x *
          continuumIndicator dualContinuumIntervals 0 (dualCellConcentration x)) = fun _ ↦ 0 := by
        ext x
        simpa [φC, mul_comm] using continuumIndicator_mul_eq_zero_of_ne
          pairwise_disjoint_dualContinuumIntervals (by decide : (1 : Fin 2) ≠ 0)
          (dualCellConcentration x)
      rw [h0, MeasureTheory.integral_zero]
    · simp_rw [φC, continuumIndicator_mul_self, ← continuumVolume_def]

end MacroscopicWitness

end Papers.arxiv_2511_11874


