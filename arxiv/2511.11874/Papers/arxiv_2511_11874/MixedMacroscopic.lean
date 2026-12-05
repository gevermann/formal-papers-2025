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

public import Papers.arxiv_2511_11874.MixedFramework
public import Papers.arxiv_2511_11874.GalerkinWitness

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# High-Contrast Mixed Cell Witnesses, Macroscopic Mixed PDEs, and Source-Gradient Errata

This module completes the mixed multicontinuum flow formalization of `arXiv:2511.11874`
(`arXiv:2511.11874v1`) under standard Lean axioms:

1. **High-contrast kinked dual-continuum mixed cell witnesses**: explicit $1000:1$ discontinuous
   mobility witnesses `planarHighContrast_pressAvg_witness` (for `IsMixedPressAvgCellSolutionOn`)
   and `planarHighContrast_mixedConc_witness` (for `IsMixedConcCellSolutionOn`), where both
   continua have positive 2D volume and the pressure cell potentials exhibit genuine gradient
   kinks (non-differentiability) at interior interface points while satisfying the weak
   $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ cell systems.
2. **Macroscopic mixed pressure and velocity PDEs and weak-to-strong derivation**:
   `mixedMacroPressureOp`, `IsMixedMacroPressureSolOn`, `mixedMacroVelocityOp`,
   `IsMixedMacroVelocitySolOn`, and `mixed_weak_to_strong_macro_eq`.
3. **Formal comparison with the omitted-source-gradient equation of `paper6.tex`**:
   `IsMixedMacroPressureOmittedGradSolOn`,
   `isMixedMacroPressureSolOn_iff_omittedGrad_of_coordPartial_eq_zero`,
   `isMixedMacroPressureSolOn_and_omittedGrad_iff`, and the concrete 2D dual-continuum witness
   `mixedMacroPressure_sourceGrad_discrepancy_witness`.

## Main declarations (in `Papers.arxiv_2511_11874`)
* `planarHighContrastPressAvgPot`, `planarHighContrastPressAvgBasis`,
  `planarHighContrastPressAvgVel`, `planarHighContrast_pressAvg_witness`,
  `planarHighContrast_mixedConc_witness`.
* `mixedMacroPressureOp`, `IsMixedMacroPressureSolOn`, `IsMixedMacroPressureOmittedGradSolOn`,
  `isMixedMacroPressureSolOn_iff_omittedGrad_of_coordPartial_eq_zero`,
  `isMixedMacroPressureSolOn_and_omittedGrad_iff`.
* `mixedMacroVelocityOp`, `IsMixedMacroVelocitySolOn`, `mixed_weak_to_strong_macro_eq`,
  `mixedMacroPressure_sourceGrad_discrepancy_witness`.

## Source correspondence
* `paper6.tex`, lines 519–607:
  mixed cell problems, weak macroscopic mixed system, and strong macroscopic mixed PDEs.

## Formalization Notes
* `paper6.tex` (`arXiv:2511.11874v1`), Section 2.2.2, lines 570,
  576–586, and 603–605: lines 565–570 define the weak mixed pressure right-hand side as
  $(B, S_p) = \sum_i \int_\Omega f_i^p Q_i + \sum_{i,n} \int_\Omega f_{in}^p \partial_{x_n} Q_i$
  with $f_{in}^p = |R_\omega|^{-1} \int_{R_\omega} f \phi_i^{p,n}$. Integrating
  $\int_\Omega f_{in}^p \partial_{x_n} Q_i$ by parts against
  $Q_i \in \mathcal{D}(\Omega, \mathbb{R})$ yields $-\sum_n \partial_{x_n} f_{in}^p$ on the strong
  right-hand side (`fP i x - ∑ n, cPart (fPG i n) n x` in `IsMixedMacroPressureSolOn` and
  `mixed_weak_to_strong_macro_eq`), whereas lines 576–586 and 603–605 display only $f_j^p$ (and
  write free index $j$ instead of $i$ on $f_j^p$ and $f_j^v$, where $j$ is already bound by
  $\sum_j$ on the left-hand side). Both forms coincide whenever $\sum_n \partial_{x_n} f_{in}^p = 0$
  (in particular for $f = 0$ in all Section 3 benchmarks; see
  `isMixedMacroPressureSolOn_iff_omittedGrad_of_coordPartial_eq_zero`), while
  `mixedMacroPressure_sourceGrad_discrepancy_witness` proves they diverge on $(-1, 1)^2$ for
  nonzero linear forcing $f(x) = x_0$. See `README.md#formalization-notes` (Section 3).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11874

open Function InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "pDiv" => TauCeti.PDE.pointwiseDiv
local notation "cPart" => TauCeti.PDE.coordPartial
local notation "cInd" => continuumIndicator
local notation "cVol" => continuumVolume
local notation "gVec" => gravityUnitVec

/-! ### High-contrast kinked 2D dual-continuum mixed cell witnesses -/

section HighContrastMixedCellWitnesses

/-- Piecewise-cubic Lipschitz pressure potential across the $x_0 = 0$ interface:
$\psi_{c_0, m}(x) = c_0 + (m / 1000) h(x)$ for $x_0 < 0$ (where $\lambda = 1000$) and
$c_0 + m h(x)$ for $x_0 \ge 0$ (where $\lambda = 1$), continuous at $x_0 = 0$ because
$h(0, x_1) = 0$. -/
def planarHighContrastPressAvgPot (c₀ m : ℝ) (x : Euc(2)) : ℝ :=
  if x 0 < 0 then c₀ + (m / 1000) * planarCubicHarmonic x else c₀ + m * planarCubicHarmonic x

/-- Pointwise formula for `planarHighContrastPressAvgPot`. -/
@[simp, grind =]
theorem planarHighContrastPressAvgPot_apply (c₀ m : ℝ) (x : Euc(2)) :
    planarHighContrastPressAvgPot c₀ m x =
      if x 0 < 0 then c₀ + (m / 1000) * planarCubicHarmonic x
      else c₀ + m * planarCubicHarmonic x := rfl

/-- High-contrast dual-continuum pressure-average basis on $[-1, 1]^2$ for $1000:1$ mobility
`planarDualHighContrastMob` and `planarAffineDualConc`. -/
def planarHighContrastPressAvgBasis : Fin 2 → Euc(2) → ℝ
  | ⟨0, _⟩ => planarHighContrastPressAvgPot (1 / 1001) (-4000 / 1001)
  | ⟨1, _⟩ => planarHighContrastPressAvgPot (1000 / 1001) (4000 / 1001)

/-- High-contrast dual-continuum Darcy flux basis $\phi_i^{vp} = -\lambda(c, x) \nabla \phi_i^p$,
smooth across the $x_0 = 0$ interface because the $1000:1$ gradient jump cancels the $1:1000$
mobility jump. -/
def planarHighContrastPressAvgVel : Fin 2 → Euc(2) → Euc(2)
  | ⟨0, _⟩ => fun x ↦ (-4000 / 1001 : ℝ) • (-gradient planarCubicHarmonic x)
  | ⟨1, _⟩ => fun x ↦ (4000 / 1001 : ℝ) • (-gradient planarCubicHarmonic x)

private lemma fin_two_cases_macro (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma lipschitzOnWith_planarHighContrastPressAvgPot (c₀ m : ℝ) :
    LipschitzOnWith (⟨12 * |m| + 8, by positivity⟩ : NNReal)
      (planarHighContrastPressAvgPot c₀ m) (planarRect (-1) 1 (-1) 1) := by
  let τ : ℝ → ℝ := fun t ↦ if t < 0 then (m / 1000) * t else m * t
  let g : Euc(2) → ℝ := fun x ↦ (x 0) ^ 2 - 3 * (x 1) ^ 2
  have hrep : ∀ x, planarHighContrastPressAvgPot c₀ m x = c₀ + τ (x 0) * g x := fun x ↦ by
    dsimp [planarHighContrastPressAvgPot, τ, g]
    split_ifs <;> simp <;> ring
  have hτ_lip : ∀ t s : ℝ, |τ t - τ s| ≤ |m| * |t - s| := fun t s ↦ by
    dsimp [τ]
    by_cases ht : t < 0 <;> by_cases hs : s < 0 <;> simp only [ht, hs, ↓reduceIte]
    · have hsub : m / 1000 * t - m / 1000 * s = (m / 1000) * (t - s) := by ring
      rw [hsub, abs_mul, abs_div, show |(1000 : ℝ)| = 1000 by norm_num]
      nlinarith [abs_nonneg m, abs_nonneg (t - s)]
    · have hs0 : 0 ≤ s := not_lt.mp hs
      have hts : |t - s| = s - t := by rw [abs_of_neg (by linarith)]; ring
      have htri : |m / 1000 * t - m * s| ≤ |m / 1000 * t| + |m * s| := abs_sub _ _
      rw [abs_mul, abs_div, show |(1000 : ℝ)| = 1000 by norm_num, abs_of_neg ht, abs_mul,
        abs_of_nonneg hs0] at htri
      nlinarith [abs_nonneg m]
    · have ht0 : 0 ≤ t := not_lt.mp ht
      have hts : |t - s| = t - s := abs_of_nonneg (by linarith)
      have htri : |m * t - m / 1000 * s| ≤ |m * t| + |m / 1000 * s| := abs_sub _ _
      rw [abs_mul, abs_of_nonneg ht0, abs_mul, abs_div,
        show |(1000 : ℝ)| = 1000 by norm_num, abs_of_neg hs] at htri
      nlinarith [abs_nonneg m]
    · have hsub : m * t - m * s = m * (t - s) := by ring
      rw [hsub, abs_mul]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [mem_planarRect_iff] at hx hy
  have hx0_abs : |x 0| ≤ 1 := abs_le.mpr hx.1
  have hx1_abs : |x 1| ≤ 1 := abs_le.mpr hx.2
  have hy0_abs : |y 0| ≤ 1 := abs_le.mpr hy.1
  have hy1_abs : |y 1| ≤ 1 := abs_le.mpr hy.2
  have hg_bound : |g x| ≤ 4 := by
    dsimp [g]
    have h0 : (x 0) ^ 2 ≤ 1 := by nlinarith [hx.1.1, hx.1.2]
    have h1 : (x 1) ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hτ_bound : |τ (y 0)| ≤ |m| + 1 := by
    have h0 := hτ_lip (y 0) 0
    have hτ0 : τ 0 = 0 := by simp [τ]
    rw [hτ0, sub_zero, sub_zero] at h0
    nlinarith [abs_nonneg m]
  have hd0 : |x 0 - y 0| ≤ dist x y :=
    (Real.norm_eq_abs _).symm.le.trans
      (by simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) (0 : Fin 2))
  have hd1 : |x 1 - y 1| ≤ dist x y :=
    (Real.norm_eq_abs _).symm.le.trans
      (by simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) (1 : Fin 2))
  have hg_lip : |g x - g y| ≤ 8 * dist x y := by
    have halg : g x - g y = (x 0 + y 0) * (x 0 - y 0) - 3 * (x 1 + y 1) * (x 1 - y 1) := by
      dsimp [g]; ring
    have htri : |g x - g y| ≤ |(x 0 + y 0) * (x 0 - y 0)| + |3 * (x 1 + y 1) * (x 1 - y 1)| := by
      rw [halg]; exact abs_sub _ _
    rw [abs_mul, abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num] at htri
    have hs0 : |x 0 + y 0| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    have hs1 : |x 1 + y 1| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1), dist_nonneg (x := x) (y := y)]
  change dist (planarHighContrastPressAvgPot c₀ m x) (planarHighContrastPressAvgPot c₀ m y) ≤
    (12 * |m| + 8) * dist x y
  rw [Real.dist_eq, hrep x, hrep y]
  have hsplit : c₀ + τ (x 0) * g x - (c₀ + τ (y 0) * g y) =
      (τ (x 0) - τ (y 0)) * g x + τ (y 0) * (g x - g y) := by ring
  rw [hsplit]
  have htri : |(τ (x 0) - τ (y 0)) * g x + τ (y 0) * (g x - g y)| ≤
      |τ (x 0) - τ (y 0)| * |g x| + |τ (y 0)| * |g x - g y| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
  have h1 : |τ (x 0) - τ (y 0)| ≤ |m| * dist x y :=
    (hτ_lip (x 0) (y 0)).trans (mul_le_mul_of_nonneg_left hd0 (abs_nonneg m))
  nlinarith [abs_nonneg (τ (x 0) - τ (y 0)), abs_nonneg (g x), abs_nonneg (τ (y 0)),
    abs_nonneg (g x - g y), abs_nonneg m, dist_nonneg (x := x) (y := y)]

private lemma highContrast_cubic_cell_props (c₀ m : ℝ) (hm0 : m ≠ 0) :
    let R := planarRect (-1) 1 (-1) 1
    let φP := planarHighContrastPressAvgPot c₀ m
    let φVP : Euc(2) → Euc(2) := fun x ↦ m • (-gradient planarCubicHarmonic x)
    (¬ DifferentiableAt ℝ φP (planarPt 0 (1 / 2))) ∧
    (TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ φP (fderiv ℝ φP) ∧
      LocallyIntegrableOn φVP (interior R) volume ∧
      (∀ᵐ x ∂volume, x ∈ R →
        DifferentiableAt ℝ φP x ∧
          planarDualHighContrastMob (planarAffineDualConc x) x ≠ 0 ∧
          (planarDualHighContrastMob (planarAffineDualConc x) x)⁻¹ • φVP x +
            gradient φP x = 0) ∧
      ∀ q : 𝓓(⟨interior R, isOpen_interior⟩, ℝ),
        ∫ x in interior R, ⟪φVP x, gradient (q : Euc(2) → ℝ) x⟫_ℝ = 0) ∧
    (∀ j k, (∫ x in R, φVP x k * cInd dualContinuumIntervals j (planarAffineDualConc x)) = 0) ∧
    ((∫ x in R, φP x * cInd dualContinuumIntervals 0 (planarAffineDualConc x)) =
      2 * c₀ - m / 2) ∧
    ((∫ x in R, φP x * cInd dualContinuumIntervals 1 (planarAffineDualConc x)) =
      2 * c₀ + m / 2000) ∧
    φVP (planarPt 1 0) ≠ 0 := by
  intro R φP φVP
  have hnot_diff : ¬ DifferentiableAt ℝ φP (planarPt 0 (1 / 2)) := by
    intro hd
    let x_int := planarPt 0 (1 / 2)
    let γ : ℝ → Euc(2) := fun s ↦ x_int + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hγ : HasDerivAt γ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add x_int
    have hcomp : DifferentiableAt ℝ (φP ∘ γ) 0 := by
      refine DifferentiableAt.comp 0 ?_ hγ.differentiableAt
      simpa [γ, x_int] using hd
    have hγ0 : (φP ∘ γ) 0 = c₀ := by
      simp [Function.comp_apply, φP, planarHighContrastPressAvgPot_apply, γ, x_int,
        planarCubicHarmonic_apply]
    obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hcomp.hasDerivAt
    have hl_lim : Filter.Tendsto (slope (φP ∘ γ) 0) (𝓝[<] 0) (𝓝 (-3 * m / 4000)) := by
      have hcont : Filter.Tendsto (fun s : ℝ ↦ (m / 1000) * (s ^ 2 - 3 / 4))
          (𝓝[<] 0) (𝓝 (-3 * m / 4000)) := by
        have hc : Continuous (fun s : ℝ ↦ (m / 1000) * (s ^ 2 - 3 / 4)) := by fun_prop
        have heq0 : (m / 1000) * ((0 : ℝ) ^ 2 - 3 / 4) = -3 * m / 4000 := by ring
        rw [← heq0]
        exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
      have hval : (φP ∘ γ) s = c₀ + (m / 1000) * (s ^ 3 - 3 * s * (1 / 2) ^ 2) := by
        simp [Function.comp_apply, φP, planarHighContrastPressAvgPot_apply, γ, x_int, hs]
      rw [slope_def_field, hval, hγ0]
      field_simp [hs.ne]
      ring
    have hr_lim : Filter.Tendsto (slope (φP ∘ γ) 0) (𝓝[>] 0) (𝓝 (-3 * m / 4)) := by
      have hcont : Filter.Tendsto (fun s : ℝ ↦ m * (s ^ 2 - 3 / 4))
          (𝓝[>] 0) (𝓝 (-3 * m / 4)) := by
        have hc : Continuous (fun s : ℝ ↦ m * (s ^ 2 - 3 / 4)) := by fun_prop
        have heq0 : m * ((0 : ℝ) ^ 2 - 3 / 4) = -3 * m / 4 := by ring
        rw [← heq0]
        exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hsnlt : ¬ s < 0 := not_lt.mpr hs.le
      have hval : (φP ∘ γ) s = c₀ + m * (s ^ 3 - 3 * s * (1 / 2) ^ 2) := by
        simp [Function.comp_apply, φP, planarHighContrastPressAvgPot_apply, γ, x_int, hsnlt]
      rw [slope_def_field, hval, hγ0]
      field_simp [hs.ne']
      ring
    have hd_l : deriv (φP ∘ γ) 0 = -3 * m / 4000 := tendsto_nhds_unique hl hl_lim
    have hd_r : deriv (φP ∘ γ) 0 = -3 * m / 4 := tendsto_nhds_unique hr hr_lim
    have hmeq : -3 * m / 4000 = -3 * m / 4 := hd_l.symm.trans hd_r
    exact hm0 (by linarith)
  have hloc_lip : LocallyLipschitzOn (interior R) φP := fun x hx ↦
    ⟨_, R, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hx),
      lipschitzOnWith_planarHighContrastPressAvgPot c₀ m⟩
  have hVP_cd : ContDiff ℝ 1 φVP :=
    ((contDiff_planarCubicHarmonic.gradient_right (m := 1) (by simp)).neg).const_smul m
  have hdiv_zero : ∀ x ∈ R, pDiv φVP x = 0 := fun x _ ↦ by
    change LinearMap.trace ℝ Euc(2)
      (fderiv ℝ (fun y ↦ m • (-gradient planarCubicHarmonic y)) x).toLinearMap = 0
    have hf : fderiv ℝ (fun y ↦ m • (-gradient planarCubicHarmonic y)) x =
        m • fderiv ℝ (fun y ↦ -gradient planarCubicHarmonic y) x :=
      fderiv_const_smul
        ((contDiff_planarCubicHarmonic.gradient_right (m := 1) (by simp)).neg.differentiable
          (by simp) x) m
    rw [hf, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
    have h0 := pointwiseDiv_neg_grad_planarCubicHarmonic x
    rw [TauCeti.PDE.pointwiseDiv_apply] at h0
    rw [h0, mul_zero]
  have hwk_div := weak_mixed_div_of_contDiff hVP_cd hdiv_zero
  have hnull : volume {x : Euc(2) | x 0 = 0} = 0 := by
    let p : Euc(2) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
    have hker : LinearMap.ker p ≠ ⊤ := fun htop ↦ by
      have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ LinearMap.ker p := by
        rw [htop]; trivial
      simp [p] at hmem
    have heq : {x : Euc(2) | x 0 = 0} = (LinearMap.ker p : Set _) := by ext x; simp [p]
    rw [heq]
    exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker p) hker
  have hae_ne : ∀ᵐ x : Euc(2) ∂volume, x 0 ≠ 0 := by
    rw [MeasureTheory.ae_iff]; simpa [not_not] using hnull
  have hae_const : ∀ᵐ x ∂volume, x ∈ R →
      DifferentiableAt ℝ φP x ∧
        planarDualHighContrastMob (planarAffineDualConc x) x ≠ 0 ∧
        (planarDualHighContrastMob (planarAffineDualConc x) x)⁻¹ • φVP x +
          gradient φP x = 0 := by
    filter_upwards [hae_ne] with x hx0 _
    have hh_diff : DifferentiableAt ℝ planarCubicHarmonic x :=
      contDiff_planarCubicHarmonic.differentiable (by simp) x
    have hgrad_lin : ∀ k : ℝ,
        gradient (fun y : Euc(2) ↦ c₀ + k * planarCubicHarmonic y) x =
          k • gradient planarCubicHarmonic x := fun k ↦ by
      have hfun : (fun y : Euc(2) ↦ c₀ + k * planarCubicHarmonic y) =
          (fun _ ↦ c₀) + k • planarCubicHarmonic := rfl
      have hc : gradient (fun _ : Euc(2) ↦ c₀) x = 0 := by simp [gradient]
      rw [hfun, TauCeti.gradient_add (differentiableAt_const _) (hh_diff.const_smul k), hc,
        zero_add, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have hev : φP =ᶠ[𝓝 x] fun y ↦ c₀ + (m / 1000) * planarCubicHarmonic y := by
        filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          continuous_const).mem_nhds hlt] with y hy
        change y 0 < 0 at hy
        dsimp [φP]
        simp only [hy, ↓reduceIte]
      have hdiff_x : DifferentiableAt ℝ φP x :=
        ((differentiableAt_const c₀).add (hh_diff.const_mul (m / 1000))).congr_of_eventuallyEq hev
      have hmob : planarDualHighContrastMob (planarAffineDualConc x) x = 1000 := by
        have hlt_c : (1 + x 0) / 2 < 1 / 2 := by linarith
        simp only [planarDualHighContrastMob_apply, planarAffineDualConc_apply, hlt_c, ↓reduceIte]
      refine ⟨hdiff_x, by rw [hmob]; norm_num, ?_⟩
      rw [hmob, Filter.EventuallyEq.gradient_eq hev, hgrad_lin (m / 1000)]
      dsimp [φVP]
      ext k; simp; ring
    · have hev : φP =ᶠ[𝓝 x] fun y ↦ c₀ + m * planarCubicHarmonic y := by
        filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds hgt] with y hy
        change 0 < y 0 at hy
        have hnlt : ¬ y 0 < 0 := not_lt.mpr hy.le
        dsimp [φP]
        simp only [hnlt, ↓reduceIte]
      have hdiff_x : DifferentiableAt ℝ φP x :=
        ((differentiableAt_const c₀).add (hh_diff.const_mul m)).congr_of_eventuallyEq hev
      have hmob : planarDualHighContrastMob (planarAffineDualConc x) x = 1 := by
        have hnlt_c : ¬ (1 + x 0) / 2 < 1 / 2 := by linarith
        simp only [planarDualHighContrastMob_apply, planarAffineDualConc_apply, hnlt_c,
          ↓reduceIte]
      refine ⟨hdiff_x, by rw [hmob]; norm_num, ?_⟩
      rw [hmob, Filter.EventuallyEq.gradient_eq hev, hgrad_lin m]
      dsimp [φVP]
      simp
  refine ⟨hnot_diff,
    ⟨LocallyLipschitzOn.hasWeakFDerivOn_fderiv (Ω := ⟨interior R, isOpen_interior⟩) hloc_lip,
      hwk_div.1, hae_const, hwk_div.2⟩,
    fun j k ↦ ?_, ?_, ?_, fun hz ↦ ?_⟩
  · have hm_pull : (fun x ↦ φVP x k * cInd dualContinuumIntervals j (planarAffineDualConc x)) =
        fun x ↦ m * ((-gradient planarCubicHarmonic x) k *
          cInd dualContinuumIntervals j (planarAffineDualConc x)) := by
      ext x; dsimp [φVP]; simp [mul_assoc]
    rw [hm_pull, MeasureTheory.integral_const_mul]
    rcases fin_two_cases_macro j with rfl | rfl
    · rw [setIntegral_planarAffineDualConc_zero,
        setIntegral_neg_grad_planarCubicHarmonic_half 0 1 (Or.inl ⟨rfl, rfl⟩), mul_zero]
    · rw [setIntegral_planarAffineDualConc_one,
        setIntegral_neg_grad_planarCubicHarmonic_half (-1) 0 (Or.inr ⟨rfl, rfl⟩), mul_zero]
  · rw [setIntegral_planarAffineDualConc_zero]
    have hcongr : (∫ x in planarRect 0 1 (-1) 1, φP x) =
        ∫ x in planarRect 0 1 (-1) 1, (c₀ + m * planarCubicHarmonic x) := by
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) fun x hx ↦ ?_
      rw [mem_planarRect_iff] at hx
      simp [φP, planarHighContrastPressAvgPot_apply, not_lt.mpr hx.1.1]
    rw [hcongr, setIntegral_const_add_mul_cubic c₀ m 0 1 (by norm_num)]
    ring
  · rw [setIntegral_planarAffineDualConc_one]
    have hcongr : (∫ x in planarRect (-1) 0 (-1) 1, φP x) =
        ∫ x in planarRect (-1) 0 (-1) 1, (c₀ + (m / 1000) * planarCubicHarmonic x) := by
      refine MeasureTheory.setIntegral_congr_ae (measurableSet_planarRect _ _ _ _) ?_
      filter_upwards [hae_ne] with x hx0 hx
      rw [mem_planarRect_iff] at hx
      have hlt : x 0 < 0 := lt_of_le_of_ne hx.1.2 hx0
      simp [φP, planarHighContrastPressAvgPot_apply, hlt]
    rw [hcongr, setIntegral_const_add_mul_cubic c₀ (m / 1000) (-1) 0 (by norm_num)]
    ring
  · have hcomp := congrFun (congrArg WithLp.ofLp hz) 0
    change (φVP (planarPt 1 0)) 0 = 0 at hcomp
    dsimp [φVP] at hcomp
    simp [gradient_planarCubicHarmonic, hm0] at hcomp

/-- **Two-continuum $1000:1$ high-contrast witness for `IsMixedPressAvgCellSolutionOn`.** On
$R_\omega = [-1, 1]^2$ with `planarAffineDualConc` (splitting $R_\omega$ into two continua of
positive volume $2$) and discontinuous mobility `planarDualHighContrastMob` jumping from $1000$ to
$1$ across $x_0 = 0$:
1. both continua have positive volume $2$;
2. each potential `planarHighContrastPressAvgBasis i` is **not** classically differentiable at the
   interior interface point $(0, 1/2) \in \mathrm{int}(R_\omega)$;
3. each flux `planarHighContrastPressAvgVel i` is nonzero at $(1, 0)$;
4. `(planarHighContrastPressAvgVel i, planarHighContrastPressAvgBasis i)` solves the weak
   $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ cell problem `IsMixedPressAvgCellSolutionOn` for
   both $i = 0$ and $i = 1$. -/
theorem planarHighContrast_pressAvg_witness :
    let R_ω := planarRect (-1) 1 (-1) 1
    let x_int := planarPt 0 (1 / 2)
    cVol dualContinuumIntervals R_ω planarAffineDualConc 0 = 2 ∧
      cVol dualContinuumIntervals R_ω planarAffineDualConc 1 = 2 ∧
      x_int ∈ interior R_ω ∧
      (∀ i, ¬ DifferentiableAt ℝ (planarHighContrastPressAvgBasis i) x_int) ∧
      (∀ i, planarHighContrastPressAvgVel i (planarPt 1 0) ≠ 0) ∧
      ∀ i, IsMixedPressAvgCellSolutionOn dualContinuumIntervals R_ω planarAffineDualConc
        planarDualHighContrastMob (planarHighContrastPressAvgVel i)
        (planarHighContrastPressAvgBasis i) i := by
  intro R_ω x_int
  have hp0 := highContrast_cubic_cell_props (1 / 1001) (-4000 / 1001) (by norm_num)
  have hp1 := highContrast_cubic_cell_props (1000 / 1001) (4000 / 1001) (by norm_num)
  have hx_int : x_int ∈ interior R_ω := by
    let U : Set Euc(2) := {x | x 0 ∈ Set.Ioo (-1) 1 ∧ x 1 ∈ Set.Ioo (-1) 1}
    have hU_open : IsOpen U :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    refine mem_interior.mpr ⟨U, fun x hx ↦ ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩,
      hU_open, ?_⟩
    simp [U, x_int]; norm_num
  refine ⟨continuumVolume_planarAffineDualConc 0, continuumVolume_planarAffineDualConc 1,
    hx_int, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases fin_two_cases_macro i with rfl | rfl
    · exact hp0.1
    · exact hp1.1
  · rcases fin_two_cases_macro i with rfl | rfl
    · exact hp0.2.2.2.2.2
    · exact hp1.2.2.2.2.2
  · rcases fin_two_cases_macro i with rfl | rfl
    · refine ⟨hp0.2.1, hp0.2.2.1, fun j ↦ ?_⟩
      rw [continuumVolume_planarAffineDualConc j]
      rcases fin_two_cases_macro j with rfl | rfl
      · exact hp0.2.2.2.1.trans (by norm_num)
      · exact hp0.2.2.2.2.1.trans (by simp [show (0 : Fin 2) = 1 ↔ False by decide]; norm_num)
    · refine ⟨hp1.2.1, hp1.2.2.1, fun j ↦ ?_⟩
      rw [continuumVolume_planarAffineDualConc j]
      rcases fin_two_cases_macro j with rfl | rfl
      · exact hp1.2.2.2.1.trans (by simp [show (1 : Fin 2) = 0 ↔ False by decide]; norm_num)
      · exact hp1.2.2.2.2.1.trans (by norm_num)

/-- **Two-continuum $1000:1$ high-contrast witness for `IsMixedConcCellSolutionOn`.** On
$R_\omega = [-1, 1] \times [0, 1]$ with `dualCellConcentration`, discontinuous mobility
`planarDualHighContrastMob`, nonzero shear velocity $v = e_2$, discontinuous indicator basis
$\phi_1^c(x) = \psi_1(c(x))$, zero flux $\phi_1^{vc} = 0$, and kinked Lipschitz potential
`planarDualKinkConcPot`:
1. both continua have positive volume $1$;
2. `planarDualKinkConcPot` is **not** classically differentiable at $(0, 1/2) \in
   \mathrm{int}(R_\omega)$;
3. $(0, \text{planarDualKinkConcPot}, \phi_1^c)$ solves `IsMixedConcCellSolutionOn` against the
   full test space $\mathcal{D}(\Omega_R, \mathbb{R})$ and all $C^1$ no-flow pressure test
   functions $q : \mathbb{R}^2 \to \mathbb{R}$. -/
theorem planarHighContrast_mixedConc_witness :
    let R_ω := planarRect (-1) 1 0 1
    let Ω_R : Opens Euc(2) :=
      ⟨{x | x 0 ∈ Set.Ioo (-1) 1 ∧ x 1 ∈ Set.Ioo 0 1},
        (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
          (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)⟩
    let Xi_test : Set (Euc(2) → ℝ) := {ξ | ∃ φ : 𝓓(Ω_R, ℝ), ξ = (φ : Euc(2) → ℝ)}
    let φC : Euc(2) → ℝ := fun x ↦ cInd dualContinuumIntervals 1 (dualCellConcentration x)
    let x_int : Euc(2) := !₂[0, 1 / 2]
    cVol dualContinuumIntervals R_ω dualCellConcentration 0 = 1 ∧
      cVol dualContinuumIntervals R_ω dualCellConcentration 1 = 1 ∧
      x_int ∈ interior R_ω ∧
      ¬ DifferentiableAt ℝ planarDualKinkConcPot x_int ∧
      IsMixedConcCellSolutionOn dualContinuumIntervals (fun _ : Fin 1 ↦ R_ω) R_ω
        dualCellConcentration planarDualHighContrastMob
        (fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        Xi_test 0 planarDualKinkConcPot φC (fun _ _ ↦ 0) 1 := by
  intro R_ω Ω_R Xi_test φC x_int
  obtain ⟨hvol0, hvol1, hx_int, hnot_diff, hgal⟩ := planarDualCell_concCoupled_highContrast_witness
  have hnull : volume {x : Euc(2) | x 0 = 0} = 0 := by
    let p : Euc(2) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
    have hker : LinearMap.ker p ≠ ⊤ := fun htop ↦ by
      have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ LinearMap.ker p := by
        rw [htop]; trivial
      simp [p] at hmem
    have heq : {x : Euc(2) | x 0 = 0} = (LinearMap.ker p : Set _) := by ext x; simp [p]
    rw [heq]
    exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker p) hker
  have hae_ne : ∀ᵐ x : Euc(2) ∂volume, x 0 ≠ 0 := by
    rw [MeasureTheory.ae_iff]; simpa [not_not] using hnull
  have hproj0 : ∀ x : Euc(2), HasGradientAt (fun y : Euc(2) ↦ y 0)
      (EuclideanSpace.single 0 1) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_fderiv ?_
    ext v
    simp [toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  refine ⟨hvol0, hvol1, hx_int, hnot_diff, ⟨⟨hgal.1.1, integrableOn_zero, ?_, fun _ _ ↦ by simp⟩,
    hgal.2.1, hgal.2.2⟩⟩
  filter_upwards [hae_ne] with x hx0 _
  have hmob_ne : planarDualHighContrastMob (dualCellConcentration x) x ≠ 0 := by
    rw [planarDualHighContrastMob_apply]
    split_ifs <;> norm_num
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · have hev : planarDualKinkConcPot =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        continuous_const).mem_nhds hlt] with y hy
      exact max_eq_left hy.le
    have hg := (hasGradientAt_const (0 : ℝ) (x := x)).congr_of_eventuallyEq hev
    have hφ0 : φC x = 0 := by
      dsimp [φC]
      rw [continuumIndicator_notMem]
      simp [hlt]; norm_num
    refine ⟨hg.differentiableAt, hmob_ne, ?_⟩
    simp [hg.gradient, hφ0]
  · have hev : planarDualKinkConcPot =ᶠ[𝓝 x] fun y ↦ y 0 := by
      filter_upwards [(isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds hgt] with y hy
      exact max_eq_right hy.le
    have hg := (hproj0 x).congr_of_eventuallyEq hev
    have hφ1 : φC x = 1 := by
      dsimp [φC]
      rw [continuumIndicator_mem]
      simp [not_lt.mpr hgt.le]; norm_num
    refine ⟨hg.differentiableAt, hmob_ne, ?_⟩
    simp [hg.gradient, hφ1, gravityUnitVec_def]

end HighContrastMixedCellWitnesses

/-! ### Macroscopic mixed PDEs, weak-to-strong theorem, and source-gradient errata -/

section MixedMacroscopicPDEs

variable {d N_p N_c : ℕ}
  (αP : Fin N_p → Fin N_p → Fin d → Euc(d) → ℝ)
  (αPG : Fin N_p → Fin N_p → Fin d → Fin d → Euc(d) → ℝ)
  (βP : Fin N_p → Fin N_p → Euc(d) → ℝ)
  (βBarP βGP : Fin N_p → Fin N_p → Fin d → Euc(d) → ℝ)
  (βGGP : Fin N_p → Fin N_p → Fin d → Fin d → Euc(d) → ℝ)
  (γP : Fin N_c → Fin N_p → Euc(d) → ℝ)
  (γBarP : Fin N_c → Fin N_p → Fin d → Euc(d) → ℝ)
  (αV : Fin N_p → Fin N_p → Fin d → Fin d → Euc(d) → ℝ)
  (βV : Fin N_p → Fin N_p → Fin d → Euc(d) → ℝ)
  (βGV : Fin N_p → Fin N_p → Fin d → Fin d → Euc(d) → ℝ)
  (γV : Fin N_c → Fin N_p → Fin d → Euc(d) → ℝ)

/-- Strong global macroscopic mixed pressure PDE operator for continuum $i$. -/
def mixedMacroPressureOp (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ)
    (C : Fin N_c → Euc(d) → ℝ) (i : Fin N_p) (x : Euc(d)) : ℝ :=
  -(∑ j, ∑ s, ∑ n, cPart (fun y ↦ αPG j i s n y * V j y s) n x) +
    (∑ j, ∑ s, αP j i s x * V j x s) -
    (∑ j, ∑ m, ∑ n, cPart (fun y ↦ βGGP j i n m y * cPart (P j) m y) n x) -
    (∑ j, ∑ n, cPart (fun y ↦ βBarP j i n y * P j y) n x) +
    (∑ j, ∑ m, βGP j i m x * cPart (P j) m x) +
    (∑ j, βP j i x * P j x) -
    (∑ j, ∑ n, cPart (fun y ↦ γBarP j i n y * C j y) n x) +
    (∑ j, γP j i x * C j x)

/-- Pointwise evaluation formula for `mixedMacroPressureOp`. -/
@[simp, grind =]
theorem mixedMacroPressureOp_apply (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ)
    (C : Fin N_c → Euc(d) → ℝ) (i : Fin N_p) (x : Euc(d)) :
    mixedMacroPressureOp αP αPG βP βBarP βGP βGGP γP γBarP V P C i x =
      -(∑ j, ∑ s, ∑ n, cPart (fun y ↦ αPG j i s n y * V j y s) n x) +
        (∑ j, ∑ s, αP j i s x * V j x s) -
        (∑ j, ∑ m, ∑ n, cPart (fun y ↦ βGGP j i n m y * cPart (P j) m y) n x) -
        (∑ j, ∑ n, cPart (fun y ↦ βBarP j i n y * P j y) n x) +
        (∑ j, ∑ m, βGP j i m x * cPart (P j) m x) +
        (∑ j, βP j i x * P j x) -
        (∑ j, ∑ n, cPart (fun y ↦ γBarP j i n y * C j y) n x) +
        (∑ j, γP j i x * C j x) := rfl

alias mixedMacroPressureOp_def := mixedMacroPressureOp_apply

/-- Classical solution predicate on $\Omega$ for the macroscopic mixed pressure PDE obtained by
integrating the weak equation of `paper6.tex` lines 565–570 by parts against $Q_i \in
\mathcal{D}(\Omega, \mathbb{R})$, retaining the source-gradient divergence $-\sum_n
\partial_{x_n} f_{in}^p(x)$ on the right-hand side (`README.md#formalization-notes` Section 3). -/
def IsMixedMacroPressureSolOn (fP : Fin N_p → Euc(d) → ℝ) (fPG : Fin N_p → Fin d → Euc(d) → ℝ)
    (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ) (C : Fin N_c → Euc(d) → ℝ)
    (Ω : Set Euc(d)) : Prop :=
  (∀ j, ContDiffOn ℝ 2 (P j) Ω) ∧
    (∀ j i s n, ContDiffOn ℝ 1 (fun x ↦ αPG j i s n x * V j x s) Ω) ∧
    (∀ j i m n, ContDiffOn ℝ 1 (fun x ↦ βGGP j i n m x * cPart (P j) m x) Ω) ∧
    (∀ j i n, ContDiffOn ℝ 1 (fun x ↦ βBarP j i n x * P j x) Ω) ∧
    (∀ j i n, ContDiffOn ℝ 1 (fun x ↦ γBarP j i n x * C j x) Ω) ∧
    (∀ i n, ContDiffOn ℝ 1 (fPG i n) Ω) ∧
    ∀ i, ∀ x ∈ Ω,
      mixedMacroPressureOp αP αPG βP βBarP βGP βGGP γP γBarP V P C i x =
        fP i x - ∑ n, cPart (fPG i n) n x

/-- Definitional formula for `IsMixedMacroPressureSolOn`. -/
theorem isMixedMacroPressureSolOn_def (fP : Fin N_p → Euc(d) → ℝ)
    (fPG : Fin N_p → Fin d → Euc(d) → ℝ) (V : Fin N_p → Euc(d) → Euc(d))
    (P : Fin N_p → Euc(d) → ℝ) (C : Fin N_c → Euc(d) → ℝ) (Ω : Set Euc(d)) :
    IsMixedMacroPressureSolOn αP αPG βP βBarP βGP βGGP γP γBarP fP fPG V P C Ω =
      ((∀ j, ContDiffOn ℝ 2 (P j) Ω) ∧
        (∀ j i s n, ContDiffOn ℝ 1 (fun x ↦ αPG j i s n x * V j x s) Ω) ∧
        (∀ j i m n, ContDiffOn ℝ 1 (fun x ↦ βGGP j i n m x * cPart (P j) m x) Ω) ∧
        (∀ j i n, ContDiffOn ℝ 1 (fun x ↦ βBarP j i n x * P j x) Ω) ∧
        (∀ j i n, ContDiffOn ℝ 1 (fun x ↦ γBarP j i n x * C j x) Ω) ∧
        (∀ i n, ContDiffOn ℝ 1 (fPG i n) Ω) ∧
        ∀ i, ∀ x ∈ Ω,
          mixedMacroPressureOp αP αPG βP βBarP βGP βGGP γP γBarP V P C i x =
            fP i x - ∑ n, cPart (fPG i n) n x) := rfl

/-- Unfolding characterization of `IsMixedMacroPressureSolOn`. -/
@[simp, grind =]
theorem isMixedMacroPressureSolOn_iff {fP : Fin N_p → Euc(d) → ℝ}
    {fPG : Fin N_p → Fin d → Euc(d) → ℝ} {V : Fin N_p → Euc(d) → Euc(d)}
    {P : Fin N_p → Euc(d) → ℝ} {C : Fin N_c → Euc(d) → ℝ} {Ω : Set Euc(d)} :
    IsMixedMacroPressureSolOn αP αPG βP βBarP βGP βGGP γP γBarP fP fPG V P C Ω ↔
      (∀ j, ContDiffOn ℝ 2 (P j) Ω) ∧
        (∀ j i s n, ContDiffOn ℝ 1 (fun x ↦ αPG j i s n x * V j x s) Ω) ∧
        (∀ j i m n, ContDiffOn ℝ 1 (fun x ↦ βGGP j i n m x * cPart (P j) m x) Ω) ∧
        (∀ j i n, ContDiffOn ℝ 1 (fun x ↦ βBarP j i n x * P j x) Ω) ∧
        (∀ j i n, ContDiffOn ℝ 1 (fun x ↦ γBarP j i n x * C j x) Ω) ∧
        (∀ i n, ContDiffOn ℝ 1 (fPG i n) Ω) ∧
        ∀ i, ∀ x ∈ Ω,
          mixedMacroPressureOp αP αPG βP βBarP βGP βGGP γP γBarP V P C i x =
            fP i x - ∑ n, cPart (fPG i n) n x := Iff.rfl

/-- Omitted-source-gradient strong macroscopic mixed pressure PDE predicate corresponding to the
displayed strong equation of `paper6.tex` lines 576–586 and 603 (with free index $j$ aligned to
$i$, omitting $-\sum_n \partial_{x_n} f_{in}^p$; see `README.md#formalization-notes` Section 3). -/
def IsMixedMacroPressureOmittedGradSolOn (fP : Fin N_p → Euc(d) → ℝ)
    (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ) (C : Fin N_c → Euc(d) → ℝ)
    (Ω : Set Euc(d)) : Prop :=
  (∀ j, ContDiffOn ℝ 2 (P j) Ω) ∧
    (∀ j i s n, ContDiffOn ℝ 1 (fun x ↦ αPG j i s n x * V j x s) Ω) ∧
    (∀ j i m n, ContDiffOn ℝ 1 (fun x ↦ βGGP j i n m x * cPart (P j) m x) Ω) ∧
    (∀ j i n, ContDiffOn ℝ 1 (fun x ↦ βBarP j i n x * P j x) Ω) ∧
    (∀ j i n, ContDiffOn ℝ 1 (fun x ↦ γBarP j i n x * C j x) Ω) ∧
    ∀ i, ∀ x ∈ Ω,
      mixedMacroPressureOp αP αPG βP βBarP βGP βGGP γP γBarP V P C i x = fP i x

/-- Definitional formula for `IsMixedMacroPressureOmittedGradSolOn`. -/
theorem isMixedMacroPressureOmittedGradSolOn_def (fP : Fin N_p → Euc(d) → ℝ)
    (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ) (C : Fin N_c → Euc(d) → ℝ)
    (Ω : Set Euc(d)) :
    IsMixedMacroPressureOmittedGradSolOn αP αPG βP βBarP βGP βGGP γP γBarP fP V P C Ω =
      ((∀ j, ContDiffOn ℝ 2 (P j) Ω) ∧
        (∀ j i s n, ContDiffOn ℝ 1 (fun x ↦ αPG j i s n x * V j x s) Ω) ∧
        (∀ j i m n, ContDiffOn ℝ 1 (fun x ↦ βGGP j i n m x * cPart (P j) m x) Ω) ∧
        (∀ j i n, ContDiffOn ℝ 1 (fun x ↦ βBarP j i n x * P j x) Ω) ∧
        (∀ j i n, ContDiffOn ℝ 1 (fun x ↦ γBarP j i n x * C j x) Ω) ∧
        ∀ i, ∀ x ∈ Ω,
          mixedMacroPressureOp αP αPG βP βBarP βGP βGGP γP γBarP V P C i x = fP i x) := rfl

/-- Unfolding characterization of `IsMixedMacroPressureOmittedGradSolOn`. -/
@[simp, grind =]
theorem isMixedMacroPressureOmittedGradSolOn_iff {fP : Fin N_p → Euc(d) → ℝ}
    {V : Fin N_p → Euc(d) → Euc(d)} {P : Fin N_p → Euc(d) → ℝ}
    {C : Fin N_c → Euc(d) → ℝ} {Ω : Set Euc(d)} :
    IsMixedMacroPressureOmittedGradSolOn αP αPG βP βBarP βGP βGGP γP γBarP fP V P C Ω ↔
      (∀ j, ContDiffOn ℝ 2 (P j) Ω) ∧
        (∀ j i s n, ContDiffOn ℝ 1 (fun x ↦ αPG j i s n x * V j x s) Ω) ∧
        (∀ j i m n, ContDiffOn ℝ 1 (fun x ↦ βGGP j i n m x * cPart (P j) m x) Ω) ∧
        (∀ j i n, ContDiffOn ℝ 1 (fun x ↦ βBarP j i n x * P j x) Ω) ∧
        (∀ j i n, ContDiffOn ℝ 1 (fun x ↦ γBarP j i n x * C j x) Ω) ∧
        ∀ i, ∀ x ∈ Ω,
          mixedMacroPressureOp αP αPG βP βBarP βGP βGGP γP γBarP V P C i x = fP i x := Iff.rfl

/-- **Equivalence under vanishing source-gradient divergence.** Whenever
$\sum_n \partial_{x_n} f_{in}^p = 0$ on $\Omega$ (in particular when $f = 0$, as in all Section 3
benchmarks of `paper6.tex`), `IsMixedMacroPressureSolOn` and `IsMixedMacroPressureOmittedGradSolOn`
are equivalent. -/
theorem isMixedMacroPressureSolOn_iff_omittedGrad_of_coordPartial_eq_zero
    {fP : Fin N_p → Euc(d) → ℝ} {fPG : Fin N_p → Fin d → Euc(d) → ℝ}
    {V : Fin N_p → Euc(d) → Euc(d)} {P : Fin N_p → Euc(d) → ℝ}
    {C : Fin N_c → Euc(d) → ℝ} {Ω : Set Euc(d)}
    (hfPG : ∀ i n, ContDiffOn ℝ 1 (fPG i n) Ω)
    (hdiv0 : ∀ i, ∀ x ∈ Ω, ∑ n, cPart (fPG i n) n x = 0) :
    IsMixedMacroPressureSolOn αP αPG βP βBarP βGP βGGP γP γBarP fP fPG V P C Ω ↔
      IsMixedMacroPressureOmittedGradSolOn αP αPG βP βBarP βGP βGGP γP γBarP fP V P C Ω := by
  rw [isMixedMacroPressureSolOn_iff, isMixedMacroPressureOmittedGradSolOn_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5, _, hpde⟩ ↦ ⟨h1, h2, h3, h4, h5, fun i x hx ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4, h5, hpde⟩ ↦ ⟨h1, h2, h3, h4, h5, hfPG, fun i x hx ↦ ?_⟩⟩
  · rw [hpde i x hx, hdiv0 i x hx, sub_zero]
  · rw [hpde i x hx, hdiv0 i x hx, sub_zero]

/-- **Exact consistency characterization between the two strong macroscopic pressure PDEs.** A
state $(V, P, C)$ satisfies both `IsMixedMacroPressureSolOn` and
`IsMixedMacroPressureOmittedGradSolOn` on $\Omega$ if and only if it satisfies
`IsMixedMacroPressureSolOn` and $\sum_n \partial_{x_n} f_{in}^p(x) = 0$ for all $i$ and $x \in
\Omega$. -/
theorem isMixedMacroPressureSolOn_and_omittedGrad_iff
    {fP : Fin N_p → Euc(d) → ℝ} {fPG : Fin N_p → Fin d → Euc(d) → ℝ}
    {V : Fin N_p → Euc(d) → Euc(d)} {P : Fin N_p → Euc(d) → ℝ}
    {C : Fin N_c → Euc(d) → ℝ} {Ω : Set Euc(d)} :
    (IsMixedMacroPressureSolOn αP αPG βP βBarP βGP βGGP γP γBarP fP fPG V P C Ω ∧
      IsMixedMacroPressureOmittedGradSolOn αP αPG βP βBarP βGP βGGP γP γBarP fP V P C Ω) ↔
      (IsMixedMacroPressureSolOn αP αPG βP βBarP βGP βGGP γP γBarP fP fPG V P C Ω ∧
        ∀ i, ∀ x ∈ Ω, ∑ n, cPart (fPG i n) n x = 0) := by
  refine ⟨fun ⟨hsol, hom⟩ ↦ ⟨hsol, fun i x hx ↦ ?_⟩, fun ⟨hsol, hdiv0⟩ ↦ ⟨hsol, ?_⟩⟩
  · have h1 := hsol.2.2.2.2.2.2 i x hx
    have h2 := hom.2.2.2.2.2 i x hx
    linarith
  · exact (isMixedMacroPressureSolOn_iff_omittedGrad_of_coordPartial_eq_zero
      αP αPG βP βBarP βGP βGGP γP γBarP hsol.2.2.2.2.2.1 hdiv0).mp hsol

/-- Strong global macroscopic mixed velocity PDE operator for continuum $i$ and direction $s$. -/
def mixedMacroVelocityOp (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ)
    (C : Fin N_c → Euc(d) → ℝ) (i : Fin N_p) (s : Fin d) (x : Euc(d)) : ℝ :=
  (∑ j, ∑ t, αV j i t s x * V j x t) +
    (∑ j, ∑ m, βGV j i m s x * cPart (P j) m x) +
    (∑ j, βV j i s x * P j x) +
    (∑ j, γV j i s x * C j x)

/-- Pointwise evaluation formula for `mixedMacroVelocityOp`. -/
@[simp, grind =]
theorem mixedMacroVelocityOp_apply (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ)
    (C : Fin N_c → Euc(d) → ℝ) (i : Fin N_p) (s : Fin d) (x : Euc(d)) :
    mixedMacroVelocityOp αV βV βGV γV V P C i s x =
      (∑ j, ∑ t, αV j i t s x * V j x t) +
        (∑ j, ∑ m, βGV j i m s x * cPart (P j) m x) +
        (∑ j, βV j i s x * P j x) +
        (∑ j, γV j i s x * C j x) := rfl

alias mixedMacroVelocityOp_def := mixedMacroVelocityOp_apply

/-- Classical solution predicate on $\Omega$ for the macroscopic mixed velocity equation. -/
def IsMixedMacroVelocitySolOn (fV : Fin N_p → Fin d → Euc(d) → ℝ)
    (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ) (C : Fin N_c → Euc(d) → ℝ)
    (Ω : Set Euc(d)) : Prop :=
  (∀ j, ∀ x ∈ Ω, DifferentiableAt ℝ (P j) x) ∧
    ∀ i s, ∀ x ∈ Ω, mixedMacroVelocityOp αV βV βGV γV V P C i s x = fV i s x

/-- Definitional formula for `IsMixedMacroVelocitySolOn`. -/
theorem isMixedMacroVelocitySolOn_def (fV : Fin N_p → Fin d → Euc(d) → ℝ)
    (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ) (C : Fin N_c → Euc(d) → ℝ)
    (Ω : Set Euc(d)) :
    IsMixedMacroVelocitySolOn αV βV βGV γV fV V P C Ω =
      ((∀ j, ∀ x ∈ Ω, DifferentiableAt ℝ (P j) x) ∧
        ∀ i s, ∀ x ∈ Ω, mixedMacroVelocityOp αV βV βGV γV V P C i s x = fV i s x) := rfl

/-- Unfolding characterization of `IsMixedMacroVelocitySolOn`. -/
@[simp, grind =]
theorem isMixedMacroVelocitySolOn_iff {fV : Fin N_p → Fin d → Euc(d) → ℝ}
    {V : Fin N_p → Euc(d) → Euc(d)} {P : Fin N_p → Euc(d) → ℝ}
    {C : Fin N_c → Euc(d) → ℝ} {Ω : Set Euc(d)} :
    IsMixedMacroVelocitySolOn αV βV βGV γV fV V P C Ω ↔
      (∀ j, ∀ x ∈ Ω, DifferentiableAt ℝ (P j) x) ∧
        ∀ i s, ∀ x ∈ Ω, mixedMacroVelocityOp αV βV βGV γV V P C i s x = fV i s x := Iff.rfl

private lemma duBoisReymond_on_open {Ω : Opens Euc(d)} {F : Euc(d) → ℝ}
    (hcont : ContinuousOn F (Ω : Set Euc(d)))
    (hweak : ∀ q : 𝓓(Ω, ℝ), (∫ x in (Ω : Set Euc(d)), F x * (q : Euc(d) → ℝ) x) = 0) :
    ∀ x ∈ (Ω : Set Euc(d)), F x = 0 := by
  have hloc : LocallyIntegrableOn F (Ω : Set Euc(d)) volume :=
    hcont.locallyIntegrableOn Ω.isOpen.measurableSet
  have hae : ∀ᵐ x ∂volume, x ∈ (Ω : Set Euc(d)) → F x = 0 := by
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hsm hsupp hsub ↦ ?_
    let q : 𝓓(Ω, ℝ) := ⟨g, hsm, hsupp, hsub⟩
    change (∫ x, (q : Euc(d) → ℝ) x • F x) = 0
    rw [← TauCeti.setIntegral_smul_eq_integral_smul (w := F) q]
    refine (MeasureTheory.setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_).trans
      (hweak q)
    rw [smul_eq_mul, mul_comm]
  intro x₀ hx₀; by_contra hne
  have hopen : IsOpen ((Ω : Set Euc(d)) ∩ F ⁻¹' ({0}ᶜ)) :=
    hcont.isOpen_inter_preimage Ω.isOpen isOpen_compl_singleton
  have hnull : volume ((Ω : Set Euc(d)) ∩ F ⁻¹' ({0}ᶜ)) = 0 := by
    rw [MeasureTheory.measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with x hx hmem using hmem.2 (hx hmem.1)
  exact hopen.measure_ne_zero volume ⟨x₀, hx₀, hne⟩ hnull

private lemma ibp_flux_family {ι : Type*} [Fintype ι] {Ω : Opens Euc(d)}
    {g : ι → Fin d → Euc(d) → ℝ} (hg : ∀ a n, ContDiffOn ℝ 1 (g a n) (Ω : Set Euc(d)))
    (q : 𝓓(Ω, ℝ)) :
    IntegrableOn (fun x ↦ ∑ a, ∑ n, g a n x * cPart (q : Euc(d) → ℝ) n x) (Ω : Set Euc(d)) ∧
      IntegrableOn (fun x ↦ (-(∑ a, ∑ n, cPart (g a n) n x)) * (q : Euc(d) → ℝ) x)
        (Ω : Set Euc(d)) ∧
      (∫ x in (Ω : Set Euc(d)), ∑ a, ∑ n, g a n x * cPart (q : Euc(d) → ℝ) n x) =
        ∫ x in (Ω : Set Euc(d)), (-(∑ a, ∑ n, cPart (g a n) n x)) * (q : Euc(d) → ℝ) x := by
  have hint_w : ∀ a n,
      IntegrableOn (fun x ↦ g a n x * cPart (q : Euc(d) → ℝ) n x) (Ω : Set Euc(d)) := fun a n ↦ by
    let e_n : Euc(d) := EuclideanSpace.basisFun (Fin d) ℝ n
    have hloc : LocallyIntegrableOn (g a n) (Ω : Set Euc(d)) volume :=
      (hg a n).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
    refine (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc q e_n).integrableOn
      |>.congr_fun (fun x _ ↦ ?_) Ω.isOpen.measurableSet
    dsimp only
    rw [(q.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, smul_eq_mul,
      TauCeti.PDE.coordPartial_def, mul_comm]
  have hint_s : ∀ a n,
      IntegrableOn (fun x ↦ -(cPart (g a n) n x * (q : Euc(d) → ℝ) x)) (Ω : Set Euc(d)) :=
    fun a n ↦ by
      let e_n : Euc(d) := EuclideanSpace.basisFun (Fin d) ℝ n
      have hloc : LocallyIntegrableOn (cPart (g a n) n) (Ω : Set Euc(d)) volume :=
        (((hg a n).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
          (continuousOn_const (c := e_n))).locallyIntegrableOn Ω.isOpen.measurableSet
      exact (((q.integrable_smul hloc).integrableOn).congr_fun
        (fun x _ ↦ by rw [smul_eq_mul, mul_comm]) Ω.isOpen.measurableSet).neg
  have hsum_s : (fun x ↦ (-(∑ a, ∑ n, cPart (g a n) n x)) * (q : Euc(d) → ℝ) x) =
      fun x ↦ ∑ a, ∑ n, -(cPart (g a n) n x * (q : Euc(d) → ℝ) x) := by
    ext x; simp only [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  refine ⟨MeasureTheory.integrable_finsetSum Finset.univ fun a _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_w a n,
    hsum_s ▸ MeasureTheory.integrable_finsetSum Finset.univ fun a _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_s a n, ?_⟩
  rw [hsum_s, MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_w a n,
    MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_s a n]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun n _ ↦ hint_w a n,
    MeasureTheory.integral_finsetSum Finset.univ fun n _ ↦ hint_s a n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [MeasureTheory.integral_neg, setIntegral_coordPartial_mul_testFunction (hg a n) q n, neg_neg]

/-- **Weak-to-strong macroscopic mixed flow PDE theorem.** Integrates by parts all smooth compactly
supported pressure test functions $q \in \mathcal{D}(\Omega, \mathbb{R})$ to obtain
`mixedMacroPressureOp`, and deduces the pointwise strong pressure and velocity PDEs on $\Omega$
from vanishing weak residuals. -/
theorem mixed_weak_to_strong_macro_eq {Ω : Opens Euc(d)} {fP : Fin N_p → Euc(d) → ℝ}
    {fPG fV : Fin N_p → Fin d → Euc(d) → ℝ} {V : Fin N_p → Euc(d) → Euc(d)}
    {P : Fin N_p → Euc(d) → ℝ} {C : Fin N_c → Euc(d) → ℝ}
    (hfluxV : ∀ j i s n, ContDiffOn ℝ 1 (fun x ↦ αPG j i s n x * V j x s) (Ω : Set Euc(d)))
    (hfluxGG : ∀ j i m n,
      ContDiffOn ℝ 1 (fun x ↦ βGGP j i n m x * cPart (P j) m x) (Ω : Set Euc(d)))
    (hfluxBarP : ∀ j i n, ContDiffOn ℝ 1 (fun x ↦ βBarP j i n x * P j x) (Ω : Set Euc(d)))
    (hfluxBarC : ∀ j i n, ContDiffOn ℝ 1 (fun x ↦ γBarP j i n x * C j x) (Ω : Set Euc(d)))
    (hfPG : ∀ i n, ContDiffOn ℝ 1 (fPG i n) (Ω : Set Euc(d)))
    (hzero_loc : ∀ i, LocallyIntegrableOn (fun x ↦
      (∑ j, ∑ s, αP j i s x * V j x s) + (∑ j, ∑ m, βGP j i m x * cPart (P j) m x) +
        (∑ j, βP j i x * P j x) + (∑ j, γP j i x * C j x) - fP i x) (Ω : Set Euc(d)) volume) :
    (∀ i (q : 𝓓(Ω, ℝ)),
      (∫ x in (Ω : Set Euc(d)),
        (((∑ j, ∑ s, αP j i s x * V j x s) + (∑ j, ∑ m, βGP j i m x * cPart (P j) m x) +
            (∑ j, βP j i x * P j x) + (∑ j, γP j i x * C j x) - fP i x) * (q : Euc(d) → ℝ) x +
          ((∑ j, ∑ s, ∑ n, αPG j i s n x * V j x s * cPart (q : Euc(d) → ℝ) n x) +
            (∑ j, ∑ m, ∑ n, βGGP j i n m x * cPart (P j) m x * cPart (q : Euc(d) → ℝ) n x) +
            (∑ j, ∑ n, βBarP j i n x * P j x * cPart (q : Euc(d) → ℝ) n x) +
            (∑ j, ∑ n, γBarP j i n x * C j x * cPart (q : Euc(d) → ℝ) n x) -
            (∑ n, fPG i n x * cPart (q : Euc(d) → ℝ) n x)))) =
        ∫ x in (Ω : Set Euc(d)),
          (mixedMacroPressureOp αP αPG βP βBarP βGP βGGP γP γBarP V P C i x -
            (fP i x - ∑ n, cPart (fPG i n) n x)) * (q : Euc(d) → ℝ) x) ∧
      ((∀ i, ContinuousOn (fun x ↦
          mixedMacroPressureOp αP αPG βP βBarP βGP βGGP γP γBarP V P C i x -
            (fP i x - ∑ n, cPart (fPG i n) n x)) (Ω : Set Euc(d))) →
        (∀ i s, ContinuousOn (fun x ↦
          mixedMacroVelocityOp αV βV βGV γV V P C i s x - fV i s x) (Ω : Set Euc(d))) →
        (∀ i (q : 𝓓(Ω, ℝ)),
          (∫ x in (Ω : Set Euc(d)),
            (mixedMacroPressureOp αP αPG βP βBarP βGP βGGP γP γBarP V P C i x -
              (fP i x - ∑ n, cPart (fPG i n) n x)) * (q : Euc(d) → ℝ) x) = 0) →
        (∀ i s (w : 𝓓(Ω, ℝ)),
          (∫ x in (Ω : Set Euc(d)),
            (mixedMacroVelocityOp αV βV βGV γV V P C i s x - fV i s x) * (w : Euc(d) → ℝ) x) =
            0) →
        (∀ i, ∀ x ∈ (Ω : Set Euc(d)),
          mixedMacroPressureOp αP αPG βP βBarP βGP βGGP γP γBarP V P C i x =
            fP i x - ∑ n, cPart (fPG i n) n x) ∧
        (∀ i s, ∀ x ∈ (Ω : Set Euc(d)),
          mixedMacroVelocityOp αV βV βGV γV V P C i s x = fV i s x)) := by
  refine ⟨fun i q ↦ ?_, fun hcontP hcontV hwP hwV ↦ ⟨fun i x hx ↦ ?_, fun i s x hx ↦ ?_⟩⟩
  · let ιT := (((Fin N_p × Fin d) ⊕ (Fin N_p × Fin d)) ⊕ (Fin N_p ⊕ Fin N_c)) ⊕ Unit
    let g : ιT → Fin d → Euc(d) → ℝ := Sum.elim (Sum.elim (Sum.elim
      (fun p n x ↦ αPG p.1 i p.2 n x * V p.1 x p.2)
      (fun p n x ↦ βGGP p.1 i n p.2 x * cPart (P p.1) p.2 x))
      (Sum.elim (fun j n x ↦ βBarP j i n x * P j x)
        (fun j n x ↦ γBarP j i n x * C j x)))
      (fun _ n x ↦ -fPG i n x)
    have hg : ∀ a n, ContDiffOn ℝ 1 (g a n) (Ω : Set Euc(d)) := by
      rintro ((((⟨j, s⟩ | ⟨j, m⟩) | (j | j)) | ⟨⟩)) n
      · exact hfluxV j i s n
      · exact hfluxGG j i m n
      · exact hfluxBarP j i n
      · exact hfluxBarC j i n
      · exact (hfPG i n).neg
    obtain ⟨hF_w, hF_s, hibp⟩ := ibp_flux_family hg q
    let Z : Euc(d) → ℝ := fun x ↦
      (∑ j, ∑ s, αP j i s x * V j x s) + (∑ j, ∑ m, βGP j i m x * cPart (P j) m x) +
        (∑ j, βP j i x * P j x) + (∑ j, γP j i x * C j x) - fP i x
    have hZ_int : IntegrableOn (fun x ↦ Z x * (q : Euc(d) → ℝ) x) (Ω : Set Euc(d)) :=
      ((q.integrable_smul (hzero_loc i)).integrableOn).congr_fun
        (fun x _ ↦ by dsimp only [Z]; rw [smul_eq_mul, mul_comm]) Ω.isOpen.measurableSet
    have hlhs : (∫ x in (Ω : Set Euc(d)), (Z x * (q : Euc(d) → ℝ) x +
        ((∑ j, ∑ s, ∑ n, αPG j i s n x * V j x s * cPart (q : Euc(d) → ℝ) n x) +
          (∑ j, ∑ m, ∑ n, βGGP j i n m x * cPart (P j) m x * cPart (q : Euc(d) → ℝ) n x) +
          (∑ j, ∑ n, βBarP j i n x * P j x * cPart (q : Euc(d) → ℝ) n x) +
          (∑ j, ∑ n, γBarP j i n x * C j x * cPart (q : Euc(d) → ℝ) n x) -
          (∑ n, fPG i n x * cPart (q : Euc(d) → ℝ) n x)))) =
        (∫ x in (Ω : Set Euc(d)), Z x * (q : Euc(d) → ℝ) x) +
          ∫ x in (Ω : Set Euc(d)), ∑ a : ιT, ∑ n, g a n x * cPart (q : Euc(d) → ℝ) n x := by
      rw [← MeasureTheory.integral_add hZ_int hF_w]
      refine MeasureTheory.setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      simp only [ιT, g, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
        Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
      ring
    have hrhs : (∫ x in (Ω : Set Euc(d)),
        (mixedMacroPressureOp αP αPG βP βBarP βGP βGGP γP γBarP V P C i x -
          (fP i x - ∑ n, cPart (fPG i n) n x)) * (q : Euc(d) → ℝ) x) =
        (∫ x in (Ω : Set Euc(d)), Z x * (q : Euc(d) → ℝ) x) +
          ∫ x in (Ω : Set Euc(d)), (-(∑ a : ιT, ∑ n, cPart (g a n) n x)) * (q : Euc(d) → ℝ) x := by
      rw [← MeasureTheory.integral_add hZ_int hF_s]
      refine MeasureTheory.setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      have hneg_p : ∀ n, cPart (fun y ↦ -fPG i n y) n x = -cPart (fPG i n) n x :=
        fun _ ↦ by simp
      simp only [ιT, g, Z, mixedMacroPressureOp_def, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, hneg_p, Finset.sum_neg_distrib]
      ring
    exact hlhs.trans (hibp ▸ hrhs.symm)
  · exact sub_eq_zero.mp (duBoisReymond_on_open (hcontP i) (hwP i) x hx)
  · exact sub_eq_zero.mp (duBoisReymond_on_open (hcontV i s) (hwV i s) x hx)

/-- **Concrete 2D dual-continuum witness of the macroscopic mixed pressure source-gradient term.**
On $R_\omega = [-1, 1]^2$ with the genuine dual-continuum pressure-average and pressure-gradient
cell bases `planarHarmonicPressAvgBasis` and `planarHarmonicPressGradBasis0` and linear forcing
$f(x) = x_0$ on $\Omega = (-1, 1)^2$:
1. the RVE bases solve `IsMixedPressAvgCellSolutionOn` and `IsMixedPressGradCellSolutionOn`;
2. the normalized RVE source moments (`paper6.tex` line 570) satisfy $f_0^p(x) = f_1^p(x) =
   \frac{1}{2} x_0$, $f_{0,0}^p(x) = \frac{1}{4} x_0$, $f_{1,0}^p(x) = -\frac{1}{4} x_0$, and
   $f_{i,1}^p(x) = 0$, so $\sum_n \partial_{x_n} f_{0,n}^p(x) = \frac{1}{4} \neq 0$ and
   $\sum_n \partial_{x_n} f_{1,n}^p(x) = -\frac{1}{4} \neq 0$;
3. there exists a test function $q \in \mathcal{D}(\Omega, \mathbb{R})$ on which the weak mixed
   pressure RHS of `paper6.tex` lines 565–570 differs from the omitted-gradient integral
   $\int_\Omega f_0^p q$;
4. the smooth state $(V = 0, P_0(x) = \frac{1}{2} x_0 - \frac{1}{4}, P_1(x) = \frac{1}{2} x_0 +
   \frac{1}{4}, C = 0)$ satisfies the weak variational pressure equation of `paper6.tex` lines
   565–570 for all $q \in \mathcal{D}(\Omega, \mathbb{R})$ and `IsMixedMacroPressureSolOn`, while
   refuting `IsMixedMacroPressureOmittedGradSolOn`. -/
theorem mixedMacroPressure_sourceGrad_discrepancy_witness :
    let R_ω := planarRect (-1) 1 (-1) 1
    let Ω : Opens Euc(2) :=
      ⟨{x | x 0 ∈ Set.Ioo (-1) 1 ∧ x 1 ∈ Set.Ioo (-1) 1},
        (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
          (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)⟩
    let φP := planarHarmonicPressAvgBasis
    let φPGrad : Fin 2 → Fin 2 → Euc(2) → ℝ :=
      fun i m ↦ if m = 0 then planarHarmonicPressGradBasis0 i else 0
    let fP : Fin 2 → Euc(2) → ℝ := fun i x ↦ mixedMacroPressForce R_ω (fun _ ↦ x 0) φP i
    let fPG : Fin 2 → Fin 2 → Euc(2) → ℝ :=
      fun i n x ↦ mixedMacroPressGradForce R_ω (fun _ ↦ x 0) φPGrad i n
    let βP : Fin 2 → Fin 2 → Euc(2) → ℝ := fun j i _ ↦ if j = i then 1 else 0
    let P : Fin 2 → Euc(2) → ℝ
      | ⟨0, _⟩ => fun x ↦ x 0 / 2 - 1 / 4
      | ⟨1, _⟩ => fun x ↦ x 0 / 2 + 1 / 4
    ((∀ i, IsMixedPressAvgCellSolutionOn dualContinuumIntervals R_ω planarAffineDualConc
        (fun _ _ ↦ 1) (fun x ↦ -gradient (φP i) x) (φP i) i) ∧
      ∀ i, IsMixedPressGradCellSolutionOn dualContinuumIntervals R_ω planarAffineDualConc
        (fun _ _ ↦ 1) (fun x ↦ -gradient (φPGrad i 0) x) (φPGrad i 0) 0 i 0) ∧
    (∀ x, fP 0 x = x 0 / 2 ∧ fP 1 x = x 0 / 2 ∧
      fPG 0 0 x = x 0 / 4 ∧ fPG 1 0 x = -x 0 / 4 ∧ fPG 0 1 x = 0 ∧ fPG 1 1 x = 0) ∧
    (∀ x ∈ (Ω : Set Euc(2)),
      ∑ n, cPart (fPG 0 n) n x = 1 / 4 ∧ ∑ n, cPart (fPG 1 n) n x = -1 / 4) ∧
    (∃ q : 𝓓(Ω, ℝ),
      (∫ x in (Ω : Set Euc(2)),
        (fP 0 x * (q : Euc(2) → ℝ) x + ∑ n, fPG 0 n x * cPart (q : Euc(2) → ℝ) n x)) ≠
        ∫ x in (Ω : Set Euc(2)), fP 0 x * (q : Euc(2) → ℝ) x) ∧
    (∀ i (q : 𝓓(Ω, ℝ)),
      (∫ x in (Ω : Set Euc(2)),
        (((∑ j, βP j i x * P j x) - fP i x) * (q : Euc(2) → ℝ) x -
          ∑ n, fPG i n x * cPart (q : Euc(2) → ℝ) n x)) = 0) ∧
    IsMixedMacroPressureSolOn (N_c := 2) 0 0 βP 0 0 0 0 0 fP fPG 0 P 0 (Ω : Set Euc(2)) ∧
    ¬ IsMixedMacroPressureOmittedGradSolOn (N_c := 2) 0 0 βP 0 0 0 0 0 fP 0 P 0
        (Ω : Set Euc(2)) := by
  intro R_ω Ω φP φPGrad fP fPG βP P
  have hvolR : volume.real R_ω = 4 := by
    have h1 := setIntegral_const_planarRect (a₀ := -1) (b₀ := 1) (a₁ := -1) (b₁ := 1)
      (by norm_num) (by norm_num) (1 : ℝ)
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one] at h1
    linarith
  have hmoments : ∀ x, fP 0 x = x 0 / 2 ∧ fP 1 x = x 0 / 2 ∧
      fPG 0 0 x = x 0 / 4 ∧ fPG 1 0 x = -x 0 / 4 ∧ fPG 0 1 x = 0 ∧ fPG 1 1 x = 0 := by
    intro x
    have hcalc : ∀ c m : ℝ, (volume.real R_ω)⁻¹ *
        (∫ z in R_ω, x 0 * (c + m * planarCubicHarmonic z)) = c * x 0 := fun c m ↦ by
      rw [hvolR, MeasureTheory.integral_const_mul,
        setIntegral_const_add_mul_cubic c m (-1) 1 (by norm_num)]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [fP, φP]
      rw [mixedMacroPressForce_def]; simp_rw [planarHarmonicPressAvgBasis_zero]
      exact (hcalc (1 / 2) (-2)).trans (by ring)
    · dsimp only [fP, φP]
      rw [mixedMacroPressForce_def]; simp_rw [planarHarmonicPressAvgBasis_one]
      exact (hcalc (1 / 2) 2).trans (by ring)
    · dsimp [fPG, φPGrad]; simp_rw [planarHarmonicPressGradBasis0_zero]
      exact (hcalc (1 / 4) (-1)).trans (by ring)
    · dsimp [fPG, φPGrad]; simp_rw [planarHarmonicPressGradBasis0_one]
      exact (hcalc (-1 / 4) (-1)).trans (by ring)
    · dsimp only [fPG, φPGrad]; rw [mixedMacroPressGradForce_def]; simp
    · dsimp only [fPG, φPGrad]; rw [mixedMacroPressGradForce_def]; simp
  have hfPG00 : fPG 0 0 = fun x ↦ x 0 / 4 := funext fun x ↦ (hmoments x).2.2.1
  have hfPG10 : fPG 1 0 = fun x ↦ -x 0 / 4 := funext fun x ↦ (hmoments x).2.2.2.1
  have hfPG01 : fPG 0 1 = 0 := funext fun x ↦ (hmoments x).2.2.2.2.1
  have hfPG11 : fPG 1 1 = 0 := funext fun x ↦ (hmoments x).2.2.2.2.2
  have hcp_lin : ∀ (a : ℝ) (x : Euc(2)), cPart (fun y : Euc(2) ↦ a * y 0) 0 x = a := fun a x ↦ by
    rw [TauCeti.PDE.coordPartial_def]
    have hf : HasFDerivAt (fun y : Euc(2) ↦ a * y 0)
        (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul a
    rw [hf.fderiv]
    simp
  have hdiv : ∀ x, ∑ n, cPart (fPG 0 n) n x = 1 / 4 ∧ ∑ n, cPart (fPG 1 n) n x = -1 / 4 := by
    intro x
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hfPG00, hfPG01, hfPG10, hfPG11]
    have h1 : (fun y : Euc(2) ↦ y 0 / 4) = fun y ↦ (1 / 4 : ℝ) * y 0 := by ext y; ring
    have h2 : (fun y : Euc(2) ↦ -y 0 / 4) = fun y ↦ (-1 / 4 : ℝ) * y 0 := by ext y; ring
    rw [h1, h2, hcp_lin (1 / 4) x, hcp_lin (-1 / 4) x]
    simp
  have hfPG_cd : ∀ i n, ContDiffOn ℝ 1 (fPG i n) (Ω : Set Euc(2)) := by
    intro i n
    rcases fin_two_cases_macro i with rfl | rfl <;> rcases fin_two_cases_macro n with rfl | rfl
    · rw [hfPG00]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 1)).div_const
        4).contDiffOn
    · rw [hfPG01]; exact contDiffOn_const
    · rw [hfPG10]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 1)).neg.div_const
        4).contDiffOn
    · rw [hfPG11]; exact contDiffOn_const
  have hex_q : ∃ q : 𝓓(Ω, ℝ),
      (∫ x in (Ω : Set Euc(2)),
        (fP 0 x * (q : Euc(2) → ℝ) x + ∑ n, fPG 0 n x * cPart (q : Euc(2) → ℝ) n x)) ≠
        ∫ x in (Ω : Set Euc(2)), fP 0 x * (q : Euc(2) → ℝ) x := by
    by_contra h_all
    push Not at h_all
    have h0_weak : ∀ q : 𝓓(Ω, ℝ),
        (∫ x in (Ω : Set Euc(2)), (-1 / 4 : ℝ) * (q : Euc(2) → ℝ) x) = 0 := by
      intro q
      have hq := h_all q
      have hfP_int : IntegrableOn (fun x ↦ fP 0 x * (q : Euc(2) → ℝ) x) (Ω : Set Euc(2)) := by
        have hc : Continuous (fP 0) := by
          have heq : fP 0 = fun x : Euc(2) ↦ x 0 / 2 := funext fun x ↦ (hmoments x).1
          rw [heq]
          exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).div_const 2
        exact ((q.integrable_smul
          (hc.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)).integrableOn).congr_fun
          (fun x _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm]) Ω.isOpen.measurableSet
      obtain ⟨hfg_int, _, hibp⟩ :=
        ibp_flux_family (ι := Unit) (g := fun _ n ↦ fPG 0 n) (fun _ n ↦ hfPG_cd 0 n) q
      have hfg_int0 : IntegrableOn
          (fun x ↦ ∑ n, fPG 0 n x * cPart (q : Euc(2) → ℝ) n x) (Ω : Set Euc(2)) := by
        simpa only [Fintype.sum_unique] using hfg_int
      rw [MeasureTheory.integral_add hfP_int hfg_int0] at hq
      have hfg_zero : (∫ x in (Ω : Set Euc(2)),
          ∑ n, fPG 0 n x * cPart (q : Euc(2) → ℝ) n x) = 0 := by linarith
      have hibp0 : (∫ x in (Ω : Set Euc(2)),
          ∑ n, fPG 0 n x * cPart (q : Euc(2) → ℝ) n x) =
          ∫ x in (Ω : Set Euc(2)), (-(∑ n, cPart (fPG 0 n) n x)) * (q : Euc(2) → ℝ) x := by
        simpa only [Fintype.sum_unique] using hibp
      have hibp' : (∫ x in (Ω : Set Euc(2)),
          ∑ n, fPG 0 n x * cPart (q : Euc(2) → ℝ) n x) =
          ∫ x in (Ω : Set Euc(2)), (-1 / 4 : ℝ) * (q : Euc(2) → ℝ) x := by
        refine hibp0.trans ?_
        refine MeasureTheory.setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
        rw [(hdiv x).1]
        ring
      exact hibp'.symm.trans hfg_zero
    have hzero := duBoisReymond_on_open (Ω := Ω) (F := fun _ ↦ (-1 / 4 : ℝ)) continuousOn_const
      h0_weak 0 ⟨by simp, by simp⟩
    norm_num at hzero
  have hop_eq : ∀ i x,
      mixedMacroPressureOp (N_c := 2) 0 0 βP 0 0 0 0 0 0 P 0 i x = P i x := by
    intro i x
    rw [mixedMacroPressureOp_def]
    simp [βP]
  have hsol : IsMixedMacroPressureSolOn (N_c := 2) 0 0 βP 0 0 0 0 0 fP fPG 0 P 0
      (Ω : Set Euc(2)) := by
    refine ⟨fun j ↦ ?_, fun _ _ _ _ ↦ by simpa using contDiffOn_const (c := (0 : ℝ)),
      fun _ _ _ _ ↦ by simpa using contDiffOn_const (c := (0 : ℝ)),
      fun _ _ _ ↦ by simpa using contDiffOn_const (c := (0 : ℝ)),
      fun _ _ _ ↦ by simpa using contDiffOn_const (c := (0 : ℝ)),
      hfPG_cd, fun i x _ ↦ ?_⟩
    · rcases fin_two_cases_macro j with rfl | rfl
      · exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 2)).div_const
          2).sub contDiff_const).contDiffOn
      · exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 2)).div_const
          2).add contDiff_const).contDiffOn
    · rw [hop_eq i x]
      rcases fin_two_cases_macro i with rfl | rfl
      · rw [(hmoments x).1, (hdiv x).1]
      · rw [(hmoments x).2.1, (hdiv x).2]; simp [P]; ring
  have hweak_sol : ∀ i (q : 𝓓(Ω, ℝ)),
      (∫ x in (Ω : Set Euc(2)),
        (((∑ j, βP j i x * P j x) - fP i x) * (q : Euc(2) → ℝ) x -
          ∑ n, fPG i n x * cPart (q : Euc(2) → ℝ) n x)) = 0 := by
    intro i q
    have hloc_all : ∀ i', LocallyIntegrableOn (fun x ↦ (∑ j, βP j i' x * P j x) - fP i' x)
        (Ω : Set Euc(2)) volume := fun i' ↦ by
      have hc : Continuous (fun x ↦ P i' x - fP i' x) := by
        rcases fin_two_cases_macro i' with rfl | rfl
        · have heq : (fun x ↦ P 0 x - fP 0 x) = fun _ ↦ (-1 / 4 : ℝ) := by
            ext x; rw [(hmoments x).1]; simp [P]; norm_num
          rw [heq]; exact continuous_const
        · have heq : (fun x ↦ P 1 x - fP 1 x) = fun _ ↦ (1 / 4 : ℝ) := by
            ext x; rw [(hmoments x).2.1]; simp [P]
          rw [heq]; exact continuous_const
      refine (hc.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet).congr ?_
      filter_upwards with x
      simp [βP]
    have hwts := (mixed_weak_to_strong_macro_eq (N_p := 2) (N_c := 2) (d := 2)
      0 0 βP 0 0 0 0 0 0 0 0 0 (Ω := Ω) (fP := fP) (fPG := fPG) (fV := 0)
      (V := 0) (P := P) (C := 0)
      (fun _ _ _ _ ↦ by simpa using contDiffOn_const (c := (0 : ℝ)))
      (fun _ _ _ _ ↦ by simpa using contDiffOn_const (c := (0 : ℝ)))
      (fun _ _ _ ↦ by simpa using contDiffOn_const (c := (0 : ℝ)))
      (fun _ _ _ ↦ by simpa using contDiffOn_const (c := (0 : ℝ)))
      hfPG_cd
      (fun i' ↦ (hloc_all i').congr (by filter_upwards with x; simp))).1 i q
    have hcongr_lhs : (∫ x in (Ω : Set Euc(2)),
        (((∑ j, βP j i x * P j x) - fP i x) * (q : Euc(2) → ℝ) x -
          ∑ n, fPG i n x * cPart (q : Euc(2) → ℝ) n x)) =
        ∫ x in (Ω : Set Euc(2)),
          ((mixedMacroPressureOp (N_c := 2) 0 0 βP 0 0 0 0 0 0 P 0 i x -
            (fP i x - ∑ n, cPart (fPG i n) n x)) * (q : Euc(2) → ℝ) x) := by
      refine (MeasureTheory.setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_).trans hwts
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      ring
    rw [hcongr_lhs]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [hsol.2.2.2.2.2.2 i x hx, sub_self, zero_mul]
  have hnot_om : ¬ IsMixedMacroPressureOmittedGradSolOn (N_c := 2) 0 0 βP 0 0 0 0 0 fP 0 P 0
      (Ω : Set Euc(2)) := by
    intro hom
    have hboth := (isMixedMacroPressureSolOn_and_omittedGrad_iff
      (N_c := 2) 0 0 βP 0 0 0 0 0).mp ⟨hsol, hom⟩
    have h0 := hboth.2 0 0 ⟨by simp, by simp⟩
    rw [(hdiv 0).1] at h0
    norm_num at h0
  exact ⟨⟨planarCubicHarmonic_pressAvg_witness.1, planarCubicHarmonic_pressGrad_witness.1⟩,
    hmoments, fun x _ ↦ hdiv x, hex_q, hweak_sol, hsol, hnot_om⟩

end MixedMacroscopicPDEs

end Papers.arxiv_2511_11874

end
