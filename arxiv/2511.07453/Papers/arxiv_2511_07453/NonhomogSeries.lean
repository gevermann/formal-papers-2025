module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Theoretical analysis of a two-dimensional bilayer
   convection-diffusion-reaction-source problem", arXiv:2511.07453 (v1),
   https://arxiv.org/abs/2511.07453, DOI: https://doi.org/10.1016/j.ijthermalsci.2025.110381.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2511_07453.ModalDuhamel
public import Papers.arxiv_2511_07453.SuperpositionSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Fourier Coefficient Recovery and Erratum 3 Counterexamples

Formalizes finite-sum and dominated infinite-series Fourier coefficient extraction (`\eqref{CI}`)
via bilayer Sturm-Liouville orthogonality, together with Erratum 3 counterexamples refuting the
uncoupled layer-wise source projections `\eqref{Gs1}`–`\eqref{Gs2}` and modal ODEs
`\eqref{solEDO}` in Section 3.3 of Umbricht, Rubio, and Tarzia (`arXiv:2511.07453v1`).

## Main declarations

* `Papers.arxiv_2511_07453.modalBilayerCoeff_eq_coeff_of_finset_sum`,
  `Papers.arxiv_2511_07453.modalInitCoeff_eq_coeff_of_finset_sum`,
  `Papers.arxiv_2511_07453.modalBilayerCoeff_eq_coeff_of_hasSum`,
  `Papers.arxiv_2511_07453.modalInitCoeff_eq_coeff_of_hasSum`: orthogonality coefficient
  extraction (`\eqref{CI}`) for finite sums and dominated infinite series.
* `Papers.arxiv_2511_07453.erratum_nonhomog_uncoupled_source_fails`,
  `Papers.arxiv_2511_07453.erratum_solEDO_interface_mismatch`: Erratum 3 counterexamples.

## Source correspondence & errata

- `Paper_GUDRDT_5NOV2025.tex`, Section 3.3 (`\label{SolNoHomegeneo2}`–`\label{CI}`, lines
  587–647).
- Erratum 3 (`Paper_GUDRDT_5NOV2025.tex:610-639`): the layer-wise projections
  `\eqref{Gs1}`–`\eqref{Gs2}` fail bilayer orthogonality
  (`erratum_nonhomog_uncoupled_source_fails`), and the resulting distinct temporal functions
  `\bar{A}_{n,p} ≠ \bar{B}_{n,p}` from `\eqref{solEDO}` violate the interface condition in
  `\eqref{Sist_w1}` (`erratum_solEDO_interface_mismatch`). The repaired formulation uses the single
  coupled modal source `modalSourceCoeff` in `modalTimeCoeff` (`\bar{A}_{n,p} = \bar{B}_{n,p}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter MeasureTheory Set
open scoped Interval intervalIntegral

/-! ### 1. Coefficient Extraction by Bilayer Orthogonality (`\eqref{CI}`) -/

private theorem double_integral_sep (a b wBar : ℝ) (f g u v : ℝ → ℝ) :
    (∫ x in a..b, ∫ y in (0 : ℝ)..wBar, (f x * u y) * (g x * v y)) =
      (∫ x in a..b, f x * g x) * (∫ y in (0 : ℝ)..wBar, u y * v y) := by
  have hrow : ∀ x : ℝ, (∫ y in (0 : ℝ)..wBar, (f x * u y) * (g x * v y)) =
      (f x * g x) * (∫ y in (0 : ℝ)..wBar, u y * v y) := fun x ↦ by
    rw [show (fun y ↦ (f x * u y) * (g x * v y)) = fun y ↦ (f x * g x) * (u y * v y)
        from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul]
  simp_rw [hrow, intervalIntegral.integral_mul_const]

private theorem double_integral_finset_sum_left {ι : Type*} (s : Finset ι)
    {a b wBar : ℝ} (hab : a ≤ b) (hw : 0 ≤ wBar)
    (f u : ι → ℝ → ℝ) (g v : ℝ → ℝ) (c : ι → ℝ)
    (hf : ∀ k ∈ s, ContinuousOn (f k) (Set.Icc a b))
    (hu : ∀ k ∈ s, ContinuousOn (u k) (Set.Icc 0 wBar))
    (hg : ContinuousOn g (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc 0 wBar)) :
    (∫ x in a..b, ∫ y in (0 : ℝ)..wBar, (∑ k ∈ s, c k * (f k x * u k y)) * (g x * v y)) =
      ∑ k ∈ s, c k * ((∫ x in a..b, f k x * g x) * (∫ y in (0 : ℝ)..wBar, u k y * v y)) := by
  have hint : ∀ k ∈ s, ∀ x : ℝ,
      IntervalIntegrable (fun y ↦ c k * ((f k x * u k y) * (g x * v y))) volume 0 wBar :=
    fun k hk x ↦ (((hu k hk).mul hv).const_mul (c k * (f k x * g x)) |>.congr fun y _ ↦ by
      simp only [Pi.mul_apply]; ring).intervalIntegrable_of_Icc hw
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..wBar, (∑ k ∈ s, c k * (f k x * u k y)) * (g x * v y)) =
      ∑ k ∈ s, c k * ((f k x * g x) * (∫ y in (0 : ℝ)..wBar, u k y * v y)) := fun x ↦ by
    rw [show (fun y ↦ (∑ k ∈ s, c k * (f k x * u k y)) * (g x * v y)) =
        fun y ↦ ∑ k ∈ s, c k * ((f k x * u k y) * (g x * v y)) from funext fun y ↦ by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring,
      intervalIntegral.integral_finsetSum fun k hk ↦ hint k hk x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun y ↦ c k * ((f k x * u k y) * (g x * v y))) =
        fun y ↦ (c k * (f k x * g x)) * (u k y * v y) from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul]; ring
  simp_rw [hinner]
  have hint_x : ∀ k ∈ s,
      IntervalIntegrable (fun x ↦ c k * ((f k x * g x) * ∫ y in (0 : ℝ)..wBar, u k y * v y))
        volume a b := fun k hk ↦
    ((((hf k hk).mul hg).const_mul (c k)).mul_const (∫ y in (0 : ℝ)..wBar, u k y * v y)
      |>.congr fun x _ ↦ by simp only [Pi.mul_apply]; ring).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_finsetSum hint_x]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

private theorem bilayerInner_finset_sum_left {ι : Type*} (s : Finset ι)
    (w1 x1Bar wBar : ℝ) (hx1 : 0 ≤ x1Bar) (hx2 : x1Bar ≤ 1) (hw : 0 ≤ wBar)
    (f1 f2 u1 u2 : ι → ℝ → ℝ) (g1 g2 v1 v2 : ℝ → ℝ) (c : ι → ℝ)
    (hf1 : ∀ k ∈ s, ContinuousOn (f1 k) (Set.Icc 0 x1Bar))
    (hf2 : ∀ k ∈ s, ContinuousOn (f2 k) (Set.Icc x1Bar 1))
    (hu1 : ∀ k ∈ s, ContinuousOn (u1 k) (Set.Icc 0 wBar))
    (hu2 : ∀ k ∈ s, ContinuousOn (u2 k) (Set.Icc 0 wBar))
    (hg1 : ContinuousOn g1 (Set.Icc 0 x1Bar)) (hg2 : ContinuousOn g2 (Set.Icc x1Bar 1))
    (hv1 : ContinuousOn v1 (Set.Icc 0 wBar)) (hv2 : ContinuousOn v2 (Set.Icc 0 wBar)) :
    bilayerInner w1 x1Bar wBar
      (fun x y ↦ ∑ k ∈ s, c k * (f1 k x * u1 k y)) (fun x y ↦ ∑ k ∈ s, c k * (f2 k x * u2 k y))
      (fun x y ↦ g1 x * v1 y) (fun x y ↦ g2 x * v2 y) =
      ∑ k ∈ s, c k * bilayerInner w1 x1Bar wBar (fun x y ↦ f1 k x * u1 k y)
        (fun x y ↦ f2 k x * u2 k y) (fun x y ↦ g1 x * v1 y) (fun x y ↦ g2 x * v2 y) := by
  rw [bilayerInner_apply, double_integral_finset_sum_left s hx1 hw f1 u1 g1 v1 c hf1 hu1 hg1 hv1,
    double_integral_finset_sum_left s hx2 hw f2 u2 g2 v2 c hf2 hu2 hg2 hv2,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [bilayerInner_separable]; ring

/-- **Finite-Sum Coefficient Recovery (`\eqref{CI}`)**: when `(F₁, F₂)` is a finite linear
combination of `bilayerInner`-orthogonal separated modes on `[0, x̄₁] × [0, w̄]` and
`[x̄₁, 1] × [0, w̄]`, `modalBilayerCoeff` recovers `c j` exactly. -/
theorem modalBilayerCoeff_eq_coeff_of_finset_sum {ι : Type*} (s : Finset ι)
    (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (f1 f2 u1 u2 : ι → ℝ → ℝ) (c : ι → ℝ) (F1 F2 : EuclideanSpace ℝ (Fin 2) → ℝ)
    {j : ι} (hj : j ∈ s)
    (hf1 : ∀ k ∈ s, ContinuousOn (f1 k) (Set.Icc 0 d.x1Bar))
    (hf2 : ∀ k ∈ s, ContinuousOn (f2 k) (Set.Icc d.x1Bar 1))
    (hu1 : ∀ k ∈ s, ContinuousOn (u1 k) (Set.Icc 0 d.wBar))
    (hu2 : ∀ k ∈ s, ContinuousOn (u2 k) (Set.Icc 0 d.wBar))
    (horth : ∀ k ∈ s, k ≠ j → bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 k x * u1 k y) (fun x y ↦ f2 k x * u2 k y)
      (fun x y ↦ f1 j x * u1 j y) (fun x y ↦ f2 j x * u2 j y) = 0)
    (hnorm : 0 < modalNormSq d sp (f1 j) (f2 j) (u1 j) (u2 j))
    (hF1 : ∀ x ∈ Set.Icc 0 d.x1Bar, ∀ y ∈ Set.Icc 0 d.wBar,
      F1 (pt x y) = ∑ k ∈ s, c k * (f1 k x * u1 k y))
    (hF2 : ∀ x ∈ Set.Icc d.x1Bar 1, ∀ y ∈ Set.Icc 0 d.wBar,
      F2 (pt x y) = ∑ k ∈ s, c k * (f2 k x * u2 k y)) :
    modalBilayerCoeff d sp F1 F2 (f1 j) (f2 j) (u1 j) (u2 j) = c j := by
  classical
  have hc1 : (∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar, F1 (pt x y) * (f1 j x * u1 j y)) =
      ∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar,
        (∑ k ∈ s, c k * (f1 k x * u1 k y)) * (f1 j x * u1 j y) :=
    intervalIntegral.integral_congr fun x hx ↦ intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le d.x1Bar_pos.le] at hx; rw [Set.uIcc_of_le d.wBar_pos.le] at hy
      rw [hF1 x hx y hy]
  have hc2 : (∫ x in d.x1Bar..1, ∫ y in (0 : ℝ)..d.wBar, F2 (pt x y) * (f2 j x * u2 j y)) =
      ∫ x in d.x1Bar..1, ∫ y in (0 : ℝ)..d.wBar,
        (∑ k ∈ s, c k * (f2 k x * u2 k y)) * (f2 j x * u2 j y) :=
    intervalIntegral.integral_congr fun x hx ↦ intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le d.x1Bar_lt_one.le] at hx; rw [Set.uIcc_of_le d.wBar_pos.le] at hy
      rw [hF2 x hx y hy]
  rw [modalBilayerCoeff_apply, bilayerInner_apply, hc1, hc2, ← bilayerInner_apply,
    bilayerInner_finset_sum_left s (bilayerWeight d sp) d.x1Bar d.wBar
      d.x1Bar_pos.le d.x1Bar_lt_one.le d.wBar_pos.le f1 f2 u1 u2 (f1 j) (f2 j) (u1 j) (u2 j) c
      hf1 hf2 hu1 hu2 (hf1 j hj) (hf2 j hj) (hu1 j hj) (hu2 j hj),
    Finset.sum_eq_single j (fun k hk hne ↦ by rw [horth k hk hne, mul_zero])
      (fun hnot ↦ absurd hj hnot), ← modalNormSq_apply]
  exact mul_div_cancel_right₀ _ hnorm.ne'

/-- Finite-sum initial-condition coefficient recovery `modalInitCoeff = c j` (`\eqref{CI}`). -/
theorem modalInitCoeff_eq_coeff_of_finset_sum {ι : Type*} (s : Finset ι)
    (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (f1 f2 u1 u2 : ι → ℝ → ℝ) (c : ι → ℝ) (Theta10 Theta20 : EuclideanSpace ℝ (Fin 2) → ℝ)
    {j : ι} (hj : j ∈ s)
    (hf1 : ∀ k ∈ s, ContinuousOn (f1 k) (Set.Icc 0 d.x1Bar))
    (hf2 : ∀ k ∈ s, ContinuousOn (f2 k) (Set.Icc d.x1Bar 1))
    (hu1 : ∀ k ∈ s, ContinuousOn (u1 k) (Set.Icc 0 d.wBar))
    (hu2 : ∀ k ∈ s, ContinuousOn (u2 k) (Set.Icc 0 d.wBar))
    (horth : ∀ k ∈ s, k ≠ j → bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 k x * u1 k y) (fun x y ↦ f2 k x * u2 k y)
      (fun x y ↦ f1 j x * u1 j y) (fun x y ↦ f2 j x * u2 j y) = 0)
    (hnorm : 0 < modalNormSq d sp (f1 j) (f2 j) (u1 j) (u2 j))
    (h1 : ∀ x ∈ Set.Icc 0 d.x1Bar, ∀ y ∈ Set.Icc 0 d.wBar,
      Theta10 (pt x y) = ∑ k ∈ s, c k * (f1 k x * u1 k y))
    (h2 : ∀ x ∈ Set.Icc d.x1Bar 1, ∀ y ∈ Set.Icc 0 d.wBar,
      Theta20 (pt x y) = ∑ k ∈ s, c k * (f2 k x * u2 k y)) :
    modalInitCoeff d sp Theta10 Theta20 (f1 j) (f2 j) (u1 j) (u2 j) = c j := by
  rw [modalInitCoeff_apply]
  exact modalBilayerCoeff_eq_coeff_of_finset_sum s d sp f1 f2 u1 u2 c Theta10 Theta20 hj
    hf1 hf2 hu1 hu2 horth hnorm h1 h2

private theorem continuousOn_abs_bdd {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ C ≥ 0, ∀ x ∈ Set.Icc a b, |f x| ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf.norm
  exact ⟨max M 0, le_max_right M 0, fun x hx ↦
    (by simpa only [Real.norm_eq_abs] using hM (Set.mem_image_of_mem _ hx) : |f x| ≤ M).trans
      (le_max_left M 0)⟩

private theorem hasSum_double_integral_of_dominated {ι : Type*} [Countable ι]
    {a b wBar : ℝ} (hab : a ≤ b) (hw : 0 ≤ wBar)
    {f u : ι → ℝ → ℝ} {g v : ℝ → ℝ} {c : ι → ℝ} {F : ℝ → ℝ → ℝ} {M : ι → ℝ}
    (hf : ∀ k, ContinuousOn (f k) (Set.Icc a b)) (hu : ∀ k, ContinuousOn (u k) (Set.Icc 0 wBar))
    (hg : ContinuousOn g (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc 0 wBar))
    (hF : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc 0 wBar,
      HasSum (fun k ↦ c k * (f k x * u k y)) (F x y))
    (hM_sum : Summable M)
    (hM : ∀ k, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc 0 wBar, |c k * (f k x * u k y)| ≤ M k) :
    HasSum (fun k ↦ c k * ((∫ x in a..b, f k x * g x) * (∫ y in (0 : ℝ)..wBar, u k y * v y)))
      (∫ x in a..b, ∫ y in (0 : ℝ)..wBar, F x y * (g x * v y)) := by
  obtain ⟨Cg, hCg0, hCg⟩ := continuousOn_abs_bdd hg
  obtain ⟨Cv, _, hCv⟩ := continuousOn_abs_bdd hv
  have huoc_ab : Ι a b ⊆ Set.Icc a b := by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self
  have huoc_w : Ι (0 : ℝ) wBar ⊆ Set.Icc 0 wBar := by
    rw [Set.uIoc_of_le hw]; exact Set.Ioc_subset_Icc_self
  have hM0 : ∀ k, 0 ≤ M k := fun k ↦
    (abs_nonneg _).trans (hM k a (Set.left_mem_Icc.mpr hab) 0 (Set.left_mem_Icc.mpr hw))
  have hpt : ∀ k, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc 0 wBar,
      ‖(c k * (f k x * u k y)) * (g x * v y)‖ ≤ M k * (Cg * Cv) := fun k x hx y hy ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM k x hx y hy)
      (by rw [abs_mul]; exact mul_le_mul (hCg x hx) (hCv y hy) (abs_nonneg _) hCg0)
      (abs_nonneg _) (hM0 k)
  have hinner : ∀ x ∈ Set.Icc a b, HasSum
      (fun k ↦ ∫ y in (0 : ℝ)..wBar, (c k * (f k x * u k y)) * (g x * v y))
      (∫ y in (0 : ℝ)..wBar, F x y * (g x * v y)) := fun x hx ↦
    intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ ↦ M k * (Cg * Cv))
      (fun k ↦ ((((hu k).mul hv).const_mul (c k * (f k x * g x))).congr fun y _ ↦ by
        simp only [Pi.mul_apply]; ring).mono huoc_w |>.aestronglyMeasurable measurableSet_uIoc)
      (fun k ↦ ae_of_all _ fun y hy ↦ hpt k x hx y (huoc_w hy))
      (ae_of_all _ fun _ _ ↦ hM_sum.mul_right (Cg * Cv)) intervalIntegrable_const
      (ae_of_all _ fun y hy ↦ (hF x hx y (huoc_w hy)).mul_right (g x * v y))
  have hrow : ∀ k x, (∫ y in (0 : ℝ)..wBar, (c k * (f k x * u k y)) * (g x * v y)) =
      c k * ((f k x * g x) * ∫ y in (0 : ℝ)..wBar, u k y * v y) := fun k x ↦ by
    rw [show (fun y ↦ (c k * (f k x * u k y)) * (g x * v y)) =
        fun y ↦ (c k * (f k x * g x)) * (u k y * v y) from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul]; ring
  have hw_abs : ∀ k, (M k * (Cg * Cv)) * wBar = (M k * (Cg * Cv)) * |wBar - 0| := fun k ↦ by
    rw [sub_zero, abs_of_nonneg hw]
  have houter : HasSum
      (fun k ↦ ∫ x in a..b, ∫ y in (0 : ℝ)..wBar, (c k * (f k x * u k y)) * (g x * v y))
      (∫ x in a..b, ∫ y in (0 : ℝ)..wBar, F x y * (g x * v y)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ ↦ (M k * (Cg * Cv)) * wBar)
      (fun k ↦ by
        simp_rw [hrow]
        exact ((((hf k).mul hg).mul_const _).const_mul (c k)).mono huoc_ab
          |>.aestronglyMeasurable measurableSet_uIoc)
      (fun k ↦ ae_of_all _ fun x hx ↦ by
        rw [hw_abs k]
        exact intervalIntegral.norm_integral_le_of_norm_le_const_ae
          (ae_of_all _ fun y hy ↦ hpt k x (huoc_ab hx) y (huoc_w hy)))
      (ae_of_all _ fun _ _ ↦ (hM_sum.mul_right (Cg * Cv)).mul_right wBar) intervalIntegrable_const
      (ae_of_all _ fun x hx ↦ hinner x (huoc_ab hx))
  refine houter.congr_fun fun k ↦ ?_
  simp_rw [hrow, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- **Infinite-Series Coefficient Recovery (`\eqref{CI}`)**: when `(F₁, F₂)` expands as a
dominated convergent series of `bilayerInner`-orthogonal separated modes on `[0, x̄₁] × [0, w̄]` and
`[x̄₁, 1] × [0, w̄]`, `modalBilayerCoeff` recovers `c j` identically. -/
theorem modalBilayerCoeff_eq_coeff_of_hasSum {ι : Type*} [Countable ι]
    (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (f1 f2 u1 u2 : ι → ℝ → ℝ) (c : ι → ℝ) (F1 F2 : EuclideanSpace ℝ (Fin 2) → ℝ) (j : ι)
    (hf1 : ∀ k, ContinuousOn (f1 k) (Set.Icc 0 d.x1Bar))
    (hf2 : ∀ k, ContinuousOn (f2 k) (Set.Icc d.x1Bar 1))
    (hu1 : ∀ k, ContinuousOn (u1 k) (Set.Icc 0 d.wBar))
    (hu2 : ∀ k, ContinuousOn (u2 k) (Set.Icc 0 d.wBar))
    (horth : ∀ k, k ≠ j → bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 k x * u1 k y) (fun x y ↦ f2 k x * u2 k y)
      (fun x y ↦ f1 j x * u1 j y) (fun x y ↦ f2 j x * u2 j y) = 0)
    (hnorm : 0 < modalNormSq d sp (f1 j) (f2 j) (u1 j) (u2 j))
    (hF1 : ∀ x ∈ Set.Icc 0 d.x1Bar, ∀ y ∈ Set.Icc 0 d.wBar,
      HasSum (fun k ↦ c k * (f1 k x * u1 k y)) (F1 (pt x y)))
    (hF2 : ∀ x ∈ Set.Icc d.x1Bar 1, ∀ y ∈ Set.Icc 0 d.wBar,
      HasSum (fun k ↦ c k * (f2 k x * u2 k y)) (F2 (pt x y)))
    {M1 M2 : ι → ℝ} (hM1_sum : Summable M1) (hM2_sum : Summable M2)
    (hM1 : ∀ k, ∀ x ∈ Set.Icc 0 d.x1Bar, ∀ y ∈ Set.Icc 0 d.wBar,
      |c k * (f1 k x * u1 k y)| ≤ M1 k)
    (hM2 : ∀ k, ∀ x ∈ Set.Icc d.x1Bar 1, ∀ y ∈ Set.Icc 0 d.wBar,
      |c k * (f2 k x * u2 k y)| ≤ M2 k) :
    modalBilayerCoeff d sp F1 F2 (f1 j) (f2 j) (u1 j) (u2 j) = c j := by
  have hs1 := hasSum_double_integral_of_dominated d.x1Bar_pos.le d.wBar_pos.le
    hf1 hu1 (hf1 j) (hu1 j) (fun x hx y hy ↦ hF1 x hx y hy) hM1_sum hM1
  have hs2 := hasSum_double_integral_of_dominated d.x1Bar_lt_one.le d.wBar_pos.le
    hf2 hu2 (hf2 j) (hu2 j) (fun x hx y hy ↦ hF2 x hx y hy) hM2_sum hM2
  have hs_all : HasSum (fun k ↦ c k * bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 k x * u1 k y) (fun x y ↦ f2 k x * u2 k y)
      (fun x y ↦ f1 j x * u1 j y) (fun x y ↦ f2 j x * u2 j y))
      (bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar (fun x y ↦ F1 (pt x y))
        (fun x y ↦ F2 (pt x y)) (fun x y ↦ f1 j x * u1 j y) (fun x y ↦ f2 j x * u2 j y)) := by
    rw [bilayerInner_apply]
    exact ((hs1.mul_left (bilayerWeight d sp)).add hs2).congr_fun fun k ↦ by
      rw [bilayerInner_separable]; ring
  have hsingle : HasSum (fun k ↦ c k * bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 k x * u1 k y) (fun x y ↦ f2 k x * u2 k y)
      (fun x y ↦ f1 j x * u1 j y) (fun x y ↦ f2 j x * u2 j y))
      (c j * modalNormSq d sp (f1 j) (f2 j) (u1 j) (u2 j)) := by
    rw [modalNormSq_apply]
    exact hasSum_single j fun k hne ↦ by rw [horth k hne, mul_zero]
  rw [modalBilayerCoeff_apply, hs_all.unique hsingle]
  exact mul_div_cancel_right₀ _ hnorm.ne'

/-- Infinite-series initial-condition coefficient recovery `modalInitCoeff = c j` (`\eqref{CI}`).
-/
theorem modalInitCoeff_eq_coeff_of_hasSum {ι : Type*} [Countable ι]
    (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (f1 f2 u1 u2 : ι → ℝ → ℝ) (c : ι → ℝ) (Theta10 Theta20 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (j : ι)
    (hf1 : ∀ k, ContinuousOn (f1 k) (Set.Icc 0 d.x1Bar))
    (hf2 : ∀ k, ContinuousOn (f2 k) (Set.Icc d.x1Bar 1))
    (hu1 : ∀ k, ContinuousOn (u1 k) (Set.Icc 0 d.wBar))
    (hu2 : ∀ k, ContinuousOn (u2 k) (Set.Icc 0 d.wBar))
    (horth : ∀ k, k ≠ j → bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 k x * u1 k y) (fun x y ↦ f2 k x * u2 k y)
      (fun x y ↦ f1 j x * u1 j y) (fun x y ↦ f2 j x * u2 j y) = 0)
    (hnorm : 0 < modalNormSq d sp (f1 j) (f2 j) (u1 j) (u2 j))
    (h1 : ∀ x ∈ Set.Icc 0 d.x1Bar, ∀ y ∈ Set.Icc 0 d.wBar,
      HasSum (fun k ↦ c k * (f1 k x * u1 k y)) (Theta10 (pt x y)))
    (h2 : ∀ x ∈ Set.Icc d.x1Bar 1, ∀ y ∈ Set.Icc 0 d.wBar,
      HasSum (fun k ↦ c k * (f2 k x * u2 k y)) (Theta20 (pt x y)))
    {M1 M2 : ι → ℝ} (hM1_sum : Summable M1) (hM2_sum : Summable M2)
    (hM1 : ∀ k, ∀ x ∈ Set.Icc 0 d.x1Bar, ∀ y ∈ Set.Icc 0 d.wBar,
      |c k * (f1 k x * u1 k y)| ≤ M1 k)
    (hM2 : ∀ k, ∀ x ∈ Set.Icc d.x1Bar 1, ∀ y ∈ Set.Icc 0 d.wBar,
      |c k * (f2 k x * u2 k y)| ≤ M2 k) :
    modalInitCoeff d sp Theta10 Theta20 (f1 j) (f2 j) (u1 j) (u2 j) = c j := by
  rw [modalInitCoeff_apply]
  exact modalBilayerCoeff_eq_coeff_of_hasSum d sp f1 f2 u1 u2 c Theta10 Theta20 j
    hf1 hf2 hu1 hu2 horth hnorm h1 h2 hM1_sum hM2_sum hM1 hM2

/-! ### 2. Erratum 3 Counterexamples (`\eqref{Gs1}`–`\eqref{solEDO}`) -/

private theorem integral_cos_two_pi_mul_cos_pi_half :
    ∫ x in (0 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * x) * Real.cos (Real.pi * x) =
      1 / (3 * Real.pi) := by
  let F : ℝ → ℝ := fun x ↦
    Real.sin (3 * Real.pi * x) / (6 * Real.pi) + Real.sin (Real.pi * x) / (2 * Real.pi)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
      HasDerivAt F (Real.cos (2 * Real.pi * x) * Real.cos (Real.pi * x)) x := fun x _ ↦ by
    have h1 := ((hasDerivAt_id' x).const_mul (3 * Real.pi)).sin.div_const (6 * Real.pi)
    have h2 := ((hasDerivAt_id' x).const_mul Real.pi).sin.div_const (2 * Real.pi)
    refine (h1.add h2).congr_deriv ?_
    have hadd := Real.cos_add (2 * Real.pi * x) (Real.pi * x)
    have hsub := Real.cos_sub (2 * Real.pi * x) (Real.pi * x)
    rw [show 2 * Real.pi * x + Real.pi * x = 3 * Real.pi * x by ring] at hadd
    rw [show 2 * Real.pi * x - Real.pi * x = Real.pi * x by ring] at hsub
    have hcos_id : Real.cos (3 * Real.pi * x) + Real.cos (Real.pi * x) =
        2 * (Real.cos (2 * Real.pi * x) * Real.cos (Real.pi * x)) := by linarith
    trans (Real.cos (3 * Real.pi * x) + Real.cos (Real.pi * x)) / 2
    · field_simp [Real.pi_ne_zero]; ring
    · rw [hcos_id]; ring
  have hint : IntervalIntegrable
      (fun x ↦ Real.cos (2 * Real.pi * x) * Real.cos (Real.pi * x)) volume 0 (1 / 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin3 : Real.sin (3 * Real.pi * (1 / 2 : ℝ)) = -1 := by
    rw [show 3 * Real.pi * (1 / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hsin1 : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  dsimp only [F]; rw [hsin3, hsin1]
  simp only [mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
  field_simp [Real.pi_ne_zero]; ring

private lemma integral_sq_pos_of_zero {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) (hf0 : f 0 ≠ 0) : 0 < ∫ x in (0 : ℝ)..b, f x * f x :=
  intervalIntegral.integral_pos hb (hf.mul hf) (fun _ _ ↦ mul_self_nonneg _)
    ⟨0, left_mem_Icc.2 hb.le, mul_self_pos.mpr hf0⟩

private def ceGeom : BilayerGeometry := ⟨1 / 2, 1, 1, by norm_num, by norm_num, by norm_num⟩

private def ceLayer : ThermalLayer :=
  ⟨1, 1, 1, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def ceBC : BilayerConvection := ⟨0, 0, 0, 0, 0⟩

private lemma ce_props :
    let d := mkDimlessCoefficients ceGeom ceLayer ceLayer ceBC
    let sp := mkShiftedCoefficients d
    let si := mkScaledInterface sp 1
    d.x1Bar = 1 / 2 ∧ d.wBar = 1 ∧ d.alphaBar = 1 ∧ d.pe1 = 0 ∧ d.pe2 = 0 ∧
      sp.psi1 = 0 ∧ sp.psi2 = 0 ∧ sp.biABar = 0 ∧ sp.biBBar = 0 ∧
      sp.bi10Bar = 0 ∧ sp.bi1wBar = 0 ∧ sp.phi = 1 ∧ sp.mu = 0 ∧ sp.eta = 0 ∧
      sp.varphi = 1 ∧ si.phiBar = 1 ∧ si.muBar = 0 ∧ si.etaBar = 0 ∧ si.varphiBar = 1 ∧
      bilayerWeight d sp = 1 ∧ hasCompatibleLateralBiot d := by
  intro d sp si
  have hx1 : d.x1Bar = 1 / 2 := by simp [d, mkDimlessCoefficients_x1Bar, ceGeom]
  have hw : d.wBar = 1 := by simp [d, mkDimlessCoefficients_wBar, ceGeom]
  have ha : d.alphaBar = 1 := by simp [d, mkDimlessCoefficients_alphaBar, ceLayer]
  have hk : d.kappaBar = 1 := by simp [d, mkDimlessCoefficients_kappaBar, ceLayer]
  have hr : d.rBar = 0 := by simp [d, mkDimlessCoefficients_rBar, ceBC]
  have hpe1 : d.pe1 = 0 := by simp [d, mkDimlessCoefficients_pe1, ceLayer]
  have hpe2 : d.pe2 = 0 := by simp [d, mkDimlessCoefficients_pe2, ceLayer]
  have hnu1 : d.nu1Bar = 0 := by simp [d, mkDimlessCoefficients_nu1Bar, ceLayer]
  have hnu2 : d.nu2Bar = 0 := by simp [d, mkDimlessCoefficients_nu2Bar, ceLayer]
  have hbiA0 : d.biA = 0 := by simp [d, mkDimlessCoefficients_biA, ceBC]
  have hbiB0 : d.biB = 0 := by simp [d, mkDimlessCoefficients_biB, ceBC]
  have hbi10 : d.bi1 = 0 := by simp [d, mkDimlessCoefficients_bi1, ceBC]
  have hc1 : sp.chi1 = 0 := by rw [mkShiftedCoefficients_chi1, hpe1, smul_zero]
  have hc2 : sp.chi2 = 0 := by rw [mkShiftedCoefficients_chi2, hpe2, smul_zero]
  have hpsi1 : sp.psi1 = 0 := by rw [mkShiftedCoefficients_psi1, hc1, hnu1]; norm_num
  have hpsi2 : sp.psi2 = 0 := by rw [mkShiftedCoefficients_psi2, hc2, hnu2]; norm_num
  have hbiA : sp.biABar = 0 := by
    rw [mkShiftedCoefficients_biABar, hc1, DimlessCoefficients.biAStar_eq, hpe1, hbiA0]; simp
  have hbiB : sp.biBBar = 0 := by
    rw [mkShiftedCoefficients_biBBar, hc2, DimlessCoefficients.biBStar_eq, hpe2, hbiB0]; simp
  have hbi10' : sp.bi10Bar = 0 := by
    rw [mkShiftedCoefficients_bi10Bar, hc1, DimlessCoefficients.bi10Star_eq, hpe1, hbi10]; simp
  have hbi1w : sp.bi1wBar = 0 := by
    rw [mkShiftedCoefficients_bi1wBar, hc1, DimlessCoefficients.bi1wStar_eq, hpe1, hbi10]; simp
  have hxi : sp.xi = 1 := by rw [mkShiftedCoefficients_xi, hc1, hc2]; simp
  have hphi : sp.phi = 1 := by
    rw [mkShiftedCoefficients_phi, mkShiftedCoefficients_delta, hr, hc1, hxi]; simp
  have hmu : sp.mu = 0 := by rw [mkShiftedCoefficients_mu, hr, zero_mul]
  have heta : sp.eta = 0 := by
    rw [mkShiftedCoefficients_eta, DimlessCoefficients.gamma_eq, hpe1, hpe2, hc1, hc2]; simp
  have hvarphi : sp.varphi = 1 := by
    rw [mkShiftedCoefficients_varphi, hxi, DimlessCoefficients.sigma_eq, hk, hr, hc2]; simp
  refine ⟨hx1, hw, ha, hpe1, hpe2, hpsi1, hpsi2, hbiA, hbiB, hbi10', hbi1w, hphi, hmu, heta,
    hvarphi, by simp [si, mkScaledInterface_phiBar, hphi],
    by simp [si, mkScaledInterface_muBar, hmu],
    by simp [si, mkScaledInterface_etaBar, heta],
    by simp [si, mkScaledInterface_varphiBar, hvarphi],
    by rw [bilayerWeight_apply, hphi, hvarphi, heta, hmu, ha]; norm_num,
    by rw [hasCompatibleLateralBiot_def]
       simp [d, mkDimlessCoefficients_bi1, mkDimlessCoefficients_bi2, ceBC]⟩

private lemma ce_ab_lon (n : ℕ) (hn : n ≠ 0) :
    let d := mkDimlessCoefficients ceGeom ceLayer ceLayer ceBC
    let sp := mkShiftedCoefficients d
    let si := mkScaledInterface sp 1
    let w := (n : ℝ) * Real.pi
    let j1 := interfaceValJ1 si sp.biABar w d.x1Bar
    let j2 := interfaceFluxJ2 si sp.biABar w d.x1Bar
    a2Coeff w d.x1Bar j1 j2 = 1 ∧ b2Coeff w d.x1Bar j1 j2 = 0 ∧
      longitudinalEigenEq sp.biBBar w 1 0 = 0 := by
  intro d sp si w j1 j2
  obtain ⟨_, _, _, _, _, _, _, hbiA, hbiB, _, _, _, _, _, _, hsi1, hsi2, hsi3, hsi4, _, _⟩ :=
    ce_props
  have hw0 : w ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [j1, j2]
    rw [a2Coeff_apply, interfaceValJ1_apply, interfaceFluxJ2_apply, f1Mode_apply, hbiA,
      hsi1, hsi2, hsi3, hsi4]
    simp only [zero_div, zero_mul, add_zero, one_mul, zero_add, zero_sub]
    rw [mul_neg, sub_neg_eq_add, ← mul_assoc, div_mul_cancel₀ _ hw0, ← sq, ← sq,
      Real.cos_sq_add_sin_sq]
  · dsimp only [j1, j2]
    rw [b2Coeff_apply, interfaceValJ1_apply, interfaceFluxJ2_apply, f1Mode_apply, hbiA,
      hsi1, hsi2, hsi3, hsi4]
    field_simp [hw0]; ring
  · rw [longitudinalEigenEq_apply, hbiB]; simp [w, Real.sin_nat_mul_pi]

private lemma ce_omega {k : ℕ} {lam : ℝ}
    (hlam : lam ^ 2 = ((k : ℝ) ^ 2 + 1) * Real.pi ^ 2) :
    let d := mkDimlessCoefficients ceGeom ceLayer ceLayer ceBC
    let sp := mkShiftedCoefficients d
    omega1 d sp lam Real.pi = (k : ℝ) * Real.pi ∧
      omega2 sp lam Real.pi = (k : ℝ) * Real.pi := by
  intro d sp
  obtain ⟨_, _, ha, _, _, hpsi1, hpsi2, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := ce_props
  have hk : 0 ≤ (k : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le
  rw [omega1_apply, omega2_apply, ha, hpsi1, hpsi2, hlam,
    show (((k : ℝ) ^ 2 + 1) * Real.pi ^ 2 + 0) / 1 - Real.pi ^ 2 =
      ((k : ℝ) * Real.pi) ^ 2 by ring,
    show ((k : ℝ) ^ 2 + 1) * Real.pi ^ 2 + 0 - Real.pi ^ 2 =
      ((k : ℝ) * Real.pi) ^ 2 by ring, Real.sqrt_sq hk]
  exact ⟨rfl, rfl⟩

/-- **Erratum 3a Counterexample (`\eqref{Gs1}`–`\eqref{Gs2}`)**: on genuine physical parameters
(`x₁ = 1/2`, `x₂ = 1`, `w = 1`, `α₁ = α₂ = κ₁ = κ₂ = 1`, `β = 0`, `R = 0`, `h = 0`), there exist
two distinct compatible longitudinal eigenmodes `(lam₁, ε)` and `(lam₂, ε)` whose bilayer inner
product vanishes (`modalSourceCoeff = 0` for a pure mode-2 source), while the paper's uncoupled
layer-1 projection `paperSourceCoeff1` assigns a nonzero mode-1 source component
(`4 / (3π)`). -/
theorem erratum_nonhomog_uncoupled_source_fails :
    ∃ (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection)
      (eps lam1 lam2 : ℝ),
      let d := mkDimlessCoefficients g L1 L2 bc
      let sp := mkShiftedCoefficients d
      let si := mkScaledInterface sp 1
      let w1_1 := omega1 d sp lam1 eps; let w2_1 := omega2 sp lam1 eps
      let w1_2 := omega1 d sp lam2 eps; let w2_2 := omega2 sp lam2 eps
      let j1_1 := interfaceValJ1 si sp.biABar w1_1 d.x1Bar
      let j2_1 := interfaceFluxJ2 si sp.biABar w1_1 d.x1Bar
      let j1_2 := interfaceValJ1 si sp.biABar w1_2 d.x1Bar
      let j2_2 := interfaceFluxJ2 si sp.biABar w1_2 d.x1Bar
      let f1_1 := f1Mode sp.biABar w1_1
      let f2_1 := f2Mode (a2Coeff w2_1 d.x1Bar j1_1 j2_1) (b2Coeff w2_1 d.x1Bar j1_1 j2_1) w2_1
      let f1_2 := f1Mode sp.biABar w1_2
      let f2_2 := f2Mode (a2Coeff w2_2 d.x1Bar j1_2 j2_2) (b2Coeff w2_2 d.x1Bar j1_2 j2_2) w2_2
      let u := uMode sp.bi10Bar eps
      let sHat1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ f1_2 (q.1 0) * u (q.1 1)
      let sHat2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ f2_2 (q.1 0) * u (q.1 1)
      0 < eps ∧ 0 < lam1 ∧ 0 < lam2 ∧ lam1 ^ 2 ≠ lam2 ^ 2 ∧
      0 < (lam1 ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 ∧ 0 < lam1 ^ 2 + sp.psi2 - eps ^ 2 ∧
      0 < (lam2 ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 ∧ 0 < lam2 ^ 2 + sp.psi2 - eps ^ 2 ∧
      d.pe1 1 = d.alphaBar * d.pe2 1 ∧ hasCompatibleLateralBiot d ∧
      0 < 1 + bc.R * L1.beta 0 / L1.alpha ∧
      0 ≤ bc.hA ∧ 0 ≤ bc.hB ∧ 0 ≤ bc.h1 ∧ 0 ≤ bc.h2 ∧ 0 ≤ bc.R ∧
      lateralEigenEq sp.bi10Bar sp.bi1wBar d.wBar eps = 0 ∧
      longitudinalEigenEq sp.biBBar w2_1 (a2Coeff w2_1 d.x1Bar j1_1 j2_1)
        (b2Coeff w2_1 d.x1Bar j1_1 j2_1) = 0 ∧
      longitudinalEigenEq sp.biBBar w2_2 (a2Coeff w2_2 d.x1Bar j1_2 j2_2)
        (b2Coeff w2_2 d.x1Bar j1_2 j2_2) = 0 ∧
      modalSourceCoeff d sp sHat1 sHat2 f1_1 f2_1 u u 1 = 0 ∧
      paperSourceCoeff1 d.x1Bar d.wBar sHat1 f1_1 u 1 ≠ 0 := by
  let eps := Real.pi; let lam1 := Real.sqrt 2 * Real.pi; let lam2 := Real.sqrt 5 * Real.pi
  refine ⟨ceGeom, ceLayer, ceLayer, ceBC, eps, lam1, lam2, ?_⟩
  obtain ⟨hx1, hw, ha, hpe1, hpe2, hpsi1, hpsi2, hbiA, _, hbi10, hbi1w,
    _, _, _, _, _, _, _, _, _, hcomp⟩ := ce_props
  dsimp only
  set d := mkDimlessCoefficients ceGeom ceLayer ceLayer ceBC
  set sp := mkShiftedCoefficients d
  set si := mkScaledInterface sp 1
  set w1_1 := omega1 d sp lam1 eps; set w2_1 := omega2 sp lam1 eps
  set w1_2 := omega1 d sp lam2 eps; set w2_2 := omega2 sp lam2 eps
  set j1_1 := interfaceValJ1 si sp.biABar w1_1 d.x1Bar
  set j2_1 := interfaceFluxJ2 si sp.biABar w1_1 d.x1Bar
  set j1_2 := interfaceValJ1 si sp.biABar w1_2 d.x1Bar
  set j2_2 := interfaceFluxJ2 si sp.biABar w1_2 d.x1Bar
  set f1_1 := f1Mode sp.biABar w1_1
  set f2_1 := f2Mode (a2Coeff w2_1 d.x1Bar j1_1 j2_1) (b2Coeff w2_1 d.x1Bar j1_1 j2_1) w2_1
  set f1_2 := f1Mode sp.biABar w1_2
  set f2_2 := f2Mode (a2Coeff w2_2 d.x1Bar j1_2 j2_2) (b2Coeff w2_2 d.x1Bar j1_2 j2_2) w2_2
  set u := uMode sp.bi10Bar eps
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi
  have hlam1_pos : 0 < lam1 := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hpi
  have hlam2_pos : 0 < lam2 := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hpi
  have hlam1_sq : lam1 ^ 2 = 2 * Real.pi ^ 2 := by
    dsimp only [lam1]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hlam2_sq : lam2 ^ 2 = 5 * Real.pi ^ 2 := by
    dsimp only [lam2]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have ho1 := ce_omega (k := 1) (by rw [hlam1_sq]; norm_num)
  have ho2 := ce_omega (k := 2) (by rw [hlam2_sq]; norm_num)
  have hw1_1 : w1_1 = (1 : ℕ) * Real.pi := ho1.1
  have hw2_1 : w2_1 = (1 : ℕ) * Real.pi := ho1.2
  have hw1_2 : w1_2 = (2 : ℕ) * Real.pi := ho2.1
  have hw2_2 : w2_2 = (2 : ℕ) * Real.pi := ho2.2
  have hrad1_1 : 0 < (lam1 ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 := by
    rw [ha, hpsi1, hlam1_sq]; linarith only [hpi2]
  have hrad1_2 : 0 < lam1 ^ 2 + sp.psi2 - eps ^ 2 := by
    rw [hpsi2, hlam1_sq]; linarith only [hpi2]
  have hrad2_1 : 0 < (lam2 ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 := by
    rw [ha, hpsi1, hlam2_sq]; linarith only [hpi2]
  have hrad2_2 : 0 < lam2 ^ 2 + sp.psi2 - eps ^ 2 := by
    rw [hpsi2, hlam2_sq]; linarith only [hpi2]
  have hlat : lateralEigenEq sp.bi10Bar sp.bi1wBar d.wBar Real.pi = 0 := by
    rw [lateralEigenEq_apply, hbi10, hbi1w, hw]; simp
  have h1_ab := ce_ab_lon 1 (by decide)
  have h2_ab := ce_ab_lon 2 (by decide)
  have hlon1 : longitudinalEigenEq sp.biBBar w2_1 (a2Coeff w2_1 d.x1Bar j1_1 j2_1)
      (b2Coeff w2_1 d.x1Bar j1_1 j2_1) = 0 := by
    dsimp only [j1_1, j2_1]; rw [hw2_1, hw1_1, h1_ab.1, h1_ab.2.1]; exact h1_ab.2.2
  have hlon2 : longitudinalEigenEq sp.biBBar w2_2 (a2Coeff w2_2 d.x1Bar j1_2 j2_2)
      (b2Coeff w2_2 d.x1Bar j1_2 j2_2) = 0 := by
    dsimp only [j1_2, j2_2]; rw [hw2_2, hw1_2, h2_ab.1, h2_ab.2.1]; exact h2_ab.2.2
  have hlam_ne : lam1 ^ 2 ≠ lam2 ^ 2 := by rw [hlam1_sq, hlam2_sq]; linarith only [hpi2]
  have hpe_y : d.pe1 1 = d.alphaBar * d.pe2 1 := by simp [hpe1, hpe2]
  have horth : bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1_2 x * u y) (fun x y ↦ f2_2 x * u y)
      (fun x y ↦ f1_1 x * u y) (fun x y ↦ f2_1 x * u y) = 0 := by
    have h1 := bilayerInner_omegaModes_eq_zero_of_ne d hpe_y hcomp one_ne_zero
      hpi.ne' hpi.ne' hrad2_1 hrad2_2 hrad1_1 hrad1_2 hlat hlat hlon2 hlon1 hlam_ne.symm
    simpa only [one_smul] using h1
  refine ⟨hpi, hlam1_pos, hlam2_pos, hlam_ne, hrad1_1, hrad1_2, hrad2_1, hrad2_2, hpe_y, hcomp,
    by simp [ceBC], by simp [ceBC], by simp [ceBC], by simp [ceBC], by simp [ceBC], by simp [ceBC],
    hlat, hlon1, hlon2, ?_, ?_⟩
  · rw [modalSourceCoeff_apply, modalBilayerCoeff_apply]
    simp only [pt_zero, pt_one]; rw [horth, zero_div]
  · rw [paperSourceCoeff1_apply, hx1, hw]
    have hu_eq : ∀ y, u y = Real.cos (Real.pi * y) := fun y ↦ by
      dsimp only [u, eps]; simp [uMode_apply, hbi10]
    have hf1_1_eq : ∀ x, f1_1 x = Real.cos (Real.pi * x) := fun x ↦ by
      dsimp only [f1_1]; rw [f1Mode_apply, hbiA, hw1_1]; simp
    have hf1_2_eq : ∀ x, f1_2 x = Real.cos (2 * Real.pi * x) := fun x ↦ by
      dsimp only [f1_2]; rw [f1Mode_apply, hbiA, hw1_2]; simp
    simp_rw [pt_zero, pt_one, hf1_2_eq, hf1_1_eq, hu_eq, sq,
      double_integral_sep 0 (1 / 2) 1, integral_cos_two_pi_mul_cos_pi_half]
    have hIy_pos := integral_sq_pos_of_zero zero_lt_one (f := fun y ↦ Real.cos (Real.pi * y))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn (by norm_num)
    have hIx_pos := integral_sq_pos_of_zero (by norm_num : (0 : ℝ) < 1 / 2)
      (f := fun x ↦ Real.cos (Real.pi * x))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn (by norm_num)
    exact div_ne_zero (mul_ne_zero (div_ne_zero one_ne_zero (by positivity)) hIy_pos.ne')
      (mul_pos hIx_pos hIy_pos).ne'

/-- **Erratum 3b Counterexample (`\eqref{solEDO}` vs `\eqref{Sist_w1}`)**: on genuine physical
parameters with zero initial data (`K = 0`) and smooth source `ŝ₁(x, y, τ) = cos(2π x) cos(π y)`,
`ŝ₂ = 0`, the paper's uncoupled modal ODEs `\eqref{solEDO}` yield `Ā(τ) > 0` and `B̄(τ) = 0`,
violating the shifted interface continuity relation `Θ₂ = φ Θ₁ + μ ∂_x Θ₁` at `(x̄₁, 1/3, τ)`
and refuting `IsShiftedBilayerSolution` for all `τ > 0`. -/
theorem erratum_solEDO_interface_mismatch :
    ∃ (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection)
      (eps lam : ℝ),
      let d := mkDimlessCoefficients g L1 L2 bc
      let sp := mkShiftedCoefficients d
      let si := mkScaledInterface sp 1
      let w1 := omega1 d sp lam eps; let w2 := omega2 sp lam eps
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      let f1 := f1Mode sp.biABar w1
      let f2 := f2Mode (a2Coeff w2 d.x1Bar j1 j2) (b2Coeff w2 d.x1Bar j1 j2) w2
      let u := uMode sp.bi10Bar eps
      let sHat1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ f1 (q.1 0) * u (q.1 1)
      let sHat2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := 0
      let S1 := paperSourceCoeff1 d.x1Bar d.wBar sHat1 f1 u
      let S2 := paperSourceCoeff2 d.x1Bar d.wBar sHat2 f2 u
      let ABar := ODE.forwardIntegratingFactor 0
        (fun _ ↦ sp.psi1 - d.alphaBar * (w1 ^ 2 + eps ^ 2)) S1 0
      let BBar := ODE.forwardIntegratingFactor 0 (fun _ ↦ sp.psi2 - w2 ^ 2 - eps ^ 2) S2 0
      let Theta1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ ABar q.2 * f1 (q.1 0) * u (q.1 1)
      let Theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ BBar q.2 * f2 (q.1 0) * u (q.1 1)
      0 < eps ∧ 0 < lam ∧
      0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 ∧ 0 < lam ^ 2 + sp.psi2 - eps ^ 2 ∧
      d.pe1 1 = d.alphaBar * d.pe2 1 ∧ hasCompatibleLateralBiot d ∧
      0 < 1 + bc.R * L1.beta 0 / L1.alpha ∧
      0 ≤ bc.hA ∧ 0 ≤ bc.hB ∧ 0 ≤ bc.h1 ∧ 0 ≤ bc.h2 ∧ 0 ≤ bc.R ∧
      lateralEigenEq sp.bi10Bar sp.bi1wBar d.wBar eps = 0 ∧
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0 ∧
      (∀ tau > 0, 0 < ABar tau ∧ BBar tau = 0) ∧
      (∀ tau > 0, 1 / 3 ∈ Set.Ioo 0 d.wBar ∧
        Theta2 (pt d.x1Bar (1 / 3), tau) ≠
          sp.phi * Theta1 (pt d.x1Bar (1 / 3), tau) +
            sp.mu *
              derivWithin (fun ξ ↦ Theta1 (pt ξ (1 / 3), tau)) (Set.Icc 0 d.x1Bar) d.x1Bar) ∧
      ¬IsShiftedBilayerSolution d sp sHat1 sHat2 0 0 Theta1 Theta2 := by
  let eps := Real.pi; let lam := Real.sqrt 5 * Real.pi
  refine ⟨ceGeom, ceLayer, ceLayer, ceBC, eps, lam, ?_⟩
  obtain ⟨hx1, hw, ha, hpe1, hpe2, hpsi1, hpsi2, hbiA, _, hbi10, hbi1w, hphi, hmu,
    _, _, _, _, _, _, _, hcomp⟩ := ce_props
  dsimp only
  set d := mkDimlessCoefficients ceGeom ceLayer ceLayer ceBC
  set sp := mkShiftedCoefficients d
  set si := mkScaledInterface sp 1
  set w1 := omega1 d sp lam Real.pi
  set w2 := omega2 sp lam Real.pi
  set j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
  set j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
  set f1 := f1Mode sp.biABar w1
  set f2 := f2Mode (a2Coeff w2 d.x1Bar j1 j2) (b2Coeff w2 d.x1Bar j1 j2) w2
  set u := uMode sp.bi10Bar Real.pi
  set sHat1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ f1 (q.1 0) * u (q.1 1)
  set S1 := paperSourceCoeff1 d.x1Bar d.wBar sHat1 f1 u
  set S2 := paperSourceCoeff2 d.x1Bar d.wBar 0 f2 u
  set ABar := ODE.forwardIntegratingFactor 0
    (fun _ ↦ sp.psi1 - d.alphaBar * (w1 ^ 2 + Real.pi ^ 2)) S1 0
  set BBar := ODE.forwardIntegratingFactor 0 (fun _ ↦ sp.psi2 - w2 ^ 2 - Real.pi ^ 2) S2 0
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi
  have hlam_pos : 0 < lam := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hpi
  have hlam_sq : lam ^ 2 = 5 * Real.pi ^ 2 := by
    dsimp only [lam]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have ho := ce_omega (k := 2) (by rw [hlam_sq]; norm_num)
  have hw1 : w1 = (2 : ℕ) * Real.pi := ho.1
  have hw2 : w2 = (2 : ℕ) * Real.pi := ho.2
  have hrad1 : 0 < (lam ^ 2 + sp.psi1) / d.alphaBar - Real.pi ^ 2 := by
    rw [ha, hpsi1, hlam_sq]; linarith only [hpi2]
  have hrad2 : 0 < lam ^ 2 + sp.psi2 - Real.pi ^ 2 := by
    rw [hpsi2, hlam_sq]; linarith only [hpi2]
  have hlat : lateralEigenEq sp.bi10Bar sp.bi1wBar d.wBar Real.pi = 0 := by
    rw [lateralEigenEq_apply, hbi10, hbi1w, hw]; simp
  have hab := ce_ab_lon 2 (by decide)
  have hlon : longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
      (b2Coeff w2 d.x1Bar j1 j2) = 0 := by
    dsimp only [j1, j2]; rw [hw2, hw1, hab.1, hab.2.1]; exact hab.2.2
  have hf1_eq : ∀ x, f1 x = Real.cos (2 * Real.pi * x) := fun x ↦ by
    dsimp only [f1]; rw [f1Mode_apply, hbiA, hw1]; simp
  have hu_eq : ∀ y, u y = Real.cos (Real.pi * y) := fun y ↦ by
    dsimp only [u]; simp [uMode_apply, hbi10]
  have hS1 : S1 = fun _ ↦ 1 := funext fun s ↦ by
    rw [show S1 s = paperSourceCoeff1 d.x1Bar d.wBar sHat1 f1 u s from rfl, paperSourceCoeff1_apply]
    have hden_pos : 0 < ∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar, (f1 x * u y) ^ 2 := by
      simp_rw [sq, double_integral_sep]
      exact mul_pos
        (integral_sq_pos_of_zero d.x1Bar_pos (contDiff_f1Mode _ _).continuous.continuousOn
          (by simp [f1]))
        (integral_sq_pos_of_zero d.wBar_pos (contDiff_uMode _ _).continuous.continuousOn
          (by simp [u]))
    have hnum_eq : (∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar,
        sHat1 (pt x y, s) * (f1 x * u y)) =
        ∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar, (f1 x * u y) ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ by
        dsimp only [sHat1]; simp only [pt_zero, pt_one]; ring
    rw [hnum_eq, div_self hden_pos.ne']
  have hS2 : S2 = fun _ ↦ 0 := funext fun s ↦ by
    simp only [S2, paperSourceCoeff2_apply, Pi.zero_apply, zero_mul,
      intervalIntegral.integral_zero, zero_div]
  have hAB : ∀ tau > 0, 0 < ABar tau ∧ BBar tau = 0 := fun tau htau ↦ by
    refine ⟨?_, by dsimp only [BBar]; rw [hS2, ODE.forwardIntegratingFactor_apply]; simp⟩
    dsimp only [ABar]
    rw [hS1, ODE.forwardIntegratingFactor_apply, zero_mul, zero_add]
    have hfn : (fun s ↦ Real.exp (∫ ξ in s..tau,
            sp.psi1 - d.alphaBar * (w1 ^ 2 + Real.pi ^ 2)) * (1 : ℝ)) =
          fun s ↦ Real.exp ((tau - s) * (sp.psi1 - d.alphaBar * (w1 ^ 2 + Real.pi ^ 2))) :=
      funext fun s ↦ by rw [mul_one, intervalIntegral.integral_const, smul_eq_mul]
    rw [hfn]
    exact intervalIntegral.integral_pos htau
      (Real.continuous_exp.comp
        ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, left_mem_Icc.2 htau.le, Real.exp_pos _⟩
  have hmm : ∀ tau > 0, 1 / 3 ∈ Set.Ioo 0 d.wBar ∧
      BBar tau * f2 ((pt d.x1Bar (1 / 3)) 0) * u ((pt d.x1Bar (1 / 3)) 1) ≠
        sp.phi * (ABar tau * f1 ((pt d.x1Bar (1 / 3)) 0) * u ((pt d.x1Bar (1 / 3)) 1)) +
          sp.mu * derivWithin (fun ξ ↦ ABar tau * f1 ((pt ξ (1 / 3)) 0) * u ((pt ξ (1 / 3)) 1))
            (Set.Icc 0 d.x1Bar) d.x1Bar := fun tau htau ↦ by
    refine ⟨by rw [hw]; norm_num, ?_⟩
    obtain ⟨hA_pos, hB_zero⟩ := hAB tau htau
    have hf1_val : f1 d.x1Bar = -1 := by
      rw [hf1_eq, hx1, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    have hu_val : u (1 / 3) = 1 / 2 := by
      rw [hu_eq, show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    rw [hB_zero, zero_mul, zero_mul, hphi, hmu, one_mul, zero_mul, add_zero]
    simp only [pt_zero, pt_one]; rw [hf1_val, hu_val]; linarith
  refine ⟨hpi, hlam_pos, hrad1, hrad2, by simp [hpe1, hpe2], hcomp, by simp [ceBC],
    by simp [ceBC], by simp [ceBC], by simp [ceBC], by simp [ceBC], by simp [ceBC],
    hlat, hlon, hAB, hmm, fun hsol ↦ ?_⟩
  obtain ⟨hmem, hneq⟩ := hmm 1 zero_lt_one
  exact hneq (hsol.2.2.2.2.2.2.2.2.2.2.1 (1 / 3) hmem 1 zero_lt_one)

end Papers.arxiv_2511_07453
