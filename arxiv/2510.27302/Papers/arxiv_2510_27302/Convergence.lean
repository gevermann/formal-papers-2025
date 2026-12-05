module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill A. Chertoganov, Valery I. Shipalov,
   "High-precision newton-kantorovich method for nonlinear integral equations",
   arXiv:2510.27302, https://arxiv.org/abs/2510.27302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Newton–Kantorovich Quadratic Convergence on Banach Spaces and `C([0, T], ℝ)`

Formalizes the Banach-space Newton–Kantorovich quadratic convergence argument and its
specialization to `C(Set.Icc (0 : ℝ) T, ℝ)` for `arXiv:2510.27302`. (The
standing-assumption-compliant Volterra counterexample demonstrating why neighborhood containment
of the initial iterate is necessary is formalized in
`Papers.arxiv_2510_27302.NeighborhoodCounterexample`.)

## Main declarations

* Steps 1–3 (linearization, error equation, Lipschitz estimate):
  `fderiv_integral_mean_value`, `fderiv_integral_mean_value_of_lipschitz`,
  `newtonStep_sub_eq_neg_inverse_integral`, `norm_newtonStep_sub_le_integral`,
  `norm_fderiv_lineMap_sub_le`, `norm_newtonStep_sub_le_of_convex`.
* Step 4 (repaired quadratic convergence, perturbation invertibility, Kantorovich link, local
  uniqueness):
  `IsNewtonQuadraticConvergenceAt`, `isNewtonQuadraticConvergenceAt_def`,
  `newtonIter_quadratic_convergence_of_sSup`, `newtonIter_quadratic_convergence_of_ball_bound`,
  `isInvertible_and_norm_inverse_le_closedBall`, `hasKantorovichConditionOn_of_closedBall`,
  `eq_of_apply_eq_zero_of_convex`, `eq_of_apply_eq_zero_of_closedBall`,
  `exists_local_uniqueness_sharpness_witness`.
* Function-space specialization on `C(Set.Icc (0 : ℝ) T, ℝ)`:
  `continuousMap_newtonIter_quadratic_convergence_of_sSup`,
  `continuousMap_newtonIter_quadratic_convergence_of_ball_bound`.

## Source correspondence

* Section 3, Theorem 3.1 and Steps 1–4 of the proof in
  `template.tex` (lines 180–265).

## Formalization Notes

* In Theorem 3.1 (`template.tex:196–214`, `arXiv:2510.27302v1`),
  invertibility and Lipschitz continuity of $F'$ are assumed only in a neighborhood $U$ of the
  exact solution $u^\ast$, while the initial error assumption $L M \|u_0 - u^\ast\|_\infty < 1$
  does not require $u_0 \in U$. Adding the explicit containment `u₀ ∈ Metric.closedBall uStar r`
  yields the sharpened theorems `newtonIter_quadratic_convergence_of_sSup` and
  `newtonIter_quadratic_convergence_of_ball_bound`; see
  `Papers/arxiv_2510_27302/NeighborhoodCounterexample.lean` and
  `Papers/arxiv_2510_27302/README.md` (`## Formalization Notes`).
-/

public section

namespace TauCeti
export PaperLib.Optimization (newtonStep newtonIter kantorovichSmallerRoot
  HasKantorovichConditionOn)
end TauCeti

namespace Papers.arxiv_2510_27302

open Filter MeasureTheory Metric Set Topology intervalIntegral

/-! ### 1. Linearization, Error Identity, and Lipschitz Estimate (Steps 1–3) -/

section StepsOneToThree

private lemma segment_mem_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : Convex ℝ D) {uStar u : E} (huStar : uStar ∈ D) (hu : u ∈ D)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    uStar + θ • (u - uStar) ∈ D := by
  have heq : uStar + θ • (u - uStar) = (1 - θ) • uStar + θ • u := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [heq]
  exact hD huStar hu (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)

/-- Along a segment inside a convex set `D` on which `fderiv ℝ F` is `L`-Lipschitz, the map
`θ ↦ fderiv ℝ F (uStar + θ • (u - uStar))` is continuous on `[0, 1]`. -/
theorem continuousOn_fderiv_segment_of_lipschitz
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {D : Set E} (hD : Convex ℝ D) {L : ℝ}
    (hLip : ∀ u₁ ∈ D, ∀ u₂ ∈ D, ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖)
    {uStar u : E} (huStar : uStar ∈ D) (hu : u ∈ D) :
    ContinuousOn (fun θ : ℝ ↦ fderiv ℝ F (uStar + θ • (u - uStar))) (Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro θ₁ hθ₁ ε hε
  let K : ℝ := max (|L| * ‖u - uStar‖) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε / K, div_pos hε hK, fun θ₂ hθ₂ hdist ↦ ?_⟩
  have h1 := segment_mem_convex hD huStar hu hθ₁
  have h2 := segment_mem_convex hD huStar hu hθ₂
  have hdiff : (uStar + θ₂ • (u - uStar)) - (uStar + θ₁ • (u - uStar)) =
      (θ₂ - θ₁) • (u - uStar) := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]
  calc
    dist (fderiv ℝ F (uStar + θ₂ • (u - uStar))) (fderiv ℝ F (uStar + θ₁ • (u - uStar)))
        = ‖fderiv ℝ F (uStar + θ₂ • (u - uStar)) -
            fderiv ℝ F (uStar + θ₁ • (u - uStar))‖ := dist_eq_norm _ _
    _ ≤ L * ‖(uStar + θ₂ • (u - uStar)) - (uStar + θ₁ • (u - uStar))‖ := hLip _ h2 _ h1
    _ = L * (|θ₂ - θ₁| * ‖u - uStar‖) := by rw [hdiff, norm_smul, Real.norm_eq_abs]
    _ ≤ |L| * (|θ₂ - θ₁| * ‖u - uStar‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)
    _ = (|L| * ‖u - uStar‖) * dist θ₂ θ₁ := by rw [Real.dist_eq]; ring
    _ ≤ K * dist θ₂ θ₁ := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- **Integral Fréchet mean value linearization**: for `F : E → G` differentiable on a convex set
`D` with `θ ↦ fderiv ℝ F (uStar + θ • (u - uStar))` continuous on `[0, 1]`,
`F u - F uStar = ∫ θ in (0 : ℝ)..1, fderiv ℝ F (uStar + θ • (u - uStar)) (u - uStar)`. -/
theorem fderiv_integral_mean_value
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E → G} {D : Set E} (hD : Convex ℝ D) (hDiff : ∀ z ∈ D, DifferentiableAt ℝ F z)
    {uStar u : E} (huStar : uStar ∈ D) (hu : u ∈ D)
    (hcont : ContinuousOn (fun θ : ℝ ↦ fderiv ℝ F (uStar + θ • (u - uStar))) (Icc (0 : ℝ) 1)) :
    F u - F uStar = ∫ θ in (0 : ℝ)..1, fderiv ℝ F (uStar + θ • (u - uStar)) (u - uStar) := by
  let e : E := u - uStar
  let γ : ℝ → E := fun θ ↦ uStar + θ • e
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ e θ := fun θ ↦ by
    simpa [γ] using ((hasDerivAt_id θ).smul_const e).const_add uStar
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ F (γ τ)) (fderiv ℝ F (γ θ) e) θ := fun θ hθ ↦ by
    rw [uIcc_of_le zero_le_one] at hθ
    exact (hDiff (γ θ) (segment_mem_convex hD huStar hu hθ)).hasFDerivAt.comp_hasDerivAt θ
      (hγ_deriv θ)
  have hint : IntervalIntegrable (fun θ ↦ fderiv ℝ F (γ θ) e) volume 0 1 := by
    have hcont_val : ContinuousOn (fun θ : ℝ ↦ fderiv ℝ F (γ θ) e) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hcont.clm_apply continuousOn_const
    exact hcont_val.intervalIntegrable
  simpa [γ, e] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- **Integral Fréchet mean value linearization under Lipschitz derivative**: when `fderiv ℝ F` is
`L`-Lipschitz on a convex set `D` and `F` is differentiable on `D`, the integral Fréchet mean
value formula holds for all `uStar, u ∈ D`. -/
theorem fderiv_integral_mean_value_of_lipschitz
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E → G} {D : Set E} (hD : Convex ℝ D) (hDiff : ∀ z ∈ D, DifferentiableAt ℝ F z)
    {L : ℝ} (hLip : ∀ u₁ ∈ D, ∀ u₂ ∈ D, ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖)
    {uStar u : E} (huStar : uStar ∈ D) (hu : u ∈ D) :
    F u - F uStar = ∫ θ in (0 : ℝ)..1, fderiv ℝ F (uStar + θ • (u - uStar)) (u - uStar) :=
  fderiv_integral_mean_value hD hDiff huStar hu
    (continuousOn_fderiv_segment_of_lipschitz hD hLip huStar hu)

/-- **Newton–Kantorovich error equation**: when `F uStar = 0`, `F` satisfies the integral mean
value linearization on `[uStar, u]`, and `(fderiv ℝ F u).IsInvertible`, the Newton step error
equals
`-(fderiv ℝ F u).inverse (∫ θ in 0..1, (fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u) e)`. -/
theorem newtonStep_sub_eq_neg_inverse_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {D : Set E} (hD : Convex ℝ D) (hDiff : ∀ z ∈ D, DifferentiableAt ℝ F z)
    {uStar u : E} (huStar : uStar ∈ D) (hu : u ∈ D) (hroot : F uStar = 0)
    (hinv : (fderiv ℝ F u).IsInvertible)
    (hcont : ContinuousOn (fun θ : ℝ ↦ fderiv ℝ F (uStar + θ • (u - uStar))) (Icc (0 : ℝ) 1)) :
    TauCeti.newtonStep F u - uStar =
      -(fderiv ℝ F u).inverse
        (∫ θ in (0 : ℝ)..1, (fderiv ℝ F (uStar + θ • (u - uStar)) - fderiv ℝ F u) (u - uStar)) := by
  let e : E := u - uStar
  have hmean := fderiv_integral_mean_value hD hDiff huStar hu hcont
  rw [hroot, sub_zero] at hmean
  have hconst : (∫ _θ in (0 : ℝ)..1, fderiv ℝ F u e) = fderiv ℝ F u e := by simp
  have hint₁ : IntervalIntegrable (fun θ : ℝ ↦ fderiv ℝ F (uStar + θ • e) e) volume 0 1 := by
    have hcont_val : ContinuousOn (fun θ : ℝ ↦ fderiv ℝ F (uStar + θ • e) e) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hcont.clm_apply continuousOn_const
    exact hcont_val.intervalIntegrable
  have hsub_int :
      (∫ θ in (0 : ℝ)..1, (fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u) e) =
        (∫ θ in (0 : ℝ)..1, fderiv ℝ F (uStar + θ • e) e) -
          ∫ _θ in (0 : ℝ)..1, fderiv ℝ F u e := by
    simpa only [sub_apply] using
      intervalIntegral.integral_sub hint₁ intervalIntegrable_const
  rw [hsub_int, ← hmean, hconst, map_sub, hinv.inverse_apply_self,
    PaperLib.Optimization.newtonStep_def]
  calc
    u - (fderiv ℝ F u).inverse (F u) - uStar = e - (fderiv ℝ F u).inverse (F u) := by
      dsimp [e]; abel
    _ = -((fderiv ℝ F u).inverse (F u) - e) := by abel

/-- **Integral norm estimate for the Newton error**:
`‖TauCeti.newtonStep F u - uStar‖ ≤ ‖(fderiv ℝ F u).inverse‖ *`
`(∫ θ in 0..1, ‖fderiv ℝ F (uStar + θ • (u - uStar)) - fderiv ℝ F u‖) *`
`‖u - uStar‖`. -/
theorem norm_newtonStep_sub_le_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {D : Set E} (hD : Convex ℝ D) (hDiff : ∀ z ∈ D, DifferentiableAt ℝ F z)
    {uStar u : E} (huStar : uStar ∈ D) (hu : u ∈ D) (hroot : F uStar = 0)
    (hinv : (fderiv ℝ F u).IsInvertible)
    (hcont : ContinuousOn (fun θ : ℝ ↦ fderiv ℝ F (uStar + θ • (u - uStar))) (Icc (0 : ℝ) 1)) :
    ‖TauCeti.newtonStep F u - uStar‖ ≤
      ‖(fderiv ℝ F u).inverse‖ *
        (∫ θ in (0 : ℝ)..1, ‖fderiv ℝ F (uStar + θ • (u - uStar)) - fderiv ℝ F u‖) *
        ‖u - uStar‖ := by
  let e : E := u - uStar
  rw [newtonStep_sub_eq_neg_inverse_integral hD hDiff huStar hu hroot hinv hcont, norm_neg]
  have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ F u).inverse
    (∫ θ in (0 : ℝ)..1, (fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u) e)
  have h2 :
      ‖∫ θ in (0 : ℝ)..1, (fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u) e‖ ≤
        ∫ θ in (0 : ℝ)..1, ‖(fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u) e‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hcont_diff :
      ContinuousOn (fun θ : ℝ ↦ fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u) (Icc (0 : ℝ) 1) :=
    hcont.sub continuousOn_const
  have hint_lhs :
      IntervalIntegrable (fun θ : ℝ ↦ ‖(fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u) e‖)
        volume 0 1 := by
    have hc :
        ContinuousOn (fun θ : ℝ ↦ ‖(fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u) e‖)
          (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (hcont_diff.clm_apply continuousOn_const).norm
    exact hc.intervalIntegrable
  have hint_rhs :
      IntervalIntegrable (fun θ : ℝ ↦ ‖fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u‖ * ‖e‖)
        volume 0 1 := by
    have hc :
        ContinuousOn (fun θ : ℝ ↦ ‖fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u‖ * ‖e‖)
          (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hcont_diff.norm.mul continuousOn_const
    exact hc.intervalIntegrable
  have h3 :
      (∫ θ in (0 : ℝ)..1, ‖(fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u) e‖) ≤
        ∫ θ in (0 : ℝ)..1, ‖fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u‖ * ‖e‖ :=
    intervalIntegral.integral_mono_ae zero_le_one hint_lhs hint_rhs
      (ae_of_all _ fun θ ↦ ContinuousLinearMap.le_opNorm _ _)
  have h4 := intervalIntegral.integral_mul_const (a := (0 : ℝ)) (b := 1) (μ := volume)
    (r := ‖e‖) (f := fun θ : ℝ ↦ ‖fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u‖)
  calc
    ‖(fderiv ℝ F u).inverse
        (∫ θ in (0 : ℝ)..1, (fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u) e)‖
        ≤ ‖(fderiv ℝ F u).inverse‖ *
            ‖∫ θ in (0 : ℝ)..1, (fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u) e‖ := h1
    _ ≤ ‖(fderiv ℝ F u).inverse‖ *
          (∫ θ in (0 : ℝ)..1, ‖(fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u) e‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ‖(fderiv ℝ F u).inverse‖ *
          ((∫ θ in (0 : ℝ)..1, ‖fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u‖) * ‖e‖) :=
        mul_le_mul_of_nonneg_left (h3.trans_eq h4) (norm_nonneg _)
    _ = ‖(fderiv ℝ F u).inverse‖ *
          (∫ θ in (0 : ℝ)..1, ‖fderiv ℝ F (uStar + θ • e) - fderiv ℝ F u‖) * ‖e‖ := by ring

/-- **Segment Lipschitz bound**: on a convex set `D` where `fderiv ℝ F` is `L`-Lipschitz,
`‖fderiv ℝ F (uStar + θ • (u - uStar)) - fderiv ℝ F u‖ ≤ L * (1 - θ) * ‖u - uStar‖` for all
`θ ∈ [0, 1]`. -/
theorem norm_fderiv_lineMap_sub_le
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {D : Set E} (hD : Convex ℝ D) {L : ℝ}
    (hLip : ∀ u₁ ∈ D, ∀ u₂ ∈ D, ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖)
    {uStar u : E} (huStar : uStar ∈ D) (hu : u ∈ D)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖fderiv ℝ F (uStar + θ • (u - uStar)) - fderiv ℝ F u‖ ≤ L * (1 - θ) * ‖u - uStar‖ := by
  have hdiff : uStar + θ • (u - uStar) - u = -(1 - θ) • (u - uStar) := by
    simp only [neg_smul, sub_smul, one_smul]
    abel
  calc
    ‖fderiv ℝ F (uStar + θ • (u - uStar)) - fderiv ℝ F u‖
        ≤ L * ‖uStar + θ • (u - uStar) - u‖ :=
          hLip _ (segment_mem_convex hD huStar hu hθ) _ hu
    _ = L * (|1 - θ| * ‖u - uStar‖) := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg]
    _ = L * (1 - θ) * ‖u - uStar‖ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hθ.2), mul_assoc]

/-- **One-step quadratic Newton estimate**: on a convex set `D` where `F` is differentiable and
`fderiv ℝ F` is `L`-Lipschitz, if `uStar, u ∈ D`, `F uStar = 0`, and `(fderiv ℝ F u).IsInvertible`,
then
`‖TauCeti.newtonStep F u - uStar‖ ≤ (1 / 2) * L * ‖(fderiv ℝ F u).inverse‖ * ‖u - uStar‖ ^ 2`. -/
theorem norm_newtonStep_sub_le_of_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {D : Set E} (hD : Convex ℝ D) (hDiff : ∀ z ∈ D, DifferentiableAt ℝ F z)
    {L : ℝ} (hLip : ∀ u₁ ∈ D, ∀ u₂ ∈ D, ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖)
    {uStar u : E} (huStar : uStar ∈ D) (hu : u ∈ D) (hroot : F uStar = 0)
    (hinv : (fderiv ℝ F u).IsInvertible) :
    ‖TauCeti.newtonStep F u - uStar‖ ≤
      (1 / 2) * L * ‖(fderiv ℝ F u).inverse‖ * ‖u - uStar‖ ^ 2 := by
  have hcont := continuousOn_fderiv_segment_of_lipschitz hD hLip huStar hu
  have hbase := norm_newtonStep_sub_le_integral hD hDiff huStar hu hroot hinv hcont
  have hint_lhs :
      IntervalIntegrable (fun θ : ℝ ↦ ‖fderiv ℝ F (uStar + θ • (u - uStar)) - fderiv ℝ F u‖)
        volume 0 1 := by
    have hc :
        ContinuousOn (fun θ : ℝ ↦ ‖fderiv ℝ F (uStar + θ • (u - uStar)) - fderiv ℝ F u‖)
          (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (hcont.sub continuousOn_const).norm
    exact hc.intervalIntegrable
  have hint_rhs :
      IntervalIntegrable (fun θ : ℝ ↦ L * (1 - θ) * ‖u - uStar‖) volume 0 1 :=
    (by fun_prop : Continuous fun θ : ℝ ↦ L * (1 - θ) * ‖u - uStar‖).intervalIntegrable _ _
  have hmono :
      (∫ θ in (0 : ℝ)..1, ‖fderiv ℝ F (uStar + θ • (u - uStar)) - fderiv ℝ F u‖) ≤
        ∫ θ in (0 : ℝ)..1, L * (1 - θ) * ‖u - uStar‖ :=
    intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun θ hθ ↦
      norm_fderiv_lineMap_sub_le hD hLip huStar hu hθ
  have hint_eval : (∫ θ in (0 : ℝ)..1, L * (1 - θ) * ‖u - uStar‖) =
      (1 / 2) * L * ‖u - uStar‖ := by
    have hrew : (fun θ : ℝ ↦ L * (1 - θ) * ‖u - uStar‖) =
        fun θ : ℝ ↦ (L * ‖u - uStar‖) * (1 - θ) := by ext θ; ring
    have hsub : (∫ θ in (0 : ℝ)..1, (1 - θ : ℝ)) = 1 / 2 := by
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
      have h2 : IntervalIntegrable (fun θ : ℝ ↦ θ) volume 0 1 :=
        continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub h1 h2]
      norm_num
    rw [hrew, intervalIntegral.integral_const_mul, hsub]
    ring
  have hmul :
      ‖(fderiv ℝ F u).inverse‖ *
          (∫ θ in (0 : ℝ)..1, ‖fderiv ℝ F (uStar + θ • (u - uStar)) - fderiv ℝ F u‖) *
          ‖u - uStar‖ ≤
        ‖(fderiv ℝ F u).inverse‖ * ((1 / 2) * L * ‖u - uStar‖) * ‖u - uStar‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmono.trans_eq hint_eval) (norm_nonneg _)) (norm_nonneg _)
  exact hbase.trans (hmul.trans_eq (by ring))

end StepsOneToThree

/-! ### 2. Quadratic Convergence, Perturbation Invertibility, and Local Uniqueness (Step 4) -/

section StepFour

private lemma newtonIter_succ' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x₀ : E) (k : ℕ) :
    PaperLib.Optimization.newtonIter f x₀ (k + 1) =
      PaperLib.Optimization.newtonStep f (PaperLib.Optimization.newtonIter f x₀ k) := by
  simp only [PaperLib.Optimization.newtonIter_def, Function.iterate_succ_apply']

/-- Bundle-free predicate packaging the conclusion of the repaired Newton–Kantorovich quadratic
convergence theorem on `Metric.closedBall uStar r` with inverse-norm bound `M`. -/
def IsNewtonQuadraticConvergenceAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (uStar u₀ : E) (r L M : ℝ) : Prop :=
  let C := (1 / 2) * L * M
  (∀ n : ℕ, TauCeti.newtonIter F u₀ n ∈ Metric.closedBall uStar r) ∧
  (∀ n : ℕ, (fderiv ℝ F (TauCeti.newtonIter F u₀ n)).IsInvertible ∧
    TauCeti.newtonIter F u₀ (n + 1) = TauCeti.newtonIter F u₀ n -
      (fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse (F (TauCeti.newtonIter F u₀ n)) ∧
    fderiv ℝ F (TauCeti.newtonIter F u₀ n)
      (TauCeti.newtonIter F u₀ (n + 1) - TauCeti.newtonIter F u₀ n) =
        -F (TauCeti.newtonIter F u₀ n)) ∧
  (∀ n : ℕ, ‖TauCeti.newtonIter F u₀ (n + 1) - uStar‖ ≤
    C * ‖TauCeti.newtonIter F u₀ n - uStar‖ ^ 2) ∧
  (∀ n : ℕ, ‖TauCeti.newtonIter F u₀ n - uStar‖ ≤
    (C * ‖u₀ - uStar‖) ^ (2 ^ n - 1) * ‖u₀ - uStar‖) ∧
  Tendsto (TauCeti.newtonIter F u₀) atTop (𝓝 uStar)

/-- Definitional expansion of `IsNewtonQuadraticConvergenceAt`. -/
theorem isNewtonQuadraticConvergenceAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (uStar u₀ : E) (r L M : ℝ) :
    IsNewtonQuadraticConvergenceAt F uStar u₀ r L M ↔
      (let C := (1 / 2) * L * M
      (∀ n : ℕ, TauCeti.newtonIter F u₀ n ∈ Metric.closedBall uStar r) ∧
      (∀ n : ℕ, (fderiv ℝ F (TauCeti.newtonIter F u₀ n)).IsInvertible ∧
        TauCeti.newtonIter F u₀ (n + 1) = TauCeti.newtonIter F u₀ n -
          (fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse (F (TauCeti.newtonIter F u₀ n)) ∧
        fderiv ℝ F (TauCeti.newtonIter F u₀ n)
          (TauCeti.newtonIter F u₀ (n + 1) - TauCeti.newtonIter F u₀ n) =
            -F (TauCeti.newtonIter F u₀ n)) ∧
      (∀ n : ℕ, ‖TauCeti.newtonIter F u₀ (n + 1) - uStar‖ ≤
        C * ‖TauCeti.newtonIter F u₀ n - uStar‖ ^ 2) ∧
      (∀ n : ℕ, ‖TauCeti.newtonIter F u₀ n - uStar‖ ≤
        (C * ‖u₀ - uStar‖) ^ (2 ^ n - 1) * ‖u₀ - uStar‖) ∧
      Tendsto (TauCeti.newtonIter F u₀) atTop (𝓝 uStar)) :=
  Iff.rfl

/-- **Newton–Kantorovich quadratic convergence theorem (iterate-supremum form)**: when
`F uStar = 0`, `u₀` lies in `Metric.closedBall uStar r` on which `F` is Fréchet differentiable
with invertible `L`-Lipschitz derivative `fderiv ℝ F`, the sequence
`n ↦ ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖` is bounded above with supremum `M`, and
`L * M * ‖u₀ - uStar‖ < 1`, every iterate stays in `Metric.closedBall uStar r`, satisfies the
linearized Newton equation and quadratic step bound with `C = 1 / 2 * L * M`, and converges
quadratically to `uStar`. -/
theorem newtonIter_quadratic_convergence_of_sSup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {uStar u₀ : E} {r L : ℝ}
    (hroot : F uStar = 0)
    (hDiff : ∀ u ∈ Metric.closedBall uStar r, DifferentiableAt ℝ F u)
    (hInv : ∀ u ∈ Metric.closedBall uStar r, (fderiv ℝ F u).IsInvertible)
    (hLip : ∀ u₁ ∈ Metric.closedBall uStar r, ∀ u₂ ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖)
    (hL : 0 ≤ L) (hu₀ : u₀ ∈ Metric.closedBall uStar r)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖))
    (hinit : L * sSup (Set.range fun n : ℕ ↦
        ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) * ‖u₀ - uStar‖ < 1) :
    IsNewtonQuadraticConvergenceAt F uStar u₀ r L
      (sSup (Set.range fun n : ℕ ↦ ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖)) := by
  dsimp only [IsNewtonQuadraticConvergenceAt]
  set M : ℝ := sSup (Set.range fun n : ℕ ↦ ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖)
  set C : ℝ := (1 / 2) * L * M
  set q : ℝ := C * ‖u₀ - uStar‖
  have hnorm_le_M : ∀ n : ℕ, ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖ ≤ M :=
    fun n ↦ le_csSup hbdd ⟨n, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hnorm_le_M 0)
  have hC0 : 0 ≤ C := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq_lt_half : q < 1 / 2 := by
    have hq_eq : q = (1 / 2) * (L * M * ‖u₀ - uStar‖) := by dsimp [q, C]; ring
    rw [hq_eq]
    linarith
  have hq_lt_one : q < 1 := hq_lt_half.trans (by norm_num)
  have hr₀ : ‖u₀ - uStar‖ ≤ r := mem_closedBall_iff_norm.mp hu₀
  have huStar_mem : uStar ∈ Metric.closedBall uStar r :=
    Metric.mem_closedBall_self ((norm_nonneg _).trans hr₀)
  have hball_quad : ∀ k : ℕ,
      TauCeti.newtonIter F u₀ k ∈ Metric.closedBall uStar r ∧
      ‖TauCeti.newtonIter F u₀ k - uStar‖ ≤ q ^ (2 ^ k - 1) * ‖u₀ - uStar‖ := fun k ↦ by
    induction k with
    | zero => exact ⟨hu₀, by simp⟩
    | succ k ih =>
      have hstep_k := norm_newtonStep_sub_le_of_convex (convex_closedBall uStar r)
        hDiff hLip huStar_mem ih.1 hroot (hInv _ ih.1)
      have hstep_C : ‖TauCeti.newtonIter F u₀ (k + 1) - uStar‖ ≤
          C * ‖TauCeti.newtonIter F u₀ k - uStar‖ ^ 2 := by
        rw [newtonIter_succ']
        refine hstep_k.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hnorm_le_M k) (by positivity)) (sq_nonneg _))
      have hexp : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
        have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [pow_succ]
        omega
      have hquad_next :
          ‖TauCeti.newtonIter F u₀ (k + 1) - uStar‖ ≤ q ^ (2 ^ (k + 1) - 1) * ‖u₀ - uStar‖ :=
        calc
          ‖TauCeti.newtonIter F u₀ (k + 1) - uStar‖
              ≤ C * ‖TauCeti.newtonIter F u₀ k - uStar‖ ^ 2 := hstep_C
          _ ≤ C * (q ^ (2 ^ k - 1) * ‖u₀ - uStar‖) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ih.2 2) hC0
          _ = q ^ (2 * (2 ^ k - 1) + 1) * ‖u₀ - uStar‖ := by
              dsimp [q]
              rw [mul_pow, ← pow_mul, mul_comm (2 ^ k - 1) 2, pow_succ]
              ring
          _ = q ^ (2 ^ (k + 1) - 1) * ‖u₀ - uStar‖ := by rw [hexp]
      exact ⟨mem_closedBall_iff_norm.mpr (hquad_next.trans
        ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0 hq_lt_one.le)).trans hr₀)),
        hquad_next⟩
  have hmem_all : ∀ n : ℕ, TauCeti.newtonIter F u₀ n ∈ Metric.closedBall uStar r :=
    fun n ↦ (hball_quad n).1
  have hquad_all : ∀ n : ℕ,
      ‖TauCeti.newtonIter F u₀ n - uStar‖ ≤ q ^ (2 ^ n - 1) * ‖u₀ - uStar‖ :=
    fun n ↦ (hball_quad n).2
  have hstep_all : ∀ n : ℕ,
      ‖TauCeti.newtonIter F u₀ (n + 1) - uStar‖ ≤ C * ‖TauCeti.newtonIter F u₀ n - uStar‖ ^ 2 :=
    fun n ↦ by
      rw [newtonIter_succ']
      exact (norm_newtonStep_sub_le_of_convex (convex_closedBall uStar r)
        hDiff hLip huStar_mem (hmem_all n) hroot (hInv _ (hmem_all n))).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hnorm_le_M n) (by positivity)) (sq_nonneg _))
  have hwell : ∀ n : ℕ, (fderiv ℝ F (TauCeti.newtonIter F u₀ n)).IsInvertible ∧
      TauCeti.newtonIter F u₀ (n + 1) = TauCeti.newtonIter F u₀ n -
        (fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse (F (TauCeti.newtonIter F u₀ n)) ∧
      fderiv ℝ F (TauCeti.newtonIter F u₀ n)
        (TauCeti.newtonIter F u₀ (n + 1) - TauCeti.newtonIter F u₀ n) =
          -F (TauCeti.newtonIter F u₀ n) := fun n ↦ by
    have hinv_n := hInv _ (hmem_all n)
    have hiter_eq : TauCeti.newtonIter F u₀ (n + 1) = TauCeti.newtonIter F u₀ n -
        (fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse (F (TauCeti.newtonIter F u₀ n)) := by
      rw [newtonIter_succ', PaperLib.Optimization.newtonStep_def]
    refine ⟨hinv_n, hiter_eq, ?_⟩
    rw [hiter_eq, sub_sub_cancel_left, map_neg, hinv_n.self_apply_inverse]
  have htend : Tendsto (TauCeti.newtonIter F u₀) atTop (𝓝 uStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlin : ∀ n : ℕ, ‖TauCeti.newtonIter F u₀ n - uStar‖ ≤ (1 / 2 : ℝ) ^ n * ‖u₀ - uStar‖ :=
      fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          have hle_u0 : ‖TauCeti.newtonIter F u₀ n - uStar‖ ≤ ‖u₀ - uStar‖ :=
            (hquad_all n).trans
              (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0 hq_lt_one.le))
          have hCn : C * ‖TauCeti.newtonIter F u₀ n - uStar‖ ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_left hle_u0 hC0).trans hq_lt_half.le
          calc
            ‖TauCeti.newtonIter F u₀ (n + 1) - uStar‖
                ≤ (C * ‖TauCeti.newtonIter F u₀ n - uStar‖) *
                    ‖TauCeti.newtonIter F u₀ n - uStar‖ := by
                  simpa only [sq, mul_assoc] using hstep_all n
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖u₀ - uStar‖) :=
                mul_le_mul hCn ih (norm_nonneg _) (by norm_num)
            _ = (1 / 2 : ℝ) ^ (n + 1) * ‖u₀ - uStar‖ := by rw [pow_succ']; ring
    have hbound_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ‖u₀ - uStar‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖u₀ - uStar‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hlin hbound_lim
  exact ⟨hmem_all, hwell, hstep_all, hquad_all, htend⟩

/-- **Newton–Kantorovich quadratic convergence theorem (neighborhood bound form)**: when
`‖(fderiv ℝ F u).inverse‖ ≤ M` uniformly on `Metric.closedBall uStar r` and
`L * M * ‖u₀ - uStar‖ < 1` with `u₀ ∈ Metric.closedBall uStar r`, ball invariance establishes
`BddAbove` for the iterate inverse norms automatically and yields full quadratic convergence with
constant `C = 1 / 2 * L * M`. -/
theorem newtonIter_quadratic_convergence_of_ball_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {uStar u₀ : E} {r L M : ℝ}
    (hroot : F uStar = 0)
    (hDiff : ∀ u ∈ Metric.closedBall uStar r, DifferentiableAt ℝ F u)
    (hInv : ∀ u ∈ Metric.closedBall uStar r, (fderiv ℝ F u).IsInvertible)
    (hM : ∀ u ∈ Metric.closedBall uStar r, ‖(fderiv ℝ F u).inverse‖ ≤ M)
    (hLip : ∀ u₁ ∈ Metric.closedBall uStar r, ∀ u₂ ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖)
    (hL : 0 ≤ L) (hu₀ : u₀ ∈ Metric.closedBall uStar r)
    (hinit : L * M * ‖u₀ - uStar‖ < 1) :
    IsNewtonQuadraticConvergenceAt F uStar u₀ r L M := by
  dsimp only [IsNewtonQuadraticConvergenceAt]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u₀ hu₀)
  have hr₀ : ‖u₀ - uStar‖ ≤ r := mem_closedBall_iff_norm.mp hu₀
  have huStar_mem : uStar ∈ Metric.closedBall uStar r :=
    Metric.mem_closedBall_self ((norm_nonneg _).trans hr₀)
  have hinv_ball : ∀ n : ℕ,
      TauCeti.newtonIter F u₀ n ∈ Metric.closedBall uStar r ∧
      ‖TauCeti.newtonIter F u₀ n - uStar‖ ≤ ‖u₀ - uStar‖ := fun n ↦ by
    induction n with
    | zero => exact ⟨hu₀, le_rfl⟩
    | succ n ih =>
      have hstep := norm_newtonStep_sub_le_of_convex (convex_closedBall uStar r)
        hDiff hLip huStar_mem ih.1 hroot (hInv _ ih.1)
      have hC_step : ‖TauCeti.newtonIter F u₀ (n + 1) - uStar‖ ≤
          ((1 / 2) * L * M) * ‖TauCeti.newtonIter F u₀ n - uStar‖ ^ 2 := by
        rw [newtonIter_succ']
        exact hstep.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hM _ ih.1) (by positivity)) (sq_nonneg _))
      have hhalf : ((1 / 2) * L * M) * ‖TauCeti.newtonIter F u₀ n - uStar‖ ≤ 1 / 2 := by
        have hmul := mul_le_mul_of_nonneg_left ih.2 (by positivity : 0 ≤ (1 / 2) * L * M)
        linarith
      have hle_prev : ‖TauCeti.newtonIter F u₀ (n + 1) - uStar‖ ≤ ‖u₀ - uStar‖ :=
        calc
          ‖TauCeti.newtonIter F u₀ (n + 1) - uStar‖
              ≤ ((1 / 2) * L * M * ‖TauCeti.newtonIter F u₀ n - uStar‖) *
                  ‖TauCeti.newtonIter F u₀ n - uStar‖ := by
                simpa only [sq, mul_assoc] using hC_step
          _ ≤ (1 / 2) * ‖u₀ - uStar‖ := mul_le_mul hhalf ih.2 (norm_nonneg _) (by norm_num)
          _ ≤ ‖u₀ - uStar‖ := by linarith [norm_nonneg (u₀ - uStar)]
      exact ⟨mem_closedBall_iff_norm.mpr (hle_prev.trans hr₀), hle_prev⟩
  have hbdd : BddAbove (Set.range fun n : ℕ ↦
      ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) :=
    ⟨M, by rintro _ ⟨n, rfl⟩; exact hM _ (hinv_ball n).1⟩
  have hsSup_le : sSup (Set.range fun n : ℕ ↦
      ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) ≤ M :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact hM _ (hinv_ball n).1)
  have hinit_sup : L * sSup (Set.range fun n : ℕ ↦
      ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) * ‖u₀ - uStar‖ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsSup_le hL) (norm_nonneg _)) hinit
  obtain ⟨hmem, hwell, hstep, hquad, htend⟩ :=
    newtonIter_quadratic_convergence_of_sSup hroot hDiff hInv hLip hL hu₀ hbdd hinit_sup
  have hq_nn : 0 ≤ (1 / 2) * L * sSup (Set.range fun n : ℕ ↦
      ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) * ‖u₀ - uStar‖ := by
    have hs0 : 0 ≤ sSup (Set.range fun n : ℕ ↦
        ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) :=
      (norm_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
    positivity
  refine ⟨hmem, hwell, fun n ↦ (hstep n).trans ?_, fun n ↦ (hquad n).trans ?_, htend⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsSup_le (by positivity)) (sq_nonneg _)
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq_nn ?_ _) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsSup_le (by positivity)) (norm_nonneg _)

/-- **Neighborhood perturbation invertibility**: if `(fderiv ℝ F uStar).IsInvertible` with
`‖(fderiv ℝ F uStar).inverse‖ ≤ M₀`, `fderiv ℝ F` is `L`-Lipschitz on `Metric.closedBall uStar r`,
and `M₀ * (L * r) < 1`, then `fderiv ℝ F u` is invertible with
`‖(fderiv ℝ F u).inverse‖ ≤ M₀ / (1 - M₀ * (L * r))` on all of `Metric.closedBall uStar r`. -/
theorem isInvertible_and_norm_inverse_le_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {uStar : E} {r L M₀ : ℝ}
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hInv₀ : (fderiv ℝ F uStar).IsInvertible)
    (hM₀ : ‖(fderiv ℝ F uStar).inverse‖ ≤ M₀)
    (hLip : ∀ u₁ ∈ Metric.closedBall uStar r, ∀ u₂ ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖)
    (hsmall : M₀ * (L * r) < 1) {u : E} (hu : u ∈ Metric.closedBall uStar r) :
    (fderiv ℝ F u).IsInvertible ∧
      ‖(fderiv ℝ F u).inverse‖ ≤ M₀ / (1 - M₀ * (L * r)) := by
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans hM₀
  have hdiff_le : ‖fderiv ℝ F u - fderiv ℝ F uStar‖ ≤ L * r :=
    (hLip u hu uStar (Metric.mem_closedBall_self hr)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hu) hL)
  have hpert : M₀ * ‖fderiv ℝ F u - fderiv ℝ F uStar‖ < 1 :=
    (mul_le_mul_of_nonneg_left hdiff_le hM₀_nn).trans_lt hsmall
  refine ⟨hInv₀.of_mul_norm_sub_lt hM₀ hpert, ?_⟩
  have hbound := hInv₀.norm_inverse_le_of_mul_norm_sub_lt hM₀ hpert
  have hden : 0 < 1 - M₀ * (L * r) := sub_pos.mpr hsmall
  have hden_le : 1 - M₀ * (L * r) ≤ 1 - M₀ * ‖fderiv ℝ F u - fderiv ℝ F uStar‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hdiff_le hM₀_nn]
  exact hbound.trans (div_le_div_of_nonneg_left hM₀_nn hden hden_le)

/-- **Bridge to `TauCeti.HasKantorovichConditionOn`**: an operator differentiable on a convex
domain `D` with `L`-Lipschitz Fréchet derivative, `fderiv ℝ F u₀ = L₀`, and `‖L₀.symm‖ ≤ M₀`
satisfies `TauCeti.HasKantorovichConditionOn D u₀ L₀ η (M₀ * L) F`. -/
theorem hasKantorovichConditionOn_of_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {D : Set E} {u₀ : E} {L₀ : E ≃L[ℝ] E} {η L M₀ : ℝ}
    (hD : Convex ℝ D) (hu₀ : u₀ ∈ D) (hη : 0 ≤ η) (hL : 0 < L) (hM₀ : 0 < M₀)
    (hkant : (M₀ * L) * η ≤ 1 / 2)
    (hball : Metric.closedBall u₀ (TauCeti.kantorovichSmallerRoot η (M₀ * L)) ⊆ D)
    (hDiff : ∀ u ∈ D, DifferentiableAt ℝ F u)
    (hfderiv₀ : fderiv ℝ F u₀ = (L₀ : E →L[ℝ] E))
    (hinv₀ : ‖(L₀.symm : E →L[ℝ] E)‖ ≤ M₀)
    (hstep₀ : ‖L₀.symm (F u₀)‖ ≤ η)
    (hLip : ∀ u₁ ∈ D, ∀ u₂ ∈ D, ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖) :
    TauCeti.HasKantorovichConditionOn D u₀ L₀ η (M₀ * L) F := by
  rw [PaperLib.Optimization.hasKantorovichConditionOn_def]
  refine ⟨hD, hu₀, hη, mul_pos hM₀ hL, hkant, hball, hDiff, hfderiv₀, hstep₀, fun x hx y hy ↦ ?_⟩
  calc
    ‖(L₀.symm : E →L[ℝ] E).comp (fderiv ℝ F y - fderiv ℝ F x)‖
        ≤ ‖(L₀.symm : E →L[ℝ] E)‖ * ‖fderiv ℝ F y - fderiv ℝ F x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M₀ * (L * ‖y - x‖) := mul_le_mul hinv₀ (hLip y hy x hx) (norm_nonneg _) hM₀.le
    _ = (M₀ * L) * ‖y - x‖ := by ring

/-- **Local uniqueness of zeros on convex neighborhoods**: if `uStar, u ∈ D` are both zeros of `F`
with `u` having invertible derivative and `L * ‖(fderiv ℝ F u).inverse‖ * ‖u - uStar‖ < 2`, then
`u = uStar`. -/
theorem eq_of_apply_eq_zero_of_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {D : Set E} (hD : Convex ℝ D) (hDiff : ∀ z ∈ D, DifferentiableAt ℝ F z)
    {L : ℝ} (hLip : ∀ u₁ ∈ D, ∀ u₂ ∈ D, ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖)
    {uStar u : E} (huStar : uStar ∈ D) (hu : u ∈ D)
    (hrootStar : F uStar = 0) (hroot : F u = 0)
    (hinv : (fderiv ℝ F u).IsInvertible)
    (hlt : L * ‖(fderiv ℝ F u).inverse‖ * ‖u - uStar‖ < 2) :
    u = uStar := by
  by_contra hne
  have hpos : 0 < ‖u - uStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hstep := norm_newtonStep_sub_le_of_convex hD hDiff hLip huStar hu hrootStar hinv
  rw [PaperLib.Optimization.newtonStep_of_eq_zero hroot] at hstep
  have hhalf : (1 / 2) * L * ‖(fderiv ℝ F u).inverse‖ * ‖u - uStar‖ < 1 := by linarith
  have hlt_norm :
      (1 / 2) * L * ‖(fderiv ℝ F u).inverse‖ * ‖u - uStar‖ ^ 2 < ‖u - uStar‖ := by
    calc
      (1 / 2) * L * ‖(fderiv ℝ F u).inverse‖ * ‖u - uStar‖ ^ 2
          = ((1 / 2) * L * ‖(fderiv ℝ F u).inverse‖ * ‖u - uStar‖) * ‖u - uStar‖ := by ring
      _ < 1 * ‖u - uStar‖ := mul_lt_mul_of_pos_right hhalf hpos
      _ = ‖u - uStar‖ := one_mul _
  exact hlt_norm.not_ge hstep

/-- **Local uniqueness of zeros in a closed ball**: specialization of
`eq_of_apply_eq_zero_of_convex` to `D = Metric.closedBall uStar r`. -/
theorem eq_of_apply_eq_zero_of_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {uStar u : E} {r L : ℝ}
    (hDiff : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ F z)
    (hLip : ∀ u₁ ∈ Metric.closedBall uStar r, ∀ u₂ ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖)
    (hu : u ∈ Metric.closedBall uStar r)
    (hrootStar : F uStar = 0) (hroot : F u = 0)
    (hinv : (fderiv ℝ F u).IsInvertible)
    (hlt : L * ‖(fderiv ℝ F u).inverse‖ * ‖u - uStar‖ < 2) :
    u = uStar := by
  have hr : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.mp hu)
  exact eq_of_apply_eq_zero_of_convex (convex_closedBall uStar r) hDiff hLip
    (Metric.mem_closedBall_self hr) hu hrootStar hroot hinv hlt

/-- **Sharpness witness for the `< 2` local uniqueness threshold**: on `ℝ`, `F x = x - x ^ 2`
satisfies `F 0 = 0`, `F 1 = 0`, `L = 2` globally, `‖(fderiv ℝ F 1).inverse‖ = 1`, and
`L * ‖(fderiv ℝ F 1).inverse‖ * ‖1 - 0‖ = 2`, while `1 ≠ 0`. -/
theorem exists_local_uniqueness_sharpness_witness :
    ∃ (F : ℝ → ℝ) (uStar u : ℝ),
      u ≠ uStar ∧ F uStar = 0 ∧ F u = 0 ∧
      (∀ z : ℝ, DifferentiableAt ℝ F z) ∧
      (∀ u₁ u₂ : ℝ, ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ 2 * ‖u₁ - u₂‖) ∧
      (fderiv ℝ F u).IsInvertible ∧
      2 * ‖(fderiv ℝ F u).inverse‖ * ‖u - uStar‖ = 2 := by
  let F : ℝ → ℝ := fun x ↦ x - x ^ 2
  have hderiv : ∀ x : ℝ, HasDerivAt F (1 - 2 * x) x := fun x ↦ by
    simpa [F] using (hasDerivAt_id x).fun_sub (hasDerivAt_pow 2 x)
  have hfderiv : ∀ x : ℝ, fderiv ℝ F x = ContinuousLinearMap.toSpanSingleton ℝ (1 - 2 * x) :=
    fun x ↦ (hderiv x).hasFDerivAt.fderiv
  have hlip : ∀ u₁ u₂ : ℝ, ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ 2 * ‖u₁ - u₂‖ := fun u₁ u₂ ↦ by
    rw [hfderiv u₁, hfderiv u₂]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs]
    exact (calc
      |v * (1 - 2 * u₁) - v * (1 - 2 * u₂)| = |-(2 * (u₁ - u₂) * v)| := by congr 1; ring
      _ = 2 * |u₁ - u₂| * |v| := by rw [abs_neg, abs_mul, abs_mul]; norm_num).le
  have hf1 : fderiv ℝ F 1 = (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hfderiv 1]; ext; norm_num
  have hinv1 : (fderiv ℝ F 1).IsInvertible := by
    rw [hf1]
    exact (ContinuousLinearMap.isInvertible_smul_iff (c := (-1 : ℝ)) (by norm_num)
      (f := ContinuousLinearMap.id ℝ ℝ)).mpr (by
        simpa using (ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ ℝ)))
  have hnorm_inv1 : ‖(fderiv ℝ F 1).inverse‖ = 1 := by
    rw [hf1, ContinuousLinearMap.inverse_smul, ContinuousLinearMap.inverse_id,
      show ((-1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) = -ContinuousLinearMap.id ℝ ℝ by
        ext; norm_num, norm_neg, ContinuousLinearMap.norm_id]
  refine ⟨F, 0, 1, one_ne_zero, by simp [F], by simp [F],
    fun z ↦ (hderiv z).differentiableAt, hlip, hinv1, ?_⟩
  rw [hnorm_inv1]; norm_num

end StepFour

/-! ### 3. Specialization to `C(Set.Icc (0 : ℝ) T, ℝ)` -/

section ContinuousMapIcc

private lemma completeSpace_continuousMap_Icc (T : ℝ) :
    CompleteSpace C(Set.Icc (0 : ℝ) T, ℝ) :=
  (completeSpace_congr (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact
    (Set.Icc (0 : ℝ) T) ℝ)).mpr inferInstance

/-- **Function-space Newton–Kantorovich quadratic convergence on `C(Set.Icc (0 : ℝ) T, ℝ)`
(iterate-supremum form)**: specializes `newtonIter_quadratic_convergence_of_sSup` to the Banach
space of continuous real functions on `[0, T]` with the supremum norm. -/
theorem continuousMap_newtonIter_quadratic_convergence_of_sSup
    {T : ℝ} {F : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)}
    {uStar u₀ : C(Set.Icc (0 : ℝ) T, ℝ)} {r L : ℝ}
    (hroot : F uStar = 0)
    (hDiff : ∀ u ∈ Metric.closedBall uStar r, DifferentiableAt ℝ F u)
    (hInv : ∀ u ∈ Metric.closedBall uStar r, (fderiv ℝ F u).IsInvertible)
    (hLip : ∀ u₁ ∈ Metric.closedBall uStar r, ∀ u₂ ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖)
    (hL : 0 ≤ L) (hu₀ : u₀ ∈ Metric.closedBall uStar r)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖))
    (hinit : L * sSup (Set.range fun n : ℕ ↦
        ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) * ‖u₀ - uStar‖ < 1) :
    IsNewtonQuadraticConvergenceAt F uStar u₀ r L
      (sSup (Set.range fun n : ℕ ↦ ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖)) := by
  let : CompleteSpace C(Set.Icc (0 : ℝ) T, ℝ) := completeSpace_continuousMap_Icc T
  exact newtonIter_quadratic_convergence_of_sSup hroot hDiff hInv hLip hL hu₀ hbdd hinit

/-- **Function-space Newton–Kantorovich quadratic convergence on `C(Set.Icc (0 : ℝ) T, ℝ)`
(uniform neighborhood bound form)**: specializes `newtonIter_quadratic_convergence_of_ball_bound` to
`C(Set.Icc (0 : ℝ) T, ℝ)`. -/
theorem continuousMap_newtonIter_quadratic_convergence_of_ball_bound
    {T : ℝ} {F : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)}
    {uStar u₀ : C(Set.Icc (0 : ℝ) T, ℝ)} {r L M : ℝ}
    (hroot : F uStar = 0)
    (hDiff : ∀ u ∈ Metric.closedBall uStar r, DifferentiableAt ℝ F u)
    (hInv : ∀ u ∈ Metric.closedBall uStar r, (fderiv ℝ F u).IsInvertible)
    (hM : ∀ u ∈ Metric.closedBall uStar r, ‖(fderiv ℝ F u).inverse‖ ≤ M)
    (hLip : ∀ u₁ ∈ Metric.closedBall uStar r, ∀ u₂ ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖)
    (hL : 0 ≤ L) (hu₀ : u₀ ∈ Metric.closedBall uStar r)
    (hinit : L * M * ‖u₀ - uStar‖ < 1) :
    IsNewtonQuadraticConvergenceAt F uStar u₀ r L M := by
  let : CompleteSpace C(Set.Icc (0 : ℝ) T, ℝ) := completeSpace_continuousMap_Icc T
  exact newtonIter_quadratic_convergence_of_ball_bound hroot hDiff hInv hM hLip hL hu₀ hinit

end ContinuousMapIcc

end Papers.arxiv_2510_27302
