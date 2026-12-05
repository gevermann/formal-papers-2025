module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Kemajou-Brown, Romario Gildas Foko
   Tiomela, Olawale Nasiru Lawal, Samson Adekola Alagbe, Serges Love Teutu Talla, "Optimal
   Control of Covid-19 Interventions in Public Health Management", arXiv:2505.18209,
   https://arxiv.org/abs/2505.18209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18209.Model

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# COVID-19 Carathéodory Flow, Backward Adjoint ODE, and Variational State Elimination

Global Carathéodory state flow (`covidTraj`), forward invariance of `ODE.massSimplex (Fin 7) p.N`,
quantitative $L^1$ trajectory stability, backward adjoint ODE (`covidAdjointTraj`), and the
first-order Pontryagin variational state-elimination bound for the seven-compartment COVID-19
optimal control model of Kemajou-Brown et al. (`arXiv:2505.18209v1`), proved under standard Lean
axioms.

## Main declarations

- `clampedCovidField`, `isCaratheodoryLipschitzOn_clampedCovidField`, `covidTraj`,
  `covidTraj_mem_massSimplex`, `covidTraj_mem_boxCube`, `covidTraj_eq_add_intervalIntegral`,
  `norm_covidTraj_sub_le`.
- `isCaratheodoryLipschitzOn_covidAdjoint`, `covidAdjointTraj`, `covidAdjointTraj_terminal`,
  `continuousOn_covidAdjointTraj`, `covidAdjointTraj_eq_add_intervalIntegral`,
  `ae_hasDerivAt_covidAdjointTraj`, `covid_adjoint_firstOrder_bound`.

## Source correspondence

- `Optimal_Control_Max.tex` (Section `\ref{optim}` and Section
  3.2): Carathéodory well-posedness and positivity (`covidTraj_mem_massSimplex`), backward
  adjoint equations (`covidAdjointTraj_eq_add_intervalIntegral`,
  `ae_hasDerivAt_covidAdjointTraj`), and Pontryagin variational state elimination
  (`covid_adjoint_firstOrder_bound`).

## Formalization Notes

- None beyond the control-box `uMax ≤ 1 / 4` restriction documented in
  `Papers/arxiv_2505_18209/Model.lean`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2505_18209

/-! ### Clamped Carathéodory flow, simplex invariance, and $L^1$ stability -/

section CaratheodoryFlow

/-- Globally defined clamped Carathéodory vector field extending `covidField p · (u t)`. -/
noncomputable def clampedCovidField (p : CovidParams) (u : ℝ → (Fin 9 → ℝ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  covidField p (ODE.clampCube p.hN.le x) (clampControl p.huMax0 (u t))

lemma clampedCovidField_def (p : CovidParams) (u : ℝ → (Fin 9 → ℝ)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    clampedCovidField p u t x =
      covidField p (ODE.clampCube p.hN.le x) (clampControl p.huMax0 (u t)) := rfl

@[simp] lemma clampedCovidField_zero (p : CovidParams) (u : ℝ → (Fin 9 → ℝ)) (t : ℝ) :
    clampedCovidField p u t 0 = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 7)) ∈ ODE.boxCube (Fin 7) 0 p.N :=
    fun _ ↦ ⟨le_rfl, p.hN.le⟩
  rw [clampedCovidField_def, ODE.clampCube_eq_self p.hN.le h0, covidField_zero_state]

lemma clampedCovidField_eq_of_mem {p : CovidParams} {u : ℝ → (Fin 9 → ℝ)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 7)} (hx : x ∈ ODE.boxCube (Fin 7) 0 p.N)
    (hu : u t ∈ controlBox p.uMax) : clampedCovidField p u t x = covidField p x (u t) := by
  rw [clampedCovidField_def, ODE.clampCube_eq_self p.hN.le hx, clampControl_eq_self p.huMax0 hu]

theorem isCaratheodoryLipschitzOn_clampedCovidField (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → (Fin 9 → ℝ)} (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    ODE.IsCaratheodoryLipschitzOn (clampedCovidField p u) 0 T
      (fun _ ↦ (covidLipBound p : ℝ)) := by
  refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ (covidLipBound p).2, fun x ↦ ?_, ?_, Eventually.of_forall ?_⟩
  · exact ((continuous_covidField_control p (ODE.clampCube p.hN.le x)).comp
      (continuous_clampControl p.huMax0)).comp_aestronglyMeasurable hu
  · simpa only [clampedCovidField_zero] using integrableOn_zero
  · intro t x y
    have hlip := (lipschitzOnWith_covidField_boxCube (p := p)
      (clampControl_mem_controlBox p.huMax0 (u t))).dist_le_mul
      (ODE.clampCube p.hN.le x) (ODE.clampCube_mem_boxCube p.hN.le x)
      (ODE.clampCube p.hN.le y) (ODE.clampCube_mem_boxCube p.hN.le y)
    have hclamp : dist (ODE.clampCube p.hN.le x) (ODE.clampCube p.hN.le y) ≤ dist x y := by
      simpa only [NNReal.coe_one, one_mul] using
        (ODE.lipschitzWith_one_clampCube p.hN.le).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at hlip hclamp
    exact hlip.trans (mul_le_mul_of_nonneg_left hclamp (covidLipBound p).2)

/-- Unique global Carathéodory trajectory on `[0, T]` starting at `x₀` under control `u`. -/
noncomputable def covidTraj (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    ℝ → EuclideanSpace ℝ (Fin 7) :=
  (isCaratheodoryLipschitzOn_clampedCovidField p hT hu).forwardSol x₀

@[simp, grind =] theorem covidTraj_initial (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    covidTraj p hT x₀ u hu 0 = x₀ :=
  (isCaratheodoryLipschitzOn_clampedCovidField p hT hu).forwardSol_initial x₀
theorem continuousOn_covidTraj (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    ContinuousOn (covidTraj p hT x₀ u hu) (Icc 0 T) :=
  (isCaratheodoryLipschitzOn_clampedCovidField p hT hu).continuousOn_forwardSol x₀
theorem absolutelyContinuousOnInterval_covidTraj (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    AbsolutelyContinuousOnInterval (covidTraj p hT x₀ u hu) 0 T :=
  (isCaratheodoryLipschitzOn_clampedCovidField p hT hu).absolutelyContinuousOnInterval_forwardSol
    x₀

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [min_eq_left hr.le]
    refine (by convert hasDerivAt_pow 2 r using 1; ring :
        HasDerivAt (fun s ↦ s ^ 2) (2 * r) r).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0 <;> simp [h0, abs_nonneg h]
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _))
          (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · rw [min_eq_right hr.le, mul_zero]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]

private lemma lipschitzOnWith_sq_min_zero {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (2 * R).toNNReal (fun r : ℝ ↦ (min r 0) ^ 2) (Icc (-R) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg zero_le_two hR)]
  have ha0 : |min a 0| ≤ R :=
    abs_le.mpr ⟨le_min ha.1 (neg_nonpos.mpr hR), (min_le_right _ _).trans hR⟩
  have hb0 : |min b 0| ≤ R :=
    abs_le.mpr ⟨le_min hb.1 (neg_nonpos.mpr hR), (min_le_right _ _).trans hR⟩
  have hlip : |min a 0 - min b 0| ≤ |a - b| := by
    simpa [Real.dist_eq] using
      ((LipschitzWith.id.min (LipschitzWith.const (0 : ℝ))).dist_le_mul a b)
  rw [show (min a 0) ^ 2 - (min b 0) ^ 2 = (min a 0 + min b 0) * (min a 0 - min b 0) by ring,
    abs_mul]
  exact (mul_le_mul (abs_add_le _ _) hlip (abs_nonneg _) (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (add_le_add ha0 hb0) (abs_nonneg _)).trans_eq (by ring))

/-- **Forward invariance of `ODE.massSimplex (Fin 7) p.N`** along `covidTraj` for any measurable
control `u`. -/
theorem covidTraj_mem_massSimplex (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    ∀ t ∈ Icc 0 T, covidTraj p hT x₀ u hu t ∈ ODE.massSimplex (Fin 7) p.N := by
  set hf := isCaratheodoryLipschitzOn_clampedCovidField p hT hu
  set x := covidTraj p hT x₀ u hu
  have hx_cont : ContinuousOn x (Icc 0 T) := hf.continuousOn_forwardSol x₀
  have hx_ac := hf.absolutelyContinuousOnInterval_forwardSol x₀
  have hx_deriv := hf.ae_hasDerivAt_forwardSol x₀
  have hx_eq := hf.forwardSol_eq_add_intervalIntegral x₀
  have hfx_int := hf.integrableOn_comp hx_cont
  let massCLM : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ := ∑ i : Fin 7, EuclideanSpace.proj i
  have hmass_apply (z : EuclideanSpace ℝ (Fin 7)) : massCLM z = ∑ i : Fin 7, z i := by
    simp [massCLM]
  have hmass : ∀ t ∈ Icc 0 T, ∑ i : Fin 7, x t i = p.N := fun t ht ↦ by
    have hii : IntervalIntegrable (fun s ↦ clampedCovidField p u s (hf.forwardSol x₀ s))
        volume 0 t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hfx_int.mono_set (Icc_subset_Icc_right ht.2))
    have hL := congrArg massCLM (hx_eq t ht)
    rw [map_add, ← massCLM.intervalIntegral_comp_comm hii, hmass_apply, hmass_apply, hx₀.2] at hL
    have hzero : ∀ s, massCLM (clampedCovidField p u s (hf.forwardSol x₀ s)) = 0 := fun s ↦ by
      rw [hmass_apply, clampedCovidField_def]; exact covidField_sum_eq_zero p _ _
    simp only [hzero, intervalIntegral.integral_zero, add_zero] at hL; exact hL
  let E : ℝ → ℝ := fun t ↦ ∑ i : Fin 7, (min (x t i) 0) ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    have hcoord (i : Fin 7) : ContinuousOn (fun t ↦ x t i) (Icc 0 T) :=
      (EuclideanSpace.proj i).continuous.comp_continuousOn hx_cont
    have hterm (i : Fin 7) : ContinuousOn (fun t ↦ (min (x t i) 0) ^ 2) (Icc 0 T) := by
      have hi := hcoord i; fun_prop
    change ContinuousOn (fun t ↦ ∑ i : Fin 7, (min (x t i) 0) ^ 2) (Icc 0 T); fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  have hE_ac : AbsolutelyContinuousOnInterval E 0 T := by
    have hterm_ac (i : Fin 7) :
        AbsolutelyContinuousOnInterval (fun t ↦ (min (x t i) 0) ^ 2) 0 T := by
      have hmap : MapsTo (fun t ↦ x t i) (uIcc 0 T) (Icc (-max M 0) (max M 0)) := fun t ht ↦ by
        rw [uIcc_of_le hT] at ht
        have h1 : |x t i| ≤ ‖x t‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x t) i
        exact abs_le.mp (h1.trans ((hM t ht).trans (le_max_left M 0)))
      have hprojLip := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) i).lipschitzWith
      exact (lipschitzOnWith_sq_min_zero (le_max_right M 0)).comp_absolutelyContinuousOnInterval
        hmap (hprojLip.comp_absolutelyContinuousOnInterval hx_ac)
    change AbsolutelyContinuousOnInterval (fun t ↦ ∑ i : Fin 7, (min (x t i) 0) ^ 2) 0 T
    rw [show (fun t ↦ ∑ i : Fin 7, (min (x t i) 0) ^ 2) =
      ∑ i ∈ (Finset.univ : Finset (Fin 7)), (fun t ↦ (min (x t i) 0) ^ 2) from by ext t; simp]
    exact Finset.sum_induction _ (fun f ↦ AbsolutelyContinuousOnInterval f 0 T)
      (fun _ _ hf hg ↦ hf.add hg)
      (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
      fun i _ ↦ hterm_ac i
  have hE_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt E (2 * ∑ i : Fin 7, min (x t i) 0 * clampedCovidField p u t (x t) i) t := by
    filter_upwards [hx_deriv] with t ht
    have hxi (i : Fin 7) :
        HasDerivAt (fun s ↦ x s i) (clampedCovidField p u t (x t) i) t := by
      dsimp only [x, covidTraj]
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t ht
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (hasDerivAt_sq_min_zero (x t i)).comp t (hxi i)
    exact hsum.congr_deriv (by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hE_ineq (t : ℝ) : 2 * ∑ i : Fin 7, min (x t i) 0 * clampedCovidField p u t (x t) i ≤
      (2 * (covidLipBound p : ℝ)) * E t := by
    let yPos : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 (fun i ↦ max (x t i) 0)
    have hdiff (i : Fin 7) : (x t - yPos) i = min (x t i) 0 := by
      change x t i - max (x t i) 0 = min (x t i) 0
      rcases le_total (x t i) 0 with hle | hge
      · rw [max_eq_right hle, min_eq_left hle, sub_zero]
      · rw [max_eq_left hge, min_eq_right hge, sub_self]
    have hnorm_sq : ‖x t - yPos‖ ^ 2 = E t := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiff]
    have hsum_le : ∑ i, min (x t i) 0 * clampedCovidField p u t (x t) i ≤
        ⟪x t - yPos, clampedCovidField p u t (x t) - clampedCovidField p u t yPos⟫ := by
      calc ∑ i, min (x t i) 0 * clampedCovidField p u t (x t) i
        _ ≤ ∑ i, min (x t i) 0 *
              (clampedCovidField p u t (x t) i - clampedCovidField p u t yPos i) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hterm : min (x t i) 0 * clampedCovidField p u t yPos i ≤ 0 := by
                rcases lt_or_ge (x t i) 0 with hlt | hge
                · refine mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) ?_
                  rw [clampedCovidField_def]
                  exact covidField_inward (clampControl_mem_controlBox p.huMax0 (u t))
                    (fun j ↦ (ODE.clampCube_mem_boxCube p.hN.le yPos j).1) i
                    (ODE.clampCube_apply_eq_left_of_le p.hN.le
                      (by simp [yPos, max_eq_right hlt.le]))
                · rw [min_eq_right hge, zero_mul]
              linarith
        _ = ⟪x t - yPos, clampedCovidField p u t (x t) - clampedCovidField p u t yPos⟫ := by
            rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
              rw [RCLike.inner_apply, conj_trivial, hdiff i, PiLp.sub_apply, mul_comm]
    have hlip : ‖clampedCovidField p u t (x t) - clampedCovidField p u t yPos‖ ≤
        (covidLipBound p : ℝ) * ‖x t - yPos‖ := by
      have h := (lipschitzOnWith_covidField_boxCube (p := p)
        (clampControl_mem_controlBox p.huMax0 (u t))).dist_le_mul
        (ODE.clampCube p.hN.le (x t)) (ODE.clampCube_mem_boxCube p.hN.le (x t))
        (ODE.clampCube p.hN.le yPos) (ODE.clampCube_mem_boxCube p.hN.le yPos)
      have hc : dist (ODE.clampCube p.hN.le (x t)) (ODE.clampCube p.hN.le yPos) ≤
          dist (x t) yPos := by
        simpa only [NNReal.coe_one, one_mul] using
          (ODE.lipschitzWith_one_clampCube p.hN.le).dist_le_mul (x t) yPos
      rw [dist_eq_norm, dist_eq_norm] at h hc
      exact h.trans (mul_le_mul_of_nonneg_left hc (covidLipBound p).2)
    have hcs := (real_inner_le_norm (x t - yPos) _).trans
      (mul_le_mul_of_nonneg_left hlip (norm_nonneg _))
    rw [show ‖x t - yPos‖ * ((covidLipBound p : ℝ) * ‖x t - yPos‖) =
      (covidLipBound p : ℝ) * E t by rw [← hnorm_sq]; ring] at hcs
    linarith
  have hE_int : ∀ t ∈ Icc 0 T,
      E t ≤ 0 + ∫ s in (0 : ℝ)..t, (2 * (covidLipBound p : ℝ)) * E s := fun t ht ↦ by
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hE_ac_t := hE_ac.mono hsub
    have hE0 : E 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [show x 0 i = x₀ i by simp [x], min_eq_right (hx₀.1 i), zero_pow two_ne_zero]
    have hftc : E t - E 0 = ∫ s in (0 : ℝ)..t, deriv E s := hE_ac_t.integral_deriv_eq_sub.symm
    have hd_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv E s ≤ (2 * (covidLipBound p : ℝ)) * E s :=
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hE_deriv).mono fun s hs ↦ by
        rw [hs.deriv]; exact hE_ineq s
    have hmul_int : IntervalIntegrable (fun s ↦ (2 * (covidLipBound p : ℝ)) * E s) volume 0 t :=
      ((hE_cont.mono (Icc_subset_Icc_right ht.2)).const_mul _).intervalIntegrable_of_Icc ht.1
    linarith [intervalIntegral.integral_mono_ae_restrict ht.1 hE_ac_t.intervalIntegrable_deriv
      hmul_int hd_ae]
  have hE_gron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hE_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two (covidLipBound p).2) hE_int
  intro t ht
  refine ⟨fun i ↦ ?_, hmass t ht⟩
  have hEt0 : E t = 0 := le_antisymm (by simpa only [zero_mul] using hE_gron t ht)
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hsq0 : (min (x t i) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hEt0 i (Finset.mem_univ i)
  exact min_eq_right_iff.mp (sq_eq_zero_iff.mp hsq0)

theorem covidTraj_mem_boxCube (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    ∀ t ∈ Icc 0 T, covidTraj p hT x₀ u hu t ∈ ODE.boxCube (Fin 7) 0 p.N := fun t ht ↦
  ODE.massSimplex_subset_boxCube (Fin 7) p.N (covidTraj_mem_massSimplex p hT hx₀ hu t ht)

theorem covidTraj_eq_add_intervalIntegral (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    ∀ t ∈ Icc 0 T, covidTraj p hT x₀ u hu.1 t =
      x₀ + ∫ s in (0 : ℝ)..t, covidField p (covidTraj p hT x₀ u hu.1 s) (u s) := by
  intro t ht
  change (isCaratheodoryLipschitzOn_clampedCovidField p hT hu.1).forwardSol x₀ t = _
  rw [(isCaratheodoryLipschitzOn_clampedCovidField p hT hu.1).forwardSol_eq_add_intervalIntegral
    x₀ t ht]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.2] with s hsu hst
  rw [uIoc_of_le ht.1] at hst
  have hsT : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
  exact clampedCovidField_eq_of_mem (covidTraj_mem_boxCube p hT hx₀ hu.1 s hsT) (hsu hsT)

theorem integrableOn_covidField_traj (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    IntegrableOn (fun s ↦ covidField p (covidTraj p hT x₀ u hu.1 s) (u s)) (Icc 0 T) := by
  refine ((isCaratheodoryLipschitzOn_clampedCovidField p hT hu.1).integrableOn_comp
    (continuousOn_covidTraj p hT x₀ u hu.1)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hu.2] with s hs hsu
  exact clampedCovidField_eq_of_mem (covidTraj_mem_boxCube p hT hx₀ hu.1 s hs) hsu

theorem ae_hasDerivAt_covidTraj (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (covidTraj p hT x₀ u hu.1)
      (covidField p (covidTraj p hT x₀ u hu.1 t) (u t)) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    (integrableOn_covidField_traj p hT hx₀ hu)).mpr fun t ht ↦ by
      rw [covidTraj_initial]; exact covidTraj_eq_add_intervalIntegral p hT hx₀ hu t ht).2

theorem eqOn_covidTraj_of_eq_add_intervalIntegral (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u)
    {y : ℝ → EuclideanSpace ℝ (Fin 7)} (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_box : ∀ t ∈ Icc 0 T, y t ∈ ODE.boxCube (Fin 7) 0 p.N)
    (hy_sol : ∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t, covidField p (y s) (u s)) :
    EqOn y (covidTraj p hT x₀ u hu.1) (Icc 0 T) := by
  have hcl := isCaratheodoryLipschitzOn_clampedCovidField p hT hu.1
  refine hcl.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont fun t ht ↦ ?_
  rw [hy_sol t ht]; congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.2] with s hsu hst
  rw [uIoc_of_le ht.1] at hst
  have hsT : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
  exact (clampedCovidField_eq_of_mem (hy_box s hsT) (hsu hsT)).symm

/-- Quantitative $L^1$ stability of COVID-19 trajectories with respect to admissible controls. -/
theorem norm_covidTraj_sub_le (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u₁ u₀ : ℝ → (Fin 9 → ℝ)} (hu₁ : IsAdmissibleControl p.uMax T u₁)
    (hu₀ : IsAdmissibleControl p.uMax T u₀) :
    ∀ t ∈ Icc 0 T,
      ‖covidTraj p hT x₀ u₁ hu₁.1 t - covidTraj p hT x₀ u₀ hu₀.1 t‖ ≤
        (covidControlOpBound p * Real.exp ((covidLipBound p : ℝ) * T)) *
          ∫ s in (0 : ℝ)..T, ‖u₁ s - u₀ s‖ := by
  set x₁ := covidTraj p hT x₀ u₁ hu₁.1; set x₀_traj := covidTraj p hT x₀ u₀ hu₀.1
  set hf₁ := isCaratheodoryLipschitzOn_clampedCovidField p hT hu₁.1
  set hf₀ := isCaratheodoryLipschitzOn_clampedCovidField p hT hu₀.1
  have hsub := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₁
    (continuousOn_covidTraj p hT x₀ u₁ hu₁.1) (continuousOn_covidTraj p hT x₀ u₀ hu₀.1)
    (hf₀.integrableOn_comp (continuousOn_covidTraj p hT x₀ u₀ hu₀.1))
    (fun r hr ↦ by rw [covidTraj_initial]; exact hf₁.forwardSol_eq_add_intervalIntegral x₀ r hr)
    (fun r hr ↦ by
      rw [covidTraj_initial]; exact hf₀.forwardSol_eq_add_intervalIntegral x₀ r hr)
  intro t ht
  have h1 := hsub t ht
  rw [covidTraj_initial, covidTraj_initial, sub_self, norm_zero, zero_add] at h1
  have hdiff_pt : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      ‖clampedCovidField p u₁ s (x₀_traj s) - clampedCovidField p u₀ s (x₀_traj s)‖ ≤
        covidControlOpBound p * ‖u₁ s - u₀ s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu₁.2, hu₀.2] with s hs hsu₁ hsu₀
    have hbox := covidTraj_mem_boxCube p hT hx₀ hu₀.1 s hs
    rw [clampedCovidField_eq_of_mem hbox hsu₁, clampedCovidField_eq_of_mem hbox hsu₀,
      covidField_eq_affine, covidField_eq_affine, add_sub_add_left_eq_sub, ← map_sub]
    exact norm_covidControlMatrix_le_linear hbox (u₁ s - u₀ s)
  have hdiff_int : IntervalIntegrable
      (fun s ↦ ‖clampedCovidField p u₁ s (x₀_traj s) - clampedCovidField p u₀ s (x₀_traj s)‖)
      volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (((hf₁.integrableOn_comp (continuousOn_covidTraj p hT x₀ u₀ hu₀.1)).sub
        (hf₀.integrableOn_comp (continuousOn_covidTraj p hT x₀ u₀ hu₀.1))).norm)
  have hu_int : IntervalIntegrable (fun s ↦ covidControlOpBound p * ‖u₁ s - u₀ s‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (((hu₁.integrableOn p.huMax0).sub (hu₀.integrableOn p.huMax0)).norm.const_mul _)
  have hint_t : (∫ s in (0 : ℝ)..t,
        ‖clampedCovidField p u₁ s (x₀_traj s) - clampedCovidField p u₀ s (x₀_traj s)‖) ≤
      covidControlOpBound p * ∫ s in (0 : ℝ)..T, ‖u₁ s - u₀ s‖ :=
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hdiff_int).trans
      ((intervalIntegral.integral_mono_ae_restrict hT hdiff_int hu_int hdiff_pt).trans_eq
        (intervalIntegral.integral_const_mul _ _))
  dsimp only [x₀_traj] at hint_t
  have hexp_le : Real.exp (∫ s in (0 : ℝ)..t, (covidLipBound p : ℝ)) ≤
      Real.exp ((covidLipBound p : ℝ) * T) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left ht.2 (covidLipBound p).2
  have hnonneg_int : 0 ≤ covidControlOpBound p * ∫ s in (0 : ℝ)..T, ‖u₁ s - u₀ s‖ :=
    mul_nonneg (covidControlOpBound_nonneg p)
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)
  exact (h1.trans (mul_le_mul hint_t hexp_le (Real.exp_nonneg _) hnonneg_int)).trans_eq (by ring)

end CaratheodoryFlow

/-! ### Backward adjoint ODE and variational state elimination -/

section AdjointAndVariation

private lemma aestronglyMeasurable_covidTrajJacobian (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) {u : ℝ → (Fin 9 → ℝ)}
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    AEStronglyMeasurable (fun t ↦ covidStateJacobian p (covidTraj p hT x₀ u hu t) (u t))
      (volume.restrict (Icc 0 T)) :=
  aestronglyMeasurable_covidStateJacobian_comp p
    ((continuousOn_covidTraj p hT x₀ u hu).aestronglyMeasurable measurableSet_Icc) hu

private lemma integrableOn_norm_covidTrajJacobian (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    IntegrableOn (fun t ↦ ‖covidStateJacobian p (covidTraj p hT x₀ u hu.1 t) (u t)‖)
      (Icc 0 T) := by
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := covidJacBound p)).mono'
    (aestronglyMeasurable_covidTrajJacobian p hT x₀ hu.1).norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hu.2] with s hs hsu
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact opNorm_covidStateJacobian_le_on_boxCube (covidTraj_mem_boxCube p hT hx₀ hu.1 s hs) hsu

theorem isCaratheodoryLipschitzOn_covidAdjoint (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u)
    {g_x : ℝ → EuclideanSpace ℝ (Fin 7)} (hgx : IntegrableOn g_x (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t q ↦ -(covidStateJacobian p (covidTraj p hT x₀ u hu.1 t) (u t)).adjoint q - g_x t)
      0 T (fun t ↦ ‖covidStateJacobian p (covidTraj p hT x₀ u hu.1 t) (u t)‖) :=
  ODE.isCaratheodoryLipschitzOn_neg_adjoint hT
    (aestronglyMeasurable_covidTrajJacobian p hT x₀ hu.1)
    (integrableOn_norm_covidTrajJacobian p hT hx₀ hu) hgx

/-- Unique backward adjoint Carathéodory trajectory on `[0, T]` with terminal condition `α(T) = 0`,
solving `α'(t) = -D_x f(x(t), u(t))^* α(t) - g_x(t)` a.e. -/
noncomputable def covidAdjointTraj (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u)
    {g_x : ℝ → EuclideanSpace ℝ (Fin 7)} (hgx : IntegrableOn g_x (Icc 0 T)) :
    ℝ → EuclideanSpace ℝ (Fin 7) :=
  (isCaratheodoryLipschitzOn_covidAdjoint p hT hx₀ hu hgx).backwardSol 0

@[simp, grind =] theorem covidAdjointTraj_terminal (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u)
    {g_x : ℝ → EuclideanSpace ℝ (Fin 7)} (hgx : IntegrableOn g_x (Icc 0 T)) :
    covidAdjointTraj p hT hx₀ hu hgx T = 0 :=
  (isCaratheodoryLipschitzOn_covidAdjoint p hT hx₀ hu hgx).backwardSol_terminal 0

theorem continuousOn_covidAdjointTraj (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u)
    {g_x : ℝ → EuclideanSpace ℝ (Fin 7)} (hgx : IntegrableOn g_x (Icc 0 T)) :
    ContinuousOn (covidAdjointTraj p hT hx₀ hu hgx) (Icc 0 T) :=
  (isCaratheodoryLipschitzOn_covidAdjoint p hT hx₀ hu hgx).continuousOn_backwardSol 0

/-- Backward integral equation satisfied by `covidAdjointTraj` on `[0, T]`. -/
theorem covidAdjointTraj_eq_add_intervalIntegral (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u)
    {g_x : ℝ → EuclideanSpace ℝ (Fin 7)} (hgx : IntegrableOn g_x (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, covidAdjointTraj p hT hx₀ hu hgx t =
      ∫ s in t..T, ((covidStateJacobian p (covidTraj p hT x₀ u hu.1 s) (u s)).adjoint
        (covidAdjointTraj p hT hx₀ hu hgx s) + g_x s) := by
  intro t ht
  change (isCaratheodoryLipschitzOn_covidAdjoint p hT hx₀ hu hgx).backwardSol 0 t = _
  rw [(isCaratheodoryLipschitzOn_covidAdjoint p hT hx₀ hu hgx).backwardSol_eq_sub_intervalIntegral
    0 t ht, zero_sub, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [covidAdjointTraj]; abel

/-- Almost-everywhere backward adjoint differential equation for `covidAdjointTraj` on `[0, T]`. -/
theorem ae_hasDerivAt_covidAdjointTraj (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u)
    {g_x : ℝ → EuclideanSpace ℝ (Fin 7)} (hgx : IntegrableOn g_x (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (covidAdjointTraj p hT hx₀ hu hgx)
        (-(covidStateJacobian p (covidTraj p hT x₀ u hu.1 t) (u t)).adjoint
          (covidAdjointTraj p hT hx₀ hu hgx t) - g_x t) t :=
  (isCaratheodoryLipschitzOn_covidAdjoint p hT hx₀ hu hgx).ae_hasDerivAt_backwardSol 0

theorem eqOn_covidAdjointTraj_of_eq_add_intervalIntegral (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u)
    {g_x : ℝ → EuclideanSpace ℝ (Fin 7)} (hgx : IntegrableOn g_x (Icc 0 T))
    {q : ℝ → EuclideanSpace ℝ (Fin 7)} (hq_cont : ContinuousOn q (Icc 0 T))
    (hq_sol : ∀ t ∈ Icc 0 T, q t = ∫ s in t..T,
      ((covidStateJacobian p (covidTraj p hT x₀ u hu.1 s) (u s)).adjoint (q s) + g_x s)) :
    EqOn q (covidAdjointTraj p hT hx₀ hu hgx) (Icc 0 T) := by
  have hadj := isCaratheodoryLipschitzOn_covidAdjoint p hT hx₀ hu hgx
  refine hadj.eqOn_backwardSol_of_eq_sub_intervalIntegral hq_cont fun t ht ↦ ?_
  rw [hq_sol t ht, zero_sub, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun s _ ↦ by abel

private lemma intervalIntegrable_inner_of_continuousOn_integrableOn {a b : ℝ} (hab : a ≤ b)
    {φ f : ℝ → EuclideanSpace ℝ (Fin 7)} (hφ : ContinuousOn φ (Icc a b))
    (hf : IntegrableOn f (Icc a b)) :
    IntervalIntegrable (fun t ↦ inner ℝ (φ t) (f t)) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((hf.norm.const_mul (max M 0)).mono'
      (continuous_inner.comp_aestronglyMeasurable₂
        (hφ.aestronglyMeasurable measurableSet_Icc) hf.aestronglyMeasurable) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (abs_real_inner_le_norm (φ s) (f s)).trans
    (mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))

/-- **First-order Pontryagin variational state-elimination bound.** For any reference admissible
control `u₀` and any `g_x ∈ L¹([0, T])`, the linear state variation pairing
`∫ ⟪g_x, x_{u₁} - x_{u₀}⟫` agrees with the adjoint control pairing
`∫ ⟪α, covidControlMatrix p x_{u₀} (u₁ - u₀)⟫` up to `O((∫ ‖u₁ - u₀‖)²)`. -/
theorem covid_adjoint_firstOrder_bound (p : CovidParams) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u₀ : ℝ → (Fin 9 → ℝ)} (hu₀ : IsAdmissibleControl p.uMax T u₀)
    {g_x : ℝ → EuclideanSpace ℝ (Fin 7)} (hgx : IntegrableOn g_x (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u₁ : ℝ → (Fin 9 → ℝ)) (hu₁ : IsAdmissibleControl p.uMax T u₁),
        |(∫ t in (0 : ℝ)..T,
            inner ℝ (g_x t) (covidTraj p hT x₀ u₁ hu₁.1 t - covidTraj p hT x₀ u₀ hu₀.1 t)) -
          (∫ t in (0 : ℝ)..T,
            inner ℝ (covidAdjointTraj p hT hx₀ hu₀ hgx t)
              (covidControlMatrix p (covidTraj p hT x₀ u₀ hu₀.1 t) (u₁ t - u₀ t)))| ≤
          C * (∫ s in (0 : ℝ)..T, ‖u₁ s - u₀ s‖) ^ 2 := by
  set x₀_traj := covidTraj p hT x₀ u₀ hu₀.1
  set α := covidAdjointTraj p hT hx₀ hu₀ hgx
  have hα_cont : ContinuousOn α (Icc 0 T) := continuousOn_covidAdjointTraj p hT hx₀ hu₀ hgx
  obtain ⟨Mα, hMα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
  set M := max Mα 0
  set K_stab := covidControlOpBound p * Real.exp ((covidLipBound p : ℝ) * T)
  set K_rem := covidRemConst p * (T * K_stab ^ 2 + K_stab)
  have hM_nn : 0 ≤ M := le_max_right Mα 0
  have hKstab_nn : 0 ≤ K_stab := mul_nonneg (covidControlOpBound_nonneg p) (Real.exp_nonneg _)
  have hKrem_nn : 0 ≤ K_rem :=
    mul_nonneg (covidRemConst_nonneg p) (add_nonneg (mul_nonneg hT (sq_nonneg _)) hKstab_nn)
  refine ⟨M * K_rem, mul_nonneg hM_nn hKrem_nn, fun u₁ hu₁ ↦ ?_⟩
  set x₁ := covidTraj p hT x₀ u₁ hu₁.1
  set y : ℝ → EuclideanSpace ℝ (Fin 7) := fun t ↦ x₁ t - x₀_traj t
  set A : ℝ → EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
    fun t ↦ covidStateJacobian p (x₀_traj t) (u₀ t)
  set B : ℝ → EuclideanSpace ℝ (Fin 7) := fun t ↦ covidControlMatrix p (x₀_traj t) (u₁ t - u₀ t)
  set rem : ℝ → EuclideanSpace ℝ (Fin 7) :=
    fun t ↦ covidFieldRem p (x₀_traj t) (x₁ t) (u₀ t) (u₁ t)
  have hA_meas := aestronglyMeasurable_covidTrajJacobian p hT x₀ hu₀.1
  have hAnorm := integrableOn_norm_covidTrajJacobian p hT hx₀ hu₀
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    (continuousOn_covidTraj p hT x₀ u₁ hu₁.1).sub (continuousOn_covidTraj p hT x₀ u₀ hu₀.1)
  have hf₁_int := integrableOn_covidField_traj p hT hx₀ hu₁
  have hf₀_int := integrableOn_covidField_traj p hT hx₀ hu₀
  have hAy_int : IntegrableOn (fun t ↦ A t (y t)) (Icc 0 T) := by
    obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
    refine (hAnorm.const_mul (max My 0)).mono'
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hA_meas.prodMk (hy_cont.aestronglyMeasurable measurableSet_Icc))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ((A s).le_opNorm (y s)).trans
      (mul_le_mul_of_nonneg_left ((hMy s hs).trans (le_max_left My 0)) (norm_nonneg _))
      |>.trans_eq (mul_comm _ _)
  have hsum_eq (t : ℝ) : A t (y t) + (B t + rem t) =
      covidField p (x₁ t) (u₁ t) - covidField p (x₀_traj t) (u₀ t) :=
    covidStateJacobian_add_controlMatrix_add_covidFieldRem p (x₀_traj t) (x₁ t) (u₀ t) (u₁ t)
  have hv_int : IntegrableOn (fun t ↦ B t + rem t) (Icc 0 T) := by
    rw [show (fun t ↦ B t + rem t) =
      fun t ↦ (covidField p (x₁ t) (u₁ t) - covidField p (x₀_traj t) (u₀ t)) - A t (y t) by
        ext t; rw [← hsum_eq t]; abel_nf]
    exact (hf₁_int.sub hf₀_int).sub hAy_int
  have hy_sol : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, (A s (y s) + (B s + rem s)) :=
    fun t ht ↦ by
      rw [show y 0 = 0 by simp [y, x₁, x₀_traj], zero_add]
      have hii1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hf₁_int.mono_set (Icc_subset_Icc_right ht.2))
      have hii0 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hf₀_int.mono_set (Icc_subset_Icc_right ht.2))
      simp_rw [hsum_eq]; rw [intervalIntegral.integral_sub hii1 hii0]
      dsimp only [y, x₁, x₀_traj]
      rw [covidTraj_eq_add_intervalIntegral p hT hx₀ hu₁ t ht,
        covidTraj_eq_add_intervalIntegral p hT hx₀ hu₀ t ht]; abel
  have hp_sol : ∀ t ∈ Icc 0 T, α t = α T + ∫ s in t..T, ((A s).adjoint (α s) + g_x s) :=
    fun t ht ↦ by
      dsimp only [α, A, x₀_traj]; rw [covidAdjointTraj_terminal, zero_add]
      exact covidAdjointTraj_eq_add_intervalIntegral p hT hx₀ hu₀ hgx t ht
  have hdual := ODE.inner_adjoint_sub_eq_integral hT hA_meas hAnorm hv_int hgx hy_cont hα_cont
    hy_sol hp_sol
  rw [show α T = 0 from covidAdjointTraj_terminal p hT hx₀ hu₀ hgx,
    show y 0 = 0 by simp [y, x₁, x₀_traj], inner_zero_left, inner_zero_right, sub_zero] at hdual
  have hB_int : IntegrableOn B (Icc 0 T) := by
    have hB_meas : AEStronglyMeasurable B (volume.restrict (Icc 0 T)) := by
      change AEStronglyMeasurable (fun t ↦ ∑ k : Fin 9, (u₁ t k - u₀ t k) •
        covidControlCol p (x₀_traj t) k) (volume.restrict (Icc 0 T))
      exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        (((continuous_apply k).comp_aestronglyMeasurable (hu₁.1.sub hu₀.1))).smul
          ((continuous_covidControlCol p k).comp_aestronglyMeasurable
            ((continuousOn_covidTraj p hT x₀ u₀ hu₀.1).aestronglyMeasurable measurableSet_Icc))
    refine (((hu₁.integrableOn p.huMax0).sub (hu₀.integrableOn p.huMax0)).norm.const_mul
      (covidControlOpBound p)).mono' hB_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact norm_covidControlMatrix_le_linear (covidTraj_mem_boxCube p hT hx₀ hu₀.1 s hs)
      (u₁ s - u₀ s)
  have hrem_int : IntegrableOn rem (Icc 0 T) := by
    have hsub_eq : rem = (fun t ↦ B t + rem t) - B := funext fun t ↦ (add_sub_cancel_left _ _).symm
    rw [hsub_eq]; exact hv_int.sub hB_int
  have hii_B := intervalIntegrable_inner_of_continuousOn_integrableOn hT hα_cont hB_int
  have hii_rem := intervalIntegrable_inner_of_continuousOn_integrableOn hT hα_cont hrem_int
  have hii_gy : IntervalIntegrable (fun t ↦ inner ℝ (g_x t) (y t)) volume 0 T := by
    simpa only [real_inner_comm] using
      intervalIntegrable_inner_of_continuousOn_integrableOn hT hy_cont hgx
  have hsplit : (∫ t in (0 : ℝ)..T, inner ℝ (g_x t) (y t)) -
      (∫ t in (0 : ℝ)..T, inner ℝ (α t) (B t)) = ∫ t in (0 : ℝ)..T, inner ℝ (α t) (rem t) := by
    have h1 : (fun t ↦ inner ℝ (α t) (B t + rem t) - inner ℝ (g_x t) (y t)) =
        fun t ↦ (inner ℝ (α t) (B t) + inner ℝ (α t) (rem t)) - inner ℝ (g_x t) (y t) := by
      ext t; rw [inner_add_right]
    rw [h1, intervalIntegral.integral_sub (hii_B.add hii_rem) hii_gy,
      intervalIntegral.integral_add hii_B hii_rem] at hdual
    linarith
  rw [hsplit]
  set D : ℝ := ∫ s in (0 : ℝ)..T, ‖u₁ s - u₀ s‖
  have hD_nn : 0 ≤ D := intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
  have hy_bd : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ K_stab * D := norm_covidTraj_sub_le p hT hx₀ hu₁ hu₀
  have hrem_pt : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ‖inner ℝ (α t) (rem t)‖ ≤
        M * (covidRemConst p * ((K_stab * D) ^ 2 + (K_stab * D) * ‖u₁ t - u₀ t‖)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu₀.2] with t ht htu₀
    have hr := norm_covidFieldRem_le p (covidTraj_mem_boxCube p hT hx₀ hu₀.1 t ht)
      (covidTraj_mem_boxCube p hT hx₀ hu₁.1 t ht) htu₀ (u₁ t)
    have hyt := hy_bd t ht
    have hle : ‖y t‖ ^ 2 + ‖y t‖ * ‖u₁ t - u₀ t‖ ≤
        (K_stab * D) ^ 2 + (K_stab * D) * ‖u₁ t - u₀ t‖ :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hyt 2)
        (mul_le_mul_of_nonneg_right hyt (norm_nonneg _))
    exact (abs_real_inner_le_norm (α t) (rem t)).trans ((mul_le_mul ((hMα t ht).trans
      (le_max_left Mα 0)) hr (norm_nonneg _) hM_nn).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hle (covidRemConst_nonneg p)) hM_nn))
  have hu_diff_ii : IntervalIntegrable (fun t ↦ ‖u₁ t - u₀ t‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (((hu₁.integrableOn p.huMax0).sub (hu₀.integrableOn p.huMax0)).norm)
  have hbd_ii : IntervalIntegrable (fun t ↦
      M * (covidRemConst p * ((K_stab * D) ^ 2 + (K_stab * D) * ‖u₁ t - u₀ t‖))) volume 0 T :=
    ((intervalIntegrable_const.add (hu_diff_ii.const_mul (K_stab * D))).const_mul
      (covidRemConst p)).const_mul M
  have hint_bd := (intervalIntegral.norm_integral_le_integral_norm hT).trans
    (intervalIntegral.integral_mono_ae_restrict hT hii_rem.norm hbd_ii hrem_pt)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hu_diff_ii.const_mul (K_stab * D)),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
    at hint_bd
  simpa only [Real.norm_eq_abs, D] using hint_bd.trans_eq (by dsimp only [K_rem]; ring)

end AdjointAndVariation

end Papers.arxiv_2505_18209
