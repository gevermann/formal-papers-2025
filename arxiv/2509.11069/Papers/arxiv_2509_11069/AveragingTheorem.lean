module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Jaure, Christopher Maulen, "Existence
   and uniqueness of Remotely Almost Periodic solutions of differential equations and
   applications", arXiv:2509.11069, https://arxiv.org/abs/2509.11069. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11069.AveragingTransform
public import Papers.arxiv_2509_11069.HyperbolicDichotomy
public import Papers.arxiv_2509_11069.PerturbedSystems

/-!
# Averaging Theorem for Remotely Almost Periodic Differential Equations

This module formalizes in Lean under standard Lean axioms Section 3, Theorem 3.3
(`\label{teo_averaging}`, lines 940–976) of Diego Jaure and Christopher Maulén, *Existence and
uniqueness of Remotely Almost Periodic solutions of differential equations and applications*
(`arXiv:2509.11069v1`), together with a scalar non-hyperbolic counterexample and a planar
non-vacuity witness.

## Main declarations

- `averaging_rap_existence_uniqueness`: Theorem 3.3 establishing existence, uniqueness in
  `closedBall x₀ r₀`, and joint
  `(t, ν)`-continuity of remotely almost periodic solutions `φ_ν` of `dx/dt = ν f_ν(t, x)` for
  `ν ∈ (0, ν₀]`.
- `Papers.arxiv_2509_11069.counterexample_averaging_nonhyperbolic`: sharp scalar counterexample
  showing Theorem 3.3 fails when `fderiv ℝ f_avg x₀` has a zero-real-part eigenvalue.
- `Papers.arxiv_2509_11069.nonvacuity_averaging_2d`: planar witness jointly inhabiting
  `AveragingSetup`, `f_avg x₀ = 0`, and `(fderiv ℝ f_avg x₀).IsSpectrallyHyperbolic`.

## Source correspondence

- Section 3, Theorem 3.3 (`\label{teo_averaging}`, lines 940–976 of
  `main.tex`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2509_11069

/-! ### 1. Local remainder, reduced-field, and weighted-norm estimates for Theorem 3.3 -/

section AveragingTheoremHelpers

private lemma favg_taylor_rem_bounds {n : ℕ} {r_dom ν_max r : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hSetup : AveragingSetup r_dom ν_max f f_avg) (hf₀ : f_avg x₀ = 0)
    (hr_lt : r < r_dom) (hx₀_r : ‖x₀‖ < r) {η : ℝ} (hη : 0 < η) :
    ∃ δ₁ > 0, ∀ ρ ∈ Set.Ioc 0 δ₁,
      (∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * ρ),
        x₀ + w ∈ Metric.ball 0 r) ∧
      (∀ w₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * ρ),
        ∀ w₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * ρ),
          ‖(f_avg (x₀ + w₁) - f_avg x₀ - fderiv ℝ f_avg x₀ w₁) -
            (f_avg (x₀ + w₂) - f_avg x₀ - fderiv ℝ f_avg x₀ w₂)‖ ≤ η * ‖w₁ - w₂‖) ∧
      (∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
        ‖f_avg (x₀ + w) - f_avg x₀ - fderiv ℝ f_avg x₀ w‖ ≤ η * ρ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let A : E →L[ℝ] E := fderiv ℝ f_avg x₀
  obtain ⟨hcont_df, hdiff_avg⟩ := hSetup.hasFDerivAt_and_ergodicMean_avg
  have hx₀_dom : x₀ ∈ Metric.ball (0 : E) r_dom := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hcont_at : ContinuousAt (fderiv ℝ f_avg) x₀ :=
    (hcont_df x₀ hx₀_dom).continuousAt (Metric.isOpen_ball.mem_nhds hx₀_dom)
  rcases Metric.continuousAt_iff.mp hcont_at η hη with ⟨δ₀, hδ₀, hδ₀_bd⟩
  let δ₁ : ℝ := min (δ₀ / 4) ((r - ‖x₀‖) / 4)
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by linarith)
  refine ⟨δ₁, hδ₁, fun ρ ⟨hρ_pos, hρ_le⟩ ↦ ?_⟩
  have hball_r : ∀ w ∈ Metric.closedBall (0 : E) (3 * ρ), x₀ + w ∈ Metric.ball 0 r := by
    intro w hw
    have hw_norm : ‖w‖ ≤ 3 * ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    rw [Metric.mem_ball, dist_zero_right]
    have hρ_r : ρ ≤ (r - ‖x₀‖) / 4 := hρ_le.trans (min_le_right _ _)
    calc ‖x₀ + w‖ ≤ ‖x₀‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + 3 * ρ := add_le_add_right hw_norm _
      _ < r := by linarith
  have hball_dom : ∀ w ∈ Metric.closedBall (0 : E) (3 * ρ), x₀ + w ∈ Metric.ball 0 r_dom :=
    fun w hw ↦ Metric.ball_subset_ball hr_lt.le (hball_r w hw)
  have hdf_near : ∀ w ∈ Metric.closedBall (0 : E) (3 * ρ),
      ‖fderiv ℝ f_avg (x₀ + w) - A‖ ≤ η := by
    intro w hw
    have hw_norm : ‖w‖ ≤ 3 * ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hρ_δ₀ : ρ ≤ δ₀ / 4 := hρ_le.trans (min_le_left _ _)
    have hdist : dist (x₀ + w) x₀ < δ₀ := by
      rw [dist_eq_norm, add_sub_cancel_left]; linarith
    have hlt := hδ₀_bd hdist
    rw [dist_eq_norm] at hlt
    exact hlt.le
  let R_avg : E → E := fun w ↦ f_avg (x₀ + w) - f_avg x₀ - A w
  have hR_deriv : ∀ w ∈ Metric.closedBall (0 : E) (3 * ρ),
      HasFDerivAt R_avg (fderiv ℝ f_avg (x₀ + w) - A) w := by
    intro w hw
    have h1 : HasFDerivAt (fun z : E ↦ f_avg (x₀ + z)) (fderiv ℝ f_avg (x₀ + w)) w :=
      (hdiff_avg (x₀ + w) (hball_dom w hw)).2.comp w ((hasFDerivAt_id w).const_add x₀)
    exact (h1.sub_const (f_avg x₀)).sub A.hasFDerivAt
  have hR_lip : ∀ w₁ ∈ Metric.closedBall (0 : E) (3 * ρ),
      ∀ w₂ ∈ Metric.closedBall (0 : E) (3 * ρ), ‖R_avg w₁ - R_avg w₂‖ ≤ η * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    exact (convex_closedBall (0 : E) (3 * ρ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw ↦ (hR_deriv w hw).hasFDerivWithinAt) hdf_near hw₂ hw₁
  refine ⟨hball_r, hR_lip, fun w hw ↦ ?_⟩
  have hw3 : w ∈ Metric.closedBall (0 : E) (3 * ρ) :=
    Metric.closedBall_subset_closedBall (by linarith) hw
  have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) (3 * ρ) :=
    Metric.mem_closedBall_self (by positivity)
  have hR0 : R_avg 0 = 0 := by simp [R_avg, hf₀]
  have hw_norm : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  calc ‖R_avg w‖ = ‖R_avg w - R_avg 0‖ := by rw [hR0, sub_zero]
    _ ≤ η * ‖w - 0‖ := hR_lip w hw3 0 h0_mem
    _ = η * ‖w‖ := by rw [sub_zero]
    _ ≤ η * ρ := mul_le_mul_of_nonneg_left hw_norm hη.le

private lemma fred_local_bounds {n : ℕ} {r ν₁ ρ ε₁ ε₂ : ℝ}
    {F_red : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hSetup_red : AveragingSetup r ν₁ F_red (fun _ ↦ 0))
    (hFred_zero : ∀ t : ℝ, ∀ y ∈ Metric.closedBall 0 r, F_red t y 0 = 0)
    (hball_r : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * ρ),
      x₀ + w ∈ Metric.ball 0 r)
    (hρ : 0 < ρ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ δ_F > 0, ∀ ν ∈ Set.Ioc 0 ν₁, ν < δ_F → ∀ t : ℝ,
      (∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
        ‖F_red t (x₀ + w) ν‖ ≤ ε₁) ∧
      (∀ w₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * ρ),
        ∀ w₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * ρ),
          ‖F_red t (x₀ + w₁) ν - F_red t (x₀ + w₂) ν‖ ≤ ε₂ * ‖w₁ - w₂‖) := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases hSetup_red.tendsto_f ε₁ hε₁ with ⟨δ₁, hδ₁, hδ₁_bd⟩
  rcases hSetup_red.tendsto_fderiv ε₂ hε₂ with ⟨δ₂, hδ₂, hδ₂_bd⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ν hν hν_lt t ↦ ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩⟩
  · have hν_Icc : ν ∈ Set.Icc 0 ν₁ := ⟨hν.1.le, hν.2⟩
    have hw3 : w ∈ Metric.closedBall (0 : E) (3 * ρ) :=
      Metric.closedBall_subset_closedBall (by linarith) hw
    have hy_mem : x₀ + w ∈ Metric.closedBall 0 r := Metric.ball_subset_closedBall (hball_r w hw3)
    have hb := hδ₁_bd ν hν_Icc (hν_lt.trans_le (min_le_left _ _)) t (x₀ + w) hy_mem
    rwa [hFred_zero t (x₀ + w) hy_mem, sub_zero] at hb
  · have hν_Icc : ν ∈ Set.Icc 0 ν₁ := ⟨hν.1.le, hν.2⟩
    have hdf_bound : ∀ w ∈ Metric.closedBall (0 : E) (3 * ρ),
        ‖fderiv ℝ (fun z ↦ F_red t z ν) (x₀ + w)‖ ≤ ε₂ := by
      intro w hw
      have hy_ball : x₀ + w ∈ Metric.ball 0 r := hball_r w hw
      have hdf0 : fderiv ℝ (fun z ↦ F_red t z 0) (x₀ + w) = 0 := by
        have hev : (fun z ↦ F_red t z 0) =ᶠ[𝓝 (x₀ + w)] fun _ ↦ (0 : E) :=
          Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy_ball)
            fun z hz ↦ hFred_zero t z (Metric.ball_subset_closedBall hz)
        exact ((hasFDerivAt_const (0 : E) (x₀ + w)).congr_of_eventuallyEq hev).fderiv
      have hb := hδ₂_bd ν hν_Icc (hν_lt.trans_le (min_le_right _ _)) t (x₀ + w) hy_ball
      rwa [hdf0, sub_zero] at hb
    have hderiv_shift : ∀ w ∈ Metric.closedBall (0 : E) (3 * ρ),
        HasFDerivWithinAt (fun z : E ↦ F_red t (x₀ + z) ν)
          (fderiv ℝ (fun z ↦ F_red t z ν) (x₀ + w)) (Metric.closedBall (0 : E) (3 * ρ)) w := by
      intro w hw
      have hd := (hSetup_red.diff_on t ν hν_Icc (x₀ + w) (hball_r w hw)).hasFDerivAt
      have hcomp : HasFDerivAt (fun z : E ↦ F_red t (x₀ + z) ν)
          ((fderiv ℝ (fun z ↦ F_red t z ν) (x₀ + w)).comp (ContinuousLinearMap.id ℝ E)) w :=
        hd.comp w ((hasFDerivAt_id w).const_add x₀)
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp.hasFDerivWithinAt
    exact (convex_closedBall (0 : E) (3 * ρ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hderiv_shift hdf_bound hw₂ hw₁

private lemma weighted_green_diff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (hd : HasExpDichotomy (fun _ : ℝ ↦ A) α K P) (hA_rap : IsRemotelyAlmostPeriodic (fun _ : ℝ ↦ A))
    {ρ B_red : ℝ} (hB_red : 0 ≤ B_red)
    {F₁ F₂ : ℝ → E → E} {z₁ z₂ : ℝ → E}
    (hz₁_sol : IsRAPSolution (fun s w ↦ A w + F₁ s w) z₁)
    (hz₂_sol : IsRAPSolution (fun s w ↦ A w + F₂ s w) z₂)
    (hz₁_ball : ∀ s : ℝ, z₁ s ∈ Metric.closedBall 0 ρ)
    (hz₂_ball : ∀ s : ℝ, z₂ s ∈ Metric.closedBall 0 ρ)
    (hF₁_rap : IsRemotelyAlmostPeriodic (fun s ↦ F₁ s (z₁ s)))
    (hF₂_rap : IsRemotelyAlmostPeriodic (fun s ↦ F₂ s (z₂ s)))
    (hF₁_lip : ∀ s : ℝ, ∀ w₁ ∈ Metric.closedBall 0 ρ, ∀ w₂ ∈ Metric.closedBall 0 ρ,
      ‖F₁ s w₁ - F₁ s w₂‖ ≤ (α / (4 * K)) * ‖w₁ - w₂‖)
    (hF_bdd : ∀ s : ℝ, ‖F₁ s (z₂ s) - F₂ s (z₂ s)‖ ≤ B_red)
    (s₀ : ℝ) {M η : ℝ} (hη : 0 ≤ η)
    (hη_mid : ∀ u : ℝ, |u - s₀| ≤ M → ‖F₁ u (z₂ u) - F₂ u (z₂ u)‖ ≤ η) :
    ‖z₁ s₀ - z₂ s₀‖ ≤ (8 * K / α) * (η + B_red * Real.exp (-(α / 4) * M)) := by
  have hα : 0 < α := hd.rate_pos
  have hK : 0 < K := hd.const_pos
  have hz₁_int := (hd.isRAPSol_iff_eq_greenIntegral hA_rap hF₁_rap).mp hz₁_sol
  have hz₂_int := (hd.isRAPSol_iff_eq_greenIntegral hA_rap hF₂_rap).mp hz₂_sol
  let β : ℝ := α / 4
  have hβ : 0 < β := by positivity
  let S : ℝ := ⨆ s : ℝ, Real.exp (-β * |s - s₀|) * ‖z₁ s - z₂ s‖
  have hS_bdd : BddAbove (Set.range fun s : ℝ ↦ Real.exp (-β * |s - s₀|) * ‖z₁ s - z₂ s‖) := by
    refine ⟨2 * ρ, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hexp1 : Real.exp (-β * |s - s₀|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (abs_nonneg _))
    have hdiff_le : ‖z₁ s - z₂ s‖ ≤ 2 * ρ :=
      (norm_sub_le _ _).trans (by linarith [mem_closedBall_zero_iff.mp (hz₁_ball s),
        mem_closedBall_zero_iff.mp (hz₂_ball s)])
    simpa using mul_le_mul hexp1 hdiff_le (norm_nonneg _) zero_le_one
  have hS_nonneg : 0 ≤ S := le_ciSup_of_le hS_bdd s₀ (by positivity)
  have hS_ge : ∀ s : ℝ, Real.exp (-β * |s - s₀|) * ‖z₁ s - z₂ s‖ ≤ S := fun s ↦ le_ciSup hS_bdd s
  let C_Δ : ℝ := η + B_red * Real.exp (-β * M)
  have hC_Δ : 0 ≤ C_Δ := by positivity
  have hS_le : S ≤ (2 / 3) * S + (8 * K / (3 * α)) * C_Δ := ciSup_le fun s ↦ by
    have hi₁ := hd.integrable_greenKernel_apply hF₁_rap.1.1.continuous hF₁_rap.1.2 s
    have hi₂ := hd.integrable_greenKernel_apply hF₂_rap.1.1.continuous hF₂_rap.1.2 s
    have hdiff_eq : z₁ s - z₂ s =
        ∫ u : ℝ, greenKernel (fun _ : ℝ ↦ A) P s u (F₁ u (z₁ u) - F₂ u (z₂ u)) := by
      rw [congrFun hz₁_int s, congrFun hz₂_int s, ← integral_sub hi₁ hi₂]
      exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only; rw [map_sub])
    have hint_diff : Integrable fun u : ℝ ↦
        greenKernel (fun _ : ℝ ↦ A) P s u (F₁ u (z₁ u) - F₂ u (z₂ u)) :=
      (hi₁.sub hi₂).congr (Eventually.of_forall fun u ↦ (map_sub _ _ _).symm)
    let c_dom : ℝ := (α / 4) * S + K * C_Δ
    have hc_dom : 0 ≤ c_dom := by positivity
    have hdom_int : Integrable fun u : ℝ ↦ c_dom * Real.exp (-(3 * α / 4) * |s - u|) :=
      (integrable_and_integral_exp_neg_mul_abs (by positivity : 0 < 3 * α / 4) s).1.const_mul c_dom
    have hpt_bound : ∀ u : ℝ,
        Real.exp (-β * |s - s₀|) *
          ‖greenKernel (fun _ : ℝ ↦ A) P s u (F₁ u (z₁ u) - F₂ u (z₂ u))‖ ≤
          c_dom * Real.exp (-(3 * α / 4) * |s - u|) := fun u ↦ by
      have hexp_tri : Real.exp (-β * |s - s₀|) * Real.exp (-α * |s - u|) ≤
          Real.exp (-β * |u - s₀|) * Real.exp (-(3 * α / 4) * |s - u|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have htri : |u - s₀| ≤ |s - s₀| + |s - u| := by
          have h1 := abs_add_le (u - s) (s - s₀)
          rw [sub_add_sub_cancel, abs_sub_comm u s] at h1; linarith
        dsimp [β]; nlinarith
      have hF_split : ‖F₁ u (z₁ u) - F₂ u (z₂ u)‖ ≤
          (α / (4 * K)) * ‖z₁ u - z₂ u‖ + ‖F₁ u (z₂ u) - F₂ u (z₂ u)‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ (F₁ u (z₂ u)) _).trans
          (add_le_add_left (hF₁_lip u (z₁ u) (hz₁_ball u) (z₂ u) (hz₂_ball u)) _)
      have hΔ_bd : Real.exp (-β * |u - s₀|) * ‖F₁ u (z₂ u) - F₂ u (z₂ u)‖ ≤ C_Δ := by
        by_cases hu : |u - s₀| ≤ M
        · have hexp1 : Real.exp (-β * |u - s₀|) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (abs_nonneg _))
          have h1 := mul_le_mul hexp1 (hη_mid u hu) (norm_nonneg _) zero_le_one
          dsimp [C_Δ]; linarith [mul_nonneg hB_red (Real.exp_nonneg (-β * M))]
        · push Not at hu
          have hexpM : Real.exp (-β * |u - s₀|) ≤ Real.exp (-β * M) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h1 := mul_le_mul hexpM (hF_bdd u) (norm_nonneg _) (Real.exp_nonneg _)
          dsimp [C_Δ]; linarith
      have hGK : ‖greenKernel (fun _ : ℝ ↦ A) P s u (F₁ u (z₁ u) - F₂ u (z₂ u))‖ ≤
          K * Real.exp (-α * |s - u|) * ‖F₁ u (z₁ u) - F₂ u (z₂ u)‖ :=
        ((greenKernel (fun _ : ℝ ↦ A) P s u).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hd.norm_greenKernel_le s u) (norm_nonneg _))
      calc Real.exp (-β * |s - s₀|) *
              ‖greenKernel (fun _ : ℝ ↦ A) P s u (F₁ u (z₁ u) - F₂ u (z₂ u))‖
          ≤ Real.exp (-β * |s - s₀|) *
              (K * Real.exp (-α * |s - u|) * ‖F₁ u (z₁ u) - F₂ u (z₂ u)‖) :=
            mul_le_mul_of_nonneg_left hGK (Real.exp_nonneg _)
        _ ≤ K * (Real.exp (-β * |u - s₀|) * Real.exp (-(3 * α / 4) * |s - u|)) *
              ((α / (4 * K)) * ‖z₁ u - z₂ u‖ + ‖F₁ u (z₂ u) - F₂ u (z₂ u)‖) := by
            have hlhs : Real.exp (-β * |s - s₀|) * (K * Real.exp (-α * |s - u|) *
                  ‖F₁ u (z₁ u) - F₂ u (z₂ u)‖) =
                (K * (Real.exp (-β * |s - s₀|) * Real.exp (-α * |s - u|))) *
                  ‖F₁ u (z₁ u) - F₂ u (z₂ u)‖ := by ring
            rw [hlhs]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_tri hK.le) hF_split
              (norm_nonneg _) (by positivity)
        _ = (K * (α / (4 * K))) * (Real.exp (-β * |u - s₀|) * ‖z₁ u - z₂ u‖) *
              Real.exp (-(3 * α / 4) * |s - u|) +
            K * (Real.exp (-β * |u - s₀|) * ‖F₁ u (z₂ u) - F₂ u (z₂ u)‖) *
              Real.exp (-(3 * α / 4) * |s - u|) := by ring
        _ ≤ c_dom * Real.exp (-(3 * α / 4) * |s - u|) := by
          have hK_cancel : K * (α / (4 * K)) = α / 4 := by field_simp [hK.ne']
          rw [hK_cancel]
          have h1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hS_ge u) (by positivity : 0 ≤ α / 4))
            (Real.exp_nonneg (-(3 * α / 4) * |s - u|))
          have h2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hΔ_bd hK.le) (Real.exp_nonneg (-(3 * α / 4) * |s - u|))
          dsimp [c_dom]; linarith
    calc Real.exp (-β * |s - s₀|) * ‖z₁ s - z₂ s‖
        ≤ Real.exp (-β * |s - s₀|) *
            ∫ u : ℝ, ‖greenKernel (fun _ : ℝ ↦ A) P s u (F₁ u (z₁ u) - F₂ u (z₂ u))‖ := by
          rw [hdiff_eq]
          exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.exp_nonneg _)
      _ ≤ ∫ u : ℝ, c_dom * Real.exp (-(3 * α / 4) * |s - u|) := by
          rw [← MeasureTheory.integral_const_mul]
          exact integral_mono (hint_diff.norm.const_mul _) hdom_int hpt_bound
      _ = (2 / 3) * S + (8 * K / (3 * α)) * C_Δ := by
          rw [MeasureTheory.integral_const_mul,
            (integrable_and_integral_exp_neg_mul_abs (by positivity : 0 < 3 * α / 4) s).2]
          dsimp [c_dom]; field_simp [hα.ne']; ring
  have hS_final : S ≤ (8 * K / α) * C_Δ := by
    have h3 : (8 * K / α) * C_Δ = 3 * ((8 * K / (3 * α)) * C_Δ) := by ring
    linarith
  have hs₀ := hS_ge s₀
  simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, one_mul] at hs₀
  exact hs₀.trans hS_final

private lemma z_sol_joint_continuousOn {n : ℕ} {r ν₁ ν₀ δ_F ρ α K : ℝ}
    {F_red : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {F_bar : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z_sol : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hd : HasExpDichotomy (fun _ : ℝ ↦ A) α K P)
    (hA_rap : IsRemotelyAlmostPeriodic (fun _ : ℝ ↦ A))
    (hSetup_red : AveragingSetup r ν₁ F_red (fun _ ↦ 0))
    (hν₀_le_ν₁ : ν₀ ≤ ν₁) (hν₀_le_δF : ν₀ ≤ δ_F / 2) (hδ_F : 0 < δ_F) (hρ : 0 < ρ)
    (hball_r : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * ρ),
      x₀ + w ∈ Metric.ball 0 r)
    (hFred_bd : ∀ ν ∈ Set.Ioc 0 ν₁, ν < δ_F → ∀ t : ℝ,
      (∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
        ‖F_red t (x₀ + w) ν‖ ≤ (α / (4 * K)) * ρ) ∧
      (∀ w₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * ρ),
        ∀ w₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * ρ),
          ‖F_red t (x₀ + w₁) ν - F_red t (x₀ + w₂) ν‖ ≤ (α / (8 * K)) * ‖w₁ - w₂‖))
    (hFbar_sub_eq : ∀ ν ν' u w,
      F_bar ν u w - F_bar ν' u w = F_red (u / ν) (x₀ + w) ν - F_red (u / ν') (x₀ + w) ν')
    (hFbar_rap : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ u : ℝ → EuclideanSpace ℝ (Fin n),
      IsRemotelyAlmostPeriodic u →
      (∀ s : ℝ, u s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * ρ)) →
      IsRemotelyAlmostPeriodic (fun s ↦ F_bar ν s (u s)))
    (hFbar_lip : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ s : ℝ,
      ∀ w₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * ρ),
      ∀ w₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * ρ),
        ‖F_bar ν s w₁ - F_bar ν s w₂‖ ≤ (α / (4 * K)) * ‖w₁ - w₂‖)
    (hz_spec : ∀ ν ∈ Set.Ioc 0 ν₀,
      IsRAPSolution (fun s w ↦ A w + F_bar ν s w) (z_sol ν) ∧
      ∀ s : ℝ, z_sol ν s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ z_sol p.2 (p.2 * p.1)) (Set.univ ×ˢ Set.Ioc 0 ν₀) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hα : 0 < α := hd.rate_pos
  have hK : 0 < K := hd.const_pos
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, ν'⟩ ⟨_, hν'⟩ ε hε
  obtain ⟨hz'_sol, hz'_ball⟩ := hz_spec ν' hν'
  have hν'_Ioc : ν' ∈ Set.Ioc 0 ν₁ := ⟨hν'.1, hν'.2.trans hν₀_le_ν₁⟩
  have hν'_δF : ν' < δ_F := (hν'.2.trans hν₀_le_δF).trans_lt (half_lt_self hδ_F)
  let B_red : ℝ := 2 * ((α / (4 * K)) * ρ)
  have hB_red : 0 ≤ B_red := by positivity
  let C_exp : ℝ := (8 * K / α) * B_red + 1
  have hC_exp : 0 < C_exp := by positivity
  let M : ℝ := max 1 ((4 / α) * (Real.log (C_exp / (ε / 4)) + 1))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail_lt : (8 * K / α) * (B_red * Real.exp (-(α / 4) * M)) < ε / 4 := by
    have hmul : Real.log (C_exp / (ε / 4)) + 1 ≤ (α / 4) * M := by
      have h1 := mul_le_mul_of_nonneg_left
        (le_max_right (1 : ℝ) ((4 / α) * (Real.log (C_exp / (ε / 4)) + 1)))
        (by positivity : 0 ≤ α / 4)
      have hcancel : (α / 4) * ((4 / α) * (Real.log (C_exp / (ε / 4)) + 1)) =
          Real.log (C_exp / (ε / 4)) + 1 := by field_simp [hα.ne']
      rw [← hcancel]; exact h1
    have hexp_le : Real.exp (-(α / 4) * M) < ε / (4 * C_exp) := by
      have hlog_inv : Real.log (ε / (4 * C_exp)) = -Real.log (C_exp / (ε / 4)) := by
        rw [← Real.log_inv]; congr 1; field_simp [hC_exp.ne', hε.ne']
      exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (by positivity))
    calc (8 * K / α) * (B_red * Real.exp (-(α / 4) * M))
        ≤ C_exp * Real.exp (-(α / 4) * M) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by dsimp [C_exp]; linarith) (Real.exp_nonneg _)
      _ < C_exp * (ε / (4 * C_exp)) := mul_lt_mul_of_pos_left hexp_le hC_exp
      _ = ε / 4 := by field_simp [hC_exp.ne']
  have hν'1_pos : 0 < ν' + 1 := by linarith [hν'.1]
  have ht0_pos : 0 < |t₀| + 1 := by linarith [abs_nonneg t₀]
  let S_max : ℝ := (ν' + 1) * (|t₀| + 1)
  let U_max : ℝ := S_max + M
  have hU_max : 0 < U_max := add_pos_of_nonneg_of_pos (mul_nonneg hν'1_pos.le ht0_pos.le) hM
  let T_bound : ℝ := U_max / (ν' / 2)
  have hT_bound : 0 < T_bound := div_pos hU_max (half_pos hν'.1)
  let K_comp : Set (ℝ × E × ℝ) :=
    Set.Icc (-T_bound) T_bound ×ˢ (Metric.closedBall 0 r ×ˢ Set.Icc 0 ν₁)
  have hK_sub : K_comp ⊆ Set.univ ×ˢ (Metric.closedBall 0 r ×ˢ Set.Icc 0 ν₁) := by
    rintro ⟨a, b, c⟩ ⟨_, hb, hc⟩; exact ⟨trivial, hb, hc⟩
  have hFred_uc : UniformContinuousOn (fun q : ℝ × E × ℝ ↦ F_red q.1 q.2.1 q.2.2) K_comp :=
    (isCompact_Icc.prod ((isCompact_closedBall 0 r).prod
      isCompact_Icc)).uniformContinuousOn_of_continuous (hSetup_red.cont.mono hK_sub)
  let η_u : ℝ := (ε / 4) / (8 * K / α + 1)
  have hη_u : 0 < η_u := by positivity
  rcases Metric.uniformContinuousOn_iff.mp hFred_uc η_u hη_u with ⟨δ_u, hδ_u, huc_bd⟩
  have hden_pos : 0 < (ν' / 2) * ν' := mul_pos (half_pos hν'.1) hν'.1
  let δ_ν : ℝ := min (ν' / 2) (min 1 (δ_u * ((ν' / 2) * ν') / (U_max + 1 + (ν' / 2) * ν')))
  have hδ_ν : 0 < δ_ν :=
    lt_min (half_pos hν'.1) (lt_min zero_lt_one (div_pos (mul_pos hδ_u hden_pos) (by linarith)))
  have hz'_cont : Continuous (z_sol ν') :=
    Differentiable.continuous fun t ↦ (hz'_sol.1 t).differentiableAt
  rcases Metric.continuousAt_iff.mp (hz'_cont.continuousAt (x := ν' * t₀))
    (ε / 2) (half_pos hε) with ⟨δ_z, hδ_z, hz'_near⟩
  have hden_s : 0 < ν' + |t₀| + 2 := by linarith [hν'.1, abs_nonneg t₀]
  let δ_s : ℝ := min 1 (δ_z / (ν' + |t₀| + 2))
  have hδ_s : 0 < δ_s := lt_min zero_lt_one (div_pos hδ_z hden_s)
  refine ⟨min δ_ν δ_s, lt_min hδ_ν hδ_s, ?_⟩
  rintro ⟨t, ν⟩ ⟨_, hν⟩ hdist
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  have ht_close : |t - t₀| < min δ_ν δ_s := hdist.1
  have hν_close : |ν - ν'| < min δ_ν δ_s := hdist.2
  have hν_lt_δν : |ν - ν'| < δ_ν := hν_close.trans_le (min_le_left _ _)
  have hν_half : ν' / 2 < ν := by
    have := (abs_lt.mp (hν_lt_δν.trans_le (min_le_left _ _))).1; linarith
  have hν_up : ν < ν' + 1 := by
    have := (abs_lt.mp (hν_lt_δν.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).2; linarith
  have ht_up : |t| ≤ |t₀| + 1 := by
    have h1 : |t - t₀| ≤ 1 := (ht_close.trans_le (min_le_right _ _)).le.trans (min_le_left _ _)
    have h2 := abs_add_le (t - t₀) t₀; rw [sub_add_cancel] at h2; linarith
  have hs_le_Smax : |ν * t| ≤ S_max := by
    rw [abs_mul, abs_of_pos hν.1]
    exact mul_le_mul hν_up.le ht_up (abs_nonneg t) hν'1_pos.le
  obtain ⟨hz_sol, hz_ball⟩ := hz_spec ν hν
  have hν_Ioc : ν ∈ Set.Ioc 0 ν₁ := ⟨hν.1, hν.2.trans hν₀_le_ν₁⟩
  have hν_δF : ν < δ_F := (hν.2.trans hν₀_le_δF).trans_lt (half_lt_self hδ_F)
  have hF_global_bdd : ∀ u : ℝ,
      ‖F_bar ν u (z_sol ν' u) - F_bar ν' u (z_sol ν' u)‖ ≤ B_red := fun u ↦ by
    rw [hFbar_sub_eq]
    exact (norm_sub_le _ _).trans (by dsimp [B_red]; linarith
      [(hFred_bd ν hν_Ioc hν_δF (u / ν)).1 (z_sol ν' u) (hz'_ball u),
       (hFred_bd ν' hν'_Ioc hν'_δF (u / ν')).1 (z_sol ν' u) (hz'_ball u)])
  have hF_mid_bdd : ∀ u : ℝ, |u - ν * t| ≤ M →
      ‖F_bar ν u (z_sol ν' u) - F_bar ν' u (z_sol ν' u)‖ ≤ η_u := by
    intro u hu
    have hu_abs : |u| ≤ U_max := by
      have h1 := abs_add_le (u - ν * t) (ν * t); rw [sub_add_cancel] at h1; dsimp [U_max]; linarith
    have hu_div_ν : u / ν ∈ Set.Icc (-T_bound) T_bound := by
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hν.1]
      exact div_le_div₀ hU_max.le hu_abs (half_pos hν'.1) hν_half.le
    have hu_div_ν' : u / ν' ∈ Set.Icc (-T_bound) T_bound := by
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hν'.1]
      exact div_le_div₀ hU_max.le hu_abs (half_pos hν'.1) (by linarith [hν'.1])
    have hy_mem : x₀ + z_sol ν' u ∈ Metric.closedBall 0 r :=
      Metric.ball_subset_closedBall
        (hball_r (z_sol ν' u) (Metric.closedBall_subset_closedBall (by linarith) (hz'_ball u)))
    have hν_bound : |ν - ν'| < δ_u * ((ν' / 2) * ν') / (U_max + 1 + (ν' / 2) * ν') :=
      hν_lt_δν.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have htime_dist : |u / ν - u / ν'| < δ_u := by
      rw [show u / ν - u / ν' = u * (ν' - ν) / (ν * ν') by field_simp [hν.1.ne', hν'.1.ne'],
        abs_div, abs_mul, abs_mul, abs_of_pos hν.1, abs_of_pos hν'.1, abs_sub_comm ν' ν]
      calc |u| * |ν - ν'| / (ν * ν')
          ≤ (U_max * |ν - ν'|) / ((ν' / 2) * ν') :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hu_abs (abs_nonneg _))
              hden_pos (mul_le_mul_of_nonneg_right hν_half.le hν'.1.le)
        _ < (U_max * (δ_u * ((ν' / 2) * ν') / (U_max + 1 + (ν' / 2) * ν'))) /
              ((ν' / 2) * ν') :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hν_bound hU_max) hden_pos
        _ = δ_u * (U_max / (U_max + 1 + (ν' / 2) * ν')) := by
            field_simp [hν'.1.ne', hden_pos.ne', (by linarith : U_max + 1 + (ν' / 2) * ν' ≠ 0)]
        _ < δ_u := by
            simpa using mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith)) hδ_u
    have hν_dist_u : |ν - ν'| < δ_u :=
      hν_bound.trans_le ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
    have hq_dist : dist ((u / ν, (x₀ + z_sol ν' u, ν)) : ℝ × E × ℝ)
        (u / ν', (x₀ + z_sol ν' u, ν')) < δ_u := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, dist_self, Real.dist_eq]
      exact max_lt htime_dist (max_lt hδ_u hν_dist_u)
    rw [hFbar_sub_eq]
    have hlt := huc_bd (u / ν, (x₀ + z_sol ν' u, ν))
      ⟨hu_div_ν, ⟨hy_mem, ⟨hν.1.le, hν.2.trans hν₀_le_ν₁⟩⟩⟩
      (u / ν', (x₀ + z_sol ν' u, ν'))
      ⟨hu_div_ν', ⟨hy_mem, ⟨hν'.1.le, hν'.2.trans hν₀_le_ν₁⟩⟩⟩ hq_dist
    dsimp only at hlt; rw [dist_eq_norm] at hlt; exact hlt.le
  have hw_diff : ‖z_sol ν (ν * t) - z_sol ν' (ν * t)‖ < ε / 2 := by
    have hbd := weighted_green_diff_le hd hA_rap hB_red hz_sol hz'_sol hz_ball hz'_ball
      (hFbar_rap ν hν (z_sol ν) hz_sol.2 fun s ↦
        Metric.closedBall_subset_closedBall (by linarith) (hz_ball s))
      (hFbar_rap ν' hν' (z_sol ν') hz'_sol.2 fun s ↦
        Metric.closedBall_subset_closedBall (by linarith) (hz'_ball s))
      (fun s w₁ hw₁ w₂ hw₂ ↦ hFbar_lip ν hν s w₁
        (Metric.closedBall_subset_closedBall (by linarith) hw₁) w₂
        (Metric.closedBall_subset_closedBall (by linarith) hw₂))
      hF_global_bdd (ν * t) hη_u.le hF_mid_bdd
    have hη_term : (8 * K / α) * η_u < ε / 4 := by
      dsimp [η_u]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hK) hα]
    have hdist_expand : (8 * K / α) * (η_u + B_red * Real.exp (-(α / 4) * M)) =
        (8 * K / α) * η_u + (8 * K / α) * (B_red * Real.exp (-(α / 4) * M)) := by ring
    linarith
  have hs_dist : dist (ν * t) (ν' * t₀) < δ_z := by
    rw [Real.dist_eq, show ν * t - ν' * t₀ = (ν - ν') * t + ν' * (t - t₀) by ring]
    have h1 : |(ν - ν') * t| ≤ (|t₀| + 1) * |ν - ν'| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ht_up (abs_nonneg _)
    have h2 : |ν' * (t - t₀)| = ν' * |t - t₀| := by rw [abs_mul, abs_of_pos hν'.1]
    have hν_s : |ν - ν'| < δ_z / (ν' + |t₀| + 2) :=
      (hν_close.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have ht_s : |t - t₀| < δ_z / (ν' + |t₀| + 2) :=
      (ht_close.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    calc |(ν - ν') * t + ν' * (t - t₀)|
        ≤ |(ν - ν') * t| + |ν' * (t - t₀)| := abs_add_le _ _
      _ ≤ (|t₀| + 1) * |ν - ν'| + ν' * |t - t₀| := by linarith
      _ < (|t₀| + 1) * (δ_z / (ν' + |t₀| + 2)) + ν' * (δ_z / (ν' + |t₀| + 2)) := by
          have ha := mul_lt_mul_of_pos_left hν_s ht0_pos
          have hb := mul_le_mul_of_nonneg_left ht_s.le hν'.1.le
          linarith
      _ = δ_z * ((ν' + |t₀| + 1) / (ν' + |t₀| + 2)) := by ring
      _ < δ_z := by
          simpa using mul_lt_mul_of_pos_left ((div_lt_one hden_s).mpr (by linarith)) hδ_z
  have hz'_term : ‖z_sol ν' (ν * t) - z_sol ν' (ν' * t₀)‖ < ε / 2 := by
    have hlt := hz'_near hs_dist; rwa [dist_eq_norm] at hlt
  rw [dist_eq_norm]
  calc ‖z_sol ν (ν * t) - z_sol ν' (ν' * t₀)‖
      ≤ ‖z_sol ν (ν * t) - z_sol ν' (ν * t)‖ +
          ‖z_sol ν' (ν * t) - z_sol ν' (ν' * t₀)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hw_diff hz'_term
    _ = ε := add_halves ε

end AveragingTheoremHelpers

/-! ### 3. Theorem 3.3: Existence, uniqueness, and joint continuity of `RAP` solutions -/

section AveragingTheoremMain

private theorem averaging_rap_of_transformation {n : ℕ} {r_dom ν_max r ν₁ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {U Y_inv F_red : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hSetup : AveragingSetup r_dom ν_max f f_avg)
    (hf₀ : f_avg x₀ = 0)
    (hhyp : (fderiv ℝ f_avg x₀).IsSpectrallyHyperbolic)
    (hr_lt : r < r_dom) (hx₀_r : ‖x₀‖ < r)
    (hν₁ : ν₁ ∈ Set.Ioc 0 ν_max)
    (hΦ_close : ∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Set.Icc 0 ν₁, ν < δ → ∀ t : ℝ,
      ∀ y : EuclideanSpace ℝ (Fin n),
        ‖(if ν = 0 then y else y + ν • U t y ν) - y‖ ≤ ε)
    (hY_inv : ∀ t : ℝ, ∀ ν ∈ Set.Icc 0 ν₁, ∀ x y : EuclideanSpace ℝ (Fin n),
      Y_inv t (if ν = 0 then y else y + ν • U t y ν) ν = y ∧
      (if ν = 0 then Y_inv t x ν else Y_inv t x ν + ν • U t (Y_inv t x ν) ν) = x)
    (hΦ_biLip : ∀ t : ℝ, ∀ ν ∈ Set.Icc 0 ν₁, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
      (1 / 2) * ‖y₁ - y₂‖ ≤
        ‖(if ν = 0 then y₁ else y₁ + ν • U t y₁ ν) -
          (if ν = 0 then y₂ else y₂ + ν • U t y₂ ν)‖ ∧
      ‖(if ν = 0 then y₁ else y₁ + ν • U t y₁ ν) -
          (if ν = 0 then y₂ else y₂ + ν • U t y₂ ν)‖ ≤ (3 / 2) * ‖y₁ - y₂‖)
    (hΦ_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        if p.2.2 = 0 then p.2.1 else p.2.1 + p.2.2 • U p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 ν₁))
    (hΦ_rap : ∀ ν ∈ Set.Icc 0 ν₁, ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
      IsRemotelyAlmostPeriodic y ↔
        IsRemotelyAlmostPeriodic (fun t ↦ if ν = 0 then y t else y t + ν • U t (y t) ν))
    (hSetup_red : AveragingSetup r ν₁ F_red (fun _ ↦ 0))
    (hFred_zero : ∀ t : ℝ, ∀ y ∈ Metric.closedBall 0 r, F_red t y 0 = 0)
    (hODE_equiv : ∀ ν ∈ Set.Icc 0 ν₁, ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t : ℝ, y t ∈ Metric.closedBall 0 r) →
      ((∀ t : ℝ, HasDerivAt y (ν • f_avg (y t) + ν • F_red t (y t) ν) t) ↔
        (∀ t : ℝ, HasDerivAt
          (fun s ↦ if ν = 0 then y s else y s + ν • U s (y s) ν)
          (ν • f t (if ν = 0 then y t else y t + ν • U t (y t) ν) ν) t))) :
    ∃ (r₀ ν₀ : ℝ) (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n)),
      0 < r₀ ∧ ν₀ ∈ Set.Ioc 0 ν_max ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 ν₀) ∧
      ∀ ν ∈ Set.Ioc 0 ν₀,
        IsRAPSolution (fun t x ↦ ν • f t x ν) (fun t ↦ φ t ν) ∧
        (∀ t : ℝ, ‖φ t ν - x₀‖ ≤ r₀) ∧
        (∀ ψ : ℝ → EuclideanSpace ℝ (Fin n),
          IsRAPSolution (fun t x ↦ ν • f t x ν) ψ →
          (∀ t : ℝ, ‖ψ t - x₀‖ ≤ r₀) → ψ = fun t ↦ φ t ν) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let Φ : ℝ → E → ℝ → E := fun t y ν ↦ if ν = 0 then y else y + ν • U t y ν
  let A : E →L[ℝ] E := fderiv ℝ f_avg x₀
  obtain ⟨α, K, P, hd⟩ := hasExpDichotomy_const_of_isSpectrallyHyperbolic hhyp
  have hα : 0 < α := hd.rate_pos
  have hK : 0 < K := hd.const_pos
  have hA_rap : IsRemotelyAlmostPeriodic (fun _ : ℝ ↦ A) := isRemotelyAlmostPeriodic_const A
  obtain ⟨δ₁, hδ₁, hfavg_rem⟩ :=
    favg_taylor_rem_bounds hSetup hf₀ hr_lt hx₀_r (by positivity : 0 < α / (8 * K))
  let ρ : ℝ := δ₁
  have hρ : 0 < ρ := hδ₁
  obtain ⟨hball_r, hR_lip, hR_bd⟩ := hfavg_rem ρ ⟨hρ, le_rfl⟩
  let R_avg : E → E := fun w ↦ f_avg (x₀ + w) - f_avg x₀ - A w
  obtain ⟨δ_F, hδ_F, hFred_bd⟩ := fred_local_bounds hSetup_red hFred_zero hball_r hρ
    (by positivity : 0 < (α / (4 * K)) * ρ) (by positivity : 0 < α / (8 * K))
  obtain ⟨δ_Φ, hδ_Φ, hΦ_near⟩ := hΦ_close (ρ / 8) (by positivity)
  let ν₀ : ℝ := min ν₁ (min (δ_F / 2) (δ_Φ / 2))
  have hν₀_pos : 0 < ν₀ := lt_min hν₁.1 (lt_min (by positivity) (by positivity))
  have hν₀_le_ν₁ : ν₀ ≤ ν₁ := min_le_left _ _
  have hν₀_le_δF : ν₀ ≤ δ_F / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hν₀_mem : ν₀ ∈ Set.Ioc 0 ν_max := ⟨hν₀_pos, hν₀_le_ν₁.trans hν₁.2⟩
  let r₀ : ℝ := (5 / 4) * ρ
  have hr₀ : 0 < r₀ := by positivity
  let F_bar : ℝ → ℝ → E → E := fun ν s w ↦ R_avg w + F_red (s / ν) (x₀ + w) ν
  obtain ⟨Bavg, _, hBavg⟩ := hSetup.exists_nonneg_bound_avg
  have hfavg_urap : IsUniformlyRAPOn (Metric.closedBall 0 r) (fun _ : ℝ ↦ f_avg) :=
    isUniformlyRAPOn_const_fst
      (hSetup.uniformContinuousOn_avg.mono (Metric.closedBall_subset_closedBall hr_lt.le))
      ⟨Bavg, fun x hx ↦ hBavg x (Metric.closedBall_subset_closedBall hr_lt.le hx)⟩
  have hFbar_rap : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ u : ℝ → E, IsRemotelyAlmostPeriodic u →
      (∀ s : ℝ, u s ∈ Metric.closedBall 0 (3 * ρ)) →
      IsRemotelyAlmostPeriodic (fun s ↦ F_bar ν s (u s)) := by
    intro ν hν u hu hu_ball
    have hν_Icc : ν ∈ Set.Icc 0 ν₁ := ⟨hν.1.le, hν.2.trans hν₀_le_ν₁⟩
    have hu_in_r : ∀ s : ℝ, x₀ + u s ∈ Metric.closedBall 0 r :=
      fun s ↦ Metric.ball_subset_closedBall (hball_r (u s) (hu_ball s))
    have hR_rap : IsRemotelyAlmostPeriodic (fun s ↦ R_avg (u s)) :=
      ((hfavg_urap.comp_rap ((isRemotelyAlmostPeriodic_const x₀).add hu) hu_in_r).sub
        (isRemotelyAlmostPeriodic_const (f_avg x₀))).sub (hA_rap.clm_apply hu)
    have hFred_t : IsRemotelyAlmostPeriodic (fun t ↦ F_red t (x₀ + u (ν * t)) ν) :=
      (hSetup_red.rap ν hν_Icc).comp_rap
        ((isRemotelyAlmostPeriodic_const x₀).add (hu.comp_mul_left hν.1.ne'))
        fun t ↦ hu_in_r (ν * t)
    have hFred_s : IsRemotelyAlmostPeriodic (fun s ↦ F_red (s / ν) (x₀ + u s) ν) := by
      have hsc := hFred_t.comp_mul_left (inv_ne_zero hν.1.ne')
      have heq : (fun s : ℝ ↦ F_red (ν⁻¹ * s) (x₀ + u (ν * (ν⁻¹ * s))) ν) =
          fun s : ℝ ↦ F_red (s / ν) (x₀ + u s) ν := by
        ext s; rw [div_eq_inv_mul, ← mul_assoc, mul_inv_cancel₀ hν.1.ne', one_mul]
      rwa [heq] at hsc
    exact hR_rap.add hFred_s
  have hFbar_lip : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ s : ℝ,
      ∀ w₁ ∈ Metric.closedBall 0 (3 * ρ), ∀ w₂ ∈ Metric.closedBall 0 (3 * ρ),
        ‖F_bar ν s w₁ - F_bar ν s w₂‖ ≤ (α / (4 * K)) * ‖w₁ - w₂‖ := by
    intro ν hν s w₁ hw₁ w₂ hw₂
    have hν_Ioc : ν ∈ Set.Ioc 0 ν₁ := ⟨hν.1, hν.2.trans hν₀_le_ν₁⟩
    have hν_δF : ν < δ_F := (hν.2.trans hν₀_le_δF).trans_lt (half_lt_self hδ_F)
    rw [show F_bar ν s w₁ - F_bar ν s w₂ =
      (R_avg w₁ - R_avg w₂) + (F_red (s / ν) (x₀ + w₁) ν - F_red (s / ν) (x₀ + w₂) ν) by
      dsimp [F_bar]; abel]
    calc ‖(R_avg w₁ - R_avg w₂) + (F_red (s / ν) (x₀ + w₁) ν - F_red (s / ν) (x₀ + w₂) ν)‖
        ≤ ‖R_avg w₁ - R_avg w₂‖ + ‖F_red (s / ν) (x₀ + w₁) ν - F_red (s / ν) (x₀ + w₂) ν‖ :=
          norm_add_le _ _
      _ ≤ (α / (8 * K)) * ‖w₁ - w₂‖ + (α / (8 * K)) * ‖w₁ - w₂‖ :=
          add_le_add (hR_lip w₁ hw₁ w₂ hw₂) ((hFred_bd ν hν_Ioc hν_δF (s / ν)).2 w₁ hw₁ w₂ hw₂)
      _ = (α / (4 * K)) * ‖w₁ - w₂‖ := by ring
  have hFbar_bdd3 : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ s : ℝ, ∀ w ∈ Metric.closedBall 0 (3 * ρ),
      ‖F_bar ν s w‖ ≤ (α / (2 * K)) * (3 * ρ) := by
    intro ν hν s w hw
    have hν_Ioc : ν ∈ Set.Ioc 0 ν₁ := ⟨hν.1, hν.2.trans hν₀_le_ν₁⟩
    have hν_δF : ν < δ_F := (hν.2.trans hν₀_le_δF).trans_lt (half_lt_self hδ_F)
    have h0_mem : (0 : E) ∈ Metric.closedBall 0 (3 * ρ) :=
      Metric.mem_closedBall_self (by positivity)
    have hw_norm : ‖w‖ ≤ 3 * ρ := mem_closedBall_zero_iff.mp hw
    calc ‖F_bar ν s w‖ = ‖(F_bar ν s w - F_bar ν s 0) + F_bar ν s 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖F_bar ν s w - F_bar ν s 0‖ + ‖F_bar ν s 0‖ := norm_add_le _ _
      _ ≤ (α / (4 * K)) * ‖w - 0‖ + (α / (4 * K)) * ρ := by
          refine add_le_add (hFbar_lip ν hν s w hw 0 h0_mem) ?_
          rw [show F_bar ν s 0 = F_red (s / ν) x₀ ν by simp [F_bar, R_avg, hf₀]]
          simpa using (hFred_bd ν hν_Ioc hν_δF (s / ν)).1 0 (Metric.mem_closedBall_self hρ.le)
      _ ≤ (α / (4 * K)) * (3 * ρ) + (α / (4 * K)) * (3 * ρ) :=
          add_le_add (mul_le_mul_of_nonneg_left (by simpa using hw_norm) (by positivity))
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = (α / (2 * K)) * (3 * ρ) := by ring
  have hFbar_bdd1 : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ s : ℝ, ∀ w ∈ Metric.closedBall 0 ρ,
      ‖F_bar ν s w‖ ≤ (α / (2 * K)) * ρ := by
    intro ν hν s w hw
    have hν_Ioc : ν ∈ Set.Ioc 0 ν₁ := ⟨hν.1, hν.2.trans hν₀_le_ν₁⟩
    have hν_δF : ν < δ_F := (hν.2.trans hν₀_le_δF).trans_lt (half_lt_self hδ_F)
    have h84 : α / (8 * K) ≤ α / (4 * K) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc ‖F_bar ν s w‖ ≤ ‖R_avg w‖ + ‖F_red (s / ν) (x₀ + w) ν‖ := norm_add_le _ _
      _ ≤ (α / (8 * K)) * ρ + (α / (4 * K)) * ρ :=
          add_le_add (hR_bd w hw) ((hFred_bd ν hν_Ioc hν_δF (s / ν)).1 w hw)
      _ ≤ (α / (4 * K)) * ρ + (α / (4 * K)) * ρ :=
          add_le_add_left (mul_le_mul_of_nonneg_right h84 hρ.le) _
      _ = (α / (2 * K)) * ρ := by ring
  have h_ex_z : ∀ ν ∈ Set.Ioc 0 ν₀,
      ∃ z : ℝ → E, IsRAPSolution (fun s w ↦ A w + F_bar ν s w) z ∧
        ∀ s : ℝ, z s ∈ Metric.closedBall 0 ρ := by
    intro ν hν
    obtain ⟨z, hz, _⟩ := existsUnique_rapSol_green_contraction hd hA_rap hρ
      (fun u hu hb ↦ hFbar_rap ν hν u hu fun s ↦
        Metric.closedBall_subset_closedBall (by linarith) (hb s))
      (hFbar_bdd1 ν hν)
      ⟨α / (4 * K), by positivity, div_lt_div_of_pos_left hα (by positivity) (by linarith),
        fun s w₁ hw₁ w₂ hw₂ ↦ hFbar_lip ν hν s w₁
          (Metric.closedBall_subset_closedBall (by linarith) hw₁) w₂
          (Metric.closedBall_subset_closedBall (by linarith) hw₂)⟩
    exact ⟨z, hz⟩
  let z_sol : ℝ → ℝ → E := fun ν ↦ if hν : ν ∈ Set.Ioc 0 ν₀ then (h_ex_z ν hν).choose else 0
  have hz_spec : ∀ ν ∈ Set.Ioc 0 ν₀,
      IsRAPSolution (fun s w ↦ A w + F_bar ν s w) (z_sol ν) ∧
        ∀ s : ℝ, z_sol ν s ∈ Metric.closedBall 0 ρ := by
    intro ν hν; simp only [z_sol, hν, ↓reduceDIte]; exact (h_ex_z ν hν).choose_spec
  let φ : ℝ → ℝ → E := fun t ν ↦ Φ t (x₀ + z_sol ν (ν * t)) ν
  have h_ode_shift : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ z : ℝ → E,
      (∀ s : ℝ, z s ∈ Metric.closedBall 0 (3 * ρ)) →
      IsRAPSolution (fun s w ↦ A w + F_bar ν s w) z →
      IsRAPSolution (fun t x ↦ ν • f t x ν) (fun t ↦ Φ t (x₀ + z (ν * t)) ν) := by
    intro ν hν z hz_ball ⟨hz_ode, hz_rap⟩
    have hν_Icc : ν ∈ Set.Icc 0 ν₁ := ⟨hν.1.le, hν.2.trans hν₀_le_ν₁⟩
    let y : ℝ → E := fun t ↦ x₀ + z (ν * t)
    have hy_ball : ∀ t : ℝ, y t ∈ Metric.closedBall 0 r :=
      fun t ↦ Metric.ball_subset_closedBall (hball_r (z (ν * t)) (hz_ball (ν * t)))
    have hy_ode : ∀ t : ℝ, HasDerivAt y (ν • f_avg (y t) + ν • F_red t (y t) ν) t := by
      intro t
      have hd_z : HasDerivAt (fun τ : ℝ ↦ z (ν * τ))
          (ν • (A (z (ν * t)) + F_bar ν (ν * t) (z (ν * t)))) t := by
        simpa [Function.comp_def] using
          (hz_ode (ν * t)).scomp t (by simpa using (hasDerivAt_id t).const_mul ν)
      have hd_y : HasDerivAt y (ν • (A (z (ν * t)) + F_bar ν (ν * t) (z (ν * t)))) t := by
        simpa [y] using hd_z.const_add x₀
      refine hd_y.congr_deriv ?_
      have hvec : A (z (ν * t)) + F_bar ν (ν * t) (z (ν * t)) = f_avg (y t) + F_red t (y t) ν := by
        dsimp [F_bar, R_avg, y]; rw [mul_div_cancel_left₀ t hν.1.ne', hf₀, sub_zero]; abel
      rw [hvec, smul_add]
    exact ⟨(hODE_equiv ν hν_Icc y hy_ball).mp hy_ode,
      (hΦ_rap ν hν_Icc y).mp
        ((isRemotelyAlmostPeriodic_const x₀).add (hz_rap.comp_mul_left hν.1.ne'))⟩
  have h_main_pt : ∀ ν ∈ Set.Ioc 0 ν₀,
      IsRAPSolution (fun t x ↦ ν • f t x ν) (fun t ↦ φ t ν) ∧
      (∀ t : ℝ, ‖φ t ν - x₀‖ ≤ r₀) ∧
      (∀ ψ : ℝ → E, IsRAPSolution (fun t x ↦ ν • f t x ν) ψ →
        (∀ t : ℝ, ‖ψ t - x₀‖ ≤ r₀) → ψ = fun t ↦ φ t ν) := by
    intro ν hν
    have hν_Icc : ν ∈ Set.Icc 0 ν₁ := ⟨hν.1.le, hν.2.trans hν₀_le_ν₁⟩
    have hν_δΦ : ν < δ_Φ :=
      lt_of_le_of_lt (hν.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (half_lt_self hδ_Φ)
    obtain ⟨hz_sol, hz_ball⟩ := hz_spec ν hν
    have hφ_bd : ∀ t : ℝ, ‖φ t ν - x₀‖ ≤ r₀ := by
      intro t
      have h1 := hΦ_near ν hν_Icc hν_δΦ t (x₀ + z_sol ν (ν * t))
      have h2 : ‖z_sol ν (ν * t)‖ ≤ ρ := mem_closedBall_zero_iff.mp (hz_ball (ν * t))
      calc ‖φ t ν - x₀‖ = ‖(Φ t (x₀ + z_sol ν (ν * t)) ν - (x₀ + z_sol ν (ν * t))) +
            z_sol ν (ν * t)‖ := by dsimp [φ]; abel_nf
        _ ≤ ‖Φ t (x₀ + z_sol ν (ν * t)) ν - (x₀ + z_sol ν (ν * t))‖ + ‖z_sol ν (ν * t)‖ :=
            norm_add_le _ _
        _ ≤ r₀ := by dsimp [r₀]; linarith
    refine ⟨h_ode_shift ν hν (z_sol ν)
      (fun s ↦ Metric.closedBall_subset_closedBall (by linarith) (hz_ball s)) hz_sol, hφ_bd,
      fun ψ ⟨hψ_ode, hψ_rap⟩ hψ_bd ↦ ?_⟩
    let y_ψ : ℝ → E := fun t ↦ Y_inv t (ψ t) ν
    have hΦ_yψ : ∀ t : ℝ, Φ t (y_ψ t) ν = ψ t := fun t ↦ (hY_inv t ν hν_Icc (ψ t) 0).2
    have hyψ_x₀ : ∀ t : ℝ, ‖y_ψ t - x₀‖ ≤ 3 * ρ := by
      intro t
      have hbi : (1 / 2) * ‖y_ψ t - x₀‖ ≤ ‖ψ t - Φ t x₀ ν‖ := by
        simpa only [Φ, hΦ_yψ t] using (hΦ_biLip t ν hν_Icc (y_ψ t) x₀).1
      have hdist : ‖ψ t - Φ t x₀ ν‖ ≤ r₀ + ρ / 8 := by
        rw [show ψ t - Φ t x₀ ν = (ψ t - x₀) - (Φ t x₀ ν - x₀) by abel]
        exact (norm_sub_le _ _).trans (add_le_add (hψ_bd t) (hΦ_near ν hν_Icc hν_δΦ t x₀))
      dsimp [r₀] at hdist; linarith
    have hyψ_ball : ∀ t : ℝ, y_ψ t ∈ Metric.closedBall 0 r := fun t ↦ by
      rw [show y_ψ t = x₀ + (y_ψ t - x₀) by abel]
      exact Metric.ball_subset_closedBall
        (hball_r (y_ψ t - x₀) (mem_closedBall_zero_iff.mpr (hyψ_x₀ t)))
    have hyψ_rap : IsRemotelyAlmostPeriodic y_ψ :=
      (hΦ_rap ν hν_Icc y_ψ).mpr (by
        have heq : (fun t ↦ Φ t (y_ψ t) ν) = ψ := funext hΦ_yψ
        rwa [heq])
    have hyψ_ode : ∀ t : ℝ, HasDerivAt y_ψ (ν • f_avg (y_ψ t) + ν • F_red t (y_ψ t) ν) t :=
      (hODE_equiv ν hν_Icc y_ψ hyψ_ball).mpr (fun t ↦ by
        rw [show (if ν = 0 then y_ψ t else y_ψ t + ν • U t (y_ψ t) ν) = ψ t from hΦ_yψ t]
        have heq_f : (fun s : ℝ ↦ if ν = 0 then y_ψ s else y_ψ s + ν • U s (y_ψ s) ν) = ψ :=
          funext hΦ_yψ
        rw [heq_f]
        exact hψ_ode t)
    let z_ψ : ℝ → E := fun s ↦ y_ψ (s / ν) - x₀
    have hzψ_rap : IsRemotelyAlmostPeriodic z_ψ := by
      have h1 := hyψ_rap.comp_mul_left (inv_ne_zero hν.1.ne')
      have h2 : (fun s : ℝ ↦ y_ψ (ν⁻¹ * s)) = fun s : ℝ ↦ y_ψ (s / ν) :=
        funext fun s ↦ by rw [div_eq_inv_mul]
      rw [h2] at h1
      exact h1.sub (isRemotelyAlmostPeriodic_const x₀)
    have hzψ_ode : IsODESolution (fun s w ↦ A w + F_bar ν s w) z_ψ := by
      intro s
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ / ν) ν⁻¹ s := by
        simpa [div_eq_inv_mul] using (hasDerivAt_id s).const_mul ν⁻¹
      have hd_y : HasDerivAt (fun τ : ℝ ↦ y_ψ (τ / ν))
          (ν⁻¹ • (ν • f_avg (y_ψ (s / ν)) + ν • F_red (s / ν) (y_ψ (s / ν)) ν)) s := by
        simpa only [Function.comp_def] using (hyψ_ode (s / ν)).scomp s h1
      have hd_z : HasDerivAt z_ψ
          (ν⁻¹ • (ν • f_avg (y_ψ (s / ν)) + ν • F_red (s / ν) (y_ψ (s / ν)) ν)) s := by
        simpa [z_ψ] using hd_y.sub_const x₀
      refine hd_z.congr_deriv ?_
      have hy_eq : y_ψ (s / ν) = x₀ + z_ψ s := by dsimp [z_ψ]; abel
      rw [smul_add, inv_smul_smul₀ hν.1.ne', inv_smul_smul₀ hν.1.ne', hy_eq]
      dsimp [F_bar, R_avg]; rw [hf₀, sub_zero]; abel
    obtain ⟨z_u, _, hz_uniq⟩ := existsUnique_rapSol_green_contraction hd hA_rap
      (by positivity : 0 < 3 * ρ) (hFbar_rap ν hν) (hFbar_bdd3 ν hν)
      ⟨α / (4 * K), by positivity, div_lt_div_of_pos_left hα (by positivity) (by linarith),
        hFbar_lip ν hν⟩
    have hz_eq : z_ψ = z_sol ν :=
      (hz_uniq z_ψ ⟨⟨hzψ_ode, hzψ_rap⟩, fun s ↦ mem_closedBall_zero_iff.mpr (hyψ_x₀ (s / ν))⟩).trans
        (hz_uniq (z_sol ν) ⟨hz_sol, fun s ↦
          Metric.closedBall_subset_closedBall (by linarith) (hz_ball s)⟩).symm
    funext t
    have hval := congrFun hz_eq (ν * t)
    dsimp [z_ψ] at hval
    rw [mul_div_cancel_left₀ t hν.1.ne', sub_eq_iff_eq_add] at hval
    change ψ t = φ t ν
    rw [← hΦ_yψ t, hval, add_comm]
  refine ⟨r₀, ν₀, φ, hr₀, hν₀_mem, ?_, h_main_pt⟩
  have h_z_cont : ContinuousOn (fun p : ℝ × ℝ ↦ z_sol p.2 (p.2 * p.1))
      (Set.univ ×ˢ Set.Ioc 0 ν₀) :=
    z_sol_joint_continuousOn hd hA_rap hSetup_red hν₀_le_ν₁ hν₀_le_δF hδ_F hρ hball_r hFred_bd
      (fun _ _ _ _ ↦ by dsimp [F_bar]; abel) hFbar_rap hFbar_lip hz_spec
  exact hΦ_cont.comp
    (continuousOn_fst.prodMk ((continuousOn_const.add h_z_cont).prodMk continuousOn_snd))
    fun ⟨t, ν⟩ ⟨_, hν⟩ ↦ ⟨trivial, trivial, hν.1.le, hν.2.trans hν₀_le_ν₁⟩

/-- **Main averaging theorem for remotely almost periodic differential systems** (Section 3,
Theorem 3.3): if `f_avg x₀ = 0` at a point `x₀ ∈ Metric.ball 0 r_dom`
where `fderiv ℝ f_avg x₀` is hyperbolic, then there exist `r₀ > 0`, `ν₀ ∈ (0, ν_max]`, and a
jointly continuous family `(t, ν) ↦ φ t ν` on `ℝ × (0, ν₀]` such that for every `ν ∈ (0, ν₀]`,
`t ↦ φ t ν` is the unique remotely almost periodic solution of `dx/dt = ν • f t x ν` remaining
in `Metric.closedBall x₀ r₀`. -/
theorem averaging_rap_existence_uniqueness {n : ℕ} {r_dom ν_max : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hSetup : AveragingSetup r_dom ν_max f f_avg)
    (hx₀ : x₀ ∈ Metric.ball 0 r_dom)
    (hf₀ : f_avg x₀ = 0)
    (hhyp : (fderiv ℝ f_avg x₀).IsSpectrallyHyperbolic) :
    ∃ (r₀ ν₀ : ℝ) (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n)),
      0 < r₀ ∧ ν₀ ∈ Set.Ioc 0 ν_max ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 ν₀) ∧
      ∀ ν ∈ Set.Ioc 0 ν₀,
        IsRAPSolution (fun t x ↦ ν • f t x ν) (fun t ↦ φ t ν) ∧
        (∀ t : ℝ, ‖φ t ν - x₀‖ ≤ r₀) ∧
        (∀ ψ : ℝ → EuclideanSpace ℝ (Fin n),
          IsRAPSolution (fun t x ↦ ν • f t x ν) ψ →
          (∀ t : ℝ, ‖ψ t - x₀‖ ≤ r₀) → ψ = fun t ↦ φ t ν) := by
  have hx₀_lt : ‖x₀‖ < r_dom := by simpa [dist_zero_right] using hx₀
  let r : ℝ := (‖x₀‖ + r_dom) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg x₀]
  have hx₀_r : ‖x₀‖ < r := by dsimp [r]; linarith
  have hr_lt : r < r_dom := by dsimp [r]; linarith
  rcases averaging_transformation hSetup hr_pos hr_lt with
    ⟨ν₁, hν₁, U, Y_inv, F_red, _, _, _, _, _, _, _, hΦ_close, _, hY_inv, hΦ_biLip,
      hΦ_cont, _, hΦ_rap, hSetup_red, hFred_zero, hODE_equiv⟩
  exact averaging_rap_of_transformation hSetup hf₀ hhyp hr_lt hx₀_r hν₁
    hΦ_close hY_inv hΦ_biLip hΦ_cont hΦ_rap hSetup_red hFred_zero hODE_equiv

end AveragingTheoremMain

/-! ### 4. Non-hyperbolic counterexample and planar non-vacuity witness -/

section CounterexampleAndWitness

/-- Sharp counterexample showing Theorem 3.3 (`averaging_rap_existence_uniqueness`) fails when
`fderiv ℝ f_avg x₀` is not spectrally hyperbolic: in dimension `n = 1` with
`f(t, x, ν) = (x₀² + ν) e₀` and `f_avg(x) = x₀² e₀`, we have `AveragingSetup 1 1 f f_avg`,
`f_avg 0 = 0`, and `fderiv ℝ f_avg 0 = 0`, yet for every `ν > 0` the ODE `x'(t) = ν • f t (x t) ν`
admits no bounded (hence no remotely almost periodic) solution on `ℝ`. -/
theorem counterexample_averaging_nonhyperbolic :
    ∃ (r_dom ν_max : ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (f_avg : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x₀ : EuclideanSpace ℝ (Fin 1)),
      AveragingSetup r_dom ν_max f f_avg ∧
      x₀ ∈ Metric.ball 0 r_dom ∧
      f_avg x₀ = 0 ∧
      ¬ (fderiv ℝ f_avg x₀).IsSpectrallyHyperbolic ∧
      ∀ ν > 0, ∀ ψ : ℝ → EuclideanSpace ℝ (Fin 1),
        ¬ IsRAPSolution (fun t x ↦ ν • f t x ν) ψ := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let e₀ : E₁ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let π₀ : E₁ →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let f : ℝ → E₁ → ℝ → E₁ := fun _ x ν ↦ ((π₀ x) ^ 2 + ν) • e₀
  let f_avg : E₁ → E₁ := fun x ↦ ((π₀ x) ^ 2) • e₀
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hπ₀_norm : ∀ x : E₁, |π₀ x| ≤ ‖x‖ := fun x ↦ PiLp.norm_apply_le x 0
  have hf_fderiv : ∀ (t ν : ℝ) (x : E₁),
      HasFDerivAt (fun z ↦ f t z ν) (((2 * π₀ x) • π₀).smulRight e₀) x := fun _ ν x ↦ by
    have h1 : HasFDerivAt (fun z : E₁ ↦ (π₀ z) ^ 2) ((2 * π₀ x) • π₀) x := by
      convert π₀.hasFDerivAt.mul π₀.hasFDerivAt using 1
      · ext z; dsimp [Pi.mul_apply]; ring
      · ext v; simp; ring
    simpa [f] using (h1.add_const ν).smul_const e₀
  have hSetup : AveragingSetup 1 1 f f_avg := by
    refine
      { r_pos := zero_lt_one
        ν_pos := zero_lt_one
        cont := ((((π₀.continuous.comp (continuous_fst.comp continuous_snd)).pow 2).add
          (continuous_snd.comp continuous_snd)).smul continuous_const).continuousOn
        rap := fun ν _ ↦ isUniformlyRAPOn_const_fst
          ((isCompact_closedBall (0 : E₁) 1).uniformContinuousOn_of_continuous
            (((π₀.continuous.pow 2).add continuous_const).smul continuous_const).continuousOn)
          ⟨1 + |ν|, fun x hx ↦ ?_⟩
        diff_on := fun t ν _ x _ ↦ (hf_fderiv t ν x).differentiableAt
        fderiv_equi := fun ν _ ε hε ↦ ⟨ε / 3, by positivity, fun t x _ y _ hxy ↦ ?_⟩
        tendsto_f := fun ε hε ↦ ⟨ε, hε, fun ν hν hν_lt t x _ ↦ ?_⟩
        tendsto_fderiv := fun ε hε ↦ ⟨1, zero_lt_one, fun ν _ _ t x _ ↦ ?_⟩
        mean := fun ε hε ↦ ⟨1, zero_lt_one, fun T hT s x _ ↦ ?_⟩ }
    · have hπ1 : |π₀ x| ≤ 1 := (hπ₀_norm x).trans (mem_closedBall_zero_iff.mp hx)
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
      calc |(π₀ x) ^ 2 + ν| ≤ |(π₀ x) ^ 2| + |ν| := abs_add_le _ _
        _ = |π₀ x| ^ 2 + |ν| := by rw [abs_pow]
        _ ≤ 1 + |ν| := by nlinarith [abs_nonneg (π₀ x)]
    · rw [(hf_fderiv t ν x).fderiv, (hf_fderiv t ν y).fderiv,
        ContinuousLinearMap.opNorm_le_iff hε.le]
      intro v
      have hdiff_eq : (((2 * π₀ x) • π₀).smulRight e₀ - ((2 * π₀ y) • π₀).smulRight e₀) v =
          (2 * (π₀ x - π₀ y) * π₀ v) • e₀ := by
        simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
          ← sub_smul]
        congr 1; ring
      rw [hdiff_eq, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos two_pos]
      have hxy' : |π₀ x - π₀ y| ≤ ε / 3 := by
        rw [← map_sub]; exact (hπ₀_norm (x - y)).trans hxy
      calc 2 * |π₀ x - π₀ y| * |π₀ v| ≤ 2 * (ε / 3) * ‖v‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hxy' zero_le_two) (hπ₀_norm v)
              (abs_nonneg _) (by positivity)
        _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
    · have hsub : f t x ν - f t x 0 = ν • e₀ := by
        dsimp [f]; rw [← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hν.1]
      exact hν_lt.le
    · rw [(hf_fderiv t ν x).fderiv, (hf_fderiv t 0 x).fderiv, sub_self, norm_zero]
      exact hε.le
    · have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
      have hconst : (∫ u in (0 : ℝ)..T, f (s - u) x 0) = T • f_avg x := by
        dsimp [f, f_avg]; rw [intervalIntegral.integral_const]; simp
      rw [hconst, smul_smul, inv_mul_cancel₀ hT_pos.ne', one_smul, sub_self, norm_zero]
      exact hε.le
  have hdfavg_0 : fderiv ℝ f_avg 0 = 0 := by
    have h0_eq : f_avg = fun z ↦ f 0 z 0 := by ext z; simp [f, f_avg]
    rw [h0_eq, (hf_fderiv 0 0 0).fderiv]
    ext v; simp [π₀]
  have hnot_hyp : ¬ (fderiv ℝ f_avg 0).IsSpectrallyHyperbolic := by
    rw [hdfavg_0]
    exact ContinuousLinearMap.not_isSpectrallyHyperbolic_zero
  refine ⟨1, 1, f, f_avg, 0, hSetup, Metric.mem_ball_self zero_lt_one, by simp [f_avg],
    hnot_hyp, ?_⟩
  intro ν hν ψ ⟨hψ_ode, hψ_rap⟩
  rcases hψ_rap.1.exists_nonneg_bound with ⟨B, hB0, hB⟩
  let u : ℝ → ℝ := fun t ↦ π₀ (ψ t)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (ν * (u t ^ 2 + ν)) t := fun t ↦ by
    refine (π₀.hasFDerivAt.comp_hasDerivAt t (hψ_ode t)).congr_deriv ?_
    have he : π₀ e₀ = 1 := rfl
    simp [f, u, he]
  have hu_bd : ∀ t : ℝ, |u t| ≤ B := fun t ↦ (hπ₀_norm (ψ t)).trans (hB t)
  let h : ℝ → ℝ := fun t ↦ u t - ν ^ 2 * t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (ν * u t ^ 2) t := fun t ↦ by
    refine ((hu_deriv t).sub ((hasDerivAt_id t).const_mul (ν ^ 2))).congr_deriv ?_
    simp only [mul_one]; ring
  have hh_mono : Monotone h := monotone_of_deriv_nonneg (fun t ↦ (hh_deriv t).differentiableAt)
    (fun t ↦ by rw [(hh_deriv t).deriv]; positivity)
  let T : ℝ := (2 * B + 1) / ν ^ 2
  have hmono_T := hh_mono (by positivity : (0 : ℝ) ≤ T)
  dsimp [h] at hmono_T
  have hνT : ν ^ 2 * T = 2 * B + 1 := by dsimp [T]; field_simp [hν.ne']
  have hu0 : -B ≤ u 0 := (abs_le.mp (hu_bd 0)).1
  have huT : u T ≤ B := (abs_le.mp (hu_bd T)).2
  linarith

/-- Concrete planar non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` jointly inhabiting
`AveragingSetup 1 1`, `x₀ ∈ Metric.ball 0 1`, `f_avg x₀ = 0`, and
`(fderiv ℝ f_avg x₀).IsSpectrallyHyperbolic` with hyperbolic saddle linearization `diag(-1, 2)` and
non-Bohr-almost-periodic remotely almost periodic forcing `cos t + (1 + t^2)⁻¹ + ν`. -/
theorem nonvacuity_averaging_2d :
    ∃ (r_dom ν_max : ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (f_avg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      AveragingSetup r_dom ν_max f f_avg ∧
      x₀ ∈ Metric.ball 0 r_dom ∧
      f_avg x₀ = 0 ∧
      (fderiv ℝ f_avg x₀).IsSpectrallyHyperbolic := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let W : Set E₂ := Metric.closedBall 0 1
  let e0 : E₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : E₂ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let π0 : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π1 : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let A₂ : E₂ →L[ℝ] E₂ := -(π0.smulRight e0) + (2 : ℝ) • (π1.smulRight e1)
  let g : ℝ → ℝ → ℝ := fun t ν ↦ Real.cos t + (1 + t ^ 2)⁻¹ + ν
  let f : ℝ → E₂ → ℝ → E₂ := fun t x ν ↦ A₂ x + g t ν • e0
  let f_avg : E₂ → E₂ := fun x ↦ A₂ x
  have he0_norm : ‖e0‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hg_rap : ∀ ν : ℝ, IsRemotelyAlmostPeriodic (fun t ↦ g t ν) := fun ν ↦
    (((isRemotelyAlmostPeriodic_of_odeIsBohrAlmostPeriodic
      (odeIsBohrAlmostPeriodic_of_periodic Real.cos_periodic Real.two_pi_pos
        Real.continuous_cos)).add
        isRemotelyAlmostPeriodic_inv_one_add_sq).add (isRemotelyAlmostPeriodic_const ν))
  have hf_fderiv : ∀ (t ν : ℝ) (x : E₂), HasFDerivAt (fun z ↦ f t z ν) A₂ x := fun t ν x ↦ by
    simpa [f] using A₂.hasFDerivAt.add_const (g t ν • e0)
  have hSetup : AveragingSetup 1 1 f f_avg := by
    refine
      { r_pos := zero_lt_one
        ν_pos := zero_lt_one
        cont := ?_
        rap := fun ν _ ↦
          (isUniformlyRAPOn_const_fst A₂.uniformContinuous.uniformContinuousOn
            ⟨‖A₂‖, fun x hx ↦ (A₂.le_opNorm x).trans
              (mul_le_of_le_one_right (norm_nonneg A₂) (mem_closedBall_zero_iff.mp hx))⟩).add
          (((hg_rap ν).smul (isRemotelyAlmostPeriodic_const e0)).isUniformlyRAPOn_const_snd W)
        diff_on := fun t ν _ x _ ↦ (hf_fderiv t ν x).differentiableAt
        fderiv_equi := fun ν _ ε hε ↦ ⟨1, zero_lt_one, fun t x _ y _ _ ↦ by
          rw [(hf_fderiv t ν x).fderiv, (hf_fderiv t ν y).fderiv, sub_self, norm_zero]
          exact hε.le⟩
        tendsto_f := fun ε hε ↦ ⟨ε, hε, fun ν hν hν_lt t x _ ↦ ?_⟩
        tendsto_fderiv := fun ε hε ↦ ⟨1, zero_lt_one, fun ν _ _ t x _ ↦ by
          rw [(hf_fderiv t ν x).fderiv, (hf_fderiv t 0 x).fderiv, sub_self, norm_zero]
          exact hε.le⟩
        mean := ?_ }
    · have hg_cont : Continuous (fun p : ℝ × E₂ × ℝ ↦ g p.1 p.2.2) :=
        ((Real.continuous_cos.comp continuous_fst).add
          ((continuous_const.add (continuous_fst.pow 2)).inv₀
            fun p ↦ by dsimp; linarith [sq_nonneg p.1])).add
          (continuous_snd.comp continuous_snd)
      exact ((A₂.continuous.comp (continuous_fst.comp continuous_snd)).add
        (hg_cont.smul continuous_const)).continuousOn
    · have hsub : f t x ν - f t x 0 = ν • e0 := by
        dsimp [f, g]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hν.1]
      exact hν_lt.le
    · have hm := hasUniformMeanOn_periodic_add_tendsto_zero (W := W)
        (P := 2 * Real.pi) Real.two_pi_pos
        (f_per := fun t (x : E₂) ↦ A₂ x + Real.cos t • e0)
        (f_van := fun t (_ : E₂) ↦ (1 + t ^ 2)⁻¹ • e0)
        (fun t x _ ↦ by simp [Real.cos_add_two_pi])
        (fun x _ ↦ continuous_const.add (Real.continuous_cos.smul continuous_const))
        ⟨‖A₂‖ + 1, fun t _ x hx ↦ by
          calc ‖A₂ x + Real.cos t • e0‖ ≤ ‖A₂ x‖ + ‖Real.cos t • e0‖ := norm_add_le _ _
            _ ≤ ‖A₂‖ + 1 := add_le_add
                ((A₂.le_opNorm x).trans
                  (mul_le_of_le_one_right (norm_nonneg A₂) (mem_closedBall_zero_iff.mp hx)))
                (by
                  rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
                  exact Real.abs_cos_le_one t)⟩
        (fun _ _ ↦ ((continuous_const.add (continuous_id.pow 2)).inv₀
          fun t ↦ by dsimp; linarith [sq_nonneg t]).smul continuous_const)
        ⟨1, fun t _ _ ↦ by
          rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])⟩
        (fun ε hε ↦ ⟨Real.sqrt (ε⁻¹) + 1, by positivity, fun t ht _ _ ↦ by
          have hsq : ε⁻¹ ≤ 1 + t ^ 2 := by
            have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith : Real.sqrt (ε⁻¹) ≤ |t|) 2
            rw [Real.sq_sqrt (by positivity), sq_abs] at h2; linarith
          rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (by positivity)]
          exact inv_le_of_inv_le₀ hε hsq⟩)
      have havg_eq : (fun x : E₂ ↦ (2 * Real.pi)⁻¹ •
          ∫ t in (0 : ℝ)..(2 * Real.pi), (A₂ x + Real.cos t • e0)) = f_avg := by
        funext x
        have hcos_int : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t = 0 := by
          rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]
        have hsum_int : (∫ t in (0 : ℝ)..(2 * Real.pi), (A₂ x + Real.cos t • e0)) =
            (∫ _ in (0 : ℝ)..(2 * Real.pi), A₂ x) +
              ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t • e0 :=
          intervalIntegral.integral_add intervalIntegrable_const
            ((Real.continuous_cos.smul continuous_const).intervalIntegrable _ _)
        have hsmul_int : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t • e0) =
            (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t) • e0 :=
          intervalIntegral.integral_smul_const Real.cos e0
        rw [hsum_int, intervalIntegral.integral_const, hsmul_int,
          hcos_int, zero_smul, add_zero, sub_zero, smul_smul,
          inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
      rw [havg_eq] at hm
      intro ε hε
      rcases hm ε hε with ⟨T₀, hT₀, hT₀_m⟩
      refine ⟨T₀, hT₀, fun T hT s x hx ↦ ?_⟩
      have heq_f : ∀ u, f (s - u) x 0 =
          (A₂ x + Real.cos (s - u) • e0) + (1 + (s - u) ^ 2)⁻¹ • e0 := fun u ↦ by
        dsimp [f, g]; rw [add_zero, add_smul, add_assoc]
      simpa only [heq_f] using hT₀_m T hT s x hx
  have hhyp : (fderiv ℝ f_avg 0).IsSpectrallyHyperbolic := by
    rw [show fderiv ℝ f_avg 0 = A₂ from A₂.fderiv,
      ContinuousLinearMap.isSpectrallyHyperbolic_iff_forall_rotating_pair_eq_zero]
    have he0_0 : (e0 : E₂).ofLp 0 = 1 := by simp [e0]
    have he0_1 : (e0 : E₂).ofLp 1 = 0 := by simp [e0]
    have he1_0 : (e1 : E₂).ofLp 0 = 0 := by simp [e1]
    have he1_1 : (e1 : E₂).ofLp 1 = 1 := by simp [e1]
    have hA2_apply : ∀ v : E₂,
        (A₂ v).ofLp 0 = -v.ofLp 0 ∧ (A₂ v).ofLp 1 = 2 * v.ofLp 1 := fun v ↦ by
      have hπ0 : π0 v = v.ofLp 0 := rfl
      have hπ1 : π1 v = v.ofLp 1 := rfl
      dsimp [A₂]
      rw [add_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smulRight_apply, hπ0, hπ1]
      constructor
      · rw [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, he0_0, he1_0]
        ring
      · rw [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, he0_1, he1_1]
        ring
    intro ω v w hv hw
    have hv0 : -v.ofLp 0 = -ω * w.ofLp 0 := by
      have h := congrArg (fun u : E₂ ↦ u.ofLp 0) hv
      rwa [(hA2_apply v).1, PiLp.smul_apply, smul_eq_mul] at h
    have hw0 : -w.ofLp 0 = ω * v.ofLp 0 := by
      have h := congrArg (fun u : E₂ ↦ u.ofLp 0) hw
      rwa [(hA2_apply w).1, PiLp.smul_apply, smul_eq_mul] at h
    have hv1 : 2 * v.ofLp 1 = -ω * w.ofLp 1 := by
      have h := congrArg (fun u : E₂ ↦ u.ofLp 1) hv
      rwa [(hA2_apply v).2, PiLp.smul_apply, smul_eq_mul] at h
    have hw1 : 2 * w.ofLp 1 = ω * v.ofLp 1 := by
      have h := congrArg (fun u : E₂ ↦ u.ofLp 1) hw
      rwa [(hA2_apply w).2, PiLp.smul_apply, smul_eq_mul] at h
    have h0_zero : v.ofLp 0 = 0 ∧ w.ofLp 0 = 0 := by
      have hsum : (1 + ω ^ 2) * v.ofLp 0 = 0 ∧ (1 + ω ^ 2) * w.ofLp 0 = 0 :=
        ⟨by linear_combination -hv0 - ω * hw0, by linear_combination -hw0 + ω * hv0⟩
      exact ⟨(mul_eq_zero.mp hsum.1).resolve_left (by positivity),
        (mul_eq_zero.mp hsum.2).resolve_left (by positivity)⟩
    have h1_zero : v.ofLp 1 = 0 ∧ w.ofLp 1 = 0 := by
      have hsum : (4 + ω ^ 2) * v.ofLp 1 = 0 ∧ (4 + ω ^ 2) * w.ofLp 1 = 0 :=
        ⟨by linear_combination 2 * hv1 - ω * hw1, by linear_combination 2 * hw1 + ω * hv1⟩
      exact ⟨(mul_eq_zero.mp hsum.1).resolve_left (by positivity),
        (mul_eq_zero.mp hsum.2).resolve_left (by positivity)⟩
    exact ⟨by ext i; fin_cases i <;> simp [h0_zero, h1_zero],
      by ext i; fin_cases i <;> simp [h0_zero, h1_zero]⟩
  exact ⟨1, 1, f, f_avg, 0, hSetup, Metric.mem_ball_self zero_lt_one, by simp [f_avg], hhyp⟩

end CounterexampleAndWitness

end Papers.arxiv_2509_11069
