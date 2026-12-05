module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, "Viscous pressureless flows with
   free boundary in one space dimension: The constant viscosity case", arXiv:2504.05130,
   https://arxiv.org/abs/2504.05130. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_05130.AlmostPressurelessThetaxx

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Almost-Pressureless Navier–Stokes–Fourier Flow: Eulerian Energy & Dissipation Bounds

Eulerian instantaneous energy, integrated dissipation, and uniform particle-velocity $L^\infty$
bounds pulled back from the Lagrangian weighted energy ceiling (Section 3.3 of `arXiv:2504.05130`).
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccTh {f : ℝ → ℝ} {α β : ℝ} (hab : α ≤ β)
    (hf : ContinuousOn f (Set.Icc α β)) :
    IntervalIntegrable f volume α β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sliceTh {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma slice_domTh {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (movingDomain a b)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun y ↦ f y t) (Set.Icc (a t) (b t)) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hy ↦ ⟨ht, hy⟩

private lemma contOn_space_integral_hr {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))) :
    ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, g x s) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (t₀ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (t₀ + 1) ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ) := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  obtain ⟨δ₀, hδ₀_pos, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous (hg.mono hsub)) (ε / 4) (by linarith)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [← intervalIntegral.integral_sub (intIccTh (by norm_num) (sliceTh hg hs))
    (intIccTh (by norm_num) (sliceTh hg ht₀))]
  calc
    |∫ x in (-1 : ℝ)..1, (g x s - g x t₀)|
        ≤ ∫ x in (-1 : ℝ)..1, |g x s - g x t₀| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _ in (-1 : ℝ)..1, (ε / 4) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            (intIccTh (by norm_num) ((sliceTh hg hs).sub (sliceTh hg ht₀)).abs)
            intervalIntegrable_const
          intro x hx
          have hd : dist (x, s) (x, t₀) < δ₀ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            exact lt_of_lt_of_le hdist (min_le_left _ _)
          have habs := abs_le.mp (hdist.le.trans (min_le_right _ _))
          exact (hmod (x, s) ⟨hx, hs, by linarith⟩
            (x, t₀) ⟨hx, ht₀, by linarith⟩ hd).le
    _ = ε / 2 := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ < ε := by linarith

/-! ### 1. Large-Parameter Threshold $M_0(\mu, \kappa, \text{initial data})$ -/
namespace NSFLagrangianTrajectoryMap

variable {μ κ M : ℝ} {a b : ℝ → ℝ} {ρ u θ : ℝ → ℝ → ℝ}
  {sol : EulerianNSFSol μ κ M a b ρ u θ} (tr : NSFLagrangianTrajectoryMap sol)

include tr in
private theorem thm_almost_pressureless_thetayt_s (hμ : 0 < μ) (hκ : 0 < κ)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    {C_eta C_Thetaxx C_Θx_sup V_sup_sq : ℝ}
    (hC_eta_bd : ∀ {t : ℝ}, 0 ≤ t → ∫ x in (-1 : ℝ)..1, tr.ηxx x t ^ 2 ≤ C_eta ^ 2)
    (hC_Thetaxx_bd : ∀ {t : ℝ}, 0 ≤ t →
      ∫ x in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).Θxx x t ^ 2 ≤
        C_Thetaxx * Real.exp (-(tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t))
    (hΘx_sup_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(tr.toLagrangianNSFSol hμ).Θx x t| ≤
        C_Θx_sup * Real.exp (-((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ / 2) * t))
    (hV_sup_nn : 0 ≤ V_sup_sq)
    (hv_sup_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ x ∈ Set.Icc (-1 : ℝ) 1, u (tr.η x t) t ^ 2 ≤ V_sup_sq)
    {T : ℝ} :
    let lsol := tr.toLagrangianNSFSol hμ
    let c₃ := lsol.nsfJacobianBound μ
    let c₁ := lsol.nsfDecayRate μ κ
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∫ y in (a s)..(b s), sol.θyt y s ^ 2 ≤
        (4 * c₃) * (∫ x in (-1 : ℝ)..1, lsol.Θxt x s ^ 2) +
        (4 * c₃ ^ 3 * C_Θx_sup ^ 2) * (∫ x in (-1 : ℝ)..1, lsol.vx x s ^ 2) +
        (4 * c₃ ^ 3 * V_sup_sq * C_Thetaxx + 4 * c₃ ^ 5 * V_sup_sq * C_Θx_sup ^ 2 * C_eta ^ 2) *
          Real.exp (-c₁ * s) := by
  intro lsol c₃ c₁ s hs
  have hc₃_pos : 0 < c₃ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < c₁ := lsol.nsfDecayRate_pos hμ hκ
  have heq_θyt := tr.integral_eulerian_eq_lagrangian hs.1 ((slice_domTh sol.θyt_cont hs.1).pow 2)
  dsimp only [Pi.pow_apply] at heq_θyt
  rw [heq_θyt]
  have hpt_θyt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      sol.θyt (tr.η x s) s ^ 2 * tr.ηx x s ≤
        (4 * c₃) * tr.Θxt x s ^ 2 +
        (4 * c₃ ^ 3 * V_sup_sq) * lsol.Θxx x s ^ 2 +
        (4 * c₃ ^ 5 * V_sup_sq * C_Θx_sup ^ 2 * Real.exp (-c₁ * s)) * tr.ηxx x s ^ 2 +
        (4 * c₃ ^ 3 * C_Θx_sup ^ 2) * lsol.vx x s ^ 2 := by
    intro x hx
    obtain ⟨_, _, _, hinv_x⟩ := lsol.jacobian_bounds_of_apriori hμ hκ (hap hs.1) hx ⟨hs.1, le_rfl⟩
    have hη_pos := tr.ηx_pos hx hs.1
    have hη_ne := hη_pos.ne'
    have hΘxt := tr.Θxt_eq_material hx hs.1
    have hθyt_mul : sol.θyt (tr.η x s) s * tr.ηx x s =
        tr.Θxt x s -
        u (tr.η x s) s * (lsol.Θxx x s / tr.ηx x s) +
        u (tr.η x s) s * (lsol.Θx x s / tr.ηx x s ^ 2) * tr.ηxx x s -
        (lsol.Θx x s * lsol.vx x s) / tr.ηx x s := by
      dsimp only [lsol]
      simp only [toLagrangianNSFSol_Θxx_apply, toLagrangianNSFSol_Θx_apply,
        toLagrangianNSFSol_vx_apply]
      have h1 : (sol.θyt (tr.η x s) s + sol.θyy (tr.η x s) s * u (tr.η x s) s) * tr.ηx x s +
          sol.θy (tr.η x s) s * (sol.uy (tr.η x s) s * tr.ηx x s) =
          sol.θyt (tr.η x s) s * tr.ηx x s +
          u (tr.η x s) s * ((sol.θyy (tr.η x s) s * tr.ηx x s ^ 2 +
            sol.θy (tr.η x s) s * tr.ηxx x s) / tr.ηx x s) -
          u (tr.η x s) s * ((sol.θy (tr.η x s) s * tr.ηx x s) / tr.ηx x s ^ 2) * tr.ηxx x s +
          ((sol.θy (tr.η x s) s * tr.ηx x s) * (sol.uy (tr.η x s) s * tr.ηx x s)) / tr.ηx x s := by
        field_simp; simp only [sq]; ring
      linarith
    have hquad4 : (sol.θyt (tr.η x s) s * tr.ηx x s) ^ 2 ≤
        4 * tr.Θxt x s ^ 2 +
        4 * (u (tr.η x s) s * (lsol.Θxx x s / tr.ηx x s)) ^ 2 +
        4 * (u (tr.η x s) s * (lsol.Θx x s / tr.ηx x s ^ 2) * tr.ηxx x s) ^ 2 +
        4 * ((lsol.Θx x s * lsol.vx x s) / tr.ηx x s) ^ 2 := by
      rw [hθyt_mul]
      set p1 := tr.Θxt x s
      set p2 := u (tr.η x s) s * (lsol.Θxx x s / tr.ηx x s)
      set p3 := u (tr.η x s) s * (lsol.Θx x s / tr.ηx x s ^ 2) * tr.ηxx x s
      set p4 := (lsol.Θx x s * lsol.vx x s) / tr.ηx x s
      linarith [sq_nonneg (p1 + p2), sq_nonneg (p1 - p3), sq_nonneg (p1 + p4),
        sq_nonneg (p2 + p3), sq_nonneg (p2 - p4), sq_nonneg (p3 + p4),
        show (p1 - p2 + p3 - p4) ^ 2 + (p1 + p2) ^ 2 + (p1 - p3) ^ 2 + (p1 + p4) ^ 2 +
          (p2 + p3) ^ 2 + (p2 - p4) ^ 2 + (p3 + p4) ^ 2 =
          4 * p1 ^ 2 + 4 * p2 ^ 2 + 4 * p3 ^ 2 + 4 * p4 ^ 2 by ring]
    have hinv_sq : (tr.ηx x s ^ 2)⁻¹ ≤ c₃ ^ 2 := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hinv_x 2
    have hinv_fourth : ((tr.ηx x s ^ 2) ^ 2)⁻¹ ≤ c₃ ^ 4 := by
      rw [← inv_pow, show c₃ ^ 4 = (c₃ ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (sq_nonneg _)) hinv_sq 2
    have hΘx_sq_s : lsol.Θx x s ^ 2 ≤ C_Θx_sup ^ 2 * Real.exp (-c₁ * s) := by
      rw [← sq_abs]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hΘx_sup_bd hs.1 x hx) 2
      rw [mul_pow, show Real.exp (-(c₁ / 2) * s) ^ 2 = Real.exp (-c₁ * s) by
        rw [sq, ← Real.exp_add]; congr 1; ring] at hsq
      exact hsq
    have hΘx_sq_1 : lsol.Θx x s ^ 2 ≤ C_Θx_sup ^ 2 :=
      hΘx_sq_s.trans (by
        have hexp_le : Real.exp (-c₁ * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₁_pos.le) hs.1)
        have hm := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg C_Θx_sup)
        linarith [mul_one (C_Θx_sup ^ 2)])
    have hb2 : (u (tr.η x s) s * (lsol.Θxx x s / tr.ηx x s)) ^ 2 ≤
        c₃ ^ 2 * V_sup_sq * lsol.Θxx x s ^ 2 := by
      rw [mul_pow, div_pow, div_eq_mul_inv]
      have h1 : u (tr.η x s) s ^ 2 * (lsol.Θxx x s ^ 2 * (tr.ηx x s ^ 2)⁻¹) ≤
          V_sup_sq * (lsol.Θxx x s ^ 2 * c₃ ^ 2) :=
        mul_le_mul (hv_sup_bd hs.1 x hx)
          (mul_le_mul_of_nonneg_left hinv_sq (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _))) hV_sup_nn
      linarith [show V_sup_sq * (lsol.Θxx x s ^ 2 * c₃ ^ 2) =
        c₃ ^ 2 * V_sup_sq * lsol.Θxx x s ^ 2 by ring]
    have hb3 : (u (tr.η x s) s * (lsol.Θx x s / tr.ηx x s ^ 2) * tr.ηxx x s) ^ 2 ≤
        c₃ ^ 4 * V_sup_sq * C_Θx_sup ^ 2 * Real.exp (-c₁ * s) * tr.ηxx x s ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, div_eq_mul_inv]
      have h1 : lsol.Θx x s ^ 2 * ((tr.ηx x s ^ 2) ^ 2)⁻¹ ≤
          (C_Θx_sup ^ 2 * Real.exp (-c₁ * s)) * c₃ ^ 4 :=
        (mul_le_mul_of_nonneg_right hΘx_sq_s (inv_nonneg.mpr (sq_nonneg _))).trans
          (mul_le_mul_of_nonneg_left hinv_fourth
            (mul_nonneg (sq_nonneg C_Θx_sup) (Real.exp_pos (-c₁ * s)).le))
      have h2 : u (tr.η x s) s ^ 2 * (lsol.Θx x s ^ 2 * ((tr.ηx x s ^ 2) ^ 2)⁻¹) ≤
          V_sup_sq * ((C_Θx_sup ^ 2 * Real.exp (-c₁ * s)) * c₃ ^ 4) :=
        (mul_le_mul_of_nonneg_right (hv_sup_bd hs.1 x hx)
            (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _)))).trans
          (mul_le_mul_of_nonneg_left h1 hV_sup_nn)
      have hm := mul_le_mul_of_nonneg_right h2 (sq_nonneg (tr.ηxx x s))
      linarith [show V_sup_sq * ((C_Θx_sup ^ 2 * Real.exp (-c₁ * s)) * c₃ ^ 4) * tr.ηxx x s ^ 2 =
        c₃ ^ 4 * V_sup_sq * C_Θx_sup ^ 2 * Real.exp (-c₁ * s) * tr.ηxx x s ^ 2 by ring]
    have hb4 : ((lsol.Θx x s * lsol.vx x s) / tr.ηx x s) ^ 2 ≤
        c₃ ^ 2 * C_Θx_sup ^ 2 * lsol.vx x s ^ 2 := by
      rw [div_pow, mul_pow, div_eq_mul_inv]
      have h1 : (lsol.Θx x s ^ 2 * lsol.vx x s ^ 2) * (tr.ηx x s ^ 2)⁻¹ ≤
          (C_Θx_sup ^ 2 * lsol.vx x s ^ 2) * c₃ ^ 2 :=
        (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hΘx_sq_1 (sq_nonneg (lsol.vx x s)))
            (inv_nonneg.mpr (sq_nonneg _))).trans
          (mul_le_mul_of_nonneg_left hinv_sq
            (mul_nonneg (sq_nonneg C_Θx_sup) (sq_nonneg (lsol.vx x s))))
      linarith [show C_Θx_sup ^ 2 * lsol.vx x s ^ 2 * c₃ ^ 2 =
        c₃ ^ 2 * C_Θx_sup ^ 2 * lsol.vx x s ^ 2 by ring]
    have heq_lhs : sol.θyt (tr.η x s) s ^ 2 * tr.ηx x s =
        (sol.θyt (tr.η x s) s * tr.ηx x s) ^ 2 * (tr.ηx x s)⁻¹ := by field_simp
    rw [heq_lhs]
    have hquad_nn : 0 ≤ 4 * tr.Θxt x s ^ 2 +
        4 * (u (tr.η x s) s * (lsol.Θxx x s / tr.ηx x s)) ^ 2 +
        4 * (u (tr.η x s) s * (lsol.Θx x s / tr.ηx x s ^ 2) * tr.ηxx x s) ^ 2 +
        4 * ((lsol.Θx x s * lsol.vx x s) / tr.ηx x s) ^ 2 := by
      linarith [sq_nonneg (tr.Θxt x s),
        sq_nonneg (u (tr.η x s) s * (lsol.Θxx x s / tr.ηx x s)),
        sq_nonneg (u (tr.η x s) s * (lsol.Θx x s / tr.ηx x s ^ 2) * tr.ηxx x s),
        sq_nonneg ((lsol.Θx x s * lsol.vx x s) / tr.ηx x s)]
    have hm := mul_le_mul hquad4 hinv_x (inv_nonneg.mpr hη_pos.le) hquad_nn
    change (sol.θyt (tr.η x s) s * tr.ηx x s) ^ 2 * (tr.ηx x s)⁻¹ ≤ _ * c₃ at hm
    have hquad_c₃ := mul_le_mul_of_nonneg_right
      (by linarith [hb2, hb3, hb4] :
        4 * tr.Θxt x s ^ 2 +
          4 * (u (tr.η x s) s * (lsol.Θxx x s / tr.ηx x s)) ^ 2 +
          4 * (u (tr.η x s) s * (lsol.Θx x s / tr.ηx x s ^ 2) * tr.ηxx x s) ^ 2 +
          4 * ((lsol.Θx x s * lsol.vx x s) / tr.ηx x s) ^ 2 ≤
        4 * tr.Θxt x s ^ 2 +
          4 * (c₃ ^ 2 * V_sup_sq * lsol.Θxx x s ^ 2) +
          4 * (c₃ ^ 4 * V_sup_sq * C_Θx_sup ^ 2 * Real.exp (-c₁ * s) * tr.ηxx x s ^ 2) +
          4 * (c₃ ^ 2 * C_Θx_sup ^ 2 * lsol.vx x s ^ 2))
      hc₃_pos.le
    linarith [hm, hquad_c₃, show (4 * tr.Θxt x s ^ 2 +
        4 * (c₃ ^ 2 * V_sup_sq * lsol.Θxx x s ^ 2) +
        4 * (c₃ ^ 4 * V_sup_sq * C_Θx_sup ^ 2 * Real.exp (-c₁ * s) * tr.ηxx x s ^ 2) +
        4 * (c₃ ^ 2 * C_Θx_sup ^ 2 * lsol.vx x s ^ 2)) * c₃ =
        4 * c₃ * tr.Θxt x s ^ 2 + 4 * c₃ ^ 3 * V_sup_sq * lsol.Θxx x s ^ 2 +
        4 * c₃ ^ 5 * V_sup_sq * C_Θx_sup ^ 2 * Real.exp (-c₁ * s) * tr.ηxx x s ^ 2 +
        4 * c₃ ^ 3 * C_Θx_sup ^ 2 * lsol.vx x s ^ 2 by ring]
  have hθyt_pull : ContinuousOn (fun x ↦ sol.θyt (tr.η x s) s) (Set.Icc (-1 : ℝ) 1) :=
    sol.θyt_cont.comp ((sliceTh tr.η_cont hs.1).prodMk continuousOn_const)
      (fun x hx ↦ ⟨hs.1, tr.η_mem_domain hx hs.1⟩)
  have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (intIccTh (by norm_num) ((hθyt_pull.pow 2).mul (sliceTh tr.ηx_cont hs.1)))
    (intIccTh (by norm_num)
      ((((continuousOn_const.mul ((sliceTh lsol.Θxt_cont hs.1).pow 2)).add
        (continuousOn_const.mul ((sliceTh lsol.Θxx_cont hs.1).pow 2))).add
        (continuousOn_const.mul ((sliceTh tr.ηxx_cont hs.1).pow 2))).add
        (continuousOn_const.mul ((sliceTh lsol.vx_cont hs.1).pow 2))))
    hpt_θyt
  have ha1 := intervalIntegral.integral_add
    (intIccTh (by norm_num)
      ((((continuousOn_const (c := 4 * c₃)).mul ((sliceTh lsol.Θxt_cont hs.1).pow 2)).add
        ((continuousOn_const (c := 4 * c₃ ^ 3 * V_sup_sq)).mul
          ((sliceTh lsol.Θxx_cont hs.1).pow 2))).add
        ((continuousOn_const (c := 4 * c₃ ^ 5 * V_sup_sq * C_Θx_sup ^ 2 * Real.exp (-c₁ * s))).mul
          ((sliceTh tr.ηxx_cont hs.1).pow 2))))
    (intIccTh (by norm_num)
      ((continuousOn_const (c := 4 * c₃ ^ 3 * C_Θx_sup ^ 2)).mul
        ((sliceTh lsol.vx_cont hs.1).pow 2)))
  have ha2 := intervalIntegral.integral_add
    (intIccTh (by norm_num)
      (((continuousOn_const (c := 4 * c₃)).mul ((sliceTh lsol.Θxt_cont hs.1).pow 2)).add
        ((continuousOn_const (c := 4 * c₃ ^ 3 * V_sup_sq)).mul
          ((sliceTh lsol.Θxx_cont hs.1).pow 2))))
    (intIccTh (by norm_num)
      ((continuousOn_const (c := 4 * c₃ ^ 5 * V_sup_sq * C_Θx_sup ^ 2 * Real.exp (-c₁ * s))).mul
        ((sliceTh tr.ηxx_cont hs.1).pow 2)))
  have ha3 := intervalIntegral.integral_add
    (intIccTh (by norm_num)
      ((continuousOn_const (c := 4 * c₃)).mul ((sliceTh lsol.Θxt_cont hs.1).pow 2)))
    (intIccTh (by norm_num)
      ((continuousOn_const (c := 4 * c₃ ^ 3 * V_sup_sq)).mul
        ((sliceTh lsol.Θxx_cont hs.1).pow 2)))
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hm ha1 ha2 ha3
  rw [ha1, ha2, ha3, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  have hb_Θxx := mul_le_mul_of_nonneg_left (hC_Thetaxx_bd hs.1)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hc₃_pos.le 3)) hV_sup_nn)
  have hb_eta := mul_le_mul_of_nonneg_left (hC_eta_bd hs.1)
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hc₃_pos.le 5))
          hV_sup_nn)
        (sq_nonneg C_Θx_sup))
      (Real.exp_pos (-c₁ * s)).le)
  linarith [show 4 * c₃ ^ 3 * V_sup_sq * (C_Thetaxx * Real.exp (-lsol.nsfDecayRate μ κ * s)) +
      4 * c₃ ^ 5 * V_sup_sq * C_Θx_sup ^ 2 * Real.exp (-lsol.nsfDecayRate μ κ * s) * C_eta ^ 2 =
      (4 * c₃ ^ 3 * V_sup_sq * C_Thetaxx +
        4 * c₃ ^ 5 * V_sup_sq * C_Θx_sup ^ 2 * C_eta ^ 2) *
        Real.exp (-lsol.nsfDecayRate μ κ * s) by ring]

include tr in
theorem thm_almost_pressureless_dissipation (hμ : 0 < μ) (hκ : 0 < κ) (hM1 : 1 ≤ M)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t →
      (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤
        (tr.toLagrangianNSFSol hμ).nsfEnergyBound μ κ)
    {C_eta C_vxx C_Thetaxx C_Θx_sup V_sup_sq : ℝ}
    (hC_eta_bd : ∀ {t : ℝ}, 0 ≤ t → ∫ x in (-1 : ℝ)..1, tr.ηxx x t ^ 2 ≤ C_eta ^ 2)
    (hC_vxx_nn : 0 ≤ C_vxx)
    (hC_vxx_bd : ∀ {t : ℝ}, 0 ≤ t →
      ∫ x in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).vxx x t ^ 2 ≤
        C_vxx * Real.exp (-(tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t))
    (hC_Thetaxx_nn : 0 ≤ C_Thetaxx)
    (hC_Thetaxx_bd : ∀ {t : ℝ}, 0 ≤ t →
      ∫ x in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).Θxx x t ^ 2 ≤
        C_Thetaxx * Real.exp (-(tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t))
    (hΘx_sup_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(tr.toLagrangianNSFSol hμ).Θx x t| ≤
        C_Θx_sup * Real.exp (-((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ / 2) * t))
    (hV_sup_nn : 0 ≤ V_sup_sq)
    (hv_sup_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ x ∈ Set.Icc (-1 : ℝ) 1, u (tr.η x t) t ^ 2 ≤ V_sup_sq)
    {T : ℝ} (hT : 0 ≤ T) :
    let lsol := tr.toLagrangianNSFSol hμ
    let B := lsol.nsfEnergyBound μ κ
    let c₃ := lsol.nsfJacobianBound μ
    let c₁ := lsol.nsfDecayRate μ κ
    let K_Θx := lsol.initialTempGradEnergy + (c₁ + 1) * B
    let K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
    ∫ t in (0 : ℝ)..T,
      ((∫ y in (a t)..(b t), sol.uy y t ^ 2) +
        (∫ y in (a t)..(b t), sol.uyt y t ^ 2) +
        (∫ y in (a t)..(b t), sol.θy y t ^ 2) +
        (∫ y in (a t)..(b t), sol.θyt y t ^ 2)) ≤
    (2 * c₃ + 8 * c₃ + 4 * c₃ ^ 3 * K_vx + 4 * c₃ ^ 3 * C_Θx_sup ^ 2) * B +
      (4 * c₃ ^ 3 * V_sup_sq * C_vxx + 4 * c₃ ^ 5 * V_sup_sq * K_vx * C_eta ^ 2 +
        4 * c₃ ^ 3 * V_sup_sq * C_Thetaxx + 4 * c₃ ^ 5 * V_sup_sq * C_Θx_sup ^ 2 * C_eta ^ 2) *
        (1 / c₁) := by
  intro lsol B c₃ c₁ K_Θx K_vx
  have hB_nn : 0 ≤ B := lsol.nsfEnergyBound_nonneg hμ hκ
  have hc₃_pos : 0 < c₃ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < c₁ := lsol.nsfDecayRate_pos hμ hκ
  have hK_Θx_nn : 0 ≤ K_Θx := by have := lsol.initialTempGradEnergy_nonneg; positivity
  have hK_vx_nn : 0 ≤ K_vx := by have := lsol.vxSupCoeff_pos hμ; positivity
  have hE_T := hE_le hT
  have hdiss_T :
      (∫ s in (0 : ℝ)..T, Real.exp (c₁ * s) *
        ((∫ x in (-1 : ℝ)..1, lsol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, lsol.vxt x s ^ 2))) +
      (∫ s in (0 : ℝ)..T, Real.exp (c₁ * s) *
        ((∫ x in (-1 : ℝ)..1, lsol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, lsol.Θxt x s ^ 2))) ≤ B := by
    dsimp only [lsol, c₁, B] at hE_T ⊢
    rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_T
    simp only [toLagrangianNSFSol_v_apply, toLagrangianNSFSol_vt_apply,
      toLagrangianNSFSol_Θ_apply, toLagrangianNSFSol_Θt_apply, toLagrangianNSFSol_vx_apply,
      toLagrangianNSFSol_vxt_apply, toLagrangianNSFSol_Θx_apply,
      toLagrangianNSFSol_Θxt_apply] at hE_T ⊢
    have p1 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * T) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y T) T ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _))
    have p2 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * T) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.vt y T ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _))
    have p3 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * T) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * θ (tr.η y T) T ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _))
    have p4 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * T) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.Θt y T ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _))
    linarith
  have hexp_cont_Ici : ContinuousOn (fun s : ℝ ↦ Real.exp (c₁ * s)) (Set.Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hc_vx_Ici : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, lsol.vx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_hr (g := fun x s ↦ lsol.vx x s ^ 2) (lsol.vx_cont.pow 2)
  have hc_vxt_Ici : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, lsol.vxt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_hr (g := fun x s ↦ lsol.vxt x s ^ 2) (lsol.vxt_cont.pow 2)
  have hc_Θx_Ici : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, lsol.Θx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_hr (g := fun x s ↦ lsol.Θx x s ^ 2) (lsol.Θx_cont.pow 2)
  have hc_Θxt_Ici : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, lsol.Θxt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_hr (g := fun x s ↦ lsol.Θxt x s ^ 2) (lsol.Θxt_cont.pow 2)
  have h2_nn : 0 ≤ ∫ s in (0 : ℝ)..T, Real.exp (c₁ * s) *
      ((∫ x in (-1 : ℝ)..1, lsol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, lsol.Θxt x s ^ 2)) :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
      (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
  have h1_nn : 0 ≤ ∫ s in (0 : ℝ)..T, Real.exp (c₁ * s) *
      ((∫ x in (-1 : ℝ)..1, lsol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, lsol.vxt x s ^ 2)) :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
      (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
  have hvx_int_T : ∫ s in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, lsol.vx x s ^ 2 ≤ B := by
    have hm := intervalIntegral.integral_mono_on hT (intIccTh hT (hc_vx_Ici.mono fun _ h ↦ h.1))
      (intIccTh hT ((hexp_cont_Ici.mul (hc_vx_Ici.add hc_vxt_Ici)).mono fun _ h ↦ h.1))
      fun s hs ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply]
        have hexp1 : 1 ≤ Real.exp (c₁ * s) := Real.one_le_exp (mul_nonneg hc₁_pos.le hs.1)
        have h1 : 0 ≤ ∫ x in (-1 : ℝ)..1, lsol.vx x s ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have h2 : 0 ≤ ∫ x in (-1 : ℝ)..1, lsol.vxt x s ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        exact (le_add_of_nonneg_right h2).trans (le_mul_of_one_le_left (by linarith) hexp1)
    simp only [Pi.mul_apply, Pi.add_apply] at hm; linarith
  have hvxt_int_T : ∫ s in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, lsol.vxt x s ^ 2 ≤ B := by
    have hm := intervalIntegral.integral_mono_on hT (intIccTh hT (hc_vxt_Ici.mono fun _ h ↦ h.1))
      (intIccTh hT ((hexp_cont_Ici.mul (hc_vx_Ici.add hc_vxt_Ici)).mono fun _ h ↦ h.1))
      fun s hs ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply]
        have hexp1 : 1 ≤ Real.exp (c₁ * s) := Real.one_le_exp (mul_nonneg hc₁_pos.le hs.1)
        have h1 : 0 ≤ ∫ x in (-1 : ℝ)..1, lsol.vx x s ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have h2 : 0 ≤ ∫ x in (-1 : ℝ)..1, lsol.vxt x s ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        exact (le_add_of_nonneg_left h1).trans (le_mul_of_one_le_left (by linarith) hexp1)
    simp only [Pi.mul_apply, Pi.add_apply] at hm; linarith
  have hΘx_int_T : ∫ s in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, lsol.Θx x s ^ 2 ≤ B := by
    have hm := intervalIntegral.integral_mono_on hT (intIccTh hT (hc_Θx_Ici.mono fun _ h ↦ h.1))
      (intIccTh hT ((hexp_cont_Ici.mul (hc_Θx_Ici.add hc_Θxt_Ici)).mono fun _ h ↦ h.1))
      fun s hs ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply]
        have hexp1 : 1 ≤ Real.exp (c₁ * s) := Real.one_le_exp (mul_nonneg hc₁_pos.le hs.1)
        have h1 : 0 ≤ ∫ x in (-1 : ℝ)..1, lsol.Θx x s ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have h2 : 0 ≤ ∫ x in (-1 : ℝ)..1, lsol.Θxt x s ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        exact (le_add_of_nonneg_right h2).trans (le_mul_of_one_le_left (by linarith) hexp1)
    simp only [Pi.mul_apply, Pi.add_apply] at hm; linarith
  have hΘxt_int_T : ∫ s in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, lsol.Θxt x s ^ 2 ≤ B := by
    have hm := intervalIntegral.integral_mono_on hT (intIccTh hT (hc_Θxt_Ici.mono fun _ h ↦ h.1))
      (intIccTh hT ((hexp_cont_Ici.mul (hc_Θx_Ici.add hc_Θxt_Ici)).mono fun _ h ↦ h.1))
      fun s hs ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply]
        have hexp1 : 1 ≤ Real.exp (c₁ * s) := Real.one_le_exp (mul_nonneg hc₁_pos.le hs.1)
        have h1 : 0 ≤ ∫ x in (-1 : ℝ)..1, lsol.Θx x s ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have h2 : 0 ≤ ∫ x in (-1 : ℝ)..1, lsol.Θxt x s ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        exact (le_add_of_nonneg_left h1).trans (le_mul_of_one_le_left (by linarith) hexp1)
    simp only [Pi.mul_apply, Pi.add_apply] at hm; linarith
  have hint_exp1 : ∫ s in (0 : ℝ)..T, Real.exp (-c₁ * s) ≤ 1 / c₁ := by
    have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-c₁ * s)) (Set.Icc 0 T) :=
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id (s := Set.Ici (0 : ℝ))))).mono fun _ h ↦ h.1
    have hprim : ∀ s ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun r : ℝ ↦ -(1 / c₁) * Real.exp (-c₁ * r)) (Real.exp (-c₁ * s)) s := by
      intro s _
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-c₁ * r)) (-c₁ * Real.exp (-c₁ * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-c₁)).exp
      convert hexp.const_mul (-(1 / c₁)) using 1
      have hc₁_ne : c₁ ≠ 0 := hc₁_pos.ne'
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (intIccTh hT hexp_cont)]
    simp only [mul_zero, Real.exp_zero]
    have hpos : 0 ≤ (1 / c₁) * Real.exp (-c₁ * T) := by positivity
    linarith
  have huy_s : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∫ y in (a s)..(b s), sol.uy y s ^ 2 ≤ c₃ * ∫ x in (-1 : ℝ)..1, lsol.vx x s ^ 2 := by
    intro s hs
    rw [tr.eulerian_uy_l2_eq_lagrangian hs.1, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
      (intIccTh (by norm_num) (((sliceTh lsol.vx_cont hs.1).pow 2).div (sliceTh tr.ηx_cont hs.1)
        fun _ hx ↦ (tr.ηx_pos hx hs.1).ne'))
      (intIccTh (by norm_num) (continuousOn_const.mul ((sliceTh lsol.vx_cont hs.1).pow 2)))
    intro x hx
    simp only [Pi.mul_apply, Pi.pow_apply]
    obtain ⟨_, _, _, hinv_x⟩ := lsol.jacobian_bounds_of_apriori hμ hκ (hap hs.1) hx ⟨hs.1, le_rfl⟩
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv_x (sq_nonneg _)
  have hθy_s : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∫ y in (a s)..(b s), sol.θy y s ^ 2 ≤ c₃ * ∫ x in (-1 : ℝ)..1, lsol.Θx x s ^ 2 := by
    intro s hs
    rw [tr.eulerian_θy_l2_eq_lagrangian hs.1, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
      (intIccTh (by norm_num) (((sliceTh lsol.Θx_cont hs.1).pow 2).div (sliceTh tr.ηx_cont hs.1)
        fun _ hx ↦ (tr.ηx_pos hx hs.1).ne'))
      (intIccTh (by norm_num) (continuousOn_const.mul ((sliceTh lsol.Θx_cont hs.1).pow 2)))
    intro x hx
    simp only [Pi.mul_apply, Pi.pow_apply]
    obtain ⟨_, _, _, hinv_x⟩ := lsol.jacobian_bounds_of_apriori hμ hκ (hap hs.1) hx ⟨hs.1, le_rfl⟩
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv_x (sq_nonneg _)
  have huyt_s : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∫ y in (a s)..(b s), sol.uyt y s ^ 2 ≤
        (4 * c₃) * (∫ x in (-1 : ℝ)..1, lsol.vxt x s ^ 2) +
        (4 * c₃ ^ 3 * K_vx) * (∫ x in (-1 : ℝ)..1, lsol.vx x s ^ 2) +
        (4 * c₃ ^ 3 * V_sup_sq * C_vxx + 4 * c₃ ^ 5 * V_sup_sq * K_vx * C_eta ^ 2) *
          Real.exp (-c₁ * s) := by
    intro s hs
    have heq_uyt := tr.integral_eulerian_eq_lagrangian hs.1 ((slice_domTh sol.uyt_cont hs.1).pow 2)
    dsimp only [Pi.pow_apply] at heq_uyt
    rw [heq_uyt]
    have hE_s := hE_le hs.1
    have hexp_s_pos := Real.exp_pos (c₁ * s)
    have hexp_s_inv : (Real.exp (c₁ * s))⁻¹ = Real.exp (-c₁ * s) := by
      rw [← Real.exp_neg]; ring_nf
    have hvx_sup_s : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        lsol.vx x s ^ 2 ≤ K_vx * Real.exp (-c₁ * s) := by
      intro x hx
      have h1 := lsol.vx_sq_le_vxSupBound hμ hκ (hap hs.1) hx ⟨hs.1, le_rfl⟩
      rw [LagrangianNSFSol.vxSupBound_def] at h1
      have hΘx_bd := lsol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ hs.1 le_rfl
      have hΘx_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, lsol.Θx y s ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      have hΘx_le : ∫ y in (-1 : ℝ)..1, lsol.Θx y s ^ 2 ≤ K_Θx * Real.exp (-c₁ * s) := by
        rw [← hexp_s_inv, ← div_eq_mul_inv, le_div_iff₀ hexp_s_pos]
        dsimp only [K_Θx, lsol, c₁, B] at hE_s hΘx_bd ⊢; nlinarith
      have h1M4 : 1 / M ^ 4 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ hM1
      have hΘx_m4 : (1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, lsol.Θx y s ^ 2 ≤
          ∫ y in (-1 : ℝ)..1, lsol.Θx y s ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right h1M4 hΘx_nn
      have hvt_le : ∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y s ^ 2 ≤ B * Real.exp (-c₁ * s) := by
        rw [← hexp_s_inv, ← div_eq_mul_inv, le_div_iff₀ hexp_s_pos]
        dsimp only [lsol, c₁, B] at hE_s ⊢
        rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_s
        simp only [toLagrangianNSFSol_v_apply, toLagrangianNSFSol_vt_apply,
          toLagrangianNSFSol_Θ_apply, toLagrangianNSFSol_Θt_apply, toLagrangianNSFSol_vx_apply,
          toLagrangianNSFSol_vxt_apply, toLagrangianNSFSol_Θx_apply,
          toLagrangianNSFSol_Θxt_apply] at hE_s ⊢
        have p1 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * s) *
            ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y s) s ^ 2 :=
          mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
            mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _))
        have p3 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * s) *
            ∫ y in (-1 : ℝ)..1, ρ y 0 * θ (tr.η y s) s ^ 2 :=
          mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
            mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _))
        have p4 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * s) *
            ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.Θt y s ^ 2 :=
          mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
            mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _))
        have p5 : 0 ≤ ∫ τ in (0 : ℝ)..s, Real.exp (lsol.nsfDecayRate μ κ * τ) *
            ((∫ y in (-1 : ℝ)..1, (sol.uy (tr.η y τ) τ * tr.ηx y τ) ^ 2) +
              (∫ y in (-1 : ℝ)..1, tr.vxt y τ ^ 2)) :=
          intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
            (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
              (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
        have p6 : 0 ≤ ∫ τ in (0 : ℝ)..s, Real.exp (lsol.nsfDecayRate μ κ * τ) *
            ((∫ y in (-1 : ℝ)..1, (sol.θy (tr.η y τ) τ * tr.ηx y τ) ^ 2) +
              (∫ y in (-1 : ℝ)..1, tr.Θxt y τ ^ 2)) :=
          intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
            (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
              (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
        linarith
      have hcoeff_ne : lsol.vxSupCoeff μ ≠ 0 := (lsol.vxSupCoeff_pos hμ).ne'
      have hK_div : K_vx / lsol.vxSupCoeff μ = B + K_Θx := by
        dsimp only [K_vx, K_Θx]; field_simp
      have hsum_bd :
          (∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y s ^ 2) +
            (1 / M ^ 4) * (∫ y in (-1 : ℝ)..1, lsol.Θx y s ^ 2) ≤
            (K_vx / lsol.vxSupCoeff μ) * Real.exp (-c₁ * s) := by
        rw [hK_div]
        linarith [hvt_le, hΘx_m4, hΘx_le,
          show (B + K_Θx) * Real.exp (-c₁ * s) =
            B * Real.exp (-c₁ * s) + K_Θx * Real.exp (-c₁ * s) by ring]
      have hmul := mul_le_mul_of_nonneg_left hsum_bd (lsol.vxSupCoeff_pos hμ).le
      have hrhs : lsol.vxSupCoeff μ * ((K_vx / lsol.vxSupCoeff μ) * Real.exp (-c₁ * s)) =
          K_vx * Real.exp (-c₁ * s) := by field_simp
      linarith
    have hvx_sup_1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, lsol.vx x s ^ 2 ≤ K_vx := fun x hx ↦
      (hvx_sup_s x hx).trans (by
        have hexp_le : Real.exp (-c₁ * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₁_pos.le) hs.1)
        have hm := mul_le_mul_of_nonneg_left hexp_le hK_vx_nn
        linarith [mul_one K_vx])
    have hpt_uyt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        sol.uyt (tr.η x s) s ^ 2 * tr.ηx x s ≤
          (4 * c₃) * tr.vxt x s ^ 2 +
          (4 * c₃ ^ 3 * V_sup_sq) * lsol.vxx x s ^ 2 +
          (4 * c₃ ^ 5 * V_sup_sq * K_vx * Real.exp (-c₁ * s)) * tr.ηxx x s ^ 2 +
          (4 * c₃ ^ 3 * K_vx) * lsol.vx x s ^ 2 := by
      intro x hx
      obtain ⟨_, _, _, hinv_x⟩ := lsol.jacobian_bounds_of_apriori hμ hκ (hap hs.1) hx ⟨hs.1, le_rfl⟩
      have hη_pos := tr.ηx_pos hx hs.1
      have hη_ne := hη_pos.ne'
      have hvxt := tr.vxt_eq_material hx hs.1
      have huyt_mul : sol.uyt (tr.η x s) s * tr.ηx x s =
          tr.vxt x s -
          u (tr.η x s) s * (lsol.vxx x s / tr.ηx x s) +
          u (tr.η x s) s * (lsol.vx x s / tr.ηx x s ^ 2) * tr.ηxx x s -
          lsol.vx x s ^ 2 / tr.ηx x s := by
        dsimp only [lsol]
        simp only [toLagrangianNSFSol_vxx_apply, toLagrangianNSFSol_vx_apply]
        have h1 : (sol.uyt (tr.η x s) s + sol.uyy (tr.η x s) s * u (tr.η x s) s) * tr.ηx x s +
            sol.uy (tr.η x s) s * (sol.uy (tr.η x s) s * tr.ηx x s) =
            sol.uyt (tr.η x s) s * tr.ηx x s +
            u (tr.η x s) s * ((sol.uyy (tr.η x s) s * tr.ηx x s ^ 2 +
              sol.uy (tr.η x s) s * tr.ηxx x s) / tr.ηx x s) -
            u (tr.η x s) s * ((sol.uy (tr.η x s) s * tr.ηx x s) / tr.ηx x s ^ 2) * tr.ηxx x s +
            (sol.uy (tr.η x s) s * tr.ηx x s) ^ 2 / tr.ηx x s := by
          field_simp; simp only [sq]; ring
        linarith
      have hquad4 : (sol.uyt (tr.η x s) s * tr.ηx x s) ^ 2 ≤
          4 * tr.vxt x s ^ 2 +
          4 * (u (tr.η x s) s * (lsol.vxx x s / tr.ηx x s)) ^ 2 +
          4 * (u (tr.η x s) s * (lsol.vx x s / tr.ηx x s ^ 2) * tr.ηxx x s) ^ 2 +
          4 * (lsol.vx x s ^ 2 / tr.ηx x s) ^ 2 := by
        rw [huyt_mul]
        set p1 := tr.vxt x s
        set p2 := u (tr.η x s) s * (lsol.vxx x s / tr.ηx x s)
        set p3 := u (tr.η x s) s * (lsol.vx x s / tr.ηx x s ^ 2) * tr.ηxx x s
        set p4 := lsol.vx x s ^ 2 / tr.ηx x s
        linarith [sq_nonneg (p1 + p2), sq_nonneg (p1 - p3), sq_nonneg (p1 + p4),
          sq_nonneg (p2 + p3), sq_nonneg (p2 - p4), sq_nonneg (p3 + p4),
          show (p1 - p2 + p3 - p4) ^ 2 + (p1 + p2) ^ 2 + (p1 - p3) ^ 2 + (p1 + p4) ^ 2 +
            (p2 + p3) ^ 2 + (p2 - p4) ^ 2 + (p3 + p4) ^ 2 =
            4 * p1 ^ 2 + 4 * p2 ^ 2 + 4 * p3 ^ 2 + 4 * p4 ^ 2 by ring]
      have hinv_sq : (tr.ηx x s ^ 2)⁻¹ ≤ c₃ ^ 2 := by
        rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hinv_x 2
      have hinv_fourth : ((tr.ηx x s ^ 2) ^ 2)⁻¹ ≤ c₃ ^ 4 := by
        rw [← inv_pow, show c₃ ^ 4 = (c₃ ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (sq_nonneg _)) hinv_sq 2
      have hb2 : (u (tr.η x s) s * (lsol.vxx x s / tr.ηx x s)) ^ 2 ≤
          c₃ ^ 2 * V_sup_sq * lsol.vxx x s ^ 2 := by
        rw [mul_pow, div_pow, div_eq_mul_inv]
        have h1 : u (tr.η x s) s ^ 2 * (lsol.vxx x s ^ 2 * (tr.ηx x s ^ 2)⁻¹) ≤
            V_sup_sq * (lsol.vxx x s ^ 2 * c₃ ^ 2) :=
          mul_le_mul (hv_sup_bd hs.1 x hx)
            (mul_le_mul_of_nonneg_left hinv_sq (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _))) hV_sup_nn
        linarith [show V_sup_sq * (lsol.vxx x s ^ 2 * c₃ ^ 2) =
          c₃ ^ 2 * V_sup_sq * lsol.vxx x s ^ 2 by ring]
      have hb3 : (u (tr.η x s) s * (lsol.vx x s / tr.ηx x s ^ 2) * tr.ηxx x s) ^ 2 ≤
          c₃ ^ 4 * V_sup_sq * K_vx * Real.exp (-c₁ * s) * tr.ηxx x s ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, div_eq_mul_inv]
        have h1 : lsol.vx x s ^ 2 * ((tr.ηx x s ^ 2) ^ 2)⁻¹ ≤
            (K_vx * Real.exp (-c₁ * s)) * c₃ ^ 4 :=
          (mul_le_mul_of_nonneg_right (hvx_sup_s x hx) (inv_nonneg.mpr (sq_nonneg _))).trans
            (mul_le_mul_of_nonneg_left hinv_fourth
              (mul_nonneg hK_vx_nn (Real.exp_pos (-c₁ * s)).le))
        have h2 : u (tr.η x s) s ^ 2 * (lsol.vx x s ^ 2 * ((tr.ηx x s ^ 2) ^ 2)⁻¹) ≤
            V_sup_sq * ((K_vx * Real.exp (-c₁ * s)) * c₃ ^ 4) :=
          (mul_le_mul_of_nonneg_right (hv_sup_bd hs.1 x hx)
              (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _)))).trans
            (mul_le_mul_of_nonneg_left h1 hV_sup_nn)
        have hm := mul_le_mul_of_nonneg_right h2 (sq_nonneg (tr.ηxx x s))
        linarith [show V_sup_sq * ((K_vx * Real.exp (-c₁ * s)) * c₃ ^ 4) * tr.ηxx x s ^ 2 =
          c₃ ^ 4 * V_sup_sq * K_vx * Real.exp (-c₁ * s) * tr.ηxx x s ^ 2 by ring]
      have hb4 : (lsol.vx x s ^ 2 / tr.ηx x s) ^ 2 ≤ c₃ ^ 2 * K_vx * lsol.vx x s ^ 2 := by
        rw [div_pow, div_eq_mul_inv]
        have h1 : (lsol.vx x s ^ 2) ^ 2 * (tr.ηx x s ^ 2)⁻¹ ≤
            (K_vx * lsol.vx x s ^ 2) * c₃ ^ 2 := by
          rw [sq]
          exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hvx_sup_1 x hx) (sq_nonneg (lsol.vx x s)))
              (inv_nonneg.mpr (sq_nonneg _))).trans
            (mul_le_mul_of_nonneg_left hinv_sq (mul_nonneg hK_vx_nn (sq_nonneg (lsol.vx x s))))
        linarith [show (lsol.vx x s ^ 2) ^ 2 = lsol.vx x s ^ 4 by ring,
          show K_vx * lsol.vx x s ^ 2 * c₃ ^ 2 = c₃ ^ 2 * K_vx * lsol.vx x s ^ 2 by ring]
      have heq_lhs : sol.uyt (tr.η x s) s ^ 2 * tr.ηx x s =
          (sol.uyt (tr.η x s) s * tr.ηx x s) ^ 2 * (tr.ηx x s)⁻¹ := by field_simp
      rw [heq_lhs]
      have hquad_nn : 0 ≤ 4 * tr.vxt x s ^ 2 +
          4 * (u (tr.η x s) s * (lsol.vxx x s / tr.ηx x s)) ^ 2 +
          4 * (u (tr.η x s) s * (lsol.vx x s / tr.ηx x s ^ 2) * tr.ηxx x s) ^ 2 +
          4 * (lsol.vx x s ^ 2 / tr.ηx x s) ^ 2 := by
        linarith [sq_nonneg (tr.vxt x s),
          sq_nonneg (u (tr.η x s) s * (lsol.vxx x s / tr.ηx x s)),
          sq_nonneg (u (tr.η x s) s * (lsol.vx x s / tr.ηx x s ^ 2) * tr.ηxx x s),
          sq_nonneg (lsol.vx x s ^ 2 / tr.ηx x s)]
      have hm := mul_le_mul hquad4 hinv_x (inv_nonneg.mpr hη_pos.le) hquad_nn
      change (sol.uyt (tr.η x s) s * tr.ηx x s) ^ 2 * (tr.ηx x s)⁻¹ ≤ _ * c₃ at hm
      have hquad_c₃ := mul_le_mul_of_nonneg_right
        (by linarith [hb2, hb3, hb4] :
          4 * tr.vxt x s ^ 2 +
            4 * (u (tr.η x s) s * (lsol.vxx x s / tr.ηx x s)) ^ 2 +
            4 * (u (tr.η x s) s * (lsol.vx x s / tr.ηx x s ^ 2) * tr.ηxx x s) ^ 2 +
            4 * (lsol.vx x s ^ 2 / tr.ηx x s) ^ 2 ≤
          4 * tr.vxt x s ^ 2 +
            4 * (c₃ ^ 2 * V_sup_sq * lsol.vxx x s ^ 2) +
            4 * (c₃ ^ 4 * V_sup_sq * K_vx * Real.exp (-c₁ * s) * tr.ηxx x s ^ 2) +
            4 * (c₃ ^ 2 * K_vx * lsol.vx x s ^ 2))
        hc₃_pos.le
      linarith [hm, hquad_c₃, show (4 * tr.vxt x s ^ 2 +
          4 * (c₃ ^ 2 * V_sup_sq * lsol.vxx x s ^ 2) +
          4 * (c₃ ^ 4 * V_sup_sq * K_vx * Real.exp (-c₁ * s) * tr.ηxx x s ^ 2) +
          4 * (c₃ ^ 2 * K_vx * lsol.vx x s ^ 2)) * c₃ =
          4 * c₃ * tr.vxt x s ^ 2 + 4 * c₃ ^ 3 * V_sup_sq * lsol.vxx x s ^ 2 +
          4 * c₃ ^ 5 * V_sup_sq * K_vx * Real.exp (-c₁ * s) * tr.ηxx x s ^ 2 +
          4 * c₃ ^ 3 * K_vx * lsol.vx x s ^ 2 by ring]
    have huyt_pull : ContinuousOn (fun x ↦ sol.uyt (tr.η x s) s) (Set.Icc (-1 : ℝ) 1) :=
      sol.uyt_cont.comp ((sliceTh tr.η_cont hs.1).prodMk continuousOn_const)
        (fun x hx ↦ ⟨hs.1, tr.η_mem_domain hx hs.1⟩)
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (intIccTh (by norm_num) ((huyt_pull.pow 2).mul (sliceTh tr.ηx_cont hs.1)))
      (intIccTh (by norm_num)
        ((((continuousOn_const.mul ((sliceTh lsol.vxt_cont hs.1).pow 2)).add
          (continuousOn_const.mul ((sliceTh lsol.vxx_cont hs.1).pow 2))).add
          (continuousOn_const.mul ((sliceTh tr.ηxx_cont hs.1).pow 2))).add
          (continuousOn_const.mul ((sliceTh lsol.vx_cont hs.1).pow 2))))
      hpt_uyt
    have ha1 := intervalIntegral.integral_add
      (intIccTh (by norm_num)
        ((((continuousOn_const (c := 4 * c₃)).mul ((sliceTh lsol.vxt_cont hs.1).pow 2)).add
          ((continuousOn_const (c := 4 * c₃ ^ 3 * V_sup_sq)).mul
            ((sliceTh lsol.vxx_cont hs.1).pow 2))).add
          ((continuousOn_const (c := 4 * c₃ ^ 5 * V_sup_sq * K_vx * Real.exp (-c₁ * s))).mul
            ((sliceTh tr.ηxx_cont hs.1).pow 2))))
      (intIccTh (by norm_num)
        ((continuousOn_const (c := 4 * c₃ ^ 3 * K_vx)).mul ((sliceTh lsol.vx_cont hs.1).pow 2)))
    have ha2 := intervalIntegral.integral_add
      (intIccTh (by norm_num)
        (((continuousOn_const (c := 4 * c₃)).mul ((sliceTh lsol.vxt_cont hs.1).pow 2)).add
          ((continuousOn_const (c := 4 * c₃ ^ 3 * V_sup_sq)).mul
            ((sliceTh lsol.vxx_cont hs.1).pow 2))))
      (intIccTh (by norm_num)
        ((continuousOn_const (c := 4 * c₃ ^ 5 * V_sup_sq * K_vx * Real.exp (-c₁ * s))).mul
          ((sliceTh tr.ηxx_cont hs.1).pow 2)))
    have ha3 := intervalIntegral.integral_add
      (intIccTh (by norm_num)
        ((continuousOn_const (c := 4 * c₃)).mul ((sliceTh lsol.vxt_cont hs.1).pow 2)))
      (intIccTh (by norm_num)
        ((continuousOn_const (c := 4 * c₃ ^ 3 * V_sup_sq)).mul
          ((sliceTh lsol.vxx_cont hs.1).pow 2)))
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hm ha1 ha2 ha3
    rw [ha1, ha2, ha3, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    have hb_vxx := mul_le_mul_of_nonneg_left (hC_vxx_bd hs.1)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hc₃_pos.le 3)) hV_sup_nn)
    have hb_eta := mul_le_mul_of_nonneg_left (hC_eta_bd hs.1)
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hc₃_pos.le 5))
            hV_sup_nn)
          hK_vx_nn)
        (Real.exp_pos (-c₁ * s)).le)
    linarith [show 4 * c₃ ^ 3 * V_sup_sq * (C_vxx * Real.exp (-lsol.nsfDecayRate μ κ * s)) +
        4 * c₃ ^ 5 * V_sup_sq * K_vx * Real.exp (-lsol.nsfDecayRate μ κ * s) * C_eta ^ 2 =
        (4 * c₃ ^ 3 * V_sup_sq * C_vxx +
          4 * c₃ ^ 5 * V_sup_sq * K_vx * C_eta ^ 2) *
          Real.exp (-lsol.nsfDecayRate μ κ * s) by ring]
  have hθyt_s := tr.thm_almost_pressureless_thetayt_s hμ hκ hap hC_eta_bd hC_Thetaxx_bd
    hΘx_sup_bd hV_sup_nn hv_sup_bd (T := T)
  let C_exp_diss : ℝ :=
    4 * c₃ ^ 3 * V_sup_sq * C_vxx + 4 * c₃ ^ 5 * V_sup_sq * K_vx * C_eta ^ 2 +
    4 * c₃ ^ 3 * V_sup_sq * C_Thetaxx + 4 * c₃ ^ 5 * V_sup_sq * C_Θx_sup ^ 2 * C_eta ^ 2
  have hC_exp_diss_nn : 0 ≤ C_exp_diss := by
    have t1 : 0 ≤ 4 * c₃ ^ 3 * V_sup_sq * C_vxx :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc₃_pos.le 3)) hV_sup_nn)
        hC_vxx_nn
    have t2 : 0 ≤ 4 * c₃ ^ 5 * V_sup_sq * K_vx * C_eta ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc₃_pos.le 5))
        hV_sup_nn) hK_vx_nn) (sq_nonneg C_eta)
    have t3 : 0 ≤ 4 * c₃ ^ 3 * V_sup_sq * C_Thetaxx :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc₃_pos.le 3)) hV_sup_nn)
        hC_Thetaxx_nn
    have t4 : 0 ≤ 4 * c₃ ^ 5 * V_sup_sq * C_Θx_sup ^ 2 * C_eta ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc₃_pos.le 5))
        hV_sup_nn) (sq_nonneg C_Θx_sup)) (sq_nonneg C_eta)
    linarith
  have hcomb_pt : ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∫ y in (a s)..(b s), sol.uy y s ^ 2) +
        (∫ y in (a s)..(b s), sol.uyt y s ^ 2) +
        (∫ y in (a s)..(b s), sol.θy y s ^ 2) +
        (∫ y in (a s)..(b s), sol.θyt y s ^ 2) ≤
      (c₃ + 4 * c₃ ^ 3 * K_vx + 4 * c₃ ^ 3 * C_Θx_sup ^ 2) *
        (∫ x in (-1 : ℝ)..1, lsol.vx x s ^ 2) +
      (4 * c₃) * (∫ x in (-1 : ℝ)..1, lsol.vxt x s ^ 2) +
      c₃ * (∫ x in (-1 : ℝ)..1, lsol.Θx x s ^ 2) +
      (4 * c₃) * (∫ x in (-1 : ℝ)..1, lsol.Θxt x s ^ 2) +
      C_exp_diss * Real.exp (-c₁ * s) := by
    intro s hs
    have h1 := huy_s s hs
    have h2 := huyt_s s hs
    have h3 := hθy_s s hs
    have h4 := hθyt_s s hs
    dsimp only [C_exp_diss]
    linarith
  have hcont_uy : ContinuousOn (fun s ↦ ∫ y in (a s)..(b s), sol.uy y s ^ 2) (Set.Icc 0 T) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ lsol.vx p.1 p.2 ^ 2 / tr.ηx p.1 p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
      (lsol.vx_cont.pow 2).div tr.ηx_cont fun p hp ↦ (tr.ηx_pos hp.1 hp.2).ne'
    exact ((contOn_space_integral_hr hc).mono (fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1)).congr
      fun s hs ↦ by rw [tr.eulerian_uy_l2_eq_lagrangian hs.1]
  have hcont_θy : ContinuousOn (fun s ↦ ∫ y in (a s)..(b s), sol.θy y s ^ 2) (Set.Icc 0 T) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ lsol.Θx p.1 p.2 ^ 2 / tr.ηx p.1 p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
      (lsol.Θx_cont.pow 2).div tr.ηx_cont fun p hp ↦ (tr.ηx_pos hp.1 hp.2).ne'
    exact ((contOn_space_integral_hr hc).mono (fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1)).congr
      fun s hs ↦ by rw [tr.eulerian_θy_l2_eq_lagrangian hs.1]
  have huyt_pull2 : ContinuousOn (fun p : ℝ × ℝ ↦ sol.uyt (tr.η p.1 p.2) p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.uyt_cont.comp (tr.η_cont.prodMk continuousOn_snd)
      fun p hp ↦ ⟨hp.2, tr.η_mem_domain hp.1 hp.2⟩
  have hθyt_pull2 : ContinuousOn (fun p : ℝ × ℝ ↦ sol.θyt (tr.η p.1 p.2) p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.θyt_cont.comp (tr.η_cont.prodMk continuousOn_snd)
      fun p hp ↦ ⟨hp.2, tr.η_mem_domain hp.1 hp.2⟩
  have hcont_uyt : ContinuousOn (fun s ↦ ∫ y in (a s)..(b s), sol.uyt y s ^ 2) (Set.Icc 0 T) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ sol.uyt (tr.η p.1 p.2) p.2 ^ 2 * tr.ηx p.1 p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
      (huyt_pull2.pow 2).mul tr.ηx_cont
    exact ((contOn_space_integral_hr hc).mono (fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1)).congr
      fun s hs ↦ by
        have heq := tr.integral_eulerian_eq_lagrangian hs.1 ((slice_domTh sol.uyt_cont hs.1).pow 2)
        dsimp only [Pi.pow_apply] at heq; exact heq
  have hcont_θyt : ContinuousOn (fun s ↦ ∫ y in (a s)..(b s), sol.θyt y s ^ 2) (Set.Icc 0 T) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ sol.θyt (tr.η p.1 p.2) p.2 ^ 2 * tr.ηx p.1 p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
      (hθyt_pull2.pow 2).mul tr.ηx_cont
    exact ((contOn_space_integral_hr hc).mono (fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1)).congr
      fun s hs ↦ by
        have heq := tr.integral_eulerian_eq_lagrangian hs.1 ((slice_domTh sol.θyt_cont hs.1).pow 2)
        dsimp only [Pi.pow_apply] at heq; exact heq
  have hc_vx : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, lsol.vx x s ^ 2) (Set.Icc 0 T) :=
    hc_vx_Ici.mono (fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1)
  have hc_vxt : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, lsol.vxt x s ^ 2) (Set.Icc 0 T) :=
    hc_vxt_Ici.mono (fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1)
  have hc_Θx : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, lsol.Θx x s ^ 2) (Set.Icc 0 T) :=
    hc_Θx_Ici.mono (fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1)
  have hc_Θxt : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, lsol.Θxt x s ^ 2) (Set.Icc 0 T) :=
    hc_Θxt_Ici.mono (fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1)
  have hc_exp : ContinuousOn (fun s ↦ C_exp_diss * Real.exp (-c₁ * s)) (Set.Icc 0 T) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))
  have hmono := intervalIntegral.integral_mono_on hT
    (intIccTh hT (((hcont_uy.add hcont_uyt).add hcont_θy).add hcont_θyt))
    (intIccTh hT
      (((((continuousOn_const.mul hc_vx).add (continuousOn_const.mul hc_vxt)).add
        (continuousOn_const.mul hc_Θx)).add (continuousOn_const.mul hc_Θxt)).add hc_exp))
    hcomb_pt
  have ha1 := intervalIntegral.integral_add
    (intIccTh hT
      ((((continuousOn_const (c := c₃ + 4 * c₃ ^ 3 * K_vx + 4 * c₃ ^ 3 * C_Θx_sup ^ 2).mul
        hc_vx).add (continuousOn_const (c := 4 * c₃).mul hc_vxt)).add
        (continuousOn_const (c := c₃).mul hc_Θx)).add
        (continuousOn_const (c := 4 * c₃).mul hc_Θxt)))
    (intIccTh hT hc_exp)
  have ha2 := intervalIntegral.integral_add
    (intIccTh hT
      (((continuousOn_const (c := c₃ + 4 * c₃ ^ 3 * K_vx + 4 * c₃ ^ 3 * C_Θx_sup ^ 2).mul
        hc_vx).add (continuousOn_const (c := 4 * c₃).mul hc_vxt)).add
        (continuousOn_const (c := c₃).mul hc_Θx)))
    (intIccTh hT (continuousOn_const (c := 4 * c₃).mul hc_Θxt))
  have ha3 := intervalIntegral.integral_add
    (intIccTh hT
      ((continuousOn_const (c := c₃ + 4 * c₃ ^ 3 * K_vx + 4 * c₃ ^ 3 * C_Θx_sup ^ 2).mul
        hc_vx).add (continuousOn_const (c := 4 * c₃).mul hc_vxt)))
    (intIccTh hT (continuousOn_const (c := c₃).mul hc_Θx))
  have ha4 := intervalIntegral.integral_add
    (intIccTh hT
      (continuousOn_const (c := c₃ + 4 * c₃ ^ 3 * K_vx + 4 * c₃ ^ 3 * C_Θx_sup ^ 2).mul hc_vx))
    (intIccTh hT (continuousOn_const (c := 4 * c₃).mul hc_vxt))
  dsimp only [Pi.add_apply, Pi.mul_apply] at hmono ha1 ha2 ha3 ha4
  rw [ha1, ha2, ha3, ha4, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hb_vx := mul_le_mul_of_nonneg_left hvx_int_T
    (add_nonneg
      (add_nonneg hc₃_pos.le
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hc₃_pos.le 3)) hK_vx_nn))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hc₃_pos.le 3))
        (sq_nonneg C_Θx_sup)))
  have hb_vxt := mul_le_mul_of_nonneg_left hvxt_int_T
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc₃_pos.le)
  have hb_Θx' : c₃ *
      (∫ s in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, lsol.Θx x s ^ 2) ≤ c₃ * B :=
    mul_le_mul_of_nonneg_left hΘx_int_T hc₃_pos.le
  have hb_Θxt := mul_le_mul_of_nonneg_left hΘxt_int_T
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc₃_pos.le)
  have hb_exp := mul_le_mul_of_nonneg_left hint_exp1 hC_exp_diss_nn
  calc
    ∫ t in (0 : ℝ)..T,
        ((∫ y in (a t)..(b t), sol.uy y t ^ 2) +
          (∫ y in (a t)..(b t), sol.uyt y t ^ 2) +
          (∫ y in (a t)..(b t), sol.θy y t ^ 2) +
          (∫ y in (a t)..(b t), sol.θyt y t ^ 2))
      ≤ ((c₃ + 4 * c₃ ^ 3 * K_vx + 4 * c₃ ^ 3 * C_Θx_sup ^ 2) *
          (∫ s in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, lsol.vx x s ^ 2) +
        (4 * c₃) * (∫ s in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, lsol.vxt x s ^ 2) +
        c₃ * (∫ s in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, lsol.Θx x s ^ 2) +
        (4 * c₃) * (∫ s in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, lsol.Θxt x s ^ 2)) +
        C_exp_diss * (∫ s in (0 : ℝ)..T, Real.exp (-c₁ * s)) := hmono
    _ ≤ ((c₃ + 4 * c₃ ^ 3 * K_vx + 4 * c₃ ^ 3 * C_Θx_sup ^ 2) * B +
          4 * c₃ * B + c₃ * B + 4 * c₃ * B) +
          C_exp_diss * (1 / c₁) :=
        add_le_add
          (add_le_add (add_le_add (add_le_add hb_vx hb_vxt) hb_Θx') hb_Θxt) hb_exp
    _ = (2 * c₃ + 8 * c₃ + 4 * c₃ ^ 3 * K_vx + 4 * c₃ ^ 3 * C_Θx_sup ^ 2) * B +
          (4 * c₃ ^ 3 * V_sup_sq * C_vxx + 4 * c₃ ^ 5 * V_sup_sq * K_vx * C_eta ^ 2 +
            4 * c₃ ^ 3 * V_sup_sq * C_Thetaxx + 4 * c₃ ^ 5 * V_sup_sq * C_Θx_sup ^ 2 * C_eta ^ 2) *
            (1 / c₁) := by
        dsimp only [C_exp_diss]; ring

include tr in
theorem thm_almost_pressureless_instantaneous (hμ : 0 < μ) (hκ : 0 < κ) (hM1 : 1 ≤ M)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t →
      (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤
        (tr.toLagrangianNSFSol hμ).nsfEnergyBound μ κ)
    {C_Θx_sup : ℝ}
    (hC_Θx_sup_nn : 0 ≤ C_Θx_sup)
    (hΘx_sup_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(tr.toLagrangianNSFSol hμ).Θx x t| ≤
        C_Θx_sup * Real.exp (-((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ / 2) * t))
    {t : ℝ} (ht : 0 ≤ t) :
    let lsol := tr.toLagrangianNSFSol hμ
    let B := lsol.nsfEnergyBound μ κ
    let c₃ := lsol.nsfJacobianBound μ
    let c₁ := lsol.nsfDecayRate μ κ
    let K_Θx := lsol.initialTempGradEnergy + (c₁ + 1) * B
    let K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
    (∫ y in (a t)..(b t), ρ y t * u y t ^ 2) +
      (∫ y in (a t)..(b t), ρ y t * sol.ut y t ^ 2) +
      (∫ y in (a t)..(b t), ρ y t * θ y t) +
      (∫ y in (a t)..(b t), ρ y t * θ y t ^ 2) +
      (∫ y in (a t)..(b t), ρ y t * sol.θt y t ^ 2) ≤
    (4 + 2 * c₃ ^ 2 * K_vx + 2 * c₃ ^ 2 * C_Θx_sup ^ 2) * B +
      lsol.basicInitialEnergy := by
  intro lsol B c₃ c₁ K_Θx K_vx
  have hB_nn : 0 ≤ B := lsol.nsfEnergyBound_nonneg hμ hκ
  have hc₃_pos : 0 < c₃ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < c₁ := lsol.nsfDecayRate_pos hμ hκ
  have hK_Θx_nn : 0 ≤ K_Θx := by have := lsol.initialTempGradEnergy_nonneg; positivity
  have hK_vx_nn : 0 ≤ K_vx := by have := lsol.vxSupCoeff_pos hμ; positivity
  have hE_t := hE_le ht
  have hexp1 : 1 ≤ Real.exp (c₁ * t) := Real.one_le_exp (mul_nonneg hc₁_pos.le ht)
  have h1_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
      mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _)
  have h2_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
      mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _)
  have h3_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ x 0 * θ (tr.η x t) t ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
      mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _)
  have h4_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.Θt x t ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
      mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _)
  have hsum_lag :
      (∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2) +
        (∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2) +
        (∫ x in (-1 : ℝ)..1, ρ x 0 * θ (tr.η x t) t ^ 2) +
        (∫ x in (-1 : ℝ)..1, ρ x 0 * tr.Θt x t ^ 2) ≤ B := by
    have h_le_exp := le_mul_of_one_le_left
      (by linarith : 0 ≤
        (∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2) +
          (∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2) +
          (∫ x in (-1 : ℝ)..1, ρ x 0 * θ (tr.η x t) t ^ 2) +
          (∫ x in (-1 : ℝ)..1, ρ x 0 * tr.Θt x t ^ 2)) hexp1
    dsimp only [lsol, c₁, B] at hE_t h_le_exp ⊢
    rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_t
    simp only [toLagrangianNSFSol_v_apply, toLagrangianNSFSol_vt_apply,
      toLagrangianNSFSol_Θ_apply, toLagrangianNSFSol_Θt_apply, toLagrangianNSFSol_vx_apply,
      toLagrangianNSFSol_vxt_apply, toLagrangianNSFSol_Θx_apply,
      toLagrangianNSFSol_Θxt_apply] at hE_t ⊢
    have p5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (sol.uy (tr.η y s) s * tr.ηx y s) ^ 2) +
          (∫ y in (-1 : ℝ)..1, tr.vxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    have p6 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (sol.θy (tr.η y s) s * tr.ηx y s) ^ 2) +
          (∫ y in (-1 : ℝ)..1, tr.Θxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    have h_dist : Real.exp ((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) *
        ((∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2) +
          (∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2) +
          (∫ x in (-1 : ℝ)..1, ρ x 0 * θ (tr.η x t) t ^ 2) +
          (∫ x in (-1 : ℝ)..1, ρ x 0 * tr.Θt x t ^ 2)) =
        (Real.exp ((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) *
          ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2) +
        (Real.exp ((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) *
          ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2) +
        (Real.exp ((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) *
          ∫ x in (-1 : ℝ)..1, ρ x 0 * θ (tr.η x t) t ^ 2) +
        (Real.exp ((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) *
          ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.Θt x t ^ 2) := by ring
    linarith
  have hvx_sup_t : ∀ x ∈ Set.Icc (-1 : ℝ) 1, lsol.vx x t ^ 2 ≤ K_vx := by
    intro x hx
    have h1 := lsol.vx_sq_le_vxSupBound hμ hκ (hap ht) hx ⟨ht, le_rfl⟩
    rw [LagrangianNSFSol.vxSupBound_def] at h1
    have hΘx_bd := lsol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ ht le_rfl
    have hΘx_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hΘx_le : ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 ≤ K_Θx := by
      dsimp only [K_Θx, lsol, c₁, B] at hE_t hΘx_bd ⊢; nlinarith
    have h1M4 : 1 / M ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hM1
    have hΘx_m4 : (1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 ≤
        ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right h1M4 hΘx_nn
    have hvt_le2 : ∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y t ^ 2 ≤ B := by
      dsimp only [lsol, toLagrangianNSFSol_vt_apply]; linarith
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hvt_le2 (hΘx_m4.trans hΘx_le))
      (lsol.vxSupCoeff_pos hμ).le
    dsimp only [K_vx]
    linarith
  have hΘx_sup_t : ∀ x ∈ Set.Icc (-1 : ℝ) 1, lsol.Θx x t ^ 2 ≤ C_Θx_sup ^ 2 := by
    intro x hx
    have h1 := hΘx_sup_bd ht x hx
    have hexp_h : Real.exp (-(c₁ / 2) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have habs : |lsol.Θx x t| ≤ C_Θx_sup := by
      have hm := mul_le_mul_of_nonneg_left hexp_h hC_Θx_sup_nn
      linarith [mul_one C_Θx_sup]
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have h_u2 : ∫ y in (a t)..(b t), ρ y t * u y t ^ 2 =
      ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 := by
    have heq := tr.integral_eulerian_rho_eq_lagrangian ht ((slice_domTh sol.u_cont ht).pow 2)
    dsimp only [Pi.pow_apply] at heq; exact heq
  have h_θ2 : ∫ y in (a t)..(b t), ρ y t * θ y t ^ 2 =
      ∫ x in (-1 : ℝ)..1, ρ x 0 * θ (tr.η x t) t ^ 2 := by
    have heq := tr.integral_eulerian_rho_eq_lagrangian ht ((slice_domTh sol.θ_cont ht).pow 2)
    dsimp only [Pi.pow_apply] at heq; exact heq
  have h_θ1 : ∫ y in (a t)..(b t), ρ y t * θ y t ≤ lsol.basicInitialEnergy := by
    rw [tr.integral_eulerian_rho_eq_lagrangian ht (slice_domTh sol.θ_cont ht)]
    have hbas := lsol.basic_energy_le_initial hκ ht
    have hv_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ x 0 * lsol.v x t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _)
    dsimp only [lsol, toLagrangianNSFSol_Θ_apply] at hbas
    linarith
  have h_ut2 : ∫ y in (a t)..(b t), ρ y t * sol.ut y t ^ 2 ≤
      (2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2) + 2 * c₃ ^ 2 * K_vx * B := by
    have h1 := tr.eulerian_ut_l2_le_lagrangian ht
    have h2 : ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2 ≤
        (c₃ ^ 2 * K_vx) * ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      have huy_pull : ContinuousOn (fun x ↦ sol.uy (tr.η x t) t) (Set.Icc (-1 : ℝ) 1) :=
        sol.uy_cont.comp ((sliceTh tr.η_cont ht).prodMk continuousOn_const)
          (fun x hx ↦ ⟨ht, tr.η_mem_domain hx ht⟩)
      apply intervalIntegral.integral_mono_on (by norm_num)
        (intIccTh (by norm_num) ((lsol.ρ₀_cont.mul ((sliceTh lsol.v_cont ht).pow 2)).mul
          (huy_pull.pow 2)))
        (intIccTh (by norm_num) (continuousOn_const.mul
          (lsol.ρ₀_cont.mul ((sliceTh lsol.v_cont ht).pow 2))))
      intro x hx
      simp only [Pi.mul_apply, Pi.pow_apply]
      obtain ⟨_, _, _, hinv_x⟩ := lsol.jacobian_bounds_of_apriori hμ hκ (hap ht) hx ⟨ht, le_rfl⟩
      have hη_pos := tr.ηx_pos hx ht
      have huy_eq : sol.uy (tr.η x t) t = lsol.vx x t / tr.ηx x t := by
        dsimp only [lsol]
        simp only [toLagrangianNSFSol_vx_apply]
        have := hη_pos.ne'; field_simp
      have huy_sq : sol.uy (tr.η x t) t ^ 2 ≤ c₃ ^ 2 * K_vx := by
        rw [huy_eq, div_pow, div_eq_mul_inv]
        have hinv_sq : (tr.ηx x t ^ 2)⁻¹ ≤ c₃ ^ 2 := by
          rw [← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hinv_x 2
        exact mul_le_mul (hvx_sup_t x hx) hinv_sq (inv_nonneg.mpr (sq_nonneg _)) hK_vx_nn |>.trans
          (by linarith [show K_vx * c₃ ^ 2 = c₃ ^ 2 * K_vx by ring])
      have hm := mul_le_mul_of_nonneg_left huy_sq
        (mul_nonneg (lsol.ρ₀_pos hx).le (sq_nonneg (u (tr.η x t) t)))
      dsimp only [lsol, toLagrangianNSFSol_v_apply]
      linarith [show ρ x 0 * u (tr.η x t) t ^ 2 * (c₃ ^ 2 * K_vx) =
        c₃ ^ 2 * K_vx * (ρ x 0 * u (tr.η x t) t ^ 2) by ring]
    have h_u2_le : ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 ≤ B := by linarith
    have hm := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h_u2_le
      (by positivity : 0 ≤ c₃ ^ 2 * K_vx))) (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * (c₃ ^ 2 * K_vx * B) = 2 * c₃ ^ 2 * K_vx * B by ring]
  have h_θt2 : ∫ y in (a t)..(b t), ρ y t * sol.θt y t ^ 2 ≤
      (2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.Θt x t ^ 2) + 2 * c₃ ^ 2 * C_Θx_sup ^ 2 * B := by
    have h1 := tr.eulerian_θt_l2_le_lagrangian ht
    have h2 : ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 * sol.θy (tr.η x t) t ^ 2 ≤
        (c₃ ^ 2 * C_Θx_sup ^ 2) * ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      have hθy_pull : ContinuousOn (fun x ↦ sol.θy (tr.η x t) t) (Set.Icc (-1 : ℝ) 1) :=
        sol.θy_cont.comp ((sliceTh tr.η_cont ht).prodMk continuousOn_const)
          (fun x hx ↦ ⟨ht, tr.η_mem_domain hx ht⟩)
      apply intervalIntegral.integral_mono_on (by norm_num)
        (intIccTh (by norm_num) ((lsol.ρ₀_cont.mul ((sliceTh lsol.v_cont ht).pow 2)).mul
          (hθy_pull.pow 2)))
        (intIccTh (by norm_num) (continuousOn_const.mul
          (lsol.ρ₀_cont.mul ((sliceTh lsol.v_cont ht).pow 2))))
      intro x hx
      simp only [Pi.mul_apply, Pi.pow_apply]
      obtain ⟨_, _, _, hinv_x⟩ := lsol.jacobian_bounds_of_apriori hμ hκ (hap ht) hx ⟨ht, le_rfl⟩
      have hη_pos := tr.ηx_pos hx ht
      have hθy_eq : sol.θy (tr.η x t) t = lsol.Θx x t / tr.ηx x t := by
        dsimp only [lsol]
        simp only [toLagrangianNSFSol_Θx_apply]
        have := hη_pos.ne'; field_simp
      have hθy_sq : sol.θy (tr.η x t) t ^ 2 ≤ c₃ ^ 2 * C_Θx_sup ^ 2 := by
        rw [hθy_eq, div_pow, div_eq_mul_inv]
        have hinv_sq : (tr.ηx x t ^ 2)⁻¹ ≤ c₃ ^ 2 := by
          rw [← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hinv_x 2
        exact (mul_le_mul (hΘx_sup_t x hx) hinv_sq (inv_nonneg.mpr (sq_nonneg _))
          (sq_nonneg _)).trans
          (by linarith [show C_Θx_sup ^ 2 * c₃ ^ 2 = c₃ ^ 2 * C_Θx_sup ^ 2 by ring])
      have hm := mul_le_mul_of_nonneg_left hθy_sq
        (mul_nonneg (lsol.ρ₀_pos hx).le (sq_nonneg (u (tr.η x t) t)))
      dsimp only [lsol, toLagrangianNSFSol_v_apply]
      linarith [show ρ x 0 * u (tr.η x t) t ^ 2 * (c₃ ^ 2 * C_Θx_sup ^ 2) =
        c₃ ^ 2 * C_Θx_sup ^ 2 * (ρ x 0 * u (tr.η x t) t ^ 2) by ring]
    have h_u2_le : ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 ≤ B := by linarith
    have hm := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h_u2_le
      (by positivity : 0 ≤ c₃ ^ 2 * C_Θx_sup ^ 2))) (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * (c₃ ^ 2 * C_Θx_sup ^ 2 * B) = 2 * c₃ ^ 2 * C_Θx_sup ^ 2 * B by ring]
  linarith [show (4 + 2 * c₃ ^ 2 * K_vx + 2 * c₃ ^ 2 * C_Θx_sup ^ 2) * B +
      lsol.basicInitialEnergy =
      2 * B + 2 * B + 2 * c₃ ^ 2 * K_vx * B + 2 * c₃ ^ 2 * C_Θx_sup ^ 2 * B +
      lsol.basicInitialEnergy by ring]

include tr in
theorem u_sq_le_velSupSq (hμ : 0 < μ) (hκ : 0 < κ) (hM1 : 1 ≤ M)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t →
      (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤
        (tr.toLagrangianNSFSol hμ).nsfEnergyBound μ κ)
    {ρ_min : ℝ} (hρ_min_pos : 0 < ρ_min)
    (hρ_min_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ρ_min ≤ ρ x 0)
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let lsol := tr.toLagrangianNSFSol hμ
    let B := lsol.nsfEnergyBound μ κ
    let K_Θx := lsol.initialTempGradEnergy + (lsol.nsfDecayRate μ κ + 1) * B
    let K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
    u (tr.η x t) t ^ 2 ≤ B / ρ_min + 8 * K_vx := by
  intro lsol B K_Θx K_vx
  let c₁ := lsol.nsfDecayRate μ κ
  have hc₁_pos : 0 < c₁ := lsol.nsfDecayRate_pos hμ hκ
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  have hE_t := hE_le ht
  have hexp1 : 1 ≤ Real.exp (c₁ * t) := Real.one_le_exp (mul_nonneg hc₁_pos.le ht)
  have hv_l2 : ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y t) t ^ 2 ≤ B := by
    have hv_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y t) t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
    dsimp only [lsol, B] at hE_t ⊢
    rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_t
    simp only [toLagrangianNSFSol_v_apply] at hE_t
    have p2 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * (tr.toLagrangianNSFSol hμ).vt y t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p3 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * (tr.toLagrangianNSFSol hμ).Θ y t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p4 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * (tr.toLagrangianNSFSol hμ).Θt y t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).vx y s ^ 2) +
          (∫ y in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).vxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    have p6 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).Θx y s ^ 2) +
          (∫ y in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).Θxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    have hexp_mul : Real.exp (c₁ * t) * (∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y t) t ^ 2) ≤
        (tr.toLagrangianNSFSol hμ).nsfEnergyBound μ κ := by
      change Real.exp ((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) * _ ≤ _
      linarith [hE_t, p2, p3, p4, p5, p6]
    exact (le_mul_of_one_le_left hv_nn hexp1).trans hexp_mul
  obtain ⟨y₀, hy₀, hy₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), by norm_num⟩
    ((sliceTh lsol.v_cont ht).pow 2)
  have hy₀_bd : 2 * u (tr.η y₀ t) t ^ 2 ≤ B / ρ_min := by
    have hmin_pt : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        ρ_min * u (tr.η y₀ t) t ^ 2 ≤ ρ y 0 * u (tr.η y t) t ^ 2 := fun y hy ↦ by
      have hmin_y : lsol.v y₀ t ^ 2 ≤ lsol.v y t ^ 2 := hy₀_min hy
      exact mul_le_mul (hρ_min_bd y hy) hmin_y (sq_nonneg _) (sol.ρ_pos le_rfl (hsub0 hy)).le
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (intervalIntegrable_const (μ := volume) (c := ρ_min * u (tr.η y₀ t) t ^ 2))
      (intIccTh (by norm_num) ((slice_domTh sol.ρ_cont le_rfl |>.mono hsub0).mul
        ((sliceTh lsol.v_cont ht).pow 2)))
      fun y hy ↦ by dsimp only [Pi.mul_apply, Pi.pow_apply]; exact hmin_pt y hy
    simp only [Pi.mul_apply, Pi.pow_apply, intervalIntegral.integral_const, smul_eq_mul,
      lsol, toLagrangianNSFSol_v_apply] at hm
    rw [le_div_iff₀ hρ_min_pos]
    linarith [show (1 - (-1 : ℝ)) * (ρ_min * u (tr.η y₀ t) t ^ 2) =
      2 * u (tr.η y₀ t) t ^ 2 * ρ_min by ring]
  have hvx_sup_t : ∀ z ∈ Set.Icc (-1 : ℝ) 1, lsol.vx z t ^ 2 ≤ K_vx := fun z hz ↦ by
    have h1 := lsol.vx_sq_le_vxSupBound hμ hκ (hap ht) hz ⟨ht, le_rfl⟩
    rw [LagrangianNSFSol.vxSupBound_def] at h1
    have hΘx_bd := lsol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ ht le_rfl
    have hΘx_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hΘx_le : ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 ≤ K_Θx := by
      dsimp only [K_Θx, lsol, B] at hE_t hΘx_bd ⊢; nlinarith
    have h1M4 : 1 / M ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hM1
    have hΘx_m4 : (1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 ≤
        ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right h1M4 hΘx_nn
    have hvt_le : ∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y t ^ 2 ≤ B := by
      have hvt_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y t ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
      dsimp only [lsol, B] at hE_t ⊢
      rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_t
      have p1 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, ρ y 0 * (tr.toLagrangianNSFSol hμ).v y t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
      have p3 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, ρ y 0 * (tr.toLagrangianNSFSol hμ).Θ y t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
      have p4 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, ρ y 0 * (tr.toLagrangianNSFSol hμ).Θt y t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
      have p5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
          ((∫ y in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).vx y s ^ 2) +
            (∫ y in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).vxt y s ^ 2)) :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
          (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
            (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
      have p6 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
          ((∫ y in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).Θx y s ^ 2) +
            (∫ y in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).Θxt y s ^ 2)) :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
          (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
            (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
      have hexp_mul : Real.exp (c₁ * t) *
          (∫ y in (-1 : ℝ)..1, ρ y 0 * (tr.toLagrangianNSFSol hμ).vt y t ^ 2) ≤
          (tr.toLagrangianNSFSol hμ).nsfEnergyBound μ κ := by
        change Real.exp ((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) * _ ≤ _
        linarith [hE_t, p1, p3, p4, p5, p6]
      exact (le_mul_of_one_le_left hvt_nn hexp1).trans hexp_mul
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hvt_le (hΘx_m4.trans hΘx_le))
      (lsol.vxSupCoeff_pos hμ).le
    dsimp only [K_vx]
    linarith
  have hdiff_sq : (u (tr.η x t) t - u (tr.η y₀ t) t) ^ 2 ≤ 4 * K_vx := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz ↦ by
        rcases le_total y₀ x with hyx | hxy
        · rw [Set.uIcc_of_le hyx] at hz
          exact lsol.hasDerivAt_v_x ht ⟨hy₀.1.trans hz.1, hz.2.trans hx.2⟩
        · rw [Set.uIcc_of_ge hxy] at hz
          exact lsol.hasDerivAt_v_x ht ⟨hx.1.trans hz.1, hz.2.trans hy₀.2⟩)
      (by
        rcases le_total y₀ x with hyx | hxy
        · exact intIccTh hyx
            ((sliceTh lsol.vx_cont ht).mono fun _ h ↦ ⟨hy₀.1.trans h.1, h.2.trans hx.2⟩)
        · exact (intIccTh hxy
            ((sliceTh lsol.vx_cont ht).mono fun _ h ↦ ⟨hx.1.trans h.1, h.2.trans hy₀.2⟩)).symm)
    have habs_le : |∫ z in y₀..x, lsol.vx z t| ≤ ∫ z in (-1 : ℝ)..1, |lsol.vx z t| := by
      rcases le_total y₀ x with hyx | hxy
      · exact (intervalIntegral.abs_integral_le_integral_abs hyx).trans
          (intervalIntegral.integral_mono_interval hy₀.1 hyx hx.2
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (intIccTh (by norm_num) (sliceTh lsol.vx_cont ht).abs))
      · rw [intervalIntegral.integral_symm, abs_neg]
        exact (intervalIntegral.abs_integral_le_integral_abs hxy).trans
          (intervalIntegral.integral_mono_interval hx.1 hxy hy₀.2
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (intIccTh (by norm_num) (sliceTh lsol.vx_cont ht).abs))
    have habs_cs := sq_integral_mul_le_integral_sq_mul (by norm_num : (-1 : ℝ) ≤ 1)
      (continuousOn_const (c := (1 : ℝ))) (sliceTh lsol.vx_cont ht).abs
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, sq_abs] at habs_cs
    norm_num at habs_cs
    have hvx_int : ∫ z in (-1 : ℝ)..1, lsol.vx z t ^ 2 ≤ 2 * K_vx := by
      have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        (intIccTh (by norm_num) ((sliceTh lsol.vx_cont ht).pow 2))
        (intervalIntegrable_const (μ := volume) (c := K_vx)) hvx_sup_t
      simp only [Pi.pow_apply, intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have hsq1 : (∫ z in y₀..x, lsol.vx z t) ^ 2 ≤ (∫ z in (-1 : ℝ)..1, |lsol.vx z t|) ^ 2 := by
      rw [← sq_abs (∫ z in y₀..x, lsol.vx z t)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    dsimp only [lsol, toLagrangianNSFSol_v_apply] at hftc
    rw [hftc] at hsq1
    linarith [hsq1, habs_cs, mul_le_mul_of_nonneg_left hvx_int (by norm_num : (0 : ℝ) ≤ 2),
      show 2 * (2 * K_vx) = 4 * K_vx by ring]
  have htri : u (tr.η x t) t ^ 2 ≤
      2 * u (tr.η y₀ t) t ^ 2 + 2 * (u (tr.η x t) t - u (tr.η y₀ t) t) ^ 2 := by
    linarith [sq_nonneg (u (tr.η x t) t - 2 * u (tr.η y₀ t) t)]
  linarith

end NSFLagrangianTrajectoryMap

end
end

end Papers.arxiv_2504_05130
