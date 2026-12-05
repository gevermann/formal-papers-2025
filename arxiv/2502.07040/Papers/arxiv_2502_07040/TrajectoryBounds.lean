module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nobile, Sébastien Riffaud, "High-order
   BUG dynamical low-rank integrators based on explicit Runge--Kutta methods",
   arXiv:2502.07040 (v7), https://arxiv.org/abs/2502.07040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07040.RKBUG
public import PaperLib.Analysis.ODE.NonautonomousFlow

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Local Lipschitz Regularity and Trajectory Neighborhood Bounds for RK–BUG
Section 3.1 (`\label{sec:3}`, lines 527–742) of *High-order BUG dynamical low-rank integrators
based on explicit Runge--Kutta methods* (`arXiv:2502.07040v7`): Assumption 1, Lemma 3, Props 1–2,
Lemmas 1–2, and neighborhood `V_r`. -/

public section
open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
namespace Papers.arxiv_2502_07040
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### 1. Assumption 1 -/
/-- **Assumption 1**: `F(t, Z)` is continuous in `t ∈ [0, T]` and
uniformly `L`-Lipschitz in `Z` on `[0, T]` with `0 ≤ T` and `0 < L`. -/
def HasLipschitzRHS (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T L : ℝ) : Prop :=
  0 ≤ T ∧ 0 < L ∧ (∀ t ∈ Icc 0 T, ∀ X Z : Matrix ι κ ℝ, ‖F t X - F t Z‖ ≤ L * ‖X - Z‖) ∧
    (∀ X : Matrix ι κ ℝ, ContinuousOn (fun t ↦ F t X) (Icc 0 T))
section
variable {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T L : ℝ}
theorem HasLipschitzRHS.mk (hT : 0 ≤ T) (hL : 0 < L)
    (hlip : ∀ t ∈ Icc 0 T, ∀ X Z : Matrix ι κ ℝ, ‖F t X - F t Z‖ ≤ L * ‖X - Z‖)
    (hcont : ∀ X : Matrix ι κ ℝ, ContinuousOn (fun t ↦ F t X) (Icc 0 T)) :
    HasLipschitzRHS F T L := ⟨hT, hL, hlip, hcont⟩
theorem HasLipschitzRHS.nonneg_T (hF : HasLipschitzRHS F T L) : 0 ≤ T := hF.1
theorem HasLipschitzRHS.pos_L (hF : HasLipschitzRHS F T L) : 0 < L := hF.2.1
theorem HasLipschitzRHS.lipschitz (hF : HasLipschitzRHS F T L) {t : ℝ} (ht : t ∈ Icc 0 T)
    (X Z : Matrix ι κ ℝ) : ‖F t X - F t Z‖ ≤ L * ‖X - Z‖ := hF.2.2.1 t ht X Z
theorem HasLipschitzRHS.continuousOn (hF : HasLipschitzRHS F T L) (X : Matrix ι κ ℝ) :
    ContinuousOn (fun t ↦ F t X) (Icc 0 T) := hF.2.2.2 X
/-- Under Assumption 1, `(t, X) ↦ F t X` is jointly continuous on `[0, T] × Set.univ`. -/
theorem HasLipschitzRHS.continuousOn_uncurry (hF : HasLipschitzRHS F T L) :
    ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) := by
  rintro ⟨t₀, X₀⟩ ⟨ht₀, _⟩; refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hct⟩ := Metric.continuousWithinAt_iff.mp (hF.continuousOn X₀ t₀ ht₀)
    (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2 / L), lt_min hδ (div_pos (half_pos hε) hF.pos_L), fun ⟨t, X⟩ ht h ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at h
  have h1 := dist_eq_norm (F t X₀) (F t₀ X₀) ▸ hct ht.1 (h.1.trans_le (min_le_left _ _))
  have h2 := (hF.lipschitz ht.1 X X₀).trans_lt ((mul_lt_mul_of_pos_left (h.2.trans_le
    (min_le_right _ _)) hF.pos_L).trans_eq (mul_div_cancel₀ _ hF.pos_L.ne'))
  simpa only [dist_eq_norm, Function.uncurry_apply_pair] using
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add h2 h1)).trans_eq (add_halves ε)
end

/-! ### 2. Local RHS Bounds on `[0, T] × closedBall Y₀ R` -/
/-- Supremum norm `sup_{t ∈ [0, T]} ‖F(t, Y₀)‖_F` at reference matrix `Y₀`. -/
@[expose] noncomputable def rhsNormAtInit (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T : ℝ)
    (Y₀ : Matrix ι κ ℝ) : ℝ := sSup ((fun t ↦ ‖F t Y₀‖) '' Icc 0 T)
theorem rhsNormAtInit_nonneg (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T : ℝ) (Y₀ : Matrix ι κ ℝ) :
    0 ≤ rhsNormAtInit F T Y₀ := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
/-- Local bound `sup_{t ∈ [0, T]} ‖F(t, Y₀)‖_F + L * R` on `[0, T] × closedBall Y₀ R`. -/
@[expose] noncomputable def localBallRHSBound (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T L : ℝ)
    (Y₀ : Matrix ι κ ℝ) (R : ℝ) : ℝ := rhsNormAtInit F T Y₀ + L * R
theorem localBallRHSBound_nonneg (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) {T L : ℝ} (hL : 0 ≤ L)
    (Y₀ : Matrix ι κ ℝ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ localBallRHSBound F T L Y₀ R :=
  add_nonneg (rhsNormAtInit_nonneg F T Y₀) (mul_nonneg hL hR)
section
variable {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T L : ℝ}
theorem norm_eval_le_rhsNormAtInit (hF : HasLipschitzRHS F T L) (Y₀ : Matrix ι κ ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ‖F t Y₀‖ ≤ rhsNormAtInit F T Y₀ :=
  le_csSup (isCompact_Icc.image_of_continuousOn (hF.continuousOn Y₀).norm).bddAbove ⟨t, ht, rfl⟩
theorem rhsNormAtInit_le_of_norm_le (hF : HasLipschitzRHS F T L) {Y₀ : Matrix ι κ ℝ} {R₀ : ℝ}
    (hY₀ : ‖Y₀‖ ≤ R₀) : rhsNormAtInit F T Y₀ ≤ rhsNormAtInit F T 0 + L * R₀ := by
  refine csSup_le ⟨‖F 0 Y₀‖, 0, ⟨le_rfl, hF.nonneg_T⟩, rfl⟩ fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_
  have := (norm_le_norm_sub_add _ (F t 0)).trans (add_le_add
    (by simpa only [sub_zero] using hF.lipschitz ht Y₀ 0) (norm_eval_le_rhsNormAtInit hF 0 ht))
  linarith [mul_le_mul_of_nonneg_left hY₀ hF.pos_L.le]
theorem rhsNormAtInit_eq_zero_iff (hF : HasLipschitzRHS F T L) (Y₀ : Matrix ι κ ℝ) :
    rhsNormAtInit F T Y₀ = 0 ↔ ∀ t ∈ Icc 0 T, F t Y₀ = 0 :=
  ⟨fun h0 t ht ↦ norm_le_zero_iff.mp ((norm_eval_le_rhsNormAtInit hF Y₀ ht).trans_eq h0), fun hz ↦
    le_antisymm (Real.sSup_nonpos (by rintro _ ⟨t, ht, rfl⟩; simp [hz t ht]))
      (rhsNormAtInit_nonneg F T Y₀)⟩
theorem norm_le_localBallRHSBound (hF : HasLipschitzRHS F T L) {Y₀ Z : Matrix ι κ ℝ} {t R : ℝ}
    (ht : t ∈ Icc 0 T) (hZ : Z ∈ Metric.closedBall Y₀ R) :
    ‖F t Z‖ ≤ localBallRHSBound F T L Y₀ R := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hZ; have := (norm_le_norm_sub_add _ (F t Y₀)).trans
    (add_le_add (hF.lipschitz ht Z Y₀) (norm_eval_le_rhsNormAtInit hF Y₀ ht))
  dsimp [localBallRHSBound]; linarith [mul_le_mul_of_nonneg_left hZ hF.pos_L.le]
end

/-! ### 3. Exact Nonautonomous ODE Flow and Lemma 3 -/
/-- Exact nonautonomous ODE flow `Φ_F^{t₀ → t}(X)` solving `X'(s) = F(s, X(s))` on `[0, T]`. -/
@[expose] noncomputable def exactFlow (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T t₀ t : ℝ)
    (X : Matrix ι κ ℝ) : Matrix ι κ ℝ := ODE.nonautFlow F 0 T t₀ X t
@[simp] theorem exactFlow_self (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) {T t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) (X : Matrix ι κ ℝ) : exactFlow F T t₀ t₀ X = X :=
  ODE.nonautFlow_init F ht₀ X
section
variable {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T L t₀ : ℝ}
theorem continuousOn_exactFlow (hF : HasLipschitzRHS F T L) (ht₀ : t₀ ∈ Icc 0 T)
    (X : Matrix ι κ ℝ) : ContinuousOn (fun t ↦ exactFlow F T t₀ t X) (Icc 0 T) :=
  ODE.continuousOn_nonautFlow ht₀ hF.continuousOn_uncurry (fun _ ht ↦ hF.lipschitz ht) X
theorem hasDerivWithinAt_exactFlow (hF : HasLipschitzRHS F T L) (ht₀ : t₀ ∈ Icc 0 T)
    (X : Matrix ι κ ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ exactFlow F T t₀ s X) (F t (exactFlow F T t₀ t X)) (Icc 0 T) t :=
  ODE.hasDerivWithinAt_nonautFlow ht₀ hF.continuousOn_uncurry (fun _ hτ ↦ hF.lipschitz hτ) X ht
theorem eq_exactFlow_of_hasDerivWithinAt (hF : HasLipschitzRHS F T L) (ht₀ : t₀ ∈ Icc 0 T)
    {X : Matrix ι κ ℝ} {γ : ℝ → Matrix ι κ ℝ} (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_init : γ t₀ = X) (hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (F t (γ t)) (Icc 0 T) t) :
    EqOn γ (fun t ↦ exactFlow F T t₀ t X) (Icc 0 T) :=
  ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀ hF.continuousOn_uncurry (fun _ hτ ↦ hF.lipschitz hτ)
    hγ_cont hγ_init hγ_deriv
theorem exactFlow_trans (hF : HasLipschitzRHS F T L) (ht₀ : t₀ ∈ Icc 0 T) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (X : Matrix ι κ ℝ) :
    exactFlow F T s t (exactFlow F T t₀ s X) = exactFlow F T t₀ t X :=
  ODE.nonautFlow_comp ht₀ hs ht hF.continuousOn_uncurry (fun _ hτ ↦ hF.lipschitz hτ) X
/-- **Lemma 3**: `Φ_F^{t₀ → t}` is `exp(L * (t - t₀))`-Lipschitz. -/
theorem exactFlow_lipschitz (hF : HasLipschitzRHS F T L) (ht₀ : t₀ ∈ Icc 0 T) {t : ℝ}
    (ht : t ∈ Icc 0 T) (hle : t₀ ≤ t) (X Z : Matrix ι κ ℝ) :
    ‖exactFlow F T t₀ t X - exactFlow F T t₀ t Z‖ ≤ Real.exp (L * (t - t₀)) * ‖X - Z‖ := by
  simpa only [exactFlow, dist_eq_norm, abs_of_nonneg (sub_nonneg.mpr hle), mul_comm] using
    ODE.dist_nonautFlow_self_le ht₀ ht hF.continuousOn_uncurry (fun _ hτ ↦ hF.lipschitz hτ) X Z
theorem exactFlow_zero_lipschitz (hF : HasLipschitzRHS F T L) {t : ℝ} (ht : t ∈ Icc 0 T)
    (X Z : Matrix ι κ ℝ) :
    ‖exactFlow F T 0 t X - exactFlow F T 0 t Z‖ ≤ Real.exp (L * t) * ‖X - Z‖ := by
  simpa only [sub_zero] using exactFlow_lipschitz hF ⟨le_rfl, hF.nonneg_T⟩ ht ht.1 X Z
/-- A priori Grönwall bound for `exactFlow F T t₀ t Z` on `0 ≤ t₀ ≤ t ≤ T`. -/
theorem norm_exactFlow_le_gronwall (hF : HasLipschitzRHS F T L) (ht₀ : t₀ ∈ Icc 0 T) {t R : ℝ}
    (ht : t ∈ Icc 0 T) (hle : t₀ ≤ t) {Z : Matrix ι κ ℝ} (hZ : Z ∈ Metric.closedBall 0 R) :
    ‖exactFlow F T t₀ t Z‖ ≤ (R + rhsNormAtInit F T 0 * T) * Real.exp (L * T) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hZ
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le ((continuousOn_exactFlow hF ht₀ Z).mono
    (Icc_subset_Icc ht₀.1 ht.2)) (fun s hs ↦ (hasDerivWithinAt_exactFlow hF ht₀ Z
      ⟨ht₀.1.trans hs.1, hs.2.le.trans ht.2⟩).mono_of_mem_nhdsWithin <| Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds (hs.2.trans_le ht.2))) fun _ hu ↦
        ⟨(ht₀.1.trans hs.1).trans hu.1, hu.2.le⟩) (by simpa only [exactFlow_self F ht₀ Z] using hZ)
    (fun s hs ↦ have hsI : s ∈ Icc 0 T := ⟨ht₀.1.trans hs.1, hs.2.le.trans ht.2⟩
      (norm_le_norm_sub_add _ (F s 0)).trans (add_le_add (by simpa using hF.lipschitz hsI _ 0)
        (norm_eval_le_rhsNormAtInit hF 0 hsI))) t ⟨hle, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hF.pos_L.ne'] at hgron; let M := rhsNormAtInit F T 0
  have hpos := Real.exp_pos (L * (t - t₀)); have hdt : t - t₀ ≤ T := by linarith [ht₀.1, ht.2]
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdt hF.pos_L.le)
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(L * (t - t₀)))) hpos.le
  rw [Real.exp_neg, add_mul, one_mul, inv_mul_cancel₀ hpos.ne'] at h2
  have hsub : (Real.exp (L * (t - t₀)) - 1) / L ≤ T * Real.exp (L * T) :=
    ((div_le_iff₀ hF.pos_L).mpr (by linarith)).trans (mul_le_mul hdt hexp hpos.le hF.nonneg_T)
  linarith [mul_le_mul_of_nonneg_left hexp ((norm_nonneg Z).trans hZ),
    mul_le_mul_of_nonneg_left hsub (rhsNormAtInit_nonneg F T 0), show (R + M / L) *
    Real.exp (L * (t - t₀)) - M / L = R * Real.exp (L * (t - t₀)) + M *
    ((Real.exp (L * (t - t₀)) - 1) / L) by ring]
end

/-! ### 4. Proposition 1: Projected ODE Trajectory Bound -/
/-- **Proposition 1**: projected ODE trajectory bound. -/
theorem projected_ode_bound [DecidableEq ι] [DecidableEq κ] {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ}
    {T L : ℝ} (hF : HasLipschitzRHS F T L) {Y : ℝ → Matrix ι κ ℝ} {Y₀ : Matrix ι κ ℝ}
    (hY₀ : Y 0 = Y₀)
    (hY_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (tangentProj (Y t) (F t (Y t))) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖Y t - Y₀‖ ≤ ∫ s in (0 : ℝ)..t, Real.exp (L * (t - s)) * ‖F s Y₀‖ := by
  have hsplit : ∫ s in (0 : ℝ)..t, Real.exp (L * (t - s)) * ‖F s Y₀‖ = Real.exp (L * t) *
      ∫ s in (0 : ℝ)..t, Real.exp (-L * s) * ‖F s Y₀‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [← mul_assoc, ← Real.exp_add]; ring_nf
  rw [hsplit]; refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let ε := δ / (Real.exp (L * t) + 1); have hε : 0 < ε := by positivity
  let I τ := ∫ s in (0 : ℝ)..τ, Real.exp (-L * s) * ‖F s Y₀‖
  let g s := Real.exp (-L * s) * ‖F (projIcc 0 T hF.nonneg_T s) Y₀‖
  let u s := Real.sqrt (‖Y s - Y₀‖ ^ 2 + ε ^ 2); let φ s := I s - Real.exp (-L * s) * u s
  have hg_cont : Continuous g := (Real.continuous_exp.comp (by fun_prop)).mul ((hF.continuousOn
    Y₀).comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
      (projIcc 0 T hF.nonneg_T s).2).norm
  have hu_pos : ∀ s, 0 < u s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
  have h_le_u s : ‖Y s - Y₀‖ ≤ u s := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
  have heq : ∀ τ ∈ Icc 0 T, I τ = ∫ σ in (0 : ℝ)..τ, g σ := fun τ hτ ↦
    intervalIntegral.integral_congr fun σ hσ ↦ by
      simp only [g, projIcc_of_mem hF.nonneg_T (uIcc_subset_Icc ⟨le_rfl, hF.nonneg_T⟩ hτ hσ)]
  have h_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt φ (Real.exp (-L * s) * ‖F s Y₀‖ -
      ((-L * Real.exp (-L * s)) * u s + Real.exp (-L * s) *
        (⟪Y s - Y₀, tangentProj (Y s) (F s (Y s))⟫_ℝ / u s))) (Icc 0 T) s := fun s hs ↦ by
    have hu_d : HasDerivWithinAt u (⟪Y s - Y₀, tangentProj (Y s) (F s (Y s))⟫_ℝ / u s)
        (Icc 0 T) s := by
      have hns := ((hY_deriv s hs).sub_const Y₀).inner ℝ ((hY_deriv s hs).sub_const Y₀)
      simp only [real_inner_self_eq_norm_sq, real_inner_comm (tangentProj (Y s) (F s (Y s))),
        ← two_mul] at hns
      convert (hns.add_const (ε ^ 2)).sqrt (by positivity) using 1
      have := (hu_pos s).ne'; dsimp only [u]; field_simp; exact real_inner_comm _ _
    have hI_d : HasDerivWithinAt I (Real.exp (-L * s) * ‖F s Y₀‖) (Icc 0 T) s := by
      simpa only [g, projIcc_of_mem hF.nonneg_T hs] using
        (hg_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.hasDerivWithinAt.congr heq (heq s hs)
    have hexp_d : HasDerivWithinAt (fun τ ↦ Real.exp (-L * τ)) (-L * Real.exp (-L * s))
        (Icc 0 T) s := ((hasDerivAt_id' s).const_mul (-L)).exp.hasDerivWithinAt.congr_deriv
      (by ring)
    exact hI_d.sub (hexp_d.mul hu_d)
  have h0t := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (fun s hs ↦
    (h_deriv s hs).continuousWithinAt) (fun s hs ↦ (h_deriv s (interior_subset hs)).mono
      interior_subset) fun s hs_int ↦ by
      have htp : ‖tangentProj (Y s) (F s (Y s))‖ ≤ L * ‖Y s - Y₀‖ + ‖F s Y₀‖ := by
        rw [tangentProj_def]; exact (Matrix.frobenius_norm_lowRankTangentProj_le _ _).trans
          ((norm_le_norm_sub_add _ _).trans (add_le_add (hF.lipschitz (interior_subset hs_int)
            (Y s) Y₀) le_rfl))
      have hinner := ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left htp
        (norm_nonneg _))).trans ((mul_le_mul (h_le_u s) (add_le_add (mul_le_mul_of_nonneg_left
        (h_le_u s) hF.pos_L.le) le_rfl) (add_nonneg (mul_nonneg hF.pos_L.le (norm_nonneg _))
        (norm_nonneg _)) (hu_pos s).le).trans_eq (mul_comm _ _))
      linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ (hu_pos s)).mpr hinner)
        (Real.exp_pos (-L * s)).le]) ⟨le_rfl, hF.nonneg_T⟩ ht ht.1
  have hφ0 : φ 0 = -ε := by simp [φ, I, u, hY₀, Real.sqrt_sq hε.le]
  have hε_lt : ε * Real.exp (L * t) < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.exp_pos (L * t)]
  have h_ut : Real.exp (-L * t) * u t ≤ I t + ε := by dsimp only [φ] at h0t hφ0; linarith
  have hY_bound : ‖Y t - Y₀‖ ≤ Real.exp (L * t) * I t + ε * Real.exp (L * t) :=
    ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (h_le_u t)
      (Real.exp_pos (-L * t)).le).trans h_ut) (Real.exp_pos (L * t)).le).trans_eq'
      (by rw [← mul_assoc, ← Real.exp_add]; simp)).trans_eq (by ring)
  linarith

/-! ### 5. Lemmas 1 and 2 -/
/-- Stage initial-error growth coefficient `K_{i,0}` from Lemma 1. -/
noncomputable def stageGrowthCoeff0 {s : ℕ} (T_rk : ButcherTableau s) (L h₀ : ℝ) : Fin s → ℝ
  | ⟨0, _⟩ => 0
  | ⟨n + 1, hn⟩ => 2 * L * ∑ j : Fin s, if j.1 < n + 1 then
      |T_rk.matrix ⟨n + 1, hn⟩ j| * (1 + stageGrowthCoeff0 T_rk L h₀ j * h₀) else 0
termination_by i => i.1
decreasing_by omega
lemma stageGrowthCoeff0_eq {s : ℕ} (T_rk : ButcherTableau s) (L h₀ : ℝ) (i : Fin s) :
    stageGrowthCoeff0 T_rk L h₀ i = 2 * L * ∑ j : Fin s,
      if j.1 < i.1 then |T_rk.matrix i j| * (1 + stageGrowthCoeff0 T_rk L h₀ j * h₀) else 0 := by
  rcases i with ⟨_ | n, hn⟩ <;> [simp [stageGrowthCoeff0]; rw [stageGrowthCoeff0]]
@[simp] theorem stageGrowthCoeff0_zero {s : ℕ} [NeZero s] (T_rk : ButcherTableau s) (L h₀ : ℝ) :
    stageGrowthCoeff0 T_rk L h₀ 0 = 0 := by rw [stageGrowthCoeff0_eq]; simp
theorem stageGrowthCoeff0_nonneg {s : ℕ} (T_rk : ButcherTableau s) {L h₀ : ℝ} (hL : 0 ≤ L)
    (hh₀ : 0 ≤ h₀) (i : Fin s) : 0 ≤ stageGrowthCoeff0 T_rk L h₀ i := by
  rcases i with ⟨n, hn⟩; induction n using Nat.strongRecOn with | ind n ih =>
  rw [stageGrowthCoeff0_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by
    split_ifs with hj; exacts [mul_nonneg (abs_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg (ih j.1 hj j.2) hh₀)), le_rfl])
/-- Stage forcing-term growth coefficient `K_{i,l}` from Lemma 1. -/
noncomputable def stageGrowthCoeff {s : ℕ} (T_rk : ButcherTableau s) (L h₀ : ℝ) : Fin s → Fin s → ℝ
  | i, l => if l.1 < i.1 then 2 * |T_rk.matrix i l| + 2 * L * h₀ * ∑ j : Fin s,
      if j.1 < i.1 then if l.1 < j.1 then |T_rk.matrix i j| * stageGrowthCoeff T_rk L h₀ j l
        else 0 else 0 else 0
termination_by i => i.1
decreasing_by omega
lemma stageGrowthCoeff_eq {s : ℕ} (T_rk : ButcherTableau s) (L h₀ : ℝ) (i l : Fin s) :
    stageGrowthCoeff T_rk L h₀ i l = if l.1 < i.1 then 2 * |T_rk.matrix i l| + 2 * L * h₀ *
      ∑ j : Fin s, if l.1 < j.1 ∧ j.1 < i.1 then
        |T_rk.matrix i j| * stageGrowthCoeff T_rk L h₀ j l else 0 else 0 := by
  rw [stageGrowthCoeff]; split_ifs; swap; · rfl
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
@[simp] theorem stageGrowthCoeff_of_le {s : ℕ} (T_rk : ButcherTableau s) (L h₀ : ℝ) {i l : Fin s}
    (h : i.1 ≤ l.1) : stageGrowthCoeff T_rk L h₀ i l = 0 := by
  simp [stageGrowthCoeff_eq, not_lt.mpr h]
theorem stageGrowthCoeff_nonneg {s : ℕ} (T_rk : ButcherTableau s) {L h₀ : ℝ} (hL : 0 ≤ L)
    (hh₀ : 0 ≤ h₀) (i l : Fin s) : 0 ≤ stageGrowthCoeff T_rk L h₀ i l := by
  rcases i with ⟨n, hn⟩; induction n using Nat.strongRecOn with | ind n ih =>
  rw [stageGrowthCoeff_eq]; split_ifs; swap; · exact le_rfl
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by
    split_ifs with hj; exacts [mul_nonneg (abs_nonneg _) (ih j.1 hj.2 j.2), le_rfl]))
section
variable {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ}
private lemma rkBug_trunc_proj_combine_le [DecidableEq κ] {p q : Type*} [Fintype p] [Fintype q]
    {s r : ℕ} (T_rk : ButcherTableau s) (X : FactoredState ι κ r) (Kmat : Matrix ι p ℝ)
    (Lmat : Matrix κ q ℝ) (hU : LinearMap.range X.U.mulVecLin ≤ LinearMap.range Kmat.mulVecLin)
    (hV : LinearMap.range X.V.mulVecLin ≤ LinearMap.range Lmat.mulVecLin) {t_k h : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hh : 0 ≤ h) (hh_le : h ≤ h₀)
    (hnodes : ∀ j : Fin s, t_k + h * T_rk.nodes j ∈ Icc 0 T_end) (Y₀ : Matrix ι κ ℝ)
    (Y : Fin s → Matrix ι κ ℝ) (w : Fin s → ℝ)
    (hY : ∀ j, w j ≠ 0 → ‖Y j - Y₀‖ ≤ (1 + stageGrowthCoeff0 T_rk L h₀ j * h) *
      ‖X.toMatrix - Y₀‖ + h * ∑ l : Fin s, if l.1 < j.1 then
        stageGrowthCoeff T_rk L h₀ j l * ‖F (t_k + h * T_rk.nodes l) Y₀‖ else 0) :
    ‖(Kmat.rangeProjector * (X.toMatrix + h • ∑ j : Fin s, w j • F (t_k + h * T_rk.nodes j)
        (Y j)) * Lmat.rangeProjector).truncatedSVD r - Y₀‖ ≤
      (1 + (2 * L * ∑ j : Fin s, |w j| * (1 + stageGrowthCoeff0 T_rk L h₀ j * h₀)) * h) *
        ‖X.toMatrix - Y₀‖ + h * ∑ l : Fin s, (2 * |w l| + 2 * L * h₀ * ∑ j : Fin s,
          if l.1 < j.1 then |w j| * stageGrowthCoeff T_rk L h₀ j l else 0) *
          ‖F (t_k + h * T_rk.nodes l) Y₀‖ := by
  have hh₀ := hh.trans hh_le; have hL := hF.pos_L.le
  let K0 := stageGrowthCoeff0 T_rk L h₀; let K := stageGrowthCoeff T_rk L h₀
  let f j := ‖F (t_k + h * T_rk.nodes j) Y₀‖; set M := fun j ↦ F (t_k + h * T_rk.nodes j) (Y j)
  set Yhat := Kmat.rangeProjector * (X.toMatrix + h • ∑ j, w j • M j) * Lmat.rangeProjector
  have hPX : Kmat.rangeProjector * X.toMatrix * Lmat.rangeProjector = X.toMatrix := by
    rw [Matrix.rangeProjector_mul_of_range_le (le_trans (fun _ ⟨v, hv⟩ ↦ hv ▸ ⟨(X.S * X.Vᵀ) *ᵥ v,
      by rw [FactoredState.toMatrix_def, Matrix.mul_assoc, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩) hU),
      Matrix.mul_rangeProjector_of_range_transpose_le (le_trans (fun _ ⟨v, hv⟩ ↦ hv ▸
        ⟨(X.Sᵀ * X.Uᵀ) *ᵥ v, by rw [FactoredState.toMatrix_def, Matrix.mulVecLin_apply,
          Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]; simp [Matrix.mul_assoc]⟩) hV)]
  have haug : ‖Yhat - X.toMatrix‖ ≤ h * ∑ j : Fin s, |w j| * (L * ‖Y j - Y₀‖ + f j) := by
    rw [show Yhat - X.toMatrix =
        h • ∑ j : Fin s, w j • (Kmat.rangeProjector * M j * Lmat.rangeProjector) by
      dsimp [Yhat]; rw [Matrix.mul_add, Matrix.add_mul, hPX, add_sub_cancel_left]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_assoc], norm_smul, Real.norm_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left
        ((Matrix.frobenius_norm_mul_mul_le_of_isSymm_idempotent (Matrix.isSymm_rangeProjector _)
          (Matrix.rangeProjector_mul_self _) (Matrix.isSymm_rangeProjector _)
          (Matrix.rangeProjector_mul_self _) (M j)).trans ((norm_le_norm_sub_add _ _).trans
          (add_le_add (hF.lipschitz (hnodes j) _ Y₀) le_rfl))) (abs_nonneg _))) hh
  have hYhat0 : ‖Yhat.truncatedSVD r - Y₀‖ ≤ ‖X.toMatrix - Y₀‖ + 2 * ‖Yhat - X.toMatrix‖ := by
    have hsvd : ‖Yhat.truncatedSVD r - Yhat‖ ≤ ‖Yhat - X.toMatrix‖ := by
      simpa only [add_sub_cancel, norm_sub_rev] using Matrix.frobenius_norm_add_sub_truncatedSVD_le
        (Y := X.toMatrix) (E := Yhat - X.toMatrix) X.rank_toMatrix_le
    linarith [hsvd, norm_sub_le_norm_sub_add_norm_sub (Yhat.truncatedSVD r) Yhat Y₀,
      norm_sub_le_norm_sub_add_norm_sub Yhat X.toMatrix Y₀]
  have hcomb : 2 * h * ∑ j : Fin s, |w j| * (L * ‖Y j - Y₀‖ + f j) ≤
      (2 * L * ∑ j : Fin s, |w j| * (1 + K0 j * h₀)) * h * ‖X.toMatrix - Y₀‖ + h * ∑ l : Fin s,
        (2 * |w l| + 2 * L * h₀ * ∑ j : Fin s, if l.1 < j.1 then |w j| * K j l else 0) * f l := by
    have h_term : ∀ j : Fin s, 2 * h * (|w j| * (L * ‖Y j - Y₀‖ + f j)) ≤
        2 * L * |w j| * (1 + K0 j * h₀) * h * ‖X.toMatrix - Y₀‖ + (2 * h * |w j| * f j +
          ∑ l : Fin s, if l.1 < j.1 then 2 * L * h₀ * h * |w j| * K j l * f l else 0) := by
      intro j; by_cases hw : w j = 0; · simp [hw]
      have h_le := (hY j hw).trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hh_le (stageGrowthCoeff0_nonneg T_rk hL hh₀ j)))
        (norm_nonneg _)) (mul_le_mul_of_nonneg_right hh_le (Finset.sum_nonneg fun l _ ↦ by
          split_ifs; exacts [mul_nonneg (stageGrowthCoeff_nonneg T_rk hL hh₀ j l)
            (norm_nonneg _), le_rfl])))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h_le hL) le_rfl) (abs_nonneg _)) (by positivity)).trans_eq ?_
      simp only [mul_add, Finset.mul_sum]; rw [add_right_comm, add_assoc]
      exact congrArg₂ (· + ·) (by ring) (congrArg₂ (· + ·) (by ring)
        (Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring))
    refine ((Finset.mul_sum Finset.univ _ (2 * h)).trans_le
      (Finset.sum_le_sum fun j _ ↦ h_term j)).trans_eq ?_
    simp only [Finset.sum_add_distrib]; rw [Finset.sum_comm]
    refine congrArg₂ (· + ·) (by simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]) ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [add_mul, mul_add, Finset.mul_sum, Finset.sum_mul]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring)
  have hstep := hYhat0.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left haug zero_le_two))
  rw [← mul_assoc] at hstep; exact (hstep.trans (add_le_add le_rfl hcomb)).trans_eq (by ring)
/-- **Lemma 1**: stage deviation bound for RK–BUG. -/
theorem rkBugStages_sub_init_le [DecidableEq κ] {s r : ℕ} (T_rk : ButcherTableau s)
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ)) {t_k h : ℝ} (hF : HasLipschitzRHS F T_end L)
    (hh : 0 ≤ h) (hh_le : h ≤ h₀) (hnodes : ∀ j : Fin s, t_k + h * T_rk.nodes j ∈ Icc 0 T_end)
    (Y₀ : Matrix ι κ ℝ) (X : FactoredState ι κ r) (i : Fin s) :
    ‖rkBugStages T_rk hr F t_k h X i - Y₀‖ ≤ (1 + stageGrowthCoeff0 T_rk L h₀ i * h) *
      ‖X.toMatrix - Y₀‖ + h * ∑ j : Fin s, if j.1 < i.1 then stageGrowthCoeff T_rk L h₀ i j *
        ‖F (t_k + h * T_rk.nodes j) Y₀‖ else 0 := by
  rcases i with ⟨n, hn⟩; induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; have : NeZero s := ⟨Nat.ne_of_gt hn⟩
      change ‖rkBugStages T_rk hr F t_k h X 0 - Y₀‖ ≤ _; simp
    rw [rkBugStages_of_ne_zero T_rk hr F t_k h X hn0,
      rkBugAugmentedStage_eq_rangeProjector T_rk hr F t_k h X hn0]
    let w : Fin s → ℝ := fun j ↦ if j.1 < n then T_rk.matrix ⟨n, hn⟩ j else 0
    rw [Finset.sum_congr rfl fun j _ ↦ show (if j.1 < n then T_rk.matrix ⟨n, hn⟩ j • F (t_k +
        h * T_rk.nodes j) (rkBugStages T_rk hr F t_k h X j) else 0) = w j • F (t_k + h *
        T_rk.nodes j) (rkBugStages T_rk hr F t_k h X j) from by simp [w, ite_smul]]
    have hcomb := rkBug_trunc_proj_combine_le T_rk X
      (rkBugStageKMat T_rk F t_k h X ⟨n, hn⟩ fun j _ ↦ rkBugStagesFactored T_rk hr F t_k h X j)
      (rkBugStageLMat T_rk F t_k h X ⟨n, hn⟩ fun j _ ↦ rkBugStagesFactored T_rk hr F t_k h X j)
      (range_U_le_rkBugStageKMat T_rk hr F t_k h X ⟨n, hn⟩) (range_V_le_rkBugStageLMat T_rk hr F
        t_k h X ⟨n, hn⟩) hF hh hh_le hnodes Y₀ (rkBugStages T_rk hr F t_k h X) w
      (fun j hw ↦ ih j.1 (by by_contra h'; exact hw (by simp [w, h'])) j.2)
    have hK0eq : 2 * L * ∑ j : Fin s, |w j| * (1 + stageGrowthCoeff0 T_rk L h₀ j * h₀) =
        stageGrowthCoeff0 T_rk L h₀ ⟨n, hn⟩ := by
      rw [stageGrowthCoeff0_eq]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.1 < n <;> simp [w, hj]
    have hcl : ∀ l : Fin s, 2 * |w l| + 2 * L * h₀ * ∑ j : Fin s, (if l.1 < j.1 then
        |w j| * stageGrowthCoeff T_rk L h₀ j l else 0) = if l.1 < n then
          stageGrowthCoeff T_rk L h₀ ⟨n, hn⟩ l else 0 := fun l ↦ by
      rw [stageGrowthCoeff_eq]; by_cases hl : l.1 < n
      · simp only [w, hl, ↓reduceIte]; congr 2
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.1 < n <;> split_ifs <;> simp_all
      · simp only [w, hl, ↓reduceIte, abs_zero, mul_zero, zero_add]
        rw [Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with h1 h2; exacts [(hl (h1.trans h2)).elim, by simp, rfl], mul_zero]
    rw [hK0eq] at hcomb; simp_rw [hcl, ite_mul, zero_mul] at hcomb; exact hcomb
end
/-- Step initial-error growth coefficient `K̃₀` from Lemma 2. -/
@[expose] noncomputable def stepGrowthCoeff0 {s : ℕ} (T_rk : ButcherTableau s) (L h₀ : ℝ) : ℝ :=
  2 * L * ∑ i : Fin s, |T_rk.weights i| * (1 + stageGrowthCoeff0 T_rk L h₀ i * h₀)
theorem stepGrowthCoeff0_nonneg {s : ℕ} (T_rk : ButcherTableau s) {L h₀ : ℝ} (hL : 0 ≤ L)
    (hh₀ : 0 ≤ h₀) : 0 ≤ stepGrowthCoeff0 T_rk L h₀ :=
  mul_nonneg (mul_nonneg zero_le_two hL) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _)
    (add_nonneg zero_le_one (mul_nonneg (stageGrowthCoeff0_nonneg T_rk hL hh₀ i) hh₀)))
private lemma exists_weight_ne_zero_of_isOrderOne {s : ℕ} {T_rk : ButcherTableau s}
    (hT : T_rk.IsOrderOne) : ∃ i : Fin s, T_rk.weights i ≠ 0 := by
  by_contra hnone; push Not at hnone
  linarith [hT.symm, Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hnone i]
theorem stepGrowthCoeff0_pos_of_exists_weight_ne_zero {s : ℕ} (T_rk : ButcherTableau s)
    {L h₀ : ℝ} (hL : 0 < L) (hh₀ : 0 ≤ h₀) (hw : ∃ i : Fin s, T_rk.weights i ≠ 0) :
    0 < stepGrowthCoeff0 T_rk L h₀ := by
  obtain ⟨i₀, hi₀⟩ := hw; exact mul_pos (mul_pos zero_lt_two hL) (Finset.sum_pos' (fun i _ ↦
    mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (mul_nonneg
      (stageGrowthCoeff0_nonneg T_rk hL.le hh₀ i) hh₀))) ⟨i₀, Finset.mem_univ _,
    mul_pos (abs_pos.mpr hi₀) (by have := stageGrowthCoeff0_nonneg T_rk hL.le hh₀ i₀; positivity)⟩)
theorem stepGrowthCoeff0_pos_of_isOrderOne {s : ℕ} (T_rk : ButcherTableau s) {L h₀ : ℝ}
    (hL : 0 < L) (hh₀ : 0 ≤ h₀) (hT : T_rk.IsOrderOne) : 0 < stepGrowthCoeff0 T_rk L h₀ :=
  stepGrowthCoeff0_pos_of_exists_weight_ne_zero T_rk hL hh₀ (exists_weight_ne_zero_of_isOrderOne hT)
/-- Step forcing-term growth coefficient `K̃_l` from Lemma 2. -/
@[expose] noncomputable def stepGrowthCoeff {s : ℕ} (T_rk : ButcherTableau s) (L h₀ : ℝ)
    (l : Fin s) : ℝ :=
  2 * |T_rk.weights l| + 2 * L * h₀ * ∑ i : Fin s,
    if l.1 < i.1 then |T_rk.weights i| * stageGrowthCoeff T_rk L h₀ i l else 0
theorem stepGrowthCoeff_nonneg {s : ℕ} (T_rk : ButcherTableau s) {L h₀ : ℝ} (hL : 0 ≤ L)
    (hh₀ : 0 ≤ h₀) (l : Fin s) : 0 ≤ stepGrowthCoeff T_rk L h₀ l :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by
    split_ifs; exacts [mul_nonneg (abs_nonneg _) (stageGrowthCoeff_nonneg T_rk hL hh₀ i l),
      le_rfl]))
/-- **Lemma 2**: single-step deviation bound for RK–BUG. -/
theorem rkBugStep_sub_init_le [DecidableEq κ] {s r : ℕ} (T_rk : ButcherTableau s)
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ)) {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ}
    {T_end L h₀ t_k h : ℝ} (hF : HasLipschitzRHS F T_end L) (hh : 0 ≤ h) (hh_le : h ≤ h₀)
    (hnodes : ∀ j : Fin s, t_k + h * T_rk.nodes j ∈ Icc 0 T_end) (Y₀ : Matrix ι κ ℝ)
    (X : FactoredState ι κ r) :
    ‖rkBugStep T_rk hr F t_k h X - Y₀‖ ≤ (1 + stepGrowthCoeff0 T_rk L h₀ * h) * ‖X.toMatrix - Y₀‖ +
      h * ∑ j : Fin s, stepGrowthCoeff T_rk L h₀ j * ‖F (t_k + h * T_rk.nodes j) Y₀‖ := by
  rw [rkBugStep_eq_truncatedSVD, rkBugAugmentedStep_eq_rangeProjector]
  exact rkBug_trunc_proj_combine_le T_rk X (rkBugFinalKMat T_rk hr F t_k h X)
    (rkBugFinalLMat T_rk hr F t_k h X) (range_U_le_rkBugFinalKMat T_rk hr F t_k h X)
    (range_V_le_rkBugFinalLMat T_rk hr F t_k h X) hF hh hh_le hnodes Y₀
    (rkBugStages T_rk hr F t_k h X) T_rk.weights
    (fun i _ ↦ rkBugStages_sub_init_le T_rk hr hF hh hh_le hnodes Y₀ X i)

/-! ### 6. Proposition 2: Multi-Step RK–BUG Trajectory Bound -/
section
variable {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ}
private lemma step_le_T {k : ℕ} {h : ℝ} (hh : 0 ≤ h) (hkT : ((k + 1 : ℕ) : ℝ) * h ≤ T_end) :
    (k : ℝ) * h ≤ T_end :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh).trans hkT
private lemma step_nodes_mem_Icc {s : ℕ} {T_rk : ButcherTableau s} {h : ℝ} {l k : ℕ}
    (hnodes : ∀ i : Fin s, T_rk.nodes i ∈ Icc 0 1) (hh : 0 ≤ h) (hlk : l < k)
    (hkT : (k : ℝ) * h ≤ T_end) (i : Fin s) : (l : ℝ) * h + h * T_rk.nodes i ∈ Icc 0 T_end :=
  ⟨by have := (hnodes i).1; positivity, by
    have : ((l : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast l.succ_le_of_lt hlk
    nlinarith [(hnodes i).2, mul_le_mul_of_nonneg_right this hh]⟩
private lemma rollout_sup_le_sum_mul {s : ℕ} (T_rk : ButcherTableau s) {h : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hnodes : ∀ i : Fin s, T_rk.nodes i ∈ Icc 0 1) (hh : 0 ≤ h)
    (hh₀ : 0 ≤ h₀) (Y₀ : Matrix ι κ ℝ) {k : ℕ} (hk : k ≠ 0) (hkT : (k : ℝ) * h ≤ T_end) :
    ((Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk) fun l ↦ ∑ i : Fin s,
      stepGrowthCoeff T_rk L h₀ i * ‖F ((l : ℝ) * h + h * T_rk.nodes i) Y₀‖) ≤
      (∑ j : Fin s, stepGrowthCoeff T_rk L h₀ j) * rhsNormAtInit F T_end Y₀ := by
  rw [Finset.sum_mul]; refine Finset.sup'_le _ _ fun l hl ↦ Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (norm_eval_le_rhsNormAtInit hF Y₀ (step_nodes_mem_Icc hnodes hh
      (Finset.mem_range.mp hl) hkT i)) (stepGrowthCoeff_nonneg T_rk hF.pos_L.le hh₀ i)
private lemma rollout_sup_nonneg {s : ℕ} (T_rk : ButcherTableau s) {h : ℝ} (hL : 0 ≤ L)
    (hh₀ : 0 ≤ h₀) (Y₀ : Matrix ι κ ℝ) {k : ℕ} (hk : k ≠ 0) :
    0 ≤ (Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk) fun l ↦ ∑ i : Fin s,
      stepGrowthCoeff T_rk L h₀ i * ‖F ((l : ℝ) * h + h * T_rk.nodes i) Y₀‖ :=
  (Finset.sum_nonneg fun i _ ↦ mul_nonneg (stepGrowthCoeff_nonneg T_rk hL hh₀ i)
    (norm_nonneg _)).trans (Finset.le_sup' (fun l : ℕ ↦ ∑ i : Fin s, stepGrowthCoeff T_rk L h₀ i *
      ‖F ((l : ℝ) * h + h * T_rk.nodes i) Y₀‖) (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk)))
section
variable [hκ : DecidableEq κ] {s r : ℕ} (T_rk : ButcherTableau s) (hr : r ≤ min (Fintype.card ι)
  (Fintype.card κ)) {h : ℝ} (hF : HasLipschitzRHS F T_end L) (hnodes : ∀ i : Fin s,
  T_rk.nodes i ∈ Icc 0 1) (hh : 0 ≤ h) (hh_le : h ≤ h₀) (X₀ : FactoredState ι κ r)
include hκ T_rk hr hF hnodes hh hh_le X₀
/-- Inductive sum bound in the proof of Proposition 2. -/
theorem rkBugRollout_sub_init_sum_le {k : ℕ} (hkT : (k : ℝ) * h ≤ T_end) :
    ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix - X₀.toMatrix‖ ≤ h * ∑ l ∈ Finset.range k,
      (∑ i : Fin s, stepGrowthCoeff T_rk L h₀ i *
        ‖F ((l : ℝ) * h + h * T_rk.nodes i) X₀.toMatrix‖) *
        (1 + h * stepGrowthCoeff0 T_rk L h₀) ^ (k - 1 - l) := by
  have hK0 := stepGrowthCoeff0_nonneg T_rk hF.pos_L.le (hh.trans hh_le); induction k with
  | zero => simp
  | succ k ih =>
    let G : ℕ → ℝ := fun l ↦ ∑ i : Fin s, stepGrowthCoeff T_rk L h₀ i *
      ‖F ((l : ℝ) * h + h * T_rk.nodes i) X₀.toMatrix‖
    let a : ℝ := 1 + h * stepGrowthCoeff0 T_rk L h₀
    have hstep : ‖(rkBugRollout T_rk hr F h X₀ (k + 1)).toMatrix - X₀.toMatrix‖ ≤
        a * ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix - X₀.toMatrix‖ + h * G k := by
      rw [rkBugRollout_succ, ← rkBugStep_def]; simpa only [a, G, mul_comm h _] using
        rkBugStep_sub_init_le T_rk hr hF hh hh_le (step_nodes_mem_Icc hnodes hh
          (Nat.lt_succ_self k) hkT) X₀.toMatrix (rkBugRollout T_rk hr F h X₀ k)
    refine (hstep.trans (add_le_add (mul_le_mul_of_nonneg_left (ih (step_le_T hh hkT))
      (by positivity)) le_rfl)).trans_eq ?_
    rw [mul_left_comm a h, Finset.mul_sum, Finset.sum_congr rfl fun l hl ↦ by
        rw [mul_left_comm, ← pow_succ', show k - 1 - l + 1 = k - l by
          have := Finset.mem_range.mp hl; omega], ← mul_add, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, G, a]
private lemma rkBugRollout_sub_init_geom_le {k : ℕ} (hk : k ≠ 0) (hkT : (k : ℝ) * h ≤ T_end)
    (hK0 : stepGrowthCoeff0 T_rk L h₀ ≠ 0) :
    ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix - X₀.toMatrix‖ ≤
      (((1 + h * stepGrowthCoeff0 T_rk L h₀) ^ k - 1) / stepGrowthCoeff0 T_rk L h₀) *
        (Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk) fun l ↦ ∑ i : Fin s,
          stepGrowthCoeff T_rk L h₀ i * ‖F ((l : ℝ) * h + h * T_rk.nodes i) X₀.toMatrix‖ := by
  have hh₀ := hh.trans hh_le
  have hK0_pos := lt_of_le_of_ne (stepGrowthCoeff0_nonneg T_rk hF.pos_L.le hh₀) (Ne.symm hK0)
  let G : ℕ → ℝ := fun l ↦ ∑ i : Fin s,
    stepGrowthCoeff T_rk L h₀ i * ‖F ((l : ℝ) * h + h * T_rk.nodes i) X₀.toMatrix‖
  have hsum : ∑ l ∈ Finset.range k, G l * (1 + h * stepGrowthCoeff0 T_rk L h₀) ^ (k - 1 - l) ≤
      ((Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk) G) *
        ∑ l ∈ Finset.range k, (1 + h * stepGrowthCoeff0 T_rk L h₀) ^ l := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun l ↦ _ * (1 + h * _) ^ l) k]
    exact Finset.sum_le_sum fun l hl ↦
      mul_le_mul_of_nonneg_right (Finset.le_sup' G hl) (pow_nonneg (by positivity) _)
  have hgeom : h * ∑ l ∈ Finset.range k, (1 + h * stepGrowthCoeff0 T_rk L h₀) ^ l ≤
      ((1 + h * stepGrowthCoeff0 T_rk L h₀) ^ k - 1) / stepGrowthCoeff0 T_rk L h₀ := by
    rcases hh.eq_or_lt with rfl | hh_pos; · simp
    rw [geom_sum_eq (by linarith [mul_pos hh_pos hK0_pos])]
    exact le_of_eq (by have := hh_pos.ne'; field_simp; ring)
  exact (rkBugRollout_sub_init_sum_le T_rk hr hF hnodes hh hh_le X₀ hkT).trans
    (((mul_le_mul_of_nonneg_left hsum hh).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hgeom (rollout_sup_nonneg T_rk hF.pos_L.le hh₀ _ hk)))
/-- **Proposition 2**: multi-step deviation bound for RK–BUG rollout. -/
theorem rkBugRollout_sub_init_le {k : ℕ} (hkT : (k : ℝ) * h ≤ T_end) :
    ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix - X₀.toMatrix‖ ≤
      ((Real.exp ((k : ℝ) * h * stepGrowthCoeff0 T_rk L h₀) - 1) / stepGrowthCoeff0 T_rk L h₀) *
        (if hk : k = 0 then 0 else (Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk) fun l ↦
          ∑ i : Fin s, stepGrowthCoeff T_rk L h₀ i *
            ‖F ((l : ℝ) * h + h * T_rk.nodes i) X₀.toMatrix‖) := by
  have hh₀ := hh.trans hh_le; by_cases hk : k = 0; · subst hk; simp
  simp only [hk, ↓reduceDIte]; by_cases hK0 : stepGrowthCoeff0 T_rk L h₀ = 0
  · have hw : ∀ i, T_rk.weights i = 0 := fun i ↦ by_contra fun hi ↦
      (stepGrowthCoeff0_pos_of_exists_weight_ne_zero T_rk hF.pos_L hh₀ ⟨i, hi⟩).ne' hK0
    simpa [hK0, stepGrowthCoeff, hw] using
      rkBugRollout_sub_init_sum_le T_rk hr hF hnodes hh hh_le X₀ hkT
  · have hK0_nn := stepGrowthCoeff0_nonneg T_rk hF.pos_L.le hh₀
    have hpow : (1 + h * stepGrowthCoeff0 T_rk L h₀) ^ k ≤
        Real.exp ((k : ℝ) * h * stepGrowthCoeff0 T_rk L h₀) :=
      (pow_le_pow_left₀ (by positivity) ((add_comm (1 : ℝ) _).trans_le
        (Real.add_one_le_exp _)) k).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    exact (rkBugRollout_sub_init_geom_le T_rk hr hF hnodes hh hh_le X₀ hk hkT hK0).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_sub_right hpow 1) hK0_nn)
        (rollout_sup_nonneg T_rk hF.pos_L.le hh₀ X₀.toMatrix hk))
end
end

/-! ### 7. Compact Trajectory Neighborhood `V_r` (`main.tex:701-717`) -/
/-- Exact-trajectory radius `R₁ = ∫ s in 0..T, exp(L (T - s)) ‖F(s, Y₀)‖_F`. -/
@[expose] noncomputable def rkBugExactRadius (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T_end L : ℝ)
    (Y₀ : Matrix ι κ ℝ) : ℝ := ∫ s in (0 : ℝ)..T_end, Real.exp (L * (T_end - s)) * ‖F s Y₀‖
theorem rkBugExactRadius_nonneg (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) {T_end : ℝ} (hT : 0 ≤ T_end)
    (L : ℝ) (Y₀ : Matrix ι κ ℝ) : 0 ≤ rkBugExactRadius F T_end L Y₀ :=
  intervalIntegral.integral_nonneg hT fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
/-- Dimensionless RK–BUG method growth factor multiplying `sup_{t ∈ [0, T]} ‖F(t, Y₀)‖_F`. -/
@[expose] noncomputable def rkBugMethodFactor {s : ℕ} (T_rk : ButcherTableau s)
    (T_end L h₀ : ℝ) : ℝ := if hs : (Finset.univ : Finset (Fin s)).Nonempty then
  Finset.univ.sup' hs fun i : Fin s ↦ (1 + stageGrowthCoeff0 T_rk L h₀ i * h₀) *
    ((Real.exp (T_end * stepGrowthCoeff0 T_rk L h₀) - 1) / stepGrowthCoeff0 T_rk L h₀) *
    (∑ j : Fin s, stepGrowthCoeff T_rk L h₀ j) + h₀ * ∑ j : Fin s,
      if j.1 < i.1 then stageGrowthCoeff T_rk L h₀ i j else 0 else 0
private lemma exp_growth_div_nonneg {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) :
    0 ≤ (Real.exp (t * K) - 1) / K := by
  by_cases h0 : K = 0; · simp [h0]
  exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht hK))) hK
theorem rkBugMethodFactor_nonneg {s : ℕ} (T_rk : ButcherTableau s) {T_end L h₀ : ℝ}
    (hT : 0 ≤ T_end) (hL : 0 ≤ L) (hh₀ : 0 ≤ h₀) : 0 ≤ rkBugMethodFactor T_rk T_end L h₀ := by
  dsimp [rkBugMethodFactor]; split_ifs with hs; swap; · exact le_rfl
  obtain ⟨i₀, hi₀⟩ := hs; refine le_trans ?_ (Finset.le_sup' _ hi₀)
  refine add_nonneg (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg
    (stageGrowthCoeff0_nonneg T_rk hL hh₀ i₀) hh₀)) (exp_growth_div_nonneg
    (stepGrowthCoeff0_nonneg T_rk hL hh₀) hT)) (Finset.sum_nonneg fun j _ ↦
    stepGrowthCoeff_nonneg T_rk hL hh₀ j)) (mul_nonneg hh₀ (Finset.sum_nonneg fun j _ ↦ by
    split_ifs; exacts [stageGrowthCoeff_nonneg T_rk hL hh₀ i₀ j, le_rfl]))
/-- RK–BUG trajectory radius `R₂` (`main.tex:709`). -/
@[expose] noncomputable def rkBugMethodRadius {s : ℕ} (T_rk : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T_end L h₀ : ℝ) (Y₀ : Matrix ι κ ℝ) : ℝ :=
  rkBugMethodFactor T_rk T_end L h₀ * rhsNormAtInit F T_end Y₀
theorem rkBugMethodRadius_nonneg {s : ℕ} (T_rk : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) {T_end L h₀ : ℝ} (hT : 0 ≤ T_end) (hL : 0 ≤ L)
    (hh₀ : 0 ≤ h₀) (Y₀ : Matrix ι κ ℝ) : 0 ≤ rkBugMethodRadius T_rk F T_end L h₀ Y₀ :=
  mul_nonneg (rkBugMethodFactor_nonneg T_rk hT hL hh₀) (rhsNormAtInit_nonneg F T_end Y₀)
/-- Combined neighborhood radius `max R₁ R₂` (`main.tex:703`). -/
@[expose] noncomputable def rkBugNeighborhoodRadius {s : ℕ} (T_rk : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T_end L h₀ : ℝ) (Y₀ : Matrix ι κ ℝ) : ℝ :=
  max (rkBugExactRadius F T_end L Y₀) (rkBugMethodRadius T_rk F T_end L h₀ Y₀)
theorem rkBugNeighborhoodRadius_nonneg {s : ℕ} (T_rk : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) {T_end L h₀ : ℝ} (hT : 0 ≤ T_end) (_hL : 0 ≤ L)
    (_hh₀ : 0 ≤ h₀) (Y₀ : Matrix ι κ ℝ) : 0 ≤ rkBugNeighborhoodRadius T_rk F T_end L h₀ Y₀ :=
  (rkBugExactRadius_nonneg F hT L Y₀).trans (le_max_left _ _)
/-- Compact rank-`r` trajectory neighborhood `V_r` (`main.tex:703`). -/
@[expose] def rkBugNeighborhood {s : ℕ} (T_rk : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T_end L h₀ : ℝ) (Y₀ : Matrix ι κ ℝ) (r : ℕ) :
    Set (Matrix ι κ ℝ) :=
  { Z ∈ Matrix.lowRankManifold ι κ r | ‖Z - Y₀‖ ≤ rkBugNeighborhoodRadius T_rk F T_end L h₀ Y₀ }
theorem rkBugNeighborhood_subset_closedBall {s : ℕ} (T_rk : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T_end L h₀ : ℝ) (Y₀ : Matrix ι κ ℝ) (r : ℕ) :
    rkBugNeighborhood T_rk F T_end L h₀ Y₀ r ⊆
      Metric.closedBall Y₀ (rkBugNeighborhoodRadius T_rk F T_end L h₀ Y₀) :=
  fun _ hZ ↦ by simpa only [Metric.mem_closedBall, dist_eq_norm] using hZ.2
theorem norm_le_localBallRHSBound_of_mem_rkBugNeighborhood {s : ℕ} (T_rk : ButcherTableau s)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ} (hF : HasLipschitzRHS F T_end L)
    {Y₀ Z : Matrix ι κ ℝ} {r : ℕ} {t : ℝ} (ht : t ∈ Icc 0 T_end)
    (hZ : Z ∈ rkBugNeighborhood T_rk F T_end L h₀ Y₀ r) :
    ‖F t Z‖ ≤ localBallRHSBound F T_end L Y₀ (rkBugNeighborhoodRadius T_rk F T_end L h₀ Y₀) :=
  norm_le_localBallRHSBound hF ht (rkBugNeighborhood_subset_closedBall T_rk F T_end L h₀ Y₀ r hZ)
/-- Stage radius bounding `‖rkBugStages T_rk hr F t_k h X i - Y₀‖` for `‖X.toMatrix - Y₀‖ ≤ R`. -/
@[expose] noncomputable def stageRadius {s : ℕ} (T_rk : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T_end L h₀ : ℝ) (Y₀ : Matrix ι κ ℝ) (R : ℝ) : ℝ :=
  if hs : (Finset.univ : Finset (Fin s)).Nonempty then
    Finset.univ.sup' hs fun i : Fin s ↦ (1 + stageGrowthCoeff0 T_rk L h₀ i * h₀) * R +
      h₀ * (∑ j : Fin s, if j.1 < i.1 then stageGrowthCoeff T_rk L h₀ i j else 0) *
        rhsNormAtInit F T_end Y₀ else max R 0
theorem le_stageRadius {s : ℕ} (T_rk : ButcherTableau s) (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ)
    {T_end L h₀ R : ℝ} (hL : 0 ≤ L) (hh₀ : 0 ≤ h₀) (hR : 0 ≤ R) (Y₀ : Matrix ι κ ℝ) :
    R ≤ stageRadius T_rk F T_end L h₀ Y₀ R := by
  dsimp [stageRadius]; split_ifs with hs; swap; · exact le_max_left R 0
  obtain ⟨i₀, hi₀⟩ := hs; refine le_trans ?_ (Finset.le_sup' _ hi₀)
  refine (le_mul_of_one_le_left hR (le_add_of_nonneg_right (mul_nonneg
    (stageGrowthCoeff0_nonneg T_rk hL hh₀ i₀) hh₀))).trans (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg hh₀ (Finset.sum_nonneg fun j _ ↦ by
      split_ifs; exacts [stageGrowthCoeff_nonneg T_rk hL hh₀ i₀ j, le_rfl]))
    (rhsNormAtInit_nonneg F T_end Y₀)))
theorem stageRadius_nonneg {s : ℕ} (T_rk : ButcherTableau s) (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ)
    {T_end L h₀ R : ℝ} (hL : 0 ≤ L) (hh₀ : 0 ≤ h₀) (hR : 0 ≤ R) (Y₀ : Matrix ι κ ℝ) :
    0 ≤ stageRadius T_rk F T_end L h₀ Y₀ R := hR.trans (le_stageRadius T_rk F hL hh₀ hR Y₀)
section
variable {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ}
/-- Every solution of the projected ODE stays in `closedBall Y₀ rkBugNeighborhoodRadius`. -/
theorem projected_ode_bound_le_neighborhoodRadius [DecidableEq ι] [DecidableEq κ] {s : ℕ}
    (T_rk : ButcherTableau s) (hF : HasLipschitzRHS F T_end L) {Y : ℝ → Matrix ι κ ℝ}
    {Y₀ : Matrix ι κ ℝ} (hY₀ : Y 0 = Y₀) (hY_deriv : ∀ t ∈ Icc 0 T_end,
      HasDerivWithinAt Y (tangentProj (Y t) (F t (Y t))) (Icc 0 T_end) t) {t : ℝ}
    (ht : t ∈ Icc 0 T_end) : ‖Y t - Y₀‖ ≤ rkBugNeighborhoodRadius T_rk F T_end L h₀ Y₀ := by
  have hgT : IntervalIntegrable (fun s ↦ Real.exp (L * (T_end - s)) * ‖F s Y₀‖)
      MeasureTheory.volume 0 T_end := ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
      (hF.continuousOn Y₀).norm).intervalIntegrable_of_Icc hF.nonneg_T
  exact (projected_ode_bound hF hY₀ hY_deriv ht).trans ((intervalIntegral.integral_mono_on ht.1
    (((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul ((hF.continuousOn Y₀).mono
      (Icc_subset_Icc_right ht.2)).norm).intervalIntegrable_of_Icc ht.1)
    (hgT.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl ht)))) fun s _ ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right ht.2 s) hF.pos_L.le)) (norm_nonneg _)).trans
    ((intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Filter.Eventually.of_forall
      fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hgT).trans (le_max_left _ _)))
private lemma stageTerm_le_stageRadius {s : ℕ} (T_rk : ButcherTableau s) (R : ℝ)
    (Y₀ : Matrix ι κ ℝ) (i : Fin s) : (1 + stageGrowthCoeff0 T_rk L h₀ i * h₀) * R +
      (h₀ * ∑ j : Fin s, if j.1 < i.1 then stageGrowthCoeff T_rk L h₀ i j else 0) *
        rhsNormAtInit F T_end Y₀ ≤ stageRadius T_rk F T_end L h₀ Y₀ R := by
  rw [stageRadius, dite_eq_left ⟨i, Finset.mem_univ _⟩]
  exact (le_of_eq (by ring)).trans (Finset.le_sup' _ (Finset.mem_univ i))
private lemma rkBugStages_sub_init_le_radius [DecidableEq κ] {s r : ℕ} (T_rk : ButcherTableau s)
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ)) {t_k h : ℝ} (hF : HasLipschitzRHS F T_end L)
    (hh : 0 ≤ h) (hh_le : h ≤ h₀) (hnodes : ∀ j : Fin s, t_k + h * T_rk.nodes j ∈ Icc 0 T_end)
    (Y₀ : Matrix ι κ ℝ) (X : FactoredState ι κ r) (i : Fin s) :
    ‖rkBugStages T_rk hr F t_k h X i - Y₀‖ ≤ (1 + stageGrowthCoeff0 T_rk L h₀ i * h₀) *
      ‖X.toMatrix - Y₀‖ + (h₀ * ∑ j : Fin s, if j.1 < i.1 then stageGrowthCoeff T_rk L h₀ i j
        else 0) * rhsNormAtInit F T_end Y₀ := by
  have hh₀ := hh.trans hh_le; have hL := hF.pos_L.le
  refine (rkBugStages_sub_init_le T_rk hr hF hh hh_le hnodes Y₀ X i).trans (add_le_add
    (by have := stageGrowthCoeff0_nonneg T_rk hL hh₀ i; gcongr) ?_)
  rw [Finset.mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_; split_ifs; swap; · simp
  have := stageGrowthCoeff_nonneg T_rk hL hh₀ i j
  have := norm_eval_le_rhsNormAtInit hF Y₀ (hnodes j); gcongr
theorem rkBugStages_mem_closedBall_stageRadius [DecidableEq κ] {s r : ℕ} (T_rk : ButcherTableau s)
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ)) {t_k h R : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hh : 0 ≤ h) (hh_le : h ≤ h₀)
    (hnodes : ∀ j : Fin s, t_k + h * T_rk.nodes j ∈ Icc 0 T_end) (Y₀ : Matrix ι κ ℝ)
    {X : FactoredState ι κ r} (hX : ‖X.toMatrix - Y₀‖ ≤ R) (i : Fin s) :
    ‖rkBugStages T_rk hr F t_k h X i - Y₀‖ ≤ stageRadius T_rk F T_end L h₀ Y₀ R :=
  ((rkBugStages_sub_init_le_radius T_rk hr hF hh hh_le hnodes Y₀ X i).trans (add_le_add
    (mul_le_mul_of_nonneg_left hX (add_nonneg zero_le_one (mul_nonneg (stageGrowthCoeff0_nonneg T_rk
      hF.pos_L.le (hh.trans hh_le) i) (hh.trans hh_le)))) le_rfl)).trans
    (stageTerm_le_stageRadius T_rk R Y₀ i)
private noncomputable def rolloutBound {s : ℕ} (T_rk : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T_end L h₀ : ℝ) (Y₀ : Matrix ι κ ℝ) : ℝ :=
  ((Real.exp (T_end * stepGrowthCoeff0 T_rk L h₀) - 1) / stepGrowthCoeff0 T_rk L h₀) *
    (∑ j : Fin s, stepGrowthCoeff T_rk L h₀ j) * rhsNormAtInit F T_end Y₀
private lemma rolloutBound_nonneg {s : ℕ} (T_rk : ButcherTableau s) (hT : 0 ≤ T_end) (hL : 0 ≤ L)
    (hh₀ : 0 ≤ h₀) (Y₀ : Matrix ι κ ℝ) : 0 ≤ rolloutBound T_rk F T_end L h₀ Y₀ :=
  mul_nonneg (mul_nonneg (exp_growth_div_nonneg (stepGrowthCoeff0_nonneg T_rk hL hh₀) hT)
    (Finset.sum_nonneg fun j _ ↦ stepGrowthCoeff_nonneg T_rk hL hh₀ j))
    (rhsNormAtInit_nonneg F T_end Y₀)
private lemma stageRadius_rolloutBound_le {s : ℕ} [NeZero s] (T_rk : ButcherTableau s)
    (Y₀ : Matrix ι κ ℝ) : stageRadius T_rk F T_end L h₀ Y₀ (rolloutBound T_rk F T_end L h₀ Y₀) ≤
      rkBugNeighborhoodRadius T_rk F T_end L h₀ Y₀ := by
  dsimp [stageRadius, rolloutBound, rkBugNeighborhoodRadius, rkBugMethodRadius, rkBugMethodFactor]
  rw [dite_eq_left Finset.univ_nonempty, dite_eq_left Finset.univ_nonempty]
  exact (Finset.sup'_le _ _ fun i hi ↦ (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    (Finset.le_sup' _ hi) (rhsNormAtInit_nonneg F T_end Y₀))).trans (le_max_right _ _)
section
variable [hκ : DecidableEq κ] {s r : ℕ} (T_rk : ButcherTableau s) (hr : r ≤ min (Fintype.card ι)
  (Fintype.card κ)) {h : ℝ} (hF : HasLipschitzRHS F T_end L) (hnodes : ∀ i : Fin s,
  T_rk.nodes i ∈ Icc 0 1) (hh : 0 ≤ h) (hh_le : h ≤ h₀) (X₀ : FactoredState ι κ r)
include hκ T_rk hr hF hnodes hh hh_le X₀
private lemma rkBugRollout_sub_init_le_method_term {k : ℕ} (hkT : (k : ℝ) * h ≤ T_end) :
    ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix - X₀.toMatrix‖ ≤
      rolloutBound T_rk F T_end L h₀ X₀.toMatrix := by
  have hh₀ := hh.trans hh_le; have hK0 := stepGrowthCoeff0_nonneg T_rk hF.pos_L.le hh₀
  by_cases hk0 : k = 0
  · subst hk0; simpa using rolloutBound_nonneg T_rk hF.nonneg_T hF.pos_L.le hh₀ _
  have hroll := rkBugRollout_sub_init_le T_rk hr hF hnodes hh hh_le X₀ hkT
  simp only [hk0, ↓reduceDIte] at hroll; rw [rolloutBound, mul_assoc]
  exact hroll.trans (mul_le_mul (by by_cases h0 : stepGrowthCoeff0 T_rk L h₀ = 0 <;>
    [simp [h0]; gcongr]) (rollout_sup_le_sum_mul T_rk hF hnodes hh hh₀ X₀.toMatrix hk0 hkT)
    (rollout_sup_nonneg T_rk hF.pos_L.le hh₀ X₀.toMatrix hk0)
    (exp_growth_div_nonneg hK0 hF.nonneg_T))
private lemma rkBugRollout_sub_init_lt_method_term {k : ℕ} (hkT : (k : ℝ) * h ≤ T_end)
    (hT_pos : 0 < T_end) (hord : T_rk.IsOrderOne)
    (hM_pos : 0 < rhsNormAtInit F T_end X₀.toMatrix) :
    ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix - X₀.toMatrix‖ <
      rolloutBound T_rk F T_end L h₀ X₀.toMatrix := by
  have hh₀ := hh.trans hh_le; have hL := hF.pos_L.le
  have hK0_pos := stepGrowthCoeff0_pos_of_isOrderOne T_rk hF.pos_L hh₀ hord
  obtain ⟨j₀, hj₀⟩ := exists_weight_ne_zero_of_isOrderOne hord
  have hsumK_pos : 0 < ∑ j : Fin s, stepGrowthCoeff T_rk L h₀ j := Finset.sum_pos'
    (fun j _ ↦ stepGrowthCoeff_nonneg T_rk hL hh₀ j) ⟨j₀, Finset.mem_univ _,
      add_pos_of_pos_of_nonneg (mul_pos zero_lt_two (abs_pos.mpr hj₀)) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ by
          split_ifs
          · exact mul_nonneg (abs_nonneg _) (stageGrowthCoeff_nonneg T_rk hL hh₀ i j₀)
          · exact le_rfl))⟩
  have hrhs_pos : 0 < rolloutBound T_rk F T_end L h₀ X₀.toMatrix := mul_pos (mul_pos (div_pos
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hT_pos hK0_pos))) hK0_pos) hsumK_pos) hM_pos
  by_cases hk0 : k = 0; · subst hk0; simpa using hrhs_pos
  rcases hh.eq_or_lt with rfl | hh_pos
  · exact (rkBugRollout_sub_init_sum_le T_rk hr hF hnodes le_rfl hh_le X₀ hkT).trans_lt (by simpa)
  have hgeom := (rkBugRollout_sub_init_geom_le T_rk hr hF hnodes hh hh_le X₀ hk0 hkT
    hK0_pos.ne').trans (mul_le_mul_of_nonneg_left (rollout_sup_le_sum_mul T_rk hF hnodes hh hh₀
    X₀.toMatrix hk0 hkT) (div_nonneg (sub_nonneg.mpr (one_le_pow₀
    (by linarith [mul_nonneg hh hK0_pos.le]))) hK0_pos.le))
  have hlt_pow : (1 + h * stepGrowthCoeff0 T_rk L h₀) ^ k < Real.exp (T_end *
      stepGrowthCoeff0 T_rk L h₀) := (pow_lt_pow_left₀ ((add_comm 1 _).trans_lt
    (Real.add_one_lt_exp (mul_pos hh_pos hK0_pos).ne')) (by positivity) hk0).trans_le
    (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by rw [← mul_assoc]; gcongr))
  exact (hgeom.trans_eq (by ring)).trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (sub_lt_sub_right hlt_pow 1) hK0_pos) hsumK_pos) hM_pos)
/-- Every RK–BUG rollout iterate stays in `closedBall X₀.toMatrix rkBugNeighborhoodRadius`. -/
theorem rkBugRollout_mem_closedBall_neighborhoodRadius {k : ℕ} (hkT : (k : ℝ) * h ≤ T_end) :
    ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix - X₀.toMatrix‖ ≤
      rkBugNeighborhoodRadius T_rk F T_end L h₀ X₀.toMatrix := by
  have hh₀ := hh.trans hh_le; by_cases hs : s = 0
  · subst hs; exact ((rkBugRollout_sub_init_sum_le T_rk hr hF hnodes hh hh_le X₀ hkT).trans_eq
      (by simp)).trans (rkBugNeighborhoodRadius_nonneg T_rk F hF.nonneg_T hF.pos_L.le hh₀ _)
  have : NeZero s := ⟨hs⟩
  exact (rkBugRollout_sub_init_le_method_term T_rk hr hF hnodes hh hh_le X₀ hkT).trans
    ((le_stageRadius T_rk F hF.pos_L.le hh₀ (rolloutBound_nonneg T_rk hF.nonneg_T hF.pos_L.le hh₀
      _) _).trans (stageRadius_rolloutBound_le T_rk _))
/-- Strict interior rollout containment (`0 < T_end`, `T_rk.IsOrderOne`, `0 < rhsNormAtInit`). -/
theorem rkBugRollout_sub_init_lt_neighborhoodRadius {k : ℕ} (hkT : (k : ℝ) * h ≤ T_end)
    (hT_pos : 0 < T_end) (hord : T_rk.IsOrderOne)
    (hM_pos : 0 < rhsNormAtInit F T_end X₀.toMatrix) :
    ‖(rkBugRollout T_rk hr F h X₀ k).toMatrix - X₀.toMatrix‖ <
      rkBugNeighborhoodRadius T_rk F T_end L h₀ X₀.toMatrix :=
  have hh₀ := hh.trans hh_le
  have : NeZero s := ⟨fun h0 ↦ by subst h0; simp [ButcherTableau.isOrderOne_iff] at hord⟩
  (rkBugRollout_sub_init_lt_method_term T_rk hr hF hnodes hh hh_le X₀ hkT hT_pos hord
    hM_pos).trans_le ((le_stageRadius T_rk F hF.pos_L.le hh₀ (rolloutBound_nonneg T_rk
    hF.nonneg_T hF.pos_L.le hh₀ _) _).trans (stageRadius_rolloutBound_le T_rk _))
/-- Every RK–BUG rollout stage stays in `closedBall X₀.toMatrix rkBugNeighborhoodRadius`. -/
theorem rkBugStages_rollout_mem_closedBall_neighborhoodRadius {k : ℕ}
    (hkT : ((k + 1 : ℕ) : ℝ) * h ≤ T_end) (i : Fin s) :
    ‖rkBugStages T_rk hr F ((k : ℝ) * h) h (rkBugRollout T_rk hr F h X₀ k) i - X₀.toMatrix‖ ≤
      rkBugNeighborhoodRadius T_rk F T_end L h₀ X₀.toMatrix :=
  have : NeZero s := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  (rkBugStages_mem_closedBall_stageRadius T_rk hr hF hh hh_le (step_nodes_mem_Icc hnodes hh
    (Nat.lt_succ_self k) hkT) X₀.toMatrix (rkBugRollout_sub_init_le_method_term T_rk hr hF hnodes
    hh hh_le X₀ (step_le_T hh hkT)) i).trans (stageRadius_rolloutBound_le T_rk _)
/-- Strict interior stage containment (`0 < T_end`, `T_rk.IsOrderOne`, `0 < rhsNormAtInit`). -/
theorem rkBugStages_rollout_sub_init_lt_neighborhoodRadius {k : ℕ}
    (hkT : ((k + 1 : ℕ) : ℝ) * h ≤ T_end) (i : Fin s) (hT_pos : 0 < T_end)
    (hord : T_rk.IsOrderOne) (hM_pos : 0 < rhsNormAtInit F T_end X₀.toMatrix) :
    ‖rkBugStages T_rk hr F ((k : ℝ) * h) h (rkBugRollout T_rk hr F h X₀ k) i - X₀.toMatrix‖ <
      rkBugNeighborhoodRadius T_rk F T_end L h₀ X₀.toMatrix :=
  have : NeZero s := ⟨Nat.ne_of_gt (Fin.pos i)⟩; have hh₀ := hh.trans hh_le
  (((rkBugStages_sub_init_le_radius T_rk hr hF hh hh_le (step_nodes_mem_Icc hnodes hh
    (Nat.lt_succ_self k) hkT) X₀.toMatrix (rkBugRollout T_rk hr F h X₀ k) i).trans_lt
    (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (rkBugRollout_sub_init_lt_method_term T_rk hr
      hF hnodes hh hh_le X₀ (step_le_T hh hkT) hT_pos hord hM_pos)
      (by have := stageGrowthCoeff0_nonneg T_rk hF.pos_L.le hh₀ i; positivity)) le_rfl)).trans_le
    (stageTerm_le_stageRadius T_rk _ X₀.toMatrix i)).trans_le (stageRadius_rolloutBound_le T_rk _)
end
end
/-- Uniform upper bound on `rkBugNeighborhoodRadius` depending only on `‖Y₀‖ ≤ R₀`. -/
@[expose] noncomputable def uniformNeighborhoodRadius {s : ℕ} (T_rk : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T_end L h₀ R₀ : ℝ) : ℝ :=
  max (((Real.exp (L * T_end) - 1) / L) * (rhsNormAtInit F T_end 0 + L * R₀))
    (rkBugMethodFactor T_rk T_end L h₀ * (rhsNormAtInit F T_end 0 + L * R₀))
theorem uniformNeighborhoodRadius_nonneg {s : ℕ} (T_rk : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) {T_end L h₀ R₀ : ℝ} (hT : 0 ≤ T_end) (hL : 0 < L)
    (hh₀ : 0 ≤ h₀) (hR₀ : 0 ≤ R₀) : 0 ≤ uniformNeighborhoodRadius T_rk F T_end L h₀ R₀ :=
  (mul_nonneg (rkBugMethodFactor_nonneg T_rk hT hL.le hh₀)
    (add_nonneg (rhsNormAtInit_nonneg F T_end 0) (mul_nonneg hL.le hR₀))).trans (le_max_right _ _)
theorem rkBugNeighborhoodRadius_le_uniform {s : ℕ} (T_rk : ButcherTableau s)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ R₀ : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hh₀ : 0 ≤ h₀) {Y₀ : Matrix ι κ ℝ} (hY₀ : ‖Y₀‖ ≤ R₀) :
    rkBugNeighborhoodRadius T_rk F T_end L h₀ Y₀ ≤
      uniformNeighborhoodRadius T_rk F T_end L h₀ R₀ := by
  have hunif := rhsNormAtInit_le_of_norm_le hF hY₀; let M := rhsNormAtInit F T_end 0 + L * R₀
  have hprim : (∫ s in (0 : ℝ)..T_end, Real.exp (L * (T_end - s)) * M) =
      ((Real.exp (L * T_end) - 1) / L) * M := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_left (fun x ↦
      Real.exp (L * x)) T_end, sub_zero, sub_self, intervalIntegral.integral_comp_mul_left
      (f := Real.exp) hF.pos_L.ne', mul_zero, integral_exp, Real.exp_zero, smul_eq_mul]; ring
  exact max_le ((hprim ▸ intervalIntegral.integral_mono_on hF.nonneg_T (((Real.continuous_exp.comp
    (by fun_prop)).continuousOn.mul (hF.continuousOn Y₀).norm).intervalIntegrable_of_Icc
    hF.nonneg_T) (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦
    mul_le_mul_of_nonneg_left ((norm_eval_le_rhsNormAtInit hF Y₀ hs).trans hunif)
      (Real.exp_pos _).le).trans (le_max_left _ _)) ((mul_le_mul_of_nonneg_left hunif
    (rkBugMethodFactor_nonneg T_rk hF.nonneg_T hF.pos_L.le hh₀)).trans (le_max_right _ _))
end Papers.arxiv_2502_07040
